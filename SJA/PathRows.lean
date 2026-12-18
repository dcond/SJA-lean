module

public import SJA.PathVelocity
public import SJA.PathContacts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace SJA
namespace Path

noncomputable section

/-- The loss in (6.3), extended at zero by the initial derivative of velocity. -/
def loss {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) (t : ℝ) : ℝ :=
  rowOffset a j - if t = 0 then deriv (p.velocity j) 0 else (p.velocity j t - rowScale a j) / t

theorem loss_at_zero {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) :
    p.loss j 0 = rowOffset a j - deriv (p.velocity j) 0 := by simp [loss]

theorem velocity_eq_loss {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) {j : ℕ}
    (hj : j ≤ n) (t : ℝ) : p.velocity j t = rowScale a j + t * (rowOffset a j - p.loss j t) := by
  by_cases ht : t = 0
  · rw [ht, p.velocity_at_zero hj, zero_mul, add_zero]
  · rw [loss, ite_eq_right ht]
    field_simp
    ring

theorem loss_continuousAt {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) {j : ℕ}
    (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousAt (p.loss j) t := by
  by_cases h : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds, p.loss_at_zero]
    have hp := hasDerivAt_iff_tendsto_slope.1 (p.hasDerivAt_velocity j ht)
    refine (hp.const_sub (rowOffset a j)).congr' ?_
    have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [he] with u hu
    rw [loss, ite_eq_right hu, slope_def_field, sub_zero, p.velocity_at_zero hj]
  · have hNear : ∀ᶠ s in 𝓝 t, s ≠ 0 := IsOpen.mem_nhds (isOpen_ne : IsOpen {s : ℝ | s ≠ 0}) h
    have hEq : p.loss j =ᶠ[𝓝 t] fun s => rowOffset a j - (p.velocity j s - rowScale a j) / s :=
      hNear.mono fun s hs => by rw [loss, ite_eq_right hs]
    have hv := (p.contDiffAt_velocity j ht).continuousAt
    have he : ContinuousAt (fun s => rowOffset a j - (p.velocity j s - rowScale a j) / s) t :=
      continuousAt_const.sub ((hv.sub continuousAt_const).div continuousAt_id h)
    exact he.congr_of_eventuallyEq hEq

theorem loss_continuousOn {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) {j : ℕ}
    (hj : j ≤ n) : ContinuousOn (p.loss j) (Icc 0 T) :=
  fun _ ht => (p.loss_continuousAt hj ht).continuousWithinAt

theorem position_eq_loss {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (ha : Sorted a)
    {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * p.position j t = (rowScale a j)^2 + 2 * t * rowScale a j + t^2 * rowOffset a j -
      rowIntegratedOffset (p.loss j) t := by
  have hp (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt (fun s => 2 * p.position j s) (2 * p.velocity j x) x :=
    (p.hasDerivAt_position j ⟨hx.1, hx.2.trans ht.2⟩).const_mul 2
  have hv : ContinuousOn (fun x => 2 * p.velocity j x) (Icc 0 t) := continuousOn_const.mul
    (fun _ hx => (p.contDiffAt_velocity j ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.continuousWithinAt)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
    (fun x hx => hp x (Ioo_subset_Icc_self hx)) (hv.intervalIntegrable_of_Icc (μ := volume) ht.1)
  have hI : (∫ x in (0 : ℝ)..t, 2 * p.velocity j x) =
      2 * t * rowScale a j + t^2 * rowOffset a j - rowIntegratedOffset (p.loss j) t := by
    simp_rw [p.velocity_eq_loss hj]
    exact integral_row_velocity ht.1 ((p.loss_continuousOn hj).mono (Icc_subset_Icc_right ht.2))
  rw [hI, p.position_zero, ← rowScale_sq ha.1] at he
  linarith only [he]

theorem prefix_position_eqOn {n k j : ℕ} {a : Coordinates n} {T U : ℝ} (p : Path a T)
    (hk : k ≤ n) (q : Path (takePrefix a hk) U) (hj : j ≤ k)
    (he : ∀ t ∈ Icc 0 T, takePrefix (p.displacement t) hk = q.displacement t) :
    EqOn (p.position j) (q.position j) (Icc 0 T) := by
  intro t ht
  rw [p.position_eq, q.position_eq, partialSum_takePrefix a hk hj, ← he _ ht, partialSum_takePrefix _ hk hj]

theorem prefix_velocity_eqOn {n k j : ℕ} {a : Coordinates n} {T U : ℝ} (p : Path a T)
    (hk : k ≤ n) (q : Path (takePrefix a hk) U) (hj : j ≤ k) (hTU : T ≤ U)
    (he : ∀ t ∈ Icc 0 T, takePrefix (p.displacement t) hk = q.displacement t) :
    EqOn (p.velocity j) (q.velocity j) (Icc 0 T) := by
  intro t ht
  have hd := (q.hasDerivAt_position j ⟨ht.1, ht.2.trans hTU⟩).hasDerivWithinAt.congr_of_mem
    (p.prefix_position_eqOn hk q hj he) ht
  have hu := uniqueDiffOn_Icc p.time_pos t ht
  exact ((p.hasDerivAt_position j ht).hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)

theorem first_position {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hn : 1 ≤ n)
    (ha : Calibrated a) (ha' : StrictlySorted a) : EqOn (p.position 1)
      (fun t => partialSum a 1 + t * Real.sqrt 2) (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, p.position_zero]
    simp only [zero_mul, add_zero]
  · let a₁ := takePrefix a hn
    let b₁ := takePrefix (p.entries t) hn
    have ho : OrderedDeformation a₁ b₁ := orderedDeformation_takePrefix (p.ordered t ⟨h, ht.2⟩) hn
    have hZ : Phi a₁ t b₁ = 0 := p.phi_zero t ⟨h, ht.2⟩ 1 (by norm_num) hn
    rw [phi_one_entry (ha.takePrefix hn) (ha'.takePrefix hn) ho] at hZ
    have hEq : (b₁ 0 - a₁ 0)^2 = (t * Real.sqrt 2)^2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hZ]
    have hDiff : b₁ 0 - a₁ 0 = t * Real.sqrt 2 :=
      (sq_eq_sq₀ (sub_nonneg.2 (ho.2 0).le) (mul_nonneg h.le (Real.sqrt_nonneg _))).1 hEq
    rw [position, ← partialSum_takePrefix _ hn le_rfl, ← partialSum_takePrefix a hn le_rfl]
    change partialSum b₁ 1 = partialSum a₁ 1 + t * Real.sqrt 2
    simp only [partialSum_top, Fin.sum_univ_one]
    linarith only [hDiff]

theorem first_velocity {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hn : 1 ≤ n)
    (ha : Calibrated a) (ha' : StrictlySorted a) :
    EqOn (p.velocity 1) (fun _ => Real.sqrt 2) (Icc 0 T) := by
  intro t ht
  have h : HasDerivAt (fun t : ℝ => partialSum a 1 + t * Real.sqrt 2) (Real.sqrt 2) t := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id t).mul_const (Real.sqrt 2)).const_add (partialSum a 1))
  have hd := h.hasDerivWithinAt.congr_of_mem (p.first_position hn ha ha') ht
  have hu := uniqueDiffOn_Icc p.time_pos t ht
  exact ((p.hasDerivAt_position 1 ht).hasDerivWithinAt.derivWithin hu).symm.trans (hd.derivWithin hu)

theorem first_loss {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hn : 1 ≤ n)
    (ha : Calibrated a) (ha' : StrictlySorted a) : EqOn (p.loss 1) (fun _ => rowOffset a 1) (Icc 0 T) := by
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, p.time_pos.le⟩
  have hv := p.first_velocity hn ha ha'
  have hv0 : rowScale a 1 = Real.sqrt 2 := (p.velocity_at_zero hn).symm.trans (hv ht0)
  intro t ht
  by_cases he : t = 0
  · subst t
    have h := (hasDerivWithinAt_const (0 : ℝ) (Icc 0 T) (Real.sqrt 2)).congr_of_mem hv ht0
    have hu := uniqueDiffOn_Icc p.time_pos 0 ht0
    have hs := ((p.hasDerivAt_velocity 1 ht0).hasDerivWithinAt.derivWithin hu).symm.trans (h.derivWithin hu)
    rw [loss_at_zero, hs, sub_zero]
  · rw [loss, ite_eq_right he, hv ht, hv0, sub_self, zero_div, sub_zero]

theorem prefix_velocity {n k j : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hk : k ≤ n) (hj : j ≤ k) :
    (p.restrictPrefix hk).velocity j = p.velocity j :=
  congrArg deriv (p.prefix_position hk hj)

theorem rows_velocity_eq {m n : ℕ} {r : OrdinaryRows m} {a : Coordinates n} {T : ℝ}
    (p : Path a T) (rows : CompleteRows r) {j : ℕ} (hj : j ≤ n)
    (hs : r.scale j = rowScale a j) (hloss : rows.loss j = p.loss j) :
    rows.velocity j = p.velocity j := by
  funext t
  unfold CompleteRows.velocity OrdinaryRows.d
  rw [hs, hloss]
  exact (p.velocity_eq_loss hj t).symm

theorem rows_position_eq {m n : ℕ} {r : OrdinaryRows m} {a : Coordinates n} {T : ℝ}
    (p : Path a T) (rows : CompleteRows r) (ha : Sorted a) {j : ℕ} (hj : j ≤ n)
    (hs : r.scale j = rowScale a j) (hloss : rows.loss j = p.loss j) :
    EqOn (rows.position j) (fun t => 2 * p.position j t) (Icc 0 T) := by
  intro t ht
  change rows.position j t = 2 * p.position j t
  rw [CompleteRows.position, CompleteRows.J, OrdinaryRows.d, hs, hloss]
  exact (p.position_eq_loss ha hj ht).symm

/-- Agreement of the row data with a geometric path, with the top
velocity given by the same function also outside the time interval. -/
structure RowAgreement {m k : ℕ} {r : OrdinaryRows m} {a : Coordinates k} {T : ℝ}
    (p : Path a T) (rows : CompleteRows r) : Prop where
  top_velocity : rows.velocity k = p.velocity k
  velocity : ∀ j, 1 ≤ j → j ≤ k → EqOn (rows.velocity j) (p.velocity j) (Icc 0 T)
  position : ∀ j, 1 ≤ j → j ≤ k → EqOn (rows.position j) (fun t => 2 * p.position j t) (Icc 0 T)

theorem RowAgreement.force_eq {m n : ℕ} {r : OrdinaryRows m} {a : Coordinates (n + 1)} {T : ℝ}
    {p : Path a T} {rows : CompleteRows r} (h : p.RowAgreement rows) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rows.force (n + 1) (normalizedWeight (p.entries t)) t = p.force t := by
  have hV (i : Fin n) : rows.velocity (earlierRank i) t = p.velocity (i.val + 1) t :=
    h.velocity _ (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le) ht
  have hZ (i : Fin n) : rows.position (earlierRank i) t = 2 * p.position (i.val + 1) t :=
    h.position _ (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le) ht
  unfold CompleteRows.force force
  rw [h.top_velocity, h.position _ (Nat.succ_pos n) le_rfl ht]
  exact congrArg₂ (fun v z => velocityForce (normalizedWeight (p.entries t)) v z
    (p.velocity (n + 1) t) (2 * p.position (n + 1) t)) (funext hV) (funext hZ)

def rowVelocityData {m n : ℕ} {r : OrdinaryRows m} {a : Coordinates (n + 1)} {T : ℝ}
    (p : Path a T) {rows : CompleteRows r} (h : p.RowAgreement rows)
    (ha : Calibrated a) (ha' : StrictlySorted a) : RowVelocityData rows (n + 1) T where
  weight t := normalizedWeight (p.entries t)
  slope t := deriv (p.velocity (n + 1)) t
  weight_pos t ht := normalizedWeight_pos (p.strictlySorted_entries ha' ht)
  hasDerivAt_velocity t ht := by rw [h.top_velocity]; exact p.hasDerivAt_velocity (n + 1) ht
  initial := by
    rw [h.force_eq (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, p.time_pos.le⟩)]
    exact p.velocity_deriv_at_zero ha ha'
  equation := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [h.force_eq ht', h.top_velocity, h.position _ (Nat.succ_pos n) le_rfl ht']
    exact p.velocity_equation ha ha' ht

def contactWeights {n : ℕ} {r : OrdinaryRows (n + 1)} {a : Coordinates (n + 1)} {T : ℝ}
    (p : Path a T) {rows : CompleteRows r} (h : p.RowAgreement rows)
    (ha : Calibrated a) (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContactWeights rows t (rows.position (n + 1) t) (rows.velocity (n + 1) t) := by
  let w := normalizedWeight (p.entries t)
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let B := p.position (n + 1) t
  let A (i : Fin n) := p.position (i.val + 1) t
  have hb := p.strictlySorted_entries ha' ht
  have hB : 0 < B := partialSum_pos_of_positive hb.1 le_rfl (Nat.succ_pos n)
  have hZ (i : Fin n) : rows.position (earlierRank i) t = 2 * A i :=
    h.position _ (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le) ht
  have hV (i : Fin n) : rows.velocity (earlierRank i) t = p.velocity (i.val + 1) t :=
    h.velocity _ (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le) ht
  have hZtop : rows.position (n + 1) t = 2 * B := h.position _ (Nat.succ_pos n) le_rfl ht
  have he (i : Fin n) : N * (2 * A i) / (2 * B) = N * A i / B := by field_simp
  have he0 : 2 * N / (2 * B) = N / B := by field_simp
  refine
    { weight := w
      weight_pos := normalizedWeight_pos hb
      order := ?_
      dilation := ?_
      translation := ?_ }
  · intro i
    rw [hZ i, hZtop, he i]
    exact normalizedWeight_order hb i
  · rw [hZtop]
    simp only [hZ, Nat.cast_succ, add_sub_cancel_right]
    exact p.weights_dilation ha' ht
  · unfold translationBaseline translationTerm
    rw [h.top_velocity, hZtop, he0]
    simp only [N] at he
    simp only [hV, hZ, he]
    let v := p.velocity (n + 1) t
    let L (i : Fin n) := N - ((i.val + 1 : ℕ) : ℝ)
    let C (i : Fin n) := (((i.val + 1 : ℕ) : ℝ) - N * A i / B) *
      (2 * t * (v - p.velocity (i.val + 1) t) / ((v + 2*t) * p.velocity (i.val + 1) t))
    change (∑ i : Fin n, w i * (L i - C i)) = v / (v + 2*t) - N / B
    calc
      _ = (∑ i : Fin n, w i * L i) - ∑ i : Fin n, w i * C i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_sub _ _ _
      _ = _ := by
        apply sub_eq_iff_eq_add.2
        simpa only [w, L, C, v, N, B, A, mul_assoc] using p.weights_translation_closed ha ha' ht

end

end Path

theorem rowOffset_takePrefix {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    rowOffset (takePrefix a hk) j = rowOffset a j := by
  rw [rowOffset, rowScale_takePrefix a hk hj, rowOffset]

noncomputable section

/-- Assemble the earlier completed rows and the current geometric row. -/
def CompleteRows.ofPaths {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (r : OrdinaryRows (n + 1))
    (hs : r.scale = rowScale a) (ha : Calibrated a) (ha' : StrictlySorted a) (hn : 1 ≤ n)
    (p : Path a T) (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) :
    CompleteRows r where
  loss j := if j = n + 1 then p.loss j else q.loss j
  loss_continuous j _ hj := by
    simp only [ite_eq_right hj.ne]
    exact q.loss_continuousOn (Nat.le_of_lt_succ hj)
  loss_bounds j hj hj' t ht := by
    simp only [ite_eq_right hj'.ne]
    exact hbound j hj (Nat.le_of_lt_succ hj') t ht
  first_loss t ht := by
    simp only [ite_eq_right (show 1 ≠ n + 1 by omega), OrdinaryRows.d, hs]
    rw [q.first_loss hn (ha.takePrefix _) (ha'.takePrefix _) ht, rowOffset_takePrefix a (Nat.le_succ n) hn, rowOffset]
  endpoint j hj hj' := by
    have hjn := Nat.le_of_lt_succ hj'
    have h := q.position_eq_loss (ha.takePrefix _).1 hjn (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [hshift j hj hjn, rowScale_takePrefix a (Nat.le_succ n) hjn, rowOffset_takePrefix a (Nat.le_succ n) hjn] at h
    simp only [one_mul, one_pow, rowScale_sq ha.1.1, rowOffset] at h
    simp only [hs, OrdinaryRows.d, ite_eq_right hj'.ne, rowScale_sq ha.1.1]
    linarith only [h]

/-- Proposition 6.3 on an actual geometric path, given the ordinary bounds
and the completed earlier rows. -/
theorem Path.loss_bounds_of_completed_prefix {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ}
    (r : OrdinaryRows (n + 1)) (hs : r.scale = rowScale a) (ha : Calibrated a) (ha' : StrictlySorted a)
    (hn : 1 ≤ n) (p : Path a T) (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hcompat : ∀ t ∈ Icc (0 : ℝ) T, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 < p.loss (n + 1) t ∧ p.loss (n + 1) t < beta t := by
  let rows := CompleteRows.ofPaths r hs ha ha' hn p q hbound hshift
  have hq := ha.takePrefix (Nat.le_succ n)
  have hq' := ha'.takePrefix (Nat.le_succ n)
  have hjS (j : ℕ) (hj : j ≤ n) : r.scale j = rowScale (takePrefix a (Nat.le_succ n)) j := by
    rw [hs, rowScale_takePrefix a (Nat.le_succ n) hj]
  have hOldLoss (j : ℕ) (hj : j ≤ n) : rows.loss j = q.loss j := by
    change (if j = n + 1 then p.loss j else q.loss j) = q.loss j
    rw [ite_eq_right (by omega : j ≠ n + 1)]
  have hOldV (j : ℕ) (hj : j ≤ n) : rows.velocity j = q.velocity j :=
    q.rows_velocity_eq rows hj (hjS j hj) (hOldLoss j hj)
  have hOldZ (j : ℕ) (hj : j ≤ n) : EqOn (rows.position j) (fun t => 2 * q.position j t) (Icc 0 1) :=
    q.rows_position_eq rows hq.1 hj (hjS j hj) (hOldLoss j hj)
  have hNewLoss : rows.loss (n + 1) = p.loss (n + 1) := by
    change (if n + 1 = n + 1 then p.loss (n + 1) else q.loss (n + 1)) = _
    rw [ite_eq_left rfl]
  have hNewV : rows.velocity (n + 1) = p.velocity (n + 1) :=
    p.rows_velocity_eq rows le_rfl (congrFun hs _) hNewLoss
  have hNewZ : EqOn (rows.position (n + 1)) (fun t => 2 * p.position (n + 1) t) (Icc 0 T) :=
    p.rows_position_eq rows ha.1 le_rfl (congrFun hs _) hNewLoss
  have hMain : p.RowAgreement rows :=
    { top_velocity := hNewV
      velocity := by
        intro j _ hj t ht
        rcases lt_or_eq_of_le hj with hj | rfl
        · have hjn := Nat.le_of_lt_succ hj
          exact (congrFun (hOldV j hjn) t).trans
            ((p.prefix_velocity_eqOn (Nat.le_succ n) q hjn p.time_le_one hcompat) ht).symm
        · exact congrFun hNewV t
      position := by
        intro j _ hj t ht
        rcases lt_or_eq_of_le hj with hj | rfl
        · have hjn := Nat.le_of_lt_succ hj
          exact (hOldZ j hjn ⟨ht.1, ht.2.trans p.time_le_one⟩).trans
            (congrArg (2 * ·) ((p.prefix_position_eqOn (Nat.le_succ n) q hjn hcompat) ht).symm)
        · exact hNewZ ht }
  have hEarlier (j : ℕ) (hj : 2 ≤ j) (hj' : j < n + 1) (_ : j ≤ 5) : RowVelocityData rows j 1 := by
    cases j with
    | zero => omega
    | succ k =>
      have hk := Nat.le_of_lt_succ hj'
      let qk := q.restrictPrefix hk
      have hv (j : ℕ) (hj : j ≤ k + 1) : rows.velocity j = qk.velocity j :=
        (hOldV j (hj.trans hk)).trans (q.prefix_velocity hk hj).symm
      have he : qk.RowAgreement rows :=
        { top_velocity := hv _ le_rfl
          velocity := fun j _ hj t _ => congrFun (hv j hj) t
          position := by
            intro j _ hj t ht
            rw [show qk.position j = q.position j from q.prefix_position hk hj]
            exact hOldZ j (hj.trans hk) ht }
      exact qk.rowVelocityData he (hq.takePrefix hk) (hq'.takePrefix hk)
  have h := velocity_interval_on_path rows (p.rowVelocityData hMain ha ha') (by omega) p.time_pos p.time_le_one
    (hNewLoss ▸ p.loss_continuousOn le_rfl) hEarlier
    (fun t ht => p.contactWeights hMain ha ha' ht) (fun _ _ => rfl)
  rwa [hNewLoss] at h

end

end SJA
