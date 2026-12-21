module

public import SJA.PathImplicit
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace SJA

noncomputable section

theorem takePrefix_takePrefix {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    takePrefix (takePrefix a hk) hj = takePrefix a (hj.trans hk) := rfl

theorem takePrefix_add_smul {n k : ℕ} (a z : Coordinates n) (t : ℝ) (hk : k ≤ n) :
    takePrefix (a + t • z) hk = takePrefix a hk + t • takePrefix z hk := rfl

theorem Calibrated.takePrefix {n k : ℕ} {a : Coordinates n} (ha : Calibrated a) (hk : k ≤ n) :
    Calibrated (takePrefix a hk) :=
  ⟨sorted_takePrefix ha.1 hk, fun j hj hjk => by
    rw [takePrefix_takePrefix]
    exact ha.2 j hj (hjk.trans hk)⟩

theorem StrictlySorted.takePrefix {n k : ℕ} {a : Coordinates n} (ha : StrictlySorted a) (hk : k ≤ n) :
    StrictlySorted (takePrefix a hk) :=
  ⟨fun i => ha.1 (Fin.castLE hk i), fun _ _ hij => ha.2 hij⟩

theorem rowScale_takePrefix {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    rowScale (takePrefix a hk) j = rowScale a j := by
  rw [rowScale, rowScale, partialSum_takePrefix a hk hj]

/-- The paper’s path of deformed lists with real analytic scaled displacements.
The stored entries are the successive differences of the functions `l_j`. -/
structure Path {n : ℕ} (a : Coordinates n) (T : ℝ) where
  displacement : ℝ → Coordinates n
  time_pos : 0 < T
  time_le_one : T ≤ 1
  smooth : ∀ t ∈ Icc 0 T, ContDiffAt ℝ ω displacement t
  initial : ∀ j ≤ n, partialSum (displacement 0) j = rowScale a j
  ordered : ∀ t ∈ Ioc 0 T, OrderedDeformation a (a + t • displacement t)
  phi_zero : ∀ t ∈ Ioc 0 T, ∀ j, 0 < j → ∀ hj : j ≤ n,
    Phi (takePrefix a hj) t (takePrefix (a + t • displacement t) hj) = 0

namespace Path

def entries {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (t : ℝ) : Coordinates n :=
  a + t • p.displacement t

def position {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) (t : ℝ) : ℝ :=
  partialSum (p.entries t) j

def velocity {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) : ℝ → ℝ :=
  deriv (p.position j)

theorem position_eq {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) (t : ℝ) :
    p.position j t = partialSum a j + t * partialSum (p.displacement t) j :=
  partialSum_add_smul _ _ _ _

theorem position_zero {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ) :
    p.position j 0 = partialSum a j := by rw [position_eq, zero_mul, add_zero]

theorem analyticAt_entries {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : AnalyticAt ℝ p.entries t :=
  (contDiffAt_const.add (contDiffAt_id.smul (p.smooth t ht))).analyticAt

theorem analyticAt_position {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : AnalyticAt ℝ (p.position j) t :=
  (contDiffAt_partialSum (p.analyticAt_entries ht).contDiffAt j).analyticAt

theorem contDiffAt_entries {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffAt ℝ 2 p.entries t :=
  (p.analyticAt_entries ht).contDiffAt

theorem contDiffAt_position {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffAt ℝ 2 (p.position j) t :=
  (p.analyticAt_position j ht).contDiffAt

theorem hasDerivAt_position {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivAt (p.position j) (p.velocity j t) t :=
  ((p.contDiffAt_position j ht).differentiableAt (by norm_num)).hasDerivAt

theorem contDiffAt_velocity {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiffAt ℝ 1 (p.velocity j) t :=
  (p.contDiffAt_position j ht).derivWithin (by norm_num)

theorem velocity_at_zero {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) {j : ℕ} (hj : j ≤ n) :
    p.velocity j 0 = rowScale a j := by
  have hd := ((contDiffAt_partialSum (p.smooth 0 ⟨le_rfl, p.time_pos.le⟩) j).differentiableAt
    (by norm_num)).hasDerivAt
  have h := ((hasDerivAt_id (0 : ℝ)).mul hd).const_add (partialSum a j)
  have he : HasDerivAt (fun t : ℝ => partialSum a j + t * partialSum (p.displacement t) j)
      (rowScale a j) 0 := by
    have hderiv : 1 * partialSum (p.displacement 0) j +
        0 * deriv (fun t => partialSum (p.displacement t) j) 0 = rowScale a j := by
      rw [one_mul, zero_mul, add_zero, p.initial j hj]
    rw [← hderiv]
    exact h
  rw [velocity, show p.position j = _ from funext (p.position_eq j)]
  exact he.deriv

def restrictPrefix {n k : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hk : k ≤ n) : Path (takePrefix a hk) T where
  displacement t := takePrefix (p.displacement t) hk
  time_pos := p.time_pos
  time_le_one := p.time_le_one
  smooth t ht := contDiffAt_pi.2 fun i => contDiffAt_pi.1 (p.smooth t ht) (Fin.castLE hk i)
  initial j hj := by
    rw [partialSum_takePrefix _ hk hj, rowScale_takePrefix _ hk hj]
    exact p.initial j (hj.trans hk)
  ordered t ht := by
    rw [← takePrefix_add_smul]
    exact orderedDeformation_takePrefix (p.ordered t ht) hk
  phi_zero t ht j hj hjk := by
    rw [← takePrefix_add_smul, takePrefix_takePrefix, takePrefix_takePrefix]
    exact p.phi_zero t ht j hj (hjk.trans hk)

theorem prefix_entries {n k : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hk : k ≤ n) (t : ℝ) :
    (p.restrictPrefix hk).entries t = takePrefix (p.entries t) hk := by
  exact (takePrefix_add_smul _ _ _ _).symm

theorem prefix_position {n k j : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (hk : k ≤ n) (hj : j ≤ k) :
    (p.restrictPrefix hk).position j = p.position j := by
  funext t
  simp only [position, prefix_entries, partialSum_takePrefix _ hk hj]

theorem motion_top {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T)
    (ha : Calibrated a) (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    p.velocity (n + 1) t * D (p.entries t) = 2 * t * P (p.entries t) ∧ 0 < D (p.entries t) := by
  have hb := ((p.contDiffAt_entries (Ioc_subset_Icc_self ht)).differentiableAt (by norm_num)).hasDerivAt
  have hv := (hasDerivAt_partialSum hb (n + 1)).deriv
  have hord : OrderedDeformation a (p.entries t) := p.ordered t ht
  have hprev (i : Fin n) : Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t
      (takePrefix (p.entries t) (Nat.succ_le_succ i.isLt.le)) = 0 :=
    p.phi_zero t ht (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le)
  have h := hasDerivAt_phi ha ha' hb (hasDerivAt_id t) hord
  simp only [id_eq, hprev, mul_zero, Finset.sum_const_zero, add_zero, mul_one] at h
  have hzero : HasDerivWithinAt (fun s => Phi a s (p.entries s)) 0 (Ioc 0 T) t := by
    apply (hasDerivWithinAt_const t (Ioc 0 T) (0 : ℝ)).congr_of_mem _ ht
    intro s hs
    exact p.phi_zero s hs (n + 1) (Nat.succ_pos _) le_rfl
  have hU := uniqueDiffOn_Ioc 0 T t ht
  have he := h.hasDerivWithinAt.derivWithin hU
  rw [hzero.derivWithin hU, ← hv] at he
  exact ⟨sub_eq_zero.1 he.symm, deformed_D_pos ha ha' hord⟩

theorem motion {n j : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T)
    (ha : Calibrated a) (ha' : StrictlySorted a) (hj : j ≤ n) (hj0 : 0 < j) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    p.velocity j t * D (takePrefix (p.entries t) hj) = 2 * t * P (takePrefix (p.entries t) hj) ∧
      0 < D (takePrefix (p.entries t) hj) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  have h := (p.restrictPrefix hj).motion_top (ha.takePrefix hj) (ha'.takePrefix hj) ht
  simpa only [velocity, prefix_position p hj le_rfl, prefix_entries] using h

theorem entries_snoc_displacement {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ}
    (p : Path (takePrefix a (Nat.le_succ n)) T) (t w : ℝ) :
    a + t • Fin.snoc (p.displacement t) w =
      Fin.snoc (p.entries t) (a (Fin.last n) + t * w) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [smul_eq_mul]
  | cast i => simp only [Pi.add_apply, Pi.smul_apply, Fin.snoc_castSucc, entries, smul_eq_mul, takePrefix]; rfl

/-- The first row is defined throughout the unit interval. -/
theorem singleton {a : Coordinates 1} (ha : Calibrated a) (ha0 : a 0 = 1) :
    ∃ p : Path a 1, ∀ t, p.position 1 t = 1 + t * Real.sqrt 2 := by
  let z (_ : ℝ) : Coordinates 1 := fun _ => Real.sqrt 2
  have ha' : StrictlySorted a :=
    ⟨fun i => by rw [Subsingleton.elim i (0 : Fin 1), ha0]; exact zero_lt_one,
      fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩
  have hZ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hord (t : ℝ) (ht : 0 < t) : OrderedDeformation a (a + t • z t) := by
    have hgt (i : Fin 1) : a i < (a + t • z t) i := by
      change a i < a i + t * Real.sqrt 2
      linarith [mul_pos ht hZ]
    exact ⟨⟨fun i => (ha'.1 i).trans (hgt i), fun i j hij => (hij.ne (Subsingleton.elim i j)).elim⟩, hgt⟩
  have hsum : partialSum a 1 = 1 := by simp [partialSum, ha0]
  have hsum' (t : ℝ) : partialSum (z t) 1 = Real.sqrt 2 := by simp [partialSum, z]
  let p : Path a 1 :=
    { displacement := z
      time_pos := zero_lt_one
      time_le_one := le_rfl
      smooth := fun _ _ => contDiffAt_const
      initial := by
        intro j hj
        have he : j = 0 ∨ j = 1 := by omega
        rcases he with rfl | rfl
        · simp only [partialSum_zero, rowScale_zero]
        · rw [hsum' 0, rowScale, hsum, mul_one]
      ordered := fun t ht => hord t ht.1
      phi_zero := by
        intro t ht j hj hj'
        have he : j = 1 := by omega
        subst j
        change Phi a t (a + t • z t) = 0
        rw [phi_one_entry ha ha' (hord t ht.1)]
        change (a 0 + t * Real.sqrt 2 - a 0)^2 / 2 - t^2 = 0
        rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring }
  refine ⟨p, fun t => ?_⟩
  rw [position_eq, hsum]
  exact congrArg (fun v => 1 + t * v) (hsum' t)

/-- On a shorter interval, the next row can be added while keeping all
the previous scaled displacements. -/
theorem start_next {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {T : ℝ} (p : Path (takePrefix a (Nat.le_succ n)) T) :
    ∃ U ≤ T, ∃ q : Path a U,
      ∀ t, takePrefix (q.displacement t) (Nat.le_succ n) = p.displacement t := by
  have hstart (j : ℕ) (hj : j ≤ n) : partialSum (p.displacement 0) j = rowScale a j := by
    rw [p.initial j hj, rowScale_takePrefix _ (Nat.le_succ n) hj]
  obtain ⟨ell, h0, hd, hloc⟩ := path_start ha ha' (p.smooth 0 ⟨le_rfl, p.time_pos.le⟩) hstart
  let z (t : ℝ) : Coordinates (n + 1) := Fin.snoc (p.displacement t) (ell t - partialSum (p.displacement t) n)
  have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffAt ℝ ω ell t ∧
      OrderedDeformation a (a + t • z t) ∧ Phi a t (a + t • z t) = 0 :=
    ((hd.eventually (by simp)).filter_mono nhdsWithin_le_nhds).and hloc
  obtain ⟨δ, hδ, hloc'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hboth
  let U := min T δ
  have hU : 0 < U := lt_min p.time_pos hδ
  have hUT : U ≤ T := min_le_left _ _
  have hUδ : U ≤ δ := min_le_right _ _
  have hzcut (t : ℝ) : takePrefix (z t) (Nat.le_succ n) = p.displacement t :=
    takePrefix_snoc (p.displacement t) (ell t - partialSum (p.displacement t) n) le_rfl
  have hbcut (t : ℝ) : takePrefix (a + t • z t) (Nat.le_succ n) = p.entries t := by
    rw [takePrefix_add_smul, hzcut, entries]
  let q : Path a U :=
    { displacement := z
      time_pos := hU
      time_le_one := hUT.trans p.time_le_one
      smooth := by
        intro t ht
        have hp := p.smooth t ⟨ht.1, ht.2.trans hUT⟩
        have hEll : ContDiffAt ℝ ω ell t := by
          rcases ht.1.eq_or_lt with he | he
          · simpa only [← he] using hd
          · exact (hloc' ⟨he, ht.2.trans hUδ⟩).1
        exact contDiffAt_snoc hp (hEll.sub (contDiffAt_partialSum hp n))
      initial := by
        intro j hj
        rcases lt_or_eq_of_le hj with hj | rfl
        · exact (partialSum_append_prefix _ _ (Nat.le_of_lt_succ hj)).trans (hstart j (Nat.le_of_lt_succ hj))
        · change partialSum (Fin.snoc (p.displacement 0) (ell 0 - partialSum (p.displacement 0) n)) (n + 1) = _
          rw [partialSum_snoc_top, add_sub_cancel, h0]
      ordered := fun t ht => (hloc' ⟨ht.1, ht.2.trans hUδ⟩).2.1
      phi_zero := by
        intro t ht j hj hjn
        rcases lt_or_eq_of_le hjn with hjn | rfl
        · have hj' := Nat.le_of_lt_succ hjn
          rw [← takePrefix_takePrefix a (Nat.le_succ n) hj',
            ← takePrefix_takePrefix (a + t • z t) (Nat.le_succ n) hj', hbcut t]
          exact p.phi_zero t ⟨ht.1, ht.2.trans hUT⟩ j hj hj'
        · exact (hloc' ⟨ht.1, ht.2.trans hUδ⟩).2.2 }
  exact ⟨U, hUT, q, hzcut⟩

end Path

end

end SJA
