module

public import SJA.ContactWeights
public import SJA.SmallRows
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

namespace CompleteRows

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

@[simp] theorem velocity_zero (j : ℕ) : rows.velocity j 0 = r.scale j := by simp [velocity]

@[simp] theorem position_zero (j : ℕ) : rows.position j 0 = (r.scale j)^2 := by
  simp [position, J, rowIntegratedOffset]

theorem scale_le_velocity_of_loss_le {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : rows.loss j t ≤ r.d j) :
    r.scale j ≤ rows.velocity j t :=
  le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.2 h))

end CompleteRows

theorem integral_row_velocity {s d : ℝ} {δ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hδ : ContinuousOn δ (Icc 0 t)) :
    (∫ x in (0 : ℝ)..t, 2 * (s + x * (d - δ x))) = 2 * t * s + t^2 * d - rowIntegratedOffset δ t := by
  let f (_ : ℝ) := 2 * s
  let g (x : ℝ) := (2 * d) * x
  let h (x : ℝ) := 2 * (x * δ x)
  have hf : IntervalIntegrable f volume 0 t := intervalIntegrable_const
  have hg : IntervalIntegrable g volume 0 t := (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hh : IntervalIntegrable h volume 0 t :=
    (continuousOn_const.mul (continuousOn_id.mul hδ)).intervalIntegrable_of_Icc ht
  calc
    _ = ∫ x in (0 : ℝ)..t, f x + g x - h x := by
      apply intervalIntegral.integral_congr
      intro x _
      unfold f g h
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hf.add hg) hh, intervalIntegral.integral_add hf hg]
      unfold f g h rowIntegratedOffset
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id]
      simp only [sub_zero, smul_eq_mul]
      ring

namespace CompleteRows

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

theorem position_eq_integral_velocity {j : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hδ : ContinuousOn (rows.loss j) (Icc 0 t)) :
    (∫ x in (0 : ℝ)..t, 2 * rows.velocity j x) = rows.position j t - rows.position j 0 := by
  rw [position_zero, position]
  simp only [velocity]
  rw [integral_row_velocity ht hδ]
  unfold J
  ring

/-- Continuity of the loss at zero determines the initial velocity derivative. -/
theorem initial_velocity_derivative {j : ℕ} {T q : ℝ} (hT : 0 < T)
    (hδ : ContinuousOn (rows.loss j) (Icc 0 T)) (hq : HasDerivAt (rows.velocity j) q 0) :
    q = r.d j - rows.loss j 0 := by
  have h₁ := hasDerivWithinAt_iff_tendsto_slope.1 (hq.hasDerivWithinAt (s := Icc 0 T))
  rw [Icc_sdiff_left] at h₁
  have h₂ := Tendsto.const_sub (r.d j) ((hδ 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self)
  have : (𝓝[Ioc (0 : ℝ) T] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hT]
    infer_instance
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, sub_zero, velocity_zero, velocity]
  have hx' : x ≠ 0 := (mem_Ioc.1 hx).1.ne'
  field_simp
  ring

def force (j : ℕ) (ω : Fin (j - 1) → ℝ) (t : ℝ) : ℝ :=
  velocityForce ω (fun i => rows.velocity (earlierRank i) t)
    (fun i => rows.position (earlierRank i) t) (rows.velocity j t) (rows.position j t)

theorem force_zero {j : ℕ} (hjn : j ≤ n) (ω : Fin (j - 1) → ℝ) :
    rows.force j ω 0 = (1 / 2) * ∑ i, ω i * (r.scale j - r.scale (earlierRank i))^2 := by
  unfold force velocityForce
  simp only [velocity_zero, position_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : 1 ≤ earlierRank i := earlierRank_pos i
  have hin : earlierRank i ≤ n := (earlierRank_lt i).le.trans hjn
  have hs : 0 < r.scale j := by
    rw [r.scale_eq j]
    exact add_pos_of_nonneg_of_pos (by positivity) (r.d_pos (hi.trans (earlierRank_lt i).le) hjn)
  have hsi : 0 < r.scale (earlierRank i) := by
    rw [r.scale_eq (earlierRank i)]
    exact add_pos_of_nonneg_of_pos (by positivity) (r.d_pos hi hin)
  rw [pow_two, mul_div_cancel_right₀ _ hs.ne', pow_two, mul_div_cancel_right₀ _ hsi.ne', pow_two]
  ring

end CompleteRows

/-- The velocity equation and its initial derivative for row `j` on `[0,T]`.
The positive weights refer to the rows strictly before `j`. -/
structure RowVelocityData {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (j : ℕ) (T : ℝ) where
  weight : ℝ → Fin (j - 1) → ℝ
  slope : ℝ → ℝ
  weight_pos : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, 0 < weight t i
  hasDerivAt_velocity : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (rows.velocity j) (slope t) t
  initial : slope 0 = (2 / 3) * rows.force j (weight 0) 0
  equation : ∀ t ∈ Ioc (0 : ℝ) T,
    let v := rows.velocity j t
    let Z := rows.position j t
    t * slope t = v - v^2 * (v + 2 * t) / Z + 2 * t * v^2 / Z * rows.force j (weight t) t

namespace RowVelocityData

variable {n j : ℕ} {r : OrdinaryRows n} {rows : CompleteRows r} {T : ℝ}
  (data : RowVelocityData rows j T)

theorem initial_eq_sum (hjn : j ≤ n) :
    data.slope 0 = (1 / 3) * ∑ i, data.weight 0 i * (r.scale j - r.scale (earlierRank i))^2 := by
  rw [data.initial, rows.force_zero hjn]
  ring

theorem initial_pos (hj : 2 ≤ j) (hjn : j ≤ n) (hT : 0 ≤ T) : 0 < data.slope 0 := by
  let : Nonempty (Fin (j - 1)) := ⟨⟨0, by omega⟩⟩
  rw [data.initial_eq_sum hjn]
  refine mul_pos (by norm_num) (Finset.sum_pos ?_ Finset.univ_nonempty)
  intro i _
  have hi := earlierRank_lt i
  have hgap := r.scale_step (earlierRank_pos i) (hi.trans_le hjn)
  have hscale := r.scale_dist (show 1 ≤ earlierRank i + 1 by omega) hi hjn
  have hi' : ((earlierRank i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hi
  exact mul_pos (data.weight_pos 0 ⟨le_rfl, hT⟩ i) (sq_pos_of_pos (by linarith only [hgap, hscale, hi']))

include data in
/-- The offset bound for one small row once it is known for its predecessors. -/
theorem small_row_loss_le (hj : 2 ≤ j) (hjn : j ≤ n) (hj₅ : j ≤ 5)
    (hT₀ : 0 < T) (hT : T ≤ 1) (hδ : ContinuousOn (rows.loss j) (Icc 0 T))
    (hprior : ∀ i, 1 ≤ i → i < j → ∀ t ∈ Icc (0 : ℝ) T, rows.loss i t ≤ r.d i)
    {t : ℝ} (ht : t ∈ Icc 0 T) : rows.loss j t ≤ r.d j := by
  rcases ht.1.eq_or_lt with he | ht₀
  · subst t
    have hq := rows.initial_velocity_derivative hT₀ hδ (data.hasDerivAt_velocity 0 ht)
    linarith only [hq, data.initial_pos hj hjn hT₀.le]
  let : Nonempty (Fin (j - 1)) := ⟨⟨0, by omega⟩⟩
  let s (i : Fin (j - 1)) := r.scale (earlierRank i)
  let d (i : Fin (j - 1)) := r.d (earlierRank i)
  have hs (i : Fin (j - 1)) : 1 ≤ s i ∧ s i + 1 < r.scale j := by
    have hi := earlierRank_pos i
    have hij := earlierRank_lt i
    have hi' : (1 : ℝ) ≤ earlierRank i := by exact_mod_cast hi
    have hij' : ((earlierRank i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hij
    have hscale := r.scale_eq (earlierRank i)
    have hg := r.scale_step hi (hij.trans_le hjn)
    have hdist := r.scale_dist (show 1 ≤ earlierRank i + 1 by omega) hij hjn
    exact ⟨by linarith only [hscale, r.d_pos hi (hij.le.trans hjn), hi'],
      by linarith only [hg, hdist, hij']⟩
  have hd (i : Fin (j - 1)) : 0 ≤ d i ∧ d i < 1 := by
    have hi := earlierRank_pos i
    have hij := earlierRank_lt i
    have h := r.d_pos hi (hij.le.trans hjn)
    have hsq := r.d_sq_lt hi (hij.le.trans hjn)
    have h₄ : (earlierRank i : ℝ) ≤ 4 := by exact_mod_cast (show earlierRank i ≤ 4 by omega)
    exact ⟨h.le, (sq_lt_sq₀ h.le (by norm_num)).1 (by nlinarith only [hsq, h₄])⟩
  have hw (u : ℝ) (hu : u ∈ Ioc 0 T) (i : Fin (j - 1)) :
      s i ≤ rows.velocity (earlierRank i) u ∧ rows.velocity (earlierRank i) u ≤ s i + u * d i := by
    have hi := earlierRank_pos i
    have hij := earlierRank_lt i
    have h := hprior _ hi hij u (Ioc_subset_Icc_self hu)
    have hδ₀ := (rows.loss_bounds _ hi (hij.trans_le hjn) u ⟨hu.1.le, hu.2.trans hT⟩).1.le
    exact ⟨rows.scale_le_velocity_of_loss_le hu.1.le h,
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hδ₀) hu.1.le)⟩
  have hY (u : ℝ) (hu : u ∈ Ioc 0 T) (i : Fin (j - 1)) :
      rows.position (earlierRank i) u ≤ (s i)^2 + 2 * u * s i + u^2 * d i :=
    sub_le_self _ (rows.J_nonneg (earlierRank_pos i) ((earlierRank_lt i).trans_le hjn) ⟨hu.1.le, hu.2.trans hT⟩)
  have hZ (u : ℝ) (hu : u ∈ Ioc 0 T) :
      (∫ x in (0 : ℝ)..u, 2 * rows.velocity j x) = rows.position j u - rows.position j 0 :=
    rows.position_eq_integral_velocity hu.1.le (hδ.mono (Icc_subset_Icc_right hu.2))
  have hstart := data.hasDerivAt_velocity 0 ⟨le_rfl, hT₀.le⟩
  rw [data.initial_eq_sum hjn] at hstart
  have hv := small_row_velocity_lower_bound_of_integral hT hs hd
    (fun x hx => (data.hasDerivAt_velocity x hx).continuousAt.continuousWithinAt)
    (rows.velocity_zero j) (rows.position_zero j) hZ data.weight_pos hw hY hstart
    (fun u hu => ⟨data.slope u, data.hasDerivAt_velocity u (Ioc_subset_Icc_self hu), data.equation u hu⟩)
    t ⟨ht₀, ht.2⟩
  unfold CompleteRows.velocity at hv
  exact (sub_pos.1 ((mul_pos_iff_of_pos_left ht₀).1 (by linarith only [hv]))).le

end RowVelocityData

/-- Lemma 9.3 for the initial rows of Proposition 6.3. The terminal row
may be unfinished, and the cutoff can be smaller than the ambient rank. -/
theorem small_rows_loss_le {n m : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    (hm : m ≤ n) (hm₅ : m ≤ 5) {T : ℝ} (hT₀ : 0 < T) (hT : T ≤ 1)
    (hδ : ∀ j, 1 ≤ j → j ≤ m → ContinuousOn (rows.loss j) (Icc 0 T))
    (hode : ∀ j, 2 ≤ j → j ≤ m → RowVelocityData rows j T) :
    ∀ j, 1 ≤ j → j ≤ m → ∀ t ∈ Icc (0 : ℝ) T, rows.loss j t ≤ r.d j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjm t ht
    by_cases he : j = 1
    · subst j
      exact (rows.first_loss t ⟨ht.1, ht.2.trans hT⟩).le
    have hj₂ : 2 ≤ j := by omega
    exact (hode j hj₂ hjm).small_row_loss_le hj₂ (hjm.trans hm) (hjm.trans hm₅) hT₀ hT
      (hδ j hj hjm) (fun i hi hij => ih i hij hi (hij.le.trans hjm)) ht

theorem small_rows_integrated_loss_le {n m : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    (hm : m ≤ n) (hm₅ : m ≤ 5) {T : ℝ} (hT₀ : 0 < T) (hT : T ≤ 1)
    (hδ : ∀ j, 1 ≤ j → j ≤ m → ContinuousOn (rows.loss j) (Icc 0 T))
    (hode : ∀ j, 2 ≤ j → j ≤ m → RowVelocityData rows j T)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rows.J j t ≤ t^2 * r.d j := by
  rw [mul_comm]
  exact rowIntegratedOffset_le_const_sq ht.1 ((hδ j hj hjm).mono (Icc_subset_Icc_right ht.2))
    (fun x hx => small_rows_loss_le rows hm hm₅ hT₀ hT hδ hode j hj hjm x ⟨hx.1, hx.2.trans ht.2⟩)

end

end SJA
