module

public import SJA.ContactWeights
public import SJA.LowerWall
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- The quotient of the integrated loss by the square of time, extended at zero. -/
def normalizedIntegratedOffset (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then f 0 else rowIntegratedOffset f t / t^2

theorem normalizedIntegratedOffset_zero (f : ℝ → ℝ) : normalizedIntegratedOffset f 0 = f 0 := by
  simp [normalizedIntegratedOffset]

theorem sq_mul_normalizedIntegratedOffset (f : ℝ → ℝ) (t : ℝ) :
    t^2 * normalizedIntegratedOffset f t = rowIntegratedOffset f t := by
  by_cases h : t = 0
  · subst t
    simp [rowIntegratedOffset]
  · rw [normalizedIntegratedOffset, ite_eq_right h]
    field_simp

theorem normalized_width_bounds {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ normalizedIntegratedOffset beta t ∧
      normalizedIntegratedOffset beta t ≤ beta t ∧ normalizedIntegratedOffset beta t ≤ 3 / 2 := by
  by_cases h : t = 0
  · subst t
    rw [normalizedIntegratedOffset_zero]
    norm_num [beta]
  · rw [normalizedIntegratedOffset, ite_eq_right h, rowIntegratedOffset_beta]
    have hsq : 0 < t^2 := sq_pos_of_ne_zero h
    have hJ := integratedWidth_bounds ht
    refine ⟨div_nonneg hJ.1 hsq.le, (div_le_iff₀ hsq).2 ?_, (div_le_iff₀ hsq).2 ?_⟩
    · nlinarith only [hJ.2, mul_le_mul_of_nonneg_left (min_le_left (beta t) (integratedWidth 1)) hsq.le]
    · have h := (min_le_right (beta t) (integratedWidth 1)).trans integratedWidth_one_lt.le
      nlinarith only [hJ.2, mul_le_mul_of_nonneg_left h hsq.le]

/-- Specialize the scalar lower-wall data to the last scale and the width integral. -/
def LowerWallData.ofRows {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) {t : ℝ}
    (ht : t ∈ Icc 0 1) : LowerWallData where
  n := n
  rank_ge := hn
  t := t
  time_mem := ht
  d := r.d n
  offset_lower := (r.d_four_gt hn).trans_le (r.d_mono (by omega) hn le_rfl)
  offset_upper := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply (sq_le_sq₀ (r.d_pos r.rank_pos le_rfl).le (by positivity)).1
    nlinarith [r.d_sq_lt r.rank_pos le_rfl, mul_nonneg (show 0 ≤ (n : ℝ) / 4 by positivity)
      (show 0 ≤ (n : ℝ) / 4 - 1 by linarith)]
  normalizedWidth := normalizedIntegratedOffset beta t
  width_nonneg := (normalized_width_bounds ht).1
  width_le_beta := (normalized_width_bounds ht).2.1
  width_le_three_halves := (normalized_width_bounds ht).2.2

theorem LowerWallData.ofRows_scale {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (ofRows r hn ht).s = r.scale n := (r.scale_eq n).symm

theorem LowerWallData.ofRows_velocity {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (ofRows r hn ht).v = r.scale n + t * (r.d n - beta t) := by
  unfold v
  rw [ofRows_scale]
  rfl

theorem LowerWallData.ofRows_position {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    (ofRows r hn ht).Z = (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n - integratedWidth t := by
  unfold Z
  rw [LowerWallData.ofRows_scale]
  change (r.scale n)^2 + 2 * r.scale n * t + t^2 * (r.d n - normalizedIntegratedOffset beta t) = _
  rw [mul_sub, sq_mul_normalizedIntegratedOffset, rowIntegratedOffset_beta]
  ring

/-- The actual position in (6.4) lies between the two wall positions when the
loss has stayed in the closed interval from zero to the tested time. -/
theorem row_position_envelope {δ : ℝ → ℝ} {s d t : ℝ} (ht : t ∈ Icc 0 1)
    (hc : ContinuousOn δ (Icc 0 t)) (hδ : ∀ x ∈ Icc 0 t, 0 ≤ δ x ∧ δ x ≤ beta x) :
    let Z := s^2 + 2 * t * s + t^2 * d
    Z - integratedWidth t ≤ Z - rowIntegratedOffset δ t ∧ Z - rowIntegratedOffset δ t ≤ Z := by
  exact ⟨sub_le_sub_left (rowIntegratedOffset_le_width ht hc (fun x hx => (hδ x hx).2)) _,
    sub_le_self _ (rowIntegratedOffset_nonneg ht.1 fun x hx => (hδ x hx).1)⟩

namespace CompleteRows

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

theorem normalized_loss_bounds {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ normalizedIntegratedOffset (rows.loss i) t ∧
      normalizedIntegratedOffset (rows.loss i) t ≤ normalizedIntegratedOffset beta t := by
  by_cases h : t = 0
  · subst t
    simp only [normalizedIntegratedOffset_zero]
    exact ⟨(rows.loss_bounds i hi hin 0 ht).1.le, (rows.loss_bounds i hi hin 0 ht).2.le⟩
  · simp only [normalizedIntegratedOffset, ite_eq_right h, rowIntegratedOffset_beta]
    exact ⟨div_nonneg (rows.J_nonneg hi hin ht) (sq_nonneg t),
      div_le_div_of_nonneg_right (sub_nonneg.1 (rows.J_difference_bounds hi hin ht).1) (sq_nonneg t)⟩

theorem normalized_loss_one {t : ℝ} (ht : t ∈ Icc 0 1) :
    normalizedIntegratedOffset (rows.loss 1) t = r.d 1 := by
  by_cases h : t = 0
  · subst t
    rw [normalizedIntegratedOffset_zero]
    exact rows.first_loss 0 ht
  · rw [normalizedIntegratedOffset, ite_eq_right h,
      rowIntegratedOffset_eq_mul_sq ht.1 (fun x hx => rows.first_loss x (Icc_subset_Icc_right ht.2 hx))]
    field_simp

/-- Assemble the cut hypotheses for Section 10 from the completed earlier row. -/
def lowerWallCut (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hsmall : i ≤ 5 → rows.loss i t ≤ r.d i) : LowerWallCut (LowerWallData.ofRows r hn ht) where
  i := i
  index_pos := hi
  index_lt := hin
  previousOffset := r.d i
  offset_pos := r.d_pos hi hin.le
  offset_sq_lt := r.d_sq_lt hi hin.le
  second_offset_lt := by
    intro he
    subst i
    change r.scale 2 - (2 : ℝ) < _
    linarith [r.scale_two_upper hin.le]
  large_offset_gt := fun h6 => (r.d_six_gt (h6.trans hin.le)).trans_le (r.d_mono (by omega) h6 hin.le)
  loss := rows.loss i t
  loss_nonneg := (rows.loss_bounds i hi hin t ht).1.le
  loss_le_beta := (rows.loss_bounds i hi hin t ht).2.le
  normalizedLoss := normalizedIntegratedOffset (rows.loss i) t
  normalizedLoss_nonneg := (rows.normalized_loss_bounds hi hin ht).1
  normalizedLoss_le_width := (rows.normalized_loss_bounds hi hin ht).2
  first_row := by
    intro h
    subst i
    exact ⟨rows.first_loss t ht, rows.normalized_loss_one ht⟩
  small_loss := hsmall
  gap_lower := by
    rw [LowerWallData.ofRows_scale]
    exact (rows.gap_bounds hi hin.le le_rfl).1
  gap_upper := (rows.gap_bounds hi hin.le le_rfl).2
  gap_square := rows.gap_square_bound hi hin le_rfl
  cancellation := by
    rw [LowerWallData.ofRows_scale]
    have hc := (LowerWallData.ofRows r hn ht).p_mul_identity
    rw [LowerWallData.ofRows_scale] at hc
    have h := rows.integral_cancellation hn hi hin ht (LowerWallData.ofRows r hn ht).p_pos.le hc
    have hnorm : t^2 * (normalizedIntegratedOffset beta t - normalizedIntegratedOffset (rows.loss i) t) =
        integratedWidth t - rows.J i t := by
      rw [mul_sub, sq_mul_normalizedIntegratedOffset, sq_mul_normalizedIntegratedOffset,
        rowIntegratedOffset_beta, J]
    change 2 * (r.scale n + t) * (r.d n - r.d i) -
      t^2 * (normalizedIntegratedOffset beta t - normalizedIntegratedOffset (rows.loss i) t) ≥ _
    rw [hnorm]
    exact h

theorem lowerWallCut_velocity (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ}
    (ht : t ∈ Icc 0 1) (hsmall : i ≤ 5 → rows.loss i t ≤ r.d i) :
    (rows.lowerWallCut hn hi hin ht hsmall).w = rows.velocity i t := by
  change ((i : ℝ) + r.d i) + t * (r.d i - rows.loss i t) = _
  rw [← r.scale_eq]
  rfl

theorem lowerWallCut_position (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ}
    (ht : t ∈ Icc 0 1) (hsmall : i ≤ 5 → rows.loss i t ≤ r.d i) :
    (rows.lowerWallCut hn hi hin ht hsmall).Y = rows.position i t := by
  change ((i : ℝ) + r.d i)^2 + 2 * t * ((i : ℝ) + r.d i) +
      t^2 * (r.d i - normalizedIntegratedOffset (rows.loss i) t) = _
  rw [← r.scale_eq, mul_sub, sq_mul_normalizedIntegratedOffset, position, J]
  ring

/-- Bound the difference of positions across consecutive rows and sum it
across a cut, allowing the terminal position to be the actual last row. -/
theorem position_difference_bound {t X : ℝ} (ht : t ∈ Icc 0 1)
    (hX : X ≤ (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    X - rows.position i t ≤ ((n : ℝ) - i) * (2 * r.scale n + r.d n + 2 * t) := by
  let pos (j : ℕ) := if j = n then X else rows.position j t
  let B := 2 * r.scale n + r.d n + 2 * t
  have hpos (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      pos j ≤ (r.scale j)^2 + 2 * t * r.scale j + t^2 * r.d j := by
    by_cases h : j = n
    · subst j
      simpa [pos] using hX
    · simp only [pos, ite_eq_right h, position]
      linarith [rows.J_nonneg hj (lt_of_le_of_ne hjn h) ht]
  have hscale (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : r.scale j ≤ r.scale n := by
    have he := r.scale_dist hj hjn le_rfl
    have hcast : (j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  have hstep (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) : pos (j + 1) - pos j ≤ B := by
    have he := rows.endpoint j hj hjn
    change _ = (r.scale j)^2 + 2 * r.scale j + r.d j - rows.J j 1 at he
    have hJ := rows.J_le_one hj hjn ht
    have hj₁ : 1 ≤ j + 1 := by omega
    have hip := hpos (j + 1) hj₁ hjn
    have hposj : pos j = (r.scale j)^2 + 2 * t * r.scale j + t^2 * r.d j - rows.J j t := by
      simp only [pos, ite_eq_right hjn.ne, position]
    have hjS : r.scale j ≤ r.scale n - 1 := by
      linarith [r.scale_step hj hjn, hscale (j + 1) hj₁ hjn]
    have ht₂ : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
    have h₁ := mul_le_mul_of_nonneg_left (hscale (j + 1) hj₁ hjn) (show 0 ≤ 2 * t by linarith [ht.1])
    have h₂ := mul_le_mul_of_nonneg_left hjS (show 0 ≤ 2 * (1 - t) by linarith [ht.2])
    have h₃ := mul_le_mul_of_nonneg_left (r.d_mono hj₁ hjn le_rfl) (sq_nonneg t)
    have h₄ := mul_le_mul_of_nonneg_left (r.d_mono hj hjn.le le_rfl) (sub_nonneg.2 ht₂)
    unfold B
    change _ - _ ≤ _
    rw [hposj]
    nlinarith only [he, hJ, hip, h₁, h₂, h₃, h₄]
  have hsum : ∀ j (hij : i ≤ j), j ≤ n → pos j - pos i ≤ ((j : ℝ) - i) * B := by
    intro j hij
    refine Nat.le_induction (motive := fun j _ => j ≤ n → pos j - pos i ≤ ((j : ℝ) - i) * B) ?_ ?_ j hij
    · intro _
      simp
    · intro j hij' ih hjn
      have h := hstep j (hi.trans hij') hjn
      push_cast
      nlinarith only [h, ih (Nat.le_of_succ_le hjn)]
  simpa only [pos, ite_eq_left rfl, ite_eq_right hin.ne, B] using hsum n hin.le le_rfl

theorem translation_coefficient_upper (hn : 4 ≤ n) {t X : ℝ} (ht : t ∈ Icc 0 1)
    (hX : (LowerWallData.ofRows r hn ht).Z ≤ X)
    (hX' : X ≤ (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (i : ℝ) - (n : ℝ) * rows.position i t / X ≤ (n : ℝ) - i := by
  let a := LowerWallData.ofRows r hn ht
  have hX₀ : 0 < X := a.Z_pos.trans_le hX
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : a.s = r.scale n := LowerWallData.ofRows_scale r hn ht
  have hZ := a.Z_lower.trans hX
  rw [hsn] at hZ
  change r.scale n * (r.scale n + t) ≤ X at hZ
  have hd := r.d_pos r.rank_pos le_rfl
  have hscale := r.scale_eq n
  have hbound : (n : ℝ) * (2 * r.scale n + r.d n + 2 * t) ≤ 2 * X := by
    have he : 2 * r.scale n * (r.scale n + t) - (n : ℝ) * (2 * r.scale n + r.d n + 2 * t) =
        r.d n * ((n : ℝ) + 2 * r.d n + 2 * t) := by rw [hscale]; ring
    have hh := mul_nonneg hd.le (show 0 ≤ (n : ℝ) + 2 * r.d n + 2 * t by linarith [ht.1])
    linarith
  have hk : 0 ≤ (n : ℝ) - i := by
    have hc : (i : ℝ) ≤ n := by exact_mod_cast hin.le
    linarith
  have hgap := rows.position_difference_bound ht hX' hi hin
  have hh := mul_le_mul_of_nonneg_left hgap hn₀.le
  have hh' := mul_le_mul_of_nonneg_left hbound hk
  have hdiv : ((n : ℝ) * rows.position i t) / X ≥ (2 * (i : ℝ) - n) := by
    apply (le_div_iff₀ hX₀).2
    nlinarith only [hh, hh']
  linarith

end CompleteRows

section LowerContact

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (hn : 4 ≤ n)

/-- The strict force comparison of Section 10, with all gap, cancellation,
and coefficient bounds obtained from the completed earlier rows. -/
theorem lowerWall_force_gt_of_completeRows {t X : ℝ} (ht : t ∈ Icc 0 1)
    (weights : ContactWeights rows t X (LowerWallData.ofRows r hn ht).v)
    (hX : (LowerWallData.ofRows r hn ht).Z ≤ X)
    (hX' : X ≤ (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n)
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.loss i t ≤ r.d i) :
    (LowerWallData.ofRows r hn ht).theta < velocityForce weights.weight
      (fun j => rows.velocity (earlierRank j) t) (fun j => rows.position (earlierRank j) t)
      (LowerWallData.ofRows r hn ht).v X := by
  let a := LowerWallData.ofRows r hn ht
  let cuts (j : Fin (n - 1)) : LowerWallCut a := rows.lowerWallCut hn
    (earlierRank_pos j) (earlierRank_lt (n := n) j) ht
    (hsmall _ (earlierRank_pos j) (earlierRank_lt (n := n) j))
  have hi (j : Fin (n - 1)) : (cuts j).i = earlierRank j := rfl
  have hv (j : Fin (n - 1)) : (cuts j).w = rows.velocity (earlierRank j) t :=
    rows.lowerWallCut_velocity hn (earlierRank_pos j) (earlierRank_lt (n := n) j) ht _
  have hY (j : Fin (n - 1)) : (cuts j).Y = rows.position (earlierRank j) t :=
    rows.lowerWallCut_position hn (earlierRank_pos j) (earlierRank_lt (n := n) j) ht _
  have ha_n : a.n = n := rfl
  have ha_t : a.t = t := rfl
  have hω (j : Fin (n - 1)) : 0 ≤ weights.weight j := (weights.weight_pos j).le
  have hcoef (j : Fin (n - 1)) :
      0 ≤ (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ∧
        (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ≤ (a.n : ℝ) - (cuts j).i := by
    rw [hi, hY]
    exact ⟨weights.order j, rows.translation_coefficient_upper hn ht hX hX'
      (earlierRank_pos j) (earlierRank_lt (n := n) j)⟩
  have htrans : (∑ j, weights.weight j * translationTerm a.n (cuts j).i a.t a.v (cuts j).w X (cuts j).Y) =
      translationBaseline a.n a.t a.v X := by
    simpa only [hi, hv, hY, ha_n, ha_t] using weights.translation
  have hdil : ∑ j, weights.weight j * (X - (cuts j).Y) = 2 * ((a.n : ℝ) - 1) := by
    simpa only [hY, ha_n] using weights.dilation
  have hterm := lowerWall_weighted_comparison a cuts weights.weight hX hω hcoef htrans
  have hsum := contact_sum_identity weights.weight (fun j => (cuts j).w) (fun j => (cuts j).Y)
    a.n a.v X a.Z a.v_pos.ne' (fun j => (cuts j).w_pos.ne') hdil
  have hnonneg : 0 ≤ (X - a.Z) * ∑ j, weights.weight j * (2 - (cuts j).w / a.v) :=
    mul_nonneg (sub_nonneg.2 hX) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hω j) (sub_nonneg.2 (cuts j).ratio_le_two))
  simp only [hv, hY] at hsum hterm hnonneg
  linarith

/-- The inward lower-wall derivative in rank at least four at positive time. -/
theorem lower_wall_contact_of_completeRows {t X v' : ℝ} (ht : t ∈ Icc 0 1) (ht₀ : 0 < t)
    (weights : ContactWeights rows t X (LowerWallData.ofRows r hn ht).v)
    (hX : (LowerWallData.ofRows r hn ht).Z ≤ X)
    (hX' : X ≤ (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n)
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.loss i t ≤ r.d i)
    (hode : let v := (LowerWallData.ofRows r hn ht).v
      t * v' = v - v^2 * (v + 2 * t) / X + 2 * t * v^2 / X *
        velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
          (fun j => rows.position (earlierRank j) t) v X) :
    r.d n - beta t - t * (11 / (5 - 3 * t)^2) < v' := by
  let a := LowerWallData.ofRows r hn ht
  let ψ := velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
    (fun j => rows.position (earlierRank j) t) a.v X
  have hforce : a.theta < ψ := lowerWall_force_gt_of_completeRows rows hn ht weights hX hX' hsmall
  rw [a.theta_eq_contactTheta (show 0 < a.t from ht₀)] at hforce
  have hw : a.v - t * (a.alpha - a.zeta) = a.s + t * a.zeta := by
    change a.v - a.t * (a.alpha - a.zeta) = a.s + a.t * a.zeta
    unfold LowerWallData.v
    ring
  have hv := a.v_pos
  have hX₀ := a.Z_pos.trans_le hX
  change t * v' = a.v - a.v^2 * (a.v + 2 * t) / X + 2 * t * a.v^2 / X * ψ at hode
  have he := contact_derivative_identity (Z := a.Z) ht₀.ne' hv.ne' hX₀.ne' hw hode
  have hχ : 0 ≤ a.s + t * a.zeta := by
    have := a.s_pos
    have ht' : 0 ≤ a.t := ht.1
    unfold LowerWallData.zeta
    positivity
  change a.alpha - a.zeta < v'
  apply sub_pos.1
  apply (mul_pos_iff_of_pos_left (mul_pos ht₀ hX₀)).1
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.2 hforce))
    (mul_nonneg (sub_nonneg.2 hX) hχ)

include hn in
theorem lower_wall_initial_slope_of_completeRows {v' : ℝ}
    (weights : ContactWeights rows 0 ((r.scale n)^2) (r.scale n))
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.loss i 0 ≤ r.d i)
    (hinit : v' = (2 / 3) * velocityForce weights.weight (fun j => rows.velocity (earlierRank j) 0)
      (fun j => rows.position (earlierRank j) 0) (r.scale n) ((r.scale n)^2)) : r.d n - beta 0 < v' := by
  let ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
  let a := LowerWallData.ofRows r hn ht
  have hV : a.v = r.scale n := by rw [LowerWallData.ofRows_velocity]; ring
  have hZ : a.Z = (r.scale n)^2 := by
    rw [LowerWallData.ofRows_position]
    simp [integratedWidth]
  have ha := lowerWall_force_gt_of_completeRows rows hn ht
    (weights.castVelocity hV.symm) hZ.le (by simp) hsmall
  have hΘ : a.theta = (3 / 2) * (r.d n - beta 0) := a.theta_at_zero rfl
  rw [hΘ] at ha
  rw [ContactWeights.castVelocity_weight, hV] at ha
  linarith

end LowerContact

end

end SJA
