module

public import SJA.ContactWeights
public import SJA.UpperWallCut
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

noncomputable section

namespace CompleteRows

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

theorem velocity_pos {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 < rows.velocity i t := by
  by_cases h : i = 1
  · subst i
    simp [velocity, rows.first_loss t ht, r.scale_one, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  · have hi₂ : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have hδ : rows.loss i t < 2 := (rows.loss_bounds i hi hin t ht).2.trans_le (beta_bounds ht).2
    have hδ₀ := (rows.loss_bounds i hi hin t ht).1
    have htd := mul_nonneg ht.1 (r.d_pos hi hin.le).le
    have htb := mul_le_mul_of_nonneg_right ht.2 hδ₀.le
    rw [velocity, r.scale_eq i]
    linarith [r.d_pos hi hin.le, htd, htb]

theorem velocity_lt_upperWall {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rows.velocity i t < upperWallVelocity r t := by
  have hscale := r.scale_dist hi hin.le le_rfl
  have hir : (i : ℝ) < n := by exact_mod_cast hin
  have h := (sub_le_self _ (rows.loss_bounds i hi hin t ht).1.le).trans (r.d_mono hi hin.le le_rfl)
  exact add_lt_add_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left h ht.1)

theorem velocity_le_upperWall {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rows.velocity i t ≤ upperWallVelocity r t := (rows.velocity_lt_upperWall hi hin ht).le

theorem two_le_position {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    2 ≤ rows.position i t := by
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hscale := r.scale_dist (show 1 ≤ 1 by rfl) hi hin.le
  norm_num at hscale
  rw [r.scale_one] at hscale
  have hs : Real.sqrt 2 ≤ r.scale i := by linarith only [hscale, hi₁]
  have hs₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs₂ := (sq_le_sq₀ (Real.sqrt_nonneg _) (r.scale_nonneg i hin.le)).2 hs
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs₂
  have hJ := (rows.J_difference_bounds hi hin ht).1
  have hbound := (integratedWidth_bounds ht).2.trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (beta_bounds ht).2) (sq_nonneg t))
  have ht' := mul_nonneg ht.1 (sub_nonneg.2 (ht.2.trans (hs₁.trans hs)))
  have hd := mul_nonneg (sq_nonneg t) (r.d_pos hi hin.le).le
  unfold position
  nlinarith only [hs₂, hJ, hbound, ht', hd]

end CompleteRows

private theorem upperWallVelocity_pos {n : ℕ} (r : OrdinaryRows n) {t : ℝ} (ht : 0 ≤ t) :
    0 < upperWallVelocity r t := by
  have hd := r.d_pos r.rank_pos le_rfl
  have hn : (0 : ℝ) ≤ n := by positivity
  unfold upperWallVelocity
  rw [r.scale_eq n]
  positivity

private theorem UpperWallParameters.ofRows_d {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) :
    (ofRows r hn).d = r.d n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (r.d n / (n : ℝ)) / (1 / (n : ℝ)) = r.d n
  field_simp

private theorem UpperWallParameters.ofRows_Θ {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) {t : ℝ}
    (ht : 0 < t) : (ofRows r hn).Θ t =
      contactTheta t (upperWallVelocity r t) (upperWallPosition r t) (r.scale n) := by
  let p := ofRows r hn
  have hr : p.r ≠ 0 := p.r_pos.ne'
  have hν : p.ν t ≠ 0 := (p.ν_pos ht.le).ne'
  have hv : 0 < p.v t := div_pos (p.ν_pos ht.le) p.r_pos
  have hv_eq : p.v t = upperWallVelocity r t := ofRows_v r hn t
  have ha : p.a / p.r = r.scale n := by
    simpa [v, ν, upperWallVelocity] using ofRows_v r hn 0
  have hd : p.h / p.r = r.d n := ofRows_d r hn
  have hs : 0 < r.scale n := by simpa [upperWallVelocity] using upperWallVelocity_pos r (t := 0) le_rfl
  change p.Θ t = _
  have hZ : upperWallPosition r t = (r.scale n)^2 + 2 * r.scale n * t + t^2 * r.d n := by
    unfold upperWallPosition
    ring
  rw [hZ, upperWallVelocity, upperTheta_formula hs (r.d_pos r.rank_pos le_rfl).le ht]
  change p.Θ t = (3 / 2) * r.d n - t * r.d n * (r.d n - 1) *
    ((3 / 2) * r.scale n + t * r.d n) / (upperWallVelocity r t)^2
  rw [← hv_eq, ← ha, ← hd]
  unfold Θ C d κ v
  field_simp
  rw [ν]
  ring

section LargeContact

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (hn : 4 ≤ n)

/-- The strict upper-wall force bound in ranks at least four, using the ordinary
and completed rows, the weight identities, and the integrated small-row bound. -/
theorem upperWall_force_lt_of_completeRows {t X : ℝ} (ht : t ∈ Icc 0 1)
    (weights : ContactWeights rows t X (upperWallVelocity r t)) (hX : 0 < X)
    (hwall : X ≤ upperWallPosition r t)
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.J i t ≤ t^2 * r.d i) :
    velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
      (fun j => rows.position (earlierRank j) t) (upperWallVelocity r t) X <
      (UpperWallParameters.ofRows r hn).Θ t := by
  let p := UpperWallParameters.ofRows r hn
  let v := upperWallVelocity r t
  let Z := upperWallPosition r t
  let w (j : Fin (n - 1)) := rows.velocity (earlierRank j) t
  let Y (j : Fin (n - 1)) := rows.position (earlierRank j) t
  have hv : 0 < v := upperWallVelocity_pos r ht.1
  have hv_eq : p.v t = v := UpperWallParameters.ofRows_v r hn t
  have hZ_eq : p.Z t = Z := UpperWallParameters.ofRows_Z r hn t
  have hn_eq : p.rank = (n : ℝ) := UpperWallParameters.ofRows_rank r hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' := hn₀.ne'
  have hw (j : Fin (n - 1)) : 0 < w j ∧ w j ≤ v :=
    ⟨rows.velocity_pos (earlierRank_pos j) (earlierRank_lt j) ht,
      rows.velocity_le_upperWall (earlierRank_pos j) (earlierRank_lt j) ht⟩
  have hY (j : Fin (n - 1)) : 0 ≤ Y j := by
    have := rows.two_le_position (earlierRank_pos j) (earlierRank_lt j) ht
    exact (by norm_num : (0 : ℝ) ≤ 2).trans this
  have hω (j : Fin (n - 1)) : 0 ≤ weights.weight j := (weights.weight_pos j).le
  have hcut (j : Fin (n - 1)) : contactTerm v Z (w j) (Y j) + p.θ t * (Z - Y j) <
      2 * p.F t * translationTerm n (earlierRank j) t v (w j) Z (Y j) := by
    let i := earlierRank j
    let x := (i : ℝ) / (n : ℝ)
    let G := upperWallPositionRatio rows i t
    have hi : 1 ≤ i := earlierRank_pos j
    have hin : i < n := earlierRank_lt j
    have hi₀ : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hin' : (i : ℝ) < n := by exact_mod_cast hin
    have hx₀ : 0 < x := div_pos hi₀ hn₀
    have hx : x < 1 := (div_lt_one hn₀).2 hin'
    have he : (i : ℝ) * p.r = x := by simp [p, UpperWallParameters.ofRows, x, div_eq_mul_inv]
    have hxN : x * (n : ℝ) = i := div_mul_cancel₀ _ hn'
    have hGlo := upperWall_positions rows hn hi hin ht (hsmall i hi hin)
    have hGhi : G ≤ p.rank * p.S t := by
      have horder : (n : ℝ) * Y j / X ≤ i := sub_nonneg.1 (weights.order j)
      have hleft := (div_le_iff₀ hX).1 horder
      have hYx : Y j ≤ x * X := by
        apply le_of_mul_le_mul_left _ hn₀
        nlinarith only [hleft, congrArg (fun q : ℝ => q * X) hxN]
      have hYz := hYx.trans (mul_le_mul_of_nonneg_left hwall hx₀.le)
      have hscale : p.rank * p.S t = Z / (n : ℝ) := by
        rw [← hZ_eq, hn_eq]
        change (n : ℝ) * p.S t = (p.S t / (1 / (n : ℝ))^2) / (n : ℝ)
        field_simp
      rw [hscale]
      change (Y j - x^2 * Z) / ((i : ℝ) * (1 - x)) ≤ Z / (n : ℝ)
      apply (div_le_iff₀ (mul_pos hi₀ (sub_pos.2 hx))).2
      change _ ≤ (Z / (n : ℝ)) * ((i : ℝ) * (1 - x))
      rw [show (Z / (n : ℝ)) * ((i : ℝ) * (1 - x)) = x * Z - x^2 * Z by unfold x; ring]
      exact sub_le_sub_right hYz _
    have hYeq : Y j = x^2 * Z + (i : ℝ) * (1 - x) * G := by
      have hD := (mul_pos hi₀ (sub_pos.2 hx)).ne'
      change Y j = x^2 * Z + (i : ℝ) * (1 - x) * ((Y j - x^2 * Z) / ((i : ℝ) * (1 - x)))
      rw [mul_div_cancel₀ _ hD]
      ring
    have hGlower : p.R t + p.c * ((i : ℝ) * p.r) + upperWallMargin i t p.h / (i : ℝ) ≤ G := by
      rw [he, UpperWallParameters.ofRows_c r hn]
      exact hGlo
    have hx' : (i : ℝ) * p.r < 1 := by rwa [he]
    have hy : Y j = ((i : ℝ) * p.r)^2 * p.Z t + (i : ℝ) * (1 - (i : ℝ) * p.r) * G := by
      rw [he, hZ_eq]
      exact hYeq
    have h := p.cut_test ht hi (hw j).1 hx' hGhi hGlower hy
    rwa [hv_eq, hZ_eq, hn_eq] at h
  have htrans := upper_wall_translation_bound hn₀.le ht.1 hv hX hwall hw hY hω weights.translation
  have hdil := upper_wall_dilation_bound hwall hω weights.dilation
  have hscalar := p.scalar_test ht
  unfold UpperWallParameters.Ξ at hscalar
  rw [hn_eq, hv_eq, hZ_eq] at hscalar
  let : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  have hsum := upper_wall_reduction (p.F_pos ht) (p.theta_nonneg ht) weights.weight_pos
    htrans hdil hcut hscalar
  have he := contact_sum_identity weights.weight w Y n v X Z hv.ne' (fun j => (hw j).1.ne') weights.dilation
  have hcorrection : (X - Z) * ∑ j, weights.weight j * (2 - w j / v) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hwall)
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hω j) (sub_nonneg.2 ?_)
    exact ((div_le_one hv).2 (hw j).2).trans (by norm_num)
  linarith only [he, hsum, hcorrection]

include hn in
/-- The inward upper-wall derivative at positive time for ranks at least four. -/
theorem upper_wall_contact_of_completeRows {t X v' : ℝ} (ht : t ∈ Icc 0 1) (ht₀ : 0 < t)
    (weights : ContactWeights rows t X (upperWallVelocity r t)) (hX : 0 < X)
    (hwall : X ≤ upperWallPosition r t)
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.J i t ≤ t^2 * r.d i)
    (hode : let v := upperWallVelocity r t
      t * v' = v - v^2 * (v + 2 * t) / X + 2 * t * v^2 / X *
        velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
          (fun j => rows.position (earlierRank j) t) v X) : v' < r.d n := by
  let v := upperWallVelocity r t
  let Z := upperWallPosition r t
  have hv : 0 < v := upperWallVelocity_pos r ht.1
  have hforce := upperWall_force_lt_of_completeRows rows hn ht weights hX hwall hsmall
  rw [UpperWallParameters.ofRows_Θ r hn ht₀] at hforce
  have hsub : v - t * r.d n = r.scale n := by unfold v upperWallVelocity; ring
  have he := contact_derivative_identity (Z := Z) ht₀.ne' hv.ne' hX.ne' hsub hode
  have hprod : t * X * (v' - r.d n) < 0 := by
    rw [he]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hforce))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hwall) (r.scale_nonneg n le_rfl))
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (mul_pos ht₀ hX).le (sub_nonneg.2 h))) hprod

include hn in
/-- The strict upper-wall initial derivative bound in ranks at least four. -/
theorem upper_wall_initial_slope_of_completeRows {v' : ℝ}
    (weights : ContactWeights rows 0 (upperWallPosition r 0) (upperWallVelocity r 0))
    (hinit : v' = (2 / 3) * velocityForce weights.weight (fun j => rows.velocity (earlierRank j) 0)
      (fun j => rows.position (earlierRank j) 0) (upperWallVelocity r 0) (upperWallPosition r 0)) :
    v' < r.d n := by
  have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
  have hX : 0 < upperWallPosition r 0 := by
    have hs := upperWallVelocity_pos r (t := 0) le_rfl
    simp [upperWallVelocity] at hs
    simpa [upperWallPosition] using sq_pos_of_pos hs
  have h := upperWall_force_lt_of_completeRows rows hn ht weights hX le_rfl
    (fun _ _ _ _ => by simp [CompleteRows.J, rowIntegratedOffset])
  simp [UpperWallParameters.Θ, UpperWallParameters.ofRows_d r hn] at h
  linarith only [h, hinit]

end LargeContact

section SmallContact

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

theorem OrdinaryRows.small_scale_and_offset (r : OrdinaryRows n) (hn : 2 ≤ n) (hn' : n ≤ 3) :
    r.scale n < 378 / 100 ∧ r.d n < 78 / 100 := by
  rcases (show n = 2 ∨ n = 3 by omega) with h | h
  · subst n
    have hs := r.scale_two_upper le_rfl
    dsimp only [OrdinaryRows.d]
    norm_num
    constructor <;> linarith only [hs]
  · subst n
    have hs := r.scale_three_upper le_rfl
    dsimp only [OrdinaryRows.d]
    norm_num
    constructor <;> linarith only [hs]

private theorem upperWallPosition_lt_small (r : OrdinaryRows n) (hn : 2 ≤ n) (hn' : n ≤ 3)
    {t : ℝ} (ht : t ∈ Icc 0 1) : upperWallPosition r t < 49 / 2 := by
  have ⟨hs, hd⟩ := r.small_scale_and_offset hn hn'
  have hs₀ := r.scale_nonneg n le_rfl
  have hsq := (sq_lt_sq₀ hs₀ (by norm_num)).2 hs
  have hlinear := mul_le_mul_of_nonneg_right ht.2 hs₀
  have ht₂ : t^2 ≤ 1 := by nlinarith only [ht.2, mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
  have hterm := mul_le_mul_of_nonneg_right ht₂ (r.d_pos r.rank_pos le_rfl).le
  unfold upperWallPosition
  nlinarith only [hs, hd, hsq, hlinear, hterm]

/-- Section 11's small-rank upper-wall estimate, with the bounds on the
earlier positions and the strict comparison supplied by the row data. -/
theorem small_upperWall_force_lt_of_completeRows (hn : 2 ≤ n) (hn' : n ≤ 3)
    {t X : ℝ} (ht : t ∈ Icc 0 1) (weights : ContactWeights rows t X (upperWallVelocity r t))
    (hX : 0 < X) (hwall : X ≤ upperWallPosition r t) :
    velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
      (fun j => rows.position (earlierRank j) t) (upperWallVelocity r t) X < (3 / 2) * r.d n := by
  have hY (j : Fin (n - 1)) : 2 ≤ rows.position (earlierRank j) t ∧ rows.position (earlierRank j) t ≤ X := by
    refine ⟨rows.two_le_position (earlierRank_pos j) (earlierRank_lt j) ht, ?_⟩
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hin : (earlierRank j : ℝ) ≤ n := by exact_mod_cast (earlierRank_lt j).le
    have h := (div_le_iff₀ hX).1 (sub_nonneg.1 (weights.order j))
    apply le_of_mul_le_mul_left _ hn₀
    exact h.trans (mul_le_mul_of_nonneg_right hin hX.le)
  have hforce := small_upper_force_bound (upperWallVelocity_pos r ht.1)
    (hwall.trans_lt (upperWallPosition_lt_small r hn hn' ht))
    (fun j => rows.velocity_pos (earlierRank_pos j) (earlierRank_lt j) ht)
    (fun j => (weights.weight_pos j).le) hY weights.dilation
  have hlow := rowOffset_lower_small n r.scale r.scale_nonneg r.scale_two_lower
    (fun j hj hjn => r.scale_succ_sq j (by omega) hjn)
  apply hforce.trans_lt
  rcases (show n = 2 ∨ n = 3 by omega) with h | h
  · subst n
    have h₂ := hlow.1 le_rfl
    unfold OrdinaryRows.d
    norm_num at h₂ ⊢
    linarith only [h₂]
  · subst n
    have h₃ := hlow.2.1 le_rfl
    unfold OrdinaryRows.d
    norm_num at h₃ ⊢
    linarith only [h₃]

/-- The inward upper-wall derivative for ranks two and three. -/
theorem small_upper_wall_contact_of_completeRows (hn : 2 ≤ n) (hn' : n ≤ 3) {t X v' : ℝ}
    (ht : t ∈ Icc 0 1) (ht₀ : 0 < t) (weights : ContactWeights rows t X (upperWallVelocity r t))
    (hX : 0 < X) (hwall : X ≤ upperWallPosition r t)
    (hode : let v := upperWallVelocity r t
      t * v' = v - v^2 * (v + 2 * t) / X + 2 * t * v^2 / X *
        velocityForce weights.weight (fun j => rows.velocity (earlierRank j) t)
          (fun j => rows.position (earlierRank j) t) v X) : v' < r.d n := by
  have hs : 0 < r.scale n := by simpa [upperWallVelocity] using upperWallVelocity_pos r (t := 0) le_rfl
  have hZ : X ≤ (r.scale n)^2 + 2 * r.scale n * t + t^2 * r.d n := by
    convert hwall using 1
    unfold upperWallPosition
    ring
  exact small_upper_contact hs (r.d_pos r.rank_pos le_rfl).le
    ((r.small_scale_and_offset hn hn').2.le.trans (by norm_num)) ht₀ hX hZ
    (small_upperWall_force_lt_of_completeRows rows hn hn' ht weights hX hwall) hode

/-- The initial upper-wall derivative for ranks two and three. -/
theorem small_upper_wall_initial_slope_of_completeRows (hn : 2 ≤ n) (hn' : n ≤ 3) {v' : ℝ}
    (weights : ContactWeights rows 0 (upperWallPosition r 0) (upperWallVelocity r 0))
    (hinit : v' = (2 / 3) * velocityForce weights.weight (fun j => rows.velocity (earlierRank j) 0)
      (fun j => rows.position (earlierRank j) 0) (upperWallVelocity r 0) (upperWallPosition r 0)) :
    v' < r.d n := by
  have ht : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
  have hX : 0 < upperWallPosition r 0 := by
    have hs := upperWallVelocity_pos r (t := 0) le_rfl
    simp [upperWallVelocity] at hs
    simpa [upperWallPosition] using sq_pos_of_pos hs
  have h := small_upperWall_force_lt_of_completeRows rows hn hn' ht weights hX le_rfl
  linarith only [h, hinit]

end SmallContact

end

end SJA
