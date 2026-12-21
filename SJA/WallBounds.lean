module

public import SJA.ContactComparison
import Mathlib.Tactic

public section

open Set
open scoped BigOperators

namespace SJA

/-- The scalar inequality that determines the width at the end of Section 10. -/
theorem lowerWall_width_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ 3 * beta t + t * (11 / (5 - 3 * t)^2) - 2 * t - 5 / 2 - t^2 / 4 - (t * beta t)^2 := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hd : 0 < 10 - 6 * t := by linarith
  have hpoly : 0 ≤ 10 - 14 * t + 17 * t^2 + 5 * t^3 := by
    nlinarith [sq_nonneg (17 * t - 7), pow_nonneg ht₀ 3]
  have hidentity : (10 - 6 * t)^2 *
      (3 * beta t + t * (11 / (5 - 3 * t)^2) - 2 * t - 5 / 2 - t^2 / 4 - (t * beta t)^2) =
        2 * (1 - t) * (10 - 14 * t + 17 * t^2 + 5 * t^3) := by
    unfold beta
    have he : (5 - 3 * t) = (10 - 6 * t) / 2 := by ring
    rw [he]
    generalize hd' : 10 - 6 * t = q
    have hq : q ≠ 0 := hd' ▸ hd.ne'
    field_simp
    rw [← hd']
    ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd)
  rw [hidentity]
  exact mul_nonneg (by linarith) hpoly

/-- The final quadratic comparison in the uniform error bound below (10.3). -/
theorem lowerWall_remainder_polynomial {β δ Δ k : ℝ} (hβ : 9 / 10 ≤ β)
    (hδ₀ : 0 ≤ δ) (hδβ : δ ≤ β) (hk : 1 ≤ k) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ k / 4)
    (hquad : Δ^2 - Δ ≤ (k - 1) / 4) :
    δ^2 / 4 + ((β - δ)^2 + (2 / 5 - 2 * (β - δ)) * Δ + Δ^2) / k ≤ β^2 := by
  have hk₀ : 0 < k := by linarith
  have hβ₀ : 0 < β := by linarith
  have hβsq : (81 : ℝ) / 100 ≤ β^2 := by
    nlinarith [mul_nonneg (show 0 ≤ β - 9 / 10 by linarith) (show 0 ≤ β + 9 / 10 by linarith)]
  let f (x : ℝ) := x^2 / 4 + ((β - x)^2 + (2 / 5 - 2 * (β - x)) * Δ + Δ^2) / k
  have hf₀ : f 0 ≤ β^2 := by
    dsimp [f]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_add, sub_zero]
    apply (div_le_iff₀ hk₀).2
    have hm := mul_nonneg (show 0 ≤ 2 * β - 7 / 5 by linarith) hΔ₀
    have hscale := mul_nonneg (show 0 ≤ k - 1 by linarith) (show 0 ≤ β^2 - 1 / 4 by linarith)
    nlinarith
  have hfβ : f β ≤ β^2 := by
    have hs : ((2 / 5 : ℝ) * Δ + Δ^2) / k ≤ 3 / 5 := by
      apply (div_le_iff₀ hk₀).2
      linarith
    dsimp [f]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, zero_add]
    linarith
  have hef : β * f δ = (β - δ) * f 0 + δ * f β - β * δ * (β - δ) * (1 / 4 + 1 / k) := by
    dsimp [f]
    ring
  change f δ ≤ β^2
  apply le_of_mul_le_mul_left _ hβ₀
  rw [hef]
  have h₁ := mul_le_mul_of_nonneg_left hf₀ (sub_nonneg.2 hδβ)
  have h₂ := mul_le_mul_of_nonneg_left hfβ hδ₀
  have hn : 0 ≤ β * δ * (β - δ) * (1 / 4 + 1 / k) := by positivity
  nlinarith

/-- Summing the cut tests (11.2) and using the scalar test (11.3) gives (9.6). -/
theorem upper_wall_reduction {ι : Type*} [Fintype ι] [Nonempty ι]
    {ω T A X : ι → ℝ} {n F θ Θ ℓ : ℝ} (hF : 0 < F) (hθ : 0 ≤ θ) (hω : ∀ i, 0 < ω i)
    (htrans : ∑ i, ω i * T i ≤ ℓ) (hdil : 2 * (n - 1) ≤ ∑ i, ω i * X i)
    (hcut : ∀ i, A i + θ * X i < 2 * F * T i)
    (hscalar : 0 < (1 + θ) * (n - 1) + Θ - F * ℓ) :
    ∑ i, ω i * A i < 2 * (n - 1 + Θ) := by
  have hs : (∑ i, ω i * (A i + θ * X i)) < ∑ i, ω i * (2 * F * T i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_left (hcut i) (hω i)
  have he₁ : (∑ i, ω i * (A i + θ * X i)) = (∑ i, ω i * A i) + θ * ∑ i, ω i * X i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he₂ : (∑ i, ω i * (2 * F * T i)) = (2 * F) * ∑ i, ω i * T i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he₁, he₂] at hs
  nlinarith [mul_le_mul_of_nonneg_left htrans (show 0 ≤ 2 * F by linarith),
    mul_le_mul_of_nonneg_left hdil hθ]

private theorem contactTerm_le_sqrt {v X w Y : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) : contactTerm v X w Y ≤ 2 * (X - Real.sqrt (X * Y)) := by
  let u := w / v
  have hu : 0 < u := div_pos hw hv
  have ha : 0 ≤ X * u := mul_nonneg hX hu.le
  have hb : 0 ≤ Y / u := div_nonneg hY hu.le
  have hab : (X * u) * (Y / u) = X * Y := by field_simp
  have hsqrt : Real.sqrt (X * u) * Real.sqrt (Y / u) = Real.sqrt (X * Y) := by
    rw [← Real.sqrt_mul ha, hab]
  change 2 * X - X * u - Y / u ≤ _
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt (X * u) - Real.sqrt (Y / u))]

private theorem sqrt_displacement_lt_small {X Y : ℝ} (hX : X < 49 / 2) (hY : 2 ≤ Y) (hYX : Y < X) :
    X - Real.sqrt (X * Y) < (7 / 9) * (X - Y) := by
  have hy : 0 ≤ Y := by linarith
  have hx : 0 ≤ X := hy.trans hYX.le
  have hsx := Real.sq_sqrt hx
  have hsy := Real.sq_sqrt hy
  have hsmall : 2 * Real.sqrt X < 7 * Real.sqrt Y := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    nlinarith
  rw [Real.sqrt_mul hx]
  have hgap : 0 < Real.sqrt X - Real.sqrt Y := sub_pos.2 (Real.sqrt_lt_sqrt hy hYX)
  have hfactor : 0 < (7 / 9) * (Real.sqrt X + Real.sqrt Y) - Real.sqrt X := by linarith
  nlinarith [mul_pos hfactor hgap]

private theorem sqrt_displacement_le_small {X Y : ℝ} (hX : X < 49 / 2) (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    X - Real.sqrt (X * Y) ≤ (7 / 9) * (X - Y) := by
  rcases hYX.eq_or_lt with he | hl
  · subst Y
    rw [Real.sqrt_mul_self (by linarith), sub_self, mul_zero]
  · exact (sqrt_displacement_lt_small hX hY hl).le

/-- The AM–GM force estimate used for the upper contact in dimensions two and three. -/
theorem small_upper_force_bound {ι : Type*} [Fintype ι]
    {ω w Y : ι → ℝ} {n v X : ℝ} (hv : 0 < v) (hX : X < 49 / 2)
    (hw : ∀ i, 0 < w i) (hω : ∀ i, 0 ≤ ω i) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ X)
    (hdil : ∑ i, ω i * (X - Y i) = 2 * (n - 1)) :
    velocityForce ω w Y v X ≤ 5 * (n - 1) / 9 := by
  have hterm (i : ι) : contactTerm v X (w i) (Y i) ≤ (14 / 9) * (X - Y i) := by
    have hYi : 0 ≤ Y i := by linarith [(hY i).1]
    have hXm : 0 ≤ X := hYi.trans (hY i).2
    have h := contactTerm_le_sqrt hv (hw i) hXm hYi
    linarith [sqrt_displacement_le_small hX (hY i).1 (hY i).2]
  have hsum : (∑ i, ω i * contactTerm v X (w i) (Y i)) ≤
      (14 / 9) * ∑ i, ω i * (X - Y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ ω i * ((14 / 9) * (X - Y i)) := mul_le_mul_of_nonneg_left (hterm i) (hω i)
      _ = _ := by ring
  have he := contact_sum_identity ω w Y n v X X hv.ne' (fun i => (hw i).ne') hdil
  simp only [sub_self, zero_mul, add_zero] at he
  rw [hdil] at hsum
  linarith

/-- The force estimate is strict when the dilation identity has positive right-hand side. -/
theorem small_upper_force_lt {ι : Type*} [Fintype ι]
    {ω w Y : ι → ℝ} {n v X : ℝ} (hn : 1 < n) (hv : 0 < v) (hX : X < 49 / 2)
    (hw : ∀ i, 0 < w i) (hω : ∀ i, 0 ≤ ω i) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ X)
    (hdil : ∑ i, ω i * (X - Y i) = 2 * (n - 1)) :
    velocityForce ω w Y v X < 5 * (n - 1) / 9 := by
  have hterm_aux (i : ι) : contactTerm v X (w i) (Y i) ≤ 2 * (X - Real.sqrt (X * Y i)) := by
    have hYi : 0 ≤ Y i := by linarith [(hY i).1]
    exact contactTerm_le_sqrt hv (hw i) (hYi.trans (hY i).2) hYi
  have hterm (i : ι) : contactTerm v X (w i) (Y i) ≤ (14 / 9) * (X - Y i) := by
    linarith [hterm_aux i, sqrt_displacement_le_small hX (hY i).1 (hY i).2]
  have hpositive : 0 < ∑ i, ω i * (X - Y i) := by rw [hdil]; linarith
  obtain ⟨i, hi, hp⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => mul_nonneg (hω i) (sub_nonneg.2 (hY i).2))).1 hpositive
  have hωi : 0 < ω i := pos_of_mul_pos_left hp (sub_nonneg.2 (hY i).2)
  have hgap : Y i < X := sub_pos.1 (pos_of_mul_pos_right hp (hω i))
  have hlt : contactTerm v X (w i) (Y i) < (14 / 9) * (X - Y i) := by
    linarith [hterm_aux i, sqrt_displacement_lt_small hX (hY i).1 hgap]
  have hsum : (∑ i, ω i * contactTerm v X (w i) (Y i)) <
      (14 / 9) * ∑ i, ω i * (X - Y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro j _
      have h := mul_le_mul_of_nonneg_left (hterm j) (hω j)
      nlinarith only [h]
    · refine ⟨i, hi, ?_⟩
      nlinarith only [mul_lt_mul_of_pos_left hlt hωi]
  have he := contact_sum_identity ω w Y n v X X hv.ne' (fun i => (hw i).ne') hdil
  simp only [sub_self, zero_mul, add_zero] at he
  rw [hdil] at hsum
  linarith

theorem upperTheta_formula {s d t : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (ht : 0 < t) :
    contactTheta t (s + t * d) (s^2 + 2 * s * t + t^2 * d) s =
      (3 / 2) * d - t * d * (d - 1) * ((3 / 2) * s + t * d) / (s + t * d)^2 := by
  have hv : 0 < s + t * d := by positivity
  unfold contactTheta
  generalize he : s + t * d = v
  have hv' : v ≠ 0 := he ▸ hv.ne'
  field_simp
  rw [← he]
  ring

/-- The upper-wall derivative comparison for the small rows, after the force estimate. -/
theorem small_upper_contact {s d t X v' ψ : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ht : 0 < t) (hX : 0 < X) (hwall : X ≤ s^2 + 2 * s * t + t^2 * d)
    (hforce : ψ < (3 / 2) * d)
    (hode : t * v' = (s + t * d) - (s + t * d)^2 * (s + t * d + 2 * t) / X +
      2 * t * (s + t * d)^2 / X * ψ) : v' < d := by
  have hv : 0 < s + t * d := by positivity
  have hΘ : (3 / 2) * d ≤ contactTheta t (s + t * d) (s^2 + 2 * s * t + t^2 * d) s := by
    rw [upperTheta_formula hs hd ht]
    have hneg : t * d * (d - 1) * ((3 / 2) * s + t * d) / (s + t * d)^2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.le hd) (sub_nonpos.2 hd')) (by positivity)
    linarith
  have he := contact_derivative_identity (Z := s^2 + 2 * s * t + t^2 * d)
    ht.ne' hv.ne' hX.ne' (show s + t * d - t * d = s by ring) hode
  have hprod : t * X * (v' - d) < 0 := by
    rw [he]
    apply add_neg_of_neg_of_nonpos
    · exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 (hforce.trans_le hΘ))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hwall) hs.le
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg (mul_pos ht hX).le (sub_nonneg.2 h))) hprod

end SJA
