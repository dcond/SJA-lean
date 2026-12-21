module

public import SJA.UpperWallMultiplier
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA.UpperWallParameters

noncomputable section

variable (p : UpperWallParameters)

def P : ℝ := 1 / 2 - 3 * p.h + 6 * p.h^2

theorem P_ge : 1 / 8 ≤ p.P := by
  unfold P
  nlinarith only [sq_nonneg (1 / 4 - p.h)]

private theorem intercept_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.intercept t := by
  have h := mul_le_mul_of_nonneg_left ht.2 p.h_pos.le
  unfold intercept
  nlinarith only [h, p.h_lt_quarter]

private theorem margin_ge_sq {i : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t^2 / 2 ≤ upperWallMargin i t p.h := by
  have ht₂ : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
  unfold upperWallMargin
  by_cases hi : i ≤ 2
  · rw [ite_eq_left hi]
    have h := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 - 3 * p.h by linarith only [p.h_lt_quarter]) ht.1
    linarith only [ht₂, ht.2, h]
  · rw [ite_eq_right hi]
    unfold upperWallU
    linarith only [ht₂]

private theorem affine_ge_sq {a b d e t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : 0 ≤ a - d^2) (h₁ : 0 ≤ a + b - (d + e)^2) :
    0 ≤ a + b * t - (d + e * t)^2 := by
  calc
    _ ≤ (1 - t) * (a - d^2) + t * (a + b - (d + e)^2) + e^2 * t * (1 - t) :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) h₀) (mul_nonneg ht.1 h₁))
        (mul_nonneg (mul_nonneg (sq_nonneg _) ht.1) (sub_nonneg.2 ht.2))
    _ = _ := by ring

private theorem P_add_margin_ge_V_sq {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.V t)^2 ≤ (i : ℝ) * p.P + upperWallMargin i t p.h := by
  have hP : 0 ≤ p.P := by linarith only [p.P_ge]
  have h_one : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold V upperWallMargin
  by_cases hi₂ : i ≤ 2
  · rw [ite_eq_left hi₂]
    have hFirst := affine_ge_sq (a := p.P + 1 / 4) (b := 1 - 3 * p.h)
      (d := 1 / 2) (e := 3 / 4 - 2 * p.h) ht
      (by linarith) (by unfold P; nlinarith only [sq_nonneg (p.h - 1 / 4)])
    have hScale := mul_le_mul_of_nonneg_right h_one hP
    nlinarith only [hFirst, hScale]
  · rw [ite_eq_right hi₂]
    have hi₃ : (3 : ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
    have hScale := mul_le_mul_of_nonneg_right hi₃ hP
    have hTangent : 3 * t - 1 / 4 ≤ upperWallU t := by
      unfold upperWallU
      nlinarith only [sq_nonneg (t - 1 / 2)]
    have hThird := affine_ge_sq (a := 3 * p.P - 1 / 24) (b := 1 / 2)
      (d := 1 / 2) (e := 3 / 4 - 2 * p.h) ht
      (by linarith only [p.P_ge]) (by unfold P; nlinarith only [sq_nonneg (p.h - 1 / 7)])
    nlinarith only [hThird, hScale, hTangent]

private theorem c_pos : 0 < p.c := div_pos p.σ_pos p.r_pos

private theorem c_mul_h_bound : p.c * p.h < (1 - 3 * p.h) / 4 := by
  have ha := p.a_pos
  have hr := p.r_pos.ne'
  have hh := p.h_pos
  have he : p.c * p.h = p.κ * (1 + 2 * p.h) - p.h := by
    unfold c κ σ
    field_simp
  have h := mul_lt_mul_of_pos_right p.κ_upper (show 0 < 1 + 2 * p.h by positivity)
  have h₁ : 1 / (4 * p.a) * (1 + 2 * p.h) ≤ p.a / 4 := by
    rw [show 1 / (4 * p.a) * (1 + 2 * p.h) = (1 + 2 * p.h) / (4 * p.a) by ring]
    apply (div_le_iff₀ (show 0 < 4 * p.a by positivity)).2
    unfold a
    nlinarith only [sq_nonneg p.h]
  have ha' : p.a = 1 + p.h := rfl
  linarith only [he, h, h₁, ha']

private theorem affine_slope_le_intercept {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    p.c * (2 * p.h + p.h^2 - 2 * p.r * p.L t) ≤ p.intercept t := by
  have hr := p.r_pos
  have hv := p.ν_pos ht.1
  have hc := p.c_pos
  have hh := p.h_pos
  have hn : 9 * p.ν t ≤ 16 * p.a := by
    unfold a
    linarith only [p.ν_upper ht.2, p.h_lt_quarter]
  have hscaled : 9 * p.h^2 * t ≤ 4 * p.r * t / p.ν t := by
    apply (le_div_iff₀ hv).2
    have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg p.h)
    have hh' : 9 * p.ν t * p.h^2 ≤ 4 * p.r := by linarith only [hm, p.r_lower]
    nlinarith only [mul_le_mul_of_nonneg_right hh' ht.1]
  have hL : 9 * p.h^2 * t ≤ 2 * p.r * p.L t := by
    have hm := mul_le_mul_of_nonneg_left (p.L_lower ht) (show 0 ≤ 2 * p.r by positivity)
    simp only [div_eq_mul_inv] at hm hscaled
    nlinarith only [hm, hscaled]
  have h₀ : 0 ≤ 2 + p.h - 9 * p.h * t := by
    nlinarith only [p.h_lt_quarter, mul_le_mul_of_nonneg_left ht.2 hh.le]
  calc
    _ ≤ p.c * p.h * (2 + p.h - 9 * p.h * t) := by
      have hm := mul_le_mul_of_nonneg_left hL hc.le
      nlinarith only [hm]
    _ ≤ (1 - 3 * p.h) / 4 * (2 + p.h - 9 * p.h * t) :=
      mul_le_mul_of_nonneg_right p.c_mul_h_bound.le h₀
    _ ≤ p.intercept t := by
      have he : 4 * p.intercept t - (1 - 3 * p.h) * (2 + p.h - 9 * p.h * t) =
          p.h * ((1 - t) * (5 + 3 * p.h) + t * (6 - 24 * p.h)) := by unfold intercept; ring
      have hlast : 0 ≤ 6 - 24 * p.h := by linarith only [p.h_lt_quarter]
      have hp : 0 ≤ p.h * ((1 - t) * (5 + 3 * p.h) + t * (6 - 24 * p.h)) :=
        mul_nonneg hh.le (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (by positivity)) (mul_nonneg ht.1 hlast))
      linarith only [he, hp]

private theorem S_scaled_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - 2 * p.h) * p.S t ≤ p.a^2 := by
  have hh := p.h_pos
  have hr := p.r_pos
  have hfactor : 0 ≤ 1 - 2 * p.h := by linarith only [p.h_lt_quarter]
  have hR : p.R t ≤ 2 * p.a^2 := by
    have hsum : p.a + p.ν t ≤ 2 * p.a^2 := by
      have hs := p.ν_upper ht.2
      unfold a at hs ⊢
      nlinarith only [hs, hh, sq_nonneg p.h]
    rw [p.R_identity]
    exact (mul_le_mul_of_nonneg_left hsum ht.1).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 2 * p.a^2 by positivity)])
  have hS : p.S t ≤ (1 + 2 * p.r) * p.a^2 := by
    unfold S
    nlinarith only [mul_le_mul_of_nonneg_left hR hr.le]
  have hscale : (1 - 2 * p.h) * (1 + 2 * p.r) ≤ 1 := by
    have hσ := p.σ_pos
    unfold σ at hσ
    have h := mul_le_mul_of_nonneg_left (show p.r ≤ p.h + 2 * p.h^2 by linarith) hfactor
    nlinarith only [h, pow_nonneg hh.le 3]
  nlinarith only [mul_le_mul_of_nonneg_left hS hfactor,
    mul_le_mul_of_nonneg_right hscale (sq_nonneg p.a)]

private theorem S_scaled_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p.S t ≤ (1 + 2 * p.r * p.L t) * p.a^2 := by
  have hv := p.ν_pos ht.1
  have ha := p.a_pos
  have hr := p.r_pos
  have hν : (p.ν t)^2 ≤ 2 * p.a^2 := by
    have hhi : 0 ≤ 1 + 2 * p.h := by linarith only [p.h_pos]
    have hs := (sq_le_sq₀ hv.le hhi).2 (p.ν_upper ht.2)
    have hh := mul_le_mul_of_nonneg_right
      (show p.h ≤ 1 / 4 by linarith only [p.h_lt_quarter]) p.h_pos.le
    unfold a
    nlinarith only [hs, hh, p.h_lt_quarter]
  have hR : p.R t ≤ 2 * p.a^2 * p.L t := by
    have hR₁ : p.R t ≤ 2 * t * p.ν t := by
      rw [p.R_identity]
      nlinarith only [mul_le_mul_of_nonneg_left (p.ν_lower ht.1) ht.1]
    have hR₂ : 2 * t * p.ν t ≤ 4 * t * p.a^2 / p.ν t :=
      (le_div_iff₀ hv).2 (by nlinarith only [mul_le_mul_of_nonneg_left hν ht.1])
    have hR₃ : 4 * t * p.a^2 / p.ν t ≤ 2 * p.a^2 * p.L t := by
      have hm := mul_le_mul_of_nonneg_left (p.L_lower ht) (show 0 ≤ 2 * p.a^2 by positivity)
      simp only [div_eq_mul_inv] at hm ⊢
      nlinarith only [hm]
    exact hR₁.trans (hR₂.trans hR₃)
  unfold S
  nlinarith only [mul_le_mul_of_nonneg_left hR hr.le]

private theorem cutP_lt {i : ℝ} (hi : 0 < i)
    (hi' : i * p.r < 1) :
    p.a^2 * (p.c * (i * p.r) / 2)^2 < i * p.P := by
  have hr := p.r_pos
  have hh := p.h_pos
  have hc := p.c_pos
  have hσ := p.σ_pos
  have ha := p.a_pos
  have hcx : 0 ≤ p.c * (i * p.r) := by positivity
  have hcx' : p.c * (i * p.r) ≤ p.c := by
    nlinarith only [mul_le_mul_of_nonneg_left hi'.le hc.le]
  have hs : (p.c * (i * p.r))^2 ≤ i * p.σ * p.c := by
    have hm := mul_le_mul_of_nonneg_left hcx' hcx
    have he' := congrArg (fun s : ℝ => i * p.c * s) p.r_mul_c
    nlinarith only [hm, he']
  have hσc : p.σ * p.c < 1 / 4 := by
    have hσh : p.σ ≤ p.h := by linarith only [p.σ_upper, sq_nonneg p.h]
    have hm := mul_le_mul_of_nonneg_right hσh hc.le
    nlinarith only [hm, p.c_mul_h_bound, hh]
  have hsa : p.a^2 * (p.c * (i * p.r) / 2)^2 < i / 8 := by
    have h₁ := mul_le_mul_of_nonneg_left hs (sq_nonneg p.a)
    have h₂ := mul_lt_mul_of_pos_left hσc (show 0 < p.a^2 * i by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (show p.a^2 ≤ 2 by linarith only [p.a_sq_lt_three_halves]) hi.le
    nlinarith only [h₁, h₂, h₃]
  nlinarith only [hsa, mul_le_mul_of_nonneg_left p.P_ge hi.le]

private theorem epsilon_sq_bound {t G : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i)
    (hx : (i : ℝ) * p.r < 1) (hG₀ : 0 ≤ G) (hG₁ : G ≤ p.rank * p.S t) :
    p.a^2 * (p.epsilon t i G)^2 < (i : ℝ) * p.P + upperWallMargin i t p.h := by
  let A : ℝ := i
  let x := A * p.r
  let ε := p.epsilon t A G
  let W := upperWallMargin i t p.h
  have hi₀ : 0 < A := by unfold A; exact_mod_cast (show 0 < i by omega)
  have hμ := p.mu_pos ht
  have hr := p.r_pos
  have ha := p.a_pos
  have hc := p.c_pos
  have hden : 0 < p.rank * p.S t := mul_pos (one_div_pos.2 hr) (p.S_pos ht.1)
  have hratio₀ := div_nonneg hG₀ hden.le
  have hratio₁ : G / (p.rank * p.S t) ≤ 1 := (div_le_iff₀ hden).2 (by simpa using hG₁)
  have hhalf : 0 ≤ p.c * x / 2 := by unfold x; positivity
  have hε₁ : ε ≤ p.μ t := by
    unfold ε epsilon
    exact sub_le_self _ (mul_nonneg hhalf (sub_nonneg.2 hratio₁))
  have hε₀ : -(p.c * x / 2) ≤ ε := by
    unfold ε epsilon
    have hm := mul_le_mul_of_nonneg_left (show 1 - G / (p.rank * p.S t) ≤ 1 by linarith) hhalf
    nlinarith only [hm, hμ]
  change p.a^2 * ε^2 < A * p.P + W
  by_cases hsign : 0 ≤ ε
  · have hμsq := (sq_le_sq₀ hsign hμ.le).2 hε₁
    have hV := (sq_lt_sq₀ (show 0 ≤ p.a * p.μ t by positivity)
      (by linarith only [mul_pos ha hμ, p.a_mul_mu_lt_V ht])).2 (p.a_mul_mu_lt_V ht)
    have hl := mul_le_mul_of_nonneg_left hμsq (sq_nonneg p.a)
    have hr := p.P_add_margin_ge_V_sq hi ht
    nlinarith only [hl, hV, hr]
  · have hsq : ε^2 ≤ (p.c * x / 2)^2 := by
      have hs := (sq_le_sq₀ (show 0 ≤ -ε by linarith) hhalf).2 (by linarith only [hε₀])
      nlinarith only [hs]
    have hp := p.cutP_lt hi₀ hx
    have hW : 0 ≤ W := (by positivity : 0 ≤ t^2 / 2).trans (p.margin_ge_sq ht)
    nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg p.a), hp, hW]

private def cutResidual (t i G : ℝ) : ℝ :=
  let x := i * p.r
  (1 + 2 * p.r * p.L t + p.σ * x) * G + (2 * p.μ t - 2 * p.L t - p.c * x) * p.S t -
    (1 - x) / i * p.S t * (p.epsilon t i G)^2

private theorem cutResidual_pos {t G : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i)
    (hx : (i : ℝ) * p.r < 1) (hG₁ : G ≤ p.rank * p.S t)
    (hG : p.R t + p.c * ((i : ℝ) * p.r) + upperWallMargin i t p.h / (i : ℝ) ≤ G) :
    0 < p.cutResidual t i G := by
  let A : ℝ := i
  let x := A * p.r
  let b := 1 - x
  let ε := p.epsilon t A G
  let W := upperWallMargin i t p.h
  let α := 1 + 2 * p.r * p.L t + p.σ * x
  have hr := p.r_pos
  have hi₀ : 0 < A := by unfold A; exact_mod_cast (show 0 < i by omega)
  have hA' := hi₀.ne'
  have hx₀ : 0 ≤ x := mul_nonneg hi₀.le hr.le
  have hb : 0 < b := sub_pos.2 hx
  have hb' := hb.ne'
  have hh := p.h_pos
  have ha := p.a_pos
  have hc := p.c_pos
  have hσ := p.σ_pos
  have hS := p.S_pos ht.1
  have hS' := hS.ne'
  have hL := p.L_nonneg ht
  have hX := p.intercept_pos ht
  have hα : 0 ≤ α := by unfold α; positivity
  have hW : t^2 / 2 ≤ W := p.margin_ge_sq ht
  have hW₀ : 0 ≤ W := (by positivity : 0 ≤ t^2 / 2).trans hW
  have hR : 0 ≤ p.R t := by
    rw [p.R_identity]
    exact mul_nonneg ht.1 (add_nonneg ha.le (p.ν_pos ht.1).le)
  change p.R t + p.c * x + W / A ≤ G at hG
  have hG₀ : 0 ≤ G := (by positivity : 0 ≤ p.R t + p.c * x + W / A).trans hG
  have hαG := mul_le_mul_of_nonneg_left hG hα
  have hSub : α * (p.R t + p.c * x + W / A) + (2 * p.μ t - 2 * p.L t - p.c * x) * p.S t =
      p.intercept t + x * p.c * (2 * p.r * p.L t - 2 * p.h - p.h^2) +
        p.σ * p.c * x^2 + α * (W / A) := by
    have he := p.intercept_identity ht.1
    have hS_eq : p.S t = p.a^2 + p.r * p.R t := rfl
    have hσ_eq := congrArg (fun z : ℝ => x * p.R t * z) p.r_mul_c
    have ha_eq : p.a^2 = 1 + 2 * p.h + p.h^2 := by unfold a; ring
    have ha_eq' := congrArg (fun z : ℝ => p.c * x * z) ha_eq
    unfold α
    rw [he]
    nlinarith only [congrArg (fun z : ℝ => (2 * p.L t + p.c * x) * z) hS_eq, hσ_eq, ha_eq']
  have hLine := mul_le_mul_of_nonneg_left (p.affine_slope_le_intercept ht) hx₀
  have hAlphaW : (1 + 2 * p.r * p.L t) * (W / A) ≤ α * (W / A) := by
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hW₀ hi₀.le)
    exact (le_add_of_nonneg_right (mul_nonneg hσ.le hx₀) : _ ≤ α)
  -- The lower estimate in equation `eq:up-low`, before bounding the affine term.
  have hLower : p.intercept t - x * p.c * (2 * p.h + p.h^2 - 2 * p.r * p.L t) +
      (1 + 2 * p.r * p.L t) * (W / A) - b / A * p.S t * ε^2 ≤ p.cutResidual t A G := by
    unfold cutResidual
    change _ ≤ α * G + _ - _
    nlinarith only [hSub, hαG, hAlphaW, mul_nonneg (mul_nonneg hσ.le hc.le) (sq_nonneg x)]
  let B := b * p.intercept t + (1 + 2 * p.r * p.L t) * (W / A) - b / A * p.S t * ε^2
  have hB : B ≤ p.cutResidual t A G := by
    apply le_trans _ hLower
    unfold B b
    nlinarith only [hLine]
  let Q := p.a^2 / p.S t
  let T := A * p.a^2 / (b * p.S t)
  have hT : 0 < T := by unfold T; positivity
  have hQ₁ : 1 - 2 * p.h ≤ Q := (le_div_iff₀ hS).2 (p.S_scaled_lower ht)
  have hQ₂ : 1 ≤ (1 + 2 * p.r * p.L t) * Q := by
    have he : (1 + 2 * p.r * p.L t) * Q = ((1 + 2 * p.r * p.L t) * p.a^2) / p.S t := by
      unfold Q
      ring
    rw [he]
    exact (le_div_iff₀ hS).2 (by simpa using p.S_scaled_upper ht)
  have hScaled : T * B = A * Q * p.intercept t + ((1 + 2 * p.r * p.L t) * Q) * (W / b) - p.a^2 * ε^2 := by
    unfold T B Q
    field_simp
  have hScaled₁ := mul_le_mul_of_nonneg_left hQ₁ (mul_nonneg hi₀.le hX.le)
  have hScaled₂ := mul_le_mul_of_nonneg_right hQ₂ (div_nonneg hW₀ hb.le)
  have hWB : W + 2 * A * p.h^2 * t^2 ≤ W / b := by
    have hx' : 4 * A * p.h^2 ≤ x := by
      have hR' := p.r_lower
      have ha' : p.a = 1 + p.h := rfl
      have h : 4 * p.h^2 ≤ p.r := by
        rw [ha'] at hR'
        nlinarith only [hR', pow_nonneg hh.le 3]
      unfold x
      nlinarith only [mul_le_mul_of_nonneg_left h hi₀.le]
    have hInv : 1 + x ≤ 1 / b := by
      apply (le_div_iff₀ hb).2
      unfold b
      nlinarith only [sq_nonneg x]
    have hW₁ := mul_le_mul_of_nonneg_left hInv hW₀
    have hW₂ := mul_le_mul_of_nonneg_right hx' hW₀
    have hW₃ := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4 * A * p.h^2 by positivity)
    simp only [div_eq_mul_inv] at hW₁ hW₃ ⊢
    norm_num at hW₁ hW₃ ⊢
    nlinarith only [hW₁, hW₂, hW₃]
  have hPX : p.P ≤ (1 - 2 * p.h) * p.intercept t + 2 * p.h^2 * t^2 := by
    have he : (1 - 2 * p.h) * p.intercept t + 2 * p.h^2 * t^2 - p.P =
        2 * p.h * (1 - t) * (1 - (3 + t) * p.h) := by unfold intercept P; ring
    have hprod : 0 ≤ 1 - (3 + t) * p.h := by
      nlinarith only [p.h_lt_quarter, mul_le_mul_of_nonneg_right ht.2 hh.le]
    linarith only [he, mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * p.h) (sub_nonneg.2 ht.2)) hprod]
  have hεsq := p.epsilon_sq_bound ht hi hx hG₀ hG₁
  change p.a^2 * ε^2 < A * p.P + W at hεsq
  have hPos : 0 < T * B := by
    rw [hScaled]
    nlinarith only [hScaled₁, hScaled₂, hWB, mul_le_mul_of_nonneg_left hPX hi₀.le, hεsq]
  exact ((mul_pos_iff_of_pos_left hT).1 hPos).trans_le hB

/-- The per-cut multiplier test (11.2). -/
theorem cut_test {t w Y G : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) (hw : 0 < w)
    (hx : (i : ℝ) * p.r < 1) (hG₁ : G ≤ p.rank * p.S t)
    (hG : p.R t + p.c * ((i : ℝ) * p.r) + upperWallMargin i t p.h / (i : ℝ) ≤ G)
    (hY : Y = ((i : ℝ) * p.r)^2 * p.Z t + (i : ℝ) * (1 - (i : ℝ) * p.r) * G) :
    contactTerm (p.v t) (p.Z t) w Y + p.θ t * (p.Z t - Y) <
      2 * p.F t * translationTerm p.rank i t (p.v t) w (p.Z t) Y := by
  let u := w / p.v t
  have hv := div_pos (p.ν_pos ht.1) p.r_pos
  have hu : 0 < u := div_pos hw hv
  have hw' : u * p.v t = w := div_mul_cancel₀ _ hv.ne'
  have hi₀ : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hm : 0 < u / ((i : ℝ) * (1 - (i : ℝ) * p.r)) := div_pos hu (mul_pos hi₀ (sub_pos.2 hx))
  have he := p.centered_identity ht.1 hi₀ hu hx hY
  dsimp only at he
  rw [hw'] at he
  have hZ : 0 < p.Z t := div_pos (p.S_pos ht.1) (sq_pos_of_pos p.r_pos)
  have hb : 0 < 1 - (i : ℝ) * p.r := sub_pos.2 hx
  have hsq : 0 ≤ p.Z t / ((i : ℝ) * (1 - (i : ℝ) * p.r)) *
      (u - (i : ℝ) * p.r + p.r * (1 - (i : ℝ) * p.r) * p.epsilon t i G)^2 := by positivity
  have hres := p.cutResidual_pos ht hi hx hG₁ hG
  unfold cutResidual at hres
  have hpositive : 0 < u / ((i : ℝ) * (1 - (i : ℝ) * p.r)) *
      (2 * p.F t * translationTerm p.rank i t (p.v t) w (p.Z t) Y -
        contactTerm (p.v t) (p.Z t) w Y - p.θ t * (p.Z t - Y)) := by
    rw [he]
    linarith only [hsq, hres]
  linarith only [(mul_pos_iff_of_pos_left hm).1 hpositive]

end

end SJA.UpperWallParameters
