module

public import SJA.UpperWallPosition
public import SJA.WallBounds
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

/-- The dimension and offset after scaling by the rank in Section 11.3. -/
structure UpperWallParameters where
  r : ℝ
  h : ℝ
  r_pos : 0 < r
  r_le_quarter : r ≤ 1 / 4
  h_pos : 0 < h
  trial : h^2 * (2 + h)^2 < r
  slope_pos : 0 < h + 2 * h^2 - r

namespace UpperWallParameters

noncomputable section

variable (p : UpperWallParameters)

def a : ℝ := 1 + p.h
def σ : ℝ := p.h + 2 * p.h^2 - p.r
def κ : ℝ := p.h^2 / p.r
def rank : ℝ := 1 / p.r
def d : ℝ := p.h / p.r
def c : ℝ := p.σ / p.r
def ν (t : ℝ) : ℝ := p.a + p.h * t
def R (t : ℝ) : ℝ := upperWallR t p.h
def S (t : ℝ) : ℝ := p.a^2 + p.r * p.R t
def v (t : ℝ) : ℝ := p.ν t / p.r
def Z (t : ℝ) : ℝ := p.S t / p.r^2

def intercept (t : ℝ) : ℝ := 1 / 2 - 2 * p.h * t

def muDen (t : ℝ) : ℝ := p.a^2 + p.r * p.h * (t^2 + 2 * p.a * (t^2 / p.ν t))

def f (t : ℝ) : ℝ :=
  1 / (4 * p.a) + t * (1 + p.σ - p.h / p.a - p.h * t * ((2 + p.σ) / p.ν t + 1 / (2 * p.a)))

def μ (t : ℝ) : ℝ := p.a * p.f t / p.muDen t

def V (t : ℝ) : ℝ := 1 / 2 + (3 / 4 - 2 * p.h) * t

def L (t : ℝ) : ℝ := t * (2 + p.σ + 2 * p.r * p.μ t) / p.ν t
def M (t : ℝ) : ℝ := p.c / 2 + p.L t
def F (t : ℝ) : ℝ := (p.rank + p.M t + p.μ t) * p.S t
def θ (t : ℝ) : ℝ := 2 * p.r * p.M t

theorem a_pos : 0 < p.a := by unfold a; linarith [p.h_pos]
theorem σ_pos : 0 < p.σ := p.slope_pos

theorem r_mul_c : p.r * p.c = p.σ := by
  have := p.r_pos.ne'
  unfold c
  field_simp

theorem h_mul_lt_half : p.h * (2 + p.h) < 1 / 2 := by
  have hα := p.h_pos
  apply (sq_lt_sq₀ (by positivity) (by norm_num)).1
  nlinarith only [p.trial, p.r_le_quarter]

theorem h_lt_quarter : p.h < 1 / 4 := by nlinarith only [p.h_mul_lt_half, sq_nonneg p.h]

theorem a_sq_lt_three_halves : p.a^2 < 3 / 2 := by unfold a; nlinarith only [p.h_mul_lt_half]

theorem r_lower : 4 * p.a * p.h^2 < p.r := by
  have h := mul_nonneg (sq_nonneg p.h) (sq_nonneg p.h)
  unfold a
  nlinarith only [p.trial, h]

theorem κ_upper : p.κ < 1 / (4 * p.a) := by
  unfold κ
  have ha := p.a_pos
  apply (div_lt_div_iff₀ p.r_pos (by positivity)).2
  nlinarith only [p.r_lower]

theorem σ_upper : p.σ < p.h - 2 * p.h^2 := by
  unfold σ
  have h := mul_nonneg p.h_pos.le (sq_nonneg p.h)
  have hr := p.r_lower
  unfold a at hr
  nlinarith only [hr, h]

theorem ν_lower {t : ℝ} (ht : 0 ≤ t) : p.a ≤ p.ν t := by
  unfold ν
  linarith only [mul_nonneg p.h_pos.le ht]

theorem ν_pos {t : ℝ} (ht : 0 ≤ t) : 0 < p.ν t := p.a_pos.trans_le (p.ν_lower ht)

theorem ν_upper {t : ℝ} (ht : t ≤ 1) : p.ν t ≤ 1 + 2 * p.h := by
  unfold ν a
  nlinarith only [mul_le_mul_of_nonneg_left ht p.h_pos.le]

theorem R_identity (t : ℝ) : p.R t = t * (p.a + p.ν t) := by
  unfold R upperWallR upperWallU ν a
  ring

theorem S_pos {t : ℝ} (ht : 0 ≤ t) : 0 < p.S t := by
  have hr := p.r_pos
  have ha := p.a_pos
  have hv := p.ν_pos ht
  unfold S
  rw [p.R_identity]
  positivity

private theorem muDen_lower {t : ℝ} (ht : 0 ≤ t) : p.a^2 ≤ p.muDen t := by
  have ha : 0 < p.a := p.a_pos
  have hr : 0 < p.r := p.r_pos
  have hh := p.h_pos
  have hv := p.ν_pos ht
  unfold muDen
  exact le_add_of_nonneg_right (by positivity)

private theorem muDen_pos {t : ℝ} (ht : 0 ≤ t) : 0 < p.muDen t :=
  (sq_pos_of_pos p.a_pos).trans_le (p.muDen_lower ht)

private theorem t_div_ν_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t / p.ν t ≤ 1 / p.ν 1 := by
  apply (div_le_div_iff₀ (p.ν_pos ht.1) (p.ν_pos (by norm_num))).2
  unfold ν
  nlinarith only [mul_nonneg p.a_pos.le (sub_nonneg.2 ht.2)]

private theorem f_ge_t_mul_f_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t * p.f 1 ≤ p.f t := by
  let A := (2 + p.σ)
  have ha := p.a_pos
  have hs := p.σ_pos
  have h2 := mul_le_mul_of_nonneg_left (p.t_div_ν_le ht) (show 0 ≤ A by unfold A; linarith)
  have h3 := div_le_div_of_nonneg_right ht.2 (show 0 ≤ 2 * p.a by positivity)
  have hm := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (mul_nonneg ht.1 p.h_pos.le)
  have hc := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ 1 / (4 * p.a) by positivity)
  unfold A at hm
  unfold f
  norm_num
  simp only [div_eq_mul_inv, mul_inv_rev] at hm hc ⊢
  norm_num at hm hc ⊢
  nlinarith only [hm, hc]

private theorem muDen_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p.muDen t ≤ p.muDen 1 := by
  have ha := p.a_pos
  have hh := p.h_pos
  have hr := p.r_pos
  have hv := p.ν_pos ht.1
  have ht₂ : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
  have hr₂ := (div_le_div_of_nonneg_right ht₂ hv.le).trans (p.t_div_ν_le ht)
  have hm := mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 2 * p.a by positivity)
  have hsum := add_le_add (ht₂.trans ht.2) hm
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ p.r * p.h by positivity)
  simpa only [muDen, one_pow] using add_le_add_right h (p.a^2)

private theorem half_muDen_one_lt : p.muDen 1 / 2 < p.a * p.f 1 := by
  let h := p.h
  let r := p.r
  have hpos : 0 < h := p.h_pos
  have hr : r ≤ 1 / 4 := p.r_le_quarter
  have ha : 0 < 1 + h := by linarith
  have hν : 0 < 1 + 2 * h := by linarith
  have ha' := ha.ne'
  have hν' := hν.ne'
  have he : (1 + 2 * h) * (p.a * p.f 1 - p.muDen 1 / 2) =
      3 / 4 - h - 3 * h^2 / 2 + 4 * h^3 + 2 * h^4 - r / 2 * (1 + 2 * h) * (2 + 3 * h) := by
    unfold f muDen ν a σ r h
    norm_num
    rw [show 1 + p.h + p.h = 1 + 2 * p.h by ring]
    change (1 + 2 * h) * _ = _
    have ha'' : (1 + p.h) ≠ 0 := ha'
    have hν'' : (1 + 2 * p.h) ≠ 0 := hν'
    field_simp
    ring
  have hb : 0 < 1 - 4 * h - 2 * h^2 := by
    have hm : h * (2 + h) < 1 / 2 := p.h_mul_lt_half
    nlinarith only [hm]
  have hc : 0 ≤ 1 - 10 * h + 32 * h^2 + 16 * h^3 := by
    nlinarith only [sq_nonneg (8 * h - 5 / 4), pow_nonneg hpos.le 3]
  have hd : 0 < (1 / 8 : ℝ) * (4 * (1 - 4 * h - 2 * h^2) + h * (1 - 10 * h + 32 * h^2 + 16 * h^3)) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hb) (mul_nonneg hpos.le hc))
  have hr' := mul_le_mul_of_nonneg_right hr (show 0 ≤ (1 + 2 * h) * (2 + 3 * h) by positivity)
  have hx : 0 < (1 + 2 * h) * (p.a * p.f 1 - p.muDen 1 / 2) := by
    rw [he]
    nlinarith only [hd, hr']
  exact sub_pos.1 ((mul_pos_iff_of_pos_left hν).1 hx)

/-- The chosen multiplier is greater than half of the current time. -/
theorem mu_gt_half_time {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t / 2 < p.μ t := by
  have ha := p.a_pos
  have hD := p.muDen_pos ht.1
  unfold μ
  apply (lt_div_iff₀ hD).2
  rcases ht.1.eq_or_lt with he | hpos
  · rw [← he]
    unfold f
    simp [ha]
  · have h₁ := mul_lt_mul_of_pos_left p.half_muDen_one_lt hpos
    have h₂ := mul_le_mul_of_nonneg_left (p.muDen_le_one ht) ht.1
    have h₃ := mul_le_mul_of_nonneg_left (p.f_ge_t_mul_f_one ht) ha.le
    nlinarith only [h₁, h₂, h₃]

private theorem f_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p.f t ≤ 1 / (4 * p.a) + t * (1 - 2 * p.h * t) := by
  have hh := p.h_pos
  have ha := p.a_pos
  have hσ := p.σ_pos
  have hv := p.ν_pos ht.1
  have hv₁ : 0 < 1 + 2 * p.h := by positivity
  have hσ' : p.σ ≤ p.h / p.a - p.h^2 := by
    have h₁ : p.h - p.h^2 ≤ p.h / p.a := (le_div_iff₀ ha).2 (by unfold a; nlinarith [pow_nonneg hh.le 3])
    linarith only [p.σ_upper, h₁]
  have hq : 2 / (1 + 2 * p.h) + 1 / (2 * p.a) ≥ 2 - p.h := by
    have ha' := ha.ne'
    have hv' := hv₁.ne'
    have he : (2 / (1 + 2 * p.h) + 1 / (2 * p.a) - (2 - p.h)) * (2 * p.a * (1 + 2 * p.h)) =
        1 - 4 * p.h - 2 * p.h^2 + 4 * p.h^3 := by
      field_simp
      unfold a
      ring
    have hnonneg : 0 ≤ 1 - 4 * p.h - 2 * p.h^2 + 4 * p.h^3 := by
      nlinarith only [p.h_mul_lt_half, pow_nonneg hh.le 3]
    rw [← he] at hnonneg
    linarith only [nonneg_of_mul_nonneg_left hnonneg (show 0 < 2 * p.a * (1 + 2 * p.h) by positivity)]
  have hL : 2 - p.h ≤ (2 + p.σ) / p.ν t + 1 / (2 * p.a) := by
    have h₁ := div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ) by norm_num) hv (p.ν_upper ht.2)
    have h₂ := div_le_div_of_nonneg_right (show 2 ≤ 2 + p.σ by linarith) hv.le
    linarith only [hq, h₁, h₂]
  have hprod := mul_le_mul_of_nonneg_left hL (mul_nonneg hh.le ht.1)
  have hbracket : 1 + p.σ - p.h / p.a - p.h * t * ((2 + p.σ) / p.ν t + 1 / (2 * p.a)) ≤
      1 - 2 * p.h * t := by
    nlinarith only [hσ', hprod, mul_nonneg (sq_nonneg p.h) (sub_nonneg.2 ht.2)]
  unfold f
  exact add_le_add_right (mul_le_mul_of_nonneg_left hbracket ht.1) _

/-- The upper bound on the chosen multiplier in Section 11.3. -/
theorem a_mul_mu_lt_V {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p.a * p.μ t < p.V t := by
  have ha := p.a_pos
  have hh := p.h_pos
  have hD := p.muDen_pos ht.1
  have hμ : 0 < p.μ t := by linarith only [p.mu_gt_half_time ht, ht.1]
  have he := (eq_div_iff hD.ne').1 (rfl : p.μ t = p.a * p.f t / p.muDen t)
  have hμa : p.a * p.μ t ≤ p.f t := by
    have h₁ := mul_le_mul_of_nonneg_left (p.muDen_lower ht.1) hμ.le
    exact nonneg_of_mul_nonneg_right (a := p.a) (b := p.f t - p.a * p.μ t)
      (by nlinarith only [h₁, he]) ha |> sub_nonneg.1
  have hterm : (1 - t) * (2 * p.h * t - 1 / 4) ≤ p.h / 8 := by
    have h₁ := mul_le_mul_of_nonneg_left
      (show 2 * p.h * t - 1 / 4 ≤ p.h * (2 * t - 1) by linarith only [p.h_lt_quarter]) (sub_nonneg.2 ht.2)
    have h₂ := mul_le_mul_of_nonneg_left
      (show (1 - t) * (2 * t - 1) ≤ 1 / 8 by nlinarith only [sq_nonneg (t - 3 / 4)]) hh.le
    nlinarith only [h₁, h₂]
  have hsmall : p.h / 8 < p.h / (4 * p.a) := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)).2
    have haa : p.a < 2 := by unfold a; linarith only [p.h_lt_quarter]
    nlinarith only [mul_pos hh (sub_pos.2 haa)]
  have hEq : p.V t - (1 / (4 * p.a) + t * (1 - 2 * p.h * t)) =
      p.h / (4 * p.a) - (1 - t) * (2 * p.h * t - 1 / 4) := by
    have hD' : 4 * p.a ≠ 0 := mul_ne_zero (by norm_num) ha.ne'
    unfold V
    field_simp
    unfold a
    ring
  have hv := p.f_upper ht
  linarith only [hμa, hEq, hterm, hsmall, hv]

theorem mu_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.μ t := by
  linarith only [p.mu_gt_half_time ht, ht.1]

theorem L_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 2 * t / p.ν t ≤ p.L t := by
  have h : 2 ≤ 2 + p.σ + 2 * p.r * p.μ t := by
    linarith only [p.σ_pos, mul_nonneg p.r_pos.le (p.mu_pos ht).le]
  unfold L
  exact div_le_div_of_nonneg_right (by
    simpa only [mul_comm t 2] using mul_le_mul_of_nonneg_left h ht.1) (p.ν_pos ht.1).le

theorem L_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ p.L t := by
  have := ht.1
  have := p.ν_pos ht.1
  exact (by positivity : 0 ≤ 2 * t / p.ν t).trans (p.L_lower ht)

theorem F_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.F t := by
  have hr := p.r_pos
  have hσ := p.σ_pos
  have hL := p.L_nonneg ht
  have hμ := p.mu_pos ht
  have hS := p.S_pos ht.1
  unfold F rank M c
  positivity

theorem M_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.M t := by
  have hr := p.r_pos
  have hσ := p.σ_pos
  have hL := p.L_nonneg ht
  unfold M c
  positivity

theorem theta_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.θ t := by
  have hr := p.r_pos
  have hM := p.M_pos ht
  unfold θ
  positivity

theorem theta_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ p.θ t := (p.theta_pos ht).le

theorem ν_mul_L {t : ℝ} (ht : 0 ≤ t) :
    p.ν t * p.L t = t * (2 + p.σ + 2 * p.r * p.μ t) := by
  have := (p.ν_pos ht).ne'
  unfold L
  field_simp

theorem L_equation {t : ℝ} (ht : 0 ≤ t) : (p.v t + 2 * t) * p.S t * p.L t = 2 * t * p.F t := by
  have hn := p.r_pos.ne'
  have h := congrArg (fun x : ℝ => p.S t * x) (p.ν_mul_L ht)
  unfold F M rank c v
  field_simp
  nlinarith only [h]

private theorem muDen_identity {t : ℝ} (ht : 0 ≤ t) :
    p.muDen t = p.S t - 2 * p.a^2 * t * p.r / p.ν t := by
  have hv := (p.ν_pos ht).ne'
  unfold muDen S
  rw [p.R_identity]
  field_simp
  unfold ν
  ring

private theorem f_identity {t : ℝ} (ht : 0 ≤ t) :
    2 * p.a * p.f t = p.intercept t - p.R t + 2 * p.a^2 * t * (2 + p.σ) / p.ν t := by
  have ha := p.a_pos.ne'
  have hv := (p.ν_pos ht).ne'
  rw [p.R_identity]
  unfold f intercept
  field_simp
  unfold ν
  ring

/-- The chosen multiplier gives the intercept used in the cut estimate. -/
theorem intercept_identity {t : ℝ} (ht : 0 ≤ t) :
    p.intercept t = p.R t + 2 * p.S t * p.μ t - 2 * p.a^2 * p.L t := by
  have hμ := (eq_div_iff (p.muDen_pos ht).ne').1 (rfl : p.μ t = p.a * p.f t / p.muDen t)
  have hc := p.f_identity ht
  have h₁ := p.muDen_identity ht
  rw [h₁] at hμ
  have he : 2 * p.a^2 * p.L t =
      2 * p.a^2 * t * (2 + p.σ) / p.ν t + 4 * p.a^2 * t * p.r * p.μ t / p.ν t := by
    unfold L
    ring
  rw [he]
  simp only [div_eq_mul_inv] at hμ hc ⊢
  nlinarith only [hμ, hc]

def C (t : ℝ) : ℝ := (p.κ - p.h) * (1 + p.a / (2 * p.ν t))
def Θ (t : ℝ) : ℝ := 3 * p.d / 2 - t * p.C t / p.ν t
def Ξ (t : ℝ) : ℝ := (1 + p.θ t) * (p.rank - 1) + p.Θ t -
  p.F t * translationBaseline p.rank t (p.v t) (p.Z t)

private def Astar : ℝ := p.a^2 / 2 - p.κ * (p.a^2 + p.h / 2)
private def A₀ : ℝ := 1 / 4 + 5 * p.h / 8 + p.h^2 / 2
private def C₀ : ℝ := 3 / 8 - 7 * p.h / 4

private theorem F_mul_baseline {t : ℝ} (ht : 0 ≤ t) :
    p.F t * translationBaseline p.rank t (p.v t) (p.Z t) =
      (p.rank + p.c / 2 + p.μ t) * p.S t - 2 * (1 + p.r * p.M t + p.r * p.μ t) := by
  have hr := p.r_pos
  have hv : 0 < p.v t := div_pos (p.ν_pos ht) hr
  have hS := p.S_pos ht
  have hZ : 0 < p.Z t := div_pos hS (sq_pos_of_pos hr)
  have hden : 0 < p.v t + 2 * t := by positivity
  have hv_eq : p.v t / (p.v t + 2 * t) = 1 - 2 * t / (p.v t + 2 * t) := by
    field_simp
    ring
  have hL : 2 * t * p.F t / (p.v t + 2 * t) = p.L t * p.S t := by
    apply (div_eq_iff hden.ne').2
    nlinarith only [p.L_equation ht]
  have hZeq : 2 * p.rank * p.F t / p.Z t = 2 * (1 + p.r * p.M t + p.r * p.μ t) := by
    unfold F Z rank
    field_simp
  unfold translationBaseline
  rw [hv_eq]
  have heq : p.F t * (1 - 2 * t / (p.v t + 2 * t) - 2 * p.rank / p.Z t) =
      p.F t - 2 * t * p.F t / (p.v t + 2 * t) - 2 * p.rank * p.F t / p.Z t := by ring
  rw [heq, hL, hZeq]
  unfold F M
  ring

private theorem scalar_identity {t : ℝ} (ht : 0 ≤ t) :
    p.intercept t / 2 + p.Ξ t = p.Astar - (1 + p.σ) * p.R t / 2 +
      (2 - p.a^2) * p.L t + 2 * p.r * p.μ t - t * p.C t / p.ν t := by
  have hr := p.r_pos.ne'
  have hrank : p.r * p.rank = 1 := by unfold rank; field_simp
  have hXi : p.Ξ t = p.rank + 1 + 2 * p.M t + 2 * p.r * p.μ t + p.Θ t -
      (p.rank + p.c / 2 + p.μ t) * p.S t := by
    unfold Ξ θ
    rw [p.F_mul_baseline ht]
    nlinarith only [congrArg (fun x : ℝ => p.M t * x) hrank]
  have hS : (p.rank + p.c / 2) * p.S t =
      (p.rank + p.c / 2) * p.a^2 + (1 + p.σ / 2) * p.R t := by
    unfold S rank c
    field_simp
  have hA : p.rank + 1 + p.c + 3 * p.d / 2 - (p.rank + p.c / 2) * p.a^2 = p.Astar := by
    unfold rank c d Astar σ κ a
    field_simp
    ring
  rw [hXi, p.intercept_identity ht]
  unfold M Θ
  nlinarith only [hS, hA]

private theorem Astar_lower : p.A₀ < p.Astar := by
  have ha := p.a_pos
  have hh := p.h_pos
  have hb := mul_lt_mul_of_pos_right p.κ_upper (show 0 < p.a^2 + p.h / 2 by positivity)
  have he : p.a^2 / 2 - 1 / (4 * p.a) * (p.a^2 + p.h / 2) - p.A₀ = p.h^2 / (8 * p.a) := by
    have := ha.ne'
    unfold A₀
    field_simp
    unfold a
    ring
  unfold Astar
  linarith only [hb, he, (show 0 < p.h^2 / (8 * p.a) by positivity)]

private theorem C_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p.C t < p.C₀ := by
  have ha := p.a_pos
  have hh := p.h_pos
  have hv := p.ν_pos ht.1
  have hν : p.ν t ≤ 3 * p.a / 2 := by
    have he : p.a = 1 + p.h := rfl
    linarith only [p.ν_upper ht.2, he, p.h_lt_quarter]
  let B := 1 + p.a / (2 * p.ν t)
  have hB₀ : 4 / 3 ≤ B := by
    dsimp [B]
    have he : (1 : ℝ) / 3 ≤ p.a / (2 * p.ν t) :=
      (le_div_iff₀ (show 0 < 2 * p.ν t by positivity)).2 (by linarith)
    linarith
  have hB₁ : B ≤ 3 / 2 := by
    dsimp [B]
    have he : p.a / (2 * p.ν t) ≤ 1 / 2 :=
      (div_le_iff₀ (show 0 < 2 * p.ν t by positivity)).2 (by linarith only [p.ν_lower ht.1])
    linarith
  have hupper : p.κ - p.h < 1 / 4 - 6 * p.h / 5 := by
    have h : 1 / (4 * p.a) < 1 / 4 - p.h / 5 := by
      apply (div_lt_iff₀ (show 0 < 4 * p.a by positivity)).2
      unfold a
      nlinarith only [mul_pos hh (sub_pos.2 p.h_lt_quarter)]
    linarith only [h, p.κ_upper]
  unfold C C₀
  change (p.κ - p.h) * B < _
  by_cases hx : p.κ - p.h ≤ 0
  · have hmul := mul_le_mul_of_nonpos_left hB₀ hx
    linarith only [hmul, hupper, p.h_lt_quarter]
  · have hmul := mul_le_mul_of_nonneg_left hB₁ (le_of_not_ge hx)
    linarith only [hmul, hupper, hh]

private def scalarLower (t : ℝ) : ℝ :=
  p.ν t * (p.A₀ - p.intercept t / 2 - (1 + p.σ) * p.R t / 2) +
    t * ((2 - p.a^2) * (2 + p.σ + p.r * t) + p.r * p.ν t - p.C₀)

private theorem scalarLower_at_zero : 0 < p.scalarLower 0 := by
  rw [scalarLower, p.R_identity]
  unfold A₀ intercept ν
  norm_num
  have hh := p.h_pos
  have ha := p.a_pos
  have he : p.a * (1 / 4 + 5 * p.h / 8 + p.h^2 / 2 - 1 / 4) = p.a * (5 * p.h / 8 + p.h^2 / 2) := by ring
  rw [he]
  positivity

private theorem scalarLower_at_one : 0 < p.scalarLower 1 := by
  let h := p.h
  let r := p.r
  have h₀ : 0 < h := p.h_pos
  have h₁ := p.h_lt_quarter
  have he : 8 * p.scalarLower 1 =
      5 - 33 * h - 54 * h^2 - 112 * h^3 - 64 * h^4 + 4 * (1 + 2 * h) * (4 + 3 * h) * r := by
    unfold scalarLower
    rw [p.R_identity]
    unfold A₀ C₀ intercept ν a σ h r
    ring
  let ζ := 1 / h - 4
  have hζ : 0 < ζ := by
    unfold ζ
    have h : 4 < 1 / h := (lt_div_iff₀ h₀).2 (by linarith only [p.h_lt_quarter])
    linarith
  have hq : 0 < 35 * ζ^2 - 42 * ζ + 36 := by nlinarith only [sq_nonneg (ζ - 3 / 5)]
  have hpoly : 5 - 33 * h + 10 * h^2 + 128 * h^3 + 208 * h^4 + 96 * h^5 =
      h^5 * (5 * ζ^5 + 67 * ζ^4 + 282 * ζ^3 + 8 * (35 * ζ^2 - 42 * ζ + 36)) := by
    have := h₀.ne'
    unfold ζ
    field_simp
    ring
  have hp : 0 < 5 - 33 * h + 10 * h^2 + 128 * h^3 + 208 * h^4 + 96 * h^5 := by
    rw [hpoly]
    positivity
  have hlow : 4 * (1 + h) * h^2 < r := p.r_lower
  have hm := mul_lt_mul_of_pos_left hlow (show 0 < 4 * (1 + 2 * h) * (4 + 3 * h) by positivity)
  nlinarith only [he, hp, hm]

private theorem scalarLower_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.scalarLower t := by
  let h := p.h
  let s := p.σ
  let b₂ := -(3 / 2 : ℝ) * h * p.a * (1 + s) + h^2 + p.r * (1 - h - h^2)
  let b₃ := -h^2 * (1 + s) / 2
  have hh : 0 < h := p.h_pos
  have ha := p.a_pos
  have hσ : 0 < s := p.σ_pos
  have hq : 0 ≤ 1 - h - h^2 := by
    have hm := mul_nonneg hh.le (show 0 ≤ 1 / 4 - h by linarith only [p.h_lt_quarter])
    nlinarith only [hm, p.h_lt_quarter]
  have hb₂ : b₂ < 0 := by
    have h₁ := mul_nonneg (mul_nonneg hh.le ha.le) hσ.le
    have hr : p.r ≤ h + 2 * h^2 := by have he : s = h + 2 * h^2 - p.r := rfl; linarith
    have h₂ := mul_le_mul_of_nonneg_right hr hq
    have h₃ : 0 < h * (1 - h + 6 * h^2 + 4 * h^3) := by
      have hplus : 0 < 1 - h := by linarith only [p.h_lt_quarter]
      exact mul_pos hh (by positivity)
    have he : p.a = 1 + h := rfl
    unfold b₂
    rw [he] at h₁ ⊢
    nlinarith only [h₁, h₂, h₃]
  have hb₃ : b₃ ≤ 0 := by
    unfold b₃
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
      (by linarith)) (by norm_num)
  have he : p.scalarLower t = (1 - t) * p.scalarLower 0 + t * p.scalarLower 1 +
      t * (1 - t) * (-b₂ - b₃ * (t + 1)) := by
    unfold scalarLower
    simp only [R_identity]
    unfold A₀ C₀ intercept ν b₂ b₃ a h s
    ring
  have ht' := ht.1
  have ht'' := sub_nonneg.2 ht.2
  have hbonus : 0 ≤ t * (1 - t) * (-b₂ - b₃ * (t + 1)) := by
    have hm := mul_nonpos_of_nonpos_of_nonneg hb₃ (show 0 ≤ t + 1 by positivity)
    exact mul_nonneg (mul_nonneg ht' ht'') (by linarith)
  let m := min (p.scalarLower 0) (p.scalarLower 1)
  have hm : 0 < m := lt_min p.scalarLower_at_zero p.scalarLower_at_one
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (p.scalarLower 0) (p.scalarLower 1)) ht''
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (p.scalarLower 0) (p.scalarLower 1)) ht'
  change (1 - t) * m ≤ (1 - t) * p.scalarLower 0 at h₁
  change t * m ≤ t * p.scalarLower 1 at h₂
  nlinarith only [he, hbonus, h₁, h₂, hm]

/-- The scalar multiplier test (11.3) on the entire closed time interval. -/
theorem scalar_test {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < p.Ξ t := by
  have hv := p.ν_pos ht.1
  have hμ := p.mu_gt_half_time ht
  have ha : 0 ≤ 2 - p.a^2 := by linarith only [p.a_sq_lt_three_halves]
  have hr := p.r_pos
  have hvne := hv.ne'
  have hEq : p.ν t * p.Ξ t = p.ν t * (p.Astar - p.intercept t / 2 - (1 + p.σ) * p.R t / 2) +
      (2 - p.a^2) * (p.ν t * p.L t) + 2 * p.r * p.ν t * p.μ t - t * p.C t := by
    have h₁ := congrArg (fun x : ℝ => p.ν t * x) (p.scalar_identity ht.1)
    have h₂ : p.ν t * (t * p.C t / p.ν t) = t * p.C t := by field_simp
    nlinarith only [h₁, h₂]
  have hL : t * (2 + p.σ + p.r * t) ≤ p.ν t * p.L t := by
    rw [p.ν_mul_L ht.1]
    have h := mul_le_mul_of_nonneg_left hμ.le (show 0 ≤ 2 * p.r by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [h]) ht.1
  have hA := mul_lt_mul_of_pos_left p.Astar_lower hv
  have hB := mul_le_mul_of_nonneg_left hL ha
  have hC := mul_le_mul_of_nonneg_left (p.C_upper ht).le ht.1
  have hD := mul_le_mul_of_nonneg_left hμ.le (show 0 ≤ 2 * p.r * p.ν t by positivity)
  have hbound : p.scalarLower t < p.ν t * p.Ξ t := by
    unfold scalarLower
    nlinarith only [hEq, hA, hB, hC, hD]
  exact (mul_pos_iff_of_pos_left hv).1 ((p.scalarLower_pos ht).trans hbound)

/-- The shift of the centre in (11.4). -/
def epsilon (t i G : ℝ) : ℝ :=
  p.μ t - (p.c * (i * p.r) / 2) * (1 - G / (p.rank * p.S t))

/-- The completed-square identity (11.4). -/
theorem centered_identity_for (μ : ℝ) {t i u Y G : ℝ}
    (ht : 0 ≤ t) (hi : 0 < i) (hu : 0 < u) (hx : i * p.r < 1)
    (hY : Y = (i * p.r)^2 * p.Z t + i * (1 - i * p.r) * G) :
    let x := i * p.r
    let b := 1 - x
    let ε := μ - (p.c * x / 2) * (1 - G / (p.rank * p.S t))
    let L := t * (2 + p.σ + 2 * p.r * μ) / p.ν t
    let Lstar := p.c / 2 + L
    let F := (p.rank + Lstar + μ) * p.S t
    let θ := 2 * p.r * Lstar
    u / (i * b) * (2 * F * translationTerm p.rank i t (p.v t) (u * p.v t) (p.Z t) Y -
      contactTerm (p.v t) (p.Z t) (u * p.v t) Y - θ * (p.Z t - Y)) =
      p.Z t / (i * b) * (u - x + p.r * b * ε)^2 +
        (1 + 2 * p.r * L + p.σ * x) * G + (2 * μ - 2 * L - p.c * x) * p.S t -
        b / i * p.S t * ε^2 := by
  intro x b ε L Lstar F θ
  have hr := p.r_pos
  have hv : 0 < p.v t := div_pos (p.ν_pos ht) hr
  have hw := mul_pos hu hv
  have hden : 0 < p.v t + 2 * t := by positivity
  have hi' := hi.ne'
  have hu' := hu.ne'
  have hb' := (sub_pos.2 hx).ne'
  have hS' := (p.S_pos ht).ne'
  have hr' := hr.ne'
  have hL : 2 * t * F / (p.v t + 2 * t) = L * p.S t := by
    apply (div_eq_iff hden.ne').2
    have hv' := (p.ν_pos ht).ne'
    dsimp only [F, Lstar, L]
    unfold rank c v
    field_simp
    ring
  have hRatio : (u * p.v t) / p.v t = u := by have := hv.ne'; field_simp
  have hT : 2 * F * translationTerm p.rank i t (p.v t) (u * p.v t) (p.Z t) Y =
      2 * F * (p.rank - i) - 2 * L * p.S t * (i - p.rank * Y / p.Z t) * ((1 - u) / u) := by
    rw [translationTerm_ratio hv.ne' hw.ne' hden.ne', hRatio]
    simp only [div_eq_mul_inv, mul_inv_rev] at hL ⊢
    linear_combination -2 * (i - p.rank * Y / p.Z t) * ((1 - u) / u) * hL
  have hA : contactTerm (p.v t) (p.Z t) (u * p.v t) Y = 2 * p.Z t - p.Z t * u - Y / u := by
    rw [contactTerm, hRatio]
  rw [hT, hA, hY]
  dsimp only [F, θ, Lstar, ε, b, x]
  unfold c rank Z
  field_simp
  ring

/-- The completed square with the intercept chosen in the cut argument. -/
theorem centered_identity {t i u Y G : ℝ} (ht : 0 ≤ t) (hi : 0 < i) (hu : 0 < u) (hx : i * p.r < 1)
    (hY : Y = (i * p.r)^2 * p.Z t + i * (1 - i * p.r) * G) :
    let x := i * p.r
    let b := 1 - x
    let ε := p.epsilon t i G
    u / (i * b) * (2 * p.F t * translationTerm p.rank i t (p.v t) (u * p.v t) (p.Z t) Y -
      contactTerm (p.v t) (p.Z t) (u * p.v t) Y - p.θ t * (p.Z t - Y)) =
      p.Z t / (i * b) * (u - x + p.r * b * ε)^2 +
        (1 + 2 * p.r * p.L t + p.σ * x) * G + (2 * p.μ t - 2 * p.L t - p.c * x) * p.S t -
        b / i * p.S t * ε^2 :=
  p.centered_identity_for (p.μ t) ht hi hu hx hY

end

end UpperWallParameters

noncomputable section

/-- The scaled multiplier parameters supplied by the ordinary bounds of Proposition 6.2. -/
def UpperWallParameters.ofRows {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) : UpperWallParameters where
  r := 1 / (n : ℝ)
  h := upperWallHeight n (r.d n)
  r_pos := one_div_pos.2 (by exact_mod_cast (show 0 < n by omega))
  r_le_quarter := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
  h_pos := div_pos (r.d_pos r.rank_pos le_rfl) (by exact_mod_cast (show 0 < n by omega))
  trial := by
    let N : ℝ := n
    let d := r.d n
    let h := upperWallHeight n (r.d n)
    have hN : 0 < N := by unfold N; exact_mod_cast (show 0 < n by omega)
    have hN' := hN.ne'
    have hd : 0 < d := r.d_pos r.rank_pos le_rfl
    have hh : 0 < h := div_pos hd hN
    have htrial := r.scale_sq_lt n (by omega) le_rfl
    have hscale : r.scale n = N + d := r.scale_eq n
    rw [hscale] at htrial
    change (N + d)^2 < N^2 + N * Real.sqrt N at htrial
    have he : h * (2 + h) = ((N + d)^2 - N^2) / N^2 := by
      change (d / N) * (2 + d / N) = _
      field_simp
      ring
    have hr : h * (2 + h) < Real.sqrt N / N := by
      rw [he]
      apply (div_lt_div_iff₀ (sq_pos_of_pos hN) hN).2
      nlinarith only [mul_lt_mul_of_pos_right htrial hN]
    have hs := (sq_lt_sq₀ (show 0 ≤ h * (2 + h) by positivity) (by positivity)).2 hr
    have he' : (Real.sqrt N / N)^2 = 1 / N := by
      rw [div_pow, Real.sq_sqrt hN.le]
      field_simp
    rw [he'] at hs
    nlinarith only [hs]
  slope_pos := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn' := hn₀.ne'
    have h := upperWallSlope_pos_of_ordinaryRows r (by omega)
    have he : upperWallHeight n (r.d n) + 2 * (upperWallHeight n (r.d n))^2 - 1 / (n : ℝ) =
        upperWallSlope n (r.d n) / (n : ℝ) := by
      unfold upperWallSlope upperWallHeight
      field_simp
      ring
    rw [he]
    exact div_pos h hn₀

theorem UpperWallParameters.ofRows_rank {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) :
    (ofRows r hn).rank = (n : ℝ) := by simp [rank, ofRows]

theorem UpperWallParameters.ofRows_c {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) :
    (ofRows r hn).c = upperWallSlope n (r.d n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold c σ ofRows upperWallSlope upperWallHeight
  dsimp only
  field_simp
  ring

theorem UpperWallParameters.ofRows_v {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) (t : ℝ) :
    (ofRows r hn).v t = upperWallVelocity r t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold v ν a ofRows upperWallHeight upperWallVelocity
  dsimp only
  rw [r.scale_eq n]
  field_simp

theorem UpperWallParameters.ofRows_Z {n : ℕ} (r : OrdinaryRows n) (hn : 4 ≤ n) (t : ℝ) :
    (ofRows r hn).Z t = upperWallPosition r t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold Z S a R ofRows upperWallHeight upperWallR upperWallU upperWallPosition
  dsimp only
  rw [r.scale_eq n]
  field_simp
  ring

end

end SJA
