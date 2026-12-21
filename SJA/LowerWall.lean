module

public import SJA.WallBounds
public import SJA.RowBounds
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

/-- Scalar data at the lower wall of a row of rank at least four. The normalized
width represents $J(t)/t^2$, with its continuous extension at zero. -/
structure LowerWallData where
  n : ℕ
  rank_ge : 4 ≤ n
  t : ℝ
  time_mem : t ∈ Icc 0 1
  d : ℝ
  offset_lower : 85 / 100 < d
  offset_upper : d ≤ (n : ℝ) / 4
  normalizedWidth : ℝ
  width_nonneg : 0 ≤ normalizedWidth
  width_le_beta : normalizedWidth ≤ beta t
  width_le_three_halves : normalizedWidth ≤ 3 / 2

namespace LowerWallData

noncomputable section

variable (a : LowerWallData)

def s : ℝ := a.n + a.d
def alpha : ℝ := a.d - beta a.t
def eta : ℝ := a.t * beta a.t
def zeta : ℝ := a.t * (11 / (5 - 3 * a.t)^2)
def v : ℝ := a.s + a.t * a.alpha
def Z : ℝ := a.s^2 + 2 * a.s * a.t + a.t^2 * (a.d - a.normalizedWidth)
def p : ℝ := (a.d - 1 / 2) / (2 * a.s + 1)
def L : ℝ := 2 * (a.s + a.t + a.s * a.p) - a.t^2 / 4
def ell : ℝ := translationBaseline a.n a.t a.v a.Z
def rho : ℝ := (a.alpha - 1)^2 + a.d - 1 - a.normalizedWidth

/-- Equation (9.5) after cancelling its removable singularity at zero. -/
def theta : ℝ :=
  (3 * a.alpha - a.zeta - (a.t / a.v^2) *
    ((a.alpha - 1) * ((2 * a.v + a.s) * a.alpha - (a.v + a.s) * a.zeta) +
      (beta a.t - a.normalizedWidth) * (a.s + a.t * a.zeta))) / 2

private theorem rank_real_ge : (4 : ℝ) ≤ a.n := by exact_mod_cast a.rank_ge

private theorem d_pos : 0 < a.d := by linarith [a.offset_lower]

private theorem rho_lower : -(1 / 4 : ℝ) ≤ a.rho := by
  unfold rho
  have he : a.d = a.alpha + beta a.t := by unfold alpha; ring
  nlinarith [a.width_le_beta, sq_nonneg (a.alpha - 1 / 2)]

theorem s_lower : 97 / 20 < a.s := by
  unfold s
  linarith [a.rank_real_ge, a.offset_lower]

theorem s_pos : 0 < a.s := by linarith [a.s_lower]

private theorem d_le_s_div_five : a.d ≤ a.s / 5 := by
  unfold s
  linarith [a.offset_upper]

private theorem t_sq_le_t : a.t^2 ≤ a.t := by
  nlinarith [mul_nonneg a.time_mem.1 (sub_nonneg.2 a.time_mem.2)]

private theorem eta_bounds : 0 ≤ a.eta ∧ a.eta ≤ 2 := by
  have hb := beta_bounds a.time_mem
  have hβ : 0 ≤ beta a.t := by linarith [hb.1]
  exact ⟨mul_nonneg a.time_mem.1 hβ, by
    unfold eta
    nlinarith [mul_le_mul_of_nonneg_right a.time_mem.2 hβ, hb.2]⟩

theorem v_lower : 3 * a.s / 4 < a.v := by
  have hx : -(23 / 20 : ℝ) < a.alpha := by
    unfold alpha
    linarith [a.offset_lower, (beta_bounds a.time_mem).2]
  have hy := mul_nonneg a.time_mem.1 (show 0 ≤ a.alpha + 23 / 20 by linarith)
  unfold v
  nlinarith [hy, a.s_lower, a.time_mem.2]

theorem v_gt_three : 3 < a.v := by linarith [a.v_lower, a.s_lower]

theorem v_pos : 0 < a.v := by linarith [a.v_gt_three]

theorem s_le_v_add_time : a.s ≤ a.v + 2 * a.t := by
  have hb := (beta_bounds a.time_mem).2
  have h : 0 ≤ a.alpha + 2 := by unfold alpha; linarith [a.d_pos]
  unfold v
  nlinarith [mul_nonneg a.time_mem.1 h]

theorem Z_lower : a.s * (a.s + a.t) ≤ a.Z := by
  have hmul := mul_le_mul_of_nonneg_right a.time_mem.2 a.width_nonneg
  have h : 0 ≤ a.s + a.t * a.d - a.t * a.normalizedWidth := by
    linarith [a.s_lower, mul_nonneg a.time_mem.1 a.d_pos.le, a.width_le_three_halves]
  unfold Z
  nlinarith [mul_nonneg a.time_mem.1 h]

theorem Z_upper : a.Z ≤ (3 / 2) * a.s^2 := by
  have h1 := mul_le_mul_of_nonneg_right a.time_mem.2 a.s_pos.le
  have h2 := mul_le_mul_of_nonneg_right (a.t_sq_le_t.trans a.time_mem.2) a.d_pos.le
  have h3 := mul_nonneg (sq_nonneg a.t) a.width_nonneg
  have h4 := mul_nonneg a.s_pos.le (show 0 ≤ a.s / 2 - 11 / 5 by linarith [a.s_lower])
  unfold Z
  nlinarith [a.d_le_s_div_five]

theorem Z_pos : 0 < a.Z :=
  (mul_pos a.s_pos (add_pos_of_pos_of_nonneg a.s_pos a.time_mem.1)).trans_le a.Z_lower

theorem p_pos : 0 < a.p := by
  unfold p
  exact div_pos (by linarith [a.offset_lower]) (by linarith [a.s_pos])

theorem p_mul_identity : (2 * a.s + 1) * a.p = a.d - 1 / 2 := by
  have hs : 2 * a.s + 1 ≠ 0 := by linarith [a.s_pos]
  unfold p
  field_simp

private theorem p_lt : a.p < a.d / (2 * a.s) := by
  apply (lt_div_iff₀ (by linarith [a.s_pos])).2
  nlinarith [a.p_mul_identity, a.p_pos]

private theorem L_expanded : a.L = 2 * a.s + 2 * a.t + a.d - 1 / 2 - a.p - a.t^2 / 4 := by
  unfold L
  linarith [a.p_mul_identity]

theorem ell_bounds : 0 < a.ell ∧ a.ell < 1 := by
  have hn : (0 : ℝ) < a.n := by linarith [a.rank_real_ge]
  have hv := a.v_pos
  have hden : 0 < a.v + 2 * a.t := a.s_pos.trans_le a.s_le_v_add_time
  have h1 : a.v / (a.v + 2 * a.t) ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith [a.time_mem.1]
  have h2 : 0 < 2 * (a.n : ℝ) / a.Z := div_pos (by positivity) a.Z_pos
  have h3 : 2 * a.t / (a.v + 2 * a.t) ≤ 2 / a.s := by
    apply (div_le_div_iff₀ hden a.s_pos).2
    nlinarith [a.s_le_v_add_time, mul_le_mul_of_nonneg_right a.time_mem.2 a.s_pos.le]
  have h4 : 2 * (a.n : ℝ) / a.Z ≤ 2 / a.s := by
    apply (div_le_div_iff₀ a.Z_pos a.s_pos).2
    have hns : (a.n : ℝ) ≤ a.s := by unfold s; linarith [a.d_pos]
    nlinarith [a.Z_lower, mul_nonneg a.s_pos.le a.time_mem.1,
      mul_le_mul_of_nonneg_right hns a.s_pos.le]
  have h5 : (4 : ℝ) / a.s < 1 := (div_lt_iff₀ a.s_pos).2 (by linarith [a.s_lower])
  have hvdiv : a.v / (a.v + 2 * a.t) = 1 - 2 * a.t / (a.v + 2 * a.t) := by
    field_simp
    ring
  unfold ell translationBaseline
  constructor
  · rw [hvdiv]
    have h6 : (4 : ℝ) / a.s = 2 / a.s + 2 / a.s := by ring
    linarith
  · linarith

private def multiplier : ℝ := a.L - (1 + 3 * a.t / a.v) * a.eta^2

private theorem multiplier_bounds : 0 < a.multiplier ∧ a.multiplier < 3 * (a.v + 2 * a.t) := by
  have hn := a.rank_real_ge
  have ht := a.time_mem
  have hη := a.eta_bounds
  have hp := a.p_pos
  have hs := a.s_pos
  have hv := a.v_pos
  have hηsq : a.eta^2 ≤ 4 := by
    have h := (sq_le_sq₀ hη.1 (by norm_num : (0 : ℝ) ≤ 2)).2 hη.2
    norm_num at h
    exact h
  have hlo : 2 * a.s - 1 / 4 ≤ a.L := by
    unfold L
    nlinarith [mul_nonneg hs.le hp.le, a.t_sq_le_t, ht.1, ht.2]
  have hhi : a.L < 3 * a.s := by
    rw [a.L_expanded]
    have hsn : a.s = (a.n : ℝ) + a.d := rfl
    linarith [sq_nonneg a.t, ht.2, hp]
  have hz : 0 ≤ 3 * a.t / a.v := by have := ht.1; positivity
  have hz' : 3 * a.t / a.v < 1 := (div_lt_iff₀ hv).2 (by linarith [a.v_gt_three, ht.2])
  have hηt : (1 + 3 * a.t / a.v) * a.eta^2 ≤ 8 := by
    have h := mul_le_mul (show 1 + 3 * a.t / a.v ≤ 2 by linarith) hηsq (sq_nonneg _) (by norm_num)
    linarith
  have hηt₀ : 0 ≤ (1 + 3 * a.t / a.v) * a.eta^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold multiplier
  constructor
  · linarith [a.s_lower]
  · linarith [a.s_le_v_add_time]

private theorem multiplier_mul_ell : a.L * a.ell - a.eta^2 ≤ a.multiplier * a.ell := by
  have hℓ := a.ell_bounds
  have hn : 4 * a.s / 5 ≤ (a.n : ℝ) := by
    unfold s
    linarith [a.offset_upper]
  have he : a.v - (a.v + 2 * a.t) * a.ell = 2 * (a.n : ℝ) * (a.v + 2 * a.t) / a.Z := by
    have hden := (a.s_pos.trans_le a.s_le_v_add_time).ne'
    have hZ := a.Z_pos.ne'
    unfold ell translationBaseline
    field_simp
    ring
  have hright : 1 ≤ 2 * (a.n : ℝ) * (a.v + 2 * a.t) / a.Z := by
    apply (le_div_iff₀ a.Z_pos).2
    have hn₀ : (0 : ℝ) ≤ a.n := by positivity
    have h := mul_le_mul hn a.s_le_v_add_time a.s_pos.le hn₀
    nlinarith [a.Z_upper, sq_nonneg a.s]
  have htime : a.t * a.ell ≤ 1 := by
    nlinarith [mul_le_mul a.time_mem.2 hℓ.2.le hℓ.1.le (by norm_num : (0 : ℝ) ≤ 1)]
  have hle : (1 + 3 * a.t / a.v) * a.ell ≤ 1 := by
    calc
      _ = (a.v + 3 * a.t) * a.ell / a.v := by
        have hv := a.v_pos.ne'
        field_simp
      _ ≤ 1 := by
        apply (div_le_iff₀ a.v_pos).2
        linarith
  unfold multiplier
  nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg a.eta)]

private theorem L_time_term :
    2 * a.t * a.L / (a.v + 2 * a.t) ≤ 4 * a.t + (a.d + 6 * a.t) / (4 * a.s) := by
  let D := a.v + 2 * a.t
  have hD : a.s ≤ D := a.s_le_v_add_time
  have hD₀ : 0 < D := a.s_pos.trans_le hD
  have ht := a.time_mem
  have hcut : a.L - 2 * D ≤ (1 - 2 * a.t) * (a.d - 1 / 2) + 3 / 4 := by
    rw [a.L_expanded]
    have hb := mul_le_mul_of_nonneg_left (beta_bounds ht).2 (show 0 ≤ 2 * a.t by linarith [ht.1])
    have hq := mul_nonneg (sub_nonneg.2 ht.2) (show 0 ≤ 3 - a.t by linarith [ht.2])
    dsimp [D, v, alpha]
    nlinarith [a.p_pos]
  have hscaled : 2 * a.t * (a.L - 2 * D) ≤ (a.d + 6 * a.t) / 4 := by
    have hq : 2 * a.t * (1 - 2 * a.t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * a.t - 1 / 2)]
    have h1 := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * a.t by linarith [ht.1])
    have h2 := mul_le_mul_of_nonneg_right hq (show 0 ≤ a.d - 1 / 2 by linarith [a.offset_lower])
    nlinarith
  change 2 * a.t * a.L / D ≤ _
  calc
    _ = 4 * a.t + (2 * a.t * (a.L - 2 * D)) / D := by field_simp; ring
    _ ≤ 4 * a.t + ((a.d + 6 * a.t) / 4) / D :=
      add_le_add_right (div_le_div_of_nonneg_right hscaled hD₀.le) _
    _ ≤ 4 * a.t + ((a.d + 6 * a.t) / 4) / a.s := by
      have hnum : 0 ≤ (a.d + 6 * a.t) / 4 := by linarith [a.d_pos, ht.1]
      exact add_le_add_right (div_le_div_of_nonneg_left hnum a.s_pos hD) _
    _ = _ := by rw [div_div]

private theorem L_position_term :
    2 * (a.n : ℝ) * a.L / a.Z ≤ 4 - 4 * (a.d + 2 * a.t) / (3 * a.s) := by
  let n : ℝ := a.n
  have hs : a.s = n + a.d := rfl
  have hn : 0 ≤ n := by positivity
  have ht := a.time_mem
  have hiden : 2 * a.Z - n * a.L - a.s * (a.d + 2 * a.t) =
      a.d^2 + 2 * a.t * a.d + n * (1 / 2 + a.p + a.t^2 / 4) +
        2 * a.t^2 * (a.d - a.normalizedWidth) := by
    rw [a.L_expanded]
    unfold Z
    rw [hs]
    ring
  have hdiff : 0 ≤ 2 * a.Z - n * a.L - a.s * (a.d + 2 * a.t) := by
    rw [hiden]
    have h1 := mul_le_mul_of_nonneg_right a.t_sq_le_t a.d_pos.le
    have h2 := mul_nonneg (sq_nonneg a.t) (show 0 ≤ 2 * a.d - a.normalizedWidth by
      linarith [a.offset_lower, a.width_le_three_halves])
    have h3 : 0 ≤ n * (1 / 2 + a.p + a.t^2 / 4) := mul_nonneg hn (by linarith [a.p_pos, sq_nonneg a.t])
    nlinarith [sq_nonneg a.d]
  have htop : 2 * n * a.L / a.Z ≤ 4 - (2 * a.s * (a.d + 2 * a.t)) / a.Z := by
    calc
      _ ≤ (4 * a.Z - 2 * a.s * (a.d + 2 * a.t)) / a.Z :=
        div_le_div_of_nonneg_right (by linarith) a.Z_pos.le
      _ = _ := by have := a.Z_pos.ne'; field_simp
  have hr : 4 * (a.d + 2 * a.t) / (3 * a.s) ≤ (2 * a.s * (a.d + 2 * a.t)) / a.Z := by
    apply (div_le_div_iff₀ (by linarith [a.s_pos]) a.Z_pos).2
    have hk : 0 ≤ a.d + 2 * a.t := by linarith [a.d_pos, ht.1]
    nlinarith [mul_le_mul_of_nonneg_right a.Z_upper hk]
  linarith

private theorem L_mul_ell_lower :
    3 * a.d - 2 * a.t - 5 / 2 - a.t^2 / 4 - a.eta^2 + 7 * (a.d + 2 * a.t) / (12 * a.s) <
      a.L * a.ell - a.eta^2 - 2 * ((a.n : ℝ) - 1) := by
  have hD := (a.s_pos.trans_le a.s_le_v_add_time).ne'
  have hZ := a.Z_pos.ne'
  have h := a.L_time_term
  have h' := a.L_position_term
  have hident : a.L * a.ell = a.L - 2 * a.t * a.L / (a.v + 2 * a.t) -
      2 * (a.n : ℝ) * a.L / a.Z := by
    unfold ell translationBaseline
    field_simp
    ring
  rw [hident]
  have hfrac : a.d / (2 * a.s) + (a.d + 6 * a.t) / (4 * a.s) =
      4 * (a.d + 2 * a.t) / (3 * a.s) - 7 * (a.d + 2 * a.t) / (12 * a.s) := by
    have := a.s_pos.ne'
    field_simp
    ring
  have hs : a.s = (a.n : ℝ) + a.d := rfl
  linarith [a.p_lt, a.L_expanded]

private theorem zeta_bounds : 0 ≤ a.zeta ∧ a.zeta ≤ 11 / 4 := by
  have ht := a.time_mem
  have hd : 2 ≤ 5 - 3 * a.t := by linarith [ht.2]
  have hd' : 0 < 5 - 3 * a.t := by linarith
  have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hd'.le).2 hd
  unfold zeta
  refine ⟨mul_nonneg ht.1 (by positivity), ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hd')).2
  nlinarith [ht.2]

private theorem theta_error_lower :
    -(3 * a.v^2 / (4 * a.s)) ≤
      (a.alpha - 1) * ((2 * a.v + a.s) * a.alpha - (a.v + a.s) * a.zeta) := by
  have hs := a.s_pos
  have hv := a.v_pos
  have hz := a.zeta_bounds
  by_cases h : a.alpha ≤ 0
  · have h1 : a.alpha - 1 ≤ 0 := by linarith
    have h2 : (2 * a.v + a.s) * a.alpha - (a.v + a.s) * a.zeta ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * a.v + a.s by positivity) h,
        mul_nonneg (show 0 ≤ a.v + a.s by positivity) hz.1]
    exact (neg_nonpos.2 (by positivity)).trans (mul_nonneg_of_nonpos_of_nonpos h1 h2)
  · have ha : 0 ≤ a.alpha := (le_of_not_ge h)
    have hsv : a.s ≤ a.v := by
      unfold v
      nlinarith [mul_nonneg a.time_mem.1 ha]
    let A := 2 * a.v + a.s
    let ξ := (a.v + a.s) * a.zeta / A
    have hA : 0 < A := by dsimp [A]; positivity
    have hξ : 0 ≤ ξ := by
      exact div_nonneg (mul_nonneg (by positivity) hz.1) hA.le
    have hξ' : ξ ≤ 2 := by
      have hscale := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ a.v + a.s by positivity)
      have hscl : (a.v + a.s) * (11 / 4) ≤ 2 * A := by dsimp [A]; linarith
      exact (div_le_iff₀ hA).2 (hscale.trans hscl)
    have hpar : -(1 / 4 : ℝ) ≤ (a.alpha - 1) * (a.alpha - ξ) := by
      nlinarith [sq_nonneg (a.alpha - (1 + ξ) / 2), mul_nonneg hξ (sub_nonneg.2 hξ')]
    have hprod : (a.alpha - 1) * ((2 * a.v + a.s) * a.alpha - (a.v + a.s) * a.zeta) =
        A * ((a.alpha - 1) * (a.alpha - ξ)) := by
      change (a.alpha - 1) * (A * a.alpha - (a.v + a.s) * a.zeta) = _
      dsimp [ξ]
      field_simp
    have hA' : A / 4 ≤ 3 * a.v^2 / (4 * a.s) := by
      apply (le_div_iff₀ (by positivity)).2
      dsimp [A]
      nlinarith [mul_nonneg (sub_nonneg.2 hsv) (show 0 ≤ 3 * a.v + a.s by positivity)]
    rw [hprod]
    nlinarith [mul_le_mul_of_nonneg_left hpar hA.le]

theorem theta_upper : 2 * a.theta ≤ 3 * a.alpha - a.zeta + 3 * a.t / (4 * a.s) := by
  have hz := a.zeta_bounds.1
  have h := a.theta_error_lower
  have hs := a.s_pos
  have hv := a.v_pos
  have ht := a.time_mem.1
  have hsurd : 0 ≤ (beta a.t - a.normalizedWidth) * (a.s + a.t * a.zeta) :=
    mul_nonneg (sub_nonneg.2 a.width_le_beta) (by positivity)
  have hexact : (a.t / a.v^2) * -(3 * a.v^2 / (4 * a.s)) = -(3 * a.t / (4 * a.s)) := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ a.t / a.v^2 by positivity)
  rw [hexact] at hmul
  unfold theta
  nlinarith [mul_nonneg (show 0 ≤ a.t / a.v^2 by positivity) hsurd]

theorem theta_eq_contactTheta (ht : 0 < a.t) :
    a.theta = contactTheta a.t a.v a.Z (a.s + a.t * a.zeta) := by
  have hv := a.v_pos.ne'
  have ht' := ht.ne'
  unfold theta contactTheta
  field_simp
  rw [show a.v = a.s + a.t * a.alpha from rfl, show a.Z =
    a.s^2 + 2 * a.s * a.t + a.t^2 * (a.d - a.normalizedWidth) from rfl]
  unfold alpha
  ring

theorem theta_at_zero (ht : a.t = 0) : a.theta = (3 / 2) * (a.d - beta 0) := by
  simp [theta, zeta, alpha, ht]
  ring

/-- The final scalar comparison of Section 10. -/
theorem scalar_comparison :
    2 * ((a.n : ℝ) - 1 + a.theta) < a.L * a.ell - a.eta^2 := by
  have h := a.L_mul_ell_lower
  have hΘ := a.theta_upper
  have hw := lowerWall_width_nonneg a.time_mem
  change 0 ≤ 3 * beta a.t + a.zeta - 2 * a.t - 5 / 2 - a.t^2 / 4 - a.eta^2 at hw
  have hr : 3 * a.t / (4 * a.s) < 7 * (a.d + 2 * a.t) / (12 * a.s) := by
    apply (div_lt_div_iff₀ (by linarith [a.s_pos]) (by linarith [a.s_pos])).2
    have hp : 0 < a.s * (7 * a.d + 5 * a.t) := mul_pos a.s_pos
      (by linarith [a.d_pos, a.time_mem.1])
    nlinarith
  unfold alpha at hΘ
  linarith

private theorem translation_term_upper {i w X Y : ℝ} (hw : 0 < w) (hi : i ≤ a.n)
    (hcoef : 0 ≤ i - (a.n : ℝ) * Y / X ∧ i - (a.n : ℝ) * Y / X ≤ (a.n : ℝ) - i) :
    translationTerm a.n i a.t a.v w X Y ≤ ((a.n : ℝ) - i) *
      (1 + 2 * a.t * max (w - a.v) 0 / ((a.v + 2 * a.t) * a.v)) := by
  have ht := a.time_mem.1
  have hv := a.v_pos
  have hden : 0 < a.v + 2 * a.t := a.s_pos.trans_le a.s_le_v_add_time
  have hk : 0 ≤ (a.n : ℝ) - i := sub_nonneg.2 hi
  by_cases h : w ≤ a.v
  · have hε : max (w - a.v) 0 = 0 := max_eq_right (sub_nonpos.2 h)
    unfold translationTerm
    rw [hε]
    have hn : 0 ≤ (i - (a.n : ℝ) * Y / X) * (2 * a.t * (a.v - w) / ((a.v + 2 * a.t) * w)) := by
      have hcoef₀ := hcoef.1
      have hdiff : 0 ≤ a.v - w := sub_nonneg.2 h
      positivity
    simp
    linarith
  · have hε : max (w - a.v) 0 = w - a.v := max_eq_left (sub_nonneg.2 (le_of_not_ge h))
    have hε₀ : 0 ≤ w - a.v := sub_nonneg.2 (le_of_not_ge h)
    let A := i - (a.n : ℝ) * Y / X
    let k := (a.n : ℝ) - i
    let D := a.v + 2 * a.t
    have hquot : 2 * a.t * (w - a.v) / (D * w) ≤ 2 * a.t * (w - a.v) / (D * a.v) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hden hv)
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) hden.le)
    have hscale : A * (2 * a.t * (w - a.v) / (D * w)) ≤
        k * (2 * a.t * (w - a.v) / (D * a.v)) := by
      exact mul_le_mul hcoef.2 hquot (by change 0 ≤ 2 * a.t * (w - a.v) / _; positivity) hk
    unfold translationTerm
    rw [hε]
    change k - A * (2 * a.t * (a.v - w) / (D * w)) ≤ k * (1 + 2 * a.t * (w - a.v) / (D * a.v))
    rw [show a.v - w = -(w - a.v) by ring]
    simp only [mul_neg, neg_div, sub_neg_eq_add, mul_add, mul_one]
    linarith

private theorem multiplier_cut_bound {i w X Y : ℝ} (hw : 0 < w) (hi : i ≤ a.n)
    (hcoef : 0 ≤ i - (a.n : ℝ) * Y / X ∧ i - (a.n : ℝ) * Y / X ≤ (a.n : ℝ) - i)
    (hε : max (w - a.v) 0 ≤ a.eta^2 / 4) :
    a.multiplier * translationTerm a.n i a.t a.v w X Y ≤ ((a.n : ℝ) - i) *
      (a.L - a.eta^2 - 6 * a.t^2 * max (w - a.v) 0 / a.v) := by
  let ε := max (w - a.v) 0
  let D := a.v + 2 * a.t
  let k := (a.n : ℝ) - i
  have hK : 0 < a.multiplier ∧ a.multiplier ≤ 3 * D :=
    ⟨a.multiplier_bounds.1, a.multiplier_bounds.2.le⟩
  have hk : 0 ≤ k := sub_nonneg.2 hi
  have hv := a.v_pos
  have ht := a.time_mem.1
  have hε₀ : 0 ≤ ε := le_max_right _ _
  have hD : 0 < D := a.s_pos.trans_le a.s_le_v_add_time
  have hterm := a.translation_term_upper hw hi hcoef
  change _ ≤ k * (1 + 2 * a.t * ε / (D * a.v)) at hterm
  have hscaled : a.multiplier * (2 * a.t * ε / (D * a.v)) ≤ 6 * a.t * ε / a.v := by
    calc
      _ ≤ (3 * D) * (2 * a.t * ε / (D * a.v)) :=
        mul_le_mul_of_nonneg_right hK.2 (by positivity)
      _ = _ := by field_simp; ring
  have hε' : 6 * (a.t^2 + a.t) * ε ≤ 3 * a.t * a.eta^2 := by
    have h1 := mul_le_mul_of_nonneg_right a.t_sq_le_t hε₀
    have h2 := mul_le_mul_of_nonneg_left hε ht
    nlinarith
  have hcombine : a.multiplier + 6 * a.t * ε / a.v ≤ a.L - a.eta^2 - 6 * a.t^2 * ε / a.v := by
    have hdiv := div_le_div_of_nonneg_right hε' hv.le
    unfold multiplier
    simp only [div_eq_mul_inv] at hdiv ⊢
    nlinarith only [hdiv]
  change _ ≤ k * (a.L - a.eta^2 - 6 * a.t^2 * ε / a.v)
  calc
    _ ≤ a.multiplier * (k * (1 + 2 * a.t * ε / (D * a.v))) := mul_le_mul_of_nonneg_left hterm hK.1.le
    _ = k * (a.multiplier + a.multiplier * (2 * a.t * ε / (D * a.v))) := by ring
    _ ≤ k * (a.multiplier + 6 * a.t * ε / a.v) := mul_le_mul_of_nonneg_left (by linarith) hk
    _ ≤ _ := mul_le_mul_of_nonneg_left hcombine hk

/-- The weighted lower bound (10.1) from the pointwise estimates in (10.3)
and the translation identity for the actual position X. -/
theorem weighted_lower_bound {ι : Type*} [Fintype ι] {ω w Y i : ι → ℝ} {X : ℝ}
    (hX : a.Z ≤ X) (hw : ∀ j, 0 < w j) (hi : ∀ j, i j ≤ a.n) (hω : ∀ j, 0 ≤ ω j)
    (hcoef : ∀ j, 0 ≤ i j - (a.n : ℝ) * Y j / X ∧ i j - (a.n : ℝ) * Y j / X ≤ (a.n : ℝ) - i j)
    (hε : ∀ j, max (w j - a.v) 0 ≤ a.eta^2 / 4)
    (hcut : ∀ j, ((a.n : ℝ) - i j) * (a.L - a.eta^2 - 6 * a.t^2 * max (w j - a.v) 0 / a.v) ≤
      contactTerm a.v a.Z (w j) (Y j))
    (htrans : (∑ j, ω j * translationTerm a.n (i j) a.t a.v (w j) X (Y j)) =
      translationBaseline a.n a.t a.v X) :
    a.L * a.ell - a.eta^2 ≤ ∑ j, ω j * contactTerm a.v a.Z (w j) (Y j) := by
  have hK := a.multiplier_bounds.1.le
  calc
    _ ≤ a.multiplier * a.ell := a.multiplier_mul_ell
    _ ≤ a.multiplier * translationBaseline a.n a.t a.v X :=
      mul_le_mul_of_nonneg_left (translationBaseline_mono (by positivity) a.Z_pos hX) hK
    _ = ∑ j, ω j * (a.multiplier * translationTerm a.n (i j) a.t a.v (w j) X (Y j)) := by
      rw [← htrans, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left ((a.multiplier_cut_bound (hw j) (hi j) (hcoef j) (hε j)).trans
        (hcut j)) (hω j)

end

end LowerWallData

/-- Earlier-row quantities used in the pointwise estimate (10.3). -/
structure LowerWallCut (a : LowerWallData) where
  i : ℕ
  index_pos : 1 ≤ i
  index_lt : i < a.n
  previousOffset : ℝ
  offset_pos : 0 < previousOffset
  offset_sq_lt : previousOffset^2 < (i : ℝ) / 4
  second_offset_lt : i = 2 → previousOffset < 614 / 1000
  large_offset_gt : 6 ≤ i → 1 < previousOffset
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  loss_le_beta : loss ≤ beta a.t
  normalizedLoss : ℝ
  normalizedLoss_nonneg : 0 ≤ normalizedLoss
  normalizedLoss_le_width : normalizedLoss ≤ a.normalizedWidth
  first_row : i = 1 → loss = previousOffset ∧ normalizedLoss = previousOffset
  small_loss : i ≤ 5 → loss ≤ previousOffset
  gap_lower : ((a.n : ℝ) - i) / (2 * a.s + 1) ≤ a.d - previousOffset
  gap_upper : a.d - previousOffset ≤ ((a.n : ℝ) - i) / 4
  gap_square : (a.d - previousOffset)^2 - (a.d - previousOffset) ≤ (((a.n : ℝ) - i) - 1) / 4
  cancellation : 2 * (a.s + a.t) * (a.d - previousOffset) -
    a.t^2 * (a.normalizedWidth - normalizedLoss) ≥ 2 * a.s * ((a.n : ℝ) - i) * a.p

namespace LowerWallCut

noncomputable section

variable {a : LowerWallData} (c : LowerWallCut a)

def k : ℝ := (a.n : ℝ) - c.i
def gap : ℝ := a.d - c.previousOffset
def s : ℝ := c.i + c.previousOffset
def w : ℝ := c.s + a.t * (c.previousOffset - c.loss)
def Y : ℝ := c.s^2 + 2 * a.t * c.s + a.t^2 * (c.previousOffset - c.normalizedLoss)
def q : ℝ := (beta a.t - c.loss) - c.gap
def epsilon : ℝ := max (c.w - a.v) 0
def tau : ℝ := (a.v - c.w) / c.k
def rhoPrev : ℝ := (c.previousOffset - c.loss - 1)^2 + c.previousOffset - 1 - c.normalizedLoss
def remainder : ℝ := (c.q^2 - c.gap) / c.k + c.tau * (c.rhoPrev / c.w - a.rho / a.v)

private theorem k_ge_one : 1 ≤ c.k := by
  have h : c.i + 1 ≤ a.n := c.index_lt
  have h' : (c.i : ℝ) + 1 ≤ a.n := by exact_mod_cast h
  unfold k
  linarith

private theorem k_pos : 0 < c.k := by linarith [c.k_ge_one]

private theorem gap_nonneg : 0 ≤ c.gap :=
  (div_nonneg c.k_pos.le (by linarith [a.s_pos])).trans c.gap_lower

theorem w_pos : 0 < c.w := by
  have ht := a.time_mem
  by_cases h : c.i = 1
  · obtain ⟨hloss, _⟩ := c.first_row h
    unfold w s
    rw [hloss]
    have hi : (0 : ℝ) < c.i := by exact_mod_cast (show 0 < c.i by omega)
    simp only [sub_self, mul_zero, add_zero]
    positivity [c.offset_pos]
  · have hi : (2 : ℝ) ≤ c.i := by
      exact_mod_cast (show 2 ≤ c.i by have := c.index_pos; omega)
    have hδ : c.loss ≤ 2 := c.loss_le_beta.trans (beta_bounds ht).2
    have hprod := mul_le_mul hδ ht.2 ht.1 (by norm_num : (0 : ℝ) ≤ 2)
    have hpos := mul_nonneg ht.1 c.offset_pos.le
    unfold w s
    nlinarith [c.offset_pos]

private theorem v_sub_w : a.v - c.w = c.k + c.gap - a.t * c.q := by
  unfold w s LowerWallData.v LowerWallData.s LowerWallData.alpha q k gap
  ring

private theorem w_sub_v_le : c.w - a.v ≤ a.eta - c.k := by
  have ht := a.time_mem.1
  have hn := mul_nonneg ht c.loss_nonneg
  have hg := mul_nonneg ht c.gap_nonneg
  have he := c.v_sub_w
  unfold q at he
  unfold LowerWallData.eta
  nlinarith [c.gap_nonneg]

private theorem epsilon_le_one : c.epsilon ≤ 1 := by
  unfold epsilon
  exact max_le (by linarith [c.w_sub_v_le, a.eta_bounds.2, c.k_ge_one]) (by norm_num)

theorem epsilon_bound : c.epsilon ≤ a.eta^2 / 4 := by
  unfold epsilon
  refine max_le ?_ (by positivity)
  nlinarith [c.w_sub_v_le, c.k_ge_one, sq_nonneg (a.eta - 2)]

theorem ratio_lt_two : c.w / a.v < 2 := by
  have hε : c.w - a.v ≤ c.epsilon := le_max_left _ _
  apply (div_lt_iff₀ a.v_pos).2
  linarith [a.v_gt_three, c.epsilon_le_one]

theorem ratio_le_two : c.w / a.v ≤ 2 := c.ratio_lt_two.le

private theorem rhoPrev_over_w_le : c.rhoPrev / c.w ≤ 1 / 4 + c.loss^2 / 6 := by
  by_cases h1 : c.i = 1
  · obtain ⟨hloss, hnormalized⟩ := c.first_row h1
    have h : c.rhoPrev = 0 := by unfold rhoPrev; rw [hloss, hnormalized]; ring
    rw [h, zero_div]
    positivity
  · have ht := a.time_mem
    have hw := c.w_pos
    apply (div_le_iff₀ hw).2
    by_cases h5 : c.i ≤ 5
    · have hloss := c.small_loss h5
      have hi5 : (c.i : ℝ) ≤ 5 := by exact_mod_cast h5
      have hle : c.previousOffset ≤ 2 := by
        apply (sq_le_sq₀ c.offset_pos.le (by norm_num)).1
        nlinarith [c.offset_sq_lt]
      have hp : 0 ≤ c.previousOffset - c.loss := sub_nonneg.2 hloss
      have hq : c.previousOffset - c.loss ≤ 2 := by linarith [c.loss_nonneg]
      have hsq : (c.previousOffset - c.loss - 1)^2 ≤ 1 := by
        nlinarith [mul_nonneg hp (sub_nonneg.2 hq)]
      have hr : c.rhoPrev ≤ c.previousOffset := by
        unfold rhoPrev
        linarith [c.normalizedLoss_nonneg]
      have hi : 3 * c.previousOffset ≤ (c.i : ℝ) := by
        by_cases h2 : c.i = 2
        · have hi2 : (c.i : ℝ) = 2 := by exact_mod_cast h2
          linarith [c.second_offset_lt h2]
        · have hi3 : (3 : ℝ) ≤ c.i := by
            exact_mod_cast (show 3 ≤ c.i by have := c.index_pos; omega)
          apply (sq_le_sq₀ (by positivity [c.offset_pos]) (by positivity)).1
          nlinarith [c.offset_sq_lt, mul_nonneg (show 0 ≤ (c.i : ℝ) by positivity)
            (show 0 ≤ (c.i : ℝ) - 9 / 4 by linarith)]
      have hw' : c.s ≤ c.w := by
        unfold w
        nlinarith [mul_nonneg ht.1 hp]
      have hs : c.s = (c.i : ℝ) + c.previousOffset := rfl
      nlinarith [mul_nonneg (sq_nonneg c.loss) hw.le]
    · have h6 : 6 ≤ c.i := by omega
      have hlarge := c.large_offset_gt h6
      have hi6 : (6 : ℝ) ≤ c.i := by exact_mod_cast h6
      have hδ : c.loss ≤ 2 := c.loss_le_beta.trans (beta_bounds ht).2
      have hw' : (c.i : ℝ) ≤ c.w := by
        have hp := mul_le_mul_of_nonneg_left hδ ht.1
        have hq := mul_nonneg ht.1 (sub_nonneg.2 hlarge.le)
        unfold w s
        nlinarith [ht.2]
      have hr : c.rhoPrev ≤ (c.i : ℝ) / 4 + c.loss^2 := by
        unfold rhoPrev
        nlinarith [c.offset_sq_lt, c.normalizedLoss_nonneg,
          mul_nonneg c.loss_nonneg (sub_nonneg.2 hlarge.le)]
      nlinarith [mul_nonneg (sq_nonneg c.loss) (show 0 ≤ c.w - 6 by linarith)]

private theorem v_sub_w_upper : a.v - c.w ≤ c.k + 2 * c.gap := by
  have ht := a.time_mem
  have h := mul_le_mul_of_nonneg_right ht.2 c.gap_nonneg
  have hm := mul_nonneg ht.1 (sub_nonneg.2 c.loss_le_beta)
  rw [c.v_sub_w]
  unfold q
  nlinarith

private theorem tau_mul_k : c.tau * c.k = a.v - c.w := by
  have hk := c.k_pos.ne'
  unfold tau
  field_simp

private theorem slow_correction_bound (h : c.w ≤ a.v) :
    c.tau * (c.rhoPrev / c.w - a.rho / a.v) ≤ 1 / 4 + c.loss^2 / 4 + 7 / 5 * c.gap / c.k := by
  have hv := a.v_pos
  have hk := c.k_pos
  have hτ₀ : 0 ≤ c.tau := div_nonneg (sub_nonneg.2 h) hk.le
  have hτ : c.tau ≤ 1 + 2 * c.gap / c.k := by
    unfold tau
    apply (div_le_iff₀ hk).2
    have hEq : (1 + 2 * c.gap / c.k) * c.k = c.k + 2 * c.gap := by
      have := hk.ne'
      field_simp
    rw [hEq]
    exact c.v_sub_w_upper
  have hτ' : c.tau ≤ 3 / 2 := by
    have hgap : c.gap ≤ c.k / 4 := c.gap_upper
    have hg : 2 * c.gap / c.k ≤ 1 / 2 :=
      (div_le_iff₀ hk).2 (by linarith)
    linarith
  have hτv : c.tau / (4 * a.v) ≤ 9 / 10 * c.gap / c.k := by
    have hden : 0 < 2 * a.s + 1 := by linarith [a.s_pos]
    have hgap : c.k ≤ c.gap * (2 * a.s + 1) := (div_le_iff₀ hden).1 c.gap_lower
    have hcoef : 2 * a.s + 3 ≤ (18 / 5) * a.v := by linarith [a.s_lower, a.v_lower]
    have hnum : c.tau * c.k ≤ (18 / 5) * a.v * c.gap := by
      rw [c.tau_mul_k]
      nlinarith [c.v_sub_w_upper, mul_le_mul_of_nonneg_right hcoef c.gap_nonneg]
    exact (div_le_div_iff₀ (by positivity) hk).2 (by nlinarith only [hnum])
  have hr := div_le_div_of_nonneg_right a.rho_lower hv.le
  have htop : c.rhoPrev / c.w - a.rho / a.v ≤ 1 / 4 + c.loss^2 / 6 + 1 / (4 * a.v) := by
    have he : (-(1 / 4 : ℝ)) / a.v = -(1 / (4 * a.v)) := by rw [neg_div, div_div]
    rw [he] at hr
    linarith [c.rhoPrev_over_w_le]
  have hmain := mul_le_mul_of_nonneg_left htop hτ₀
  have hquarter : c.tau / 4 ≤ 1 / 4 + c.gap / (2 * c.k) := by
    calc
      _ ≤ (1 + 2 * c.gap / c.k) / 4 := div_le_div_of_nonneg_right hτ (by norm_num)
      _ = _ := by
        have := hk.ne'
        field_simp
        ring
  have hδ := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ c.loss^2 / 6 by positivity)
  simp only [div_eq_mul_inv, mul_inv_rev] at hquarter hτv hmain hδ ⊢
  norm_num at hquarter hτv hmain hδ ⊢
  nlinarith only [hmain, hquarter, hδ, hτv]

private theorem fast_correction_bound (h : a.v < c.w) :
    c.tau * (c.rhoPrev / c.w - a.rho / a.v) ≤ 6 * c.epsilon / a.v := by
  have ht := a.time_mem.1
  have hε : c.epsilon = c.w - a.v := max_eq_left (sub_nonneg.2 h.le)
  have hε₀ : 0 ≤ c.epsilon := le_max_right _ _
  have hk : c.k = 1 := by
    have hk' : c.k < 2 := by linarith [c.w_sub_v_le, a.eta_bounds.2]
    unfold k at hk' ⊢
    have hlt : a.n < c.i + 2 := by exact_mod_cast (show (a.n : ℝ) < c.i + 2 by linarith)
    have hN : a.n = c.i + 1 := by have := c.index_lt; omega
    exact_mod_cast (show (a.n : ℤ) - c.i = 1 by omega)
  have hq : 0 ≤ c.q := by
    by_contra! hbad
    nlinarith [c.v_sub_w, c.k_pos, c.gap_nonneg, mul_nonpos_of_nonneg_of_nonpos ht hbad.le]
  have hgap : c.gap ≤ 1 / 4 := by
    have hg : c.gap ≤ c.k / 4 := c.gap_upper
    rwa [hk] at hg
  have hα : -(23 / 20 : ℝ) < a.alpha := by
    unfold LowerWallData.alpha
    linarith [a.offset_lower, (beta_bounds a.time_mem).2]
  have hdif : a.rho - c.rhoPrev =
      2 * c.q * (1 - a.alpha) - c.q^2 + c.gap - (a.normalizedWidth - c.normalizedLoss) := by
    unfold LowerWallData.rho rhoPrev q gap LowerWallData.alpha
    ring
  have hρ : a.rho - c.rhoPrev ≤ 5 := by
    rw [hdif]
    by_cases ha : a.alpha ≤ 1
    · have hsq : (1 - a.alpha)^2 ≤ (43 / 20)^2 :=
        (sq_le_sq₀ (by linarith) (by norm_num : (0 : ℝ) ≤ 43 / 20)).2 (by linarith)
      nlinarith [sq_nonneg (c.q - (1 - a.alpha)), c.normalizedLoss_le_width]
    · have hm := mul_nonpos_of_nonneg_of_nonpos hq (show 1 - a.alpha ≤ 0 by linarith)
      nlinarith [sq_nonneg c.q, c.normalizedLoss_le_width]
  have hratio : c.rhoPrev / c.w ≤ 1 := by
    have hδ := c.loss_le_beta.trans (beta_bounds a.time_mem).2
    have hsq := (sq_le_sq₀ c.loss_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2 hδ
    nlinarith [c.rhoPrev_over_w_le]
  have hrew : a.rho - a.v * (c.rhoPrev / c.w) = (a.rho - c.rhoPrev) + c.epsilon * (c.rhoPrev / c.w) := by
    have hw := c.w_pos.ne'
    rw [hε]
    field_simp
    ring
  have hr' : a.rho - a.v * (c.rhoPrev / c.w) ≤ 6 := by
    rw [hrew]
    have hh := mul_le_mul_of_nonneg_left hratio hε₀
    nlinarith [c.epsilon_le_one]
  have hv := a.v_pos
  calc
    _ = (c.epsilon / a.v) * (a.rho - a.v * (c.rhoPrev / c.w)) := by
      have hw := c.w_pos.ne'
      unfold tau
      rw [hk, div_one, hε]
      field_simp
      ring
    _ ≤ (c.epsilon / a.v) * 6 := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ = _ := by ring

theorem remainder_bound : c.remainder ≤ (beta a.t)^2 + 1 / 4 + 6 * c.epsilon / a.v := by
  have hpoly := lowerWall_remainder_polynomial (beta_bounds a.time_mem).1
    c.loss_nonneg c.loss_le_beta c.k_ge_one c.gap_nonneg c.gap_upper c.gap_square
  have hmiddle : (c.q^2 - c.gap) / c.k + c.loss^2 / 4 + 7 / 5 * c.gap / c.k ≤ (beta a.t)^2 := by
    convert hpoly using 1
    unfold q
    ring
  unfold remainder
  by_cases h : c.w ≤ a.v
  · have hε : c.epsilon = 0 := max_eq_right (sub_nonpos.2 h)
    rw [hε, mul_zero, zero_div, add_zero]
    linarith [c.slow_correction_bound h]
  · have hnonneg : 0 ≤ c.loss^2 / 4 + 7 / 5 * c.gap / c.k := by
      have := c.k_pos
      have := c.gap_nonneg
      positivity
    linarith [c.fast_correction_bound (lt_of_not_ge h)]

private theorem position_over_velocity {v t s d α q : ℝ} (hv : v ≠ 0)
    (hv' : v = s + t * α) :
    (s^2 + 2 * t * s + t^2 * (d - q)) / v =
      s + t * (2 - α) + t^2 * ((α - 1)^2 + d - 1 - q) / v := by
  field_simp
  rw [hv']
  ring

private theorem s_difference : c.s = a.s - (c.k + c.gap) := by
  unfold s LowerWallData.s k gap
  ring

theorem contactTerm_expansion :
    contactTerm a.v a.Z c.w c.Y = 2 * (a.s + a.t) * (c.k + c.gap) -
      a.t^2 * (a.normalizedWidth - c.normalizedLoss) - c.k * a.t^2 * c.remainder := by
  have hv := a.v_pos.ne'
  have hw := c.w_pos.ne'
  have hZ : a.Z - c.Y = 2 * (a.s + a.t) * (c.k + c.gap) - (c.k + c.gap)^2 +
      a.t^2 * c.gap - a.t^2 * (a.normalizedWidth - c.normalizedLoss) := by
    unfold LowerWallData.Z Y
    rw [c.s_difference, gap]
    ring
  have hZquot : a.Z / a.v = a.s + a.t * (2 - a.alpha) + a.t^2 * a.rho / a.v := by
    have he : a.s^2 + 2 * a.t * a.s + a.t^2 * (a.d - a.normalizedWidth) = a.Z := by
      unfold LowerWallData.Z
      ring
    rw [← he]
    exact position_over_velocity hv rfl
  have hYquot : c.Y / c.w = c.s + a.t * (2 - (c.previousOffset - c.loss)) +
      a.t^2 * c.rhoPrev / c.w := position_over_velocity hw rfl
  have hdiff : a.Z / a.v - c.Y / c.w = c.k + c.gap + a.t * c.q +
      a.t^2 * (a.rho / a.v - c.rhoPrev / c.w) := by
    rw [hZquot, hYquot, c.s_difference]
    have he : c.previousOffset - c.loss = a.alpha + c.q := by
      unfold LowerWallData.alpha q gap
      ring
    rw [he]
    ring
  have hrem : c.k * c.remainder = c.q^2 - c.gap + (a.v - c.w) * (c.rhoPrev / c.w - a.rho / a.v) := by
    have hk := c.k_pos.ne'
    unfold remainder tau
    field_simp
  rw [contactTerm_eq _ _ _ _ hv hw, hZ, hdiff,
    show c.k * a.t^2 * c.remainder = a.t^2 * (c.k * c.remainder) by ring, hrem, c.v_sub_w]
  ring

/-- The per-cut lower bound used when summing (10.3) in the translation identity. -/
theorem contactTerm_lower : c.k * (a.L - a.eta^2 - 6 * a.t^2 * c.epsilon / a.v) ≤
    contactTerm a.v a.Z c.w c.Y := by
  have hcancel : 2 * (a.s + a.t) * c.gap - a.t^2 * (a.normalizedWidth - c.normalizedLoss) ≥
      2 * a.s * c.k * a.p := c.cancellation
  calc
    _ = c.k * (2 * (a.s + a.t + a.s * a.p) -
        a.t^2 * ((beta a.t)^2 + 1 / 4 + 6 * c.epsilon / a.v)) := by
      unfold LowerWallData.L LowerWallData.eta
      ring
    _ ≤ c.k * (2 * (a.s + a.t + a.s * a.p) - a.t^2 * c.remainder) := by
      apply mul_le_mul_of_nonneg_left _ c.k_pos.le
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left c.remainder_bound (sq_nonneg a.t)) _
    _ ≤ _ := by rw [c.contactTerm_expansion]; nlinarith only [hcancel]

end

end LowerWallCut

section Contact

open LowerWallData

variable {ι : Type*} [Fintype ι]

/-- The lower-wall half of (9.6), including the comparison at time zero. -/
theorem lowerWall_weighted_comparison (a : LowerWallData) (cuts : ι → LowerWallCut a)
    (ω : ι → ℝ) {X : ℝ} (hX : a.Z ≤ X) (hω : ∀ j, 0 ≤ ω j)
    (hcoef : ∀ j, 0 ≤ (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ∧
      (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ≤ (a.n : ℝ) - (cuts j).i)
    (htrans : (∑ j, ω j * translationTerm a.n (cuts j).i a.t a.v (cuts j).w X (cuts j).Y) =
      translationBaseline a.n a.t a.v X) :
    2 * ((a.n : ℝ) - 1 + a.theta) < ∑ j, ω j * contactTerm a.v a.Z (cuts j).w (cuts j).Y := by
  apply a.scalar_comparison.trans_le
  exact a.weighted_lower_bound hX (fun j => (cuts j).w_pos)
    (fun j => by exact_mod_cast (cuts j).index_lt.le) hω hcoef
    (fun j => (cuts j).epsilon_bound) (fun j => (cuts j).contactTerm_lower) htrans

/-- The derivative points inward at a positive-time lower contact, from the
row and weight quantities of Sections 5 and 9. -/
theorem lower_wall_contact (a : LowerWallData) (cuts : ι → LowerWallCut a)
    (ω : ι → ℝ) {X v' : ℝ} (ht : 0 < a.t) (hX : a.Z ≤ X) (hω : ∀ j, 0 ≤ ω j)
    (hcoef : ∀ j, 0 ≤ (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ∧
      (cuts j).i - (a.n : ℝ) * (cuts j).Y / X ≤ (a.n : ℝ) - (cuts j).i)
    (htrans : (∑ j, ω j * translationTerm a.n (cuts j).i a.t a.v (cuts j).w X (cuts j).Y) =
      translationBaseline a.n a.t a.v X)
    (hdil : ∑ j, ω j * (X - (cuts j).Y) = 2 * ((a.n : ℝ) - 1))
    (hode : a.t * v' = a.v - a.v^2 * (a.v + 2 * a.t) / X +
      2 * a.t * a.v^2 / X * velocityForce ω (fun j => (cuts j).w) (fun j => (cuts j).Y) a.v X) :
    a.alpha - a.zeta < v' := by
  have hcompare := lowerWall_weighted_comparison a cuts ω hX hω hcoef htrans
  rw [a.theta_eq_contactTheta ht] at hcompare
  have hw : a.v - a.t * (a.alpha - a.zeta) = a.s + a.t * a.zeta := by unfold v; ring
  have hχ : 0 ≤ a.s + a.t * a.zeta := by
    have := a.s_pos
    have := a.zeta_bounds.1
    positivity
  have h := contact_derivative_sign_of_weighted_comparison ht a.v_pos (a.Z_pos.trans_le hX) hχ
    (fun j => (cuts j).w_pos) hω (fun j => (cuts j).ratio_le_two) hdil hw hode
    (σ := 1) (Z := a.Z) (by simpa only [one_mul] using sub_nonneg.2 hX)
    (by simpa only [one_mul] using sub_pos.2 hcompare)
  rw [one_mul] at h
  exact sub_pos.1 h

theorem lower_wall_initial_slope (a : LowerWallData) (cuts : ι → LowerWallCut a)
    (ω : ι → ℝ) {v' : ℝ} (ht : a.t = 0) (hω : ∀ j, 0 ≤ ω j)
    (hcoef : ∀ j, 0 ≤ (cuts j).i - (a.n : ℝ) * (cuts j).Y / a.Z ∧
      (cuts j).i - (a.n : ℝ) * (cuts j).Y / a.Z ≤ (a.n : ℝ) - (cuts j).i)
    (htrans : (∑ j, ω j * translationTerm a.n (cuts j).i a.t a.v (cuts j).w a.Z (cuts j).Y) =
      translationBaseline a.n a.t a.v a.Z)
    (hdil : ∑ j, ω j * (a.Z - (cuts j).Y) = 2 * ((a.n : ℝ) - 1))
    (hinit : v' = (2 / 3) * velocityForce ω (fun j => (cuts j).w) (fun j => (cuts j).Y) a.v a.Z) :
    a.d - beta 0 < v' := by
  have hcompare := lowerWall_weighted_comparison a cuts ω le_rfl hω hcoef htrans
  rw [a.theta_at_zero ht] at hcompare
  have hsum := contact_sum_identity ω (fun j => (cuts j).w) (fun j => (cuts j).Y) a.n a.v a.Z a.Z
    a.v_pos.ne' (fun j => (cuts j).w_pos.ne') hdil
  simp only [sub_self, zero_mul, add_zero] at hsum
  linarith

end Contact

end SJA
