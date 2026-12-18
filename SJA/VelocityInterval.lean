module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set

namespace SJA

noncomputable section

def beta (t : ℝ) : ℝ := (9 - t) / (10 - 6 * t)

def integratedWidth (t : ℝ) : ℝ := 2 * ∫ x in (0 : ℝ)..t, x * beta x

def incrementBound (t : ℝ) : ℝ := 1 - t * beta t

def gamma : ℝ := ∫ t in (0 : ℝ)..1, incrementBound t

private theorem beta_den_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 10 - 6 * t := by
  linarith [ht.2]

theorem beta_hasDerivAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt beta (11 / (5 - 3 * t)^2) t := by
  have hb := beta_den_pos ht
  have hu : HasDerivAt (fun x : ℝ => 9 - x) (-1) t := by
    simpa only [id_eq, zero_sub] using
      (hasDerivAt_const t (9 : ℝ)).fun_sub (hasDerivAt_id t)
  have hv : HasDerivAt (fun x : ℝ => 10 - 6 * x) (-6) t := by
    simpa only [id_eq, mul_one, zero_sub] using
      (hasDerivAt_const t (10 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 6)
  have hp : 0 < 5 - 3 * t := by linarith
  convert hu.div hv hb.ne' using 1
  · rfl
  · apply (div_eq_div_iff (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hb.ne')).2
    ring

theorem beta_strictMonoOn : StrictMonoOn beta (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold beta
  apply (div_lt_div_iff₀ (beta_den_pos hx) (beta_den_pos hy)).2
  nlinarith

theorem beta_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (9 : ℝ) / 10 ≤ beta t ∧ beta t ≤ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hlo := beta_strictMonoOn.monotoneOn h0 ht ht.1
  have hhi := beta_strictMonoOn.monotoneOn ht h1 ht.2
  have e0 : beta 0 = 9 / 10 := by norm_num [beta]
  have e1 : beta 1 = 2 := by norm_num [beta]
  exact ⟨e0 ▸ hlo, e1 ▸ hhi⟩

theorem beta_continuousOn : ContinuousOn beta (Icc (0 : ℝ) 1) := by
  intro t ht
  exact (beta_hasDerivAt ht).continuousAt.continuousWithinAt

theorem incrementBound_continuousOn : ContinuousOn incrementBound (Icc (0 : ℝ) 1) := by
  exact continuousOn_const.sub (continuousOn_id.mul beta_continuousOn)

theorem incrementBound_antitoneOn : AntitoneOn incrementBound (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hbeta := beta_strictMonoOn.monotoneOn hx hy hxy
  have hm := mul_le_mul hxy hbeta (by linarith [(beta_bounds hx).1]) hy.1
  exact sub_le_sub_left hm 1

theorem gamma_eq_one_sub_integratedWidth : gamma = 1 - integratedWidth 1 / 2 := by
  have hi : IntervalIntegrable (fun t : ℝ => t * beta t) volume 0 1 :=
    (continuousOn_id.mul beta_continuousOn).intervalIntegrable_of_Icc (by norm_num)
  unfold gamma integratedWidth incrementBound
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const]
  simp

private def gammaComparison (t : ℝ) : ℝ :=
  1 - t * (1 + t^2) + (6 / 25) * t^2 * (1 - t) * (1 - 4 * t + 6 * t^2)

private theorem gammaComparison_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gammaComparison t ≤ incrementBound t := by
  have hb := beta_den_pos ht
  have hd : incrementBound t - gammaComparison t =
      t * (1 - t) * ((2 * t - 1)^2 + 2 * t^2) * (6 * t - 5)^2 / (25 * (10 - 6 * t)) := by
    unfold incrementBound beta gammaComparison
    generalize hden : 10 - 6 * t = q
    have hq : q ≠ 0 := hden ▸ hb.ne'
    field_simp [hq]
    rw [← hden]
    ring
  have hn : 0 ≤ t * (1 - t) * ((2 * t - 1)^2 + 2 * t^2) * (6 * t - 5)^2 := by
    have h0 := ht.1
    have h1 := sub_nonneg.mpr ht.2
    positivity
  rw [← sub_nonneg, hd]
  exact div_nonneg hn (by positivity)

private theorem integral_gammaComparison : (∫ t in (0 : ℝ)..1, gammaComparison t) = 27 / 100 := by
  let F (t : ℝ) := t - t^2 / 2 - t^4 / 4 +
    (6 / 25) * (t^3 / 3 - 5 * t^4 / 4 + 2 * t^5 - t^6)
  have hF (t : ℝ) : HasDerivAt F (gammaComparison t) t := by
    have ht := hasDerivAt_id t
    have h := ((ht.fun_sub ((ht.fun_pow 2).div_const 2)).fun_sub ((ht.fun_pow 4).div_const 4)).fun_add
      ((((ht.fun_pow 3).div_const 3).fun_sub (((ht.fun_pow 4).const_mul 5).div_const 4)).fun_add
        ((ht.fun_pow 5).const_mul 2) |>.fun_sub (ht.fun_pow 6) |>.const_mul (6 / 25))
    convert h using 1
    · rfl
    · norm_num [gammaComparison]
      ring
  have hcont : Continuous gammaComparison := by unfold gammaComparison; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hcont.intervalIntegrable 0 1)]
  norm_num [F]

/-- The strict rational estimate in equation (6.2). -/
theorem gamma_gt : (27 : ℝ) / 100 < gamma := by
  have hcont : Continuous gammaComparison := by unfold gammaComparison; fun_prop
  rw [← integral_gammaComparison, gamma]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) hcont.continuousOn incrementBound_continuousOn
  · intro t ht
    exact gammaComparison_le (Ioc_subset_Icc_self ht)
  · refine ⟨1 / 2, ?_, ?_⟩ <;> norm_num [gammaComparison, incrementBound, beta]

end

end SJA
