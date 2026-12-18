module

public import SJA.Statement
public import SJA.VelocityInterval
import Mathlib.Tactic

public section

open Set MeasureTheory

namespace SJA

theorem velocity_sub_gt_incrementBound {t s r d e δ ε : ℝ} (ht : 0 ≤ t)
    (hs : s + 1 < r) (hd : d ≤ e) (hδ : 0 ≤ δ) (hε : ε ≤ beta t) :
    incrementBound t < (r + t * (e - ε)) - (s + t * (d - δ)) := by
  unfold incrementBound
  have h : 0 ≤ (e - d) + δ + (beta t - ε) := by linarith
  nlinarith [mul_nonneg ht h]

private theorem integral_gt_incrementBound {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hlt : ∀ x ∈ Icc a b, incrementBound x < f x) :
    (∫ x in a..b, incrementBound x) < ∫ x in a..b, f x := by
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (incrementBound_continuousOn.mono hsub) hf
    (fun x h => (hlt x (Ioc_subset_Icc_self h)).le) ⟨a, ⟨le_rfl, hab.le⟩, hlt a ⟨le_rfl, hab.le⟩⟩

theorem mean_incrementBound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * gamma ≤ ∫ x in (0 : ℝ)..t, incrementBound x := by
  have hl : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hr : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
  have hcl := (incrementBound_continuousOn.mono hl).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hcr := (incrementBound_continuousOn.mono hr).intervalIntegrable_of_Icc (μ := volume) ht.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hcl hcr
  have hlo := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const hcl
    (fun x hx => incrementBound_antitoneOn (hl hx) ht hx.2)
  have hhi := intervalIntegral.integral_mono_on ht.2 hcr intervalIntegrable_const
    (fun x hx => incrementBound_antitoneOn ht (hr hx) hx.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
  unfold gamma
  have h1 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left hhi ht.1
  rw [← hsplit]
  nlinarith

/-- Positive growth of an increment from the lower bound on its derivative. -/
theorem increment_growth_of_derivative {b db : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hc : ContinuousOn db (Icc 0 t)) (hderiv : ∀ x ∈ Icc 0 t, HasDerivAt b (db x) x)
    (hlt : ∀ x ∈ Icc 0 t, incrementBound x < db x) : t * gamma < b t - b 0 := by
  have hi := integral_gt_incrementBound ht.1 (Icc_subset_Icc_right ht.2) hc hlt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
    (hc.intervalIntegrable_of_Icc ht.1.le)] at hi
  exact (mean_incrementBound ⟨ht.1.le, ht.2⟩).trans_lt hi

/-- The comparison of adjacent increments in (6.5), with the endpoint shift
and the two derivative bounds supplied by the paths. -/
theorem row_separation {earlier later earlier' later' : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hshift : earlier 1 = later 0)
    (he : ContinuousOn earlier' (Icc t 1)) (hl : ContinuousOn later' (Icc 0 t))
    (hde : ∀ x ∈ Icc t 1, HasDerivAt earlier (earlier' x) x)
    (hdl : ∀ x ∈ Icc 0 t, HasDerivAt later (later' x) x)
    (hle : ∀ x ∈ Icc t 1, incrementBound x < earlier' x)
    (hll : ∀ x ∈ Icc 0 t, incrementBound x < later' x) :
    gamma < later t - earlier t := by
  have hsubL : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hsubR : Icc t (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
  have hcl := (incrementBound_continuousOn.mono hsubL).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hcr := (incrementBound_continuousOn.mono hsubR).intervalIntegrable_of_Icc (μ := volume) ht.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hcl hcr
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hdl x (uIcc_of_le ht.1 ▸ hx)) (hl.intervalIntegrable_of_Icc ht.1)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hde x (uIcc_of_le ht.2 ▸ hx)) (he.intervalIntegrable_of_Icc ht.2)
  have hcomp : (∫ x in (0 : ℝ)..t, incrementBound x) + (∫ x in t..1, incrementBound x) <
      (∫ x in (0 : ℝ)..t, later' x) + (∫ x in t..1, earlier' x) := by
    rcases ht.1.eq_or_lt with hzero | hpos
    · subst t
      simp only [intervalIntegral.integral_same, zero_add]
      exact integral_gt_incrementBound (by norm_num) Subset.rfl he hle
    · exact add_lt_add_of_lt_of_le (integral_gt_incrementBound hpos hsubL hl hll)
        (intervalIntegral.integral_mono_on ht.2 hcr (he.intervalIntegrable_of_Icc ht.2)
          fun x hx => (hle x hx).le)
  rw [hsplit, hL, hR, hshift] at hcomp
  unfold gamma
  linarith

/-- The last deduction in Section 6.2 from strict monotonicity and an extension
with the required gap. -/
theorem strictCorners_of_monotone_and_extension
    (hmono : ∀ (n : ℕ) (a : Coordinates (n + 1)),
      a 0 = 1 → StrictMono a → Calibrated a →
        StrictMonoOn (fun c : ℝ => D (Fin.snoc a c)) (Ici (a (Fin.last n))))
    (hext : ∀ (n : ℕ) (a : Coordinates (n + 1)),
      a 0 = 1 → StrictMono a → Calibrated a →
        ∃ c : ℝ, a (Fin.last n) < c ∧ Calibrated (Fin.snoc a c) ∧
          gamma < c - a (Fin.last n)) : StrictCorners := by
  intro n a hone hs hc
  obtain ⟨c, hlt, hcal, hgap⟩ := hext n a hone hs hc
  have hm := hmono n a hone hs hc
  have hD (x : ℝ) (hx : Calibrated (Fin.snoc a x)) : D (Fin.snoc a x) = 0 := by
    have he := hx.2 (n + 1 + 1) (by omega) le_rfl
    exact he
  have huniq (x : ℝ) (hx : a (Fin.last n) < x ∧ Calibrated (Fin.snoc a x)) : x = c :=
    hm.injOn hx.1.le hlt.le ((hD x hx.2).trans (hD c hcal).symm)
  have hneg := hm (show a (Fin.last n) ∈ Ici (a (Fin.last n)) from le_rfl) hlt.le hlt
  change D (Fin.snoc a (a (Fin.last n))) < D (Fin.snoc a c) at hneg
  rw [hD c hcal] at hneg
  refine ⟨hneg, ⟨c, ⟨hlt, hcal⟩, huniq⟩, fun x hx hxc => ?_⟩
  rw [huniq x ⟨hx, hxc⟩]
  exact gamma_gt.trans hgap

end SJA
