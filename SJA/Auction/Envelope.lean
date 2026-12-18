module

public import SJA.Auction.Mechanism
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval

namespace SJA.Auction

noncomputable section

/-- The envelope identity along one coordinate, with supporting slopes in `[0, 1]`. -/
theorem integral_mul_supportingSlope {f a : ℝ → ℝ}
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x + (y - x) * a x ≤ f y)
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, a x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, t * a t) = f 1 - ∫ t in (0 : ℝ)..1, f t := by
  have hbound {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hxy : x ≤ y) : |f y - f x| ≤ y - x := by
    have hl := mul_nonneg (sub_nonneg.2 hxy) (ha x hx).1
    have hu := mul_le_of_le_one_right (sub_nonneg.2 hxy) (ha y hy).2
    rw [abs_of_nonneg (sub_nonneg.2 (by linarith only [hl, hs x hx y hy]))]
    linarith only [hs y hy x hx, hu]
  have hlip : LipschitzOnWith 1 f (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
      exact hbound hx hy h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact hbound hy hx h
  have hf : AbsolutelyContinuousOnInterval f 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rwa [uIcc_of_le zero_le_one]
  have hid : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hderiv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ f t) :
      deriv f t = a t := by
    have hmin : IsLocalMin (fun s => f s - s * a t) t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hst
      change f t - t * a t ≤ f s - s * a t
      linarith only [hs t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hst)]
    have hzero := hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub ((hasDerivAt_id t).mul_const (a t)))
    exact sub_eq_zero.1 (by simpa using hzero)
  calc
    (∫ t in (0 : ℝ)..1, t * a t) = ∫ t in (0 : ℝ)..1, id t * deriv f t := by
      apply intervalIntegral.integral_congr_ae
      have ht₁ : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [hf.ae_differentiableAt, ht₁] with t hd ht₁ ht
      rw [uIoc_of_le zero_le_one] at ht
      have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht₁⟩
      rw [hderiv hti (hd (by simpa [uIcc_of_le zero_le_one] using Ioo_subset_Icc_self hti))]
      rfl
    _ = _ := by
      simpa using hid.integral_mul_deriv_eq_deriv_mul hf

end

end SJA.Auction
