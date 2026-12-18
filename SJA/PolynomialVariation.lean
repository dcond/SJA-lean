module

public import SJA.FirstVariation
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators Interval

namespace SJA

noncomputable section

private theorem integral_finsetSum_mul_pow (s : Finset ℕ) (c : ℕ → ℝ) (l u : ℝ) :
    (∫ y in l..u, ∑ k ∈ s, c k * y ^ k) =
      ∑ k ∈ s, c k * ((u ^ (k + 1) - l ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow]
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

/-- Leibniz's rule for a polynomial in the integration variable with
polynomial coefficients depending on a differentiable tuple. -/
theorem hasDerivAt_integral_polynomial {σ : Type*} [Fintype σ]
    (p : Polynomial (MvPolynomial σ ℝ)) {z : ℝ → σ → ℝ} {z' : σ → ℝ}
    {l u g : ℝ → ℝ} {l' u' t : ℝ} (hz : HasDerivAt z z' t)
    (hl : HasDerivAt l l' t) (hu : HasDerivAt u u' t)
    (hg : ∀ y ∈ uIcc (l t) (u t), HasDerivAt (fun s => p.eval₂ (eval (z s)) y) (g y) t) :
    HasDerivAt (fun s => ∫ y in l s..u s, p.eval₂ (eval (z s)) y)
      ((∫ y in l t..u t, g y) +
        (p.eval₂ (eval (z t)) (u t) * u' - p.eval₂ (eval (z t)) (l t) * l')) t := by
  let c (k : ℕ) (s : ℝ) := eval (z s) (p.coeff k)
  let dc (k : ℕ) := deriv (c k) t
  let F (k : ℕ) (s : ℝ) := ((u s) ^ (k + 1) - (l s) ^ (k + 1)) / ((k : ℝ) + 1)
  have hc (k : ℕ) : HasDerivAt (c k) (dc k) t := by
    have hd := (((contDiff_eval_mvPolynomial (p.coeff k)).differentiable (by simp)) (z t)).hasFDerivAt
    exact (hd.comp_hasDerivAt t hz).differentiableAt.hasDerivAt
  have hF (k : ℕ) : HasDerivAt (F k) ((u t) ^ k * u' - (l t) ^ k * l') t := by
    have h := ((hu.pow (k + 1)).sub (hl.pow (k + 1))).div_const ((k : ℝ) + 1)
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel] at h
    have he : (((k : ℝ) + 1) * (u t) ^ k * u' - ((k : ℝ) + 1) * (l t) ^ k * l') / ((k : ℝ) + 1) =
        (u t) ^ k * u' - (l t) ^ k * l' := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rwa [he] at h
  have hsum (s y : ℝ) : p.eval₂ (eval (z s)) y = ∑ k ∈ p.support, c k s * y ^ k := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  have hIntegrate : (fun s => ∫ y in l s..u s, p.eval₂ (eval (z s)) y) =
      fun s => ∑ k ∈ p.support, c k s * F k s := by
    funext s
    simp only [hsum, integral_finsetSum_mul_pow, F]
  have hDiff (y : ℝ) (hy : y ∈ uIcc (l t) (u t)) :
      g y = ∑ k ∈ p.support, dc k * y ^ k := by
    have h := HasDerivAt.fun_sum (u := p.support) (fun k _ => (hc k).mul_const (y ^ k))
    have he : (fun s => p.eval₂ (eval (z s)) y) = fun s => ∑ k ∈ p.support, c k s * y ^ k :=
      funext fun s => hsum s y
    have hgy := hg y hy
    rw [he] at hgy
    exact hgy.unique h
  have hInt : (∫ y in l t..u t, g y) = ∑ k ∈ p.support, dc k * F k t := by
    rw [intervalIntegral.integral_congr hDiff, integral_finsetSum_mul_pow]
  have h := HasDerivAt.fun_sum (u := p.support) (fun k _ => (hc k).mul (hF k))
  rw [hIntegrate, hInt, hsum, hsum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  ring

end

end SJA
