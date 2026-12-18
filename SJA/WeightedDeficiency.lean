module

public import SJA.OrderedDeformation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators Interval

namespace SJA

noncomputable section

def deformationIntegral {n : ℕ} (a b : Coordinates n) : ℝ :=
  ∫ y in 0..deformationLoss a b n, D (deformedList a b y)

/-- The coefficient of the vertical projection is `t^2` in (4.3). -/
def Phi {n : ℕ} (a : Coordinates n) (t : ℝ) (b : Coordinates n) : ℝ :=
  deformationIntegral a b - t ^ 2 * P b

theorem continuousOn_D_sorted (n : ℕ) : ContinuousOn (@D n) {a | Sorted a} :=
  (continuous_eval (dPolynomial n)).continuousOn.congr (fun a ha => (eval_dPolynomial a ha).symm)

theorem continuousOn_deformedList_comp {n : ℕ} {a b : Coordinates n} (ha : StrictlySorted a)
    (hb : OrderedDeformation a b) {f : Coordinates n → ℝ} (hf : ContinuousOn f {a | Sorted a}) :
    ContinuousOn (fun y => f (deformedList a b y)) (Ici 0) :=
  hf.comp (continuous_deformedList a b).continuousOn
    (fun _ hy => (strictlySorted_deformedList ha hb hy).sorted)

/-- Integrate in the univariate indeterminate, keeping all coefficient
variables and substituting polynomial endpoints. -/
def integralPolynomial {σ : Type*} (p : Polynomial (MvPolynomial σ ℝ)) (l u : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  p.sum fun k c => c * ((u ^ (k + 1) - l ^ (k + 1)) * C (((k + 1 : ℕ) : ℝ)⁻¹))

theorem eval_integralPolynomial {σ : Type*} (p : Polynomial (MvPolynomial σ ℝ)) (l u : MvPolynomial σ ℝ)
    (x : σ → ℝ) :
    eval x (integralPolynomial p l u) =
      ∫ y in eval x l..eval x u, p.eval₂ (eval x) y := by
  classical
  simp only [integralPolynomial, Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_mul, map_sub, map_pow, eval_C]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv, Nat.cast_succ]
  · intro k _
    exact (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

def deformationLossPolynomial {n : ℕ} (a : Coordinates n) (j : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∑ i : Fin n, if i.val < j then X i else 0) - C (partialSum a j)

theorem eval_deformationLossPolynomial {n : ℕ} (a b : Coordinates n) (j : ℕ) :
    eval b (deformationLossPolynomial a j) = deformationLoss a b j := by
  classical
  simp [deformationLossPolynomial, deformationLoss, partialSum, apply_ite (eval b)]

def deformationPiecePolynomial {n : ℕ} (a : Coordinates n) (j : ℕ) (i : Fin n) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  if i.val + 1 < j then Polynomial.C (C (a i))
  else if i.val + 1 = j then Polynomial.C (C (a i) + deformationLossPolynomial a j) - Polynomial.X
  else Polynomial.C (X i)

theorem eval_deformationPiecePolynomial {n : ℕ} (a b : Coordinates n) (j : ℕ) (y : ℝ) (i : Fin n) :
    (deformationPiecePolynomial a j i).eval₂ (eval b) y = deformationPiece a b j y i := by
  unfold deformationPiecePolynomial deformationPiece
  split_ifs <;>
    simp [Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_sub, eval_deformationLossPolynomial]

def deformationDeficiencyPolynomial {n : ℕ} (a : Coordinates n) (j : ℕ) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  eval₂ (Polynomial.C.comp C) (deformationPiecePolynomial a j) (dPolynomial n)

theorem eval_deformationDeficiencyPolynomial {n : ℕ} (a b : Coordinates n) (j : ℕ) (y : ℝ) :
    (deformationDeficiencyPolynomial a j).eval₂ (eval b) y =
      eval (deformationPiece a b j y) (dPolynomial n) := by
  let e := Polynomial.eval₂RingHom (eval b) y
  change e (deformationDeficiencyPolynomial a j) = _
  rw [deformationDeficiencyPolynomial, eval₂_comp_left]
  have hC : e.comp (Polynomial.C.comp C) = RingHom.id ℝ := by
    ext r
    simp [e]
  have hX : e ∘ deformationPiecePolynomial a j = deformationPiece a b j y := by
    funext i
    exact eval_deformationPiecePolynomial a b j y i
  rw [hC, hX]
  rfl

def deformationIntegralPolynomial {n : ℕ} (a : Coordinates n) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, integralPolynomial (deformationDeficiencyPolynomial a (j.val + 1))
    (deformationLossPolynomial a j.val) (deformationLossPolynomial a (j.val + 1))

theorem eval_deformationIntegralPolynomial {n : ℕ} {a b : Coordinates n} (ha : StrictlySorted a)
    (hb : OrderedDeformation a b) :
    eval b (deformationIntegralPolynomial a) = deformationIntegral a b := by
  unfold deformationIntegralPolynomial deformationIntegral
  simp only [map_sum, eval_integralPolynomial, eval_deformationLossPolynomial, eval_deformationDeficiencyPolynomial]
  have he (j : Fin n) :
      (∫ y in deformationLoss a b j.val..deformationLoss a b (j.val + 1),
        eval (deformationPiece a b (j.val + 1) y) (dPolynomial n)) =
      ∫ y in deformationLoss a b j.val..deformationLoss a b (j.val + 1), D (deformedList a b y) := by
    have hle := (strictMonoOn_deformationLoss hb) (show j.val ∈ Iic n from j.isLt.le)
      (show j.val + 1 ∈ Iic n from j.isLt) (Nat.lt_succ_self _)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle.le]
    intro y hy
    change eval (deformationPiece a b (j.val + 1) y) (dPolynomial n) = D (deformedList a b y)
    have hy0 := (deformationLoss_nonneg hb j.isLt.le).trans hy.1
    rw [← deformedList_eq_piece hb (Nat.succ_pos _) j.isLt ⟨hy.1, hy.2⟩,
      eval_dPolynomial _ (strictlySorted_deformedList ha hb hy0).sorted]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    ∫ y in deformationLoss a b j..deformationLoss a b (j + 1), D (deformedList a b y)),
    intervalIntegral.sum_integral_adjacent_intervals, deformationLoss_zero]
  intro j hj
  have hle := (strictMonoOn_deformationLoss hb) (show j ∈ Iic n from hj.le)
    (show j + 1 ∈ Iic n from hj) (Nat.lt_succ_self _)
  apply ContinuousOn.intervalIntegrable_of_Icc hle.le
  exact (continuousOn_deformedList_comp ha hb (continuousOn_D_sorted n)).mono fun _ hy =>
    (deformationLoss_nonneg hb hj.le).trans hy.1

/-- A polynomial in the time variable and the entries of the variable list. -/
def phiPolynomial {n : ℕ} (a : Coordinates n) : MvPolynomial (Option (Fin n)) ℝ :=
  rename some (deformationIntegralPolynomial a) - X none ^ 2 * rename some (pPolynomial n)

theorem eval_phiPolynomial {n : ℕ} {a b : Coordinates n} (ha : StrictlySorted a) (hb : OrderedDeformation a b)
    (t : ℝ) : eval (fun i : Option (Fin n) => i.elim t b) (phiPolynomial a) = Phi a t b := by
  simp only [phiPolynomial, map_sub, map_mul, map_pow, eval_rename, eval_X, Option.elim_none]
  change eval b (deformationIntegralPolynomial a) - t ^ 2 * eval b (pPolynomial n) = Phi a t b
  rw [eval_deformationIntegralPolynomial ha hb, eval_pPolynomial b hb.1.sorted, Phi]

end

end SJA
