module

public import SJA.DeformationVariation
public import SJA.VariationCorollaries
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators ContDiff Interval Topology

namespace SJA

noncomputable section

theorem partialSum_add_smul {n : ℕ} (a z : Coordinates n) (t : ℝ) (j : ℕ) :
    partialSum (a + t • z) j = partialSum a j + t * partialSum z j := by
  unfold partialSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < j <;> simp [hi, smul_eq_mul]

theorem deformationLoss_add_smul {n : ℕ} (a z : Coordinates n) (t : ℝ) (j : ℕ) :
    deformationLoss a (a + t • z) j = t * partialSum z j := by
  rw [deformationLoss, partialSum_add_smul, add_sub_cancel_left]

def rescaledIncrementPolynomial {n : ℕ} (a : Coordinates n) (i : Fin n) :
    MvPolynomial (Option (Fin n)) ℝ :=
  C (a i) + X none * X (some i)

def rescaledSumPolynomial {n : ℕ} (j : ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ i : Fin n, if i.val < j then X (some i) else 0

private theorem eval_rescaledSumPolynomial {n : ℕ} (t : ℝ) (z : Coordinates n) (j : ℕ) :
    eval (fun i : Option (Fin n) => i.elim t z) (rescaledSumPolynomial j) = partialSum z j := by
  classical
  simp [rescaledSumPolynomial, partialSum, apply_ite (eval (fun i : Option (Fin n) => i.elim t z))]

def rescaledPiecePolynomial {n : ℕ} (a : Coordinates n) (j : ℕ) (i : Fin n) :
    Polynomial (MvPolynomial (Option (Fin n)) ℝ) :=
  if i.val + 1 < j then Polynomial.C (C (a i))
  else if i.val + 1 = j then
    Polynomial.C (C (a i)) + Polynomial.C (X none) * (Polynomial.C (rescaledSumPolynomial j) - Polynomial.X)
  else Polynomial.C (rescaledIncrementPolynomial a i)

private theorem eval_rescaledPiecePolynomial {n : ℕ} (a z : Coordinates n) (t x : ℝ) (j : ℕ) (i : Fin n) :
    (rescaledPiecePolynomial a j i).eval₂ (eval (fun i : Option (Fin n) => i.elim t z)) x =
      deformationPiece a (a + t • z) j (t * x) i := by
  simp only [rescaledPiecePolynomial, deformationPiece, deformationLoss_add_smul]
  split_ifs <;> simp [rescaledIncrementPolynomial, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, eval_rescaledSumPolynomial, smul_eq_mul]
  ring

def rescaledQPolynomial {n : ℕ} (a : Coordinates n) (j : ℕ) :
    Polynomial (MvPolynomial (Option (Fin n)) ℝ) :=
  eval₂ (Polynomial.C.comp C) (rescaledPiecePolynomial a j) (qPolynomial n)

private theorem eval_rescaledQPolynomial {n : ℕ} (a z : Coordinates n) (t x : ℝ) (j : ℕ) :
    (rescaledQPolynomial a j).eval₂ (eval (fun i : Option (Fin n) => i.elim t z)) x =
      eval (deformationPiece a (a + t • z) j (t * x)) (qPolynomial n) := by
  let e := Polynomial.eval₂RingHom (eval (fun i : Option (Fin n) => i.elim t z)) x
  change e (rescaledQPolynomial a j) = _
  rw [rescaledQPolynomial, eval₂_comp_left]
  have hC : e.comp (Polynomial.C.comp C) = RingHom.id ℝ := by
    ext r
    simp [e]
  have hX : e ∘ rescaledPiecePolynomial a j = deformationPiece a (a + t • z) j (t * x) :=
    funext fun i => eval_rescaledPiecePolynomial a z t x j i
  rw [hC, hX]
  rfl

/-- The polynomial extension of the rescaled path equation, with
`z` giving the increments of the scaled partial-sum displacements. -/
def rescaledPhiPolynomial {n : ℕ} (a : Coordinates n) : MvPolynomial (Option (Fin n)) ℝ :=
  (∑ j : Fin n, integralPolynomial (Polynomial.X * rescaledQPolynomial a (j.val + 1))
    (rescaledSumPolynomial j.val) (rescaledSumPolynomial (j.val + 1))) -
    eval₂ C (rescaledIncrementPolynomial a) (pPolynomial n)

def rescaledPhi {n : ℕ} (a : Coordinates n) (t : ℝ) (z : Coordinates n) : ℝ :=
  eval (fun i : Option (Fin n) => i.elim t z) (rescaledPhiPolynomial a)

theorem contDiff_eval_optionPolynomial {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℝ) :
    ContDiff ℝ ω (fun x : ℝ × Coordinates n => eval (fun i => i.elim x.1 x.2) p) := by
  apply contDiff_omega_iff_analyticOnNhd.2
  intro x _
  rw [← show (fun x : ℝ × Coordinates n => aeval (fun i => i.elim x.1 x.2) p) =
    (fun x => eval (fun i => i.elim x.1 x.2) p) from funext fun _ => congrFun (MvPolynomial.aeval_eq_eval _) p]
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  cases i with
  | none => exact (contDiffAt_fst (n := ω)).analyticAt
  | some i => exact ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt.comp x
      (contDiffAt_snd (n := ω))).analyticAt

theorem contDiff_rescaledPhi {n : ℕ} (a : Coordinates n) :
    ContDiff ℝ ω (fun p : ℝ × Coordinates n => rescaledPhi a p.1 p.2) :=
  contDiff_eval_optionPolynomial (rescaledPhiPolynomial a)

private theorem rescaledPhi_eq_pieces {n : ℕ} (a z : Coordinates n) (t : ℝ) :
    rescaledPhi a t z =
      (∑ j : Fin n, ∫ x in partialSum z j.val..partialSum z (j.val + 1),
        x * eval (deformationPiece a (a + t • z) (j.val + 1) (t * x)) (qPolynomial n)) -
      eval (a + t • z) (pPolynomial n) := by
  unfold rescaledPhi rescaledPhiPolynomial
  simp only [map_sub, map_sum, eval_integralPolynomial, eval_rescaledSumPolynomial, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, eval_rescaledQPolynomial]
  rw [eval₂_comp_left]
  have hC : (eval (fun i : Option (Fin n) => i.elim t z)).comp C = RingHom.id ℝ := by
    ext r
    simp
  have hX : (eval (fun i : Option (Fin n) => i.elim t z)) ∘ rescaledIncrementPolynomial a =
      a + t • z := by
    funext i
    simp [rescaledIncrementPolynomial, smul_eq_mul]
  rw [hC, hX]
  rfl

theorem rescaledPhi_zero {n : ℕ} {a : Coordinates n} (ha : Sorted a) (z : Coordinates n) :
    rescaledPhi a 0 z = (partialSum z n)^2 / 2 * Q a - P a := by
  rw [rescaledPhi_eq_pieces, zero_smul, add_zero, eval_pPolynomial a ha]
  have he (j : ℕ) : deformationPiece a a j 0 = a := by
    funext i
    simp [deformationPiece, deformationLoss]
  simp only [zero_mul, he, eval_qPolynomial a ha, intervalIntegral.integral_mul_const, integral_id]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    ((partialSum z (j + 1))^2 - (partialSum z j)^2) / 2), ← Finset.sum_div,
    Finset.sum_range_sub (fun j => (partialSum z j)^2)]
  norm_num

theorem rescaledPhi_zero_of_calibrated {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    (z : Coordinates (n + 1)) :
    rescaledPhi a 0 z = Q a * ((partialSum z (n + 1))^2 / 2 - partialSum a (n + 1)) := by
  rw [rescaledPhi_zero ha.1, projection_eq_total_mul_Q_of_calibrated ha]
  ring

theorem rescaledPhi_mul_sq {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {t : ℝ} (ht : 0 < t) {z : Coordinates (n + 1)} (hord : OrderedDeformation a (a + t • z)) :
    t ^ 2 * rescaledPhi a t z = Phi a t (a + t • z) := by
  let b := a + t • z
  let L := deformationLoss a b
  let f (y : ℝ) := y * Q (deformedList a b y)
  have hL (j : ℕ) : L j = t * partialSum z j := deformationLoss_add_smul a z t j
  have hf : ContinuousOn f (Ici 0) :=
    continuous_id.continuousOn.mul (continuousOn_deformedList_comp ha' hord (continuousOn_Q_sorted (n + 1)))
  have hint (j : ℕ) (hj : j < n + 1) : IntervalIntegrable f volume (L j) (L (j + 1)) := by
    have hle := (strictMonoOn_deformationLoss hord (mem_Iic.2 hj.le) (mem_Iic.2 hj)
      (Nat.lt_succ_self _)).le
    have hsub : Icc (L j) (L (j + 1)) ⊆ Ici 0 :=
      fun _ hy => (deformationLoss_nonneg hord hj.le).trans hy.1
    exact (hf.mono hsub).intervalIntegrable_of_Icc hle
  have hpiece (j : Fin (n + 1)) :
      t ^ 2 * (∫ x in partialSum z j.val..partialSum z (j.val + 1),
        x * eval (deformationPiece a b (j.val + 1) (t * x)) (qPolynomial (n + 1))) =
      ∫ y in L j.val..L (j.val + 1), f y := by
    have hle : L j.val ≤ L (j.val + 1) := (strictMonoOn_deformationLoss hord (mem_Iic.2 j.isLt.le) (mem_Iic.2 j.isLt)
      (Nat.lt_succ_self _)).le
    have hZ : partialSum z j.val ≤ partialSum z (j.val + 1) := by
      rw [hL, hL] at hle
      exact le_of_mul_le_mul_left hle ht
    have he : (∫ x in partialSum z j.val..partialSum z (j.val + 1),
        x * eval (deformationPiece a b (j.val + 1) (t * x)) (qPolynomial (n + 1))) =
        ∫ x in partialSum z j.val..partialSum z (j.val + 1), t⁻¹ * f (t * x) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hZ]
      intro x hx
      have hmem : t * x ∈ Icc (L j.val) (L (j.val + 1)) := by
        rw [hL, hL]
        exact ⟨mul_le_mul_of_nonneg_left hx.1 ht.le, mul_le_mul_of_nonneg_left hx.2 ht.le⟩
      have heq := deformedList_eq_piece hord (Nat.succ_pos j.val) j.isLt ⟨hmem.1, hmem.2⟩
      have hnonneg := (deformationLoss_nonneg hord j.isLt.le).trans hmem.1
      change x * eval (deformationPiece a b (j.val + 1) (t * x)) (qPolynomial (n + 1)) = t⁻¹ * f (t * x)
      rw [← heq, eval_qPolynomial _ (strictlySorted_deformedList ha' hord hnonneg).sorted]
      unfold f b
      field_simp
    rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (f := f) ht.ne',
      ← hL, ← hL, smul_eq_mul]
    field_simp
  have hsum : (∑ j : Fin (n + 1), ∫ y in L j.val..L (j.val + 1), f y) =
      ∫ y in 0..L (n + 1), f y := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ y in L j..L (j + 1), f y),
      intervalIntegral.sum_integral_adjacent_intervals hint]
    simp only [L, deformationLoss_zero]
  have hMoment : (∑ j : Fin (n + 1), t ^ 2 * (∫ x in partialSum z j.val..partialSum z (j.val + 1),
        x * eval (deformationPiece a b (j.val + 1) (t * x)) (qPolynomial (n + 1)))) =
      ∫ y in 0..L (n + 1), f y :=
    (Finset.sum_congr rfl fun j _ => hpiece j).trans hsum
  change t ^ 2 * rescaledPhi a t z = Phi a t b
  rw [rescaledPhi_eq_pieces, eval_pPolynomial (a + t • z) hord.1.sorted, mul_sub,
    Finset.mul_sum, Phi, deformationIntegral, integral_deformed_D_eq_moment_Q ha ha' hord]
  exact congrArg (fun w => w - t ^ 2 * P b) hMoment

/-- Changing the final scaled displacement while the previous displacements
are fixed gives the scalar equation used at zero. -/
theorem rescaledPhi_last_zero {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    (z : Coordinates n) (ell : ℝ) :
    rescaledPhi a 0 (Fin.snoc z (ell - partialSum z n)) =
      Q a * (ell ^ 2 / 2 - partialSum a (n + 1)) := by
  rw [rescaledPhi_zero_of_calibrated ha, partialSum_snoc_top, add_sub_cancel]

theorem rescaledPhi_last_zero_at_scale {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    (z : Coordinates n) :
    rescaledPhi a 0 (Fin.snoc z (rowScale a (n + 1) - partialSum z n)) = 0 := by
  rw [rescaledPhi_last_zero ha, rowScale_sq ha.1.1]
  ring

theorem hasDerivAt_rescaledPhi_last_zero {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    (z : Coordinates n) :
    HasDerivAt (fun ell => rescaledPhi a 0 (Fin.snoc z (ell - partialSum z n)))
      (rowScale a (n + 1) * Q a) (rowScale a (n + 1)) := by
  simp only [rescaledPhi_last_zero ha]
  have h := ((((hasDerivAt_id (rowScale a (n + 1))).pow 2).div_const 2).sub_const
    (partialSum a (n + 1))).const_mul (Q a)
  convert h using 1
  · funext ell
    simp only [Pi.pow_apply, id_eq]
  · change rowScale a (n + 1) * Q a =
      Q a * (((2 : ℕ) : ℝ) * (rowScale a (n + 1)) ^ (2 - 1) * 1 / 2)
    norm_num
    ring

theorem eventually_orderedDeformation_add_smul {n : ℕ} {a : Coordinates n}
    (ha : StrictlySorted a) {z : ℝ → Coordinates n} (hz : ContinuousAt z 0) (hpos : ∀ i, 0 < z 0 i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), OrderedDeformation a (a + t • z t) := by
  have hc : ContinuousAt (fun t : ℝ => a + t • z t) 0 :=
    continuousAt_const.add (continuousAt_id.smul hz)
  have hinit : a + (0 : ℝ) • z 0 = a := by rw [zero_smul, add_zero]
  have hsort : ∀ᶠ t in 𝓝 (0 : ℝ), StrictlySorted (a + t • z t) :=
    hc.tendsto ((isOpen_strictlySorted n).mem_nhds (hinit.symm ▸ ha))
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < z t i :=
    Filter.eventually_all.2 fun i => ((continuous_apply i).continuousAt.comp hz).tendsto (Ioi_mem_nhds (hpos i))
  have htime : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hsort.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds, htime] with t hs ht ht0
  refine ⟨hs, fun i => ?_⟩
  change a i < a i + t * z t i
  linarith [mul_pos ht0 (ht i)]

end

end SJA
