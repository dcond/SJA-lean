module

public import SJA.Auction.Statement
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic

@[expose] public section

open Finset Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace SJA.Auction

noncomputable section

theorem isCompact_unitCube (m : ℕ) : IsCompact (unitCube m) := isCompact_Icc

theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) := measurableSet_Icc

theorem volume_unitCube (m : ℕ) : volume (unitCube m) = 1 := by
  change volume (Set.Icc (fun _ : Fin m => (0 : ℝ)) (fun _ => 1)) = 1
  rw [Real.volume_Icc_pi]
  simp

theorem typeMeasure_univ (m : ℕ) : typeMeasure m univ = 1 := by
  rw [typeMeasure, (MeasurableEmbedding.subtypeVal (measurableSet_unitCube m)).comap_apply,
    image_univ, Subtype.range_coe, volume_unitCube]

instance (m : ℕ) : IsProbabilityMeasure (typeMeasure m) := ⟨typeMeasure_univ m⟩

/-- The type that values every good at zero. -/
def zeroType (m : ℕ) : BuyerType m :=
  ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩⟩

theorem Mechanism.measurable_utility {m : ℕ} (M : Mechanism m) : Measurable M.utility := by
  unfold Mechanism.utility Mechanism.reportUtility
  apply Measurable.sub _ M.measurable_payment
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_subtypeVal).mul
      ((measurable_pi_apply i).comp M.measurable_allocation)

/-- Truthfulness bounds each utility difference by the value difference
under the two reported allocations. -/
theorem Mechanism.utility_difference_bounds {m : ℕ} {M : Mechanism m}
    (h : M.Truthful) (x y : BuyerType m) :
    (∑ i, (y.val i - x.val i) * M.allocation x i) ≤ M.utility y - M.utility x ∧
    M.utility y - M.utility x ≤ ∑ i, (y.val i - x.val i) * M.allocation y i := by
  have hl := h y x
  have hu := h x y
  unfold Mechanism.utility Mechanism.reportUtility at hl hu ⊢
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

theorem Mechanism.utility_difference_bounds_of_le {m : ℕ} {M : Mechanism m}
    (h : M.Truthful) {x y : BuyerType m} (hxy : x.val ≤ y.val) :
    0 ≤ M.utility y - M.utility x ∧
      M.utility y - M.utility x ≤ ∑ i, (y.val i - x.val i) := by
  obtain ⟨hl, hu⟩ := M.utility_difference_bounds h x y
  refine ⟨(sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 (hxy i))
    ((M.allocation_mem x).1 i)).trans hl, hu.trans ?_⟩
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (sub_nonneg.2 (hxy i))
    ((M.allocation_mem y).2 i)

theorem Mechanism.utility_sub_le_sum_abs {m : ℕ} {M : Mechanism m}
    (h : M.Truthful) (x y : BuyerType m) :
    M.utility y - M.utility x ≤ ∑ i, |y.val i - x.val i| := by
  refine (M.utility_difference_bounds h x y).2.trans (sum_le_sum fun i _ => ?_)
  rcases le_or_gt 0 (y.val i - x.val i) with hi | hi
  · rw [abs_of_nonneg hi]
    exact mul_le_of_le_one_right hi ((M.allocation_mem y).2 i)
  · exact (mul_nonpos_of_nonpos_of_nonneg hi.le ((M.allocation_mem y).1 i)).trans (abs_nonneg _)

theorem Mechanism.lipschitz_utility {m : ℕ} {M : Mechanism m}
    (h : M.Truthful) : LipschitzWith (m : ℝ≥0) M.utility := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb : (∑ i, |x.val i - y.val i|) ≤ (m : ℝ) * dist x y := by
    calc
      (∑ i, |x.val i - y.val i|) ≤ ∑ _ : Fin m, dist x y := by
        apply sum_le_sum
        intro i _
        rw [← Real.dist_eq, Subtype.dist_eq]
        exact dist_le_pi_dist x.val y.val i
      _ = _ := by simp [nsmul_eq_mul]
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_natCast]
  refine ⟨(M.utility_sub_le_sum_abs h y x).trans hb, ?_⟩
  have hu := M.utility_sub_le_sum_abs h x y
  simp_rw [abs_sub_comm (y.val _) (x.val _)] at hu
  exact hu.trans hb

theorem Mechanism.payment_bounds {m : ℕ} {M : Mechanism m} (ht : M.Truthful)
    (hi : M.IndividuallyRational) (x : BuyerType m) :
    -M.utility (zeroType m) ≤ M.payment x ∧ M.payment x ≤ (m : ℝ) := by
  have hl := ht (zeroType m) x
  have hzero : M.reportUtility (zeroType m) x = -M.payment x := by
    simp [Mechanism.reportUtility, zeroType]
  rw [hzero] at hl
  refine ⟨by linarith only [hl], ?_⟩
  have hupper : (∑ i, x.val i * M.allocation x i) ≤ (m : ℝ) := by
    calc
      (∑ i, x.val i * M.allocation x i) ≤ ∑ i, x.val i :=
        sum_le_sum fun i _ => mul_le_of_le_one_right (x.property.1 i)
          ((M.allocation_mem x).2 i)
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := sum_le_sum fun i _ => x.property.2 i
      _ = _ := by simp
  have hx := hi x
  unfold Mechanism.utility Mechanism.reportUtility at hx
  linarith only [hx, hupper]

theorem Mechanism.integrable_payment {m : ℕ} {M : Mechanism m} (ht : M.Truthful)
    (hi : M.IndividuallyRational) : Integrable M.payment (typeMeasure m) := by
  refine Integrable.of_bound M.measurable_payment.aestronglyMeasurable
    (max (m : ℝ) (M.utility (zeroType m))) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_right _ _)).trans (M.payment_bounds ht hi x).1,
    (M.payment_bounds ht hi x).2.trans (le_max_left _ _)⟩

theorem isClosed_priceRegion (r : ℕ) (p : ℕ → ℝ) : IsClosed (priceRegion r p) := by
  have h : priceRegion r p =
      unitCube r ∩ ⋂ J : Finset (Fin r), ⋂ _ : J.Nonempty,
        {x : Coordinates r | (∑ i ∈ J, x i) ≤ p J.card} := by
    ext x
    simp [priceRegion]
  rw [h]
  refine isClosed_Icc.inter (isClosed_iInter fun J => isClosed_iInter fun _ => ?_)
  exact isClosed_le (continuous_finsetSum J fun i _ => continuous_apply i) continuous_const

theorem isCompact_priceRegion (r : ℕ) (p : ℕ → ℝ) : IsCompact (priceRegion r p) :=
  (isCompact_unitCube r).of_isClosed_subset (isClosed_priceRegion r p) fun _ hx => hx.1

theorem continuous_bundleUtility {m : ℕ} (p : ℕ → ℝ) (J : Finset (Fin m)) :
    Continuous (fun x : Coordinates m => bundleUtility p x J) :=
  (continuous_finsetSum J fun i _ => continuous_apply i).sub continuous_const

private theorem reportUtility_of_bundle {m : ℕ} {M : Mechanism m} {p : ℕ → ℝ}
    (x y : BuyerType m) (J : Finset (Fin m))
    (ha : ∀ i, M.allocation y i = if i ∈ J then 1 else 0)
    (hp : M.payment y = p J.card) :
    M.reportUtility x y = bundleUtility p x.val J := by
  unfold Mechanism.reportUtility bundleUtility
  rw [hp]
  congr 1
  simp only [ha, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem Mechanism.utility_eq_of_bestBundle {m : ℕ} {M : Mechanism m} {p : ℕ → ℝ}
    (hM : M.IsBundlePricing p) (x : BuyerType m) {J : Finset (Fin m)} (hJ : IsBestBundle p x.val J) :
    M.utility x = bundleUtility p x.val J := by
  obtain ⟨I, hI, ha, hp⟩ := hM x
  rw [Mechanism.utility, reportUtility_of_bundle x x I ha hp]
  exact le_antisymm (hJ I) (hI J)

theorem Mechanism.bundleUtility_le_utility {m : ℕ} {M : Mechanism m} {p : ℕ → ℝ}
    (hM : M.IsBundlePricing p) (x : BuyerType m) (J : Finset (Fin m)) :
    bundleUtility p x.val J ≤ M.utility x := by
  obtain ⟨I, hI, ha, hp⟩ := hM x
  rw [Mechanism.utility, reportUtility_of_bundle x x I ha hp]
  exact hI J

theorem Mechanism.truthful_of_bundlePricing {m : ℕ} {p : ℕ → ℝ}
    {M : Mechanism m} (hM : M.IsBundlePricing p) : M.Truthful := by
  intro x y
  obtain ⟨I, hI, haI, hpI⟩ := hM x
  obtain ⟨J, _, haJ, hpJ⟩ := hM y
  rw [Mechanism.utility, reportUtility_of_bundle x x I haI hpI,
    reportUtility_of_bundle x y J haJ hpJ]
  exact hI J

theorem Mechanism.individuallyRational_of_bundlePricing {m : ℕ} {p : ℕ → ℝ}
    {M : Mechanism m} (hM : M.IsBundlePricing p) (hp : p 0 = 0) :
    M.IndividuallyRational := by
  intro x
  obtain ⟨J, hJ, haJ, hpJ⟩ := hM x
  rw [Mechanism.utility, reportUtility_of_bundle x x J haJ hpJ]
  simpa only [bundleUtility, sum_empty, Finset.card_empty, hp, sub_zero] using hJ ∅

end

end SJA.Auction
