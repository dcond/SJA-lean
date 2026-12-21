module

public import SJA.Auction.LocalRobustness
public import SJA.Auction.TopFaces
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SJA.Auction

noncomputable section

/-- Capping at the grand-bundle price preserves the rent at every report
and the entire outcome almost everywhere, for any quantity menu. -/
theorem capped_outcome_eq {m : ℕ} {p q : ℕ → ℝ} {M N : Mechanism m}
    (hM : M.IsBundlePricing p) (hN : N.IsBundlePricing q)
    (hq : ∀ j ≤ m, q j = min (p j) (p m)) :
    N.utility = M.utility ∧
    ∀ᵐ x ∂typeMeasure m, N.allocation x = M.allocation x ∧ N.payment x = M.payment x := by
  have he : N.utility = M.utility := by
    funext x
    obtain ⟨J, hJ, _, _⟩ := hN x
    exact (N.utility_eq_of_bestBundle hN x hJ).trans
      (M.utility_eq_of_bestBundle_capped hM hq x hJ).symm
  exact ⟨he, Mechanism.ae_outcome_eq_of_utility_eq
    (M.truthful_of_bundlePricing hM) (N.truthful_of_bundlePricing hN) he⟩

/-- For a deterministic menu the sum of inclusion probabilities is the quantity sold. -/
def saleAt {m : ℕ} (M : Mechanism m) (r : ℕ) : Set (BuyerType m) :=
  {x | ∑ i, M.allocation x i = (r : ℝ)}

def saleProbability {m : ℕ} (M : Mechanism m) (f : BuyerType m → ℝ) (r : ℕ) : ℝ :=
  ∫ x in saleAt M r, f x ∂typeMeasure m

theorem weightedRevenue_by_quantity {m : ℕ} {q : ℕ → ℝ} {M : Mechanism m}
    (hM : M.IsBundlePricing q) {f : BuyerType m → ℝ} (hf : JointDensity f) :
    M.weightedRevenue f =
      ∑ r ∈ Finset.range (m + 1), q r * saleProbability M f r := by
  have hmeas (r : ℕ) : MeasurableSet (saleAt M r) := by
    have hc : Continuous (fun z : Coordinates m => ∑ i, z i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    exact measurableSet_eq_fun (hc.measurable.comp M.measurable_allocation) measurable_const
  have he (x : BuyerType m) : M.payment x * f x =
      ∑ r ∈ Finset.range (m + 1), q r * (saleAt M r).indicator f x := by
    obtain ⟨J, _, ha, hp⟩ := hM x
    have heq : ∑ i, M.allocation x i = (J.card : ℝ) := by
      simp only [ha]
      rw [← Finset.sum_filter]
      simp
    have hmem (r : ℕ) : x ∈ saleAt M r ↔ J.card = r := by
      change (∑ i, M.allocation x i) = (r : ℝ) ↔ _
      rw [heq, Nat.cast_inj]
    rw [Finset.sum_eq_single_of_mem J.card (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (card_finset_fin_le J)))]
    · rw [hp, Set.indicator_of_mem ((hmem _).mpr rfl)]
    · intro r _ hne
      rw [Set.indicator_of_notMem (mt (hmem _).mp (Ne.symm hne)), mul_zero]
  unfold Mechanism.weightedRevenue
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ => (hf.integrable.indicator (hmeas r)).const_mul (q r))]
  exact Finset.sum_congr rfl fun r _ => by
    rw [integral_const_mul, integral_indicator (hmeas r)]
    rfl

/-- To first order, the change in optimal revenue is the sum of the changes
in quantity probabilities weighted by the original posted prices. -/
theorem optimal_revenue_by_quantity {m : ℕ} {M : Mechanism m} {q : ℕ → ℝ}
    (hmenu : M.IsBundlePricing q) (hM : M.UniqueUniformOptimum) :
    ∀ η > 0, ∃ δ > 0, ∀ f : BuyerType m → ℝ, JointDensity f →
      densityUniformDistance f ≠ ∞ → (densityUniformDistance f).toReal < δ →
      let remainder := weightedOptimum f - weightedOptimum (fun _ : BuyerType m => 1) -
        ∑ r ∈ Finset.range (m + 1), q r *
          (saleProbability M f r - saleProbability M (fun _ => 1) r)
      0 ≤ remainder ∧ remainder ≤ η * (densityUniformDistance f).toReal := by
  have hopt : M.OptimalFor (fun _ => 1) := by
    refine ⟨hM.truthful, hM.individuallyRational, fun N hN hIR => ?_⟩
    rw [Mechanism.weightedRevenue_one, Mechanism.weightedRevenue_one]
    exact hM.revenue_le N hN hIR
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hM.localRobustness.revenue_loss η hη
  refine ⟨δ, hδ, fun f hf hb hlt => ?_⟩
  have he : (∑ r ∈ Finset.range (m + 1), q r *
      (saleProbability M f r - saleProbability M (fun _ => 1) r)) =
      M.weightedRevenue f - weightedOptimum (fun _ : BuyerType m => 1) := by
    rw [← hopt.weightedRevenue_eq_optimum, weightedRevenue_by_quantity hmenu hf,
      weightedRevenue_by_quantity hmenu (jointDensity_one m), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => mul_sub _ _ _
  dsimp only
  rw [he, sub_sub_sub_cancel_right]
  exact h f hf hb hlt

end

end SJA.Auction
