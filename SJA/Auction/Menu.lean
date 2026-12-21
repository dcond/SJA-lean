module

public import SJA.Auction.Mechanism
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set

namespace SJA.Auction

noncomputable section

/-- Utility from a labelled bundle at an arbitrary posted price. -/
def offerUtility {m : ℕ} (p : Finset (Fin m) → ℝ) (x : Coordinates m)
    (J : Finset (Fin m)) : ℝ := (∑ i ∈ J, x i) - p J

theorem continuous_offerUtility {m : ℕ} (p : Finset (Fin m) → ℝ) (J : Finset (Fin m)) :
    Continuous (fun x => offerUtility p x J) :=
  (continuous_finsetSum J fun i _ => continuous_apply i).sub continuous_const

private abbrev BundleIndex (m : ℕ) := Fin (Fintype.card (Finset (Fin m)))

private def bundleAt (m : ℕ) : BundleIndex m ≃ Finset (Fin m) :=
  (Fintype.equivFin _).symm

private def maximizers {m : ℕ} (p : Finset (Fin m) → ℝ) (x : BuyerType m) : Finset (BundleIndex m) := by
  classical
  exact Finset.univ.filter fun j => ∀ I, offerUtility p x.val I ≤ offerUtility p x.val (bundleAt m j)

private theorem mem_maximizers {m : ℕ} {p : Finset (Fin m) → ℝ} {x : BuyerType m} {j : BundleIndex m} :
    j ∈ maximizers p x ↔ ∀ I, offerUtility p x.val I ≤ offerUtility p x.val (bundleAt m j) := by
  classical
  simp only [maximizers, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem maximizers_nonempty {m : ℕ} (p : Finset (Fin m) → ℝ) (x : BuyerType m) :
    (maximizers p x).Nonempty := by
  obtain ⟨J, _, hJ⟩ := Finset.exists_max_image Finset.univ (offerUtility p x.val)
    (Finset.univ_nonempty (α := Finset (Fin m)))
  refine ⟨(bundleAt m).symm J, ?_⟩
  rw [mem_maximizers, Equiv.apply_symm_apply]
  exact fun I => hJ I (Finset.mem_univ I)

private def bestBundleIndex {m : ℕ} (p : Finset (Fin m) → ℝ) (x : BuyerType m) : BundleIndex m :=
  (maximizers p x).min' (maximizers_nonempty p x)

private theorem measurable_bestBundleIndex {m : ℕ} (p : Finset (Fin m) → ℝ) :
    Measurable (bestBundleIndex (m := m) p) := by
  let A (j : BundleIndex m) : Set (BuyerType m) := {x | j ∈ maximizers p x}
  have hA (j : BundleIndex m) : MeasurableSet (A j) := by
    have h : A j = ⋂ I : Finset (Fin m), {x | offerUtility p x.val I ≤
        offerUtility p x.val (bundleAt m j)} := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, mem_maximizers]
    rw [h]
    exact MeasurableSet.iInter fun I => measurableSet_le
      ((continuous_offerUtility p I).measurable.comp measurable_subtypeVal)
      ((continuous_offerUtility p (bundleAt m j)).measurable.comp measurable_subtypeVal)
  apply measurable_to_countable'
  intro j
  have h : bestBundleIndex p ⁻¹' {j} = A j ∩ ⋂ k : BundleIndex m, ⋂ _ : k < j, (A k)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, A, Set.mem_ofPred_eq, bestBundleIndex, Finset.min'_eq_iff]
    exact and_congr_right (fun _ => ⟨fun h k hk hmem => (not_le_of_gt hk) (h k hmem),
      fun h k hk => le_of_not_gt (fun hlt => h k hlt hk)⟩)
  rw [h]
  exact (hA j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hA k).compl)

/-- A deterministic implementation of an arbitrary labelled bundle menu. -/
@[no_expose] def offerMechanism (m : ℕ) (p : Finset (Fin m) → ℝ) : Mechanism m where
  allocation x i := if i ∈ bundleAt m (bestBundleIndex p x) then 1 else 0
  payment x := p (bundleAt m (bestBundleIndex p x))
  allocation_mem x := by
    constructor <;> intro i <;> simp only [Pi.zero_apply] <;> split <;> simp
  measurable_allocation :=
    (measurable_of_countable (fun (j : BundleIndex m) (i : Fin m) =>
      if i ∈ bundleAt m j then (1 : ℝ) else 0)).comp (measurable_bestBundleIndex p)
  measurable_payment := (measurable_of_countable (p ∘ bundleAt m)).comp (measurable_bestBundleIndex p)

private theorem offerMechanism_reportUtility {m : ℕ} (p : Finset (Fin m) → ℝ) (x y : BuyerType m) :
    (offerMechanism m p).reportUtility x y = offerUtility p x.val (bundleAt m (bestBundleIndex p y)) := by
  unfold Mechanism.reportUtility offerMechanism offerUtility
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp

theorem offerMechanism_utility {m : ℕ} (p : Finset (Fin m) → ℝ) (x : BuyerType m) :
    ∃ J, (offerMechanism m p).utility x = offerUtility p x.val J ∧
      ∀ I, offerUtility p x.val I ≤ offerUtility p x.val J := by
  exact ⟨bundleAt m (bestBundleIndex p x), offerMechanism_reportUtility p x x,
    mem_maximizers.1 (Finset.min'_mem (maximizers p x) (maximizers_nonempty p x))⟩

theorem offerMechanism_truthful (m : ℕ) (p : Finset (Fin m) → ℝ) : (offerMechanism m p).Truthful := by
  intro x y
  rw [Mechanism.utility, offerMechanism_reportUtility, offerMechanism_reportUtility]
  exact mem_maximizers.1 (Finset.min'_mem (maximizers p x) (maximizers_nonempty p x)) _

/-- The maximizing bundle chosen by the measurable menu implementation. -/
@[no_expose] def chosenBundle {m : ℕ} (p : ℕ → ℝ) (x : BuyerType m) : Finset (Fin m) :=
  bundleAt m (bestBundleIndex (fun J => p J.card) x)

theorem measurable_chosenBundle {m : ℕ} (p : ℕ → ℝ) :
    @Measurable _ _ inferInstance ⊤ (chosenBundle (m := m) p) := by
  let : MeasurableSpace (Finset (Fin m)) := ⊤
  exact (measurable_of_countable (bundleAt m)).comp (measurable_bestBundleIndex (fun J => p J.card))

theorem isBestBundle_chosenBundle {m : ℕ} (p : ℕ → ℝ) (x : BuyerType m) :
    IsBestBundle p x.val (chosenBundle p x) :=
  mem_maximizers.1 (Finset.min'_mem (maximizers (fun J => p J.card) x) (maximizers_nonempty _ x))

/-- A measurable deterministic implementation of a cardinality-based bundle menu. -/
@[no_expose] def bundleMechanism (m : ℕ) (p : ℕ → ℝ) : Mechanism m :=
  offerMechanism m (fun J => p J.card)

theorem bundleMechanism_isBundlePricing (m : ℕ) (p : ℕ → ℝ) :
    (bundleMechanism m p).IsBundlePricing p := by
  intro x
  exact ⟨chosenBundle p x, isBestBundle_chosenBundle p x, fun _ => rfl, rfl⟩

theorem bundleMechanism_truthful (m : ℕ) (p : ℕ → ℝ) : (bundleMechanism m p).Truthful :=
  Mechanism.truthful_of_bundlePricing (bundleMechanism_isBundlePricing m p)

theorem bundleMechanism_individuallyRational (m : ℕ) {p : ℕ → ℝ} (hp : p 0 = 0) :
    (bundleMechanism m p).IndividuallyRational :=
  Mechanism.individuallyRational_of_bundlePricing (bundleMechanism_isBundlePricing m p) hp

end

end SJA.Auction
