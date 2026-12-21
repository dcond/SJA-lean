module

public import SJA.Auction.BundleCells
public import SJA.Auction.Revenue
import SJA.BlockSections
import SJA.OrderedDeformation
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- Capping all bundle prices by the grand bundle price preserves rent. -/
theorem Mechanism.utility_eq_of_bestBundle_capped {m : ℕ} {p q : ℕ → ℝ} {M : Mechanism m}
    (hM : M.IsBundlePricing p) (hq : ∀ j ≤ m, q j = min (p j) (p m))
    (x : BuyerType m) {J : Finset (Fin m)} (hJ : IsBestBundle q x.val J) :
    M.utility x = bundleUtility q x.val J := by
  obtain ⟨I, hI, _, _⟩ := hM x
  have heq := M.utility_eq_of_bestBundle hM x hI
  have hle : M.utility x ≤ bundleUtility q x.val J := by
    rw [heq]
    refine le_trans ?_ (hJ I)
    unfold bundleUtility
    rw [hq I.card (card_finset_fin_le I)]
    exact sub_le_sub_left (min_le_left _ _) _
  refine le_antisymm hle ?_
  rcases le_total (p J.card) (p m) with h | h
  · have he : bundleUtility q x.val J = bundleUtility p x.val J := by
      unfold bundleUtility
      rw [hq J.card (card_finset_fin_le J), min_eq_left h]
    rw [he]
    exact M.bundleUtility_le_utility hM x J
  · calc
      bundleUtility q x.val J ≤ bundleUtility p x.val Finset.univ := by
        unfold bundleUtility
        rw [hq J.card (card_finset_fin_le J), min_eq_right h, Finset.card_univ, Fintype.card_fin]
        exact sub_le_sub_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          fun i _ _ => x.property.1 i) _
      _ ≤ M.utility x := M.bundleUtility_le_utility hM x Finset.univ

theorem PricePathSolution.utility_eq_of_mem_bundleCell {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (x : BuyerType m) {J : Finset (Fin m)} (hJ : x.val ∈ bundleCell (partialSum s.increments) J) :
    (bundleMechanism m s.price).utility x = bundleUtility (partialSum s.increments) x.val J :=
  Mechanism.utility_eq_of_bestBundle_capped (bundleMechanism_isBundlePricing m s.price)
    (fun _ hj => s.partialSum_increments ha he hj) x hJ.2

theorem bundleUtility_update {m : ℕ} (p : ℕ → ℝ) (x : Coordinates m) (i : Fin m) (t : ℝ)
    (J : Finset (Fin m)) : bundleUtility p (Function.update x i t) J =
      bundleUtility p x J + if i ∈ J then t - x i else 0 := by
  classical
  unfold bundleUtility
  by_cases hi : i ∈ J
  · have h₁ := Finset.sum_erase_add J (Function.update x i t) hi
    have h₂ := Finset.sum_erase_add J x hi
    have he : (∑ j ∈ J.erase i, Function.update x i t j) = ∑ j ∈ J.erase i, x j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _
    rw [he, Function.update_self] at h₁
    rw [ite_eq_left hi]
    linarith only [h₁, h₂]
  · rw [ite_eq_right hi, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (show j ≠ i from by
      rintro rfl
      exact hi hj) _ _

theorem update_mem_unitCube {m : ℕ} {x : Coordinates m} (hx : x ∈ unitCube m)
    (i : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Function.update x i t ∈ unitCube m := by
  have h (j : Fin m) : Function.update x i t j ∈ Icc (0 : ℝ) 1 := by
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hj]
      exact ⟨hx.1 j, hx.2 j⟩
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem update_one_mem_bundleCell {m : ℕ} {q : ℕ → ℝ} {x : Coordinates m} {J : Finset (Fin m)}
    (hJ : x ∈ bundleCell q J) {i : Fin m} (hi : i ∈ J) :
    Function.update x i 1 ∈ bundleCell q J := by
  refine ⟨update_mem_unitCube hJ.1 i ⟨zero_le_one, le_rfl⟩, fun I => ?_⟩
  rw [bundleUtility_update, bundleUtility_update, ite_eq_left hi]
  have h := hJ.2 I
  split
  · linarith only [h]
  · linarith only [h, hJ.1.2 i]

theorem mem_bundle_of_topFace {m : ℕ} {d : Coordinates m} (hd : ∀ j, d j < 1)
    {x : Coordinates m} {J : Finset (Fin m)} (hJ : IsBestBundle (partialSum d) x J)
    {i : Fin m} (hi : x i = 1) : i ∈ J := by
  by_contra h
  have hcmp := hJ (insert i J)
  have hcard : J.card < m := by
    have hc := card_finset_fin_le (insert i J)
    rwa [Finset.card_insert_of_notMem h] at hc
  have hs := partialSum_add_entry d (⟨J.card, hcard⟩ : Fin m)
  have hlt := hd ⟨J.card, hcard⟩
  unfold bundleUtility at hcmp
  rw [Finset.sum_insert h, hi, Finset.card_insert_of_notMem h, hs] at hcmp
  linarith only [hcmp, hlt]

theorem fibrePoint_top_mem_bundleCell_iff {n : ℕ} {q : ℕ → ℝ} {J : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∈ J) (y : Coordinates n) :
    fibrePoint i y 1 ∈ bundleCell q J ↔ y ∈ dropCoordinate i '' bundleCell q J := by
  constructor
  · intro h
    exact ⟨_, h, dropCoordinate_fibrePoint i y 1⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← update_eq_fibrePoint]
    exact update_one_mem_bundleCell hx hi

/-- The utility difference between a competitor and the posted menu. -/
def utilityGap {m : ℕ} (M N : Mechanism m) : Coordinates m → ℝ :=
  extendFromCube (fun x => N.utility x - M.utility x)

theorem PricePathSolution.utilityGap_update_one_le {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {N : Mechanism m} (ht : N.Truthful) {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {x : Coordinates m} (hx : x ∈ bundleCell (partialSum s.increments) J) :
    utilityGap (bundleMechanism m s.price) N (Function.update x i 1) ≤
      utilityGap (bundleMechanism m s.price) N x := by
  let x₀ : BuyerType m := ⟨x, hx.1⟩
  have hy := update_one_mem_bundleCell hx hi
  let x₁ : BuyerType m := ⟨Function.update x i 1, hy.1⟩
  have hle : x₀.val ≤ x₁.val := by
    intro j
    change x j ≤ Function.update x i 1 j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hx.1.2 i
    · rw [Function.update_of_ne hj]
  have hN := (N.utility_difference_bounds_of_le ht hle).2
  have hsum : (∑ j, (x₁.val j - x₀.val j)) = 1 - x i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [x₀, x₁]
    · intro j _ hj
      simp only [x₀, x₁, Function.update_of_ne hj, sub_self]
  rw [hsum] at hN
  have hM := bundleUtility_update (partialSum s.increments) x i 1 J
  rw [ite_eq_left hi] at hM
  change bundleUtility (partialSum s.increments) x₁.val J = _ at hM
  rw [← s.utility_eq_of_mem_bundleCell ha he x₁ hy,
    ← s.utility_eq_of_mem_bundleCell ha he x₀ hx] at hM
  change extendFromCube (fun t => N.utility t - (bundleMechanism m s.price).utility t) x₁.val ≤
    extendFromCube (fun t => N.utility t - (bundleMechanism m s.price).utility t) x₀.val
  rw [extendFromCube_apply, extendFromCube_apply]
  linarith only [hN, hM]

end

end SJA.Auction
