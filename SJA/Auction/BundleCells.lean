module

public import SJA.Auction.PriceEquations
public import SJA.Auction.Menu
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The closed region where `J` is one of the utility-maximizing bundles. -/
def bundleCell {m : ℕ} (p : ℕ → ℝ) (J : Finset (Fin m)) : Set (Coordinates m) :=
  {x ∈ unitCube m | IsBestBundle p x J}

theorem isClosed_bundleCell {m : ℕ} (p : ℕ → ℝ) (J : Finset (Fin m)) :
    IsClosed (bundleCell p J) := by
  have h : bundleCell p J = unitCube m ∩ ⋂ I : Finset (Fin m),
      {x | bundleUtility p x I ≤ bundleUtility p x J} := by
    ext x
    simp [bundleCell, IsBestBundle]
  rw [h]
  exact isClosed_Icc.inter (isClosed_iInter fun I =>
    isClosed_le (continuous_bundleUtility p I) (continuous_bundleUtility p J))

theorem isCompact_bundleCell {m : ℕ} (p : ℕ → ℝ) (J : Finset (Fin m)) :
    IsCompact (bundleCell p J) :=
  (isCompact_unitCube m).of_isClosed_subset (isClosed_bundleCell p J) fun _ hx => hx.1

private theorem partialSum_increment_antitone {m : ℕ} {d : Coordinates m} (hd : Antitone d)
    {k j t : ℕ} (hkj : k ≤ j) (h : j + t ≤ m) :
    partialSum d (j + t) - partialSum d j ≤ partialSum d (k + t) - partialSum d k := by
  have hk : k + t ≤ m := by omega
  rw [← sum_block_eq_partialSum_sub d h, ← sum_block_eq_partialSum_sub d hk]
  exact Finset.sum_le_sum fun i _ => hd (Nat.add_le_add_right hkj i.val)

/-- With decreasing marginal prices, checking a bundle against additions
and deletions separately suffices to check it against every bundle. -/
theorem mem_bundleCell_iff_add_remove {m : ℕ} {d : Coordinates m} (hd : Antitone d)
    {x : Coordinates m} (J : Finset (Fin m)) :
    x ∈ bundleCell (partialSum d) J ↔ x ∈ unitCube m ∧
      (∀ S ⊆ J, partialSum d J.card - partialSum d (J.card - S.card) ≤ ∑ i ∈ S, x i) ∧
      (∀ T : Finset (Fin m), Disjoint J T → (∑ i ∈ T, x i) ≤
        partialSum d (J.card + T.card) - partialSum d J.card) := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_, ?_⟩
    · intro S hS
      have h := hx.2 (J \ S)
      have hsum := Finset.sum_sdiff hS (f := x)
      unfold bundleUtility at h
      rw [Finset.card_sdiff_of_subset hS] at h
      linarith only [h, hsum]
    · intro T hT
      have h := hx.2 (J ∪ T)
      unfold bundleUtility at h
      rw [Finset.sum_union hT, Finset.card_union_of_disjoint hT] at h
      linarith only [h]
  · rintro ⟨hx, hremove, hadd⟩
    refine ⟨hx, fun I => ?_⟩
    let S := J \ I
    let T := I \ J
    let W := I ∩ J
    have hS : S ⊆ J := Finset.sdiff_subset
    have hT : Disjoint J T := Finset.disjoint_left.2 fun i hiI hiT => (Finset.mem_sdiff.1 hiT).2 hiI
    have hmixSum : (∑ i ∈ I, x i) - (∑ i ∈ J, x i) = (∑ i ∈ T, x i) - (∑ i ∈ S, x i) := by
      have hI := Finset.sum_union (f := x) (Finset.disjoint_sdiff_inter I J)
      have hJ := Finset.sum_union (f := x) (Finset.disjoint_sdiff_inter J I)
      rw [Finset.sdiff_union_inter] at hI hJ
      rw [Finset.inter_comm J I] at hJ
      change (∑ i ∈ I, x i) = (∑ i ∈ T, x i) + ∑ i ∈ W, x i at hI
      change (∑ i ∈ J, x i) = (∑ i ∈ S, x i) + ∑ i ∈ W, x i at hJ
      linarith only [hI, hJ]
    have hIcard : I.card = J.card - S.card + T.card := by
      have hI := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter I J)
      have hJ := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter J I)
      rw [Finset.sdiff_union_inter] at hI hJ
      rw [Finset.inter_comm J I] at hJ
      change I.card = T.card + W.card at hI
      change J.card = S.card + W.card at hJ
      omega
    have hJT : J.card + T.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hT]
      exact card_finset_fin_le _
    have hmarg := partialSum_increment_antitone hd (Nat.sub_le J.card S.card) hJT
    rw [← hIcard] at hmarg
    have hlow := hremove S hS
    have hhigh := hadd T hT
    unfold bundleUtility
    linarith only [hmixSum, hmarg, hlow, hhigh]

def PricePathSolution.increments {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) : Coordinates m := fun i => (e - s.entries m i) / e

theorem PricePathSolution.increments_antitone {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) :
    Antitone s.increments := by
  intro i j hij
  exact div_le_div_of_nonneg_right (sub_le_sub_left ((s.feasible_entries ha he le_rfl).1.2 hij) e)
    (zero_le_one.trans he)

theorem PricePathSolution.increments_bounds {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) (i : Fin m) :
    0 ≤ s.increments i ∧ s.increments i < 1 := by
  have he' := zero_lt_one.trans_le he
  refine ⟨div_nonneg (sub_nonneg.2 (pricePath_le_cap a e _ m m i)) he'.le, (div_lt_one he').2 ?_⟩
  exact sub_lt_self _ (zero_lt_one.trans_le (pricePath_ge_one ha he _ m m i))

theorem PricePathSolution.partialSum_increments {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {j : ℕ} (hj : j ≤ m) : partialSum s.increments j = min (s.price j) (s.price m) := by
  rw [← partialSum_takePrefix s.increments hj le_rfl, partialSum_top]
  change (∑ i : Fin j, (e - takePrefix (s.entries m) hj i) / e) = _
  rw [← Finset.sum_div, s.prefix_reduction_eq_min ha he hj le_rfl]
  have he' : 0 ≤ e := zero_le_one.trans he
  unfold PricePathSolution.price
  rcases le_total (s.reduction j) (s.reduction m) with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h he')]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h he')]

end

end SJA.Auction
