module

public import SJA.Auction.BundleCells
public import SJA.BlockMeasure
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The complement block of a purchase cell, determined by adding goods to `J`. -/
def outsideCell {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) : Set (Coordinates (m - J.card)) :=
  {z ∈ unitCube (m - J.card) | ∀ T : Finset (Fin m), Disjoint J T →
    (∑ i ∈ T, blockPoint J (complementIndexEquiv J) 0 z i) ≤ q (J.card + T.card) - q J.card}

theorem isCompact_outsideCell {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) :
    IsCompact (outsideCell q J) := by
  have he : outsideCell q J = unitCube (m - J.card) ∩ ⋂ T : Finset (Fin m), ⋂ _ : Disjoint J T,
      {z | (∑ i ∈ T, blockPoint J (complementIndexEquiv J) 0 z i) ≤ q (J.card + T.card) - q J.card} := by
    ext z
    simp [outsideCell]
  rw [he]
  refine (isCompact_unitCube _).inter_right (isClosed_iInter fun T => isClosed_iInter fun _ => ?_)
  exact isClosed_le (continuous_finsetSum T fun i _ => (continuous_apply i).comp
    (continuous_blockPoint (complementIndexEquiv J) continuous_const continuous_id)) continuous_const

private theorem exists_selected_finset {m : ℕ} {J S : Finset (Fin m)} (hS : S ⊆ J) :
    ∃ A : Finset (Fin J.card), A.map (J.orderEmbOfFin rfl).toEmbedding = S := by
  let emb := (J.orderEmbOfFin rfl).toEmbedding
  refine ⟨Finset.univ.filter fun i => emb i ∈ S, ?_⟩
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    let i := (J.orderIsoOfFin rfl).symm ⟨j, hS hj⟩
    have he : emb i = j := congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨j, hS hj⟩)
    exact ⟨i, he.symm ▸ hj, he⟩

/-- The shortfall list associated with the marginal prices of a menu. -/
def shortfallEntries {m : ℕ} (e : ℝ) (d : Coordinates m) : Coordinates m :=
  fun i => e * (1 - d i)

private theorem partialSum_shortfallEntries {e : ℝ} {m : ℕ}
    (d : Coordinates m) (he : e ≠ 0) {j : ℕ} (hj : j ≤ m) :
    partialSum d j = ((j : ℝ) * e - partialSum (shortfallEntries e d) j) / e := by
  rw [← partialSum_takePrefix d hj le_rfl, partialSum_top,
    ← partialSum_takePrefix (shortfallEntries e d) hj le_rfl, partialSum_top]
  have hconst : (∑ _ : Fin j, e) = (j : ℝ) * e := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hconst, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change d (Fin.castLE hj i) = (e - e * (1 - d (Fin.castLE hj i))) / e
  field_simp
  ring

theorem PricePathSolution.shortfallEntries_eq {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (he : e ≠ 0) : shortfallEntries e s.increments = s.entries m := by
  funext i
  change e * (1 - (e - s.entries m i) / e) = s.entries m i
  field_simp
  ring

private theorem selected_constraint_iff {e : ℝ} {m : ℕ}
    (d : Coordinates m) (he : 0 < e) (J : Finset (Fin m))
    (u : Coordinates J.card) (z : Coordinates (m - J.card)) (A : Finset (Fin J.card)) :
    let S := A.map (J.orderEmbOfFin rfl).toEmbedding
    let x := blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z
    (partialSum d J.card - partialSum d (J.card - S.card) ≤ ∑ i ∈ S, x i) ↔
      (∑ i ∈ A, u i) ≤ partialSum (takePrefix (shortfallEntries e d) (card_finset_fin_le J)) J.card -
          partialSum (takePrefix (shortfallEntries e d) (card_finset_fin_le J)) (J.card - A.card) := by
  dsimp only
  rw [Finset.card_map, Finset.sum_map]
  have hcoord (i : Fin J.card) : blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z
      ((J.orderEmbOfFin rfl).toEmbedding i) = 1 - u i / e :=
    blockPoint_apply_selected J (complementIndexEquiv J) _ z i
  have hsum : (∑ i ∈ A, blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z
      ((J.orderEmbOfFin rfl).toEmbedding i)) = ((A.card : ℝ) * e - ∑ i ∈ A, u i) / e := by
    simp only [hcoord, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    field_simp
  rw [hsum, partialSum_shortfallEntries d he.ne' (card_finset_fin_le J),
    partialSum_shortfallEntries d he.ne' ((Nat.sub_le _ _).trans (card_finset_fin_le J)), ← sub_div,
    div_le_div_iff_of_pos_right he, partialSum_takePrefix _ _ le_rfl, partialSum_takePrefix _ _ (Nat.sub_le _ _),
    Nat.cast_sub (card_finset_fin_le A)]
  constructor <;> intro h <;> linarith only [h]

/-- The factorization in equation `auc-factor`. In the selected block the
coordinates are `e (1 - xᵢ)`, and the complement is left in buyer coordinates. -/
theorem blockPoint_mem_bundleCell_iff_of_discounts {e : ℝ} {m : ℕ}
    (d : Coordinates m) (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) (he : 0 < e)
    (J : Finset (Fin m)) (u : Coordinates J.card) (z : Coordinates (m - J.card)) :
    blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z ∈
        bundleCell (partialSum d) J ↔
      u ∈ K (takePrefix (shortfallEntries e d) (card_finset_fin_le J)) ∧
        z ∈ outsideCell (partialSum d) J := by
  let x := blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z
  have hsum (T : Finset (Fin m)) (hT : Disjoint J T) :
      (∑ i ∈ T, x i) = ∑ i ∈ T, blockPoint J (complementIndexEquiv J) 0 z i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hni : i ∉ J := fun h => Finset.disjoint_left.1 hT h hi
    simp only [x, blockPoint_apply_notMem hni]
  rw [mem_bundleCell_iff_add_remove hd]
  constructor
  · rintro ⟨hx, hr, hadd⟩
    refine ⟨⟨fun i => ?_, fun A => ?_⟩, ⟨⟨fun j => ?_, fun j => ?_⟩, fun T hT => ?_⟩⟩
    · have h := hx.2 ((J.orderIsoOfFin rfl) i).val
      rw [blockPoint_apply_selected] at h
      have hdiv : 0 ≤ u i / e := by linarith only [h]
      simpa only [zero_mul] using (le_div_iff₀ he).1 hdiv
    · let S := A.map (J.orderEmbOfFin rfl).toEmbedding
      have hS : S ⊆ J := by
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
        exact ((J.orderIsoOfFin rfl) i).property
      exact (selected_constraint_iff d he J u z A).1 (hr S hS)
    · have h := hx.1 ((complementIndexEquiv J).symm j).val
      rwa [blockPoint_apply_free] at h
    · have h := hx.2 ((complementIndexEquiv J).symm j).val
      rwa [blockPoint_apply_free] at h
    · rw [← hsum T hT]
      exact hadd T hT
  · rintro ⟨hu, hz, hza⟩
    have he_u (i : Fin J.card) : u i ≤ e := coordinate_le_cap_of_mem_K hu
      (fun j => by
        change e * (1 - d (Fin.castLE (card_finset_fin_le J) j)) ≤ e
        exact mul_le_of_le_one_right he.le (sub_le_self _ (hd₀ _))) i
    have hc (i : Fin m) : x i ∈ Icc (0 : ℝ) 1 := by
      by_cases hi : i ∈ J
      · dsimp only [x]
        rw [blockPoint_apply_mem hi]
        exact ⟨sub_nonneg.2 ((div_le_one he).2 (he_u _)), sub_le_self _ (div_nonneg (hu.1 _) he.le)⟩
      · dsimp only [x]
        rw [blockPoint_apply_notMem hi]
        exact ⟨hz.1 _, hz.2 _⟩
    refine ⟨⟨fun i => (hc i).1, fun i => (hc i).2⟩, ?_, fun T hT => ?_⟩
    · intro S hS
      obtain ⟨A, rfl⟩ := exists_selected_finset hS
      exact (selected_constraint_iff d he J u z A).2 (hu.2 A)
    · rw [hsum T hT]
      exact hza T hT

theorem blockPoint_mem_bundleCell_iff {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin m)) (u : Coordinates J.card) (z : Coordinates (m - J.card)) :
    blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z ∈
        bundleCell (partialSum s.increments) J ↔
      u ∈ K (takePrefix (s.entries m) (card_finset_fin_le J)) ∧
        z ∈ outsideCell (partialSum s.increments) J := by
  have he₀ := zero_lt_one.trans_le he
  simpa only [s.shortfallEntries_eq he₀.ne'] using
    blockPoint_mem_bundleCell_iff_of_discounts s.increments
      (fun i => (s.increments_bounds ha he i).1) (s.increments_antitone ha he) he₀ J u z

end

end SJA.Auction
