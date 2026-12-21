module

public import SJA.Auction.CellMatching
public import SJA.Auction.CellIntegrals
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- The sum of the upper-face measures in the revenue identity. -/
def faceWeight (n : ℕ) : Measure (Coordinates (n + 1)) :=
  ∑ i : Fin (n + 1), (volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)

/-- The bulk measure in the revenue identity. -/
def bulkWeight (n : ℕ) : Measure (Coordinates (n + 1)) :=
  ENNReal.ofReal ((n : ℝ) + 2) • volume.restrict (unitCube (n + 1))

/-- The unused bulk measure on the no-purchase region. -/
def exclusionWeight (n : ℕ) (q : ℕ → ℝ) : Measure (Coordinates (n + 1)) :=
  ENNReal.ofReal ((n : ℝ) + 2) • volume.restrict (bundleCell q ∅)

def auctionPairs (n : ℕ) (q : ℕ → ℝ) : Set (Coordinates (n + 1) × Coordinates (n + 1)) :=
  ⋃ J : Finset (Fin (n + 1)), cellPairs q J

theorem isCompact_auctionPairs (n : ℕ) (q : ℕ → ℝ) : IsCompact (auctionPairs n q) :=
  isCompact_iUnion fun J => isCompact_cellPairs q J

private theorem restrict_finset_union {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} (t : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ t, MeasurableSet (A i))
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (A i ∩ A j) = 0) :
    μ.restrict (⋃ i ∈ t, A i) = ∑ i ∈ t, μ.restrict (A i) := by
  ext S hS
  simp only [measure_finset_sum_apply t _ hS, Measure.restrict_apply hS, inter_iUnion]
  refine measure_biUnion_finset₀ (fun i hi j hj hij => ?_) fun i hi =>
    (hS.inter (hA i hi)).nullMeasurableSet
  change μ ((S ∩ A i) ∩ (S ∩ A j)) = 0
  have hsub : (S ∩ A i) ∩ (S ∩ A j) ⊆ A i ∩ A j :=
    fun _ hx => ⟨hx.1.2, hx.2.2⟩
  exact measure_mono_null hsub (hd i hi j hj hij)

private theorem cube_eq_union_cells {m : ℕ} (q : ℕ → ℝ) :
    unitCube m = ⋃ J ∈ (Finset.univ : Finset (Finset (Fin m))), bundleCell q J := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hbest, _, _⟩ := bundleMechanism_isBundlePricing m q ⟨x, hx⟩
    exact mem_iUnion.2 ⟨J, mem_iUnion.2 ⟨Finset.mem_univ _, hx, hbest⟩⟩
  · intro hx
    obtain ⟨J, hJ⟩ := mem_iUnion.1 hx
    exact (mem_iUnion.1 hJ).2.1

theorem restrict_unitCube_eq_sum_cells {m : ℕ} (q : ℕ → ℝ) :
    volume.restrict (unitCube m) = ∑ J : Finset (Fin m), volume.restrict (bundleCell q J) := by
  rw [cube_eq_union_cells q]
  exact restrict_finset_union Finset.univ _ (fun J _ => (isClosed_bundleCell q J).measurableSet)
    (fun _ _ _ _ h => volume_bundleCell_inter q h)

private theorem restrict_top_eq_sum_projections {n : ℕ} {d : Coordinates (n + 1)}
    (hd : ∀ i, d i < 1) (i : Fin (n + 1)) :
    volume.restrict (unitCube n) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => i ∈ J),
        volume.restrict (dropCoordinate i '' bundleCell (partialSum d) J) := by
  let t := Finset.univ.filter (fun J : Finset (Fin (n + 1)) => i ∈ J)
  let A (J : Finset (Fin (n + 1))) := dropCoordinate i '' bundleCell (partialSum d) J
  have hcov : unitCube n = ⋃ J ∈ t, A J := by
    ext y
    constructor
    · intro hy
      let x : BuyerType (n + 1) := ⟨fibrePoint i y 1,
        (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, zero_le_one, le_rfl⟩⟩
      obtain ⟨J, hbest, _, _⟩ := bundleMechanism_isBundlePricing _ (partialSum d) x
      have hiJ : i ∈ J := mem_bundle_of_topFace hd hbest (fibrePoint_apply_same i y 1)
      exact mem_iUnion.2 ⟨J, mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hiJ⟩,
        (fibrePoint_top_mem_bundleCell_iff hiJ y).1 ⟨x.property, hbest⟩⟩⟩
    · intro hy
      obtain ⟨J, hyJ⟩ := mem_iUnion.1 hy
      obtain ⟨x, hx, rfl⟩ := (mem_iUnion.1 hyJ).2
      exact ⟨fun j => hx.1.1 (i.succAbove j), fun j => hx.1.2 (i.succAbove j)⟩
  change volume.restrict (unitCube n) = ∑ J ∈ t, volume.restrict (A J)
  rw [hcov]
  exact restrict_finset_union t A (fun J _ =>
    ((isCompact_bundleCell _ J).image (continuous_dropCoordinate i)).measurableSet)
    (fun _ hJ _ hK h => volume_topFace_projections_inter _ (Finset.mem_filter.1 hJ).2
      (Finset.mem_filter.1 hK).2 h)

theorem faceWeight_eq_sum_cellArea {n : ℕ} {d : Coordinates (n + 1)} (hd : ∀ i, d i < 1) :
    faceWeight n = ∑ J : Finset (Fin (n + 1)), cellArea (partialSum d) J := by
  classical
  unfold faceWeight
  conv_lhs =>
    enter [2, i]
    rw [restrict_top_eq_sum_projections hd i, Measure.map_finset_sum]
    · skip
    · exact (show Continuous (fun y : Coordinates n => fibrePoint i y 1) from
        continuous_fibrePoint i continuous_id continuous_const).measurable.aemeasurable
  simp only [Finset.sum_filter, cellArea, lineArea]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.sum_filter]
  simp

/-- Assemble cell matchings for a menu with marginal prices below one.
The zero plan is assigned to the exclusion cell. -/
theorem exists_global_matching_of_cell_matchings {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1)
    (hcell : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)),
        IsFiniteMeasure γ ∧ γ (cellPairs (partialSum d) J)ᶜ = 0 ∧
        γ.map Prod.fst = cellArea (partialSum d) J ∧
        γ.map Prod.snd = ENNReal.ofReal ((n : ℝ) + 2) • volume.restrict (bundleCell (partialSum d) J)) :
    ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsFiniteMeasure γ ∧
      γ (auctionPairs n (partialSum d))ᶜ = 0 ∧ γ.map Prod.fst = faceWeight n ∧
      γ.map Prod.snd + exclusionWeight n (partialSum d) = bulkWeight n := by
  classical
  let m := n + 1
  let e := (n : ℝ) + 2
  let q := partialSum d
  have hcell' (J : Finset (Fin m)) : ∃ γ : Measure (Coordinates m × Coordinates m),
      IsFiniteMeasure γ ∧ γ (cellPairs q J)ᶜ = 0 ∧ γ.map Prod.fst = cellArea q J ∧
      γ.map Prod.snd =
        if J = ∅ then 0 else ENNReal.ofReal e • volume.restrict (bundleCell q J) := by
    by_cases hJ : J = ∅
    · subst J
      exact ⟨0, inferInstance, by simp, by simp [cellArea], by simp⟩
    rw [ite_eq_right hJ]
    exact hcell J (Finset.ne_empty_iff_nonempty.1 hJ)
  choose γ hγfinite hγsupport hγfst hγsnd using hcell'
  refine ⟨∑ J, γ J, isFiniteMeasure_finset_sum _ (fun J _ => hγfinite J), ?_, ?_, ?_⟩
  · change (∑ J : Finset (Fin m), γ J) (auctionPairs n q)ᶜ = 0
    rw [measure_finset_sum_apply _ γ (isCompact_auctionPairs n q).measurableSet.compl]
    exact Finset.sum_eq_zero fun J _ => measure_mono_null
      (compl_subset_compl.2 (subset_iUnion (fun J => cellPairs q J) J)) (hγsupport J)
  · rw [Measure.map_finset_sum measurable_fst.aemeasurable, faceWeight_eq_sum_cellArea
      hd]
    exact Finset.sum_congr rfl fun J _ => hγfst J
  · rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    let B (J : Finset (Fin m)) : Measure (Coordinates m) :=
      ENNReal.ofReal e • volume.restrict (bundleCell q J)
    change (∑ J : Finset (Fin m), (γ J).map Prod.snd) + B ∅ = bulkWeight n
    have hsum : (∑ J : Finset (Fin m), (γ J).map Prod.snd) =
        ∑ J : Finset (Fin m), if J = ∅ then 0 else B J :=
      Finset.sum_congr rfl fun J _ => hγsnd J
    rw [hsum]
    have hif : (∑ J : Finset (Fin m), if J = ∅ then 0 else B J) =
        ∑ J ∈ (Finset.univ.erase ∅), B J := by
      rw [← Finset.filter_ne', Finset.sum_filter]
      simp only [ite_not]
    rw [hif, Finset.sum_erase_add _ B (Finset.mem_univ ∅)]
    unfold B bulkWeight
    rw [restrict_unitCube_eq_sum_cells q, Finset.smul_sum]

theorem PricePathSolution.exists_global_matching {a : ℕ → ℝ} {n : ℕ}
    (s : PricePathSolution a ((n : ℝ) + 2) (n + 1)) (ha : StrictCalibratedSequence a) :
    ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsFiniteMeasure γ ∧
      γ (auctionPairs n (partialSum s.increments))ᶜ = 0 ∧ γ.map Prod.fst = faceWeight n ∧
      γ.map Prod.snd + exclusionWeight n (partialSum s.increments) = bulkWeight n := by
  classical
  let m := n + 1
  let e := (n : ℝ) + 2
  let q := partialSum s.increments
  have he : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) n]
  apply exists_global_matching_of_cell_matchings s.increments (fun i => (s.increments_bounds ha he i).2)
  intro J hJ
  have hj := card_finset_fin_le J
  have hj₀ : 0 < J.card := Finset.card_pos.2 (hJ)
  by_cases hgood : J.card = m ∨ s.reduction J.card < s.reduction m
  · have hb : Feasible (takePrefix (s.entries m) hj) ∧ D (takePrefix (s.entries m) hj) = 0 := by
      rcases hgood with heq | hlt
      · have hfull (k : ℕ) (hk : k ≤ m) (hkm : k = m) :
            Feasible (takePrefix (s.entries m) hk) ∧ D (takePrefix (s.entries m) hk) = 0 := by
          subst k
          exact ⟨s.feasible_entries ha he le_rfl, s.deficiency_eq_zero _ (Nat.succ_pos n) le_rfl⟩
        exact hfull _ hj heq
      · have h := s.prefix_calibrated_of_lt ha he hj le_rfl hlt
        exact ⟨h.feasible, h.2 _ hj₀ le_rfl⟩
    exact exists_cell_matching_of_balance s ha he J (hJ) hb.1 hb.2
  · push Not at hgood
    have hjm : J.card < m := lt_of_le_of_ne hj hgood.1
    have hq : q J.card = q m := by
      change partialSum s.increments J.card = partialSum s.increments m
      rw [s.partialSum_increments ha he hj, s.partialSum_increments ha he le_rfl, min_self]
      exact min_eq_right (div_le_div_of_nonneg_right hgood.2 (zero_le_one.trans he))
    refine ⟨0, inferInstance, by simp, ?_, ?_⟩
    · simp only [Measure.map_zero, cellArea]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      unfold lineArea
      rw [Measure.restrict_eq_zero.2 (volume_projection_of_flat_price hjm hq hi), Measure.map_zero]
    · rw [Measure.restrict_eq_zero.2 (volume_bundleCell_of_flat_price hjm hq)]
      simp

end

end SJA.Auction
