module

public import SJA.Auction.NullCells
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

theorem continuousOn_utilityGap {m : ℕ} {M N : Mechanism m} (hM : M.Truthful) (hN : N.Truthful) :
    ContinuousOn (utilityGap M N) (unitCube m) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (unitCube m).domRestrict (utilityGap M N) = fun x => N.utility x - M.utility x :=
    funext fun x => extendFromCube_apply (fun u => N.utility u - M.utility u) x
  rw [he]
  exact (N.lipschitz_utility hN).continuous.sub (M.lipschitz_utility hM).continuous

theorem revenue_sub_eq_utilityGap {n : ℕ} {M N : Mechanism (n + 1)}
    (hM : M.Truthful) (hN : N.Truthful) :
    N.revenue - M.revenue = (∑ i : Fin (n + 1), ∫ y in unitCube n, utilityGap M N (fibrePoint i y 1)) -
      ((n : ℝ) + 2) * (∫ x in unitCube (n + 1), utilityGap M N x) := by
  have hvol : (∫ x in unitCube (n + 1), utilityGap M N x) =
      (∫ x, N.utility x ∂typeMeasure (n + 1)) - ∫ x, M.utility x ∂typeMeasure (n + 1) := by
    unfold utilityGap
    rw [integral_unitCube_extend, integral_sub (N.integrable_utility hN) (M.integrable_utility hM)]
  have hface (i : Fin (n + 1)) : (∫ y in unitCube n, utilityGap M N (fibrePoint i y 1)) =
      topFaceIntegral i N.utility - topFaceIntegral i M.utility := by
    unfold topFaceIntegral
    rw [← integral_sub (integrableOn_topFace hN i) (integrableOn_topFace hM i)]
    apply setIntegral_congr_fun (measurableSet_unitCube n)
    intro y hy
    let x : BuyerType (n + 1) := ⟨fibrePoint i y 1,
      (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, ⟨zero_le_one, le_rfl⟩⟩⟩
    change extendFromCube (fun x => N.utility x - M.utility x) x.val =
      extendFromCube N.utility x.val - extendFromCube M.utility x.val
    simp only [extendFromCube_apply]
  rw [M.revenue_eq_integrals hM, N.revenue_eq_integrals hN, hvol]
  simp_rw [hface]
  rw [Finset.sum_sub_distrib]
  ring

private theorem integral_finset_union_null_overlap {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {μ : Measure X} (t : Finset ι) {A : ι → Set X} {F : X → ℝ}
    (hA : ∀ i ∈ t, MeasurableSet (A i)) (hI : ∀ i ∈ t, IntegrableOn F (A i) μ)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → μ (A i ∩ A j) = 0) :
    (∫ x in ⋃ i ∈ t, A i, F x ∂μ) = ∑ i ∈ t, ∫ x in A i, F x ∂μ := by
  classical
  rw [← integral_indicator (Finset.measurableSet_biUnion t hA)]
  have hrew : (∑ i ∈ t, ∫ x in A i, F x ∂μ) = ∫ x, (∑ i ∈ t, (A i).indicator F x) ∂μ := by
    rw [integral_finsetSum t (fun i hi => (integrable_indicator_iff (hA i hi)).2 (hI i hi))]
    exact Finset.sum_congr rfl fun i hi => (integral_indicator (hA i hi)).symm
  rw [hrew]
  have hn (i j : ι) : ∀ᵐ x ∂μ, i ∈ t → j ∈ t → i ≠ j → x ∉ A i ∩ A j := by
    by_cases hh : i ∈ t ∧ j ∈ t ∧ i ≠ j
    · have hz : ∀ᵐ x ∂μ, x ∉ A i ∩ A j := ae_iff.2 (by simpa using hd i hh.1 j hh.2.1 hh.2.2)
      exact hz.mono fun _ hx _ _ _ => hx
    · exact .of_forall fun _ hi hj hij => (hh ⟨hi, hj, hij⟩).elim
  have ha : ∀ᵐ x ∂μ, ∀ i j, i ∈ t → j ∈ t → i ≠ j → x ∉ A i ∩ A j :=
    ae_all_iff.2 fun i => ae_all_iff.2 (hn i)
  apply integral_congr_ae
  filter_upwards [ha] with x hx
  by_cases hm : x ∈ ⋃ i ∈ t, A i
  · obtain ⟨i, hi, hix⟩ := mem_iUnion.1 hm |>.imp fun i h => by simpa only [mem_iUnion] using h
    rw [indicator_of_mem hm, Finset.sum_eq_single_of_mem i hi, indicator_of_mem hix]
    intro j hj hji
    exact indicator_of_notMem (fun hjx => hx j i hj hi hji ⟨hjx, hix⟩) _
  · rw [indicator_of_notMem hm]
    symm
    exact Finset.sum_eq_zero fun i hi => indicator_of_notMem
      (fun h => hm (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, h⟩⟩)) _

theorem integral_unitCube_eq_sum_bundleCells {m : ℕ} (p : ℕ → ℝ) {F : Coordinates m → ℝ}
    (hF : ContinuousOn F (unitCube m)) :
    (∫ x in unitCube m, F x) = ∑ J : Finset (Fin m), ∫ x in bundleCell p J, F x := by
  have hcov : unitCube m = ⋃ J ∈ (Finset.univ : Finset (Finset (Fin m))), bundleCell p J := by
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ, _, _⟩ := bundleMechanism_isBundlePricing m p ⟨x, hx⟩
      exact mem_iUnion.2 ⟨J, mem_iUnion.2 ⟨Finset.mem_univ _, hx, hJ⟩⟩
    · intro hx
      obtain ⟨J, hJ⟩ := mem_iUnion.1 hx
      exact (mem_iUnion.1 hJ).2.1
  rw [hcov]
  exact integral_finset_union_null_overlap Finset.univ (fun J _ => (isClosed_bundleCell p J).measurableSet)
    (fun _ _ => (hF.integrableOn_compact (isCompact_unitCube m)).mono_set (fun _ hx => hx.1))
    (fun _ _ _ _ h => volume_bundleCell_inter p h)

theorem integral_topFace_eq_sum_projections {n : ℕ} {d : Coordinates (n + 1)}
    (hd : ∀ j, d j < 1) {F : Coordinates (n + 1) → ℝ} (hF : ContinuousOn F (unitCube (n + 1)))
    (i : Fin (n + 1)) : (∫ y in unitCube n, F (fibrePoint i y 1)) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => i ∈ J),
        ∫ y in dropCoordinate i '' bundleCell (partialSum d) J, F (fibrePoint i y 1) := by
  let T := Finset.univ.filter (fun J : Finset (Fin (n + 1)) => i ∈ J)
  let A (J : Finset (Fin (n + 1))) := dropCoordinate i '' bundleCell (partialSum d) J
  have hsub (J : Finset (Fin (n + 1))) : A J ⊆ unitCube n := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun j => hx.1.1 (i.succAbove j), fun j => hx.1.2 (i.succAbove j)⟩
  have hcov : unitCube n = ⋃ J ∈ T, A J := by
    ext y
    constructor
    · intro hy
      let x : BuyerType (n + 1) := ⟨fibrePoint i y 1,
        (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, zero_le_one, le_rfl⟩⟩
      obtain ⟨J, hJ, _, _⟩ := bundleMechanism_isBundlePricing (n + 1) (partialSum d) x
      have hiJ : i ∈ J := mem_bundle_of_topFace hd hJ (fibrePoint_apply_same i y 1)
      exact mem_iUnion.2 ⟨J, mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hiJ⟩,
        (fibrePoint_top_mem_bundleCell_iff hiJ y).1 ⟨x.property, hJ⟩⟩⟩
    · intro hy
      obtain ⟨J, hJ⟩ := mem_iUnion.1 hy
      exact hsub J (mem_iUnion.1 hJ).2
  have hcont : ContinuousOn (fun y : Coordinates n => F (fibrePoint i y 1)) (unitCube n) :=
    hF.comp (continuous_fibrePoint i continuous_id continuous_const).continuousOn
      (fun y hy => (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, zero_le_one, le_rfl⟩)
  rw [hcov]
  exact integral_finset_union_null_overlap T
    (fun J _ => ((isCompact_bundleCell (partialSum d) J).image (continuous_dropCoordinate i)).measurableSet)
    (fun J _ => (hcont.integrableOn_compact (isCompact_unitCube n)).mono_set (hsub J))
    (fun _ hJ _ hK h => volume_topFace_projections_inter _ (Finset.mem_filter.1 hJ).2 (Finset.mem_filter.1 hK).2 h)

end

end SJA.Auction
