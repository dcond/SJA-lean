module

public import SJA.Auction.MatchingDuality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace SJA.Auction

noncomputable section

private theorem rivalBundles_nonempty {m : ℕ} {J : Finset (Fin m)} (hJ : J.Nonempty) :
    (Finset.univ.erase J).Nonempty :=
  ⟨∅, Finset.mem_erase.2 ⟨hJ.ne_empty.symm, Finset.mem_univ _⟩⟩

private def rivalRent {m : ℕ} (q : ℕ → ℝ) {J : Finset (Fin m)} (hJ : J.Nonempty)
    (x : Coordinates m) : ℝ :=
  (Finset.univ.erase J).sup' (rivalBundles_nonempty hJ) (bundleUtility q x)

/-- Rent as a function of the change to the price of a single nonempty bundle. -/
@[no_expose] def perturbedBundleRent {m : ℕ} (q : ℕ → ℝ) {J : Finset (Fin m)}
    (hJ : J.Nonempty) (ε : ℝ) (x : Coordinates m) : ℝ :=
  max (bundleUtility q x J - ε) (rivalRent q hJ x)

private theorem continuous_perturbedBundleRent {m : ℕ} (q : ℕ → ℝ) {J : Finset (Fin m)}
    (hJ : J.Nonempty) (ε : ℝ) : Continuous (perturbedBundleRent q hJ ε) := by
  exact ((continuous_bundleUtility q J).sub continuous_const).max
    (Continuous.finset_sup'_apply (rivalBundles_nonempty hJ) fun I _ => continuous_bundleUtility q I)

private theorem perturbedBundleRent_lipschitz {m : ℕ} (q : ℕ → ℝ) {J : Finset (Fin m)}
    (hJ : J.Nonempty) (x : Coordinates m) :
    LipschitzWith 1 (fun ε => perturbedBundleRent q hJ ε x) := by
  have h : LipschitzWith 1 (fun ε : ℝ => bundleUtility q x J - ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show bundleUtility q x J - a - (bundleUtility q x J - b) = b - a by ring, abs_sub_comm]
  have hc : LipschitzWith 1 (fun _ : ℝ => rivalRent q hJ x) := by
    intro a b
    simp
  simpa only [perturbedBundleRent, max_self] using h.max hc

private theorem perturbedBundleRent_derivative {m : ℕ} (q : ℕ → ℝ)
    {J : Finset (Fin m)} (hJ : J.Nonempty) {x : Coordinates m} (hx : x ∈ unitCube m)
    (huniq : ∀ I ≠ J, ¬(x ∈ bundleCell q J ∧ x ∈ bundleCell q I)) :
    HasDerivAt (fun ε => perturbedBundleRent q hJ ε x)
      ((bundleCell q J).indicator (fun _ => (-1 : ℝ)) x) 0 := by
  obtain ⟨I, hI, he⟩ := Finset.exists_mem_eq_sup' (rivalBundles_nonempty hJ) (bundleUtility q x)
  change rivalRent q hJ x = bundleUtility q x I at he
  have hne := (Finset.mem_erase.1 hI).1
  have hle (B : Finset (Fin m)) (hB : B ≠ J) : bundleUtility q x B ≤ rivalRent q hJ x :=
    Finset.le_sup' _ (Finset.mem_erase.2 ⟨hB, Finset.mem_univ _⟩)
  have hJiff : x ∈ bundleCell q J ↔ rivalRent q hJ x ≤ bundleUtility q x J := by
    refine ⟨fun h => he.trans_le (h.2 I), fun h => ⟨hx, fun B => ?_⟩⟩
    rcases eq_or_ne B J with rfl | hB
    · exact le_rfl
    · exact (hle B hB).trans h
  by_cases hj : x ∈ bundleCell q J
  · have hlt : rivalRent q hJ x < bundleUtility q x J := by
      refine lt_of_le_of_ne (hJiff.1 hj) fun h => huniq I hne ⟨hj, hx, fun B => ?_⟩
      rw [← he, h]
      exact hj.2 B
    have hc : ContinuousAt (fun ε => bundleUtility q x J - ε) (0 : ℝ) :=
      continuousAt_const.sub continuousAt_id
    have hlocal : ∀ᶠ ε in 𝓝 (0 : ℝ), rivalRent q hJ x < bundleUtility q x J - ε :=
      continuousAt_const.eventually_lt hc (by simpa only [sub_zero] using hlt)
    rw [Set.indicator_of_mem hj]
    have hd : HasDerivAt (fun ε => bundleUtility q x J - ε) (-1) 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).const_sub (bundleUtility q x J)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hlocal] with ε hε
    exact max_eq_left hε.le
  · have hlt : bundleUtility q x J < rivalRent q hJ x := lt_of_not_ge fun h => hj (hJiff.2 h)
    have hc : ContinuousAt (fun ε => bundleUtility q x J - ε) (0 : ℝ) :=
      continuousAt_const.sub continuousAt_id
    have hlocal : ∀ᶠ ε in 𝓝 (0 : ℝ), bundleUtility q x J - ε < rivalRent q hJ x :=
      hc.eventually_lt continuousAt_const (by simpa only [sub_zero] using hlt)
    rw [Set.indicator_of_notMem hj]
    apply (hasDerivAt_const (0 : ℝ) (rivalRent q hJ x)).congr_of_eventuallyEq
    filter_upwards [hlocal] with ε hε
    exact max_eq_right hε.le

private theorem hasDerivAt_integral_perturbedBundleRent {m : ℕ} {μ : Measure (Coordinates m)}
    [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ unitCube m)
    (q : ℕ → ℝ) {J : Finset (Fin m)} (hJ : J.Nonempty)
    (huniq : ∀ᵐ x ∂μ, ∀ I ≠ J, ¬(x ∈ bundleCell q J ∧ x ∈ bundleCell q I)) :
    HasDerivAt (fun ε => ∫ x, perturbedBundleRent q hJ ε x ∂μ)
      (-(μ (bundleCell q J)).toReal) 0 := by
  let f := (bundleCell q J).indicator (fun _ => (-1 : ℝ))
  have hc := continuous_perturbedBundleRent q hJ
  have hfi : Integrable (perturbedBundleRent q hJ 0) μ := by
    have h := (hc 0).continuousOn.integrableOn_compact (isCompact_unitCube m) (μ := μ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h
  have hf : Measurable f := measurable_const.indicator (isClosed_bundleCell q J).measurableSet
  have hderiv : ∀ᵐ x ∂μ, HasDerivAt (fun ε => perturbedBundleRent q hJ ε x) (f x) 0 := by
    filter_upwards [hμ, huniq] with x hx hu
    exact perturbedBundleRent_derivative q hJ hx hu
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ)
    (F := perturbedBundleRent q hJ) (bound := fun _ => (1 : ℝ))
    (s := Set.univ) (x₀ := 0) Filter.univ_mem
    (Eventually.of_forall fun ε => (hc ε).measurable.aestronglyMeasurable)
    hfi hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using (perturbedBundleRent_lipschitz q hJ x))
    (integrable_const _) hderiv).2
  have hfval : (∫ x, f x ∂μ) = -(μ (bundleCell q J)).toReal := by
    dsimp only [f]
    rw [integral_indicator (isClosed_bundleCell q J).measurableSet, setIntegral_const,
      smul_eq_mul, mul_neg_one, measureReal_def]
  rwa [hfval] at h

/-- Revenue from the perturbed rent, as given by the face and bulk identity. -/
def perturbedBundleRevenue {n : ℕ} (q : ℕ → ℝ) {J : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (ε : ℝ) : ℝ :=
  (∫ x, perturbedBundleRent q hJ ε x ∂faceWeight n) -
    ∫ x, perturbedBundleRent q hJ ε x ∂bulkWeight n

/-- The posted prices after changing the price of exactly one labelled bundle. -/
def perturbedBundlePrices {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) (ε : ℝ)
    (I : Finset (Fin m)) : ℝ :=
  q I.card + if I = J then ε else 0

theorem perturbedBundleRevenue_eq_revenue {n : ℕ} (q : ℕ → ℝ) {J : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (ε : ℝ) :
    perturbedBundleRevenue q hJ ε = (offerMechanism (n + 1) (perturbedBundlePrices q J ε)).revenue := by
  let p := perturbedBundlePrices q J ε
  let M := offerMechanism (n + 1) p
  have hJval (x : BuyerType (n + 1)) : offerUtility p x.val J = bundleUtility q x.val J - ε := by
    simp [p, perturbedBundlePrices, offerUtility, bundleUtility, sub_sub]
  have hIval (x : BuyerType (n + 1)) (I : Finset (Fin (n + 1))) (hI : I ≠ J) :
      offerUtility p x.val I = bundleUtility q x.val I := by
    simp [p, perturbedBundlePrices, offerUtility, bundleUtility, hI]
  have hu (x : BuyerType (n + 1)) : perturbedBundleRent q hJ ε x.val = M.utility x := by
    obtain ⟨I, he, hmax⟩ := offerMechanism_utility p x
    change M.utility x = _ at he
    rw [he]
    refine le_antisymm ?_ ?_
    · apply max_le
      · exact (hJval x).symm.trans_le (hmax J)
      · apply Finset.sup'_le
        intro A hA
        exact (hIval x A (Finset.mem_erase.1 hA).1).symm.trans_le (hmax A)
    · by_cases h : I = J
      · subst I
        rw [hJval]
        exact le_max_left _ _
      · rw [hIval x I h]
        exact (Finset.le_sup' _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)).trans (le_max_right _ _)
  change perturbedBundleRevenue q hJ ε = M.revenue
  rw [M.revenue_eq_face_bulk (offerMechanism_truthful _ _)]
  unfold perturbedBundleRevenue
  congr 1 <;> apply integral_congr_ae
  · filter_upwards [ae_faceWeight_mem_cube n] with x hx
    exact (hu ⟨x, hx⟩).trans (extendFromCube_apply M.utility ⟨x, hx⟩).symm
  · filter_upwards [ae_bulkWeight_mem_cube n] with x hx
    exact (hu ⟨x, hx⟩).trans (extendFromCube_apply M.utility ⟨x, hx⟩).symm

private theorem ae_no_cell_tie {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) :
    ∀ᵐ x ∂(volume : Measure (Coordinates m)),
      ∀ I ≠ J, ¬(x ∈ bundleCell q J ∧ x ∈ bundleCell q I) := by
  refine ae_all_iff.2 fun (I : Finset _) => ?_
  by_cases hI : I = J
  · exact Eventually.of_forall (fun _ h => (h hI).elim)
  · have h : ∀ᵐ x ∂(volume : Measure (Coordinates m)), x ∉ bundleCell q J ∩ bundleCell q I :=
      ae_iff.2 (by simpa using volume_bundleCell_inter q (Ne.symm hI))
    exact h.mono fun _ hx _ => hx

private theorem ae_no_top_tie {n : ℕ} (d : Coordinates (n + 1)) (hd : ∀ i, d i < 1)
    (J : Finset (Fin (n + 1))) :
    ∀ᵐ x ∂faceWeight n, ∀ I ≠ J,
      ¬(x ∈ bundleCell (partialSum d) J ∧ x ∈ bundleCell (partialSum d) I) := by
  let q := partialSum d
  refine ae_all_iff.2 fun (I : Finset _) => ?_
  by_cases hI : I = J
  · exact Eventually.of_forall (fun _ h => (h hI).elim)
  have hJI : MeasurableSet (bundleCell q J ∩ bundleCell q I) :=
    (isClosed_bundleCell _ _).measurableSet.inter (isClosed_bundleCell _ _).measurableSet
  suffices h : (faceWeight n) (bundleCell q J ∩ bundleCell q I) = 0 by
    exact (ae_iff.2 (by simpa using h) :
      ∀ᵐ x ∂faceWeight n, x ∉ bundleCell q J ∩ bundleCell q I).mono fun _ hx _ => hx
  rw [faceWeight, measure_finset_sum_apply _ _ hJI]
  apply Finset.sum_eq_zero
  intro i _
  have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
  rw [Measure.map_apply hc.measurable hJI, Measure.restrict_apply (hc.measurable hJI)]
  by_cases ht : i ∈ J ∧ i ∈ I
  · refine measure_mono_null ?_ (volume_topFace_projections_inter q ht.1 ht.2 (Ne.symm hI))
    intro y hy
    exact ⟨(fibrePoint_top_mem_bundleCell_iff ht.1 y).1 hy.1.1,
      (fibrePoint_top_mem_bundleCell_iff ht.2 y).1 hy.1.2⟩
  · refine measure_mono_null (t := ∅) ?_ (measure_empty (μ := volume))
    intro y hy
    exact ht ⟨mem_bundle_of_topFace hd hy.1.1.2 (fibrePoint_apply_same ..),
      mem_bundle_of_topFace hd hy.1.2.2 (fibrePoint_apply_same ..)⟩

/-- The price derivative is bulk weight minus face weight on the affected cell
(Lemma `lem:sja-price`). The face weight counts only purchased coordinates. -/
theorem perturbedBundleRevenue_hasDerivAt {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    HasDerivAt (perturbedBundleRevenue (partialSum d) hJ)
      (((n : ℝ) + 2) * (volume (bundleCell (partialSum d) J)).toReal -
        ∑ i ∈ J, (volume (dropCoordinate i '' bundleCell (partialSum d) J)).toReal) 0 := by
  let q := partialSum d
  let A := bundleCell q J
  have hA := (isClosed_bundleCell q J).measurableSet
  have hfinF := faceWeight_finite n
  have hfinB := bulkWeight_finite n
  have hF := hasDerivAt_integral_perturbedBundleRent (ae_faceWeight_mem_cube n) q hJ (ae_no_top_tie d hd J)
  have hbulk : ∀ᵐ x ∂bulkWeight n, ∀ I ≠ J, ¬(x ∈ bundleCell q J ∧ x ∈ bundleCell q I) :=
    Measure.ae_smul_measure (ae_mono Measure.restrict_le_self (ae_no_cell_tie q J)) _
  have hB := hasDerivAt_integral_perturbedBundleRent (ae_bulkWeight_mem_cube n) q hJ hbulk
  have hunit : IsFiniteMeasure (volume.restrict (unitCube n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  have hFace : (faceWeight n A).toReal = ∑ i ∈ J, (volume (dropCoordinate i '' A)).toReal := by
    rw [faceWeight, measure_finset_sum_apply _ _ hA]
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top
      ((volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)) _)]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => i ∈ J)]
    have hj : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [hj]
    have hout : ∀ i ∈ Finset.univ.filter (fun i => i ∉ J),
        (((volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)) A).toReal = 0 := by
      intro i hi
      have hni := (Finset.mem_filter.1 hi).2
      have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
      rw [Measure.map_apply hc.measurable hA, Measure.restrict_apply (hc.measurable hA)]
      have hz : (fun y => fibrePoint i y 1) ⁻¹' A ∩ unitCube n = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun y hy => hni ?_
        exact mem_bundle_of_topFace hd hy.1.2 (fibrePoint_apply_same ..)
      rw [hz, measure_empty, ENNReal.toReal_zero]
    rw [Finset.sum_eq_zero hout, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
    rw [Measure.map_apply hc.measurable hA, Measure.restrict_apply (hc.measurable hA)]
    have hset : (fun y => fibrePoint i y 1) ⁻¹' A ∩ unitCube n = dropCoordinate i '' A := by
      ext y
      refine ⟨fun hy => (fibrePoint_top_mem_bundleCell_iff hi y).1 hy.1, fun hy => ?_⟩
      have hy' := (fibrePoint_top_mem_bundleCell_iff hi y).2 hy
      exact ⟨hy', ((fibrePoint_mem_unitCube_iff i y 1).1 hy'.1).1⟩
    rw [hset]
  have hBval : (bulkWeight n A).toReal = ((n : ℝ) + 2) * (volume A).toReal := by
    rw [bulkWeight, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      inter_eq_left.2 (show A ⊆ unitCube (n + 1) from fun _ hx => hx.1), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
  have h := hF.sub hB
  rw [hFace, hBval, neg_sub_neg] at h
  exact h

/-- The derivative for the truthful mechanism implementing the perturbed prices. -/
theorem offerMechanism_bundle_price_hasDerivAt {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    HasDerivAt (fun ε => (offerMechanism (n + 1) (perturbedBundlePrices (partialSum d) J ε)).revenue)
      (((n : ℝ) + 2) * (volume (bundleCell (partialSum d) J)).toReal -
        ∑ i ∈ J, (volume (dropCoordinate i '' bundleCell (partialSum d) J)).toReal) 0 := by
  have he := funext (perturbedBundleRevenue_eq_revenue (partialSum d) hJ)
  rw [← he]
  exact perturbedBundleRevenue_hasDerivAt d hd hJ

end

end SJA.Auction
