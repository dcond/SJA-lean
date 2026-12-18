module

public import SJA.LineCharges
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval

namespace SJA

noncomputable section

/-- The sum of the volumes of the coordinate projections of a set. -/
def projectionSum {n : ℕ} (E : Set (Coordinates (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1), (volume (dropCoordinate i '' E)).toReal

theorem integral_fibre_sections {n : ℕ} {E : Set (Coordinates (n + 1))}
    {F : Coordinates (n + 1) → ℝ} (hE : MeasurableSet E) (hF : IntegrableOn F E volume)
    (i : Fin (n + 1)) :
    (∫ x in E, F x) = (∫ y : Coordinates n, ∫ t in (fun t => fibrePoint i y t) ⁻¹' E, F (fibrePoint i y t)) ∧
    Integrable (fun y : Coordinates n => ∫ t in (fun t => fibrePoint i y t) ⁻¹' E, F (fibrePoint i y t)) volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  let f := E.indicator F
  have hμ : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hf : Integrable (fun z => f (e z)) ((volume : Measure ℝ).prod volume) :=
    hμ.integrable_comp_emb e.measurableEmbedding |>.2 ((integrable_indicator_iff hE).2 hF)
  have hsections (y : Coordinates n) :
      (∫ t : ℝ, f (e (t, y))) = ∫ t in (fun t => fibrePoint i y t) ⁻¹' E, F (fibrePoint i y t) := by
    have hmeas : MeasurableSet ((fun t => fibrePoint i y t) ⁻¹' E) :=
      (continuous_fibrePoint i continuous_const continuous_id).measurable hE
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards [] with t
    change E.indicator F (fibrePoint i y t) = ((fun t => fibrePoint i y t) ⁻¹' E).indicator
      (fun t => F (fibrePoint i y t)) t
    rw [← indicator_comp_right]
    rfl
  refine ⟨?_, hf.integral_prod_right.congr (Eventually.of_forall hsections)⟩
  calc
    (∫ x in E, F x) = ∫ z, f (e z) ∂(volume : Measure ℝ).prod volume := by
      rw [hμ.integral_comp' f, integral_indicator hE]
    _ = ∫ y : Coordinates n, ∫ t : ℝ, f (e (t, y)) := integral_prod_symm _ hf
    _ = _ := integral_congr_ae (Eventually.of_forall hsections)

private theorem integral_one_eq_volume {X : Type*} [MeasurableSpace X] {μ : Measure X} (E : Set X) :
    (∫ _ in E, (1 : ℝ) ∂μ) = (μ E).toReal := by
  rw [setIntegral_const, smul_eq_mul, mul_one]
  rfl

private theorem fibre_preimage_eq_empty {n : ℕ} {E : Set (Coordinates (n + 1))}
    {i : Fin (n + 1)} {y : Coordinates n} (hy : y ∉ dropCoordinate i '' E) :
    (fun t => fibrePoint i y t) ⁻¹' E = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro t ht
  exact hy ⟨fibrePoint i y t, ht, dropCoordinate_fibrePoint i y t⟩

private theorem integral_unit_fibre {n : ℕ} {a : Coordinates (n + 1)}
    {F : Coordinates (n + 1) → ℝ} (i : Fin (n + 1)) {y : Coordinates n}
    (hy : y ∈ dropCoordinate i '' K a)
    (hunit : (∫ t in 0..fibreLength a y, F (fibrePoint i y t)) = 1) :
    (∫ t in (fun t => fibrePoint i y t) ⁻¹' K a, F (fibrePoint i y t)) = 1 := by
  have h : (fun t => fibrePoint i y t) ⁻¹' K a = Icc 0 (fibreLength a y) :=
    Set.ext fun t => mem_K_insertNth_iff hy t
  have h0 : fibrePoint i y 0 ∈ K a := show y ∈ sliceK a i 0 from
    dropCoordinate_image_K_eq_sliceK_zero a i ▸ hy
  have hL : 0 ≤ fibreLength a y := ((mem_K_insertNth_iff hy 0).1 h0).2
  rw [h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  exact hunit

/-- A continuous charge with integral one on every coordinate fibre
integrates to the volume of that projection. -/
theorem integral_eq_volume_projection_of_unit_fibres {n : ℕ} {a : Coordinates (n + 1)}
    {F : Coordinates (n + 1) → ℝ} (i : Fin (n + 1)) (hF : ContinuousOn F (K a))
    (hunit : ∀ y ∈ dropCoordinate i '' K a, (∫ t in 0..fibreLength a y, F (fibrePoint i y t)) = 1) :
    (∫ x in K a, F x) = (volume (dropCoordinate i '' K a)).toReal := by
  rw [(integral_fibre_sections (isClosed_K a).measurableSet (hF.integrableOn_compact (isCompact_K a)) i).1]
  rw [← integral_one_eq_volume, ← integral_indicator ((isCompact_dropCoordinate_image_K a i).measurableSet)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ dropCoordinate i '' K a
  · rw [indicator_of_mem hy, integral_unit_fibre i hy (hunit y hy)]
  · rw [indicator_of_notMem hy, fibre_preimage_eq_empty hy, setIntegral_empty]

private theorem integral_chargeSum_eq_sum_integrals {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (C : LineCharges a τ) {E : Set (Coordinates (n + 1))} (hE : MeasurableSet E) (hEK : E ⊆ K a) :
    (∫ x in E, C.G x) = ∑ i, ∫ x in E, C.charge i x := by
  rw [← integral_finsetSum Finset.univ (fun i _ => ((C.continuousOn_charge i).integrableOn_compact
    (isCompact_K a)).mono_set hEK)]
  exact setIntegral_congr_fun hE fun x hx => (C.charge_sum x (hEK hx)).symm

theorem charge_integral {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ} (C : LineCharges a τ) :
    (∫ x in K a, C.G x) = P a := by
  rw [integral_chargeSum_eq_sum_integrals C (isClosed_K a).measurableSet Subset.rfl]
  change (∑ i, ∫ x in K a, C.charge i x) = projectionSum (K a)
  apply Finset.sum_congr rfl
  intro i _
  exact integral_eq_volume_projection_of_unit_fibres i (C.continuousOn_charge i) (C.fibre_integral i)

theorem charge_complement_bound {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (C : LineCharges a τ) {E : Set (Coordinates (n + 1))} (hE : IsCompact E) (hEK : E ⊆ K a) :
    P a - projectionSum E ≤ ∫ x in K a \ E, C.G x := by
  have hR := (isClosed_K a).measurableSet.diff hE.measurableSet
  rw [integral_chargeSum_eq_sum_integrals C hR sdiff_subset]
  change projectionSum (K a) - projectionSum E ≤ _
  unfold projectionSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  let A := dropCoordinate i '' K a
  let B := dropCoordinate i '' E
  have hB := (hE.image (continuous_dropCoordinate i)).measurableSet
  have hA := (isCompact_dropCoordinate_image_K a i).measurableSet
  have hBA : B ⊆ A := image_mono hEK
  have hfinA := (volume_dropCoordinate_image_K_lt_top a i).ne
  have hfinB := ((measure_mono (μ := volume) hBA).trans_lt (volume_dropCoordinate_image_K_lt_top a i)).ne
  have hμ : (volume A).toReal - (volume B).toReal = (volume (A \ B)).toReal := by
    rw [measure_sdiff hBA hB.nullMeasurableSet hfinB,
      ENNReal.toReal_sub_of_le (measure_mono hBA) hfinA]
  change (volume A).toReal - (volume B).toReal ≤ _
  have hsections := integral_fibre_sections hR
    (((C.continuousOn_charge i).integrableOn_compact (isCompact_K a)).mono_set sdiff_subset) i
  rw [hμ, hsections.1, ← integral_one_eq_volume, ← integral_indicator (hA.diff hB)]
  apply integral_mono ((integrable_indicator_iff (hA.diff hB)).2
      (integrableOn_const (ne_of_lt ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.2 hfinA))))) hsections.2
  intro y
  change (A \ B).indicator (fun _ => (1 : ℝ)) y ≤
    ∫ t in (fun t => fibrePoint i y t) ⁻¹' (K a \ E), C.charge i (fibrePoint i y t)
  by_cases hy : y ∈ A \ B
  · have he := fibre_preimage_eq_empty hy.2
    rw [indicator_of_mem hy, preimage_sdiff, he, sdiff_empty, integral_unit_fibre i hy.1 (C.fibre_integral i y hy.1)]
  · rw [indicator_of_notMem hy]
    exact setIntegral_nonneg ((continuous_fibrePoint i continuous_const continuous_id).measurable hR)
      (fun t ht => C.charge_nonneg i _ ht.1)

end

end SJA
