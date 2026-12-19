module

public import SJA.Auction.CellCharges
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace SJA.Auction

noncomputable section

theorem measure_finset_sum_apply {ι X : Type*} [MeasurableSpace X]
    (t : Finset ι) (μ : ι → Measure X) {A : Set X} (hA : MeasurableSet A) :
    (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  rw [← Measure.sum_coe_finset, Measure.sum_apply _ hA, tsum_fintype]
  exact Finset.sum_coe_sort t (fun i => μ i A)

theorem isFiniteMeasure_finset_sum {ι X : Type*} [MeasurableSpace X]
    (t : Finset ι) {μ : ι → Measure X} (hμ : ∀ i ∈ t, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ t, μ i) := by
  classical
  refine ⟨?_⟩
  rw [measure_finset_sum_apply t μ MeasurableSet.univ]
  exact ENNReal.sum_lt_top.2 fun i hi => (hμ i hi).measure_univ_lt_top

/-- The ordered pair lists the upper face type first. -/
def linePair {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    Coordinates (n + 1) × Coordinates (n + 1) :=
  (Function.update x i 1, x)

theorem continuous_linePair {n : ℕ} (i : Fin (n + 1)) : Continuous (linePair i) := by
  have h := continuous_fibrePoint i (continuous_dropCoordinate i)
    (continuous_const (y := (1 : ℝ)))
  exact ((show Continuous (fun x : Coordinates (n + 1) => Function.update x i 1) by
    simpa only [update_eq_fibrePoint] using h).prodMk continuous_id)

def lineArea {n : ℕ} (A : Set (Coordinates (n + 1))) (i : Fin (n + 1)) :
    Measure (Coordinates (n + 1)) :=
  (volume.restrict (dropCoordinate i '' A)).map (fun y => fibrePoint i y 1)

/-- A nonnegative density on the buyers in a cell sent to their top partners. -/
def lineTransport {n : ℕ} (A : Set (Coordinates (n + 1))) (i : Fin (n + 1))
    (L : Coordinates (n + 1) → ℝ) : Measure (Coordinates (n + 1) × Coordinates (n + 1)) :=
  ((volume.restrict A).withDensity (fun x => ENNReal.ofReal (L x))).map (linePair i)

theorem lineTransport_snd {n : ℕ} (A : Set (Coordinates (n + 1))) (i : Fin (n + 1))
    (L : Coordinates (n + 1) → ℝ) :
    (lineTransport A i L).map Prod.snd = (volume.restrict A).withDensity (fun x => ENNReal.ofReal (L x)) := by
  rw [lineTransport, Measure.map_map measurable_snd (continuous_linePair i).measurable]
  exact Measure.map_id

theorem lineTransport_support {n : ℕ} {A : Set (Coordinates (n + 1))} (hA : IsCompact A)
    (i : Fin (n + 1)) (L : Coordinates (n + 1) → ℝ) :
    lineTransport A i L (linePair i '' A)ᶜ = 0 := by
  rw [lineTransport, Measure.map_apply (continuous_linePair i).measurable
    (hA.image (continuous_linePair i)).measurableSet.compl, withDensity_apply _
    ((continuous_linePair i).measurable (hA.image (continuous_linePair i)).measurableSet.compl),
    Measure.restrict_restrict ((continuous_linePair i).measurable
    (hA.image (continuous_linePair i)).measurableSet.compl)]
  have h : linePair i ⁻¹' (linePair i '' A)ᶜ ∩ A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro x ⟨hx, hxA⟩
    exact hx (mem_image_of_mem _ hxA)
  rw [h, setLIntegral_empty]

/-- Fubini's theorem gives the first marginal of a line transport whose
charge integrates to one on each nonempty fibre. -/
theorem lineTransport_fst {n : ℕ} {A : Set (Coordinates (n + 1))} (hA : IsCompact A)
    (i : Fin (n + 1)) {L : Coordinates (n + 1) → ℝ}
    (hL : ContinuousOn L A) (hnonneg : ∀ x ∈ A, 0 ≤ L x)
    (hfibre : ∀ y ∈ dropCoordinate i '' A,
      (∫ t in (fun t => fibrePoint i y t) ⁻¹' A, L (fibrePoint i y t)) = 1) :
    (lineTransport A i L).map Prod.fst = lineArea A i := by
  let T := dropCoordinate i '' A
  let d (x : Coordinates (n + 1)) := ENNReal.ofReal (L x)
  let μ : Measure (Coordinates (n + 1)) := volume.restrict A
  have hT : IsCompact T := hA.image (continuous_dropCoordinate i)
  have : IsFiniteMeasure (volume.restrict T) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hT.measure_lt_top⟩
  have : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  have hd : AEMeasurable d μ := by
    classical
    have hv : Measurable (A.indicator L) := by
      exact hL.measurable_piecewise continuousOn_const hA.measurableSet
    apply (hv.ennreal_ofReal.aemeasurable : AEMeasurable (fun x => ENNReal.ofReal (A.indicator L x)) μ).congr
    filter_upwards [ae_restrict_mem hA.measurableSet (μ := volume)] with x hx
    simp [d, hx]
  have : IsFiniteMeasure (μ.withDensity d) := by
    obtain ⟨b, hb⟩ := hA.bddAbove_image hL
    have hbnd : ∀ᵐ x ∂μ, d x ≤ ENNReal.ofReal b := by
      filter_upwards [ae_restrict_mem hA.measurableSet (μ := volume)] with x hx
      exact ENNReal.ofReal_le_ofReal (hb (mem_image_of_mem L hx))
    have hle := withDensity_mono hbnd
    rw [withDensity_const] at hle
    have : IsFiniteMeasure (ENNReal.ofReal b • μ) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    exact isFiniteMeasure_of_le _ hle
  let f (x : Coordinates (n + 1)) := Function.update x i 1
  have hf : Continuous f := (continuous_linePair i).fst
  have hlde : (lineTransport A i L).map Prod.fst = (μ.withDensity d).map f := by
    rw [lineTransport, Measure.map_map measurable_fst (continuous_linePair i).measurable]
    rfl
  rw [hlde]
  let μ₁ : FiniteMeasure (Coordinates (n + 1)) := ⟨(μ.withDensity d).map f, inferInstance⟩
  let μ₂ : FiniteMeasure (Coordinates (n + 1)) :=
    ⟨lineArea A i, by
      unfold lineArea
      infer_instance⟩
  change (μ₁ : Measure (Coordinates (n + 1))) = (μ₂ : Measure (Coordinates (n + 1)))
  congr 1
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  change (∫ x, F x ∂(μ.withDensity d).map f) =
    ∫ y, F y ∂(volume.restrict T).map (fun y => fibrePoint i y 1)
  have htop : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
  rw [integral_map hf.measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map htop.measurable.aemeasurable
      F.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ x in A, (d x).toReal * F (f x)) = ∫ y in T, F (fibrePoint i y 1)
  have hcongr : (∫ x in A, (d x).toReal * F (f x)) = ∫ x in A, L x * F (f x) :=
    setIntegral_congr_fun hA.measurableSet fun x hx => by simp [d, ENNReal.toReal_ofReal (hnonneg x hx)]
  have hmul : IntegrableOn (fun x => L x * F (f x)) A volume :=
    (hL.mul (F.continuous.comp hf).continuousOn).integrableOn_compact hA
  rw [hcongr, (integral_fibre_sections hA.measurableSet hmul i).1,
    ← integral_indicator hT.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with y
  let S := (fun t => fibrePoint i y t) ⁻¹' A
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    have hconst (t : ℝ) : f (fibrePoint i y t) = fibrePoint i y 1 := by
      simp [f, update_eq_fibrePoint, dropCoordinate_fibrePoint]
    simp_rw [hconst]
    rw [integral_mul_const, hfibre y hy, one_mul]
  · have hs : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun t ht =>
      hy ⟨fibrePoint i y t, ht, dropCoordinate_fibrePoint i y t⟩
    rw [indicator_of_notMem hy]
    change (∫ t in S, L (fibrePoint i y t) * F (f (fibrePoint i y t))) = 0
    rw [hs, setIntegral_empty]

end

end SJA.Auction
