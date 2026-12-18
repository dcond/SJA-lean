module

public import SJA.BlockSections
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SJA

noncomputable section

/-- The section of a set at prescribed coordinates on `I`. -/
def sectionSet {n k : ℕ} (I : Finset (Fin n)) (e : {i : Fin n // i ∉ I} ≃ Fin k)
    (E : Set (Coordinates n)) (x : Coordinates I.card) : Set (Coordinates k) :=
  blockPoint I e x ⁻¹' E

theorem isCompact_sectionSet {n k : ℕ} {I : Finset (Fin n)} (e : {i : Fin n // i ∉ I} ≃ Fin k)
    {E : Set (Coordinates n)} (hE : IsCompact E) (x : Coordinates I.card) :
    IsCompact (sectionSet I e E x) := by
  let A := {z ∈ E | restrictCoordinates I rfl z = x}
  let f (z : Coordinates n) (j : Fin k) := z (e.symm j).val
  have hc : Continuous (restrictCoordinates I rfl) :=
    continuous_pi fun j => continuous_apply (I.orderEmbOfFin rfl j)
  have hA : IsCompact A := hE.inter_right (isClosed_eq hc continuous_const)
  have hfc : Continuous f := continuous_pi fun j => continuous_apply (e.symm j).val
  have he : sectionSet I e E x = f '' A := by
    ext y
    constructor
    · intro hy
      refine ⟨blockPoint I e x y, ⟨hy, ?_⟩, ?_⟩
      · exact congrArg Prod.fst ((blockCoordinatesEquiv_apply I e (blockPoint I e x y)).symm.trans
          (blockCoordinatesEquiv_blockPoint I e x y))
      · funext j
        exact blockPoint_apply_free I e x y j
    · rintro ⟨z, hz, rfl⟩
      change blockPoint I e x (f z) ∈ E
      have h : blockPoint I e x (f z) = z := by
        apply (blockCoordinatesEquiv I e).injective
        rw [blockCoordinatesEquiv_blockPoint, blockCoordinatesEquiv_apply,
          show restrictCoordinates I rfl z = x from hz.2]
      exact h.symm ▸ hz.1
  exact he ▸ hA.image hfc

/-- The volume of a measurable set disintegrates over its selected coordinates. -/
theorem volume_sections {n k : ℕ} {I : Finset (Fin n)} (e : {i : Fin n // i ∉ I} ≃ Fin k)
    {E : Set (Coordinates n)} (hE : MeasurableSet E) :
    Measurable (fun x => volume (sectionSet I e E x)) ∧
      volume E = ∫⁻ x, volume (sectionSet I e E x) := by
  let b := blockCoordinatesEquiv I e
  let S := b.symm ⁻¹' E
  have hS : MeasurableSet S := b.symm.measurable hE
  have hs (x : Coordinates I.card) : Prod.mk x ⁻¹' S = sectionSet I e E x := by
    ext y
    change b.symm (x, y) ∈ E ↔ blockPoint I e x y ∈ E
    rw [blockPoint_eq_symm_blockCoordinatesEquiv]
  refine ⟨?_, ?_⟩
  · simpa only [hs] using measurable_measure_prodMk_left (ν := volume) hS
  · calc
      volume E = (volume : Measure (Coordinates I.card)).prod volume S :=
        ((measurePreserving_blockCoordinates I e).symm.measure_preimage hE.nullMeasurableSet).symm
      _ = _ := by rw [Measure.prod_apply hS]; simp only [hs]

private def projectionCylinder {n : ℕ} (i : Fin (n + 1)) (E : Set (Coordinates (n + 1))) :
    Set (Coordinates (n + 1)) :=
  {x | x i ∈ Icc 0 1 ∧ dropCoordinate i x ∈ dropCoordinate i '' E}

private theorem measurableSet_projectionCylinder {n : ℕ} {i : Fin (n + 1)} {E : Set (Coordinates (n + 1))}
    (hE : MeasurableSet (dropCoordinate i '' E)) :
    MeasurableSet (projectionCylinder i E) :=
  ((continuous_apply i).measurable measurableSet_Icc).inter ((continuous_dropCoordinate i).measurable hE)

private theorem volume_projectionCylinder {n : ℕ} (i : Fin (n + 1)) (E : Set (Coordinates (n + 1))) :
    volume (projectionCylinder i E) = volume (dropCoordinate i '' E) := by
  let b := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let P := (Icc (0 : ℝ) 1) ×ˢ (dropCoordinate i '' E)
  have he : projectionCylinder i E = b ⁻¹' P := by
    ext x
    rfl
  have hμ : MeasurePreserving b volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  rw [he, hμ.measure_preimage_emb b.measurableEmbedding]
  change (volume : Measure ℝ).prod volume (Icc (0 : ℝ) 1 ×ˢ (dropCoordinate i '' E)) = _
  rw [Measure.prod_prod, Real.volume_Icc]
  simp

/-- Projection in a free direction commutes with the volume disintegration
over the selected coordinates. -/
theorem volume_projection_sections {n k : ℕ} {I : Finset (Fin (n + 1))}
    (e : {i : Fin (n + 1) // i ∉ I} ≃ Fin (k + 1))
    (j : Fin (k + 1)) {E : Set (Coordinates (n + 1))}
    (hπ : MeasurableSet (dropCoordinate (e.symm j).val '' E)) :
    (Measurable (fun x => volume (dropCoordinate j '' sectionSet I e E x))) ∧
      volume (dropCoordinate (e.symm j).val '' E) = ∫⁻ x, volume (dropCoordinate j '' sectionSet I e E x) := by
  let i := (e.symm j).val
  have he (x : Coordinates I.card) :
      sectionSet I e (projectionCylinder i E) x = projectionCylinder j (sectionSet I e E x) := by
    ext y
    change (blockPoint I e x y i ∈ Icc 0 1 ∧
      dropCoordinate i (blockPoint I e x y) ∈ dropCoordinate i '' E) ↔
      (y j ∈ Icc 0 1 ∧ dropCoordinate j y ∈ dropCoordinate j '' sectionSet I e E x)
    rw [show blockPoint I e x y i = y j from blockPoint_apply_free I e x y j]
    rw [mem_dropCoordinate_image_iff_exists_update, mem_dropCoordinate_image_iff_exists_update]
    simp only [sectionSet, mem_preimage, blockPoint_update_free]
    rfl
  have hC : MeasurableSet (projectionCylinder i E) := measurableSet_projectionCylinder hπ
  have hv := volume_sections e hC
  simpa only [he, volume_projectionCylinder] using hv

end

end SJA
