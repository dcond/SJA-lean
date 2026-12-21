module

public import SJA.Auction.ProjectionMatching
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- The weight assigned to a direction is a measure on buyers indexed by
that direction. Its only allowed destination is the coordinate projection. -/
def CoordinatePlan {n : ℕ} (A : Set (Coordinates (n + 1))) (c : ℝ≥0∞) : Prop :=
  ∃ θ : Fin (n + 1) → Measure (Coordinates (n + 1)),
    (∑ i, θ i) = c • volume.restrict A ∧
      ∀ i, (θ i).map (dropCoordinate i) = volume.restrict (dropCoordinate i '' A)

/-- Decompose a matching on the compact space of labelled comparisons
into the measures assigned to its separate coordinate directions. -/
theorem coordinatePlan_of_labelled {n : ℕ} {A : Set (Coordinates (n + 1))} {c : ℝ≥0∞}
    {ρ : Measure (Fin (n + 1) × A)}
    (hbody : ρ.map (fun ix => ix.2.val) = c • volume.restrict A)
    (hshadow : ρ.map (shadowMap A) = labelledArea A) :
    CoordinatePlan A c := by
  classical
  let Z := Fin (n + 1) × A
  let tag (i : Fin (n + 1)) : Set Z := Prod.fst ⁻¹' {i}
  let f : Z → Coordinates (n + 1) := fun ix => ix.2.val
  have hf : Measurable f := measurable_subtypeVal.comp measurable_snd
  have ht (i : Fin (n + 1)) : MeasurableSet (tag i) := measurable_fst (measurableSet_singleton _)
  let θ (i : Fin (n + 1)) := (ρ.restrict (tag i)).map f
  refine ⟨θ, ?_, fun i => ?_⟩
  · have hu : (⋃ i, tag i) = Set.univ := by
      ext ix
      exact ⟨fun _ => Set.mem_univ _, fun _ => mem_iUnion.2 ⟨ix.1, rfl⟩⟩
    have hd : Pairwise (fun i j => Disjoint (tag i) (tag j)) := by
      intro i j hij
      exact Set.disjoint_left.2 fun ix (hi : ix.1 = i) (hj : ix.1 = j) => hij (hi.symm.trans hj)
    have hsum := Measure.restrict_iUnion (μ := ρ) hd ht
    rw [hu, Measure.restrict_univ, Measure.sum_fintype] at hsum
    change (∑ i, (ρ.restrict (tag i)).map f) = _
    rw [← Measure.map_finset_sum hf.aemeasurable, ← hsum]
    exact hbody
  · have hd := (continuous_dropCoordinate i).measurable
    ext U hU
    let C := {y : ℝ × Coordinates n | y.1 = (i.val : ℝ)} ∩ Prod.snd ⁻¹' U
    have hC : MeasurableSet C := (measurable_fst (measurableSet_singleton _)).inter (measurable_snd hU)
    have hgc := (shadowMap A).continuous.measurable
    have he := congrArg (fun μ : Measure (ℝ × Coordinates n) => μ C) hshadow
    rw [Measure.map_apply hgc hC, labelledArea, measure_finset_sum_apply _ _ hC] at he
    have hpart : ∑ j : Fin (n + 1),
        ((volume.restrict (dropCoordinate j '' A)).map (fun y => ((j.val : ℝ), y))) C =
        (volume.restrict (dropCoordinate i '' A)) U := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · have hj : Measurable (fun y : Coordinates n => ((i.val : ℝ), y)) := measurable_const.prodMk measurable_id
        rw [Measure.map_apply hj hC]
        simp [C, Set.preimage_preimage]
      · intro j _ hji
        have hj : Measurable (fun y : Coordinates n => ((j.val : ℝ), y)) := measurable_const.prodMk measurable_id
        rw [Measure.map_apply hj hC]
        have hne : (j.val : ℝ) ≠ (i.val : ℝ) := fun h => hji (Fin.ext (Nat.cast_injective h))
        simp [C, hne]
    rw [hpart] at he
    change ((ρ.restrict (tag i)).map f).map (dropCoordinate i) U = _
    rw [Measure.map_map hd hf, Measure.map_apply (hd.comp hf) hU,
      Measure.restrict_apply ((hd.comp hf) hU), ← he]
    have hpre : (dropCoordinate i ∘ f) ⁻¹' U ∩ tag i = (shadowMap A) ⁻¹' C := by
      ext ix
      constructor
      · rintro ⟨hu, hi : ix.1 = i⟩
        have hu' : dropCoordinate i ix.2.val ∈ U := hu
        refine ⟨congrArg (fun j : Fin (n + 1) => (j.val : ℝ)) hi, ?_⟩
        change dropCoordinate ix.1 ix.2.val ∈ U
        rwa [hi]
      · rintro ⟨hi, hu⟩
        have hi' : ix.1 = i := Fin.ext (Nat.cast_injective (show (ix.1.val : ℝ) = i.val from hi))
        have hu' : dropCoordinate ix.1 ix.2.val ∈ U := hu
        exact ⟨hi' ▸ hu', hi'⟩
    rw [hpre]

/-- Integrate a density on one coordinate fibre of the purchase body. -/
def fibreShare {n : ℕ} (A : Set (Coordinates (n + 1))) (i : Fin (n + 1))
    (w : Coordinates (n + 1) → ℝ≥0∞) (y : Coordinates n) : ℝ≥0∞ :=
  ∫⁻ t in (fun t => fibrePoint i y t) ⁻¹' A, w (fibrePoint i y t)

theorem measurable_fibreShare {n : ℕ} {A : Set (Coordinates (n + 1))}
    (hA : MeasurableSet A) (i : Fin (n + 1)) {w : Coordinates (n + 1) → ℝ≥0∞}
    (hw : Measurable w) : Measurable (fibreShare A i w) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hmeas : Measurable (A.indicator w ∘ e) := (hw.indicator hA).comp e.measurable
  have h := hmeas.lintegral_prod_left' (μ := (volume : Measure ℝ))
  have he : (fun y => ∫⁻ t, (A.indicator w ∘ e) (t, y)) = fibreShare A i w := by
    funext y
    change (∫⁻ t, (A.indicator w) (fibrePoint i y t)) = _
    have hp : Measurable (fun t : ℝ => fibrePoint i y t) :=
      (continuous_fibrePoint i continuous_const continuous_id).measurable
    rw [fibreShare, ← lintegral_indicator (hp hA)]
    apply lintegral_congr
    intro t
    rw [← Set.indicator_comp_right]
    rfl
  rwa [he] at h

/-- Tonelli's theorem identifies the projection of a density with the
measure whose density is the integral along each fibre. -/
theorem map_withDensity_dropCoordinate {n : ℕ} {A : Set (Coordinates (n + 1))}
    (hA : MeasurableSet A) (i : Fin (n + 1)) {w : Coordinates (n + 1) → ℝ≥0∞}
    (hw : Measurable w) :
    ((volume.restrict A).withDensity w).map (dropCoordinate i) =
      volume.withDensity (fibreShare A i w) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hμ : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hd := (continuous_dropCoordinate i).measurable
  ext U hU
  let T := dropCoordinate i ⁻¹' U ∩ A
  have hT := (hd hU).inter hA
  rw [Measure.map_apply hd hU, withDensity_apply _ (hd hU), Measure.restrict_restrict (hd hU),
    withDensity_apply _ hU, ← lintegral_indicator hT, ← lintegral_indicator hU]
  have hmeas : Measurable (T.indicator w ∘ e) := (hw.indicator hT).comp e.measurable
  rw [hμ.lintegral_map_equiv (T.indicator w) e]
  change (∫⁻ z, (T.indicator w ∘ e) z ∂(volume : Measure ℝ).prod volume) = _
  rw [lintegral_prod_symm' _ hmeas]
  apply lintegral_congr
  intro y
  change (∫⁻ t : ℝ, T.indicator w (fibrePoint i y t)) = _
  by_cases hy : y ∈ U
  · have hp : Measurable (fun t : ℝ => fibrePoint i y t) :=
      (continuous_fibrePoint i continuous_const continuous_id).measurable
    rw [Set.indicator_of_mem hy, fibreShare, ← lintegral_indicator (hp hA)]
    apply lintegral_congr
    intro t
    have ht : fibrePoint i y t ∈ T ↔ fibrePoint i y t ∈ A := by
      simp [T, dropCoordinate_fibrePoint, hy]
    by_cases hz : fibrePoint i y t ∈ A <;> simp [hz, ht]
  · rw [Set.indicator_of_notMem hy]
    have hz (t : ℝ) : fibrePoint i y t ∉ T := fun h =>
      hy ((dropCoordinate_fibrePoint i y t) ▸ h.1)
    simp [Set.indicator_of_notMem (hz _)]

theorem sum_withDensity {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (w : ι → X → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) :
    (∑ i, μ.withDensity (w i)) = μ.withDensity (fun x => ∑ i, w i x) := by
  ext U hU
  rw [measure_finset_sum_apply _ _ hU, withDensity_apply _ hU, lintegral_finsetSum _ fun i _ => hw i]
  simp only [withDensity_apply _ hU]

theorem withDensity_indicator_eq_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T : Set X} (hT : MeasurableSet T) : μ.withDensity (T.indicator 1) = μ.restrict T := by
  ext U hU
  rw [withDensity_apply _ hU, lintegral_indicator_one hT, Measure.restrict_apply hT,
    Measure.restrict_apply hU, inter_comm]

/-- A coordinate matching is equivalent to measurable shares that exhaust
each buyer's weight and deliver unit density on the labelled shadows.
The right-hand side also states the automatic zero density outside each
projection (Lemma `lines`). -/
theorem coordinatePlan_iff_fibreShares {n : ℕ} {A : Set (Coordinates (n + 1))}
    (hA : IsCompact A) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    CoordinatePlan A c ↔
      ∃ w : Fin (n + 1) → Coordinates (n + 1) → ℝ≥0∞,
        (∀ i, Measurable (w i)) ∧
        (∀ᵐ x ∂(c • volume.restrict A), ∑ i, w i x = 1) ∧
        ∀ i, (fun y => c * fibreShare A i (w i) y) =ᵐ[(volume : Measure (Coordinates n))]
          (dropCoordinate i '' A).indicator 1 := by
  let μ := c • (volume.restrict A)
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hA.measure_lt_top⟩
  have : IsFiniteMeasure μ := Measure.smul_finite _ hc
  have equiv (w : Fin (n + 1) → Coordinates (n + 1) → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) :
      ((∑ i, μ.withDensity (w i)) = μ ∧
        ∀ i, (μ.withDensity (w i)).map (dropCoordinate i) = volume.restrict (dropCoordinate i '' A)) ↔
        (∀ᵐ x ∂μ, ∑ i, w i x = 1) ∧
          ∀ i, (fun y => c * fibreShare A i (w i) y) =ᵐ[(volume : Measure (Coordinates n))]
            (dropCoordinate i '' A).indicator 1 := by
    have hsum : (∑ i, μ.withDensity (w i)) = μ ↔ (∀ᵐ x ∂μ, ∑ i, w i x = 1) := by
      rw [sum_withDensity μ w hw]
      change _ ↔ (fun x => ∑ i, w i x) =ᵐ[μ] (1 : Coordinates (n + 1) → ℝ≥0∞)
      simpa only [withDensity_one] using (withDensity_eq_iff_of_sigmaFinite (μ := μ)
        (Finset.measurable_fun_sum _ fun i _ => hw i).aemeasurable
        (g := 1) measurable_const.aemeasurable)
    have hfibre (i : Fin (n + 1)) :
        (μ.withDensity (w i)).map (dropCoordinate i) = volume.restrict (dropCoordinate i '' A) ↔
          (fun y => c * fibreShare A i (w i) y) =ᵐ[(volume : Measure (Coordinates n))]
            (dropCoordinate i '' A).indicator 1 := by
      have hT := (hA.image (continuous_dropCoordinate i)).measurableSet
      change (((c • volume.restrict A).withDensity (w i)).map (dropCoordinate i) = _) ↔ _
      rw [withDensity_smul_measure, Measure.map_smul _ (continuous_dropCoordinate i).measurable.aemeasurable,
        map_withDensity_dropCoordinate hA.measurableSet i (hw i),
        ← withDensity_smul c (measurable_fibreShare hA.measurableSet i (hw i)),
        ← withDensity_indicator_eq_restrict volume hT]
      exact withDensity_eq_iff_of_sigmaFinite
        (measurable_const.mul (measurable_fibreShare hA.measurableSet i (hw i))).aemeasurable
        (measurable_const.indicator hT).aemeasurable
    exact and_congr hsum (forall_congr' hfibre)
  constructor
  · rintro ⟨θ, hθ, hproj⟩
    have hle (i : Fin (n + 1)) : θ i ≤ μ := by
      change θ i ≤ c • volume.restrict A
      rw [← hθ]
      intro S
      exact ((Measure.le_sum (μ := θ) i) S).trans_eq (by rw [Measure.sum_fintype])
    let w := fun i => (θ i).rnDeriv μ
    have hw (i : Fin (n + 1)) : Measurable (w i) := Measure.measurable_rnDeriv _ _
    have hrep (i : Fin (n + 1)) : μ.withDensity (w i) = θ i := by
      let : IsFiniteMeasure (θ i) := isFiniteMeasure_of_le _ (hle i)
      exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle i))
    exact ⟨w, hw, (equiv w hw).1 ⟨by simp_rw [hrep]; exact hθ,
      fun i => (hrep i).symm ▸ hproj i⟩⟩
  · rintro ⟨w, hw, hsum, hproj⟩
    obtain ⟨hθ, hp⟩ := (equiv w hw).2 ⟨hsum, hproj⟩
    exact ⟨fun i => μ.withDensity (w i), hθ, hp⟩

end

end SJA.Auction
