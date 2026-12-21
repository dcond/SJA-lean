module

public import SJA.Auction.ClosedMatching
public import SJA.Auction.LineMatching
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- The right marginal is the sum of the area measures on the separately
labelled projections. The label is embedded into the real line. -/
def labelledArea {n : ℕ} (A : Set (Coordinates (n + 1))) : Measure (ℝ × Coordinates n) :=
  ∑ i : Fin (n + 1), (volume.restrict (dropCoordinate i '' A)).map (fun y => ((i.val : ℝ), y))

/-- Each point of the compact body may be matched to one of its own shadows. -/
def shadowMap {n : ℕ} (A : Set (Coordinates (n + 1))) :
    C(Fin (n + 1) × A, ℝ × Coordinates n) :=
  ⟨fun ix => ((ix.1.val : ℝ), dropCoordinate ix.1 ix.2.val),
    continuous_prod_of_discrete_left.2 fun i => by
      change Continuous (fun x : A => ((i.val : ℝ), dropCoordinate i x.val))
      exact continuous_const.prodMk ((continuous_dropCoordinate i).comp continuous_subtypeVal)⟩

private def bodyMap {n : ℕ} (A : Set (Coordinates (n + 1))) :
    C(Fin (n + 1) × A, Coordinates (n + 1)) :=
  ⟨fun ix => ix.2.val, continuous_subtypeVal.comp continuous_snd⟩

private theorem labelledArea_neighbourhood {n : ℕ} {A E : Set (Coordinates (n + 1))}
    (hA : IsCompact A) (hE : IsCompact E) :
    labelledArea A (shadowMap A '' (bodyMap A ⁻¹' E)) =
      ∑ i : Fin (n + 1), volume (dropCoordinate i '' (E ∩ A)) := by
  classical
  let : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hN : IsCompact (shadowMap A '' (bodyMap A ⁻¹' E)) :=
    (hE.isClosed.preimage (bodyMap A).continuous).isCompact.image (shadowMap A).continuous
  unfold labelledArea
  rw [measure_finset_sum_apply _ _ hN.measurableSet]
  apply Finset.sum_congr rfl
  intro i _
  have hc : Continuous (fun y : Coordinates n => ((i.val : ℝ), y)) :=
    continuous_const.prodMk continuous_id
  rw [Measure.map_apply hc.measurable hN.measurableSet,
    Measure.restrict_apply (hc.measurable hN.measurableSet)]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨⟨j, x⟩, hx, he⟩, _⟩
    have hji : (j.val : ℝ) = (i.val : ℝ) := congrArg Prod.fst he
    have hj : j = i := Fin.ext (Nat.cast_injective hji)
    subst j
    exact ⟨x.val, ⟨hx, x.property⟩, congrArg Prod.snd he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨(i, ⟨x, hx.2⟩), hx.1, rfl⟩, mem_image_of_mem _ hx.2⟩

/-- Hall's criterion for the labelled coordinate projections of a compact
purchase body (Theorem `thm:sja-hall`). It also covers zero total mass. -/
theorem projection_matching_iff {n : ℕ} {A : Set (Coordinates (n + 1))} (hA : IsCompact A) :
    (∃ ρ : Measure (Fin (n + 1) × A),
        ρ.map (fun ix => ix.2.val) = volume.restrict A ∧ ρ.map (shadowMap A) = labelledArea A) ↔
      (volume A).toReal = projectionSum A ∧
        ∀ E : Set (Coordinates (n + 1)), IsCompact E → E ⊆ A →
          (volume E).toReal ≤ projectionSum E := by
  classical
  let : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let μ : Measure (Coordinates (n + 1)) := volume.restrict A
  let ν := labelledArea A
  let f := bodyMap A
  let g := shadowMap A
  change (∃ ρ : Measure (Fin (n + 1) × A), ρ.map f = μ ∧ ρ.map g = ν) ↔ _
  have hμ : IsFiniteMeasure μ := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hA.measure_lt_top⟩
  have hν : IsFiniteMeasure ν := by
    apply isFiniteMeasure_finset_sum
    intro i _
    have : IsFiniteMeasure (volume.restrict (dropCoordinate i '' A)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (hA.image (continuous_dropCoordinate i)).measure_lt_top⟩
    infer_instance
  have hfrange : range f = A := by
    ext x
    exact ⟨fun ⟨ix, h⟩ => h ▸ ix.2.property, fun hx => ⟨(0, ⟨x, hx⟩), rfl⟩⟩
  have hμsupp : μ (range f)ᶜ = 0 := by
    rw [hfrange, Measure.restrict_apply hA.measurableSet.compl, compl_inter_self, measure_empty]
  have hN (E : Set (Coordinates (n + 1))) (hE : IsCompact E) :
      (ν (g '' (f ⁻¹' E))).toReal = projectionSum (E ∩ A) := by
    rw [labelledArea_neighbourhood hA hE]
    exact ENNReal.toReal_sum (fun i _ =>
      ((hE.inter_right hA.isClosed).image (continuous_dropCoordinate i)).measure_lt_top (μ := volume) |>.ne)
  have hνsupp : ν (range g)ᶜ = 0 := by
    have hg : IsCompact (range g) := isCompact_range g.continuous
    change labelledArea A (range g)ᶜ = 0
    rw [labelledArea, measure_finset_sum_apply _ _ hg.measurableSet.compl]
    apply Finset.sum_eq_zero
    intro i _
    have hc : Continuous (fun y : Coordinates n => ((i.val : ℝ), y)) :=
      continuous_const.prodMk continuous_id
    rw [Measure.map_apply hc.measurable hg.measurableSet.compl,
      Measure.restrict_apply (hc.measurable hg.measurableSet.compl)]
    apply measure_mono_null (t := ∅) _ (measure_empty (μ := volume))
    rintro y ⟨hy, x, hx, rfl⟩
    exact hy ⟨(i, ⟨x, hx⟩), rfl⟩
  have hνtotal : (ν univ).toReal = projectionSum A := by
    have hpre : f ⁻¹' A = univ := preimage_eq_univ_iff.2 hfrange.le
    have h := hN A hA
    rw [hpre, image_univ, inter_self] at h
    have hνg := measure_add_measure_compl (μ := ν) (isCompact_range g.continuous).measurableSet
    rw [hνsupp, add_zero] at hνg
    rwa [hνg] at h
  have hμE (E : Set (Coordinates (n + 1))) (hE : IsCompact E) :
      μ E = volume (E ∩ A) := Measure.restrict_apply hE.measurableSet
  have hμtotal : μ univ = volume A := Measure.restrict_apply_univ _
  constructor
  · rintro ⟨ρ, hρf, hρg⟩
    obtain ⟨hmass, hall⟩ := matching_mass_and_hall hρf hρg
    refine ⟨?_, fun E hE hEA => ?_⟩
    · rw [← hμtotal, hmass, hνtotal]
    · have h := ENNReal.toReal_mono (measure_ne_top ν _) (hall E hE)
      rwa [hN E hE, hμE E hE, inter_eq_left.2 hEA] at h
  · rintro ⟨hmass, hall⟩
    apply exists_matching_of_hall_on hμsupp hνsupp
    · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1
      rwa [hμtotal, hνtotal]
    · intro E hE
      exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).1 (by
        rw [hμE E hE, hN E hE]
        exact hall (E ∩ A) (hE.inter_right hA.isClosed) inter_subset_right)

end

end SJA.Auction
