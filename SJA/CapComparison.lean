module

public import SJA.BlockMeasure
public import SJA.ChargeIntegrals
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace SJA

noncomputable section

/-- Nonnegative coordinates with total at most `r`. -/
def radiusSimplex (n : ℕ) (r : ℝ) : Set (Coordinates n) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ r}

/-- Closure under coordinatewise decreases that stay nonnegative. -/
def CoordinateDownset {n : ℕ} (E : Set (Coordinates n)) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, 0 ≤ y → y ≤ x → y ∈ E

/-- The halfspace imposing the cap on the sum over `I`. -/
def capHalfspace {n : ℕ} (I : Finset (Fin n)) (h : ℝ) : Set (Coordinates n) :=
  {x | (∑ i ∈ I, x i) ≤ h}

theorem isClosed_capHalfspace {n : ℕ} (I : Finset (Fin n)) (h : ℝ) :
    IsClosed (capHalfspace I h) :=
  isClosed_le (continuous_finsetSum I fun i _ => continuous_apply i) continuous_const

theorem coordinateDownset_capHalfspace {n : ℕ} (I : Finset (Fin n)) (h : ℝ) :
    CoordinateDownset (capHalfspace I h) := by
  intro x hx y _ hyx
  exact (sum_le_sum fun i _ => hyx i).trans hx

theorem coordinateDownset_inter {n : ℕ} {E F : Set (Coordinates n)}
    (hE : CoordinateDownset E) (hF : CoordinateDownset F) : CoordinateDownset (E ∩ F) := by
  intro x hx y hy₀ hyx
  exact ⟨hE hx.1 hy₀ hyx, hF hx.2 hy₀ hyx⟩

theorem coordinateDownset_sectionSet {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) {E : Set (Coordinates n)} (hE : CoordinateDownset E)
    (hE₀ : ∀ x ∈ E, 0 ≤ x) (u : Coordinates I.card) : CoordinateDownset (sectionSet I e E u) := by
  intro x hx y hy₀ hyx
  apply hE hx ?_ (monotone_blockPoint e u hyx)
  intro i
  by_cases hi : i ∈ I
  · have h := hE₀ (blockPoint I e u x) hx i
    simpa only [blockPoint_apply_mem hi] using h
  · rw [blockPoint_apply_notMem hi]
    exact hy₀ (e ⟨i, hi⟩)

private theorem section_removed_cap {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (E : Set (Coordinates n)) (h : ℝ) (u : Coordinates I.card) :
    sectionSet I e (E \ (E ∩ capHalfspace I h)) u =
      if (∑ i, u i) ≤ h then ∅ else sectionSet I e E u := by
  ext y
  have hf : blockPoint I e u y ∈ capHalfspace I h ↔ (∑ i, u i) ≤ h := by
    change (∑ i ∈ I, blockPoint I e u y i) ≤ h ↔ _
    rw [sum_selected_blockPoint]
  by_cases hh : (∑ i, u i) ≤ h <;> simp [sectionSet, mem_sdiff, hf, hh]

private theorem sum_eq_of_dropCoordinate_eq {n : ℕ} {I : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∉ I) {x y : Coordinates (n + 1)}
    (he : dropCoordinate i x = dropCoordinate i y) : (∑ j ∈ I, x j) = ∑ j ∈ I, y j := by
  have hy : Function.update x i (y i) = y := by
    rw [update_eq_fibrePoint, he, ← update_eq_fibrePoint, Function.update_eq_self]
  apply sum_congr rfl
  intro j hj
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  simpa only [Function.update_of_ne hne] using congrArg (fun z : Coordinates (n + 1) => z j) hy

/-- Removing a cap in coordinates disjoint from `i) removes precisely the
same portion of its `i)-projection. -/
theorem dropCoordinate_image_removed_cap {n : ℕ} {I : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∉ I) (E : Set (Coordinates (n + 1))) (h : ℝ) :
    dropCoordinate i '' (E \ (E ∩ capHalfspace I h)) =
      (dropCoordinate i '' E) \ (dropCoordinate i '' (E ∩ capHalfspace I h)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ hx.1, ?_⟩
    rintro ⟨z, hz, he⟩
    apply hx.2
    refine ⟨hx.1, ?_⟩
    change (∑ j ∈ I, x j) ≤ h
    rw [← sum_eq_of_dropCoordinate_eq hi he]
    exact hz.2
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, fun hxt => hy (mem_image_of_mem _ hxt)⟩, rfl⟩

/-- Imposing a cap cannot decrease deficiency when the volume versus
projection comparison holds for the smaller simplex that contains each
removed section. -/
theorem deficiency_le_deficiency_inter_cap {n k : ℕ} {I : Finset (Fin (n + 1))}
    (e : {i : Fin (n + 1) // i ∉ I} ≃ Fin (k + 1))
    {E : Set (Coordinates (n + 1))} (hE : IsCompact E) (hDown : CoordinateDownset E)
    {r h : ℝ} (hSimplex : E ⊆ radiusSimplex (n + 1) r)
    (hsmaller : ∀ S : Set (Coordinates (k + 1)), IsCompact S → CoordinateDownset S →
      S ⊆ radiusSimplex (k + 1) (r - h) → (volume S).toReal ≤ projectionSum S) :
    (volume E).toReal - projectionSum E ≤
      (volume (E ∩ capHalfspace I h)).toReal - projectionSum (E ∩ capHalfspace I h) := by
  let F := E ∩ capHalfspace I h
  let R := E \ F
  let S := sectionSet I e R
  have hF : IsCompact F := hE.inter_right (isClosed_capHalfspace I h)
  have hFE : F ⊆ E := inter_subset_left
  have hR : MeasurableSet R := hE.measurableSet.diff hF.measurableSet
  have hSec (u : Coordinates I.card) : IsCompact (S u) ∧ CoordinateDownset (S u) := by
    by_cases hh : (∑ i, u i) ≤ h
    · have he : S u = ∅ := (section_removed_cap e E h u).trans (ite_eq_left hh)
      rw [he]
      refine ⟨isCompact_empty, ?_⟩
      intro x hx
      exact hx.elim
    · have he : S u = sectionSet I e E u := (section_removed_cap e E h u).trans (ite_eq_right hh)
      rw [he]
      exact ⟨isCompact_sectionSet e hE u, coordinateDownset_sectionSet e hDown (fun x hx => (hSimplex hx).1) u⟩
  have hcontain (u : Coordinates I.card) : S u ⊆ radiusSimplex (k + 1) (r - h) := by
    intro y hy
    have hyR : blockPoint I e u y ∈ R := hy
    have hx := hSimplex hyR.1
    refine ⟨fun j => ?_, ?_⟩
    · have hpos := hx.1 (e.symm j).val
      simpa only [blockPoint_apply_free] using hpos
    · have hcap : h < ∑ i, u i := by
        apply lt_of_not_ge
        intro hh
        apply hyR.2
        refine ⟨hyR.1, ?_⟩
        change (∑ i ∈ I, blockPoint I e u y i) ≤ h
        rwa [sum_selected_blockPoint]
      have hsum := hx.2
      rw [sum_blockPoint e u y] at hsum
      change (∑ j, y j) ≤ r - h
      linarith only [hsum, hcap]
  have hvol (u : Coordinates I.card) : volume (S u) ≤ ∑ j, volume (dropCoordinate j '' S u) := by
    have hfin (j : Fin (k + 1)) : volume (dropCoordinate j '' S u) ≠ ⊤ :=
      ((hSec u).1.image (continuous_dropCoordinate j)).measure_lt_top.ne
    apply (ENNReal.toReal_le_toReal (hSec u).1.measure_lt_top.ne
      (ENNReal.sum_ne_top.2 (fun j _ => hfin j))).1
    rw [ENNReal.toReal_sum (fun j _ => hfin j)]
    exact hsmaller _ (hSec u).1 (hSec u).2 (hcontain u)
  have hπ (i : Fin (n + 1)) (hi : i ∉ I) : MeasurableSet (dropCoordinate i '' R) := by
    change MeasurableSet (dropCoordinate i '' (E \ (E ∩ capHalfspace I h)))
    rw [dropCoordinate_image_removed_cap hi]
    exact (hE.image (continuous_dropCoordinate i)).measurableSet.diff
      (hF.image (continuous_dropCoordinate i)).measurableSet
  have hproj (j : Fin (k + 1)) := volume_projection_sections e j (hπ _ (e.symm j).property)
  have hbound : volume R ≤ ∑ j : Fin (k + 1), volume (dropCoordinate (e.symm j).val '' R) := calc
    volume R = ∫⁻ u, volume (S u) := (volume_sections e hR).2
    _ ≤ ∫⁻ u, ∑ j : Fin (k + 1), volume (dropCoordinate j '' S u) := lintegral_mono hvol
    _ = _ := by
      rw [lintegral_finsetSum Finset.univ (fun j _ => (hproj j).1)]
      exact sum_congr rfl (fun j _ => (hproj j).2.symm)
  have hd (i : Fin (n + 1)) (hi : i ∉ I) :
      (volume (dropCoordinate i '' R)).toReal =
        (volume (dropCoordinate i '' E)).toReal - (volume (dropCoordinate i '' F)).toReal := by
    change (volume (dropCoordinate i '' (E \ (E ∩ capHalfspace I h)))).toReal = _
    rw [dropCoordinate_image_removed_cap hi]
    exact measureReal_sdiff (image_mono hFE) (hF.image (continuous_dropCoordinate i)).measurableSet
      (hE.image (continuous_dropCoordinate i)).measure_lt_top.ne
  have hfin (j : Fin (k + 1)) : volume (dropCoordinate (e.symm j).val '' R) ≠ ⊤ :=
    measure_ne_top_of_subset (image_mono sdiff_subset)
      (hE.image (continuous_dropCoordinate _)).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => hfin j)) hbound
  rw [ENNReal.toReal_sum (fun j _ => hfin j),
    sum_free_indices e (fun i => (volume (dropCoordinate i '' R)).toReal)] at hreal
  have hcut : (volume R).toReal ≤ projectionSum E - projectionSum F := calc
    (volume R).toReal ≤ ∑ i ∈ Iᶜ, (volume (dropCoordinate i '' R)).toReal := hreal
    _ = ∑ i ∈ Iᶜ, ((volume (dropCoordinate i '' E)).toReal - (volume (dropCoordinate i '' F)).toReal) :=
      sum_congr rfl fun i hi => hd i (mem_compl.1 hi)
    _ ≤ _ := by
      unfold projectionSum
      rw [← sum_sub_distrib]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      exact sub_nonneg.2 (measureReal_mono (image_mono hFE)
        (hE.image (continuous_dropCoordinate i)).measure_lt_top.ne)
  have hvR : (volume R).toReal = (volume E).toReal - (volume F).toReal :=
    measureReal_sdiff hFE hF.measurableSet hE.measure_lt_top.ne
  change _ ≤ (volume F).toReal - projectionSum F
  linarith only [hcut, hvR]

end

end SJA
