module

public import SJA.Body
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA

theorem map_succAbove_filter {n : ℕ} (i : Fin (n + 1)) (I : Finset (Fin (n + 1))) :
    (Finset.univ.filter (fun j => i.succAbove j ∈ I)).map i.succAboveEmb = I.erase i := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Finset.mem_map, i.succAbove_right_injective.eq_iff]

def sliceK {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) (t : ℝ) : Set (Coordinates n) :=
  {y | @Fin.insertNth n (fun _ => ℝ) i t y ∈ K a}

/-- The two tests on each subset of a slice come from excluding or including
the fixed coordinate in the body inequality. -/
theorem mem_sliceK_iff {n : ℕ} {a : Coordinates (n + 1)} {i : Fin (n + 1)} {t : ℝ}
    {y : Coordinates n} : y ∈ sliceK a i t ↔
    0 ≤ t ∧ (∀ j, 0 ≤ y j) ∧ ∀ J : Finset (Fin n),
      ((∑ j ∈ J, y j) ≤ partialSum a (n + 1) - partialSum a (n + 1 - J.card)) ∧
      (t + (∑ j ∈ J, y j) ≤ partialSum a (n + 1) - partialSum a (n - J.card)) := by
  let x := @Fin.insertNth n (fun _ => ℝ) i t y
  have hxᵢ : x i = t := by simp [x]
  have hxⱼ (j : Fin n) : x (i.succAbove j) = y j := by simp [x]
  have hsum (J : Finset (Fin n)) : (∑ j ∈ J.map i.succAboveEmb, x j) = ∑ j ∈ J, y j := by
    simp only [Finset.sum_map, Fin.coe_succAboveEmb, hxⱼ]
  have hnot (J : Finset (Fin n)) : i ∉ J.map i.succAboveEmb := by simp
  have hsum_i (J : Finset (Fin n)) : (∑ j ∈ insert i (J.map i.succAboveEmb), x j) =
      t + ∑ j ∈ J, y j := by
    rw [Finset.sum_insert (hnot J), hxᵢ, hsum]
  have hcard_i (J : Finset (Fin n)) : n + 1 - (insert i (J.map i.succAboveEmb)).card = n - J.card := by
    rw [Finset.card_insert_of_notMem (hnot J), Finset.card_map]
    omega
  change x ∈ K a ↔ _
  constructor
  · intro hx
    refine ⟨by simpa only [hxᵢ] using hx.1 i,
      fun j => by simpa only [hxⱼ] using hx.1 (i.succAbove j), fun J => ⟨?_, ?_⟩⟩
    · simpa only [hsum, Finset.card_map] using hx.2 (J.map i.succAboveEmb)
    · simpa only [hsum_i, hcard_i] using hx.2 (insert i (J.map i.succAboveEmb))
  · rintro ⟨ht, hy, hJ⟩
    constructor
    · intro j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
      · simpa only [hxᵢ] using ht
      · simpa only [hxⱼ] using hy k
    · intro I
      let J : Finset (Fin n) := Finset.univ.filter (fun j => i.succAbove j ∈ I)
      have hm : J.map i.succAboveEmb = I.erase i := map_succAbove_filter i I
      by_cases hi : i ∈ I
      · have he : insert i (J.map i.succAboveEmb) = I := hm ▸ Finset.insert_erase hi
        rw [← he, hsum_i, hcard_i]
        exact (hJ J).2
      · have he : J.map i.succAboveEmb = I := hm.trans (Finset.erase_eq_of_notMem hi)
        rw [← he, hsum, Finset.card_map]
        exact (hJ J).1

theorem sliceK_eq_empty_of_notMem_Icc {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1))
    {t : ℝ} (ht : t ∉ Icc 0 (partialSum a (n + 1) - partialSum a n)) : sliceK a i t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro y hy
  have hm := mem_sliceK_iff.1 hy
  exact ht ⟨hm.1, by simpa using (hm.2.2 ∅).2⟩

/-- Fubini in any coordinate, with the slice volumes taken in the surviving
coordinate space. -/
theorem volume_K_slice_integral_data {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    (V a = ∫ t : ℝ, (volume (sliceK a i t)).toReal) ∧
      Integrable (fun t : ℝ => (volume (sliceK a i t)).toReal) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  let E : Set (ℝ × Coordinates n) := {z | z.2 ∈ sliceK a i z.1}
  have hE' : E = e.symm ⁻¹' K a := by
    ext z
    rfl
  have hE : MeasurableSet E := by
    rw [hE']
    exact e.symm.measurable (isClosed_K a).measurableSet
  have hK : e ⁻¹' E = K a := by
    rw [hE']
    ext x
    change e.symm (e x) ∈ K a ↔ x ∈ K a
    rw [e.symm_apply_apply]
  have hV : volume (K a) = (volume : Measure ℝ).prod volume E := by
    rw [← hK]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).measure_preimage
      hE.nullMeasurableSet
  have hfin (t : ℝ) : volume (Prod.mk t ⁻¹' E) < ⊤ := by
    let B : Set (Coordinates n) := Icc 0 (fun _ : Fin n => partialSum a (n + 1) - partialSum a n)
    have hsub : Prod.mk t ⁻¹' E ⊆ B := by
      intro y hy
      have hy' := K_subset_box a (show _ ∈ K a from hy)
      constructor
      · intro j
        simpa using hy'.1 (i.succAbove j)
      · intro j
        simpa using hy'.2 (i.succAbove j)
    exact (measure_mono hsub).trans_lt (isCompact_Icc.measure_lt_top (μ := volume))
  have hm : AEMeasurable (fun t => volume (Prod.mk t ⁻¹' E)) volume :=
    (measurable_measure_prodMk_left (ν := volume) hE).aemeasurable
  refine ⟨?_, ?_⟩
  · rw [V, hV, Measure.prod_apply hE,
      ← integral_toReal hm (Filter.Eventually.of_forall hfin)]
    rfl
  · apply integrable_toReal_of_lintegral_ne_top hm
    rw [← Measure.prod_apply hE, ← hV]
    exact (volume_K_lt_top a).ne

theorem volume_K_eq_integral_slice {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    V a = ∫ t : ℝ, (volume (sliceK a i t)).toReal :=
  (volume_K_slice_integral_data a i).1

end SJA
