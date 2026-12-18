module

public import SJA.Auction.TopFaces
import SJA.BlockSections
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

private theorem volume_eq_zero_of_update_unique {m : ℕ} {A : Set (Coordinates m)}
    (hA : MeasurableSet A) (i : Fin m)
    (h : ∀ (x : Coordinates m) (s t : ℝ), Function.update x i s ∈ A → Function.update x i t ∈ A → s = t) :
    volume A = 0 := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    let B := e ⁻¹' A
    have hB : MeasurableSet B := e.measurable hA
    have he : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    rw [← he.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm hB]
    have hs (y : Coordinates n) : (fun t : ℝ => (t, y)) ⁻¹' B = (fun t => fibrePoint i y t) ⁻¹' A := rfl
    simp_rw [hs]
    have hz (y : Coordinates n) : volume ((fun t => fibrePoint i y t) ⁻¹' A) = 0 := by
      let T := (fun t => fibrePoint i y t) ⁻¹' A
      have hsub : T.Subsingleton := by
        intro s hs t ht
        apply h (fibrePoint i y 0)
        · rwa [update_eq_fibrePoint, dropCoordinate_fibrePoint]
        · rwa [update_eq_fibrePoint, dropCoordinate_fibrePoint]
      rcases Set.eq_empty_or_nonempty T with he | ⟨t, ht⟩
      · change volume T = 0
        rw [he, measure_empty]
      · exact measure_mono_null (fun s hs => Set.mem_singleton_iff.2 (hsub hs ht)) (measure_singleton t)
    simp_rw [hz, lintegral_zero]

theorem volume_eq_zero_of_fixed_coordinate {m : ℕ} {A : Set (Coordinates m)}
    (hA : MeasurableSet A) (i : Fin m) (v : ℝ) (h : ∀ x ∈ A, x i = v) : volume A = 0 := by
  apply volume_eq_zero_of_update_unique hA i
  intro x s t hs ht
  simpa only [Function.update_self] using (h _ hs).trans (h _ ht).symm

private def bundleTie {m : ℕ} (p : ℕ → ℝ) (I J : Finset (Fin m)) : Set (Coordinates m) :=
  {x | bundleUtility p x I = bundleUtility p x J}

private theorem isClosed_bundleTie {m : ℕ} (p : ℕ → ℝ) (I J : Finset (Fin m)) :
    IsClosed (bundleTie p I J) := isClosed_eq (continuous_bundleUtility p I) (continuous_bundleUtility p J)

private theorem distinguishing_coordinate {m : ℕ} {I J : Finset (Fin m)} (hne : I ≠ J) :
    ∃ i, (i ∈ I ∧ i ∉ J) ∨ (i ∈ J ∧ i ∉ I) := by
  by_contra! h
  apply hne
  ext i
  exact ⟨(h i).1, (h i).2⟩

private theorem bundleTie_update_unique {m : ℕ} {p : ℕ → ℝ} {I J : Finset (Fin m)} {i : Fin m}
    (h : (i ∈ I ∧ i ∉ J) ∨ (i ∈ J ∧ i ∉ I)) {x : Coordinates m} {s t : ℝ}
    (hs : Function.update x i s ∈ bundleTie p I J) (ht : Function.update x i t ∈ bundleTie p I J) : s = t := by
  change bundleUtility p (Function.update x i s) I = bundleUtility p (Function.update x i s) J at hs
  change bundleUtility p (Function.update x i t) I = bundleUtility p (Function.update x i t) J at ht
  simp only [bundleUtility_update] at hs ht
  rcases h with ⟨hI, hJ⟩ | ⟨hJ, hI⟩
  · simp only [ite_eq_left hI, ite_eq_right hJ, add_zero] at hs ht
    linarith only [hs, ht]
  · simp only [ite_eq_right hI, ite_eq_left hJ, add_zero] at hs ht
    linarith only [hs, ht]

theorem volume_bundleCell_inter {m : ℕ} (p : ℕ → ℝ) {I J : Finset (Fin m)} (hne : I ≠ J) :
    volume (bundleCell p I ∩ bundleCell p J) = 0 := by
  obtain ⟨i, hi⟩ := distinguishing_coordinate hne
  have hz := volume_eq_zero_of_update_unique (isClosed_bundleTie p I J).measurableSet i
    (fun _ _ _ => bundleTie_update_unique hi)
  exact measure_mono_null (fun x hx => le_antisymm (hx.2.2 I) (hx.1.2 J)) hz

private theorem fibrePoint_update_other {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n) (s : ℝ)
    (j : Fin n) (t : ℝ) : fibrePoint i (Function.update y j t) s =
      Function.update (fibrePoint i y s) (i.succAbove j) t := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  constructor
  · rw [fibrePoint_apply_same, Function.update_of_ne (Fin.succAbove_ne i j).symm, fibrePoint_apply_same]
  · intro k
    rw [fibrePoint_apply_succAbove]
    rcases eq_or_ne k j with rfl | hk
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne (fun h => hk (Fin.succAbove_right_injective h)),
        fibrePoint_apply_succAbove]

theorem volume_topFace_projections_inter {n : ℕ} (p : ℕ → ℝ) {I J : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hiI : i ∈ I) (hiJ : i ∈ J) (hne : I ≠ J) :
    volume (dropCoordinate i '' bundleCell p I ∩ dropCoordinate i '' bundleCell p J) = 0 := by
  obtain ⟨k, hk⟩ := distinguishing_coordinate hne
  have hki : k ≠ i := by
    rintro rfl
    exact hk.elim (fun h => h.2 hiJ) (fun h => h.2 hiI)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
  let A := (fun y : Coordinates n => fibrePoint i y 1) ⁻¹' bundleTie p I J
  have hA : MeasurableSet A := ((isClosed_bundleTie p I J).preimage
    (continuous_fibrePoint i continuous_id continuous_const)).measurableSet
  have hzero : volume A = 0 := by
    apply volume_eq_zero_of_update_unique hA j
    intro y s t hs ht
    change fibrePoint i (Function.update y j s) 1 ∈ bundleTie p I J at hs
    change fibrePoint i (Function.update y j t) 1 ∈ bundleTie p I J at ht
    rw [fibrePoint_update_other] at hs ht
    exact bundleTie_update_unique hk hs ht
  apply measure_mono_null _ hzero
  intro y hy
  have hI := (fibrePoint_top_mem_bundleCell_iff hiI y).2 hy.1
  have hJ := (fibrePoint_top_mem_bundleCell_iff hiJ y).2 hy.2
  exact le_antisymm (hJ.2 I) (hI.2 J)

private theorem coordinate_zero_of_flat_bundle_price {m : ℕ} {q : ℕ → ℝ} {J : Finset (Fin m)}
    (hq : q J.card = q m) {x : Coordinates m} (hx : x ∈ bundleCell q J) {i : Fin m} (hi : i ∉ J) :
    x i = 0 := by
  have h := hx.2 Finset.univ
  unfold bundleUtility at h
  rw [Finset.card_univ, Fintype.card_fin, hq] at h
  have hsum := Finset.sum_compl_add_sum J x
  have hle := Finset.single_le_sum (fun j _ => hx.1.1 j) (Finset.mem_compl.2 hi)
  exact le_antisymm (by linarith only [h, hsum, hle]) (hx.1.1 i)

private theorem exists_outside_coordinate {m : ℕ} {J : Finset (Fin m)} (h : J.card < m) :
    ∃ i, i ∉ J := by
  have h' : 0 < Jᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h'
  exact ⟨i, Finset.mem_compl.1 hi⟩

theorem volume_bundleCell_of_flat_price {m : ℕ} {q : ℕ → ℝ} {J : Finset (Fin m)}
    (hJ : J.card < m) (hq : q J.card = q m) : volume (bundleCell q J) = 0 := by
  obtain ⟨i, hi⟩ := exists_outside_coordinate hJ
  exact volume_eq_zero_of_fixed_coordinate (isClosed_bundleCell q J).measurableSet i 0
    (fun _ hx => coordinate_zero_of_flat_bundle_price hq hx hi)

theorem volume_projection_of_flat_price {n : ℕ} {q : ℕ → ℝ} {J : Finset (Fin (n + 1))}
    (hJ : J.card < n + 1) (hq : q J.card = q (n + 1)) {i : Fin (n + 1)} (hi : i ∈ J) :
    volume (dropCoordinate i '' bundleCell q J) = 0 := by
  obtain ⟨k, hk⟩ := exists_outside_coordinate hJ
  have hne : k ≠ i := by rintro rfl; exact hk hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
  apply volume_eq_zero_of_fixed_coordinate ((isCompact_bundleCell q J).image (continuous_dropCoordinate i)).measurableSet j 0
  rintro y ⟨x, hx, rfl⟩
  exact coordinate_zero_of_flat_bundle_price hq hx hk

end

end SJA.Auction
