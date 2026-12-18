module

public import SJA.Faces
public import SJA.LinePrices
import Mathlib.Tactic

@[expose] public section

open Finset Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- Combine the coordinates on a subset with a separately indexed block on
its complement. -/
def blockPoint {n k : ℕ} (I : Finset (Fin n)) (e : {i : Fin n // i ∉ I} ≃ Fin k)
    (x : Coordinates I.card) (y : Coordinates k) : Coordinates n := by
  classical
  exact fun i => if h : i ∈ I then x ((I.orderIsoOfFin rfl).symm ⟨i, h⟩) else y (e ⟨i, h⟩)

theorem blockPoint_apply_mem {n k : ℕ} {I : Finset (Fin n)} {e : {i : Fin n // i ∉ I} ≃ Fin k}
    {i : Fin n} (hi : i ∈ I) (x : Coordinates I.card) (y : Coordinates k) :
    blockPoint I e x y i = x ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
  simp [blockPoint, hi]

theorem blockPoint_apply_notMem {n k : ℕ} {I : Finset (Fin n)} {e : {i : Fin n // i ∉ I} ≃ Fin k}
    {i : Fin n} (hi : i ∉ I) (x : Coordinates I.card) (y : Coordinates k) :
    blockPoint I e x y i = y (e ⟨i, hi⟩) := by
  simp [blockPoint, hi]

@[simp] theorem blockPoint_apply_selected {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) (j : Fin I.card) :
    blockPoint I e x y ((I.orderIsoOfFin rfl) j).val = x j := by
  rw [blockPoint_apply_mem ((I.orderIsoOfFin rfl) j).property]
  exact congrArg x ((I.orderIsoOfFin rfl).symm_apply_apply j)

@[simp] theorem blockPoint_apply_free {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) (j : Fin k) :
    blockPoint I e x y (e.symm j).val = y j := by
  rw [blockPoint_apply_notMem (e.symm j).property]
  exact congrArg y (e.apply_symm_apply j)

theorem continuous_blockPoint {X : Type*} [TopologicalSpace X] {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) {x : X → Coordinates I.card} {y : X → Coordinates k}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => blockPoint I e (x z) (y z)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ I
  · simp only [blockPoint_apply_mem hi]
    exact (continuous_apply _).comp hx
  · simp only [blockPoint_apply_notMem hi]
    exact (continuous_apply _).comp hy

theorem monotone_blockPoint {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) :
    Monotone (blockPoint I e x) := by
  intro y z hyz i
  by_cases hi : i ∈ I
  · simp only [blockPoint_apply_mem hi, le_refl]
  · simpa only [blockPoint_apply_notMem hi] using hyz (e ⟨i, hi⟩)

theorem blockPoint_convexCombination {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y z : Coordinates k)
    {u v : ℝ} (huv : u + v = 1) :
    blockPoint I e x (u • y + v • z) = u • blockPoint I e x y + v • blockPoint I e x z := by
  funext i
  by_cases hi : i ∈ I
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockPoint_apply_mem hi, ← add_mul, huv, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, blockPoint_apply_notMem hi]

theorem blockPoint_update_free {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) (j : Fin k) (t : ℝ) :
    blockPoint I e x (Function.update y j t) = Function.update (blockPoint I e x y) (e.symm j).val t := by
  funext i
  by_cases h : i = (e.symm j).val
  · subst i
    simp
  · rw [Function.update_of_ne h]
    by_cases hi : i ∈ I
    · simp only [blockPoint_apply_mem hi]
    · have he : e ⟨i, hi⟩ ≠ j := by
        intro hj
        exact h (congrArg Subtype.val ((e.eq_symm_apply).2 hj))
      simp only [blockPoint_apply_notMem hi, Function.update_of_ne he]

@[simp] theorem blockCoordinatesEquiv_blockPoint {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) :
    blockCoordinatesEquiv I e (blockPoint I e x y) = (x, y) := by
  rw [blockCoordinatesEquiv_apply]
  apply Prod.ext <;> funext j
  · exact blockPoint_apply_selected I e x y j
  · exact blockPoint_apply_free I e x y j

@[simp] theorem faceCoordinates_blockPoint {n : ℕ} (I : Finset (Fin n)) (x : Coordinates I.card)
    (y : Coordinates (n - I.card)) :
    faceCoordinates I (blockPoint I (complementIndexEquiv I) x y) = (x, y) := by
  rw [← faceCoordinatesEquiv_apply]
  exact blockCoordinatesEquiv_blockPoint I (complementIndexEquiv I) x y

theorem blockPoint_eq_symm_blockCoordinatesEquiv {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) :
    blockPoint I e x y = (blockCoordinatesEquiv I e).symm (x, y) := by
  apply (blockCoordinatesEquiv I e).injective
  rw [MeasurableEquiv.apply_symm_apply, blockCoordinatesEquiv_blockPoint]

theorem update_eq_fibrePoint {n : ℕ} (x : Coordinates (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    Function.update x i t = fibrePoint i (dropCoordinate i x) t := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  refine ⟨?_, fun k => ?_⟩
  · rw [Function.update_self]
    exact (@Fin.insertNth_apply_same n (fun _ => ℝ) i t (dropCoordinate i x)).symm
  · rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
    exact (@Fin.insertNth_apply_succAbove n (fun _ => ℝ) i t (dropCoordinate i x) k).symm

theorem blockPoint_fibrePoint {n k : ℕ} {I : Finset (Fin (n + 1))}
    (e : {i : Fin (n + 1) // i ∉ I} ≃ Fin (k + 1)) (x : Coordinates I.card)
    (z : Coordinates k) (j : Fin (k + 1)) (t : ℝ) :
    blockPoint I e x (fibrePoint j z t) =
      fibrePoint (e.symm j).val (dropCoordinate (e.symm j).val (blockPoint I e x (fibrePoint j z 0))) t := by
  rw [← update_eq_fibrePoint, ← blockPoint_update_free, update_eq_fibrePoint,
    dropCoordinate_fibrePoint]

theorem mem_dropCoordinate_image_iff_exists_update {n : ℕ} {E : Set (Coordinates (n + 1))}
    (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    dropCoordinate i x ∈ dropCoordinate i '' E ↔ ∃ t : ℝ, Function.update x i t ∈ E := by
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨z i, ?_⟩
    rw [update_eq_fibrePoint, ← he, ← update_eq_fibrePoint, Function.update_eq_self]
    exact hz
  · rintro ⟨t, ht⟩
    refine ⟨_, ht, ?_⟩
    rw [update_eq_fibrePoint, dropCoordinate_fibrePoint]

theorem sum_free_indices {n k : ℕ} {I : Finset (Fin n)} (e : {i : Fin n // i ∉ I} ≃ Fin k)
    (F : Fin n → ℝ) : (∑ j : Fin k, F (e.symm j).val) = ∑ i ∈ Iᶜ, F i := by
  rw [Equiv.sum_comp e.symm (fun i => F i.val)]
  exact (Finset.sum_subtype Iᶜ (fun _ => mem_compl) F).symm

theorem sum_selected_blockPoint {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) :
    (∑ i ∈ I, blockPoint I e x y i) = ∑ i, x i := by
  rw [← sum_restrictCoordinates_univ I rfl]
  exact sum_congr rfl (fun j _ => blockPoint_apply_selected I e x y j)

theorem sum_blockPoint {n k : ℕ} {I : Finset (Fin n)}
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates I.card) (y : Coordinates k) :
    (∑ i, blockPoint I e x y i) = (∑ i, x i) + ∑ j, y j := by
  rw [← sum_compl_add_sum I, sum_selected_blockPoint e x y, add_comm]
  congr 1
  rw [← sum_free_indices e (blockPoint I e x y)]
  exact sum_congr rfl (fun j _ => blockPoint_apply_free I e x y j)

end

end SJA
