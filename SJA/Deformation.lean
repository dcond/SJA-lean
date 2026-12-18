module

public import SJA.Slices
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

def fromPartialSums (n : ℕ) (B : ℕ → ℝ) : Coordinates n := fun i => B (i.val + 1) - B i.val

theorem partialSum_fromPartialSums {n j : ℕ} (B : ℕ → ℝ) (hj : j ≤ n) :
    partialSum (fromPartialSums n B) j = B j - B 0 := by
  change (∑ i : Fin n, if i.val < j then B (i.val + 1) - B i.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j then B (i + 1) - B i else 0),
    ← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (· < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_range_sub]

theorem partialSum_append_prefix {n j : ℕ} (a : Coordinates n) (c : ℝ) (hj : j ≤ n) :
    partialSum (Fin.snoc a c) j = partialSum a j := by
  unfold partialSum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, ite_eq_right (not_lt_of_ge hj), add_zero]

def deformationSums (A B : ℕ → ℝ) (y : ℝ) (j : ℕ) : ℝ := max (A j) (B j - y)

/-- Where the two branches of (4.2) apply, including their common endpoints. -/
theorem deformationSums_eq_of_interval {A B : ℕ → ℝ} {n j : ℕ} {y : ℝ}
    (hL : MonotoneOn (fun k => B k - A k) (Iic n)) (hj : 0 < j) (hjn : j ≤ n)
    (hlo : B (j - 1) - A (j - 1) ≤ y) (hhi : y ≤ B j - A j) {l : ℕ} (hl : l ≤ n) :
    deformationSums A B y l = if l < j then A l else B l - y := by
  unfold deformationSums
  by_cases h : l < j
  · rw [ite_eq_left h]
    apply max_eq_left
    have hLl := hL (show l ∈ Iic n from hl) (show j - 1 ∈ Iic n from (Nat.sub_le j 1).trans hjn)
      (by omega)
    linarith
  · rw [ite_eq_right h]
    apply max_eq_right
    have hLl := hL (show j ∈ Iic n from hjn) (show l ∈ Iic n from hl) (by omega)
    linarith

theorem deformation_increments {A B : ℕ → ℝ} {n j k : ℕ} {y : ℝ}
    (hL : MonotoneOn (fun l => B l - A l) (Iic n)) (hj : 0 < j) (hjn : j ≤ n) (hk : k < n)
    (hlo : B (j - 1) - A (j - 1) ≤ y) (hhi : y ≤ B j - A j) :
    deformationSums A B y (k + 1) - deformationSums A B y k =
      if k + 1 < j then A (k + 1) - A k
      else if k + 1 = j then B (k + 1) - y - A k else B (k + 1) - B k := by
  rw [deformationSums_eq_of_interval hL hj hjn hlo hhi (show k + 1 ≤ n by omega),
    deformationSums_eq_of_interval hL hj hjn hlo hhi hk.le]
  by_cases h : k + 1 < j
  · simp only [ite_eq_left h, ite_eq_left (by omega : k < j)]
  · by_cases he : k + 1 = j
    · simp only [ite_eq_right h, ite_eq_left he, ite_eq_left (by omega : k < j)]
    · simp only [ite_eq_right h, ite_eq_right he, ite_eq_right (by omega : ¬ k < j)]
      ring

private theorem mem_slice_append_iff_shifted {n : ℕ} (a : Coordinates n) (c : ℝ) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, B j = partialSum (Fin.snoc a c) (j + 1) - 1)
    (i : Fin (n + 1)) (η : ℝ) (x : Coordinates n) :
    x ∈ sliceK (Fin.snoc a c) i η ↔ 0 ≤ η ∧ (∀ j, 0 ≤ x j) ∧
      ∀ J : Finset (Fin n),
        ((∑ j ∈ J, x j) ≤ B n - B (n - J.card)) ∧
        (η + (∑ j ∈ J, x j) ≤ B n + 1 - partialSum a (n - J.card)) := by
  rw [mem_sliceK_iff]
  have htop : partialSum (Fin.snoc a c) (n + 1) = B n + 1 := by linarith [hB n le_rfl]
  have htail (J : Finset (Fin n)) :
      partialSum (Fin.snoc a c) (n + 1 - J.card) = B (n - J.card) + 1 := by
    have hj : J.card ≤ n := by simpa using Finset.card_le_univ J
    rw [show n + 1 - J.card = (n - J.card) + 1 by omega]
    linarith [hB (n - J.card) (Nat.sub_le _ _)]
  have hprefix (J : Finset (Fin n)) : partialSum (Fin.snoc a c) (n - J.card) =
      partialSum a (n - J.card) := partialSum_append_prefix a c (Nat.sub_le _ _)
  simp only [htop, htail, hprefix, add_sub_add_right_eq_sub]

/-- The cylinder in Lemma 4.2, at height between zero and one. -/
theorem slice_append_eq_cylinder {n : ℕ} (a : Coordinates n) (c : ℝ) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, B j = partialSum (Fin.snoc a c) (j + 1) - 1)
    (hBA : ∀ j ≤ n, partialSum a j ≤ B j) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1)) :
    sliceK (Fin.snoc a c) i η = K (fromPartialSums n B) := by
  ext x
  rw [mem_slice_append_iff_shifted a c B hB i η x]
  have hcap (J : Finset (Fin n)) : partialSum (fromPartialSums n B) n -
      partialSum (fromPartialSums n B) (n - J.card) = B n - B (n - J.card) := by
    rw [partialSum_fromPartialSums B le_rfl, partialSum_fromPartialSums B (Nat.sub_le _ _)]
    ring
  constructor
  · intro h
    refine ⟨h.2.1, fun J => ?_⟩
    rw [hcap J]
    exact (h.2.2 J).1
  · intro h
    refine ⟨hη.1, h.1, fun J => ?_⟩
    have hJ := h.2 J
    rw [hcap J] at hJ
    exact ⟨hJ, by linarith [hη.2, hBA (n - J.card) (Nat.sub_le _ _)]⟩

/-- The shrinking sections in Lemma 4.2, at height `1+y`. -/
theorem slice_append_eq_deformation {n : ℕ} (a : Coordinates n) (c : ℝ) (B : ℕ → ℝ)
    (hB : ∀ j ≤ n, B j = partialSum (Fin.snoc a c) (j + 1) - 1) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ B n - partialSum a n) (i : Fin (n + 1)) :
    sliceK (Fin.snoc a c) i (1 + y) = K (fromPartialSums n (deformationSums (partialSum a) B y)) := by
  let C := deformationSums (partialSum a) B y
  have hCn : C n = B n - y := by
    exact max_eq_right (by linarith)
  ext x
  rw [mem_slice_append_iff_shifted a c B hB i (1 + y) x]
  change (0 ≤ 1 + y ∧ (∀ j, 0 ≤ x j) ∧ _) ↔ x ∈ K (fromPartialSums n C)
  have hbound (J : Finset (Fin n)) :
      ((∑ j ∈ J, x j) ≤ B n - B (n - J.card)) ∧
      (1 + y + (∑ j ∈ J, x j) ≤ B n + 1 - partialSum a (n - J.card)) ↔
      (∑ j ∈ J, x j) ≤ partialSum (fromPartialSums n C) n -
        partialSum (fromPartialSums n C) (n - J.card) := by
    have hindex_le : n - J.card ≤ n := Nat.sub_le _ _
    rw [partialSum_fromPartialSums C le_rfl, partialSum_fromPartialSums C hindex_le, hCn]
    change _ ↔ (∑ j ∈ J, x j) ≤ (B n - y - C 0) -
      (max (partialSum a (n - J.card)) (B (n - J.card) - y) - C 0)
    rw [sub_sub_sub_cancel_right]
    by_cases hmax : partialSum a (n - J.card) ≤ B (n - J.card) - y
    · rw [max_eq_right hmax]
      constructor
      · rintro ⟨hJ, _⟩
        linarith
      · intro hJ
        exact ⟨by linarith, by linarith⟩
    · have hrev := le_of_not_ge hmax
      rw [max_eq_left hrev]
      constructor
      · rintro ⟨_, hJ⟩
        linarith
      · intro hJ
        exact ⟨by linarith, by linarith⟩
  constructor
  · intro h
    exact ⟨h.2.1, fun J => (hbound J).1 (h.2.2 J)⟩
  · intro h
    exact ⟨by linarith, h.1, fun J => (hbound J).2 (h.2 J)⟩

end SJA
