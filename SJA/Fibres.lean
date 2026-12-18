module

public import SJA.DeformationEndpoint
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- The upper bound on a fibre height from the cap indexed by the
chosen subset of its remaining coordinates. -/
def fibreSlack {n : ℕ} (a : Coordinates (n + 1)) (J : Finset (Fin n)) : C(Coordinates n, ℝ) where
  toFun y := partialSum a (n + 1) - partialSum a (n - J.card) - ∑ j ∈ J, y j
  continuous_toFun := continuous_const.sub (continuous_finsetSum J fun j _ => continuous_apply j)

/-- The upper endpoint of a coordinate fibre above a projected point. -/
def fibreLength {n : ℕ} (a : Coordinates (n + 1)) (y : Coordinates n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun J : Finset (Fin n) => fibreSlack a J y)

theorem continuous_fibreLength {n : ℕ} (a : Coordinates (n + 1)) : Continuous (fibreLength a) := by
  have h : fibreLength a = ⇑(Finset.univ.inf' Finset.univ_nonempty (fibreSlack a)) := by
    funext y
    exact (ContinuousMap.inf'_apply Finset.univ_nonempty (fibreSlack a) y).symm
  rw [h]
  exact (Finset.univ.inf' Finset.univ_nonempty (fibreSlack a)).continuous

theorem antitone_fibreLength {n : ℕ} (a : Coordinates (n + 1)) : Antitone (fibreLength a) := by
  intro y z hyz
  unfold fibreLength
  apply Finset.le_inf'
  intro J hJ
  refine (Finset.inf'_le _ hJ).trans ?_
  exact sub_le_sub_left (Finset.sum_le_sum fun j _ => hyz j) _

theorem concaveOn_fibreLength {n : ℕ} (a : Coordinates (n + 1)) :
    ConcaveOn ℝ univ (fibreLength a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  change u * fibreLength a x + v * fibreLength a y ≤ fibreLength a (u • x + v • y)
  apply Finset.le_inf'
  intro J hJ
  have hx : fibreLength a x ≤ fibreSlack a J x := Finset.inf'_le _ hJ
  have hy : fibreLength a y ≤ fibreSlack a J y := Finset.inf'_le _ hJ
  refine (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)).trans_eq ?_
  let C := partialSum a (n + 1) - partialSum a (n - J.card)
  change u * (C - ∑ i ∈ J, x i) + v * (C - ∑ i ∈ J, y i) =
    C - ∑ i ∈ J, (u • x + v • y) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination C * huv

theorem mem_K_insertNth_iff {n : ℕ} {a : Coordinates (n + 1)} {i : Fin (n + 1)} {y : Coordinates n}
    (hy : y ∈ dropCoordinate i '' K a) (t : ℝ) :
    @Fin.insertNth n (fun _ => ℝ) i t y ∈ K a ↔ t ∈ Icc 0 (fibreLength a y) := by
  have hy' := mem_sliceK_iff.1 (dropCoordinate_image_K_eq_sliceK_zero a i ▸ hy)
  change y ∈ sliceK a i t ↔ _
  rw [mem_sliceK_iff, mem_Icc, fibreLength, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨ht, _, hJ⟩
    refine ⟨ht, fun J => ?_⟩
    change t ≤ partialSum a (n + 1) - partialSum a (n - J.card) - ∑ j ∈ J, y j
    linarith only [(hJ J).2]
  · rintro ⟨ht, hJ⟩
    refine ⟨ht, hy'.2.1, fun J => ⟨(hy'.2.2 J).1, ?_⟩⟩
    have h := hJ J
    change t ≤ partialSum a (n + 1) - partialSum a (n - J.card) - ∑ j ∈ J, y j at h
    linarith only [h]

theorem first_le_fibreLength {n : ℕ} {a : Coordinates (n + 1)} (ha : Sorted a)
    {i : Fin (n + 1)} {y : Coordinates n} (hy : y ∈ dropCoordinate i '' K a) :
    a 0 ≤ fibreLength a y := by
  have hy' := mem_sliceK_iff.1 (dropCoordinate_image_K_eq_sliceK_zero a i ▸ hy)
  unfold fibreLength
  apply Finset.le_inf'
  intro J _
  have hcard : J.card ≤ n := by simpa using Finset.card_le_univ J
  let j : Fin (n + 1) := ⟨n - J.card, by omega⟩
  have hj := partialSum_add_entry a j
  change partialSum a (n - J.card + 1) = partialSum a (n - J.card) + a j at hj
  have hcap : (∑ k ∈ J, y k) ≤ partialSum a (n + 1) - partialSum a (n + 1 - J.card) :=
    (hy'.2.2 J).1
  rw [show n + 1 - J.card = n - J.card + 1 by omega, hj] at hcap
  change a 0 ≤ partialSum a (n + 1) - partialSum a (n - J.card) - ∑ k ∈ J, y k
  linarith only [hcap, ha.2 (Fin.zero_le j)]

theorem fibreLength_le_last {n : ℕ} (a : Coordinates (n + 1)) (y : Coordinates n) :
    fibreLength a y ≤ a (Fin.last n) := by
  have h := Finset.inf'_le (s := (Finset.univ : Finset (Finset (Fin n))))
    (fun J => fibreSlack a J y) (Finset.mem_univ ∅)
  change fibreLength a y ≤ fibreSlack a ∅ y at h
  have hs : fibreSlack a ∅ y = a (Fin.last n) := by
    change partialSum a (n + 1) - partialSum a (n - (∅ : Finset (Fin n)).card) -
      (∑ j ∈ (∅ : Finset (Fin n)), y j) = a (Fin.last n)
    rw [Finset.card_empty, Nat.sub_zero, Finset.sum_empty, sub_zero]
    have he := partialSum_add_entry a (Fin.last n)
    simpa only [Fin.val_last, add_sub_cancel_left] using congrArg (fun k => k - partialSum a n) he
  exact h.trans_eq hs

end

end SJA
