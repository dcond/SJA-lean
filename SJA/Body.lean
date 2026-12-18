module

public import SJA.Statement
public import Mathlib.Analysis.Convex.Basic

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SJA

theorem isClosed_K {n : ℕ} (a : Coordinates n) : IsClosed (K a) := by
  have hK : K a = (⋂ i : Fin n, {x : Coordinates n | 0 ≤ x i}) ∩
      ⋂ I : Finset (Fin n), {x : Coordinates n | (∑ i ∈ I, x i) ≤
        partialSum a n - partialSum a (n - I.card)} := by
    ext x
    simp [K]
  rw [hK]
  refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
  exact isClosed_iInter fun I =>
    isClosed_le (continuous_finsetSum I fun i _ => continuous_apply i) continuous_const

theorem K_subset_box {n : ℕ} (a : Coordinates n) : K a ⊆
    Icc 0 (fun _ : Fin n => partialSum a n - partialSum a (n - 1)) := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  simpa using hx.2 {i}

theorem isCompact_K {n : ℕ} (a : Coordinates n) : IsCompact (K a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_K a) (K_subset_box a)

theorem volume_K_lt_top {n : ℕ} (a : Coordinates n) : volume (K a) < ∞ :=
  (isCompact_K a).measure_lt_top

theorem continuous_dropCoordinate {n : ℕ} (i : Fin (n + 1)) :
    Continuous (dropCoordinate i) :=
  continuous_pi fun j => continuous_apply (i.succAbove j)

theorem isCompact_dropCoordinate_image_K {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    IsCompact (dropCoordinate i '' K a) :=
  (isCompact_K a).image (continuous_dropCoordinate i)

theorem volume_dropCoordinate_image_K_lt_top {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    volume (dropCoordinate i '' K a) < ∞ :=
  (isCompact_dropCoordinate_image_K a i).measure_lt_top

theorem mem_K_of_coordinate_le {n : ℕ} {a x y : Coordinates n}
    (hx : x ∈ K a) (hy0 : 0 ≤ y) (hyx : y ≤ x) : y ∈ K a := by
  refine ⟨hy0, fun I => ?_⟩
  exact (Finset.sum_le_sum fun i _ => hyx i).trans (hx.2 I)

theorem convex_K {n : ℕ} (a : Coordinates n) : Convex ℝ (K a) := by
  intro x hx y hy u v hu hv huv
  refine ⟨fun i => add_nonneg (mul_nonneg hu (hx.1 i)) (mul_nonneg hv (hy.1 i)),
    fun J => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  let C := partialSum a n - partialSum a (n - J.card)
  change u * (∑ j ∈ J, x j) + v * (∑ j ∈ J, y j) ≤ C
  calc
    _ ≤ u * C + v * C :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 J) hu) (mul_le_mul_of_nonneg_left (hy.2 J) hv)
    _ = C := by rw [← add_mul, huv, one_mul]

end SJA
