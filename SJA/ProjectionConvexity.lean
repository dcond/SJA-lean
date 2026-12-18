module

public import SJA.ProjectionInfimum
public import SJA.CalibratedExistence
public import SJA.GapConstant
import Mathlib.Tactic

public section

open MeasureTheory Set

namespace SJA

/-- The ratio infimum in every positive dimension is attained. -/
theorem H_isLeast (n : ℕ) : IsLeast (projectionRatios n) (H (n + 1)) := by
  obtain ⟨a, _, ha⟩ := exists_strict_calibrated n
  rw [ha.H_eq_total]
  exact ha.isLeast_projectionRatios

/-- A minimizing downset and the corresponding sharp inequality. -/
theorem H_minimum (n : ℕ) :
    (∃ E : Set (Coordinates (n + 1)), AdmissibleDownset E ∧
      projectionSum E / (volume E).toReal = H (n + 1)) ∧
    (∀ E : Set (Coordinates (n + 1)), AdmissibleDownset E →
      H (n + 1) ≤ projectionSum E / (volume E).toReal) :=
  ⟨(H_isLeast n).1, fun E hE => (H_isLeast n).2 ⟨E, hE, rfl⟩⟩

@[simp] theorem H_one : H 1 = 1 := by
  obtain ⟨a, _, ha⟩ := exists_strict_calibrated 0
  rw [ha.H_eq_total, partialSum_top, Fin.sum_univ_one, ha.first_eq_one]

theorem H_two : H 2 = 2 + Real.sqrt 2 := by
  obtain ⟨a, _, ha⟩ := exists_strict_calibrated 1
  exact ha.H_eq_total.trans (partialSum_two_of_calibrated ha ha.first_eq_one le_rfl)

/-- Projection infima of consecutive dimensions differ by the last entry
of any calibrated list of the larger dimension. -/
theorem Calibrated.H_sub_H {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    H (n + 1) - H n = a (Fin.last n) := by
  rw [ha.H_eq_total, ha.H_eq_partialSum (Nat.le_succ n)]
  have h := partialSum_add_entry a (Fin.last n)
  rw [Fin.val_last] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

/-- Uniform separation of consecutive increments, starting with H 1 - H 0.
Apply the strict continuation theorem once to a list of length n + 1. -/
theorem H_increment_gap (n : ℕ) :
    (27 : ℝ) / 100 < (H (n + 2) - H (n + 1)) - (H (n + 1) - H n) := by
  obtain ⟨a, hm, ha⟩ := exists_strict_calibrated n
  obtain ⟨c, _, hc, hgap⟩ := strict_calibrated_step hm ha
  rw [hc.H_sub_H, ha.H_sub_H, Fin.snoc_last]
  exact hgap

/-- Quantitative discrete strict convexity for the geometric infimum. -/
theorem H_second_difference_gt (n : ℕ) (hn : 1 ≤ n) :
    (27 : ℝ) / 100 < H (n + 1) - 2 * H n + H (n - 1) := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [Nat.succ_sub_one]
    linarith only [H_increment_gap k]

/-- The bound from the integrated velocity argument, with its strict positivity. -/
theorem H_integrated_gap (n : ℕ) (hn : 1 ≤ n) :
    0 < (5 : ℝ) / 2 - 9 / 4 * Real.log 3 ∧
      (5 : ℝ) / 2 - 9 / 4 * Real.log 3 < H (n + 1) - 2 * H n + H (n - 1) :=
  ⟨integratedGap_bounds.1, integratedGap_bounds.2.trans (H_second_difference_gt n hn)⟩

/-- Strict convexity of the downset projection infima in the dimension. -/
theorem H_strict_convexity (n : ℕ) (hn : 1 ≤ n) :
    0 < H (n + 1) - 2 * H n + H (n - 1) :=
  lt_trans (by norm_num : (0 : ℝ) < 27 / 100) (H_second_difference_gt n hn)

end SJA
