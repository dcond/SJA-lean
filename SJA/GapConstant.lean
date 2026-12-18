module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SJA

noncomputable section

/-- The integrated gap is positive and strictly below the rational bound (27/100). -/
theorem integratedGap_bounds :
    0 < (5 : ℝ) / 2 - 9 / 4 * Real.log 3 ∧
      (5 : ℝ) / 2 - 9 / 4 * Real.log 3 < 27 / 100 := by
  constructor
  · linarith [Real.log_three_lt_d9]
  · linarith [Real.log_three_gt_d9]

end

end SJA
