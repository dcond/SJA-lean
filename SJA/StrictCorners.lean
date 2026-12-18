module

public import SJA.OrdinaryBounds
public import SJA.TrialVolumeRecurrence

@[expose] public section

namespace SJA

noncomputable section

/-- Proposition 6.2(ii), from the arithmetic trial bodies in Section 8. -/
theorem calibratedTotalBound : CalibratedTotalBound := by
  intro n a hn _ _ ha
  have hn₀ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨σ, hσ, hσ', hshift⟩ := trialShift_exists hn₀ (Real.sqrt_pos.2 hn₀)
  have hstrict := trial_recurrence_bound hn hσ hσ' hshift
    (fun _ hk => trialCoefficient_pos hk hσ.le) (trial_volume_recurrence (n + 1) hσ.le)
  have htest := trial_body_test ha hσ.le
  exact htest.trans_lt (by simpa only [Nat.add_sub_cancel] using hstrict)

/-- Theorem 1.2 for the bodies and coordinate projections measured by
product Lebesgue measure. -/
theorem strict_corners : StrictCorners :=
  strictCorners_of_calibrated_total calibratedTotalBound

end

end SJA
