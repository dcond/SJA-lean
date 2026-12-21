module

public import SJA.OrdinaryBounds
public import SJA.TrialVolumeRecurrence

@[expose] public section

open Set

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

/-- The first five velocities, with no completeness assumption on the prefix. -/
theorem Path.first_five_velocities {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ}
    (p : Path a T) (ha : Calibrated a) (ha' : StrictlySorted a) (hn : n + 1 ≤ 5)
    (hnonneg : ∀ i, 1 ≤ i → i < n + 1 → ∀ t ∈ Icc 0 T, 0 ≤ p.loss i t) :
    ∀ t ∈ Icc 0 T, rowScale a (n + 1) ≤ p.velocity (n + 1) t ∧
      p.loss (n + 1) t ≤ rowOffset a (n + 1) ∧
      rowIntegratedOffset (p.loss (n + 1)) t ≤ rowOffset a (n + 1) * t^2 := by
  obtain ⟨r, hs⟩ := calibrated_ordinary_of_bounds calibratedIncrementBound calibratedTotalBound
    n a ha.first_eq_one ha'.2 ha
  have hloss := p.small_rows_loss_le_of_ordinary ha ha' r hs (Nat.succ_pos n) le_rfl hn hnonneg
  intro t ht
  refine ⟨?_, hloss t ht, rowIntegratedOffset_le_const_sq ht.1
    ((p.loss_continuousOn le_rfl).mono (Icc_subset_Icc_right ht.2))
    (fun x hx => hloss x ⟨hx.1, hx.2.trans ht.2⟩)⟩
  rw [p.velocity_eq_loss le_rfl]
  exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.2 (hloss t ht)))

/-- Proposition `prop:velocity` on geometric paths, with the ordinary
bounds supplied by the calibrated list. -/
theorem Path.contact_inequalities {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hn : 1 ≤ n)
    (p : Path a T) (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hcompat : ∀ t ∈ Set.Icc (0 : ℝ) T, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) :
    (0 < p.loss (n + 1) 0 ∧ p.loss (n + 1) 0 < beta 0) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) T,
        (∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ p.loss (n + 1) x ∧ p.loss (n + 1) x ≤ beta x) →
        (p.loss (n + 1) t = 0 → deriv (p.velocity (n + 1)) t < rowOffset a (n + 1)) ∧
        (p.loss (n + 1) t = beta t →
          rowOffset a (n + 1) - beta t - t * (11 / (5 - 3 * t)^2) < deriv (p.velocity (n + 1)) t) := by
  obtain ⟨r, hs⟩ := calibrated_ordinary_of_bounds calibratedIncrementBound calibratedTotalBound
    n a ha.first_eq_one ha'.2 ha
  have hc := (p.contacts_and_loss_bounds_of_completed_prefix r hs ha ha' hn q hcompat hbound hshift).1
  simpa only [OrdinaryRows.d, hs, rowOffset] using hc

/-- Theorem 1.2 for the bodies and coordinate projections measured by
product Lebesgue measure. -/
theorem strict_corners : StrictCorners :=
  strictCorners_of_calibrated_total calibratedTotalBound

end

end SJA
