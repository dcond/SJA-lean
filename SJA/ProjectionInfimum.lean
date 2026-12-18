module

public import SJA.SimplexScaling
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace SJA

noncomputable section

/-- The competitors in the projection problem. Compactness makes the
Lebesgue measure finite, so positivity can be tested on its real value. -/
def AdmissibleDownset {n : ℕ} (E : Set (Coordinates n)) : Prop :=
  IsCompact E ∧ CoordinateDownset E ∧ E ⊆ radiusSimplex n 1 ∧ 0 < (volume E).toReal

/-- All attainable projection-to-volume ratios in dimension n + 1.
The competitors need not be convex or invariant under permutations. -/
def projectionRatios (n : ℕ) : Set ℝ :=
  {r | ∃ E : Set (Coordinates (n + 1)), AdmissibleDownset E ∧
    projectionSum E / (volume E).toReal = r}

/-- The geometric infimum on the unit simplex, with the prescribed value in
dimension zero. -/
def H : ℕ → ℝ
  | 0 => 0
  | n + 1 => sInf (projectionRatios n)

@[simp] theorem H_zero : H 0 = 0 := rfl

theorem H_succ (n : ℕ) : H (n + 1) = sInf (projectionRatios n) := rfl

/-- Every competitor has ratio at least the calibrated total. -/
theorem Calibrated.total_le_ratio {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    {E : Set (Coordinates (n + 1))} (hE : AdmissibleDownset E) :
    partialSum a (n + 1) ≤ projectionSum E / (volume E).toReal := by
  obtain ⟨hc, hd, hs, hv⟩ := hE
  have h := scaled_simplex_volume_le_projections ha zero_lt_one hc hd hs
  rw [one_div, inv_mul_eq_div] at h
  rw [le_div_iff₀ hv, mul_comm]
  exact (le_div_iff₀ ha.total_pos).1 h

/-- Scaling the whole calibrated body to unit radius attains that bound. -/
theorem Calibrated.scaled_minimizer {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) :
    let E := (partialSum a (n + 1))⁻¹ • K a
    AdmissibleDownset E ∧ projectionSum E / (volume E).toReal = partialSum a (n + 1) := by
  let A := partialSum a (n + 1)
  have hA : 0 < A := ha.total_pos
  have hi : 0 < A⁻¹ := inv_pos.mpr hA
  have hv : 0 < V a := by
    apply V_pos_of_uniform_lower_bound zero_lt_one
    intro i
    rw [← ha.first_eq_one]
    exact ha.1.2 (Fin.zero_le i)
  have hsub : A⁻¹ • K a ⊆ radiusSimplex (n + 1) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := body_subset_radiusSimplex a hx
    refine ⟨fun i => mul_nonneg hi.le (hx'.1 i), ?_⟩
    change (∑ i, A⁻¹ * x i) ≤ 1
    rw [← Finset.mul_sum, inv_mul_le_iff₀ hA, mul_one]
    exact hx'.2
  have hvol : (volume (A⁻¹ • K a)).toReal = (A⁻¹) ^ (n + 1) * V a :=
    volume_smul_coordinates hi.le _
  have hpos : 0 < (volume (A⁻¹ • K a)).toReal :=
    hvol.symm ▸ mul_pos (pow_pos hi _) hv
  refine ⟨⟨(isCompact_K a).image (continuous_const_smul A⁻¹),
    coordinateDownset_smul hi (coordinateDownset_K a), hsub, hpos⟩, ?_⟩
  change projectionSum (A⁻¹ • K a) / (volume (A⁻¹ • K a)).toReal = A
  rw [div_eq_iff hpos.ne', hvol, projectionSum_smul hi.le]
  change (A⁻¹) ^ n * P a = _
  rw [ha.projection_eq_volume, pow_succ]
  field_simp

/-- The infimum is a minimum over all admissible downsets. -/
theorem Calibrated.isLeast_projectionRatios {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) : IsLeast (projectionRatios n) (partialSum a (n + 1)) := by
  refine ⟨⟨_, ha.scaled_minimizer⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  exact ha.total_le_ratio hE

/-- The geometric identification also holds for the empty list. -/
theorem Calibrated.H_eq_total {n : ℕ} {a : Coordinates n} (ha : Calibrated a) :
    H n = partialSum a n := by
  cases n with
  | zero => rw [H_zero, partialSum_zero]
  | succ n => exact ha.isLeast_projectionRatios.csInf_eq

/-- A single calibrated list gives the infima in every smaller dimension. -/
theorem Calibrated.H_eq_partialSum {j n : ℕ} {a : Coordinates n} (ha : Calibrated a)
    (hj : j ≤ n) : H j = partialSum a j := by
  rw [(ha.takePrefix hj).H_eq_total, partialSum_takePrefix a hj le_rfl]

end

end SJA
