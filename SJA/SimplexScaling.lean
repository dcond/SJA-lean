module

public import SJA.SimplexComparison
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Pointwise

namespace SJA

noncomputable section

theorem volume_smul_coordinates {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (E : Set (Coordinates n)) :
    (volume (c • E)).toReal = c ^ n * (volume E).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume hc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc _)]

theorem dropCoordinate_image_smul {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (E : Set (Coordinates (n + 1))) :
    dropCoordinate i '' (c • E) = c • (dropCoordinate i '' E) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨dropCoordinate i x, mem_image_of_mem _ hx, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, smul_mem_smul_set hx, rfl⟩

theorem projectionSum_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (E : Set (Coordinates (n + 1))) :
    projectionSum (c • E) = c ^ n * projectionSum E := by
  simp only [projectionSum, dropCoordinate_image_smul, volume_smul_coordinates hc, Finset.mul_sum]

theorem coordinateDownset_smul {n : ℕ} {E : Set (Coordinates n)} {c : ℝ}
    (hc : 0 < c) (hE : CoordinateDownset E) : CoordinateDownset (c • E) := by
  intro _ hx y hy₀ hyx
  obtain ⟨x, hx, rfl⟩ := hx
  have hy : c⁻¹ • y ∈ E := by
    apply hE hx (fun i => mul_nonneg (inv_nonneg.2 hc.le) (hy₀ i))
    intro i
    have hh : y i ≤ c * x i := hyx i
    change c⁻¹ * y i ≤ x i
    exact (inv_mul_le_iff₀ hc).2 hh
  exact ⟨c⁻¹ • y, hy, by simp [smul_smul, hc.ne']⟩

theorem Calibrated.total_pos {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    0 < partialSum a (n + 1) := by
  rw [partialSum_top]
  have hle := Finset.single_le_sum (f := a) (fun i _ => ha.1.1 i) (Finset.mem_univ 0)
  exact (by rw [ha.first_eq_one]; norm_num : 0 < a 0).trans_le hle

theorem scaled_simplex_volume_le_projections {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) {r : ℝ} (hr : 0 < r) {E : Set (Coordinates (n + 1))}
    (hE : IsCompact E) (hDown : CoordinateDownset E) (hES : E ⊆ radiusSimplex (n + 1) r) :
    (volume E).toReal ≤ (r / partialSum a (n + 1)) * projectionSum E := by
  let A := partialSum a (n + 1)
  have hA : 0 < A := ha.total_pos
  let c := A / r
  have hc : 0 < c := div_pos hA hr
  have hR : c * r = A := div_mul_cancel₀ _ hr.ne'
  have hcompact : IsCompact (c • E) := hE.image (continuous_const_smul c)
  have hsimplex : c • E ⊆ radiusSimplex (n + 1) A := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hES hx
    refine ⟨fun i => mul_nonneg hc.le (h.1 i), ?_⟩
    change (∑ i, c * x i) ≤ A
    rw [← Finset.mul_sum, ← hR]
    exact mul_le_mul_of_nonneg_left h.2 hc.le
  have h := simplex_downset_volume_le_projections ha hcompact (coordinateDownset_smul hc hDown) hsimplex
  rw [volume_smul_coordinates hc.le, projectionSum_smul hc.le, pow_succ, mul_assoc] at h
  have h' := (mul_le_mul_iff_of_pos_left (pow_pos hc n)).1 h
  apply (mul_le_mul_iff_of_pos_left hc).1
  refine h'.trans_eq ?_
  change projectionSum E = (A / r) * ((r / A) * projectionSum E)
  field_simp

end

end SJA
