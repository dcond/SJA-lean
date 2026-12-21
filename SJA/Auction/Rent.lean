module

public import SJA.Auction.Revenue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace SJA.Auction

noncomputable section

/-- Truthful rent is convex on the type cube. -/
theorem Mechanism.convexOn_utility {m : ℕ} {M : Mechanism m} (hM : M.Truthful) :
    ConvexOn ℝ (unitCube m) (extendFromCube M.utility) := by
  have hCube : Convex ℝ (unitCube m) := convex_Icc _ _
  refine ⟨hCube, ?_⟩
  intro x hx y hy a b ha hb hab
  let X : BuyerType m := ⟨x, hx⟩
  let Y : BuyerType m := ⟨y, hy⟩
  let Z : BuyerType m := ⟨a • x + b • y, hCube hx hy ha hb hab⟩
  change extendFromCube M.utility Z.val ≤
    a * extendFromCube M.utility X.val + b * extendFromCube M.utility Y.val
  simp only [extendFromCube_apply]
  have hZ : M.utility Z = a * M.reportUtility X Z + b * M.reportUtility Y Z := by
    unfold Mechanism.utility Mechanism.reportUtility
    change ((∑ i, (a * x i + b * y i) * M.allocation Z i) - M.payment Z) = _
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    change _ = a * ((∑ i, x i * M.allocation Z i) - M.payment Z) +
      b * ((∑ i, y i * M.allocation Z i) - M.payment Z)
    linear_combination M.payment Z * hab
  rw [hZ]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM X Z) ha) (mul_le_mul_of_nonneg_left (hM Y Z) hb)

/-- The coordinate slope of truthful rent lies between zero and one. -/
theorem Mechanism.utility_coordinate_slope {m : ℕ} {M : Mechanism m} (hM : M.Truthful)
    (x : BuyerType m) (i : Fin m) {h : ℝ} (hh : 0 ≤ h)
    (hy : Function.update x.val i (x.val i + h) ∈ unitCube m) :
    let y : BuyerType m := ⟨Function.update x.val i (x.val i + h), hy⟩
    0 ≤ M.utility y - M.utility x ∧ M.utility y - M.utility x ≤ h := by
  let y : BuyerType m := ⟨Function.update x.val i (x.val i + h), hy⟩
  have hxy : x.val ≤ y.val := by
    intro j
    change x.val j ≤ Function.update x.val i (x.val i + h) j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact le_add_of_nonneg_right hh
    · rw [Function.update_of_ne hj]
  obtain ⟨hnonneg, hu⟩ := M.utility_difference_bounds_of_le hM hxy
  refine ⟨hnonneg, hu.trans_eq ?_⟩
  change (∑ j, (Function.update x.val i (x.val i + h) j - x.val j)) = h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]

/-- The continuous linear functional represented by a vector of allocations. -/
def allocationSlope {m : ℕ} (a : Coordinates m) : Coordinates m →L[ℝ] ℝ :=
  ∑ i : Fin m, a i • ContinuousLinearMap.proj i

theorem allocationSlope_apply {m : ℕ} (a x : Coordinates m) :
    allocationSlope a x = ∑ i, x i * a i := by
  simp [allocationSlope, mul_comm]

theorem allocationSlope_single {m : ℕ} (a : Coordinates m) (i : Fin m) :
    allocationSlope a (Pi.single i 1) = a i := by
  classical
  rw [allocationSlope_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]

private theorem interior_cube_ae_eq_cube (m : ℕ) :
    interior (unitCube m) =ᵐ[(volume : Measure (Coordinates m))] unitCube m := by
  change interior (Icc (0 : Coordinates m) (fun _ => 1)) =ᵐ[volume] Icc _ _
  rw [← pi_univ_Icc, interior_pi_set (Set.toFinite _)]
  simp only [interior_Icc]
  exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin m => (volume : Measure ℝ))
    (s := Set.univ) (f := (0 : Coordinates m)) (g := fun _ => 1)

theorem ae_type_mem_interior (m : ℕ) :
    ∀ᵐ x ∂typeMeasure m, x.val ∈ interior (unitCube m) := by
  apply ae_of_ae_map measurable_subtypeVal.aemeasurable
  rw [typeMeasure, map_comap_subtypeVal (measurableSet_unitCube m) volume]
  exact (ae_restrict_iff' (measurableSet_unitCube m)).2
    ((interior_cube_ae_eq_cube m).mono fun _ h hx => h.mpr hx)

/-- At almost every type, the rent has the allocation as its derivative
and the payment equals marginal value times allocation minus rent. -/
theorem Mechanism.ae_gradient_and_payment {m : ℕ} {M : Mechanism m} (hM : M.Truthful) :
    ∀ᵐ x ∂typeMeasure m,
      HasFDerivAt (extendFromCube M.utility) (allocationSlope (M.allocation x)) x.val ∧
      M.payment x = fderiv ℝ (extendFromCube M.utility) x.val x.val - M.utility x := by
  let u := extendFromCube M.utility
  have hu : LipschitzOnWith (m : ℝ≥0) u (unitCube m) := by
    intro x hx y hy
    change edist (u (⟨x, hx⟩ : BuyerType m).val) (u (⟨y, hy⟩ : BuyerType m).val) ≤ _
    have hX : u x = M.utility ⟨x, hx⟩ := extendFromCube_apply _ ⟨x, hx⟩
    have hY : u y = M.utility ⟨y, hy⟩ := extendFromCube_apply _ ⟨y, hy⟩
    rw [hX, hY]
    exact M.lipschitz_utility hM ⟨x, hx⟩ ⟨y, hy⟩
  have hdf := hu.ae_differentiableWithinAt_of_mem (μ := (volume : Measure (Coordinates m)))
  have hsrc : ∀ᵐ x ∂(volume : Measure (Coordinates m)), x ∈ unitCube m →
      x ∈ interior (unitCube m) ∧ DifferentiableAt ℝ u x := by
    filter_upwards [hdf, interior_cube_ae_eq_cube m] with x hd hinter hx
    have hi : x ∈ interior (unitCube m) := hinter.mpr hx
    exact ⟨hi, (hd hx).differentiableAt (mem_interior_iff_mem_nhds.1 hi)⟩
  have hmeasure : (typeMeasure m).map Subtype.val = volume.restrict (unitCube m) :=
    map_comap_subtypeVal (measurableSet_unitCube m) volume
  have hdata : ∀ᵐ x ∂typeMeasure m, x.val ∈ interior (unitCube m) ∧ DifferentiableAt ℝ u x.val := by
    have hsrc' : ∀ᵐ x ∂((typeMeasure m).map Subtype.val),
        x ∈ interior (unitCube m) ∧ DifferentiableAt ℝ u x := by
      rw [hmeasure]
      exact (ae_restrict_iff' (measurableSet_unitCube m)).2 hsrc
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable hsrc'
  filter_upwards [hdata] with x hx
  let L := allocationSlope (M.allocation x)
  have hxU : u x.val = M.utility x := extendFromCube_apply _ _
  have hmin : IsLocalMin (fun y => u y - L y) x.val := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx.1] with y hy
    change u x.val - L x.val ≤ u y - L y
    rw [hxU, show u y = M.utility ⟨y, hy⟩ from extendFromCube_apply _ ⟨y, hy⟩]
    have h := hM ⟨y, hy⟩ x
    have h' : L y - M.payment x ≤ M.utility ⟨y, hy⟩ := by
      change allocationSlope (M.allocation x) y - M.payment x ≤ _
      rw [allocationSlope_apply]
      exact h
    have he : M.utility x = L x.val - M.payment x := by
      rw [allocationSlope_apply]
      rfl
    linarith only [h', he]
  have hd := hx.2.hasFDerivAt.sub L.hasFDerivAt
  have hzero := hmin.hasFDerivAt_eq_zero hd
  have he := sub_eq_zero.1 hzero
  have hderiv : HasFDerivAt u L x.val := he ▸ hx.2.hasFDerivAt
  refine ⟨hderiv, ?_⟩
  change M.payment x = fderiv ℝ u x.val x.val - M.utility x
  rw [he, allocationSlope_apply]
  unfold Mechanism.utility Mechanism.reportUtility
  ring

end

end SJA.Auction
