module

public import SJA.Auction.GlobalMatching
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- The cost in the paper's dual problem, with the face type first. -/
def rentCost {m : ℕ} (xz : Coordinates m × Coordinates m) : ℝ :=
  ∑ i, max (xz.1 i - xz.2 i) 0

def dualCost {m : ℕ} (γ : Measure (Coordinates m × Coordinates m)) : ℝ :=
  ∫ xz, rentCost xz ∂γ

/-- Since both marginals are supported on the cube, this definition uses
ambient measures but describes exactly the feasible measures on the cube squared. -/
def DualFeasible (n : ℕ) (γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))) : Prop :=
  γ.map Prod.fst = faceWeight n ∧ γ.map Prod.snd ≤ bulkWeight n

theorem continuous_rentCost (m : ℕ) : Continuous (rentCost (m := m)) := by
  unfold rentCost
  fun_prop

private theorem faceWeight_finite (n : ℕ) : IsFiniteMeasure (faceWeight n) := by
  unfold faceWeight
  apply isFiniteMeasure_finset_sum
  intro i _
  have h : IsFiniteMeasure (volume.restrict (unitCube n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  infer_instance

private theorem ae_faceWeight_mem_cube (n : ℕ) : ∀ᵐ x ∂faceWeight n, x ∈ unitCube (n + 1) := by
  unfold faceWeight
  rw [← Measure.sum_fintype]
  apply (Measure.ae_sum_iff' (measurableSet_unitCube _)).2
  intro i
  have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
  rw [ae_map_iff hc.measurable.aemeasurable (measurableSet_unitCube _)]
  filter_upwards [ae_restrict_mem (measurableSet_unitCube n) (μ := volume)] with y hy
  exact (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, zero_le_one, le_rfl⟩

private theorem ae_bulkWeight_mem_cube (n : ℕ) : ∀ᵐ x ∂bulkWeight n, x ∈ unitCube (n + 1) := by
  unfold bulkWeight
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitCube _) (μ := volume)) _

private theorem bulkWeight_finite (n : ℕ) : IsFiniteMeasure (bulkWeight n) := by
  have h : IsFiniteMeasure (volume.restrict (unitCube (n + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  apply Measure.smul_finite
  exact ENNReal.ofReal_ne_top

theorem DualFeasible.ae_mem_cube {n : ℕ} {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) : ∀ᵐ xz ∂γ, xz.1 ∈ unitCube (n + 1) ∧ xz.2 ∈ unitCube (n + 1) := by
  have h₁ : ∀ᵐ x ∂γ.map Prod.fst, x ∈ unitCube (n + 1) := hγ.1 ▸ ae_faceWeight_mem_cube n
  have h₂ := ae_mono hγ.2 (ae_bulkWeight_mem_cube n)
  exact (ae_of_ae_map measurable_fst.aemeasurable h₁).and
    (ae_of_ae_map measurable_snd.aemeasurable h₂)

private theorem DualFeasible.finite {n : ℕ} {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) : IsFiniteMeasure γ := by
  have := faceWeight_finite n
  refine ⟨?_⟩
  have h := congrArg (fun μ : Measure (Coordinates (n + 1)) => μ univ) hγ.1
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  exact h.trans_lt (measure_lt_top _ _)

theorem Mechanism.continuousOn_extended_utility {m : ℕ} {M : Mechanism m} (hM : M.Truthful) :
    ContinuousOn (extendFromCube M.utility) (unitCube m) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (unitCube m).domRestrict (extendFromCube M.utility) = M.utility :=
    funext (extendFromCube_apply M.utility)
  rw [h]
  exact (M.lipschitz_utility hM).continuous

private theorem integrable_extended_utility_face {n : ℕ} {M : Mechanism (n + 1)} (hM : M.Truthful) :
    Integrable (extendFromCube M.utility) (faceWeight n) := by
  have := faceWeight_finite n
  have hf := M.continuousOn_extended_utility hM
  have h := hf.integrableOn_compact (isCompact_unitCube (n + 1)) (μ := faceWeight n)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_faceWeight_mem_cube n)] at h

private theorem integrable_extended_utility_bulk {n : ℕ} {M : Mechanism (n + 1)} (hM : M.Truthful) :
    Integrable (extendFromCube M.utility) (bulkWeight n) := by
  have := bulkWeight_finite n
  have hf := M.continuousOn_extended_utility hM
  have h := hf.integrableOn_compact (isCompact_unitCube (n + 1)) (μ := bulkWeight n)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_bulkWeight_mem_cube n)] at h

theorem Mechanism.revenue_eq_face_bulk {n : ℕ} {M : Mechanism (n + 1)} (hM : M.Truthful) :
    M.revenue = (∫ x, extendFromCube M.utility x ∂faceWeight n) -
      ∫ x, extendFromCube M.utility x ∂bulkWeight n := by
  have hu := (measurable_extendFromCube M.measurable_utility)
  have hfi (i : Fin (n + 1)) : Integrable (extendFromCube M.utility)
      ((volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)) := by
    have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
      continuous_fibrePoint i continuous_id continuous_const
    exact (integrable_map_measure hu.aestronglyMeasurable hc.measurable.aemeasurable).2
      (integrableOn_topFace hM i)
  have hF (i : Fin (n + 1)) :
      (∫ x, extendFromCube M.utility x ∂(volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)) =
      topFaceIntegral i M.utility := by
    have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
      continuous_fibrePoint i continuous_id continuous_const
    rw [integral_map hc.measurable.aemeasurable hu.aestronglyMeasurable]
    rfl
  rw [M.revenue_eq_integrals hM, faceWeight, integral_finsetSum_measure (fun i _ => hfi i), bulkWeight,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2),
    smul_eq_mul, integral_unitCube_extend]
  simp_rw [hF]

theorem Mechanism.rent_difference_le_cost {m : ℕ} {M : Mechanism m} (hM : M.Truthful)
    (x z : BuyerType m) : M.utility x - M.utility z ≤ rentCost (x.val, z.val) := by
  have h := hM z x
  change (∑ i, z.val i * M.allocation x i) - M.payment x ≤ M.utility z at h
  have hx : M.utility x = (∑ i, x.val i * M.allocation x i) - M.payment x := rfl
  calc
    M.utility x - M.utility z ≤ ∑ i, (x.val i - z.val i) * M.allocation x i := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    _ ≤ rentCost (x.val, z.val) := by
      apply Finset.sum_le_sum
      intro i _
      have ha := M.allocation_mem x
      change (x.val i - z.val i) * M.allocation x i ≤ max (x.val i - z.val i) 0
      by_cases hdiff : 0 ≤ x.val i - z.val i
      · rw [max_eq_left hdiff]
        exact mul_le_of_le_one_right hdiff (ha.2 i)
      · rw [max_eq_right (le_of_not_ge hdiff)]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hdiff) (ha.1 i)

/-- The two nonnegative terms of the duality gap, with the unused bulk
measure given as a residual. -/
theorem Mechanism.duality_gap {n : ℕ} {M : Mechanism (n + 1)} (hM : M.Truthful)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) {η : Measure (Coordinates (n + 1))}
    (hη : γ.map Prod.snd + η = bulkWeight n) :
    dualCost γ - M.revenue =
      (∫ xz, rentCost xz - (extendFromCube M.utility xz.1 - extendFromCube M.utility xz.2) ∂γ) +
      ∫ x, extendFromCube M.utility x ∂η := by
  let u := extendFromCube M.utility
  have hmeas : Measurable u := measurable_extendFromCube M.measurable_utility
  have huf := integrable_extended_utility_face hM
  have hub := integrable_extended_utility_bulk hM
  have huf' : Integrable u (γ.map Prod.fst) := hγ.1 ▸ huf
  have hub' : Integrable u (γ.map Prod.snd) := hub.mono_measure hγ.2
  have hηle : η ≤ bulkWeight n := hη ▸ Measure.le_add_left le_rfl
  have huη : Integrable u η := hub.mono_measure hηle
  have hi₁ : Integrable (fun xz => u xz.1) γ := (integrable_map_measure hmeas.aestronglyMeasurable measurable_fst.aemeasurable).1 huf'
  have hi₂ : Integrable (fun xz => u xz.2) γ := (integrable_map_measure hmeas.aestronglyMeasurable measurable_snd.aemeasurable).1 hub'
  have := hγ.finite
  have hc : Integrable (rentCost (m := n + 1)) γ := by
    have h := (continuous_rentCost (n + 1)).continuousOn.integrableOn_compact
      ((isCompact_unitCube (n + 1)).prod (isCompact_unitCube (n + 1))) (μ := γ)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hγ.ae_mem_cube] at h
  have h₁ : (∫ x, u x ∂faceWeight n) = ∫ xz, u xz.1 ∂γ := by
    rw [← hγ.1, integral_map measurable_fst.aemeasurable hmeas.aestronglyMeasurable]
  have h₂ : (∫ x, u x ∂bulkWeight n) = (∫ xz, u xz.2 ∂γ) + ∫ x, u x ∂η := by
    rw [← hη, integral_add_measure hub' huη,
      integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable]
  change dualCost γ - M.revenue = (∫ xz, rentCost xz - (u xz.1 - u xz.2) ∂γ) + ∫ x, u x ∂η
  have hi₁₂ : Integrable (fun xz => u xz.1 - u xz.2) γ := hi₁.sub hi₂
  rw [integral_sub hc hi₁₂, integral_sub hi₁ hi₂, M.revenue_eq_face_bulk hM]
  change dualCost γ - ((∫ x, u x ∂faceWeight n) - ∫ x, u x ∂bulkWeight n) = _
  rw [h₁, h₂]
  unfold dualCost
  ring

/-- Weak duality for every truthful and individually rational mechanism,
including mechanisms with arbitrary lotteries. -/
theorem Mechanism.revenue_le_dualCost {n : ℕ} {M : Mechanism (n + 1)}
    (hM : M.Truthful) (hIR : M.IndividuallyRational)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))} (hγ : DualFeasible n γ) :
    M.revenue ≤ dualCost γ := by
  have := hγ.finite
  let η := bulkWeight n - γ.map Prod.snd
  have hη : γ.map Prod.snd + η = bulkWeight n := by
    exact (add_comm (γ.map Prod.snd) η).trans (Measure.sub_add_cancel_of_le hγ.2)
  have hηle : η ≤ bulkWeight n := Measure.sub_le
  apply sub_nonneg.1
  rw [M.duality_gap hM hγ hη]
  apply add_nonneg
  · apply integral_nonneg_of_ae
    filter_upwards [hγ.ae_mem_cube] with xz hxz
    let x : BuyerType (n + 1) := ⟨xz.1, hxz.1⟩
    let z : BuyerType (n + 1) := ⟨xz.2, hxz.2⟩
    exact sub_nonneg.2 (by
      change extendFromCube M.utility x.val - extendFromCube M.utility z.val ≤ rentCost xz
      rw [extendFromCube_apply, extendFromCube_apply]
      exact M.rent_difference_le_cost hM x z)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_mono hηle (ae_bulkWeight_mem_cube n)] with x hx
    exact show 0 ≤ extendFromCube M.utility (⟨x, hx⟩ : BuyerType (n + 1)).val by
      rw [extendFromCube_apply]
      exact hIR ⟨x, hx⟩

end

end SJA.Auction
