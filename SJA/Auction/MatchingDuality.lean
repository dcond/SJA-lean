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

theorem faceWeight_finite (n : ℕ) : IsFiniteMeasure (faceWeight n) := by
  unfold faceWeight
  apply isFiniteMeasure_finset_sum
  intro i _
  have h : IsFiniteMeasure (volume.restrict (unitCube n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩
  infer_instance

theorem ae_faceWeight_mem_cube (n : ℕ) : ∀ᵐ x ∂faceWeight n, x ∈ unitCube (n + 1) := by
  unfold faceWeight
  rw [← Measure.sum_fintype]
  apply (Measure.ae_sum_iff' (measurableSet_unitCube _)).2
  intro i
  have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
    continuous_fibrePoint i continuous_id continuous_const
  rw [ae_map_iff hc.measurable.aemeasurable (measurableSet_unitCube _)]
  filter_upwards [ae_restrict_mem (measurableSet_unitCube n) (μ := volume)] with y hy
  exact (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, zero_le_one, le_rfl⟩

theorem ae_bulkWeight_mem_cube (n : ℕ) : ∀ᵐ x ∂bulkWeight n, x ∈ unitCube (n + 1) := by
  unfold bulkWeight
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_unitCube _) (μ := volume)) _

theorem bulkWeight_finite (n : ℕ) : IsFiniteMeasure (bulkWeight n) := by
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

private theorem integrable_rentCost {n : ℕ}
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) : Integrable (rentCost (m := n + 1)) γ := by
  have := hγ.finite
  have h := (continuous_rentCost (n + 1)).continuousOn.integrableOn_compact
    ((isCompact_unitCube (n + 1)).prod (isCompact_unitCube (n + 1))) (μ := γ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hγ.ae_mem_cube] at h

private theorem Mechanism.integrable_utility_projections {n : ℕ} {M : Mechanism (n + 1)}
    (hM : M.Truthful) {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) :
    Integrable (fun xz => extendFromCube M.utility xz.1) γ ∧
      Integrable (fun xz => extendFromCube M.utility xz.2) γ := by
  have hu := measurable_extendFromCube M.measurable_utility
  have hface : Integrable (extendFromCube M.utility) (γ.map Prod.fst) := by
    rw [hγ.1]
    exact integrable_extended_utility_face hM
  exact ⟨(integrable_map_measure hu.aestronglyMeasurable measurable_fst.aemeasurable).1 hface,
    (integrable_map_measure hu.aestronglyMeasurable measurable_snd.aemeasurable).1
      ((integrable_extended_utility_bulk hM).mono_measure hγ.2)⟩

private theorem DualFeasible.add_residual {n : ℕ}
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) :
    γ.map Prod.snd + (bulkWeight n - γ.map Prod.snd) = bulkWeight n := by
  have := hγ.finite
  exact (add_comm _ _).trans (Measure.sub_add_cancel_of_le hγ.2)

private theorem Mechanism.ae_duality_gap_nonneg {n : ℕ} {M : Mechanism (n + 1)}
    (hM : M.Truthful) {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) :
    ∀ᵐ xz ∂γ, 0 ≤ rentCost xz -
      (extendFromCube M.utility xz.1 - extendFromCube M.utility xz.2) := by
  filter_upwards [hγ.ae_mem_cube] with xz hxz
  let x : BuyerType (n + 1) := ⟨xz.1, hxz.1⟩
  let z : BuyerType (n + 1) := ⟨xz.2, hxz.2⟩
  apply sub_nonneg.2
  change extendFromCube M.utility x.val - extendFromCube M.utility z.val ≤ rentCost xz
  rw [extendFromCube_apply, extendFromCube_apply]
  exact M.rent_difference_le_cost hM x z

private theorem Mechanism.ae_utility_nonneg {n : ℕ} {M : Mechanism (n + 1)}
    (hIR : M.IndividuallyRational) {η : Measure (Coordinates (n + 1))}
    (hη : η ≤ bulkWeight n) : ∀ᵐ x ∂η, 0 ≤ extendFromCube M.utility x := by
  filter_upwards [ae_mono hη (ae_bulkWeight_mem_cube n)] with x hx
  exact show 0 ≤ extendFromCube M.utility (⟨x, hx⟩ : BuyerType (n + 1)).val by
    rw [extendFromCube_apply]
    exact hIR ⟨x, hx⟩

/-- Raising a purchased coordinate to one preserves optimality of the
bundle and makes the rent comparison bind (Lemma `lem:sja-tight`). -/
theorem Mechanism.binding_bundle_comparison {m : ℕ} {q : ℕ → ℝ} {M : Mechanism m}
    (hM : M.IsBundlePricing q) (z : BuyerType m) {J : Finset (Fin m)}
    (hJ : IsBestBundle q z.val J) {i : Fin m} (hi : i ∈ J) :
    let x : BuyerType m := ⟨Function.update z.val i 1,
      update_mem_unitCube z.property i ⟨zero_le_one, le_rfl⟩⟩
    IsBestBundle q x.val J ∧ M.utility x - M.utility z = 1 - z.val i ∧
      1 - z.val i = rentCost (x.val, z.val) := by
  let x : BuyerType m := ⟨Function.update z.val i 1,
    update_mem_unitCube z.property i ⟨zero_le_one, le_rfl⟩⟩
  have hx : x.val ∈ bundleCell q J := update_one_mem_bundleCell ⟨z.property, hJ⟩ hi
  refine ⟨hx.2, ?_, ?_⟩
  · rw [M.utility_eq_of_bestBundle hM x hx.2, M.utility_eq_of_bestBundle hM z hJ]
    change bundleUtility q (Function.update z.val i 1) J - bundleUtility q z.val J = _
    rw [bundleUtility_update, ite_eq_left hi]
    ring
  · unfold rentCost
    change 1 - z.val i = ∑ j, max (Function.update z.val i 1 j - z.val j) 0
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [max_eq_left (sub_nonneg.2 (z.property.2 i))]
    · intro j _ hji
      simp [Function.update_of_ne hji]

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
  have hub := integrable_extended_utility_bulk hM
  have hub' : Integrable u (γ.map Prod.snd) := hub.mono_measure hγ.2
  have hηle : η ≤ bulkWeight n := hη ▸ Measure.le_add_left le_rfl
  have huη : Integrable u η := hub.mono_measure hηle
  obtain ⟨hi₁, hi₂⟩ := M.integrable_utility_projections hM hγ
  have hc := integrable_rentCost hγ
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
  apply sub_nonneg.1
  rw [M.duality_gap hM hγ hγ.add_residual]
  exact add_nonneg (integral_nonneg_of_ae (M.ae_duality_gap_nonneg hM hγ))
    (integral_nonneg_of_ae (M.ae_utility_nonneg hIR Measure.sub_le))

/-- Equality in weak duality holds exactly when matched comparisons bind and
the remaining buyers have zero rent (Proposition `weak`). -/
theorem Mechanism.revenue_eq_dualCost_iff {n : ℕ} {M : Mechanism (n + 1)}
    (hM : M.Truthful) (hIR : M.IndividuallyRational)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))} (hγ : DualFeasible n γ) :
    M.revenue = dualCost γ ↔
      (∀ᵐ xz ∂γ, extendFromCube M.utility xz.1 - extendFromCube M.utility xz.2 = rentCost xz) ∧
      (∀ᵐ z ∂(bulkWeight n - γ.map Prod.snd), extendFromCube M.utility z = 0) := by
  let u := extendFromCube M.utility
  let η := bulkWeight n - γ.map Prod.snd
  let slack := fun xz => rentCost xz - (u xz.1 - u xz.2)
  have hslack : 0 ≤ᵐ[γ] slack := M.ae_duality_gap_nonneg hM hγ
  have hu : 0 ≤ᵐ[η] u := M.ae_utility_nonneg hIR Measure.sub_le
  obtain ⟨hi₁, hi₂⟩ := M.integrable_utility_projections hM hγ
  have hsi : Integrable slack γ := (integrable_rentCost hγ).sub (hi₁.sub hi₂)
  have hui : Integrable u η := (integrable_extended_utility_bulk hM).mono_measure Measure.sub_le
  have hgap : dualCost γ - M.revenue = (∫ xz, slack xz ∂γ) + ∫ x, u x ∂η :=
    M.duality_gap hM hγ hγ.add_residual
  have heq : (slack =ᵐ[γ] 0) ↔ (∀ᵐ xz ∂γ, u xz.1 - u xz.2 = rentCost xz) := by
    exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero.trans eq_comm)
  change M.revenue = dualCost γ ↔ _ ∧ u =ᵐ[η] 0
  rw [← heq, ← integral_eq_zero_iff_of_nonneg_ae hslack hsi,
    ← integral_eq_zero_iff_of_nonneg_ae hu hui]
  constructor
  · intro h
    have h₁ := integral_nonneg_of_ae hslack
    have h₂ := integral_nonneg_of_ae hu
    rw [h, sub_self] at hgap
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, add_zero] at hgap
    linarith

/-- A tight feasible primal and dual pair attains both optima. -/
theorem Mechanism.optimal_of_revenue_eq_dualCost {n : ℕ} {M : Mechanism (n + 1)}
    (hM : M.Truthful) (hIR : M.IndividuallyRational)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ) (h : M.revenue = dualCost γ) :
    (∀ N : Mechanism (n + 1), N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue) ∧
      (∀ γ', DualFeasible n γ' → dualCost γ ≤ dualCost γ') := by
  exact ⟨fun N hN hNI => h ▸ N.revenue_le_dualCost hN hNI hγ,
    fun γ' hγ' => h ▸ M.revenue_le_dualCost hM hIR hγ'⟩

/-- Cell matchings certify optimality of a quantity menu by complementary
slackness. The first marginal exhausts the top faces and the unused bulk
is the exclusion cell. -/
theorem exists_tight_global_matching {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1)
    (hcell : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)),
        IsFiniteMeasure γ ∧ γ (cellPairs (partialSum d) J)ᶜ = 0 ∧
        γ.map Prod.fst = cellArea (partialSum d) J ∧
        γ.map Prod.snd = ENNReal.ofReal ((n : ℝ) + 2) • volume.restrict (bundleCell (partialSum d) J)) :
    let M := bundleMechanism (n + 1) (partialSum d)
    ∃ γ, DualFeasible n γ ∧ M.revenue = dualCost γ ∧
      γ (auctionPairs n (partialSum d))ᶜ = 0 ∧
      γ.map Prod.snd + exclusionWeight n (partialSum d) = bulkWeight n := by
  classical
  let q := partialSum d
  let M := bundleMechanism (n + 1) q
  have hM := bundleMechanism_isBundlePricing (n + 1) q
  have ht : M.Truthful := M.truthful_of_bundlePricing hM
  have hir : M.IndividuallyRational := M.individuallyRational_of_bundlePricing hM (partialSum_zero d)
  obtain ⟨γ, hγfinite, hsupp, hf, hbulk⟩ := exists_global_matching_of_cell_matchings d hd hcell
  have hγ : DualFeasible n γ := ⟨hf, hbulk ▸ Measure.le_add_right le_rfl⟩
  have hres : bulkWeight n - γ.map Prod.snd = exclusionWeight n q := by
    rw [← hbulk, add_comm (γ.map Prod.snd) (exclusionWeight n q), Measure.add_sub_cancel]
  have heq : M.revenue = dualCost γ := by
    apply (M.revenue_eq_dualCost_iff ht hir hγ).2
    refine ⟨?_, ?_⟩
    · filter_upwards [mem_ae_iff.2 hsupp] with xz hxz
      obtain ⟨J, hJ⟩ := mem_iUnion.1 hxz
      obtain ⟨i, hi'⟩ := mem_iUnion.1 hJ
      obtain ⟨hi, z, hz, rfl⟩ := mem_iUnion.1 hi'
      let z₀ : BuyerType (n + 1) := ⟨z, hz.1⟩
      let x₀ : BuyerType (n + 1) := ⟨Function.update z i 1, (update_one_mem_bundleCell hz hi).1⟩
      change extendFromCube M.utility x₀.val - extendFromCube M.utility z₀.val = _
      rw [extendFromCube_apply, extendFromCube_apply]
      have h := M.binding_bundle_comparison hM z₀ hz.2 hi
      exact h.2.1.trans h.2.2
    · rw [hres]
      have hae : ∀ᵐ x ∂exclusionWeight n q, x ∈ bundleCell q ∅ :=
        Measure.ae_smul_measure (ae_restrict_mem (isClosed_bundleCell q ∅).measurableSet (μ := volume)) _
      filter_upwards [hae] with x hx
      let z : BuyerType (n + 1) := ⟨x, hx.1⟩
      change extendFromCube M.utility z.val = 0
      rw [extendFromCube_apply, M.utility_eq_of_bestBundle hM z hx.2]
      simp [bundleUtility, q]
  exact ⟨γ, hγ, heq, hsupp, hbulk⟩

theorem optimal_of_cell_matchings {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1)
    (hcell : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)),
        IsFiniteMeasure γ ∧ γ (cellPairs (partialSum d) J)ᶜ = 0 ∧
        γ.map Prod.fst = cellArea (partialSum d) J ∧
        γ.map Prod.snd = ENNReal.ofReal ((n : ℝ) + 2) • volume.restrict (bundleCell (partialSum d) J)) :
    let M := bundleMechanism (n + 1) (partialSum d)
    ∃ γ, DualFeasible n γ ∧ M.revenue = dualCost γ ∧
      (∀ N : Mechanism (n + 1), N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue) ∧
      (∀ γ', DualFeasible n γ' → dualCost γ ≤ dualCost γ') := by
  let q := partialSum d
  let M := bundleMechanism (n + 1) q
  obtain ⟨γ, hγ, heq, _, _⟩ := exists_tight_global_matching d hd hcell
  exact ⟨γ, hγ, heq, M.optimal_of_revenue_eq_dualCost (bundleMechanism_truthful _ _)
    (bundleMechanism_individuallyRational _ (partialSum_zero d)) hγ heq⟩

end

end SJA.Auction
