module

public import SJA.Auction.ChargeComparison
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

private theorem pricePathSolution_feasible_zero_prefix {a : ℕ → ℝ} {e : ℝ} {m j : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (hj₀ : 0 < j) (hj : j ≤ m) (h : j = m ∨ s.reduction j < s.reduction m) :
    Feasible (takePrefix (s.entries m) hj) ∧ D (takePrefix (s.entries m) hj) = 0 := by
  rcases h with rfl | hlt
  · exact ⟨s.feasible_entries ha he le_rfl, s.deficiency_eq_zero _ hj₀ le_rfl⟩
  · have hc := s.prefix_calibrated_of_lt ha he hj le_rfl hlt
    exact ⟨hc.feasible, hc.2 j hj₀ le_rfl⟩

private theorem bundleCell_utilityGap_bound {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {N : Mechanism (n + 1)} (ht : N.Truthful) (hir : N.IndividuallyRational)
    (J : Finset (Fin (n + 1))) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hbound : ∀ x ∈ unitCube (n + 1), |utilityGap (bundleMechanism (n + 1) s.price) N x| ≤ R) :
    let F := utilityGap (bundleMechanism (n + 1) s.price) N
    let A := bundleCell (partialSum s.increments) J
    (∑ i ∈ J, ∫ y in dropCoordinate i '' A, F (fibrePoint i y 1)) ≤
      e * ((∫ x in A, F x) + 2 * R * ε) := by
  let m := n + 1
  let q := partialSum s.increments
  let F := utilityGap (bundleMechanism m s.price) N
  let A := bundleCell q J
  have he' : 0 < e := zero_lt_one.trans_le he
  have hRε : 0 ≤ 2 * R * ε := mul_nonneg (mul_nonneg (by norm_num) hR) hε.le
  have hF := continuousOn_utilityGap (bundleMechanism_truthful m s.price) ht
  change (∑ i ∈ J, ∫ y in dropCoordinate i '' A, F (fibrePoint i y 1)) ≤
    e * ((∫ x in A, F x) + 2 * R * ε)
  by_cases hJ : J.Nonempty
  · have hcard₀ := Finset.card_pos.2 hJ
    have hcard := card_finset_fin_le J
    by_cases hgood : J.card = m ∨ s.reduction J.card < s.reduction m
    · obtain ⟨hb, hzero⟩ := pricePathSolution_feasible_zero_prefix s ha he hcard₀ hcard hgood
      have hb₀ (j : Fin J.card) : 0 < takePrefix (s.entries m) hcard j := zero_lt_one.trans_le
        (pricePath_ge_one ha he (s.reduction m) m m (Fin.castLE hcard j))
      obtain ⟨C⟩ := exists_bodyCharges hcard₀ hb hb₀ hzero hε
      have hle := sum_projection_integral_le_cell s ha he J hε.le C hF hbound
        (fun _ hi _ hx => s.utilityGap_update_one_le ha he ht hi hx)
      have hA : (volume A).toReal ≤ 1 := by
        have hfin : (volume : Measure (Coordinates m)) (unitCube m) ≠ ⊤ := by
          rw [volume_unitCube m]
          exact ENNReal.one_ne_top
        have h := measureReal_mono (show A ⊆ unitCube m from fun _ hx => hx.1) hfin
        change (volume A).toReal ≤ (volume (unitCube m)).toReal at h
        rw [volume_unitCube m, ENNReal.toReal_one] at h
        exact h
      exact hle.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_right hRε hA) _) he'.le)
    · push Not at hgood
      have hjm : J.card < m := lt_of_le_of_ne hcard hgood.1
      have hq : q J.card = q m := by
        change partialSum s.increments J.card = partialSum s.increments m
        rw [s.partialSum_increments ha he hcard, s.partialSum_increments ha he le_rfl, min_self]
        exact min_eq_right (show s.price m ≤ s.price J.card from div_le_div_of_nonneg_right hgood.2 he'.le)
      have hA0 : volume A = 0 := volume_bundleCell_of_flat_price hjm hq
      have htotal : (∫ x in A, F x) = 0 := by
        rw [Measure.restrict_eq_zero.2 hA0, integral_zero_measure]
      have hproj (i : Fin m) (hi : i ∈ J) : (∫ y in dropCoordinate i '' A, F (fibrePoint i y 1)) = 0 := by
        have hzero := volume_projection_of_flat_price hjm hq hi
        rw [Measure.restrict_eq_zero.2 hzero, integral_zero_measure]
      rw [Finset.sum_eq_zero hproj, htotal, zero_add]
      exact mul_nonneg he'.le hRε
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hJ
    rw [Finset.sum_empty]
    apply mul_nonneg he'.le (add_nonneg _ hRε)
    apply setIntegral_nonneg (isClosed_bundleCell q ∅).measurableSet
    intro x hx
    let z : BuyerType m := ⟨x, hx.1⟩
    have hM := s.utility_eq_of_mem_bundleCell ha he z hx
    simp only [bundleUtility, Finset.sum_empty, Finset.card_empty, partialSum_zero, sub_zero] at hM
    change 0 ≤ extendFromCube (fun u => N.utility u - (bundleMechanism m s.price).utility u) z.val
    rw [extendFromCube_apply, hM, sub_zero]
    exact hir z

private theorem boundary_le_volume_utilityGap {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {N : Mechanism (n + 1)} (ht : N.Truthful) (hir : N.IndividuallyRational) :
    let F := utilityGap (bundleMechanism (n + 1) s.price) N
    (∑ i : Fin (n + 1), ∫ y in unitCube n, F (fibrePoint i y 1)) ≤
      e * ∫ x in unitCube (n + 1), F x := by
  classical
  let m := n + 1
  let F := utilityGap (bundleMechanism m s.price) N
  let q := partialSum s.increments
  have hF : ContinuousOn F (unitCube m) := continuousOn_utilityGap (bundleMechanism_truthful m s.price) ht
  have hinc (i : Fin m) : s.increments i < 1 := (s.increments_bounds ha he i).2
  obtain ⟨r, hr⟩ := (isCompact_unitCube m).bddAbove_image hF.norm
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hbound (x : Coordinates m) (hx : x ∈ unitCube m) : |F x| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (hr ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let Top := ∑ i : Fin m, ∫ y in unitCube n, F (fibrePoint i y 1)
  let Bulk := ∫ x in unitCube m, F x
  let c : ℝ := (Fintype.card (Finset (Fin m)) : ℝ) * e * (2 * R)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have htop : Top = ∑ J : Finset (Fin m), ∑ i ∈ J,
      ∫ y in dropCoordinate i '' bundleCell q J, F (fibrePoint i y 1) := by
    unfold Top
    simp_rw [integral_topFace_eq_sum_projections hinc hF]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro J _
    rw [← Finset.sum_filter]
    simp [q]
  have hεbound (ε : ℝ) (hε : 0 < ε) : Top ≤ e * Bulk + c * ε := by
    rw [htop]
    calc
      _ ≤ ∑ J : Finset (Fin m), e * ((∫ x in bundleCell q J, F x) + 2 * R * ε) :=
        Finset.sum_le_sum (fun J _ => bundleCell_utilityGap_bound s ha he ht hir J hR hε hbound)
      _ = e * Bulk + c * ε := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← integral_unitCube_eq_sum_bundleCells q hF]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [c, Bulk]
        ring
  change Top ≤ e * Bulk
  by_contra! h
  let ε := (Top - e * Bulk) / (c + 1)
  have hε : 0 < ε := div_pos (sub_pos.2 h) (by linarith)
  have hεeq : ε * (c + 1) = Top - e * Bulk := div_mul_cancel₀ _ (by linarith)
  linarith only [hεbound ε hε, hεeq, hε]

/-- The recursive bundle menu attains the maximum expected revenue among
all measurable truthful, individually rational direct mechanisms. -/
theorem PricePathSolution.revenue_optimal {a : ℕ → ℝ} {n : ℕ}
    (s : PricePathSolution a (((n + 1 : ℕ) : ℝ) + 1) (n + 1)) (ha : StrictCalibratedSequence a)
    (N : Mechanism (n + 1)) (ht : N.Truthful) (hir : N.IndividuallyRational) :
    N.revenue ≤ (bundleMechanism (n + 1) s.price).revenue := by
  have he : 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h := boundary_le_volume_utilityGap s ha he ht hir
  apply sub_nonpos.1
  rw [revenue_sub_eq_utilityGap (bundleMechanism_truthful (n + 1) s.price) ht]
  apply sub_nonpos.2
  rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
  exact h

end

end SJA.Auction
