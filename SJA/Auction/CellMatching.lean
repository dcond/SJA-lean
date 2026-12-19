module

public import SJA.Auction.LineMatching
public import SJA.Auction.MatchingLimit
public import SJA.Auction.TopFaces
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace SJA.Auction

noncomputable section

/-- In a cell only coordinates of purchased goods are raised to their upper face. -/
def cellPairs {n : ℕ} (q : ℕ → ℝ) (J : Finset (Fin (n + 1))) :
    Set (Coordinates (n + 1) × Coordinates (n + 1)) :=
  ⋃ i ∈ J, linePair i '' bundleCell q J

theorem isCompact_cellPairs {n : ℕ} (q : ℕ → ℝ) (J : Finset (Fin (n + 1))) :
    IsCompact (cellPairs q J) :=
  J.finite_toSet.isCompact_biUnion fun i _ =>
    (isCompact_bundleCell q J).image (continuous_linePair i)

def cellArea {n : ℕ} (q : ℕ → ℝ) (J : Finset (Fin (n + 1))) : Measure (Coordinates (n + 1)) :=
  ∑ i ∈ J, lineArea (bundleCell q J) i

/-- Lift approximate line charges in shortfall coordinates to buyer pairs,
then pass to an exact plan on the same closed relation. -/
theorem exists_cell_matching_of_balance {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hb : Feasible (takePrefix (s.entries (n + 1)) (card_finset_fin_le J)))
    (hzero : D (takePrefix (s.entries (n + 1)) (card_finset_fin_le J)) = 0) :
    ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsFiniteMeasure γ ∧
      γ (cellPairs (partialSum s.increments) J)ᶜ = 0 ∧
      γ.map Prod.fst = cellArea (partialSum s.increments) J ∧
      γ.map Prod.snd = ENNReal.ofReal e • volume.restrict (bundleCell (partialSum s.increments) J) := by
  classical
  let X := Coordinates (n + 1)
  let A := bundleCell (partialSum s.increments) J
  let KJ := K (takePrefix (s.entries (n + 1)) (card_finset_fin_le J))
  let R := cellPairs (partialSum s.increments) J
  let E := cellCoordinates J e (zero_lt_one.trans_le he).ne'
  let μ : Measure X := cellArea (partialSum s.increments) J
  let ν : Measure X := ENNReal.ofReal e • volume.restrict A
  have hA : IsCompact A := isCompact_bundleCell _ _
  have hR : IsCompact R := isCompact_cellPairs _ _
  have hpre := cellCoordinates_preimage_product s ha he J (zero_lt_one.trans_le he).ne'
  have hMap : MapsTo (fun x => (E x).1) A KJ := by
    intro x hx
    change x ∈ bundleCell (partialSum s.increments) J at hx
    rw [← hpre] at hx
    exact hx.1
  have hEc : Continuous (fun x : X => (E x).1) := by
    apply continuous_pi
    intro j
    simp_rw [E, cellCoordinates_fst_apply]
    fun_prop
  have hμi : ∀ i : Fin (n + 1), IsFiniteMeasure (lineArea A i) := by
    intro i
    have h : IsFiniteMeasure (volume.restrict (dropCoordinate i '' A)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hA.image (continuous_dropCoordinate i)).measure_lt_top⟩
    unfold lineArea
    infer_instance
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_finset_sum _ fun i _ => hμi i
  have hAfinite : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  have hν : IsFiniteMeasure ν := Measure.smul_finite _ (by simp)
  let μ' : FiniteMeasure X := ⟨μ, hμ⟩
  let ν' : FiniteMeasure X := ⟨ν, hν⟩
  have hνsupp : (ν' : Measure X) Aᶜ = 0 := by
    change (ENNReal.ofReal e • volume.restrict A) Aᶜ = _
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA.measurableSet.compl, compl_inter_self,
      measure_empty, mul_zero]
  obtain ⟨γ₀, hγR, hγfst, hγsnd⟩ := exists_exact_marginals continuous_fst continuous_snd
    hR hA μ' ν' hνsupp (by
      intro ε hε
      have hεr : (0 : ℝ) < ε := hε
      have hb₀ (i : Fin J.card) : 0 < takePrefix (s.entries (n + 1)) (card_finset_fin_le J) i :=
        zero_lt_one.trans_le (pricePath_ge_one ha he _ _ _ (Fin.castLE (card_finset_fin_le J) i))
      obtain ⟨C⟩ := exists_bodyCharges (Finset.card_pos.2 hJ) hb hb₀ hzero hεr
      let L (i : Fin (n + 1)) (x : X) : ℝ :=
        if hi : i ∈ J then e * C.charge (selectedIndex hi) (E x).1 else 0
      have hLc (i : Fin (n + 1)) (hi : i ∈ J) : ContinuousOn (L i) A := by
        simp only [L, dite_eq_left hi]
        exact (((C.continuousOn_charge (selectedIndex hi)).comp hEc.continuousOn hMap).const_mul e)
      have hL₀ (i : Fin (n + 1)) (hi : i ∈ J) (x : X) (hx : x ∈ A) : 0 ≤ L i x := by
        simp only [L, dite_eq_left hi]
        exact mul_nonneg (zero_le_one.trans he) (C.charge_nonneg _ _ (hMap hx))
      have hLsum (x : X) (hx : x ∈ A) : (∑ i ∈ J, L i x) = e * C.profile (E x).1 := by
        conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
        rw [← C.charge_sum _ (hMap hx), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : (J.orderEmbOfFin rfl).toEmbedding i ∈ J := ((J.orderIsoOfFin rfl) i).property
        have hin : selectedIndex hi = i := (J.orderIsoOfFin rfl).symm_apply_apply i
        simp [L, hin]
      let Γ := ∑ i ∈ J, lineTransport A i (L i)
      have hΓfst : Γ.map Prod.fst = μ := by
        rw [show Γ = ∑ i ∈ J, lineTransport A i (L i) from rfl, Measure.map_finset_sum measurable_fst.aemeasurable]
        apply Finset.sum_congr rfl
        intro i hi
        apply lineTransport_fst hA i (hLc i hi) (hL₀ i hi)
        intro y hy
        let x := fibrePoint i y 1
        have hx : x ∈ A := (fibrePoint_top_mem_bundleCell_iff hi y).2 hy
        have hf := cell_charge_fibre_integral s ha he hi C hx
        dsimp only at hf
        simp_rw [update_eq_fibrePoint, show dropCoordinate i x = y from dropCoordinate_fibrePoint i y 1] at hf
        simpa only [L, dite_eq_left hi] using hf
      have hΓsndDensity : Γ.map Prod.snd =
          (volume.restrict A).withDensity (fun x => ∑ i ∈ J, ENNReal.ofReal (L i x)) := by
        rw [show Γ = ∑ i ∈ J, lineTransport A i (L i) from rfl, Measure.map_finset_sum measurable_snd.aemeasurable]
        simp_rw [lineTransport_snd]
        ext U hU
        simp only [measure_finset_sum_apply J _ hU, withDensity_apply _ hU]
        rw [lintegral_finsetSum']
        intro i hi
        have hv : Measurable (A.indicator (L i)) :=
          (hLc i hi).measurable_piecewise continuousOn_const hA.measurableSet
        apply hv.ennreal_ofReal.aemeasurable.congr
        filter_upwards [ae_mono Measure.restrict_le_self (ae_restrict_mem hA.measurableSet (μ := volume))] with x hx
        simp [hx]
      have hΓsnd : Γ.map Prod.snd ≤ (((1 + ε) • ν' : FiniteMeasure X) : Measure X) := by
        rw [hΓsndDensity]
        have hbd : ∀ᵐ x ∂(volume.restrict A), (∑ i ∈ J, ENNReal.ofReal (L i x)) ≤ ENNReal.ofReal (e * (1 + ε)) := by
          filter_upwards [ae_restrict_mem hA.measurableSet (μ := volume)] with x hx
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => hL₀ i hi x hx), hLsum x hx]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (C.profile_le _ (hMap hx)) (zero_le_one.trans he))
        refine (withDensity_mono hbd).trans_eq ?_
        rw [withDensity_const, FiniteMeasure.toMeasure_smul]
        change ENNReal.ofReal (e * (1 + ε)) • volume.restrict A =
          ((1 + ε : ℝ≥0) : ℝ≥0∞) • (ENNReal.ofReal e • volume.restrict A)
        rw [smul_smul, ENNReal.ofReal_mul (zero_le_one.trans he), mul_comm (ENNReal.ofReal e)]
        congr 2
        have h : ((1 + ε : ℝ≥0) : ℝ) = 1 + (ε : ℝ) := by norm_cast
        rw [← h, ENNReal.ofReal_coe_nnreal]
      have hΓR : Γ Rᶜ = 0 := by
        rw [show Γ = ∑ i ∈ J, lineTransport A i (L i) from rfl, measure_finset_sum_apply J _ hR.measurableSet.compl]
        apply Finset.sum_eq_zero
        intro i hi
        apply measure_mono_null _ (lineTransport_support hA i (L i))
        apply compl_subset_compl.2
        exact subset_iUnion_of_subset i (subset_iUnion_of_subset hi subset_rfl)
      have hΓfinite : IsFiniteMeasure Γ := ⟨by
        have hmass := congrArg (fun μ : Measure X => μ univ) hΓfst
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hmass
        rw [hmass]
        exact measure_lt_top μ _⟩
      refine ⟨⟨Γ, hΓfinite⟩, hΓR, ?_, hΓsnd⟩
      exact Subtype.ext hΓfst)
  refine ⟨γ₀, inferInstance, hγR, congrArg (fun p : FiniteMeasure X => (p : Measure X)) hγfst, ?_⟩
  apply Measure.eq_of_le_of_measure_univ_eq hγsnd
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have h := congrArg (fun p : FiniteMeasure X => (p : Measure X) univ) hγfst
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
  rw [h]
  change μ univ = ν univ
  -- The total weight of the cell's faces equals its scaled volume.
  obtain ⟨C⟩ := exists_bodyCharges (Finset.card_pos.2 hJ) hb
    (fun i => zero_lt_one.trans_le (pricePath_ge_one ha he _ _ _ (Fin.castLE (card_finset_fin_le J) i)))
    hzero (zero_lt_one : (0 : ℝ) < 1)
  have hmass : (μ univ).toReal = (ν univ).toReal := by
    rw [show μ = ∑ i ∈ J, lineArea A i from rfl, measure_finset_sum_apply J _ MeasurableSet.univ, ENNReal.toReal_sum (fun i _ => by
      have := hμi i
      exact measure_ne_top _ _)]
    let L (i : Fin (n + 1)) (x : X) : ℝ :=
      if hi : i ∈ J then e * C.charge (selectedIndex hi) (E x).1 else 0
    have hLc (i : Fin (n + 1)) (hi : i ∈ J) : ContinuousOn (L i) A := by
      simp only [L, dite_eq_left hi]
      exact (((C.continuousOn_charge (selectedIndex hi)).comp hEc.continuousOn hMap).const_mul e)
    have hterm (i : Fin (n + 1)) (hi : i ∈ J) :
        (lineArea A i univ).toReal = ∫ x in A, L i x := by
      have hF := integral_fibre_sections hA.measurableSet ((hLc i hi).integrableOn_compact hA) i
      have ht : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
        continuous_fibrePoint i continuous_id continuous_const
      have hconst : (∫ _ in dropCoordinate i '' A, (1 : ℝ)) =
          (volume (dropCoordinate i '' A)).toReal := by simp [measureReal_def]
      rw [hF.1, lineArea, Measure.map_apply ht.measurable
        MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, ← hconst]
      rw [← integral_indicator (hA.image (continuous_dropCoordinate i)).measurableSet]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ dropCoordinate i '' A
      · rw [indicator_of_mem hy]
        let x := fibrePoint i y 1
        have hf := cell_charge_fibre_integral s ha he hi C
          (show x ∈ A from (fibrePoint_top_mem_bundleCell_iff hi y).2 hy)
        dsimp only at hf
        simp_rw [update_eq_fibrePoint, show dropCoordinate i x = y from dropCoordinate_fibrePoint i y 1] at hf
        simpa only [L, dite_eq_left hi] using hf.symm
      · rw [indicator_of_notMem hy, show (fun t => fibrePoint i y t) ⁻¹' A = ∅ from
          Set.eq_empty_iff_forall_notMem.2 fun t ht =>
            hy ⟨_, ht, dropCoordinate_fibrePoint i y t⟩, setIntegral_empty]
    rw [Finset.sum_congr rfl hterm]
    rw [← integral_finsetSum J (fun i hi => (hLc i hi).integrableOn_compact hA)]
    have hLsum (x : X) (hx : x ∈ A) : (∑ i ∈ J, L i x) = e * C.profile (E x).1 := by
      conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
      rw [← C.charge_sum _ (hMap hx), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (J.orderEmbOfFin rfl).toEmbedding i ∈ J := ((J.orderIsoOfFin rfl) i).property
      have hin : selectedIndex hi = i := (J.orderIsoOfFin rfl).symm_apply_apply i
      simp [L, hin]
    have hmean : (∫ x in A, C.profile (E x).1) = (volume A).toReal := by
      rw [integral_cellCoordinates_fst s ha he J _, C.profile_integral]
      have hconst := integral_cellCoordinates_fst s ha he J (zero_lt_one.trans_le he).ne' (fun _ => 1)
      rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at hconst
      exact hconst.symm
    rw [setIntegral_congr_fun hA.measurableSet hLsum, integral_const_mul, hmean]
    change _ = ((ENNReal.ofReal e • volume.restrict A) univ).toReal
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (zero_le_one.trans he)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hmass

end

end SJA.Auction
