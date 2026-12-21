module

public import SJA.Auction.Rewriting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Interval

namespace SJA.Auction

noncomputable section

/-- The one-good posted price including the empty offer. -/
def oneGoodPrices (r : ℕ) : ℝ := if r = 0 then 0 else 1 / 2

private def oneGoodBuyers : Set (Coordinates 1) := Set.Icc (fun _ => (1 : ℝ) / 2) (fun _ => 1)

private theorem oneGoodBuyers_volume : volume oneGoodBuyers = ENNReal.ofReal (1 / 2) := by
  rw [oneGoodBuyers, Real.volume_Icc_pi, Fin.prod_univ_one]
  norm_num

/-- Each buyer above the posted price is matched to the top type. -/
@[no_expose] def oneGoodMatching : Measure (Coordinates 1 × Coordinates 1) :=
  ((2 : ℝ≥0∞) • (volume.restrict oneGoodBuyers)).map (fun z => (1, z))

private theorem oneGoodMatching_fst : oneGoodMatching.map Prod.fst = faceWeight 0 := by
  have hf : Measurable (fun z : Coordinates 1 => ((1 : Coordinates 1), z)) :=
    measurable_const.prodMk measurable_id
  rw [oneGoodMatching, Measure.map_map measurable_fst hf]
  change ((2 : ℝ≥0∞) • (volume.restrict oneGoodBuyers)).map (fun _ => (1 : Coordinates 1)) = _
  rw [Measure.map_const, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, oneGoodBuyers_volume]
  have htop (y : Coordinates 0) : fibrePoint (0 : Fin 1) y 1 = 1 := by
    funext i
    fin_cases i
    exact fibrePoint_apply_same _ _ _
  have h : (fun y : Coordinates 0 => fibrePoint (0 : Fin 1) y 1) = fun _ => (1 : Coordinates 1) :=
    funext htop
  rw [faceWeight, Fin.sum_univ_one, h, Measure.map_const, Measure.restrict_apply_univ, volume_unitCube]
  have he : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    calc
      _ = ENNReal.ofReal (2 * (1 / 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ = _ := by norm_num
  simp only [he, one_smul]

private theorem oneGoodMatching_snd :
    oneGoodMatching.map Prod.snd = (2 : ℝ≥0∞) • volume.restrict oneGoodBuyers := by
  have hf : Measurable (fun z : Coordinates 1 => ((1 : Coordinates 1), z)) :=
    measurable_const.prodMk measurable_id
  rw [oneGoodMatching, Measure.map_map measurable_snd hf]
  exact Measure.map_id

private theorem dualFeasible_oneGoodMatching : DualFeasible 0 oneGoodMatching := by
  refine ⟨oneGoodMatching_fst, ?_⟩
  rw [oneGoodMatching_snd, bulkWeight, show ENNReal.ofReal ((0 : ℕ) + 2 : ℝ) = 2 by norm_num]
  have hsub : oneGoodBuyers ⊆ unitCube 1 := fun _ hx =>
    ⟨fun i => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hx.1 i), hx.2⟩
  intro U
  simp only [smul_apply, smul_eq_mul]
  gcongr

private theorem cost_oneGoodMatching : dualCost oneGoodMatching = 1 / 4 := by
  have hf : Measurable (fun z : Coordinates 1 => ((1 : Coordinates 1), z)) :=
    measurable_const.prodMk measurable_id
  rw [dualCost, oneGoodMatching, integral_map hf.aemeasurable (continuous_rentCost 1).aestronglyMeasurable,
    integral_smul_measure]
  have he : (∫ z in oneGoodBuyers, rentCost ((1 : Coordinates 1), z)) =
      ∫ z in oneGoodBuyers, (1 - z 0) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    change (∑ i : Fin 1, max (1 - z i) 0) = 1 - z 0
    rw [Fin.sum_univ_one]
    exact max_eq_left (sub_nonneg.2 (hz.2 0))
  rw [he]
  let E := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hE : MeasurePreserving E volume volume := volume_preserving_piUnique _
  have hset : E ⁻¹' Set.Icc ((1 : ℝ) / 2) 1 = oneGoodBuyers := by
    ext x
    unfold oneGoodBuyers
    change x 0 ∈ Set.Icc _ _ ↔ x ∈ Set.Icc _ _
    refine ⟨fun hx => ⟨fun i => ?_, fun i => ?_⟩, fun hx => ⟨hx.1 0, hx.2 0⟩⟩
    · fin_cases i
      exact hx.1
    · fin_cases i
      exact hx.2
  have hi := hE.setIntegral_preimage_emb E.measurableEmbedding (fun t : ℝ => 1 - t) (Set.Icc (1 / 2) 1)
  rw [hset] at hi
  change (∫ z in oneGoodBuyers, (1 - z 0)) = _ at hi
  rw [hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1),
    intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

private theorem revenue_oneGood : (bundleMechanism 1 oneGoodPrices).revenue = 1 / 4 := by
  let M := bundleMechanism 1 oneGoodPrices
  have hM := bundleMechanism_isBundlePricing 1 oneGoodPrices
  have he (x : BuyerType 1) (hx : x.val 0 ≠ 1 / 2) :
      M.payment x = oneGoodBuyers.indicator (fun _ => (1 : ℝ) / 2) x.val := by
    obtain ⟨J, hb, _, hpay⟩ := hM x
    have hcases : J = ∅ ∨ J = Finset.univ :=
      (by decide : ∀ I : Finset (Fin 1), I = ∅ ∨ I = Finset.univ) J
    rcases hcases with rfl | rfl
    · have hl := hb Finset.univ
      simp [bundleUtility, oneGoodPrices] at hl
      have hout : x.val ∉ oneGoodBuyers := fun h =>
        hx (le_antisymm (by linarith) (h.1 0))
      rw [indicator_of_notMem hout, hpay]
      simp [oneGoodPrices]
    · have hl := hb ∅
      simp [bundleUtility, oneGoodPrices] at hl
      have hin : x.val ∈ oneGoodBuyers := ⟨fun i => by
        fin_cases i
        change ((1 : ℝ) / 2) ≤ x.val 0
        simpa only [one_div] using hl, x.property.2⟩
      rw [indicator_of_mem hin, hpay]
      simp [oneGoodPrices]
  have hn : ∀ᵐ x ∂typeMeasure 1, x.val 0 ≠ 1 / 2 := by
    have hset : {x : Coordinates 1 | x 0 = 1 / 2} = {fun _ => (1 : ℝ) / 2} := by
      ext x
      refine ⟨fun hx => Set.mem_singleton_iff.2 (funext fun i => ?_), fun hx => ?_⟩
      · fin_cases i
        exact hx
      · rw [Set.mem_singleton_iff.1 hx]
        rfl
    have ha : ∀ᵐ x ∂(volume : Measure (Coordinates 1)), ¬x 0 = 1 / 2 := by
      rw [ae_iff]
      simp only [not_not]
      rw [hset]
      exact measure_singleton _
    have hb : ∀ᵐ x ∂((typeMeasure 1).map Subtype.val), x 0 ≠ 1 / 2 := by
      rw [typeMeasure, map_comap_subtypeVal (measurableSet_unitCube 1)]
      exact ae_mono Measure.restrict_le_self ha
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable hb
  change (∫ x, M.payment x ∂typeMeasure 1) = _
  rw [integral_congr_ae (hn.mono he), typeMeasure,
    integral_subtype_comap (measurableSet_unitCube 1), integral_indicator (show MeasurableSet oneGoodBuyers from measurableSet_Icc),
    Measure.restrict_restrict (show MeasurableSet oneGoodBuyers from measurableSet_Icc), inter_eq_left.2]
  · rw [setIntegral_const, measureReal_def, oneGoodBuyers_volume]
    norm_num [ENNReal.toReal_ofReal]
  · exact fun _ hx => ⟨fun i => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hx.1 i), hx.2⟩

/-- The explicit one-good plan and menu both attain value one quarter. -/
theorem one_good_example :
    DualFeasible 0 oneGoodMatching ∧ dualCost oneGoodMatching = 1 / 4 ∧
      (bundleMechanism 1 oneGoodPrices).revenue = 1 / 4 :=
  ⟨dualFeasible_oneGoodMatching, cost_oneGoodMatching, revenue_oneGood⟩

/-- The three posted offers for the two-good market. -/
def twoGoodPrices (r : ℕ) : ℝ := if r = 0 then 0 else if r = 1 then 2 / 3 else (4 - Real.sqrt 2) / 3

/-- The two-good prices in Proposition `prop:sja-two` are optimal. -/
theorem two_good_example :
    PriceRecursion 2 twoGoodPrices ∧
    ∀ N : Mechanism 2, N.Truthful → N.IndividuallyRational →
      N.revenue ≤ (bundleMechanism 2 twoGoodPrices).revenue := by
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  have hb : a 1 = 1 + Real.sqrt 2 := by
    have hcal := ha.2 2
    exact (calibrated_two_iff _ ha.first_eq_one (ha.1.monotone (by decide))).1 hcal
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  let e := ((2 : ℕ) : ℝ) + 1
  have he : e = 3 := by norm_num [e]
  obtain ⟨s⟩ := exists_pricePathSolution (m := 2) (e := e) ha (by rw [he]; norm_num)
    (by rw [he]; norm_num)
  have hcanonical : PriceRecursion 2 s.price := s.priceRecursion ha
  have h1 : s.price 1 = 2 / 3 := by
    have hstep : PriceStep 2 1 s.price (s.price 1) := by
      simpa [PriceStep] using hcanonical.2 1 (by decide) (by decide)
    have hv := (first_price_eq (by decide : 0 < (2 : ℕ)) s.price (s.price 1)).1 hstep
    norm_num at hv ⊢
    exact hv
  have h2 : s.price 2 = (4 - Real.sqrt 2) / 3 := by
    have h := s.root_eq_end_of_le_cap ha (by rw [he]; norm_num) (by decide : 1 + 1 ≤ 2)
      (by rw [hb, he]; linarith)
    rw [PricePathSolution.price, h, he, reductionBefore_succ a 3 2 1, reductionBefore_succ a 3 2 0,
      reductionBefore_zero, entryReduction, entryReduction, ha.first_eq_one, hb]
    rw [ite_eq_left (by decide : 0 < 2), ite_eq_left (by decide : 1 < 2),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 3 - 1), max_eq_left (by linarith)]
    ring
  have hprices (j : ℕ) (hj : j ≤ 2) : s.price j = twoGoodPrices j := by
    interval_cases j <;> simp [twoGoodPrices, h1, h2]
  have hrec : PriceRecursion 2 twoGoodPrices := by
    refine ⟨by simp [twoGoodPrices], fun r hr₀ hr => ?_⟩
    have he : priceRegion r twoGoodPrices = priceRegion r s.price := by
      ext x
      simp only [priceRegion, mem_ofPred_eq]
      apply and_congr_right
      intro _
      exact forall_congr' fun I => by rw [hprices _ ((card_finset_fin_le I).trans hr)]
    unfold PriceEquation
    rw [he]
    exact hcanonical.2 _ hr₀ hr
  refine ⟨hrec, ?_⟩
  obtain ⟨_, p, _, M, _, hp, _, _, _, hM, _, _, _, _, _, hm, _⟩ := rewriting_main 1
  let B := bundleMechanism 2 twoGoodPrices
  have hB := bundleMechanism_isBundlePricing 2 twoGoodPrices
  have hBM : M.IsBundlePricing twoGoodPrices := by
    intro x
    obtain ⟨J, hJ, halloc, hpay⟩ := hM x
    have he (I : Finset (Fin 2)) : p I.card = twoGoodPrices I.card :=
      hp.unique_prices hrec _ (card_finset_fin_le I)
    refine ⟨J, fun I => ?_, halloc, hpay.trans (he J)⟩
    have h := hJ I
    unfold bundleUtility at h ⊢
    rwa [he I, he J] at h
  have hrev := bundle_pricing_revenue_eq hBM hB
  intro N hN hn
  exact (hm.2 ⟨N, hN, hn, rfl⟩).trans_eq hrev

end

end SJA.Auction
