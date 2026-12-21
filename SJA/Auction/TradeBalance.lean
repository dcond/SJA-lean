module

public import SJA.Auction.Rewriting
import SJA.SimplexScaling
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- The total bulk weight of trading buyers minus the total upper-face
area is the sum of the corresponding differences by purchase cell. -/
theorem trade_weight_eq_sum_cells {n : ℕ} (d : Coordinates (n + 1))
    (hd : ∀ i, d i < 1) (M : ℝ) :
    let q := partialSum d
    M * (volume (strictTradeRegion (n + 1) q)).toReal - (n + 1 : ℝ) =
      ∑ J ∈ Finset.univ.erase (∅ : Finset (Fin (n + 1))),
        (M * (volume (bundleCell q J)).toReal - (cellArea q J univ).toReal) := by
  classical
  let q := partialSum d
  let m := n + 1
  have he : bundleCell (m := m) q ∅ = priceRegion m q := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, fun J _ => sub_nonpos.1 ?_⟩
      have h := hx.2 J
      simpa [bundleUtility, q, partialSum_zero] using h
    · intro hx
      refine ⟨hx.1, fun J => ?_⟩
      by_cases hJ : J.Nonempty
      · simpa [bundleUtility, q, partialSum_zero] using sub_nonpos.2 (hx.2 J hJ)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hJ]
  have hV (J : Finset (Fin m)) : volume (bundleCell q J) ≠ ∞ := by
    exact ne_of_lt ((measure_mono (show bundleCell q J ⊆ unitCube m from fun _ hx => hx.1)).trans_lt
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top))
  have ht := congrArg (fun μ : Measure (Coordinates m) => μ univ) (restrict_unitCube_eq_sum_cells q)
  rw [Measure.restrict_apply_univ, volume_unitCube, measure_finset_sum_apply _ _ MeasurableSet.univ] at ht
  simp only [Measure.restrict_apply_univ] at ht
  have hvol : (volume (strictTradeRegion m q)).toReal =
      ∑ J ∈ Finset.univ.erase (∅ : Finset (Fin m)), (volume (bundleCell q J)).toReal := by
    have h := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun J _ => hV J),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin m))), he] at h
    have hsub : priceRegion m q ⊆ unitCube m := fun _ hx => hx.1
    have hf : volume (unitCube m) ≠ ∞ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
    have hs : (volume (unitCube m \ priceRegion m q)).toReal =
        (volume (unitCube m)).toReal - (volume (priceRegion m q)).toReal :=
      measureReal_sdiff hsub (isClosed_priceRegion m q).measurableSet hf
    rw [strictTradeRegion_eq_sdiff, hs, volume_unitCube, ENNReal.toReal_one]
    linarith only [h]
  have hface := congrArg (fun μ : Measure (Coordinates m) => μ univ) (faceWeight_eq_sum_cellArea hd)
  rw [measure_finset_sum_apply _ _ MeasurableSet.univ] at hface
  have hF : faceWeight n univ = (m : ℝ≥0∞) := by
    unfold faceWeight
    rw [measure_finset_sum_apply _ _ MeasurableSet.univ]
    have hf (i : Fin m) : ((volume.restrict (unitCube n)).map (fun y => fibrePoint i y 1)) univ = 1 := by
      have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
        continuous_fibrePoint i continuous_id continuous_const
      rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, volume_unitCube]
    simp_rw [hf]
    simp [m]
  have hfaceReal := congrArg ENNReal.toReal hface
  have hfinite := faceWeight_finite n
  rw [hF, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun J hJ =>
    ((Finset.single_le_sum (f := fun K => cellArea q K univ) (fun _ _ => zero_le) hJ).trans_lt
      (hface ▸ measure_lt_top (faceWeight n) univ)).ne)] at hfaceReal
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin m)))] at hfaceReal
  have hzero : cellArea (n := n) q ∅ univ = 0 := by simp [cellArea]
  rw [hzero, ENNReal.toReal_zero, add_zero] at hfaceReal
  change M * (volume (strictTradeRegion m q)).toReal - ((n : ℝ) + 1) = _
  rw [hvol, ← Nat.cast_succ, hfaceReal, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem PricePathSolution.prefix_eq_truncated_path {a : ℕ → ℝ} {e : ℝ} {m r : ℕ}
    (s : PricePathSolution a e m) (hr : r ≤ m) :
    takePrefix (s.entries m) hr =
      pricePath a e r r (min (s.reduction m) (reductionBefore a e r r)) := by
  let t := min (s.reduction m) (reductionBefore a e r r)
  have ht : t ≤ reductionBefore a e m r :=
    (min_le_right _ _).trans_eq (reductionBefore_eq_of_limit_le le_rfl hr)
  change pricePath a e m r (s.reduction m) = pricePath a e r r t
  rw [← pricePath_eq_of_limit hr le_rfl ht]
  rcases le_total (s.reduction m) (reductionBefore a e r r) with h | h
  · rw [show t = s.reduction m from min_eq_left h]
  · have ht' : reductionBefore a e m r = t :=
      (reductionBefore_eq_of_limit_le hr le_rfl).trans (min_eq_right h).symm
    funext i
    have hmon := (reductionBefore_monotone a e m (Nat.succ_le_of_lt i.isLt)).trans_eq ht'
    rw [pricePath_eq_cap_sub_of_ge i (hmon.trans (min_le_left _ _)),
      pricePath_eq_cap_sub_of_ge i hmon]

private theorem PricePathSolution.effectivePriceRegion_eq_body {a : ℕ → ℝ} {e : ℝ} {m r : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) (hr : r ≤ m) :
    priceRegion r (partialSum s.increments) =
      K (e⁻¹ • reflectedList e (takePrefix (s.entries m) hr)) := by
  let b := takePrefix (s.entries m) hr
  have he₀ : 0 < e := zero_lt_one.trans_le he
  have htail (k : ℕ) (hk : k ≤ r) :
      partialSum (e⁻¹ • reflectedList e b) r - partialSum (e⁻¹ • reflectedList e b) (r - k) =
        partialSum s.increments k := by
    calc
      _ = e⁻¹ * ((k : ℝ) * e - partialSum b k) := by
        rw [partialSum_scale, partialSum_scale, ← mul_sub, tailSum_reflectedList _ _ hk]
      _ = partialSum (s.scaledReflectedEntries m) m -
          partialSum (s.scaledReflectedEntries m) (m - k) := by
        unfold PricePathSolution.scaledReflectedEntries
        rw [partialSum_scale, partialSum_scale, ← mul_sub, tailSum_reflectedList _ _ (hk.trans hr),
          partialSum_takePrefix _ hr hk]
      _ = _ := (s.tailSum_scaledReflectedEntries ha he (hk.trans hr) le_rfl).trans
        (s.partialSum_increments ha he (hk.trans hr)).symm
  have hlt (i : Fin r) : (e⁻¹ • reflectedList e b) i < 1 := by
    change e⁻¹ * (e - b i.rev) < 1
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one he₀]
    exact sub_lt_self _ (zero_lt_one.trans_le
      (pricePath_ge_one ha he (s.reduction m) m m (Fin.castLE hr i.rev)))
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1, fun J => ?_⟩
    rw [htail _ (card_finset_fin_le J)]
    by_cases hJ : J.Nonempty
    · exact hx.2 J hJ
    · simp [Finset.not_nonempty_iff_eq_empty.1 hJ]
  · intro hx
    refine ⟨⟨hx.1, fun i => coordinate_le_cap_of_mem_K hx (fun j => (hlt j).le) i⟩, fun J _ => ?_⟩
    exact (hx.2 J).trans_eq (htail _ (card_finset_fin_le J))

/-- The deficiency at every effective-price prefix equals the excess
probability of trade times the scale factor (Lemma `lem:sja-trade-balance`). -/
theorem PricePathSolution.trade_balance {a : ℕ → ℝ} {m r : ℕ}
    (s : PricePathSolution a ((m : ℝ) + 1) m) (ha : StrictCalibratedSequence a)
    (hr₀ : 0 < r) (hr : r ≤ m) :
    D (takePrefix (s.entries m) hr) =
      ((m : ℝ) + 1) ^ r *
        ((volume (strictTradeRegion r (partialSum s.increments))).toReal - (r : ℝ) / ((m : ℝ) + 1)) := by
  let e := (m : ℝ) + 1
  have he : 1 ≤ e := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have he₀ : 0 < e := zero_lt_one.trans_le he
  let b := takePrefix (s.entries m) hr
  have hV : V (reflectedList e b) + D b = e ^ (r - 1) * (e - r) := by
    cases r with
    | zero => omega
    | succ k =>
      let t := min (s.reduction m) (reductionBefore a e (k + 1) (k + 1))
      have h₀ : 0 ≤ t := le_min (s.reduction_mem _ le_rfl).1
        (by simpa only [reductionBefore_zero] using
          reductionBefore_monotone a e (k + 1) (Nat.zero_le (k + 1)))
      have h := reflected_volume_add_deficiency ha he (n := k) le_rfl ⟨h₀, min_le_right _ _⟩
      dsimp only [b]
      rw [s.prefix_eq_truncated_path hr]
      simpa only [Nat.succ_sub_one] using h
  have hv : (volume (priceRegion r (partialSum s.increments))).toReal =
      e⁻¹ ^ r * V (reflectedList e b) := by
    rw [s.effectivePriceRegion_eq_body ha he hr, K_smul_eq _ (inv_pos.2 he₀),
      volume_smul_coordinates (inv_nonneg.2 he₀.le)]
    rfl
  have hsub : priceRegion r (partialSum s.increments) ⊆ unitCube r := fun _ hx => hx.1
  have hf : volume (unitCube r) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  rw [strictTradeRegion_eq_sdiff, show (volume (unitCube r \ priceRegion r (partialSum s.increments))).toReal =
    (volume (unitCube r)).toReal - (volume (priceRegion r (partialSum s.increments))).toReal from
      measureReal_sdiff hsub (isClosed_priceRegion r _).measurableSet hf, volume_unitCube, ENNReal.toReal_one, hv]
  change D b = e ^ r * (1 - e⁻¹ ^ r * V (reflectedList e b) - (r : ℝ) / e)
  have hpow : e ^ r = e ^ (r - 1) * e := by
    conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ]
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ he₀.ne', one_pow, one_mul,
    mul_one, hpow]
  calc
    D b = e ^ (r - 1) * (e - (r : ℝ)) - V (reflectedList e b) := by linarith
    _ = _ := by field_simp; ring

theorem PricePathSolution.deficiency_effective_nonnegative {a : ℕ → ℝ} {e : ℝ} {m r : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (hr₀ : 0 < r) (hr : r ≤ m) :
    0 ≤ D (takePrefix (s.entries m) hr) :=
  sub_nonneg.2 ((s.feasible_entries ha he le_rfl).2 r hr₀ hr)

theorem PricePathSolution.deficiency_active_eq_zero {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin m)) (hJ : J.Nonempty)
    (hactive : volume (bundleCell (partialSum s.increments) J) ≠ 0) :
    D (takePrefix (s.entries m) (card_finset_fin_le J)) = 0 := by
  have hj := card_finset_fin_le J
  have hj₀ := Finset.card_pos.2 hJ
  rcases hj.eq_or_lt with heq | hlt
  · have hfull (k : ℕ) (hk : k ≤ m) (hk₀ : 0 < k) (hkm : k = m) :
        D (takePrefix (s.entries m) hk) = 0 := by
      subst k
      exact s.deficiency_eq_zero m hk₀ le_rfl
    exact hfull J.card hj hj₀ heq
  · have hr : s.reduction J.card < s.reduction m := by
      by_contra! hh
      apply hactive
      apply volume_bundleCell_of_flat_price hlt
      rw [s.partialSum_increments ha he hj, s.partialSum_increments ha he le_rfl, min_self]
      exact min_eq_right (div_le_div_of_nonneg_right hh (zero_le_one.trans he))
    exact (s.prefix_calibrated_of_lt ha he hj le_rfl hr).2 _ hj₀ le_rfl

end

end SJA.Auction
