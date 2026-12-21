module

public import SJA.Auction
public import SJA.Auction.MatchingDuality
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- Theorem 2 of the December 19 rewrite. -/
theorem sim_body_isoperimetric {n : ℕ} {b : Coordinates (n + 1)}
    (hsorted : Sorted b) (hpositive : 0 < b 0)
    (hprefix : ∀ k, 0 < k → ∀ hk : k < n + 1, 0 ≤ D (takePrefix b hk.le))
    (hbalance : D b = 0) {E : Set (Coordinates (n + 1))} (hE : IsCompact E) (hsub : E ⊆ K b) :
    (volume E).toReal ≤ projectionSum E := by
  apply volume_le_projections_of_subset (a := b) _ hpositive (sub_eq_zero.1 hbalance).symm hE hsub
  refine ⟨hsorted, fun k hk hkn => ?_⟩
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · change P b ≤ V b
    exact (sub_eq_zero.1 hbalance).ge
  · exact sub_nonneg.1 (hprefix k hk hlt)

/-- The entire body attains the projection-to-volume ratio in Theorem 4. -/
theorem sim_body_projection_ratio_minimum {n : ℕ} {b : Coordinates (n + 1)}
    (hsorted : Sorted b) (hpositive : 0 < b 0)
    (hprefix : ∀ k, 0 < k → ∀ hk : k < n + 1, 0 ≤ D (takePrefix b hk.le))
    (hbalance : D b = 0) :
    IsLeast {r : ℝ | ∃ E : Set (Coordinates (n + 1)), IsCompact E ∧ E ⊆ K b ∧
      0 < (volume E).toReal ∧ r = projectionSum E / (volume E).toReal} 1 := by
  have hV : 0 < V b := V_pos_of_uniform_lower_bound hpositive (fun i => hsorted.2 (Fin.zero_le i))
  refine ⟨⟨K b, isCompact_K b, Subset.rfl, hV, ?_⟩, ?_⟩
  · change 1 = P b / V b
    rw [← sub_eq_zero.1 hbalance, div_self hV.ne']
  · rintro r ⟨E, hE, hsub, hvol, rfl⟩
    exact (le_div_iff₀ hvol).2 (by
      simpa only [one_mul] using sim_body_isoperimetric hsorted hpositive hprefix hbalance hE hsub)

theorem PricePathSolution.strict_positive_discounts {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) :
    ∀ i j : Fin m, i < j → 0 < s.increments j → s.increments j < s.increments i := by
  intro i j hij hj
  change (0 : ℝ) < (e - pricePath a e m m (s.reduction m) j) / e at hj
  have he₀ := zero_lt_one.trans_le he
  have hb : pricePath a e m m (s.reduction m) j < e := sub_pos.1 ((div_pos_iff_of_pos_right he₀).1 hj)
  have hred : reductionBefore a e m j.val < s.reduction m := by
    by_contra! h
    exact hb.ne (pricePath_eq_cap_of_le j h)
  have hcap : a j.val < e := by
    by_contra! h
    have hp := cap_sub_entryReduction_le_pricePath a e (s.reduction m) m m j
    rw [entryReduction, ite_eq_left j.isLt, max_eq_right (sub_nonpos.2 h), sub_zero] at hp
    exact hb.not_ge hp
  have hp := cap_sub_entryReduction_le_pricePath a e (s.reduction m) m m j
  rw [entryReduction, ite_eq_left j.isLt, max_eq_left (sub_nonneg.2 hcap.le), sub_sub_cancel] at hp
  have hi : pricePath a e m m (s.reduction m) i = a i.val := by
    rw [pricePath_eq_cap_sub_of_ge i ((reductionBefore_monotone a e m
      (Nat.succ_le_of_lt hij)).trans hred.le), entryReduction, ite_eq_left i.isLt,
      max_eq_left (sub_nonneg.2 ((ha.1.monotone hij.le).trans hcap.le)), sub_sub_cancel]
  change (e - pricePath a e m m (s.reduction m) j) / e <
    (e - pricePath a e m m (s.reduction m) i) / e
  rw [hi]
  exact div_lt_div_of_pos_right (sub_lt_sub_left ((ha.1 hij).trans_le hp) _) he₀

/-- The signs and strict ordering of the positive increments of the
effective prices. The indexing by `Fin m` puts the first increment at zero. -/
def QuantityDiscounts (m : ℕ) (q : ℕ → ℝ) : Prop :=
  let d (i : Fin m) := q (i.val + 1) - q i.val
  (∀ i, 0 ≤ d i ∧ d i < 1) ∧ Antitone d ∧
  ∀ i j : Fin m, i < j → 0 < d j → d j < d i

theorem PricePathSolution.quantityDiscounts {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) :
    QuantityDiscounts m (partialSum s.increments) := by
  have h (i : Fin m) : partialSum s.increments (i.val + 1) - partialSum s.increments i.val =
      s.increments i := by
    rw [partialSum_add_entry _ i, add_sub_cancel_left]
  unfold QuantityDiscounts
  simp only [h]
  exact ⟨s.increments_bounds ha he, s.increments_antitone ha he, s.strict_positive_discounts ha he⟩

theorem PricePathSolution.rent_difference_eq_cost_on_pairs {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {xz : Coordinates (n + 1) × Coordinates (n + 1)}
    (hxz : xz ∈ auctionPairs n (partialSum s.increments)) :
    extendFromCube (bundleMechanism (n + 1) s.price).utility xz.1 -
      extendFromCube (bundleMechanism (n + 1) s.price).utility xz.2 = rentCost xz := by
  classical
  obtain ⟨J, hJ⟩ := mem_iUnion.1 hxz
  obtain ⟨i, hi'⟩ := mem_iUnion.1 hJ
  obtain ⟨hi, z, hz, rfl⟩ := mem_iUnion.1 hi'
  have hx := update_one_mem_bundleCell hz hi
  let x₀ : BuyerType (n + 1) := ⟨z, hz.1⟩
  let x₁ : BuyerType (n + 1) := ⟨Function.update z i 1, hx.1⟩
  let q := partialSum s.increments
  let u := (bundleMechanism (n + 1) s.price).utility
  change extendFromCube u x₁.val - extendFromCube u x₀.val = rentCost (x₁.val, x₀.val)
  rw [extendFromCube_apply, extendFromCube_apply]
  dsimp only [u]
  rw [s.utility_eq_of_mem_bundleCell ha he x₁ hx,
    s.utility_eq_of_mem_bundleCell ha he x₀ hz]
  change bundleUtility q (Function.update z i 1) J - bundleUtility q z J = rentCost (Function.update z i 1, z)
  rw [bundleUtility_update, ite_eq_left hi]
  unfold rentCost
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [max_eq_left (sub_nonneg.2 (hz.1.2 i))]
  · intro j _ hji
    simp [Function.update_of_ne hji]

theorem PricePathSolution.revenue_eq_matching_cost {a : ℕ → ℝ} {n : ℕ}
    (s : PricePathSolution a ((n : ℝ) + 2) (n + 1)) (ha : StrictCalibratedSequence a)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))}
    (hγ : DualFeasible n γ)
    (hpair : γ (auctionPairs n (partialSum s.increments))ᶜ = 0)
    (hbulk : γ.map Prod.snd + exclusionWeight n (partialSum s.increments) = bulkWeight n) :
    (bundleMechanism (n + 1) s.price).revenue = dualCost γ := by
  let M := bundleMechanism (n + 1) s.price
  let q := partialSum s.increments
  have he : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgap := M.duality_gap (bundleMechanism_truthful _ _) hγ hbulk
  have hgood : ∀ᵐ xz ∂γ, xz ∈ auctionPairs n q := mem_ae_iff.2 hpair
  have hmatch : (∫ xz, rentCost xz -
      (extendFromCube M.utility xz.1 - extendFromCube M.utility xz.2) ∂γ) = 0 := by
    rw [← integral_zero (μ := γ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [hgood] with xz hxz
    rw [s.rent_difference_eq_cost_on_pairs ha he hxz, sub_self]
  have hout : (∫ x, extendFromCube M.utility x ∂exclusionWeight n q) = 0 := by
    rw [← integral_zero (μ := exclusionWeight n q) (G := ℝ)]
    apply integral_congr_ae
    have hae : ∀ᵐ x ∂exclusionWeight n q, x ∈ bundleCell q ∅ :=
      Measure.ae_smul_measure (ae_restrict_mem (isClosed_bundleCell q ∅).measurableSet (μ := volume)) _
    filter_upwards [hae] with x hx
    let z : BuyerType (n + 1) := ⟨x, hx.1⟩
    change extendFromCube M.utility z.val = 0
    rw [extendFromCube_apply, s.utility_eq_of_mem_bundleCell ha he z hx]
    simp [bundleUtility]
  rw [hmatch, hout, add_zero] at hgap
  exact (sub_eq_zero.1 hgap).symm

/-- The set over which the seller takes the supremum in (P). -/
def primalRevenues (m : ℕ) : Set ℝ :=
  {r | ∃ M : Mechanism m, M.Truthful ∧ M.IndividuallyRational ∧ M.revenue = r}

/-- The set over which the seller takes the infimum in (D). -/
def dualCosts (n : ℕ) : Set ℝ :=
  {c | ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), DualFeasible n γ ∧ dualCost γ = c}

/-- An offer induces trade in the recursion when its utility is strictly
positive. This event is independent of how a mechanism resolves ties. -/
def strictTradeRegion (r : ℕ) (p : ℕ → ℝ) : Set (Coordinates r) :=
  {x ∈ unitCube r | ∃ J : Finset (Fin r), J.Nonempty ∧ 0 < bundleUtility p x J}

theorem strictTradeRegion_eq_sdiff (r : ℕ) (p : ℕ → ℝ) :
    strictTradeRegion r p = unitCube r \ priceRegion r p := by
  classical
  ext x
  constructor
  · rintro ⟨hx, J, hJ, hu⟩
    exact ⟨hx, fun hn => (sub_pos.1 hu).not_ge (hn.2 J hJ)⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    by_contra! h
    exact hn ⟨hx, fun J hJ => sub_nonpos.1 (h J hJ)⟩

/-- Equation (6) in the rewrite, expressed as a probability of strict
trade with the original denominator fixed across dimensions. -/
theorem priceEquation_iff_tradeProbability (m r : ℕ) (p : ℕ → ℝ) :
    PriceEquation m r p ↔ (volume (strictTradeRegion r p)).toReal = (r : ℝ) / ((m : ℝ) + 1) := by
  have hsub : priceRegion r p ⊆ unitCube r := fun _ hx => hx.1
  have hfinite : volume (unitCube r) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  rw [strictTradeRegion_eq_sdiff, show (volume (unitCube r \ priceRegion r p)).toReal =
      (volume (unitCube r)).toReal - (volume (priceRegion r p)).toReal from
      measureReal_sdiff hsub (isClosed_priceRegion r p).measurableSet hfinite]
  rw [volume_unitCube, ENNReal.toReal_one]
  unfold PriceEquation
  constructor <;> intro h <;> linarith

/-- Uniqueness as a list, with no claims about values of the indexing
function beyond the last price. -/
theorem PriceRecursion.unique_prices {m : ℕ} {p p' : ℕ → ℝ}
    (hp : PriceRecursion m p) (hp' : PriceRecursion m p') :
    ∀ k ≤ m, p k = p' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · exact hp.1.trans hp'.1.symm
    obtain ⟨t, _, ht⟩ := priceStep_existsUnique hk₀ hk p
      (fun j hj hjk => hp.2 j hj (hjk.le.trans hk))
    have hprior (j : ℕ) (_ : 0 < j) (hjk : j < k) : p j = p' j :=
      ih j hjk (hjk.le.trans hk)
    have hpstep : PriceStep m k p (p k) := by simpa [PriceStep] using hp.2 k hk₀ hk
    have hp'step : PriceStep m k p' (p' k) := by simpa [PriceStep] using hp'.2 k hk₀ hk
    exact (ht _ hpstep).trans (ht _ ((priceStep_congr hprior).2 hp'step)).symm

/-- Expected revenue is independent of the measurable choice of a
utility-maximizing bundle at a tie. -/
theorem bundle_pricing_revenue_eq {n : ℕ} {p : ℕ → ℝ} {M N : Mechanism (n + 1)}
    (hM : M.IsBundlePricing p) (hN : N.IsBundlePricing p) : M.revenue = N.revenue := by
  have hu : M.utility = N.utility := by
    funext x
    obtain ⟨J, hJ, _, _⟩ := hM x
    exact (M.utility_eq_of_bestBundle hM x hJ).trans (N.utility_eq_of_bestBundle hN x hJ).symm
  rw [M.revenue_eq_integrals (M.truthful_of_bundlePricing hM),
    N.revenue_eq_integrals (N.truthful_of_bundlePricing hN), hu]

/-- Theorems 1 and 3 of the December 19 rewrite. The matching saturates
each used face and leaves precisely the weight on the exclusion region.
Its cost attains the dual infimum and equals the attained primal supremum. -/
theorem rewriting_main (n : ℕ) :
    (∀ r, 0 < r → r ≤ n + 1 → ∀ p : ℕ → ℝ,
      (∀ j, 0 < j → j < r → PriceEquation (n + 1) j p) →
      ∃! t, PriceStep (n + 1) r p t) ∧
    ∃ (p q : ℕ → ℝ) (M : Mechanism (n + 1))
      (γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))),
      PriceRecursion (n + 1) p ∧ q 0 = 0 ∧
      (∀ j ≤ n + 1, q j = min (p j) (p (n + 1))) ∧ QuantityDiscounts (n + 1) q ∧
      M.IsBundlePricing p ∧ M.Truthful ∧ M.IndividuallyRational ∧
      DualFeasible n γ ∧ γ (auctionPairs n q)ᶜ = 0 ∧
      γ.map Prod.snd + exclusionWeight n q = bulkWeight n ∧
      IsGreatest (primalRevenues (n + 1)) M.revenue ∧ IsLeast (dualCosts n) (dualCost γ) ∧
      M.revenue = sSup (primalRevenues (n + 1)) ∧
      M.revenue = sInf (dualCosts n) ∧ M.revenue = dualCost γ := by
  refine ⟨fun _ hr₀ hr _ hp => priceStep_existsUnique hr₀ hr _ hp, ?_⟩
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  have he : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : ((n + 1 : ℕ) : ℝ) < (n : ℝ) + 2 := by push_cast; linarith
  obtain ⟨s⟩ := exists_pricePathSolution ha he hm
  let M := bundleMechanism (n + 1) s.price
  let q := partialSum s.increments
  obtain ⟨γ, _, hsupp, hfst, hbulk⟩ := s.exists_global_matching ha
  have hγ : DualFeasible n γ := ⟨hfst, hbulk ▸ Measure.le_add_right le_rfl⟩
  have ht : M.Truthful := bundleMechanism_truthful _ _
  have hir : M.IndividuallyRational := bundleMechanism_individuallyRational _ s.price_zero
  have hcost : M.revenue = dualCost γ := s.revenue_eq_matching_cost ha hγ hsupp hbulk
  have hp : PriceRecursion (n + 1) s.price := by
    have heq : ((n : ℝ) + 2) = (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    have hp' {e : ℝ} (s' : PricePathSolution a e (n + 1))
        (he' : e = (((n + 1 : ℕ) : ℝ) + 1)) : PriceRecursion (n + 1) s'.price := by
      subst e
      exact s'.priceRecursion ha
    exact hp' s heq
  have hP : IsGreatest (primalRevenues (n + 1)) M.revenue := by
    refine ⟨⟨M, ht, hir, rfl⟩, ?_⟩
    rintro r ⟨N, htN, hirN, rfl⟩
    exact (N.revenue_le_dualCost htN hirN hγ).trans_eq hcost.symm
  have hD : IsLeast (dualCosts n) (dualCost γ) := by
    refine ⟨⟨γ, hγ, rfl⟩, ?_⟩
    rintro c ⟨η, hη, rfl⟩
    exact hcost.symm.trans_le (M.revenue_le_dualCost ht hir hη)
  exact ⟨s.price, q, M, γ, hp, partialSum_zero _, fun _ hj => s.partialSum_increments ha he hj,
    s.quantityDiscounts ha he, bundleMechanism_isBundlePricing _ _, ht, hir, hγ, hsupp, hbulk,
    hP, hD, hP.csSup_eq.symm, hcost.trans hD.csInf_eq.symm, hcost⟩

/-- The empty market also has a primal and dual optimum, both of value
zero. Its first marginal is the zero sum of face measures. -/
theorem rewriting_zero_goods :
    ∃ (p : ℕ → ℝ) (M : Mechanism 0) (γ : Measure (Coordinates 0 × Coordinates 0)),
      PriceRecursion 0 p ∧ QuantityDiscounts 0 p ∧ M.IsBundlePricing p ∧
      M.Truthful ∧ M.IndividuallyRational ∧ γ.map Prod.fst = 0 ∧
      γ.map Prod.snd + volume.restrict (unitCube 0) = volume.restrict (unitCube 0) ∧
      IsGreatest (primalRevenues 0) M.revenue ∧
      IsLeast {c | ∃ η : Measure (Coordinates 0 × Coordinates 0), η.map Prod.fst = 0 ∧
        η.map Prod.snd ≤ volume.restrict (unitCube 0) ∧ dualCost η = c} (dualCost γ) ∧
      M.revenue = dualCost γ := by
  let p : ℕ → ℝ := fun _ => 0
  let M := bundleMechanism 0 p
  have hpricing : M.IsBundlePricing p := bundleMechanism_isBundlePricing _ _
  have ht : M.Truthful := M.truthful_of_bundlePricing hpricing
  have hir : M.IndividuallyRational := M.individuallyRational_of_bundlePricing hpricing rfl
  have hrev : M.revenue = 0 := by
    unfold Mechanism.revenue
    calc
      (∫ x, M.payment x ∂typeMeasure 0) = ∫ _ : BuyerType 0, (0 : ℝ) ∂typeMeasure 0 := by
        apply integral_congr_ae
        filter_upwards [] with x
        obtain ⟨J, _, _, h⟩ := hpricing x
        exact h
      _ = 0 := by simp
  have hdiscount : QuantityDiscounts 0 p := by
    unfold QuantityDiscounts
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hcost : dualCost (0 : Measure (Coordinates 0 × Coordinates 0)) = 0 := by simp [dualCost]
  refine ⟨p, M, 0, ⟨rfl, by omega⟩, hdiscount, hpricing, ht, hir, by simp, by simp, ?_, ?_,
    hrev.trans hcost.symm⟩
  · refine ⟨⟨M, ht, hir, rfl⟩, ?_⟩
    rintro r ⟨N, _, hirN, rfl⟩
    rw [hrev]
    apply integral_nonpos
    intro x
    have h := hirN x
    change 0 ≤ (∑ i : Fin 0, x.val i * N.allocation x i) - N.payment x at h
    simpa using h
  · refine ⟨⟨0, by simp, by rw [Measure.map_zero]; exact bot_le, rfl⟩, ?_⟩
    rintro r ⟨η, _, _, rfl⟩
    rw [hcost]
    apply integral_nonneg
    intro x
    simp [rentCost]

end

end SJA.Auction
