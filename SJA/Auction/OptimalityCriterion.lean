module

public import SJA.Auction.CellLift
public import SJA.Auction.CellDominance
public import SJA.Auction.Rewriting
public import SJA.Auction.TradeBalance
import Mathlib.Tactic
import SJA.Path

@[expose] public section

open MeasureTheory Set

namespace SJA.Auction

noncomputable section

/-- The balance and projection inequalities for the active sizes of a menu. -/
def ActiveBodyProjectionConditions {n : ℕ} (d : Coordinates (n + 1)) : Prop :=
  ∀ (J : Finset (Fin (n + 1))) j (hj : J.card = j + 1),
    volume (bundleCell (partialSum d) J) ≠ 0 →
    let b := takePrefix (shortfallEntries ((n : ℝ) + 2) d) (hj ▸ card_finset_fin_le J)
    D b = 0 ∧ ∀ E : Set (Coordinates (j + 1)), IsCompact E → E ⊆ K b →
      (volume E).toReal ≤ projectionSum E

/-- The general optimality criterion for a discounted quantity menu
(Theorem `thm:sja-opt`). -/
theorem discounted_menu_optimal {n : ℕ} (d : Coordinates (n + 1))
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hall : ActiveBodyProjectionConditions d) :
    let M := bundleMechanism (n + 1) (partialSum d)
    ∃ γ, DualFeasible n γ ∧ M.revenue = sSup (primalRevenues (n + 1)) ∧
      M.revenue = sInf (dualCosts n) ∧ M.revenue = dualCost γ := by
  let M := bundleMechanism (n + 1) (partialSum d)
  have he : 0 < (n : ℝ) + 2 := by positivity
  obtain ⟨γ, hγ, hcost, hP, hD⟩ := optimal_of_cell_matchings d hd₁ fun J hJ =>
    exists_cell_matching_of_hall hd₀ hd₁ hd he J hJ (hall J)
  have hmax : IsGreatest (primalRevenues (n + 1)) M.revenue := by
    refine ⟨⟨M, bundleMechanism_truthful _ _,
      bundleMechanism_individuallyRational _ (partialSum_zero d), rfl⟩, ?_⟩
    rintro _ ⟨N, ht, hir, rfl⟩
    exact hP N ht hir
  have hmin : IsLeast (dualCosts n) (dualCost γ) := by
    refine ⟨⟨γ, hγ, rfl⟩, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hD ρ hρ
  exact ⟨γ, hγ, hmax.csSup_eq.symm, hcost.trans hmin.csInf_eq.symm, hcost⟩

/-- The stochastic dominance statement for any active bundle under the
hypotheses of the general optimality criterion (Corollary `cor:sja-fosd`). -/
theorem discounted_cell_stochastic_dominance {n : ℕ} (d : Coordinates (n + 1))
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hall : ActiveBodyProjectionConditions d)
    (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hactive : volume (bundleCell (partialSum d) J) ≠ 0) :
    let q := partialSum d
    ∃ ρ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = (cellArea q J univ)⁻¹ • cellArea q J ∧
      ρ.map Prod.snd = (volume (bundleCell q J))⁻¹ • volume.restrict (bundleCell q J) ∧
      ∀ᵐ xz ∂ρ, xz.2 ≤ xz.1 ∧ ∀ i ∉ J, xz.1 i = xz.2 i := by
  have he : 0 < (n : ℝ) + 2 := by positivity
  obtain ⟨γ, _, hR, hf, hs⟩ := exists_cell_matching_of_hall hd₀ hd₁ hd he J hJ (hall J)
  exact cell_stochastic_dominance he hactive hR hf hs

/-- Every active SJA body satisfies the balance and projection conditions
(Corollary `sjacouple`). -/
theorem PricePathSolution.activeBodyProjectionConditions {a : ℕ → ℝ} {n : ℕ}
    (s : PricePathSolution a ((n : ℝ) + 2) (n + 1)) (ha : StrictCalibratedSequence a) :
    ActiveBodyProjectionConditions s.increments := by
  intro J j hj hA
  let e := (n : ℝ) + 2
  have he : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have he' : 0 < e := zero_lt_one.trans_le he
  let hr : j + 1 ≤ n + 1 := hj ▸ card_finset_fin_le J
  have hD' (k : ℕ) (hk : k ≤ n + 1) (heq : J.card = k) :
      D (takePrefix (s.entries (n + 1)) hk) = 0 := by
    subst k
    exact s.deficiency_active_eq_zero ha he J
      (Finset.card_pos.1 (hj.symm ▸ Nat.succ_pos j)) hA
  have hD := hD' (j + 1) hr hj
  have hf := s.feasible_entries ha he le_rfl
  have hFeasible : Feasible (takePrefix (s.entries (n + 1)) hr) := by
    refine ⟨sorted_takePrefix hf.1 hr, fun k hk₀ hk => ?_⟩
    rw [takePrefix_takePrefix]
    exact hf.2 k hk₀ (hk.trans hr)
  have hb₀ : 0 < takePrefix (s.entries (n + 1)) hr 0 :=
    zero_lt_one.trans_le (pricePath_ge_one ha he _ _ _ (Fin.castLE hr 0))
  have hp (k : ℕ) (hk₀ : 0 < k) (hk : k < j + 1) :
      0 ≤ D (takePrefix (takePrefix (s.entries (n + 1)) hr) hk.le) :=
    sub_nonneg.2 (hFeasible.2 k hk₀ hk.le)
  simp only [s.shortfallEntries_eq he'.ne']
  exact ⟨hD, fun _ hE hsub => sim_body_isoperimetric hFeasible.1 hb₀ hp hD hE hsub⟩

/-- The main theorem following the order of the revision. The effective
prices satisfy the active-body criterion, and the menu and matching
attain the common primal and dual value (Theorem `optimal`). -/
theorem revision_main (n : ℕ) :
    ∃ (p q : ℕ → ℝ) (M : Mechanism (n + 1))
      (γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))),
      PriceRecursion (n + 1) p ∧ q 0 = 0 ∧
      (∀ j ≤ n + 1, q j = min (p j) (p (n + 1))) ∧
      QuantityDiscounts (n + 1) q ∧ M.IsBundlePricing q ∧
      M.Truthful ∧ M.IndividuallyRational ∧ DualFeasible n γ ∧
      M.revenue = sSup (primalRevenues (n + 1)) ∧
      M.revenue = sInf (dualCosts n) ∧ M.revenue = dualCost γ := by
  let e := (n : ℝ) + 2
  have he : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : ((n + 1 : ℕ) : ℝ) < e := by dsimp [e]; push_cast; linarith
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  obtain ⟨s⟩ := exists_pricePathSolution ha he hm
  let q := partialSum s.increments
  let M := bundleMechanism (n + 1) q
  have hp : PriceRecursion (n + 1) s.price := by
    have heq : e = (((n + 1 : ℕ) : ℝ) + 1) := by dsimp [e]; push_cast; ring
    have h {r : ℝ} (s' : PricePathSolution a r (n + 1))
        (hr : r = (((n + 1 : ℕ) : ℝ) + 1)) : PriceRecursion (n + 1) s'.price := by
      subst r
      exact s'.priceRecursion ha
    exact h s heq
  obtain ⟨γ, hγ, hP, hD, hcost⟩ := discounted_menu_optimal s.increments
    (fun i => (s.increments_bounds ha he i).1) (fun i => (s.increments_bounds ha he i).2)
    (s.increments_antitone ha he) (s.activeBodyProjectionConditions ha)
  exact ⟨s.price, q, M, γ, hp, partialSum_zero _, fun _ hj => s.partialSum_increments ha he hj,
    s.quantityDiscounts ha he, bundleMechanism_isBundlePricing _ _, bundleMechanism_truthful _ _,
    bundleMechanism_individuallyRational _ (partialSum_zero _), hγ, hP, hD, hcost⟩

end

end SJA.Auction
