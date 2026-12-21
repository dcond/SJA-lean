# The Optimality of the Straight-Jacket Auction

**Joseph Basford and Daniele Condorelli** · [Paper (PDF)](paper.pdf) · 19 December 2026 · [![Lean CI on main](https://github.com/dcond/SJA-lean/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/dcond/SJA-lean/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

## [Read the formal theorem and its definitions in 92 lines](SJA/Auction/Statement.lean)

The file defines the buyer’s preferences, the distribution of values, the admissible mechanisms, the SJA price recursion and the optimality claim. The only project-specific definition it uses from another file is [`Coordinates n`](SJA/Statement.lean#L16), the type of real-valued $n$-tuples.

```lean
def MainAuctionTheorem : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ r : ℕ, 0 < r → r ≤ m → ∀ p : ℕ → ℝ,
      (∀ j, 0 < j → j < r → PriceEquation m j p) → ∃! price, PriceStep m r p price) ∧
    (∃ (p : ℕ → ℝ) (M : Mechanism m), PriceRecursion m p ∧ M.IsBundlePricing p ∧
      M.Truthful ∧ M.IndividuallyRational ∧
      ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue)
```

A monopolist sells $m$ goods to a single buyer with additive preferences and independent values uniformly distributed on $[0,1]$. In the Straight-Jacket Auction, the buyer chooses which goods to take and pays a posted price that depends only on how many she takes.

The theorem resolves the conjecture of Giannakopoulos and Koutsoupias (2018) in two parts.

1. **The prices exist and are unique.** Fix $m$. At step $r$, suppose the seller withdraws all but $r$ goods and keeps the prices of smaller bundles fixed at the levels determined in earlier steps. Exactly one price for the bundle of all $r$ goods makes the probability of buying at least one good equal to $r/(m+1)$.
2. **The auction is optimal.** No truthful, individually rational mechanism earns more in expectation, even if it offers lotteries.

## The proof

[`main_auction`](SJA/Auction.lean#L17) proves the statement above. [`revision_main`](SJA/Auction/OptimalityCriterion.lean#L97) follows the proof in the paper. It constructs a matching whose cost bounds the revenue of every admissible mechanism and equals the revenue of the auction.

For $m$ goods, the effective price of $j$ goods is $q_j=\min\{p_j,p_m\}$, where $p$ solves the price recursion. Effective marginal prices decrease strictly while positive and are zero thereafter.

## Additional results

[Corollary 3](SJA/Auction/LocalRobustness.lean#L546) establishes uniqueness of the rent everywhere and of the allocation and expected payment almost everywhere. For fixed $m$, as the joint density $f$ converges to the uniform density in $L^1$, optimal allocations and expected payments converge to those of the auction in $L^1$. As $\varepsilon=\lVert f-1\rVert_\infty$ tends to zero, the revenue loss from keeping the original prices is $o(\varepsilon)$. The perturbation may introduce dependence or asymmetry.

## From the paper to Lean

The theorem numbers below follow the [paper](paper.pdf). Most auction results use $m=n+1$ for a nonempty market. The [empty market](SJA/Auction/Rewriting.lean#L264) is treated separately.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1 · Prices and quantity discounts | [`priceStep_existsUnique`](SJA/Auction/PriceUniqueness.lean#L210), [`PricePathSolution.quantityDiscounts`](SJA/Auction/Rewriting.lean#L77) |
| Section 3.2 · Capping and the five-good price reversal | [`capped_outcome_eq`](SJA/Auction/QuantityRevenue.lean#L18), [`five_good_price_reversal`](SJA/Auction/CalibrationBounds.lean#L323) |
| Section 4.2 · Active sizes | [`SizeSells`](SJA/Auction/FirstOrder.lean#L287), [`not_sizeSells_zero`](SJA/Auction/FirstOrder.lean#L290), [`sizeSells_iff`](SJA/Auction/FirstOrder.lean#L294) |
| Theorem 2 · Hall’s condition | [`projection_matching_iff`](SJA/Auction/ProjectionMatching.lean#L62) |
| Theorem 3 · Optimality criterion | [`discounted_menu_optimal`](SJA/Auction/OptimalityCriterion.lean#L28) |
| Corollary 1 · Stochastic dominance | [`discounted_cell_stochastic_dominance`](SJA/Auction/OptimalityCriterion.lean#L51) |
| Section 4.6 · Rent gains on faces and in the purchase region | [`discounted_cell_rent_gain`](SJA/Auction/FirstOrder.lean#L521) |
| Lemma 8 · Trade and balance | [`PricePathSolution.trade_balance`](SJA/Auction/TradeBalance.lean#L136) |
| Section 5.1 · Trade at effective prices | [`PricePathSolution.effective_trade`](SJA/Auction/FirstOrder.lean#L490), [`PricePathSolution.active_first_order`](SJA/Auction/FirstOrder.lean#L510) |
| Theorem 4 · Projection inequality | [`sim_body_isoperimetric`](SJA/Auction/Rewriting.lean#L17) |
| Section 5.2 · First-order conditions for discounted menus | [`first_order_iff_trade`](SJA/Auction/FirstOrder.lean#L417), [`optimal_of_first_order`](SJA/Auction/FirstOrder.lean#L467), [`optimal_of_first_order_all_sizes`](SJA/Auction/FirstOrder.lean#L478) |
| Corollary 2 · Matching under the SJA | [`PricePathSolution.activeBodyProjectionConditions`](SJA/Auction/OptimalityCriterion.lean#L67), [`projection_matching_iff`](SJA/Auction/ProjectionMatching.lean#L62) |
| Theorem 5 · Optimality of the SJA | [`revision_main`](SJA/Auction/OptimalityCriterion.lean#L97) |
| Corollary 3 · Uniqueness and local robustness | [`sja_outcome_unique`](SJA/Auction/OutcomeUniqueness.lean#L651), [`sja_uniqueness_and_local_robustness`](SJA/Auction/LocalRobustness.lean#L546) |
| First-order change in revenue | [`optimal_revenue_by_quantity`](SJA/Auction/QuantityRevenue.lean#L70) |
| Corollary 4 · Identical goods | [`identical_goods_optimal`](SJA/Auction/IdenticalGoods.lean#L278) |
| Appendix A · Line charges and convexity | [`limsup_max_charge_le_one`](SJA/ChargeMaximum.lean#L17), [`feasible_lists_convex`](SJA/Auction/StationaryDeficiency.lean#L43) |
| Theorem 6 · Strict corners and price construction (Appendix B) | [`strict_corners`](SJA/StrictCorners.lean#L62), [`exists_pricePathSolution`](SJA/Auction/PriceLists.lean#L40) |
| Appendix B · Calibrated sequence and price order | [`StrictCalibratedSequence.unique`](SJA/Auction/PriceOrder.lean#L70), [`calibrated_decimals`](SJA/Auction/CalibrationBounds.lean#L307), [`prefix_price_formula`](SJA/Auction/PriceOrder.lean#L17), [`price_increments_at_threshold`](SJA/Auction/PriceOrder.lean#L33) |

## Checking the proof

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean 4.37.0 and the Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean CheckRewriting.lean
```

[CI](.github/workflows/lean_action_ci.yml) builds the project and runs the [axiom checks](CheckRewriting.lean). The checks require all 73 named results to depend only on `propext`, `Classical.choice` and `Quot.sound`.

To replay the proofs in the Lean kernel after building, run

```sh
lake env leanchecker --verbose SJA
```
