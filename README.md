# The Optimality of the Straight-Jacket Auction

**Joseph Basford and Daniele Condorelli** · [Paper (PDF)](paper.pdf) · 19 December 2026

[![Lean CI on main](https://github.com/dcond/SJA-lean/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/dcond/SJA-lean/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

This repository contains a Lean 4 proof of the conjecture of Giannakopoulos and Koutsoupias (2018). A monopolist sells a finite number of goods to a single buyer with additive preferences and independent values uniformly distributed on $[0,1]$. In the Straight-Jacket Auction, the buyer chooses which goods to take and pays a price that depends only on how many she takes. For every number of goods, this auction maximises expected revenue among all truthful, individually rational mechanisms, including those that offer lotteries.

The [model](SJA/Auction/Statement.lean) describes a mechanism by its allocation probabilities and expected payment. The [main theorem](SJA/Auction/OptimalityCriterion.lean#L97) constructs the auction and a matching whose cost equals its revenue. For $m$ goods, the effective price of $j$ goods is $q_j=\min\{p_j,p_m\}$, where $p$ solves the price recursion. Effective marginal prices decrease strictly while positive and are zero thereafter.

[Corollary 3](SJA/Auction/LocalRobustness.lean#L546) establishes uniqueness of the rent everywhere and of the allocation and expected payment almost everywhere. For fixed $m$, as the joint density $f$ converges to the uniform density in $L^1$, optimal allocations and expected payments converge to those of the auction in $L^1$. As $\varepsilon=\lVert f-1\rVert_\infty$ tends to zero, the revenue loss from keeping the original prices is $o(\varepsilon)$. The perturbation may introduce dependence or asymmetry.

## From the paper to Lean

The theorem numbers below follow the [paper](paper.pdf). Most auction results use $m=n+1$ for a nonempty market. The [empty market](SJA/Auction/Rewriting.lean#L264) is treated separately.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1 · Prices and quantity discounts | [`priceStep_existsUnique`](SJA/Auction/PriceUniqueness.lean#L210), [`PricePathSolution.quantityDiscounts`](SJA/Auction/Rewriting.lean#L77) |
| Theorem 2 · Hall’s condition | [`projection_matching_iff`](SJA/Auction/ProjectionMatching.lean#L62) |
| Theorem 3 · Optimality criterion | [`discounted_menu_optimal`](SJA/Auction/OptimalityCriterion.lean#L28) |
| Corollary 1 · Stochastic dominance | [`discounted_cell_stochastic_dominance`](SJA/Auction/OptimalityCriterion.lean#L51) |
| Lemma 8 · Trade and balance | [`PricePathSolution.trade_balance`](SJA/Auction/TradeBalance.lean#L136) |
| Theorem 4 · Projection inequality | [`sim_body_isoperimetric`](SJA/Auction/Rewriting.lean#L17) |
| Corollary 2 · Matching under the SJA | [`PricePathSolution.activeBodyProjectionConditions`](SJA/Auction/OptimalityCriterion.lean#L67), [`projection_matching_iff`](SJA/Auction/ProjectionMatching.lean#L62) |
| Theorem 5 · Optimality of the SJA | [`revision_main`](SJA/Auction/OptimalityCriterion.lean#L97) |
| Corollary 3 · Uniqueness and local robustness | [`sja_outcome_unique`](SJA/Auction/OutcomeUniqueness.lean#L651), [`sja_uniqueness_and_local_robustness`](SJA/Auction/LocalRobustness.lean#L546) |
| Corollary 4 · Identical goods | [`identical_goods_optimal`](SJA/Auction/IdenticalGoods.lean#L278) |
| Appendix A · Line charges and convexity | [`limsup_max_charge_le_one`](SJA/ChargeMaximum.lean#L17), [`feasible_lists_convex`](SJA/Auction/StationaryDeficiency.lean#L43) |
| Theorem 6 · Strict corners and price construction (Appendix B) | [`strict_corners`](SJA/StrictCorners.lean#L62), [`exists_pricePathSolution`](SJA/Auction/PriceLists.lean#L40) |

## Checking the proof

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean 4.37.0 and the Mathlib revision.

```sh
lake exe cache get
lake build
lake env lean CheckRewriting.lean
```

[CI](.github/workflows/lean_action_ci.yml) builds the project and runs the [axiom checks](CheckRewriting.lean). Each of the 47 declarations checked depends only on `propext`, `Classical.choice` and `Quot.sound`.

To replay the proofs in the Lean kernel after building, run

```sh
lake env leanchecker --verbose SJA
```
