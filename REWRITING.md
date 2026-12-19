# Formalization of the December 19 rewrite

This development uses the 45-page *The Optimality of the Straight-Jacket
Auction* by Joseph Basford and Daniele Condorelli, dated 19 December 2026.
The SHA-256 of the source PDF is
`8ccc0d2eba0bf6a5fc8e66323c9599e8c2a0b443bdec6286b7f45e9d7962afe8`.

## Statements and proofs

| Paper | Lean |
| --- | --- |
| Equation (6) and Theorem 1 | `priceEquation_iff_tradeProbability` identifies the strict trade event. `PriceRecursion.unique_prices` proves uniqueness through the last price. The main theorem gives the effective price cap and the strict ordering of positive marginal prices. |
| Lemma 3.1 and Proposition 3.3 | `Mechanism.revenue_eq_face_bulk`, `Mechanism.duality_gap` and `Mechanism.revenue_le_dualCost` give the revenue identity, the exact gap and weak duality. |
| Theorem 2 | `sim_body_isoperimetric` proves the projection inequality for every compact subset with the stated assumptions on the list. |
| Matching used in Theorem 3 | `exists_cell_matching_of_balance` constructs a measure for a balanced purchase cell. `PricePathSolution.exists_global_matching` combines these measures, with zero face and volume contributions from flat-price cells. |
| Theorem 3 | `SJA.Auction.rewriting_main` gives the prices, a truthful and individually rational mechanism, and a feasible matching attaining the dual infimum. The primal supremum, dual infimum, menu revenue and matching cost all agree. |
| Empty market | `SJA.Auction.rewriting_zero_goods` gives the zero-revenue mechanism and zero plan. |

The price construction reuses the checked strict corners theorem and the
deficiency identities from the original Lean development. The matching
uses the line charges from Appendix A. Fubini gives the face marginal of
each approximate matching. Compactness of finite measures gives an exact
matching on the same closed relation. This supplies the coupling used in
the rewrite directly in the auction setting. The general closed-relation
theorem of Strassen is not used.

Both measures use product Lebesgue measure in the buyer coordinates.
The plan is a measure on the ambient coordinate space of pairs.
`DualFeasible.ae_mem_cube` proves that both coordinates lie on the cube
almost everywhere for every feasible plan. The primal uses measurable
allocation probabilities and expected payments, as in problem (P).
`bundle_pricing_revenue_eq` proves that expected revenue is independent
of which maximizing bundle is chosen at a tie.

## Reproduce

```sh
lake build
lake env lean CheckRewriting.lean
lake env leanchecker --verbose SJA.Auction
```

The axiom checks assert exactly the standard Lean dependencies
`propext`, `Classical.choice` and `Quot.sound`. They also check the
inherited auction and strict corners theorems. The formalization of the
main result uses no additional hypotheses, unproved declarations or
`sorry`.
