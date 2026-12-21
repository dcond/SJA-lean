# Lean verification of SJA revision

The source for this cross-reference is the December 21, 2026 OneDrive
version of *The Optimality of the Straight-Jacket Auction* by Joseph
Basford and Daniele Condorelli.

| Source | SHA-256 |
| --- | --- |
| `SJA_revision.tex` | `663309ce3f79594dc68d56237130dea4f00d543918cf4d7bcaa181af4a05a0de` |
| `SJA_revision.pdf` | `6dbf89c3ae9e55476733ba9503971142a1c6ffd10a427d5d4bb927d7cbbc19ac` |

Names in Sections 2–5 are in `SJA.Auction` unless qualified. The names
in the appendices are in `SJA` unless qualified. TeX labels distinguish
statements that share a number.

## 2. The monopolist’s problem

| Paper | Lean | Coverage |
| --- | --- | --- |
| (P), `eq:sja-ic` | `Mechanism`, `Mechanism.Truthful`, `Mechanism.IndividuallyRational`, `primalRevenues`, `Mechanism.utility_difference_bounds` | The type space, prior, objective and constraints are formalized. |
| Lemma 1, `lem:sja-rochet` | `Mechanism.convexOn_utility`, `Mechanism.utility_coordinate_slope`, `Mechanism.ae_gradient_and_payment` | Truthful, individually rational rent has the stated properties, and the gradient and payment formulas hold almost everywhere. The converse still needs a measurable choice of supporting allocations. |

## 3. Duality and the Straight-Jacket Auction

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 2, `lem:sja-revenue` | `Mechanism.revenue_eq_integrals`, `Mechanism.revenue_eq_face_bulk` | The revenue identity is proved by coordinate integration on the cube. |
| `eq:sja-cost`, Definition 1, (D) | `Mechanism.rent_difference_le_cost`, `DualFeasible`, `DualFeasible.ae_mem_cube`, `dualCosts` | The incentive bound, both marginals, and support of every feasible plan on the cube are formalized. |
| Proposition 1, `weak` | `Mechanism.duality_gap`, `Mechanism.revenue_le_dualCost`, `Mechanism.revenue_eq_dualCost_iff`, `Mechanism.optimal_of_revenue_eq_dualCost` | The gap identity, both directions of complementary slackness, and attainment of both optima are proved. |
| One-good example | `rewriting_main 0`, `first_price_eq` | The one-good theorem and its first price follow from the general construction. The example's explicit plan and cost calculation still need separate verification. |
| Definition 2, `def:sja`, Theorem 1, `prices` | `priceEquation_iff_tradeProbability`, `PriceRecursion.unique_prices`, `Mechanism.utility_eq_of_bestBundle_capped`, `PricePathSolution.quantityDiscounts`, `rewriting_main` | The trade recursion, existence and uniqueness, the effective cap, and the strict decrease of positive marginal prices are proved. |

## 4. The geometry of purchase regions

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 3, `lem:sja-tight` | `Mechanism.binding_bundle_comparison` | For any quantity menu, raising a purchased value to one keeps the bundle optimal and attains the rent bound. |
| Lemma 4, `lem:sja-product`, `eq:units` | `mem_bundleCell_iff_add_remove`, `blockPoint_mem_bundleCell_iff_of_discounts`, `map_cellCoordinates` | The substitution equivalence, product description, and volume Jacobian are proved. The face scaling is used in the construction of the SJA cell plan. |
| Lemma 5, `lem:sja-price` | `offerMechanism_bundle_price_hasDerivAt` | The price of one labelled bundle is varied with all other prices fixed. Null ties on the cube and the upper faces and differentiation under the integrals are checked. |
| Lemma 6, `lines` | `lineTransport_fst`, `lineTransport_snd`, `exists_cell_matching_of_balance` | The continuous-charge construction used in the SJA proof is checked. The equivalence for arbitrary measurable shares in the paper needs a separate proof. |
| Lemma 7, `lem:sja-perm` | `SJA.Perm_eq_convexHull_permutations`, `SJA.mem_K_iff_le_convexHull_permutations` | Both convex descriptions are proved. |
| Theorem 2, `thm:sja-hall` | `exists_matching_of_hall`, `matching_mass_and_hall`, `exists_matching_of_hall_on`, `projection_matching_iff` | The compact matching criterion is proved from layer-cake integration, Hahn–Banach, and Riesz representation. The specialization counts each labelled projection separately and includes zero total mass. |
| Theorem 3, `thm:sja-opt` | `exists_global_matching_of_cell_matchings`, `optimal_of_cell_matchings` | The aggregation and complementary slackness argument works for any discounted menu once its cell plans are supplied. The general lift from each shortfall body to its original cell still needs a separate proof. The SJA uses the checked lift in `exists_cell_matching_of_balance`. |
| Corollary 1, `cor:sja-fosd` | `cell_stochastic_dominance` | Any active cell plan gives the stated normalized coupling. The general lift in Theorem 3 would supply the plans directly from the projection inequalities. |
| Proposition 2, `prop:sja-two` | `SJA.V_two`, `SJA.P_two`, `SJA.calibrated_two_iff` | The two-dimensional volume calculations are available. The stated prices, explicit matching, and projection obstruction need separate lemmas. |

## 5. Optimality of the Straight-Jacket Auction

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 8, `lem:sja-trade-balance` | `PricePathSolution.trade_balance`, `PricePathSolution.deficiency_effective_nonnegative`, `PricePathSolution.deficiency_active_eq_zero` | The balance identity for every effective prefix follows from the reflected-volume identity along the capped price path. The signs and vanishing for active bundles are proved. |
| Theorem 4, `iso` | `sim_body_isoperimetric` | The compact-set projection bound is proved under the stated assumptions on the list. |
| Corollary 2, `sjacouple` | `exists_cell_matching_of_balance`, `PricePathSolution.exists_global_matching` | The SJA matching is constructed from the line charges and a compactness limit. |
| Theorem 5, `optimal` | `rewriting_main`, `rewriting_zero_goods` | The prices and the feasible primal and dual optimizers are given, including the empty market. The supremum, infimum, menu revenue and matching cost agree. |
| Corollary 3, `cor:identical-goods` | `QuantityMechanism.lift_truthful`, `QuantityMechanism.lift_revenue_eq`, `quantityMenu_lift_isBundlePricing`, `identical_goods_optimal` | Sorting and rearrangement prove the comparison directly for random quantities. The distribution is the image of the independent uniform draws under sorting. |

## Appendix A. The projection inequality

| Paper | Lean |
| --- | --- |
| `def:calibrated`, `ex:small` | `K`, `V`, `P`, `D`, `Feasible`, `Calibrated`, `P_eq_mul_V_tail`, `V_zero`, `D_one`, `V_two`, `P_two`, `calibrated_two_iff` |
| `lem:faces`, `lem:cone` | `body_face_eq_product`, `perm_face_eq_product`, `chartVolume_eq_Q`, `cone_Q`, `cone_V`, `Q_const`, `Q_pos`, `eval_qPolynomial`, `eval_vPolynomial`, `eval_pPolynomial` |
| `lem:variation`, `cor:variation` | `hasDerivAt_V_moveCap`, `fderiv_vPolynomial_capDirection`, `hasDerivAt_V`, `hasDerivAt_P`, `hasDerivAt_D`, `variation_dilation`, `variation_translation`, `hasDerivAt_dPolynomial_entry`, `strictMonoOn_append_D` |
| `lem:ch-vertices`, `lem:ch-charges`, `lem:ch-max` | `body_convexHull`, `vertex_section`, `line_charges`, `charge_integral`, `charge_complement_bound`, `limsup_max_charge_le_one` |
| `cor:ch-consequences`, `cor:simplex` | `Auction.feasible_mix`, `volume_le_projections_of_subset`, `simplex_downset_volume_le_projections`, `calibrated_increment_lower_bound`, `H_isLeast` |

The projection bound and strict corners use the inherited Lean library.
This table identifies their declarations. It does not exhaustively
certify that each intermediate formula has the exact generality and
normalization used in the revision.

## Appendix B. Existence and uniqueness of the prices

| Paper | Lean |
| --- | --- |
| `thm:corner` | `strict_corners` |
| `lem:auc-zeros`, `cor:auc-zeros`, `lem:auc-copy`, `lem:auc-nu` | `Auction.eq_calibrated_of_stationary`, `Auction.existsUnique_pricePath_root`, `Auction.reflected_volume_add_deficiency`, `Auction.exists_pricePathSolution`, `Auction.PricePathSolution.priceEquation` |
| `lem:co-lists`, `lem:co-endpoint`, `lem:co-derivative` | `strictlySorted_deformedList`, `deformed_prefix_D_eq_zero`, `phi_one_eq_append_D`, `deformed_D_eq_integral_Q`, `deformed_D_pos`, `hasDerivAt_phi` |
| `def:path`, `lem:co-path` | `Path`, `Path.analyticAt_position`, `Path.motion`, `rescaledPhi_mul_sq`, `path_start`, `path_continue_local`, `Path.start_next`, `Path.continue_at` |
| `lem:vel-identities`, `lem:vel-ode` | `Path.weights_dilation`, `Path.weights_translation`, `Path.velocity_equation`, `Path.force_sum`, `Path.velocity_deriv_at_zero` |
| `def:complete`, `prop:ordinary`, `prop:velocity` | `Path.IsComplete`, `CompleteRows.ofPaths`, `calibratedIncrementBound`, `calibratedTotalBound`, `path_contacts`, `velocity_interval_on_path`, `Path.extend_to_one` |
| Arithmetic trial, `lem:rows-gaps`, `lem:rows-dlow`, `lem:rows-five` | `trial_volume_recurrence`, `trial_body_test`, `trial_recurrence_bound`, `CompleteRows.gap_bounds`, `rowOffset_lower_small`, `small_rows_loss_le`, `small_rows_integrated_loss_le` |
| Lower wall, upper wall, `lem:up-sections` | `lower_wall_initial_slope_of_completeRows`, `lower_wall_contact_of_completeRows`, `upperWall_positions`, `upper_wall_initial_slope_of_completeRows`, `upper_wall_contact_of_completeRows`, `small_upper_wall_contact_of_completeRows` |

The path construction now uses real analytic implicit functions, as in
the revision. The velocity proofs still use its twice continuously
differentiable consequence.

## Reproduce

```sh
lake build
lake env lean CheckRewriting.lean
lake env leanchecker --verbose SJA
```
