# Lean verification of SJA revision

The source for this cross-reference is the December 21, 2026 OneDrive
version of *The Optimality of the Straight-Jacket Auction* by Joseph
Basford and Daniele Condorelli.

| Source | SHA-256 |
| --- | --- |
| `SJA_revision.tex` | `64644315d0ac08e8d1bda8ba7517e165355802f0470e83c94f20bd0430097b62` |
| `SJA_revision.pdf` | `366757216b26f2e6a1a2c9145ae34fb1e32efcbee5f456f77f0733be776da819` |

The December 21 OneDrive snapshot saved at 13:14 supplies Corollary 3,
`cor:uniqueness-robustness`. Its TeX source has SHA-256
`79be3fc0d35e77c06e9468a2ab6034d439b8a59f6f0515d7ee08104add39bc42`
and the compiled PDF has SHA-256
`31084723ec379498a0962bbbd89e790810730d418413972fb14d3cbb15529fb6`.

Names in Sections 2–5 are in `SJA.Auction` unless qualified. The names
in the appendices are in `SJA` unless qualified. TeX labels distinguish
statements that share a number.

## 2. The monopolist’s problem

| Paper | Lean | Coverage |
| --- | --- | --- |
| (P), `eq:sja-ic` | `Mechanism`, `Mechanism.Truthful`, `Mechanism.IndividuallyRational`, `primalRevenues`, `Mechanism.utility_difference_bounds` | The type space, prior, objective and constraints are formalized. |
| Lemma 1, `lem:sja-rochet` | `implementable_rent_iff`, `Mechanism.ae_gradient_and_payment` | The characterization is proved in both directions. The implementation measurably selects a supporting allocation, including at boundary types. The gradient and payment formulas hold almost everywhere. |

## 3. Duality and the Straight-Jacket Auction

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 2, `lem:sja-revenue` | `Mechanism.revenue_eq_integrals`, `Mechanism.revenue_eq_face_bulk` | The revenue identity is proved by coordinate integration on the cube. |
| `eq:sja-cost`, Definition 1, (D) | `Mechanism.rent_difference_le_cost`, `DualFeasible`, `DualFeasible.ae_mem_cube`, `dualCosts` | The incentive bound, both marginals, and support of every feasible plan on the cube are formalized. |
| Proposition 1, `weak` | `Mechanism.duality_gap`, `Mechanism.revenue_le_dualCost`, `Mechanism.revenue_eq_dualCost_iff`, `Mechanism.optimal_of_revenue_eq_dualCost` | The gap identity, both directions of complementary slackness, and attainment of both optima are proved. |
| One-good example | `one_good_example`, `first_price_eq` | The explicit feasible plan and the stated price both attain value one quarter. |
| Definition 2, `def:sja`, Theorem 1, `prices` | `priceEquation_iff_tradeProbability`, `PriceRecursion.unique_prices`, `Mechanism.utility_eq_of_bestBundle_capped`, `PricePathSolution.quantityDiscounts`, `rewriting_main` | The trade recursion, existence and uniqueness, the effective cap, and the strict decrease of positive marginal prices are proved. |

## 4. The geometry of purchase regions

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 3, `lem:sja-tight` | `Mechanism.binding_bundle_comparison` | For any quantity menu, raising a purchased value to one keeps the bundle optimal and attains the rent bound. |
| Lemma 4, `lem:sja-product`, `eq:units` | `mem_bundleCell_iff_add_remove`, `blockPoint_mem_bundleCell_iff_of_discounts`, `map_cellCoordinates` | The substitution equivalence, product description, and volume Jacobian are proved. The face scaling is used in the construction of the SJA cell plan. |
| Lemma 5, `lem:sja-price` | `offerMechanism_bundle_price_hasDerivAt` | The price of one labelled bundle is varied with all other prices fixed. Null ties on the cube and the upper faces and differentiation under the integrals are checked. |
| Lemma 6, `lines` | `coordinatePlan_of_labelled`, `coordinatePlan_iff_fibreShares` | Radon–Nikodym gives the nonnegative shares, and Tonelli identifies their fibre integrals with the shadow marginals. These integrals use nonnegative extended reals. |
| Lemma 7, `lem:sja-perm` | `SJA.Perm_eq_convexHull_permutations`, `SJA.mem_K_iff_le_convexHull_permutations` | Both convex descriptions are proved. |
| Theorem 2, `thm:sja-hall` | `exists_matching_of_hall`, `matching_mass_and_hall`, `exists_matching_of_hall_on`, `projection_matching_iff` | The compact matching criterion is proved from layer-cake integration, Hahn–Banach, and Riesz representation. The specialization counts each labelled projection separately and includes zero total mass. |
| Theorem 3, `thm:sja-opt` | `exists_cell_matching_of_projection`, `exists_cell_matching_of_hall`, `discounted_menu_optimal` | The Hall plans on the shortfalls lift to buyer cells, with both marginals in the original units. Inactive cells have zero face area. Aggregation and complementary slackness give the common optimal value. |
| Corollary 1, `cor:sja-fosd` | `discounted_cell_stochastic_dominance` | The normalized coupling is proved under the same hypotheses as the general optimality criterion. |
| Proposition 2, `prop:sja-two` | `two_good_example`, `SJA.V_two`, `SJA.P_two`, `SJA.calibrated_two_iff` | The prices and optimality are proved from the calibrated pair. `two_good_explicit_coordinate_plan` checks the displayed shares and their unit row and column integrals. |

## 5. Optimality of the Straight-Jacket Auction

| Paper | Lean | Coverage |
| --- | --- | --- |
| Lemma 8, `lem:sja-trade-balance` | `trade_weight_eq_sum_cells`, `PricePathSolution.trade_balance`, `PricePathSolution.deficiency_effective_nonnegative`, `PricePathSolution.deficiency_active_eq_zero` | The sum of cell weights is verified separately. The balance identity for every effective prefix follows from the reflected-volume identity along the capped price path. The signs and vanishing for active bundles are proved. |
| Theorem 4, `iso` | `sim_body_isoperimetric`, `sim_body_projection_ratio_minimum` | The projection bound is proved under the stated assumptions, and the whole body attains the ratio one. |
| Corollary 2, `sjacouple` | `PricePathSolution.activeBodyProjectionConditions`, `exists_cell_matching_of_hall` | Every active SJA prefix satisfies the balance and projection conditions, which give the cell plans. |
| Theorem 5, `optimal` | `revision_main`, `rewriting_zero_goods` | The revised proof uses the general Hall criterion. The supremum, infimum, effective-menu revenue and matching cost agree. The separate empty-market theorem gives value zero. |
| Corollary 3, `cor:uniqueness-robustness` | `sja_uniqueness_and_local_robustness`, `sja_outcome_unique`, `zero_goods_unique_uniform_optimum`, `zero_goods_local_robustness` | Every uniform optimum has the same rent everywhere and the same outcome almost everywhere. A positive measure of buyer types with a fractional allocation implies strictly lower revenue. Under arbitrary joint densities, optimal mechanisms exist and their rents converge uniformly and outcomes in $L^1$ as the density converges to uniform in $L^1$. The fixed-price revenue loss is little-o of the essential-supremum perturbation. |
| Corollary 4, `cor:identical-goods` | `QuantityMechanism.lift_truthful`, `QuantityMechanism.lift_revenue_eq`, `quantityMenu_lift_isBundlePricing`, `identical_goods_optimal` | Sorting and rearrangement prove the comparison directly for random quantities. The distribution is the image of the independent uniform draws under sorting. |

For Corollary 3, `Mechanism.weightedRevenue_eq_gradient` identifies
expected payment with the rent formula. The loss bound is stated in
epsilon-delta form at the essential-supremum distance. The $L^1$
allocation distance integrates the sup norm on the finite vector of
allocation probabilities.

## Appendix A. The projection inequality

| Paper | Lean |
| --- | --- |
| `def:calibrated`, `ex:small` | `K`, `V`, `P`, `D`, `Feasible`, `Calibrated`, `P_eq_mul_V_tail`, `V_zero`, `D_one`, `V_two`, `P_two`, `calibrated_two_iff` |
| `lem:faces`, `lem:cone` | `body_face_eq_product`, `perm_face_eq_product`, `chartVolume_eq_Q`, `cone_Q`, `cone_V`, `Q_const`, `Q_pos`, `eval_qPolynomial`, `eval_vPolynomial`, `eval_pPolynomial`, `qPolynomial_homogeneous`, `vPolynomial_homogeneous`, `pPolynomial_homogeneous` |
| `lem:variation`, `cor:variation` | `hasDerivAt_V_moveCap`, `fderiv_vPolynomial_capDirection`, `hasDerivAt_V`, `hasDerivAt_P`, `hasDerivAt_D`, `variation_dilation`, `variation_translation`, `hasDerivAt_dPolynomial_entry`, `strictMonoOn_append_D` |
| `lem:ch-vertices`, `lem:ch-charges`, `lem:ch-max` | `body_convexHull`, `vertex_section`, `line_charges`, `charge_integral`, `charge_complement_bound`, `Auction.fixed_charge_mix_le`, `Auction.fixed_charge_maximum_mix_le`, `limsup_max_charge_le_one` |
| `cor:ch-consequences`, `cor:simplex` | `Auction.feasible_lists_convex`, `volume_le_projections_of_subset`, `simplex_downset_volume_le_projections`, `calibrated_increment_lower_bound`, `H_isLeast` |

The proof of `cor:ch-consequences`, part (i), implicitly uses both
conclusions of Lemma 14, as does `Auction.feasible_mix`. To make the
step explicit, replace “by Lemma 14” with “by convexity of $M_\tau$ and
the upper-limit bound in Lemma 14 applied to the two endpoints.”

## Appendix B. Existence and uniqueness of the prices

| Paper | Lean |
| --- | --- |
| `thm:corner` | `strict_corners` |
| `lem:auc-zeros`, `cor:auc-zeros`, `lem:auc-copy` | `Auction.eq_calibrated_of_stationary`, `Auction.repeated_tail_zero_impossible`, `Auction.copyRule` |
| `lem:auc-nu` and the reflected-volume calculation | `Auction.existsUnique_pricePath_root`, `Auction.feasible_pricePath_root`, `Auction.exists_pricePathSolution`, `Auction.PricePathSolution.partialSum_increments`, `Auction.reflected_volume_add_deficiency`, `Auction.PricePathSolution.priceEquation` |
| `lem:co-lists`, `lem:co-endpoint`, `lem:co-derivative` | `strictlySorted_deformedList`, `deformed_prefix_D_eq_zero`, `phi_one_eq_append_D`, `deformed_D_eq_integral_Q`, `deformed_D_pos`, `hasDerivAt_phi` |
| `def:path`, `lem:co-path` | `Path`, `Path.analyticAt_position`, `Path.loss_analyticAt`, `Path.motion`, `rescaledPhi_mul_sq`, `path_start`, `path_continue_local`, `Path.start_next`, `Path.continue_at` |
| `lem:vel-identities`, `lem:vel-ode` | `Path.weights_dilation`, `Path.weights_translation`, `Path.velocity_equation`, `Path.force_sum`, `Path.velocity_deriv_at_zero` |
| `eq:ind-beta` through `eq:ind-Z` | `beta_hasDerivAt`, `beta_strictMonoOn`, `beta_bounds`, `gamma_eq_one_sub_integratedWidth`, `gamma_gt`, `Path.loss_at_zero`, `Path.velocity_eq_loss`, `Path.position_eq_loss` |
| `def:complete`, `prop:ordinary`, `prop:velocity` | `Path.IsComplete`, `CompleteRows.ofPaths`, `calibratedIncrementBound`, `calibratedTotalBound`, `path_contacts`, `Path.contact_inequalities` |
| Strict-corner induction | `Path.complete_singleton`, `velocity_interval_on_path`, `Path.ordered_limit`, `Path.extend_to_one`, `Path.endpoint_of_complete`, `complete_paths_of_ordinary_bounds` |
| Arithmetic trial, `lem:rows-gaps`, `lem:rows-dlow`, `lem:rows-five` | `trial_volume_recurrence`, `trial_body_test`, `trial_threshold_factorization_before_shift`, `trial_update_beats_threshold_at_each_step`, `trial_recurrence_bound`, `CompleteRows.gap_bounds`, `rowOffset_lower_small`, `Path.first_five_velocities` |
| Lower wall, upper wall, `lem:up-sections` | `lower_wall_initial_slope_of_completeRows`, `lower_wall_contact_of_completeRows`, `upperWall_positions`, `upper_wall_initial_slope_of_completeRows`, `upper_wall_contact_of_completeRows`, `small_upper_wall_contact_of_completeRows` |
| Strict comparisons used in the wall estimates | `LowerWallCut.ratio_lt_two`, `CompleteRows.velocity_lt_upperWall`, `small_upper_force_lt`, `UpperWallParameters.M_pos`, `UpperWallParameters.theta_pos` |
| `eq:up-C`, `eq:up-low` | `UpperWallParameters.centered_identity_for` allows an arbitrary multiplier. The lower bound is the local inequality `hLower` in the upper-wall cut proof. |

The path construction now uses real analytic implicit functions, as in
the revision. The velocity proofs still use its twice continuously
differentiable consequence. The first-five-velocities lemma uses only
nonnegativity of the earlier losses, with the ordinary bounds supplied
by calibration.

The appendix tables map the statements and the principal proof steps.
The inherited computations include proofs in normalized coordinates
and use some different intermediate inequalities. A line-by-line
comparison of the printed computations in Appendices A and B remains
open. In Section 5, the recorded proof of trade balance uses the
reflected-volume identity.

## Reproduce

```sh
lake build
lake env lean CheckRewriting.lean
lake env leanchecker --verbose SJA
```
