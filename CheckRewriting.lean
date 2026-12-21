import SJA

-- Keep the transitive dependency lists executable as a regression check.

/-- info: 'SJA.strict_corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.strict_corners

/-- info: 'SJA.Auction.main_auction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.main_auction

/-- info: 'SJA.Auction.PriceRecursion.unique_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.PriceRecursion.unique_prices

/-- info: 'SJA.Auction.sim_body_isoperimetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.sim_body_isoperimetric

/-- info: 'SJA.Auction.bundle_pricing_revenue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.bundle_pricing_revenue_eq

/-- info: 'SJA.Auction.exists_exact_marginals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.exists_exact_marginals

/-- info: 'SJA.Auction.exists_cell_matching_of_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.exists_cell_matching_of_balance

/-- info: 'SJA.Auction.PricePathSolution.exists_global_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.PricePathSolution.exists_global_matching

/-- info: 'SJA.Auction.Mechanism.revenue_le_dualCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.Mechanism.revenue_le_dualCost

/-- info: 'SJA.Auction.rewriting_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.rewriting_main

/-- info: 'SJA.Auction.rewriting_zero_goods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.rewriting_zero_goods

/-- info: 'SJA.Auction.priceEquation_iff_tradeProbability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.priceEquation_iff_tradeProbability

/-- info: 'SJA.Auction.Mechanism.revenue_eq_dualCost_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.Mechanism.revenue_eq_dualCost_iff

/-- info: 'SJA.Auction.Mechanism.binding_bundle_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.Mechanism.binding_bundle_comparison

/-- info: 'SJA.Auction.offerMechanism_bundle_price_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.offerMechanism_bundle_price_hasDerivAt

/-- info: 'SJA.Auction.projection_matching_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.projection_matching_iff

/-- info: 'SJA.Auction.optimal_of_cell_matchings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.optimal_of_cell_matchings

/-- info: 'SJA.Auction.cell_stochastic_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.cell_stochastic_dominance

/-- info: 'SJA.Auction.PricePathSolution.trade_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.PricePathSolution.trade_balance

/-- info: 'SJA.Auction.identical_goods_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.identical_goods_optimal

/-- info: 'SJA.Perm_eq_convexHull_permutations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Perm_eq_convexHull_permutations

/-- info: 'SJA.Path.continue_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Path.continue_at

/-- info: 'SJA.Auction.Mechanism.convexOn_utility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.Mechanism.convexOn_utility

/-- info: 'SJA.Auction.Mechanism.ae_gradient_and_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.Mechanism.ae_gradient_and_payment

/-- info: 'SJA.Auction.implementable_rent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.implementable_rent_iff

/-- info: 'SJA.Auction.one_good_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.one_good_example

/-- info: 'SJA.Auction.two_good_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.two_good_example

/-- info: 'SJA.Auction.coordinatePlan_of_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.coordinatePlan_of_labelled

/-- info: 'SJA.Auction.coordinatePlan_iff_fibreShares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.coordinatePlan_iff_fibreShares

/-- info: 'SJA.Auction.discounted_menu_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_menu_optimal

/-- info: 'SJA.Auction.discounted_cell_stochastic_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_stochastic_dominance

/-- info: 'SJA.Auction.revision_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.revision_main

/-- info: 'SJA.Auction.fixed_charge_maximum_mix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.fixed_charge_maximum_mix_le

/-- info: 'SJA.Auction.two_good_explicit_coordinate_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.two_good_explicit_coordinate_plan

/-- info: 'SJA.Path.loss_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Path.loss_analyticAt

/-- info: 'SJA.Path.contact_inequalities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Path.contact_inequalities

/-- info: 'SJA.trial_threshold_factorization_before_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.trial_threshold_factorization_before_shift

/-- info: 'SJA.trial_update_beats_threshold_at_each_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.trial_update_beats_threshold_at_each_step

/-- info: 'SJA.Path.first_five_velocities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Path.first_five_velocities

/-- info: 'SJA.Auction.sim_body_projection_ratio_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.sim_body_projection_ratio_minimum

/-- info: 'SJA.UpperWallParameters.centered_identity_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.UpperWallParameters.centered_identity_for

/-- info: 'SJA.Auction.feasible_lists_convex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.feasible_lists_convex

/-- info: 'SJA.Auction.trade_weight_eq_sum_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.trade_weight_eq_sum_cells

/-- info: 'SJA.Auction.sja_outcome_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.sja_outcome_unique

/-- info: 'SJA.Auction.exists_optimalFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.exists_optimalFor

/-- info: 'SJA.Auction.sja_uniqueness_and_local_robustness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.sja_uniqueness_and_local_robustness

/-- info: 'SJA.Auction.zero_goods_local_robustness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.zero_goods_local_robustness

/-- info: 'SJA.Auction.discounted_cell_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_volume

/-- info: 'SJA.Auction.discounted_cell_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_area

/-- info: 'SJA.Auction.discounted_cell_contribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_contribution

/-- info: 'SJA.Auction.discounted_price_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_price_derivative

/-- info: 'SJA.Auction.discounted_cell_active_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_active_iff

/-- info: 'SJA.Auction.not_sizeSells_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.not_sizeSells_zero

/-- info: 'SJA.Auction.sizeSells_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.sizeSells_iff

/-- info: 'SJA.Auction.menu_first_order_iff_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.menu_first_order_iff_balance

/-- info: 'SJA.Auction.discounted_trade_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_trade_balance

/-- info: 'SJA.Auction.first_order_iff_trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.first_order_iff_trade

/-- info: 'SJA.Auction.projections_of_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.projections_of_first_order

/-- info: 'SJA.Auction.optimal_of_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.optimal_of_first_order

/-- info: 'SJA.Auction.optimal_of_first_order_all_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.optimal_of_first_order_all_sizes

/-- info: 'SJA.Auction.prefix_price_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.prefix_price_formula

/-- info: 'SJA.Auction.price_increments_at_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.price_increments_at_threshold

/-- info: 'SJA.Auction.capped_outcome_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.capped_outcome_eq

/-- info: 'SJA.Auction.weightedRevenue_by_quantity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.weightedRevenue_by_quantity

/-- info: 'SJA.Auction.optimal_revenue_by_quantity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.optimal_revenue_by_quantity

/-- info: 'SJA.Auction.PricePathSolution.effective_trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.PricePathSolution.effective_trade

/-- info: 'SJA.Auction.PricePathSolution.active_first_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.PricePathSolution.active_first_order

/-- info: 'SJA.Auction.StrictCalibratedSequence.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.StrictCalibratedSequence.unique

/-- info: 'SJA.Auction.price_falls_at_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.price_falls_at_crossing

/-- info: 'SJA.Auction.CalibrationBounds.calibrated_decimals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.CalibrationBounds.calibrated_decimals

/-- info: 'SJA.Auction.CalibrationBounds.five_good_price_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.CalibrationBounds.five_good_price_reversal

/-- info: 'SJA.Auction.eq_calibrated_of_equal_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.eq_calibrated_of_equal_partials

/-- info: 'SJA.Auction.discounted_cell_rent_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SJA.Auction.discounted_cell_rent_gain
