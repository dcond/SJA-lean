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
