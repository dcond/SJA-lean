module

public import SJA.Auction.PriceUniqueness
public import SJA.Auction.Optimality

/-!
The recursive prices are obtained from feasible zeros of the deficiency along
the capped paths. The revenue comparison integrates the utility gap along the
coordinate fibres using their normalized line charges.
-/

@[expose] public section

namespace SJA.Auction

/-- The paper's main theorem (`thm:main-precise`). -/
theorem main_auction : MainAuctionTheorem := by
  intro m hm
  refine ⟨fun _ hr₀ hr p hp => priceStep_existsUnique hr₀ hr p hp, ?_⟩
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ n =>
    obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
    have he : 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    obtain ⟨s⟩ := exists_pricePathSolution ha he (lt_add_one ((n + 1 : ℕ) : ℝ))
    exact ⟨s.price, bundleMechanism (n + 1) s.price, s.priceRecursion ha,
      bundleMechanism_isBundlePricing _ _, bundleMechanism_truthful _ _,
      bundleMechanism_individuallyRational _ s.price_zero, s.revenue_optimal ha⟩

end SJA.Auction
