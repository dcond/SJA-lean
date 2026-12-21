# Optimality of the Straight-Jacket Auction: a Lean 4 proof

A seller has `m` goods and faces one buyer whose utility is additive and whose values for the goods are independent and uniform on `[0, 1]`. Giannakopoulos and Koutsoupias conjectured that a mechanism they call the Straight-Jacket Auction maximizes the seller's expected revenue for every `m` (*Duality and optimality of auctions for uniform distributions*, SIAM Journal on Computing 47, 2018). This repository contains a proof of the conjecture, checked by Lean 4 with Mathlib.

## The theorem

```lean
theorem SJA.Auction.main_auction : SJA.Auction.MainAuctionTheorem
```

The theorem is in [`SJA/Auction.lean`](SJA/Auction.lean). Its statement and the definitions it uses are in [`SJA/Auction/Statement.lean`](SJA/Auction/Statement.lean); the only definition taken from elsewhere is `Coordinates n`, the type `Fin n → ℝ` of `n`-tuples of real numbers.

```lean
def MainAuctionTheorem : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ r : ℕ, 0 < r → r ≤ m → ∀ p : ℕ → ℝ,
      (∀ j, 0 < j → j < r → PriceEquation m j p) → ∃! price, PriceStep m r p price) ∧
    (∃ (p : ℕ → ℝ) (M : Mechanism m), PriceRecursion m p ∧ M.IsBundlePricing p ∧
      M.Truthful ∧ M.IndividuallyRational ∧
      ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue)
```

In words, for every number of goods `m ≥ 1`:

1. **The prices exist and are unique.** The price `p r` of a bundle of `r` goods is determined, for `r = 1, …, m` in this order, by the equation

   $$\mathrm{vol}\Bigl\lbrace x\in[0,1]^r:\ \sum_{i\in J}x_i\le p_{|J|}\ \text{ for every nonempty } J\subseteq\lbrace 1,\dots,r\rbrace\Bigr\rbrace = 1-\frac{r}{m+1}.$$

   Once the prices of the smaller bundles satisfy their equations, exactly one real number satisfies the equation for size `r`.

2. **The auction is optimal.** There is a mechanism that sells bundles at these prices, with `p 0 = 0`: every buyer type receives a bundle that maximizes its value minus its price, and pays that price. This mechanism is truthful and individually rational, and its expected revenue is at least that of every truthful, individually rational mechanism.

A mechanism is a pair of measurable functions on the cube `[0,1]^m` of buyer types: an allocation with values in `[0,1]^m`, which gives the probability with which each good is delivered, and a payment. Randomized mechanisms are therefore included. A mechanism is truthful if no type gains by reporting another type, and individually rational if every type has nonnegative utility. Its revenue is the integral of the payment over the cube.

## The December 19 rewrite

`SJA.Auction.rewriting_main` also gives a matching that attains the
dual infimum. Its cost equals the menu revenue and the primal supremum.
The proof constructs the matching from the purchase-cell line charges.
See [the statements and verification commands](REWRITING.md).

## The December 21 revision

`SJA.Auction.revision_main` proves the main theorem through the
revision's Hall criterion for purchase regions. See the
[section-by-section verification](SJA-REVISION.md) for the paper
version, the Lean declarations, and the scope of the comparison.

## Checking the proof

The project pins Lean 4.37.0 and Mathlib v4.37.0.

```sh
lake exe cache get
lake build
```

To see which axioms the theorem depends on, put the following in a file `Check.lean` in the project folder and run `lake env lean Check.lean`:

```lean
import SJA
#print axioms SJA.Auction.main_auction
```

Lean reports `propext`, `Classical.choice` and `Quot.sound`.
