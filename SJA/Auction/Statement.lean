module

public import SJA.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The type space for one additive buyer of `m` goods. -/
def unitCube (m : ℕ) : Set (Coordinates m) :=
  Set.Icc 0 (fun _ => 1)

abbrev BuyerType (m : ℕ) := ↥(unitCube m)

/-- Independent uniform valuations, realized by product Lebesgue measure
on the cube. -/
def typeMeasure (m : ℕ) : Measure (BuyerType m) :=
  (volume : Measure (Coordinates m)).comap Subtype.val

/-- A direct mechanism for a risk-neutral buyer. Allocation coordinates
are probabilities, and the payment is the expected transfer. -/
structure Mechanism (m : ℕ) where
  allocation : BuyerType m → Coordinates m
  payment : BuyerType m → ℝ
  allocation_mem : ∀ x, allocation x ∈ unitCube m
  measurable_allocation : Measurable allocation
  measurable_payment : Measurable payment

/-- Utility at type `x` from reporting `y`. -/
def Mechanism.reportUtility {m : ℕ} (M : Mechanism m) (x y : BuyerType m) : ℝ :=
  (∑ i, x.val i * M.allocation y i) - M.payment y

def Mechanism.utility {m : ℕ} (M : Mechanism m) (x : BuyerType m) : ℝ :=
  M.reportUtility x x

def Mechanism.Truthful {m : ℕ} (M : Mechanism m) : Prop :=
  ∀ x y, M.reportUtility x y ≤ M.utility x

def Mechanism.IndividuallyRational {m : ℕ} (M : Mechanism m) : Prop :=
  ∀ x, 0 ≤ M.utility x

def Mechanism.revenue {m : ℕ} (M : Mechanism m) : ℝ :=
  ∫ x, M.payment x ∂typeMeasure m

/-- The no-purchase region in the recursion, with nonempty bundles having
cardinality-dependent prices. Prices are indexed by bundle size. -/
def priceRegion (r : ℕ) (p : ℕ → ℝ) : Set (Coordinates r) :=
  {x ∈ unitCube r | ∀ J : Finset (Fin r), J.Nonempty → (∑ i ∈ J, x i) ≤ p J.card}

def PriceEquation (m r : ℕ) (p : ℕ → ℝ) : Prop :=
  (volume (priceRegion r p)).toReal = 1 - (r : ℝ) / ((m : ℝ) + 1)

def PriceStep (m r : ℕ) (p : ℕ → ℝ) (price : ℝ) : Prop :=
  PriceEquation m r (Function.update p r price)

def PriceRecursion (m : ℕ) (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ ∀ r, 0 < r → r ≤ m → PriceEquation m r p

/-- Value of a bundle at the given type minus its posted price. -/
def bundleUtility {m : ℕ} (p : ℕ → ℝ) (x : Coordinates m) (J : Finset (Fin m)) : ℝ :=
  (∑ i ∈ J, x i) - p J.card

def IsBestBundle {m : ℕ} (p : ℕ → ℝ) (x : Coordinates m) (J : Finset (Fin m)) : Prop :=
  ∀ I, bundleUtility p x I ≤ bundleUtility p x J

/-- Every type receives a maximizing bundle and pays its posted price. -/
def Mechanism.IsBundlePricing {m : ℕ} (M : Mechanism m) (p : ℕ → ℝ) : Prop :=
  ∀ x, ∃ J : Finset (Fin m), IsBestBundle p x.val J ∧
    (∀ i, M.allocation x i = if i ∈ J then 1 else 0) ∧ M.payment x = p J.card

/-- The precise main theorem (`thm:main-precise`). The price at each step
is uniquely determined by the earlier equations, and a corresponding
bundle-pricing mechanism attains the revenue maximum among truthful,
individually rational mechanisms. -/
def MainAuctionTheorem : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ r : ℕ, 0 < r → r ≤ m → ∀ p : ℕ → ℝ,
      (∀ j, 0 < j → j < r → PriceEquation m j p) → ∃! price, PriceStep m r p price) ∧
    (∃ (p : ℕ → ℝ) (M : Mechanism m), PriceRecursion m p ∧ M.IsBundlePricing p ∧
      M.Truthful ∧ M.IndividuallyRational ∧
      ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue)

end

end SJA.Auction
