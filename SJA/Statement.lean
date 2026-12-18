module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace SJA

noncomputable section

/-- The coordinates and list entries in dimension `n`, indexed from zero. -/
abbrev Coordinates (n : ℕ) := Fin n → ℝ

def Sorted {n : ℕ} (a : Coordinates n) : Prop :=
  (∀ i, 0 ≤ a i) ∧ Monotone a

def partialSum {n : ℕ} (a : Coordinates n) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < j then a i else 0

def K {n : ℕ} (a : Coordinates n) : Set (Coordinates n) :=
  {x | (∀ i, 0 ≤ x i) ∧
    ∀ I : Finset (Fin n), (∑ i ∈ I, x i) ≤ partialSum a n - partialSum a (n - I.card)}

/-- Drop coordinate `i` and preserve the order of the other coordinates. -/
def dropCoordinate {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) : Coordinates n :=
  fun j => x (i.succAbove j)

def V {n : ℕ} (a : Coordinates n) : ℝ := (volume (K a)).toReal

def P : {n : ℕ} → Coordinates n → ℝ
  | 0, _ => 0
  | n + 1, a => ∑ i : Fin (n + 1), (volume (dropCoordinate i '' K a)).toReal

def D {n : ℕ} (a : Coordinates n) : ℝ := V a - P a

def takePrefix {j n : ℕ} (a : Coordinates n) (h : j ≤ n) : Coordinates j :=
  fun i => a (Fin.castLE h i)

def Calibrated {n : ℕ} (a : Coordinates n) : Prop :=
  Sorted a ∧ ∀ j : ℕ, 0 < j → ∀ h : j ≤ n, D (takePrefix a h) = 0

/-- Theorem 1.2 at length `n + 1`. The first and last entries always exist. -/
def StrictCornersAt (n : ℕ) : Prop :=
  ∀ (a : Coordinates (n + 1)),
    a 0 = 1 → StrictMono a → Calibrated a →
    D (Fin.snoc a (a (Fin.last n))) < 0 ∧
    (∃! c : ℝ, a (Fin.last n) < c ∧ Calibrated (Fin.snoc a c)) ∧
    (∀ c : ℝ, a (Fin.last n) < c → Calibrated (Fin.snoc a c) →
      (27 : ℝ) / 100 < c - a (Fin.last n))

/-- The strict corners statement in every positive dimension. -/
def StrictCorners : Prop := ∀ n : ℕ, StrictCornersAt n

end

end SJA
