module

public import SJA.CompleteRows
public import SJA.ContactComparison
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace SJA

/-- A cut is indexed from zero and refers to an earlier row indexed from one. -/
def earlierRank {m : ℕ} (j : Fin m) : ℕ := j.val + 1

theorem earlierRank_pos {m : ℕ} (j : Fin m) : 1 ≤ earlierRank j := by
  unfold earlierRank
  omega

theorem earlierRank_lt {n : ℕ} (j : Fin (n - 1)) : earlierRank j < n := by
  have := j.isLt
  unfold earlierRank
  omega

/-- The positive weights, order inequality, and the two identities in Lemma 5.1.
Here X and v are the actual position and velocity of the last row. -/
structure ContactWeights {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (t X v : ℝ) where
  weight : Fin (n - 1) → ℝ
  weight_pos : ∀ j, 0 < weight j
  order : ∀ j : Fin (n - 1), 0 ≤ (earlierRank j : ℝ) - (n : ℝ) * rows.position (earlierRank j) t / X
  dilation : ∑ j, weight j * (X - rows.position (earlierRank j) t) = 2 * ((n : ℝ) - 1)
  translation : (∑ j, weight j * translationTerm n (earlierRank j) t v
    (rows.velocity (earlierRank j) t) X (rows.position (earlierRank j) t)) = translationBaseline n t v X

def ContactWeights.castVelocity {n : ℕ} {r : OrdinaryRows n} {rows : CompleteRows r} {t X v w : ℝ}
    (weights : ContactWeights rows t X v) (h : v = w) : ContactWeights rows t X w := h ▸ weights

@[simp] theorem ContactWeights.castVelocity_weight {n : ℕ} {r : OrdinaryRows n} {rows : CompleteRows r}
    {t X v w : ℝ} (weights : ContactWeights rows t X v) (h : v = w) :
    (weights.castVelocity h).weight = weights.weight := by
  subst w
  rfl

def ContactWeights.castPosition {n : ℕ} {r : OrdinaryRows n} {rows : CompleteRows r} {t X Y v : ℝ}
    (weights : ContactWeights rows t X v) (h : X = Y) : ContactWeights rows t Y v := h ▸ weights

@[simp] theorem ContactWeights.castPosition_weight {n : ℕ} {r : OrdinaryRows n} {rows : CompleteRows r}
    {t X Y v : ℝ} (weights : ContactWeights rows t X v) (h : X = Y) :
    (weights.castPosition h).weight = weights.weight := by
  subst Y
  rfl

end SJA
