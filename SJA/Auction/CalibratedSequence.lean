module

public import SJA.Auction.StationaryDeficiency
import SJA.CalibratedExistence
import SJA.Path
import Mathlib.Tactic

@[expose] public section

namespace SJA.Auction

noncomputable section

/-- A sequence with a strictly increasing calibrated list at every length. -/
def StrictCalibratedSequence (a : ℕ → ℝ) : Prop :=
  StrictMono a ∧ ∀ n, Calibrated (fun j : Fin n => a j.val)

private theorem eq_of_strict_calibrated {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictMono a) (hb : Calibrated b) (hb' : StrictMono b) : b = a := by
  have hzero : D b = 0 := hb.2 _ (Nat.succ_pos _) le_rfl
  refine eq_calibrated_of_stationary ha ha' hb.feasible
    (zero_lt_one.trans_le (feasible_first_ge_one hb.feasible)) hzero
    (Q_pos_of_strictMono (Nat.succ_pos _) hb.1 hb') (fun z => ?_)
  have h := hasDerivAt_calibrated_prefix (z := z) hb (le_rfl : n + 1 ≤ n + 1)
  exact h

/-- The calibrated sequence supplied by the strict corners theorem. -/
theorem exists_strictCalibratedSequence : ∃ a : ℕ → ℝ, StrictCalibratedSequence a := by
  let A (n : ℕ) := Classical.choose (exists_strict_calibrated n)
  have hA (n : ℕ) : StrictMono (A n) ∧ Calibrated (A n) :=
    Classical.choose_spec (exists_strict_calibrated n)
  let a (n : ℕ) := A n (Fin.last n)
  have hentry (n : ℕ) (j : Fin (n + 1)) : a j.val = A n j := by
    have h : j.val + 1 ≤ n + 1 := j.isLt
    have he := eq_of_strict_calibrated (hA j.val).2 (hA j.val).1
      ((hA n).2.takePrefix h) ((hA n).1.comp (Fin.strictMono_castLE h))
    have hj := congrFun he (Fin.last j.val)
    exact hj.symm
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    have hi : i < j + 1 := by omega
    have hf : (⟨i, hi⟩ : Fin (j + 1)) < Fin.last j := hij
    rw [hentry j ⟨i, hi⟩]
    exact (hA j).1 hf
  · intro n
    cases n with
    | zero => exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, by omega⟩
    | succ n =>
      have he : (fun j : Fin (n + 1) => a j.val) = A n := funext (hentry n)
      rw [he]
      exact (hA n).2

theorem StrictCalibratedSequence.first_eq_one {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) :
    a 0 = 1 := (ha.2 1).first_eq_one

theorem StrictCalibratedSequence.one_le {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (i : ℕ) :
    1 ≤ a i := ha.first_eq_one ▸ ha.1.monotone (Nat.zero_le i)

end

end SJA.Auction
