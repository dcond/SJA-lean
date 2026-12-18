module

public import SJA.Auction.CopyRule
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The roots for the positive-dimensional price paths at a common cap. -/
structure PricePathSolution (a : ℕ → ℝ) (e : ℝ) (m : ℕ) where
  reduction : ℕ → ℝ
  reduction_zero : reduction 0 = 0
  reduction_mem : ∀ r ≤ m, reduction r ∈ Icc 0 (reductionBefore a e r r)
  deficiency_eq_zero : ∀ r, 0 < r → r ≤ m → D (pricePath a e r r (reduction r)) = 0

def PricePathSolution.entries {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (r : ℕ) : Coordinates r := pricePath a e r r (s.reduction r)

def PricePathSolution.price {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (r : ℕ) : ℝ := s.reduction r / e

@[simp] theorem PricePathSolution.price_zero {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) : s.price 0 = 0 := by simp [PricePathSolution.price, s.reduction_zero]

private theorem path_eq_calibrated_after_end {a : ℕ → ℝ} (ha : Monotone a) {e t : ℝ} {n : ℕ}
    (he : a n ≤ e) (ht : reductionBefore a e (n + 1) (n + 1) ≤ t) :
    pricePath a e (n + 1) (n + 1) t = fun j : Fin (n + 1) => a j.val := by
  funext j
  rw [pricePath_eq_cap_sub_of_ge j
    ((reductionBefore_monotone a e (n + 1) (Nat.succ_le_of_lt j.isLt)).trans ht),
    entryReduction, ite_eq_left j.isLt,
    max_eq_left (sub_nonneg.2 ((ha (Nat.le_of_lt_succ j.isLt)).trans he)), sub_sub_cancel]

theorem exists_pricePathSolution {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e : ℝ} (he : 1 ≤ e) {m : ℕ} (hem : (m : ℝ) < e) : Nonempty (PricePathSolution a e m) := by
  have hroots (r : ℕ) : ∃ t, (r = 0 → t = 0) ∧
      (r ≤ m → t ∈ Icc 0 (reductionBefore a e r r)) ∧
      (0 < r → r ≤ m → D (pricePath a e r r t) = 0) := by
    cases r with
    | zero => exact ⟨0, fun _ => rfl, fun _ => by simp, fun h => (Nat.lt_irrefl 0 h).elim⟩
    | succ n =>
      by_cases hnm : n + 1 ≤ m
      · have hstar : 0 ≤ D (pricePath a e (n + 1) (n + 1) 0) := by
          rw [pricePath_at_zero, D_const n (zero_le_one.trans he)]
          refine mul_nonneg (pow_nonneg (zero_le_one.trans he) _) (sub_nonneg.2 ?_)
          exact (Nat.cast_le.2 hnm).trans hem.le
        have hend : D (pricePath a e (n + 1) (n + 1) (reductionBefore a e (n + 1) (n + 1))) ≤ 0 := by
          rcases le_total e (a n) with h | h
          · exact deficiency_pricePath_end_nonpos ha (Nat.le_succ n) he h
          · rw [path_eq_calibrated_after_end ha.1.monotone h le_rfl]
            exact ((ha.2 (n + 1)).2 _ (Nat.succ_pos n) le_rfl).le
        obtain ⟨t, ht, _⟩ := existsUnique_pricePath_root ha he le_rfl hstar hend
        exact ⟨t, by omega, fun _ => ht.1, fun _ _ => ht.2⟩
      · exact ⟨0, fun _ => rfl, fun h => (hnm h).elim, fun _ h => (hnm h).elim⟩
  choose t ht using hroots
  exact ⟨⟨t, (ht 0).1 rfl, fun r => (ht r).2.1, fun r => (ht r).2.2⟩⟩

theorem PricePathSolution.feasible_entries {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {r : ℕ} (hr : r ≤ m) : Feasible (s.entries r) := by
  cases r with
  | zero => exact ⟨sorted_pricePath ha he 0 0 _, by omega⟩
  | succ n =>
    exact feasible_pricePath_root ha (Nat.le_succ n) he (s.reduction_mem _ hr)
      (s.deficiency_eq_zero _ (Nat.succ_pos n) hr)

theorem PricePathSolution.root_eq_end_of_le_cap {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {k : ℕ} (hkm : k + 1 ≤ m) (hae : a k ≤ e) :
    s.reduction (k + 1) = reductionBefore a e (k + 1) (k + 1) := by
  have h₀ : 0 ≤ reductionBefore a e (k + 1) (k + 1) := by
    simpa only [reductionBefore_zero] using reductionBefore_monotone a e (k + 1) (Nat.zero_le (k + 1))
  refine (strictAntiOn_pricePath_deficiency ha he (n := k) le_rfl).injOn
    (s.reduction_mem _ hkm) ⟨h₀, le_rfl⟩ ?_
  change D (s.entries (k + 1)) = D (pricePath a e (k + 1) (k + 1) (reductionBefore a e (k + 1) (k + 1)))
  rw [show D (s.entries (k + 1)) = 0 from s.deficiency_eq_zero _ (Nat.succ_pos k) hkm,
    path_eq_calibrated_after_end ha.1.monotone hae le_rfl]
  exact ((ha.2 (k + 1)).2 _ (Nat.succ_pos k) le_rfl).symm

private theorem reductionBefore_stops_before_cap {a : ℕ → ℝ} {e : ℝ}
    (ha : Monotone a) {k r : ℕ} (hkr : k + 1 ≤ r) (h : e ≤ a k) :
    reductionBefore a e r r = reductionBefore a e r (k + 1) := by
  have heq : entryReduction a e r (k + 1) = 0 := by
    unfold entryReduction
    split
    · exact max_eq_right (sub_nonpos.2 (h.trans (ha (Nat.le_succ k))))
    · rfl
  exact reductionBefore_eq_of_zero ha heq hkr

theorem PricePathSolution.reduction_le_of_above_cap {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {k r : ℕ} (hkr : k + 1 ≤ r) (hr : r ≤ m) (hae : e ≤ a k) :
    s.reduction r ≤ s.reduction (k + 1) := by
  have hB := reductionBefore_stops_before_cap ha.1.monotone hkr hae
  have hrle := (s.reduction_mem r hr).2.trans_eq hB
  have hrle' := hrle.trans_eq (reductionBefore_eq_of_limit_le hkr le_rfl)
  have hfeas := (s.feasible_entries ha he hr).2 (k + 1) (Nat.succ_pos k) hkr
  have hD := sub_nonneg.2 hfeas
  change 0 ≤ D (pricePath a e r (k + 1) (s.reduction r)) at hD
  rw [pricePath_eq_of_limit hkr le_rfl hrle] at hD
  by_contra! hlt
  have hDlt := strictAntiOn_pricePath_deficiency ha he (n := k) le_rfl
    (s.reduction_mem _ (hkr.trans hr)) ⟨(s.reduction_mem r hr).1, hrle'⟩ hlt
  exact (hDlt.trans_le' hD).ne' (s.deficiency_eq_zero _ (Nat.succ_pos k) (hkr.trans hr))

/-- The reductions of a prefix add up to the smaller of its own root
and the root of the full dimension. -/
theorem PricePathSolution.prefix_reduction_eq_min {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {j r : ℕ} (hjr : j ≤ r) (hr : r ≤ m) :
    (∑ i : Fin j, (e - takePrefix (s.entries r) hjr i)) = min (s.reduction j) (s.reduction r) := by
  rw [show takePrefix (s.entries r) hjr = pricePath a e r j (s.reduction r) from rfl,
    sum_pricePath_reduction _ _ _ _ _ (s.reduction_mem r hr).1, min_comm (s.reduction j)]
  cases j with
  | zero => simp [s.reduction_zero]
  | succ k =>
    rcases le_total (a k) e with h | h
    · rw [s.root_eq_end_of_le_cap ha he (hjr.trans hr) h, reductionBefore_eq_of_limit_le hjr le_rfl]
    · rw [min_eq_left ((s.reduction_mem r hr).2.trans_eq
        (reductionBefore_stops_before_cap ha.1.monotone hjr h)),
        min_eq_left (s.reduction_le_of_above_cap ha he hjr hr h)]

theorem PricePathSolution.prefix_calibrated_of_lt {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {j r : ℕ} (hjr : j ≤ r) (hr : r ≤ m) (hlt : s.reduction j < s.reduction r) :
    Calibrated (takePrefix (s.entries r) hjr) := by
  cases j with
  | zero => exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, by omega⟩
  | succ k =>
    have hae : a k ≤ e := by
      by_contra! h
      exact hlt.not_ge (s.reduction_le_of_above_cap ha he hjr hr h.le)
    have hroot := s.root_eq_end_of_le_cap ha he (hjr.trans hr) hae
    have hp : takePrefix (s.entries r) hjr = fun i : Fin (k + 1) => a i.val := by
      funext i
      have hi := i.isLt.trans_le hjr
      change pricePath a e r (k + 1) (s.reduction r) i = a i.val
      have ht := (reductionBefore_monotone a e r (Nat.succ_le_of_lt i.isLt)).trans
        ((reductionBefore_eq_of_limit_le hjr le_rfl).trans_le (hroot ▸ hlt.le))
      rw [pricePath_eq_cap_sub_of_ge i ht, entryReduction, ite_eq_left hi,
        max_eq_left (sub_nonneg.2 ((ha.1.monotone (Nat.le_of_lt_succ i.isLt)).trans hae)), sub_sub_cancel]
    rw [hp]
    exact ha.2 _

end

end SJA.Auction
