module

public import SJA.Auction.PriceLists
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

namespace SJA.Auction

noncomputable section

variable {a : ℕ → ℝ} {e : ℝ} {m : ℕ}

/-- The price formula of Appendix B for each prefix of each root list. -/
theorem prefix_price_formula (s : PricePathSolution a e m)
    (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {j r : ℕ} (hj : j ≤ r) (hr : r ≤ m) :
    (∑ i : Fin j, (1 - takePrefix (s.entries r) hj i / e)) =
      min (s.price j) (s.price r) := by
  have he' : 0 < e := zero_lt_one.trans_le he
  have heq (x : ℝ) : 1 - x / e = (e - x) / e := by rw [sub_div, div_self he'.ne']
  simp_rw [heq]
  rw [← Finset.sum_div, s.prefix_reduction_eq_min ha he hj hr]
  unfold PricePathSolution.price
  rcases le_total (s.reduction j) (s.reduction r) with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h he'.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h he'.le)]

/-- The raw prices rise up to the cap threshold and fall weakly afterwards.
The sequence of discounts is indexed from zero. -/
theorem price_increments_at_threshold (s : PricePathSolution a e m)
    (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {k : ℕ} (hk : k + 1 ≤ m) :
    (a k ≤ e → s.price (k + 1) - s.price k = 1 - a k / e) ∧
    (e ≤ a k → s.price (k + 1) ≤ s.price k) := by
  have he' : 0 < e := zero_lt_one.trans_le he
  constructor
  · intro h
    have hprev : s.reduction k = reductionBefore a e (k + 1) k := by
      cases k with
      | zero => rw [s.reduction_zero, reductionBefore_zero]
      | succ j =>
        rw [s.root_eq_end_of_le_cap ha he (by omega) ((ha.1.monotone (Nat.le_succ j)).trans h)]
        exact reductionBefore_eq_of_limit_le le_rfl (Nat.le_succ _)
    unfold PricePathSolution.price
    rw [s.root_eq_end_of_le_cap ha he hk h, reductionBefore_succ, hprev]
    have hentry : entryReduction a e (k + 1) k = e - a k := by
      simp [entryReduction, max_eq_left (sub_nonneg.mpr h)]
    rw [hentry, ← sub_div, add_sub_cancel_left, sub_div, div_self he'.ne']
  · intro h
    have hlast : s.entries (k + 1) (Fin.last k) = e := by
      have hz : entryReduction a e (k + 1) k = 0 := by
        simp [entryReduction, max_eq_right (sub_nonpos.mpr h)]
      unfold PricePathSolution.entries pricePath
      rw [Fin.val_last, hz, min_eq_right (le_max_right _ _), sub_zero]
    have hsum := s.prefix_reduction_eq_min ha he (le_rfl : k + 1 ≤ k + 1) hk
    have hpre := s.prefix_reduction_eq_min ha he (Nat.le_succ k) hk
    have heq : s.reduction (k + 1) = min (s.reduction k) (s.reduction (k + 1)) := by
      rw [min_self, Fin.sum_univ_castSucc] at hsum
      change (∑ i : Fin k, (e - s.entries (k + 1) i.castSucc)) +
        (e - s.entries (k + 1) (Fin.last k)) = _ at hsum
      rw [hlast, sub_self, add_zero] at hsum
      exact hsum.symm.trans hpre
    exact div_le_div_of_nonneg_right (heq.trans_le (min_le_left _ _)) he'.le


/-- The calibrated sequence is unique, including as an infinite sequence. -/
theorem StrictCalibratedSequence.unique {b : ℕ → ℝ}
    (ha : StrictCalibratedSequence a) (hb : StrictCalibratedSequence b) : a = b := by
  funext k
  let c : Coordinates (k + 1) := fun j => b j.val
  have hc : Calibrated c := hb.2 _
  have hz : D c = 0 := hc.2 _ (Nat.succ_pos _) le_rfl
  have h : c = fun j : Fin (k + 1) => a j.val := by
    refine eq_calibrated_of_stationary (ha.2 (k+1)) (ha.1.comp (fun _ _ h => h)) hc.feasible
      (zero_lt_one.trans_le (feasible_first_ge_one hc.feasible)) hz
      (Q_pos_of_strictMono (Nat.succ_pos _) hc.1 (hb.1.comp (fun _ _ h => h))) (fun z => ?_)
    exact hasDerivAt_calibrated_prefix (z := z) hc (le_rfl : k + 1 ≤ k + 1)
  exact (congrFun h (Fin.last k)).symm

/-- At the first strictly binding cap the raw price falls strictly. -/
theorem price_falls_at_crossing (s : PricePathSolution a e m)
    (ha : StrictCalibratedSequence a) {k : ℕ} (hk : k + 2 ≤ m)
    (hprev : a k ≤ e) (hnext : e < a (k + 1)) :
    s.price (k + 2) < s.price (k + 1) := by
  have he := (ha.one_le k).trans hprev
  let b : Coordinates (k + 1) := fun j => a j.val
  have hneg : D (Fin.snoc b e) < 0 := by
    have h := strictMonoOn_append_D (ha.2 (k + 1)) (show b (Fin.last k) ≤ e from hprev)
      (show b (Fin.last k) ≤ a (k+1) from ha.1.monotone (Nat.le_succ k)) hnext
    have heq : Fin.snoc b (a (k + 1)) = fun j : Fin (k + 2) => a j.val := by
      funext j
      cases j using Fin.lastCases <;> simp [b]
    change D (Fin.snoc b e) < D (Fin.snoc b (a (k + 1))) at h
    rw [heq] at h
    exact h.trans_eq ((ha.2 (k + 2)).2 _ (Nat.succ_pos _) le_rfl)
  have heq : reductionBefore a e (k + 2) (k + 2) = s.reduction (k + 1) := by
    rw [s.root_eq_end_of_le_cap ha he (by omega) hprev, reductionBefore_succ,
      reductionBefore_eq_of_limit_le (Nat.le_succ (k+1)) le_rfl]
    simp [entryReduction, max_eq_right (sub_nonpos.mpr hnext.le)]
  have hend : pricePath a e (k + 2) (k + 2) (reductionBefore a e (k + 2) (k + 2)) =
      Fin.snoc b e := by
    funext j
    rw [pricePath_at_end]
    simp only [j.isLt, ↓reduceIte]
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.val_last, min_eq_left hnext.le]
    | cast j =>
      rw [Fin.snoc_castSucc, Fin.val_castSucc, min_eq_right
        ((ha.1.monotone (Nat.le_of_lt_succ j.isLt)).trans hprev)]
  apply div_lt_div_of_pos_right _ (zero_lt_one.trans_le he)
  rw [← heq]
  refine lt_of_le_of_ne (s.reduction_mem _ hk).2 fun h => ?_
  have hz := s.deficiency_eq_zero _ (Nat.succ_pos _) hk
  rw [h, hend] at hz
  exact hneg.ne hz

/-- The stationary-zero lemma of Appendix B.2 in coordinate form. -/
theorem eq_calibrated_of_equal_partials {n : ℕ} {a c : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictMono a) (hc : Feasible c) (hz : D c = 0)
    {q : ℝ} (hq : 0 < q)
    (h : ∀ i : Fin (n+1), HasDerivAt (fun t : ℝ =>
      MvPolynomial.eval (c + t • Pi.single i (1 : ℝ)) (dPolynomial (n+1))) q 0) :
    c = a := by
  refine eq_calibrated_of_stationary ha ha' hc
    (zero_lt_one.trans_le (feasible_first_ge_one hc)) hz hq ?_
  let f (z : Coordinates (n+1)) := MvPolynomial.eval z (dPolynomial (n+1))
  have hd : Differentiable ℝ f :=
    (contDiff_eval_mvPolynomial (dPolynomial (n+1))).differentiable (by simp)
  have he (z : Coordinates (n+1)) :
      HasDerivAt (fun t : ℝ => f (c + t • z)) (fderiv ℝ f c z) 0 := by
    have hl : HasDerivAt (fun t : ℝ => c + t • z) z 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add c
    simpa using! (hd (c + (0 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he' (i : Fin (n+1)) : fderiv ℝ f c (Pi.single i (1 : ℝ)) = q :=
    (he _).unique (h i)
  intro z
  have hz' : (∑ i : Fin (n+1), z i • Pi.single i (1 : ℝ)) = z := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
  have heq : fderiv ℝ f c z = partialSum z (n+1) * q := by
    conv_lhs => rw [← hz', map_sum]
    simp only [map_smul, he', smul_eq_mul, partialSum_top, Finset.sum_mul]
  rw [← heq]
  exact he z

end

end SJA.Auction
