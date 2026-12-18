module

public import SJA.Auction.CalibratedSequence
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The maximum reduction of entry `j` from the upper endpoint `e`. -/
def entryReduction (a : ℕ → ℝ) (e : ℝ) (limit j : ℕ) : ℝ :=
  if j < limit then max (e - a j) 0 else 0

/-- Amount removed before the path begins to change entry `j`. -/
def reductionBefore (a : ℕ → ℝ) (e : ℝ) (limit j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, entryReduction a e limit i

/-- Parameterize the paper's path by the total reduction from the cube.
At most `limit` entries can change. -/
def pricePath (a : ℕ → ℝ) (e : ℝ) (limit n : ℕ) (t : ℝ) : Coordinates n :=
  fun j => e - min (max (t - reductionBefore a e limit j.val) 0) (entryReduction a e limit j.val)

theorem entryReduction_nonneg (a : ℕ → ℝ) (e : ℝ) (limit j : ℕ) :
    0 ≤ entryReduction a e limit j := by
  unfold entryReduction
  split <;> simp

theorem entryReduction_antitone {a : ℕ → ℝ} (ha : Monotone a) (e : ℝ) (limit : ℕ) :
    Antitone (entryReduction a e limit) := by
  intro i j hij
  by_cases hj : j < limit
  · simp only [entryReduction, ite_eq_left hj, ite_eq_left (hij.trans_lt hj)]
    exact max_le_max (sub_le_sub_left (ha hij) e) le_rfl
  · simpa only [entryReduction, ite_eq_right hj] using entryReduction_nonneg a e limit i

@[simp] theorem reductionBefore_zero (a : ℕ → ℝ) (e : ℝ) (limit : ℕ) :
    reductionBefore a e limit 0 = 0 := by simp [reductionBefore]

theorem reductionBefore_succ (a : ℕ → ℝ) (e : ℝ) (limit j : ℕ) :
    reductionBefore a e limit (j + 1) = reductionBefore a e limit j + entryReduction a e limit j :=
  Finset.sum_range_succ _ _

theorem reductionBefore_monotone (a : ℕ → ℝ) (e : ℝ) (limit : ℕ) :
    Monotone (reductionBefore a e limit) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [reductionBefore_succ]
  exact le_add_of_nonneg_right (entryReduction_nonneg ..)

theorem continuous_entryReduction (a : ℕ → ℝ) (limit j : ℕ) :
    Continuous (fun e : ℝ => entryReduction a e limit j) := by
  by_cases h : j < limit
  · simp only [entryReduction, ite_eq_left h]
    fun_prop
  · simpa only [entryReduction, ite_eq_right h] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

theorem continuous_reductionBefore (a : ℕ → ℝ) (limit j : ℕ) :
    Continuous (fun e : ℝ => reductionBefore a e limit j) :=
  continuous_finsetSum _ fun i _ => continuous_entryReduction a limit i

theorem continuous_pricePath (a : ℕ → ℝ) (limit n : ℕ) :
    Continuous (fun p : ℝ × ℝ => pricePath a p.1 limit n p.2) := by
  apply continuous_pi
  intro j
  exact continuous_fst.sub (((continuous_snd.sub ((continuous_reductionBefore a limit j.val).comp
    continuous_fst)).max continuous_const).min ((continuous_entryReduction a limit j.val).comp continuous_fst))

theorem pricePath_le_cap (a : ℕ → ℝ) (e t : ℝ) (limit n : ℕ) (j : Fin n) :
    pricePath a e limit n t j ≤ e := by
  unfold pricePath
  exact sub_le_self _ (le_min (le_max_right _ _) (entryReduction_nonneg ..))

theorem cap_sub_entryReduction_le_pricePath (a : ℕ → ℝ) (e t : ℝ) (limit n : ℕ) (j : Fin n) :
    e - entryReduction a e limit j.val ≤ pricePath a e limit n t j :=
  sub_le_sub_left (min_le_right _ _) _

theorem pricePath_ge_one {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) {e : ℝ} (he : 1 ≤ e)
    (t : ℝ) (limit n : ℕ) (j : Fin n) : 1 ≤ pricePath a e limit n t j := by
  apply le_trans _ (cap_sub_entryReduction_le_pricePath a e t limit n j)
  rw [le_sub_iff_add_le']
  have h : entryReduction a e limit j.val ≤ e - 1 := by
    unfold entryReduction
    split
    · exact max_le (sub_le_sub_left (ha.one_le _) _) (sub_nonneg.2 he)
    · exact sub_nonneg.2 he
  linarith only [h]

theorem pricePath_eq_cap_of_le {a : ℕ → ℝ} {e t : ℝ} {limit n : ℕ} (j : Fin n)
    (h : t ≤ reductionBefore a e limit j.val) : pricePath a e limit n t j = e := by
  rw [pricePath, max_eq_right (sub_nonpos.2 h), min_eq_left (entryReduction_nonneg ..), sub_zero]

theorem pricePath_eq_cap_of_limit {a : ℕ → ℝ} {e t : ℝ} {limit n : ℕ} (j : Fin n)
    (h : limit ≤ j.val) : pricePath a e limit n t j = e := by
  rw [pricePath, entryReduction, ite_eq_right (not_lt_of_ge h), min_eq_right (le_max_right _ _), sub_zero]

theorem pricePath_eq_cap_sub_of_ge {a : ℕ → ℝ} {e t : ℝ} {limit n : ℕ} (j : Fin n)
    (h : reductionBefore a e limit (j.val + 1) ≤ t) :
    pricePath a e limit n t j = e - entryReduction a e limit j.val := by
  rw [reductionBefore_succ] at h
  rw [pricePath, min_eq_right ((le_sub_iff_add_le).2 (by linarith only [h]) |>.trans (le_max_left _ _))]

theorem sorted_pricePath {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) {e : ℝ} (he : 1 ≤ e)
    (limit n : ℕ) (t : ℝ) : Sorted (pricePath a e limit n t) := by
  refine ⟨fun j => zero_le_one.trans (pricePath_ge_one ha he t limit n j), ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  by_cases ht : t ≤ reductionBefore a e limit j.val
  · rw [pricePath_eq_cap_of_le j ht]
    exact pricePath_le_cap a e t limit n i
  · have hle := reductionBefore_monotone a e limit (Nat.succ_le_of_lt hij)
    rw [pricePath_eq_cap_sub_of_ge i (hle.trans (le_of_not_ge ht))]
    exact (sub_le_sub_left (entryReduction_antitone ha.1.monotone e limit hij.le) e).trans
      (cap_sub_entryReduction_le_pricePath a e t limit n j)

theorem pricePath_at_zero (a : ℕ → ℝ) (e : ℝ) (limit n : ℕ) :
    pricePath a e limit n 0 = fun _ => e := by
  funext j
  apply pricePath_eq_cap_of_le
  simpa only [reductionBefore_zero] using reductionBefore_monotone a e limit (Nat.zero_le j.val)

theorem pricePath_at_end (a : ℕ → ℝ) (e : ℝ) (limit n : ℕ) (j : Fin n) :
    pricePath a e limit n (reductionBefore a e limit limit) j =
      if j.val < limit then min e (a j.val) else e := by
  by_cases hj : j.val < limit
  · rw [ite_eq_left hj, pricePath_eq_cap_sub_of_ge j (reductionBefore_monotone a e limit hj),
      entryReduction, ite_eq_left hj]
    rcases le_total (a j.val) e with h | h
    · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h, sub_sub_cancel]
    · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_zero]
  · rw [ite_eq_right hj, pricePath_eq_cap_of_limit j (le_of_not_gt hj)]

theorem pricePath_on_segment {a : ℕ → ℝ} (ha : Monotone a) {e t : ℝ} {limit n i : ℕ}
    (hi : i < limit) (hae : a i ≤ e)
    (ht : t ∈ Icc (reductionBefore a e limit i) (reductionBefore a e limit (i + 1)))
    (j : Fin n) :
    pricePath a e limit n t j =
      if j.val < i then a j.val else if j.val = i then e + reductionBefore a e limit i - t else e := by
  rcases lt_trichotomy j.val i with hlt | heq | hgt
  · have hj := hlt.trans hi
    rw [ite_eq_left hlt, pricePath_eq_cap_sub_of_ge j
      ((reductionBefore_monotone a e limit (Nat.succ_le_of_lt hlt)).trans ht.1),
      entryReduction, ite_eq_left hj, max_eq_left (sub_nonneg.2 ((ha hlt.le).trans hae)), sub_sub_cancel]
  · simp only [heq, lt_irrefl, ite_false, ite_true, pricePath]
    rw [max_eq_left (sub_nonneg.2 ht.1), min_eq_left]
    · ring
    · have h := ht.2
      rw [reductionBefore_succ] at h
      linarith only [h]
  · rw [ite_eq_right (not_lt_of_ge hgt.le), ite_eq_right hgt.ne', pricePath_eq_cap_of_le j
      (ht.2.trans (reductionBefore_monotone a e limit (Nat.succ_le_of_lt hgt)))]

private theorem capped_reduction_eq_sub (t s b : ℝ) (hb : 0 ≤ b) :
    min (max (t - s) 0) b = max (t - s) 0 - max (t - (s + b)) 0 := by
  by_cases ht : t ≤ s
  · rw [max_eq_right (sub_nonpos.2 ht), min_eq_left hb,
      max_eq_right (sub_nonpos.2 (by linarith only [ht, hb])), sub_zero]
  · have hp : 0 ≤ t - s := sub_nonneg.2 (le_of_not_ge ht)
    rw [max_eq_left hp]
    by_cases ht' : t ≤ s + b
    · rw [min_eq_left (by linarith only [ht']), max_eq_right (sub_nonpos.2 ht'), sub_zero]
    · rw [min_eq_right (by linarith only [lt_of_not_ge ht']), max_eq_left (by linarith only [lt_of_not_ge ht'])]
      ring

theorem sum_pricePath_reduction (a : ℕ → ℝ) (e t : ℝ) (limit n : ℕ) (ht : 0 ≤ t) :
    (∑ j : Fin n, (e - pricePath a e limit n t j)) = min t (reductionBefore a e limit n) := by
  simp only [pricePath, sub_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (max (t - reductionBefore a e limit i) 0)
    (entryReduction a e limit i))]
  have he (i : ℕ) : min (max (t - reductionBefore a e limit i) 0) (entryReduction a e limit i) =
      max (t - reductionBefore a e limit i) 0 - max (t - reductionBefore a e limit (i + 1)) 0 := by
    rw [reductionBefore_succ, capped_reduction_eq_sub t _ _ (entryReduction_nonneg ..)]
  simp_rw [he]
  rw [Finset.sum_range_sub', reductionBefore_zero, sub_zero, max_eq_left ht]
  by_cases h : t ≤ reductionBefore a e limit n
  · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.2 (le_of_not_ge h)), sub_sub_cancel]

theorem reductionBefore_eq_of_limit_le {a : ℕ → ℝ} {e : ℝ} {j l l' : ℕ}
    (hl : j ≤ l) (hl' : j ≤ l') : reductionBefore a e l j = reductionBefore a e l' j := by
  unfold reductionBefore
  exact Finset.sum_congr rfl fun i hi => by
    have hi' := Finset.mem_range.1 hi
    simp only [entryReduction, ite_eq_left (hi'.trans_le hl), ite_eq_left (hi'.trans_le hl')]

theorem takePrefix_pricePath (a : ℕ → ℝ) (e t : ℝ) (limit : ℕ) {r n : ℕ} (h : r ≤ n) :
    takePrefix (pricePath a e limit n t) h = pricePath a e limit r t := rfl

/-- Increasing the number of entries allowed to change has no effect on
the path before it reaches the smaller limit. -/
theorem pricePath_eq_of_limit {a : ℕ → ℝ} {e t : ℝ} {l l' s n : ℕ} (hs : s ≤ l) (hs' : s ≤ l')
    (ht : t ≤ reductionBefore a e l s) : pricePath a e l n t = pricePath a e l' n t := by
  funext j
  rcases lt_or_ge j.val s with hj | hj
  · unfold pricePath
    rw [reductionBefore_eq_of_limit_le (hj.le.trans hs) (hj.le.trans hs')]
    simp only [entryReduction, ite_eq_left (hj.trans_le hs), ite_eq_left (hj.trans_le hs')]
  · have ht' : t ≤ reductionBefore a e l' s :=
      ht.trans_eq (reductionBefore_eq_of_limit_le hs hs')
    rw [pricePath_eq_cap_of_le j (ht.trans (reductionBefore_monotone a e l hj)),
      pricePath_eq_cap_of_le j (ht'.trans (reductionBefore_monotone a e l' hj))]

theorem reductionBefore_eq_of_zero {a : ℕ → ℝ} (ha : Monotone a) {e : ℝ} {l j k : ℕ}
    (hj : entryReduction a e l j = 0) (hk : j ≤ k) :
    reductionBefore a e l k = reductionBefore a e l j := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h : entryReduction a e l k = 0 := le_antisymm
      ((entryReduction_antitone ha e l hk).trans_eq hj) (entryReduction_nonneg ..)
    rw [reductionBefore_succ, h, add_zero, ih]

theorem exists_pricePath_segment {a : ℕ → ℝ} {e t : ℝ} {l : ℕ} (ht₀ : 0 < t)
    (htl : t ≤ reductionBefore a e l l) :
    ∃ i < l, a i < e ∧ t ∈ Ioc (reductionBefore a e l i) (reductionBefore a e l (i + 1)) := by
  have hl : 0 < l := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    rw [h0, reductionBefore_zero] at htl
    exact ht₀.not_ge htl
  have h : ∃ i : ℕ, t ≤ reductionBefore a e l (i + 1) :=
    ⟨l - 1, by rwa [Nat.sub_add_cancel hl]⟩
  let i := Nat.find h
  have hi : i ≤ l - 1 := Nat.find_min' h (by rwa [Nat.sub_add_cancel hl])
  have hilt : i < l := by omega
  have hright : t ≤ reductionBefore a e l (i + 1) := Nat.find_spec h
  have hleft : reductionBefore a e l i < t := by
    rcases Nat.eq_zero_or_pos i with heq | hp
    · rwa [heq, reductionBefore_zero]
    · have hmin := Nat.find_min h (show i - 1 < i by omega)
      rwa [Nat.sub_add_cancel hp, not_le] at hmin
  refine ⟨i, hilt, ?_, ⟨hleft, hright⟩⟩
  have hR : reductionBefore a e l i < reductionBefore a e l (i + 1) := hleft.trans_le hright
  rw [reductionBefore_succ, entryReduction, ite_eq_left hilt, lt_add_iff_pos_right,
    lt_max_iff, lt_self_iff_false, or_false, sub_pos] at hR
  exact hR

end

end SJA.Auction
