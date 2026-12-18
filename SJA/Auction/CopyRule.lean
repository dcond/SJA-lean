module

public import SJA.Auction.PricePathRoots
import SJA.Sanity
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA.Auction

noncomputable section

private theorem strictMonoOn_calibrated_last {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (k : ℕ) :
    StrictMonoOn (fun e : ℝ => D (Fin.snoc (fun j : Fin k => a j.val) e))
      {e | 1 ≤ e ∧ ∀ j < k, a j ≤ e} := by
  cases k with
  | zero =>
    intro x hx y hy hxy
    have h (v : ℝ) (hv : 1 ≤ v) : D (Fin.snoc (fun j : Fin 0 => a j.val) v) = v - 1 := by
      rw [D_one _ (by change 0 ≤ v; exact zero_le_one.trans hv)]
      rfl
    dsimp only
    rw [h x hx.1, h y hy.1]
    linarith only [hxy]
  | succ k =>
    intro x hx y hy hxy
    exact strictMonoOn_append_D (ha.2 (k + 1)) (hx.2 k (Nat.lt_succ_self k))
      (hy.2 k (Nat.lt_succ_self k)) hxy

private theorem D_calibrated_last {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (k : ℕ) :
    D (Fin.snoc (fun j : Fin k => a j.val) (a k)) = 0 := by
  have he : Fin.snoc (fun j : Fin k => a j.val) (a k) = fun j : Fin (k + 1) => a j.val := by
    funext j
    cases j using Fin.lastCases <;> simp
  rw [he]
  exact (ha.2 (k + 1)).2 _ (Nat.succ_pos _) le_rfl

private theorem calibrated_last_mem {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (k : ℕ) :
    a k ∈ {e | 1 ≤ e ∧ ∀ j < k, a j ≤ e} :=
  ⟨ha.one_le k, fun _ hj => ha.1.monotone hj.le⟩

theorem deficiency_calibrated_last_nonpos {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) {e : ℝ}
    (he : 1 ≤ e) {k : ℕ} (hprev : ∀ j < k, a j ≤ e) (h : e ≤ a k) :
    D (Fin.snoc (fun j : Fin k => a j.val) e) ≤ 0 :=
  ((strictMonoOn_calibrated_last ha k).monotoneOn ⟨he, hprev⟩ (calibrated_last_mem ha k) h).trans_eq
    (D_calibrated_last ha k)

theorem deficiency_calibrated_last_nonneg {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) {e : ℝ}
    {k : ℕ} (h : a k ≤ e) : 0 ≤ D (Fin.snoc (fun j : Fin k => a j.val) e) := by
  rw [← D_calibrated_last ha k]
  exact (strictMonoOn_calibrated_last ha k).monotoneOn (calibrated_last_mem ha k)
    ⟨(ha.one_le k).trans h, fun j hj => (ha.1.monotone hj.le).trans h⟩ h

theorem deficiency_calibrated_last_pos {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) {e : ℝ}
    {k : ℕ} (h : a k < e) : 0 < D (Fin.snoc (fun j : Fin k => a j.val) e) := by
  rw [← D_calibrated_last ha k]
  exact strictMonoOn_calibrated_last ha k (calibrated_last_mem ha k)
    ⟨(ha.one_le k).trans h.le, fun j hj => (ha.1.monotone hj.le).trans h.le⟩ h

private theorem path_end_prefix_eq_snoc {a : ℕ → ℝ} {e : ℝ} {l k : ℕ}
    (hk : k ≤ l) (hprev : ∀ j < k, a j ≤ e) (hcur : l ≤ k ∨ e ≤ a k) :
    pricePath a e l (k + 1) (reductionBefore a e l l) = Fin.snoc (fun j : Fin k => a j.val) e := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [pricePath_at_end, Fin.snoc_last, Fin.val_last]
    split
    · exact min_eq_left (hcur.resolve_left (not_le_of_gt ‹k < l›))
    · rfl
  | cast j =>
    rw [pricePath_at_end, Fin.snoc_castSucc, Fin.val_castSucc, ite_eq_left (j.isLt.trans_le hk),
      min_eq_right (hprev _ j.isLt)]

private theorem path_prefix_nonneg_of_lt_height {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} {k l : ℕ} (hk : k < l) (ht : t ≤ reductionBefore a e l l)
    (hcut : reductionBefore a e l k < t) : 0 ≤ D (pricePath a e l (k + 1) t) := by
  have hka : a k < e := by
    by_contra! h
    have hR : entryReduction a e l k = 0 := by
      rw [entryReduction, ite_eq_left hk, max_eq_right (sub_nonpos.2 h)]
    exact hcut.not_ge (ht.trans_eq (reductionBefore_eq_of_zero ha.1.monotone hR hk.le))
  let c := pricePath a e l (k + 1) t (Fin.last k)
  have hcle : a k ≤ c := by
    have hc := cap_sub_entryReduction_le_pricePath a e t l (k + 1) (Fin.last k)
    rwa [Fin.val_last, entryReduction, ite_eq_left hk, max_eq_left (sub_nonneg.2 hka.le), sub_sub_cancel] at hc
  have hpath : pricePath a e l (k + 1) t = Fin.snoc (fun j : Fin k => a j.val) c := by
    funext j
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j =>
      have hj := j.isLt.trans hk
      have hle := (reductionBefore_monotone a e l (Nat.succ_le_of_lt j.isLt)).trans hcut.le
      rw [Fin.snoc_castSucc, pricePath_eq_cap_sub_of_ge j.castSucc hle, Fin.val_castSucc,
        entryReduction, ite_eq_left hj, max_eq_left (sub_nonneg.2 ((ha.1 j.isLt).le.trans hka.le)),
        sub_sub_cancel]
  rw [hpath]
  exact deficiency_calibrated_last_nonneg ha hcle

private theorem first_cap_index {a : ℕ → ℝ} {e : ℝ} {n : ℕ} (h : e ≤ a n) :
    ∃ k ≤ n, e ≤ a k ∧ ∀ j < k, a j < e := by
  have hex : ∃ k, e ≤ a k := ⟨n, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex,
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩

private def CopyRuleAt (a : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ e : ℝ, 1 ≤ e → ∀ t ∈ Icc 0 (reductionBefore a e n n),
    D (pricePath a e n (n + 1) t) ≤ 0 → D (pricePath a e n (n + 2) t) < 0

private theorem propagate_copy {a : ℕ → ℝ} {n l : ℕ} (prev : ∀ j < n, CopyRuleAt a j)
    {e t : ℝ} (he : 1 ≤ e) (ht₀ : 0 ≤ t) {k : ℕ} (hk : k < n) (hnl : n ≤ l)
    (ht : t ≤ reductionBefore a e l k) (hD : D (pricePath a e l (k + 1) t) ≤ 0) :
    D (pricePath a e l (n + 1) t) < 0 := by
  have step (j : ℕ) (hkj : k ≤ j) (hjn : j < n) (hjD : D (pricePath a e l (j + 1) t) ≤ 0) :
      D (pricePath a e l (j + 2) t) < 0 := by
    have htl := ht.trans (reductionBefore_monotone a e l hkj)
    have htle : t ≤ reductionBefore a e j j :=
      htl.trans_eq (reductionBefore_eq_of_limit_le (hjn.le.trans hnl) le_rfl)
    have hEq (r : ℕ) : pricePath a e l r t = pricePath a e j r t :=
      pricePath_eq_of_limit (hjn.le.trans hnl) le_rfl htl
    rw [hEq] at hjD ⊢
    exact prev j hjn e he t ⟨ht₀, htle⟩ hjD
  have all (j : ℕ) (hkj : k ≤ j) (hjn : j ≤ n) : D (pricePath a e l (j + 1) t) ≤ 0 := by
    induction j, hkj using Nat.le_induction with
    | base => exact hD
    | succ j hkj ih =>
      have hjlt : j < n := hjn
      exact (step j hkj hjlt (ih hjlt.le)).le
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hk
  have hk' : k ≤ n - 1 := by omega
  have hn' : n - 1 < n := by omega
  have h := step (n - 1) hk' hn' (all _ hk' hn'.le)
  rwa [show n - 1 + 2 = n + 1 by omega] at h

private theorem path_end_nonpos_of_cap_le {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {n l : ℕ} (prev : ∀ j < n, CopyRuleAt a j) (hnl : n ≤ l) {e : ℝ} (he : 1 ≤ e)
    (hea : e ≤ a n) : D (pricePath a e l (n + 1) (reductionBefore a e l l)) ≤ 0 := by
  obtain ⟨k, hkn, hke, hprev⟩ := first_cap_index hea
  let t := reductionBefore a e l l
  have hD : D (pricePath a e l (k + 1) t) ≤ 0 := by
    rw [path_end_prefix_eq_snoc (hkn.trans hnl) (fun j hj => (hprev j hj).le) (Or.inr hke)]
    exact deficiency_calibrated_last_nonpos ha he (fun j hj => (hprev j hj).le) hke
  rcases eq_or_lt_of_le hkn with rfl | hk
  · exact hD
  · have hR : entryReduction a e l k = 0 := by
      rw [entryReduction, ite_eq_left (hk.trans_le hnl), max_eq_right (sub_nonpos.2 hke)]
    have ht : t ≤ reductionBefore a e l k :=
      (reductionBefore_eq_of_zero ha.1.monotone hR (hk.le.trans hnl)).le
    have ht₀ : 0 ≤ t := by
      simpa only [reductionBefore_zero] using reductionBefore_monotone a e l (Nat.zero_le l)
    exact (propagate_copy prev he ht₀ hk hnl ht hD).le

private theorem feasible_path_root {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {n l : ℕ} (prev : ∀ j < n, CopyRuleAt a j) (hnl : n ≤ l) {e t : ℝ} (he : 1 ≤ e)
    (ht : t ∈ Icc 0 (reductionBefore a e l l)) (hD : D (pricePath a e l (n + 1) t) = 0) :
    Feasible (pricePath a e l (n + 1) t) := by
  refine ⟨sorted_pricePath ha he l (n + 1) t, fun r hr hrn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [← sub_nonneg, ← D, takePrefix_pricePath]
  rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hrn) with rfl | hk
  · exact hD.ge
  · by_cases hcut : t ≤ reductionBefore a e l k
    · by_contra! hneg
      exact (propagate_copy prev he ht.1 hk hnl hcut hneg.le).ne hD
    · exact path_prefix_nonneg_of_lt_height ha (hk.trans_le hnl) ht.2 (lt_of_not_ge hcut)

set_option maxHeartbeats 600000 in
private theorem copyRule_step {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (n : ℕ)
    (prev : ∀ j < n, CopyRuleAt a j) : CopyRuleAt a n := by
  intro e he t ht hDt
  let N : ℝ := (n + 1 : ℕ)
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_pos n
  have hbound (v : ℝ) : 0 ≤ reductionBefore a v n n := by
    simpa only [reductionBefore_zero] using reductionBefore_monotone a v n (Nat.zero_le n)
  have hcube (v : ℝ) (hv : 1 ≤ v) : D (pricePath a v n (n + 1) 0) = v ^ n * (v - N) := by
    rw [pricePath_at_zero, D_const n (zero_le_one.trans hv)]
  have happ (v : ℝ) (hv : 1 ≤ v) : D (pricePath a v n (n + 2) 0) = v ^ (n + 1) * (v - (n + 2 : ℕ)) := by
    rw [pricePath_at_zero, D_const (n + 1) (zero_le_one.trans hv)]
  by_cases hsmall : e ≤ N
  · calc
      D (pricePath a e n (n + 2) t) ≤ D (pricePath a e n (n + 2) 0) :=
        (strictAntiOn_pricePath_deficiency ha he (by omega : n ≤ n + 2)).antitoneOn
          ⟨le_rfl, hbound e⟩ ht ht.1
      _ = e ^ (n + 1) * (e - (n + 2 : ℕ)) := happ e he
      _ < 0 := by
        apply mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans_le he) _)
        dsimp only [N] at hsmall
        push_cast at hsmall ⊢
        linarith only [hsmall]
  by_cases hhigh : a n < e
  · let b := reductionBefore a e n n
    have hend : 0 < D (pricePath a e n (n + 1) b) := by
      rw [path_end_prefix_eq_snoc le_rfl (fun j hj => ((ha.1 hj).trans hhigh).le) (Or.inl le_rfl)]
      exact deficiency_calibrated_last_pos ha hhigh
    have hle := (strictAntiOn_pricePath_deficiency ha he (Nat.le_succ n)).antitoneOn
      ht ⟨hbound e, le_rfl⟩ ht.2
    exact False.elim (hend.not_ge (hle.trans hDt))
  have heI : e ∈ Icc N (a n) := ⟨(lt_of_not_ge hsmall).le, le_of_not_gt hhigh⟩
  have hNI : N ∈ Icc N (a n) := ⟨le_rfl, heI.1.trans heI.2⟩
  have hroot0 (v : ℝ) : ∃ s, v ∈ Icc N (a n) →
      s ∈ Icc 0 (reductionBefore a v n n) ∧ D (pricePath a v n (n + 1) s) = 0 := by
    by_cases hv : v ∈ Icc N (a n)
    · have hv₁ := hN.trans hv.1
      have hstart : 0 ≤ D (pricePath a v n (n + 1) 0) := by
        rw [hcube v hv₁]
        exact mul_nonneg (pow_nonneg (zero_le_one.trans hv₁) _) (sub_nonneg.2 hv.1)
      obtain ⟨s, hs, _⟩ := existsUnique_pricePath_root ha hv₁ (Nat.le_succ n) hstart
        (path_end_nonpos_of_cap_le ha prev le_rfl hv₁ hv.2)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose root hroot using hroot0
  have hrootN : root N = 0 := by
    refine (strictAntiOn_pricePath_deficiency ha hN (Nat.le_succ n)).injOn (hroot N hNI).1
      ⟨le_rfl, hbound N⟩ ?_
    rw [(hroot N hNI).2, hcube N hN, sub_self, mul_zero]
  let G (v : ℝ) := D (pricePath a v n (n + 2) (root v))
  have hGN : G N < 0 := by
    dsimp only [G]
    rw [hrootN, happ N hN]
    apply mul_neg_of_pos_of_neg (pow_pos (zero_lt_one.trans_le hN) _)
    dsimp only [N]
    push_cast
    linarith
  have hGcont : ContinuousOn G (Icc N (a n)) := by
    have hcont := continuousOn_pricePath_root ha (Nat.le_succ n) hN hroot
    have hp : ContinuousOn (fun v => (v, root v)) (Icc N (a n)) := continuous_id.continuousOn.prodMk hcont
    have hm : MapsTo (fun v => (v, root v)) (Icc N (a n)) {p : ℝ × ℝ | 1 ≤ p.1} :=
      fun _ hv => hN.trans hv.1
    change ContinuousOn ((fun p : ℝ × ℝ => D (pricePath a p.1 n (n + 2) p.2)) ∘
      fun v => (v, root v)) (Icc N (a n))
    exact (continuousOn_pricePath_deficiency ha n (n + 2)).comp hp hm
  have hGne (v : ℝ) (hv : v ∈ Icc N (a n)) : G v ≠ 0 := by
    rcases eq_or_lt_of_le hv.1 with heq | hvN
    · rw [← heq]
      exact hGN.ne
    intro hGz
    have hv₁ := hN.trans hv.1
    have hr := hroot v hv
    have hrpos : 0 < root v := by
      apply lt_of_le_of_ne hr.1.1
      intro hz
      have hp : 0 < D (pricePath a v n (n + 1) 0) := by
        rw [hcube v hv₁]
        exact mul_pos (pow_pos (zero_lt_one.trans_le hv₁) _) (sub_pos.2 hvN)
      rw [← hz] at hr
      exact hp.ne' hr.2
    obtain ⟨k, hkn, hke, hkSeg⟩ := exists_pricePath_segment hrpos hr.1.2
    let c := pricePath a v n (n + 2) (root v)
    have hc : Feasible c := by
      refine ⟨sorted_pricePath ha hv₁ n (n + 2) _, fun r hpos hr => ?_⟩
      rw [← sub_nonneg, ← D]
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact hGz.ge
      · have hr' : r ≤ n + 1 := by omega
        have hf := (feasible_path_root ha prev le_rfl hv₁ (hroot v hv).1 (hroot v hv).2).2 r hpos hr'
        rw [takePrefix_pricePath] at hf ⊢
        exact sub_nonneg.2 hf
    have hseg := pricePath_on_segment (n := n + 2) ha.1.monotone hkn hke.le
      (show root v ∈ Icc (reductionBefore a v n k) (reductionBefore a v n (k + 1)) from
        ⟨hkSeg.1.le, hkSeg.2⟩)
    have hpref (j : Fin (n + 2)) (hj : j.val < k) : c j = a j.val :=
      (hseg j).trans (ite_eq_left hj)
    have hlow : c ⟨k, by omega⟩ < v := by
      rw [show c ⟨k, by omega⟩ = v + reductionBefore a v n k - root v from
        (hseg ⟨k, by omega⟩).trans (by simp)]
      linarith only [hkSeg.1]
    have htail (j : Fin (n + 2)) (hj : k < j.val) : c j = v := by
      rw [show c j = _ from hseg j, ite_eq_right (not_lt_of_ge hj.le), ite_eq_right hj.ne']
    exact repeated_tail_zero_impossible (ha.2 (n + 2))
      (fun _ _ h => ha.1 h) hc (by omega) hpref hlow htail (hroot v hv).2 hGz
  have hGneg : G e < 0 := by
    by_contra! hnonneg
    have hs : Icc N e ⊆ Icc N (a n) := fun _ hs => ⟨hs.1, hs.2.trans heI.2⟩
    obtain ⟨v, hv, hz⟩ := intermediate_value_Icc heI.1 (hGcont.mono hs) ⟨hGN.le, hnonneg⟩
    exact hGne v (hs hv) hz
  have hrt : root e ≤ t := by
    by_contra! hlt
    have hltD := strictAntiOn_pricePath_deficiency ha he (Nat.le_succ n) ht (hroot e heI).1 hlt
    exact (hltD.trans_le hDt).ne (hroot e heI).2
  exact ((strictAntiOn_pricePath_deficiency ha he (by omega : n ≤ n + 2)).antitoneOn
    (hroot e heI).1 ht hrt).trans_lt hGneg

/-- The copy rule (`lem:auc-copy`). Appending one more copy of the cap
makes the deficiency negative at and beyond the zero of the original list. -/
theorem copyRule {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) (n : ℕ) {e t : ℝ}
    (he : 1 ≤ e) (ht : t ∈ Icc 0 (reductionBefore a e n n))
    (hD : D (pricePath a e n (n + 1) t) ≤ 0) : D (pricePath a e n (n + 2) t) < 0 := by
  have h : ∀ n, CopyRuleAt a n := fun n => Nat.strong_induction_on n (copyRule_step ha)
  exact h n e he t ht hD

theorem feasible_pricePath_root {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {n l : ℕ} (hnl : n ≤ l) {e t : ℝ} (he : 1 ≤ e) (ht : t ∈ Icc 0 (reductionBefore a e l l))
    (hD : D (pricePath a e l (n + 1) t) = 0) : Feasible (pricePath a e l (n + 1) t) :=
  feasible_path_root ha (fun j _ _ he _ ht hD => copyRule ha j he ht hD) hnl he ht hD

theorem deficiency_pricePath_end_nonpos {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {n l : ℕ} (hnl : n ≤ l) {e : ℝ} (he : 1 ≤ e) (hea : e ≤ a n) :
    D (pricePath a e l (n + 1) (reductionBefore a e l l)) ≤ 0 :=
  path_end_nonpos_of_cap_le ha (fun j _ _ he _ ht hD => copyRule ha j he ht hD) hnl he hea

end

end SJA.Auction
