module

public import SJA.Auction.PricePath
import SJA.Sanity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators Topology

namespace SJA.Auction

noncomputable section

theorem K_const_eq_cube (n : ℕ) (e : ℝ) :
    K (fun _ : Fin n => e) = Icc 0 (fun _ => e) := by
  have hcap (J : Finset (Fin n)) : partialSum (fun _ : Fin n => e) n -
      partialSum (fun _ : Fin n => e) (n - J.card) = (J.card : ℝ) * e := by
    rw [partialSum_const e le_rfl, partialSum_const e (Nat.sub_le _ _),
      Nat.cast_sub (card_finset_fin_le J)]
    ring
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, fun i => ?_⟩
    have h := hx.2 {i}
    rw [hcap, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at h
    exact h
  · intro hx
    refine ⟨hx.1, fun J => ?_⟩
    rw [hcap]
    calc
      (∑ i ∈ J, x i) ≤ ∑ _ ∈ J, e := Finset.sum_le_sum fun i _ => hx.2 i
      _ = _ := by simp [nsmul_eq_mul]

theorem V_const (n : ℕ) {e : ℝ} (he : 0 ≤ e) : V (fun _ : Fin n => e) = e ^ n := by
  rw [V, K_const_eq_cube n e]
  change (volume (Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => e))).toReal = _
  rw [Real.volume_Icc_pi_toReal (fun _ => he)]
  simp

theorem D_const (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    D (fun _ : Fin (n + 1) => e) = e ^ n * (e - (n + 1 : ℕ)) := by
  rw [D, P_eq_mul_V_tail _ (fun _ => he), V_const (n + 1) he, V_const n he, pow_succ]
  push_cast
  ring

theorem continuousOn_pricePath_deficiency {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    (limit n : ℕ) : ContinuousOn (fun p : ℝ × ℝ => D (pricePath a p.1 limit n p.2))
      {p : ℝ × ℝ | 1 ≤ p.1} := by
  apply ((contDiff_eval_mvPolynomial (dPolynomial n)).continuous.comp
    (continuous_pricePath a limit n)).continuousOn.congr
  exact fun p hp => (eval_dPolynomial _ (sorted_pricePath ha hp limit n p.2)).symm

theorem continuous_pricePath_deficiency {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e : ℝ} (he : 1 ≤ e) (limit n : ℕ) : Continuous (fun t => D (pricePath a e limit n t)) := by
  have hcont : Continuous (fun t : ℝ => (e, t)) := continuous_const.prodMk continuous_id
  have heq : (fun t => D (pricePath a e limit n t)) =
      fun t => eval (pricePath a e limit n t) (dPolynomial n) := by
    funext t
    exact (eval_dPolynomial _ (sorted_pricePath ha he limit n t)).symm
  rw [heq]
  exact (contDiff_eval_mvPolynomial (dPolynomial n)).continuous.comp
    ((continuous_pricePath a limit n).comp hcont)

theorem hasDerivAt_pricePath {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} {limit n : ℕ} (i : Fin n) (hi : i.val < limit) (hae : a i.val ≤ e)
    (ht : t ∈ Ioo (reductionBefore a e limit i.val) (reductionBefore a e limit (i.val + 1))) :
    HasDerivAt (pricePath a e limit n) (Pi.single i (-1 : ℝ)) t := by
  apply hasDerivAt_pi.2
  intro j
  rcases lt_trichotomy j.val i.val with hj | hj | hj
  · have hne : j ≠ i := fun he => hj.ne (congrArg Fin.val he)
    rw [Pi.single_eq_of_ne hne]
    apply (hasDerivAt_const t (a j.val)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simpa only [ite_eq_left hj] using
      pricePath_on_segment ha.1.monotone hi hae (Ioo_subset_Icc_self hs) j
  · have hj' : j = i := Fin.ext hj
    subst j
    rw [Pi.single_eq_same]
    have hd : HasDerivAt (fun s : ℝ => e + reductionBefore a e limit i.val - s) (-1) t := by
      simpa only [id_eq] using (hasDerivAt_id t).const_sub (e + reductionBefore a e limit i.val)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simpa only [lt_irrefl, ite_false, ite_true, id_eq] using
      pricePath_on_segment ha.1.monotone hi hae (Ioo_subset_Icc_self hs) i
  · have hne : j ≠ i := fun he => hj.ne' (congrArg Fin.val he)
    rw [Pi.single_eq_of_ne hne]
    apply (hasDerivAt_const t e).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simpa only [ite_eq_right (not_lt_of_ge hj.le), ite_eq_right hj.ne'] using
      pricePath_on_segment ha.1.monotone hi hae (Ioo_subset_Icc_self hs) j

theorem hasDerivAt_pricePath_deficiency {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} (he : 1 ≤ e) {limit n : ℕ} (i : Fin (n + 1)) (hi : i.val < limit)
    (hae : a i.val ≤ e)
    (ht : t ∈ Ioo (reductionBefore a e limit i.val) (reductionBefore a e limit (i.val + 1))) :
    HasDerivAt (fun s => D (pricePath a e limit (n + 1) s))
      (-Q (pricePath a e limit (n + 1) t)) t := by
  let w := pricePath a e limit (n + 1)
  have hsort : ∀ᶠ s in 𝓝 t, Sorted (w s) := .of_forall (sorted_pricePath ha he limit (n + 1))
  have h := hasDerivAt_D (hasDerivAt_pricePath ha i hi hae ht) hsort
  have hzero (k : Fin n) :
      (Nat.choose (n + 1) (k.val + 1) : ℝ) * Q (takeSuffix (w t) (Nat.sub_le (n + 1) (k.val + 1))) *
        D (takePrefix (w t) (Nat.succ_le_succ k.isLt.le)) *
        (partialSum (Pi.single i (-1 : ℝ)) (n + 1) - partialSum (Pi.single i (-1 : ℝ)) (k.val + 1)) = 0 := by
    by_cases hki : k.val + 1 ≤ i.val
    · have hp : takePrefix (w t) (Nat.succ_le_succ k.isLt.le) = fun j : Fin (k.val + 1) => a j.val := by
        funext j
        exact (pricePath_on_segment ha.1.monotone hi hae (Ioo_subset_Icc_self ht) _).trans
          (ite_eq_left (j.isLt.trans_le hki))
      have hD : D (fun j : Fin (k.val + 1) => a j.val) = 0 :=
        (ha.2 (k.val + 1)).2 _ (Nat.succ_pos _) le_rfl
      rw [hp, hD, mul_zero, zero_mul]
    · rw [partialSum_single, partialSum_single, ite_eq_left i.isLt,
        ite_eq_left (lt_of_not_ge hki), sub_self, mul_zero]
  have hsum : (∑ k : Fin n,
      (Nat.choose (n + 1) (k.val + 1) : ℝ) * Q (takeSuffix (w t) (Nat.sub_le (n + 1) (k.val + 1))) *
        D (takePrefix (w t) (Nat.succ_le_succ k.isLt.le)) *
        (partialSum (Pi.single i (-1 : ℝ)) (n + 1) - partialSum (Pi.single i (-1 : ℝ)) (k.val + 1))) = 0 :=
    Finset.sum_eq_zero fun k _ => hzero k
  change HasDerivAt (fun s => D (w s)) (_ + (∑ k : Fin n,
    (Nat.choose (n + 1) (k.val + 1) : ℝ) * Q (takeSuffix (w t) (Nat.sub_le (n + 1) (k.val + 1))) *
      D (takePrefix (w t) (Nat.succ_le_succ k.isLt.le)) *
      (partialSum (Pi.single i (-1 : ℝ)) (n + 1) - partialSum (Pi.single i (-1 : ℝ)) (k.val + 1)))) t at h
  rw [hsum, add_zero, partialSum_single, ite_eq_left i.isLt, neg_one_mul] at h
  exact h

theorem pricePath_nonconstant_on_segment {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} {limit n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) (hi : i.val < limit)
    (hae : a i.val ≤ e)
    (ht : t ∈ Ioc (reductionBefore a e limit i.val) (reductionBefore a e limit (i.val + 1))) :
    ∃ j k, pricePath a e limit (n + 1) t j < pricePath a e limit (n + 1) t k := by
  have hseg := pricePath_on_segment (n := n + 1) ha.1.monotone hi hae ⟨ht.1.le, ht.2⟩
  by_cases h : i.val = 0
  · let j : Fin (n + 1) := ⟨1, by omega⟩
    refine ⟨i, j, ?_⟩
    rw [hseg i, hseg j]
    have h0 := ht.1
    rw [h, reductionBefore_zero] at h0
    simp only [h, j, Nat.not_lt_zero, Nat.one_ne_zero, ite_false, ite_true, reductionBefore_zero]
    linarith only [h0]
  · have h₀ : (0 : Fin (n + 1)).val < i.val := Nat.pos_of_ne_zero h
    refine ⟨0, i, ?_⟩
    rw [hseg 0, hseg i, ite_eq_left h₀, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    have hia : a 0 < a i.val := ha.1 h₀
    have hgt := ht.2
    rw [reductionBefore_succ, entryReduction, ite_eq_left hi, max_eq_left (sub_nonneg.2 hae)] at hgt
    change a 0 < e + reductionBefore a e limit i.val - t
    linarith only [hia, hgt]

private theorem strictAntiOn_Icc_chain {f : ℝ → ℝ} {s : ℕ → ℝ} (hs : Monotone s)
    {l : ℕ} (h : ∀ i < l, StrictAntiOn f (Icc (s i) (s (i + 1)))) :
    StrictAntiOn f (Icc (s 0) (s l)) := by
  induction l with
  | zero =>
    intro x hx y hy hxy
    exact (not_lt_of_ge (hy.2.trans hx.1) hxy).elim
  | succ l ih =>
    rw [← Icc_union_Icc_eq_Icc (hs (Nat.zero_le l)) (hs (Nat.le_succ l))]
    exact (ih (fun i hi => h i (hi.trans (Nat.lt_succ_self l)))).union
      (h l (Nat.lt_succ_self l)) ⟨⟨hs (Nat.zero_le l), le_rfl⟩, fun _ h => h.2⟩
      ⟨⟨le_rfl, hs (Nat.le_succ l)⟩, fun _ h => h.1⟩

/-- Deficiency decreases strictly along the path, including across its breakpoints. -/
theorem strictAntiOn_pricePath_deficiency {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e : ℝ} (he : 1 ≤ e) {limit n : ℕ} (hln : limit ≤ n + 1) :
    StrictAntiOn (fun t => D (pricePath a e limit (n + 1) t))
      (Icc 0 (reductionBefore a e limit limit)) := by
  rw [← reductionBefore_zero a e limit]
  apply strictAntiOn_Icc_chain (reductionBefore_monotone a e limit)
  intro j hj
  let i : Fin (n + 1) := ⟨j, hj.trans_le hln⟩
  have haux (t : ℝ) (ht : t ∈ Ioo (reductionBefore a e limit j) (reductionBefore a e limit (j + 1))) :
      a j ≤ e := by
    have ht' := ht.1.trans ht.2
    rw [reductionBefore_succ, entryReduction, ite_eq_left hj] at ht'
    by_contra! h
    rw [max_eq_right (sub_nonpos.2 h.le), add_zero] at ht'
    exact lt_irrefl _ ht'
  apply strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t => -Q (pricePath a e limit (n + 1) t))
    (convex_Icc _ _) (continuous_pricePath_deficiency ha he limit (n + 1)).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_pricePath_deficiency ha he i hj (haux t ht) ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    apply neg_neg_of_pos
    have hs := sorted_pricePath ha he limit (n + 1) t
    cases n with
    | zero => rw [Q_one (hs.1 0)]; exact zero_lt_one
    | succ n =>
      exact Q_pos (Nat.succ_pos n) hs
        (pricePath_nonconstant_on_segment ha (Nat.succ_pos n) i hj (haux t ht) ⟨ht.1, ht.2.le⟩)

end

end SJA.Auction
