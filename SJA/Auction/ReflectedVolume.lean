module

public import SJA.Auction.Reflection
import SJA.Sanity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open Filter MvPolynomial Set
open scoped BigOperators Topology

namespace SJA.Auction

noncomputable section

private theorem hasDerivAt_reflected_pricePath {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} {l n : ℕ} (i : Fin n) (hi : i.val < l) (hae : a i.val ≤ e)
    (ht : t ∈ Ioo (reductionBefore a e l i.val) (reductionBefore a e l (i.val + 1))) :
    HasDerivAt (fun s => reflectedList e (pricePath a e l n s)) (Pi.single i.rev (1 : ℝ)) t := by
  apply hasDerivAt_pi.2
  intro j
  have h := ((hasDerivAt_pi.1 (hasDerivAt_pricePath ha i hi hae ht)) j.rev).const_sub e
  by_cases hj : j = i.rev
  · subst j
    simpa only [reflectedList, Fin.rev_rev, Pi.single_eq_same, neg_neg] using h
  · have hj' : j.rev ≠ i := fun he => hj (Fin.rev_injective (he.trans (Fin.rev_rev i).symm))
    simpa only [reflectedList, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj', neg_zero] using h

private theorem continuous_reflected_volume {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e : ℝ} (he : 1 ≤ e) (l n : ℕ) :
    Continuous (fun t => V (reflectedList e (pricePath a e l n t))) := by
  have hsort (t : ℝ) : Sorted (reflectedList e (pricePath a e l n t)) :=
    sorted_reflectedList (sorted_pricePath ha he l n t) (pricePath_le_cap a e t l n)
  have heq : (fun t => V (reflectedList e (pricePath a e l n t))) =
      fun t => eval (reflectedList e (pricePath a e l n t)) (vPolynomial n) :=
    funext fun t => (eval_vPolynomial _ (hsort t)).symm
  have hp : Continuous (fun t : ℝ => pricePath a e l n t) :=
    (continuous_pricePath a l n).comp (continuous_const.prodMk continuous_id)
  have h : Continuous (fun b : Coordinates n => reflectedList e b) :=
    continuous_pi fun j => continuous_const.sub (continuous_apply j.rev)
  rw [heq]
  exact (contDiff_eval_mvPolynomial _).continuous.comp (h.comp hp)

private theorem hasDerivAt_reflected_volume {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} (he : 1 ≤ e) {l n : ℕ} (i : Fin (n + 1)) (hi : i.val < l) (hae : a i.val ≤ e)
    (ht : t ∈ Ioo (reductionBefore a e l i.val) (reductionBefore a e l (i.val + 1))) :
    HasDerivAt (fun s => V (reflectedList e (pricePath a e l (n + 1) s)))
      (Q (pricePath a e l (n + 1) t)) t := by
  let b (s : ℝ) := reflectedList e (pricePath a e l (n + 1) s)
  let p := i.rev
  let dir : Coordinates (n + 1) := Pi.single p 1
  have hsort (s : ℝ) : Sorted (b s) := sorted_reflectedList
    (sorted_pricePath ha he l (n + 1) s) (pricePath_le_cap a e s l (n + 1))
  let term (k : Fin (n + 1)) := (Nat.choose (n + 1) k.val : ℝ) *
    Q (takeSuffix (b t) (Nat.sub_le (n + 1) k.val)) * V (takePrefix (b t) k.isLt.le) *
    (partialSum dir (n + 1) - partialSum dir k.val)
  have hd : HasDerivAt (fun s => V (b s)) (∑ k, term k) t :=
    hasDerivAt_V (hasDerivAt_reflected_pricePath ha i hi hae ht) (.of_forall hsort)
  have htotal : partialSum dir (n + 1) = 1 := by
    simp only [dir, partialSum_single, ite_eq_left p.isLt]
  have hzero (k : Fin n) : term k.succ = 0 := by
    unfold term
    by_cases hk : k.succ.val ≤ p.val
    · have hz : takePrefix (b t) k.succ.isLt.le = (fun _ : Fin k.succ.val => (0 : ℝ)) := by
        funext j
        have hj : i.val < (Fin.castLE k.succ.isLt.le j).rev.val := by
          rw [Fin.val_rev, Fin.val_castLE]
          have hp : p.val = n + 1 - (i.val + 1) := Fin.val_rev i
          have hj := j.isLt
          have hi := i.isLt
          omega
        change e - pricePath a e l (n + 1) t (Fin.castLE _ j).rev = 0
        rw [pricePath_on_segment ha.1.monotone hi hae (Ioo_subset_Icc_self ht),
          ite_eq_right (not_lt_of_ge hj.le), ite_eq_right hj.ne', sub_self]
      rw [hz, V_const _ le_rfl, Fin.val_succ, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul]
    · rw [htotal, show partialSum dir k.succ.val = 1 from by
        simp only [dir, partialSum_single, ite_eq_left (lt_of_not_ge hk)], sub_self, mul_zero]
  have hsuf : takeSuffix (b t) (Nat.sub_le (n + 1) (0 : ℕ)) = b t := by
    funext j
    apply congrArg (b t)
    apply Fin.ext
    simp
  have hterm : term 0 = Q (b t) := by
    simp only [term, Fin.val_zero, hsuf, Nat.choose_zero_right, Nat.cast_one, one_mul,
      V_zero, mul_one, htotal, partialSum_zero, sub_zero]
  rw [Fin.sum_univ_succ, hterm, Finset.sum_eq_zero (fun k _ => hzero k), add_zero] at hd
  have hQ : Q (b t) = Q (pricePath a e l (n + 1) t) :=
    Q_reflectedList (sorted_pricePath ha he l (n + 1) t) (pricePath_le_cap a e t l (n + 1))
  rwa [hQ] at hd

/-- The sum of reflected volume and the original deficiency is constant
along the price path. -/
theorem reflected_volume_add_deficiency {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e t : ℝ} (he : 1 ≤ e) {l n : ℕ} (hln : l ≤ n + 1)
    (ht : t ∈ Icc 0 (reductionBefore a e l l)) :
    V (reflectedList e (pricePath a e l (n + 1) t)) + D (pricePath a e l (n + 1) t) =
      e ^ n * (e - (n + 1 : ℕ)) := by
  let H (s : ℝ) := V (reflectedList e (pricePath a e l (n + 1) s)) + D (pricePath a e l (n + 1) s)
  let B := reductionBefore a e l
  have hcont : Continuous H := (continuous_reflected_volume ha he l (n + 1)).add
    (continuous_pricePath_deficiency ha he l (n + 1))
  have hmon : Monotone B := reductionBefore_monotone a e l
  have hsegment (k : ℕ) (hk : k < l) (s : ℝ) (hs : s ∈ Icc (B k) (B (k + 1))) : H s = H (B k) := by
    let i : Fin (n + 1) := ⟨k, hk.trans_le hln⟩
    have hd (x : ℝ) (hx : x ∈ interior (Icc (B k) (B (k + 1)))) :
        HasDerivWithinAt H 0 (interior (Icc (B k) (B (k + 1)))) x := by
      rw [interior_Icc] at hx
      have hlt := hx.1.trans hx.2
      change reductionBefore a e l k < reductionBefore a e l (k + 1) at hlt
      rw [reductionBefore_succ, entryReduction, ite_eq_left hk] at hlt
      have hae : a k ≤ e := by
        by_contra! h
        rw [max_eq_right (sub_nonpos.2 h.le), add_zero] at hlt
        exact lt_irrefl _ hlt
      have h := (hasDerivAt_reflected_volume ha he i hk hae hx).add
        (hasDerivAt_pricePath_deficiency ha he i hk hae hx)
      rw [add_neg_cancel] at h
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).hasDerivWithinAt
    have hfMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (B k) (B (k + 1)))
      hcont.continuousOn hd (fun _ _ => le_rfl)
    have hfAnti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (B k) (B (k + 1)))
      hcont.continuousOn hd (fun _ _ => le_rfl)
    have hb : B k ∈ Icc (B k) (B (k + 1)) := ⟨le_rfl, hmon (Nat.le_succ k)⟩
    exact le_antisymm (hfAnti hb hs hs.1) (hfMono hb hs hs.1)
  have hchain (k : ℕ) (hk : k ≤ l) (s : ℝ) (hs : s ∈ Icc 0 (B k)) : H s = H 0 := by
    induction k generalizing s with
    | zero =>
      have hB : B 0 = 0 := reductionBefore_zero a e l
      have heq : s = 0 := le_antisymm (hs.2.trans_eq hB) hs.1
      rw [heq]
    | succ k ih =>
      by_cases hle : s ≤ B k
      · exact ih (Nat.le_of_succ_le hk) s ⟨hs.1, hle⟩
      · have h₀ : 0 ≤ B k := (reductionBefore_zero a e l).symm.trans_le (hmon (Nat.zero_le k))
        exact (hsegment k hk s ⟨le_of_not_ge hle, hs.2⟩).trans
          (ih (Nat.le_of_succ_le hk) (B k) ⟨h₀, le_rfl⟩)
  have h := hchain l le_rfl t ht
  change H t = _
  rw [h]
  dsimp only [H]
  rw [pricePath_at_zero, show reflectedList e (fun _ : Fin (n + 1) => e) = fun _ => 0 from by
    funext i; simp [reflectedList], V_const _ le_rfl, zero_pow (Nat.succ_ne_zero _), zero_add,
    D_const _ (zero_le_one.trans he)]

end

end SJA.Auction
