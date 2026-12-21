module

public import SJA.Auction.JointCharges
public import SJA.VariationCorollaries
import SJA.OrderedDeformation
import SJA.Sanity
import SJA.SimplexComparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MvPolynomial Set
open scoped BigOperators Topology

namespace SJA.Auction

noncomputable section

theorem Q_nonneg {n : ℕ} (a : Coordinates n) : 0 ≤ Q a := by
  cases n with
  | zero => simp [Q]
  | succ n => exact ENNReal.toReal_nonneg

theorem Q_pos_of_strictMono {n : ℕ} {a : Coordinates n} (hn : 0 < n)
    (ha : Sorted a) (hstrict : StrictMono a) : 0 < Q a := by
  rcases n with _ | _ | n
  · omega
  · rw [Q_one (ha.1 0)]
    exact zero_lt_one
  · exact Q_pos (Nat.succ_pos n) ha ⟨0, Fin.last (n + 1), hstrict (by
      change 0 < n + 1
      omega)⟩

theorem feasible_first_ge_one {n : ℕ} {a : Coordinates (n + 1)} (ha : Feasible a) : 1 ≤ a 0 := by
  have h := sub_nonneg.2 (ha.2 1 Nat.one_pos (by omega))
  change 0 ≤ D (takePrefix a (Nat.succ_le_succ (Nat.zero_le n))) at h
  rw [D_one _ (ha.1.1 0), sub_nonneg] at h
  exact h

/-- Feasible lists of a fixed length form a convex set. -/
theorem feasible_lists_convex (n : ℕ) : Convex ℝ {a : Coordinates n | Feasible a} := by
  cases n with
  | zero =>
    have he : {a : Coordinates 0 | Feasible a} = univ := by
      ext a
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun k hk hkn => by omega⟩
    rw [he]
    exact convex_univ
  | succ n =>
    intro a ha b hb u v hu hv huv
    exact feasible_mix ha hb (zero_lt_one.trans_le (feasible_first_ge_one ha))
      (zero_lt_one.trans_le (feasible_first_ge_one hb)) hu hv huv

private theorem hasDerivAt_affineList {n : ℕ} (a z : Coordinates n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • z) z t := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const z).const_add a

private theorem left_slope_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (h : ∀ t ∈ Icc (0 : ℝ) 1, f 0 ≤ f t) : 0 ≤ d := by
  have hm : IsLocalMinOn f (Icc (0 : ℝ) 1) 0 :=
    Filter.Eventually.mono self_mem_nhdsWithin h
  have hdir : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 by rw [segment_eq_Icc zero_le_one])
  simpa using hm.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt hdir

private theorem right_slope_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, f 1 ≤ f t) : d ≤ 0 := by
  have hm : IsLocalMinOn f (Icc (0 : ℝ) 1) 1 :=
    Filter.Eventually.mono self_mem_nhdsWithin h
  have hdir : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 := by
    simpa only [zero_sub] using sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ (1 : ℝ) 0 ⊆ Icc 0 1 by rw [segment_symm, segment_eq_Icc zero_le_one])
  have hneg := hm.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt hdir
  simpa using hneg

private theorem exists_pos_of_left_slope_pos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hd₀ : 0 < d) : ∃ t ∈ Ioo (0 : ℝ) 1, f 0 < f t := by
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (f t - f 0) := by
    simpa only [zero_add, smul_eq_mul] using hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd₀)
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht₀ ht₁
    exact ⟨ht₀, ht₁⟩
  obtain ⟨t, ht, h⟩ := (hb.and ha).exists
  exact ⟨t, ht, sub_pos.1 (pos_of_mul_pos_right h (inv_nonneg.2 ht.1.le))⟩

theorem hasDerivAt_calibrated_prefix {n k : ℕ} {a z : Coordinates n}
    (ha : Calibrated a) (hk : k + 1 ≤ n) :
    HasDerivAt (fun t : ℝ => eval (takePrefix (a + t • z) hk) (dPolynomial (k + 1)))
      (partialSum z (k + 1) * Q (takePrefix a hk)) 0 := by
  have hsort : Sorted (takePrefix (a + (0 : ℝ) • z) hk) := by
    simpa only [zero_smul, add_zero] using sorted_takePrefix ha.1 hk
  have h := hasDerivAt_dPolynomial
    (hasDerivAt_affineList (takePrefix a hk) (takePrefix z hk) 0) hsort
  have hz (i : Fin k) : D (takePrefix (takePrefix a hk) (Nat.succ_le_succ i.isLt.le)) = 0 := by
    rw [takePrefix_takePrefix]
    exact ha.2 (i.val + 1) (Nat.succ_pos _) _
  simpa only [zero_smul, add_zero, hz, mul_zero, zero_mul, Finset.sum_const_zero,
    partialSum_takePrefix z hk le_rfl, takePrefix_add_smul] using h

/-- A feasible zero with a common positive entry derivative is the calibrated list.
The derivative condition is expressed on arbitrary directions. -/
theorem eq_calibrated_of_stationary {n : ℕ} {a c : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictMono a) (hc : Feasible c) (hc₀ : 0 < c 0)
    (hzero : D c = 0) {q : ℝ} (hq : 0 < q)
    (hstationary : ∀ z : Coordinates (n + 1),
      HasDerivAt (fun t : ℝ => eval (c + t • z) (dPolynomial (n + 1)))
        (partialSum z (n + 1) * q) 0) : c = a := by
  let z := c - a
  let w (t : ℝ) := a + t • z
  have hw (t : ℝ) : w t = (1 - t) • a + t • c := by
    funext i
    change a i + t * (c i - a i) = (1 - t) * a i + t * c i
    ring
  have hw₀ : w 0 = a := by simp [w]
  have hw₁ : w 1 = c := by simp [hw]
  have hfeas (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Feasible (w t) := by
    rw [hw]
    exact feasible_mix ha.feasible hc (by rw [ha.first_eq_one]; exact zero_lt_one) hc₀
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  have hstrict (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : StrictMono (w t) := by
    intro i j hij
    rw [hw]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ha' hij) (sub_pos.2 ht.2))
      (mul_le_mul_of_nonneg_left (hc.1.2 hij.le) ht.1.le)
  let f (t : ℝ) := eval (w t) (dPolynomial (n + 1))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf₀ : f 0 = 0 := by
    dsimp only [f]
    rw [hw₀, eval_dPolynomial _ ha.1]
    exact ha.2 (n + 1) (Nat.succ_pos n) le_rfl
  have hf₁ : f 1 = 0 := by
    dsimp only [f]
    rwa [hw₁, eval_dPolynomial _ hc.1]
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ f t := by
    rw [show f t = D (w t) from eval_dPolynomial _ (hfeas t ht).1]
    exact sub_nonneg.2 ((hfeas t ht).2 (n + 1) (Nat.succ_pos n) le_rfl)
  have hpre (k : ℕ) (hk : k + 1 ≤ n + 1) : 0 ≤ partialSum z (k + 1) := by
    let fp (t : ℝ) := eval (takePrefix (w t) hk) (dPolynomial (k + 1))
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ fp t := by
      rw [show fp t = D (takePrefix (w t) hk) from eval_dPolynomial _ (sorted_takePrefix (hfeas t ht).1 hk)]
      exact sub_nonneg.2 ((hfeas t ht).2 (k + 1) (Nat.succ_pos k) hk)
    have hp₀ : fp 0 = 0 := by
      dsimp only [fp]
      rw [hw₀, eval_dPolynomial _ (sorted_takePrefix ha.1 hk)]
      exact ha.2 (k + 1) (Nat.succ_pos k) hk
    have hdp : HasDerivAt fp (partialSum z (k + 1) * Q (takePrefix a hk)) 0 :=
      hasDerivAt_calibrated_prefix ha hk
    have hQ := Q_pos_of_strictMono (Nat.succ_pos k) (sorted_takePrefix ha.1 hk)
      (ha'.comp (Fin.strictMono_castLE hk))
    exact nonneg_of_mul_nonneg_left (left_slope_nonneg hdp (fun t ht => by rw [hp₀]; exact hp t ht)) hQ
  have hstation := (hstationary z).comp_of_eq (1 : ℝ)
    ((hasDerivAt_id (1 : ℝ)).sub_const 1) (by simp)
  have hd₁ : HasDerivAt f (partialSum z (n + 1) * q) 1 := by
    have he : (fun s : ℝ => eval (c + (s - 1) • z) (dPolynomial (n + 1))) = f := by
      funext s
      apply congrArg (fun b => eval b (dPolynomial (n + 1)))
      funext i
      change c i + (s - 1) * (c i - a i) = a i + s * (c i - a i)
      ring
    rw [← he]
    simpa only [id_eq, sub_self, Function.comp_def, mul_one] using hstation
  have htot : partialSum z (n + 1) = 0 := by
    apply le_antisymm _ (hpre n le_rfl)
    exact nonpos_of_mul_nonpos_left (right_slope_nonpos hd₁ (fun t ht => by rw [hf₁]; exact hf t ht)) hq
  let term (t : ℝ) (i : Fin n) := (Nat.choose (n + 1) (i.val + 1) : ℝ) *
    Q (takeSuffix (w t) (Nat.sub_le (n + 1) (i.val + 1))) *
    D (takePrefix (w t) (Nat.succ_le_succ i.isLt.le)) * partialSum z (i.val + 1)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (-(∑ i, term t i)) t := by
    have hh := hasDerivAt_dPolynomial (hasDerivAt_affineList a z t) (hfeas t ht).1
    rw [← Finset.sum_neg_distrib]
    convert hh using 1
    rw [htot, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [term]
    ring
  have hterm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin n) : 0 ≤ term t i := by
    unfold term
    apply mul_nonneg _ (hpre i.val (Nat.succ_le_succ i.isLt.le))
    apply mul_nonneg _ (sub_nonneg.2 ((hfeas t ht).2 (i.val + 1) (Nat.succ_pos _) _))
    exact mul_nonneg (Nat.cast_nonneg _) (Q_nonneg _)
  have hanti : AntitoneOn f (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(∑ i, term t i)) (convex_Icc 0 1)
    · exact (((contDiff_eval_mvPolynomial _).continuous).comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    · exact fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => neg_nonpos.2 (Finset.sum_nonneg fun i _ => hterm t (interior_subset ht) i)
  have hfzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t = 0 :=
    le_antisymm ((hanti h0 ht ht.1).trans_eq hf₀) (hf t ht)
  have hsum (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (∑ i, term t i) = 0 := by
    have he : f =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hfzero s (Ioo_subset_Icc_self hs)
    have hd := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
    have hu := (hderiv t (Ioo_subset_Icc_self ht)).unique hd
    exact neg_eq_zero.1 hu
  have hpzero (i : Fin n) : partialSum z (i.val + 1) = 0 := by
    by_contra! hne
    have hpos := lt_of_le_of_ne (hpre i.val (Nat.succ_le_succ i.isLt.le)) hne.symm
    let hk := Nat.succ_le_succ i.isLt.le
    let fp (t : ℝ) := eval (takePrefix (w t) hk) (dPolynomial (i.val + 1))
    have hp₀ : fp 0 = 0 := by
      dsimp only [fp]
      rw [hw₀, eval_dPolynomial _ (sorted_takePrefix ha.1 hk)]
      exact ha.2 (i.val + 1) (Nat.succ_pos _) hk
    have hQ := Q_pos_of_strictMono (Nat.succ_pos i.val) (sorted_takePrefix ha.1 hk)
      (ha'.comp (Fin.strictMono_castLE hk))
    obtain ⟨t, ht, hp⟩ := exists_pos_of_left_slope_pos
      (show HasDerivAt fp _ 0 from hasDerivAt_calibrated_prefix ha hk) (mul_pos hpos hQ)
    have hD : 0 < D (takePrefix (w t) hk) := by
      rw [hp₀, show fp t = D (takePrefix (w t) hk) from
        eval_dPolynomial _ (sorted_takePrefix (hfeas t (Ioo_subset_Icc_self ht)).1 hk)] at hp
      exact hp
    let hl := Nat.sub_le (n + 1) (i.val + 1)
    have hQ' : 0 < Q (takeSuffix (w t) hl) := by
      apply Q_pos_of_strictMono (by have := i.isLt; omega)
        (sorted_takeSuffix (hfeas t (Ioo_subset_Icc_self ht)).1 hl)
      intro j k hjk
      apply hstrict t ht
      change n + 1 - (n + 1 - (i.val + 1)) + j.val < n + 1 - (n + 1 - (i.val + 1)) + k.val
      exact Nat.add_lt_add_left hjk _
    have hchoose : (0 : ℝ) < Nat.choose (n + 1) (i.val + 1) := Nat.cast_pos.2 (Nat.choose_pos hk)
    have htpos : 0 < term t i := mul_pos (mul_pos (mul_pos hchoose hQ') hD) hpos
    have hle := Finset.single_le_sum (fun j _ => hterm t (Ioo_subset_Icc_self ht) j)
      (Finset.mem_univ i)
    exact htpos.not_ge (hle.trans_eq (hsum t ht))
  have hall (k : ℕ) (hk : k ≤ n + 1) : partialSum z k = 0 := by
    cases k with
    | zero => exact partialSum_zero z
    | succ k =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hl
      · exact htot
      · exact hpzero ⟨k, hl⟩
  funext i
  have he := partialSum_add_entry z i
  rw [hall _ i.isLt.le, hall _ i.isLt] at he
  simpa only [zero_add, z, Pi.sub_apply, eq_comm, sub_eq_zero] using he

/-- Two adjacent deficiencies cannot vanish on a feasible list that agrees
with the calibrated prefix before one entry and then ends in a repeated value. -/
theorem repeated_tail_zero_impossible {n k : ℕ} {a c : Coordinates (n + 1)} {e : ℝ}
    (ha : Calibrated a) (ha' : StrictMono a) (hc : Feasible c)
    (hk : k + 1 < n)
    (hprefix : ∀ j : Fin (n + 1), j.val < k → c j = a j)
    (hlow : c ⟨k, by omega⟩ < e)
    (htail : ∀ j : Fin (n + 1), k < j.val → c j = e)
    (hpenult : D (takePrefix c (Nat.le_succ n)) = 0) : D c ≠ 0 := by
  intro hzero
  have hQ : 0 < Q c := by
    apply Q_pos (by omega : 0 < n) hc.1
    refine ⟨⟨k, by omega⟩, Fin.last n, ?_⟩
    rw [htail (Fin.last n) (by simpa using (show k < n by omega))]
    exact hlow
  have hterms (i : Fin n) : Q (takeSuffix c (Nat.sub_le (n + 1) (i.val + 1))) *
      D (takePrefix c (Nat.succ_le_succ i.isLt.le)) = 0 := by
    by_cases hi : i.val + 1 ≤ k
    · have he : takePrefix c (Nat.succ_le_succ i.isLt.le) =
          takePrefix a (Nat.succ_le_succ i.isLt.le) := by
        funext j
        exact hprefix _ (j.isLt.trans_le hi)
      rw [he, ha.2 (i.val + 1) (Nat.succ_pos _) _, mul_zero]
    · rcases eq_or_lt_of_le (show i.val + 1 ≤ n by omega) with he | he
      · have hp (l : ℕ) (hl : l ≤ n + 1) (hle : l = n) : D (takePrefix c hl) = 0 := by
          subst l
          exact hpenult
        rw [hp _ _ he, mul_zero]
      · let l := n + 1 - (i.val + 1)
        have hl : 2 ≤ l := by dsimp [l]; omega
        have hcst : takeSuffix c (Nat.sub_le (n + 1) (i.val + 1)) = (fun _ : Fin l => e) := by
          funext j
          apply htail
          change k < n + 1 - l + j.val
          dsimp [l]
          omega
        have he₀ : 0 ≤ e := (htail (Fin.last n) (by simpa using (show k < n by omega))) ▸ hc.1.1 _
        have hqconst (j : ℕ) (hj : 2 ≤ j) : Q (fun _ : Fin j => e) = 0 := by
          cases j with
          | zero => omega
          | succ j => exact Q_const (by omega) e he₀
        rw [hcst, hqconst l hl, zero_mul]
  have hstation (z : Coordinates (n + 1)) :
      HasDerivAt (fun t : ℝ => eval (c + t • z) (dPolynomial (n + 1)))
        (partialSum z (n + 1) * Q c) 0 := by
    have hs : Sorted (c + (0 : ℝ) • z) := by simpa only [zero_smul, add_zero] using hc.1
    have h := hasDerivAt_dPolynomial (hasDerivAt_affineList c z 0) hs
    simpa only [zero_smul, add_zero, mul_assoc, hterms, zero_mul, mul_zero, Finset.sum_const_zero] using h
  have he := eq_calibrated_of_stationary ha ha' hc
    (zero_lt_one.trans_le (feasible_first_ge_one hc)) hzero hQ hstation
  have hlt : (⟨k + 1, by omega⟩ : Fin (n + 1)) < Fin.last n := hk
  have hne := ha' hlt
  rw [← he, htail _ (by change k < k + 1; omega),
    htail _ (by change k < n; omega)] at hne
  exact lt_irrefl _ hne

end

end SJA.Auction
