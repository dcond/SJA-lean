module

public import SJA.FirstVariation
public import SJA.Induction
import SJA.Deformation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

@[expose] public section

open MvPolynomial Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

/-- The dilation identities of Corollary 3.4(i). -/
theorem variation_dilation {n : ℕ} (a : Coordinates (n + 1)) (ha : Sorted a) :
    (n : ℝ) * P a = ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
      Q (takeSuffix a (Nat.sub_le (n + 1) (i.val + 1))) *
      P (takePrefix a (Nat.succ_le_succ i.isLt.le)) * (partialSum a (n + 1) - partialSum a (i.val + 1)) ∧
    ((n + 1 : ℕ) : ℝ) * V a - (n : ℝ) * P a = partialSum a (n + 1) * Q a +
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix a (Nat.sub_le (n + 1) (i.val + 1))) *
        D (takePrefix a (Nat.succ_le_succ i.isLt.le)) * (partialSum a (n + 1) - partialSum a (i.val + 1)) := by
  have hs : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s := Ioi_mem_nhds zero_lt_one
  have hsort : ∀ᶠ s in 𝓝 (1 : ℝ), Sorted (s • a) := hs.mono fun _ h => sorted_smul h.le ha
  have h := hasDerivAt_id (1 : ℝ)
  have hb : HasDerivAt (fun s : ℝ => s • a) a 1 := by simpa only [id_eq, one_smul] using h.smul_const a
  have hp := hasDerivAt_P hb hsort
  have hd := hasDerivAt_D hb hsort
  simp only [one_smul] at hp hd
  have hP : HasDerivAt (fun s : ℝ => P (s • a)) ((n : ℝ) * P a) 1 := by
    have hp' : HasDerivAt (fun s : ℝ => s^n * P a) ((n : ℝ) * P a) 1 := by
      simpa only [Pi.pow_apply, id_eq, one_pow, mul_one] using (h.pow n).mul_const (P a)
    exact hp'.congr_of_eventuallyEq (hs.mono fun s h => by simpa only [Nat.add_sub_cancel] using P_smul h.le ha)
  have hV : HasDerivAt (fun s : ℝ => V (s • a)) (((n + 1 : ℕ) : ℝ) * V a) 1 := by
    have hv' : HasDerivAt (fun s : ℝ => s^(n + 1) * V a) (((n + 1 : ℕ) : ℝ) * V a) 1 := by
      simpa only [Pi.pow_apply, id_eq, one_pow, mul_one] using (h.pow (n + 1)).mul_const (V a)
    exact hv'.congr_of_eventuallyEq (hs.mono fun s h => V_smul h.le ha)
  exact ⟨hP.unique hp, (hV.sub hP).unique hd⟩

theorem projection_eq_total_mul_Q_of_calibrated {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    P a = partialSum a (n + 1) * Q a := by
  have hfull : V a = P a := sub_eq_zero.1 (ha.2 (n + 1) (by omega) le_rfl)
  have hzero (i : Fin n) : D (takePrefix a (Nat.succ_le_succ i.isLt.le)) = 0 :=
    ha.2 (i.val + 1) (by omega) _
  have hd := (variation_dilation a ha.1).2
  simp only [hfull, hzero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Nat.cast_succ] at hd
  linarith only [hd]

private theorem entry_tailSumLinear {n : ℕ} (i : Fin n) (j : ℕ) :
    partialSum (Pi.single i (1 : ℝ)) n - partialSum (Pi.single i (1 : ℝ)) j = if j ≤ i.val then 1 else 0 :=
  (tailSumLinear_apply (Pi.single i (1 : ℝ)) j).symm.trans (tailSumLinear_single i 1 j)

private theorem hasDerivAt_changeEntry {n : ℕ} (a : Coordinates n) (j : Fin n) :
    HasDerivAt (fun s : ℝ => a + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
  simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add a)

/-- The volume polynomial's entry derivative, including at tied entries. -/
theorem hasDerivAt_vPolynomial_entry {n : ℕ} (a : Coordinates n) (ha : Sorted a) (j : Fin n) :
    HasDerivAt (fun s : ℝ => eval (a + s • Pi.single j (1 : ℝ)) (vPolynomial n))
      (∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) *
        V (takePrefix a i.isLt.le) * (if i.val ≤ j.val then 1 else 0)) 0 := by
  have hsort : Sorted (a + (0 : ℝ) • Pi.single j (1 : ℝ)) := by simpa only [zero_smul, add_zero] using ha
  simpa only [zero_smul, add_zero, entry_tailSumLinear] using
    hasDerivAt_vPolynomial (hasDerivAt_changeEntry a j) hsort

/-- The deficiency polynomial's entry derivative (3.6), including at tied entries. -/
theorem hasDerivAt_dPolynomial_entry {n : ℕ} (a : Coordinates (n + 1)) (ha : Sorted a) (j : Fin (n + 1)) :
    HasDerivAt (fun s : ℝ => eval (a + s • Pi.single j (1 : ℝ)) (dPolynomial (n + 1)))
      (Q a + ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix a (Nat.sub_le (n + 1) (i.val + 1))) *
        D (takePrefix a (Nat.succ_le_succ i.isLt.le)) * (if i.val + 1 ≤ j.val then 1 else 0)) 0 := by
  have hsort : Sorted (a + (0 : ℝ) • Pi.single j (1 : ℝ)) := by simpa only [zero_smul, add_zero] using ha
  have hd := hasDerivAt_dPolynomial (hasDerivAt_changeEntry a j) hsort
  simp only [entry_tailSumLinear] at hd
  simpa only [zero_smul, add_zero, partialSum_single, ite_eq_left j.isLt, one_mul] using hd

/-- The volume's entry derivative along a locally sorted perturbation. -/
theorem hasDerivAt_V_entry {n : ℕ} (a : Coordinates n) (j : Fin n)
    (hs : ∀ᶠ s in 𝓝 (0 : ℝ), Sorted (a + s • Pi.single j (1 : ℝ))) :
    HasDerivAt (fun s : ℝ => V (a + s • Pi.single j (1 : ℝ)))
      (∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) *
        V (takePrefix a i.isLt.le) * (if i.val ≤ j.val then 1 else 0)) 0 := by
  have ha : Sorted a := by simpa only [mem_ofPred_eq, zero_smul, add_zero] using mem_of_mem_nhds hs
  exact (hasDerivAt_vPolynomial_entry a ha j).congr_of_eventuallyEq
    (hs.mono fun s h => (eval_vPolynomial (a + s • Pi.single j 1) h).symm)

/-- The deficiency's entry derivative along a locally sorted perturbation. -/
theorem hasDerivAt_D_entry {n : ℕ} (a : Coordinates (n + 1)) (j : Fin (n + 1))
    (hs : ∀ᶠ s in 𝓝 (0 : ℝ), Sorted (a + s • Pi.single j (1 : ℝ))) :
    HasDerivAt (fun s : ℝ => D (a + s • Pi.single j (1 : ℝ))) (Q a +
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix a (Nat.sub_le (n + 1) (i.val + 1))) *
        D (takePrefix a (Nat.succ_le_succ i.isLt.le)) * (if i.val + 1 ≤ j.val then 1 else 0)) 0 := by
  have ha : Sorted a := by simpa only [mem_ofPred_eq, zero_smul, add_zero] using mem_of_mem_nhds hs
  exact (hasDerivAt_dPolynomial_entry a ha j).congr_of_eventuallyEq
    (hs.mono fun s h => (eval_dPolynomial (a + s • Pi.single j 1) h).symm)

theorem takePrefix_snoc {n j : ℕ} (a : Coordinates n) (c : ℝ) (hj : j ≤ n) :
    takePrefix (Fin.snoc a c) (hj.trans (Nat.le_succ n)) = takePrefix a hj := by
  funext i
  change @Fin.snoc n (fun _ => ℝ) a c (Fin.castLE hj i).castSucc = a (Fin.castLE hj i)
  rw [Fin.snoc_castSucc]

theorem sorted_snoc {n : ℕ} {a : Coordinates (n + 1)} (ha : Sorted a) {c : ℝ} (hc : a (Fin.last n) ≤ c) :
    Sorted (Fin.snoc a c) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (ha.1 (Fin.last n)).trans hc
    | cast i => simpa only [Fin.snoc_castSucc] using ha.1 i
  · intro i j hij
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact le_rfl
    · exact (not_le_of_gt (Fin.castSucc_lt_last _) hij).elim
    · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (ha.2 (Fin.le_last _)).trans hc
    · simpa only [Fin.snoc_castSucc] using ha.2 (Fin.castSucc_le_castSucc_iff.1 hij)

theorem continuous_snoc_parameter {n : ℕ} (a : Coordinates n) :
    Continuous (fun c : ℝ => @Fin.snoc n (fun _ => ℝ) a c) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using continuous_id'
  | cast j => simpa only [Fin.snoc_castSucc] using (continuous_const : Continuous (fun _ : ℝ => a j))

theorem hasDerivAt_append_D {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) {c : ℝ}
    (hc : a (Fin.last n) < c) : HasDerivAt (fun s => D (Fin.snoc a s)) (Q (Fin.snoc a c)) c := by
  let v := @Fin.snoc (n + 1) (fun _ => ℝ) 0 1
  have h : HasDerivAt (fun s : ℝ => Fin.snoc a s) v c := by
    apply hasDerivAt_pi.2
    intro i
    cases i using Fin.lastCases with
    | last => simpa [v] using hasDerivAt_id' c
    | cast j => simpa [v] using hasDerivAt_const c (a j)
  have hI : ∀ᶠ s in 𝓝 c, a (Fin.last n) < s := Ioi_mem_nhds hc
  have hs : ∀ᶠ s in 𝓝 c, Sorted (Fin.snoc a s) := hI.mono fun s hs => sorted_snoc ha.1 hs.le
  have hd := hasDerivAt_D h hs
  have hV : partialSum v (n + 2) = 1 := by
    rw [partialSum_top, Fin.sum_univ_castSucc]
    simp [v]
  have hD (i : Fin (n + 1)) : D (takePrefix (Fin.snoc a c) (Nat.succ_le_succ i.isLt.le)) = 0 := by
    have hi : i.val + 1 ≤ n + 1 := i.isLt
    rw [takePrefix_snoc a c hi]
    exact ha.2 _ (by omega) hi
  simpa only [hV, one_mul, hD, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] using hd

/-- Strict monotonicity of the appended deficiency on the closed ray in
Corollary 3.4(iv). -/
theorem strictMonoOn_append_D {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    StrictMonoOn (fun c : ℝ => D (Fin.snoc a c)) (Ici (a (Fin.last n))) := by
  have hs : MapsTo (fun c : ℝ => Fin.snoc a c) (Ici (a (Fin.last n))) {a | Sorted a} :=
    fun _ hc => sorted_snoc ha.1 hc
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact ((continuousOn_V_sorted (n + 2)).comp (continuous_snoc_parameter a).continuousOn hs).sub
      ((continuousOn_P_sorted (n + 2)).comp (continuous_snoc_parameter a).continuousOn hs)
  · rw [interior_Ici]
    intro c hc
    rw [(hasDerivAt_append_D ha hc).deriv]
    apply Q_pos (by omega) (sorted_snoc ha.1 hc.le)
    exact ⟨(Fin.last n).castSucc, Fin.last (n + 1), by
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (show a (Fin.last n) < c from hc)⟩

/-- Existence of a calibrated extension with the quantitative gap suffices
for Theorem 1.2, by the verified strict monotonicity. -/
theorem strictCorners_of_extension
    (hext : ∀ (n : ℕ) (a : Coordinates (n + 1)),
      a 0 = 1 → StrictMono a → Calibrated a →
        ∃ c : ℝ, a (Fin.last n) < c ∧ Calibrated (Fin.snoc a c) ∧
          gamma < c - a (Fin.last n)) : StrictCorners :=
  strictCorners_of_monotone_and_extension (fun _ _ _ _ ha => strictMonoOn_append_D ha) hext

end

end SJA
