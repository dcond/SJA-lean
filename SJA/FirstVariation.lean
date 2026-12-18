module

public import SJA.CapDirections
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

@[expose] public section

open MvPolynomial Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

theorem contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ⊤ (fun a : σ → ℝ => eval a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : σ → ℝ => r))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X] using hp.mul (contDiff_apply ℝ (fun _ : σ => ℝ) i)

theorem sorted_mem_closure_strictlySorted {n : ℕ} {a : Coordinates n} (ha : Sorted a) :
    a ∈ closure {b : Coordinates n | StrictlySorted b} := by
  let r : Coordinates n := fun i => (i.val : ℝ) + 1
  let f (t : ℝ) := a + t • r
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hsub : f '' Ioi (0 : ℝ) ⊆ {b : Coordinates n | StrictlySorted b} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · exact add_pos_of_nonneg_of_pos (ha.1 i) (mul_pos ht (by unfold r; positivity))
    · have hr : r i < r j := by
        unfold r
        have hij' : i.val < j.val := hij
        have h : (i.val : ℝ) < j.val := by exact_mod_cast hij'
        linarith only [h]
      exact add_lt_add_of_le_of_lt (ha.2 hij.le) (mul_lt_mul_of_pos_left hr ht)
  have h₀ : a ∈ f '' closure (Ioi (0 : ℝ)) := by
    refine ⟨0, ?_, by simp [f]⟩
    rw [closure_Ioi]
    exact le_rfl
  exact closure_mono hsub (image_closure_subset_closure_image hf h₀)

private theorem fderiv_vPolynomial_capDirection_strict {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a)
    (i : Fin n) : fderiv ℝ (fun b : Coordinates n => eval b (vPolynomial n)) a (capDirection i) =
      (Nat.choose n i.val : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) * V (takePrefix a i.isLt.le) := by
  let f (b : Coordinates n) := eval b (vPolynomial n)
  let b := moveCap a i
  let t := tailSumLinear i.val a
  have hf : Differentiable ℝ f := (contDiff_eval_mvPolynomial (vPolynomial n)).differentiable (by simp)
  have h := (hf a).hasFDerivAt.comp_hasDerivAt_of_eq t (hasDerivAt_moveCap a i t) (moveCap_at_base a i).symm
  have hV := hasDerivAt_V_moveCap ha i
  rw [Nat.choose_symm i.isLt.le] at hV
  have hOpen : IsOpen (b ⁻¹' {x | StrictlySorted x}) := (isOpen_strictlySorted n).preimage (continuous_moveCap a i)
  have ht : t ∈ b ⁻¹' {x | StrictlySorted x} := by
    change StrictlySorted (moveCap a i (tailSumLinear i.val a))
    rwa [moveCap_at_base]
  have he : (f ∘ b) =ᶠ[𝓝 t] fun s => V (b s) := by
    filter_upwards [hOpen.mem_nhds ht] with s hs
    exact eval_vPolynomial _ (StrictlySorted.sorted hs)
  exact h.unique (hV.congr_of_eventuallyEq he)

/-- The derivative of the polynomial extension in each cap direction,
including sorted lists with ties. -/
theorem fderiv_vPolynomial_capDirection {n : ℕ} {a : Coordinates n} (ha : Sorted a) (i : Fin n) :
    fderiv ℝ (fun b : Coordinates n => eval b (vPolynomial n)) a (capDirection i) =
      (Nat.choose n i.val : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) * V (takePrefix a i.isLt.le) := by
  let f (b : Coordinates n) := eval b (vPolynomial n)
  let D (b : Coordinates n) := fderiv ℝ f b (capDirection i)
  let hS := Nat.sub_le n i.val
  let hP := i.isLt.le
  let G (b : Coordinates n) := (Nat.choose n i.val : ℝ) * eval (takeSuffix b hS) (qPolynomial (n - i.val)) *
    eval (takePrefix b hP) (vPolynomial i.val)
  have hD : Continuous D := ((contDiff_eval_mvPolynomial (vPolynomial n)).continuous_fderiv
    (by simp)).clm_apply continuous_const
  have hsort : Continuous (fun b : Coordinates n => takeSuffix b hS) :=
    continuous_pi fun j => continuous_apply (suffixIndex hS j)
  have hp : Continuous (fun b : Coordinates n => takePrefix b hP) :=
    continuous_pi fun j => continuous_apply (Fin.castLE hP j)
  have hG : Continuous G := (continuous_const.mul ((MvPolynomial.continuous_eval _).comp hsort)).mul
    ((MvPolynomial.continuous_eval _).comp hp)
  have hsub : {b : Coordinates n | StrictlySorted b} ⊆ {b | D b = G b} := by
    intro b hb
    change D b = G b
    unfold D G f
    rw [eval_qPolynomial _ (sorted_takeSuffix (StrictlySorted.sorted hb) hS),
      eval_vPolynomial _ (sorted_takePrefix (StrictlySorted.sorted hb) hP)]
    exact fderiv_vPolynomial_capDirection_strict hb i
  have he := (isClosed_eq hD hG).closure_subset (closure_mono hsub (sorted_mem_closure_strictlySorted ha))
  change D a = G a at he
  unfold D G f at he
  rwa [eval_qPolynomial _ (sorted_takeSuffix ha hS), eval_vPolynomial _ (sorted_takePrefix ha hP)] at he

/-- The volume polynomial has the first derivative in (3.3) at any sorted list. -/
theorem hasDerivAt_vPolynomial {n : ℕ} {a : ℝ → Coordinates n} {t : ℝ} {u : Coordinates n}
    (ha : HasDerivAt a u t) (hsort : Sorted (a t)) :
    HasDerivAt (fun s => eval (a s) (vPolynomial n))
      (∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix (a t) (Nat.sub_le n i.val)) *
        V (takePrefix (a t) i.isLt.le) * (partialSum u n - partialSum u i.val)) t := by
  let f (b : Coordinates n) := eval b (vPolynomial n)
  have h := (((contDiff_eval_mvPolynomial (vPolynomial n)).differentiable
    (by simp)) (a t)).hasFDerivAt.comp_hasDerivAt t ha
  have he : fderiv ℝ f (a t) u =
      ∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix (a t) (Nat.sub_le n i.val)) *
        V (takePrefix (a t) i.isLt.le) * (partialSum u n - partialSum u i.val) := by
    calc
      _ = fderiv ℝ f (a t) (∑ i : Fin n, tailSumLinear i.val u • capDirection i) := by rw [sum_capDirections]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, tailSumLinear_apply]
        unfold f
        rw [fderiv_vPolynomial_capDirection hsort i]
        rw [smul_eq_mul, mul_comm]
  change HasDerivAt (f ∘ a) (fderiv ℝ f (a t) u) t at h
  rw [he] at h
  exact h

/-- The first volume identity in (3.3) along a differentiable family of
lists sorted in a neighborhood of the tested parameter. -/
theorem hasDerivAt_V {n : ℕ} {a : ℝ → Coordinates n} {t : ℝ} {u : Coordinates n}
    (ha : HasDerivAt a u t) (hs : ∀ᶠ s in 𝓝 t, Sorted (a s)) :
    HasDerivAt (fun s => V (a s))
      (∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix (a t) (Nat.sub_le n i.val)) *
        V (takePrefix (a t) i.isLt.le) * (partialSum u n - partialSum u i.val)) t :=
  (hasDerivAt_vPolynomial ha (mem_of_mem_nhds hs)).congr_of_eventuallyEq
    (hs.mono fun s hs => (eval_vPolynomial (a s) hs).symm)

private theorem Q_takeSuffix_tail {n j : ℕ} (a : Coordinates (n + 1)) (hj : j ≤ n) :
    Q (takeSuffix (fun i : Fin n => a i.succ) (Nat.sub_le n j)) =
      Q (takeSuffix a (Nat.sub_le (n + 1) (j + 1))) := by
  have he : n + 1 - (j + 1) = n - j := by omega
  have hn : n - j ≤ n + 1 := by omega
  rw [takeSuffix_Q_eq a he (Nat.sub_le (n + 1) (j + 1)) hn]
  apply congrArg Q
  ext i
  apply congrArg a
  apply Fin.ext
  change n - (n - j) + i.val + 1 = n + 1 - (n - j) + i.val
  omega

private theorem choose_tail (n : ℕ) (i : Fin n) :
    (Nat.choose (n + 1) (i.val + 1) : ℝ) * ((i.val + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n i.val : ℝ) := by
  have h := Nat.choose_mul_succ_eq n (n - i.val)
  have he : n + 1 - (n - i.val) = i.val + 1 := by have := i.isLt; omega
  have he' : n + 1 - (i.val + 1) = n - i.val := by omega
  have hc := Nat.choose_symm (n := n + 1) (Nat.succ_le_succ i.isLt.le)
  rw [he'] at hc
  rw [Nat.choose_symm i.isLt.le, he, hc, Nat.mul_comm (Nat.choose n i.val)] at h
  exact_mod_cast h.symm

/-- The projection-sum polynomial has the second derivative in (3.3) at
any sorted list. Index `i` denotes a prefix of length `i.val + 1`. -/
theorem hasDerivAt_pPolynomial {n : ℕ} {a : ℝ → Coordinates (n + 1)} {t : ℝ} {u : Coordinates (n + 1)}
    (ha : HasDerivAt a u t) (hsort : Sorted (a t)) :
    HasDerivAt (fun s => eval (a s) (pPolynomial (n + 1)))
      (∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
        P (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) *
        (partialSum u (n + 1) - partialSum u (i.val + 1))) t := by
  let b (s : ℝ) (i : Fin n) := a s i.succ
  let v (i : Fin n) := u i.succ
  have hb : HasDerivAt b v t := hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 ha i.succ
  have hsb : Sorted (b t) := ⟨fun i => hsort.1 i.succ, hsort.2.comp Fin.strictMono_succ.monotone⟩
  have h := (hasDerivAt_vPolynomial hb hsb).const_mul ((n + 1 : ℕ) : ℝ)
  have hcoef : ((n + 1 : ℕ) : ℝ) *
      (∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix (b t) (Nat.sub_le n i.val)) *
        V (takePrefix (b t) i.isLt.le) * (partialSum v n - partialSum v i.val)) =
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
        P (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) *
        (partialSum u (n + 1) - partialSum u (i.val + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hQ : Q (takeSuffix (b t) (Nat.sub_le n i.val)) =
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) := Q_takeSuffix_tail (a t) i.isLt.le
    have hP : P (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) =
        ((i.val + 1 : ℕ) : ℝ) * V (takePrefix (b t) i.isLt.le) := by
      have hinner : (fun j : Fin i.val => takePrefix (a t) (Nat.succ_le_succ i.isLt.le) j.succ) =
          takePrefix (b t) i.isLt.le := by
        funext j
        unfold takePrefix b
        apply congrArg (a t)
        apply Fin.ext
        rfl
      simpa only [Nat.cast_succ, hinner] using
        P_eq_mul_V_tail (takePrefix (a t) (Nat.succ_le_succ i.isLt.le))
          (sorted_takePrefix hsort (Nat.succ_le_succ i.isLt.le)).1
    have hU : partialSum v n - partialSum v i.val = partialSum u (n + 1) - partialSum u (i.val + 1) := by
      unfold v
      rw [partialSum_tail u n, partialSum_tail u i.val]
      ring
    rw [hQ, hP, hU]
    linear_combination -choose_tail n i * Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
      V (takePrefix (b t) i.isLt.le) * (partialSum u (n + 1) - partialSum u (i.val + 1))
  rw [hcoef] at h
  simpa only [pPolynomial, map_mul, eval_C, eval_rename, b, Function.comp_def] using h

/-- The projection-sum identity in (3.3) along a differentiable family of lists. -/
theorem hasDerivAt_P {n : ℕ} {a : ℝ → Coordinates (n + 1)} {t : ℝ} {u : Coordinates (n + 1)}
    (ha : HasDerivAt a u t) (hs : ∀ᶠ s in 𝓝 t, Sorted (a s)) :
    HasDerivAt (fun s => P (a s))
      (∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
        P (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) *
        (partialSum u (n + 1) - partialSum u (i.val + 1))) t :=
  (hasDerivAt_pPolynomial ha (mem_of_mem_nhds hs)).congr_of_eventuallyEq
    (hs.mono fun s hs => (eval_pPolynomial (a s) hs).symm)

/-- The deficiency polynomial has derivative (3.4) at any sorted list. -/
theorem hasDerivAt_dPolynomial {n : ℕ} {a : ℝ → Coordinates (n + 1)} {t : ℝ} {u : Coordinates (n + 1)}
    (ha : HasDerivAt a u t) (hsort : Sorted (a t)) :
    HasDerivAt (fun s => eval (a s) (dPolynomial (n + 1))) (partialSum u (n + 1) * Q (a t) +
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
        D (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) *
        (partialSum u (n + 1) - partialSum u (i.val + 1))) t := by
  have h := (hasDerivAt_vPolynomial ha hsort).sub (hasDerivAt_pPolynomial ha hsort)
  simp only [dPolynomial, map_sub]
  convert h using 1
  rw [Fin.sum_univ_succ]
  have hQ : takeSuffix (a t) (Nat.sub_le (n + 1) 0) = a t := by
    funext i
    apply congrArg (a t)
    apply Fin.ext
    change n + 1 - (n + 1 - 0) + i.val = i.val
    omega
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, V_zero, mul_one, partialSum_zero,
    sub_zero, hQ, Fin.val_succ]
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  rw [mul_comm (partialSum u (n + 1)) (Q (a t))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold D
  ring

/-- The deficiency identity (3.4) along a differentiable family of lists. -/
theorem hasDerivAt_D {n : ℕ} {a : ℝ → Coordinates (n + 1)} {t : ℝ} {u : Coordinates (n + 1)}
    (ha : HasDerivAt a u t) (hs : ∀ᶠ s in 𝓝 t, Sorted (a s)) :
    HasDerivAt (fun s => D (a s)) (partialSum u (n + 1) * Q (a t) +
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix (a t) (Nat.sub_le (n + 1) (i.val + 1))) *
        D (takePrefix (a t) (Nat.succ_le_succ i.isLt.le)) *
        (partialSum u (n + 1) - partialSum u (i.val + 1))) t :=
  (hasDerivAt_dPolynomial ha (mem_of_mem_nhds hs)).congr_of_eventuallyEq
    (hs.mono fun s hs => (eval_dPolynomial (a s) hs).symm)

end

end SJA
