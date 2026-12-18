module

public import SJA.VariationCorollaries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

def translateEntries {n : ℕ} (a : Coordinates n) (t : ℝ) : Coordinates n := fun i => a i + t

@[simp] theorem translateEntries_zero {n : ℕ} (a : Coordinates n) : translateEntries a 0 = a := by
  ext i
  simp [translateEntries]

@[simp] theorem translateEntries_add {n : ℕ} (a : Coordinates n) (s t : ℝ) :
    translateEntries (translateEntries a s) t = translateEntries a (s + t) := by
  ext i
  simp [translateEntries, add_assoc]

theorem partialSum_translateEntries {n j : ℕ} (a : Coordinates n) (t : ℝ) (hj : j ≤ n) :
    partialSum (translateEntries a t) j = partialSum a j + (j : ℝ) * t := by
  change partialSum (a + (fun _ : Fin n => t)) j = _
  have h := map_add (partialSumLinear j) a (fun _ : Fin n => t)
  simpa only [partialSumLinear_apply, partialSum_const t hj] using h

theorem le_coordinate_of_mem_Perm {n : ℕ} {a x : Coordinates (n + 1)} (hx : x ∈ Perm a) (i : Fin (n + 1)) :
    a 0 ≤ x i := by
  let I : Finset (Fin (n + 1)) := ({i} : Finset (Fin (n + 1)))ᶜ
  have hI : I.card = n := by simp [I, Finset.card_compl]
  have ht := Finset.sum_compl_add_sum ({i} : Finset (Fin (n + 1))) x
  rw [Finset.sum_singleton, hx.2] at ht
  have h := hx.1.2 I
  rw [hI, show n + 1 - n = 1 by omega, partialSum_tail a 0, partialSum_zero, add_zero] at h
  linarith only [h, ht]

private theorem translate_mem_Perm {n : ℕ} {a x : Coordinates (n + 1)} (hx : x ∈ Perm a) {t : ℝ}
    (h₀ : 0 ≤ translateEntries a t 0) : translateEntries x t ∈ Perm (translateEntries a t) := by
  refine ⟨⟨fun i => ?_, fun I => ?_⟩, ?_⟩
  · exact h₀.trans (add_le_add_left (le_coordinate_of_mem_Perm hx i) t)
  · change (∑ i ∈ I, (x i + t)) ≤ _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, partialSum_translateEntries a t le_rfl,
      partialSum_translateEntries a t (Nat.sub_le ..), Nat.cast_sub (card_finset_fin_le I)]
    nlinarith only [hx.1.2 I]
  · change (∑ i, (x i + t)) = _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hx.2, partialSum_translateEntries a t le_rfl]

theorem Perm_translateEntries {n : ℕ} (a : Coordinates (n + 1)) (t : ℝ) (ha : 0 ≤ a 0)
    (ht : 0 ≤ translateEntries a t 0) :
    Perm (translateEntries a t) = (fun x => translateEntries x t) '' Perm a := by
  ext x
  constructor
  · intro hx
    have h : 0 ≤ translateEntries (translateEntries a t) (-t) 0 := by simpa using ha
    have hy := translate_mem_Perm hx h
    refine ⟨translateEntries x (-t), ?_, by simp⟩
    simpa using hy
  · rintro ⟨y, hy, rfl⟩
    exact translate_mem_Perm hy ht

/-- A common translation changes the position of the top face and preserves
its chart volume. -/
theorem Q_translateEntries {n : ℕ} (a : Coordinates n) (t : ℝ) (ha : ∀ i, 0 ≤ a i)
    (ht : ∀ i, 0 ≤ translateEntries a t i) : Q (translateEntries a t) = Q a := by
  cases n with
  | zero => rfl
  | succ n =>
    let p := Fin.last n
    change (volume (dropCoordinate p '' Perm (translateEntries a t))).toReal =
      (volume (dropCoordinate p '' Perm a)).toReal
    rw [Perm_translateEntries a t (ha 0) (ht 0)]
    have h : dropCoordinate p '' ((fun x => translateEntries x t) '' Perm a) =
        (fun y : Coordinates n => y + (fun _ => t)) '' (dropCoordinate p '' Perm a) := by
      rw [image_image, image_image]
      rfl
    rw [h, image_add_right, measure_preimage_add_right]

theorem continuous_translateEntries {n : ℕ} (a : Coordinates n) : Continuous (translateEntries a) :=
  continuous_pi fun _ => continuous_const.add continuous_id

theorem hasDerivAt_translateEntries {n : ℕ} (a : Coordinates n) (t : ℝ) :
    HasDerivAt (translateEntries a) (fun _ => 1) t := by
  apply hasDerivAt_pi.2
  intro i
  exact (hasDerivAt_id t).const_add (a i)

theorem eventually_strictlySorted_translateEntries {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), StrictlySorted (translateEntries a t) := by
  have h := (isOpen_strictlySorted n).preimage (continuous_translateEntries a)
  apply h.mem_nhds
  change StrictlySorted (translateEntries a 0)
  simpa only [translateEntries_zero] using ha

def translationSlope {n : ℕ} (a : Coordinates n) : ℝ :=
  ∑ i : Fin n, (Nat.choose n i.val : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) *
    V (takePrefix a i.isLt.le) * ((n - i.val : ℕ) : ℝ)

private theorem hasDerivAt_V_translateEntries_raw {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a) :
    HasDerivAt (fun t => V (translateEntries a t)) (translationSlope a) 0 := by
  have hv := hasDerivAt_V (hasDerivAt_translateEntries a 0)
    ((eventually_strictlySorted_translateEntries ha).mono fun _ h => h.sorted)
  have hsum (i : Fin n) : partialSum (fun _ : Fin n => (1 : ℝ)) n -
      partialSum (fun _ : Fin n => (1 : ℝ)) i.val = ((n - i.val : ℕ) : ℝ) := by
    rw [partialSum_const 1 le_rfl, partialSum_const 1 i.isLt.le, Nat.cast_sub i.isLt.le, mul_one, mul_one]
  simpa only [translationSlope, translateEntries_zero, hsum] using hv

/-- The derivative along a common translation, derived from the cone and
dilation formulas and the translation invariance of `Q`. -/
theorem hasDerivAt_V_translateEntries {n : ℕ} (a : Coordinates n) (ha : StrictlySorted a) :
    HasDerivAt (fun t => V (translateEntries a t)) (P a) 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [V_zero, P] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ n =>
      have hS := eventually_strictlySorted_translateEntries ha
      by_cases hn : n = 0
      · subst n
        rw [P_one a (ha.1 0).le]
        apply ((hasDerivAt_id (0 : ℝ)).const_add (a 0)).congr_of_eventuallyEq
        exact hS.mono fun t ht => V_one (translateEntries a t) (ht.1 0).le
      let M (i : Fin (n + 1)) := (Nat.choose (n + 1) i.val : ℝ) * Q (takeSuffix a (Nat.sub_le (n + 1) i.val))
      let A (i : Fin (n + 1)) := partialSum a (n + 1) - partialSum a i.val
      let L (i : Fin (n + 1)) (t : ℝ) := A i + t * (((n + 1) - i.val : ℕ) : ℝ)
      let W (i : Fin (n + 1)) (t : ℝ) := V (translateEntries (takePrefix a i.isLt.le) t)
      have hL (i : Fin (n + 1)) : HasDerivAt (L i) (((n + 1) - i.val : ℕ) : ℝ) 0 := by
        change HasDerivAt (fun t : ℝ => A i + t * (((n + 1) - i.val : ℕ) : ℝ)) _ 0
        simpa only [id_eq, one_mul] using
          (((hasDerivAt_id (0 : ℝ)).mul_const (((n + 1) - i.val : ℕ) : ℝ)).const_add (A i))
      have hW (i : Fin (n + 1)) : HasDerivAt (W i) (P (takePrefix a i.isLt.le)) 0 :=
        ih i.val i.isLt (takePrefix a i.isLt.le) ⟨fun j => ha.1 _, fun _ _ h => ha.2 h⟩
      have hR : HasDerivAt (fun t => ∑ i : Fin (n + 1), M i * (L i t * W i t))
          (∑ i : Fin (n + 1), M i * ((((n + 1) - i.val : ℕ) : ℝ) * V (takePrefix a i.isLt.le) +
            A i * P (takePrefix a i.isLt.le))) 0 := by
        have h (i : Fin (n + 1)) := ((hL i).mul (hW i)).const_mul (M i)
        simpa only [Pi.mul_apply, L, W, translateEntries_zero, zero_mul, add_zero] using
          HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
      have hE : (fun t => ((n + 1 : ℕ) : ℝ) * V (translateEntries a t)) =ᶠ[𝓝 (0 : ℝ)]
          fun t => ∑ i : Fin (n + 1), M i * (L i t * W i t) := by
        filter_upwards [hS] with t ht
        rw [cone_V (by omega) _ ht.sorted]
        apply Finset.sum_congr rfl
        intro i _
        have hQ : Q (takeSuffix (translateEntries a t) (Nat.sub_le (n + 1) i.val)) =
            Q (takeSuffix a (Nat.sub_le (n + 1) i.val)) :=
          Q_translateEntries (takeSuffix a (Nat.sub_le (n + 1) i.val)) t
            (sorted_takeSuffix ha.sorted (Nat.sub_le (n + 1) i.val)).1
            (sorted_takeSuffix ht.sorted (Nat.sub_le (n + 1) i.val)).1
        have hA : partialSum (translateEntries a t) (n + 1) - partialSum (translateEntries a t) i.val = L i t := by
          change _ = (partialSum a (n + 1) - partialSum a i.val) +
            t * (((n + 1) - i.val : ℕ) : ℝ)
          rw [partialSum_translateEntries a t le_rfl, partialSum_translateEntries a t i.isLt.le,
            Nat.cast_sub i.isLt.le]
          ring
        rw [hQ, hA]
        unfold M W
        have ht' : takePrefix (translateEntries a t) i.isLt.le = translateEntries (takePrefix a i.isLt.le) t := rfl
        rw [ht']
        ring
      have he := ((hasDerivAt_V_translateEntries_raw ha).const_mul ((n + 1 : ℕ) : ℝ)).unique
        (hR.congr_of_eventuallyEq hE)
      have hsplit : ∑ i : Fin (n + 1), M i *
          ((((n + 1) - i.val : ℕ) : ℝ) * V (takePrefix a i.isLt.le) + A i * P (takePrefix a i.isLt.le)) =
          translationSlope a + ∑ i : Fin (n + 1), M i * A i * P (takePrefix a i.isLt.le) := by
        unfold translationSlope
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold M
        ring
      have hD : (∑ i : Fin (n + 1), M i * A i * P (takePrefix a i.isLt.le)) = (n : ℝ) * P a := by
        have h0 : M (0 : Fin (n + 1)) * A 0 * P (takePrefix a (Fin.isLt (0 : Fin (n + 1))).le) = 0 := by
          change M 0 * A 0 * 0 = 0
          exact mul_zero _
        rw [Fin.sum_univ_succ, h0, zero_add, (variation_dilation a ha.sorted).1]
        apply Finset.sum_congr rfl
        intro i _
        unfold M A
        simp only [Fin.val_succ]
        ring
      rw [hsplit, hD, Nat.cast_succ] at he
      have hmul : (n : ℝ) * (translationSlope a - P a) = 0 := by linarith only [he]
      have hdiff : translationSlope a - P a = 0 := (mul_eq_zero.1 hmul).resolve_left (by exact_mod_cast hn)
      rw [← sub_eq_zero.1 hdiff]
      exact hasDerivAt_V_translateEntries_raw ha

/-- The translation identity before separating the term for the empty prefix. -/
theorem translationSlope_eq_P_of_sorted {n : ℕ} {a : Coordinates n} (ha : Sorted a) :
    translationSlope a = P a := by
  let F (b : Coordinates n) := ∑ i : Fin n, (Nat.choose n i.val : ℝ) *
    eval (takeSuffix b (Nat.sub_le n i.val)) (qPolynomial (n - i.val)) *
    eval (takePrefix b i.isLt.le) (vPolynomial i.val) * ((n - i.val : ℕ) : ℝ)
  let G (b : Coordinates n) := eval b (pPolynomial n)
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    have ht : Continuous (fun b : Coordinates n => takeSuffix b (Nat.sub_le n i.val)) :=
      continuous_pi fun j => continuous_apply (suffixIndex (Nat.sub_le n i.val) j)
    have hp : Continuous (fun b : Coordinates n => takePrefix b i.isLt.le) :=
      continuous_pi fun j => continuous_apply (Fin.castLE i.isLt.le j)
    exact ((continuous_const.mul ((MvPolynomial.continuous_eval _).comp ht)).mul
      ((MvPolynomial.continuous_eval _).comp hp)).mul continuous_const
  have hG : Continuous G := MvPolynomial.continuous_eval _
  have hF' (b : Coordinates n) (hb : Sorted b) : F b = translationSlope b := by
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_qPolynomial _ (sorted_takeSuffix hb _), eval_vPolynomial _ (sorted_takePrefix hb _)]
  have hsub : {b : Coordinates n | StrictlySorted b} ⊆ {b | F b = G b} := by
    intro b hb
    change F b = G b
    rw [hF' b (StrictlySorted.sorted hb), show G b = P b from eval_pPolynomial b (StrictlySorted.sorted hb)]
    exact (hasDerivAt_V_translateEntries_raw hb).unique (hasDerivAt_V_translateEntries b hb)
  have h := (isClosed_eq hF hG).closure_subset (closure_mono hsub (sorted_mem_closure_strictlySorted ha))
  change F a = G a at h
  rwa [hF' a ha, show G a = P a from eval_pPolynomial a ha] at h

/-- The translation identity of Corollary 3.4(ii). -/
theorem variation_translation {n : ℕ} (a : Coordinates (n + 1)) (ha : Sorted a) :
    P a = ((n + 1 : ℕ) : ℝ) * Q a +
      ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix a (Nat.sub_le (n + 1) (i.val + 1))) * ((n + 1 - (i.val + 1) : ℕ) : ℝ) *
        V (takePrefix a (Nat.succ_le_succ i.isLt.le)) := by
  rw [← translationSlope_eq_P_of_sorted ha, translationSlope, Fin.sum_univ_succ]
  have hQ : takeSuffix a (Nat.sub_le (n + 1) 0) = a := by
    funext i
    apply congrArg a
    apply Fin.ext
    change n + 1 - (n + 1 - 0) + i.val = i.val
    omega
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, hQ,
    V_zero, mul_one, Nat.sub_zero, Fin.val_succ]
  rw [mul_comm (Q a) ((n + 1 : ℕ) : ℝ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end

end SJA
