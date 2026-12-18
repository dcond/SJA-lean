module

public import SJA.ConePerm
public import SJA.Sanity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

@[expose] public section

open MvPolynomial
open scoped BigOperators

namespace SJA

noncomputable section

theorem sorted_takePrefix {n k : ℕ} {a : Coordinates n} (ha : Sorted a) (hk : k ≤ n) :
    Sorted (takePrefix a hk) := ⟨fun i => ha.1 (Fin.castLE hk i), fun _ _ h => ha.2 h⟩

theorem sorted_takeSuffix {n k : ℕ} {a : Coordinates n} (ha : Sorted a) (hk : k ≤ n) :
    Sorted (takeSuffix a hk) := by
  refine ⟨fun i => ha.1 _, fun i j hij => ha.2 ?_⟩
  change n - k + i.val ≤ n - k + j.val
  exact Nat.add_le_add_left hij _

def suffixIndex {n k : ℕ} (hk : k ≤ n) (j : Fin k) : Fin n :=
  ⟨n - k + j.val, by have := j.isLt; omega⟩

@[simp] theorem eval_rename_prefix {n k : ℕ} (a : Coordinates n) (hk : k ≤ n)
    (p : MvPolynomial (Fin k) ℝ) :
    eval a (rename (Fin.castLE hk) p) = eval (takePrefix a hk) p := eval_rename _ _ _

@[simp] theorem eval_rename_suffix {n k : ℕ} (a : Coordinates n) (hk : k ≤ n)
    (p : MvPolynomial (Fin k) ℝ) :
    eval a (rename (suffixIndex hk) p) = eval (takeSuffix a hk) p := eval_rename _ _ _

def partialSumPolynomial (n j : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, if i.val < j then X i else 0

@[simp] theorem eval_partialSumPolynomial {n j : ℕ} (a : Coordinates n) :
    eval a (partialSumPolynomial n j) = partialSum a j := by
  simp [partialSumPolynomial, partialSum, apply_ite]

theorem partialSumPolynomial_homogeneous (n j : ℕ) : (partialSumPolynomial n j).IsHomogeneous 1 := by
  unfold partialSumPolynomial
  apply IsHomogeneous.sum
  intro i _
  split_ifs
  · exact isHomogeneous_X ℝ i
  · exact isHomogeneous_zero _ ℝ _

def centroidHeightPolynomial (n j : ℕ) : MvPolynomial (Fin n) ℝ :=
  C ((j : ℝ) / (n : ℝ)) * partialSumPolynomial n n - partialSumPolynomial n j

@[simp] theorem eval_centroidHeightPolynomial {n j : ℕ} (a : Coordinates n) :
    eval a (centroidHeightPolynomial n j) = centroidHeight a j := by
  simp [centroidHeightPolynomial, centroidHeight]
  ring

theorem centroidHeightPolynomial_homogeneous (n j : ℕ) : (centroidHeightPolynomial n j).IsHomogeneous 1 :=
  ((partialSumPolynomial_homogeneous n n).C_mul _).sub (partialSumPolynomial_homogeneous n j)

def capPolynomial (n i : ℕ) : MvPolynomial (Fin n) ℝ :=
  partialSumPolynomial n n - partialSumPolynomial n i

@[simp] theorem eval_capPolynomial {n i : ℕ} (a : Coordinates n) :
    eval a (capPolynomial n i) = partialSum a n - partialSum a i := by simp [capPolynomial]

theorem capPolynomial_homogeneous (n i : ℕ) : (capPolynomial n i).IsHomogeneous 1 :=
  (partialSumPolynomial_homogeneous n n).sub (partialSumPolynomial_homogeneous n i)

/-- The polynomial for the top-face volume, with variables in list order. -/
def qPolynomial : (n : ℕ) → MvPolynomial (Fin n) ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => C (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
      C (Nat.choose (n + 2) (j.val + 1) : ℝ) * centroidHeightPolynomial (n + 2) (j.val + 1) *
        rename (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (qPolynomial (j.val + 1)) *
        rename (suffixIndex (Nat.sub_le (n + 2) (j.val + 1))) (qPolynomial (n + 2 - (j.val + 1)))
termination_by n => n
decreasing_by all_goals have := j.isLt; omega

theorem eval_qPolynomial {n : ℕ} (a : Coordinates n) (ha : Sorted a) : eval a (qPolynomial n) = Q a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp [qPolynomial, Q]
    · simp [qPolynomial, Q_one (ha.1 0)]
    rw [qPolynomial]
    simp only [map_mul, map_sum, eval_C, eval_centroidHeightPolynomial, eval_rename_prefix, eval_rename_suffix]
    have hs : (∑ j : Fin (n + 1), (Nat.choose (n + 2) (j.val + 1) : ℝ) * centroidHeight a (j.val + 1) *
        eval (takePrefix a (Nat.succ_le_succ j.isLt.le)) (qPolynomial (j.val + 1)) *
        eval (takeSuffix a (Nat.sub_le (n + 2) (j.val + 1))) (qPolynomial (n + 2 - (j.val + 1)))) =
        ((n + 1 : ℕ) : ℝ) * Q a := by
      rw [cone_Q (n := n + 1) (by omega) a ha]
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      rw [ih _ (by omega) _ (sorted_takePrefix ha _), ih _ (by omega) _ (sorted_takeSuffix ha _)]
    rw [hs]
    rw [← mul_assoc, one_div_mul_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]

theorem qPolynomial_homogeneous (n : ℕ) : (qPolynomial n).IsHomogeneous (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [qPolynomial]
      exact isHomogeneous_zero _ ℝ _
    · rw [qPolynomial]
      exact isHomogeneous_one _ ℝ
    rw [qPolynomial]
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro j _
    have hj := j.isLt
    have hP := IsHomogeneous.rename_isHomogeneous (f := Fin.castLE (Nat.succ_le_succ hj.le))
      (ih (j.val + 1) (by omega))
    have hQ := IsHomogeneous.rename_isHomogeneous (f := suffixIndex (Nat.sub_le (n + 2) (j.val + 1)))
      (ih (n + 2 - (j.val + 1)) (by omega))
    have hd := (((centroidHeightPolynomial_homogeneous (n + 2) (j.val + 1)).C_mul
      (Nat.choose (n + 2) (j.val + 1) : ℝ)).mul hP).mul hQ
    convert hd using 1
    omega

/-- The polynomial for the full-dimensional volume. -/
def vPolynomial : (n : ℕ) → MvPolynomial (Fin n) ℝ
  | 0 => 1
  | n + 1 => C (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin (n + 1),
      C (Nat.choose (n + 1) j.val : ℝ) * capPolynomial (n + 1) j.val *
        rename (suffixIndex (Nat.sub_le (n + 1) j.val)) (qPolynomial (n + 1 - j.val)) *
        rename (Fin.castLE j.isLt.le) (vPolynomial j.val)
termination_by n => n
decreasing_by exact j.isLt

theorem eval_vPolynomial {n : ℕ} (a : Coordinates n) (ha : Sorted a) : eval a (vPolynomial n) = V a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [vPolynomial, V_zero]
    | succ n =>
      rw [vPolynomial]
      simp only [map_mul, map_sum, eval_C, eval_capPolynomial, eval_rename_prefix, eval_rename_suffix]
      have hs : (∑ j : Fin (n + 1), (Nat.choose (n + 1) j.val : ℝ) * (partialSum a (n + 1) - partialSum a j.val) *
          eval (takeSuffix a (Nat.sub_le (n + 1) j.val)) (qPolynomial (n + 1 - j.val)) *
          eval (takePrefix a j.isLt.le) (vPolynomial j.val)) = ((n + 1 : ℕ) : ℝ) * V a := by
        rw [cone_V (by omega) a ha]
        apply Finset.sum_congr rfl
        intro j _
        rw [eval_qPolynomial _ (sorted_takeSuffix ha _), ih _ j.isLt _ (sorted_takePrefix ha _)]
      rw [hs]
      rw [← mul_assoc, one_div_mul_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]

theorem vPolynomial_homogeneous (n : ℕ) : (vPolynomial n).IsHomogeneous n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [vPolynomial]; exact isHomogeneous_one _ ℝ
    | succ n =>
      rw [vPolynomial]
      apply IsHomogeneous.C_mul
      apply IsHomogeneous.sum
      intro j _
      have hj := j.isLt
      have hP := IsHomogeneous.rename_isHomogeneous (f := Fin.castLE hj.le) (ih j.val hj)
      have hQ := IsHomogeneous.rename_isHomogeneous (f := suffixIndex (Nat.sub_le (n + 1) j.val))
        (qPolynomial_homogeneous (n + 1 - j.val))
      have hd := (((capPolynomial_homogeneous (n + 1) j.val).C_mul (Nat.choose (n + 1) j.val : ℝ)).mul hQ).mul hP
      convert hd using 1
      omega

/-- The polynomial for the sum of coordinate projections. -/
def pPolynomial : (n : ℕ) → MvPolynomial (Fin n) ℝ
  | 0 => 0
  | n + 1 => C ((n + 1 : ℕ) : ℝ) * rename Fin.succ (vPolynomial n)

theorem eval_pPolynomial {n : ℕ} (a : Coordinates n) (ha : Sorted a) : eval a (pPolynomial n) = P a := by
  cases n with
  | zero => simp [pPolynomial, P]
  | succ n =>
    rw [pPolynomial, P_eq_mul_V_tail a ha.1]
    simp only [map_mul, eval_C, eval_rename]
    rw [eval_vPolynomial (a ∘ Fin.succ) ⟨fun i => ha.1 i.succ, ha.2.comp Fin.strictMono_succ.monotone⟩]
    push_cast
    rfl

theorem pPolynomial_homogeneous (n : ℕ) : (pPolynomial n).IsHomogeneous (n - 1) := by
  cases n with
  | zero => rw [pPolynomial]; exact isHomogeneous_zero _ ℝ _
  | succ n => rw [pPolynomial]; exact ((vPolynomial_homogeneous n).rename_isHomogeneous).C_mul _

/-- The polynomial for the difference between volume and the projection sum. -/
def dPolynomial (n : ℕ) : MvPolynomial (Fin n) ℝ := vPolynomial n - pPolynomial n

theorem eval_dPolynomial {n : ℕ} (a : Coordinates n) (ha : Sorted a) : eval a (dPolynomial n) = D a := by
  rw [dPolynomial, map_sub, eval_vPolynomial a ha, eval_pPolynomial a ha, D]

theorem continuousOn_Q_sorted (n : ℕ) : ContinuousOn (@Q n) {a | Sorted a} :=
  (continuous_eval (qPolynomial n)).continuousOn.congr (fun a ha => (eval_qPolynomial a ha).symm)

theorem continuousOn_V_sorted (n : ℕ) : ContinuousOn (@V n) {a | Sorted a} :=
  (continuous_eval (vPolynomial n)).continuousOn.congr (fun a ha => (eval_vPolynomial a ha).symm)

theorem continuousOn_P_sorted (n : ℕ) : ContinuousOn (@P n) {a | Sorted a} :=
  (continuous_eval (pPolynomial n)).continuousOn.congr (fun a ha => (eval_pPolynomial a ha).symm)

theorem sorted_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {a : Coordinates n} (ha : Sorted a) : Sorted (c • a) :=
  ⟨fun i => mul_nonneg hc (ha.1 i), fun _ _ h => mul_le_mul_of_nonneg_left (ha.2 h) hc⟩

theorem Q_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {a : Coordinates n} (ha : Sorted a) :
    Q (c • a) = c ^ (n - 1) * Q a := by
  rw [← eval_qPolynomial _ (sorted_smul hc ha), (qPolynomial_homogeneous n).eval_smul, eval_qPolynomial a ha]

theorem V_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {a : Coordinates n} (ha : Sorted a) :
    V (c • a) = c ^ n * V a := by
  rw [← eval_vPolynomial _ (sorted_smul hc ha), (vPolynomial_homogeneous n).eval_smul, eval_vPolynomial a ha]

theorem P_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {a : Coordinates n} (ha : Sorted a) :
    P (c • a) = c ^ (n - 1) * P a := by
  rw [← eval_pPolynomial _ (sorted_smul hc ha), (pPolynomial_homogeneous n).eval_smul, eval_pPolynomial a ha]

end

end SJA
