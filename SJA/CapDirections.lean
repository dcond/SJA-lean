module

public import SJA.MovingCap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

def partialSumLinear {n : ℕ} (j : ℕ) : Coordinates n →ₗ[ℝ] ℝ :=
  subsetSumLinear (Finset.univ.filter fun i => i.val < j)

@[simp] theorem partialSumLinear_apply {n : ℕ} (a : Coordinates n) (j : ℕ) :
    partialSumLinear j a = partialSum a j := by
  rw [partialSumLinear, subsetSumLinear_apply, Finset.sum_filter, partialSum]

def tailSumLinear {n : ℕ} (j : ℕ) : Coordinates n →ₗ[ℝ] ℝ :=
  partialSumLinear n - partialSumLinear j

@[simp] theorem tailSumLinear_apply {n : ℕ} (a : Coordinates n) (j : ℕ) :
    tailSumLinear j a = partialSum a n - partialSum a j := by simp [tailSumLinear]

theorem subsetCap_eq_tailSumLinear {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) :
    subsetCap a I = tailSumLinear (n - I.card) a := by simp [subsetCap]

theorem partialSum_single {n : ℕ} (i : Fin n) (r : ℝ) (j : ℕ) :
    partialSum (Pi.single i r) j = if i.val < j then r else 0 := by
  calc
    _ = ∑ k : Fin n, if k = i then (if i.val < j then r else 0) else 0 := by
      unfold partialSum
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k = i <;> simp [h]
    _ = _ := by simp [Finset.sum_ite_eq']

theorem tailSumLinear_single {n : ℕ} (i : Fin n) (r : ℝ) (j : ℕ) :
    tailSumLinear j (Pi.single i r) = if j ≤ i.val then r else 0 := by
  rw [tailSumLinear_apply, partialSum_single, partialSum_single, ite_eq_left i.isLt]
  by_cases h : i.val < j
  · simp [h, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

/-- Increase the entry at the beginning of a tail, compensating in the
preceding entry when it exists. -/
def capDirection {n : ℕ} (j : Fin n) : Coordinates n :=
  Pi.single j 1 - if h : 0 < j.val then Pi.single (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n) 1 else 0

theorem tailSumLinear_capDirection {n : ℕ} (i j : Fin n) :
    tailSumLinear i.val (capDirection j) = if i = j then 1 else 0 := by
  unfold capDirection
  by_cases h : 0 < j.val
  · rw [dite_eq_left h, map_sub, tailSumLinear_single, tailSumLinear_single]
    simp only [Fin.ext_iff]
    change ((if i.val ≤ j.val then 1 else 0) - (if i.val ≤ j.val - 1 then 1 else 0) : ℝ) =
      if i.val = j.val then 1 else 0
    split_ifs <;> first | omega | norm_num
  · rw [dite_eq_right h, sub_zero, tailSumLinear_single]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

theorem entry_eq_difference_tailSums {n : ℕ} (a : Coordinates n) (i : Fin n) :
    a i = tailSumLinear i.val a - tailSumLinear (i.val + 1) a := by
  have he : a i = partialSum a (i.val + 1) - partialSum a i.val := by
    simpa only [Fin.sum_univ_one, Fin.val_zero, Nat.add_zero] using
      sum_block_eq_partialSum_sub (b := i.val) (k := 1) a i.isLt
  rw [tailSumLinear_apply, tailSumLinear_apply]
  linarith only [he]

theorem eq_of_tailSums {n : ℕ} {a b : Coordinates n}
    (h : ∀ i : Fin n, tailSumLinear i.val a = tailSumLinear i.val b) : a = b := by
  ext i
  rw [entry_eq_difference_tailSums a i, entry_eq_difference_tailSums b i, h i]
  by_cases hi : i.val + 1 < n
  · rw [h ⟨i.val + 1, hi⟩]
  · rw [show i.val + 1 = n by have := i.isLt; omega]
    simp

theorem sum_capDirections {n : ℕ} (a : Coordinates n) :
    (∑ j : Fin n, tailSumLinear j.val a • capDirection j) = a := by
  apply eq_of_tailSums
  intro i
  simp only [map_sum, map_smul, tailSumLinear_capDirection, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The affine line that changes the cap of size `n - i.val` to `t`. -/
def moveCap {n : ℕ} (a : Coordinates n) (i : Fin n) (t : ℝ) : Coordinates n :=
  a + (t - tailSumLinear i.val a) • capDirection i

@[simp] theorem moveCap_at_base {n : ℕ} (a : Coordinates n) (i : Fin n) :
    moveCap a i (tailSumLinear i.val a) = a := by simp [moveCap]

theorem continuous_moveCap {n : ℕ} (a : Coordinates n) (i : Fin n) : Continuous (moveCap a i) :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

theorem hasDerivAt_moveCap {n : ℕ} (a : Coordinates n) (i : Fin n) (t : ℝ) :
    HasDerivAt (moveCap a i) (capDirection i) t := by
  change HasDerivAt (fun s => a + (s - tailSumLinear i.val a) • capDirection i) (capDirection i) t
  simpa only [id_eq, one_smul] using (((hasDerivAt_id t).sub_const (tailSumLinear i.val a)).smul_const
    (capDirection i)).const_add a

theorem subsetCap_moveCap {n : ℕ} (a : Coordinates n) (i : Fin n) (I : Finset (Fin n)) (t : ℝ) :
    subsetCap (moveCap a i t) I = if I.card = n - i.val then t else subsetCap a I := by
  have hn := i.isLt
  by_cases hI : I.card = 0
  · have h : I.card ≠ n - i.val := by omega
    rw [ite_eq_right h]
    simp [subsetCap, hI]
  let j : Fin n := ⟨n - I.card, by omega⟩
  have hJ := card_finset_fin_le I
  have he : j = i ↔ I.card = n - i.val := by
    rw [Fin.ext_iff]
    change n - I.card = i.val ↔ I.card = n - i.val
    omega
  rw [subsetCap_eq_tailSumLinear, subsetCap_eq_tailSumLinear]
  change tailSumLinear j.val (moveCap a i t) = _
  rw [moveCap, map_add, map_smul, tailSumLinear_capDirection]
  by_cases h : I.card = n - i.val
  · have hji : j = i := he.2 h
    simp [h, hji, smul_eq_mul]
  · have hji : j ≠ i := mt he.1 h
    simp [h, hji, j]

def StrictlySorted {n : ℕ} (a : Coordinates n) : Prop := (∀ i, 0 < a i) ∧ StrictMono a

theorem StrictlySorted.sorted {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a) : Sorted a :=
  ⟨fun i => (ha.1 i).le, ha.2.monotone⟩

theorem isOpen_strictlySorted (n : ℕ) : IsOpen {a : Coordinates n | StrictlySorted a} := by
  have he : {a : Coordinates n | StrictlySorted a} = (⋂ i : Fin n, {a | 0 < a i}) ∩
      ⋂ i : Fin n, ⋂ j : Fin n, {a | i < j → a i < a j} := by
    ext a
    simp [StrictlySorted, StrictMono]
  rw [he]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simpa only [hij, true_implies] using
      (isOpen_lt (continuous_apply i) (continuous_apply j) : IsOpen {a : Coordinates n | a i < a j})
  · have he : {a : Coordinates n | i < j → a i < a j} = univ := by simp [hij]
    rw [he]
    exact isOpen_univ

/-- Partial derivative (3.5) at a strictly positive, strictly increasing list. -/
theorem hasDerivAt_V_moveCap {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a) (i : Fin n) :
    HasDerivAt (fun t => V (moveCap a i t))
      ((Nat.choose n (n - i.val) : ℝ) * Q (takeSuffix a (Nat.sub_le n i.val)) *
        V (takePrefix a i.isLt.le)) (tailSumLinear i.val a) := by
  let k := n - i.val
  let b := moveCap a i
  let t := tailSumLinear i.val a
  have hb : Continuous b := continuous_moveCap a i
  have hOpen : IsOpen (b ⁻¹' {a : Coordinates n | StrictlySorted a}) := (isOpen_strictlySorted n).preimage hb
  have hmem : t ∈ b ⁻¹' {a : Coordinates n | StrictlySorted a} := by
    change StrictlySorted (moveCap a i (tailSumLinear i.val a))
    rwa [moveCap_at_base]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOpen t hmem
  let l := t - ε / 2
  let u := t + ε / 2
  have hs (s : ℝ) (hs : s ∈ Icc l u) : Sorted (b s) := by
    apply StrictlySorted.sorted
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlo : t - ε / 2 ≤ s := hs.1
    have hhi : s ≤ t + ε / 2 := hs.2
    constructor <;> linarith only [hlo, hhi, hε]
  have ht : t ∈ Ioo l u := ⟨by unfold l; linarith, by unfold u; linarith⟩
  have hk : 0 < k := Nat.sub_pos_of_lt i.isLt
  have hcap (s : ℝ) (_ : s ∈ Icc l u) (I : Finset (Fin n)) :
      subsetCap (b s) I = if I.card = k then s else subsetCap (b l) I := by
    unfold b
    rw [subsetCap_moveCap a i I s, subsetCap_moveCap a i I l]
    split_ifs <;> rfl
  have hd := hasDerivAt_V_along_cap hcap hk (Nat.sub_le n i.val) hb hs ht
  have hB : b t = a := moveCap_at_base a i
  rw [hB] at hd
  have hl : n - k = i.val := Nat.sub_sub_self i.isLt.le
  have hprefix {p q : ℕ} (h : p = q) (hp : p ≤ n) (hq : q ≤ n) :
      V (takePrefix a hp) = V (takePrefix a hq) := by subst q; rfl
  have he := hprefix hl (Nat.sub_le n k) i.isLt.le
  rwa [he] at hd

end

end SJA
