module

public import SJA.Deformation
public import SJA.CapDirections
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

noncomputable section

def rowScale {n : ℕ} (a : Coordinates n) (j : ℕ) : ℝ := Real.sqrt (2 * partialSum a j)

def rowOffset {n : ℕ} (a : Coordinates n) (j : ℕ) : ℝ := rowScale a j - j

/-- The hypotheses of (4.1), with the variable list given by its increments. -/
def OrderedDeformation {n : ℕ} (a b : Coordinates n) : Prop :=
  StrictlySorted b ∧ ∀ i, a i < b i

theorem isOpen_orderedDeformation {n : ℕ} (a : Coordinates n) :
    IsOpen {b | OrderedDeformation a b} := by
  change IsOpen ({b : Coordinates n | StrictlySorted b} ∩ {b | ∀ i, a i < b i})
  apply (isOpen_strictlySorted n).inter
  have he : {b : Coordinates n | ∀ i, a i < b i} = ⋂ i : Fin n, {b : Coordinates n | a i < b i} := by
    ext b
    simp
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem orderedDeformation_takePrefix {n j : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b)
    (hj : j ≤ n) : OrderedDeformation (takePrefix a hj) (takePrefix b hj) :=
  ⟨⟨fun i => h.1.1 (Fin.castLE hj i), fun i k hik => h.1.2 (show Fin.castLE hj i < Fin.castLE hj k from hik)⟩,
    fun i => h.2 (Fin.castLE hj i)⟩

theorem partialSum_add_entry {n : ℕ} (a : Coordinates n) (i : Fin n) :
    partialSum a (i.val + 1) = partialSum a i.val + a i := by
  have h := sum_block_eq_partialSum_sub (b := i.val) (k := 1) a i.isLt
  rw [Fin.sum_univ_one] at h
  change a i = _ at h
  linarith

theorem partialSum_snoc_top {n : ℕ} (a : Coordinates n) (c : ℝ) :
    partialSum (Fin.snoc a c) (n + 1) = partialSum a n + c := by
  have h := partialSum_add_entry (Fin.snoc a c) (Fin.last n)
  simpa only [Fin.val_last, partialSum_append_prefix a c le_rfl, Fin.snoc_last] using h

theorem strictMonoOn_partialSum {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 < a i) :
    StrictMonoOn (partialSum a) (Iic n) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro j hj
  change partialSum a j < partialSum a (j + 1)
  rw [partialSum_add_entry a ⟨j, hj⟩]
  linarith [ha ⟨j, hj⟩]

theorem rowScale_zero {n : ℕ} (a : Coordinates n) : rowScale a 0 = 0 := by
  simp [rowScale]

theorem rowScale_sq {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 ≤ a i) (j : ℕ) :
    rowScale a j ^ 2 = 2 * partialSum a j := by
  apply Real.sq_sqrt
  unfold partialSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact ha i | exact le_rfl)

theorem strictMonoOn_rowScale {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 < a i) :
    StrictMonoOn (rowScale a) (Iic n) := by
  intro i hi j hj hij
  apply Real.sqrt_lt_sqrt
  · have hs : 0 ≤ partialSum a i := by
      simpa only [partialSum_zero] using (strictMonoOn_partialSum ha).monotoneOn (mem_Iic.2 (Nat.zero_le n)) hi
        (Nat.zero_le i)
    exact mul_nonneg (by norm_num) hs
  · exact mul_lt_mul_of_pos_left (strictMonoOn_partialSum ha hi hj hij) (by norm_num)

theorem rowScale_pos {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 < a i) {j : ℕ}
    (hj : j ≤ n) (hj0 : 0 < j) : 0 < rowScale a j := by
  simpa only [rowScale_zero] using strictMonoOn_rowScale ha (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hj) hj0

def deformationLoss {n : ℕ} (a b : Coordinates n) (j : ℕ) : ℝ := partialSum b j - partialSum a j

theorem deformationLoss_zero {n : ℕ} (a b : Coordinates n) : deformationLoss a b 0 = 0 := by
  simp [deformationLoss, partialSum_zero]

theorem deformationLoss_add_entry {n : ℕ} (a b : Coordinates n) (i : Fin n) :
    deformationLoss a b (i.val + 1) = deformationLoss a b i.val + (b i - a i) := by
  unfold deformationLoss
  rw [partialSum_add_entry a i, partialSum_add_entry b i]
  ring

theorem strictMonoOn_deformationLoss {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b) :
    StrictMonoOn (deformationLoss a b) (Iic n) := by
  apply strictMonoOn_Iic_of_lt_succ
  intro j hj
  change deformationLoss a b j < deformationLoss a b (j + 1)
  rw [deformationLoss_add_entry a b ⟨j, hj⟩]
  linarith [h.2 ⟨j, hj⟩]

theorem deformationLoss_nonneg {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b) {j : ℕ}
    (hj : j ≤ n) : 0 ≤ deformationLoss a b j := by
  simpa only [deformationLoss_zero] using
    (strictMonoOn_deformationLoss h).monotoneOn (show 0 ∈ Iic n from Nat.zero_le _) hj (Nat.zero_le j)

theorem deformationLoss_pos {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b) {j : ℕ}
    (hj : j ≤ n) (hp : 0 < j) : 0 < deformationLoss a b j := by
  simpa only [deformationLoss_zero] using
    strictMonoOn_deformationLoss h (show 0 ∈ Iic n from Nat.zero_le _) hj hp

def deformedList {n : ℕ} (a b : Coordinates n) (y : ℝ) : Coordinates n :=
  fromPartialSums n (deformationSums (partialSum a) (partialSum b) y)

theorem continuous_deformedList {n : ℕ} (a b : Coordinates n) : Continuous (deformedList a b) := by
  apply continuous_pi
  intro i
  change Continuous (fun y : ℝ => deformationSums (partialSum a) (partialSum b) y (i.val + 1) -
    deformationSums (partialSum a) (partialSum b) y i.val)
  unfold deformationSums
  exact (continuous_const.max (continuous_const.sub continuous_id)).sub
    (continuous_const.max (continuous_const.sub continuous_id))

theorem partialSum_deformedList {n : ℕ} (a b : Coordinates n) {y : ℝ} (hy : 0 ≤ y) {j : ℕ} (hj : j ≤ n) :
    partialSum (deformedList a b y) j = deformationSums (partialSum a) (partialSum b) y j := by
  rw [deformedList, partialSum_fromPartialSums _ hj]
  simp [deformationSums, partialSum_zero, hy]

theorem deformedList_takePrefix {n j : ℕ} (a b : Coordinates n) (y : ℝ) (hj : j ≤ n) :
    takePrefix (deformedList a b y) hj = deformedList (takePrefix a hj) (takePrefix b hj) y := by
  funext i
  change deformationSums (partialSum a) (partialSum b) y (i.val + 1) -
      deformationSums (partialSum a) (partialSum b) y i.val = _
  unfold deformedList fromPartialSums deformationSums
  rw [partialSum_takePrefix a hj i.isLt, partialSum_takePrefix b hj i.isLt,
    partialSum_takePrefix a hj i.isLt.le, partialSum_takePrefix b hj i.isLt.le]

theorem deformedList_zero {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b) : deformedList a b 0 = b := by
  have he (j : ℕ) (hj : j ≤ n) : deformationSums (partialSum a) (partialSum b) 0 j = partialSum b j := by
    rw [deformationSums, sub_zero, max_eq_right]
    exact sub_nonneg.1 (deformationLoss_nonneg h hj)
  funext i
  change deformationSums (partialSum a) (partialSum b) 0 (i.val + 1) -
    deformationSums (partialSum a) (partialSum b) 0 i.val = b i
  rw [he _ i.isLt, he _ i.isLt.le, partialSum_add_entry b i, add_sub_cancel_left]

theorem deformedList_eq_base_of_ge {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b) {y : ℝ}
    (hy : deformationLoss a b n ≤ y) : deformedList a b y = a := by
  have he (j : ℕ) (hj : j ≤ n) : deformationSums (partialSum a) (partialSum b) y j = partialSum a j := by
    rw [deformationSums, max_eq_left]
    have hn : n ∈ Iic n := mem_Iic.2 le_rfl
    have hm := (strictMonoOn_deformationLoss h).monotoneOn hj hn hj
    unfold deformationLoss at hm hy
    linarith
  funext i
  change deformationSums (partialSum a) (partialSum b) y (i.val + 1) -
    deformationSums (partialSum a) (partialSum b) y i.val = a i
  rw [he _ i.isLt, he _ i.isLt.le, partialSum_add_entry a i, add_sub_cancel_left]

/-- The polynomial expression for the entries between two consecutive cutoffs. -/
def deformationPiece {n : ℕ} (a b : Coordinates n) (j : ℕ) (y : ℝ) : Coordinates n :=
  fun i => if i.val + 1 < j then a i else if i.val + 1 = j then a i + deformationLoss a b j - y else b i

theorem deformedList_eq_piece {n : ℕ} {a b : Coordinates n} (h : OrderedDeformation a b)
    {j : ℕ} (hj : 0 < j) (hjn : j ≤ n) {y : ℝ}
    (hy : y ∈ Icc (deformationLoss a b (j - 1)) (deformationLoss a b j)) :
    deformedList a b y = deformationPiece a b j y := by
  funext i
  unfold deformedList fromPartialSums deformationPiece
  rw [deformation_increments (strictMonoOn_deformationLoss h).monotoneOn hj hjn i.isLt hy.1 hy.2]
  by_cases hi : i.val + 1 = j
  · rw [← hi]
    simp only [lt_irrefl, ite_false, ite_true, deformationLoss, partialSum_add_entry a i]
    ring
  · simp only [ite_eq_right hi, partialSum_add_entry a i, partialSum_add_entry b i, add_sub_cancel_left]

theorem exists_deformation_piece {n : ℕ} {a b : Coordinates n}
    (hn : 0 < n) {y : ℝ} (hy : y ∈ Icc 0 (deformationLoss a b n)) :
    ∃ j : Fin n, y ∈ Icc (deformationLoss a b j.val) (deformationLoss a b (j.val + 1)) := by
  classical
  have hex : ∃ k : ℕ, k < n ∧ y ≤ deformationLoss a b (k + 1) :=
    ⟨n - 1, by omega, by simpa only [Nat.sub_add_cancel hn] using hy.2⟩
  let k := Nat.find hex
  have hk : k < n ∧ y ≤ deformationLoss a b (k + 1) := Nat.find_spec hex
  refine ⟨⟨k, hk.1⟩, ?_, hk.2⟩
  by_cases hzero : k = 0
  · simpa only [hzero, deformationLoss_zero] using hy.1
  · have hm := Nat.find_min (H := hex) (m := k - 1) (show k - 1 < k by omega)
    exact le_of_not_ge fun hyk => hm ⟨by omega, by simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hyk⟩

theorem strictlySorted_deformedList {n : ℕ} {a b : Coordinates n} (ha : StrictlySorted a)
    (h : OrderedDeformation a b) {y : ℝ} (hy : 0 ≤ y) : StrictlySorted (deformedList a b y) := by
  by_cases hn : 0 < n
  · by_cases htop : deformationLoss a b n ≤ y
    · simpa only [deformedList_eq_base_of_ge h htop] using ha
    · obtain ⟨j, hj⟩ := exists_deformation_piece hn ⟨hy, le_of_not_ge htop⟩
      let c := a j + deformationLoss a b (j.val + 1) - y
      have hlow : a j ≤ c := by dsimp [c]; linarith [hj.2]
      have hhigh : c ≤ b j := by
        dsimp [c]
        rw [deformationLoss_add_entry a b j]
        linarith [hj.1]
      have he : deformedList a b y = fun i => if i < j then a i else if i = j then c else b i := by
        rw [deformedList_eq_piece h (Nat.succ_pos _) j.isLt ⟨hj.1, hj.2⟩]
        funext i
        have hlt : i.val + 1 < j.val + 1 ↔ i < j := Nat.succ_lt_succ_iff
        have heq : i.val + 1 = j.val + 1 ↔ i = j := by
          rw [Nat.succ_inj, Fin.val_inj]
        simp only [deformationPiece, hlt, heq]
        split_ifs with _ hij
        · rfl
        · subst i; rfl
        · rfl
      rw [he]
      constructor
      · intro i
        change 0 < (if i < j then a i else if i = j then c else b i)
        split_ifs <;> first | exact ha.1 i | exact (ha.1 j).trans_le hlow | exact h.1.1 i
      · intro i k hik
        rcases lt_trichotomy k j with hkj | rfl | hjk
        · simpa only [ite_eq_left (hik.trans hkj), ite_eq_left hkj] using ha.2 hik
        · simp only [ite_eq_left hik, lt_irrefl, ite_false, ite_true]
          exact (ha.2 hik).trans_le hlow
        · simp only [ite_eq_right (not_lt_of_ge hjk.le), ite_eq_right hjk.ne']
          rcases lt_trichotomy i j with hij | hij | hji
          · simpa only [ite_eq_left hij] using (ha.2 hik).trans (h.2 k)
          · subst i
            simpa only [lt_irrefl, ite_false, ite_true] using hhigh.trans_lt (h.1.2 hjk)
          · simpa only [ite_eq_right (not_lt_of_ge hji.le), ite_eq_right hji.ne'] using h.1.2 hik
  · have hz : n = 0 := by omega
    subst n
    exact ⟨isEmptyElim, fun i => i.elim0⟩

theorem deformed_prefix_D_eq_zero {n j : ℕ} {a b : Coordinates n} (ha : Calibrated a)
    (h : OrderedDeformation a b) (hj : j ≤ n) (hp : 0 < j) {y : ℝ} (hy : deformationLoss a b j ≤ y) :
    D (takePrefix (deformedList a b y) hj) = 0 := by
  rw [deformedList_takePrefix, deformedList_eq_base_of_ge (orderedDeformation_takePrefix h hj)]
  · exact ha.2 j hp hj
  · simpa only [deformationLoss, partialSum_takePrefix _ hj le_rfl] using hy

end

end SJA
