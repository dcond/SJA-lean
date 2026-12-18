module

public import SJA.Path
public import SJA.Translation
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

noncomputable section

theorem StrictlySorted.takeSuffix {n k : ℕ} {a : Coordinates n} (ha : StrictlySorted a) (hk : k ≤ n) :
    StrictlySorted (takeSuffix a hk) := by
  refine ⟨fun i => ha.1 (suffixIndex hk i), fun i j hij => ha.2 ?_⟩
  change n - k + i.val < n - k + j.val
  exact Nat.add_lt_add_left hij _

theorem partialSum_pos_of_positive {n j : ℕ} {a : Coordinates n} (ha : ∀ i, 0 < a i)
    (hj : j ≤ n) (hj0 : 0 < j) : 0 < partialSum a j := by
  simpa only [partialSum_zero] using strictMonoOn_partialSum ha (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hj) hj0

theorem V_pos_of_strictlySorted {n : ℕ} {a : Coordinates n} (ha : StrictlySorted a) : 0 < V a := by
  cases n with
  | zero => simpa only [V_zero] using (zero_lt_one : (0 : ℝ) < 1)
  | succ n =>
    have ht : takeSuffix a (Nat.sub_le (n + 1) 0) = a := by
      funext i
      apply congrArg a
      apply Fin.ext
      change (n + 1) - ((n + 1) - 0) + i.val = i.val
      omega
    have hV := cone_V (Nat.succ_pos n) a ha.sorted
    have hQ (m : ℕ) (b : Coordinates m) : 0 ≤ Q b := by
      cases m with
      | zero => exact le_rfl
      | succ m => exact ENNReal.toReal_nonneg
    have hnonneg (i : Fin (n + 1)) : 0 ≤ (Nat.choose (n + 1) i.val : ℝ) *
        (partialSum a (n + 1) - partialSum a i.val) * Q (takeSuffix a (Nat.sub_le (n + 1) i.val)) *
          V (takePrefix a i.isLt.le) := by
      have hs := (strictMonoOn_partialSum ha.1 (mem_Iic.2 i.isLt.le) (mem_Iic.2 le_rfl) i.isLt).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hs)) (hQ _ _))
        ENNReal.toReal_nonneg
    have hStart : 0 < (Nat.choose (n + 1) 0 : ℝ) * (partialSum a (n + 1) - partialSum a 0) *
        Q (takeSuffix a (Nat.sub_le (n + 1) 0)) * V (takePrefix a (Fin.isLt (0 : Fin (n + 1))).le) := by
      have hv0 : V (takePrefix a (Fin.isLt (0 : Fin (n + 1))).le) = 1 :=
        V_zero (takePrefix a (Nat.zero_le (n + 1)))
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, partialSum_zero, sub_zero, ht, hv0, mul_one]
      exact mul_pos (partialSum_pos_of_positive ha.1 le_rfl (Nat.succ_pos _)) (Q_pos_of_strictlySorted ha)
    rw [Fin.sum_univ_succ] at hV
    refine pos_of_mul_pos_right ?_ (show 0 ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg (n + 1))
    rw [hV]
    exact add_pos_of_pos_of_nonneg hStart (Finset.sum_nonneg (fun i _ => hnonneg i.succ))

theorem P_pos_of_strictlySorted {n : ℕ} {a : Coordinates (n + 1)} (ha : StrictlySorted a) : 0 < P a := by
  rw [P_eq_mul_V_tail a ha.sorted.1]
  exact mul_pos (by positivity)
    (V_pos_of_strictlySorted ⟨fun i => ha.1 i.succ, fun _ _ hij => ha.2 (Fin.succ_lt_succ_iff.2 hij)⟩)

theorem faceWeight_pos {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) (i : Fin n) :
    0 < faceWeight b i := by
  unfold faceWeight
  refine mul_pos (by exact_mod_cast Nat.choose_pos (Nat.succ_le_succ i.isLt.le)) ?_
  have hQ {k : ℕ} {c : Coordinates k} (hk : 0 < k) (hc : StrictlySorted c) : 0 < Q c := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact Q_pos_of_strictlySorted hc
  exact hQ (by omega) (hb.takeSuffix _)

def normalizedWeight {n : ℕ} (b : Coordinates (n + 1)) (i : Fin n) : ℝ :=
  faceWeight b i * P (takePrefix b (Nat.succ_le_succ i.isLt.le)) / P b

def relativeDeficiency {n : ℕ} (b : Coordinates n) : ℝ := D b / P b

theorem normalizedWeight_pos {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) (i : Fin n) :
    0 < normalizedWeight b i :=
  div_pos (mul_pos (faceWeight_pos hb i) (P_pos_of_strictlySorted (hb.takePrefix _))) (P_pos_of_strictlySorted hb)

theorem normalizedWeight_order {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) (i : Fin n) :
    0 ≤ ((i.val + 1 : ℕ) : ℝ) -
      ((n + 1 : ℕ) : ℝ) * partialSum b (i.val + 1) / partialSum b (n + 1) := by
  have hs := partialSum_pos_of_positive hb.1 le_rfl (Nat.succ_pos n)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hc := centroidHeight_pos hb.2.monotone ⟨0, Fin.last n, hb.2 (show (0 : Fin (n + 1)) < Fin.last n from hn)⟩
    (Nat.succ_pos i.val) (Nat.succ_lt_succ i.isLt)
  unfold centroidHeight at hc
  have hnR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [sub_nonneg, div_le_iff₀ hs]
  have he := (lt_div_iff₀ hnR).1 (show partialSum b (i.val + 1) <
      (((i.val + 1 : ℕ) : ℝ) * partialSum b (n + 1)) / ((n + 1 : ℕ) : ℝ) from by
        rw [mul_div_assoc]
        exact sub_pos.1 hc)
  rw [mul_comm (((n + 1 : ℕ) : ℝ))]
  exact he.le

theorem normalizedWeight_dilation {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) :
    (∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1))) = (n : ℝ) := by
  have hp := (P_pos_of_strictlySorted hb).ne'
  calc
    _ = (∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
        Q (takeSuffix b (Nat.sub_le (n + 1) (i.val + 1))) *
        P (takePrefix b (Nat.succ_le_succ i.isLt.le)) *
        (partialSum b (n + 1) - partialSum b (i.val + 1))) / P b := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      unfold normalizedWeight faceWeight
      ring
    _ = _ := by rw [← (variation_dilation b hb.sorted).1]; field_simp

theorem normalizedWeight_deficiency {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) :
    1 + ((n + 1 : ℕ) : ℝ) * relativeDeficiency b =
      partialSum b (n + 1) * (Q b / P b) +
      ∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1)) *
        relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) := by
  have hp := (P_pos_of_strictlySorted hb).ne'
  calc
    _ = (((n + 1 : ℕ) : ℝ) * V b - (n : ℝ) * P b) / P b := by
      unfold relativeDeficiency D
      push_cast
      field_simp
      ring
    _ = _ := by
      rw [(variation_dilation b hb.sorted).2, add_div, Finset.sum_div, mul_div_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hp' := (P_pos_of_strictlySorted (hb.takePrefix (Nat.succ_le_succ i.isLt.le))).ne'
      unfold normalizedWeight relativeDeficiency faceWeight
      field_simp

theorem normalizedWeight_translation {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) :
    1 = ((n + 1 : ℕ) : ℝ) * (Q b / P b) +
      ∑ i : Fin n, normalizedWeight b i * (((n + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ)) *
        (1 + relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le))) := by
  have hp := (P_pos_of_strictlySorted hb).ne'
  have h := congrArg (fun x => x / P b) (variation_translation b hb.sorted)
  simp only [div_self hp, add_div, Finset.sum_div] at h
  calc
    _ = ((n + 1 : ℕ) : ℝ) * Q b / P b +
        ∑ i : Fin n, (Nat.choose (n + 1) (i.val + 1) : ℝ) *
          Q (takeSuffix b (Nat.sub_le (n + 1) (i.val + 1))) * ((n + 1 - (i.val + 1) : ℕ) : ℝ) *
          V (takePrefix b (Nat.succ_le_succ i.isLt.le)) / P b := h
    _ = _ := by
      rw [mul_div_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hp' := (P_pos_of_strictlySorted (hb.takePrefix (Nat.succ_le_succ i.isLt.le))).ne'
      unfold normalizedWeight relativeDeficiency faceWeight D
      rw [Nat.cast_sub (Nat.succ_le_succ i.isLt.le)]
      field_simp
      ring

theorem normalizedWeight_deficiency_centered {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) :
    1 + relativeDeficiency b =
      partialSum b (n + 1) * (Q b / P b) +
      ∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1)) *
        (relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) - relativeDeficiency b) := by
  have he : (∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1)) *
        (relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) - relativeDeficiency b)) =
      (∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1)) *
        relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le))) -
      (∑ i : Fin n, normalizedWeight b i * (partialSum b (n + 1) - partialSum b (i.val + 1))) *
        relativeDeficiency b := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, normalizedWeight_dilation hb]
  have h := normalizedWeight_deficiency hb
  rw [Nat.cast_succ] at h
  linear_combination h

theorem normalizedWeight_translation_eliminate {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) :
    (1 + relativeDeficiency b) * (∑ i : Fin n, normalizedWeight b i *
      (((n + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ))) =
      1 - ((n + 1 : ℕ) : ℝ) / partialSum b (n + 1) * (1 + relativeDeficiency b) +
      ∑ i : Fin n, normalizedWeight b i *
        (((i.val + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * partialSum b (i.val + 1) / partialSum b (n + 1)) *
        (relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) - relativeDeficiency b) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let I (i : Fin n) : ℝ := ((i.val + 1 : ℕ) : ℝ)
  let B := partialSum b (n + 1)
  let A (i : Fin n) := partialSum b (i.val + 1)
  let w := normalizedWeight b
  let r := relativeDeficiency b
  let ri (i : Fin n) := relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le))
  let q := Q b / P b
  have hB : 0 < B := partialSum_pos_of_positive hb.1 le_rfl (Nat.succ_pos _)
  have hTrans : 1 = N * q + (1 + r) * (∑ i : Fin n, w i * (N - I i)) +
      ∑ i : Fin n, w i * (N - I i) * (ri i - r) := by
    calc
      _ = N * q + ∑ i : Fin n, w i * (N - I i) * (1 + ri i) := normalizedWeight_translation hb
      _ = _ := by
        rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hCenter : 1 + r = B * q + ∑ i : Fin n, w i * (B - A i) * (ri i - r) :=
    normalizedWeight_deficiency_centered hb
  have hQ : N / B * (1 + r) = N * q + N / B * (∑ i : Fin n, w i * (B - A i) * (ri i - r)) := by
    rw [hCenter]
    field_simp
  have hCoeff : (∑ i : Fin n, w i * (I i - N * A i / B) * (ri i - r)) =
      N / B * (∑ i : Fin n, w i * (B - A i) * (ri i - r)) -
        ∑ i : Fin n, w i * (N - I i) * (ri i - r) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    ring
  change (1 + r) * (∑ i : Fin n, w i * (N - I i)) =
    1 - N / B * (1 + r) + ∑ i : Fin n, w i * (I i - N * A i / B) * (ri i - r)
  rw [hCoeff]
  linarith only [hTrans, hQ]

namespace Path

theorem entries_zero {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) : p.entries 0 = a := by
  rw [entries, zero_smul, add_zero]

theorem strictlySorted_entries {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T)
    (ha : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) : StrictlySorted (p.entries t) := by
  rcases ht.1.eq_or_lt with he | he
  · rw [← he, entries_zero]
    exact ha
  · exact (p.ordered t ⟨he, ht.2⟩).1

theorem velocity_pos {n j : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) (hj : j ≤ n) (hj0 : 0 < j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < p.velocity j t := by
  rcases ht.1.eq_or_lt with he | ht0
  · rw [← he, p.velocity_at_zero hj]
    exact rowScale_pos ha'.1 hj hj0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    have hm := p.motion ha ha' hj hj0 ⟨ht0, ht.2⟩
    refine pos_of_mul_pos_left ?_ hm.2.le
    rw [hm.1]
    exact mul_pos (by positivity) (P_pos_of_strictlySorted ((p.strictlySorted_entries ha' ht).takePrefix hj))

theorem relativeDeficiency_eq {n j : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) (hj : j ≤ n) (hj0 : 0 < j) {t : ℝ} (ht : t ∈ Icc 0 T) :
    relativeDeficiency (takePrefix (p.entries t) hj) = 2 * t / p.velocity j t := by
  unfold relativeDeficiency
  rcases ht.1.eq_or_lt with he | ht0
  · rw [← he, entries_zero, ha.2 j hj0 hj, mul_zero, zero_div, zero_div]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    have hp := P_pos_of_strictlySorted ((p.strictlySorted_entries ha' ht).takePrefix hj)
    rw [div_eq_div_iff hp.ne' (p.velocity_pos ha ha' hj hj0 ht).ne', mul_comm (D _)]
    exact (p.motion ha ha' hj hj0 ⟨ht0, ht.2⟩).1

theorem relativeDeficiency_eq_top {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    relativeDeficiency (p.entries t) = 2 * t / p.velocity (n + 1) t :=
  p.relativeDeficiency_eq ha ha' le_rfl (Nat.succ_pos n) ht

/-- Equation (5.2) with positions doubled as in (5.1). -/
theorem weights_dilation {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ i : Fin n, normalizedWeight (p.entries t) i * (2 * p.position (n + 1) t - 2 * p.position (i.val + 1) t)) =
      2 * (n : ℝ) := by
  rw [← normalizedWeight_dilation (p.strictlySorted_entries ha' ht), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold position
  ring

/-- Equation (5.3) in the undoubled row positions, including its value at zero. -/
theorem weights_translation_closed {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ i : Fin n, normalizedWeight (p.entries t) i * (((n + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ))) =
      p.velocity (n + 1) t / (p.velocity (n + 1) t + 2 * t) - ((n + 1 : ℕ) : ℝ) / p.position (n + 1) t +
      ∑ i : Fin n, normalizedWeight (p.entries t) i *
        (((i.val + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p.position (i.val + 1) t / p.position (n + 1) t) *
        (2 * t * (p.velocity (n + 1) t - p.velocity (i.val + 1) t) /
          ((p.velocity (n + 1) t + 2 * t) * p.velocity (i.val + 1) t)) := by
  let b := p.entries t
  let v := p.velocity (n + 1) t
  let vi (i : Fin n) := p.velocity (i.val + 1) t
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let B := p.position (n + 1) t
  let r := relativeDeficiency b
  have ht' := ht
  have hb := p.strictlySorted_entries ha' ht'
  have hv : 0 < v := p.velocity_pos ha ha' le_rfl (Nat.succ_pos n) ht'
  have hv' (i : Fin n) : 0 < vi i := p.velocity_pos ha ha' (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _) ht'
  have hv2 : 0 < v + 2*t := by linarith [ht.1]
  have hr : r = 2 * t / v := p.relativeDeficiency_eq_top ha ha' ht'
  have hri (i : Fin n) : relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) = 2 * t / vi i :=
    p.relativeDeficiency_eq ha ha' (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _) ht'
  have hrpos : 0 < 1 + r := by
    rw [hr]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (by norm_num) ht.1) hv.le)
  have he := normalizedWeight_translation_eliminate hb
  have hTerm : (1 + r) * (v / (v + 2*t) - N/B) = 1 - N/B*(1+r) := by
    rw [hr]
    field_simp [hv.ne', hv2.ne']
  apply mul_left_cancel₀ hrpos.ne'
  change _ = (1 + r) * ((v / (v + 2*t) - N/B) + _)
  rw [mul_add, hTerm]
  change (1 + relativeDeficiency b) *
      (∑ i : Fin n, normalizedWeight b i * (N - ((i.val + 1 : ℕ) : ℝ))) = _
  rw [he, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * (relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le)) - r) =
    (1 + r) * (_ * (2 * t * (v - vi i) / ((v + 2*t) * vi i)))
  rw [hr, hri]
  unfold position
  field_simp [hv.ne', hv2.ne', (hv' i).ne']

/-- Equation (5.3) expressed using the undoubled row positions. -/
theorem weights_translation {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∑ i : Fin n, normalizedWeight (p.entries t) i * (((n + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ))) =
      p.velocity (n + 1) t / (p.velocity (n + 1) t + 2 * t) - ((n + 1 : ℕ) : ℝ) / p.position (n + 1) t +
      ∑ i : Fin n, normalizedWeight (p.entries t) i *
        (((i.val + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p.position (i.val + 1) t / p.position (n + 1) t) *
        (2 * t * (p.velocity (n + 1) t - p.velocity (i.val + 1) t) /
          ((p.velocity (n + 1) t + 2 * t) * p.velocity (i.val + 1) t)) :=
  p.weights_translation_closed ha ha' (Ioc_subset_Icc_self ht)

end Path

end

end SJA
