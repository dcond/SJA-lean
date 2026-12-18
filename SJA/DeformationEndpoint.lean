module

public import SJA.WeightedDeficiency
public import SJA.VariationCorollaries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SJA

noncomputable section

theorem dropCoordinate_image_K_eq_sliceK_zero {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    dropCoordinate i '' K a = sliceK a i 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply mem_K_of_coordinate_le hx
    · intro j
      change (0 : ℝ) ≤ (@Fin.insertNth n (fun _ => ℝ) i 0 (dropCoordinate i x)) j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
      · simp
      · simpa only [Fin.insertNth_apply_succAbove, dropCoordinate] using hx.1 (i.succAbove k)
    · intro j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
      · simpa only [Fin.insertNth_apply_same] using hx.1 j
      · simp only [Fin.insertNth_apply_succAbove, dropCoordinate]
        exact le_rfl
  · intro hy
    refine ⟨@Fin.insertNth n (fun _ => ℝ) i 0 y, hy, ?_⟩
    funext j
    exact @Fin.insertNth_apply_succAbove n (fun _ => ℝ) i 0 y j

private theorem mem_sliceK_last {n : ℕ} {a : Coordinates (n + 1)} {t : ℝ} {y : Coordinates n} :
    y ∈ sliceK a (Fin.last n) t ↔ Fin.snoc y t ∈ K a := by
  unfold sliceK
  rw [mem_ofPred_eq, Fin.insertNth_last']

private theorem dropCoordinate_zero_snoc {n : ℕ} (y : Coordinates (n + 1)) (t : ℝ) :
    dropCoordinate 0 (Fin.snoc y t) = Fin.snoc (dropCoordinate 0 y) t := by
  funext i
  unfold dropCoordinate
  simp only [Fin.succAbove_zero]
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    have he : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [he, Fin.snoc_castSucc]

/-- Project a horizontal section by dropping its first remaining coordinate. -/
theorem dropCoordinate_zero_image_sliceK_last {n : ℕ} (a : Coordinates (n + 2))
    (ha : ∀ i, 0 ≤ a i) (t : ℝ) :
    dropCoordinate 0 '' sliceK a (Fin.last (n + 1)) t =
      sliceK (fun i : Fin (n + 1) => a i.succ) (Fin.last n) t := by
  ext z
  rw [mem_sliceK_last, ← dropCoordinate_image_K a ha (0 : Fin (n + 2))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Fin.snoc y t, mem_sliceK_last.1 hy, dropCoordinate_zero_snoc y t⟩
  · rintro ⟨x, hx, hxz⟩
    let y : Coordinates (n + 1) := fun i => x i.castSucc
    have ht : x (Fin.last (n + 1)) = t := by
      simpa only [dropCoordinate, Fin.succAbove_zero, Fin.succ_last, Fin.snoc_last] using
        congrFun hxz (Fin.last n)
    have he : Fin.snoc y t = x := by
      funext i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using ht.symm
      | cast i => exact @Fin.snoc_castSucc (n + 1) (fun _ => ℝ) t y i
    rw [← he, dropCoordinate_zero_snoc] at hxz
    exact ⟨y, mem_sliceK_last.2 (he ▸ hx), @Fin.snoc_left_injective n (fun _ => ℝ) t _ _ hxz⟩

private theorem integral_cylinder_deformation (f g : ℝ → ℝ) (c L : ℝ) (hL : 0 ≤ L)
    (hzero : ∀ t ∉ Icc 0 (1 + L), f t = 0)
    (hbase : ∀ t ∈ Icc 0 1, f t = c)
    (hsection : ∀ y ∈ Icc 0 L, f (1 + y) = g y)
    (hg : ContinuousOn g (Icc 0 L)) :
    (∫ t, f t) = c + ∫ y in 0..L, g y := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h1L : (1 : ℝ) ≤ 1 + L := le_add_of_nonneg_right hL
  have h0L : (0 : ℝ) ≤ 1 + L := h01.trans h1L
  have hbase' : ContinuousOn f (Icc 0 1) := continuousOn_const.congr hbase
  have hsection' : ContinuousOn f (Icc 1 (1 + L)) := by
    have hc : Continuous (fun t : ℝ => t - 1) := continuous_id.sub continuous_const
    apply (hg.comp hc.continuousOn ?_).congr
    · intro t ht
      have hm : t - 1 ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [add_sub_cancel, Function.comp_apply] using hsection _ hm
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : (∫ t in (0 : ℝ)..1, f t) = c := by
    calc
      _ = ∫ _t in (0 : ℝ)..1, c :=
        intervalIntegral.integral_congr (by rwa [uIcc_of_le h01])
      _ = c := by simp
  have h1 : (∫ t in (1 : ℝ)..1 + L, f t) = ∫ y in 0..L, g y := by
    rw [← show (∫ y in (0 : ℝ)..L, f (1 + y)) = ∫ t in (1 : ℝ)..1 + L, f t from by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := L) f 1]
    exact intervalIntegral.integral_congr (by rwa [uIcc_of_le hL])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0L,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hbase'.intervalIntegrable_of_Icc h01) (hsection'.intervalIntegrable_of_Icc h1L), h0, h1]

/-- Lemma 4.2 for a prefix of length `n + 1`. The hypothesis at index zero
is the normalization that the first entry of the base list is one. -/
theorem phi_one_eq_append_D {n : ℕ} {a b : Coordinates (n + 1)} (ha : StrictlySorted a)
    (hb : OrderedDeformation a b) (hshift : ∀ j ≤ n, partialSum b j = partialSum a (j + 1) - 1) :
    Phi a 1 b = D (Fin.snoc a (b (Fin.last n))) := by
  let L := deformationLoss a b (n + 1)
  let c := b (Fin.last n)
  let A : Coordinates (n + 2) := Fin.snoc a c
  let T : Coordinates (n + 1) := fun i => A i.succ
  have hL : 0 ≤ L := deformationLoss_nonneg hb le_rfl
  have hc : c = 1 + L := by
    change c = 1 + (partialSum b (n + 1) - partialSum a (n + 1))
    have h := partialSum_add_entry b (Fin.last n)
    simp only [Fin.val_last, hshift n le_rfl] at h
    unfold c
    linarith
  have hA : Sorted A := sorted_snoc ha.sorted (hb.2 (Fin.last n)).le
  have hshift' (j : ℕ) (hj : j ≤ n + 1) : partialSum b j = partialSum A (j + 1) - 1 := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · have h := hshift j (Nat.le_of_lt_succ hj)
      rw [show partialSum A (j + 1) = partialSum a (j + 1) from partialSum_append_prefix a c hj]
      exact h
    · change _ = partialSum (Fin.snoc a c) (n + 2) - 1
      rw [partialSum_snoc_top, hc]
      unfold L deformationLoss
      ring
  have hBA (j : ℕ) (hj : j ≤ n + 1) : partialSum a j ≤ partialSum b j :=
    sub_nonneg.1 (deformationLoss_nonneg hb hj)
  have heb : fromPartialSums (n + 1) (partialSum b) = b := by
    funext i
    change partialSum b (i.val + 1) - partialSum b i.val = b i
    rw [partialSum_add_entry b i, add_sub_cancel_left]
  let F (t : ℝ) := sliceK A (Fin.last (n + 1)) t
  have hbase (t : ℝ) (ht : t ∈ Icc 0 1) : F t = K b := by
    change sliceK (Fin.snoc a c) _ t = _
    rw [slice_append_eq_cylinder a c (partialSum b) hshift' hBA ht, heb]
  have hsection (y : ℝ) (hy : y ∈ Icc 0 L) : F (1 + y) = K (deformedList a b y) :=
    slice_append_eq_deformation a c (partialSum b) hshift' hy.1 hy.2 _
  have hempty (t : ℝ) (ht : t ∉ Icc 0 (1 + L)) : F t = ∅ := by
    apply sliceK_eq_empty_of_notMem_Icc
    change t ∉ Icc 0 (partialSum (Fin.snoc a c) (n + 2) - partialSum (Fin.snoc a c) (n + 1))
    rwa [partialSum_snoc_top, partialSum_append_prefix a c le_rfl, add_sub_cancel_left, hc]
  have hV : V A = V b + ∫ y in 0..L, V (deformedList a b y) := by
    rw [volume_K_eq_integral_slice A (Fin.last (n + 1))]
    refine integral_cylinder_deformation _ _ _ _ hL ?_ ?_ ?_ ?_
    · intro t ht
      change (volume (F t)).toReal = 0
      simp only [hempty t ht, measure_empty, ENNReal.toReal_zero]
    · intro t ht
      change (volume (F t)).toReal = V b
      rw [hbase t ht, V]
    · intro y hy
      change (volume (F (1 + y))).toReal = V (deformedList a b y)
      rw [hsection y hy, V]
    · exact (continuousOn_deformedList_comp ha hb (continuousOn_V_sorted _)).mono fun _ h => h.1
  have hvert : V T = V b := by
    have he := hbase 0 ⟨le_rfl, zero_le_one⟩
    change sliceK A (Fin.last (n + 1)) 0 = K b at he
    rw [← dropCoordinate_image_K_eq_sliceK_zero, dropCoordinate_image_K A hA.1] at he
    exact congrArg (fun s : Set (Coordinates (n + 1)) => (volume s).toReal) he
  have hproj (t : ℝ) : sliceK T (Fin.last n) t = dropCoordinate 0 '' F t :=
    (dropCoordinate_zero_image_sliceK_last A hA.1 t).symm
  have hH : ((n + 1 : ℕ) : ℝ) * V T = P b + ∫ y in 0..L, P (deformedList a b y) := by
    rw [volume_K_eq_integral_slice T (Fin.last n), ← integral_const_mul]
    refine integral_cylinder_deformation _ _ _ _ hL ?_ ?_ ?_ ?_
    · intro t ht
      rw [hproj, hempty t ht]
      simp
    · intro t ht
      rw [hproj, hbase t ht, dropCoordinate_image_K b hb.1.sorted.1, P_eq_mul_V_tail b hb.1.sorted.1]
      push_cast
      rfl
    · intro y hy
      have hs := (strictlySorted_deformedList ha hb hy.1).sorted.1
      rw [hproj, hsection y hy, dropCoordinate_image_K _ hs, P_eq_mul_V_tail _ hs]
      push_cast
      rfl
    · exact (continuousOn_deformedList_comp ha hb (continuousOn_P_sorted _)).mono fun _ h => h.1
  have hP : P A = V b + (P b + ∫ y in 0..L, P (deformedList a b y)) := by
    rw [P_eq_mul_V_tail A hA.1]
    change (((n + 1 : ℕ) : ℝ) + 1) * V T = _
    rw [Nat.cast_succ]
    have hH' : ((n : ℝ) + 1) * V T = P b + ∫ y in 0..L, P (deformedList a b y) := by
      simpa only [Nat.cast_succ] using hH
    linarith only [hH', hvert]
  have hv : IntervalIntegrable (fun y => V (deformedList a b y)) volume 0 L :=
    ((continuousOn_deformedList_comp ha hb (continuousOn_V_sorted _)).mono
    (fun (_ : ℝ) (h : _ ∈ Icc 0 L) => h.1)).intervalIntegrable_of_Icc hL
  have hp : IntervalIntegrable (fun y => P (deformedList a b y)) volume 0 L :=
    ((continuousOn_deformedList_comp ha hb (continuousOn_P_sorted _)).mono
    (fun (_ : ℝ) (h : _ ∈ Icc 0 L) => h.1)).intervalIntegrable_of_Icc hL
  change (∫ y in 0..L, D (deformedList a b y)) - (1 : ℝ)^2 * P b = V A - P A
  simp only [D, one_pow, one_mul]
  rw [intervalIntegral.integral_sub hv hp, hV, hP]
  ring

end

end SJA
