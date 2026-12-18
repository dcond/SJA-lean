module

public import SJA.Statement
import SJA.Slices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset MeasureTheory Set
open scoped BigOperators ENNReal Interval

public section

namespace SJA

private theorem partialSum_mono {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 ≤ a i) :
    Monotone (partialSum a) := by
  intro j k hjk
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < j
  · simp [hi, lt_of_lt_of_le hi hjk]
  · simp only [ite_eq_right hi]
    split_ifs <;> first | exact ha i | exact le_rfl

theorem partialSum_tail {n : ℕ} (a : Coordinates (n + 1)) (j : ℕ) :
    partialSum a (j + 1) = a 0 + partialSum (fun i : Fin n => a i.succ) j := by
  simp [partialSum, Fin.sum_univ_succ]

private theorem tail_caps {n k : ℕ} (a : Coordinates (n + 1)) (hk : k ≤ n) :
    partialSum a (n + 1) - partialSum a (n + 1 - k) =
      partialSum (fun i : Fin n => a i.succ) n -
        partialSum (fun i : Fin n => a i.succ) (n - k) := by
  have he : n + 1 - k = (n - k) + 1 := by omega
  rw [he, partialSum_tail a n, partialSum_tail a (n - k)]
  ring

/-- Equation (2.3). The projection forgets any chosen coordinate. -/
theorem dropCoordinate_image_K {n : ℕ} (a : Coordinates (n + 1))
    (ha : ∀ j, 0 ≤ a j) (i : Fin (n + 1)) :
    dropCoordinate i '' K a = K (fun j : Fin n => a j.succ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun j => hx.1 _, fun J => ?_⟩
    have hs := hx.2 (J.map i.succAboveEmb)
    rw [Finset.sum_map, Finset.card_map, tail_caps a (card_finset_fin_le J)] at hs
    exact hs
  · intro hy
    refine ⟨@Fin.insertNth n (fun _ => ℝ) i 0 y, ⟨?_, ?_⟩, ?_⟩
    · intro j
      rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
      · simp
      · simpa only [Fin.insertNth_apply_succAbove] using hy.1 k
    · intro I
      let J : Finset (Fin n) := Finset.univ.filter (fun j => i.succAbove j ∈ I)
      have hJ : J.map i.succAboveEmb = I.erase i := map_succAbove_filter i I
      have hcard : J.card ≤ I.card := by
        rw [← Finset.card_map (f := i.succAboveEmb), hJ]
        exact Finset.card_erase_le
      rw [← Finset.sum_erase I (@Fin.insertNth_apply_same n (fun _ => ℝ) i 0 y), ← hJ,
        Finset.sum_map]
      simp only [Fin.coe_succAboveEmb, Fin.insertNth_apply_succAbove]
      have hbound := hy.2 J
      rw [← tail_caps a (card_finset_fin_le J)] at hbound
      exact hbound.trans (sub_le_sub_left (partialSum_mono ha (by omega)) _)
    · funext j
      simp [dropCoordinate]

theorem P_eq_mul_V_tail {n : ℕ} (a : Coordinates (n + 1)) (ha : ∀ i, 0 ≤ a i) :
    P a = (n + 1 : ℝ) * V (fun i : Fin n => a i.succ) := by
  simp [P, V, dropCoordinate_image_K, ha, nsmul_eq_mul]

theorem V_zero (a : Coordinates 0) : V a = 1 := by
  have hK : K a = univ := by
    ext x
    refine iff_true_intro ⟨isEmptyElim, fun I => ?_⟩
    rw [Finset.eq_empty_of_isEmpty I]
    simp
  simp [V, hK, volume_pi]

private theorem K_one (a : Coordinates 1) : K a = Icc 0 a := by
  ext x
  simp only [K, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  constructor
  · intro hx
    refine ⟨hx.1, fun i => ?_⟩
    have h := hx.2 {i}
    fin_cases i
    simpa [partialSum, Fin.sum_univ_one] using h
  · rintro ⟨hn, ha⟩
    refine ⟨hn, fun I => ?_⟩
    have hI : I = ∅ ∨ I = {0} := (by decide : ∀ J : Finset (Fin 1), J = ∅ ∨ J = {0}) I
    rcases hI with rfl | rfl
    · simp
    · simpa [partialSum, Fin.sum_univ_one] using ha 0

theorem V_one (a : Coordinates 1) (ha : 0 ≤ a 0) : V a = a 0 := by
  rw [V, K_one, Real.volume_Icc_pi_toReal]
  · simp
  · intro i
    fin_cases i
    exact ha

theorem P_one (a : Coordinates 1) (ha : 0 ≤ a 0) : P a = 1 := by
  rw [P_eq_mul_V_tail a, V_zero]
  · norm_num
  · intro i
    fin_cases i
    exact ha

theorem D_one (a : Coordinates 1) (ha : 0 ≤ a 0) : D a = a 0 - 1 := by
  rw [D, V_one a ha, P_one a ha]

private theorem mem_K_two (a x : Coordinates 2) :
    x ∈ K a ↔ x 0 ∈ Icc 0 (a 1) ∧ x 1 ∈ Icc 0 (a 1) ∧
      x 0 + x 1 ≤ a 0 + a 1 := by
  have hsingle (i : Fin 2) : (∑ j ∈ ({i} : Finset (Fin 2)), x j) ≤
      partialSum a 2 - partialSum a (2 - ({i} : Finset (Fin 2)).card) ↔ x i ≤ a 1 := by
    simp [partialSum, Fin.sum_univ_two]
  have hfull : (∑ j ∈ (Finset.univ : Finset (Fin 2)), x j) ≤
      partialSum a 2 - partialSum a (2 - (Finset.univ : Finset (Fin 2)).card) ↔
        x 0 + x 1 ≤ a 0 + a 1 := by
    simp [partialSum, Fin.sum_univ_two]
  constructor
  · intro h
    exact ⟨⟨h.1 0, (hsingle 0).1 (h.2 _)⟩, ⟨h.1 1, (hsingle 1).1 (h.2 _)⟩,
      hfull.1 (h.2 _)⟩
  · rintro ⟨hx, hy, hs⟩
    constructor
    · intro i
      fin_cases i
      · exact hx.1
      · exact hy.1
    · intro I
      have hI : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = Finset.univ :=
        (by decide : ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ) I
      rcases hI with rfl | rfl | rfl | rfl
      · simp
      · exact (hsingle 0).2 hx.2
      · exact (hsingle 1).2 hy.2
      · exact hfull.2 hs

theorem V_two (a : Coordinates 2) (ha : 0 ≤ a 0) (hab : a 0 ≤ a 1) :
    V a = ((a 1)^2 + 2 * a 0 * a 1 - (a 0)^2) / 2 := by
  let A := a 0
  let B := a 1
  let E : Set (ℝ × ℝ) :=
    {z | z.1 ∈ Icc 0 B ∧ z.2 ∈ Icc 0 B ∧ z.1 + z.2 ≤ A + B}
  have hE : MeasurableSet E := by
    have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
    exact (measurable_fst measurableSet_Icc).inter
      ((measurable_snd measurableSet_Icc).inter (measurableSet_le hadd measurable_const))
  have hK : (MeasurableEquiv.finTwoArrow : Coordinates 2 ≃ᵐ ℝ × ℝ) ⁻¹' E = K a := by
    ext x
    exact (mem_K_two a x).symm
  have hmeasure : volume (K a) = (volume : Measure ℝ).prod volume E := by
    rw [← hK, (volume_preserving_finTwoArrow ℝ).measure_preimage hE.nullMeasurableSet]
    rfl
  let f : ℝ → ℝ := fun x => min B (A + B - x)
  have hslice (x : ℝ) : Prod.mk x ⁻¹' E =
      if x ∈ Icc 0 B then Icc 0 (f x) else ∅ := by
    split_ifs with hx
    · ext y
      change (x ∈ Icc 0 B ∧ y ∈ Icc 0 B ∧ x + y ≤ A + B) ↔ y ∈ Icc 0 (f x)
      simp only [hx, true_and, Set.mem_Icc, f, le_min_iff]
      constructor
      · rintro ⟨⟨hy, hb⟩, hs⟩
        exact ⟨hy, hb, by linarith⟩
      · rintro ⟨hy, hb, hs⟩
        exact ⟨⟨hy, hb⟩, by linarith⟩
    · ext y
      change (x ∈ Icc 0 B ∧ y ∈ Icc 0 B ∧ x + y ≤ A + B) ↔ y ∈ (∅ : Set ℝ)
      simp only [hx, false_and, Set.mem_empty_iff_false]
  have hfin (x : ℝ) : volume (Prod.mk x ⁻¹' E) ≠ ∞ := by
    rw [hslice x]
    split_ifs <;> simp [Real.volume_Icc]
  have hreal (x : ℝ) : (volume (Prod.mk x ⁻¹' E)).toReal = (Icc 0 B).indicator f x := by
    rw [hslice x]
    by_cases hx : x ∈ Icc 0 B
    · have hn : 0 ≤ f x := by
        dsimp [f]
        exact le_min (ha.trans hab) (by linarith [hx.2])
      simp [hx, Real.volume_Icc, ENNReal.toReal_ofReal hn]
    · simp [hx]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hab' : A ≤ B := hab
  have ha' : 0 ≤ A := ha
  have hleft : (∫ x in (0 : ℝ)..A, f x) = ∫ _ in (0 : ℝ)..A, B := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha']
    intro x hx
    exact min_eq_left (by dsimp [A, B] at *; linarith [hx.2])
  have hright : (∫ x in A..B, f x) = ∫ x in A..B, A + B - x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab']
    intro x hx
    exact min_eq_right (by linarith [hx.1])
  rw [V, hmeasure, Measure.prod_apply hE,
    ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
      (Filter.Eventually.of_forall fun x => (hfin x).lt_top),
    show (fun x => (volume (Prod.mk x ⁻¹' E)).toReal) = (Icc 0 B).indicator f from funext hreal,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha'.trans hab'),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 A)
      (hf.intervalIntegrable A B),
    hleft, hright, intervalIntegral.integral_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => A + B) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable A B),
    intervalIntegral.integral_const, integral_id]
  change (A - 0) * B + ((B - A) * (A + B) - (B^2 - A^2) / 2) = _
  ring

theorem P_two (a : Coordinates 2) (ha : 0 ≤ a 0) (hab : a 0 ≤ a 1) :
    P a = 2 * a 1 := by
  have hn : ∀ i, 0 ≤ a i := by
    intro i
    fin_cases i
    · exact ha
    · exact ha.trans hab
  rw [P_eq_mul_V_tail a hn, V_one _ (ha.trans hab)]
  norm_num

private theorem takePrefix_full {n : ℕ} (a : Coordinates n) : takePrefix a le_rfl = a := by
  funext i
  rfl

theorem calibrated_two_iff (a : Coordinates 2) (ha : a 0 = 1) (hab : a 0 ≤ a 1) :
    Calibrated a ↔ a 1 = 1 + Real.sqrt 2 := by
  have h0 : 0 ≤ a 0 := by linarith
  have hD : D a = ((a 1 - 1)^2 - 2) / 2 := by
    rw [D, V_two a h0 hab, P_two a h0 hab, ha]
    ring
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · intro hc
    have hz := hc.2 2 (by norm_num) le_rfl
    rw [takePrefix_full, hD] at hz
    have hb : 0 ≤ a 1 - 1 := by linarith
    have hsq : (a 1 - 1)^2 = (Real.sqrt 2)^2 := by linarith
    have he := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rw [abs_of_nonneg hb, abs_of_nonneg (Real.sqrt_nonneg _)] at he
    linarith
  · intro he
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact h0
      · exact h0.trans hab
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hab
      · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) hij)
      · exact le_rfl
    · intro j hj hj'
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl
      · have ha' : takePrefix a hj' 0 = 1 := ha
        rw [D_one _ (by linarith), ha', sub_self]
      · rw [takePrefix_full, hD, he]
        rw [show (1 + Real.sqrt 2 - 1) = Real.sqrt 2 by ring, hs]
        norm_num

/-- All three conclusions of Theorem 1.2 for the list `(1)`. -/
theorem strict_corners_one : StrictCornersAt 0 := by
  intro a ha _ _
  have hlast : a (Fin.last 0) = 1 := ha
  have hfirst (c : ℝ) : @Fin.snoc 1 (fun _ => ℝ) a c 0 = 1 := by
    change @Fin.snoc 1 (fun _ => ℝ) a c (0 : Fin 1).castSucc = 1
    rw [Fin.snoc_castSucc, ha]
  have hsecond (c : ℝ) : @Fin.snoc 1 (fun _ => ℝ) a c 1 = c := Fin.snoc_last _ _
  have horder (c : ℝ) (hc : 1 ≤ c) :
      @Fin.snoc 1 (fun _ => ℝ) a c 0 ≤ @Fin.snoc 1 (fun _ => ℝ) a c 1 := by
    rw [hfirst, hsecond]
    exact hc
  have hequiv (c : ℝ) (hc : 1 ≤ c) : Calibrated (Fin.snoc a c) ↔ c = 1 + Real.sqrt 2 := by
    rw [calibrated_two_iff _ (hfirst c) (horder c hc), hsecond]
  rw [hlast]
  refine ⟨?_, ?_, ?_⟩
  · rw [D, V_two _ (by rw [hfirst]; norm_num) (horder 1 le_rfl),
      P_two _ (by rw [hfirst]; norm_num) (horder 1 le_rfl), hfirst, hsecond]
    norm_num
  · have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hroot : 1 < 1 + Real.sqrt 2 := by linarith
    exact ⟨1 + Real.sqrt 2, ⟨hroot, (hequiv _ hroot.le).2 rfl⟩,
      fun c hc => (hequiv _ hc.1.le).1 hc.2⟩
  · intro c hc hcal
    rw [(hequiv c hc.le).1 hcal]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]

end SJA
