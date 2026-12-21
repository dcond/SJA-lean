module

public import SJA.Auction.CoordinateShares
public import SJA.Sanity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Interval

namespace SJA.Auction

noncomputable section

/-- The second shortfall bound in the two-good market. -/
def twoGoodShortfall : ℝ := 1 + Real.sqrt 2

/-- The shortfall body for the package in the two-good example. -/
def twoGoodBody : Set (Coordinates 2) :=
  K (Fin.cons 1 fun _ => twoGoodShortfall)

theorem mem_twoGoodBody (x : Coordinates 2) :
    x ∈ twoGoodBody ↔
      x 0 ∈ Set.Icc 0 twoGoodShortfall ∧ x 1 ∈ Set.Icc 0 twoGoodShortfall ∧
        x 0 + x 1 ≤ 1 + twoGoodShortfall := by
  simpa only [twoGoodBody, Fin.cons_zero, show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
    Fin.cons_succ] using mem_K_two (Fin.cons 1 fun _ => twoGoodShortfall) x

private theorem twoGoodShortfall_bounds : 1 ≤ twoGoodShortfall ∧ twoGoodShortfall < 3 := by
  have hs : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
  have h₀ := Real.sqrt_nonneg (2 : ℝ)
  unfold twoGoodShortfall
  constructor <;> linarith

/-- The share sent to the left edge in the paper's explicit matching. -/
def leftShare (s t : ℝ) : ℝ :=
  if t ≤ 1 then
    if s ≤ 1 then 1 / 2 else (twoGoodShortfall - s) / 2
  else
    if s ≤ 1 then 1 - (twoGoodShortfall - t) / 2 else 1 / 2

private theorem measurable_leftShare : Measurable (fun p : ℝ × ℝ => leftShare p.1 p.2) := by
  unfold leftShare
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 1} := measurableSet_le measurable_fst measurable_const
  have ht : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 1} := measurableSet_le measurable_snd measurable_const
  apply Measurable.ite ht
  · exact Measurable.ite hs measurable_const ((measurable_const.sub measurable_fst).div_const _)
  · exact Measurable.ite hs (measurable_const.sub ((measurable_const.sub measurable_snd).div_const _))
      measurable_const

private theorem leftShare_mem_Icc {s t : ℝ}
    (hs : s ∈ Set.Icc 0 twoGoodShortfall) (ht : t ∈ Set.Icc 0 twoGoodShortfall) :
    leftShare s t ∈ Set.Icc 0 1 := by
  have hb := twoGoodShortfall_bounds.2
  unfold leftShare
  split_ifs with ht₁ hs₁ hs₁ <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

private theorem leftShare_add_swap (s t : ℝ) : leftShare s t + leftShare t s = 1 := by
  by_cases hs : s ≤ 1 <;> by_cases ht : t ≤ 1 <;> simp [leftShare, hs, ht] <;> ring

private theorem leftShare_row_integral {t : ℝ} (ht : t ∈ Set.Icc 0 twoGoodShortfall) :
    let r := min twoGoodShortfall (1 + twoGoodShortfall - t)
    (∫ s in (0 : ℝ)..r, leftShare s t) = 1 := by
  let r := min twoGoodShortfall (1 + twoGoodShortfall - t)
  have hr₁ : 1 ≤ r := le_min twoGoodShortfall_bounds.1 (by linarith [ht.2])
  have hmeas : Measurable (fun s : ℝ => leftShare s t) :=
    measurable_leftShare.comp (measurable_id.prodMk measurable_const)
  have hInt (a b : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ twoGoodShortfall) :
      IntervalIntegrable (fun s => leftShare s t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with s hs
    have h := leftShare_mem_Icc ⟨ha.trans hs.1.le, hs.2.trans hb⟩ ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 1 zero_le_one le_rfl twoGoodShortfall_bounds.1)
    (hInt 1 r hr₁ zero_le_one (min_le_left _ _))
  change (∫ s in (0 : ℝ)..r, leftShare s t) = _
  rw [← hsplit]
  by_cases ht₁ : t ≤ 1
  · have hR : r = twoGoodShortfall := min_eq_left (by linarith)
    rw [hR]
    have h₀ : (∫ s in (0 : ℝ)..1, leftShare s t) = ∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ) / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [leftShare, ht₁, hs.2]
    have h₁ : (∫ s in (1 : ℝ)..twoGoodShortfall, leftShare s t) =
        ∫ s in (1 : ℝ)..twoGoodShortfall, (twoGoodShortfall - s) / 2 := by
      rw [intervalIntegral.integral_of_le twoGoodShortfall_bounds.1,
        intervalIntegral.integral_of_le twoGoodShortfall_bounds.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [leftShare, ht₁, hs.1.not_ge]
    rw [h₀, h₁, intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral.integral_sub
        (f := fun _ : ℝ => twoGoodShortfall) (g := fun s : ℝ => s)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, sub_zero, one_mul]
    unfold twoGoodShortfall
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have hR : r = 1 + twoGoodShortfall - t := min_eq_right (by linarith)
    have h₀ : (∫ s in (0 : ℝ)..1, leftShare s t) =
        ∫ _ : ℝ in (0 : ℝ)..1, 1 - (twoGoodShortfall - t) / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [leftShare, ht₁, hs.2]
    have h₁ : (∫ s in (1 : ℝ)..r, leftShare s t) = ∫ _ : ℝ in (1 : ℝ)..r, (1 : ℝ) / 2 := by
      rw [intervalIntegral.integral_of_le hr₁, intervalIntegral.integral_of_le hr₁]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [leftShare, ht₁, hs.1.not_ge]
    rw [h₀, h₁, intervalIntegral.integral_const, intervalIntegral.integral_const, hR]
    change (1 - 0) * (1 - (twoGoodShortfall - t) / 2) + ((1 + twoGoodShortfall - t) - 1) * (1 / 2) = 1
    ring

private theorem mem_twoGoodBody_oriented (i : Fin 2) (x : Coordinates 2) :
    x ∈ twoGoodBody ↔ x i ∈ Set.Icc 0 twoGoodShortfall ∧
      x (i.succAbove 0) ∈ Set.Icc 0 twoGoodShortfall ∧
      x i + x (i.succAbove 0) ≤ 1 + twoGoodShortfall := by
  fin_cases i
  · exact mem_twoGoodBody x
  · change x ∈ twoGoodBody ↔ x 1 ∈ _ ∧ x 0 ∈ _ ∧ x 1 + x 0 ≤ _
    rw [mem_twoGoodBody, add_comm (x 1)]
    tauto

private theorem mem_twoGood_projection (i : Fin 2) (y : Coordinates 1) :
    y ∈ dropCoordinate i '' twoGoodBody ↔ y 0 ∈ Set.Icc 0 twoGoodShortfall := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((mem_twoGoodBody_oriented i x).1 hx).2.1
  · intro hy
    refine ⟨fibrePoint i y 0, (mem_twoGoodBody_oriented i _).2 ?_, dropCoordinate_fibrePoint _ _ _⟩
    rw [fibrePoint_apply_same, fibrePoint_apply_succAbove, zero_add]
    have hb := twoGoodShortfall_bounds.1
    exact ⟨⟨le_rfl, by linarith⟩, hy, by linarith [hy.2]⟩

private def twoGoodShare (i : Fin 2) (x : Coordinates 2) : ℝ≥0∞ :=
  ENNReal.ofReal (leftShare (x i) (x (i.succAbove 0)))

private theorem twoGoodShare_row (i : Fin 2) (y : Coordinates 1)
    (hy : y 0 ∈ Set.Icc 0 twoGoodShortfall) :
    fibreShare twoGoodBody i (twoGoodShare i) y = 1 := by
  let r := min twoGoodShortfall (1 + twoGoodShortfall - y 0)
  have hr : 0 ≤ r := le_min (by linarith [twoGoodShortfall_bounds.1]) (by linarith [hy.2])
  have hset : (fun t : ℝ => fibrePoint i y t) ⁻¹' twoGoodBody = Set.Icc 0 r := by
    ext t
    change fibrePoint i y t ∈ twoGoodBody ↔ t ∈ Set.Icc 0 r
    rw [mem_twoGoodBody_oriented, fibrePoint_apply_same, fibrePoint_apply_succAbove]
    simp only [hy, true_and, Set.mem_Icc, r, le_min_iff, le_sub_iff_add_le]
    tauto
  have hmeas : Measurable (fun t : ℝ => leftShare t (y 0)) :=
    measurable_leftShare.comp (measurable_id.prodMk measurable_const)
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hbound : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Icc 0 r)),
      leftShare t (y 0) ∈ Set.Icc 0 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc (μ := (volume : Measure ℝ))] with t ht
    exact leftShare_mem_Icc ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hy
  have hInt : IntegrableOn (fun t : ℝ => leftShare t (y 0)) (Set.Icc 0 r) volume :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (hbound.mono fun t ht => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2)
  unfold fibreShare
  rw [hset]
  simp only [twoGoodShare, fibrePoint_apply_same, fibrePoint_apply_succAbove]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (hbound.mono fun _ ht => ht.1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    leftShare_row_integral hy, ENNReal.ofReal_one]

/-- The piecewise shares in the two-good example send unit mass to each
row and column of the shortfall body. -/
theorem two_good_explicit_coordinate_plan : CoordinatePlan twoGoodBody 1 := by
  apply (coordinatePlan_iff_fibreShares (show IsCompact twoGoodBody from isCompact_K _) ENNReal.one_ne_top).2
  refine ⟨twoGoodShare, fun i => ?_, ?_, fun i => ?_⟩
  · have hm : Measurable (fun x : Coordinates 2 => (x i, x (i.succAbove 0))) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove 0))
    exact (measurable_leftShare.comp hm).ennreal_ofReal
  · simp only [one_smul]
    have hB : MeasurableSet twoGoodBody := (isClosed_K _).measurableSet
    filter_upwards [ae_restrict_mem hB (μ := (volume : Measure (Coordinates 2)))] with x hx
    obtain ⟨h₀, h₁, _⟩ := (mem_twoGoodBody x).1 hx
    rw [Fin.sum_univ_two]
    change ENNReal.ofReal (leftShare (x 0) (x 1)) + ENNReal.ofReal (leftShare (x 1) (x 0)) = _
    rw [← ENNReal.ofReal_add (leftShare_mem_Icc h₀ h₁).1 (leftShare_mem_Icc h₁ h₀).1,
      leftShare_add_swap, ENNReal.ofReal_one]
  · filter_upwards [] with y
    by_cases hy : y ∈ dropCoordinate i '' twoGoodBody
    · rw [one_mul, indicator_of_mem hy]
      exact twoGoodShare_row i y ((mem_twoGood_projection i y).1 hy)
    · have hset : (fun t : ℝ => fibrePoint i y t) ⁻¹' twoGoodBody = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun t ht =>
          hy ⟨fibrePoint i y t, ht, dropCoordinate_fibrePoint i y t⟩
      rw [one_mul, indicator_of_notMem hy, fibreShare, hset, setLIntegral_empty]

end

end SJA.Auction
