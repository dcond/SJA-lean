module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SJA

noncomputable section

/-- The positive radius in the infimum defining a line-charge threshold
can be minimized on a compact interval bounded away from zero. -/
theorem exists_min_line_charge_cost {G : ℝ → ℝ} {L a B τ : ℝ}
    (ha : 0 < a) (haL : a ≤ L) (hτ : 0 < τ)
    (hc : ContinuousOn G (Icc 0 L)) (hG : ∀ x ∈ Icc 0 L, 0 ≤ G x ∧ G x ≤ B) :
    ∃ r ∈ Icc (τ / (τ / a + B)) L, r ∈ Ioc 0 L ∧
      ∀ s ∈ Ioc 0 L, (τ + (∫ x in 0..r, G x)) / r ≤ (τ + (∫ x in 0..s, G x)) / s := by
  have hL := ha.le.trans haL
  have hB : 0 ≤ B := (hG 0 ⟨le_rfl, hL⟩).1.trans (hG 0 ⟨le_rfl, hL⟩).2
  let C := τ / a + B
  let d := τ / C
  let F (s : ℝ) := (τ + ∫ x in 0..s, G x) / s
  have hC : 0 < C := add_pos_of_pos_of_nonneg (div_pos hτ ha) hB
  have hd : 0 < d := div_pos hτ hC
  have hda : d ≤ a := by
    apply (div_le_iff₀ hC).2
    have he : a * (τ / a) = τ := by field_simp
    unfold C
    linarith only [he, mul_nonneg ha.le hB]
  have hi : IntervalIntegrable G volume 0 L := hc.intervalIntegrable_of_Icc hL
  have hcont : ContinuousOn (fun s => ∫ x in 0..s, G x) (Icc 0 L) := by
    rw [← uIcc_of_le hL]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hF : ContinuousOn F (Icc d L) :=
    ((continuousOn_const.add hcont).mono (Icc_subset_Icc_left hd.le)).div continuousOn_id
      (fun _ hx => (hd.trans_le hx.1).ne')
  obtain ⟨r, hr, hm⟩ := isCompact_Icc.exists_isMinOn ⟨a, hda, haL⟩ hF
  have hFa : F a ≤ C := by
    have hInt : (∫ x in 0..a, G x) ≤ a * B := by
      have h := intervalIntegral.integral_mono_on (μ := volume) ha.le
        ((hc.mono (Icc_subset_Icc_right haL)).intervalIntegrable_of_Icc ha.le)
        (intervalIntegrable_const (c := B)) (fun _ hx => (hG _ (Icc_subset_Icc_right haL hx)).2)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
    unfold F C
    apply (div_le_iff₀ ha).2
    have hEq : (τ / a + B) * a = τ + a * B := by field_simp
    rw [hEq]
    exact add_le_add le_rfl hInt
  refine ⟨r, hr, ⟨hd.trans_le hr.1, hr.2⟩, fun s hs => ?_⟩
  by_cases hds : d ≤ s
  · exact hm ⟨hds, hs.2⟩
  · have hCs : C ≤ τ / s := by
      apply (le_div_iff₀ hs.1).2
      have hdC : C * d = τ := by unfold d; field_simp
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge hds) hC.le).trans_eq hdC
    have hGint : 0 ≤ ∫ x in 0..s, G x :=
      intervalIntegral.integral_nonneg hs.1.le (fun x hx => (hG x (Icc_subset_Icc_right hs.2 hx)).1)
    have hCost : τ / s ≤ F s :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hGint) hs.1.le
    exact (hm (show a ∈ Icc d L from ⟨hda, haL⟩)).trans (hFa.trans (hCs.trans hCost))

/-- On a fibre, the integral of the positive part of a nonincreasing
function is the signed integral over an initial interval. -/
theorem integral_positivePart_exists_prefix {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn f (Icc 0 L)) (hm : AntitoneOn f (Icc 0 L)) :
    ∃ r ∈ Icc 0 L, (∫ x in 0..L, max (f x) 0) = ∫ x in 0..r, f x := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have htop : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hPos {r : ℝ} (hr : r ∈ Icc 0 L) (hn : ∀ x ∈ Icc 0 r, 0 ≤ f x) :
      (∫ x in 0..r, max (f x) 0) = ∫ x in 0..r, f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    exact fun x hx => max_eq_left (hn x hx)
  have hZero {r : ℝ} (hr : r ∈ Icc 0 L) (hn : ∀ x ∈ Icc r L, f x ≤ 0) :
      (∫ x in r..L, max (f x) 0) = 0 := by
    calc
      _ = ∫ _x in r..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hr.2]
        exact fun x hx => max_eq_right (hn x hx)
      _ = _ := intervalIntegral.integral_zero
  by_cases hn : f 0 ≤ 0
  · exact ⟨0, h0, (hZero h0 fun x hx => (hm h0 hx hx.1).trans hn).trans intervalIntegral.integral_same.symm⟩
  by_cases hp : 0 ≤ f L
  · exact ⟨L, htop, hPos htop fun x hx => hp.trans (hm hx htop hx.2)⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hL hc
    (show (0 : ℝ) ∈ Icc (f L) (f 0) from ⟨(lt_of_not_ge hp).le, (lt_of_not_ge hn).le⟩)
  have hClip : ContinuousOn (fun x => max (f x) 0) (Icc 0 L) := hc.sup continuousOn_const
  have hi₁ : IntervalIntegrable (fun x => max (f x) 0) volume 0 r :=
    (hClip.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
  have hi₂ : IntervalIntegrable (fun x => max (f x) 0) volume r L :=
    (hClip.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
  refine ⟨r, hr, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    hPos hr (fun x hx => he ▸ hm (Icc_subset_Icc_right hr.2 hx) hr hx.2),
    hZero hr (fun x hx => he ▸ hm hr (Icc_subset_Icc_left hr.1 hx) hx.1), add_zero]

/-- If the prefix integrals of the signed charge have attained maximum
`τ`, the positive charge divided by `τ` integrates to one. -/
theorem integral_line_charge_eq_one {G : ℝ → ℝ} {L κ τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ)
    (hc : ContinuousOn G (Icc 0 L)) (hm : MonotoneOn G (Icc 0 L))
    (hbound : ∀ r ∈ Icc 0 L, (∫ x in 0..r, κ - G x) ≤ τ)
    (hatt : ∃ r ∈ Icc 0 L, (∫ x in 0..r, κ - G x) = τ) :
    (∫ x in 0..L, max (κ - G x) 0 / τ) = 1 := by
  let f (x : ℝ) := κ - G x
  let fpos (x : ℝ) := max (f x) 0
  have hf : ContinuousOn f (Icc 0 L) := continuousOn_const.sub hc
  have hfpos : ContinuousOn fpos (Icc 0 L) := hf.sup continuousOn_const
  have hanti : AntitoneOn f (Icc 0 L) :=
    fun _ hx _ hy hxy => sub_le_sub_left (hm hx hy hxy) _
  have hUpper : (∫ x in 0..L, fpos x) ≤ τ := by
    obtain ⟨r, hr, he⟩ := integral_positivePart_exists_prefix hL hf hanti
    rw [show (∫ x in 0..L, fpos x) = ∫ x in 0..r, f x from he]
    exact hbound r hr
  obtain ⟨r, hr, he⟩ := hatt
  have hi : IntervalIntegrable fpos volume 0 L := hfpos.intervalIntegrable_of_Icc hL
  have hLo : τ ≤ ∫ x in 0..L, fpos x := by
    calc
      _ = ∫ x in 0..r, f x := he.symm
      _ ≤ ∫ x in 0..r, fpos x :=
        intervalIntegral.integral_mono_on hr.1
          ((hf.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
          ((hfpos.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
          (fun _ _ => le_max_left _ _)
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (ae_of_all _ (fun x => le_max_right (f x) 0)) hi
  change (∫ x in 0..L, fpos x / τ) = 1
  rw [intervalIntegral.integral_div, le_antisymm hUpper hLo, div_self hτ.ne']

theorem integral_line_charge_at_min_eq_one {G : ℝ → ℝ} {L τ r : ℝ}
    (hr : r ∈ Ioc 0 L) (hτ : 0 < τ) (hc : ContinuousOn G (Icc 0 L)) (hm : MonotoneOn G (Icc 0 L))
    (hmin : ∀ s ∈ Ioc 0 L, (τ + (∫ y in 0..r, G y)) / r ≤ (τ + (∫ y in 0..s, G y)) / s) :
    (∫ x in 0..L, max ((τ + (∫ y in 0..r, G y)) / r - G x) 0 / τ) = 1 := by
  let κ := (τ + (∫ y in 0..r, G y)) / r
  have hL := hr.1.le.trans hr.2
  have he (s : ℝ) (hs : s ∈ Icc 0 L) :
      (∫ x in 0..s, κ - G x) = κ * s - ∫ y in 0..s, G y := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s κ]
  change (∫ x in 0..L, max (κ - G x) 0 / τ) = 1
  apply integral_line_charge_eq_one hL hτ hc hm
  · intro s hs
    rw [he s hs]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, mul_zero, intervalIntegral.integral_same, sub_zero]
      exact hτ.le
    · have hK := (le_div_iff₀ h).1 (hmin s ⟨h, hs.2⟩)
      change κ * s ≤ _ at hK
      linarith only [hK]
  · refine ⟨r, Ioc_subset_Icc_self hr, ?_⟩
    rw [he r (Ioc_subset_Icc_self hr)]
    unfold κ
    field_simp [hr.1.ne']
    ring

end

end SJA
