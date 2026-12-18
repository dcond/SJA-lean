module

public import SJA.SimplexScaling
public import SJA.DeformationEndpoint
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace SJA

noncomputable section

theorem isCompact_sliceK {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    IsCompact (sliceK a i t) := by
  have hc : IsClosed (sliceK a i t) := (isClosed_K a).preimage
    (continuous_fibrePoint i (y := id) (t := fun _ => t) continuous_id continuous_const)
  refine (isCompact_dropCoordinate_image_K a i).of_isClosed_subset hc ?_
  intro y hy
  exact ⟨fibrePoint i y t, hy, dropCoordinate_fibrePoint i y t⟩

theorem coordinateDownset_sliceK {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    CoordinateDownset (sliceK a i t) := by
  intro x hx y hy₀ hyx
  obtain ⟨ht, _, hJ⟩ := mem_sliceK_iff.1 hx
  refine mem_sliceK_iff.2 ⟨ht, hy₀, fun J => ?_⟩
  have h := sum_le_sum (s := J) (fun j _ => hyx j)
  exact ⟨h.trans (hJ J).1, (add_le_add le_rfl h).trans (hJ J).2⟩

theorem sliceK_subset_sliceK_of_le {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : sliceK a i t ⊆ sliceK a i s := by
  intro y hy
  obtain ⟨_, hy₀, hJ⟩ := mem_sliceK_iff.1 hy
  exact mem_sliceK_iff.2 ⟨hs, hy₀, fun J => ⟨(hJ J).1, (add_le_add hst le_rfl).trans (hJ J).2⟩⟩

theorem sliceK_eq_projection_of_le_first {n : ℕ} {a : Coordinates (n + 1)} (ha : Sorted a)
    (i : Fin (n + 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 (a 0)) :
    sliceK a i t = dropCoordinate i '' K a := by
  refine Set.Subset.antisymm (fun y hy => ⟨fibrePoint i y t, hy, dropCoordinate_fibrePoint i y t⟩) ?_
  intro y hy
  exact (mem_K_insertNth_iff hy t).2 ⟨ht.1, ht.2.trans (first_le_fibreLength ha hy)⟩

theorem sliceK_subset_radiusSimplex {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) (t : ℝ) :
    sliceK a i t ⊆ radiusSimplex n (partialSum a (n + 1) - t) := by
  intro y hy
  obtain ⟨_, hy₀, hJ⟩ := mem_sliceK_iff.1 hy
  refine ⟨hy₀, ?_⟩
  have h := (hJ Finset.univ).2
  simp only [card_univ, Fintype.card_fin, Nat.sub_self, partialSum_zero, sub_zero] at h
  change (∑ j, y j) ≤ partialSum a (n + 1) - t
  linarith only [h]

theorem projectionSum_mono {n : ℕ} {E F : Set (Coordinates (n + 1))}
    (hF : IsCompact F) (hEF : E ⊆ F) : projectionSum E ≤ projectionSum F := by
  unfold projectionSum
  exact sum_le_sum fun i _ => measureReal_mono (image_mono hEF)
    (hF.image (continuous_dropCoordinate i)).measure_lt_top.ne

theorem mem_sliceK_comp_equiv {n : ℕ} {a : Coordinates (n + 1)} {i : Fin (n + 1)} {t : ℝ}
    {x : Coordinates n} (e : Equiv.Perm (Fin n)) : x ∘ e ∈ sliceK a i t ↔ x ∈ sliceK a i t := by
  have h (e' : Equiv.Perm (Fin n)) (y : Coordinates n) (hy : y ∈ sliceK a i t) :
      y ∘ e' ∈ sliceK a i t := by
    obtain ⟨ht, hy₀, hJ⟩ := mem_sliceK_iff.1 hy
    refine mem_sliceK_iff.2 ⟨ht, fun j => hy₀ (e' j), fun J => ?_⟩
    have hs := hJ (J.map e'.toEmbedding)
    rw [sum_map, card_map] at hs
    exact hs
  exact ⟨fun hx => by simpa [Function.comp_def] using h e.symm (x ∘ e) hx, h e x⟩

private theorem dropCoordinate_image_eq_of_perm {n : ℕ} {E : Set (Coordinates (n + 1))}
    (hE : ∀ (e : Equiv.Perm (Fin (n + 1))) (x : Coordinates (n + 1)), x ∈ E → x ∘ e ∈ E)
    (i j : Fin (n + 1)) : dropCoordinate i '' E = dropCoordinate j '' E := by
  have h (i j : Fin (n + 1)) : dropCoordinate i '' E ⊆ dropCoordinate j '' E := by
    rintro _ ⟨x, hx, rfl⟩
    let e := (finSuccEquiv' j).trans (finSuccEquiv' i).symm
    refine ⟨x ∘ e, hE e x hx, ?_⟩
    funext k
    simp [dropCoordinate, e]
  exact Set.Subset.antisymm (h i j) (h j i)

theorem projectionSum_sliceK_last_eq {n : ℕ} {a : Coordinates (n + 2)} (ha : Sorted a) (t : ℝ) :
    projectionSum (sliceK a (Fin.last (n + 1)) t) =
      ((n + 1 : ℕ) : ℝ) * (volume (sliceK (fun i : Fin (n + 1) => a i.succ) (Fin.last n) t)).toReal := by
  unfold projectionSum
  have he (i : Fin (n + 1)) : dropCoordinate i '' sliceK a (Fin.last (n + 1)) t =
      dropCoordinate (0 : Fin (n + 1)) '' sliceK a (Fin.last (n + 1)) t :=
    dropCoordinate_image_eq_of_perm (fun e x hx => (mem_sliceK_comp_equiv e).2 hx) i 0
  simp only [he, dropCoordinate_zero_image_sliceK_last a ha.1, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The total projection of a body is the integral of its horizontal
section projection sums plus the projection in the slicing direction. -/
theorem P_eq_slice_integral_data {n : ℕ} {a : Coordinates (n + 2)} (ha : Sorted a) :
    (P a = (volume (sliceK a (Fin.last (n + 1)) 0)).toReal +
      ∫ t : ℝ, projectionSum (sliceK a (Fin.last (n + 1)) t)) ∧
      Integrable (fun t : ℝ => projectionSum (sliceK a (Fin.last (n + 1)) t)) volume := by
  let b (i : Fin (n + 1)) := a i.succ
  let f (t : ℝ) := (volume (sliceK b (Fin.last n) t)).toReal
  have hf := volume_K_slice_integral_data b (Fin.last n)
  have h0 : (volume (sliceK a (Fin.last (n + 1)) 0)).toReal = V b := by
    rw [← dropCoordinate_image_K_eq_sliceK_zero, dropCoordinate_image_K a ha.1]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [projectionSum_sliceK_last_eq ha, P_eq_mul_V_tail a ha.1, integral_const_mul, h0]
    change (((n + 1 : ℕ) : ℝ) + 1) * V b = V b + ((n + 1 : ℕ) : ℝ) * ∫ t, f t
    rw [← hf.1]
    ring
  · simpa only [projectionSum_sliceK_last_eq ha] using hf.2.const_mul ((n + 1 : ℕ) : ℝ)

private theorem integral_eq_interval_of_zero_outside {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ t ∉ Set.Icc 0 c, f t = 0) :
    (∫ t, f t) = ∫ t in 0..c, f t := by
  have he : (Set.Icc 0 c).indicator f = f := by
    funext t
    by_cases ht : t ∈ Set.Icc 0 c
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, hf t ht]
  rw [intervalIntegral.integral_of_le hc, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc, he]

private theorem integral_const_on_zero_one {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc 0 1, f t = f 0) :
    (∫ t in (0 : ℝ)..1, f t) = f 0 := by
  have h := intervalIntegral.integral_congr (f := f) (g := fun _ => f 0)
    (μ := volume) (a := 0) (b := 1) (by rw [Set.uIcc_of_le zero_le_one]; exact hf)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

/-- The lower bound for the final entry from slices above and below one. -/
theorem calibrated_increment_lower_bound {n : ℕ} {a : Coordinates (n + 2)} (ha : Calibrated a) :
    1 + rowScale a (n + 1) ≤ a (Fin.last (n + 1)) := by
  let b := takePrefix a (Nat.le_succ (n + 1))
  let A := partialSum a (n + 1)
  let c := a (Fin.last (n + 1))
  let S := sliceK a (Fin.last (n + 1))
  let f (t : ℝ) := (volume (S t)).toReal
  let g (t : ℝ) := projectionSum (S t)
  have hb : Calibrated b := ha.takePrefix _
  have hAeq : partialSum b (n + 1) = A := partialSum_takePrefix a _ le_rfl
  have hA : 0 < A := hAeq ▸ hb.total_pos
  have hc : 1 ≤ c := by simpa only [ha.first_eq_one] using ha.1.2 (Fin.zero_le (Fin.last (n + 1)))
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have htot : partialSum a (n + 2) = A + c := partialSum_add_entry a (Fin.last (n + 1))
  have hbase (t : ℝ) (ht : t ∈ Set.Icc 0 1) : S t = S 0 := by
    have ht' : t ∈ Set.Icc 0 (a 0) := ha.first_eq_one.symm ▸ ht
    rw [show S t = _ from sliceK_eq_projection_of_le_first ha.1 _ ht',
      dropCoordinate_image_K_eq_sliceK_zero]
  have hzero (t : ℝ) (ht : t ∉ Set.Icc 0 c) : S t = ∅ := by
    apply sliceK_eq_empty_of_notMem_Icc
    rwa [htot, add_sub_cancel_left]
  obtain ⟨hV, hf⟩ := volume_K_slice_integral_data a (Fin.last (n + 1))
  obtain ⟨hP, hg⟩ := P_eq_slice_integral_data ha.1
  change V a = ∫ t, f t at hV
  change Integrable f volume at hf
  change P a = f 0 + ∫ t, g t at hP
  change Integrable g volume at hg
  rw [integral_eq_interval_of_zero_outside hc₀ (f := f) (by
    intro t ht
    simp only [f, hzero t ht, measure_empty, ENNReal.toReal_zero])] at hV
  rw [integral_eq_interval_of_zero_outside hc₀ (f := g) (by
    intro t ht
    simp only [g, hzero t ht, projectionSum, image_empty, measure_empty, ENNReal.toReal_zero, sum_const_zero])] at hP
  have hf01 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable
  have hf1c : IntervalIntegrable f volume 1 c := hf.intervalIntegrable
  have hg01 : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable
  have hg1c : IntervalIntegrable g volume 1 c := hg.intervalIntegrable
  have hfconst : (∫ t in (0 : ℝ)..1, f t) = f 0 := by
    apply integral_const_on_zero_one
    intro t ht
    exact congrArg (fun E : Set (Coordinates (n + 1)) => (volume E).toReal) (hbase t ht)
  have hgconst : (∫ t in (0 : ℝ)..1, g t) = g 0 :=
    integral_const_on_zero_one (fun t ht => congrArg projectionSum (hbase t ht))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf01 hf1c, hfconst] at hV
  rw [← intervalIntegral.integral_add_adjacent_intervals hg01 hg1c, hgconst] at hP
  have hidentity : (∫ t in 1..c, f t - g t) = g 0 := by
    rw [intervalIntegral.integral_sub hf1c hg1c]
    linarith only [hV, hP, ha.projection_eq_volume]
  have hgpos : 0 < g 0 := by
    dsimp only [g, S]
    rw [projectionSum_sliceK_last_eq ha.1, ← dropCoordinate_image_K_eq_sliceK_zero,
      dropCoordinate_image_K _ (fun _ => ha.1.1 _)]
    apply mul_pos (by positivity)
    change 0 < V (fun j : Fin n => a j.succ.succ)
    exact V_pos_of_uniform_lower_bound zero_lt_one (fun j => by
      rw [← ha.first_eq_one]
      exact ha.1.2 (Fin.zero_le _))
  have hcompare (t : ℝ) (ht : t ∈ Set.Icc 1 c) : f t - g t ≤ ((c - t) / A) * g 0 := by
    have hs := sliceK_subset_radiusSimplex a (Fin.last (n + 1)) t
    rw [htot] at hs
    have hsmall := scaled_simplex_volume_le_projections hb
      (show 0 < A + c - t by linarith only [hA, ht.2])
      (isCompact_sliceK a (Fin.last (n + 1)) t) (coordinateDownset_sliceK a (Fin.last (n + 1)) t) hs
    rw [hAeq] at hsmall
    change f t ≤ ((A + c - t) / A) * g t at hsmall
    have hEq : (A + c - t) / A = 1 + (c - t) / A := by
      rw [add_sub_assoc, add_div, div_self hA.ne']
    rw [hEq] at hsmall
    have hmono : g t ≤ g 0 := projectionSum_mono (isCompact_sliceK a _ 0)
      (sliceK_subset_sliceK_of_le a _ le_rfl (zero_le_one.trans ht.1))
    calc
      f t - g t ≤ ((c - t) / A) * g t := by linarith only [hsmall]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (div_nonneg (sub_nonneg.2 ht.2) hA.le)
  have hbint : IntervalIntegrable (fun t => ((c - t) / A) * g 0) volume 1 c :=
    (((continuous_const.sub continuous_id).div_const A).mul continuous_const).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on hc (hf1c.sub hg1c) hbint hcompare
  have hInt : (∫ t in 1..c, (c - t)) = (c - 1) ^ 2 / 2 := by
    have hId : IntervalIntegrable (fun t : ℝ => t) volume 1 c := continuous_id.intervalIntegrable _ _
    have hConst : IntervalIntegrable (fun _ : ℝ => c) volume 1 c := intervalIntegrable_const
    rw [intervalIntegral.integral_sub hConst hId,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [hidentity, intervalIntegral.integral_mul_const, intervalIntegral.integral_div, hInt] at hle
  have hn : 1 ≤ (c - 1) ^ 2 / (2 * A) := by
    have hmul : 1 * g 0 ≤ ((c - 1) ^ 2 / 2 / A) * g 0 := by simpa only [one_mul] using hle
    have h := (mul_le_mul_iff_of_pos_right hgpos).1 hmul
    simpa only [div_div] using h
  have hsq : 2 * A ≤ (c - 1) ^ 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * A)).1 hn
    simpa only [one_mul] using h
  have hroot : Real.sqrt (2 * A) ≤ c - 1 := (Real.sqrt_le_left (sub_nonneg.2 hc)).2 hsq
  change 1 + Real.sqrt (2 * A) ≤ c
  linarith only [hroot]

end

end SJA
