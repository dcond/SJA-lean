module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- All segments from the apex to points of the base. -/
def pyramid {E : Type*} [AddCommGroup E] [Module ℝ E] (apex : E) (base : Set E) : Set E :=
  (fun p : ℝ × E => p.1 • (p.2 - apex) + apex) '' (Icc (0 : ℝ) 1 ×ˢ base)

theorem isCompact_pyramid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (apex : E) {base : Set E} (hbase : IsCompact base) : IsCompact (pyramid apex base) :=
  (isCompact_Icc.prod hbase).image ((continuous_fst.smul (continuous_snd.sub continuous_const)).add continuous_const)

theorem image_pyramid {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {apex : E} {base : Set E} (f : E → F)
    (hf : ∀ (t : ℝ) (x : E), f (t • (x - apex) + apex) = t • (f x - f apex) + f apex) :
    f '' pyramid apex base = pyramid (f apex) (f '' base) := by
  ext x
  constructor
  · rintro ⟨_, ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩, rfl⟩
    exact ⟨(t, f y), ⟨ht, ⟨y, hy, rfl⟩⟩, (hf t y).symm⟩
  · rintro ⟨⟨t, _⟩, ⟨ht, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨t • (y - apex) + apex, ⟨(t, y), ⟨ht, hy⟩, rfl⟩, hf t y⟩

section HorizontalBase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mem_horizontal_pyramid {a b s : ℝ} {apex x : E} {base : Set E} :
    (s, x) ∈ pyramid (a, apex) (Prod.mk b '' base) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ base,
        s = t * (b - a) + a ∧ x = AffineMap.homothety apex t y := by
  constructor
  · rintro ⟨⟨t, _⟩, ⟨ht, ⟨y, hy, rfl⟩⟩, he⟩
    exact ⟨t, ht, y, hy, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · rintro ⟨t, ht, y, hy, hs, hx⟩
    exact ⟨(t, b, y), ⟨ht, ⟨y, hy, rfl⟩⟩, Prod.ext hs.symm hx.symm⟩

private theorem horizontal_pyramid_slice {a b s : ℝ} {apex : E} {base : Set E} (hab : a < b) :
    Prod.mk s ⁻¹' pyramid (a, apex) (Prod.mk b '' base) =
      if s ∈ Icc a b then AffineMap.homothety apex ((s - a) / (b - a)) '' base else ∅ := by
  ext x
  change (s, x) ∈ pyramid (a, apex) (Prod.mk b '' base) ↔ _
  rw [mem_horizontal_pyramid]
  have hleft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * (b - a) + a ∈ Icc a b := by
    have hd := sub_nonneg.2 hab.le
    refine ⟨?_, ?_⟩
    · linarith only [mul_nonneg ht.1 hd]
    · linarith only [mul_le_mul_of_nonneg_right ht.2 hd]
  by_cases hs : s ∈ Icc a b
  · rw [ite_eq_left hs]
    have hden := sub_pos.2 hab
    constructor
    · rintro ⟨t, _, y, hy, ht, hx⟩
      have he : (s - a) / (b - a) = t := (div_eq_iff hden.ne').2 (by linarith only [ht])
      exact ⟨y, hy, by rw [he, hx]⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(s - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 hs.1) hden.le,
        (div_le_one hden).2 (sub_le_sub_right hs.2 _)⟩, y, hy, ?_, rfl⟩
      rw [div_mul_cancel₀ _ hden.ne', sub_add_cancel]
  · rw [ite_eq_right hs]
    refine iff_false_intro ?_
    rintro ⟨t, ht, _, _, rfl, _⟩
    exact hs (hleft t ht)

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)] [SigmaFinite (volume : Measure E)]

/-- A pyramid in a product chart has volume equal to its base volume times
the height divided by the ambient dimension. Both measures are Lebesgue
when the factors have their usual coordinate measures. -/
theorem volume_horizontal_pyramid {a b : ℝ} (hab : a ≤ b) (apex : E) {base : Set E}
    (hbase : IsCompact base) :
    ((volume : Measure ℝ).prod volume (pyramid (a, apex) (Prod.mk b '' base))).toReal =
      (b - a) / ((Module.finrank ℝ E : ℝ) + 1) * (volume base).toReal := by
  rcases hab.eq_or_lt with rfl | hab'
  · have hs : pyramid (a, apex) (Prod.mk a '' base) ⊆ ({a} : Set ℝ) ×ˢ (univ : Set E) := by
      rintro ⟨s, x⟩ hx
      obtain ⟨t, _, _, _, ht, _⟩ := mem_horizontal_pyramid.1 hx
      simp [ht]
    have hzero : (volume : Measure ℝ).prod volume (({a} : Set ℝ) ×ˢ (univ : Set E)) = 0 := by
      rw [Measure.prod_prod]
      simp
    simp [measure_mono_null hs hzero]
  let P := pyramid (a, apex) (Prod.mk b '' base)
  have hcompact : IsCompact P := isCompact_pyramid _ (hbase.image (continuous_const.prodMk continuous_id))
  have hfinite (s : ℝ) : volume (Prod.mk s ⁻¹' P) < ⊤ := by
    change volume (Prod.mk s ⁻¹' pyramid (a, apex) (Prod.mk b '' base)) < ⊤
    rw [horizontal_pyramid_slice hab']
    split_ifs with hs
    · exact (hbase.image (continuous_const.smul (continuous_id.sub continuous_const) |>.add
        continuous_const)).measure_lt_top
    · simp
  have hmeas := hcompact.measurableSet
  change ((volume : Measure ℝ).prod volume P).toReal = _
  rw [Measure.prod_apply hmeas, ← integral_toReal (measurable_measure_prodMk_left hmeas).aemeasurable
    (Filter.Eventually.of_forall hfinite)]
  let m := Module.finrank ℝ E
  have hcoeff (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ (s - a) / (b - a) :=
    div_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hab)
  calc
    _ = ∫ s in Icc a b, ((s - a) / (b - a))^m * (volume base).toReal := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with s
      change (volume (Prod.mk s ⁻¹' pyramid (a, apex) (Prod.mk b '' base))).toReal = _
      rw [horizontal_pyramid_slice hab']
      by_cases hs : s ∈ Icc a b
      · rw [ite_eq_left hs, indicator_of_mem hs, addHaar_image_homothety,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg (hcoeff s hs) _)]
      · simp [hs]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const]
      congr 1
      change (∫ s in a..b, ((s - a) / (b - a))^m) = (b - a) / ((m : ℝ) + 1)
      rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => (s / (b - a))^m) a, sub_self]
      simp only [div_pow, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        pow_succ]
      have hden : (b - a) ≠ 0 := sub_ne_zero.2 hab'.ne'
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp

end HorizontalBase

/-- A ray along which at least one constraint increases meets a first
supporting hyperplane. The pyramids use only positive heights. -/
theorem linear_constraints_eq_union_pyramids {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (ℓ : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (apex : E) (h₀ : ∀ i, ℓ i apex ≤ b i)
    (hray : ∀ x, (∀ i, ℓ i x ≤ b i) → x ≠ apex → ∃ i, ℓ i apex < ℓ i x) :
    {x | ∀ i, ℓ i x ≤ b i} = {apex} ∪ ⋃ i : {i // ℓ i apex < b i},
      pyramid apex {y | (∀ j, ℓ j y ≤ b j) ∧ ℓ i y = b i} := by
  classical
  ext x
  constructor
  · intro hx
    by_cases he : x = apex
    · exact Or.inl he
    obtain ⟨i, hi⟩ := hray x hx he
    let S := Finset.univ.filter (fun i => ℓ i apex < ℓ i x)
    let q (i : ι) := (b i - ℓ i apex) / (ℓ i x - ℓ i apex)
    have hS : S.Nonempty := ⟨i, by simp [S, hi]⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S q hS
    have hj' : ℓ j apex < ℓ j x := (Finset.mem_filter.1 hj).2
    have hd := sub_pos.2 hj'
    have hq : 1 ≤ q j := (one_le_div hd).2 (sub_le_sub_right (hx j) _)
    have hq₀ : 0 < q j := zero_lt_one.trans_le hq
    let y := q j • (x - apex) + apex
    have hy (k : ι) : ℓ k y = q j * (ℓ k x - ℓ k apex) + ℓ k apex := by
      simp [y, smul_eq_mul]
    have hy_eq : ℓ j y = b j := by
      rw [hy]
      change (b j - ℓ j apex) / (ℓ j x - ℓ j apex) * (ℓ j x - ℓ j apex) + ℓ j apex = b j
      rw [div_mul_cancel₀ _ hd.ne', sub_add_cancel]
    have hy_le (k : ι) : ℓ k y ≤ b k := by
      rw [hy]
      by_cases hk : ℓ k apex < ℓ k x
      · have h := (le_div_iff₀ (sub_pos.2 hk)).1 (hmin k (by simp [S, hk]) : q j ≤ q k)
        linarith only [h]
      · have h := mul_nonpos_of_nonneg_of_nonpos hq₀.le (sub_nonpos.2 (le_of_not_gt hk))
        linarith only [h, h₀ k]
    apply Or.inr
    refine mem_iUnion.2 ⟨⟨j, hj'.trans_le (hx j)⟩, (1 / q j, y),
      ⟨⟨one_div_nonneg.2 hq₀.le, (div_le_one hq₀).2 hq⟩, hy_le, hy_eq⟩, ?_⟩
    change (1 / q j) • (q j • (x - apex) + apex - apex) + apex = x
    rw [add_sub_cancel_right, one_div, inv_smul_smul₀ hq₀.ne', sub_add_cancel]
  · rintro (he | hx)
    · exact (mem_singleton_iff.1 he).symm ▸ h₀
    · obtain ⟨i, ⟨t, y⟩, ⟨ht, hy, _⟩, rfl⟩ := mem_iUnion.1 hx
      intro j
      change ℓ j (t • (y - apex) + apex) ≤ b j
      simp only [map_add, map_smul, map_sub, smul_eq_mul]
      have h₁ := mul_le_mul_of_nonneg_left (hy j) ht.1
      have h₂ := mul_le_mul_of_nonneg_left (h₀ j) (sub_nonneg.2 ht.2)
      nlinarith only [h₁, h₂]

/-- Pyramids over distinct normalized supporting forms overlap in a null set. -/
theorem volume_pyramid_inter_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {f g : E →ₗ[ℝ] ℝ} (hne : f ≠ g) (apex : E) {B₁ B₂ : Set E}
    (h₁ : ∀ x ∈ B₁, f (x - apex) = 1 ∧ g (x - apex) ≤ 1)
    (h₂ : ∀ x ∈ B₂, g (x - apex) = 1 ∧ f (x - apex) ≤ 1) :
    volume (pyramid apex B₁ ∩ pyramid apex B₂) = 0 := by
  let A : AffineSubspace ℝ E := AffineSubspace.mk' apex (f - g).ker
  have hA : A ≠ ⊤ := by
    intro h
    have hd : (f - g).ker = ⊤ := by simpa [A] using congrArg AffineSubspace.direction h
    exact hne (sub_eq_zero.1 (LinearMap.ker_eq_top.1 hd))
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume A hA)
  rintro x ⟨⟨⟨t, y⟩, ⟨ht, hy⟩, ht'⟩, ⟨⟨u, z⟩, ⟨hu, hz⟩, hu'⟩⟩
  have ht₁ : f (x - apex) = t ∧ g (x - apex) ≤ t := by
    obtain ⟨hf, hg⟩ := h₁ y hy
    have he : x - apex = t • (y - apex) := by rw [← ht']; exact add_sub_cancel_right _ _
    rw [he, map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, mul_one]
    exact ⟨rfl, by simpa using mul_le_mul_of_nonneg_left hg ht.1⟩
  have hu₁ : g (x - apex) = u ∧ f (x - apex) ≤ u := by
    obtain ⟨hg, hf⟩ := h₂ z hz
    have he : x - apex = u • (z - apex) := by rw [← hu']; exact add_sub_cancel_right _ _
    rw [he, map_smul, map_smul, hg, smul_eq_mul, smul_eq_mul, mul_one]
    exact ⟨rfl, by simpa using mul_le_mul_of_nonneg_left hf hu.1⟩
  have hker : x - apex ∈ (f - g).ker := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply]
    linarith only [ht₁.1, ht₁.2, hu₁.1, hu₁.2]
  have hm := AffineSubspace.vadd_mem_mk' apex hker
  change x - apex + apex ∈ A at hm
  rwa [sub_add_cancel] at hm

end

end SJA
