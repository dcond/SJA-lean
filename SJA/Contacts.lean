module

public import SJA.VelocityInterval
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

public section

open Set

namespace SJA

theorem derivative_nonpos_at_right_minimum {f : ℝ → ℝ} {w t : ℝ}
    (ht : 0 < t) (hmin : IsMinOn f (Icc 0 t) t) (hf : HasDerivAt f w t) : w ≤ 0 := by
  have htan : 0 - t ∈ posTangentConeAt (Icc 0 t) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc ht.le])
  have hm : 0 ≤ (0 - t) * w := by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      using! hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hf.hasDerivWithinAt htan
  exact nonpos_of_mul_nonneg_right hm (sub_lt_zero.2 ht)

/-- The first-contact argument on an already defined path, assuming the two
inward derivative inequalities of Proposition 6.3. -/
theorem velocity_interval_of_contacts {T s d : ℝ} {δ v : ℝ → ℝ} (hT : T ≤ 1)
    (hδ : ContinuousOn δ (Icc 0 T)) (hzero : 0 < δ 0 ∧ δ 0 < beta 0)
    (hv : ∀ t ∈ Icc 0 T, v t = s + t * (d - δ t))
    (hcontact : ∀ t ∈ Ioc 0 T, (∀ x ∈ Icc 0 t, 0 ≤ δ x ∧ δ x ≤ beta x) →
      (δ t = 0 → ∃ w, HasDerivAt v w t ∧ w < d) ∧
      (δ t = beta t → ∃ w, HasDerivAt v w t ∧
        d - beta t - t * (11 / (5 - 3 * t)^2) < w)) :
    ∀ t ∈ Icc 0 T, 0 < δ t ∧ δ t < beta t := by
  have hβ : ContinuousOn beta (Icc 0 T) := by
    intro x hx
    exact (beta_hasDerivAt ⟨hx.1, hx.2.trans hT⟩).continuousAt.continuousWithinAt
  let B : Set ℝ := {x | x ∈ Icc 0 T ∧ δ x ≤ 0} ∪ {x | x ∈ Icc 0 T ∧ beta x ≤ δ x}
  have hBclosed : IsClosed B :=
    (isClosed_Icc.isClosed_le hδ continuousOn_const).union (isClosed_Icc.isClosed_le hβ hδ)
  have hBcompact : IsCompact B := isCompact_Icc.of_isClosed_subset hBclosed fun _ hx =>
    hx.elim And.left And.left
  by_contra! h
  obtain ⟨x, hx, hfail⟩ := h
  have hxB : x ∈ B := by
    by_cases hpos : 0 < δ x
    · exact Or.inr ⟨hx, hfail hpos⟩
    · exact Or.inl ⟨hx, le_of_not_gt hpos⟩
  obtain ⟨t, ht⟩ := hBcompact.exists_isLeast ⟨x, hxB⟩
  have htI : t ∈ Icc 0 T := ht.1.elim And.left And.left
  have ht0 : 0 < t := by
    rcases htI.1.eq_or_lt with he | hlt
    · have hB0 : (0 : ℝ) ∈ B := he ▸ ht.1
      exact hB0.elim (fun h => (not_le_of_gt hzero.1 h.2).elim)
        (fun h => (not_le_of_gt hzero.2 h.2).elim)
    · exact hlt
  have hbefore : ∀ y ∈ Ico 0 t, 0 < δ y ∧ δ y < beta y := by
    intro y hy
    have hyI : y ∈ Icc 0 T := ⟨hy.1, hy.2.le.trans htI.2⟩
    have hnB : y ∉ B := fun hB => (not_le_of_gt hy.2 (ht.2 hB))
    exact ⟨lt_of_not_ge (fun h => hnB (Or.inl ⟨hyI, h⟩)),
      lt_of_not_ge (fun h => hnB (Or.inr ⟨hyI, h⟩))⟩
  let G : Set ℝ := {y | y ∈ Icc 0 T ∧ 0 ≤ δ y} ∩ {y | y ∈ Icc 0 T ∧ δ y ≤ beta y}
  have hGclosed : IsClosed G :=
    (isClosed_Icc.isClosed_le continuousOn_const hδ).inter (isClosed_Icc.isClosed_le hδ hβ)
  have hsub : Ico 0 t ⊆ G := by
    intro y hy
    have hyI : y ∈ Icc 0 T := ⟨hy.1, hy.2.le.trans htI.2⟩
    exact ⟨⟨hyI, (hbefore y hy).1.le⟩, ⟨hyI, (hbefore y hy).2.le⟩⟩
  have hweak : ∀ y ∈ Icc 0 t, 0 ≤ δ y ∧ δ y ≤ beta y := by
    intro y hy
    rw [← closure_Ico ht0.ne] at hy
    have hGy := hGclosed.closure_subset (closure_mono hsub hy)
    exact ⟨hGy.1.2, hGy.2.2⟩
  have htI' : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
  have hc := hcontact t ⟨ht0, htI.2⟩ hweak
  have hsubI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right htI.2
  rcases ht.1 with hlow | hupp
  · have he : δ t = 0 := le_antisymm hlow.2 (hweak t htI').1
    obtain ⟨w, hw, hwd⟩ := hc.1 he
    let f (x : ℝ) := s + x * d - v x
    have hf (y : ℝ) (hy : y ∈ Icc 0 t) : f y = y * δ y := by
      dsimp [f]
      rw [hv y (hsubI hy)]
      ring
    have hmin : IsMinOn f (Icc 0 t) t := by
      intro y hy
      change f t ≤ f y
      rw [hf t htI', he, mul_zero, hf y hy]
      exact mul_nonneg hy.1 (hweak y hy).1
    have hderiv : HasDerivAt f (d - w) t := by
      simpa [f] using ((hasDerivAt_id t).mul_const d |>.const_add s).fun_sub hw
    exact (not_le_of_gt (sub_pos.2 hwd)) (derivative_nonpos_at_right_minimum ht0 hmin hderiv)
  · have he : δ t = beta t := le_antisymm (hweak t htI').2 hupp.2
    obtain ⟨w, hw, hwd⟩ := hc.2 he
    let f (x : ℝ) := v x - (s + x * (d - beta x))
    have hf (y : ℝ) (hy : y ∈ Icc 0 t) : f y = y * (beta y - δ y) := by
      dsimp [f]
      rw [hv y (hsubI hy)]
      ring
    have hmin : IsMinOn f (Icc 0 t) t := by
      intro y hy
      change f t ≤ f y
      rw [hf t htI', he, sub_self, mul_zero, hf y hy]
      exact mul_nonneg hy.1 (sub_nonneg.2 (hweak y hy).2)
    have hβ' := beta_hasDerivAt ⟨ht0.le, htI.2.trans hT⟩
    have hwall : HasDerivAt (fun x => s + x * (d - beta x))
        (d - beta t - t * (11 / (5 - 3 * t)^2)) t := by
      simpa [sub_eq_add_neg, mul_neg] using
        ((hasDerivAt_id t).fun_mul ((hasDerivAt_const t d).fun_sub hβ')).const_add s
    have hderiv := hw.fun_sub hwall
    exact (not_le_of_gt (sub_pos.2 hwd)) (derivative_nonpos_at_right_minimum ht0 hmin hderiv)

end SJA
