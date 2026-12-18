module

public import SJA.Contacts
public import SJA.ContactComparison
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SJA

private theorem strictly_above_initial_of_no_return {T s q : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) (h₀ : v 0 = s) (hq : 0 < q) (hinit : HasDerivAt v q 0)
    (hreturn : ∀ t ∈ Ioc 0 T, v t = s → (∀ x ∈ Icc 0 t, s ≤ v x) →
      ∃ q', 0 < q' ∧ HasDerivAt v q' t) : ∀ t ∈ Ioc 0 T, s < v t := by
  have hlim := hinit.tendsto_slope_zero
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (v t - s) := by
    have hsource : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
      apply nhdsWithin_mono
      intro x hx
      simpa using (mem_Ioi.1 hx).ne'
    simpa only [zero_add, h₀, smul_eq_mul] using
      (hlim.mono_left hsource).eventually (lt_mem_nhds hq)
  obtain ⟨ε, hε, hstart⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hevent
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 ε) : s < v t := by
    have hh : 0 < t⁻¹ * (v t - s) := hstart ht
    exact sub_pos.1 ((mul_pos_iff_of_pos_left (inv_pos.2 ht.1)).1 hh)
  by_contra! h
  obtain ⟨x, hx, hbad⟩ := h
  have hxε : ε < x := by
    exact lt_of_not_ge fun hle => (not_le_of_gt (hpos x ⟨hx.1, hle⟩)) hbad
  let B : Set ℝ := {t | t ∈ Icc ε T ∧ v t ≤ s}
  have hcont := hv.mono (Icc_subset_Icc_left hε.le : Icc ε T ⊆ Icc 0 T)
  have hB : IsCompact B := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hcont continuousOn_const) fun _ ht => ht.1
  obtain ⟨t, ht⟩ := hB.exists_isLeast ⟨x, ⟨⟨hxε.le, hx.2⟩, hbad⟩⟩
  have ht0 : 0 < t := hε.trans_le ht.1.1.1
  have htT : t ≤ T := ht.1.1.2
  let G : Set ℝ := {y | y ∈ Icc 0 T ∧ s ≤ v y}
  have hGc : IsClosed G := isClosed_Icc.isClosed_le continuousOn_const hv
  have hsub : Ico 0 t ⊆ G := by
    intro y hy
    refine ⟨⟨hy.1, hy.2.le.trans htT⟩, ?_⟩
    rcases hy.1.eq_or_lt with he | hlt
    · rw [← he, h₀]
    · by_cases hle : y ≤ ε
      · exact (hpos y ⟨hlt, hle⟩).le
      · exact le_of_not_gt fun hneg => (not_le_of_gt hy.2)
          (ht.2 ⟨⟨(lt_of_not_ge hle).le, hy.2.le.trans htT⟩, hneg.le⟩)
  have hbefore : ∀ y ∈ Icc 0 t, s ≤ v y := by
    intro y hy
    rw [← closure_Ico ht0.ne] at hy
    exact (hGc.closure_subset (closure_mono hsub hy)).2
  have heq : v t = s := le_antisymm ht.1.2 (hbefore t ⟨ht0.le, le_rfl⟩)
  obtain ⟨q', hq', hv'⟩ := hreturn t ⟨ht0, htT⟩ heq hbefore
  have hmin : IsMinOn v (Icc 0 t) t := by
    intro y hy
    change v t ≤ v y
    rw [heq]
    exact hbefore y hy
  exact (not_le_of_gt hq') (derivative_nonpos_at_right_minimum ht0 hmin hv')

/-- The induction step of Lemma 9.3. The earlier rows have already been
bounded below by their initial velocities, and their offsets are below one. -/
theorem small_row_velocity_lower_bound_of_integral {ι : Type*} [Fintype ι] [Nonempty ι] {T s : ℝ}
    {v Z : ℝ → ℝ} {sᵢ dᵢ : ι → ℝ} {w Y ω : ℝ → ι → ℝ}
    (hT : T ≤ 1) (hsᵢ : ∀ i, 1 ≤ sᵢ i ∧ sᵢ i + 1 < s)
    (hdᵢ : ∀ i, 0 ≤ dᵢ i ∧ dᵢ i < 1)
    (hv : ContinuousOn v (Icc 0 T)) (hv₀ : v 0 = s) (hZ₀ : Z 0 = s^2)
    (hZ : ∀ t ∈ Ioc 0 T, (∫ x in (0 : ℝ)..t, 2 * v x) = Z t - Z 0)
    (hω : ∀ t ∈ Icc 0 T, ∀ i, 0 < ω t i)
    (hw : ∀ t ∈ Ioc 0 T, ∀ i, sᵢ i ≤ w t i ∧ w t i ≤ sᵢ i + t * dᵢ i)
    (hY : ∀ t ∈ Ioc 0 T, ∀ i, Y t i ≤ (sᵢ i)^2 + 2 * t * sᵢ i + t^2 * dᵢ i)
    (hinit : HasDerivAt v ((1 / 3) * ∑ i, ω 0 i * (s - sᵢ i)^2) 0)
    (hode : ∀ t ∈ Ioc 0 T, ∃ q, HasDerivAt v q t ∧
      t * q = v t - (v t)^2 * (v t + 2 * t) / Z t +
        2 * t * (v t)^2 / Z t * velocityForce (ω t) (w t) (Y t) (v t) (Z t)) :
    ∀ t ∈ Ioc 0 T, s < v t := by
  intro t₀ ht₀
  have hs : 0 < s := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    linarith [(hsᵢ i).1, (hsᵢ i).2]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht₀.1.le.trans ht₀.2⟩
  have hstart : 0 < (1 / 3) * ∑ i, ω 0 i * (s - sᵢ i)^2 := by
    refine mul_pos (by norm_num) (Finset.sum_pos ?_ Finset.univ_nonempty)
    intro i _
    exact mul_pos (hω 0 h0 i) (sq_pos_of_pos (by linarith [(hsᵢ i).2]))
  apply strictly_above_initial_of_no_return hv hv₀ hstart hinit _ t₀ ht₀
  intro t ht he hbefore
  have htpos := ht.1
  have ht1 : t ≤ 1 := ht.2.trans hT
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun x => 2 * v x) (Icc 0 t) := continuousOn_const.mul (hv.mono hsub)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => 2 * s)
    ht.1.le intervalIntegrable_const (hc.intervalIntegrable_of_Icc ht.1.le)
    (fun x hx => mul_le_mul_of_nonneg_left (hbefore x hx) (by norm_num))
  rw [hZ t ht, hZ₀, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hZbound : s * (s + 2 * t) ≤ Z t := by linarith
  have hZpos : 0 < Z t := (mul_pos hs (by linarith)).trans_le hZbound
  have hforce : 0 < velocityForce (ω t) (w t) (Y t) s (Z t) := by
    unfold velocityForce
    refine mul_pos (by norm_num) (Finset.sum_pos ?_ Finset.univ_nonempty)
    intro i _
    have hsi : 0 < sᵢ i := by linarith [(hsᵢ i).1]
    have hwi : 0 < w t i := hsi.trans_le (hw t ht i).1
    have htd : t * dᵢ i ≤ dᵢ i := by
      simpa using mul_le_mul_of_nonneg_right ht1 (hdᵢ i).1
    have hwlt : w t i < s := by linarith [(hw t ht i).2, (hdᵢ i).2, (hsᵢ i).2]
    have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1.le (sub_nonneg.2 ht1)]
    have htdi : t^2 * dᵢ i / sᵢ i < 1 := by
      apply (div_lt_iff₀ hsi).2
      have hh := mul_le_mul_of_nonneg_right ht2 (hdᵢ i).1
      nlinarith [(hdᵢ i).2, (hsᵢ i).1]
    have hbound : 0 ≤ (sᵢ i)^2 + 2 * t * sᵢ i + t^2 * dᵢ i := by
      have hd := (hdᵢ i).1
      positivity
    have hr : Y t i / w t i < Z t / s := by
      calc
        _ ≤ ((sᵢ i)^2 + 2 * t * sᵢ i + t^2 * dᵢ i) / w t i :=
          div_le_div_of_nonneg_right (hY t ht i) hwi.le
        _ ≤ ((sᵢ i)^2 + 2 * t * sᵢ i + t^2 * dᵢ i) / sᵢ i :=
          div_le_div_of_nonneg_left hbound hsi (hw t ht i).1
        _ = sᵢ i + 2 * t + t^2 * dᵢ i / sᵢ i := by field_simp
        _ < s + 2 * t := by linarith [(hsᵢ i).2]
        _ ≤ Z t / s := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hZbound)
    exact mul_pos (mul_pos (hω t (hsub ⟨ht.1.le, le_rfl⟩) i) (sub_pos.2 hwlt)) (sub_pos.2 hr)
  obtain ⟨q, hq, hODE⟩ := hode t ht
  rw [he] at hODE
  have hbase : 0 ≤ s - s^2 * (s + 2 * t) / Z t := by
    apply sub_nonneg.2
    apply (div_le_iff₀ hZpos).2
    nlinarith [mul_le_mul_of_nonneg_left hZbound hs.le]
  have hplus : 0 < 2 * t * s^2 / Z t * velocityForce (ω t) (w t) (Y t) s (Z t) := by
    positivity
  refine ⟨q, (mul_pos_iff_of_pos_left ht.1).1 ?_, hq⟩
  rw [hODE]
  linarith

/-- The first-return argument when the position is supplied as a primitive. -/
theorem small_row_velocity_lower_bound {ι : Type*} [Fintype ι] [Nonempty ι] {T s : ℝ}
    {v Z : ℝ → ℝ} {sᵢ dᵢ : ι → ℝ} {w Y ω : ℝ → ι → ℝ}
    (hT : T ≤ 1) (hsᵢ : ∀ i, 1 ≤ sᵢ i ∧ sᵢ i + 1 < s)
    (hdᵢ : ∀ i, 0 ≤ dᵢ i ∧ dᵢ i < 1)
    (hv : ContinuousOn v (Icc 0 T)) (hv₀ : v 0 = s) (hZ₀ : Z 0 = s^2)
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (2 * v t) t)
    (hω : ∀ t ∈ Icc 0 T, ∀ i, 0 < ω t i)
    (hw : ∀ t ∈ Ioc 0 T, ∀ i, sᵢ i ≤ w t i ∧ w t i ≤ sᵢ i + t * dᵢ i)
    (hY : ∀ t ∈ Ioc 0 T, ∀ i, Y t i ≤ (sᵢ i)^2 + 2 * t * sᵢ i + t^2 * dᵢ i)
    (hinit : HasDerivAt v ((1 / 3) * ∑ i, ω 0 i * (s - sᵢ i)^2) 0)
    (hode : ∀ t ∈ Ioc 0 T, ∃ q, HasDerivAt v q t ∧
      t * q = v t - (v t)^2 * (v t + 2 * t) / Z t +
        2 * t * (v t)^2 / Z t * velocityForce (ω t) (w t) (Y t) (v t) (Z t)) :
    ∀ t ∈ Ioc 0 T, s < v t := by
  refine small_row_velocity_lower_bound_of_integral hT hsᵢ hdᵢ hv hv₀ hZ₀ ?_ hω hw hY hinit hode
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn (fun x => 2 * v x) (Icc 0 t) := continuousOn_const.mul (hv.mono hsub)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hZ x (hsub (uIcc_of_le ht.1.le ▸ hx))) (hc.intervalIntegrable_of_Icc ht.1.le)

theorem small_row_offset_lt_beta {t s d v δ : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hd : d < 9 / 10) (hv : s ≤ v) (he : v = s + t * (d - δ)) : δ < beta t := by
  have hδ : δ ≤ d := by
    by_contra! hh
    nlinarith [mul_neg_of_pos_of_neg ht.1 (sub_neg.2 hh)]
  exact hδ.trans_lt (hd.trans_le (beta_bounds ⟨ht.1.le, ht.2⟩).1)

end SJA
