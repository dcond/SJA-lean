module

public import SJA.VelocityInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

public section

open Set MeasureTheory

namespace SJA

noncomputable section

@[expose] def rowIntegratedOffset (δ : ℝ → ℝ) (t : ℝ) : ℝ := 2 * ∫ x in (0 : ℝ)..t, x * δ x

theorem rowIntegratedOffset_beta (t : ℝ) : rowIntegratedOffset beta t = integratedWidth t := rfl

theorem rowIntegratedOffset_eq_mul_sq {δ : ℝ → ℝ} {d t : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ x ∈ Icc 0 t, δ x = d) : rowIntegratedOffset δ t = d * t^2 := by
  have he : (∫ x in (0 : ℝ)..t, x * δ x) = ∫ x in (0 : ℝ)..t, d * x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    change x * δ x = d * x
    rw [hδ x hx, mul_comm]
  unfold rowIntegratedOffset
  rw [he, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem rowIntegratedOffset_pos {δ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn δ (Icc 0 t)) (hδ : ∀ x ∈ Icc 0 t, 0 < δ x) :
    0 < rowIntegratedOffset δ t := by
  unfold rowIntegratedOffset
  refine mul_pos (by norm_num) (intervalIntegral.integral_pos ht (continuousOn_id.mul hc) ?_ ?_)
  · intro x hx
    have hδ' := (hδ x (Ioc_subset_Icc_self hx)).le
    exact mul_nonneg hx.1.le hδ'
  · exact ⟨t, ⟨ht.le, le_rfl⟩, mul_pos ht (hδ t ⟨ht.le, le_rfl⟩)⟩

theorem rowIntegratedOffset_nonneg {δ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hδ : ∀ x ∈ Icc 0 t, 0 ≤ δ x) : 0 ≤ rowIntegratedOffset δ t := by
  exact mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg ht fun x hx => mul_nonneg hx.1 (hδ x hx))

theorem rowIntegratedOffset_mono {δ : ℝ → ℝ} {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hc : ContinuousOn δ (Icc 0 u)) (hδ : ∀ x ∈ Icc 0 u, 0 ≤ δ x) :
    rowIntegratedOffset δ t ≤ rowIntegratedOffset δ u := by
  have hu := ht.trans htu
  have hcont : ContinuousOn (fun x => x * δ x) (Icc 0 u) := continuousOn_id.mul hc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) u)] fun x => x * δ x :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => mul_nonneg hx.1.le (hδ x (Ioc_subset_Icc_self hx))
  unfold rowIntegratedOffset
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht htu hnonneg (hcont.intervalIntegrable_of_Icc hu))
    (by norm_num)

theorem rowIntegratedOffset_le_width {δ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hc : ContinuousOn δ (Icc 0 t)) (hδ : ∀ x ∈ Icc 0 t, δ x ≤ beta x) :
    rowIntegratedOffset δ t ≤ integratedWidth t := by
  rw [← rowIntegratedOffset_beta]
  have hβ := beta_continuousOn.mono (Icc_subset_Icc_right ht.2)
  have hδ' : IntervalIntegrable (fun x => x * δ x) volume 0 t :=
    (continuousOn_id.mul hc).intervalIntegrable_of_Icc ht.1
  have hβ' : IntervalIntegrable (fun x => x * beta x) volume 0 t :=
    (continuousOn_id.mul hβ).intervalIntegrable_of_Icc ht.1
  unfold rowIntegratedOffset
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ht.1 hδ' hβ' fun x hx =>
      mul_le_mul_of_nonneg_left (hδ x hx) hx.1) (by norm_num)

theorem rowIntegratedOffset_le_const_sq {δ : ℝ → ℝ} {d t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn δ (Icc 0 t)) (hδ : ∀ x ∈ Icc 0 t, δ x ≤ d) :
    rowIntegratedOffset δ t ≤ d * t^2 := by
  have hi : IntervalIntegrable (fun x => x * δ x) volume 0 t :=
    (continuousOn_id.mul hc).intervalIntegrable_of_Icc ht
  have hc' : Continuous (fun x : ℝ => d * x) := continuous_const.mul continuous_id
  have h := intervalIntegral.integral_mono_on ht hi (hc'.intervalIntegrable 0 t) fun x hx => by
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left (hδ x hx) hx.1
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  unfold rowIntegratedOffset
  linarith

theorem integratedWidth_scaled (t : ℝ) :
    integratedWidth t = 2 * t^2 * ∫ u in (0 : ℝ)..1, u * beta (t * u) := by
  have hs : t * (∫ u in (0 : ℝ)..1, t * (u * beta (t * u))) =
      ∫ x in (0 : ℝ)..t, x * beta x := by
    simpa only [smul_eq_mul, mul_zero, mul_one, mul_assoc] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun x : ℝ => x * beta x) t
  rw [integratedWidth, ← hs, intervalIntegral.integral_const_mul]
  ring

theorem integratedWidth_one_lt : integratedWidth 1 < 3 / 2 := by
  have h := gamma_gt
  rw [gamma_eq_one_sub_integratedWidth] at h
  linarith

/-- Bounds on the normalized integrated width, written without dividing by time. -/
theorem integratedWidth_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ integratedWidth t ∧ integratedWidth t ≤ t^2 * min (beta t) (integratedWidth 1) := by
  have hmul {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : t * u ∈ Icc 0 1 := by
    exact ⟨mul_nonneg ht.1 hu.1, (mul_le_mul_of_nonneg_left hu.2 ht.1).trans (by simpa using ht.2)⟩
  have hc : ContinuousOn (fun u => u * beta (t * u)) (Icc (0 : ℝ) 1) :=
    continuousOn_id.mul (beta_continuousOn.comp
      (continuousOn_const.mul continuousOn_id) (fun _ hu => hmul hu))
  have h0 : (0 : ℝ) ≤ 1 := by norm_num
  have hnt : 0 ≤ 2 * t^2 := by positivity
  have hmono (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : beta (t * u) ≤ beta u := by
    apply beta_strictMonoOn.monotoneOn (hmul hu) hu
    simpa using mul_le_mul_of_nonneg_right ht.2 hu.1
  have hpoint (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : beta (t * u) ≤ beta t := by
    apply beta_strictMonoOn.monotoneOn (hmul hu) ht
    simpa using mul_le_mul_of_nonneg_left hu.2 ht.1
  rw [integratedWidth_scaled t]
  refine ⟨mul_nonneg hnt (intervalIntegral.integral_nonneg h0 fun u hu => ?_), ?_⟩
  · exact mul_nonneg hu.1 (by linarith [(beta_bounds (hmul hu)).1])
  · rw [mul_min_of_nonneg _ _ (sq_nonneg t)]
    apply le_min
    · have hc' : Continuous (fun u : ℝ => beta t * u) := continuous_const.mul continuous_id
      have hi := intervalIntegral.integral_mono_on (μ := volume) h0 (hc.intervalIntegrable_of_Icc h0)
        (hc'.intervalIntegrable 0 1) fun u hu => by
          rw [mul_comm (beta t)]
          exact mul_le_mul_of_nonneg_left (hpoint u hu) hu.1
      rw [intervalIntegral.integral_const_mul, integral_id] at hi
      norm_num at hi
      nlinarith [mul_le_mul_of_nonneg_left hi hnt]
    · have hi := intervalIntegral.integral_mono_on (μ := volume) (g := fun u => u * beta u)
        h0 (hc.intervalIntegrable_of_Icc h0)
        ((continuousOn_id.mul beta_continuousOn).intervalIntegrable_of_Icc h0)
        fun u hu => mul_le_mul_of_nonneg_left (hmono u hu) hu.1
      unfold integratedWidth
      nlinarith [mul_le_mul_of_nonneg_left hi hnt]

/-- Equation (9.1) for a complete row's integrated offset. -/
theorem row_integral_bounds {δ : ℝ → ℝ} (hc : ContinuousOn δ (Icc (0 : ℝ) 1))
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ δ x ∧ δ x ≤ beta x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ integratedWidth t - rowIntegratedOffset δ t ∧
      integratedWidth t - rowIntegratedOffset δ t ≤ integratedWidth 1 - rowIntegratedOffset δ 1 := by
  let f (x : ℝ) := x * (beta x - δ x)
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_id.mul (beta_continuousOn.sub hc)
  have hs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      integratedWidth u - rowIntegratedOffset δ u = 2 * ∫ x in (0 : ℝ)..u, f x := by
    have hsub : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc_right hu.2
    unfold integratedWidth rowIntegratedOffset f
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (μ := volume) (f := fun x => x * beta x) (g := fun x => x * δ x)
      ((continuousOn_id.mul beta_continuousOn).mono hsub |>.intervalIntegrable_of_Icc hu.1)
      ((continuousOn_id.mul hc).mono hsub |>.intervalIntegrable_of_Icc hu.1)]
    ring
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ f x :=
    mul_nonneg hx.1 (sub_nonneg.2 (hδ x hx).2)
  rw [hs t ht, hs 1 (by norm_num)]
  refine ⟨mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg ht.1
    fun x hx => hpos x (Icc_subset_Icc_right ht.2 hx)), ?_⟩
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hpos x (Ioc_subset_Icc_self hx)
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 h0 (hf.intervalIntegrable_of_Icc hab))
    (by norm_num)

private theorem square_step_lower_bound {x y l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hx : l < x) (hy : 0 ≤ y) (hsq : (x + 1)^2 + 1 ≤ y^2) (hbound : m^2 ≤ (l + 1)^2 + 1) : m < y := by
  have hsq' := (sq_lt_sq₀ (by linarith : 0 ≤ l + 1) (by linarith : 0 ≤ x + 1)).2
    (show l + 1 < x + 1 by linarith)
  exact (sq_lt_sq₀ hm hy).1 (by linarith)

/-- Lemma 9.2 from the initial bound and the squared increment bound of Proposition 6.2. -/
theorem rowOffset_lower_small (n : ℕ) (s : ℕ → ℝ) (hs : ∀ j ≤ n, 0 ≤ s j)
    (h2 : 2 ≤ n → 2613 / 1000 < s 2)
    (hstep : ∀ j, 2 ≤ j → j < n → (s j + 1)^2 + 1 ≤ (s (j + 1))^2) :
    (2 ≤ n → 613 / 1000 < s 2 - 2) ∧ (3 ≤ n → 748 / 1000 < s 3 - 3) ∧
    (4 ≤ n → 85 / 100 < s 4 - 4) ∧ (5 ≤ n → 93 / 100 < s 5 - 5) ∧
    (6 ≤ n → 1 < s 6 - 6) := by
  have h3 (hn : 3 ≤ n) : 3748 / 1000 < s 3 :=
    square_step_lower_bound (by norm_num) (by norm_num) (h2 (by omega)) (hs 3 hn)
      (hstep 2 (by omega) (by omega)) (by norm_num)
  have h4 (hn : 4 ≤ n) : 485 / 100 < s 4 :=
    square_step_lower_bound (by norm_num) (by norm_num) (h3 (by omega)) (hs 4 hn)
      (hstep 3 (by omega) (by omega)) (by norm_num)
  have h5 (hn : 5 ≤ n) : 593 / 100 < s 5 :=
    square_step_lower_bound (by norm_num) (by norm_num) (h4 (by omega)) (hs 5 hn)
      (hstep 4 (by omega) (by omega)) (by norm_num)
  have h6 (hn : 6 ≤ n) : 7 < s 6 :=
    square_step_lower_bound (by norm_num) (by norm_num) (h5 (by omega)) (hs 6 hn)
      (hstep 5 (by omega) (by omega)) (by norm_num)
  exact ⟨fun hn => by linarith [h2 hn], fun hn => by linarith [h3 hn],
    fun hn => by linarith [h4 hn], fun hn => by linarith [h5 hn], fun hn => by linarith [h6 hn]⟩

/-- The gap formulas in Lemma 9.1 from the endpoint shift and the ordinary
lower bound. `j` is the index of the earlier row. -/
theorem complete_row_gaps {j s r J : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hJ : 0 < J)
    (hstep : (s + 1)^2 + 1 ≤ r^2) (hend : r^2 - 2 = s^2 + 2 * s + (s - j) - J) :
    let d := s - j
    let e := r - (j + 1)
    let g := e - d
    r^2 = (s + 1)^2 + 1 + d - J ∧ J ≤ d ∧
      g = (1 + d - J) / (2 * s + 2 + g) ∧ g = (1 + e - J) / (2 * r + 1 - g) ∧
      1 / (2 * r + 1) < g ∧ g ≤ (1 + d) / (2 * s + 2) := by
  dsimp only
  let d := s - j
  let e := r - (j + 1)
  let g := e - d
  have hg : g = r - s - 1 := by dsimp [g, d, e]; ring
  have hJd : J ≤ d := by dsimp [d]; nlinarith
  have hsr : s + 1 < r := (sq_lt_sq₀ (by linarith) hr).1 (by linarith)
  have hg0 : 0 < g := by rw [hg]; linarith
  have hden : 0 < 2 * s + 2 + g := by linarith
  have hden' : 0 < 2 * r + 1 - g := by rw [hg]; linarith
  have hquot : g = (1 + d - J) / (2 * s + 2 + g) := by
    apply (eq_div_iff hden.ne').2
    rw [hg]
    dsimp [d]
    nlinarith
  have hquot' : g = (1 + e - J) / (2 * r + 1 - g) := by
    apply (eq_div_iff hden'.ne').2
    rw [hg]
    dsimp [e]
    nlinarith
  have hgap : 1 / (2 * r + 1) < g := by
    apply (div_lt_iff₀ (by linarith)).2
    have hf := (eq_div_iff hden'.ne').1 hquot'
    have hnum : 1 < 1 + e - J := by
      have hde : d < e := sub_pos.1 hg0
      linarith
    nlinarith [sq_nonneg g]
  have hub : g ≤ (1 + d) / (2 * s + 2) := by
    apply (le_div_iff₀ (by linarith)).2
    have hf := (eq_div_iff hden.ne').1 hquot
    nlinarith [sq_nonneg g]
  exact ⟨by nlinarith, hJd, hquot, hquot', hgap, hub⟩

theorem row_gap_quarter_of_bound {j s g : ℝ} (hs : 0 ≤ s) (hd : s - j ≤ j - 1)
    (hg : g ≤ (1 + (s - j)) / (2 * s + 2)) : g ≤ 1 / 4 := by
  apply hg.trans
  apply (div_le_iff₀ (by linarith)).2
  linarith

end

end SJA
