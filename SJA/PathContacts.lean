module

public import SJA.LowerWallRows
public import SJA.UpperWallRows
public import SJA.RowDynamics
import Mathlib.Tactic

@[expose] public section

open Set
open scoped BigOperators

namespace SJA

noncomputable section

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

private theorem complete_small_rows_loss_le
    (hearlier : ∀ i, 2 ≤ i → i < n → i ≤ 5 → RowVelocityData rows i 1)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < n) (hi₅ : i ≤ 5) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rows.loss i t ≤ r.d i := by
  let m := min (n - 1) 5
  have hmn : m < n := by unfold m; have := r.rank_pos; omega
  have hm₅ : m ≤ 5 := min_le_right _ _
  have him : i ≤ m := le_min (by omega) hi₅
  apply small_rows_loss_le rows hmn.le hm₅ (by norm_num) le_rfl _ _ i hi him t ht
  · exact fun j hj hjm => rows.loss_continuous j hj (hjm.trans_lt hmn)
  · exact fun j hj hjm => hearlier j hj (hjm.trans_lt hmn) (hjm.trans hm₅)

private theorem position_pos_of_loss_bounds (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hδ : ContinuousOn (rows.loss n) (Icc 0 t))
    (hclosed : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ rows.loss n x ∧ rows.loss n x ≤ beta x) :
    0 < rows.position n t := by
  have hd := r.d_pos r.rank_pos le_rfl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < r.scale n := by linarith only [r.scale_eq n, hn', hd]
  have ht_s : t ≤ r.scale n := by linarith only [r.scale_eq n, ht.2, hn', hd]
  have hJ : integratedWidth t ≤ t^2 * 2 := (integratedWidth_bounds ht).2.trans
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (beta_bounds ht).2) (sq_nonneg t))
  have henv := (row_position_envelope (s := r.scale n) (d := r.d n) ht hδ hclosed).1
  change (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n - integratedWidth t ≤ rows.position n t at henv
  nlinarith only [henv, hJ, sq_pos_of_pos hs, mul_nonneg ht.1 (sub_nonneg.2 ht_s),
    mul_nonneg (sq_nonneg t) hd.le]

variable {T : ℝ} (data : RowVelocityData rows n T)

private theorem upper_initial_slope (hn : 2 ≤ n)
    (weights : ContactWeights rows 0 (rows.position n 0) (rows.velocity n 0))
    (hweight : weights.weight = data.weight 0) : data.slope 0 < r.d n := by
  have hV : rows.velocity n 0 = upperWallVelocity r 0 := by simp [upperWallVelocity]
  have hZ : rows.position n 0 = upperWallPosition r 0 := by simp [upperWallPosition]
  let w := (weights.castPosition hZ).castVelocity hV
  have hinit : data.slope 0 = (2 / 3) * velocityForce w.weight
      (fun j => rows.velocity (earlierRank j) 0) (fun j => rows.position (earlierRank j) 0)
      (upperWallVelocity r 0) (upperWallPosition r 0) := by
    have he := data.initial
    rw [CompleteRows.force, hV, hZ] at he
    simpa only [w, ContactWeights.castPosition_weight, ContactWeights.castVelocity_weight, hweight] using he
  by_cases h : 4 ≤ n
  · exact upper_wall_initial_slope_of_completeRows rows h w hinit
  · exact small_upper_wall_initial_slope_of_completeRows rows hn (by omega) w hinit

private theorem lower_initial_slope (hn : 4 ≤ n)
    (weights : ContactWeights rows 0 (rows.position n 0) (rows.velocity n 0))
    (hweight : weights.weight = data.weight 0)
    (hsmall : ∀ i, 1 ≤ i → i < n → i ≤ 5 → rows.loss i 0 ≤ r.d i) :
    r.d n - beta 0 < data.slope 0 := by
  let w := (weights.castPosition (rows.position_zero n)).castVelocity (rows.velocity_zero n)
  have hinit : data.slope 0 = (2 / 3) * velocityForce w.weight
      (fun j => rows.velocity (earlierRank j) 0) (fun j => rows.position (earlierRank j) 0)
      (r.scale n) ((r.scale n)^2) := by
    have he := data.initial
    rw [CompleteRows.force, rows.velocity_zero n, rows.position_zero n] at he
    simpa only [w, ContactWeights.castPosition_weight, ContactWeights.castVelocity_weight, hweight] using he
  exact lower_wall_initial_slope_of_completeRows rows hn w hsmall hinit

/-- Proposition 6.3 under the ordinary and completed row bounds and the
weight and velocity equations from Sections 4 and 5. -/
theorem path_contacts (hn : 2 ≤ n) (hT₀ : 0 < T) (hT : T ≤ 1)
    (hδ : ContinuousOn (rows.loss n) (Icc 0 T))
    (hearlier : ∀ i, 2 ≤ i → i < n → i ≤ 5 → RowVelocityData rows i 1)
    (weights : ∀ t ∈ Icc (0 : ℝ) T, ContactWeights rows t (rows.position n t) (rows.velocity n t))
    (hweight : ∀ t ht, (weights t ht).weight = data.weight t) :
    (0 < rows.loss n 0 ∧ rows.loss n 0 < beta 0) ∧
    ∀ t ∈ Ioc (0 : ℝ) T,
      (∀ x ∈ Icc (0 : ℝ) t, 0 ≤ rows.loss n x ∧ rows.loss n x ≤ beta x) →
      (rows.loss n t = 0 → data.slope t < r.d n) ∧
      (rows.loss n t = beta t → r.d n - beta t - t * (11 / (5 - 3 * t)^2) < data.slope t) := by
  have hsmall (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (hi₅ : i ≤ 5) {u : ℝ} (hu : u ∈ Icc 0 1) :
      rows.loss i u ≤ r.d i := complete_small_rows_loss_le rows hearlier hi hin hi₅ hu
  have hshort (hn' : n ≤ 3) (t : ℝ) (ht : t ∈ Icc 0 T) : rows.loss n t < beta t := by
    have hd := data.small_row_loss_le hn le_rfl (by omega) hT₀ hT hδ
      (fun i hi hin u hu => hsmall i hi hin (by omega) ⟨hu.1, hu.2.trans hT⟩) ht
    have hs := (r.small_scale_and_offset hn hn').2
    have hβ := (beta_bounds ⟨ht.1, ht.2.trans hT⟩).1
    linarith only [hd, hs, hβ]
  constructor
  · have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT₀.le⟩
    have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, by norm_num⟩
    have he := rows.initial_velocity_derivative hT₀ hδ (data.hasDerivAt_velocity 0 h0)
    have hu := upper_initial_slope rows data hn (weights 0 h0) (hweight 0 h0)
    refine ⟨by linarith only [he, hu], ?_⟩
    by_cases h : 4 ≤ n
    · have hl := lower_initial_slope rows data h (weights 0 h0) (hweight 0 h0)
        (fun i hi hin hi₅ => hsmall i hi hin hi₅ h01)
      linarith only [he, hl]
    · exact hshort (by omega) 0 h0
  intro t ht hclosed
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hT⟩
  have htc := Ioc_subset_Icc_self ht
  let w := weights t htc
  have hw : w.weight = data.weight t := hweight t htc
  have hcontinuity := hδ.mono (Icc_subset_Icc_right ht.2)
  have henv := row_position_envelope (s := r.scale n) (d := r.d n) ht' hcontinuity hclosed
  have hX := position_pos_of_loss_bounds rows hn ht' hcontinuity hclosed
  have hode := data.equation t ht
  dsimp only at hode
  rw [CompleteRows.force] at hode
  constructor
  · intro hu
    have hV : rows.velocity n t = upperWallVelocity r t := by
      unfold CompleteRows.velocity upperWallVelocity
      rw [hu, sub_zero]
    let wU := w.castVelocity hV
    rw [hV] at hode
    by_cases h : 4 ≤ n
    · have hJ (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (hi₅ : i ≤ 5) : rows.J i t ≤ t^2 * r.d i := by
        rw [mul_comm]
        exact rowIntegratedOffset_le_const_sq ht.1.le
          ((rows.loss_continuous i hi hin).mono (Icc_subset_Icc_right ht'.2))
          (fun x hx => hsmall i hi hin hi₅ ⟨hx.1, hx.2.trans ht'.2⟩)
      exact upper_wall_contact_of_completeRows rows h ht' ht.1 wU hX henv.2 hJ
        (by simpa only [wU, ContactWeights.castVelocity_weight, hw] using hode)
    · exact small_upper_wall_contact_of_completeRows rows hn (by omega) ht' ht.1 wU hX henv.2
        (by simpa only [wU, ContactWeights.castVelocity_weight, hw] using hode)
  · intro hl
    by_cases h : 4 ≤ n
    · have hV : rows.velocity n t = (LowerWallData.ofRows r h ht').v := by
        rw [CompleteRows.velocity, hl, LowerWallData.ofRows_velocity]
      have hZ : (LowerWallData.ofRows r h ht').Z ≤ rows.position n t := by
        rw [LowerWallData.ofRows_position]
        exact henv.1
      let wL := w.castVelocity hV
      rw [hV] at hode
      exact lower_wall_contact_of_completeRows rows h ht' ht.1 wL hZ henv.2
        (fun i hi hin hi₅ => hsmall i hi hin hi₅ ht')
        (by simpa only [wL, ContactWeights.castVelocity_weight, hw] using hode)
    · exact (ne_of_lt (hshort (by omega) t htc) hl).elim

/-- The velocity interval on any existing path that supplies the hypotheses
of the contact analysis. -/
theorem velocity_interval_on_path (hn : 2 ≤ n) (hT₀ : 0 < T) (hT : T ≤ 1)
    (hδ : ContinuousOn (rows.loss n) (Icc 0 T))
    (hearlier : ∀ i, 2 ≤ i → i < n → i ≤ 5 → RowVelocityData rows i 1)
    (weights : ∀ t ∈ Icc (0 : ℝ) T, ContactWeights rows t (rows.position n t) (rows.velocity n t))
    (hweight : ∀ t ht, (weights t ht).weight = data.weight t) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 < rows.loss n t ∧ rows.loss n t < beta t := by
  obtain ⟨h₀, hcontact⟩ := path_contacts rows data hn hT₀ hT hδ hearlier weights hweight
  apply velocity_interval_of_contacts (v := rows.velocity n) hT hδ h₀ (fun _ _ => rfl)
  intro t ht hclosed
  have h := hcontact t ht hclosed
  have hq := data.hasDerivAt_velocity t (Ioc_subset_Icc_self ht)
  exact ⟨fun he => ⟨data.slope t, hq, h.1 he⟩, fun he => ⟨data.slope t, hq, h.2 he⟩⟩

end

end SJA
