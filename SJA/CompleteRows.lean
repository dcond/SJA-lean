module

public import SJA.RowBounds
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

/-- The bounds on the initial scales supplied by Proposition 6.2. -/
structure OrdinaryRows (n : ℕ) where
  rank_pos : 1 ≤ n
  scale : ℕ → ℝ
  scale_nonneg : ∀ j ≤ n, 0 ≤ scale j
  scale_one : scale 1 = Real.sqrt 2
  scale_two_lower : 2 ≤ n → 2613 / 1000 < scale 2
  scale_two_upper : 2 ≤ n → scale 2 < 2614 / 1000
  scale_three_upper : 3 ≤ n → scale 3 < 378 / 100
  scale_succ_sq : ∀ j, 1 ≤ j → j < n → (scale j + 1)^2 + 1 ≤ (scale (j + 1))^2
  scale_sq_lt : ∀ j, 3 ≤ j → j ≤ n → (scale j)^2 < (j : ℝ)^2 + (j : ℝ) * Real.sqrt j
  offset_lt_sqrt : ∀ j, 1 ≤ j → j ≤ n → scale j - j < Real.sqrt j / 2
  offset_lt_sqrt_sub : ∀ j, 4 ≤ j → j ≤ n → scale j - j < Real.sqrt j / 2 - 1 / 10

namespace OrdinaryRows

noncomputable section

variable {n : ℕ} (r : OrdinaryRows n)

def d (j : ℕ) : ℝ := r.scale j - j

theorem scale_eq (j : ℕ) : r.scale j = (j : ℝ) + r.d j := by unfold d; ring

theorem d_succ_eq (j : ℕ) : r.d (j + 1) = r.scale (j + 1) - ((j : ℝ) + 1) := by
  unfold d
  norm_cast

theorem scale_step {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : r.scale j + 1 < r.scale (j + 1) := by
  have ha : 0 ≤ r.scale j + 1 := by linarith [r.scale_nonneg j hjn.le]
  exact (sq_lt_sq₀ ha (r.scale_nonneg (j + 1) hjn)).1
    (by linarith [r.scale_succ_sq j hj hjn])

theorem d_step {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : r.d j < r.d (j + 1) := by
  have h := r.scale_step hj hjn
  rw [r.d_succ_eq]
  unfold d
  linarith

theorem d_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : r.d i ≤ r.d j := by
  refine Nat.le_induction (motive := fun j _ => j ≤ n → r.d i ≤ r.d j)
    (fun _ => le_rfl) (fun j hij ih hjn => ?_) j hij hj
  exact (ih (Nat.le_of_succ_le hjn)).trans (r.d_step (hi.trans hij) hjn).le

theorem d_one_gt : (414 : ℝ) / 1000 < r.d 1 := by
  have hs : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold d
  rw [r.scale_one]
  norm_num
  linarith

theorem d_pos {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : 0 < r.d j :=
  (by linarith [r.d_one_gt] : 0 < r.d 1).trans_le (r.d_mono le_rfl hj hjn)

theorem d_sq_lt {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : (r.d j)^2 < (j : ℝ) / 4 := by
  have he := (sq_lt_sq₀ (r.d_pos hj hjn).le (by positivity)).2 (r.offset_lt_sqrt j hj hjn)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
  nlinarith

theorem scale_dist {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    (j : ℝ) - i ≤ r.scale j - r.scale i := by
  have h := r.d_mono hi hij hj
  rw [r.scale_eq j, r.scale_eq i]
  linarith

theorem d_four_gt (h : 4 ≤ n) : (85 : ℝ) / 100 < r.d 4 := by
  exact (rowOffset_lower_small n r.scale r.scale_nonneg r.scale_two_lower
    (fun j hj hjn => r.scale_succ_sq j (by omega) hjn)).2.2.1 h

theorem d_six_gt (h : 6 ≤ n) : (1 : ℝ) < r.d 6 := by
  exact (rowOffset_lower_small n r.scale r.scale_nonneg r.scale_two_lower
    (fun j hj hjn => r.scale_succ_sq j (by omega) hjn)).2.2.2.2 h

end

end OrdinaryRows

/-- The completed earlier rows, with the endpoint equalities of Definition 6.1
expressed in the integrated coordinates of (6.4). -/
structure CompleteRows {n : ℕ} (r : OrdinaryRows n) where
  loss : ℕ → ℝ → ℝ
  loss_continuous : ∀ j, 1 ≤ j → j < n → ContinuousOn (loss j) (Icc 0 1)
  loss_bounds : ∀ j, 1 ≤ j → j < n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < loss j t ∧ loss j t < beta t
  first_loss : ∀ t ∈ Icc (0 : ℝ) 1, loss 1 t = r.d 1
  endpoint : ∀ j, 1 ≤ j → j < n →
    (r.scale (j + 1))^2 - 2 =
      (r.scale j)^2 + 2 * r.scale j + r.d j - rowIntegratedOffset (loss j) 1

namespace CompleteRows

noncomputable section

variable {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)

def J (j : ℕ) (t : ℝ) : ℝ := rowIntegratedOffset (rows.loss j) t

def velocity (j : ℕ) (t : ℝ) : ℝ := r.scale j + t * (r.d j - rows.loss j t)

def position (j : ℕ) (t : ℝ) : ℝ := (r.scale j)^2 + 2 * t * r.scale j + t^2 * r.d j - rows.J j t

theorem J_nonneg {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ rows.J j t := by
  exact rowIntegratedOffset_nonneg ht.1 fun x hx =>
    (rows.loss_bounds j hj hjn x (Icc_subset_Icc_right ht.2 hx)).1.le

theorem J_one_pos {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) : 0 < rows.J j 1 := by
  exact rowIntegratedOffset_pos (by norm_num) (rows.loss_continuous j hj hjn)
    fun x hx => (rows.loss_bounds j hj hjn x hx).1

theorem J_le_one {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    rows.J i t ≤ rows.J i 1 := by
  exact rowIntegratedOffset_mono ht.1 ht.2 (rows.loss_continuous i hi hin)
    fun x hx => (rows.loss_bounds i hi hin x hx).1.le

theorem J_difference_bounds {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ integratedWidth t - rows.J j t ∧
      integratedWidth t - rows.J j t ≤ integratedWidth 1 - rows.J j 1 := by
  exact row_integral_bounds (rows.loss_continuous j hj hjn) (fun x hx => by
    obtain ⟨h₁, h₂⟩ := rows.loss_bounds j hj hjn x hx
    exact ⟨h₁.le, h₂.le⟩) ht

/-- The two expressions for an adjacent offset difference, and the bounds
used by Sections 10 and 11. -/
theorem gap_step {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    let g := r.d (j + 1) - r.d j
    rows.J j 1 ≤ r.d j ∧
      g * (2 * r.scale j + 2 + g) = 1 + r.d j - rows.J j 1 ∧
      g * (2 * r.scale (j + 1) + 1 - g) = 1 + r.d (j + 1) - rows.J j 1 ∧
      1 / (2 * r.scale (j + 1) + 1) < g ∧
      g ≤ (1 + r.d j) / (2 * r.scale j + 2) ∧ g ≤ 1 / 4 := by
  let g := r.d (j + 1) - r.d j
  have hs₀ := r.scale_nonneg j hjn.le
  have hs₁ := r.scale_nonneg (j + 1) hjn
  obtain ⟨_, hJ, hquot, hquot', hlo, hhi⟩ := complete_row_gaps hs₀ hs₁ (rows.J_one_pos hj hjn)
    (r.scale_succ_sq j hj hjn) (rows.endpoint j hj hjn)
  have hg_eq : g = r.scale (j + 1) - ((j : ℝ) + 1) - (r.scale j - j) := by
    unfold g
    rw [r.d_succ_eq, OrdinaryRows.d]
  rw [← hg_eq] at hquot hquot' hlo hhi
  have hden : 0 < 2 * r.scale j + 2 + g := by
    have hg : 0 < g := sub_pos.2 (r.d_step hj hjn)
    linarith
  have hden' : 0 < 2 * r.scale (j + 1) + 1 - g := by
    rw [hg_eq]
    linarith
  have hr : g ≤ 1 / 4 := by
    by_cases h : j = 1
    · subst j
      have h2 : r.d 2 < 614 / 1000 := by
        unfold OrdinaryRows.d
        have h := r.scale_two_upper hjn
        norm_num
        linarith
      change r.d 2 - r.d 1 ≤ 1 / 4
      linarith [r.d_one_gt]
    · have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      have hbound : r.d j ≤ (j : ℝ) - 1 := by
        apply (sq_le_sq₀ (r.d_pos hj hjn.le).le (by linarith)).1
        nlinarith [r.d_sq_lt hj hjn.le, mul_nonneg (show 0 ≤ (j : ℝ) - 2 by linarith)
          (show 0 ≤ (j : ℝ) - 1 / 4 by linarith)]
      exact row_gap_quarter_of_bound hs₀ hbound hhi
  have he := (eq_div_iff hden'.ne').1 hquot'
  rw [← r.d_succ_eq j] at he
  exact ⟨hJ, (eq_div_iff hden.ne').1 hquot, he, hlo, hhi, hr⟩

include rows in
theorem gap_bounds {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    ((j : ℝ) - i) / (2 * r.scale j + 1) ≤ r.d j - r.d i ∧
      r.d j - r.d i ≤ ((j : ℝ) - i) / 4 := by
  let D := 2 * r.scale j + 1
  have hD : 0 < D := by unfold D; linarith [r.scale_nonneg j hjn]
  have hstep (k : ℕ) (hik : i ≤ k) (hkj : k < j) :
      1 / D ≤ r.d (k + 1) - r.d k ∧ r.d (k + 1) - r.d k ≤ 1 / 4 := by
    obtain ⟨_, _, _, hlo, _, hhi⟩ := rows.gap_step (hi.trans hik) (hkj.trans_le hjn)
    have hden : 0 < 2 * r.scale (k + 1) + 1 := by
      linarith [r.scale_nonneg (k + 1) (hkj.trans_le hjn)]
    have hle : 2 * r.scale (k + 1) + 1 ≤ D := by
      unfold D
      have hd := r.scale_dist (show 1 ≤ k + 1 by omega) hkj hjn
      have hcast : (k + 1 : ℕ) ≤ j := hkj
      have hcast' : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hcast
      linarith
    exact ⟨(div_le_div_of_nonneg_left (by norm_num) hden hle).trans hlo.le, hhi⟩
  have hfinal : ∀ k (hik : i ≤ k), k ≤ j →
      ((k : ℝ) - i) / D ≤ r.d k - r.d i ∧ r.d k - r.d i ≤ ((k : ℝ) - i) / 4 := by
    intro k hik
    refine Nat.le_induction (motive := fun k _ => k ≤ j →
      ((k : ℝ) - i) / D ≤ r.d k - r.d i ∧ r.d k - r.d i ≤ ((k : ℝ) - i) / 4) ?_ ?_ k hik
    · intro _
      simp
    · intro k hik ih hkj
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hkj)
      obtain ⟨h₃, h₄⟩ := hstep k hik hkj
      push_cast
      simp only [div_eq_mul_inv] at h₁ h₃ ⊢
      constructor <;> nlinarith
  exact hfinal j hij le_rfl

include rows in
private theorem offset_ratio_step {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    (1 + r.d (j + 1)) / Real.sqrt (j + 1 : ℕ) ≤ (1 + r.d j) / Real.sqrt j := by
  let b := Real.sqrt (j : ℝ)
  let c := Real.sqrt ((j + 1 : ℕ) : ℝ)
  let D := 2 * r.scale j + 2
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hb : 0 < b := Real.sqrt_pos.2 hj₀
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hsq_b : b^2 = (j : ℝ) := Real.sq_sqrt hj₀.le
  have hsq_c : c^2 = (j : ℝ) + 1 := by
    dsimp [c]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hbc : b ≤ c := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ j))
  have hD : 0 < D := by unfold D; linarith [r.scale_nonneg j hjn.le]
  have hD' : b * (b + c) ≤ D := by
    unfold D
    have hscale : (j : ℝ) ≤ r.scale j := by linarith [r.scale_eq j, r.d_pos hj hjn.le]
    nlinarith [mul_le_mul_of_nonneg_right hbc hc.le]
  have hroot : (1 + 1 / D) * b ≤ c := by
    have hr : b / D ≤ c - b := by
      apply (div_le_iff₀ hD).2
      have hm := mul_le_mul_of_nonneg_left hD' (sub_nonneg.2 hbc)
      have he : (c - b) * (b * (b + c)) = b := by
        linear_combination b * hsq_c - b * hsq_b
      rwa [he] at hm
    have he : (1 + 1 / D) * b = b + b / D := by ring
    linarith
  obtain ⟨_, _, _, _, hgap, _⟩ := rows.gap_step hj hjn
  change r.d (j + 1) - r.d j ≤ (1 + r.d j) / D at hgap
  have hnum : 1 + r.d (j + 1) ≤ (1 + r.d j) * (1 + 1 / D) := by
    simp only [div_eq_mul_inv] at hgap ⊢
    nlinarith only [hgap]
  change (1 + r.d (j + 1)) / c ≤ (1 + r.d j) / b
  apply (div_le_div_iff₀ hc hb).2
  have h₁ := mul_le_mul_of_nonneg_right hnum hb.le
  have h₂ := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 1 + r.d j by linarith [r.d_pos hj hjn.le])
  nlinarith only [h₁, h₂]

include rows in
theorem offset_ratio_antitone {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    (1 + r.d j) / Real.sqrt j ≤ (1 + r.d i) / Real.sqrt i := by
  refine Nat.le_induction (motive := fun j _ => j ≤ n →
    (1 + r.d j) / Real.sqrt j ≤ (1 + r.d i) / Real.sqrt i) (fun _ => le_rfl)
    (fun k hik ih hkn => ?_) j hij hjn
  exact (rows.offset_ratio_step (hi.trans hik) hkn).trans (ih (Nat.le_of_succ_le hkn))

include rows in
/-- The quadratic gap estimate used in the lower-wall remainder comparison. -/
theorem gap_square_bound {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    (r.d j - r.d i)^2 - (r.d j - r.d i) ≤ (((j : ℝ) - i) - 1) / 4 := by
  let x := Real.sqrt (i : ℝ)
  let y := Real.sqrt (j : ℝ)
  let k : ℝ := (j : ℝ) - i
  let g := r.d j - r.d i
  have hi₀ : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hx : 0 < x := Real.sqrt_pos.2 hi₀
  have hy : 0 < y := Real.sqrt_pos.2 hj₀
  have hk : 1 ≤ k := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from hij)
    unfold k
    linarith
  have hk₀ : 0 ≤ k := by linarith
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast hij.le)
  have hxsq : x^2 = i := Real.sq_sqrt hi₀.le
  have hysq : y^2 = j := Real.sq_sqrt hj₀.le
  have hratio : 0 ≤ 1 - x / y ∧ 1 - x / y ≤ 1 := by
    have hx' := div_nonneg hx.le hy.le
    have hy' : x / y ≤ 1 := by
      apply (div_le_iff₀ hy).2
      simpa using hxy
    constructor <;> linarith
  have hstart : (1 + r.d j) * (x / y) ≤ 1 + r.d i := by
    have he := rows.offset_ratio_antitone hi hij.le hjn
    change (1 + r.d j) / y ≤ (1 + r.d i) / x at he
    have h := (div_le_div_iff₀ hy hx).1 he
    have heq : (1 + r.d j) * (x / y) = ((1 + r.d j) * x) / y := by rw [mul_div_assoc]
    rw [heq]
    exact (div_le_iff₀ hy).2 h
  have hlong : 2 * g ≤ (2 + y) * (1 - x / y) := by
    have htop : 2 * (1 + r.d j) ≤ 2 + y := by
      have h : r.d j < y / 2 := r.offset_lt_sqrt j (by omega) hjn
      linarith
    unfold g
    nlinarith only [hstart, mul_le_mul_of_nonneg_right htop hratio.1]
  have he : (2 + y) * (1 - x / y) = (2 - x) * (1 - x / y) + k / y := by
    have := hy.ne'
    field_simp
    unfold k
    linear_combination hysq - hxsq
  have hfirst : (2 - x) * (1 - x / y) ≤ 1 := by
    have hx₁ : 1 ≤ x := by
      have hf : (1 : ℝ) ≤ i := by exact_mod_cast hi
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt hf)
    exact (mul_le_mul_of_nonneg_right (show 2 - x ≤ 1 by linarith) hratio.1).trans (by simpa using hratio.2)
  have hsecond : k / y ≤ Real.sqrt k := by
    apply (div_le_iff₀ hy).2
    have hsk : Real.sqrt k ≤ y := Real.sqrt_le_sqrt (by unfold k; linarith)
    have heq := Real.sq_sqrt hk₀
    nlinarith only [heq, mul_le_mul_of_nonneg_left hsk (Real.sqrt_nonneg k)]
  let R := (1 + Real.sqrt k) / 2
  have hR : 1 ≤ R := by
    have h : (1 : ℝ) ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
    unfold R
    linarith
  have hg : g ≤ R := by
    rw [he] at hlong
    unfold R
    linarith
  have hg₀ : 0 ≤ g := sub_nonneg.2 (r.d_mono hi hij.le hjn)
  have hR' : R^2 - R = (k - 1) / 4 := by
    unfold R
    nlinarith only [Real.sq_sqrt hk₀]
  change g^2 - g ≤ (k - 1) / 4
  exact (show g^2 - g ≤ R^2 - R by
    nlinarith only [mul_nonneg hg₀ (sub_nonneg.2 hg),
      mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hR)]).trans_eq hR'

/-- The cancellation estimate (10.2) from the endpoint shifts and the
integrated offset bounds of the complete earlier rows. -/
theorem integral_cancellation (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    {t p : ℝ} (ht : t ∈ Icc 0 1) (hp : 0 ≤ p)
    (hpp : (2 * r.scale n + 1) * p = r.d n - 1 / 2) :
    2 * (r.scale n + t) * (r.d n - r.d i) - (integratedWidth t - rows.J i t) ≥
      2 * r.scale n * ((n : ℝ) - i) * p := by
  let e (j : ℕ) := r.d n - r.d j - ((n : ℝ) - j) * p
  have hrec (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
      2 * r.scale (j + 1) * e (j + 1) + (integratedWidth t - rows.J j t) ≤
        (2 * r.scale (j + 1) + 1) * e j := by
    let g := r.d (j + 1) - r.d j
    have hg : g * (2 * r.scale (j + 1) + 1 - g) = 1 + r.d (j + 1) - rows.J j 1 :=
      (rows.gap_step hj hjn).2.2.1
    have heq : (2 * r.scale (j + 1) + 1) * e j = 2 * r.scale (j + 1) * e (j + 1) +
        (2 * (r.scale n - r.scale (j + 1)) - ((n : ℝ) - (j : ℝ) - 1)) * p +
        g^2 + 3 / 2 - rows.J j 1 := by
      dsimp [e, g] at hg ⊢
      push_cast
      linear_combination hg - hpp
    have hdist := r.scale_dist (i := j + 1) (j := n) (by omega) hjn le_rfl
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show j + 1 ≤ n from hjn)
    push_cast at hdist hjR
    have hcoef : 0 ≤ 2 * (r.scale n - r.scale (j + 1)) - ((n : ℝ) - (j : ℝ) - 1) := by linarith
    have hJ := (rows.J_difference_bounds hj hjn ht).2
    rw [heq]
    linarith [mul_nonneg hcoef hp, sq_nonneg g, integratedWidth_one_lt]
  have hnonneg (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) : 0 ≤ e j := by
    refine Nat.decreasingInduction' (motive := fun k => 0 ≤ e k) ?_ hjn ?_
    · intro k hkn hjk hk
      have hs := r.scale_nonneg (k + 1) hkn
      have hden : 0 < 2 * r.scale (k + 1) + 1 := by linarith
      have hJ := (rows.J_difference_bounds (hj.trans hjk) hkn ht).1
      exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg (by positivity) hk) hJ).trans
        (hrec k (hj.trans hjk) hkn)) hden
    · simp [e]
  let M := integratedWidth t - rows.J i t
  let k : ℝ := (n : ℝ) - i
  let D := 2 * r.scale n + 1
  have hD : 0 < D := by unfold D; linarith [r.scale_nonneg n le_rfl]
  have hs := r.scale_nonneg n le_rfl
  have hsi : r.scale (i + 1) ≤ r.scale n := by
    have hd := r.scale_dist (i := i + 1) (j := n) (by omega) hin le_rfl
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show i + 1 ≤ n from hin)
    linarith
  have heM : M ≤ D * e i := by
    have he := hrec i hi hin
    have hscale := mul_le_mul_of_nonneg_right (show 2 * r.scale (i + 1) + 1 ≤ D by unfold D; linarith)
      (hnonneg i hi hin.le)
    have hpos : 0 ≤ 2 * r.scale (i + 1) * e (i + 1) :=
      mul_nonneg (by linarith [r.scale_nonneg (i + 1) hin]) (hnonneg (i + 1) (by omega) hin)
    change _ + M ≤ _ at he
    linarith
  have hM : 0 ≤ M := (rows.J_difference_bounds hi hin ht).1
  have hM' : M ≤ (3 / 2) * t^2 := by
    have h := (integratedWidth_bounds ht).2
    have hscale := mul_le_mul_of_nonneg_left
      ((min_le_right (beta t) (integratedWidth 1)).trans integratedWidth_one_lt.le) (sq_nonneg t)
    unfold M
    linarith [rows.J_nonneg hi hin ht]
  have hk : 1 ≤ k := by
    have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast (show i + 1 ≤ n from hin)
    unfold k
    linarith
  have hd : 85 / 100 < r.d n := (r.d_four_gt hn).trans_le (r.d_mono (by omega) hn le_rfl)
  have hrem : 0 ≤ 2 * t * k * (r.d n - 1 / 2) - (1 - 2 * t) * M := by
    have hleft : t / 2 ≤ 2 * t * k * (r.d n - 1 / 2) := by
      have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ r.d n - 1 / 2 by linarith)
      have h₂ : 1 / 4 ≤ k * (r.d n - 1 / 2) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h₂ ht.1]
    have hright : (1 - 2 * t) * M ≤ t / 2 := by
      by_cases hh : 0 ≤ 1 - 2 * t
      · have h := mul_le_mul_of_nonneg_left hM' hh
        have hquad : t * (1 - 2 * t) ≤ 1 / 8 := by nlinarith [sq_nonneg (t - 1 / 4)]
        nlinarith only [h, mul_le_mul_of_nonneg_right hquad ht.1, ht.1]
      · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) hM
        linarith [ht.1]
    linarith
  have heq : D * (2 * (r.scale n + t) * (r.d n - r.d i) - M - 2 * r.scale n * k * p) =
      2 * (r.scale n + t) * (D * e i - M) +
        (2 * t * k * (r.d n - 1 / 2) - (1 - 2 * t) * M) := by
    dsimp only [D, e, k]
    linear_combination 2 * t * ((n : ℝ) - i) * hpp
  have hmain : 0 ≤ D * (2 * (r.scale n + t) * (r.d n - r.d i) - M - 2 * r.scale n * k * p) := by
    rw [heq]
    exact add_nonneg (mul_nonneg (by linarith [ht.1]) (sub_nonneg.2 heM)) hrem
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hmain hD)

end

end CompleteRows

end SJA
