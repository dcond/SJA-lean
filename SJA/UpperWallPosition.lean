module

public import SJA.CompleteRows
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

noncomputable section

/-- The variables U, h_j, and c_j in the position comparison of Lemma 11.1. -/
def upperWallU (t : ℝ) : ℝ := 2 * t + t^2
def upperWallHeight (j y : ℝ) : ℝ := y / j
def upperWallSlope (j y : ℝ) : ℝ := y - 1 + 2 * y * upperWallHeight j y

def upperWallR (t h : ℝ) : ℝ := 2 * t + upperWallU t * h

def upperWallMargin (i : ℕ) (t h : ℝ) : ℝ :=
  if i ≤ 2 then 1 / 4 + t * (1 - 3 * h) else upperWallU t / 6

def upperWallVelocity {n : ℕ} (r : OrdinaryRows n) (t : ℝ) : ℝ :=
  r.scale n + t * r.d n

def upperWallPosition {n : ℕ} (r : OrdinaryRows n) (t : ℝ) : ℝ :=
  (r.scale n)^2 + 2 * t * r.scale n + t^2 * r.d n

private theorem upperWallU_ge_three_mul_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    3 * t^2 ≤ upperWallU t := by
  unfold upperWallU
  nlinarith only [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]

private theorem upperWallU_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ upperWallU t := by
  unfold upperWallU
  positivity

/-- The lower bound on E_n in Lemma 11.1 for the first two cuts, before
inserting the bounds on the initial offset and the normalized scale. -/
private def firstCutsPolynomial (i x t y χ : ℝ) : ℝ :=
  (2 * i + y + χ) * (y - χ) - i * (1 - x) * (χ - x / 2) +
    (2 * y - 3 * χ) * t - (1 - x) * (1 / 4 + t * (1 - 3 * (χ / i)))

private theorem firstCutsPolynomial_compare {i x t y z χ ξ : ℝ} (hi : 1 ≤ i)
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (hz : 0 ≤ z) (hy : z ≤ y)
    (hχ : 0 ≤ χ) (hξ : χ ≤ ξ) :
    firstCutsPolynomial i x t z ξ ≤ firstCutsPolynomial i x t y χ := by
  have hi₀ : 0 < i := by linarith
  have hy' : 0 ≤ y := hz.trans hy
  have hξ' : 0 ≤ ξ := hχ.trans hξ
  have hx' := sub_nonneg.2 hx.2
  have hrat : 0 ≤ 1 - (1 - x) / i := by
    apply sub_nonneg.2
    apply (div_le_iff₀ hi₀).2
    linarith [hx.1]
  calc
    _ ≤ firstCutsPolynomial i x t z χ := by
      have he : firstCutsPolynomial i x t z χ - firstCutsPolynomial i x t z ξ =
          (ξ - χ) * (2 * i + χ + ξ + i * (1 - x) + 3 * t * (1 - (1 - x) / i)) := by
        unfold firstCutsPolynomial
        ring
      rw [← sub_nonneg, he]
      exact mul_nonneg (sub_nonneg.2 hξ) (by positivity)
    _ ≤ _ := by
      have he : firstCutsPolynomial i x t y χ - firstCutsPolynomial i x t z χ =
          (y - z) * (2 * i + y + z + 2 * t) := by unfold firstCutsPolynomial; ring
      rw [← sub_nonneg, he]
      exact mul_nonneg (sub_nonneg.2 hy) (by positivity)

private theorem firstCutPolynomial_pos {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < firstCutsPolynomial 1 x t (2 / 5) (1 / 8 + 2 * x / 5) := by
  let p (x : ℝ) := firstCutsPolynomial 1 x t (2 / 5) (1 / 8 + 2 * x / 5)
  have hp₀ : 0 < p 0 := by
    unfold p firstCutsPolynomial
    norm_num
    nlinarith only [ht.2]
  have hp₁ : 0 < p (1 / 4) := by
    unfold p firstCutsPolynomial
    norm_num
    nlinarith only [ht.2]
  have he : p x = (1 - 4 * x) * p 0 + (4 * x) * p (1 / 4) + (13 / 50 + 6 * t / 5) * x * (1 / 4 - x) := by
    unfold p firstCutsPolynomial
    ring
  have ht₀ := ht.1
  have hbonus : 0 ≤ (13 / 50 + 6 * t / 5) * x * (1 / 4 - x) := by
    exact mul_nonneg (mul_nonneg (by positivity) hx.1) (sub_nonneg.2 hx.2)
  have hweight : 0 ≤ 1 - 4 * x := by linarith [hx.2]
  have hl := mul_le_mul_of_nonneg_left (min_le_left (p 0) (p (1 / 4))) hweight
  have hr := mul_le_mul_of_nonneg_left (min_le_right (p 0) (p (1 / 4))) (show 0 ≤ 4 * x by linarith [hx.1])
  have hmin := lt_min hp₀ hp₁
  change 0 < p x
  rw [he]
  nlinarith only [hbonus, hl, hr, hmin]

private theorem secondCutPolynomial_pos {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < firstCutsPolynomial 2 x t (3 / 5) (1 / 4 + 2 * x / 5) := by
  let p (x : ℝ) := firstCutsPolynomial 2 x t (3 / 5) (1 / 4 + 2 * x / 5)
  have hp₀ : 0 < p 0 := by
    unfold p firstCutsPolynomial
    norm_num
    nlinarith only [ht.2]
  have hp₁ : 0 < p (1 / 2) := by
    unfold p firstCutsPolynomial
    norm_num
    nlinarith only [ht.2]
  have he : p x = (1 - 2 * x) * p 0 + (2 * x) * p (1 / 2) + (9 / 25 + 3 * t / 5) * x * (1 / 2 - x) := by
    unfold p firstCutsPolynomial
    ring
  have ht₀ := ht.1
  have hbonus : 0 ≤ (9 / 25 + 3 * t / 5) * x * (1 / 2 - x) := by
    exact mul_nonneg (mul_nonneg (by positivity) hx.1) (sub_nonneg.2 hx.2)
  have hweight : 0 ≤ 1 - 2 * x := by linarith [hx.2]
  have hl := mul_le_mul_of_nonneg_left (min_le_left (p 0) (p (1 / 2))) hweight
  have hr := mul_le_mul_of_nonneg_left (min_le_right (p 0) (p (1 / 2))) (show 0 ≤ 2 * x by linarith [hx.1])
  have hmin := lt_min hp₀ hp₁
  change 0 < p x
  rw [he]
  nlinarith only [hbonus, hl, hr, hmin]

/-- The numerator of the position inequality at the final index. -/
def upperWallPositionError {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (i : ℕ) (t : ℝ) : ℝ :=
  let x := (i : ℝ) / n
  let h := upperWallHeight n (r.d n)
  let c := upperWallSlope n (r.d n)
  rows.position i t - x^2 * upperWallPosition r t -
    (i : ℝ) * (1 - x) * (upperWallR t h + c * x) - (1 - x) * upperWallMargin i t h

private theorem upperWallPositionError_expand {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    (i : ℕ) (t : ℝ) :
    let x := (i : ℝ) / n
    let h := upperWallHeight n (r.d n)
    let c := upperWallSlope n (r.d n)
    upperWallPositionError rows i t =
      ((i : ℝ) + r.d i)^2 - ((i : ℝ) + i * h)^2 +
        upperWallU t * (r.d i - i * h) - rows.J i t -
        (i : ℝ) * (1 - x) * c * x - (1 - x) * upperWallMargin i t h := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := r.rank_pos; omega)
  dsimp only
  unfold upperWallPositionError CompleteRows.position upperWallPosition upperWallR upperWallU
  rw [r.scale_eq i, r.scale_eq n]
  unfold upperWallHeight upperWallSlope
  field_simp
  ring

private theorem upperWallPositionError_first_cuts {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    (hn : 4 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hi₂ : i ≤ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : rows.J i t ≤ t^2 * r.d i) : 0 ≤ upperWallPositionError rows i t := by
  let x := (i : ℝ) / n
  let h := upperWallHeight n (r.d n)
  let c := upperWallSlope n (r.d n)
  let χ := (i : ℝ) * h
  let ξ := (i : ℝ) / 8 + 2 * x / 5
  let y := r.d i
  let z := ((i : ℝ) + 1) / 5
  have hin : i < n := by omega
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₄ : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi₀ : (0 : ℝ) < i := by linarith
  have hχ : 0 ≤ χ := mul_nonneg hi₀.le (div_nonneg (r.d_pos r.rank_pos le_rfl).le hn₀.le)
  have hx₀ : 0 ≤ x := div_nonneg hi₀.le hn₀.le
  have hx₁ : x ≤ 1 := by
    have he : (i : ℝ) ≤ n := by exact_mod_cast hin.le
    exact (div_le_iff₀ hn₀).2 (by simpa using he)
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨hx₀, hx₁⟩
  have hxmax : x ≤ (i : ℝ) / 4 :=
    div_le_div_of_nonneg_left hi₀.le (by norm_num) hn₄
  have hχ_eq : χ = x * r.d n := by unfold χ h upperWallHeight x; ring
  have hxn : x * (n : ℝ) = i := (div_mul_cancel₀ _ hn₀.ne')
  have hξ : χ ≤ ξ := by
    have hsqrt := Real.sq_sqrt hn₀.le
    have hd : r.d n ≤ (n : ℝ) / 8 + 2 / 5 := by
      have hr : r.d n < Real.sqrt n / 2 - 1 / 10 := r.offset_lt_sqrt_sub n hn le_rfl
      nlinarith only [hr, hsqrt, sq_nonneg (Real.sqrt n - 2)]
    have hm := mul_le_mul_of_nonneg_left hd hx₀
    unfold ξ
    rw [hχ_eq]
    nlinarith only [hm, hxn]
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hy : z ≤ y := by
    obtain h | h : i = 1 ∨ i = 2 := by omega
    · subst i
      dsimp [z, y]
      norm_num
      linarith [r.d_one_gt]
    · subst i
      have hd : (613 : ℝ) / 1000 < r.d 2 := by
        have he := r.scale_two_lower (show 2 ≤ n by omega)
        unfold OrdinaryRows.d
        norm_num
        linarith
      dsimp [z, y]
      norm_num
      linarith
  have hc : c * x ≤ χ - x / 2 := by
    have hsq : 2 * (r.d n)^2 / n ≤ 1 / 2 :=
      (div_le_iff₀ hn₀).2 (by nlinarith only [r.d_sq_lt r.rank_pos le_rfl])
    have he : c * x = χ - x + x * (2 * (r.d n)^2 / n) := by
      rw [hχ_eq]
      unfold c upperWallSlope upperWallHeight
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hx₀]
  have hχratio : h = χ / (i : ℝ) := by
    unfold χ
    field_simp
  have hfit : firstCutsPolynomial (i : ℝ) x t y χ ≤ upperWallPositionError rows i t := by
    rw [upperWallPositionError_expand rows i t]
    change _ ≤ _ - (i : ℝ) * (1 - x) * c * x - (1 - x) * upperWallMargin i t h
    change rows.J i t ≤ t^2 * y at hq
    have hscaled := mul_le_mul_of_nonneg_left hc (mul_nonneg hi₀.le (sub_nonneg.2 hx₁))
    have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
    have hχt := mul_le_mul_of_nonneg_right ht2 hχ
    unfold upperWallMargin firstCutsPolynomial upperWallU
    rw [ite_eq_left hi₂, ← hχratio]
    change (2 * (i : ℝ) + y + χ) * (y - χ) - (i : ℝ) * (1 - x) * (χ - x / 2) +
        (2 * y - 3 * χ) * t - (1 - x) * (1 / 4 + t * (1 - 3 * h)) ≤
      ((i : ℝ) + y)^2 - ((i : ℝ) + χ)^2 + (2 * t + t^2) * (y - χ) - rows.J i t -
        (i : ℝ) * (1 - x) * c * x - (1 - x) * (1 / 4 + t * (1 - 3 * h))
    nlinarith only [hq, hscaled, hχt]
  have hp : 0 < firstCutsPolynomial (i : ℝ) x t z ξ := by
    obtain h | h : i = 1 ∨ i = 2 := by omega
    · subst i
      have hz' : z = 2 / 5 := by norm_num [z]
      have hξ' : ξ = 1 / 8 + 2 * x / 5 := by norm_num [ξ]
      rw [hz', hξ']
      simpa only [Nat.cast_one] using firstCutPolynomial_pos ⟨hx₀, by simpa using hxmax⟩ ht
    · subst i
      have hlim : x ≤ (1 : ℝ) / 2 := by norm_num at hxmax ⊢; linarith
      have hξ' : ξ = 1 / 4 + 2 * x / 5 := by dsimp [ξ]; norm_num
      have hz' : z = 3 / 5 := by norm_num [z]
      rw [hz', hξ']
      simpa only [Nat.cast_ofNat] using secondCutPolynomial_pos ⟨hx₀, hlim⟩ ht
  exact hp.le.trans ((firstCutsPolynomial_compare hi₁ hx ht.1 hz hy hχ hξ).trans hfit)

private def upperWallOffsetFloor (j : ℝ) : ℝ := 1 + (j - 6) / (j + 12)

private theorem upperWallOffsetFloor_step {j : ℝ} (hj : 6 ≤ j) :
    upperWallOffsetFloor (j + 1) - upperWallOffsetFloor j ≤ 1 / (2 * j + 6) := by
  have h₁ : 0 < j + 12 := by linarith
  have h₂ : 0 < j + 13 := by linarith
  have h₃ : 0 < 2 * j + 6 := by linarith
  have he : upperWallOffsetFloor (j + 1) - upperWallOffsetFloor j = 18 / ((j + 12) * (j + 13)) := by
    unfold upperWallOffsetFloor
    rw [show j + 1 + 12 = j + 13 by ring]
    field_simp
    ring
  rw [he]
  exact (div_le_div_iff₀ (mul_pos h₁ h₂) h₃).2 (by nlinarith only [sq_nonneg (j - 11 / 2)])

private theorem upperWallOffsetFloor_le_two {j : ℝ} (hj : 6 ≤ j) : upperWallOffsetFloor j ≤ 2 := by
  unfold upperWallOffsetFloor
  have h : (j - 6) / (j + 12) ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith

private theorem ordinaryRows_gap_small_offset {n : ℕ} (r : OrdinaryRows n) {j : ℕ}
    (hj : 1 ≤ j) (hjn : j < n) (hsmall : r.d (j + 1) ≤ 2) :
    1 / (2 * (j : ℝ) + 6) ≤ r.d (j + 1) - r.d j := by
  have hj₀ : (0 : ℝ) ≤ j := by positivity
  have hden : 0 < 2 * (j : ℝ) + 6 := by linarith
  have hs₁ := r.scale_step hj hjn
  have he : r.d (j + 1) - r.d j = r.scale (j + 1) - (r.scale j + 1) := by
    rw [r.d_succ_eq, OrdinaryRows.d]
    ring
  have hsum : r.scale (j + 1) + (r.scale j + 1) ≤ 2 * (j : ℝ) + 6 := by
    have h := r.scale_eq (j + 1)
    push_cast at h
    linarith
  rw [he]
  apply (div_le_iff₀ hden).2
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hs₁.le)
  nlinarith only [r.scale_succ_sq j hj hjn, hmul]

/-- The large-index lower offset estimate in Lemma 11.1. It follows by
comparison of successive increments with those of the rational lower bound. -/
private theorem ordinaryRows_offsetFloor_le {n : ℕ} (r : OrdinaryRows n) {j : ℕ}
    (hj : 6 ≤ j) (hjn : j ≤ n) : upperWallOffsetFloor j ≤ r.d j := by
  refine Nat.le_induction (motive := fun j _ => j ≤ n → upperWallOffsetFloor j ≤ r.d j) ?_ ?_ j hj hjn
  · intro h
    norm_num [upperWallOffsetFloor]
    exact (r.d_six_gt h).le
  · intro k hk ih hkn
    have hkR : (6 : ℝ) ≤ k := by exact_mod_cast hk
    by_cases h : r.d (k + 1) ≤ 2
    · have hg := ordinaryRows_gap_small_offset r (show 1 ≤ k by omega) hkn h
      have hf := upperWallOffsetFloor_step hkR
      push_cast
      linarith [ih (Nat.le_of_succ_le hkn)]
    · have hk₁ : (6 : ℝ) ≤ (↑(k + 1) : ℝ) := by exact_mod_cast (show 6 ≤ k + 1 by omega)
      exact (upperWallOffsetFloor_le_two hk₁).trans (le_of_not_ge h)

private def upperWallAux (j i y : ℝ) : ℝ :=
  y + (j - i) * ((2 + 1 / j) * upperWallSlope j y - (1 + y) / 2)

private theorem coefficients_floor {j : ℝ} (hj : 6 ≤ j) :
    let y := upperWallOffsetFloor j
    0 < upperWallSlope j y ∧ 5 / 9 ≤ upperWallSlope j y + 2 * upperWallHeight j y ∧
      0 ≤ upperWallAux j 3 y := by
  dsimp only
  let y := upperWallOffsetFloor j
  let c := upperWallSlope j y
  let D := j + 12
  have hj₀ : 0 < j := by linarith
  have hD : 0 < D := by unfold D; linarith
  have hc : j / D ≤ c := by
    have hsq : (4 * y - 2) / j ≤ 2 * y * upperWallHeight j y := by
      have he : 2 * y * upperWallHeight j y = 2 * y^2 / j := by unfold upperWallHeight; ring
      rw [he]
      apply div_le_div_of_nonneg_right _ hj₀.le
      nlinarith only [sq_nonneg (y - 1)]
    have he : y - 1 + (4 * y - 2) / j = j / D := by
      change _ = j / (j + 12)
      have hD' : j + 12 ≠ 0 := hD.ne'
      unfold y upperWallOffsetFloor
      field_simp
      ring
    change j / D ≤ y - 1 + 2 * y * upperWallHeight j y
    linarith
  have hz : 4 / D ≤ 2 * upperWallHeight j y := by
    have he : 2 * upperWallHeight j y = (4 * j + 12) / (D * j) := by
      change _ = (4 * j + 12) / ((j + 12) * j)
      have hD' : j + 12 ≠ 0 := hD.ne'
      unfold upperWallHeight y upperWallOffsetFloor
      field_simp
      ring
    rw [he]
    exact (div_le_div_iff₀ hD (mul_pos hD hj₀)).2 (by nlinarith only [hD])
  have hratio : 5 / 9 ≤ (j + 4) / D := (le_div_iff₀ hD).2 (by unfold D; linarith)
  have hratio' : (j + 4) / D = j / D + 4 / D := by ring
  refine ⟨(div_pos hj₀ hD).trans_le hc, ?_, ?_⟩
  · change 5 / 9 ≤ c + 2 * upperWallHeight j y
    linarith
  · change 0 ≤ upperWallAux j 3 y
    have hF : 0 ≤ 2 + 1 / j := by positivity
    have hm := mul_le_mul_of_nonneg_left hc hF
    have he : (2 + 1 / j) * (j / D) = (2 * j + 1) / D := by field_simp
    rw [he] at hm
    have hl : y + (j - 3) * ((2 * j + 1) / D - (1 + y) / 2) =
        (j^2 - 15 * j + 60) / (2 * D) := by
      change _ = (j^2 - 15 * j + 60) / (2 * (j + 12))
      have hD' : j + 12 ≠ 0 := hD.ne'
      unfold y upperWallOffsetFloor
      dsimp [D]
      field_simp
      ring
    have hp : 0 ≤ (j^2 - 15 * j + 60) / (2 * D) :=
      div_nonneg (by nlinarith only [sq_nonneg (j - 15 / 2)]) (by positivity)
    have hs := mul_le_mul_of_nonneg_left hm (show 0 ≤ j - 3 by linarith)
    unfold upperWallAux
    change 0 ≤ y + (j - 3) * ((2 + 1 / j) * c - (1 + y) / 2)
    nlinarith only [hl, hp, hs]

private theorem coefficients_from_lower {i j y z : ℝ} (hi : 3 ≤ i) (hij : i ≤ j)
    (hz : 0 ≤ z) (hy : z ≤ y) (hc₀ : 0 < upperWallSlope j z)
    (hc₁ : 5 / 9 ≤ upperWallSlope j z + 2 * upperWallHeight j z)
    (hH : 0 ≤ upperWallAux j 3 z) :
    0 < upperWallSlope j y ∧ 5 / 9 ≤ upperWallSlope j y + 2 * upperWallHeight j y ∧
      0 ≤ upperWallAux j i y := by
  have hj₀ : 0 < j := by linarith
  have hy₀ := hz.trans hy
  have hsq := div_le_div_of_nonneg_right ((sq_le_sq₀ hz hy₀).2 hy) hj₀.le
  have hc : upperWallSlope j z + (y - z) ≤ upperWallSlope j y := by
    unfold upperWallSlope upperWallHeight
    simp only [div_eq_mul_inv] at hsq ⊢
    nlinarith only [hsq]
  have hh : upperWallHeight j z ≤ upperWallHeight j y := div_le_div_of_nonneg_right hy hj₀.le
  refine ⟨by linarith, by linarith, ?_⟩
  let B := (2 + 1 / j) * upperWallSlope j y - (1 + y) / 2
  have hB : (2 + 1 / j) * upperWallSlope j z - (1 + z) / 2 ≤ B := by
    have hf : 0 ≤ 2 + 1 / j := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hc hf
    have h₂ := mul_nonneg (sub_nonneg.2 hy) (show 0 ≤ 3 / 2 + 1 / j by positivity)
    dsimp [B]
    nlinarith only [h₁, h₂]
  have hH3 : 0 ≤ y + (j - 3) * B := by
    unfold upperWallAux at hH
    have hmul := mul_le_mul_of_nonneg_left hB (show 0 ≤ j - 3 by linarith)
    linarith
  change 0 ≤ y + (j - i) * B
  by_cases h : 0 ≤ B
  · exact add_nonneg hy₀ (mul_nonneg (sub_nonneg.2 hij) h)
  · have hmul := mul_le_mul_of_nonpos_right (show j - i ≤ j - 3 by linarith) (le_of_not_ge h)
    linarith

private theorem ordinaryRows_coefficients {n : ℕ} (r : OrdinaryRows n) {i j : ℕ}
    (hi : 3 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    0 < upperWallSlope j (r.d j) ∧
      5 / 9 ≤ upperWallSlope j (r.d j) + 2 * upperWallHeight j (r.d j) ∧
      0 ≤ upperWallAux j i (r.d j) := by
  have hiR : (3 : ℝ) ≤ i := by exact_mod_cast hi
  have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hj : 3 ≤ j := hi.trans hij
  by_cases h : 6 ≤ j
  · have hR : (6 : ℝ) ≤ j := by exact_mod_cast h
    have hz : 0 ≤ upperWallOffsetFloor j := by
      unfold upperWallOffsetFloor
      exact add_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
    obtain ⟨hc₀, hc₁, hH⟩ := coefficients_floor hR
    exact coefficients_from_lower hiR hijR hz (ordinaryRows_offsetFloor_le r h hjn) hc₀ hc₁ hH
  · have hsmall := rowOffset_lower_small n r.scale r.scale_nonneg r.scale_two_lower
      (fun j hj' hjn' => r.scale_succ_sq j (by omega) hjn')
    interval_cases j
    · exact coefficients_from_lower hiR hijR (show 0 ≤ (748 : ℝ) / 1000 by norm_num)
        (hsmall.2.1 hjn).le (by norm_num [upperWallSlope, upperWallHeight])
        (by norm_num [upperWallSlope, upperWallHeight]) (by norm_num [upperWallAux, upperWallSlope, upperWallHeight])
    · exact coefficients_from_lower hiR hijR (show 0 ≤ (85 : ℝ) / 100 by norm_num)
        (hsmall.2.2.1 hjn).le (by norm_num [upperWallSlope, upperWallHeight])
        (by norm_num [upperWallSlope, upperWallHeight]) (by norm_num [upperWallAux, upperWallSlope, upperWallHeight])
    · exact coefficients_from_lower hiR hijR (show 0 ≤ (93 : ℝ) / 100 by norm_num)
        (hsmall.2.2.2.1 hjn).le (by norm_num [upperWallSlope, upperWallHeight])
        (by norm_num [upperWallSlope, upperWallHeight]) (by norm_num [upperWallAux, upperWallSlope, upperWallHeight])

theorem upperWallSlope_pos_of_ordinaryRows {n : ℕ} (r : OrdinaryRows n) (hn : 3 ≤ n) :
    0 < upperWallSlope n (r.d n) := (ordinaryRows_coefficients r hn le_rfl le_rfl).1

private theorem ordinaryRows_d_le_linear {n : ℕ} (r : OrdinaryRows n) {j : ℕ}
    (hj : 3 ≤ j) (hjn : j ≤ n) : r.d j ≤ ((j : ℝ) + 1) / 5 := by
  by_cases he : j = 3
  · subst j
    have h := r.scale_three_upper hjn
    unfold OrdinaryRows.d
    norm_num
    linarith
  · have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    have h := r.offset_lt_sqrt j (by omega) hjn
    have hr : Real.sqrt j / 2 ≤ ((j : ℝ) + 1) / 5 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).1
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
      have hp := mul_nonneg (show 0 ≤ (j : ℝ) - 4 by linarith)
        (show 0 ≤ (j : ℝ) - 1 / 4 by linarith)
      nlinarith only [hs, hp]
    exact h.le.trans hr

private theorem upperWall_gap_parentheses {j y g I : ℝ} (hj : 3 ≤ j) (hy : 0 ≤ y)
    (hg : 0 ≤ g) (hI : 0 ≤ I) (hgap : g * (2 * j + 2 + 2 * y + g) = 1 + y - I)
    (hg_upper : g ≤ (1 + y) / (2 * j + 2 + 2 * y)) (hy_upper : y ≤ (j + 1) / 5)
    (hc : 5 / 9 ≤ upperWallSlope j y + 2 * upperWallHeight j y) :
    I / 2 ≤ (1 + y) / 2 - j * (upperWallSlope (j + 1) (y + g) - upperWallSlope j y) ∧
      5 * I / 12 ≤ (j + 1) * (upperWallHeight j y - g) - (j + 1) / (6 * j) := by
  have hj₀ : 0 < j := by linarith
  have hj₁ : 0 < j + 1 := by linarith
  have hden : 0 < 2 * j + 2 + 2 * y := by linarith
  have hC : (y + g)^2 / (j + 1) ≤ y^2 / j + g^2 := by
    apply (div_le_iff₀ hj₁).2
    have he : (y^2 / j + g^2) * (j + 1) - (y + g)^2 = (y - j * g)^2 / j := by
      field_simp
      ring
    have hh : 0 ≤ (y - j * g)^2 / j := by positivity
    linarith only [he, hh]
  have hdiff : upperWallSlope (j + 1) (y + g) - upperWallSlope j y ≤ g * (1 + 2 * g) := by
    unfold upperWallSlope upperWallHeight
    simp only [div_eq_mul_inv] at hC ⊢
    nlinarith only [hC]
  have hgap₂ : 2 * j * g ≤ 1 + y := by
    have hl := (le_div_iff₀ hden).1 hg_upper
    nlinarith only [hl, mul_nonneg hg (show 0 ≤ 2 + 2 * y by linarith)]
  have hcauchy := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * j by positivity)
  have hprod := mul_le_mul_of_nonneg_right
    (show 2 * j * (1 + 2 * g) ≤ 2 * j + 2 + 2 * y + g by nlinarith only [hgap₂, hg]) hg
  refine ⟨by nlinarith only [hcauchy, hprod, hgap], ?_⟩
  let z := upperWallHeight j y
  have hz : j * z = y := by unfold z upperWallHeight; field_simp
  have he : 2 * (j + 1 + y) * (z - g) = upperWallSlope j y + 2 * z + I + g^2 := by
    change 2 * (j + 1 + y) * (z - g) = y - 1 + 2 * y * z + 2 * z + I + g^2
    linear_combination 2 * hz - hgap
  have hz₀ : 0 ≤ z - g := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 2 * (j + 1 + y))
    rw [he]
    nlinarith only [hc, hI, sq_nonneg g]
  have hscale := mul_le_mul_of_nonneg_right (show 2 * (j + 1 + y) ≤ (12 / 5) * (j + 1) by
    linarith only [hy_upper]) hz₀
  have hC' : (j + 1) / (6 * j) ≤ (5 / 12) * (5 / 9) := by
    apply (div_le_iff₀ (show 0 < 6 * j by positivity)).2
    nlinarith only [hj]
  change 5 * I / 12 ≤ (j + 1) * (z - g) - (j + 1) / (6 * j)
  nlinarith only [he, hc, hscale, hC', sq_nonneg g]

/-- The quantity E_j in the induction in Lemma 11.1. -/
private def upperWallSectionError (i y₀ U q j y : ℝ) : ℝ :=
  (i + y₀)^2 - i^2 * ((1 + upperWallHeight j y)^2 + (j - i) * upperWallSlope j y / j^2) +
    U * (y₀ - i * upperWallHeight j y - (1 - i / j) / 6) - q

private theorem upperWallSectionError_identity {i y₀ U q j y z I : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hsq : (j + 1 + z)^2 = (j + 1 + y)^2 + 1 + y - I) :
    j * (j + 1)^2 / i^2 * (upperWallSectionError i y₀ U q (j + 1) z - upperWallSectionError i y₀ U q j y) =
      upperWallAux j i y + upperWallSlope j y / 2 + j * I +
        (j + 1 - i) * ((1 + y) / 2 - j * (upperWallSlope (j + 1) z - upperWallSlope j y)) +
        U * j / i * ((j + 1) * (upperWallHeight j y - (z - y)) - (j + 1) / (6 * j)) := by
  have hden₀ := hi.ne'
  have hden₁ := hj.ne'
  have hden₂ : j + 1 ≠ 0 := by linarith
  have hdiff : j * (j + 1)^2 / i^2 * (upperWallSectionError i y₀ U q (j + 1) z -
      upperWallSectionError i y₀ U q j y) -
      (upperWallAux j i y + upperWallSlope j y / 2 + j * I +
        (j + 1 - i) * ((1 + y) / 2 - j * (upperWallSlope (j + 1) z - upperWallSlope j y)) +
        U * j / i * ((j + 1) * (upperWallHeight j y - (z - y)) - (j + 1) / (6 * j))) =
      j * ((j + 1 + y)^2 + 1 + y - I - (j + 1 + z)^2) := by
    unfold upperWallSectionError upperWallAux upperWallSlope upperWallHeight
    field_simp
    ring
  linarith only [hdiff, congrArg (fun s : ℝ => j * s) hsq]

private theorem sectionError_step {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) (hjn : j < n) {U q : ℝ} (hU : 0 ≤ U) :
    upperWallAux j i (r.d j) + ((j : ℝ) + 1 / 2 + 5 * U * j / (12 * i)) * rows.J j 1 ≤
      (j : ℝ) * ((j : ℝ) + 1)^2 / (i : ℝ)^2 *
        (upperWallSectionError i (r.d i) U q ((j : ℝ) + 1) (r.d (j + 1)) -
          upperWallSectionError i (r.d i) U q j (r.d j)) := by
  let J : ℝ := j
  let A : ℝ := i
  let y := r.d j
  let z := r.d (j + 1)
  let g := z - y
  let I := rows.J j 1
  have hj : 3 ≤ j := hi.trans hij
  have hJR : 3 ≤ J := by unfold J; exact_mod_cast hj
  have hAR : 3 ≤ A := by unfold A; exact_mod_cast hi
  have hJ : 0 < J := by linarith
  have hA : 0 < A := by linarith
  have hij' : A ≤ J := by unfold A J; exact_mod_cast hij
  have h_y : 0 ≤ y := (r.d_pos (by omega : 1 ≤ j) hjn.le).le
  have h_g : 0 ≤ g := sub_nonneg.2 (r.d_step (by omega) hjn).le
  have h_I : 0 ≤ I := (rows.J_one_pos (by omega) hjn).le
  have hₛ : r.scale j = J + y := r.scale_eq j
  obtain ⟨_, hg₁, _, _, hgupper, _⟩ := rows.gap_step (by omega : 1 ≤ j) hjn
  change g * (2 * r.scale j + 2 + g) = 1 + y - I at hg₁
  change g ≤ (1 + y) / (2 * r.scale j + 2) at hgupper
  rw [hₛ] at hg₁ hgupper
  have hg₁' : g * (2 * J + 2 + 2 * y + g) = 1 + y - I := by nlinarith only [hg₁]
  have hgupper' : g ≤ (1 + y) / (2 * J + 2 + 2 * y) := by
    rwa [show 2 * J + 2 + 2 * y = 2 * (J + y) + 2 by ring]
  obtain ⟨hc, hcz, _⟩ := ordinaryRows_coefficients r hi hij hjn.le
  have hlin := ordinaryRows_d_le_linear r hj hjn.le
  obtain ⟨h₁, h₂⟩ := upperWall_gap_parentheses hJR h_y h_g h_I hg₁' hgupper' hlin hcz
  have h_plus : y + g = z := by unfold g; ring
  rw [h_plus] at h₁
  have hsq : (J + 1 + z)^2 = (J + 1 + y)^2 + 1 + y - I := by
    have h := rows.endpoint j (by omega) hjn
    have hₛ' := r.scale_eq (j + 1)
    push_cast at hₛ'
    change (r.scale (j + 1))^2 - 2 = (r.scale j)^2 + 2 * r.scale j + y - I at h
    change r.scale (j + 1) = J + 1 + z at hₛ'
    rw [hₛ', hₛ] at h
    nlinarith only [h]
  have hiden := upperWallSectionError_identity (y₀ := r.d i) (U := U) (q := q) hA hJ hsq
  change upperWallAux J A y + (J + 1 / 2 + 5 * U * J / (12 * A)) * I ≤ _
  rw [hiden]
  change _ ≤ upperWallAux J A y + upperWallSlope J y / 2 + J * I +
    (J + 1 - A) * ((1 + y) / 2 - J * (upperWallSlope (J + 1) z - upperWallSlope J y)) +
    U * J / A * ((J + 1) * (upperWallHeight J y - g) - (J + 1) / (6 * J))
  have hm₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ J + 1 - A by linarith)
  have hm₂ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U * J / A by positivity)
  have hI' := mul_le_mul_of_nonneg_right hij' h_I
  change 0 < upperWallSlope J y at hc
  simp only [div_eq_mul_inv, mul_inv_rev] at hm₁ hm₂ ⊢
  norm_num at hm₁ hm₂ ⊢
  nlinarith only [hm₁, hm₂, hI', hc]

private theorem upperWallSectionError_diag {i y U q : ℝ} (hi : 0 < i) :
    upperWallSectionError i y U q i y = -q := by
  have := hi.ne'
  unfold upperWallSectionError upperWallHeight
  field_simp
  ring

private theorem upperWallSectionError_final {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    {i : ℕ} (hi : 3 ≤ i) (hin : i < n) (t : ℝ) :
    upperWallSectionError i (r.d i) (upperWallU t) (rows.J i t) n (r.d n) =
      upperWallPositionError rows i t := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hi₂ : ¬ i ≤ 2 := by omega
  rw [upperWallPositionError_expand]
  unfold upperWallSectionError upperWallHeight upperWallMargin
  rw [ite_eq_right hi₂]
  field_simp
  ring

private theorem upperWall_integral_le {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsmall : i ≤ 5 → rows.J i t ≤ t^2 * r.d i) :
    2 * rows.J i t ≤ upperWallU t * r.d i := by
  have hd := r.d_pos hi hin.le
  have hU := upperWallU_ge_three_mul_sq ht
  have ht2 : 0 ≤ t^2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hU hd.le
  by_cases h : i ≤ 5
  · nlinarith only [hsmall h, hmul, mul_nonneg ht2 hd.le]
  · have hi₆ : 6 ≤ i := by omega
    have hd₁ : 1 ≤ r.d i := (r.d_six_gt (hi₆.trans hin.le)).le.trans (r.d_mono (by norm_num) hi₆ hin.le)
    have hb := (integratedWidth_bounds ht).2
    have hJ : rows.J i t ≤ integratedWidth t := sub_nonneg.1 (rows.J_difference_bounds hi hin ht).1
    have hw := mul_le_mul_of_nonneg_left ((min_le_right (beta t) (integratedWidth 1)).trans
      integratedWidth_one_lt.le) ht2
    have hd₂ := mul_le_mul_of_nonneg_left hd₁ ht2
    nlinarith only [hJ, hb, hw, hd₂, hmul]

private theorem upperWallPositionError_later_cuts {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r)
    {i : ℕ} (hi : 3 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsmall : i ≤ 5 → rows.J i t ≤ t^2 * r.d i) : 0 ≤ upperWallPositionError rows i t := by
  let U := upperWallU t
  let q := rows.J i t
  let y := r.d i
  let A : ℝ := i
  let E (j : ℕ) := upperWallSectionError A y U q j (r.d j)
  have hA₃ : 3 ≤ A := by unfold A; exact_mod_cast hi
  have hA : 0 < A := by linarith
  have hy : 0 < y := r.d_pos (by omega) hin.le
  have hU : 0 ≤ U := upperWallU_nonneg ht.1
  have hq₀ : 0 ≤ q := rows.J_nonneg (by omega) hin ht
  have hqI : q ≤ rows.J i 1 := rows.J_le_one (by omega) hin ht
  have hIy : rows.J i 1 ≤ y := (rows.gap_step (by omega) hin).1
  have hqy := hqI.trans hIy
  have hUq : 2 * q ≤ U * y := upperWall_integral_le rows (by omega) hin ht hsmall
  have hdiag : E i = -q := by unfold E; exact upperWallSectionError_diag hA
  have hstep (j : ℕ) (hij : i ≤ j) (hjn : j < n) :
      upperWallAux j i (r.d j) + ((j : ℝ) + 1 / 2 + 5 * U * j / (12 * A)) * rows.J j 1 ≤
        (j : ℝ) * ((j : ℝ) + 1)^2 / A^2 * (E (j + 1) - E j) := by
    unfold E
    push_cast
    exact sectionError_step rows hi hij hjn hU
  have hbase : 0 ≤ E (i + 1) := by
    have hstep₀ := hstep i le_rfl hin
    have hA₁ : 0 < A + 1 := by linarith
    have hAne := hA.ne'
    have he₁ : A * (A + 1)^2 / A^2 = (A + 1)^2 / A := by field_simp
    have he₂ : 5 * U * A / (12 * A) = 5 * U / 12 := by field_simp
    have hDiagAux : upperWallAux A A y = y := by simp [upperWallAux]
    change upperWallAux A A y + (A + 1 / 2 + 5 * U * A / (12 * A)) * rows.J i 1 ≤
      A * (A + 1)^2 / A^2 * (E (i + 1) - E i) at hstep₀
    rw [hdiag, he₁, he₂, hDiagAux] at hstep₀
    have hcoeff : 0 ≤ A + 1 / 2 + 5 * U / 12 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hqI hcoeff
    have hFactor : (A + 1)^2 / A = A + 2 + 1 / A := by field_simp; ring
    have hb : y - (3 / 2 + 1 / A) * q + 5 * U * q / 12 ≤ (A + 1)^2 / A * E (i + 1) := by
      rw [hFactor] at hstep₀ ⊢
      nlinarith only [hstep₀, hscaled]
    have h1A : 1 / A ≤ 1 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA₃
    have hUy : 2 * q / y ≤ U := (div_le_iff₀ hy).2 (by nlinarith only [hUq])
    have hprod : 0 ≤ (y - q) * (1 - 5 * q / (6 * y)) := by
      have hratio : 5 * q / (6 * y) ≤ 1 := by
        apply (div_le_iff₀ (show 0 < 6 * y by positivity)).2
        nlinarith only [hqy, hy]
      exact mul_nonneg (sub_nonneg.2 hqy) (sub_nonneg.2 hratio)
    have h11 : 0 ≤ y - (3 / 2 + 1 / A) * q + 5 * U * q / 12 := by
      have h₁ := mul_le_mul_of_nonneg_right h1A hq₀
      have h₂ := mul_le_mul_of_nonneg_right hUy hq₀
      have hDiv : y * (5 * q / (6 * y)) = 5 * q / 6 := by
        have := hy.ne'
        field_simp
      have he : (y - q) * (1 - 5 * q / (6 * y)) = y - (11 / 6) * q + q * (5 * q / (6 * y)) := by
        nlinarith only [hDiv]
      rw [he] at hprod
      simp only [div_eq_mul_inv, mul_inv_rev] at hprod h₁ h₂ ⊢
      norm_num at hprod h₁ h₂ ⊢
      nlinarith only [hprod, h₁, h₂]
    exact nonneg_of_mul_nonneg_right (h11.trans hb) (by positivity)
  have hnonneg (j : ℕ) (hij : i + 1 ≤ j) (hjn : j ≤ n) : 0 ≤ E j := by
    refine Nat.le_induction (motive := fun j _ => j ≤ n → 0 ≤ E j)
      (fun _ => hbase) (fun k hik ih hkn => ?_) j hij hjn
    have hki : i ≤ k := by omega
    have hk_le := Nat.le_of_succ_le hkn
    have haux := (ordinaryRows_coefficients r hi hki hk_le).2.2
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkJ := (rows.J_one_pos (by omega) hkn).le
    have hs := hstep k hki hkn
    have hcoeff : 0 ≤ (k : ℝ) + 1 / 2 + 5 * U * k / (12 * A) := by positivity
    have hcoef' : 0 < (k : ℝ) * ((k : ℝ) + 1)^2 / A^2 := by positivity
    have hΔ : 0 ≤ E (k + 1) - E k := nonneg_of_mul_nonneg_right
      ((add_nonneg haux (mul_nonneg hcoeff hkJ)).trans hs) hcoef'
    linarith only [hΔ, ih hk_le]
  have h := hnonneg n hin le_rfl
  unfold E A y U q at h
  rwa [upperWallSectionError_final rows hi hin t] at h

/-- The ratio G_i in Lemma 11.1. -/
def upperWallPositionRatio {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (i : ℕ) (t : ℝ) : ℝ :=
  let x := (i : ℝ) / n
  (rows.position i t - x^2 * upperWallPosition r t) / ((i : ℝ) * (1 - x))

/-- Lemma 11.1, from the ordinary and completed rows and the integrated
small-row bound of Lemma 9.3. -/
theorem upperWall_positions {n : ℕ} {r : OrdinaryRows n} (rows : CompleteRows r) (hn : 4 ≤ n)
    {i : ℕ} (hi : 1 ≤ i) (hin : i < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsmall : i ≤ 5 → rows.J i t ≤ t^2 * r.d i) :
    upperWallR t (upperWallHeight n (r.d n)) + upperWallSlope n (r.d n) * ((i : ℝ) / n) +
      upperWallMargin i t (upperWallHeight n (r.d n)) / (i : ℝ) ≤ upperWallPositionRatio rows i t := by
  have he : 0 ≤ upperWallPositionError rows i t := by
    by_cases h : i ≤ 2
    · exact upperWallPositionError_first_cuts rows hn hi h ht (hsmall (by omega))
    · exact upperWallPositionError_later_cuts rows (by omega) hin ht hsmall
  let x := (i : ℝ) / n
  let h := upperWallHeight n (r.d n)
  let c := upperWallSlope n (r.d n)
  let W := upperWallMargin i t h
  have hi₀ : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : x < 1 := (div_lt_iff₀ hn₀).2 (by simpa using (show (i : ℝ) < n by exact_mod_cast hin))
  change upperWallR t h + c * x + W / (i : ℝ) ≤
    (rows.position i t - x^2 * upperWallPosition r t) / ((i : ℝ) * (1 - x))
  apply (le_div_iff₀ (mul_pos hi₀ (sub_pos.2 hx))).2
  change 0 ≤ rows.position i t - x^2 * upperWallPosition r t -
    (i : ℝ) * (1 - x) * (upperWallR t h + c * x) - (1 - x) * W at he
  have hcancel : W / (i : ℝ) * ((i : ℝ) * (1 - x)) = (1 - x) * W := by
    have := hi₀.ne'
    field_simp
  nlinarith only [he, hcancel]

end

end SJA
