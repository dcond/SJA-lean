module

public import SJA.VelocityInterval
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

/-- The force in the velocity equation (5.4). -/
def velocityForce {ι : Type*} [Fintype ι] (ω velocities positions : ι → ℝ) (v Z : ℝ) : ℝ :=
  (1 / 2) * ∑ i, ω i * (v - velocities i) * (Z / v - positions i / velocities i)

/-- The surrounding notation is that of (9.5), with `Z` the position used to test the wall. -/
def contactTerm (v Z w Y : ℝ) : ℝ := 2 * Z - Z * (w / v) - Y / (w / v)

def contactTheta (t v Z χ : ℝ) : ℝ := 1 + (v^3 - Z * χ) / (2 * t * v^2)

/-- The right-hand side of the translation identity after moving its sum to the left. -/
def translationBaseline (n t v X : ℝ) : ℝ := v / (v + 2 * t) - 2 * n / X

/-- The coefficient of an earlier row's weight in the translation identity (5.3). -/
def translationTerm (n i t v w X Y : ℝ) : ℝ :=
  n - i - (i - n * Y / X) * (2 * t * (v - w) / ((v + 2 * t) * w))

theorem translationTerm_ratio {n i t v w X Y : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hden : v + 2 * t ≠ 0) :
    translationTerm n i t v w X Y =
      n - i - (i - n * Y / X) * (2 * t * (1 - w / v) / ((v + 2 * t) * (w / v))) := by
  have hfrac : 2 * t * (v - w) / ((v + 2 * t) * w) =
      2 * t * (1 - w / v) / ((v + 2 * t) * (w / v)) := by
    field_simp
  rw [translationTerm, hfrac]

theorem translationBaseline_mono {n t v X Z : ℝ} (hn : 0 ≤ n)
    (hX : 0 < X) (hXZ : X ≤ Z) :
    translationBaseline n t v X ≤ translationBaseline n t v Z := by
  unfold translationBaseline
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hX hXZ) _

/-- Replacing the actual position by the upper wall position in (5.3) gives
the weighted translation bound used above (11.2). -/
theorem upper_wall_translation_bound {ι : Type*} [Fintype ι]
    {ω w Y i : ι → ℝ} {n t v X Z : ℝ}
    (hn : 0 ≤ n) (ht : 0 ≤ t) (hv : 0 < v) (hX : 0 < X) (hXZ : X ≤ Z)
    (hw : ∀ j, 0 < w j ∧ w j ≤ v) (hY : ∀ j, 0 ≤ Y j) (hω : ∀ j, 0 ≤ ω j)
    (htrans : (∑ j, ω j * translationTerm n (i j) t v (w j) X (Y j)) =
      translationBaseline n t v X) :
    (∑ j, ω j * translationTerm n (i j) t v (w j) Z (Y j)) ≤ translationBaseline n t v Z := by
  calc
    _ ≤ ∑ j, ω j * translationTerm n (i j) t v (w j) X (Y j) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hω j)
      unfold translationTerm
      apply sub_le_sub_left
      have hcoef : i j - n * Y j / X ≤ i j - n * Y j / Z :=
        sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg hn (hY j)) hX hXZ) _
      have hw' := (hw j).1
      have hdiff := sub_nonneg.2 (hw j).2
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := htrans
    _ ≤ _ := translationBaseline_mono hn hX hXZ

theorem upper_wall_dilation_bound {ι : Type*} [Fintype ι] {ω Y : ι → ℝ} {n X Z : ℝ}
    (hXZ : X ≤ Z) (hω : ∀ j, 0 ≤ ω j)
    (hdil : ∑ j, ω j * (X - Y j) = 2 * (n - 1)) :
    2 * (n - 1) ≤ ∑ j, ω j * (Z - Y j) := by
  rw [← hdil]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sub_le_sub_right hXZ _) (hω j)

theorem contactTerm_eq (v Z w Y : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    contactTerm v Z w Y = Z - Y + (v - w) * (Z / v - Y / w) := by
  unfold contactTerm
  rw [div_div_eq_mul_div]
  field_simp
  ring

/-- The common test with the correction for the difference between the actual
position `X` and the wall comparison position `Z`. -/
theorem contact_sum_identity {ι : Type*} [Fintype ι]
    (ω velocities positions : ι → ℝ) (n v X Z : ℝ)
    (hv : v ≠ 0) (hw : ∀ i, velocities i ≠ 0)
    (hdil : ∑ i, ω i * (X - positions i) = 2 * (n - 1)) :
    2 * (n - 1 + velocityForce ω velocities positions v X) =
      (∑ i, ω i * contactTerm v Z (velocities i) (positions i)) +
        (X - Z) * ∑ i, ω i * (2 - velocities i / v) := by
  unfold velocityForce
  calc
    _ = (∑ i, ω i * (X - positions i)) +
        ∑ i, ω i * (v - velocities i) * (X / v - positions i / velocities i) := by
      rw [hdil]
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      funext i
      rw [contactTerm_eq _ _ _ _ hv (hw i)]
      field_simp
      ring

theorem contact_derivative_identity {t v X Z χ w v' ψ : ℝ}
    (ht : t ≠ 0) (hv : v ≠ 0) (hX : X ≠ 0) (hwall : v - t * w = χ)
    (hode : t * v' = v - v^2 * (v + 2 * t) / X + 2 * t * v^2 / X * ψ) :
    t * X * (v' - w) = 2 * t * v^2 * (ψ - contactTheta t v Z χ) + (X - Z) * χ := by
  have hode' : X * (t * v') = X * v - v^2 * (v + 2 * t) + 2 * t * v^2 * ψ := by
    rw [hode]
    field_simp
  unfold contactTheta
  field_simp
  rw [← hwall]
  linear_combination hode'

/-- The signs `σ = 1` and `σ = -1` give the lower and upper tests in (9.6). -/
theorem contact_derivative_sign_of_weighted_comparison {ι : Type*} [Fintype ι]
    {ω velocities positions : ι → ℝ} {n t v X Z χ w v' σ : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hX : 0 < X) (hχ : 0 ≤ χ)
    (hw : ∀ i, 0 < velocities i) (hω : ∀ i, 0 ≤ ω i) (hratio : ∀ i, velocities i / v ≤ 2)
    (hdil : ∑ i, ω i * (X - positions i) = 2 * (n - 1))
    (hwall : v - t * w = χ)
    (hode : t * v' = v - v^2 * (v + 2 * t) / X +
      2 * t * v^2 / X * velocityForce ω velocities positions v X)
    (hside : 0 ≤ σ * (X - Z))
    (hcomparison : 0 < σ * ((∑ i, ω i * contactTerm v Z (velocities i) (positions i)) -
      2 * (n - 1 + contactTheta t v Z χ))) :
    0 < σ * (v' - w) := by
  have hsum := contact_sum_identity ω velocities positions n v X Z hv.ne'
    (fun i => (hw i).ne') hdil
  have hsign : 0 ≤ ∑ i, ω i * (2 - velocities i / v) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hω i) (sub_nonneg.2 (hratio i))
  have hψ : 0 < σ * (velocityForce ω velocities positions v X - contactTheta t v Z χ) := by
    have hsum' := congrArg (fun q : ℝ => σ * q) hsum
    nlinarith [mul_nonneg hside hsign]
  have hderiv := contact_derivative_identity (Z := Z) ht.ne' hv.ne' hX.ne' hwall hode
  have hpositive : 0 < t * X * (σ * (v' - w)) := by
    have hderiv' := congrArg (fun q : ℝ => σ * q) hderiv
    have hfactor : 0 < 2 * t * v^2 := by positivity
    nlinarith [mul_pos hfactor hψ, mul_nonneg hside hχ]
  exact (mul_pos_iff_of_pos_left (mul_pos ht hX)).1 hpositive

/-- The limit of (9.5) at zero follows from the first derivatives of the wall data. -/
theorem tendsto_contactTheta_at_zero {v Z χ : ℝ → ℝ} {s w : ℝ} (hs : s ≠ 0)
    (hv0 : v 0 = s) (hZ0 : Z 0 = s^2) (hχ0 : χ 0 = s)
    (hv : HasDerivAt v w 0) (hZ : HasDerivAt Z (2 * s) 0) (hχ : HasDerivAt χ 0 0) :
    Tendsto (fun t => contactTheta t (v t) (Z t) (χ t)) (𝓝[≠] 0) (𝓝 (3 / 2 * w)) := by
  have hn : HasDerivAt (fun t => (v t)^3 - Z t * χ t) (s^2 * (3 * w - 2)) 0 := by
    convert (hv.fun_pow 3).fun_sub (hZ.fun_mul hχ) using 1
    simp only [hv0, hZ0, hχ0]
    ring
  have hquot : Tendsto (fun t => ((v t)^3 - Z t * χ t) / t) (𝓝[≠] 0)
      (𝓝 (s^2 * (3 * w - 2))) := by
    convert hn.tendsto_slope_zero using 1
    funext t
    simp only [zero_add, hv0, hZ0, hχ0, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  have hv2 : Tendsto (fun t => 2 * (v t)^2) (𝓝[≠] 0) (𝓝 (2 * s^2)) := by
    have hcont : ContinuousAt (fun t => 2 * (v t)^2) 0 :=
      continuousAt_const.mul (hv.continuousAt.pow 2)
    have hwithin : ContinuousWithinAt _ ({0} : Set ℝ)ᶜ 0 := hcont.continuousWithinAt
    change Tendsto _ (𝓝[≠] 0) (𝓝 (2 * (v 0)^2)) at hwithin
    simpa only [hv0] using hwithin
  have hne : 2 * s^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hs)
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add (hquot.div hv2 hne)
  convert h using 1
  · funext t
    unfold contactTheta
    simp only [Pi.div_apply]
    rw [div_div]
    congr 2
    ring
  · congr 1
    field_simp
    ring

end

end SJA
