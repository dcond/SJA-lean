module

public import SJA.TrialBodies
public import SJA.Translation
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

@[expose] public section

open Finset PowerSeries
open scoped BigOperators PowerSeries

namespace SJA

noncomputable section

private def trialFaceVolume (k : ℕ) : ℝ := Q (trialEntries k 0)

private theorem trialFaceVolume_eq (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Q (trialEntries k u) = trialFaceVolume k := by
  have he : translateEntries (trialEntries k 0) u = trialEntries k u := by
    funext i
    simp [translateEntries, trialEntries]
  rw [← he]
  exact Q_translateEntries _ _ (sorted_trialEntries k le_rfl).1
    (he.symm ▸ (sorted_trialEntries k hu).1)

private theorem partialSum_trialEntries_prefix {i k : ℕ} (hi : i ≤ k) (u : ℝ) :
    partialSum (trialEntries k u) i = (i : ℝ) ^ 2 / 2 + i * u := by
  rw [← partialSum_takePrefix (trialEntries k u) hi le_rfl, takePrefix_trialEntries,
    partialSum_trialEntries]

private theorem centroidHeight_trialEntries {i k : ℕ} (hk : 0 < k) (hi : i ≤ k) (u : ℝ) :
    centroidHeight (trialEntries k u) i = (i : ℝ) * ((k - i : ℕ) : ℝ) / 2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [centroidHeight, partialSum_trialEntries, partialSum_trialEntries_prefix hi,
    Nat.cast_sub hi]
  field_simp
  ring

private theorem suffixSum_trialEntries {i k : ℕ} (hi : i ≤ k) (u : ℝ) :
    partialSum (trialEntries k u) k - partialSum (trialEntries k u) i =
      ((k : ℝ) + u) * ((k - i : ℕ) : ℝ) - (((k - i : ℕ) : ℝ) ^ 2) / 2 := by
  rw [partialSum_trialEntries, partialSum_trialEntries_prefix hi, Nat.cast_sub hi]
  ring

private theorem factorial_nonzero (n : ℕ) : (n.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem normalize_binomial_product {i k : ℕ} (hi : i ≤ k) (h x y : ℝ) :
    (k.choose i : ℝ) * h * x * y / (k.factorial : ℝ) =
      h * (x / (i.factorial : ℝ)) * (y / ((k - i).factorial : ℝ)) := by
  rw [Nat.cast_choose ℝ hi]
  field_simp [factorial_nonzero]

private def normalizedTrialVolume (u : ℝ) (k : ℕ) : ℝ := trialVolume k u / (k.factorial : ℝ)

private def trialBodySeries (u : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (normalizedTrialVolume u)

private def trialFaceSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 0 else trialFaceVolume k / (k.factorial : ℝ)

private def degreeDerivative (F : ℝ⟦X⟧) : ℝ⟦X⟧ := X * derivative F

private def weightedFaceSeries : ℝ⟦X⟧ := degreeDerivative trialFaceSeries

private def squareWeightedFaceSeries : ℝ⟦X⟧ := degreeDerivative weightedFaceSeries

@[simp] private theorem coeff_trialBodySeries (u : ℝ) (k : ℕ) :
    coeff k (trialBodySeries u) = normalizedTrialVolume u k := coeff_mk _ _

private theorem coeff_degreeDerivative (F : ℝ⟦X⟧) (k : ℕ) :
    coeff k (degreeDerivative F) = (k : ℝ) * coeff k F := by
  cases k with
  | zero => simp [degreeDerivative]
  | succ k => rw [degreeDerivative, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem coeff_trialFaceSeries (k : ℕ) :
    coeff k trialFaceSeries = if k = 0 then 0 else trialFaceVolume k / (k.factorial : ℝ) :=
  coeff_mk _ _

@[simp] private theorem coeff_weightedFaceSeries (k : ℕ) :
    coeff k weightedFaceSeries = (k : ℝ) * (trialFaceVolume k / (k.factorial : ℝ)) := by
  rw [weightedFaceSeries, coeff_degreeDerivative, coeff_trialFaceSeries]
  by_cases h : k = 0 <;> simp [h]

@[simp] private theorem coeff_squareWeightedFaceSeries (k : ℕ) :
    coeff k squareWeightedFaceSeries = (k : ℝ)^2 * (trialFaceVolume k / (k.factorial : ℝ)) := by
  rw [squareWeightedFaceSeries, coeff_degreeDerivative, coeff_weightedFaceSeries, pow_two, mul_assoc]

private theorem coeff_mul_eq_sum_fin_of_const_right_zero (F G : ℝ⟦X⟧)
    (hG : coeff 0 G = 0) (k : ℕ) :
    coeff k (F * G) = ∑ i : Fin k, coeff i.val F * coeff (k - i.val) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    Nat.sub_self, hG, mul_zero, add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => coeff i F * coeff (k - i) G) k).symm

/-- The square of the weighted face series comes from the arithmetic
centroid heights in the face cone formula. -/
private theorem trial_face_series_identity :
    weightedFaceSeries - trialFaceSeries = (1 / 2 : ℝ) • (weightedFaceSeries * weightedFaceSeries) := by
  ext k
  cases k with
  | zero =>
    have hz : coeff 0 weightedFaceSeries = 0 := by simp
    rw [map_sub, coeff_smul, smul_eq_mul, coeff_mul_eq_sum_fin_of_const_right_zero _ _ hz,
      hz, coeff_trialFaceSeries]
    simp
  | succ n =>
    have hz : coeff 0 weightedFaceSeries = 0 := by simp
    rw [map_sub, coeff_smul, smul_eq_mul, coeff_mul_eq_sum_fin_of_const_right_zero _ _ hz,
      Fin.sum_univ_succ]
    simp only [coeff_weightedFaceSeries, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
      Fin.val_succ, coeff_trialFaceSeries, Nat.succ_ne_zero, ite_false]
    have hleft :
        ((n + 1 : ℕ) : ℝ) * (trialFaceVolume (n + 1) / ((n + 1).factorial : ℝ)) -
          trialFaceVolume (n + 1) / ((n + 1).factorial : ℝ) =
          (n : ℝ) * trialFaceVolume (n + 1) / ((n + 1).factorial : ℝ) := by
      push_cast
      ring
    rw [hleft, mul_sum]
    by_cases hn : n = 0
    · subst n
      simp
    · have h := cone_Q (Nat.pos_of_ne_zero hn) (trialEntries (n + 1) 0)
        (sorted_trialEntries _ le_rfl)
      have h' := congrArg (fun r : ℝ => r / ((n + 1).factorial : ℝ)) h
      simp only [Finset.sum_div] at h'
      refine h'.trans (sum_congr rfl fun j _ => ?_)
      have hj : j.val + 1 ≤ n + 1 := Nat.succ_le_succ j.isLt.le
      rw [takePrefix_trialEntries, takeSuffix_trialEntries, Nat.sub_sub_self hj,
        trialFaceVolume_eq _ (by positivity : 0 ≤ (0 : ℝ) + ((j.val + 1 : ℕ) : ℝ)),
        centroidHeight_trialEntries (Nat.succ_pos n) hj,
        normalize_binomial_product hj]
      change _ * (trialFaceVolume (j.val + 1) / _) * _ = _
      ring

/-- The formal derivative of the face identity, multiplied by the variable. -/
private theorem squareWeightedFaceSeries_eq :
    squareWeightedFaceSeries = weightedFaceSeries + squareWeightedFaceSeries * weightedFaceSeries := by
  have hl : degreeDerivative (weightedFaceSeries - trialFaceSeries) =
      squareWeightedFaceSeries - weightedFaceSeries := by
    change X * derivative (weightedFaceSeries - trialFaceSeries) =
      X * derivative weightedFaceSeries - X * derivative trialFaceSeries
    rw [map_sub, mul_sub]
  have hr : degreeDerivative ((1 / 2 : ℝ) • (weightedFaceSeries * weightedFaceSeries)) =
      squareWeightedFaceSeries * weightedFaceSeries := by
    calc
      _ = (1 / 2 : ℝ) • (X * (weightedFaceSeries * derivative weightedFaceSeries +
          weightedFaceSeries * derivative weightedFaceSeries)) := by
        simp only [degreeDerivative, Derivation.map_smul, Derivation.leibniz, smul_eq_mul,
          mul_smul_comm]
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • (squareWeightedFaceSeries * weightedFaceSeries)) := by
        rw [two_smul]
        congr 1
        unfold squareWeightedFaceSeries degreeDerivative
        ring
      _ = _ := by norm_num [smul_smul]
  have h := congrArg degreeDerivative trial_face_series_identity
  rw [hl, hr] at h
  exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)

/-- Common translation shifts the normalized body series by one degree. -/
private theorem trial_series_translation {u : ℝ} (hu : 0 ≤ u) :
    trialBodySeries u * weightedFaceSeries = X * trialBodySeries (u + 1) := by
  ext k
  have hz : coeff 0 weightedFaceSeries = 0 := by simp
  rw [coeff_mul_eq_sum_fin_of_const_right_zero _ _ hz]
  cases k with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [coeff_trialBodySeries, coeff_weightedFaceSeries]
    let a := trialEntries (n + 1) u
    have ha := sorted_trialEntries (n + 1) hu
    calc
      _ = translationSlope a / ((n + 1).factorial : ℝ) := by
        rw [translationSlope, sum_div]
        apply sum_congr rfl
        intro i _
        have hnorm := normalize_binomial_product i.isLt.le (((n + 1 - i.val : ℕ) : ℝ))
          (V (takePrefix a i.isLt.le)) (Q (takeSuffix a (Nat.sub_le (n + 1) i.val)))
        have hQ : Q (takeSuffix a (Nat.sub_le (n + 1) i.val)) =
            trialFaceVolume (n + 1 - i.val) := by
          dsimp only [a]
          rw [takeSuffix_trialEntries]
          exact trialFaceVolume_eq _ (by positivity)
        have hV : V (takePrefix a i.isLt.le) = trialVolume i.val u := by
          dsimp only [a]
          rw [takePrefix_trialEntries]
          rfl
        rw [hV, hQ] at hnorm
        rw [hV, hQ]
        unfold normalizedTrialVolume
        linear_combination -hnorm
      _ = normalizedTrialVolume (u + 1) n := by
        rw [translationSlope_eq_P_of_sorted ha, P_eq_mul_V_tail a ha.1]
        dsimp only [a]
        rw [trialEntries_tail]
        simp only [normalizedTrialVolume, trialVolume, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp [factorial_nonzero]

private theorem trial_series_weighted_convolution {u : ℝ} (hu : 0 ≤ u) :
    trialBodySeries u * squareWeightedFaceSeries =
      X * (trialBodySeries (u + 1) + trialBodySeries (u + 1) * squareWeightedFaceSeries) := by
  calc
    _ = trialBodySeries u * (weightedFaceSeries + squareWeightedFaceSeries * weightedFaceSeries) :=
      congrArg (trialBodySeries u * ·) squareWeightedFaceSeries_eq
    _ = trialBodySeries u * weightedFaceSeries +
        (trialBodySeries u * weightedFaceSeries) * squareWeightedFaceSeries := by ring
    _ = _ := by rw [trial_series_translation hu]; ring

/-- Iterating the shifted convolution sums all lower-degree coefficients. -/
private theorem coeff_trial_series_weighted_convolution (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    coeff k (trialBodySeries u * squareWeightedFaceSeries) =
      trialPrefixSum (trialCoefficient (u + (k : ℝ))) k := by
  induction k generalizing u with
  | zero =>
    have hz : coeff 0 squareWeightedFaceSeries = 0 := by simp
    rw [coeff_mul_eq_sum_fin_of_const_right_zero _ _ hz]
    simp [trialPrefixSum]
  | succ k ih =>
    rw [trial_series_weighted_convolution hu, coeff_succ_X_mul, map_add, coeff_trialBodySeries,
      ih (by positivity : 0 ≤ u + 1)]
    have he : u + 1 + (k : ℝ) = u + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcoeff : trialCoefficient (u + ((k + 1 : ℕ) : ℝ)) k = normalizedTrialVolume (u + 1) k := by
      unfold trialCoefficient normalizedTrialVolume
      congr 2
      push_cast
      ring
    rw [he]
    simp only [trialPrefixSum, sum_range_succ, hcoeff, add_comm]

/-- Normalize the body cone formula using the explicit arithmetic suffix sum. -/
private theorem trial_body_series_cone {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    (k : ℝ) * normalizedTrialVolume u k =
      ((k : ℝ) + u) * coeff k (trialBodySeries u * weightedFaceSeries) -
        coeff k (trialBodySeries u * squareWeightedFaceSeries) / 2 := by
  have hU : coeff 0 weightedFaceSeries = 0 := by simp
  have hW : coeff 0 squareWeightedFaceSeries = 0 := by simp
  rw [coeff_mul_eq_sum_fin_of_const_right_zero _ _ hU, coeff_mul_eq_sum_fin_of_const_right_zero _ _ hW]
  simp only [coeff_trialBodySeries, coeff_weightedFaceSeries, coeff_squareWeightedFaceSeries,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  let a := trialEntries k u
  have h := congrArg (fun r : ℝ => r / (k.factorial : ℝ)) (cone_V hk a (sorted_trialEntries k hu))
  simp only [Finset.sum_div] at h
  calc
    _ = (k : ℝ) * V a / (k.factorial : ℝ) := by rw [mul_div_assoc]; rfl
    _ = _ := h
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have hnorm := normalize_binomial_product i.isLt.le (partialSum a k - partialSum a i.val)
        (V (takePrefix a i.isLt.le)) (Q (takeSuffix a (Nat.sub_le k i.val)))
      have hQ : Q (takeSuffix a (Nat.sub_le k i.val)) = trialFaceVolume (k - i.val) := by
        dsimp only [a]
        rw [takeSuffix_trialEntries]
        exact trialFaceVolume_eq _ (by positivity)
      have hV : V (takePrefix a i.isLt.le) = trialVolume i.val u := by
        dsimp only [a]
        rw [takePrefix_trialEntries]
        rfl
      rw [hQ, hV] at hnorm
      change (k.choose i.val : ℝ) * (partialSum a k - partialSum a i.val) *
          Q (takeSuffix a (Nat.sub_le k i.val)) * V (takePrefix a i.isLt.le) / (k.factorial : ℝ) = _
      rw [hQ, hV]
      unfold normalizedTrialVolume
      rw [show (k.choose i.val : ℝ) * (partialSum a k - partialSum a i.val) *
        trialFaceVolume (k - i.val) * trialVolume i.val u =
        (k.choose i.val : ℝ) * (partialSum a k - partialSum a i.val) *
          trialVolume i.val u * trialFaceVolume (k - i.val) by ring, hnorm]
      dsimp only [a]
      rw [suffixSum_trialEntries i.isLt.le]
      ring

/-- The arithmetic volume recurrence of Section 8 for actual product
Lebesgue volumes of the trial bodies. -/
theorem trial_volume_recurrence (n : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    TrialRecurrence n σ (trialCoefficient ((n : ℝ) + σ)) := by
  intro k hk
  let b := (n : ℝ) + σ
  let u := b - ((k + 1 : ℕ) : ℝ)
  have hle : ((k + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.succ_le_of_lt hk)
  have hu : 0 ≤ u := by dsimp [u, b]; linarith only [hle, hσ]
  have hu₁ : u + 1 = b - (k : ℝ) := by dsimp [u]; push_cast; ring
  have hb : u + ((k + 1 : ℕ) : ℝ) = b := by dsimp [u]; ring
  have h := trial_body_series_cone (Nat.succ_pos k) hu
  rw [trial_series_translation hu, coeff_succ_X_mul, coeff_trialBodySeries,
    coeff_trial_series_weighted_convolution _ hu, add_comm ((k + 1 : ℕ) : ℝ) u, hb] at h
  unfold normalizedTrialVolume at h
  rw [hu₁] at h
  exact h

end

end SJA
