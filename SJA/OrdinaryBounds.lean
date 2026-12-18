module

public import SJA.PathCompletion
public import SJA.SliceComparisons
import Mathlib.Tactic

@[expose] public section

namespace SJA

noncomputable section

/-- The final-entry inequality of Proposition 6.2(i). -/
def CalibratedIncrementBound : Prop :=
  ∀ (n : ℕ) (a : Coordinates (n + 2)), a 0 = 1 → StrictMono a → Calibrated a →
    1 + rowScale a (n + 1) ≤ a (Fin.last (n + 1))

/-- The strict total bound of Proposition 6.2(ii) in dimensions at least three. -/
def CalibratedTotalBound : Prop :=
  ∀ (n : ℕ) (a : Coordinates (n + 1)), 3 ≤ n + 1 → a 0 = 1 → StrictMono a → Calibrated a →
    2 * partialSum a (n + 1) < ((n + 1 : ℕ) : ℝ)^2 + ((n + 1 : ℕ) : ℝ) * Real.sqrt (n + 1 : ℕ)

theorem partialSum_two_of_calibrated {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    (ha0 : a 0 = 1) (hj : 2 ≤ n + 1) : partialSum a 2 = 2 + Real.sqrt 2 := by
  let b := takePrefix a hj
  have hb0 : b 0 = 1 := ha0
  have hb := ha.takePrefix hj
  have hb1 := (calibrated_two_iff b hb0 (hb.1.2 (by decide))).1 hb
  rw [← partialSum_takePrefix a hj le_rfl]
  change partialSum b 2 = _
  rw [partialSum_top, Fin.sum_univ_two, hb0, hb1]
  ring

theorem calibrated_ordinary_of_bounds (hInc : CalibratedIncrementBound) (hTotal : CalibratedTotalBound) :
    CalibratedOrdinaryBounds := by
  intro n a ha0 ham ha
  have hs (j : ℕ) : rowScale a j ^ 2 = 2 * partialSum a j := rowScale_sq ha.1.1 j
  have hs0 (j : ℕ) : 0 ≤ rowScale a j := Real.sqrt_nonneg _
  have hpref (j : ℕ) (hj : 3 ≤ j) (hjn : j ≤ n + 1) :
      (rowScale a j)^2 < (j : ℝ)^2 + (j : ℝ) * Real.sqrt j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    let b := takePrefix a hjn
    have hb0 : b 0 = 1 := ha0
    have hmono : StrictMono b := fun i j h => ham (show Fin.castLE hjn i < Fin.castLE hjn j from h)
    have he := hTotal k b hj hb0 hmono (ha.takePrefix hjn)
    rw [partialSum_takePrefix a hjn le_rfl] at he
    rwa [hs]
  have hsum2 (hj : 2 ≤ n + 1) : rowScale a 2 ^ 2 = 4 + 2 * Real.sqrt 2 := by
    rw [hs, partialSum_two_of_calibrated ha ha0 hj]
    ring
  have hsum1 : rowScale a 1 ^ 2 = 2 := by rw [hs, partialSum_one, ha0, mul_one]
  have hsum_le (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n + 1) :
      (rowScale a j)^2 ≤ (j : ℝ)^2 + (j : ℝ) * Real.sqrt j := by
    by_cases he : j = 1
    · subst j
      rw [hsum1]
      norm_num
    · by_cases he' : j = 2
      · subst j
        rw [hsum2 hjn]
        norm_num
      · exact (hpref j (by omega) hjn).le
  have hsqrt2l : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsqrt2u : Real.sqrt 2 < 1415 / 1000 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨{ rank_pos := Nat.succ_pos n
            scale := rowScale a
            scale_nonneg := fun j _ => hs0 j
            scale_one := ?_
            scale_two_lower := ?_
            scale_two_upper := ?_
            scale_three_upper := ?_
            scale_succ_sq := ?_
            scale_sq_lt := hpref
            offset_lt_sqrt := ?_
            offset_lt_sqrt_sub := ?_ }, rfl⟩
  · rw [rowScale, partialSum_one, ha0, mul_one]
  · intro h
    apply (sq_lt_sq₀ (by norm_num) (hs0 2)).1
    rw [hsum2 h]
    linarith only [hsqrt2l]
  · intro h
    apply (sq_lt_sq₀ (hs0 2) (by norm_num)).1
    rw [hsum2 h]
    linarith only [hsqrt2u]
  · intro h
    apply (sq_lt_sq₀ (hs0 3) (by norm_num)).1
    have h₃ : Real.sqrt 3 < 7 / 4 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have he := hpref 3 le_rfl h
    norm_num at he
    linarith only [he, h₃]
  · intro j hj hjn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    let b := takePrefix a (show k + 2 ≤ n + 1 from hjn)
    have hb0 : b 0 = 1 := ha0
    have hbmono : StrictMono b := fun i j h => ham (show Fin.castLE (Nat.succ_le_of_lt hjn) i <
      Fin.castLE (Nat.succ_le_of_lt hjn) j from h)
    have he := hInc k b hb0 hbmono (ha.takePrefix (Nat.succ_le_of_lt hjn))
    have hsc : rowScale b (k + 1) = rowScale a (k + 1) :=
      rowScale_takePrefix a (Nat.succ_le_of_lt hjn) (Nat.le_succ _)
    rw [hsc] at he
    let i : Fin (n + 1) := ⟨k + 1, hjn⟩
    have he' : 1 + rowScale a (k + 1) ≤ a i := he
    have hA := partialSum_add_entry a i
    change partialSum a (k + 2) = partialSum a (k + 1) + a i at hA
    change (rowScale a (k + 1) + 1)^2 + 1 ≤ (rowScale a (k + 2))^2
    rw [add_sq, hs, hs, hA]
    linarith only [he']
  · intro j hj hjn
    have hr : 0 < Real.sqrt j := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < j by omega))
    have he := hsum_le j hj hjn
    have hTarget : 0 ≤ (j : ℝ) + Real.sqrt j / 2 := by positivity
    have hsq : (rowScale a j)^2 < ((j : ℝ) + Real.sqrt j / 2)^2 := by
      nlinarith only [he, sq_pos_of_pos hr]
    linarith only [(sq_lt_sq₀ (hs0 j) hTarget).1 hsq]
  · intro j hj hjn
    have hr : 2 ≤ Real.sqrt j := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt (by positivity)]
      exact_mod_cast hj
    have he := hsum_le j (by omega) hjn
    have hTarget : 0 ≤ (j : ℝ) + Real.sqrt j / 2 - 1 / 10 := by
      linarith only [hr, Nat.cast_nonneg (α := ℝ) j]
    have hrSq := Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ))
    have hk : ((j : ℝ) + Real.sqrt j / 2 - 1 / 10)^2 -
        ((j : ℝ)^2 + (j : ℝ) * Real.sqrt j) = (5 * Real.sqrt j * (Real.sqrt j - 2) + 1) / 100 := by
      nlinarith only [hrSq]
    have hnneg := mul_nonneg (Real.sqrt_nonneg (j : ℝ)) (sub_nonneg.2 hr)
    have hsq : (rowScale a j)^2 < ((j : ℝ) + Real.sqrt j / 2 - 1 / 10)^2 := by
      nlinarith only [he, hk, hnneg]
    linarith only [(sq_lt_sq₀ (hs0 j) hTarget).1 hsq]

theorem strictCorners_of_calibrated_bounds (hInc : CalibratedIncrementBound) (hTotal : CalibratedTotalBound) :
    StrictCorners :=
  strictCorners_of_ordinary_bounds (calibrated_ordinary_of_bounds hInc hTotal)

theorem calibratedIncrementBound : CalibratedIncrementBound := fun _ _ _ _ ha =>
  calibrated_increment_lower_bound ha

theorem strictCorners_of_calibrated_total (hTotal : CalibratedTotalBound) : StrictCorners :=
  strictCorners_of_calibrated_bounds calibratedIncrementBound hTotal

end

end SJA
