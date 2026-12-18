module

public import SJA.SimplexScaling
public import SJA.Trial
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- The arithmetic list in Section 8, with real shift `u`. -/
def trialEntries (k : ℕ) (u : ℝ) : Coordinates k :=
  fun i => (i.val : ℝ) + 1 / 2 + u

def trialVolume (k : ℕ) (u : ℝ) : ℝ := V (trialEntries k u)

def trialCoefficient (b : ℝ) (k : ℕ) : ℝ := trialVolume k (b - k) / k.factorial

theorem sorted_trialEntries (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : Sorted (trialEntries k u) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold trialEntries
    positivity
  · exact add_le_add (add_le_add (Nat.cast_le.2 hij) le_rfl) le_rfl

theorem takePrefix_trialEntries {j k : ℕ} (hj : j ≤ k) (u : ℝ) :
    takePrefix (trialEntries k u) hj = trialEntries j u := rfl

theorem trialEntries_tail (n : ℕ) (u : ℝ) :
    (fun i : Fin n => trialEntries (n + 1) u i.succ) = trialEntries n (u + 1) := by
  funext i
  simp only [trialEntries, Fin.val_succ, Nat.cast_succ]
  ring

theorem takeSuffix_trialEntries {j k : ℕ} (hj : j ≤ k) (u : ℝ) :
    takeSuffix (trialEntries k u) hj = trialEntries j (u + (k - j : ℕ)) := by
  funext i
  simp only [takeSuffix, trialEntries, Nat.cast_add]
  ring

theorem partialSum_trialEntries (k : ℕ) (u : ℝ) :
    partialSum (trialEntries k u) k = (k : ℝ)^2 / 2 + (k : ℝ) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := partialSum_add_entry (trialEntries (k + 1) u) (Fin.last k)
    change partialSum (trialEntries (k + 1) u) (k + 1) =
      partialSum (trialEntries (k + 1) u) k + ((k : ℝ) + 1 / 2 + u) at h
    rw [← partialSum_takePrefix (trialEntries (k + 1) u) (Nat.le_succ k) le_rfl,
      takePrefix_trialEntries, ih] at h
    rw [h, Nat.cast_succ]
    ring

theorem trialVolume_pos (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < trialVolume k u := by
  apply V_pos_of_uniform_lower_bound (r := 1 / 2) (by norm_num)
  intro i
  unfold trialEntries
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  linarith only [hi, hu]

theorem trialCoefficient_pos {N k : ℕ} (hk : k ≤ N) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < trialCoefficient ((N : ℝ) + σ) k := by
  have hu : 0 ≤ (N : ℝ) + σ - k := by
    have hk' : (k : ℝ) ≤ N := Nat.cast_le.2 hk
    linarith only [hσ, hk']
  unfold trialCoefficient
  exact div_pos (trialVolume_pos k hu) (Nat.cast_pos.2 (Nat.factorial_pos _))

/-- The comparison (8.1) for the actual arithmetic body and its coordinate projections. -/
theorem trial_body_test {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    2 * partialSum a (n + 1) ≤
      (((n + 1 : ℕ) : ℝ)^2 + 2 * ((n + 1 : ℕ) : ℝ) * σ) *
        (trialCoefficient (((n + 1 : ℕ) : ℝ) + σ) n /
          trialCoefficient (((n + 1 : ℕ) : ℝ) + σ) (n + 1)) := by
  let N : ℝ := (n + 1 : ℕ)
  let b := N + σ
  let T := trialEntries (n + 1) σ
  let A := partialSum a (n + 1)
  let R := partialSum T (n + 1)
  let g := trialCoefficient b
  let F : ℝ := (n + 1).factorial
  have hA : 0 < A := ha.total_pos
  have hF : 0 < F := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hN : 0 < N := by positivity
  have hR : R = N ^ 2 / 2 + N * σ := partialSum_trialEntries _ _
  have hRp : 0 < R := by rw [hR]; positivity
  have hbound := scaled_simplex_volume_le_projections ha hRp (isCompact_K T)
    (coordinateDownset_K T) (body_subset_radiusSimplex T)
  change V T ≤ (R / A) * P T at hbound
  have hV : V T = F * g (n + 1) := by
    have he : b - ((n + 1 : ℕ) : ℝ) = σ := by dsimp [b, N]; ring
    change trialVolume (n + 1) σ = F * (trialVolume (n + 1) (b - (n + 1 : ℕ)) / F)
    rw [he, mul_comm F, div_mul_cancel₀ _ hF.ne']
  have hP : P T = F * g n := by
    have he : b - (n : ℝ) = σ + 1 := by dsimp [b, N]; push_cast; ring
    have htail : (fun i : Fin n => T i.succ) = trialEntries n (σ + 1) := trialEntries_tail n σ
    rw [P_eq_mul_V_tail T (sorted_trialEntries _ hσ).1, htail]
    have hfact : F = N * (n.factorial : ℝ) := by simp [F, N, Nat.factorial_succ]
    rw [← Nat.cast_succ]
    change N * trialVolume n (σ + 1) = F * (trialVolume n (b - n) / n.factorial)
    rw [he, hfact, mul_assoc, mul_comm (n.factorial : ℝ),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  have hineq : g (n + 1) ≤ R / A * g n := (mul_le_mul_iff_of_pos_left hF).1 (by
    rw [hV, hP] at hbound
    calc
      F * g (n + 1) ≤ R / A * (F * g n) := hbound
      _ = F * (R / A * g n) := by ring)
  have hgc : 0 < g (n + 1) := trialCoefficient_pos le_rfl hσ
  change 2 * A ≤ (N ^ 2 + 2 * N * σ) * (g n / g (n + 1))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hgc).2
  have hmul := mul_le_mul_of_nonneg_left hineq hA.le
  have heq : A * (R / A * g n) = R * g n := by field_simp
  rw [heq, hR] at hmul
  linarith only [hmul]

end

end SJA
