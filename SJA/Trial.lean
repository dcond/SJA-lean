module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

noncomputable section

def trialUpdate (n σ k y : ℝ) : ℝ := σ + 1 / 2 + k * ((y - σ) / (n + y))

def trialQ (r σ j : ℝ) : ℝ := (r - 2 * σ) * j - 2 * σ * (r + 1)

def trialDenominator (n r σ j : ℝ) : ℝ := 2 * (n + 2 * σ) + trialQ r σ j

def trialThreshold (n r σ j : ℝ) : ℝ := r * (n + 2 * σ) / trialDenominator n r σ j

theorem trialShift_exists {n : ℝ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ σ : ℝ, 0 < σ ∧ σ < r / 6 ∧ 3 * n * σ + 4 * σ^2 = n * r / 2 := by
  let f (σ : ℝ) := 3 * n * σ + 4 * σ^2
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f]
  have hlo : f 0 < n * r / 2 := by rw [h0]; positivity
  have hhi : n * r / 2 < f (r / 6) := by
    dsimp [f]
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨σ, hσ, he⟩ := intermediate_value_Icc (show 0 ≤ r / 6 by positivity) hc.continuousOn
    (show n * r / 2 ∈ Icc (f 0) (f (r / 6)) from ⟨hlo.le, hhi.le⟩)
  refine ⟨σ, lt_of_le_of_ne hσ.1 ?_, lt_of_le_of_ne hσ.2 ?_, he⟩
  · intro h
    subst σ
    exact hlo.ne he
  · intro h
    subst σ
    exact hhi.ne' he

private theorem trialDenominator_pos {n r σ j : ℝ} (hn : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) (hj : 0 ≤ j) : 0 < trialDenominator n r σ j := by
  have hm := mul_lt_mul_of_pos_left (show σ < r by linarith) hr
  have hj' : 0 ≤ (r - 2 * σ) * j := mul_nonneg (by linarith) hj
  unfold trialDenominator trialQ
  nlinarith

private theorem trialThreshold_pos {n r σ j : ℝ} (hn : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) (hj : 0 ≤ j) : 0 < trialThreshold n r σ j := by
  have hn' : 0 < n := hn ▸ sq_pos_of_pos hr
  exact div_pos (by positivity) (trialDenominator_pos hn hr hσ hσ' hj)

private theorem trial_comparison_numerator {n k σ R p q : ℝ} (hn : 0 < n)
    (hR : 0 < R) (hp : 0 < p) (hq : 0 < q) :
    p * (R + n * q) * (trialUpdate n σ k (R / q) - R / p) =
      (σ + 1 / 2) * p * (R + n * q) + k * p * (R - σ * q) - R * (R + n * q) := by
  have hden : 0 < n + R / q := by positivity
  have hden' : 0 < R + n * q := by positivity
  have heq : (R / q - σ) / (n + R / q) = (R - σ * q) / (R + n * q) := by
    apply (div_eq_div_iff hden.ne' hden'.ne').2
    field_simp
    ring
  unfold trialUpdate
  rw [heq]
  field_simp

/-- The threshold difference with its positive denominators cleared, before
choosing the shift in the arithmetic trial. -/
theorem trial_threshold_factorization_before_shift {n r σ j : ℝ} (hn : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) (hj : 0 ≤ j) :
    trialDenominator n r σ j * (r * (n + 2 * σ) + n * trialDenominator n r σ (j + 1)) *
      (trialUpdate n σ (n - j - 1) (trialThreshold n r σ (j + 1)) - trialThreshold n r σ j) =
        j * trialQ r σ j * (σ * trialQ r σ j + 3 * n * σ + 4 * σ^2 - n * r / 2) := by
  have hn' : 0 < n := hn ▸ sq_pos_of_pos hr
  have hp := trialDenominator_pos hn hr hσ hσ' hj
  have hq := trialDenominator_pos hn hr hσ hσ' (show 0 ≤ j + 1 by linarith)
  unfold trialThreshold
  rw [trial_comparison_numerator hn' (by positivity) hp hq]
  unfold trialDenominator trialQ
  linear_combination -2 * (n + σ) * (n + 2 * σ) * hn

/-- The threshold difference after choosing the shift, with its positive
denominators cleared, is the square in Section 8. -/
theorem trial_threshold_factorization {n r σ j : ℝ} (hn : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) (hj : 0 ≤ j)
    (hshift : 3 * n * σ + 4 * σ^2 = n * r / 2) :
    trialDenominator n r σ j * (r * (n + 2 * σ) + n * trialDenominator n r σ (j + 1)) *
      (trialUpdate n σ (n - j - 1) (trialThreshold n r σ (j + 1)) - trialThreshold n r σ j) =
        j * σ * (trialQ r σ j)^2 := by
  rw [trial_threshold_factorization_before_shift hn hr hσ hσ' hj]
  have he : 3 * n * σ + 4 * σ^2 - n * r / 2 = 0 := by linarith
  have heq : σ * trialQ r σ j + 3 * n * σ + 4 * σ^2 - n * r / 2 =
      σ * trialQ r σ j := by linarith only [he]
  rw [heq]
  ring

private theorem trial_threshold_step {n r σ j : ℝ} (hn : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) (hj : 0 ≤ j)
    (hshift : 3 * n * σ + 4 * σ^2 = n * r / 2) :
    trialThreshold n r σ j ≤ trialUpdate n σ (n - j - 1) (trialThreshold n r σ (j + 1)) := by
  have hn' : 0 < n := hn ▸ sq_pos_of_pos hr
  have hp := trialDenominator_pos hn hr hσ hσ' hj
  have hq := trialDenominator_pos hn hr hσ hσ' (show 0 ≤ j + 1 by linarith)
  have hpos : 0 < trialDenominator n r σ j *
      (r * (n + 2 * σ) + n * trialDenominator n r σ (j + 1)) := by positivity
  apply sub_nonneg.1
  refine nonneg_of_mul_nonneg_right ?_ hpos
  rw [trial_threshold_factorization hn hr hσ hσ' hj hshift]
  positivity

private theorem trialUpdate_lt {n σ k x y : ℝ} (hn : 0 < n) (hσ : 0 < σ) (hk : 0 < k)
    (hx : 0 ≤ x) (hxy : x < y) : trialUpdate n σ k x < trialUpdate n σ k y := by
  have hy : 0 < y := hx.trans_lt hxy
  have hfrac : (x - σ) / (n + x) < (y - σ) / (n + y) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos (add_pos hn hσ) (sub_pos.2 hxy)]
  unfold trialUpdate
  linarith [mul_lt_mul_of_pos_left hfrac hk]

theorem trial_update_beats_threshold_at_each_step {n : ℕ} (hn : 3 ≤ n) {r σ : ℝ}
    (hr : 0 < r) (hrs : r^2 = n) (hσ : 0 < σ) (hσ' : σ < r / 6)
    (hshift : 3 * n * σ + 4 * σ^2 = n * r / 2) (Y : ℕ → ℝ)
    (hY₁ : Y 1 = σ + 1 / 2)
    (hupdate : ∀ k : ℕ, 1 ≤ k → k < n → Y (k + 1) = trialUpdate n σ k (Y k)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → trialThreshold n r σ ((n : ℝ) - k) < Y k := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr' : (3 : ℝ) / 2 < r := (sq_lt_sq₀ (by norm_num) hr.le).1 (by linarith)
  have hbase : trialThreshold n r σ ((n : ℝ) - 1) < σ + 1 / 2 := by
    let j : ℝ := (n : ℝ) - 1
    have hj : 0 < j := by dsimp [j]; linarith
    have hq : trialQ r σ j = r * (r + 1) * (r - 1 - 2 * σ) := by
      dsimp [j, trialQ]
      rw [← hrs]
      ring
    have hq' : 0 < trialQ r σ j := by
      rw [hq]
      have h : 0 < r - 1 - 2 * σ := by linarith
      positivity
    have hf := trial_threshold_factorization hrs hr hσ hσ' hj.le hshift
    have hp := trialDenominator_pos hrs hr hσ hσ' hj.le
    have hp' := trialDenominator_pos hrs hr hσ hσ' (show 0 ≤ j + 1 by linarith)
    have h : (n : ℝ) - j - 1 = 0 := by dsimp [j]; ring
    rw [h, trialUpdate, zero_mul, add_zero] at hf
    have hprod : 0 < j * σ * (trialQ r σ j)^2 := by positivity
    rw [← hf] at hprod
    have hleft : 0 < trialDenominator n r σ j *
        (r * ((n : ℝ) + 2 * σ) + n * trialDenominator n r σ (j + 1)) := by positivity
    exact sub_pos.1 ((mul_pos_iff_of_pos_left hleft).1 hprod)
  have hi (k : ℕ) (hk : k < n) : trialThreshold n r σ ((n : ℝ) - ((k : ℝ) + 1)) < Y (k + 1) := by
    induction k with
    | zero => simpa [hY₁] using hbase
    | succ i ih =>
      let j : ℝ := (n : ℝ) - ((i.succ : ℝ) + 1)
      have hj : 0 ≤ j := sub_nonneg.2 (by exact_mod_cast hk)
      have hj' : 0 ≤ j + 1 := by linarith
      have hprior := ih (by omega)
      have hprev : (n : ℝ) - ((i : ℝ) + 1) = j + 1 := by
        dsimp [j]
        push_cast
        ring
      rw [hprev] at hprior
      have hpos := trialThreshold_pos hrs hr hσ hσ' hj'
      have hkpos : (0 : ℝ) < i.succ := by positivity
      have him := trialUpdate_lt hn0 hσ hkpos hpos.le hprior
      have hident : (n : ℝ) - j - 1 = (i.succ : ℝ) := by dsimp [j]; ring
      have hstep := trial_threshold_step hrs hr hσ hσ' hj hshift
      rw [hident] at hstep
      rw [hupdate i.succ (by omega) hk]
      exact hstep.trans_lt him
  intro k hk₀ hk
  rcases k with _ | k
  · omega
  · simpa only [Nat.cast_succ] using hi k (by omega)

theorem trial_update_beats_threshold {n : ℕ} (hn : 3 ≤ n) {r σ : ℝ}
    (hr : 0 < r) (hrs : r^2 = n) (hσ : 0 < σ) (hσ' : σ < r / 6)
    (hshift : 3 * n * σ + 4 * σ^2 = n * r / 2) (Y : ℕ → ℝ)
    (hY₁ : Y 1 = σ + 1 / 2)
    (hupdate : ∀ k : ℕ, 1 ≤ k → k < n → Y (k + 1) = trialUpdate n σ k (Y k)) :
    trialThreshold n r σ 0 < Y n := by
  simpa only [sub_self] using trial_update_beats_threshold_at_each_step
    hn hr hrs hσ hσ' hshift Y hY₁ hupdate n (by omega) le_rfl

open scoped BigOperators

def trialPrefixSum (g : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, g j

def trialY (n : ℕ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * g k / trialPrefixSum g k - ((n : ℝ) - k)

def TrialRecurrence (n : ℕ) (σ : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ k < n, ((k + 1 : ℕ) : ℝ) * g (k + 1) =
    ((n : ℝ) + σ) * g k - trialPrefixSum g (k + 1) / 2

private theorem trialPrefixSum_pos {n k : ℕ} {g : ℕ → ℝ}
    (hg : ∀ i ≤ n, 0 < g i) (hk0 : 0 < k) (hk : k ≤ n) : 0 < trialPrefixSum g k := by
  have hle : g 0 ≤ trialPrefixSum g k := by
    apply Finset.single_le_sum
    · intro i hi
      exact (hg i ((Finset.mem_range.1 hi).le.trans hk)).le
    · exact Finset.mem_range.2 hk0
  exact (hg 0 (Nat.zero_le n)).trans_le hle

private theorem trialY_one {n : ℕ} (hn : 0 < n) {σ : ℝ} {g : ℕ → ℝ}
    (hg : 0 < g 0) (hrec : TrialRecurrence n σ g) : trialY n g 1 = σ + 1 / 2 := by
  have h := hrec 0 hn
  simp [trialPrefixSum] at h
  have heq : g 1 / g 0 = (n : ℝ) + σ - 1 / 2 := (div_eq_iff hg.ne').2 (by linarith)
  simp [trialY, trialPrefixSum, heq]
  ring

private theorem trialY_update {n : ℕ} {σ : ℝ} {g : ℕ → ℝ}
    (hg : ∀ i ≤ n, 0 < g i) (hrec : TrialRecurrence n σ g) {k : ℕ} (hk0 : 1 ≤ k) (hk : k < n) :
    trialY n g (k + 1) = trialUpdate n σ k (trialY n g k) := by
  let H := trialPrefixSum g
  have hH : H (k + 1) = H k + g k := Finset.sum_range_succ _ _
  have hH0 := trialPrefixSum_pos hg (show 0 < k by omega) hk.le
  have hH1 := trialPrefixSum_pos hg (Nat.zero_lt_succ k) (Nat.succ_le_of_lt hk)
  change 0 < H k at hH0
  change 0 < H (k + 1) at hH1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hNY : (n : ℝ) + trialY n g k = (k : ℝ) * H (k + 1) / H k := by
    unfold trialY
    change (n : ℝ) + ((k : ℝ) * g k / H k - ((n : ℝ) - k)) = _
    rw [hH]
    field_simp
    ring
  have hNYpos : 0 < (n : ℝ) + trialY n g k := by rw [hNY]; positivity
  have hratio : g k / H (k + 1) = 1 - (k : ℝ) / ((n : ℝ) + trialY n g k) := by
    rw [hNY, div_div_eq_mul_div]
    field_simp
    rw [hH]
    ring
  have hnext : trialY n g (k + 1) =
      ((n : ℝ) + σ) * (g k / H (k + 1)) - 1 / 2 - ((n : ℝ) - (k + 1 : ℕ)) := by
    unfold trialY
    rw [hrec k hk]
    change (((n : ℝ) + σ) * g k - H (k + 1) / 2) / H (k + 1) - ((n : ℝ) - (k + 1 : ℕ)) = _
    field_simp
  rw [hnext, hratio, trialUpdate]
  push_cast
  field_simp [hNYpos.ne']
  ring

private theorem trial_ratio_eq {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) {g : ℕ → ℝ}
    (hg : ∀ i ≤ n, 0 < g i) (hrec : TrialRecurrence n σ g) :
    g (n - 1) / g n = (n : ℝ) / ((n : ℝ) + σ) * (1 + 1 / (2 * trialY n g n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ) + σ := by positivity
  have hgn := hg n le_rfl
  have hH := trialPrefixSum_pos hg hn le_rfl
  have hn1 : n - 1 + 1 = n := by omega
  have he := hrec (n - 1) (by omega)
  rw [hn1] at he
  have hY : trialY n g n = (n : ℝ) * g n / trialPrefixSum g n := by simp [trialY]
  rw [hY]
  field_simp
  linear_combination -2 * he

private theorem trial_ratio_at_threshold {n r σ : ℝ} (hrs : r^2 = n) (hr : 0 < r)
    (hσ : 0 < σ) (hσ' : σ < r / 6) :
    (n^2 + 2 * n * σ) * (n / (n + σ)) * (1 + 1 / (2 * trialThreshold n r σ 0)) = n^2 + n * r := by
  have hn : 0 < n := hrs ▸ sq_pos_of_pos hr
  let c := n + 2 * σ
  let b := n + σ
  let p := trialDenominator n r σ 0
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hp : 0 < p := trialDenominator_pos hrs hr hσ hσ' le_rfl
  have he : 2 * r * c + p = 2 * (r + 1) * b := by
    dsimp [c, b, p, trialDenominator, trialQ]
    ring
  calc
    _ = n * c * (n / b) * (1 + 1 / (2 * (r * c / p))) := by
      dsimp [c, b, p, trialThreshold]
      ring
    _ = n^2 * (2 * r * c + p) / (2 * r * b) := by
      field_simp
    _ = _ := by
      rw [he]
      field_simp
      linear_combination -hrs

/-- The strict estimate (8.2) for the consecutive positive volume terms,
assuming the recurrence obtained from the cone and translation formulas. -/
theorem trial_recurrence_bound {n : ℕ} (hn : 3 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ < Real.sqrt n / 6) (hshift : 3 * n * σ + 4 * σ^2 = (n : ℝ) * Real.sqrt n / 2)
    {g : ℕ → ℝ} (hg : ∀ i ≤ n, 0 < g i) (hrec : TrialRecurrence n σ g) :
    ((n : ℝ)^2 + 2 * n * σ) * (g (n - 1) / g n) < (n : ℝ)^2 + n * Real.sqrt n := by
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hr := Real.sqrt_pos.2 hnR
  have hrs := Real.sq_sqrt hnR.le
  have hl := trialThreshold_pos hrs hr hσ hσ' le_rfl
  have hyn := trial_update_beats_threshold hn hr hrs hσ hσ' hshift (trialY n g)
    (trialY_one hn' (hg 0 (Nat.zero_le n)) hrec)
    (fun _ hk0 hk => trialY_update hg hrec hk0 hk)
  have hdouble : 2 * trialThreshold n (Real.sqrt n) σ 0 < 2 * trialY n g n :=
    mul_lt_mul_of_pos_left hyn (by norm_num)
  have hfrac := one_div_lt_one_div_of_lt (mul_pos (by norm_num) hl) hdouble
  have hfactor : 0 < ((n : ℝ)^2 + 2 * n * σ) * ((n : ℝ) / ((n : ℝ) + σ)) := by positivity
  rw [trial_ratio_eq hn' hσ hg hrec, ← mul_assoc, ← trial_ratio_at_threshold hrs hr hσ hσ']
  exact mul_lt_mul_of_pos_left (by linarith) hfactor

end

end SJA
