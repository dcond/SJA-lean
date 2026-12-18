module

public import SJA.PathMaximal
public import SJA.DeformationEndpoint
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA

noncomputable section

namespace Path

/-- Definition 6.1 for a path through all the rows of the base list. -/
def IsComplete {n : ℕ} {a : Coordinates n} (p : Path a 1) : Prop :=
  (∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < p.loss j t ∧ p.loss j t < beta t) ∧
  (∀ j, 1 ≤ j → j < n → p.position j 1 = partialSum a (j + 1) - 1)

theorem complete_singleton {a : Coordinates 1} (ha : Calibrated a) (ha' : StrictlySorted a) (ha0 : a 0 = 1) :
    ∃ p : Path a 1, p.IsComplete := by
  obtain ⟨p, _⟩ := Path.singleton ha ha0
  refine ⟨p, ?_, ?_⟩
  · intro j hj hj' t ht
    have he : j = 1 := by omega
    subst j
    rw [p.first_loss le_rfl ha ha' ht]
    have hs : rowScale a 1 = Real.sqrt 2 := by
      rw [rowScale, partialSum_one, ha0, mul_one]
    rw [rowOffset, hs]
    have hLower : 1 < Real.sqrt 2 := by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hUpper : Real.sqrt 2 < 19 / 10 := by
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp only [Nat.cast_one]
    exact ⟨by linarith only [hLower], by linarith only [hUpper, (beta_bounds ht).1]⟩
  · intro j hj hj'
    omega

theorem endpoint_of_complete {n : ℕ} {a : Coordinates (n + 1)} (p : Path a 1)
    (r : OrdinaryRows (n + 1)) (hs : r.scale = rowScale a)
    (ha : Calibrated a) (ha' : StrictlySorted a) (ha0 : a 0 = 1) (hp : p.IsComplete) :
    a (Fin.last n) < p.entries 1 (Fin.last n) ∧
      Calibrated (Fin.snoc a (p.entries 1 (Fin.last n))) ∧
      gamma < p.entries 1 (Fin.last n) - a (Fin.last n) := by
  have ht : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hord : OrderedDeformation a (p.entries 1) := p.ordered 1 ht
  have he : a (Fin.last n) < p.entries 1 (Fin.last n) := hord.2 (Fin.last n)
  have hshift (j : ℕ) (hj : j ≤ n) : partialSum (p.entries 1) j = partialSum a (j + 1) - 1 := by
    cases j with
    | zero => rw [partialSum_zero, partialSum_one, ha0, sub_self]
    | succ j => exact hp.2 _ (Nat.succ_pos _) (Nat.lt_succ_of_le hj)
  have hD : D (Fin.snoc a (p.entries 1 (Fin.last n))) = 0 := by
    rw [← phi_one_eq_append_D ha' hord hshift]
    exact p.phi_zero 1 ht (n + 1) (Nat.succ_pos _) le_rfl
  refine ⟨he, ⟨sorted_snoc ha.1 he.le, ?_⟩, ?_⟩
  · intro j hj hj'
    rcases lt_or_eq_of_le hj' with hj' | rfl
    · have hjn : j ≤ n + 1 := Nat.le_of_lt_succ hj'
      rw [takePrefix_snoc a (p.entries 1 (Fin.last n)) hjn]
      exact ha.2 j hj hjn
    · exact hD
  · have hv (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Icc 0 1) :
        incrementBound t < p.velocity (i.val + 1) t - p.velocity i.val t :=
      p.entry_velocity_gt r (fun j _ => congrFun hs j) ha ha' hp.1 i ht
    simpa only [one_mul] using p.entry_growth hv (Fin.last n) ht

end Path

/-- The ordinary bounds of Proposition 6.2 for each calibrated list. -/
def CalibratedOrdinaryBounds : Prop :=
  ∀ (n : ℕ) (a : Coordinates (n + 1)), a 0 = 1 → StrictMono a → Calibrated a →
    ∃ r : OrdinaryRows (n + 1), r.scale = rowScale a

theorem complete_paths_of_ordinary_bounds (hOrd : CalibratedOrdinaryBounds) :
    ∀ (n : ℕ) (a : Coordinates (n + 1)), a 0 = 1 → StrictMono a → Calibrated a →
      (∃ p : Path a 1, p.IsComplete) ∧
      ∀ p : Path a 1, p.IsComplete → a (Fin.last n) < p.entries 1 (Fin.last n) ∧
        Calibrated (Fin.snoc a (p.entries 1 (Fin.last n))) ∧
        gamma < p.entries 1 (Fin.last n) - a (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro a ha0 ham ha
    have ha' : StrictlySorted a :=
      ⟨fun i => zero_lt_one.trans_le (ha0 ▸ ham.monotone (Fin.zero_le i)), ham⟩
    obtain ⟨r, hs⟩ := hOrd 0 a ha0 ham ha
    exact ⟨Path.complete_singleton ha ha' ha0, fun p hp => p.endpoint_of_complete r hs ha ha' ha0 hp⟩
  | succ n ih =>
    intro a ha0 ham ha
    have ha' : StrictlySorted a :=
      ⟨fun i => zero_lt_one.trans_le (ha0 ▸ ham.monotone (Fin.zero_le i)), ham⟩
    obtain ⟨r, hs⟩ := hOrd (n + 1) a ha0 ham ha
    let hk : n + 1 ≤ n + 2 := Nat.le_succ (n + 1)
    let ak := takePrefix a hk
    have hak : Calibrated ak := ha.takePrefix hk
    have hak' : StrictlySorted ak := ha'.takePrefix hk
    have hak0 : ak 0 = 1 := ha0
    obtain ⟨⟨q, hq⟩, hEnd⟩ := ih ak hak0 hak'.2 hak
    obtain ⟨hc, hcCal, _⟩ := hEnd q hq
    have hcLast : q.entries 1 (Fin.last n) = a (Fin.last (n + 1)) := by
      have haL : ak (Fin.last n) < a (Fin.last (n + 1)) := ham (Fin.castSucc_lt_last _)
      have hcal : Calibrated (Fin.snoc ak (a (Fin.last (n + 1)))) := by
        rw [show Fin.snoc ak (a (Fin.last (n + 1))) = a from snoc_takePrefix_last a]
        exact ha
      have h₁ : D (Fin.snoc ak (q.entries 1 (Fin.last n))) = 0 :=
        hcCal.2 (n + 2) (Nat.succ_pos _) le_rfl
      have h₂ : D (Fin.snoc ak (a (Fin.last (n + 1)))) = 0 :=
        hcal.2 (n + 2) (Nat.succ_pos _) le_rfl
      exact (strictMonoOn_append_D hak).injOn hc.le haL.le (h₁.trans h₂.symm)
    have hprev (j : ℕ) (hj : j < n + 1) : q.position j 1 = partialSum a (j + 1) - 1 := by
      cases j with
      | zero =>
        change q.position 0 1 = partialSum a 1 - 1
        rw [Path.position, partialSum_zero, partialSum_one, ha0, sub_self]
      | succ j =>
        rw [hq.2 (j + 1) (Nat.succ_pos j) hj, partialSum_takePrefix a hk hj]
    have hshift (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ n + 1) : q.position j 1 = partialSum a (j + 1) - 1 := by
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact hprev j hj
      · have hqAdd : q.position (n + 1) 1 = q.position n 1 + q.entries 1 (Fin.last n) :=
          partialSum_add_entry (q.entries 1) (Fin.last n)
        have haAdd := partialSum_add_entry a (Fin.last (n + 1))
        rw [hprev n (Nat.lt_succ_self n), hcLast] at hqAdd
        simp only [Fin.val_last] at haAdd
        linarith only [hqAdd, haAdd]
    obtain ⟨p, hp⟩ := Path.extend_to_one r hs ha ha' ha0 (Nat.succ_pos n) q hq.1 hshift
    have hpC : p.IsComplete := by
      refine ⟨Path.all_loss_bounds_of_completed_prefix r hs ha ha' (Nat.succ_pos n) p q
        (fun t _ => hp t) hq.1 hshift, ?_⟩
      intro j hj hj'
      have hle := Nat.le_of_lt_succ hj'
      exact (p.prefix_position_eqOn hk q hle (fun t _ => hp t) ⟨zero_le_one, le_rfl⟩).trans (hshift j hj hle)
    exact ⟨⟨p, hpC⟩, fun p hp => p.endpoint_of_complete r hs ha ha' ha0 hp⟩

theorem strictCorners_of_ordinary_bounds (hOrd : CalibratedOrdinaryBounds) : StrictCorners := by
  apply strictCorners_of_extension
  intro n a ha0 hm ha
  obtain ⟨⟨p, hp⟩, hEnd⟩ := complete_paths_of_ordinary_bounds hOrd n a ha0 hm ha
  exact ⟨p.entries 1 (Fin.last n), hEnd p hp⟩

end

end SJA
