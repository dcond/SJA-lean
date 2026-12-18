module

public import SJA.PathRows
public import SJA.Induction
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

@[expose] public section

open Set
open scoped Topology

namespace SJA

noncomputable section

theorem partialSum_one {n : ℕ} (a : Coordinates (n + 1)) : partialSum a 1 = a 0 := by
  simpa only [Fin.val_zero, partialSum_zero, zero_add] using partialSum_add_entry a 0

namespace Path

theorem prefix_loss_eqOn {n k j : ℕ} {a : Coordinates n} {T U : ℝ} (p : Path a T)
    (hk : k ≤ n) (q : Path (takePrefix a hk) U) (hj : j ≤ k) (hTU : T ≤ U)
    (he : ∀ t ∈ Icc 0 T, takePrefix (p.displacement t) hk = q.displacement t) :
    EqOn (p.loss j) (q.loss j) (Icc 0 T) := by
  intro t ht
  have hv := p.prefix_velocity_eqOn hk q hj hTU he
  by_cases h : t = 0
  · subst t
    have hq := (q.hasDerivAt_velocity j ⟨le_rfl, q.time_pos.le⟩).hasDerivWithinAt
      (s := Icc 0 T)
    have hp := (p.hasDerivAt_velocity j ht).hasDerivWithinAt (s := Icc 0 T)
    have hU := uniqueDiffOn_Icc p.time_pos 0 ht
    have hd := (hp.derivWithin hU).symm.trans ((hq.congr_of_mem hv ht).derivWithin hU)
    rw [p.loss_at_zero, q.loss_at_zero, hd, rowOffset_takePrefix a hk hj]
  · unfold loss
    rw [ite_eq_right h, ite_eq_right h, hv ht,
      rowScale_takePrefix a hk hj, rowOffset_takePrefix a hk hj]

theorem velocity_zero_index {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (t : ℝ) :
    p.velocity 0 t = 0 := by
  rw [velocity, show p.position 0 = fun _ => (0 : ℝ) from funext (fun _ => partialSum_zero _)]
  exact (hasDerivAt_const t (0 : ℝ)).deriv

theorem hasDerivAt_entry {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => p.entries s i) (p.velocity (i.val + 1) t - p.velocity i.val t) t := by
  have he (s : ℝ) : p.position (i.val + 1) s - p.position i.val s = p.entries s i := by
    unfold position
    rw [partialSum_add_entry (p.entries s) i, add_sub_cancel_left]
  exact ((p.hasDerivAt_position (i.val + 1) ht).sub (p.hasDerivAt_position i.val ht)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (he s).symm)

theorem entry_velocity_gt {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (r : OrdinaryRows n)
    (hs : ∀ j ≤ n, r.scale j = rowScale a j) (ha : Calibrated a) (ha' : StrictlySorted a)
    (hloss : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) T, 0 < p.loss j t ∧ p.loss j t < beta t)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    incrementBound t < p.velocity (i.val + 1) t - p.velocity i.val t := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans p.time_le_one⟩
  by_cases hi : i.val = 0
  · have hv : p.velocity 1 t = Real.sqrt 2 := p.first_velocity r.rank_pos ha ha' ht
    rw [hi, zero_add, hv, velocity_zero_index, sub_zero]
    have hg : 1 < Real.sqrt 2 := by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hb : 0 ≤ t * beta t := mul_nonneg ht.1 ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans (beta_bounds ht1).1)
    unfold incrementBound
    linarith
  · have hpos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 hi
    have hEq (j : ℕ) (hj : j ≤ n) : p.velocity j t = r.scale j + t * (r.d j - p.loss j t) := by
      rw [OrdinaryRows.d, hs j hj]
      exact p.velocity_eq_loss hj t
    rw [hEq _ i.isLt, hEq _ i.isLt.le]
    exact velocity_sub_gt_incrementBound ht.1 (r.scale_step hpos i.isLt)
      (r.d_mono hpos (Nat.le_succ _) i.isLt) (hloss _ hpos i.isLt.le t ht).1.le
      (hloss _ (Nat.succ_pos _) i.isLt t ht).2.le

theorem entry_growth {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T)
    (hvel : ∀ (i : Fin n) (t : ℝ), t ∈ Icc 0 T →
      incrementBound t < p.velocity (i.val + 1) t - p.velocity i.val t)
    (i : Fin n) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    t * gamma < p.entries t i - a i := by
  have h0 : p.entries 0 i = a i := congrFun p.entries_zero i
  rw [← h0]
  apply increment_growth_of_derivative (db := fun s => p.velocity (i.val + 1) s - p.velocity i.val s)
    ⟨ht.1, ht.2.trans p.time_le_one⟩
  · exact (fun (x : ℝ) hx => ((p.contDiffAt_velocity _ ⟨hx.1, hx.2.trans ht.2⟩).continuousAt.sub
        (p.contDiffAt_velocity _ ⟨hx.1, hx.2.trans ht.2⟩).continuousAt).continuousWithinAt)
  · exact fun x hx => p.hasDerivAt_entry i ⟨hx.1, hx.2.trans ht.2⟩
  · exact fun x hx => hvel i x ⟨hx.1, hx.2.trans ht.2⟩

theorem shifted_entries {n : ℕ} {a : Coordinates (n + 1)} (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (ha0 : a 0 = 1) (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) (i : Fin n) :
    q.entries 1 i = a i.succ := by
  have h0 : q.position 0 1 = partialSum a (0 + 1) - 1 := by
    unfold position
    rw [partialSum_zero, partialSum_one, ha0, sub_self]
  have hS (j : ℕ) (hj : j ≤ n) : q.position j 1 = partialSum a (j + 1) - 1 := by
    cases j with
    | zero => exact h0
    | succ j => exact hshift _ (Nat.succ_pos _) hj
  have hq : q.position (i.val + 1) 1 = q.position i.val 1 + q.entries 1 i :=
    partialSum_add_entry (q.entries 1) i
  rw [hS _ i.isLt, hS _ i.isLt.le] at hq
  have ha := partialSum_add_entry a i.succ
  simp only [Fin.val_succ] at ha
  linarith only [hq, ha]

theorem entry_separation {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T)
    (q : Path (takePrefix a (Nat.le_succ n)) 1) (ha0 : a 0 = 1)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1)
    (hp : ∀ (i : Fin (n + 1)) (t : ℝ), t ∈ Icc 0 T →
      incrementBound t < p.velocity (i.val + 1) t - p.velocity i.val t)
    (hq : ∀ (i : Fin n) (t : ℝ), t ∈ Icc 0 1 →
      incrementBound t < q.velocity (i.val + 1) t - q.velocity i.val t)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    gamma < p.entries t i.succ - q.entries t i := by
  have hderiv (m : ℕ) {b : Coordinates m} {V : ℝ} (z : Path b V) (j : Fin m) :
      ContinuousOn (fun x => z.velocity (j.val + 1) x - z.velocity j.val x) (Icc 0 V) :=
    (fun x hx => ((z.contDiffAt_velocity (j.val + 1) hx).continuousAt.sub
      (z.contDiffAt_velocity j.val hx).continuousAt).continuousWithinAt)
  refine row_separation (earlier := fun x => q.entries x i) (later := fun x => p.entries x i.succ)
    (earlier' := fun x => q.velocity (i.val + 1) x - q.velocity i.val x)
    (later' := fun x => p.velocity (i.succ.val + 1) x - p.velocity i.succ.val x)
    ⟨ht.1, ht.2.trans p.time_le_one⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (q.shifted_entries ha0 hshift i).trans (congrFun p.entries_zero i.succ).symm
  · exact (hderiv _ q i).mono (Icc_subset_Icc_left ht.1)
  · exact (hderiv _ p i.succ).mono (Icc_subset_Icc_right ht.2)
  · exact fun x hx => q.hasDerivAt_entry i ⟨ht.1.trans hx.1, hx.2⟩
  · exact fun x hx => p.hasDerivAt_entry i.succ ⟨hx.1, hx.2.trans ht.2⟩
  · exact fun x hx => hq i x ⟨ht.1.trans hx.1, hx.2⟩
  · exact fun x hx => hp i.succ x ⟨hx.1, hx.2.trans ht.2⟩

end Path

def OrdinaryRows.restrict {m n : ℕ} (r : OrdinaryRows n) (hm : m ≤ n) (hm0 : 1 ≤ m) :
    OrdinaryRows m where
  rank_pos := hm0
  scale := r.scale
  scale_nonneg j hj := r.scale_nonneg j (hj.trans hm)
  scale_one := r.scale_one
  scale_two_lower h := r.scale_two_lower (h.trans hm)
  scale_two_upper h := r.scale_two_upper (h.trans hm)
  scale_three_upper h := r.scale_three_upper (h.trans hm)
  scale_succ_sq j hj hj' := r.scale_succ_sq j hj (hj'.trans_le hm)
  scale_sq_lt j hj hj' := r.scale_sq_lt j hj (hj'.trans hm)
  offset_lt_sqrt j hj hj' := r.offset_lt_sqrt j hj (hj'.trans hm)
  offset_lt_sqrt_sub j hj hj' := r.offset_lt_sqrt_sub j hj (hj'.trans hm)

end

end SJA
