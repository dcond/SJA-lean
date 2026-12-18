module

public import SJA.PathWeights
public import SJA.ContactComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

theorem hasDerivAt_relativeDeficiency {n : ℕ} {b : ℝ → Coordinates (n + 1)} {u : Coordinates (n + 1)} {t : ℝ}
    (hd : HasDerivAt b u t) (hS : StrictlySorted (b t)) :
    HasDerivAt (fun s => relativeDeficiency (b s))
      (partialSum u (n + 1) * (Q (b t) / P (b t)) +
        ∑ i : Fin n, normalizedWeight (b t) i * (partialSum u (n + 1) - partialSum u (i.val + 1)) *
          (relativeDeficiency (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)) - relativeDeficiency (b t))) t := by
  have hNear : ∀ᶠ s in 𝓝 t, StrictlySorted (b s) :=
    hd.continuousAt.tendsto ((isOpen_strictlySorted (n + 1)).mem_nhds hS)
  have hs := hNear.mono fun _ h => h.sorted
  have hP := (P_pos_of_strictlySorted hS).ne'
  change HasDerivAt (fun s => D (b s) / P (b s)) _ t
  have h := (hasDerivAt_D hd hs).fun_div (hasDerivAt_P hd hs) hP
  convert h using 1
  let d (i : Fin n) := partialSum u (n + 1) - partialSum u (i.val + 1)
  let c (i : Fin n) := takePrefix (b t) (Nat.succ_le_succ i.isLt.le)
  let M := faceWeight (b t)
  change partialSum u (n + 1) * (Q (b t) / P (b t)) +
      (∑ i : Fin n, normalizedWeight (b t) i * d i * (relativeDeficiency (c i) - relativeDeficiency (b t))) =
      ((partialSum u (n + 1) * Q (b t) + ∑ i : Fin n, M i * D (c i) * d i) * P (b t) -
        D (b t) * (∑ i : Fin n, M i * P (c i) * d i)) / (P (b t)) ^ 2
  symm
  calc
    _ = partialSum u (n + 1) * (Q (b t) / P (b t)) +
        ∑ i : Fin n, (M i * D (c i) * d i * P (b t) - D (b t) * (M i * P (c i) * d i)) / (P (b t)) ^ 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      field_simp
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hp := (P_pos_of_strictlySorted (hS.takePrefix (Nat.succ_le_succ i.isLt.le))).ne'
      have hpi : P (c i) ≠ 0 := hp
      change _ = (M i * P (c i) / P (b t)) * d i * (D (c i) / P (c i) - D (b t) / P (b t))
      field_simp

theorem continuousAt_normalizedWeight {n : ℕ} {b : Coordinates (n + 1)} (hb : StrictlySorted b) (i : Fin n) :
    ContinuousAt (fun c => normalizedWeight c i) b := by
  let hk := Nat.sub_le (n + 1) (i.val + 1)
  let hj := Nat.succ_le_succ i.isLt.le
  let S : Set (Coordinates (n + 1)) := {c | StrictlySorted c}
  have hS : S ∈ 𝓝 b := (isOpen_strictlySorted (n + 1)).mem_nhds hb
  have ht : Continuous (fun c : Coordinates (n + 1) => takeSuffix c hk) :=
    continuous_pi fun j => continuous_apply (suffixIndex hk j)
  have hp : Continuous (fun c : Coordinates (n + 1) => takePrefix c hj) :=
    continuous_pi fun j => continuous_apply (Fin.castLE hj j)
  have hQ : ContinuousOn (fun c : Coordinates (n + 1) => Q (takeSuffix c hk)) S :=
    (continuousOn_Q_sorted _).comp ht.continuousOn fun _ hc => (StrictlySorted.takeSuffix hc hk).sorted
  have hPr : ContinuousOn (fun c : Coordinates (n + 1) => P (takePrefix c hj)) S :=
    (continuousOn_P_sorted _).comp hp.continuousOn fun _ hc => (StrictlySorted.takePrefix hc hj).sorted
  have hP : ContinuousOn (@P (n + 1)) S := (continuousOn_P_sorted _).mono fun _ hc => (StrictlySorted.sorted hc)
  have h : ContinuousOn (fun c : Coordinates (n + 1) =>
      (Nat.choose (n + 1) (i.val + 1) : ℝ) * Q (takeSuffix c hk) * P (takePrefix c hj) / P c) S :=
    ((continuousOn_const.mul hQ).mul hPr).div hP fun _ hc => (P_pos_of_strictlySorted hc).ne'
  exact h.continuousAt hS

private theorem initial_slope_of_velocity_equation {v z dv psi : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hv0 : v 0 = s) (hz0 : z 0 = s ^ 2) (hv : HasDerivAt v (dv 0) 0)
    (hz : HasDerivAt z (2 * s) 0) (hdv : ContinuousAt dv 0)
    (hpsi : Tendsto psi (𝓝[>] 0) (𝓝 (psi 0)))
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * dv t =
      v t - (v t)^2 * (v t + 2 * t) / z t + 2 * t * (v t)^2 / z t * psi t) :
    dv 0 = (2 / 3) * psi 0 := by
  let H (t : ℝ) := v t - (v t)^2 * (v t + 2 * t) / z t
  let K (t : ℝ) := 2 * (v t)^2 / z t * psi t
  have hz0' : z 0 ≠ 0 := by rw [hz0]; positivity
  have hH0 : H 0 = 0 := by
    unfold H
    rw [hv0, hz0, mul_zero, add_zero]
    field_simp
    ring
  have hsq : HasDerivAt (fun t => (v t)^2) (2 * s * dv 0) 0 := by
    have hh := hv.pow 2
    change HasDerivAt (fun t => (v t)^2) (↑(2 : ℕ) * (v 0)^(2 - 1) * dv 0) 0 at hh
    simpa only [hv0, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] using hh
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have hp : HasDerivAt (fun t => v t + 2*t) (dv 0 + 2) 0 := hv.add h2
  have hNum : HasDerivAt (fun t => (v t)^2 * (v t + 2*t))
      ((2*s*dv 0) * (v 0 + 2 * 0) + (v 0)^2 * (dv 0 + 2)) 0 := hsq.mul hp
  have hH : HasDerivAt H (-2 * dv 0) 0 := by
    have hh := hv.sub (hNum.fun_div hz hz0')
    change HasDerivAt H _ 0 at hh
    convert hh using 1
    rw [hv0, hz0, mul_zero, add_zero]
    field_simp
    ring
  have hSlope : Tendsto (fun t => H t / t) (𝓝[>] (0 : ℝ)) (𝓝 (-2 * dv 0)) := by
    have hh := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl _)).1
      hH.hasDerivWithinAt
    exact hh.congr' (Eventually.of_forall fun t => by rw [slope_def_field, hH0, sub_zero, sub_zero])
  have hFactor : ContinuousAt (fun t => 2 * (v t)^2 / z t) 0 :=
    ((hv.continuousAt.pow 2).const_mul 2).div hz.continuousAt hz0'
  have hK : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 (2 * psi 0)) := by
    have h := (hFactor.tendsto.mono_left nhdsWithin_le_nhds).mul hpsi
    have hval : 2 * (v 0)^2 / z 0 * psi 0 = 2 * psi 0 := by rw [hv0, hz0]; field_simp
    rwa [hval] at h
  have heq : (fun t => H t / t + K t) =ᶠ[𝓝[>] (0 : ℝ)] dv := by
    filter_upwards [he, self_mem_nhdsWithin] with t heq ht
    have ht0 : 0 < t := ht
    have h : t * dv t = H t + t * K t := by
      unfold H K
      linear_combination heq
    field_simp [ht0.ne']
    linarith only [h]
  have heq0 := tendsto_nhds_unique (hdv.tendsto.mono_left nhdsWithin_le_nhds)
    ((hSlope.add hK).congr' heq)
  linarith only [heq0]

namespace Path

def force {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (t : ℝ) : ℝ :=
  velocityForce (normalizedWeight (p.entries t))
    (fun i => p.velocity (i.val + 1) t) (fun i => 2 * p.position (i.val + 1) t)
    (p.velocity (n + 1) t) (2 * p.position (n + 1) t)

theorem hasDerivAt_velocity {n : ℕ} {a : Coordinates n} {T : ℝ} (p : Path a T) (j : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivAt (p.velocity j) (deriv (p.velocity j) t) t :=
  ((p.contDiffAt_velocity j ht).differentiableAt (by norm_num)).hasDerivAt

/-- Equation (5.4). The derivative is compared on the whole closed time
interval so the identity also holds at the positive right endpoint. -/
theorem velocity_equation {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    let v := p.velocity (n + 1) t
    let Z := 2 * p.position (n + 1) t
    t * deriv (p.velocity (n + 1)) t = v - v^2 * (v + 2 * t) / Z + 2 * t * v^2 / Z * p.force t := by
  let b := p.entries t
  let B := p.position (n + 1) t
  let A (i : Fin n) := p.position (i.val + 1) t
  let v := p.velocity (n + 1) t
  let v' := deriv (p.velocity (n + 1)) t
  let vi (i : Fin n) := p.velocity (i.val + 1) t
  let r := relativeDeficiency b
  let ri (i : Fin n) := relativeDeficiency (takePrefix b (Nat.succ_le_succ i.isLt.le))
  let w := normalizedWeight b
  let q := Q b / P b
  have ht' := Ioc_subset_Icc_self ht
  have hs := p.strictlySorted_entries ha' ht'
  have hv : 0 < v := p.velocity_pos ha ha' le_rfl (Nat.succ_pos n) ht'
  have hvi (i : Fin n) : 0 < vi i := p.velocity_pos ha ha' (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _) ht'
  have hB : 0 < B := partialSum_pos_of_positive hs.1 le_rfl (Nat.succ_pos n)
  have hr : r = 2 * t / v := p.relativeDeficiency_eq_top ha ha' ht'
  have hri (i : Fin n) : ri i = 2 * t / vi i :=
    p.relativeDeficiency_eq ha ha' (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _) ht'
  have hb := ((p.contDiffAt_entries ht').differentiableAt (by norm_num)).hasDerivAt
  have hvj (j : ℕ) : partialSum (deriv p.entries t) j = p.velocity j t :=
    (hasDerivAt_partialSum hb j).deriv.symm
  have hD := hasDerivAt_relativeDeficiency hb hs
  simp only [hvj] at hD
  have hdv : HasDerivAt (fun s => 2 * s / p.velocity (n + 1) s) ((2 * v - 2 * t * v') / v ^ 2) t := by
    have htwo : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    exact htwo.fun_div (p.hasDerivAt_velocity (n + 1) ht') hv.ne'
  have hD' := hdv.hasDerivWithinAt.congr_of_mem
    (fun s hs => p.relativeDeficiency_eq_top ha ha' hs) ht'
  have hU := uniqueDiffOn_Icc p.time_pos t ht'
  have hSlope : ((2 * v - 2 * t * v') / v ^ 2) =
      v * q + ∑ i : Fin n, w i * (v - vi i) * (ri i - r) := by
    exact (hD'.derivWithin hU).symm.trans (hD.hasDerivWithinAt.derivWithin hU)
  have hCenter : 1 + r = B * q + ∑ i : Fin n, w i * (B - A i) * (ri i - r) :=
    normalizedWeight_deficiency_centered hs
  have hSum : B * (∑ i : Fin n, w i * (v - vi i) * (ri i - r)) -
      v * (∑ i : Fin n, w i * (B - A i) * (ri i - r)) = -(v * r) * p.force t := by
    change _ = -(v * r) * ((1 / 2) * ∑ i : Fin n, w i * (v - vi i) * (2 * B / v - 2 * A i / vi i))
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hr, hri]
    field_simp [hv.ne', (hvi i).ne']
    ring
  have he : B * ((2 * v - 2 * t * v') / v^2) = v * (1 + r - r * p.force t) := by
    rw [hSlope]
    linear_combination -v * hCenter + hSum
  rw [hr] at he
  change t * v' = v - v^2 * (v + 2*t) / (2*B) + 2*t*v^2 / (2*B) * p.force t
  linear_combination (norm := (field_simp [hv.ne', hB.ne']; ring)) - (v^2 / (2*B)) * he

/-- Equation (5.5) follows by expanding the force and applying dilation. -/
theorem force_sum {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha : Calibrated a)
    (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (n : ℝ) + p.force t = ∑ i : Fin n, normalizedWeight (p.entries t) i *
      (2 * p.position (n + 1) t * (1 - p.velocity (i.val + 1) t / (2 * p.velocity (n + 1) t)) -
        2 * p.position (i.val + 1) t * p.velocity (n + 1) t / (2 * p.velocity (i.val + 1) t)) := by
  have hv := (p.velocity_pos ha ha' le_rfl (Nat.succ_pos n) ht).ne'
  have hb := p.strictlySorted_entries ha' ht
  rw [← normalizedWeight_dilation hb, force, velocityForce, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hv' := (p.velocity_pos ha ha' (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _) ht).ne'
  unfold position
  field_simp
  ring

theorem force_continuousOn {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T)
    (ha : Calibrated a) (ha' : StrictlySorted a) : ContinuousOn p.force (Icc 0 T) := by
  have hw (i : Fin n) : ContinuousOn (fun t => normalizedWeight (p.entries t) i) (Icc 0 T) := by
    intro t ht
    exact ((continuousAt_normalizedWeight (p.strictlySorted_entries ha' ht) i).comp
      (p.contDiffAt_entries ht).continuousAt).continuousWithinAt
  have hv (j : ℕ) : ContinuousOn (p.velocity j) (Icc 0 T) :=
    fun _ ht => (p.contDiffAt_velocity j ht).continuousAt.continuousWithinAt
  have hz (j : ℕ) : ContinuousOn (fun t => 2 * p.position j t) (Icc 0 T) :=
    continuousOn_const.mul (fun _ ht => (p.contDiffAt_position j ht).continuousAt.continuousWithinAt)
  have hv0 (j : ℕ) (hj : j ≤ n + 1) (hj0 : 0 < j) (t : ℝ) (ht : t ∈ Icc 0 T) : p.velocity j t ≠ 0 :=
    (p.velocity_pos ha ha' hj hj0 ht).ne'
  unfold force velocityForce
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro i _
  exact ((hw i).mul ((hv (n + 1)).sub (hv (i.val + 1)))).mul
    (((hz (n + 1)).div (hv (n + 1)) (hv0 _ le_rfl (Nat.succ_pos n))).sub
      ((hz (i.val + 1)).div (hv (i.val + 1)) (hv0 _ (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _))))

theorem force_zero {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T) (ha' : StrictlySorted a) :
    p.force 0 = (1 / 2) * ∑ i : Fin n, normalizedWeight a i * (rowScale a (n + 1) - rowScale a (i.val + 1))^2 := by
  have hZ (j : ℕ) : 2 * p.position j 0 = (rowScale a j)^2 := by
    rw [p.position_zero, rowScale_sq ha'.sorted.1]
  rw [force, velocityForce, p.entries_zero, p.velocity_at_zero le_rfl, hZ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hj : i.val + 1 ≤ n + 1 := Nat.succ_le_succ i.isLt.le
  have hs := (rowScale_pos ha'.1 le_rfl (Nat.succ_pos n)).ne'
  have hs' := (rowScale_pos ha'.1 hj (Nat.succ_pos _)).ne'
  rw [p.velocity_at_zero hj, hZ]
  field_simp

/-- The initial derivative (5.6) from the right-hand limit of (5.4). -/
theorem velocity_deriv_at_zero {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ} (p : Path a T)
    (ha : Calibrated a) (ha' : StrictlySorted a) :
    deriv (p.velocity (n + 1)) 0 = (2 / 3) * p.force 0 := by
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, p.time_pos.le⟩
  have hs := rowScale_pos ha'.1 le_rfl (Nat.succ_pos n)
  have hz0 : 2 * p.position (n + 1) 0 = (rowScale a (n + 1))^2 := by
    rw [p.position_zero, rowScale_sq ha'.sorted.1]
  have hz : HasDerivAt (fun t => 2 * p.position (n + 1) t) (2 * rowScale a (n + 1)) 0 := by
    rw [← p.velocity_at_zero le_rfl]
    exact (p.hasDerivAt_position (n + 1) ht0).const_mul 2
  have hdv : ContinuousAt (deriv (p.velocity (n + 1))) 0 :=
    ((p.contDiffAt_velocity (n + 1) ht0).derivWithin (m := 0) (by norm_num)).continuousAt
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT p.time_pos]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have hforce := ((p.force_continuousOn ha ha') 0 ht0).tendsto.mono_left hFilter
  have hTime : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT p.time_pos]
    exact self_mem_nhdsWithin
  exact initial_slope_of_velocity_equation hs (p.velocity_at_zero le_rfl) hz0
    (p.hasDerivAt_velocity (n + 1) ht0) hz hdv hforce (hTime.mono fun _ ht => p.velocity_equation ha ha' ht)

end Path

end

end SJA
