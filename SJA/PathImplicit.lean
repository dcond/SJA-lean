module

public import SJA.RescaledDeficiency
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

@[expose] public section

open Filter MvPolynomial Set
open scoped BigOperators ContDiff Topology

namespace SJA

noncomputable section

private theorem exists_implicit_real {f : ℝ × ℝ → ℝ} {t x d : ℝ}
    (hf : ContDiffAt ℝ ω f (t, x)) (hd : HasDerivAt (fun r => f (t, r)) d x) (hd0 : d ≠ 0) :
    ∃ g : ℝ → ℝ, g t = x ∧ ContDiffAt ℝ ω g t ∧
      (∀ᶠ s in 𝓝 t, f (s, g s) = f (t, x)) ∧
      (∀ᶠ p in 𝓝 (t, x), f p = f (t, x) ↔ g p.1 = p.2) := by
  let A := fderiv ℝ f (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hlin : HasDerivAt (fun r : ℝ => (t, r)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have hA1 : A 1 = d :=
    (((hf.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt x hlin).unique hd
  have hA (r : ℝ) : A r = r * d := by
    calc
      _ = A (r • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = _ := by rw [map_smul, hA1, smul_eq_mul]
  let B := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹
  have hInv : A.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := B) ?_ ?_ <;>
      apply ContinuousLinearMap.ext <;> intro r <;>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hA, B,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] <;> field_simp
  exact ⟨hf.implicitFunction (by norm_num) hInv, hf.implicitFunction_apply_self (by norm_num) hInv,
    hf.contDiffAt_implicitFunction (by norm_num) hInv, hf.eventually_apply_implicitFunction (by norm_num) hInv,
    hf.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv⟩

theorem contDiffAt_snoc {n : ℕ} {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → Coordinates n} {c : E → ℝ} {x : E} (hb : ContDiffAt ℝ k b x) (hc : ContDiffAt ℝ k c x) :
    ContDiffAt ℝ k (fun p => @Fin.snoc n (fun _ => ℝ) (b p) (c p)) x := by
  apply contDiffAt_pi.2
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using hc
  | cast i => simpa only [Fin.snoc_castSucc] using contDiffAt_pi.1 hb i

theorem contDiffAt_partialSum {n : ℕ} {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → Coordinates n} {x : E} (hb : ContDiffAt ℝ k b x) (j : ℕ) :
    ContDiffAt ℝ k (fun p => partialSum (b p) j) x := by
  unfold partialSum
  apply ContDiffAt.sum
  intro i _
  by_cases hi : i.val < j
  · simp only [ite_eq_left hi]
    exact contDiffAt_pi.1 hb i
  · simp only [ite_eq_right hi]
    exact contDiffAt_const

/-- Start the next scaled row by applying the implicit function theorem at zero.
The previous rows are specified by the increments of their scaled displacements. -/
theorem path_start {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {z : ℝ → Coordinates n} (hz : ContDiffAt ℝ ω z 0) (hstart : ∀ j ≤ n, partialSum (z 0) j = rowScale a j) :
    ∃ ell : ℝ → ℝ, ell 0 = rowScale a (n + 1) ∧ ContDiffAt ℝ ω ell 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        let b := a + t • Fin.snoc (z t) (ell t - partialSum (z t) n)
        OrderedDeformation a b ∧ Phi a t b = 0 := by
  let s := rowScale a (n + 1)
  let Z (p : ℝ × ℝ) : Coordinates (n + 1) := Fin.snoc (z p.1) (p.2 - partialSum (z p.1) n)
  let F (p : ℝ × ℝ) := rescaledPhi a p.1 (Z p)
  have hZ : ContDiffAt ℝ ω Z (0, s) := by
    have hprev : ContDiffAt ℝ ω (fun p : ℝ × ℝ => z p.1) (0, s) :=
      hz.comp (0, s) contDiffAt_fst
    exact contDiffAt_snoc hprev (contDiffAt_snd.sub (contDiffAt_partialSum hprev n))
  have harg : ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, Z p)) (0, s) := contDiffAt_fst.prodMk hZ
  have hrescale : ContDiffAt ℝ ω (fun p : ℝ × Coordinates (n + 1) => rescaledPhi a p.1 p.2) (0, Z (0, s)) :=
    (contDiff_rescaledPhi a).contDiffAt
  have hF : ContDiffAt ℝ ω F (0, s) := by
    have h := hrescale.comp (0, s) harg
    exact h
  have hd : HasDerivAt (fun ell => F (0, ell)) (s * Q a) s := hasDerivAt_rescaledPhi_last_zero ha (z 0)
  have hs : 0 < s := rowScale_pos ha'.1 le_rfl (Nat.succ_pos _)
  obtain ⟨ell, h0, hdiff, hroot, _⟩ :=
    exists_implicit_real hF hd (mul_pos hs (Q_pos_of_strictlySorted ha')).ne'
  have hF0 : F (0, s) = 0 := rescaledPhi_last_zero_at_scale ha (z 0)
  let k (t : ℝ) := Z (t, ell t)
  have hcont : ContinuousAt k 0 := by
    have h := continuousAt_id.prodMk hdiff.continuousAt
    have he : ((0 : ℝ), ell 0) = (0, s) := congrArg (Prod.mk (0 : ℝ)) h0
    change ContinuousAt (fun t : ℝ => (t, ell t)) 0 at h
    exact ContinuousAt.comp_of_eq (f := fun t : ℝ => (t, ell t)) hZ.continuousAt h he
  have hpos : ∀ i, 0 < k 0 i := by
    intro i
    change 0 < @Fin.snoc n (fun _ => ℝ) (z 0) (ell 0 - partialSum (z 0) n) i
    rw [h0]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, hstart n le_rfl]
      apply sub_pos.2
      exact strictMonoOn_rowScale ha'.1 (mem_Iic.2 (Nat.le_succ n)) (mem_Iic.2 le_rfl) (Nat.lt_succ_self n)
    | cast i =>
      rw [Fin.snoc_castSucc]
      have he := partialSum_add_entry (z 0) i
      rw [hstart _ i.isLt, hstart _ i.isLt.le] at he
      have hi : i.val + 1 ≤ n + 1 := Nat.succ_le_succ i.isLt.le
      have hlt := strictMonoOn_rowScale ha'.1 (mem_Iic.2 (i.isLt.le.trans (Nat.le_succ n)))
        (mem_Iic.2 hi) (Nat.lt_succ_self i.val)
      linarith
  refine ⟨ell, h0, hdiff, ?_⟩
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht, eventually_orderedDeformation_add_smul ha' hcont hpos,
    hroot.filter_mono nhdsWithin_le_nhds] with t ht hb he
  refine ⟨hb, ?_⟩
  change rescaledPhi a t (k t) = F (0, s) at he
  rw [← rescaledPhi_mul_sq ha ha' ht hb, he, hF0, mul_zero]

/-- At an ordered limit, the last entry extends locally and is unique among
solutions close to the limit. -/
theorem path_continue_local {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {b : ℝ → Coordinates n} {T c : ℝ} (hb : ContDiffAt ℝ ω b T)
    (hord : OrderedDeformation a (Fin.snoc (b T) c)) (hroot : Phi a T (Fin.snoc (b T) c) = 0)
    (hprev : ∀ i : Fin n, Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) T
      (takePrefix (Fin.snoc (b T) c) (Nat.succ_le_succ i.isLt.le)) = 0) :
    ∃ g : ℝ → ℝ, g T = c ∧ ContDiffAt ℝ ω g T ∧
      (∀ᶠ s in 𝓝 T, OrderedDeformation a (Fin.snoc (b s) (g s)) ∧ Phi a s (Fin.snoc (b s) (g s)) = 0) ∧
      (∀ᶠ p in 𝓝 (T, c), Phi a p.1 (Fin.snoc (b p.1) p.2) = 0 ↔ g p.1 = p.2) := by
  let B (p : ℝ × ℝ) : Coordinates (n + 1) := Fin.snoc (b p.1) p.2
  let F (p : ℝ × ℝ) := eval (fun i => i.elim p.1 (B p)) (phiPolynomial a)
  have hB : ContDiffAt ℝ ω B (T, c) := contDiffAt_snoc (hb.comp (T, c) contDiffAt_fst) contDiffAt_snd
  have hpair : ContDiffAt ℝ ω (fun p : ℝ × ℝ => (p.1, B p)) (T, c) := contDiffAt_fst.prodMk hB
  have hpoly : ContDiffAt ℝ ω (fun p : ℝ × Coordinates (n + 1) =>
      eval (fun i => i.elim p.1 p.2) (phiPolynomial a)) (T, B (T, c)) :=
    (contDiff_eval_optionPolynomial (phiPolynomial a)).contDiffAt
  have hF : ContDiffAt ℝ ω F (T, c) := by
    have h := hpoly.comp (T, c) hpair
    exact h
  have hNear : ∀ᶠ p in 𝓝 (T, c), OrderedDeformation a (B p) :=
    hB.continuousAt.tendsto ((isOpen_orderedDeformation a).mem_nhds hord)
  have hEq : ∀ᶠ p in 𝓝 (T, c), F p = Phi a p.1 (B p) :=
    hNear.mono fun p hp => eval_phiPolynomial ha' hp p.1
  have hF0 : F (T, c) = 0 := (eval_phiPolynomial ha' hord T).trans hroot
  have hd : HasDerivAt (fun r : ℝ => Phi a T (B (T, r))) (D (B (T, c))) c :=
    hasDerivAt_phi_snoc (b := b T) (c := c) (t := T) ha ha' hord hprev
  have hc : ContinuousAt (fun r : ℝ => (T, r)) c := continuousAt_const.prodMk continuousAt_id
  have hevent : (fun r => F (T, r)) =ᶠ[𝓝 c] fun r => Phi a T (B (T, r)) := hc.tendsto hEq
  obtain ⟨g, hg, hdg, hsolve, hunique⟩ :=
    exists_implicit_real hF (hd.congr_of_eventuallyEq hevent) (deformed_D_pos ha ha' hord).ne'
  have hgpair : ContinuousAt (fun s : ℝ => (s, g s)) T := continuousAt_id.prodMk hdg.continuousAt
  have hgt : Filter.Tendsto (fun s : ℝ => (s, g s)) (𝓝 T) (𝓝 (T, c)) := by
    simpa only [hg] using hgpair.tendsto
  refine ⟨g, hg, hdg, ?_, ?_⟩
  · filter_upwards [hgt hNear, hgt hEq, hsolve] with s hs he hs0
    exact ⟨hs, he.symm.trans (hs0.trans hF0)⟩
  · filter_upwards [hEq, hunique] with p hp hu
    simpa only [hp, hF0] using hu

end

end SJA
