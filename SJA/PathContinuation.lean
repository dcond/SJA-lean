module

public import SJA.Path
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

@[expose] public section

open Filter MvPolynomial Set
open scoped ContDiff Topology

namespace SJA
namespace Path

noncomputable section

/-- Continue a compatible family of initial intervals through an ordered
limit. At time one the extension includes the endpoint. -/
theorem continue_at {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    (p : Path (takePrefix a (Nat.le_succ n)) 1) {T c : ℝ} (hT : T ∈ Ioc 0 1) (z : ℝ → ℝ)
    (hbefore : ∀ r ∈ Ioo 0 T, ∃ q : Path a r, q.displacement = fun t => Fin.snoc (p.displacement t) (z t))
    (hlim : Tendsto (fun t => a (Fin.last n) + t * z t) (𝓝[<] T) (𝓝 c))
    (hord : OrderedDeformation a (Fin.snoc (p.entries T) c)) :
    ∃ U, T ≤ U ∧ (T < 1 → T < U) ∧ ∃ q : Path a U,
      (∀ t, takePrefix (q.displacement t) (Nat.le_succ n) = p.displacement t) ∧
      EqOn q.displacement (fun t => Fin.snoc (p.displacement t) (z t)) (Ico 0 T) := by
  let old (t : ℝ) : Coordinates (n + 1) := Fin.snoc (p.displacement t) (z t)
  let lastEntry (t : ℝ) := a (Fin.last n) + t * z t
  have hOldEntries (t : ℝ) : a + t • old t = Fin.snoc (p.entries t) (lastEntry t) :=
    p.entries_snoc_displacement t (z t)
  have hOldData (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiffAt ℝ ω old t ∧ (0 < t →
      OrderedDeformation a (a + t • old t) ∧ Phi a t (a + t • old t) = 0) := by
    let r := (t + T) / 2
    have htr : t < r := by dsimp [r]; linarith [ht.2]
    have hrT : r < T := by dsimp [r]; linarith [ht.2]
    obtain ⟨q, he⟩ := hbefore r ⟨ht.1.trans_lt htr, hrT⟩
    have he' : q.displacement = old := he
    refine ⟨he' ▸ q.smooth t ⟨ht.1, htr.le⟩, fun hpos => ?_⟩
    have ho := q.ordered t ⟨hpos, htr.le⟩
    have hp := q.phi_zero t ⟨hpos, htr.le⟩ (n + 1) (Nat.succ_pos _) le_rfl
    rw [he'] at ho hp
    exact ⟨ho, hp⟩
  have hLeftPos : ∀ᶠ t in 𝓝 T, 0 < t := Ioi_mem_nhds hT.1
  have hLeft : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T :=
    (hLeftPos.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hpair : Tendsto (fun t : ℝ => (t, lastEntry t)) (𝓝[<] T) (𝓝 (T, c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
  let F (s : ℝ × ℝ) := eval (fun i => i.elim s.1 (Fin.snoc (p.entries s.1) s.2)) (phiPolynomial a)
  have hp : ContDiffAt ℝ ω p.entries T :=
    (p.analyticAt_entries (Ioc_subset_Icc_self hT)).contDiffAt
  have hF : ContinuousAt F (T, c) := by
    have hfst : ContDiffAt ℝ ω (Prod.fst : ℝ × ℝ → ℝ) (T, c) := contDiffAt_fst
    have hs : ContDiffAt ℝ ω (fun x : ℝ × ℝ => p.entries x.1) (T, c) := by
      have h := hp.comp (T, c) hfst
      exact h
    have hB : ContDiffAt ℝ ω (fun x : ℝ × ℝ => @Fin.snoc n (fun _ => ℝ) (p.entries x.1) x.2) (T, c) :=
      contDiffAt_snoc hs contDiffAt_snd
    have harg : ContinuousAt (fun x : ℝ × ℝ => (x.1, @Fin.snoc n (fun _ => ℝ) (p.entries x.1) x.2)) (T, c) :=
      continuous_fst.continuousAt.prodMk hB.continuousAt
    have hcomp := (contDiff_eval_optionPolynomial (phiPolynomial a)).continuous.continuousAt.comp harg
    exact hcomp
  have hleftZero : ∀ᶠ t in 𝓝[<] T, F (t, lastEntry t) = 0 := hLeft.mono fun t ht => by
    have h := (hOldData t ⟨ht.1.le, ht.2⟩).2 ht.1
    unfold F
    rw [← hOldEntries t, eval_phiPolynomial ha' h.1, h.2]
  have hroot : Phi a T (Fin.snoc (p.entries T) c) = 0 := by
    have hzero : Tendsto (fun t => F (t, lastEntry t)) (𝓝[<] T) (𝓝 (0 : ℝ)) :=
      (tendsto_congr' hleftZero).2 tendsto_const_nhds
    have he := tendsto_nhds_unique (hF.tendsto.comp hpair) hzero
    change eval (fun i => i.elim T (Fin.snoc (p.entries T) c)) (phiPolynomial a) = 0 at he
    rwa [eval_phiPolynomial ha' hord] at he
  have hprev (i : Fin n) : Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) T
      (takePrefix (Fin.snoc (p.entries T) c) (Nat.succ_le_succ i.isLt.le)) = 0 := by
    rw [takePrefix_snoc (p.entries T) c i.isLt,
      ← takePrefix_takePrefix a (Nat.le_succ n) i.isLt]
    exact p.phi_zero T hT (i.val + 1) (Nat.succ_pos _) i.isLt
  obtain ⟨g, _, hdg, hsolve, huni⟩ := path_continue_local ha ha' hp hord hroot hprev
  have hmatchLeft : ∀ᶠ t in 𝓝[<] T, g t = lastEntry t := by
    filter_upwards [hLeft, hpair huni] with t ht hu
    apply hu.mp
    rw [← hOldEntries t]
    exact ((hOldData t ⟨ht.1.le, ht.2⟩).2 ht.1).2
  have hmatch : ∀ᶠ t in 𝓝 T, t < T → g t = lastEntry t :=
    eventually_nhdsWithin_iff.1 hmatchLeft
  let w (t : ℝ) := if t < T then z t else (g t - a (Fin.last n)) / t
  let next (t : ℝ) : Coordinates (n + 1) := Fin.snoc (p.displacement t) (w t)
  have hcut (t : ℝ) : takePrefix (next t) (Nat.le_succ n) = p.displacement t :=
    takePrefix_snoc (p.displacement t) (w t) le_rfl
  have hnextGerm : next =ᶠ[𝓝 T] fun t => Fin.snoc (p.displacement t) ((g t - a (Fin.last n)) / t) := by
    filter_upwards [hmatch, Ioi_mem_nhds hT.1] with t hm hpos
    change @Fin.snoc n (fun _ => ℝ) (p.displacement t) (w t) = _
    congr 1
    unfold w
    by_cases ht : t < T
    · rw [ite_eq_left ht, hm ht]
      unfold lastEntry
      exact (eq_div_iff hpos.ne').2 (by ring)
    · rw [ite_eq_right ht]
  have hnextAt : ContDiffAt ℝ ω next T :=
    (contDiffAt_snoc (p.smooth T (Ioc_subset_Icc_self hT))
      ((hdg.sub contDiffAt_const).div contDiffAt_id hT.1.ne')).congr_of_eventuallyEq hnextGerm
  have hafter : ∀ᶠ t in 𝓝 T, T ≤ t → ContDiffAt ℝ ω next t ∧
      OrderedDeformation a (a + t • next t) ∧ Phi a t (a + t • next t) = 0 := by
    filter_upwards [hnextAt.eventually (by simp), hsolve, Ioi_mem_nhds hT.1] with t hd hs hpos ht
    refine ⟨hd, ?_⟩
    have he : a + t • next t = Fin.snoc (p.entries t) (g t) := by
      change a + t • Fin.snoc (p.displacement t) (w t) = _
      rw [p.entries_snoc_displacement]
      unfold w
      rw [ite_eq_right (not_lt_of_ge ht)]
      congr 1
      field_simp [hpos.ne']
      ring
    rwa [he]
  obtain ⟨δ, hδ, hright⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.1 (hafter.filter_mono nhdsWithin_le_nhds)
  let U := min 1 δ
  have hTU : T ≤ U := le_min hT.2 hδ.le
  have hU1 : U ≤ 1 := min_le_left _ _
  have hUδ : U ≤ δ := min_le_right _ _
  have hData (t : ℝ) (ht : t ∈ Icc 0 U) :
      ContDiffAt ℝ ω next t ∧ (0 < t → OrderedDeformation a (a + t • next t) ∧ Phi a t (a + t • next t) = 0) := by
    rcases lt_trichotomy t T with hlt | rfl | hgt
    · have hnear : ∀ᶠ s in 𝓝 t, s < T := Iio_mem_nhds hlt
      have hs : next =ᶠ[𝓝 t] old := hnear.mono fun s hs => by
        change @Fin.snoc n (fun _ => ℝ) (p.displacement s) (w s) = old s
        simp only [w, old, ite_eq_left hs]
      have h := hOldData t ⟨ht.1, hlt⟩
      refine ⟨h.1.congr_of_eventuallyEq hs, fun hpos => ?_⟩
      rw [hs.eq_of_nhds]
      exact h.2 hpos
    · have h := (mem_of_mem_nhds hafter) le_rfl
      exact ⟨h.1, fun _ => h.2⟩
    · have h := hright ⟨hgt, ht.2.trans hUδ⟩ hgt.le
      exact ⟨h.1, fun _ => h.2⟩
  let q : Path a U :=
    { displacement := next
      time_pos := hT.1.trans_le hTU
      time_le_one := hU1
      smooth := fun t ht => (hData t ht).1
      initial := by
        obtain ⟨q₀, he⟩ := hbefore (T / 2) ⟨by linarith [hT.1], by linarith [hT.1]⟩
        have he' : q₀.displacement = old := he
        have hz0 : next 0 = old 0 := by simp only [next, w, ite_eq_left hT.1, old]
        intro j hj
        rw [hz0, ← he']
        exact q₀.initial j hj
      ordered := fun t ht => ((hData t (Ioc_subset_Icc_self ht)).2 ht.1).1
      phi_zero := by
        intro t ht j hj hjn
        rcases lt_or_eq_of_le hjn with hjn | rfl
        · have hj' := Nat.le_of_lt_succ hjn
          rw [← takePrefix_takePrefix a (Nat.le_succ n) hj',
            ← takePrefix_takePrefix (a + t • next t) (Nat.le_succ n) hj',
            takePrefix_add_smul, hcut]
          exact p.phi_zero t ⟨ht.1, ht.2.trans hU1⟩ j hj hj'
        · exact ((hData t (Ioc_subset_Icc_self ht)).2 ht.1).2 }
  refine ⟨U, hTU, fun h => lt_min h hδ, q, hcut, ?_⟩
  intro t ht
  change next t = old t
  simp only [next, w, ite_eq_left ht.2, old]

end

end Path
end SJA
