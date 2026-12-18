module

public import SJA.PathContinuation
public import SJA.PathEntryBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

@[expose] public section

open Filter Set
open scoped Topology

namespace SJA

noncomputable section

theorem snoc_takePrefix_last {n : ℕ} (b : Coordinates (n + 1)) :
    Fin.snoc (takePrefix b (Nat.le_succ n)) (b (Fin.last n)) = b := by
  funext i
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]
  | cast i => exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem orderedDeformation_snoc_mono {n : ℕ} {a : Coordinates (n + 1)} {b : Coordinates n}
    {c d : ℝ} (h : OrderedDeformation a (Fin.snoc b c)) (hd : c ≤ d) :
    OrderedDeformation a (Fin.snoc b d) := by
  have hval (i : Fin (n + 1)) : (@Fin.snoc n (fun _ => ℝ) b c) i ≤ (@Fin.snoc n (fun _ => ℝ) b d) i := by
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hd
    | cast i => simp only [Fin.snoc_castSucc, le_rfl]
  refine ⟨⟨fun i => (h.1.1 i).trans_le (hval i), ?_⟩, fun i => (h.2 i).trans_le (hval i)⟩
  intro i j hij
  have hi : i ≠ Fin.last n := fun he => (not_lt_of_ge (Fin.le_last j)) (he ▸ hij)
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
  have he := (h.1.2 hij).trans_le (hval j)
  simpa only [Fin.snoc_castSucc] using he

theorem orderedDeformation_snoc_of {n : ℕ} {a : Coordinates (n + 1)} {b : Coordinates n} {c : ℝ}
    (ha : 0 ≤ a (Fin.last n)) (hb : OrderedDeformation (takePrefix a (Nat.le_succ n)) b)
    (hc : a (Fin.last n) < c) (hlt : ∀ i, b i < c) :
    OrderedDeformation a (Fin.snoc b c) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ha.trans_lt hc
    | cast i => simpa only [Fin.snoc_castSucc] using hb.1.1 i
  · intro i j hij
    have hi : i ≠ Fin.last n := fun he => (not_lt_of_ge (Fin.le_last j)) (he ▸ hij)
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hlt i
    | cast j => simpa only [Fin.snoc_castSucc] using hb.1.2 (Fin.castSucc_lt_castSucc_iff.1 hij)
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hc
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact hb.2 i

theorem strictMonoOn_phi_snoc {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    (b : Coordinates n) (t : ℝ)
    (hprev : ∀ i : Fin n, Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t (takePrefix b i.isLt) = 0) :
    StrictMonoOn (fun c : ℝ => Phi a t (Fin.snoc b c)) {c : ℝ | OrderedDeformation a (Fin.snoc b c)} := by
  let S : Set ℝ := {c | OrderedDeformation a (Fin.snoc b c)}
  have hC : Convex ℝ S := convex_iff_ordConnected.2
    ⟨fun x hx _ _ z hz => orderedDeformation_snoc_mono (show OrderedDeformation a (Fin.snoc b x) from hx) hz.1⟩
  have hD (c : ℝ) (hc : c ∈ S) :
      HasDerivAt (fun c : ℝ => Phi a t (Fin.snoc b c)) (D (Fin.snoc b c)) c := by
    apply hasDerivAt_phi_snoc ha ha' hc
    intro i
    rw [takePrefix_snoc b c i.isLt]
    exact hprev i
  refine strictMonoOn_of_deriv_pos hC (fun c hc => (hD c hc).continuousAt.continuousWithinAt) ?_
  intro c hc
  have hc' := interior_subset hc
  rw [(hD c hc').deriv]
  exact deformed_D_pos ha ha' hc'

namespace Path

theorem last_entry_eq {n : ℕ} {a : Coordinates (n + 1)} {T U : ℝ} (p : Path a T) (q : Path a U)
    (ha : Calibrated a) (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Ioc 0 T) (ht' : t ∈ Ioc 0 U)
    (hc : takePrefix (p.displacement t) (Nat.le_succ n) = takePrefix (q.displacement t) (Nat.le_succ n)) :
    p.entries t (Fin.last n) = q.entries t (Fin.last n) := by
  let b := takePrefix (p.entries t) (Nat.le_succ n)
  have hb : takePrefix (q.entries t) (Nat.le_succ n) = b := by
    unfold b entries
    rw [takePrefix_add_smul, takePrefix_add_smul, hc]
  have hp : (Fin.snoc b (p.entries t (Fin.last n))) = p.entries t := snoc_takePrefix_last _
  have hq : (Fin.snoc b (q.entries t (Fin.last n))) = q.entries t := by
    rw [← hb, snoc_takePrefix_last]
  have hp' : Phi a t (p.entries t) = 0 := p.phi_zero t ht (n + 1) (Nat.succ_pos n) le_rfl
  have hq' : Phi a t (q.entries t) = 0 := q.phi_zero t ht' (n + 1) (Nat.succ_pos n) le_rfl
  have hprev (i : Fin n) : Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t (takePrefix b i.isLt) = 0 := by
    rw [show takePrefix b i.isLt = takePrefix (p.entries t) (Nat.succ_le_succ i.isLt.le) from
      takePrefix_takePrefix _ (Nat.le_succ n) i.isLt]
    exact p.phi_zero t ht (i.val + 1) (Nat.succ_pos _) _
  have hs := (strictMonoOn_phi_snoc ha ha' b t hprev).injOn
  apply hs
  · change OrderedDeformation a (Fin.snoc b (p.entries t (Fin.last n)))
    rw [hp]
    exact p.ordered t ht
  · change OrderedDeformation a (Fin.snoc b (q.entries t (Fin.last n)))
    rw [hq]
    exact q.ordered t ht'
  · change Phi a t (Fin.snoc b (p.entries t (Fin.last n))) = Phi a t (Fin.snoc b (q.entries t (Fin.last n)))
    rw [hp, hq, hp', hq']

theorem last_displacement_eq {n : ℕ} {a : Coordinates (n + 1)} {T U : ℝ} (p : Path a T) (q : Path a U)
    (ha : Calibrated a) (ha' : StrictlySorted a) {t : ℝ} (ht : t ∈ Ioc 0 T) (ht' : t ∈ Ioc 0 U)
    (hc : takePrefix (p.displacement t) (Nat.le_succ n) = takePrefix (q.displacement t) (Nat.le_succ n)) :
    p.displacement t (Fin.last n) = q.displacement t (Fin.last n) := by
  have h := p.last_entry_eq q ha ha' ht ht' hc
  apply mul_left_cancel₀ ht.1.ne'
  exact add_left_cancel h

/-- Pick the unique value of the last row at each positive time. The
initial solution supplies an extension through zero. -/
theorem compatible_family {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    (q : Path (takePrefix a (Nat.le_succ n)) 1) {T U₀ : ℝ} (hT : 0 < T) (p₀ : Path a U₀)
    (hp₀ : ∀ t, takePrefix (p₀.displacement t) (Nat.le_succ n) = q.displacement t)
    (hex : ∀ t ∈ Ioo (0 : ℝ) T, ∃ U, t < U ∧ ∃ p : Path a U,
      ∀ t, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t) :
    ∃ z : ℝ → ℝ, ∀ r ∈ Ioo (0 : ℝ) T, ∃ p : Path a r,
      p.displacement = fun t => Fin.snoc (q.displacement t) (z t) := by
  classical
  let U (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : ℝ := (hex t ht).choose
  have hU (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      t < U t ht ∧ ∃ p : Path a (U t ht),
        ∀ s, takePrefix (p.displacement s) (Nat.le_succ n) = q.displacement s :=
    (hex t ht).choose_spec
  let P (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : Path a (U t ht) := ((hU t ht).2).choose
  have hP (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (s : ℝ) :
      takePrefix ((P t ht).displacement s) (Nat.le_succ n) = q.displacement s :=
    ((hU t ht).2).choose_spec s
  let z (t : ℝ) := if ht : t ∈ Ioo (0 : ℝ) T then (P t ht).displacement t (Fin.last n)
    else p₀.displacement t (Fin.last n)
  let f (t : ℝ) : Coordinates (n + 1) := Fin.snoc (q.displacement t) (z t)
  have hmatch {V : ℝ} (p : Path a V)
      (hp : ∀ t, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t)
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (htV : t ≤ V) : f t = p.displacement t := by
    have he := (P t ht).last_displacement_eq p ha ha' ⟨ht.1, (hU t ht).1.le⟩ ⟨ht.1, htV⟩
      ((hP t ht t).trans (hp t).symm)
    change @Fin.snoc n (fun _ => ℝ) (q.displacement t) (z t) = _
    unfold z
    rw [dite_eq_left ht, he, ← hp t, snoc_takePrefix_last]
  have hmatch₀ : f =ᶠ[𝓝 (0 : ℝ)] p₀.displacement := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t < min T U₀ := Iio_mem_nhds (lt_min hT p₀.time_pos)
    filter_upwards [hnear] with t ht
    by_cases hpos : 0 < t
    · exact hmatch p₀ hp₀ ⟨hpos, ht.trans_le (min_le_left _ _)⟩ (ht.le.trans (min_le_right _ _))
    · have hnot : t ∉ Ioo (0 : ℝ) T := fun ht' => hpos ht'.1
      change @Fin.snoc n (fun _ => ℝ) (q.displacement t) (z t) = _
      unfold z
      rw [dite_eq_right hnot, ← hp₀ t, snoc_takePrefix_last]
  refine ⟨z, fun r hr => ?_⟩
  let p : Path a r :=
    { displacement := f
      time_pos := hr.1
      time_le_one := ((hU r hr).1.le).trans (P r hr).time_le_one
      smooth := by
        intro t ht
        rcases ht.1.eq_or_lt with he | hpos
        · rw [← he]
          exact (p₀.smooth 0 ⟨le_rfl, p₀.time_pos.le⟩).congr_of_eventuallyEq hmatch₀
        · have htT : t ∈ Ioo (0 : ℝ) T := ⟨hpos, ht.2.trans_lt hr.2⟩
          have hnear : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) (min T (U t htT)) :=
            Ioo_mem_nhds hpos (lt_min htT.2 (hU t htT).1)
          have he : f =ᶠ[𝓝 t] (P t htT).displacement := hnear.mono fun s hs =>
            hmatch (P t htT) (hP t htT) ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
              (hs.2.le.trans (min_le_right _ _))
          exact ((P t htT).smooth t ⟨ht.1, (hU t htT).1.le⟩).congr_of_eventuallyEq he
      initial := by
        intro j hj
        rw [hmatch₀.eq_of_nhds]
        exact p₀.initial j hj
      ordered := by
        intro t ht
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_lt hr.2⟩
        rw [hmatch (P t htT) (hP t htT) htT (hU t htT).1.le]
        exact (P t htT).ordered t ⟨ht.1, (hU t htT).1.le⟩
      phi_zero := by
        intro t ht j hj hjn
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_lt hr.2⟩
        rw [hmatch (P t htT) (hP t htT) htT (hU t htT).1.le]
        exact (P t htT).phi_zero t ⟨ht.1, (hU t htT).1.le⟩ j hj hjn }
  exact ⟨p, rfl⟩

theorem all_loss_bounds_of_completed_prefix {n : ℕ} {a : Coordinates (n + 1)} {T : ℝ}
    (r : OrdinaryRows (n + 1)) (hs : r.scale = rowScale a) (ha : Calibrated a) (ha' : StrictlySorted a)
    (hn : 1 ≤ n) (p : Path a T) (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hcompat : ∀ t ∈ Icc (0 : ℝ) T, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) :
    ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ t ∈ Icc (0 : ℝ) T, 0 < p.loss j t ∧ p.loss j t < beta t := by
  intro j hj hjn t ht
  rcases lt_or_eq_of_le hjn with hjn | rfl
  · have hj' := Nat.le_of_lt_succ hjn
    rw [p.prefix_loss_eqOn (Nat.le_succ n) q hj' p.time_le_one hcompat ht]
    exact hbound j hj hj' t ⟨ht.1, ht.2.trans p.time_le_one⟩
  · exact loss_bounds_of_completed_prefix r hs ha ha' hn p q hcompat hbound hshift t ht

/-- The order margins persist at the limit of compatible initial paths. -/
theorem ordered_limit {n : ℕ} {a : Coordinates (n + 1)} (r : OrdinaryRows (n + 1))
    (hs : r.scale = rowScale a) (ha : Calibrated a) (ha' : StrictlySorted a) (ha0 : a 0 = 1) (hn : 1 ≤ n)
    (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1)
    {T : ℝ} (hT : T ∈ Ioc 0 1) (z : ℝ → ℝ)
    (hbefore : ∀ r ∈ Ioo 0 T, ∃ p : Path a r, p.displacement = fun t => Fin.snoc (q.displacement t) (z t)) :
    ∃ c : ℝ, Tendsto (fun t => a (Fin.last n) + t * z t) (𝓝[<] T) (𝓝 c) ∧
      OrderedDeformation a (Fin.snoc (q.entries T) c) := by
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.succ = Fin.last n := by
    apply Fin.ext
    change n - 1 + 1 = n
    omega
  have hlast : i.val = n - 1 := rfl
  let r₀ := r.restrict (Nat.le_succ n) hn
  have hs₀ (j : ℕ) (hj : j ≤ n) : r₀.scale j = rowScale (takePrefix a (Nat.le_succ n)) j := by
    change r.scale j = _
    rw [hs, rowScale_takePrefix a (Nat.le_succ n) hj]
  have hq (j : Fin n) (t : ℝ) (ht : t ∈ Icc 0 1) :
      incrementBound t < q.velocity (j.val + 1) t - q.velocity j.val t :=
    q.entry_velocity_gt r₀ hs₀ (ha.takePrefix _) (ha'.takePrefix _) hbound j ht
  let e (t : ℝ) := a (Fin.last n) + t * z t
  let M := ((rowScale a (n + 1))^2 + 2 * rowScale a (n + 1) + rowOffset a (n + 1)) / 2
  have hData (t : ℝ) (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ e t ∧ incrementBound t < deriv e t ∧
      t * gamma < e t - a (Fin.last n) ∧ gamma < e t - q.entries t i ∧ e t ≤ M := by
    let u := (t + T) / 2
    have htu : t < u := by dsimp [u]; linarith [ht.2]
    have huT : u < T := by dsimp [u]; linarith [ht.2]
    obtain ⟨p, hdisp⟩ := hbefore u ⟨ht.1.trans htu, huT⟩
    have hc (s : ℝ) (_ : s ∈ Icc 0 u) : takePrefix (p.displacement s) (Nat.le_succ n) = q.displacement s := by
      rw [hdisp]
      exact takePrefix_snoc (q.displacement s) (z s) le_rfl
    have hAll := all_loss_bounds_of_completed_prefix r hs ha ha' hn p q hc hbound hshift
    have hvel (i : Fin (n + 1)) (s : ℝ) (ht : s ∈ Icc 0 u) :
        incrementBound s < p.velocity (i.val + 1) s - p.velocity i.val s :=
      p.entry_velocity_gt r (fun j _ => congrFun hs j) ha ha' hAll i ht
    have ht' : t ∈ Icc 0 u := ⟨ht.1.le, htu.le⟩
    have he : (fun s => p.entries s (Fin.last n)) = e := by
      funext s
      rw [entries, hdisp]
      change a (Fin.last n) + s * (@Fin.snoc n (fun _ => ℝ) (q.displacement s) (z s)) (Fin.last n) = e s
      rw [Fin.snoc_last]
    have he' : p.entries t (Fin.last n) = e t := congrFun he t
    have hd := p.hasDerivAt_entry (Fin.last n) ht'
    rw [he] at hd
    refine ⟨hd.differentiableAt, by rw [hd.deriv]; exact hvel _ _ ht', ?_, ?_, ?_⟩
    · rw [← he']
      exact p.entry_growth hvel _ ⟨ht.1, htu.le⟩
    · rw [← he', ← hi]
      exact p.entry_separation q ha0 hshift hvel hq i ht'
    · have hb : StrictlySorted (p.entries t) := p.strictlySorted_entries ha' ht'
      have hsum : p.entries t (Fin.last n) ≤ p.position (n + 1) t := by
        rw [position, partialSum_top]
        exact Finset.single_le_sum (fun j _ => (hb.1 j).le) (Finset.mem_univ (Fin.last n))
      rw [← he']
      apply hsum.trans
      have hi := rowIntegratedOffset_nonneg ht.1.le fun s hs =>
        (hAll (n + 1) (Nat.succ_pos n) le_rfl s ⟨hs.1, hs.2.trans htu.le⟩).1.le
      have hEq := p.position_eq_loss ha.1 le_rfl ht'
      have hs0 : 0 ≤ rowScale a (n + 1) := Real.sqrt_nonneg _
      have hd0 : 0 ≤ rowOffset a (n + 1) := by
        have heq : r.d (n + 1) = rowOffset a (n + 1) := by rw [OrdinaryRows.d, hs, rowOffset]
        rw [← heq]
        exact (r.d_pos (Nat.succ_pos n) le_rfl).le
      have ht₁ : t ≤ 1 := htu.le.trans p.time_le_one
      have hm₁ := mul_le_mul_of_nonneg_right ht₁ hs0
      have hm₂ := mul_le_mul_of_nonneg_right ((sq_le_sq₀ ht.1.le zero_le_one).2 ht₁) hd0
      dsimp [M]
      nlinarith only [hi, hEq, hm₁, hm₂]
  let f (t : ℝ) := e t + t
  have hHas (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt f (deriv e t + 1) t :=
    ((hData t ht).1.hasDerivAt.add (hasDerivAt_id t))
  have hMono : StrictMonoOn f (Ioo 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 T) (fun t ht => (hHas t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hHas t ht').deriv]
    have ht1 : t ∈ Icc 0 1 := ⟨ht'.1.le, ht'.2.le.trans hT.2⟩
    have hB := (mul_le_mul_of_nonneg_left (beta_bounds ht1).2 ht1.1).trans
      (mul_le_mul_of_nonneg_right ht1.2 (by norm_num : (0 : ℝ) ≤ 2))
    have h := (hData t ht').2.1
    unfold incrementBound at h
    linarith only [h, hB]
  have hBdd : BddAbove (f '' Ioo 0 T) := by
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact add_le_add (hData t ht).2.2.2.2 (ht.2.le.trans hT.2)
  let c := sSup (f '' Ioo 0 T) - T
  have hf := MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hT.1) hMono.monotoneOn hBdd
  have htlim : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto e (𝓝[<] T) (𝓝 c) :=
    (hf.sub htlim).congr' (Eventually.of_forall fun t => add_sub_cancel_right (e t) t)
  have hLeft : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hT.1
  have hγ : 0 < gamma := by linarith only [gamma_gt]
  have hca : a (Fin.last n) < c := by
    have he := le_of_tendsto_of_tendsto (htlim.mul_const gamma) (hlim.sub_const (a (Fin.last n)))
      (hLeft.mono fun t ht => (hData t ht).2.2.1.le)
    linarith only [he, mul_pos hT.1 hγ]
  have hcq : q.entries T i < c := by
    have hqcont : ContinuousAt (fun t => q.entries t i) T :=
      (continuous_apply i).continuousAt.comp (q.contDiffAt_entries (Ioc_subset_Icc_self hT)).continuousAt
    have hqLim : Tendsto (fun t => q.entries t i) (𝓝[<] T) (𝓝 (q.entries T i)) :=
      hqcont.tendsto.mono_left nhdsWithin_le_nhds
    have he := le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.sub hqLim)
      (hLeft.mono fun t ht => (hData t ht).2.2.2.1.le)
    linarith only [he, hγ]
  refine ⟨c, hlim, orderedDeformation_snoc_of (ha'.1 _).le (q.ordered T hT) hca ?_⟩
  intro j
  have hj : j ≤ i := by
    change j.val ≤ i.val
    rw [hlast]
    omega
  exact (((q.ordered T hT).1.2).monotone hj).trans_lt hcq

theorem extend_to_one {n : ℕ} {a : Coordinates (n + 1)} (r : OrdinaryRows (n + 1))
    (hs : r.scale = rowScale a) (ha : Calibrated a) (ha' : StrictlySorted a) (ha0 : a 0 = 1) (hn : 1 ≤ n)
    (q : Path (takePrefix a (Nat.le_succ n)) 1)
    (hbound : ∀ j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, 0 < q.loss j t ∧ q.loss j t < beta t)
    (hshift : ∀ j, 1 ≤ j → j ≤ n → q.position j 1 = partialSum a (j + 1) - 1) :
    ∃ p : Path a 1, ∀ t, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t := by
  let S : Set ℝ := {u | ∃ p : Path a u, ∀ t, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t}
  obtain ⟨U₀, _, p₀, hp₀⟩ := q.start_next ha ha'
  have h₀ : U₀ ∈ S := ⟨p₀, hp₀⟩
  have hS : S.Nonempty := ⟨U₀, h₀⟩
  have hUp : 1 ∈ upperBounds S := by
    rintro u ⟨p, hp⟩
    exact p.time_le_one
  have hBdd : BddAbove S := ⟨1, hUp⟩
  let T := sSup S
  have hT : T ∈ Ioc (0 : ℝ) 1 := ⟨p₀.time_pos.trans_le (le_csSup hBdd h₀), csSup_le hS hUp⟩
  have hex (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      ∃ U, t < U ∧ ∃ p : Path a U, ∀ t, takePrefix (p.displacement t) (Nat.le_succ n) = q.displacement t := by
    obtain ⟨U, hU, htU⟩ := exists_lt_of_lt_csSup hS ht.2
    exact ⟨U, htU, hU⟩
  obtain ⟨z, hz⟩ := compatible_family ha ha' q hT.1 p₀ hp₀ hex
  obtain ⟨c, hlim, hord⟩ := ordered_limit r hs ha ha' ha0 hn q hbound hshift hT z hz
  obtain ⟨U, hTU, hlt, p, hp, _⟩ := continue_at ha ha' q hT z hz hlim hord
  have hUS : U ∈ S := ⟨p, hp⟩
  have hUT : U ≤ T := le_csSup hBdd hUS
  have hT1 : T = 1 := le_antisymm hT.2 (le_of_not_gt fun ht => (not_lt_of_ge hUT) (hlt ht))
  have hU1 : U = 1 := (le_antisymm hUT hTU).trans hT1
  subst U
  exact ⟨p, hp⟩

end Path

end

end SJA
