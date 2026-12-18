module

public import SJA.LinePrices
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction Interval NNReal Topology

namespace SJA

noncomputable section

/-- The averaging operator for the line charges of a fixed list. -/
def chargeStep {n : ℕ} (a : Coordinates (n + 1)) (τ : ℝ)
    (G : Coordinates (n + 1) → ℝ) (x : Coordinates (n + 1)) : ℝ :=
  (∑ i, max (G x) (linePrice a G τ i (dropCoordinate i x))) / ((n + 1 : ℕ) + τ)

private theorem linePrice_along_body {n : ℕ} {a : Coordinates (n + 1)} {G : Coordinates (n + 1) → ℝ}
    {B τ : ℝ} (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hc : ContinuousOn G (K a)) (hB : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B)
    (hm : MonotoneOn G (K a)) (hv : ConvexOn ℝ (K a) G) (i : Fin (n + 1)) :
    ContinuousOn (linePrice a G τ i ∘ dropCoordinate i) (K a) ∧
      MonotoneOn (linePrice a G τ i ∘ dropCoordinate i) (K a) ∧
      ConvexOn ℝ (K a) (linePrice a G τ i ∘ dropCoordinate i) := by
  have hp : MapsTo (dropCoordinate i) (K a) (dropCoordinate i '' K a) :=
    fun _ hx => mem_image_of_mem _ hx
  refine ⟨(continuousOn_linePrice i ha ha₀ hτ hc hB).comp (continuous_dropCoordinate i).continuousOn hp,
    ?_, ⟨hv.1, ?_⟩⟩
  · exact fun x hx y hy hxy => monotoneOn_linePrice i ha ha₀ hτ hc hB hm (hp hx) (hp hy)
      (fun j => hxy (i.succAbove j))
  · intro x hx y hy u v hu hv' huv
    exact (convexOn_linePrice i ha ha₀ hτ hc hB hv).2 (hp hx) (hp hy) hu hv' huv

theorem chargeStep_preserves {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    {G : Coordinates (n + 1) → ℝ} (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hc : ContinuousOn G (K a))
    (hB : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ (n + 1 : ℕ) / a 0)
    (hm : MonotoneOn G (K a)) (hv : ConvexOn ℝ (K a) G) :
    ContinuousOn (chargeStep a τ G) (K a) ∧
      (∀ x ∈ K a, 0 ≤ chargeStep a τ G x ∧ chargeStep a τ G x ≤ (n + 1 : ℕ) / a 0) ∧
      MonotoneOn (chargeStep a τ G) (K a) ∧ ConvexOn ℝ (K a) (chargeStep a τ G) := by
  let N : ℝ := (n + 1 : ℕ)
  let B := N / a 0
  let F (i : Fin (n + 1)) (x : Coordinates (n + 1)) :=
    max (G x) (linePrice a G τ i (dropCoordinate i x))
  have hN : 0 < N := by positivity
  have hden : 0 < N + τ := add_pos hN hτ
  have hF (i : Fin (n + 1)) := linePrice_along_body ha ha₀ hτ hc hB hm hv i
  refine ⟨?_, ?_, ?_, ⟨hv.1, ?_⟩⟩
  · apply ContinuousOn.div_const
    exact continuousOn_finsetSum _ fun i _ => hc.sup (hF i).1
  · intro x hx
    have hp (i : Fin (n + 1)) := linePrice_nonneg_le ha ha₀ hτ hc hB (mem_image_of_mem (dropCoordinate i) hx)
    change 0 ≤ (∑ i, F i x) / (N + τ) ∧ (∑ i, F i x) / (N + τ) ≤ B
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hB x hx).1.trans (le_max_left _ _)) hden.le,
      (div_le_iff₀ hden).2 ?_⟩
    calc
      (∑ i, F i x) ≤ ∑ _i : Fin (n + 1), (τ / a 0 + B) :=
        Finset.sum_le_sum fun i _ =>
          max_le ((hB x hx).2.trans (le_add_of_nonneg_left (div_nonneg hτ.le ha₀.le))) (hp i).2
      _ = B * (N + τ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change N * (τ / a 0 + N / a 0) = N / a 0 * (N + τ)
        ring
  · intro x hx y hy hxy
    apply div_le_div_of_nonneg_right _ hden.le
    exact Finset.sum_le_sum fun i _ => max_le_max (hm hx hy hxy) ((hF i).2.1 hx hy hxy)
  · intro x hx y hy u v hu hv' huv
    change (∑ i, F i (u • x + v • y)) / (N + τ) ≤
      u * ((∑ i, F i x) / (N + τ)) + v * ((∑ i, F i y) / (N + τ))
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hden.le
    apply Finset.sum_le_sum
    intro i _
    exact (hv.sup (hF i).2.2).2 hx hy hu hv' huv

theorem chargeStep_le_add_of_le_add {n : ℕ} {a : Coordinates (n + 1)} {τ B C : ℝ}
    {G H : Coordinates (n + 1) → ℝ} (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hcG : ContinuousOn G (K a)) (hcH : ContinuousOn H (K a))
    (hG : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B) (hH : ∀ x ∈ K a, 0 ≤ H x ∧ H x ≤ B)
    (hGH : ∀ x ∈ K a, G x ≤ H x + C) {x : Coordinates (n + 1)} (hx : x ∈ K a) :
    chargeStep a τ G x ≤ chargeStep a τ H x + ((n + 1 : ℕ) / ((n + 1 : ℕ) + τ)) * C := by
  let N : ℝ := (n + 1 : ℕ)
  have hN : 0 < N := by positivity
  have hden : 0 < N + τ := add_pos hN hτ
  unfold chargeStep
  rw [div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hden.le
  calc
    _ ≤ ∑ i, (max (H x) (linePrice a H τ i (dropCoordinate i x)) + C) := by
      apply Finset.sum_le_sum
      intro i _
      have hp := linePrice_le_add_of_le_add ha ha₀ hτ (mem_image_of_mem (dropCoordinate i) hx) hcG hcH hG hH hGH
      exact max_le ((hGH x hx).trans (add_le_add (le_max_left _ _) le_rfl))
        (hp.trans (add_le_add (le_max_right _ _) le_rfl))
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

private def profileExtend {n : ℕ} {a : Coordinates n} (G : K a →ᵇ ℝ) (x : Coordinates n) : ℝ := by
  classical
  exact if hx : x ∈ K a then G ⟨x, hx⟩ else 0

private theorem profileExtend_apply {n : ℕ} {a : Coordinates n} (G : K a →ᵇ ℝ)
    {x : Coordinates n} (hx : x ∈ K a) : profileExtend G x = G ⟨x, hx⟩ := by
  simp [profileExtend, hx]

private theorem continuousOn_profileExtend {n : ℕ} {a : Coordinates n} (G : K a →ᵇ ℝ) :
    ContinuousOn (profileExtend G) (K a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : K a => profileExtend G x.val)
  simpa only [profileExtend_apply G (Subtype.property _)] using G.continuous

private def admissibleProfiles {n : ℕ} (a : Coordinates (n + 1)) : Set (K a →ᵇ ℝ) :=
  {G | (∀ x : K a, 0 ≤ G x ∧ G x ≤ (n + 1 : ℕ) / a 0) ∧
    (∀ x y : K a, ∀ _ : x.val ≤ y.val, G x ≤ G y) ∧
    ∀ (x y : K a) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1),
      G ⟨u • x.val + v • y.val, convex_K a x.property y.property hu hv huv⟩ ≤ u * G x + v * G y}

private theorem isClosed_admissibleProfiles {n : ℕ} (a : Coordinates (n + 1)) :
    IsClosed (admissibleProfiles a) := by
  unfold admissibleProfiles
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun x => ?_).inter ((isClosed_iInter fun x => ?_).inter (isClosed_iInter fun x => ?_))
  · exact (isClosed_le continuous_const (continuous_eval_const x)).inter
      (isClosed_le (continuous_eval_const x) continuous_const)
  · exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  · refine isClosed_iInter fun y => isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_iInter fun hu => isClosed_iInter fun hv => isClosed_iInter fun huv => ?_
    exact isClosed_le (continuous_eval_const
      (⟨u • x.val + v • y.val, convex_K a x.property y.property hu hv huv⟩ : K a))
      ((continuous_const.mul (continuous_eval_const x)).add (continuous_const.mul (continuous_eval_const y)))

private theorem profileExtend_properties {n : ℕ} {a : Coordinates (n + 1)} {G : K a →ᵇ ℝ}
    (hG : G ∈ admissibleProfiles a) :
    (∀ x ∈ K a, 0 ≤ profileExtend G x ∧ profileExtend G x ≤ (n + 1 : ℕ) / a 0) ∧
      MonotoneOn (profileExtend G) (K a) ∧ ConvexOn ℝ (K a) (profileExtend G) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, ⟨convex_K a, ?_⟩⟩
  · rw [profileExtend_apply G hx]
    exact hG.1 ⟨x, hx⟩
  · rw [profileExtend_apply G hx, profileExtend_apply G hy]
    exact hG.2.1 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · intro x hx y hy u v hu hv huv
    rw [profileExtend_apply G (convex_K a hx hy hu hv huv), profileExtend_apply G hx, profileExtend_apply G hy]
    exact hG.2.2 ⟨x, hx⟩ ⟨y, hy⟩ u v hu hv huv

private theorem exists_chargeStep_fixed {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ) :
    ∃ G : Coordinates (n + 1) → ℝ, ContinuousOn G (K a) ∧
      (∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ (n + 1 : ℕ) / a 0) ∧ MonotoneOn G (K a) ∧
      ConvexOn ℝ (K a) G ∧ ∀ x ∈ K a, chargeStep a τ G x = G x := by
  let P := admissibleProfiles a
  let : CompactSpace (K a) := isCompact_iff_compactSpace.1 (isCompact_K a)
  let : IsClosed P := isClosed_admissibleProfiles a
  let : Nonempty P := ⟨⟨0, by
    refine ⟨fun _ => ⟨le_rfl, ?_⟩, fun _ _ _ => le_rfl, fun _ _ _ _ _ _ _ => ?_⟩
    · change 0 ≤ (n + 1 : ℕ) / a 0
      positivity
    · change (0 : ℝ) ≤ _ * 0 + _ * 0
      simp⟩⟩
  let S (G : P) : P := by
    have h := profileExtend_properties G.property
    have hS := chargeStep_preserves ha ha₀ hτ (continuousOn_profileExtend G.val) h.1 h.2.1 h.2.2
    let GS : K a →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => chargeStep a τ (profileExtend G.val) x.val,
        continuousOn_iff_continuous_domRestrict.1 hS.1⟩
    exact ⟨GS, ⟨fun x => hS.2.1 x.val x.property,
      fun x y hxy => hS.2.2.1 x.property y.property hxy,
      fun x y u v hu hv huv => hS.2.2.2.2 x.property y.property hu hv huv⟩⟩
  let N : ℝ := (n + 1 : ℕ)
  let c : ℝ≥0 := ⟨N / (N + τ), by positivity⟩
  have hc : ContractingWith c S := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (c : ℝ) < 1
      exact (div_lt_one (by positivity)).2 (lt_add_of_pos_right _ hτ)
    · intro G H
      change dist (S G).val (S H).val ≤ (c : ℝ) * dist G.val H.val
      apply (BoundedContinuousFunction.dist_le (by positivity)).2
      intro x
      have hDist (F J : P) (z : Coordinates (n + 1)) (hz : z ∈ K a) :
          profileExtend F.val z ≤ profileExtend J.val z + dist F.val J.val := by
        rw [profileExtend_apply F.val hz, profileExtend_apply J.val hz]
        apply sub_le_iff_le_add'.1
        have hd := BoundedContinuousFunction.dist_coe_le_dist (f := F.val) (g := J.val) ⟨z, hz⟩
        exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hd)
      change dist (chargeStep a τ (profileExtend G.val) x.val)
        (chargeStep a τ (profileExtend H.val) x.val) ≤ (c : ℝ) * dist G.val H.val
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> apply sub_le_iff_le_add'.2
      · exact chargeStep_le_add_of_le_add ha ha₀ hτ (continuousOn_profileExtend G.val)
          (continuousOn_profileExtend H.val) (profileExtend_properties G.property).1
          (profileExtend_properties H.property).1 (hDist G H) x.property
      · rw [dist_comm G.val H.val]
        exact chargeStep_le_add_of_le_add ha ha₀ hτ (continuousOn_profileExtend H.val)
          (continuousOn_profileExtend G.val) (profileExtend_properties H.property).1
          (profileExtend_properties G.property).1 (hDist H G) x.property
  let G := hc.fixedPoint S
  have hf : S G = G := hc.fixedPoint_isFixedPt
  have h := profileExtend_properties G.property
  refine ⟨profileExtend G.val, continuousOn_profileExtend G.val, h.1, h.2.1, h.2.2, fun x hx => ?_⟩
  have hv := congrArg (fun F : P => F.val ⟨x, hx⟩) hf
  rw [profileExtend_apply G.val hx]
  exact hv

/-- The fixed-list properties of the coordinate line charges used in the
volume comparison. Continuity is on the whole body. -/
structure LineCharges {n : ℕ} (a : Coordinates (n + 1)) (τ : ℝ) where
  G : Coordinates (n + 1) → ℝ
  charge : Fin (n + 1) → Coordinates (n + 1) → ℝ
  continuousOn_G : ContinuousOn G (K a)
  continuousOn_charge : ∀ i, ContinuousOn (charge i) (K a)
  bounds : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ (n + 1 : ℕ) / a 0
  monotoneOn_G : MonotoneOn G (K a)
  convexOn_G : ConvexOn ℝ (K a) G
  charge_nonneg : ∀ i, ∀ x ∈ K a, 0 ≤ charge i x
  charge_sum : ∀ x ∈ K a, ∑ i, charge i x = G x
  fibre_integral : ∀ i y, y ∈ dropCoordinate i '' K a →
    (∫ t in 0..fibreLength a y, charge i (fibrePoint i y t)) = 1
  ceiling : ∀ i, ∀ x ∈ K a, ∀ x' ∈ K a, dropCoordinate i x = dropCoordinate i x' →
    0 < charge i x → G x / (1 + τ) ≤ G x'

theorem exists_fixed_line_charges {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ) :
    ∃ C : LineCharges a τ, ∀ x ∈ K a, chargeStep a τ C.G x = C.G x := by
  obtain ⟨G, hc, hB, hmono, hconv, hfixed⟩ := exists_chargeStep_fixed ha ha₀ hτ
  let p (i : Fin (n + 1)) (x : Coordinates (n + 1)) := linePrice a G τ i (dropCoordinate i x)
  let ζ (i : Fin (n + 1)) (x : Coordinates (n + 1)) := max (p i x - G x) 0 / τ
  have hζ (i : Fin (n + 1)) (x : Coordinates (n + 1)) : 0 ≤ ζ i x :=
    div_nonneg (le_max_right _ _) hτ.le
  have hsum (x : Coordinates (n + 1)) (hx : x ∈ K a) : ∑ i, ζ i x = G x := by
    let N : ℝ := (n + 1 : ℕ)
    have hden : 0 < N + τ := by positivity
    have hstep := (div_eq_iff hden.ne').1 (hfixed x hx)
    change (∑ i, max (G x) (p i x)) = G x * (N + τ) at hstep
    have hM (i : Fin (n + 1)) : max (G x) (p i x) = G x + max (p i x - G x) 0 := by
      by_cases h : G x ≤ p i x
      · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (le_of_not_ge h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), add_zero]
    simp only [hM, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hstep
    change N * G x + (∑ i, max (p i x - G x) 0) = G x * (N + τ) at hstep
    simp only [ζ, ← Finset.sum_div]
    exact (div_eq_iff hτ.ne').2 (by linarith only [hstep])
  refine ⟨⟨G, ζ, hc, ?_, hB, hmono, hconv, fun i x _ => hζ i x, hsum, ?_, ?_⟩, hfixed⟩
  · intro i
    exact ((((linePrice_along_body ha ha₀ hτ hc hB hmono hconv i).1).sub hc).sup continuousOn_const).div_const τ
  · intro i y hy
    obtain ⟨r, _, hr, he, hm⟩ := exists_linePrice_minimizer ha ha₀ hτ hc hB hy
    have hc' := continuousOn_fibre_profile hc hy
    have hm' : MonotoneOn (fun t => G (fibrePoint i y t)) (Icc 0 (fibreLength a y)) := by
      intro s hs t ht hst
      apply hmono ((mem_K_insertNth_iff hy _).2 hs) ((mem_K_insertNth_iff hy _).2 ht)
      change ∀ j, fibrePoint i y s j ≤ fibrePoint i y t j
      rw [Fin.forall_iff_succAbove i]
      simpa only [fibrePoint, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
        And.intro hst (fun j : Fin n => (le_rfl : y j ≤ y j))
    have hm'' (s : ℝ) (hs : s ∈ Ioc 0 (fibreLength a y)) :
        (τ + (∫ t in 0..r, G (fibrePoint i y t))) / r ≤
          (τ + (∫ t in 0..s, G (fibrePoint i y t))) / s := by
      rw [← lineCost_eq_div _ _ _ _ hr.1, ← lineCost_eq_div _ _ _ _ hs.1, ← he]
      exact hm s hs
    simpa only [ζ, p, dropCoordinate_fibrePoint, he, lineCost_eq_div _ _ _ _ hr.1] using
      integral_line_charge_at_min_eq_one hr hτ hc' hm' hm''
  · intro i x _ x' hx' he hpos
    have hprice : G x < p i x := by
      by_contra! hle
      have hz : ζ i x = 0 := by
        dsimp only [ζ]
        rw [max_eq_right (sub_nonpos.mpr hle), zero_div]
      exact hpos.ne' hz
    have hle : ζ i x' ≤ G x' := by
      rw [← hsum x' hx']
      exact Finset.single_le_sum (fun j _ => hζ j x') (Finset.mem_univ i)
    have hζτ : τ * ζ i x' = max (p i x' - G x') 0 := by
      unfold ζ
      field_simp
    have hp : p i x' ≤ (1 + τ) * G x' := by
      have hmul := mul_le_mul_of_nonneg_left hle hτ.le
      rw [hζτ] at hmul
      linarith only [hmul, le_max_left (p i x' - G x') 0]
    have hEq : p i x = p i x' := congrArg (linePrice a G τ i) he
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [hprice, hp, hEq])

theorem line_charges {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ) : Nonempty (LineCharges a τ) := by
  obtain ⟨C, _⟩ := exists_fixed_line_charges ha ha₀ hτ
  exact ⟨C⟩

end

end SJA
