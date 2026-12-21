module

public import SJA.Auction.Rent
public import SJA.Auction.CompactSelection
import SJA.Auction.TopFaces
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace SJA.Auction

noncomputable section

/-- The coordinate slope bounds in Rochet's characterization. -/
def CoordinateSlopes {m : ℕ} (u : Coordinates m → ℝ) : Prop :=
  ∀ x ∈ unitCube m, ∀ (i : Fin m) (t : ℝ), x i ≤ t → t ≤ 1 →
    0 ≤ u (Function.update x i t) - u x ∧ u (Function.update x i t) - u x ≤ t - x i

private theorem coordinateSlopes_abs_update {m : ℕ} {u : Coordinates m → ℝ}
    (hu : CoordinateSlopes u) {x : Coordinates m} (hx : x ∈ unitCube m)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |u (Function.update x i t) - u x| ≤ |t - x i| := by
  rcases le_total (x i) t with h | h
  · obtain ⟨h₀, h₁⟩ := hu x hx i t h ht.2
    rwa [abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.2 h)]
  · let y := Function.update x i t
    have hyv : y i = t := Function.update_self i t x
    obtain ⟨h₀, h₁⟩ := hu y (update_mem_unitCube hx i ht) i (x i) (hyv ▸ h) (hx.2 i)
    have hg : Function.update y i (x i) = x := by simp [y]
    rw [hg] at h₀ h₁
    rw [hyv] at h₁
    rw [abs_sub_comm (u y), abs_sub_comm t, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.2 h)]
    exact h₁

/-- The coordinate bounds imply Lipschitz continuity up to the boundary. -/
theorem CoordinateSlopes.lipschitzOn {m : ℕ} {u : Coordinates m → ℝ} (hu : CoordinateSlopes u) :
    LipschitzOnWith (m : ℝ≥0) u (unitCube m) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let z (S : Finset (Fin m)) (i : Fin m) := if i ∈ S then y i else x i
  have hz (S : Finset (Fin m)) : z S ∈ unitCube m := by
    constructor <;> intro i <;> unfold z <;> split
    · exact hy.1 i
    · exact hx.1 i
    · exact hy.2 i
    · exact hx.2 i
  have hS (S : Finset (Fin m)) : |u (z S) - u x| ≤ ∑ i ∈ S, |y i - x i| := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hi hS =>
      have hab : z (insert i S) = Function.update (z S) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [z]
        · simp [z, hj]
      have h := coordinateSlopes_abs_update hu (hz S) i ⟨hy.1 i, hy.2 i⟩
      rw [← hab, show z S i = x i by simp [z, hi]] at h
      calc
        |u (z (insert i S)) - u x| ≤ |u (z (insert i S)) - u (z S)| + |u (z S) - u x| :=
          abs_sub_le _ _ _
        _ ≤ |y i - x i| + ∑ j ∈ S, |y j - x j| := add_le_add h hS
        _ = _ := (Finset.sum_insert (f := fun j => |y j - x j|) hi).symm
  have hsum := hS Finset.univ
  have hzy : z Finset.univ = y := by funext i; simp [z]
  rw [hzy] at hsum
  rw [Real.dist_eq, abs_sub_comm, NNReal.coe_natCast]
  exact hsum.trans (by
    calc
      (∑ i : Fin m, |y i - x i|) ≤ ∑ _ : Fin m, dist x y := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_sub_comm, ← Real.dist_eq]
        exact dist_le_pi_dist x y i
      _ = _ := by simp [nsmul_eq_mul])

/-- A supporting allocation on the cube. -/
def SupportsRent {m : ℕ} (u : Coordinates m → ℝ) (x a : Coordinates m) : Prop :=
  a ∈ unitCube m ∧ ∀ y ∈ unitCube m, u x + allocationSlope a (y - x) ≤ u y

private theorem closed_support_graph {m : ℕ} {u : Coordinates m → ℝ}
    (hu : ContinuousOn u (unitCube m)) :
    IsClosed {xa : BuyerType m × BuyerType m | SupportsRent u xa.1.val xa.2.val} := by
  have hx : Continuous (fun xa : BuyerType m × BuyerType m => u xa.1.val) :=
    (continuousOn_iff_continuous_domRestrict.1 hu).comp continuous_fst
  have he : {xa : BuyerType m × BuyerType m | SupportsRent u xa.1.val xa.2.val} =
      ⋂ y : BuyerType m, {xa : BuyerType m × BuyerType m |
        u xa.1.val + (∑ i, (y.val i - xa.1.val i) * xa.2.val i) ≤ u y.val} := by
    ext xa
    simp only [SupportsRent, xa.2.property, true_and, mem_iInter, mem_ofPred_eq, allocationSlope_apply]
    exact ⟨fun h y => h y.val y.property, fun h y hy => h ⟨y, hy⟩⟩
  rw [he]
  apply isClosed_iInter
  intro y
  apply isClosed_le _ continuous_const
  refine hx.add (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_const.sub ((continuous_apply i).comp
    (continuous_subtypeVal.comp continuous_fst))).mul
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))

private theorem exists_support_interior {m : ℕ} {u : Coordinates m → ℝ}
    (hc : ConvexOn ℝ (unitCube m) u) (hs : CoordinateSlopes u)
    {x : Coordinates m} (hx : x ∈ interior (unitCube m)) :
    ∃ a, SupportsRent u x a := by
  let E := {p : Coordinates m × ℝ | p.1 ∈ unitCube m ∧ u p.1 ≤ p.2}
  have hE : Convex ℝ E := hc.convex_epigraph
  have hx₀ : x ∈ unitCube m := interior_subset hx
  have hn : (x, u x) ∉ interior E := by
    intro hi
    have ht : ContinuousAt (fun t : ℝ => (x, t)) (u x) :=
      continuousAt_const.prodMk continuousAt_id
    have hpre := ht.tendsto (mem_interior_iff_mem_nhds.1 hi)
    have hI : Ici (u x) ∈ 𝓝 (u x) := mem_of_superset hpre fun t ht => ht.2
    have h := mem_interior_iff_mem_nhds.2 hI
    simp only [interior_Ici, Set.mem_Ioi, lt_self_iff_false] at h
  have hint : (interior E).Nonempty := by
    obtain ⟨B, hB⟩ := (isCompact_unitCube m).bddAbove_image hs.lipschitzOn.continuousOn
    have hsub : interior (unitCube m) ×ˢ Ioi B ⊆ E :=
      fun ⟨y, t⟩ ⟨hy, ht⟩ => ⟨interior_subset hy, (hB ⟨y, interior_subset hy, rfl⟩).trans ht.le⟩
    exact ⟨(x, B + 1), interior_maximal hsub (isOpen_interior.prod isOpen_Ioi)
      ⟨hx, lt_add_one B⟩⟩
  obtain ⟨L, hLne, hL⟩ := geometric_hahn_banach_of_nonempty_interior_point hE hn hint
  let H := L.comp (ContinuousLinearMap.inl ℝ (Coordinates m) ℝ)
  let V := L (0, 1)
  have hsplit (y : Coordinates m) (t : ℝ) : L (y, t) = H y + t * V := by
    have h : (y, t) = (y, (0 : ℝ)) + t • ((0 : Coordinates m), (1 : ℝ)) := by simp
    rw [h, map_add, map_smul]
    rfl
  have hV : V < 0 := by
    have hle := hL (x, u x + 1) ⟨hx₀, le_add_of_nonneg_right zero_le_one⟩
    rw [hsplit, hsplit] at hle
    have hn : V ≤ 0 := by linarith
    refine lt_of_le_of_ne hn fun he => hLne ?_
    have hmax : IsLocalMax H x := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
      have h := hL (y, u y) ⟨hy, le_rfl⟩
      simpa only [hsplit, he, mul_zero, add_zero] using h
    have hz := hmax.hasFDerivAt_eq_zero H.hasFDerivAt
    apply ContinuousLinearMap.ext
    rintro ⟨y, t⟩
    rw [hsplit, he, hz]
    simp
  let A := (-V)⁻¹ • H
  let a (i : Fin m) := A (Pi.single i 1)
  have hA (z : Coordinates m) : A z = allocationSlope a z := by
    have hsum : (∑ i : Fin m, z i • Pi.single i (1 : ℝ)) = z := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
    rw [← hsum]
    conv_lhs => rw [map_sum]
    rw [allocationSlope_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, a, hsum, smul_eq_mul]
  have hsup (y : Coordinates m) (hy : y ∈ unitCube m) :
      u x + allocationSlope a (y - x) ≤ u y := by
    have h := hL (y, u y) ⟨hy, le_rfl⟩
    rw [hsplit, hsplit] at h
    rw [← hA]
    have he : A (y - x) = (H y - H x) / (-V) := by
      simp [A, div_eq_mul_inv, mul_comm]
    rw [he]
    apply (le_sub_iff_add_le').1
    apply (div_le_iff₀ (neg_pos.2 hV)).2
    nlinarith only [h]
  have hcoord (i : Fin m) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
    have he : interior (unitCube m) = Set.pi Set.univ (fun _ : Fin m => Set.Ioo (0 : ℝ) 1) := by
      unfold unitCube
      rw [← pi_univ_Icc, interior_pi_set (Set.toFinite _)]
      simp only [interior_Icc, Pi.zero_apply]
    rw [he] at hx
    exact hx i (Set.mem_univ i)
  have hupdate (i : Fin m) (t : ℝ) : allocationSlope a (Function.update x i t - x) = (t - x i) * a i := by
    rw [allocationSlope_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
  refine ⟨a, ⟨fun i => ?_, fun i => ?_⟩, hsup⟩
  · let y := Function.update x i 0
    have hy : y ∈ unitCube m := update_mem_unitCube hx₀ i ⟨le_rfl, zero_le_one⟩
    have hyi : y i = 0 := Function.update_self i 0 x
    have he : Function.update y i (x i) = x := by simp [y]
    have h := (hs y hy i (x i) (by rw [hyi]; exact (hcoord i).1.le) (hx₀.2 i)).1
    rw [he] at h
    have h₀ := hsup y hy
    change u x + allocationSlope a (Function.update x i 0 - x) ≤ u y at h₀
    rw [hupdate, zero_sub, neg_mul] at h₀
    have hmul : 0 ≤ x i * a i := by linarith
    exact nonneg_of_mul_nonneg_right hmul (hcoord i).1
  · have hy := update_mem_unitCube hx₀ i ⟨zero_le_one, le_rfl⟩
    have h := hsup _ hy
    rw [hupdate] at h
    have h' := (hs x hx₀ i 1 (hx₀.2 i) le_rfl).2
    have hmul : (1 - x i) * a i ≤ (1 - x i) * 1 := by linarith
    exact le_of_mul_le_mul_left hmul (sub_pos.2 (hcoord i).2)


/-- Supporting allocations exist on the whole cube, by compactness
of their graph and density of the interior. -/
theorem exists_support {m : ℕ} {u : Coordinates m → ℝ}
    (hc : ConvexOn ℝ (unitCube m) u) (hs : CoordinateSlopes u)
    (x : BuyerType m) : ∃ a : BuyerType m, SupportsRent u x.val a.val := by
  let G := {xa : BuyerType m × BuyerType m | SupportsRent u xa.1.val xa.2.val}
  let : CompactSpace (BuyerType m) := isCompact_iff_compactSpace.1 (isCompact_unitCube m)
  have hG : IsCompact G := (closed_support_graph hs.lipschitzOn.continuousOn).isCompact
  let S := (fun xa : BuyerType m × BuyerType m => xa.1.val) '' G
  have hclosed : IsClosed S :=
    (hG.image (continuous_subtypeVal.comp continuous_fst)).isClosed
  have hsub : interior (unitCube m) ⊆ S := by
    intro y hy
    obtain ⟨a, ha⟩ := exists_support_interior hc hs hy
    exact ⟨(⟨y, interior_subset hy⟩, ⟨a, ha.1⟩), ha, rfl⟩
  have hint : (interior (unitCube m)).Nonempty := by
    have hEq : unitCube m = Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
      (pi_univ_Icc _ _).symm
    rw [hEq, interior_pi_set (Set.toFinite _)]
    simp only [interior_Icc]
    exact ⟨fun _ => 1 / 2, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hfull : unitCube m ⊆ S := by
    have h := closure_minimal hsub hclosed
    rw [hc.1.closure_interior_eq_closure_of_nonempty_interior hint,
      (isCompact_unitCube m).isClosed.closure_eq] at h
    exact h
  obtain ⟨⟨y, a⟩, hya, hy⟩ := hfull x.property
  have he : y = x := Subtype.ext hy
  subst y
  exact ⟨a, hya⟩

private theorem measurable_support {m : ℕ} {u : Coordinates m → ℝ}
    (hc : ConvexOn ℝ (unitCube m) u) (hs : CoordinateSlopes u) :
    ∃ a : BuyerType m → BuyerType m, Measurable a ∧ ∀ x, SupportsRent u x.val (a x).val := by
  let G := {xa : BuyerType m × BuyerType m | SupportsRent u xa.1.val xa.2.val}
  let : CompactSpace (BuyerType m) := isCompact_iff_compactSpace.1 (isCompact_unitCube m)
  have hG : IsCompact G := (closed_support_graph hs.lipschitzOn.continuousOn).isCompact
  let f (a : BuyerType m) : ℝ := ∑ i, (a.val i) ^ 2
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtypeVal).pow 2
  obtain ⟨A, hA, hG'⟩ := exists_measurable_compact_minimizer hG hf (exists_support hc hs) (by
    intro x y z hy hz hmin hle
    change SupportsRent u x.val y.val at hy
    change SupportsRent u x.val z.val at hz
    by_contra! hne
    have hmid : (1 / 2 : ℝ) • y.val + (1 / 2 : ℝ) • z.val ∈ unitCube m :=
      hc.1 y.property z.property (by norm_num) (by norm_num) (by norm_num)
    let w : BuyerType m := ⟨(1 / 2 : ℝ) • y.val + (1 / 2 : ℝ) • z.val, hmid⟩
    have hSupport : SupportsRent u x.val w.val := by
      refine ⟨hmid, fun t ht => ?_⟩
      have h₁ := hy.2 t ht
      have h₂ := hz.2 t ht
      rw [allocationSlope_apply] at h₁ h₂ ⊢
      simp only [Pi.sub_apply] at h₁ h₂
      change u x.val + (∑ i, (t i - x.val i) * ((1 / 2 : ℝ) * y.val i + (1 / 2 : ℝ) * z.val i)) ≤ u t
      simp only [mul_add, mul_left_comm (t _ - x.val _), Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hbound := hmin w hSupport
    have hcoord : ∃ i, z.val i ≠ y.val i := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    obtain ⟨i, hi⟩ := hcoord
    have hlt : f w < (f y + f z) / 2 := by
      unfold f
      rw [div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro j _
        change ((1 / 2 : ℝ) * y.val j + (1 / 2 : ℝ) * z.val j) ^ 2 ≤
          y.val j ^ 2 * 2⁻¹ + z.val j ^ 2 * 2⁻¹
        nlinarith [sq_nonneg (y.val j - z.val j)]
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        change ((1 / 2 : ℝ) * y.val i + (1 / 2 : ℝ) * z.val i) ^ 2 <
          y.val i ^ 2 * 2⁻¹ + z.val i ^ 2 * 2⁻¹
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hi.symm)]
    linarith)
  exact ⟨A, hA, fun x => (hG' x).1⟩

/-- The exact rent characterization (Lemma `lem:sja-rochet`).
The full-gradient and payment assertions are given by
`Mechanism.ae_gradient_and_payment`. -/
theorem implementable_rent_iff {m : ℕ} (u : Coordinates m → ℝ) :
    (∃ M : Mechanism m, M.Truthful ∧ M.IndividuallyRational ∧ ∀ x : BuyerType m, M.utility x = u x.val) ↔
      (∀ x ∈ unitCube m, 0 ≤ u x) ∧ ConvexOn ℝ (unitCube m) u ∧ CoordinateSlopes u := by
  constructor
  · rintro ⟨M, ht, hi, he⟩
    have hU (x : Coordinates m) (hx : x ∈ unitCube m) :
        extendFromCube M.utility x = u x :=
      (extendFromCube_apply M.utility ⟨x, hx⟩).trans (he ⟨x, hx⟩)
    refine ⟨fun x hx => (he ⟨x, hx⟩) ▸ hi ⟨x, hx⟩, (M.convexOn_utility ht).congr hU, ?_⟩
    intro x hx i t hxt ht₁
    have hy := update_mem_unitCube hx i ⟨(hx.1 i).trans hxt, ht₁⟩
    have heq : x i + (t - x i) = t := by ring
    have h := M.utility_coordinate_slope ht (⟨x, hx⟩ : BuyerType m) i
      (sub_nonneg.2 hxt) (by rwa [heq])
    change 0 ≤ M.utility ⟨Function.update x i (x i + (t - x i)), _⟩ - M.utility ⟨x, hx⟩ ∧ _ at h
    simpa only [he, heq] using h
  · rintro ⟨hIR, hC, hs⟩
    obtain ⟨a, ha, hsupport⟩ := measurable_support hC hs
    let M : Mechanism m :=
      { allocation := fun x => (a x).val
        payment := fun x => (∑ i, x.val i * (a x).val i) - u x.val
        allocation_mem := fun x => (a x).property
        measurable_allocation := measurable_subtypeVal.comp ha
        measurable_payment := by
          refine (Finset.measurable_fun_sum _ fun i _ => ?_).sub
            (continuousOn_iff_continuous_domRestrict.1 hs.lipschitzOn.continuousOn).measurable
          exact (measurable_pi_apply i).comp measurable_subtypeVal |>.mul
            ((measurable_pi_apply i).comp (measurable_subtypeVal.comp ha)) }
    have he (x : BuyerType m) : M.utility x = u x.val := by
      simp [M, Mechanism.utility, Mechanism.reportUtility]
    refine ⟨M, fun x y => ?_, fun x => (he x).symm ▸ hIR x.val x.property, he⟩
    rw [he x]
    have h := (hsupport y).2 x.val x.property
    rw [allocationSlope_apply] at h
    unfold Mechanism.reportUtility
    dsimp only [M]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h
    linarith

end

end SJA.Auction
