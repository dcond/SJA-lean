module

public import SJA.Auction.OutcomeUniqueness
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SJA.Auction.ImplementableRent
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SJA.Auction

noncomputable section

/-- A joint density with respect to Lebesgue measure on the type cube. -/
structure JointDensity {m : ℕ} (f : BuyerType m → ℝ) : Prop where
  integrable : Integrable f (typeMeasure m)
  nonnegative : 0 ≤ᵐ[typeMeasure m] f
  integral_one : ∫ x, f x ∂typeMeasure m = 1

/-- Expected payment under a joint density. -/
def Mechanism.weightedRevenue {m : ℕ} (M : Mechanism m) (f : BuyerType m → ℝ) : ℝ :=
  ∫ x, M.payment x * f x ∂typeMeasure m

def Mechanism.OptimalFor {m : ℕ} (M : Mechanism m) (f : BuyerType m → ℝ) : Prop :=
  M.Truthful ∧ M.IndividuallyRational ∧
    ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → N.weightedRevenue f ≤ M.weightedRevenue f

theorem jointDensity_one (m : ℕ) : JointDensity (fun _ : BuyerType m => 1) :=
  ⟨integrable_const _, Eventually.of_forall fun _ => zero_le_one, by simp⟩

@[simp] theorem Mechanism.weightedRevenue_one {m : ℕ} (M : Mechanism m) :
    M.weightedRevenue (fun _ => 1) = M.revenue := by simp [Mechanism.weightedRevenue, Mechanism.revenue]

private theorem integrable_weightedPayment {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (hi : M.IndividuallyRational) {f : BuyerType m → ℝ}
    (hf : Integrable f (typeMeasure m)) :
    Integrable (fun x => M.payment x * f x) (typeMeasure m) := by
  refine hf.bdd_mul (c := max (m : ℝ) (M.utility (zeroType m))) M.measurable_payment.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_right (m : ℝ) _)).trans (M.payment_bounds ht hi x).1,
    (M.payment_bounds ht hi x).2.trans (le_max_left _ _)⟩

/-- This is the paper's rent formula for (R_f), for any representative
mechanism implementing the rent. -/
theorem Mechanism.weightedRevenue_eq_gradient {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (f : BuyerType m → ℝ) :
    M.weightedRevenue f = ∫ x, (fderiv ℝ (extendFromCube M.utility) x.val x.val - M.utility x) *
      f x ∂typeMeasure m := by
  exact integral_congr_ae ((M.ae_gradient_and_payment ht).mono fun x hx => congrArg (· * f x) hx.2)

private def normalize {m : ℕ} (M : Mechanism m) : Mechanism m :=
  { M with
    payment := fun x => M.payment x + M.utility (zeroType m)
    measurable_payment := M.measurable_payment.add measurable_const }

private theorem normalize_report {m : ℕ} (M : Mechanism m) (x y : BuyerType m) :
    (normalize M).reportUtility x y = M.reportUtility x y - M.utility (zeroType m) := by
  simp only [normalize, Mechanism.reportUtility]
  ring

private theorem normalize_feasible {m : ℕ} {M : Mechanism m} (ht : M.Truthful) :
    (normalize M).Truthful ∧ (normalize M).IndividuallyRational ∧ (normalize M).utility (zeroType m) = 0 := by
  have hU (x : BuyerType m) : (normalize M).utility x = M.utility x - M.utility (zeroType m) :=
    normalize_report M x x
  refine ⟨fun x y => ?_, fun x => ?_, by rw [hU,sub_self]⟩
  · rw [normalize_report,hU]
    exact sub_le_sub_right (ht x y) _
  · rw [hU]
    exact (M.utility_difference_bounds_of_le ht (x := zeroType m) (y := x) x.property.1).1

private theorem normalize_weightedRevenue {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (hi : M.IndividuallyRational) {f : BuyerType m → ℝ} (hf : JointDensity f) :
    (normalize M).weightedRevenue f = M.weightedRevenue f + M.utility (zeroType m) := by
  unfold Mechanism.weightedRevenue
  simp only [normalize, add_mul]
  rw [integral_add (integrable_weightedPayment ht hi hf.integrable) (hf.integrable.const_mul _),
    integral_const_mul, hf.integral_one, mul_one]

theorem Mechanism.utility_zero_of_optimalFor {m : ℕ} {M : Mechanism m} {f : BuyerType m → ℝ}
    (hf : JointDensity f) (hM : M.OptimalFor f) : M.utility (zeroType m) = 0 := by
  have hn := normalize_feasible hM.1
  have h := hM.2.2 _ hn.1 hn.2.1
  rw [normalize_weightedRevenue hM.1 hM.2.1 hf] at h
  exact le_antisymm (by linarith only [h]) (hM.2.1 _)

private theorem payment_mem_Icc {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (hi : M.IndividuallyRational) (hz : M.utility (zeroType m) = 0) (x : BuyerType m) :
    M.payment x ∈ Icc (0 : ℝ) m := by
  simpa only [mem_Icc,hz,neg_zero] using M.payment_bounds ht hi x

private theorem utility_le_of_normalized {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (hz : M.utility (zeroType m) = 0) (x : BuyerType m) :
    M.utility x ≤ (m : ℝ) := by
  have h := (M.utility_difference_bounds_of_le ht (x := zeroType m) (y := x) x.property.1).2
  rw [hz, sub_zero] at h
  simp only [zeroType, Pi.zero_apply, sub_zero] at h
  exact h.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => x.property.2 i)

/-- The rent of a truthful mechanism considered in the uniform norm. -/
def Mechanism.rentFunction {m : ℕ} (M : Mechanism m) (ht : M.Truthful) :
    BoundedContinuousFunction (BuyerType m) ℝ :=
  letI : CompactSpace (BuyerType m) := isCompact_iff_compactSpace.1 (isCompact_unitCube m)
  BoundedContinuousFunction.mkOfCompact ⟨M.utility, (M.lipschitz_utility ht).continuous⟩

@[simp] theorem Mechanism.rentFunction_apply {m : ℕ} (M : Mechanism m) (ht : M.Truthful)
    (x : BuyerType m) : M.rentFunction ht x = M.utility x := rfl

private def normalizedRents (m : ℕ) : Set (BoundedContinuousFunction (BuyerType m) ℝ) :=
  {u | ∃ (M : Mechanism m), M.Truthful ∧ M.IndividuallyRational ∧ M.utility (zeroType m) = 0 ∧
    ∀ x, M.utility x = u x}

private theorem isCompact_normalizedRents (m : ℕ) : IsCompact (normalizedRents m) := by
  let _ : CompactSpace (BuyerType m) := isCompact_iff_compactSpace.1 (isCompact_unitCube m)
  let A := normalizedRents m
  have hclosed : IsClosed A := by
    apply isSeqClosed_iff_isClosed.1
    intro u U hu hU
    choose M ht hi hzero hM using hu
    let v := extendFromCube (U : BuyerType m → ℝ)
    let vₖ (k : ℕ) := extendFromCube (M k).utility
    have he (k : ℕ) (x : BuyerType m) : vₖ k x.val = u k x :=
      (extendFromCube_apply _ x).trans (hM k x)
    have hlim (x : Coordinates m) (hx : x ∈ unitCube m) :
        Tendsto (fun k => vₖ k x) atTop (𝓝 (v x)) := by
      let X : BuyerType m := ⟨x,hx⟩
      have h := (continuous_eval_const (F := BoundedContinuousFunction (BuyerType m) ℝ) X).continuousAt.tendsto.comp hU
      rw [show v x = U X from extendFromCube_apply _ X]
      simpa only [Function.comp_apply, ← he _ X] using
        (show Tendsto (fun k => u k X) atTop (𝓝 (U X)) from h)
    have hfeas (k : ℕ) := (implementable_rent_iff (vₖ k)).1
      ⟨M k, ht k, hi k, fun x => (extendFromCube_apply _ x).symm⟩
    have hv : (∀ x ∈ unitCube m, 0 ≤ v x) ∧ ConvexOn ℝ (unitCube m) v ∧ CoordinateSlopes v := by
      refine ⟨fun x hx => le_of_tendsto_of_tendsto tendsto_const_nhds (hlim x hx)
        (Eventually.of_forall fun k => (hfeas k).1 x hx), ⟨convex_Icc _ _, ?_⟩, ?_⟩
      · intro x hx y hy a b ha hb hab
        have hz : a • x+b • y ∈ unitCube m := (convex_Icc _ _) hx hy ha hb hab
        exact le_of_tendsto_of_tendsto (hlim _ hz)
          (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b))
          (Eventually.of_forall fun k => (hfeas k).2.1.2 hx hy ha hb hab)
      · intro x hx i t hxt ht1
        have hy := update_mem_unitCube hx i ⟨(hx.1 i).trans hxt,ht1⟩
        have h := (hlim _ hy).sub (hlim x hx)
        exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds h
          (Eventually.of_forall fun k => ((hfeas k).2.2 x hx i t hxt ht1).1),
          le_of_tendsto_of_tendsto h tendsto_const_nhds
          (Eventually.of_forall fun k => ((hfeas k).2.2 x hx i t hxt ht1).2)⟩
    obtain ⟨N,hNt,hNi,hN⟩ := (implementable_rent_iff v).2 hv
    have hN' (x : BuyerType m) : N.utility x = U x := (hN x).trans (extendFromCube_apply _ x)
    have hz := hlim (zeroType m).val (zeroType m).property
    have hconst : (fun k => vₖ k (zeroType m).val) = fun _ => (0 : ℝ) := by
      funext k
      rw [show vₖ k (zeroType m).val = (M k).utility (zeroType m) from extendFromCube_apply _ _, hzero]
    rw [hconst] at hz
    exact ⟨N,hNt,hNi,(hN (zeroType m)).trans (tendsto_nhds_unique hz tendsto_const_nhds),hN'⟩
  change IsCompact A
  rw [← hclosed.closure_eq]
  refine BoundedContinuousFunction.arzela_ascoli (Icc 0 (m:ℝ)) isCompact_Icc A ?_ ?_
  · rintro f x ⟨M,ht,hi,hz,hf⟩
    rw [← hf x]
    exact ⟨hi x,utility_le_of_normalized ht hz x⟩
  · intro x
    apply Metric.equicontinuousAt_iff.2
    intro ε hε
    refine ⟨ε/(m+1), div_pos hε (by positivity), ?_⟩
    rintro y hy ⟨u,M,ht,_,_,h⟩
    change dist (u x) (u y) < ε
    rw [← h x,← h y]
    have hLip := (M.lipschitz_utility ht).dist_le_mul x y
    rw [NNReal.coe_natCast,dist_comm x y] at hLip
    have hdist := (lt_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).1 hy
    linarith only [hLip,hdist,dist_nonneg (x := y) (y := x)]

private theorem rent_mem {m : ℕ} {M : Mechanism m} (ht : M.Truthful) (hi : M.IndividuallyRational)
    (hz : M.utility (zeroType m) = 0) : M.rentFunction ht ∈ normalizedRents m :=
  ⟨M,ht,hi,hz,fun _ => rfl⟩

private theorem exists_rent_subsequence {m : ℕ} (M : ℕ → Mechanism m)
    (ht : ∀ k, (M k).Truthful) (hi : ∀ k, (M k).IndividuallyRational)
    (hz : ∀ k, (M k).utility (zeroType m) = 0) :
    ∃ (N : Mechanism m) (hNt : N.Truthful) (φ : ℕ → ℕ),
      N.IndividuallyRational ∧ N.utility (zeroType m) = 0 ∧ StrictMono φ ∧
      Tendsto (fun k => (M (φ k)).rentFunction (ht (φ k))) atTop (𝓝 (N.rentFunction hNt)) := by
  obtain ⟨u,hu,φ,hφ,hl⟩ := (isCompact_normalizedRents m).tendsto_subseq
    (fun k => rent_mem (ht k) (hi k) (hz k))
  obtain ⟨N,hNt,hNi,hNz,hN⟩ := hu
  have he : u = N.rentFunction hNt := by ext x; exact (hN x).symm
  exact ⟨N,hNt,φ,hNi,hNz,hφ,he ▸ hl⟩

private theorem rent_values_tendsto {m : ℕ} {M : ℕ → Mechanism m} {N : Mechanism m}
    {ht : ∀ k, (M k).Truthful} {hNt : N.Truthful}
    (h : Tendsto (fun k => (M k).rentFunction (ht k)) atTop (𝓝 (N.rentFunction hNt))) (x : BuyerType m) :
    Tendsto (fun k => (M k).utility x) atTop (𝓝 (N.utility x)) := by
  exact (continuous_eval_const x).continuousAt.tendsto.comp h

theorem outcomes_ae_tendsto_of_rent_tendsto {m : ℕ} (M : ℕ → Mechanism m) (N : Mechanism m)
    (ht : ∀ k, (M k).Truthful) (hNt : N.Truthful)
    (hR : Tendsto (fun k => (M k).rentFunction (ht k)) atTop (𝓝 (N.rentFunction hNt))) :
    ∀ᵐ x ∂typeMeasure m,
      Tendsto (fun k => (M k).allocation x) atTop (𝓝 (N.allocation x)) ∧
      Tendsto (fun k => (M k).payment x) atTop (𝓝 (N.payment x)) := by
  classical
  filter_upwards [ae_type_mem_interior m, N.ae_gradient_and_payment hNt] with x hx hd
  have hA : Tendsto (fun k => (M k).allocation x) atTop (𝓝 (N.allocation x)) := by
    apply (isCompact_unitCube m).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k => (M k).allocation_mem x)
    intro a ha hc
    obtain ⟨φ,hφ,hlim⟩ := hc.tendsto_subseq
    let u := extendFromCube N.utility
    have hsupport (y : BuyerType m) :
        allocationSlope a (y.val - x.val) ≤ N.utility y - N.utility x := by
      have hr := ((rent_values_tendsto hR y).sub (rent_values_tendsto hR x)).comp hφ.tendsto_atTop
      have hlin : Continuous (fun b : Coordinates m => ∑ i, (y.val i - x.val i) * b i) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      have hrest := (hlin.tendsto a).comp hlim
      rw [allocationSlope_apply]
      exact le_of_tendsto_of_tendsto hrest hr
        (Eventually.of_forall fun k => ((M (φ k)).utility_difference_bounds (ht (φ k)) x y).1)
    let L := allocationSlope a
    have hmin : IsLocalMin (fun y => u y-L y) x.val := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
      change u x.val-L x.val ≤ u y-L y
      have h := hsupport ⟨y,hy⟩
      change L (y-x.val) ≤ N.utility ⟨y,hy⟩ - N.utility x at h
      rw [map_sub] at h
      rw [show u x.val = N.utility x from extendFromCube_apply _ x,
        show u y = N.utility ⟨y,hy⟩ from extendFromCube_apply N.utility ⟨y,hy⟩]
      linarith only [h]
    have hL := sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero (hd.1.sub L.hasFDerivAt))
    funext i
    have hval := congrArg (fun B : Coordinates m →L[ℝ] ℝ => B (Pi.single i 1)) hL
    change allocationSlope (N.allocation x) (Pi.single i 1) = allocationSlope a (Pi.single i 1) at hval
    simpa only [allocationSlope_single] using hval.symm
  refine ⟨hA, ?_⟩
  have hlin : Continuous (allocationSlope x.val) := (allocationSlope x.val).continuous
  have hp (L : Mechanism m) : L.payment x = allocationSlope x.val (L.allocation x) - L.utility x := by
    rw [allocationSlope_apply,Mechanism.utility,Mechanism.reportUtility]
    simp_rw [mul_comm (L.allocation x _)]
    ring
  simp_rw [hp]
  exact ((hlin.tendsto _).comp hA).sub (rent_values_tendsto hR x)

private theorem norm_sub_allocation_le_one {m : ℕ} (M N : Mechanism m) (x : BuyerType m) :
    ‖M.allocation x - N.allocation x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨(sub_le_self _ ((N.allocation_mem x).1 i)).trans ((M.allocation_mem x).2 i),
    (sub_le_self _ ((M.allocation_mem x).1 i)).trans ((N.allocation_mem x).2 i)⟩

private theorem abs_sub_payment_le {m : ℕ} {M N : Mechanism m}
    (ht : M.Truthful) (hi : M.IndividuallyRational) (hz : M.utility (zeroType m) = 0)
    (hNt : N.Truthful) (hNi : N.IndividuallyRational) (hNz : N.utility (zeroType m) = 0)
    (x : BuyerType m) : |M.payment x-N.payment x| ≤ m := by
  rw [abs_sub_le_iff]
  obtain ⟨hm,hm'⟩ := payment_mem_Icc ht hi hz x
  obtain ⟨hn,hn'⟩ := payment_mem_Icc hNt hNi hNz x
  exact ⟨by linarith only [hm',hn],by linarith only [hn',hm]⟩

/-- Uniform convergence of truthful normalized rents implies (L^1)
convergence of the allocations and payments. -/
theorem outcomes_L1_tendsto_of_rent_tendsto {m : ℕ} (M : ℕ → Mechanism m) (N : Mechanism m)
    (ht : ∀ k, (M k).Truthful) (hi : ∀ k, (M k).IndividuallyRational)
    (hz : ∀ k, (M k).utility (zeroType m) = 0)
    (hNt : N.Truthful) (hNi : N.IndividuallyRational) (hNz : N.utility (zeroType m) = 0)
    (hR : Tendsto (fun k => (M k).rentFunction (ht k)) atTop (𝓝 (N.rentFunction hNt))) :
    (Tendsto (fun k => ∫ x, ‖(M k).allocation x-N.allocation x‖ ∂typeMeasure m) atTop (𝓝 0)) ∧
    (Tendsto (fun k => ∫ x, |(M k).payment x-N.payment x| ∂typeMeasure m) atTop (𝓝 0)) := by
  have hae := outcomes_ae_tendsto_of_rent_tendsto M N ht hNt hR
  constructor
  · convert tendsto_integral_of_dominated_convergence (μ := typeMeasure m) (f := fun _ => (0 : ℝ))
      (F := fun k x => ‖(M k).allocation x-N.allocation x‖) (fun _ => 1)
      (fun k => (((M k).measurable_allocation.sub N.measurable_allocation).norm).aestronglyMeasurable)
      (integrable_const _)
      (fun k => Eventually.of_forall fun x => by
        simpa only [norm_norm] using norm_sub_allocation_le_one (M k) N x)
      (hae.mono fun x hx => by simpa only [sub_self,norm_zero] using (hx.1.sub (tendsto_const_nhds (x := N.allocation x))).norm)
    simp
  · convert tendsto_integral_of_dominated_convergence (μ := typeMeasure m) (f := fun _ => (0 : ℝ))
      (F := fun k x => |(M k).payment x-N.payment x|) (fun _ => m)
      (fun k => ((continuous_abs.measurable.comp ((M k).measurable_payment.sub N.measurable_payment))).aestronglyMeasurable)
      (integrable_const _)
      (fun k => Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,abs_abs] using abs_sub_payment_le (ht k) (hi k) (hz k) hNt hNi hNz x)
      (hae.mono fun x hx => by simpa only [sub_self,abs_zero] using (hx.2.sub (tendsto_const_nhds (x := N.payment x))).abs)
    simp

theorem weightedRevenue_tendsto_of_rent_tendsto {m : ℕ} (M : ℕ → Mechanism m) (N : Mechanism m)
    (ht : ∀ k, (M k).Truthful) (hi : ∀ k, (M k).IndividuallyRational)
    (hz : ∀ k, (M k).utility (zeroType m) = 0) (hNt : N.Truthful)
    {f : BuyerType m → ℝ} (hf : Integrable f (typeMeasure m))
    (hR : Tendsto (fun k => (M k).rentFunction (ht k)) atTop (𝓝 (N.rentFunction hNt))) :
    Tendsto (fun k => (M k).weightedRevenue f) atTop (𝓝 (N.weightedRevenue f)) := by
  have hae := outcomes_ae_tendsto_of_rent_tendsto M N ht hNt hR
  exact tendsto_integral_of_dominated_convergence (fun x => (m:ℝ)*‖f x‖)
    (fun k => (integrable_weightedPayment (ht k) (hi k) hf).aestronglyMeasurable)
    (hf.norm.const_mul _)
    (fun k => Eventually.of_forall fun x => by
      obtain ⟨h₀,h₁⟩ := payment_mem_Icc (ht k) (hi k) (hz k) x
      rw [norm_mul,Real.norm_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (hae.mono fun x hx => hx.2.mul tendsto_const_nhds)

/-- A uniform bound on revenue changes in terms of the (L^1) distance
from the uniform density. -/
theorem Mechanism.weightedRevenue_sub_revenue_le {m : ℕ} {M : Mechanism m}
    (ht : M.Truthful) (hi : M.IndividuallyRational) (hz : M.utility (zeroType m) = 0)
    {f : BuyerType m → ℝ} (hf : JointDensity f) :
    |M.weightedRevenue f - M.revenue| ≤ m * ∫ x, |f x - 1| ∂typeMeasure m := by
  have hsub : Integrable (fun x => f x - 1) (typeMeasure m) := hf.integrable.sub (integrable_const 1)
  unfold Mechanism.weightedRevenue Mechanism.revenue
  rw [← integral_sub (integrable_weightedPayment ht hi hf.integrable) (M.integrable_payment ht hi)]
  have he : (fun x => M.payment x * f x - M.payment x) =
      fun x => M.payment x * (f x - 1) := funext fun x => by ring
  rw [he, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hsub.abs.const_mul _)
  exact Eventually.of_forall fun x => by
    obtain ⟨h₀,h₁⟩ := payment_mem_Icc ht hi hz x
    change ‖M.payment x * (f x - 1)‖ ≤ (m : ℝ) * |f x - 1|
    rw [norm_mul,Real.norm_of_nonneg h₀,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)

/-- The supremum of expected payments over truthful, individually rational
mechanisms at the given joint density. -/
def weightedOptimum {m : ℕ} (f : BuyerType m → ℝ) : ℝ :=
  sSup {r | ∃ (M : Mechanism m), M.Truthful ∧ M.IndividuallyRational ∧ r = M.weightedRevenue f}

theorem Mechanism.OptimalFor.weightedRevenue_eq_optimum {m : ℕ} {M : Mechanism m}
    {f : BuyerType m → ℝ} (h : M.OptimalFor f) : M.weightedRevenue f = weightedOptimum f := by
  have hg : IsGreatest {r | ∃ (N : Mechanism m), N.Truthful ∧ N.IndividuallyRational ∧
      r = N.weightedRevenue f} (M.weightedRevenue f) := by
    refine ⟨⟨M,h.1,h.2.1,rfl⟩, ?_⟩
    intro r hr
    obtain ⟨N,hN,hNi,he⟩ := hr
    rw [he]
    exact h.2.2 N hN hNi
  exact hg.csSup_eq.symm

/-- The optimum is attained for every joint density. -/
theorem exists_optimalFor {m : ℕ} {f : BuyerType m → ℝ} (hf : JointDensity f) :
    ∃ N : Mechanism m, N.OptimalFor f := by
  classical
  let M₀ := normalize (bundleMechanism m (fun _ => 0))
  have h₀ := normalize_feasible (bundleMechanism_truthful m fun _ => 0)
  let R := {r : ℝ | ∃ (M : Mechanism m), M.Truthful ∧ M.IndividuallyRational ∧
    M.utility (zeroType m) = 0 ∧ r = M.weightedRevenue f}
  have hne : R.Nonempty := ⟨_,M₀,h₀.1,h₀.2.1,h₀.2.2,rfl⟩
  have hb : BddAbove R := by
    refine ⟨m,?_⟩
    intro v hv
    obtain ⟨M,ht,hi,hz,he⟩ := hv
    rw [he]
    have h : M.weightedRevenue f ≤ ∫ x, (m:ℝ)*f x ∂typeMeasure m := by
      apply integral_mono_ae (integrable_weightedPayment ht hi hf.integrable) (hf.integrable.const_mul _)
      filter_upwards [hf.nonnegative] with x hx
      exact mul_le_mul_of_nonneg_right (M.payment_bounds ht hi x).2 hx
    simpa only [integral_const_mul,hf.integral_one,mul_one] using h
  obtain ⟨r,_,hlim,hr⟩ := exists_seq_tendsto_sSup hne hb
  choose M ht hi hz he using hr
  obtain ⟨N,hNt,φ,hNi,hNz,hφ,hR⟩ := exists_rent_subsequence M ht hi hz
  have hre := weightedRevenue_tendsto_of_rent_tendsto (M ∘ φ) N (fun k => ht (φ k))
    (fun k => hi (φ k)) (fun k => hz (φ k)) hNt hf.integrable hR
  have heq : N.weightedRevenue f = sSup R := by
    apply tendsto_nhds_unique hre
    have hseq : r ∘ φ = (fun k => (M (φ k)).weightedRevenue f) :=
      funext fun k => he (φ k)
    change Tendsto (fun k => (M (φ k)).weightedRevenue f) atTop (𝓝 (sSup R))
    rw [← hseq]
    exact hlim.comp hφ.tendsto_atTop
  refine ⟨N,hNt,hNi,fun P ht' hi' => ?_⟩
  have hP := normalize_feasible ht'
  have hle : (normalize P).weightedRevenue f ≤ sSup R := le_csSup hb
    ⟨normalize P,hP.1,hP.2.1,hP.2.2,rfl⟩
  rw [normalize_weightedRevenue ht' hi' hf,← heq] at hle
  linarith only [hle,hi' (zeroType m)]

/-- Optimal mechanisms for densities converging to uniform in (L^1)
converge uniformly in rent and in (L^1) in allocation and payment. -/
theorem Mechanism.UniqueUniformOptimum.outcomes_tendsto_of_density_L1 {m : ℕ} {M : Mechanism m}
    (hM : M.UniqueUniformOptimum) (f : ℕ → BuyerType m → ℝ) (N : ℕ → Mechanism m)
    (hf : ∀ k, JointDensity (f k)) (hN : ∀ k, (N k).OptimalFor (f k))
    (hlim : Tendsto (fun k => ∫ x, |f k x - 1| ∂typeMeasure m) atTop (𝓝 0)) :
    Tendsto (fun k => (N k).rentFunction (hN k).1) atTop (𝓝 (M.rentFunction hM.truthful)) ∧
    Tendsto (fun k => ∫ x, ‖(N k).allocation x-M.allocation x‖ ∂typeMeasure m) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x, |(N k).payment x-M.payment x| ∂typeMeasure m) atTop (𝓝 0) := by
  have hmopt : M.OptimalFor (fun _ => 1) :=
    ⟨hM.truthful,hM.individuallyRational,fun T ht hi => by simpa using hM.revenue_le T ht hi⟩
  have hmz := M.utility_zero_of_optimalFor (jointDensity_one m) hmopt
  have hnz (k : ℕ) := (N k).utility_zero_of_optimalFor (hf k) (hN k)
  have hr : Tendsto (fun k => (N k).revenue) atTop (𝓝 M.revenue) := by
    have hlow (k : ℕ) : M.revenue - (2*m) * (∫ x, |f k x-1| ∂typeMeasure m) ≤ (N k).revenue := by
      have h1 := (abs_le.1 (M.weightedRevenue_sub_revenue_le hM.truthful hM.individuallyRational hmz (hf k))).1
      have h2 := (abs_le.1 ((N k).weightedRevenue_sub_revenue_le (hN k).1 (hN k).2.1 (hnz k) (hf k))).2
      have h3 := (hN k).2.2 M hM.truthful hM.individuallyRational
      nlinarith only [h1,h2,h3]
    have hlow_lim : Tendsto (fun k => M.revenue - (2*m) * (∫ x, |f k x-1| ∂typeMeasure m))
        atTop (𝓝 M.revenue) := by
      simpa only [mul_zero,sub_zero] using
        ((tendsto_const_nhds (x := M.revenue)).sub (hlim.const_mul (2*(m:ℝ))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds hlow
      (fun k => hM.revenue_le _ (hN k).1 (hN k).2.1)
  have hRent : Tendsto (fun k => (N k).rentFunction (hN k).1) atTop (𝓝 (M.rentFunction hM.truthful)) := by
    apply (isCompact_normalizedRents m).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k => rent_mem (hN k).1 (hN k).2.1 (hnz k))
    intro v hv hc
    obtain ⟨P,ht,hi,hz,hP⟩ := hv
    have he : v = P.rentFunction ht := by ext x; exact (hP x).symm
    obtain ⟨φ,hφ,hvlim⟩ := hc.tendsto_subseq
    rw [he] at hvlim
    have hPrev := weightedRevenue_tendsto_of_rent_tendsto (N ∘ φ) P
      (fun k => (hN (φ k)).1) (fun k => (hN (φ k)).2.1) (fun k => hnz (φ k)) ht
      (jointDensity_one m).integrable hvlim
    simp only [Mechanism.weightedRevenue_one] at hPrev
    have heq : P.revenue = M.revenue := tendsto_nhds_unique hPrev (hr.comp hφ.tendsto_atTop)
    have hu := hM.utility_eq P ht hi heq.ge
    rw [he]
    ext x
    exact congrFun hu x
  exact ⟨hRent,outcomes_L1_tendsto_of_rent_tendsto N M (fun k => (hN k).1)
    (fun k => (hN k).2.1) hnz hM.truthful hM.individuallyRational hmz hRent⟩

private theorem payment_L1_small_of_density_L1 {m : ℕ} {M : Mechanism m}
    (hM : M.UniqueUniformOptimum) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (f : BuyerType m → ℝ), JointDensity f →
      ∀ (N : Mechanism m), N.OptimalFor f →
        (∫ x, |f x-1| ∂typeMeasure m) < δ →
        (∫ x, |N.payment x-M.payment x| ∂typeMeasure m) < η := by
  classical
  by_contra! h
  have hseq (k : ℕ) :
      ∃ (f : BuyerType m → ℝ) (N : Mechanism m), JointDensity f ∧ N.OptimalFor f ∧
        (∫ x, |f x-1| ∂typeMeasure m) < 1/((k:ℝ)+1) ∧
        η ≤ ∫ x, |N.payment x-M.payment x| ∂typeMeasure m := by
    obtain ⟨f,hf,N,hN,hf1,hp⟩ := h (1/((k:ℝ)+1)) (by positivity)
    exact ⟨f,N,hf,hN,hf1,hp⟩
  choose f N hf hN hlim hbad using hseq
  have h₁ : Tendsto (fun k => ∫ x, |f k x-1| ∂typeMeasure m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun k => (hlim k).le)
  have h₂ := (hM.outcomes_tendsto_of_density_L1 f N hf hN h₁).2.2
  exact hη.not_ge (ge_of_tendsto h₂ (Eventually.of_forall hbad))

private theorem density_L1_le_of_ae_bound {m : ℕ} {f : BuyerType m → ℝ} (hf : JointDensity f)
    {ε : ℝ} (he : ∀ᵐ x ∂typeMeasure m, |f x-1| ≤ ε) :
    (∫ x, |f x-1| ∂typeMeasure m) ≤ ε := by
  have hi : Integrable (fun x => |f x - 1|) (typeMeasure m) :=
    (hf.integrable.sub (integrable_const 1)).abs
  have h := integral_mono_ae hi (integrable_const ε) he
  simpa only [integral_const, probReal_univ, one_smul] using h

private theorem weightedRevenue_gain_le {m : ℕ} {M N : Mechanism m}
    (hM : M.UniqueUniformOptimum) {f : BuyerType m → ℝ} (hf : JointDensity f)
    (hN : N.OptimalFor f) {ε : ℝ} (he : ∀ᵐ x ∂typeMeasure m, |f x-1| ≤ ε) :
    N.weightedRevenue f - M.weightedRevenue f ≤ ε * ∫ x, |N.payment x-M.payment x| ∂typeMeasure m := by
  have hiN := integrable_weightedPayment hN.1 hN.2.1 hf.integrable
  have hiM := integrable_weightedPayment hM.truthful hM.individuallyRational hf.integrable
  have hpN := N.integrable_payment hN.1 hN.2.1
  have hpM := M.integrable_payment hM.truthful hM.individuallyRational
  have h : (fun x => (N.payment x-M.payment x)*(f x-1)) =
      ((fun x => N.payment x*f x) - fun x => M.payment x*f x) - (N.payment-M.payment) := by
    funext x
    dsimp only [Pi.sub_apply]
    ring
  have hi : Integrable (fun x => (N.payment x-M.payment x)*(f x-1)) (typeMeasure m) :=
    h ▸ (hiN.sub hiM).sub (hpN.sub hpM)
  have heq : N.weightedRevenue f - M.weightedRevenue f =
      (N.revenue-M.revenue) +
        ∫ x, (N.payment x-M.payment x)*(f x-1) ∂typeMeasure m := by
    unfold Mechanism.weightedRevenue Mechanism.revenue
    rw [h, integral_sub' (hiN.sub hiM) (hpN.sub hpM), integral_sub' hiN hiM, integral_sub' hpN hpM]
    ring
  rw [heq]
  refine (add_le_of_nonpos_left (sub_nonpos.2 (hM.revenue_le N hN.1 hN.2.1))).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hi ((hpN.sub hpM).abs.const_mul ε)
  filter_upwards [he] with x hx
  calc
    (N.payment x-M.payment x)*(f x-1) ≤ |(N.payment x-M.payment x)*(f x-1)| := le_abs_self _
    _ ≤ ε*|N.payment x-M.payment x| := by
      rw [abs_mul, mul_comm ε _]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- The loss from retaining the uniform optimum is little-o of the
essentially bounded perturbation, uniformly over the perturbed density. -/
theorem Mechanism.UniqueUniformOptimum.loss_small_of_density_bound {m : ℕ} {M : Mechanism m}
    (hM : M.UniqueUniformOptimum) :
    ∀ η > 0, ∃ δ > 0, ∀ (f : BuyerType m → ℝ), JointDensity f →
      ∀ ε, 0 ≤ ε → ε < δ → (∀ᵐ x ∂typeMeasure m, |f x-1| ≤ ε) →
        0 ≤ weightedOptimum f - M.weightedRevenue f ∧
        weightedOptimum f - M.weightedRevenue f ≤ η * ε := by
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := payment_L1_small_of_density_L1 hM hη
  refine ⟨δ,hδ,fun f hf ε he₀ he₁ he => ?_⟩
  obtain ⟨N,hN⟩ := exists_optimalFor hf
  rw [← hN.weightedRevenue_eq_optimum]
  refine ⟨sub_nonneg.2 (hN.2.2 M hM.truthful hM.individuallyRational),
    (weightedRevenue_gain_le hM hf hN he).trans ?_⟩
  rw [mul_comm η ε]
  exact mul_le_mul_of_nonneg_left (hclose f hf N hN ((density_L1_le_of_ae_bound hf he).trans_lt he₁)).le he₀

/-- The essential-supremum distance from the uniform density.
The extended real value also represents unbounded perturbations. -/
def densityUniformDistance {m : ℕ} (f : BuyerType m → ℝ) : ℝ≥0∞ :=
  eLpNormEssSup (fun x => f x - 1) (typeMeasure m)

private theorem ae_density_le_uniformDistance {m : ℕ} {f : BuyerType m → ℝ}
    (hf : densityUniformDistance f ≠ ∞) :
    ∀ᵐ x ∂typeMeasure m, |f x-1| ≤ (densityUniformDistance f).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := typeMeasure m) (f := fun x => f x-1)] with x hx
  have h := ENNReal.toReal_mono hf hx
  simpa using h

/-- Local robustness of a uniform optimum. The allocation norm is the
sup norm on the finite vector of probabilities. -/
structure Mechanism.LocalRobustness {m : ℕ} (M : Mechanism m) (hM : M.UniqueUniformOptimum) : Prop where
  exists_optimal : ∀ f : BuyerType m → ℝ, JointDensity f → ∃ N : Mechanism m, N.OptimalFor f
  outcomes_tendsto : ∀ (f : ℕ → BuyerType m → ℝ) (N : ℕ → Mechanism m),
    (∀ k, JointDensity (f k)) → ∀ (hN : ∀ k, (N k).OptimalFor (f k)),
    Tendsto (fun k => ∫ x, |f k x - 1| ∂typeMeasure m) atTop (𝓝 0) →
    Tendsto (fun k => (N k).rentFunction (hN k).1) atTop (𝓝 (M.rentFunction hM.truthful)) ∧
    Tendsto (fun k => ∫ x, ‖(N k).allocation x - M.allocation x‖ ∂typeMeasure m) atTop (𝓝 0) ∧
    Tendsto (fun k => ∫ x, |(N k).payment x - M.payment x| ∂typeMeasure m) atTop (𝓝 0)
  revenue_loss : ∀ η > 0, ∃ δ > 0, ∀ f : BuyerType m → ℝ, JointDensity f →
    densityUniformDistance f ≠ ∞ → (densityUniformDistance f).toReal < δ →
    0 ≤ weightedOptimum f - M.weightedRevenue f ∧
    weightedOptimum f - M.weightedRevenue f ≤ η * (densityUniformDistance f).toReal

theorem Mechanism.UniqueUniformOptimum.localRobustness {m : ℕ} {M : Mechanism m}
    (hM : M.UniqueUniformOptimum) : M.LocalRobustness hM := by
  refine ⟨fun _ => exists_optimalFor, hM.outcomes_tendsto_of_density_L1, ?_⟩
  intro η hη
  obtain ⟨δ,hδ,h⟩ := hM.loss_small_of_density_bound η hη
  exact ⟨δ,hδ,fun f hf hf' hlt =>
    h f hf _ ENNReal.toReal_nonneg hlt (ae_density_le_uniformDistance hf')⟩

/-- Both parts of Corollary 3 for the same effective SJA menu. -/
theorem sja_uniqueness_and_local_robustness (n : ℕ) :
    ∃ (p q : ℕ → ℝ) (M : Mechanism (n + 1)), PriceRecursion (n + 1) p ∧
      (∀ j ≤ n + 1, q j = min (p j) (p (n + 1))) ∧ M.IsBundlePricing q ∧
      ∃ hM : M.UniqueUniformOptimum, M.LocalRobustness hM ∧
        ∀ N : Mechanism (n + 1), N.Truthful → N.IndividuallyRational →
          (M.revenue ≤ N.revenue →
            N.utility = M.utility ∧
            ∀ᵐ x ∂typeMeasure (n + 1), N.allocation x = M.allocation x ∧ N.payment x = M.payment x) ∧
          (0 < typeMeasure (n + 1) {x | ∃ i, 0 < N.allocation x i ∧ N.allocation x i < 1} →
            N.revenue < M.revenue) := by
  obtain ⟨p,q,M,hp,hq,hmenu,hM,hout⟩ := sja_outcome_unique n
  exact ⟨p,q,M,hp,hq,hmenu,hM,hM.localRobustness,hout⟩

/-- The same robustness statement in the empty market. -/
theorem zero_goods_local_robustness :
    (bundleMechanism 0 (fun _ => 0)).LocalRobustness zero_goods_unique_uniform_optimum :=
  zero_goods_unique_uniform_optimum.localRobustness

end

end SJA.Auction
