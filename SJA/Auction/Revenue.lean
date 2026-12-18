module

public import SJA.Auction.Envelope
public import SJA.ChargeIntegrals
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Interval

namespace SJA.Auction

noncomputable section

/-- Extend a function on buyer types by zero outside the cube. -/
def extendFromCube {m : ℕ} (f : BuyerType m → ℝ) : Coordinates m → ℝ :=
  Function.extend Subtype.val f (fun _ => 0)

@[simp] theorem extendFromCube_apply {m : ℕ} (f : BuyerType m → ℝ) (x : BuyerType m) :
    extendFromCube f x.val = f x :=
  Subtype.val_injective.extend_apply _ _ _

theorem measurable_extendFromCube {m : ℕ} {f : BuyerType m → ℝ} (hf : Measurable f) :
    Measurable (extendFromCube f) :=
  (MeasurableEmbedding.subtypeVal (measurableSet_unitCube m)).measurable_extend hf measurable_const

theorem integral_unitCube_extend {m : ℕ} (f : BuyerType m → ℝ) :
    (∫ x in unitCube m, extendFromCube f x) = ∫ x, f x ∂typeMeasure m := by
  rw [← integral_subtype_comap (measurableSet_unitCube m)]
  simp [typeMeasure]

theorem integrableOn_unitCube_extend {m : ℕ} {f : BuyerType m → ℝ}
    (hf : Integrable f (typeMeasure m)) : IntegrableOn (extendFromCube f) (unitCube m) := by
  rw [IntegrableOn, ← map_comap_subtypeVal (measurableSet_unitCube m),
    (MeasurableEmbedding.subtypeVal (measurableSet_unitCube m)).integrable_map_iff]
  simpa [Function.comp_def, typeMeasure] using hf

@[simp] theorem fibrePoint_apply_same {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n) (t : ℝ) :
    fibrePoint i y t i = t := @Fin.insertNth_apply_same n (fun _ => ℝ) i t y

@[simp] theorem fibrePoint_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n)
    (t : ℝ) (k : Fin n) : fibrePoint i y t (i.succAbove k) = y k :=
  @Fin.insertNth_apply_succAbove n (fun _ => ℝ) i t y k

theorem fibrePoint_mem_unitCube_iff {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n) (t : ℝ) :
    fibrePoint i y t ∈ unitCube (n + 1) ↔ y ∈ unitCube n ∧ t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    exact ⟨⟨fun k => by simpa using h.1 (i.succAbove k),
      fun k => by simpa using h.2 (i.succAbove k)⟩,
      ⟨by simpa using h.1 i, by simpa using h.2 i⟩⟩
  · rintro ⟨hy, ht⟩
    have h (j : Fin (n + 1)) : fibrePoint i y t j ∈ Icc (0 : ℝ) 1 := by
      rcases eq_or_ne j i with rfl | hj
      · simpa using ht
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa using (show y k ∈ Icc (0 : ℝ) 1 from ⟨hy.1 k, hy.2 k⟩)
    exact ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- Fubini's theorem on the cube, in the coordinate `i`. -/
theorem integral_unitCube_sections {n : ℕ} {F : Coordinates (n + 1) → ℝ}
    (hF : IntegrableOn F (unitCube (n + 1))) (i : Fin (n + 1)) :
    (∫ x in unitCube (n + 1), F x) =
      ∫ y in unitCube n, ∫ t in (0 : ℝ)..1, F (fibrePoint i y t) := by
  rw [(integral_fibre_sections (measurableSet_unitCube (n + 1)) hF i).1,
    ← integral_indicator (measurableSet_unitCube n)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ unitCube n
  · have h : (fun t => fibrePoint i y t) ⁻¹' unitCube (n + 1) = Icc (0 : ℝ) 1 :=
      Set.ext fun t => (fibrePoint_mem_unitCube_iff i y t).trans (and_iff_right hy)
    rw [h, indicator_of_mem hy, intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc]
  · have h : (fun t => fibrePoint i y t) ⁻¹' unitCube (n + 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun t ht => hy ((fibrePoint_mem_unitCube_iff i y t).1 ht).1
    rw [h, indicator_of_notMem hy, setIntegral_empty]

/-- The integral on the face where the `i`th value is one. -/
def topFaceIntegral {n : ℕ} (i : Fin (n + 1)) (f : BuyerType (n + 1) → ℝ) : ℝ :=
  ∫ y in unitCube n, extendFromCube f (fibrePoint i y 1)

theorem Mechanism.utility_abs_le {m : ℕ} {M : Mechanism m} (ht : M.Truthful)
    (x : BuyerType m) : |M.utility x| ≤ |M.utility (zeroType m)| + m := by
  have h := M.utility_difference_bounds_of_le ht (x := zeroType m) (y := x) x.property.1
  have hu : (∑ i, (x.val i - (zeroType m).val i)) ≤ (m : ℝ) := by
    simp only [zeroType, Pi.zero_apply, sub_zero]
    exact (Finset.sum_le_sum (fun i _ => x.property.2 i)).trans_eq (by simp)
  calc
    |M.utility x| = |M.utility (zeroType m) + (M.utility x - M.utility (zeroType m))| := by
      congr 1
      ring
    _ ≤ |M.utility (zeroType m)| + |M.utility x - M.utility (zeroType m)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg h.1]; exact add_le_add_right (h.2.trans hu) _

theorem Mechanism.integrable_utility {m : ℕ} {M : Mechanism m} (ht : M.Truthful) :
    Integrable M.utility (typeMeasure m) := by
  refine Integrable.of_bound M.measurable_utility.aestronglyMeasurable
    (|M.utility (zeroType m)| + m) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact M.utility_abs_le ht x

private theorem integrable_weightedAllocation {m : ℕ} (M : Mechanism m) (i : Fin m) :
    Integrable (fun x : BuyerType m => x.val i * M.allocation x i) (typeMeasure m) := by
  have hmeas : Measurable (fun x : BuyerType m => x.val i * M.allocation x i) :=
    ((measurable_pi_apply i).comp measurable_subtypeVal).mul
      ((measurable_pi_apply i).comp M.measurable_allocation)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (x.property.1 i) ((M.allocation_mem x).1 i))]
  exact (mul_le_of_le_one_right (x.property.1 i) ((M.allocation_mem x).2 i)).trans (x.property.2 i)

private theorem integral_weightedAllocation_fibre {n : ℕ} {M : Mechanism (n + 1)}
    (ht : M.Truthful) (i : Fin (n + 1)) {y : Coordinates n} (hy : y ∈ unitCube n) :
    let u := fun t => extendFromCube M.utility (fibrePoint i y t)
    let w := fun t => extendFromCube (fun x => x.val i * M.allocation x i) (fibrePoint i y t)
    (∫ t in (0 : ℝ)..1, w t) = u 1 - ∫ t in (0 : ℝ)..1, u t := by
  let a := fun t => extendFromCube (fun x => M.allocation x i) (fibrePoint i y t)
  let u := fun t => extendFromCube M.utility (fibrePoint i y t)
  let point (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : BuyerType (n + 1) :=
    ⟨fibrePoint i y t, (fibrePoint_mem_unitCube_iff i y t).2 ⟨hy, h⟩⟩
  have ha (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : a t = M.allocation (point t h) i :=
    extendFromCube_apply _ (point t h)
  have hu (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : u t = M.utility (point t h) :=
    extendFromCube_apply _ (point t h)
  have hs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      u s + (t - s) * a s ≤ u t := by
    rw [ha s hs, hu s hs, hu t ht']
    have h := (M.utility_difference_bounds ht (point s hs) (point t ht')).1
    have hsum : (∑ j, ((point t ht').val j - (point s hs).val j) * M.allocation (point s hs) j) =
        (t - s) * M.allocation (point s hs) i := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [point]
      · intro j _ hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [point]
    rw [hsum] at h
    linarith only [h]
  calc
    (∫ t in (0 : ℝ)..1, extendFromCube (fun x => x.val i * M.allocation x i) (fibrePoint i y t)) =
        ∫ t in (0 : ℝ)..1, t * a t := by
      apply intervalIntegral.integral_congr
      intro t h
      have h' : t ∈ Icc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ h
      change extendFromCube (fun x => x.val i * M.allocation x i) (fibrePoint i y t) = t * a t
      rw [ha t h']
      have he := extendFromCube_apply (fun x => x.val i * M.allocation x i) (point t h')
      simpa [point] using he
    _ = u 1 - (∫ t in (0 : ℝ)..1, u t) := integral_mul_supportingSlope hs fun t h => by
      rw [ha t h]
      exact ⟨(M.allocation_mem (point t h)).1 i, (M.allocation_mem (point t h)).2 i⟩

theorem integrableOn_topFace {n : ℕ} {M : Mechanism (n + 1)} (ht : M.Truthful)
    (i : Fin (n + 1)) :
    IntegrableOn (fun y => extendFromCube M.utility (fibrePoint i y 1)) (unitCube n) := by
  let : IsFiniteMeasure ((volume : Measure (Coordinates n)).restrict (unitCube n)) :=
    ⟨by simp [volume_unitCube]⟩
  refine Integrable.of_bound ((measurable_extendFromCube M.measurable_utility).comp
    (continuous_fibrePoint i continuous_id continuous_const).measurable).aestronglyMeasurable
    (|M.utility (zeroType (n + 1))| + (n + 1 : ℕ)) (ae_restrict_of_forall_mem
      (measurableSet_unitCube n) fun y hy => ?_)
  let x : BuyerType (n + 1) := ⟨fibrePoint i y 1,
    (fibrePoint_mem_unitCube_iff i y 1).2 ⟨hy, ⟨zero_le_one, le_rfl⟩⟩⟩
  change ‖extendFromCube M.utility x.val‖ ≤ _
  rw [extendFromCube_apply, Real.norm_eq_abs]
  exact M.utility_abs_le ht x

private theorem integrableOn_unitCube_utilitySection {n : ℕ} {M : Mechanism (n + 1)}
    (ht : M.Truthful) (i : Fin (n + 1)) :
    IntegrableOn (fun y => ∫ t in (0 : ℝ)..1, extendFromCube M.utility (fibrePoint i y t))
      (unitCube n) := by
  have h := (integral_fibre_sections (measurableSet_unitCube (n + 1))
    (integrableOn_unitCube_extend (M.integrable_utility ht)) i).2.integrableOn (s := unitCube n)
  apply h.congr
  apply ae_restrict_of_forall_mem (measurableSet_unitCube n)
  intro y hy
  have he : (fun t => fibrePoint i y t) ⁻¹' unitCube (n + 1) = Icc (0 : ℝ) 1 :=
    Set.ext fun t => (fibrePoint_mem_unitCube_iff i y t).trans (and_iff_right hy)
  dsimp only
  rw [he, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem Mechanism.integral_weightedAllocation {n : ℕ} {M : Mechanism (n + 1)}
    (ht : M.Truthful) (i : Fin (n + 1)) :
    (∫ x : BuyerType (n + 1), x.val i * M.allocation x i ∂typeMeasure (n + 1)) =
      topFaceIntegral i M.utility - (∫ x, M.utility x ∂typeMeasure (n + 1)) := by
  rw [← integral_unitCube_extend _, ← integral_unitCube_extend M.utility,
    integral_unitCube_sections (integrableOn_unitCube_extend (integrable_weightedAllocation M i)) i,
    integral_unitCube_sections (integrableOn_unitCube_extend (M.integrable_utility ht)) i,
    topFaceIntegral, ← integral_sub (integrableOn_topFace ht i)
      (integrableOn_unitCube_utilitySection ht i)]
  exact setIntegral_congr_fun (measurableSet_unitCube n) fun _ hy =>
    integral_weightedAllocation_fibre ht i hy

/-- Equation `auc-rev` for any measurable truthful mechanism. -/
theorem Mechanism.revenue_eq_integrals {n : ℕ} {M : Mechanism (n + 1)} (ht : M.Truthful) :
    M.revenue = (∑ i, topFaceIntegral i M.utility) -
      ((n : ℝ) + 2) * (∫ x, M.utility x ∂typeMeasure (n + 1)) := by
  have hp (x : BuyerType (n + 1)) :
      M.payment x = (∑ i, x.val i * M.allocation x i) - M.utility x := by
    unfold Mechanism.utility Mechanism.reportUtility
    ring
  unfold Mechanism.revenue
  simp_rw [hp]
  rw [integral_sub (integrable_finsetSum Finset.univ (fun i _ => integrable_weightedAllocation M i))
    (M.integrable_utility ht), integral_finsetSum Finset.univ (fun i _ => integrable_weightedAllocation M i)]
  simp_rw [M.integral_weightedAllocation ht]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

end

end SJA.Auction
