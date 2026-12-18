module

public import SJA.VolumeCoordinates
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- Recover the deleted coordinate on the hyperplane of a specified total. -/
def fillTotal {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) : Coordinates (n + 1) :=
  @Fin.insertNth n (fun _ => ℝ) p (s - ∑ j, x j) x

@[simp] theorem fillTotal_at {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) :
    fillTotal p s x p = s - ∑ j, x j := by simp [fillTotal]

@[simp] theorem fillTotal_above {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) (j : Fin n) :
    fillTotal p s x (p.succAbove j) = x j := by simp [fillTotal]

@[simp] theorem sum_fillTotal {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) :
    ∑ j, fillTotal p s x j = s := by
  rw [Fin.sum_univ_succAbove _ p]
  simp

@[simp] theorem dropCoordinate_fillTotal {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) :
    dropCoordinate p (fillTotal p s x) = x := by
  ext j
  simp [dropCoordinate]

theorem fillTotal_eq_symm {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) :
    fillTotal p s x = (totalCoordinateEquiv p).symm (s, x) := by
  apply (totalCoordinateEquiv p).injective
  simp

theorem fillTotal_dropCoordinate {n : ℕ} (p : Fin (n + 1)) (x : Coordinates (n + 1)) :
    fillTotal p (∑ j, x j) (dropCoordinate p x) = x := by
  rw [fillTotal_eq_symm, ← totalCoordinateEquiv_apply, MeasurableEquiv.symm_apply_apply]

theorem fillTotal_shift {n : ℕ} (p : Fin (n + 1)) (s t : ℝ) (x : Coordinates n) :
    fillTotal p t x = fillTotal p s x + (t - s) • Pi.single p 1 := by
  ext j
  rcases p.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

def fillZeroTotalLinear {n : ℕ} (p : Fin (n + 1)) : Coordinates n →ₗ[ℝ] Coordinates (n + 1) where
  toFun := fillTotal p 0
  map_add' x y := by
    ext j
    rcases p.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
    · simp [Finset.sum_add_distrib, add_comm]
    · simp
  map_smul' t x := by
    ext j
    rcases p.eq_self_or_eq_succAbove j with rfl | ⟨i, rfl⟩
    · simp [smul_eq_mul, ← Finset.mul_sum]
    · simp

theorem fillTotal_eq_linear_add {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (x : Coordinates n) :
    fillTotal p s x = fillZeroTotalLinear p x + s • Pi.single p 1 := by
  change fillTotal p s x = fillTotal p 0 x + s • Pi.single p 1
  simpa only [sub_zero] using fillTotal_shift p 0 s x

theorem fillTotal_homothety {n : ℕ} (p : Fin (n + 1)) (s t : ℝ) (o x : Coordinates n) :
    fillTotal p s (t • (x - o) + o) = t • (fillTotal p s x - fillTotal p s o) + fillTotal p s o := by
  simp only [fillTotal_eq_linear_add, map_add, map_smul, map_sub, add_sub_add_right_eq_sub, add_assoc]

/-- A map of products that fixes the first coordinate preserves each fiber's
measure when its dependence on the first coordinate is a translation. -/
theorem measurePreserving_fixedFirst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddGroup B] [MeasurableAdd₂ B] {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    [ν.IsAddRightInvariant] {e : ℝ × A → ℝ × B}
    (he : MeasurePreserving e ((volume : Measure ℝ).prod μ) ((volume : Measure ℝ).prod ν))
    (hfst : ∀ t x, (e (t, x)).1 = t) (s : ℝ) {g : ℝ → B} (hg : Measurable g)
    (hshift : ∀ t x, (e (t, x)).2 + g t = (e (s, x)).2) :
    MeasurePreserving (fun x => (e (s, x)).2) μ ν := by
  let u (z : ℝ × B) := (z.1, z.2 + g z.1)
  have hu : MeasurePreserving u ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
    apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun t y => y + g t)
    · exact measurable_snd.add (hg.comp measurable_fst)
    · apply Filter.Eventually.of_forall
      intro t
      refine Measure.ext fun S hS => ?_
      have hm : Measurable (fun y : B => y + g t) := measurable_id.add measurable_const
      rw [Measure.map_apply hm hS]
      exact measure_preimage_add_right ν (g t) S
  have hf : Measurable (fun x => (e (s, x)).2) :=
    measurable_snd.comp (he.measurable.comp (measurable_const.prodMk measurable_id))
  refine ⟨hf, Measure.ext fun S hS => ?_⟩
  let J : Set ℝ := Icc 0 1
  have hbox : MeasurableSet (J ×ˢ S) := measurableSet_Icc.prod hS
  have hp : (u ∘ e) ⁻¹' (J ×ˢ S) = J ×ˢ ((fun x => (e (s, x)).2) ⁻¹' S) := by
    ext z
    rcases z with ⟨t, x⟩
    change (e (t, x)).1 ∈ J ∧ (e (t, x)).2 + g (e (t, x)).1 ∈ S ↔ _
    simp [hfst, hshift]
  have h := (hu.comp he).measure_preimage hbox.nullMeasurableSet
  rw [hp, Measure.prod_prod, Measure.prod_prod] at h
  have hJ : volume J = 1 := by simp [J, Real.volume_Icc]
  rw [hJ, one_mul, one_mul] at h
  rw [Measure.map_apply hf hS, h]

/-- Exchange the first two factors of a product with three factors. -/
def swapFirstTwo {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] :
    A × (B × C) ≃ᵐ B × (A × C) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans MeasurableEquiv.prodAssoc)

theorem measurePreserving_swapFirstTwo {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μa : Measure A) (μb : Measure B) (μc : Measure C)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] :
    MeasurePreserving (swapFirstTwo (A := A) (B := B) (C := C)) (μa.prod (μb.prod μc))
      (μb.prod (μa.prod μc)) := by
  have h₁ := (measurePreserving_prodAssoc μa μb μc).symm MeasurableEquiv.prodAssoc
  have h₂ : MeasurePreserving Prod.swap (μa.prod μb) (μb.prod μa) := Measure.measurePreserving_swap
  exact ((measurePreserving_prodAssoc μb μa μc).comp (h₂.prod (MeasurePreserving.id μc))).comp h₁

def mergeBlockTotals {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] :
    (ℝ × A) × (ℝ × B) ≃ᵐ ℝ × (ℝ × (A × B)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr swapFirstTwo).trans
      (swapFirstTwo.trans (MeasurableEquiv.prodAssoc.symm.trans
        (((translateFirst measurable_id).prodCongr (MeasurableEquiv.refl (A × B))).trans
          MeasurableEquiv.prodAssoc))))

theorem mergeBlockTotals_apply {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (u v : ℝ) (x : A) (y : B) : mergeBlockTotals ((u, x), (v, y)) = (v + u, u, x, y) := rfl

theorem measurePreserving_mergeBlockTotals {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μa : Measure A) (μb : Measure B) [SigmaFinite μa] [SigmaFinite μb] :
    MeasurePreserving (mergeBlockTotals (A := A) (B := B))
      (((volume : Measure ℝ).prod μa).prod ((volume : Measure ℝ).prod μb))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (μa.prod μb))) := by
  let m : Measure ℝ := volume
  have h₁ := measurePreserving_prodAssoc m μa (m.prod μb)
  have h₂ := (MeasurePreserving.id m).prod (measurePreserving_swapFirstTwo μa m μb)
  have h₃ := measurePreserving_swapFirstTwo m m (μa.prod μb)
  have h₄ := (measurePreserving_prodAssoc m m (μa.prod μb)).symm MeasurableEquiv.prodAssoc
  have h₅ := (measurePreserving_translateFirst m measurable_id).prod (MeasurePreserving.id (μa.prod μb))
  have h₆ := measurePreserving_prodAssoc m m (μa.prod μb)
  exact ((((h₆.comp h₅).comp h₄).comp h₃).comp h₂).comp h₁

/-- Retain the total, the sum on one block, and all but one coordinate of
each block. -/
def blockTotals {n k l : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1) (hJ : n - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) : Coordinates n ≃ᵐ ℝ × (ℝ × (Coordinates k × Coordinates l)) :=
  ((faceCoordinatesEquiv I).trans (((castCoordinates hI).trans (totalCoordinateEquiv i)).prodCongr
    ((castCoordinates hJ).trans (totalCoordinateEquiv j)))).trans mergeBlockTotals

set_option maxHeartbeats 600000 in
theorem measurePreserving_blockTotals {n k l : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1)
    (hJ : n - I.card = l + 1) (i : Fin (k + 1)) (j : Fin (l + 1)) :
    MeasurePreserving (blockTotals I hI hJ i j) volume
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
        ((volume : Measure (Coordinates k)).prod (volume : Measure (Coordinates l))))) := by
  have h₁ := (measurePreserving_totalCoordinateEquiv i).comp (measurePreserving_castCoordinates hI)
  have h₂ := (measurePreserving_totalCoordinateEquiv j).comp (measurePreserving_castCoordinates hJ)
  exact (measurePreserving_mergeBlockTotals (volume : Measure (Coordinates k)) (volume : Measure (Coordinates l))).comp
    ((h₁.prod h₂).comp (measurePreserving_faceCoordinates I))

def blockTotalsLinear {n k l : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1) (hJ : n - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) : Coordinates n →ₗ[ℝ] ℝ × (Coordinates k × Coordinates l) :=
  let a (v : Fin k) := I.orderEmbOfFin rfl (Fin.cast hI.symm (i.succAbove v))
  let b (v : Fin l) := Iᶜ.orderEmbOfFin (by simp [Finset.card_compl]) (Fin.cast hJ.symm (j.succAbove v))
  (subsetSumLinear I).prod ((LinearMap.pi fun v => LinearMap.proj (a v)).prod
    (LinearMap.pi fun v => LinearMap.proj (b v)))

theorem blockTotalsLinear_apply {n k l : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1)
    (hJ : n - I.card = l + 1) (i : Fin (k + 1)) (j : Fin (l + 1)) (x : Coordinates n) :
    blockTotalsLinear I hI hJ i j x = ((∑ q ∈ I, x q),
      dropCoordinate i (castCoordinates hI (faceCoordinates I x).1),
      dropCoordinate j (castCoordinates hJ (faceCoordinates I x).2)) := by
  apply Prod.ext
  · exact subsetSumLinear_apply I x
  · apply Prod.ext <;> funext v <;>
      simp [blockTotalsLinear, dropCoordinate, faceCoordinates, restrictCoordinates]

theorem blockTotals_apply {n k l : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1) (hJ : n - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) (x : Coordinates n) :
    blockTotals I hI hJ i j x = (∑ q, x q, blockTotalsLinear I hI hJ i j x) := by
  change mergeBlockTotals (totalCoordinateEquiv i (castCoordinates hI (faceCoordinatesEquiv I x).1),
    totalCoordinateEquiv j (castCoordinates hJ (faceCoordinatesEquiv I x).2)) = _
  rw [totalCoordinateEquiv_apply, totalCoordinateEquiv_apply, mergeBlockTotals_apply, sum_castCoordinates,
    sum_castCoordinates, faceCoordinatesEquiv_apply, blockTotalsLinear_apply]
  change ((∑ q, restrictCoordinates Iᶜ _ x q) + ∑ q, restrictCoordinates I rfl x q, _, _, _) = _
  rw [sum_restrictCoordinates_univ, sum_restrictCoordinates_univ, Finset.sum_compl_add_sum]
  rw [show (∑ q, (faceCoordinates I x).1 q) = _ from sum_restrictCoordinates_univ I rfl x]

/-- Coordinates for a fixed total, using a block sum as the first coordinate. -/
def blockTotalsFiber {n k l : ℕ} (p : Fin (n + 1)) (s : ℝ) (I : Finset (Fin (n + 1)))
    (hI : I.card = k + 1) (hJ : n + 1 - I.card = l + 1) (i : Fin (k + 1)) (j : Fin (l + 1))
    (x : Coordinates n) : ℝ × (Coordinates k × Coordinates l) :=
  blockTotalsLinear I hI hJ i j (fillTotal p s x)

theorem blockTotalsFiber_injective {n k l : ℕ} (p : Fin (n + 1)) (s : ℝ) (I : Finset (Fin (n + 1)))
    (hI : I.card = k + 1) (hJ : n + 1 - I.card = l + 1) (i : Fin (k + 1)) (j : Fin (l + 1)) :
    Function.Injective (blockTotalsFiber p s I hI hJ i j) := by
  intro x y h
  have he : fillTotal p s x = fillTotal p s y := by
    apply (blockTotals I hI hJ i j).injective
    simp only [blockTotals_apply, sum_fillTotal]
    exact Prod.ext rfl h
  simpa only [dropCoordinate_fillTotal] using congrArg (dropCoordinate p) he

theorem measurePreserving_blockTotalsFiber {n k l : ℕ} (p : Fin (n + 1)) (s : ℝ)
    (I : Finset (Fin (n + 1))) (hI : I.card = k + 1) (hJ : n + 1 - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) : MeasurePreserving (blockTotalsFiber p s I hI hJ i j) volume
      ((volume : Measure ℝ).prod ((volume : Measure (Coordinates k)).prod (volume : Measure (Coordinates l)))) := by
  let L := blockTotalsLinear I hI hJ i j
  let e := (totalCoordinateEquiv p).symm.trans (blockTotals I hI hJ i j)
  have he := (measurePreserving_blockTotals I hI hJ i j).comp
    ((measurePreserving_totalCoordinateEquiv p).symm (totalCoordinateEquiv p))
  have hform (t : ℝ) (x : Coordinates n) : e (t, x) = (t, L (fillTotal p t x)) := by
    change blockTotals I hI hJ i j ((totalCoordinateEquiv p).symm (t, x)) = _
    rw [← fillTotal_eq_symm, blockTotals_apply, sum_fillTotal]
  let v := L (Pi.single p 1)
  have hg : Measurable (fun t : ℝ => (s - t) • v) :=
    ((continuous_const.sub continuous_id).smul continuous_const).measurable
  have hshift (t : ℝ) (x : Coordinates n) : (e (t, x)).2 + (s - t) • v = (e (s, x)).2 := by
    rw [hform, hform]
    change L (fillTotal p t x) + (s - t) • v = L (fillTotal p s x)
    rw [fillTotal_shift p s t, map_add, map_smul]
    change L (fillTotal p s x) + (t - s) • v + (s - t) • v = _
    rw [add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]
  let ν₀ := (volume : Measure (Coordinates k)).prod (volume : Measure (Coordinates l))
  let : ν₀.IsAddRightInvariant := by unfold ν₀; infer_instance
  let ν := (volume : Measure ℝ).prod ν₀
  let : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant (μ := (volume : Measure ℝ)) (ν := ν₀)
  have h := measurePreserving_fixedFirst (e := e) (ν := ν) he
    (fun t x => congrArg Prod.fst (hform t x)) s hg hshift
  have hF : (fun x => (e (s, x)).2) = blockTotalsFiber p s I hI hJ i j := by
    funext x
    exact congrArg Prod.snd (hform s x)
  rwa [hF] at h

theorem blockTotalsFiber_homothety {n k l : ℕ} (p : Fin (n + 1)) (s t : ℝ)
    (I : Finset (Fin (n + 1))) (hI : I.card = k + 1) (hJ : n + 1 - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) (o x : Coordinates n) :
    blockTotalsFiber p s I hI hJ i j (t • (x - o) + o) =
      t • (blockTotalsFiber p s I hI hJ i j x - blockTotalsFiber p s I hI hJ i j o) +
        blockTotalsFiber p s I hI hJ i j o := by
  simp only [blockTotalsFiber, fillTotal_homothety, map_add, map_smul, map_sub]

end

end SJA
