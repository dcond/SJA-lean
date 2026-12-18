module

public import SJA.Faces
public import SJA.Pyramids
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- Translate the first coordinate by a function of the remaining coordinates. -/
def translateFirst {E : Type*} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f) :
    (ℝ × E) ≃ᵐ (ℝ × E) where
  toEquiv :=
    { toFun := fun z => (z.1 + f z.2, z.2)
      invFun := fun z => (z.1 - f z.2, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  measurable_toFun := (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (hf.comp measurable_snd)).prodMk measurable_snd

@[simp] theorem translateFirst_apply {E : Type*} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f)
    (z : ℝ × E) : translateFirst hf z = (z.1 + f z.2, z.2) := rfl

theorem measurePreserving_translateFirst {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    {f : E → ℝ} (hf : Measurable f) :
    MeasurePreserving (translateFirst hf) ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) := by
  let e := translateFirst hf
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply e.measurable hs, Measure.prod_apply_symm (e.measurable hs), Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro y
  change volume ((fun x : ℝ => x + f y) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' s)) = _
  exact measure_preimage_add_right (μ := (volume : Measure ℝ)) _ _

theorem measurable_coordinateSum {n : ℕ} : Measurable (fun x : Coordinates n => ∑ j, x j) :=
  (continuous_finsetSum Finset.univ fun j _ => continuous_apply j).measurable

/-- Replace one coordinate by the sum of all coordinates, leaving the others
in their original order. -/
def totalCoordinateEquiv {n : ℕ} (i : Fin (n + 1)) : Coordinates (n + 1) ≃ᵐ ℝ × Coordinates n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).trans
    (translateFirst measurable_coordinateSum)

@[simp] theorem totalCoordinateEquiv_apply {n : ℕ} (i : Fin (n + 1)) (x : Coordinates (n + 1)) :
    totalCoordinateEquiv i x = ((∑ j, x j), dropCoordinate i x) := by
  change (x i + (∑ j, x (i.succAbove j)), dropCoordinate i x) = _
  rw [Fin.sum_univ_succAbove x i]

theorem measurePreserving_totalCoordinateEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (totalCoordinateEquiv i) volume ((volume : Measure ℝ).prod volume) := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  unfold totalCoordinateEquiv
  exact (measurePreserving_translateFirst volume measurable_coordinateSum).comp h

theorem totalCoordinateEquiv_image_Perm {n : ℕ} (a : Coordinates (n + 1))
    (i : Fin (n + 1)) :
    totalCoordinateEquiv i '' Perm a =
      Prod.mk (partialSum a (n + 1)) '' (dropCoordinate i '' Perm a) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [totalCoordinateEquiv_apply]
    exact ⟨dropCoordinate i x, ⟨x, hx, rfl⟩, Prod.ext hx.2.symm rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [totalCoordinateEquiv_apply]
    exact Prod.ext hx.2 rfl

/-- The coordinate sum in a specified block, as a linear functional. -/
def subsetSumLinear {n : ℕ} (I : Finset (Fin n)) : Coordinates n →ₗ[ℝ] ℝ :=
  ∑ i ∈ I, LinearMap.proj i

@[simp] theorem subsetSumLinear_apply {n : ℕ} (I : Finset (Fin n)) (x : Coordinates n) :
    subsetSumLinear I x = ∑ i ∈ I, x i := by simp [subsetSumLinear]

/-- Transport a tuple along an equality of its dimensions. -/
def castCoordinates {n k : ℕ} (h : n = k) : Coordinates n ≃ᵐ Coordinates k := by
  subst k
  exact MeasurableEquiv.refl _

theorem measurePreserving_castCoordinates {n k : ℕ} (h : n = k) :
    MeasurePreserving (castCoordinates h) := by
  subst k
  exact MeasurePreserving.id _

theorem sum_castCoordinates {n k : ℕ} (h : n = k) (x : Coordinates n) :
    (∑ i, castCoordinates h x i) = ∑ i, x i := by
  subst k
  rfl

@[simp] theorem castCoordinates_apply {n k : ℕ} (h : n = k) (x : Coordinates n) (j : Fin k) :
    castCoordinates h x j = x (Fin.cast h.symm j) := by
  subst k
  rfl

theorem castCoordinates_mem_Perm_takeSuffix {n k l : ℕ} (a : Coordinates n) (h : k = l)
    (hk : k ≤ n) (hl : l ≤ n) (x : Coordinates k) :
    castCoordinates h x ∈ Perm (takeSuffix a hl) ↔ x ∈ Perm (takeSuffix a hk) := by
  subst l
  rfl

/-- Replace a coordinate of a nonempty block by the sum over that block. The
other coordinates of the block and those of its complement form the base. -/
def blockSumCoordinates {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1) (i : Fin (k + 1)) :
    Coordinates n ≃ᵐ ℝ × (Coordinates k × Coordinates (n - I.card)) :=
  ((faceCoordinatesEquiv I).trans
    (((castCoordinates hI).trans (totalCoordinateEquiv i)).prodCongr (MeasurableEquiv.refl _))).trans
    MeasurableEquiv.prodAssoc

theorem blockSumCoordinates_apply {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1)
    (i : Fin (k + 1)) (x : Coordinates n) :
    blockSumCoordinates I hI i x = ((∑ j ∈ I, x j),
      dropCoordinate i (castCoordinates hI (faceCoordinates I x).1), (faceCoordinates I x).2) := by
  let y := (castCoordinates hI (faceCoordinatesEquiv I x).1)
  change ((totalCoordinateEquiv i y).1, (totalCoordinateEquiv i y).2, (faceCoordinatesEquiv I x).2) = _
  rw [totalCoordinateEquiv_apply, sum_castCoordinates]
  simp only [faceCoordinatesEquiv_apply, y]
  change ((∑ j, restrictCoordinates I rfl x j), _, _) = _
  rw [sum_restrictCoordinates_univ]

theorem measurePreserving_blockSumCoordinates {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1)
    (i : Fin (k + 1)) : MeasurePreserving (blockSumCoordinates I hI i) volume
      ((volume : Measure ℝ).prod ((volume : Measure (Coordinates k)).prod volume)) := by
  have h := (measurePreserving_totalCoordinateEquiv i).comp (measurePreserving_castCoordinates hI)
  have h₁ := (h.prod (MeasurePreserving.id (volume : Measure (Coordinates (n - I.card))))).comp
    (measurePreserving_faceCoordinates I)
  exact (measurePreserving_prodAssoc volume volume volume).comp h₁

theorem blockSumCoordinates_image_body_face {n k : ℕ} (a : Coordinates n) (ha : Monotone a)
    (I : Finset (Fin n)) (hI : I.card = k + 1) (i : Fin (k + 1)) :
    blockSumCoordinates I hI i ''
      (K a ∩ {x | (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)}) =
    Prod.mk (partialSum a n - partialSum a (n - I.card)) ''
      ((dropCoordinate i '' Perm (takeSuffix a (show k + 1 ≤ n from hI ▸ card_finset_fin_le I))) ×ˢ
        K (takePrefix a (Nat.sub_le ..))) := by
  have hk : k + 1 ≤ n := hI ▸ card_finset_fin_le I
  let head := takePrefix a (Nat.sub_le n I.card)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hy, hz⟩ := (mem_body_face_iff ha I).1 hx
    rw [blockSumCoordinates_apply]
    refine ⟨(dropCoordinate i (castCoordinates hI (faceCoordinates I x).1), (faceCoordinates I x).2),
      ⟨⟨_, (castCoordinates_mem_Perm_takeSuffix a hI _ hk _).2 hy, rfl⟩, hz⟩, ?_⟩
    exact Prod.ext hx.2.symm rfl
  · rintro ⟨⟨v, z⟩, ⟨⟨y, hy, rfl⟩, hz⟩, rfl⟩
    let x := (faceCoordinatesEquiv I).symm ((castCoordinates hI).symm y, z)
    have hs : faceCoordinates I x = ((castCoordinates hI).symm y, z) := by
      rw [← faceCoordinatesEquiv_apply]
      exact (faceCoordinatesEquiv I).apply_symm_apply _
    have hc : (castCoordinates hI) (faceCoordinates I x).1 = y := by
      rw [hs]
      exact (castCoordinates hI).apply_symm_apply _
    have h₁ : (faceCoordinates I x).1 ∈ Perm (takeSuffix a (card_finset_fin_le I)) := by
      apply (castCoordinates_mem_Perm_takeSuffix a hI (card_finset_fin_le I) hk _).1
      rwa [hc]
    have h₂ : (faceCoordinates I x).2 ∈ K head := by rwa [hs]
    have hx := (mem_body_face_iff ha I).2 ⟨h₁, h₂⟩
    refine ⟨x, hx, ?_⟩
    rw [blockSumCoordinates_apply, hx.2, hc, hs]

theorem blockSumCoordinates_homothety {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k + 1)
    (i : Fin (k + 1)) (a x : Coordinates n) (t : ℝ) :
    blockSumCoordinates I hI i (t • (x - a) + a) =
      t • (blockSumCoordinates I hI i x - blockSumCoordinates I hI i a) + blockSumCoordinates I hI i a := by
  simp only [blockSumCoordinates_apply]
  apply Prod.ext
  · simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  · apply Prod.ext <;> funext j <;> simp [dropCoordinate, faceCoordinates, restrictCoordinates]

theorem takeSuffix_Q_eq {n k l : ℕ} (a : Coordinates n) (h : k = l) (hk : k ≤ n) (hl : l ≤ n) :
    Q (takeSuffix a hk) = Q (takeSuffix a hl) := by
  subst l
  rfl

/-- The contribution of one supporting subset to the cone formula for `V`. -/
theorem volume_body_face_pyramid {n : ℕ} (a : Coordinates n) (ha : Sorted a)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    (volume (pyramid (0 : Coordinates n)
        (K a ∩ {x | (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)}))).toReal =
      (partialSum a n - partialSum a (n - I.card)) / (n : ℝ) *
        Q (takeSuffix a (card_finset_fin_le I)) * V (takePrefix a (Nat.sub_le n I.card)) := by
  let cap := partialSum a n - partialSum a (n - I.card)
  let F := K a ∩ {x | (∑ j ∈ I, x j) = cap}
  let k := I.card - 1
  have hI₀ : 0 < I.card := Finset.card_pos.2 hI
  have hIₙ : I.card ≤ n := card_finset_fin_le I
  have hk : I.card = k + 1 := by unfold k; omega
  have hkn : k + 1 ≤ n := hk ▸ hIₙ
  let i := Fin.last k
  let e := blockSumCoordinates I hk i
  let C := dropCoordinate i '' Perm (takeSuffix a hkn)
  let A := K (takePrefix a (Nat.sub_le n I.card))
  have hF : IsCompact F := (isCompact_K a).of_isClosed_subset
    ((isClosed_K a).inter (isClosed_eq (continuous_finsetSum I fun j _ => continuous_apply j) continuous_const))
    (fun _ hx => hx.1)
  have hB : IsCompact (C ×ˢ A) := (isCompact_chartImage _ i).prod (isCompact_K _)
  let : Measure.IsAddHaarMeasure (volume : Measure (Coordinates k × Coordinates (n - I.card))) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Coordinates k)).prod
      (volume : Measure (Coordinates (n - I.card))))
    infer_instance
  have hcap : 0 ≤ cap := subsetCap_nonneg ha.1 I
  have he₀ : e (0 : Coordinates n) = (0, (e (0 : Coordinates n)).2) := by
    apply Prod.ext
    · simp [e, blockSumCoordinates_apply]
    · rfl
  have hdim : (Module.finrank ℝ (Coordinates k × Coordinates (n - I.card)) : ℝ) + 1 = n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact_mod_cast (show k + (n - I.card) + 1 = n by omega)
  have hF' : e '' F = Prod.mk cap '' (C ×ˢ A) := blockSumCoordinates_image_body_face a ha.2 I hk i
  let P := pyramid (0 : Coordinates n) F
  have hP : IsCompact P := isCompact_pyramid _ hF
  have hP' := e.measurableSet_image.2 hP.measurableSet
  have hμ := (measurePreserving_blockSumCoordinates I hk i).measure_preimage hP'.nullMeasurableSet
  change volume (e ⁻¹' (e '' P)) = _ at hμ
  rw [e.injective.preimage_image, image_pyramid e (fun t x => blockSumCoordinates_homothety I hk i 0 x t),
    hF', he₀] at hμ
  change (volume P).toReal = _
  rw [hμ]
  change ((volume : Measure ℝ).prod (volume : Measure (Coordinates k × Coordinates (n - I.card)))
    (pyramid (0, (e 0).2) (Prod.mk cap '' (C ×ˢ A)))).toReal = _
  rw [volume_horizontal_pyramid hcap _ hB, sub_zero, hdim]
  change cap / (n : ℝ) * (((volume : Measure (Coordinates k)).prod volume) (C ×ˢ A)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, ← mul_assoc]
  have hQ : (volume C).toReal = Q (takeSuffix a hIₙ) :=
    (chartVolume_eq_Q _ i).trans (takeSuffix_Q_eq a hk.symm hkn hIₙ)
  rw [hQ]
  rfl

end

end SJA
