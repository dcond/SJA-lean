module

public import SJA.Auction.CellMeasure
public import SJA.Auction.NullCells
import SJA.BlockSections
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace SJA.Auction

noncomputable section

/-- The line charges of a feasible zero, with each fibre written using coordinate update. -/
structure BodyCharges {r : ℕ} (b : Coordinates r) (ε : ℝ) where
  profile : Coordinates r → ℝ
  charge : Fin r → Coordinates r → ℝ
  continuousOn_profile : ContinuousOn profile (K b)
  continuousOn_charge : ∀ j, ContinuousOn (charge j) (K b)
  profile_le : ∀ x ∈ K b, profile x ≤ 1 + ε
  charge_nonneg : ∀ j, ∀ x ∈ K b, 0 ≤ charge j x
  charge_sum : ∀ x ∈ K b, (∑ j, charge j x) = profile x
  charge_fibre : ∀ x ∈ K b, ∀ j,
    (∫ t in (fun t => Function.update x j t) ⁻¹' K b, charge j (Function.update x j t)) = 1
  profile_integral : (∫ x in K b, profile x) = V b

theorem exists_bodyCharges {r : ℕ} {b : Coordinates r} (hr : 0 < r) (hb : Feasible b)
    (hb₀ : ∀ j, 0 < b j) (hzero : D b = 0) {ε : ℝ} (hε : 0 < ε) : Nonempty (BodyCharges b ε) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨τ₀, hτ₀, hbound⟩ := limsup_max_charge_le_one hb (hb₀ 0) hε
    obtain ⟨τ, hτ, hτ'⟩ := exists_between hτ₀
    obtain ⟨C⟩ := line_charges hb.1 (hb₀ 0) hτ
    refine ⟨⟨C.G, C.charge, C.continuousOn_G, C.continuousOn_charge, hbound τ hτ hτ' C,
      C.charge_nonneg, C.charge_sum, ?_, (charge_integral C).trans (sub_eq_zero.1 hzero).symm⟩⟩
    intro x hx j
    have hy : dropCoordinate j x ∈ dropCoordinate j '' K b := mem_image_of_mem _ hx
    have hl : 0 ≤ fibreLength b (dropCoordinate j x) := by
      have h := (mem_K_insertNth_iff hy (x j)).1 (by
        change fibrePoint j (dropCoordinate j x) (x j) ∈ K b
        rw [← update_eq_fibrePoint, Function.update_eq_self]
        exact hx)
      exact h.1.trans h.2
    simp_rw [update_eq_fibrePoint]
    have hI : (fun t => fibrePoint j (dropCoordinate j x) t) ⁻¹' K b =
        Icc 0 (fibreLength b (dropCoordinate j x)) := Set.ext fun t => mem_K_insertNth_iff hy t
    rw [hI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
    exact C.fibre_integral j _ hy

/-- The position of a selected coordinate in its block. -/
def selectedIndex {m : ℕ} {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J) : Fin J.card :=
  (J.orderIsoOfFin rfl).symm ⟨i, hi⟩

@[simp] theorem orderEmbOfFin_selectedIndex {m : ℕ} {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J) :
    J.orderEmbOfFin rfl (selectedIndex hi) = i :=
  congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

theorem cellCoordinates_update {m : ℕ} {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {e : ℝ} (he : e ≠ 0) (x : Coordinates m) (t : ℝ) :
    cellCoordinates J e he (Function.update x i t) =
      (Function.update (cellCoordinates J e he x).1 (selectedIndex hi) (e * (1 - t)),
        (cellCoordinates J e he x).2) := by
  apply Prod.ext <;> funext j
  · simp only [cellCoordinates_fst_apply]
    by_cases hj : j = selectedIndex hi
    · subst j
      rw [orderEmbOfFin_selectedIndex, Function.update_self, Function.update_self]
    · have hj' : J.orderEmbOfFin rfl j ≠ i := by
        intro h
        exact hj ((J.orderEmbOfFin rfl).injective (h.trans (orderEmbOfFin_selectedIndex hi).symm))
      rw [Function.update_of_ne hj, Function.update_of_ne hj', cellCoordinates_fst_apply]
  · simp only [cellCoordinates_snd_apply]
    have hne : ((complementIndexEquiv J).symm j).val ≠ i := by
      intro h
      have hn := ((complementIndexEquiv J).symm j).property
      rw [h] at hn
      exact hn hi
    exact Function.update_of_ne hne _ _

private theorem integral_affine_fibre {e : ℝ} (he : 0 < e) {A : Set ℝ} (hA : MeasurableSet A)
    (f : ℝ → ℝ) : (∫ t in (fun t : ℝ => e * (1 - t)) ⁻¹' A, e * f (e * (1 - t))) = ∫ t in A, f t := by
  let g (t : ℝ) := e * (1 - t)
  have hR := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hg : Measurable g := (measurable_const.mul measurable_id).comp hR.measurable
  have hginj : Function.Injective g := by
    intro x y h
    have heq := (mul_right_inj' he.ne').1 h
    linarith only [heq]
  have hcont : Continuous g := by dsimp only [g]; fun_prop
  have hmb : MeasurableEmbedding g := hcont.measurableEmbedding hginj
  have hmap : Measure.map g volume = ENNReal.ofReal e⁻¹ • volume := by
    have hs : Measurable (fun t : ℝ => e * t) := by fun_prop
    change Measure.map ((fun t : ℝ => e * t) ∘ fun t => 1 - t) volume = _
    rw [← Measure.map_map hs hR.measurable, hR.map_eq,
      Real.map_volume_mul_left he.ne', abs_of_nonneg (inv_nonneg.2 he.le)]
  rw [← integral_indicator (hg hA)]
  have heq : (g ⁻¹' A).indicator (fun t => e * f (g t)) =
      fun t => e * A.indicator f (g t) := by
    funext t
    by_cases ht : g t ∈ A <;> simp [ht]
  change (∫ t, (g ⁻¹' A).indicator (fun t => e * f (g t)) t) = _
  rw [heq, integral_const_mul, ← hmb.integral_map, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 he.le), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ he.ne', one_mul, integral_indicator hA]

/-- The scale factor preserves the unit mass of each selected line charge in
buyer coordinates. -/
theorem cell_charge_fibre_integral {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J) {ε : ℝ}
    (C : BodyCharges (takePrefix (s.entries m) (card_finset_fin_le J)) ε)
    {x : Coordinates m} (hx : x ∈ bundleCell (partialSum s.increments) J) :
    let E := cellCoordinates J e (zero_lt_one.trans_le he).ne'
    (∫ t in (fun t => Function.update x i t) ⁻¹' bundleCell (partialSum s.increments) J,
      e * C.charge (selectedIndex hi) (E (Function.update x i t)).1) = 1 := by
  dsimp only
  let E := cellCoordinates J e (zero_lt_one.trans_le he).ne'
  let B := K (takePrefix (s.entries m) (card_finset_fin_le J))
  let O := outsideCell (partialSum s.increments) J
  let u := (E x).1
  let z := (E x).2
  let k := selectedIndex hi
  have hpre : E ⁻¹' (B ×ˢ O) = bundleCell (partialSum s.increments) J :=
    cellCoordinates_preimage_product s ha he J _
  have hx' : E x ∈ B ×ˢ O := by rwa [← hpre] at hx
  let A := (fun t => Function.update u k t) ⁻¹' B
  have hA : MeasurableSet A := (continuous_pi fun j => by
    by_cases hj : j = k
    · subst j
      simpa only [Function.update_self] using (continuous_id' : Continuous (fun t : ℝ => t))
    · simp [Function.update_of_ne hj, continuous_const]).measurable (isClosed_K _).measurableSet
  have heq : (fun t => Function.update x i t) ⁻¹' bundleCell (partialSum s.increments) J =
      (fun t : ℝ => e * (1 - t)) ⁻¹' A := by
    ext t
    simp only [mem_preimage, ← hpre, E, cellCoordinates_update hi, mem_prod]
    exact and_iff_left hx'.2
  change (∫ t in (fun t => Function.update x i t) ⁻¹' bundleCell (partialSum s.increments) J,
    e * C.charge k (E (Function.update x i t)).1) = 1
  rw [heq]
  have hfun (t : ℝ) : (E (Function.update x i t)).1 = Function.update u k (e * (1 - t)) :=
    congrArg Prod.fst (cellCoordinates_update hi _ x t)
  simp_rw [hfun]
  rw [integral_affine_fibre (zero_lt_one.trans_le he) hA (fun t => C.charge k (Function.update u k t))]
  exact C.charge_fibre u hx'.1 k

end

end SJA.Auction
