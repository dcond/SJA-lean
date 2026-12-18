module

public import SJA.Auction.CellFactors
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- The change from buyer coordinates to distances from the top faces. -/
def selectedCellCoordinates (n : ℕ) (e : ℝ) (he : e ≠ 0) : Coordinates n ≃ᵐ Coordinates n where
  toFun u := e • reflectedPoint 1 u
  invFun u := fun i => 1 - u i / e
  left_inv u := by
    funext i
    change 1 - e * (1 - u i) / e = u i
    field_simp
    ring
  right_inv u := by
    funext i
    change e * (1 - (1 - u i / e)) = u i
    field_simp
    ring
  measurable_toFun := (measurable_const.smul measurable_id).comp (measurePreserving_reflectedPoint n 1).measurable
  measurable_invFun := Measurable.of_eval fun i => by
    change Measurable (fun u : Coordinates n => 1 - u i / e)
    fun_prop

def cellCoordinates {m : ℕ} (J : Finset (Fin m)) (e : ℝ) (he : e ≠ 0) :
    Coordinates m ≃ᵐ Coordinates J.card × Coordinates (m - J.card) :=
  (faceCoordinatesEquiv J).trans ((selectedCellCoordinates J.card e he).prodCongr (MeasurableEquiv.refl _))

theorem cellCoordinates_symm_apply {m : ℕ} (J : Finset (Fin m)) (e : ℝ) (he : e ≠ 0)
    (u : Coordinates J.card) (z : Coordinates (m - J.card)) :
    (cellCoordinates J e he).symm (u, z) =
      blockPoint J (complementIndexEquiv J) (fun i => 1 - u i / e) z := by
  exact (blockPoint_eq_symm_blockCoordinatesEquiv J (complementIndexEquiv J) _ z).symm

theorem cellCoordinates_fst_apply {m : ℕ} (J : Finset (Fin m)) (e : ℝ) (he : e ≠ 0)
    (x : Coordinates m) (j : Fin J.card) :
    (cellCoordinates J e he x).1 j = e * (1 - x (J.orderEmbOfFin rfl j)) := by
  change e * (1 - ((faceCoordinatesEquiv J) x).1 j) = _
  rw [faceCoordinatesEquiv_apply]
  rfl

theorem cellCoordinates_snd_apply {m : ℕ} (J : Finset (Fin m)) (e : ℝ) (he : e ≠ 0)
    (x : Coordinates m) (j : Fin (m - J.card)) :
    (cellCoordinates J e he x).2 j = x ((complementIndexEquiv J).symm j).val := by
  change ((faceCoordinatesEquiv J) x).2 j = _
  rw [faceCoordinatesEquiv_apply]
  rfl

theorem cellCoordinates_preimage_product {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin m)) (he₀ : e ≠ 0) :
    (cellCoordinates J e he₀) ⁻¹' (K (takePrefix (s.entries m) (card_finset_fin_le J)) ×ˢ
      outsideCell (partialSum s.increments) J) = bundleCell (partialSum s.increments) J := by
  ext x
  let E := cellCoordinates J e he₀
  have h := blockPoint_mem_bundleCell_iff s ha he J (E x).1 (E x).2
  rw [← cellCoordinates_symm_apply J e he₀, Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at h
  exact h.symm

private theorem map_selectedCellCoordinates (n : ℕ) {e : ℝ} (he : 0 < e) :
    Measure.map (selectedCellCoordinates n e he.ne') volume =
      ENNReal.ofReal (e ^ n)⁻¹ • (volume : Measure (Coordinates n)) := by
  let R := reflectedPoint (n := n) 1
  have hR := measurePreserving_reflectedPoint n 1
  have hs : Measurable (fun u : Coordinates n => e • u) := by fun_prop
  change Measure.map ((fun u : Coordinates n => e • u) ∘ R) _ = _
  rw [← Measure.map_map hs (show Measurable R from hR.measurable), show Measure.map R volume = _ from hR.map_eq,
    Measure.map_addHaar_smul _ he.ne', Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    abs_of_nonneg (inv_nonneg.2 (pow_nonneg he.le n))]

theorem map_cellCoordinates {m : ℕ} (J : Finset (Fin m)) {e : ℝ} (he : 0 < e) :
    Measure.map (cellCoordinates J e he.ne') volume = ENNReal.ofReal (e ^ J.card)⁻¹ •
      ((volume : Measure (Coordinates J.card)).prod (volume : Measure (Coordinates (m - J.card)))) := by
  let L := selectedCellCoordinates J.card e he.ne'
  let F := faceCoordinatesEquiv J
  have hF := measurePreserving_faceCoordinates J
  have hR : (cellCoordinates J e he.ne' : Coordinates m → _) = Prod.map L id ∘ F := rfl
  rw [hR, ← Measure.map_map (L.measurable.prodMap measurable_id) F.measurable, hF.map_eq,
    ← Measure.map_prod_map _ _ L.measurable measurable_id, Measure.map_id,
    map_selectedCellCoordinates J.card he, Measure.prod_smul_left]

theorem integral_cellCoordinates_fst {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin m)) (he₀ : e ≠ 0) (f : Coordinates J.card → ℝ) :
    (∫ x in bundleCell (partialSum s.increments) J, f (cellCoordinates J e he₀ x).1) =
      (e ^ J.card)⁻¹ * ((∫ u in K (takePrefix (s.entries m) (card_finset_fin_le J)), f u) *
        (volume (outsideCell (partialSum s.increments) J)).toReal) := by
  let E := cellCoordinates J e he₀
  let A := bundleCell (partialSum s.increments) J
  let B := K (takePrefix (s.entries m) (card_finset_fin_le J))
  let O := outsideCell (partialSum s.increments) J
  have hA := (isClosed_bundleCell (partialSum s.increments) J).measurableSet
  have hB := (isClosed_K (takePrefix (s.entries m) (card_finset_fin_le J))).measurableSet
  have hO := (isCompact_outsideCell (partialSum s.increments) J).measurableSet
  have hmap := map_cellCoordinates J (zero_lt_one.trans_le he)
  have hpre : E ⁻¹' (B ×ˢ O) = A := cellCoordinates_preimage_product s ha he J he₀
  have heq : (fun x => A.indicator (fun x => f (E x).1) x) =
      (fun v : Coordinates J.card × Coordinates (m - J.card) =>
        B.indicator f v.1 * O.indicator (fun _ => (1 : ℝ)) v.2) ∘ E := by
    funext x
    rw [← hpre]
    by_cases hx : (E x).1 ∈ B <;> by_cases hy : (E x).2 ∈ O <;> simp [hx, hy]
  rw [← integral_indicator hA]
  change (∫ x, A.indicator (fun x => f (E x).1) x) = _
  rw [heq]
  change (∫ x, B.indicator f (E x).1 * O.indicator (fun _ => (1 : ℝ)) (E x).2) = _
  rw [← E.measurableEmbedding.integral_map (fun v => B.indicator f v.1 * O.indicator (fun _ => (1 : ℝ)) v.2),
    show Measure.map E volume = _ from hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (zero_le_one.trans he) _)),
    smul_eq_mul, integral_prod_mul, integral_indicator hB, integral_indicator hO, setIntegral_const,
    smul_eq_mul, mul_one]
  rfl

end

end SJA.Auction
