module

public import SJA.Auction.CellCharges
public import SJA.Auction.CellIntegrals
import SJA.BlockSections
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

private theorem continuous_cellCoordinates_fst {m : ℕ} (J : Finset (Fin m)) (e : ℝ) (he : e ≠ 0) :
    Continuous (fun x : Coordinates m => (cellCoordinates J e he x).1) := by
  apply continuous_pi
  intro j
  simp_rw [cellCoordinates_fst_apply]
  fun_prop

/-- A utility gap that decreases towards the top contributes at least its
top-face integral when weighted by the coordinate line charge. -/
theorem projection_integral_le_lineCharge {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {J : Finset (Fin (n + 1))} {i : Fin (n + 1)} (hi : i ∈ J) {ε : ℝ}
    (C : BodyCharges (takePrefix (s.entries (n + 1)) (card_finset_fin_le J)) ε)
    {F : Coordinates (n + 1) → ℝ} (hF : ContinuousOn F (unitCube (n + 1)))
    (hFone : ∀ x ∈ bundleCell (partialSum s.increments) J, F (Function.update x i 1) ≤ F x) :
    (∫ y in dropCoordinate i '' bundleCell (partialSum s.increments) J, F (fibrePoint i y 1)) ≤
      ∫ x in bundleCell (partialSum s.increments) J,
        F x * (e * C.charge (selectedIndex hi) (cellCoordinates J e (zero_lt_one.trans_le he).ne' x).1) := by
  let E := cellCoordinates J e (zero_lt_one.trans_le he).ne'
  let A := bundleCell (partialSum s.increments) J
  let B := K (takePrefix (s.entries (n + 1)) (card_finset_fin_le J))
  let T := dropCoordinate i '' A
  let L (x : Coordinates (n + 1)) := e * C.charge (selectedIndex hi) (E x).1
  have hA : IsCompact A := isCompact_bundleCell (partialSum s.increments) J
  have hAc : IsClosed A := isClosed_bundleCell (partialSum s.increments) J
  have hT : IsCompact T := hA.image (continuous_dropCoordinate i)
  have hEK : MapsTo (fun x => (E x).1) A B := by
    intro x hx
    change x ∈ bundleCell (partialSum s.increments) J at hx
    have hpre := cellCoordinates_preimage_product s ha he J (zero_lt_one.trans_le he).ne'
    rw [← hpre] at hx
    exact hx.1
  have hLc : ContinuousOn L A := ((C.continuousOn_charge (selectedIndex hi)).comp
    (continuous_cellCoordinates_fst J e _).continuousOn hEK).const_mul e
  have hL₀ (x : Coordinates (n + 1)) (hx : x ∈ A) : 0 ≤ L x :=
    mul_nonneg (zero_le_one.trans he) (C.charge_nonneg _ _ (hEK hx))
  have hFA : ContinuousOn F A := hF.mono fun _ hx => hx.1
  have hFL : ContinuousOn (fun x => F x * L x) A := hFA.mul hLc
  have hFibre := integral_fibre_sections hAc.measurableSet
    (hFL.integrableOn_compact hA) i
  have htop : MapsTo (fun y : Coordinates n => fibrePoint i y 1) T (unitCube (n + 1)) :=
    fun y hy => ((fibrePoint_top_mem_bundleCell_iff hi y).2 hy).1
  have hFC := hF.comp (continuous_fibrePoint i continuous_id continuous_const).continuousOn htop
  change (∫ y in T, F (fibrePoint i y 1)) ≤ ∫ x in A, F x * L x
  rw [hFibre.1, ← integral_indicator hT.measurableSet]
  apply integral_mono ((integrable_indicator_iff hT.measurableSet).2 (hFC.integrableOn_compact hT)) hFibre.2
  intro y
  let S : Set ℝ := (fun t => fibrePoint i y t) ⁻¹' A
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    let x := fibrePoint i y 1
    have hx : x ∈ A := (fibrePoint_top_mem_bundleCell_iff hi y).2 hy
    have hsc : IsClosed S := hAc.preimage (continuous_fibrePoint i continuous_const continuous_id)
    have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hsc fun t ht =>
      ((fibrePoint_mem_unitCube_iff i y t).1 ht.1).2
    have hnorm : (∫ t in S, L (fibrePoint i y t)) = 1 := by
      have hn := cell_charge_fibre_integral s ha he hi C hx
      dsimp only at hn
      simp_rw [update_eq_fibrePoint, show dropCoordinate i x = y from dropCoordinate_fibrePoint i y 1] at hn
      exact hn
    have hι : Continuous (fun t => fibrePoint i y t) := continuous_fibrePoint i continuous_const continuous_id
    have hL' := hLc.comp hι.continuousOn (show MapsTo (fun t => fibrePoint i y t) S A from fun _ h => h)
    have hF' := hFA.comp hι.continuousOn (show MapsTo (fun t => fibrePoint i y t) S A from fun _ h => h)
    calc
      F (fibrePoint i y 1) = ∫ t in S, F (fibrePoint i y 1) * L (fibrePoint i y t) := by
        rw [integral_const_mul, hnorm, mul_one]
      _ ≤ _ := setIntegral_mono_on ((hL'.const_mul _).integrableOn_compact hs)
        ((hF'.mul hL').integrableOn_compact hs) hsc.measurableSet (fun t ht => by
          have h₁ := hFone (fibrePoint i y t) ht
          rw [update_eq_fibrePoint, dropCoordinate_fibrePoint] at h₁
          exact mul_le_mul_of_nonneg_right h₁ (hL₀ _ ht))
  · have hs : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun t ht =>
      hy ⟨fibrePoint i y t, ht, dropCoordinate_fibrePoint i y t⟩
    rw [indicator_of_notMem hy]
    change 0 ≤ ∫ t in S, F (fibrePoint i y t) * L (fibrePoint i y t)
    rw [hs, setIntegral_empty]

private theorem integral_mul_profile_le {m : ℕ} {A : Set (Coordinates m)} (hA : IsCompact A)
    {F G : Coordinates m → ℝ} (hF : ContinuousOn F A) (hG : ContinuousOn G A)
    {R ε : ℝ} (hε : 0 ≤ ε) (hbound : ∀ x ∈ A, |F x| ≤ R)
    (hmax : ∀ x ∈ A, G x ≤ 1 + ε) (hmean : (∫ x in A, G x) = (volume A).toReal) :
    (∫ x in A, F x * G x) ≤ (∫ x in A, F x) + 2 * R * ε * (volume A).toReal := by
  have hFi : IntegrableOn F A volume := hF.integrableOn_compact hA
  have hGi : IntegrableOn G A volume := hG.integrableOn_compact hA
  have hCi : IntegrableOn (fun _ => (1 + 2 * ε)) A volume :=
    integrableOn_const (hA.measure_lt_top (μ := volume)).ne
  have hSub : IntegrableOn (fun x => 1 + 2 * ε - G x) A volume := hCi.sub hGi
  have hRi : IntegrableOn (fun x => R * (1 + 2 * ε - G x)) A volume := hSub.const_mul R
  calc
    (∫ x in A, F x * G x) ≤ ∫ x in A, F x + R * ((1 + 2 * ε) - G x) := by
      apply setIntegral_mono_on ((hF.mul hG).integrableOn_compact hA)
        (hFi.add hRi) hA.measurableSet
      intro x hx
      change F x * G x ≤ F x + R * (1 + 2 * ε - G x)
      have hb := abs_le.1 (hbound x hx)
      have hp := mul_le_mul_of_nonneg_right hb.2 hε
      have hn := mul_le_mul_of_nonneg_right (neg_le.1 hb.1) (sub_nonneg.2 (hmax x hx))
      linarith only [hp, hn]
    _ = _ := by
      rw [integral_add hFi hRi, integral_const_mul,
        integral_sub hCi hGi, setIntegral_const, hmean, smul_eq_mul]
      change _ + R * ((volume A).toReal * (1 + 2 * ε) - (volume A).toReal) = _
      ring

/-- Summing the fibre bounds on a cell and using the mean of its normalized
profile gives the required cell estimate for a signed utility gap. -/
theorem sum_projection_integral_le_cell {a : ℕ → ℝ} {e : ℝ} {n : ℕ}
    (s : PricePathSolution a e (n + 1)) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (J : Finset (Fin (n + 1))) {ε R : ℝ} (hε : 0 ≤ ε)
    (C : BodyCharges (takePrefix (s.entries (n + 1)) (card_finset_fin_le J)) ε)
    {F : Coordinates (n + 1) → ℝ} (hF : ContinuousOn F (unitCube (n + 1)))
    (hR : ∀ x ∈ unitCube (n + 1), |F x| ≤ R)
    (hFone : ∀ i ∈ J, ∀ x ∈ bundleCell (partialSum s.increments) J, F (Function.update x i 1) ≤ F x) :
    (∑ i ∈ J, ∫ y in dropCoordinate i '' bundleCell (partialSum s.increments) J, F (fibrePoint i y 1)) ≤
      e * ((∫ x in bundleCell (partialSum s.increments) J, F x) +
        2 * R * ε * (volume (bundleCell (partialSum s.increments) J)).toReal) := by
  classical
  let A := bundleCell (partialSum s.increments) J
  let E := cellCoordinates J e (zero_lt_one.trans_le he).ne'
  let G (x : Coordinates (n + 1)) := C.profile (E x).1
  let L (i : Fin (n + 1)) (x : Coordinates (n + 1)) :=
    if hi : i ∈ J then F x * (e * C.charge (selectedIndex hi) (E x).1) else 0
  have hA := isCompact_bundleCell (partialSum s.increments) J
  have hFA : ContinuousOn F A := hF.mono fun _ hx => hx.1
  have hpre := cellCoordinates_preimage_product s ha he J (zero_lt_one.trans_le he).ne'
  have hMap : MapsTo (fun x => (E x).1) A (K (takePrefix (s.entries (n + 1)) (card_finset_fin_le J))) := by
    intro x hx
    change x ∈ bundleCell (partialSum s.increments) J at hx
    rw [← hpre] at hx
    exact hx.1
  have hEc := continuous_cellCoordinates_fst J e (zero_lt_one.trans_le he).ne'
  have hG := C.continuousOn_profile.comp hEc.continuousOn hMap
  have hL (i : Fin (n + 1)) (hi : i ∈ J) : ContinuousOn (L i) A := by
    simp only [L, dite_eq_left hi]
    exact hFA.mul (((C.continuousOn_charge (selectedIndex hi)).comp hEc.continuousOn hMap).const_mul e)
  have hmean : (∫ x in A, G x) = (volume A).toReal := by
    change (∫ x in A, C.profile (E x).1) = (volume A).toReal
    rw [integral_cellCoordinates_fst s ha he J _, C.profile_integral]
    have hconst := integral_cellCoordinates_fst s ha he J (zero_lt_one.trans_le he).ne' (fun _ => 1)
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at hconst
    exact hconst.symm
  calc
    (∑ i ∈ J, ∫ y in dropCoordinate i '' A, F (fibrePoint i y 1)) ≤ ∑ i ∈ J, ∫ x in A, L i x := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [L, dite_eq_left hi] using projection_integral_le_lineCharge s ha he hi C hF (hFone i hi)
    _ = e * (∫ x in A, F x * G x) := by
      rw [← integral_finsetSum J (fun i hi => (hL i hi).integrableOn_compact hA), ← integral_const_mul]
      apply setIntegral_congr_fun hA.measurableSet
      intro x hx
      let H (j : Fin J.card) := C.charge j (E x).1
      have hsum : (∑ i ∈ J, L i x) = ∑ j : Fin J.card, F x * (e * H j) := by
        conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        have hj : (J.orderEmbOfFin rfl).toEmbedding j ∈ J := ((J.orderIsoOfFin rfl) j).property
        have heq : selectedIndex hj = j := (J.orderIsoOfFin rfl).symm_apply_apply j
        simp only [L, dite_eq_left hj, heq, H]
      change (∑ i ∈ J, L i x) = e * (F x * G x)
      rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
      change F x * (e * (∑ j, C.charge j (E x).1)) = e * (F x * G x)
      rw [C.charge_sum _ (hMap hx)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mul_profile_le hA hFA hG hε (fun _ hx => hR _ hx.1) (fun _ hx => C.profile_le _ (hMap hx)) hmean)
      (zero_le_one.trans he)

end

end SJA.Auction
