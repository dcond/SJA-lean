module

public import SJA.Auction.CoordinateShares
public import SJA.Auction.CellMatching
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

private theorem quasiMeasurePreserving_select {j m : ℕ} (ι : Fin j ↪ Fin m) :
    QuasiMeasurePreserving (fun x : Coordinates m => fun k => x (ι k)) volume volume := by
  let S := Set.range ι
  let e := Equiv.ofInjective ι ι.injective
  let F := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (· ∈ S)
  let G := MeasurableEquiv.piCongrLeft (fun _ : Fin j => ℝ) e.symm
  have hF : MeasurePreserving F (volume : Measure (Coordinates m))
      ((volume : Measure (S → ℝ)).prod (volume : Measure ({i : Fin m // i ∉ S} → ℝ))) :=
    by
      have hI : (Subtype.fintype (fun x : Fin m => x ∈ S)) = (inferInstance : Fintype S) :=
        Subsingleton.elim _ _
      have h := measurePreserving_piEquivPiSubtypeProd (fun _ => (volume : Measure ℝ)) (· ∈ S)
      rw [hI] at h
      simpa only [volume_pi] using h
  have hG : MeasurePreserving G (volume : Measure (S → ℝ)) volume :=
    volume_measurePreserving_piCongrLeft _ e.symm
  have h := hG.quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_fst.comp hF.quasiMeasurePreserving)
  have heq : G ∘ Prod.fst ∘ F = (fun x : Coordinates m => fun k => x (ι k)) := by
    funext x k
    change G (fun l : S => x l.val) k = _
    have hval := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : Fin j => ℝ)
      (fun l : S => x l.val) (e k)
    change G (fun l : S => x l.val) (e.symm (e k)) = _ at hval
    have hv : (e k).val = ι k := rfl
    simpa only [Equiv.symm_apply_apply, hv] using hval
  rwa [heq] at h

private theorem quasiMeasurePreserving_shortfall {j m : ℕ} (ι : Fin j ↪ Fin m)
    {e : ℝ} (he : e ≠ 0) :
    QuasiMeasurePreserving (fun x : Coordinates m => fun k => e * (1 - x (ι k))) volume volume := by
  let R := reflectedPoint (n := j) 1
  change QuasiMeasurePreserving ((fun x : Coordinates j => e • x) ∘ R ∘ fun (x : Coordinates m) k => x (ι k)) volume volume
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (Coordinates j)) he).comp
    ((measurePreserving_reflectedPoint j 1).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_select ι))

private theorem fibre_share_affine {e : ℝ} (he : 0 < e) {S : Set ℝ} (hS : MeasurableSet S)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ENNReal.ofReal e * (∫⁻ t in (fun t => e * (1 - t)) ⁻¹' S, w (e * (1 - t))) =
      ∫⁻ t in S, w t := by
  let g (t : ℝ) := e * (1 - t)
  have hR : MeasurePreserving (fun t : ℝ => 1 - t) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)
  have hg : Measurable g := (measurable_const.mul measurable_id).comp hR.measurable
  have hmap : Measure.map g volume = ENNReal.ofReal e⁻¹ • volume := by
    have hs : Measurable (fun t : ℝ => e * t) := by fun_prop
    change Measure.map ((fun t : ℝ => e * t) ∘ fun t => 1 - t) volume = _
    rw [← Measure.map_map hs hR.measurable, hR.map_eq,
      Real.map_volume_mul_left he.ne', abs_of_nonneg (inv_nonneg.2 he.le)]
  change ENNReal.ofReal e * (∫⁻ t in g ⁻¹' S, w (g t)) = _
  rw [← lintegral_indicator (hg hS)]
  have hcomp : (g ⁻¹' S).indicator (w ∘ g) = S.indicator w ∘ g := by
    funext t
    rw [Set.indicator_comp_right]
    rfl
  change ENNReal.ofReal e * (∫⁻ t, (g ⁻¹' S).indicator (w ∘ g) t) = _
  rw [hcomp]
  change ENNReal.ofReal e * (∫⁻ t, S.indicator w (g t)) = _
  rw [← lintegral_map (hw.indicator hS) hg, hmap, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul he.le, mul_inv_cancel₀ he.ne', ENNReal.ofReal_one,
    one_mul, lintegral_indicator hS]

private def boughtShortfalls {m k : ℕ} (J : Finset (Fin m)) (hk : J.card = k)
    (e : ℝ) (x : Coordinates m) : Coordinates k :=
  fun i => e * (1 - x (J.orderEmbOfFin hk i))

private theorem boughtShortfalls_cell {m k : ℕ} {d : Coordinates m}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {e : ℝ} (he : 0 < e)
    (J : Finset (Fin m)) (hk : J.card = k) (x : Coordinates m) :
    x ∈ bundleCell (partialSum d) J ↔
      boughtShortfalls J hk e x ∈ K (takePrefix (shortfallEntries e d) (hk ▸ card_finset_fin_le J)) ∧
      (cellCoordinates J e he.ne' x).2 ∈ outsideCell (partialSum d) J := by
  cases hk
  let F := cellCoordinates J e he.ne'
  have h := blockPoint_mem_bundleCell_iff_of_discounts d hd₀ hd he J (F x).1 (F x).2
  rw [← cellCoordinates_symm_apply J e he.ne', Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at h
  have hshort : boughtShortfalls J rfl e x = (F x).1 :=
    funext fun i => (cellCoordinates_fst_apply J e he.ne' x i).symm
  rwa [hshort]

private theorem boughtShortfalls_update {m k : ℕ} (J : Finset (Fin m)) (hk : J.card = k)
    (e : ℝ) (x : Coordinates m) (i : Fin k) (t : ℝ) :
    boughtShortfalls J hk e (Function.update x (J.orderEmbOfFin hk i) t) =
      Function.update (boughtShortfalls J hk e x) i (e * (1 - t)) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [boughtShortfalls]
  · simp [boughtShortfalls, Function.update_of_ne, hj, (J.orderEmbOfFin hk).injective.ne hj]

private theorem omittedCoordinates_update {m : ℕ} {J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J)
    {e : ℝ} (he : e ≠ 0) (x : Coordinates m) (t : ℝ) :
    (cellCoordinates J e he (Function.update x i t)).2 = (cellCoordinates J e he x).2 :=
  by rw [cellCoordinates_update hi he x t]

private theorem quasiMeasurePreserving_face_shortfalls {n j : ℕ} (J : Finset (Fin (n + 1)))
    (hk : J.card = j + 1) {e : ℝ} (he : e ≠ 0) (k : Fin (j + 1)) :
    QuasiMeasurePreserving (fun y : Coordinates n =>
      dropCoordinate k (boughtShortfalls J hk e (fibrePoint (J.orderEmbOfFin hk k) y 1))) volume volume := by
  let i := J.orderEmbOfFin hk k
  let E := finSuccAboveEquiv i
  let hEmb (l : Fin j) : {r : Fin (n + 1) // r ≠ i} :=
    ⟨J.orderEmbOfFin hk (k.succAbove l), (J.orderEmbOfFin hk).injective.ne (Fin.succAbove_ne _ _)⟩
  let I : Fin j ↪ Fin n :=
    ⟨fun l => E.symm (hEmb l), fun a b h => by
      have hv := congrArg (fun z : {r : Fin (n + 1) // r ≠ i} => z.val) (E.symm.injective h)
      change J.orderEmbOfFin hk (k.succAbove a) = J.orderEmbOfFin hk (k.succAbove b) at hv
      exact Fin.succAbove_right_injective ((J.orderEmbOfFin hk).injective hv)⟩
  have h := quasiMeasurePreserving_shortfall I he
  convert h using 1
  funext y l
  change e * (1 - fibrePoint i y 1 (hEmb l).val) = e * (1 - y (I l))
  have hindex : i.succAbove (I l) = (hEmb l).val :=
    congrArg Subtype.val (E.apply_symm_apply (hEmb l))
  rw [← hindex, fibrePoint_apply_succAbove]

private theorem lift_fibreShares {n j : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {e : ℝ} (he : 0 < e)
    (J : Finset (Fin (n + 1))) (hk : J.card = j + 1) (k : Fin (j + 1))
    {w : Coordinates (j + 1) → ℝ≥0∞} (hw : Measurable w)
    (hshare : let B := K (takePrefix (shortfallEntries e d) (hk ▸ card_finset_fin_le J))
      fibreShare B k w =ᵐ[(volume : Measure (Coordinates j))] (dropCoordinate k '' B).indicator 1) :
    let A := bundleCell (partialSum d) J
    let i := J.orderEmbOfFin hk k
    (fun y => ENNReal.ofReal e * fibreShare A i (w ∘ boughtShortfalls J hk e) y)
      =ᵐ[(volume : Measure (Coordinates n))] (dropCoordinate i '' A).indicator 1 := by
  let A := bundleCell (partialSum d) J
  let B := K (takePrefix (shortfallEntries e d) (hk ▸ card_finset_fin_le J))
  let i := J.orderEmbOfFin hk k
  let g := boughtShortfalls J hk e
  let F := cellCoordinates J e he.ne'
  have hi : i ∈ J := ((J.orderIsoOfFin hk) k).property
  have hqmp := quasiMeasurePreserving_face_shortfalls J hk he.ne' k
  filter_upwards [hqmp.ae hshare] with y hy
  let x := fibrePoint i y 1
  let v := dropCoordinate k (g x)
  let R := (fun s : ℝ => fibrePoint k v s) ⁻¹' B
  have hbuyer (t : ℝ) : fibrePoint i y t = Function.update x i t := by
    rw [update_eq_fibrePoint, show dropCoordinate i x = y from dropCoordinate_fibrePoint i y 1]
  have hval (t : ℝ) : g (fibrePoint i y t) = fibrePoint k v (e * (1 - t)) := by
    rw [hbuyer, show g (Function.update x i t) =
      Function.update (g x) k (e * (1 - t)) from boughtShortfalls_update J hk e x k t,
      update_eq_fibrePoint]
  have hcell (t : ℝ) : fibrePoint i y t ∈ A ↔
      fibrePoint k v (e * (1 - t)) ∈ B ∧ (F x).2 ∈ outsideCell (partialSum d) J := by
    have h := boughtShortfalls_cell hd₀ hd he J hk (fibrePoint i y t)
    change fibrePoint i y t ∈ A ↔ g (fibrePoint i y t) ∈ B ∧
      (F (fibrePoint i y t)).2 ∈ outsideCell (partialSum d) J at h
    rw [hval, hbuyer t, show (F (Function.update x i t)).2 = (F x).2 from
      omittedCoordinates_update hi he.ne' x t] at h
    rw [hbuyer t]
    exact h
  change ENNReal.ofReal e * fibreShare A i (w ∘ g) y = (dropCoordinate i '' A).indicator 1 y
  by_cases hout : (F x).2 ∈ outsideCell (partialSum d) J
  · have hset : (fun t : ℝ => fibrePoint i y t) ⁻¹' A = (fun t => e * (1 - t)) ⁻¹' R := by
      ext t
      exact (hcell t).trans (and_iff_left hout)
    have hB : IsCompact B := isCompact_K _
    have hR : MeasurableSet R := by
      have hm : Measurable (fun s : ℝ => fibrePoint k v s) :=
        (continuous_fibrePoint k continuous_const continuous_id).measurable
      exact hm hB.measurableSet
    have hwR : Measurable (fun s : ℝ => w (fibrePoint k v s)) :=
      hw.comp (continuous_fibrePoint k continuous_const continuous_id).measurable
    have hP : y ∈ dropCoordinate i '' A ↔ v ∈ dropCoordinate k '' B := by
      constructor
      · rintro ⟨z, hz, hz'⟩
        have hzrepr : fibrePoint i y (z i) = z := by
          rw [← hz', ← update_eq_fibrePoint]
          simp
        have h := ((hcell (z i)).1 (hzrepr.symm ▸ hz)).1
        exact ⟨_, h, dropCoordinate_fibrePoint _ _ _⟩
      · rintro ⟨z, hz, hz'⟩
        let t := 1 - z k / e
        have ht : e * (1 - t) = z k := by dsimp [t]; field_simp; ring
        have hkz : fibrePoint k v (e * (1 - t)) = z := by
          rw [← hz', ht, ← update_eq_fibrePoint]
          simp
        exact ⟨_, (hcell t).2 ⟨hkz.symm ▸ hz, hout⟩, dropCoordinate_fibrePoint _ _ _⟩
    unfold fibreShare
    rw [hset]
    simp_rw [Function.comp_apply, hval]
    rw [fibre_share_affine he hR hwR]
    change fibreShare B k w v = _
    have hyv : fibreShare B k w v = (dropCoordinate k '' B).indicator 1 v := hy
    rw [hyv]
    by_cases hv : v ∈ dropCoordinate k '' B <;> simp [hv, hP]
  · have hempty : (fun t : ℝ => fibrePoint i y t) ⁻¹' A = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun t ht => hout ((hcell t).1 ht).2
    have hnot : y ∉ dropCoordinate i '' A := by
      rintro ⟨z, hz, hz'⟩
      have hzrepr : fibrePoint i y (z i) = z := by
        rw [← hz', ← update_eq_fibrePoint]
        simp
      exact hout ((hcell (z i)).1 (hzrepr.symm ▸ hz)).2
    rw [Set.indicator_of_notMem hnot, fibreShare, hempty, setLIntegral_empty, mul_zero]

/-- Lift a matching of the shortfalls to buyer pairs, keeping omitted
values fixed and restoring the density of the full market. -/
theorem exists_cell_matching_of_projection {n j : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {e : ℝ} (he : 0 < e)
    (J : Finset (Fin (n + 1))) (hk : J.card = j + 1)
    (hplan : CoordinatePlan (K (takePrefix (shortfallEntries e d) (hk ▸ card_finset_fin_le J))) 1) :
    ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsFiniteMeasure γ ∧
      γ (cellPairs (partialSum d) J)ᶜ = 0 ∧
      γ.map Prod.fst = cellArea (partialSum d) J ∧
      γ.map Prod.snd = ENNReal.ofReal e • volume.restrict (bundleCell (partialSum d) J) := by
  classical
  let q := partialSum d
  let A := bundleCell q J
  let B := K (takePrefix (shortfallEntries e d) (hk ▸ card_finset_fin_le J))
  let emb := J.orderEmbOfFin hk
  let g := boughtShortfalls J hk e
  let μ : Measure (Coordinates (n + 1)) := volume.restrict A
  let c := ENNReal.ofReal e
  have hA := isCompact_bundleCell q J
  have hB : IsCompact B := isCompact_K _
  have hi (k : Fin (j + 1)) : emb k ∈ J := ((J.orderIsoOfFin hk) k).property
  obtain ⟨w, hw, hsum, hfibre⟩ := (coordinatePlan_iff_fibreShares hB ENNReal.one_ne_top).1 hplan
  simp only [one_smul, one_mul] at hsum hfibre
  have hgVol := quasiMeasurePreserving_shortfall emb.toEmbedding he.ne'
  have hg : Measurable g := Measurable.of_eval fun k =>
    measurable_const.mul (measurable_const.sub (measurable_pi_apply (emb k)))
  let L (k : Fin (j + 1)) : Coordinates (n + 1) → ℝ≥0∞ := fun x => c * w k (g x)
  let θ (k : Fin (j + 1)) := μ.withDensity (L k)
  let G (k : Fin (j + 1)) := (θ k).map (linePair (emb k))
  have hL (k : Fin (j + 1)) : Measurable (L k) := measurable_const.mul ((hw k).comp hg)
  have hsum' : ∀ᵐ x ∂μ, ∑ k, L k x = c := by
    have hsum'' : ∀ᵐ u ∂(volume : Measure (Coordinates (j + 1))), u ∈ B → ∑ k, w k u = 1 :=
      (ae_restrict_iff' hB.measurableSet).1 hsum
    filter_upwards [ae_mono Measure.restrict_le_self (hgVol.ae hsum''),
      ae_restrict_mem hA.measurableSet (μ := volume)] with x h hx
    change g x ∈ B → (∑ k, w k (g x)) = 1 at h
    change ∑ k, c * w k (g x) = c
    rw [← Finset.mul_sum, h ((boughtShortfalls_cell hd₀ hd he J hk x).1 hx).1, mul_one]
  have hθsum : (∑ k, θ k) = c • μ := by
    change (∑ k, μ.withDensity (L k)) = _
    rw [sum_withDensity μ L hL, withDensity_congr_ae hsum', withDensity_const]
  have hproject (k : Fin (j + 1)) : (θ k).map (dropCoordinate (emb k)) =
      volume.restrict (dropCoordinate (emb k) '' A) := by
    have h := lift_fibreShares hd₀ hd he J hk k (hw k) (hfibre k)
    have hscaled : (c • fibreShare A (emb k) (w k ∘ g))
        =ᵐ[(volume : Measure (Coordinates n))] (dropCoordinate (emb k) '' A).indicator 1 := by
      filter_upwards [h] with y hy
      exact hy
    have hw' : Measurable (w k ∘ g) := (hw k).comp hg
    have hC := (hA.image (continuous_dropCoordinate (emb k))).measurableSet
    change (μ.withDensity (c • (w k ∘ g))).map (dropCoordinate (emb k)) = _
    rw [withDensity_smul c hw', Measure.map_smul _ (continuous_dropCoordinate _).measurable.aemeasurable,
      map_withDensity_dropCoordinate hA.measurableSet _ hw',
      ← withDensity_smul c (measurable_fibreShare hA.measurableSet _ hw'),
      withDensity_congr_ae hscaled, withDensity_indicator_eq_restrict _ hC]
  have hwf (k : Fin (j + 1)) : (G k).map Prod.fst = lineArea A (emb k) := by
    let i := emb k
    have ht : Measurable (fun y : Coordinates n => fibrePoint i y 1) :=
      (continuous_fibrePoint i continuous_id continuous_const).measurable
    change ((θ k).map (linePair i)).map Prod.fst = lineArea A i
    rw [Measure.map_map measurable_fst (continuous_linePair i).measurable]
    have h : Prod.fst ∘ linePair i = (fun y => fibrePoint i y 1) ∘ dropCoordinate i :=
      funext fun x => update_eq_fibrePoint x i 1
    rw [h, ← Measure.map_map ht (continuous_dropCoordinate i).measurable, hproject k]
    rfl
  have hws (k : Fin (j + 1)) : (G k).map Prod.snd = θ k := by
    change ((θ k).map (linePair (emb k))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (continuous_linePair _).measurable]
    exact Measure.map_id
  let γ := ∑ k, G k
  have hγsnd : γ.map Prod.snd = c • μ := by
    change (∑ k, G k).map Prod.snd = _
    rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    simp_rw [hws]
    exact hθsum
  have hγf : IsFiniteMeasure γ := by
    have hμ : IsFiniteMeasure μ := ⟨by
      change (volume.restrict A) univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact hA.measure_lt_top⟩
    have hbulk : IsFiniteMeasure (c • μ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have h := congrArg (fun ρ : Measure (Coordinates (n + 1)) => ρ univ) hγsnd
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
    exact ⟨h.trans_lt (measure_lt_top _ _)⟩
  refine ⟨γ, hγf, ?_, ?_, hγsnd⟩
  · have hR := isCompact_cellPairs q J
    change (∑ k, G k) (cellPairs q J)ᶜ = 0
    rw [measure_finset_sum_apply _ _ hR.measurableSet.compl]
    apply Finset.sum_eq_zero
    intro k _
    let i := emb k
    change ((θ k).map (linePair i)) (cellPairs q J)ᶜ = 0
    rw [Measure.map_apply (continuous_linePair i).measurable hR.measurableSet.compl]
    have hz : (linePair i ⁻¹' (cellPairs q J)ᶜ) ∩ A = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.1 ?_
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi k, x, hx.2, rfl⟩⟩
    change (μ.withDensity (L k)) (linePair i ⁻¹' (cellPairs q J)ᶜ) = 0
    rw [withDensity_apply _ ((continuous_linePair i).measurable hR.measurableSet.compl)]
    change (∫⁻ x in _, L k x ∂volume.restrict A) = 0
    rw [Measure.restrict_restrict ((continuous_linePair i).measurable hR.measurableSet.compl), hz,
      setLIntegral_empty]
  · change (∑ k, G k).map Prod.fst = cellArea q J
    rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    simp_rw [hwf]
    unfold cellArea
    have hf : (∑ i ∈ J, lineArea A i) = ∑ k, lineArea A (emb k) := by
      conv_lhs => rw [← J.map_orderEmbOfFin_univ hk, Finset.sum_map]
      rfl
    exact hf.symm

/-- A cell of zero volume has zero area on each of its purchased faces.
A strict maximum at a face point would persist in positive volume nearby. -/
theorem volume_projection_of_inactive_cell {n : ℕ} {d : Coordinates (n + 1)}
    (hd : ∀ i, d i < 1) {J : Finset (Fin (n + 1))}
    (hvol : volume (bundleCell (partialSum d) J) = 0) {i : Fin (n + 1)} (hi : i ∈ J) :
    volume (dropCoordinate i '' bundleCell (partialSum d) J) = 0 := by
  classical
  let q := partialSum d
  let A := bundleCell q J
  let S := ⋂ I : Finset (Fin (n + 1)), ⋂ _ : I ≠ J,
    {x : Coordinates (n + 1) | bundleUtility q x I < bundleUtility q x J}
  have hS : IsOpen S := isOpen_iInter_of_finite fun I =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_bundleUtility q I) (continuous_bundleUtility q J)
  have hno (x : Coordinates (n + 1)) (hx : x ∈ A) : x ∉ S := by
    intro hs
    have hconv : Convex ℝ (unitCube (n + 1)) := convex_Icc _ _
    have hint : (interior (unitCube (n + 1))).Nonempty := by
      have h := (TopologicalSpace.PositiveCompacts.piIcc01 (Fin (n + 1))).interior_nonempty'
      have he : unitCube (n + 1) = Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
        (pi_univ_Icc _ _).symm
      rw [he]
      exact h
    have hcl : x ∈ closure (interior (unitCube (n + 1))) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hx.1
    obtain ⟨y, hyS, hyint⟩ := mem_closure_iff.1 hcl S hS hs
    have hsub : S ∩ interior (unitCube (n + 1)) ⊆ A := by
      rintro z ⟨hz, hzi⟩
      refine ⟨interior_subset hzi, fun I => ?_⟩
      rcases eq_or_ne I J with rfl | hne
      · exact le_rfl
      · exact (Set.mem_iInter.1 (Set.mem_iInter.1 hz I) hne).le
    have hp := (hS.inter isOpen_interior).measure_pos volume ⟨y, hyS, hyint⟩
    exact hp.not_ge (hvol ▸ measure_mono hsub)
  let T (I : Finset (Fin (n + 1))) := if i ∈ I ∧ J ≠ I then
    dropCoordinate i '' A ∩ dropCoordinate i '' bundleCell q I else ∅
  have hT : volume (⋃ I, T I) = 0 := by
    apply measure_iUnion_null
    intro I
    by_cases h : i ∈ I ∧ J ≠ I
    · simpa only [T, ite_eq_left h] using volume_topFace_projections_inter q hi h.1 h.2
    · simp [T, h]
  refine measure_mono_null ?_ hT
  intro y hy
  let x := fibrePoint i y 1
  have hx : x ∈ A := (fibrePoint_top_mem_bundleCell_iff hi y).2 hy
  have hn : ∃ I, ∃ _ : I ≠ J, bundleUtility q x J ≤ bundleUtility q x I := by
    have he := hno x hx
    simpa only [S, mem_iInter, mem_ofPred_eq, not_forall, not_lt] using he
  obtain ⟨I, hI, hle⟩ := hn
  have hxI : x ∈ bundleCell q I := ⟨hx.1, fun J' => (hx.2 J').trans hle⟩
  have hiI := mem_bundle_of_topFace hd hxI.2 (fibrePoint_apply_same i y 1)
  exact mem_iUnion.2 ⟨I, by
    rw [show T I = _ from ite_eq_left ⟨hiI, Ne.symm hI⟩]
    exact ⟨hy, (fibrePoint_top_mem_bundleCell_iff hiI y).1 hxI⟩⟩

/-- Lift the Hall criterion on active shortfall bodies to all nonempty
purchase cells. The plan is zero on cells of zero volume. -/
theorem exists_cell_matching_of_hall {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    {e : ℝ} (he : 0 < e) (J : Finset (Fin (n + 1))) (hJ : J.Nonempty)
    (hall : ∀ j (hj : J.card = j + 1), volume (bundleCell (partialSum d) J) ≠ 0 →
      let b := takePrefix (shortfallEntries e d) (hj ▸ card_finset_fin_le J)
      D b = 0 ∧ ∀ E : Set (Coordinates (j + 1)), IsCompact E → E ⊆ K b →
        (volume E).toReal ≤ projectionSum E) :
    ∃ γ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsFiniteMeasure γ ∧
      γ (cellPairs (partialSum d) J)ᶜ = 0 ∧ γ.map Prod.fst = cellArea (partialSum d) J ∧
      γ.map Prod.snd = ENNReal.ofReal e • volume.restrict (bundleCell (partialSum d) J) := by
  classical
  by_cases hA : volume (bundleCell (partialSum d) J) = 0
  · refine ⟨0, inferInstance, by simp, ?_, ?_⟩
    · rw [Measure.map_zero, cellArea]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      unfold lineArea
      rw [Measure.restrict_eq_zero.2 (volume_projection_of_inactive_cell hd₁ hA hi), Measure.map_zero]
    · rw [Measure.map_zero, Measure.restrict_eq_zero.2 hA, smul_zero]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hJ)
    let b := takePrefix (shortfallEntries e d) (hj ▸ card_finset_fin_le J)
    have hK : IsCompact (K b) := isCompact_K _
    obtain ⟨hbal, hproj⟩ := hall j hj hA
    have hHall : (volume (K b)).toReal = projectionSum (K b) ∧
        ∀ E : Set (Coordinates (j + 1)), IsCompact E → E ⊆ K b →
          (volume E).toReal ≤ projectionSum E :=
      ⟨sub_eq_zero.1 hbal, hproj⟩
    obtain ⟨ρ, hρb, hρf⟩ := (projection_matching_iff hK).2 hHall
    exact exists_cell_matching_of_projection hd₀ hd he J hj
      (coordinatePlan_of_labelled (by simpa only [one_smul] using hρb) hρf)

end

end SJA.Auction
