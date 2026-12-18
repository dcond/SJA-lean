module

public import SJA.Permutohedron
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Function

namespace SJA

noncomputable section

private theorem mem_permFace_iff {n : ℕ} {a x : Coordinates n} (ha : Monotone a) (I : Finset (Fin n)) :
    x ∈ permFace a I ↔ (faceCoordinates I x).1 ∈ Perm (takeSuffix a (card_finset_fin_le I)) ∧
      (faceCoordinates I x).2 ∈ Perm (takePrefix a (Nat.sub_le n I.card)) := by
  unfold permFace subsetCap
  rw [perm_face_eq_product a ha I]
  rfl

private theorem castCoordinates_mem_Perm_takePrefix {n k l : ℕ} (a : Coordinates n) (h : k = l)
    (hk : k ≤ n) (hl : l ≤ n) (x : Coordinates k) :
    castCoordinates h x ∈ Perm (takePrefix a hl) ↔ x ∈ Perm (takePrefix a hk) := by
  subst l
  rfl

private theorem takePrefix_Q_eq {n k l : ℕ} (a : Coordinates n) (h : k = l) (hk : k ≤ n) (hl : l ≤ n) :
    Q (takePrefix a hk) = Q (takePrefix a hl) := by
  subst l
  rfl

theorem blockTotalsFiber_image_permFace {n k l : ℕ} (a : Coordinates (n + 1)) (ha : Monotone a)
    (p : Fin (n + 1)) (I : Finset (Fin (n + 1))) (hI : I.card = k + 1) (hJ : n + 1 - I.card = l + 1)
    (i : Fin (k + 1)) (j : Fin (l + 1)) :
    blockTotalsFiber p (partialSum a (n + 1)) I hI hJ i j '' (dropCoordinate p '' permFace a I) =
      Prod.mk (subsetCap a I) ''
        ((dropCoordinate i '' Perm (takeSuffix a (hI ▸ card_finset_fin_le I))) ×ˢ
          (dropCoordinate j '' Perm (takePrefix a (hJ ▸ Nat.sub_le (n + 1) I.card)))) := by
  let s := partialSum a (n + 1)
  have hk : k + 1 ≤ n + 1 := hI ▸ card_finset_fin_le I
  have hl : l + 1 ≤ n + 1 := hJ ▸ Nat.sub_le (n + 1) I.card
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hf := (mem_dropCoordinate_image_iff p (F := permFace a I) (fun _ h => h.1.2) x).1 hx
    change fillTotal p s x ∈ permFace a I at hf
    let y := castCoordinates hI (faceCoordinates I (fillTotal p s x)).1
    let w := castCoordinates hJ (faceCoordinates I (fillTotal p s x)).2
    obtain ⟨hy, hw⟩ := (mem_permFace_iff ha I).1 hf
    have hy' := (castCoordinates_mem_Perm_takeSuffix a hI _ hk _).2 hy
    have hw' := (castCoordinates_mem_Perm_takePrefix a hJ _ hl _).2 hw
    refine ⟨(dropCoordinate i y, dropCoordinate j w), ⟨⟨y, hy', rfl⟩, ⟨w, hw', rfl⟩⟩, ?_⟩
    rw [blockTotalsFiber, blockTotalsLinear_apply]
    exact Prod.ext hf.2.symm rfl
  · rintro ⟨⟨_, _⟩, ⟨⟨y, hy, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩
    let x := (faceCoordinatesEquiv I).symm ((castCoordinates hI).symm y, (castCoordinates hJ).symm w)
    have hx : faceCoordinates I x = ((castCoordinates hI).symm y, (castCoordinates hJ).symm w) := by
      rw [← faceCoordinatesEquiv_apply]
      exact (faceCoordinatesEquiv I).apply_symm_apply _
    have hy' : castCoordinates hI (faceCoordinates I x).1 = y := by
      rw [hx]
      exact (castCoordinates hI).apply_symm_apply _
    have hw' : castCoordinates hJ (faceCoordinates I x).2 = w := by
      rw [hx]
      exact (castCoordinates hJ).apply_symm_apply _
    have hF : x ∈ permFace a I := by
      apply (mem_permFace_iff ha I).2
      constructor
      · apply (castCoordinates_mem_Perm_takeSuffix a hI _ hk _).1
        rwa [hy']
      · apply (castCoordinates_mem_Perm_takePrefix a hJ _ hl _).1
        rwa [hw']
    have hfill : fillTotal p s (dropCoordinate p x) = x := by
      unfold s
      rw [← hF.1.2, fillTotal_dropCoordinate]
    refine ⟨dropCoordinate p x, ⟨x, hF, rfl⟩, ?_⟩
    rw [blockTotalsFiber, hfill, blockTotalsLinear_apply, hF.2, hy', hw']

/-- The contribution of a supporting subset to the top-face cone formula. -/
theorem volume_permFace_pyramid {n : ℕ} (a : Coordinates (n + 1)) (ha : Monotone a)
    (p : Fin (n + 1)) (I : ProperSubset (n + 1)) (hH : 0 ≤ centroidHeight a (n + 1 - I.val.card)) :
    (volume (pyramid (dropCoordinate p (centroid a)) (dropCoordinate p '' permFace a I.val))).toReal =
      centroidHeight a (n + 1 - I.val.card) / (n : ℝ) *
        Q (takeSuffix a (card_finset_fin_le I.val)) * Q (takePrefix a (Nat.sub_le (n + 1) I.val.card)) := by
  let s := partialSum a (n + 1)
  let S := I.val
  let o := dropCoordinate p (centroid a)
  let k := S.card - 1
  let l := n + 1 - S.card - 1
  have hpos : 0 < S.card := I.2.1
  have hlt : S.card < n + 1 := I.2.2
  have hk : S.card = k + 1 := by unfold k; omega
  have hl : n + 1 - S.card = l + 1 := by unfold l; omega
  have hkn : k + 1 ≤ n + 1 := hk ▸ card_finset_fin_le S
  have hln : l + 1 ≤ n + 1 := hl ▸ Nat.sub_le (n + 1) S.card
  let i := Fin.last k
  let j := Fin.last l
  let e := blockTotalsFiber p s S hk hl i j
  let A := dropCoordinate i '' Perm (takeSuffix a hkn)
  let B := dropCoordinate j '' Perm (takePrefix a hln)
  have hc : IsCompact (A ×ˢ B) := (isCompact_chartImage _ i).prod (isCompact_chartImage _ j)
  have himage := blockTotalsFiber_image_permFace a ha p S hk hl i j
  change e '' (dropCoordinate p '' permFace a S) = Prod.mk (subsetCap a S) '' (A ×ˢ B) at himage
  have ho₁ : (e o).1 = (S.card : ℝ) * (s / ((n + 1 : ℕ) : ℝ)) := by
    have hf : fillTotal p s o = centroid a := by
      unfold s o
      rw [← sum_centroid a (by omega : 0 < n + 1), fillTotal_dropCoordinate]
    unfold e blockTotalsFiber
    rw [hf, blockTotalsLinear_apply]
    simp [centroid, s, nsmul_eq_mul]
  have hheight : subsetCap a S - (e o).1 = centroidHeight a (n + 1 - S.card) := by
    rw [ho₁]
    unfold centroidHeight subsetCap s
    rw [Nat.cast_sub (card_finset_fin_le S)]
    have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hle : (e o).1 ≤ subsetCap a S := sub_nonneg.1 (hheight.symm ▸ hH)
  have hd : (Module.finrank ℝ (Coordinates k × Coordinates l) : ℝ) + 1 = n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact_mod_cast (show k + l + 1 = n by unfold k l; omega)
  let P := pyramid o (dropCoordinate p '' permFace a S)
  have hP : e '' P = pyramid (e o) (Prod.mk (subsetCap a S) '' (A ×ˢ B)) := by
    rw [image_pyramid e (fun t x => blockTotalsFiber_homothety p s t S hk hl i j o x), himage]
  have hmeas : MeasurableSet (e '' P) := by
    rw [hP]
    exact (isCompact_pyramid _ (hc.image (continuous_const.prodMk continuous_id))).measurableSet
  have hm := (measurePreserving_blockTotalsFiber p s S hk hl i j).measure_preimage hmeas.nullMeasurableSet
  change volume (e ⁻¹' (e '' P)) = _ at hm
  rw [(blockTotalsFiber_injective p s S hk hl i j).preimage_image, hP] at hm
  change (volume P).toReal = _
  rw [hm]
  let : Measure.IsAddHaarMeasure (volume : Measure (Coordinates k × Coordinates l)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure (Coordinates k)).prod (volume : Measure (Coordinates l)))
    infer_instance
  change ((volume : Measure ℝ).prod (volume : Measure (Coordinates k × Coordinates l))
    (pyramid ((e o).1, (e o).2) (Prod.mk (subsetCap a S) '' (A ×ˢ B)))).toReal = _
  rw [volume_horizontal_pyramid hle _ hc, hheight, hd]
  change centroidHeight a (n + 1 - S.card) / (n : ℝ) *
    (((volume : Measure (Coordinates k)).prod (volume : Measure (Coordinates l))) (A ×ˢ B)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul, ← mul_assoc]
  have hA : (volume A).toReal = Q (takeSuffix a (card_finset_fin_le S)) :=
    (chartVolume_eq_Q _ i).trans (takeSuffix_Q_eq a hk.symm hkn (card_finset_fin_le S))
  have hB : (volume B).toReal = Q (takePrefix a (Nat.sub_le (n + 1) S.card)) :=
    (chartVolume_eq_Q _ j).trans (takePrefix_Q_eq a hl.symm hln (Nat.sub_le (n + 1) S.card))
  rw [hA, hB]

private theorem chartCap_gt_at_centroid {n : ℕ} {a : Coordinates (n + 1)} (ha : Monotone a)
    (hnc : ∃ i j, a i < a j) (p : Fin (n + 1)) (I : ProperSubset (n + 1)) :
    chartSumLinear p I.val (dropCoordinate p (centroid a)) < chartCap a p I.val := by
  apply sub_pos.1
  rw [chartCap_sub_at_centroid]
  exact centroidHeight_pos ha hnc (by have := I.2.2; omega) (by have := I.2.1; omega)

theorem chartPerm_eq_union_pyramids {n : ℕ} (hn : 0 < n) (a : Coordinates (n + 1)) (ha : Sorted a)
    (hnc : ∃ i j, a i < a j) (p : Fin (n + 1)) :
    dropCoordinate p '' Perm a = {dropCoordinate p (centroid a)} ∪
      ⋃ I : ProperSubset (n + 1), pyramid (dropCoordinate p (centroid a)) (dropCoordinate p '' permFace a I.val) := by
  let o := dropCoordinate p (centroid a)
  let s := partialSum a (n + 1)
  let L (I : ProperSubset (n + 1)) := chartSumLinear p I.val
  let b (I : ProperSubset (n + 1)) := chartCap a p I.val
  have hpos (I : ProperSubset (n + 1)) : L I o < b I := chartCap_gt_at_centroid ha.2 hnc p I
  have hray (x : Coordinates n) (_ : ∀ I, L I x ≤ b I) (hne : x ≠ o) : ∃ I, L I o < L I x := by
    let y := fillTotal p s x
    have hy : y ≠ centroid a := by
      intro h
      exact hne (by simpa only [y, dropCoordinate_fillTotal] using congrArg (dropCoordinate p) h)
    have ht : ∑ i, y i = ∑ i, centroid a i := by
      rw [sum_centroid a (by omega)]
      exact sum_fillTotal p s x
    have hinc : ∃ i, centroid a i < y i := by
      by_contra! hle
      have hstrict : ∃ i, y i < centroid a i := by
        by_contra! hge
        exact hy (funext fun i => le_antisymm (hle i) (hge i))
      obtain ⟨i, hi⟩ := hstrict
      have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i) ⟨i, Finset.mem_univ _, hi⟩
      exact (ne_of_lt hh) ht
    obtain ⟨i, hi⟩ := hinc
    let J : ProperSubset (n + 1) := ⟨{i}, by simp; omega⟩
    have h₁ := fillTotal_sum_eq_chartSum p s {i} x
    have h₂ := fillTotal_sum_eq_chartSum p s {i} o
    have hofill : fillTotal p s o = centroid a := by
      unfold s o
      rw [← sum_centroid a (by omega : 0 < n + 1), fillTotal_dropCoordinate]
    rw [hofill, Finset.sum_singleton] at h₂
    rw [Finset.sum_singleton] at h₁
    refine ⟨J, ?_⟩
    change chartSumLinear p {i} o < chartSumLinear p {i} x
    change centroid a i < fillTotal p s x i at hi
    linarith only [h₁, h₂, hi]
  have hface (I : ProperSubset (n + 1)) :
      {x | (∀ J, L J x ≤ b J) ∧ L I x = b I} = dropCoordinate p '' permFace a I.val := by
    rw [chartPermFace_eq, chartPerm_eq_halfspaces hn a ha.1 p]
    rfl
  rw [chartPerm_eq_halfspaces hn a ha.1 p, linear_constraints_eq_union_pyramids L b o (fun I => (hpos I).le) hray]
  simp_rw [hface]
  congr 1
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨I, hI⟩ => ⟨I.val, hI⟩, fun ⟨I, hI⟩ => ⟨⟨I, hpos I⟩, hI⟩⟩

private theorem normalized_chartForms_ne {n : ℕ} (p : Fin (n + 1)) {I J : ProperSubset (n + 1)}
    (hIJ : I ≠ J) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r⁻¹ • chartSumLinear p I.val ≠ s⁻¹ • chartSumLinear p J.val := by
  classical
  have haux (I J : ProperSubset (n + 1)) (h : ¬ I.val ⊆ J.val) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      r⁻¹ • chartSumLinear p I.val ≠ s⁻¹ • chartSumLinear p J.val := by
    obtain ⟨u, huI, huJ⟩ : ∃ u ∈ I.val, u ∉ J.val := by
      by_contra! hn
      exact h (fun i hi => hn i hi)
    have hc : I.val.card < (Finset.univ : Finset (Fin (n + 1))).card := by simpa using I.2.2
    obtain ⟨v, _, hvI⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    let w : Coordinates (n + 1) := Pi.single u 1 - Pi.single v 1
    have hw : ∑ q, w q = 0 := by
      simp [w, Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have he := fillTotal_dropCoordinate p w
    rw [hw] at he
    have hval (S : Finset (Fin (n + 1))) : chartSumLinear p S (dropCoordinate p w) = ∑ q ∈ S, w q := by
      rw [← subsetSumLinear_apply]
      change subsetSumLinear S (fillTotal p 0 (dropCoordinate p w)) = subsetSumLinear S w
      rw [he]
    have hI : chartSumLinear p I.val (dropCoordinate p w) = 1 := by
      rw [hval]
      simp [w, Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', huI, hvI]
    have hJ : chartSumLinear p J.val (dropCoordinate p w) ≤ 0 := by
      rw [hval]
      by_cases hv : v ∈ J.val <;>
        simp [w, Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', huJ, hv]
    intro heq
    have hh := congrArg (fun f : Coordinates n →ₗ[ℝ] ℝ => f (dropCoordinate p w)) heq
    simp only [LinearMap.smul_apply, smul_eq_mul, hI, mul_one] at hh
    exact (not_le_of_gt (inv_pos.2 hr)) (hh.symm ▸ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.le) hJ)
  by_cases h : I.val ⊆ J.val
  · have h' : ¬ J.val ⊆ I.val := fun h' => hIJ (Subtype.ext (Finset.Subset.antisymm h h'))
    exact (haux J I h' s r hs hr).symm
  · exact haux I J h r s hr hs

private theorem normalized_chartForms_on_face {n : ℕ} (hn : 0 < n) {a : Coordinates (n + 1)}
    (ha : ∀ i, 0 ≤ a i) (p : Fin (n + 1)) (I J : ProperSubset (n + 1)) {x : Coordinates n}
    (hx : x ∈ dropCoordinate p '' permFace a I.val)
    (hI : chartSumLinear p I.val (dropCoordinate p (centroid a)) < chartCap a p I.val)
    (hJ : chartSumLinear p J.val (dropCoordinate p (centroid a)) < chartCap a p J.val) :
    let o := dropCoordinate p (centroid a)
    (chartCap a p I.val - chartSumLinear p I.val o)⁻¹ * chartSumLinear p I.val (x - o) = 1 ∧
      (chartCap a p J.val - chartSumLinear p J.val o)⁻¹ * chartSumLinear p J.val (x - o) ≤ 1 := by
  rw [chartPermFace_eq, chartPerm_eq_halfspaces hn a ha p] at hx
  simp only [map_sub]
  refine ⟨by rw [hx.2, inv_mul_cancel₀ (sub_pos.2 hI).ne'], ?_⟩
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.1 J) (chartSumLinear p J.val (dropCoordinate p (centroid a))))
    (inv_nonneg.2 (sub_nonneg.2 hJ.le))
  rwa [inv_mul_cancel₀ (sub_pos.2 hJ).ne'] at h

private theorem cone_Q_subsets_nonconstant {n : ℕ} (hn : 0 < n) (a : Coordinates (n + 1))
    (ha : Sorted a) (hnc : ∃ i j, a i < a j) :
    (n : ℝ) * Q a = ∑ I : ProperSubset (n + 1), centroidHeight a (n + 1 - I.val.card) *
      Q (takeSuffix a (card_finset_fin_le I.val)) * Q (takePrefix a (Nat.sub_le (n + 1) I.val.card)) := by
  classical
  let p := Fin.last n
  let o := dropCoordinate p (centroid a)
  let P (I : ProperSubset (n + 1)) := pyramid o (dropCoordinate p '' permFace a I.val)
  let L (I : ProperSubset (n + 1)) := chartSumLinear p I.val
  let H (I : ProperSubset (n + 1)) := chartCap a p I.val - L I o
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hgt (I : ProperSubset (n + 1)) : L I o < chartCap a p I.val := chartCap_gt_at_centroid ha.2 hnc p I
  have hV : volume (dropCoordinate p '' Perm a) = volume (⋃ I, P I) := by
    rw [chartPerm_eq_union_pyramids hn a ha hnc p]
    exact measure_congr (union_ae_eq_right.2 (measure_mono_null sdiff_subset (measure_singleton _)))
  have hP (I : ProperSubset (n + 1)) : IsCompact (P I) := isCompact_pyramid _
    ((isCompact_permFace a I.val).image (continuous_dropCoordinate p))
  have hdis : Pairwise (AEDisjoint volume on P) := by
    intro I J hij
    have hne : (H I)⁻¹ • L I ≠ (H J)⁻¹ • L J :=
      normalized_chartForms_ne p hij (sub_pos.2 (hgt I)) (sub_pos.2 (hgt J))
    exact volume_pyramid_inter_eq_zero hne o
      (fun x hx => normalized_chartForms_on_face hn ha.1 p I J hx (hgt I) (hgt J))
      (fun x hx => normalized_chartForms_on_face hn ha.1 p J I hx (hgt J) (hgt I))
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ) * (volume (dropCoordinate p '' Perm a)).toReal = _
  rw [hV, measure_iUnion₀ hdis (fun I => (hP I).measurableSet.nullMeasurableSet), tsum_fintype,
    ENNReal.toReal_sum (fun I _ => (hP I).measure_lt_top.ne), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  have hH : 0 ≤ centroidHeight a (n + 1 - I.val.card) := by
    rw [← chartCap_sub_at_centroid a p I.val]
    exact sub_nonneg.2 (hgt I).le
  rw [show (volume (P I)).toReal = _ from volume_permFace_pyramid a ha.2 p I hH]
  field_simp

/-- The cone formula for the top-face volume before grouping by size. -/
theorem cone_Q_subsets {n : ℕ} (hn : 0 < n) (a : Coordinates (n + 1)) (ha : Sorted a) :
    (n : ℝ) * Q a = ∑ I : ProperSubset (n + 1), centroidHeight a (n + 1 - I.val.card) *
      Q (takeSuffix a (card_finset_fin_le I.val)) * Q (takePrefix a (Nat.sub_le (n + 1) I.val.card)) := by
  by_cases hnc : ∃ i j, a i < a j
  · exact cone_Q_subsets_nonconstant hn a ha hnc
  have hc := eq_const_of_not_exists_lt a hnc
  have hQ : Q a = 0 := hc.symm ▸ Q_const hn (a 0) (ha.1 0)
  rw [hQ, mul_zero]
  symm
  apply Finset.sum_eq_zero
  intro I _
  have hH : centroidHeight a (n + 1 - I.val.card) = 0 := by
    rw [hc, centroidHeight_const (a 0) (by omega) (Nat.sub_le ..)]
  simp [hH]

/-- The top-face cone recurrence (3.1), with `j.val + 1` the prefix length. -/
theorem cone_Q {n : ℕ} (hn : 0 < n) (a : Coordinates (n + 1)) (ha : Sorted a) :
    (n : ℝ) * Q a = ∑ j : Fin n, (Nat.choose (n + 1) (j.val + 1) : ℝ) * centroidHeight a (j.val + 1) *
      Q (takePrefix a (Nat.succ_le_succ j.isLt.le)) * Q (takeSuffix a (Nat.sub_le (n + 1) (j.val + 1))) := by
  classical
  let r (I : ProperSubset (n + 1)) : Fin n := ⟨n - I.val.card, by have := I.2.1; omega⟩
  let f (j : Fin n) := centroidHeight a (j.val + 1) * Q (takePrefix a (Nat.succ_le_succ j.isLt.le)) *
    Q (takeSuffix a (Nat.sub_le (n + 1) (j.val + 1)))
  have hf (I : ProperSubset (n + 1)) : centroidHeight a (n + 1 - I.val.card) *
      Q (takeSuffix a (card_finset_fin_le I.val)) * Q (takePrefix a (Nat.sub_le (n + 1) I.val.card)) = f (r I) := by
    have he : n + 1 - I.val.card = (r I).val + 1 := by
      change n + 1 - I.val.card = n - I.val.card + 1
      have := I.2.2
      omega
    have he' : I.val.card = n + 1 - ((r I).val + 1) := by
      rw [← he, Nat.sub_sub_self (card_finset_fin_le I.val)]
    have hP := takePrefix_Q_eq a he (Nat.sub_le (n + 1) I.val.card) (Nat.succ_le_succ (r I).isLt.le)
    have hQ := takeSuffix_Q_eq a he' (card_finset_fin_le I.val) (Nat.sub_le (n + 1) ((r I).val + 1))
    unfold f
    rw [hP, hQ, he]
    ring
  calc
    _ = ∑ I : ProperSubset (n + 1), f (r I) := by rw [cone_Q_subsets hn a ha]; simp_rw [hf]
    _ = ∑ j : Fin n, ∑ I ∈ Finset.univ.filter (fun I => r I = j), f (r I) :=
      (Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_univ (r I)) (fun I => f (r I))).symm
    _ = ∑ j : Fin n, (Nat.choose (n + 1) (j.val + 1) : ℝ) * f j := by
      apply Finset.sum_congr rfl
      intro j _
      let S := Finset.univ.filter (fun I => r I = j)
      let e : ProperSubset (n + 1) ↪ Finset (Fin (n + 1)) := ⟨Subtype.val, Subtype.val_injective⟩
      have hset : S.map e = (Finset.univ : Finset (Fin (n + 1))).powersetCard (n - j.val) := by
        ext I
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨J, h, rfl⟩
          have he : n - J.val.card = j.val := congrArg Fin.val h
          change J.val.card = n - j.val
          have := J.2.2
          omega
        · intro h
          let J : ProperSubset (n + 1) := ⟨I, by have := j.isLt; omega⟩
          refine ⟨J, Fin.ext ?_, rfl⟩
          change n - I.card = j.val
          have := j.isLt
          omega
      have hcard : S.card = Nat.choose (n + 1) (j.val + 1) := by
        rw [← Finset.card_map (f := e), hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have he : n - j.val = n + 1 - (j.val + 1) := by omega
        rw [he, Nat.choose_symm (Nat.succ_le_succ j.isLt.le)]
      calc
        _ = ∑ _I ∈ S, f j := by
          apply Finset.sum_congr rfl
          intro I hI
          rw [(Finset.mem_filter.1 hI).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = _ := by
      simp only [f]
      apply Finset.sum_congr rfl
      intro j _
      ring

end

end SJA
