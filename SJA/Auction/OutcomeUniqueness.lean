module

public import SJA.Auction.OptimalityCriterion
public import SJA.Auction.Rent
import SJA.BodyVertices
import SJA.PathEntryBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SJA.Auction

noncomputable section

private theorem bundleUtility_convexCombination {m : ℕ} (q : ℕ → ℝ)
    (J : Finset (Fin m)) (x y : Coordinates m) {a b : ℝ} (hab : a + b = 1) :
    bundleUtility q (a • x + b • y) J =
      a * bundleUtility q x J + b * bundleUtility q y J := by
  simp only [bundleUtility, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination q J.card * hab

private theorem convex_bundleCell {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) :
    Convex ℝ (bundleCell q J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_Icc _ _) hx.1 hy.1 ha hb hab, fun I => ?_⟩
  rw [bundleUtility_convexCombination q I x y hab, bundleUtility_convexCombination q J x y hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 I) ha) (mul_le_mul_of_nonneg_left (hy.2 I) hb)

private theorem mem_interior_cube {m : ℕ} {z : Coordinates m}
    (h : ∀ i, 0 < z i ∧ z i < 1) : z ∈ interior (unitCube m) := by
  change z ∈ interior (Icc (0 : Coordinates m) fun _ => 1)
  rw [← pi_univ_Icc, interior_pi_set (Set.toFinite _)]
  simp only [interior_Icc, Set.mem_pi, mem_Ioo]
  exact fun i _ => h i

/-- Lower purchased values until the total is the bundle price. -/
private theorem bundleCell_boundary_type {m : ℕ} {d : Coordinates m}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    {J : Finset (Fin m)} {x : Coordinates m} (hx : x ∈ bundleCell (partialSum d) J) :
    ∃ y ∈ bundleCell (partialSum d) J ∩ bundleCell (partialSum d) ∅, y ≤ x ∧
      ∀ i ∉ J, y i = x i := by
  let q := partialSum d
  let F := cellCoordinates J 1 one_ne_zero
  let a := takePrefix (shortfallEntries 1 d) (card_finset_fin_le J)
  have ha : Sorted a := by
    apply sorted_takePrefix _ _
    exact ⟨fun i => by simpa [shortfallEntries] using (sub_nonneg.2 (hd₁ i).le),
      fun i j hij => by simpa [shortfallEntries] using sub_le_sub_left (hd hij) 1⟩
  have he : F.symm ((F x).1, (F x).2) = x := F.symm_apply_apply x
  have hx' := (blockPoint_mem_bundleCell_iff_of_discounts d hd₀ hd zero_lt_one J (F x).1 (F x).2)
  rw [← cellCoordinates_symm_apply J 1 one_ne_zero, he] at hx'
  obtain ⟨_, u, hu, hle⟩ := (mem_K_iff_le_convexHull_permutations ha).1 (hx'.1 hx).1
  rw [← Perm_eq_convexHull_permutations ha] at hu
  let y := F.symm (u, (F x).2)
  have hy : y ∈ bundleCell q J := by
    rw [show y = _ from cellCoordinates_symm_apply J 1 one_ne_zero u (F x).2]
    exact (blockPoint_mem_bundleCell_iff_of_discounts d hd₀ hd zero_lt_one J u (F x).2).2
      ⟨hu.1, (hx'.1 hx).2⟩
  have hyJ : bundleUtility q y J = 0 := by
    have htotal := hu.2
    change (∑ i, u i) = partialSum a J.card at htotal
    rw [show y = _ from cellCoordinates_symm_apply J 1 one_ne_zero u (F x).2]
    unfold bundleUtility
    rw [sum_selected_blockPoint]
    simp only [div_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, htotal]
    rw [show partialSum a J.card = partialSum (shortfallEntries 1 d) J.card from
      partialSum_takePrefix _ _ le_rfl]
    have heq := partialSum_shortfallEntries d (e := 1) one_ne_zero (card_finset_fin_le J)
    simp only [mul_one, div_one] at heq
    change _ - partialSum d J.card = 0
    linarith only [heq]
  have hyempty : y ∈ bundleCell q ∅ := by
    refine ⟨hy.1, fun I => (hy.2 I).trans_eq (hyJ.trans ?_)⟩
    simp [bundleUtility, q]
  have hout (i : Fin m) (hi : i ∉ J) : y i = x i := by
    rw [show y = _ from cellCoordinates_symm_apply J 1 one_ne_zero u (F x).2,
      blockPoint_apply_notMem hi]
    change (cellCoordinates J 1 one_ne_zero x).2 ((complementIndexEquiv J) ⟨i,hi⟩) = x i
    simp [cellCoordinates_snd_apply]
  refine ⟨y, ⟨hy, hyempty⟩, fun i => ?_, hout⟩
  by_cases hi : i ∈ J
  · have hxEq := cellCoordinates_symm_apply J 1 one_ne_zero (F x).1 (F x).2
    rw [he] at hxEq
    rw [hxEq, show y = _ from cellCoordinates_symm_apply J 1 one_ne_zero u (F x).2,
      blockPoint_apply_mem hi, blockPoint_apply_mem hi]
    simpa only [div_one] using sub_le_sub_left (hle ((J.orderIsoOfFin rfl).symm ⟨i, hi⟩)) 1
  · exact (hout i hi).le

private theorem price_average_strict {m : ℕ} {d : Coordinates (m+1)}
    (hd : Antitone d) (hfirst : ∀ i : Fin (m+1), 0 < i.val → d i < d 0)
    {k j : ℕ} (hk : 0 < k) (hkj : k < j) (hj : j ≤ m+1) :
    (k : ℝ) * (partialSum d j / j) < partialSum d k := by
  let l : Fin (m+1) := ⟨k, hkj.trans_le hj⟩
  have hk' : k ≤ m+1 := hkj.le.trans hj
  have ha : (k : ℝ) * d l < partialSum d k := by
    rw [← partialSum_takePrefix _ hk' le_rfl, partialSum_top]
    have hz : (∑ _ : Fin k, d l) = (k : ℝ) * d l := by simp [nsmul_eq_mul]
    rw [← hz]
    refine Finset.sum_lt_sum (fun i _ => hd (show (Fin.castLE hk' i : Fin (m+1)) ≤ l from i.isLt.le)) ?_
    exact ⟨⟨0, hk⟩, Finset.mem_univ _, hfirst l hk⟩
  have hb : partialSum d j - partialSum d k ≤ ((j : ℝ) - k) * d l := by
    have hsum := sum_block_eq_partialSum_sub (b := k) (k := j-k) d (by omega : k+(j-k) ≤ m+1)
    simp only [Nat.add_sub_of_le hkj.le] at hsum
    rw [← hsum, ← Nat.cast_sub hkj.le, ← show (∑ _ : Fin (j-k), d l) = ((j-k : ℕ) : ℝ) * d l by
      simp [nsmul_eq_mul]]
    exact Finset.sum_le_sum fun i _ => hd (by change k ≤ k+i.val; omega)
  have hjr : 0 < (j : ℝ) := by exact_mod_cast (hk.trans hkj)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdiff : 0 < (j : ℝ) - k := sub_pos.2 (by exact_mod_cast hkj)
  rw [← mul_div_assoc, div_lt_iff₀ hjr]
  nlinarith only [mul_le_mul_of_nonneg_left hb hkr.le, mul_lt_mul_of_pos_left ha hdiff]

/-- An outside-option tie with a point of the cell interior on each purchased line. -/
private theorem bundleCell_tie_type {n : ℕ} {d : Coordinates (n+1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hdpos : 0 < d 0) (hfirst : ∀ i : Fin (n+1), 0 < i.val → d i < d 0)
    {J : Finset (Fin (n+1))} (hJ : J.Nonempty)
    (hA : volume (bundleCell (partialSum d) J) ≠ 0) :
    ∃ z ∈ bundleCell (partialSum d) J ∩ bundleCell (partialSum d) ∅,
      ∀ i ∈ J, Function.update z i ((z i + 1) / 2) ∈ interior (bundleCell (partialSum d) J) := by
  classical
  let m := n+1
  let q := partialSum d
  let j := J.card
  have hj : 0 < j := Finset.card_pos.2 hJ
  have hjm : j ≤ m := card_finset_fin_le J
  have hmono : Monotone q := by
    intro k l hkl
    exact Finset.sum_le_sum fun i _ => by
      unfold partialSum at *
      by_cases hk : i.val < k
      · rw [ite_eq_left hk, ite_eq_left (hk.trans_le hkl)]
      · rw [ite_eq_right hk]
        split <;> simp [hd₀]
  let v := q j / j
  have hv : 0 < v ∧ v < 1 := by
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
    have hq₁ : d 0 = q 1 := (partialSum_one d).symm
    have hqj := (hq₁ ▸ hdpos : 0 < q 1).trans_le (hmono hj)
    have hlt : q j < (j : ℝ) := by
      dsimp only [q]
      rw [← partialSum_takePrefix d hjm le_rfl, partialSum_top,
        ← show (∑ _ : Fin j, (1 : ℝ)) = (j : ℝ) by simp]
      exact Finset.sum_lt_sum_of_nonempty ⟨⟨0,hj⟩, Finset.mem_univ _⟩ (fun i _ => hd₁ _)
    exact ⟨div_pos hqj hjr, (div_lt_one hjr).2 hlt⟩
  have hflat (hj' : j < m) : q j < q (j+1) := by
    let k : Fin m := ⟨j,hj'⟩
    have hk : q (j+1) - q j = d k := by
      simpa [k] using (sum_block_eq_partialSum_sub (b := j) (k := 1) d hj').symm
    by_contra! h
    have hdk : d k = 0 := le_antisymm (by linarith only [hk,h]) (hd₀ k)
    apply hA (volume_bundleCell_of_flat_price hj' _)
    have hs := sum_block_eq_partialSum_sub (b := j) (k := m-j) d (by omega : j+(m-j) ≤ m)
    simp only [Nat.add_sub_of_le hjm] at hs
    have he : (∑ i : Fin (m-j), d ⟨j+i.val, by omega⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact le_antisymm ((hd (show k ≤ ⟨j+i.val,by omega⟩ from Nat.le_add_right _ _)).trans_eq hdk)
        (hd₀ _)
    linarith only [he, hs]
  let ε := if h : j < m then min (v/2) ((q (j+1)-q j)/(2*m)) else v/2
  have hε : 0 < ε ∧ ε < v := by
    have hv₂ := half_pos hv.1
    by_cases h : j < m
    · rw [show ε = _ from dite_eq_left h]
      exact ⟨lt_min hv₂ (div_pos (sub_pos.2 (hflat h)) (by positivity)),
        (min_le_left _ _).trans_lt (half_lt_self hv.1)⟩
    · rw [show ε = _ from dite_eq_right h]
      exact ⟨hv₂, half_lt_self hv.1⟩
  let z (i : Fin m) := if i ∈ J then v else ε
  have hz (i : Fin m) : 0 < z i ∧ z i < 1 := by
    by_cases hi : i ∈ J <;> simp [z, hi, hv.1, hv.2, hε.1, hε.2.trans hv.2]
  have hdrop (I : Finset (Fin m)) (hI : I ⊆ J) (hp : I.Nonempty) :
      q j - q (j-I.card) ≤ ∑ i ∈ I, z i := by
    rw [show (∑ i ∈ I, z i) = (I.card : ℝ)*v by simp [z, Finset.sum_ite_of_true hI, nsmul_eq_mul]]
    have hk := Finset.card_le_card hI
    rcases hk.eq_or_lt with he | hl
    · rw [he, Nat.sub_self, show q 0 = 0 from partialSum_zero d, sub_zero]
      exact le_of_eq (by dsimp [v, j]; field_simp)
    · have h := price_average_strict hd hfirst (show 0 < j-I.card by omega)
        (show j-I.card < j by have := Finset.card_pos.2 hp; omega) hjm
      have hmul : (j : ℝ)*v = q j := by dsimp [v]; field_simp
      rw [Nat.cast_sub hk] at h
      linarith only [h,hmul]
  have hdrop_strict (I : Finset (Fin m)) (hI : I ⊆ J) (hp : I.Nonempty) (hne : I ≠ J) :
      q j - q (j-I.card) < ∑ i ∈ I, z i := by
    have hk := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hI,hne⟩)
    have h := price_average_strict hd hfirst (show 0 < j-I.card by omega)
      (show j-I.card < j by have := Finset.card_pos.2 hp; omega) hjm
    have hmul : (j : ℝ)*v = q j := by dsimp [v]; field_simp
    rw [Nat.cast_sub hk.le] at h
    rw [show (∑ i ∈ I, z i) = (I.card : ℝ)*v by simp [z, Finset.sum_ite_of_true hI, nsmul_eq_mul]]
    linarith only [h,hmul]
  have hadd (T : Finset (Fin m)) (hT : Disjoint J T) (hp : T.Nonempty) :
      ∑ i ∈ T, z i < q (j+T.card)-q j := by
    have hmT : j+T.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hT]
      exact card_finset_fin_le _
    have hp' := Finset.card_pos.2 hp
    have hj' : j < m := by omega
    have hε' : ε ≤ (q (j+1)-q j)/(2*m) := by
      rw [show ε = _ from dite_eq_left hj']; exact min_le_right _ _
    have hzT (i : Fin m) (hi : i ∈ T) : z i = ε := ite_eq_right fun hi' => Finset.disjoint_left.1 hT hi' hi
    have hgap := sub_pos.2 (hflat hj')
    have hmr : (0 : ℝ) < m := by positivity
    rw [Finset.sum_congr rfl hzT]
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply lt_of_lt_of_le _ (sub_le_sub_right (hmono (show j+1 ≤ j+T.card by omega)) _)
    calc
      (T.card : ℝ) * ε ≤ m * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast card_finset_fin_le T) hε.1.le
      _ < q (j+1)-q j := by rw [le_div_iff₀ (show 0 < 2*(m:ℝ) by positivity)] at hε'; nlinarith only [hε',hgap]
  have hzJ : z ∈ bundleCell q J := by
    apply (mem_bundleCell_iff_add_remove hd J).2
    refine ⟨⟨fun i => (hz i).1.le, fun i => (hz i).2.le⟩, fun I hI => ?_, fun T hT => ?_⟩
    · rcases I.eq_empty_or_nonempty with rfl | hi
      · simp
      · exact hdrop I hI hi
    · rcases T.eq_empty_or_nonempty with rfl | ht
      · simp
      · exact (hadd T hT ht).le
  have hzempty : z ∈ bundleCell q ∅ := by
    have hJzero : bundleUtility q z J = 0 := by
      unfold bundleUtility
      have he (i : Fin m) (hi : i ∈ J) : z i = v := ite_eq_left hi
      rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
      dsimp [v]
      field_simp
      ring
    refine ⟨hzJ.1, fun I => (hzJ.2 I).trans_eq (hJzero.trans ?_)⟩
    simp [bundleUtility, q]
  refine ⟨z, ⟨hzJ,hzempty⟩, fun i hi => ?_⟩
  let w := Function.update z i ((z i + 1) / 2)
  have hwgt : z i < (z i+1)/2 := by linarith [(hz i).2]
  have hwle : z ≤ w := by
    intro k
    by_cases hk : k = i
    · subst k; simpa [w] using hwgt.le
    · dsimp only [w]; rw [Function.update_of_ne hk]
  have hw : w ∈ interior (unitCube m) := mem_interior_cube fun k => by
    by_cases hk : k = i
    · subst k
      simp only [w, Function.update_self]
      constructor <;> linarith [(hz i).1,(hz i).2]
    · simpa only [w, Function.update_of_ne hk] using hz k
  have hwD (I : Finset (Fin m)) (hI : I ⊆ J) (hp : I.Nonempty) :
      q j - q (j-I.card) < ∑ k ∈ I, w k := by
    by_cases he : I = J
    · subst I
      exact (hdrop J (Subset.rfl) hJ).trans_lt (Finset.sum_lt_sum (fun k _ => hwle k)
        ⟨i, hi, by simpa only [w, Function.update_self] using hwgt⟩)
    · exact (hdrop_strict I hI hp he).trans_le (Finset.sum_le_sum (fun k _ => hwle k))
  have hwA (T : Finset (Fin m)) (hT : Disjoint J T) (hp : T.Nonempty) :
      ∑ k ∈ T, w k < q (j+T.card)-q j := by
    have he (k : Fin m) (hk : k ∈ T) : w k = z k := by
      dsimp only [w]
      rw [Function.update_of_ne (show k ≠ i from fun h => Finset.disjoint_left.1 hT hi (h ▸ hk))]
    rw [Finset.sum_congr rfl he]
    exact hadd T hT hp
  rw [mem_interior_iff_mem_nhds] at hw ⊢
  have hD : ∀ᶠ x in 𝓝 w, ∀ I : Finset (Fin m), I ⊆ J → I.Nonempty → q j - q (j-I.card) < ∑ k ∈ I, x k := by
    apply Filter.eventually_all.2
    intro I
    by_cases h : I ⊆ J ∧ I.Nonempty
    · exact (continuousAt_const.eventually_lt
        (continuous_finsetSum I fun k _ => continuous_apply k).continuousAt (hwD I h.1 h.2)).mono fun _ hx _ _ => hx
    · exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  have hA' : ∀ᶠ x in 𝓝 w, ∀ T : Finset (Fin m), Disjoint J T → T.Nonempty →
      ∑ k ∈ T, x k < q (j+T.card)-q j := by
    apply Filter.eventually_all.2
    intro T
    by_cases h : Disjoint J T ∧ T.Nonempty
    · exact ((continuous_finsetSum T fun k _ => continuous_apply k).continuousAt.eventually_lt
        continuousAt_const (hwA T h.1 h.2)).mono
        fun _ hx _ _ => hx
    · exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  filter_upwards [hw, hD, hA'] with x hx hd' ha'
  refine (mem_bundleCell_iff_add_remove hd J).2 ⟨hx, fun I hI => ?_, fun T hT => ?_⟩
  · rcases I.eq_empty_or_nonempty with rfl | hp
    · simp
    · exact (hd' I hI hp).le
  · rcases T.eq_empty_or_nonempty with rfl | hp
    · simp
    · exact (ha' T hT hp).le

private theorem empty_cell_interior {n : ℕ} {d : Coordinates (n+1)}
    (hd : ∀ i, 0 ≤ d i) (hpos : 0 < d 0) :
    (interior (bundleCell (m := n+1) (partialSum d) ∅)).Nonempty := by
  classical
  let q := partialSum d
  let m := n+1
  let c := min ((1 : ℝ)/2) (d 0 / (2*m))
  let z : Coordinates m := fun _ => c
  have hm : 0 < (m : ℝ) := by positivity
  have hc : 0 < c := lt_min (by norm_num) (div_pos hpos (by positivity))
  have hc₁ : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hz : z ∈ interior (unitCube m) := mem_interior_cube (fun _ => ⟨hc,hc₁⟩)
  have hle : (m:ℝ)*c < d 0 := by
    have h := (le_div_iff₀ (show 0 < 2*(m:ℝ) by positivity)).1 (min_le_right (1/2:ℝ) (d 0 / (2*m)))
    nlinarith only [h,hpos]
  have hq (I : Finset (Fin m)) (hI : I.Nonempty) : d 0 ≤ q I.card := by
    have h := Finset.single_le_sum (f := fun i : Fin m => if i.val < I.card then d i else 0)
      (fun i _ => by split <;> simp [hd])
      (Finset.mem_univ (0 : Fin m))
    have h0 : (0 : Fin m).val < I.card := Finset.card_pos.2 hI
    simpa only [ite_eq_left h0, q, partialSum] using h
  have hlt (I : Finset (Fin m)) (hI : I.Nonempty) : (∑ i ∈ I, z i) < q I.card := by
    have hl : (I.card : ℝ) ≤ m := by exact_mod_cast card_finset_fin_le I
    simpa only [z, Finset.sum_const, nsmul_eq_mul] using
      ((mul_le_mul_of_nonneg_right hl hc.le).trans_lt (hle.trans_le (hq I hI)))
  have hcmp : ∀ᶠ x in 𝓝 z, ∀ I : Finset (Fin m), I.Nonempty → ∑ i ∈ I, x i < q I.card := by
    apply Filter.eventually_all.2
    intro I
    by_cases hi : I.Nonempty
    · exact ((continuous_finsetSum I fun i _ => continuous_apply i).continuousAt.eventually_lt
        continuousAt_const (hlt I hi)).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hx => (hi hx).elim
  refine ⟨z, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hz, hcmp] with x hx h
  refine ⟨hx, fun I => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hI
  · rfl
  · have hq0 : q 0 = 0 := partialSum_zero _
    change (∑ i ∈ I, x i) - q I.card ≤ (∑ i ∈ (∅ : Finset (Fin m)), x i) - q 0
    rw [Finset.sum_empty,hq0,sub_zero]
    exact sub_nonpos.2 (h I hI).le

private theorem eq_zero_of_concave_nonneg {m : ℕ} {A : Set (Coordinates m)}
    {g : Coordinates m → ℝ} (hg : ConcaveOn ℝ A g) (h₀ : ∀ x ∈ A, 0 ≤ g x)
    {w : Coordinates m} (hw : w ∈ interior A) (hw₀ : g w = 0) :
    EqOn g 0 A := by
  intro x hx
  let f (t : ℝ) := w + t • (w-x)
  have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ A := by
    exact hc.continuousAt (by simpa [f] using mem_interior_iff_mem_nhds.1 hw)
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ f t ∈ A :=
    show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ f t ∈ A from by
      filter_upwards [(show Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) from self_mem_nhdsWithin),
        hmem.filter_mono nhdsWithin_le_nhds] with t ht hf
      exact ⟨ht,hf⟩
  obtain ⟨t, ht, hf⟩ := hright.exists
  let a := t/(1+t)
  let b := 1/(1+t)
  have ht' : 0 < 1+t := by linarith
  have ha : 0 < a := div_pos ht ht'
  have hb : 0 < b := div_pos one_pos ht'
  have hab : a+b=1 := by
    dsimp only [a,b]
    field_simp
    ring
  have he : a • x + b • f t = w := by
    ext i
    change a*x i + b*(w i+t*(w i-x i)) = w i
    dsimp only [a,b]
    field_simp
    ring
  have h := hg.2 hx hf ha.le hb.le hab
  rw [he,hw₀] at h
  change g x = 0
  change a * g x + b * g (f t) ≤ 0 at h
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [h,mul_nonneg hb.le (h₀ _ hf)]) ha) (h₀ x hx)

/-- Two truthful mechanisms with the same rent have the same allocation and
payment almost everywhere. -/
theorem Mechanism.ae_outcome_eq_of_utility_eq {m : ℕ} {M N : Mechanism m}
    (hM : M.Truthful) (hN : N.Truthful) (he : N.utility = M.utility) :
    ∀ᵐ x ∂typeMeasure m, N.allocation x = M.allocation x ∧ N.payment x = M.payment x := by
  filter_upwards [M.ae_gradient_and_payment hM,N.ae_gradient_and_payment hN] with x hm hn
  rw [he] at hn
  refine ⟨?_, hn.2.trans hm.2.symm⟩
  funext i
  have h := congrArg (fun L : Coordinates m →L[ℝ] ℝ => L (Pi.single i 1))
    (hn.1.unique hm.1)
  simpa only [allocationSlope_single] using h

private theorem ae_of_pos_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c : ℝ≥0∞} (hc : 0 < c) {P : X → Prop}
    (h : ∀ᵐ x ∂c • μ, P x) : ∀ᵐ x ∂μ, P x := by
  rw [ae_iff, smul_apply, smul_eq_mul] at h
  exact ae_iff.2 ((mul_eq_zero.1 h).resolve_left hc.ne')

/-- A discounted menu with a cell matching and strictly decreasing positive
marginal prices has a unique optimal rent. -/
theorem discounted_menu_unique_rent {n : ℕ} (d : Coordinates (n+1))
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hdpos : 0 < d 0) (hfirst : ∀ i : Fin (n+1), 0 < i.val → d i < d 0)
    (hall : ActiveBodyProjectionConditions d)
    {N : Mechanism (n+1)} (hN : N.Truthful) (hIR : N.IndividuallyRational)
    (hrev : (bundleMechanism (n+1) (partialSum d)).revenue ≤ N.revenue) :
    N.utility = (bundleMechanism (n+1) (partialSum d)).utility := by
  classical
  let m := n+1
  let e := (n:ℝ)+2
  have he : 0 < e := by positivity
  let q := partialSum d
  let M := bundleMechanism m q
  have hM := bundleMechanism_truthful m q
  have hMp := bundleMechanism_isBundlePricing m q
  let u := extendFromCube N.utility
  let ustar := extendFromCube M.utility
  let g := ustar-u
  have hu : ContinuousOn u (unitCube m) := N.continuousOn_extended_utility hN
  have hg : ContinuousOn g (unitCube m) := (M.continuousOn_extended_utility hM).sub hu
  obtain ⟨γ, hγ, htight, hsupp, hbulk⟩ := exists_tight_global_matching d hd₁
    (fun J hJ => exists_cell_matching_of_hall hd₀ hd₁ hd he J hJ (hall J))
  have hfinite : IsFiniteMeasure (γ.map Prod.snd) := by
    have := bulkWeight_finite n
    exact ⟨(hγ.2 univ).trans_lt (measure_lt_top _ _)⟩
  have hres : bulkWeight n - γ.map Prod.snd = exclusionWeight n q := by
    rw [← hbulk, add_comm (γ.map Prod.snd) (exclusionWeight n q), Measure.add_sub_cancel]
  have hNopt : N.revenue = dualCost γ :=
    le_antisymm (N.revenue_le_dualCost hN hIR hγ) (htight ▸ hrev)
  obtain ⟨hbind, hzero⟩ := (N.revenue_eq_dualCost_iff hN hIR hγ).1 hNopt
  rw [hres] at hzero
  have h0 : EqOn u 0 (bundleCell q ∅) := by
    have hc : ContinuousOn u (bundleCell q (∅ : Finset (Fin m))) := hu.mono fun _ hx => hx.1
    have h0' : u =ᵐ[(volume : Measure (Coordinates m)).restrict (bundleCell q ∅)] 0 :=
      ae_of_pos_smul (ENNReal.ofReal_pos.2 he) hzero
    refine Measure.eqOn_of_ae_eq h0' hc continuousOn_const ?_
    rw [(convex_bundleCell q ∅).closure_interior_eq_closure_of_nonempty_interior
      (empty_cell_interior hd₀ hdpos)]
    exact subset_closure
  have hstar (J : Finset (Fin m)) {x : Coordinates m} (hx : x ∈ bundleCell q J) :
      ustar x = bundleUtility q x J := by
    rw [show ustar x = M.utility ⟨x,hx.1⟩ from extendFromCube_apply _ ⟨x,hx.1⟩]
    exact M.utility_eq_of_bestBundle hMp ⟨x,hx.1⟩ hx.2
  have hg0 : EqOn g 0 (bundleCell q ∅) := by
    intro x hx
    change ustar x-u x = 0
    rw [hstar ∅ hx, h0 hx]
    simp [bundleUtility,q]
  have hnonneg (J : Finset (Fin m)) {x : Coordinates m} (hx : x ∈ bundleCell q J) : 0 ≤ g x := by
    obtain ⟨y, hy, hxy, hsame⟩ := bundleCell_boundary_type hd₀ hd₁ hd hx
    have h := (N.utility_difference_bounds_of_le hN (x := ⟨y, hy.1.1⟩) (y := ⟨x,hx.1⟩) hxy).2
    rw [← show u x = N.utility ⟨x,hx.1⟩ from extendFromCube_apply _ ⟨x,hx.1⟩,
      ← show u y = N.utility ⟨y,hy.1.1⟩ from extendFromCube_apply _ ⟨y,hy.1.1⟩, h0 hy.2] at h
    have hs : (∑ i, (x i-y i)) = (∑ i ∈ J, (x i-y i)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ hi
      rw [hsame i hi, sub_self]
    have hyq := hstar J hy.1
    have hy0 := hstar ∅ hy.2
    have hqzero : bundleUtility q y ∅ = 0 := by simp [bundleUtility,q]
    rw [hqzero] at hy0
    rw [hs, Finset.sum_sub_distrib, Pi.zero_apply, sub_zero] at h
    change 0 ≤ ustar x-u x
    rw [hstar J hx]
    unfold bundleUtility at hyq ⊢
    linarith only [h,hyq,hy0]
  -- The matching yields one binding purchased line at each point of an active cell.
  have hain (J : Finset (Fin m)) (hJ : J.Nonempty)
      (hact : volume (bundleCell q J) ≠ 0) : EqOn g 0 (bundleCell q J) := by
    let A := bundleCell q J
    obtain ⟨z,hz,hmid⟩ := bundleCell_tie_type hd₀ hd₁ hd hdpos hfirst hJ hact
    have hcl : A ⊆ closure (interior A) := by
      rw [(convex_bundleCell q J).closure_interior_eq_closure_of_nonempty_interior
        (let ⟨i,hi⟩ := hJ; ⟨_, hmid i hi⟩)]
      exact subset_closure
    let G : Set (Coordinates m) := ⋃ i : J, {x ∈ A | g (Function.update x i.val 1) = g x}
    have hclosed : IsClosed G := by
      apply isClosed_iUnion_of_finite
      intro i
      exact (isClosed_bundleCell q J).isClosed_eq
        (hg.comp ((continuous_linePair i.val).fst.continuousOn)
          (fun _ hx => (update_one_mem_bundleCell hx i.property).1)) (hg.mono fun _ hx => hx.1)
    have hgood {x : Coordinates m} (hx : x ∈ G) :
        ∃ i ∈ J, g (Function.update x i 1) = g x := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨i.val, i.property, hi.2⟩
    have htie : ∀ᵐ x ∂(volume : Measure (Coordinates m)),
        ∀ K : Finset (Fin m), K ≠ J → ¬ (x ∈ A ∧ x ∈ bundleCell q K) := by
      apply ae_all_iff.2
      intro K
      by_cases hK : K = J
      · exact Eventually.of_forall fun _ h => (h hK).elim
      · exact (ae_iff.2 (by simpa using volume_bundleCell_inter q (Ne.symm hK))).mono fun _ hx _ => hx
    have htieB : ∀ᵐ x ∂bulkWeight n,
        ∀ K : Finset (Fin m), K ≠ J → ¬ (x ∈ A ∧ x ∈ bundleCell q K) :=
      Measure.ae_smul_measure (ae_restrict_of_ae htie) _
    have htieγ : ∀ᵐ xz ∂γ, ∀ K : Finset (Fin m), K ≠ J →
        ¬ (xz.2 ∈ A ∧ xz.2 ∈ bundleCell q K) :=
      ae_of_ae_map measurable_snd.aemeasurable (ae_mono hγ.2 htieB)
    have hγG : ∀ᵐ xz ∂γ, xz.2 ∈ A → xz.2 ∈ G := by
      filter_upwards [htieγ, mem_ae_iff.2 hsupp, hbind] with xz ht hs hb hx
      obtain ⟨K,hK⟩ := mem_iUnion.1 hs
      obtain ⟨i, hi⟩ := mem_iUnion.1 hK
      obtain ⟨hiK, x, hxK, rfl⟩ := mem_iUnion.1 hi
      have heq : K = J := by_contra fun hne => ht K hne ⟨hx,hxK⟩
      subst K
      refine mem_iUnion.2 ⟨⟨i,hiK⟩,hx,?_⟩
      have h := M.binding_bundle_comparison hMp ⟨x,hxK.1⟩ hxK.2 hiK
      have hb' : u (Function.update x i 1) - u x = rentCost (linePair i x) := hb
      have h' : ustar (Function.update x i 1) - ustar x = rentCost (linePair i x) := by
        rw [show ustar (Function.update x i 1) = M.utility ⟨Function.update x i 1,_⟩ from
          extendFromCube_apply _ ⟨_, (update_one_mem_bundleCell hxK hiK).1⟩,
          show ustar x = M.utility ⟨x,hxK.1⟩ from extendFromCube_apply _ ⟨x,hxK.1⟩]
        exact h.2.1.trans h.2.2
      change ustar (Function.update x i 1)-u (Function.update x i 1) = ustar x-u x
      linarith only [hb',h']
    have hmG : MeasurableSet {x | x ∈ A → x ∈ G} := by
      have heq : {x | x ∈ A → x ∈ G} = Aᶜ ∪ G := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [heq]
      exact (isClosed_bundleCell q J).measurableSet.compl.union hclosed.measurableSet
    have hmap : ∀ᵐ x ∂γ.map Prod.snd, x ∈ A → x ∈ G :=
      (ae_map_iff measurable_snd.aemeasurable hmG).2 hγG
    have hex : ∀ᵐ x ∂exclusionWeight n q, x ∈ A → x ∈ G := by
      have hm : ∀ᵐ x ∂exclusionWeight n q, x ∈ bundleCell q ∅ :=
        Measure.ae_smul_measure (ae_restrict_mem (isClosed_bundleCell q ∅).measurableSet (μ := volume)) _
      have hτ := ae_mono (hbulk ▸ Measure.le_add_left (le_refl (exclusionWeight n q))) htieB
      filter_upwards [hm,hτ] with x hx ht hxA
      exact (ht ∅ (Ne.symm hJ.ne_empty) ⟨hxA,hx⟩).elim
    have hAG : ∀ᵐ x ∂(volume : Measure (Coordinates m)).restrict A, x ∈ G := by
      have hB : ∀ᵐ x ∂bulkWeight n, x ∈ A → x ∈ G :=
        hbulk ▸ ae_add_measure_iff.2 ⟨hmap,hex⟩
      have hV : ∀ᵐ x ∂(volume : Measure (Coordinates m)).restrict (unitCube m), x ∈ A → x ∈ G :=
        ae_of_pos_smul (ENNReal.ofReal_pos.2 he) hB
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hx => hx.1) hV,
        ae_restrict_mem (isClosed_bundleCell q J).measurableSet (μ := volume)] with x h hx
      exact h hx
    have hsub : A ⊆ G := by
      refine hcl.trans (closure_minimal ?_ hclosed)
      intro x hx
      by_contra h
      have hU : IsOpen (interior A ∩ Gᶜ) := isOpen_interior.inter hclosed.isOpen_compl
      have hUsub : interior A ∩ Gᶜ ⊆ A := fun _ hz => interior_subset hz.1
      have hnull := measure_mono_null (show interior A ∩ Gᶜ ⊆ Gᶜ from inter_subset_right) (mem_ae_iff.1 hAG)
      rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.2 hUsub] at hnull
      exact (hU.eq_empty_of_measure_zero hnull).le ⟨hx,h⟩
    obtain ⟨i,hi,hiG⟩ := hgood (hsub hz.1)
    let w := Function.update z i ((z i+1)/2)
    have hw : w ∈ interior A := hmid i hi
    have hwA : w ∈ A := interior_subset hw
    have hiw : w i ≤ 1 := hwA.1.2 i
    have hww : Function.update w i 1 = Function.update z i 1 := by simp [w]
    have hgap : g w ≤ g (Function.update w i 1) := by
      let X : BuyerType m := ⟨w, hwA.1⟩
      have h := N.utility_coordinate_slope hN X i (sub_nonneg.2 hiw)
        (by rw [show w i + (1-w i) = 1 by ring]; exact (update_one_mem_bundleCell hwA hi).1)
      have hent : w i + (1-w i) = 1 := by ring
      have h' : u (Function.update w i 1) - u w ≤ 1-w i := by
        rw [show u (Function.update w i 1) = N.utility ⟨_,(update_one_mem_bundleCell hwA hi).1⟩
          from extendFromCube_apply N.utility ⟨_,(update_one_mem_bundleCell hwA hi).1⟩, show u w = N.utility X from extendFromCube_apply _ X]
        simpa only [X,hent] using h.2
      have hm := (M.binding_bundle_comparison hMp X hwA.2 hi).2.1
      have hm' : ustar (Function.update w i 1) - ustar w = 1-w i := by
        rw [show ustar (Function.update w i 1) = M.utility ⟨_,(update_one_mem_bundleCell hwA hi).1⟩
          from extendFromCube_apply M.utility ⟨_,(update_one_mem_bundleCell hwA hi).1⟩, show ustar w = M.utility X from extendFromCube_apply _ X]
        exact hm
      change ustar w-u w ≤ ustar (Function.update w i 1)-u (Function.update w i 1)
      linarith only [h',hm']
    have hw0 : g w = 0 := le_antisymm (by rwa [hww,hiG,hg0 hz.2] at hgap) (hnonneg J hwA)
    have hconc : ConcaveOn ℝ A g := by
      refine ⟨convex_bundleCell q J, fun x hx y hy a b ha hb hab => ?_⟩
      have hz' := (convex_bundleCell q J) hx hy ha hb hab
      have h := (N.convexOn_utility hN).2 hx.1 hy.1 ha hb hab
      change a*(ustar x-u x)+b*(ustar y-u y) ≤ ustar (a • x+b • y)-u (a • x+b • y)
      rw [hstar J hx,hstar J hy,hstar J hz', bundleUtility_convexCombination q J x y hab]
      change u (a • x+b • y) ≤ a*u x+b*u y at h
      linarith only [h]
    exact eq_zero_of_concave_nonneg hconc (fun _ hx => hnonneg J hx) hw hw0
  have hae : g =ᵐ[(volume : Measure (Coordinates m)).restrict (unitCube m)] 0 := by
    rw [restrict_unitCube_eq_sum_cells q]
    apply ae_finsetSum_measure_iff.2
    intro J _
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · exact (ae_restrict_mem (isClosed_bundleCell q ∅).measurableSet).mono fun _ hx => hg0 hx
    by_cases hA : volume (bundleCell q J) = 0
    · rw [Measure.restrict_eq_zero.2 hA]
      simp
    · exact (ae_restrict_mem (isClosed_bundleCell q J).measurableSet).mono fun _ hx => hain J hJ hA hx
  have hG : EqOn g 0 (unitCube m) := by
    refine Measure.eqOn_of_ae_eq hae hg continuousOn_const ?_
    have hc : Convex ℝ (unitCube m) := convex_Icc _ _
    rw [hc.closure_interior_eq_closure_of_nonempty_interior
      (show (interior (unitCube m)).Nonempty from ⟨fun _ => 1/2, mem_interior_cube (by norm_num)⟩)]
    exact subset_closure
  funext x
  have h := hG x.property
  change ustar x.val-u x.val = 0 at h
  exact (sub_eq_zero.1 (by simpa only [ustar,u,extendFromCube_apply] using h)).symm

/-- Optimality and uniqueness of the rent under uniform values. -/
structure Mechanism.UniqueUniformOptimum {m : ℕ} (M : Mechanism m) : Prop where
  truthful : M.Truthful
  individuallyRational : M.IndividuallyRational
  revenue_le : ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → N.revenue ≤ M.revenue
  utility_eq : ∀ N : Mechanism m, N.Truthful → N.IndividuallyRational → M.revenue ≤ N.revenue →
    N.utility = M.utility

theorem exists_sja_with_unique_rent (n : ℕ) :
    ∃ (p q : ℕ → ℝ) (M : Mechanism (n+1)), PriceRecursion (n+1) p ∧
      (∀ j ≤ n+1, q j = min (p j) (p (n+1))) ∧ M.IsBundlePricing q ∧
      M.UniqueUniformOptimum := by
  let e := (n : ℝ)+2
  have he : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : ((n+1 : ℕ) : ℝ) < e := by push_cast; dsimp [e]; linarith
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  obtain ⟨s⟩ := exists_pricePathSolution ha he hm
  let d := s.increments
  let q := partialSum d
  let M := bundleMechanism (n+1) q
  have hd := s.increments_antitone ha he
  have hd₀ (i : Fin (n+1)) : 0 ≤ d i := (s.increments_bounds ha he i).1
  have hd₁ (i : Fin (n+1)) : d i < 1 := (s.increments_bounds ha he i).2
  have hpos : 0 < d 0 := by
    by_contra! h
    have hD := s.deficiency_eq_zero (n+1) (Nat.succ_pos n) le_rfl
    change D (s.entries (n+1)) = 0 at hD
    rw [← s.shortfallEntries_eq (zero_lt_one.trans_le he).ne'] at hD
    have he' : shortfallEntries e d = fun _ => e := by
      ext i
      have hz : d i = 0 := le_antisymm ((hd (Fin.zero_le i)).trans h) (hd₀ i)
      simp [shortfallEntries,hz]
    change D (shortfallEntries e d) = 0 at hD
    rw [he', D_const n (zero_le_one.trans he)] at hD
    exact (mul_pos (by positivity : 0 < e^n) (sub_pos.2 hm)).ne' hD
  have hfirst (i : Fin (n+1)) (hi : 0 < i.val) : d i < d 0 := by
    rcases (hd₀ i).eq_or_lt with h | h
    · exact h.symm ▸ hpos
    · exact s.strict_positive_discounts ha he 0 i hi h
  have hall := s.activeBodyProjectionConditions ha
  obtain ⟨γ,hγ,_,_,heq⟩ := discounted_menu_optimal d hd₀ hd₁ hd hall
  have hp : PriceRecursion (n+1) s.price := by
    have heq : e = (((n+1 : ℕ) : ℝ)+1) := by dsimp [e]; push_cast; ring
    have h {r : ℝ} (s' : PricePathSolution a r (n+1))
        (hr : r = (((n+1 : ℕ) : ℝ)+1)) : PriceRecursion (n+1) s'.price := by
      subst r
      exact s'.priceRecursion ha
    exact h s heq
  refine ⟨s.price, q, M, hp, fun _ hj => s.partialSum_increments ha he hj,
    bundleMechanism_isBundlePricing _ _, bundleMechanism_truthful _ _,
    bundleMechanism_individuallyRational _ (partialSum_zero d), ?_, ?_⟩
  · intro N hN hIR
    exact (N.revenue_le_dualCost hN hIR hγ).trans_eq heq.symm
  · intro N hN hIR hrev
    exact discounted_menu_unique_rent d hd₀ hd₁ hd hpos hfirst hall hN hIR hrev

/-- The SJA rent is unique at every type. Its allocation and expected
payment are unique almost everywhere. A positive-measure set of random
allocations implies strictly lower revenue. -/
theorem sja_outcome_unique (n : ℕ) :
    ∃ (p q : ℕ → ℝ) (M : Mechanism (n+1)), PriceRecursion (n+1) p ∧
      (∀ j ≤ n+1, q j = min (p j) (p (n+1))) ∧ M.IsBundlePricing q ∧
      M.UniqueUniformOptimum ∧ ∀ N : Mechanism (n+1), N.Truthful → N.IndividuallyRational →
        (M.revenue ≤ N.revenue →
          N.utility = M.utility ∧
          ∀ᵐ x ∂typeMeasure (n+1), N.allocation x = M.allocation x ∧ N.payment x = M.payment x) ∧
        (0 < typeMeasure (n+1) {x | ∃ i, 0 < N.allocation x i ∧ N.allocation x i < 1} →
          N.revenue < M.revenue) := by
  classical
  obtain ⟨p,q,M,hp,hq,hM,hopt⟩ := exists_sja_with_unique_rent n
  refine ⟨p,q,M,hp,hq,hM,hopt,fun N hN hIR => ⟨?_,?_⟩⟩
  · intro h
    have he := hopt.utility_eq N hN hIR h
    exact ⟨he,M.ae_outcome_eq_of_utility_eq hopt.truthful hN he⟩
  · intro h
    by_contra! hrev
    have he := hopt.utility_eq N hN hIR hrev
    have hae := M.ae_outcome_eq_of_utility_eq hopt.truthful hN he
    have hn : ∀ᵐ x ∂typeMeasure (n+1), ¬ ∃ i, 0 < N.allocation x i ∧ N.allocation x i < 1 := by
      filter_upwards [hae] with x hxe
      rintro ⟨i,hi,hlt⟩
      obtain ⟨J,_,ha,_⟩ := hM x
      rw [hxe.1,ha i] at hi hlt
      split_ifs at hi hlt <;> linarith
    exact h.ne' (by simpa only [not_not] using ae_iff.1 hn)

/-- In the empty market, the unique optimal rent and payment are zero. -/
theorem zero_goods_unique_uniform_optimum :
    (bundleMechanism 0 (fun _ => 0)).UniqueUniformOptimum := by
  let M := bundleMechanism 0 (fun _ => 0)
  have hpay (x : BuyerType 0) : M.payment x = 0 := by
    obtain ⟨J,_,_,h⟩ := bundleMechanism_isBundlePricing 0 (fun _ => 0) x
    exact h
  have hU (N : Mechanism 0) (x : BuyerType 0) : N.utility x = -N.payment x := by
    simp [Mechanism.utility, Mechanism.reportUtility]
  have hR (N : Mechanism 0) (x : BuyerType 0) : N.revenue = N.payment x := by
    unfold Mechanism.revenue
    rw [show N.payment = (fun _ => N.payment x) from funext fun y => by
      have he : y = x := Subtype.ext (funext fun i => Fin.elim0 i)
      rw [he]]
    simp
  have hR₀ : M.revenue = 0 := (hR M (zeroType 0)).trans (hpay _)
  refine ⟨bundleMechanism_truthful _ _, bundleMechanism_individuallyRational _ rfl, ?_, ?_⟩
  · intro N _ hIR
    rw [hR₀, hR N (zeroType 0)]
    have h := hIR (zeroType 0)
    rw [hU] at h
    linarith only [h]
  · intro N _ hIR hre
    funext x
    have h := hIR x
    rw [hR₀,hR N x] at hre
    rw [hU] at h
    rw [hU,hU,hpay]
    linarith only [h,hre]

end

end SJA.Auction
