module

public import SJA.Auction.OptimalityCriterion
public import SJA.Auction.BundlePriceVariation
import SJA.Auction.CellCharges
import SJA.BlockSections
import SJA.OrderedDeformation
import SJA.Path
import SJA.VertexCharges
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SJA.Auction

noncomputable section

/- A shadow can be measured in the original dimension by filling out
the omitted coordinate. This avoids a separate Jacobian on each face. -/
private def shadowSlab {m : ℕ} (i : Fin m) (A : Set (Coordinates m)) (s : ℝ) :=
  {x : Coordinates m | x i ∈ Icc 0 s ∧ ∃ t : ℝ, Function.update x i t ∈ A}

private theorem shadowSlab_eq {n : ℕ} (i : Fin (n + 1)) (A : Set (Coordinates (n + 1)))
    (s : ℝ) :
    shadowSlab i A s = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i) ⁻¹'
      (Icc (0 : ℝ) s ×ˢ (dropCoordinate i '' A)) := by
  ext x
  change (_ ∧ ∃ t : ℝ, Function.update x i t ∈ A) ↔
    (x i ∈ Icc 0 s ∧ dropCoordinate i x ∈ dropCoordinate i '' A)
  rw [mem_dropCoordinate_image_iff_exists_update]

private theorem shadowSlab_volume {n : ℕ} (i : Fin (n + 1)) (A : Set (Coordinates (n + 1)))
    (s : ℝ) :
    volume (shadowSlab i A s) = ENNReal.ofReal s * volume (dropCoordinate i '' A) := by
  let b := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hμ : MeasurePreserving b volume ((volume : Measure ℝ).prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  rw [shadowSlab_eq, hμ.measure_preimage_emb b.measurableEmbedding,
    Measure.prod_prod, Real.volume_Icc, sub_zero]

private theorem shadowSlab_measurable {m : ℕ} (i : Fin m) {A : Set (Coordinates m)}
    (hA : IsCompact A) (s : ℝ) : MeasurableSet (shadowSlab i A s) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [shadowSlab_eq]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).measurable
      (measurableSet_Icc.prod (hA.image (continuous_dropCoordinate i)).measurableSet)

private theorem shadowSlab_sum {m : ℕ} (b : Coordinates m) {s : ℝ} (hs : 0 < s) :
    (∑ i, (volume (shadowSlab i (K b) s)).toReal) = s * P b := by
  cases m with
  | zero => simp [P]
  | succ n =>
    simp only [shadowSlab_volume, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, P,
      Finset.mul_sum]

private theorem cellProduct {m : ℕ} {d : Coordinates m} (hd₀ : ∀ i, 0 ≤ d i)
    (hd : Antitone d) {s : ℝ} (hs : 0 < s) (J : Finset (Fin m)) (x : Coordinates m) :
    x ∈ bundleCell (partialSum d) J ↔
      (cellCoordinates J s hs.ne' x).1 ∈ K (takePrefix (shortfallEntries s d) (card_finset_fin_le J)) ∧
      (cellCoordinates J s hs.ne' x).2 ∈ outsideCell (partialSum d) J := by
  let F := cellCoordinates J s hs.ne'
  have h := blockPoint_mem_bundleCell_iff_of_discounts d hd₀ hd hs J (F x).1 (F x).2
  rw [← cellCoordinates_symm_apply J s hs.ne', Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at h
  exact h

private theorem cellBlockVolume {m : ℕ} (J : Finset (Fin m)) {s : ℝ} (hs : 0 < s)
    {A : Set (Coordinates J.card)} {C : Set (Coordinates (m - J.card))}
    (hA : MeasurableSet A) (hC : MeasurableSet C) :
    (volume (cellCoordinates J s hs.ne' ⁻¹' (A ×ˢ C))).toReal =
      (s ^ J.card)⁻¹ * ((volume A).toReal * (volume C).toReal) := by
  rw [← Measure.map_apply (cellCoordinates J s hs.ne').measurable (hA.prod hC),
    map_cellCoordinates J hs, smul_apply, smul_eq_mul, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The factorisation of the volume of a purchase region for any discounted menu. -/
theorem discounted_cell_volume {m : ℕ} {d : Coordinates m} (hd₀ : ∀ i, 0 ≤ d i)
    (hd : Antitone d) {s : ℝ} (hs : 0 < s) (J : Finset (Fin m)) :
    (volume (bundleCell (partialSum d) J)).toReal = (s ^ J.card)⁻¹ *
      (V (takePrefix (shortfallEntries s d) (card_finset_fin_le J)) *
        (volume (outsideCell (partialSum d) J)).toReal) := by
  let B := K (takePrefix (shortfallEntries s d) (card_finset_fin_le J))
  have h : bundleCell (partialSum d) J =
      cellCoordinates J s hs.ne' ⁻¹' (B ×ˢ outsideCell (partialSum d) J) :=
    Set.ext (cellProduct hd₀ hd hs J)
  rw [h]
  exact cellBlockVolume J hs (isCompact_K _).measurableSet (isCompact_outsideCell _ _).measurableSet

private theorem shadowSlab_product {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {s : ℝ} (hs : 0 < s)
    (J : Finset (Fin (n + 1))) (k : Fin J.card) :
    shadowSlab (J.orderEmbOfFin rfl k) (bundleCell (partialSum d) J) 1 =
      cellCoordinates J s hs.ne' ⁻¹'
        (shadowSlab k (K (takePrefix (shortfallEntries s d) (card_finset_fin_le J))) s ×ˢ
          outsideCell (partialSum d) J) := by
  let i := J.orderEmbOfFin rfl k
  have hi : i ∈ J := ((J.orderIsoOfFin rfl) k).property
  have hk : selectedIndex hi = k :=
    (J.orderEmbOfFin rfl).injective (orderEmbOfFin_selectedIndex hi)
  let F := cellCoordinates J s hs.ne'
  let B := K (takePrefix (shortfallEntries s d) (card_finset_fin_le J))
  let C := outsideCell (partialSum d) J
  ext x
  have hx : x i ∈ Icc 0 1 ↔ (F x).1 k ∈ Icc 0 s := by
    change x i ∈ Icc 0 1 ↔ (cellCoordinates J s hs.ne' x).1 k ∈ Icc 0 s
    rw [cellCoordinates_fst_apply, Set.mem_Icc, Set.mem_Icc]
    change 0 ≤ x i ∧ x i ≤ 1 ↔ 0 ≤ s * (1 - x i) ∧ s * (1 - x i) ≤ s
    rw [mul_nonneg_iff_of_pos_left hs, mul_le_iff_le_one_right hs]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hu (t : ℝ) : Function.update x i t ∈ bundleCell (partialSum d) J ↔
      Function.update (F x).1 k (s * (1 - t)) ∈ B ∧ (F x).2 ∈ C := by
    rw [cellProduct hd₀ hd hs J, cellCoordinates_update hi, hk]
  change (x i ∈ Icc 0 1 ∧ ∃ t, Function.update x i t ∈ bundleCell (partialSum d) J) ↔
    (((F x).1 k ∈ Icc 0 s ∧ ∃ u, Function.update (F x).1 k u ∈ B) ∧ (F x).2 ∈ C)
  rw [hx]
  constructor
  · rintro ⟨ha, t, ht⟩
    exact ⟨⟨ha, _, ((hu t).1 ht).1⟩, ((hu t).1 ht).2⟩
  · rintro ⟨⟨ha, u, hu'⟩, hc⟩
    refine ⟨ha, 1 - u / s, (hu _).2 ⟨?_, hc⟩⟩
    rwa [show s * (1 - (1 - u / s)) = u by field_simp; ring]

theorem discounted_cell_area {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {s : ℝ} (hs : 0 < s)
    (J : Finset (Fin (n + 1))) :
    (∑ i ∈ J, (volume (dropCoordinate i '' bundleCell (partialSum d) J)).toReal) =
    (s ^ J.card)⁻¹ * (s * P (takePrefix (shortfallEntries s d) (card_finset_fin_le J)) *
      (volume (outsideCell (partialSum d) J)).toReal) := by
  let A := bundleCell (partialSum d) J
  let B := K (takePrefix (shortfallEntries s d) (card_finset_fin_le J))
  let C := outsideCell (partialSum d) J
  have h (k : Fin J.card) :
      (volume (dropCoordinate (J.orderEmbOfFin rfl k) '' A)).toReal =
        (s ^ J.card)⁻¹ * ((volume (shadowSlab k B s)).toReal * (volume C).toReal) := by
    have hu := shadowSlab_volume (J.orderEmbOfFin rfl k) A 1
    rw [ENNReal.ofReal_one, one_mul] at hu
    rw [← hu, shadowSlab_product hd₀ hd hs]
    exact cellBlockVolume J hs (shadowSlab_measurable k (isCompact_K _) _)
      (isCompact_outsideCell _ _).measurableSet
  have hr : (∑ i ∈ J, (volume (dropCoordinate i '' A)).toReal) =
      ∑ k, (volume (dropCoordinate (J.orderEmbOfFin rfl k) '' A)).toReal := by
    conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    rfl
  rw [hr, ← shadowSlab_sum _ hs, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => h k

private theorem cellArea_total {n : ℕ} (q : ℕ → ℝ) (J : Finset (Fin (n + 1))) :
    (cellArea q J univ).toReal =
      ∑ i ∈ J, (volume (dropCoordinate i '' bundleCell q J)).toReal := by
  have h (i : Fin (n + 1)) :
      lineArea (bundleCell q J) i univ = volume (dropCoordinate i '' bundleCell q J) := by
    unfold lineArea
    have hc : Continuous (fun y : Coordinates n => fibrePoint i y 1) :=
      continuous_fibrePoint i continuous_id continuous_const
    rw [Measure.map_apply hc.measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  rw [cellArea, measure_finset_sum_apply _ _ MeasurableSet.univ]
  simp_rw [h]
  exact ENNReal.toReal_sum fun i _ =>
    ((isCompact_bundleCell q J).image (continuous_dropCoordinate i)).measure_lt_top.ne

/-- Each bundle contributes its deficiency multiplied by the volume of
the omitted block and the change of units. The scale need not be the
number of available goods plus one. -/
theorem discounted_cell_contribution {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd : Antitone d) {s : ℝ} (hs : 0 < s)
    (J : Finset (Fin (n + 1))) :
    s * (volume (bundleCell (partialSum d) J)).toReal -
      (cellArea (partialSum d) J univ).toReal =
    (s / s ^ J.card) * (volume (outsideCell (partialSum d) J)).toReal *
      D (takePrefix (shortfallEntries s d) (card_finset_fin_le J)) := by
  rw [discounted_cell_volume hd₀ hd hs, cellArea_total, discounted_cell_area hd₀ hd hs, D]
  ring

theorem discounted_price_derivative {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    let s := (n : ℝ) + 2
    HasDerivAt (fun ε => (offerMechanism (n + 1) (perturbedBundlePrices (partialSum d) J ε)).revenue)
      ((s / s ^ J.card) * (volume (outsideCell (partialSum d) J)).toReal *
        D (takePrefix (shortfallEntries s d) (card_finset_fin_le J))) 0 := by
  have h := offerMechanism_bundle_price_hasDerivAt d hd₁ hJ
  rw [← cellArea_total, discounted_cell_contribution hd₀ hd (show 0 < (n : ℝ) + 2 by positivity)] at h
  exact h

private theorem menu_mono {m : ℕ} {d : Coordinates m} (hd₀ : ∀ i, 0 ≤ d i) :
    Monotone (partialSum d) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k.val < i
  · simp [hk, hk.trans_le hij]
  · simp only [hk, ↓reduceIte]
    split <;> simp [hd₀]

private theorem full_outside {m : ℕ} (q : ℕ → ℝ) (J : Finset (Fin m)) (h : J.card = m) :
    outsideCell q J = unitCube (m - J.card) := by
  refine Set.Subset.antisymm (fun _ hz => hz.1) ?_
  intro z hz
  refine ⟨hz, fun T hT => ?_⟩
  have ht := card_finset_fin_le (J ∪ T)
  rw [Finset.card_union_of_disjoint hT] at ht
  have ht' : T = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [ht']

private theorem outside_pos {m : ℕ} {d : Coordinates m} (hd₀ : ∀ i, 0 ≤ d i)
    (hd₁ : ∀ i, d i < 1) (J : Finset (Fin m)) (h : ∀ h : J.card < m, 0 < d ⟨J.card, h⟩) :
    0 < (volume (outsideCell (partialSum d) J)).toReal := by
  rcases (card_finset_fin_le J).eq_or_lt with he|hl
  · rw [full_outside _ _ he, volume_unitCube, ENNReal.toReal_one]
    exact zero_lt_one
  let k : Fin m := ⟨J.card, hl⟩
  let c := d k / ((m : ℝ) + 1)
  have hc : 0 < c := div_pos (h hl) (by positivity)
  have hc' : c ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
    linarith [hd₁ k, Nat.cast_nonneg (α := ℝ) m]
  let B := Icc (0 : Coordinates (m - J.card)) (fun _ => c)
  have hB : B ⊆ outsideCell (partialSum d) J := by
    intro z hz
    refine ⟨⟨hz.1, fun i => (hz.2 i).trans hc'⟩, fun T hT => ?_⟩
    rcases T.eq_empty_or_nonempty with ht | ht
    · simp [ht]
    have hi : partialSum d (k.val + 1) ≤ partialSum d (J.card + T.card) :=
      menu_mono hd₀ (Nat.add_le_add_left (Finset.card_pos.mpr ht) _)
    rw [partialSum_add_entry] at hi
    calc
      _ ≤ ∑ _ ∈ T, c := by
        apply Finset.sum_le_sum
        intro i hi'
        have hn : i ∉ J := fun hmem => Finset.disjoint_left.mp hT hmem hi'
        rw [blockPoint_apply_notMem hn]
        exact hz.2 _
      _ = T.card * c := by simp
      _ ≤ ((m : ℝ) + 1) * c := by
        apply mul_le_mul_of_nonneg_right _ hc.le
        exact (Nat.cast_le.mpr (card_finset_fin_le T)).trans (by linarith)
      _ = d k := mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)
      _ ≤ _ := le_sub_iff_add_le'.mpr hi
  have hv : (volume B).toReal = c ^ (m - J.card) := by
    change (volume (Icc (fun _ : Fin (m - J.card) => (0 : ℝ)) (fun _ => c))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hc.le)]
    simp
  exact (hv.symm ▸ pow_pos hc (m - J.card)).trans_le
    (measureReal_mono hB (isCompact_outsideCell _ _).measure_lt_top.ne)

/-- A cell, including the no-purchase cell, has positive volume exactly when the next
marginal price is positive. The condition is vacuous for the grand bundle. -/
theorem discounted_cell_active_iff {m : ℕ} {d : Coordinates m}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (J : Finset (Fin m)) :
    volume (bundleCell (partialSum d) J) ≠ 0 ↔ ∀ h : J.card < m, 0 < d ⟨J.card, h⟩ := by
  constructor
  · intro hJ hj
    by_contra! h
    apply hJ
    apply volume_bundleCell_of_flat_price hj
    apply le_antisymm (menu_mono hd₀ hj.le)
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < J.card
    · simp [hi, i.isLt]
    · have hle : d i ≤ 0 := (hd (show (⟨J.card, hj⟩ : Fin m) ≤ i from le_of_not_gt hi)).trans h
      simpa [hi, i.isLt] using hle
  · intro hJ
    have hV : 0 < V (takePrefix (shortfallEntries 1 d) (card_finset_fin_le J)) := by
      by_cases hm : m = 0
      · exact V_pos_of_uniform_lower_bound zero_lt_one fun i => by
          exact False.elim ((Nat.not_lt_zero i.val) (hm ▸ i.isLt.trans_le (card_finset_fin_le J)))
      let k : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      apply V_pos_of_uniform_lower_bound (sub_pos.mpr (hd₁ k))
      intro i
      change 1 - d k ≤ 1 * (1 - d (Fin.castLE _ i))
      rw [one_mul]
      exact sub_le_sub_left (hd (Nat.zero_le _)) _
    have hv := discounted_cell_volume hd₀ hd zero_lt_one J
    have hp : 0 < (volume (bundleCell (partialSum d) J)).toReal := by
      rw [hv, one_pow, inv_one, one_mul]
      exact mul_pos hV (outside_pos hd₀ hd₁ J hJ)
    exact fun h => by rw [h, ENNReal.toReal_zero] at hp; exact lt_irrefl _ hp

/-- A size is active if a nonempty bundle of that size sells on a set of positive volume. -/
def SizeSells {m : ℕ} (d : Coordinates m) (r : ℕ) : Prop :=
  ∃ J : Finset (Fin m), J.Nonempty ∧ J.card = r ∧ volume (bundleCell (partialSum d) J) ≠ 0

@[simp] theorem not_sizeSells_zero {m : ℕ} (d : Coordinates m) : ¬ SizeSells d 0 := by
  rintro ⟨J, hj, hcard, _⟩
  exact (Finset.card_pos.mpr hj).ne' hcard

theorem sizeSells_iff {m : ℕ} {d : Coordinates m}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    {r : ℕ} (hr : r ≤ m) :
    SizeSells d r ↔ 0 < r ∧ ∀ h : r < m, 0 < d ⟨r, h⟩ := by
  constructor
  · rintro ⟨J, hj, rfl, hJ⟩
    exact ⟨Finset.card_pos.mpr hj, (discounted_cell_active_iff hd₀ hd₁ hd J).1 hJ⟩
  · rintro ⟨hr₀, h⟩
    obtain ⟨J, _, he⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (Fin m)).card by simpa using hr)
    refine ⟨J, Finset.card_pos.mp (by rwa [he]), he, (discounted_cell_active_iff hd₀ hd₁ hd J).2 ?_⟩
    rwa [he]

/-- Changing the price of one labelled bundle, with all other prices fixed. -/
def MenuFirstOrder {n : ℕ} (d : Coordinates (n + 1)) : Prop :=
  ∀ J : Finset (Fin (n + 1)), J.Nonempty → volume (bundleCell (partialSum d) J) ≠ 0 →
    HasDerivAt (fun ε => (offerMechanism (n + 1) (perturbedBundlePrices (partialSum d) J ε)).revenue)
      0 0

def restrictedTrade {m : ℕ} (d : Coordinates m) (r : ℕ) : ℝ :=
  (volume (strictTradeRegion r (partialSum d))).toReal

theorem menu_first_order_iff_balance {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d) :
    MenuFirstOrder d ↔ ∀ r, 0 < r → ∀ hr : r ≤ n + 1, SizeSells d r →
      D (takePrefix (shortfallEntries ((n : ℝ) + 2) d) hr) = 0 := by
  constructor
  · rintro h r _ hr ⟨J, hj, rfl, hJ⟩
    have he := (discounted_price_derivative hd₀ hd₁ hd hj).unique (h J hj hJ)
    have hpos := outside_pos hd₀ hd₁ J ((discounted_cell_active_iff hd₀ hd₁ hd J).1 hJ)
    exact (mul_eq_zero.mp he).resolve_left (mul_pos (by positivity) hpos).ne'
  · intro h J hj hJ
    have he := discounted_price_derivative hd₀ hd₁ hd hj
    dsimp only at he
    rw [h J.card (Finset.card_pos.mpr hj) (card_finset_fin_le J) ⟨J, hj, rfl, hJ⟩, mul_zero] at he
    exact he

private theorem restricted_trade_eq {m r : ℕ} (d : Coordinates m) (hr : r ≤ m) :
    restrictedTrade d r = restrictedTrade (takePrefix d hr) r := by
  have he : strictTradeRegion r (partialSum d) = strictTradeRegion r (partialSum (takePrefix d hr)) := by
    ext x
    change (_ ∧ ∃ J : Finset (Fin r), J.Nonempty ∧ 0 < bundleUtility _ x J) ↔
      (_ ∧ ∃ J : Finset (Fin r), J.Nonempty ∧ 0 < bundleUtility _ x J)
    have hu (J : Finset (Fin r)) :
        bundleUtility (partialSum (takePrefix d hr)) x J = bundleUtility (partialSum d) x J := by
      rw [bundleUtility, bundleUtility, partialSum_takePrefix _ _ (card_finset_fin_le J)]
    simp only [hu]
  unfold restrictedTrade
  rw [he]

/-- When all smaller active sizes are balanced, the grand bundle alone
accounts for the weight discrepancy in the restricted market. -/
theorem discounted_trade_balance {m r : ℕ} {d : Coordinates m}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    {s : ℝ} (hs : 0 < s) (hr₀ : 0 < r) (hr : r ≤ m)
    (hbal : ∀ j, 0 < j → ∀ hj : j < r, SizeSells d j →
      D (takePrefix (shortfallEntries s d) (hj.le.trans hr)) = 0) :
    D (takePrefix (shortfallEntries s d) hr) =
      s ^ r * (restrictedTrade d r - (r : ℝ) / s) := by
  cases r with
  | zero => omega
  | succ k =>
    let a := takePrefix d hr
    let q := partialSum a
    have ha₀ : ∀ i, 0 ≤ a i := fun i => hd₀ (Fin.castLE hr i)
    have ha₁ : ∀ i, a i < 1 := fun i => hd₁ (Fin.castLE hr i)
    have ha : Antitone a := fun _ _ h => hd h
    let w (J : Finset (Fin (k + 1))) :=
      s * (volume (bundleCell q J)).toReal - (cellArea q J univ).toReal
    have hw (J : Finset (Fin (k + 1))) (hj : J.Nonempty) (hlt : J.card < k + 1) :
        w J = 0 := by
      have h := discounted_cell_contribution ha₀ ha hs J
      by_cases hJ : volume (bundleCell q J) ≠ 0
      · have hp := (discounted_cell_active_iff ha₀ ha₁ ha J).1 hJ hlt
        have hsell : SizeSells d J.card := (sizeSells_iff hd₀ hd₁ hd (hlt.le.trans hr)).2
          ⟨Finset.card_pos.mpr hj, fun _ => hp⟩
        have hD : D (takePrefix (shortfallEntries s a) (card_finset_fin_le J)) = 0 :=
          hbal J.card (Finset.card_pos.mpr hj) hlt hsell
        rw [hD, mul_zero] at h
        exact h
      · have hv : (volume (outsideCell q J)).toReal = 0 := by
          have hvol := discounted_cell_volume ha₀ ha hs J
          have hv₀ := not_ne_iff.mp hJ
          rw [hv₀, ENNReal.toReal_zero] at hvol
          have hv' : 0 < V (takePrefix (shortfallEntries s a) (card_finset_fin_le J)) := by
            apply V_pos_of_uniform_lower_bound (mul_pos hs (sub_pos.mpr (ha₁ 0)))
            intro i
            exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ha (Fin.zero_le _)) _) hs.le
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hvol.symm).resolve_left
            (by positivity))).resolve_left hv'.ne'
        change (volume (outsideCell (partialSum a) J)).toReal = 0 at hv
        rw [hv, mul_zero, zero_mul] at h
        exact h
    let U : Finset (Fin (k + 1)) := Finset.univ
    have hU : U.card = k + 1 := by simp [U]
    have hsum : s * restrictedTrade d (k + 1) - ((k : ℝ) + 1) = w U := by
      rw [restricted_trade_eq d hr]
      refine (trade_weight_eq_sum_cells a ha₁ s).trans ?_
      change (∑ J ∈ Finset.univ.erase (∅ : Finset (Fin (k + 1))), w J) = w U
      apply Finset.sum_eq_single_of_mem U
      · exact Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr
          (Finset.card_pos.mp (by omega)), Finset.mem_univ _⟩
      · intro J hJ hne
        have hlt : J.card < U.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J, hne⟩)
        exact hw J (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hJ).1) (hlt.trans_eq hU)
    have hu : w U = (s / s ^ (k + 1)) * D (takePrefix (shortfallEntries s d) hr) := by
      have h := discounted_cell_contribution ha₀ ha hs U
      rw [full_outside _ U hU, volume_unitCube, ENNReal.toReal_one, mul_one] at h
      refine h.trans ?_
      have he (j : ℕ) (hj : j ≤ k + 1) (hj' : j = k + 1) :
          s / s ^ j * D (takePrefix (shortfallEntries s a) hj) =
            s / s ^ (k + 1) * D (takePrefix (shortfallEntries s d) hr) := by
        subst j
        rfl
      exact he _ (card_finset_fin_le U) hU
    rw [hu] at hsum
    rw [Nat.cast_succ]
    field_simp at hsum ⊢
    linarith

/-- Section 5.2. The joint first-order conditions are equivalent to the
restricted-market trade equations at precisely the sizes that sell. -/
theorem first_order_iff_trade {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d) :
    MenuFirstOrder d ↔ ∀ r, 0 < r → r ≤ n + 1 → SizeSells d r →
      restrictedTrade d r = (r : ℝ) / ((n : ℝ) + 2) := by
  rw [menu_first_order_iff_balance hd₀ hd₁ hd]
  have hs : 0 < (n : ℝ) + 2 := by positivity
  constructor
  · intro hb r hr₀ hr hS
    have h := discounted_trade_balance hd₀ hd₁ hd hs hr₀ hr
      (fun j hj₀ hj => hb j hj₀ (hj.le.trans hr))
    rw [hb r hr₀ hr hS] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pow_pos hs r).ne')
  · intro ht r
    refine Nat.strong_induction_on r ?_
    intro r ih hr₀ hr hS
    rw [discounted_trade_balance hd₀ hd₁ hd hs hr₀ hr
      (fun j hj₀ hj => ih j hj hj₀ (hj.le.trans hr)), ht r hr₀ hr hS, sub_self, mul_zero]

/-- At sizes that do not sell, the weak trade inequality is enough to
supply the prefix inequalities required in Theorem 4. -/
theorem projections_of_first_order {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hf : MenuFirstOrder d)
    (hu : ∀ r, 0 < r → r ≤ n + 1 → ¬ SizeSells d r →
      (r : ℝ) / ((n : ℝ) + 2) ≤ restrictedTrade d r) :
    ActiveBodyProjectionConditions d := by
  let s := (n : ℝ) + 2
  have hs : 0 < s := by unfold s; positivity
  have hb := (menu_first_order_iff_balance hd₀ hd₁ hd).mp hf
  have hD (r : ℕ) (hr₀ : 0 < r) (hr : r ≤ n + 1) :
      0 ≤ D (takePrefix (shortfallEntries s d) hr) := by
    by_cases h : SizeSells d r
    · exact (hb r hr₀ hr h).ge
    rw [discounted_trade_balance hd₀ hd₁ hd hs hr₀ hr
      (fun j hj₀ hj => hb j hj₀ (hj.le.trans hr))]
    exact mul_nonneg (pow_pos hs _).le (sub_nonneg.mpr (hu r hr₀ hr h))
  intro J j hj hv
  let hle : j + 1 ≤ n + 1 := hj ▸ card_finset_fin_le J
  let b := takePrefix (shortfallEntries s d) hle
  have hJ : J.Nonempty := Finset.card_pos.mp (by rw [hj]; exact Nat.succ_pos j)
  have he : D b = 0 := hb _ (Nat.succ_pos j) hle ⟨J, hJ, hj, hv⟩
  have hpos (i : Fin (j + 1)) : 0 < b i := mul_pos hs (sub_pos.mpr (hd₁ _))
  have hsort : Sorted b :=
    ⟨fun i => (hpos i).le, fun _ _ h => mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hd h) _) hs.le⟩
  refine ⟨he, fun E hE hsub => sim_body_isoperimetric hsort (hpos 0) ?_ he hE hsub⟩
  exact fun k hk₀ hk => hD k hk₀ (hk.le.trans hle)

/-- The first-order conditions at active sizes and the trade inequalities
at inactive sizes suffice for optimality among all feasible mechanisms. -/
theorem optimal_of_first_order {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hf : MenuFirstOrder d)
    (hu : ∀ r, 0 < r → r ≤ n + 1 → ¬ SizeSells d r →
      (r : ℝ) / ((n : ℝ) + 2) ≤ restrictedTrade d r) :
    let M := bundleMechanism (n + 1) (partialSum d)
    ∃ γ, DualFeasible n γ ∧ M.revenue = sSup (primalRevenues (n + 1)) ∧
      M.revenue = sInf (dualCosts n) ∧ M.revenue = dualCost γ :=
  discounted_menu_optimal d hd₀ hd₁ hd (projections_of_first_order hd₀ hd₁ hd hf hu)

/-- If every positive quantity sells, the price first-order conditions alone suffice. -/
theorem optimal_of_first_order_all_sizes {n : ℕ} {d : Coordinates (n + 1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hf : MenuFirstOrder d) (hall : ∀ r, 0 < r → r ≤ n + 1 → SizeSells d r) :
    let M := bundleMechanism (n + 1) (partialSum d)
    ∃ γ, DualFeasible n γ ∧ M.revenue = sSup (primalRevenues (n + 1)) ∧
      M.revenue = sInf (dualCosts n) ∧ M.revenue = dualCost γ :=
  optimal_of_first_order hd₀ hd₁ hd hf
    (fun r hr₀ hr hu => (hu (hall r hr₀ hr)).elim)


/-- The effective SJA menu meets the restricted-market inequalities at
all sizes, with equality at every size that sells. -/
theorem PricePathSolution.effective_trade {a : ℕ → ℝ} {m r : ℕ}
    (s : PricePathSolution a ((m : ℝ) + 1) m) (ha : StrictCalibratedSequence a)
    (hr₀ : 0 < r) (hr : r ≤ m) :
    (r : ℝ) / ((m : ℝ) + 1) ≤ restrictedTrade s.increments r ∧
    (SizeSells s.increments r →
      restrictedTrade s.increments r = (r : ℝ) / ((m : ℝ) + 1)) := by
  have he : 1 ≤ (m : ℝ) + 1 := by simp
  have hp : 0 < ((m : ℝ) + 1) ^ r := by positivity
  have h := s.trade_balance ha hr₀ hr
  change _ = _ * (restrictedTrade s.increments r - _) at h
  constructor
  · have hn := s.deficiency_effective_nonnegative ha he hr₀ hr
    rw [h] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)
  · rintro ⟨J, hj, rfl, hJ⟩
    rw [s.deficiency_active_eq_zero ha he J hj hJ] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hp.ne')

/-- In particular, changing the price of a single active SJA bundle has
zero first-order effect on revenue. -/
theorem PricePathSolution.active_first_order {a : ℕ → ℝ} {n : ℕ}
    (s : PricePathSolution a (((n + 1 : ℕ) : ℝ) + 1) (n + 1))
    (ha : StrictCalibratedSequence a) : MenuFirstOrder s.increments := by
  have he : 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [first_order_iff_trade (fun i => (s.increments_bounds ha he i).1)
    (fun i => (s.increments_bounds ha he i).2) (s.increments_antitone ha he)]
  intro r hr₀ hr hs
  rw [(s.effective_trade ha hr₀ hr).2 hs, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

/-- The rent gain of a rival on the faces is bounded by the gain in the
cell, with the two integrals weighted as in the revenue identity. -/
theorem discounted_cell_rent_gain {n : ℕ} {d : Coordinates (n+1)}
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∀ i, d i < 1) (hd : Antitone d)
    (hall : ActiveBodyProjectionConditions d) {J : Finset (Fin (n+1))} (hJ : J.Nonempty)
    {N : Mechanism (n+1)} (hN : N.Truthful) :
    let q := partialSum d
    let F := utilityGap (bundleMechanism (n+1) q) N
    (∫ x, F x ∂cellArea q J) ≤ ((n : ℝ) + 2) * ∫ z in bundleCell q J, F z := by
  let q := partialSum d
  let M := bundleMechanism (n+1) q
  let F := utilityGap M N
  have hM := bundleMechanism_isBundlePricing (n+1) q
  have hF : Measurable F :=
    measurable_extendFromCube (N.measurable_utility.sub M.measurable_utility)
  have hc : ContinuousOn F (unitCube (n+1)) :=
    continuousOn_utilityGap (bundleMechanism_truthful _ _) hN
  have he : 0 < (n : ℝ) + 2 := by positivity
  obtain ⟨γ, _, hR, hf, hs⟩ := exists_cell_matching_of_hall hd₀ hd₁ hd he J hJ (hall J)
  have hp : ∀ᵐ p ∂γ, p.1 ∈ unitCube (n+1) ∧ p.2 ∈ unitCube (n+1) ∧ F p.1 ≤ F p.2 := by
    filter_upwards [mem_ae_iff.mpr hR] with p hp
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hp
    obtain ⟨hi, z, hz, rfl⟩ := mem_iUnion.mp hi'
    let y : BuyerType (n+1) := ⟨z, hz.1⟩
    let x : BuyerType (n+1) := ⟨Function.update z i 1, (update_one_mem_bundleCell hz hi).1⟩
    have hx : M.utility x - M.utility y = rentCost (x.val, y.val) :=
      (Mechanism.binding_bundle_comparison hM y hz.2 hi).2.1.trans
        (Mechanism.binding_bundle_comparison hM y hz.2 hi).2.2
    refine ⟨x.property, y.property, ?_⟩
    change extendFromCube (fun w => N.utility w - M.utility w) x.val ≤
      extendFromCube (fun w => N.utility w - M.utility w) y.val
    rw [extendFromCube_apply, extendFromCube_apply]
    linarith only [hx, N.rent_difference_le_cost hN x y]
  have hi (g : Coordinates (n+1) × Coordinates (n+1) → Coordinates (n+1))
      (hg : Measurable g) (hu : ∀ᵐ p ∂γ, g p ∈ unitCube (n+1)) :
      Integrable (fun p => F (g p)) γ := by
    have hm : ∀ᵐ x ∂γ.map g, x ∈ unitCube (n+1) :=
      (ae_map_iff hg.aemeasurable (measurableSet_unitCube _)).mpr hu
    apply (integrable_map_measure hF.aestronglyMeasurable hg.aemeasurable).mp
    have hint := hc.integrableOn_compact (μ := γ.map g) (isCompact_unitCube _)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hint
  have hle : (∫ x, F x ∂γ.map Prod.fst) ≤ ∫ z, F z ∂γ.map Prod.snd := by
    rw [integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
    exact integral_mono_ae (hi _ measurable_fst (hp.mono fun _ h => h.1))
      (hi _ measurable_snd (hp.mono fun _ h => h.2.1)) (hp.mono fun _ h => h.2.2)
  rw [hf, hs, integral_smul_measure, ENNReal.toReal_ofReal he.le, smul_eq_mul] at hle
  exact hle

end

end SJA.Auction
