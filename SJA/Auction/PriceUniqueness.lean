module

public import SJA.Auction.PriceEquations
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SJA.Auction

noncomputable section

theorem priceRegion_congr {r : ℕ} {p q : ℕ → ℝ}
    (h : ∀ j, 0 < j → j ≤ r → p j = q j) : priceRegion r p = priceRegion r q := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, fun J hJ => ?_⟩
    rw [← h J.card (Finset.card_pos.2 hJ) (card_finset_fin_le J)]
    exact hx.2 J hJ
  · intro hx
    refine ⟨hx.1, fun J hJ => ?_⟩
    rw [h J.card (Finset.card_pos.2 hJ) (card_finset_fin_le J)]
    exact hx.2 J hJ

theorem priceStep_congr {m r : ℕ} {p q : ℕ → ℝ} {v : ℝ}
    (h : ∀ j, 0 < j → j < r → p j = q j) : PriceStep m r p v ↔ PriceStep m r q v := by
  have hR : priceRegion r (Function.update p r v) = priceRegion r (Function.update q r v) := by
    apply priceRegion_congr
    intro j hj hjr
    rcases eq_or_lt_of_le hjr with rfl | hlt
    · simp
    · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne, h _ hj hlt]
  unfold PriceStep PriceEquation
  rw [hR]

private theorem PriceEquation.priceStep {m r : ℕ} {p : ℕ → ℝ} (h : PriceEquation m r p) :
    PriceStep m r p (p r) := by simpa [PriceStep] using h

private theorem priceRegion_update_mono (r : ℕ) (p : ℕ → ℝ) {v w : ℝ} (h : v ≤ w) :
    priceRegion r (Function.update p r v) ⊆ priceRegion r (Function.update p r w) := by
  intro x hx
  refine ⟨hx.1, fun J hJ => ?_⟩
  have hJ' := hx.2 J hJ
  by_cases he : J.card = r
  · rw [he, Function.update_self] at hJ' ⊢
    exact hJ'.trans h
  · simpa only [Function.update_of_ne he] using hJ'

private theorem volume_priceRegion_ne_top (r : ℕ) (p : ℕ → ℝ) : volume (priceRegion r p) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [volume_unitCube]) (measure_mono (fun _ hx => hx.1) :
    volume (priceRegion r p) ≤ volume (unitCube r))

/-- A point with all the proper inequalities strict makes the volume
strictly increasing across its total value. -/
theorem volume_priceRegion_strict_at {r : ℕ} (hr : 0 < r) (p : ℕ → ℝ) {z : Coordinates r}
    (hz₀ : ∀ i, 0 < z i) (hz₁ : ∀ i, z i < 1)
    (hz : ∀ J : Finset (Fin r), J.Nonempty → J.card < r → (∑ i ∈ J, z i) < p J.card)
    {v w : ℝ} (hv : v ≤ ∑ i, z i) (hw : (∑ i, z i) ≤ w) (hvw : v < w) :
    (volume (priceRegion r (Function.update p r v))).toReal <
      (volume (priceRegion r (Function.update p r w))).toReal := by
  let U : Set (Coordinates r) := (⋂ i : Fin r, {x | 0 < x i ∧ x i < 1}) ∩
    ⋂ J : Finset (Fin r), ⋂ _ : J.Nonempty ∧ J.card < r, {x | (∑ i ∈ J, x i) < p J.card}
  have hU : IsOpen U := (isOpen_iInter_of_finite fun i =>
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)).preimage (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun J => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_finsetSum J fun i _ => continuous_apply i) continuous_const)
  have hzU : z ∈ U := ⟨mem_iInter.2 fun i => ⟨hz₀ i, hz₁ i⟩,
    mem_iInter.2 fun J => mem_iInter.2 fun h => hz J h.1 h.2⟩
  let c : ℝ := ∑ i, z i
  let shift (t : ℝ) : Coordinates r := fun i => z i + t / (r : ℝ)
  have hc : Continuous shift := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => z i + t / (r : ℝ))
    fun_prop
  have ht₀ : shift 0 ∈ U := by simpa [shift] using hzU
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ shift ⁻¹' U := (hU.preimage hc).mem_nhds ht₀
  obtain ⟨l, u, ⟨hl, hu⟩, hLU⟩ := hnear.exists_Ioo_subset
  have hsmall : max l (v - c) < min u (w - c) :=
    max_lt_iff.2 ⟨lt_min (hl.trans hu) (hl.trans_le (sub_nonneg.2 hw)),
      lt_min ((sub_nonpos.2 hv).trans_lt hu) (sub_lt_sub_right hvw c)⟩
  obtain ⟨t, ht, ht'⟩ := exists_between hsmall
  have hsum : (∑ i, shift t i) = c + t := by
    have hr' : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    simp only [shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change c + (r : ℝ) * (t / r) = c + t
    field_simp
  let O := U ∩ {x : Coordinates r | (∑ i, x i) ∈ Ioo v w}
  have ho : IsOpen O := hU.inter (isOpen_Ioo.preimage (continuous_finsetSum _ fun i _ => continuous_apply i))
  have hne : O.Nonempty := by
    refine ⟨shift t, hLU ⟨(le_max_left _ _).trans_lt ht, ht'.trans_le (min_le_left _ _)⟩, ?_⟩
    have hl' := (le_max_right _ _).trans_lt ht
    have hu' := ht'.trans_le (min_le_right _ _)
    change (∑ i, shift t i) ∈ Ioo v w
    rw [hsum]
    exact ⟨by linarith only [hl'], by linarith only [hu']⟩
  have hs : O ⊆ priceRegion r (Function.update p r w) := by
    intro x hx
    have hcube (i : Fin r) : 0 < x i ∧ x i < 1 := mem_iInter.1 hx.1.1 i
    refine ⟨⟨fun i => (hcube i).1.le, fun i => (hcube i).2.le⟩, fun J hJ => ?_⟩
    rcases eq_or_lt_of_le (card_finset_fin_le J) with he | hlt
    · have huJ : J = Finset.univ := Finset.eq_univ_of_card J (by simp [he])
      rw [he, Function.update_self, huJ]
      exact hx.2.2.le
    · rw [Function.update_of_ne hlt.ne]
      exact (show (∑ i ∈ J, x i) < p J.card from mem_iInter.1 (mem_iInter.1 hx.1.2 J) ⟨hJ, hlt⟩).le
  have hd : Disjoint (priceRegion r (Function.update p r v)) O := by
    apply disjoint_left.2
    intro x hx hO
    have htot := hx.2 Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩)
    rw [Finset.card_univ, Fintype.card_fin, Function.update_self] at htot
    exact hO.2.1.not_ge htot
  have hOμ : 0 < volume O := ho.measure_pos volume hne
  apply (ENNReal.toReal_lt_toReal (volume_priceRegion_ne_top r _) (volume_priceRegion_ne_top r _)).2
  calc
    volume (priceRegion r (Function.update p r v)) < volume (priceRegion r (Function.update p r v)) + volume O :=
      ENNReal.lt_add_right (volume_priceRegion_ne_top r _) hOμ.ne'
    _ = volume (priceRegion r (Function.update p r v) ∪ O) := (measure_union hd ho.measurableSet).symm
    _ ≤ _ := measure_mono (union_subset (priceRegion_update_mono r p hvw.le) hs)

theorem PricePathSolution.reduction_pos {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (he : 1 ≤ e) {r : ℕ} (hr₀ : 0 < r) (hr : r ≤ m)
    (hre : (r : ℝ) < e) : 0 < s.reduction r := by
  apply lt_of_le_of_ne (s.reduction_mem r hr).1
  intro hz
  have h := s.deficiency_eq_zero r hr₀ hr
  rw [← hz, pricePath_at_zero] at h
  cases r with
  | zero => omega
  | succ n =>
    rw [D_const n (zero_le_one.trans he)] at h
    exact (mul_pos (pow_pos (zero_lt_one.trans_le he) n) (sub_pos.2 hre)).ne' h

private theorem PricePathSolution.scaled_nonconstant {a : ℕ → ℝ} {e : ℝ} {m n : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (hn : 0 < n) (hr : n + 1 ≤ m) (hre : ((n + 1 : ℕ) : ℝ) < e) :
    ∃ j k, s.scaledReflectedEntries (n + 1) j < s.scaledReflectedEntries (n + 1) k := by
  obtain ⟨i, hi, hae, ht⟩ := exists_pricePath_segment
    (s.reduction_pos he (Nat.succ_pos n) hr hre) (s.reduction_mem _ hr).2
  obtain ⟨j, k, hjk⟩ := pricePath_nonconstant_on_segment ha hn ⟨i, hi⟩ hi hae.le ht
  refine ⟨k.rev, j.rev, ?_⟩
  change e⁻¹ * (e - s.entries (n + 1) k.rev.rev) < e⁻¹ * (e - s.entries (n + 1) j.rev.rev)
  simp only [Fin.rev_rev]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hjk e) (inv_pos.2 (zero_lt_one.trans_le he))

private theorem PricePathSolution.exists_strict_centroid {a : ℕ → ℝ} {e : ℝ} {n m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    (hn : 0 < n) (hr : n + 1 ≤ m) (hre : ((n + 1 : ℕ) : ℝ) < e) :
    ∃ z : Coordinates (n + 1), (∑ i, z i) = s.price (n + 1) ∧
      (∀ i, 0 < z i) ∧ (∀ i, z i < 1) ∧
      ∀ J : Finset (Fin (n + 1)), J.Nonempty → J.card < n + 1 → (∑ i ∈ J, z i) < s.price J.card := by
  let r := n + 1
  let b := s.scaledReflectedEntries r
  let z := centroid b
  let avg := partialSum b r / (r : ℝ)
  have hR : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.succ_pos n)
  have htotal : partialSum b r = s.price r := by
    simpa only [b, Nat.sub_self, partialSum_zero, sub_zero, min_self] using
      s.tailSum_scaledReflectedEntries ha he (le_rfl : r ≤ r) hr
  have hpos : 0 < s.price r := div_pos (s.reduction_pos he (Nat.succ_pos n) hr hre) (zero_lt_one.trans_le he)
  have havg : (r : ℝ) * avg = partialSum b r := by
    dsimp only [avg]
    field_simp
  have hlt : avg < 1 := by
    apply (div_lt_one hR).2
    rw [partialSum_top]
    have h := (s.scaledReflectedEntries_mem_cube ha he r).2
    calc
      (∑ i, b i) < ∑ _ : Fin r, (1 : ℝ) := Finset.sum_lt_sum (fun i _ => (h i).le)
        ⟨0, Finset.mem_univ _, h 0⟩
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨z, (sum_centroid b (Nat.succ_pos n)).trans htotal, fun _ => div_pos (htotal ▸ hpos) hR,
    fun _ => hlt, ?_⟩
  intro J hJ hjr
  have hc : 0 < centroidHeight b (r - J.card) := centroidHeight_pos
    (s.scaledReflectedEntries_mem_cube ha he r).1.2 (s.scaled_nonconstant ha he hn hr hre)
    (by omega) (Nat.sub_lt (Nat.succ_pos n) (Finset.card_pos.2 hJ))
  have hs := s.tailSum_scaledReflectedEntries ha he hjr.le hr
  have hsum : (∑ i ∈ J, z i) = (J.card : ℝ) * avg := by simp [z, centroid, avg, nsmul_eq_mul]
  have hc' : (J.card : ℝ) * avg < partialSum b r - partialSum b (r - J.card) := by
    change 0 < ((r - J.card : ℕ) : ℝ) * avg - partialSum b (r - J.card) at hc
    rw [Nat.cast_sub hjr.le, sub_mul, havg] at hc
    linarith only [hc]
  exact hsum.symm ▸ (hc'.trans_eq hs).trans_le (min_le_left _ _)

theorem PricePathSolution.eq_price_of_step {a : ℕ → ℝ} {m r : ℕ}
    (s : PricePathSolution a ((m : ℝ) + 1) m) (ha : StrictCalibratedSequence a)
    (hr₀ : 0 < r) (hr : r ≤ m) {v : ℝ} (hv : PriceStep m r s.price v) : v = s.price r := by
  have he : 1 ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hre : (r : ℝ) < (m : ℝ) + 1 := (Nat.cast_le.2 hr).trans_lt (lt_add_one _)
  cases r with
  | zero => omega
  | succ n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ((first_price_eq (hr₀.trans_le hr) s.price _).1 hv).trans
        ((first_price_eq (hr₀.trans_le hr) s.price _).1 (s.priceEquation ha hr₀ hr).priceStep).symm
    obtain ⟨z, hz, hz₀, hz₁, hzJ⟩ := s.exists_strict_centroid ha he hn hr hre
    have hP := (s.priceEquation ha hr₀ hr).priceStep
    rcases lt_trichotomy v (s.price (n + 1)) with h | h | h
    · have hlt := volume_priceRegion_strict_at hr₀ s.price hz₀ hz₁ hzJ (h.le.trans_eq hz.symm) hz.le h
      exact False.elim (hlt.ne (hv.trans hP.symm))
    · exact h
    · have hlt := volume_priceRegion_strict_at hr₀ s.price hz₀ hz₁ hzJ hz.ge (hz.trans_le h.le) h
      exact False.elim (hlt.ne (hP.trans hv.symm))

/-- Each price in the recursion exists and is unique given the preceding equations. -/
theorem priceStep_existsUnique {m r : ℕ} (hr₀ : 0 < r) (hr : r ≤ m) (p : ℕ → ℝ)
    (hp : ∀ j, 0 < j → j < r → PriceEquation m j p) : ∃! v, PriceStep m r p v := by
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  have he : 1 ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  obtain ⟨s⟩ := exists_pricePathSolution ha he (lt_add_one (m : ℝ))
  have heq (j : ℕ) (hj₀ : 0 < j) (hj : j < r) : p j = s.price j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hmatch (k : ℕ) (hk₀ : 0 < k) (hk : k < j) : p k = s.price k :=
        ih k hk hk₀ (hk.trans hj)
      exact s.eq_price_of_step ha hj₀ (hj.le.trans hr)
        ((priceStep_congr hmatch).1 (hp j hj₀ hj).priceStep)
  refine ⟨s.price r, (priceStep_congr heq).2 (s.priceEquation ha hr₀ hr).priceStep, fun v hv => ?_⟩
  exact s.eq_price_of_step ha hr₀ hr ((priceStep_congr heq).1 hv)

end

end SJA.Auction
