module

public import SJA.VolumeCoordinates
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Function

namespace SJA

noncomputable section

/-- The cap on the sum of a subset of coordinates. -/
def subsetCap {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) : ℝ :=
  partialSum a n - partialSum a (n - I.card)

def bodyFace {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) : Set (Coordinates n) :=
  K a ∩ {x | (∑ j ∈ I, x j) = subsetCap a I}

theorem isCompact_bodyFace {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) : IsCompact (bodyFace a I) :=
  (isCompact_K a).of_isClosed_subset
    ((isClosed_K a).inter (isClosed_eq (continuous_finsetSum I fun j _ => continuous_apply j) continuous_const))
    (fun _ hx => hx.1)

theorem K_eq_union_pyramids {n : ℕ} (a : Coordinates n) (ha : ∀ i, 0 ≤ a i) :
    K a = {(0 : Coordinates n)} ∪ ⋃ I : {I : Finset (Fin n) // 0 < subsetCap a I}, pyramid 0 (bodyFace a I) := by
  let Index := Fin n ⊕ Finset (Fin n)
  let L : Index → Coordinates n →ₗ[ℝ] ℝ := Sum.elim (fun i => -LinearMap.proj i) subsetSumLinear
  let b : Index → ℝ := Sum.elim (fun _ => 0) (subsetCap a)
  have hK : {x | ∀ c, L c x ≤ b c} = K a := by
    ext x
    constructor
    · intro h
      exact ⟨fun i => by simpa [L, b] using h (.inl i), fun I => by simpa [L, b, subsetCap] using h (.inr I)⟩
    · intro hx c
      cases c with
      | inl i => simpa [L, b] using hx.1 i
      | inr I => simpa [L, b, subsetCap] using hx.2 I
  have h₀ (c : Index) : L c 0 ≤ b c := by
    cases c with
    | inl i => simp [L, b]
    | inr I => simpa [b, subsetCap] using subsetCap_nonneg ha I
  have hray (x : Coordinates n) (hx : ∀ c, L c x ≤ b c) (hne : x ≠ 0) : ∃ c, L c 0 < L c x := by
    have hx' : x ∈ K a := hK ▸ hx
    have hpos : ∃ i, 0 < x i := by
      by_contra! h
      exact hne (funext fun i => le_antisymm (h i) (hx'.1 i))
    obtain ⟨i, hi⟩ := hpos
    exact ⟨.inr {i}, by simpa [L] using hi⟩
  have hface (I : Finset (Fin n)) :
      {y | (∀ c, L c y ≤ b c) ∧ L (.inr I) y = b (.inr I)} = bodyFace a I := by
    ext y
    change y ∈ {x | ∀ c, L c x ≤ b c} ∧ L (.inr I) y = b (.inr I) ↔ _
    rw [hK]
    change _ ↔ y ∈ K a ∧ (∑ j ∈ I, y j) = subsetCap a I
    simp [L, b]
  rw [← hK, linear_constraints_eq_union_pyramids L b 0 h₀ hray]
  congr 1
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨c, hc⟩, hx⟩
    cases c with
    | inl i => simp [L, b] at hc
    | inr I =>
      have hI : 0 < subsetCap a I := by simpa [b] using hc
      change x ∈ pyramid 0 {y | (∀ c, L c y ≤ b c) ∧ L (.inr I) y = b (.inr I)} at hx
      exact ⟨⟨I, hI⟩, hface I ▸ hx⟩
  · rintro ⟨⟨I, hI⟩, hx⟩
    have hc : L (.inr I) 0 < b (.inr I) := by simpa [b] using hI
    exact ⟨⟨.inr I, hc⟩, (hface I).symm ▸ hx⟩

private theorem normalized_subset_forms_ne {n : ℕ} {I J : Finset (Fin n)} (hIJ : I ≠ J)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x⁻¹ • subsetSumLinear I ≠ y⁻¹ • subsetSumLinear J := by
  classical
  intro h
  apply hIJ
  ext i
  have he := congrArg (fun f : Coordinates n →ₗ[ℝ] ℝ => f (Pi.single i (1 : ℝ))) h
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    simp [Pi.single_apply, hi, hj, smul_eq_mul] at he ⊢ <;> linarith

private theorem normalized_subset_forms_on_face {n : ℕ} {a x : Coordinates n} {I J : Finset (Fin n)}
    (hI : 0 < subsetCap a I) (hJ : 0 < subsetCap a J) (hx : x ∈ bodyFace a I) :
    (subsetCap a I)⁻¹ • subsetSumLinear I (x - 0) = 1 ∧
      (subsetCap a J)⁻¹ • subsetSumLinear J (x - 0) ≤ 1 := by
  simp only [sub_zero, subsetSumLinear_apply, smul_eq_mul]
  refine ⟨by rw [hx.2, inv_mul_cancel₀ hI.ne'], ?_⟩
  have h := mul_le_mul_of_nonneg_left (hx.1.2 J) (inv_nonneg.2 hJ.le)
  change (subsetCap a J)⁻¹ * (∑ j ∈ J, x j) ≤ (subsetCap a J)⁻¹ * subsetCap a J at h
  rwa [inv_mul_cancel₀ hJ.ne'] at h

/-- The cone formula for `V`, with one summand for each positive-height subset. -/
theorem cone_V_subsets {n : ℕ} (hn : 0 < n) (a : Coordinates n) (ha : Sorted a) :
    (n : ℝ) * V a = ∑ I : {I : Finset (Fin n) // 0 < subsetCap a I},
      subsetCap a I.val * Q (takeSuffix a (card_finset_fin_le I.val)) *
        V (takePrefix a (Nat.sub_le n I.val.card)) := by
  classical
  let Index := {I : Finset (Fin n) // 0 < subsetCap a I}
  let P (I : Index) := pyramid (0 : Coordinates n) (bodyFace a I)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hV : volume (K a) = volume (⋃ I, P I) := by
    rw [K_eq_union_pyramids a ha.1]
    exact measure_congr (union_ae_eq_right.2 (measure_mono_null sdiff_subset (measure_singleton _)))
  have hP (I : Index) : IsCompact (P I) := isCompact_pyramid _ (isCompact_bodyFace a I)
  have hdis : Pairwise (AEDisjoint volume on P) := by
    intro I J hij
    exact volume_pyramid_inter_eq_zero (normalized_subset_forms_ne (Subtype.coe_injective.ne hij) I.2 J.2) 0
      (fun x hx => normalized_subset_forms_on_face I.2 J.2 hx)
      (fun x hx => normalized_subset_forms_on_face J.2 I.2 hx)
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (n : ℝ) * (volume (K a)).toReal = _
  rw [hV, measure_iUnion₀ hdis (fun I => (hP I).measurableSet.nullMeasurableSet), tsum_fintype,
    ENNReal.toReal_sum (fun I _ => (hP I).measure_lt_top.ne), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  have hI : I.val.Nonempty := by
    by_contra! h
    have hpos := I.2
    simp [subsetCap, h] at hpos
  rw [show (volume (P I)).toReal = _ from volume_body_face_pyramid a ha hI]
  unfold subsetCap
  field_simp

/-- The cone recurrence (3.2) for Lebesgue volume, grouped by prefix length. -/
theorem cone_V {n : ℕ} (hn : 0 < n) (a : Coordinates n) (ha : Sorted a) :
    (n : ℝ) * V a = ∑ i : Fin n, (Nat.choose n i.val : ℝ) *
      (partialSum a n - partialSum a i.val) * Q (takeSuffix a (Nat.sub_le n i.val)) *
      V (takePrefix a i.isLt.le) := by
  classical
  let r (I : Finset (Fin n)) : Fin (n + 1) := ⟨n - I.card, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  let f (i : Fin (n + 1)) := (partialSum a n - partialSum a i.val) *
    Q (takeSuffix a (Nat.sub_le n i.val)) * V (takePrefix a (Nat.le_of_lt_succ i.isLt))
  have hterm (I : Finset (Fin n)) : f (r I) = subsetCap a I *
      Q (takeSuffix a (card_finset_fin_le I)) * V (takePrefix a (Nat.sub_le n I.card)) := by
    have he : n - (n - I.card) = I.card := Nat.sub_sub_self (card_finset_fin_le I)
    have hQ := takeSuffix_Q_eq a he (Nat.sub_le n (n - I.card)) (card_finset_fin_le I)
    change subsetCap a I * Q (takeSuffix a (Nat.sub_le n (n - I.card))) *
      V (takePrefix a (Nat.sub_le n I.card)) = _
    rw [hQ]
  calc
    _ = ∑ I : Finset (Fin n), f (r I) := by
      rw [cone_V_subsets hn a ha]
      simp_rw [← hterm]
      have hs : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => 0 < subsetCap a I), f (r I)) =
          ∑ I : {I : Finset (Fin n) // 0 < subsetCap a I}, f (r I.val) :=
        Finset.sum_subtype _ (by simp) _
      rw [← hs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I _
      by_cases hI : 0 < subsetCap a I
      · rw [ite_eq_left hI]
      · have hz : subsetCap a I = 0 := le_antisymm (le_of_not_gt hI) (subsetCap_nonneg ha.1 I)
        simp [hterm, hz]
    _ = ∑ i : Fin (n + 1), ∑ I ∈ Finset.univ.filter (fun I => r I = i), f (r I) :=
      (Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_univ (r I)) (fun I => f (r I))).symm
    _ = ∑ i : Fin (n + 1), (Nat.choose n i.val : ℝ) * f i := by
      apply Finset.sum_congr rfl
      intro i _
      have hset : Finset.univ.filter (fun I => r I = i) =
          (Finset.univ : Finset (Fin n)).powersetCard (n - i.val) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, Fin.ext_iff]
        change (n - I.card = i.val) ↔ (I.card = n - i.val)
        have hI : I.card ≤ n := card_finset_fin_le I
        have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
        omega
      calc
        _ = ∑ _I ∈ Finset.univ.filter (fun I => r I = i), f i := by
          apply Finset.sum_congr rfl
          intro I hI
          rw [(Finset.mem_filter.1 hI).2]
        _ = _ := by
          rw [hset, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            Nat.choose_symm (Nat.le_of_lt_succ i.isLt)]
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      have hlast : f (Fin.last n) = 0 := by simp [f]
      rw [hlast, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      change (Nat.choose n i.val : ℝ) * (_) = _
      dsimp [f]
      ring

end

end SJA
