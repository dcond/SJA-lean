module

public import SJA.Auction.Rewriting
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- Descending marginal values for successive units of an identical good. -/
def QuantityType (m : ℕ) := {x : BuyerType m // Antitone x.val}
  deriving MeasurableSpace

private def rankOrder {m : ℕ} (x : BuyerType m) : Equiv.Perm (Fin m) :=
  Tuple.sortDesc x.val

local instance (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤

private theorem measurable_rankOrder (m : ℕ) : Measurable (rankOrder (m := m)) := by
  apply measurable_to_countable'
  intro σ
  have heq : rankOrder ⁻¹' {σ} =
      ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≤ j,
        {x : BuyerType m | x.val (σ j) ≤ x.val (σ i)} ∩
          ⋂ _ : ¬ σ i ≤ σ j, {x : BuyerType m | x.val (σ i) ≠ x.val (σ j)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, rankOrder, eq_comm (a := Tuple.sortDesc _),
      Tuple.eq_sortDesc_iff, Antitone, IsStable, Function.comp_apply, mem_iInter,
      mem_inter_iff, mem_ofPred_eq]
    grind
  rw [heq]
  have h (i : Fin m) : Measurable (fun x : BuyerType m => x.val (σ i)) :=
    (measurable_pi_apply (σ i)).comp measurable_subtypeVal
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_le (h j) (h i)).inter
      (MeasurableSet.iInter fun _ => (measurableSet_eq_fun (h i) (h j)).compl)

/-- The distribution of identical-units types comes from sorting the draws. -/
@[no_expose] def sortType {m : ℕ} (x : BuyerType m) : QuantityType m :=
  ⟨⟨x.val ∘ rankOrder x, ⟨fun i => x.property.1 (rankOrder x i),
    fun i => x.property.2 (rankOrder x i)⟩⟩, Tuple.antitone_sortDesc x.val⟩

theorem measurable_sortType (m : ℕ) : Measurable (sortType (m := m)) := by
  apply Measurable.subtype_mk
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun x : BuyerType m => rankOrder x i) :=
    (measurable_of_countable (fun σ : Equiv.Perm (Fin m) => σ i)).comp (measurable_rankOrder m)
  have he : Measurable (fun p : Coordinates m × Fin m => p.1 p.2) :=
    measurable_from_prod_countable_left measurable_pi_apply
  exact he.comp (measurable_subtypeVal.prodMk h)

def quantityTypeMeasure (m : ℕ) : Measure (QuantityType m) :=
  (typeMeasure m).map sortType

/-- The allocation at rank `i` is the probability of receiving at least
`i + 1` units. Antitonicity and the unit interval bounds characterize such
vectors of tail probabilities. -/
structure QuantityMechanism (m : ℕ) where
  allocation : QuantityType m → Coordinates m
  payment : QuantityType m → ℝ
  allocation_mem : ∀ x, allocation x ∈ unitCube m
  allocation_antitone : ∀ x, Antitone (allocation x)
  measurable_allocation : Measurable allocation
  measurable_payment : Measurable payment

def QuantityMechanism.reportUtility {m : ℕ} (M : QuantityMechanism m) (x y : QuantityType m) : ℝ :=
  (∑ i, x.val.val i * M.allocation y i) - M.payment y

def QuantityMechanism.Truthful {m : ℕ} (M : QuantityMechanism m) : Prop :=
  ∀ x y, M.reportUtility x y ≤ M.reportUtility x x

def QuantityMechanism.IndividuallyRational {m : ℕ} (M : QuantityMechanism m) : Prop :=
  ∀ x, 0 ≤ M.reportUtility x x

def QuantityMechanism.revenue {m : ℕ} (M : QuantityMechanism m) : ℝ :=
  ∫ x, M.payment x ∂quantityTypeMeasure m

/-- Sort the report and assign the tail probabilities of the quantity
mechanism to the reported values in descending order. -/
@[no_expose] def QuantityMechanism.lift {m : ℕ} (M : QuantityMechanism m) : Mechanism m where
  allocation x i := M.allocation (sortType x) ((rankOrder x).symm i)
  payment x := M.payment (sortType x)
  allocation_mem x := by
    constructor
    · intro i
      simpa only [Pi.zero_apply] using (M.allocation_mem (sortType x)).1 ((rankOrder x).symm i)
    · intro i
      exact (M.allocation_mem (sortType x)).2 ((rankOrder x).symm i)
  measurable_allocation := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun x : BuyerType m => (rankOrder x).symm i) :=
      (measurable_of_countable (fun σ : Equiv.Perm (Fin m) => σ.symm i)).comp (measurable_rankOrder m)
    have he : Measurable (fun p : Coordinates m × Fin m => p.1 p.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    exact he.comp ((M.measurable_allocation.comp (measurable_sortType m)).prodMk h)
  measurable_payment := M.measurable_payment.comp (measurable_sortType m)

theorem QuantityMechanism.lift_reportUtility_le {m : ℕ} (M : QuantityMechanism m) (x y : BuyerType m) :
    M.lift.reportUtility x y ≤ M.reportUtility (sortType x) (sortType y) := by
  unfold Mechanism.reportUtility QuantityMechanism.reportUtility
  have hpay : M.lift.payment y = M.payment (sortType y) := rfl
  rw [hpay]
  apply sub_le_sub_right
  let σ := (rankOrder x).trans (rankOrder y).symm
  rw [← Equiv.sum_comp (rankOrder x) (fun i => x.val i * M.lift.allocation y i)]
  change (∑ i, (sortType x).val.val i * M.allocation (sortType y) (σ i)) ≤ _
  exact ((sortType x).property.monovary (M.allocation_antitone (sortType y))).sum_mul_comp_perm_le_sum_mul

theorem QuantityMechanism.lift_utility_eq {m : ℕ} (M : QuantityMechanism m) (x : BuyerType m) :
    M.lift.utility x = M.reportUtility (sortType x) (sortType x) := by
  unfold Mechanism.utility Mechanism.reportUtility QuantityMechanism.reportUtility
  rw [← Equiv.sum_comp (rankOrder x) (fun i => x.val i * M.lift.allocation x i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [QuantityMechanism.lift, sortType]

theorem QuantityMechanism.lift_truthful {m : ℕ} {M : QuantityMechanism m} (h : M.Truthful) :
    M.lift.Truthful := by
  intro x y
  rw [M.lift_utility_eq x]
  exact (M.lift_reportUtility_le x y).trans (h _ _)

theorem QuantityMechanism.lift_individuallyRational {m : ℕ} {M : QuantityMechanism m}
    (h : M.IndividuallyRational) : M.lift.IndividuallyRational := by
  intro x
  rw [M.lift_utility_eq x]
  exact h _

theorem QuantityMechanism.lift_revenue_eq {m : ℕ} (M : QuantityMechanism m) :
    M.lift.revenue = M.revenue := by
  unfold Mechanism.revenue QuantityMechanism.revenue quantityTypeMeasure QuantityMechanism.lift
  exact (integral_map (measurable_sortType m).aemeasurable
    M.measurable_payment.aestronglyMeasurable).symm

private def firstRanks (m r : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < r

private theorem card_firstRanks {m r : ℕ} (hr : r ≤ m) : (firstRanks m r).card = r := by
  rw [firstRanks, Fin.card_filter_val_lt, min_eq_right hr]

private theorem sum_firstRanks {m r : ℕ} (v : Coordinates m) :
    (∑ i ∈ firstRanks m r, v i) = partialSum v r :=
  Finset.sum_filter _ _

/-- Among bundles of a fixed size, the highest values give the largest sum. -/
private theorem sum_le_partialSum {m : ℕ} {v : Coordinates m} (hv : Antitone v)
    (J : Finset (Fin m)) : (∑ i ∈ J, v i) ≤ partialSum v J.card := by
  let e := J.orderEmbOfFin rfl
  have hJ : J.card ≤ m := card_finset_fin_le J
  have hs : firstRanks m J.card = univ.map (Fin.castLEEmb hJ) := by
    ext i
    simp only [firstRanks, mem_filter, Finset.mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  have hle (i : Fin J.card) : Fin.castLE hJ i ≤ e i := by
    let f (j : ℕ) : ℕ := if hj : j < J.card then (e ⟨j, hj⟩).val else 0
    have hm : StrictMonoOn f (Set.Iic (J.card - 1)) := by
      intro a ha b hb hab
      have ha' : a < J.card := by simp only [Set.mem_Iic] at ha hb; omega
      have hb' : b < J.card := by simp only [Set.mem_Iic] at ha hb; omega
      simp only [f, dite_eq_left ha', dite_eq_left hb']
      exact e.strictMono (show (⟨a, ha'⟩ : Fin J.card) < ⟨b, hb'⟩ from hab)
    have hi : i.val ≤ J.card - 1 := by omega
    change i.val ≤ (e i).val
    simpa only [f, dite_eq_left i.isLt, Fin.eta] using hm.Iic_id_le i.val hi
  have hsum : (∑ i ∈ J, v i) = ∑ i : Fin J.card, v (e i) := by
    conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    rfl
  rw [hsum, ← sum_firstRanks, hs, Finset.sum_map]
  exact Finset.sum_le_sum fun i _ => hv (hle i)

private def chosenQuantity {m : ℕ} (q : ℕ → ℝ) (x : QuantityType m) : ℕ :=
  (chosenBundle q x.val).card

private theorem chosenQuantity_le {m : ℕ} (q : ℕ → ℝ) (x : QuantityType m) :
    chosenQuantity q x ≤ m := card_finset_fin_le _

private theorem measurable_chosenQuantity {m : ℕ} (q : ℕ → ℝ) :
    Measurable (chosenQuantity (m := m) q) := by
  let : MeasurableSpace (Finset (Fin m)) := ⊤
  exact (measurable_of_countable (Finset.card : Finset (Fin m) → ℕ)).comp
    ((measurable_chosenBundle q).comp measurable_subtypeVal)

private theorem chosenQuantity_maximizes {m : ℕ} (q : ℕ → ℝ) (x : QuantityType m)
    {r : ℕ} (hr : r ≤ m) :
    partialSum x.val.val r - q r ≤
      partialSum x.val.val (chosenQuantity q x) - q (chosenQuantity q x) := by
  have hb := isBestBundle_chosenBundle q x.val (firstRanks m r)
  unfold bundleUtility at hb
  rw [card_firstRanks hr, sum_firstRanks] at hb
  exact hb.trans (sub_le_sub_right (sum_le_partialSum x.property _) _)

/-- Sell the quantity giving the highest utility at the posted prices. -/
@[no_expose] def quantityMenu (m : ℕ) (q : ℕ → ℝ) : QuantityMechanism m where
  allocation x i := if i.val < chosenQuantity q x then 1 else 0
  payment x := q (chosenQuantity q x)
  allocation_mem x := by
    constructor <;> intro i <;> simp only [Pi.zero_apply] <;> split <;> norm_num
  allocation_antitone x := by
    intro i j hij
    by_cases h : j.val < chosenQuantity q x
    · have hi := (show i.val ≤ j.val from hij).trans_lt h
      simp [h, hi]
    · by_cases hi : i.val < chosenQuantity q x <;> simp [h, hi]
  measurable_allocation :=
    (measurable_of_countable (fun r : ℕ => fun i : Fin m => if i.val < r then (1 : ℝ) else 0)).comp
      (measurable_chosenQuantity q)
  measurable_payment := (measurable_of_countable q).comp (measurable_chosenQuantity q)

private theorem quantityMenu_reportUtility {m : ℕ} (q : ℕ → ℝ) (x y : QuantityType m) :
    (quantityMenu m q).reportUtility x y =
      partialSum x.val.val (chosenQuantity q y) - q (chosenQuantity q y) := by
  simp [quantityMenu, QuantityMechanism.reportUtility, partialSum, mul_ite]

theorem quantityMenu_truthful (m : ℕ) (q : ℕ → ℝ) : (quantityMenu m q).Truthful := by
  intro x y
  rw [quantityMenu_reportUtility, quantityMenu_reportUtility]
  exact chosenQuantity_maximizes q x (chosenQuantity_le q y)

theorem quantityMenu_individuallyRational (m : ℕ) {q : ℕ → ℝ} (hq : q 0 = 0) :
    (quantityMenu m q).IndividuallyRational := by
  intro x
  rw [quantityMenu_reportUtility]
  simpa only [partialSum_zero, hq, sub_self] using chosenQuantity_maximizes q x (Nat.zero_le m)

theorem quantityMenu_lift_isBundlePricing (m : ℕ) (q : ℕ → ℝ) :
    (quantityMenu m q).lift.IsBundlePricing q := by
  intro x
  let y := sortType x
  let σ := rankOrder x
  let r := chosenQuantity q y
  let J := (firstRanks m r).map σ.toEmbedding
  have hcard : J.card = r := (card_map _).trans (card_firstRanks (chosenQuantity_le q y))
  have hval : ∑ i ∈ J, x.val i = partialSum y.val.val r := by
    rw [show J = (firstRanks m r).map σ.toEmbedding from rfl, Finset.sum_map]
    exact sum_firstRanks _
  refine ⟨J, ?_, fun i => ?_, ?_⟩
  · intro I
    let I' := I.map σ.symm.toEmbedding
    have hcard' : I'.card = I.card := card_map _
    have hval' : ∑ i ∈ I', y.val.val i = ∑ i ∈ I, x.val i := by
      rw [show I' = I.map σ.symm.toEmbedding from rfl, Finset.sum_map]
      simp only [y, sortType, σ, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    unfold bundleUtility
    rw [hcard, hval, ← hval']
    exact (sub_le_sub_right (sum_le_partialSum y.property I') _).trans (by
      rw [hcard']
      exact chosenQuantity_maximizes q y (card_finset_fin_le I))
  · have hmem : i ∈ J ↔ (σ.symm i).val < r := by
      change i ∈ (firstRanks m r).map σ.toEmbedding ↔ _
      constructor
      · rintro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
        have he : σ.symm i = j := (σ.symm_apply_eq).2 hji.symm
        simpa [firstRanks, he] using hj
      · intro h
        exact Finset.mem_map.2 ⟨σ.symm i, by simpa [firstRanks] using h, σ.apply_symm_apply i⟩
    change (if (σ.symm i).val < r then (1 : ℝ) else 0) = _
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, ite_eq_left (hmem.1 hi)]
    · rw [ite_eq_right hi, ite_eq_right (hmem.not.1 hi)]
  · change q r = q J.card
    rw [hcard]

/-- The SJA quantity schedule is optimal for sorted independent uniform
draws, including against truthful menus of lotteries over quantities
(Corollary `cor:identical-goods`). -/
theorem identical_goods_optimal {n : ℕ} {p q : ℕ → ℝ}
    (hp : PriceRecursion (n + 1) p)
    (hq : ∀ j ≤ n + 1, q j = min (p j) (p (n + 1))) :
    (quantityMenu (n + 1) q).Truthful ∧ (quantityMenu (n + 1) q).IndividuallyRational ∧
      ∀ N : QuantityMechanism (n + 1), N.Truthful → N.IndividuallyRational →
        N.revenue ≤ (quantityMenu (n + 1) q).revenue := by
  obtain ⟨_, p', q', M, _, hp', hq'₀, hq', _, hM, ht, _, _, _, _, hmax, _⟩ :=
    rewriting_main n
  have he (j : ℕ) (hj : j ≤ n + 1) : q j = q' j := by
    rw [hq j hj, hq' j hj, hp.unique_prices hp' j hj, hp.unique_prices hp' (n + 1) le_rfl]
  have hq₀ : q 0 = 0 := (he 0 (Nat.zero_le _)).trans hq'₀
  refine ⟨quantityMenu_truthful _ _, quantityMenu_individuallyRational _ hq₀, fun N hN hNI => ?_⟩
  let Q := quantityMenu (n + 1) q
  have hQ := quantityMenu_lift_isBundlePricing (n + 1) q
  have hu : M.utility = Q.lift.utility := by
    funext x
    obtain ⟨J, hJ, _, _⟩ := hQ x
    exact (M.utility_eq_of_bestBundle_capped hM (fun j hj => (he j hj).trans (hq' j hj)) x hJ).trans
      (Q.lift.utility_eq_of_bestBundle hQ x hJ).symm
  have hr : M.revenue = Q.lift.revenue := by
    rw [M.revenue_eq_integrals ht, Q.lift.revenue_eq_integrals (Q.lift.truthful_of_bundlePricing hQ), hu]
  rw [← N.lift_revenue_eq, ← Q.lift_revenue_eq, ← hr]
  exact hmax.2 ⟨N.lift, N.lift_truthful hN, N.lift_individuallyRational hNI, rfl⟩

end

end SJA.Auction
