module

public import SJA.ConeVolume
public import SJA.HyperplaneCoordinates
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- A nonempty proper subset of the coordinates. -/
abbrev ProperSubset (n : ℕ) := {I : Finset (Fin n) // 0 < I.card ∧ I.card < n}

theorem partialSum_const {n j : ℕ} (r : ℝ) (hj : j ≤ n) :
    partialSum (fun _ : Fin n => r) j = (j : ℝ) * r := by
  have h := sum_block_eq_partialSum_sub (b := 0) (k := j) (fun _ : Fin n => r) (by simpa using hj)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h.symm

def centroid {n : ℕ} (a : Coordinates n) : Coordinates n := fun _ => partialSum a n / (n : ℝ)

def centroidHeight {n : ℕ} (a : Coordinates n) (j : ℕ) : ℝ :=
  (j : ℝ) * (partialSum a n / (n : ℝ)) - partialSum a j

theorem centroidHeight_const {n j : ℕ} (r : ℝ) (hn : 0 < n) (hj : j ≤ n) :
    centroidHeight (fun _ : Fin n => r) j = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold centroidHeight
  rw [partialSum_const r le_rfl, partialSum_const r hj]
  field_simp
  simp

theorem sum_centroid {n : ℕ} (a : Coordinates n) (hn : 0 < n) : ∑ i, centroid a i = partialSum a n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [centroid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Every proper supporting height is positive for a monotone nonconstant list. -/
theorem centroidHeight_pos {n j : ℕ} {a : Coordinates n} (ha : Monotone a)
    (hnc : ∃ i k, a i < a k) (hj : 0 < j) (hjn : j < n) : 0 < centroidHeight a j := by
  let p : Coordinates j := takePrefix a hjn.le
  let q : Coordinates (n - j) := takeSuffix a (Nat.sub_le n j)
  let u : Fin j := ⟨0, hj⟩
  let v : Fin (n - j) := ⟨n - j - 1, by omega⟩
  have hnonneg (i : Fin j) (k : Fin (n - j)) : 0 ≤ q k - p i := by
    apply sub_nonneg.2 (ha ?_)
    change i.val ≤ n - (n - j) + k.val
    have := i.isLt
    omega
  have hgt : 0 < q v - p u := by
    obtain ⟨i, k, hik⟩ := hnc
    have h₁ : p u ≤ a i := ha (by change u.val ≤ i.val; simp [u])
    have h₂ : a k ≤ q v := ha (by
      change k.val ≤ n - (n - j) + v.val
      dsimp [v]
      have := k.isLt
      omega)
    exact sub_pos.2 (h₁.trans_lt (hik.trans_le h₂))
  have hs : 0 < ∑ i : Fin j, ∑ k : Fin (n - j), (q k - p i) :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun k _ => hnonneg i k)
      ⟨u, Finset.mem_univ _, Finset.sum_pos' (fun k _ => hnonneg u k) ⟨v, Finset.mem_univ _, hgt⟩⟩
  have hp : ∑ i, p i = partialSum a j := (partialSum_top p).symm.trans (partialSum_takePrefix a hjn.le le_rfl)
  have hq : ∑ i, q i = partialSum a n - partialSum a j := by
    rw [← partialSum_top, partialSum_takeSuffix a (Nat.sub_le n j) le_rfl,
      Nat.sub_sub_self hjn.le, Nat.add_sub_of_le hjn.le]
  have he (i : Fin j) : (∑ k : Fin (n - j), (q k - p i)) =
      (partialSum a n - partialSum a j) - ((n - j : ℕ) : ℝ) * p i := by
    rw [Finset.sum_sub_distrib, hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [he] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hp, Nat.cast_sub hjn.le] at hs
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (hj.trans hjn)
  have hidentity : centroidHeight a j * (n : ℝ) =
      (j : ℝ) * partialSum a n - (n : ℝ) * partialSum a j := by
    have := hn₀.ne'
    unfold centroidHeight
    field_simp
  apply (mul_pos_iff_of_pos_right hn₀).1
  rw [hidentity]
  linarith only [hs]

theorem Perm_eq_singleton_const {n : ℕ} (r : ℝ) (hr : 0 ≤ r) :
    Perm (fun _ : Fin (n + 1) => r) = {fun _ => r} := by
  ext x
  constructor
  · intro hx
    have hsum : ∑ i, x i = ((n + 1 : ℕ) : ℝ) * r := hx.2.trans (partialSum_const r le_rfl)
    have hc (i : Fin (n + 1)) : x i ≤ r := by
      have h := hx.1.2 {i}
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.add_sub_cancel] at h
      rw [partialSum_const r le_rfl, partialSum_const r (Nat.le_succ n)] at h
      push_cast at h
      linarith only [h]
    change x = _
    ext i
    apply le_antisymm (hc i)
    by_contra! hi
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hc j) ⟨i, Finset.mem_univ _, hi⟩
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    exact (lt_irrefl _) hh
  · rintro rfl
    exact mem_Perm_self ⟨fun _ => hr, fun _ _ _ => le_rfl⟩

theorem Q_const {n : ℕ} (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) : Q (fun _ : Fin (n + 1) => r) = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [Q, chartVolume, Perm_eq_singleton_const r hr]

theorem eq_const_of_not_exists_lt {n : ℕ} (a : Coordinates (n + 1)) (h : ¬∃ i k, a i < a k) :
    a = fun _ => a 0 := by
  funext i
  exact le_antisymm (le_of_not_gt fun h' => h ⟨0, i, h'⟩) (le_of_not_gt fun h' => h ⟨i, 0, h'⟩)

theorem mem_Perm_iff_proper {n : ℕ} {a x : Coordinates n} (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ a i) :
    x ∈ Perm a ↔ (∑ i, x i) = partialSum a n ∧
      ∀ I : ProperSubset n, ∑ i ∈ I.val, x i ≤ subsetCap a I.val := by
  constructor
  · intro hx
    exact ⟨hx.2, fun I => hx.1.2 I.val⟩
  · rintro ⟨ht, h⟩
    refine ⟨⟨fun i => ?_, fun I => ?_⟩, ht⟩
    · let I : Finset (Fin n) := ({i} : Finset (Fin n))ᶜ
      have hI : I.card = n - 1 := by simp [I, Finset.card_compl]
      let J : ProperSubset n := ⟨I, by rw [hI]; omega⟩
      have he := Finset.sum_compl_add_sum ({i} : Finset (Fin n)) x
      rw [Finset.sum_singleton, ht] at he
      have hb : ∑ j ∈ I, x j ≤ partialSum a n - partialSum a 1 := by
        have hnn : n - (n - 1) = 1 := by omega
        simpa only [J, subsetCap, hI, hnn] using h J
      have h₀ : 0 ≤ partialSum a 1 := Finset.sum_nonneg fun j _ => by split_ifs; exacts [ha j, le_rfl]
      change ∑ j ∈ I, x j + x i = _ at he
      linarith only [he, hb, h₀]
    · have hc := card_finset_fin_le I
      by_cases hzero : I.card = 0
      · rw [Finset.card_eq_zero.1 hzero]
        simp
      by_cases hfull : I.card = n
      · have hI := Finset.eq_univ_of_card I (by simpa using hfull)
        rw [hI, ht]
        simp
      · exact h ⟨I, by omega⟩

theorem mem_dropCoordinate_image_iff {n : ℕ} (p : Fin (n + 1)) {s : ℝ}
    {F : Set (Coordinates (n + 1))} (hs : ∀ x ∈ F, ∑ i, x i = s) (x : Coordinates n) :
    x ∈ dropCoordinate p '' F ↔ fillTotal p s x ∈ F := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hs y hy, fillTotal_dropCoordinate]
    exact hy
  · intro hx
    exact ⟨_, hx, dropCoordinate_fillTotal p s x⟩

def chartSumLinear {n : ℕ} (p : Fin (n + 1)) (I : Finset (Fin (n + 1))) : Coordinates n →ₗ[ℝ] ℝ :=
  (subsetSumLinear I).comp (fillZeroTotalLinear p)

def chartCap {n : ℕ} (a : Coordinates (n + 1)) (p : Fin (n + 1)) (I : Finset (Fin (n + 1))) : ℝ :=
  subsetCap a I - subsetSumLinear I (partialSum a (n + 1) • Pi.single p 1)

theorem fillTotal_sum_eq_chartSum {n : ℕ} (p : Fin (n + 1)) (s : ℝ) (I : Finset (Fin (n + 1)))
    (x : Coordinates n) : (∑ i ∈ I, fillTotal p s x i) =
      chartSumLinear p I x + subsetSumLinear I (s • Pi.single p 1) := by
  rw [← subsetSumLinear_apply, fillTotal_eq_linear_add, map_add]
  rfl

theorem chartPerm_eq_halfspaces {n : ℕ} (hn : 0 < n) (a : Coordinates (n + 1)) (ha : ∀ i, 0 ≤ a i)
    (p : Fin (n + 1)) : dropCoordinate p '' Perm a =
      {x | ∀ I : ProperSubset (n + 1), chartSumLinear p I.val x ≤ chartCap a p I.val} := by
  ext x
  rw [mem_dropCoordinate_image_iff p (F := Perm a) (fun _ hx => hx.2), mem_Perm_iff_proper (by omega) ha]
  simp only [sum_fillTotal, true_and, mem_ofPred_eq]
  simp_rw [fillTotal_sum_eq_chartSum, chartCap, le_sub_iff_add_le]

def permFace {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) : Set (Coordinates n) :=
  Perm a ∩ {x | (∑ i ∈ I, x i) = subsetCap a I}

theorem isCompact_permFace {n : ℕ} (a : Coordinates n) (I : Finset (Fin n)) : IsCompact (permFace a I) :=
  (isCompact_Perm a).of_isClosed_subset
    ((isClosed_Perm a).inter (isClosed_eq (continuous_finsetSum I fun j _ => continuous_apply j) continuous_const))
    (fun _ hx => hx.1)

theorem chartPermFace_eq {n : ℕ} (a : Coordinates (n + 1)) (p : Fin (n + 1)) (I : Finset (Fin (n + 1))) :
    dropCoordinate p '' permFace a I = (dropCoordinate p '' Perm a) ∩ {x | chartSumLinear p I x = chartCap a p I} := by
  ext x
  rw [mem_dropCoordinate_image_iff p (F := permFace a I) (fun _ hx => hx.1.2), Set.mem_inter_iff,
    mem_dropCoordinate_image_iff p (F := Perm a) (fun _ hx => hx.2)]
  change (fillTotal p (partialSum a (n + 1)) x ∈ Perm a ∧
    (∑ i ∈ I, fillTotal p (partialSum a (n + 1)) x i) = subsetCap a I) ↔
    (fillTotal p (partialSum a (n + 1)) x ∈ Perm a ∧ chartSumLinear p I x = chartCap a p I)
  rw [fillTotal_sum_eq_chartSum, chartCap, eq_sub_iff_add_eq]

theorem chartCap_sub_at_centroid {n : ℕ} (a : Coordinates (n + 1)) (p : Fin (n + 1))
    (I : Finset (Fin (n + 1))) :
    chartCap a p I - chartSumLinear p I (dropCoordinate p (centroid a)) =
      centroidHeight a (n + 1 - I.card) := by
  have hs := fillTotal_sum_eq_chartSum p (partialSum a (n + 1)) I (dropCoordinate p (centroid a))
  rw [← sum_centroid a (by omega : 0 < n + 1), fillTotal_dropCoordinate, sum_centroid a (by omega)] at hs
  simp only [centroid, Finset.sum_const, nsmul_eq_mul] at hs
  have hc := card_finset_fin_le I
  unfold chartCap subsetCap centroidHeight
  rw [Nat.cast_sub hc]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : ((n + 1 : ℕ) : ℝ) * (partialSum a (n + 1) / ((n + 1 : ℕ) : ℝ)) = partialSum a (n + 1) := by
    field_simp
  nlinarith only [hs, hcancel]

theorem Q_pos {n : ℕ} (hn : 0 < n) {a : Coordinates (n + 1)} (ha : Sorted a)
    (hnc : ∃ i k, a i < a k) : 0 < Q a := by
  let p := Fin.last n
  let U : Set (Coordinates n) := ⋂ I : ProperSubset (n + 1), {x | chartSumLinear p I.val x < chartCap a p I.val}
  have ho : IsOpen U := isOpen_iInter_of_finite fun I =>
    isOpen_lt (chartSumLinear p I.val).continuous_of_finiteDimensional continuous_const
  have hne : U.Nonempty := by
    refine ⟨dropCoordinate p (centroid a), mem_iInter.2 fun I => ?_⟩
    change chartSumLinear p I.val (dropCoordinate p (centroid a)) < chartCap a p I.val
    apply sub_pos.1
    rw [chartCap_sub_at_centroid]
    exact centroidHeight_pos ha.2 hnc (by have := I.2.2; omega) (by have := I.2.1; omega)
  have hsub : U ⊆ dropCoordinate p '' Perm a := by
    rw [chartPerm_eq_halfspaces hn a ha.1 p]
    intro x hx I
    exact (show chartSumLinear p I.val x < chartCap a p I.val from mem_iInter.1 hx I).le
  have hv := (ho.measure_pos volume hne).trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hv.ne' (isCompact_chartImage a p).measure_lt_top.ne

end

end SJA
