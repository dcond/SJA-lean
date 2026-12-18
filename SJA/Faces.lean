module

public import SJA.Body
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- The last `k` entries, in their original order. -/
def takeSuffix {n k : ℕ} (a : Coordinates n) (hk : k ≤ n) : Coordinates k :=
  fun j => a ⟨n - k + j.val, by have := j.isLt; omega⟩

@[simp] theorem partialSum_zero {n : ℕ} (a : Coordinates n) : partialSum a 0 = 0 := by
  simp [partialSum]

theorem partialSum_top {n : ℕ} (a : Coordinates n) : partialSum a n = ∑ i, a i := by
  simp [partialSum]

theorem subsetCap_nonneg {n : ℕ} {a : Coordinates n} (ha : ∀ i, 0 ≤ a i) (I : Finset (Fin n)) :
    0 ≤ partialSum a n - partialSum a (n - I.card) := by
  rw [sub_nonneg, partialSum_top, partialSum]
  exact sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact ha i

/-- A sum over a consecutive block of entries, with zero-based start `b`. -/
theorem sum_block_eq_partialSum_sub {n b k : ℕ} (a : Coordinates n) (h : b + k ≤ n) :
    (∑ j : Fin k, a ⟨b + j.val, by have := j.isLt; omega⟩) =
      partialSum a (b + k) - partialSum a b := by
  let e : Fin k ↪ Fin n := ⟨fun j => ⟨b + j.val, by have := j.isLt; omega⟩,
    fun i j hij => Fin.ext (by have he := congrArg Fin.val hij; change b + i.val = b + j.val at he; omega)⟩
  have he : univ.map e = univ.filter (fun i : Fin n => b ≤ i.val ∧ i.val < b + k) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      change b ≤ b + j.val ∧ b + j.val < b + k
      have := j.isLt
      omega
    · intro hi
      refine ⟨⟨i.val - b, by omega⟩, Fin.ext ?_⟩
      change b + (i.val - b) = i.val
      omega
  change (∑ j, a (e j)) = _
  rw [← sum_map, he, sum_filter, partialSum, partialSum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < b
  · simp [hi, show ¬b ≤ i.val by omega, show i.val < b + k by omega]
  · simp [hi, show b ≤ i.val by omega]

theorem partialSum_takePrefix {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    partialSum (takePrefix a hk) j = partialSum a j := by
  have h₁ := sum_block_eq_partialSum_sub (b := 0) (k := j) (takePrefix a hk) (by simpa using hj)
  have h₂ := sum_block_eq_partialSum_sub (b := 0) (k := j) a (by simpa using hj.trans hk)
  simp only [Nat.zero_add, partialSum_zero, sub_zero] at h₁ h₂
  exact h₁.symm.trans h₂

theorem partialSum_takeSuffix {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    partialSum (takeSuffix a hk) j = partialSum a (n - k + j) - partialSum a (n - k) := by
  have h₁ := sum_block_eq_partialSum_sub (b := 0) (k := j) (takeSuffix a hk) (by simpa using hj)
  have h₂ := sum_block_eq_partialSum_sub (b := n - k) (k := j) a (by omega)
  simp only [Nat.zero_add, partialSum_zero, sub_zero] at h₁
  exact h₁.symm.trans h₂

private theorem suffix_caps {n k j : ℕ} (a : Coordinates n) (hk : k ≤ n) (hj : j ≤ k) :
    partialSum (takeSuffix a hk) k - partialSum (takeSuffix a hk) (k - j) =
      partialSum a n - partialSum a (n - j) := by
  rw [partialSum_takeSuffix a hk le_rfl, partialSum_takeSuffix a hk (Nat.sub_le ..),
    show n - k + k = n by omega, show n - k + (k - j) = n - j by omega]
  ring

private theorem partialSum_block_mono {n b c k : ℕ} {a : Coordinates n} (ha : Monotone a)
    (h₀ : k ≤ b) (h₁ : b ≤ c) (h₂ : c ≤ n) :
    partialSum a b - partialSum a (b - k) ≤ partialSum a c - partialSum a (c - k) := by
  have hb := sum_block_eq_partialSum_sub (b := b - k) (k := k) a (by omega)
  have hc := sum_block_eq_partialSum_sub (b := c - k) (k := k) a (by omega)
  have hb' := hb.trans (congrArg (fun l => partialSum a l - partialSum a (b - k)) (Nat.sub_add_cancel h₀))
  have hc' := hc.trans (congrArg (fun l => partialSum a l - partialSum a (c - k))
    (Nat.sub_add_cancel (h₀.trans h₁)))
  rw [← hb', ← hc']
  exact sum_le_sum fun j _ => ha (by change b - k + j.val ≤ c - k + j.val; omega)

/-- A subset of a monotone list has sum at most that of the same number
of its largest entries. -/
theorem sum_le_largest_entries {n : ℕ} {a : Coordinates n} (ha : Monotone a) (I : Finset (Fin n)) :
    (∑ i ∈ I, a i) ≤ partialSum a n - partialSum a (n - I.card) := by
  let e := I.orderEmbOfFin (k := I.card) rfl
  have hk : I.card ≤ n := card_finset_fin_le I
  have htop := sum_block_eq_partialSum_sub (b := n - I.card) (k := I.card) a (by omega)
  calc
    _ = ∑ j : Fin I.card, a (e j) := by
      change _ = ∑ j, a (e.toEmbedding j)
      rw [← sum_map univ e.toEmbedding a, map_orderEmbOfFin_univ]
    _ ≤ ∑ j : Fin I.card, a ⟨n - I.card + j.val, by have := j.isLt; omega⟩ := by
      apply sum_le_sum
      intro j _
      apply ha
      change (e j).val ≤ n - I.card + j.val
      have hm : (Finset.Ici j).map e.toEmbedding ⊆ Finset.Ici (e j) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
        exact Finset.mem_Ici.2 (e.monotone (Finset.mem_Ici.1 hp))
      have hc := Finset.card_le_card hm
      rw [card_map, Fin.card_Ici, Fin.card_Ici] at hc
      have hi := (e j).isLt
      omega
    _ = _ := htop.trans (congrArg (fun l => partialSum a l - partialSum a (n - I.card)) (Nat.sub_add_cancel hk))

/-- The face on which the sum of all coordinates attains its cap. -/
def Perm {n : ℕ} (a : Coordinates n) : Set (Coordinates n) :=
  K a ∩ {x | (∑ i, x i) = partialSum a n}

theorem mem_Perm_self {n : ℕ} {a : Coordinates n} (ha : Sorted a) : a ∈ Perm a :=
  ⟨⟨ha.1, sum_le_largest_entries ha.2⟩, (partialSum_top a).symm⟩

theorem isClosed_Perm {n : ℕ} (a : Coordinates n) : IsClosed (Perm a) :=
  (isClosed_K a).inter (isClosed_eq (continuous_finsetSum univ fun i _ => continuous_apply i)
    continuous_const)

theorem isCompact_Perm {n : ℕ} (a : Coordinates n) : IsCompact (Perm a) :=
  (isCompact_K a).of_isClosed_subset (isClosed_Perm a) (fun _ h => h.1)

theorem isCompact_chartImage {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    IsCompact (dropCoordinate i '' Perm a) :=
  (isCompact_Perm a).image (continuous_dropCoordinate i)

/-- Chart volume in the coordinates surviving deletion of `i`. -/
def chartVolume {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) : ℝ :=
  (volume (dropCoordinate i '' Perm a)).toReal

/-- Use the chart dropping the final coordinate. The empty case is only
a totalization, and the cone formulas use `Q` on nonempty lists. -/
def Q : {n : ℕ} → Coordinates n → ℝ
  | 0, _ => 0
  | n + 1, a => chartVolume a (Fin.last n)

theorem Q_one {a : Coordinates 1} (ha : 0 ≤ a 0) : Q a = 1 := by
  have hmono : Monotone a := fun i j _ => by rw [Subsingleton.elim i j]
  have h : a ∈ Perm a := mem_Perm_self ⟨fun i => Subsingleton.elim i 0 ▸ ha, hmono⟩
  have he : dropCoordinate (Fin.last 0) '' Perm a = univ := by
    ext x
    exact iff_true_intro ⟨a, h, Subsingleton.elim _ _⟩
  change (volume (dropCoordinate (Fin.last 0) '' Perm a)).toReal = 1
  rw [he]
  simp [volume_pi]

/-- Restrict coordinates to a chosen subset, enumerating the chosen indices
in increasing order. -/
def restrictCoordinates {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (x : Coordinates n) : Coordinates k :=
  fun j => x (I.orderEmbOfFin hI j)

theorem sum_restrictCoordinates {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (x : Coordinates n) (J : Finset (Fin k)) :
    (∑ j ∈ J, restrictCoordinates I hI x j) = ∑ j ∈ J.map (I.orderEmbOfFin hI).toEmbedding, x j := by
  rw [sum_map]
  rfl

theorem sum_restrictCoordinates_univ {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (x : Coordinates n) : (∑ j, restrictCoordinates I hI x j) = ∑ j ∈ I, x j := by
  rw [sum_restrictCoordinates, map_orderEmbOfFin_univ]

/-- The two complementary blocks, starting with the subset on which the
face condition is imposed. -/
def faceCoordinates {n : ℕ} (I : Finset (Fin n)) (x : Coordinates n) :
    Coordinates I.card × Coordinates (n - I.card) :=
  (restrictCoordinates I rfl x, restrictCoordinates Iᶜ (by simp [card_compl]) x)

def complementIndexEquiv {n : ℕ} (I : Finset (Fin n)) :
    {i : Fin n // i ∉ I} ≃ Fin (n - I.card) :=
  (Equiv.subtypeEquivRight (fun i => (show i ∈ Iᶜ ↔ i ∉ I from Finset.mem_compl).symm)).trans
    (Iᶜ.orderIsoOfFin (by simp [card_compl])).toEquiv.symm

/-- Split product Lebesgue coordinates, with an arbitrary indexing of the complementary block. -/
def blockCoordinatesEquiv {n k : ℕ} (I : Finset (Fin n)) (e : {i : Fin n // i ∉ I} ≃ Fin k) :
    Coordinates n ≃ᵐ Coordinates I.card × Coordinates k :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· ∈ I)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin I.card => ℝ) (I.orderIsoOfFin rfl).toEquiv.symm).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e))

/-- Split product Lebesgue coordinates into the selected subset and its complement in index order. -/
def faceCoordinatesEquiv {n : ℕ} (I : Finset (Fin n)) :
    Coordinates n ≃ᵐ Coordinates I.card × Coordinates (n - I.card) :=
  blockCoordinatesEquiv I (complementIndexEquiv I)

private theorem piCongrLeft_apply_const {ι κ : Type*} (e : ι ≃ κ) (x : ι → ℝ) (j : κ) :
    MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e x j = x (e.symm j) := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [MeasurableEquiv.piCongrLeft_apply_apply, e.symm_apply_apply]

theorem blockCoordinatesEquiv_apply {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) (x : Coordinates n) :
    blockCoordinatesEquiv I e x = (restrictCoordinates I rfl x, fun j => x (e.symm j).val) := by
  apply Prod.ext <;> funext i
  · change MeasurableEquiv.piCongrLeft (fun _ : Fin I.card => ℝ) (I.orderIsoOfFin rfl).toEquiv.symm
      (fun j : ↥I => x j) i = _
    rw [piCongrLeft_apply_const]
    rfl
  · change MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e
      (fun j : {j : Fin n // j ∉ I} => x j) i = _
    rw [piCongrLeft_apply_const]

@[simp] theorem faceCoordinatesEquiv_apply {n : ℕ} (I : Finset (Fin n)) (x : Coordinates n) :
    faceCoordinatesEquiv I x = faceCoordinates I x :=
  blockCoordinatesEquiv_apply I (complementIndexEquiv I) x

theorem measurePreserving_blockCoordinates {n k : ℕ} (I : Finset (Fin n))
    (e : {i : Fin n // i ∉ I} ≃ Fin k) :
    MeasurePreserving (blockCoordinatesEquiv I e) volume ((volume : Measure (Coordinates I.card)).prod volume) := by
  unfold blockCoordinatesEquiv
  have hl := volume_measurePreserving_piCongrLeft (fun _ : Fin I.card => ℝ)
    (I.orderIsoOfFin rfl).toEquiv.symm
  have hr := volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) e
  have h₀ : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· ∈ I))
      volume ((volume : Measure (I → ℝ)).prod (volume : Measure ({i : Fin n // i ∉ I} → ℝ))) := by
    have hi : (Subtype.fintype (fun i : Fin n => i ∈ I)) = Finset.Subtype.fintype I :=
      Subsingleton.elim _ _
    have hp := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n => ℝ)
      (fun _ => (volume : Measure ℝ)) (· ∈ I)
    rw [hi] at hp
    simpa only [volume_pi] using hp
  exact (hl.prod hr).comp h₀

theorem measurePreserving_faceCoordinates {n : ℕ} (I : Finset (Fin n)) :
    MeasurePreserving (faceCoordinatesEquiv I) volume ((volume : Measure (Coordinates I.card)).prod volume) :=
  measurePreserving_blockCoordinates I (complementIndexEquiv I)

private theorem map_filter_restrict {n k : ℕ} (I J : Finset (Fin n)) (hI : I.card = k) :
    (univ.filter (fun j => I.orderEmbOfFin hI j ∈ J)).map (I.orderEmbOfFin hI).toEmbedding = J ∩ I := by
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, orderEmbOfFin_mem _ _ _⟩
  · rintro ⟨hj, hi⟩
    have h : i ∈ Set.range (I.orderEmbOfFin hI) := by
      rwa [range_orderEmbOfFin, mem_coe]
    obtain ⟨j, rfl⟩ := h
    exact ⟨j, hj, rfl⟩

/-- The two factor memberships in the first identity of Lemma 3.1. -/
theorem mem_body_face_iff {n : ℕ} {a x : Coordinates n} (ha : Monotone a) (I : Finset (Fin n)) :
    (x ∈ K a ∧ (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)) ↔
      (faceCoordinates I x).1 ∈ Perm (takeSuffix a (card_finset_fin_le I)) ∧
        (faceCoordinates I x).2 ∈ K (takePrefix a (Nat.sub_le ..)) := by
  let k := I.card
  let m := n - k
  have hkn : k ≤ n := card_finset_fin_le I
  have hmn : m ≤ n := Nat.sub_le ..
  have hc : Iᶜ.card = m := by simp [m, k, card_compl]
  let e := I.orderEmbOfFin rfl
  let f := Iᶜ.orderEmbOfFin hc
  let y := restrictCoordinates I rfl x
  let z := restrictCoordinates Iᶜ hc x
  change (x ∈ K a ∧ (∑ j ∈ I, x j) = partialSum a n - partialSum a m) ↔
    y ∈ Perm (takeSuffix a hkn) ∧ z ∈ K (takePrefix a hmn)
  constructor
  · rintro ⟨hx, hI⟩
    refine ⟨⟨⟨fun j => hx.1 (e j), fun J => ?_⟩, ?_⟩, ⟨fun j => hx.1 (f j), fun J => ?_⟩⟩
    · rw [sum_restrictCoordinates I rfl, suffix_caps a hkn (card_finset_fin_le J)]
      simpa only [card_map] using hx.2 (J.map e.toEmbedding)
    · change (∑ j, y j) = _
      rw [sum_restrictCoordinates_univ I rfl, hI, partialSum_takeSuffix a hkn le_rfl,
        Nat.sub_add_cancel hkn]
    · have hdis : Disjoint I (J.map f.toEmbedding) := by
        apply Finset.disjoint_left.2
        intro i hi hj
        obtain ⟨j, _, rfl⟩ := mem_map.1 hj
        exact (Finset.mem_compl.1 (orderEmbOfFin_mem Iᶜ hc j)) hi
      have hh := hx.2 (I ∪ J.map f.toEmbedding)
      rw [sum_union hdis, card_union_of_disjoint hdis, card_map, hI] at hh
      rw [sum_restrictCoordinates Iᶜ hc, partialSum_takePrefix a hmn le_rfl,
        partialSum_takePrefix a hmn (Nat.sub_le ..)]
      have he : n - (I.card + J.card) = m - J.card := by unfold m k; omega
      rw [he] at hh
      linarith only [hh]
  · rintro ⟨hy, hz⟩
    refine ⟨⟨fun j => ?_, fun J => ?_⟩, ?_⟩
    · by_cases hj : j ∈ I
      · have hr : j ∈ Set.range e := by unfold e; rwa [range_orderEmbOfFin, mem_coe]
        obtain ⟨p, rfl⟩ := hr
        exact hy.1.1 p
      · have hr : j ∈ Set.range f := by
          unfold f
          simpa only [range_orderEmbOfFin, mem_coe, Finset.mem_compl] using hj
        obtain ⟨p, rfl⟩ := hr
        exact hz.1 p
    · let J₁ := univ.filter (fun p => e p ∈ J)
      let J₂ := univ.filter (fun p => f p ∈ J)
      have h₁ : J₁.map e.toEmbedding = J ∩ I := map_filter_restrict I J rfl
      have h₂ : J₂.map f.toEmbedding = J ∩ Iᶜ := map_filter_restrict Iᶜ J hc
      have hcover : J₁.map e.toEmbedding ∪ J₂.map f.toEmbedding = J := by
        rw [h₁, h₂]
        ext j
        simp
      have hdis : Disjoint (J₁.map e.toEmbedding) (J₂.map f.toEmbedding) := by
        rw [h₁, h₂]
        exact Finset.disjoint_left.2 fun _ hj hj' =>
          (Finset.mem_compl.1 (Finset.mem_inter.1 hj').2) (Finset.mem_inter.1 hj).2
      have hcard : J.card = J₁.card + J₂.card := by
        rw [← hcover, card_union_of_disjoint hdis, card_map, card_map]
      have hy₁ := hy.1.2 J₁
      have hz₂ := hz.2 J₂
      rw [sum_restrictCoordinates I rfl, suffix_caps a hkn (card_finset_fin_le J₁)] at hy₁
      rw [sum_restrictCoordinates Iᶜ hc, partialSum_takePrefix a hmn le_rfl,
        partialSum_takePrefix a hmn (Nat.sub_le ..)] at hz₂
      have hk₁ : J₁.card ≤ k := card_finset_fin_le J₁
      have hk₂ : J₂.card ≤ m := card_finset_fin_le J₂
      have hh : m ≤ n - J₁.card := by unfold m; omega
      have hshift := partialSum_block_mono ha hk₂ hh (Nat.sub_le n J₁.card)
      have he : n - J₁.card - J₂.card = n - J.card := by omega
      rw [he] at hshift
      have hsum : (∑ j ∈ J, x j) = (∑ j ∈ J₁.map e.toEmbedding, x j) +
          ∑ j ∈ J₂.map f.toEmbedding, x j := by rw [← sum_union hdis, hcover]
      rw [hsum]
      linarith only [hy₁, hz₂, hshift]
    · have hsum := hy.2
      change (∑ j, y j) = _ at hsum
      rw [sum_restrictCoordinates_univ I rfl, partialSum_takeSuffix a hkn le_rfl,
        show n - k + k = n by omega] at hsum
      exact hsum

/-- Lemma 3.1 for `K`. The right-hand side is written in the original
coordinate space using the two complementary restrictions. -/
theorem body_face_eq_product {n : ℕ} (a : Coordinates n) (ha : Monotone a) (I : Finset (Fin n)) :
    K a ∩ {x | (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)} =
      faceCoordinates I ⁻¹' (Perm (takeSuffix a (card_finset_fin_le I)) ×ˢ
        K (takePrefix a (Nat.sub_le ..))) := by
  ext x
  exact mem_body_face_iff ha I

/-- The second identity in Lemma 3.1, using the ambient total to identify
the maximal total on the complementary block. -/
theorem perm_face_eq_product {n : ℕ} (a : Coordinates n) (ha : Monotone a) (I : Finset (Fin n)) :
    Perm a ∩ {x | (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)} =
      faceCoordinates I ⁻¹' (Perm (takeSuffix a (card_finset_fin_le I)) ×ˢ
        Perm (takePrefix a (Nat.sub_le ..))) := by
  ext x
  have hc : Iᶜ.card = n - I.card := by simp [card_compl]
  have hsum := sum_compl_add_sum I (fun j => x j)
  have hp : partialSum (takePrefix a (Nat.sub_le n I.card)) (n - I.card) = partialSum a (n - I.card) :=
    partialSum_takePrefix a (Nat.sub_le ..) le_rfl
  change ((x ∈ K a ∧ (∑ j, x j) = partialSum a n) ∧
      (∑ j ∈ I, x j) = partialSum a n - partialSum a (n - I.card)) ↔
    (faceCoordinates I x).1 ∈ Perm (takeSuffix a (card_finset_fin_le I)) ∧
      ((faceCoordinates I x).2 ∈ K (takePrefix a (Nat.sub_le ..)) ∧
        (∑ j, restrictCoordinates Iᶜ hc x j) = partialSum (takePrefix a (Nat.sub_le ..)) (n - I.card))
  rw [sum_restrictCoordinates_univ, hp]
  constructor
  · rintro ⟨⟨hx, htotal⟩, hI⟩
    obtain ⟨hy, hz⟩ := (mem_body_face_iff ha I).1 ⟨hx, hI⟩
    exact ⟨hy, hz, by linarith only [hsum, htotal, hI]⟩
  · rintro ⟨hy, hz, hzsum⟩
    obtain ⟨hx, hI⟩ := (mem_body_face_iff ha I).2 ⟨hy, hz⟩
    exact ⟨⟨hx, by linarith only [hsum, hI, hzsum]⟩, hI⟩

theorem mem_K_comp_equiv {n : ℕ} {a x : Coordinates n} (e : Equiv.Perm (Fin n)) :
    x ∘ e ∈ K a ↔ x ∈ K a := by
  have h (e' : Equiv.Perm (Fin n)) (y : Coordinates n) (hy : y ∈ K a) : y ∘ e' ∈ K a := by
    refine ⟨fun i => hy.1 (e' i), fun I => ?_⟩
    have hsum := hy.2 (I.map e'.toEmbedding)
    rw [sum_map, card_map] at hsum
    exact hsum
  exact ⟨fun hx => by simpa [Function.comp_def] using h e.symm (x ∘ e) hx, h e x⟩

theorem mem_Perm_comp_equiv {n : ℕ} {a x : Coordinates n} (e : Equiv.Perm (Fin n)) :
    x ∘ e ∈ Perm a ↔ x ∈ Perm a := by
  change (x ∘ e ∈ K a ∧ (∑ i, x (e i)) = partialSum a n) ↔
    (x ∈ K a ∧ (∑ i, x i) = partialSum a n)
  rw [mem_K_comp_equiv, Equiv.sum_comp e x]

/-- The indices surviving a coordinate deletion. -/
def remainingIndices {n : ℕ} (i : Fin (n + 1)) : Fin n ≃ {j : Fin (n + 1) // j ≠ i} :=
  (Equiv.ofInjective i.succAbove i.succAbove_right_injective).trans
    (Equiv.subtypeEquivRight fun j => by rw [Fin.range_succAbove]; simp)

@[simp] theorem remainingIndices_apply_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (remainingIndices i j).val = i.succAbove j := rfl

/-- Coordinate charts of `Perm` have the same volume. A permutation carrying
one omitted index to the other induces a permutation of the chart coordinates. -/
theorem chartVolume_eq {n : ℕ} (a : Coordinates (n + 1)) (i j : Fin (n + 1)) :
    chartVolume a i = chartVolume a j := by
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left i j
  let e' : {q : Fin (n + 1) // q ≠ i} ≃ {q : Fin (n + 1) // q ≠ j} :=
    e.subtypeEquiv (fun q => by rw [← he, e.injective.ne_iff])
  let f := ((remainingIndices i).trans e').trans (remainingIndices j).symm
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) f
  have hf (l : Fin n) : j.succAbove (f l) = e (i.succAbove l) := by
    have h : remainingIndices j (f l) = e' (remainingIndices i l) := by simp [f]
    exact congrArg Subtype.val h
  have hmap (x : Coordinates (n + 1)) : F (dropCoordinate i (x ∘ e)) = dropCoordinate j x := by
    ext l
    rw [show F (dropCoordinate i (x ∘ e)) l = x (e (i.succAbove (f.symm l))) from
      piCongrLeft_apply_const f _ l, ← hf, f.apply_symm_apply]
    rfl
  have hpre : F ⁻¹' (dropCoordinate j '' Perm a) = dropCoordinate i '' Perm a := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x ∘ e, (mem_Perm_comp_equiv e).2 hx, F.injective ((hmap x).trans hxy)⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x ∘ e.symm, (mem_Perm_comp_equiv e.symm).2 hx, ?_⟩
      have h := hmap (x ∘ e.symm)
      simpa [Function.comp_def] using h.symm
  have hμ : MeasurePreserving F := volume_measurePreserving_piCongrLeft _ f
  rw [chartVolume, chartVolume, ← hpre, hμ.measure_preimage (isCompact_chartImage a j).measurableSet.nullMeasurableSet]

theorem chartVolume_eq_Q {n : ℕ} (a : Coordinates (n + 1)) (i : Fin (n + 1)) :
    chartVolume a i = Q a := chartVolume_eq a i (Fin.last n)

end

end SJA
