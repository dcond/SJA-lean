module

public import SJA.Faces
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

@[expose] public section

open Finset Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- Replace the first `m` entries of a list by zeros. -/
def truncateTail {n : ℕ} (a : Coordinates n) (m : Fin (n + 1)) : Coordinates n :=
  fun i => if m.val ≤ i.val then a i else 0

/-- The proposed vertices, allowing every permutation of a zero-truncated list. -/
def bodyVertices {n : ℕ} (a : Coordinates n) : Set (Coordinates n) :=
  Set.range fun p : Fin (n + 1) × Equiv.Perm (Fin n) => truncateTail a p.1 ∘ p.2.symm

/-- The coordinates at which a vector is nonzero. -/
def nonzeroCoordinates {n : ℕ} (x : Coordinates n) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

@[simp] theorem mem_nonzeroCoordinates {n : ℕ} {x : Coordinates n} {i : Fin n} :
    i ∈ nonzeroCoordinates x ↔ x i ≠ 0 := by
  simp [nonzeroCoordinates]

theorem bodyVertices_finite {n : ℕ} (a : Coordinates n) : (bodyVertices a).Finite :=
  Set.finite_range _

theorem bodyVertices_subset_K {n : ℕ} {a : Coordinates n} (ha : Sorted a) : bodyVertices a ⊆ K a := by
  rintro _ ⟨⟨m, e⟩, rfl⟩
  apply (mem_K_comp_equiv e.symm).2
  refine mem_K_of_coordinate_le (mem_Perm_self ha).1 (fun i => ?_) (fun i => ?_)
  · by_cases h : m.val ≤ i.val <;> simp [truncateTail, h, ha.1 i]
  · by_cases h : m.val ≤ i.val <;> simp [truncateTail, h, ha.1 i]

private theorem map_valEmbedding_filter_lt {n k : ℕ} (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter fun i => i.val < k).map Fin.valEmbedding = range k := by
  ext j
  simp only [mem_map, mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, hj.trans_le hk⟩, hj, rfl⟩

private theorem card_filter_ge {n k : ℕ} (hk : k ≤ n) :
    #((univ : Finset (Fin n)).filter fun i => k ≤ i.val) = n - k := by
  have he : ((univ : Finset (Fin n)).filter fun i => k ≤ i.val) =
      ((univ : Finset (Fin n)).filter fun i => i.val < k)ᶜ := by
    ext i
    simp [not_lt]
  rw [he, card_compl, Fintype.card_fin, ← card_map Fin.valEmbedding,
    map_valEmbedding_filter_lt hk, card_range]

private theorem sum_filter_ge_eq {n : ℕ} (a : Coordinates n) (k : ℕ) :
    (∑ i ∈ (univ.filter fun i : Fin n => k ≤ i.val), a i) =
      partialSum a n - partialSum a k := by
  rw [sum_filter, partialSum_top, partialSum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases hi : i.val < k <;> simp [hi, not_le]

theorem bodyVertex_saturates_nonzero_cap {n : ℕ} {a w : Coordinates n}
    (ha : ∀ i, 0 < a i) (hw : w ∈ bodyVertices a) :
    (∑ i ∈ nonzeroCoordinates w, w i) = partialSum a n - partialSum a (n - (nonzeroCoordinates w).card) := by
  obtain ⟨⟨m, e⟩, rfl⟩ := hw
  let I := (univ : Finset (Fin n)).filter fun i => m.val ≤ i.val
  let b := truncateTail a m
  have hI : nonzeroCoordinates (b ∘ e.symm) = I.map e.toEmbedding := by
    ext i
    simp only [mem_nonzeroCoordinates, Function.comp_apply, mem_map]
    constructor
    · intro hi
      refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
      apply mem_filter.2
      refine ⟨mem_univ _, ?_⟩
      by_contra h
      exact hi (ite_eq_right h)
    · rintro ⟨j, hj, rfl⟩
      simpa [b, truncateTail, (mem_filter.1 hj).2] using (ha j).ne'
  have hm : m.val ≤ n := Nat.le_of_lt_succ m.isLt
  change (∑ i ∈ nonzeroCoordinates (b ∘ e.symm), (b ∘ e.symm) i) =
    partialSum a n - partialSum a (n - (nonzeroCoordinates (b ∘ e.symm)).card)
  rw [hI, sum_map, card_map]
  simp only [Equiv.toEmbedding_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rw [show I.card = n - m.val from card_filter_ge hm, Nat.sub_sub_self hm]
  refine (sum_congr rfl fun i hi => ?_).trans (sum_filter_ge_eq a m.val)
  exact ite_eq_left (mem_filter.1 hi).2

theorem vertex_section {n : ℕ} {a w x : Coordinates n} (ha : Sorted a)
    (ha₀ : ∀ i, 0 < a i) (hw : w ∈ bodyVertices a)
    (hfix : (faceCoordinates (nonzeroCoordinates w) x).1 = (faceCoordinates (nonzeroCoordinates w) w).1) :
    x ∈ K a ↔ (faceCoordinates (nonzeroCoordinates w) x).2 ∈ K (takePrefix a (Nat.sub_le ..)) := by
  let I := nonzeroCoordinates w
  have hs : (∑ i ∈ I, w i) = partialSum a n - partialSum a (n - I.card) :=
    bodyVertex_saturates_nonzero_cap ha₀ hw
  have hx : (∑ i ∈ I, x i) = partialSum a n - partialSum a (n - I.card) := by
    have h := congrArg (fun v : Coordinates I.card => ∑ i, v i) hfix
    change (∑ i, restrictCoordinates I rfl x i) = ∑ i, restrictCoordinates I rfl w i at h
    rwa [sum_restrictCoordinates_univ, sum_restrictCoordinates_univ, hs] at h
  have hp := ((mem_body_face_iff ha.2 I).1 ⟨bodyVertices_subset_K ha hw, hs⟩).1
  constructor
  · intro h
    exact ((mem_body_face_iff ha.2 I).1 ⟨h, hx⟩).2
  · intro h
    exact ((mem_body_face_iff ha.2 I).2 ⟨hfix.symm ▸ hp, h⟩).1

private def extendCoordinates {n : ℕ} (a : Coordinates n) (j : ℕ) : ℝ :=
  if h : j < n then a ⟨j, h⟩ else 0

private theorem extendCoordinates_apply {n : ℕ} (a : Coordinates n) (j : Fin n) :
    extendCoordinates a j.val = a j := by
  simp [extendCoordinates, j.isLt]

private theorem partialSum_eq_sum_range {n k : ℕ} (a : Coordinates n) (hk : k ≤ n) :
    partialSum a k = ∑ i ∈ range k, extendCoordinates a i := by
  rw [partialSum, ← sum_filter, ← map_valEmbedding_filter_lt hk, sum_map]
  exact sum_congr rfl fun i _ => (extendCoordinates_apply a i).symm

private theorem weighted_sum_le_of_partialSum_le {n : ℕ} {x y g : Coordinates n}
    (hxy : ∀ k ≤ n, partialSum x k ≤ partialSum y k)
    (hg₀ : ∀ i, 0 ≤ g i) (hg : Antitone g) :
    (∑ i, x i * g i) ≤ ∑ i, y i * g i := by
  have h := sum_mul_le_sum_mul_of_sum_range_le (f := extendCoordinates x) (c := extendCoordinates y)
    (n := n) (g := extendCoordinates g)
    (fun k hk => by simpa only [← partialSum_eq_sum_range _ hk] using hxy k hk)
    (fun j => by unfold extendCoordinates; split_ifs with hj; exacts [hg₀ _, le_rfl])
    (fun i hi j hj hij => by
      rw [extendCoordinates_apply g (⟨i, hi⟩ : Fin n), extendCoordinates_apply g (⟨j, hj⟩ : Fin n)]
      exact hg (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij))
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [extendCoordinates_apply] using h

private theorem partialSum_rev_eq {n : ℕ} (a : Coordinates n) (k : ℕ) (hk : k ≤ n) :
    partialSum (a ∘ Fin.rev) k = partialSum a n - partialSum a (n - k) := by
  rw [partialSum, ← sum_filter_ge_eq, sum_filter]
  change (∑ i : Fin n, if i.val < k then a i.rev else 0) = _
  have he' : (∑ i : Fin n, if i.val < k then a i.rev else 0) =
      ∑ i : Fin n, if i.rev.val < k then a i else 0 :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin n => if i.val < k then a i.rev else 0)).symm.trans
      (by simp only [Fin.revPerm_apply, Fin.rev_rev])
  rw [he']
  apply sum_congr rfl
  intro i _
  have h : (i.rev.val < k) ↔ n - k ≤ i.val := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  simp only [h]

private theorem sorted_weight_support_bound {n : ℕ} {a x u : Coordinates n}
    (hx : x ∈ K a) (hu : Monotone u) :
    (∑ i, u i * x i) ≤ ∑ i, max (u i) 0 * a i := by
  let g (i : Fin n) := max (u i.rev) 0
  have hg₀ : ∀ i, 0 ≤ g i := fun _ => le_max_right _ _
  have hg : Antitone g := fun i j hij => max_le_max (hu (Fin.rev_anti hij)) le_rfl
  have hxy (k : ℕ) (hk : k ≤ n) : partialSum (x ∘ Fin.rev) k ≤ partialSum (a ∘ Fin.rev) k := by
    rw [partialSum_rev_eq x k hk, partialSum_rev_eq a k hk, ← sum_filter_ge_eq]
    have h := hx.2 (univ.filter fun i : Fin n => n - k ≤ i.val)
    rwa [card_filter_ge (Nat.sub_le ..), Nat.sub_sub_self hk] at h
  calc
    (∑ i, u i * x i) ≤ ∑ i, max (u i) 0 * x i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hx.1 i)
    _ = ∑ i, (x ∘ Fin.rev) i * g i := by
      simpa only [g, Function.comp_apply, Fin.revPerm_apply, mul_comm] using
        (Equiv.sum_comp Fin.revPerm (fun i => max (u i) 0 * x i)).symm
    _ ≤ ∑ i, (a ∘ Fin.rev) i * g i := weighted_sum_le_of_partialSum_le hxy hg₀ hg
    _ = ∑ i, max (u i) 0 * a i := by
      simpa only [g, Function.comp_apply, Fin.revPerm_apply, mul_comm] using
        Equiv.sum_comp Fin.revPerm (fun i => max (u i) 0 * a i)

/-- Every linear objective on the body admits a maximizer among its
zero-truncated, permuted lists. -/
theorem exists_bodyVertex_maximizer {n : ℕ} {a : Coordinates n} (u : Coordinates n) :
    ∃ w ∈ bodyVertices a, ∀ x ∈ K a, (∑ i, u i * x i) ≤ ∑ i, u i * w i := by
  classical
  let e := Tuple.sort u
  let z := u ∘ e
  have hz : Monotone z := Tuple.monotone_sort u
  let I := univ.filter (fun i => z i ≤ 0)
  let m : Fin (n + 1) := ⟨I.card, by simpa using Nat.lt_succ_of_le (card_le_univ I)⟩
  let w := truncateTail a m ∘ e.symm
  refine ⟨w, ⟨(m, e), rfl⟩, fun x hx => ?_⟩
  calc
    (∑ i, u i * x i) = ∑ i, z i * (x ∘ e) i :=
      (Equiv.sum_comp e (fun i => u i * x i)).symm
    _ ≤ ∑ i, max (z i) 0 * a i := sorted_weight_support_bound ((mem_K_comp_equiv e).2 hx) hz
    _ = ∑ i, z i * w (e i) := by
      apply sum_congr rfl
      intro i _
      have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) hz
      by_cases hi : z i ≤ 0
      · have him : ¬ m.val ≤ i.val := not_le.2 (h.2 hi)
        simp [w, truncateTail, him, max_eq_right hi]
      · have him : m.val ≤ i.val := le_of_not_gt (fun hl => hi (h.1 hl))
        simp [w, truncateTail, him, max_eq_left (le_of_not_ge hi)]
    _ = ∑ i, u i * w i := Equiv.sum_comp e (fun i => u i * w i)

theorem body_convexHull {n : ℕ} {a : Coordinates n} (ha : Sorted a) : K a = convexHull ℝ (bodyVertices a) := by
  refine Subset.antisymm (fun x hx => ?_) (convexHull_min (bodyVertices_subset_K ha) (convex_K a))
  by_contra h
  obtain ⟨L, r, hr, hxL⟩ := geometric_hahn_banach_closed_point (convex_convexHull _ _)
    ((bodyVertices_finite a).isCompact_convexHull ℝ).isClosed h
  let u (i : Fin n) := L (Pi.single i 1)
  have hL (y : Coordinates n) : L y = ∑ i, u i * y i := by
    have he : (∑ i, y i • (Pi.single i 1 : Coordinates n)) = y := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    calc
      L y = L (∑ i, y i • (Pi.single i 1 : Coordinates n)) := congrArg L he.symm
      _ = ∑ i, u i * y i := by simp [map_sum, map_smul, u, mul_comm]
  obtain ⟨w, hw, hmax⟩ := exists_bodyVertex_maximizer (a := a) u
  have hle : L x ≤ L w := by simpa only [hL] using hmax x hx
  exact (hr w (subset_convexHull ℝ _ hw)).not_ge (hxL.le.trans hle)

theorem zero_mem_bodyVertices {n : ℕ} (a : Coordinates n) : 0 ∈ bodyVertices a := by
  refine ⟨(Fin.last n, Equiv.refl _), ?_⟩
  funext i
  simp [truncateTail, Nat.not_le_of_gt i.isLt]

/-- The body is the nonnegative part of the downward closure of the
convex hull of the permutations of its defining list. -/
theorem mem_K_iff_le_convexHull_permutations {n : ℕ} {a x : Coordinates n} (ha : Sorted a) :
    x ∈ K a ↔ 0 ≤ x ∧ ∃ y ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => a ∘ σ), x ≤ y := by
  let H := convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => a ∘ σ)
  let E := {z : Coordinates n | 0 ≤ z ∧ ∃ y ∈ H, z ≤ y}
  have hH : Convex ℝ H := convex_convexHull ℝ _
  have hE : Convex ℝ E := by
    rintro z ⟨hz₀, z', hz', hzle⟩ w ⟨hw₀, w', hw', hwle⟩ c d hc hd hcd
    exact ⟨fun i => add_nonneg (mul_nonneg hc (hz₀ i)) (mul_nonneg hd (hw₀ i)),
      c • z' + d • w', hH hz' hw' hc hd hcd,
      fun i => add_le_add (mul_le_mul_of_nonneg_left (hzle i) hc)
        (mul_le_mul_of_nonneg_left (hwle i) hd)⟩
  have hver : bodyVertices a ⊆ E := by
    rintro _ ⟨⟨m, σ⟩, rfl⟩
    refine ⟨fun i => ?_, a ∘ σ.symm, subset_convexHull ℝ _ (Set.mem_range_self σ.symm), fun i => ?_⟩ <;>
      simp only [Function.comp_apply, truncateTail, Pi.zero_apply] <;>
      split <;> simp [ha.1]
  have hsub : H ⊆ K a := convexHull_min (by
    rintro _ ⟨σ, rfl⟩
    exact (mem_K_comp_equiv σ).2 (mem_Perm_self ha).1) (convex_K a)
  change x ∈ K a ↔ x ∈ E
  constructor
  · rw [body_convexHull ha]
    intro hx
    exact convexHull_min hver hE hx
  · rintro ⟨hx, y, hy, hxy⟩
    exact mem_K_of_coordinate_le (hsub hy) hx hxy

/-- The total-sum face of a SIM body is the permutohedron
(Lemma `lem:sja-perm`). -/
theorem Perm_eq_convexHull_permutations {n : ℕ} {a : Coordinates n} (ha : Sorted a) :
    Perm a = convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => a ∘ σ) := by
  have hsub : convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => a ∘ σ) ⊆ Perm a := by
    have hc : Convex ℝ (Perm a) := by
      rintro x ⟨hx, hxsum⟩ y ⟨hy, hysum⟩ c d hc hd hcd
      refine ⟨(convex_K a) hx hy hc hd hcd, ?_⟩
      change (∑ i, (c * x i + d * y i)) = partialSum a n
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxsum, hysum,
        ← add_mul, hcd, one_mul]
    apply convexHull_min _ hc
    rintro _ ⟨σ, rfl⟩
    exact (mem_Perm_comp_equiv σ).2 (mem_Perm_self ha)
  refine Set.Subset.antisymm (fun x hx => ?_) hsub
  obtain ⟨_, y, hy, hxy⟩ := (mem_K_iff_le_convexHull_permutations ha).1 hx.1
  have hsum : (∑ i, x i) = ∑ i, y i := hx.2.trans (hsub hy).2.symm
  have heq : x = y := by
    funext i
    refine le_antisymm (hxy i) ?_
    by_contra! hi
    have hlt := Finset.sum_lt_sum (fun j _ => hxy j) ⟨i, Finset.mem_univ i, hi⟩
    exact hlt.ne hsum
  rwa [heq]

/-- A point of the body is a convex combination of vertices with zeros in
every coordinate where the point itself vanishes. -/
theorem mem_convexHull_bodyVertices_support {n : ℕ} {a x : Coordinates n} (ha : Sorted a) (hx : x ∈ K a) :
    x ∈ convexHull ℝ {w ∈ bodyVertices a | nonzeroCoordinates w ⊆ nonzeroCoordinates x} := by
  classical
  rw [body_convexHull ha] at hx
  obtain ⟨ι, _, p, v, hp, hp₁, hv, hx⟩ := mem_convexHull_iff_exists_fintype.1 hx
  let z (i : ι) := if p i = 0 then 0 else v i
  refine mem_convexHull_of_exists_fintype p z hp hp₁ (fun i => ?_) ?_
  · by_cases hi : p i = 0
    · refine ⟨by simpa [z, hi] using zero_mem_bodyVertices a, ?_⟩
      simp [z, hi, nonzeroCoordinates]
    · refine ⟨by simpa [z, hi] using hv i, ?_⟩
      intro j hj
      by_contra h
      have hxj : x j = 0 := by simpa only [mem_nonzeroCoordinates, not_not] using h
      have hs := congrArg (fun w : Coordinates n => w j) hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxj] at hs
      have hnonneg (l : ι) : 0 ≤ p l * v l j :=
        mul_nonneg (hp l) ((bodyVertices_subset_K ha (hv l)).1 j)
      rw [show z i = v i by simp [z, hi]] at hj
      have hzj : 0 < v i j := lt_of_le_of_ne ((bodyVertices_subset_K ha (hv i)).1 j)
        (mem_nonzeroCoordinates.1 hj).symm
      have hpos : 0 < p i * v i j := mul_pos (lt_of_le_of_ne (hp i) (Ne.symm hi)) hzj
      have hle := Finset.single_le_sum (f := fun l => p l * v l j) (fun l _ => hnonneg l)
        (Finset.mem_univ i)
      exact hpos.not_ge (hle.trans_eq hs)
  · rw [← hx]
    exact sum_congr rfl fun i _ => by by_cases hi : p i = 0 <;> simp [z, hi]

/-- A convex continuous objective at a point is bounded above by its value at
some vertex whose nonzero coordinates are among those of the point. -/
theorem exists_bodyVertex_ge_of_convexOn {n : ℕ} {a x : Coordinates n} {G : Coordinates n → ℝ}
    (ha : Sorted a) (hx : x ∈ K a) (hG : ContinuousOn G (K a)) (hc : ConvexOn ℝ (K a) G) :
    ∃ w ∈ bodyVertices a, nonzeroCoordinates w ⊆ nonzeroCoordinates x ∧ G x ≤ G w := by
  let W := {w ∈ bodyVertices a | nonzeroCoordinates w ⊆ nonzeroCoordinates x}
  have hx' : x ∈ convexHull ℝ W := mem_convexHull_bodyVertices_support ha hx
  have hsub : W ⊆ K a := fun _ hw => bodyVertices_subset_K ha hw.1
  have hWV : W ⊆ bodyVertices a := fun _ hw => hw.1
  have hW : IsCompact W := ((bodyVertices_finite a).subset hWV).isCompact
  obtain ⟨w, hw, hm⟩ := hW.exists_isMaxOn (convexHull_nonempty_iff.1 ⟨x, hx'⟩) (hG.mono hsub)
  have hle : W ⊆ {z ∈ K a | G z ≤ G w} := fun _ hz => ⟨hsub hz, hm hz⟩
  have hle' := convexHull_min hle (hc.convex_le (G w)) hx'
  exact ⟨w, hw.1, hw.2, hle'.2⟩

end

end SJA
