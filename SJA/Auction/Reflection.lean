module

public import SJA.Auction.PricePathDeficiency
import SJA.OrderedDeformation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

/-- Reverse the entries and subtract them from the common cap. -/
def reflectedList {n : ℕ} (e : ℝ) (w : Coordinates n) : Coordinates n :=
  fun j => e - w j.rev

/-- Reflect a type in the centre of the cube of side `e`. -/
def reflectedPoint {n : ℕ} (e : ℝ) (x : Coordinates n) : Coordinates n :=
  fun j => e - x j

theorem reflectedList_involutive {n : ℕ} (e : ℝ) : Function.Involutive (reflectedList (n := n) e) := by
  intro w
  funext j
  simp [reflectedList]

theorem reflectedPoint_involutive {n : ℕ} (e : ℝ) : Function.Involutive (reflectedPoint (n := n) e) := by
  intro x
  funext j
  simp [reflectedPoint]

theorem measurePreserving_reflectedPoint (n : ℕ) (e : ℝ) :
    MeasurePreserving (reflectedPoint (n := n) e) volume volume :=
  (volume : Measure (Coordinates n)).measurePreserving_sub_left (fun _ => e)

theorem sorted_reflectedList {n : ℕ} {e : ℝ} {w : Coordinates n} (hw : Sorted w)
    (hle : ∀ j, w j ≤ e) : Sorted (reflectedList e w) :=
  ⟨fun j => sub_nonneg.2 (hle j.rev), fun _ _ hij => sub_le_sub_left (hw.2 (Fin.rev_le_rev.2 hij)) e⟩

theorem reflectedList_le_cap {n : ℕ} {e : ℝ} {w : Coordinates n} (hw : Sorted w) (j : Fin n) :
    reflectedList e w j ≤ e := sub_le_self _ (hw.1 j.rev)

theorem tailSum_reflectedList {n k : ℕ} (w : Coordinates n) (e : ℝ) (hk : k ≤ n) :
    partialSum (reflectedList e w) n - partialSum (reflectedList e w) (n - k) =
      (k : ℝ) * e - partialSum w k := by
  have h := sum_block_eq_partialSum_sub (b := n - k) (k := k) (reflectedList e w) (by omega)
  have he := congrArg (fun j => partialSum (reflectedList e w) j -
    partialSum (reflectedList e w) (n - k)) (Nat.sub_add_cancel hk)
  rw [← h.trans he]
  simp only [reflectedList, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [← partialSum_takePrefix w hk le_rfl, partialSum_top]
  apply Finset.sum_equiv (Fin.revPerm (n := k)) (by simp)
  intro j _
  apply congrArg w
  apply Fin.ext
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
  have := j.isLt
  omega

theorem partialSum_reflectedList_full {n : ℕ} (w : Coordinates n) (e : ℝ) :
    partialSum (reflectedList e w) n = (n : ℝ) * e - partialSum w n := by
  simpa only [Nat.sub_self, partialSum_zero, sub_zero] using tailSum_reflectedList w e le_rfl

private theorem subsetSum_lower_of_mem_Perm {n : ℕ} {w x : Coordinates n} (hx : x ∈ Perm w)
    (J : Finset (Fin n)) : partialSum w J.card ≤ ∑ j ∈ J, x j := by
  have h := hx.1.2 Jᶜ
  rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self (card_finset_fin_le J)] at h
  have he := Finset.sum_compl_add_sum J x
  rw [hx.2] at he
  linarith only [h, he]

theorem coordinate_le_cap_of_mem_K {n : ℕ} {w x : Coordinates n} (hx : x ∈ K w)
    {e : ℝ} (he : ∀ i, w i ≤ e) (i : Fin n) : x i ≤ e := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := hx.2 {i}
    rw [Finset.sum_singleton, Finset.card_singleton, Nat.add_sub_cancel] at h
    have he' := partialSum_add_entry w (Fin.last n)
    rw [Fin.val_last] at he'
    linarith only [h, he', he (Fin.last n)]

private theorem reflectedPoint_mem_Perm {n : ℕ} {w x : Coordinates n} {e : ℝ}
    (he : ∀ i, w i ≤ e) (hx : x ∈ Perm w) : reflectedPoint e x ∈ Perm (reflectedList e w) := by
  refine ⟨⟨fun i => sub_nonneg.2 (coordinate_le_cap_of_mem_K hx.1 he i), fun J => ?_⟩, ?_⟩
  · rw [tailSum_reflectedList _ _ (card_finset_fin_le J)]
    simp only [reflectedPoint, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    exact sub_le_sub_left (subsetSum_lower_of_mem_Perm hx J) _
  · change (∑ i, (e - x i)) = partialSum (reflectedList e w) n
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hx.2, partialSum_reflectedList_full]

theorem Perm_reflectedList {n : ℕ} {w : Coordinates n} {e : ℝ} (hw : Sorted w)
    (he : ∀ i, w i ≤ e) : Perm (reflectedList e w) = reflectedPoint e '' Perm w := by
  ext x
  constructor
  · intro hx
    have h := reflectedPoint_mem_Perm (reflectedList_le_cap (e := e) hw) hx
    rw [reflectedList_involutive e w] at h
    exact ⟨_, h, reflectedPoint_involutive e x⟩
  · rintro ⟨x, hx, rfl⟩
    exact reflectedPoint_mem_Perm he hx

theorem Q_reflectedList {n : ℕ} {w : Coordinates n} {e : ℝ} (hw : Sorted w)
    (he : ∀ i, w i ≤ e) : Q (reflectedList e w) = Q w := by
  cases n with
  | zero => rfl
  | succ n =>
    let i := Fin.last n
    let A := dropCoordinate i '' Perm w
    let B := dropCoordinate i '' Perm (reflectedList e w)
    have hB : B = reflectedPoint e '' A := by
      dsimp only [B, A]
      rw [Perm_reflectedList hw he, image_image, image_image]
      rfl
    have hpre : reflectedPoint e ⁻¹' B = A := by
      rw [hB, (reflectedPoint_involutive e).injective.preimage_image]
    have hμ := measurePreserving_reflectedPoint n e
    have hs : MeasurableSet B := (isCompact_chartImage (reflectedList e w) i).measurableSet
    have hv := hμ.measure_preimage hs.nullMeasurableSet
    rw [hpre] at hv
    exact congrArg ENNReal.toReal hv.symm

end

end SJA.Auction
