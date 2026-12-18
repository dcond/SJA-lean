module

public import SJA.CapComparison
public import SJA.ChargeMaximum
public import SJA.Path
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators

namespace SJA

noncomputable section

/-- The first entry of every nonempty calibrated list is one. -/
theorem Calibrated.first_eq_one {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    a 0 = 1 := by
  have hp : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hD := ha.2 1 Nat.one_pos hp
  rw [D_one _ (ha.1.1 0)] at hD
  change a 0 - 1 = 0 at hD
  linarith

theorem Calibrated.projection_eq_volume {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) :
    P a = V a := by
  have ha' := ha.2 (n + 1) (Nat.succ_pos n) le_rfl
  have he : SJA.takePrefix a (show n + 1 ≤ n + 1 from le_rfl) = a := by
    funext i
    rfl
  rw [he, D] at ha'
  exact (sub_eq_zero.1 ha').symm

theorem body_subset_radiusSimplex {n : ℕ} (a : Coordinates n) : K a ⊆ radiusSimplex n (partialSum a n) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have ht := hx.2 Finset.univ
  simpa only [card_univ, Fintype.card_fin, Nat.sub_self, partialSum_zero, sub_zero] using ht

theorem coordinateDownset_K {n : ℕ} (a : Coordinates n) : CoordinateDownset (K a) := by
  intro x hx y hy₀ hyx
  exact mem_K_of_coordinate_le hx hy₀ hyx

private def imposedCaps {n : ℕ} (a : Coordinates n) (E : Set (Coordinates n))
    (J : Finset (Finset (Fin n))) : Set (Coordinates n) :=
  {x ∈ E | ∀ I ∈ J, x ∈ capHalfspace I (partialSum a n - partialSum a (n - I.card))}

private theorem imposedCaps_insert {n : ℕ} (a : Coordinates n) (E : Set (Coordinates n))
    (J : Finset (Finset (Fin n))) (I : Finset (Fin n)) :
    imposedCaps a E (insert I J) =
      imposedCaps a E J ∩ capHalfspace I (partialSum a n - partialSum a (n - I.card)) := by
  ext x
  simp [imposedCaps, and_left_comm, and_assoc, and_comm]

/-- Corollary 7.4(iii). Compact downsets in the simplex with radius equal to
the calibrated total have volume at most their sum of projection volumes. -/
theorem simplex_downset_volume_le_projections {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) {E : Set (Coordinates (n + 1))}
    (hE : IsCompact E) (hDown : CoordinateDownset E)
    (hES : E ⊆ radiusSimplex (n + 1) (partialSum a (n + 1))) :
    (volume E).toReal ≤ projectionSum E := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let allCaps := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter
      fun I => 0 < I.card ∧ I.card < n + 1
    have hfull : imposedCaps a E allCaps = E ∩ K a := by
      ext x
      constructor
      · intro hx
        refine ⟨hx.1, (hES hx.1).1, fun I => ?_⟩
        by_cases hI : I.card = 0
        · have he := card_eq_zero.1 hI
          simp [he]
        · by_cases hJ : I.card = n + 1
          · have he := eq_univ_of_card I (by simpa only [Fintype.card_fin] using hJ)
            simpa only [he, card_univ, Fintype.card_fin, Nat.sub_self, partialSum_zero, sub_zero]
              using (hES hx.1).2
          · have hJlt : I.card < n + 1 := lt_of_le_of_ne (card_finset_fin_le I) hJ
            exact hx.2 I (mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hI, hJlt⟩)
      · intro hx
        exact ⟨hx.1, fun I _ => hx.2.2 I⟩
    have hc (J : Finset (Finset (Fin (n + 1)))) (hJ : J ⊆ allCaps) :
        IsCompact (imposedCaps a E J) ∧ CoordinateDownset (imposedCaps a E J) ∧
          (volume E).toReal - projectionSum E ≤
            (volume (imposedCaps a E J)).toReal - projectionSum (imposedCaps a E J) := by
      induction J using Finset.induction_on with
      | empty =>
        have he : imposedCaps a E ∅ = E := by ext x; simp [imposedCaps]
        rw [he]
        exact ⟨hE, hDown, le_rfl⟩
      | @insert I J hIJ ihJ =>
        have hh : I ∈ allCaps := hJ (mem_insert_self _ _)
        have hcard := (mem_filter.1 hh).2
        have hJ' : J ⊆ allCaps := fun j hj => hJ (mem_insert_of_mem hj)
        obtain ⟨hF, hFD, hdef⟩ := ihJ hJ'
        let k := n - I.card
        have hk : k + 1 = n + 1 - I.card := by omega
        have hkn : k < n := by omega
        let e := (complementIndexEquiv I).trans (finCongr hk.symm)
        let H := partialSum a (n + 1) - partialSum a (n + 1 - I.card)
        let F := imposedCaps a E J
        rw [imposedCaps_insert]
        refine ⟨hF.inter_right (isClosed_capHalfspace I H),
          coordinateDownset_inter hFD (coordinateDownset_capHalfspace I H), hdef.trans ?_⟩
        apply deficiency_le_deficiency_inter_cap e hF hFD (fun _ hx => hES hx.1)
        intro S hS hSD hSS
        have hkk : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn.le
        let b := takePrefix a hkk
        have hr : partialSum a (n + 1) - H = partialSum b (k + 1) := by
          rw [partialSum_takePrefix a hkk le_rfl, hk]
          dsimp only [H]
          ring
        exact ih k hkn (ha.takePrefix hkk) hS hSD (by rwa [← hr])
    obtain ⟨hF, _, hdef⟩ := hc allCaps Finset.Subset.rfl
    rw [hfull] at hF hdef
    have hbody := volume_le_projections_of_subset ha.feasible (by rw [ha.first_eq_one]; positivity)
      ha.projection_eq_volume hF inter_subset_right
    linarith only [hdef, hbody]

end

end SJA
