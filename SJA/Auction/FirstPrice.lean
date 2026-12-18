module

public import SJA.Auction.Mechanism
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set

namespace SJA.Auction

noncomputable section

theorem priceRegion_one (p : ℕ → ℝ) :
    priceRegion 1 p = Set.Icc 0 (fun _ => min 1 (p 1)) := by
  have hJ (J : Finset (Fin 1)) (h : J.Nonempty) : J = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hl := Finset.card_pos.2 h
    have hu := Finset.card_le_univ J
    simp only [Fintype.card_fin] at hu ⊢
    omega
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1, fun i => ?_⟩
    have h := hx.2 Finset.univ Finset.univ_nonempty
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one] at h
    exact le_min (hx.1.2 i) ((Subsingleton.elim (0 : Fin 1) i) ▸ h)
  · intro hx
    refine ⟨⟨hx.1, fun i => (hx.2 i).trans (min_le_left _ _)⟩, fun J h => ?_⟩
    rw [hJ J h, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one]
    exact (hx.2 0).trans (min_le_right _ _)

theorem volume_priceRegion_one (p : ℕ → ℝ) :
    (volume (priceRegion 1 p)).toReal = max (min 1 (p 1)) 0 := by
  rw [priceRegion_one]
  change (volume (Set.Icc (fun _ : Fin 1 => (0 : ℝ)) (fun _ => min 1 (p 1)))).toReal = _
  rw [Real.volume_Icc_pi]
  rw [Fin.prod_univ_one, sub_zero, ENNReal.toReal_ofReal']

theorem first_price_eq {m : ℕ} (hm : 0 < m) (p : ℕ → ℝ) (v : ℝ) :
    PriceStep m 1 p v ↔ v = 1 - 1 / ((m : ℝ) + 1) := by
  let w := 1 - 1 / ((m : ℝ) + 1)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hw₀ : 0 < w := sub_pos.2 ((div_lt_one hm1).2 (by linarith))
  have hw₁ : w < 1 := sub_lt_self _ (div_pos zero_lt_one hm1)
  unfold PriceStep PriceEquation
  rw [volume_priceRegion_one, Function.update_self, Nat.cast_one]
  change max (min 1 v) 0 = w ↔ v = w
  constructor
  · intro h
    have hv₀ : 0 < min 1 v := by
      by_contra! hv
      rw [max_eq_right hv] at h
      exact hw₀.ne' h.symm
    have hv₁ : v < 1 := by
      by_contra! hv
      rw [min_eq_left hv, max_eq_left zero_le_one] at h
      exact hw₁.ne h.symm
    rwa [max_eq_left hv₀.le, min_eq_right hv₁.le] at h
  · rintro rfl
    rw [min_eq_right hw₁.le, max_eq_left hw₀.le]

theorem first_price_existsUnique {m : ℕ} (hm : 0 < m) (p : ℕ → ℝ) :
    ∃! price, PriceStep m 1 p price := by
  refine ⟨1 - 1 / ((m : ℝ) + 1), (first_price_eq hm p _).2 rfl, fun v hv => ?_⟩
  exact (first_price_eq hm p v).1 hv

end

end SJA.Auction
