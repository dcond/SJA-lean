module

public import SJA.Auction.PriceLists
public import SJA.Auction.ReflectedVolume
public import SJA.Auction.FirstPrice
import SJA.SimplexScaling
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SJA.Auction

noncomputable section

def PricePathSolution.scaledReflectedEntries {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (r : ℕ) : Coordinates r := e⁻¹ • reflectedList e (s.entries r)

/-- The sum of the largest `k` reflected entries is the smaller of the
two bundle prices. -/
theorem PricePathSolution.tailSum_scaledReflectedEntries {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {k r : ℕ} (hkr : k ≤ r) (hr : r ≤ m) :
    partialSum (s.scaledReflectedEntries r) r - partialSum (s.scaledReflectedEntries r) (r - k) =
      min (s.price k) (s.price r) := by
  have hsum : (k : ℝ) * e - partialSum (s.entries r) k =
      ∑ i : Fin k, (e - takePrefix (s.entries r) hkr i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← partialSum_top, partialSum_takePrefix _ hkr le_rfl]
  unfold PricePathSolution.scaledReflectedEntries
  rw [partialSum_scale, partialSum_scale, ← mul_sub, tailSum_reflectedList _ _ hkr,
    hsum, s.prefix_reduction_eq_min ha he hkr hr]
  have he' : 0 ≤ e := zero_le_one.trans he
  unfold PricePathSolution.price
  rcases le_total (s.reduction k) (s.reduction r) with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h he')]
    ring
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h he')]
    ring

theorem PricePathSolution.scaledReflectedEntries_mem_cube {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e) (r : ℕ) :
    Sorted (s.scaledReflectedEntries r) ∧ ∀ i, s.scaledReflectedEntries r i < 1 := by
  have he' : 0 < e := zero_lt_one.trans_le he
  have hs : Sorted (reflectedList e (s.entries r)) := sorted_reflectedList
    (sorted_pricePath ha he r r (s.reduction r)) (pricePath_le_cap a e (s.reduction r) r r)
  refine ⟨⟨fun i => mul_nonneg (inv_nonneg.2 he'.le) (hs.1 i),
    fun i j hij => mul_le_mul_of_nonneg_left (hs.2 hij) (inv_nonneg.2 he'.le)⟩, fun i => ?_⟩
  change e⁻¹ * (e - s.entries r i.rev) < 1
  rw [mul_comm, ← div_eq_mul_inv, div_lt_one he']
  exact sub_lt_self _ (zero_lt_one.trans_le (pricePath_ge_one ha he (s.reduction r) r r i.rev))

theorem PricePathSolution.priceRegion_eq_body {a : ℕ → ℝ} {e : ℝ} {m : ℕ}
    (s : PricePathSolution a e m) (ha : StrictCalibratedSequence a) (he : 1 ≤ e)
    {r : ℕ} (hr : r ≤ m) : priceRegion r s.price = K (s.scaledReflectedEntries r) := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1.1, fun J => ?_⟩
    rw [s.tailSum_scaledReflectedEntries ha he (card_finset_fin_le J) hr]
    by_cases hJ : J.Nonempty
    · have htotal := hx.2 Finset.univ (hJ.mono (Finset.subset_univ J))
      rw [Finset.card_univ, Fintype.card_fin] at htotal
      exact le_min (hx.2 J hJ) ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        fun i _ _ => hx.1.1 i).trans htotal)
    · have hp : 0 ≤ s.price r := div_nonneg (s.reduction_mem r hr).1 (zero_le_one.trans he)
      rw [Finset.not_nonempty_iff_eq_empty.1 hJ, Finset.sum_empty, Finset.card_empty, s.price_zero]
      exact le_min le_rfl hp
  · intro hx
    have hc := (s.scaledReflectedEntries_mem_cube ha he r).2
    refine ⟨⟨hx.1, fun i => coordinate_le_cap_of_mem_K hx (fun j => (hc j).le) i⟩, fun J _ => ?_⟩
    exact (hx.2 J).trans ((s.tailSum_scaledReflectedEntries ha he (card_finset_fin_le J) hr).trans_le
      (min_le_left _ _))

theorem PricePathSolution.priceEquation {a : ℕ → ℝ} {m r : ℕ}
    (s : PricePathSolution a ((m : ℝ) + 1) m) (ha : StrictCalibratedSequence a)
    (hr₀ : 0 < r) (hr : r ≤ m) : PriceEquation m r s.price := by
  let e := (m : ℝ) + 1
  have he : 1 ≤ e := by
    dsimp only [e]
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  have he' : 0 < e := zero_lt_one.trans_le he
  have hV : V (reflectedList e (s.entries r)) = e ^ (r - 1) * (e - r) := by
    cases r with
    | zero => omega
    | succ n =>
      have h := reflected_volume_add_deficiency ha he (n := n) le_rfl (s.reduction_mem _ hr)
      rw [s.deficiency_eq_zero _ hr₀ hr, add_zero, Nat.cast_succ] at h
      simpa only [PricePathSolution.entries, Nat.succ_sub_one, Nat.cast_succ] using h
  unfold PriceEquation
  rw [s.priceRegion_eq_body ha he hr, PricePathSolution.scaledReflectedEntries,
    K_smul_eq _ (inv_pos.2 he'), volume_smul_coordinates (inv_nonneg.2 he'.le), ← V, hV]
  change e⁻¹ ^ r * (e ^ (r - 1) * (e - r)) = 1 - (r : ℝ) / e
  rw [show r = r - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel, inv_pow]
  field_simp

theorem PricePathSolution.priceRecursion {a : ℕ → ℝ} {m : ℕ}
    (s : PricePathSolution a ((m : ℝ) + 1) m) (ha : StrictCalibratedSequence a) :
    PriceRecursion m s.price := ⟨s.price_zero, fun _ hr₀ hr => s.priceEquation ha hr₀ hr⟩

theorem exists_priceRecursion (m : ℕ) : ∃ p : ℕ → ℝ, PriceRecursion m p := by
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  have he : 1 ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  obtain ⟨s⟩ := exists_pricePathSolution ha he (lt_add_one (m : ℝ))
  exact ⟨s.price, s.priceRecursion ha⟩

end

end SJA.Auction
