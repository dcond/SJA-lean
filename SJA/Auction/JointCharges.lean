module

public import SJA.ChargeMaximum
import SJA.CapDirections
import SJA.Path
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace SJA.Auction

noncomputable section

theorem sorted_mix {n : ℕ} {a b : Coordinates n} (ha : Sorted a) (hb : Sorted b)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Sorted (u • a + v • b) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg hu (ha.1 i)) (mul_nonneg hv (hb.1 i))
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2 hij) hu)
      (mul_le_mul_of_nonneg_left (hb.2 hij) hv)

theorem mix_mem_K {n : ℕ} {a b x y : Coordinates n} (hx : x ∈ K a) (hy : y ∈ K b)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : u • x + v • y ∈ K (u • a + v • b) := by
  rw [mem_K_iff_subsetSumLinear] at hx hy ⊢
  refine ⟨fun i => add_nonneg (mul_nonneg hu (hx.1 i)) (mul_nonneg hv (hy.1 i)), fun I => ?_⟩
  rw [subsetCap_eq_tailSumLinear, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hxa := hx.2 I
  have hyb := hy.2 I
  rw [subsetCap_eq_tailSumLinear] at hxa hyb
  exact add_le_add (mul_le_mul_of_nonneg_left hxa hu) (mul_le_mul_of_nonneg_left hyb hv)

private theorem mix_first_pos {n : ℕ} {a b : Coordinates (n + 1)} {u v : ℝ}
    (ha : 0 < a 0) (hb : 0 < b 0) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    0 < (u • a + v • b) 0 := by
  change 0 < u * a 0 + v * b 0
  calc
    0 < min (a 0) (b 0) := lt_min ha hb
    _ = u * min (a 0) (b 0) + v * min (a 0) (b 0) := by rw [← add_mul, huv, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)

private theorem fibrePoint_mix {n : ℕ} (i : Fin (n + 1)) (y z : Coordinates n)
    (r s u v t : ℝ) :
    fibrePoint i (u • y + v • z) (t * (u * r + v * s)) =
      u • fibrePoint i y (t * r) + v • fibrePoint i z (t * s) := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp only [fibrePoint, Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro k
    simp only [fibrePoint, Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply]

private theorem linePrice_mix_le {n : ℕ} {a b : Coordinates (n + 1)} {τ u v E : ℝ}
    {A : LineCharges a τ} {B : LineCharges b τ} {C : LineCharges (u • a + v • b) τ}
    (ha : Sorted a) (hb : Sorted b) (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hτ : 0 < τ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hG : ∀ x ∈ K a, ∀ y ∈ K b, C.G (u • x + v • y) ≤ u * A.G x + v * B.G y + E)
    (i : Fin (n + 1)) {y z : Coordinates n} (hy : y ∈ dropCoordinate i '' K a)
    (hz : z ∈ dropCoordinate i '' K b) :
    linePrice (u • a + v • b) C.G τ i (u • y + v • z) ≤
      u * linePrice a A.G τ i y + v * linePrice b B.G τ i z + E := by
  let c := u • a + v • b
  let w := u • y + v • z
  obtain ⟨r, _, hr, he, _⟩ := exists_linePrice_minimizer ha ha₀ hτ A.continuousOn_G A.bounds hy
  obtain ⟨s, _, hs, hf, _⟩ := exists_linePrice_minimizer hb hb₀ hτ B.continuousOn_G B.bounds hz
  let q := u * r + v * s
  have hq₀ : 0 < q := by
    calc
      0 < min r s := lt_min hr.1 hs.1
      _ = u * min r s + v * min r s := by rw [← add_mul, huv, one_mul]
      _ ≤ q := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
  have hpoint : fibrePoint i w q ∈ K c := by
    have h := mix_mem_K (fibrePoint_mul_mem_K hy hr (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩))
      (fibrePoint_mul_mem_K hz hs (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)) hu hv
    rw [← fibrePoint_mix i y z r s u v 1, one_mul] at h
    exact h
  have hw : w ∈ dropCoordinate i '' K c := ⟨_, hpoint, dropCoordinate_fibrePoint i w q⟩
  have hq : q ∈ Ioc 0 (fibreLength c w) := ⟨hq₀, ((mem_K_insertNth_iff hw q).1 hpoint).2⟩
  obtain ⟨_, _, _, _, hm⟩ := exists_linePrice_minimizer (sorted_mix ha hb hu hv)
    (mix_first_pos ha₀ hb₀ hu hv huv) hτ C.continuousOn_G C.bounds hw
  refine (hm q hq).trans ?_
  rw [he, hf]
  have hrecip : τ / q ≤ u * (τ / r) + v * (τ / s) := by
    have hInv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (show r ∈ Ioi 0 from hr.1)
      (show s ∈ Ioi 0 from hs.1) hu hv huv
    change (u * r + v * s) ^ (-1 : ℤ) ≤ u * r ^ (-1 : ℤ) + v * s ^ (-1 : ℤ) at hInv
    simp only [zpow_neg, zpow_one] at hInv
    have h := mul_le_mul_of_nonneg_left hInv hτ.le
    simp only [q, div_eq_mul_inv]
    convert h using 1; ring
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hAy := (continuousOn_fibre_average A.continuousOn_G hy hr).intervalIntegrable_of_Icc
    (μ := volume) h0
  have hBz := (continuousOn_fibre_average B.continuousOn_G hz hs).intervalIntegrable_of_Icc
    (μ := volume) h0
  have hCw := (continuousOn_fibre_average C.continuousOn_G hw hq).intervalIntegrable_of_Icc
    (μ := volume) h0
  have hAB := (hAy.const_mul u).add (hBz.const_mul v)
  have hconst : IntervalIntegrable (fun _ : ℝ => E) volume 0 1 := intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on h0 hCw (hAB.add hconst) (fun t ht => by
    change C.G (fibrePoint i w (t * q)) ≤
      u * A.G (fibrePoint i y (t * r)) + v * B.G (fibrePoint i z (t * s)) + E
    dsimp only [w, q]
    rw [fibrePoint_mix]
    exact hG _ (fibrePoint_mul_mem_K hy hr ht) _ (fibrePoint_mul_mem_K hz hs ht))
  rw [intervalIntegral.integral_add hAB hconst,
    intervalIntegral.integral_add (hAy.const_mul u) (hBz.const_mul v),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  unfold lineCost
  linarith only [hrecip, hint]

/-- Joint convexity of the fixed-point profile in the list and the point. -/
theorem fixed_charge_mix_le {n : ℕ} {a b : Coordinates (n + 1)} {τ u v : ℝ}
    {A : LineCharges a τ} {B : LineCharges b τ} {C : LineCharges (u • a + v • b) τ}
    (ha : Sorted a) (hb : Sorted b) (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hτ : 0 < τ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : ∀ x ∈ K a, chargeStep a τ A.G x = A.G x)
    (hB : ∀ y ∈ K b, chargeStep b τ B.G y = B.G y)
    (hC : ∀ z ∈ K (u • a + v • b), chargeStep (u • a + v • b) τ C.G z = C.G z)
    {x y : Coordinates (n + 1)} (hx : x ∈ K a) (hy : y ∈ K b) :
    C.G (u • x + v • y) ≤ u * A.G x + v * B.G y := by
  let c := u • a + v • b
  let error (w : Coordinates (n + 1) × Coordinates (n + 1)) :=
    C.G (u • w.1 + v • w.2) - (u * A.G w.1 + v * B.G w.2)
  have herror : ContinuousOn error (K a ×ˢ K b) := by
    have hf : Continuous (fun w : Coordinates (n + 1) × Coordinates (n + 1) =>
        u • w.1 + v • w.2) := (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
    have hm : MapsTo (fun w => u • w.1 + v • w.2) (K a ×ˢ K b) (K c) :=
      fun _ hw => mix_mem_K hw.1 hw.2 hu hv
    have hfst : MapsTo Prod.fst (K a ×ˢ K b) (K a) := fun _ hw => hw.1
    have hsnd : MapsTo Prod.snd (K a ×ˢ K b) (K b) := fun _ hw => hw.2
    exact (C.continuousOn_G.comp hf.continuousOn hm).sub
      (((A.continuousOn_G.comp continuous_fst.continuousOn hfst).const_mul u).add
        ((B.continuousOn_G.comp continuous_snd.continuousOn hsnd).const_mul v))
  obtain ⟨w, hw, hmax⟩ := ((isCompact_K a).prod (isCompact_K b)).exists_isMaxOn
    ⟨(x, y), hx, hy⟩ herror
  let E := error w
  have hle (x' : Coordinates (n + 1)) (hx' : x' ∈ K a)
      (y' : Coordinates (n + 1)) (hy' : y' ∈ K b) :
      C.G (u • x' + v • y') ≤ u * A.G x' + v * B.G y' + E := by
    have h : C.G (u • x' + v • y') - (u * A.G x' + v * B.G y') ≤ E :=
      hmax (show (x', y') ∈ K a ×ˢ K b from ⟨hx', hy'⟩)
    linarith only [h]
  let z := u • w.1 + v • w.2
  have hz : z ∈ K c := mix_mem_K hw.1 hw.2 hu hv
  let Ta (i : Fin (n + 1)) := max (A.G w.1) (linePrice a A.G τ i (dropCoordinate i w.1))
  let Tb (i : Fin (n + 1)) := max (B.G w.2) (linePrice b B.G τ i (dropCoordinate i w.2))
  let Tc (i : Fin (n + 1)) := max (C.G z) (linePrice c C.G τ i (dropCoordinate i z))
  have hterm (i : Fin (n + 1)) : Tc i ≤ u * Ta i + v * Tb i + E := by
    apply max_le
    · exact (hle _ hw.1 _ hw.2).trans (add_le_add_left
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)) E)
    · have hl := linePrice_mix_le ha hb ha₀ hb₀ hτ hu hv huv hle i
        (mem_image_of_mem (dropCoordinate i) hw.1) (mem_image_of_mem (dropCoordinate i) hw.2)
      exact hl.trans (add_le_add_left
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hv)) E)
  let N : ℝ := (n + 1 : ℕ)
  have hden : 0 < N + τ := by positivity
  have hsA : (∑ i, Ta i) = A.G w.1 * (N + τ) := (div_eq_iff hden.ne').1 (hA _ hw.1)
  have hsB : (∑ i, Tb i) = B.G w.2 * (N + τ) := (div_eq_iff hden.ne').1 (hB _ hw.2)
  have hsC : (∑ i, Tc i) = C.G z * (N + τ) := (div_eq_iff hden.ne').1 (hC _ hz)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsA, hsB, hsC] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change C.G z * (N + τ) ≤ u * (A.G w.1 * (N + τ)) +
    v * (B.G w.2 * (N + τ)) + N * E at hs
  have hE : E * τ ≤ 0 := by
    change (C.G z - (u * A.G w.1 + v * B.G w.2)) * τ ≤ 0
    change C.G z * (N + τ) ≤ u * (A.G w.1 * (N + τ)) +
      v * (B.G w.2 * (N + τ)) + N * (C.G z - (u * A.G w.1 + v * B.G w.2)) at hs
    linarith only [hs]
  exact (hle x hx y hy).trans (add_le_of_nonpos_right (nonpos_of_mul_nonpos_left hE hτ))

/-- The maximum of the profile on its body (Lemma `lem:ch-max`). -/
def lineChargeMaximum {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ} (C : LineCharges a τ) : ℝ :=
  sSup (C.G '' K a)

theorem isGreatest_lineChargeMaximum {n : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (C : LineCharges a τ) (ha : Sorted a) : IsGreatest (C.G '' K a) (lineChargeMaximum C) := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_K a).exists_isMaxOn
    ⟨a, (mem_Perm_self ha).1⟩ C.continuousOn_G
  have h : IsGreatest (C.G '' K a) (C.G x) := by
    exact ⟨mem_image_of_mem _ hx, fun _ ⟨y, hy, h⟩ => h ▸ hmax hy⟩
  rw [lineChargeMaximum, h.csSup_eq]
  exact h

/-- The maximum is convex in the list since a maximizing vertex can be
split into the same vertices of the two lists being averaged. -/
theorem fixed_charge_maximum_mix_le {n : ℕ} {a b : Coordinates (n + 1)} {τ u v : ℝ}
    {A : LineCharges a τ} {B : LineCharges b τ} {C : LineCharges (u • a + v • b) τ}
    (ha : Sorted a) (hb : Sorted b) (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hτ : 0 < τ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hA : ∀ x ∈ K a, chargeStep a τ A.G x = A.G x)
    (hB : ∀ y ∈ K b, chargeStep b τ B.G y = B.G y)
    (hC : ∀ z ∈ K (u • a + v • b), chargeStep (u • a + v • b) τ C.G z = C.G z) :
    lineChargeMaximum C ≤ u * lineChargeMaximum A + v * lineChargeMaximum B := by
  let c := u • a + v • b
  have hc := sorted_mix ha hb hu hv
  obtain ⟨x, hx, heq⟩ := (isGreatest_lineChargeMaximum C hc).1
  obtain ⟨z, hz, _, hmax⟩ := exists_bodyVertex_ge_of_convexOn hc hx C.continuousOn_G C.convexOn_G
  obtain ⟨⟨k, σ⟩, rfl⟩ := hz
  let zA := truncateTail a k ∘ σ.symm
  let zB := truncateTail b k ∘ σ.symm
  have hzA : zA ∈ K a := bodyVertices_subset_K ha ⟨(k, σ), rfl⟩
  have hzB : zB ∈ K b := bodyVertices_subset_K hb ⟨(k, σ), rfl⟩
  have hs : truncateTail c k ∘ σ.symm = u • zA + v • zB := by
    funext i
    by_cases hi : k.val ≤ (σ.symm i).val <;> simp [truncateTail, zA, zB, c, hi]
  rw [← heq]
  calc
    C.G x ≤ C.G (u • zA + v • zB) := by rw [← hs]; exact hmax
    _ ≤ u * A.G zA + v * B.G zB :=
      fixed_charge_mix_le ha hb ha₀ hb₀ hτ hu hv huv hA hB hC hzA hzB
    _ ≤ u * lineChargeMaximum A + v * lineChargeMaximum B :=
      add_le_add (mul_le_mul_of_nonneg_left ((isGreatest_lineChargeMaximum A ha).2 (mem_image_of_mem _ hzA)) hu)
        (mul_le_mul_of_nonneg_left ((isGreatest_lineChargeMaximum B hb).2 (mem_image_of_mem _ hzB)) hv)

private theorem Feasible.takePrefix {n k : ℕ} {a : Coordinates n} (ha : SJA.Feasible a)
    (hk : k ≤ n) : SJA.Feasible (takePrefix a hk) := by
  refine ⟨sorted_takePrefix ha.1 hk, fun j hj hjk => ?_⟩
  rw [takePrefix_takePrefix]
  exact ha.2 j hj (hjk.trans hk)

private theorem projection_le_volume_mix {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : SJA.Feasible a) (hb : SJA.Feasible b) (ha₀ : 0 < a 0) (hb₀ : 0 < b 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    P (u • a + v • b) ≤ V (u • a + v • b) := by
  let c := u • a + v • b
  have hc := sorted_mix ha.1 hb.1 hu hv
  have hc₀ := mix_first_pos ha₀ hb₀ hu hv huv
  have hineq (ε : ℝ) (hε : 0 < ε) : P c ≤ (1 + ε) * V c := by
    obtain ⟨τa, hτa, hboundA⟩ := limsup_max_charge_le_one ha ha₀ hε
    obtain ⟨τb, hτb, hboundB⟩ := limsup_max_charge_le_one hb hb₀ hε
    obtain ⟨τ, hτ, hτmin⟩ := exists_between (lt_min hτa hτb)
    obtain ⟨A, hA⟩ := exists_fixed_line_charges ha.1 ha₀ hτ
    obtain ⟨B, hB⟩ := exists_fixed_line_charges hb.1 hb₀ hτ
    obtain ⟨C, hC⟩ := exists_fixed_line_charges hc hc₀ hτ
    have hbound (x : Coordinates (n + 1)) (hx : x ∈ K c) : C.G x ≤ 1 + ε := by
      obtain ⟨z, hz, _, hxz⟩ := exists_bodyVertex_ge_of_convexOn hc hx C.continuousOn_G C.convexOn_G
      obtain ⟨⟨k, e⟩, rfl⟩ := hz
      let zA := truncateTail a k ∘ e.symm
      let zB := truncateTail b k ∘ e.symm
      have hzA : zA ∈ K a := bodyVertices_subset_K ha.1 ⟨(k, e), rfl⟩
      have hzB : zB ∈ K b := bodyVertices_subset_K hb.1 ⟨(k, e), rfl⟩
      have he : truncateTail c k ∘ e.symm = u • zA + v • zB := by
        funext i
        by_cases hi : k.val ≤ (e.symm i).val <;> simp [truncateTail, zA, zB, c, hi]
      change C.G x ≤ C.G (truncateTail c k ∘ e.symm) at hxz
      rw [he] at hxz
      calc
        C.G x ≤ C.G (u • zA + v • zB) := hxz
        _ ≤ u * A.G zA + v * B.G zB := fixed_charge_mix_le ha.1 hb.1 ha₀ hb₀ hτ hu hv huv
          hA hB hC hzA hzB
        _ ≤ u * (1 + ε) + v * (1 + ε) := add_le_add
          (mul_le_mul_of_nonneg_left (hboundA τ hτ (hτmin.trans_le (min_le_left _ _)) A zA hzA) hu)
          (mul_le_mul_of_nonneg_left (hboundB τ hτ (hτmin.trans_le (min_le_right _ _)) B zB hzB) hv)
        _ = 1 + ε := by rw [← add_mul, huv, one_mul]
    calc
      P c = ∫ x in K c, C.G x := (charge_integral C).symm
      _ ≤ ∫ _ in K c, (1 + ε) := setIntegral_mono_on
        (C.continuousOn_G.integrableOn_compact (isCompact_K c))
        (integrableOn_const (volume_K_lt_top c).ne) (isClosed_K c).measurableSet hbound
      _ = (1 + ε) * V c := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  by_contra! h
  let ε := (P c - V c) / (V c + 1)
  have hV : 0 ≤ V c := ENNReal.toReal_nonneg
  have hε : 0 < ε := div_pos (sub_pos.2 h) (by linarith)
  have he : ε * (V c + 1) = P c - V c := div_mul_cancel₀ _ (by linarith)
  linarith only [hineq ε hε, hε, he]

/-- The positive-first-entry feasible lists form a convex set in each dimension. -/
theorem feasible_mix {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : SJA.Feasible a) (hb : SJA.Feasible b) (ha₀ : 0 < a 0) (hb₀ : 0 < b 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    SJA.Feasible (u • a + v • b) := by
  refine ⟨sorted_mix ha.1 hb.1 hu hv, fun k hk hkn => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    change P (u • takePrefix a hkn + v • takePrefix b hkn) ≤
      V (u • takePrefix a hkn + v • takePrefix b hkn)
    exact projection_le_volume_mix (Feasible.takePrefix ha hkn) (Feasible.takePrefix hb hkn) ha₀ hb₀ hu hv huv

end

end SJA.Auction
