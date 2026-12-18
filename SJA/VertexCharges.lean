module

public import SJA.BlockSections
public import SJA.BodyVertices
public import SJA.ChargeIntegrals
public import SJA.VolumePolynomials
import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory Set
open scoped BigOperators Interval Pointwise

namespace SJA

noncomputable section

/-- Integrate the charges in the free coordinates of a section that is
itself a body. -/
theorem integral_free_charges {n k : ℕ} {a : Coordinates (n + 1)} {τ : ℝ}
    (C : LineCharges a τ) {I : Finset (Fin (n + 1))} (e : {i : Fin (n + 1) // i ∉ I} ≃ Fin k)
    (x : Coordinates I.card) (b : Coordinates k)
    (hmem : ∀ y, blockPoint I e x y ∈ K a ↔ y ∈ K b) :
    (∫ y in K b, ∑ j : Fin k, C.charge (e.symm j).val (blockPoint I e x y)) = P b := by
  cases k with
  | zero => simp [P]
  | succ k =>
    have hc (j : Fin (k + 1)) : ContinuousOn (fun y => C.charge (e.symm j).val (blockPoint I e x y)) (K b) :=
      (C.continuousOn_charge _).comp (continuous_blockPoint e continuous_const continuous_id).continuousOn
        (fun y hy => (hmem y).2 hy)
    rw [integral_finsetSum Finset.univ (fun j _ => (hc j).integrableOn_compact (isCompact_K b))]
    change (∑ j, ∫ y in K b, C.charge (e.symm j).val (blockPoint I e x y)) = ∑ j, (volume (dropCoordinate j '' K b)).toReal
    apply sum_congr rfl
    intro j _
    apply integral_eq_volume_projection_of_unit_fibres j (hc j)
    intro y hy
    let i := (e.symm j).val
    let z := dropCoordinate i (blockPoint I e x (fibrePoint j y 0))
    have hz : z ∈ dropCoordinate i '' K a := by
      refine mem_image_of_mem _ ((hmem _).2 ?_)
      change y ∈ sliceK b j 0
      exact dropCoordinate_image_K_eq_sliceK_zero b j ▸ hy
    have hI (t : ℝ) : t ∈ Icc 0 (fibreLength b y) ↔ t ∈ Icc 0 (fibreLength a z) := by
      rw [← mem_K_insertNth_iff hy, ← mem_K_insertNth_iff hz]
      change fibrePoint j y t ∈ K b ↔ fibrePoint i z t ∈ K a
      rw [← blockPoint_fibrePoint e x y j t, hmem]
    have h0 : 0 ≤ fibreLength b y := ((hI 0).2 ((mem_K_insertNth_iff hz 0).1
      (show z ∈ sliceK a i 0 from dropCoordinate_image_K_eq_sliceK_zero a i ▸ hz))).2
    have h1 : 0 ≤ fibreLength a z := ((hI 0).1 ((mem_K_insertNth_iff hy 0).1
      (show y ∈ sliceK b j 0 from dropCoordinate_image_K_eq_sliceK_zero b j ▸ hy))).2
    have he : fibreLength b y = fibreLength a z := le_antisymm
      ((hI _).1 ⟨h0, le_rfl⟩).2 ((hI _).2 ⟨h1, le_rfl⟩).2
    calc
      _ = ∫ t in 0..fibreLength b y, C.charge i (fibrePoint i z t) :=
        intervalIntegral.integral_congr fun t _ => congrArg (C.charge i) (blockPoint_fibrePoint e x y j t)
      _ = 1 := he ▸ C.fibre_integral i z hz

theorem partialSum_scale {n : ℕ} (a : Coordinates n) (c : ℝ) (k : ℕ) :
    partialSum (c • a) k = c * partialSum a k := by
  simp only [partialSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem smul_mem_K_smul_iff {n : ℕ} {a x : Coordinates n} {c : ℝ} (hc : 0 < c) :
    c • x ∈ K (c • a) ↔ x ∈ K a := by
  have he (I : Finset (Fin n)) :
      (∑ i ∈ I, (c • x) i) = c * ∑ i ∈ I, x i := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  change ( (∀ i, 0 ≤ c * x i) ∧
    ∀ I, (∑ i ∈ I, (c • x) i) ≤ partialSum (c • a) n - partialSum (c • a) (n - I.card)) ↔ _
  simp only [K, Set.mem_ofPred_eq, he, partialSum_scale, ← mul_sub, mul_nonneg_iff_of_pos_left hc,
    mul_le_mul_iff_of_pos_left hc]

theorem K_smul_eq {n : ℕ} (a : Coordinates n) {c : ℝ} (hc : 0 < c) :
    K (c • a) = c • K a := by
  ext x
  constructor
  · intro hx
    refine ⟨c⁻¹ • x, (smul_mem_K_smul_iff hc).1 ?_, ?_⟩
    · simpa [smul_smul, hc.ne'] using hx
    · simp [smul_smul, hc.ne']
  · rintro ⟨y, hy, rfl⟩
    exact (smul_mem_K_smul_iff hc).2 hy

theorem V_pos_of_uniform_lower_bound {n : ℕ} {a : Coordinates n} {r : ℝ}
    (hr : 0 < r) (ha : ∀ i, r ≤ a i) : 0 < V a := by
  let B := Icc (0 : Coordinates n) (fun _ => r)
  have hB : B ⊆ K a := by
    intro x hx
    refine ⟨hx.1, fun I => ?_⟩
    let q := I.card
    have hqn : q ≤ n := card_finset_fin_le I
    have hsum := sum_block_eq_partialSum_sub (b := n - q) (k := q) a (by omega)
    have hsum' := hsum.trans (congrArg (fun k => partialSum a k - partialSum a (n - q)) (Nat.sub_add_cancel hqn))
    calc
      (∑ i ∈ I, x i) ≤ ∑ _ ∈ I, r := sum_le_sum fun i _ => hx.2 i
      _ = ∑ _ : Fin q, r := by simp [q]
      _ ≤ _ := by rw [← hsum']; exact sum_le_sum fun i _ => ha _
  have hV : (volume B).toReal = r ^ n := by
    change (volume (Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => r))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hr.le)]
    simp
  exact (hV.symm ▸ pow_pos hr n).trans_le (measureReal_mono hB (volume_K_lt_top a).ne)

/-- Feasibility means that every positive-dimensional prefix has
nonnegative deficiency. -/
def Feasible {n : ℕ} (a : Coordinates n) : Prop :=
  Sorted a ∧ ∀ k : ℕ, 0 < k → ∀ hk : k ≤ n, P (takePrefix a hk) ≤ V (takePrefix a hk)

theorem Calibrated.feasible {n : ℕ} {a : Coordinates n} (ha : Calibrated a) : Feasible a := by
  refine ⟨ha.1, fun k hk hkn => ?_⟩
  exact sub_nonneg.1 (le_of_eq (ha.2 k hk hkn).symm)

theorem Feasible.prefix_projection_le_volume {n k : ℕ} {a : Coordinates n} (ha : Feasible a) (hk : k ≤ n) :
    P (takePrefix a hk) ≤ V (takePrefix a hk) := by
  cases k with
  | zero => exact ENNReal.toReal_nonneg
  | succ k => exact ha.2 _ (Nat.succ_pos _) hk

private theorem vertex_above_zero_free {n : ℕ} {w : Coordinates n} (I : Finset (Fin n))
    (hw : nonzeroCoordinates w ⊆ I) :
    blockPoint I (complementIndexEquiv I) (faceCoordinates I w).1 0 = w := by
  funext i
  by_cases hi : i ∈ I
  · rw [blockPoint_apply_mem hi]
    change w (((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩))).val = w i
    rw [OrderIso.apply_symm_apply]
  · rw [blockPoint_apply_notMem hi]
    change 0 = w i
    symm
    by_contra h
    exact hi (hw (mem_nonzeroCoordinates.2 h))

/-- If a vertex's charge remains above one after shrinking all free
coordinates, some fibre in a fixed direction has positive charge there. -/
theorem exists_positive_charge_on_shrunk_vertex_section {n : ℕ} {a w : Coordinates (n + 1)} {τ θ : ℝ}
    (C : LineCharges a τ) (ha : Feasible a) (ha₀ : 0 < a 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hw : w ∈ bodyVertices a)
    (hhigh : 1 < θ ^ (n + 1) * C.G w) :
    let I := nonzeroCoordinates w
    let b := takePrefix a (Nat.sub_le (n + 1) I.card)
    let F := blockPoint I (complementIndexEquiv I) (faceCoordinates I w).1
    ∃ y ∈ K b, ∃ i ∈ I, 0 < C.charge i (F (θ • y)) := by
  let I := nonzeroCoordinates w
  let b := takePrefix a (Nat.sub_le (n + 1) I.card)
  let e := complementIndexEquiv I
  let F := blockPoint I e (faceCoordinates I w).1
  let T (y : Coordinates (n + 1 - I.card)) := ∑ j, C.charge (e.symm j).val (F y)
  change ∃ y ∈ K b, ∃ i ∈ I, 0 < C.charge i (F (θ • y))
  have ha' : ∀ i, 0 < a i := fun i => ha₀.trans_le (ha.1.2 (Fin.zero_le i))
  have hb : Sorted b := ⟨fun i => ha.1.1 _, fun _ _ hij => ha.1.2 hij⟩
  have hVb : 0 < V b := V_pos_of_uniform_lower_bound ha₀ (fun i => ha.1.2 (Fin.zero_le _))
  have hF (y : Coordinates (n + 1 - I.card)) : F y ∈ K a ↔ y ∈ K b := by
    have hv := vertex_section (x := F y) ha.1 ha' hw
      (by change (faceCoordinates I (F y)).1 = _; rw [faceCoordinates_blockPoint])
    simpa only [F, e, I, b, faceCoordinates_blockPoint] using hv
  have hF0 : F 0 = w := vertex_above_zero_free I Finset.Subset.rfl
  have hW (y : Coordinates (n + 1 - I.card)) (hy : y ∈ K b) : C.G w ≤ C.G (F y) := by
    have hle : F 0 ≤ F y := monotone_blockPoint e _ hy.1
    rw [hF0] at hle
    exact C.monotoneOn_G (bodyVertices_subset_K ha.1 hw) ((hF y).2 hy) hle
  have hsub : K (θ • b) ⊆ K b := by
    rw [K_smul_eq b hθ₀]
    rintro _ ⟨y, hy, rfl⟩
    exact mem_K_of_coordinate_le hy (fun i => mul_nonneg hθ₀.le (hy.1 i))
      (fun i => mul_le_of_le_one_left (hy.1 i) hθ₁)
  by_contra! h
  have hpoint (y : Coordinates (n + 1 - I.card)) (hy : y ∈ K (θ • b)) : C.G w ≤ T y := by
    have hyb := hsub hy
    have hnil : ∀ i ∈ I, C.charge i (F y) ≤ 0 := by
      rw [K_smul_eq b hθ₀] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact h z hz
    have hsum : C.G (F y) = T y + ∑ i ∈ I, C.charge i (F y) := by
      dsimp only [T]
      rw [sum_free_indices e (fun i => C.charge i (F y)), sum_compl_add_sum]
      exact (C.charge_sum _ ((hF y).2 hyb)).symm
    exact (hW y hyb).trans (by rw [hsum]; exact add_le_of_nonpos_right (sum_nonpos hnil))
  have hc : ContinuousOn T (K b) := by
    apply continuousOn_finsetSum
    intro j _
    exact (C.continuousOn_charge _).comp (continuous_blockPoint e continuous_const continuous_id).continuousOn
      (fun y hy => (hF y).2 hy)
  have ht : IntegrableOn T (K b) volume := hc.integrableOn_compact (isCompact_K b)
  have hT : ∫ y in K b, T y = P b := integral_free_charges C e _ b hF
  have hineq : V (θ • b) * C.G w ≤ V b := calc
    V (θ • b) * C.G w = ∫ _ in K (θ • b), C.G w := by
      simp only [setIntegral_const, V, smul_eq_mul, Measure.real]
    _ ≤ ∫ y in K (θ • b), T y := setIntegral_mono_on
      (integrableOn_const (volume_K_lt_top _).ne) (ht.mono_set hsub)
      (isClosed_K _).measurableSet hpoint
    _ ≤ ∫ y in K b, T y := by
      refine setIntegral_mono_set ht ?_ (Filter.Eventually.of_forall hsub)
      apply (ae_restrict_iff' (isClosed_K b).measurableSet).2
      exact Filter.Eventually.of_forall fun y hy => sum_nonneg fun j _ =>
        C.charge_nonneg _ _ ((hF y).2 hy)
    _ = P b := hT
    _ ≤ V b := ha.prefix_projection_le_volume (Nat.sub_le ..)
  rw [V_smul hθ₀.le hb, mul_comm _ (V b), mul_assoc] at hineq
  have hpow : θ ^ (n + 1) ≤ θ ^ (n + 1 - I.card) :=
    pow_le_pow_of_le_one hθ₀.le hθ₁ (Nat.sub_le ..)
  have hG₀ : 0 ≤ C.G w := (C.bounds _ (bodyVertices_subset_K ha.1 hw)).1
  have hh : 1 < θ ^ (n + 1 - I.card) * C.G w :=
    hhigh.trans_le (mul_le_mul_of_nonneg_right hpow hG₀)
  exact (mul_lt_mul_of_pos_left hh hVb).not_ge (by simpa only [mul_one] using hineq)

private theorem update_zero_mem_K {n : ℕ} {a x : Coordinates n} (hx : x ∈ K a) (i : Fin n) :
    Function.update x i 0 ∈ K a := by
  refine mem_K_of_coordinate_le hx (fun j => ?_) (fun j => ?_)
  · change 0 ≤ Function.update x i 0 j
    by_cases h : j = i
    · subst j
      simp
    · simpa only [Function.update_of_ne h] using hx.1 j
  · by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hx.1 i
    · simp only [Function.update_of_ne h, le_refl]

/-- The bound lost upon removing one occupied coordinate of a sufficiently
large vertex charge. -/
theorem exists_smaller_support_charge {n : ℕ} {a w : Coordinates (n + 1)} {τ θ M : ℝ}
    (C : LineCharges a τ) (ha : Feasible a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hw : w ∈ bodyVertices a)
    (hM : ∀ x ∈ K a, C.G x ≤ M) (hhigh : 1 < θ ^ (n + 1) * C.G w) :
    ∃ w' ∈ bodyVertices a, (nonzeroCoordinates w').card < (nonzeroCoordinates w).card ∧
      (1 - θ) * (M - C.G w') ≤ (M - C.G w) + τ * ((n + 1 : ℕ) / a 0) := by
  let I := nonzeroCoordinates w
  let F := blockPoint I (complementIndexEquiv I) (faceCoordinates I w).1
  let b := takePrefix a (Nat.sub_le (n + 1) I.card)
  obtain ⟨y, hy, i, hi, hcharge⟩ := exists_positive_charge_on_shrunk_vertex_section C ha ha₀ hθ₀ hθ₁.le hw hhigh
  have ha' : ∀ i, 0 < a i := fun i => ha₀.trans_le (ha.1.2 (Fin.zero_le i))
  have hF (z : Coordinates (n + 1 - I.card)) : F z ∈ K a ↔ z ∈ K b := by
    have hv := vertex_section (x := F z) ha.1 ha' hw
      (by change (faceCoordinates I (F z)).1 = _; rw [faceCoordinates_blockPoint])
    simpa only [F, I, b, faceCoordinates_blockPoint] using hv
  have hF0 : F 0 = w := vertex_above_zero_free I Finset.Subset.rfl
  have hθy : θ • y ∈ K b :=
    mem_K_of_coordinate_le hy (fun j => mul_nonneg hθ₀.le (hy.1 j))
      (fun j => mul_le_of_le_one_left (hy.1 j) hθ₁.le)
  have hyK := (hF _).2 hy
  have hθyK := (hF _).2 hθy
  have hwK := bodyVertices_subset_K ha.1 hw
  let z₀ := Function.update w i 0
  let z₁ := Function.update (F y) i 0
  let zθ := Function.update (F (θ • y)) i 0
  have hz₀ : z₀ ∈ K a := update_zero_mem_K hwK i
  have hz₁ : z₁ ∈ K a := update_zero_mem_K hyK i
  have hzθ : zθ ∈ K a := update_zero_mem_K hθyK i
  have hdrop : dropCoordinate i (F (θ • y)) = dropCoordinate i zθ := by
    dsimp only [zθ]
    rw [update_eq_fibrePoint, dropCoordinate_fibrePoint]
  have hGmono : C.G w ≤ C.G (F (θ • y)) := by
    have hle : F 0 ≤ F (θ • y) := monotone_blockPoint _ _ hθy.1
    rw [hF0] at hle
    exact C.monotoneOn_G hwK hθyK hle
  have hceil : C.G w / (1 + τ) ≤ C.G zθ :=
    (div_le_div_of_nonneg_right hGmono (by positivity)).trans (C.ceiling i _ hθyK _ hzθ hdrop hcharge)
  have hB := C.bounds w hwK
  have hfrac : C.G w / (1 + τ) ≤ C.G w := div_le_self hB.1 (by linarith)
  have hdiff : C.G w - C.G w / (1 + τ) = τ * (C.G w / (1 + τ)) := by
    field_simp
    ring
  have hlow : C.G w - τ * ((n + 1 : ℕ) / a 0) ≤ C.G zθ := by
    have hmul := mul_le_mul_of_nonneg_left (hfrac.trans hB.2) hτ.le
    linarith only [hdiff, hmul, hceil]
  have hFcomb : F (θ • y) = (1 - θ) • w + θ • F y := by
    have h := blockPoint_convexCombination (complementIndexEquiv I) (faceCoordinates I w).1
      0 y (show (1 - θ) + θ = 1 by ring)
    change F ((1 - θ) • 0 + θ • y) = (1 - θ) • F 0 + θ • F y at h
    simpa only [smul_zero, zero_add, hF0] using h
  have hcomb : zθ = (1 - θ) • z₀ + θ • z₁ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [zθ, z₀, z₁]
    · simp only [zθ, z₀, z₁, Function.update_of_ne hj, hFcomb, Pi.add_apply, Pi.smul_apply]
  have hupper : C.G zθ ≤ (1 - θ) * C.G z₀ + θ * C.G z₁ := by
    rw [hcomb]
    exact C.convexOn_G.2 hz₀ hz₁ (sub_nonneg.2 hθ₁.le) hθ₀.le (by ring)
  obtain ⟨w', hw', hsub, hww⟩ := exists_bodyVertex_ge_of_convexOn ha.1 hz₀ C.continuousOn_G C.convexOn_G
  have hss : nonzeroCoordinates z₀ ⊂ I := by
    have he : nonzeroCoordinates z₀ = I.erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [z₀]
      · simp [z₀, I, hj]
    rw [he]
    exact erase_ssubset hi
  have hcard : (nonzeroCoordinates w').card < I.card :=
    (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card hss)
  refine ⟨w', hw', hcard, ?_⟩
  have hh := hlow.trans (hupper.trans (add_le_add
    (mul_le_mul_of_nonneg_left hww (sub_nonneg.2 hθ₁.le))
    (mul_le_mul_of_nonneg_left (hM _ hz₁) hθ₀.le)))
  linarith only [hh]

end

end SJA
