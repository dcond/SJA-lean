module

public import SJA.VertexCharges
import Mathlib.Tactic

@[expose] public section

open Finset Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SJA

noncomputable section

/-- The upper-limit assertion for charge maxima, in epsilon form. The
estimate holds for every family of charges with the fixed-list properties. -/
theorem limsup_max_charge_le_one {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Feasible a) (ha₀ : 0 < a 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ > 0, ∀ τ, 0 < τ → τ < τ₀ → ∀ C : LineCharges a τ, ∀ x ∈ K a, C.G x ≤ 1 + ε := by
  classical
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  have hcont : Continuous (fun t : ℝ => t ^ (n + 1) * (1 + δ)) :=
    (continuous_id.pow _).mul continuous_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, 1 < t ^ (n + 1) * (1 + δ) := by
    change (fun t : ℝ => t ^ (n + 1) * (1 + δ)) ⁻¹' Ioi (1 : ℝ) ∈ 𝓝 1
    apply hcont.continuousAt.preimage_mem_nhds
    apply Ioi_mem_nhds
    simpa using hδ
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := hnear.exists_Ioo_subset
  obtain ⟨θ, hθ, hθ₁⟩ := exists_between (max_lt_iff.2 ⟨(zero_lt_one : (0 : ℝ) < 1), hl⟩)
  have hθ₀ : 0 < θ := (le_max_left _ _).trans_lt hθ
  have hθlarge : 1 < θ ^ (n + 1) * (1 + δ) := hI ⟨(le_max_right _ _).trans_lt hθ, hθ₁.trans hu⟩
  let α := 1 - θ
  have hα₀ : 0 < α := sub_pos.2 hθ₁
  have hα₁ : α ≤ 1 := sub_le_self _ hθ₀.le
  let B := ((n + 1 : ℕ) : ℝ) / a 0
  have hB : 0 ≤ B := by positivity
  let d := δ * α ^ (n + 1)
  let τ₀ := d * θ / (B + 1)
  have hτ₀ : 0 < τ₀ := by positivity
  refine ⟨τ₀, hτ₀, fun τ hτ hτT C x hx => ?_⟩
  by_contra! hxlarge
  let E := τ * B / θ
  have hE₀ : 0 ≤ E := by positivity
  have hE : E < d := by
    apply (div_lt_iff₀ hθ₀).2
    calc
      τ * B ≤ τ * (B + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hτ.le
      _ < d * θ := (lt_div_iff₀ (by positivity)).1 hτT
  obtain ⟨z, hz, hzmax⟩ := (isCompact_K a).exists_isMaxOn ⟨x, hx⟩ C.continuousOn_G
  let M := C.G z
  have hM (v : Coordinates (n + 1)) (hv : v ∈ K a) : C.G v ≤ M := hzmax hv
  have hMlarge : 1 + ε < M := hxlarge.trans_le (hM x hx)
  obtain ⟨v, hv, _, hMv⟩ := exists_bodyVertex_ge_of_convexOn ha.1 hz C.continuousOn_G C.convexOn_G
  have hvM : C.G v = M := le_antisymm (hM _ (bodyVertices_subset_K ha.1 hv)) hMv
  let deficit (w : Coordinates (n + 1)) : ℝ := M - C.G w + E
  let good (s : ℕ) : Prop :=
    ∃ w ∈ bodyVertices a, (nonzeroCoordinates w).card = s ∧ deficit w < δ * α ^ s
  have hex : ∃ s, good s := by
    refine ⟨_, v, hv, rfl, ?_⟩
    have hs : (nonzeroCoordinates v).card ≤ n + 1 := card_finset_fin_le _
    change M - C.G v + E < δ * α ^ (nonzeroCoordinates v).card
    rw [hvM, sub_self, zero_add]
    exact hE.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα₀.le hα₁ hs) hδ.le)
  obtain ⟨w, hw, hs, hgood⟩ := Nat.find_spec hex
  rw [← hs] at hgood
  have hval : 1 + δ < C.G w := by
    have hle := hgood.trans_le (mul_le_of_le_one_right hδ.le (pow_le_one₀ hα₀.le hα₁))
    dsimp only [deficit] at hle
    dsimp only [δ] at hle ⊢
    linarith only [hMlarge, hle, hE₀]
  have hhigh := hθlarge.trans (mul_lt_mul_of_pos_left hval (pow_pos hθ₀ _))
  obtain ⟨w', hw', hlt, hdesc⟩ := exists_smaller_support_charge C ha ha₀ hτ hθ₀ hθ₁ hw hM hhigh
  have hEeq : θ * E = τ * B := by
    dsimp only [E]
    rw [mul_comm, div_mul_cancel₀ _ hθ₀.ne']
  have hrec : α * deficit w' ≤ deficit w := by
    change (1 - θ) * (M - C.G w') ≤ (M - C.G w) + τ * B at hdesc
    dsimp only [α, deficit]
    nlinarith only [hdesc, hEeq]
  have hp : δ * α ^ (nonzeroCoordinates w).card ≤ α * (δ * α ^ (nonzeroCoordinates w').card) := calc
    _ ≤ δ * α ^ ((nonzeroCoordinates w').card + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα₀.le hα₁ (Nat.succ_le_of_lt hlt)) hδ.le
    _ = _ := by rw [pow_succ]; ring
  have hg' : good (nonzeroCoordinates w').card :=
    ⟨w', hw', rfl, (mul_lt_mul_iff_of_pos_left hα₀).1 (hrec.trans_lt (hgood.trans_le hp))⟩
  have hmin := Nat.find_min' hex hg'
  exact hlt.not_ge (hs.trans_le hmin)

theorem volume_le_projections_of_subset {n : ℕ} {a : Coordinates (n + 1)} (ha : Feasible a)
    (ha₀ : 0 < a 0) (hcal : P a = V a) {E : Set (Coordinates (n + 1))}
    (hE : IsCompact E) (hEK : E ⊆ K a) :
    (volume E).toReal ≤ projectionSum E := by
  let R := K a \ E
  let W := (volume R).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hWdiff : W = V a - (volume E).toReal :=
    measureReal_sdiff hEK hE.measurableSet (volume_K_lt_top a).ne
  have hineq (ε : ℝ) (hε : 0 < ε) : V a - projectionSum E ≤ (1 + ε) * W := by
    obtain ⟨τ₀, hτ₀, ht⟩ := limsup_max_charge_le_one ha ha₀ hε
    obtain ⟨τ, hτ, hτ'⟩ := exists_between hτ₀
    obtain ⟨C⟩ := line_charges ha.1 ha₀ hτ
    have hR : MeasurableSet R := (isClosed_K a).measurableSet.diff hE.measurableSet
    calc
      V a - projectionSum E ≤ ∫ x in R, C.G x := by
        rw [← hcal]
        exact charge_complement_bound C hE hEK
      _ ≤ ∫ _ in R, (1 + ε) := setIntegral_mono_on
        ((C.continuousOn_G.integrableOn_compact (isCompact_K a)).mono_set sdiff_subset)
        (integrableOn_const ((measure_mono sdiff_subset).trans_lt (volume_K_lt_top a)).ne) hR
        (fun x hx => ht τ hτ hτ' C x hx.1)
      _ = (1 + ε) * W := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hfinal : V a - projectionSum E ≤ W := by
    by_contra! h
    let ε := (V a - projectionSum E - W) / (W + 1)
    have hε : 0 < ε := div_pos (sub_pos.2 h) (by linarith)
    have he : ε * (W + 1) = V a - projectionSum E - W :=
      div_mul_cancel₀ _ (by linarith)
    linarith only [hineq ε hε, hε, he]
  linarith only [hfinal, hWdiff]

end

end SJA
