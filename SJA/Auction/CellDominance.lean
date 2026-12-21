module

public import SJA.Auction.CellMatching
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SJA.Auction

noncomputable section

/-- Normalize an active cell's plan to a coupling of the uniform buyer
and the buyer drawn by area on the upper faces. -/
theorem cell_stochastic_dominance {n : ℕ} {q : ℕ → ℝ} {J : Finset (Fin (n + 1))}
    {e : ℝ} (he : 0 < e) (hactive : volume (bundleCell q J) ≠ 0)
    {γ : Measure (Coordinates (n + 1) × Coordinates (n + 1))} [IsFiniteMeasure γ]
    (hsupp : γ (cellPairs q J)ᶜ = 0)
    (hf : γ.map Prod.fst = cellArea q J)
    (hs : γ.map Prod.snd = ENNReal.ofReal e • volume.restrict (bundleCell q J)) :
    ∃ ρ : Measure (Coordinates (n + 1) × Coordinates (n + 1)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = (cellArea q J univ)⁻¹ • cellArea q J ∧
      ρ.map Prod.snd = (volume (bundleCell q J))⁻¹ • volume.restrict (bundleCell q J) ∧
      ∀ᵐ xz ∂ρ, xz.2 ≤ xz.1 ∧ ∀ i ∉ J, xz.1 i = xz.2 i := by
  let A := bundleCell q J
  let v : ℝ≥0∞ := volume A
  let c := ENNReal.ofReal e
  let ρ := (γ univ)⁻¹ • γ
  have hs' := congrArg (fun μ : Measure (Coordinates (n + 1)) => μ univ) hs
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ] at hs'
  have hf' := congrArg (fun μ : Measure (Coordinates (n + 1)) => μ univ) hf
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hf'
  have hc₀ : c ≠ 0 := ENNReal.ofReal_pos.2 he |>.ne'
  have hm₀ : γ univ ≠ 0 := hs'.trans_ne (mul_ne_zero hc₀ hactive)
  refine ⟨ρ, ⟨?_⟩, ?_, ?_, ?_⟩
  · change ((γ univ)⁻¹ • γ) univ = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm₀ (measure_ne_top γ _)]
  · change (((γ univ)⁻¹ • γ).map Prod.fst) = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable, hf, hf']
  · change (((γ univ)⁻¹ • γ).map Prod.snd) = _
    rw [Measure.map_smul _ measurable_snd.aemeasurable, hs, smul_smul]
    change ((γ univ)⁻¹ * c) • volume.restrict A = v⁻¹ • volume.restrict A
    have heq : (γ univ)⁻¹ * c = v⁻¹ := by
      rw [hs', ENNReal.mul_inv (Or.inl hc₀) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc₀ ENNReal.ofReal_ne_top, mul_one]
    rw [heq]
  · apply Measure.ae_smul_measure _ _
    filter_upwards [mem_ae_iff.2 hsupp] with xz hxz
    obtain ⟨i, hi'⟩ := mem_iUnion.1 hxz
    obtain ⟨hi, z, hz, rfl⟩ := mem_iUnion.1 hi'
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · change z j ≤ Function.update z i 1 j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using hz.1.2 i
      · simp [Function.update_of_ne hji]
    · change Function.update z i 1 j = z j
      exact Function.update_of_ne (show j ≠ i from fun h => hj (h ▸ hi)) _ _

end

end SJA.Auction
