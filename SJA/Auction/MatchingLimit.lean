module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SJA.Auction

/-- On a compact space of allowed pairs, an approximate marginal capacity
can be made exact. The unused capacity is carried as a second finite
measure so the constraints can be passed to the limit as equalities. -/
theorem exists_exact_marginals {Z X Y : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [T2Space Z]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y] [T2Space Y]
    {f : Z → X} {g : Z → Y} (hf : Continuous f) (hg : Continuous g)
    {A : Set Z} (hA : IsCompact A) {B : Set Y} (hB : IsCompact B)
    (μ : FiniteMeasure X) (ν : FiniteMeasure Y) (hν : (ν : Measure Y) Bᶜ = 0)
    (happrox : ∀ ε : ℝ≥0, 0 < ε → ∃ γ : FiniteMeasure Z,
      (γ : Measure Z) Aᶜ = 0 ∧ γ.map f = μ ∧ ((γ.map g : FiniteMeasure Y) : Measure Y) ≤ ((1 + ε) • ν : FiniteMeasure Y)) :
    ∃ γ : FiniteMeasure Z, (γ : Measure Z) Aᶜ = 0 ∧ γ.map f = μ ∧ ((γ.map g : FiniteMeasure Y) : Measure Y) ≤ (ν : Measure Y) := by
  let ε (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    change 1 / ((n : ℝ≥0) + 1) ≤ 1
    exact (div_le_one (by positivity)).2 (by simp)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    simpa only [ε, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose γ hsupport hfirst hsecond using fun n => happrox (ε n) (hε n)
  let δ (n : ℕ) : FiniteMeasure Y :=
    ⟨((1 + ε n) • ν : FiniteMeasure Y) - (γ n).map g, by infer_instance⟩
  have hadd (n : ℕ) : δ n + (γ n).map g = (1 + ε n) • ν := by
    apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
    intro s _
    rw [FiniteMeasure.toMeasure_add]
    change ((((1 + ε n) • ν : FiniteMeasure Y) : Measure Y) - ((γ n).map g : Measure Y) +
      ((γ n).map g : Measure Y)) s = _
    rw [Measure.sub_add_cancel_of_le (hsecond n)]
  let C := {γ : FiniteMeasure Z | γ.mass ≤ μ.mass ∧ γ Aᶜ = 0}
  let D := {δ : FiniteMeasure Y | δ.mass ≤ (2 : ℝ≥0) * ν.mass ∧ δ Bᶜ = 0}
  have hc : IsCompact C := isCompact_setOfPred_finiteMeasure_le_of_isCompact _ hA
  have hd : IsCompact D := isCompact_setOfPred_finiteMeasure_le_of_isCompact _ hB
  have hmem (n : ℕ) : (γ n, δ n) ∈ C ×ˢ D := by
    constructor
    · refine ⟨?_, (FiniteMeasure.null_iff_toMeasure_null _ _).2 (hsupport n)⟩
      change (γ n).mass ≤ μ.mass
      apply le_of_eq
      rw [← hfirst n]
      apply ENNReal.coe_injective
      simp [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map, Measure.map_apply hf.measurable]
    · refine ⟨?_, ?_⟩
      · change (δ n).mass ≤ 2 * ν.mass
        have h := congrArg FiniteMeasure.mass (hadd n)
        simp only [FiniteMeasure.mass, add_apply, smul_apply, smul_eq_mul] at h
        have h₂ : 1 + ε n ≤ 2 := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num]
          exact add_le_add_right (hε₁ n) 1
        calc
          (δ n).mass ≤ (δ n).mass + ((γ n).map g).mass := le_self_add
          _ = (1 + ε n) * ν.mass := h
          _ ≤ 2 * ν.mass := mul_le_mul_of_nonneg_right h₂ bot_le
      · have h := congrArg (fun η : FiniteMeasure Y => η Bᶜ) (hadd n)
        simp only [add_apply, smul_apply, smul_eq_mul,
          (FiniteMeasure.null_iff_toMeasure_null _ _).2 hν, mul_zero, add_eq_zero] at h
        exact h.1
  obtain ⟨⟨γ₀, δ₀⟩, hmem₀, hcluster⟩ := (hc.prod hd).exists_mapClusterPt
    (u := fun n => (γ n, δ n)) (f := atTop) (by
      rw [Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
      exact Eventually.of_forall hmem)
  obtain ⟨L, hL, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hcluster
  have hγ : Tendsto γ (L : Filter ℕ) (𝓝 γ₀) := continuous_fst.continuousAt.tendsto.comp hlim
  have hδ : Tendsto δ (L : Filter ℕ) (𝓝 δ₀) := continuous_snd.continuousAt.tendsto.comp hlim
  have hmapf := (FiniteMeasure.continuous_map hf).continuousAt.tendsto.comp hγ
  have hmapg := (FiniteMeasure.continuous_map hg).continuousAt.tendsto.comp hγ
  have hconst : Tendsto (fun _ : ℕ => μ) (L : Filter ℕ) (𝓝 μ) := tendsto_const_nhds
  have hγf : γ₀.map f = μ := tendsto_nhds_unique hmapf
    (hconst.congr fun n => (hfirst n).symm)
  have hscaled : Tendsto (fun n => (1 + ε n) • ν) (L : Filter ℕ) (𝓝 ν) := by
    have hc₁ : Tendsto (fun _ : ℕ => (1 : ℝ≥0)) (L : Filter ℕ) (𝓝 1) :=
      tendsto_const_nhds
    simpa only [add_zero, one_smul] using (hc₁.add (hεlim.mono_left hL)).smul
      (tendsto_const_nhds (x := ν))
  have hlimit := tendsto_nhds_unique (hδ.add hmapg) (hscaled.congr fun n => (hadd n).symm)
  refine ⟨γ₀, (FiniteMeasure.null_iff_toMeasure_null _ _).1 hmem₀.1.2, hγf, ?_⟩
  have hmeasure := congrArg (fun x : FiniteMeasure Y => (x : Measure Y)) hlimit
  rw [FiniteMeasure.toMeasure_add] at hmeasure
  rw [← hmeasure]
  exact Measure.le_add_left le_rfl

end SJA.Auction
