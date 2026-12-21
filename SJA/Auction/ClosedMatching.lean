module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

namespace SJA.Auction

noncomputable section

section

variable {X Y Z : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : C(Z, X)} {g : C(Z, Y)}

/-- Comparison of integrals of continuous functions from the Hall inequalities
on their closed superlevel sets. -/
private theorem integral_le_of_hall (hmass : μ univ = ν univ)
    (hall : ∀ K : Set X, IsCompact K → μ K ≤ ν (g '' (f ⁻¹' K)))
    (u : C(X, ℝ)) (v : C(Y, ℝ))
    (h : ∀ z, u (f z) ≤ v (g z)) : (∫ x, u x ∂μ) ≤ ∫ y, v y ∂ν := by
  let c := ‖u‖ + ‖v‖
  let U := fun x => u x + c
  let V := fun y => v y + c
  have hu : Integrable (⇑u) μ := u.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (⇑v) ν := v.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hU : Integrable U μ := hu.add (integrable_const c)
  have hV : Integrable V ν := hv.add (integrable_const c)
  have hU₀ : 0 ≤ᵐ[μ] U := Eventually.of_forall fun x => by
    dsimp [U, c]
    linarith [u.neg_norm_le_apply x, norm_nonneg v]
  have hV₀ : 0 ≤ᵐ[ν] V := Eventually.of_forall fun y => by
    dsimp [V, c]
    linarith [v.neg_norm_le_apply y, norm_nonneg u]
  have hlevel (t : ℝ) : μ {x | t ≤ U x} ≤ ν {y | t ≤ V y} := by
    have hc : Continuous U := u.continuous.add continuous_const
    have hK : IsCompact {x | t ≤ U x} := (isClosed_le continuous_const hc).isCompact
    refine (hall _ hK).trans (measure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (show t ≤ U (f z) from hz).trans (add_le_add_left (h z) c)
  have hUV : (∫ x, U x ∂μ) ≤ ∫ y, V y ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hU₀ hU.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hV₀ hV.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_le μ hU₀ hU.aemeasurable,
      lintegral_eq_lintegral_meas_le ν hV₀ hV.aemeasurable]
    exact ENNReal.toReal_mono
      (by rw [← lintegral_eq_lintegral_meas_le ν hV₀ hV.aemeasurable]
          exact hV.lintegral_lt_top.ne)
      (lintegral_mono hlevel)
  change (∫ x, u x + c ∂μ) ≤ ∫ y, v y + c ∂ν at hUV
  rw [integral_add hu (integrable_const c), integral_add hv (integrable_const c),
    integral_const, integral_const, measureReal_def, measureReal_def, hmass] at hUV
  exact le_of_add_le_add_right hUV

variable [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The compact form of the measure version of Hall's theorem. The space
`Z` is the space of allowed pairs, with its two coordinate maps `f` and `g`. -/
theorem exists_matching_of_hall (hmass : μ univ = ν univ)
    (hall : ∀ K : Set X, IsCompact K → μ K ≤ ν (g '' (f ⁻¹' K))) :
    ∃ ρ : Measure Z, ρ.map f = μ ∧ ρ.map g = ν := by
  let P := C(X, ℝ) × C(Y, ℝ)
  let T : P →ₗ[ℝ] C(Z, ℝ) :=
    { toFun p := p.1.comp f + p.2.comp g
      map_add' p q := by ext z; simp [P]; ring
      map_smul' a p := by ext z; simp [P] }
  have integrable_X (u : C(X, ℝ)) : Integrable (⇑u) μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have integrable_Y (v : C(Y, ℝ)) : Integrable (⇑v) ν :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let I : P →ₗ[ℝ] ℝ :=
    { toFun p := (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν
      map_add' p q := by
        change (∫ x, p.1 x + q.1 x ∂μ) + (∫ y, p.2 y + q.2 y ∂ν) = _
        rw [integral_add (integrable_X _) (integrable_X _),
          integral_add (integrable_Y _) (integrable_Y _)]
        change _ = ((∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν) +
          ((∫ x, q.1 x ∂μ) + ∫ y, q.2 y ∂ν)
        ring
      map_smul' a p := by
        change (∫ x, a • p.1 x ∂μ) + (∫ y, a • p.2 y ∂ν) =
          a • ((∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν)
        rw [integral_smul, integral_smul, smul_add] }
  have hpos (p : P) (hp : 0 ≤ T p) : 0 ≤ I p := by
    have hcomp := integral_le_of_hall hmass hall (-p.1) p.2 fun z => by
      have h : 0 ≤ p.1 (f z) + p.2 (g z) := hp z
      change -p.1 (f z) ≤ p.2 (g z)
      linarith
    change (∫ x, -p.1 x ∂μ) ≤ ∫ y, p.2 y ∂ν at hcomp
    rw [integral_neg] at hcomp
    change 0 ≤ (∫ x, p.1 x ∂μ) + ∫ y, p.2 y ∂ν
    linarith
  have hker : LinearMap.ker T.rangeRestrict ≤ LinearMap.ker I := by
    intro p hp
    have hzero : T p = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.1 hp)
    have h₁ := hpos p (by simp [hzero])
    have h₂ := hpos (-p) (by simp [hzero])
    rw [map_neg] at h₂
    exact LinearMap.mem_ker.2 (by linarith)
  have hTsurj : Function.Surjective T.rangeRestrict := by
    rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩
  let L : Module.Dual ℝ (LinearMap.range T) :=
    (T.rangeRestrict.liftOfSurjective hTsurj) ⟨I, hker⟩
  have hL (p : P) : L (T.rangeRestrict p) = I p :=
    LinearMap.equivOfSurjective_apply _ _
  have hLpos (w : LinearMap.range T) (hw : 0 ≤ w.val) : 0 ≤ L w := by
    obtain ⟨p, rfl⟩ := hTsurj w
    rw [hL]
    exact hpos p hw
  let constant (a : ℝ) : LinearMap.range T :=
    T.rangeRestrict (ContinuousMap.const X a, 0)
  have hconst (a : ℝ) : (constant a).val = ContinuousMap.const Z a := by
    ext z
    change a + (0 : ℝ) = a
    exact add_zero a
  let mass : ℝ≥0 := (μ univ).toNNReal
  have hmass' : (mass : ℝ) = μ.real univ := rfl
  have hLc (a : ℝ) : L (constant a) = (mass : ℝ) * a := by
    change L (T.rangeRestrict (ContinuousMap.const X a, 0)) = _
    rw [hL]
    change (∫ _ : X, a ∂μ) + (∫ _ : Y, (0 : ℝ) ∂ν) = _
    rw [integral_const, integral_zero, add_zero, hmass', smul_eq_mul]
  have hbound (w : LinearMap.range T) : L w ≤ (mass : ℝ) * ‖w.val‖ := by
    have hw : 0 ≤ (constant ‖w.val‖ - w).val := by
      intro z
      change 0 ≤ ((constant ‖w.val‖).val - w.val) z
      rw [hconst]
      exact sub_nonneg.2 (w.val.apply_le_norm z)
    have hlim := hLpos _ hw
    rw [map_sub, hLc] at hlim
    exact sub_nonneg.1 hlim
  obtain ⟨E, hE, hEnorm⟩ := Module.Dual.exists_extension_of_le_seminorm_real
    (LinearMap.range T) L (p := mass • normSeminorm ℝ C(Z, ℝ)) hbound
  have hEpos (w : C(Z, ℝ)) (hw : 0 ≤ w) : 0 ≤ E w := by
    have hnorm : ‖(constant ‖w‖).val - w‖ ≤ ‖w‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro z
      rw [hconst]
      change ‖‖w‖ - w z‖ ≤ ‖w‖
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (w.apply_le_norm z))]
      exact sub_le_self _ (hw z)
    have hle := (le_abs_self _).trans (hEnorm ((constant ‖w‖).val - w))
    change _ ≤ (mass : ℝ) * ‖(constant ‖w‖).val - w‖ at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_left hnorm mass.coe_nonneg)
    rw [map_sub, hE, hLc] at hle'
    linarith
  let Λ : C_c(Z, ℝ) →ₚ[ℝ] ℝ :=
    { toFun w := E w.toContinuousMap
      map_add' w w' := E.map_add _ _
      map_smul' a w := E.map_smul a _
      monotone' w w' hww' := by
        have hn : 0 ≤ w'.toContinuousMap - w.toContinuousMap :=
          fun z => sub_nonneg.2 (hww' z)
        simpa [map_sub, sub_nonneg] using hEpos _ hn }
  let ρ := RealRMK.rieszMeasure Λ
  have hρ : IsFiniteMeasure ρ := by dsimp [ρ]; infer_instance
  have hρT (p : P) : (∫ z, T p z ∂ρ) = I p := by
    let w : C_c(Z, ℝ) := ⟨T p, HasCompactSupport.of_compactSpace _⟩
    rw [show (fun z => T p z) = w from rfl, RealRMK.integral_rieszMeasure]
    change E (T.rangeRestrict p).val = I p
    rw [hE, hL]
  refine ⟨ρ, ?_, ?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro u
    rw [integral_map f.continuous.measurable.aemeasurable u.continuous.measurable.aestronglyMeasurable]
    simpa [T, I] using hρT (u.toContinuousMap, 0)
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro v
    rw [integral_map g.continuous.measurable.aemeasurable v.continuous.measurable.aestronglyMeasurable]
    simpa [T, I] using hρT (0, v.toContinuousMap)

omit [CompactSpace X] [CompactSpace Y] [IsFiniteMeasure μ] [IsFiniteMeasure ν] [T2Space Z] in
/-- Necessity of Hall's inequalities, together with the mass balance. -/
theorem matching_mass_and_hall {ρ : Measure Z} (hf : ρ.map f = μ) (hg : ρ.map g = ν) :
    μ univ = ν univ ∧ ∀ K : Set X, IsCompact K → μ K ≤ ν (g '' (f ⁻¹' K)) := by
  have hm₁ := f.continuous.measurable
  have hm₂ := g.continuous.measurable
  refine ⟨?_, fun K hK => ?_⟩
  · rw [← hf, ← hg, Measure.map_apply hm₁ MeasurableSet.univ,
      Measure.map_apply hm₂ MeasurableSet.univ, preimage_univ, preimage_univ]
  · have hN : IsCompact (g '' (f ⁻¹' K)) :=
      (hK.isClosed.preimage f.continuous).isCompact.image g.continuous
    rw [← hf, ← hg, Measure.map_apply hm₁ hK.measurableSet,
      Measure.map_apply hm₂ hN.measurableSet]
    exact measure_mono fun z hz => mem_image_of_mem g hz

end

section

variable {X Y Z : Type*}
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : C(Z, X)} {g : C(Z, Y)}

/-- The same criterion when the two marginals are written on ambient
spaces. The measures are carried by the compact images of the two maps. -/
theorem exists_matching_of_hall_on (hμ : μ (range f)ᶜ = 0) (hν : ν (range g)ᶜ = 0)
    (hmass : μ univ = ν univ)
    (hall : ∀ K : Set X, IsCompact K → μ K ≤ ν (g '' (f ⁻¹' K))) :
    ∃ ρ : Measure Z, ρ.map f = μ ∧ ρ.map g = ν := by
  let S := range f
  let T := range g
  have hS : IsCompact S := isCompact_range f.continuous
  have hT : IsCompact T := isCompact_range g.continuous
  let : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let μ' : Measure S := μ.comap Subtype.val
  let ν' : Measure T := ν.comap Subtype.val
  let f' : C(Z, S) := ⟨fun z => ⟨f z, mem_range_self z⟩,
    f.continuous.subtype_mk fun z => mem_range_self z⟩
  let g' : C(Z, T) := ⟨fun z => ⟨g z, mem_range_self z⟩,
    g.continuous.subtype_mk fun z => mem_range_self z⟩
  have eS := MeasurableEmbedding.subtypeVal hS.measurableSet
  have eT := MeasurableEmbedding.subtypeVal hT.measurableSet
  have hmapS : μ'.map Subtype.val = μ := by
    change (μ.comap Subtype.val).map (Subtype.val : S → X) = μ
    rw [eS.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)
  have hmapT : ν'.map Subtype.val = ν := by
    change (ν.comap Subtype.val).map (Subtype.val : T → Y) = ν
    rw [eT.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hν)
  have hmassS := congrArg (fun ρ : Measure X => ρ univ) hmapS
  have hmassT := congrArg (fun ρ : Measure Y => ρ univ) hmapT
  rw [Measure.map_apply eS.measurable MeasurableSet.univ, preimage_univ] at hmassS
  rw [Measure.map_apply eT.measurable MeasurableSet.univ, preimage_univ] at hmassT
  have hmass' : μ' univ = ν' univ := hmassS.trans (hmass.trans hmassT.symm)
  have hall' (K : Set S) (hK : IsCompact K) : μ' K ≤ ν' (g' '' (f' ⁻¹' K)) := by
    have hKS : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
    have hneigh : Subtype.val '' (g' '' (f' ⁻¹' K)) = g '' (f ⁻¹' (Subtype.val '' K)) := by
      rw [image_image]
      congr 1
      ext z
      change f' z ∈ K ↔ f z ∈ Subtype.val '' K
      exact ⟨fun hz => ⟨f' z, hz, rfl⟩, fun ⟨y, hy, he⟩ => (Subtype.ext he : y = f' z) ▸ hy⟩
    simpa only [μ', ν', eS.comap_apply, eT.comap_apply, hneigh] using hall _ hKS
  obtain ⟨ρ, hf, hg⟩ := exists_matching_of_hall hmass' hall'
  exact ⟨ρ,
    (Measure.map_map eS.measurable f'.continuous.measurable).symm.trans (by rw [hf, hmapS]),
    (Measure.map_map eT.measurable g'.continuous.measurable).symm.trans (by rw [hg, hmapT])⟩


end

end

end SJA.Auction
