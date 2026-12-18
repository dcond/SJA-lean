module

public import SJA.VolumePolynomials
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Function Topology

namespace SJA

noncomputable section

theorem continuous_partialSum {n : ℕ} (j : ℕ) : Continuous (fun a : Coordinates n => partialSum a j) := by
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.val < j
  · have h : Continuous (fun a : Coordinates n => a i) := continuous_apply i
    simpa only [ite_eq_left hi] using h
  · simpa only [ite_eq_right hi] using (continuous_const : Continuous (fun _ : Coordinates n => (0 : ℝ)))

theorem continuous_subsetCap {n : ℕ} (I : Finset (Fin n)) :
    Continuous (fun a : Coordinates n => subsetCap a I) :=
  (continuous_partialSum n).sub (continuous_partialSum (n - I.card))

theorem mem_K_iff_subsetSumLinear {n : ℕ} {a x : Coordinates n} :
    x ∈ K a ↔ (∀ i, 0 ≤ x i) ∧ ∀ I, subsetSumLinear I x ≤ subsetCap a I := by
  simp [K, subsetCap]

/-- Points reached while the cap on the sum of the indicated block increases. -/
def capStrip {n : ℕ} (b : ℝ → Coordinates n) (I : Finset (Fin n)) (l u : ℝ) : Set (Coordinates n) :=
  {x | subsetSumLinear I x ∈ Ioc l u ∧ x ∈ K (b (subsetSumLinear I x))}

theorem measurableSet_capStrip {n : ℕ} {b : ℝ → Coordinates n} (hb : Continuous b) (I : Finset (Fin n))
    (l u : ℝ) : MeasurableSet (capStrip b I l u) := by
  have hI := (subsetSumLinear I).continuous_of_finiteDimensional
  have he : capStrip b I l u = (subsetSumLinear I ⁻¹' Ioc l u) ∩
      (⋂ i : Fin n, {x | 0 ≤ x i}) ∩
      ⋂ J : Finset (Fin n), {x | subsetSumLinear J x ≤ subsetCap (b (subsetSumLinear I x)) J} := by
    ext x
    simp [capStrip, K, subsetCap, and_assoc]
  rw [he]
  apply MeasurableSet.inter
  · exact (hI.measurable measurableSet_Ioc).inter (MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i)).measurableSet)
  · exact MeasurableSet.iInter fun J => (isClosed_le (subsetSumLinear J).continuous_of_finiteDimensional
      ((continuous_subsetCap J).comp (hb.comp hI))).measurableSet

section CapFamily

variable {n k : ℕ} {b : ℝ → Coordinates n} {l u : ℝ}

variable (hcap : ∀ t ∈ Icc l u, ∀ I : Finset (Fin n), subsetCap (b t) I =
    if I.card = k then t else subsetCap (b l) I)

include hcap

private theorem subsetCap_mono_of_capFamily {s t : ℝ} (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) (hst : s ≤ t)
    (I : Finset (Fin n)) : subsetCap (b s) I ≤ subsetCap (b t) I := by
  rw [hcap s hs I, hcap t ht I]
  split_ifs
  · exact hst
  · exact le_rfl

private theorem subset_body_of_capFamily {s t : ℝ} (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) (hst : s ≤ t) :
    K (b s) ⊆ K (b t) := by
  intro x hx
  obtain ⟨h₀, hle⟩ := mem_K_iff_subsetSumLinear.1 hx
  exact mem_K_iff_subsetSumLinear.2 ⟨h₀, fun I => (hle I).trans (subsetCap_mono_of_capFamily hcap hs ht hst I)⟩

private theorem capStrip_subset_upper (hlu : l ≤ u) (I : Finset (Fin n)) : capStrip b I l u ⊆ K (b u) := by
  intro x hx
  exact subset_body_of_capFamily hcap (Ioc_subset_Icc_self hx.1) ⟨hlu, le_rfl⟩ hx.1.2 hx.2

theorem cap_slab_eq_iUnion (hlu : l ≤ u) :
    K (b u) \ K (b l) = ⋃ I : {I : Finset (Fin n) // I.card = k}, capStrip b I.val l u := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    have hbad : ∃ I : Finset (Fin n), subsetCap (b l) I < subsetSumLinear I x := by
      by_contra! H
      exact hx' ⟨hx.1, fun I => by simpa only [subsetSumLinear_apply, subsetCap] using H I⟩
    obtain ⟨I, hI⟩ := hbad
    have hIk : I.card = k := by
      by_contra h
      have he := (mem_K_iff_subsetSumLinear.1 hx).2 I
      rw [hcap u ⟨hlu, le_rfl⟩ I, ite_eq_right h] at he
      exact (not_lt_of_ge he) hI
    let S := Finset.univ.filter (fun J : Finset (Fin n) => J.card = k)
    obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image S (fun J => subsetSumLinear J x) ⟨I, by simp [S, hIk]⟩
    have hJk := (Finset.mem_filter.1 hJ).2
    let t := subsetSumLinear J x
    have hlt : l < t := by
      have he := hcap l ⟨le_rfl, hlu⟩ I
      rw [ite_eq_left hIk] at he
      rw [he] at hI
      exact hI.trans_le (hmax I (by simp [S, hIk]))
    have htu : t ≤ u := by
      have h := (mem_K_iff_subsetSumLinear.1 hx).2 J
      rwa [hcap u ⟨hlu, le_rfl⟩ J, ite_eq_left hJk] at h
    refine mem_iUnion.2 ⟨⟨J, hJk⟩, ⟨⟨hlt, htu⟩, mem_K_iff_subsetSumLinear.2 ⟨hx.1, fun B => ?_⟩⟩⟩
    change subsetSumLinear B x ≤ subsetCap (b t) B
    rw [hcap t ⟨hlt.le, htu⟩ B]
    by_cases hB : B.card = k
    · rw [ite_eq_left hB]
      exact hmax B (by simp [S, hB])
    · have hu := hcap u ⟨hlu, le_rfl⟩ B
      rw [ite_eq_right hB] at hu
      rw [ite_eq_right hB, ← hu]
      exact (mem_K_iff_subsetSumLinear.1 hx).2 B
  · intro hx
    obtain ⟨I, hI⟩ := mem_iUnion.1 hx
    refine ⟨capStrip_subset_upper hcap hlu I.val hI, ?_⟩
    intro h
    have hh := (mem_K_iff_subsetSumLinear.1 h).2 I.val
    rw [hcap l ⟨le_rfl, hlu⟩ I.val, ite_eq_left I.2] at hh
    exact not_lt_of_ge hh hI.1.1

omit hcap in
private theorem subsetSumLinear_ne {I J : Finset (Fin n)} (hne : I ≠ J) :
    subsetSumLinear I ≠ subsetSumLinear J := by
  classical
  intro he
  apply hne
  ext i
  have h := congrArg (fun L : Coordinates n →ₗ[ℝ] ℝ => L (Pi.single i (1 : ℝ))) he
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;>
    simp [Pi.single_apply, Finset.sum_ite_eq', hi, hj] at h ⊢

theorem capStrips_aedisjoint :
    Pairwise (AEDisjoint volume on fun I : {I : Finset (Fin n) // I.card = k} => capStrip b I.val l u) := by
  intro I J hij
  let L := subsetSumLinear I.val - subsetSumLinear J.val
  have hne : L.ker ≠ ⊤ := by
    unfold L
    rw [Ne, LinearMap.ker_eq_top, sub_eq_zero]
    exact subsetSumLinear_ne (Subtype.val_injective.ne hij)
  apply measure_mono_null _ (Measure.addHaar_submodule volume L.ker hne)
  intro x hx
  have hh₁ := (mem_K_iff_subsetSumLinear.1 hx.1.2).2 J.val
  have hh₂ := (mem_K_iff_subsetSumLinear.1 hx.2.2).2 I.val
  rw [hcap _ (Ioc_subset_Icc_self hx.1.1) J.val, ite_eq_left J.2] at hh₁
  rw [hcap _ (Ioc_subset_Icc_self hx.2.1) I.val, ite_eq_left I.2] at hh₂
  exact LinearMap.mem_ker.2 (sub_eq_zero.2 (le_antisymm hh₂ hh₁))

theorem volume_capStrip {I : Finset (Fin n)} (hI : I.card = k) (hk : 0 < k) (hbk : k ≤ n)
    (hb : Continuous b) (hS : ∀ t ∈ Icc l u, Sorted (b t)) :
    (volume (capStrip b I l u)).toReal =
      ∫ t in Ioc l u, Q (takeSuffix (b t) hbk) * V (takePrefix (b t) (Nat.sub_le n k)) := by
  let m := k - 1
  have hm : I.card = m + 1 := by unfold m; omega
  have hmn : m + 1 ≤ n := hm ▸ card_finset_fin_le I
  let i := Fin.last m
  let e := blockSumCoordinates I hm i
  let B (t : ℝ) := (dropCoordinate i '' Perm (takeSuffix (b t) hmn)) ×ˢ
    K (takePrefix (b t) (Nat.sub_le n I.card))
  let μ := (volume : Measure (Coordinates m)).prod (volume : Measure (Coordinates (n - I.card)))
  let S := e '' capStrip b I l u
  have hs : MeasurableSet S := e.measurableSet_image.2 (measurableSet_capStrip hb I l u)
  have hslice (t : ℝ) : Prod.mk t ⁻¹' S = if t ∈ Ioc l u then B t else ∅ := by
    ext z
    change (t, z) ∈ S ↔ _
    have hfst (x : Coordinates n) : (e x).1 = subsetSumLinear I x := by
      simp [e, blockSumCoordinates_apply]
    by_cases ht : t ∈ Ioc l u
    · have hc := hcap t (Ioc_subset_Icc_self ht) I
      rw [ite_eq_left hI] at hc
      have he : (t, z) ∈ S ↔ (t, z) ∈ e '' bodyFace (b t) I := by
        constructor
        · rintro ⟨x, hx, he⟩
          have hh : subsetSumLinear I x = t := (hfst x).symm.trans (congrArg Prod.fst he)
          have h := hx.2
          rw [hh] at h
          exact ⟨x, ⟨h, (subsetSumLinear_apply I x).symm.trans (hh.trans hc.symm)⟩, he⟩
        · rintro ⟨x, hx, he⟩
          have hh : subsetSumLinear I x = t := (hfst x).symm.trans (congrArg Prod.fst he)
          refine ⟨x, ⟨hh.symm ▸ ht, ?_⟩, he⟩
          rw [hh]
          exact hx.1
      rw [ite_eq_left ht, he]
      have he' : e '' bodyFace (b t) I = Prod.mk (subsetCap (b t) I) '' B t :=
        blockSumCoordinates_image_body_face (b t) (hS t (Ioc_subset_Icc_self ht)).2 I hm i
      rw [he', hc]
      constructor
      · rintro ⟨w, hw, heq⟩
        have heq' : w = z := congrArg Prod.snd heq
        exact heq' ▸ hw
      · exact fun hz => ⟨z, hz, rfl⟩
    · rw [ite_eq_right ht]
      refine iff_false_intro ?_
      rintro ⟨x, hx, he⟩
      have hh : subsetSumLinear I x = t := (hfst x).symm.trans (congrArg Prod.fst he)
      exact ht (hh ▸ hx.1)
  have hμ := (measurePreserving_blockSumCoordinates I hm i).measure_preimage hs.nullMeasurableSet
  change volume (e ⁻¹' (e '' capStrip b I l u)) = ((volume : Measure ℝ).prod μ) S at hμ
  rw [e.injective.preimage_image] at hμ
  have hfinite (t : ℝ) : μ (Prod.mk t ⁻¹' S) < ⊤ := by
    rw [hslice]
    split_ifs
    · exact ((isCompact_chartImage _ i).prod (isCompact_K _)).measure_lt_top
    · simp
  rw [hμ, Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Filter.Eventually.of_forall hfinite), ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [hslice]
  by_cases ht : t ∈ Ioc l u
  · rw [ite_eq_left ht, indicator_of_mem ht]
    change (((volume : Measure (Coordinates m)).prod (volume : Measure (Coordinates (n - I.card))))
      (B t)).toReal = _
    unfold B
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    change chartVolume (takeSuffix (b t) hmn) i * V (takePrefix (b t) (Nat.sub_le n I.card)) = _
    rw [chartVolume_eq_Q, takeSuffix_Q_eq (b t) (hm.symm.trans hI) hmn hbk]
    have hprefix : V (takePrefix (b t) (Nat.sub_le n I.card)) = V (takePrefix (b t) (Nat.sub_le n k)) := by
      subst k
      rfl
    rw [hprefix]
  · simp [ht]

/-- The exact slab identity used to obtain (3.5). Only the caps of size `k`
change along the family, and their value is the parameter. -/
theorem cap_slab_volume (hlu : l ≤ u) (hk : 0 < k) (hkn : k ≤ n) (hb : Continuous b)
    (hS : ∀ t ∈ Icc l u, Sorted (b t)) : V (b u) - V (b l) = (Nat.choose n k : ℝ) *
      ∫ t in Ioc l u, Q (takeSuffix (b t) hkn) * V (takePrefix (b t) (Nat.sub_le n k)) := by
  classical
  let Index := {I : Finset (Fin n) // I.card = k}
  let strips (I : Index) := capStrip b I.val l u
  have hsub := subset_body_of_capFamily hcap ⟨le_rfl, hlu⟩ ⟨hlu, le_rfl⟩ hlu
  have hd := measureReal_sdiff (μ := (volume : Measure (Coordinates n))) hsub
    (isClosed_K (b l)).measurableSet (volume_K_lt_top (b u)).ne
  change (volume (K (b u) \ K (b l))).toReal = V (b u) - V (b l) at hd
  have hfin (I : Index) : volume (strips I) ≠ ⊤ :=
    ((measure_mono (capStrip_subset_upper hcap hlu I.val)).trans_lt (volume_K_lt_top (b u))).ne
  have hmeas (I : Index) : NullMeasurableSet (strips I) volume := (measurableSet_capStrip hb I.val l u).nullMeasurableSet
  have hcard : Fintype.card Index = Nat.choose n k := by
    let e : Index ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
      Equiv.subtypeEquivRight fun I => by simp [Finset.mem_powersetCard]
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hd, cap_slab_eq_iUnion hcap hlu,
    measure_iUnion₀ (capStrips_aedisjoint hcap) hmeas, tsum_fintype, ENNReal.toReal_sum (fun I _ => hfin I)]
  have hInt (I : Index) : (volume (strips I)).toReal =
      ∫ t in Ioc l u, Q (takeSuffix (b t) hkn) * V (takePrefix (b t) (Nat.sub_le n k)) :=
    volume_capStrip hcap I.2 hk hkn hb hS
  simp_rw [hInt]
  rw [Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card Index : ℝ) * _ = _
  rw [hcard]

/-- The derivative with respect to a cap while the other caps stay fixed. -/
theorem hasDerivAt_V_along_cap (hk : 0 < k) (hkn : k ≤ n) (hb : Continuous b)
    (hS : ∀ t ∈ Icc l u, Sorted (b t)) {t : ℝ} (ht : t ∈ Ioo l u) :
    HasDerivAt (fun s => V (b s)) ((Nat.choose n k : ℝ) * Q (takeSuffix (b t) hkn) *
      V (takePrefix (b t) (Nat.sub_le n k))) t := by
  let hpre := Nat.sub_le n k
  let g (s : ℝ) := Q (takeSuffix (b s) hkn) * V (takePrefix (b s) hpre)
  have hs : Continuous (fun s => takeSuffix (b s) hkn) :=
    continuous_pi fun i => (continuous_apply (suffixIndex hkn i)).comp hb
  have hp : Continuous (fun s => takePrefix (b s) hpre) :=
    continuous_pi fun i => (continuous_apply (Fin.castLE hpre i)).comp hb
  have hg : ContinuousOn g (Icc l u) :=
    ((continuousOn_Q_sorted k).comp hs.continuousOn (fun s hs => sorted_takeSuffix (hS s hs) hkn)).mul
      ((continuousOn_V_sorted (n - k)).comp hp.continuousOn (fun s hs => sorted_takePrefix (hS s hs) hpre))
  have hN := Icc_mem_nhds ht.1 ht.2
  have hga : ContinuousAt g t := hg.continuousAt hN
  have hi : IntervalIntegrable g volume l t :=
    (hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter g (𝓝 t) (volume : Measure ℝ) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Icc_self) t ht
  have hD := ((intervalIntegral.integral_hasDerivAt_right hi hm hga).const_mul
    (Nat.choose n k : ℝ)).const_add (V (b l))
  have hE : (fun x => V (b x)) =ᶠ[𝓝 t] fun x => V (b l) + (Nat.choose n k : ℝ) * ∫ s in l..x, g s := by
    filter_upwards [hN] with x hx
    have hh := cap_slab_volume (u := x) (fun s hs I => hcap s ⟨hs.1, hs.2.trans hx.2⟩ I)
      hx.1 hk hkn hb (fun s hs => hS s ⟨hs.1, hs.2.trans hx.2⟩)
    rw [intervalIntegral.integral_of_le hx.1]
    change V (b x) = V (b l) + (Nat.choose n k : ℝ) * ∫ s in Ioc l x, g s
    linarith only [hh]
  simpa only [g, mul_assoc] using hD.congr_of_eventuallyEq hE

end CapFamily

end

end SJA
