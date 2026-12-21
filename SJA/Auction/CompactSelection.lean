module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section

open Set

namespace SJA.Auction

/-- Minimizing a continuous objective over a compact graph gives a
measurable choice when the minimizer in each section is unique. -/
theorem exists_measurable_compact_minimizer
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {G : Set (X × Y)} (hG : IsCompact G) {f : Y → ℝ} (hf : Continuous f)
    (hne : ∀ x, ∃ y, (x, y) ∈ G)
    (huniq : ∀ x y z, (x, y) ∈ G → (x, z) ∈ G →
      (∀ t, (x, t) ∈ G → f y ≤ f t) → f z ≤ f y → z = y) :
    ∃ s : X → Y, Measurable s ∧ ∀ x, (x, s x) ∈ G ∧ ∀ y, (x, y) ∈ G → f (s x) ≤ f y := by
  classical
  have hcompact (x : X) (C : Set Y) (hC : IsClosed C) :
      IsCompact {y : Y | (x, y) ∈ G ∧ y ∈ C} := by
    have hS : IsCompact (G ∩ (Prod.fst ⁻¹' {x}) ∩ (Prod.snd ⁻¹' C)) :=
      (hG.inter_right (isClosed_singleton.preimage continuous_fst)).inter_right
        (hC.preimage continuous_snd)
    convert hS.image continuous_snd using 1
    ext y
    constructor
    · rintro ⟨hy, hc⟩
      exact ⟨(x, y), ⟨⟨hy, rfl⟩, hc⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨⟨hz, hx⟩, hc⟩, rfl⟩
      change z = x at hx
      subst z
      exact ⟨hz, hc⟩
  have hs (x : X) : ∃ y, (x, y) ∈ G ∧ ∀ z, (x, z) ∈ G → f y ≤ f z := by
    obtain ⟨y, hy⟩ := hne x
    obtain ⟨z, hz, hzmin⟩ := (hcompact x Set.univ isClosed_univ).exists_isMinOn
      ⟨y, hy, Set.mem_univ _⟩ hf.continuousOn
    exact ⟨z, hz.1, fun t ht => hzmin ⟨ht, Set.mem_univ _⟩⟩
  choose s hsG hsmin using hs
  refine ⟨s, measurable_of_isClosed fun C hC => ?_, fun x => ⟨hsG x, hsmin x⟩⟩
  let low (C : Set Y) (r : ℝ) := Prod.fst '' (G ∩ (Prod.snd ⁻¹' (C ∩ f ⁻¹' Iic r)))
  have hlow (C : Set Y) (hC : IsClosed C) (r : ℝ) : MeasurableSet (low C r) :=
    ((hG.inter_right ((hC.inter (isClosed_Iic.preimage hf)).preimage continuous_snd)).image
      continuous_fst).isClosed.measurableSet
  have hmem (C : Set Y) (r : ℝ) (x : X) :
      x ∈ low C r ↔ ∃ y ∈ C, (x, y) ∈ G ∧ f y ≤ r := by
    constructor
    · rintro ⟨⟨z, y⟩, ⟨hz, hy, hf⟩, rfl⟩
      exact ⟨y, hy, hz, hf⟩
    · rintro ⟨y, hy, hz, hf⟩
      exact ⟨(x, y), ⟨hz, hy, hf⟩, rfl⟩
  have hmin : Measurable (fun x => f (s x)) := by
    apply measurable_of_Iic
    intro r
    have he : (fun x => f (s x)) ⁻¹' Iic r = low Set.univ r := by
      ext x
      exact ⟨fun h => (hmem _ _ _).2 ⟨s x, Set.mem_univ _, hsG x, h⟩,
        fun h => by
          obtain ⟨y, _, hy, hfy⟩ := (hmem _ _ _).1 h
          exact (hsmin x y hy).trans hfy⟩
    rw [he]
    exact hlow _ isClosed_univ _
  apply MeasurableSet.of_compl
  have he : (s ⁻¹' C)ᶜ = ⋃ r : ℚ, ({x | f (s x) < (r : ℝ)} ∩ (low C r)ᶜ) := by
    ext x
    constructor
    · intro hx
      by_cases h : ({y : Y | (x, y) ∈ G ∧ y ∈ C} : Set Y).Nonempty
      · obtain ⟨y, hy, hminC⟩ := (hcompact x C hC).exists_isMinOn h hf.continuousOn
        have hlt : f (s x) < f y := by
          refine lt_of_le_of_ne (hsmin _ _ hy.1) fun h => hx ?_
          have hy' := huniq x (s x) y (hsG x) hy.1 (hsmin x) h.ge
          exact (show s x ∈ C from hy' ▸ hy.2)
        obtain ⟨r, hsr, hry⟩ := exists_rat_btwn hlt
        refine mem_iUnion.2 ⟨r, hsr, ?_⟩
        rintro hr
        obtain ⟨z, hzC, hzG, hzr⟩ := (hmem _ _ _).1 hr
        exact hry.not_ge ((hminC ⟨hzG, hzC⟩).trans hzr)
      · obtain ⟨r, hr⟩ := exists_rat_gt (f (s x))
        refine mem_iUnion.2 ⟨r, hr, ?_⟩
        rintro hr
        obtain ⟨z, hzC, hzG, _⟩ := (hmem _ _ _).1 hr
        exact h ⟨z, hzG, hzC⟩
    · intro hx hCmem
      obtain ⟨r, hr, hn⟩ := mem_iUnion.1 hx
      exact hn ((hmem _ _ _).2 ⟨s x, hCmem, hsG x, hr.le⟩)
  rw [he]
  exact MeasurableSet.iUnion fun r =>
    (measurableSet_lt hmin measurable_const).inter (hlow _ hC _).compl

end SJA.Auction
