module

public import SJA.Auction.PricePathDeficiency
import Mathlib.Tactic

@[expose] public section

open MvPolynomial Set

namespace SJA.Auction

noncomputable section

theorem existsUnique_pricePath_root {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {e : ℝ} (he : 1 ≤ e) {limit n : ℕ} (hln : limit ≤ n + 1)
    (hstart : 0 ≤ D (pricePath a e limit (n + 1) 0))
    (hend : D (pricePath a e limit (n + 1) (reductionBefore a e limit limit)) ≤ 0) :
    ∃! t, t ∈ Icc 0 (reductionBefore a e limit limit) ∧
      D (pricePath a e limit (n + 1) t) = 0 := by
  have hbound : 0 ≤ reductionBefore a e limit limit := by
    rw [← reductionBefore_zero a e limit]
    exact reductionBefore_monotone a e limit (Nat.zero_le _)
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hbound
    (continuous_pricePath_deficiency ha he limit (n + 1)).continuousOn ⟨hend, hstart⟩
  refine ⟨t, ⟨ht, hz⟩, fun s hs => ?_⟩
  exact (strictAntiOn_pricePath_deficiency ha he hln).injOn hs.1 ht (hs.2.trans hz.symm)

/-- The unique zero along the reduction path varies continuously with the cap
on any closed interval where such a zero exists. -/
theorem continuousOn_pricePath_root {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    {limit n : ℕ} (hln : limit ≤ n + 1) {lo hi : ℝ} (hlo : 1 ≤ lo)
    {root : ℝ → ℝ}
    (hroot : ∀ e ∈ Icc lo hi, root e ∈ Icc 0 (reductionBefore a e limit limit) ∧
      D (pricePath a e limit (n + 1) (root e)) = 0) : ContinuousOn root (Icc lo hi) := by
  let bound := fun e => reductionBefore a e limit limit
  let F := fun p : ℝ × ℝ => eval (pricePath a p.1 limit (n + 1) p.2) (dPolynomial (n + 1))
  let graph : Set (ℝ × ℝ) := (Icc lo hi ×ˢ Ici 0) ∩ {p | p.2 ≤ bound p.1} ∩ F ⁻¹' {0}
  have hF : Continuous F := (contDiff_eval_mvPolynomial _).continuous.comp (continuous_pricePath a limit (n + 1))
  have hbound : Continuous bound := continuous_reductionBefore a limit limit
  have hclosed : IsClosed graph := ((isClosed_Icc.prod isClosed_Ici).inter
    (isClosed_le continuous_snd (hbound.comp continuous_fst))).inter
    ((isClosed_singleton (x := (0 : ℝ))).preimage hF)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc lo hi)).bddAbove_image hbound.continuousOn
  have hcompact : IsCompact graph := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
    (fun p hp => ⟨hp.1.1.1, hp.1.1.2, hp.1.2.trans (hM ⟨_, hp.1.1.1, rfl⟩)⟩)
  rw [continuousOn_iff_isClosed]
  intro T hT
  let U := Prod.fst '' (graph ∩ Prod.snd ⁻¹' T)
  have hU : IsClosed U := ((hcompact.inter_right (hT.preimage continuous_snd)).image continuous_fst).isClosed
  refine ⟨U, hU, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨hr, hz⟩ := hroot e he.2
    have hFe : F (e, root e) = 0 := (eval_dPolynomial _
      (sorted_pricePath ha (hlo.trans he.2.1) limit (n + 1) (root e))).trans hz
    exact ⟨⟨(e, root e), ⟨⟨⟨⟨he.2, hr.1⟩, hr.2⟩, hFe⟩, he.1⟩, rfl⟩, he.2⟩
  · rintro ⟨⟨⟨e, t⟩, ht, rfl⟩, he⟩
    have htI : t ∈ Icc 0 (bound e) := ⟨ht.1.1.1.2, ht.1.1.2⟩
    have hz : D (pricePath a e limit (n + 1) t) = 0 := by
      rw [← eval_dPolynomial _ (sorted_pricePath ha (hlo.trans he.1) limit (n + 1) t)]
      exact ht.1.2
    obtain ⟨hr, hrz⟩ := hroot e he
    have heq := (strictAntiOn_pricePath_deficiency ha (hlo.trans he.1) hln).injOn hr htI (hrz.trans hz.symm)
    exact ⟨heq.symm ▸ ht.2, he⟩

end

end SJA.Auction
