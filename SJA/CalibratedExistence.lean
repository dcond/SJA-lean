module

public import SJA.StrictCorners
import SJA.SimplexComparison
import SJA.Sanity

@[expose] public section

namespace SJA

noncomputable section

/-- Extending a strictly increasing calibrated list preserves strict order and
gives the quantitative gap from the strict corners theorem. -/
theorem strict_calibrated_step {n : ℕ} {a : Coordinates (n + 1)}
    (hm : StrictMono a) (ha : Calibrated a) :
    ∃ c : ℝ, StrictMono (Fin.snoc a c) ∧ Calibrated (Fin.snoc a c) ∧
      (27 : ℝ) / 100 < c - a (Fin.last n) := by
  obtain ⟨_, hex, hgap⟩ := strict_corners n a ha.first_eq_one hm ha
  obtain ⟨c, hlt, hc⟩ := hex.exists
  refine ⟨c, ?_, hc, hgap c hlt hc⟩
  intro i j hij
  have hi : i ≠ Fin.last (n + 1) := fun he => (not_lt_of_ge (Fin.le_last j)) (he ▸ hij)
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
  cases j using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using (hm.monotone (Fin.le_last i)).trans_lt hlt
  | cast j =>
    simpa only [Fin.snoc_castSucc] using hm (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- Every positive length admits a strictly increasing calibrated list. -/
theorem exists_strict_calibrated (n : ℕ) :
    ∃ a : Coordinates (n + 1), StrictMono a ∧ Calibrated a := by
  induction n with
  | zero =>
    change ∃ a : Coordinates 1, StrictMono a ∧ Calibrated a
    refine ⟨fun _ => 1, Subsingleton.strictMono _, ⟨fun _ => zero_le_one, monotone_const⟩, ?_⟩
    intro j hj hj'
    obtain rfl := Nat.le_antisymm hj' hj
    exact (D_one _ zero_le_one).trans (sub_self _)
  | succ n ih =>
    obtain ⟨a, hm, ha⟩ := ih
    obtain ⟨c, hm', ha', _⟩ := strict_calibrated_step hm ha
    exact ⟨Fin.snoc a c, hm', ha'⟩

end

end SJA
