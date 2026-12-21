module

public import SJA.Auction.PriceOrder
import SJA.VolumePolynomials
public import SJA.Auction.Rewriting
public import SJA.OrderedDeformation
import Mathlib.Tactic

@[expose] public section

namespace SJA.Auction

noncomputable section

/- Numerical illustrations in Appendix B.1. Evaluate the cone formulas with
outward rounding in integer arithmetic. The only inputs to a sign test
are enclosures already proved for the preceding entries. -/
namespace CalibrationBounds

private def scale : ℕ := 10^30
private theorem scale_pos : 0 < (scale : ℝ) := by unfold scale; positivity

private structure Box where
  lo : ℕ
  hi : ℕ

private def Holds (b : Box) (x : ℝ) : Prop :=
  b.lo ≤ x * scale ∧ x * scale ≤ b.hi

private def exactNat (k : ℕ) : Box := ⟨k * scale, k * scale⟩
private def add (b c : Box) : Box := ⟨b.lo + c.lo, b.hi + c.hi⟩
private def sub (b c : Box) : Box := ⟨b.lo - c.hi, b.hi - c.lo⟩
private def sm (k : ℕ) (b : Box) : Box := ⟨k * b.lo, k * b.hi⟩
private def divide (b : Box) (k : ℕ) : Box := ⟨b.lo / k, b.hi / k + 1⟩
private def mul (b c : Box) : Box := divide ⟨b.lo*c.lo, b.hi*c.hi⟩ scale

private theorem nat_ok (k : ℕ) : Holds (exactNat k) k := by simp [Holds, exactNat]

private theorem add_ok {b c : Box} {x y : ℝ} (h : Holds b x) (g : Holds c y) : Holds (add b c) (x+y) := by
  simp only [Holds, add, Nat.cast_add, add_mul]
  exact ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

private theorem sub_ok {b c : Box} {x y : ℝ} (h : Holds b x) (g : Holds c y) (hn : 0 ≤ x-y) :
    Holds (sub b c) (x-y) := by
  simp only [Holds, sub, sub_mul]
  constructor
  · rcases le_total b.lo c.hi with he|he
    · rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, ← sub_mul]
      exact mul_nonneg hn scale_pos.le
    rw [Nat.cast_sub he]
    exact sub_le_sub h.1 g.2
  · have he : c.lo ≤ b.hi := by
      exact_mod_cast g.1.trans ((mul_le_mul_of_nonneg_right (sub_nonneg.mp hn) scale_pos.le).trans h.2)
    rw [Nat.cast_sub he]
    exact sub_le_sub h.2 g.1

private theorem sm_ok {b : Box} {x : ℝ} (k : ℕ) (h : Holds b x) : Holds (sm k b) ((k : ℝ)*x) := by
  simp only [Holds, sm, Nat.cast_mul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity), mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

private theorem divide_ok {b : Box} {x : ℝ} {k : ℕ} (hk : 0 < k) (h : Holds b x) :
    Holds (divide b k) (x/k) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Holds, divide, div_mul_eq_mul_div]
  constructor
  · apply (le_div_iff₀ hp).mpr
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self b.lo k) h.1
  · apply (div_le_iff₀ hp).mpr
    refine h.2.trans ?_
    exact_mod_cast ((Nat.lt_mul_div_succ b.hi hk).le.trans_eq (Nat.mul_comm _ _))

private theorem mul_ok {b c : Box} {x y : ℝ} (h : Holds b x) (g : Holds c y) : Holds (mul b c) (x*y) := by
  rw [show x*y = x*y*scale/scale by rw [mul_div_cancel_right₀ _ scale_pos.ne']]
  apply divide_ok (by unfold scale; positivity)
  simp only [Holds, Nat.cast_mul]
  rw [show x*y*scale*scale = x*scale*(y*scale) by ring]
  exact ⟨mul_le_mul h.1 g.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1),
    mul_le_mul h.2 g.2 ((Nat.cast_nonneg _).trans g.1) (Nat.cast_nonneg _)⟩

private def sumBox : (n : ℕ) → (Fin n → Box) → Box
  | 0, _ => exactNat 0
  | n+1, f => add (sumBox n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem sum_ok {n : ℕ} {a : Coordinates n} {B : Fin n → Box}
    (h : ∀ i, Holds (B i) (a i)) : Holds (sumBox n B) (∑ i, a i) := by
  induction n with
  | zero => simpa [sumBox] using nat_ok 0
  | succ n ih =>
    rw [sumBox, Fin.sum_univ_castSucc]
    exact add_ok (ih (a := fun i => a i.castSucc) (B := fun i => B i.castSucc)
      (fun i => h i.castSucc)) (h _)

private def part {n : ℕ} (B : Fin n → Box) (j : ℕ) : Box :=
  sumBox n fun i => if i.val < j then B i else exactNat 0

private theorem part_ok {n : ℕ} {a : Coordinates n} {B : Fin n → Box}
    (h : ∀ i, Holds (B i) (a i)) (j : ℕ) : Holds (part B j) (partialSum a j) := by
  apply sum_ok
  intro i
  by_cases hi : i.val < j
  · simpa [hi] using h i
  · simpa [hi] using nat_ok 0

private def front {n j : ℕ} (B : Fin n → Box) (hj : j ≤ n) : Fin j → Box :=
  fun i => B (Fin.castLE hj i)
private def back {n j : ℕ} (B : Fin n → Box) (hj : j ≤ n) : Fin j → Box :=
  fun i => B ⟨n - j + i.val, by omega⟩

private def qBox : (fuel n : ℕ) → (Fin n → Box) → Box
  | 0, _, _ => exactNat 1
  | _+1, 0, _ => exactNat 1
  | _+1, 1, _ => exactNat 1
  | f+1, n+2, B => divide (sumBox (n+1) fun j =>
      let k := j.val + 1
      let height := sub (sm k (divide (part B (n+2)) (n+2))) (part B k)
      mul (mul (sm ((n+2).choose k) height) (qBox f k (front B (by omega))))
        (qBox f (n+2-k) (back B (Nat.sub_le ..)))) (n+1)

private def vBox : (fuel n : ℕ) → (Fin n → Box) → Box
  | 0, _, _ => exactNat 1
  | _+1, 0, _ => exactNat 1
  | f+1, n+1, B => divide (sumBox (n+1) fun i =>
      mul (mul (sm ((n+1).choose i.val) (sub (part B (n+1)) (part B i.val)))
        (qBox (n+1) (n+1-i.val) (back B (Nat.sub_le ..))))
        (vBox f i.val (front B i.isLt.le))) (n+1)

private theorem q_ok {f n : ℕ} (hn : 0 < n) (hf : n ≤ f)
    {a : Coordinates n} (ha : Sorted a) {B : Fin n → Box} (h : ∀ i, Holds (B i) (a i)) :
    Holds (qBox f n B) (Q a) := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    rcases n with _|_|n
    · omega
    · rw [qBox, Q_one (ha.1 0)]
      simpa using nat_ok 1
    have H := cone_Q (Nat.succ_pos n) a ha
    rw [qBox, (eq_div_iff_mul_eq (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)).mpr
      ((mul_comm _ _).trans H)]
    apply divide_ok (Nat.succ_pos n)
    apply sum_ok
    intro j
    apply mul_ok
    · apply mul_ok
      · apply sm_ok
        apply sub_ok (sm_ok _ (divide_ok (Nat.succ_pos _) (part_ok h _))) (part_ok h _)
        change 0 ≤ centroidHeight a (j.val+1)
        by_cases hc : ∃ i k, a i < a k
        · exact (centroidHeight_pos ha.2 hc (Nat.succ_pos _) (by omega)).le
        push Not at hc
        have hconst : a = fun _ => a 0 := funext fun i => le_antisymm (hc 0 i) (hc i 0)
        rw [hconst, centroidHeight_const _ (by omega) (by omega)]
      · exact ih (Nat.succ_pos _) (by omega) (sorted_takePrefix ha _) (fun i => h _)
    · exact ih (by omega) (by omega) (sorted_takeSuffix ha _) (fun i => h _)

private theorem v_ok {f n : ℕ} (hf : n ≤ f)
    {a : Coordinates n} (ha : Sorted a) {B : Fin n → Box} (h : ∀ i, Holds (B i) (a i)) :
    Holds (vBox f n B) (V a) := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [vBox, V_zero]
    simpa using nat_ok 1
  | succ f ih =>
    cases n with
    | zero =>
      rw [vBox, V_zero]
      simpa using nat_ok 1
    | succ n =>
      have H := cone_V (Nat.succ_pos n) a ha
      rw [vBox, (eq_div_iff_mul_eq (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)).mpr
        ((mul_comm _ _).trans H)]
      apply divide_ok (Nat.succ_pos n)
      apply sum_ok
      intro i
      apply mul_ok
      · apply mul_ok
        · apply sm_ok
          apply sub_ok (part_ok h _) (part_ok h _)
          apply sub_nonneg.mpr
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k.val < i.val <;> simp [hk, k.isLt, ha.1 k]
        · exact q_ok (by omega) (Nat.sub_le ..) (sorted_takeSuffix ha _) (fun i => h _)
      · exact ih (by omega) (sorted_takePrefix ha _) (fun i => h _)

private def table : ℕ → Box
  | 0 => exactNat 1
  | 1 => ⟨2414213562373095048801688714209, 2414213562373095048801688734209⟩
  | 2 => ⟨3682960011888640809242163534302, 3682960011888640809242363534302⟩
  | 3 => ⟨4899983616913715994255896101470, 4899983616913715996255896101470⟩
  | 4 => ⟨6087179476658206651778228444334, 6087179476658226651778228444334⟩
  | 5 => ⟨7254279047877684245997789148451, 7254279048077684245997789148451⟩
  | _ => exactNat 0

private def test (k u : ℕ) : Box × Box :=
  let B := fun i : Fin (k+1) => if i.val < k then table i.val else ⟨u,u⟩
  (vBox (k+1) (k+1) B, sm (k+1) (vBox k k (fun i => B i.succ)))

private def signs (k : ℕ) : Bool :=
  let L := test k (table k).lo
  let U := test k (table k).hi
  (L.1.hi < L.2.lo) && (U.2.hi < U.1.lo)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem signs_ok {k : ℕ} (hk : k < 5) : signs (k+1) = true := by
  interval_cases k <;> decide +kernel

private def point (u : ℕ) : ℝ := u / (scale : ℝ)
private theorem test_ok {k u : ℕ} {a : ℕ → ℝ}
    (h : ∀ i < k, Holds (table i) (a i))
    (hs : Sorted (Fin.snoc (fun j : Fin k => a j.val) (point u))) :
    let z : Coordinates (k+1) := Fin.snoc (fun j : Fin k => a j.val) (point u)
    Holds (test k u).1 (V z) ∧ Holds (test k u).2 (P z) := by
  let z : Coordinates (k+1) := Fin.snoc (fun j : Fin k => a j.val) (point u)
  let B := fun i : Fin (k+1) => if i.val < k then table i.val else (⟨u,u⟩ : Box)
  have he (i : Fin (k+1)) : Holds (B i) (z i) := by
    cases i using Fin.lastCases with
    | last => simp [B, z, Holds, point, div_mul_cancel₀ _ scale_pos.ne']
    | cast j => simpa [B, z, j.isLt] using h j.val j.isLt
  refine ⟨v_ok le_rfl hs (B := B) he, ?_⟩
  change Holds (sm (k+1) (vBox k k (fun i => B i.succ))) (P z)
  rw [P_eq_mul_V_tail z hs.1, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  exact sm_ok _ (v_ok le_rfl ⟨fun i => hs.1 _, fun i j hij => hs.2 (Fin.succ_le_succ_iff.mpr hij)⟩
    (fun i => he i.succ))

private theorem strict_of_boxes {x y : ℝ} {b c : Box}
    (h : Holds b x) (g : Holds c y) (hlt : b.hi < c.lo) : x < y := by
  exact lt_of_mul_lt_mul_right (h.2.trans_lt ((Nat.cast_lt.mpr hlt).trans_le g.1)) scale_pos.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem table_ok {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    (k : ℕ) (hk : k < 6) : Holds (table k) (a k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      rw [ha.first_eq_one]
      change Holds (exactNat 1) 1
      simpa only [Nat.cast_one] using nat_ok 1
    | succ k =>
      have h : ∀ i < k+1, Holds (table i) (a i) := fun i hi => ih i hi (by omega)
      have hsep : (table k).hi ≤ (table (k+1)).lo ∧ (table (k+1)).lo ≤ (table (k+1)).hi := by
        have h5 : k < 5 := by omega
        interval_cases k <;> decide +kernel
      have h₀ : a k ≤ point (table (k+1)).lo :=
        (le_div_iff₀ scale_pos).mpr ((h k (Nat.lt_succ_self _)).2.trans (Nat.cast_le.mpr hsep.1))
      have h₁ := h₀.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsep.2) scale_pos.le)
      have hL := test_ok h (sorted_snoc (ha.2 (k+1)).1 h₀)
      have hU := test_ok h (sorted_snoc (ha.2 (k+1)).1 h₁)
      have signs' := signs_ok (k := k) (by omega)
      simp only [signs, Bool.and_eq_true, decide_eq_true_eq] at signs'
      constructor
      · apply (div_le_iff₀ scale_pos).mp
        by_contra! hlt
        exact (sub_neg.mpr (strict_of_boxes hL.1 hL.2 signs'.1)).not_ge
          (deficiency_calibrated_last_nonneg ha hlt.le)
      · apply (le_div_iff₀ scale_pos).mp
        by_contra! hlt
        have hprev : ∀ j < k + 1, a j ≤ point (table (k+1)).hi :=
          fun j hj => (ha.1.monotone (Nat.le_of_lt_succ hj)).trans h₁
        exact (sub_pos.mpr (strict_of_boxes hU.2 hU.1 signs'.2)).not_ge
          (deficiency_calibrated_last_nonpos ha ((ha.one_le k).trans h₁) hprev hlt.le)

/-- The stated four-place decimal is within half a unit in the last place. -/
def roundsTo (x c : ℝ) : Prop := c - 0.00005 < x ∧ x < c + 0.00005

private theorem round_entry {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    (k : ℕ) (hk : k < 6) {c : ℝ}
    (hl : (c - 0.00005) * scale < (table k).lo)
    (hu : ((table k).hi : ℝ) < (c + 0.00005) * scale) : roundsTo (a k) c := by
  have h := table_ok ha k hk
  exact ⟨lt_of_mul_lt_mul_right (hl.trans_le h.1) scale_pos.le,
    lt_of_mul_lt_mul_right (h.2.trans_lt hu) scale_pos.le⟩

private theorem round_offset {a : ℕ → ℝ} (ha : StrictCalibratedSequence a)
    (k : ℕ) {c : ℝ} (hp : 0 < (k : ℝ) + c - 0.00005)
    (hl : ((k : ℝ) + c - 0.00005)^2 * scale < 2 * ((part (fun i : Fin 6 => table i.val) k).lo : ℝ))
    (hu : 2 * ((part (fun i : Fin 6 => table i.val) k).hi : ℝ) <
      ((k : ℝ) + c + 0.00005)^2 * scale) :
    roundsTo (rowOffset (fun i : Fin 6 => a i.val) k) c := by
  have h := part_ok (a := fun i : Fin 6 => a i.val) (B := fun i => table i.val)
    (fun i => table_ok ha i.val i.isLt) k
  let t := 2 * partialSum (fun i : Fin 6 => a i.val) k
  have h₀ : ((k : ℝ) + c - 0.00005)^2 < t := by
    apply lt_of_mul_lt_mul_right _ scale_pos.le
    unfold t
    rw [mul_assoc (2 : ℝ)]
    exact hl.trans_le (mul_le_mul_of_nonneg_left h.1 (by norm_num))
  have h₁ : t < ((k : ℝ) + c + 0.00005)^2 := by
    apply lt_of_mul_lt_mul_right _ scale_pos.le
    unfold t
    rw [mul_assoc (2 : ℝ)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 (by norm_num)) hu
  have h₀' := (Real.lt_sqrt hp.le).mpr h₀
  have h₁' := (Real.sqrt_lt (by linarith [sq_nonneg ((k : ℝ) + c - 0.00005)] : 0 ≤ t)
    (by linarith : 0 ≤ (k : ℝ) + c + 0.00005)).mpr h₁
  change roundsTo (Real.sqrt t - k) c
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- All the printed entries and offsets in Appendix B.1.
Sequence indices in Lean start at zero. -/
theorem calibrated_decimals {a : ℕ → ℝ} (ha : StrictCalibratedSequence a) :
    roundsTo (a 1) 2.4142 ∧ roundsTo (a 2) 3.6830 ∧ roundsTo (a 3) 4.9000 ∧
    roundsTo (a 4) 6.0872 ∧ roundsTo (a 5) 7.2543 ∧
    let d := rowOffset (fun i : Fin 6 => a i.val)
    roundsTo (d 1) 0.4142 ∧ roundsTo (d 2) 0.6131 ∧ roundsTo (d 3) 0.7675 ∧
    roundsTo (d 4) 0.8984 ∧ roundsTo (d 5) 1.0140 ∧ roundsTo (d 6) 1.1188 := by
  dsimp only
  refine ⟨round_entry ha 1 (by decide) ?_ ?_, round_entry ha 2 (by decide) ?_ ?_,
    round_entry ha 3 (by decide) ?_ ?_, round_entry ha 4 (by decide) ?_ ?_,
    round_entry ha 5 (by decide) ?_ ?_,
    round_offset ha 1 ?_ ?_ ?_, round_offset ha 2 ?_ ?_ ?_, round_offset ha 3 ?_ ?_ ?_,
    round_offset ha 4 ?_ ?_ ?_, round_offset ha 5 ?_ ?_ ?_, round_offset ha 6 ?_ ?_ ?_⟩
  all_goals norm_num [scale]
  all_goals exact_mod_cast (by decide +kernel)

/-- With five goods, the uncapped price of four goods exceeds that of five. -/
theorem five_good_price_reversal {p : ℕ → ℝ} (hp : PriceRecursion 5 p) : p 5 < p 4 := by
  obtain ⟨a, ha⟩ := exists_strictCalibratedSequence
  obtain ⟨s⟩ := exists_pricePathSolution ha (m := 5) (e := ((5 : ℕ) : ℝ) + 1)
    (by norm_num) (by norm_num)
  have he := hp.unique_prices (s.priceRecursion ha)
  rw [he 5 le_rfl, he 4 (by decide)]
  obtain ⟨_, _, h₄, h₅, _⟩ := calibrated_decimals ha
  apply price_falls_at_crossing s ha (k := 3) (by decide)
  · norm_num
    linarith [h₄.2]
  · norm_num
    linarith [h₅.1]

end CalibrationBounds

end

end SJA.Auction
