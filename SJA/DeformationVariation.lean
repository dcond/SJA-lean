module

public import SJA.WeightedDeficiency
public import SJA.PolynomialVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped BigOperators Interval Topology

namespace SJA

noncomputable section

theorem hasDerivAt_partialSum {n : ℕ} {b : ℝ → Coordinates n} {u : Coordinates n} {t : ℝ}
    (hb : HasDerivAt b u t) (j : ℕ) :
    HasDerivAt (fun s => partialSum (b s) j) (partialSum u j) t := by
  unfold partialSum
  apply HasDerivAt.fun_sum
  intro i _
  by_cases hi : i.val < j
  · simpa only [ite_eq_left hi] using hasDerivAt_pi.1 hb i
  · simpa only [ite_eq_right hi] using hasDerivAt_const t (0 : ℝ)

theorem deformationPiece_eq_fromPartialSums {n : ℕ} (a b : Coordinates n) (j : ℕ) (y : ℝ) :
    deformationPiece a b j y =
      fromPartialSums n (fun k => if k < j then partialSum a k else partialSum b k - y) := by
  funext i
  unfold deformationPiece fromPartialSums
  dsimp only
  by_cases hlt : i.val + 1 < j
  · simp [hlt, show i.val < j by omega, partialSum_add_entry a i]
  · by_cases heq : i.val + 1 = j
    · rw [← heq]
      simp only [lt_irrefl, ite_false, ite_true, ite_eq_left (Nat.lt_succ_self _),
        deformationLoss, partialSum_add_entry a i]
      ring
    · simp only [ite_eq_right hlt, ite_eq_right heq, ite_eq_right (show ¬ i.val < j by omega),
        partialSum_add_entry b i]
      ring

def deformationPieceVelocity {n : ℕ} (j : ℕ) (u : Coordinates n) (w : ℝ) : Coordinates n :=
  fromPartialSums n (fun k => if k < j then 0 else partialSum u k - w)

theorem partialSum_deformationPieceVelocity {n j k : ℕ} (hj : 0 < j) (hk : k ≤ n)
    (u : Coordinates n) (w : ℝ) :
    partialSum (deformationPieceVelocity j u w) k = if k < j then 0 else partialSum u k - w := by
  rw [deformationPieceVelocity, partialSum_fromPartialSums _ hk]
  simp only [ite_eq_left hj, sub_zero]

theorem hasDerivAt_deformationPiece {n : ℕ} (a : Coordinates n) (j : ℕ)
    {b : ℝ → Coordinates n} {u : Coordinates n} {y : ℝ → ℝ} {w t : ℝ}
    (hb : HasDerivAt b u t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => deformationPiece a (b s) j (y s)) (deformationPieceVelocity j u w) t := by
  have hh (k : ℕ) : HasDerivAt (fun s => if k < j then partialSum a k else partialSum (b s) k - y s)
      (if k < j then 0 else partialSum u k - w) t := by
    by_cases hk : k < j
    · simpa only [ite_eq_left hk] using hasDerivAt_const t (partialSum a k)
    · simp only [ite_eq_right hk]
      exact (hasDerivAt_partialSum hb k).sub hy
  simp only [deformationPiece_eq_fromPartialSums]
  exact hasDerivAt_pi.2 fun i => (hh (i.val + 1)).sub (hh i.val)

theorem takeSuffix_deformationPiece {n j k : ℕ} (a b : Coordinates n) (y : ℝ) (hk : k ≤ n)
    (hj : j ≤ n - k) : takeSuffix (deformationPiece a b j y) hk = takeSuffix b hk := by
  funext i
  let p : Fin n := ⟨n - k + i.val, by have := i.isLt; omega⟩
  have hp : j < p.val + 1 := by dsimp [p]; omega
  change deformationPiece a b j y p = b p
  simp only [deformationPiece, ite_eq_right (not_lt_of_ge hp.le), ite_eq_right hp.ne']

/-- The coefficient of the variation associated with a proper, nonempty
prefix of length `i.val + 1`. -/
def faceWeight {n : ℕ} (b : Coordinates (n + 1)) (i : Fin n) : ℝ :=
  (Nat.choose (n + 1) (i.val + 1) : ℝ) * Q (takeSuffix b (Nat.sub_le (n + 1) (i.val + 1)))

/-- First variation on one piece of the deformation. This also gives the
one-sided formula for the piece at either endpoint. -/
theorem hasDerivAt_deformationDeficiencyPiece {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) {b : ℝ → Coordinates (n + 1)} {u : Coordinates (n + 1)}
    {y : ℝ → ℝ} {w t : ℝ} (hb : HasDerivAt b u t) (hy : HasDerivAt y w t)
    (hord : OrderedDeformation a (b t)) (j : Fin (n + 1))
    (hpiece : y t ∈ Icc (deformationLoss a (b t) j.val) (deformationLoss a (b t) (j.val + 1))) :
    HasDerivAt (fun s => eval (deformationPiece a (b s) (j.val + 1) (y s)) (dPolynomial (n + 1)))
      ((partialSum u (n + 1) - w) * Q (deformedList a (b t) (y t)) +
        ∑ i : Fin n, faceWeight (b t) i * (partialSum u (n + 1) - partialSum u (i.val + 1)) *
          D (takePrefix (deformedList a (b t) (y t)) (Nat.succ_le_succ i.isLt.le))) t := by
  let c := deformedList a (b t) (y t)
  have hc : c = deformationPiece a (b t) (j.val + 1) (y t) :=
    deformedList_eq_piece hord (Nat.succ_pos _) j.isLt ⟨hpiece.1, hpiece.2⟩
  have hsort : Sorted c :=
    (strictlySorted_deformedList ha' hord ((deformationLoss_nonneg hord j.isLt.le).trans hpiece.1)).sorted
  have hd := hasDerivAt_dPolynomial (hasDerivAt_deformationPiece a (j.val + 1) hb hy) (hc ▸ hsort)
  rw [← hc, partialSum_deformationPieceVelocity (Nat.succ_pos _) le_rfl, ite_eq_right (not_lt_of_ge j.isLt)] at hd
  convert hd using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : j.val ≤ i.val
  · have htail := takeSuffix_deformationPiece a (b t) (y t) (Nat.sub_le (n + 1) (i.val + 1))
      (j := j.val + 1) (by have := i.isLt; omega)
    have hilt : ¬ i.val + 1 < j.val + 1 := by omega
    rw [faceWeight, partialSum_deformationPieceVelocity (Nat.succ_pos _) (Nat.succ_le_succ i.isLt.le),
      ite_eq_right hilt]
    have ht : takeSuffix c (Nat.sub_le (n + 1) (i.val + 1)) =
        takeSuffix (b t) (Nat.sub_le (n + 1) (i.val + 1)) := hc.trans rfl ▸ htail
    change _ = (_ * Q (takeSuffix c (Nat.sub_le (n + 1) (i.val + 1)))) * _ * _
    rw [ht]
    ring
  · have hi : i.val + 1 ≤ n + 1 := Nat.succ_le_succ i.isLt.le
    have hj' : i.val + 1 ≤ j.val := by omega
    have hm := (strictMonoOn_deformationLoss hord).monotoneOn (mem_Iic.2 hi) (mem_Iic.2 j.isLt.le) hj'
    have hz : D (takePrefix c (Nat.succ_le_succ i.isLt.le)) = 0 :=
      deformed_prefix_D_eq_zero ha hord hi (Nat.succ_pos _) (hm.trans hpiece.1)
    change _ * D (takePrefix c (Nat.succ_le_succ i.isLt.le)) =
      _ * D (takePrefix c (Nat.succ_le_succ i.isLt.le)) * _
    simp only [hz, mul_zero, zero_mul]

private theorem hasDerivAt_deformationDeficiencyPiece_height {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hb : OrderedDeformation a b) (j : Fin (n + 1)) {y : ℝ}
    (hy : y ∈ Icc (deformationLoss a b j.val) (deformationLoss a b (j.val + 1))) :
    HasDerivAt (fun s => eval (deformationPiece a b (j.val + 1) s) (dPolynomial (n + 1)))
      (-Q (deformedList a b y)) y := by
  have hz (k : ℕ) : partialSum (0 : Coordinates (n + 1)) k = 0 := by simp [partialSum]
  have h := hasDerivAt_deformationDeficiencyPiece ha ha' (hasDerivAt_const y b) (hasDerivAt_id y) hb j hy
  simp only [id_eq, hz, zero_sub, sub_self, mul_zero, zero_mul, neg_mul, one_mul] at h
  simpa only [Finset.sum_const_zero, add_zero] using h

theorem hasDerivAt_deformed_D {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hb : OrderedDeformation a b) (j : Fin (n + 1)) {y : ℝ}
    (hy : y ∈ Ioo (deformationLoss a b j.val) (deformationLoss a b (j.val + 1))) :
    HasDerivAt (fun z => D (deformedList a b z)) (-Q (deformedList a b y)) y := by
  apply (hasDerivAt_deformationDeficiencyPiece_height ha ha' hb j (Ioo_subset_Icc_self hy)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  have hc := deformedList_eq_piece hb (Nat.succ_pos j.val) j.isLt ⟨hz.1.le, hz.2.le⟩
  rw [← hc, eval_dPolynomial _ (strictlySorted_deformedList ha' hb
    ((deformationLoss_nonneg hb j.isLt.le).trans hz.1.le)).sorted]

private theorem integral_eq_endpoint_of_piece_deriv {n : ℕ} {a b : Coordinates n}
    (hb : OrderedDeformation a b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hderiv : ∀ (j : Fin n) (y : ℝ), y ∈ Ioo (deformationLoss a b j.val) (deformationLoss a b (j.val + 1)) →
      HasDerivAt g (f y) y) :
    (∫ y in 0..deformationLoss a b n, f y) = g (deformationLoss a b n) - g 0 := by
  have hle (j : ℕ) (hj : j < n) : deformationLoss a b j ≤ deformationLoss a b (j + 1) :=
    ((strictMonoOn_deformationLoss hb) (mem_Iic.2 hj.le) (mem_Iic.2 hj) (Nat.lt_succ_self _)).le
  have hsub (j : ℕ) (hj : j < n) :
      Icc (deformationLoss a b j) (deformationLoss a b (j + 1)) ⊆ Ici 0 :=
    fun _ hy => (deformationLoss_nonneg hb hj.le).trans hy.1
  have hint (j : ℕ) (hj : j < n) :
      IntervalIntegrable f volume (deformationLoss a b j) (deformationLoss a b (j + 1)) :=
    (hf.mono (hsub j hj)).intervalIntegrable_of_Icc (hle j hj)
  calc
    _ = ∑ j ∈ Finset.range n, ∫ y in deformationLoss a b j..deformationLoss a b (j + 1), f y := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hint, deformationLoss_zero]
    _ = ∑ j ∈ Finset.range n, (g (deformationLoss a b (j + 1)) - g (deformationLoss a b j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      replace hj : j < n := Finset.mem_range.1 hj
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hle j hj) (hg.mono (hsub j hj))
        (hderiv ⟨j, hj⟩) (hint j hj)
    _ = _ := by
      rw [Finset.sum_range_sub (fun j => g (deformationLoss a b j))]
      simp [deformationLoss_zero]

private theorem calibrated_D_eq_zero {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) : D a = 0 :=
  ha.2 (n + 1) (Nat.succ_pos _) le_rfl

theorem Q_pos_of_strictlySorted {n : ℕ} {a : Coordinates (n + 1)} (ha : StrictlySorted a) :
    0 < Q a := by
  by_cases hn : 0 < n
  · refine Q_pos hn ha.sorted ⟨0, Fin.last n, ha.2 ?_⟩
    exact hn
  · have hn0 : n = 0 := by omega
    subst n
    rw [Q_one (ha.1 0).le]
    exact zero_lt_one

theorem deformed_D_eq_integral_Q {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hb : OrderedDeformation a b) :
    D b = ∫ y in 0..deformationLoss a b (n + 1), Q (deformedList a b y) := by
  have hQ := continuousOn_deformedList_comp ha' hb (continuousOn_Q_sorted (n + 1))
  have hD := continuousOn_deformedList_comp ha' hb (continuousOn_D_sorted (n + 1))
  have hneg : ContinuousOn (fun y => -Q (deformedList a b y)) (Ici 0) := hQ.neg
  have h := integral_eq_endpoint_of_piece_deriv hb hneg hD (hasDerivAt_deformed_D ha ha' hb)
  rw [intervalIntegral.integral_neg, deformedList_zero hb, deformedList_eq_base_of_ge hb le_rfl,
    calibrated_D_eq_zero ha, zero_sub] at h
  exact (neg_inj.mp h).symm

theorem deformed_D_pos {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hb : OrderedDeformation a b) : 0 < D b := by
  rw [deformed_D_eq_integral_Q ha ha' hb]
  have hL := deformationLoss_pos hb (j := n + 1) le_rfl (Nat.succ_pos _)
  apply intervalIntegral.integral_pos hL
    ((continuousOn_deformedList_comp ha' hb (continuousOn_Q_sorted (n + 1))).mono fun _ hy => hy.1)
  · exact fun y hy => (Q_pos_of_strictlySorted (strictlySorted_deformedList ha' hb hy.1.le)).le
  · exact ⟨0, ⟨le_rfl, hL.le⟩, Q_pos_of_strictlySorted (strictlySorted_deformedList ha' hb le_rfl)⟩

/-- The integration by parts identity used to rescale the path equation at zero. -/
theorem integral_deformed_D_eq_moment_Q {n : ℕ} {a b : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) (hb : OrderedDeformation a b) :
    (∫ y in 0..deformationLoss a b (n + 1), D (deformedList a b y)) =
      ∫ y in 0..deformationLoss a b (n + 1), y * Q (deformedList a b y) := by
  have hQ := continuousOn_deformedList_comp ha' hb (continuousOn_Q_sorted (n + 1))
  have hD := continuousOn_deformedList_comp ha' hb (continuousOn_D_sorted (n + 1))
  have hQ' : ContinuousOn (fun y => y * Q (deformedList a b y)) (Ici 0) :=
    continuous_id.continuousOn.mul hQ
  have hs : ContinuousOn (fun y => D (deformedList a b y) - y * Q (deformedList a b y)) (Ici 0) :=
    hD.sub hQ'
  have hp : ContinuousOn (fun y => y * D (deformedList a b y)) (Ici 0) :=
    continuous_id.continuousOn.mul hD
  have h := integral_eq_endpoint_of_piece_deriv hb hs hp
    (fun j y hy => by
      have hd := (hasDerivAt_id y).mul (hasDerivAt_deformed_D ha ha' hb j hy)
      change HasDerivAt (fun s => s * D (deformedList a b s))
        (1 * D (deformedList a b y) + y * -Q (deformedList a b y)) y at hd
      simpa only [one_mul, mul_neg, sub_eq_add_neg] using hd)
  have hL := deformationLoss_nonneg hb (j := n + 1) le_rfl
  have hintD : IntervalIntegrable (fun y => D (deformedList a b y)) volume 0 (deformationLoss a b (n + 1)) :=
    (hD.mono fun (_ : ℝ) (hy : _ ∈ Icc 0 (deformationLoss a b (n + 1))) => hy.1).intervalIntegrable_of_Icc hL
  have hintQ : IntervalIntegrable (fun y => y * Q (deformedList a b y)) volume 0 (deformationLoss a b (n + 1)) :=
    (hQ'.mono fun (_ : ℝ) (hy : _ ∈ Icc 0 (deformationLoss a b (n + 1))) => hy.1).intervalIntegrable_of_Icc hL
  rw [intervalIntegral.integral_sub hintD hintQ, deformedList_eq_base_of_ge hb le_rfl,
    calibrated_D_eq_zero ha, mul_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.1 h

theorem phi_one_entry {a b : Coordinates 1} (ha : Calibrated a) (ha' : StrictlySorted a)
    (hb : OrderedDeformation a b) (t : ℝ) :
    Phi a t b = (b 0 - a 0)^2 / 2 - t^2 := by
  rw [Phi, deformationIntegral, integral_deformed_D_eq_moment_Q ha ha' hb, P_one b (hb.1.1 0).le, mul_one]
  have hL : deformationLoss a b 1 = b 0 - a 0 := by simp [deformationLoss, partialSum]
  have he : (∫ y in 0..deformationLoss a b 1, y * Q (deformedList a b y)) =
      ∫ y in 0..deformationLoss a b 1, y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (deformationLoss_nonneg hb le_rfl)]
    intro y hy
    change y * Q (deformedList a b y) = y
    rw [Q_one ((strictlySorted_deformedList ha' hb hy.1).1 0).le, mul_one]
  rw [he, integral_id, hL]
  norm_num

private theorem intervalIntegrable_deformationLoss {n : ℕ} {a b : Coordinates n}
    (hb : OrderedDeformation a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {j k : ℕ} (hj : j ≤ k) (hk : k ≤ n) :
    IntervalIntegrable f volume (deformationLoss a b j) (deformationLoss a b k) := by
  have hL := (strictMonoOn_deformationLoss hb).monotoneOn (mem_Iic.2 (hj.trans hk)) (mem_Iic.2 hk) hj
  have hsub : Icc (deformationLoss a b j) (deformationLoss a b k) ⊆ Ici 0 :=
    fun _ hy => (deformationLoss_nonneg hb (hj.trans hk)).trans hy.1
  exact (hf.mono hsub).intervalIntegrable_of_Icc hL

private theorem continuousOn_deformed_prefix_D {n k : ℕ} {a b : Coordinates n} (ha : StrictlySorted a)
    (hb : OrderedDeformation a b) (hk : k ≤ n) :
    ContinuousOn (fun y => D (takePrefix (deformedList a b y) hk)) (Ici 0) := by
  simp only [deformedList_takePrefix]
  have ha' : StrictlySorted (takePrefix a hk) :=
    ⟨fun i => ha.1 (Fin.castLE hk i), fun _ _ hij => ha.2 hij⟩
  exact continuousOn_deformedList_comp ha' (orderedDeformation_takePrefix hb hk) (continuousOn_D_sorted k)

private theorem integral_deformed_prefix_D {n k : ℕ} {a b : Coordinates n} (ha : Calibrated a)
    (ha' : StrictlySorted a) (hb : OrderedDeformation a b) (hk : k ≤ n) (hk0 : 0 < k) :
    (∫ y in 0..deformationLoss a b n, D (takePrefix (deformedList a b y) hk)) =
      deformationIntegral (takePrefix a hk) (takePrefix b hk) := by
  let f (y : ℝ) := D (takePrefix (deformedList a b y) hk)
  have hf : ContinuousOn f (Ici 0) := continuousOn_deformed_prefix_D ha' hb hk
  have hle := (strictMonoOn_deformationLoss hb).monotoneOn (mem_Iic.2 hk) (mem_Iic.2 le_rfl) hk
  have hzero : ∫ y in deformationLoss a b k..deformationLoss a b n, f y = 0 := by
    rw [← intervalIntegral.integral_zero (a := deformationLoss a b k) (b := deformationLoss a b n)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hle]
    exact fun y hy => deformed_prefix_D_eq_zero ha hb hk hk0 hy.1
  have hfirst := intervalIntegrable_deformationLoss hb hf (Nat.zero_le k) hk
  have hlast := intervalIntegrable_deformationLoss hb hf hk le_rfl
  rw [deformationLoss_zero] at hfirst
  change (∫ y in 0..deformationLoss a b n, f y) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hlast, hzero, add_zero]
  simp only [f, deformedList_takePrefix, deformationIntegral, deformationLoss, partialSum_takePrefix _ hk le_rfl]

theorem hasDerivAt_deformationIntegral {n : ℕ} {a : Coordinates (n + 1)}
    (ha : Calibrated a) (ha' : StrictlySorted a) {b : ℝ → Coordinates (n + 1)} {u : Coordinates (n + 1)} {t : ℝ}
    (hb : HasDerivAt b u t) (hord : OrderedDeformation a (b t)) :
    HasDerivAt (fun s => deformationIntegral a (b s))
      (partialSum u (n + 1) * D (b t) + ∑ i : Fin n, faceWeight (b t) i *
        (partialSum u (n + 1) - partialSum u (i.val + 1)) *
        deformationIntegral (takePrefix a (Nat.succ_le_succ i.isLt.le))
          (takePrefix (b t) (Nat.succ_le_succ i.isLt.le))) t := by
  let L (s : ℝ) (j : ℕ) := deformationLoss a (b s) j
  let F (k : ℕ) := D (deformedList a (b t) (L t k)) * partialSum u k
  let W (i : Fin n) := faceWeight (b t) i * (partialSum u (n + 1) - partialSum u (i.val + 1))
  let G (y : ℝ) := partialSum u (n + 1) * Q (deformedList a (b t) y) +
    ∑ i : Fin n, W i * D (takePrefix (deformedList a (b t) y) (Nat.succ_le_succ i.isLt.le))
  let p (j : Fin (n + 1)) := deformationDeficiencyPolynomial a (j.val + 1)
  have hL (j : ℕ) : HasDerivAt (fun s => L s j) (partialSum u j) t := by
    exact (hasDerivAt_partialSum hb j).sub_const (partialSum a j)
  have hp (j : Fin (n + 1)) :
      HasDerivAt (fun s => ∫ y in L s j.val..L s (j.val + 1), (p j).eval₂ (eval (b s)) y)
        ((∫ y in L t j.val..L t (j.val + 1), G y) + (F (j.val + 1) - F j.val)) t := by
    have hle : L t j.val ≤ L t (j.val + 1) :=
      (strictMonoOn_deformationLoss hord (mem_Iic.2 j.isLt.le) (mem_Iic.2 j.isLt) (Nat.lt_succ_self _)).le
    have heval (y : ℝ) (hy : y ∈ Icc (L t j.val) (L t (j.val + 1))) :
        (p j).eval₂ (eval (b t)) y = D (deformedList a (b t) y) := by
      have hnonneg := (deformationLoss_nonneg hord j.isLt.le).trans hy.1
      change (deformationDeficiencyPolynomial a (j.val + 1)).eval₂ (eval (b t)) y = _
      rw [eval_deformationDeficiencyPolynomial,
        ← deformedList_eq_piece hord (Nat.succ_pos _) j.isLt ⟨hy.1, hy.2⟩,
        eval_dPolynomial _ (strictlySorted_deformedList ha' hord hnonneg).sorted]
    have hd := hasDerivAt_integral_polynomial (p j) hb (hL j.val) (hL (j.val + 1)) (g := G) (fun y hy => by
      rw [uIcc_of_le hle] at hy
      have h := hasDerivAt_deformationDeficiencyPiece ha ha' hb (hasDerivAt_const t y) hord j hy
      simpa only [p, G, W, sub_zero, eval_deformationDeficiencyPolynomial] using h)
    rw [heval _ ⟨hle, le_rfl⟩, heval _ ⟨le_rfl, hle⟩] at hd
    exact hd
  have hNear : ∀ᶠ s in 𝓝 t, OrderedDeformation a (b s) :=
    hb.continuousAt.tendsto ((isOpen_orderedDeformation a).mem_nhds hord)
  have hGeo : (fun s => ∑ j : Fin (n + 1), ∫ y in L s j.val..L s (j.val + 1), (p j).eval₂ (eval (b s)) y)
      =ᶠ[𝓝 t] fun s => deformationIntegral a (b s) := by
    filter_upwards [hNear] with s hs
    rw [← eval_deformationIntegralPolynomial ha' hs]
    simp only [L, p, deformationIntegralPolynomial, map_sum, eval_integralPolynomial, eval_deformationLossPolynomial]
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hp j)).congr_of_eventuallyEq hGeo.symm
  have hC (i : Fin n) : ContinuousOn (fun y =>
      W i * D (takePrefix (deformedList a (b t) y) (Nat.succ_le_succ i.isLt.le))) (Ici 0) :=
    continuousOn_const.mul (continuousOn_deformed_prefix_D ha' hord _)
  have hCq : ContinuousOn (fun y => partialSum u (n + 1) * Q (deformedList a (b t) y)) (Ici 0) :=
    continuousOn_const.mul (continuousOn_deformedList_comp ha' hord (continuousOn_Q_sorted (n + 1)))
  have hCs : ContinuousOn (fun y => ∑ i : Fin n,
      W i * D (takePrefix (deformedList a (b t) y) (Nat.succ_le_succ i.isLt.le))) (Ici 0) :=
    continuousOn_finsetSum _ fun i _ => hC i
  have hCG : ContinuousOn G (Ici 0) := hCq.add hCs
  have hsum : (∑ j : Fin (n + 1), ∫ y in L t j.val..L t (j.val + 1), G y) =
      ∫ y in 0..L t (n + 1), G y := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ y in L t j..L t (j + 1), G y),
      intervalIntegral.sum_integral_adjacent_intervals
        (fun j hj => intervalIntegrable_deformationLoss hord hCG (Nat.le_succ j) hj)]
    simp only [L, deformationLoss_zero]
  have hbound : (∑ j : Fin (n + 1), (F (j.val + 1) - F j.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => F (j + 1) - F j), Finset.sum_range_sub]
    simp only [F, L, partialSum_zero, mul_zero, sub_zero, deformedList_eq_base_of_ge hord le_rfl,
      calibrated_D_eq_zero ha, zero_mul]
  rw [Finset.sum_add_distrib, hsum, hbound, add_zero] at h
  have hint (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) : IntervalIntegrable f volume 0 (L t (n + 1)) := by
    simpa only [deformationLoss_zero] using intervalIntegrable_deformationLoss hord hf (Nat.zero_le (n + 1)) le_rfl
  have hIntegral : (∫ y in 0..L t (n + 1), G y) = partialSum u (n + 1) * D (b t) +
      ∑ i : Fin n, W i * deformationIntegral (takePrefix a (Nat.succ_le_succ i.isLt.le))
        (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)) := by
    unfold G L
    rw [intervalIntegral.integral_add (hint _ hCq) (hint _ hCs), intervalIntegral.integral_const_mul,
      ← deformed_D_eq_integral_Q ha ha' hord, intervalIntegral.integral_finsetSum (fun i _ => hint _ (hC i))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul,
      integral_deformed_prefix_D ha ha' hord (Nat.succ_le_succ i.isLt.le) (Nat.succ_pos _)]
  rw [hIntegral] at h
  exact h

/-- The derivative of the weighted deficiency in Lemma 4.3(ii). -/
theorem hasDerivAt_phi {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {b : ℝ → Coordinates (n + 1)} {u : Coordinates (n + 1)} {τ : ℝ → ℝ} {v t : ℝ}
    (hb : HasDerivAt b u t) (hτ : HasDerivAt τ v t) (hord : OrderedDeformation a (b t)) :
    HasDerivAt (fun s => Phi a (τ s) (b s))
      (partialSum u (n + 1) * D (b t) - 2 * τ t * v * P (b t) +
        ∑ i : Fin n, faceWeight (b t) i * (partialSum u (n + 1) - partialSum u (i.val + 1)) *
          Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) (τ t)
            (takePrefix (b t) (Nat.succ_le_succ i.isLt.le))) t := by
  let W (i : Fin n) := faceWeight (b t) i * (partialSum u (n + 1) - partialSum u (i.val + 1))
  have hNear : ∀ᶠ s in 𝓝 t, OrderedDeformation a (b s) :=
    hb.continuousAt.tendsto ((isOpen_orderedDeformation a).mem_nhds hord)
  have hP : HasDerivAt (fun s => P (b s)) (∑ i : Fin n, W i *
      P (takePrefix (b t) (Nat.succ_le_succ i.isLt.le))) t := by
    convert hasDerivAt_P hb (hNear.mono fun _ h => h.1.sorted) using 1
    apply Finset.sum_congr rfl
    intro i _
    unfold W faceWeight
    ring
  have hp : HasDerivAt (fun s => (τ s) ^ 2) (2 * τ t * v) t := by
    have h := hτ.pow 2
    norm_num at h
    exact h
  have hd := (hasDerivAt_deformationIntegral ha ha' hb hord).sub (hp.mul hP)
  change HasDerivAt (fun s => deformationIntegral a (b s) - (τ s)^2 * P (b s)) _ t
  convert hd using 1
  simp only [Phi]
  change _ + (∑ i : Fin n, W i * _) = (_ + ∑ i : Fin n, W i * _) - (_ + τ t ^ 2 * ∑ i : Fin n, W i * _)
  rw [Finset.mul_sum]
  have he : (∑ i : Fin n, W i *
      (deformationIntegral (takePrefix a (Nat.succ_le_succ i.isLt.le))
        (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)) -
        τ t ^ 2 * P (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)))) =
      ∑ i : Fin n, (W i * deformationIntegral (takePrefix a (Nat.succ_le_succ i.isLt.le))
        (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)) -
        τ t ^ 2 * (W i * P (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)))) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, Finset.sum_sub_distrib]
  ring

theorem hasDerivAt_phi_last {n : ℕ} {a b : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    (hb : OrderedDeformation a b) (t : ℝ)
    (hprev : ∀ i : Fin n, Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t
      (takePrefix b (Nat.succ_le_succ i.isLt.le)) = 0) :
    HasDerivAt (fun s : ℝ => Phi a t (b + s • Pi.single (Fin.last n) (1 : ℝ))) (D b) 0 := by
  let e : Coordinates (n + 1) := Pi.single (Fin.last n) (1 : ℝ)
  have hd : HasDerivAt (fun s : ℝ => b + s • e) e 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add b)
  have h0 : b + (0 : ℝ) • e = b := by rw [zero_smul, add_zero]
  have h := hasDerivAt_phi ha ha' hd (hasDerivAt_const 0 t) (h0.symm ▸ hb)
  have he : partialSum e (n + 1) = 1 := by
    simp only [e, partialSum_single, Fin.val_last, Nat.lt_succ_self, ite_true]
  simp only [h0, he, hprev, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero, one_mul] at h
  exact h

theorem hasDerivAt_phi_snoc {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {b : Coordinates n} {c t : ℝ} (hord : OrderedDeformation a (Fin.snoc b c))
    (hprev : ∀ i : Fin n, Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t
      (takePrefix (Fin.snoc b c) (Nat.succ_le_succ i.isLt.le)) = 0) :
    HasDerivAt (fun r : ℝ => Phi a t (Fin.snoc b r)) (D (Fin.snoc b c)) c := by
  have hShift (r : ℝ) : @Fin.snoc n (fun _ => ℝ) b r = Fin.snoc b c + (r - c) • Pi.single (Fin.last n) (1 : ℝ) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [smul_eq_mul]
    | cast i => simp [Fin.castSucc_ne_last]
  have hLast : HasDerivAt
      (fun s : ℝ => Phi a t (Fin.snoc b c + s • Pi.single (Fin.last n) (1 : ℝ))) (D (Fin.snoc b c))
      ((fun r : ℝ => r - c) c) := by
    simpa only [sub_self] using hasDerivAt_phi_last ha ha' hord t hprev
  have hinner : HasDerivAt (fun r : ℝ => r - c) 1 c := (hasDerivAt_id c).sub_const c
  have h := hLast.comp (h := fun r : ℝ => r - c) c hinner
  simp only [Function.comp_def, mul_one] at h
  convert h using 1
  exact funext fun r => congrArg (Phi a t) (hShift r)

theorem motion_of_phi_zero {n : ℕ} {a : Coordinates (n + 1)} (ha : Calibrated a) (ha' : StrictlySorted a)
    {b : ℝ → Coordinates (n + 1)} {u : Coordinates (n + 1)} {t : ℝ}
    (hb : HasDerivAt b u t) (hord : OrderedDeformation a (b t))
    (hzero : ∀ᶠ s in 𝓝 t, Phi a s (b s) = 0)
    (hprev : ∀ i : Fin n, Phi (takePrefix a (Nat.succ_le_succ i.isLt.le)) t
      (takePrefix (b t) (Nat.succ_le_succ i.isLt.le)) = 0) :
    partialSum u (n + 1) * D (b t) = 2 * t * P (b t) := by
  have h := hasDerivAt_phi ha ha' hb (hasDerivAt_id t) hord
  simp only [id_eq, hprev, mul_zero, Finset.sum_const_zero, add_zero, mul_one] at h
  exact sub_eq_zero.1 (h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero))

end

end SJA
