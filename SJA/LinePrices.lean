module

public import SJA.Fibres
public import SJA.LineChargeNormalization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SJA.Faces
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace SJA

noncomputable section

/-- The points of a coordinate fibre, parametrized by the inserted height. -/
def fibrePoint {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n) (t : ℝ) : Coordinates (n + 1) :=
  @Fin.insertNth n (fun _ => ℝ) i t y

theorem dropCoordinate_fibrePoint {n : ℕ} (i : Fin (n + 1)) (y : Coordinates n) (t : ℝ) :
    dropCoordinate i (fibrePoint i y t) = y := by
  funext j
  exact @Fin.insertNth_apply_succAbove n (fun _ => ℝ) i t y j

theorem continuous_fibrePoint {X : Type*} [TopologicalSpace X] {n : ℕ}
    (i : Fin (n + 1)) {y : X → Coordinates n} {t : X → ℝ}
    (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun x => fibrePoint i (y x) (t x)) :=
  ht.finInsertNth i hy

/-- The charge cost at radius `r`, using the average of the profile on its prefix. -/
def lineCost {n : ℕ} (G : Coordinates (n + 1) → ℝ) (τ : ℝ) (i : Fin (n + 1))
    (y : Coordinates n) (r : ℝ) : ℝ :=
  τ / r + ∫ u in (0 : ℝ)..1, G (fibrePoint i y (u * r))

theorem lineCost_eq_div {n : ℕ} (G : Coordinates (n + 1) → ℝ) (τ : ℝ) (i : Fin (n + 1))
    (y : Coordinates n) {r : ℝ} (hr : 0 < r) :
    lineCost G τ i y r = (τ + (∫ t in 0..r, G (fibrePoint i y t))) / r := by
  unfold lineCost
  rw [intervalIntegral.integral_comp_mul_right (fun t => G (fibrePoint i y t)) hr.ne']
  simp only [zero_mul, one_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The minimum charge cost at the positive radii in the fibre. -/
def linePrice {n : ℕ} (a : Coordinates (n + 1)) (G : Coordinates (n + 1) → ℝ)
    (τ : ℝ) (i : Fin (n + 1)) (y : Coordinates n) : ℝ :=
  sInf (lineCost G τ i y '' Ioc 0 (fibreLength a y))

theorem continuousOn_fibre_profile {n : ℕ} {a : Coordinates (n + 1)} {G : Coordinates (n + 1) → ℝ}
    (hG : ContinuousOn G (K a)) {i : Fin (n + 1)} {y : Coordinates n}
    (hy : y ∈ dropCoordinate i '' K a) :
    ContinuousOn (fun t => G (fibrePoint i y t)) (Icc 0 (fibreLength a y)) := by
  apply hG.comp (continuous_fibrePoint i continuous_const continuous_id).continuousOn
  exact fun t ht => (mem_K_insertNth_iff hy t).2 ht

theorem exists_linePrice_minimizer {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {B τ : ℝ} {i : Fin (n + 1)} {y : Coordinates n}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B)
    (hy : y ∈ dropCoordinate i '' K a) :
    ∃ r ∈ Icc (τ / (τ / a 0 + B)) (fibreLength a y), r ∈ Ioc 0 (fibreLength a y) ∧
      linePrice a G τ i y = lineCost G τ i y r ∧
      ∀ s ∈ Ioc 0 (fibreLength a y), linePrice a G τ i y ≤ lineCost G τ i y s := by
  obtain ⟨r, hr, hr', hm⟩ := exists_min_line_charge_cost ha₀ (first_le_fibreLength ha hy) hτ
    (continuousOn_fibre_profile hG hy)
    (fun t ht => hGbound _ ((mem_K_insertNth_iff hy t).2 ht))
  have hcost : ∀ s ∈ Ioc 0 (fibreLength a y), lineCost G τ i y r ≤ lineCost G τ i y s := by
    intro s hs
    rw [lineCost_eq_div _ _ _ _ hr'.1, lineCost_eq_div _ _ _ _ hs.1]
    exact hm s hs
  have he : linePrice a G τ i y = lineCost G τ i y r := by
    have hmin : IsLeast (lineCost G τ i y '' Ioc 0 (fibreLength a y)) (lineCost G τ i y r) :=
      ⟨mem_image_of_mem _ hr', by rintro _ ⟨s, hs, rfl⟩; exact hcost s hs⟩
    exact hmin.csInf_eq
  exact ⟨r, hr, hr', he, he ▸ hcost⟩

theorem fibrePoint_mul_mem_K {n : ℕ} {a : Coordinates (n + 1)} {i : Fin (n + 1)}
    {y : Coordinates n} {r u : ℝ} (hy : y ∈ dropCoordinate i '' K a)
    (hr : r ∈ Ioc 0 (fibreLength a y)) (hu : u ∈ Icc (0 : ℝ) 1) :
    fibrePoint i y (u * r) ∈ K a :=
  (mem_K_insertNth_iff hy _).2
    ⟨mul_nonneg hu.1 hr.1.le, (mul_le_of_le_one_left hr.1.le hu.2).trans hr.2⟩

theorem continuousOn_fibre_average {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {i : Fin (n + 1)} {y : Coordinates n} {r : ℝ}
    (hG : ContinuousOn G (K a)) (hy : y ∈ dropCoordinate i '' K a)
    (hr : r ∈ Ioc 0 (fibreLength a y)) :
    ContinuousOn (fun u => G (fibrePoint i y (u * r))) (Icc (0 : ℝ) 1) :=
  hG.comp (continuous_fibrePoint i continuous_const (continuous_id.mul continuous_const)).continuousOn
    (fun _ => fibrePoint_mul_mem_K hy hr)

/-- Continuity of the averaging expression along any continuous family of
positive admissible radii and projected points. -/
theorem continuous_lineCost {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {n : ℕ} {a : Coordinates (n + 1)} {G : Coordinates (n + 1) → ℝ} {B : ℝ} (τ : ℝ)
    (i : Fin (n + 1)) {y : X → Coordinates n} {r : X → ℝ} (hy : Continuous y) (hr : Continuous r)
    (hyK : ∀ z, y z ∈ dropCoordinate i '' K a) (hrK : ∀ z, r z ∈ Ioc 0 (fibreLength a (y z)))
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B) :
    Continuous (fun z => lineCost G τ i (y z) (r z)) := by
  have hpt (z : X) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : fibrePoint i (y z) (u * r z) ∈ K a :=
    fibrePoint_mul_mem_K (hyK z) (hrK z) hu
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  unfold lineCost
  apply (continuous_const.div hr (fun z => (hrK z).1.ne')).add
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => B)
  · intro z
    rw [uIoc_of_le h0]
    apply (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    exact (continuousOn_fibre_average hG (hyK z) (hrK z)).mono Ioc_subset_Icc_self
  · intro z
    filter_upwards [] with u hu
    have hx := hGbound _ (hpt z (Ioc_subset_Icc_self (uIoc_of_le h0 ▸ hu)))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  · exact intervalIntegrable_const
  · filter_upwards [] with u hu
    exact hG.comp_continuous (continuous_fibrePoint i hy (continuous_const.mul hr))
      (fun z => hpt z (Ioc_subset_Icc_self (uIoc_of_le h0 ▸ hu)))

/-- Minimizing over a common compact parameter interval gives continuity on the
full projection, including its boundary. -/
theorem continuousOn_linePrice {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {B τ : ℝ} (i : Fin (n + 1))
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B) :
    ContinuousOn (linePrice a G τ i) (dropCoordinate i '' K a) := by
  let Y := dropCoordinate i '' K a
  let U := Icc (0 : ℝ) 1
  let d := τ / (τ / a 0 + B)
  let R (y : Y) (u : U) := d + u.val * (fibreLength a y.val - d)
  have hmin (y : Y) := exists_linePrice_minimizer ha ha₀ hτ hG hGbound y.property
  have hBa := hGbound a (mem_Perm_self ha).1
  have hd : 0 < d := div_pos hτ (add_pos_of_pos_of_nonneg (div_pos hτ ha₀) (hBa.1.trans hBa.2))
  have hdL (y : Y) : d ≤ fibreLength a y.val := by
    obtain ⟨r, hr, _⟩ := hmin y
    exact hr.1.trans hr.2
  have hR (y : Y) (u : U) : R y u ∈ Icc d (fibreLength a y.val) := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg u.property.1 (sub_nonneg.mpr (hdL y))), ?_⟩
    exact (add_le_add_right (mul_le_of_le_one_left (sub_nonneg.mpr (hdL y)) u.property.2) d).trans_eq
      (by ring)
  have hRsurj (y : Y) {s : ℝ} (hs : s ∈ Icc d (fibreLength a y.val)) : ∃ u : U, R y u = s := by
    by_cases he : fibreLength a y.val = d
    · have hs' : s = d := le_antisymm (he ▸ hs.2) hs.1
      exact ⟨⟨0, le_rfl, zero_le_one⟩, by simp [R, hs']⟩
    · have hpos : 0 < fibreLength a y.val - d := sub_pos.mpr (lt_of_le_of_ne (hdL y) (Ne.symm he))
      refine ⟨⟨(s - d) / (fibreLength a y.val - d), div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
        (div_le_one hpos).2 (sub_le_sub_right hs.2 d)⟩, ?_⟩
      dsimp only [R]
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
  let F (y : Y) (u : U) := lineCost G τ i y.val (R y u)
  have hc : Continuous (Function.uncurry F) := by
    apply continuous_lineCost τ i (continuous_subtypeVal.comp continuous_fst)
    · apply continuous_const.add
      exact (continuous_subtypeVal.comp continuous_snd).mul
        (((continuous_fibreLength a).comp (continuous_subtypeVal.comp continuous_fst)).sub
          continuous_const)
    · exact fun z => z.1.property
    · exact fun z => ⟨hd.trans_le (hR z.1 z.2).1, (hR z.1 z.2).2⟩
    · exact hG
    · exact hGbound
  have he (y : Y) : linePrice a G τ i y.val = sInf (F y '' univ) := by
    obtain ⟨r, hr, _, he, hle⟩ := hmin y
    obtain ⟨u, hu⟩ := hRsurj y hr
    have hleast : IsLeast (F y '' univ) (linePrice a G τ i y.val) := by
      refine ⟨⟨u, mem_univ _, ?_⟩, ?_⟩
      · change lineCost G τ i y.val (R y u) = linePrice a G τ i y.val
        rw [hu, he]
      · rintro _ ⟨v, _, rfl⟩
        exact hle (R y v) ⟨hd.trans_le (hR y v).1, (hR y v).2⟩
    exact hleast.csInf_eq.symm
  rw [continuousOn_iff_continuous_domRestrict]
  let : CompactSpace U := isCompact_iff_compactSpace.1 isCompact_Icc
  change Continuous (fun y : Y => linePrice a G τ i y.val)
  simp_rw [he]
  exact (isCompact_univ : IsCompact (univ : Set U)).continuous_sInf (f := F) hc

theorem linePrice_nonneg_le {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {B τ : ℝ} {i : Fin (n + 1)} {y : Coordinates n}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B)
    (hy : y ∈ dropCoordinate i '' K a) :
    0 ≤ linePrice a G τ i y ∧ linePrice a G τ i y ≤ τ / a 0 + B := by
  obtain ⟨r, _, hr, he, hm⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hy
  refine ⟨?_, ?_⟩
  · rw [he, lineCost]
    exact add_nonneg (div_nonneg hτ.le hr.1.le)
      (intervalIntegral.integral_nonneg zero_le_one (fun _ hu => (hGbound _ (fibrePoint_mul_mem_K hy hr hu)).1))
  · have h0 : a 0 ∈ Ioc 0 (fibreLength a y) := ⟨ha₀, first_le_fibreLength ha hy⟩
    refine (hm (a 0) h0).trans ?_
    unfold lineCost
    refine add_le_add le_rfl ?_
    have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuousOn_fibre_average hG hy h0).intervalIntegrable_of_Icc zero_le_one)
      (intervalIntegrable_const (c := B)) (fun _ hu => (hGbound _ (fibrePoint_mul_mem_K hy h0 hu)).2)
    simpa using hb

theorem linePrice_le_add_of_le_add {n : ℕ} {a : Coordinates (n + 1)}
    {G H : Coordinates (n + 1) → ℝ} {B τ C : ℝ} {i : Fin (n + 1)} {y : Coordinates n}
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ) (hy : y ∈ dropCoordinate i '' K a)
    (hG : ContinuousOn G (K a)) (hH : ContinuousOn H (K a))
    (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B) (hHbound : ∀ x ∈ K a, 0 ≤ H x ∧ H x ≤ B)
    (hle : ∀ x ∈ K a, G x ≤ H x + C) :
    linePrice a G τ i y ≤ linePrice a H τ i y + C := by
  obtain ⟨r, _, hr, he, _⟩ := exists_linePrice_minimizer ha ha₀ hτ hH hHbound hy
  obtain ⟨_, _, _, _, hm⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hy
  refine (hm r hr).trans ?_
  rw [he]
  unfold lineCost
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hg := (continuousOn_fibre_average hG hy hr).intervalIntegrable_of_Icc (μ := volume) h0
  have hh := (continuousOn_fibre_average hH hy hr).intervalIntegrable_of_Icc (μ := volume) h0
  have hc : IntervalIntegrable (fun _ => C) volume 0 1 := intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on h0 hg (hh.add hc)
    (fun _ hu => hle _ (fibrePoint_mul_mem_K hy hr hu))
  rw [intervalIntegral.integral_add hh hc] at hi
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi
  rw [add_assoc]
  exact add_le_add le_rfl hi

theorem monotoneOn_linePrice {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {B τ : ℝ} (i : Fin (n + 1))
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B)
    (hmono : MonotoneOn G (K a)) :
    MonotoneOn (linePrice a G τ i) (dropCoordinate i '' K a) := by
  intro y hy z hz hyz
  obtain ⟨r, _, hr, he, _⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hz
  obtain ⟨_, _, _, _, hm⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hy
  have hr' : r ∈ Ioc 0 (fibreLength a y) := ⟨hr.1, hr.2.trans (antitone_fibreLength a hyz)⟩
  refine (hm r hr').trans ?_
  rw [he]
  unfold lineCost
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  refine add_le_add le_rfl (intervalIntegral.integral_mono_on h0
    ((continuousOn_fibre_average hG hy hr').intervalIntegrable_of_Icc (μ := volume) h0)
    ((continuousOn_fibre_average hG hz hr).intervalIntegrable_of_Icc (μ := volume) h0) (fun u hu => ?_))
  refine hmono (fibrePoint_mul_mem_K hy hr' hu) (fibrePoint_mul_mem_K hz hr hu) ?_
  change ∀ j, fibrePoint i y (u * r) j ≤ fibrePoint i z (u * r) j
  rw [Fin.forall_iff_succAbove i]
  simpa only [fibrePoint, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    And.intro (le_rfl : u * r ≤ u * r) (fun j => hyz j)

theorem convexOn_linePrice {n : ℕ} {a : Coordinates (n + 1)}
    {G : Coordinates (n + 1) → ℝ} {B τ : ℝ} (i : Fin (n + 1))
    (ha : Sorted a) (ha₀ : 0 < a 0) (hτ : 0 < τ)
    (hG : ContinuousOn G (K a)) (hGbound : ∀ x ∈ K a, 0 ≤ G x ∧ G x ≤ B)
    (hconv : ConvexOn ℝ (K a) G) :
    ConvexOn ℝ (dropCoordinate i '' K a) (linePrice a G τ i) := by
  have hproj : Convex ℝ (dropCoordinate i '' K a) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    exact ⟨u • x + v • y, hconv.1 hx hy hu hv huv, rfl⟩
  refine ⟨hproj, ?_⟩
  intro y hy z hz u v hu hv huv
  obtain ⟨r, _, hr, he, _⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hy
  obtain ⟨s, _, hs, hf, _⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hz
  let w := u • y + v • z
  let q := u * r + v * s
  have hw : w ∈ dropCoordinate i '' K a := hproj hy hz hu hv huv
  obtain ⟨_, _, _, _, hm⟩ := exists_linePrice_minimizer ha ha₀ hτ hG hGbound hw
  have hq : q ∈ Ioc 0 (fibreLength a w) := by
    refine ⟨?_, ?_⟩
    · have hle : min r s ≤ q := by
        change min r s ≤ u * r + v * s
        calc
          min r s = u * min r s + v * min r s := by rw [← add_mul, huv, one_mul]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
      exact (lt_min hr.1 hs.1).trans_le hle
    · exact (add_le_add (mul_le_mul_of_nonneg_left hr.2 hu) (mul_le_mul_of_nonneg_left hs.2 hv)).trans
        ((concaveOn_fibreLength a).2 (mem_univ y) (mem_univ z) hu hv huv)
  change linePrice a G τ i w ≤ u * linePrice a G τ i y + v * linePrice a G τ i z
  refine (hm q hq).trans ?_
  rw [he, hf]
  have hrecip : τ / q ≤ u * (τ / r) + v * (τ / s) := by
    have hInv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (show r ∈ Ioi 0 from hr.1)
      (show s ∈ Ioi 0 from hs.1) hu hv huv
    change (u * r + v * s) ^ (-1 : ℤ) ≤ u * r ^ (-1 : ℤ) + v * s ^ (-1 : ℤ) at hInv
    simp only [zpow_neg, zpow_one] at hInv
    have h := mul_le_mul_of_nonneg_left hInv hτ.le
    simp only [q, div_eq_mul_inv]
    convert h using 1; ring
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hGy := (continuousOn_fibre_average hG hy hr).intervalIntegrable_of_Icc (μ := volume) h0
  have hGz := (continuousOn_fibre_average hG hz hs).intervalIntegrable_of_Icc (μ := volume) h0
  have hGw := (continuousOn_fibre_average hG hw hq).intervalIntegrable_of_Icc (μ := volume) h0
  have hint := intervalIntegral.integral_mono_on h0 hGw ((hGy.const_mul u).add (hGz.const_mul v))
    (fun t ht => ?_)
  · rw [intervalIntegral.integral_add (hGy.const_mul u) (hGz.const_mul v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    unfold lineCost
    linarith only [hrecip, hint]
  · have hp : fibrePoint i w (t * q) = u • fibrePoint i y (t * r) + v • fibrePoint i z (t * s) := by
      apply funext
      rw [Fin.forall_iff_succAbove i]
      constructor
      · simp only [fibrePoint, Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
        ring
      · intro k
        simp only [fibrePoint, Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, w]
    change G (fibrePoint i w (t * q)) ≤ u * G (fibrePoint i y (t * r)) + v * G (fibrePoint i z (t * s))
    rw [hp]
    exact hconv.2 (fibrePoint_mul_mem_K hy hr ht) (fibrePoint_mul_mem_K hz hs ht) hu hv huv

end

end SJA
