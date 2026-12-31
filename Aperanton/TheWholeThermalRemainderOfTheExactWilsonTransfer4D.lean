import Aperanton.ThePositiveEigenfunctionOfTheExactWilsonLayer4D
import Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D

/-!
# The full thermal excess and the positive wave

The Schur estimate uses the positive wave as a weight. Subtracting a
strictly positive multiple of its projection gives finite-volume
contraction on the complement. Subtracting the entire projection gives
a different estimate, in terms of the physical periodic mass. The
normalized partition function lies between exp(A/2) and exp(A), with
A evaluated at the short time and exactly the same spatial sizes.
-/

noncomputable section

open MeasureTheory Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
open Aperanton.FreeAndPeriodicCylinderBoundsForTheRetainedWilsonTrace4D
  (energy_upper evolve_iterate)
open Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D
  (integral_affinity_sq wilson_integral_affinity_sq wilsonStarts wilsonAffinity)

namespace Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D

section Kernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ} {v : X → ℝ} {l : ℝ}

omit [SecondCountableTopology X] in
private theorem row_schur (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 ≤ w x y)
    (hv : Continuous v) (hv₀ : ∀ x, 0 < v x) (hl : 0 < l)
    (he : ∀ x, evolve μ w v x = l * v x) {f : X → ℝ} (hf : Continuous f) (x : X) :
    evolve μ w f x ^ 2 ≤ l * v x * evolve μ w (fun y ↦ f y ^ 2 / v y) x := by
  let g := fun y ↦ f y ^ 2 / v y
  have hg : Continuous g := (hf.pow 2).div hv (fun y ↦ (hv₀ y).ne')
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  have hi {u : X → ℝ} (hu : Continuous u) : Integrable (fun y ↦ w x y * u y) μ :=
    integrable_of_continuous_compact μ (hx.mul hu)
  have h (a c : ℝ) : 2 * a * c * evolve μ w f x ≤
      c ^ 2 * evolve μ w v x + a ^ 2 * evolve μ w g x := by
    unfold evolve
    erw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi hv).const_mul _) ((hi hg).const_mul _)]
    refine integral_mono ((hi hf).const_mul _)
      (((hi hv).const_mul _).add ((hi hg).const_mul _)) fun y ↦ ?_
    change 2 * a * c * (w x y * f y) ≤
      c ^ 2 * (w x y * v y) + a ^ 2 * (w x y * (f y ^ 2 / v y))
    have hy := hv₀ y
    field_simp
    linarith only [mul_nonneg (hp x y) (sq_nonneg (c * v y - a * f y))]
  have hh := h (l * v x) (evolve μ w f x)
  rw [he] at hh
  apply (mul_le_mul_iff_right₀ (mul_pos hl (hv₀ x))).mp
  unfold g at hh
  linarith only [hh]

/-- Maximality in squared norm for all continuous real waves. -/
theorem schur (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 ≤ w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv₀ : ∀ x, 0 < v x) (hl : 0 < l)
    (he : ∀ x, evolve μ w v x = l * v x) {f : X → ℝ} (hf : Continuous f) :
    energy μ (evolve μ w f) ≤ l ^ 2 * energy μ f := by
  let g := fun y ↦ f y ^ 2 / v y
  have hg : Continuous g := (hf.pow 2).div hv (fun y ↦ (hv₀ y).ne')
  calc
    _ ≤ ∫ x, l * (v x * evolve μ w g x) ∂μ := by
      refine integral_mono (integrable_of_continuous_compact μ ((evolve_cont μ hw hf).pow 2))
        ((integrable_of_continuous_compact μ (hv.mul (evolve_cont μ hw hg))).const_mul l)
        fun x ↦ ?_
      exact (row_schur μ hw hp hv hv₀ hl he hf x).trans_eq (mul_assoc _ _ _)
    _ = _ := by
      rw [integral_const_mul, symmetry μ hw hs hv hg]
      have hh (x) : evolve μ w v x * g x = l * f x ^ 2 := by
        rw [he, mul_assoc, show v x * g x = f x ^ 2 from mul_div_cancel₀ _ (hv₀ x).ne']
      simp_rw [hh, integral_const_mul]
      rw [← mul_assoc, ← sq]
      rfl

def subtractMode (w : X → X → ℝ) (v : X → ℝ) (c : ℝ) (x y : X) : ℝ :=
  w x y - c * v x * v y

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem subtract_cont (hw : Continuous (Function.uncurry w)) (hv : Continuous v) (c : ℝ) :
    Continuous (Function.uncurry (subtractMode w v c)) :=
  hw.sub ((continuous_const.mul (hv.comp continuous_fst)).mul (hv.comp continuous_snd))

omit [SecondCountableTopology X] in
theorem subtract_evolve (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (c : ℝ) {f : X → ℝ} (hf : Continuous f) (x : X) :
    evolve μ (subtractMode w v c) f x =
      evolve μ w f x - c * v x * ∫ y, v y * f y ∂μ := by
  have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
  unfold evolve
  erw [← integral_const_mul, ← integral_sub (integrable_of_continuous_compact μ (hx.mul hf))
    ((integrable_of_continuous_compact μ (hv.mul hf)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [subtractMode, Pi.mul_apply]
  ring

/-- This is a strict absolute gap at each fixed cutoff. The witness may
depend on the whole kernel. -/
theorem finite_contraction (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv₀ : ∀ x, 0 < v x)
    (hn : energy μ v = 1) (hl : 0 < l) (he : ∀ x, evolve μ w v x = l * v x) :
    ∃ r : ℝ, 0 < r ∧ r < l ∧ ∀ f : X → ℝ, Continuous f → (∫ x, v x * f x ∂μ) = 0 →
      energy μ (evolve μ w f) ≤ r ^ 2 * energy μ f := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let a (p : X × X) := w p.1 p.2 / (v p.1 * v p.2)
  have ha : Continuous a := hw.div ((hv.comp continuous_fst).mul (hv.comp continuous_snd))
    (fun p ↦ (mul_pos (hv₀ p.1) (hv₀ p.2)).ne')
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ha.continuousOn
  have hap : 0 < a p := div_pos (hp _ _) (mul_pos (hv₀ _) (hv₀ _))
  let c := min (l / 2) (a p)
  have hc : 0 < c := lt_min (by positivity) hap
  have hl' : c < l := (min_le_left _ _).trans_lt (by linarith)
  have hk (x y) : 0 ≤ subtractMode w v c x y := by
    have h : c ≤ a (x,y) := (min_le_right _ _).trans (hmin (Set.mem_univ _))
    rw [subtractMode, mul_assoc]
    exact sub_nonneg.mpr ((le_div_iff₀ (mul_pos (hv₀ x) (hv₀ y))).mp h)
  have hs' (x y) : subtractMode w v c x y = subtractMode w v c y x := by
    unfold subtractMode
    rw [hs x y]
    ring
  have he' (x) : evolve μ (subtractMode w v c) v x = (l-c) * v x := by
    have hvv : (∫ y, v y * v y ∂μ) = 1 := by simp_rw [← sq]; exact hn
    rw [subtract_evolve μ hw hv c hv, hvv, he, mul_one, sub_mul]
  refine ⟨l-c, sub_pos.mpr hl', sub_lt_self _ hc, fun f hf ho ↦ ?_⟩
  have heq : evolve μ (subtractMode w v c) f = evolve μ w f := by
    funext x
    rw [subtract_evolve μ hw hv c hf, ho, mul_zero, sub_zero]
  rw [← heq]
  exact schur μ (subtract_cont hw hv c) hk hs' hv hv₀ (sub_pos.mpr hl') he' hf

/-- Exact squared Hilbert-Schmidt mass after subtracting the normalized wave. -/
theorem remainder_mass (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = l * v x) :
    mass μ (subtractMode w v l) = mass μ w - l ^ 2 := by
  have hrow (x) : energy μ (subtractMode w v l x) = energy μ (w x) - l ^ 2 * v x ^ 2 := by
    have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    have hi : Integrable (fun y ↦ w x y ^ 2) μ := integrable_of_continuous_compact μ (hx.pow 2)
    have hj : Integrable (fun y ↦ w x y * v y) μ := integrable_of_continuous_compact μ (hx.mul hv)
    have hk : Integrable (fun y ↦ v y ^ 2) μ := integrable_of_continuous_compact μ (hv.pow 2)
    calc
      _ = energy μ (w x) - 2 * (l * v x) * evolve μ w v x +
          (l * v x) ^ 2 * energy μ v := by
        unfold energy evolve
        erw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub hi (hj.const_mul _),
          ← integral_add (hi.sub (hj.const_mul _)) (hk.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [subtractMode, Pi.sub_apply]
        ring
      _ = _ := by rw [he, hn]; ring
  rw [← rows_total μ (subtract_cont hw hv l), ← rows_total μ hw]
  simp_rw [hrow]
  erw [integral_sub (integrable_of_continuous_compact μ (rows_cont μ hw))
    ((integrable_of_continuous_compact μ (hv.pow 2)).const_mul _), integral_const_mul]
  change _ - l ^ 2 * energy μ v = _
  rw [hn, mul_one]

/-- The entire excess pays for any signed wave, with the actual vacuum removed. -/
theorem remainder_bound (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = l * v x)
    {f : X → ℝ} (hf : Continuous f) (ho : (∫ x, v x * f x ∂μ) = 0) :
    energy μ (evolve μ w f) ≤ (mass μ w - l ^ 2) * energy μ f := by
  have h := energy_upper μ (subtract_cont hw hv l) hf
  have heq : evolve μ (subtractMode w v l) f = evolve μ w f := by
    funext x
    rw [subtract_evolve μ hw hv l hf, ho, mul_zero, sub_zero]
  rwa [heq, remainder_mass μ hw hv hn he] at h

theorem doubled_ceiling (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv₀ : ∀ x, 0 < v x) (hl : 0 < l)
    (he : ∀ x, evolve μ w v x = l * v x) :
    mass μ (joinSlabs μ w w) ≤ l ^ 2 * mass μ w := by
  rw [← rows_total μ (join_cont μ hw), ← rows_total μ hw, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_compact μ (rows_cont μ (join_cont μ hw)))
    ((integrable_of_continuous_compact μ (rows_cont μ hw)).const_mul _) fun x ↦ ?_
  have heq : joinSlabs μ w w x = evolve μ w (w x) := by
    funext y
    unfold joinSlabs evolve
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hs z y, mul_comm])
  change energy μ (joinSlabs μ w w x) ≤ l ^ 2 * energy μ (w x)
  rw [heq]
  exact schur μ hw (fun x y ↦ (hp x y).le) hs hv hv₀ hl he
    (hw.comp (continuous_const.prodMk continuous_id))

/-- Both inequalities have the same two normalizers. -/
theorem thermal_bounds (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv₀ : ∀ x, 0 < v x)
    (hn : energy μ v = 1) (hl : 0 < l) (he : ∀ x, evolve μ w v x = l * v x)
    {A : ℝ} (hA : mass μ (joinSlabs μ w w) / mass μ w ^ 2 = Real.exp (-A)) :
    Real.exp (A / 2) ≤ mass μ w / l ^ 2 ∧ mass μ w / l ^ 2 ≤ Real.exp A := by
  have hm := mass_pos μ hw hp
  have h₁ := capture_square μ hw hp hs hv
  have h₂ := doubled_ceiling μ hw hp hs hv hv₀ hl he
  have h₃ : energy μ (evolve μ w v) = l ^ 2 := by
    unfold energy
    simp_rw [he, mul_pow, integral_const_mul]
    change l ^ 2 * energy μ v = _
    rw [hn, mul_one]
  rw [capture, h₃, hn, mul_one, hA, Real.exp_neg, div_pow, ← one_div,
    div_le_div_iff₀ (by positivity) (Real.exp_pos A)] at h₁
  have ha := Real.exp_pos A
  rw [Real.exp_neg, ← one_div, div_eq_div_iff (by positivity) ha.ne', one_mul] at hA
  constructor
  · rw [le_div_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) hm.le,
      mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    linarith only [h₁]
  · rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hA, mul_le_mul_of_nonneg_right h₂ ha.le]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem power_wave (he : ∀ x, evolve μ w v x = l * v x) (n : ℕ) (x : X) :
    (evolve μ w)^[n] v x = l ^ n * v x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, ← he]
    unfold evolve
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change w x y * (evolve μ w)^[n] v y = _
      rw [ih, mul_left_comm])

theorem slab_wave (hw : Continuous (Function.uncurry w)) (hv : Continuous v)
    (he : ∀ x, evolve μ w v x = l * v x) (m : ℕ) (x : X) :
    evolve μ (slab μ w m) v x = l ^ (m + 1) * v x := by
  rw [← evolve_iterate μ hw hv m]
  exact power_wave μ he _ _

/-- Deflate each row before composing. A bound using the unsubtracted
Hilbert-Schmidt mass would lose the square of the excited remainder. -/
theorem doubled_remainder (hw : Continuous (Function.uncurry w))
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v)
    (hn : energy μ v = 1) (he : ∀ x, evolve μ w v x = l * v x) :
    mass μ (joinSlabs μ w w) - (l ^ 2) ^ 2 ≤ (mass μ w - l ^ 2) ^ 2 := by
  let r := subtractMode w v l
  let j := joinSlabs μ w w
  let s := subtractMode j v (l ^ 2)
  have hr : Continuous (Function.uncurry r) := subtract_cont hw hv l
  have hj := join_cont μ hw
  have hc : Continuous (Function.uncurry s) := subtract_cont hj hv _
  have hje (x) : evolve μ j v x = l ^ 2 * v x := by
    rw [show j = joinSlabs μ w w from rfl, ← evolve_twice μ hw hv]
    exact power_wave μ he 2 x
  have hro (x) : (∫ y, v y * r x y ∂μ) = 0 := by
    have hrx (y) : v y * r x y = r x y * v y := mul_comm _ _
    have hvv : (∫ y, v y * v y ∂μ) = 1 := by simp_rw [← sq]; exact hn
    simp_rw [hrx]
    change evolve μ (subtractMode w v l) v x = _
    rw [subtract_evolve μ hw hv l hv, he, hvv, mul_one, sub_self]
  have hrow (x) : evolve μ w (r x) = s x := by
    have hx : Continuous (w x) := hw.comp (continuous_const.prodMk continuous_id)
    funext y
    change evolve μ w (r x) y = joinSlabs μ w w x y - l ^ 2 * v x * v y
    have heq : joinSlabs μ w w x y = evolve μ w (w x) y := by
      unfold joinSlabs evolve
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; rw [hs z y, mul_comm])
    rw [heq]
    calc
      _ = evolve μ w (w x) y - l * v x * evolve μ w v y := by
        have hy : Continuous (w y) := hw.comp (continuous_const.prodMk continuous_id)
        unfold evolve
        erw [← integral_const_mul, ← integral_sub (integrable_of_continuous_compact μ (hy.mul hx))
          ((integrable_of_continuous_compact μ (hy.mul hv)).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [r, subtractMode, Pi.mul_apply]
        ring
      _ = _ := by rw [he]; ring
  have hm : mass μ s ≤ (mass μ w - l ^ 2) * mass μ r := by
    rw [← rows_total μ hc, ← rows_total μ hr, ← integral_const_mul]
    refine integral_mono (integrable_of_continuous_compact μ (rows_cont μ hc))
      ((integrable_of_continuous_compact μ (rows_cont μ hr)).const_mul _) fun x ↦ ?_
    change energy μ (s x) ≤ (mass μ w - l ^ 2) * energy μ (r x)
    rw [← hrow]
    exact remainder_bound μ hw hv hn he (hr.comp (continuous_const.prodMk continuous_id)) (hro x)
  have hms : mass μ s = mass μ j - (l ^ 2) ^ 2 := remainder_mass μ hj hv hn hje
  have hmr : mass μ r = mass μ w - l ^ 2 := remainder_mass μ hw hv hn he
  rw [hms, hmr, ← sq] at hm
  exact hm

private theorem upper_algebra {H F y c u : ℝ} (hy : 0 < y)
    (h₁ : H / y ≤ c) (h₂ : H ^ 2 ≤ c * F) (h₃ : F - y ^ 2 ≤ (H - y) ^ 2)
    (hc : 0 ≤ c) (hd : c ≤ 2) (hu : 0 ≤ u) (hu' : u < 1)
    (ht : c * (1 + u ^ 2) < (1 + u) ^ 2) : H / y - 1 < u := by
  by_contra! h
  rw [div_le_iff₀ hy] at h₁
  have hg : (1 + u) * y ≤ H := (le_div_iff₀ hy).mp (by linarith)
  have hh : H ≤ 2 * y := h₁.trans (mul_le_mul_of_nonneg_right hd hy.le)
  have hl : 0 ≤ H + (1 + u) * y - c * (H - y + u * y) := by
    have he := mul_le_mul_of_nonneg_right hd
      (show 0 ≤ H - y + u * y by nlinarith only [hg, mul_nonneg hu hy.le])
    linarith only [he, hh, mul_lt_mul_of_pos_right hu' hy]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₃ hc,
    mul_lt_mul_of_pos_right ht (sq_pos_of_pos hy), mul_nonneg (sub_nonneg.mpr hg) hl]

/-- Numerical thresholds of the stopped Wilson comparison, with no mode
indexing and no identification of eigenvectors across crossings. -/
theorem strip_constants (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (hv : Continuous v) (hv₀ : ∀ x, 0 < v x)
    (hn : energy μ v = 1) (hl : 0 < l) (he : ∀ x, evolve μ w v x = l * v x)
    {A : ℝ} (hA : mass μ (joinSlabs μ w w) / mass μ w ^ 2 = Real.exp (-A)) :
    (A ≤ 0.1 → mass μ w / l ^ 2 - 1 < 0.052732) ∧
    (A ≤ 0.28 → mass μ w / l ^ 2 - 1 < 0.16602) ∧
    (0.28 ≤ A → 0.15027 < mass μ w / l ^ 2 - 1) := by
  have hh := thermal_bounds μ hw hp hs hv hv₀ hn hl he hA
  have hd := doubled_remainder μ hw hs hv hn he
  have hm := mass_pos μ hw hp
  have hj : 0 ≤ mass μ (joinSlabs μ w w) := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.exp_neg, ← one_div, div_eq_div_iff (by positivity) (Real.exp_pos A).ne',
    one_mul, mul_comm _ (Real.exp A)] at hA
  have hu {c : ℝ} (hc : Real.exp A ≤ c) :
      mass μ w ^ 2 ≤ c * mass μ (joinSlabs μ w w) :=
    hA.ge.trans (mul_le_mul_of_nonneg_right hc hj)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb : Real.exp A ≤ 1.105171 := by
      refine (Real.exp_le_exp.mpr h).trans ?_
      exact (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.1) (by norm_num) (n := 7)
        (by decide)).trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    exact upper_algebra (pow_pos hl 2) (hh.2.trans hb) (hu hb) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hb : Real.exp A ≤ 1.32313 := by
      refine (Real.exp_le_exp.mpr h).trans ?_
      exact (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.28) (by norm_num) (n := 7)
        (by decide)).trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    exact upper_algebra (pow_pos hl 2) (hh.2.trans hb) (hu hb) hd
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hb := (abs_le.mp (Real.exp_bound (by norm_num : |(0.14 : ℝ)| ≤ 1)
      (n := 7) (by decide))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have hf := (Real.exp_le_exp.mpr (show 0.14 ≤ A / 2 by linarith)).trans hh.1
    linarith only [hb, hf]

end Kernel

local notation "G" => SU2Group
variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (t : ℝ)
local notation "σ" => sliceHaar3D G S
local notation "K" => wilsonLayer su2GaugeCarrier t S

def normalizedCircle (l : ℝ) (m : ℕ) : ℝ :=
  wilsonPartition4D G su2GaugeCarrier.wilsonPlaq t (cons4 (2 * (m+1)) S) / l ^ (2 * (m+1))

theorem circle_eq (l : ℝ) (m : ℕ) :
    normalizedCircle S t l m =
      mass σ (wilsonSlab su2GaugeCarrier t S m) / (l ^ (m + 1)) ^ 2 := by
  rw [normalizedCircle, wilson_partition_eq_mass, mul_comm 2 (m+1), pow_mul]

/-- Arbitrary spatial aspect ratio. The two independent starts use the
short circle. The long one enters through the integral of squared affinity. -/
theorem wilson_thermal_bounds {v : (Link3D S → G) → ℝ} (hv : Continuous v)
    (hv₀ : ∀ x, 0 < v x) (hn : energy σ v = 1) {l : ℝ} (hl : 0 < l)
    (he : ∀ x, evolve σ K v x = l * v x) (m : ℕ) :
    let A := exactAxis0Defect G su2FundRep t (2 * (m + 1)) S
    Real.exp (A / 2) ≤ normalizedCircle S t l m ∧ normalizedCircle S t l m ≤ Real.exp A := by
  intro A
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hw := continuous_slab σ hc m
  have hp := slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hs := slab_symm σ hc (wilsonLayer_symm su2GaugeCarrier t S) m
  rw [circle_eq]
  exact thermal_bounds σ hw hp hs hv hv₀ hn (pow_pos hl _) (slab_wave σ hc hv he m)
    ((integral_affinity_sq σ hw hp).symm.trans
      (wilson_integral_affinity_sq su2GaugeCarrier t S m))

/-- The two normalized periodic traces at the same spatial volume.
No vacuum contribution is omitted in the full-period correction. -/
theorem circle_ratio {l : ℝ} (m : ℕ) :
    normalizedCircle S t l m ^ 2 =
      Real.exp (exactAxis0Defect G su2FundRep t (2 * (m+1)) S) *
        normalizedCircle S t l (m+m+1) := by
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hw := continuous_slab σ hc m
  have hp := slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hm := mass_pos σ hw hp
  have h := (integral_affinity_sq σ hw hp).symm.trans
    (wilson_integral_affinity_sq su2GaugeCarrier t S m)
  rw [join_slab σ hc, Real.exp_neg, ← one_div,
    div_eq_div_iff (by positivity) (Real.exp_pos _).ne', one_mul, mul_comm _ (Real.exp _)] at h
  rw [circle_eq, circle_eq, div_pow, ← mul_div_assoc]
  unfold wilsonSlab
  erw [h, show m + m + 1 + 1 = (m+1)*2 by omega, pow_mul]

theorem wilson_strip {v : (Link3D S → G) → ℝ} (hv : Continuous v)
    (hv₀ : ∀ x, 0 < v x) (hn : energy σ v = 1) {l : ℝ} (hl : 0 < l)
    (he : ∀ x, evolve σ K v x = l * v x) (m : ℕ) :
    let A := exactAxis0Defect G su2FundRep t (2 * (m + 1)) S
    let s := normalizedCircle S t l m - 1
    (A ≤ 0.1 → s < 0.052732) ∧ (A ≤ 0.28 → s < 0.16602) ∧ (0.28 ≤ A → 0.15027 < s) := by
  dsimp only
  rw [circle_eq]
  have hc := wilsonLayer_continuous su2GaugeCarrier t S
  have hw := continuous_slab σ hc m
  have hp := slab_pos σ hc (wilsonLayer_pos su2GaugeCarrier t S) m
  have hs := slab_symm σ hc (wilsonLayer_symm su2GaugeCarrier t S) m
  exact strip_constants σ hw hp hs hv hv₀ hn (pow_pos hl _) (slab_wave σ hc hv he m)
    ((integral_affinity_sq σ hw hp).symm.trans
      (wilson_integral_affinity_sq su2GaugeCarrier t S m))

open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D
  (pairChance scale wide high_excluded)

/-- The overlap test gives a sharp short-time bound retaining the entire
long-period factor, even when no bound for that factor is available. -/
theorem stopped_pair_bound (m : ℕ) {l : ℝ}
    (hp : Real.exp (-(0.0465 * scale m)) ≤ pairChance t m) :
    normalizedCircle (wide m) t l m ^ 2 ≤ Real.exp (0.1065 * scale m) *
      normalizedCircle (wide m) t l (m+m+1) := by
  rw [circle_ratio (wide m) t]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (high_excluded t m hp)) ?_
  rw [circle_eq]
  exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)

end Aperanton.TheWholeThermalRemainderOfTheExactWilsonTransfer4D
