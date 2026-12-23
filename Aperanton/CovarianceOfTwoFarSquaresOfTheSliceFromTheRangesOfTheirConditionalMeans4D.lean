/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D

/-!
# The covariance of two far squares of the slice from the ranges of their conditional means

Namespace `Aperanton.CovarianceOfTwoFarSquares4D`.

## The statement it supplies
On a slice with sides at least three, for SU(2) with a weight of the planes that is continuous
and positive. A link `e` is far from a square `p` (`FarLink p e`) when no square that holds a
link of `p` holds `e`.

* `listInt_update_of_free`: the integral over a list of links of a function free of a link is
  free of that link.
* `sqE_update_of_far`, `condList_sq_update_of_far`: THE MEAN OF A SQUARE, THE LINKS OFF IT
  GIVEN, DOES NOT READ A FAR LINK.
* `abs_cov_far_squares`: THE COVARIANCE OF TWO FAR SQUARES. If the mean of `ψ` of the holonomy
  of `p`, the links off `p` given, stays within `ω` of `c`, the same for `ψ'`, `p'`, `ω'`, `c'`,
  and every link of `p'` is far from `p`, then with `q` the integral of the weight of the slice
  and `⟨f⟩` the integral of `f` against it:
  `|q ⟨ψ_p ψ'_p'⟩ − ⟨ψ_p⟩ ⟨ψ'_p'⟩| ≤ 2 ω ω' q²`.
* `su2_abs_cov_far_squares_second`: at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice
  of even sides at least three, for the characters of two squares of which one is far from the
  other: `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 2 (0.18185)² q²`.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the sums over pairs of the squares of the
covariances of the characters of the closed walks of four links under the weight of the slice;
this is the bound of the entries of two squares that share no neighbouring square.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CovarianceOfTwoFarSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_square_mean_bounds_second)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. A far link, and the mean of a square that does not read it -/

/-- A link `e` is far from the square `p`: no square that holds a link of `p` holds `e`. -/
def FarLink (p : Plaquette3D M) (e : Link3D M) : Prop :=
  ∀ (q : Plaquette3D M) (i : Fin 4), q ∈ starSet (plaqLinks3D p i) → ∀ k, plaqLinks3D q k ≠ e

theorem FarLink.ne_link {p : Plaquette3D M} {e : Link3D M} (h : FarLink p e) (i : Fin 4) :
    plaqLinks3D p i ≠ e :=
  h p i (mem_starSet.mpr ⟨i, rfl⟩) i

omit [∀ a, NeZero (M a)] in
/-- The integral over a list of links of a function free of a link is free of that link. -/
theorem listInt_update_of_free (l : List (Link3D M)) {F : (Link3D M → SU2Group) → ℝ}
    {e : Link3D M}
    (hF : ∀ (V : Link3D M → SU2Group) (x : SU2Group), F (Function.update V e x) = F V)
    (V : Link3D M → SU2Group) (x : SU2Group) :
    listInt SU2Group l F (Function.update V e x) = listInt SU2Group l F V := by
  induction l generalizing V with
  | nil => exact hF V x
  | cons a l ih =>
    change ∫ y, listInt SU2Group l F (Function.update (Function.update V e x) a y)
        ∂(probHaar SU2Group) =
      ∫ y, listInt SU2Group l F (Function.update V a y) ∂(probHaar SU2Group)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hae : a = e
    · subst hae
      change listInt SU2Group l F (Function.update (Function.update V a x) a y) =
        listInt SU2Group l F (Function.update V a y)
      rw [Function.update_idem]
    · change listInt SU2Group l F (Function.update (Function.update V e x) a y) =
        listInt SU2Group l F (Function.update V a y)
      rw [Function.update_comm (Ne.symm hae), ih]

/-- The integral over the four links of a square against its outer factors does not read a
far link. -/
theorem sqE_update_of_far (w : Plane4 → SU2Group → ℝ) (p : Plaquette3D M) (φ : SU2Group → ℝ)
    {e : Link3D M} (he : FarLink p e) (V : Link3D M → SU2Group) (x : SU2Group) :
    sqE SU2Group w p φ (Function.update V e x) = sqE SU2Group w p φ V := by
  unfold sqE
  refine listInt_update_of_free (sqLinks p) (fun V' x' ↦ ?_) V x
  have hhol : ∀ q : Plaquette3D M, (∀ k, plaqLinks3D q k ≠ e) →
      plaquetteHolonomy3D (Function.update V' e x') q = plaquetteHolonomy3D V' q := by
    intro q hq
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hq 0), Function.update_of_ne (hq 1),
      Function.update_of_ne (hq 2), Function.update_of_ne (hq 3)]
  have hout : ∀ i : Fin 4, outerW w p i (Function.update V' e x') = outerW w p i V' := by
    intro i
    unfold outerW
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [hhol q (he q i (mem_outerSet.mp hq).2)]
  simp only [hhol p he.ne_link, hout]

/-- **The mean of a function of the holonomy of a square, the links off the square given, does
not read a far link.** -/
theorem condList_sq_update_of_far (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (ψ : SU2Group → ℝ) {e : Link3D M}
    (he : FarLink p e) (V : Link3D M → SU2Group) (x : SU2Group) :
    condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p))
        (Function.update V e x) =
      condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V := by
  rw [condList_sq_eq SU2Group hM3 hpos p ψ, condList_sq_eq SU2Group hM3 hpos p ψ,
    sqE_update_of_far w p _ he, sqE_update_of_far w p _ he]

/-! ## Section 2. Integrals against a weight -/

theorem abs_wint_le {W g : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (hW0 : ∀ V, 0 ≤ W V) (hg : Continuous g) {B : ℝ} (hB : ∀ V, |g V| ≤ B) :
    |∫ V, g V * W V ∂(sliceHaar3D SU2Group M)| ≤
      B * ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦ |g V * W V|)
      (sliceHaar3D SU2Group M) :=
    ((hg.mul hW).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦ B * W V) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : ∀ V : Link3D M → SU2Group, |g V * W V| ≤ B * W V := fun V ↦ by
    rw [abs_mul, abs_of_nonneg (hW0 V)]
    exact mul_le_mul_of_nonneg_right (hB V) (hW0 V)
  calc |∫ V, g V * W V ∂(sliceHaar3D SU2Group M)|
      ≤ ∫ V, |g V * W V| ∂(sliceHaar3D SU2Group M) := abs_integral_le_integral_abs
    _ ≤ ∫ V, B * W V ∂(sliceHaar3D SU2Group M) := integral_mono i1 i2 hb
    _ = B * ∫ V, W V ∂(sliceHaar3D SU2Group M) := integral_const_mul _ _

theorem wint_sub_const {W g : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (hg : Continuous g) (c : ℝ) :
    ∫ V, (g V - c) * W V ∂(sliceHaar3D SU2Group M) =
      ∫ V, g V * W V ∂(sliceHaar3D SU2Group M) -
        c * ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦ g V * W V) (sliceHaar3D SU2Group M) :=
    (hg.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦ c * W V) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_sub i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change (g V - c) * W V = g V * W V - c * W V
  ring

theorem wint_sub_mul_sub {W a b : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (ha : Continuous a) (hb : Continuous b) (c c' : ℝ) :
    ∫ V, (a V - c) * (b V - c') * W V ∂(sliceHaar3D SU2Group M) =
      ∫ V, a V * b V * W V ∂(sliceHaar3D SU2Group M) -
          c' * ∫ V, a V * W V ∂(sliceHaar3D SU2Group M) -
          c * ∫ V, b V * W V ∂(sliceHaar3D SU2Group M) +
        c * c' * ∫ V, W V ∂(sliceHaar3D SU2Group M) := by
  have h1 : ∫ V, (a V - c) * ((b V - c') * W V) ∂(sliceHaar3D SU2Group M) =
      ∫ V, a V * ((b V - c') * W V) ∂(sliceHaar3D SU2Group M) -
        c * ∫ V, (b V - c') * W V ∂(sliceHaar3D SU2Group M) :=
    wint_sub_const (W := fun V ↦ (b V - c') * W V) ((hb.sub continuous_const).mul hW) ha c
  have h2 : ∫ V, (b V - c') * (a V * W V) ∂(sliceHaar3D SU2Group M) =
      ∫ V, b V * (a V * W V) ∂(sliceHaar3D SU2Group M) -
        c' * ∫ V, a V * W V ∂(sliceHaar3D SU2Group M) :=
    wint_sub_const (W := fun V ↦ a V * W V) (ha.mul hW) hb c'
  have h3 := wint_sub_const hW hb c'
  have e1 : ∫ V, (a V - c) * (b V - c') * W V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (a V - c) * ((b V - c') * W V) ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change (a V - c) * (b V - c') * W V = (a V - c) * ((b V - c') * W V)
      ring)
  have e2 : ∫ V, a V * ((b V - c') * W V) ∂(sliceHaar3D SU2Group M) =
      ∫ V, (b V - c') * (a V * W V) ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change a V * ((b V - c') * W V) = (b V - c') * (a V * W V)
      ring)
  have e3 : ∫ V, b V * (a V * W V) ∂(sliceHaar3D SU2Group M) =
      ∫ V, a V * b V * W V ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change b V * (a V * W V) = a V * b V * W V
      ring)
  rw [e1, h1, e2, h2, e3, h3]
  ring

/-- The arithmetic of the two centred forms. -/
theorem cov_alg {q I12 I1 I2 c c' ω ω' : ℝ} (hq : 0 ≤ q)
    (hS : |I12 - c * I2 - c' * I1 + c' * c * q| ≤ ω' * ω * q) (hA : |I1 - c * q| ≤ ω * q)
    (hB : |I2 - c' * q| ≤ ω' * q) : |q * I12 - I1 * I2| ≤ 2 * ω * ω' * q ^ 2 := by
  obtain ⟨s1, s2⟩ := abs_le.mp hS
  obtain ⟨a1, a2⟩ := abs_le.mp hA
  obtain ⟨b1, b2⟩ := abs_le.mp hB
  have pA : 0 ≤ ω * q - (I1 - c * q) := by linarith
  have nA : 0 ≤ ω * q + (I1 - c * q) := by linarith
  have pB : 0 ≤ ω' * q - (I2 - c' * q) := by linarith
  have nB : 0 ≤ ω' * q + (I2 - c' * q) := by linarith
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg pA nB, mul_nonneg nA pB, mul_le_mul_of_nonneg_left s1 hq]
  · nlinarith [mul_nonneg pA pB, mul_nonneg nA nB, mul_le_mul_of_nonneg_left s2 hq]

/-! ## Section 3. The covariance of two far squares -/

/-- **The covariance of two far squares.** If the mean of `ψ` of the holonomy of `p`, the links
off `p` given, stays within `ω` of `c`, the mean of `ψ'` of the holonomy of `p'` within `ω'` of
`c'`, and every link of `p'` is far from `p`, then
`|q ⟨ψ_p ψ'_p'⟩ − ⟨ψ_p⟩ ⟨ψ'_p'⟩| ≤ 2 ω ω' q²`, with `q` the integral of the weight of the slice
and `⟨f⟩` the integral of `f` against it. -/
theorem abs_cov_far_squares (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g) (p p' : Plaquette3D M)
    {ψ ψ' : SU2Group → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (hfar : ∀ i, FarLink p (plaqLinks3D p' i)) {c ω c' ω' : ℝ}
    (hm : ∀ V, |condList SU2Group w (sqLinks p)
      (fun V ↦ ψ (plaquetteHolonomy3D V p)) V - c| ≤ ω)
    (hm' : ∀ V, |condList SU2Group w (sqLinks p')
      (fun V ↦ ψ' (plaquetteHolonomy3D V p')) V - c'| ≤ ω') :
    |(∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, ψ (plaquetteHolonomy3D V p) * ψ' (plaquetteHolonomy3D V p') *
            spatW SU2Group w V ∂(sliceHaar3D SU2Group M) -
        (∫ V, ψ (plaquetteHolonomy3D V p) * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V
            ∂(sliceHaar3D SU2Group M)| ≤
      2 * ω * ω' * (∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group w V :=
    continuous_spatW SU2Group hw
  have hW0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hX : Continuous fun V : Link3D M → SU2Group ↦ ψ (plaquetteHolonomy3D V p) :=
    hψ.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ ψ' (plaquetteHolonomy3D V p') :=
    hψ'.comp (continuous_plaquetteHolonomy3D SU2Group p')
  have hmc := continuous_condList SU2Group hw hpos (sqLinks p) hX
  have hmc' := continuous_condList SU2Group hw hpos (sqLinks p') hX'
  have hX'free : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      ψ' (plaquetteHolonomy3D (Function.update V e x) p') =
        ψ' (plaquetteHolonomy3D V p') := by
    intro e he V x
    obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
    have hne : ∀ k, plaqLinks3D p' k ≠ plaqLinks3D p i := fun k ↦ ((hfar k).ne_link i).symm
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hne 0), Function.update_of_ne (hne 1),
      Function.update_of_ne (hne 2), Function.update_of_ne (hne 3)]
  have hmfree : ∀ e ∈ sqLinks p', ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p))
          (Function.update V e x) =
        condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V := by
    intro e he V x
    obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
    exact condList_sq_update_of_far hM3 hpos p ψ (hfar i) V x
  -- the tower law, four times
  have t1 := integral_condList SU2Group hw hpos (sqLinks p) hX hX' hX'free
  have t2 := integral_condList SU2Group hw hpos (sqLinks p') hX' hmc hmfree
  have t3 := integral_condList SU2Group hw hpos (sqLinks p) hX
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have t4 := integral_condList SU2Group hw hpos (sqLinks p') hX'
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at t3 t4
  have e12 : ∫ V, condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
        ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) =
      ∫ V, ψ' (plaquetteHolonomy3D V p') *
        condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
        spatW SU2Group w V ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
          ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V =
        ψ' (plaquetteHolonomy3D V p') *
          condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
          spatW SU2Group w V
      ring)
  rw [t1, e12, t2, t3, t4]
  -- the centred forms
  have hkey := wint_sub_mul_sub hW hmc' hmc c' c
  have hA := wint_sub_const hW hmc c
  have hB := wint_sub_const hW hmc' c'
  have hω' : 0 ≤ ω' := (abs_nonneg _).trans (hm' fun _ ↦ 1)
  have hq : 0 ≤ ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := integral_nonneg hW0
  have bS : |∫ V, (condList SU2Group w (sqLinks p')
          (fun V ↦ ψ' (plaquetteHolonomy3D V p')) V - c') *
        (condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V - c) *
        spatW SU2Group w V ∂(sliceHaar3D SU2Group M)| ≤
      ω' * ω * ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) :=
    abs_wint_le hW hW0 ((hmc'.sub continuous_const).mul (hmc.sub continuous_const))
      fun V ↦ by
        change |(condList SU2Group w (sqLinks p') (fun V ↦ ψ' (plaquetteHolonomy3D V p')) V - c') *
          (condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V - c)| ≤ ω' * ω
        rw [abs_mul]
        exact mul_le_mul (hm' V) (hm V) (abs_nonneg _) hω'
  have bA : |∫ V, (condList SU2Group w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V - c) *
        spatW SU2Group w V ∂(sliceHaar3D SU2Group M)| ≤
      ω * ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) :=
    abs_wint_le hW hW0 (hmc.sub continuous_const) hm
  have bB : |∫ V, (condList SU2Group w (sqLinks p')
          (fun V ↦ ψ' (plaquetteHolonomy3D V p')) V - c') *
        spatW SU2Group w V ∂(sliceHaar3D SU2Group M)| ≤
      ω' * ∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M) :=
    abs_wint_le hW hW0 (hmc'.sub continuous_const) hm'
  rw [hkey] at bS
  rw [hA] at bA
  rw [hB] at bB
  exact cov_alg hq bS bA bB

/-- **The covariance of the characters of two far squares on the window of the second rung.**
For SU(2) at Wilson's weight with `0.48890 ≤ β ≤ 0.48892` on a slice of even sides at least
three: `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 2 (0.18185)² q²` when every link of `p'` is far from
`p`. -/
theorem su2_abs_cov_far_squares_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M)
    (hfar : ∀ i, FarLink p (plaqLinks3D p' i)) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      2 * (18185 / 100000) * (18185 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hb : ∀ (r : Plaquette3D M) (V : Link3D M → SU2Group),
      |condList SU2Group (wilsonP χ β) (sqLinks r)
        (fun V ↦ χ (plaquetteHolonomy3D V r)) V - 45345 / 100000| ≤ 18185 / 100000 := by
    intro r V
    obtain ⟨b1, b2, _, _⟩ := su2_square_mean_bounds_second hM hM3 hβ1 hβ2 r V
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_cov_far_squares hM3 (fun q ↦ continuous_wilsonP β q) (fun _ _ ↦ Real.exp_pos _)
    p p' (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    hfar (hb p) (hb p')

end

end Aperanton.CovarianceOfTwoFarSquares4D
