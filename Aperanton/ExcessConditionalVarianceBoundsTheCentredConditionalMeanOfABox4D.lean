/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
import Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

/-!
# The excess conditional variance bounds the centred conditional mean of a box

Namespace
`Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's expectation `ymExpect4D` on the torus, the conditional expectation `regionCondExpect` of
a set `P` of links given the links outside `P` (root 661), the copies `H (tilePull L t U)` of a
function `H` of the closed base tile at the tiles `t` of the side `L` (root 2292), and the
self-calibrating inequalities for one tile and for several tiles (root 2295).

## What it proves

1. `condTiltVar`: the variance of `H` under the conditional law given the links outside `P`,
   tilted by `a H`. `torusTiltVar`: the variance of `S` under Wilson's law tilted by `a S`.
   `excessCondVar`: the first for the copy of `H` at the tile `t`, less one over the number of the
   tiles times the second for the sum of all the copies. `centredCondMean`: the conditional mean
   of the copy less the mean of `H`. `calibratedLogMoment`: `condLogMoment - tileLogMoment`.
2. `condTiltVar_eq_iteratedDeriv`, `torusTiltVar_eq_iteratedDeriv`: the two variances are the
   second derivatives in `a` of the conditional logarithmic moment and of the logarithmic moment
   of the sum. `calibratedLogMoment_derivatives`: the calibrated logarithmic moment is `0` at
   `a = 0`, its slope there is the centred conditional mean, and its second derivative is the
   excess conditional variance.
3. `calibratedLogMoment_eq`: THE EXACT FORMULA

       calibratedLogMoment a W = a * centredCondMean W
         + ∫ r in 0..a, (a - r) * excessCondVar r W.

4. `ymExpect4D_indicator_exp_abs_centredCondMean_le`: ONE BOX. If `-C ≤ excessCondVar r W` for
   `|r| ≤ σ` at every configuration `W` of an event `E`, then

       ymExpect4D (1_E * exp (σ |centredCondMean|)) ≤ 2 exp (C σ ^ 2 / 2).

   `ymExpect4D_indicator_exp_sum_abs_centredCondMean_le`: SEVERAL BOXES. For a set `B` of tiles
   with regions apart as in root 2295, an event `E t`, a real `σ t ≥ 0` and a real `C t` each:
   on the intersection of the events the exponential moment of `∑ t ∈ B, σ t |centredCondMean t|`
   is at most `∏ t ∈ B, 2 exp (C t σ t ^ 2 / 2)`. No measurability of the events is asked.
5. `ymExpect4D_indicator_prod_abs_centredCondMean_le_sqrt`: with `σ t = 1 / √(C t)` the mean on
   the events of the product of the `|centredCondMean t|` is at most the product of the
   `2 exp (-1/2) √(C t)`: no factorial of the number of the boxes. For any `σ t > 0` see
   `ymExpect4D_indicator_prod_abs_centredCondMean_le`; for channels `X t` with
   `|X t| ≤ c t (σ t |centredCondMean t|) ^ ℓ t` see `ymExpect4D_indicator_prod_abs_channel_le`,
   with the factor `c t (ℓ t / e) ^ ℓ t * 2 exp (C t σ t ^ 2 / 2)` of the box `t`.
6. `neg_torusTiltVar_le_excessCondVar`: at every configuration the excess conditional variance is
   at least minus the variance for one tile of the sum of the copies under the tilted law of the
   torus; the conditional variance is not negative.

Statements 3 to 6 hold for every compact group, every continuous class function `s` with
`s u⁻¹ = s u`, every real coupling and every continuous `H`; 4 and 5 ask that `H` reads only the
closed base tile, and that every side of the torus is an even number of tiles.

## The row

`joint_weibull_mgf_product_moment_le` (root 610) turns a joint exponential moment into product
moments; statement 4 supplies such a moment from a bound of the variances. The moment bounds of
`ExponentialMomentsOfNestedMeansFromIncrementBounds4D` (root 1141) ask for bounds of the increments
of nested means and of their conditional variances from above; here one variance is bounded from
below, and no bound of `H` enters.

## The constants

For a constant function `H` the excess conditional variance and the centred conditional mean are
`0`, the left side of 4 is the weight of `E` and the right side is `2`. For a function with the
values `μ` and `-μ`, each with the weight one half, that the links outside `P` determine, the
conditional variance is `0`, the variance of the tilted law is at most `μ ^ 2`, so `C = μ ^ 2`:
the left side is `exp (σ μ)`, the right side `2 exp (σ ^ 2 μ ^ 2 / 2)`; at `σ μ = 1` they are
`2.72` and `3.30`.

## The controls

The same function of two values is the control of the sign: with `excessCondVar r W ≤ C` in the
place of `-C ≤ excessCondVar r W` the hypothesis holds with `C = 0` and the conclusion
`exp (σ μ) ≤ 2` fails for `σ μ = 1`.

## The field it works towards

The first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626), the exponential moment of the
centred annulus mean of the cell field on the spanning event; it is the premise `h2A` of root
1594, the end theorem. Statement 4 bounds an exponential moment of that kind from a lower bound
of one variance on the event.

## The proofs

The two logarithmic moments are cumulant functions of continuous functions on compact spaces,
analytic on the line. The formula is the fundamental theorem of calculus for
`r ↦ (a - r) g' r + g r`. Statement 4: `exp (σ |x|) ≤ exp (σ x) + exp (-σ x)`, the bound of
the second order `le_taylor_two_of_deriv2_le` (root 1474) for both signs, and root 2295 at `σ` and
at `-σ`; for several boxes the product of the sums is expanded over the signs. Statement 5:
`x ^ ℓ ≤ (ℓ / e) ^ ℓ exp x`.
-/

open Function MeasureTheory ProbabilityTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D

namespace Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D

noncomputable section

/-! ## Section 1. The cumulant function of a continuous function on a compact space -/

section Cumulant

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

theorem mem_interior_integrableExpSet (hX : Continuous X) (t : ℝ) :
    t ∈ interior (integrableExpSet X μ) := by
  have h : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall fun r ↦
    (Real.continuous_exp.comp (continuous_const.mul hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [h, interior_univ]
  exact Set.mem_univ t

theorem hasDerivAt_cgf (hX : Continuous X) (t : ℝ) :
    HasDerivAt (cgf X μ) (deriv (cgf X μ) t) t :=
  (analyticAt_cgf (mem_interior_integrableExpSet hX t)).differentiableAt.hasDerivAt

theorem hasDerivAt_deriv_cgf (hX : Continuous X) (t : ℝ) :
    HasDerivAt (deriv (cgf X μ)) (iteratedDeriv 2 (cgf X μ) t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (analyticAt_cgf (mem_interior_integrableExpSet hX t)).deriv.differentiableAt.hasDerivAt

theorem continuous_iteratedDeriv_two_cgf (hX : Continuous X) :
    Continuous (iteratedDeriv 2 (cgf X μ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact continuous_iff_continuousAt.mpr fun t ↦
    (analyticAt_cgf (mem_interior_integrableExpSet hX t)).deriv.deriv.continuousAt

end Cumulant

/-- Taylor's formula of the second order with the remainder as an integral. -/
theorem eq_add_integral_second {f f' f'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t)
    (h2 : ∀ t, HasDerivAt f' (f'' t) t) (hc : Continuous f'') (a : ℝ) :
    f a = f 0 + a * f' 0 + ∫ r in (0 : ℝ)..a, (a - r) * f'' r := by
  have hF : ∀ r, HasDerivAt (fun r ↦ (a - r) * f' r + f r) ((a - r) * f'' r) r := by
    intro r
    have h := (((hasDerivAt_id r).const_sub a).mul (h2 r)).add (h1 r)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun r _ ↦ hF r) (((continuous_const.sub continuous_id).mul hc).intervalIntegrable 0 a)
  rw [h]
  ring

/-! ## Section 2. The tilted means and variances of a box and of the torus -/

section Definitions

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The mean of `Φ` under the conditional law given the links outside `P`, tilted by `a * H`. -/
def condTiltMean (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) : ℝ :=
  regionCondExpect G s β P (fun U ↦ Φ U * Real.exp (a * H U)) W /
    regionCondExpect G s β P (fun U ↦ Real.exp (a * H U)) W

/-- The variance of `H` under the conditional law given the links outside `P`, tilted by
    `a * H`. -/
def condTiltVar (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  condTiltMean G s β P H a (fun U ↦ H U ^ 2) W - condTiltMean G s β P H a H W ^ 2

/-- The mean of `Φ` under Wilson's law on the torus tilted by `a * S`. -/
def torusTiltMean (s : G → ℝ) (β : ℝ) (S : (Link4D N → G) → ℝ) (a : ℝ)
    (Φ : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ Φ U * Real.exp (a * S U)) /
    ymExpect4D G s β N (fun U ↦ Real.exp (a * S U))

/-- The variance of `S` under Wilson's law on the torus tilted by `a * S`. -/
def torusTiltVar (s : G → ℝ) (β : ℝ) (S : (Link4D N → G) → ℝ) (a : ℝ) : ℝ :=
  torusTiltMean G s β S a (fun U ↦ S U ^ 2) - torusTiltMean G s β S a S ^ 2

/-- **THE EXCESS CONDITIONAL VARIANCE** of the copy of `H` at the tile `t`: its variance under the
    conditional law given the links outside `P`, tilted by `a` times the copy, less the variance
    for one tile of the sum of all copies under Wilson's law tilted by `a` times that sum. -/
def excessCondVar (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (t : ∀ κ, ZMod (m κ))
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  condTiltVar G s β P (fun V ↦ H (tilePull L t V)) a W -
    (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L H) a

/-- The conditional mean of the copy of `H` at the tile `t` given the links outside `P`, less
    the mean of `H`. -/
def centredCondMean (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    {m : Fin 4 → ℕ} (L : ℕ) (t : ∀ κ, ZMod (m κ)) (H : (Link4D N → G) → ℝ)
    (W : Link4D N → G) : ℝ :=
  regionCondExpect G s β P (fun V ↦ H (tilePull L t V)) W - ymExpect4D G s β N H

/-- The calibrated logarithmic moment of the copy of `H` at the tile `t`. -/
def calibratedLogMoment (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (t : ∀ κ, ZMod (m κ))
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  condLogMoment G s β P (fun V ↦ H (tilePull L t V)) a W - tileLogMoment G s β m L H a

/-- The conditional law of the links of `P` given the links outside `P`. -/
def condLaw (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (W : Link4D N → G) : Measure (Subtype P → G) :=
  (regionHaar G N P).tilted fun u ↦ wilsonAction4D s β (patchLinks P u W)

/-- Wilson's law on the torus. -/
def wilsonLaw (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Measure (Link4D N → G) :=
  (linkHaar4D G N).tilted fun U ↦ wilsonAction4D s β U

theorem integral_condLaw (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    ∫ u, Φ (patchLinks P u W) ∂(condLaw G s β P W) = regionCondExpect G s β P Φ W := by
  unfold condLaw regionCondExpect regionCondPartition
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  rfl

theorem integral_wilsonLaw (s : G → ℝ) (β : ℝ) (Φ : (Link4D N → G) → ℝ) :
    ∫ U, Φ U ∂(wilsonLaw G s β N) = ymExpect4D G s β N Φ := by
  unfold wilsonLaw ymExpect4D wilsonPartition4D
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  rfl

end Definitions

section Formula

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

theorem isProbabilityMeasure_condLaw {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (W : Link4D N → G) :
    IsProbabilityMeasure (condLaw G s β P W) :=
  isProbabilityMeasure_tilted
    (((continuous_wilsonBoltzmann4D G hs β).comp
      (continuous_patchLinks_left P W)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

theorem isProbabilityMeasure_wilsonLaw {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    IsProbabilityMeasure (wilsonLaw G s β N) :=
  isProbabilityMeasure_tilted
    (integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β))

omit [T2Space G] [SecondCountableTopology G] in
theorem condLogMoment_eq_cgf (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (H : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) :
    condLogMoment G s β P H a W =
      cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W) a := by
  unfold condLogMoment cgf mgf
  rw [← integral_condLaw]

omit [T2Space G] [SecondCountableTopology G] in
theorem tileLogMoment_eq_cgf (s : G → ℝ) (β : ℝ) (H : (Link4D N → G) → ℝ) (a : ℝ) :
    tileLogMoment G s β m L H a =
      (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
        cgf (tileSum G m L H) (wilsonLaw G s β N) a := by
  unfold tileLogMoment cgf mgf
  rw [← integral_wilsonLaw]

/-- The tilted conditional variance is the second derivative of the conditional logarithmic
    moment. -/
theorem condTiltVar_eq_iteratedDeriv {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) (W : Link4D N → G) :
    condTiltVar G s β P H a W =
      iteratedDeriv 2 (cgf (fun u ↦ H (patchLinks P u W)) (condLaw G s β P W)) a := by
  have := isProbabilityMeasure_condLaw hs β P W
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  have hmem := mem_interior_integrableExpSet (μ := condLaw G s β P W) hX a
  rw [iteratedDeriv_two_cgf hmem, deriv_cgf hmem]
  unfold condTiltVar condTiltMean mgf
  rw [← integral_condLaw, ← integral_condLaw, ← integral_condLaw]

theorem torusTiltVar_eq_iteratedDeriv {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {S : (Link4D N → G) → ℝ} (hS : Continuous S) (a : ℝ) :
    torusTiltVar G s β S a = iteratedDeriv 2 (cgf S (wilsonLaw G s β N)) a := by
  have := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hmem := mem_interior_integrableExpSet (μ := wilsonLaw G s β N) hS a
  rw [iteratedDeriv_two_cgf hmem, deriv_cgf hmem]
  unfold torusTiltVar torusTiltMean mgf
  rw [← integral_wilsonLaw, ← integral_wilsonLaw, ← integral_wilsonLaw]

/-- A tilted conditional variance is not negative. -/
theorem condTiltVar_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ)
    (W : Link4D N → G) : 0 ≤ condTiltVar G s β P H a W := by
  have := isProbabilityMeasure_condLaw hs β P W
  have hX : Continuous fun u : Subtype P → G ↦ H (patchLinks P u W) :=
    hH.comp (continuous_patchLinks_left P W)
  rw [condTiltVar_eq_iteratedDeriv hs β P hH, ← variance_tilted_mul
    (mem_interior_integrableExpSet hX a)]
  exact variance_nonneg _ _

/-- The mean of the sum of the copies of `H` is the number of the tiles times the mean of `H`. -/
theorem ymExpect4D_tileSum (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H) :
    ymExpect4D G s β N (tileSum G m L H) =
      (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) * ymExpect4D G s β N H := by
  have h := ymExpect4D_sum (N := N) hs β Finset.univ
    (fun (t : ∀ κ, ZMod (m κ)) U ↦ H (tilePull L t U))
    fun t _ ↦ hH.comp (continuous_tilePull L t)
  change ymExpect4D G s β N (fun U ↦ ∑ t : (∀ κ, ZMod (m κ)), H (tilePull L t U)) = _
  rw [h, Finset.sum_congr rfl fun t _ ↦ ymExpect4D_tilePull hN hm hs_conj hs_inv β t H,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The first and the second derivative in `a` of the calibrated logarithmic moment, its value
    and its slope at `0`. -/
theorem calibratedLogMoment_derivatives (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H) (W : Link4D N → G) :
    ∃ D : ℝ → ℝ, (∀ a, HasDerivAt (fun a ↦ calibratedLogMoment G s β P m L t H a W) (D a) a) ∧
      (∀ a, HasDerivAt D (excessCondVar G s β P m L t H a W) a) ∧
      Continuous (fun a ↦ excessCondVar G s β P m L t H a W) ∧
      calibratedLogMoment G s β P m L t H 0 W = 0 ∧
      D 0 = centredCondMean G s β P L t H W := by
  have h1 := isProbabilityMeasure_condLaw hs β P W
  have h2 := isProbabilityMeasure_wilsonLaw (N := N) hs β
  have hHt : Continuous fun V : Link4D N → G ↦ H (tilePull L t V) :=
    hH.comp (continuous_tilePull L t)
  have hX : Continuous fun u : Subtype P → G ↦ H (tilePull L t (patchLinks P u W)) :=
    hHt.comp (continuous_patchLinks_left P W)
  have hS : Continuous (tileSum G m L H) := continuous_tileSum hH
  have hfun : (fun a ↦ calibratedLogMoment G s β P m L t H a W) = fun a ↦
      cgf (fun u ↦ H (tilePull L t (patchLinks P u W))) (condLaw G s β P W) a -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
          cgf (tileSum G m L H) (wilsonLaw G s β N) a := by
    funext a
    rw [calibratedLogMoment, condLogMoment_eq_cgf, tileLogMoment_eq_cgf]
  have hvar : (fun a ↦ excessCondVar G s β P m L t H a W) = fun a ↦
      iteratedDeriv 2
        (cgf (fun u ↦ H (tilePull L t (patchLinks P u W))) (condLaw G s β P W)) a -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
          iteratedDeriv 2 (cgf (tileSum G m L H) (wilsonLaw G s β N)) a := by
    funext a
    rw [excessCondVar, condTiltVar_eq_iteratedDeriv hs β P hHt,
      torusTiltVar_eq_iteratedDeriv hs β hS]
  refine ⟨fun a ↦ deriv
      (cgf (fun u ↦ H (tilePull L t (patchLinks P u W))) (condLaw G s β P W)) a -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
          deriv (cgf (tileSum G m L H) (wilsonLaw G s β N)) a, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hfun]
    exact (hasDerivAt_cgf hX a).sub ((hasDerivAt_cgf hS a).const_mul _)
  · intro a
    have hv := congrFun hvar a
    rw [hv]
    exact (hasDerivAt_deriv_cgf hX a).sub ((hasDerivAt_deriv_cgf hS a).const_mul _)
  · rw [hvar]
    exact (continuous_iteratedDeriv_two_cgf hX).sub
      (continuous_const.mul (continuous_iteratedDeriv_two_cgf hS))
  · have h0 := congrFun hfun 0
    rw [h0, cgf_zero, cgf_zero, mul_zero, sub_zero]
  · change deriv (cgf (fun u ↦ H (tilePull L t (patchLinks P u W))) (condLaw G s β P W)) 0 -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
          deriv (cgf (tileSum G m L H) (wilsonLaw G s β N)) 0 = _
    have hK : (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [deriv_cgf_zero (mem_interior_integrableExpSet hX 0),
      deriv_cgf_zero (mem_interior_integrableExpSet hS 0), probReal_univ, probReal_univ,
      div_one, div_one, integral_wilsonLaw, ymExpect4D_tileSum hN hm hs hs_conj hs_inv β hH,
      inv_mul_cancel_left₀ hK, centredCondMean,
      ← integral_condLaw G s β P (fun V ↦ H (tilePull L t V)) W]

/-- **THE EXACT FORMULA.** The calibrated logarithmic moment is `a` times the centred conditional
    mean plus the integral of `(a - r)` times the excess conditional variance at the tilt
    `r`. -/
theorem calibratedLogMoment_eq (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ)
    (W : Link4D N → G) :
    calibratedLogMoment G s β P m L t H a W =
      a * centredCondMean G s β P L t H W +
        ∫ r in (0 : ℝ)..a, (a - r) * excessCondVar G s β P m L t H r W := by
  obtain ⟨D, hD, hD', hc, h0, hD0⟩ :=
    calibratedLogMoment_derivatives hN hm hs hs_conj hs_inv β P t hH W
  have h := eq_add_integral_second hD hD' hc a
  rw [h0, hD0, zero_add] at h
  exact h

/-- With the excess conditional variance at least `-C` on `|r| ≤ σ`: `a` times the centred
    conditional mean is at most the calibrated logarithmic moment plus `C * a ^ 2 / 2`, for
    `|a| ≤ σ`. -/
theorem mul_centredCondMean_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H) {W : Link4D N → G}
    {σ C a : ℝ} (ha : |a| ≤ σ)
    (hV : ∀ r, |r| ≤ σ → -C ≤ excessCondVar G s β P m L t H r W) :
    a * centredCondMean G s β P L t H W ≤
      calibratedLogMoment G s β P m L t H a W + C * a ^ 2 / 2 := by
  obtain ⟨D, hD, hD', -, h0, hD0⟩ :=
    calibratedLogMoment_derivatives hN hm hs hs_conj hs_inv β P t hH W
  have h := le_taylor_two_of_deriv2_le (g := fun a ↦ -calibratedLogMoment G s β P m L t H a W)
    (g' := fun a ↦ -D a) (g'' := fun a ↦ -excessCondVar G s β P m L t H a W) (ε := a) (v := C)
    (fun r ↦ (hD r).neg) (fun r ↦ (hD' r).neg) fun r hr ↦ by
      have hr' : |r| ≤ σ := by
        rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]
          exact h2.trans ((le_abs_self a).trans ha)
        · rw [abs_of_nonpos h2]
          exact (neg_le_neg h1).trans ((neg_le_abs a).trans ha)
      linarith [hV r hr']
  simp only [h0, hD0] at h
  linarith

end Formula

/-! ## Section 3. The bound of the exponential moment of the centred conditional mean -/

section Transfer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- A function that is not negative and at most a continuous function has at most its mean; no
    measurability of the first function is used. -/
theorem ymExpect4D_le_of_le_continuous {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {f g : (Link4D N → G) → ℝ} (hf : ∀ U, 0 ≤ f U) (hg : Continuous g) (hfg : ∀ U, f U ≤ g U) :
    ymExpect4D G s β N f ≤ ymExpect4D G s β N g := by
  unfold ymExpect4D
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hf U))
    (integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul hg))
    (Filter.Eventually.of_forall fun U ↦
      mul_le_mul_of_nonneg_left (hfg U) (wilsonBoltzmann4D_pos s β U).le)

theorem continuous_exp_calibratedLogMoment {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ) :
    Continuous fun W ↦ Real.exp (calibratedLogMoment G s β P m L t H a W) := by
  have hc := continuous_exp_mul (hH.comp (continuous_tilePull L t)) a
  have h := (continuous_regionCondExpect G hs β P hc).2
  exact Real.continuous_exp.comp
    ((h.log fun W ↦ (regionCondExpect_pos hs β P hc (fun _ ↦ Real.exp_pos _) W).ne').sub
      continuous_const)

/-- The exponential of `σ` times the size of the centred conditional mean is at most the sum of
    the exponentials of the calibrated logarithmic moments at `σ` and `-σ`, times
    `exp (C * σ ^ 2 / 2)`. -/
theorem exp_mul_abs_centredCondMean_le (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H) {W : Link4D N → G}
    {σ C : ℝ} (hσ : 0 ≤ σ)
    (hV : ∀ r, |r| ≤ σ → -C ≤ excessCondVar G s β P m L t H r W) :
    Real.exp (σ * |centredCondMean G s β P L t H W|) ≤
      Real.exp (C * σ ^ 2 / 2) * (Real.exp (calibratedLogMoment G s β P m L t H σ W) +
        Real.exp (calibratedLogMoment G s β P m L t H (-σ) W)) := by
  have h1 := mul_centredCondMean_le hN hm hs hs_conj hs_inv β P t hH
    (a := σ) (abs_of_nonneg hσ).le hV
  have h2 := mul_centredCondMean_le hN hm hs hs_conj hs_inv β P t hH
    (a := -σ) (by rw [abs_neg, abs_of_nonneg hσ]) hV
  rw [neg_sq] at h2
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  rcases abs_choice (centredCondMean G s β P L t H W) with h | h
  · rw [h]
    refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith
  · rw [h]
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    linarith

/-- **ONE BOX.** If the excess conditional variance is at least `-C` for every tilt `|r| ≤ σ` at
    every configuration of the event `E`, then the exponential moment of `σ` times the size of
    the centred conditional mean on `E` is at most `2 * exp (C * σ ^ 2 / 2)`. -/
theorem ymExpect4D_indicator_exp_abs_centredCondMean_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hH_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → H U = H V)
    (E : Set (Link4D N → G)) {σ C : ℝ} (hσ : 0 ≤ σ)
    (hV : ∀ W ∈ E, ∀ r, |r| ≤ σ → -C ≤ excessCondVar G s β P m L t H r W) :
    ymExpect4D G s β N
      (E.indicator fun W ↦ Real.exp (σ * |centredCondMean G s β P L t H W|)) ≤
        2 * Real.exp (C * σ ^ 2 / 2) := by
  have hc := fun a ↦ continuous_exp_calibratedLogMoment (m := m) (L := L) hs β P t hH a
  have hone := fun a ↦ self_calibrating_tile hN hm hs hs_conj hs_inv β P t hH hH_loc a
  have hle := ymExpect4D_le_of_le_continuous hs β
    (f := E.indicator fun W ↦ Real.exp (σ * |centredCondMean G s β P L t H W|))
    (g := fun W ↦ Real.exp (C * σ ^ 2 / 2) *
      (Real.exp (calibratedLogMoment G s β P m L t H σ W) +
        Real.exp (calibratedLogMoment G s β P m L t H (-σ) W)))
    (Set.indicator_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (continuous_const.mul ((hc σ).add (hc (-σ)))) fun W ↦ by
      by_cases hW : W ∈ E
      · rw [Set.indicator_of_mem hW]
        exact exp_mul_abs_centredCondMean_le hN hm hs hs_conj hs_inv β P t hH hσ (hV W hW)
      · rw [Set.indicator_of_notMem hW]
        positivity
  refine hle.trans ?_
  rw [ymExpect4D_const_mul G s β N, ymExpect4D_add G hs β N (hc σ) (hc (-σ)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add (hone σ) (hone (-σ))).trans (by norm_num)) (Real.exp_pos _).le

/-- **THE CONTINUOUS MAJORANT FOR SEVERAL BOXES.** A set `B` of tiles with regions `P t` as in
    `self_calibrating_tiles`, a function, a real `σ t ≥ 0`, a real `C t` and an event `E t` for
    each: if the excess conditional variance at the tile `t` is at least `-C t` for `|r| ≤ σ t`
    on `E t`, then the exponential of the sum of `σ t` times the sizes of the centred conditional
    means is, on the intersection of the events, at most a continuous function whose mean is at
    most the product of the `2 * exp (C t * σ t ^ 2 / 2)`. -/
theorem exists_continuous_majorant (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 ≤ σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessCondVar G s β (P t) m L t (H t) r W) :
    ∃ g : (Link4D N → G) → ℝ, Continuous g ∧ (∀ W, 0 ≤ g W) ∧
      (∀ W, (∀ t ∈ B, W ∈ E t) →
        Real.exp (∑ t ∈ B, σ t * |centredCondMean G s β (P t) L t (H t) W|) ≤ g W) ∧
      ymExpect4D G s β N g ≤ ∏ t ∈ B, (2 * Real.exp (C t * σ t ^ 2 / 2)) := by
  classical
  let sgn : Finset (∀ κ, ZMod (m κ)) → (∀ κ, ZMod (m κ)) → ℝ := fun A t ↦
    if t ∈ A then σ t else -σ t
  have hterm : ∀ A : Finset (∀ κ, ZMod (m κ)), Continuous fun W ↦
      ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W) := fun A ↦
    continuous_finsetProd _ fun t _ ↦
      continuous_exp_calibratedLogMoment hs β (P t) t (hH t) _
  have hone : ∀ A : Finset (∀ κ, ZMod (m κ)), ymExpect4D G s β N (fun W ↦
      ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W)) ≤ 1 := by
    intro A
    have h := self_calibrating_tiles hN hm hs hs_conj hs_inv β B P Q hPQ hdisj H hH hH_loc hQ
      (sgn A)
    simp only [Real.exp_sum] at h
    exact h
  have hexpand : ∀ W, ∏ t ∈ B, (Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (σ t) W) +
      Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (-σ t) W)) =
      ∑ A ∈ B.powerset,
        ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W) := by
    intro W
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [← Finset.prod_sdiff (Finset.mem_powerset.mp hA), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [show sgn A t = -σ t from ite_eq_right (Finset.mem_sdiff.mp ht).2]
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [show sgn A t = σ t from ite_eq_left ht]
  refine ⟨fun W ↦ (∏ t ∈ B, Real.exp (C t * σ t ^ 2 / 2)) * ∑ A ∈ B.powerset,
      ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W),
    continuous_const.mul (continuous_finsetSum _ fun A _ ↦ hterm A),
    fun W ↦ by positivity, fun W hW ↦ ?_, ?_⟩
  · change _ ≤ (∏ t ∈ B, Real.exp (C t * σ t ^ 2 / 2)) * ∑ A ∈ B.powerset,
      ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W)
    rw [Real.exp_sum, ← hexpand W, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun t _ ↦ (Real.exp_pos _).le) fun t ht ↦
      exp_mul_abs_centredCondMean_le hN hm hs hs_conj hs_inv β (P t) t (hH t) (hσ t ht)
        (hV t ht W (hW t ht))
  · rw [ymExpect4D_const_mul G s β N, ymExpect4D_sum hs β B.powerset _ fun A _ ↦ hterm A]
    calc (∏ t ∈ B, Real.exp (C t * σ t ^ 2 / 2)) * ∑ A ∈ B.powerset,
          ymExpect4D G s β N (fun W ↦
            ∏ t ∈ B, Real.exp (calibratedLogMoment G s β (P t) m L t (H t) (sgn A t) W))
        ≤ (∏ t ∈ B, Real.exp (C t * σ t ^ 2 / 2)) * ∑ _A ∈ B.powerset, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ ↦ hone A)
            (Finset.prod_nonneg fun t _ ↦ (Real.exp_pos _).le)
      _ = ∏ t ∈ B, (2 * Real.exp (C t * σ t ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat, Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- **SEVERAL BOXES.** Under the hypotheses of `exists_continuous_majorant`: on the intersection of
    the events the exponential moment of the sum of `σ t` times the sizes of the centred
    conditional means is at most the product of the `2 * exp (C t * σ t ^ 2 / 2)`. -/
theorem ymExpect4D_indicator_exp_sum_abs_centredCondMean_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 ≤ σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessCondVar G s β (P t) m L t (H t) r W) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦
      Real.exp (∑ t ∈ B, σ t * |centredCondMean G s β (P t) L t (H t) W|)) ≤
        ∏ t ∈ B, (2 * Real.exp (C t * σ t ^ 2 / 2)) := by
  obtain ⟨g, hg, hg0, hle, hmean⟩ := exists_continuous_majorant hN hm hs hs_conj hs_inv β B P Q
    hPQ hdisj H hH hH_loc hQ E σ C hσ hV
  refine (ymExpect4D_le_of_le_continuous hs β
    (Set.indicator_nonneg fun _ _ ↦ (Real.exp_pos _).le) hg fun W ↦ ?_).trans hmean
  by_cases hW : W ∈ {W | ∀ t ∈ B, W ∈ E t}
  · rw [Set.indicator_of_mem hW]
    exact hle W hW
  · rw [Set.indicator_of_notMem hW]
    exact hg0 W

/-- `x ^ ℓ ≤ (ℓ / exp 1) ^ ℓ * exp x` for `x ≥ 0`. -/
theorem pow_le_div_exp_pow_mul_exp {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    x ^ ℓ ≤ ((ℓ : ℝ) / Real.exp 1) ^ ℓ * Real.exp x := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_exp hx
  · have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    have h1 : x / ℓ ≤ Real.exp (x / ℓ - 1) := by
      have h := Real.add_one_le_exp (x / ℓ - 1)
      rwa [sub_add_cancel] at h
    have h2 := pow_le_pow_left₀ (div_nonneg hx hℓ'.le) h1 ℓ
    rw [← Real.exp_nat_mul, mul_sub, mul_div_cancel₀ x hℓ'.ne', mul_one, Real.exp_sub,
      div_pow, div_le_iff₀ (pow_pos hℓ' ℓ)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    ring

/-- **CHANNELS OF ANY DIMENSION, WITH NO FACTORIAL IN THE NUMBER OF THE BOXES.** Under the
    hypotheses of `exists_continuous_majorant`, let `|X t|` be at most `c t` times the power
    `ℓ t` of `σ t` times the size of the centred conditional mean, on the event `E t`: the mean on
    the intersection of the events of the product of the `|X t|` is at most the product of the
    `c t * (ℓ t / exp 1) ^ ℓ t * (2 * exp (C t * σ t ^ 2 / 2))`. -/
theorem ymExpect4D_indicator_prod_abs_channel_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 ≤ σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessCondVar G s β (P t) m L t (H t) r W)
    (X : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (c : (∀ κ, ZMod (m κ)) → ℝ)
    (ℓ : (∀ κ, ZMod (m κ)) → ℕ) (hc : ∀ t ∈ B, 0 ≤ c t)
    (hX : ∀ t ∈ B, ∀ W ∈ E t,
      |X t W| ≤ c t * (σ t * |centredCondMean G s β (P t) L t (H t) W|) ^ ℓ t) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦ ∏ t ∈ B, |X t W|) ≤
      ∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t *
        (2 * Real.exp (C t * σ t ^ 2 / 2))) := by
  obtain ⟨g, hg, hg0, hle, hmean⟩ := exists_continuous_majorant hN hm hs hs_conj hs_inv β B P Q
    hPQ hdisj H hH hH_loc hQ E σ C hσ hV
  have hK : 0 ≤ ∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t) :=
    Finset.prod_nonneg fun t ht ↦ mul_nonneg (hc t ht) (by positivity)
  have hmono := ymExpect4D_le_of_le_continuous hs β
    (f := {W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦ ∏ t ∈ B, |X t W|)
    (g := fun W ↦ (∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t)) * g W)
    (Set.indicator_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (continuous_const.mul hg) fun W ↦ by
      by_cases hW : W ∈ {W | ∀ t ∈ B, W ∈ E t}
      · rw [Set.indicator_of_mem hW]
        calc ∏ t ∈ B, |X t W|
            ≤ ∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t *
                Real.exp (σ t * |centredCondMean G s β (P t) L t (H t) W|)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t ht ↦ by
                refine (hX t ht W (hW t ht)).trans ?_
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (pow_le_div_exp_pow_mul_exp
                  (mul_nonneg (hσ t ht) (abs_nonneg _)) (ℓ t)) (hc t ht)
          _ = (∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t)) *
                Real.exp (∑ t ∈ B, σ t * |centredCondMean G s β (P t) L t (H t) W|) := by
              rw [Finset.prod_mul_distrib, Real.exp_sum]
          _ ≤ (∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t)) * g W :=
              mul_le_mul_of_nonneg_left (hle W hW) hK
      · rw [Set.indicator_of_notMem hW]
        exact mul_nonneg hK (hg0 W)
  rw [ymExpect4D_const_mul G s β N] at hmono
  refine hmono.trans ((mul_le_mul_of_nonneg_left hmean hK).trans (le_of_eq ?_))
  rw [← Finset.prod_mul_distrib]

/-- **PRODUCTS OF CENTRED CONDITIONAL MEANS, WITH NO FACTORIAL.** Under the hypotheses of
    `exists_continuous_majorant` with `σ t > 0`: the mean on the intersection of the events of the
    product of the sizes of the centred conditional means is at most the product of the
    `(exp 1 * σ t)⁻¹ * (2 * exp (C t * σ t ^ 2 / 2))`. -/
theorem ymExpect4D_indicator_prod_abs_centredCondMean_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 < σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessCondVar G s β (P t) m L t (H t) r W) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦
      ∏ t ∈ B, |centredCondMean G s β (P t) L t (H t) W|) ≤
        ∏ t ∈ B, ((Real.exp 1 * σ t)⁻¹ * (2 * Real.exp (C t * σ t ^ 2 / 2))) := by
  refine (ymExpect4D_indicator_prod_abs_channel_le hN hm hs hs_conj hs_inv β B P Q hPQ hdisj H
    hH hH_loc hQ E σ C (fun t ht ↦ (hσ t ht).le) hV
    (fun t ↦ centredCondMean G s β (P t) L t (H t)) (fun t ↦ (σ t)⁻¹) (fun _ ↦ 1)
    (fun t ht ↦ inv_nonneg.mpr (hσ t ht).le) fun t ht W _ ↦ ?_).trans
      (le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_))
  · rw [pow_one, inv_mul_cancel_left₀ (hσ t ht).ne']
  · rw [pow_one, Nat.cast_one, one_div, mul_inv, mul_comm (σ t)⁻¹]

/-- The bound for products at the tilt `σ t = 1 / √(C t)`: the factor of a box is
    `2 * exp (-1/2) * √(C t)`. -/
theorem ymExpect4D_indicator_prod_abs_centredCondMean_le_sqrt (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (Q : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    (hPQ : ∀ t ∈ B, ∀ p : Plaquette4D N, plaqReads (P t) p → plaqInside (Q t) p)
    (hdisj : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → ∀ e, Q t' e → ¬ P t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V)
    (hQ : ∀ t ∈ B, ∀ U V : Link4D N → G, (∀ e, Q t e → U e = V e) →
      H t (tilePull L t U) = H t (tilePull L t V))
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (C : (∀ κ, ZMod (m κ)) → ℝ)
    (hC : ∀ t ∈ B, 0 < C t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ (Real.sqrt (C t))⁻¹ →
      -C t ≤ excessCondVar G s β (P t) m L t (H t) r W) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦
      ∏ t ∈ B, |centredCondMean G s β (P t) L t (H t) W|) ≤
        ∏ t ∈ B, (2 * Real.exp (-(1 / 2)) * Real.sqrt (C t)) := by
  refine (ymExpect4D_indicator_prod_abs_centredCondMean_le hN hm hs hs_conj hs_inv β B P Q hPQ
    hdisj H hH hH_loc hQ E (fun t ↦ (Real.sqrt (C t))⁻¹) C
    (fun t ht ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hC t ht))) hV).trans
      (le_of_eq (Finset.prod_congr rfl fun t ht ↦ ?_))
  have hsq : C t * (Real.sqrt (C t))⁻¹ ^ 2 / 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (hC t ht).le, mul_inv_cancel₀ (hC t ht).ne']
  have hexp : Real.exp (-(1 / 2)) = (Real.exp 1)⁻¹ * Real.exp (1 / 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    norm_num
  rw [hsq, hexp, mul_inv, inv_inv]
  ring

/-- The excess conditional variance is at least the variance for one tile of the sum of the
    copies under the tilted law of the torus, with the sign minus, at every configuration. -/
theorem neg_torusTiltVar_le_excessCondVar {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ) (W : Link4D N → G) :
    -((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L H) a) ≤
      excessCondVar G s β P m L t H a W := by
  have h := condTiltVar_nonneg hs β P (hH.comp (continuous_tilePull L t)) a W
  have e : excessCondVar G s β P m L t H a W =
      condTiltVar G s β P (H ∘ tilePull L t) a W -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L H) a := rfl
  rw [e]
  linarith

end Transfer

end

end Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
