/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
import Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D

/-!
# The dial observables of the coarse links have mean zero under the block kernel

Namespace `Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The block kernel `stapledBlockKer` of the stapled step, the product over the coarse links of
the normalised link kernels `stapledLinkKer`, with the link action `stapledLinkAct` and the
normaliser `stapledLinkNorm` (root 469); the integral against the block kernel of a product
of functions of single coarse links (`integral_finset_link_prod_stapledBlockKer`); the dial
observable of the kernel `kernelDial` (root 2253).

## What it proves

1. `linkDial`: THE DIAL OBSERVABLE OF ONE COARSE LINK, the link action at the sharpness one at
   the coarse value less its mean under the link kernel of the sharpness `a`;
   `kernelDialOn`: the sum over a set `S` of coarse links of `c ℓ` times `linkDial` at `ℓ`;
   `kernelDial_eq_sum_linkDial`: `kernelDial` is the sum over all coarse links.
2. `integral_stapledBlockKer_mul_linkDial`, `integral_stapledBlockKer_mul_kernelDialOn`,
   `integral_stapledBlockKer_mul_kernelDial`: THE MEAN UNDER THE BLOCK KERNEL IS ZERO. At
   every fine field `U`, every sharpness, every set `S` and every weights `c`:
   `∫ V, stapledBlockKer G s a U V * kernelDialOn G s a S c V U = 0`.
3. `continuous_linkDial_pair`, `continuous_kernelDialOn_pair`: both are continuous in the
   pair of the coarse field and the fine field.
4. `integral_exp_mul_stapledLinkKer`: THE EXPONENTIAL MOMENT OF THE LINK ACTION UNDER THE LINK
   KERNEL IS A RATIO OF TWO NORMALISERS:
   `∫ w, exp (t * stapledLinkAct s 1 U ℓ w) * stapledLinkKer G s a U ℓ w
     = stapledLinkNorm G s (a + t) U ℓ / stapledLinkNorm G s a U ℓ`.
5. `integral_stapledBlockKer_mul_exp_sum_linkAct`,
   `integral_stapledBlockKer_mul_exp_kernelDialOn`: THE EXPONENTIAL MOMENT UNDER THE BLOCK
   KERNEL IS THE PRODUCT OVER THE LINKS: the mean of `exp (kernelDialOn G s a S t V U)` under
   the block kernel is the product over `ℓ ∈ S` of
   `stapledLinkNorm (a + t ℓ) / stapledLinkNorm a * exp (-(t ℓ * the mean of the link))`.

## The constant at the values its hypotheses force

The statements are identities; they hold no constant.

## The field it works towards

The moment clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the second premise of
`complete_of_cold_schedule_and_spanning_cut_set`, root 1594), through the annulus moment bound
from the ladder means of a function of the trajectory (root 2275): there the cell field may be
replaced by the cell field plus a function `Ψ` of the pair of the top coarse field and the top
field whose mean under the block kernel is zero at every top field. Statement 2 is that
hypothesis for the dial observables of any set of coarse links with any weights, and
statement 3 is the continuity it asks. Statements 4 and 5 are the exponential moments of the
added term at a fixed fine field, in closed form.

## The controls

With the mean of `linkDial` taken at a sharpness `b` and the block kernel at a sharpness
`a ≠ b`, statement 2 reads the difference of the two means of the link action, which is not
zero in general (the derivative of the mean in the sharpness is the variance of the link
action, root 2244). In statement 4 at `t = 0` both sides are one.

## Domain of the theorems

Every compact Hausdorff second countable topological group with its Borel sigma algebra,
every continuous plaquette function `s`, every pair of lattices, every fine field, every
sharpness, every finite set of coarse links, every real weights.
-/

set_option autoImplicit false

namespace Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D

/-! ## Section 1. The dial observable of one coarse link -/

/-- **The dial observable of one coarse link.** At a fine field `U`, a coarse field `V` and a
    coarse link `ℓ`: the link action at the sharpness one at the coarse value `V ℓ`, less its
    mean under the link kernel of the sharpness `a`. -/
def linkDial (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) (ℓ : Link4D Nc) (V : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  stapledLinkAct s 1 U ℓ (V ℓ) -
    ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G)

/-- The dial observables of the links of a set `S`, with the weights `c`. -/
def kernelDialOn (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    (s : G → ℝ) (a : ℝ) (S : Finset (Link4D Nc)) (c : Link4D Nc → ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ ∈ S, c ℓ * linkDial G s a ℓ V U

/-- The dial observable of the kernel is the sum over all coarse links of the dial
    observables of the links. -/
theorem kernelDial_eq_sum_linkDial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) :
    kernelDial G s a V U = ∑ ℓ : Link4D Nc, linkDial G s a ℓ V U :=
  rfl

/-- The dial observable of the kernel is `kernelDialOn` on all links with the weights one. -/
theorem kernelDial_eq_kernelDialOn_univ (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ) (V : Link4D Nc → G)
    (U : Link4D Nf → G) :
    kernelDial G s a V U = kernelDialOn G s a Finset.univ (fun _ ↦ 1) V U := by
  rw [kernelDial_eq_sum_linkDial]
  unfold kernelDialOn
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [one_mul]

/-- The link kernel is continuous in the coarse value. -/
theorem continuous_stapledLinkKer_value (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) :
    Continuous fun w : G ↦ stapledLinkKer G s a U ℓ w := by
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp (continuous_stapledLinkAct_value hs a U ℓ)).div_const _

/-! ## Section 2. The mean under the block kernel is zero -/

/-- **THE MEAN OF THE DIAL OBSERVABLE OF A LINK UNDER THE BLOCK KERNEL IS ZERO**, at every fine
    field. -/
theorem integral_stapledBlockKer_mul_linkDial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V * linkDial G s a ℓ V U
      ∂(linkHaar4D G Nc) = 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G) :=
    ⟨_, rfl⟩
  have hact : Continuous fun w : G ↦ stapledLinkAct s 1 U ℓ w :=
    continuous_stapledLinkAct_value hs 1 U ℓ
  have hk : Continuous fun w : G ↦ stapledLinkKer G s a U ℓ w :=
    continuous_stapledLinkKer_value G hs a U ℓ
  have hφ : ∀ ℓ' ∈ ({ℓ} : Finset (Link4D Nc)),
      Continuous ((fun (_ : Link4D Nc) (w : G) ↦ stapledLinkAct s 1 U ℓ w - m) ℓ') :=
    fun _ _ ↦ hact.sub continuous_const
  have h := integral_finset_link_prod_stapledBlockKer G hs a U ({ℓ} : Finset (Link4D Nc))
    (fun (_ : Link4D Nc) (w : G) ↦ stapledLinkAct s 1 U ℓ w - m) hφ
  simp only [Finset.prod_singleton] at h
  have hI1 : Integrable
      (fun w : G ↦ stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w) (probHaar G) :=
    (hact.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI2 : Integrable (fun w : G ↦ m * stapledLinkKer G s a U ℓ w) (probHaar G) :=
    (continuous_const.mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : (fun v : G ↦ (stapledLinkAct s 1 U ℓ v - m) * stapledLinkKer G s a U ℓ v) =
      fun v : G ↦ stapledLinkAct s 1 U ℓ v * stapledLinkKer G s a U ℓ v -
        m * stapledLinkKer G s a U ℓ v := by
    funext v
    ring
  rw [e, integral_sub hI1 hI2, integral_const_mul, integral_stapledLinkKer G hs a U ℓ,
    ← hm] at h
  have e2 : (fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V * linkDial G s a ℓ V U) =
      fun V : Link4D Nc → G ↦
        (stapledLinkAct s 1 U ℓ (V ℓ) - m) * stapledBlockKer G s a U V := by
    funext V
    rw [linkDial, ← hm]
    ring
  rw [e2, h]
  ring

/-- **THE MEAN UNDER THE BLOCK KERNEL OF THE DIAL OBSERVABLES OF ANY SET OF COARSE LINKS, WITH
    ANY WEIGHTS, IS ZERO**, at every fine field. -/
theorem integral_stapledBlockKer_mul_kernelDialOn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (S : Finset (Link4D Nc)) (c : Link4D Nc → ℝ) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V * kernelDialOn G s a S c V U
      ∂(linkHaar4D G Nc) = 0 := by
  have hK : Continuous fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V := by
    unfold stapledBlockKer
    exact continuous_finsetProd _ fun ℓ _ ↦
      (continuous_stapledLinkKer_value G hs a U ℓ).comp (continuous_apply ℓ)
  have hL : ∀ ℓ : Link4D Nc,
      Continuous fun V : Link4D Nc → G ↦ linkDial G s a ℓ V U := fun ℓ ↦ by
    unfold linkDial
    exact ((continuous_stapledLinkAct_value hs 1 U ℓ).comp (continuous_apply ℓ)).sub
      continuous_const
  have hterm : ∀ ℓ ∈ S, Integrable
      (fun V : Link4D Nc → G ↦ c ℓ * (stapledBlockKer G s a U V * linkDial G s a ℓ V U))
      (linkHaar4D G Nc) := fun ℓ _ ↦
    (continuous_const.mul (hK.mul (hL ℓ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : (fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V * kernelDialOn G s a S c V U) =
      fun V : Link4D Nc → G ↦
        ∑ ℓ ∈ S, c ℓ * (stapledBlockKer G s a U V * linkDial G s a ℓ V U) := by
    funext V
    unfold kernelDialOn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [e, integral_finsetSum S hterm]
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  rw [integral_const_mul, integral_stapledBlockKer_mul_linkDial G hs a U ℓ, mul_zero]

/-- **THE MEAN OF THE DIAL OBSERVABLE OF THE KERNEL UNDER THE BLOCK KERNEL IS ZERO**, at every
    fine field. -/
theorem integral_stapledBlockKer_mul_kernelDial (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V * kernelDial G s a V U
      ∂(linkHaar4D G Nc) = 0 := by
  have e : (fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V * kernelDial G s a V U) =
      fun V : Link4D Nc → G ↦
        stapledBlockKer G s a U V * kernelDialOn G s a Finset.univ (fun _ ↦ 1) V U := by
    funext V
    rw [kernelDial_eq_kernelDialOn_univ]
  rw [e]
  exact integral_stapledBlockKer_mul_kernelDialOn G hs a U Finset.univ fun _ ↦ 1

/-! ## Section 3. Continuity in the pair of the coarse field and the fine field -/

/-- The dial observable of a link is continuous in the pair of the coarse field and the fine
    field. -/
theorem continuous_linkDial_pair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (ℓ : Link4D Nc) :
    Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦ linkDial G s a ℓ p.1 p.2 := by
  unfold linkDial
  have h1 : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledLinkAct s 1 p.2 ℓ (p.1 ℓ) :=
    (continuous_stapledLinkAct_pair G hs 1 ℓ).comp
      (continuous_snd.prodMk ((continuous_apply ℓ).comp continuous_fst))
  exact h1.sub ((continuous_stapledLinkKerMean G hs a ℓ).comp continuous_snd)

/-- The dial observables of a set of links with weights are continuous in the pair of the
    coarse field and the fine field. -/
theorem continuous_kernelDialOn_pair (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (S : Finset (Link4D Nc)) (c : Link4D Nc → ℝ) :
    Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      kernelDialOn G s a S c p.1 p.2 := by
  unfold kernelDialOn
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_linkDial_pair G hs a ℓ)

/-! ## Section 4. The exponential moments under the kernel -/

/-- **THE EXPONENTIAL MOMENT OF THE LINK ACTION UNDER THE LINK KERNEL IS A RATIO OF TWO
    NORMALISERS.** -/
theorem integral_exp_mul_stapledLinkKer (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a t : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    ∫ w : G, Real.exp (t * stapledLinkAct s 1 U ℓ w) * stapledLinkKer G s a U ℓ w
        ∂(probHaar G) =
      stapledLinkNorm G s (a + t) U ℓ / stapledLinkNorm G s a U ℓ := by
  have e : (fun w : G ↦
      Real.exp (t * stapledLinkAct s 1 U ℓ w) * stapledLinkKer G s a U ℓ w) =
      fun w : G ↦ Real.exp (stapledLinkAct s (a + t) U ℓ w) / stapledLinkNorm G s a U ℓ := by
    funext w
    unfold stapledLinkKer
    rw [stapledLinkAct_eq_mul s a U ℓ w, stapledLinkAct_eq_mul s (a + t) U ℓ w,
      ← mul_div_assoc, ← Real.exp_add,
      show t * stapledLinkAct s 1 U ℓ w + a * stapledLinkAct s 1 U ℓ w =
        (a + t) * stapledLinkAct s 1 U ℓ w by ring]
  rw [e, integral_div]
  rfl

/-- **THE EXPONENTIAL MOMENT UNDER THE BLOCK KERNEL OF A WEIGHTED SUM OF LINK ACTIONS IS THE
    PRODUCT OVER THE LINKS OF THE RATIOS OF THE NORMALISERS.** -/
theorem integral_stapledBlockKer_mul_exp_sum_linkAct (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (S : Finset (Link4D Nc)) (t : Link4D Nc → ℝ) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V *
        Real.exp (∑ ℓ ∈ S, t ℓ * stapledLinkAct s 1 U ℓ (V ℓ)) ∂(linkHaar4D G Nc) =
      ∏ ℓ ∈ S, (stapledLinkNorm G s (a + t ℓ) U ℓ / stapledLinkNorm G s a U ℓ) := by
  have h := integral_finset_link_prod_stapledBlockKer G hs a U S
    (fun (ℓ : Link4D Nc) (w : G) ↦ Real.exp (t ℓ * stapledLinkAct s 1 U ℓ w))
    (fun ℓ _ ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_stapledLinkAct_value hs 1 U ℓ)))
  have e : (fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V *
      Real.exp (∑ ℓ ∈ S, t ℓ * stapledLinkAct s 1 U ℓ (V ℓ))) =
      fun V : Link4D Nc → G ↦
        (∏ ℓ ∈ S, Real.exp (t ℓ * stapledLinkAct s 1 U ℓ (V ℓ))) *
          stapledBlockKer G s a U V := by
    funext V
    rw [Real.exp_sum, mul_comm]
  rw [e, h]
  exact Finset.prod_congr rfl fun ℓ _ ↦ integral_exp_mul_stapledLinkKer G s a (t ℓ) U ℓ

/-- **THE EXPONENTIAL MOMENT UNDER THE BLOCK KERNEL OF THE DIAL OBSERVABLES OF A SET OF LINKS**:
    the product over the links of the ratio of the normalisers at the sharpnesses `a + t ℓ`
    and `a`, times `exp` of minus `t ℓ` times the mean of the link action. -/
theorem integral_stapledBlockKer_mul_exp_kernelDialOn (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (S : Finset (Link4D Nc)) (t : Link4D Nc → ℝ) :
    ∫ V : Link4D Nc → G, stapledBlockKer G s a U V *
        Real.exp (kernelDialOn G s a S t V U) ∂(linkHaar4D G Nc) =
      ∏ ℓ ∈ S, (stapledLinkNorm G s (a + t ℓ) U ℓ / stapledLinkNorm G s a U ℓ *
        Real.exp (-(t ℓ * ∫ w : G, stapledLinkAct s 1 U ℓ w *
          stapledLinkKer G s a U ℓ w ∂(probHaar G)))) := by
  obtain ⟨m, hm⟩ : ∃ m : Link4D Nc → ℝ, ∀ ℓ : Link4D Nc,
      m ℓ = ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G) :=
    ⟨_, fun _ ↦ rfl⟩
  have e : (fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V *
      Real.exp (kernelDialOn G s a S t V U)) =
      fun V : Link4D Nc → G ↦ stapledBlockKer G s a U V *
        Real.exp (∑ ℓ ∈ S, t ℓ * stapledLinkAct s 1 U ℓ (V ℓ)) *
          Real.exp (-∑ ℓ ∈ S, t ℓ * m ℓ) := by
    funext V
    have h1 : kernelDialOn G s a S t V U =
        ∑ ℓ ∈ S, t ℓ * stapledLinkAct s 1 U ℓ (V ℓ) + -∑ ℓ ∈ S, t ℓ * m ℓ := by
      unfold kernelDialOn linkDial
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hm ℓ]
      ring
    rw [h1, Real.exp_add, mul_assoc]
  rw [e, integral_mul_const, integral_stapledBlockKer_mul_exp_sum_linkAct G hs a U S t,
    ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [hm ℓ]

end

end Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D
