/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovariantStapledBlockGauge4D
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# The derivative in the sharpness of the normaliser and of the kernel of a coarse link

Namespace `Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The link action `stapledLinkAct`, the normaliser `stapledLinkNorm`, the link kernel
`stapledLinkKer` and the block kernel `stapledBlockKer` of the stapled step (root 469), on
every compact group with its Haar probability `probHaar`.

## What it proves

1. `stapledLinkAct_eq_mul`, `continuous_stapledLinkAct_value`: the link action at a sharpness
   `a` is `a` times the link action at the sharpness one; it is continuous in the coarse
   value.
2. `hasDerivAt_stapledLinkNorm`: THE NORMALISER. The normaliser of a coarse link has in the
   sharpness the derivative the Haar integral of the link action at the sharpness one times
   `exp` of the link action.
3. `hasDerivAt_log_stapledLinkNorm`: its logarithm has the derivative the mean of the link
   action at the sharpness one under the link kernel.
4. `hasDerivAt_log_stapledLinkKer`: THE KERNEL. The logarithm of the link kernel at a coarse
   value `v` has in the sharpness the derivative: the link action at the sharpness one at `v`
   less its mean under the link kernel.
5. `hasDerivAt_log_stapledBlockKer`: the logarithm of the block kernel has the derivative the
   sum over the coarse links of those differences.

## The field it works towards

The dial of the whole exponent of a rung on the lattice (the kernel at a sharpness that moves
with the coupling): the derivative in the width that the pinned block of the plaquette sum
(root 1132) leaves aside, and through it the law in the dial of the fibre integral of the
stapled step (roots 2236, 2240) as a statement on conditional means, for the moment clause of
`CoverSpanningCutSetLayer2AHyp` (root 626).

## Domain of the theorems

Every compact topological group with its Borel sigma algebra, every continuous plaquette
function `s`, every pair of lattices, every fine field, every coarse link, every sharpness.
-/

set_option autoImplicit false

namespace Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D

/-- The link action at a sharpness `a` is `a` times the link action at the sharpness one. -/
theorem stapledLinkAct_eq_mul {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct s a U ℓ v = a * stapledLinkAct s 1 U ℓ v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  ring

/-- The link action is continuous in the coarse value. -/
theorem continuous_stapledLinkAct_value {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    Continuous fun v : G ↦ stapledLinkAct s a U ℓ v := by
  simp_rw [stapledLinkAct_def]
  exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
    continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **THE DERIVATIVE OF THE NORMALISER OF A COARSE LINK IN THE SHARPNESS.** It is the Haar
    integral of the link action at the sharpness one times `exp` of the link action. -/
theorem hasDerivAt_stapledLinkNorm {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    HasDerivAt (fun b : ℝ ↦ stapledLinkNorm G s b U ℓ)
      (∫ v : G, stapledLinkAct s 1 U ℓ v * Real.exp (stapledLinkAct s a U ℓ v) ∂(probHaar G))
      a := by
  have hX : Continuous fun v : G ↦ stapledLinkAct s 1 U ℓ v :=
    continuous_stapledLinkAct_value hs 1 U ℓ
  have hmem : ∀ t : ℝ, t ∈ ProbabilityTheory.integrableExpSet
      (fun v : G ↦ stapledLinkAct s 1 U ℓ v) (probHaar G) := fun t ↦
    (Real.continuous_exp.comp (continuous_const.mul hX)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : a ∈ interior (ProbabilityTheory.integrableExpSet
      (fun v : G ↦ stapledLinkAct s 1 U ℓ v) (probHaar G)) := by
    rw [Set.eq_univ_of_forall hmem, interior_univ]
    exact Set.mem_univ a
  have h := ProbabilityTheory.hasDerivAt_mgf hint
  have e1 : (fun b : ℝ ↦ stapledLinkNorm G s b U ℓ) =
      ProbabilityTheory.mgf (fun v : G ↦ stapledLinkAct s 1 U ℓ v) (probHaar G) := by
    funext b
    unfold stapledLinkNorm ProbabilityTheory.mgf
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [stapledLinkAct_eq_mul s b U ℓ v]
  have e2 : (∫ v : G, stapledLinkAct s 1 U ℓ v * Real.exp (stapledLinkAct s a U ℓ v)
        ∂(probHaar G)) =
      ∫ v : G, stapledLinkAct s 1 U ℓ v * Real.exp (a * stapledLinkAct s 1 U ℓ v)
        ∂(probHaar G) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [stapledLinkAct_eq_mul s a U ℓ v]
  rw [e1, e2]
  exact h

/-- **The logarithm of the normaliser of a coarse link** has in the sharpness the derivative
    the mean of the link action at the sharpness one under the link kernel. -/
theorem hasDerivAt_log_stapledLinkNorm {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    HasDerivAt (fun b : ℝ ↦ Real.log (stapledLinkNorm G s b U ℓ))
      (∫ v : G, stapledLinkAct s 1 U ℓ v * stapledLinkKer G s a U ℓ v ∂(probHaar G)) a := by
  have h := (hasDerivAt_stapledLinkNorm G hs a U ℓ).log (stapledLinkNorm_pos G hs a U ℓ).ne'
  have e : (∫ v : G, stapledLinkAct s 1 U ℓ v * stapledLinkKer G s a U ℓ v ∂(probHaar G)) =
      (∫ v : G, stapledLinkAct s 1 U ℓ v * Real.exp (stapledLinkAct s a U ℓ v)
        ∂(probHaar G)) / stapledLinkNorm G s a U ℓ := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [stapledLinkKer]
    ring
  rw [e]
  exact h

/-- **THE DERIVATIVE OF THE LOGARITHM OF THE LINK KERNEL IN THE SHARPNESS.** At a coarse value
    `v`: the link action at the sharpness one at `v`, less its mean under the link kernel. -/
theorem hasDerivAt_log_stapledLinkKer {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    HasDerivAt (fun b : ℝ ↦ Real.log (stapledLinkKer G s b U ℓ v))
      (stapledLinkAct s 1 U ℓ v -
        ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G)) a := by
  have e : (fun b : ℝ ↦ Real.log (stapledLinkKer G s b U ℓ v)) =
      fun b : ℝ ↦ b * stapledLinkAct s 1 U ℓ v - Real.log (stapledLinkNorm G s b U ℓ) := by
    funext b
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos G hs b U ℓ).ne', Real.log_exp,
      stapledLinkAct_eq_mul s b U ℓ v]
  have h1 : HasDerivAt (fun b : ℝ ↦ b * stapledLinkAct s 1 U ℓ v)
      (stapledLinkAct s 1 U ℓ v) a := by
    simpa using (hasDerivAt_id a).mul_const (stapledLinkAct s 1 U ℓ v)
  rw [e]
  exact h1.sub (hasDerivAt_log_stapledLinkNorm G hs a U ℓ)

/-- **The logarithm of the block kernel** has in the sharpness the derivative the sum over the
    coarse links of the link action at the sharpness one at the coarse value less its mean
    under the link kernel. -/
theorem hasDerivAt_log_stapledBlockKer {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    HasDerivAt (fun b : ℝ ↦ Real.log (stapledBlockKer G s b U V))
      (∑ ℓ : Link4D Nc, (stapledLinkAct s 1 U ℓ (V ℓ) -
        ∫ w : G, stapledLinkAct s 1 U ℓ w * stapledLinkKer G s a U ℓ w ∂(probHaar G))) a := by
  have e : (fun b : ℝ ↦ Real.log (stapledBlockKer G s b U V)) =
      fun b : ℝ ↦ ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer G s b U ℓ (V ℓ)) := by
    funext b
    unfold stapledBlockKer
    exact Real.log_prod fun ℓ _ ↦ (stapledLinkKer_pos G hs b U ℓ (V ℓ)).ne'
  rw [e]
  exact HasDerivAt.fun_sum fun ℓ _ ↦ hasDerivAt_log_stapledLinkKer G hs a U ℓ (V ℓ)

end

end Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
