/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
import Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
import Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D

/-!
# The chart modulus of a step with any link kernel, from the bounds of its weight and of its kernel

Namespace
`Aperanton.ChartModulusOfAStepWithAnyLinkKernelFromTheBoundsOfItsFineWeightAndOfItsKernel4D`

## What it binds

`stepChartPot`: the chart potential of a step on a region of blocks, at any fine weight;
`MidConvexOn`: midpoint convexity with a modulus on a box; `RegChartKernelDefect` (root 2402): the
defect of the potential of the stapled kernel; `NearUnitBounds`, `StepModulusFromDerivatives` (root
2724): the bounds of the first two derivatives of a potential near the unit field and the convexity
from them; `LevelBounds`, `ChartModulusOfLevelWeights` (root 2727): the bounds of the weight of a
level; `kerOf`, `heldWeight` (root 2803): the kernel with one factor for each coarse link and the
fine weight that holds it.

## What it proves

1. `StepModulusUpToAnError`: the convexity of root 2724 with one more number `E₀`: the second
   derivative of the fine potential at the unit field, on the directions of the region, is at least
   `c` times the curl form less `E₀` times the square norm, and `E₀ / 2` enters the sum of the
   errors. It holds for every group whose stapled kernel has the defect of root 2402
   (`stepModulusUpToAnError_of_kernelDefect`).
2. THE CHART POTENTIAL OF THE WEIGHT THAT HOLDS A KERNEL (`stepChartPot_zero_held`): at the
   sharpness zero it is the chart potential, at any sharpness `a` of the stapled kernel, of every
   fine weight `W'` with (kernel times weight) = `W'` times (the stapled kernel).
3. THE NUMBERS OF A KERNEL AGAINST THE STAPLED ONE (`KernelAgainstStapled`): the kernel is the
   stapled one of the sharpness `a` times `exp (-K)`, `K` a smooth function of the matrix field with
   bounds `D₁`, `D₂`, `D₃` of its first two derivatives near the unit and with the form
   `D²K(1)[Y, Y] ≥ -q |curl Y|² - E |Y|²` on the directions of the region. The stapled kernel has
   these numbers zero (`kernelAgainstStapled_self`).
4. THE CHART MODULUS OF THE WEIGHT OF A LEVEL FOR A STEP WITH ANY LINK KERNEL
   (`ChartModulusOfLevelWeightsWithAnyKernel`): under the bounds `LevelBounds` of the weight
   `exp (-F)` of a level of the stiffness `κ`, with the hypotheses of root 2727 on the region, the
   background and the coarse field, for a kernel with the numbers of 3 against the stapled one of
   the sharpness `α κ`, `746560 α + q ≤ c` and the errors of the kernel together at most
   `(α / 34816) κ`: the chart potential of the weight that holds the kernel is midpoint convex on
   the box with the modulus `(α / 17408) κ`. It holds for every group whose stapled kernel has the
   defect of root 2402, and for SU(2) (`su2_chartModulusOfLevelWeightsWithAnyKernel`).

## The proof

Statement 1 is the proof of root 2724 with the error carried through the lower bound of the second
derivative. Statement 2: the logarithm of a product. Statement 4: the weight that holds the kernel
is `exp (-(F + K))` times the stapled kernel of the sharpness `α κ`, so statement 1 applies to
`F + K`; the curl form of `F` pays the part of the stapled kernel as in root 2727 and the part
`q κ` that the form of `K` takes.

## The row

Roots 2724 and 2727 have the modulus for the stapled kernel. For a step whose average is another one
the function `K` is the logarithm of the stapled kernel less that of the kernel of the step; when
the two averages read the same field up to the curls, its form is at least a multiple of the curl
form with the sign minus, which the form of the weight pays.

## The constants at the values the hypotheses force

`α ≤ c / 746560`: the sharpness of the stapled part is a small multiple of the stiffness, as in root
2727; the modulus is `α / 17408` in place of `α / 8704`, half of the slack being kept for the errors
of the kernel, which `D₃ + 10 (2 √m r) D₂ + 4 D₁ + E ≤ (α / 17408) κ` asks to be small against the
stiffness on a small box near the unit field.

## The controls

For the stapled kernel itself `K = 0` and the statement is that of root 2727 with half the modulus.
The forged claim states the bounds of the derivatives of a sum of two functions with the bounds of
the first alone; for the first function zero with zero bounds it says that every function has zero
derivatives.

## The field it works towards

The chart modulus at every level of the ladder whose averages are the means over the sixteen
reflections (root 2799): the mixing of a step from the bounds of the weight of its level, for the
statement on annulus orders (roots 2460, 2489, 2565), the second premise of the end theorem of SU(2)
(root 2769).

## The names it supplies

`StepModulusUpToAnError`; `stepModulusUpToAnError_of_kernelDefect`; `stepChartPot_zero_held`;
`nearUnitBounds_add`; `KernelAgainstStapled`; `kernelAgainstStapled_self`;
`ChartModulusOfLevelWeightsWithAnyKernel`;
`chartModulusOfLevelWeightsWithAnyKernel_of_kernelDefect`;
`su2_chartModulusOfLevelWeightsWithAnyKernel`.

## The domain of the statements

Every compact connected simple Lie group with its carrier whose stapled kernel has the defect of
root 2402, SU(2) among them; every pair of lattices `Nf = 2 Nc`, every region of blocks, every
kernel with one positive factor for each coarse link.
-/

set_option autoImplicit false

namespace Aperanton.ChartModulusOfAStepWithAnyLinkKernelFromTheBoundsOfItsFineWeightAndOfItsKernel4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section

open scoped ContDiff
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightField linDer rightDer_apply rightDers_cons rightDers_nil
    contDiff_rightDer rightDer_sub_dir rightDer_smul_dir linDer_sub_fun hasFDerivAt_of_smooth)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (regChartHalfDiff AlignedOnActive)
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
  (regChartField)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (regChartHalfDiffEucl regChartHalfDiff_eq_lieMat lieMat frobNorm_lieMat lieMat_add lieMat_sub
    fine_norm_le_curl_add_wire_add_coarse regChart_three_fields_chart)
open Aperanton.JointMidpointOfTheTwoLevelRegionalChartPotentialInBothCoordinates4D
  (RegChartKernelDefect kernelMassErr su2_regChart_kernel_defect)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot stepChartPot_eq)
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
  (sum_norm_sq_regChartHalfDiffEucl_eq)
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open private blockFibreFields_basic_lbrc from
  Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
open Aperanton.AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D
  (kerOf heldWeight)
open Aperanton.ChartModulusOfTheWeightOfALevelFromItsLocalBoundsAndItsMixedDifference4D
  (LevelBounds linkBounds_of_levelBounds far_numbers modulus_numbers)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet regionLinks chartMatFields_near_unit nearUnitBounds_regionDirs)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta expSurjDelta_pos)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (rightDers_add_fun)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (rightDer_add_fun)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (linDer_zero_fun)
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D (stapledBlockKer_zero)

/-! ## Section 1. The chart modulus of a step when the lower bound of the form has an error -/

section Modulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE STATEMENT: THE CHART MODULUS OF A STEP, WITH AN ERROR IN THE LOWER BOUND OF THE FORM.**
    The statement `StepModulusFromDerivatives` (root 2724) with one more number `E₀`: the second
    derivative of `F` at the unit field is from below `c` times the curl form LESS `E₀` TIMES THE
    SQUARE NORM on the directions of the region, and `E₀` stands with the errors of the two
    derivatives. -/
def StepModulusUpToAnError (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 100 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
      {a r r_plaq r_align ρ ρc ϑ σ τ κ c e1 D₁ D₂ D₃ E₀ : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
      (V : Link4D Nc → G) (W : (Link4D Nf → carrierRange L) → ℝ)
      (F : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ),
      4 ≤ a → 0 ≤ σ → σ < 1 → 0 ≤ τ → σ * (1 + τ) ≤ τ →
      0 ≤ r → 0 ≤ r_plaq → 0 ≤ r_align → 0 ≤ ϑ → ϑ ≤ 1 →
      Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ r_0 →
      120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * r_plaq ≤ 1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10 ^ 8 →
      2 * r_align + 15 / 2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ ϑ / 10 ^ 7 →
      (120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * r_plaq) ^ 2 ≤
        ϑ / 10 ^ 7 →
      (56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r)) ^ 2 ≤ ϑ / 10 ^ 13 →
      (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤
          2 * r_plaq) →
      AlignedOnActive L hNf Λ W_bg W_out r_align V →
      (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
        ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ρ) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ρc) →
      ContDiff ℝ ∞ F → (∀ U, W U = Real.exp (-F (carrierMatField L U))) →
      0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
      NearUnitBounds F (chartMatFields L hNf Λ W_bg W_out r) (regionDirs L hNf Λ) D₁ D₂ D₃ →
      (∀ Y ∈ regionDirs L hNf Λ, c * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Y p) ^ 2) -
        E₀ * (∑ e, frobNorm (Y e) ^ 2) ≤ rightDers [Y, Y] F 1) →
      (D₃ + 10 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) * D₂ + 4 * D₁ + E₀) / 2 +
          kernelMassErr a ρ
            (48 * (120 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r)) + 6 * ρ + 2 * ρc) ϑ τ +
          κ / 2 ≤ e1 →
      0 ≤ e1 → 65900 * e1 + 186640 * a ≤ c / 2 → 256 * e1 ≤ a / 17 * σ →
      MidConvexOn (regBlockFibreDim L hNf Λ) (-r) r (stepChartPot L hNf Λ a W W_bg W_out V) κ

/-- **THE CHART MODULUS OF A STEP WITH AN ERROR IN THE LOWER BOUND**, for every group whose kernel
    part has the defect of root 2402. -/
theorem stepModulusUpToAnError_of_kernelDefect (L : IsCompactConnectedSimpleLieGroup G)
    (hK : RegChartKernelDefect L) : StepModulusUpToAnError L := by
  obtain ⟨r_0, h1, h2, h3, hmain⟩ := hK
  refine ⟨r_0, h1, h2, h3, ?_⟩
  intro Nc Nf _ _ hNf Λ a r r_plaq r_align ρ ρc ϑ σ τ κ c e1 D₁ D₂ D₃ E₀ W_bg W_out V W F
    ha hσ0 hσ1 hτ0 hστ hr hrp hra hϑ0 hϑ1 hrm k1 k2 k3 k4 k5 hplaq hal hbg hcbg hF hW
    hD₁ hD₂ hD₃ hnear hQ he1 hc1 hq hWi x y hx hy
  have hker := hmain hNf Λ W_bg W_out V ha hσ0 hσ1 hτ0 hστ hr hrp hra hϑ0 hϑ1 hrm k1 k2 k3 k4
    k5 hplaq hal hbg hcbg x y hx hy
  -- the radius of the chart at a link
  have hR0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hr
  have hR : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10 := by linarith
  -- the points of the segment lie in the box
  have hseg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ i,
      (x i + y i) / 2 + s * ((x i - y i) / 2) ∈ Set.Icc (-r) r := fun s hs i ↦ by
    have e1 : (x i + y i) / 2 + s * ((x i - y i) / 2) =
        (1 + s) / 2 * x i + (1 - s) / 2 * y i := by ring
    have p1 : 0 ≤ (1 + s) / 2 := by linarith [hs.1]
    have p2 : 0 ≤ (1 - s) / 2 := by linarith [hs.2]
    have a1 := mul_le_mul_of_nonneg_left (hx i).1 p1
    have a2 := mul_le_mul_of_nonneg_left (hx i).2 p1
    have a3 := mul_le_mul_of_nonneg_left (hy i).1 p2
    have a4 := mul_le_mul_of_nonneg_left (hy i).2 p2
    rw [e1]
    constructor <;> linarith
  -- the line, its middle field and its direction
  obtain ⟨M, hM⟩ : ∃ M, M = blockFibreLieField L Nc Nf
    (embedRegChartVec L hNf Λ fun i ↦ (x i + y i) / 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = regChartHalfDiff L hNf Λ x y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = carrierMatField L
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) := ⟨_, rfl⟩
  have hline : ∀ s : ℝ, carrierMatField L (regChartField L hNf Λ W_bg W_out
      fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2)) = chartPath b M H s := fun s ↦ by
    rw [hM, hH, hb]
    exact carrierMatField_segment L hNf Λ W_bg W_out x y s
  have hMmem : ∀ e, M e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := fun e ↦ by
    rw [hM]
    exact blockFibreLieField_mem L _ e
  have hHT : H ∈ regionDirs L hNf Λ := by
    rw [hH]
    exact regChartHalfDiff_mem_regionDirs L hNf Λ hr x y hx hy
  have hMH : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ e, frobNorm (M e + s • H e) ≤
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := fun s hs e ↦ by
    rw [hM, hH, ← blockFibreLieField_segment]
    exact frobNorm_blockFibreLieField_embed_le L hNf Λ hr _ (hseg s hs) e
  have hmem : ∀ (s : ℝ) (e : Link4D Nf), M e + s • H e ∈
      lieTangent (carrierRange L) (isClosed_carrierRange L) := fun s e ↦
    Submodule.add_mem _ (hMmem e) (Submodule.smul_mem _ s (hHT.1 e))
  have hdir : ∀ s ∈ Set.Icc (-1 : ℝ) 1, pathDir M H s ∈ regionDirs L hNf Λ := fun s _ ↦
    ⟨fun e ↦ adIntegral_mem (hmem s e) (hHT.1 e), fun e he ↦ by
      change adIntegral (M e + s • H e) (H e) = 0
      have h0 := adIntegral_smul (M e + s • H e) 0 (H e)
      rw [zero_smul, zero_smul] at h0
      rw [hHT.2 e he] at h0 ⊢
      exact h0⟩
  have hin : ∀ s ∈ Set.Icc (-1 : ℝ) 1, chartPath b M H s ∈
      chartMatFields L hNf Λ W_bg W_out r := fun s hs ↦
    ⟨fun i ↦ (x i + y i) / 2 + s * ((x i - y i) / 2), hseg s hs, (hline s).symm⟩
  have hsd := second_difference_ge hF hnear hD₁ hD₂ hD₃ hR0 hR hMH
    (fun e ↦ lieTangent_skew (hMmem e)) (fun e ↦ lieTangent_skew (hHT.1 e)) hin hHT hdir
    (hQ H hHT)
  -- the three fields of the line
  have v1 : chartPath b M H 1 = carrierMatField L (regChartField L hNf Λ W_bg W_out x) := by
    rw [← hline 1]
    congr 2
    funext i
    ring
  have v2 : chartPath b M H (-1) = carrierMatField L (regChartField L hNf Λ W_bg W_out y) := by
    rw [← hline (-1)]
    congr 2
    funext i
    ring
  have v3 : chartPath b M H 0 = carrierMatField L (regChartField L hNf Λ W_bg W_out
      fun i ↦ (x i + y i) / 2) := by
    rw [← hline 0]
    congr 2
    funext i
    ring
  rw [v1, v2, v3] at hsd
  -- the sums of the half difference as a field of vectors
  obtain ⟨Yv, hYv⟩ : ∃ Yv, Yv = extendTreeZero (regChartHalfDiffEucl L hNf Λ x y) := ⟨_, rfl⟩
  have hHY : H = fun e ↦ lieMat L (Yv e) := funext fun e ↦ by
    rw [hH, hYv]
    exact regChartHalfDiff_eq_lieMat L hNf Λ x y e
  have eS : (∑ e, frobNorm (H e) ^ 2) =
      ∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x y w‖ ^ 2 := by
    rw [← sum_norm_sq_extendTreeZero (regChartHalfDiffEucl L hNf Λ x y), ← hYv, hHY]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [frobNorm_lieMat]
  have eq1 : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl H p) ^ 2) =
      ∑ p : Plaquette4D Nf, ‖linPlaqCurl Yv p‖ ^ 2 := by
    rw [hHY]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [linPlaqCurl_lieMat, frobNorm_lieMat]
  rw [eS, eq1] at hsd
  rw [← hYv] at hker
  have hco := fine_norm_le_curl_add_wire_add_coarse hNf (regChartHalfDiffEucl L hNf Λ x y)
    (fun _ : Link4D Nc ↦ (0 : EuclideanSpace ℝ
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))))
  rw [sum_norm_sq_extendTreeZero, ← hYv] at hco
  have hco' : (∑ w : NonTreeLink4D Nc Nf, ‖regChartHalfDiffEucl L hNf Λ x y w‖ ^ 2) ≤
      65900 * (∑ p : Plaquette4D Nf, ‖linPlaqCurl Yv p‖ ^ 2) +
        256 * (∑ ℓ : Link4D Nc,
          ‖linLongTwoStep Yv (dblSite4D (Nf := Nf) ℓ.1) ℓ.2‖ ^ 2) := by
    refine hco.trans (le_of_eq ?_)
    simp only [zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero]
  -- the three values of the potential of the weight
  have hpot : ∀ z : Fin (regBlockFibreDim L hNf Λ) → ℝ, stepChartPot L hNf Λ a W W_bg W_out V z =
      regStapledChartNegLogDensity L hNf Λ a 0 W_bg W_out V z +
        F (carrierMatField L (regChartField L hNf Λ W_bg W_out z)) := fun z ↦ by
    rw [stepChartPot_eq, hW, Real.log_exp, sub_neg_eq_add]
  rw [hpot, hpot, hpot]
  exact step_modulus_arith (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    he1 hc1 hq hWi hco' (by linarith only [hsd]) hker
    (sum_norm_sq_regChartHalfDiffEucl_eq L hNf Λ hr W_bg W_out x y hx hy)

end Modulus

/-! ## Section 2. The chart potential of the weight that holds a kernel -/

section Held

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CHART POTENTIAL OF THE HELD WEIGHT AT THE SHARPNESS ZERO** is the chart potential, at any
    sharpness `a` of the stapled kernel, of every fine weight `W'` with `kernel times weight = W'
    times the stapled kernel`. -/
theorem stepChartPot_zero_held (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a : ℝ)
    (k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ)
    {W W' : (Link4D Nf → carrierRange L) → ℝ} (hW' : ∀ U, 0 < W' U)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G)
    (h : ∀ U, heldWeight k W (fun ℓ ↦ carrierOnto L (V ℓ)) U =
      W' U * stapledBlockKer (carrierRange L) (matrixPlaq L) a U fun ℓ ↦ carrierOnto L (V ℓ)) :
    stepChartPot L hNf Λ 0 (heldWeight k W fun ℓ ↦ carrierOnto L (V ℓ)) W_bg W_out V =
      stepChartPot L hNf Λ a W' W_bg W_out V := by
  funext x
  have hsc : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  unfold stepChartPot effStapledChartNegLogDensity stapledChartNegLogDensity
  dsimp only
  rw [stapledBlockKer_zero, Real.log_one, h, Real.log_mul (hW' _).ne'
    (stapledBlockKer_pos (carrierRange L) hsc a _ _).ne']
  ring

end Held

/-! ## Section 3. The numbers of a kernel against the stapled one -/

section Numbers

variable {J : Type*} [Fintype J] {d : ℕ}

/-- The bounds of the first two derivatives of a sum of two functions of matrix fields. -/
theorem nearUnitBounds_add {F K : (J → Matrix (Fin d) (Fin d) ℂ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hK : ContDiff ℝ ∞ K) {S : Set (J → Matrix (Fin d) (Fin d) ℂ)}
    {T : Submodule ℝ (J → Matrix (Fin d) (Fin d) ℂ)} {D₁ D₂ D₃ D₁' D₂' D₃' : ℝ}
    (h : NearUnitBounds F S T D₁ D₂ D₃) (h' : NearUnitBounds K S T D₁' D₂' D₃') :
    NearUnitBounds (fun U ↦ F U + K U) S T (D₁ + D₁') (D₂ + D₂') (D₃ + D₃') where
  one U hU Z hZ := by
    rw [rightDer_add_fun hF hK, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.one U hU Z hZ) (h'.one U hU Z hZ))
  two Y hY Y' hY' := by
    rw [congrFun (rightDers_add_fun hF hK [Y, Y']) 1, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.two Y hY Y' hY') (h'.two Y hY Y' hY'))
  near U hU Y hY Y' hY' := by
    rw [congrFun (rightDers_add_fun hF hK [Y, Y']) U, congrFun (rightDers_add_fun hF hK [Y, Y']) 1,
      add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.near U hU Y hY Y' hY') (h'.near U hU Y hY Y' hY'))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE NUMBERS OF A LINK KERNEL AGAINST THE STAPLED KERNEL OF THE SHARPNESS `a` ON A REGION**, at
    the coarse field `V`: the kernel is the stapled one times `exp (-K)`, `K` a smooth function of
    the matrix field; `K` has the bounds `D₁`, `D₂`, `D₃` of its first two derivatives on the set
    `S` of fields; and its second derivative at the unit field is at least minus `q` times the curl
    form less `E` times the square norm, on the directions of the region. -/
structure KernelAgainstStapled (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a : ℝ)
    (k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ) (V : Link4D Nc → G)
    (K : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
    (S : Set (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) (D₁ D₂ D₃ q E : ℝ) :
    Prop where
  smooth : ContDiff ℝ ∞ K
  eq : ∀ U : Link4D Nf → carrierRange L, kerOf k U (fun ℓ ↦ carrierOnto L (V ℓ)) =
    Real.exp (-K (carrierMatField L U)) *
      stapledBlockKer (carrierRange L) (matrixPlaq L) a U fun ℓ ↦ carrierOnto L (V ℓ)
  near : NearUnitBounds K S (regionDirs L hNf Λ) D₁ D₂ D₃
  form : ∀ Y ∈ regionDirs L hNf Λ,
    -q * (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl Y p) ^ 2) -
      E * (∑ e, frobNorm (Y e) ^ 2) ≤ rightDers [Y, Y] K 1

/-- The stapled kernel against itself: every number is zero. -/
theorem kernelAgainstStapled_self (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a : ℝ)
    {k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ}
    (hk : ∀ U V, kerOf k U V = stapledBlockKer (carrierRange L) (matrixPlaq L) a U V)
    (V : Link4D Nc → G) (S : Set (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :
    KernelAgainstStapled L hNf Λ a k V (fun _ ↦ 0) S 0 0 0 0 0 := by
  have h1 : ∀ Z U : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      rightDer Z (fun _ ↦ (0 : ℝ)) U = 0 := fun Z U ↦ linDer_zero_fun (rightField Z) U
  have h2 : ∀ Y Y' U : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      rightDers [Y, Y'] (fun _ ↦ (0 : ℝ)) U = 0 := fun Y Y' U ↦ by
    have h3 : rightDer Y' (fun _ : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ ↦
        (0 : ℝ)) = fun _ ↦ 0 := funext (h1 Y')
    change rightDer Y (rightDer Y' fun _ ↦ (0 : ℝ)) U = 0
    rw [h3]
    exact h1 Y U
  refine ⟨contDiff_const, fun U ↦ ?_, ⟨fun U _ Z _ ↦ ?_, fun Y _ Y' _ ↦ ?_,
    fun U _ Y _ Y' _ ↦ ?_⟩, fun Y _ ↦ ?_⟩
  · rw [neg_zero, Real.exp_zero, one_mul, hk]
  · rw [h1, abs_zero, zero_mul]
  · rw [h2, abs_zero, zero_mul]
  · rw [h2, h2, sub_zero, abs_zero, zero_mul]
  · rw [h2, neg_zero, zero_mul, zero_mul, sub_zero]

end Numbers

/-! ## Section 4. The chart modulus at the weight of a level, for any link kernel -/

section LevelWeights

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE STATEMENT: THE CHART MODULUS OF THE WEIGHT OF A LEVEL FOR A STEP WITH ANY LINK KERNEL.**
    The statement `ChartModulusOfLevelWeights` (root 2727) with a kernel `k` in the place of the
    stapled one: `k` has the numbers `KernelAgainstStapled` against the stapled kernel of the
    sharpness `α κ` on the fields of the chart box, with at most `q κ` times the curl form taken
    from the form of the weight and with its errors together at most `(α / 34816) κ`. Then the
    chart potential, at the sharpness zero, of the weight that holds the kernel is midpoint convex
    on the box with the modulus `(α / 17408) κ`. -/
def ChartModulusOfLevelWeightsWithAnyKernel (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∀ {α c q C₂ C₃ m S r₀ : ℝ}, 0 < α → 746560 * α + q ≤ c → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ m → 0 ≤ S →
    0 < r₀ →
    ∃ ε κ₀ : ℝ, 0 < ε ∧ 1 ≤ κ₀ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) {R : ℕ} {κ r : ℝ}
        {w : Link4D Nf → Link4D Nf → ℝ}
        (F : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ)
        (W : (Link4D Nf → carrierRange L) → ℝ)
        (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
        (V : Link4D Nc → G)
        (k : Link4D Nc → (Link4D Nf → carrierRange L) → carrierRange L → ℝ)
        (K : (Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ) {D₁ D₂ D₃ E : ℝ},
        κ₀ ≤ κ → (∀ e e', 0 ≤ w e e') → (∀ e, ∑ e', w e e' ≤ S) → (∀ e', ∑ e, w e e' ≤ S) →
        LevelBounds F (carrierSet L) (lieTangent (carrierRange L) (isClosed_carrierRange L)) w
          R r₀ (κ * C₂) (κ * C₃) (m * κ ^ 2) (m * κ ^ 3) (κ ^ 28)⁻¹ (κ * c) →
        (∀ U, W U = Real.exp (-F (carrierMatField L U))) →
        ((regionLinks hNf Λ).card : ℝ) ≤ κ ^ 4 →
        (∀ e₀ ∈ regionLinks hNf Λ, ∀ e : Link4D Nf, siteInfDist e₀.1 e.1 ≤ R + R → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ regCollarBlocks Nc 2 Λ → frobNorm
          ((nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out) e).1.1 - 1) ≤ ε) →
        (∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Λ →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg W_out)) p).1.1 - 1) ≤ 2 * ε) →
        AlignedOnActive L hNf Λ W_bg W_out ε V →
        (∀ ℓ ∈ regActiveCoarseLinks Nc Λ, frobNorm ((carrierOnto L (V ℓ)).1.1 - 1) ≤ ε) →
        0 ≤ r → 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ ε →
        KernelAgainstStapled L hNf Λ (α * κ) k V K (chartMatFields L hNf Λ W_bg W_out r)
          D₁ D₂ D₃ (q * κ) E →
        0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
        (D₃ + 10 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) * D₂ + 4 * D₁ + E) / 2 ≤
          α / 34816 * κ →
        MidConvexOn (regBlockFibreDim L hNf Λ) (-r) r
          (stepChartPot L hNf Λ 0 (heldWeight k W fun ℓ ↦ carrierOnto L (V ℓ)) W_bg W_out V)
          (α / 17408 * κ)

/-- **THE CHART MODULUS OF THE WEIGHT OF A LEVEL FOR A STEP WITH ANY LINK KERNEL**, for every group
    whose stapled kernel has the defect of root 2402. -/
theorem chartModulusOfLevelWeightsWithAnyKernel_of_kernelDefect
    (L : IsCompactConnectedSimpleLieGroup G) (hK : RegChartKernelDefect L) :
    ChartModulusOfLevelWeightsWithAnyKernel L := by
  obtain ⟨r_0, hr1, -, hr3, hstep⟩ := stepModulusUpToAnError_of_kernelDefect L hK
  intro α c q C₂ C₃ m S r₀ hα hαc hC₂ hC₃ hm hS hr₀
  obtain ⟨D, hD⟩ : ∃ D, D = S * (2 * C₃ * S + 17 * C₂) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hLδ := expSurjDelta_pos L
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min (1 / 10 ^ 15) r_0)
    (min (min (r₀ / 4) (expSurjDelta L / 4)) (α / 69632 / (D + 1))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (by norm_num) hr1) (lt_min (lt_min (by linarith) (by linarith))
      (div_pos (by linarith) (by linarith)))
  have hε1 : ε ≤ 1 / 10 ^ 15 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ r_0 := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ r₀ / 4 := by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : ε ≤ expSurjDelta L / 4 := by
    rw [hε]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε5 : ε * D ≤ α / 69632 := by
    have h1 : ε ≤ α / 69632 / (D + 1) := by
      rw [hε]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < D + 1)).mp h1
    linarith
  refine ⟨ε, max 1 (69632 * (3 + 7 * m) / α), hε0, le_max_left _ _, ?_⟩
  intro Nc Nf _ _ hNf Λ R κ r w F W W_bg W_out V k K D₁ D₂ D₃ E hκ hw hSr hSc hL hW hcard hbg hcol
    hplaq hal hV hr hrε hKer hk₁ hk₂ hk₃ hkn
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hκm : 69632 * (3 + 7 * m) ≤ α * κ := by
    have h1 := (div_le_iff₀ hα).mp ((le_max_right _ _).trans hκ)
    linarith [mul_comm κ α]
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hsε : s ≤ ε := by
    rw [hs]
    exact hrε
  have hc : 0 ≤ κ * C₂ := mul_nonneg hκ0.le hC₂
  have hc3 : 0 ≤ κ * C₃ := mul_nonneg hκ0.le hC₃
  -- the bounds at the links of the region
  have hlb := linkBounds_of_levelBounds L hL hw hSr hSc hc hc3 (by positivity) (by positivity)
    (by positivity) (ρ := 2 * ε) (by linarith) (by linarith) (by linarith)
    (𝒰 := chartMatFields L hNf Λ W_bg W_out r) (Λ := regionLinks hNf Λ) (fun U hU ↦ by
      obtain ⟨u, h1, h2⟩ := chartMatFields_near_unit L hNf Λ W_bg W_out hr
        (B := {e | ∃ e₀ ∈ regionLinks hNf Λ, siteInfDist e₀.1 e.1 ≤ R + R})
        (fun e ⟨e₀, he₀, he⟩ ↦ hbg e₀ he₀ e he) hU
      exact ⟨u, h1, fun e₀ he₀ e he ↦ (h2 e ⟨e₀, he₀, he⟩).trans (by linarith)⟩)
    hcard (t := (κ ^ 14)⁻¹) (t' := (κ ^ 7)⁻¹) (by positivity) (by positivity)
  obtain ⟨hq₁, hq₂⟩ := far_numbers hκ1 hm (le_refl (κ ^ 4))
  have hF₁ : 0 ≤ κ * C₂ * S * (2 * (2 * ε)) +
      ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) := by positivity
  have hF₂ : 0 ≤ κ * C₂ * S := by positivity
  have hF₃ : 0 ≤ 2 * (2 * ε) * (κ * C₃ * S + 2 * (κ * C₂)) * S + κ ^ 4 *
      (2 * ((κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ + 2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) / (κ ^ 7)⁻¹ +
        2 * (m * κ ^ 3) * (κ ^ 7)⁻¹) := by positivity
  have hnub := nearUnitBounds_regionDirs L hNf Λ hL.gauge.smooth hlb hF₂ hF₃ hF₁
  have hnum := modulus_numbers (q₁ := (κ ^ 28)⁻¹ / (κ ^ 14)⁻¹ +
      2 * (m * κ ^ 2) * (κ ^ 14)⁻¹) hα hκ0 hC₂ hS hε0.le hε1 hs0 hsε
    (by rw [← hD]; exact hε5) hq₁ hq₂ hκm
  have hακ : 4 ≤ α * κ := by linarith
  have hαk : 0 < α * κ := by linarith
  rw [hs] at hnum hs0 hsε
  have hsr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ r_0 := by
    have h1 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r := by positivity
    linarith
  have hsm : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 10 ^ 15 := hsε.trans hε1
  -- the weight that holds the kernel, as a weight of the stapled step
  have hheld : ∀ U, heldWeight k W (fun ℓ ↦ carrierOnto L (V ℓ)) U =
      Real.exp (-(F (carrierMatField L U) + K (carrierMatField L U))) *
        stapledBlockKer (carrierRange L) (matrixPlaq L) (α * κ) U
          fun ℓ ↦ carrierOnto L (V ℓ) := fun U ↦ by
    unfold heldWeight
    rw [hKer.eq U, hW U, neg_add, Real.exp_add]
    ring
  rw [stepChartPot_zero_held L hNf Λ (α * κ) k (W := W)
    (W' := fun U ↦ Real.exp (-(F (carrierMatField L U) + K (carrierMatField L U))))
    (fun U ↦ Real.exp_pos _) W_bg W_out V hheld]
  have hsum := nearUnitBounds_add hL.gauge.smooth hKer.smooth hnub hKer.near
  refine hstep hNf Λ (r_plaq := ε) (r_align := ε) (ρ := ε) (ρc := ε) (ϑ := 1 / 10 ^ 6)
    (σ := 1 / 2) (τ := 1) (c := κ * c - q * κ) (e1 := α / 8704 * κ) (E₀ := E) W_bg W_out V _
    (fun U ↦ F U + K U) hακ (by norm_num)
    (by norm_num) zero_le_one (by norm_num) hr hε0.le hε0.le (by norm_num) (by norm_num) hsr
    ?_ ?_ ?_ ?_ ?_ hplaq hal hcol hV (hL.gauge.smooth.add hKer.smooth) (fun _ ↦ rfl)
    (add_nonneg hF₁ hk₁) (add_nonneg hF₂ hk₂) (add_nonneg hF₃ hk₃)
    hsum (fun Y hY ↦ ?_) ?_ (by positivity) ?_ ?_
  · norm_num at hsm hε1 ⊢
    linarith
  · norm_num at hsm hε1 ⊢
    linarith
  · norm_num at hsm hε1 ⊢
    linarith
  · have h1 : 120000 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) + 10 * ε ≤ 1 / 10 ^ 9 := by
      norm_num at hsm hε1 ⊢
      linarith
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    norm_num
  · have h1 : 56 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤ 1 / 10 ^ 13 := by
      norm_num at hsm ⊢
      linarith
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    norm_num
  · have h1 := hL.form Y hY.1
    simp only [ringNorm_eq_frobNorm] at h1
    have h2 := hKer.form Y hY
    rw [congrFun (rightDers_add_fun hL.gauge.smooth hKer.smooth [Y, Y]) 1]
    linarith only [h1, h2]
  · linarith only [hnum, hkn]
  · have h1 := mul_le_mul_of_nonneg_left hαc hκ0.le
    have e1 : 65900 * (α / 8704 * κ) + 186640 * (α * κ) =
        (65900 / 8704 + 186640) * (α * κ) := by ring
    have h2 : κ * (746560 * α + q) = 746560 * (α * κ) + q * κ := by ring
    rw [h2] at h1
    rw [e1]
    have h3 : (65900 / 8704 + 186640 : ℝ) ≤ 373280 := by norm_num
    linarith [mul_le_mul_of_nonneg_right h3 hαk.le]
  · refine le_of_eq ?_
    ring

/-- **FOR SU(2).** -/
theorem su2_chartModulusOfLevelWeightsWithAnyKernel :
    ChartModulusOfLevelWeightsWithAnyKernel su2IsCompactConnectedSimpleLieGroup :=
  chartModulusOfLevelWeightsWithAnyKernel_of_kernelDefect _ su2_regChart_kernel_defect

end LevelWeights

end

end Aperanton.ChartModulusOfAStepWithAnyLinkKernelFromTheBoundsOfItsFineWeightAndOfItsKernel4D
