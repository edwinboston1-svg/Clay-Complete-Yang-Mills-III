/-
  Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D
  The Hessian form of the integrated slice at every coarse field is, for every curve of
  Haar-preserving moves of the fine field, the fibre mean of the second joint derivative of
  the fibre potential minus the fibre variance of the first.
-/
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

set_option linter.style.header false

/-!
# The Hessian of the integrated slice in the words of any lift

## What it binds

The Hessian form at a coarse field (`hessFormAt`), the moved coarse field (`rightMoveField`),
Wilson's weight (`wilsonBoltzmann4D`) times the stapled block kernel (`stapledBlockKer`), the
free energy and the fibre mean under the Haar measure of the fine links (`haarFreeEnergy`,
`haarFibreMean`), the lift law (`hasDerivAt_haarFreeEnergy_lift`,
`hasDerivAt_haarFibreMean_jointDerivative_lift`), the fibre mean and the fibre variance under
the kernel (`softFibreMean`, `softFibreVar`).

## What it proves

* `fibrePotentialAt`: the potential of the fibre at the coarse field moved to `τ`: minus the
  logarithm of Wilson's weight times the block kernel at the moved field. It is the potential
  at the field minus the exponent of the move (`fibrePotentialAt_eq`), continuous in the fine
  field, bounded uniformly in the parameter (`exists_abs_fibrePotentialAt_le`).
* `neg_log_ymExpect4D_rightMove_eq_haarFreeEnergy`: the integrated slice at the moved field is
  the Haar free energy of that potential plus the logarithm of Wilson's partition function.
* `hessFormAt_eq_of_lift`: THE HESSIAN FORM IN THE WORDS OF ANY LIFT. FROM a curve `T` of
  continuous Haar-preserving moves of the fine field with `T 0` the identity, and bounded
  continuous `J`, `J₂` such that the potential moved along `T` has the derivative `J` moved
  along `T`, and `J` moved along `T` the derivative `J₂` moved along `T`:
  `H_V(B, B) = E_V[J₂ 0] − Var_V(J 0)`, mean and variance under the kernel at `V`.
* `haarFibreMean_lift_first_eq`: under the first of these hypotheses the Haar fibre mean of
  `J t` under the potential at `t` is minus the fibre mean of the force along `B` at the field
  moved to `t`: the first derivative of the integrated slice, in the two forms.
* `hessFormAt_ge_of_lift`: FROM a lower bound `m₂` of the mean of `J₂ 0` and an upper bound `v`
  of the variance of `J 0`: `m₂ − v ≤ H_V(B, B)`.
* `hessFormAt_eq_of_trivialLift`: THE IDENTITY MOVE: with `T k` the identity the hypotheses hold
  with `J` minus the force along `B` and `J₂` minus the second force, and the statement is the
  definition of the form.

## How it meets the other roots

Root 995 holds the lift law for a potential under the Haar measure; root 1205 the two
derivatives of the integrated slice along a right move of the coarse field. One free energy
has the two first derivatives; they agree at every parameter, and the derivative of that
agreement at `0` is the statement. It is the entry to the lower side of part (d1) of the rung
tool: for the lift that solves the linearised equations of the fibre the variance of `J 0`
loses its leading order, and the mean of `J₂ 0` is the energy of the lift plus the squared
mismatch of the kernel.

## Its strength

An identity, at every coarse field, sharpness and coupling, for every lift that meets the
hypotheses; the identity move meets them. No lift other than the identity is built here and no
bound of the variance is proved.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function with the
data `OneParamRegular` at every coarse link, every pair of boxes, every sharpness and coupling,
every coarse field and real link field.
-/

set_option autoImplicit false

namespace Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

noncomputable section

/-! ## Section 0 (`HLF0`). The potential of the fibre at the moved coarse field -/

/-- **`HLF0` (`fibrePotentialAt`).** The potential of the fibre at the coarse field moved to
    `τ`: minus the logarithm of Wilson's weight times the block kernel at the moved field. -/
def fibrePotentialAt (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ)
    (τ : ℝ) (U : Link4D Nf → G) : ℝ :=
  -Real.log (wilsonBoltzmann4D s β U *
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))

/-- **`HLF0` (`fibrePotentialAt_eq`).** The potential at the moved field is the potential at
    the field minus the exponent of the move. -/
theorem fibrePotentialAt_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G)
    (B : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) :
    fibrePotentialAt G a β R V B τ U =
      -Real.log (wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        rayExpAt a R V B τ U := by
  unfold fibrePotentialAt
  rw [stapledBlockKer_rightMoveField G hs a R V B τ U, one_mul, ← mul_assoc,
    Real.log_mul (mul_pos (wilsonBoltzmann4D_pos s β U) (stapledBlockKer_pos G hs a U V)).ne'
      (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- **`HLF0` (`continuous_fibrePotentialAt`).** The potential is continuous in the fine
    field. -/
theorem continuous_fibrePotentialAt (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ) :
    Continuous (fibrePotentialAt G (Nf := Nf) a β R V B τ) := by
  change Continuous fun U : Link4D Nf → G ↦ -Real.log (wilsonBoltzmann4D s β U *
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))
  exact (((continuous_wilsonBoltzmann4D G hs β).mul
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _)).log
    (fun U ↦ (mul_pos (wilsonBoltzmann4D_pos s β U) (stapledBlockKer_pos G hs a U _)).ne')).neg

/-- **`HLF0` (`exists_abs_fibrePotentialAt_le`).** The potential is bounded, uniformly in the
    parameter and in the fine field. -/
theorem exists_abs_fibrePotentialAt_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) :
    ∃ C0 : ℝ, ∀ (τ : ℝ) (U : Link4D Nf → G), |fibrePotentialAt G a β R V B τ U| ≤ C0 := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  have hbase : Continuous (fun U : Link4D Nf → G ↦
      Real.log (wilsonBoltzmann4D s β U *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) :=
    ((continuous_wilsonBoltzmann4D G hs β).mul
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)).log
      (fun U ↦ (mul_pos (wilsonBoltzmann4D_pos s β U) (stapledBlockKer_pos G hs a U V)).ne')
  obtain ⟨Cb, hCb⟩ := exists_abs_le_of_continuous hbase
  refine ⟨Cb + (Fintype.card (Link4D Nc) : ℝ) * (2 * (|a| * C)), fun τ U ↦ ?_⟩
  rw [fibrePotentialAt_eq G hs a β R V B τ U]
  have h1 : |-Real.log (wilsonBoltzmann4D s β U *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)| ≤ Cb := by
    rw [abs_neg]
    exact hCb U
  have h2 := abs_rayExpAt_le hC a R V B τ U
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **`HLF0` (`neg_log_ymExpect4D_rightMove_eq_haarFreeEnergy`).** The integrated slice at the
    moved field is the Haar free energy of the potential of the fibre plus the logarithm of
    Wilson's partition function. -/
theorem neg_log_ymExpect4D_rightMove_eq_haarFreeEnergy (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ) :
    -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))) =
      haarFreeEnergy (fibrePotentialAt G (Nf := Nf) a β R V B τ) +
        Real.log (wilsonPartition4D G s β Nf) := by
  have hZ := wilsonPartition4D_pos G hs β Nf
  have hI : 0 < ∫ U : Link4D Nf → G, wilsonBoltzmann4D s β U *
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ)
        ∂(linkHaar4D G Nf) :=
    integral_linkHaar4D_pos ((continuous_wilsonBoltzmann4D G hs β).mul
      (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _))
      (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (stapledBlockKer_pos G hs a U _))
  have hexp : ∀ U : Link4D Nf → G,
      Real.exp (-fibrePotentialAt G a β R V B τ U) =
        wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ) := fun U ↦ by
    unfold fibrePotentialAt
    rw [neg_neg, Real.exp_log
      (mul_pos (wilsonBoltzmann4D_pos s β U) (stapledBlockKer_pos G hs a U _))]
  unfold haarFreeEnergy ymExpect4D
  simp only [hexp]
  rw [Real.log_div hI.ne' hZ.ne']
  ring

/-! ## Section 1 (`HLF1`). The Hessian form in the words of any lift -/

/-- **`HLF1` (`haarFibreMean_lift_first_eq`).** THE FIRST DERIVATIVE IN THE WORDS OF ANY LIFT:
    FROM a curve `T` of continuous Haar-preserving moves with `T 0` the identity and a bounded
    continuous `J` such that the potential moved along `T` has the derivative `J` moved along
    `T`, the Haar fibre mean of `J t` under the potential at `t` is minus the fibre mean of the
    force along `B` at the field moved to `t`. -/
theorem haarFibreMean_lift_first_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ)
    {T : ℝ → (Link4D Nf → G) → (Link4D Nf → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hT0 : ∀ U, T 0 U = U)
    {J : ℝ → (Link4D Nf → G) → ℝ} (hJ : ∀ t, Continuous (J t)) {C1 : ℝ}
    (hC1 : ∀ t U, |J t U| ≤ C1)
    (hd : ∀ t k U, HasDerivAt
      (fun h : ℝ ↦ movedAlong (fibrePotentialAt G (Nf := Nf) a β R V B) T t h U)
      (movedAlong J T t k U) k) (t : ℝ) :
    haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B t) (J t) =
      -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B t))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B) := by
  obtain ⟨C0, hC0⟩ := exists_abs_fibrePotentialAt_le G (Nf := Nf) hs a β R V B
  have hΦ : ∀ τ, Continuous (fibrePotentialAt G (Nf := Nf) a β R V B τ) :=
    fun τ ↦ continuous_fibrePotentialAt G hs a β R V B τ
  have hF1 : HasDerivAt
      (fun τ : ℝ ↦ haarFreeEnergy (fibrePotentialAt G (Nf := Nf) a β R V B τ))
      (haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B t) (J t)) t := by
    have h := hasDerivAt_haarFreeEnergy_lift hTc hTmp hT0 hΦ
      (Ψ₁ := movedAlong J T t) (fun k ↦ (hJ (t + k)).comp (hTc k)) hC0
      (fun k U ↦ hC1 (t + k) (T k U)) t (hd t)
    rwa [movedAlong_zero hT0 t] at h
  have hF2 : HasDerivAt
      (fun τ : ℝ ↦ haarFreeEnergy (fibrePotentialAt G (Nf := Nf) a β R V B τ))
      (-softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B t))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B)) t := by
    have h := hasDerivAt_neg_log_ymExpect4D_rightMove G (Nf := Nf) hs a β R V B t
    have hfun : (fun τ : ℝ ↦ haarFreeEnergy (fibrePotentialAt G (Nf := Nf) a β R V B τ)) =
        fun τ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))) -
          Real.log (wilsonPartition4D G s β Nf) := by
      funext τ
      rw [neg_log_ymExpect4D_rightMove_eq_haarFreeEnergy G hs a β R V B τ]
      ring
    rw [hfun]
    exact h.sub_const _
  exact hF1.unique hF2

/-- **`HLF1` (`hessFormAt_eq_of_lift`).** THE HESSIAN FORM IN THE WORDS OF ANY LIFT. FROM a
    curve `T` of continuous Haar-preserving moves of the fine field with `T 0` the identity,
    and bounded continuous `J`, `J₂` such that the potential of the fibre moved along `T` has
    the derivative `J` moved along `T`, and `J` moved along `T` the derivative `J₂` moved along
    `T`: the Hessian form at the coarse field is the fibre mean of `J₂ 0` minus the fibre
    variance of `J 0`, under the kernel at the field. -/
theorem hessFormAt_eq_of_lift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ)
    {T : ℝ → (Link4D Nf → G) → (Link4D Nf → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hT0 : ∀ U, T 0 U = U)
    {J J₂ : ℝ → (Link4D Nf → G) → ℝ} (hJ : ∀ t, Continuous (J t))
    (hJ₂ : ∀ t, Continuous (J₂ t)) {C1 C2 : ℝ} (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2)
    (hd : ∀ t k U, HasDerivAt
      (fun h : ℝ ↦ movedAlong (fibrePotentialAt G (Nf := Nf) a β R V B) T t h U)
      (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T 0 h U) (movedAlong J₂ T 0 k U) k) :
    hessFormAt G a β Nf R V B B =
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J₂ 0) -
        softFibreVar G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J 0) := by
  obtain ⟨C0, hC0⟩ := exists_abs_fibrePotentialAt_le G (Nf := Nf) hs a β R V B
  have hΦ : ∀ τ, Continuous (fibrePotentialAt G (Nf := Nf) a β R V B τ) :=
    fun τ ↦ continuous_fibrePotentialAt G hs a β R V B τ
  have hS1 := hasDerivAt_haarFibreMean_jointDerivative_lift hTc hTmp hT0 hΦ hJ hJ₂ hC0 hC1
    hC2 0 (hd 0) hd2
  have hS2 := hasDerivAt_rightMove_force_mean_zero G (Nf := Nf) hs a β R V B
  have hfunEq : (fun τ : ℝ ↦
        haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B τ) (J τ)) =
      fun τ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B τ) B) :=
    funext fun τ ↦ haarFibreMean_lift_first_eq G hs a β R V B hTc hTmp hT0 hJ hC1 hd τ
  rw [hfunEq] at hS1
  have hval := hS2.unique hS1
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U _
  have hΦ0 : fibrePotentialAt G (Nf := Nf) a β R V B 0 =
      fun U ↦ -Real.log (wilsonBoltzmann4D s β U *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
    funext U
    unfold fibrePotentialAt
    rw [rightMoveField_zero]
  have hfin : haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B 0) (J₂ 0) -
        (haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B 0) (fun U ↦ J 0 U ^ 2) -
          haarFibreMean (fibrePotentialAt G (Nf := Nf) a β R V B 0) (J 0) ^ 2) =
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J₂ 0) -
        softFibreVar G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J 0) := by
    unfold softFibreVar
    rw [hΦ0, ← softFibreMean_eq_haarFibreMean hs β hκ hκpos (J₂ 0),
      ← softFibreMean_eq_haarFibreMean hs β hκ hκpos (fun U ↦ J 0 U ^ 2),
      ← softFibreMean_eq_haarFibreMean hs β hκ hκpos (J 0)]
  exact hval.trans hfin

/-- **`HLF1` (`hessFormAt_ge_of_lift`).** THE LOWER SIDE FROM A LIFT: under the hypotheses of
    `hessFormAt_eq_of_lift`, FROM a lower bound `m₂` of the fibre mean of `J₂ 0` and an upper
    bound `v` of the fibre variance of `J 0`: `m₂ − v ≤ H_V(B, B)`. -/
theorem hessFormAt_ge_of_lift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ)
    {T : ℝ → (Link4D Nf → G) → (Link4D Nf → G)} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G Nf) (linkHaar4D G Nf))
    (hT0 : ∀ U, T 0 U = U)
    {J J₂ : ℝ → (Link4D Nf → G) → ℝ} (hJ : ∀ t, Continuous (J t))
    (hJ₂ : ∀ t, Continuous (J₂ t)) {C1 C2 : ℝ} (hC1 : ∀ t U, |J t U| ≤ C1)
    (hC2 : ∀ t U, |J₂ t U| ≤ C2)
    (hd : ∀ t k U, HasDerivAt
      (fun h : ℝ ↦ movedAlong (fibrePotentialAt G (Nf := Nf) a β R V B) T t h U)
      (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T 0 h U) (movedAlong J₂ T 0 k U) k)
    {m₂ v : ℝ}
    (hm : m₂ ≤ softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J₂ 0))
    (hv : softFibreVar G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) (J 0) ≤ v) :
    m₂ - v ≤ hessFormAt G a β Nf R V B B := by
  rw [hessFormAt_eq_of_lift G hs a β R V B hTc hTmp hT0 hJ hJ₂ hC1 hC2 hd hd2]
  linarith

/-! ## Section 2 (`HLF2`). The identity move -/

/-- **`HLF2` (`hessFormAt_eq_of_trivialLift`).** THE IDENTITY MOVE MEETS THE HYPOTHESES: with
    `T k` the identity, `J` minus the force along `B` at the moved field and `J₂` minus the
    second force, `hessFormAt_eq_of_lift` reads the form as minus the mean of the second force
    minus the variance of the force. -/
theorem hessFormAt_eq_of_trivialLift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) :
    hessFormAt G a β Nf R V B B =
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ -weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R V B (fun ℓ ↦ B ℓ * B ℓ) 0 U) -
        softFibreVar G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ -weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B 0 U) := by
  choose C1 hC1 using fun ℓ : Link4D Nc ↦ exists_abs_le_of_continuous (R ℓ).cont_s₁
  choose C2 hC2 using fun ℓ : Link4D Nc ↦ exists_abs_le_of_continuous (R ℓ).cont_s₂
  refine hessFormAt_eq_of_lift G hs a β R V B
    (T := fun _ U ↦ U) (fun _ ↦ continuous_id) (fun _ ↦ MeasurePreserving.id _)
    (fun _ ↦ rfl)
    (J := fun τ U ↦ -weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B τ U)
    (J₂ := fun τ U ↦ -weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R V B (fun ℓ ↦ B ℓ * B ℓ) τ U)
    (fun τ ↦ (continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₁) a R V B B τ).neg)
    (fun τ ↦ (continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₂) a R V B _ τ).neg)
    (fun τ U ↦ by rw [abs_neg]; exact abs_weightedForceAt_le hC1 a R V B B τ U)
    (fun τ U ↦ by rw [abs_neg]; exact abs_weightedForceAt_le hC2 a R V B _ τ U) ?_ ?_
  · intro t k U
    have hfun : (fun h : ℝ ↦
          movedAlong (fibrePotentialAt G (Nf := Nf) a β R V B) (fun _ U ↦ U) t h U) =
        fun h ↦ -Real.log (wilsonBoltzmann4D s β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
          rayExpAt a R V B (t + h) U := by
      funext h
      exact fibrePotentialAt_eq G hs a β R V B (t + h) U
    rw [hfun]
    exact ((hasDerivAt_rayExpAt a R V B U (t + k)).comp_const_add t k).const_sub _
  · intro k U
    exact ((hasDerivAt_weightedForceAt a R V B B U (0 + k)).comp_const_add 0 k).neg

end

end Aperanton.HessianOfTheIntegratedSliceInTheWordsOfAnyLift4D
