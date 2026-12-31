/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TunedTowerWithSubtractionsInItsLoopRowsAndTheEndTheoremOfSU2OnIt4D

/-!
# Independent families of channels from one determinant of their overlaps at the lattice

Namespace `Aperanton.ChannelFamiliesFromLatticeOverlaps4D`.

The tower statement of SU(2) at the reduced surface (root 2634) asks, at EVERY limit of the mixed
correlators, for every proper word and every non-trivial loop monomial a test function at which
the state of its channel is not zero, and in every dimension `D` a family of `D` channels of words
and a family of `D` channels of loop monomials that are linearly independent as maps, with
linearly independent states in the first family. Root 2642 reads the single states from a floor of
the reflected pair of the channel at the lattice. Here the families, and the single states with
them, are read from one number at the lattice: a determinant of reflected two-point functions.

## What it proves

1. `inner_osEvolve_eq_zero_of_real_time`: for the evolution of a reflection positive datum, a
   vector orthogonal to the orbit of `ψ` in real time is orthogonal to `exp (- z H) ψ` at every
   `z` with `0 ≤ Re z` (the maximum principle of Phragmén and Lindelöf in the half plane).
2. `sum_inner_kernel_eq_zero`, `inner_kernel_eq_zero_of_orthogonal`: UNIQUENESS ON THE TUBE. For a
   tensor system of the limit with its law of the time reflection: a relation of the states of
   the channels at every test function of compact support, at every Euclidean time, is a relation
   of the tube kernels of the channels at every point of the forward tube; and a vector
   orthogonal to the states of ONE channel at the test functions of compact support is orthogonal
   to its tube kernel.
3. `reflPairOf hR ht hf hg`: the reflected pair of two time-positive test functions `f`, `g` (their
   supports in one ball, at times at least `t > 0`); `reflPairOf_self`: at `g = f` it is the pair
   of the library. `euclideanVector α f`: the vector of the channel `α` at `f`, the integral of
   `f` against its tube kernel at the Euclidean points. `inner_euclideanVector`: THE INNER PRODUCT
   OF TWO SUCH VECTORS IS A TWO-POINT FUNCTION OF THE LIMIT, `S₂ (α, β; reflPairOf f g)`, times
   the two phases of the channels.
4. `channels_independent_of_det_ne_zero`: ONE DETERMINANT. Channels `αs 1, …, αs D` at one
   time-positive `f`, and any channels `βs 1, …, βs D`, each with its own time-positive test
   function `gs j`: if the matrix `S₂ (αs i, βs j; reflPairOf f (gs j))` has a determinant that is
   not zero, the `D` channel maps of the `αs i` are linearly independent, and there are test
   functions of compact support at which their states are linearly independent.
5. `identityCover_channels_independent_of_overlap_floor`: THE SAME FROM THE LATTICE. If at all
   large rungs the determinant of these two-point functions at the lattice is at least `δ > 0` in
   absolute value, the conclusion of 4 holds at every limit along every subsequence, with states
   orthogonal to the vacuum.
6. `ChannelOverlapFloorOfTheTowerAtScheduleHyp`, `ChannelOfAFamilyWithOverlapFloorHyp`,
   `ChannelFamiliesOfTheTowerAtTheLatticeHyp`: the statements at the lattice for a tower along a
   two-loop schedule. `reducedEveryLimitConjuncts_of_lattice_overlaps`: they, and the charge
   relation of the stress channel at every limit, give the conjuncts of every limit at the reduced
   surface.
7. `su2_complete_of_cold_schedule_frequent_steps_and_lattice_overlaps_on_loop_subtracted_tower`:
   the end theorem of SU(2) on the tower with subtractions in its loop rows (root 2650), with the
   floors of the word and loop channels replaced by families that contain them, and with the
   linearly independent families of every limit replaced by determinants at the lattice.

## The row

Root 2642 has a state that is not zero from a floor of the pair of ONE channel with itself; root
2650 takes the linearly independent families as a hypothesis at every limit. Here one hypothesis
at the lattice, at one test function `f` in the rows, gives both, and the columns are channels of
one's choice: a channel is compared with any channels whose correlators are known, the scalar
channel among them, and not only with itself.

## The constants at the values the hypotheses force

There is one constant, `δ > 0`; the entries of the matrix have finite limits, so a determinant
that is not zero at the limit is at least `δ` at all large rungs, for some `δ`.

## The controls

For `D = 1`, `βs = αs` and `gs = f` the hypothesis is the floor of root 2642 (`reflPairOf_self`,
`Matrix.det_fin_one`). Two channels with proportional rows have the determinant zero at every
choice of columns, and their maps are linearly dependent.

## The field it works towards

The members on the channel states of the tower statement at the reduced surface,
`ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp`, for the third premise of the end theorems
of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.ChannelFamiliesFromLatticeOverlaps4D

noncomputable section

section HalfPlane

open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.OSRealTime

/-! ## Section 1. Two general facts -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A VECTOR THAT SEES NO REAL TIME SEES NO COMPLEX TIME.** For the evolution of a reflection
positive datum on the closed right half-plane: if `⟪χ, U (t) ψ⟫ = 0` at every real time `t`, then
`⟪χ, exp (- z H) ψ⟫ = 0` at every `z` with `0 ≤ Re z`, the Euclidean times among them. The
function of `z` is holomorphic on the open half-plane, continuous and bounded on the closed one
and zero on its edge, and the maximum principle of Phragmén and Lindelöf applies. -/
theorem inner_osEvolve_eq_zero_of_real_time (D : OSData E) (χ ψ : OSHilbertC D)
    (h : ∀ t : ℝ, ⟪χ, osRealTime D t ψ⟫_ℂ = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ⟪χ, osEvolve D z ψ⟫_ℂ = 0 := by
  have hbd : ∀ u : ℂ, 0 ≤ u.re → ‖⟪χ, osEvolve D u ψ⟫_ℂ‖ ≤ ‖χ‖ * ‖ψ‖ := fun u hu ↦ by
    have h1 : ‖osEvolve D u ψ‖ ≤ ‖ψ‖ :=
      ((osEvolve D u).le_opNorm ψ).trans
        ((mul_le_mul_of_nonneg_right (norm_osEvolve_le D hu) (norm_nonneg ψ)).trans_eq
          (one_mul _))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg χ))
  have hcl : closure {u : ℂ | 0 < u.re} = {u : ℂ | 0 ≤ u.re} :=
    Complex.closure_setOfPred_lt_re 0
  have hd : DiffContOnCl ℂ (fun u : ℂ ↦ ⟪χ, osEvolve D u ψ⟫_ℂ) {u : ℂ | 0 < u.re} := by
    refine ⟨?_, ?_⟩
    · exact (innerSL ℂ χ).differentiable.comp_differentiableOn
        ((differentiableOn_osEvolve D).clm_apply (differentiableOn_const ψ))
    · rw [hcl]
      exact (innerSL ℂ χ).continuous.comp_continuousOn (continuousOn_osEvolve_apply D ψ)
  have hle : ‖⟪χ, osEvolve D z ψ⟫_ℂ‖ ≤ 0 := by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 0) hd ?_ ?_ ?_ hz
    · refine ⟨0, two_pos, 0, Asymptotics.IsBigO.of_bound (‖χ‖ * ‖ψ‖) ?_⟩
      refine eventually_inf_principal.2 (Eventually.of_forall fun u hu ↦ ?_)
      have hu' : 0 < u.re := hu
      simpa using hbd u hu'.le
    · refine ⟨‖χ‖ * ‖ψ‖, ?_⟩
      rw [eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact hbd (x : ℂ) (by simpa using hx)
    · intro x
      have hx : (x : ℂ) * Complex.I = ⟨0, x⟩ := by apply Complex.ext <;> simp
      rw [hx, osEvolve_imag, h x, norm_zero]
  exact norm_le_zero_iff.mp hle

/-- **A RELATION TRAVELS BETWEEN FAMILIES WITH ONE GRAM MATRIX.** Two families of vectors, in two
inner product spaces, with the same inner products: a vanishing linear combination of the first
vanishes on the second with the same coefficients. -/
theorem sum_smul_eq_zero_of_inner_eq {X Y ι : Type*} [Fintype ι]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (u : ι → X) (v : ι → Y) (huv : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪v i, v j⟫_ℂ) (c : ι → ℂ)
    (h : ∑ j, c j • u j = 0) : ∑ j, c j • v j = 0 := by
  have h1 : ⟪∑ j, c j • v j, ∑ j, c j • v j⟫_ℂ = ⟪∑ j, c j • u j, ∑ j, c j • u j⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, huv]
  rw [h, inner_zero_left] at h1
  exact inner_self_eq_zero.1 h1

end HalfPlane

section ChannelFamilies

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D

open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

/-! ## Section 2. The channel states in the space of the semigroup -/

section System

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ_sign : FullChannelIdx4D → ℝ}
  (sys : MCTensorSO4System S S_mix θ_sign)
  (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    S_mix n αs (offDiagO4N n thetaMat4D F) =
      ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)

/-- The time axis has no space component. -/
theorem timeAxisEta_of_ne {μ : Fin 4} (hμ : μ ≠ 0) : timeAxisEta μ = 0 := by
  fin_cases μ
  · exact absurd rfl hμ
  all_goals simp [timeAxisEta]

/-- The one-point tube kernel of a channel is holomorphic on the forward tube. -/
theorem kernel_differentiableOn (α : FullChannelIdx4D) :
    DifferentiableOn ℂ (mcSystemTubeStateKernel0 sys hTimeRefl α) (ForwardTubeSet (0 + 1)) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  exact mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α]

/-- The one-point tube kernel of a channel has the polynomial bound of the tube. -/
theorem kernel_poly_le (α : FullChannelIdx4D) (R : ℝ) (hR : 0 < R) :
    ∃ (C : ℝ) (M p : ℕ), 0 ≤ C ∧
      ∀ ζ ∈ ForwardTubeSet (0 + 1), (∀ j : Fin (0 + 1), ‖imVec4 (ζ j)‖ ≤ R) →
        ‖mcSystemTubeStateKernel0 sys hTimeRefl α ζ‖ ≤
          C * (∏ j : Fin (0 + 1), (1 + ‖ζ j‖) ^ M) *
            (∏ j : Fin (0 + 1), (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  exact mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α] R hR

/-- The semigroup moves the one-point tube kernel of a channel in imaginary time. -/
theorem semigroup_kernel (α : FullChannelIdx4D) {τ : ℝ} (hτ : 0 < τ)
    {z : Fin (0 + 1) → Fin 4 → ℂ} (hz : z ∈ ForwardTubeSet (0 + 1)) :
    osSemigroupC (mcOSData sys.hmc_os) τ (mcSystemTubeStateKernel0 sys hTimeRefl α z) =
      mcSystemTubeStateKernel0 sys hTimeRefl α (shiftImagTime0 0 τ z) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  exact osSemigroupC_mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α] hτ hz

/-- The inner product of the one-point tube kernels of two channels is the two-point tube
function of the two channels at the joined point. -/
theorem inner_kernel_kernel (α β : FullChannelIdx4D) {ζ₁ ζ₂ : Fin (0 + 1) → Fin 4 → ℂ}
    (h₁ : ζ₁ ∈ ForwardTubeSet (0 + 1)) (h₂ : ζ₂ ∈ ForwardTubeSet (0 + 1)) :
    ⟪mcSystemTubeStateKernel0 sys hTimeRefl α ζ₁,
      mcSystemTubeStateKernel0 sys hTimeRefl β ζ₂⟫_ℂ =
      mcSystemTubeKernel sys hTimeRefl 1 ![α, β] (seamJoin 0 0 ζ₁ ζ₂) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  have hinn := inner_mcTubeStateKernel_eq_mcTubeKernel sys.hmc_os sys.hPerm_mix hTimeRefl
    sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 0 ![α] ![β] h₁ h₂
  have hchan : (fun k : Fin 2 ↦
      Fin.append (fun i : Fin 1 ↦ (![α] : Fin 1 → FullChannelIdx4D) (Fin.rev i)) ![β]
        (Fin.cast (Nat.add_assoc 1 0 1) k)) = ![α, β] := by
    funext k; fin_cases k <;> rfl
  exact hinn.trans (by rw [hchan]; rfl)

/-- **THE STATE OF A CHANNEL IN THE SPACE OF THE SEMIGROUP**: the boundary value at real points of
the one-point tube kernel of the channel, a continuous linear map of the test functions. -/
def boundaryState (α : FullChannelIdx4D) :
    SchwartzMap (SpacetimeN (0 + 1)) ℂ →L[ℂ] OSHilbertC (mcOSData sys.hmc_os) :=
  mcGenWightmanStateSucc 0 (mcSystemTubeStateKernel0 sys hTimeRefl α)
    (kernel_differentiableOn sys hTimeRefl α) (kernel_poly_le sys hTimeRefl α)

/-- The real-time evolution moves the state of a channel by the shift of its test function. -/
theorem realTime_boundaryState (α : FullChannelIdx4D) (t : ℝ)
    (g : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    osRealTime (mcOSData sys.hmc_os) t (boundaryState sys hTimeRefl α g) =
      boundaryState sys hTimeRefl α (schwartzShiftN (0 + 1) ![-t, 0, 0, 0] g) := by
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  have h := mcOSWightmanState_timeShift sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) (0 + 1) ![α] (-t) g
  rw [neg_neg] at h
  exact h.symm

/-- The states of two channels have in the space of the semigroup the inner product of their
states in the space of the reconstruction. -/
theorem inner_boundaryState (α β : FullChannelIdx4D)
    (g h : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    ⟪boundaryState sys hTimeRefl α g, boundaryState sys hTimeRefl β h⟫_ℂ =
      ⟪mcGNSState W_sys hpos_sys (0 + 1) ![α] g, mcGNSState W_sys hpos_sys (0 + 1) ![β] h⟫_ℂ := by
  intro W_sys hpos_sys
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  have hV := mcSpaceOpC_laws sys.hmc_os w
  exact (mcOSWightmanState_inner sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) (0 + 1) (0 + 1) ![α] ![β] g h).trans
    (mcGNSState_inner_general W_sys hpos_sys (0 + 1) (0 + 1) ![α] ![β] g h).symm

/-- The kernel of a channel against a test function on a slice of the tube is integrable. -/
theorem integrable_pairing (α : FullChannelIdx4D) {τ : ℝ} (hτ : 0 < τ)
    (g : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    Integrable (fun x : SpacetimeN (0 + 1) ↦
      g x • mcSystemTubeStateKernel0 sys hTimeRefl α (stateTubeDiff 0 timeAxisEta τ x))
      volume := by
  have hR : 0 < τ * ‖timeAxisEta‖ + 1 := by positivity
  obtain ⟨C, M, p, hC, hB⟩ := kernel_poly_le sys hTimeRefl α _ hR
  exact (integrable_and_norm_mcGenStateTubePairing_le 0 (kernel_differentiableOn sys hTimeRefl α)
    hR hC hB timeAxisEta_mem_forwardCone4D hτ (by linarith) g).1

/-- The imaginary time `τ - ε` carries the slice of the tube at `ε` to the slice at `τ`. -/
theorem shift_slice (τ ε : ℝ) (x : SpacetimeN (0 + 1)) :
    shiftImagTime0 0 (τ - ε) (stateTubeDiff 0 timeAxisEta ε x) =
      stateTubeDiff 0 timeAxisEta τ x := by
  funext j μ
  refine Fin.cases ?_ (fun i ↦ i.elim0) j
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : timeAxisEta 0 = 1 := by simp [timeAxisEta]
    change ((x 0 0 : ℝ) : ℂ) + Complex.I * ((ε * timeAxisEta 0 : ℝ) : ℂ) +
        Complex.I * ((τ - ε : ℝ) : ℂ) =
      ((x 0 0 : ℝ) : ℂ) + Complex.I * ((τ * timeAxisEta 0 : ℝ) : ℂ)
    rw [h0]
    push_cast
    ring
  · have h1 : shiftImagTime0 0 (τ - ε) (stateTubeDiff 0 timeAxisEta ε x) 0 μ =
      stateTubeDiff 0 timeAxisEta ε x 0 μ := ite_eq_right hμ
    rw [h1]
    change ((x 0 μ : ℝ) : ℂ) + Complex.I * ((ε * timeAxisEta μ : ℝ) : ℂ) =
      ((x 0 μ : ℝ) : ℂ) + Complex.I * ((τ * timeAxisEta μ : ℝ) : ℂ)
    rw [timeAxisEta_of_ne hμ, mul_zero, mul_zero]

/-- The semigroup at `τ - ε` carries the integral of a test function against the kernel on the
slice at `ε` to its integral on the slice at `τ`. -/
theorem semigroup_slice (α : FullChannelIdx4D) {τ ε : ℝ} (hε : 0 < ε) (hετ : ε < τ)
    (g : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    osSemigroupC (mcOSData sys.hmc_os) (τ - ε) (∫ x : SpacetimeN (0 + 1),
        g x • mcSystemTubeStateKernel0 sys hTimeRefl α (stateTubeDiff 0 timeAxisEta ε x)) =
      ∫ x : SpacetimeN (0 + 1),
        g x • mcSystemTubeStateKernel0 sys hTimeRefl α (stateTubeDiff 0 timeAxisEta τ x) := by
  have hint := integrable_pairing sys hTimeRefl α hε g
  refine ((osSemigroupC (mcOSData sys.hmc_os) (τ - ε)).integral_comp_comm hint).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hsg := semigroup_kernel sys hTimeRefl α (sub_pos.2 hετ)
    (stateTubeDiff_mem_forwardTube timeAxisEta_mem_forwardCone4D hε x)
  rw [shift_slice τ ε x] at hsg
  exact (map_smul (osSemigroupC (mcOSData sys.hmc_os) (τ - ε)) (g x) _).trans
    (congrArg (fun v ↦ g x • v) hsg)

/-- For the evolution of a reflection positive datum: if `P ε` tends to `ψ` as `ε` goes to zero
from above, then the evolution at the time `τ - ε` of `P ε` tends to the semigroup at `τ` of
`ψ`. -/
theorem tendsto_semigroup_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)
    {τ : ℝ} (hτ : 0 < τ) {P : ℝ → OSHilbertC D} {ψ : OSHilbertC D}
    (hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 ψ)) :
    Tendsto (fun ε : ℝ ↦ osSemigroupC D (τ - ε) (P ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (osSemigroupC D τ ψ)) := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < τ := nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  have hτre : (0 : ℝ) ≤ ((τ : ℂ)).re := by
    rw [Complex.ofReal_re]; exact hτ.le
  have hc := continuousOn_evo_apply₂ (osGen_nonneg D) (osGen_norm_le D)
    ((τ : ℂ), ψ) (Set.mk_mem_prod hτre (Set.mem_univ _))
  have h1 : Tendsto (fun ε : ℝ ↦ ((τ - ε : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (τ : ℂ)) := by
    have h2 : Tendsto (fun ε : ℝ ↦ ((τ - ε : ℝ) : ℂ)) (𝓝 0) (𝓝 ((τ - 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).tendsto 0
    rw [sub_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ ↦ (((τ - ε : ℝ) : ℂ), P ε)) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 ≤ z.re} ×ˢ Set.univ] ((τ : ℂ), ψ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds h1 hP, ?_⟩
    filter_upwards [hsmall] with ε hετ
    have h2 : (0 : ℝ) ≤ (((τ - ε : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]; exact (sub_pos.2 hετ).le
    exact Set.mk_mem_prod h2 (Set.mem_univ _)
  have hτe : evo (osGen D) (τ : ℂ) = osSemigroupC D τ := osEvolve_ofReal D hτ
  have h3 : Tendsto (fun ε : ℝ ↦ evo (osGen D) ((τ - ε : ℝ) : ℂ) (P ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (osSemigroupC D τ ψ)) := by
    rw [← hτe]
    exact Tendsto.comp hc hp
  refine h3.congr' ?_
  filter_upwards [hsmall] with ε hετ
  exact congrArg (fun A : OSHilbertC D →L[ℂ] OSHilbertC D ↦ A (P ε))
    (osEvolve_ofReal D (sub_pos.2 hετ))

/-- **THE SEMIGROUP ON THE STATE OF A CHANNEL IS THE KERNEL ON A SLICE OF THE TUBE.** At every
`τ > 0`: `exp (- τ H)` of the state of the channel at `g` is the integral of `g` against the
tube kernel at the points `x + i τ e₀`. At `0 < ε < τ` the semigroup at `τ - ε` carries the
slice at `ε` to the slice at `τ`, and `ε` goes to zero by the joint continuity of the
evolution. -/
theorem semigroup_boundaryState (α : FullChannelIdx4D) {τ : ℝ} (hτ : 0 < τ)
    (g : SchwartzMap (SpacetimeN (0 + 1)) ℂ) :
    osSemigroupC (mcOSData sys.hmc_os) τ (boundaryState sys hTimeRefl α g) =
      ∫ x : SpacetimeN (0 + 1),
        g x • mcSystemTubeStateKernel0 sys hTimeRefl α (stateTubeDiff 0 timeAxisEta τ x) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (0 + 1),
      g x • mcSystemTubeStateKernel0 sys hTimeRefl α (stateTubeDiff 0 timeAxisEta ε x))
      (𝓝[>] (0 : ℝ)) (𝓝 (boundaryState sys hTimeRefl α g)) :=
    tendsto_mcGenStateTubePairing 0 (mcSystemTubeStateKernel0 sys hTimeRefl α)
      (kernel_differentiableOn sys hTimeRefl α) (kernel_poly_le sys hTimeRefl α) g
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < τ := nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  refine tendsto_nhds_unique ((tendsto_semigroup_sub (mcOSData sys.hmc_os) hτ hlim).congr' ?_)
    tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hετ
  exact semigroup_slice sys hTimeRefl α hε hετ g

/-- **UNIQUENESS ON THE TUBE, FOR A FINITE FAMILY OF CHANNELS.** Vectors `χ j` and channels
`αs j`: if the sum of the inner products of `χ j` with `exp (- τ H)` of the state of `αs j` at
`g` is zero at every `τ > 0` and every test function `g` of compact support, then the sum of the
inner products of `χ j` with the tube kernel of `αs j` is zero at every point of the forward tube.
On every slice the function has the integral zero against every such test function and is
continuous; the slices hold the Euclidean points, and a function holomorphic on the tube that
vanishes there is zero. -/
theorem sum_inner_kernel_eq_zero {ι : Type*} [Fintype ι] (αs : ι → FullChannelIdx4D)
    (χ : ι → OSHilbertC (mcOSData sys.hmc_os))
    (h : ∀ τ : ℝ, 0 < τ → ∀ g : SchwartzMap (SpacetimeN (0 + 1)) ℂ, HasCompactSupport g →
      ∑ j, ⟪χ j, osSemigroupC (mcOSData sys.hmc_os) τ
        (boundaryState sys hTimeRefl (αs j) g)⟫_ℂ = 0) :
    ∀ ζ ∈ ForwardTubeSet (0 + 1),
      ∑ j, ⟪χ j, mcSystemTubeStateKernel0 sys hTimeRefl (αs j) ζ⟫_ℂ = 0 := by
  let H : (Fin (0 + 1) → Fin 4 → ℂ) → ℂ := fun ζ ↦
    ∑ j, ⟪χ j, mcSystemTubeStateKernel0 sys hTimeRefl (αs j) ζ⟫_ℂ
  have hH : DifferentiableOn ℂ H (ForwardTubeSet (0 + 1)) :=
    DifferentiableOn.fun_sum fun j _ ↦
      (innerSL ℂ (χ j)).differentiable.comp_differentiableOn
        (kernel_differentiableOn sys hTimeRefl (αs j))
  have hzero : ∀ τ : ℝ, 0 < τ → ∀ x : SpacetimeN (0 + 1),
      H (stateTubeDiff 0 timeAxisEta τ x) = 0 := by
    intro τ hτ
    have hmap : Continuous (stateTubeDiff 0 timeAxisEta τ) := by
      refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
      refine Fin.cases ?_ (fun i ↦ i.elim0) j
      unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
    have hF : Continuous (fun x : SpacetimeN (0 + 1) ↦
        H (stateTubeDiff 0 timeAxisEta τ x)) :=
      hH.continuousOn.comp_continuous hmap fun x ↦
        stateTubeDiff_mem_forwardTube timeAxisEta_mem_forwardCone4D hτ x
    have hae : ∀ᵐ x : SpacetimeN (0 + 1), H (stateTubeDiff 0 timeAxisEta τ x) = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable fun g hg hgs ↦ ?_
      have hgc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : SpacetimeN (0 + 1) ↦ ((g x : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hg
      have hgs' : HasCompactSupport (fun x : SpacetimeN (0 + 1) ↦ ((g x : ℝ) : ℂ)) :=
        hgs.comp_left (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
      let G : SchwartzMap (SpacetimeN (0 + 1)) ℂ := hgs'.toSchwartzMap hgc
      have hint : ∀ j, Integrable (fun x : SpacetimeN (0 + 1) ↦
          G x • mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
            (stateTubeDiff 0 timeAxisEta τ x)) volume :=
        fun j ↦ integrable_pairing sys hTimeRefl (αs j) hτ G
      have hsum : ∀ x : SpacetimeN (0 + 1), g x • H (stateTubeDiff 0 timeAxisEta τ x) =
          ∑ j, innerSL ℂ (χ j) (G x • mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
            (stateTubeDiff 0 timeAxisEta τ x)) := fun x ↦ by
        change g x • ∑ j, ⟪χ j, mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
            (stateTubeDiff 0 timeAxisEta τ x)⟫_ℂ =
          ∑ j, ⟪χ j, ((g x : ℝ) : ℂ) • mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
            (stateTubeDiff 0 timeAxisEta τ x)⟫_ℂ
        rw [Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (inner_smul_right _ _ _).symm
      calc ∫ x : SpacetimeN (0 + 1), g x • H (stateTubeDiff 0 timeAxisEta τ x)
          = ∫ x : SpacetimeN (0 + 1), ∑ j, innerSL ℂ (χ j)
              (G x • mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
                (stateTubeDiff 0 timeAxisEta τ x)) :=
            integral_congr_ae (Eventually.of_forall hsum)
        _ = ∑ j, ∫ x : SpacetimeN (0 + 1), innerSL ℂ (χ j)
              (G x • mcSystemTubeStateKernel0 sys hTimeRefl (αs j)
                (stateTubeDiff 0 timeAxisEta τ x)) :=
            integral_finsetSum _ fun j _ ↦ (innerSL ℂ (χ j)).integrable_comp (hint j)
        _ = ∑ j, ⟪χ j, osSemigroupC (mcOSData sys.hmc_os) τ
              (boundaryState sys hTimeRefl (αs j) G)⟫_ℂ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact ((innerSL ℂ (χ j)).integral_comp_comm (hint j)).trans
              (congrArg (innerSL ℂ (χ j))
                (semigroup_boundaryState sys hTimeRefl (αs j) hτ G).symm)
        _ = 0 := h τ hτ G hgs'
    have hfun := (hF.ae_eq_iff_eq volume continuous_const).1 hae
    exact fun x ↦ congrFun hfun x
  intro ζ hζ
  refine eq_zero_on_forwardTubeSet_of_wick_zero (H := H)
    (fun j₀ μ₀ ζ₀ hζ₀ ↦ tubeFn_coord_differentiableAt_of_differentiableOn hH j₀ μ₀ ζ₀ hζ₀)
    (fun τ y hτ ↦ ?_) ζ hζ
  have hpt : (fun j : Fin (0 + 1) ↦ wickVec4 (τ j) (y j)) =
      stateTubeDiff 0 timeAxisEta (τ 0) (fun _ μ ↦ if μ = 0 then 0 else y 0 μ) := by
    funext j μ
    refine Fin.cases ?_ (fun i ↦ i.elim0) j
    by_cases hμ : μ = 0
    · subst hμ
      have h0 : timeAxisEta 0 = 1 := by simp [timeAxisEta]
      change Complex.I * ((τ 0 : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) + Complex.I * ((τ 0 * timeAxisEta 0 : ℝ) : ℂ)
      rw [h0, mul_one, Complex.ofReal_zero]
      exact (zero_add _).symm
    · have h1 : wickVec4 (τ 0) (y 0) μ = ((y 0 μ : ℝ) : ℂ) := ite_eq_right hμ
      have h2 : (if μ = 0 then (0 : ℝ) else y 0 μ) = y 0 μ := ite_eq_right hμ
      change wickVec4 (τ 0) (y 0) μ = (((if μ = 0 then (0 : ℝ) else y 0 μ) : ℝ) : ℂ) +
        Complex.I * ((τ 0 * timeAxisEta μ : ℝ) : ℂ)
      rw [h1, h2, timeAxisEta_of_ne hμ, mul_zero, Complex.ofReal_zero, mul_zero, add_zero]
  rw [hpt]
  exact hzero (τ 0) (hτ 0) _

/-- A shift of a test function of compact support has compact support. -/
theorem hasCompactSupport_shift {n : ℕ} (a : Spacetime4) {g : SchwartzMap (SpacetimeN n) ℂ}
    (hg : HasCompactSupport g) : HasCompactSupport (schwartzShiftN n a g) := by
  have h := hg.comp_homeomorph (Homeomorph.subRight (fun _ : Fin n ↦ a))
  have h1 : (schwartzShiftN n a g : SpacetimeN n → ℂ) =
      g ∘ Homeomorph.subRight (fun _ : Fin n ↦ a) := by
    funext x
    rfl
  rw [h1]
  exact h

/-- **THE TUBE KERNEL OF A CHANNEL LIES IN THE CLOSURE OF ITS STATES**: a vector orthogonal to
the state of the channel at every test function of compact support is orthogonal to the tube kernel
of the channel at every point of the forward tube. The real-time evolution keeps these states, so
the vector sees none of them at a real time, hence at no Euclidean time. -/
theorem inner_kernel_eq_zero_of_orthogonal (α : FullChannelIdx4D)
    (χ : OSHilbertC (mcOSData sys.hmc_os))
    (h : ∀ g : SchwartzMap (SpacetimeN (0 + 1)) ℂ, HasCompactSupport g →
      ⟪χ, boundaryState sys hTimeRefl α g⟫_ℂ = 0) :
    ∀ ζ ∈ ForwardTubeSet (0 + 1), ⟪χ, mcSystemTubeStateKernel0 sys hTimeRefl α ζ⟫_ℂ = 0 := by
  intro ζ hζ
  have h1 := sum_inner_kernel_eq_zero sys hTimeRefl (fun _ : Fin 1 ↦ α) (fun _ ↦ χ)
    (fun τ hτ g hg ↦ by
      have h0 := inner_osEvolve_eq_zero_of_real_time (mcOSData sys.hmc_os) χ
        (boundaryState sys hTimeRefl α g)
        (fun t ↦ by rw [realTime_boundaryState]; exact h _ (hasCompactSupport_shift _ hg))
        (z := (τ : ℂ))
        (by simpa using hτ.le)
      have h2 : osEvolve (mcOSData sys.hmc_os) (τ : ℂ) =
        osSemigroupC (mcOSData sys.hmc_os) τ := osEvolve_ofReal _ hτ
      rw [h2] at h0
      rw [Fin.sum_univ_one]
      exact h0) ζ hζ
  rw [Fin.sum_univ_one] at h1
  exact h1

/-! ## Section 3. The vector of a channel at a test function at positive Euclidean times -/

/-- **A TIME-POSITIVE TEST FUNCTION**: its support lies in the ball of radius `R`, at times at
least `t`. -/
structure TimePositive (R t : ℝ) (f : SchwartzMap Spacetime4 ℂ) : Prop where
  /-- The support lies in the ball of radius `R`. -/
  bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  /-- The support lies at times at least `t`. -/
  pos : ∀ v : Spacetime4, f v ≠ 0 → t ≤ v 0

/-- **THE REFLECTED PAIR OF TWO TIME-POSITIVE TEST FUNCTIONS**: the conjugate of `f` at the
reflected first point times `g` at the second point, a test function off the diagonal. -/
def reflPairOf {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f g : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hg : TimePositive R t g) : OffDiagSchwartzSubmodule 2 := by
  let θf : SchwartzMap Spacetime4 ℂ :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f)
  have hθ_ne : ∀ v : Spacetime4, θf v ≠ 0 → f (timeReflEquiv4 v) ≠ 0 := by
    intro v hv h0
    apply hv
    change star (f (timeReflEquiv4 v)) = 0
    rw [h0, star_zero]
  have hθ_time : ∀ v : Spacetime4, θf v ≠ 0 → t ≤ -(v 0) :=
    fun v hv ↦ hf.pos _ (hθ_ne v hv)
  have hpair_bdd : ∀ k : Fin 2, ∀ v : Spacetime4, (![θf, g] k) v ≠ 0 →
      euclidNormSq4 v ≤ R ^ 2 := by
    intro k v hv
    fin_cases k
    · have hnorm : euclidNormSq4 (timeReflEquiv4 v) = euclidNormSq4 v := by
        rw [euclidNormSq4_eq, euclidNormSq4_eq]
        simp
      rw [← hnorm]
      exact hf.bdd _ (hθ_ne v hv)
    · exact hg.bdd v hv
  have hpair_sep : ∀ i j : Fin 2, i ≠ j → ∀ u v : Spacetime4,
      (![θf, g] i) u ≠ 0 → (![θf, g] j) v ≠ 0 → (2 * t) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have hu0 : t ≤ -(u 0) := hθ_time u hu
      have hv0 : t ≤ v 0 := hg.pos v hv
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · have hv0 : t ≤ -(v 0) := hθ_time v hv
      have hu0 : t ≤ u 0 := hg.pos u hu
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · exact (hij rfl).elim
  exact ⟨schwartzProdOfCpt 2 R ![θf, g] hR hpair_bdd,
    ⟨2 * t, R, schwartzProdOfCpt_isOffDiagWithSep 2 ![θf, g] (by positivity) hR hpair_bdd
      hpair_sep⟩⟩

/-- The value of the reflected pair of two time-positive test functions. -/
theorem reflPairOf_apply {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f g : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hg : TimePositive R t g) (x : SpacetimeN 2) :
    (reflPairOf hR ht hf hg).1 x = (starRingEnd ℂ) (f (timeReflEquiv4 (x 0))) * g (x 1) := by
  have h : (reflPairOf hR ht hf hg).1 x =
      ∏ k : Fin 2, ((![SchwartzMap.postcompCLM (𝕜 := ℝ)
        (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f), g] :
          Fin 2 → SchwartzMap Spacetime4 ℂ) k) (x k) := rfl
  rw [h, Fin.prod_univ_two]
  rfl

/-- At one test function the reflected pair is the reflected pair of the library. -/
theorem reflPairOf_self {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) :
    reflPairOf hR ht hf hf = reflPairOffDiag R hR t ht f hf.bdd hf.pos :=
  Subtype.ext (SchwartzMap.ext fun x ↦ (reflPairOf_apply hR ht hf hf x).trans
    (reflPair_apply R hR t ht f hf.bdd hf.pos x).symm)

/-- A Euclidean point at a positive time lies in the forward tube. -/
theorem stateWickDiff_mem {y : Spacetime4} (hy : 0 < y 0) :
    stateWickDiff 0 (fun _ ↦ y) ∈ ForwardTubeSet (0 + 1) := by
  intro j
  have heq : stateWickDiff 0 (fun _ ↦ y) j = wickVec4 (y 0) y := by
    funext μ
    refine Fin.cases ?_ (fun i ↦ i.elim0) j
    rfl
  rw [heq]
  exact imVec4_wickVec4 hy y

/-- **THE VECTOR OF A CHANNEL AT A TEST FUNCTION AT POSITIVE EUCLIDEAN TIMES**: the integral of
the test function against the tube kernel of the channel at the Euclidean points. -/
def euclideanVector (α : FullChannelIdx4D) (f : SchwartzMap Spacetime4 ℂ) :
    OSHilbertC (mcOSData sys.hmc_os) :=
  ∫ y : Spacetime4, f y • mcSystemTubeStateKernel0 sys hTimeRefl α (stateWickDiff 0 fun _ ↦ y)

/-- The integrand of the vector of a channel is integrable. -/
theorem integrable_euclideanVector (α : FullChannelIdx4D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f) :
    Integrable (fun y : Spacetime4 ↦
      f y • mcSystemTubeStateKernel0 sys hTimeRefl α (stateWickDiff 0 fun _ ↦ y)) volume := by
  let Kc : Set Spacetime4 := Metric.closedBall 0 R ∩ {v | t ≤ v 0}
  have hKc : IsCompact Kc :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const (continuous_apply 0))
  have hW : Continuous (fun y : Spacetime4 ↦ stateWickDiff 0 (fun _ ↦ y)) := by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    refine Fin.cases ?_ (fun i ↦ i.elim0) j
    by_cases hμ : μ = 0
    · simp only [stateWickDiff, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
    · simp only [stateWickDiff, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
  have hcont : ContinuousOn (fun y : Spacetime4 ↦
      f y • mcSystemTubeStateKernel0 sys hTimeRefl α (stateWickDiff 0 fun _ ↦ y)) Kc :=
    f.continuous.continuousOn.smul
      ((kernel_differentiableOn sys hTimeRefl α).continuousOn.comp hW.continuousOn
        fun y hy ↦ stateWickDiff_mem (lt_of_lt_of_le ht hy.2))
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 (hcont.integrableOn_compact hKc)
  intro y hy
  have hfy : f y ≠ 0 := fun h0 ↦ hy (by simp only [h0, zero_smul])
  refine ⟨?_, hf.pos y hfy⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
  intro μ
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ hR.le
  exact (Finset.single_le_sum (f := fun ν ↦ (y ν) ^ 2) (fun ν _ ↦ sq_nonneg (y ν))
    (Finset.mem_univ μ)).trans (hf.bdd y hfy)

/-- The points of a reflected pair joined at the seam are the Euclidean difference of the pair. -/
theorem seamJoin_reflected (x : SpacetimeN 2) :
    seamJoin 0 0 (stateWickDiff 0 fun _ ↦ timeReflEquiv4 (x 0)) (stateWickDiff 0 fun _ ↦ x 1) =
      wickDiff 1 x := by
  funext j μ
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hj
  have hs : seamJoin 0 0 (stateWickDiff 0 fun _ ↦ timeReflEquiv4 (x 0))
      (stateWickDiff 0 fun _ ↦ x 1) (0 : Fin 1) μ =
      stateWickDiff 0 (fun _ ↦ x 1) 0 μ -
        star (stateWickDiff 0 (fun _ ↦ timeReflEquiv4 (x 0)) 0 μ) := rfl
  rw [hs]
  by_cases hμ : μ = 0
  · subst hμ
    have h1 : stateWickDiff 0 (fun _ ↦ x 1) 0 0 = Complex.I * ((x 1 0 : ℝ) : ℂ) := rfl
    have h2 : stateWickDiff 0 (fun _ ↦ timeReflEquiv4 (x 0)) 0 0 =
        Complex.I * ((-(x 0 0) : ℝ) : ℂ) := rfl
    have h3 : wickDiff 1 x (0 : Fin 1) 0 = Complex.I * ((x 1 0 - x 0 0 : ℝ) : ℂ) := rfl
    rw [h1, h2, h3, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · have h1 : stateWickDiff 0 (fun _ ↦ x 1) 0 μ = ((x 1 μ : ℝ) : ℂ) := ite_eq_right hμ
    have h2 : stateWickDiff 0 (fun _ ↦ timeReflEquiv4 (x 0)) 0 μ = ((x 0 μ : ℝ) : ℂ) := by
      have h4 : timeReflEquiv4 (x 0) μ = x 0 μ := ite_eq_right hμ
      have h5 : stateWickDiff 0 (fun _ ↦ timeReflEquiv4 (x 0)) 0 μ =
        ((timeReflEquiv4 (x 0) μ : ℝ) : ℂ) := ite_eq_right hμ
      rw [h5, h4]
    have h3 : wickDiff 1 x (0 : Fin 1) μ = ((x 1 μ - x 0 μ : ℝ) : ℂ) := ite_eq_right hμ
    rw [h1, h2, h3, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring

/-- The inner product of two integrals over the points of spacetime, the first at the reflected
point, is the integral of the inner products over the pairs of points. -/
theorem inner_integral_eq_integral_pair {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {Ga Gb : Spacetime4 → X} (hGa : Integrable Ga volume)
    (hGb : Integrable Gb volume) :
    ⟪∫ a, Ga a, ∫ b, Gb b⟫_ℂ =
      ∫ x : SpacetimeN 2, ⟪Ga (timeReflEquiv4 (x 0)), Gb (x 1)⟫_ℂ := by
  have hGaθ : Integrable (fun a : Spacetime4 ↦ Ga (timeReflEquiv4 a)) volume :=
    (measurePreserving_timeRefl.integrable_comp hGa.aestronglyMeasurable).2 hGa
  have hprod : Integrable (fun z : Spacetime4 × Spacetime4 ↦
      ⟪Ga (timeReflEquiv4 z.1), Gb z.2⟫_ℂ) (volume.prod volume) :=
    Integrable.op_fst_snd (op := fun u v : X ↦ ⟪u, v⟫_ℂ)
      continuous_inner ⟨1, fun u v ↦ by rw [one_mul]; exact norm_inner_le_norm u v⟩ hGaθ hGb
  have hleft : ∀ c : X, ⟪∫ a, Ga a, c⟫_ℂ = ∫ a, ⟪Ga a, c⟫_ℂ := fun c ↦
    calc ⟪∫ a, Ga a, c⟫_ℂ = (starRingEnd ℂ) ⟪c, ∫ a, Ga a⟫_ℂ := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) (∫ a, ⟪c, Ga a⟫_ℂ) :=
          congrArg (starRingEnd ℂ) ((innerSL ℂ c).integral_comp_comm hGa).symm
      _ = ∫ a, (starRingEnd ℂ) ⟪c, Ga a⟫_ℂ := integral_conj.symm
      _ = ∫ a, ⟪Ga a, c⟫_ℂ :=
          integral_congr_ae (Eventually.of_forall fun a ↦ inner_conj_symm _ _)
  calc ⟪∫ a, Ga a, ∫ b, Gb b⟫_ℂ
      = ∫ a, ⟪Ga a, ∫ b, Gb b⟫_ℂ := hleft _
    _ = ∫ a, ⟪Ga (timeReflEquiv4 a), ∫ b, Gb b⟫_ℂ :=
        (integral_timeRefl fun a ↦ ⟪Ga a, ∫ b, Gb b⟫_ℂ).symm
    _ = ∫ a, ∫ b, ⟪Ga (timeReflEquiv4 a), Gb b⟫_ℂ :=
        integral_congr_ae (Eventually.of_forall fun a ↦
          ((innerSL ℂ (Ga (timeReflEquiv4 a))).integral_comp_comm hGb).symm)
    _ = ∫ z : Spacetime4 × Spacetime4, ⟪Ga (timeReflEquiv4 z.1), Gb z.2⟫_ℂ :=
        (integral_prod (fun z : Spacetime4 × Spacetime4 ↦
          ⟪Ga (timeReflEquiv4 z.1), Gb z.2⟫_ℂ) hprod).symm
    _ = ∫ x : SpacetimeN 2, ⟪Ga (timeReflEquiv4 (x 0)), Gb (x 1)⟫_ℂ :=
        ((volume_preserving_finTwoArrow Spacetime4).integral_comp'
          (fun z : Spacetime4 × Spacetime4 ↦ ⟪Ga (timeReflEquiv4 z.1), Gb z.2⟫_ℂ)).symm

/-- Where the reflected pair of two time-positive test functions is not zero, its second point is
later than its first point. -/
theorem reflPairOf_ordered {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f g : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) (hg : TimePositive R t g) (x : SpacetimeN 2)
    (hx : (reflPairOf hR ht hf hg).1 x ≠ 0) (j : Fin 1) : 0 < x j.succ 0 - x j.castSucc 0 := by
  rw [reflPairOf_apply] at hx
  have h0 : t ≤ (timeReflEquiv4 (x 0)) 0 := hf.pos _ fun h ↦ hx (by rw [h, map_zero, zero_mul])
  have h1 : t ≤ x 1 0 := hg.pos _ fun h ↦ hx (by rw [h, mul_zero])
  have h2 : (timeReflEquiv4 (x 0)) 0 = -(x 0 0) := rfl
  rw [h2] at h0
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  change 0 < x 1 0 - x 0 0
  linarith

/-- At every pair of points: the reflected pair of two time-positive test functions times the
tube kernel at the Euclidean difference is the inner product of the two integrands. -/
theorem reflPairOf_mul_kernel (α β : FullChannelIdx4D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f g : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f) (hg : TimePositive R t g)
    (x : SpacetimeN 2) :
    (reflPairOf hR ht hf hg).1 x *
        mcSystemTubeKernel sys hTimeRefl 1 ![α, β] (wickDiff 1 x) =
      ⟪f (timeReflEquiv4 (x 0)) • mcSystemTubeStateKernel0 sys hTimeRefl α
          (stateWickDiff 0 fun _ ↦ timeReflEquiv4 (x 0)),
        g (x 1) • mcSystemTubeStateKernel0 sys hTimeRefl β (stateWickDiff 0 fun _ ↦ x 1)⟫_ℂ := by
  rw [reflPairOf_apply]
  by_cases h0 : f (timeReflEquiv4 (x 0)) = 0
  · rw [h0, map_zero, zero_mul, zero_mul, zero_smul, inner_zero_left]
  by_cases h1 : g (x 1) = 0
  · rw [h1, mul_zero, zero_mul, zero_smul, inner_zero_right]
  have hs := inner_kernel_kernel sys hTimeRefl α β
    (stateWickDiff_mem (lt_of_lt_of_le ht (hf.pos _ h0)))
    (stateWickDiff_mem (lt_of_lt_of_le ht (hg.pos _ h1)))
  rw [seamJoin_reflected] at hs
  rw [← hs, inner_smul_left, inner_smul_right, mul_assoc]

/-- The two-point function of the limit at a reflected pair, times the two phases, is the integral
of the pair against the tube kernel. -/
theorem phases_mul_reflPairOf (α β : FullChannelIdx4D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f g : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f) (hg : TimePositive R t g) :
    fullWickPhase4D (canonicalWickPhaseInr θ_sign) α *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) β *
        S_mix 2 ![α, β] (reflPairOf hR ht hf hg) =
      ∫ x : SpacetimeN 2, (reflPairOf hR ht hf hg).1 x *
        mcSystemTubeKernel sys hTimeRefl 1 ![α, β] (wickDiff 1 x) := by
  have h2 : (∏ i : Fin 2, fullWickPhase4D (canonicalWickPhaseInr θ_sign) (![α, β] i)) =
      fullWickPhase4D (canonicalWickPhaseInr θ_sign) α *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) β := Fin.prod_univ_two _
  rw [← h2]
  exact mcSystemTubeKernel_bridge sys hTimeRefl 1 ![α, β] (reflPairOf hR ht hf hg)
    (reflPairOf_ordered hR ht hf hg)

/-- **THE INNER PRODUCTS OF THE VECTORS OF THE CHANNELS ARE THEIR REFLECTED PAIRS**, up to the
phases of the channels: the inner product of the vector of `α` at `f` and of the vector of `β` at
`g`, two time-positive test functions, is the two-point function of the limit at `α`, `β` and the
reflected pair of `f` and `g`, times the two phases. -/
theorem inner_euclideanVector (α β : FullChannelIdx4D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f g : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f) (hg : TimePositive R t g) :
    ⟪euclideanVector sys hTimeRefl α f, euclideanVector sys hTimeRefl β g⟫_ℂ =
      fullWickPhase4D (canonicalWickPhaseInr θ_sign) α *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) β *
        S_mix 2 ![α, β] (reflPairOf hR ht hf hg) := by
  rw [phases_mul_reflPairOf sys hTimeRefl α β hR ht hf hg]
  refine (inner_integral_eq_integral_pair (integrable_euclideanVector sys hTimeRefl α hR ht hf)
    (integrable_euclideanVector sys hTimeRefl β hR ht hg)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    (reflPairOf_mul_kernel sys hTimeRefl α β hR ht hf hg x).symm)

/-- The test functions of compact support, as a subspace. -/
def compactlySupported : Submodule ℂ (SchwartzMap (SpacetimeN (0 + 1)) ℂ) where
  carrier := {g | HasCompactSupport g}
  add_mem' := by
    intro g h hg hh
    have hg' : HasCompactSupport (g : SpacetimeN (0 + 1) → ℂ) := hg
    have hh' : HasCompactSupport (h : SpacetimeN (0 + 1) → ℂ) := hh
    exact hg'.add hh'
  zero_mem' := by
    change HasCompactSupport (0 : SpacetimeN (0 + 1) → ℂ)
    exact HasCompactSupport.zero
  smul_mem' := by
    intro c g hg
    have hg' : HasCompactSupport (g : SpacetimeN (0 + 1) → ℂ) := hg
    refine hg'.mono fun x hx h0 ↦ hx ?_
    change c • g x = 0
    rw [h0, smul_zero]

/-- The vector of a channel at positive Euclidean times lies in the closure of the states of the
channel at the test functions of compact support. -/
theorem euclideanVector_mem_closure (α : FullChannelIdx4D) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    {f : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f) :
    euclideanVector sys hTimeRefl α f ∈
      closure (boundaryState sys hTimeRefl α '' {g | HasCompactSupport g}) := by
  let P : Submodule ℂ (OSHilbertC (mcOSData sys.hmc_os)) :=
    compactlySupported.map (boundaryState sys hTimeRefl α).toLinearMap
  have horth : euclideanVector sys hTimeRefl α f ∈ Pᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro χ hχ
    have h0 := inner_kernel_eq_zero_of_orthogonal sys hTimeRefl α χ fun g hg ↦
      (Submodule.mem_orthogonal' _ _).1 hχ _ ⟨g, hg, rfl⟩
    have hint := integrable_euclideanVector sys hTimeRefl α hR ht hf
    have h1 : ⟪χ, euclideanVector sys hTimeRefl α f⟫_ℂ = ∫ y : Spacetime4,
        ⟪χ, f y • mcSystemTubeStateKernel0 sys hTimeRefl α (stateWickDiff 0 fun _ ↦ y)⟫_ℂ :=
      ((innerSL ℂ χ).integral_comp_comm hint).symm
    rw [h1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    change ⟪χ, f y • mcSystemTubeStateKernel0 sys hTimeRefl α (stateWickDiff 0 fun _ ↦ y)⟫_ℂ = 0
    by_cases hy : f y = 0
    · rw [hy, zero_smul, inner_zero_right]
    · rw [inner_smul_right, h0 _ (stateWickDiff_mem (lt_of_lt_of_le ht (hf.pos y hy))), mul_zero]
  rw [Submodule.orthogonal_orthogonal_eq_closure] at horth
  exact horth

/-- A relation between the states of the channels at every test function of compact support is a
relation between their vectors at positive Euclidean times. -/
theorem sum_euclideanVector_eq_zero {ι : Type*} [Fintype ι] (αs : ι → FullChannelIdx4D)
    (c : ι → ℂ)
    (h : ∀ g : SchwartzMap (SpacetimeN (0 + 1)) ℂ, HasCompactSupport g →
      ∑ j, c j • boundaryState sys hTimeRefl (αs j) g = 0)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ}
    (hf : TimePositive R t f) :
    ∑ j, c j • euclideanVector sys hTimeRefl (αs j) f = 0 := by
  have hV : ∀ ζ ∈ ForwardTubeSet (0 + 1),
      ∑ j, c j • mcSystemTubeStateKernel0 sys hTimeRefl (αs j) ζ = 0 := by
    intro ζ hζ
    refine ext_inner_left ℂ fun χ ↦ ?_
    have h1 := sum_inner_kernel_eq_zero sys hTimeRefl αs (fun j ↦ (starRingEnd ℂ) (c j) • χ)
      (fun τ hτ g hg ↦ by
        have h2 : ∑ j, ⟪(starRingEnd ℂ) (c j) • χ, osSemigroupC (mcOSData sys.hmc_os) τ
              (boundaryState sys hTimeRefl (αs j) g)⟫_ℂ =
            ⟪χ, osSemigroupC (mcOSData sys.hmc_os) τ
              (∑ j, c j • boundaryState sys hTimeRefl (αs j) g)⟫_ℂ := by
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_conj]
        exact h2.trans (by rw [h g hg, map_zero, inner_zero_right])) ζ hζ
    rw [inner_zero_right, inner_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    change ⟪χ, c j • mcSystemTubeStateKernel0 sys hTimeRefl (αs j) ζ⟫_ℂ =
      ⟪(starRingEnd ℂ) (c j) • χ, mcSystemTubeStateKernel0 sys hTimeRefl (αs j) ζ⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_conj]
  have hint : ∀ j, Integrable (fun y : Spacetime4 ↦ c j • (f y •
      mcSystemTubeStateKernel0 sys hTimeRefl (αs j) (stateWickDiff 0 fun _ ↦ y))) volume :=
    fun j ↦ (integrable_euclideanVector sys hTimeRefl (αs j) hR ht hf).smul (c j)
  have h1 : ∑ j, c j • euclideanVector sys hTimeRefl (αs j) f =
      ∫ y : Spacetime4, ∑ j, c j • (f y •
        mcSystemTubeStateKernel0 sys hTimeRefl (αs j) (stateWickDiff 0 fun _ ↦ y)) := by
    rw [integral_finsetSum _ fun j _ ↦ hint j]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_smul _ _).symm
  rw [h1]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  change ∑ j, c j • (f y •
    mcSystemTubeStateKernel0 sys hTimeRefl (αs j) (stateWickDiff 0 fun _ ↦ y)) = 0
  by_cases hy : f y = 0
  · simp only [hy, zero_smul, smul_zero, Finset.sum_const_zero]
  · have hm := hV _ (stateWickDiff_mem (lt_of_lt_of_le ht (hf.pos y hy)))
    simp_rw [smul_comm (c _) (f y)]
    rw [← Finset.smul_sum, hm, smul_zero]

/-! ## Section 4. One determinant for a family of channels -/

/-- A test function of compact support has its support in a ball of the Euclidean norm. -/
theorem exists_radius {f : SchwartzMap Spacetime4 ℂ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Spacetime4)
  refine ⟨2 * (|r| + 1), by positivity, fun v hv ↦ ?_⟩
  have h1 : ‖v‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr (subset_tsupport _ hv)
  have h2 : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (|r| + 1) ^ 2 := fun μ ↦ by
    have h3 : |v μ| ≤ |r| + 1 := by
      have h4 : ‖v μ‖ ≤ ‖v‖ := norm_le_pi_norm v μ
      rw [Real.norm_eq_abs] at h4
      linarith [le_abs_self r]
    exact sq_le_sq' (by linarith [neg_abs_le (v μ)]) (by linarith [le_abs_self (v μ)])
  calc euclidNormSq4 v ≤ ∑ _μ : Fin 4, (|r| + 1) ^ 2 := Finset.sum_le_sum fun μ _ ↦ h2 μ
    _ = (2 * (|r| + 1)) ^ 2 := by
        rw [Fin.sum_univ_four]
        ring

/-- **LINEARLY INDEPENDENT CHANNEL MAPS AND LINEARLY INDEPENDENT CHANNEL STATES, FROM ONE
DETERMINANT OF OVERLAPS.** For a tensor system of the limit with its law of the time reflection:
channels `αs 1, ..., αs D` at ONE time-positive test function `f`, and any channels
`βs 1, ..., βs D`, each with its own time-positive test function `gs j`. If the matrix of the
two-point functions of `αs i` and `βs j` at the reflected pair of `f` and `gs j` has a determinant
that is not zero, then the channel maps of the `αs i` are linearly independent, and there are test
functions `g 1, ..., g D` of compact support at which the states of the `αs i` are linearly
independent. The entries are, up to the phases, the inner products of the vectors of the channels
at positive Euclidean times; a relation of the maps is a relation of these vectors; and each
vector lies in the closure of the states of its channel, linear independence being an open
condition. -/
theorem channels_independent_of_det_ne_zero {D : ℕ} (αs βs : Fin D → FullChannelIdx4D)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) {f : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f)
    {gs : Fin D → SchwartzMap Spacetime4 ℂ} (hgs : ∀ j, TimePositive R t (gs j))
    (hdet : (Matrix.of fun i j : Fin D ↦
      S_mix 2 ![αs i, βs j] (reflPairOf hR ht hf (hgs j))).det ≠ 0) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    LinearIndependent ℂ (fun i : Fin D ↦ ch (αs i)) ∧
    ∃ g : Fin D → SchwartzMap Spacetime4 ℂ, (∀ i : Fin D, HasCompactSupport (g i)) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ ch (αs i) (g i)) := by
  intro W_sys hpos_sys ch
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_ne : ∀ β, w β ≠ 0 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).2
  let M : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j : Fin D ↦
    S_mix 2 ![αs i, βs j] (reflPairOf hR ht hf (hgs j))
  let e : Fin D → OSHilbertC (mcOSData sys.hmc_os) := fun i ↦
    euclideanVector sys hTimeRefl (αs i) f
  let u : Fin D → OSHilbertC (mcOSData sys.hmc_os) := fun j ↦
    euclideanVector sys hTimeRefl (βs j) (gs j)
  have he : ∀ c : Fin D → ℂ, ∑ i, c i • e i = 0 → ∀ i, c i = 0 := by
    intro c hc
    have hM : (fun i ↦ (starRingEnd ℂ) (c i) * w (αs i)) ᵥ* M = 0 := by
      funext j
      have h1 : ⟪∑ i, c i • e i, u j⟫_ℂ = 0 := by rw [hc, inner_zero_left]
      have h2 : w (βs j) * ((fun i ↦ (starRingEnd ℂ) (c i) * w (αs i)) ᵥ* M) j = 0 := by
        refine Eq.trans ?_ h1
        change w (βs j) * ∑ i, (starRingEnd ℂ) (c i) * w (αs i) * M i j = _
        rw [sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left]
        have h3 : ⟪e i, u j⟫_ℂ = w (αs i) * w (βs j) * M i j :=
          inner_euclideanVector sys hTimeRefl (αs i) (βs j) hR ht hf (hgs j)
        rw [h3]
        ring
      exact (mul_eq_zero.1 h2).resolve_left (hw_ne (βs j))
    have h3 := Matrix.eq_zero_of_vecMul_eq_zero hdet hM
    intro i
    have h4 : (starRingEnd ℂ) (c i) * w (αs i) = 0 := congrFun h3 i
    exact (map_eq_zero (starRingEnd ℂ)).1 ((mul_eq_zero.1 h4).resolve_right (hw_ne (αs i)))
  let toOne : SchwartzMap (SpacetimeN 1) ℂ →L[ℂ] SchwartzMap Spacetime4 ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE.symm
  have hch : ∀ (β : FullChannelIdx4D) (g : SchwartzMap (SpacetimeN 1) ℂ),
      ch β (toOne g) = mcGNSState W_sys hpos_sys 1 ![β] g := by
    intro β g
    have hg : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE (toOne g) = g := by
      ext x
      change g (onePtSpacetimeCLE.symm (onePtSpacetimeCLE x)) = g x
      rw [onePtSpacetimeCLE.symm_apply_apply]
    change mcGNSState W_sys hpos_sys 1 ![β]
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE (toOne g)) = _
    rw [hg]
  have hmove : ∀ (c : Fin D → ℂ) (g : Fin D → SchwartzMap (SpacetimeN 1) ℂ),
      ∑ j, c j • ch (αs j) (toOne (g j)) = 0 →
      ∑ j, c j • boundaryState sys hTimeRefl (αs j) (g j) = 0 := by
    intro c g hc
    refine sum_smul_eq_zero_of_inner_eq (fun j ↦ ch (αs j) (toOne (g j))) _ (fun i j ↦ ?_) c hc
    change ⟪ch (αs i) (toOne (g i)), ch (αs j) (toOne (g j))⟫_ℂ =
      ⟪boundaryState sys hTimeRefl (αs i) (g i), boundaryState sys hTimeRefl (αs j) (g j)⟫_ℂ
    rw [hch, hch]
    exact (inner_boundaryState sys hTimeRefl (αs i) (αs j) (g i) (g j)).symm
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, ?_⟩
  · refine he c (sum_euclideanVector_eq_zero sys hTimeRefl αs c (fun g _ ↦ ?_) hR ht hf)
    refine hmove c (fun _ ↦ g) ?_
    have h2 : (∑ i, c i • ch (αs i)) (toOne g) = ∑ i, c i • ch (αs i) (toOne g) := by
      simp only [_root_.sum_apply, _root_.smul_apply]
    exact h2.symm.trans (by rw [hc]; rfl)
  · have hLI : LinearIndependent ℂ e := Fintype.linearIndependent_iff.2 he
    have hcl : e ∈ closure (Set.pi Set.univ fun i : Fin D ↦
        boundaryState sys hTimeRefl (αs i) '' {g | HasCompactSupport g}) := by
      rw [closure_pi_set]
      exact fun i _ ↦ euclideanVector_mem_closure sys hTimeRefl (αs i) hR ht hf
    obtain ⟨v, hv, hLIv⟩ :=
      ((mem_closure_iff_frequently.1 hcl).and_eventually hLI.eventually).exists
    have hv' : ∀ i : Fin D, ∃ y : SchwartzMap (SpacetimeN (0 + 1)) ℂ, HasCompactSupport y ∧
        boundaryState sys hTimeRefl (αs i) y = v i := fun i ↦ hv i (Set.mem_univ i)
    choose g hgc hg using hv'
    refine ⟨fun i ↦ toOne (g i), fun i ↦
      (hgc i).comp_homeomorph onePtSpacetimeCLE.symm.toHomeomorph,
      Fintype.linearIndependent_iff.2 fun c hc ↦ ?_⟩
    have h1 := hmove c g hc
    simp_rw [hg] at h1
    exact Fintype.linearIndependent_iff.1 hLIv c h1

end System

/-! ## Section 5. The determinant at the lattice -/

/-- **LINEARLY INDEPENDENT CHANNEL MAPS AND STATES AT EVERY LIMIT, FROM ONE DETERMINANT OF OVERLAPS
AT THE LATTICE.** At the identity cover, for a tower whose channel observables have the mean zero:
channels `αs 1, ..., αs D` at one time-positive test function `f`, and any channels
`βs 1, ..., βs D`, each with its own time-positive test function. If at all large rungs the
determinant of the matrix of the reflected two-point functions of the centred, scaled raw fields
of `αs i` and `βs j` at the lattice is at least `δ > 0` in absolute value, then at every limit of
the mixed Schwinger functions of the centred tower along a subsequence, for every tensor system
and the law of the time reflection, the channel maps of the `αs i` are linearly independent, and
there are test functions of compact support at which their states are linearly independent and
orthogonal to the vacuum. -/
theorem identityCover_channels_independent_of_overlap_floor
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K ν₀ : ℕ → ℕ) (hν₀ : StrictMono ν₀)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hmean0 :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (α : FullChannelIdx4D) (m : ℕ),
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0)
    (θ_sign : FullChannelIdx4D → ℝ) {D : ℕ} (αs βs : Fin D → FullChannelIdx4D)
    {R t δ : ℝ} (hR : 0 < R) (ht : 0 < t) (hδ : 0 < δ)
    {f : SchwartzMap Spacetime4 ℂ} (hf : TimePositive R t f)
    {gs : Fin D → SchwartzMap Spacetime4 ℂ} (hgs : ∀ j, TimePositive R t (gs j))
    (hover :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      ∀ᶠ m : ℕ in atTop,
        δ ≤ ‖(Matrix.of fun i j : Fin D ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
            ![centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv (αs i) m),
              centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (βs j)))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv (βs j) m)]
            (reflPairOf hR ht hf (hgs j)).1).det‖)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (μ : ℕ → ℕ) (hμ : StrictMono μ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    LinearIndependent ℂ (fun i : Fin D ↦ ch (αs i)) ∧
    ∃ g : Fin D → SchwartzMap Spacetime4 ℂ, (∀ i : Fin D, HasCompactSupport (g i)) ∧
      (∀ i : Fin D, ⟪Ω_f, ch (αs i) (g i)⟫_ℂ = 0) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ ch (αs i) (g i)) := by
  intro W_sys hpos_sys ch Ω_f
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun β k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' β k
  let F₂ : Fin D → OffDiagSchwartzSubmodule 2 := fun j ↦ reflPairOf hR ht hf (hgs j)
  have hν : StrictMono ν := hν₀.comp hμ
  have hobs_eq_ν : ∀ (γ : FullChannelIdx4D) (k : ℕ),
      φ'_G γ k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr γ (ν k) :=
    fun γ k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν γ k
  let Mlat : ℕ → Matrix (Fin D) (Fin D) ℂ := fun k ↦ Matrix.of fun i j : Fin D ↦
    latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) 2
      ![φ'_G (αs i) k, φ'_G (βs j) k] (F₂ j).1
  let Mlim : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j : Fin D ↦
    S_mix 2 ![αs i, βs j] (F₂ j)
  have hlim : ∀ (a b : FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 2), Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) 2
        ![φ'_G a k, φ'_G b k] F.1) atTop (𝓝 (S_mix 2 ![a, b] F)) := fun a b F ↦ by
    have h : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) 2
          (fun i ↦ φ'_G (![a, b] i) k) F.1) atTop (𝓝 (S_mix 2 ![a, b] F)) :=
      hLat_mix 2 ![a, b] F
    refine h.congr fun k ↦ ?_
    have hfun : (fun i : Fin 2 ↦ φ'_G (![a, b] i) k) = ![φ'_G a k, φ'_G b k] := by
      funext i; fin_cases i <;> rfl
    exact congrArg (fun φ : Fin 2 → Site4D (cube4 (N'_lat k)) →
      (Link4D (cube4 (N'_lat k)) → G) → ℝ ↦ latticeMixedSchwinger L.carrier.wilsonPlaq
        (β'_G k) (cube4 (N'_lat k)) (a'_lat k) 2 φ F.1) hfun
  have hdetlim : Tendsto (fun k : ℕ ↦ ‖(Mlat k).det‖) atTop (𝓝 ‖Mlim.det‖) := by
    have hM : Tendsto Mlat atTop (𝓝 Mlim) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ hlim (αs i) (βs j) (F₂ j)
    have hc : Continuous fun A : Matrix (Fin D) (Fin D) ℂ ↦ ‖A.det‖ :=
      (Continuous.matrix_det continuous_id).norm
    exact (hc.tendsto Mlim).comp hM
  have hfl : ∀ᶠ k : ℕ in atTop, δ ≤ ‖(Mlat k).det‖ := by
    have hsw_all : ∀ γs : Fin D → FullChannelIdx4D, ∀ᶠ k : ℕ in atTop, ∀ i : Fin D,
        idcSwitchLevel base_renorm (γs i) ≤ ν k := fun γs ↦
      Filter.eventually_all.2 fun i ↦ hν.tendsto_atTop.eventually
        (Filter.eventually_ge_atTop (idcSwitchLevel base_renorm (γs i)))
    filter_upwards [hν.tendsto_atTop.eventually hover, hsw_all αs, hsw_all βs] with k hk hsw hsw'
    have hent : ∀ γ : FullChannelIdx4D, idcSwitchLevel base_renorm γ ≤ ν k →
        centredShiftScale L.carrier.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ (ν k))⁻¹ ^ (p_uv γ))
        (twoLoopBetaSchedule G L β_cross δβ (ν k)) (cube4 (twoLoopTorusSide M₁ K (ν k)))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv γ (ν k)) =
        φ'_G γ k := fun γ hγ ↦
      (centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base_renorm p_uv
        hγ (hmean0 γ (ν k))).trans (hobs_eq_ν γ k).symm
    rw [hplaq] at hk
    refine hk.trans_eq (congrArg (fun A : Matrix (Fin D) (Fin D) ℂ ↦ ‖A.det‖) ?_)
    ext i j
    exact congrArg₂ (fun u v : Site4D (cube4 (N'_lat k)) →
      (Link4D (cube4 (N'_lat k)) → G) → ℝ ↦ latticeMixedSchwinger L.carrier.wilsonPlaq
        (β'_G k) (cube4 (N'_lat k)) (a'_lat k) 2 ![u, v] (F₂ j).1) (hent _ (hsw i))
      (hent _ (hsw' j))
  have hdet : Mlim.det ≠ 0 := by
    have h1 : δ ≤ ‖Mlim.det‖ := ge_of_tendsto hdetlim hfl
    exact norm_pos_iff.1 (lt_of_lt_of_le hδ h1)
  obtain ⟨h1, g, hgc, hg⟩ := channels_independent_of_det_ne_zero sys hTimeRefl αs βs hR ht hf
    hgs hdet
  exact ⟨h1, g, hgc, fun i ↦ mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K
    ν₀ hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl (αs i) (g i), hg⟩

end ChannelFamilies

section EveryLimit

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D

open Aperanton.ThirdFloorOfTheFourKindTower4D


open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (withFourKindRows fourKindGrowth)
open Aperanton.FourKindTowerAtABaseExponent4D
  (withCurvExponent tunedTower_withFourKindRows_classLaws_atBase)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (DiffPairCarry su2_fourKindTower_weyl_excited_of_carry)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
  (su2_fourKindTower_floors_of_carries)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.FourKindTowerAtABaseExponent4D
  (classLaws_withFourKindRows_atBase withCurvExponent_pseudoscalar withCurvExponent_stress)

open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.TowerStatementAtTheReducedSurface4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

/-! ## Section 6. The families of the tower at the lattice -/

/-- **THE FLOOR OF THE OVERLAPS OF A FAMILY OF CHANNELS OF A TOWER, AT THE LATTICE.** For a tower
`b`, exponents `p_uv` and channels `αs 1, ..., αs D` along a two-loop schedule: there are ONE
time-positive test function `f` (support in the ball of radius `R`, times at least `t > 0`),
channels `βs 1, ..., βs D`, each with its own time-positive test function `gs j`, and `δ > 0`
such that at all large rungs the determinant of the matrix of the reflected two-point functions
of the centred raw fields of `αs i` and `βs j`, each scaled by its inverse power of the spacing,
at the reflected pair of `f` and `gs j`, is at least `δ` in absolute value. At `βs = αs` and
`gs j = f` it is a floor of the Gram determinant of the channels; for one channel it is a floor
of its overlap with one channel of one's choice. -/
def ChannelOverlapFloorOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) {D : ℕ}
    (αs : Fin D → FullChannelIdx4D) : Prop :=
  ∃ (R t δ : ℝ) (hR : 0 < R) (ht : 0 < t) (f : SchwartzMap Spacetime4 ℂ)
    (hf : TimePositive R t f) (βs : Fin D → FullChannelIdx4D)
    (gs : Fin D → SchwartzMap Spacetime4 ℂ) (hgs : ∀ j, TimePositive R t (gs j)),
    0 < δ ∧
    ∀ᶠ m : ℕ in atTop,
      δ ≤ ‖(Matrix.of fun i j : Fin D ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) 2
          ![centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (αs i) m),
            centredShiftScale F_sc.wilsonPlaq
              (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (βs j)))
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
              (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (βs j) m)]
          (reflPairOf hR ht hf (hgs j)).1).det‖

/-- **A CHANNEL OF A FAMILY WITH A FLOOR OF ITS OVERLAPS, AT THE LATTICE.** The channel `α` of the
tower `b` belongs to a finite family of channels with a floor of its overlaps at the lattice. For
the family of the channel alone it is a floor of its overlap with one channel of one's choice. -/
def ChannelOfAFamilyWithOverlapFloorHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) (α : FullChannelIdx4D) : Prop :=
  ∃ (D : ℕ) (αs : Fin D → FullChannelIdx4D) (i : Fin D), αs i = α ∧
    ChannelOverlapFloorOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv αs

/-- **THE FAMILIES OF A TOWER AT THE LATTICE.** In every dimension `D`: `D` proper words and `D`
non-trivial loop monomials whose channels have the dimension at least `D`, each of the two families
of channels with a floor of its overlaps at the lattice. -/
def ChannelFamiliesOfTheTowerAtTheLatticeHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
  ∀ D : ℕ, ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D),
    (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
    (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
    (∀ i : Fin D,
      D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
    ChannelOverlapFloorOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      (fun i : Fin D ↦ embedPoly4D (w i)) ∧
    ChannelOverlapFloorOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
      (fun i : Fin D ↦ embedLoopPoly4D (p i))

/-- **THE CHARGE RELATION OF THE STRESS CHANNEL, AT EVERY LIMIT.** For a tower `b` along a
two-loop schedule, under the premises of the tower statement, at every limit of the mixed
correlators, every tensor system and the law of the time reflection: the relation between the
charge of the stress channel on a growing ball and the derivative of the test function, at
`1 ≤ r` and `1 ≤ s`. -/
def ChargeRelationOfTheTowerAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n,
                kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ms := mcGNSState W_sys hpos_sys
          ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))

/-- **THE STATES AND THE FAMILIES OF EVERY LIMIT, FROM OVERLAPS AT THE LATTICE.** For a carrier with
the plaquette function of the group and a tower `b` along a two-loop schedule: for
the channel of every proper word and of every non-trivial loop monomial, a family that contains it
and has a floor of its overlaps at the lattice; the families of the tower at the lattice; and the
charge relation at every limit give the conjuncts of every limit at the reduced surface: a state
that is not zero for every such channel, the linearly independent families of every dimension, and
the charge relation. -/
theorem reducedEveryLimitConjuncts_of_lattice_overlaps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hw : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedPoly4D w))
    (hp : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv
        (embedLoopPoly4D p))
    (hfam : ChannelFamiliesOfTheTowerAtTheLatticeHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hcharge : ChargeRelationOfTheTowerAtScheduleLimitHyp L F_faith ℓ_conf M₁ β_cross δβ K b) :
    ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L F_faith ℓ_conf M₁ β_cross δβ K
      b := by
  have hmean0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j)))
          (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
            (twoLoopBetaSchedule G L β_cross δβ)
            (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) α m 0) = 0 := by
    intro α m
    have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K) (twoLoopBetaSchedule G L β_cross δβ) b
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
      (fun k x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
    have hP : mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ)
          (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) =
        freeBaseRenorm4D L F_faith M₁ β_cross δβ K b := hrl.1
    rw [hP]
    exact hrl.2.2.2.2.2.1 α m 0
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    μ hμ S_mix hLat sys hTimeRefl
  have hone : ∀ α : FullChannelIdx4D,
      ChannelOfAFamilyWithOverlapFloorHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv α →
      ∃ (r : ℝ) (_ : 0 < r) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ r ^ 2) ∧
        mcGNSChannelState (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
          (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
          (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
          (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) α f ≠ 0 := by
    intro α hα
    obtain ⟨D, αs, i, rfl, R, t, δ, hR, ht, f, hf, βs, gs, hgs, hδ, hfl⟩ := hα
    obtain ⟨-, g, hgc, -, hLI⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
      F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
      hmean0 (kroneckerThetaSign nonTagBijectiveEmbed) αs βs hR ht hδ hf hgs hfl
      S μ hμ S_mix hLat sys hTimeRefl
    obtain ⟨r, hr, hsupp⟩ := exists_radius (hgc i)
    exact ⟨r, hr, g i, hsupp, hLI.ne_zero i⟩
  refine ⟨fun w hw' ↦ hone _ (hw w hw'), fun p hp' ↦ hone _ (hp p hp'), fun D ↦ ?_,
    hcharge hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
    μ hμ S_mix hLat sys hTimeRefl⟩
  obtain ⟨w, p, hw', hp', hdim, ⟨R, t, δ, hR, ht, f, hf, βs, gs, hgs, hδ, hfl⟩,
    ⟨R', t', δ', hR', ht', f', hf', βs', gs', hgs', hδ', hfl'⟩⟩ := hfam D
  obtain ⟨h1, g, -, hvac, h2⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
    F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    hmean0 (kroneckerThetaSign nonTagBijectiveEmbed) (fun i : Fin D ↦ embedPoly4D (w i)) βs hR ht
    hδ hf hgs hfl S μ hμ S_mix hLat sys hTimeRefl
  obtain ⟨h3, -⟩ := identityCover_channels_independent_of_overlap_floor L F_sc
    F_faith hplaq hℓ M₁ β_cross δβ K ν hν (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    hmean0 (kroneckerThetaSign nonTagBijectiveEmbed) (fun i : Fin D ↦ embedLoopPoly4D (p i)) βs'
    hR' ht' hδ' hf' hgs' hfl' S μ hμ S_mix hLat sys hTimeRefl
  exact ⟨w, p, g, hw', hp', hdim, hvac, h1, h3, h2⟩

end EveryLimit

section EndTheorem

set_option autoImplicit false
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower su2LoopSubTower_classLaws)

/-! ## Section 7. The end theorem of SU(2) with the families at the lattice -/

/-- **THE END THEOREM OF SU(2) ON THE LOOP SUBTRACTED TOWER, WITH THE OVERLAPS AT THE LATTICE.** The
end theorem of root 2650 with its hypotheses on the channels of the words and of the loop
monomials read at the lattice, each as one overlap: IF a cold schedule of the defining carrier of
SU(2); the bundle with the moment bounds of the annulus mean, the midpoint clause, the steps of
the two-point function and the steps of the smeared numbers of the four-point member along its
schedule of two loops; the tuned tower with subtractions in its loop rows and the four kinds of
rows on it, with the bounds of its factors; the steps of its three pairs; the joint excess
variance of its raw fields; its rotation conjunct, its Ward conjunct and its conjuncts of the
expansion; for the channel of every proper word and of every non-trivial loop monomial a family of
channels that contains it and has, at the lattice, a determinant of overlaps that stays away from
zero; in every dimension a family of proper words and a family of non-trivial loop monomials, each
with such a determinant; and the charge relation of its stress channel at every limit, THEN
`GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of
SU(2) are inhabited. -/
theorem su2_complete_of_cold_schedule_frequent_steps_and_lattice_overlaps_on_loop_subtracted_tower
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    {ζ_lo : ℝ} (hlo : 0 < ζ_lo)
    (hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m)
    (hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m)
    (hζL_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζL p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hζA_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζA p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (T : CurvatureRenormTower4D)
    (hT : T = su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA)
    (ζs ζp ζT ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    {c_weib : FullChannelIdx4D → ℝ} (hcw : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent canonicalReflWiredPUV q) c_weib
      (idcRawField L₂ F₂ ℓ_conf M b e K
        (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
        (withCurvExponent canonicalReflWiredPUV q)) r_UV γ_lf C_v D)
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hwov : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
      ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
        (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
        (embedPoly4D w))
    (hpov : ∀ p : ClosedLoopPoly4D,
      IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
      ChannelOfAFamilyWithOverlapFloorHyp L₂ F₂ F₂ ℓ_conf M b e K
        (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
        (embedLoopPoly4D p))
    (hfam : ChannelFamiliesOfTheTowerAtTheLatticeHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q))
    (hcharge : ChargeRelationOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  subst hT
  obtain ⟨hpolyT, hwT, htrT⟩ := su2LoopSubTower_classLaws hℓ hcs K z_diag z_tr polySub loopSub
    ζL ζA hzd_pos hζL hζA hZ_tr hzd_poly hsub_poly hloopsub_poly hlo hfig8 hem hζL_poly hζA_poly
  exact su2_complete_of_cold_schedule_frequent_steps_and_reduced_statements_on_base hℓ hz_ne hcs K
    hK h2A _ canonicalReflWiredPUV ζs ζp ζT ζW hW hpolyT hwT htrT rfl rfl rfl (fun _ ↦ rfl)
    (fun m ↦ show (1 : ℝ) * twoLoopBetaSchedule SU2Group L₂ b e m *
        (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4 =
      twoLoopBetaSchedule SU2Group L₂ b e m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4 by
        rw [one_mul])
    hrate q h0 h1 h2 canonicalReflWiredPUV_loopPoly_le hcw hr hγ hCv hD hjoint hrot hward
    (reducedEveryLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K _ _ hwov hpov hfam
      hcharge) hexp

end EndTheorem

end

end Aperanton.ChannelFamiliesFromLatticeOverlaps4D
