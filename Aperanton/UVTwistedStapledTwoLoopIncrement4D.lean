/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
import Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D

/-!
# Small-Field Non-Tree Schur Reduction, Caswell-Jones Two-Loop Twisted Remainder Shift,
# and Cold-Tilt Two-Sided RG Sandwich Above UV Threshold

Establishes the ultraviolet non-tree Schur-complement reduction and Caswell-Jones two-loop
coupling-increment mechanism on the odd-seam twisted stapled block step, backed by deterministic
C micro-PoC poc3_uv_twisted_schur_and_twoloop.c and staked prior to authoring in STAKES.md
Section 5:

1. **Exact factor-4 piecewise lift vs non-tree trilinear Schur 4-to-1 reduction and Haar-Jacobian
   cancellation**:
   `twPlaqDeficit4D`, `canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul`, and
   `nonTree_trilinear_schur_reduces_four_to_one_and_cancels_haarJacobian`.
2. **Caswell-Jones one-loop plus two-loop dyadic increment, abelian foil, and bulk-cancelled
   twisted Duhamel matching**:
   `caswellJonesDyadicIncrement`, `caswellJonesDyadicIncrement_pos_and_abelian_foil`,
   `TwistedStapledTwoLoopExpansionAt`, and
   `log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds`.
3. **Backward cold-tilt transfer, zero-downward-coldness two-sided Caswell-Jones sandwich,
   automatic schedule divergence, and dimensional transmutation weld**:
   `StapledReverseBoundAtCold`, `swapDefect4D_coarse_le_of_stapledReverseBoundAtCold`,
   `lastColdOf_double_twoLoop_sandwich_of_coldTilts`, `UVColdTiltTwoLoopSandwichAboveHyp`,
   `faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop`,
   `hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich`, and
   `clayComplete4D_of_uv_coldTilt_twoLoop_sandwich`.
GRADE AT ENTRY (2026-12-08, the desk; root 942; the text read has the digest
2007686900 46929).

WHAT IT BINDS. The odd-seam twisted objects of root 936 (twBoltzmann with oddSeamTwist, the
canonical fine field, twPolymerRem, tiltedTwExpect4D), the ratio periodicTwistRatio of
twisted to untwisted partition functions, the tilted defect and slope of root 802's stapled
step (tiltDefect, tiltSlope, StapledStepBoundAtCold), swapDefect4D and the last cold coupling
lastColdOf on the dyadic sides (dyadicLastColdSchedule), and the finish-line structures
GroundedYangMills4D and ClayCompleteYangMills4D.

WHAT IT PROVES.
(1) Section 1 (twPlaqDeficit4D, canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul,
    nonTree_trilinear_schur_reduces_four_to_one_and_cancels_haarJacobian): the total twisted
    plaquette deficit of the canonical fine field at the odd seam is 4 times the total
    twisted deficit of the coarse field. For the trilinear lift of a coarse chart field Y,
    projected on the non-tree links: the sum of the squared fine curls is at most the sum of
    the squared coarse curls; with the stapled averages,
    beta (fine curls) + beta a_0 (averages minus Y) <= beta (1 + 256 a_0) (coarse curls); the
    lift of a lattice gradient has curl 0 and stapled average the gradient; and
    log(prod J) - (1/2) log((prod J)^2 detH) = -(1/2) log detH for the Haar chart Jacobians J.
(2) Section 2 (caswellJonesDyadicIncrement, caswellJonesDyadicIncrement_pos_and_abelian_foil,
    TwistedStapledTwoLoopExpansionAt, log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds):
    the increment Delta_2(b) = c1 log 2 + (51/121) c1^2 log 2 / b; for b > 0 it is above the
    one-loop shift c1 log 2 > 0, which is the library's oneLoopBetaShift2, and the one-loop
    shift of a commuting subalgebra is 0. FROM TwistedStapledTwoLoopExpansionAt (for some
    constant c_bulk and every t in [0, 1], the difference of the twisted and the untwisted
    tilted means of the remainders minus c_bulk is within C_3 / b^2 of
    (beta - b - Delta_2(b)) S_tw(t)): the logarithm of the ratio of the twist ratios of the
    fine and the coarse lattice is within C_3 / b^2 of
    (beta - b - Delta_2(b)) times the integral of S_tw, and at beta = b + Delta_2(b) it is at
    most C_3 / b^2 in absolute value.
(3) Section 3 (StapledReverseBoundAtCold, swapDefect4D_coarse_le_of_stapledReverseBoundAtCold,
    lastColdOf_double_twoLoop_sandwich_of_coldTilts, UVColdTiltTwoLoopSandwichAboveHyp,
    faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop,
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich,
    clayComplete4D_of_uv_coldTilt_twoLoop_sandwich): the reverse bound at the cold tilts (the
    tilted slope at least -eps where the tilted defect is under the bar) gives
    swapDefect(b, L) <= swapDefect(beta, 2 L) + eps. FROM a stapled step bound at the last
    cold coupling b of the side N up to b + Delta_2(b) - C_rem / b^2 (bar 1/75, slack 0) and
    the reverse bound above it: |lastColdOf (2 N) - b - c1 log 2 - (51/121) c1^2 log 2 / b|
    <= C_rem / b^2. The faithful two-loop schedule tends to infinity, and (UNB) is equivalent
    to the divergence of the last cold schedule. FROM UVColdTiltTwoLoopSandwichAboveHyp (the
    two bounds at every side whose last cold coupling is at least beta_uv) and three anchor
    conditions (the last cold schedule reaches beta_uv at an index; c1 <= beta_uv;
    C_rem <= (1/2) c1 log 2 beta_uv^2): the forward two-loop steps of the last cold schedule
    within C_rem / L^2 from the anchor on, (UNB), the divergence of the schedule and exactly
    one scale of its two-loop asymptotics; and with root 626's bundle on every cold two-loop
    schedule and Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp in addition: the three
    finish-line structures, for a simply connected group.

HOW IT MEETS THE OTHER ROOTS. It is the statement S1 of the finish line's list with its
weld: root 936 derived the last-cold asymptotics from forward two-loop steps taken as a
hypothesis; this module derives those steps from the two bounds at the cold tilts above a
threshold. Against the scoreboard (root 941): it gives the step row (1) from S1 and the
anchor (the schedule reaches beta_uv), and it removes none of the six hypotheses.

ITS STRENGTH. The welds of Section 3 take UVColdTiltTwoLoopSandwichAboveHyp as a hypothesis:
at EVERY side N with lastColdOf N >= beta_uv, a stapled step bound from b = lastColdOf N to
b + Delta_2(b) - C_rem / b^2 under the bar 1/75 with slack 0, and the reverse bound from
every b_plus > b with lastColdOf (2 N) = b_plus + Delta_2(b) + C_rem / b^2; and the anchor
hanchor_uv_enter (the last cold schedule is at least beta_uv at some index), which is the
statement S2 of the list at the top of its range. The bound of Section 2 takes
TwistedStapledTwoLoopExpansionAt as a hypothesis. Section 1 and the equivalences of Section 3
have no hypothesis beyond their domains.

THE DOMAIN OF ITS THEOREMS. Section 1: every group and doubled 4D lattice for the deficit
identity; compact connected simple Lie groups, seminormed chart spaces, beta >= 0, a_0 >= 0,
chart vectors of Frobenius norm at most 1/10 for the lift. Section 2: faithful carriers of
compact groups, b > 0, C_3 >= 0. Section 3: compact connected simple Lie groups with a
faithful carrier, nonzero sides; the last weld for simply connected groups with the carrier
of the group's own dimension, plaquette function and Killing ratio.

THE CONTROL WORKS: the false claim (for SU(2) the increment Delta_2 at b = 2 is at most the
one-loop shift c1 log 2; the module proves it strictly above) is rejected with a type
mismatch at the claim, LEAN_RC=1.

Every one of the fourteen names of the module's header is a declaration of the module.
-/

set_option autoImplicit false

namespace Aperanton.UVTwistedStapledTwoLoopIncrement4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

noncomputable section

local instance instNeZeroTwoMulUVTS (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroTwoPowMulUVTS (k M : ℕ) [NeZero M] : NeZero (2 ^ k * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne M)⟩

/-! ## Section 1. Factor-4 piecewise lift vs 4-to-1 non-tree trilinear Schur reduction -/

/-- Total twisted plaquette deficit sum_p (d - s(zeta(p) * U_p)) on a 4-torus N. -/
def twPlaqDeficit4D {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (d : ℝ) (s : G → ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, (d - s (ζ p * plaquetteHolonomy4D U p))

private lemma card_parity_true_pair {a b : Fin 4} (hab : a < b) :
    (Finset.univ.filter fun ξ : Fin 4 → Bool ↦ ξ a = true ∧ ξ b = true).card = 4 := by
  revert hab
  fin_cases a <;> fin_cases b <;> intro hab <;>
    first
    | exact absurd hab (by decide)
    | decide

/-- On any doubled 4-torus Nf = 2 * Nc and central twist vector z, the piecewise-constant
    canonicalFineField concentrates coarse twisted curvature onto the 4 transverse exit parities
    (true, true, xi_2, xi_3) of each 2^4 cell, producing exactly 4 times the coarse twisted
    plaquette deficit while keeping all 192 stapled path holonomies equal to V. -/
theorem canonicalFineField_oddSeam_twPlaqDeficit_eq_four_mul
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {d : ℝ} {s : G → ℝ} (hs1 : s 1 = d)
    (z : Fin 4 → G) (V : Link4D Nc → G) :
    twPlaqDeficit4D d s (oddSeamTwist z) (canonicalFineField hNf V) =
      4 * twPlaqDeficit4D d s (timeTwist 0 z) V := by
  unfold twPlaqDeficit4D
  let ePlaq : (Site4D Nc × (Fin 4 → Bool)) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃
      Plaquette4D Nf :=
    Equiv.prodCongr (blockSiteEquiv hNf) (Equiv.refl _)
  rw [← Equiv.sum_comp ePlaq
    (fun p : Plaquette4D Nf ↦
      d - s (oddSeamTwist z p * plaquetteHolonomy4D (canonicalFineField hNf V) p))]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcell := (canonicalFineField_stapledPathHolonomy_and_oddSeam_plaquette hNf z V).2
  have hinner : ∀ (X : Site4D Nc) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      (∑ ξ : Fin 4 → Bool,
        (d - s (oddSeamTwist z (blockSite4D (Nf := Nf) X ξ, pq) *
          plaquetteHolonomy4D (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ξ, pq)))) =
      4 * (d - s (timeTwist 0 z (X, pq) * plaquetteHolonomy4D V (X, pq))) := by
    intro X pq
    have hpt : ∀ ξ : Fin 4 → Bool,
        d - s (oddSeamTwist z (blockSite4D (Nf := Nf) X ξ, pq) *
            plaquetteHolonomy4D (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ξ, pq)) =
          if ξ pq.1.1 = true ∧ ξ pq.1.2 = true then
            d - s (timeTwist 0 z (X, pq) * plaquetteHolonomy4D V (X, pq))
          else 0 := fun ξ ↦ by
      rw [hcell X ξ pq]
      by_cases h : ξ pq.1.1 = true ∧ ξ pq.1.2 = true
      · simp [h]
      · simp [h, hs1]
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_parity_true_pair pq.2, nsmul_eq_mul]
    norm_num
  have hswap : ∀ X : Site4D Nc,
      (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (d - s (oddSeamTwist z (blockSite4D (Nf := Nf) X ξ, pq) *
          plaquetteHolonomy4D (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ξ, pq)))) =
      4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (d - s (timeTwist 0 z (X, pq) * plaquetteHolonomy4D V (X, pq))) := fun X ↦ by
    rw [Finset.sum_comm]
    simp_rw [hinner X]
    rw [← Finset.mul_sum]
  change (∑ X : Site4D Nc, ∑ ξ : Fin 4 → Bool,
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (d - s (oddSeamTwist z (blockSite4D (Nf := Nf) X ξ, pq) *
          plaquetteHolonomy4D (canonicalFineField hNf V) (blockSite4D (Nf := Nf) X ξ, pq)))) = _
  simp_rw [hswap]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- Relaxing the 49 |Nc| non-tree Lie-algebra coordinates via the cell-tree-projected trilinear
    cochain lift reduces the quadratic fine plaquette curl energy from factor 4 down to factor 1
    (with combined Wilson + stapled quadratic energy bounded by beta * (1 + 256 * a_0) times the
    coarse curl energy and vanishing identically on coarse gauge gradients), while pulling the
    covariant non-tree Gaussian Hessian back through the exponential chart cancels the curved Haar
    measure Jacobian across NonTreeLink4D Nc Nf identically to all orders. -/
theorem nonTree_trilinear_schur_reduces_four_to_one_and_cancels_haarJacobian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β a_0 : ℝ} (hβ : 0 ≤ β) (ha0 : 0 ≤ a_0)
    (Y : Link4D Nc → E)
    (A : NonTreeLink4D Nc Nf → lieTangent (carrierRange L) (isClosed_carrierRange L))
    (hA : ∀ w : NonTreeLink4D Nc Nf, frobNorm (A w).1 ≤ 1 / 10)
    {detH : ℝ} (hH : 0 < detH) :
    let X_lift := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf Y)
    (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X_lift) p‖ ^ 2 ≤
      ∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2) ∧
    (β * (∑ p : Plaquette4D Nf, ‖linPlaqCurl (extendTreeZero X_lift) p‖ ^ 2) +
        β * a_0 *
          (∑ ℓ : Link4D Nc, ‖linStapledAvg (extendTreeZero X_lift) ℓ - Y ℓ‖ ^ 2) ≤
      β * (1 + 256 * a_0) * (∑ P : Plaquette4D Nc, ‖linPlaqCurl Y P‖ ^ 2)) ∧
    (∀ g : Site4D Nc → E,
      let X_g := projectNonTreeGauge4D hNf (trilinearHalfLinkLift4D hNf (latticeGrad4D g))
      (∀ p : Plaquette4D Nf, linPlaqCurl (extendTreeZero X_g) p = 0) ∧
      (∀ ℓ : Link4D Nc, linStapledAvg (extendTreeZero X_g) ℓ = latticeGrad4D g ℓ)) ∧
    (Real.log (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) -
      (1 / 2 : ℝ) *
        Real.log ((∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (A w)) ^ 2 * detH) =
      -(1 / 2 : ℝ) * Real.log detH) := by
  intro X_lift
  have h10 := (quadraticBlockStep_trilinear_upper_and_zero_on_grad hNf
    (β := 1) (a_0 := 0) zero_le_one le_rfl Y).1
  simp only [one_mul, mul_zero, zero_mul, add_zero] at h10
  obtain ⟨hquad, hgrad⟩ := quadraticBlockStep_trilinear_upper_and_zero_on_grad hNf hβ ha0 Y
  exact ⟨h10, hquad, hgrad, chartPullback_cancels_haarExpJacobian L A hA hH⟩

/-! ## Section 2. Caswell-Jones two-loop twisted remainder shift and Duhamel matching -/

/-- Universal Caswell-Jones dyadic coupling increment c_1 * log 2 + ((51 / 121) * c_1^2 * log 2) / b
    for a faithful gauge carrier F at coarse coupling b. -/
def caswellJonesDyadicIncrement {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (b : ℝ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F
  c₁ * Real.log 2 + ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / b

/-- Strict positivity of `caswellJonesDyadicIncrement`, reconciliation of its one-loop leading
    term with the Nielsen-Hughes spin-1 determinant shift `oneLoopBetaShift2`, and contrast
    against the vanishing abelian one-loop shift `subalgebraOneLoopShift2 = 0`. -/
theorem caswellJonesDyadicIncrement_pos_and_abelian_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : F.c_R = killingRatio L) {b : ℝ} (hb : 0 < b) :
    0 < faithfulOneLoopSlope F * Real.log 2 ∧
    faithfulOneLoopSlope F * Real.log 2 < caswellJonesDyadicIncrement F b ∧
    faithfulOneLoopSlope F * Real.log 2 = oneLoopBetaShift2 G L ∧
    (∀ {d₀ k₀ : ℕ} (V_ab : Submodule ℝ (Matrix (Fin d₀) (Fin d₀) ℂ)),
      (∀ X ∈ V_ab, ∀ Y ∈ V_ab, X * Y = Y * X) →
      ∀ (e : Fin k₀ → V_ab) {X : Matrix (Fin d₀) (Fin d₀) ℂ}, X ∈ V_ab →
        subalgebraOneLoopShift2 V_ab e X = 0) := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_pos : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc₁ hlog2
  have h2_pos : 0 < ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ (2 : ℕ) * Real.log 2) / b := by
    positivity
  have hmatch : faithfulOneLoopSlope F * Real.log 2 = oneLoopBetaShift2 G L := by
    unfold faithfulOneLoopSlope oneLoopBetaShift2
    rw [hcR]
    ring
  refine ⟨h1_pos, ?_, hmatch, (abelian_vs_simple_oneLoopShift_foil G L).1⟩
  unfold caswellJonesDyadicIncrement
  dsimp only
  linarith

/-- Bulk-cancelled Caswell-Jones two-loop tilted-Gibbs expansion predicate for the odd-seam
    twisted vs untwisted stapled polymer remainders on (Nf, Nc) at fine coupling beta and coarse
    coupling b > 0, allowing an arbitrary configuration-independent bulk constant c_bulk. -/
def TwistedStapledTwoLoopExpansionAt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β b : ℝ) (z : Fin 4 → G) (S_tw : ℝ → ℝ) (C_3 : ℝ) : Prop :=
  ContinuousOn S_tw (Set.Icc (0 : ℝ) 1) ∧
  ∃ c_bulk : ℝ,
    let twR_sub := fun V : Link4D Nc → G ↦
      twPolymerRem G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a β b z V - c_bulk
    let untwR_sub := fun V : Link4D Nc → G ↦
      polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a) F.wilsonPlaq β b V -
        c_bulk
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(tiltedTwExpect4D G F.wilsonPlaq b z twR_sub t twR_sub -
          tiltedExpect4D G F.wilsonPlaq b untwR_sub t untwR_sub) -
        (β - b - caswellJonesDyadicIncrement F b) * S_tw t| ≤
        C_3 / b ^ (2 : ℕ)

private lemma continuous_twPolymerRem_uvts
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (z : Fin 4 → G) :
    Continuous (twPolymerRem G (Nf := Nf) (Nc := Nc) s a β b z) := by
  have : IsProbabilityMeasure (linkHaar4D G Nf) := by unfold linkHaar4D; infer_instance
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        twBoltzmann s β (oddSeamTwist z) p.2 :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul
      ((continuous_twBoltzmann G hs β (oddSeamTwist z)).comp continuous_snd)
  have hcb_c : Continuous (twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hjoint.continuousOn
    exact continuous_iff_continuousAt.mpr fun _ ↦
      continuousAt_of_dominated
        (F := fun (V : Link4D Nc → G) (U : Link4D Nf → G) ↦
          stapledBlockKer G s a U V * twBoltzmann s β (oddSeamTwist z) U)
        (bound := fun _ ↦ M)
        (Eventually.of_forall fun _ ↦
          (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun V ↦
          Eventually.of_forall fun U ↦ hM (V, U) (Set.mem_univ _))
        (integrable_const M)
        (Eventually.of_forall fun _ ↦
          (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hcb_pos : ∀ V : Link4D Nc → G,
      0 < twCoarseBoltzmann4D G (Nf := Nf) (Nc := Nc) s a β z V := fun V ↦ by
    let f : (Link4D Nf → G) → ℝ := fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * twBoltzmann s β (oddSeamTwist z) U
    have hf_c : Continuous f := hjoint.comp (continuous_const.prodMk continuous_id)
    obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
    have hle := integral_mono (μ := linkHaar4D G Nf)
      (integrable_const (μ := linkHaar4D G Nf) _)
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun U ↦ hmin (Set.mem_univ U))
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    exact lt_of_lt_of_le
      (mul_pos (stapledBlockKer_pos G hs a U₀ V) (twBoltzmann_pos s β (oddSeamTwist z) U₀)) hle
  unfold twPolymerRem twDecoration
  exact Continuous.log
    (hcb_c.div (continuous_twBoltzmann G hs b (timeTwist 0 z))
      (fun V ↦ (twBoltzmann_pos s b (timeTwist 0 z) V).ne'))
    (fun V ↦ (div_pos (hcb_pos V) (twBoltzmann_pos s b (timeTwist 0 z) V)).ne')

/-- Under `TwistedStapledTwoLoopExpansionAt`, the bulk vacuum free energy c_bulk cancels
    identically from `log_periodicTwistRatio_double_div_eq_tilted_integral`, yielding the
    O(1 / b^2) Caswell-Jones RG step law for log(r(beta, Nf, z) / r(b, Nc, z)) and strict
    C_3 / b^2 twist-ratio preservation at exact two-loop matching
    beta = b + caswellJonesDyadicIncrement F b. -/
theorem log_periodicTwistRatio_twoLoop_matched_and_shifted_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (a β : ℝ) {b : ℝ} (_hb : 0 < b) (z : Fin 4 → G) (S_tw : ℝ → ℝ) {C_3 : ℝ} (_hC3 : 0 ≤ C_3)
    (hexp : TwistedStapledTwoLoopExpansionAt F (Nf := Nf) (Nc := Nc) a β b z S_tw C_3) :
    (|Real.log (periodicTwistRatio G F.wilsonPlaq β Nf z /
          periodicTwistRatio G F.wilsonPlaq b Nc z) -
        (β - b - caswellJonesDyadicIncrement F b) * ∫ t in (0 : ℝ)..1, S_tw t| ≤
      C_3 / b ^ (2 : ℕ)) ∧
    (β = b + caswellJonesDyadicIncrement F b →
      |Real.log (periodicTwistRatio G F.wilsonPlaq β Nf z /
          periodicTwistRatio G F.wilsonPlaq b Nc z)| ≤
        C_3 / b ^ (2 : ℕ)) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  obtain ⟨hS_cont, c_bulk, hpt⟩ := hexp
  set twR := twPolymerRem G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a β b z
  set untwR :=
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a) F.wilsonPlaq β b
  set twR_sub : (Link4D Nc → G) → ℝ := fun V ↦ twR V - c_bulk
  set untwR_sub : (Link4D Nc → G) → ℝ := fun V ↦ untwR V - c_bulk
  have htwR_c : Continuous twR := continuous_twPolymerRem_uvts hs a β b z
  have huntwR_c : Continuous untwR := (exp_polymerRem_stapled G (Nf := Nf) (Nc := Nc) hs a β b).1
  have htw_sub_c : Continuous twR_sub := htwR_c.sub continuous_const
  have huntw_sub_c : Continuous untwR_sub := huntwR_c.sub continuous_const
  have hcancel : ∀ t : ℝ,
      tiltedTwExpect4D G F.wilsonPlaq b z twR t twR -
          tiltedExpect4D G F.wilsonPlaq b untwR t untwR =
        tiltedTwExpect4D G F.wilsonPlaq b z twR_sub t twR_sub -
          tiltedExpect4D G F.wilsonPlaq b untwR_sub t untwR_sub := by
    intro t
    have hc := twPolymerRem_bulk_cancels G hs b z htw_sub_c huntw_sub_c c_bulk t
    have he1 : (fun V : Link4D Nc → G ↦ twR_sub V + c_bulk) = twR := by
      funext V; dsimp [twR_sub]; ring
    have he2 : (fun V : Link4D Nc → G ↦ untwR_sub V + c_bulk) = untwR := by
      funext V; dsimp [untwR_sub]; ring
    rwa [he1, he2] at hc
  have hdiff_int : IntervalIntegrable
      (fun t : ℝ ↦ tiltedTwExpect4D G F.wilsonPlaq b z twR t twR -
        tiltedExpect4D G F.wilsonPlaq b untwR t untwR) volume 0 1 := by
    have hc1 : Continuous fun t : ℝ ↦ tiltedTwExpect4D G F.wilsonPlaq b z twR t twR := by
      have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
      unfold tiltedTwExpect4D tiltedTwPartition4D
      have hj : Continuous fun p : ℝ × (Link4D Nc → G) ↦
          twBoltzmann F.wilsonPlaq b (timeTwist 0 z) p.2 *
            Real.exp (p.1 * twR p.2) * twR p.2 :=
        (((continuous_twBoltzmann G hs b (timeTwist 0 z)).comp continuous_snd).mul
          (Real.continuous_exp.comp (continuous_fst.mul (htwR_c.comp continuous_snd)))).mul
          (htwR_c.comp continuous_snd)
      have hnum : Continuous fun t : ℝ ↦
          ∫ V : Link4D Nc → G,
            twBoltzmann F.wilsonPlaq b (timeTwist 0 z) V * Real.exp (t * twR V) * twR V
              ∂(linkHaar4D G Nc) :=
        continuous_iff_continuousAt.mpr fun t₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj.continuousOn
          exact continuousAt_of_dominated
            (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
              twBoltzmann F.wilsonPlaq b (timeTwist 0 z) V * Real.exp (t * twR V) * twR V)
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun t ↦
              (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
              Eventually.of_forall fun V ↦ hB (t, V) ⟨ht, Set.mem_univ V⟩)
            (integrable_const B)
            (Eventually.of_forall fun V ↦
              (hj.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hj_d : Continuous fun p : ℝ × (Link4D Nc → G) ↦
          twBoltzmann F.wilsonPlaq b (timeTwist 0 z) p.2 * Real.exp (p.1 * twR p.2) :=
        ((continuous_twBoltzmann G hs b (timeTwist 0 z)).comp continuous_snd).mul
          (Real.continuous_exp.comp (continuous_fst.mul (htwR_c.comp continuous_snd)))
      have hden : Continuous fun t : ℝ ↦
          ∫ V : Link4D Nc → G,
            twBoltzmann F.wilsonPlaq b (timeTwist 0 z) V * Real.exp (t * twR V)
              ∂(linkHaar4D G Nc) :=
        continuous_iff_continuousAt.mpr fun t₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj_d.continuousOn
          exact continuousAt_of_dominated
            (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
              twBoltzmann F.wilsonPlaq b (timeTwist 0 z) V * Real.exp (t * twR V))
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun t ↦
              (hj_d.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
              Eventually.of_forall fun V ↦ hB (t, V) ⟨ht, Set.mem_univ V⟩)
            (integrable_const B)
            (Eventually.of_forall fun V ↦
              (hj_d.comp (continuous_id.prodMk continuous_const)).continuousAt)
      exact hnum.div hden fun t ↦ by
        have hpos : 0 < ∫ V : Link4D Nc → G,
            twBoltzmann F.wilsonPlaq b (timeTwist 0 z) V * Real.exp (t * twR V)
              ∂(linkHaar4D G Nc) := by
          obtain ⟨V₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
            (hj_d.comp (continuous_const.prodMk continuous_id)).continuousOn
          have hle := integral_mono (μ := linkHaar4D G Nc)
            (integrable_const (μ := linkHaar4D G Nc) _)
            ((hj_d.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (fun V ↦ hmin (Set.mem_univ V))
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
          exact lt_of_lt_of_le
            (mul_pos (twBoltzmann_pos F.wilsonPlaq b (timeTwist 0 z) V₀) (Real.exp_pos _)) hle
        exact hpos.ne'
    have hc2 : Continuous fun t : ℝ ↦ tiltedExpect4D G F.wilsonPlaq b untwR t untwR := by
      have : IsProbabilityMeasure (linkHaar4D G Nc) := by unfold linkHaar4D; infer_instance
      unfold tiltedExpect4D
      have hj : Continuous fun p : ℝ × (Link4D Nc → G) ↦
          tiltedBoltzmann4D G F.wilsonPlaq b untwR p.1 p.2 * untwR p.2 :=
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
            hs.comp (continuous_plaquetteHolonomy4D G q))).comp continuous_snd).add
            (continuous_fst.mul (huntwR_c.comp continuous_snd)))).mul
          (huntwR_c.comp continuous_snd)
      have hnum : Continuous fun t : ℝ ↦
          ∫ V : Link4D Nc → G,
            tiltedBoltzmann4D G F.wilsonPlaq b untwR t V * untwR V ∂(linkHaar4D G Nc) :=
        continuous_iff_continuousAt.mpr fun t₀ ↦ by
          obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod isCompact_univ
            |>.exists_bound_of_continuousOn hj.continuousOn
          exact continuousAt_of_dominated
            (F := fun (t : ℝ) (V : Link4D Nc → G) ↦
              tiltedBoltzmann4D G F.wilsonPlaq b untwR t V * untwR V)
            (bound := fun _ ↦ B)
            (Eventually.of_forall fun t ↦
              (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) fun t ht ↦
              Eventually.of_forall fun V ↦ hB (t, V) ⟨ht, Set.mem_univ V⟩)
            (integrable_const B)
            (Eventually.of_forall fun V ↦
              (hj.comp (continuous_id.prodMk continuous_const)).continuousAt)
      have hden : Continuous fun t : ℝ ↦ tiltedPartition4D G F.wilsonPlaq b untwR t :=
        Differentiable.continuous fun t ↦
          ((hasDerivAt_log_tiltedPartition4D G hs b huntwR_c t).exp.congr_of_eventuallyEq
            (Eventually.of_forall fun τ ↦
              (Real.exp_log (tiltedPartition4D_pos G hs b huntwR_c τ)).symm)).differentiableAt
      exact hnum.div hden fun t ↦ (tiltedPartition4D_pos G hs b huntwR_c t).ne'
    exact (hc1.sub hc2).intervalIntegrable 0 1
  have hS_int : IntervalIntegrable
      (fun t : ℝ ↦ (β - b - caswellJonesDyadicIncrement F b) * S_tw t) volume 0 1 := by
    have h1 : IntervalIntegrable S_tw volume 0 1 :=
      (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hS_cont).intervalIntegrable
    exact h1.const_mul (β - b - caswellJonesDyadicIncrement F b)
  have hstep := log_periodicTwistRatio_double_div_eq_tilted_integral G
    (Nf := Nf) (Nc := Nc) hs a β b z
  have hmain : |Real.log (periodicTwistRatio G F.wilsonPlaq β Nf z /
          periodicTwistRatio G F.wilsonPlaq b Nc z) -
        (β - b - caswellJonesDyadicIncrement F b) * ∫ t in (0 : ℝ)..1, S_tw t| ≤
      C_3 / b ^ (2 : ℕ) := by
    rw [hstep, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hdiff_int hS_int]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C_3 / b ^ (2 : ℕ))
      (f := fun t : ℝ ↦ (tiltedTwExpect4D G F.wilsonPlaq b z twR t twR -
          tiltedExpect4D G F.wilsonPlaq b untwR t untwR) -
        (β - b - caswellJonesDyadicIncrement F b) * S_tw t)
      (fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, hcancel t]
        exact hpt t ⟨ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs] at hbd
    linarith
  refine ⟨hmain, fun hβ_eq ↦ ?_⟩
  have hzero : β - b - caswellJonesDyadicIncrement F b = 0 := by linarith
  simpa [hzero] using hmain

/-! ## Section 3. Cold-tilt two-sided Caswell-Jones sandwich and schedule divergence weld -/

/-- Backward cold-tilt slope bound: asks -epsilon <= tiltSlope only on tilts t in (0, 1] where
    `tiltDefect` remains under `bar`, mirroring `StapledStepBoundAtCold` from t = 1 back to 0. -/
def StapledReverseBoundAtCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (a b β ε bar : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1, tiltDefect G s a β b L t ≤ bar → -ε ≤ tiltSlope G s a β b L t

/-- Backward cold-tilt transfer: whenever the fine doubled box at beta plus epsilon lies strictly
    below `bar` and `StapledReverseBoundAtCold` holds at tilts under `bar`, the coarse defect at b
    is at most the fine doubled defect at beta plus epsilon, requiring zero downward-coldness
    hypothesis. -/
theorem swapDefect4D_coarse_le_of_stapledReverseBoundAtCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b ε bar : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (hε : 0 ≤ ε) (L : ℕ) [NeZero L]
    (hgap : swapDefect4D G s β (2 * L) + ε < bar)
    (hbnd : StapledReverseBoundAtCold G s a b β ε bar L) :
    swapDefect4D G s b L ≤ swapDefect4D G s β (2 * L) + ε := by
  rw [← tiltDefect_zero G s a β b L]
  have hgap' : 0 < bar - (swapDefect4D G s β (2 * L) + ε) := by linarith
  let revF : ℝ → ℝ := fun u ↦ tiltDefect G s a β b L (1 - u)
  let revF' : ℝ → ℝ := fun u ↦ -tiltSlope G s a β b L (1 - u)
  have hrev_deriv : ∀ u : ℝ, HasDerivAt revF (revF' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub (1 : ℝ)
    have h2 := (hasDerivAt_tiltDefect G hs a β b L (1 - u)).comp u h1
    simpa [revF, revF', Function.comp_def] using h2
  have hη : ∀ η : ℝ, 0 < η → η ≤ bar - (swapDefect4D G s β (2 * L) + ε) →
      revF 1 ≤ swapDefect4D G s β (2 * L) + (ε + η) := by
    intro η hη0 hηle
    have hf : ContinuousOn revF (Set.Icc 0 1) := fun u _ ↦
      (hrev_deriv u).continuousAt.continuousWithinAt
    have hf' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt revF (revF' x) (Set.Ici x) x :=
      fun x _ ↦ (hrev_deriv x).hasDerivWithinAt
    have ha : revF 0 ≤ swapDefect4D G s β (2 * L) + (ε + η) * 0 := by
      dsimp [revF]
      rw [sub_zero, tiltDefect_one G hs a hβ hb L, mul_zero, add_zero]
    have hB : ContinuousOn (fun u : ℝ ↦ swapDefect4D G s β (2 * L) + (ε + η) * u) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hB' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt
        (fun u : ℝ ↦ swapDefect4D G s β (2 * L) + (ε + η) * u) (ε + η) (Set.Ici x) x := by
      intro x _
      have h := ((hasDerivAt_id' x).const_mul (ε + η)).const_add (swapDefect4D G s β (2 * L))
      rw [mul_one] at h
      exact h.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        revF x = swapDefect4D G s β (2 * L) + (ε + η) * x →
        revF' x < ε + η := by
      intro x hx heq
      have hx1 : (ε + η) * x ≤ ε + η := mul_le_of_le_one_right (by linarith) hx.2.le
      have hle : tiltDefect G s a β b L (1 - x) ≤ bar := by
        change revF x ≤ bar
        rw [heq]
        linarith
      have hmem : 1 - x ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hge := hbnd (1 - x) hmem hle
      dsimp [revF']
      linarith
    have key := image_le_of_deriv_right_lt_deriv_boundary'
      (f := revF) (f' := revF') (a := 0) (b := 1) hf hf'
      (B := fun u : ℝ ↦ swapDefect4D G s β (2 * L) + (ε + η) * u) (B' := fun _ ↦ ε + η)
      ha hB hB' hbound
    have h1 : revF 1 ≤ swapDefect4D G s β (2 * L) + (ε + η) * 1 :=
      key (Set.right_mem_Icc.mpr zero_le_one)
    rwa [mul_one] at h1
  have hgoal : revF 1 ≤ swapDefect4D G s β (2 * L) + ε := by
    refine le_of_forall_pos_le_add fun η hη0 ↦ ?_
    have h1 := hη (min η (bar - (swapDefect4D G s β (2 * L) + ε))) (lt_min hη0 hgap')
      (min_le_right _ _)
    have h2 := min_le_left η (bar - (swapDefect4D G s β (2 * L) + ε))
    linarith
  simpa [revF] using hgoal

/-- Two-sided Caswell-Jones step sandwich on `lastColdOf` from cold-tilt stapled step bounds
    (`bar = 1 / 75 > 1 / 80`) at undershifted fine coupling beta_- and overshifted coarse coupling
    b_+, requiring zero `DownwardColdFromLastCold` assumption. -/
theorem lastColdOf_double_twoLoop_sandwich_of_coldTilts
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : ℕ} [NeZero N] {C_rem : ℝ}
    (hβ_minus_nn :
      0 ≤ lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
        C_rem / (lastColdOf G L N) ^ (2 : ℕ))
    (hlo : ∃ a_lo : ℝ,
      StapledStepBoundAtCold G L.carrier.wilsonPlaq a_lo (lastColdOf G L N)
        (lastColdOf G L N + caswellJonesDyadicIncrement F (lastColdOf G L N) -
          C_rem / (lastColdOf G L N) ^ (2 : ℕ)) 0 (1 / 75) N)
    (hhi : ∀ b_plus : ℝ, lastColdOf G L N < b_plus →
      lastColdOf G L (2 * N) =
        b_plus + caswellJonesDyadicIncrement F (lastColdOf G L N) +
          C_rem / (lastColdOf G L N) ^ (2 : ℕ) →
      ∃ a_hi : ℝ,
        StapledReverseBoundAtCold G L.carrier.wilsonPlaq a_hi b_plus
          (lastColdOf G L (2 * N)) 0 (1 / 75) N) :
    let b := lastColdOf G L N
    let c₁ := faithfulOneLoopSlope F
    |lastColdOf G L (2 * N) - b - c₁ * Real.log 2 -
      ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / b| ≤
        C_rem / b ^ (2 : ℕ) := by
  intro b c₁
  have hN_pos : 0 < N := NeZero.pos N
  have h2N_pos : 0 < 2 * N := Nat.mul_pos two_pos hN_pos
  have hb_pos : 0 < b := lastColdOf_pos G L hN_pos
  have hβ2_pos : 0 < lastColdOf G L (2 * N) := lastColdOf_pos G L h2N_pos
  have hbar_N : swapDefect4D G L.carrier.wilsonPlaq b N = 1 / 80 :=
    lastColdOf_bar G L hN_pos
  have hbar_2N : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) (2 * N) = 1 / 80 :=
    lastColdOf_bar G L h2N_pos
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  set Δ₂ := caswellJonesDyadicIncrement F b
  have hleft : b + Δ₂ - C_rem / b ^ (2 : ℕ) ≤ lastColdOf G L (2 * N) := by
    obtain ⟨a_lo, ha_lo⟩ := hlo
    have hgap : swapDefect4D G L.carrier.wilsonPlaq b N + 0 < 1 / 75 := by
      rw [hbar_N]; norm_num
    have hle := swapDefect4D_le_of_stapledStepBoundAtCold G hs a_lo
      hβ_minus_nn hb_pos.le le_rfl N hgap ha_lo
    rw [hbar_N, add_zero] at hle
    exact le_lastColdOf G L h2N_pos hle
  have hright : lastColdOf G L (2 * N) ≤ b + Δ₂ + C_rem / b ^ (2 : ℕ) := by
    by_contra hgt
    have hlt : b + Δ₂ + C_rem / b ^ (2 : ℕ) < lastColdOf G L (2 * N) := not_le.mp hgt
    set b_plus : ℝ := lastColdOf G L (2 * N) - Δ₂ - C_rem / b ^ (2 : ℕ)
    have hb_lt_plus : b < b_plus := by dsimp [b_plus]; linarith
    have hb_plus_pos : 0 < b_plus := lt_trans hb_pos hb_lt_plus
    have heq : lastColdOf G L (2 * N) = b_plus + Δ₂ + C_rem / b ^ (2 : ℕ) := by
      dsimp [b_plus]; ring
    obtain ⟨a_hi, ha_hi⟩ := hhi b_plus hb_lt_plus heq
    have hgap2 : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L (2 * N)) (2 * N) + 0 <
        1 / 75 := by
      rw [hbar_2N]; norm_num
    have hle := swapDefect4D_coarse_le_of_stapledReverseBoundAtCold G hs a_hi
      hβ2_pos.le hb_plus_pos.le le_rfl N hgap2 ha_hi
    rw [hbar_2N, add_zero] at hle
    have hcontra : b_plus ≤ b := le_lastColdOf G L hN_pos hle
    linarith
  have hrew : lastColdOf G L (2 * N) - b - c₁ * Real.log 2 -
      ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / b =
      lastColdOf G L (2 * N) - (b + Δ₂) := by
    dsimp [Δ₂, caswellJonesDyadicIncrement, c₁]
    ring
  rw [hrew, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- UV cold-tilt two-loop sandwich hypothesis asked strictly at cold points
    lastColdOf G L N >= beta_uv and tilts under 1 / 75. -/
def UVColdTiltTwoLoopSandwichAboveHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β_uv C_rem : ℝ) : Prop :=
  0 ≤ C_rem ∧
  ∀ (N : ℕ) [NeZero N], β_uv ≤ lastColdOf G L N →
    let b := lastColdOf G L N
    let Δ₂ := caswellJonesDyadicIncrement F b
    0 ≤ b + Δ₂ - C_rem / b ^ (2 : ℕ) ∧
    (∃ a_lo : ℝ,
      StapledStepBoundAtCold G L.carrier.wilsonPlaq a_lo b
        (b + Δ₂ - C_rem / b ^ (2 : ℕ)) 0 (1 / 75) N) ∧
    (∀ b_plus : ℝ, b < b_plus →
      lastColdOf G L (2 * N) = b_plus + Δ₂ + C_rem / b ^ (2 : ℕ) →
      ∃ a_hi : ℝ,
        StapledReverseBoundAtCold G L.carrier.wilsonPlaq a_hi b_plus
          (lastColdOf G L (2 * N)) 0 (1 / 75) N)

/-- Automatic schedule divergence (`Tendsto ... atTop atTop`) on both `faithfulTwoLoopBetaSchedule`
    and `dyadicLastColdSchedule` (under `UnboundedCold`), wiring directly to
    `twoLoopBetaSchedule_pos_and_tendsto_atTop`,
    `faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule`, and
    `unboundedCold_iff_tendsto_dyadicLastColdSchedule`. -/
theorem faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc : ℝ} (hβ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    {δβ_sc : ℕ → ℝ} (hδ : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) :
    Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc) atTop atTop ∧
    (UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop) := by
  set r := killingCouplingRatio F_sc L
  obtain ⟨hr_pos, hslope, _, _⟩ :=
    faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F_sc L 1 M₀ 0 (fun _ ↦ 0) 0
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hβ_div : 2 * oneLoopBetaSlope4D G L ≤ β_sc / r := by
    rw [le_div_iff₀ hr_pos]
    have h1 : 2 * oneLoopBetaSlope4D G L * r = 2 * (r * oneLoopBetaSlope4D G L) := by ring
    rw [h1, ← hslope]
    exact hβ
  have hδ_div : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_sc m / r := fun m ↦ by
    rw [le_div_iff₀ hr_pos]
    have h1 : -oneLoopBetaSlope4D G L * r = -(r * oneLoopBetaSlope4D G L) := by ring
    rw [h1, ← hslope]
    exact hδ m
  have htop_base := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβ_div hδ_div).2.2
  have htop_mul := Tendsto.const_mul_atTop hr_pos htop_base
  have htop_faith : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc) atTop atTop := by
    refine htop_mul.congr fun m ↦ ?_
    have hcov := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule
      F_sc L 1 M₀ (β_sc / r) (fun k ↦ δβ_sc k / r) m).2.2.2
    have hb_eq : r * (β_sc / r) = β_sc := mul_div_cancel₀ β_sc hr_ne
    have hd_eq : (fun k : ℕ ↦ r * (δβ_sc k / r)) = δβ_sc :=
      funext fun k ↦ mul_div_cancel₀ (δβ_sc k) hr_ne
    rw [hb_eq, hd_eq] at hcov
    exact hcov.symm
  exact ⟨htop_faith, unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀⟩

/-- Above a single UV entrance anchor m_anchor where `dyadicLastColdSchedule` reaches `beta_uv`,
    `UVColdTiltTwoLoopSandwichAboveHyp` discharges `hstep_invSq` for all m >= m_anchor and proves
    `UnboundedCold`, automatic `Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop`, and existence
    plus uniqueness of the dimensionally transmuted physical scale Lambda > 0 satisfying
    `hasymp_lastCold`. -/
theorem hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem) :
    (∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ)) ∧
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hβ_uv_pos : 0 < β_uv := lt_of_lt_of_le hc₁_pos hanchor_c1
  have hstep_invSq : ∀ m ≥ m_anchor,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ) := by
    intro m hm
    have hLm_ge : β_uv ≤ dyadicLastColdSchedule G L M₀ m :=
      hanchor_uv_enter.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have h2pow : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    have h1pow : dyadicLastColdSchedule G L M₀ m = lastColdOf G L N_m := rfl
    obtain ⟨hnn, hlo, hhi⟩ := huv_sand.2 N_m hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_coldTilts L F_sc hnn hlo hhi
    dsimp only at hsand ⊢
    rwa [h2pow, h1pow]
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hanchor_c1.trans hanchor_uv_enter
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hβ_uv_pos.le hanchor_uv_enter 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact hanchor_rem.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  obtain ⟨hunb, hex_Λ⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀
      hanc_c1' hanc_uv' hstep_invSq
  have htend : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hunb
  exact ⟨hstep_invSq, hunb, htend, hex_Λ⟩

/-- Full Clay-complete weld from `UVColdTiltTwoLoopSandwichAboveHyp` above a single UV entrance
    anchor m_anchor, transmuting Lambda > 0 internally. -/
theorem clayComplete4D_of_uv_coldTilt_twoLoop_sandwich
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_uv C_rem : ℝ} {m_anchor : ℕ}
    (hanchor_uv_enter : β_uv ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hanchor_c1 : faithfulOneLoopSlope F_sc ≤ β_uv)
    (hanchor_rem :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ))
    (huv_sand : UVColdTiltTwoLoopSandwichAboveHyp L F_sc β_uv C_rem)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨hstep_invSq, _, _, _⟩ :=
    hstep_invSq_tendsto_and_transmutation_of_uv_coldTilt_sandwich L F_sc hℓ
      hanchor_uv_enter hanchor_c1 hanchor_rem huv_sand
  have hanc_c1' : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anchor :=
    hanchor_c1.trans hanchor_uv_enter
  have hc₁_pos : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hβ_uv_pos : 0 < β_uv := lt_of_lt_of_le hc₁_pos hanchor_c1
  have hanc_uv' :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) := by
    have hsq : β_uv ^ (2 : ℕ) ≤ (dyadicLastColdSchedule G L M₀ m_anchor) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hβ_uv_pos.le hanchor_uv_enter 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact hanchor_rem.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  exact clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps L F_sc hplaq hcR hℓ
    hanc_c1' hanc_uv' hstep_invSq hlayer2A_span hlayer3B_cf

end

end Aperanton.UVTwistedStapledTwoLoopIncrement4D
