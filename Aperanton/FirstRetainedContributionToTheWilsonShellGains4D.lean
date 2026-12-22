/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
import Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D
import Aperanton.ColdWindowMacroscopicTailElimination4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
import Aperanton.SU2StapledNormalizer4D
import Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
import Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D

/-!
# Consecutive Wilson shell projections under the first retained field

The second moment after a doubling is a mixed moment of the two
nested projections. The first projection reads only the thin collar
and is gauge invariant. This lets the two projections enter the
separated-insertion estimate with their own second moments.

Use the smaller of the square root of the radius and the coupling
to choose the number of contractions. For r beyond the square of
the coupling, move the first projection to radius one. The mixed
moment is unchanged. The error from this second choice can be made
exponentially small at an arbitrarily large fixed rate.

Hold the sparse event and the coupling fixed throughout each chain.
The estimate on discarded probability uses the original cap. The
positive relative increment and its retained-field approximation
use the same unmodified denominator. Their differences have uniformly
vanishing sum above the squared logarithmic radius while the
unnormalized energy exceeds the stated threshold. If it drops below
that threshold, all subsequent running second moments in the window
are exponentially small. The product of the two retained means is
kept explicitly in the comparison.
-/

namespace Aperanton.FirstRetainedContributionToTheWilsonShellGains4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D

open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.EveryLinkOverACoarseWilsonBallFitsItsDoubledFineBall4D
open Aperanton.ColdWindowMacroscopicTailElimination4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
variable {M : ℕ} [NeZero M] {a β : ℝ} {r R : ℕ}
local notation "Ω" => (Link4D (cube4 M) → G₂)

/-! ## The full projection on the fine torus -/

theorem cont : Continuous chi := continuous_charPlaq G₂ su2FundRep

omit [NeZero M] in
theorem unit_bound (U : Ω) : |plaqCubeCellField chi 0 U| ≤ 1 :=
  let h := abs_wilsonPlaq_le_and_one_pos F₂
  abs_plaqCubeCellField_le _ h.1 h.2 0 U

theorem univ_mean (β : ℝ) (f : Ω → ℝ) :
    restrictMean (ymExpect4D G₂ chi β (cube4 M)) Set.univ f =
      ymExpect4D G₂ chi β (cube4 M) f := by
  change ymExpect4D G₂ chi β (cube4 M) (Set.univ.indicator f) / prob chi β Set.univ = _
  rw [prob_univ cont, div_one, Set.indicator_univ]

theorem univ_project (β : ℝ) (r : ℕ) (f : Ω → ℝ) (U : Ω) :
    restrictedProjection chi β r Set.univ f U =
      ballCondExpect G₂ chi β M r 0 f U := by
  have h : ballCondExpect G₂ chi β M r 0 (fun _ ↦ 1) U = 1 := by
    simp only [ballCondExpect, mul_one]
    exact div_self (ballCondPartition_pos G₂ cont β M r 0 U).ne'
  simp only [restrictedProjection, restrictMean, Set.indicator_univ, h, div_one]

/-- The full conditional mean of the centred cube at the origin. -/
def shell (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  restrictedProjection chi (M := M) β r Set.univ
    (centredSource chi β Set.univ (plaqCubeCellField chi 0))

theorem shell_eq (β : ℝ) (r : ℕ) (U : Ω) :
    shell M β r U = ballCondExpect G₂ chi β M r 0 (plaqCubeCellField chi 0) U -
      ymExpect4D G₂ chi β (cube4 M) (plaqCubeCellField chi 0) := by
  unfold shell centredSource
  rw [projection_sub_const cont β r isOpen_univ (Set.mem_univ U)
    (continuous_plaqCubeCellField cont 0), univ_project, univ_mean]

theorem shell_bound (β : ℝ) (r : ℕ) (U : Ω) : |shell M β r U| ≤ 2 :=
  (projection_mass cont β r MeasurableSet.univ
    (centred_bound cont β MeasurableSet.univ
      (continuous_plaqCubeCellField cont 0).measurable unit_bound) U).1

theorem shell_continuous (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :
    Continuous (shell M β r) := by
  rw [show shell M β r = _ from funext (shell_eq (M := M) β r)]
  exact (continuous_ballCondExpect G₂ cont β M r 0
    (continuous_plaqCubeCellField cont 0)).2.sub continuous_const

/-- Fine energy, in units before multiplication by the eighth power of the radius. -/
def raw (β : ℝ) (S : Set Ω) (r : ℕ) :=
  energy chi β S (restrictedProjection chi β r S
    (centredSource chi β S (plaqCubeCellField chi 0)))

theorem raw_nonneg (β : ℝ) {S : Set Ω} (hS : MeasurableSet S) (r : ℕ) :
    0 ≤ raw β S r := energy_nonneg cont β hS _

theorem raw_anti (β : ℝ) {S : Set Ω} (hS : MeasurableSet S) :
    Antitone (raw β S) := fun _ _ h ↦
  energy_nested cont β h hS (centred_measurable _ _ S
    (continuous_plaqCubeCellField cont 0).measurable)
    (centred_bound cont β hS (continuous_plaqCubeCellField cont 0).measurable unit_bound)

theorem raw_full (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :
    ymExpect4D G₂ chi β (cube4 M) (fun U ↦ shell M β r U ^ 2) =
      raw β (Set.univ : Set (Link4D (cube4 M) → G₂)) r := by
  unfold raw energy
  rw [univ_mean]
  rfl

/-- The two insertions at successive radii measure precisely the later energy. -/
theorem successive (M : ℕ) [NeZero M] (β : ℝ) (hr : r ≤ R) :
    ymExpect4D G₂ chi β (cube4 M) (fun U ↦ shell M β r U * shell M β R U) =
      raw β (Set.univ : Set (Link4D (cube4 M) → G₂)) R := by
  have h := projected_pair cont β R MeasurableSet.univ
    (shell_continuous M β r).measurable (shell_bound β r)
  have he : restrictedProjection chi β R Set.univ (shell M β r) = shell M β R :=
    restricted_tower cont β hr MeasurableSet.univ (centred_measurable _ _ _
      (continuous_plaqCubeCellField cont 0).measurable)
      (centred_bound cont β MeasurableSet.univ
        (continuous_plaqCubeCellField cont 0).measurable unit_bound)
  rw [he, univ_mean] at h
  exact h

theorem shell_patch (β : ℝ) (r : ℕ) (U : Ω) (u : Subtype (ballLinkPred M r 0) → G₂) :
    shell M β r (patchLinks (ballLinkPred M r 0) u U) = shell M β r U :=
  projection_patch chi β r Set.univ _ U u

/-! ## The two sides of the collar -/

theorem shell_gauge (β : ℝ) (r : ℕ) (γ : Site4D (cube4 M) → G₂) (U : Ω) :
    shell M β r (gaugeTransform4D γ U) = shell M β r U := by
  rw [shell_eq, shell_eq, ballCondExpect_plaqCubeCellField_gauge_inv G₂ cont
    (charPlaq_conj G₂ su2FundRep)]

theorem shell_collar (β : ℝ) (hr : 1 ≤ r) {U V : Ω}
    (hc : ∀ e, ¬ballLinkPred M r 0 e → torusInfDist M 0 e.1 ≤ r + 2 → U e = V e) :
    shell M β r U = shell M β r V := by
  rw [shell_eq, shell_eq]
  refine congrArg (· - _) (ballCondExpect_congr_thinCollar G₂ chi β 0 ?_ hc)
  exact fun A B h ↦ plaqCubeCellField_local chi 0 A B fun e he ↦
    h e ((siteNear4D_imp_torusInfDist_le he).trans hr)

theorem shell_footprint {x : Site4D (cube4 (2 * M))} (hx : torusInfDist (2 * M) 0 x ≤ r + 2) :
    fineBlock4D (doubled M) x ∈ concentricBlockBall4D 0 (r / 2 + 3) := by
  have h0 : fineBlock4D (doubled M) 0 = 0 := by
    funext i
    change ((((0 : ZMod (2 * M)).val / 2 : ℕ) : ZMod M)) = 0
    simp
  have h := siteInfDist_fineBlock4D_le_half_add_one (doubled M) 0 x
  rw [h0] at h
  change siteInfDist 0 x ≤ r + 2 at hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

/-- The fine conditional expectation, read on the block tree coordinates.
The block radius grows with the radius of the original projection. -/
theorem shell_reads (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) :
    ReadsTreeGaugeOn (doubled M) (concentricBlockBall4D 0 (r / 2 + 3))
      (shell (2 * M) β r) := by
  intro U V hagree
  have hrec (W : Link4D (cube4 (2 * M)) → G₂) : shell (2 * M) β r W =
      shell (2 * M) β r (extendTreeOne (treeGaugeFixedNonTree (doubled M) W)) := by
    rw [← (treeGaugeFixedNonTree_props G₂ (doubled M)).2.2.2 W, shell_gauge]
  rw [hrec U, hrec V]
  refine shell_collar β hr fun e _ he ↦ ?_
  by_cases h : e ∉ treeLinkFinset (Nc := cube4 M) (Nf := cube4 (2 * M))
  · exact (extendTreeOne_nonTree _ ⟨e,h⟩).trans
      ((hagree ⟨e,h⟩ (shell_footprint he)).trans (extendTreeOne_nonTree _ ⟨e,h⟩).symm)
  · rw [extendTreeOne_tree _ h, extendTreeOne_tree _ h]

theorem patch_contains (M : ℕ) [NeZero M] (h : 2 * R + 1 ≤ 2 * r)
    (e : Link4D (cube4 (2 * M)))
    (he : regNonTreeLinkSet (doubled M) (concentricBlockBall4D 0 R) e) :
    ballLinkPred (2 * M) (2 * r) 0 e := slice_inside h e he.2

theorem full_bound (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :
    raw β (Set.univ : Set (Link4D (cube4 M) → G₂)) r ≤ 4 := by
  rw [← raw_full, ymExpect4D, div_le_iff₀ (wilsonPartition4D_pos G₂ cont β _), mul_comm,
    wilsonPartition4D, ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun U ↦
    mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le (sq_nonneg _))
    ((integrable_continuous_linkHaar4D G₂ (continuous_wilsonBoltzmann4D G₂ cont β)).mul_const 4)
    (Eventually.of_forall fun U ↦ ?_)
  exact mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp (shell_bound β r U)])
    (wilsonBoltzmann4D_pos _ _ U).le

theorem raw_excision (β : ℝ) {S : Set Ω} (hS : IsOpen S) (hp : 0 < prob chi β S)
    (hr : 0 < r) :
    |raw β (Set.univ : Set Ω) r - prob chi β S * raw β S r| ≤ 4 * prob chi β Sᶜ := by
  have h := signal_excision cont β r hS hp (continuous_plaqCubeCellField cont 0) unit_bound
  rw [signal_factor cont, signal_factor cont, mul_left_comm (prob _ _ S),
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (r : ℝ) ^ 8)] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < (r : ℝ) ^ 8)

theorem prob_nn (β : ℝ) (S : Set Ω) : 0 ≤ prob chi β S :=
  div_nonneg (integral_nonneg fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (wilsonPartition4D_pos G₂ cont β _).le

/-! ## Choice of collars

Write x for the smaller of the square root of the radius and the coupling.
Choose a number of contractions proportional to x. A logarithm of the
coupling smaller than a fixed multiple of x leaves room for all the
collars, at all the required radii simultaneously.
-/

def gains (P x : ℝ) := ⌈P * x⌉₊

theorem gains_le {P x : ℝ} (hP : 0 < P) (hx : 1 ≤ x) :
    (↑(2 * gains P x : ℕ) : ℝ) + 1 ≤ (2 * P + 3) * x := by
  push_cast
  have hx₀ : 0 ≤ x := by linarith
  have hh := Nat.ceil_lt_add_one (mul_nonneg hP.le hx₀)
  unfold gains
  linarith

theorem gains_exp {P x p : ℝ} (hP : p ≤ P * Real.log 2) (hx : 0 ≤ x) :
    (1 / 2 : ℝ) ^ gains P x ≤ Real.exp (-(p * x)) := by
  rw [one_div, inv_pow, Real.exp_neg, inv_le_inv₀ (by positivity) (by positivity),
    ← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ gains P x), Real.exp_le_exp,
    Real.log_pow]
  exact (mul_le_mul_of_nonneg_right hP hx).trans
    ((le_of_eq (by ring : P * Real.log 2 * x = P * x * Real.log 2)).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg (by norm_num))))

theorem log_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [h.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with x hx hp
  exact ((div_lt_iff₀ hp).mp hx).le

theorem gains_room {P δ : ℝ} (hP : 0 < P) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ β ≥ x,
      (↑(2 * gains P x : ℕ) : ℝ) + 1 ≤ Real.exp (δ * β) := by
  filter_upwards [log_small (half_pos hd), eventually_ge_atTop 1,
    eventually_ge_atTop (Real.log (2 * P + 3) / (δ / 2))] with x hl hx hv
  intro β hβ
  have hp : 0 < x := by linarith
  refine (gains_le hP hx).trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [Real.log_mul (by positivity) hp.ne']
  have hh := (div_le_iff₀ (half_pos hd)).mp hv
  linarith only [hl,hh,mul_le_mul_of_nonneg_left hβ hd.le]

theorem width_room {P L c : ℝ} (hP : 0 < P) (hL : 0 < L) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ β ≥ x, Real.log β ≤ d * x →
      (width L β (2 * gains P x) : ℝ) + 9 ≤ c * x := by
  let d := c / (4 * L)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [log_small hd, eventually_ge_atTop 1, eventually_ge_atTop (40 / c),
    eventually_ge_atTop (Real.log (2 * P + 3) / d)] with x hx hx' hy hz
  intro β hβ hb
  have hu : 1 ≤ β := hx'.trans hβ
  have hp : 0 < x := by linarith
  have ht : 0 < β := by linarith
  let z := (↑(2 * gains P x : ℕ) : ℝ) + 1
  have hz₀ : 1 ≤ z := by unfold z; simp
  have hz' := (Real.log_le_log (by positivity : 0 < z) (gains_le hP hx'))
  rw [Real.log_mul (by positivity) hp.ne'] at hz'
  have hlog : Real.log (β * z) ≤ 3 * (d * x) := by
    rw [Real.log_mul ht.ne' (by positivity)]
    linarith only [hb,hz',hx,(div_le_iff₀ hd).mp hz]
  have ha := Nat.ceil_lt_add_one (mul_nonneg hL.le
    (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hu hz₀)))
  have he : L * d = c / 4 := by unfold d; field_simp
  have hv := mul_le_mul_of_nonneg_left hlog hL.le
  change (⌈L * Real.log (β * z)⌉₊ : ℝ) + 9 ≤ c * x
  linarith only [ha, hv, congrArg (· * x) he, (div_le_iff₀ hc).mp hy]

theorem reach_room (D B : ℕ) {P L : ℝ} (hP : 0 < P) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ β ≥ x, Real.log β ≤ d * x →
      let J := 2 * gains P x
      4 * (reach D B (width L β J) J : ℝ) ≤ x ^ 2 := by
  let C := ((B : ℝ) + 3 * (2 * P + 3) + 1)
  let A := 4 * ((D : ℝ) + 6) * C
  have hc : 0 < C := by unfold C; positivity
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨d, hd, H⟩ := width_room hP hL (one_div_pos.mpr ha)
  refine ⟨d, hd, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with x hw hx
  intro β hβ hb J
  have hp : 0 < x := by linarith
  have h₁ : (B : ℝ) + (3 * J + 1) + 1 ≤ C * x := by
    have hg : (J : ℝ) + 1 ≤ (2 * P + 3) * x := gains_le hP hx
    unfold C
    linarith only [hg,hx, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B)]
  have h₂ := hw β hβ hb
  change (width L β J : ℝ) + 9 ≤ 1 / A * x at h₂
  have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  unfold reach
  push_cast
  calc
    _ ≤ 4 * ((D : ℝ) + 6) * ((C * x) * (1 / A * x)) := by
      convert mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ 4 * ((D : ℝ) + 6)) using 1
      ring
    _ = (A * (1 / A)) * x ^ 2 := by
      change _ = (4 * ((D : ℝ) + 6) * C * (1 / A)) * x ^ 2
      ring
    _ = _ := by rw [mul_one_div_cancel ha.ne', one_mul]

/-- The earlier projection can be brought inward without changing
its pairing with the later one. -/
def inner (β : ℝ) (r : ℕ) := if (r : ℝ) ≤ β ^ 2 then r else 1

def count (β : ℝ) (r : ℕ) := gains 1024 (min (Real.sqrt r) β)

theorem count_exp (hx : 0 ≤ β) (r : ℕ) :
    (1 / 2 : ℝ) ^ count β r ≤ Real.exp (-(514 * min (Real.sqrt r) β)) :=
  gains_exp (by linarith only [Real.log_two_gt_d9]) (le_min (Real.sqrt_nonneg _) hx)

theorem inner_range (β : ℝ) (hr : 1 ≤ r) :
    1 ≤ inner β r ∧ inner β r ≤ r := by
  unfold inner
  split <;> omega

theorem inner_fits (hβ : 1 ≤ β) (r J : ℕ) :
    (↑(inner β r / 2) : ℝ) ≤ (β * ((J : ℝ) + 1)) ^ 2 := by
  have h : (inner β r : ℝ) ≤ β ^ 2 := by
    unfold inner
    split
    · assumption
    · simpa using (one_le_pow₀ (n := 2) hβ)
  exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans
    (h.trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right
      (by linarith) (by simp)) _))

theorem collar_window (D B : ℕ) {δ L : ℝ} (hd : 0 < δ) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ β : ℝ in atTop, ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      2 ≤ r ∧
      (↑(2 * count β r : ℕ) : ℝ) + 1 ≤ Real.exp (δ * β) ∧
      let J := 2 * count β r
      2 * (inner β r / 2 + reach D B (width L β J) J) + 1 ≤ 2 * r := by
  obtain ⟨d, hd', H⟩ := reach_room D B (by norm_num : (0 : ℝ) < 1024) hL
  refine ⟨d, hd', ?_⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (H.and
    ((gains_room (by norm_num : (0 : ℝ) < 1024) hd).and (eventually_ge_atTop 2)))
  filter_upwards [log_small hd', eventually_ge_atTop X,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (d * X))] with β hl hx hh
  intro r hr
  let x := min (Real.sqrt r) β
  have h₁ : X ≤ x := le_min (le_of_mul_le_mul_left (hh.trans hr) hd') hx
  have h₂ : x ≤ β := min_le_right _ _
  have h₃ : Real.log β ≤ d * x := by
    unfold x
    rcases le_total (Real.sqrt r) β with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  obtain ⟨hf,he,hx'⟩ := hX x h₁
  have h₄ : x ^ 2 ≤ r :=
    (pow_le_pow_left₀ (by linarith) (show x ≤ Real.sqrt r from min_le_left _ _) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  have hr' : 2 ≤ r := by
    have h : (2 : ℝ) ≤ r := by nlinarith [show 2 ≤ x from hx']
    exact_mod_cast h
  refine ⟨hr', he β h₂, ?_⟩
  intro J
  have h₅ : 4 * reach D B (width L β J) J ≤ r := by
    have ht : 4 * (reach D B (width L β J) J : ℝ) ≤ r :=
      (hf β h₂ h₃).trans h₄
    exact_mod_cast ht
  have ht := (inner_range β (show 1 ≤ r by omega)).2
  omega

theorem count_near (hb : 0 ≤ β) (hr : 1 ≤ r) (hc : (r : ℝ) ≤ β ^ 2) :
    (1 / 2 : ℝ) ^ count β r ≤ 1 / (r : ℝ) ^ 2 := by
  have hp : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hp
  have he : 0 < Real.sqrt r := zero_lt_one.trans_le hx
  refine (count_exp hb r).trans ?_
  rw [min_eq_left (Real.sqrt_le_iff.mpr ⟨hb,hc⟩), Real.exp_neg, one_div]
  refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
  nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg r)]
  rw [← pow_mul, ← Real.exp_log
    (by positivity : (0 : ℝ) < Real.sqrt r ^ (2 * 2 : ℕ)), Real.exp_le_exp, Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos he, hx]

def paired (M : ℕ) [NeZero M] (a β : ℝ) (r : ℕ) :=
  pairMean (cube4 M) a β (shell (2 * M) β (inner β r)) (shell (2 * M) β (2 * r))

theorem count_cost (M : ℕ) [NeZero M] (hb : 0 ≤ β) (hr : 1 ≤ r) :
    let S := (Set.univ : Set (Link4D (cube4 M) → G₂))
    (1 / 2 : ℝ) ^ count β r * (raw β S (inner β r) + raw β S (2 * r)) ≤
      2 / (r : ℝ) ^ 2 * raw β S r + 8 * Real.exp (-(514 * β)) := by
  intro S
  have hs : MeasurableSet S := MeasurableSet.univ
  have hn := raw_nonneg β hs r
  have hn' := raw_nonneg β hs (2 * r)
  by_cases h : (r : ℝ) ≤ β ^ 2
  · rw [inner, ite_eq_left h]
    have h' := raw_anti β hs (show r ≤ 2 * r by omega)
    have h₁ := count_near hb hr h
    refine (mul_le_mul h₁ (show raw β S r + raw β S (2 * r) ≤ 2 * raw β S r by linarith only [h'])
      (add_nonneg hn hn') (by positivity)).trans ?_
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · have h₁ := count_exp hb r
    rw [min_eq_right ((Real.le_sqrt hb (Nat.cast_nonneg _)).mpr (le_of_not_ge h))] at h₁
    have ha : raw β S (inner β r) + raw β S (2 * r) ≤ 8 := by
      linarith only [show raw β S (inner β r) ≤ 4 from full_bound M β _,
        show raw β S (2 * r) ≤ 4 from full_bound M β _]
    refine (mul_le_mul h₁ ha (add_nonneg (raw_nonneg β hs _) hn') (by positivity)).trans ?_
    rw [mul_comm _ (8 : ℝ)]
    exact le_add_of_nonneg_left (by positivity)

/-- At every radius from a squared logarithm of the coupling onwards.
For very large radii the earlier member of the pair can be moved all
the way in to radius one, making the estimate independent of the size
of the later collar. -/
theorem full_pair (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) (ρ : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ β : ℝ in atTop, ∀ (M : ℕ) [NeZero M],
      (∃ m : ℕ, M = 2 * m) → β ≤ ↑(2 * M : ℕ) →
      (Fintype.card (Site4D (cube4 M)) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ r : ℕ, Real.log β ≤ d * Real.sqrt r →
      let S := (Set.univ : Set (Link4D (cube4 (2 * M)) → G₂))
      |raw β S (2 * r) - paired M a β r| ≤
        2 / (r : ℝ) ^ 2 * raw β S r + 16 * Real.exp (-(514 * β)) := by
  obtain ⟨δ,L,D,hδ,hL,_,H⟩ := wilson_relative ha ha'
  obtain ⟨B,hB⟩ := H ρ 514
  obtain ⟨d, hd, h⟩ := collar_window D B hδ hL
  refine ⟨d,hd,?_⟩
  filter_upwards [hB,h,eventually_ge_atTop 1] with β hβ hw hb
  intro M _ hm hN hv r hr S
  obtain ⟨m,hm⟩ := hm
  obtain ⟨hr',hδ',hc⟩ := hw r hr
  have ht := inner_range β (show 1 ≤ r by omega)
  have hh := hβ (doubled M) (cube4 m) (fun _ ↦ hm) (fun _ ↦ hN) hv
    0 (count β r) hδ' (inner β r / 2) (inner_fits hb r _)
    (ballLinkPred (2 * M) (2 * r) 0) (patch_contains M hc)
    (shell_continuous _ β _) (shell_continuous _ β _)
    (shell_bound β _) (shell_bound β _) (shell_reads M β ht.1) (shell_patch β (2 * r))
  rw [successive _ β (show inner β r ≤ 2 * r by omega), raw_full, raw_full] at hh
  have hn := count_cost (2 * M) (zero_le_one.trans hb) (show 1 ≤ r by omega)
  unfold paired
  dsimp only at hh hn
  linarith only [hh, hn]

/-! ## Extra room in the actual sparse cutoff

When R⁴ is comparable to β, the number of ordered witnesses is cheaper
than the power set. When R⁴ is larger the original power set estimate
suffices. The cap in both calculations is the one in the annulus test.
-/

open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem four : F₂.c_R = 4 :=
  CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1

theorem slope_floor : 1 / 20 ≤ slope F₂ := by
  unfold SparseWilsonCubeCorrelators4D.slope faithfulOneLoopSlope
  rw [four]
  have h : (11 : ℝ) / (24 * 16) ≤ 11 / (24 * Real.pi ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [Real.pi_lt_four,Real.pi_pos]
  nlinarith [Real.log_two_gt_d9]

theorem index_bound {j : ℕ} (hb : slope F₂ * j ≤ β) : (j : ℝ) ≤ 20 * β := by
  linarith only [hb, mul_le_mul_of_nonneg_right slope_floor (Nat.cast_nonneg j)]

theorem box_side (M j : ℕ) (μ : Fin 4) : box M j μ = 2 * (2 ^ (j + j) * M) := by
  simp [box, cube4, twoLoopTorusSide, dyadicConfBase, pow_add, mul_assoc]

theorem box_volume (M j : ℕ) [NeZero M] :
    (Fintype.card (Site4D (box M j)) : ℝ) =
      (2 * (M : ℝ)) ^ 4 * Real.exp (8 * (j : ℝ) * Real.log 2) := by
  have he : Fintype.card (Site4D (box M j)) = (2 * (2 ^ (j + j) * M)) ^ 4 := by
    simp [box_side]
  rw [he, mul_assoc (8 : ℝ) (j : ℝ), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast
  rw [pow_add]
  ring

theorem total_volume (M : ℕ) [NeZero M] {j : ℕ} (hb : slope F₂ * j ≤ β)
    (hM : (2 * (M : ℝ)) ^ 4 ≤ β) :
    (Fintype.card (Site4D (box M j)) : ℝ) ≤ Real.exp (161 * β) := by
  have hm : (2 * (M : ℝ)) ^ 4 ≤ Real.exp β := by linarith only [hM, Real.add_one_le_exp β]
  rw [box_volume]
  refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [index_bound hb, mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg j)]

theorem seats_lower (hR : 2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4) :
    12000 * β ≤ (seats (2 * R) : ℝ) := by
  rw [four] at hR
  unfold seats
  push_cast
  have h := pow_le_pow_left₀ (by positivity)
    (show 4 * (R : ℝ) ≤ 2 * (2 * (R : ℝ)) + 1 by linarith) 4
  linarith only [hR,h,show (0 : ℝ) ≤ R ^ 4 by positivity]

theorem seats_upper (hR : 1 ≤ R) (hβ : (R : ℝ) ^ 4 ≤ 1024 * β) :
    6 * (2 * (↑(2 * R : ℕ) : ℝ) + 1) ^ 4 ≤ 4000000 * β := by
  have hu : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast
  have h := pow_le_pow_left₀ (by positivity)
    (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) 4
  linarith only [h,hβ,show (0 : ℝ) ≤ R ^ 4 by positivity]

theorem cap_cost {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε)
    (hb : slope F₂ * j ≤ β) (hR : 2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4) :
    6000 * β ≤ ε / 48 * β * annulusCap F₂ ε F₂.c_R⁻¹ j R := by
  let k := annulusCap F₂ ε F₂.c_R⁻¹ j R
  have hm : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hs := slope_pos F₂
  have hk : (8 * Real.log 2 + 0) * j + (seats (2 * R) : ℝ) * Real.log 2 +
      (2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4) ≤ ε/48 * (slope F₂ * j) * k := by
    rw [mul_comm (ε/48 * _)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ε / 48)) (Nat.cast_nonneg k))
  have hu : 0 ≤ 2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 := by
    have := F₂.hc_R_pos
    positivity
  have hl : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [hk,hu,seats_lower hR,mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (seats (2 * R))),mul_nonneg (show 0 ≤ Real.log 2 by linarith) hm.le]

theorem witness_room {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ 4 ≤ 1024 * β →
      6 * (2 * (↑(2 * R : ℕ) : ℝ) + 1) ^ 4 ≤ Real.exp (ε / 96 * β) := by
  have hh : 0 < ε / 192 := by positivity
  filter_upwards [log_small hh, eventually_gt_atTop 0,
    eventually_ge_atTop (Real.log 4000000 / (ε / 192))] with β hl hb he'
  intro R hR hr
  refine (seats_upper hR hr).trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [Real.log_mul (by norm_num) hb.ne']
  linarith only [hl,(div_le_iff₀ hh).mp he']

/-- No change to the sparse event. The ordered witness estimate recovers
the entropy already present in the cap when R⁴ ≤ 1024β. -/
theorem sparse_tail (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ R : ℕ, 2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      prob chi β (targetSet M ε j R)ᶜ ≤ Real.exp (-(1024 * β)) := by
  have ht := grows (slope_pos F₂)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (witness_room he)
  filter_upwards [weighted_escape F₂ M he 0, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop X),
    ht.eventually (eventually_ge_atTop (slrpPeierlsBetaMin 2 ε 1)),
    ht.eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4))] with j hw hj hx hq hm
  intro β hb R hR
  have hp : 0 < β := lt_of_lt_of_le (mul_pos (slope_pos F₂) (Nat.cast_pos.mpr hj)) hb
  have hr : 1 ≤ R := by
    by_contra! h
    have : R = 0 := by omega
    subst R
    norm_num at hR
    linarith
  let S := targetSet M ε j R
  by_cases hv : (R : ℝ) ^ 4 ≤ 1024 * β
  · let k := annulusCap F₂ ε F₂.c_R⁻¹ j R
    have h := escape_le F₂ (fun _ ↦ 2 ^ (j + j) * M) (box_side M j) he
      (hq.trans hb) (2 * R) k
    refine h.trans ?_
    have h' := mul_le_mul (total_volume M hb (hm.trans hb))
      (pow_le_pow_left₀ (by positivity) (hX β (hx.trans hb) R hr hv) k)
      (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hc : 6000 * β ≤ ε / 48 * β * k := cap_cost hj he hb hR
    linarith only [hc,hp]
  · let T := 2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4
    have h := hw β hb (2 * R) T
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
    have ht' : Real.exp T * prob chi β Sᶜ ≤ (2 * (M : ℝ)) ^ 4 := h
    refine le_of_mul_le_mul_left (ht'.trans ?_) (Real.exp_pos T)
    rw [← Real.exp_add]
    refine (hm.trans hb).trans ?_
    unfold T
    linarith only [Real.add_one_le_exp (2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 +
      -(1024 * β)),hR,not_le.mp hv,hp]

/-! ## The schedule and its coarse box -/

open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

def halfSide (M j : ℕ) := 2 ^ j * dyadicConfBase M j

instance half_neZero (M j : ℕ) [NeZero M] : NeZero (halfSide M j) :=
  ⟨(Nat.mul_pos (by positivity) (dyadicConfBase_pos (NeZero.pos M) j)).ne'⟩

theorem half_even (M : ℕ) {j : ℕ} (hj : 1 ≤ j) : ∃ m : ℕ, halfSide M j = 2 * m := by
  cases j with
  | zero => omega
  | succ i =>
    refine ⟨2 ^ i * dyadicConfBase M (i + 1), ?_⟩
    rw [halfSide, pow_succ', mul_assoc]

theorem half_volume (M j : ℕ) [NeZero M] :
    (Fintype.card (Site4D (cube4 (halfSide M j))) : ℝ) ≤ Fintype.card (Site4D (box M j)) := by
  have h : Fintype.card (Site4D (cube4 (halfSide M j))) = halfSide M j ^ 4 := by
    rw [card_site4D]
    simp [cube4]
  have h' : Fintype.card (Site4D (box M j)) = (2 * halfSide M j) ^ 4 := by
    rw [card_site4D]
    simp [box,twoLoopTorusSide,cube4,halfSide]
  rw [h,h']
  exact Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) _)

theorem half_side (M j : ℕ) [NeZero M] :
    ((j : ℝ) + 1) ^ 2 ≤ ↑(2 * halfSide M j : ℕ) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.pos M
  have hj : (j : ℝ) + 1 ≤ 2 ^ j := by
    exact_mod_cast (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
  unfold halfSide dyadicConfBase
  push_cast
  rw [sq]
  exact (mul_self_le_mul_self (by positivity) hj).trans
    (le_trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) hm) (by positivity)) (le_mul_of_one_le_left
        (by positivity) (by norm_num)))

/-- A uniform upper constant also covers all early, possibly irregular
steps of the additive schedule correction. -/
theorem linear_cap {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ i : ℕ, faithfulTwoLoopBetaSchedule F₂ b₀ δ i ≤ A * (i + 1 : ℝ) := by
  let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
  let B := 2 * slope F₂ + b₀
  obtain ⟨m,h⟩ := eventually_atTop.mp
    (faithfulTwoLoopBetaSchedule_eventually_linear_band F₂ hb hδ ht)
  let C := ∑ i ∈ Finset.range m, |b i|
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  let A := max 1 B + C
  have ha : 1 ≤ A := le_add_of_le_of_nonneg (le_max_left _ _) hc
  refine ⟨A, ha, fun i ↦ ?_⟩
  rcases le_or_gt m i with hi|hi
  · have hh : B ≤ A := le_add_of_le_of_nonneg (le_max_right _ _) hc
    exact (h i hi).2.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have hv : |b i| ≤ C := Finset.single_le_sum (f := fun i ↦ |b i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hi)
  have hC : C ≤ A := le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _))
  exact (le_abs_self _).trans (hv.trans (hC.trans
    (le_mul_of_one_le_right (zero_le_one.trans ha) (by simp))))

def factor (b : ℕ → ℝ) (j k : ℕ) :=
  256 * b (j - (k + 1)) ^ 2 / b (j - k) ^ 2

theorem factor_nonneg (b : ℕ → ℝ) (j k : ℕ) : 0 ≤ factor b j k := by
  unfold factor
  positivity

theorem coupling_control {b : ℕ → ℝ} {A : ℝ} (ha : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) {i j : ℕ} (h : i ≤ j) :
    b i ≤ 20 * A * b j := by
  have hp := zero_le_one.trans ha
  have hc := mul_le_mul_of_nonneg_right slope_floor (show (0 : ℝ) ≤ j + 1 by positivity)
  have he := mul_le_mul_of_nonneg_left (hc.trans (hl j)) hp
  exact (hu i).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.mpr h) le_rfl) hp).trans (by linarith only [he]))

theorem factor_bound {b : ℕ → ℝ} {A : ℝ} (ha : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) (j k : ℕ) :
    factor b j k ≤ 256 * (20 * A) ^ 2 := by
  have hp (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  have he := coupling_control ha hl hu (show j - (k + 1) ≤ j - k by omega)
  unfold factor
  rw [div_le_iff₀ (sq_pos_of_pos (hp _)), mul_assoc 256, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp _).le he 2) (by norm_num)

/-! ## Comparison of the positive relative increments -/

/-- The exact unnormalized second moment on the fixed event. -/
def amount (β : ℝ) (S : Set Ω) (r : ℕ) := prob chi β S * raw β S r

theorem amount_anti (β : ℝ) {S : Set Ω} (hS : MeasurableSet S) : Antitone (amount β S) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (raw_anti β hS h) (prob_nn β S)

theorem amount_cost {S : Set (Link4D (cube4 (2 * M)) → G₂)}
    (hS : IsOpen S) (hp : 0 < prob chi β S) (hr : 1 ≤ r)
    (hq : prob chi β Sᶜ ≤ Real.exp (-(514 * β)))
    (hc : |raw β (Set.univ : Set (Link4D (cube4 (2 * M)) → G₂)) (2 * r) -
      paired M a β r| ≤ 2 / (r : ℝ) ^ 2 * raw β
        (Set.univ : Set (Link4D (cube4 (2 * M)) → G₂)) r + 16 * Real.exp (-(514 * β))) :
    |amount β S (2 * r) - paired M a β r| ≤
      2 / (r : ℝ) ^ 2 * amount β S r + 28 * Real.exp (-(514 * β)) := by
  have h₁ := (abs_le.mp (raw_excision β hS hp hr)).2
  have h₂ := raw_excision β hS hp (show 0 < 2 * r by omega)
  have hd : 2 / (r : ℝ) ^ 2 ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast hr))
  unfold amount
  refine (abs_sub_le _ _ _).trans ((add_le_add ((abs_sub_comm _ _).le.trans h₂) hc).trans ?_)
  have hv := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 2 / (r : ℝ) ^ 2 by positivity)
  linarith only [hv,hq,mul_le_mul_of_nonneg_right hd (prob_nn β Sᶜ)]

/-- The same denominator is used for the actual and the retained pair. -/
def charge (c x y : ℝ) := max 0 ((c * y - x) / x)

theorem charge_change {c x y z t : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (h : |y - z| ≤ t * x) :
    |charge c x y - charge c x z| ≤ c * t := by
  have he : |(c * y - x) / x - (c * z - x) / x| ≤ c * t := by
    rw [← sub_div, sub_sub_sub_cancel_right, ← mul_sub, abs_div, abs_of_pos hx,
      abs_mul, abs_of_nonneg hc, div_le_iff₀ hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hc
  unfold charge
  have hv := (abs_nonneg _).trans he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  rw [abs_le, max_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- Equation for one loss, including a zero projection. -/
theorem loss_eq (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ} (hb : ∀ i, 0 < b i)
    (j R k : ℕ) (hp : 0 < prob chi (b j) (targetSet M ε j R)) :
    let v := amount (b j) (targetSet M ε j R)
    loss (row M ε b j R) k = charge (factor b j k) (v (2 ^ k)) (v (2 * 2 ^ k)) := by
  intro v
  let S := targetSet M ε j R
  let x := raw (b j) S (2 ^ k)
  let y := raw (b j) S (2 * 2 ^ k)
  let p := prob chi (b j) S
  have h₀ (i : ℕ) : row M ε b j R i =
      b (j - i) ^ 2 * ((↑(2 ^ i : ℕ) : ℝ) ^ 8 * raw (b j) S (2 ^ i)) :=
    congrArg (b (j - i) ^ 2 * ·) (signal_factor cont (b j) _ S (cubeSource M j))
  rw [loss,h₀,h₀,pow_succ' 2 k, charge, factor]
  congr 1
  change (b (j - (k + 1)) ^ 2 * ((↑(2 * 2 ^ k : ℕ) : ℝ) ^ 8 * y) -
    b (j - k) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * x)) /
      (b (j - k) ^ 2 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * x)) =
      (256 * b (j - (k + 1)) ^ 2 / b (j - k) ^ 2 * (p * y) - p * x) / (p * x)
  by_cases hx : x = 0
  · simp [hx]
  push_cast
  have hp' : p ≠ 0 := hp.ne'
  have h := (hb (j - k)).ne'
  field_simp
  ring

def kept (M : ℕ) [NeZero M] (ε a : ℝ) (b : ℕ → ℝ) (j R k : ℕ) :=
  charge (factor b j k) (amount (b j) (targetSet M ε j R) (2 ^ k))
    (paired (halfSide M j) a (b j) (2 ^ k))

theorem relative_cost {x y z β : ℝ} (k : ℕ) (hx : Real.exp (-(512 * β)) ≤ x)
    (h : |y - z| ≤ 2 / (↑(2 ^ k : ℕ) : ℝ) ^ 2 * x + 28 * Real.exp (-(514 * β))) :
    |y - z| ≤ (2 / ((2 : ℝ) ^ k) ^ 2 + 28 * Real.exp (-(2 * β))) * x := by
  push_cast at h
  refine h.trans ?_
  rw [add_mul, mul_assoc 28]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)) (by norm_num))
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Conditions on a dyadic step k in the comparison. The energy test
is on the actual restriction before division by its probability. -/
def comparable (M : ℕ) [NeZero M] (ε d β : ℝ) (j R k : ℕ) : Prop :=
  Real.log β ≤ d * Real.sqrt (2 ^ k) ∧
    Real.exp (-(512 * β)) ≤ amount β (targetSet M ε j R) (2 ^ k)

theorem step_cost (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
      2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ k : ℕ, comparable M ε d (b j) j R k →
      |loss (row M ε b j R) k - kept M ε a b j R k| ≤
        256 * (20 * A) ^ 2 * (2 / ((2 : ℝ) ^ k) ^ 2 + 28 * Real.exp (-(2 * b j))) := by
  obtain ⟨d,hd,H⟩ := full_pair ha ha' 161
  have hp (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono hv (grows (slope_pos F₂))
  refine ⟨d,hd,?_⟩
  filter_upwards [sparse_tail M he, target_mass M he, ht.eventually H,
    ht.eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A),
    eventually_ge_atTop 1] with j hq hm hh hM hj hj'
  intro R hR k hk
  have hsize : b j ≤ ↑(2 * halfSide M j : ℕ) := by
    refine (hu j).trans (le_trans ?_ (half_side M j))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hk' : Real.log (b j) ≤ d * Real.sqrt (↑(2 ^ k : ℕ) : ℝ) := by
    push_cast
    exact hk.1
  have hf := hh (halfSide M j) (half_even M hj') hsize
    ((half_volume M j).trans (total_volume M (hv j) hM)) (2 ^ k) hk'
  have hs : 0 < prob chi (b j) (targetSet M ε j R) :=
    lt_of_lt_of_le (by norm_num) (hm _ (hv j) R hR)
  have ht' : prob chi (b j) (targetSet M ε j R)ᶜ ≤ Real.exp (-(514 * b j)) :=
    (hq _ (hv j) R hR).trans (Real.exp_le_exp.mpr (by linarith only [hp j]))
  have hab := amount_cost (M := halfSide M j) (target_open M ε j R) hs
    (show 1 ≤ 2 ^ k from one_le_pow₀ (by decide)) ht' hf
  rw [loss_eq M ε hp j R k hs, kept]
  exact (charge_change (factor_nonneg b j k) (lt_of_lt_of_le (Real.exp_pos _) hk.2)
    (relative_cost k hk.2 hab)).trans
      (mul_le_mul_of_nonneg_right (factor_bound hA hl hu j k) (by positivity))

/-! ## Uniform summation over the comparison range -/

theorem dyadic_head (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  norm_num
  linarith only [h]

theorem geometric_share {K d τ : ℝ} (hd : 0 < d) (ht : 0 < τ)
    (hb : d * (8 * K / τ) ≤ Real.log β)
    {k : ℕ} (hk : Real.log β ≤ d * Real.sqrt (2 ^ k)) :
    K * (2 / ((2 : ℝ) ^ k) ^ 2) ≤ τ / 4 * (1 / 2 : ℝ) ^ k := by
  have hh : 8 * K / τ ≤ (2 : ℝ) ^ k :=
    (le_of_mul_le_mul_left (hb.trans hk) hd).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))⟩)
  rw [div_pow, one_pow]
  have he := (div_le_iff₀ ht).mp hh
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  field_simp
  linarith only [he]

theorem exponential_share {K τ : ℝ} (hK : 0 ≤ K) (ht : 0 < τ)
    (hb : 2240 * K / τ ≤ β) (hp : 0 < β)
    {n : ℕ} (hn : (n : ℝ) ≤ 40 * β) :
    n * (K * (28 * Real.exp (-(2 * β)))) ≤ τ / 2 := by
  have hx : β ≤ Real.exp β := by linarith only [Real.add_one_le_exp β]
  have hsq := pow_le_pow_left₀ hp.le hx 2
  rw [sq (Real.exp β), ← Real.exp_add, ← two_mul] at hsq
  rw [Real.exp_neg]
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hb) hp.le
  have h₁ := mul_le_mul_of_nonneg_left hsq ht.le
  have h₂ := mul_le_mul_of_nonneg_left hn hK
  field_simp
  linarith only [he,h₁,h₂]

theorem sum_share {K d τ : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (ht : 0 < τ)
    (hb : d * (8 * K / τ) ≤ Real.log β)
    (hb' : 2240 * K / τ ≤ β) (hp : 0 < β)
    {n : ℕ} (hn : (n : ℝ) ≤ 40 * β)
    (u : ℕ → ℝ) (I : Finset ℕ) (hI : I ⊆ Finset.range n)
    (hi : ∀ k ∈ I, Real.log β ≤ d * Real.sqrt (2 ^ k))
    (hu : ∀ k ∈ I, u k ≤ K * (2 / ((2 : ℝ) ^ k) ^ 2 + 28 * Real.exp (-(2 * β)))) :
    ∑ k ∈ I, u k ≤ τ := by
  let g (k : ℕ) := τ / 4 * (1 / 2 : ℝ) ^ k + K * (28 * Real.exp (-(2 * β)))
  have h : ∑ k ∈ I, u k ≤ ∑ k ∈ I, g k := by
    refine Finset.sum_le_sum fun k hk ↦ (hu k hk).trans ?_
    rw [mul_add]
    exact add_le_add (geometric_share hd ht hb (hi k hk)) le_rfl
  refine h.trans ((Finset.sum_le_sum_of_subset_of_nonneg hI
    (fun k _ _ ↦ show 0 ≤ g k by unfold g; positivity)).trans ?_)
  unfold g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (dyadic_head n) (by positivity : 0 ≤ τ / 4),
    exponential_share hK ht hb' hp hn]

theorem horizon_length (M : ℕ) [NeZero M] {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 → (n : ℝ) ≤ 40 * β := by
  obtain ⟨N, hN⟩ := dyadic_window M hℓ δuv
  filter_upwards [eventually_ge_atTop N] with j hj
  intro β hb n hn
  have he := hN j n hn
  have hx : (n : ℝ) ≤ 2 * j := by exact_mod_cast (show n ≤ 2 * j by omega)
  linarith only [hx,index_bound hb]

/-- The entire sum of absolute changes in the positive relative
increments tends to zero, uniformly over all subfamilies of the
comparison range on each admissible dyadic chain. The retained pair
is computed from the full Wilson field with no restriction. -/
theorem uniform_change (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    (ht : Tendsto δ atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ d : ℝ, 0 < d ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ j : ℕ in atTop,
      ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ I : Finset ℕ, I ⊆ Finset.range n →
      (∀ k ∈ I, comparable M ε d (b j) j R k) →
      ∑ k ∈ I, |loss (row M ε b j R) k - kept M ε a b j R k| ≤ τ := by
  intro b
  obtain ⟨A,hA,hu⟩ := linear_cap hb hδ ht
  have hl := schedule_lower hb hδ
  obtain ⟨d,hd,H⟩ := step_cost M he ha ha' hA hl hu
  let K := 256 * (20 * A) ^ 2
  have hK : 0 ≤ K := by unfold K; positivity
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  have ht' : Tendsto b atTop atTop := tendsto_atTop_mono hv (grows (slope_pos F₂))
  refine ⟨d,hd,fun τ hτ ↦ ?_⟩
  filter_upwards [H,horizon_length M hℓ δuv,
    ht'.eventually (eventually_ge_atTop (2240 * K / τ)),
    ht'.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (d * (8 * K / τ))))] with j hj hh h₁ h₂
  intro R hr n hn I hI hi
  have hp : 0 < b j := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl j)
  exact sum_share hK hd hτ h₂ h₁ hp (hh _ (hv j) n hn)
    (fun k ↦ |loss (row M ε b j R) k - kept M ε a b j R k|) I hI
    (fun k hk ↦ (hi k hk).1) (fun k hk ↦ hj R hr k (hi k hk))

/-! ## What happens below the exponential threshold -/

theorem terminal_small {x y β : ℝ} {n : ℕ} (hp : 1 ≤ β)
    (hn : (n : ℝ) ≤ 40 * β) (hx : 0 ≤ x) (hx' : x ≤ β ^ 2)
    (hy : y ≤ Real.exp (-(512 * β))) :
    2 * (x ^ 2 * (((2 : ℝ) ^ n) ^ 8 * y)) ≤ Real.exp (-(180 * β)) := by
  have h₁ : 2 ≤ Real.exp β := by linarith only [hp,Real.add_one_le_exp β]
  have h₂ : x ≤ Real.exp (2 * β) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact hx'.trans (pow_le_pow_left₀ (zero_le_one.trans hp)
      (by linarith only [Real.add_one_le_exp β]) 2)
  have h₃ : (2 : ℝ) ^ n ≤ Real.exp (40 * β) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ n), Real.log_pow, Real.exp_le_exp]
    linarith only [hn,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (by positivity)) (sq_nonneg x)) (by norm_num)).trans ?_
  refine (mul_le_mul h₁ (mul_le_mul (pow_le_pow_left₀ hx h₂ 2)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ 8)
      (Real.exp_pos _).le) (by positivity) (by positivity)) (by positivity)
      (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [hp]

theorem late_small (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    {b : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (hl : ∀ i : ℕ, slope F₂ * (i + 1 : ℝ) ≤ b i)
    (hu : ∀ i : ℕ, b i ≤ A * (i + 1 : ℝ))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∀ k ≤ n, amount (b j) (targetSet M ε j R) (2 ^ k) ≤ Real.exp (-(512 * b j)) →
      row M ε b j R n ≤ Real.exp (-(180 * b j)) := by
  have hp (i) : 0 < b i := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl i)
  have hv (i : ℕ) : slope F₂ * i ≤ b i :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl i)
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono hv (grows (slope_pos F₂))
  filter_upwards [target_mass M he,horizon_length M hℓ δuv,
    ht.eventually (eventually_ge_atTop (20 * A))] with j hm hh hb
  intro R hr n hn k hk hq
  let S := targetSet M ε j R
  have hS : MeasurableSet S := (target_open M ε j R).measurableSet
  have hq' := (amount_anti (b j) hS (Nat.pow_le_pow_right (by decide) hk)).trans hq
  have hm' : 1 / 2 ≤ prob chi (b j) S := hm _ (hv j) R hr
  have hx : b (j - n) ≤ b j ^ 2 := (coupling_control hA hl hu (Nat.sub_le j n)).trans
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hb (hp _).le)
  have h := terminal_small (by linarith only [hb,hA] : 1 ≤ b j)
    (hh _ (hv j) n hn) (hp _).le hx hq'
  refine le_trans ?_ h
  have hf : row M ε b j R n =
      b (j - n) ^ 2 * ((↑(2 ^ n : ℕ) : ℝ) ^ 8 * raw (b j) S (2 ^ n)) :=
    congrArg (b (j - n) ^ 2 * ·) (signal_factor cont (b j) _ S (cubeSource M j))
  rw [hf,amount]
  push_cast
  have hn' := raw_nonneg (b j) hS (2 ^ n)
  linarith only [mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ b (j - n) ^ 2 * (((2 : ℝ) ^ n) ^ 8 * raw (b j) S (2 ^ n)) by positivity)]

/-- Uniform comparison of the two sums. In the alternative, the final
running second moment itself is exponentially small. -/
theorem sums_or_small (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    (ht : Tendsto δ atTop (𝓝 0)) {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∃ d : ℝ, 0 < d ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ j : ℕ in atTop,
      ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      row M ε b j R n ≤ Real.exp (-(180 * b j)) ∨
      ∀ m ≤ n, Real.log (b j) ≤ d * Real.sqrt (2 ^ m) →
        |(∑ k ∈ Finset.Ico m n, loss (row M ε b j R) k) -
          ∑ k ∈ Finset.Ico m n, kept M ε a b j R k| ≤ τ := by
  intro b
  obtain ⟨A,hA,hu⟩ := linear_cap hb hδ ht
  obtain ⟨d,hd,H⟩ := uniform_change M he ha ha' hb hδ ht hℓ δuv
  refine ⟨d,hd,fun τ hτ ↦ ?_⟩
  filter_upwards [H τ hτ, late_small M he hA (schedule_lower hb hδ) hu hℓ δuv]
    with j hj hs
  intro R hR n hn
  by_cases h : row M ε b j R n ≤ Real.exp (-(180 * b j))
  · exact Or.inl h
  right
  intro m _ hm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hj R hR n hn _
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) ?_)
  intro k hk
  obtain ⟨hmk,hkn⟩ := Finset.mem_Ico.mp hk
  exact ⟨hm.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hmk)) hd.le),
    (lt_of_not_ge (fun hx ↦ h (hs R hR n hn k hkn.le hx))).le⟩

end
end Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
