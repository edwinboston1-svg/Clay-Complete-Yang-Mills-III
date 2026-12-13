/-
  CouplingTiedStapledObsStepAndDegenerateBeds4D.lean -- COUPLING-TIED STAPLED KERNEL OBSERVABLE
  STEP AND EXACT DEGENERATE BEDS FOR STEP 2.2.a (`CTOB1` TO `CTOB3`).

  Staked in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` (§5) before first compile.
  2026-12-06.

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  Nothing here proves either.

  Serves `CURRENT STEP: 2.2.a` of `DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D`:
  putting the one-block-step observable remainder under coupling-tied sharpness `a = κ * β` to the
  exact beds and degenerate instances on file before staking any weak-coupling bound:

    CTOB1 `coarseBoltzmann4D_stapled_zero`, `condFluctExpect_zero_eq_ymExpect4D`,
          `expCov_condFluctExpect_zero_eq_zero`, `ymExpect4D_sub_coarse_at_zero_sharpness`:
          at sharpness zero (`κ = 0`), `condFluctExpect` is the constant fine `ymExpect4D`, so
          `TV6`'s tilt covariance vanishes identically while `condFluctExpect - F_c` carries 100%
          of `ymExpect4D_β(F) - ymExpect4D_b(F_c)`.
    CTOB2 `ymExpect4D_couplingTied_twoPart_eq`, `abs_ymExpect4D_couplingTied_sub_coarse_le`,
          `siteCorr_faithfulRescaledCubeField_couplingTied_step_le`:
          exact two-part decomposition into (I) fibre-to-coarse observable dress under `ymExpect4D`
          at `b` and (II) `TV6` tilt covariance at `a = κ * β`, instantiated on the named Phase 2
          off-diagonal two-point observable `siteCorr` of `faithfulRescaledCubeField`.
    CTOB3 `fineStapledSchurQuadForm_le_mul_normSq`, `untied_sharpness_bounded_vs_wilson_divergent`,
          `couplingTied_staggered_gap_and_oneMode_bed`:
          generalises `FTS1` to arbitrary sharpness; refutes untied `a = a₀` as `β → ∞`; and proves
          on the staggered `(π, π, π, π)` mode + 1-mode quadratic bed that unseparated lattice
          observables have a `Θ(1 / β)` gap against bare Wilson for every `O(1)` shift `Δ₁`.

  No proof holes, no added postulates, no kernel-bypass evaluators.

  ENTERED INTO THE LIBRARY ON 2026-12-06 from the scratch folder of the session f0b73852
  (`STDLIB/build/aperanton/gate2_agy_20261206`); the text is unchanged but for this note.
  GRADE AT ENTRY: statements on `ymExpect4D` and on the block kernel of step 2.2.a (exact beds
  and one exact two-part decomposition).  No bound of the block step at weak coupling is proved
  here, and no line of it proves (UNB) or (A).
-/
import Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.FaithfulRescaledCubeField4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D Aperanton.OffDiagOSDatum
open Aperanton.FaithfulRescaledCubeField4D

noncomputable section

local instance instNeZeroTwoMulCTOB (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroCube4CTOB (M : ℕ) [NeZero M] : ∀ μ : Fin 4, NeZero (cube4 M μ) :=
  fun _ ↦ inferInstance

local instance instNeZeroBoxFullCTOB (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

section GeneralCompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma ymExpect4D_sub_local {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (b : ℝ)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) :
    ymExpect4D G s b N (fun V ↦ A V - B V) =
      ymExpect4D G s b N A - ymExpect4D G s b N B := by
  unfold ymExpect4D
  have hW := continuous_wilsonBoltzmann4D G (N := N) hs b
  have hiA : Integrable (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * A V) (linkHaar4D G N) :=
    (hW.mul hA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * B V) (linkHaar4D G N) :=
    (hW.mul hB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (fun V : Link4D N → G ↦ wilsonBoltzmann4D s b V * (A V - B V)) =
      fun V ↦ wilsonBoltzmann4D s b V * A V - wilsonBoltzmann4D s b V * B V :=
    funext fun V ↦ mul_sub _ _ _
  rw [heq, integral_sub hiA hiB, sub_div]

private lemma expCov_const_left {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {S R : (Link4D N → G) → ℝ} (hS : Continuous S) (c : ℝ) :
    expCov G S (fun _ ↦ c) R = 0 := by
  unfold expCov
  have hm : expMean G S (fun V ↦ c * R V) = c * expMean G S R := by
    unfold expMean
    have heq : (fun V : Link4D N → G ↦ Real.exp (S V) * (c * R V)) =
        fun V ↦ c * (Real.exp (S V) * R V) := funext fun V ↦ by ring
    rw [heq, integral_const_mul, mul_div_assoc]
  rw [hm, expMean_const G hS c, sub_self]

/-! ## Part 1 (`CTOB1`): Sharpness-Zero Degenerate Bed (`κ = 0`, Root 819 Bed on `TV6`) -/

/-- **CTOB1a (`coarseBoltzmann4D_stapled_zero`).**
    At sharpness `a = 0`, `coarseBoltzmann4D` under `stapledBlockKer` is the constant fine
    partition function `wilsonPartition4D G s β Nf`. -/
theorem coarseBoltzmann4D_stapled_zero {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (β : ℝ) (V : Link4D Nc → G) :
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V =
      wilsonPartition4D G s β Nf := by
  unfold coarseBoltzmann4D
  have h1 : (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V * wilsonBoltzmann4D s β U) =
      fun U ↦ wilsonBoltzmann4D s β U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  rw [h1]
  rfl

/-- **CTOB1b (`condFluctExpect_zero_eq_ymExpect4D`).**
    At sharpness `a = 0` (`κ = 0` in `a = κ * β`), the fibre conditional expectation
    `condFluctExpect G s 0 β F V` is constant in `V` and equals `ymExpect4D G s β Nf F`. -/
theorem condFluctExpect_zero_eq_ymExpect4D {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (β : ℝ) (F : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F V = ymExpect4D G s β Nf F := by
  unfold condFluctExpect
  rw [coarseBoltzmann4D_stapled_zero]
  have h1 : (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V * wilsonBoltzmann4D s β U * F U) =
      fun U ↦ wilsonBoltzmann4D s β U * F U :=
    funext fun U ↦ by rw [stapledBlockKer_zero, one_mul]
  rw [h1]
  rfl

/-- **CTOB1c (`expCov_condFluctExpect_zero_eq_zero`).**
    At sharpness `a = 0`, `expCov` of `condFluctExpect G s 0 β F` against ANY coarse direction `R`
    vanishes identically. -/
theorem expCov_condFluctExpect_zero_eq_zero {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (β : ℝ) (F : (Link4D Nf → G) → ℝ)
    {S R : (Link4D Nc → G) → ℝ} (hS : Continuous S) :
    expCov G S (condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F) R = 0 := by
  have hc : condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F =
      fun _ ↦ ymExpect4D G s β Nf F :=
    funext (condFluctExpect_zero_eq_ymExpect4D G s β F)
  rw [hc]
  exact expCov_const_left G hS _

/-- **CTOB1d (`ymExpect4D_sub_coarse_at_zero_sharpness`).**
    At `a = 0`, `TV6`'s tilt-covariance integral is `0`, while for every continuous coarse model
    observable `F_c`, `ymExpect4D G s b Nc (condFluctExpect G s 0 β F - F_c)` equals the entire
    step difference `ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c`. -/
theorem ymExpect4D_sub_coarse_at_zero_sharpness {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (β b : ℝ)
    (F : (Link4D Nf → G) → ℝ) {F_c : (Link4D Nc → G) → ℝ} (hFc : Continuous F_c) :
    (∫ t in (0 : ℝ)..1,
      expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
          polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b V)
        (condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F)
        (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) = 0) ∧
    ymExpect4D G s b Nc (fun V ↦ condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F V - F_c V) =
      ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c := by
  have hS : Continuous fun V : Link4D Nc → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hR : Continuous (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) :=
    (exp_polymerRem_stapled G (Nf := Nf) (Nc := Nc) hs 0 β b).1
  refine ⟨?_, ?_⟩
  · have hcov0 : ∀ t : ℝ,
        expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
            polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b V)
          (condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F)
          (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β b) = 0 :=
      fun t ↦ expCov_condFluctExpect_zero_eq_zero G s β F (hS.add (continuous_const.mul hR))
    simp_rw [hcov0, intervalIntegral.integral_zero]
  · have hc : (fun V : Link4D Nc → G ↦
        condFluctExpect G (Nf := Nf) (Nc := Nc) s 0 β F V - F_c V) =
        fun V ↦ ymExpect4D G s β Nf F - F_c V :=
      funext fun V ↦ by rw [condFluctExpect_zero_eq_ymExpect4D]
    rw [hc, ymExpect4D_sub_local G hs b continuous_const hFc,
      Aperanton.Peristrophe.ymExpect4D_const hs b]

/-! ## Part 2 (`CTOB2`): Two-Part Coupling-Tied Observable Step (`a = κ * β`) & `siteCorr` -/

/-- **CTOB2a (`ymExpect4D_couplingTied_twoPart_eq`).**
    Exact two-part decomposition of `ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c` under
    coupling-tied sharpness `a = κ * β`:
    (I) fibre-to-coarse observable dress `ymExpect4D_b(condFluctExpect_{κβ,β} F - F_c)` plus
    (II) `TV6`'s tilt-covariance integral along `[0, 1]`. -/
theorem ymExpect4D_couplingTied_twoPart_eq {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (κ β b : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F)
    {F_c : (Link4D Nc → G) → ℝ} (hFc : Continuous F_c) :
    ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c =
      ymExpect4D G s b Nc
          (fun V ↦ condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F V - F_c V) +
        ∫ t in (0 : ℝ)..1,
          expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
              polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (κ * β)) s β b V)
            (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F)
            (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (κ * β)) s β b) := by
  have hFb := continuous_condFluctExpect G (Nf := Nf) (Nc := Nc) hs (κ * β) β hF
  have hsub := ymExpect4D_sub_local G hs b hFb hFc
  have htv6 := ymExpect4D_stapled_sub_coarse_eq_integral_expCov G (Nf := Nf) (Nc := Nc)
    hs (κ * β) β b hF
  linarith

/-- **CTOB2b (`abs_ymExpect4D_couplingTied_sub_coarse_le`).**
    Quantitative two-part step bound at `a = κ * β`: bounding (I) the coarse `ymExpect4D` of the
    observable dress error by `ε_dress` and (II) the tilted covariance by `ε_cov` on `[0, 1]`
    bounds `|ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c| ≤ ε_dress + ε_cov`. -/
theorem abs_ymExpect4D_couplingTied_sub_coarse_le {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (κ β b : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F)
    {F_c : (Link4D Nc → G) → ℝ} (hFc : Continuous F_c)
    {ε_dress ε_cov : ℝ}
    (hdress : |ymExpect4D G s b Nc
      (fun V ↦ condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F V - F_c V)| ≤ ε_dress)
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |expCov G (fun V : Link4D Nc → G ↦ wilsonAction4D s b V + t *
            polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (κ * β)) s β b V)
          (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F)
          (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s (κ * β)) s β b)| ≤ ε_cov) :
    |ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c| ≤ ε_dress + ε_cov := by
  have hcov_int := abs_ymExpect4D_stapled_sub_coarse_le G (Nf := Nf) (Nc := Nc)
    hs (κ * β) β b hF hcov
  have hFb := continuous_condFluctExpect G (Nf := Nf) (Nc := Nc) hs (κ * β) β hF
  have hsub := ymExpect4D_sub_local G hs b hFb hFc
  rw [hsub] at hdress
  calc |ymExpect4D G s β Nf F - ymExpect4D G s b Nc F_c|
      = |(ymExpect4D G s β Nf F -
            ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F)) +
          (ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F) -
            ymExpect4D G s b Nc F_c)| := by ring_nf
    _ ≤ |ymExpect4D G s β Nf F -
            ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F)| +
          |ymExpect4D G s b Nc (condFluctExpect G (Nf := Nf) (Nc := Nc) s (κ * β) β F) -
            ymExpect4D G s b Nc F_c| := abs_add_le _ _
    _ ≤ ε_cov + ε_dress := add_le_add hcov_int hdress
    _ = ε_dress + ε_cov := add_comm _ _

private lemma continuous_faithfulRescaledCubeField_local
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (Z β : ℝ) (y : Site4D N) :
    Continuous (faithfulRescaledCubeField F_car Z β N y) := by
  unfold faithfulRescaledCubeField aff
  exact continuous_const.mul
    ((continuous_plaqCubeCellField (continuous_charPlaq G F_car.rep) y).sub continuous_const)

/-- **CTOB2c (`siteCorr_faithfulRescaledCubeField_couplingTied_step_le`).**
    Specialisation of `CTOB2b` to the named Phase 2 off-diagonal two-point observable
    `siteCorr` of `faithfulRescaledCubeField` between `(cube4 (2 * Nc), a_f, β, Z_f)` and
    `(cube4 Nc, 2 * a_f, b, Z_c)` under coupling-tied sharpness `a = κ * β`. -/
theorem siteCorr_faithfulRescaledCubeField_couplingTied_step_le
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (Nc : ℕ) [NeZero Nc] (κ a_f β b Z_f Z_c : ℝ) (x : SpacetimeN 2)
    {ε_dress ε_cov : ℝ}
    (hdress :
      let F_f : (Link4D (cube4 (2 * Nc)) → G) → ℝ := fun U ↦
        ∏ i : Fin 2, faithfulRescaledCubeField F_car Z_f β (cube4 (2 * Nc))
          (idxSite (cube4 (2 * Nc)) (cellIdx a_f 2 x i)) U
      let F_c : (Link4D (cube4 Nc) → G) → ℝ := fun V ↦
        ∏ i : Fin 2, faithfulRescaledCubeField F_car Z_c b (cube4 Nc)
          (idxSite (cube4 Nc) (cellIdx (2 * a_f) 2 x i)) V
      |ymExpect4D G F_car.wilsonPlaq b (cube4 Nc)
        (fun V ↦ condFluctExpect G (Nf := cube4 (2 * Nc)) (Nc := cube4 Nc)
          F_car.wilsonPlaq (κ * β) β F_f V - F_c V)| ≤ ε_dress)
    (hcov :
      let F_f : (Link4D (cube4 (2 * Nc)) → G) → ℝ := fun U ↦
        ∏ i : Fin 2, faithfulRescaledCubeField F_car Z_f β (cube4 (2 * Nc))
          (idxSite (cube4 (2 * Nc)) (cellIdx a_f 2 x i)) U
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |expCov G (fun V : Link4D (cube4 Nc) → G ↦ wilsonAction4D F_car.wilsonPlaq b V + t *
              polymerRem G (stapledBlockKer G (Nf := cube4 (2 * Nc)) (Nc := cube4 Nc)
                F_car.wilsonPlaq (κ * β)) F_car.wilsonPlaq β b V)
            (condFluctExpect G (Nf := cube4 (2 * Nc)) (Nc := cube4 Nc)
              F_car.wilsonPlaq (κ * β) β F_f)
            (polymerRem G (stapledBlockKer G (Nf := cube4 (2 * Nc)) (Nc := cube4 Nc)
              F_car.wilsonPlaq (κ * β)) F_car.wilsonPlaq β b)| ≤ ε_cov) :
    |siteCorr F_car.wilsonPlaq β (cube4 (2 * Nc)) a_f
        (faithfulRescaledCubeField F_car Z_f β (cube4 (2 * Nc))) 2 x -
      siteCorr F_car.wilsonPlaq b (cube4 Nc) (2 * a_f)
        (faithfulRescaledCubeField F_car Z_c b (cube4 Nc)) 2 x| ≤ ε_dress + ε_cov := by
  have hs : Continuous F_car.wilsonPlaq := continuous_charPlaq G F_car.rep
  have hFf : Continuous (fun U : Link4D (cube4 (2 * Nc)) → G ↦
      ∏ i : Fin 2, faithfulRescaledCubeField F_car Z_f β (cube4 (2 * Nc))
        (idxSite (cube4 (2 * Nc)) (cellIdx a_f 2 x i)) U) :=
    continuous_finsetProd _ fun i _ ↦ continuous_faithfulRescaledCubeField_local G F_car Z_f β _
  have hFc : Continuous (fun V : Link4D (cube4 Nc) → G ↦
      ∏ i : Fin 2, faithfulRescaledCubeField F_car Z_c b (cube4 Nc)
        (idxSite (cube4 Nc) (cellIdx (2 * a_f) 2 x i)) V) :=
    continuous_finsetProd _ fun i _ ↦ continuous_faithfulRescaledCubeField_local G F_car Z_c b _
  unfold siteCorr siteCorrSites
  exact abs_ymExpect4D_couplingTied_sub_coarse_le G
    (Nf := cube4 (2 * Nc)) (Nc := cube4 Nc) hs κ β b hFf hFc hdress hcov

end GeneralCompactGroup

/-! ## Part 3 (`CTOB3`): Arbitrary-Sharpness Quadratic Schur Bed & 1-Mode `Θ(1 / β)` Floor -/

section QuadraticSchurBeds

/-- **CTOB3a (`fineStapledSchurQuadForm_le_mul_normSq`).**
    For every sharpness `a ≥ 0` and coarse field `B : Link4D Nc → ℝ`, the fine stapled Schur
    quadratic form satisfies `0 ≤ fineStapledSchurQuadForm a B ≤ a * ∑ ℓ, (B ℓ) ^ 2`. -/
theorem fineStapledSchurQuadForm_le_mul_normSq {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {a : ℝ} (ha : 0 ≤ a) (B : Link4D Nc → ℝ) :
    0 ≤ fineStapledSchurQuadForm (Nf := Nf) a B ∧
      fineStapledSchurQuadForm (Nf := Nf) a B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
  let fFine : (Link4D Nf → ℝ) → ℝ := fun A ↦
    (∑ p : Plaquette4D Nf, (linPlaqCurl A p) ^ 2) +
      a * (∑ ℓ : Link4D Nc, (linStapledAvg A ℓ - B ℓ) ^ 2)
  have hf_nn : ∀ A, 0 ≤ fFine A := fun A ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hbdd : BddBelow (Set.range fFine) := ⟨0, by rintro _ ⟨A, rfl⟩; exact hf_nn A⟩
  have h0_le : 0 ≤ fineStapledSchurQuadForm (Nf := Nf) a B :=
    le_csInf ⟨fFine 0, 0, rfl⟩ (by rintro _ ⟨A, rfl⟩; exact hf_nn A)
  have hplaq0 : ∀ p : Plaquette4D Nf, linPlaqCurl (0 : Link4D Nf → ℝ) p = 0 := fun p ↦ by
    unfold linPlaqCurl; simp
  have hcond0 : ∀ (y : Site4D Nf) (ν : Fin 4) (b : Bool),
      linCondStep (0 : Link4D Nf → ℝ) y ν b = 0 := fun _ _ b ↦ by cases b <;> rfl
  have hstap0 : ∀ ℓ : Link4D Nc, linStapledAvg (0 : Link4D Nf → ℝ) ℓ = 0 := fun ℓ ↦ by
    unfold linStapledAvg linStapledPath linFwdTrans linLongTwoStep
    simp [hcond0]
  have hf0 : fFine 0 = a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
    dsimp [fFine]
    simp [hplaq0, hstap0]
  have hle : fineStapledSchurQuadForm (Nf := Nf) a B ≤ a * ∑ ℓ : Link4D Nc, (B ℓ) ^ 2 := by
    unfold fineStapledSchurQuadForm
    rw [← hf0]
    exact csInf_le hbdd ⟨0, rfl⟩
  exact ⟨h0_le, hle⟩

/-- **CTOB3b (`untied_sharpness_bounded_vs_wilson_divergent`).**
    Refutation of untied fixed sharpness `a = a₀` at weak coupling (`β → +∞`): on
    `B = staggeredTransverseMode L_c`, `β * fineStapledSchurQuadForm (a₀ / β) B ≤ 32 * a₀ * L_c ^ 4`
    stays uniformly bounded for all `β > 0`, whereas `β * ∑_p (linPlaqCurl B p) ^ 2 =
    512 * β * L_c ^ 4` grows linearly with `β` (and every `1 × 2` rectangle curl vanishes). -/
theorem untied_sharpness_bounded_vs_wilson_divergent (L_c : ℕ) [NeZero L_c]
    {a₀ β : ℝ} (ha₀ : 0 ≤ a₀) (hβ : 0 < β) :
    let B := staggeredTransverseMode L_c
    β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) (a₀ / β) B ≤
        32 * a₀ * (L_c : ℝ) ^ 4 ∧
      β * (∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2) =
        512 * β * (L_c : ℝ) ^ 4 ∧
      (∀ r : Rect1x2_4D (boxFull4D L_c), linRect1x2Curl B r = 0) := by
  intro B
  obtain ⟨hnorm, hplaq, hrect, _⟩ := staggeredTransverseMode_schur_lt_plaq_and_rect_zero L_c
  have hschur := (fineStapledSchurQuadForm_le_mul_normSq
    (Nf := boxFull4D (2 * L_c)) (div_nonneg ha₀ hβ.le) B).2
  have hmul : β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) (a₀ / β) B ≤
      32 * a₀ * (L_c : ℝ) ^ 4 := by
    calc β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) (a₀ / β) B
        ≤ β * ((a₀ / β) * ∑ ℓ : Link4D (boxFull4D L_c), (B ℓ) ^ 2) :=
          mul_le_mul_of_nonneg_left hschur hβ.le
      _ = (β * (a₀ / β)) * (32 * (L_c : ℝ) ^ 4) := by rw [hnorm]; ring
      _ = 32 * a₀ * (L_c : ℝ) ^ 4 := by rw [mul_div_cancel₀ a₀ hβ.ne']; ring
  refine ⟨hmul, ?_, hrect⟩
  rw [hplaq]; ring

/-- Exact 1D Gaussian variance `∫ exp(-(α/2) x²) x² dx / ∫ exp(-(α/2) x²) dx = 1 / α` (`α > 0`). -/
def oneModeQuadMean (α : ℝ) : ℝ := 1 / α

/-- **CTOB3c (`couplingTied_staggered_gap_and_oneMode_bed`).**
    For any coupling-tied ratio `0 < κ < 16` (including `κ = aBlockUV = 8`), coarse side `L_c ≥ 1`,
    and coupling shift `Δ₁ : ℝ` with `1024 * |Δ₁| ≤ (512 - 32 * κ) * β`:
    1. the `O(β)` quadratic-form gap on `staggeredTransverseMode L_c` is at least
       `(512 - 32 * κ) * β * L_c ^ 4 > 0`; and
    2. on the 1-mode quadratic expectation bed, the difference between the Schur upper-stiffness
       mean `oneModeQuadMean (32 * κ * β)` and bare shifted-Wilson mean
       `oneModeQuadMean (512 * (β - Δ₁))` is at least `(512 - 32 * κ) / (49152 * κ * β) = Θ(1 / β)`,
       showing that unseparated lattice-scale observables CANNOT have `o(1 / β)` bare-Wilson
       covariance remainder regardless of `Δ₁`. -/
theorem couplingTied_staggered_gap_and_oneMode_bed (L_c : ℕ) [NeZero L_c]
    {κ β Δ₁ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : κ < 16) (hβ : 0 < β)
    (hΔ₁ : 1024 * |Δ₁| ≤ (512 - 32 * κ) * β) :
    let B := staggeredTransverseMode L_c
    0 < (512 - 32 * κ) * β * (L_c : ℝ) ^ 4 ∧
      (512 - 32 * κ) * β * (L_c : ℝ) ^ 4 ≤
        β * (∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2) -
          β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) κ B ∧
      (512 - 32 * κ) / (49152 * κ * β) ≤
        oneModeQuadMean (32 * κ * β) - oneModeQuadMean (512 * (β - Δ₁)) := by
  intro B
  obtain ⟨hnorm, hplaq, _⟩ := staggeredTransverseMode_schur_lt_plaq_and_rect_zero L_c
  have hLc_pos : (0 : ℝ) < (L_c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L_c))
  have hgap_coeff : 0 < 512 - 32 * κ := by linarith
  have hpos_gap : 0 < (512 - 32 * κ) * β * (L_c : ℝ) ^ 4 := by positivity
  have hschur := (fineStapledSchurQuadForm_le_mul_normSq
    (Nf := boxFull4D (2 * L_c)) hκ_pos.le B).2
  have hschur_bd : β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) κ B ≤
      32 * κ * β * (L_c : ℝ) ^ 4 := by
    calc β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) κ B
        ≤ β * (κ * ∑ ℓ : Link4D (boxFull4D L_c), (B ℓ) ^ 2) :=
          mul_le_mul_of_nonneg_left hschur hβ.le
      _ = 32 * κ * β * (L_c : ℝ) ^ 4 := by rw [hnorm]; ring
  have hgap_le : (512 - 32 * κ) * β * (L_c : ℝ) ^ 4 ≤
      β * (∑ p : Plaquette4D (boxFull4D L_c), (linPlaqCurl B p) ^ 2) -
        β * fineStapledSchurQuadForm (Nf := boxFull4D (2 * L_c)) κ B := by
    rw [hplaq]
    linarith
  have habs_lt : |Δ₁| < (1 / 2 : ℝ) * β := by nlinarith
  have hΔ_bounds := abs_lt.mp habs_lt
  have hb_pos : 0 < β - Δ₁ := by linarith [hΔ_bounds.2]
  have hb_upper : β - Δ₁ ≤ (3 / 2 : ℝ) * β := by linarith [hΔ_bounds.1]
  have hΔ_le : Δ₁ ≤ |Δ₁| := le_abs_self Δ₁
  have hnum_lo : (1 / 2 : ℝ) * (512 - 32 * κ) * β ≤ 512 * (β - Δ₁) - 32 * κ * β := by nlinarith
  have hden1_pos : 0 < 32 * κ * β := by positivity
  have hden2_pos : 0 < 512 * (β - Δ₁) := by positivity
  have hdiff_eq : oneModeQuadMean (32 * κ * β) - oneModeQuadMean (512 * (β - Δ₁)) =
      (512 * (β - Δ₁) - 32 * κ * β) / (16384 * κ * β * (β - Δ₁)) := by
    unfold oneModeQuadMean
    field_simp [hden1_pos.ne', hden2_pos.ne']
    ring
  refine ⟨hpos_gap, hgap_le, ?_⟩
  rw [hdiff_eq]
  have hden_prod_pos : 0 < 16384 * κ * β * (β - Δ₁) := by positivity
  have hden_prod_le : 16384 * κ * β * (β - Δ₁) ≤ 24576 * κ * β ^ 2 := by
    have h1 : 0 ≤ 16384 * κ * β := by positivity
    nlinarith
  have hnum_nn : 0 ≤ (1 / 2 : ℝ) * (512 - 32 * κ) * β := by positivity
  have hstep1 : ((1 / 2 : ℝ) * (512 - 32 * κ) * β) / (24576 * κ * β ^ 2) ≤
      (512 * (β - Δ₁) - 32 * κ * β) / (16384 * κ * β * (β - Δ₁)) := by
    calc ((1 / 2 : ℝ) * (512 - 32 * κ) * β) / (24576 * κ * β ^ 2)
        ≤ ((1 / 2 : ℝ) * (512 - 32 * κ) * β) / (16384 * κ * β * (β - Δ₁)) :=
          div_le_div_of_nonneg_left hnum_nn hden_prod_pos hden_prod_le
      _ ≤ (512 * (β - Δ₁) - 32 * κ * β) / (16384 * κ * β * (β - Δ₁)) :=
          div_le_div_of_nonneg_right hnum_lo hden_prod_pos.le
  have hsimp_lhs : ((1 / 2 : ℝ) * (512 - 32 * κ) * β) / (24576 * κ * β ^ 2) =
      (512 - 32 * κ) / (49152 * κ * β) := by
    field_simp [hκ_pos.ne', hβ.ne']
    ring
  rwa [hsimp_lhs] at hstep1

end QuadraticSchurBeds

end

end Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
