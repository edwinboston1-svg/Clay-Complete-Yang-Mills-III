/-
  Simply Connected Continuum Yang-Mills Synthesis, Faithful-Carrier Rescaled Reconstruction,
  Unpacked Two-Loop Caswell-Jones Continuum Tuples, and Periodic Torus Twist Controls
  (`Aperanton.GroundedYangMillsSimplyConnected4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW SIMPLE CONNECTIVITY, DIMENSIONAL TRANSMUTATION, SYMANZIK ISOTROPY,
  AND GLUON SELF-INTERACTION UNITE INTO A RELATIVISTIC QUANTUM GAUGE WORLD WITH A POSITIVE MASS GAP
  =====================================================================================================

  Suppose we begin with no prior physics assumptions beyond geometry and probability. At each link of
  a finite four-dimensional hypercubic grid `T^4 = (Z / N_m Z)^4` of physical spacing `a_m > 0`, a
  random variable `U_e` takes values in a compact connected simple Lie group `G` (such as `SU(2)`,
  `SU(3)` of the strong nuclear force, `Sp(r)`, `Spin(n)`, `G_2`, `F_4`, `E_6`, `E_7`, or `E_8`).
  Around each elementary square plaquette `p`, the ordered product `U_p` measures discrete curvature,
  and the Wilson probability law weights configurations by `exp(beta_m * sum_p s(U_p))` with respect
  to normalized Haar volume on `G`.

  Constructing a relativistic continuum quantum gauge theory with a positive glueball mass gap from
  this purely finite-dimensional integral requires crossing four distinct mathematical walls in unison:

  1. TOPOLOGICAL SIMPLE CONNECTIVITY VS. PERIODIC TORUS CENTER FLUXES (`GSC1`):
     When `G` is **simply connected** (`[SimplyConnectedSpace G]`, equivalently `pi_1(G) = 1`), every
     closed loop in `G` can be contracted continuously to the identity element, and an injective
     unitary matrix representation `F : FaithfulGaugeCarrier G d` (including the reducible Dirac
     spinor `S_+ direct-sum S_-` on `Spin(4k)` where no single irreducible representation is injective)
     attains its global maximum `F.wilsonPlaq g = d` uniquely at `g = 1`. At strong bare coupling
     `0 <= beta <= dobrushinColdCeiling d`, Haar disorder contracts the reflection swap defect below
     `1 / 80` from box side `13728` onward (`ColdAt`). By contrast, on a periodic four-torus `(S^1)^4`
     carrying `2^3 = 8` spatial `SU2Twists` center-flux sectors (`3 * log 2 = log 8 > 1 / 80`), any
     center-blind quotient or deconfined ensemble in which two distinct twist sectors retain weight
     `>= 1 / 50` forces `1 / 80 < swapDefect4D` at every box size!

  2. DIMENSIONAL TRANSMUTATION AND WAVE-FUNCTION RENORMALIZATION (`GSC2` & `GSC3`):
     Although classical Yang-Mills equations contain zero length scales, quantum fluctuations at short
     distances screen anti-diamagnetically (`0 < oneLoopBetaSlope4D G L`): halving the grid spacing
     `a_m -> a_m / 2` requires increasing `beta_m` by `(11 * log 2 / (24 * pi^2)) * killingRatio L`
     plus the universal two-loop Caswell-Jones `51 / 121` double-logarithmic shift to hold the physical
     confinement cell `l_conf` fixed. Trading the dimensionless coupling `beta_cross` on `l_conf` for a
     physical energy scale generates `Lambda_YM > 0` (`dimensional transmutation`). Rescaling centered
     24-face hypercube plaquette observables by the deterministic canonical factor
       `Z_lat(m) = c_R^-1 * a_m^-4`
     eliminates variance denominators from every lattice Schwinger functional while preserving gauge
     invariance, shift covariance, reflection positivity, and identically zero 1-point vacuum expectation.

  3. ROTATIONAL SYMMETRY RESTORATION AND NON-GAUSSIAN FOUR-GLUON SCATTERING (`GSC3` & `GSC4`):
     On the hypercubic grid, exact `384`-element `SignedPerm4` symmetry leaves only dimension-6
     hypercubic harmonics at `O(a_m^2)` after canonical `a_m^-4` rescaling; as `a_m -> 0`, the single
     irrational-angle Pythagorean `(3/5, 4/5)` rotation defect vanishes (`hrot`), upgrading discrete
     hyperoctahedral invariance to full continuous `O(4)` Euclidean rotational symmetry (and Minkowski
     Poincare invariance after Osterwalder-Schrader analytic continuation). Simultaneously, non-abelian
     gluon self-interaction (`[g, g] = g`, `3 <= dim g`) produces a strictly positive short-distance
     connected four-point cumulant (`hUrsell4_lb`), ruling out free Gaussian and generalized free fields.
     The master welds of Section 4 take the lattice inputs `hcold` (a cold dyadic base box at every
     rung), `hdecay`, `hv_floor`, `hoffB`, `hrot`, and `hUrsell4_lb` as explicit hypotheses and produce
     `Nonempty (GroundedYangMills4D G L)` from them, alongside unpacked two-loop continuum tuples for
     both `L.carrier` and arbitrary faithful carriers `F : FaithfulGaugeCarrier G d`.
-/
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.GaugeInvCompositeOpRG4D
import Aperanton.EventuallyUnboundedColdSimplyConnected4D
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.ShortDistanceVarianceFloor4D
import Aperanton.RescaledPythagoreanRotLimit4D
import Aperanton.RescaledUrsell4LowerBound4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.GradedBridgeReduction4D
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.LayerReflInstances4D
import Aperanton.ContinuumUrsell4NonVanishing4D
import Aperanton.SuzukiEMTAndNonTrivial4D
import Aperanton.ColdBoxOptionEvaluation4D
import Aperanton.FaithfulRescaledCubeField4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

namespace Aperanton.GroundedYangMillsSimplyConnected4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CarrierSmallBallRate4D Aperanton.BalabanDefectDescent4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GaugeInvCompositeOpRG4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.LayerReflInstances4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh Aperanton.CubeMeshContraction4D
open Aperanton.ColdScheduleGap4D Aperanton.CubeFieldWindow4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSWightmanWeld4D Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D

noncomputable section

/-!
## Section 1 (`GSC1`): Simply Connected Topological & Lie-Algebraic Ground vs. Periodic Torus Twist Obstruction

Before assembling any continuum limit, we establish two hypothesis-free structural pillars:
1. On every simply connected compact connected simple Lie group `(G, L)` equipped with an injective
   gauge carrier `F : FaithfulGaugeCarrier G d` (covering all 16 cyclic-center simple families and
   all 4 `Spin(4k)` families via the Dirac carrier `S_+ ⊕ S_-`), every closed loop in `G` contracts
   to the constant loop at `1`, `killingRatio L > 0`, `oneLoopBetaSlope4D G L > 0`, the intrinsic
   Lie dimension satisfies `3 ≤ simpleLieDim L` (hence `9 / π^4 ≤ 3 * d_𝔤 / π^4`), `g = 1` is the
   unique global maximum of `F.wilsonPlaq`, and the strong-coupling Dobrushin class
   `[0, dobrushinColdCeiling d]` satisfies `ColdAt` at side `13728`.
2. Conversely, on a periodic four-torus carrying `8` spatial `SU(2)` center twists (`3 * log 2 = log 8 > 1 / 80`),
   retaining weight `≥ 1 / 50` in any two distinct twist sectors strictly violates `swapDefect4D ≤ 1 / 80`,
   whereas center-vortex disorder (`secPurity ≤ pbar < 1`) restores full torus coldness.
-/

section SimplyConnectedStructuralGround

/-- Strong-coupling Dobrushin Wilson class `[0, dobrushinColdCeiling d]` in `GradedBridgeReduction4D`. -/
def dobrushinCarrierClass (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (d : ℕ) : Set (SideTheory G) :=
  {T | ∃ β : ℝ, 0 ≤ β ∧ β ≤ dobrushinColdCeiling d ∧ T = wilsonTheory G hs β}

private lemma faithful_wilsonPlaq_eq_dim_iff_one
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq g = (d : ℝ) ↔ g = 1 := by
  constructor
  · intro hchar
    have hplaq : F.wilsonPlaq g = charPlaq G F.rep g := rfl
    rw [hplaq] at hchar
    have hdef := two_deficit_eq F.rep 1 g
    rw [inv_one, one_mul, hchar, sub_self, mul_zero] at hdef
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hdef.symm
    have hρ1 : F.rep.ρ g = 1 := by
      ext i j
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Complex.normSq_nonneg _).mp (houter i (Finset.mem_univ i))
      rw [← F.rep.ρ_one]
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j)))
    exact F.faithful (hρ1.trans F.rep.ρ_one.symm)
  · rintro rfl
    exact charPlaq_one_dim F.rep

/-- **GSC1a (`simplyConnected_lie_and_dobrushin_ground`):**
    Topological, ultraviolet, non-Gaussian, and strong-coupling structural ground for
    every simply connected compact simple Lie group `(G, L)` and faithful carrier `F`:
    1. Every closed loop `γ : Path (1 : G) 1` is homotopic to `Path.refl 1` (`π_1(G, 1) = 1`);
    2. `0 < killingRatio L` and `0 < oneLoopBetaSlope4D G L` (non-abelian asymptotic freedom);
    3. `3 ≤ simpleLieDim L` and `9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4` (`> 0`);
    4. `0 < shortDistanceSquareVertexRatio (lieDimOf G L)` (positive four-gluon square vertex ratio);
    5. `F.wilsonPlaq g = d ↔ g = 1` globally on `G`, and `ColdAt G (dobrushinCarrierClass ...) 13728`. -/
theorem simplyConnected_lie_and_dobrushin_ground
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < killingRatio L ∧
    0 < oneLoopBetaSlope4D G L ∧
    3 ≤ simpleLieDim L ∧
    9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 ∧
    0 < shortDistanceSquareVertexRatio (simpleLieDim L) ∧
    (∀ g : G, F.wilsonPlaq g = (d : ℝ) ↔ g = 1) ∧
    ColdAt G (dobrushinCarrierClass G (continuous_charPlaq G F.rep) d) 13728 := by
  have h3 : 3 ≤ simpleLieDim L := three_le_finrank_lieTangent L
  have h3R : (3 : ℝ) ≤ (simpleLieDim L : ℝ) := by exact_mod_cast h3
  have hcAF : 9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 := by
    have h9 : (9 : ℝ) ≤ 3 * (simpleLieDim L : ℝ) := by linarith
    exact div_le_div_of_nonneg_right h9 (by positivity)
  refine ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1),
    killingRatio_pos L,
    (oneLoopSlope_and_dyadicStep_pos G L).1,
    h3, hcAF,
    (squareVertexRatio_su2_su3_e8_and_universal_pos G L).2.2.2,
    fun g ↦ faithful_wilsonPlaq_eq_dim_iff_one F g,
    ?_⟩
  rintro T ⟨β, hβ0, hβ_hi, rfl⟩
  rw [theoryDefect_wilsonTheory G (continuous_charPlaq G F.rep) hβ0 13728]
  exact (faithfulCarrier_dobrushin_cold_window G F hβ0 hβ_hi).2 le_rfl

/-- **GSC1b (`periodic_su2Twists_log8_obstruction_vs_impure_recovery`):**
    1. `Fintype.card SU2Twists = 8`, `3 * Real.log 2 = Real.log 8`, and `(1 / 80 : ℝ) < Real.log 8`;
    2. `0 ≤ fluxEntropy ≤ Real.log 8` across all `0 ≤ β` and `M ≥ 1`;
    3. Retaining weight `≥ 1 / 50` in any two distinct spatial twist characters forces
       `1 / 80 < swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β M`;
    4. Conversely, impure nontrivial twist sectors (`secPurity ≤ pbar < 1`) with `WeightedCold`
       recover full torus coldness `swapDefect4D ≤ 1 / 80`. -/
theorem periodic_su2Twists_log8_obstruction_vs_impure_recovery
    {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) [NeZero M] :
    (Fintype.card SU2Twists = 8 ∧
      3 * Real.log 2 = Real.log 8 ∧
      (1 / 80 : ℝ) < Real.log 8) ∧
    (0 ≤ fluxEntropy (secH SU2Group su2FundRep β M su2Twist) ∧
      fluxEntropy (secH SU2Group su2FundRep β M su2Twist) ≤ Real.log 8) ∧
    (∀ ψ₁ ψ₂ : AddChar SU2Twists ℂ, ψ₁ ≠ ψ₂ →
      (1 / 50 : ℝ) ≤ Aperanton.SectorPurity.weight (secH SU2Group su2FundRep β M su2Twist) ψ₁ →
      (1 / 50 : ℝ) ≤ Aperanton.SectorPurity.weight (secH SU2Group su2FundRep β M su2Twist) ψ₂ →
      (1 / 80 : ℝ) < swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β M) ∧
    (∀ {ε pbar : ℝ},
      WeightedCold (secH SU2Group su2FundRep β M su2Twist)
        (secF SU2Group su2FundRep β M su2Twist) ε →
      pbar < 1 →
      (∀ ψ : AddChar SU2Twists ℂ, ψ ≠ 0 →
        secPurity (secH SU2Group su2FundRep β M su2Twist)
          (secF SU2Group su2FundRep β M su2Twist) ψ ≤ pbar) →
      ε / (1 - pbar) ≤ 1 →
      0 < (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε) →
      -Real.log ((1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) ≤ 1 / 80 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β M ≤ 1 / 80) := by
  have hlog8_eq : 3 * Real.log 2 = Real.log 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hlog8_gt : (1 / 80 : ℝ) < Real.log 8 := by
    have he8 : Real.exp (1 / 80 : ℝ) < 8 := by
      calc Real.exp (1 / 80 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        _ < 8 := by norm_num
    calc (1 / 80 : ℝ) = Real.log (Real.exp (1 / 80 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log 8 := Real.log_lt_log (Real.exp_pos _) he8
  refine ⟨⟨card_su2Twists, hlog8_eq, hlog8_gt⟩,
    su2_fluxEntropy_mem hβ M,
    fun ψ₁ ψ₂ hne hw1 hw2 ↦ ?_,
    fun {ε pbar} hW hp himp hθ hpos hbar ↦
      (swapDefect4D_le_of_weightedCold_of_impure SU2Group su2FundRep hβ M su2SignTwists
        hW hp himp hθ hpos).trans hbar⟩
  have h50_lt : (1 : ℝ) - 1 / 50 < Real.exp (-(1 / 80 : ℝ)) := by
    have h0 := Real.add_one_le_exp (-(1 / 80 : ℝ))
    linarith
  have hnot_cold := not_fullCold_of_two_weighted
    (fun ψ ↦ secH_nonneg SU2Group su2FundRep hβ M su2SignTwists ψ)
    (fun ψ ↦ secF_nonneg SU2Group su2FundRep hβ M su2SignTwists ψ)
    (fun ψ ↦ secF_le_sq SU2Group su2FundRep hβ M su2SignTwists ψ)
    (sum_secH_pos SU2Group su2FundRep β M su2SignTwists.hτ0)
    (sum_secF_pos SU2Group su2FundRep β M su2SignTwists.hτ0)
    hne hw1 hw2 h50_lt
  rw [fullCold_iff_swapDefect4D_le SU2Group su2FundRep hβ M su2SignTwists.hτ0 (1 / 80)] at hnot_cold
  exact not_le.mp hnot_cold

/-- **GSC1c (`wickGaussian_and_gff_excluded_control`):**
    Gaussian / Wick free fields cannot inhabit `GroundedYangMills4D G L` because non-abelian gluon
    self-interaction forces a non-vanishing connected four-point Ursell cumulant (`W-10`). -/
theorem wickGaussian_and_gff_excluded_control
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Y : GroundedYangMills4D G L)
    (hWick : ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 Y.schwinger T = 0) :
    False := by
  obtain ⟨T₀, hne⟩ := Y.hUrsell4_ne_zero
  exact hne (hWick T₀)

end SimplyConnectedStructuralGround

/-!
## Section 2 (`GSC2`): Faithful-Carrier Rescaled Cube Laws, Exact 1-Point Vanishing, & Continuum Extraction

For four-dimensional `Spin(4k)` (`k ≥ 2`), the center is the Klein four-group `ℤ_2 × ℤ_2`, so every
single irreducible representation has a non-trivial kernel; faithfulness requires a reducible direct
sum such as the Dirac spinor representation `S_+ ⊕ S_-` (`F : FaithfulGaugeCarrier G d`, without
`IsSubspaceIrreducible`). Here we extend the deterministically rescaled cube continuum bridge of
`RescaledScheduleGroundedBridge4D` from `CompactNonAbelianGaugeCarrier` to arbitrary
`F : FaithfulGaugeCarrier G d` (finite-rung lattice laws and subsequential continuum extraction).
-/

section FaithfulCarrierRescaledContinuumBridge

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

private lemma faithfulRescaledCubeField_congr {d : ℕ} {F : FaithfulGaugeCarrier G d}
    {Z β : ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {x : Site4D N} {U V : Link4D N → G}
    (h : plaqCubeCellField F.wilsonPlaq x U = plaqCubeCellField F.wilsonPlaq x V) :
    faithfulRescaledCubeField F Z β N x U = faithfulRescaledCubeField F Z β N x V := by
  unfold faithfulRescaledCubeField aff
  rw [h]

private lemma faithful_wilsonPlaq_conj {d : ℕ} (F : FaithfulGaugeCarrier G d) (g u : G) :
    F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u :=
  charPlaq_conj G F.rep g u

private lemma faithful_wilsonPlaq_inv {d : ℕ} (F : FaithfulGaugeCarrier G d) (u : G) :
    F.wilsonPlaq u⁻¹ = F.wilsonPlaq u :=
  charPlaq_inv G F.rep u

/-- **GSC2a (`faithful_cube_rescaled_laws_and_variance`):**
    For every `F : FaithfulGaugeCarrier G d`:
    1. `faithfulRescaledCubeField F Z β (cube4 M)` satisfies gauge invariance, torus shift covariance,
       radius-1 locality, continuity, cell reflection covariance, and 24-axis `ofPerm` invariance;
    2. Its 1-point `latticeSchwinger` vanishes identically on ALL `F_s : SchwartzMap (SpacetimeN 1) ℂ`;
    3. Its reflected variance `latVar` equals `Z ^ 2 * latVar ... (plaqCubeCellField F.wilsonPlaq) ...`. -/
theorem faithful_cube_rescaled_laws_and_variance
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ) (M : ℕ) [NeZero M]
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (∀ (x : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) x
          (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) (x + v) (shiftConfig v U) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    (∀ (x : Site4D (cube4 M)) (U V : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) 1 x e.1 → U e = V e) →
      faithfulRescaledCubeField F Z β (cube4 M) x U =
        faithfulRescaledCubeField F Z β (cube4 M) x V) ∧
    (∀ x : Site4D (cube4 M), Continuous (faithfulRescaledCubeField F Z β (cube4 M) x)) ∧
    (∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) (cellRefl0 x) U =
        faithfulRescaledCubeField F Z β (cube4 M) x (reflLinkConfig0 U)) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M)
          (actSite (ofPerm σ) (isoCompat M (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    (∀ F_s : SchwartzMap (SpacetimeN 1) ℂ,
      latticeSchwinger F.wilsonPlaq β (cube4 M) a
        (faithfulRescaledCubeField F Z β (cube4 M)) 1 F_s = 0) ∧
    latVar F.wilsonPlaq β (cube4 M) a (faithfulRescaledCubeField F Z β (cube4 M))
        R hR t₀ ht₀ f hf_bdd hf_pos =
      Z ^ 2 * latVar F.wilsonPlaq β (cube4 M) a (plaqCubeCellField F.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hconj := faithful_wilsonPlaq_conj F
  have hinv := faithful_wilsonPlaq_inv F
  have hcont_cube : ∀ x : Site4D (cube4 M), Continuous (plaqCubeCellField F.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_cube : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      plaqCubeCellField F.wilsonPlaq (x + v) (shiftConfig v U) = plaqCubeCellField F.wilsonPlaq x U :=
    fun x v U ↦ plaqCubeCellField_shift F.wilsonPlaq x v U
  have hcov_res : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) (x + v) (shiftConfig v U) =
        faithfulRescaledCubeField F Z β (cube4 M) x U :=
    cov_aff _ _ hcov_cube
  have hg_inv : ∀ (x : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField F.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        plaqCubeCellField F.wilsonPlaq x U := by
    intro x g U
    have hgt : (fun e : Link4D (cube4 M) ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        gaugeTransform4D g U := by
      funext e
      unfold gaugeTransform4D shiftSite4D
      have hsh_eq : e.1 + Pi.single e.2 1 = Function.update e.1 e.2 (e.1 e.2 + 1) := by
        ext ν
        by_cases hν : ν = e.2
        · subst hν; simp [Function.update_self]
        · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
      rw [hsh_eq]
    rw [hgt]
    exact plaqCubeCellField_gauge_inv_of_conj hconj x g U
  refine ⟨fun x g U ↦ faithfulRescaledCubeField_congr (hg_inv x g U),
    hcov_res,
    fun x U V h ↦ faithfulRescaledCubeField_congr (plaqCubeCellField_local F.wilsonPlaq x U V h),
    fun x ↦ cont_aff _ _ hcont_cube x,
    fun x U ↦ readsCell_aff _ _ (fun y W ↦
      plaqCubeCellField_cellRefl0 F.wilsonPlaq hconj hinv y W) x U,
    fun σ x U ↦ aff_ofPerm_invariant σ _ _ (plaqCubeCellField F.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_ofPerm σ F.wilsonPlaq hinv z W) x U,
    fun F_s ↦ ?_,
    latVar_aff hs β a Z _ hcont_cube hcov_cube R hR t₀ ht₀ f hf_bdd hf_pos⟩
  rw [latticeSchwinger_apply_siteCorr]
  have hcorr0 : ∀ x : SpacetimeN 1,
      siteCorr F.wilsonPlaq β (cube4 M) a (faithfulRescaledCubeField F Z β (cube4 M)) 1 x = 0 := by
    intro x
    let site0 : Site4D (cube4 M) := idxSite (cube4 M) (cellIdx a 1 x 0)
    have hmean0 : fieldMean F.wilsonPlaq β (cube4 M) (faithfulRescaledCubeField F Z β (cube4 M)) = 0 := by
      unfold faithfulRescaledCubeField
      rw [fieldMean_aff hs β _ _ hcont_cube, sub_self, mul_zero]
    unfold siteCorr siteCorrSites
    have hprod : (fun U : Link4D (cube4 M) → G ↦
        ∏ i : Fin 1, faithfulRescaledCubeField F Z β (cube4 M) (idxSite (cube4 M) (cellIdx a 1 x i)) U) =
        fun U ↦ faithfulRescaledCubeField F Z β (cube4 M) site0 U := by
      funext U; rw [Fin.prod_univ_one]
    rw [hprod]
    have hsh : ymExpect4D G F.wilsonPlaq β (cube4 M) (faithfulRescaledCubeField F Z β (cube4 M) site0) =
        fieldMean F.wilsonPlaq β (cube4 M) (faithfulRescaledCubeField F Z β (cube4 M)) := by
      unfold fieldMean
      have heq : faithfulRescaledCubeField F Z β (cube4 M) site0 =
          fun U ↦ faithfulRescaledCubeField F Z β (cube4 M) 0 (shiftConfig (-site0) U) := by
        funext U
        have h := hcov_res site0 (-site0) U
        rw [add_neg_cancel] at h
        exact h.symm
      rw [heq]
      exact Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) F.wilsonPlaq β (-site0) _
    rw [hsh, hmean0]
  simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]

/-- **GSC2b (`faithful_rescaled_limit_variance_floor`):**
    Transfers `∀ᶠ m in atTop, v₀ ≤ (Z_lat m)^2 * latVar_m` (`0 < v₀`) along any convergent subsequence
    `ν` on `F : FaithfulGaugeCarrier G d` to `S 1 f = 0` (`∀ f : OffDiagSchwartzSubmodule 1`) and
    `0 < (S 2 (reflPairOffDiag ...)).re - ‖S 1 (oneOffDiag ...)‖^2`. -/
theorem faithful_rescaled_limit_variance_floor
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField F.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger F.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (faithfulRescaledCubeField F (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k))))
        n F_s.1) atTop (𝓝 (S n F_s))) :
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0) ∧
      v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 ∧
      0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := by
  have hone_all : ∀ (m : ℕ) (F_s : SchwartzMap (SpacetimeN 1) ℂ),
      latticeSchwinger F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) 1 F_s = 0 :=
    fun m F_s ↦ (faithful_cube_rescaled_laws_and_variance F (Z_lat m) (β_lat m) (a_lat m) (N_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.1 F_s
  have hS1_all : ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 := fun f₁ ↦
    tendsto_nhds_unique (hconv 1 f₁) (tendsto_const_nhds.congr fun k ↦ (hone_all (ν k) f₁.1).symm)
  have hre_tendsto : Tendsto (fun k : ℕ ↦
      (latticeSchwinger F.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (faithfulRescaledCubeField F (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re)
      atTop (𝓝 (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) :=
    (Complex.continuous_re.tendsto _).comp (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))
  have hev_re : ∀ᶠ k : ℕ in atTop,
      v₀ ≤ (latticeSchwinger F.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (faithfulRescaledCubeField F (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) 2
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re := by
    filter_upwards [hν.tendsto_atTop.eventually hv_floor] with k hk
    have hvar_eq := (faithful_cube_rescaled_laws_and_variance F (Z_lat (ν k)) (β_lat (ν k))
      (a_lat (ν k)) (N_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2.2.2.2.2
    conv_lhs at hvar_eq => unfold latVar
    rw [hone_all (ν k) (oneOffDiag R hR f hf_bdd).1, norm_zero, zero_pow (by decide), sub_zero] at hvar_eq
    linarith
  have hS2_ge : v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re :=
    ge_of_tendsto hre_tendsto hev_re
  have hdiff_ge : v₀ ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := by
    rw [hS1_all (oneOffDiag R hR f hf_bdd), norm_zero, zero_pow (by decide), sub_zero]
    exact hS2_ge
  exact ⟨hS1_all, hdiff_ge, hv₀.trans_le hdiff_ge⟩

/-- **GSC2c (`faithful_rescaled_cube_continuum_laws_gap`):**
    Complete parallel `RS3a` subsequential continuum extraction for ANY `F : FaithfulGaugeCarrier G d`
    (including reducible `Spin(4k)` Dirac `S_+ ⊕ S_-`), delivering `OffDiagLimitLaws C₀ S`, `O(4)`
    invariance, `EuclideanFields`, reality, `S 1 f₁ = 0 * ∫ f₁`, `OSHasMassGap`, and
    `ursellCumulant4 S T₀ ≠ 0`. -/
theorem faithful_rescaled_cube_continuum_laws_gap
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_lat m) ^ 2 * latVar F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField F.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F_s.1)
        atTop (𝓝 0))
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat) Δ δ)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m) T₀‖) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F_s : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger F.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (faithfulRescaledCubeField F (Z_lat (ν j)) (β_lat (ν j)) (cube4 (N_lat (ν j)))) r F_s.1)
            atTop (𝓝 (S r F_s))) ∧
        (∃ hlaws : OffDiagLimitLaws C₀ S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ) ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F_s) = S n F_s) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        (∀ (r : ℕ) (F_s : OffDiagSchwartzSubmodule r),
          (∀ x : SpacetimeN r, (F_s.1 x).im = 0) → (S r F_s).im = 0) ∧
        (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
        ursellCumulant4 S T₀ ≠ 0 := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  have hρ : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m / 4) atTop atTop :=
    hIR.atTop_div_const (by norm_num)
  have hconj := faithful_wilsonPlaq_conj F
  have hinv := faithful_wilsonPlaq_inv F
  have hlaws_m := fun m ↦ faithful_cube_rescaled_laws_and_variance F (Z_lat m) (β_lat m) (a_lat m)
    (N_lat m) R hR t₀ ht₀ f hf_bdd hf_pos
  obtain ⟨ν, hν, S, hconv, hlaws⟩ := exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_pos
    ha_zero hIR β_lat (continuous_charPlaq G F.rep) hconj hinv
    (fun m ↦ faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (fun _ ↦ 1) hr
    (fun m y U V h ↦ (hlaws_m m).2.2.1 y U V h)
    (fun m y ↦ (hlaws_m m).2.2.2.1 y)
    (fun m y v U ↦ (hlaws_m m).2.1 y v U)
    (fun m y U ↦ (hlaws_m m).2.2.2.2.1 y U)
    (fun m ↦ (N_lat m : ℝ) * a_lat m / 4) hρ C₀ hC₀ hoffB
  let hS : OffDiagOSHyp S := hlaws.osHyp hC₀
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s :=
    continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat hconj hinv
      (fun m ↦ faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (fun m σ y U ↦ (hlaws_m m).2.2.2.2.2.1 σ y U)
      ν S hconv hS.l1 (fun n F_s ↦ (hrot n F_s).comp hν.tendsto_atTop)
  obtain ⟨hS1_all, _, hpv⟩ := faithful_rescaled_limit_variance_floor F N_lat a_lat β_lat Z_lat
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor hν S hconv
  have hEuc : EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 :=
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩
  have hreal : ∀ (r : ℕ) (F_s : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F_s.1 x).im = 0) → (S r F_s).im = 0 := fun r F_s hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ faithfulRescaledCubeField F (Z_lat m) (β_lat m) (cube4 (N_lat m))) ν S hconv r F_s hF
  have hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ :=
    offDiag_hasMassGap_of_meshContraction (hlaws.osHyp hC₀)
      (Sk := fun k ↦ faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat (ν k))
      (fun n F_s ↦ hconv n F_s) hΔ hδ (hgapV.comp hν)
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  refine ⟨ν, hν, S, hconv, ⟨hlaws, hgap⟩, ho4, hEuc, hreal, fun f₁ ↦ ?_, hUrs⟩
  rw [hS1_all f₁, zero_mul]

end FaithfulCarrierRescaledContinuumBridge

/-!
## Section 3 (`GSC3`): Faithful Two-Loop Schedule & Unpacked Continuum Tuples for Multi-Channel Synthesis

When `Nonempty (GroundedYangMills4D G L)` is formed directly, existential packing hides the concrete
Bolzano-Weierstrass subsequence `ν : ℕ → ℕ` along which lattice Schwinger distributions converge.
Downstream multi-channel Wightman, stress-energy Ward, and Wilson short-distance synthesis
(`MultiChannelWightmanAndEMT4D.nonempty_clayComplete_of_groundedOffDiag` and
`nonempty_clayCompleteFaithful_of_groundedOffDiag`) require the **unpacked re-indexed continuum tuple**
`(N'_lat, a'_lat, β'_lat, φ_res, S, hlaws, ...)` together with its Caswell-Jones two-loop asymptotic
limit (`Λ_YM > 0`) and exact 1-point vanishing (`vac1 = 0`). Here we construct both the `L.carrier`
unpacked tuple and the `FaithfulGaugeCarrier` unpacked tuple (`β_lat m / F.c_R`).
-/

section UnpackedTwoLoopContinuumTuples

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Representation-normalized one-loop bare coupling slope `(11 / (24 π^2)) * F.c_R > 0` for any
    `F : FaithfulGaugeCarrier G d`. -/
def faithfulOneLoopSlope {d : ℕ} (F : FaithfulGaugeCarrier G d) : ℝ :=
  (11 / (24 * Real.pi ^ 2)) * F.c_R

/-- Physical dimensional-transmutation scale `Λ_YM = (M₀ / ℓ_conf) * exp(-β_cross / c₁_F) > 0`
    for `F : FaithfulGaugeCarrier G d`. -/
def faithfulTransmutedLambdaYM {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross : ℝ) : ℝ :=
  ((M₀ : ℝ) / ℓ_conf) * Real.exp (-(β_cross / faithfulOneLoopSlope F))

/-- Caswell-Jones two-loop bare coupling schedule on `F : FaithfulGaugeCarrier G d`. -/
def faithfulTwoLoopBetaSchedule {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) : ℝ :=
  let c₁ := faithfulOneLoopSlope F
  β_cross + (m : ℝ) * (c₁ * Real.log 2) +
    c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m

/-- **GSC3a (`faithfulTwoLoopBetaSchedule_subseq_asymptotics`):**
    For any `F : FaithfulGaugeCarrier G d`, `faithfulTransmutedLambdaYM F ℓ_conf M₀ β_cross > 0`,
    `0 < faithfulTwoLoopBetaSchedule F β_cross δβ m`, `faithfulTwoLoopBetaSchedule → +∞`, and along
    EVERY strictly increasing subsequence `ν : ℕ → ℕ`, the Killing-normalized inverse coupling
    `β_sub k / F.c_R` obeys the universal Caswell-Jones `51 / 121` two-loop asymptotic law and
    one-loop logarithmic slope `11 / (24 π^2)`. -/
theorem faithfulTwoLoopBetaSchedule_subseq_asymptotics
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {ν : ℕ → ℕ} (hν : StrictMono ν) :
    let Λ := faithfulTransmutedLambdaYM F ℓ_conf M₀ β_cross
    let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
    let β_sub := fun k : ℕ ↦ faithfulTwoLoopBetaSchedule F β_cross δβ (ν k)
    0 < Λ ∧
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F β_cross δβ m) ∧
    Tendsto (faithfulTwoLoopBetaSchedule F β_cross δβ) atTop atTop ∧
    Tendsto
      (fun k : ℕ ↦
        β_sub k / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * a_sub k)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * a_sub k))))
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ (β_sub k / F.c_R) / Real.log (1 / a_sub k))
      atTop (𝓝 (11 / (24 * Real.pi ^ 2))) := by
  intro Λ a_sub β_sub
  set c₁ := faithfulOneLoopSlope F
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hcR_ne : F.c_R ≠ 0 := hcR.ne'
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hΛ_pos : 0 < Λ := by unfold Λ faithfulTransmutedLambdaYM; positivity
  have harg_ge2 : ∀ m : ℕ, 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := fun m ↦ by
    have hdiv : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
    linarith
  have hlog_pos : ∀ m : ℕ, 0 < Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
    fun m ↦ Real.log_pos (lt_of_lt_of_le one_lt_two (harg_ge2 m))
  have hβ_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F β_cross δβ m := fun m ↦ by
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) (hlog_pos m)
    linarith [hδ_lo m]
  have hlin_top : Tendsto (fun m : ℕ ↦ c₁ + (m : ℝ) * (c₁ * Real.log 2)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Tendsto.atTop_mul_const (mul_pos hc₁ hlog2) tendsto_natCast_atTop_atTop)
  have hβ_top : Tendsto (faithfulTwoLoopBetaSchedule F β_cross δβ) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) hlin_top
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have h2_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      (mul_pos (mul_pos hc₁ (by norm_num)) (hlog_pos m)).le
    linarith [hδ_lo m]
  have hlog_id : ∀ m : ℕ,
      Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) =
        β_cross / c₁ + (m : ℝ) * Real.log 2 := fun m ↦ by
    have hprod_eq : 1 / (Λ * twoLoopSpacing ℓ_conf M₀ m) =
        Real.exp (β_cross / c₁) * (2 : ℝ) ^ m := by
      dsimp [Λ, c₁]
      unfold faithfulTransmutedLambdaYM twoLoopSpacing dyadicConfBase
      push_cast
      have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
      have hM_ne : (M₀ : ℝ) ≠ 0 := hM₀R.ne'
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hexp_ne : Real.exp (-(β_cross / faithfulOneLoopSlope F)) ≠ 0 := (Real.exp_pos _).ne'
      rw [Real.exp_neg]
      field_simp [hℓ_ne, hM_ne, h2m_ne, hexp_ne, (Real.exp_pos (β_cross / faithfulOneLoopSlope F)).ne']
    rw [hprod_eq, Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow]
  have h2loop_exact : ∀ k : ℕ,
      β_sub k / F.c_R -
        (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * a_sub k)) -
        (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
          Real.log (Real.log (1 / (Λ * a_sub k))) = δβ (ν k) / F.c_R := fun k ↦ by
    dsimp only [β_sub, a_sub]
    rw [hlog_id (ν k)]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hc₁_div : c₁ / F.c_R = 11 / (24 * Real.pi ^ 2) := by
      dsimp [c₁, faithfulOneLoopSlope]
      exact mul_div_cancel_right₀ _ hcR_ne
    have hmul : c₁ * (β_cross / c₁ + (ν k : ℝ) * Real.log 2) =
        β_cross + (ν k : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ β_cross hc₁_ne, mul_left_comm]
    calc (β_cross + (ν k : ℝ) * (c₁ * Real.log 2) +
          c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (ν k : ℝ) * Real.log 2) + δβ (ν k)) / F.c_R -
        (11 / (24 * Real.pi ^ 2)) * (β_cross / c₁ + (ν k : ℝ) * Real.log 2) -
        (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
          Real.log (β_cross / c₁ + (ν k : ℝ) * Real.log 2)
      = (c₁ * (β_cross / c₁ + (ν k : ℝ) * Real.log 2) +
          c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (ν k : ℝ) * Real.log 2) + δβ (ν k)) / F.c_R -
        (c₁ / F.c_R) * (β_cross / c₁ + (ν k : ℝ) * Real.log 2) -
        (c₁ / F.c_R) * (51 / 121 : ℝ) *
          Real.log (β_cross / c₁ + (ν k : ℝ) * Real.log 2) := by rw [hmul, hc₁_div]
      _ = δβ (ν k) / F.c_R := by field_simp [hcR_ne]; ring
  have h_asymp : Tendsto
      (fun k : ℕ ↦
        β_sub k / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * a_sub k)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * a_sub k))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ δβ (ν k) / F.c_R) atTop (𝓝 (0 / F.c_R)) :=
      (hδ_zero.comp hν.tendsto_atTop).div_const F.c_R
    rw [zero_div] at h0
    exact h0.congr fun k ↦ (h2loop_exact k).symm
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have ha_sub_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ ha_props.1 (ν k)
  have ha_sub_zero : Tendsto a_sub atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  -- One-loop slope follows directly via `tendsto_div_log_of_sub_log_log_tendsto_zero` logic:
  have hinv_a_top : Tendsto (fun k : ℕ ↦ 1 / a_sub k) atTop atTop := by
    have hgt : Tendsto a_sub atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_sub_zero, Eventually.of_forall ha_sub_pos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hgt).congr fun k ↦ (one_div _).symm
  have hlog_a_top : Tendsto (fun k : ℕ ↦ Real.log (1 / a_sub k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_a_top
  have hL_eq : ∀ k : ℕ,
      Real.log (1 / (Λ * a_sub k)) = -Real.log Λ + Real.log (1 / a_sub k) := fun k ↦ by
    rw [one_div, mul_inv, Real.log_mul (inv_pos.mpr hΛ_pos).ne' (inv_pos.mpr (ha_sub_pos k)).ne',
      Real.log_inv, one_div]
  have hL_top : Tendsto (fun k : ℕ ↦ Real.log (1 / (Λ * a_sub k))) atTop atTop :=
    (tendsto_const_nhds (x := -Real.log Λ).add_atTop hlog_a_top).congr fun k ↦ (hL_eq k).symm
  have hratio_L : Tendsto
      (fun k : ℕ ↦ Real.log (1 / (Λ * a_sub k)) / Real.log (1 / a_sub k))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (-Real.log Λ) * (Real.log (1 / a_sub k))⁻¹ + 1)
        atTop (𝓝 ((-Real.log Λ) * 0 + 1)) :=
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_a_top)).add tendsto_const_nhds
    rw [mul_zero, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hlog_a_top.eventually_gt_atTop 0] with k hk
    rw [hL_eq k, add_div, div_self hk.ne']
    ring
  have hll_div : Tendsto
      (fun k : ℕ ↦ Real.log (Real.log (1 / (Λ * a_sub k))) / Real.log (1 / a_sub k))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hprod := (h1.comp hL_top).mul hratio_L
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 0, hlog_a_top.eventually_gt_atTop 0] with k hLk hLak
    dsimp only [Function.comp_def] at hprod ⊢
    field_simp [hLk.ne', hLak.ne']
  have hrem_div : Tendsto
      (fun k : ℕ ↦ (δβ (ν k) / F.c_R) / Real.log (1 / a_sub k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (δβ (ν k) / F.c_R) * (Real.log (1 / a_sub k))⁻¹)
        atTop (𝓝 (0 * 0)) := by
      have hd0 : Tendsto (fun k : ℕ ↦ δβ (ν k) / F.c_R) atTop (𝓝 0) := by
        simpa using (hδ_zero.comp hν.tendsto_atTop).div_const F.c_R
      exact hd0.mul (tendsto_inv_atTop_zero.comp hlog_a_top)
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ (div_eq_mul_inv _ _).symm
  have hslope : Tendsto (fun k : ℕ ↦ (β_sub k / F.c_R) / Real.log (1 / a_sub k))
      atTop (𝓝 (11 / (24 * Real.pi ^ 2))) := by
    set s₀ : ℝ := 11 / (24 * Real.pi ^ 2)
    have hcomb := (hrem_div.add (hratio_L.const_mul s₀)).add (hll_div.const_mul (s₀ * (51 / 121 : ℝ)))
    rw [mul_one, zero_add, mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hlog_a_top.eventually_gt_atTop 0] with k hLak
    have h2k := h2loop_exact k
    have hsub_eq : β_sub k / F.c_R = δβ (ν k) / F.c_R + s₀ * Real.log (1 / (Λ * a_sub k)) +
        (s₀ * (51 / 121 : ℝ)) * Real.log (Real.log (1 / (Λ * a_sub k))) := by
      dsimp [s₀] at *; linarith
    rw [hsub_eq]
    field_simp [hLak.ne']
  exact ⟨hΛ_pos, hβ_pos, hβ_top, h_asymp, hslope⟩

/-- **GSC3b (`canonical_twoLoop_unpacked_continuum_tuple`):**
    Extracts along the convergent subsequence `k ↦ ν k` of `twoLoopSpacing ℓ_conf M₀`,
    `twoLoopBetaSchedule G L β_cross δβ`, `twoLoopTorusSide M₀ K`, and
    `canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)` the **unpacked continuum tuple**
    matching every schedule, Schwinger, `OffDiagLimitLaws`, `OSHasMassGap`, `O(4)`, `EuclideanFields`,
    `ursellCumulant4 ≠ 0`, `vac1 = 0`, and Caswell-Jones two-loop asymptotic binder of
    `MultiChannelWightmanAndEMT4D.nonempty_clayComplete_of_groundedOffDiag` and
    `nonempty_clayCompleteFaithful_of_groundedOffDiag`. -/
theorem canonical_twoLoop_unpacked_continuum_tuple
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0))
    (hK_top : Tendsto K atTop atTop)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖) :
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    ∃ (ν : ℕ → ℕ), StrictMono ν ∧
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
      let β'_lat := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
      ∃ (hN'_pos : ∀ k : ℕ, 0 < N'_lat k),
        let φ_res : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
          fun k ↦
            haveI : NeZero (N'_lat k) := ⟨(hN'_pos k).ne'⟩
            rescaledCubeField L.carrier (Z'_lat k) (β'_lat k) (cube4 (N'_lat k))
        (∀ k : ℕ, 0 < a'_lat k) ∧
        Tendsto a'_lat atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop ∧
        (∀ k : ℕ, 0 < β'_lat k) ∧
        Tendsto β'_lat atTop atTop ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
          (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_res k x U) ∧
        (∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
          φ_res k (x + v) (shiftConfig v U) = φ_res k x U) ∧
        Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a'_lat k) atTop (𝓝 0) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))) (U V : Link4D (cube4 (N'_lat k)) → G),
          (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
          φ_res k x U = φ_res k x V) ∧
        (∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ_res k x)) ∧
        Tendsto
          (fun k : ℕ ↦
            β'_lat k -
              oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a'_lat k)) -
              oneLoopBetaSlope4D G L *
                (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
                  (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
                Real.log (Real.log (1 / (Λ_YM * a'_lat k))))
          atTop (𝓝 0) ∧
        Tendsto (fun k : ℕ ↦ β'_lat k / Real.log (1 / a'_lat k))
          atTop (𝓝 (oneLoopBetaSlope4D G L)) ∧
        ∃ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀ S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              haveI : NeZero (N'_lat k) := ⟨(hN'_pos k).ne'⟩
              latticeSchwinger L.carrier.wilsonPlaq (β'_lat k)
                (cube4 (N'_lat k)) (a'_lat k) (φ_res k) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) := by
  intro Λ_YM
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hN_pos : ∀ m : ℕ, 0 < twoLoopTorusSide M₀ K m := twoLoopTorusSide_pos hM₀ K
  have hN_even : ∀ m : ℕ, Even (twoLoopTorusSide M₀ K m) := twoLoopTorusSide_even M₀ K
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ ℓ_conf :=
    fun m ↦ (ha_props.2.1 m).le
  have hmesh_q : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = twoLoopSpacing ℓ_conf M₀ m * (q : ℝ) :=
    fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩
  have hmesh : MeshContraction
      (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
        (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)))
      (Real.log (20 / 17) / ℓ_conf) ℓ_conf :=
    rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
      (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
      (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
      hcold hside hmesh_q hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf :=
    div_pos (Real.log_pos (by norm_num)) hℓ
  obtain ⟨ν, hν, S, hconv, hlaws, ho4, hEuc, hreal, _hS, hgap_S⟩ :=
    carrier_rescaled_cube_laws_gap_ball_mesh L.carrier
      (twoLoopTorusSide M₀ K) hN_even
      (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
      (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
      hΔ_pos hℓ hmesh
  have hgap_canon : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) := by
    convert hgap_S
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hUrsell4_lb
  have hUrs : ursellCumulant4 S T₀ ≠ 0 :=
    (ursellCumulant4_limit_nonzero_of_cauchy
      (fun k ↦ rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
        (twoLoopBetaSchedule G L β_cross δβ)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) (ν k))
      S T₀ hconv hδ4 hUrs_ev).2.2
  have h2loop := twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν
  have hN'_pos : ∀ k : ℕ, 0 < twoLoopTorusSide M₀ K (ν k) := fun k ↦ hN_pos (ν k)
  have hlaws_sub := fun k ↦ carrier_cube_rescaled_laws_and_variance L.carrier
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
    (twoLoopBetaSchedule G L β_cross δβ (ν k))
    (twoLoopSpacing ℓ_conf M₀ (ν k)) (twoLoopTorusSide M₀ K (ν k))
    R hR t₀ ht₀ f hf_bdd hf_pos
  have hS1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := fun f₁ ↦ by
    have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv 1 f₁)
      (tendsto_const_nhds.congr fun k ↦
        (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) (twoLoopTorusSide M₀ K (ν k)) f₁.1).symm)
    rw [h0, zero_mul]
  refine ⟨hΛ_pos, ν, hν, hN'_pos,
    fun k ↦ ha_props.1 (ν k),
    ha_props.2.2.2.comp hν.tendsto_atTop,
    hIR.comp hν.tendsto_atTop,
    fun k ↦ hβ_props.2.1 (ν k),
    hβ_props.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_sub k).1,
    fun k ↦ (hlaws_sub k).2.1,
    by simpa [Function.comp_def] using ha_props.2.2.2.comp hν.tendsto_atTop,
    fun k ↦ (hlaws_sub k).2.2.1,
    fun k ↦ (hlaws_sub k).2.2.2.1,
    h2loop.1, h2loop.2,
    S, hlaws, hconv, ho4, hreal, hEuc, hgap_canon, hS1_zero, ⟨T₀, hUrs⟩⟩

end UnpackedTwoLoopContinuumTuples

/-!
## Section 4 (`GSC4`): Master Simply Connected & `pi1Order = 1` `GroundedYangMills4D` Synthesis Welds

Finally, we weld `TwoLoopRescaledSchedule4D` (`twoLoopSchedule_meshContraction_of_cold_base`,
`transmutedLambdaYM_pos`, `twoLoopBetaSchedule_pos_and_tendsto_atTop`) directly into
`RescaledScheduleGroundedBridge4D.groundedYangMills4D_of_canonicalSchedule` at
`c_R := killingRatio L > 0`, establishing `Nonempty (GroundedYangMills4D G L)` both under
topological `[SimplyConnectedSpace G]` and under Cartan quotient order `L.quotientDatum.pi1Order = 1`.
-/

section MasterSimplyConnectedSynthesis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **GSC4a (`groundedYangMills4D_of_simplyConnected_canonical_walls`):**
    Synthesis for `[SimplyConnectedSpace G]` and `(L : IsCompactConnectedSimpleLieGroup G)`: from the
    explicit hypotheses `hcold` (cold dyadic base box at every rung), `hdecay`, `hK_top`, `hv_floor`,
    `hoffB`, `hrot` and `hUrsell4_lb` on the two-loop schedule with `Z_lat = canonicalCubeScale`, it
    returns loop contractibility, `Λ_YM > 0`, `9 / π^4 ≤ 3 * simpleLieDim L / π^4`, and
    `Nonempty (GroundedYangMills4D G L)`. -/
theorem groundedYangMills4D_of_simplyConnected_canonical_walls
    [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 ∧
    Nonempty (GroundedYangMills4D G L) := by
  have h3 : 3 ≤ simpleLieDim L := three_le_finrank_lieTangent L
  have h3R : (3 : ℝ) ≤ (simpleLieDim L : ℝ) := by exact_mod_cast h3
  have hcAF : 9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ ℓ_conf :=
    fun m ↦ (ha_props.2.1 m).le
  have hmesh_q : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = twoLoopSpacing ℓ_conf M₀ m * (q : ℝ) :=
    fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold hside hmesh_q hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf :=
    div_pos (Real.log_pos (by norm_num)) hℓ
  have hnonempty := (groundedYangMills4D_of_canonicalSchedule (L := L)
    (killingRatio_pos L)
    (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1 hβ_props.2.2
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrsell4_lb).2
  exact ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1),
    transmutedLambdaYM_pos G L hℓ hM₀ β_cross, hcAF, hnonempty⟩

/-- **GSC4b (`groundedYangMills4D_of_pi1Order_one_canonical_walls`):**
    Cartan-quotient `L.quotientDatum.pi1Order = 1` companion: from the same explicit hypotheses as
    `GSC4a`, returns `L.quotientDatum.pi1Order = 1 ∧ Nonempty (GroundedYangMills4D G L)`. -/
theorem groundedYangMills4D_of_pi1Order_one_canonical_walls
    (L : IsCompactConnectedSimpleLieGroup G)
    (hpi1 : L.quotientDatum.pi1Order = 1)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hv_floor : ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0))
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖) :
    L.quotientDatum.pi1Order = 1 ∧ Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ ℓ_conf :=
    fun m ↦ (ha_props.2.1 m).le
  have hmesh_q : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = twoLoopSpacing ℓ_conf M₀ m * (q : ℝ) :=
    fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold hside hmesh_q hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf :=
    div_pos (Real.log_pos (by norm_num)) hℓ
  exact ⟨hpi1, (groundedYangMills4D_of_canonicalSchedule (L := L)
    (killingRatio_pos L)
    (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR
    (twoLoopBetaSchedule G L β_cross δβ) hβ_props.2.1 hβ_props.2.2
    R hR t₀ ht₀ f hf_bdd hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrsell4_lb).2⟩

end MasterSimplyConnectedSynthesis

/-!
## Section 5 (`GSC5`): Direct End-to-End Composition of Layer-1 Coldness & Layer-2 Microscopic Wall Theorems

Finally, we compose the landed Layer-1 coldness bridge (`EventuallyUnboundedColdSimplyConnected4D`) and
all four Layer-2 wall modules (`RescaledOffDiagShellBound4D`, `ShortDistanceVarianceFloor4D`,
`RescaledPythagoreanRotLimit4D`, and `RescaledUrsell4LowerBound4D`) directly into `GSC4a`:
1. `eventuallyUnboundedCold_simple_and_faithful_mesh_bridge` connects `EventuallyUnboundedCold` across
   both `L.carrier` and arbitrary `F : FaithfulGaugeCarrier G d` to `MeshContraction` at rate
   `Real.log (20 / 17) / ℓ_conf`;
2. `groundedYangMills4D_of_simplyConnected_microscopic_ope_bounds` derives `hoffB` (`2 * C₀`),
   `hv_floor` (on `shortDistanceRefBump4D ℓ_conf hℓ` via `twoPointAFModel G L`), `hrot` (from `2 ≤ k`
   `O(a_m^2 (1 + |log a_m|)^{p_k})` kernel bounds), and `hUrsell4_lb` (on
   `confPlanarSquareQuadruple4D ℓ_conf hℓ` via planar-square `ymFreeUrsell4` positivity), returning the
   universal short-distance constant `c_AF_ym G L ≥ 9 / π^4 > 0`, its `r → 0⁺` asymptotic-freedom limit,
   `transmutedLambdaYM G L ℓ_conf M₀ β_cross > 0`, and `Nonempty (GroundedYangMills4D G L)`.
-/

section EndToEndMicroscopicWallSynthesis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **GSC5a (`eventuallyUnboundedCold_simple_mesh_bridge`):**
    Direct bridge from `EventuallyUnboundedColdSimplyConnected4D.EventuallyUnboundedCold` on
    `swapDefect4D G L.carrier.wilsonPlaq` to an explicit continuum schedule carrying `MeshContraction`
    at physical rate `Real.log (20 / 17) / ℓ_conf`. -/
theorem eventuallyUnboundedCold_simple_mesh_bridge
    (L : IsCompactConnectedSimpleLieGroup G)
    (hevc : Aperanton.EventuallyUnboundedColdSimplyConnected4D.EventuallyUnboundedCold
      (swapDefect4D G L.carrier.wilsonPlaq))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (Z_lat : ℕ → ℝ) :
    ∃ (N_lat : ℕ → ℕ) (hN_pos : ∀ m, 0 < N_lat m) (a_lat β_lat : ℕ → ℝ),
      letI : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
      (∀ m : ℕ, Even (N_lat m)) ∧
      (∀ m : ℕ, 0 < a_lat m) ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, (m : ℝ) + 1 ≤ β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat)
        (Real.log (20 / 17) / ℓ_conf) ℓ_conf :=
  Aperanton.EventuallyUnboundedColdSimplyConnected4D.eventuallyUnboundedCold_exists_simple_rescaled_meshContraction
    L hevc hℓ Z_lat

/-- **GSC5b (`groundedYangMills4D_of_simplyConnected_microscopic_ope_bounds`):**
    End-to-end Layer-2 synthesis composing `RescaledOffDiagShellBound4D` (`ROB4e`),
    `ShortDistanceVarianceFloor4D` (`SDV3c` + `SDV3f`), `RescaledPythagoreanRotLimit4D`, and
    `RescaledUrsell4LowerBound4D` into `groundedYangMills4D_of_simplyConnected_canonical_walls`. -/
theorem groundedYangMills4D_of_simplyConnected_microscopic_ope_bounds
    [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hsplit : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₀ K m)),
          (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (twoLoopTorusSide M₀ K m)),
            SiteNear4D (cube4 (twoLoopTorusSide M₀ K m)) 1 (σ i) z →
            ¬ SiteNear4D (cube4 (twoLoopTorusSide M₀ K m)) 1 (σ j) z) →
          (∀ i j : Fin k, i ≠ j →
            δ / 3 ≤ twoLoopSpacing ℓ_conf M₀ m *
              (Aperanton.RescaledOffDiagShellBound4D.torusInfDist
                (twoLoopTorusSide M₀ K m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (fun U ↦ ∏ i : Fin k,
                centred L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField L.carrier.wilsonPlaq) (σ i) U)| ≤
            (killingRatio L) ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (twoLoopSpacing ℓ_conf M₀ m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) +
              C_span * Real.exp
                (-(Aperanton.PerturbativeUVDriftCone4D.kappaBanachUV * δ / twoLoopSpacing ℓ_conf M₀ m)))
    (hope_2pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      let B := Aperanton.ShortDistanceVarianceFloor4D.shortDistanceRefBump4D ℓ_conf hℓ
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x -
        Aperanton.ShortDistanceVarianceFloor4D.twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤
        (1 / 2 : ℝ) * Aperanton.ShortDistanceVarianceFloor4D.twoPointAFModel G L
          (euclidNorm4 (x 0 - x 1)))
    (happrox_rot : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y - K_iso m y| ≤
            C_k * (twoLoopSpacing ℓ_conf M₀ m) ^ 2 *
              (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ p_k)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (hope_4pt : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4,
          (Aperanton.RescaledUrsell4LowerBound4D.confPlanarSquareQuadruple4D ℓ_conf hℓ).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (Aperanton.PerturbativeUVDriftCone4D.lieDimOf G L)
            (squareConfig4D (ℓ_conf / 20)) *
            (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (Aperanton.PerturbativeUVDriftCone4D.lieDimOf G L)
              (squareConfig4D (ℓ_conf / 20)) *
              (g_eff m) ^ 4)) :
    0 < Aperanton.ShortDistanceVarianceFloor4D.c_AF_ym G L ∧
    9 / Real.pi ^ 4 ≤ Aperanton.ShortDistanceVarianceFloor4D.c_AF_ym G L ∧
    Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 *
        Aperanton.ShortDistanceVarianceFloor4D.twoPointAFModel G L r)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Aperanton.ShortDistanceVarianceFloor4D.c_AF_ym G L)) ∧
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    Nonempty (GroundedYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have haf := Aperanton.ShortDistanceVarianceFloor4D.twoPointAFModel_cont_pos_and_af_limit G L
  have hoffB :=
    Aperanton.RescaledOffDiagShellBound4D.rescaled_hoffB_twoLoopSchedule_of_simplyConnected
      L hℓ hC₀ hK_top (twoLoopBetaSchedule G L β_cross δβ) hsplit
  let B := Aperanton.ShortDistanceVarianceFloor4D.shortDistanceRefBump4D ℓ_conf hℓ
  obtain ⟨v₀, hv₀, hv_floor⟩ :=
    Aperanton.ShortDistanceVarianceFloor4D.hv_floor_shortDistanceRefBump4D_of_twoPointAFModel
      L (twoLoopTorusSide M₀ K) hℓ (killingRatio L) (twoLoopSpacing ℓ_conf M₀)
      (twoLoopBetaSchedule G L β_cross δβ) hope_2pt
  have hrot :=
    Aperanton.RescaledPythagoreanRotLimit4D.rescaled_hrot_of_ge2_o4Kernel_log_bound
      L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
      ha_props.1 ha_props.2.2.2 hIR (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) happrox_rot
  let T₀ := Aperanton.RescaledUrsell4LowerBound4D.confPlanarSquareQuadruple4D ℓ_conf hℓ
  have hu4 :=
    Aperanton.RescaledUrsell4LowerBound4D.rescaled_hUrsell4_lb_of_conf_planar_ope
      L (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
      (twoLoopBetaSchedule G L β_cross δβ)
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      hℓ hg_floor g_eff hope_4pt
  have hmain := groundedYangMills4D_of_simplyConnected_canonical_walls
    L hℓ hβc hδ_lo K hK_top hcold hdecay
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor
    (2 * C₀) (by linarith) hoffB hrot T₀ hu4.1 hu4.2.1
  exact ⟨haf.2.2.1, haf.2.1, haf.2.2.2.2.2, hmain.2.1, hmain.2.2.2⟩

end EndToEndMicroscopicWallSynthesis

end

end Aperanton.GroundedYangMillsSimplyConnected4D

#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.simplyConnected_lie_and_dobrushin_ground
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.periodic_su2Twists_log8_obstruction_vs_impure_recovery
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.wickGaussian_and_gff_excluded_control
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.faithful_cube_rescaled_laws_and_variance
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.faithful_rescaled_limit_variance_floor
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.faithful_rescaled_cube_continuum_laws_gap
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule_subseq_asymptotics
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.canonical_twoLoop_unpacked_continuum_tuple
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.groundedYangMills4D_of_simplyConnected_canonical_walls
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.groundedYangMills4D_of_pi1Order_one_canonical_walls
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.eventuallyUnboundedCold_simple_mesh_bridge
#print axioms Aperanton.GroundedYangMillsSimplyConnected4D.groundedYangMills4D_of_simplyConnected_microscopic_ope_bounds

