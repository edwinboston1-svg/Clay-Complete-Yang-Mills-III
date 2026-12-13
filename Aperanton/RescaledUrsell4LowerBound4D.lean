/-
  Confinement-Cell Planar-Square Fourth Cumulant Lower Bound, Faithful-Carrier Integral Law,
  Continuum Non-Gaussianity (`ursellCumulant4 ≠ 0`), and Gaussian / Free-Field Exclusion in 4D
  (`Aperanton.RescaledUrsell4LowerBound4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW SHORT-DISTANCE GLUON BOX LOOPS CERTIFY AN INTERACTING CONTINUUM THEORY
  =====================================================================================================

  Suppose we construct a continuum four-dimensional relativistic quantum field theory from a lattice
  limit. How do we know that the resulting continuum world describes genuinely interacting glueballs
  rather than a trivial collection of non-interacting free waves?

  In a free ("Gaussian") quantum field theory — such as free massive scalar particles or free abelian
  photons — wave packets pass right through each other without scattering (`S = I`). Because independent
  modes fluctuate with Gaussian probability weights, every multi-point correlation factors into sums of
  products of two-point correlations (Wick's pairing rule). Subtracting those disconnected pairings
  defines the connected four-point Ursell cumulant `ursellCumulant4`:
  - In every scalar Gaussian or Wick-factorizing theory, `ursellCumulant4 = 0` everywhere.
  - Conversely, finding even a single separated four-point test configuration `T₀` with
    `ursellCumulant4 S T₀ ≠ 0` (`hUrsell4_ne_zero` in `GroundedYangMills4D`) proves that particles
    genuinely scatter and interact in the continuum limit!

  1. PROBING DEEP INSIDE A SINGLE CONFINEMENT CELL (`confPlanarSquareQuadruple4D`):
     At macroscopic distances comparable to or larger than the physical confinement length `ℓ_conf > 0`,
     color flux tubes bind strongly and perturbation theory breaks down. Inside a tiny fraction of one
     confinement cell — specifically at side length `r₀ = ℓ_conf / 20` (`R = 3 ℓ_conf / 20 < ℓ_conf / 4`,
     pairwise separation `δ = ℓ_conf / 40 > 0`) — asymptotic freedom makes the running gluon coupling
     small while keeping all four wave packets well inside the quarter-torus bulk at every lattice rung.
     Section 1 constructs `confPlanarSquareQuadruple4D ℓ_conf hℓ` and proves across every compact
     connected simple Lie group `(G, L)` (`3 ≤ lieDimOf G L`) that:
     - `shortDistanceSquareVertexRatio (lieDimOf G L) = 3 / (4 * lieDimOf G L) > 0`;
     - on the planar square `squareConfig4D`, all `48 = 16 + 32` single-loop gluon contractions add
       constructively (`ymFreeUrsell4 > 0`);
     - on the regular three-dimensional tetrahedron `tetraConfig4D`, all three reflection 4-cycles
       collapse to `SO(4)` 3-cycles with vanishing exterior-square trace (`ymFreeUrsell4 = 0`),
       sharply distinguishing spin-1 gauge curvature from spin-0 composite generalized free fields!

  2. FAITHFUL-CARRIER CUMULANT INTEGRAL LAW AND `RS3b` `hUrsell4_lb` → CONTINUUM `W-10` WELD:
     Section 2 establishes exact site centering, 1-point Schwinger vanishing, the reduced 4-point minus
     3-Wick-pair identity, and the `(ℝ⁴)⁴` Lebesgue integral representation over `connSiteCumulant4`
     for every `F_car : FaithfulGaugeCarrier G d` (covering reducible faithful spinor representations
     such as `Spin(4k)` Dirac `S_+ ⊕ S_-` alongside `CompactNonAbelianGaugeCarrier`). Under an eventual
     planar-square short-distance cumulant window bound `h_ope` on `confPlanarSquareQuadruple4D ℓ_conf hℓ`
     with coupling floor `0 < g_floor ≤ |g_eff m|`, welding `LatticePlanarSquareCumulant4D` with
     subsequential norm preservation (`ContinuumUrsell4NonVanishing4D` / `SchwingerCauchyAndComputedMask4D`)
     delivers `RS3b`'s `hUrsell4_lb` (`0 < c_u4` and `∀ᶠ m, c_u4 ≤ ‖ursellCumulant4 ... T₀‖`) and, along
     every convergent subsequence `ν` (`hconv`), continuum non-Gaussianity
     `∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0` (`W-10`).

  3. GAUSSIAN, WICK, AND GENERALIZED-FREE-FIELD EXCLUSION CONTROLS:
     Section 3 proves that every Wick/Gaussian Schwinger family has `ursellCumulant4 = 0` identically
     and is excluded from `GroundedYangMills4D`, while every multi-component scalar generalized free
     field fails both ultraviolet logarithmic asymptotic freedom and the tetrahedral zero-ratio lock.
-/
import Aperanton.LatticePlanarSquareCumulant4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.FaithfulRescaledCubeField4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Aperanton.RescaledUrsell4LowerBound4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.LatticePlanarSquareCumulant4D

noncomputable section

/-!
## Section 1: Confinement-Cell Planar Square `confPlanarSquareQuadruple4D` and Universal Non-Abelian
   Planar-Square Positivity Versus Tetrahedral Vanishing

Fixing the planar-square side at `r₀ = ℓ_conf / 20` inside a physical confinement cell `ℓ_conf > 0`
places all four smooth `cubeBump4D` wave packets inside radius `R = (3 / 20) * ℓ_conf < ℓ_conf / 4`
with pairwise separation `δ = ℓ_conf / 40 > 0` and strictly positive integral product
`0 < quadIntegralProd`. Across every compact connected simple Lie group `(G, L)`, `3 ≤ lieDimOf G L`
yields `shortDistanceSquareVertexRatio (lieDimOf G L) = 3 / (4 * lieDimOf G L) > 0` and strict
positivity of `ymFreeUrsell4` on the unit planar square alongside exact vanishing on the unit regular
tetrahedron.
-/

section ConfinementCellPlanarSquareAndVertexPositivity

/-- **Confinement-Cell Short-Distance Planar-Square Test Quadruple (`confPlanarSquareQuadruple4D`):**
    Four smooth nonnegative `cubeBump4D` wave packets centered at the corners of `squareConfig4D (ℓ_conf / 20)`
    (`0 < ℓ_conf`), with pairwise separation `δ = ℓ_conf / 40` and outer ball radius `R = 3 * (ℓ_conf / 20)`. -/
def confPlanarSquareQuadruple4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) : SeparatedTestQuadruple4D :=
  planarSquareTestQuadruple4D (ℓ_conf / 20) (by positivity)

/-- Geometric separation, quarter-cell containment (`R < ℓ_conf / 4`), real nonnegativity, corner
    localization, and strict integral positivity (`0 < quadIntegralProd`) of `confPlanarSquareQuadruple4D`. -/
theorem confPlanarSquareQuadruple4D_props {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    let T₀ := confPlanarSquareQuadruple4D ℓ_conf hℓ
    T₀.δ = ℓ_conf / 40 ∧
    T₀.R = (3 / 20 : ℝ) * ℓ_conf ∧
    T₀.R < ℓ_conf / 4 ∧
    (∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0) ∧
    (∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re) ∧
    (∀ (i : Fin 4) (v : Spacetime4), T₀.f i v ≠ 0 →
      (∀ μ : Fin 4, |v μ - squareConfig4D (ℓ_conf / 20) i μ| < ℓ_conf / 160) ∧
      euclidNormSq4 (v - squareConfig4D (ℓ_conf / 20) i) ≤ ℓ_conf ^ 2 / 6400) ∧
    (∀ i : Fin 4, 0 < (∫ v : Spacetime4, T₀.f i v).re) ∧
    0 < quadIntegralProd T₀ := by
  intro T₀
  have hr₀ : 0 < ℓ_conf / 20 := by positivity
  have hp := planarSquareTestQuadruple4D_props hr₀
  have hδ : T₀.δ = ℓ_conf / 40 := by
    change (planarSquareTestQuadruple4D (ℓ_conf / 20) hr₀).δ = ℓ_conf / 40
    rw [hp.1]
    ring
  have hR : T₀.R = (3 / 20 : ℝ) * ℓ_conf := by
    change (planarSquareTestQuadruple4D (ℓ_conf / 20) hr₀).R = (3 / 20 : ℝ) * ℓ_conf
    rw [hp.2.1]
    ring
  have hR_lt : T₀.R < ℓ_conf / 4 := by
    rw [hR]
    linarith
  refine ⟨hδ, hR, hR_lt, hp.2.2.1, hp.2.2.2.1, fun i v hv ↦ ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  obtain ⟨hc, hsq⟩ := hp.2.2.2.2.1 i v hv
  refine ⟨fun μ ↦ (hc μ).trans_eq (by ring), hsq.trans_eq (by ring)⟩

/-- **Universal Non-Abelian Planar-Square Positivity & Tetrahedral Vanishing
    (`universal_nonAbelian_square_pos_and_tetra_zero`):**
    For every compact connected simple Lie group `(G, L)` (with zero extra hypotheses):
    1. `3 ≤ lieDimOf G L` and `shortDistanceSquareVertexRatio (lieDimOf G L) = 3 / (4 * lieDimOf G L) > 0`
       (with concrete benchmarks `1 / 4` for `SU(2)`, `3 / 32` for `SU(3)`, `3 / 992` for `E_8`);
    2. On the unit planar square `squareConfig4D 1`, `ymFreeUrsell4 (lieDimOf G L) (squareConfig4D 1) > 0`
       and its normalized ratio equals `shortDistanceSquareVertexRatio (lieDimOf G L)`;
    3. On the unit regular 3D tetrahedron `tetraConfig4D 1`, `ymFreeUrsell4 (lieDimOf G L) (tetraConfig4D 1) = 0`;
    4. At unit confinement scale `ℓ_conf = 1`, `0 < quadIntegralProd (confPlanarSquareQuadruple4D 1 one_pos)`. -/
theorem universal_nonAbelian_square_pos_and_tetra_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let d_L := lieDimOf G L
    3 ≤ d_L ∧
    shortDistanceSquareVertexRatio d_L = 3 / (4 * (d_L : ℝ)) ∧
    0 < shortDistanceSquareVertexRatio d_L ∧
    shortDistanceSquareVertexRatio 3 = 1 / 4 ∧
    shortDistanceSquareVertexRatio 8 = 3 / 32 ∧
    shortDistanceSquareVertexRatio 248 = 3 / 992 ∧
    0 < ymFreeUrsell4 d_L (squareConfig4D 1) ∧
    ymFreeUrsell4 d_L (squareConfig4D 1) /
        (ymFreeTwoPoint d_L (squareConfig4D 1 0 - squareConfig4D 1 1)) ^ 2 =
      shortDistanceSquareVertexRatio d_L ∧
    ymFreeUrsell4 d_L (tetraConfig4D 1) = 0 ∧
    0 < quadIntegralProd (confPlanarSquareQuadruple4D 1 one_pos) := by
  intro d_L
  have hd3 : 3 ≤ d_L := three_le_finrank_lieTangent L
  have hd_pos : 0 < d_L := by omega
  have hbench := squareVertexRatio_su2_su3_e8_and_universal_pos G L
  have hsig := composite_gluon_48_wick_vs_scalar_gaussian_control L one_pos one_ne_zero
  have hsq_pos : 0 < ymFreeUrsell4 d_L (squareConfig4D 1) := by
    have h1 := hsig.2.2.2.2.2
    simpa using h1
  have hsq_rat := (ym_square_holonomies_and_ratio hd_pos one_pos one_ne_zero).2.1
  have htet := (ym_tetra_holonomies_and_ratio_eq_zero d_L one_pos).2.1
  have hconf := (confPlanarSquareQuadruple4D_props one_pos).2.2.2.2.2.2.2
  exact ⟨hd3, rfl, hbench.2.2.2, hbench.1, hbench.2.1, hbench.2.2.1,
    hsq_pos, hsq_rat, htet, hconf⟩

end ConfinementCellPlanarSquareAndVertexPositivity

/-!
## Section 2: Faithful-Carrier `connSiteCumulant4` Integral Law and `RS3b` `hUrsell4_lb` + Continuum
   `ursellCumulant4 ≠ 0` (`W-10`) Weld

Every `F_car : FaithfulGaugeCarrier G d` possesses a continuous conjugation- and inversion-invariant
plaquette character `F_car.wilsonPlaq = charPlaq G F_car.rep` and non-abelian tangent Lie algebra
dimension `3 ≤ Module.finrank ℝ F_car.lieAlg`. We prove exact vacuum centering, 1-point Schwinger
vanishing, the reduced 4-point minus 3-Wick-pair identity, and the `(ℝ⁴)⁴` Lebesgue integral formula
over `connSiteCumulant4` for `faithfulRescaledCubeFam`. Under an eventual planar-square cumulant window
bound `h_ope` on `confPlanarSquareQuadruple4D ℓ_conf hℓ` (`0 < ℓ_conf`, `0 < g_floor`), welding
`LatticePlanarSquareCumulant4D` with `ContinuumUrsell4NonVanishing4D` / `SchwingerCauchyAndComputedMask4D`
establishes `RS3b`'s `hUrsell4_lb` and, along every convergent subsequence `ν` (`hconv`), continuum
`∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0`.
-/

section FaithfulCarrierIntegralAndContinuumWeld

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

private lemma continuous_faithful_wilsonPlaq {d : ℕ} (F_car : FaithfulGaugeCarrier G d) :
    Continuous F_car.wilsonPlaq :=
  continuous_charPlaq G F_car.rep

/-- **Exact Zero Site Expectation of `faithfulRescaledCubeField`
    (`ymExpect4D_faithfulRescaledCubeField_eq_zero`):**
    At every scale `Z`, coupling `β`, torus `N`, and site `x : Site4D N`,
    `ymExpect4D G F_car.wilsonPlaq β N (faithfulRescaledCubeField F_car Z β N x) = 0`. -/
theorem ymExpect4D_faithfulRescaledCubeField_eq_zero
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) :
    ymExpect4D G F_car.wilsonPlaq β N (faithfulRescaledCubeField F_car Z β N x) = 0 := by
  have hs := continuous_faithful_wilsonPlaq F_car
  have hfun : faithfulRescaledCubeField F_car Z β N x =
      fun U ↦ Z * centred F_car.wilsonPlaq β N (plaqCubeCellField F_car.wilsonPlaq) x U := rfl
  rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G F_car.wilsonPlaq β N Z _,
    ymExpect4D_centred_eq_zero hs β N
      (fun y ↦ continuous_plaqCubeCellField hs y)
      (fun y v U ↦ plaqCubeCellField_shift F_car.wilsonPlaq y v U) x,
    mul_zero]

/-- **Identical Vanishing of One-Point Faithful Lattice Schwinger Functionals
    (`faithfulRescaledCubeFam_one_eq_zero`):**
    For every `F_car : FaithfulGaugeCarrier G d` and every `F : OffDiagSchwartzSubmodule 1`,
    `faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m 1 F = 0`. -/
theorem faithfulRescaledCubeFam_one_eq_zero
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (F : OffDiagSchwartzSubmodule 1) :
    faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m 1 F = 0 := by
  have hs := continuous_faithful_wilsonPlaq F_car
  let ψ := centred F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField F_car.wilsonPlaq)
  have haff : faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)) =
      fun y U ↦ Z_lat m * ψ y U := rfl
  unfold faithfulRescaledCubeFam
  rw [latS_apply, haff, latticeSchwinger_smul,
    latticeSchwinger_one_apply F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) ψ
      (fun x v U ↦ by unfold ψ centred; rw [plaqCubeCellField_shift]) F.1,
    ymExpect4D_centred_eq_zero hs (β_lat m) (cube4 (N_lat m))
      (fun y ↦ continuous_plaqCubeCellField hs y)
      (fun y v U ↦ plaqCubeCellField_shift F_car.wilsonPlaq y v U) 0,
    Complex.ofReal_zero, mul_zero, mul_zero]

/-- **Faithful-Carrier Four-Point Cumulant Reduction & `connSiteCumulant4` Integral Law
    (`ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral`):**
    For any `F_car : FaithfulGaugeCarrier G d`, schedule `(N_lat, a_lat, β_lat, Z_lat)`, rung `m`,
    and `T : SeparatedTestQuadruple4D` (with zero extra hypotheses):
    1. `3 ≤ Module.finrank ℝ F_car.lieAlg` and `0 < shortDistanceSquareVertexRatio (Module.finrank ℝ F_car.lieAlg)`;
    2. Every site expectation and every 1-point Schwinger evaluation `S_m 1 (T.subProd ι)` vanishes;
    3. `ursellCumulant4 S_m T` reduces to `S_4(0,1,2,3)` minus the three `(2, 2)` Wick pairings with
       `(Z_lat m : ℂ)^4` factored out;
    4. `ursellCumulant4 S_m T` equals `(Z_lat m : ℂ)^4` times the `(ℝ⁴)⁴` Lebesgue integral of
       `(T.subProd (.refl (Fin 4))).1` against `connSiteCumulant4`. -/
theorem ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D) :
    let S_m := faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m
    let S_c := latS F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (centred F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField F_car.wilsonPlaq))
    3 ≤ Module.finrank ℝ F_car.lieAlg ∧
    0 < shortDistanceSquareVertexRatio (Module.finrank ℝ F_car.lieAlg) ∧
    (∀ x : Site4D (cube4 (N_lat m)),
      ymExpect4D G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)) x) = 0) ∧
    (∀ ι : Fin 1 ↪ Fin 4, S_m 1 (T.subProd ι) = 0) ∧
    ursellCumulant4 S_m T =
      S_m 4 (T.subProd (Function.Embedding.refl (Fin 4))) -
        S_m 2 (T.subProd (quadEmb2 0 1 (by decide))) * S_m 2 (T.subProd (quadEmb2 2 3 (by decide))) -
        S_m 2 (T.subProd (quadEmb2 0 2 (by decide))) * S_m 2 (T.subProd (quadEmb2 1 3 (by decide))) -
        S_m 2 (T.subProd (quadEmb2 0 3 (by decide))) * S_m 2 (T.subProd (quadEmb2 1 2 (by decide))) ∧
    ursellCumulant4 S_m T = (Z_lat m : ℂ) ^ 4 * ursellCumulant4 S_c T ∧
    ursellCumulant4 S_m T =
      (Z_lat m : ℂ) ^ 4 *
        ∫ x : SpacetimeN 4,
          (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
            (connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField F_car.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ) := by
  intro S_m S_c
  have hs := continuous_faithful_wilsonPlaq F_car
  have hd3 : 3 ≤ Module.finrank ℝ F_car.lieAlg := F_car.hLie_dim
  have hdR : (0 : ℝ) < (Module.finrank ℝ F_car.lieAlg : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hd3)
  have hrat_pos : 0 < shortDistanceSquareVertexRatio (Module.finrank ℝ F_car.lieAlg) := by
    unfold shortDistanceSquareVertexRatio
    positivity
  have h1_m : ∀ F : OffDiagSchwartzSubmodule 1, S_m 1 F = 0 :=
    faithfulRescaledCubeFam_one_eq_zero F_car N_lat a_lat β_lat Z_lat m
  have h1_c : ∀ F : OffDiagSchwartzSubmodule 1, S_c 1 F = 0 := fun F ↦ by
    dsimp [S_c]
    rw [latS_apply,
      latticeSchwinger_one_apply F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) _
        (fun x v U ↦ by unfold centred; rw [plaqCubeCellField_shift]) F.1,
      ymExpect4D_centred_eq_zero hs (β_lat m) (cube4 (N_lat m))
        (fun y ↦ continuous_plaqCubeCellField hs y)
        (fun y v U ↦ plaqCubeCellField_shift F_car.wilsonPlaq y v U) 0,
      Complex.ofReal_zero, mul_zero]
  have hred_m := ursellCumulant4_eq_of_one_eq_zero S_m h1_m T
  have hred_c := ursellCumulant4_eq_of_one_eq_zero S_c h1_c T
  have hpow : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S_m n F = (Z_lat m : ℂ) ^ n * S_c n F := fun n F ↦ by
    dsimp [S_m, S_c, faithfulRescaledCubeFam]
    rw [latS_apply, latS_apply]
    exact latticeSchwinger_smul F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m)
      (centred F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField F_car.wilsonPlaq)) n F.1
  have hpull : ursellCumulant4 S_m T = (Z_lat m : ℂ) ^ 4 * ursellCumulant4 S_c T := by
    rw [hred_m, hred_c]
    simp only [hpow]
    ring
  have hint := ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs
    (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField F_car.wilsonPlaq)
    (fun y ↦ continuous_plaqCubeCellField hs y)
    (fun y v U ↦ plaqCubeCellField_shift F_car.wilsonPlaq y v U) T
  exact ⟨hd3, hrat_pos,
    fun x ↦ ymExpect4D_faithfulRescaledCubeField_eq_zero F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)) x,
    fun ι ↦ h1_m (T.subProd ι), hred_m, hpull, hint⟩

/-- **Subsequential Continuum Transfer of Eventual Lower Bound (`ursellCumulant4_ne_zero_of_eventually_abs_ge`):**
    If `∀ᶠ m in atTop, c_u4 ≤ ‖ursellCumulant4 (S_lat m) T₀‖` with `0 < c_u4`, then along EVERY
    strictly increasing subsequence `ν : ℕ → ℕ` converging pointwise on `OffDiagSchwartzSubmodule`
    to `S`, `c_u4 ≤ ‖ursellCumulant4 S T₀‖`, `ursellCumulant4 S T₀ ≠ 0`, and
    `∃ T : SeparatedTestQuadruple4D, ursellCumulant4 S T ≠ 0` (`W-10`). -/
theorem ursellCumulant4_ne_zero_of_eventually_abs_ge
    (S_lat : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T₀ : SeparatedTestQuadruple4D) {c_u4 : ℝ} (hc_u4 : 0 < c_u4)
    (hlb : ∀ᶠ m : ℕ in atTop, c_u4 ≤ ‖ursellCumulant4 (S_lat m) T₀‖)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_lat (ν k) n F) atTop (𝓝 (S n F))) :
    Tendsto (fun k : ℕ ↦ ursellCumulant4 (S_lat (ν k)) T₀) atTop (𝓝 (ursellCumulant4 S T₀)) ∧
    c_u4 ≤ ‖ursellCumulant4 S T₀‖ ∧
    ursellCumulant4 S T₀ ≠ 0 ∧
    ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 S T ≠ 0 := by
  have hev_sub : ∀ᶠ k : ℕ in atTop, c_u4 ≤ ‖ursellCumulant4 (S_lat (ν k)) T₀‖ :=
    hν.tendsto_atTop.eventually hlb
  have hlim := ursellCumulant4_limit_nonzero_of_cauchy
    (fun k ↦ S_lat (ν k)) S T₀ hconv hc_u4 hev_sub
  exact ⟨hlim.1, hlim.2.1, hlim.2.2, ⟨T₀, hlim.2.2⟩⟩

/-- **Confinement-Cell Planar-Square `RS3b` `hUrsell4_lb` Lower Bound (`rescaled_hUrsell4_lb_of_conf_planar_ope`):**
    Under `0 < ℓ_conf`, `0 < g_floor`, and the eventual planar-square cumulant window bound `h_ope` on
    `confPlanarSquareQuadruple4D ℓ_conf hℓ` (`r₀ = ℓ_conf / 20`), instantiates
    `ursellCumulant4_rescaledCubeFam_lower_bound_planarSquareTestQuadruple4D` to deliver `0 < c_u4` and
    `∀ᶠ m in atTop, c_u4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖`. -/
theorem rescaled_hUrsell4_lb_of_conf_planar_ope
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (confPlanarSquareQuadruple4D ℓ_conf hℓ).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4)) :
    let T₀ := confPlanarSquareQuadruple4D ℓ_conf hℓ
    let c_u4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < c_u4 ∧
    (∀ᶠ m : ℕ in atTop,
      c_u4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖) ∧
    (∃ (T : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T‖) := by
  intro T₀ c_u4
  have hr₀ : 0 < ℓ_conf / 20 := by positivity
  have hmain := ursellCumulant4_rescaledCubeFam_lower_bound_planarSquareTestQuadruple4D
    L N_lat a_lat β_lat Z_lat hr₀ hg_floor g_eff h_ope
  exact ⟨hmain.1, hmain.2, ⟨T₀, c_u4, hmain.1, hmain.2⟩⟩

/-- **Faithful-Carrier Confinement-Cell Planar-Square Lower Bound (`faithful_hUrsell4_lb_of_conf_planar_ope`):**
    Under `0 < ℓ_conf`, `0 < g_floor`, and the eventual planar-square cumulant window bound `h_ope` on
    `confPlanarSquareQuadruple4D ℓ_conf hℓ`, establishes the rung-uniform `ursellCumulant4` lower bound
    for any `F_car : FaithfulGaugeCarrier G d`. -/
theorem faithful_hUrsell4_lb_of_conf_planar_ope
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (confPlanarSquareQuadruple4D ℓ_conf hℓ).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField F_car.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4)) :
    let T₀ := confPlanarSquareQuadruple4D ℓ_conf hℓ
    let c_u4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < c_u4 ∧
    (∀ᶠ m : ℕ in atTop,
      c_u4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T₀‖) ∧
    (∃ (T : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T‖) := by
  intro T₀ c_u4
  have hr₀ : 0 < ℓ_conf / 20 := by positivity
  have hmain := ursellCumulant4_latS_plaqCube_lower_bound_of_planar_ope_window
    L (continuous_faithful_wilsonPlaq F_car) N_lat a_lat β_lat Z_lat
    hr₀ (by positivity : 0 < (ℓ_conf / 20) / 8) le_rfl hg_floor g_eff h_ope
  exact ⟨hmain.1, hmain.2, ⟨T₀, c_u4, hmain.1, hmain.2⟩⟩

/-- **Master Wall-4 Closing Weld (`rescaled_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope`):**
    Under `0 < ℓ_conf`, `0 < g_floor`, and the eventual planar-square cumulant window bound `h_ope`,
    welds `rescaled_hUrsell4_lb_of_conf_planar_ope` with `ursellCumulant4_ne_zero_of_eventually_abs_ge`
    to deliver BOTH `RS3b`'s `hUrsell4_lb` (`∃ T δ4, 0 < δ4 ∧ ∀ᶠ m, δ4 ≤ ‖ursellCumulant4 ... T‖`)
    AND, along every strictly increasing subsequence `ν` converging pointwise (`hconv`), continuum
    non-Gaussianity `∃ T : SeparatedTestQuadruple4D, ursellCumulant4 S T ≠ 0` (`W-10`). -/
theorem rescaled_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (confPlanarSquareQuadruple4D ℓ_conf hℓ).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4)) :
    let T₀ := confPlanarSquareQuadruple4D ℓ_conf hℓ
    let c_u4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < c_u4 ∧
    (∀ᶠ m : ℕ in atTop,
      c_u4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖) ∧
    (∃ (T : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T‖) ∧
    (∀ {ν : ℕ → ℕ}, StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat (ν k) n F)
            atTop (𝓝 (S n F))) →
        c_u4 ≤ ‖ursellCumulant4 S T₀‖ ∧
        ursellCumulant4 S T₀ ≠ 0 ∧
        ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 S T ≠ 0) := by
  intro T₀ c_u4
  have hlb := rescaled_hUrsell4_lb_of_conf_planar_ope L N_lat a_lat β_lat Z_lat hℓ hg_floor g_eff h_ope
  refine ⟨hlb.1, hlb.2.1, hlb.2.2, fun {ν} hν S hconv ↦ ?_⟩
  have hcont := ursellCumulant4_ne_zero_of_eventually_abs_ge
    (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat) T₀ hlb.1 hlb.2.1 hν S hconv
  exact ⟨hcont.2.1, hcont.2.2.1, hcont.2.2.2⟩

/-- **Faithful-Carrier Continuum Non-Gaussianity Weld (`faithful_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope`):**
    Under `0 < ℓ_conf`, `0 < g_floor`, and the eventual planar-square cumulant window bound `h_ope`,
    establishes both rung-uniform `faithfulRescaledCubeFam` lower bounds and subsequential continuum
    `ursellCumulant4 ≠ 0` (`hconv`) for any `F_car : FaithfulGaugeCarrier G d`. -/
theorem faithful_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (confPlanarSquareQuadruple4D ℓ_conf hℓ).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField F_car.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) * (g_eff m) ^ 4)) :
    let T₀ := confPlanarSquareQuadruple4D ℓ_conf hℓ
    let c_u4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D (ℓ_conf / 20)) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < c_u4 ∧
    (∀ᶠ m : ℕ in atTop,
      c_u4 ≤ ‖ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T₀‖) ∧
    (∀ {ν : ℕ → ℕ}, StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat (ν k) n F)
            atTop (𝓝 (S n F))) →
        c_u4 ≤ ‖ursellCumulant4 S T₀‖ ∧
        ursellCumulant4 S T₀ ≠ 0 ∧
        ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 S T ≠ 0) := by
  intro T₀ c_u4
  have hlb := faithful_hUrsell4_lb_of_conf_planar_ope L F_car N_lat a_lat β_lat Z_lat hℓ hg_floor g_eff h_ope
  refine ⟨hlb.1, hlb.2.1, fun {ν} hν S hconv ↦ ?_⟩
  have hcont := ursellCumulant4_ne_zero_of_eventually_abs_ge
    (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat) T₀ hlb.1 hlb.2.1 hν S hconv
  exact ⟨hcont.2.1, hcont.2.2.1, hcont.2.2.2⟩

end FaithfulCarrierIntegralAndContinuumWeld

/-!
## Section 3: Gaussian, Free-Abelian, and Generalized-Free-Field Exclusion Controls

To verify two-sided sensitivity of `ursellCumulant4` across lattice and continuum theories:
1. On any `FaithfulGaugeCarrier` (as on `CompactNonAbelianGaugeCarrier`), scalar Gaussian Wick
   factorization of the centered hypercube observable forces `ursellCumulant4 = 0` identically;
2. Every continuum Schwinger family obeying `SatisfiesWickFactorization` (with arbitrary 1-point
   mean and arbitrary massive/massless 2-point covariance, including free abelian Maxwell theory)
   has `ursellCumulant4 = 0` everywhere and cannot inhabit `GroundedYangMills4D G L`;
3. Every `M`-component composite scalar generalized free field is simultaneously excluded by
   asymptotic-freedom UV logarithmic scaling and by the regular-tetrahedron ratio lock (`12 / M > 0`
   versus `0` in four-dimensional Yang-Mills).
-/

section GaussianAndFreeFieldExclusionControls

/-- **Faithful-Carrier Smeared Lattice Scalar Gaussian Control
    (`ursellCumulant4_faithfulRescaledCubeFam_eq_zero_of_site_wick`):**
    Whenever the centered hypercube cell variables on the support of `T` factorize by scalar Gaussian
    Wick pairing, `ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T = 0`. -/
theorem ursellCumulant4_faithfulRescaledCubeFam_eq_zero_of_site_wick
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D)
    (hwick : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T.f i (x i) ≠ 0) →
      let s := F_car.wilsonPlaq
      let β := β_lat m
      let N := cube4 (N_lat m)
      let σ : Fin 4 → Site4D N := fun i ↦ idxSite N (cellIdx (a_lat m) 4 x i)
      ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N (plaqCubeCellField s) (σ i) U) =
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 1) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 2) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) +
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 2) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 1) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) +
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 1) U *
            centred s β N (plaqCubeCellField s) (σ 2) U)) :
    ursellCumulant4 (faithfulRescaledCubeFam F_car N_lat a_lat β_lat Z_lat m) T = 0 := by
  rw [(ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral
    F_car N_lat a_lat β_lat Z_lat m T).2.2.2.2.2.2]
  suffices hint0 : (∫ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
        (connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField F_car.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)) = 0 by
    rw [hint0, mul_zero]
  have hzero : ∀ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
        (connSiteCumulant4 G F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField F_car.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ) = 0 := by
    intro x
    by_cases hall : ∀ i : Fin 4, T.f i (x i) ≠ 0
    · rw [connSiteCumulant4_eq_zero_of_wick _ _ _ _ _ (hwick x hall), Complex.ofReal_zero, mul_zero]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hprod0 : (T.subProd (Function.Embedding.refl (Fin 4))).1 x = 0 := by
        change (∏ k : Fin 4, T.f k (x k)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod0, zero_mul]
  simp_rw [hzero, integral_zero]

/-- **Gaussian, Free-Abelian, & Generalized-Free-Field Exclusion Control
    (`gaussian_wick_and_gff_excluded_from_groundedYangMills4D`):**
    For every compact connected simple Lie group `(G, L)` (with zero extra hypotheses):
    1. Every Wick/Gaussian Schwinger family `S` has `ursellCumulant4 S T = 0` on every
       `T : SeparatedTestQuadruple4D`;
    2. No Wick/Gaussian theory can inhabit `GroundedYangMills4D G L` (`wickGaussian_not_grounded`);
    3. Every `M`-component power-law generalized free field is refused by UV logarithmic asymptotic
       freedom (`cdjUVConst L.quotientDatum.root > 0`), and every `M`-component (`0 < M`) non-vanishing
       radial generalized free field has tetrahedral ratio `→ 12 / M > 0` rather than Yang-Mills's `0`
       (`x3_dutsch_rehren_gff_exclusion_master`). -/
theorem gaussian_wick_and_gff_excluded_from_groundedYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
       (mean1 : SchwartzMap Spacetime4 ℂ → ℂ)
       (cov2 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ → ℂ),
       SatisfiesWickFactorization S mean1 cov2 →
       ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 S T = 0) ∧
    (∀ (mean1 : SchwartzMap Spacetime4 ℂ → ℂ)
       (cov2 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ → ℂ),
       ¬ ∃ Q : GroundedYangMills4D G L, SatisfiesWickFactorization Q.schwinger mean1 cov2) ∧
    (ymFreeUrsell4 L.quotientDatum.root.lieDim (squareConfig4D 1) /
        (ymFreeTwoPoint L.quotientDatum.root.lieDim (squareConfig4D 1 0 - squareConfig4D 1 1)) ^ 2 =
      shortDistanceSquareVertexRatio L.quotientDatum.root.lieDim) ∧
    (ymFreeUrsell4 L.quotientDatum.root.lieDim (tetraConfig4D 1) /
        (ymFreeTwoPoint L.quotientDatum.root.lieDim (tetraConfig4D 1 0 - tetraConfig4D 1 1)) ^ 2 = 0) ∧
    (∀ (M : ℕ) (c : ℝ) (Δ_φ : ℝ), 0 < c →
      ¬ Tendsto (fun s : ℝ ↦ TraceAmplitude.gauge s * gffTwoPoint M (fun u ↦ c * u ^ (-2 * Δ_φ)) s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (cdjUVConst L.quotientDatum.root))) ∧
    (∀ (M : ℕ) (G_prop : ℝ → ℝ), 0 < M → (∀ s : ℝ, 0 < s → G_prop s ≠ 0) →
      ¬ Tendsto (fun s : ℝ ↦ gffTetraRatio M G_prop s) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) := by
  have hx3 := x3_dutsch_rehren_gff_exclusion_master L.quotientDatum.root L.quotientDatum.hvalid one_pos
  exact ⟨fun _S _m1 _c2 hW T ↦ ursellCumulant4_eq_zero_of_wick hW T,
    fun mean1 cov2 ↦ wickGaussian_not_grounded L mean1 cov2,
    hx3.1, hx3.2.1, hx3.2.2.1, hx3.2.2.2⟩

end GaussianAndFreeFieldExclusionControls

end

end Aperanton.RescaledUrsell4LowerBound4D

#print axioms Aperanton.RescaledUrsell4LowerBound4D.confPlanarSquareQuadruple4D_props
#print axioms Aperanton.RescaledUrsell4LowerBound4D.universal_nonAbelian_square_pos_and_tetra_zero
#print axioms Aperanton.RescaledUrsell4LowerBound4D.ymExpect4D_faithfulRescaledCubeField_eq_zero
#print axioms Aperanton.RescaledUrsell4LowerBound4D.faithfulRescaledCubeFam_one_eq_zero
#print axioms Aperanton.RescaledUrsell4LowerBound4D.ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral
#print axioms Aperanton.RescaledUrsell4LowerBound4D.ursellCumulant4_ne_zero_of_eventually_abs_ge
#print axioms Aperanton.RescaledUrsell4LowerBound4D.rescaled_hUrsell4_lb_of_conf_planar_ope
#print axioms Aperanton.RescaledUrsell4LowerBound4D.faithful_hUrsell4_lb_of_conf_planar_ope
#print axioms Aperanton.RescaledUrsell4LowerBound4D.rescaled_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope
#print axioms Aperanton.RescaledUrsell4LowerBound4D.faithful_hUrsell4_lb_and_continuum_nonzero_of_conf_planar_ope
#print axioms Aperanton.RescaledUrsell4LowerBound4D.ursellCumulant4_faithfulRescaledCubeFam_eq_zero_of_site_wick
#print axioms Aperanton.RescaledUrsell4LowerBound4D.gaussian_wick_and_gff_excluded_from_groundedYangMills4D
