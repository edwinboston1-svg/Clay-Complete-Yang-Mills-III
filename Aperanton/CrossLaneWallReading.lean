/-
  Aperanton/CrossLaneWallReading.lean -- SIGHTED CONTROLS OF FOUR STATEMENTS THE LANES CLOSE ON: THE
  FIBRE-COVER CHECKER ACCEPTS ONE ROW WITH NO COMPUTATION IN IT; THE BAND CONTRACT OF WALL I IS ITS
  OWN TWO FIELDS; THE CLOSING PREDICATE OF LANE 4 HOLDS FOR EVERY PREDICATE; THE WALL OF LANE 3 IS
  INHABITED BY TYPED NUMBERS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 40 (staked before this module, commit 18a9b28353).  Seat iii-6f, 2026-11-17.

    R1 `one_row_cover_certified`: `checkFibreCoverBool lo hi [⟨lo, hi, 0, 1⟩] = true` for
       rationals `0 ≤ lo < hi`; `one_row_gamma_one_refused`: the row with `gammaMax = 1` is refused.
    R2 `crossover_nonempty_iff_fields`: `NeutralAndFluxCrossoverAtBetaStar G L` is inhabited iff
       its two fields hold with the budget `16/2800`; no cover is in the statement.
    R3 `clayNavierStokesMillenniumSolved_of_any`: `ClayNavierStokesMillenniumSolved P` for every
       predicate `P`.
    R4 `higherRankWall_of_typed_numbers`: a record of numbers with `ord_L_at_one = 2` and
       `HigherRankSelmerRegulatorWall` of it.

  WHAT THIS IS.  Law 16: a check that cannot fail is a stamp.  R1 to R4 are the measured form of
  that for four statements; none of them proves or refutes a statement about a lattice, a curve or
  a fluid.  No file of another seat is edited.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ConditionedFibreCAP4D
import Aperanton.Lane3ClayBSDClosure
import Aperanton.Lane4ClayNavierStokesClosure

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false

namespace Aperanton.CrossLaneWallReading

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.VerticalCurvatureConstruct Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CrossoverClusterBridge4D Aperanton.ConditionedFibreCAP4D
open Aperanton.ClayMillenniumSpecNavierStokes3D Aperanton.Lane4ClayNavierStokesClosure
open Aperanton.Lane3ClayBSDClosure

/-- **R1.** One row with the numbers `0` and `1` typed in is a certified cover of any band. -/
theorem one_row_cover_certified {lo hi : ℚ} (h0 : 0 ≤ lo) (hlt : lo < hi) :
    checkFibreCoverBool lo hi [⟨lo, hi, 0, 1⟩] = true := by
  simp [checkFibreCoverBool, checkSubboxBool, checkChainFromBool, h0, hlt]

/-- **R1, the other side.** The checker does refuse a row: one with `gammaMax = 1`. -/
theorem one_row_gamma_one_refused (lo hi : ℚ) :
    checkFibreCoverBool lo hi [⟨lo, hi, 1, 1⟩] = false := by
  simp [checkFibreCoverBool, checkSubboxBool]

/-- **R2.** The band contract of Wall I is inhabited exactly when its two fields hold with the
budget `16/2800`. -/
theorem crossover_nonempty_iff_fields
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Nonempty (NeutralAndFluxCrossoverAtBetaStar G L) ↔
      ∃ (K₀ : ℕ) (bcross : ℝ → ℝ),
        (∀ b ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L),
          bcross b ∈ Set.Icc 0 (strongStage2Threshold G L)) ∧
        (∀ b ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L),
          ∀ N : ℕ, 0 < N →
            swapDefect4D G L.carrier.wilsonPlaq b (13 ^ K₀ * N) ≤
              swapDefect4D G L.carrier.wilsonPlaq (bcross b) N +
                ((8 / 2800 : ℝ) + (8 / 2800 : ℝ))) := by
  constructor
  · rintro ⟨X⟩
    refine ⟨X.K₀, X.bcross, X.hbcross_in, fun b hb N hN ↦ ?_⟩
    have h := X.hcrossover_defect b hb N hN
    have h1 := X.hε_flux_le
    have h2 := X.hε_neutral_le
    linarith
  · rintro ⟨K₀, bcross, hin, hdef⟩
    exact ⟨{ K₀ := K₀, ε_flux := 8 / 2800, ε_neutral := 8 / 2800,
             hε_flux_nn := by norm_num, hε_flux_le := le_rfl,
             hε_neutral_nn := by norm_num, hε_neutral_le := le_rfl,
             bcross := bcross, hbcross_in := hin, hcrossover_defect := hdef }⟩

/-- **R3.** The closing predicate of Lane 4 holds for every predicate: it is
`(∀ D, P D) ∨ (∃ D, ¬ P D)`. -/
theorem clayNavierStokesMillenniumSolved_of_any
    (GlobalSmooth3D : ClayNavierStokesInitialData3D → Prop) :
    ClayNavierStokesMillenniumSolved GlobalSmooth3D := by
  unfold ClayNavierStokesMillenniumSolved
  by_cases h : ∀ D : ClayNavierStokesInitialData3D, GlobalSmooth3D D
  · exact Or.inl h
  · exact Or.inr (not_forall.mp h)

/-- **R4.** The wall of Lane 3 is inhabited by a record of typed numbers with analytic rank
`2`: no curve is in the type of the record. -/
theorem higherRankWall_of_typed_numbers :
    ∃ C : ClayBSDCurveInvariants, C.ord_L_at_one = 2 ∧ HigherRankSelmerRegulatorWall C := by
  refine ⟨{ ord_L_at_one := 2, mw_rank := 2, leading_L_coeff := 1, omega_period := 1,
            regulator := 1, tamagawa_prod := 1, torsion_card := 1, sha_finite := True,
            sha_root := 1, h_omega := one_pos, h_reg := one_pos, h_tam := Nat.one_pos,
            h_tors := Nat.one_pos }, rfl, ⟨fun _ ↦ ?_⟩⟩
  unfold SatisfiesClayCompleteBSD
  refine ⟨rfl, trivial, ?_⟩
  norm_num

end Aperanton.CrossLaneWallReading

#print axioms Aperanton.CrossLaneWallReading.one_row_cover_certified
#print axioms Aperanton.CrossLaneWallReading.crossover_nonempty_iff_fields
#print axioms Aperanton.CrossLaneWallReading.clayNavierStokesMillenniumSolved_of_any
#print axioms Aperanton.CrossLaneWallReading.higherRankWall_of_typed_numbers
