/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-!
# Probe of `Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D` (`PVS1`–`PVS4`)
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DProbe

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-- P1 (`PVS1c`): `su2NonAbelianCommObs` has exact zero Wilson expectation on `ymExpect4D`,
vanishes on abelian `U(1)` diagonal fields, and is active at `su2JSwap`. -/
theorem p1_su2_commObs_zero_and_foil (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (p₀ : Plaquette4D N) (e₀ : Link4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (su2NonAbelianCommObs p₀ e₀) = 0 ∧
    Complex.normSq (su2JSwap.1.1 1 0) = 1 :=
  ⟨(su2_nonAbelianCommObs_mean_zero_and_abelian_foil β N p₀ e₀).1,
   (su2_nonAbelianCommObs_mean_zero_and_abelian_foil β N p₀ e₀).2.2⟩

/-- P2 (`PVS2`): Sharp `52.2` spin-character stiffness inequality and `SO(3)` spin-1 value. -/
theorem p2_spin_stiffness_52_2 {M_max : ℕ} (p : Fin M_max → ℝ)
    (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1) :
    1 - centerTwistCharRatio p ≤
      2 * casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p ∧
    casimirStiffness (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) = 8 / 3 :=
  ⟨(su2_spin_stiffness_sharp_52_2_and_so3_foil.1 p hp0 hp1).2.2.1,
   su2_spin_stiffness_sharp_52_2_and_so3_foil.2.2⟩

/-- P3 (`PVS3b`): Two-wall multi-slab exponential decay of `fluxSum` on 4D `SU(2)`. -/
theorem p3_su2_twoWall_fluxSum (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {n : ℕ} {m : ℝ}
    (hfac : HasTwoWallSlabFactorization SU2Group (charPlaq SU2Group su2FundRep) β N
      su2Twist n m) :
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) β N su2Twist ≤
      ((Fintype.card SU2Twists : ℝ) - 1) * ((m - 1) / (m + 1)) ^ n := by
  have h2tor : ∀ a : SU2Twists, a + a = 0 := by
    intro a; ext i; rcases zmod2_cases (a i) with h | h <;> simp +decide [h]
  exact twoWall_lattice_fluxSum_pow_bound SU2Group h2tor
    (continuous_charPlaq SU2Group su2FundRep) β N su2Twist hfac

/-- P4 (`PVS4b`): `12` slabs at two-wall ratio `m = 3` plus `SectorCold ... 0 (1 / 160)` yield
`UnboundedCold (swapDefect4D SU2Group ...)`. -/
theorem p4_su2_twelveSlabs_unb
    (h12 : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L) (n : ℕ),
      B ≤ β ∧ 0 ≤ β ∧ 12 ≤ n ∧
      (letI := hL
       SectorCold (secH SU2Group su2FundRep β L su2Twist)
         (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160)) ∧
      (letI := hL
       HasTwoWallSlabFactorization SU2Group (charPlaq SU2Group su2FundRep) β
         (boxHalf4D L) su2Twist n 3)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  (su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160 h12).2

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DProbe
