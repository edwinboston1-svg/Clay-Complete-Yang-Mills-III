import Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

set_option autoImplicit false

namespace Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged6

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.CentreFluxEater4D
open Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4D

-- Forged 6 (written 2026-12-02): THE OPEN HYPOTHESIS `hbad` of `TCSE3b` is bent and handed to
-- the module's own row. The row asks the bad part of the exponential moment to be at most
-- `M_bad`; here it is asked to be at most `2 * M_bad`. Every other clause is as the row asks
-- it. The unbent copy is `unbent_forged5_6` of the second positive text.
theorem forged_shell_structure_from_twice_the_bad_part
    (β δ_col : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R) (C_sh M_bad : ℝ)
    (hshell : ∀ r : ℕ, R ≤ r → r < M → ∀ {t : ℝ}, |t| * C_sh ≤ (r : ℝ) ^ 4 →
      ∀ W ∈ piecewiseCollarShellEvent4D (charPlaq SU2Group su2FundRep) δ_col M r,
        ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β M (2 * r) 0
          (fun V ↦ Real.exp (t * ballIncrement SU2Group (charPlaq SU2Group su2FundRep) β M r
            (2 * r) 0 (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) V)) W ≤
            Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2))
    (hbad_bent : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 M)
      ((⋂ j ∈ Finset.range (dyadicStepsTo R hR M),
          piecewiseCollarShellEvent4D (charPlaq SU2Group su2FundRep) δ_col M
            (2 ^ j * R))ᶜ.indicator
        (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
          |ballCondExpect SU2Group (charPlaq SU2Group su2FundRep) β M R 0
              (plaqCubeCellField (charPlaq SU2Group su2FundRep) 0) U -
            fieldMean (charPlaq SU2Group su2FundRep) β (cube4 M)
              (plaqCubeCellField (charPlaq SU2Group su2FundRep))|))) ≤ 2 * M_bad) :
    DyadicShellGoodEventMGF4D SU2Group (charPlaq SU2Group su2FundRep) β M R hR C_sh M_bad :=
  dyadicShellGoodEventMGF4D_of_tangentialCollar SU2Group
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    β δ_col hR C_sh M_bad hshell hbad_bent

end Aperanton.TangentialCollarSmoothedEventAndZeroCutExclusion4DForged6
