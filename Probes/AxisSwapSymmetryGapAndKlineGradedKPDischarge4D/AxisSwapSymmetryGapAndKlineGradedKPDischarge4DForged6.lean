import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged6

open MeasureTheory Set Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.UnboundedCold
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

-- Forged 6 (written 2026-12-02): the open HYPOTHESIS of `ASGK3c` is bent and handed to the
-- module's own row, which ends at (UNB). The row asks `KlineCoarseSymanzikKPMatchHyp F`, whose
-- matching errors obey `2 * η_h + η_f ≤ 7 / 480`; here the hypothesis is written out with the
-- budget `1 / 40` in that one place. Every other clause is the text of the definition. The
-- unbent copy is `unbent_forged6` of the second positive text.
theorem forged_unb_from_a_coarse_match_with_budget_one_fortieth
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hmatch_bent : ∃ (β_hi C_rect A ρ : ℝ),
      0 ≤ β_hi ∧ 0 ≤ C_rect ∧ 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
      gradedKPDobrushinAlpha (d : ℝ) β_hi C_rect A ρ ≤ 1 / 2 ∧
      ∀ (L_half : ℕ) [NeZero L_half],
        128 * (gradedKPSqLogCutoff L_half A ρ) ^ 2 ≤ 2 * L_half →
        32 * ((2 * L_half : ℕ) : ℝ) ^ 4 *
          (A * ρ ^ (gradedKPSqLogCutoff L_half A ρ + 1) / (1 - ρ)) ≤ 1 / 1440 →
        ∀ B : ℝ, ∃ (β a c_bulk β_eff c_rect η_h η_f : ℝ) (K_max : ℕ)
          (w : ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ),
          B ≤ β ∧ 1 ≤ β ∧ |β_eff| ≤ β_hi ∧ |c_rect| ≤ C_rect ∧
          (∀ k ∈ Finset.Icc 1 K_max, Continuous (w k)) ∧
          (∀ k ∈ Finset.Icc 1 K_max, ∀ P, |w k P| ≤ A * ρ ^ k) ∧
          2 * η_h + η_f ≤ 1 / 40 ∧
          (∀ V_h : Link4D (boxHalf4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxHalf4D (3 * (2 * L_half))) (M := boxHalf4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_h) -
              (c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_h +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_h +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxHalf4D (2 * L_half)), w k (patchAt4D k V_h x))| ≤ η_h) ∧
          (∀ V_f : Link4D (boxFull4D (2 * L_half)) → G,
            |Real.log (klineSmallFieldEffBoltzmann4D G F.rep
                (N := boxFull4D (3 * (2 * L_half))) (M := boxFull4D (2 * L_half))
                β a (klineBalabanEpsilon4D d L_half β) V_f) -
              (c_bulk * (Fintype.card (Site4D (boxFull4D (2 * L_half))) : ℝ) +
                wilsonAction4D (charPlaq G F.rep) β_eff V_f +
                c_rect * symanzikRectAction4D (charPlaq G F.rep) V_f +
                ∑ k ∈ Finset.Icc 1 K_max,
                  ∑ x : Site4D (boxFull4D (2 * L_half)), w k (patchAt4D k V_f x))| ≤ η_f)) :
    UnboundedCold (swapDefect4D G F.wilsonPlaq) :=
  (klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch F hmatch_bent).2.1

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DForged6
