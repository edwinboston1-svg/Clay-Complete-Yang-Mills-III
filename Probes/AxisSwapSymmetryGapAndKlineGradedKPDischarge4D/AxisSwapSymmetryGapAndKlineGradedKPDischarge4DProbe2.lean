import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
  AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe2.lean (written 2026-12-02).

  A second positive text for `AxisSwapSymmetryGapAndKlineGradedKPDischarge4D`. The landing's probe
  holds no instance of the third part of `ASGK1a`, of the first part of `ASGK2c` and of the second
  part of `ASGK4a`. This text holds the UNBENT copies of the four controls of the landing (the
  same statements and the same calls, with the hypothesis as the module's row asks it), and the
  unbent copies of the two controls written with this text: `unbent_forged5` (the first part of
  `ASGK2c` at `SU(2)`: (UNB) from linear slopes on the band up to `1 / 75` above a cold floor) and
  `unbent_forged6` (`ASGK3c` with its hypothesis `KlineCoarseSymanzikKPMatchHyp` written out).

  Nothing here proves (UNB): both rows take their hypothesis as given.
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe2

open MeasureTheory Set Filter Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-- The unbent copy of `Forged1`: the third part of `ASGK1a` at a coupled mode `0 < w 0`. -/
theorem unbent_forged1 {w r : Fin 1 → ℝ} {Z_wrap C_sp m_sp : ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hr_nn : ∀ j, 0 ≤ r j) (hZ : 0 ≤ Z_wrap)
    (hspec : ∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
      (∑ j : Fin 1, w j * (r j) ^ d) / (1 + Z_wrap) ≤
        ymCov4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 1 (boxFull4D L)
          (timeSlice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L 0)
          (timeSlice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L (d : ZMod (2 * L))))
    (hsp : ∀ (L : ℕ) [NeZero L] (d : ℕ), 1 ≤ d → d ≤ L →
      ymCov4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 1 (boxFull4D L)
        (space1Slice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L 0)
        (space1Slice23Obs (charPlaq (SUNGroup 2) (sunFundRep 2)) L (d : ZMod (2 * L))) ≤
        C_sp * Real.exp (-m_sp * (d : ℝ)))
    (hw : 0 < w 0) :
    r 0 ≤ Real.exp (-m_sp) :=
  (axisSwap01_slice23_ymCov4D_eq_and_spectral_gap_transfer
    (charPlaq_conj (SUNGroup 2) (sunFundRep 2))
    (charPlaq_inv (SUNGroup 2) (sunFundRep 2)) 1).2.2 hw_nn hr_nn hZ hspec hsp 0 hw

/-- The unbent copy of `Forged2`: the integral of the seam kernel at `1 ≤ N₀`. -/
theorem unbent_forged2 (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    (∫ t in (0 : ℝ)..1, electricToronSeamCov 1 3 N₀ 1 1 t) =
      ((1 : ℝ) ^ 2 * ((3 : ℕ) : ℝ)) / (256 * (1 : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 6 * (N₀ : ℝ)) :=
  electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7.2.1 1 1 3 N₀ 1 hN₀

/-- The unbent copy of `Forged3`: the window is positive at `1 ≤ β`. -/
theorem unbent_forged3 {β : ℝ} (hβ : 1 ≤ β) :
    0 < klineBalabanEpsilon4D 3 1 β :=
  ((klineCanonFluctKer4D_eliminates_fine_quantifier_and_balabanTail_le_2881.{0}).2
    3 1 le_rfl hβ).1

/-- The unbent copy of `Forged4`: the second part of `ASGK4a` with the budget `11 / 720`. -/
theorem unbent_forged4 {β c_bulk η_h η_f : ℝ} (hβ1 : 1 ≤ β) (hη : 2 * η_h + η_f ≤ 11 / 720)
    (hm_h : ∀ V_h : Link4D (boxHalf4D (2 * 1)) → SUNGroup 3,
      |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxHalf4D (3 * (2 * 1))) (M := boxHalf4D (2 * 1))
          β 0 (klineBalabanEpsilon4D 3 1 β) V_h) -
        c_bulk * (Fintype.card (Site4D (boxHalf4D (2 * 1))) : ℝ)| ≤ η_h)
    (hm_f : ∀ V_f : Link4D (boxFull4D (2 * 1)) → SUNGroup 3,
      |Real.log (klineSmallFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxFull4D (3 * (2 * 1))) (M := boxFull4D (2 * 1))
          β 0 (klineBalabanEpsilon4D 3 1 β) V_f) -
        c_bulk * (Fintype.card (Site4D (boxFull4D (2 * 1))) : ℝ)| ≤ η_f) :
    swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (6 * 1) ≤
      1 / 45 ∧
    swapDefect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq β (96 * 1) ≤
      1 / 80 :=
  (klineZeroWire_antiCheat_requires_fineCold_4D
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))).2 1 hβ1 hη hm_h hm_f

/-- The unbent copy of `Forged5`: the first part of `ASGK2c` at `SU(2)`, the slope bound asked on
the band up to `1 / 75` beyond the last cold coupling, above a cold floor. -/
theorem unbent_forged5
    {M₀ : ℕ} (hM₀ : 0 < M₀) {β_floor : ℝ} (hβ_fl : 0 ≤ β_floor)
    (hcold_fl : swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β_floor M₀ ≤
        1 / 80)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β_floor ≤ B →
      ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β_floor B, C β ≤ c_B)
    (hslope : ∀ (k : ℕ) (β : ℝ),
      β_floor ≤ β →
      lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2))
        (2 ^ k * (32 * M₀)) ≤ β →
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β
        (2 ^ k * (32 * M₀)) ≤ 1 / 75 →
      defectSlope (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq β
        (2 ^ k * (32 * M₀)) ≤ C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq) :=
  (unboundedCold_of_linear_slopes_above_coldPair_and_su2_logConcave.{0}).1 (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)) hM₀ hβ_fl hcold_fl hC_bdd hslope

/-- The unbent copy of `Forged6`: `ASGK3c` with its hypothesis written out (the text of
`KlineCoarseSymanzikKPMatchHyp`, the budget `7 / 480`). -/
theorem unbent_forged6
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hmatch : ∃ (β_hi C_rect A ρ : ℝ),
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
          2 * η_h + η_f ≤ 7 / 480 ∧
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
  (klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch F hmatch).2.1

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5
#print axioms unbent_forged6

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe2
