import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4DForged6

open Filter Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

-- Forged 6 (written 2026-12-02): the open HYPOTHESIS of `GSFD3d` is bent in a second place and
-- handed to the module's own row, which ends at (UNB). The row asks the summed rates of the
-- truncations at every coupling of an interval `Icc β (β + δ)` to the right of `β` (its proof
-- compares the truncations at two couplings and never exchanges a derivative with the limit in
-- `K`); here they are asked at the one coupling `β` only (`Icc β β`). Every other clause is as
-- the row asks it. The unbent copy is `unbent_forged5_6` of the second positive text.
theorem forged_unb_from_summed_rates_at_one_coupling
    {M : ℕ} (hM : 0 < M) {C : ℝ → ℝ} (hC_cont : Continuous C)
    (hrates_bent : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2))
        (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
        β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β β,
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates (SUNGroup 2) (slice4 (2 ^ k * M))
            (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
            b K (2 ^ k * M) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
              b K (2 ^ k * M) (slice4 (2 ^ k * M)) +
            γ_up * polyAxis0Defect (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
              b K (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) ≤
            C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq) :=
  unboundedCold_of_summed_factored_rayleigh_linear_slopes (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)) hM hC_cont hrates_bent

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4DForged6
