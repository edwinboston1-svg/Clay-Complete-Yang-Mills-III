/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Forged Control 4 for `Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`

Countermodel: `UnboundedColdCouplings4D` (`AnalyticControl`) constructs an analytic function with
exponential slope `O(N^4) = O((2^k)^4)` whose `lastColdOf` converges to a finite ceiling because
`∑ 2^{-k} < ∞`, whereas `CWCS1b` requires `C β * ((k : ℝ) + 1)` (`∑ 1/(k + 1) = +∞`). Forges
weakening `(k : ℝ) + 1` to `(2 ^ k : ℝ)` in `GSFD3d`. Must fail with 1 error, 0 warnings, and
0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged4

open Filter Set
open Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

theorem forged_exponential_in_k_instead_of_linear
    (M : ℕ) (hM : 0 < M) (C : ℝ → ℝ) (hC_cont : Continuous C)
    (hrates_exp : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates SU3Group (slice4 (2 ^ k * M))
            su3IsCompactConnectedSimpleLieGroup.carrier.rep b K (2 ^ k * M) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 ^ k * M) (slice4 (2 ^ k * M)) +
            γ_up * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) ≤
            C β * ((2 : ℝ) ^ k)) :
    UnboundedCold
      (swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact @unboundedCold_of_summed_factored_rayleigh_linear_slopes
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 su3IsCompactConnectedSimpleLieGroup M hM C hC_cont hrates_exp

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged4
