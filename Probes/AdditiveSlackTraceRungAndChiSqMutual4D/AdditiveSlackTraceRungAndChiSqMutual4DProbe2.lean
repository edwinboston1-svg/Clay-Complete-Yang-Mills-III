import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
  AdditiveSlackTraceRungAndChiSqMutual4DProbe2.lean (written 2026-12-02).

  A second positive text for `AdditiveSlackTraceRungAndChiSqMutual4D`. The landing's probe
  instantiates `TRHC3a` and `TRHC3b` only; it holds no instance of the rungs `TRHC1b`, `TRHC1c`
  and of the walk `TRHC2c`, which the controls `Forged1`, `Forged2`, `Forged3` call. This text
  holds the UNBENT copies of the four controls of the landing (the same statements and the same
  explicit calls, with the hypothesis as the module's row asks it); they are also the unbent
  copies of the two controls written with this text (`Forged5`: the bar of the hypothesis on
  `swapDefect4D` in `TRHC1c`; `Forged6`: the slack of the hypothesis `hcomp_same` in `TRHC2c`).

  Nothing here proves (UNB): the rungs and the walk take their trace comparison as given.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-- The unbent copy of `Forged1`: `TRHC1b` with the slack `η_tr ≤ 1 / 800`. -/
theorem unbent_forged1
    (R : ContUnitaryRep SU2Group 2) {β β' η_tr : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N]
    (hA : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 900)
    (hη : η_tr ≤ 1 / 800)
    (hcomp : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) R β' K (2 * N) ≤
        normTrace SU2Group (slice4 N) R β K N + η_tr) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_additive_trace_slack SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β' η_tr hβ hβ' N inferInstance hA hη hcomp

/-- The unbent copy of `Forged2` (and of `Forged5`): `TRHC1c` with `η_same ≤ 7 / 100` and the
base under `1 / 900`. -/
theorem unbent_forged2
    (R : ContUnitaryRep SU2Group 2) {β β' η_same : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β')
    (N : ℕ) [NeZero N]
    (hA : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 900)
    (hη : η_same ≤ 7 / 100)
    (hcomp_same : ∀ᶠ K : ℕ in atTop,
      normTrace SU2Group (slice4 N) R β' K N ≤
        normTrace SU2Group (slice4 N) R β K N + η_same) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 9 / 800 ∧
      swapDefect4D SU2Group (charPlaq SU2Group R) β' (2 * N) ≤ 1 / 80 :=
  @swapDefect4D_rung_of_sameTime_trace_slack SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β β' η_same hβ hβ' N inferInstance hA hη hcomp_same

/-- The unbent copy of `Forged3` (and of `Forged6`): `TRHC2c` with a diverging schedule and the
slack `7 / 100`. -/
theorem unbent_forged3
    (C : CompactNonAbelianGaugeCarrier SU2Group 2) (βs : ℕ → ℝ)
    (h0 : βs 0 = 0) (hβs : ∀ j, 0 ≤ βs j) (htop : Tendsto βs atTop atTop)
    (hcomp_same : ∀ (j N : ℕ) [NeZero N],
      swapDefect4D SU2Group C.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop,
        normTrace SU2Group (slice4 N) C.rep (βs (j + 1)) K N ≤
          normTrace SU2Group (slice4 N) C.rep (βs j) K N + 7 / 100) :
    UnboundedCold (swapDefect4D SU2Group C.wilsonPlaq) :=
  @unboundedCold_of_sameTime_trace_slack_walk SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 C βs h0 hβs htop hcomp_same

/-- The unbent copy of `Forged4`: `TRHC3a` at `SU(2)` with the coupling under `1 / (430 * 2)`. -/
theorem unbent_forged4
    {β' : ℝ} (hβ'0 : 0 ≤ β') (hβ'le : β' ≤ 1 / (430 * ((2 : ℕ) : ℝ))) (m : ℕ) :
    swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
        β' (2 * (2 ^ m * 8)) ≤ 1 / 900 ∧
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
          β' (2 * (2 ^ m * 8)) ≤ 7 / 2000 :=
  @unconditional_sideUniform_dyadic_defect_from_zero (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier β' hβ'0 hβ'le m

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2

#print axioms Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2.unbent_forged1
#print axioms Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2.unbent_forged2
#print axioms Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2.unbent_forged3
#print axioms Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe2.unbent_forged4
