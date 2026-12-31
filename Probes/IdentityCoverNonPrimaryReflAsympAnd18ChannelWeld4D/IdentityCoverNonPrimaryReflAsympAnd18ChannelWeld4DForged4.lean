/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

/-!
# Forged Control 4 for `Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D`

Tests that `canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero` (`ICNR4`) rejects
weakening the non-abelian rank bound `2 ≤ n` on `SUNGroup n` to `1 ≤ n`, alongside the
compiled `SUNGroup 1` countermodel proving that the Weyl reflection-pair difference
`.curvQuad 0 1 2 3 - .curvQuad 0 2 3 1` and its `ymExpect4D` mean-square vanish
identically (`= 0`).

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

noncomputable section

/-- Compiled countermodel (`Rule 15.6` `ymExpect4D` + `SUNGroup 1` check): on `SUNGroup 1`
    (`1 ≤ 1`), every gauge configuration is trivial (`sun1_eq_one`), so the Weyl reflection-pair
    difference `.curvQuad 0 1 2 3 - .curvQuad 0 2 3 1` and its `ymExpect4D` mean-square vanish
    identically (`= 0`) for every `M : ℕ` and `β : ℝ`. -/
theorem countermodel_su1_weylDiff_identically_zero
    (M : ℕ) [NeZero M] (β : ℝ) :
    (∀ U : Link4D (cube4 M) → SUNGroup 1,
      latticeCurvQuadRaw (sunFundRep 1) 0 1 2 3 0 U -
        latticeCurvQuadRaw (sunFundRep 1) 0 2 3 1 0 U = 0) ∧
    ymExpect4D (SUNGroup 1) (fun g ↦ ((sunFundRep 1).char g).re) β (cube4 M)
      (fun U ↦ (latticeCurvQuadRaw (sunFundRep 1) 0 1 2 3 0 U -
        latticeCurvQuadRaw (sunFundRep 1) 0 2 3 1 0 U) ^ 2) = 0 := by
  have hpt : ∀ U : Link4D (cube4 M) → SUNGroup 1,
      latticeCurvQuadRaw (sunFundRep 1) 0 1 2 3 0 U -
        latticeCurvQuadRaw (sunFundRep 1) 0 2 3 1 0 U = 0 := fun U ↦ by
    have hflat : U = fun _ ↦ 1 := funext fun e ↦ sun1_eq_one (U e)
    rw [hflat]
    unfold latticeCurvQuadRaw orientedPlaqHolonomy4D
    simp only [inv_one, mul_one, sub_self, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re, neg_zero]
  refine ⟨hpt, ?_⟩
  have hsq : (fun U : Link4D (cube4 M) → SUNGroup 1 ↦
      (latticeCurvQuadRaw (sunFundRep 1) 0 1 2 3 0 U -
        latticeCurvQuadRaw (sunFundRep 1) 0 2 3 1 0 U) ^ 2) = fun _ ↦ (0 : ℝ) :=
    funext fun U ↦ by rw [hpt U]; norm_num
  rw [hsq]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 1)
    (continuous_charPlaq (SUNGroup 1) (sunFundRep 1)) β (cube4 M) 0

/-- Deliberately forged invocation: weakens `hn : 2 ≤ n` to `hn_bent : 1 ≤ n` in
    `canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero`.
    Must be rejected by the Lean kernel with `mvars=0`. -/
theorem forged4_su1_weylDiff_nonzero_refused
    (n : ℕ) (hn_bent : 1 ≤ n) (M : ℕ) (hM : 2 ≤ M) :
    canonicalReflWiredPUV (embedTag4D .scalar0pp) = 4 :=
  ((canonicalReflWiredTower4D_laws_and_sun_weylDiff_nonzero n hn_bent M hM).1
    su3IsCompactConnectedSimpleLieGroup (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))
    one_pos 2 id).1

end

end Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4DForged4
