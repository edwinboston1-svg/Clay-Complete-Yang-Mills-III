/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StatesOfTheWordAndLoopChannelsFromFloorsOfTheirReflectedPairsAtTheLattice4D

/-!
# The tuned tower with subtractions in its loop rows, and the end theorem of SU(2) on it

Namespace `Aperanton.TunedTowerWithLoopSubtractions4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The hypercubic tower of root 843 and its loop rows (minus a loop monomial and its 384 images
under the signed permutations; the two families of heads with their own lists); the tuned
tower of root 846 with free subtractions in its word rows and its laws
(`tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0`); the sublist mixing list of the
centred product of loop traces (`loopCenteredMix`, `closedLoop_centeredProduct_eq_combo`, root
529), which the towers of roots 540 and 720 carry in their loop rows; the reflection-wired
package of root 758; the positive factors on the loop multipliers of root 2576
(`withLoopFactors`); for
SU(2), the theorem of root 2642 on every base tower with the laws and the two rows, with the
floors of the word and loop channels.

## What it proves

1. Section 1: the action of the signed permutations on loop monomials is multiplicative, at
   the reflection of the axis 0 it is the reflection of root 758, it keeps the number of
   factors and raises the radius by at most 4; a loop monomial at the reflected cell and the
   reflected field is the reflected monomial at the cell and the field.
2. Section 2: `tunedLoopSubValid`, `expandSignedPermLoopList`, `genericLoopMix`, definitions;
   `sum_expandSignedPermLoop_eq` (the sum over an expanded list is the sum of the orbit sums),
   `sum_abs_expandSignedPermLoop_le` (its absolute coefficients, weighted, are at most
   `384 * M_s ^ p.length` times those of the list), `loopOrbitSum_cellRefl0` (THE ORBIT SUM OF
   A LOOP MONOMIAL IS INVARIANT UNDER THE REFLECTION OF THE AXIS 0),
   `closedLoopCombo_generic_eq_sum`, `genericLoopMix_length` (385 entries).
3. `loopSubTunedTower4D`, a definition: THE TUNED TOWER WITH SUBTRACTIONS IN ITS LOOP ROWS. At
   every loop monomial `p` whose row in the tuned tower is the generic one, the row is the
   orbit sum of `p` plus the orbit sums of the monomials of the valid part of a free list
   `loopSub p m`, each with its coefficient; at the heads the row is the row of the tuned
   tower. With it `loopSubTunedTower4D_loopPolyMix_of_nil` (at an empty list the row is the
   row of the tuned tower) and `tunedLoopSubValid_loopCenteredMix` (every entry of
   `loopCenteredMix` at `p` is valid at `p`).
4. `loopSubTunedTower4D_classLaws`: on the spacing of a two-loop schedule, with the couplings,
   the two stress factors and the sums of the absolute coefficients of the word and loop
   subtractions at most a constant times a power of the inverse spacing and a limit of the
   trace mixing: the tower of 3 has the polynomial bound of its multipliers, the
   reflection-wired package at the exponents `canonicalReflWiredPUV` and the limit of its
   trace mixing.
5. `withAuxLoopFactors`, a definition, with `polyBounded_withAuxLoopFactors` and
   `package_withAuxLoopFactors`: free positive factors on the multipliers of the channels of
   auxiliary loops keep the polynomial bound (factors at most a constant times a power of the
   inverse spacing) and the package.
6. `su2LoopSubTower`, a definition, and `su2LoopSubTower_classLaws`: on a cold schedule of
   SU(2), the tower of 3 at the off-diagonal stress factor `1` with the loop factors of root
   2576 and the factors of 5 has the polynomial bound, the package and the limit.
7. `su2_complete_of_cold_schedule_frequent_steps_and_channel_floors_on_loop_subtracted_tower`:
   for SU(2) on the tower of 6, the hypotheses of the theorem of root 2642 on the rows of its
   tower (the polynomial bound, the package, the limit of the trace mixing, the three
   exponents, the two rows, the bound of the loop exponents) are theorems; and
   `GroundedYangMills4D`, `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D` of
   SU(2) are inhabited from the cold schedule, the second premise, the steps of the three
   pairs, the joint excess variance, the rotation conjunct, the Ward conjunct, the floors of
   the word and loop channels, the independent families with the charge relation and the
   conjuncts of the expansion, each for this tower.

## The row

The theorem of root 2642 holds on every base tower with the laws and the two rows. The tuned
tower of root 846 has free subtractions in its word rows and the fixed loop rows of root 843,
in which every loop channel is the orbit sum of its monomial. Sections 22 and 23 of
`proofplan_1219/hb/tower_1224/CLAUSES.md` read two members that the tower statement asks of
the loop channels (the bound of the annulus conditionals at the exponent four times the
number of factors, and the linearly independent families) and argue at the desk that a tower
which meets them carries subtractions in its loop rows and factors on its loop multipliers.
The tower of 3 with the factors of 5 and of root 2576 is that tower, with its laws; on it, 7
is the theorem of root 2642. The towers of roots 540 and 720 carry in their loop rows the
sub-monomials of the centred product of the loop traces with its coefficients (root 529);
every such entry at `p` is valid at `p`, so the family of 3 holds, at `loopSub p m` that
list, the orbit sum of `p` with the orbit sums of those sub-monomials at those coefficients.

## The constant at the values its hypotheses force

The polynomial bound of the loop row of `p`: with `C_0`, `q_0` the constants of the tuned
tower at `p`, `C_s`, `q_s` those of `loopSub p`, `p_w` the exponent of `p` and
`M_s = max 1 (repDim)`: the constant
`C_0 * ℓ ^ (p_w + q_s) + 384 * M_s ^ p.length * C_s * ℓ ^ q_0` at the power
`q_0 + p_w + q_s` of the inverse spacing. For SU(2), `M_s = 2`; a list of `n` entries with
coefficients at most `c` in absolute value has `C_s = n * c` and `q_s = 0`.

## The controls

With `loopSub p m = []` the row of 3 at `p` and `m` is the row of the tuned tower
(`loopSubTunedTower4D_loopPolyMix_of_nil`). The reflection law of a generic loop row holds
with the shift `0`; at the heads it is the law of the tuned tower with its shift. The
statement of 7 is that
of the theorem of root 2642 with its tower replaced by the tower of 6 and its hypotheses on
the rows cut out, each cut line checked (generator `proofplan_1219/hb/red3/mk_nk.cjs`).

## The field it works towards

The third premise (`hfb`) for SU(2): its members on the rows of the tower are theorems for
the family of 6, whose loop rows carry free subtractions and free factors.

## Domain of the theorems

1, 2: any lattice, any group with a continuous unitary representation. 3 to 5: a compact
connected simple Lie group in the frame of the library. 6, 7: SU(2) with its defining
carrier.
-/

namespace Aperanton.TunedTowerWithLoopSubtractions4D

noncomputable section

section LoopSubtractions

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D

/-! ## Section 1. The action of the signed permutations on loop monomials -/

/-- The action of a product of two signed permutations on a loop monomial is the action of
the first after the action of the second. -/
theorem actCellClosedLoopPoly_mul_ls (g₁ g₂ : SignedPerm4) (p : ClosedLoopPoly4D) :
    actCellClosedLoopPoly (g₁ * g₂) p =
      actCellClosedLoopPoly g₁ (actCellClosedLoopPoly g₂ p) := by
  unfold actCellClosedLoopPoly
  rw [List.map_map]
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply, actCellLoopItem, mul_perm, mul_neg_apply, List.map_map,
    Prod.mk.injEq, and_true]
  refine ⟨?_, List.map_congr_left fun ⟨μ, dir⟩ _ ↦ ?_⟩
  · funext α
    simp only [Equiv.Perm.mul_apply]
    cases g₁.neg α <;> cases g₂.neg (g₁.perm α) <;> simp
  · simp only [Function.comp_apply, Prod.mk.injEq]
    have hμ : g₁.perm⁻¹ (g₂.perm⁻¹ μ) = (g₂.perm * g₁.perm)⁻¹ μ := rfl
    refine ⟨hμ.symm, ?_⟩
    rw [← hμ]
    have hgp : g₁.perm (g₁.perm⁻¹ (g₂.perm⁻¹ μ)) = g₂.perm⁻¹ μ :=
      Equiv.apply_symm_apply _ _
    rw [hgp]
    cases dir <;> cases g₁.neg (g₁.perm⁻¹ (g₂.perm⁻¹ μ)) <;>
      cases g₂.neg (g₂.perm⁻¹ μ) <;> rfl

/-- The action of the reflection of the axis 0 on a loop monomial is its reflection at the
axis 0 of root 758. -/
theorem actCellClosedLoopPoly_reflAxis0_ls (p : ClosedLoopPoly4D) :
    actCellClosedLoopPoly (reflAxis 0) p = reflClosedLoopPolyAt0 p := by
  unfold actCellClosedLoopPoly reflClosedLoopPolyAt0
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  have hp : (reflAxis 0).perm = 1 := rfl
  have hn : ∀ α : Fin 4, (reflAxis 0).neg α = decide (α = 0) := fun α ↦ by
    fin_cases α <;> rfl
  unfold actCellLoopItem
  simp only [hp, inv_one, Equiv.Perm.one_apply, hn, Prod.mk.injEq, and_true]
  refine ⟨?_, List.map_congr_left fun ⟨μ, dir⟩ _ ↦ ?_⟩
  · funext α
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  · by_cases hμ : μ = 0
    · subst hμ; cases dir <;> rfl
    · simp [icnrReflStep0, hμ]

/-- The action of a signed permutation keeps the number of factors of a loop monomial and
raises its radius by at most 4. -/
theorem actCellClosedLoopPoly_rad_ls (g : SignedPerm4) (p : ClosedLoopPoly4D) :
    (actCellClosedLoopPoly g p).length = p.length ∧
    loopPolyRadius (actCellClosedLoopPoly g p) ≤ loopPolyRadius p + 4 := by
  refine ⟨List.length_map _, ?_⟩
  induction p with
  | nil => simp [actCellClosedLoopPoly, loopPolyRadius]
  | cons it rest ih =>
      rcases it with ⟨δ, steps, useIm⟩
      change max ((∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs) +
            (actCellLoopItem g (δ, steps, useIm)).2.1.length + 1)
            (loopPolyRadius (actCellClosedLoopPoly g rest)) ≤
          max ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1) (loopPolyRadius rest) + 4
      have hlen : (actCellLoopItem g (δ, steps, useIm)).2.1.length = steps.length :=
        List.length_map _
      rw [hlen]
      have hcoord : ∀ α : Fin 4,
          ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs ≤ (δ (g.perm α)).natAbs + 1 := by
        intro α
        dsimp only [actCellLoopItem]
        cases g.neg α
        · simp
        · simp; omega
      have hsum : (∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs) ≤
          (∑ α : Fin 4, (δ α).natAbs) + 4 := by
        calc (∑ α : Fin 4, ((actCellLoopItem g (δ, steps, useIm)).1 α).natAbs)
            ≤ ∑ α : Fin 4, ((δ (g.perm α)).natAbs + 1) :=
              Finset.sum_le_sum fun α _ ↦ hcoord α
          _ = (∑ α : Fin 4, (δ (g.perm α)).natAbs) + 4 := by
              rw [Finset.sum_add_distrib]; simp
          _ = (∑ β : Fin 4, (δ β).natAbs) + 4 := by
              rw [Equiv.sum_comp g.perm fun β ↦ (δ β).natAbs]
      exact max_le
        (by have h1 := le_max_left ((∑ α : Fin 4, (δ α).natAbs) + steps.length + 1)
              (loopPolyRadius rest)
            omega)
        (ih.trans (Nat.add_le_add_right (le_max_right _ _) 4))

/-- The holonomy of a path in the reflected field is the holonomy of the reflected path from
the reflected site. -/
theorem pathHolonomy4D_refl0_ls {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (W : Link4D N → G) (z : Site4D N) (steps : List (Fin 4 × Bool)) :
    pathHolonomy4D (reflLinkConfig0 W) z steps =
      pathHolonomy4D W (reflSite0 z) (steps.map icnrReflStep0) := by
  have hstep_site : ∀ (y : Site4D N) (st : Fin 4 × Bool),
      reflSite0 (stepSite4D y st) = stepSite4D (reflSite0 y) (icnrReflStep0 st) := by
    intro y ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · change reflSite0 (y - Pi.single 0 1) = reflSite0 y + Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
      · change reflSite0 (y + Pi.single 0 1) = reflSite0 y - Pi.single 0 1
        funext ν; by_cases hν : ν = 0
        · subst hν; simp only [reflSite0, Function.update_self, Pi.sub_apply, Pi.add_apply,
            Pi.single_eq_same]; abel
        · simp [reflSite0, hν]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir <;> ext ν <;> by_cases hν : ν = 0
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
      · subst hν; simp [stepSite4D, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
      · simp [stepSite4D, reflSite0, hν]
  have hstep_link : ∀ (y : Site4D N) (st : Fin 4 × Bool),
      stepLinkElem4D (reflLinkConfig0 W) y st =
        stepLinkElem4D W (reflSite0 y) (icnrReflStep0 st) := by
    intro y ⟨μ, dir⟩
    by_cases hμ : μ = 0
    · subst hμ
      cases dir
      · let w : Site4D N := y - Pi.single 0 1
        have heq : Function.update w 0 (-w 0 - 1) = reflSite0 y := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [w]; simp [reflSite0]
          · simp [w, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, 0))⁻¹ = W (reflSite0 y, 0)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte, inv_inv]
        rw [heq]
      · let r : Site4D N := reflSite0 y - Pi.single 0 1
        have heq : Function.update y 0 (-y 0 - 1) = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; dsimp only [r]; simp [reflSite0]
          · simp [r, reflSite0, hν]
        change (reflLinkConfig0 W) (y, 0) = (W (r, 0))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]
        rw [heq]
    · have hrf : icnrReflStep0 (μ, dir) = (μ, dir) := by simp [icnrReflStep0, hμ]
      rw [hrf]
      cases dir
      · let w : Site4D N := y - Pi.single μ 1
        let r : Site4D N := reflSite0 y - Pi.single μ 1
        have heq : reflSite0 w = r := by
          ext ν; by_cases hν : ν = 0
          · subst hν; simp [w, r, reflSite0, Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [w, r, reflSite0, hν]
        change ((reflLinkConfig0 W) (w, μ))⁻¹ = (W (r, μ))⁻¹
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
        rw [heq]
      · change (reflLinkConfig0 W) (y, μ) = W (reflSite0 y, μ)
        simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]
  induction steps generalizing z with
  | nil => rfl
  | cons st rest ih =>
      simp only [List.map_cons, pathHolonomy4D]
      rw [hstep_link z st, ih (stepSite4D z st), hstep_site z st]

/-- A loop monomial at the reflected cell and the reflected field is the reflected loop
monomial at the cell and the field. -/
theorem closedLoopMonomial_cellRefl0_ls
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial R p (cellRefl0 x) (reflLinkConfig0 U) =
      closedLoopMonomial R (reflClosedLoopPolyAt0 p) x U := by
  have hdisp : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) =
        Function.update (netLoopDisp4D steps) 0 (-(netLoopDisp4D steps 0)) := by
    intro steps; induction steps with
    | nil =>
        funext ν; by_cases hν : ν = 0 <;> simp [netLoopDisp4D, hν]
    | cons st rest ih =>
        rcases st with ⟨μ, dir⟩
        simp only [List.map_cons, netLoopDisp4D, ih]
        by_cases hμ : μ = 0
        · subst hμ
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
          · subst hν; simp [icnrReflStep0]; ring
          · simp [icnrReflStep0, hν]
        · simp only [icnrReflStep0, hμ, ↓reduceIte]
          cases dir <;> funext ν <;> by_cases hν : ν = 0
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
          · subst hν; simp [Pi.single_eq_of_ne (Ne.symm hμ)]
          · simp [hν]
  have hdisp_iff : ∀ steps : List (Fin 4 × Bool),
      netLoopDisp4D (steps.map icnrReflStep0) = 0 ↔ netLoopDisp4D steps = 0 := by
    intro steps; rw [hdisp steps]
    constructor
    · intro h
      funext ν; have hν := congrFun h ν
      by_cases h0 : ν = 0
      · subst h0; simpa using hν
      · simpa [h0] using hν
    · intro h; rw [h]; funext ν; by_cases h0 : ν = 0 <;> simp [h0]
  unfold closedLoopMonomial reflClosedLoopPolyAt0
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨δ, steps, useIm⟩ _ ↦ ?_
  simp only [Function.comp_apply]
  unfold closedLoopTraceObs
  have hsite : reflSite0 (cellRefl0 x + idxSite N δ) =
      x + idxSite N (Function.update δ 0 (1 - δ 0)) := by
    ext ν; by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, cellRefl0, idxSite, Function.update_self, Pi.add_apply,
        Int.cast_sub, Int.cast_one]
      ring
    · simp [reflSite0, cellRefl0, idxSite, hν]
  by_cases hd0 : netLoopDisp4D steps = 0
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) = 0 := (hdisp_iff steps).mpr hd0
    simp only [hd0, hd0', ↓reduceIte, pathHolonomy4D_refl0_ls, hsite]
  · have hd0' : netLoopDisp4D (steps.map icnrReflStep0) ≠ 0 := mt (hdisp_iff steps).mp hd0
    simp only [hd0, hd0', ↓reduceIte]

/-! ## Section 2. Subtraction lists of loop monomials and their orbit sums -/

/-- The signed permutations of four axes are 384. -/
theorem card_signedPerm4_eq : Fintype.card SignedPerm4 = 384 := by
  rw [Fintype.card_congr
    { toFun := fun g : SignedPerm4 ↦ (g.perm, g.neg)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  decide

/-- The sum of a constant over a list is the length of the list times the constant. -/
theorem sum_map_const_eq_length_mul {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ ↦ c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      ring

/-- The sum of a nonnegative function over a filtered list is at most its sum over the
list. -/
theorem sum_filter_map_le {α : Type*} (p : α → Bool) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (l : List α) :
    (((l.filter p).map f).sum) ≤ ((l.map f).sum) := by
  induction l with
  | nil => simp
  | cons x rest ih =>
      simp only [List.filter, List.map_cons, List.sum_cons]
      cases p x
      · linarith [hf x]
      · simp only [List.map_cons, List.sum_cons]; linarith

/-- The valid part of a subtraction list at a loop monomial `p`: the entries whose monomial has
at most the number of factors of `p` and at most its radius. -/
def tunedLoopSubValid (p : ClosedLoopPoly4D) (l : List (ℝ × ClosedLoopPoly4D)) :
    List (ℝ × ClosedLoopPoly4D) :=
  l.filter fun r ↦ decide (r.2.length ≤ p.length ∧ loopPolyRadius r.2 ≤ loopPolyRadius p)

/-- Every entry `(c, u)` of a list replaced by the 384 entries `(c, g · u)`, `g` a signed
permutation acting on the cell. -/
def expandSignedPermLoopList :
    List (ℝ × ClosedLoopPoly4D) → List (ℝ × ClosedLoopPoly4D)
  | [] => []
  | r :: rest =>
      ((Finset.univ : Finset SignedPerm4).toList.map
        fun g ↦ (r.1, actCellClosedLoopPoly g r.2)) ++ expandSignedPermLoopList rest

/-- An entry of an expanded list is the image of an entry of the list under a signed
permutation. -/
theorem mem_expandSignedPermLoopList
    {l : List (ℝ × ClosedLoopPoly4D)} {q : ℝ × ClosedLoopPoly4D}
    (hq : q ∈ expandSignedPermLoopList l) :
    ∃ r ∈ l, ∃ g : SignedPerm4, q = (r.1, actCellClosedLoopPoly g r.2) := by
  induction l with
  | nil => cases hq
  | cons r rest ih =>
      simp only [expandSignedPermLoopList, List.mem_append, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨g, hg⟩ | hrest
      · exact ⟨r, List.mem_cons_self, g, hg.symm⟩
      · obtain ⟨r', hr', g, hq'⟩ := ih hrest
        exact ⟨r', List.mem_cons_of_mem r hr', g, hq'⟩

/-- **The sum over an expanded list is the sum of the orbit sums.** -/
theorem sum_expandSignedPermLoop_eq
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (l : List (ℝ × ClosedLoopPoly4D))
    (x : Site4D N) (U : Link4D N → G) :
    ((expandSignedPermLoopList l).map fun q ↦ q.1 * closedLoopMonomial R q.2 x U).sum =
      (l.map fun r ↦ r.1 *
        ∑ g : SignedPerm4, closedLoopMonomial R (actCellClosedLoopPoly g r.2) x U).sum := by
  have hmul : ∀ (c : ℝ) (u : ClosedLoopPoly4D) (L_g : List SignedPerm4),
      ((L_g.map fun g ↦ (c, actCellClosedLoopPoly g u)).map
        fun q ↦ q.1 * closedLoopMonomial R q.2 x U).sum =
      c * (L_g.map fun g ↦ closedLoopMonomial R (actCellClosedLoopPoly g u) x U).sum := by
    intro c u L_g
    induction L_g with
    | nil => simp
    | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        ring
  have horbit_eq : ∀ (c : ℝ) (u : ClosedLoopPoly4D),
      (((Finset.univ : Finset SignedPerm4).toList.map
          fun g ↦ (c, actCellClosedLoopPoly g u)).map
        fun q ↦ q.1 * closedLoopMonomial R q.2 x U).sum =
      c * ∑ g : SignedPerm4, closedLoopMonomial R (actCellClosedLoopPoly g u) x U := by
    intro c u
    rw [hmul c u, Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
      (fun g ↦ closedLoopMonomial R (actCellClosedLoopPoly g u) x U)]
  induction l with
  | nil => rfl
  | cons r rest ih =>
      simp only [expandSignedPermLoopList, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, horbit_eq r.1 r.2, ih]

/-- **The sum of the absolute coefficients of an expanded list**, each weighted by a power of
`M_s ≥ 1` at the number of factors of its monomial, is at most `384 * M_s ^ p.length` times
the sum of the absolute coefficients of the list, when the monomials of the list have at
most the number of factors of `p`. -/
theorem sum_abs_expandSignedPermLoop_le
    {M_s : ℝ} (hMs1 : 1 ≤ M_s) {p : ClosedLoopPoly4D}
    (l : List (ℝ × ClosedLoopPoly4D))
    (hlen : ∀ r ∈ l, r.2.length ≤ p.length) :
    (((expandSignedPermLoopList l).map fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
      384 * M_s ^ p.length * ((l.map fun r ↦ |r.1|).sum) := by
  have hcard384 : ((Finset.univ : Finset SignedPerm4).toList.length : ℝ) = 384 := by
    rw [Finset.length_toList, Finset.card_univ, card_signedPerm4_eq]
    norm_num
  induction l with
  | nil => simp [expandSignedPermLoopList]
  | cons r rest ih =>
      simp only [expandSignedPermLoopList, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      have hr_len : r.2.length ≤ p.length := hlen r List.mem_cons_self
      have hpow_le : M_s ^ r.2.length ≤ M_s ^ p.length :=
        pow_le_pow_right₀ hMs1 hr_len
      have horb_le : ((((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (r.1, actCellClosedLoopPoly g r.2)).map
            fun q ↦ |q.1| * M_s ^ q.2.length).sum) ≤
          384 * M_s ^ p.length * |r.1| := by
        have hmap_const : (((Finset.univ : Finset SignedPerm4).toList.map
              fun g ↦ (r.1, actCellClosedLoopPoly g r.2)).map
            fun q ↦ |q.1| * M_s ^ q.2.length) =
            (Finset.univ : Finset SignedPerm4).toList.map
              (fun _ ↦ |r.1| * M_s ^ r.2.length) := by
          rw [List.map_map]
          refine List.map_congr_left fun g _ ↦ ?_
          dsimp only [Function.comp_apply]
          rw [(actCellClosedLoopPoly_rad_ls g r.2).1]
        rw [hmap_const, sum_map_const_eq_length_mul, hcard384]
        have hm := mul_le_mul_of_nonneg_left hpow_le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 384) (abs_nonneg r.1))
        linarith
      have ih' := ih fun r' hr' ↦ hlen r' (List.mem_cons_of_mem r hr')
      linarith

/-- **THE ORBIT SUM OF A LOOP MONOMIAL IS INVARIANT UNDER THE REFLECTION OF THE AXIS 0.** The sum
of a loop monomial over its 384 images under the signed permutations, at the reflected cell
and the reflected field, is the same sum at the cell and the field. -/
theorem loopOrbitSum_cellRefl0
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (u : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) :
    (∑ g : SignedPerm4,
        closedLoopMonomial R (actCellClosedLoopPoly g u) (cellRefl0 x) (reflLinkConfig0 U)) =
      ∑ g : SignedPerm4, closedLoopMonomial R (actCellClosedLoopPoly g u) x U := by
  have hpt : ∀ g : SignedPerm4,
      closedLoopMonomial R (actCellClosedLoopPoly g u) (cellRefl0 x) (reflLinkConfig0 U) =
        closedLoopMonomial R (actCellClosedLoopPoly (reflAxis 0 * g) u) x U := by
    intro g
    rw [closedLoopMonomial_cellRefl0_ls, ← actCellClosedLoopPoly_reflAxis0_ls,
      ← actCellClosedLoopPoly_mul_ls]
  simp_rw [hpt]
  exact Equiv.sum_comp (Equiv.mulLeft (reflAxis 0))
    (fun g : SignedPerm4 ↦ closedLoopMonomial R (actCellClosedLoopPoly g u) x U)

/-- The mixing list of the hypercubic tower of root 843 at a loop monomial that is no head:
minus the monomial, and its 384 images under the signed permutations. -/
def genericLoopMix (p : ClosedLoopPoly4D) : List (ℝ × ClosedLoopPoly4D) :=
  (-1, p) ::
    ((Finset.univ : Finset SignedPerm4).toList.map fun g ↦ (1, actCellClosedLoopPoly g p))

/-- The loop combination with the generic mixing list is the orbit sum of the monomial. -/
theorem closedLoopCombo_generic_eq_sum
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D)
    (x : Site4D N) (U : Link4D N → G) :
    closedLoopMonomial R p x U +
        ((genericLoopMix p).map fun q ↦ q.1 * closedLoopMonomial R q.2 x U).sum =
      ∑ g : SignedPerm4, closedLoopMonomial R (actCellClosedLoopPoly g p) x U := by
  unfold genericLoopMix
  simp only [List.map_cons, List.map_map, Function.comp_def, one_mul, List.sum_cons,
    neg_one_mul, add_neg_cancel_left]
  rw [← Finset.sum_map_toList (Finset.univ : Finset SignedPerm4)
    (fun g ↦ closedLoopMonomial R (actCellClosedLoopPoly g p) x U)]

/-- The generic mixing list has 385 entries. -/
theorem genericLoopMix_length (p : ClosedLoopPoly4D) : (genericLoopMix p).length = 385 := by
  have h : ((Finset.univ : Finset SignedPerm4).toList).length = 384 := by
    rw [Finset.length_toList, Finset.card_univ, card_signedPerm4_eq]
  have h2 : (genericLoopMix p).length =
      ((Finset.univ : Finset SignedPerm4).toList).length + 1 := by
    unfold genericLoopMix
    rw [List.length_cons, List.length_map]
  omega

/-! ## Section 3. The tuned tower with subtractions in its loop rows, and its laws -/

open scoped Classical in
/-- **THE TUNED TOWER WITH SUBTRACTIONS IN ITS LOOP ROWS.** The tuned tower of root 846 with, at
every loop monomial `p` whose mixing list in it is the generic one (minus the monomial and its
384 images), the valid part of the list `loopSub p m` appended, expanded over the signed
permutations: the row of `p` is then the orbit sum of `p` plus the orbit sums of the monomials
of `loopSub p m` with their coefficients. At a monomial with another mixing list (the two
families of heads of the package) the row is the row of the tuned tower. Every other field is
the field of the tuned tower. -/
def loopSubTunedTower4D
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m) : CurvatureRenormTower4D :=
  let T0 := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
    ha_pos hβ_pos hzd_pos hzo_pos
  { T0 with
    loopPolyMix := fun p m ↦
      T0.loopPolyMix p m ++
        (if T0.loopPolyMix p 0 = genericLoopMix p then
          expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else [])
    hLoopPolyMix_rad := fun p m q hq ↦ by
      rcases List.mem_append.mp hq with h0 | h1
      · exact T0.hLoopPolyMix_rad p m q h0
      · split_ifs at h1 with hgen
        · obtain ⟨r, hr, g, rfl⟩ := mem_expandSignedPermLoopList h1
          have hval : r.2.length ≤ p.length ∧ loopPolyRadius r.2 ≤ loopPolyRadius p :=
            of_decide_eq_true (List.mem_filter.mp hr).2
          change loopPolyRadius (actCellClosedLoopPoly g r.2) ≤ max 12 (loopPolyRadius p + 4)
          exact ((actCellClosedLoopPoly_rad_ls g r.2).2.trans
            (Nat.add_le_add_right hval.2 4)).trans (le_max_right 12 _)
        · cases h1 }

open scoped Classical in
/-- **Control: at an empty list of loop subtractions the loop row is the row of the tuned
tower.** -/
theorem loopSubTunedTower4D_loopPolyMix_of_nil
    (a_lat β_G z_diag z_off z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ha_pos : ∀ m : ℕ, 0 < a_lat m) (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (p : ClosedLoopPoly4D) (m : ℕ) (h : loopSub p m = []) :
    (loopSubTunedTower4D a_lat β_G z_diag z_off z_tr polySub loopSub
        ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m =
      (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
        ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m := by
  have hrow : (loopSubTunedTower4D a_lat β_G z_diag z_off z_tr polySub loopSub
        ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m =
      (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
          ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p m ++
        (if (tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
              ha_pos hβ_pos hzd_pos hzo_pos).loopPolyMix p 0 = genericLoopMix p then
          expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else []) := rfl
  rw [hrow, h]
  split_ifs
  · simp [tunedLoopSubValid, expandSignedPermLoopList]
  · simp

/-- **The sublist mixing list of the centred product of loop traces of root 529 is valid at its
monomial**: the filter of the valid part keeps every entry of `loopCenteredMix` at `p`. -/
theorem tunedLoopSubValid_loopCenteredMix
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d) (p : ClosedLoopPoly4D) :
    tunedLoopSubValid p (loopCenteredMix G s β N R p) = loopCenteredMix G s β N R p := by
  unfold tunedLoopSubValid
  refine List.filter_eq_self.mpr fun q hq ↦ ?_
  have h := (closedLoop_centeredProduct_eq_combo G s β N R p).2 q hq
  exact decide_eq_true ⟨h.2.2.1, h.2.2.2.1⟩


open scoped Classical in
/-- **THE LAWS OF THE CLASS FOR THE TUNED TOWER WITH SUBTRACTIONS IN ITS LOOP ROWS.** On the
spacing of a two-loop schedule: when the couplings, the two stress factors and the sums of the
absolute coefficients of the word subtractions and of the loop subtractions are at most a
constant times a power of the inverse spacing, and the trace mixing has a limit, the tuned
tower with subtractions in its loop rows has the polynomial bound of its multipliers, the
reflection-wired package of root 758 at the exponents `canonicalReflWiredPUV`, and the limit
of its trace mixing. -/
theorem loopSubTunedTower4D_classLaws
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_G z_diag z_off z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |β_G m| ≤ C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_o)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s) :
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let T := loopSubTunedTower4D (twoLoopSpacing ℓ_conf M₁)
      β_G z_diag z_off z_tr polySub loopSub ha_pos hβ_pos hzd_pos hzo_pos
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) T ∧
    IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) T canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
  intro ha_pos T
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hsp := twoLoopSpacing_properties hℓ hM₁
  obtain ⟨hpoly0, hwired0, htr0, -⟩ :=
    tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L F_faith hℓ M₁ K
      β_G z_diag z_off z_tr polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly hzd_poly hzo_poly
      hsub_poly
  set a_lat := twoLoopSpacing ℓ_conf M₁
  set T0 := tunedHypercubicReflWiredTower4D a_lat β_G z_diag z_off z_tr polySub
    ha_pos hβ_pos hzd_pos hzo_pos
  have hM1_ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  have hone_le_inv : ∀ m : ℕ, 1 ≤ ℓ_conf * (a_lat m)⁻¹ := fun m ↦ by
    change 1 ≤ ℓ_conf * (twoLoopSpacing ℓ_conf M₁ m)⁻¹
    unfold twoLoopSpacing
    rw [inv_div, mul_div_cancel₀ _ hℓ.ne']
    unfold dyadicConfBase
    push_cast
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hpow_le_inv : ∀ (q : ℕ) (m : ℕ), 1 ≤ ℓ_conf ^ q * (a_lat m)⁻¹ ^ q :=
    fun q m ↦ by
      rw [← mul_pow]
      exact one_le_pow₀ (hone_le_inv m)
  have hmixT : ∀ (p : ClosedLoopPoly4D) (m : ℕ), T.loopPolyMix p m =
      T0.loopPolyMix p m ++
        (if T0.loopPolyMix p 0 = genericLoopMix p then
          expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else []) :=
    fun _ _ ↦ rfl
  have hpoly_T : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F a_lat T := by
    refine ⟨hpoly0.1, hpoly0.2.1, hpoly0.2.2.1, hpoly0.2.2.2.1, hpoly0.2.2.2.2.1,
      fun p ↦ ?_, hpoly0.2.2.2.2.2.2⟩
    obtain ⟨C_0, q_0, hC0_nn, h0_bd⟩ := hpoly0.2.2.2.2.2.1 p
    obtain ⟨C_s, q_s, hCs_nn, hs_bd⟩ := hloopsub_poly p
    let p_w : ℕ := canonicalReflWiredPUV (embedLoopPoly4D p)
    set M_s : ℝ := max 1 (L.repDim : ℝ)
    have hMs1 : 1 ≤ M_s := le_max_left 1 _
    let C_tot : ℝ := C_0 * ℓ_conf ^ (p_w + q_s) +
      384 * M_s ^ p.length * C_s * ℓ_conf ^ q_0
    have hCtot_nn : 0 ≤ C_tot := by
      dsimp only [C_tot]
      have h1 : 0 ≤ M_s ^ p.length := pow_nonneg (zero_le_one.trans hMs1) _
      positivity
    refine ⟨C_tot, q_0 + p_w + q_s, hCtot_nn, fun m ↦ ?_⟩
    have hZ_abs : |T0.Z_loopPoly p m| = (a_lat m)⁻¹ ^ p_w :=
      abs_of_pos (pow_pos (inv_pos.mpr (hsp.1 m)) p_w)
    have hZ_nn : 0 ≤ (a_lat m)⁻¹ ^ p_w := (pow_pos (inv_pos.mpr (hsp.1 m)) p_w).le
    have hsub_le : ((((if T0.loopPolyMix p 0 = genericLoopMix p then
            expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else []).map
          fun q ↦ |q.1| * M_s ^ q.2.length)).sum) ≤
        (384 * M_s ^ p.length * C_s) * (a_lat m)⁻¹ ^ q_s := by
      have h1 : 0 ≤ 384 * M_s ^ p.length :=
        mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hMs1) _)
      split_ifs with hgen
      · have hlen_v : ∀ r ∈ tunedLoopSubValid p (loopSub p m),
            r.2.length ≤ p.length := fun r hr ↦
          (of_decide_eq_true (List.mem_filter.mp hr).2).1
        have hexp_le := sum_abs_expandSignedPermLoop_le hMs1
          (tunedLoopSubValid p (loopSub p m)) hlen_v
        have hfilt_le := sum_filter_map_le
          (fun r : ℝ × ClosedLoopPoly4D ↦
            decide (r.2.length ≤ p.length ∧ loopPolyRadius r.2 ≤ loopPolyRadius p))
          (fun r ↦ |r.1|) (fun r ↦ abs_nonneg r.1) (loopSub p m)
        have h2 := mul_le_mul_of_nonneg_left (hfilt_le.trans (hs_bd m)) h1
        have h3 := hexp_le.trans h2
        linarith
      · have h0 : (0 : ℝ) ≤ (384 * M_s ^ p.length * C_s) * (a_lat m)⁻¹ ^ q_s :=
          mul_nonneg (mul_nonneg h1 hCs_nn) (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_s)
        simpa using h0
    have hsplit : |T.Z_loopPoly p m| *
          (M_s ^ p.length +
            (((T.loopPolyMix p m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) =
        |T0.Z_loopPoly p m| *
          (M_s ^ p.length +
            (((T0.loopPolyMix p m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) +
        (a_lat m)⁻¹ ^ p_w *
          ((((if T0.loopPolyMix p 0 = genericLoopMix p then
              expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else []).map
            fun q ↦ |q.1| * M_s ^ q.2.length)).sum) := by
      rw [hmixT p m, List.map_append, List.sum_append]
      change |T0.Z_loopPoly p m| * _ = _
      rw [hZ_abs]
      ring
    rw [hsplit]
    have hterm1 : |T0.Z_loopPoly p m| *
          (M_s ^ p.length +
            (((T0.loopPolyMix p m).map fun q ↦ |q.1| * M_s ^ q.2.length).sum)) ≤
        (C_0 * ℓ_conf ^ (p_w + q_s)) * (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
      have hb0 := h0_bd m
      have hp1 := hpow_le_inv (p_w + q_s) m
      have hnn0 : 0 ≤ C_0 * (a_lat m)⁻¹ ^ q_0 :=
        mul_nonneg hC0_nn (pow_nonneg (inv_nonneg.mpr (hsp.1 m).le) q_0)
      have hm := mul_le_mul_of_nonneg_left hp1 hnn0
      rw [mul_one] at hm
      have halg : (C_0 * (a_lat m)⁻¹ ^ q_0) *
            (ℓ_conf ^ (p_w + q_s) * (a_lat m)⁻¹ ^ (p_w + q_s)) =
          (C_0 * ℓ_conf ^ (p_w + q_s)) * (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
        simp only [pow_add]; ring
      linarith
    have hterm2 : (a_lat m)⁻¹ ^ p_w *
          ((((if T0.loopPolyMix p 0 = genericLoopMix p then
              expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) else []).map
            fun q ↦ |q.1| * M_s ^ q.2.length)).sum) ≤
        (384 * M_s ^ p.length * C_s * ℓ_conf ^ q_0) *
          (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
      have hm1 := mul_le_mul_of_nonneg_left hsub_le hZ_nn
      have hp2 := hpow_le_inv q_0 m
      have hnn2 : 0 ≤ (a_lat m)⁻¹ ^ p_w *
          ((384 * M_s ^ p.length * C_s) * (a_lat m)⁻¹ ^ q_s) := by
        have h1 : 0 ≤ M_s ^ p.length := pow_nonneg (zero_le_one.trans hMs1) _
        have ha_pos' : 0 < a_lat m := hsp.1 m
        positivity
      have hm2 := mul_le_mul_of_nonneg_left hp2 hnn2
      rw [mul_one] at hm2
      have halg : ((a_lat m)⁻¹ ^ p_w *
            ((384 * M_s ^ p.length * C_s) * (a_lat m)⁻¹ ^ q_s)) *
            (ℓ_conf ^ q_0 * (a_lat m)⁻¹ ^ q_0) =
          (384 * M_s ^ p.length * C_s * ℓ_conf ^ q_0) *
            (a_lat m)⁻¹ ^ (q_0 + p_w + q_s) := by
        rw [pow_add, pow_add]; ring
      linarith
    dsimp only [C_tot]
    linarith
  have hheads_f8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
      ¬(T0.loopPolyMix (figEightHead a b c d') 0 = genericLoopMix (figEightHead a b c d')) := by
    intro a b c d' ha hb hc hd h
    rw [hwired0.hfig8_mix a b c d' ha hb hc hd 0] at h
    have hl := congrArg List.length h
    rw [genericLoopMix_length] at hl
    have h3 : (figEightMix a b c d').length = 3 := rfl
    omega
  have hheads_em : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
      ¬(T0.loopPolyMix (emCovDerivHead j k l) 0 = genericLoopMix (emCovDerivHead j k l)) := by
    intro j k l hj hk hl' h
    rw [hwired0.hem_mix j k l hj hk hl' 0] at h
    have hl := congrArg List.length h
    rw [genericLoopMix_length] at hl
    have h7 : (emCovDerivMix j k l).length = 7 := rfl
    omega
  obtain ⟨v0, hv0⟩ := hwired0.hinr_shift_refl
  have hwired_T : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K a_lat
      T canonicalReflWiredPUV nonTagBijectiveEmbed :=
    { hp_curv_eq := hwired0.hp_curv_eq
      hcurv_bare_bdd := hwired0.hcurv_bare_bdd
      hmix_parity := hwired0.hmix_parity
      hfig8_mix := fun a b c d' ha hb hc hd m ↦ by
        rw [hmixT]
        simp only [hheads_f8 a b c d' ha hb hc hd, ↓reduceIte, List.append_nil]
        exact hwired0.hfig8_mix a b c d' ha hb hc hd m
      hp_fig8 := hwired0.hp_fig8
      hfig8_bare_lo := hwired0.hfig8_bare_lo
      hem_mix := fun j k l hj hk hl m ↦ by
        rw [hmixT]
        simp only [hheads_em j k l hj hk hl, ↓reduceIte, List.append_nil]
        exact hwired0.hem_mix j k l hj hk hl m
      hp_em := hwired0.hp_em
      hem_bare_lo := hwired0.hem_bare_lo
      hinr_shift_refl := by
        refine ⟨Sum.elim (fun w ↦ v0 (Sum.inl w))
          (Sum.elim
            (fun p ↦ if T0.loopPolyMix p 0 = genericLoopMix p then 0
              else v0 (Sum.inr (Sum.inl p)))
            (fun p ↦ v0 (Sum.inr (Sum.inr p)))), fun s ↦ ?_⟩
        rcases s with w | (p | p)
        · refine (hv0 (Sum.inl w)).mono fun m hm x U ↦ ?_
          exact hm x U
        · by_cases hgen : T0.loopPolyMix p 0 = genericLoopMix p
          · refine Eventually.of_forall fun m x U ↦ ?_
            have hsgn : kroneckerThetaSign nonTagBijectiveEmbed
                (Sum.inr (Sum.inr (Sum.inl p))) = 1 :=
              fullThetaSign4D_inr (Sum.inr (Sum.inl p))
            have hv : (if T0.loopPolyMix p 0 = genericLoopMix p then (0 : Fin 4 → ℤ)
                else v0 (Sum.inr (Sum.inl p))) = 0 := by
              simp only [hgen, ↓reduceIte]
            have hidx0 : idxSite (cube4 (twoLoopTorusSide M₁ K m)) 0 = 0 :=
              funext fun _ ↦ by simp [idxSite]
            have hcombo : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
                (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
                icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m y W =
                  (∑ g : SignedPerm4,
                    closedLoopMonomial L.carrier.rep (actCellClosedLoopPoly g p) y W) +
                  ((tunedLoopSubValid p (loopSub p m)).map fun r ↦ r.1 *
                    ∑ g : SignedPerm4,
                      closedLoopMonomial L.carrier.rep
                        (actCellClosedLoopPoly g r.2) y W).sum := by
              intro y W
              have hm0 : T0.loopPolyMix p m = genericLoopMix p := hgen
              have hmix : T.loopPolyMix p m = genericLoopMix p ++
                  expandSignedPermLoopList (tunedLoopSubValid p (loopSub p m)) := by
                rw [hmixT, hm0]
                simp only [hgen, ↓reduceIte]
              change closedLoopPolyCombo L.carrier.rep p (T.loopPolyMix p m) y W = _
              rw [hmix]
              unfold closedLoopPolyCombo
              rw [List.map_append, List.sum_append, ← add_assoc,
                sum_expandSignedPermLoop_eq, closedLoopCombo_generic_eq_sum]
            change kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inr (Sum.inl p))) *
                icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m
                  (cellRefl0 x) (reflLinkConfig0 U) =
              icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m
                (x + idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (if T0.loopPolyMix p 0 = genericLoopMix p then (0 : Fin 4 → ℤ)
                    else v0 (Sum.inr (Sum.inl p)))) U
            rw [hsgn, one_mul, hv, hidx0, add_zero, hcombo, hcombo, loopOrbitSum_cellRefl0]
            congr 1
            refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
            rw [loopOrbitSum_cellRefl0]
          · refine (hv0 (Sum.inr (Sum.inl p))).mono fun m hm x U ↦ ?_
            have hic : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
                (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
                icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m y W =
                  icnrInrCombo L.carrier F_faith.rep T0 (Sum.inr (Sum.inl p)) m y W := by
              intro y W
              change closedLoopPolyCombo L.carrier.rep p (T.loopPolyMix p m) y W =
                closedLoopPolyCombo L.carrier.rep p (T0.loopPolyMix p m) y W
              rw [hmixT]
              simp only [hgen, ↓reduceIte, List.append_nil]
            have hv : (if T0.loopPolyMix p 0 = genericLoopMix p then (0 : Fin 4 → ℤ)
                else v0 (Sum.inr (Sum.inl p))) = v0 (Sum.inr (Sum.inl p)) := by
              simp only [hgen, ↓reduceIte]
            change kroneckerThetaSign nonTagBijectiveEmbed (Sum.inr (Sum.inr (Sum.inl p))) *
                icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m
                  (cellRefl0 x) (reflLinkConfig0 U) =
              icnrInrCombo L.carrier F_faith.rep T (Sum.inr (Sum.inl p)) m
                (x + idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (if T0.loopPolyMix p 0 = genericLoopMix p then (0 : Fin 4 → ℤ)
                    else v0 (Sum.inr (Sum.inl p)))) U
            rw [hic, hic, hv]
            exact hm x U
        · refine (hv0 (Sum.inr (Sum.inr p))).mono fun m hm x U ↦ ?_
          exact hm x U }
  exact ⟨hpoly_T, hwired_T, htr0⟩

/-! ## Section 4. Positive factors on the multipliers of the auxiliary loops -/

/-- **The tower `T` with a free positive factor on the multiplier of every channel of
auxiliary loops**: the multiplier of the monomial `p` at the rung `m` is `ζA p m` times the
multiplier of `T`. Every other field is the field of `T`. -/
def withAuxLoopFactors (T : CurvatureRenormTower4D) (ζA : ClosedLoopPoly4D → ℕ → ℝ)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m) : CurvatureRenormTower4D :=
  { T with
    Z_auxLoop := fun p m ↦ ζA p m * T.Z_auxLoop p m
    hZ_auxLoop_pos := fun p m ↦ mul_pos (hζA p m) (T.hZ_auxLoop_pos p m) }

/-- **The polynomial bound of the multipliers after a change of the factors of the auxiliary
loops.** On a positive spacing: a tower with the polynomial bound of its multipliers keeps it
when every factor is at most a constant times a power of the inverse spacing. -/
theorem polyBounded_withAuxLoopFactors
    {s1 : ℝ} {d_rep d_aux : ℕ} {a_lat : ℕ → ℝ} {T : CurvatureRenormTower4D}
    (hp : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    (ha : ∀ m : ℕ, 0 < a_lat m)
    (ζA : ClosedLoopPoly4D → ℕ → ℝ) (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
    (hζ_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζA p m ≤ C * (a_lat m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat (withAuxLoopFactors T ζA hζA) := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, fun p ↦ ?_⟩
  obtain ⟨C₁, q₁, hC₁, h₁⟩ := hp.2.2.2.2.2.2 p
  obtain ⟨C₂, q₂, hC₂, h₂⟩ := hζ_poly p
  refine ⟨C₂ * C₁, q₂ + q₁, mul_nonneg hC₂ hC₁, fun m ↦ ?_⟩
  have hpos : 0 < ζA p m := hζA p m
  have hZ : |(withAuxLoopFactors T ζA hζA).Z_auxLoop p m| = ζA p m * |T.Z_auxLoop p m| := by
    change |ζA p m * T.Z_auxLoop p m| = _
    rw [abs_mul, abs_of_pos hpos]
  rw [hZ, mul_assoc (ζA p m)]
  refine (mul_le_mul_of_nonneg_left (h₁ m) hpos.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (h₂ m)
    (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.mpr (ha m).le) q₁))).trans (le_of_eq ?_)
  rw [pow_add]
  ring

/-- **The reflection-wired package after a change of the factors of the auxiliary loops.** The
package reads no multiplier of auxiliary loops, and the combinations of the channels do not
read the multipliers. -/
theorem package_withAuxLoopFactors
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat : ℕ → ℝ}
    {T : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat T p_uv higherEmbed)
    (ζA : ClosedLoopPoly4D → ℕ → ℝ) (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m) :
    IsReflWiredRenormPackage4D C R_aux M₁ K a_lat (withAuxLoopFactors T ζA hζA) p_uv
      higherEmbed :=
  { hp_curv_eq := hw.hp_curv_eq
    hcurv_bare_bdd := hw.hcurv_bare_bdd
    hmix_parity := hw.hmix_parity
    hfig8_mix := hw.hfig8_mix
    hp_fig8 := hw.hp_fig8
    hfig8_bare_lo := hw.hfig8_bare_lo
    hem_mix := hw.hem_mix
    hp_em := hw.hp_em
    hem_bare_lo := hw.hem_bare_lo
    hinr_shift_refl := by
      obtain ⟨v, hv⟩ := hw.hinr_shift_refl
      refine ⟨v, fun s ↦ (hv s).mono fun m hm x U ↦ ?_⟩
      have e : ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          icnrInrCombo C R_aux (withAuxLoopFactors T ζA hζA) s m y W =
            icnrInrCombo C R_aux T s m y W := by
        intro y W
        rcases s with w | (p | p) <;> rfl
      rw [e (cellRefl0 x) (reflLinkConfig0 U), e]
      exact hm x U }

end LoopSubtractions

section EndTheorem

set_option autoImplicit false
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

/-! ## Section 5. The end theorem of SU(2) on the tuned tower with subtractions in its loop rows -/

/-- **THE TOWER OF SU(2) WITH SUBTRACTIONS IN ITS LOOP ROWS AND FACTORS ON ITS LOOP MULTIPLIERS.**
On the spacing and the couplings of the two-loop schedule of a cold schedule of SU(2): the
tuned tower of root 846 with the diagonal stress factor `z_diag`, the off-diagonal stress
factor `1`, the trace mixing `z_tr`, the word subtractions `polySub`, the loop subtractions
`loopSub`, the factors `ζL` on the multipliers of the loop channels and the factors `ζA` on
the multipliers of the channels of auxiliary loops. Its pseudoscalar multiplier is `a_m⁻⁴`
and its off-diagonal stress multiplier is `1 * β_m * a_m⁻⁴`. -/
def su2LoopSubTower {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F₂ M b e) (z_diag z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m) : CurvatureRenormTower4D :=
  withAuxLoopFactors
    (withLoopFactors
      (loopSubTunedTower4D (twoLoopSpacing ℓ_conf M) (twoLoopBetaSchedule SU2Group L₂ b e)
        z_diag (fun _ ↦ 1) z_tr polySub loopSub
        (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
        (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos (fun _ ↦ one_pos))
      ζL hζL)
    ζA hζA

/-- **THE LAWS OF THE CLASS FOR THE TOWER OF SU(2) WITH SUBTRACTIONS IN ITS LOOP ROWS.** Along a
cold schedule of the defining carrier of SU(2), on the tori of any `K`: when the diagonal
stress factor, the sums of the absolute coefficients of the word subtractions and of the loop
subtractions, the loop factors and the factors of the auxiliary loops are at most a constant
times a power of the inverse spacing, the trace mixing has the limit `z_tr₀`, and the loop
factors of the figure-eight heads and of the electric-magnetic heads are at least a positive
number, the tower has the polynomial bound of its multipliers, the reflection-wired package
of root 758 at the exponents `canonicalReflWiredPUV`, and the limit `z_tr₀` of its trace
mixing. -/
theorem su2LoopSubTower_classLaws {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M]
    {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (z_diag z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    {ζ_lo : ℝ} (hlo : 0 < ζ_lo)
    (hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m)
    (hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m)
    (hζL_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζL p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hζA_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζA p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q) :
    HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M)
      (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA) ∧
    IsReflWiredRenormPackage4D su2IsCompactConnectedSimpleLieGroup.carrier
      (FaithfulGaugeCarrier.rep F₂) M K (twoLoopSpacing ℓ_conf M)
      (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA)
      canonicalReflWiredPUV nonTagBijectiveEmbed ∧
    Tendsto
      (su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA).Z_trace_mix
      atTop (𝓝 z_tr₀) := by
  obtain ⟨hpolyS, hwS, htrS⟩ := loopSubTunedTower4D_classLaws L₂ F₂ hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) z_diag (fun _ ↦ 1) z_tr polySub loopSub
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos (fun _ ↦ one_pos) hZ_tr
    (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly ⟨1, 0, zero_le_one, fun m ↦ by simp⟩
    hsub_poly hloopsub_poly
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  exact ⟨polyBounded_withAuxLoopFactors
      (polyBounded_withLoopFactors hpolyS ha ζL hζL hζL_poly) ha ζA hζA hζA_poly,
    package_withAuxLoopFactors (package_withLoopFactors hwS ζL hζL hlo hfig8 hem) ζA hζA,
    htrS⟩

/-- **THE END THEOREM OF SU(2) ON THE TUNED TOWER WITH SUBTRACTIONS IN ITS LOOP ROWS.** IF a cold
schedule of the defining carrier of SU(2); the bundle with the moment bounds of the annulus
mean, the midpoint clause, the steps of the two-point function and the steps of the smeared
numbers of the four-point member, along its schedule of two loops on the tori of a `K` with
`m ≤ K m`; the tower `T` of the family `su2LoopSubTower` at a diagonal stress factor, a
trace mixing with a limit that is not zero, word subtractions, loop subtractions, loop
factors and factors of the auxiliary loops, each at most a constant times a power of the
inverse spacing, the loop factors of the heads at least a positive number; factors `ζs`,
`ζp`, `ζT`, `ζW > 0` of the four kinds with `fourKindGrowth ^ k * a → 0` for every `k`; the
steps `PairRungStepsFrequently` of the pseudoscalar pair, of the stress pair and of the pair
of the difference field with the factor of the fourth kind; the joint excess variance of
root 2314 for the raw fields of the tower with the four-kind rows on `T`; the rotation
conjunct, the Ward conjunct and the conjuncts of the expansion of that tower; a floor at the
lattice of the reflected pair of the channel of every proper word and of every non-trivial
loop monomial; and the linearly independent families and the charge relation at every
limit, THEN `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited. The laws of the class of `T`, its
two rows, its exponents and the bound of its loop exponents are theorems. -/
theorem su2_complete_of_cold_schedule_frequent_steps_and_channel_floors_on_loop_subtracted_tower
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_tr : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D))
    (ζL ζA : ClosedLoopPoly4D → ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m)
    (hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hloopsub_poly : ∀ p : ClosedLoopPoly4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    {ζ_lo : ℝ} (hlo : 0 < ζ_lo)
    (hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m)
    (hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m)
    (hζL_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζL p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hζA_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      ζA p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (T : CurvatureRenormTower4D)
    (hT : T = su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA)
    (ζs ζp ζT ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    {c_weib : FullChannelIdx4D → ℝ} (hcw : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent canonicalReflWiredPUV q) c_weib
      (idcRawField L₂ F₂ ℓ_conf M b e K
        (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
        (withCurvExponent canonicalReflWiredPUV q)) r_UV γ_lf C_v D)
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hwfl : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
      ChannelPairFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
        (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
        (embedPoly4D w))
    (hpfl : ∀ p : ClosedLoopPoly4D,
      IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
      ChannelPairFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
        (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
        (embedLoopPoly4D p))
    (hind : IndependentFamiliesAndChargeOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  subst hT
  obtain ⟨hpolyT, hwT, htrT⟩ := su2LoopSubTower_classLaws hℓ hcs K z_diag z_tr polySub loopSub
    ζL ζA hzd_pos hζL hζA hZ_tr hzd_poly hsub_poly hloopsub_poly hlo hfig8 hem hζL_poly hζA_poly
  exact su2_complete_of_cold_schedule_frequent_steps_and_channel_floors_on_base hℓ hz_ne hcs K hK
    h2A _ canonicalReflWiredPUV ζs ζp ζT ζW hW hpolyT hwT htrT rfl rfl rfl (fun _ ↦ rfl)
    (fun m ↦ show (1 : ℝ) * twoLoopBetaSchedule SU2Group L₂ b e m *
        (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4 =
      twoLoopBetaSchedule SU2Group L₂ b e m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4 by
        rw [one_mul])
    hrate q h0 h1 h2 canonicalReflWiredPUV_loopPoly_le hcw hr hγ hCv hD hjoint hrot hward hwfl
    hpfl hind hexp

end EndTheorem

end

end Aperanton.TunedTowerWithLoopSubtractions4D
