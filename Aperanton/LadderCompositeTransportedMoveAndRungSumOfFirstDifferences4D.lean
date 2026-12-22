/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

/-!
# The composite transported move of the whole ladder, and its first difference rung by rung

## What it binds

The ladder of `r` rungs: its trajectory space `TrajLink4D Nc r → G`, its Haar measure
`trajHaar4D`, its level fields `trajLevelConfig`, its joint weight `iterTrajBoltzmann`, the
effective weight `iterStapledBoltzmann4D` of the coarsest field. The transported turn field
`transField` and the transported move `transMove` of root 1014, at every rung. The first
difference `trajFirstDiff` and the variance `trajVar` of root 1026.

## What it proves

* `LCM0` (`measurePreserving_skewRightMul_pi`). A MOVE THAT MULTIPLIES EVERY COORDINATE OF A
  FINITE PRODUCT ON THE RIGHT BY A FIELD READ FROM THE CONFIGURATION PRESERVES THE PRODUCT HAAR
  MEASURE, FROM the field being the unit on a set of coordinates and reading that set only: root
  1014's `TCM0` on any finite index set.
* `LCM1` (`ladderTurn`, `ladderMove`, `continuous_transField_joint`, `continuous_ladderTurn`,
  `trajLevelConfig_ladderMove`, `trajLevelConfig_mul_ladderTurn_succ`). THE COMPOSITE MOVE: the
  turn field of level `0` is the coarse field `W₀`; the turn field of level `j + 1` is the
  transported turn field of the turn field of level `j` at the level-`(j + 1)` field of the
  trajectory; the move multiplies every level field on the right by its turn field. The moved
  field of every level is its field times its turn field, and at a level `j + 1` this is
  root 1014's transported move of that level by the turn field of level `j`.
* `LCM2` (`ladderTurn_congr_intra`, `ladderTurn_intra`,
  `measurePreserving_ladderMove_trajHaar4D`). THE COMPOSITE MOVE PRESERVES THE HAAR MEASURE OF
  THE TRAJECTORY, in every group, at every depth, for every coarse field: the turn fields read
  the links inside the blocks of every level only, and they are the unit there.
* `LCM3` (`trajFirstDiff_ladderMove_eq_sum`). THE FIRST DIFFERENCE RUNG BY RUNG: under the
  composite move from the coarsest field `V` to `V * W₀`, the first difference of the ladder's
  exponent is Wilson's first difference at the finest level plus the sum over the rungs of the
  first differences of the stapled kernels, each kernel taken at its two level fields and at
  the same two fields times their turn fields.
* `LCM4` (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var_of_ladderMove`,
  `neg_log_iterStapledBoltzmann4D_secondDifference_le_patch_fluctuation_of_ladderMove`).
  THE SECOND DIFFERENCE OF THE EFFECTIVE ACTION OF THE COARSEST FIELD ALONG A COARSE FIELD `W₀`,
  AT EVERY DEPTH, WITH THE VARIANCES KEPT AND THE WHOLE LADDER CO-MOVING: at most the trajectory
  means of the two first differences minus a fifth of their trajectory variances, and so minus
  a fifth of their mean squared fluctuations inside any two patches of links of any levels.

## How it meets the other roots

Root 1026 holds the second difference along ANY measure-preserving moves of the trajectory.
This module builds the move the reading of 2026-12-10 asks (its Seam 3, the lifts composed
through the rungs) and proves it preserves the measure, so root 1026 applies to it. By `LCM3`
its first difference has no term that reads an integrated weight: each summand is the pair of
root 1014 (a kernel at `(transMove F U, V * F)` against the kernel at `(U, V)`) with the turn
field `F` of that rung, so the statements of roots 1007 and 1014 to 1017 and of root 1025 on
one rung apply to every summand at every trajectory. The count read from root 961 stays seven.

## Its strength

No statement takes a named hypothesis; `LCM4` takes the bound `1` of the two first differences.
The bounds of the summands of `LCM3` by the curl of the turn fields, uniformly in the depth, and
the floor of the variance of the sum on a band of couplings are the two statements the two-wall
argument reads next; they are not in this module.

## The domain of the theorems

`LCM0`: every compact second countable Hausdorff group, every finite index set. `LCM1` to
`LCM4`: the same groups, every coarsest box, every number of rungs, every order of the
directions, every coarse field; `LCM3`, `LCM4` every continuous plaquette function, every
sharpness sequence and every coupling.
-/

set_option autoImplicit false

namespace Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D

noncomputable section

/-! ## Section 0 (`LCM0`). A right move by a field read from the configuration, any index set -/

/-- **`LCM0` (`measurePreserving_skewRightMul_pi`).** A MOVE THAT MULTIPLIES EVERY COORDINATE ON
    THE RIGHT BY A FIELD READ FROM THE CONFIGURATION PRESERVES THE PRODUCT HAAR MEASURE, FROM
    the field being the unit on the coordinates of a set `p` and reading the coordinates of `p`
    only. -/
theorem measurePreserving_skewRightMul_pi
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {S : Type*} [Fintype S] (p : S → Prop)
    {Φ : (S → G) → (S → G)} (hΦc : Continuous Φ)
    (hΦ1 : ∀ (U : S → G) (e : S), p e → Φ U e = 1)
    (hΦloc : ∀ U U' : S → G, (∀ e, p e → U e = U' e) → Φ U = Φ U') :
    MeasurePreserving (fun U : S → G ↦ fun e ↦ U e * Φ U e)
      (Measure.pi fun _ : S ↦ probHaar G) (Measure.pi fun _ : S ↦ probHaar G) := by
  classical
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ G) p
  have hE : MeasurePreserving E (Measure.pi fun _ : S ↦ probHaar G)
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G)) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : S ↦ probHaar G) p
  have hEsymm : ∀ (x : {e // p e} → G) (c : {e // ¬p e} → G) (e : S) (h : p e),
      E.symm (x, c) e = x ⟨e, h⟩ := by
    intro x c e h
    change (if h' : p e then x ⟨e, h'⟩ else c ⟨e, h'⟩) = x ⟨e, h⟩
    rw [dite_eq_left h]
  let g : ({e // p e} → G) → ({e // ¬p e} → G) → ({e // ¬p e} → G) :=
    fun x c i ↦ c i * Φ (E.symm (x, fun _ ↦ (1 : G))) i.1
  have hin : Measurable fun x : {e // p e} → G ↦ E.symm (x, fun _ ↦ (1 : G)) :=
    E.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hgm : Measurable (Function.uncurry g) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h1 : Measurable fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have h2 : Measurable fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦
        Φ (E.symm (q.1, fun _ ↦ (1 : G))) i.1 :=
      ((measurable_pi_apply i.1).comp (hΦc.measurable.comp hin)).comp measurable_fst
    exact h1.mul h2
  have hS : MeasurePreserving
      (fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ (id q.1, g q.1 q.2))
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G))
      ((Measure.pi fun _ : {e // p e} ↦ probHaar G).prod
        (Measure.pi fun _ : {e // ¬p e} ↦ probHaar G)) := by
    refine MeasurePreserving.skew_product (MeasurePreserving.id _) hgm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (MeasureTheory.measurePreserving_pi (fun _ : {e // ¬p e} ↦ probHaar G)
      (fun _ : {e // ¬p e} ↦ probHaar G)
      (fun i ↦ ⟨measurable_mul_const (Φ (E.symm (x, fun _ ↦ (1 : G))) i.1),
        probHaar_mul_right G (Φ (E.symm (x, fun _ ↦ (1 : G))) i.1)⟩)).map_eq
  have hT : (fun U : S → G ↦ fun e ↦ U e * Φ U e) =
      E.symm ∘ (fun q : ({e // p e} → G) × ({e // ¬p e} → G) ↦ (id q.1, g q.1 q.2)) ∘ E := by
    funext U
    have hloc : Φ (E.symm ((E U).1, fun _ ↦ (1 : G))) = Φ U :=
      hΦloc _ _ fun e he ↦ hEsymm _ _ e he
    have hSE : (id (E U).1, g (E U).1 (E U).2) = E (fun e ↦ U e * Φ U e) := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · change U i.1 = U i.1 * Φ U i.1
        rw [hΦ1 U i.1 i.2, mul_one]
      · change U i.1 * Φ (E.symm ((E U).1, fun _ ↦ (1 : G))) i.1 = U i.1 * Φ U i.1
        rw [hloc]
    change (fun e ↦ U e * Φ U e) = E.symm (id (E U).1, g (E U).1 (E U).2)
    rw [hSE]
    exact (E.symm_apply_apply _).symm
  rw [hT]
  exact hE.symm.comp (hS.comp hE)

/-! ## Section 1 (`LCM1`). The turn fields of the levels and the composite move -/

/-- **`LCM1` (`continuous_transField_joint`).** The transported turn field is continuous in the
    coarse field and the fine field together. -/
theorem continuous_transField_joint {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    {Wf : X → Link4D Nc → G} {Uf : X → Link4D Nf → G} (hW : Continuous Wf)
    (hU : Continuous Uf) :
    Continuous fun x : X ↦ transField hNf σ₀ (Wf x) (Uf x) := by
  refine continuous_pi fun e ↦ ?_
  have hval : ∀ x : X, transField hNf σ₀ (Wf x) (Uf x) e =
      bif ((blockSiteEquiv hNf).symm e.1).2 e.2 then
        (farTrans σ₀ (Uf x) (((blockSiteEquiv hNf).symm e.1).1, e.2)
            (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false))⁻¹ *
          Wf x (((blockSiteEquiv hNf).symm e.1).1, e.2) *
          farTrans σ₀ (Uf x) (((blockSiteEquiv hNf).symm e.1).1, e.2)
            (Function.update ((blockSiteEquiv hNf).symm e.1).2 e.2 false)
      else 1 := fun _ ↦ rfl
  simp only [hval]
  cases ((blockSiteEquiv hNf).symm e.1).2 e.2
  · simp only [Bool.cond_false]
    exact continuous_const
  · simp only [Bool.cond_true]
    exact ((((continuous_farTrans σ₀ _ _).comp hU).inv).mul
      ((continuous_apply _).comp hW)).mul ((continuous_farTrans σ₀ _ _).comp hU)

section Ladder

variable {G : Type*} [Group G]

/-- **`LCM1` (`ladderTurn`).** THE TURN FIELD OF EVERY LEVEL of the ladder under a coarse field
    `W₀` at a trajectory `ω`: `W₀` at the level `0`; at the level `j + 1` the transported turn
    field of the turn field of the level `j`, at the level-`(j + 1)` field of the trajectory. -/
def ladderTurn (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ}
    (W₀ : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ), k ≤ r → (Link4D (scaleBox4D k Nc) → G)
  | 0, _ => W₀
  | j + 1, hj =>
    transField (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) σ₀
      (ladderTurn σ₀ W₀ ω j (Nat.le_of_succ_le hj))
      (fun e ↦ ω ⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩)

/-- **`LCM1` (`ladderMove`).** THE COMPOSITE TRANSPORTED MOVE OF THE WHOLE LADDER: every link of
    every level is multiplied on the right by the turn field of its level. -/
def ladderMove (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ}
    (W₀ : Link4D Nc → G) (ω : TrajLink4D Nc r → G) : TrajLink4D Nc r → G :=
  fun q ↦ ω q * ladderTurn σ₀ W₀ ω (q.1.1 + 1) q.1.isLt q.2

/-- **`LCM1` (`trajLevelConfig_ladderMove`).** The field of every level after the composite
    move, at the coarsest field `V * W₀`, is its field before the move times its turn field. -/
theorem trajLevelConfig_ladderMove (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {r : ℕ} (W₀ V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      trajLevelConfig (V * W₀) (ladderMove σ₀ W₀ ω) k hk =
        trajLevelConfig V ω k hk * ladderTurn σ₀ W₀ ω k hk
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **`LCM1` (`trajLevelConfig_mul_ladderTurn_succ`).** At a level `j + 1` the field times its
    turn field is root 1014's transported move of the level by the turn field of the level
    `j`. -/
theorem trajLevelConfig_mul_ladderTurn_succ (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {r : ℕ} (W₀ V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (j : ℕ)
    (hj : j + 1 ≤ r) :
    trajLevelConfig V ω (j + 1) hj * ladderTurn σ₀ W₀ ω (j + 1) hj =
      transMove (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) σ₀
        (ladderTurn σ₀ W₀ ω j (Nat.le_of_succ_le hj)) (trajLevelConfig V ω (j + 1) hj) :=
  rfl

/-- **`LCM2` (`ladderTurn_intra`).** The turn field of a level is the unit on the links inside
    the blocks of that level. -/
theorem ladderTurn_intra (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {r : ℕ} (W₀ : Link4D Nc → G) (ω : TrajLink4D Nc r → G) (j : ℕ) (hj : j + 1 ≤ r)
    (e : Link4D (scaleBox4D (j + 1) Nc))
    (he : ((blockSiteEquiv (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl)).symm e.1).2 e.2 = false) :
    ladderTurn σ₀ W₀ ω (j + 1) hj e = 1 := by
  change transField (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) σ₀
    (ladderTurn σ₀ W₀ ω j (Nat.le_of_succ_le hj)) (fun e ↦ ω ⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩)
    e = 1
  simp only [transField, he, Bool.cond_false]

/-- **`LCM2` (`ladderTurn_congr_intra`).** THE TURN FIELDS READ THE LINKS INSIDE THE BLOCKS
    ONLY: two trajectories that agree on the links inside the blocks of every level have the
    same turn field at every level. -/
theorem ladderTurn_congr_intra (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {r : ℕ} (W₀ : Link4D Nc → G) {ω ω' : TrajLink4D Nc r → G}
    (h : ∀ q : TrajLink4D Nc r,
      ((blockSiteEquiv (Nc := scaleBox4D q.1.1 Nc) (Nf := scaleBox4D (q.1.1 + 1) Nc)
        (fun _ ↦ rfl)).symm q.2.1).2 q.2.2 = false → ω q = ω' q) :
    ∀ (k : ℕ) (hk : k ≤ r), ladderTurn σ₀ W₀ ω k hk = ladderTurn σ₀ W₀ ω' k hk
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := ladderTurn_congr_intra σ₀ W₀ h j (Nat.le_of_succ_le hj)
    change transField (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) σ₀
        (ladderTurn σ₀ W₀ ω j (Nat.le_of_succ_le hj))
        (fun e ↦ ω ⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩) =
      transField (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) (fun _ ↦ rfl) σ₀
        (ladderTurn σ₀ W₀ ω' j (Nat.le_of_succ_le hj))
        (fun e ↦ ω' ⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩)
    rw [ih]
    refine transField_congr_intra (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl) σ₀ _ fun z ζ ν hζ ↦ ?_
    refine h ⟨⟨j, Nat.lt_of_succ_le hj⟩, (blockSite4D (Nf := scaleBox4D (j + 1) Nc) z ζ, ν)⟩ ?_
    change ((blockSiteEquiv (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl)).symm (blockSite4D (Nf := scaleBox4D (j + 1) Nc) z ζ)).2 ν = false
    rw [show (blockSiteEquiv (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
        (fun _ ↦ rfl)).symm (blockSite4D (Nf := scaleBox4D (j + 1) Nc) z ζ) = (z, ζ) from
      (blockSiteEquiv (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
        (fun _ ↦ rfl)).symm_apply_apply (z, ζ)]
    exact hζ

/-- **`LCM1` (`continuous_ladderTurn`).** The turn field of every level is continuous in the
    trajectory. -/
theorem continuous_ladderTurn [TopologicalSpace G] [IsTopologicalGroup G]
    (σ₀ : Equiv.Perm (Fin 4)) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r : ℕ}
    (W₀ : Link4D Nc → G) :
    ∀ (k : ℕ) (hk : k ≤ r),
      Continuous fun ω : TrajLink4D Nc r → G ↦ ladderTurn σ₀ W₀ ω k hk
  | 0, _ => continuous_const
  | j + 1, hj =>
    continuous_transField_joint (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc)
      (fun _ ↦ rfl) σ₀ (continuous_ladderTurn σ₀ W₀ j (Nat.le_of_succ_le hj))
      (continuous_pi fun e ↦
        continuous_apply (⟨⟨j, Nat.lt_of_succ_le hj⟩, e⟩ : TrajLink4D Nc r))

end Ladder

/-! ## Sections 2 to 4 (`LCM2` to `LCM4`). The measure, the rung sum, the second difference -/

section Measure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **`LCM2` (`measurePreserving_ladderMove_trajHaar4D`).** THE COMPOSITE TRANSPORTED MOVE
    PRESERVES THE HAAR MEASURE OF THE TRAJECTORY, at every depth and for every coarse field. -/
theorem measurePreserving_ladderMove_trajHaar4D (σ₀ : Equiv.Perm (Fin 4)) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (W₀ : Link4D Nc → G) :
    MeasurePreserving (ladderMove (r := r) σ₀ W₀) (trajHaar4D G Nc r) (trajHaar4D G Nc r) := by
  have hΦc : Continuous fun ω : TrajLink4D Nc r → G ↦
      fun q : TrajLink4D Nc r ↦ ladderTurn σ₀ W₀ ω (q.1.1 + 1) q.1.isLt q.2 :=
    continuous_pi fun q ↦
      (continuous_apply q.2).comp (continuous_ladderTurn σ₀ W₀ (q.1.1 + 1) q.1.isLt)
  have h := measurePreserving_skewRightMul_pi (G := G) (S := TrajLink4D Nc r)
    (p := fun q : TrajLink4D Nc r ↦
      ((blockSiteEquiv (Nc := scaleBox4D q.1.1 Nc) (Nf := scaleBox4D (q.1.1 + 1) Nc)
        (fun _ ↦ rfl)).symm q.2.1).2 q.2.2 = false)
    (Φ := fun ω q ↦ ladderTurn σ₀ W₀ ω (q.1.1 + 1) q.1.isLt q.2) hΦc
    (fun ω q hq ↦ ladderTurn_intra σ₀ W₀ ω q.1.1 q.1.isLt q.2 hq)
    (fun ω ω' hag ↦ funext fun q ↦
      congrFun (ladderTurn_congr_intra σ₀ W₀ hag (q.1.1 + 1) q.1.isLt) q.2)
  exact h

omit [T2Space G] [SecondCountableTopology G] in
/-- **`LCM3` (`trajFirstDiff_ladderMove_eq_sum`).** THE FIRST DIFFERENCE OF THE LADDER'S EXPONENT
    UNDER THE COMPOSITE MOVE, RUNG BY RUNG: Wilson's first difference at the finest level plus
    the sum over the rungs of the first differences of the stapled kernels, each at its two
    level fields and at the same fields times their turn fields. -/
theorem trajFirstDiff_ladderMove_eq_sum {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4))
    (W₀ V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω =
      (Real.log (wilsonBoltzmann4D s β (trajTopConfig V ω)) -
          Real.log (wilsonBoltzmann4D s β
            (trajTopConfig V ω * ladderTurn σ₀ W₀ ω r le_rfl))) +
        ∑ j : Fin r,
          (Real.log (stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc)
              (Nc := scaleBox4D j.1 Nc) s (aSeq j.1)
              (trajLevelConfig V ω (j.1 + 1) j.isLt) (trajLevelConfig V ω j.1 j.isLt.le)) -
            Real.log (stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc)
              (Nc := scaleBox4D j.1 Nc) s (aSeq j.1)
              (trajLevelConfig V ω (j.1 + 1) j.isLt * ladderTurn σ₀ W₀ ω (j.1 + 1) j.isLt)
              (trajLevelConfig V ω j.1 j.isLt.le * ladderTurn σ₀ W₀ ω j.1 j.isLt.le))) := by
  have hw : ∀ U : Link4D (scaleBox4D r Nc) → G, wilsonBoltzmann4D s β U ≠ 0 :=
    fun U ↦ (wilsonBoltzmann4D_pos s β U).ne'
  have hk : ∀ (j : Fin r) (U : Link4D (scaleBox4D (j.1 + 1) Nc) → G)
      (V' : Link4D (scaleBox4D j.1 Nc) → G),
      stapledBlockKer G (Nf := scaleBox4D (j.1 + 1) Nc) (Nc := scaleBox4D j.1 Nc) s
        (aSeq j.1) U V' ≠ 0 := fun j U V' ↦ (stapledBlockKer_pos G hs (aSeq j.1) U V').ne'
  unfold trajFirstDiff iterTrajBoltzmann trajTopConfig
  simp only [trajLevelConfig_ladderMove]
  rw [Real.log_mul (hw _) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hk j _ _),
    Real.log_mul (hw _) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hk j _ _),
    Real.log_prod (fun j _ ↦ hk j _ _), Real.log_prod (fun j _ ↦ hk j _ _),
    Finset.sum_sub_distrib]
  ring

/-- **`LCM4`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var_of_ladderMove`).** THE
    SECOND DIFFERENCE OF THE EFFECTIVE ACTION OF THE COARSEST FIELD ALONG A COARSE FIELD `W₀`,
    AT EVERY DEPTH, THE WHOLE LADDER CO-MOVING: at most the trajectory means of the two first
    differences under the composite moves of `W₀` and `W₀⁻¹` minus a fifth of their trajectory
    variances, when the two first differences are at most `1` in absolute value. -/
theorem neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var_of_ladderMove
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ 1) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        (trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          trajVar G s aSeq β Nc r V
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹))) / 5 :=
  neg_log_iterStapledBoltzmann4D_secondDifference_le_mean_sub_var G hs aSeq β Nc r V
    (V * W₀) (V * W₀⁻¹) (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀)
    (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀⁻¹) hp1 hm1

/-- **`LCM4`
    (`neg_log_iterStapledBoltzmann4D_secondDifference_le_patch_fluctuation_of_ladderMove`).**
    THE SAME WITH THE VARIANCES REPLACED BY THEIR PATCH FLOORS: the softening of the effective
    action of the coarsest field, the whole ladder co-moving, is at least a fifth of the mean
    squared fluctuations of the two first differences inside any two patches of links of any
    levels. -/
theorem
    neg_log_iterStapledBoltzmann4D_secondDifference_le_patch_fluctuation_of_ladderMove
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) (σ₀ : Equiv.Perm (Fin 4)) (W₀ V : Link4D Nc → G)
    (hp1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω| ≤ 1)
    (hm1 : ∀ ω, |trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω| ≤ 1)
    (Bp Bm : Finset (TrajLink4D Nc r)) :
    -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀)) +
          -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r (V * W₀⁻¹)) -
        2 * -Real.log (iterStapledBoltzmann4D G s aSeq β Nc r V) ≤
      iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) +
          iterTrajExpect G s aSeq β Nc r V
            (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) -
        (iterTrajExpect G s aSeq β Nc r V (fun ω ↦
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀) ω -
                condExpSub (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Bp
                  (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀) V (V * W₀)) ω) ^ 2) +
          iterTrajExpect G s aSeq β Nc r V (fun ω ↦
              (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹) ω -
                condExpSub (probHaar G) (iterTrajBoltzmann G s aSeq β Nc r V) Bm
                  (trajFirstDiff G s aSeq β Nc r (ladderMove σ₀ W₀⁻¹) V (V * W₀⁻¹)) ω) ^ 2)) /
          5 := by
  have h := neg_log_iterTrajPartition_secondDifference_le_mean_sub_patch_fluctuation G hs aSeq
    β Nc r V (V * W₀) (V * W₀⁻¹) (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀)
    (measurePreserving_ladderMove_trajHaar4D G σ₀ Nc r W₀⁻¹) hp1 hm1 Bp Bm
  rw [iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r (V * W₀⁻¹),
    iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq β Nc r V] at h
  exact h

end Measure

end

end Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D
