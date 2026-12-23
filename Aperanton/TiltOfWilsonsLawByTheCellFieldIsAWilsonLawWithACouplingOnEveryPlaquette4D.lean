/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
import Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D
import Aperanton.CubeFieldStaticResponse4D

/-!
# The tilt of Wilson's law by the cell field is a Wilson law with a coupling on every plaquette

Namespace
`Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's action `wilsonAction4D`, the cell field `plaqCubeCellField`, the mean `expMean` under an
exponential weight, the tilted means `condTiltMean` and `torusTiltMean` (root 2298), the excess
conditional variance of one box `boxExcessVar` and the sum over a set of cells `coreSum`
(root 2302).

## What it proves

1. `couplingAction`: Wilson's action with the coupling `b p` on the plaquette `p`.
2. `cellCoupling`, `abs_cellCoupling_le`, `cellCoupling_one`: THE FOUR CELLS OF A PLAQUETTE. The
   sum of `c x` times the cell field at `x` puts on a plaquette the sum of `c` over the four cells
   that have it as a face, over `24 s 1`: at most `C / (6 s 1)` for `|c| ≤ C`, with equality for
   constant coefficients.
3. `cellSum_eq_couplingAction`: A SUM OF THE CELL FIELD IS A WILSON ACTION with these couplings;
   `tiltedCoupling`, `wilsonAction4D_add_mul_cellSum`: Wilson's action of the coupling `β` plus
   `a` times the sum is the action with the couplings `β + a * cellCoupling`;
   `abs_tiltedCoupling_sub_le`: THE WINDOW: for `|c| ≤ 1` they differ from `β` by at most
   `|a| / (6 s 1)`.
4. `condTiltMean_eq_couplingCondExpect`, `torusTiltMean_eq_expMean`, `boxExcessVar_cellSum`: THE
   EXCESS CONDITIONAL VARIANCE OF THE CELL FIELD at the tilt `a` is the difference of two variances
   under Wilson's law with these couplings: the one given the links outside `P`, less the one on
   the torus.
5. `neg_le_boxExcessVar_of_couplings`: THE HYPOTHESIS OF THE MOMENT CLAUSE WITHOUT A TILT. If for
   all couplings `b` with `|b p - β| ≤ σ / (6 s 1)` on every plaquette the variance of the sum of
   the cell field over `Y` given the links outside `P` is at least its variance on the torus less
   `C`, both under Wilson's law with the couplings `b`, then `-C ≤ boxExcessVar r` for `|r| ≤ σ`.

## The row

`sum_plaqCubeCellField` (root 412) is the case of the coefficient `1` at every site;
`expMean_tilt_eq` (root 1470) is the tilt of the law on the torus by any function. The first
hypothesis of `momentClause_of_boxExcessVar` (root 2302) names the variances under laws tilted by
the field itself: here it is a comparison of two variances under Wilson's laws, uniform over the
couplings of a window whose width does not depend on the radius of the box.

## The constants

The half width is `σ / (6 s 1)` with `σ = 32 (c_R C_ann₀)⁻¹`: it does not depend on `β`, so along
a schedule with `β → ∞` the relative change of the couplings goes to `0`.

## The controls

With the half width `|a| / (8 s 1)` statement 3 fails: for the coefficient `1` at every site the
coupling of every plaquette moves by `|a| / (6 s 1)`.

## The field it works towards

The first statement of `CoverExcessVarianceLayer2AHyp` (root 2302), which gives the first conjunct
of `CoverSpanningCutSetLayer2AHyp` (root 626), the premise `h2A` of root 1594.

## The proofs

Statement 3: for each of the 24 faces the sum over the cells is a sum over the plaquettes of its
plane. Statement 4: the exponential of the sum of the actions. Statement 5: statements 3 and 4 for
the coefficients `1` on `Y` and `0` off `Y`.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.ContinuumO4Restoration4D Aperanton.CubeFieldStaticResponse4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D (expMean)
open Aperanton.MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D (expMean_tilt_eq)
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D

namespace Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D

noncomputable section

/-! ## Section 1. Wilson's action with a coupling on every plaquette -/

section Action

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Wilson's action with the coupling `b p` on the plaquette `p`. -/
def couplingAction (s : G → ℝ) (b : Plaquette4D N → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, b p * s (plaquetteHolonomy4D U p)

/-- With one coupling on every plaquette it is Wilson's action. -/
theorem couplingAction_const (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    couplingAction s (fun _ ↦ β) U = wilsonAction4D s β U := by
  rw [couplingAction, wilsonAction4D, Finset.mul_sum]

theorem couplingAction_add_mul (s : G → ℝ) (β a : ℝ) (c : Plaquette4D N → ℝ)
    (U : Link4D N → G) :
    couplingAction s (fun p ↦ β + a * c p) U =
      wilsonAction4D s β U + a * couplingAction s c U := by
  rw [← couplingAction_const, couplingAction, couplingAction, couplingAction, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

end Action

/-! ## Section 2. The couplings of a sum of the cell field -/

section Cell

variable {N : Fin 4 → ℕ}

/-- The site of the cell that has the plaquette of the base `y` in the place of its face `f`. -/
def faceBase (f : CubeFace4D) (y : Site4D N) : Site4D N :=
  fun ν ↦ y ν - if f.1.1 ν then 1 else 0

theorem faceBase_cubeShiftSite (f : CubeFace4D) (x : Site4D N) :
    faceBase f (cubeShiftSite x f.1.1) = x :=
  funext fun ν ↦ by rw [faceBase, cubeShiftSite_apply, add_sub_cancel_right]

theorem cubeShiftSite_faceBase (f : CubeFace4D) (y : Site4D N) :
    cubeShiftSite (faceBase f y) f.1.1 = y :=
  funext fun ν ↦ by rw [cubeShiftSite_apply, faceBase, sub_add_cancel]

/-- The base of the face `f` of the cell at a site, as a bijection of the sites. -/
def faceEquiv (f : CubeFace4D) : Site4D N ≃ Site4D N where
  toFun x := cubeShiftSite x f.1.1
  invFun := faceBase f
  left_inv := faceBase_cubeShiftSite f
  right_inv := cubeShiftSite_faceBase f

variable {G : Type*} [Group G]

/-- The coupling that the sum of `c x` times the cell field at `x` puts on a plaquette: the sum of
    `c` over the four cells that have the plaquette as a face, over `24 * s 1`. -/
def cellCoupling (s : G → ℝ) (c : Site4D N → ℝ) (p : Plaquette4D N) : ℝ :=
  (∑ f : CubeFace4D, if f.1.2 = p.2 then c (faceBase f p.1) else 0) / (24 * s 1)

/-- **THE FOUR CELLS OF A PLAQUETTE.** For coefficients of the size at most `C` the coupling on
    every plaquette has the size at most `C / (6 * s 1)`. -/
theorem abs_cellCoupling_le {s : G → ℝ} (hs1 : 0 < s 1) {c : Site4D N → ℝ} {C : ℝ}
    (hc : ∀ x, |c x| ≤ C) (p : Plaquette4D N) : |cellCoupling s c p| ≤ C / (6 * s 1) := by
  have h24 : 0 < 24 * s 1 := mul_pos (by norm_num) hs1
  have hsum : |∑ f : CubeFace4D, if f.1.2 = p.2 then c (faceBase f p.1) else 0| ≤ 4 * C := by
    calc |∑ f : CubeFace4D, if f.1.2 = p.2 then c (faceBase f p.1) else 0|
        ≤ ∑ f : CubeFace4D, |if f.1.2 = p.2 then c (faceBase f p.1) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : CubeFace4D, if f.1.2 = p.2 then C else 0 := by
          refine Finset.sum_le_sum fun f _ ↦ ?_
          split_ifs
          · exact hc _
          · exact abs_zero.le
      _ = 4 * C := by
          rw [← Finset.sum_filter, Finset.sum_const, card_faces_of_plane, nsmul_eq_mul]
          norm_num
  rw [cellCoupling, abs_div, abs_of_pos h24, div_le_div_iff₀ h24 (mul_pos (by norm_num) hs1)]
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_pos (by norm_num : (0 : ℝ) < 6) hs1).le]

/-- For the coefficient `1` at every site the coupling is `1 / (6 * s 1)` on every plaquette: the
    bound of the size is attained. -/
theorem cellCoupling_one {s : G → ℝ} (hs1 : s 1 ≠ 0) (p : Plaquette4D N) :
    cellCoupling s (fun _ ↦ 1) p = 1 / (6 * s 1) := by
  rw [cellCoupling, ← Finset.sum_filter, Finset.sum_const, card_faces_of_plane, nsmul_eq_mul,
    div_eq_div_iff (mul_ne_zero (by norm_num) hs1) (mul_ne_zero (by norm_num) hs1)]
  norm_num
  ring

variable [∀ μ, NeZero (N μ)]

/-- The sum of `c x` times the cell field at `x`. -/
def cellSum (s : G → ℝ) (c : Site4D N → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ x : Site4D N, c x * plaqCubeCellField s x U

/-- **A SUM OF THE CELL FIELD IS A WILSON ACTION** with a coupling on every plaquette. -/
theorem cellSum_eq_couplingAction (s : G → ℝ) (c : Site4D N → ℝ) (U : Link4D N → G) :
    cellSum s c U = couplingAction s (cellCoupling s c) U := by
  have hface : ∀ f : CubeFace4D,
      ∑ x : Site4D N, c x * s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)) =
        ∑ y : Site4D N, c (faceBase f y) * s (plaquetteHolonomy4D U (y, f.1.2)) := by
    intro f
    rw [← Equiv.sum_comp (faceEquiv f)
      fun y : Site4D N ↦ c (faceBase f y) * s (plaquetteHolonomy4D U (y, f.1.2))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change _ = c (faceBase f (cubeShiftSite x f.1.1)) *
      s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))
    rw [faceBase_cubeShiftSite]
  have hplane : ∀ (y : Site4D N) (q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      cellCoupling s c (y, q) * s (plaquetteHolonomy4D U (y, q)) =
        (∑ f : CubeFace4D, if f.1.2 = q then
          c (faceBase f y) * s (plaquetteHolonomy4D U (y, q)) else 0) / (24 * s 1) := by
    intro y q
    rw [cellCoupling, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [ite_mul, zero_mul]
  calc cellSum s c U
      = (∑ x : Site4D N, ∑ f : CubeFace4D,
          c x * s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1) := by
        rw [cellSum, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [plaqCubeCellField, ← mul_div_assoc, Finset.mul_sum]
    _ = (∑ y : Site4D N, ∑ f : CubeFace4D,
          c (faceBase f y) * s (plaquetteHolonomy4D U (y, f.1.2))) / (24 * s 1) := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun f _ ↦ hface f, Finset.sum_comm]
    _ = couplingAction s (cellCoupling s c) U := by
        rw [couplingAction, Fintype.sum_prod_type, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_congr rfl fun q _ ↦ hplane y q, ← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The couplings of Wilson's law of the coupling `β` tilted by `a` times a sum of the cell
    field. -/
def tiltedCoupling (s : G → ℝ) (β a : ℝ) (c : Site4D N → ℝ) (p : Plaquette4D N) : ℝ :=
  β + a * cellCoupling s c p

theorem wilsonAction4D_add_mul_cellSum (s : G → ℝ) (β a : ℝ) (c : Site4D N → ℝ)
    (U : Link4D N → G) :
    wilsonAction4D s β U + a * cellSum s c U = couplingAction s (tiltedCoupling s β a c) U := by
  rw [cellSum_eq_couplingAction]
  exact (couplingAction_add_mul s β a (cellCoupling s c) U).symm

omit [∀ μ, NeZero (N μ)] in
/-- **THE WINDOW OF THE COUPLINGS.** For coefficients of the size at most `1` the tilt by `a` moves
    the coupling of every plaquette by at most `|a| / (6 * s 1)`. -/
theorem abs_tiltedCoupling_sub_le {s : G → ℝ} (hs1 : 0 < s 1) (β a : ℝ) {c : Site4D N → ℝ}
    (hc : ∀ x, |c x| ≤ 1) (p : Plaquette4D N) :
    |tiltedCoupling s β a c p - β| ≤ |a| / (6 * s 1) := by
  rw [tiltedCoupling, add_sub_cancel_left, abs_mul]
  calc |a| * |cellCoupling s c p| ≤ |a| * (1 / (6 * s 1)) :=
        mul_le_mul_of_nonneg_left (abs_cellCoupling_le hs1 hc p) (abs_nonneg a)
    _ = |a| / (6 * s 1) := mul_one_div _ _

end Cell

/-! ## Section 3. The tilted laws -/

section Laws

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The conditional mean given the links outside `P` under Wilson's law with the coupling `b p` on
    the plaquette `p`. -/
def couplingCondExpect (s : G → ℝ) (b : Plaquette4D N → ℝ) (P : Link4D N → Prop)
    [DecidablePred P] (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) : ℝ :=
  (∫ u : Subtype P → G, Real.exp (couplingAction s b (patchLinks P u W)) *
      Φ (patchLinks P u W) ∂(regionHaar G N P)) /
    ∫ u : Subtype P → G, Real.exp (couplingAction s b (patchLinks P u W)) ∂(regionHaar G N P)

/-- With one coupling on every plaquette it is Wilson's conditional mean. -/
theorem couplingCondExpect_const (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    couplingCondExpect G s (fun _ ↦ β) P Φ W = regionCondExpect G s β P Φ W := by
  unfold couplingCondExpect regionCondExpect regionCondPartition wilsonBoltzmann4D
  simp only [couplingAction_const]

/-- The variance given the links outside `P` under Wilson's law with a coupling on every
    plaquette. -/
def couplingCondVar (s : G → ℝ) (b : Plaquette4D N → ℝ) (P : Link4D N → Prop)
    [DecidablePred P] (H : (Link4D N → G) → ℝ) (W : Link4D N → G) : ℝ :=
  couplingCondExpect G s b P (fun U ↦ H U ^ 2) W - couplingCondExpect G s b P H W ^ 2

variable [T2Space G] [SecondCountableTopology G]

/-- The variance under Wilson's law on the torus with a coupling on every plaquette. -/
def couplingVar (s : G → ℝ) (b : Plaquette4D N → ℝ) (H : (Link4D N → G) → ℝ) : ℝ :=
  expMean G (couplingAction s b) (fun U ↦ H U ^ 2) - expMean G (couplingAction s b) H ^ 2

variable {G}

/-- The mean under the conditional law tilted by `a * H`, when Wilson's action plus `a * H` is an
    action with a coupling on every plaquette. -/
theorem condTiltMean_eq_couplingCondExpect {s : G → ℝ} (hs : Continuous s) (β a : ℝ)
    (P : Link4D N → Prop) [DecidablePred P] {H : (Link4D N → G) → ℝ} {b : Plaquette4D N → ℝ}
    (hb : ∀ U, wilsonAction4D s β U + a * H U = couplingAction s b U)
    (Φ : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    condTiltMean G s β P H a Φ W = couplingCondExpect G s b P Φ W := by
  have hw : ∀ U : Link4D N → G, wilsonBoltzmann4D s β U * Real.exp (a * H U) =
      Real.exp (couplingAction s b U) := fun U ↦ by
    rw [← hb U, Real.exp_add]
    rfl
  have hZ := (regionCondPartition_pos G hs β P W).ne'
  unfold condTiltMean regionCondExpect couplingCondExpect
  rw [div_div_div_cancel_right₀ hZ]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change wilsonBoltzmann4D s β (patchLinks P u W) *
      (Φ (patchLinks P u W) * Real.exp (a * H (patchLinks P u W))) =
        Real.exp (couplingAction s b (patchLinks P u W)) * Φ (patchLinks P u W)
    rw [← hw, mul_comm (Φ _), mul_assoc]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    exact hw _

/-- The mean under Wilson's law on the torus tilted by `a * H`, when Wilson's action plus `a * H`
    is an action with a coupling on every plaquette. -/
theorem torusTiltMean_eq_expMean {s : G → ℝ} (hs : Continuous s) (β a : ℝ)
    {H : (Link4D N → G) → ℝ} {b : Plaquette4D N → ℝ}
    (hb : ∀ U, wilsonAction4D s β U + a * H U = couplingAction s b U)
    (Φ : (Link4D N → G) → ℝ) :
    torusTiltMean G s β H a Φ = expMean G (couplingAction s b) Φ := by
  have h := expMean_tilt_eq G hs β a H Φ
  rw [show (fun U : Link4D N → G ↦ wilsonAction4D s β U + a * H U) = couplingAction s b from
    funext hb] at h
  rw [h, torusTiltMean]
  congr 2
  exact funext fun U ↦ mul_comm _ _

/-- **THE EXCESS CONDITIONAL VARIANCE OF THE CELL FIELD** at the tilt `a` is the difference of two
    variances under Wilson's law with a coupling on every plaquette: the one given the links
    outside `P`, less the one on the torus. -/
theorem boxExcessVar_cellSum {s : G → ℝ} (hs : Continuous s) (β a : ℝ) (P : Link4D N → Prop)
    [DecidablePred P] (c : Site4D N → ℝ) (W : Link4D N → G) :
    boxExcessVar G s β P (cellSum s c) a W =
      couplingCondVar G s (tiltedCoupling s β a c) P (cellSum s c) W -
        couplingVar G s (tiltedCoupling s β a c) (cellSum s c) := by
  have hb := wilsonAction4D_add_mul_cellSum s β a c
  rw [boxExcessVar, condTiltVar, torusTiltVar, couplingCondVar, couplingVar,
    condTiltMean_eq_couplingCondExpect hs β a P hb, condTiltMean_eq_couplingCondExpect hs β a P hb,
    torusTiltMean_eq_expMean hs β a hb, torusTiltMean_eq_expMean hs β a hb]

end Laws

section Core

variable {M : ℕ} [NeZero M]

/-- The sum of the cell field over a finite set of sites is a sum with coefficients. -/
theorem coreSum_eq_cellSum {G : Type*} [Group G] [DecidableEq (Site4D (cube4 M))] (s : G → ℝ)
    (Y : Finset (Site4D (cube4 M))) :
    coreSum (plaqCubeCellField s) Y =
      (cellSum s fun x ↦ if x ∈ Y then 1 else 0 : (Link4D (cube4 M) → G) → ℝ) := by
  funext U
  rw [coreSum, cellSum]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE HYPOTHESIS OF THE MOMENT CLAUSE WITHOUT A TILT.** If for all couplings `b` with
    `|b p - β| ≤ σ / (6 * s 1)` on every plaquette the variance of the sum of the cell field over
    `Y` given the links outside `P` is at least its variance on the torus less `C`, both under
    Wilson's law with the couplings `b`, then the excess conditional variance is at least `-C` at
    every tilt `r` with `|r| ≤ σ`. -/
theorem neg_le_boxExcessVar_of_couplings {s : G → ℝ} (hs : Continuous s) (hs1 : 0 < s 1)
    {β σ C : ℝ} (P : Link4D (cube4 M) → Prop) [DecidablePred P]
    (Y : Finset (Site4D (cube4 M))) {W : Link4D (cube4 M) → G}
    (h : ∀ b : Plaquette4D (cube4 M) → ℝ, (∀ p, |b p - β| ≤ σ / (6 * s 1)) →
      couplingVar G s b (coreSum (plaqCubeCellField s) Y) - C ≤
        couplingCondVar G s b P (coreSum (plaqCubeCellField s) Y) W) :
    ∀ r : ℝ, |r| ≤ σ → -C ≤ boxExcessVar G s β P (coreSum (plaqCubeCellField s) Y) r W := by
  classical
  intro r hr
  have hc : ∀ x : Site4D (cube4 M), |if x ∈ Y then (1 : ℝ) else 0| ≤ 1 := fun x ↦ by
    split_ifs
    · exact abs_one.le
    · rw [abs_zero]
      exact zero_le_one
  have h6 : 0 < 6 * s 1 := mul_pos (by norm_num) hs1
  have h1 := h (tiltedCoupling s β r fun x ↦ if x ∈ Y then 1 else 0) fun p ↦
    (abs_tiltedCoupling_sub_le hs1 β r hc p).trans (div_le_div_of_nonneg_right hr h6.le)
  rw [coreSum_eq_cellSum] at h1 ⊢
  rw [boxExcessVar_cellSum hs β r P]
  linarith

end Core

end

end Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
