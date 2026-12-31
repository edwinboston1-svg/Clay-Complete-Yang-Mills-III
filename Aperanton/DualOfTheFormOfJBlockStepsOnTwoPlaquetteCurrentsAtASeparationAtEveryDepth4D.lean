/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PairingOfThePotentialsOfTwoCurrentsOfACubicTorusAtASeparationFromTheirFluxes4D
import Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
import Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D

/-!
# The dual of the form of J block steps on the currents of two plaquettes at a separation

Namespace `Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrents4D`.

## What it binds

The chains of root 2503 on the lattices `scaleBox4D i Nc` (root 491): currents `h i`, each the
pull `IsPull` of the one before, potentials `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`, and
`linkPair_potential_of_separated`; `ClosedNull`, `closedNull_of_isPull`, `linkPair`, `curlPair`
of root 2499; `tailWithin_pull`, `tailWithin_of_platePair` of root 2503; `linkNormSq_pull_eq`,
`longSq_pull_eq`, `longSq_le` of root 2588; `profileFieldE`, `linOrientedCurl_profileFieldE`,
`linPlaqCurl_profileFieldE_eq_zero` of root 2531; `profilePairSum`, `stapAvg_profileFieldE` of
root 2537; `linkPair_latticeGrad_of_closedNull` of root 2524; `dblSite4D` (root 458) and
`fineBlock4D_dblSite4D` (root 2377); `UnitCurl` and `exists_separated_pairing_bound` of
root 2610; the entry `entry` of the lattice projection of `ℤ⁴` (root 1788) and the faces
`planeTile` (root 1753).

## What it proves

1. `dblSite4D_add_intCast`, `dblIter`, `fineBlock4D_dblIter`, `dblIter_add_intCast`: the site
   of the level `i` under `i` doublings of a site of the coarsest lattice; its block is the site
   of the level before; two sites at the displacement `D` double to two sites at the
   displacement `2^i D`.
2. `ReadsCoord`, `AffineNear`, `readsCoord_profilePairSum`, `affineNear_profilePairSum`: THE
   PAIR SUMS OF AN AFFINE PROFILE. A profile of the fine lattice that is `b - s k` at the sites
   of the coordinate `k` from a doubled site, for `|k| ≤ 2 ρ + 1`, has pair sums that are
   `(2 b - s) - 4 s k` at the sites of the coordinate `k` from the site, for `|k| ≤ ρ`: one
   level multiplies the slope by four.
3. `linkPair_pull_profile`: the pull of a current that annihilates the closed fields pairs
   with a profile of one coordinate as the current pairs with the profile of its pair sums.
4. `closedNull_level`, `tailWithin_level`, `norm_level`, `linkNormSq_level_le`, `flux_level`:
   THE PULL THROUGH `i` LEVELS of a current `h 0` that annihilates the closed fields, with tails
   within `1` of a site `z`: it annihilates the closed fields; its tails lie within
   `4 · 2^i - 3` of the `i`-fold doubled site;
   `4^i (linkNormSq (h i) + 4 longSq (h i)) = linkNormSq (h 0) + 4 longSq (h 0)`, so
   `4^i linkNormSq (h i) ≤ 17 linkNormSq (h 0)`; and it pairs with a profile of the slope `s`
   about the doubled site as `h 0` pairs with a profile of the slope `4^i s` about `z`.
5. `liftProfile`, `affineNear_liftProfile`, `unitCurl_liftProfile`: the profile of the centred
   lift of one coordinate has the slope one on a window below half the side, and its profile
   field has unit curl in its plane on the box of that window.
6. `closedNull_of_plaq`, `tailWithin_of_plaq`, `linkNormSq_of_plaq_le`,
   `linPlaqCurl_profile_of_affine`: THE CURRENT OF A PLAQUETTE (`linkPair h Y` is the curl of `Y`
   at the plaquette): it annihilates the closed fields, its tails lie within `1` of the base
   site, `linkNormSq h ≤ 16`, and its pairing with a profile of the slope `s` is `s` in the
   plane of the plaquette and zero in the five other planes.
7. `exists_level_pairing_bound`: THE DUAL OF THE FORM OF `J` BLOCK STEPS ON THE CURRENTS OF TWO
   PLAQUETTES AT A SEPARATION, AT EVERY DEPTH. There is `C ≥ 0` such that for every depth `J`,
   every torus `Nc` of four equal sides `M₀`, every sequence `aSeq`, two plaquettes `P`, `P'`
   with `P.1 = P'.1 + D`, the chains `h`, `u` and `h'`, `u'` of the currents of the two
   plaquettes (pulls for `i < J`, the recursion of the potentials of `h`, and the two finest
   potentials: `linkPair (h J) Y = curlPair (u J) Y`, the same for `h'`, `u'`), and `d` with
   `1 ≤ d`, `98 ≤ infNormZ4 D` and `2 infNormZ4 D + 16 d + 14 < M₀`:

       |linkPair (h' 0) (u 0) - 16^J · entry (2^J D) (planeTile P'.2) (planeTile P.2)|
         ≤ (128 / d⁴ + 32 C / (infNormZ4 D - 32)⁵) · 12440502369.

   The bound holds no `J` and no `aSeq`.

## From which hypotheses

Statement 7: the two currents of the level `0` are the currents of two plaquettes at the
displacement `D`; the chains (pulls, the recursion of the potentials, the two finest
potentials); `1 ≤ d`, `98 ≤ infNormZ4 D`, `2 infNormZ4 D + 16 d + 14 < M₀`.

## The constants at the values the hypotheses force

`C` is the constant of the steps of the entries of root 2594. With `n = infNormZ4 D` and `d`
just below `(M₀ - 2 n - 14) / 16` the first error is about `1.0 · 10¹⁷ / (M₀ - 2 n)⁴` and the
second `4.0 · 10¹¹ C / (n - 32)⁵`; the main term `16^J entry (2^J D)` is of the order
`1 / (4 π² n⁴)` (root 2350). The first error is below a share `ε` of the main term when
`M₀ ≥ 4.5 · 10⁴ ε^(-1/4) n`, the second when `n ≥ 1.6 · 10¹³ C / ε`.

## The controls

At `J = 0` the statement is on one lattice: the potentials of two plaquette currents under
the curl form pair as the entry of `ℤ⁴` at `D`, with `16⁰ = 1`. A plaquette current has the
norm squared `4` on a lattice of sides above one; the bound `16` holds on every lattice. The
hypothesis `2 infNormZ4 D + 16 d + 14 < M₀` keeps the box of the two pulled currents and its
collar of the width `8 · 2^J d` inside half the side of the finest lattice: two plaquettes half
the side apart are excluded by it.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4, typed there with the
entry of root 1788), which the two-point clause and the four-point conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every level: `linkPair (h' 0) (u 0)` is the
dual of the form of `J` block steps over the curl form of the finest lattice at the two currents
(root 2499, `isPotential_descendBlockSchurForm4D`), which is the covariance times the
sharpness. Statement 7 gives it at every depth as `16^J` times the entry of `ℤ⁴` at `2^J D`;
the limit of the entries at large distance (root 2350) turns `16^J entry (2^J D)` into
`entry D`.

## The row

On file before this module: the chains of potentials and their pairing at a separation
(roots 2499, 2503); the exact law of the norm of one pull (root 2588, with `PullChain` for
chains through `scaleBox4D 1`); the stapled average of a profile of one coordinate (root 2537);
the pairing of the potentials of two currents with given tails, norms and fluxes (root 2610).
This module supplies the tails, the norm and the fluxes of the pull of a plaquette current
through `J` levels in the letters of root 2503 (families over `scaleBox4D i Nc`) and joins
them.

## The proofs

Statement 2: `dblSite4D` doubles the residue, so a displacement `k` becomes `2 k`
(`ZMod.intCast_eq_intCast_iff_dvd_sub`). Statement 3: `stapAvg_profileFieldE` and the vanishing
of a current that annihilates the closed fields on gradients. Statement 4: induction on the
level; the quantity `4^i (linkNormSq + 4 longSq)` is unchanged by a pull (root 2588). Statement
7: root 2503 gives `linkPair (h' 0) (u 0) = curlPair (u' J) (u J)`; root 2610 is read at the
finest lattice with the box of the radius `4 · 2^J`, the displacement `2^J D`, the collar
`2^J d`, the norms `17 / 2^J` and the fluxes `4^J` in the planes of the two plaquettes; the
factors `2^J` cancel.
-/

namespace Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrents4D

open scoped RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl linOrientedCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_self)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CoarseDefectOfTheRegionalChartPotentialFromTheFormOfTheWireNearTheUnit4D
  (fineBlock4D_dblSite4D)
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (coordStep)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair platePair ClosedNull IsPull closedNull_of_isPull linkPair_add_right
    linkPair_self)
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
  (linkPair_latticeGrad_of_closedNull)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (TailWithin tailWithin_pull tailWithin_of_platePair linkPair_potential_of_separated)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
  (longSq longSq_nonneg longSq_le linkNormSq_pull_eq longSq_pull_eq)
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
  (profileFieldE ordPlane_eq_of_lt linOrientedCurl_profileFieldE
    linPlaqCurl_profileFieldE_eq_zero)
open Aperanton.StapledAverageOfAProfileOfOneCoordinateIsTheProfileOfItsPairSumsPlusAGradient4D
  (profilePairSum stapAvg_profileFieldE)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.ThirdDifferencesOfTheGreenFunction4D (infNormZ4_le_iff)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (spanLength)
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
  (TSite red red_inj)
open Aperanton.FaceFieldOfACurrentCarriedInABox4D (le_of_sq_le_mul)
open Aperanton.PairingOfTwoCurrentsOfACubicTorusAtASeparation4D
  (cubeSides UnitCurl exists_red_of_dist exists_separated_pairing_bound)

set_option autoImplicit false
noncomputable section

/-! ## Doubled sites -/

theorem coordStep_self {N : Fin 4 → ℕ} (ν : Fin 4) : (coordStep ν : Site4D N) ν = 1 := by
  unfold coordStep
  exact Pi.single_eq_same ν 1

/-- The doubled site of a site displaced by the integer `k` along a coordinate is the doubled
site displaced by `2 k` along that coordinate. -/
theorem dblSite4D_add_intCast {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {x x' : Site4D Nc} {μ : Fin 4} {k : ℤ}
    (h : x μ = x' μ + ((k : ℤ) : ZMod (Nc μ))) :
    dblSite4D (Nf := Nf) x μ = dblSite4D (Nf := Nf) x' μ + ((2 * k : ℤ) : ZMod (Nf μ)) := by
  have hx : ((((x μ).val : ℕ) : ℤ) : ZMod (Nc μ)) =
      (((((x' μ).val : ℕ) : ℤ) + k : ℤ) : ZMod (Nc μ)) := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact h
  have hd : ((Nc μ : ℕ) : ℤ) ∣ (((x' μ).val : ℕ) : ℤ) + k - (((x μ).val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx
  have hd2 : ((Nf μ : ℕ) : ℤ) ∣
      (2 * (((x' μ).val : ℕ) : ℤ) + 2 * k) - 2 * (((x μ).val : ℕ) : ℤ) := by
    have e : (2 * (((x' μ).val : ℕ) : ℤ) + 2 * k) - 2 * (((x μ).val : ℕ) : ℤ) =
        2 * ((((x' μ).val : ℕ) : ℤ) + k - (((x μ).val : ℕ) : ℤ)) := by ring
    have e2 : ((Nf μ : ℕ) : ℤ) = 2 * ((Nc μ : ℕ) : ℤ) := by
      rw [hNf μ]
      push_cast
      ring
    rw [e, e2]
    exact mul_dvd_mul_left 2 hd
  have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * (((x μ).val : ℕ) : ℤ))
    (2 * (((x' μ).val : ℕ) : ℤ) + 2 * k) (Nf μ)).mpr hd2
  change ((2 * (x μ).val : ℕ) : ZMod (Nf μ)) =
    ((2 * (x' μ).val : ℕ) : ZMod (Nf μ)) + ((2 * k : ℤ) : ZMod (Nf μ))
  exact_mod_cast hc

/-- The site of the level `i` under `i` doublings of a site of the coarsest lattice. -/
def dblIter (Nc : Fin 4 → ℕ) (z : Site4D Nc) : ∀ i : ℕ, Site4D (scaleBox4D i Nc)
  | 0 => z
  | i + 1 => dblSite4D (Nf := scaleBox4D (i + 1) Nc) (dblIter Nc z i)

/-- The block of the doubled site of a level is the site of the level before. -/
theorem fineBlock4D_dblIter (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (z : Site4D Nc) (i : ℕ) :
    fineBlock4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
      (dblIter Nc z (i + 1)) = dblIter Nc z i :=
  fineBlock4D_dblSite4D (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl)
    (dblIter Nc z i)

/-- Two sites at the displacement `D` double `i` times to two sites at the displacement
`2^i D`. -/
theorem dblIter_add_intCast (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {z z' : Site4D Nc}
    {D : SiteZ4} (hz : ∀ μ, z μ = z' μ + ((D μ : ℤ) : ZMod (Nc μ))) :
    ∀ (i : ℕ) (μ : Fin 4), dblIter Nc z i μ =
      dblIter Nc z' i μ + (((2 : ℤ) ^ i * D μ : ℤ) : ZMod (scaleBox4D i Nc μ))
  | 0, μ => by
      rw [pow_zero, one_mul]
      exact hz μ
  | i + 1, μ => by
      have h := dblSite4D_add_intCast (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
        (fun _ ↦ rfl) (dblIter_add_intCast Nc hz i μ)
      rw [pow_succ', mul_assoc]
      exact h

/-! ## Profiles of one coordinate: the pair sums of an affine profile -/

/-- The profile `w` reads the coordinate `ν` alone. -/
def ReadsCoord {N : Fin 4 → ℕ} (ν : Fin 4) (w : Site4D N → ℝ) : Prop :=
  ∀ x y : Site4D N, x ν = y ν → w x = w y

/-- The profile `w` is `b - s k` at the sites whose coordinate `ν` is that of the site `c` plus
`k`, for `|k| ≤ ρ`. -/
def AffineNear {N : Fin 4 → ℕ} (ν : Fin 4) (c : Site4D N) (ρ : ℕ) (s b : ℝ)
    (w : Site4D N → ℝ) : Prop :=
  ∀ (y : Site4D N) (k : ℤ), k.natAbs ≤ ρ → y ν = c ν + ((k : ℤ) : ZMod (N ν)) →
    w y = b - s * (k : ℝ)

theorem AffineNear.mono {N : Fin 4 → ℕ} {ν : Fin 4} {c : Site4D N} {ρ ρ' : ℕ} {s b : ℝ}
    {w : Site4D N → ℝ} (h : AffineNear ν c ρ s b w) (hρ : ρ' ≤ ρ) : AffineNear ν c ρ' s b w :=
  fun y k hk hy ↦ h y k (hk.trans hρ) hy

/-- The pair sums of a profile that reads one coordinate read that coordinate. -/
theorem readsCoord_profilePairSum {Nc Nf : Fin 4 → ℕ} (ν : Fin 4) {w : Site4D Nf → ℝ}
    (hw : ReadsCoord ν w) : ReadsCoord ν (profilePairSum (Nc := Nc) ν w) := by
  intro x y hxy
  have e1 : dblSite4D (Nf := Nf) x ν = dblSite4D (Nf := Nf) y ν := by
    change ((2 * ZMod.val (x ν) : ℕ) : ZMod (Nf ν)) = ((2 * ZMod.val (y ν) : ℕ) : ZMod (Nf ν))
    rw [hxy]
  have e2 : (dblSite4D (Nf := Nf) x + coordStep ν : Site4D Nf) ν =
      (dblSite4D (Nf := Nf) y + coordStep ν : Site4D Nf) ν := by
    rw [Pi.add_apply, Pi.add_apply, e1]
  unfold profilePairSum
  rw [hw _ _ e1, hw _ _ e2]

/-- **THE PAIR SUMS OF AN AFFINE PROFILE:** one level multiplies the slope by four. -/
theorem affineNear_profilePairSum {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {ν : Fin 4} {c : Site4D Nc} {ρ : ℕ} {s b : ℝ}
    {w : Site4D Nf → ℝ} (ha : AffineNear ν (dblSite4D (Nf := Nf) c) (2 * ρ + 1) s b w) :
    AffineNear ν c ρ (4 * s) (2 * b - s) (profilePairSum (Nc := Nc) ν w) := by
  intro x k hk hx
  have e1 : dblSite4D (Nf := Nf) x ν =
      dblSite4D (Nf := Nf) c ν + ((2 * k : ℤ) : ZMod (Nf ν)) := dblSite4D_add_intCast hNf hx
  have e2 : (dblSite4D (Nf := Nf) x + coordStep ν : Site4D Nf) ν =
      dblSite4D (Nf := Nf) c ν + ((2 * k + 1 : ℤ) : ZMod (Nf ν)) := by
    rw [Pi.add_apply, e1, coordStep_self, Int.cast_add, Int.cast_one, add_assoc]
  have h1 := ha (dblSite4D (Nf := Nf) x) (2 * k) (by omega) e1
  have h2 := ha (dblSite4D (Nf := Nf) x + coordStep ν) (2 * k + 1) (by omega) e2
  unfold profilePairSum
  rw [h1, h2]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  ring

/-- The pull of a current that annihilates the closed fields pairs with a profile of one
coordinate as the current pairs with the profile of its pair sums. -/
theorem linkPair_pull_profile {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {h : Link4D Nc → ℝ} {h' : Link4D Nf → ℝ} (hcl : ClosedNull h) (hpull : IsPull h h')
    {μ ν : Fin 4} (hne : μ ≠ ν) {w : Site4D Nf → ℝ} (hw : ReadsCoord ν w) :
    linkPair h' (profileFieldE μ w) =
      linkPair h (profileFieldE μ (profilePairSum (Nc := Nc) ν w)) := by
  rw [hpull (profileFieldE μ w), stapAvg_profileFieldE hne hw, linkPair_add_right,
    linkPair_latticeGrad_of_closedNull hcl, add_zero]

/-! ## The pull of a current through the levels -/

/-- Every level of the pull of a current that annihilates the closed fields annihilates the
closed fields. -/
theorem closedNull_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (h0 : ClosedNull (h 0)) :
    ∀ i, i ≤ J → ClosedNull (h i) := by
  intro i
  induction i with
  | zero => exact fun _ ↦ h0
  | succ i ih =>
    intro hi
    exact closedNull_of_isPull (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) (ih (Nat.le_of_succ_le hi)) (hpull i (Nat.lt_of_succ_le hi))

/-- The tails of the pull through `i` levels of a current with tails within `1` of a site lie
within `4 · 2^i - 3` of the `i`-fold doubled site. -/
theorem tailWithin_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (z : Site4D Nc)
    (h0 : TailWithin (h 0) z 1) :
    ∀ i, i ≤ J → ∃ ρ : ℕ, ρ + 3 = 4 * 2 ^ i ∧ TailWithin (h i) (dblIter Nc z i) ρ := by
  intro i
  induction i with
  | zero => exact fun _ ↦ ⟨1, by norm_num, h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨ρ, hρ, hT⟩ := ih (Nat.le_of_succ_le hi)
    refine ⟨2 * ρ + 3, ?_, tailWithin_pull (Nc := scaleBox4D i Nc)
      (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) (hpull i (Nat.lt_of_succ_le hi)) hT
      (fineBlock4D_dblIter Nc z i)⟩
    rw [pow_succ]
    omega

/-- **THE NORM OF THE PULL THROUGH `i` LEVELS:** the quantity `4^i (|h i|² + 4 longSq (h i))` is
that of the level `0`. -/
theorem norm_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (h0 : ClosedNull (h 0)) :
    ∀ i, i ≤ J → (4 : ℝ) ^ i * (linkNormSq (h i) + 4 * longSq (h i)) =
      linkNormSq (h 0) + 4 * longSq (h 0) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [pow_zero, one_mul]
  | succ i ih =>
    intro hi
    have hi' : i < J := Nat.lt_of_succ_le hi
    have hcl := closedNull_level Nc h J hpull h0 i (Nat.le_of_lt hi')
    have e1 := linkNormSq_pull_eq (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) hcl (hpull i hi')
    have e2 := longSq_pull_eq (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) hcl (hpull i hi')
    rw [e1, e2, pow_succ, ← ih (Nat.le_of_lt hi')]
    ring

theorem linkNormSq_level_le (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (h0 : ClosedNull (h 0)) (i : ℕ)
    (hi : i ≤ J) : (4 : ℝ) ^ i * linkNormSq (h i) ≤ 17 * linkNormSq (h 0) := by
  have e := norm_level Nc h J hpull h0 i hi
  have h1 := longSq_nonneg (h i)
  have h2 := longSq_le (h 0)
  have h3 : (0 : ℝ) ≤ (4 : ℝ) ^ i := by positivity
  have h4 := mul_nonneg h3 h1
  have e' : (4 : ℝ) ^ i * (linkNormSq (h i) + 4 * longSq (h i)) =
      (4 : ℝ) ^ i * linkNormSq (h i) + 4 * ((4 : ℝ) ^ i * longSq (h i)) := by ring
  linarith

/-- **THE FLUX OF THE PULL THROUGH `i` LEVELS:** the pull pairs with a profile of the slope `s`
about the `i`-fold doubled site as the current of the level `0` pairs with a profile of the
slope `4^i s` about the site. -/
theorem flux_level (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) (J : ℕ)
    (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) (h0 : ClosedNull (h 0)) (z : Site4D Nc)
    {μ ν : Fin 4} (hne : μ ≠ ν) (ρ₀ : ℕ) :
    ∀ i, i ≤ J → ∀ (W : ℕ) (s b : ℝ) (w : Site4D (scaleBox4D i Nc) → ℝ),
      2 ^ i * (ρ₀ + 1) ≤ W + 1 → ReadsCoord ν w → AffineNear ν (dblIter Nc z i) W s b w →
      ∃ (b₀ : ℝ) (w₀ : Site4D Nc → ℝ), ReadsCoord ν w₀ ∧
        AffineNear ν z ρ₀ ((4 : ℝ) ^ i * s) b₀ w₀ ∧
        linkPair (h i) (profileFieldE μ w) = linkPair (h 0) (profileFieldE μ w₀) := by
  intro i
  induction i with
  | zero =>
    intro _ W s b w hW hw ha
    rw [pow_zero, one_mul] at hW
    refine ⟨b, w, hw, ?_, rfl⟩
    rw [pow_zero, one_mul]
    exact ha.mono (by omega)
  | succ i ih =>
    intro hi W s b w hW hw ha
    have hi' : i < J := Nat.lt_of_succ_le hi
    have hcl := closedNull_level Nc h J hpull h0 i (Nat.le_of_lt hi')
    have hA : 2 * (2 ^ i * (ρ₀ + 1)) ≤ W + 1 := by
      have e : 2 ^ (i + 1) * (ρ₀ + 1) = 2 * (2 ^ i * (ρ₀ + 1)) := by ring
      rw [← e]
      exact hW
    have hApos : 1 ≤ 2 ^ i * (ρ₀ + 1) := Nat.succ_le_of_lt (by positivity)
    have hW2 : 2 * ((W - 1) / 2) + 1 ≤ W := by omega
    have hW3 : 2 ^ i * (ρ₀ + 1) ≤ (W - 1) / 2 + 1 := by omega
    have ha' : AffineNear ν (dblSite4D (Nf := scaleBox4D (i + 1) Nc) (dblIter Nc z i))
        (2 * ((W - 1) / 2) + 1) s b w := ha.mono hW2
    have hp := affineNear_profilePairSum (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc)
      (fun _ ↦ rfl) ha'
    have hr := readsCoord_profilePairSum (Nc := scaleBox4D i Nc) ν hw
    obtain ⟨b₀, w₀, hw₀, ha₀, he⟩ :=
      ih (Nat.le_of_lt hi') ((W - 1) / 2) (4 * s) (2 * b - s) _ hW3 hr hp
    refine ⟨b₀, w₀, hw₀, ?_, ?_⟩
    · have e : (4 : ℝ) ^ (i + 1) * s = (4 : ℝ) ^ i * (4 * s) := by
        rw [pow_succ]
        ring
      rw [e]
      exact ha₀
    · rw [linkPair_pull_profile hcl (hpull i hi') hne hw]
      exact he

/-! ## The profile of the centred lift of one coordinate -/

/-- Minus the centred lift of the coordinate `ν` from the site `c`. -/
def liftProfile {N : Fin 4 → ℕ} (ν : Fin 4) (c : Site4D N) (y : Site4D N) : ℝ :=
  -((y ν - c ν).valMinAbs : ℝ)

theorem readsCoord_liftProfile {N : Fin 4 → ℕ} (ν : Fin 4) (c : Site4D N) :
    ReadsCoord ν (liftProfile ν c) := by
  intro x y hxy
  unfold liftProfile
  rw [hxy]

/-- The profile of the centred lift has the slope one on a window below half the side. -/
theorem affineNear_liftProfile {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (ν : Fin 4) (c : Site4D N)
    {W : ℕ} (hW : 2 * W < N ν) : AffineNear ν c W 1 0 (liftProfile ν c) := by
  intro y k hk hy
  have e : (y ν - c ν).valMinAbs = k := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by rw [hy]; ring, ?_⟩
    rw [Set.mem_Ioc]
    constructor <;> omega
  unfold liftProfile
  rw [e]
  ring

/-- The profile field of the centred lift of the coordinate `ν`, in the direction `μ < ν`, has
unit curl in the plane of `μ` and `ν` on the box of the radius `r` about the site, for
`2 (r + 1)` below the side. -/
theorem unitCurl_liftProfile {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c : Site4D N) {μ ν : Fin 4}
    (hlt : μ < ν) {r : ℕ} (hr : 2 * (r + 1) < N ν) :
    UnitCurl c r ⟨(μ, ν), hlt⟩ (profileFieldE μ (liftProfile ν c)) := by
  intro x hx p'
  have hne : μ ≠ ν := ne_of_lt hlt
  have ha := affineNear_liftProfile ν c hr
  have hk : (x ν).natAbs ≤ r := (infNormZ4_le_iff x r).mp hx ν
  obtain ⟨y, hy⟩ : ∃ y : Site4D N, y = fun μ' ↦ c μ' + ((x μ' : ℤ) : ZMod (N μ')) := ⟨_, rfl⟩
  rw [← hy]
  have hyν : y ν = c ν + ((x ν : ℤ) : ZMod (N ν)) := by rw [hy]
  by_cases hp : p' = ⟨(μ, ν), hlt⟩
  · rw [ite_eq_left hp, hp]
    have e : linPlaqCurl (profileFieldE μ (liftProfile ν c)) (y, (⟨(μ, ν), hlt⟩ : Plane)) =
        linOrientedCurl (profileFieldE μ (liftProfile ν c)) y μ ν := rfl
    rw [e, linOrientedCurl_profileFieldE hne]
    have h1 := ha y (x ν) (by omega) hyν
    have h2 := ha (y + coordStep ν) (x ν + 1) (by omega) (by
      rw [Pi.add_apply, coordStep_self, hyν, Int.cast_add, Int.cast_one, add_assoc])
    rw [h1, h2]
    simp only [Int.cast_add, Int.cast_one]
    ring
  · rw [ite_eq_right hp]
    exact linPlaqCurl_profileFieldE_eq_zero hne (readsCoord_liftProfile ν c) y (by
      rw [ordPlane_eq_of_lt hne hlt]
      exact hp)

/-! ## The current of a plaquette -/

/-- The current of a plaquette annihilates the closed fields. -/
theorem closedNull_of_plaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → ℝ}
    {P : Plaquette4D N} (hh : ∀ Y : Link4D N → ℝ, linkPair h Y = linPlaqCurl Y P) :
    ClosedNull h := by
  intro Y hY
  rw [hh Y]
  have hsq : ∀ Q ∈ (Finset.univ : Finset (Plaquette4D N)), ‖linPlaqCurl Y Q‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hY
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (hsq P (Finset.mem_univ P)))

/-- The tails of the links that carry the current of a plaquette lie within `1` of its base
site. -/
theorem tailWithin_of_plaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → ℝ}
    {P : Plaquette4D N} (hh : ∀ Y : Link4D N → ℝ, linkPair h Y = linPlaqCurl Y P) :
    TailWithin h P.1 1 := by
  have hpair : ∀ Y : Link4D N → ℝ, linkPair h Y =
      platePair (fun Q : Plaquette4D N ↦ if Q = P then (1 : ℝ) else 0) Y := by
    intro Y
    rw [hh Y]
    unfold platePair
    rw [Finset.sum_eq_single P]
    · beta_reduce
      rw [ite_eq_left rfl]
      simp only [RCLike.inner_apply, conj_trivial, mul_one]
    · intro Q _ hQ
      beta_reduce
      rw [ite_eq_right hQ, inner_zero_left]
    · intro hP
      exact absurd (Finset.mem_univ P) hP
  exact tailWithin_of_platePair hpair (z := P.1) (ρ := 0) (fun Q hQ ↦ by
    by_cases hQP : Q = P
    · rw [hQP]
      exact le_of_eq (siteInfDist_self P.1)
    · exact absurd (ite_eq_right hQP) hQ)

theorem four_sq_le {a b c d S : ℝ} (ha : a ^ 2 ≤ S) (hb : b ^ 2 ≤ S) (hc : c ^ 2 ≤ S)
    (hd : d ^ 2 ≤ S) : (a + b - c - d) ^ 2 ≤ 16 * S := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c),
    sq_nonneg (b + d), sq_nonneg (c - d)]

/-- The squared norm of the current of a plaquette is at most `16`. -/
theorem linkNormSq_of_plaq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h : Link4D N → ℝ}
    {P : Plaquette4D N} (hh : ∀ Y : Link4D N → ℝ, linkPair h Y = linPlaqCurl Y P) :
    linkNormSq h ≤ 16 := by
  have hS : linkNormSq h = linPlaqCurl h P := by rw [← linkPair_self, hh h]
  have hS0 : 0 ≤ linkNormSq h := by
    unfold linkNormSq
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hterm : ∀ ℓ : Link4D N, h ℓ ^ 2 ≤ linkNormSq h := by
    intro ℓ
    have e : h ℓ ^ 2 = ‖h ℓ‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [e]
    unfold linkNormSq
    exact Finset.single_le_sum (f := fun e : Link4D N ↦ ‖h e‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ℓ)
  have e : linPlaqCurl h P = h (P.1, P.2.1.1) + h (shiftSite4D P.1 P.2.1.1, P.2.1.2) -
      h (shiftSite4D P.1 P.2.1.2, P.2.1.1) - h (P.1, P.2.1.2) := rfl
  have h4 : linkNormSq h ^ 2 ≤ 16 * linkNormSq h := by
    rw [hS] at hterm ⊢
    rw [e] at hterm ⊢
    exact four_sq_le (hterm _) (hterm _) (hterm _) (hterm _)
  exact le_of_sq_le_mul hS0 (by norm_num) h4

/-- The current of a plaquette pairs with a profile of the slope `s` as `s` in the plane of the
plaquette, and as zero in the other planes. -/
theorem linPlaqCurl_profile_of_affine {N : Fin 4 → ℕ} (P : Plaquette4D N) {μ ν : Fin 4}
    (hlt : μ < ν) {w : Site4D N → ℝ} (hw : ReadsCoord ν w) {s b : ℝ}
    (ha : AffineNear ν P.1 1 s b w) :
    linPlaqCurl (profileFieldE μ w) P = if P.2 = ⟨(μ, ν), hlt⟩ then s else 0 := by
  have hne : μ ≠ ν := ne_of_lt hlt
  obtain ⟨y, pq⟩ := P
  by_cases hp : pq = ⟨(μ, ν), hlt⟩
  · rw [ite_eq_left hp, hp]
    have e : linPlaqCurl (profileFieldE μ w) (y, (⟨(μ, ν), hlt⟩ : Plane)) =
        linOrientedCurl (profileFieldE μ w) y μ ν := rfl
    rw [e, linOrientedCurl_profileFieldE hne]
    have h1 := ha y 0 (by norm_num) (by rw [Int.cast_zero, add_zero])
    have h2 := ha (y + coordStep ν) 1 (by norm_num) (by
      rw [Pi.add_apply, coordStep_self, Int.cast_one])
    rw [h1, h2]
    simp only [Int.cast_zero, Int.cast_one]
    ring
  · rw [ite_eq_right hp]
    exact linPlaqCurl_profileFieldE_eq_zero hne hw y (by
      rw [ordPlane_eq_of_lt hne hlt]
      exact hp)

/-! ## The pairing of the pulls of two plaquette currents -/

/-- The sup norm of `2^J D` is `2^J` times that of `D`. -/
theorem infNormZ4_two_pow_mul (J : ℕ) (D : SiteZ4) :
    infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) = 2 ^ J * infNormZ4 D := by
  have hterm : ∀ μ : Fin 4, ((2 : ℤ) ^ J * D μ).natAbs = 2 ^ J * (D μ).natAbs := by
    intro μ
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  apply le_antisymm
  · rw [infNormZ4_le_iff]
    intro μ
    rw [hterm μ]
    exact Nat.mul_le_mul_left _ ((infNormZ4_le_iff D _).mp le_rfl μ)
  · obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
      Finset.univ_nonempty (fun μ ↦ (D μ).natAbs)
    have h1 : infNormZ4 D = (D μ).natAbs := hμ
    have h2 : ((2 : ℤ) ^ J * D μ).natAbs ≤ infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) :=
      (infNormZ4_le_iff (fun μ ↦ (2 : ℤ) ^ J * D μ) _).mp le_rfl μ
    rw [h1, ← hterm μ]
    exact h2

/-- The error of the level `J` in the variables of the coarsest lattice: the powers of `2^J`
cancel. -/
theorem level_error_le {X d n C : ℝ} (hX : 1 ≤ X) (hd : 0 < d) (hn : 32 < n) (hC : 0 ≤ C) :
    (128 / (X * d) ^ 4 + C * (8 * (4 * X)) / (X * n - 8 * (4 * X)) ^ 5) *
        (81 * (2 * (4 * X) + 1) ^ 6 * (17 / X * (17 / X))) ≤
      (128 / d ^ 4 + C * 32 / (n - 32) ^ 5) * 12440502369 := by
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  have hXne : X ≠ 0 := hX0.ne'
  have hdne : d ≠ 0 := hd.ne'
  have hn0 : 0 < n - 32 := by linarith
  have hnne : n - 32 ≠ 0 := hn0.ne'
  have t1 : 128 / (X * d) ^ 4 = 128 / d ^ 4 / X ^ 4 := by
    rw [div_div, div_eq_div_iff (pow_ne_zero 4 (mul_ne_zero hXne hdne))
      (mul_ne_zero (pow_ne_zero 4 hdne) (pow_ne_zero 4 hXne))]
    ring
  have t2 : C * (8 * (4 * X)) / (X * n - 8 * (4 * X)) ^ 5 = C * 32 / (n - 32) ^ 5 / X ^ 4 := by
    have e : X * n - 8 * (4 * X) = X * (n - 32) := by ring
    rw [e, div_div, div_eq_div_iff (pow_ne_zero 5 (mul_ne_zero hXne hnne))
      (mul_ne_zero (pow_ne_zero 5 hnne) (pow_ne_zero 4 hXne))]
    ring
  have hE : 0 ≤ 128 / d ^ 4 + C * 32 / (n - 32) ^ 5 := by
    have h1 : 0 ≤ 128 / d ^ 4 := by positivity
    have h2 : 0 ≤ C * 32 / (n - 32) ^ 5 := div_nonneg (by positivity) (pow_pos hn0 5).le
    linarith
  have e2 : 81 * (2 * (4 * X) + 1) ^ 6 * (17 / X * (17 / X)) ≤ 12440502369 * X ^ 4 := by
    have h9 : 2 * (4 * X) + 1 ≤ 9 * X := by linarith
    have h6 : (2 * (4 * X) + 1) ^ 6 ≤ (9 * X) ^ 6 := pow_le_pow_left₀ (by positivity) h9 6
    have e : 81 * (9 * X) ^ 6 * (17 / X * (17 / X)) = 12440502369 * X ^ 4 := by
      rw [div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero hXne hXne)]
      ring
    have hpos : 0 ≤ 17 / X * (17 / X) := by positivity
    have h7 : 81 * (2 * (4 * X) + 1) ^ 6 ≤ 81 * (9 * X) ^ 6 := by linarith
    calc 81 * (2 * (4 * X) + 1) ^ 6 * (17 / X * (17 / X))
        ≤ 81 * (9 * X) ^ 6 * (17 / X * (17 / X)) := mul_le_mul_of_nonneg_right h7 hpos
      _ = 12440502369 * X ^ 4 := e
  rw [t1, t2, ← add_div]
  calc (128 / d ^ 4 + C * 32 / (n - 32) ^ 5) / X ^ 4 *
          (81 * (2 * (4 * X) + 1) ^ 6 * (17 / X * (17 / X)))
      ≤ (128 / d ^ 4 + C * 32 / (n - 32) ^ 5) / X ^ 4 * (12440502369 * X ^ 4) :=
        mul_le_mul_of_nonneg_left e2 (div_nonneg hE (by positivity))
    _ = (128 / d ^ 4 + C * 32 / (n - 32) ^ 5) * 12440502369 * (X ^ 4 / X ^ 4) := by ring
    _ = (128 / d ^ 4 + C * 32 / (n - 32) ^ 5) * 12440502369 := by
        rw [div_self (pow_ne_zero 4 hXne), mul_one]

/-- **THE DUAL OF THE FORM OF `J` BLOCK STEPS ON THE CURRENTS OF TWO PLAQUETTES AT A SEPARATION,
AT EVERY DEPTH.** -/
theorem exists_level_pairing_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M₀ J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)], (∀ μ, Nc μ = M₀) →
      ∀ (aSeq : ℕ → ℝ) (h h' u u' : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
        (P P' : Plaquette4D Nc) (D : SiteZ4) (d : ℕ),
        (∀ μ, P.1 μ = P'.1 μ + ((D μ : ℤ) : ZMod (Nc μ))) →
        (∀ Y : Link4D Nc → ℝ, linkPair (h 0) Y = linPlaqCurl Y P) →
        (∀ Y : Link4D Nc → ℝ, linkPair (h' 0) Y = linPlaqCurl Y P') →
        (∀ i, i < J → IsPull (h i) (h (i + 1))) →
        (∀ i, i < J → IsPull (h' i) (h' (i + 1))) →
        (∀ i, i < J → u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
        (∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y) →
        (∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h' J) Y = curlPair (u' J) Y) →
        1 ≤ d → 98 ≤ infNormZ4 D → 2 * infNormZ4 D + 16 * d + 14 < M₀ →
        |linkPair (h' 0) (u 0) - (16 : ℝ) ^ J *
            entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile P'.2) (planeTile P.2)| ≤
          (128 / (d : ℝ) ^ 4 + C * 32 / ((infNormZ4 D : ℝ) - 32) ^ 5) * 12440502369 := by
  obtain ⟨C, hC0, hC⟩ := exists_separated_pairing_bound
  refine ⟨C, hC0, ?_⟩
  intro M₀ J Nc inst hNc
  obtain rfl : Nc = cubeSides M₀ := funext hNc
  have hM0 : NeZero M₀ := inst 0
  intro aSeq h h' u u' P P' D d hz hh0 hh0' hpull hpull' hu hb hb' hd hn hwin
  have h2J := Nat.one_le_two_pow (n := J)
  -- the two currents at every level
  have hcl0 := closedNull_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hh0
  have hcl0' := closedNull_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hh0'
  have hclJ := closedNull_level (cubeSides M₀) h J hpull hcl0 J le_rfl
  have hclJ' := closedNull_level (cubeSides M₀) h' J hpull' hcl0' J le_rfl
  have ht0 := tailWithin_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hh0
  have ht0' := tailWithin_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hh0'
  obtain ⟨t, ht, hT⟩ := tailWithin_level (cubeSides M₀) h J hpull P.1 ht0 J le_rfl
  obtain ⟨t', ht', hT'⟩ := tailWithin_level (cubeSides M₀) h' J hpull' P'.1 ht0' J le_rfl
  have htt : t' = t := by omega
  rw [htt] at hT'
  -- the separation of the two plaquettes on the coarsest lattice
  have hPP : (P.1 : TSite M₀) = P'.1 + red M₀ D := funext fun μ ↦ hz μ
  have hsep : 1 + 1 + 7 ≤ siteInfDist (N := cubeSides M₀) P.1 P'.1 := by
    by_contra hcon
    have hle : siteInfDist (N := cubeSides M₀) P.1 P'.1 ≤ 8 := by omega
    obtain ⟨x, hx, hxe⟩ := exists_red_of_dist hle
    have hred : red M₀ x = red M₀ D := add_left_cancel (hxe.trans hPP)
    have hxD : x = D := red_inj (M := M₀) (s := 8 + infNormZ4 D) (by omega) hred (fun i ↦ by
      have h1 : (x i).natAbs ≤ 8 := (infNormZ4_le_iff x 8).mp hx i
      have h2 : (D i).natAbs ≤ infNormZ4 D := (infNormZ4_le_iff D _).mp le_rfl i
      omega)
    rw [hxD] at hx
    omega
  -- the pairing is the pairing of the curls of the two finest potentials
  have hpair := linkPair_potential_of_separated (aSeq := aSeq) (cubeSides M₀) h' h u' u
    (dblIter (cubeSides M₀) P.1) (dblIter (cubeSides M₀) P'.1) 1 1 J hpull hpull' hu hb'
    (fun i _ ↦ fineBlock4D_dblIter (cubeSides M₀) P.1 i)
    (fun i _ ↦ fineBlock4D_dblIter (cubeSides M₀) P'.1 i) ht0 ht0' hsep
  -- the finest lattice
  have hNM : ∀ μ, scaleBox4D J (cubeSides M₀) μ = 2 ^ J * M₀ := fun μ ↦
    scaleBox4D_apply J (cubeSides M₀) μ
  have hzJ : ∀ μ, dblIter (cubeSides M₀) P.1 J μ = dblIter (cubeSides M₀) P'.1 J μ +
      (((2 : ℤ) ^ J * D μ : ℤ) : ZMod (scaleBox4D J (cubeSides M₀) μ)) := fun μ ↦
    dblIter_add_intCast (cubeSides M₀) hz J μ
  have hdJ : 1 ≤ 2 ^ J * d := Nat.mul_le_mul h2J hd
  have htr : t < 4 * 2 ^ J := by omega
  have hsepJ : 66 + 8 * (4 * 2 ^ J) ≤ infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) := by
    rw [infNormZ4_two_pow_mul]
    have h1 : 2 ^ J * 98 ≤ 2 ^ J * infNormZ4 D := Nat.mul_le_mul_left _ hn
    omega
  have hRJ : infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) + 4 * 2 ^ J ≤
      2 ^ J * infNormZ4 D + 4 * 2 ^ J := by
    rw [infNormZ4_two_pow_mul]
  have hTJ : 2 ^ J * infNormZ4 D + 4 * 2 ^ J + 8 * (2 ^ J * d) + 1 <
      2 ^ J * infNormZ4 D + 4 * 2 ^ J + 8 * (2 ^ J * d) + 2 := by omega
  have hMJ : 2 * (2 ^ J * infNormZ4 D + 4 * 2 ^ J + 8 * (2 ^ J * d) + 2) + 2 < 2 ^ J * M₀ := by
    have h1 : 2 ^ J * (2 * infNormZ4 D + 16 * d + 15) ≤ 2 ^ J * M₀ :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ J * (2 * infNormZ4 D + 16 * d + 15) =
        2 * (2 ^ J * infNormZ4 D) + 16 * (2 ^ J * d) + 15 * 2 ^ J := by ring
    omega
  -- the norms
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
  have e4 : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e3 : (17 / (2 : ℝ) ^ J) ^ 2 = 289 / (4 : ℝ) ^ J := by
    rw [div_pow, e4]
    norm_num
  have hnorm : ∀ g : ∀ i : ℕ, Link4D (scaleBox4D i (cubeSides M₀)) → ℝ,
      ∀ Q : Plaquette4D (cubeSides M₀), (∀ Y : Link4D (cubeSides M₀) → ℝ,
        linkPair (g 0) Y = linPlaqCurl Y Q) → (∀ i, i < J → IsPull (g i) (g (i + 1))) →
      linkNormSq (g J) ≤ (17 / (2 : ℝ) ^ J) ^ 2 := by
    intro g Q hg hgp
    have hclg := closedNull_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hg
    have e1 := linkNormSq_level_le (cubeSides M₀) g J hgp hclg J le_rfl
    have e2 := linkNormSq_of_plaq_le (N := scaleBox4D 0 (cubeSides M₀)) hg
    rw [e3, le_div_iff₀ (by positivity)]
    linarith
  -- the fluxes
  have hside : ∀ ν : Fin 4, 2 * (4 * 2 ^ J + 1) < scaleBox4D J (cubeSides M₀) ν := by
    intro ν
    rw [hNM ν]
    have h1 : 2 ^ J * 11 ≤ 2 ^ J * M₀ := Nat.mul_le_mul_left _ (by omega)
    omega
  have hfluxOf : ∀ g : ∀ i : ℕ, Link4D (scaleBox4D i (cubeSides M₀)) → ℝ,
      ∀ Q : Plaquette4D (cubeSides M₀), (∀ Y : Link4D (cubeSides M₀) → ℝ,
        linkPair (g 0) Y = linPlaqCurl Y Q) → (∀ i, i < J → IsPull (g i) (g (i + 1))) →
      ∀ p : Plane, ∃ A : Link4D (scaleBox4D J (cubeSides M₀)) → ℝ,
        UnitCurl (dblIter (cubeSides M₀) Q.1 J) (4 * 2 ^ J) p A ∧
          linkPair (g J) A = if Q.2 = p then (4 : ℝ) ^ J else 0 := by
    intro g Q hg hgp p
    obtain ⟨⟨μ, ν⟩, hlt⟩ := p
    have hlt' : μ < ν := hlt
    have hne : μ ≠ ν := ne_of_lt hlt'
    have hclg := closedNull_of_plaq (N := scaleBox4D 0 (cubeSides M₀)) hg
    refine ⟨profileFieldE μ (liftProfile ν (dblIter (cubeSides M₀) Q.1 J)),
      unitCurl_liftProfile _ hlt' (hside ν), ?_⟩
    obtain ⟨b₀, w₀, hw₀, ha₀, he⟩ := flux_level (cubeSides M₀) g J hgp hclg Q.1 hne 1 J le_rfl
      (4 * 2 ^ J + 1) 1 0 _ (by omega) (readsCoord_liftProfile ν _)
      (affineNear_liftProfile ν _ (hside ν))
    have e1 : linkPair (g 0) (profileFieldE μ w₀) = linPlaqCurl (profileFieldE μ w₀) Q := hg _
    have e2 := linPlaqCurl_profile_of_affine Q hlt' hw₀ ha₀
    rw [mul_one] at e2
    exact he.trans (e1.trans e2)
  -- the pairing of the two finest potentials against the entry
  have hmain := hC (2 ^ J * M₀) (scaleBox4D J (cubeSides M₀)) hNM
    (dblIter (cubeSides M₀) P.1 J) (dblIter (cubeSides M₀) P'.1 J)
    (fun μ ↦ (2 : ℤ) ^ J * D μ) (2 ^ J * d) t (4 * 2 ^ J)
    (2 ^ J * infNormZ4 D + 4 * 2 ^ J) (2 ^ J * infNormZ4 D + 4 * 2 ^ J + 8 * (2 ^ J * d) + 2)
    hzJ hdJ htr hsepJ hRJ hTJ hMJ (h J) (h' J) (u J) (u' J) (17 / (2 : ℝ) ^ J)
    (17 / (2 : ℝ) ^ J) (fun p ↦ if P.2 = p then (4 : ℝ) ^ J else 0)
    (fun p ↦ if P'.2 = p then (4 : ℝ) ^ J else 0) (by positivity) (by positivity) hclJ hclJ' hT
    hT' (hnorm h P hh0 hpull) (hnorm h' P' hh0' hpull') hb hb' (hfluxOf h P hh0 hpull)
    (hfluxOf h' P' hh0' hpull')
  have hsum : ∑ p' : Plane, ∑ p : Plane,
      (if P'.2 = p' then (4 : ℝ) ^ J else 0) * (if P.2 = p then (4 : ℝ) ^ J else 0) *
        entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile p') (planeTile p) =
      (16 : ℝ) ^ J * entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile P'.2) (planeTile P.2) := by
    rw [Finset.sum_eq_single P'.2]
    · rw [Finset.sum_eq_single P.2]
      · rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow]
        norm_num
      · intro p _ hp
        rw [ite_eq_right (Ne.symm hp), mul_zero, zero_mul]
      · intro hp
        exact absurd (Finset.mem_univ _) hp
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right (Ne.symm hp'), zero_mul, zero_mul]
    · intro hp
      exact absurd (Finset.mem_univ _) hp
  rw [hsum] at hmain
  rw [hpair]
  refine hmain.trans ?_
  have c1 : ((2 ^ J * d : ℕ) : ℝ) = (2 : ℝ) ^ J * (d : ℝ) := by norm_num
  have c2 : ((4 * 2 ^ J : ℕ) : ℝ) = 4 * (2 : ℝ) ^ J := by norm_num
  have c3 : ((infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) : ℕ) : ℝ) =
      (2 : ℝ) ^ J * (infNormZ4 D : ℝ) := by
    rw [infNormZ4_two_pow_mul]
    norm_num
  have c4 : spanLength (4 * 2 ^ J) = 2 * (4 * (2 : ℝ) ^ J) + 1 := by
    unfold spanLength
    norm_num
  rw [c1, c2, c3, c4]
  exact level_error_le hX (by exact_mod_cast hd)
    (by exact_mod_cast (show 32 < infNormZ4 D by omega)) hC0

end

end Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrents4D
