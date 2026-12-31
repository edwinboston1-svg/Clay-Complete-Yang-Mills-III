/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FaceFieldOfACurrentWithNoDivergenceCarriedInABoxOfAPeriodicLattice4D
import Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjectionAtTheDisplacementOfTheirBoxes4D
import Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
import Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
import Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
import Aperanton.ExteriorApproximationForTheWilsonResidualPower4D

/-!
# The pairing of the potentials of two currents of a cubic torus at a separation, from their fluxes

Namespace `Aperanton.PairingOfTwoCurrentsOfACubicTorusAtASeparation4D`.

## What it binds

The link fields of a torus with `linkPair`, `curlPair`, `ClosedNull` (root 2499), `TailWithin`
(root 2503), `linkNormSq` (root 2417) with `linkNormSq_real` and `sum_backDiff_eq_zero`
(root 2588), `linPlaqCurl` (root 485), `shiftSite4D_eq_add_coordStep` (root 2531), `lift_dist`
(root 1772: a torus distance at most `t` is an integer step of the size at most `t`); the
periodic lattice of the side `M` with `TSite`, `TFace`, `red`, `curlLin` (root 2342); the face
field of a current with no divergence, `exists_face_field` (root 2605); the pairing of two face
fields against the entry of `ℤ⁴`, `exists_pairing_bound` (root 2603); the entry `entry` of the
lattice projection of `ℤ⁴` (root 1788) and the faces `planeTile` of the planes (root 1753);
`card_boxZ4` (root 2594).

## What it proves

1. `asT`, `ofT`, `linkPair_eq`, `linPlaqCurl_eq`, `curlPair_eq`: on the torus of four equal
   sides `M` the pairings of root 2499 of real link fields are the sums and the inner products
   of the curls `curlLin M` of root 2342.
2. `exists_red_of_dist`, `carried_of_tailWithin`: a current whose links have their tails within
   `t` of a site `z` is carried in the box of the radius `t` about `z`.
   `stepEquiv_symm_eq`, `div_of_closedNull`: a current that annihilates the closed fields has no
   divergence.
3. `sum_abs_face_le`: a field of the faces of the box of the radius `r` with the sum of squares
   at most `12 (2 r + 1)² a²` has the sum of absolute values at most `9 (2 r + 1)³ a`.
4. `UnitCurl z r p A`: the curl of the link field `A` at the faces of the box of the radius `r`
   about `z` is one in the plane `p` and zero in the five other planes. `flux_eq`: the pairing
   of a current with such a field is the flux of its face field through the plane `p`.
5. `exists_separated_pairing_bound`: THE PAIRING OF THE POTENTIALS OF TWO CURRENTS AT A
   SEPARATION. There is `C ≥ 0` such that on every torus `N` of four equal sides `M`, for two
   real currents `h`, `h'` that annihilate the closed fields, with tails within `t` of the
   sites `z` and `z'`, `z = z' + D`, with `linkNormSq h ≤ a²`, `linkNormSq h' ≤ a'²`, with
   potentials `u`, `u'` (`linkPair h Y = curlPair u Y` at every `Y`, the same for `h'`, `u'`)
   and with the fluxes `φ p`, `φ' p` read on fields of unit curl in the plane `p` on the boxes
   of the radius `r` about `z` and `z'`: if `1 ≤ d`, `t < r`, `66 + 8 r ≤ infNormZ4 D`,
   `infNormZ4 D + r ≤ R`, `R + 8 d + 1 < T` and `2 T + 2 < M` then

       |curlPair u' u - ∑ p', ∑ p, φ' p' · φ p · entry D (planeTile p') (planeTile p)|
         ≤ (128 / d⁴ + C · 8 r / (infNormZ4 D - 8 r)⁵) · 81 (2 r + 1)⁶ · a a'.

## From which hypotheses

Statement 5: the two currents annihilate the closed fields; their tails lie within `t < r` of
two sites at the displacement `D`; each has a potential; the inequalities between `d`, `r`,
`infNormZ4 D`, `R`, `T` and `M`. The fluxes are any numbers read on fields of unit curl.

## The constants at the values the hypotheses force

`C` is the constant of the steps of the entries of root 2594. For the pull through `J` levels of
the current of one face (`r` of the order `4 · 2^J`, `a a'` of the order `68 · 4^(-J)`, the
fluxes `4^J`, the displacement `2^J D₀`) the main term is `16^J` times an entry at `2^J D₀`, of
the order `|D₀|⁻⁴`; the factor `81 (2 r + 1)⁶ a a'` is of the order `1.5 · 10⁹ · 16^J`; so the
second error is of the order `5 · 10¹⁰ C / (|D₀| - 32)⁵`, free of `J`, and the first is
`1.9 · 10¹¹ · 16^J / d⁴`, small when `d` is large against `2^J |D₀|`, which the side allows
when `|D₀|` is a small share of the side of the coarsest lattice.

## The controls

A current with a divergence (one link) pairs with a gradient: the hypothesis `ClosedNull`
excludes it. The hypothesis `66 + 8 r ≤ infNormZ4 D` keeps every pair of faces of the two boxes
at a displacement of the sup norm at least `66`, where root 2594 bounds the steps of the
entries by the fifth power of the inverse distance.

## The field it works towards

The covariance of the Gaussian part of the weight of a level against the entry of the lattice
projection at a separation (the member `cov_leading` of the class of a level,
`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4, typed there with the
entry of root 1788), which the two-point clause and the four-point conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every level: by root 2503 that covariance at
a separation is `curlPair (u' J) (u J)` for the potentials of the two currents pulled through
`J` levels, and statement 5 gives it as the product of the two fluxes times the entry of `ℤ⁴`
at the displacement of the two centres. The tails and the norms of the pulled currents are
held by roots 2503 and 2588, the stapled average of a profile of one coordinate, which gives
their fluxes, by root 2537, and the limit of the entries at large distance by root 2350.

## The row

On file before this module (a search of the files of the library on 2026-12-25, 13:14 EST, and
of the statement index of 2026-12-22 23:22, 356,371 statements): the pairings `linkPair` and
`curlPair` with the potentials of the block steps in roots 2499, 2503, 2524, 2531, 2547, 2600,
2602 and 2608; the pairing of a current with the potential of another at a separation as the
pairing of the curls of the two finest potentials (`linkPair_potential_of_separated`, root 2503,
with `TailWithin`); the projection `projMat (allCurls M)` on the curls of the periodic lattice
in roots 2342, 2353, 2595 and 2603; `lift_dist` of root 1772, a torus distance as an integer
displacement, which statement 2 uses. This module joins the two families (the eight modules of
the first and the four of the second are disjoint): it reads the pairings of root 2499 in the
letters of root 2342.

## The proofs

Statement 5: on a torus of four equal sides the letters are those of root 2342 (statement 1);
each current is carried in a box and has no divergence (statement 2), so it has a face field
with the sum of squares at most `12 (2 r + 1)²` times its own (`exists_face_field`); the
potentials turn the face fields into the hypotheses of `exists_pairing_bound`; the sums of the
face fields over the box are the fluxes (statement 4) and their sums of absolute values are
bounded by statement 3.
-/

namespace Aperanton.PairingOfTwoCurrentsOfACubicTorusAtASeparation4D

open WithLp
open scoped RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.RescaledOffDiagShellBound4D (torusCoordDist)
open Aperanton.ExteriorApproximationForTheWilsonResidualPower4D (lift_dist)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair ClosedNull)
open Aperanton.PairingOfACurrentWithThePotentialOfAnotherAndItsLocalTermsAtASeparation4D
  (TailWithin)
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
  (backDiff_apply sum_backDiff_eq_zero linkNormSq_real)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.FormOfJBlockStepsOnAProfileOfOneCoordinateFromBelowByItsSquaredIncrements4D
  (shiftSite4D_eq_add_coordStep)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.ThirdDifferencesOfTheGreenFunction4D (card_boxZ4 infNormZ4_le_iff)
open Aperanton.TheTotalSizeOfACompactPrimitiveForALatticeCurl (spanLength)
open Aperanton.ExcessVarianceOfTheFreeLatticeFieldIsBoundedBelowAtEverySideOfTheBox4D
open Aperanton.FaceFieldOfACurrentCarriedInABox4D (Carried exists_face_field)
open Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjection4D (exists_pairing_bound)

set_option autoImplicit false
noncomputable section

variable {M : ℕ}

/-! ## The torus of four equal sides in the letters of the periodic lattice -/

/-- The four equal sides `M`. -/
abbrev cubeSides (M : ℕ) : Fin 4 → ℕ := fun _ ↦ M

/-- A real link field of the torus of four equal sides `M` as a link function of the periodic
lattice. -/
def asT (h : Link4D (cubeSides M) → ℝ) : TSite M → Fin 4 → ℝ := fun τ j ↦ h (τ, j)

/-- A link function of the periodic lattice as a real link field of the torus. -/
def ofT (A : TSite M → Fin 4 → ℝ) : Link4D (cubeSides M) → ℝ := fun ℓ ↦ A ℓ.1 ℓ.2

theorem asT_ofT (A : TSite M → Fin 4 → ℝ) : asT (ofT A) = A := rfl

/-- The pairing of two real link fields as a sum over the sites and the directions. -/
theorem linkPair_eq [NeZero M] (h Y : Link4D (cubeSides M) → ℝ) :
    linkPair h Y = ∑ τ : TSite M, ∑ j : Fin 4, asT h τ j * asT Y τ j := by
  unfold linkPair
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

/-- The curl of a real link field at a plaquette is the curl of root 2342 at the face. -/
theorem linPlaqCurl_eq (A : Link4D (cubeSides M) → ℝ) (f : TFace M) :
    linPlaqCurl A f = curlLin M (asT A) f := by
  have hs : ∀ ν : Fin 4, shiftSite4D (N := cubeSides M) f.1 ν = f.1 + Pi.single ν 1 :=
    fun ν ↦ shiftSite4D_eq_add_coordStep f.1 ν
  have h1 : linPlaqCurl A f =
      A (f.1, f.2.1.1) + A (shiftSite4D (N := cubeSides M) f.1 f.2.1.1, f.2.1.2) -
        A (shiftSite4D (N := cubeSides M) f.1 f.2.1.2, f.2.1.1) - A (f.1, f.2.1.2) := rfl
  rw [h1, hs, hs, curlLin_apply]
  unfold asT
  ring

/-- The pairing of the curls of two real link fields is the inner product of their curls. -/
theorem curlPair_eq [NeZero M] (u Y : Link4D (cubeSides M) → ℝ) :
    curlPair u Y = ⟪curlLin M (asT u), curlLin M (asT Y)⟫ := by
  unfold curlPair
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun P _ ↦ by rw [linPlaqCurl_eq, linPlaqCurl_eq]

/-! ## A current with tails near a site, and with no divergence -/

/-- A site of the torus within the sup distance `t` of a site `z` is `z` plus the class of a
site of `ℤ⁴` of the sup norm at most `t`. -/
theorem exists_red_of_dist [NeZero M] {τ z : TSite M} {t : ℕ}
    (h : siteInfDist (N := cubeSides M) τ z ≤ t) :
    ∃ x : SiteZ4, infNormZ4 x ≤ t ∧ z + red M x = τ := by
  have hco : ∀ μ : Fin 4, torusCoordDist M (z μ) (τ μ) ≤ t := by
    intro μ
    have h1 : torusCoordDist M (τ μ) (z μ) ≤ t := by
      unfold siteInfDist at h
      exact Finset.sup_le_iff.mp h μ (Finset.mem_univ μ)
    unfold torusCoordDist at h1 ⊢
    rw [min_comm]
    exact h1
  choose k hk1 hk2 using fun μ ↦ lift_dist (z μ) (τ μ) (hco μ)
  exact ⟨k, (infNormZ4_le_iff k t).mpr hk1, funext hk2⟩

/-- A current whose links have their tails within `t` of the site `z` is carried in the box of
the radius `t` about `z`. -/
theorem carried_of_tailWithin [NeZero M] {h : Link4D (cubeSides M) → ℝ} {z : TSite M} {t : ℕ}
    (hT : TailWithin h z t) : Carried z t (asT h) := by
  intro τ hτ j
  by_contra hne
  obtain ⟨x, hx, hxe⟩ := exists_red_of_dist (hT (τ, j) hne)
  exact hτ x hx hxe

/-- The site one step back along `μ`. -/
theorem stepEquiv_symm_eq [NeZero M] (x : TSite M) (μ : Fin 4) :
    (stepEquiv (M := cubeSides M) μ).symm x = x - Pi.single μ 1 := by
  funext ρ
  have e : (stepEquiv (M := cubeSides M) μ).symm x ρ = Function.update x μ (x μ - 1) ρ := rfl
  rw [e]
  by_cases h : ρ = μ
  · subst h
    simp
  · rw [Function.update_of_ne h, Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]

/-- A current that annihilates the closed fields has no divergence. -/
theorem div_of_closedNull [NeZero M] {h : Link4D (cubeSides M) → ℝ} (hcl : ClosedNull h)
    (τ : TSite M) : ∑ j : Fin 4, (asT h τ j - asT h (τ - Pi.single j 1) j) = 0 := by
  have h0 := sum_backDiff_eq_zero hcl τ
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h0
  rw [backDiff_apply, stepEquiv_symm_eq]
  rfl

/-! ## The sum of the absolute values of a field of the faces of a box -/

/-- A field of the faces of the box of the radius `r` with the sum of squares at most
`12 (2 r + 1)² a²` has the sum of absolute values at most `9 (2 r + 1)³ a`. -/
theorem sum_abs_face_le (r : ℕ) (β : SiteZ4 → Plane → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hβ : ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p ^ 2 ≤ 12 * spanLength r ^ 2 * a ^ 2) :
    ∑ x ∈ boxZ4 r, ∑ p : Plane, |β x p| ≤ 9 * spanLength r ^ 3 * a := by
  have hs : 0 < spanLength r := by
    unfold spanLength
    positivity
  have e1 : ∀ F : SiteZ4 → Plane → ℝ, ∑ x ∈ boxZ4 r, ∑ p : Plane, F x p =
      ∑ z ∈ boxZ4 r ×ˢ (Finset.univ : Finset Plane), F z.1 z.2 := fun F ↦
    (Finset.sum_product' (boxZ4 r) Finset.univ F).symm
  have h1 : (∑ x ∈ boxZ4 r, ∑ p : Plane, |β x p|) ^ 2 ≤
      ((boxZ4 r ×ˢ (Finset.univ : Finset Plane)).card : ℝ) *
        ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p ^ 2 := by
    rw [e1 (fun x p ↦ |β x p|), e1 (fun x p ↦ β x p ^ 2)]
    have e := sq_sum_le_card_mul_sum_sq (s := boxZ4 r ×ˢ (Finset.univ : Finset Plane))
      (f := fun z : SiteZ4 × Plane ↦ |β z.1 z.2|)
    simp only [sq_abs] at e
    exact e
  have hcard : ((boxZ4 r ×ˢ (Finset.univ : Finset Plane)).card : ℝ) =
      6 * spanLength r ^ 4 := by
    rw [Finset.card_product, card_boxZ4, Finset.card_univ,
      show Fintype.card Plane = 6 by decide]
    unfold spanLength
    push_cast
    ring
  rw [hcard] at h1
  have h0 : 0 ≤ spanLength r ^ 6 * a ^ 2 := by positivity
  have h2 : 0 ≤ 6 * spanLength r ^ 4 := by positivity
  have h3 : 0 ≤ 9 * spanLength r ^ 3 * a := by positivity
  refine le_of_sq_le_sq ?_ h3
  calc (∑ x ∈ boxZ4 r, ∑ p : Plane, |β x p|) ^ 2
      ≤ 6 * spanLength r ^ 4 * (12 * spanLength r ^ 2 * a ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hβ h2)
    _ = 72 * (spanLength r ^ 6 * a ^ 2) := by ring
    _ ≤ 81 * (spanLength r ^ 6 * a ^ 2) := by linarith
    _ = (9 * spanLength r ^ 3 * a) ^ 2 := by ring

/-! ## Fields of unit curl and the fluxes of a face field -/

/-- The curl of the link field `A` at the faces of the box of the radius `r` about the site `z`
is one in the plane `p` and zero in the other planes. -/
def UnitCurl {N : Fin 4 → ℕ} (z : Site4D N) (r : ℕ) (p : Plane) (A : Link4D N → ℝ) : Prop :=
  ∀ x : SiteZ4, infNormZ4 x ≤ r → ∀ p' : Plane,
    linPlaqCurl A ((fun μ ↦ z μ + ((x μ : ℤ) : ZMod (N μ)) : Site4D N), p') =
      if p' = p then 1 else 0

/-- The pairing of a current with a field of unit curl in the plane `p` on the box is the flux
of its face field through `p`. -/
theorem flux_eq [NeZero M] {z : TSite M} {r : ℕ} {h : Link4D (cubeSides M) → ℝ}
    {β : SiteZ4 → Plane → ℝ}
    (hβ : ∀ A : TSite M → Fin 4 → ℝ, ∑ τ : TSite M, ∑ j : Fin 4, asT h τ j * A τ j =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * curlLin M A (z + red M x, p))
    {p : Plane} {A : Link4D (cubeSides M) → ℝ} (hA : UnitCurl (N := cubeSides M) z r p A) :
    linkPair h A = ∑ x ∈ boxZ4 r, β x p := by
  rw [linkPair_eq, hβ (asT A)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : infNormZ4 x ≤ r := (mem_boxZ4_iff _ _).mp hx
  have hcurl : ∀ p' : Plane,
      curlLin M (asT A) (z + red M x, p') = if p' = p then 1 else 0 := by
    intro p'
    rw [← linPlaqCurl_eq]
    exact hA x hx' p'
  rw [Finset.sum_eq_single p]
  · rw [hcurl p, ite_eq_left rfl, mul_one]
  · intro p' _ hp'
    rw [hcurl p', ite_eq_right hp', mul_zero]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-! ## The pairing of the potentials of two currents at a separation -/

/-- **THE PAIRING OF THE POTENTIALS OF TWO CURRENTS OF A TORUS OF FOUR EQUAL SIDES AT A
SEPARATION, FROM THEIR FLUXES AND THE ENTRY OF THE LATTICE PROJECTION OF `ℤ⁴`.** -/
theorem exists_separated_pairing_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (∀ μ, N μ = M) →
      ∀ (z z' : Site4D N) (D : SiteZ4) (d t r R T : ℕ),
        (∀ μ, z μ = z' μ + ((D μ : ℤ) : ZMod (N μ))) →
        1 ≤ d → t < r → 66 + 8 * r ≤ infNormZ4 D → infNormZ4 D + r ≤ R → R + 8 * d + 1 < T →
        2 * T + 2 < M →
        ∀ (h h' u u' : Link4D N → ℝ) (a a' : ℝ) (φ φ' : Plane → ℝ), 0 ≤ a → 0 ≤ a' →
          ClosedNull h → ClosedNull h' → TailWithin h z t → TailWithin h' z' t →
          linkNormSq h ≤ a ^ 2 → linkNormSq h' ≤ a' ^ 2 →
          (∀ Y : Link4D N → ℝ, linkPair h Y = curlPair u Y) →
          (∀ Y : Link4D N → ℝ, linkPair h' Y = curlPair u' Y) →
          (∀ p : Plane, ∃ A : Link4D N → ℝ, UnitCurl z r p A ∧ linkPair h A = φ p) →
          (∀ p : Plane, ∃ A : Link4D N → ℝ, UnitCurl z' r p A ∧ linkPair h' A = φ' p) →
          |curlPair u' u - ∑ p' : Plane, ∑ p : Plane,
              φ' p' * φ p * entry D (planeTile p') (planeTile p)| ≤
            (128 / (d : ℝ) ^ 4 + C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5) *
              (81 * spanLength r ^ 6 * (a * a')) := by
  obtain ⟨C, hC0, hC⟩ := exists_pairing_bound
  refine ⟨C, hC0, ?_⟩
  intro M N inst hN
  obtain rfl : N = cubeSides M := funext hN
  have : NeZero M := inst 0
  intro z z' D d t r R T hz hd htr hND hR hT hM h h' u u' a a' φ φ' ha ha' hcl hcl' hT1 hT1'
    hn hn' hb hb' hφ hφ'
  have hs : 0 < spanLength r := by
    unfold spanLength
    positivity
  have hzz : (z : TSite M) = z' + red M D := funext fun μ ↦ hz μ
  have hM' : 2 * r + 2 < M := by omega
  -- the face fields of the two currents
  obtain ⟨β, hβ1, hβ2⟩ := exists_face_field (M := M) (c := z) htr hM'
    (carried_of_tailWithin hT1) (div_of_closedNull hcl)
  obtain ⟨β', hβ1', hβ2'⟩ := exists_face_field (M := M) (c := z') htr hM'
    (carried_of_tailWithin hT1') (div_of_closedNull hcl')
  -- the two potentials in the letters of the periodic lattice
  have hu : ∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M (asT u), curlLin M A⟫ =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β x p * curlLin M A (z' + red M D + red M x, p) := by
    intro A
    rw [← hzz, ← hβ1 A]
    have e := hb (ofT A)
    rw [linkPair_eq, curlPair_eq] at e
    exact e.symm
  have hu' : ∀ A : TSite M → Fin 4 → ℝ, ⟪curlLin M (asT u'), curlLin M A⟫ =
      ∑ x ∈ boxZ4 r, ∑ p : Plane, β' x p * curlLin M A (z' + red M x, p) := by
    intro A
    rw [← hβ1' A]
    have e := hb' (ofT A)
    rw [linkPair_eq, curlPair_eq] at e
    exact e.symm
  have hmain := hC M z' D d r R T hd hND hR hT hM (asT u) (asT u') β β' hu hu'
  -- the fluxes
  have hflux : ∀ p : Plane, ∑ x ∈ boxZ4 r, β x p = φ p := by
    intro p
    obtain ⟨A, hA1, hA2⟩ := hφ p
    rw [← hA2]
    exact (flux_eq hβ1 hA1).symm
  have hflux' : ∀ p : Plane, ∑ x ∈ boxZ4 r, β' x p = φ' p := by
    intro p
    obtain ⟨A, hA1, hA2⟩ := hφ' p
    rw [← hA2]
    exact (flux_eq hβ1' hA1).symm
  -- the sums of the absolute values of the two face fields
  have hn2 : ∑ τ : TSite M, ∑ j : Fin 4, asT h τ j ^ 2 ≤ a ^ 2 := by
    have e := linkNormSq_real h
    rw [e] at hn
    exact hn
  have hn2' : ∑ τ : TSite M, ∑ j : Fin 4, asT h' τ j ^ 2 ≤ a' ^ 2 := by
    have e := linkNormSq_real h'
    rw [e] at hn'
    exact hn'
  have h12 : 0 ≤ 12 * spanLength r ^ 2 := by positivity
  have hl1 := sum_abs_face_le r β ha (hβ2.trans (mul_le_mul_of_nonneg_left hn2 h12))
  have hl1' := sum_abs_face_le r β' ha' (hβ2'.trans (mul_le_mul_of_nonneg_left hn2' h12))
  -- the conclusion
  rw [curlPair_eq]
  simp only [hflux, hflux'] at hmain
  refine hmain.trans ?_
  have hE : 0 ≤ 128 / (d : ℝ) ^ 4 + C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5 := by
    have h1 : (0 : ℝ) ≤ (infNormZ4 D : ℝ) - 8 * r := by
      have h2 : ((8 * r : ℕ) : ℝ) ≤ (infNormZ4 D : ℝ) := by
        exact_mod_cast (show 8 * r ≤ infNormZ4 D by omega)
      push_cast at h2
      linarith
    have h3 : (0 : ℝ) ≤ C * (8 * r) / ((infNormZ4 D : ℝ) - 8 * r) ^ 5 :=
      div_nonneg (mul_nonneg hC0 (by positivity)) (pow_nonneg h1 5)
    have h4 : (0 : ℝ) ≤ 128 / (d : ℝ) ^ 4 := by positivity
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hE
  have h9 : 0 ≤ 9 * spanLength r ^ 3 * a' := by positivity
  calc (∑ x' ∈ boxZ4 r, ∑ p' : Plane, |β' x' p'|) * ∑ x ∈ boxZ4 r, ∑ p : Plane, |β x p|
      ≤ (9 * spanLength r ^ 3 * a') * (9 * spanLength r ^ 3 * a) :=
        mul_le_mul hl1' hl1
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h9
    _ = 81 * spanLength r ^ 6 * (a * a') := by ring

end

end Aperanton.PairingOfTwoCurrentsOfACubicTorusAtASeparation4D
