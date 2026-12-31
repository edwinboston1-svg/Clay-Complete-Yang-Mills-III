/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
/-!
# One block step with its normalisers is convex in all links and frames up to its defects

Namespace `Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field `V`, on a whole torus.
`stepPart L m a b V U r` is what the step adds to the potential of the fine field `U`: `m` times the
energies of the frames `r` of all coarse sites with the logarithms of their normalisers, minus the
logarithms of the laws of all coarse links with the sharpness `a`, and `b` times the squares of the
distances from the unit of the frames that are held, one at every fine site (that of its own
block). `StepTriple` reads three fields and frames: every cell, every line and every held frame is a
triple with a number, and the defects of the middle one are bounded by further numbers, given for
each coarse site, each coarse link and each fine site. `cellGain` is the sum of the squares of the
changes of all frames and all links in the cube of a coarse site.

## What it proves

1. `sum_nearSum`, `sum_two_ends`, `sum_sitePlaqs_le`: sums over the coarse torus with their
   multiplicities `(2 n + 1) ^ 4`, `8` and `81`.
2. `second_step_ge`: if the weight of the fine field pays `κ / 2` times the squares of the changes
   of the plaquettes, the potential with the step pays a quarter of it, and `θ m / 4`, `3 θ' a / 8`
   and `b / 2` times the squares of the changes of the framed links, the lines and the held frames,
   less `stepLoss`, the sum of the defects times the squares of the numbers.
3. `sum_cellGain_le`: ALL CELLS ARE PAID by these three sums, with `3125000000000 L ^ 6` in front.
4. `second_step_cells_ge`: ONE BLOCK STEP WITH ALL ITS NORMALISERS IS CONVEX IN ALL ITS LINKS AND
   FRAMES: the second difference is at least `K` times the sum of `cellGain`, less the defects, for
   every `K` that the sharpnesses pay.
5. `second_wilson_ge`: Wilson's energy pays the plaquettes, up to their defects.

## The proof

The lower bounds at every coarse site and at every coarse link are added up. The part `θ` is chosen
so that the plaquettes pay the frames, the part `θ'` so that the frames pay the lines. By
`cells_near` every link and every frame is bounded by sums at the coarse sites up to two steps away.

## The row

The parts at one site and at one link stand before it; here the whole step stands as one form, with
the defects as a sum of local terms, so a defect counts only where the cells move.

## The constants at the values the hypotheses force

`K` of the order `κ L^(-14)` for sharpnesses `m`, `a`, `b` of the order `κ` and `κ / L ^ 2`. AGAINST
THE QUANTITY IT STANDS BESIDE: `stepLoss` has the factor `110000000 L ^ 8 η`, so the defects have to
be below a power of `1 / L`; the side `L` is free of the coupling.

## The controls

Three equal configurations: all sides are zero. The forged claim leaves the held frames out, `b = 0`
with the gain of all cells: a turn of the whole field with its frames keeps the potential and moves
the cells.

## The field it works towards

The gap of the potential of one block step over the weight of Wilson in all variables, which the
exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of the
end theorem of SU(2) (root 2935).

## The names it supplies

`sum_translate`; `sum_next`; `sum_nearSum`; `sum_two_ends`; `sum_sitePlaqs_le`; `stepPart`;
`StepTriple`; `stepLoss`; `second_step_ge`; `nearFine`; `mem_nearFine`; `card_nearFine_le`;
`cellGain`; `heldGain`; `heldGain_nonneg`; `sum_heldGain`; `exists_line_le`; `cells_numbers`;
`cellGain_le`; `sum_cellGain_le`; `second_step_cells_ge`; `second_wilson_ge`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every coarse
field; every sharpness that is at least zero.
-/

set_option autoImplicit false

namespace Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg card_cubeLinks_le)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.LinkFieldsOnABox4D (Pt sites mem_sites)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  cubeBox midBlock exists_place)
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D (Within)
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D (nearSum
  le_nearSum nearSum_nonneg within_of_near)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. Sums over the coarse torus -/

section Sums

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {L : ℕ}

theorem sum_translate (F : Site4D Nc → ℝ) (t : Site4D Nc) : ∑ y, F (y + t) = ∑ y, F y :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl

theorem sum_next (F : Site4D Nc → ℝ) (ν : Fin 4) : ∑ y, F (shiftSite4D y ν) = ∑ y, F y := by
  have h : ∀ y : Site4D Nc, F (shiftSite4D y ν) =
      F (y + Pi.single ν ((1 : ℕ) : ZMod (Nc ν))) := fun y ↦ by
    rw [← along_one]
    rfl
  rw [Finset.sum_congr rfl fun y _ ↦ h y]
  exact sum_translate F _

theorem sum_nearSum (n : ℕ) (F : Site4D Nc → ℝ) :
    ∑ y, nearSum n F y = (2 * (n : ℝ) + 1) ^ 4 * ∑ y, F y := by
  have h : ∀ c ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (2 * n + 1),
      ∑ y : Site4D Nc, F (pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c) = ∑ y, F y := fun c _ ↦ by
    have e : ∀ y : Site4D Nc, pt (fun μ ↦ y μ - (n : ZMod (Nc μ))) c =
        y + fun μ ↦ ((c μ : ℕ) : ZMod (Nc μ)) - n := fun y ↦ funext fun μ ↦ by
      change y μ - (n : ZMod (Nc μ)) + ((c μ : ℕ) : ZMod (Nc μ)) =
        y μ + (((c μ : ℕ) : ZMod (Nc μ)) - n)
      ring
    simp only [e]
    exact sum_translate F _
  unfold nearSum
  rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- Every coarse site is an end of eight coarse links. -/
theorem sum_two_ends (F : Site4D Nc → ℝ) :
    ∑ ℓ : Link4D Nc, (F ℓ.1 + F (shiftSite4D ℓ.1 ℓ.2)) = 8 * ∑ y, F y := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ ν : Fin 4, ∑ y : Site4D Nc, (F y + F (shiftSite4D y ν)) = 2 * ∑ y, F y := fun ν ↦ by
    rw [Finset.sum_add_distrib, sum_next]
    ring
  rw [Finset.sum_congr rfl fun ν _ ↦ h ν, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

variable [∀ μ, NeZero (Nf μ)]

/-- Every plaquette lies in at most `81` cubes. -/
theorem sum_sitePlaqs_le {f : Plaquette4D Nf → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ y : Site4D Nc, ∑ p ∈ sitePlaqs L y, f p ≤ 81 * ∑ p, f p := by
  calc ∑ y : Site4D Nc, ∑ p ∈ sitePlaqs L y, f p
      ≤ ∑ y : Site4D Nc, ∑ p : Plaquette4D Nf,
          if ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y then f p else 0 := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        unfold sitePlaqs
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases h1 : ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y
        · simp only [h1, true_and, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact hf p
        · simp only [h1, false_and, ↓reduceIte, le_refl]
    _ = ∑ p : Plaquette4D Nf, ∑ y : Site4D Nc,
          if ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y then f p else 0 := Finset.sum_comm
    _ ≤ ∑ p : Plaquette4D Nf, 81 * f p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf p)
        exact_mod_cast card_cubeLinks_le (Nc := Nc) L ((p.1, p.2.1.1) : Link4D Nf)
    _ = 81 * ∑ p, f p := (Finset.mul_sum _ _ _).symm

end Sums

/-! ## 2. The potential of one block step over any weight of the fine field -/

section Step

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **WHAT ONE BLOCK STEP ADDS TO THE POTENTIAL OF THE FINE FIELD**, over the coarse field `V`: the
energies of the frames of all coarse sites with the logarithms of their normalisers, the logarithms
of the laws of all coarse links, and the energy that holds the frame of every fine site in its own
block at the unit. -/
def stepPart (L : ℕ) (m a b : ℝ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : ℝ :=
  ∑ y, (m * siteEnergy χ (cubeLinks L y) U (framesAt r y) +
      Real.log (siteNorm χ m (cubeLinks L y) U)) +
    ∑ ℓ, -Real.log (linkLaw χ a L (blockWeight L) U r ℓ (V ℓ)) +
      b * ∑ z, ‖quat (r (coarseOf L z, z)) - 1‖ ^ 2

/-- **THREE CONFIGURATIONS OF A BLOCK STEP WITH THEIR NUMBERS.** At every coarse site the cells of
its cube are triples with the number `cs y`, and `ηs y` bounds the distances from the unit of the
plaquettes and of the framed links there and the mean energy of the frames under their own weight.
At every coarse link the lines are triples with the number `cl ℓ`, and `ηl ℓ` bounds their distance
from the value of the link and the mean of this distance under the law of the link; and either the
lines do not move, or the framed links at the link are near the unit. The frames that are held are
triples with the numbers `co z` at the distance `ηo z` from the unit. -/
structure StepTriple (L : ℕ) (m a : ℝ) (V : Link4D Nc → SU2Group)
    (U : Fin 3 → Link4D Nf → SU2Group) (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group)
    (cs ηs : Site4D Nc → ℝ) (cl ηl : Link4D Nc → ℝ) (co ηo : Site4D Nf → ℝ) : Prop where
  cs0 : ∀ y, 0 ≤ cs y
  ηs0 : ∀ y, 0 ≤ ηs y
  cl0 : ∀ ℓ, 0 ≤ cl ℓ
  links : ∀ y, ∀ e ∈ cubeLinks L y, Mid (fun s ↦ U s e) (cs y)
  frames : ∀ y z, NearBlock L y z → Mid (fun s ↦ r s (y, z)) (cs y)
  plaqs : ∀ y, ∀ p ∈ sitePlaqs L y, ‖quat (plaquetteHolonomy4D (U 2) p) - 1‖ ≤ ηs y
  framed : ∀ y, ∀ e ∈ cubeLinks L y,
    ‖quat (framedLink (U 1) (framesAt (r 1) y) e) - 1‖ ≤ ηs y
  mean : ∀ y, gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y) (U 1) q)
    (siteEnergy χ (cubeLinks L y) (U 1)) ≤ ηs y ^ 2
  lines : ∀ y ν, ∀ b ∈ midBlock L,
    Mid (fun s ↦ framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) (cl (y, ν))
  value : ∀ y ν, ∀ b ∈ midBlock L,
    ‖quat (framedLine L (U 1) (r 1) (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν))‖ ≤ ηl (y, ν)
  lineMean : ∀ y ν, ∀ b ∈ midBlock L, gibbsMean (probHaar SU2Group)
    (valueEnergy a L (blockWeight L) (U 1) (r 1) (y, ν))
      (fun u ↦ ‖quat (framedLine L (U 1) (r 1) (y, ν) (pt (cubeBase L y) b)) - quat u‖) ≤
        ηl (y, ν)
  still : ∀ y ν, cl (y, ν) = 0 ∨ ∃ δ : ℝ, 0 ≤ δ ∧ 208 * L * δ ≤ 1 ∧
    ∀ e ∈ cubeLinks L y, ‖quat (framedLink (U 2) (framesAt (r 2) y) e) - 1‖ ≤ δ
  own : ∀ z, Mid (fun s ↦ r s (coarseOf L z, z)) (co z)
  ownNear : ∀ z, ‖quat (r 1 (coarseOf L z, z)) - 1‖ ≤ ηo z

variable {L : ℕ} {m a : ℝ} {V : Link4D Nc → SU2Group} {U : Fin 3 → Link4D Nf → SU2Group}
  {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group} {cs ηs : Site4D Nc → ℝ} {cl ηl : Link4D Nc → ℝ}
  {co ηo : Site4D Nf → ℝ}

/-- **WHAT THE DEFECTS COST**: the sums over the coarse sites, the coarse links and the fine sites
of the defects times the squares of the numbers of the triples. -/
def stepLoss (L : ℕ) (m a b : ℝ) (cs ηs : Site4D Nc → ℝ) (cl ηl : Link4D Nc → ℝ)
    (co ηo : Site4D Nf → ℝ) : ℝ :=
  m * ∑ y, 110000000 * (L : ℝ) ^ 8 * ((ηs y + ηs y ^ 2 + cs y ^ 2) * cs y ^ 2) +
    a * ∑ ℓ, 16 * (ηl ℓ + cl ℓ ^ 2) * cl ℓ ^ 2 + 2 * b * ∑ z, ηo z * co z ^ 2

/-- **ONE BLOCK STEP WITH ALL ITS NORMALISERS IS CONVEX UP TO ITS DEFECTS.** Let the weight of the
fine field have a second difference of at least `κ / 2` times the sum of the squares of the changes
of the plaquettes, less `e₀`. Then the potential of the fine field and of the frames over a held
coarse field has a second difference of at least a quarter of that sum, and in addition parts of the
sums of the squares of the changes of all framed links, of all lines and of all frames that are
held, less `e₀` and the cost of the defects. -/
theorem second_step_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : StepTriple L m a V U r cs ηs cl ηl co ηo) (hm : 0 ≤ m) (ha : 0 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    {κ θ θ' e₀ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ' : 0 ≤ θ') (hθ1' : θ' ≤ 1)
    (h1 : θ * (m * (46656 * L ^ 6)) * 81 ≤ κ / 4)
    (h2 : θ' * (a * (2601 * L ^ 2)) * 8 ≤ θ * m / 4) {Ψ : (Link4D Nf → SU2Group) → ℝ}
    (hΨ : κ / 2 * ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 - e₀ ≤
      second fun s ↦ Ψ (U s)) :
    κ / 4 * ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 +
        θ * m / 4 * ∑ y, siteGain L U r y + 3 / 8 * (θ' * a) * ∑ ℓ, lineGain L U r ℓ +
          b / 2 * ∑ z, ends (fun s ↦ r s (coarseOf L z, z)) ^ 2 -
            (e₀ + stepLoss L m a b cs ηs cl ηl co ηo) ≤
      second fun s ↦ Ψ (U s) + stepPart L m a b V (U s) (r s) := by
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by
    rw [hP]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ y, siteGain L U r y := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun y _ ↦ siteGain_nonneg y
  obtain ⟨Q, hQ⟩ : ∃ Q : Site4D Nc → ℝ, ∀ y, Q y =
    ∑ p ∈ sitePlaqs L y, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have Q1 : ∑ y, Q y ≤ 81 * P := by
    rw [hP, Finset.sum_congr rfl fun y _ ↦ hQ y]
    exact sum_sitePlaqs_le fun _ ↦ sq_nonneg _
  -- the coarse sites
  have s1 : θ * (m / 2 * S) - θ * (m * (46656 * L ^ 6 * ∑ y, Q y)) -
      m * ∑ y, 110000000 * (L : ℝ) ^ 8 * ((ηs y + ηs y ^ 2 + cs y ^ 2) * cs y ^ 2) ≤
        second fun s ↦ ∑ y, (m * siteEnergy χ (cubeLinks L y) (U s) (framesAt (r s) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (U s))) := by
    rw [second_sum Finset.univ fun s y ↦ m * siteEnergy χ (cubeLinks L y) (U s)
      (framesAt (r s) y) + Real.log (siteNorm χ m (cubeLinks L y) (U s))]
    have e : θ * (m / 2 * S) - θ * (m * (46656 * L ^ 6 * ∑ y, Q y)) -
        m * ∑ y, 110000000 * (L : ℝ) ^ 8 * ((ηs y + ηs y ^ 2 + cs y ^ 2) * cs y ^ 2) =
          ∑ y, (θ * (m / 2 * siteGain L U r y) - θ * (m * (46656 * L ^ 6 * Q y)) -
            m * (110000000 * (L : ℝ) ^ 8 * ((ηs y + ηs y ^ 2 + cs y ^ 2) * cs y ^ 2))) := by
      rw [hS]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [hQ y]
    exact second_site_ge hL hNf h4 hm hθ hθ1 (h.cs0 y) (h.ηs0 y) (h.links y) (h.frames y)
      (h.plaqs y) (h.framed y) (h.mean y)
  -- the coarse links
  have s2 : θ' * (a * (3 / 8 * ∑ ℓ, lineGain L U r ℓ)) - θ' * (a * (2601 * L ^ 2 * (8 * S))) -
      a * ∑ ℓ, 16 * (ηl ℓ + cl ℓ ^ 2) * cl ℓ ^ 2 ≤
        second fun s ↦ ∑ ℓ, -Real.log (linkLaw χ a L (blockWeight L) (U s) (r s) ℓ (V ℓ)) := by
    rw [second_sum Finset.univ fun s ℓ ↦
      -Real.log (linkLaw χ a L (blockWeight L) (U s) (r s) ℓ (V ℓ))]
    have e : θ' * (a * (3 / 8 * ∑ ℓ, lineGain L U r ℓ)) - θ' * (a * (2601 * L ^ 2 * (8 * S))) -
        a * ∑ ℓ, 16 * (ηl ℓ + cl ℓ ^ 2) * cl ℓ ^ 2 =
          ∑ ℓ, (θ' * (a * (3 / 8 * lineGain L U r ℓ)) - θ' * (a * (2601 * L ^ 2 *
            (siteGain L U r ℓ.1 + siteGain L U r (shiftSite4D ℓ.1 ℓ.2)))) -
              a * (16 * (ηl ℓ + cl ℓ ^ 2) * cl ℓ ^ 2)) := by
      rw [hS, ← sum_two_ends]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    obtain ⟨y, ν⟩ := ℓ
    rcases h.still y ν with h0 | ⟨δ, hδ⟩
    · exact second_link_ge (δ := 0) hL hNf h4 ha hθ' hθ1' (h.cl0 _) (h.lines y ν) (h.value y ν)
        (h.lineMean y ν) (Or.inl h0)
    · exact second_link_ge (δ := δ) hL hNf h4 ha hθ' hθ1' (h.cl0 _) (h.lines y ν) (h.value y ν)
        (h.lineMean y ν) (Or.inr hδ)
  -- the frames that are held
  have s3 := second_sum_dev_ge Finset.univ hb (g := fun s z ↦ r s (coarseOf L z, z)) (c := co)
    (η := ηo) (fun z _ ↦ h.own z) fun z _ ↦ h.ownNear z
  have e1 : (second fun s ↦ Ψ (U s) + stepPart L m a b V (U s) (r s)) =
      (second fun s ↦ Ψ (U s)) + ((second fun s ↦
        ∑ y, (m * siteEnergy χ (cubeLinks L y) (U s) (framesAt (r s) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (U s)))) +
        (second fun s ↦ ∑ ℓ, -Real.log (linkLaw χ a L (blockWeight L) (U s) (r s) ℓ (V ℓ))) +
          second fun s ↦ b * ∑ z, ‖quat (r s (coarseOf L z, z)) - 1‖ ^ 2) := by
    unfold second stepPart
    ring
  have h3 : θ * (m * (46656 * L ^ 6 * ∑ y, Q y)) ≤ κ / 4 * P := by
    have k0 : 0 ≤ θ * (m * (46656 * (L : ℝ) ^ 6)) := by positivity
    have k1 := mul_le_mul_of_nonneg_left Q1 k0
    have k2 := mul_le_mul_of_nonneg_right h1 P0
    linarith only [k1, k2]
  have h5 := mul_le_mul_of_nonneg_right h2 S0
  rw [e1, ← hP, ← hS]
  rw [← hP] at hΨ
  unfold stepLoss
  linarith only [s1, s2, s3, hΨ, h3, h5]

end Step

/-! ## 3. All cells are paid -/

section AllCells

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

open Classical in
/-- The fine sites in the cube of a coarse site. -/
def nearFine (L : ℕ) (y : Site4D Nc) : Finset (Site4D Nf) := Finset.univ.filter (NearBlock L y)

omit [∀ μ, NeZero (Nc μ)] in
theorem mem_nearFine {y : Site4D Nc} {z : Site4D Nf} : z ∈ nearFine L y ↔ NearBlock L y z := by
  simp [nearFine]

theorem card_nearFine_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) :
    ((nearFine L y : Finset (Site4D Nf)).card : ℝ) ≤ 81 * (L : ℝ) ^ 4 := by
  classical
  have h1 : (nearFine L y : Finset (Site4D Nf)) ⊆ (sites (cubeBox L)).image (pt (cubeBase L y)) :=
    fun z hz ↦ by
      obtain ⟨a, ha, h2⟩ := exists_place hL hNf y (mem_nearFine.mp hz)
      exact Finset.mem_image.mpr ⟨a, ha, h2.symm⟩
  have h2 : (sites (cubeBox L)).card = (3 * L) ^ 4 := by
    unfold sites
    rw [Fintype.card_piFinset]
    change ∏ _i : Fin 4, (Finset.range (3 * L)).card = _
    rw [Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have h3 := (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq h2))
  have h4 : (nearFine L y : Finset (Site4D Nf)).card ≤ 81 * L ^ 4 :=
    h3.trans (le_of_eq (by ring))
  exact_mod_cast h4

variable (L) in
/-- **THE CELLS OF ONE COARSE SITE**: the squares of the changes of its frames in its cube, and of
the links of the cube. -/
def cellGain (U : Fin 3 → Link4D Nf → SU2Group) (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : ℝ :=
  ∑ z ∈ nearFine L y, ends (fun s ↦ r s (y, z)) ^ 2 +
    ∑ e ∈ cubeLinks L y, ends (fun s ↦ U s e) ^ 2

variable (L) in
/-- The squares of the changes of the frames that are held in the block of a coarse site. -/
def heldGain (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ z ∈ Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y,
    ends (fun s ↦ r s (coarseOf L z, z)) ^ 2

variable {U : Fin 3 → Link4D Nf → SU2Group} {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}

omit [∀ μ, NeZero (Nc μ)] in
theorem heldGain_nonneg (y : Site4D Nc) : 0 ≤ heldGain L r y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_heldGain (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group) :
    ∑ y, heldGain L r y = ∑ z, ends (fun s ↦ r s (coarseOf L z, z)) ^ 2 := by
  unfold heldGain
  exact Finset.sum_fiberwise _ _ _

/-- Some line of a coarse link changes by no more than the mean. -/
theorem exists_line_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) (ν : Fin 4) :
    ∃ b ∈ midBlock L, lineEnds L U r (y, ν) (pt (cubeBase L y) b) ^ 2 ≤ lineGain L U r (y, ν) := by
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image (midBlock L)
    (fun b ↦ lineEnds L U r (y, ν) (pt (cubeBase L y) b) ^ 2) (midBlock_nonempty hL)
  refine ⟨b₀, hb₀, ?_⟩
  have h1 := sum_starts_weight (Nf := Nf) hL hNf ((y, ν) : Link4D Nc)
  have h2 := sum_over_starts (Nf := Nf) (L := L) ((y, ν) : Link4D Nc)
    fun z ↦ lineEnds L U r (y, ν) z ^ 2
  unfold lineGain
  rw [← h2]
  calc lineEnds L U r (y, ν) (pt (cubeBase L y) b₀) ^ 2 =
      ∑ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc), blockWeight L (y, ν) (z : Site4D Nf) *
        lineEnds L U r (y, ν) (pt (cubeBase L y) b₀) ^ 2 := by
        rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
        exact mul_le_mul_of_nonneg_left (hmin b hb) (blockWeight_nonneg L _ _)

/-- The numbers of `cells_near`. -/
theorem cells_numbers {l o ω γ : ℝ} (l1 : 1 ≤ l) :
    (o + 16 * (ω + 49 * l * γ)) ^ 2 ≤ 1843968 * l ^ 2 * (γ ^ 2 + ω ^ 2 + o ^ 2) ∧
      (2 * (o + 16 * (ω + 49 * l * γ)) + γ) ^ 2 ≤
        14751746 * l ^ 2 * (γ ^ 2 + ω ^ 2 + o ^ 2) := by
  have l2 : 1 ≤ l ^ 2 := one_le_pow₀ l1
  have a1 := mul_le_mul_of_nonneg_right l2 (sq_nonneg o)
  have a2 := mul_le_mul_of_nonneg_right l2 (sq_nonneg ω)
  have a3 := mul_le_mul_of_nonneg_right l2 (sq_nonneg γ)
  have b1 := sq_nonneg o
  have b2 := sq_nonneg ω
  have b3 := sq_nonneg γ
  have h1 : (o + 16 * (ω + 49 * l * γ)) ^ 2 ≤
      3 * (o ^ 2 + (16 * ω) ^ 2 + (784 * l * γ) ^ 2) := by
    linarith only [sq_nonneg (o - 16 * ω), sq_nonneg (o - 784 * l * γ),
      sq_nonneg (16 * ω - 784 * l * γ)]
  have h2 : (o + 16 * (ω + 49 * l * γ)) ^ 2 ≤ 1843968 * l ^ 2 * (γ ^ 2 + ω ^ 2 + o ^ 2) := by
    linarith only [h1, a1, a2, a3, b1, b2, b3]
  refine ⟨h2, ?_⟩
  have h3 := add_sq_le (a := 2 * (o + 16 * (ω + 49 * l * γ))) (b := γ)
  linarith only [h2, h3, a1, a2, a3, b1, b2, b3]

/-- **ALL CELLS OF ONE COARSE SITE ARE PAID** by the changes of the framed links, of the lines and
of the frames that are held, at the coarse sites up to two steps away. -/
theorem cellGain_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : cellGain L U r y ≤ 5000000000 * (L : ℝ) ^ 6 *
      (nearSum 2 (siteGain L U r) y + nearSum 2 (fun y' ↦ ∑ ν, lineGain L U r (y', ν)) y +
        nearSum 2 (heldGain L r) y) := by
  classical
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have p1 : ∀ y', 0 ≤ ∑ ν, lineGain L U r (y', ν) := fun y' ↦
    Finset.sum_nonneg fun ν _ ↦ lineGain_nonneg _
  obtain ⟨A, hA⟩ : ∃ A, A = nearSum 2 (siteGain L U r) y := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = nearSum 2 (fun y' ↦ ∑ ν, lineGain L U r (y', ν)) y := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = nearSum 2 (heldGain L r) y := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by
    rw [hA]
    exact nearSum_nonneg siteGain_nonneg y
  have B0 : 0 ≤ B := by
    rw [hB]
    exact nearSum_nonneg p1 y
  have O0 : 0 ≤ O := by
    rw [hO]
    exact nearSum_nonneg heldGain_nonneg y
  have key := cells_near (U := U) (r := r) (y := y) (γ := √A) (ω := √B) (o := √O) hL hNf h4
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun y' hy' e he ↦ linkEnds_le_sqrt (by
      rw [hA]
      exact le_nearSum siteGain_nonneg hy') he)
    (fun y' ν hy' _ ↦ by
      obtain ⟨b, hb, h1⟩ := exists_line_le (U := U) (r := r) hL hNf y' ν
      refine ⟨b, hb, Real.le_sqrt_of_sq_le (h1.trans ?_)⟩
      have h2 : lineGain L U r (y', ν) ≤ ∑ ν, lineGain L U r (y', ν) :=
        Finset.single_le_sum (f := fun ν ↦ lineGain L U r (y', ν))
          (fun ν _ ↦ lineGain_nonneg _) (Finset.mem_univ ν)
      rw [hB]
      exact h2.trans (le_nearSum p1 hy'))
    (fun z hz ↦ by
      have h1 : NearBlock L (coarseOf L z : Site4D Nc) z :=
        ⟨fun _ ↦ 1, fun μ ↦ by
          change (coarseOf L z : Site4D Nc) μ + 1 =
            (coarseOf L z : Site4D Nc) μ + ((1 : ℕ) : ZMod (Nc μ))
          rw [Nat.cast_one]⟩
      refine ⟨coarseOf L z, h1, Real.le_sqrt_of_sq_le ?_⟩
      have h2 : ends (fun s ↦ r s (coarseOf L z, z)) ^ 2 ≤ heldGain L r (coarseOf L z) :=
        Finset.single_le_sum (f := fun z : Site4D Nf ↦ ends (fun s ↦ r s (coarseOf L z, z)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩)
      rw [hO]
      exact h2.trans (le_nearSum heldGain_nonneg (within_of_near hz h1)))
  obtain ⟨k1, k2⟩ := cells_numbers (l := (L : ℝ)) (o := √O) (ω := √B) (γ := √A) L1
  rw [Real.sq_sqrt A0, Real.sq_sqrt B0, Real.sq_sqrt O0] at k1 k2
  obtain ⟨W, hW⟩ : ∃ W, W = A + B + O := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by
    rw [hW]
    positivity
  rw [← hW] at k1 k2
  rw [← hA, ← hB, ← hO, ← hW]
  have s1 : ∑ z ∈ nearFine L y, ends (fun s ↦ r s (y, z)) ^ 2 ≤
      81 * (L : ℝ) ^ 4 * (1843968 * L ^ 2 * W) := by
    refine (Finset.sum_le_sum fun z hz ↦ (pow_le_pow_left₀ (ends_nonneg _)
      (key.1 z (mem_nearFine.mp hz)) 2).trans k1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_nearFine_le hL hNf y) (by positivity)
  have s2 : ∑ e ∈ cubeLinks L y, ends (fun s ↦ U s e) ^ 2 ≤
      324 * (L : ℝ) ^ 4 * (14751746 * L ^ 2 * W) := by
    refine (Finset.sum_le_sum fun e he ↦ (pow_le_pow_left₀ (ends_nonneg _)
      (key.2 e he) 2).trans k2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := card_cubeLinks_le_side (Nf := Nf) hL hNf h4 y
    have h2 : (cubeLinks L y : Finset (Link4D Nf)).card ≤ 324 * L ^ 4 :=
      h1.trans (le_of_eq (by ring))
    exact_mod_cast h2
  have h5 : (0 : ℝ) ≤ L ^ 6 * W := by positivity
  unfold cellGain
  linarith only [s1, s2, h5]

/-- **ALL CELLS OF THE BLOCK STEP ARE PAID.** -/
theorem sum_cellGain_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) :
    ∑ y : Site4D Nc, cellGain L U r y ≤ 3125000000000 * (L : ℝ) ^ 6 *
      (∑ y, siteGain L U r y + ∑ ℓ, lineGain L U r ℓ +
        ∑ z, ends (fun s ↦ r s (coarseOf L z, z)) ^ 2) := by
  refine (Finset.sum_le_sum fun y _ ↦ cellGain_le hL hNf h4 y).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_nearSum, sum_nearSum,
    sum_nearSum, sum_heldGain, Fintype.sum_prod_type]
  push_cast
  ring

/-- **ONE BLOCK STEP WITH ALL ITS NORMALISERS IS CONVEX IN ALL ITS LINKS AND FRAMES, UP TO ITS
DEFECTS.** The second difference of the potential is at least `K` times the sum of the squares of
the changes of all cells, less the cost of the defects, for every `K` that the sharpnesses pay. -/
theorem second_step_cells_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {m a b : ℝ} {V : Link4D Nc → SU2Group} {cs ηs : Site4D Nc → ℝ} {cl ηl : Link4D Nc → ℝ}
    {co ηo : Site4D Nf → ℝ} (h : StepTriple L m a V U r cs ηs cl ηl co ηo) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {κ θ θ' e₀ K : ℝ} (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ' : 0 ≤ θ') (hθ1' : θ' ≤ 1) (h1 : θ * (m * (46656 * L ^ 6)) * 81 ≤ κ / 4)
    (h2 : θ' * (a * (2601 * L ^ 2)) * 8 ≤ θ * m / 4) (hK : 0 ≤ K)
    (k1 : K * (3125000000000 * L ^ 6) ≤ θ * m / 4)
    (k2 : K * (3125000000000 * L ^ 6) ≤ 3 / 8 * (θ' * a))
    (k3 : K * (3125000000000 * L ^ 6) ≤ b / 2) {Ψ : (Link4D Nf → SU2Group) → ℝ}
    (hΨ : κ / 2 * ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 - e₀ ≤
      second fun s ↦ Ψ (U s)) :
    K * ∑ y : Site4D Nc, cellGain L U r y - (e₀ + stepLoss L m a b cs ηs cl ηl co ηo) ≤
      second fun s ↦ Ψ (U s) + stepPart L m a b V (U s) (r s) := by
  refine le_trans ?_ (second_step_ge hL hNf h4 h hm ha hb hθ hθ1 hθ' hθ1' h1 h2 hΨ)
  have c1 := mul_le_mul_of_nonneg_left (sum_cellGain_le (U := U) (r := r) hL hNf h4) hK
  have g1 : 0 ≤ ∑ y, siteGain L U r y := Finset.sum_nonneg fun y _ ↦ siteGain_nonneg y
  have g2 : 0 ≤ ∑ ℓ, lineGain L U r ℓ := Finset.sum_nonneg fun ℓ _ ↦ lineGain_nonneg ℓ
  have g3 : 0 ≤ ∑ z, ends (fun s ↦ r s (coarseOf L z, z)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have g4 : 0 ≤ κ / 4 * ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have d1 := mul_le_mul_of_nonneg_right k1 g1
  have d2 := mul_le_mul_of_nonneg_right k2 g2
  have d3 := mul_le_mul_of_nonneg_right k3 g3
  linarith only [c1, d1, d2, d3, g4]

/-- Wilson's energy at the sharpness `κ` pays the plaquettes, up to their defects. -/
theorem second_wilson_ge {κ : ℝ} (hκ : 0 ≤ κ) {cp ηp : Plaquette4D Nf → ℝ}
    (hc : ∀ p, Mid (fun s ↦ plaquetteHolonomy4D (U s) p) (cp p))
    (hη : ∀ p, ‖quat (plaquetteHolonomy4D (U 1) p) - 1‖ ≤ ηp p) :
    κ / 2 * ∑ p, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 -
        2 * κ * ∑ p, ηp p * cp p ^ 2 ≤
      second fun s ↦ κ * ∑ p, ‖quat (plaquetteHolonomy4D (U s) p) - 1‖ ^ 2 :=
  second_sum_dev_ge Finset.univ hκ (g := fun s p ↦ plaquetteHolonomy4D (U s) p) (fun p _ ↦ hc p)
    fun p _ ↦ hη p

end AllCells

end

end Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D
