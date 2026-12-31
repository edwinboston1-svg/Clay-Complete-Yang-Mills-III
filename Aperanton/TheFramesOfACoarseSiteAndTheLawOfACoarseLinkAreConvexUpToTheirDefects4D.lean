/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
import Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
/-!
# The frames of a coarse site and the law of a coarse link are convex up to their defects

Namespace `Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field, read over three
fields and families of frames. `siteGain L U r y` is the sum of the squares of the changes of the
framed links in the cube of the coarse site `y`, `lineGain L U r ℓ` the mean of the squares of the
changes of the lines of the coarse link `ℓ`; a change is the distance of the first and the third of
the three. `sitePlaqs L y` are the plaquettes of the cube, `siteNorm` the normaliser of the frames
(root 3002), `linkLaw` the law of the value of a coarse link (root 2964).

## What it proves

1. `second_sum_dev_ge`: an energy of many triples near the unit has a second difference of at least
   half the sum of the squares of the changes, less the defects times the squares of the numbers.
2. `ends_corner_frames_le`: in the frames of the corner of the cube every link changes by at most
   `12 L` times the largest change of a plaquette, up to the size of the plaquettes times `L` times
   the change of the links.
3. `second_site_ge`: THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER. Any part `θ` of
   `m / 2 * siteGain` is paid, up to `θ m 46656 L ^ 6` times the squares of the changes of the
   plaquettes of the cube and up to the defects times the square of the number of the cells.
4. `line_against_least`: at every start the square of the change of a line exceeds the square of its
   change against the line of least change by three quarters of itself, up to the framed links.
5. `second_link_ge`: THE LAW OF ONE COARSE LINK WITH ITS NORMALISER. Any part `θ` of
   `3 / 8 * a * lineGain` is paid, up to `θ a 2601 L ^ 2` times the changes of the framed links at
   its two ends and up to the defects.

## The proof

The inequality of Gibbs with a shift is read against two families: the frames themselves, which
gives zero, and the frames of the corner of the cube, which gives the changes of the plaquettes. For
the coarse link the shift is the line of least change, against which the others move by the changes
of the framed links only.

## The row

These two statements are the parts of the potential of a block step at one coarse site and at one
coarse link. The factors `θ` are chosen so that the plaquettes pay the frames and the frames pay the
lines.

## The constants at the values the hypotheses force

`46656 L ^ 6`, `2601 L ^ 2`, `110000000 L ^ 8`. AGAINST THE QUANTITY THEY STAND BESIDE: the first
two are powers of `L` that `θ` takes; the last stands with the defect `η` and has to be small beside
the gain, so `η` is below a power of `1 / L`.

## The controls

Three equal fields and frames: all sides are zero. The forged claim leaves the plaquettes out: three
fields whose plaquettes differ force every family of frames to change its links, and the normaliser
follows the best one.

## The field it works towards

The convexity of the potential of one block step over the weight of Wilson in all links and frames,
which the exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`mid_framedLink`; `mid_axisHol`; `mid_plaquette`; `second_sum_dev_ge`; `sitePlaqs`;
`place_mem_sitePlaqs`; `exists_link_place`; `cubeBox_le`; `ends_corner_frames_le`;
`mid_corner_frames`; `second_site_ge`; `exists_start`; `sum_over_starts`; `sum_starts_weight`;
`midBlock_nonempty`; `siteGain`; `lineGain`; `siteGain_nonneg`; `lineGain_nonneg`;
`linkEnds_le_sqrt`; `line_against_least`; `second_link_ge`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every
sharpness that is at least zero; every coarse field.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along squareHol)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink
  sum_blockWeight_eq_one)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (block_places)
open Aperanton.LinkFieldsOnABox4D (Pt sites links plaqs mem_sites mem_links mem_plaqs)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (before
  pt_before cubeBase cubeBox midBlock mem_midBlock exists_place mem_cubeLinks)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The triples that the cells make -/

section Triples

variable {N : Fin 4 → ℕ} {U : Fin 3 → Link4D N → SU2Group} {q : Fin 3 → Site4D N → SU2Group}
  {c : ℝ}

/-- A framed link of three triples of cells is a triple. -/
theorem mid_framedLink {e : Link4D N} (hU : Mid (fun s ↦ U s e) c)
    (h1 : Mid (fun s ↦ q s e.1) c) (h2 : Mid (fun s ↦ q s (shiftSite4D e.1 e.2)) c) :
    Mid (fun s ↦ framedLink (U s) (q s) e) (3 * c) :=
  mid_mono (mid_mul (mid_mul (mid_inv h1) hU) h2) (le_of_eq (by ring))

/-- A line of `n` triples is a triple. -/
theorem mid_axisHol {x : Site4D N} {ν : Fin 4} (n : ℕ)
    (h : ∀ j < n, Mid (fun s ↦ U s (along x ν j, ν)) c) :
    Mid (fun s ↦ axisHol (U s) x ν n) (n * c) := by
  induction n with
  | zero =>
    simp only [axisHol_zero, Nat.cast_zero, zero_mul]
    exact mid_const 1
  | succ n ih =>
    simp only [axisHol_succ]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact mid_mul (ih fun j hj ↦ h j (hj.trans (Nat.lt_add_one n))) (h n (Nat.lt_add_one n))

/-- A plaquette of four triples is a triple. -/
theorem mid_plaquette {p : Plaquette4D N} (h1 : Mid (fun s ↦ U s (p.1, p.2.1.1)) c)
    (h2 : Mid (fun s ↦ U s (shiftSite4D p.1 p.2.1.1, p.2.1.2)) c)
    (h3 : Mid (fun s ↦ U s (shiftSite4D p.1 p.2.1.2, p.2.1.1)) c)
    (h4 : Mid (fun s ↦ U s (p.1, p.2.1.2)) c) :
    Mid (fun s ↦ plaquetteHolonomy4D (U s) p) (4 * c) :=
  mid_mono (mid_mul (mid_mul (mid_mul h1 h2) (mid_inv h3)) (mid_inv h4)) (le_of_eq (by ring))

/-- **THE ENERGY OF MANY TRIPLES NEAR THE UNIT** has a second difference of at least half the sum
of the squares of the distances of their ends, less their defects times the squares of their
numbers. -/
theorem second_sum_dev_ge {ι : Type*} (A : Finset ι) {k : ℝ} (hk : 0 ≤ k)
    {g : Fin 3 → ι → SU2Group} {c η : ι → ℝ} (hc : ∀ a ∈ A, Mid (fun s ↦ g s a) (c a))
    (hη : ∀ a ∈ A, ‖quat (g 1 a) - 1‖ ≤ η a) :
    k / 2 * ∑ a ∈ A, ends (fun s ↦ g s a) ^ 2 - 2 * k * ∑ a ∈ A, η a * c a ^ 2 ≤
      second fun s ↦ k * ∑ a ∈ A, ‖quat (g s a) - 1‖ ^ 2 := by
  rw [second_const_mul k fun s ↦ ∑ a ∈ A, ‖quat (g s a) - 1‖ ^ 2,
    second_sum A fun s a ↦ ‖quat (g s a) - 1‖ ^ 2]
  have h1 : ∑ a ∈ A, (ends (fun s ↦ g s a) ^ 2 / 2 - 2 * (η a * c a ^ 2)) ≤
      ∑ a ∈ A, second fun s ↦ ‖quat (g s a) - 1‖ ^ 2 := Finset.sum_le_sum fun a ha ↦ by
    have h2 := second_dev_ge (hc a ha)
    have h3 := mul_le_mul_of_nonneg_right (hη a ha) (sq_nonneg (c a))
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 hk)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

end Triples

/-! ## 2. The frames of one coarse site -/

section Site

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

open Classical in
/-- The plaquettes whose links from their first corner lie in the cube of `y`. -/
def sitePlaqs (L : ℕ) (y : Site4D Nc) : Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p ↦ ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y ∧
    ((p.1, p.2.1.2) : Link4D Nf) ∈ cubeLinks L y

variable {U : Fin 3 → Link4D Nf → SU2Group} {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}
  {y : Site4D Nc}

theorem place_mem_sitePlaqs (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {κ i : Fin 4} (hi : i < κ) {a : Pt} (ha : a ∈ plaqs (cubeBox L) κ i) :
    ((pt (cubeBase L y) a, ⟨(i, κ), hi⟩) : Plaquette4D Nf) ∈ sitePlaqs L y := by
  classical
  obtain ⟨h1, h2, h3⟩ := mem_plaqs.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (mem_cubeLinks hL hNf h4 y h1).mpr (mem_links.mpr ⟨h1, h3⟩),
    (mem_cubeLinks hL hNf h4 y h1).mpr (mem_links.mpr ⟨h1, h2⟩)⟩

theorem exists_link_place (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {e : Link4D Nf} (he : e ∈ cubeLinks L y) :
    ∃ a ∈ links (cubeBox L) e.2, e = (pt (cubeBase L y) a, e.2) := by
  classical
  have h1 : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) := (Finset.mem_filter.mp he).2
  obtain ⟨a, ha, h2⟩ := exists_place hL hNf y h1.1
  have h3 : e = (pt (cubeBase L y) a, e.2) := Prod.ext h2 rfl
  rw [h3] at he
  exact ⟨a, (mem_cubeLinks hL hNf h4 y ha).mp he, h3⟩

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem cubeBox_le (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (μ : Fin 4) :
    cubeBox L μ ≤ Nf μ := by
  have h1 := Nat.mul_le_mul_left L (h4 μ)
  rw [hNf μ]
  change 3 * L ≤ _
  omega

/-- **THE FRAMES OF THE CORNER OF THE CUBE** of `y` change every link by at most `12 L` times the
largest change of a plaquette, up to the size of the plaquettes times the change of the links. -/
theorem ends_corner_frames_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {u g η : ℝ} (u0 : 0 ≤ u) (g0 : 0 ≤ g) (η0 : 0 ≤ η)
    (hu : ∀ e ∈ cubeLinks L y, ends (fun s ↦ U s e) ≤ u)
    (hg : ∀ p ∈ sitePlaqs L y, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ≤ g)
    (hη : ∀ p ∈ sitePlaqs L y, ‖quat (plaquetteHolonomy4D (U 2) p) - 1‖ ≤ η) {e : Link4D Nf}
    (he : e ∈ cubeLinks L y) :
    ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ≤
      12 * L * (g + 24 * η * L * u) := by
  obtain ⟨a, ha, h1⟩ := exists_link_place hL hNf h4 he
  have h2 : (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) =
      fun s ↦ cornerLoop (U s) (cubeBase L y) a e.2 := funext fun s ↦ by
    rw [h1]
    exact framedLink_cornerFrame (U s) _ (cubeBox_le hNf h4) ha
  have h3 := ends_cornerLoop_le (U := U) (x₀ := cubeBase L y) (k := cubeBox L) (K := 3 * L)
    (fun _ ↦ le_rfl) u0 g0 η0
    (fun μ b hb ↦ hu _ ((mem_cubeLinks hL hNf h4 y (mem_links.mp hb).1).mpr hb))
    (fun κ i hi b hb ↦ by
      have h5 : (fun s ↦ squareHol (U s) (pt (cubeBase L y) b) κ i 1) = fun s ↦
          (plaquetteHolonomy4D (U s) (pt (cubeBase L y) b, ⟨(i, κ), hi⟩))⁻¹ := funext fun s ↦
        squareHol_eq_inv (U s) _ hi
      rw [h5, ends_inv]
      exact hg _ (place_mem_sitePlaqs hL hNf h4 y hi hb))
    (fun κ i hi b hb ↦ by
      rw [squareHol_eq_inv (U 2) _ hi, dev_inv]
      exact hη _ (place_mem_sitePlaqs hL hNf h4 y hi hb)) ha
  rw [h2]
  refine h3.trans (le_of_eq ?_)
  push_cast
  ring

theorem mid_corner_frames (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {c : ℝ} (c0 : 0 ≤ c) (hU : ∀ e ∈ cubeLinks L y, Mid (fun s ↦ U s e) c) {e : Link4D Nf}
    (he : e ∈ cubeLinks L y) :
    Mid (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) (24 * L * c) := by
  obtain ⟨a, ha, h1⟩ := exists_link_place hL hNf h4 he
  have h2 : (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) =
      fun s ↦ cornerLoop (U s) (cubeBase L y) a e.2 := funext fun s ↦ by
    rw [h1]
    exact framedLink_cornerFrame (U s) _ (cubeBox_le hNf h4) ha
  have h3 := mid_cornerLoop (U := U) (x₀ := cubeBase L y) (k := cubeBox L) (K := 3 * L)
    (fun _ ↦ le_rfl) c0
    (fun μ b hb ↦ hU _ ((mem_cubeLinks hL hNf h4 y (mem_links.mp hb).1).mpr hb)) ha
  rw [h2]
  refine mid_mono h3 (le_of_eq ?_)
  push_cast
  ring

/-- **THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER, FROM BELOW.** Any part `θ` of half the
sharpness times the squares of the changes of the framed links is paid, up to the squares of the
changes of the plaquettes in the cube and up to the defects times the square of the number of the
cells. -/
theorem second_site_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) {m θ : ℝ}
    (hm : 0 ≤ m) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {c η : ℝ} (c0 : 0 ≤ c) (η0 : 0 ≤ η)
    (hU : ∀ e ∈ cubeLinks L y, Mid (fun s ↦ U s e) c)
    (hr : ∀ z, NearBlock L y z → Mid (fun s ↦ r s (y, z)) c)
    (hp : ∀ p ∈ sitePlaqs L y, ‖quat (plaquetteHolonomy4D (U 2) p) - 1‖ ≤ η)
    (hG : ∀ e ∈ cubeLinks L y, ‖quat (framedLink (U 1) (framesAt (r 1) y) e) - 1‖ ≤ η)
    (hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y) (U 1) q)
      (siteEnergy χ (cubeLinks L y) (U 1)) ≤ η ^ 2) :
    θ * (m / 2 * ∑ e ∈ cubeLinks L y, linkEnds U r y e ^ 2) -
        θ * (m * (46656 * L ^ 6 *
          ∑ p ∈ sitePlaqs L y, ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2)) -
          m * (110000000 * L ^ 8 * ((η + η ^ 2 + c ^ 2) * c ^ 2)) ≤
      second fun s ↦ m * siteEnergy χ (cubeLinks L y) (U s) (framesAt (r s) y) +
        Real.log (siteNorm χ m (cubeLinks L y) (U s)) := by
  classical
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ p ∈ sitePlaqs L y,
    ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by
    rw [hn]
    positivity
  have n1 : n ≤ 324 * (L : ℝ) ^ 4 := by
    have h1 := card_cubeLinks_le_side (Nf := Nf) hL hNf h4 y
    have h2 : (cubeLinks L y : Finset (Link4D Nf)).card ≤ 324 * L ^ 4 :=
      h1.trans (le_of_eq (by ring))
    rw [hn]
    exact_mod_cast h2
  have near : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) := fun e he ↦
    (Finset.mem_filter.mp he).2
  have hq : ∀ e ∈ cubeLinks L y,
      Mid (fun s ↦ framedLink (U s) (framesAt (r s) y) e) (24 * L * c) := fun e he ↦ by
    refine mid_mono (mid_framedLink (q := fun s ↦ framesAt (r s) y) (hU e he)
      (hr _ (near e he).1) (hr _ (near e he).2)) ?_
    have h1 := mul_le_mul_of_nonneg_right L1 c0
    linarith
  -- the frames of the corner
  have hf : ∀ e ∈ cubeLinks L y,
      ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ^ 2 ≤
        288 * L ^ 2 * S + 663552 * L ^ 4 * η ^ 2 * c ^ 2 := fun e he ↦ by
    have h1 := ends_corner_frames_le hL hNf h4 (u := 2 * c) (g := √S) (by positivity)
      (Real.sqrt_nonneg S) η0 (fun e he ↦ ends_le_of_mid (hU e he))
      (fun p hp ↦ Real.le_sqrt_of_sq_le (by
        rw [hS]
        exact Finset.single_le_sum
          (f := fun p ↦ ends (fun s ↦ plaquetteHolonomy4D (U s) p) ^ 2)
          (fun _ _ ↦ sq_nonneg _) hp)) hp he
    have h2 := pow_le_pow_left₀ (ends_nonneg _) h1 2
    have h3 := add_sq_le (a := √S) (b := 24 * η * L * (2 * c))
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (12 * L) ^ 2)
    rw [Real.sq_sqrt S0] at h5
    rw [mul_pow] at h2
    refine (h2.trans h5).trans (le_of_eq ?_)
    ring
  have h1 := second_frames_ge (D := cubeLinks L y) (q := fun s ↦ framesAt (r s) y)
    (C := fun _ ↦ 24 * L * c) hm (fun s ↦ cornerFrame (U s) (cubeBase L y)) hθ hθ1 hq
    (fun e he ↦ mid_corner_frames hL hNf h4 c0 hU he) hG η0 hmean
  refine le_trans ?_ h1
  have h2 : ∑ e ∈ cubeLinks L y,
      ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ^ 2 ≤
        324 * (L : ℝ) ^ 4 * (288 * L ^ 2 * S + 663552 * L ^ 4 * η ^ 2 * c ^ 2) := by
    refine (Finset.sum_le_sum hf).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← hn]
    exact mul_le_mul_of_nonneg_right n1 (by positivity)
  have h3 : ∑ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      m * ((2 * (η + η) + (24 * L * c) ^ 2 / 2) * (24 * L * c) ^ 2) ≤
        324 * (L : ℝ) ^ 4 *
          (m * ((2 * (η + η) + (24 * L * c) ^ 2 / 2) * (24 * L * c) ^ 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hn]
    exact mul_le_mul_of_nonneg_right n1 (by positivity)
  have h5 : θ * ∑ e ∈ cubeLinks L y, m / 2 *
      (ends (fun s ↦ framedLink (U s) (framesAt (r s) y) e) ^ 2 -
        ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ^ 2) =
      θ * (m / 2 * ∑ e ∈ cubeLinks L y, linkEnds U r y e ^ 2) - θ * (m / 2 *
        ∑ e ∈ cubeLinks L y,
          ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_sub]
    rfl
  have h6 : θ * (m / 2 * ∑ e ∈ cubeLinks L y,
      ends (fun s ↦ framedLink (U s) (cornerFrame (U s) (cubeBase L y)) e) ^ 2) ≤
        θ * (m * (46656 * L ^ 6 * S)) + m * (107495424 * L ^ 8 * (η ^ 2 * c ^ 2)) := by
    have h7 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m / 2)) hθ
    have h8 : θ * (m * (107495424 * (L : ℝ) ^ 8 * (η ^ 2 * c ^ 2))) ≤
        1 * (m * (107495424 * (L : ℝ) ^ 8 * (η ^ 2 * c ^ 2))) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    rw [one_mul] at h8
    refine (h7.trans (le_of_eq ?_)).trans (add_le_add le_rfl h8)
    ring
  have h7 : 324 * (L : ℝ) ^ 4 *
      (m * ((2 * (η + η) + (24 * L * c) ^ 2 / 2) * (24 * L * c) ^ 2)) ≤
        m * (746496 * L ^ 8 * (η * c ^ 2)) + m * (53747712 * L ^ 8 * (c ^ 2 * c ^ 2)) := by
    have h8 : (L : ℝ) ^ 6 ≤ L ^ 8 := pow_le_pow_right₀ L1 (by norm_num)
    have h9 := mul_le_mul_of_nonneg_right h8
      (by positivity : (0 : ℝ) ≤ m * (746496 * (η * c ^ 2)))
    refine le_trans (le_of_eq ?_) (add_le_add (h9.trans (le_of_eq (by ring))) le_rfl)
    ring
  have h8 : m * (107495424 * (L : ℝ) ^ 8 * (η ^ 2 * c ^ 2)) +
      (m * (746496 * L ^ 8 * (η * c ^ 2)) + m * (53747712 * L ^ 8 * (c ^ 2 * c ^ 2))) ≤
        m * (110000000 * L ^ 8 * ((η + η ^ 2 + c ^ 2) * c ^ 2)) := by
    have e1 : (0 : ℝ) ≤ m * L ^ 8 * (η ^ 2 * c ^ 2) := by positivity
    have e2 : (0 : ℝ) ≤ m * L ^ 8 * (η * c ^ 2) := by positivity
    have e3 : (0 : ℝ) ≤ m * L ^ 8 * (c ^ 2 * c ^ 2) := by positivity
    linarith only [e1, e2, e3]
  rw [h5, ← hS]
  linarith only [h3, h6, h7, h8]

end Site

/-! ## 3. One coarse link -/

section Link

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- The starts of the lines of a coarse link are the places of the block of its first end. -/
theorem exists_start (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {y : Site4D Nc} {ν : Fin 4}
    {z : Site4D Nf} (hz : z ∈ starts (blockWeight L) (y, ν)) :
    ∃ b ∈ midBlock L, z = pt (cubeBase L y) b := by
  classical
  have h1 : (coarseOf L z : Site4D Nc) = y := by
    by_contra h2
    refine mem_starts.mp hz ?_
    unfold blockWeight
    simp only [h2, ↓reduceIte]
  have h2 : z ∈ Finset.univ.filter fun z : Site4D Nf ↦
      (coarseOf L z : Site4D Nc) = pt (before y) (fun _ ↦ 1) := by
    rw [pt_before]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  rw [block_places hL hNf] at h2
  obtain ⟨b, hb, h3⟩ := Finset.mem_image.mp h2
  exact ⟨b, hb, h3.symm⟩

omit [∀ μ, NeZero (Nc μ)] in
/-- A mean over the lines of a coarse link is a sum over the starts that have a weight. -/
theorem sum_over_starts (ℓ : Link4D Nc) (F : Site4D Nf → ℝ) :
    ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ z * F z = ∑ z, blockWeight L ℓ z * F z :=
  Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by
    rw [mem_starts, not_not] at hz
    rw [hz, zero_mul]

theorem sum_starts_weight (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (ℓ : Link4D Nc) :
    ∑ z ∈ starts (blockWeight L) ℓ, blockWeight L ℓ (z : Site4D Nf) = 1 := by
  have h := sum_over_starts (Nf := Nf) (L := L) ℓ fun _ ↦ 1
  simp only [mul_one] at h
  rw [h]
  exact sum_blockWeight_eq_one hL hNf ℓ

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem midBlock_nonempty (hL : 0 < L) : (midBlock L).Nonempty :=
  ⟨fun _ ↦ L, mem_midBlock.mpr fun _ ↦ ⟨le_rfl, by omega⟩⟩

variable {U : Fin 3 → Link4D Nf → SU2Group} {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}
  {y : Site4D Nc} {ν : Fin 4}

/-- The sum of the squares of the changes of the framed links of a coarse site. -/
def siteGain (L : ℕ) (U : Fin 3 → Link4D Nf → SU2Group)
    (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ e ∈ cubeLinks L y, linkEnds U r y e ^ 2

/-- The mean of the squares of the changes of the lines of a coarse link. -/
def lineGain (L : ℕ) (U : Fin 3 → Link4D Nf → SU2Group)
    (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) : ℝ :=
  ∑ z, blockWeight L ℓ z * lineEnds L U r ℓ z ^ 2

omit [∀ μ, NeZero (Nc μ)] in
theorem siteGain_nonneg (y : Site4D Nc) : 0 ≤ siteGain L U r y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [∀ μ, NeZero (Nc μ)] in
theorem lineGain_nonneg (ℓ : Link4D Nc) : 0 ≤ lineGain L U r ℓ :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (blockWeight_nonneg L ℓ z) (sq_nonneg _)

omit [∀ μ, NeZero (Nc μ)] in
theorem linkEnds_le_sqrt {G : ℝ} (hG : siteGain L U r y ≤ G) {e : Link4D Nf}
    (he : e ∈ cubeLinks L y) : linkEnds U r y e ≤ √G :=
  Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun e ↦ linkEnds U r y e ^ 2)
    (fun _ _ ↦ sq_nonneg _) he).trans hG)

/-- **THE LINES OF ONE COARSE LINK AGAINST THE FIRST OF THEM.** At every start the square of the
change of the line exceeds the square of its change against the line of least change by three
quarters of itself, up to the changes of the framed links. -/
theorem line_against_least (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) {η : ℝ}
    (η0 : 0 ≤ η) (hη : 208 * L * η ≤ 1)
    (hG : ∀ e ∈ cubeLinks L y, ‖quat (framedLink (U 2) (framesAt (r 2) y) e) - 1‖ ≤ η) :
    ∃ b₀ ∈ midBlock L, ∀ b ∈ midBlock L,
      3 / 4 * lineEnds L U r (y, ν) (pt (cubeBase L y) b) ^ 2 -
          5202 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν)) ≤
        lineEnds L U r (y, ν) (pt (cubeBase L y) b) ^ 2 -
          ends (fun s ↦ (framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b₀))⁻¹ *
            framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) ^ 2 := by
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image (midBlock L)
    (fun b ↦ lineEnds L U r (y, ν) (pt (cubeBase L y) b)) (midBlock_nonempty hL)
  refine ⟨b₀, hb₀, fun b hb ↦ ?_⟩
  have g1 := siteGain_nonneg (L := L) (U := U) (r := r) y
  have g2 := siteGain_nonneg (L := L) (U := U) (r := r) (shiftSite4D y ν)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = √(siteGain L U r y + siteGain L U r (shiftSite4D y ν)) := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := by
    rw [hγ]
    exact Real.sqrt_nonneg _
  have γ2 : γ ^ 2 = siteGain L U r y + siteGain L U r (shiftSite4D y ν) := by
    rw [hγ]
    exact Real.sq_sqrt (add_nonneg g1 g2)
  have h1 := ends_two_lines_le (U := U) (r := r) (ν := ν) hL hNf h4 γ0
    (fun e he ↦ by
      rw [hγ]
      exact linkEnds_le_sqrt (le_add_of_nonneg_right g2) he)
    (fun e he ↦ by
      rw [hγ]
      exact linkEnds_le_sqrt (le_add_of_nonneg_left g1) he) η0 hG hb hb₀
  obtain ⟨w, hw⟩ : ∃ w, w = lineEnds L U r (y, ν) (pt (cubeBase L y) b₀) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = lineEnds L U r (y, ν) (pt (cubeBase L y) b) := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by
    rw [hw]
    exact ends_nonneg _
  have wx : w ≤ x := by
    rw [hw, hx]
    exact hmin b hb
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have a0 : 0 ≤ w + L * γ := by positivity
  have h2 := mul_le_mul_of_nonneg_right hη a0
  obtain ⟨t, ht⟩ : ∃ t, t = ends (fun s ↦
    (framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b₀))⁻¹ *
      framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by
    rw [ht]
    exact ends_nonneg _
  rw [← ht, ← hw] at h1
  have h3 : t ≤ 51 * (L * γ) + w / 4 := by
    have h5 : 0 ≤ L * γ := by positivity
    linarith only [h1, h2, h5]
  have h5 := pow_le_pow_left₀ t0 h3 2
  have h6 := add_sq_le (a := 51 * (L * γ)) (b := w / 4)
  have h7 := pow_le_pow_left₀ w0 wx 2
  rw [← hx, ← ht, ← γ2]
  have h8 : 2 * ((51 * (L * γ)) ^ 2 + (w / 4) ^ 2) = 5202 * L ^ 2 * γ ^ 2 + w ^ 2 / 8 := by ring
  rw [h8] at h6
  have h9 : 0 ≤ w ^ 2 := sq_nonneg w
  linarith only [h5, h6, h7, h9]

/-- **THE LAW OF ONE COARSE LINK WITH ITS NORMALISER, FROM BELOW.** With the value of the coarse
link held, any part `θ` of three eighths of the sharpness times the mean of the squares of the
changes of its lines is paid, up to the changes of the framed links at its two ends and up to the
defects times the square of the number of the lines. Either the lines do not move, or the framed
links are near the unit. -/
theorem second_link_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) {a θ : ℝ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) {V : SU2Group} {c η δ : ℝ} (c0 : 0 ≤ c)
    (hW : ∀ b ∈ midBlock L,
      Mid (fun s ↦ framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) c)
    (hV : ∀ b ∈ midBlock L,
      ‖quat (framedLine L (U 1) (r 1) (y, ν) (pt (cubeBase L y) b)) - quat V‖ ≤ η)
    (hmean : ∀ b ∈ midBlock L, gibbsMean (probHaar SU2Group)
      (valueEnergy a L (blockWeight L) (U 1) (r 1) (y, ν))
        (fun u ↦ ‖quat (framedLine L (U 1) (r 1) (y, ν) (pt (cubeBase L y) b)) - quat u‖) ≤ η)
    (hδ : c = 0 ∨ 0 ≤ δ ∧ 208 * L * δ ≤ 1 ∧
      ∀ e ∈ cubeLinks L y, ‖quat (framedLink (U 2) (framesAt (r 2) y) e) - 1‖ ≤ δ) :
    θ * (a * (3 / 8 * lineGain L U r (y, ν))) -
        θ * (a * (2601 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν)))) -
          a * (16 * (η + c ^ 2) * c ^ 2) ≤
      second fun s ↦ -Real.log (linkLaw χ a L (blockWeight L) (U s) (r s) (y, ν) V) := by
  have g1 := siteGain_nonneg (L := L) (U := U) (r := r) y
  have g2 := siteGain_nonneg (L := L) (U := U) (r := r) (shiftSite4D y ν)
  have w0 : ∀ z : Site4D Nf, 0 ≤ blockWeight L ((y, ν) : Link4D Nc) z := fun z ↦
    blockWeight_nonneg L _ z
  have hsum : ∀ F : Site4D Nf → ℝ, ∑ z ∈ starts (blockWeight L) (y, ν),
      blockWeight L ((y, ν) : Link4D Nc) z * F z =
        ∑ z, blockWeight L ((y, ν) : Link4D Nc) z * F z := sum_over_starts _
  have w1 : ∑ z ∈ starts (blockWeight L) (y, ν),
      blockWeight L ((y, ν) : Link4D Nc) (z : Site4D Nf) = 1 := sum_starts_weight hL hNf _
  -- the sum of the errors
  have herr : ∑ z ∈ (starts (blockWeight L) (y, ν) : Finset (Site4D Nf)),
      a * blockWeight L ((y, ν) : Link4D Nc) z *
      ((2 * (η + η) + (2 * c) ^ 2 / 2) * (2 * c) ^ 2) = a * (16 * (η + c ^ 2) * c ^ 2) -
        8 * a * (c ^ 2 * c ^ 2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w1]
    ring
  have hW2 : ∀ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc),
      Mid (fun s ↦ framedLine L (U s) (r s) (y, ν) z) (2 * c) := fun z hz ↦ by
    obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
    exact mid_mono (hW b hb) (by linarith)
  have key : ∀ (k : Fin 3 → SU2Group), (∀ z ∈ starts (blockWeight L) ((y, ν) : Link4D Nc),
      Mid (fun s ↦ (k s)⁻¹ * framedLine L (U s) (r s) (y, ν) z) (2 * c)) →
      θ * ∑ z ∈ starts (blockWeight L) (y, ν), a * blockWeight L ((y, ν) : Link4D Nc) z / 2 *
        (ends (fun s ↦ framedLine L (U s) (r s) (y, ν) z) ^ 2 -
          ends (fun s ↦ (k s)⁻¹ * framedLine L (U s) (r s) (y, ν) z) ^ 2) -
        (a * (16 * (η + c ^ 2) * c ^ 2) - 8 * a * (c ^ 2 * c ^ 2)) ≤
      second fun s ↦ -Real.log (linkLaw χ a L (blockWeight L) (U s) (r s) (y, ν) V) :=
    fun k hk ↦ by
      rw [← herr]
      exact second_linkLaw_ge ha w0 k hθ hθ1 hW2 hk
        (fun z hz ↦ by
          obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
          exact hV b hb)
        (fun z hz ↦ by
          obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
          exact hmean b hb)
  have c4 : 0 ≤ 8 * a * (c ^ 2 * c ^ 2) := by positivity
  rcases hδ with h0 | ⟨δ0, hδ1, hG⟩
  · -- the lines do not move
    have h1 : lineGain L U r (y, ν) = 0 := by
      unfold lineGain
      rw [← hsum fun z ↦ lineEnds L U r (y, ν) z ^ 2]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have h2 := ends_le_of_mid (hW2 z hz)
      have h3 : lineEnds L U r (y, ν) z = 0 := le_antisymm (h2.trans (le_of_eq (by
        rw [h0]
        ring))) (ends_nonneg _)
      rw [h3]
      ring
    have h2 := key (fun _ ↦ 1) fun z hz ↦ by
      simp only [inv_one, one_mul]
      exact hW2 z hz
    simp only [inv_one, one_mul, sub_self, mul_zero, Finset.sum_const_zero] at h2
    refine le_trans ?_ h2
    have h3 : 0 ≤ θ * (a * (2601 * (L : ℝ) ^ 2 *
        (siteGain L U r y + siteGain L U r (shiftSite4D y ν)))) := by positivity
    rw [h1]
    linarith only [h3, c4]
  · -- the line of least change
    obtain ⟨b₀, hb₀, h1⟩ := line_against_least (U := U) (r := r) (ν := ν) hL hNf h4 δ0 hδ1 hG
    have h2 := key (fun s ↦ framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b₀))
      fun z hz ↦ by
        obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
        exact mid_mono (mid_mul (mid_inv (hW b₀ hb₀)) (hW b hb)) (le_of_eq (by ring))
    refine le_trans ?_ h2
    have h3 : a * (3 / 8 * lineGain L U r (y, ν)) -
        a * (2601 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν))) ≤
        ∑ z ∈ starts (blockWeight L) (y, ν), a * blockWeight L ((y, ν) : Link4D Nc) z / 2 *
          (ends (fun s ↦ framedLine L (U s) (r s) (y, ν) z) ^ 2 -
            ends (fun s ↦ (framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b₀))⁻¹ *
              framedLine L (U s) (r s) (y, ν) z) ^ 2) := by
      have h5 : a * (3 / 8 * lineGain L U r (y, ν)) -
          a * (2601 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν))) =
          ∑ z ∈ starts (blockWeight L) (y, ν), a * blockWeight L ((y, ν) : Link4D Nc) z / 2 *
            (3 / 4 * lineEnds L U r (y, ν) z ^ 2 -
              5202 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν))) := by
        have h6 : ∀ z : Site4D Nf, a * blockWeight L ((y, ν) : Link4D Nc) z / 2 *
            (3 / 4 * lineEnds L U r (y, ν) z ^ 2 -
              5202 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν))) =
            a * (3 / 8) * (blockWeight L ((y, ν) : Link4D Nc) z * lineEnds L U r (y, ν) z ^ 2) -
              a * (2601 * L ^ 2 * (siteGain L U r y + siteGain L U r (shiftSite4D y ν))) *
                blockWeight L ((y, ν) : Link4D Nc) z := fun z ↦ by ring
        rw [Finset.sum_congr rfl fun z _ ↦ h6 z, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, w1, hsum fun z ↦ lineEnds L U r (y, ν) z ^ 2]
        unfold lineGain
        ring
      rw [h5]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      obtain ⟨b, hb, rfl⟩ := exists_start hL hNf hz
      exact mul_le_mul_of_nonneg_left (h1 b hb)
        (div_nonneg (mul_nonneg ha (w0 _)) two_pos.le)
    have h5 := mul_le_mul_of_nonneg_left h3 hθ
    rw [mul_sub] at h5
    linarith only [h5, c4]

end Link

end

end Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
