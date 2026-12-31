/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
import Aperanton.TheLeastFrameOfAFieldOfSmallEnergyOnABoxExists4D
/-!
# The cube of a coarse site of a block step, read as a box with its frames and its lines

Namespace `Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D`.

## What it binds

One block step of the side `L` in SU(2) on a torus of four dimensions with at least four coarse
sites along every axis. The cube of a coarse site `y` has the side `3 L` and the block of `y` in its
middle; `cubeBase L y` is its first fine site and `cubeBox L` the box `{0, .., 3 L - 1} ^ 4` of root
2960. `boxField L y U` is the fine field `U` on the links of the cube as a field of unit quaternions
      on the box, `boxFrame L y r y'` the frames of the coarse site `y'` at its places, `midBlock L`
      the places of the middle block, `boxLine u ν a n` the product of `n` links from `a` along the
      axis `ν` and `ahead a ν n` its end.

## What it proves

1. `mem_cubeLinks`, `sum_cubeLinks`, `sum_block`: the links of the cube are the links of the box,
   and sums over the links of the cube and over its blocks are sums over places of the box.
2. `cornerEnergy_box`: the energy of the frames of `y` is the sum of the squared distances from one
   of the links of the box in these frames. `blockPlaq_box` and `energy_box_le`: the plaquettes of a
   block are gaps of the box, and the energy of the box is at most that of the 81 blocks of the
   cube. `stepMean_box`: the mean of the framed lines of a coarse link is a mean over the places of
   the middle block.
3. `leastCorner_le_box`, `exists_least_box`: the least energy of the frames of `y` is the least one
   over all frames of the box, and a least frame of the box takes it.

## The proof

A site of the torus near `y` has a coordinate `L t + s` from the first site of the cube with `t` in
`{0, 1, 2}` and `s < L`. With four coarse sites along an axis the site after the last layer is not
near `y`, so no link of the cube closes round the torus.

## The row

Root 2997 has the energy of a coarse site on the torus, roots 2960, 2961 and 2981 the certificate
and the least frames of a box. This module carries the one into the letters of the other.

## The constants at the values the hypotheses force

`4 ≤ Nc`. AGAINST THE QUANTITY IT STANDS BESIDE: a window of `m` coarse sites with the walls that
root 2999 asks needs `m + 4 ≤ Nc`, so every coarse site of a window has the room.

## The controls

The field one with frames one: both sides of `cornerEnergy_box` are zero. The forged claim asks for
the same equation on every torus: with three coarse sites along an axis the cube closes, and the
links that close it are missing in the box.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window. The means of the orders of the annulus (root 2371) ask this at every level, in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`before`; `cubeBase`; `cubeBox`; `midBlock`; `mem_midBlock`; `card_midBlock`; `pt_before`;
`place_lt`; `place_inj`; `coarse_place`; `near_place`; `exists_place`; `mem_cubeLinks`;
`sum_cubeLinks`; `sum_block`; `quat_inv_star`; `boxField`; `boxFrame`; `unitLinks_boxField`;
`unitFrame_boxFrame`; `shift_place`; `cell_place`; `framed_place`; `ahead`; `boxLine`; `line_place`;
`boxWord`; `boxMean`; `framedLine_place`; `cornerEnergy_box`; `blockPlaq_box`; `stepMean_box`;
`nearSites`; `card_nearSites`; `sum_box_blocks`; `energy_box_le`; `exists_family`;
`boxSum_congr_frame`; `leastCorner_le_box`; `exists_least_box`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every field
and all frames of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero along_succ cell
  offOne)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt along_pt rel rel_pt quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN mem_boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (blockCorner
  pt_inj block_places stepMean_eq card_boxN cornerEnergy_eq_sum_sq)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (blockPlaq
  leastCorner leastCorner_le cornerEnergy_nonneg cell_eq_norm_sub places mem_places sum_places)
open Aperanton.LinkFieldsOnABox4D (Pt sites links plaqs up mem_sites mem_links mem_plaqs
  up_mem_sites up_self up_of_ne)
open Aperanton.LeastFramesOnABox4D (LinkField UnitLinks UnitFrame turn gap energy LeastFrame
  turn_turn unitLinks_turn unitFrame_mul energy_turn mul_star_of_unit star_mul_of_unit)
open Aperanton.LeastFramesOnABox4D renaming linkSum → boxSum
open Aperanton.ExistenceOfLeastFramesOnABox4D (exists_leastFrame)

/-! ## Section 1. The cube of a coarse site as a box -/

section Geometry

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The coarse site one step before `y` along every axis. -/
def before (y : Site4D Nc) : Site4D Nc := fun μ ↦ y μ - 1

/-- **(1) `cubeBase`.** The first fine site of the cube of side `3 L` about the coarse site `y`. -/
def cubeBase (L : ℕ) (y : Site4D Nc) : Site4D Nf := blockBase L (before y)

/-- **(1) `cubeBox`.** The sides of the box as which the cube is read. -/
def cubeBox (L : ℕ) : Pt := fun _ ↦ 3 * L

/-- **(1) `midBlock`.** The places of the block of `y` itself in its cube. -/
def midBlock (L : ℕ) : Finset Pt := boxN (blockCorner L fun _ ↦ 1) L

theorem mem_midBlock {a : Pt} : a ∈ midBlock L ↔ ∀ μ, L ≤ a μ ∧ a μ < 2 * L := by
  unfold midBlock blockCorner
  rw [mem_boxN]
  simp only [mul_one, two_mul]

theorem card_midBlock (L : ℕ) : ((midBlock L).card : ℝ) = (L : ℝ) ^ 4 := by
  unfold midBlock
  rw [card_boxN, Nat.cast_pow]

theorem pt_before (y : Site4D Nc) : pt (before y) (fun _ ↦ 1) = y := funext fun μ ↦ by
  change y μ - 1 + ((1 : ℕ) : ZMod (Nc μ)) = y μ
  rw [Nat.cast_one, sub_add_cancel]

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem place_lt (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) {a : Pt}
    (ha : a ∈ sites (cubeBox L)) (μ : Fin 4) : a μ + 1 < Nf μ := by
  have h1 : a μ < 3 * L := mem_sites.mp ha μ
  have h2 := Nat.mul_le_mul_left L (h4 μ)
  rw [hNf μ]
  omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem place_inj (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {x : Site4D Nf} {a b : Pt} (ha : a ∈ sites (cubeBox L)) (hb : b ∈ sites (cubeBox L))
    (h : pt x a = pt x b) : a = b :=
  pt_inj (fun μ ↦ (Nat.lt_succ_self _).trans (place_lt hL hNf h4 ha μ))
    (fun μ ↦ (Nat.lt_succ_self _).trans (place_lt hL hNf h4 hb μ)) h

omit [∀ μ, NeZero (Nf μ)] in
theorem coarse_place (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) (a : Pt)
    (μ : Fin 4) : (coarseOf L (pt (cubeBase L y) a : Site4D Nf) : Site4D Nc) μ + 1 =
      y μ + ((a μ / L : ℕ) : ZMod (Nc μ)) := by
  unfold cubeBase
  rw [coarseOf_pt hL hNf]
  change y μ - 1 + ((a μ / L : ℕ) : ZMod (Nc μ)) + 1 = _
  ring

omit [∀ μ, NeZero (Nf μ)] in
/-- Every place of the box is a site of the cube. -/
theorem near_place (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) {a : Pt}
    (ha : a ∈ sites (cubeBox L)) : NearBlock L y (pt (cubeBase L y) a : Site4D Nf) :=
  ⟨fun μ ↦ ⟨a μ / L, by
    have h1 : a μ < 3 * L := mem_sites.mp ha μ
    exact (Nat.div_lt_iff_lt_mul hL).mpr h1⟩, fun μ ↦ coarse_place hL hNf y a μ⟩

/-- Every site of the cube is a place of the box. -/
theorem exists_place (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) {z : Site4D Nf}
    (h : NearBlock L y z) : ∃ a ∈ sites (cubeBox L), z = pt (cubeBase L y) a := by
  obtain ⟨t, ht⟩ := h
  have h1 : ∀ μ, (coarseOf L z : Site4D Nc) μ = before y μ + ((t μ : ℕ) : ZMod (Nc μ)) :=
    fun μ ↦ by
      have h2 := ht μ
      change _ = y μ - 1 + ((t μ : ℕ) : ZMod (Nc μ))
      linear_combination h2
  refine ⟨fun μ ↦ L * (t μ : ℕ) + (z μ).val % L, mem_sites.mpr fun μ ↦ ?_,
    eq_pt_of_coarseOf hNf (before y) (fun μ ↦ (t μ : ℕ)) h1⟩
  have h3 := Nat.mod_lt (z μ).val hL
  have h5 := Nat.mul_le_mul_left L (Nat.le_of_lt_succ (t μ).isLt)
  change L * (t μ : ℕ) + (z μ).val % L < 3 * L
  omega

/-- **(1) `mem_cubeLinks`.** The links of the cube are the links of the box. -/
theorem mem_cubeLinks (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {a : Pt} (ha : a ∈ sites (cubeBox L)) {μ : Fin 4} :
    ((pt (cubeBase L y) a, μ) : Link4D Nf) ∈ cubeLinks L y ↔ a ∈ links (cubeBox L) μ := by
  classical
  have e : shiftSite4D (pt (cubeBase L y) a : Site4D Nf) μ = pt (cubeBase L y) (up a μ) :=
    shift_pt _ _ _
  have h1 : ((pt (cubeBase L y) a, μ) : Link4D Nf) ∈ cubeLinks L y ↔
      NearBlock L y (pt (cubeBase L y) a : Site4D Nf) ∧
        NearBlock L y (shiftSite4D (pt (cubeBase L y) a : Site4D Nf) μ) := by
    unfold cubeLinks
    rw [mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  rw [h1, e, mem_links]
  constructor
  · rintro ⟨-, h2⟩
    refine ⟨ha, ?_⟩
    by_contra h3
    have h3' : ¬ a μ + 1 < 3 * L := h3
    have h5 : a μ < 3 * L := mem_sites.mp ha μ
    have h6 : up a μ μ = 3 * L := by
      rw [up_self]
      omega
    obtain ⟨t, ht⟩ := h2
    have h7 := ht μ
    rw [coarse_place hL hNf, h6, Nat.mul_div_cancel _ hL] at h7
    have h8 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel h7)
    have h9 := (t μ).isLt
    have h10 := h4 μ
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h8
    omega
  · rintro ⟨-, h2⟩
    exact ⟨near_place hL hNf y ha,
      near_place hL hNf y (up_mem_sites (mem_links.mpr ⟨ha, h2⟩))⟩

/-- **(1) `sum_cubeLinks`.** A sum over the links of the cube is a sum over the links of the
    box. -/
theorem sum_cubeLinks (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (F : Link4D Nf → ℝ) : ∑ l ∈ cubeLinks L y, F l =
      ∑ μ, ∑ a ∈ links (cubeBox L) μ, F (pt (cubeBase L y) a, μ) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : (_ : Fin 4) × Pt → Link4D Nf, ∀ p, φ p = (pt (cubeBase L y) p.2, p.1) :=
    ⟨_, fun _ ↦ rfl⟩
  have h1 : (univ.sigma fun μ : Fin 4 ↦ links (cubeBox L) μ).image φ = cubeLinks L y := by
    ext l
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      have h2 := (mem_sigma.mp hp).2
      rw [hφ]
      exact (mem_cubeLinks hL hNf h4 y (mem_links.mp h2).1).mpr h2
    · intro h
      have h2 : NearBlock L y l.1 := by
        unfold cubeLinks at h
        exact (mem_filter.mp h).2.1
      obtain ⟨a, ha, he⟩ := exists_place hL hNf y h2
      have h3 : l = (pt (cubeBase L y) a, l.2) := Prod.ext he rfl
      rw [h3] at h ⊢
      refine mem_image.mpr ⟨⟨l.2, a⟩, mem_sigma.mpr ⟨mem_univ _, ?_⟩, hφ _⟩
      exact (mem_cubeLinks hL hNf h4 y ha).mp h
  have h2 : Set.InjOn φ (univ.sigma fun μ : Fin 4 ↦ links (cubeBox L) μ : Finset _) := by
    rintro ⟨μ, a⟩ hp ⟨μ', a'⟩ hp' h
    rw [hφ, hφ] at h
    have h3 : μ = μ' := congrArg Prod.snd h
    subst h3
    have h5 : pt (cubeBase L y : Site4D Nf) a = pt (cubeBase L y) a' := congrArg Prod.fst h
    have h6 : a ∈ sites (cubeBox L) := (mem_links.mp (mem_sigma.mp (mem_coe.mp hp)).2).1
    have h7 : a' ∈ sites (cubeBox L) := (mem_links.mp (mem_sigma.mp (mem_coe.mp hp')).2).1
    exact congrArg (Sigma.mk μ) (place_inj hL hNf h4 h6 h7 h5)
  rw [← h1, sum_image h2, sum_sigma]
  exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun a _ ↦ by rw [hφ]

/-- **(1) `sum_block`.** A sum over a block of the cube is a sum over places. -/
theorem sum_block (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {c : Pt} (hc : ∀ μ, c μ ≤ 2) {M : Type*} [AddCommMonoid M]
    (g : Site4D Nf → M) :
    ∑ z ∈ univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = pt (before y) c), g z =
      ∑ a ∈ boxN (blockCorner L c) L, g (pt (cubeBase L y) a) := by
  classical
  have h1 : ∀ a ∈ boxN (blockCorner L c) L, a ∈ sites (cubeBox L) := fun a ha ↦
    mem_sites.mpr fun μ ↦ by
      have h2 : L * c μ ≤ a μ ∧ a μ < L * c μ + L := mem_boxN.mp ha μ
      have h3 := Nat.mul_le_mul_left L (hc μ)
      change a μ < 3 * L
      omega
  have h2 : Set.InjOn (pt (blockBase L (before y) : Site4D Nf))
      (boxN (blockCorner L c) L : Set Pt) := fun a ha b hb h ↦
    place_inj hL hNf h4 (h1 a (mem_coe.mp ha)) (h1 b (mem_coe.mp hb)) h
  rw [block_places hL hNf, sum_image h2]
  rfl

end Geometry

/-! ## Section 2. The field and the frames of a cube in the letters of the box -/

section Reading

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The inverse of a group element is the conjugate of its quaternion. -/
theorem quat_inv_star (g : SU2Group) : quat g⁻¹ = star (quat g) := by
  have h1 : quat g⁻¹ * quat g = 1 := by rw [← quat_mul, inv_mul_cancel, quat_one]
  calc quat g⁻¹ = quat g⁻¹ * (quat g * star (quat g)) := by
        rw [mul_star_of_unit (norm_quat g), mul_one]
    _ = star (quat g) := by rw [← mul_assoc, h1, one_mul]

/-- **(2) `boxField`.** The links of a field in the cube of the coarse site `y`. -/
def boxField (L : ℕ) (y : Site4D Nc) (U : Link4D Nf → SU2Group) : LinkField :=
  fun μ a ↦ quat (U (pt (cubeBase L y) a, μ))

/-- **(2) `boxFrame`.** The frames of the coarse site `y'` at the places of the cube of `y`. -/
def boxFrame (L : ℕ) (y : Site4D Nc) (r : Site4D Nc × Site4D Nf → SU2Group) (y' : Site4D Nc) :
    Pt → ℍ := fun a ↦ quat (r (y', pt (cubeBase L y) a))

theorem unitLinks_boxField (L : ℕ) (y : Site4D Nc) (U : Link4D Nf → SU2Group) :
    UnitLinks (boxField L y U) := fun _ _ ↦ norm_quat _

theorem unitFrame_boxFrame (L : ℕ) (y : Site4D Nc) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y' : Site4D Nc) : UnitFrame (boxFrame L y r y') := fun _ ↦ norm_quat _

theorem shift_place (y : Site4D Nc) (a : Pt) (μ : Fin 4) :
    shiftSite4D (pt (cubeBase L y) a : Site4D Nf) μ = pt (cubeBase L y) (up a μ) := shift_pt _ _ _

/-- **(2) `cell_place`.** A plaquette of the field is a gap of the box. -/
theorem cell_place (y : Site4D Nc) (U : Link4D Nf → SU2Group) (a : Pt) (κ i : Fin 4) :
    cell quatHom U (pt (cubeBase L y) a) κ i = ‖gap (boxField L y U) κ i a‖ := by
  rw [cell_eq_norm_sub, shift_place, shift_place]
  rfl

/-- **(2) `framed_place`.** A framed link is a link of the turned field. -/
theorem framed_place (y y' : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (a : Pt) (μ : Fin 4) :
    quat (framedLink U (fun z ↦ r (y', z)) (pt (cubeBase L y) a, μ)) =
      turn (boxFrame L y r y') (boxField L y U) μ a := by
  change quat ((r (y', pt (cubeBase L y) a))⁻¹ * U (pt (cubeBase L y) a, μ) *
    r (y', shiftSite4D (pt (cubeBase L y) a) μ)) = _
  rw [quat_mul, quat_mul, quat_inv_star, shift_place]
  rfl

/-- The place `n` steps ahead along an axis. -/
def ahead (a : Pt) (ν : Fin 4) (n : ℕ) : Pt := Function.update a ν (a ν + n)

/-- The product of the links of a field along an axis. -/
def boxLine (u : LinkField) (ν : Fin 4) (a : Pt) : ℕ → ℍ
  | 0 => 1
  | n + 1 => boxLine u ν a n * u ν (ahead a ν n)

/-- **(2) `line_place`.** The transport along an axis in the letters of the box. -/
theorem line_place (y : Site4D Nc) (U : Link4D Nf → SU2Group) (ν : Fin 4) (a : Pt) (n : ℕ) :
    quat (axisHol U (pt (cubeBase L y) a) ν n) = boxLine (boxField L y U) ν a n := by
  induction n with
  | zero =>
    rw [axisHol_zero, quat_one]
    rfl
  | succ n ih =>
    rw [axisHol_succ, quat_mul, ih, along_pt]
    rfl

/-- **(2) `boxWord`.** The framed line of a coarse link that starts at the place `a`. -/
def boxWord (L : ℕ) (u : LinkField) (χ χ' : Pt → ℍ) (ν : Fin 4) (a : Pt) : ℍ :=
  star (χ a) * boxLine u ν a L * χ' (ahead a ν L)

/-- **(2) `boxMean`.** The mean of the framed lines of a coarse link over the block. -/
def boxMean (L : ℕ) (u : LinkField) (χ χ' : Pt → ℍ) (ν : Fin 4) : ℍ :=
  ((L : ℝ) ^ 4)⁻¹ • ∑ a ∈ midBlock L, boxWord L u χ χ' ν a

theorem framedLine_place (y : Site4D Nc) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ν : Fin 4) (a : Pt) :
    quat (framedLine L U r (y, ν) (pt (cubeBase L y) a)) =
      boxWord L (boxField L y U) (boxFrame L y r y) (boxFrame L y r (shiftSite4D y ν)) ν a := by
  change quat ((r (y, pt (cubeBase L y) a))⁻¹ * axisHol U (pt (cubeBase L y) a) ν L *
    r (shiftSite4D y ν, along (pt (cubeBase L y) a) ν L)) = _
  rw [quat_mul, quat_mul, quat_inv_star, line_place, along_pt]
  rfl

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **(2) `cornerEnergy_box`.** The energy of the frames of a coarse site is the sum over the links
    of the box. -/
theorem cornerEnergy_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    cornerEnergy (cubeLinks L) U r y =
      boxSum (cubeBox L) (turn (boxFrame L y r y) (boxField L y U)) := by
  rw [cornerEnergy_eq_sum_sq, sum_cubeLinks hL hNf h4 y]
  exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun a _ ↦
    congrArg (fun x : ℍ ↦ ‖x - 1‖ ^ 2) (framed_place y y U r a μ)

/-- **(2) `blockPlaq_box`.** The energy of the plaquettes of a block in the letters of the box. -/
theorem blockPlaq_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) : blockPlaq L U y =
      ∑ a ∈ midBlock L, ∑ κ, ∑ i, ‖gap (boxField L y U) κ i a‖ ^ 2 := by
  have h := sum_block (Nf := Nf) hL hNf h4 y (c := fun _ ↦ 1) (fun _ ↦ Nat.le_succ 1)
    fun z ↦ ∑ κ, ∑ i, cell quatHom U z κ i ^ 2
  rw [pt_before] at h
  refine Eq.trans h (sum_congr rfl fun a _ ↦ sum_congr rfl fun κ _ ↦ sum_congr rfl fun i _ ↦ ?_)
  rw [cell_place]

/-- **(2) `stepMean_box`.** The mean of the framed lines of a coarse link in the letters of the
    box. -/
theorem stepMean_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (ν : Fin 4) : stepMean L (blockWeight L) U r (y, ν) =
      boxMean L (boxField L y U) (boxFrame L y r y) (boxFrame L y r (shiftSite4D y ν)) ν := by
  have h := stepMean_eq (Nf := Nf) hL hNf (before y) (c := fun _ ↦ 1)
    (fun μ ↦ lt_of_lt_of_le (by norm_num) (h4 μ)) ν U r
  rw [pt_before] at h
  have h1 : ((boxN (blockCorner L fun _ ↦ 1) L).card : ℝ) = (L : ℝ) ^ 4 := card_midBlock L
  rw [h1] at h
  exact h.trans (congrArg _ (sum_congr rfl fun a _ ↦ framedLine_place y U r ν a))

/-- The three blocks along every axis that a cube has, as places of a coarse box. -/
def nearSites : Finset Pt := Fintype.piFinset fun _ : Fin 4 ↦ range 3

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem card_nearSites : nearSites.card = 81 := by
  unfold nearSites
  rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  norm_num

/-- **(2) `sum_box_blocks`.** A sum over the places of the box is a sum over the blocks of the
    cube. -/
theorem sum_box_blocks (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (g : Site4D Nf → ℝ) :
    ∑ a ∈ sites (cubeBox L), g (pt (cubeBase L y) a) = ∑ c ∈ nearSites, ∑ z ∈
      univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = pt (before y) c), g z := by
  have h1 : sites (cubeBox L) = places L nearSites := by
    ext a
    unfold nearSites
    rw [mem_sites, mem_places hL, Fintype.mem_piFinset]
    refine forall_congr' fun μ ↦ ?_
    rw [mem_range]
    exact (Nat.div_lt_iff_lt_mul hL).symm
  rw [h1, sum_places hL]
  refine sum_congr rfl fun c hc ↦ (sum_block hL hNf h4 y (fun μ ↦ ?_) g).symm
  exact Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hc μ))

/-- **(2) `energy_box_le`.** The energy of the field in the box is at most that of the blocks of
    the cube. -/
theorem energy_box_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) : energy (cubeBox L) (boxField L y U) ≤
      ∑ c ∈ nearSites, blockPlaq L U (pt (before y) c) := by
  have h1 : ∑ κ, ∑ i, ∑ a ∈ sites (cubeBox L), ‖gap (boxField L y U) κ i a‖ ^ 2 =
      ∑ a ∈ sites (cubeBox L), ∑ κ, ∑ i, cell quatHom U (pt (cubeBase L y) a) κ i ^ 2 := by
    rw [sum_congr rfl fun κ _ ↦ sum_comm, sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun κ _ ↦ sum_congr rfl fun i _ ↦ by
      rw [cell_place]
  have h2 := sum_box_blocks hL hNf h4 y fun z : Site4D Nf ↦ ∑ κ, ∑ i, cell quatHom U z κ i ^ 2
  refine le_trans ?_ (le_of_eq (h1.trans h2))
  unfold energy
  exact sum_le_sum fun κ _ ↦ sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ (mem_plaqs.mp ha).1) fun _ _ _ ↦ sq_nonneg _

end Reading

/-! ## Section 3. The least frames of a cube -/

section Least

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- Every frame of the box is the frame of some family of group elements. -/
theorem exists_family (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {χ : Pt → ℍ} (hχ : UnitFrame χ) : ∃ r : Site4D Nc × Site4D Nf → SU2Group,
      ∀ a ∈ sites (cubeBox L), boxFrame L y r y a = χ a := by
  have h1 : ∀ a, ∃ g : SU2Group, quat g = χ a := fun a ↦ exists_quat_eq (hχ a)
  choose g hg using h1
  refine ⟨fun p ↦ g (rel (cubeBase L y) p.2), fun a ha ↦ ?_⟩
  change quat (g (rel (cubeBase L y) (pt (cubeBase L y) a))) = χ a
  rw [rel_pt _ fun μ ↦ (Nat.lt_succ_self _).trans (place_lt hL hNf h4 ha μ), hg]

theorem boxSum_congr_frame {k : Pt} {u : LinkField} {χ χ' : Pt → ℍ}
    (h : ∀ a ∈ sites k, χ a = χ' a) : boxSum k (turn χ u) = boxSum k (turn χ' u) :=
  sum_congr rfl fun μ _ ↦ sum_congr rfl fun a ha ↦ by
    unfold turn
    rw [h a (mem_links.mp ha).1, h _ (up_mem_sites ha)]

/-- **(3) `leastCorner_le_box`.** The least energy of the frames is below the sum over the links in
    every frame of the box. -/
theorem leastCorner_le_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) {χ : Pt → ℍ} (hχ : UnitFrame χ) :
    leastCorner L U y ≤ boxSum (cubeBox L) (turn χ (boxField L y U)) := by
  obtain ⟨r, hr⟩ := exists_family (Nf := Nf) hL hNf h4 y hχ
  rw [← boxSum_congr_frame hr, ← cornerEnergy_box hL hNf h4 y U r]
  exact leastCorner_le L U r y

/-- **(3) `exists_least_box`.** The least energy of the frames is taken in a least frame of the
    box. -/
theorem exists_least_box (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (U : Link4D Nf → SU2Group) : ∃ χ, UnitFrame χ ∧
      LeastFrame (cubeBox L) (turn χ (boxField L y U)) ∧
        boxSum (cubeBox L) (turn χ (boxField L y U)) = leastCorner L U y := by
  obtain ⟨χ, h1, h2⟩ := exists_leastFrame (cubeBox L) (boxField L y U)
  refine ⟨χ, h1, h2, le_antisymm ?_ (leastCorner_le_box hL hNf h4 y U h1)⟩
  unfold leastCorner
  refine le_ciInf fun r ↦ ?_
  rw [cornerEnergy_box hL hNf h4 y U r]
  have h3 : UnitFrame fun a ↦ star (χ a) * boxFrame L y r y a :=
    unitFrame_mul (χ := fun a ↦ star (χ a)) (fun a ↦ (norm_star _).trans (h1 a))
      (unitFrame_boxFrame L y r y)
  have h5 := h2 _ h3
  have e : turn (fun a ↦ star (χ a) * boxFrame L y r y a) (turn χ (boxField L y U)) =
      turn (boxFrame L y r y) (boxField L y U) := by
    have e1 : (fun a ↦ χ a * (star (χ a) * boxFrame L y r y a)) = boxFrame L y r y :=
      funext fun a ↦ by rw [← mul_assoc, mul_star_of_unit (h1 a), one_mul]
    rw [turn_turn, e1]
  rwa [e] at h5

end Least

end

end Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
