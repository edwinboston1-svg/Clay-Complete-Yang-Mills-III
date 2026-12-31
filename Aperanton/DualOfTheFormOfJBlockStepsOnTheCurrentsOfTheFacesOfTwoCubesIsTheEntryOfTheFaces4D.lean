/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrentsIsTheEntryOfTheLatticeProjection4D

/-!
# The two-point law of the dual of the form of J block steps at the faces of two cubes

Namespace `Aperanton.DualOfTheFormOfJBlockStepsOnTheFacesOfTwoCubes4D`.

## What it binds

The 24 faces `CubeFace4D` of the unit cube with their offsets `offset` (root 1728) and their
plaquettes `tile z q` at a site of a cubic torus (root 1715); the site `atSite z x` displaced by
`x` (root 1725); the entry `entry x q p = globalProj (basis (index q)) (displaced x p)` of the
lattice projection of `ℤ⁴` between a face of the cube at the origin and a face of the cube at
`x` (root 1788); the pairing `linkPair`, the pulls `IsPull` and the potentials of root 2499 in
the family form of root 2503; the two-point law `exists_two_point_window` of root 2615.

## What it proves

* `offset_zero_or_one`: a coordinate of the offset of a face is `0` or `1`.
* `infNormZ4_face_displacement_le`: the displacement `offset p + x - offset q` of the base sites
  of two faces has a sup norm within one of the sup norm of `x`, from both sides.
* `entry_eq_planeTile`: `entry x q p = entry (offset p + x - offset q) (planeTile q.1.2)
  (planeTile p.1.2)`: the entry of two faces of two cubes is the entry of the two tiles of
  their planes at the displacement of their base sites.
* `tile_site_eq`: the base site of `tile (atSite z x) p` is the base site of `tile z q` moved by
  `offset p + x - offset q`.
* `exists_two_point_window_cube_faces`, THE TWO-POINT LAW AT THE FACES OF TWO CUBES: for every
  `ε > 0` there are `Rsep K : ℕ`, ONE PAIR FOR THE 24 × 24 PAIRS OF FACES, such that on every
  cubic torus of the side `M₀`, at every depth `J`, for every `aSeq`, every site `z`, every
  displacement `x` and all faces `q`, `p`: IF `h 0` is the current of the plaquette
  `tile (atSite z x) p` and `h' 0` the current of the plaquette `tile z q`
  (`linkPair (h 0) Y = linPlaqCurl Y (tile (atSite z x) p)` and the same for `h' 0` at every
  `Y`), `h i`, `h' i` are their pulls through the `J` levels, `u` is the chain of potentials of
  `h` (`u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i` for `i < J`, the finest potentials under
  the curl form), `Rsep ≤ infNormZ4 x` and `K * infNormZ4 x ≤ M₀`, THEN
  `|linkPair (h' 0) (u 0) - entry x q p| * (infNormZ4 x)^4 ≤ ε`.

## From which hypotheses

The two currents of the coarsest level are the currents of two faces of two cubes; the chains
(pulls, the recursion of the potentials, the two finest potentials) are those of root 2615; the
window is `Rsep ≤ infNormZ4 x`, `K * infNormZ4 x ≤ M₀`. The statement holds no `J` and no
`aSeq`.

## The constants at the values the hypotheses force

With `R₀`, `K₀` the numbers of root 2615 at `ε / 16`: `Rsep = R₀ + 2` and `K = 2 K₀`. The
factor 16 is the fourth power of the factor two between the sup norm of `x` and the sup norm of
the displacement of the two base sites, which differ by at most one; from `infNormZ4 x ≥ 2` the
second is at least one and the first at most twice the second.

## The controls

At two faces of the offset zero (`planeTile a`, `planeTile b`) the displacement of the base
sites is `x` and the statement is root 2615's at `ε / 16` with the window moved by two. The
entry is at most one in absolute value (`entry_bound`, root 1788), and on the window the
statement bounds the difference by `ε / (infNormZ4 x)^4`, of the order of the entry itself
(`tendsto_entry`, root 2350): the bound is a relative one.

## The row

Root 2615 holds the law for two plaquettes at a displacement `D` with the entry of the tiles of
their two planes; root 2603 holds `globalProj_basis_eq_entry`, which writes an entry of the
projection between two faces at two sites as the entry of the two tiles at the difference of
the sites; root 1788 types the entries the sums over the faces read: `pairKernel` (root 1788),
`planePairKernel` (root 2496) and the kernel of `stressKernel_eq` (root 2451) are sums of
products of `entry x q p` over `q p : CubeFace4D`. This module joins the three in the letters
those sums read.

## The field it works towards

The laws of the pair and of the third cumulant for the weight of a level (the pair of two cube
fields with `pairKernel`, the pair of two stress cubes with `planePairKernel`, the stress cube
with two cubes), which read the covariance of the Gaussian part of the level at the faces of two
cubes; they stand under the two-point clause and the four-point conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`offset_zero_or_one`; `infNormZ4_face_displacement_le`; `entry_eq_planeTile`; `tile_site_eq`;
`exists_two_point_window_cube_faces`.
-/

namespace Aperanton.DualOfTheFormOfJBlockStepsOnTheFacesOfTwoCubes4D

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (tile)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (natAbs_le_infNorm)
open Aperanton.ThirdDifferencesOfTheGreenFunction4D (infNormZ4_le_iff)
open Aperanton.PairingOfTwoFaceFieldsThroughTheLatticeProjection4D (globalProj_basis_eq_entry)
open Aperanton.DualOfTheFormOfJBlockStepsIsTheEntryOfTheLatticeProjection4D
  (exists_two_point_window)

set_option autoImplicit false
noncomputable section

/-! ## The offsets of the faces -/

/-- A coordinate of the offset of a face of the cube is `0` or `1`. -/
theorem offset_zero_or_one (p : CubeFace4D) (μ : Fin 4) : offset p μ = 0 ∨ offset p μ = 1 := by
  by_cases hb : p.1.1 μ = true
  · right
    simp [offset, hb]
  · left
    simp [offset, hb]

/-- The displacement of the base sites of two faces of two cubes has a sup norm within one of
the sup norm of the displacement of the cubes. -/
theorem infNormZ4_face_displacement_le (x : SiteZ4) (q p : CubeFace4D) :
    infNormZ4 (offset p + x - offset q) ≤ infNormZ4 x + 1 ∧
      infNormZ4 x ≤ infNormZ4 (offset p + x - offset q) + 1 := by
  constructor
  · rw [infNormZ4_le_iff]
    intro μ
    have h1 := natAbs_le_infNorm x μ
    have hp := offset_zero_or_one p μ
    have hq := offset_zero_or_one q μ
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · rw [infNormZ4_le_iff]
    intro μ
    have h1 := natAbs_le_infNorm (offset p + x - offset q) μ
    have hp := offset_zero_or_one p μ
    have hq := offset_zero_or_one q μ
    simp only [Pi.add_apply, Pi.sub_apply] at h1
    omega

/-! ## The entry of two faces and the base sites of their plaquettes -/

/-- The entry of two faces of two cubes is the entry of the two tiles of their planes at the
displacement of their base sites. -/
theorem entry_eq_planeTile (x : SiteZ4) (q p : CubeFace4D) :
    entry x q p = entry (offset p + x - offset q) (planeTile q.1.2) (planeTile p.1.2) :=
  globalProj_basis_eq_entry (offset q) (offset p + x) q.1.2 p.1.2

/-- The base site of the plaquette of the face `p` of the cube at `z + x` is the base site of the
plaquette of the face `q` of the cube at `z`, moved by `offset p + x - offset q`. -/
theorem tile_site_eq {M₀ : ℕ} [NeZero M₀] (z : Site4D (cube4 M₀)) (x : SiteZ4)
    (q p : CubeFace4D) (μ : Fin 4) :
    (tile (atSite z x) p).1 μ =
      (tile z q).1 μ + (((offset p + x - offset q) μ : ℤ) : ZMod (cube4 M₀ μ)) := by
  have hp := offset_zero_or_one p μ
  have hq := offset_zero_or_one q μ
  have e1 : (tile (atSite z x) p).1 μ =
      z μ + ((x μ : ℤ) : ZMod (cube4 M₀ μ)) + ((offset p μ : ℤ) : ZMod (cube4 M₀ μ)) := by
    change z μ + ((x μ : ℤ) : ZMod (cube4 M₀ μ)) + (if p.1.1 μ then 1 else 0) = _
    by_cases hb : p.1.1 μ = true <;> simp [offset, hb]
  have e2 : (tile z q).1 μ = z μ + ((offset q μ : ℤ) : ZMod (cube4 M₀ μ)) := by
    change z μ + (if q.1.1 μ then 1 else 0) = _
    by_cases hb : q.1.1 μ = true <;> simp [offset, hb]
  rw [e1, e2]
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

/-! ## The two-point law at the faces of two cubes -/

/-- **THE TWO-POINT LAW OF THE DUAL OF THE FORM OF `J` BLOCK STEPS AT THE FACES OF TWO CUBES.**
One pair of numbers `Rsep`, `K` serves the 24 × 24 pairs of faces. -/
theorem exists_two_point_window_cube_faces {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) [NeZero M₀] (aSeq : ℕ → ℝ)
      (h h' u u' : ∀ i : ℕ, Link4D (scaleBox4D i (cube4 M₀)) → ℝ)
      (z : Site4D (cube4 M₀)) (x : SiteZ4) (q p : CubeFace4D),
      (∀ Y : Link4D (cube4 M₀) → ℝ, linkPair (h 0) Y = linPlaqCurl Y (tile (atSite z x) p)) →
      (∀ Y : Link4D (cube4 M₀) → ℝ, linkPair (h' 0) Y = linPlaqCurl Y (tile z q)) →
      (∀ i, i < J → IsPull (h i) (h (i + 1))) →
      (∀ i, i < J → IsPull (h' i) (h' (i + 1))) →
      (∀ i, i < J →
        u i = stapAvg (Nc := scaleBox4D i (cube4 M₀)) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
      (∀ Y : Link4D (scaleBox4D J (cube4 M₀)) → ℝ, linkPair (h J) Y = curlPair (u J) Y) →
      (∀ Y : Link4D (scaleBox4D J (cube4 M₀)) → ℝ, linkPair (h' J) Y = curlPair (u' J) Y) →
      Rsep ≤ infNormZ4 x → K * infNormZ4 x ≤ M₀ →
      |linkPair (h' 0) (u 0) - entry x q p| * (infNormZ4 x : ℝ) ^ 4 ≤ ε := by
  obtain ⟨R₀, K₀, hR⟩ := exists_two_point_window (ε := ε / 16) (by positivity)
  refine ⟨R₀ + 2, 2 * K₀, ?_⟩
  intro M₀ J _ aSeq h h' u u' z x q p hh hh' hpull hpull' hu hbase hbase' hRsep hK
  obtain ⟨D, hD⟩ : ∃ D : SiteZ4, D = offset p + x - offset q := ⟨_, rfl⟩
  have hn := infNormZ4_face_displacement_le x q p
  rw [← hD] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hsite : ∀ μ, (tile (atSite z x) p).1 μ =
      (tile z q).1 μ + ((D μ : ℤ) : ZMod (cube4 M₀ μ)) := by
    intro μ
    rw [hD]
    exact tile_site_eq z x q p μ
  have hK0 : K₀ * infNormZ4 D ≤ M₀ :=
    calc K₀ * infNormZ4 D ≤ K₀ * (2 * infNormZ4 x) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K₀ * infNormZ4 x := by ring
      _ ≤ M₀ := hK
  have hmain := hR M₀ J (cube4 M₀) (fun _ => rfl) aSeq h h' u u' (tile (atSite z x) p)
    (tile z q) D hsite hh hh' hpull hpull' hu hbase hbase' (by omega) hK0
  have hmain' : |linkPair (h' 0) (u 0) - entry D (planeTile q.1.2) (planeTile p.1.2)| *
      (infNormZ4 D : ℝ) ^ 4 ≤ ε / 16 := hmain
  have he : entry x q p = entry D (planeTile q.1.2) (planeTile p.1.2) := by
    rw [hD]
    exact entry_eq_planeTile x q p
  rw [he]
  have hN : (infNormZ4 x : ℝ) ≤ 2 * (infNormZ4 D : ℝ) := by
    have h2 : infNormZ4 x ≤ 2 * infNormZ4 D := by omega
    exact_mod_cast h2
  have hN4 : (infNormZ4 x : ℝ) ^ 4 ≤ 16 * (infNormZ4 D : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (infNormZ4 x)) hN 4
    have e : (2 * (infNormZ4 D : ℝ)) ^ 4 = 16 * (infNormZ4 D : ℝ) ^ 4 := by ring
    rwa [e] at h1
  calc |linkPair (h' 0) (u 0) - entry D (planeTile q.1.2) (planeTile p.1.2)| *
        (infNormZ4 x : ℝ) ^ 4
      ≤ |linkPair (h' 0) (u 0) - entry D (planeTile q.1.2) (planeTile p.1.2)| *
        (16 * (infNormZ4 D : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hN4 (abs_nonneg _)
    _ = 16 * (|linkPair (h' 0) (u 0) - entry D (planeTile q.1.2) (planeTile p.1.2)| *
        (infNormZ4 D : ℝ) ^ 4) := by ring
    _ ≤ 16 * (ε / 16) := mul_le_mul_of_nonneg_left hmain' (by norm_num)
    _ = ε := by ring

end

end Aperanton.DualOfTheFormOfJBlockStepsOnTheFacesOfTwoCubes4D
