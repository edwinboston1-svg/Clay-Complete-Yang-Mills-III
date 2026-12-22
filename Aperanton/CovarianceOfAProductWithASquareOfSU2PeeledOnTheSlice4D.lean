/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OverThreeAndOverTwoOfItsLinks4D

/-!
# The covariance of a product with a square of SU(2), the square peeled, on the slice

## What it binds
`su2_integral_square_sub_le` of root 2005; `su2_integral_square_sub_le_of_free_off_one`,
`su2_integral_square_sub_le_of_free_off_two` of root 2012; `sqLinks` of root 1997; `spatW` of
`Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`; `sliceHaar3D` of
`Aperanton.LatticeGaugeModel4D`.

## The statement it supplies
The rule of section 4 of `hand_20261210b/d2_1221/PROOF.md` for the covariance of a product with
a square, in the units of the weight of the slice. With `q` the integral of the weight,
`⟨f⟩` the integral of `f` against the weight, and `X` a function with
`|⟨(X − c) Ψ⟩| ≤ ω ⟨|Ψ|⟩` at `Ψ = F (q H − ⟨H⟩)`:

    |q ⟨X F H⟩ − ⟨X F⟩ ⟨H⟩|   ≤   ω ⟨|F (q H − ⟨H⟩)|⟩  +  |c| |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|.

The left side is `q²` times the covariance of `X F` and `H` under the law of the slice; the
last term is `|c| q²` times the covariance of `F` and `H`. For SU(2) on the window of the first
rung, with `X` the character of the holonomy of a square `p` and `c = 0.32235`: `ω = 0.06485`
when `F` and `H` are free of the four links of `p` (root 2005), `ω = 0.15925` when they may hold
one link of `p`, and `ω = 0.41605` when they may hold two (root 2012). The line works toward the
hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976) and its form with the bar
`1/50` (root 1994): the entries `q G_ij − g_i g_j` of the sum of squares of the centred form
(root 2015) for two families of which one holds a square.

## What it proves
* `abs_cov_peel`: the rule for every compact group.
* `su2_abs_cov_square_le`, `su2_abs_cov_square_one_link_le`, `su2_abs_cov_square_two_links_le`:
  the three cases of a square of SU(2) on the window.

## From which hypotheses
The weights of the planes are continuous; `X`, `F` and `H` are continuous; for SU(2) the sides
of the slice are even and at least three and `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology in the section 1; SU(2) at
Wilson's weight on the window of the first rung in the section 2.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CovarianceWithASquarePeeled4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (su2_integral_square_sub_le continuous_wilsonP)
open Aperanton.ThreeAndTwoLinksOfASquare4D
  (su2_integral_square_sub_le_of_free_off_one su2_integral_square_sub_le_of_free_off_two)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The rule -/

section Rule

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The covariance of a product with one factor peeled.** With `q` the integral of the weight
of the slice and `⟨f⟩` the integral of `f` against it: if `|⟨(X − c) Ψ⟩| ≤ ω ⟨|Ψ|⟩` at
`Ψ = F (q H − ⟨H⟩)`, then
`|q ⟨X F H⟩ − ⟨X F⟩ ⟨H⟩| ≤ ω ⟨|F (q H − ⟨H⟩)|⟩ + |c| |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem abs_cov_peel {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    {X F H : (Link3D M → G) → ℝ} (hXc : Continuous X) (hFc : Continuous F)
    (hHc : Continuous H) {c ω : ℝ}
    (hb : |∫ V, (X V - c) * (F V * ((∫ V, spatW G w V ∂(sliceHaar3D G M)) * H V -
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M))) * spatW G w V ∂(sliceHaar3D G M)| ≤
        ω * ∫ V, |F V * ((∫ V, spatW G w V ∂(sliceHaar3D G M)) * H V -
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M))| * spatW G w V ∂(sliceHaar3D G M)) :
    |(∫ V, spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, X V * F V * H V * spatW G w V ∂(sliceHaar3D G M) -
        (∫ V, X V * F V * spatW G w V ∂(sliceHaar3D G M)) *
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)| ≤
      ω * ∫ V, |F V * ((∫ V, spatW G w V ∂(sliceHaar3D G M)) * H V -
          ∫ V, H V * spatW G w V ∂(sliceHaar3D G M))| * spatW G w V ∂(sliceHaar3D G M) +
        |c| * |(∫ V, spatW G w V ∂(sliceHaar3D G M)) *
            ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) *
            ∫ V, H V * spatW G w V ∂(sliceHaar3D G M)| := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ V, spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ∫ V, H V * spatW G w V ∂(sliceHaar3D G M) := ⟨_, rfl⟩
  rw [← hq, ← hg] at hb ⊢
  have iA : Integrable (fun V : Link3D M → G ↦ q * (X V * F V * H V * spatW G w V))
      (sliceHaar3D G M) :=
    (continuous_const.mul (((hXc.mul hFc).mul hHc).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iB : Integrable (fun V : Link3D M → G ↦ g * (X V * F V * spatW G w V))
      (sliceHaar3D G M) :=
    (continuous_const.mul ((hXc.mul hFc).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iC : Integrable (fun V : Link3D M → G ↦ q * (F V * H V * spatW G w V))
      (sliceHaar3D G M) :=
    (continuous_const.mul ((hFc.mul hHc).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iD : Integrable (fun V : Link3D M → G ↦ g * (F V * spatW G w V))
      (sliceHaar3D G M) :=
    (continuous_const.mul (hFc.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have key : ∫ V, (X V - c) * (F V * (q * H V - g)) * spatW G w V ∂(sliceHaar3D G M) =
      q * ∫ V, X V * F V * H V * spatW G w V ∂(sliceHaar3D G M) -
        g * ∫ V, X V * F V * spatW G w V ∂(sliceHaar3D G M) -
        c * (q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          g * ∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) := by
    have iAB : Integrable (fun V : Link3D M → G ↦
        q * (X V * F V * H V * spatW G w V) - g * (X V * F V * spatW G w V))
        (sliceHaar3D G M) := iA.sub iB
    have iCD : Integrable (fun V : Link3D M → G ↦
        c * (q * (F V * H V * spatW G w V) - g * (F V * spatW G w V)))
        (sliceHaar3D G M) := (iC.sub iD).const_mul c
    calc ∫ V, (X V - c) * (F V * (q * H V - g)) * spatW G w V ∂(sliceHaar3D G M)
        = ∫ V, (q * (X V * F V * H V * spatW G w V) - g * (X V * F V * spatW G w V)) -
            c * (q * (F V * H V * spatW G w V) - g * (F V * spatW G w V))
            ∂(sliceHaar3D G M) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
          ring
      _ = (∫ V, q * (X V * F V * H V * spatW G w V) - g * (X V * F V * spatW G w V)
            ∂(sliceHaar3D G M)) -
          ∫ V, c * (q * (F V * H V * spatW G w V) - g * (F V * spatW G w V))
            ∂(sliceHaar3D G M) := integral_sub iAB iCD
      _ = q * ∫ V, X V * F V * H V * spatW G w V ∂(sliceHaar3D G M) -
            g * ∫ V, X V * F V * spatW G w V ∂(sliceHaar3D G M) -
            c * (q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
              g * ∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) := by
          rw [integral_sub iA iB, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_sub iC iD, integral_const_mul, integral_const_mul]
  have hsplit : q * ∫ V, X V * F V * H V * spatW G w V ∂(sliceHaar3D G M) -
      (∫ V, X V * F V * spatW G w V ∂(sliceHaar3D G M)) * g =
      ∫ V, (X V - c) * (F V * (q * H V - g)) * spatW G w V ∂(sliceHaar3D G M) +
        c * (q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) * g) := by
    rw [key]
    ring
  rw [hsplit]
  calc |∫ V, (X V - c) * (F V * (q * H V - g)) * spatW G w V ∂(sliceHaar3D G M) +
        c * (q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) * g)|
      ≤ |∫ V, (X V - c) * (F V * (q * H V - g)) * spatW G w V ∂(sliceHaar3D G M)| +
        |c * (q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) * g)| := abs_add_le _ _
    _ ≤ ω * ∫ V, |F V * (q * H V - g)| * spatW G w V ∂(sliceHaar3D G M) +
        |c| * |q * ∫ V, F V * H V * spatW G w V ∂(sliceHaar3D G M) -
          (∫ V, F V * spatW G w V ∂(sliceHaar3D G M)) * g| := by
        rw [abs_mul]
        exact add_le_add hb le_rfl

end Rule

/-! ## Section 2. A square of SU(2) on the window of the first rung -/

section Square

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The covariance of a product with a square, the others free of the square.** For SU(2) at
Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides at least three, a square
`p` and continuous `F`, `H` free of the four links of `p`: with `q` the integral of the weight
of the slice,
`|q ⟨χ_p F H⟩ − ⟨χ_p F⟩ ⟨H⟩| ≤ 0.06485 ⟨|F (q H − ⟨H⟩)|⟩ + 0.32235 |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem su2_abs_cov_square_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V e x) = F V)
    (hH : ∀ e ∈ sqLinks p, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V e x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      6485 / 100000 *
          ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        32235 / 100000 *
          |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, F V * H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
            (∫ V, F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 32235 / 100000) (ω := 6485 / 100000)
    (su2_integral_square_sub_le hM hM3 hβ1 hβ2 p hΨc fun e he V x ↦ by
      simp only [hF e he V x, hH e he V x])
  have hc : |(32235 / 100000 : ℝ)| = 32235 / 100000 := abs_of_pos (by norm_num)
  rw [hc] at h
  exact h

/-- **The covariance of a product with a square, the others holding one link of the square.**
The same with `F` and `H` free of the links of `p` at the places other than `j`:
`|q ⟨χ_p F H⟩ − ⟨χ_p F⟩ ⟨H⟩| ≤ 0.15925 ⟨|F (q H − ⟨H⟩)|⟩ + 0.32235 |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem su2_abs_cov_square_one_link_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M) (j : Fin 4)
    {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F) (hHc : Continuous H)
    (hF : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V (plaqLinks3D p i) x) = F V)
    (hH : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V (plaqLinks3D p i) x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      15925 / 100000 *
          ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        32235 / 100000 *
          |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, F V * H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
            (∫ V, F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 32235 / 100000) (ω := 15925 / 100000)
    (su2_integral_square_sub_le_of_free_off_one hM hM3 hβ1 hβ2 p j hΨc fun i hi V x ↦ by
      simp only [hF i hi V x, hH i hi V x])
  have hc : |(32235 / 100000 : ℝ)| = 32235 / 100000 := abs_of_pos (by norm_num)
  rw [hc] at h
  exact h

/-- **The covariance of a product with a square, the others holding two links of the
square.** The same with `F` and `H` free of the links of `p` at the places other than `j₁` and
`j₂`: `|q ⟨χ_p F H⟩ − ⟨χ_p F⟩ ⟨H⟩| ≤ 0.41605 ⟨|F (q H − ⟨H⟩)|⟩ + 0.32235 |q ⟨F H⟩ − ⟨F⟩ ⟨H⟩|`. -/
theorem su2_abs_cov_square_two_links_le (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) (p : Plaquette3D M)
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) {F H : (Link3D M → SU2Group) → ℝ} (hFc : Continuous F)
    (hHc : Continuous H)
    (hF : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      F (Function.update V (plaqLinks3D p i) x) = F V)
    (hH : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      H (Function.update V (plaqLinks3D p i) x) = H V) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * F V * H V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * F V * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| ≤
      41605 / 100000 *
          ∫ V, |F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M))| *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        32235 / 100000 *
          |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, F V * H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
            (∫ V, F V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
              ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)| := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hX : Continuous fun V : Link3D M → SU2Group ↦ χ (plaquetteHolonomy3D V p) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hΨc : Continuous fun V : Link3D M → SU2Group ↦
      F V * ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) * H V -
        ∫ V, H V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) :=
    hFc.mul ((continuous_const.mul hHc).sub continuous_const)
  have h := abs_cov_peel SU2Group hw hX hFc hHc (c := 32235 / 100000) (ω := 41605 / 100000)
    (su2_integral_square_sub_le_of_free_off_two hM hM3 hβ1 hβ2 p hj hΨc
      fun i hi1 hi2 V x ↦ by simp only [hF i hi1 hi2 V x, hH i hi1 hi2 V x])
  have hc : |(32235 / 100000 : ℝ)| = 32235 / 100000 := abs_of_pos (by norm_num)
  rw [hc] at h
  exact h

end Square

end

end Aperanton.CovarianceWithASquarePeeled4D
