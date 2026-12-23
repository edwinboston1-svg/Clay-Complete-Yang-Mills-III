/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CovarianceOfTwoSquaresOfSU2ThatShareALinkOnTheWindowOfTheSecondRung4D

/-!
# The covariance of two squares from the ranges of their means over some of their links

Namespace `Aperanton.SharpCovarianceOfTwoSquares4D`.

## The statement it supplies
On a slice with sides at least three, for SU(2) with a weight of the planes that is continuous
and positive, `q` the integral of the weight of the slice and `⟨f⟩` the integral of `f`
against it.

* `FarFromSome p is e`: the link `e` is not a link of `p`, and no other square around a link
  of `p` at a place of the list `is` holds `e`. `condList_some_update_of_far`: THE MEAN OF A
  FUNCTION OF THE HOLONOMY OF `p` OVER ITS LINKS AT THE PLACES `is` DOES NOT READ SUCH A LINK.
* `abs_cov_le_of_ranges`: for continuous `a`, `b` with `|a − c| ≤ ω` and `|b − c'| ≤ ω'`,
  `|q ⟨a b⟩ − ⟨a⟩ ⟨b⟩| ≤ ω ω' q²` (no factor two).
* `abs_cov_two_squares_of_some`: THE COVARIANCE OF TWO SQUARES, EACH INTEGRATED OVER SOME OF ITS
  LINKS. If the links of `p` at the places `is` are not links of `p'`, the mean of `p` over
  them does not read the links of `p'` at the places `is'`, and the two means stay within `ω`
  of `c` and within `ω'` of `c'`, then `|q ⟨ψ_p ψ'_p'⟩ − ⟨ψ_p⟩ ⟨ψ'_p'⟩| ≤ ω ω' q²`.
* On the window `0.48890 ≤ β ≤ 0.48892` of the second rung, even sides at least three:
  `su2_abs_cov_far_squares_sharp_second` (two far squares): `(0.18185)² q²`;
  `su2_abs_cov_squares_sharing_a_link_apart_second` (two squares with a common link, the
  mean of `p` over its three other links not reading the three other links of `p'`):
  `(0.34145)² q²`; `su2_abs_cov_squares_one_bridge_second` (no common link, the mean of `p`
  over its four links reading at most one link of `p'`): `0.18185 · 0.34145 q²`.

## The field it works towards
The hypothesis `h` of `su2_second_rung_from_tenth_of_centred` and `hν` of
`su2_second_rung_from_tenth_of_three_quarters`: the sums over pairs of the squares of the
covariances of the characters of the closed walks of four links under the weight of the slice.

Entered on the fast path: the probe and its forged claim are owed.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SharpCovarianceOfTwoSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SomeLinksOfASquare4D
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_square_mean_bounds_second)
open Aperanton.CovarianceOfTwoFarSquares4D (FarLink listInt_update_of_free abs_wint_le
  wint_sub_const wint_sub_mul_sub)
open Aperanton.SquaresThatShareALinkAtTheSecondWindow4D (wint_pos wint_abs_centred_le
  su2_three_links_mean_bounds_second)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-! ## Section 1. A link that the mean over some links of a square does not read -/

/-- A link `e` that the mean of a square `p` over its links at the places `is` does not read:
`e` is not a link of `p`, and no other square around a link of `p` at a place of `is` holds
`e`. -/
def FarFromSome (p : Plaquette3D M) (is : List (Fin 4)) (e : Link3D M) : Prop :=
  (∀ k, plaqLinks3D p k ≠ e) ∧ ∀ i ∈ is, ∀ q ∈ outerSet p i, ∀ k, plaqLinks3D q k ≠ e

theorem farFromSome_of_farLink {p : Plaquette3D M} {e : Link3D M} (h : FarLink p e)
    (is : List (Fin 4)) : FarFromSome p is e :=
  ⟨h.ne_link, fun i _ q hq ↦ h q i (mem_outerSet.mp hq).2⟩

theorem someE_update_of_far (w : Plane4 → SU2Group → ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (φ : SU2Group → ℝ) {e : Link3D M} (he : FarFromSome p is e)
    (V : Link3D M → SU2Group) (x : SU2Group) :
    someE SU2Group w p is φ (Function.update V e x) = someE SU2Group w p is φ V := by
  unfold someE
  refine listInt_update_of_free (someLinks p is) (fun V' x' ↦ ?_) V x
  have hhol : ∀ q : Plaquette3D M, (∀ k, plaqLinks3D q k ≠ e) →
      plaquetteHolonomy3D (Function.update V' e x') q = plaquetteHolonomy3D V' q := by
    intro q hq
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (hq 0), Function.update_of_ne (hq 1),
      Function.update_of_ne (hq 2), Function.update_of_ne (hq 3)]
  have hso : someOuter SU2Group w p is (Function.update V' e x') =
      someOuter SU2Group w p is V' := by
    unfold someOuter
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    unfold outerW
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [hhol q (he.2 i (List.mem_toFinset.mp hi) q hq)]
  simp only [hhol p he.1, hso]

/-- **The mean of a function of the holonomy of a square over some of its links does not read
a link that is far from them.** -/
theorem condList_some_update_of_far (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → SU2Group → ℝ}
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (is : List (Fin 4)) (ψ : SU2Group → ℝ)
    {e : Link3D M} (he : FarFromSome p is e) (V : Link3D M → SU2Group) (x : SU2Group) :
    condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p))
        (Function.update V e x) =
      condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V := by
  rw [condList_some_eq SU2Group hM3 hpos p is ψ, condList_some_eq SU2Group hM3 hpos p is ψ,
    someE_update_of_far w p is _ he, someE_update_of_far w p is _ he]

/-! ## Section 2. The covariance of two functions from their ranges -/

/-- **The covariance of two functions from their ranges.** For continuous `a`, `b` with
`|a − c| ≤ ω` and `|b − c'| ≤ ω'`, `ω' > 0`, and a continuous positive weight `W`:
`|q ⟨b a⟩ − ⟨a⟩ ⟨b⟩| ≤ ω ω' q²`. -/
theorem abs_cov_le_of_ranges {W a b : (Link3D M → SU2Group) → ℝ} (hW : Continuous W)
    (hWp : ∀ V, 0 < W V) (ha : Continuous a) (hb : Continuous b) {c ω c' ω' : ℝ}
    (hω' : 0 < ω') (ham : ∀ V, |a V - c| ≤ ω) (hbm : ∀ V, |b V - c'| ≤ ω') :
    |(∫ V, W V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, b V * a V * W V ∂(sliceHaar3D SU2Group M) -
        (∫ V, a V * W V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, b V * W V ∂(sliceHaar3D SU2Group M)| ≤
      ω * ω' * (∫ V, W V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hW0 : ∀ V, 0 ≤ W V := fun V ↦ (hWp V).le
  have hω : 0 ≤ ω := (abs_nonneg _).trans (ham fun _ ↦ 1)
  have hq := wint_pos hW hWp
  have hBc : Continuous fun V : Link3D M → SU2Group ↦ b V - c' := hb.sub continuous_const
  have hAc : Continuous fun V : Link3D M → SU2Group ↦ a V - c := ha.sub continuous_const
  have hB2 : |∫ V, (b V - c') ^ 2 * W V ∂(sliceHaar3D SU2Group M)| ≤
      ω' ^ 2 * ∫ V, W V ∂(sliceHaar3D SU2Group M) :=
    abs_wint_le hW hW0 (hBc.pow 2) fun V ↦ by
      change |(b V - c') ^ 2| ≤ ω' ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbm V) 2
  have hvarB : (∫ V, W V ∂(sliceHaar3D SU2Group M)) *
        ∫ V, (b V - c') ^ 2 * W V ∂(sliceHaar3D SU2Group M) -
        (∫ V, (b V - c') * W V ∂(sliceHaar3D SU2Group M)) ^ 2 ≤
      ω' ^ 2 * (∫ V, W V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
    nlinarith [sq_nonneg (∫ V, (b V - c') * W V ∂(sliceHaar3D SU2Group M)),
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB2) hq.le]
  have hG := wint_abs_centred_le hW hWp hBc (σ := ω') (v := ω' ^ 2) hω' le_rfl hvarB
  have k1 := wint_sub_mul_sub hW ha hb c c'
  have k2 := wint_sub_const hW ha c
  have k3 := wint_sub_const hW hb c'
  have eab : ∫ V, a V * b V * W V ∂(sliceHaar3D SU2Group M) =
      ∫ V, b V * a V * W V ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change a V * b V * W V = b V * a V * W V
      ring)
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = ∫ V, W V ∂(sliceHaar3D SU2Group M) := ⟨_, rfl⟩
  obtain ⟨mB, hmB⟩ : ∃ mB : ℝ, mB = ∫ V, (b V - c') * W V ∂(sliceHaar3D SU2Group M) :=
    ⟨_, rfl⟩
  rw [← hqd] at hq hG k1 k2 k3 ⊢
  rw [← hmB] at hG k3
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦
      q * ((a V - c) * (b V - c') * W V)) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul ((hAc.mul hBc).mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦ mB * ((a V - c) * W V))
      (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hAc.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have es : ∫ V, (a V - c) * (q * (b V - c') - mB) * W V ∂(sliceHaar3D SU2Group M) =
      q * ∫ V, (a V - c) * (b V - c') * W V ∂(sliceHaar3D SU2Group M) -
        mB * ∫ V, (a V - c) * W V ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (a V - c) * (q * (b V - c') - mB) * W V =
      q * ((a V - c) * (b V - c') * W V) - mB * ((a V - c) * W V)
    ring
  have hid : q * ∫ V, b V * a V * W V ∂(sliceHaar3D SU2Group M) -
      (∫ V, a V * W V ∂(sliceHaar3D SU2Group M)) * ∫ V, b V * W V ∂(sliceHaar3D SU2Group M) =
      ∫ V, (a V - c) * (q * (b V - c') - mB) * W V ∂(sliceHaar3D SU2Group M) := by
    rw [es, k1, k2, eab]
    linear_combination (∫ V, a V * W V ∂(sliceHaar3D SU2Group M) - c * q) * k3
  have hgc : Continuous fun V : Link3D M → SU2Group ↦ q * (b V - c') - mB :=
    (continuous_const.mul hBc).sub continuous_const
  have i3 : Integrable (fun V : Link3D M → SU2Group ↦
      |(a V - c) * (q * (b V - c') - mB) * W V|) (sliceHaar3D SU2Group M) :=
    (((hAc.mul hgc).mul hW).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i4 : Integrable (fun V : Link3D M → SU2Group ↦
      ω * (|q * (b V - c') - mB| * W V)) (sliceHaar3D SU2Group M) :=
    (continuous_const.mul (hgc.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V : Link3D M → SU2Group, |(a V - c) * (q * (b V - c') - mB) * W V| ≤
      ω * (|q * (b V - c') - mB| * W V) := fun V ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 V), mul_assoc]
    exact mul_le_mul_of_nonneg_right (ham V) (mul_nonneg (abs_nonneg _) (hW0 V))
  rw [hid]
  calc |∫ V, (a V - c) * (q * (b V - c') - mB) * W V ∂(sliceHaar3D SU2Group M)|
      ≤ ∫ V, |(a V - c) * (q * (b V - c') - mB) * W V| ∂(sliceHaar3D SU2Group M) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, ω * (|q * (b V - c') - mB| * W V) ∂(sliceHaar3D SU2Group M) := integral_mono i3 i4 hpt
    _ = ω * ∫ V, |q * (b V - c') - mB| * W V ∂(sliceHaar3D SU2Group M) := integral_const_mul _ _
    _ ≤ ω * (ω' * q ^ 2) := mul_le_mul_of_nonneg_left hG hω
    _ = ω * ω' * q ^ 2 := by ring

/-! ## Section 3. Two squares, each integrated over some of its links -/

/-- **The covariance of two squares, each integrated over some of its links.** If the links of
`p` at the places `is` are not links of `p'`, the links of `p'` at the places `is'` are far
from the links of `p` at the places `is`, the mean of `ψ` of the holonomy of `p` over its
links at `is` stays within `ω` of `c`, and the mean of `ψ'` of the holonomy of `p'` over its
links at `is'` within `ω'` of `c'`, then `|q ⟨ψ_p ψ'_p'⟩ − ⟨ψ_p⟩ ⟨ψ'_p'⟩| ≤ ω ω' q²`. -/
theorem abs_cov_two_squares_of_some (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hpos : ∀ q g, 0 < w q g) (p p' : Plaquette3D M)
    (is is' : List (Fin 4)) {ψ ψ' : SU2Group → ℝ} (hψ : Continuous ψ) (hψ' : Continuous ψ')
    (h1 : ∀ i ∈ is, ∀ k, plaqLinks3D p' k ≠ plaqLinks3D p i)
    (h2 : ∀ i' ∈ is', FarFromSome p is (plaqLinks3D p' i')) {c ω c' ω' : ℝ} (hω' : 0 < ω')
    (hm : ∀ V, |condList SU2Group w (someLinks p is)
      (fun V ↦ ψ (plaquetteHolonomy3D V p)) V - c| ≤ ω)
    (hm' : ∀ V, |condList SU2Group w (someLinks p' is')
      (fun V ↦ ψ' (plaquetteHolonomy3D V p')) V - c'| ≤ ω') :
    |(∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, ψ (plaquetteHolonomy3D V p) * ψ' (plaquetteHolonomy3D V p') *
            spatW SU2Group w V ∂(sliceHaar3D SU2Group M) -
        (∫ V, ψ (plaquetteHolonomy3D V p) * spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V
            ∂(sliceHaar3D SU2Group M)| ≤
      ω * ω' * (∫ V, spatW SU2Group w V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group w V :=
    continuous_spatW SU2Group hw
  have hWp : ∀ V : Link3D M → SU2Group, 0 < spatW SU2Group w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_pos fun q _ ↦ hpos _ _
  have hX : Continuous fun V : Link3D M → SU2Group ↦ ψ (plaquetteHolonomy3D V p) :=
    hψ.comp (continuous_plaquetteHolonomy3D SU2Group p)
  have hX' : Continuous fun V : Link3D M → SU2Group ↦ ψ' (plaquetteHolonomy3D V p') :=
    hψ'.comp (continuous_plaquetteHolonomy3D SU2Group p')
  have hmc := continuous_condList SU2Group hw hpos (someLinks p is) hX
  have hmc' := continuous_condList SU2Group hw hpos (someLinks p' is') hX'
  have hX'free : ∀ e ∈ someLinks p is, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      ψ' (plaquetteHolonomy3D (Function.update V e x) p') =
        ψ' (plaquetteHolonomy3D V p') := by
    intro e he V x
    obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
    rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
      Function.update_of_ne (h1 i hi 0), Function.update_of_ne (h1 i hi 1),
      Function.update_of_ne (h1 i hi 2), Function.update_of_ne (h1 i hi 3)]
  have hmfree : ∀ e ∈ someLinks p' is', ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p))
          (Function.update V e x) =
        condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V := by
    intro e he V x
    obtain ⟨i', hi', rfl⟩ := mem_someLinks.mp he
    exact condList_some_update_of_far hM3 hpos p is ψ (h2 i' hi') V x
  have t1 := integral_condList SU2Group hw hpos (someLinks p is) hX hX' hX'free
  have t2 := integral_condList SU2Group hw hpos (someLinks p' is') hX' hmc hmfree
  have t3 := integral_condList SU2Group hw hpos (someLinks p is) hX
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  have t4 := integral_condList SU2Group hw hpos (someLinks p' is') hX'
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at t3 t4
  have e12 : ∫ V, condList SU2Group w (someLinks p is)
          (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
        ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) =
      ∫ V, ψ' (plaquetteHolonomy3D V p') *
        condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
        spatW SU2Group w V ∂(sliceHaar3D SU2Group M) :=
    integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
      change condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
          ψ' (plaquetteHolonomy3D V p') * spatW SU2Group w V =
        ψ' (plaquetteHolonomy3D V p') *
          condList SU2Group w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V *
          spatW SU2Group w V
      ring)
  rw [t1, e12, t2, t3, t4]
  exact abs_cov_le_of_ranges hW hWp hmc hmc' hω' hm hm'

/-! ## Section 4. The window of the second rung -/

omit [∀ a, NeZero (M a)] in
theorem someLinks_all (p : Plaquette3D M) : someLinks p [0, 1, 2, 3] = sqLinks p := rfl

theorem su2_four_links_range_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (r : Plaquette3D M)
    (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) (someLinks r [0, 1, 2, 3])
      (fun V ↦ χ (plaquetteHolonomy3D V r)) V - 45345 / 100000| ≤ 18185 / 100000 := by
  rw [someLinks_all]
  obtain ⟨b1, b2, _, _⟩ := su2_square_mean_bounds_second hM hM3 hβ1 hβ2 r V
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem su2_three_links_range_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (r : Plaquette3D M) (j : Fin 4)
    (V : Link3D M → SU2Group) :
    |condList SU2Group (wilsonP χ β) (someLinks r (othersOf j))
      (fun V ↦ χ (plaquetteHolonomy3D V r)) V - 41245 / 100000| ≤ 34145 / 100000 := by
  obtain ⟨b1, b2, _, _⟩ := su2_three_links_mean_bounds_second hM hM3 hβ1 hβ2 r V
    (othersOf_spec j).1 (othersOf_spec j).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Two far squares on the window of the second rung**:
`|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ (0.18185)² q²` when every link of `p'` is far from `p`. -/
theorem su2_abs_cov_far_squares_sharp_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M)
    (hfar : ∀ i, FarLink p (plaqLinks3D p' i)) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      18185 / 100000 * (18185 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  exact abs_cov_two_squares_of_some hM3 (fun q ↦ continuous_wilsonP β q)
    (fun _ _ ↦ Real.exp_pos _) p p' [0, 1, 2, 3] [0, 1, 2, 3]
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (fun i _ k ↦ ((hfar k).ne_link i).symm)
    (fun i' _ ↦ farFromSome_of_farLink (hfar i') _) (by norm_num)
    (su2_four_links_range_second hM hM3 hβ1 hβ2 p)
    (su2_four_links_range_second hM hM3 hβ1 hβ2 p')

/-- **Two squares with a common link whose other links are apart, on the window of the second
rung.** For two different squares of which `p'` holds the link of `p` at the place `j`, if
the links of `p'` at the places other than `j'` are far from the links of `p` at the places
other than `j`: `|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ (0.34145)² q²`. -/
theorem su2_abs_cov_squares_sharing_a_link_apart_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) {p p' : Plaquette3D M}
    (hpp : p' ≠ p) {j : Fin 4} (hj : p' ∈ starSet (plaqLinks3D p j)) (j' : Fin 4)
    (hfar : ∀ i', i' ≠ j' → FarFromSome p (othersOf j) (plaqLinks3D p' i')) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      34145 / 100000 * (34145 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  refine abs_cov_two_squares_of_some hM3 (fun q ↦ continuous_wilsonP β q)
    (fun _ _ ↦ Real.exp_pos _) p p' (othersOf j) (othersOf j')
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (fun i hi k hk ↦ ?_) (fun i' hi' ↦ hfar i' ((mem_othersOf i' j').mp hi')) (by norm_num)
    (su2_three_links_range_second hM hM3 hβ1 hβ2 p j)
    (su2_three_links_range_second hM hM3 hβ1 hβ2 p' j')
  have hno : p' ∉ starSet (plaqLinks3D p i) :=
    not_mem_starSet_of_ne hM3 hpp (Ne.symm ((mem_othersOf i j).mp hi)) hj
  exact hno (mem_starSet.mpr ⟨k, hk⟩)

/-- **Two squares with no common link and at most one link of `p'` read by the mean of `p`,
on the window of the second rung.** If no link of `p` is a link of `p'` and the links of `p'`
at the places other than `j'` are far from `p`:
`|q ⟨χ_p χ_p'⟩ − ⟨χ_p⟩ ⟨χ_p'⟩| ≤ 0.18185 · 0.34145 q²`. -/
theorem su2_abs_cov_squares_one_bridge_second (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a)
    {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (p p' : Plaquette3D M)
    (j' : Fin 4) (h1 : ∀ i k, plaqLinks3D p' k ≠ plaqLinks3D p i)
    (hfar : ∀ i', i' ≠ j' → FarLink p (plaqLinks3D p' i')) :
    |(∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p) * χ (plaquetteHolonomy3D V p') *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) -
        (∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)) *
          ∫ V, χ (plaquetteHolonomy3D V p') * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M)| ≤
      18185 / 100000 * (34145 / 100000) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M)) ^ 2 := by
  exact abs_cov_two_squares_of_some hM3 (fun q ↦ continuous_wilsonP β q)
    (fun _ _ ↦ Real.exp_pos _) p p' [0, 1, 2, 3] (othersOf j')
    (continuous_charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    (fun i _ k ↦ h1 i k)
    (fun i' hi' ↦ farFromSome_of_farLink (hfar i' ((mem_othersOf i' j').mp hi')) _)
    (by norm_num) (su2_four_links_range_second hM hM3 hβ1 hβ2 p)
    (su2_three_links_range_second hM hM3 hβ1 hβ2 p' j')

end

end Aperanton.SharpCovarianceOfTwoSquares4D
