/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
import Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D
/-!
# The second difference of a function of fields over a window is the sum of a local density

Namespace `Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D`.

## What it binds

A function `Φ` of the link fields of SU(2) on a torus with the symmetries of the lattice and with
the exchange for one link and for a set of links (sets 1222sz, 1222tb), and four fields, held as one
field `U` with four values at every link. `crossOf Φ U = Φ(U₀) - Φ(U₁) - Φ(U₂) + Φ(U₃)`.
`SizesNear l U z a b x s` says that within two cells of the site `z` the links have sizes of at most
`1 + x` and the plaquettes sizes of at most `s` beside one, in the size of four points with the
weights `a`, `b` for the two differences (set 1222ua). `SmallFour Φ H₀ H₁ s₀` says that over four
fields within `s ≤ s₀` of the unit in this size the second difference is at most
`(H₀ + H₁ s) s ^ 2 / (a b)` for each link.

## What it proves

1. `abs_sub_le_density`: THE CHANGE OF A FUNCTION IS BOUNDED BY THE SUM OF A LOCAL DENSITY, for
   every group with a length: the sum over the tiles of a box, counted.
2. `twoSided_quat4`, `linkExchange_crossOf`, `boxExchange_crossOf`, `crossOf_gauge`,
   `crossOf_pullBack`: four fields are one field of a product of groups, and the second difference
   has the laws of the function.
3. `cross_tile_le`: THE SECOND DIFFERENCE ON A TILE, each field in the gauge of its own comb.
4. `abs_crossOf_le`: THE SECOND DIFFERENCE OVER A WINDOW is at most `26244 l ^ 4` times the sum of
   the density `(H₀ + H₁ s') s' ^ 2 / (a b)`, `s' = 144 l s`, over the sites at which the first two
   or the last two fields differ, up to the errors of the exchange.

## The proof

The comparison of two fields by tiles holds for fields of any group. It is applied to the group of
four elements of SU(2), to the given four fields and to the four fields of which the first two and
the last two are equal; there the second difference is zero, on the torus and on every tile.

## The row

The weights `a` and `b` and the size `s` are chosen at every site. With them the bound is of the
right order in the size of a cell: it holds squares of differences of plaquettes and fourth powers
of differences of links, and no third power of a difference of links, because every field is read in
its own gauge.

## The constants at the values the hypotheses force

`l` is a power of the logarithm of the side of a step, so `26244 l ^ 4` and `144 l` are such powers.
They stand before the squares of plaquettes that are smaller than every such power.

## The controls

Four equal fields give zero on both sides but for the errors of the exchange. The forged claim
leaves the density out; the square of one plaquette refutes it.

## The field it works towards

Two pairs that cannot save are one over the action of a level, and with it the exchange of outsides
at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`abs_sub_le_density`; `quat4`; `quat4_apply`; `twoSided_quat4`; `length_le_quat4`;
`quat4_length_le`; `fourSize_star`; `fourSize_quat4_inv`; `fourSize_quat4_inv_sub`; `fieldOf`;
`crossOf`; `fieldOf_pullBack`; `crossOf_gauge`; `crossOf_pullBack`; `abs_cross_le`; `cross_four`;
`linkExchange_crossOf`; `boxExchange_crossOf`; `pullBack_cases`; `SmallFour`; `cross_tile_le`;
`Close`; `SizesNear`; `crossOf_eq_zero`; `fourDensity`; `abs_crossOf_le`.

## The domain of the statements

SU(2) in four dimensions; tori whose sides are multiples of the periods of the tiles
(`TileNumbers`); all fields that are clean on the box of the tiles.
-/

set_option autoImplicit false

namespace Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop loop_swap Clean clean_iff)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided offOne)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (quatHom
  twoSided_quatHom)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (pullBack_map)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
open Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D

/-! ## Section 1. The change of a function against a density -/

section Density

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G] {δ : G → ℝ} {l K : ℕ}
  {m r : Fin 4 → ℕ}

/-- **THE CHANGE OF A FUNCTION IS BOUNDED BY THE SUM OF A LOCAL DENSITY.** Two fields are clean on a
    box of `K + 1` cells on every axis and differ in its inner part only; `S` holds the first sites
    of the links on which they differ. If at every such link the difference of the values of the
    function on each tile through the link is at most the density `e` there, for each link of the
    torus, then the difference of its values is at most `26244 l ^ 4` times the sum of the density
    over `S`, up to the errors of the exchange. -/
theorem abs_sub_le_density (hδ : IsLength δ) {t η η' : ℝ} (h0 : 0 ≤ t) (hη : 0 ≤ η) {D : ℕ}
    (hl : D + 1 ≤ l) (T : TileNumbers N l K m r) {Ψ : (Link4D N → G) → ℝ}
    (hΨ : LinkExchange δ (t + 4 * t) D η Ψ) (hΨ' : BoxExchange δ t D ((K + 1) * l) η' Ψ)
    (hg : ∀ (g : Site4D N → G) V, Ψ (gaugeTransform4D g V) = Ψ V)
    (ht : ∀ (v : Site4D N) V, Ψ (pullBack (moveBy v) V) = Ψ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Ψ (pullBack (isoMap σ v) V) = Ψ V)
    {U U' : Link4D N → G} (hU : CleanOn δ t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn δ t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {S : Finset (Site4D N)}
    (hS : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ S) {e : Site4D N → ℝ} (he : ∀ z ∈ S, 0 ≤ e z)
    (hval : ∀ w : Fin 4 → List (ℕ × Bool), (∀ κ, IsTile K (m κ) (w κ)) → ∀ z ν,
      z ∈ wordBox N l w → shiftSite4D z ν ∈ wordBox N l w → U' (z, ν) ≠ U (z, ν) →
        |wordsValue Ψ U' l ((K + 1) * l) w - wordsValue Ψ U l ((K + 1) * l) w| ≤
          e z * Fintype.card (Link4D N)) :
    |Ψ U' - Ψ U| ≤ 26244 * (l : ℝ) ^ 4 * ∑ z ∈ S, e z +
      320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * (((K : ℝ) + 1) * l) ^ 4 * η + η' := by
  classical
  have hl0 : 0 < l := by omega
  have hk : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  obtain ⟨R, hRe⟩ : ∃ R : ℝ, R = ((∏ κ, 2 * r κ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hR : 0 < R := by
    rw [hRe]
    refine Nat.cast_pos.mpr (prod_pos fun κ _ ↦ ?_)
    have h3 := (tileNumbers_pos T κ).2
    omega
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Fintype.card (Link4D N) := ⟨_, rfl⟩
  have eC : C = R * (4 * (((K : ℝ) + 1) * l) ^ 4) := by
    rw [hC, card_links_eq T, Nat.cast_mul, ← hRe, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact Nat.cast_nonneg _
  have hN : ∀ μ, (0 : ℝ) < N μ := fun μ ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N μ)))
  have eN : ∀ μ, (N μ : ℝ) = 2 * r μ * (((K : ℝ) + 1) * l) := by
    intro μ
    have h1 : N μ = 2 * r μ * ((K + 1) * l) := by
      rw [← T.sides μ, ← T.runs μ]
      ring
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  -- the errors of the exchange
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, ∀ μ, c μ = C * η / N μ := ⟨fun μ ↦ C * η / N μ, fun _ ↦ rfl⟩
  have hc0 : ∀ μ, 0 ≤ c μ := by
    intro μ
    rw [hc]
    exact div_nonneg (mul_nonneg hC0 hη) (hN μ).le
  have hc1 : ∀ μ s, ((layerLinks N μ s).card : ℝ) * η ≤ c μ := by
    intro μ s
    rw [hc, le_div_iff₀ (hN μ)]
    have h2 : ((layerLinks N μ s).card : ℝ) * N μ ≤ C := by
      rw [hC, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (card_layerLinks_mul_le μ s)
    calc ((layerLinks N μ s).card : ℝ) * η * N μ = ((layerLinks N μ s).card : ℝ) * N μ * η := by
          ring
      _ ≤ C * η := mul_le_mul_of_nonneg_right h2 hη
  have hE : ∀ μ, r μ * ((4 * (K : ℝ) ^ 2 + 1) *
      (((2 * (K + 2) * l * ((K + 1) * l) : ℕ) : ℝ) * c μ)) ≤
        (4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l) * C * η := by
    intro μ
    have h2 : c μ * (2 * r μ * (((K : ℝ) + 1) * l)) = C * η := by
      rw [← eN μ, hc]
      exact div_mul_cancel₀ _ (hN μ).ne'
    refine le_of_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    linear_combination ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * h2
  have h1 := abs_sub_le_tiles hδ h0 hl T hΨ hΨ' hg ht hiso hU hU' hin hc0 hc1 hE
  -- the density on the tiles
  have hβ : ∀ z ∈ S, 0 ≤ C * e z := fun z hz ↦ mul_nonneg hC0 (he z hz)
  have h2 := tiles_count (K := K) (m := m) hl0 hβ (fun z κ ↦ (z κ).val)
    (B := fun x₀ x₁ x₂ x₃ ↦ |wordsValue Ψ U' l ((K + 1) * l) ![x₀, x₁, x₂, x₃] -
      wordsValue Ψ U l ((K + 1) * l) ![x₀, x₁, x₂, x₃]|) (by
      intro x₀ x₁ x₂ x₃ h₀ h₁ h₂ h₃
      have hw : ∀ κ, IsTile K (m κ) (![x₀, x₁, x₂, x₃] κ) := by
        intro κ
        fin_cases κ
        · exact h₀
        · exact h₁
        · exact h₂
        · exact h₃
      obtain ⟨w, hwe⟩ : ∃ w : Fin 4 → List (ℕ × Bool), w = ![x₀, x₁, x₂, x₃] := ⟨_, rfl⟩
      have f0 : x₀ = w 0 := by rw [hwe]; rfl
      have f1 : x₁ = w 1 := by rw [hwe]; rfl
      have f2 : x₂ = w 2 := by rw [hwe]; rfl
      have f3 : x₃ = w 3 := by rw [hwe]; rfl
      rw [← hwe] at hw
      change |wordsValue Ψ U' l ((K + 1) * l) ![x₀, x₁, x₂, x₃] -
        wordsValue Ψ U l ((K + 1) * l) ![x₀, x₁, x₂, x₃]| ≤ _
      rw [← hwe, f0, f1, f2, f3]
      have pos : ∀ z ∈ S, 0 ≤ C * e z * hit l (w 0) (z 0).val * hit l (w 1) (z 1).val *
          hit l (w 2) (z 2).val * hit l (w 3) (z 3).val := fun z hz ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hβ z hz) (hit_nonneg _ _ _))
          (hit_nonneg _ _ _)) (hit_nonneg _ _ _)) (hit_nonneg _ _ _)
      by_cases h : ∃ z ν, z ∈ wordBox N l w ∧ shiftSite4D z ν ∈ wordBox N l w ∧
          U' (z, ν) ≠ U (z, ν)
      · obtain ⟨z, ν, hz, hz', hne⟩ := h
        have hzS := hS z ν hne
        refine (hval w hw z ν hz hz' hne).trans (le_trans (le_of_eq ?_)
          (single_le_sum (f := fun z ↦ C * e z * hit l (w 0) (z 0).val * hit l (w 1) (z 1).val *
            hit l (w 2) (z 2).val * hit l (w 3) (z 3).val) pos hzS))
        rw [hit_of_wordBox hl0 T hw hz 0, hit_of_wordBox hl0 T hw hz 1,
          hit_of_wordBox hl0 T hw hz 2, hit_of_wordBox hl0 T hw hz 3, mul_one, mul_one, mul_one,
          mul_one, ← hC, mul_comm]
      · have hm : ∀ κ, 0 < m κ := fun κ ↦ (tileNumbers_pos T κ).1
        have fit : FitMap (wordsMap N N l ((K + 1) * l) w) :=
          wordsMap_fit hl0 T.sides fun κ ↦ isTile_closed l (hm κ) (hw κ)
        have mem : ∀ x, onSites (wordsMap N N l ((K + 1) * l) w) x ∈ wordBox N l w :=
          wordsMap_mem_wordBox hl0 (fun κ ↦ tile_below (hw κ)) fun κ ↦ by
            rw [tile_length (hm κ) (hw κ)]
            exact T.sides κ
        have e1 : pullBack (wordsMap N N l ((K + 1) * l) w) U' =
            pullBack (wordsMap N N l ((K + 1) * l) w) U :=
          pullBack_eq_of_eq_on fit mem fun z ν h1 h2 ↦ by_contra fun h3 ↦ h ⟨z, ν, h1, h2, h3⟩
        unfold wordsValue
        rw [e1, sub_self, abs_zero]
        exact sum_nonneg pos)
  rw [← mul_sum] at h2
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ z ∈ S, e z := ⟨_, rfl⟩
  rw [← hZ] at h2 ⊢
  rw [← hRe] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ hR]
  refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
  have h3 : (9 / ((K : ℝ) + 1)) ^ 4 * ((K : ℝ) + 1) ^ 4 = 6561 := by
    rw [← mul_pow, div_mul_cancel₀ _ hk.ne']
    norm_num
  rw [eC]
  linear_combination (4 * R * (l : ℝ) ^ 4 * Z) * h3

end Density

/-! ## Section 2. Four fields as one field, and the second difference of a function -/

section Quadruples

/-- Four elements of SU(2) as four unit quaternions. -/
def quat4 : (Fin 4 → SU2Group) →* (Fin 4 → ℍ) where
  toFun g := fun i ↦ quat (g i)
  map_one' := funext fun _ ↦ quat_one
  map_mul' g h := funext fun i ↦ quat_mul (g i) (h i)

theorem quat4_apply (g : Fin 4 → SU2Group) (i : Fin 4) : quat4 g i = quat (g i) := rfl

/-- Multiplication by four unit quaternions raises no norm. -/
theorem twoSided_quat4 (g : Fin 4 → SU2Group) : TwoSided (quat4 g) := by
  constructor
  · intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    rw [Pi.mul_apply, quat4_apply, norm_mul, norm_quat, one_mul]
    exact norm_le_pi_norm x i
  · intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    rw [Pi.mul_apply, quat4_apply, norm_mul, norm_quat, mul_one]
    exact norm_le_pi_norm x i

/-- The length of four elements bounds the length of each. -/
theorem length_le_quat4 (g : Fin 4 → SU2Group) (i : Fin 4) :
    offOne quatHom (g i) ≤ offOne quat4 g := norm_le_pi_norm (quat4 g - 1) i

theorem quat4_length_le {g : Fin 4 → SU2Group} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, offOne quatHom (g i) ≤ s) : offOne quat4 g ≤ s :=
  (pi_norm_le_iff_of_nonneg hs).mpr h

/-- The size of four points does not see a conjugation of them all. -/
theorem fourSize_star (a b : ℝ) (q : Fin 4 → ℍ) :
    fourSize a b (fun i ↦ star (q i)) = fourSize a b q := by
  have h1 : ∀ x y : ℍ, ‖star x - star y‖ = ‖x - y‖ := fun x y ↦ by
    rw [← star_sub, Quaternion.norm_star]
  have h2 : cross (fun i ↦ star (q i)) = star (cross q) := by
    unfold cross
    rw [star_add, star_sub, star_sub]
  unfold fourSize topOf firstOf secondOf
  rw [h2, Quaternion.norm_star, h1, h1, h1, h1, Quaternion.norm_star, Quaternion.norm_star,
    Quaternion.norm_star, Quaternion.norm_star]

/-- Four elements and their inverses have the same size. -/
theorem fourSize_quat4_inv (a b : ℝ) (g : Fin 4 → SU2Group) :
    fourSize a b (quat4 g⁻¹) = fourSize a b (quat4 g) := by
  have h : quat4 g⁻¹ = fun i ↦ star (quat4 g i) := funext fun i ↦ quat_inv_star (g i)
  rw [h, fourSize_star]

theorem fourSize_quat4_inv_sub (a b : ℝ) (g : Fin 4 → SU2Group) :
    fourSize a b (quat4 g⁻¹ - 1) = fourSize a b (quat4 g - 1) := by
  have h : quat4 g⁻¹ - 1 = fun i ↦ star ((quat4 g - 1) i) := funext fun i ↦ by
    change quat (g i)⁻¹ - 1 = star (quat (g i) - 1)
    rw [star_sub, star_one, quat_inv_star]
  rw [h, fourSize_star]

variable {N' N : Fin 4 → ℕ}

/-- One of the four fields. -/
def fieldOf {G : Type*} (U : Link4D N → Fin 4 → G) (i : Fin 4) : Link4D N → G := fun e ↦ U e i

/-- **THE SECOND DIFFERENCE OF A FUNCTION OF FIELDS** over four fields. -/
def crossOf {G : Type*} (Φ : (Link4D N → G) → ℝ) (U : Link4D N → Fin 4 → G) : ℝ :=
  cross fun i ↦ Φ (fieldOf U i)

theorem fieldOf_pullBack {G : Type*} [Group G] (φ : CoordMap N' N) (U : Link4D N → Fin 4 → G)
    (i : Fin 4) : fieldOf (pullBack φ U) i = pullBack φ (fieldOf U i) :=
  funext fun e ↦ (pullBack_map (Pi.evalMonoidHom (fun _ : Fin 4 ↦ G) i) φ U e).symm

theorem crossOf_gauge {G : Type*} [Group G] {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) V, Φ (gaugeTransform4D g V) = Φ V) (g : Site4D N → Fin 4 → G)
    (U : Link4D N → Fin 4 → G) : crossOf Φ (gaugeTransform4D g U) = crossOf Φ U :=
  congrArg cross (funext fun i ↦ hg (fun z ↦ g z i) (fieldOf U i))

theorem crossOf_pullBack {G : Type*} [Group G] {Φ : (Link4D N → G) → ℝ} {φ : CoordMap N N}
    (h : ∀ V, Φ (pullBack φ V) = Φ V) (U : Link4D N → Fin 4 → G) :
    crossOf Φ (pullBack φ U) = crossOf Φ U := by
  refine congrArg cross (funext fun i ↦ ?_)
  rw [fieldOf_pullBack, h]

theorem abs_cross_le {q : Fin 4 → ℝ} {c : ℝ} (h : ∀ i, |q i| ≤ c) : |cross q| ≤ 4 * c := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  unfold cross
  exact abs_le.mpr ⟨by linarith only [h0.1, h1.2, h2.2, h3.1],
    by linarith only [h0.2, h1.1, h2.1, h3.2]⟩

theorem cross_four (Φ : (Link4D N → SU2Group) → ℝ) (V₀ V₁ W₀ W₁ : Link4D N → Fin 4 → SU2Group) :
    crossOf Φ V₁ - crossOf Φ V₀ - crossOf Φ W₁ + crossOf Φ W₀ =
      cross fun i ↦ Φ (fieldOf V₁ i) - Φ (fieldOf V₀ i) - Φ (fieldOf W₁ i) + Φ (fieldOf W₀ i) := by
  unfold crossOf cross
  ring

/-- **THE EXCHANGE OF THE SECOND DIFFERENCE FOR ONE LINK.** -/
theorem linkExchange_crossOf {Φ : (Link4D N → SU2Group) → ℝ} {t η : ℝ} {D : ℕ}
    (hΦ : LinkExchange (offOne quatHom) t D η Φ) :
    LinkExchange (offOne quat4) t D (4 * η) (crossOf Φ) := by
  intro e V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5 h6 h7 h8
  have cl : ∀ {V : Link4D N → Fin 4 → SU2Group}, Clean (offOne quat4) t V → ∀ i,
      Clean (offOne quatHom) t (fieldOf V i) := fun h i p ↦
    (length_le_quat4 (plaquetteHolonomy4D _ p) i).trans (h p)
  rw [cross_four]
  exact abs_cross_le fun i ↦ hΦ e (fieldOf V₀ i) (fieldOf V₁ i) (fieldOf W₀ i) (fieldOf W₁ i)
    (cl h1 i) (cl h2 i) (cl h3 i) (cl h4 i) (fun e' he ↦ congrFun (h5 e' he) i)
      (fun e' he ↦ congrFun (h6 e' he) i) (fun e' he ↦ congrFun (h7 e' he) i) (congrFun h8 i)

/-- **THE EXCHANGE OF THE SECOND DIFFERENCE FOR A SET OF LINKS.** -/
theorem boxExchange_crossOf {Φ : (Link4D N → SU2Group) → ℝ} {t η : ℝ} {D P : ℕ}
    (hΦ : BoxExchange (offOne quatHom) t D P η Φ) :
    BoxExchange (offOne quat4) t D P (4 * η) (crossOf Φ) := by
  intro A o V₀ V₁ W₀ W₁ h1 h2 h3 h4 h5
  rw [cross_four]
  exact abs_cross_le fun i ↦ hΦ A o (fieldOf V₀ i) (fieldOf V₁ i) (fieldOf W₀ i) (fieldOf W₁ i) h1
    (fun e he ↦ congrFun (h2 e he) i) (fun e he ↦ congrFun (h3 e he) i)
      (fun e he ↦ ⟨congrFun (h4 e he).1 i, congrFun (h4 e he).2 i⟩)
        fun x μ ν hne hx ↦ ⟨(length_le_quat4 (loop V₀ x μ ν) i).trans (h5 x μ ν hne hx).1,
          (length_le_quat4 (loop V₁ x μ ν) i).trans (h5 x μ ν hne hx).2⟩

end Quadruples

/-! ## Section 3. The second difference on a tile -/

section Tile

variable {N' N : Fin 4 → ℕ}

/-- A property of the values of a pull-back, from the values of the field and of their inverses on
    the image and the unit. -/
theorem pullBack_cases {G : Type*} [Group G] {P : G → Prop} (h1 : P 1) {φ : CoordMap N' N}
    (hφ : FitMap φ) {A : Set (Site4D N)} (hA : ∀ x, onSites φ x ∈ A) {W : Link4D N → G}
    (h : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A → P (W (z, ν)) ∧ P (W (z, ν))⁻¹) (e : Link4D N') :
    P (pullBack φ W e) := by
  obtain ⟨x, μ⟩ := e
  have g := goes_onSites hφ x μ
  have m1 := hA x
  have m2 := hA (shiftSite4D x μ)
  change P (moveVal W (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ)
  cases hd : φ.dir μ (x μ) with
  | up =>
    rw [hd] at g
    have e1 : onSites φ (shiftSite4D x μ) = shiftSite4D (onSites φ x) μ := g
    exact (h _ μ m1 (by rw [← e1]; exact m2)).1
  | stay => exact h1
  | down =>
    rw [hd] at g
    have e1 : onSites φ x = shiftSite4D (onSites φ (shiftSite4D x μ)) μ := g
    exact (h _ μ m2 (by rw [← e1]; exact m1)).2

variable [∀ κ, NeZero (N κ)]

/-- **SMALL SECOND DIFFERENCES NEAR THE UNIT FIELD.** Over four fields whose links have, for some
    weights of the two differences, a size of at most `s ≤ s₀` beside one, the second difference of
    the function is at most `(H₀ + H₁ s) s ^ 2` over the product of the weights, for each link. -/
def SmallFour (Φ : (Link4D N → SU2Group) → ℝ) (H₀ H₁ s₀ : ℝ) : Prop :=
  ∀ (V : Link4D N → Fin 4 → SU2Group) (a b s : ℝ), 0 < a → 0 < b → 0 ≤ s → s ≤ s₀ →
    (∀ e, fourSize a b (quat4 (V e) - 1) ≤ s) →
      a * b * |crossOf Φ V| ≤ (H₀ + H₁ * s) * s ^ 2 * Fintype.card (Link4D N)

variable {l K : ℕ} {m r : Fin 4 → ℕ}

/-- **THE SECOND DIFFERENCE ON A TILE.** The four fields are read in the gauges of their own combs
    on the box of the tile: only the sizes of the plaquettes count there, and the size of the links
    enters through the walks alone. -/
theorem cross_tile_le (hl : 0 < l) (T : TileNumbers N l K m r) {Φ : (Link4D N → SU2Group) → ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V) {H₀ H₁ s₀ : ℝ}
    (hs : SmallFour Φ H₀ H₁ s₀) {U : Link4D N → Fin 4 → SU2Group} {a b x s : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hx : 0 ≤ x) (hs0 : 0 ≤ s) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ))
    (hU : ∀ z ν, z ∈ wordBox N l w → shiftSite4D z ν ∈ wordBox N l w →
      fourSize a b (quat4 (U (z, ν))) ≤ 1 + x)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ wordBox N l w → shiftSite4D z μ ∈ wordBox N l w →
      shiftSite4D z ν ∈ wordBox N l w → shiftSite4D (shiftSite4D z μ) ν ∈ wordBox N l w →
        fourSize a b (quat4 (loop U z μ ν) - 1) ≤ s)
    (hx1 : 8 * (l : ℝ) * x ≤ 1) (hs1 : 72 * (l : ℝ) * s ≤ 1) (hs2 : 144 * (l : ℝ) * s ≤ s₀) :
    a * b * |wordsValue (crossOf Φ) U l ((K + 1) * l) w| ≤
      (H₀ + H₁ * (144 * l * s)) * (144 * l * s) ^ 2 * Fintype.card (Link4D N) := by
  have hS := ringSize_fourSize (A := ℍ) ha.le hb.le
  have hm : ∀ κ, 0 < m κ := fun κ ↦ (tileNumbers_pos T κ).1
  obtain ⟨x₀, n, hn, eB⟩ := wordBox_eq (N := N) (l := l) hm hw
  have room : ∀ κ, n κ + 1 < N κ := by
    intro κ
    have h1 := T.eight κ
    have h2 : 16 * l ≤ N κ := by
      rw [← T.sides κ]
      exact Nat.mul_le_mul_right l (by omega)
    have h3 := hn κ
    omega
  rw [eB] at hU hp
  have c2 : ((2 * l : ℕ) : ℝ) = 2 * l := by rw [Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨g, hg'⟩ := exists_gauge_size (ρ := quat4) hS room hn hx hs0
    (fun z ν h1 h2 ↦ ⟨hU z ν h1 h2, by
      rw [fourSize_quat4_inv]
      exact hU z ν h1 h2⟩) hp (by rw [c2]; linarith only [hx1]) (by rw [c2]; linarith only [hs1])
  rw [← eB, c2] at hg'
  have fit : FitMap (wordsMap N N l ((K + 1) * l) w) :=
    wordsMap_fit hl T.sides fun κ ↦ isTile_closed l (hm κ) (hw κ)
  have mem : ∀ x, onSites (wordsMap N N l ((K + 1) * l) w) x ∈ wordBox N l w :=
    wordsMap_mem_wordBox hl (fun κ ↦ tile_below (hw κ)) fun κ ↦ by
      rw [tile_length (hm κ) (hw κ)]
      exact T.sides κ
  have e144 : 72 * (2 * (l : ℝ)) * s = 144 * l * s := by ring
  rw [e144] at hg'
  have h144 : 0 ≤ 144 * (l : ℝ) * s := by positivity
  have lV : ∀ e, fourSize a b
      (quat4 (pullBack (wordsMap N N l ((K + 1) * l) w) (gaugeTransform4D g U) e) - 1) ≤
        144 * l * s := by
    intro e
    refine pullBack_cases (P := fun h ↦ fourSize a b (quat4 h - 1) ≤ 144 * l * s) ?_ fit mem hg' e
    change fourSize a b (quat4 1 - 1) ≤ 144 * l * s
    rw [map_one, sub_self, hS.zero]
    exact h144
  have h4 := hs (pullBack (wordsMap N N l ((K + 1) * l) w) (gaugeTransform4D g U)) a b
    (144 * l * s) ha hb h144 hs2 lV
  rw [pullBack_gauge fit g U, crossOf_gauge hg] at h4
  exact h4

end Tile

/-! ## Section 4. The second difference over a window -/

section Window

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {l K : ℕ} {m r : Fin 4 → ℕ}

/-- The sites at most two cells from a site on every axis. -/
def Close (l : ℕ) (z y : Site4D N) : Prop := ∀ κ, Within (2 * l) (z κ) (y κ)

/-- **THE SIZES OF FOUR FIELDS NEAR A SITE**: with the weights `a` and `b` of the two differences
    the links within two cells of `z` have sizes of at most `1 + x`, and the plaquettes there are
    within `s` of one. -/
structure SizesNear (l : ℕ) (U : Link4D N → Fin 4 → SU2Group) (z : Site4D N) (a b x s : ℝ) :
    Prop where
  first : 0 < a
  second : 0 < b
  excess : 0 ≤ x
  size : 0 ≤ s
  links : ∀ y ν, Close l z y → Close l z (shiftSite4D y ν) →
    fourSize a b (quat4 (U (y, ν))) ≤ 1 + x
  squares : ∀ y μ ν, μ ≠ ν → Close l z y → Close l z (shiftSite4D y μ) →
    Close l z (shiftSite4D y ν) → Close l z (shiftSite4D (shiftSite4D y μ) ν) →
      fourSize a b (quat4 (loop U y μ ν) - 1) ≤ s
  walks : 8 * (l : ℝ) * x ≤ 1
  small : 72 * (l : ℝ) * s ≤ 1

omit [∀ κ, NeZero (N κ)] in
/-- Four fields of which the first two and the last two are equal have the second difference
    zero. -/
theorem crossOf_eq_zero {G : Type*} (Φ : (Link4D N → G) → ℝ) {U : Link4D N → Fin 4 → G}
    (h1 : fieldOf U 1 = fieldOf U 0) (h2 : fieldOf U 3 = fieldOf U 2) : crossOf Φ U = 0 := by
  change Φ (fieldOf U 0) - Φ (fieldOf U 1) - Φ (fieldOf U 2) + Φ (fieldOf U 3) = 0
  rw [h1, h2]
  ring

/-- The density of the second difference of a function with small second differences near the unit
    field. -/
def fourDensity (l : ℕ) (H₀ H₁ a b s : ℝ) : ℝ :=
  (H₀ + H₁ * (144 * l * s)) * (144 * l * s) ^ 2 / (a * b)

/-- **THE SECOND DIFFERENCE OF A FUNCTION OVER A WINDOW.** Four fields are clean on a box of `K + 1`
    cells on every axis, and the first two and the last two are equal off its inner part; `S` holds
    the first sites of the links on which they are not. For a function with the symmetries of a
    lattice, with the exchange for one link and for a set of links, and with small second
    differences near the unit field, the second difference over the four fields is at most the sum
    over `S` of a density that reads the sizes of the plaquettes within two cells, up to the errors
    of the exchange. -/
theorem abs_crossOf_le {t η η' : ℝ} (h0 : 0 ≤ t) (hη : 0 ≤ η) {D : ℕ} (hl : D + 1 ≤ l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → SU2Group) → ℝ}
    (hΦ : LinkExchange (offOne quatHom) (t + 4 * t) D η Φ)
    (hΦ' : BoxExchange (offOne quatHom) t D ((K + 1) * l) η' Φ)
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    {H₀ H₁ s₀ : ℝ} (hs : SmallFour Φ H₀ H₁ s₀) (hH₀ : 0 ≤ H₀) (hH₁ : 0 ≤ H₁)
    {U : Link4D N → Fin 4 → SU2Group}
    (hU : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf U i))
    (hin : ∀ z ν, U (z, ν) 1 ≠ U (z, ν) 0 ∨ U (z, ν) 3 ≠ U (z, ν) 2 →
      z ∈ innerBox N ((K + 1) * l) (D + 1) ∧ shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1))
    {S : Finset (Site4D N)}
    (hS : ∀ z ν, U (z, ν) 1 ≠ U (z, ν) 0 ∨ U (z, ν) 3 ≠ U (z, ν) 2 → z ∈ S)
    {a b x s : Site4D N → ℝ} (hloc : ∀ z ∈ S, SizesNear l U z (a z) (b z) (x z) (s z))
    (hs0 : ∀ z ∈ S, 144 * (l : ℝ) * s z ≤ s₀) :
    |crossOf Φ U| ≤ 26244 * (l : ℝ) ^ 4 * ∑ z ∈ S, fourDensity l H₀ H₁ (a z) (b z) (s z) +
      320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * (((K : ℝ) + 1) * l) ^ 4 * (4 * η) +
        4 * η' := by
  have hl0 : 0 < l := by omega
  have hm : ∀ κ, 0 < m κ := fun κ ↦ (tileNumbers_pos T κ).1
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → Fin 4 → SU2Group,
      V = fun e ↦ ![U e 0, U e 0, U e 2, U e 2] := ⟨_, rfl⟩
  have v0 : fieldOf V 0 = fieldOf U 0 := by rw [hV]; rfl
  have v1 : fieldOf V 1 = fieldOf U 0 := by rw [hV]; rfl
  have v2 : fieldOf V 2 = fieldOf U 2 := by rw [hV]; rfl
  have v3 : fieldOf V 3 = fieldOf U 2 := by rw [hV]; rfl
  have clean4 : ∀ {W : Link4D N → Fin 4 → SU2Group},
      (∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf W i)) →
        CleanOn (offOne quat4) t (heightBox N ((K + 1) * l)) W := fun h y μ ν hne m1 m2 m3 m4 ↦
    quat4_length_le h0 fun i ↦ h i y μ ν hne m1 m2 m3 m4
  have hVc : ∀ i, CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) (fieldOf V i) := by
    intro i
    fin_cases i
    · change CleanOn _ _ _ (fieldOf V 0)
      rw [v0]
      exact hU 0
    · change CleanOn _ _ _ (fieldOf V 1)
      rw [v1]
      exact hU 0
    · change CleanOn _ _ _ (fieldOf V 2)
      rw [v2]
      exact hU 2
    · change CleanOn _ _ _ (fieldOf V 3)
      rw [v3]
      exact hU 2
  have hne : ∀ z ν, U (z, ν) ≠ V (z, ν) → U (z, ν) 1 ≠ U (z, ν) 0 ∨ U (z, ν) 3 ≠ U (z, ν) 2 := by
    intro z ν h
    by_contra hcon
    push Not at hcon
    refine h (funext fun i ↦ ?_)
    rw [hV]
    fin_cases i
    · rfl
    · exact hcon.1
    · rfl
    · exact hcon.2
  have zeroV : ∀ w, wordsValue (crossOf Φ) V l ((K + 1) * l) w = 0 := by
    intro w
    refine crossOf_eq_zero Φ ?_ ?_
    · rw [fieldOf_pullBack, fieldOf_pullBack, v0, v1]
    · rw [fieldOf_pullBack, fieldOf_pullBack, v2, v3]
  have dens0 : ∀ z ∈ S, 0 ≤ fourDensity l H₀ H₁ (a z) (b z) (s z) := by
    intro z hz
    have h1 := (hloc z hz).size
    have h2 := (hloc z hz).first
    have h3 := (hloc z hz).second
    unfold fourDensity
    positivity
  have key := abs_sub_le_density (isLength_offOne twoSided_quat4) h0
    (by linarith only [hη] : 0 ≤ 4 * η) hl T (linkExchange_crossOf hΦ) (boxExchange_crossOf hΦ')
    (crossOf_gauge hg) (fun v W ↦ crossOf_pullBack (ht v) W)
    (fun σ v W ↦ crossOf_pullBack (hiso σ v) W) (clean4 hVc) (clean4 hU)
    (fun z ν h ↦ hin z ν (hne z ν h)) (fun z ν h ↦ hS z ν (hne z ν h)) dens0 (by
      intro w hw z ν hz _ h
      have hzS := hS z ν (hne z ν h)
      have L := hloc z hzS
      have near : ∀ y, y ∈ wordBox N l w → Close l z y := fun y hy κ ↦
        within_of_wordBox hm hw hz hy κ
      have h1 := cross_tile_le hl0 T hg hs L.first L.second L.excess L.size hw
        (fun y ν' h1 h2 ↦ L.links y ν' (near y h1) (near _ h2))
        (fun y μ ν' hne' h1 h2 h3 h4 ↦ L.squares y μ ν' hne' (near y h1) (near _ h2) (near _ h3)
          (near _ h4)) L.walks L.small (hs0 z hzS)
      rw [zeroV, sub_zero]
      have hab : 0 < a z * b z := mul_pos L.first L.second
      have h2 : |wordsValue (crossOf Φ) U l ((K + 1) * l) w| ≤
          (H₀ + H₁ * (144 * l * s z)) * (144 * l * s z) ^ 2 * Fintype.card (Link4D N) /
            (a z * b z) := by
        rw [le_div_iff₀ hab, mul_comm]
        exact h1
      refine h2.trans (le_of_eq ?_)
      unfold fourDensity
      ring)
  rw [crossOf_eq_zero Φ (v1.trans v0.symm) (v3.trans v2.symm), sub_zero] at key
  exact key

end Window

end

end Aperanton.TheSecondDifferenceOfAFunctionOfFieldsOverAWindowIsTheSumOfALocalDensity4D
