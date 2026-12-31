/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
/-!
# The transport from the corner of a box, and the change of its loops over three fields

Namespace `Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D`.

## What it binds

A field of links on a torus of four dimensions and a box of places that starts at the site `x₀`.
`fromCorner U x₀ a` is the product of the links along the path from `x₀` to the place `a` that runs
along the axes in their order, `cornerLoop U x₀ a i` the loop of the link at `a` along `i` through
the paths to its two ends, `cornerFrame U x₀` the frames that turn every link of the box into its
loop. Three fields are read, with `Mid` and `ends` of
`SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D`.

## What it proves

1. `place_induction`: a statement that holds at the corner and passes over one step along an axis
   whenever all later coordinates vanish holds at every place.
2. `fromCorner_up`, `cornerLoop_up`: ONE MORE LINK, ONE MORE PLAQUETTE. A step along a later axis
   multiplies the loop of a link by one plaquette, carried to the corner by the path.
3. `framedLink_cornerFrame`: in the frames of the corner a link of the box is its loop.
4. `ends_cornerLoop_le`: THE CHANGE OF A LOOP OVER THREE FIELDS is at most `4 K (g + 8 η K u)` in a
   box of the side `K`: `g` bounds the change of the plaquettes, `u` that of the links, and `η` the
   distance of the plaquettes of the third field from the unit.
5. `mid_fromCorner`, `mid_cornerLoop`: the paths and the loops of a triple of fields are triples.

## The proof

By the induction over the places the loop is a product of at most `4 K` plaquettes, each carried by
a path. The change of a carried plaquette is its own change and twice its distance from the unit
times the change of the path, and a path changes by at most `4 K u`.

## The row

The links of a cube change with the gauge. In the frames of the corner their change is the change of
the plaquettes, up to the plaquettes times the links: this is the family of frames against which the
normaliser of the frames of a coarse site is read.

## The constants at the values the hypotheses force

`4 K` and `8 K`, with `K = 3 L` for the cube of a block step of the side `L`. AGAINST THE QUANTITY
IT STANDS BESIDE: the term `32 η K ^ 2 u` is small beside `u` when `η` is below `K^(-2)`.

## The controls

A field with all plaquettes one: every loop is one, and both sides are zero. The forged claim leaves
the links out: a turn at the corner alone moves a loop that differs from the unit, while every
plaquette of a box that is one at the corner stays.

## The field it works towards

The convexity of the potential of one block step over the weight of Wilson in all links and frames,
which the exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`sum_up`; `place_induction`; `links_of_up`; `sum_place_le`; `pt_corner`; `seg_self`; `fromCorner`;
`comb_corner`; `fromCorner_zero`; `comb_of_zeros`; `mix_of_zeros`; `fromCorner_up`; `cornerLoop`;
`cornerLoop_eq_one`; `cornerLoop_up`; `squareHol_eq_inv`; `cornerFrame`; `framedLink_cornerFrame`;
`ends_fromCorner_le`; `mid_fromCorner`; `ends_cornerLoop_le`; `mid_cornerLoop`.

## The domain of the statements

Every torus of four dimensions; statements 1 to 3 for every group; the estimates in SU(2), for boxes
no longer than the torus.
-/

set_option autoImplicit false

namespace Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D



noncomputable section

open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (squareHol squareHol_one)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt rel rel_pt seg seg_succ mix mix_succ comb comb_succ comb_congr)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.LinkFieldsOnABox4D (Pt sites links plaqs up mem_sites mem_links mem_plaqs up_self
  up_of_ne up_comm up_mem_sites)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D

/-! ## 1. The places of a box, one step after the other -/

section Places

theorem sum_up (a : Pt) (κ : Fin 4) : ∑ μ, up a κ μ = ∑ μ, a μ + 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (up a κ) (Finset.mem_univ κ)
  have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ κ)
  have h3 : ∑ μ ∈ Finset.univ.erase κ, up a κ μ = ∑ μ ∈ Finset.univ.erase κ, a μ :=
    Finset.sum_congr rfl fun μ hμ ↦ up_of_ne a (Finset.ne_of_mem_erase hμ)
  rw [up_self] at h1
  omega

/-- **AN INDUCTION OVER THE PLACES OF A BOX.** A statement that holds at the corner and passes over
one step along an axis, whenever all later coordinates vanish, holds at every place. -/
theorem place_induction {Q : Pt → Prop} (zero : Q fun _ ↦ 0)
    (step : ∀ (a : Pt) (κ : Fin 4), (∀ μ, κ < μ → a μ = 0) → Q a → Q (up a κ)) (a : Pt) :
    Q a := by
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ μ, a μ := ⟨_, rfl⟩
  induction n generalizing a with
  | zero =>
    have h2 : a = fun _ ↦ 0 := funext fun μ ↦ by
      have h3 := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)
      omega
    rw [h2]
    exact zero
  | succ n ih =>
    have h2 : (Finset.univ.filter fun μ : Fin 4 ↦ a μ ≠ 0).Nonempty := by
      by_contra h3
      have h4 : ∀ μ, a μ = 0 := fun μ ↦ by
        by_contra h5
        exact h3 ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩⟩
      rw [Finset.sum_eq_zero fun μ _ ↦ h4 μ] at hn
      omega
    obtain ⟨κ, hκ, hmax⟩ := Finset.exists_max_image _ (fun μ : Fin 4 ↦ μ) h2
    have h3 : a κ ≠ 0 := (Finset.mem_filter.mp hκ).2
    have h4 : ∀ μ, κ < μ → a μ = 0 := fun μ hμ ↦ by
      by_contra h5
      exact absurd (hmax μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩)) (not_le.mpr hμ)
    obtain ⟨b, hb⟩ : ∃ b : Pt, b = Function.update a κ (a κ - 1) := ⟨_, rfl⟩
    have h5 : b κ + 1 = a κ := by
      rw [hb, Function.update_self]
      omega
    have h6 : a = up b κ := by
      unfold up
      rw [h5, hb, Function.update_idem, Function.update_eq_self]
    have h7 : ∀ μ, κ < μ → b μ = 0 := fun μ hμ ↦ by
      rw [hb, Function.update_of_ne hμ.ne', h4 μ hμ]
    have h8 : n = ∑ μ, b μ := by
      rw [h6, sum_up] at hn
      omega
    rw [h6]
    exact step b κ h7 (ih b h8)

/-- The place before a step inside a box is the start of a link of the box. -/
theorem links_of_up {k a : Pt} {κ : Fin 4} (h : up a κ ∈ sites k) : a ∈ links k κ := by
  have h1 := mem_sites.mp h
  have h2 := h1 κ
  rw [up_self] at h2
  refine mem_links.mpr ⟨mem_sites.mpr fun μ ↦ ?_, h2⟩
  by_cases h3 : μ = κ
  · rw [h3]
    omega
  · have h4 := h1 μ
    rwa [up_of_ne _ h3] at h4

theorem sum_place_le {k a : Pt} {K : ℕ} (hk : ∀ μ, k μ ≤ K) (ha : a ∈ sites k) :
    ∑ μ, a μ ≤ 4 * K := by
  have h : ∀ μ ∈ (Finset.univ : Finset (Fin 4)), a μ ≤ K := fun μ _ ↦
    (mem_sites.mp ha μ).le.trans (hk μ)
  calc ∑ μ, a μ ≤ ∑ _μ : Fin 4, K := Finset.sum_le_sum h
    _ = 4 * K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem pt_corner {N : Fin 4 → ℕ} (x₀ : Site4D N) : pt x₀ (fun _ ↦ 0) = x₀ := funext fun μ ↦ by
  change x₀ μ + ((0 : ℕ) : ZMod (N μ)) = x₀ μ
  rw [Nat.cast_zero, add_zero]

end Places

/-! ## 2. The transport from the corner and the loop of a link -/

section Path

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {U : Link4D N → G} {x₀ : Site4D N}

theorem seg_self (U : Link4D N → G) (x₀ : Site4D N) (a : Pt) (k : Fin 4) (p : ℕ) :
    seg U x₀ a k p p = 1 := by
  unfold seg
  exact inv_mul_cancel _

/-- **THE TRANSPORT FROM THE CORNER** to the place `a`: the product of the links along the path that
runs along the axes in their order. -/
def fromCorner (U : Link4D N → G) (x₀ : Site4D N) (a : Pt) : G := comb U x₀ (fun _ ↦ 0) a 4

theorem comb_corner (U : Link4D N → G) (x₀ : Site4D N) (k : ℕ) :
    comb U x₀ (fun _ ↦ 0) (fun _ ↦ 0) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comb, ih, one_mul]
    split_ifs
    · exact seg_self _ _ _ _ _
    · rfl

theorem fromCorner_zero (U : Link4D N → G) (x₀ : Site4D N) :
    fromCorner U x₀ (fun _ ↦ 0) = 1 := comb_corner U x₀ 4

/-- The axes along which the end does not move add nothing. -/
theorem comb_of_zeros {a : Pt} {κ : Fin 4} (h : ∀ μ, κ < μ → a μ = 0) (k : ℕ)
    (hk : (κ : ℕ) + 1 ≤ k) :
    comb U x₀ (fun _ ↦ 0) a k = comb U x₀ (fun _ ↦ 0) a ((κ : ℕ) + 1) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have h1 : comb U x₀ (fun _ ↦ 0) a (k + 1) = comb U x₀ (fun _ ↦ 0) a k := by
      by_cases h2 : k < 4
      · have h3 : a ⟨k, h2⟩ = 0 := h ⟨k, h2⟩ (Fin.lt_def.mpr hk)
        have h4 := comb_succ U x₀ (fun _ ↦ 0) a ⟨k, h2⟩
        rw [h3, seg_self, mul_one] at h4
        exact h4
      · have h4 : comb U x₀ (fun _ ↦ 0) a (k + 1) = comb U x₀ (fun _ ↦ 0) a k * 1 := by
          simp only [comb, h2, ↓reduceDIte]
        rw [h4, mul_one]
    rw [h1, ih]

theorem mix_of_zeros {a : Pt} {κ : Fin 4} (h : ∀ μ, κ < μ → a μ = 0) :
    mix ((κ : ℕ) + 1) a (fun _ ↦ 0) = a := funext fun μ ↦ by
  unfold mix
  split_ifs with h1
  · rfl
  · exact (h μ (Fin.lt_def.mpr (by omega))).symm

/-- **ONE MORE LINK OF THE PATH.** If all coordinates after the axis `κ` vanish, the path to the
next place along `κ` is the path to `a` and the link from there. -/
theorem fromCorner_up {a : Pt} {κ : Fin 4} (h : ∀ μ, κ < μ → a μ = 0) :
    fromCorner U x₀ (up a κ) = fromCorner U x₀ a * U (pt x₀ a, κ) := by
  have h1 : ∀ μ, κ < μ → up a κ μ = 0 := fun μ hμ ↦ by rw [up_of_ne _ hμ.ne', h μ hμ]
  have h2 : ∀ μ : Fin 4, (μ : ℕ) < κ → up a κ μ = a μ := fun μ hμ ↦
    up_of_ne _ (Fin.lt_def.mpr hμ).ne
  have h4 : (κ : ℕ) + 1 ≤ 4 := κ.2
  have h5 : mix (κ : ℕ) (up a κ) (fun _ ↦ 0) = mix (κ : ℕ) a (fun _ ↦ 0) := funext fun μ ↦ by
    unfold mix
    split_ifs with h6
    · exact h2 μ h6
    · rfl
  unfold fromCorner
  rw [comb_of_zeros h1 4 h4, comb_of_zeros h 4 h4, comb_succ, comb_succ,
    comb_congr U x₀ (fun _ ↦ 0) κ h2, h5, up_self, seg_succ, ← mix_succ, mix_of_zeros h, mul_assoc]

/-- **THE LOOP OF A LINK** through the paths from the corner to its two ends. -/
def cornerLoop (U : Link4D N → G) (x₀ : Site4D N) (a : Pt) (i : Fin 4) : G :=
  fromCorner U x₀ a * U (pt x₀ a, i) * (fromCorner U x₀ (up a i))⁻¹

theorem cornerLoop_eq_one {a : Pt} {i : Fin 4} (h : ∀ μ, i < μ → a μ = 0) :
    cornerLoop U x₀ a i = 1 := by
  unfold cornerLoop
  rw [fromCorner_up h]
  exact mul_inv_cancel _

/-- **ONE MORE PLAQUETTE OF THE LOOP.** Moving the link one step along a later axis multiplies its
loop by one plaquette, carried to the corner by the path. -/
theorem cornerLoop_up {a : Pt} {κ i : Fin 4} (h : ∀ μ, κ < μ → a μ = 0) (hi : i < κ) :
    cornerLoop U x₀ (up a κ) i = fromCorner U x₀ a * squareHol U (pt x₀ a) κ i 1 *
      (fromCorner U x₀ a)⁻¹ * cornerLoop U x₀ a i := by
  have h1 : up (up a κ) i = up (up a i) κ := up_comm _ _ _
  have h2 : ∀ μ, κ < μ → up a i μ = 0 := fun μ hμ ↦ by
    rw [up_of_ne _ (hi.trans hμ).ne', h μ hμ]
  have h3 : shiftSite4D (pt x₀ a) κ = pt x₀ (up a κ) := shift_pt _ _ _
  have h4 : shiftSite4D (pt x₀ a) i = pt x₀ (up a i) := shift_pt _ _ _
  unfold cornerLoop
  rw [h1, fromCorner_up h, fromCorner_up h2, squareHol_one, h3, h4]
  group

/-- The plaquette with its axes in the other order is the inverse. -/
theorem squareHol_eq_inv (U : Link4D N → G) (x : Site4D N) {κ i : Fin 4} (h : i < κ) :
    squareHol U x κ i 1 = (plaquetteHolonomy4D U (x, ⟨(i, κ), h⟩))⁻¹ := by
  rw [squareHol_one]
  change _ = (U (x, i) * U (shiftSite4D x i, κ) * (U (shiftSite4D x κ, i))⁻¹ * (U (x, κ))⁻¹)⁻¹
  group

/-- **THE FRAMES OF THE CORNER**: at a place of the box the inverse of the transport from the
corner. -/
def cornerFrame (U : Link4D N → G) (x₀ x : Site4D N) : G := (fromCorner U x₀ (rel x₀ x))⁻¹

/-- In these frames a link of the box is its loop. -/
theorem framedLink_cornerFrame (U : Link4D N → G) (x₀ : Site4D N) {k : Pt}
    (hN : ∀ μ, k μ ≤ N μ) {a : Pt} {i : Fin 4} (ha : a ∈ links k i) :
    framedLink U (cornerFrame U x₀) (pt x₀ a, i) = cornerLoop U x₀ a i := by
  have h1 : ∀ {b : Pt}, b ∈ sites k → rel x₀ (pt x₀ b) = b := fun hb ↦
    rel_pt x₀ fun μ ↦ (mem_sites.mp hb μ).trans_le (hN μ)
  have h2 : shiftSite4D (pt x₀ a) i = pt x₀ (up a i) := shift_pt _ _ _
  change ((fromCorner U x₀ (rel x₀ (pt x₀ a)))⁻¹)⁻¹ * U (pt x₀ a, i) *
    (fromCorner U x₀ (rel x₀ (shiftSite4D (pt x₀ a) i)))⁻¹ = _
  rw [h2, h1 (mem_links.mp ha).1, h1 (up_mem_sites ha), inv_inv]
  rfl

end Path

/-! ## 3. Three fields -/

section Three

variable {N : Fin 4 → ℕ} {U : Fin 3 → Link4D N → SU2Group} {x₀ : Site4D N} {k : Pt} {K : ℕ}
  {u g η c : ℝ}

theorem ends_fromCorner_le (hu : ∀ μ, ∀ a ∈ links k μ, ends (fun s ↦ U s (pt x₀ a, μ)) ≤ u) :
    ∀ a, a ∈ sites k → ends (fun s ↦ fromCorner (U s) x₀ a) ≤ ((∑ μ, a μ : ℕ) : ℝ) * u := by
  intro a
  induction a using place_induction with
  | zero =>
    intro _
    simp only [fromCorner_zero, ends_const, Finset.sum_const_zero, Nat.cast_zero, zero_mul,
      le_refl]
  | step a κ hz ih =>
    intro ha
    have h1 := links_of_up ha
    simp only [fromCorner_up hz]
    rw [sum_up, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (ends_mul_le _ _).trans (add_le_add (ih (mem_links.mp h1).1) (hu κ a h1))

theorem mid_fromCorner (hc : ∀ μ, ∀ a ∈ links k μ, Mid (fun s ↦ U s (pt x₀ a, μ)) c) :
    ∀ a, a ∈ sites k → Mid (fun s ↦ fromCorner (U s) x₀ a) (((∑ μ, a μ : ℕ) : ℝ) * c) := by
  intro a
  induction a using place_induction with
  | zero =>
    intro _
    simp only [fromCorner_zero, Finset.sum_const_zero, Nat.cast_zero, zero_mul]
    exact mid_const 1
  | step a κ hz ih =>
    intro ha
    have h1 := links_of_up ha
    simp only [fromCorner_up hz]
    rw [sum_up, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact mid_mul (ih (mem_links.mp h1).1) (hc κ a h1)

/-- **THE CHANGE OF THE LOOP OF A LINK OVER THREE FIELDS.** If the links of the box change by at
most `u` and the plaquettes by at most `g`, and the plaquettes of the third field are within `η` of
the unit, then every loop changes by at most `4 K (g + 8 η K u)`: the links enter only with the size
of the plaquettes in front. -/
theorem ends_cornerLoop_le (hk : ∀ μ, k μ ≤ K) (u0 : 0 ≤ u) (g0 : 0 ≤ g) (η0 : 0 ≤ η)
    (hu : ∀ μ, ∀ a ∈ links k μ, ends (fun s ↦ U s (pt x₀ a, μ)) ≤ u)
    (hg : ∀ κ i, i < κ → ∀ a ∈ plaqs k κ i,
      ends (fun s ↦ squareHol (U s) (pt x₀ a) κ i 1) ≤ g)
    (hη : ∀ κ i, i < κ → ∀ a ∈ plaqs k κ i, ‖quat (squareHol (U 2) (pt x₀ a) κ i 1) - 1‖ ≤ η)
    {i : Fin 4} {a : Pt} (ha : a ∈ links k i) :
    ends (fun s ↦ cornerLoop (U s) x₀ a i) ≤ 4 * K * (g + 8 * η * K * u) := by
  have B0 : 0 ≤ g + 8 * η * K * u := by positivity
  have key : ∀ a, a ∈ links k i →
      ends (fun s ↦ cornerLoop (U s) x₀ a i) ≤ ((∑ μ, a μ : ℕ) : ℝ) * (g + 8 * η * K * u) := by
    intro a
    induction a using place_induction with
    | zero =>
      intro _
      have h0 : ∀ s, cornerLoop (U s) x₀ (fun _ ↦ 0) i = 1 := fun _ ↦
        cornerLoop_eq_one fun _ _ ↦ rfl
      simp only [h0, ends_const, Finset.sum_const_zero, Nat.cast_zero, zero_mul, le_refl]
    | step a κ hz ih =>
      intro ha
      have h1 := links_of_up (mem_links.mp ha).1
      by_cases hi : i < κ
      · have h2 : a ∈ links k i := by
          have h3 := (mem_links.mp ha).2
          rw [up_of_ne _ hi.ne] at h3
          exact mem_links.mpr ⟨(mem_links.mp h1).1, h3⟩
        have h3 : a ∈ plaqs k κ i :=
          mem_plaqs.mpr ⟨(mem_links.mp h1).1, (mem_links.mp h1).2, (mem_links.mp h2).2⟩
        have h4 : ends (fun s ↦ cornerLoop (U s) x₀ (up a κ) i) ≤
            ends (fun s ↦ fromCorner (U s) x₀ a * squareHol (U s) (pt x₀ a) κ i 1 *
              (fromCorner (U s) x₀ a)⁻¹) + ends fun s ↦ cornerLoop (U s) x₀ a i := by
          simp only [cornerLoop_up hz hi]
          exact ends_mul_le _ _
        have h5 := ends_conj_le (fun s ↦ fromCorner (U s) x₀ a) fun s ↦
          squareHol (U s) (pt x₀ a) κ i 1
        have h6 : ends (fun s ↦ fromCorner (U s) x₀ a) ≤ 4 * K * u := by
          refine (ends_fromCorner_le hu a (mem_links.mp h1).1).trans
            (mul_le_mul_of_nonneg_right ?_ u0)
          exact_mod_cast sum_place_le hk (mem_links.mp h1).1
        have h7 : 2 * ‖quat (squareHol (U 2) (pt x₀ a) κ i 1) - 1‖ *
            ends (fun s ↦ fromCorner (U s) x₀ a) ≤ 2 * η * (4 * K * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hη κ i hi a h3) two_pos.le) h6 (ends_nonneg _)
            (by positivity)
        have h8 := hg κ i hi a h3
        have h9 := ih h2
        rw [sum_up, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      · have h2 : ∀ μ, i < μ → up a κ μ = 0 := fun μ hμ ↦ by
          have h3 : κ < μ := lt_of_le_of_lt (not_lt.mp hi) hμ
          rw [up_of_ne _ h3.ne', hz μ h3]
        have h0 : ∀ s, cornerLoop (U s) x₀ (up a κ) i = 1 := fun _ ↦ cornerLoop_eq_one h2
        simp only [h0, ends_const]
        positivity
  refine (key a ha).trans (mul_le_mul_of_nonneg_right ?_ B0)
  exact_mod_cast sum_place_le hk (mem_links.mp ha).1

/-- The loops of a triple of fields are triples. -/
theorem mid_cornerLoop (hk : ∀ μ, k μ ≤ K) (c0 : 0 ≤ c)
    (hc : ∀ μ, ∀ a ∈ links k μ, Mid (fun s ↦ U s (pt x₀ a, μ)) c) {i : Fin 4} {a : Pt}
    (ha : a ∈ links k i) : Mid (fun s ↦ cornerLoop (U s) x₀ a i) (8 * K * c) := by
  have h1 := mid_fromCorner hc a (mem_links.mp ha).1
  have h2 := mid_fromCorner hc (up a i) (up_mem_sites ha)
  have h3 : ((∑ μ, up a i μ : ℕ) : ℝ) ≤ 4 * K := by
    exact_mod_cast sum_place_le hk (up_mem_sites ha)
  have h4 := mul_le_mul_of_nonneg_right h3 c0
  refine mid_mono (mid_mul (mid_mul h1 (hc i a ha)) (mid_inv h2)) ?_
  rw [sum_up, Nat.cast_add, Nat.cast_one] at h4 ⊢
  linarith

end Three

end

end Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D
