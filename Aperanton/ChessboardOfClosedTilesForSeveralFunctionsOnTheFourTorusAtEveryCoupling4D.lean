/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiFunctionSlabChessboardJointBound4D
import Aperanton.WilsonLatticeGroup4D
import Aperanton.LatticeSchwingerO4

/-!
# The chessboard of closed tiles for several functions on the four torus, at every coupling

Namespace
`Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's expectation `ymExpect4D` on the torus `Link4D N`, the site reflection
`reflLinkConfigAxis` and its positivity on every axis
(`ymExpect4D_site_reflection_positive_axis`), the shifts `shiftConfig`, and the estimate of an
arrangement along one ring, `arrangement_le_one_of_reflection_positive` (root 855).

## What it proves

1. `tile_arrangement_le_one`, `tile_arrangement_le_prod`: THE CHESSBOARD ON A TORUS OF TILES. For
   any finite set of axes of even lengths and a function `Z ≥ 0` of the arrangements of kinds on
   the tiles with the mirror inequality `Z τ ^ 2 ≤ Z (keepTile ..) * Z (otherTile ..)` at every
   cut of every axis: if the constant arrangement of the kind `a` is at most `w a` to the power
   of the number of the tiles, every arrangement is at most the product of the weights of its
   kinds. No invariance under a shift by a tile is asked.
2. `mirror_inequality`: the mirror inequality of a product of functions, one at each tile, from a
   Schwarz inequality of a map that carries the function at a tile to the function at the mirror
   image of the tile.
3. `ymExpect4D_axis_refl_schwarz`, `ymExpect4D_cut_schwarz`: the Schwarz inequality of the site
   reflection of any axis, and at any hyperplane `x μ = h`, for two functions that do not read
   the half behind the cut.
4. `tileSite`, `tilePull`: the map of the closed base tile `[0, L]⁴` onto the tile `t`, mirrored
   on the axes where the coordinate of `t` is odd, and the configuration read from the tile.
   `tilePull_reflAtConf`: the reflection at a face of the tiles moves the configuration read from
   a tile to the one read from its mirror image. `tilePull_agree`: the closed tiles of the half
   from a cut read no link behind the cut. `tilePull_zero`: at the tile `0` it is the
   configuration.
5. `ymExpect4D_closed_tile_chessboard`: THE CHESSBOARD OF CLOSED TILES. Every side of the torus is
   an even number `m μ` of tiles of the side `L`; `K` is the number of the tiles. For every
   compact group, every continuous class function `s` with `s u⁻¹ = s u`, every real coupling, and
   one continuous function `g t ≥ 0` for each tile that reads only the links of the closed base
   tile (the links of its faces included):

       ymExpect4D (∏ t, g t (tilePull L t U))
         ≤ ∏ t, ymExpect4D (∏ t', g t (tilePull L t' U)) ^ (1 / K).

   `ymExpect4D_tile_arrangement_le_prod` is the form with weights,
   `ymExpect4D_closed_tile_chessboard_finset` the form for a set of tiles, and
   `ymExpect4D_closed_tile_le_rpow` the form for one tile:
   `ymExpect4D g ≤ ymExpect4D (∏ t, g (tilePull L t U)) ^ (1 / K)`.

## The row

Root 855 holds the estimate for several functions along ONE axis, for slab functions covariant
under the shift by one slab. `seamRP_chessboard_4d_even_le` (root 605) holds the four axes for a
functional invariant under every shift by one tile. The copies of a function of a closed tile
are mirror images at neighbouring tiles, so the product over the tiles has no invariance under
the shift by one tile. Here the four axes are taken in turn with the kinds of one axis the
positions on that axis, and no shift is used.

## The constants

No constant enters: the exponent is one over the number of the tiles. For constant functions
`g t = c t` both sides are the product of the `c t`.

## The controls

With the exponent `2 / K` in the place of `1 / K` the form for one tile fails at the constant
function `1 / 2`: it would read `1 / 2 ≤ 1 / 4`. With an odd number of tiles on an axis the
mirror images of two neighbouring layers have the same parity and `val_mirror_odd` fails.

## The field it works towards

The first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626), the exponential moment of the
centred annulus mean of the cell field on the spanning event; it is the premise `h2A` of root
1594, the end theorem. At `g = exp (a H)` the form for one tile bounds the exponential moment of
a function of one box by that of the sum of its mirrored copies on the torus, at every real `a`.

## The proofs

The induction over the axes by `arrangement_le_one_of_reflection_positive`; the Schwarz inequality
by the discriminant of a quadratic; the reflection at a hyperplane as the reflection at `0`
between two shifts; the parity of the mirror image of a layer on a ring of even length.
-/

open Function Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeGroup4D
open Aperanton.Peristrophe Aperanton.MultiFunctionSlabChessboardJointBound4D

namespace Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D

noncomputable section

/-! ## Section 1. Arrangements on a torus of tiles and their mirror images -/

section Tiles

variable {ι : Type*} [DecidableEq ι] {m : ι → ℕ}

/-- The mirror image of the tile `t` at the cut `c` of the axis `μ`. -/
def mirrorTile (μ : ι) (c : ZMod (m μ)) (t : ∀ ν, ZMod (m ν)) : ∀ ν, ZMod (m ν) :=
  update t μ (2 * c - 1 - t μ)

theorem mirrorTile_same (μ : ι) (c : ZMod (m μ)) (t : ∀ ν, ZMod (m ν)) :
    mirrorTile μ c t μ = 2 * c - 1 - t μ :=
  update_self ..

theorem mirrorTile_of_ne {μ ν : ι} (h : ν ≠ μ) (c : ZMod (m μ)) (t : ∀ ν, ZMod (m ν)) :
    mirrorTile μ c t ν = t ν :=
  update_of_ne h ..

theorem mirrorTile_involutive (μ : ι) (c : ZMod (m μ)) : Involutive (mirrorTile μ c) := by
  intro t
  have h : 2 * c - 1 - (2 * c - 1 - t μ) = t μ := by ring
  unfold mirrorTile
  rw [update_self, update_idem, h, update_eq_self]

/-- The mirror at a cut exchanges the `n μ` layers from the cut with the `n μ` layers before
    it. -/
theorem mirrorTile_half {n : ι → ℕ} {μ : ι} [NeZero (m μ)] (hm : m μ = 2 * n μ)
    (c : ZMod (m μ)) (t : ∀ ν, ZMod (m ν)) :
    (mirrorTile μ c t μ - c).val < n μ ↔ ¬ (t μ - c).val < n μ := by
  have h : mirrorTile μ c t μ - c = -(t μ - c) - 1 := by
    rw [mirrorTile_same]
    ring
  rw [h, neg_sub_one_val]
  have := ZMod.val_lt (t μ - c)
  omega

/-- The arrangement `τ` of kinds on the tiles, mirrored at the cut `c` of the axis `μ`: it is
    `τ` on the `n μ` layers from `c`, and their mirror image on the other layers. -/
def keepTile (n : ι → ℕ) (μ : ι) (c : ZMod (m μ)) {A : Type*} (τ : (∀ ν, ZMod (m ν)) → A) :
    (∀ ν, ZMod (m ν)) → A :=
  fun t ↦ if (t μ - c).val < n μ then τ t else τ (mirrorTile μ c t)

/-- The arrangement `τ` mirrored at the cut `c` of the axis `μ` the other way. -/
def otherTile (n : ι → ℕ) (μ : ι) (c : ZMod (m μ)) {A : Type*} (τ : (∀ ν, ZMod (m ν)) → A) :
    (∀ ν, ZMod (m ν)) → A :=
  fun t ↦ if (t μ - c).val < n μ then τ (mirrorTile μ c t) else τ t

theorem keepTile_axis (n : ι → ℕ) (μ : ι) (c : ZMod (m μ)) {A : Type*}
    (τ : (∀ ν, ZMod (m ν)) → A) (g : ZMod (m μ) → ZMod (m μ)) :
    keepTile n μ c (fun t ↦ τ (update t μ (g (t μ)))) =
      fun t ↦ τ (update t μ (keepRefl (n μ) c g (t μ))) := by
  funext t
  simp only [keepTile, keepRefl]
  split_ifs with h
  · rfl
  · rw [mirrorTile_same, mirrorTile, update_idem]

theorem otherTile_axis (n : ι → ℕ) (μ : ι) (c : ZMod (m μ)) {A : Type*}
    (τ : (∀ ν, ZMod (m ν)) → A) (g : ZMod (m μ) → ZMod (m μ)) :
    otherTile n μ c (fun t ↦ τ (update t μ (g (t μ)))) =
      fun t ↦ τ (update t μ (otherRefl (n μ) c g (t μ))) := by
  funext t
  simp only [otherTile, otherRefl]
  split_ifs with h
  · rw [mirrorTile_same, mirrorTile, update_idem]
  · rfl

/-- **THE CHESSBOARD ON A TORUS OF TILES, NORMALISED.** A function of the arrangements that is
    not negative, has the mirror inequality at every cut of every axis, and is at most `1` at
    every constant arrangement, is at most `1` at every arrangement. -/
theorem tile_arrangement_le_one [Finite ι] {n : ι → ℕ} [∀ μ, NeZero (m μ)]
    (hm : ∀ μ, m μ = 2 * n μ) {A : Type*} (Z : ((∀ ν, ZMod (m ν)) → A) → ℝ)
    (hZ0 : ∀ τ, 0 ≤ Z τ)
    (hRP : ∀ (μ : ι) (c : ZMod (m μ)) (τ : (∀ ν, ZMod (m ν)) → A),
      Z τ ^ 2 ≤ Z (keepTile n μ c τ) * Z (otherTile n μ c τ))
    (hconst : ∀ a : A, Z (fun _ ↦ a) ≤ 1) (τ : (∀ ν, ZMod (m ν)) → A) : Z τ ≤ 1 := by
  have := Fintype.ofFinite ι
  have key : ∀ (S : Finset ι) (τ : (∀ ν, ZMod (m ν)) → A),
      (∀ t t' : ∀ ν, ZMod (m ν), (∀ ν ∈ S, t ν = t' ν) → τ t = τ t') → Z τ ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro τ hτ
      have hc : τ = fun _ ↦ τ fun _ ↦ 0 :=
        funext fun t ↦ hτ t _ fun ν hν ↦ absurd hν (Finset.notMem_empty ν)
      rw [hc]
      exact hconst _
    | insert μ S hμ ih =>
      intro τ hτ
      have hrp : ∀ (c : ZMod (m μ)) (g : ZMod (m μ) → ZMod (m μ)),
          Z (fun t ↦ τ (update t μ (g (t μ)))) ^ 2 ≤
            Z (fun t ↦ τ (update t μ (keepRefl (n μ) c g (t μ)))) *
              Z (fun t ↦ τ (update t μ (otherRefl (n μ) c g (t μ)))) := by
        intro c g
        have h := hRP μ c fun t ↦ τ (update t μ (g (t μ)))
        rwa [keepTile_axis, otherTile_axis] at h
      have hcst : ∀ a : ZMod (m μ), Z (fun t ↦ τ (update t μ a)) ≤ 1 := fun a ↦
        ih _ fun t t' htt' ↦ hτ _ _ fun ν hν ↦ by
          by_cases h : ν = μ
          · subst h
            rw [update_self, update_self]
          · rw [update_of_ne h, update_of_ne h]
            exact htt' ν (Finset.mem_of_mem_insert_of_ne hν h)
      have h : Z (fun t ↦ τ (update t μ (id (t μ)))) ≤ 1 :=
        arrangement_le_one_of_reflection_positive (hm μ)
          (fun g : ZMod (m μ) → ZMod (m μ) ↦ Z fun t ↦ τ (update t μ (g (t μ))))
          (fun _ ↦ hZ0 _) hrp hcst id
      have hid : (fun t : ∀ ν, ZMod (m ν) ↦ τ (update t μ (id (t μ)))) = τ :=
        funext fun t ↦ by rw [id, update_eq_self]
      rwa [hid] at h
  exact key Finset.univ τ fun t t' h ↦
    congrArg τ (funext fun ν ↦ h ν (Finset.mem_univ ν))

/-- **THE CHESSBOARD ON A TORUS OF TILES, WITH WEIGHTS.** With the constant arrangement of each
    kind `a` at most `w a` to the power of the number of the tiles, `w a > 0`: every arrangement
    is at most the product of the weights of its kinds. -/
theorem tile_arrangement_le_prod [Fintype ι] {n : ι → ℕ} [∀ μ, NeZero (m μ)]
    (hm : ∀ μ, m μ = 2 * n μ) {A : Type*} (Z : ((∀ ν, ZMod (m ν)) → A) → ℝ)
    (hZ0 : ∀ τ, 0 ≤ Z τ)
    (hRP : ∀ (μ : ι) (c : ZMod (m μ)) (τ : (∀ ν, ZMod (m ν)) → A),
      Z τ ^ 2 ≤ Z (keepTile n μ c τ) * Z (otherTile n μ c τ))
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a : A, Z (fun _ ↦ a) ≤ w a ^ Fintype.card (∀ ν, ZMod (m ν)))
    (τ : (∀ ν, ZMod (m ν)) → A) : Z τ ≤ ∏ t, w (τ t) := by
  have hP : ∀ σ : (∀ ν, ZMod (m ν)) → A, 0 < ∏ t, w (σ t) := fun σ ↦
    Finset.prod_pos fun t _ ↦ hw _
  have hsplit : ∀ (μ : ι) (c : ZMod (m μ)) (σ : (∀ ν, ZMod (m ν)) → A),
      (∏ t, w (keepTile n μ c σ t)) * (∏ t, w (otherTile n μ c σ t)) =
        (∏ t, w (σ t)) ^ 2 := by
    intro μ c σ
    have hmir : ∏ t, w (σ (mirrorTile μ c t)) = ∏ t, w (σ t) :=
      Equiv.prod_comp (mirrorTile_involutive μ c).toPerm fun t ↦ w (σ t)
    calc (∏ t, w (keepTile n μ c σ t)) * (∏ t, w (otherTile n μ c σ t))
        = ∏ t, (w (σ t) * w (σ (mirrorTile μ c t))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          unfold keepTile otherTile
          by_cases h : (t μ - c).val < n μ
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, mul_comm]
      _ = (∏ t, w (σ t)) * ∏ t, w (σ (mirrorTile μ c t)) := Finset.prod_mul_distrib
      _ = (∏ t, w (σ t)) ^ 2 := by rw [hmir, pow_two]
  have hnorm : Z τ / ∏ t, w (τ t) ≤ 1 :=
    tile_arrangement_le_one hm (fun σ ↦ Z σ / ∏ t, w (σ t))
      (fun σ ↦ div_nonneg (hZ0 σ) (hP σ).le)
      (fun μ c σ ↦ by
        rw [div_pow, div_mul_div_comm, hsplit μ c σ]
        exact div_le_div_of_nonneg_right (hRP μ c σ) (sq_nonneg _))
      (fun a ↦ by
        change Z (fun _ ↦ a) / ∏ _t : (∀ ν, ZMod (m ν)), w a ≤ 1
        rw [Finset.prod_const, Finset.card_univ]
        exact (div_le_one (pow_pos (hw a) _)).mpr (hconst a)) τ
  exact (div_le_one (hP τ)).mp hnorm

end Tiles

/-! ## Section 2. The mirror inequality of a product from a Schwarz inequality -/

section Mirror

variable {T : Type*} [Fintype T] {r : T → T} {h : T → Prop} [DecidablePred h]

/-- A product split into one half and its mirror image. -/
theorem prod_mirror_split (hr : Involutive r) (hh : ∀ t, h (r t) ↔ ¬ h t) (φ : T → ℝ) :
    ∏ t, φ t = (∏ t ∈ Finset.univ.filter h, φ (r t)) * ∏ t ∈ Finset.univ.filter h, φ t := by
  have hmir : ∏ t ∈ Finset.univ.filter (fun t ↦ ¬ h t), φ t =
      ∏ t ∈ Finset.univ.filter h, φ (r t) := by
    refine Finset.prod_nbij' r r (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t _ ↦ hr t)
      (fun t _ ↦ hr t) fun t _ ↦ by rw [hr t]
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hh t).mpr (Finset.mem_filter.mp ht).2⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h' ↦ (hh t).mp h' (Finset.mem_filter.mp ht).2⟩
  rw [← hmir, mul_comm]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ h φ).symm

/-- **THE MIRROR INEQUALITY OF A PRODUCT.** `θ` moves the function at `t` to the function at the
    mirror image `r t`, and the functional `E` has the Schwarz inequality of `θ` on a class `H`
    of functions that holds the functions of one half and their products. Then the product of
    the functions of an arrangement has the mirror inequality. -/
theorem mirror_inequality {Ω : Type*} (E : (Ω → ℝ) → ℝ) (θ : Ω → Ω) (H : (Ω → ℝ) → Prop)
    (hr : Involutive r) (hh : ∀ t, h (r t) ↔ ¬ h t)
    (hprod : ∀ φ : T → Ω → ℝ, (∀ t, h t → H (φ t)) →
      H fun U ↦ ∏ t ∈ Finset.univ.filter h, φ t U)
    (hS : ∀ F K : Ω → ℝ, H F → H K → E (fun U ↦ F (θ U) * K U) ^ 2 ≤
      E (fun U ↦ F (θ U) * F U) * E (fun U ↦ K (θ U) * K U))
    {A : Type*} (f : A → T → Ω → ℝ) (hf : ∀ a t, h t → H (f a t))
    (hθ : ∀ a t U, f a t (θ U) = f a (r t) U) (τ : T → A) :
    E (fun U ↦ ∏ t, f (τ t) t U) ^ 2 ≤
      E (fun U ↦ ∏ t, f (if h t then τ t else τ (r t)) t U) *
        E (fun U ↦ ∏ t, f (if h t then τ (r t) else τ t) t U) := by
  have key := hS (fun U ↦ ∏ t ∈ Finset.univ.filter h, f (τ (r t)) t U)
    (fun U ↦ ∏ t ∈ Finset.univ.filter h, f (τ t) t U)
    (hprod (fun t ↦ f (τ (r t)) t) fun t ht ↦ hf _ t ht)
    (hprod (fun t ↦ f (τ t) t) fun t ht ↦ hf _ t ht)
  have e1 : (fun U ↦ ∏ t, f (τ t) t U) = fun U ↦
      (∏ t ∈ Finset.univ.filter h, f (τ (r t)) t (θ U)) *
        ∏ t ∈ Finset.univ.filter h, f (τ t) t U := by
    funext U
    rw [prod_mirror_split hr hh fun t ↦ f (τ t) t U]
    congr 1
    exact Finset.prod_congr rfl fun t _ ↦ (hθ _ t U).symm
  have e2 : (fun U ↦ ∏ t, f (if h t then τ (r t) else τ t) t U) = fun U ↦
      (∏ t ∈ Finset.univ.filter h, f (τ (r t)) t (θ U)) *
        ∏ t ∈ Finset.univ.filter h, f (τ (r t)) t U := by
    funext U
    rw [prod_mirror_split hr hh fun t ↦ f (if h t then τ (r t) else τ t) t U]
    congr 1
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [ite_eq_right fun h' ↦ (hh t).mp h' (Finset.mem_filter.mp ht).2, hθ]
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp ht).2]
  have e3 : (fun U ↦ ∏ t, f (if h t then τ t else τ (r t)) t U) = fun U ↦
      (∏ t ∈ Finset.univ.filter h, f (τ t) t (θ U)) *
        ∏ t ∈ Finset.univ.filter h, f (τ t) t U := by
    funext U
    rw [prod_mirror_split hr hh fun t ↦ f (if h t then τ t else τ (r t)) t U]
    congr 1
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [ite_eq_right fun h' ↦ (hh t).mp h' (Finset.mem_filter.mp ht).2, hr t, hθ]
    · refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [ite_eq_left (Finset.mem_filter.mp ht).2]
  rw [e1, e2, e3]
  exact key.trans (le_of_eq (mul_comm _ _))

end Mirror

/-! ## Section 3. The reflection of the configurations at a hyperplane -/

section CutSite

variable {N : Fin 4 → ℕ}

/-- The site with the coordinate `h` on the axis `μ` and `0` on the others. -/
def axisSite (μ : Fin 4) (h : ZMod (N μ)) : Site4D N :=
  Pi.single μ h

theorem update_sub_axisSite (μ : Fin 4) (x : Site4D N) (h a : ZMod (N μ)) :
    update x μ a - axisSite μ h = update (x - axisSite μ h) μ (a - h) := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    rw [Pi.sub_apply, update_self, update_self, axisSite, Pi.single_eq_same]
  · rw [Pi.sub_apply, update_of_ne hκ, update_of_ne hκ, Pi.sub_apply]

theorem sub_axisSite_apply (μ : Fin 4) (x : Site4D N) (h : ZMod (N μ)) :
    (x - axisSite μ h) μ = x μ - h := by
  rw [Pi.sub_apply, axisSite, Pi.single_eq_same]

/-- The links strictly behind the hyperplanes `x μ = h` and `x μ = h + n`: the half of the torus
    that a function of the half from the cut `h` does not read. -/
def isNegHalfLinkAt (μ : Fin 4) (n : ℕ) (h : ZMod (N μ)) (e : Link4D N) : Prop :=
  if e.2 = μ then n ≤ (e.1 μ - h).val else n < (e.1 μ - h).val

end CutSite

section Shift

variable {G : Type*} [MeasurableSpace G] {N : Fin 4 → ℕ}

theorem shiftConfig_eq_sub (v : Site4D N) (U : Link4D N → G) (x : Site4D N) (ν : Fin 4) :
    shiftConfig v U (x, ν) = U (x - v, ν) := by
  have h := shiftConfig_apply v U (x - v) ν
  rwa [sub_add_cancel] at h

theorem continuous_shiftConfig_sub [TopologicalSpace G] (v : Site4D N) :
    Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have h : (fun U : Link4D N → G ↦ shiftConfig (G := G) v U e) = fun U ↦ U (e.1 - v, e.2) :=
    funext fun U ↦ shiftConfig_eq_sub v U e.1 e.2
  rw [h]
  exact continuous_apply _

end Shift

section Cut

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The reflection of a configuration at the hyperplane `x μ = h`. -/
def reflAtConf (μ : Fin 4) (h : ZMod (N μ)) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if e.2 = μ then (U (update e.1 μ (2 * h - e.1 μ - 1), μ))⁻¹
    else U (update e.1 μ (2 * h - e.1 μ), e.2)

theorem reflAtConf_same (μ : Fin 4) (h : ZMod (N μ)) (U : Link4D N → G) (x : Site4D N) :
    reflAtConf μ h U (x, μ) = (U (update x μ (2 * h - x μ - 1), μ))⁻¹ :=
  ite_eq_left rfl

theorem reflAtConf_of_ne {μ ν : Fin 4} (hν : ν ≠ μ) (h : ZMod (N μ)) (U : Link4D N → G)
    (x : Site4D N) : reflAtConf μ h U (x, ν) = U (update x μ (2 * h - x μ), ν) :=
  ite_eq_right hν

/-- The reflection at the hyperplane `x μ = h` is the reflection at `x μ = 0` between two
    shifts. -/
theorem reflAtConf_shiftConfig [MeasurableSpace G] (μ : Fin 4) (h : ZMod (N μ))
    (U : Link4D N → G) :
    reflAtConf μ h (shiftConfig (axisSite μ h) U) =
      shiftConfig (axisSite μ h) (reflLinkConfigAxis μ U) := by
  funext ⟨x, ν⟩
  rw [shiftConfig_eq_sub, reflLinkConfigAxis_apply]
  by_cases hν : ν = μ
  · subst hν
    have e : 2 * h - x ν - 1 - h = -(x ν - h) - 1 := by ring
    rw [ite_eq_left rfl, reflAtConf_same, shiftConfig_eq_sub, update_sub_axisSite,
      sub_axisSite_apply, e]
  · have e : 2 * h - x μ - h = -(x μ - h) := by ring
    rw [ite_eq_right hν, reflAtConf_of_ne hν, shiftConfig_eq_sub, update_sub_axisSite, e,
      reflSiteAxis, sub_axisSite_apply]

end Cut

section Schwarz

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE SCHWARZ INEQUALITY OF THE SITE REFLECTION OF ANY AXIS, FOR TWO FUNCTIONS** that do not
    read the negative half of the axis. -/
theorem ymExpect4D_axis_refl_schwarz (μ : Fin 4) {n : ℕ} (hNμ : N μ = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F K : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hK : Continuous K)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ n e → U e = V e) → F U = F V)
    (hK_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ n e → U e = V e) → K U = K V) :
    (ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * K U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * F U) *
        ymExpect4D G s β N (fun U ↦ K (reflLinkConfigAxis μ U) * K U) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ,
      x = ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * K U) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      a = ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * F U) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ,
      b = ymExpect4D G s β N (fun U ↦ K (reflLinkConfigAxis μ U) * K U) := ⟨_, rfl⟩
  have hsymm : ymExpect4D G s β N (fun U ↦ K (reflLinkConfigAxis μ U) * F U) = x := by
    rw [hx, ymExpect4D_actConf G (SignedPerm4.reflAxis μ) (reflAxisCompat μ N) hs_conj hs_inv β
      (fun U ↦ F (reflLinkConfigAxis μ U) * K U)]
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    change K (reflLinkConfigAxis μ U) * F U =
      F (reflLinkConfigAxis μ (reflLinkConfigAxis μ U)) * K (reflLinkConfigAxis μ U)
    rw [reflLinkConfigAxis_involutive, mul_comm]
  rw [← hx, ← ha, ← hb]
  have hθ : Continuous (reflLinkConfigAxis μ : (Link4D N → G) → (Link4D N → G)) :=
    continuous_actConf G (SignedPerm4.reflAxis μ) (reflAxisCompat μ N)
  have hFθ : Continuous fun U : Link4D N → G ↦ F (reflLinkConfigAxis μ U) := hF.comp hθ
  have hKθ : Continuous fun U : Link4D N → G ↦ K (reflLinkConfigAxis μ U) := hK.comp hθ
  have hquad : ∀ q : ℝ, 0 ≤ b * (q * q) + 2 * x * q + a := by
    intro q
    have hcont : Continuous fun U : Link4D N → G ↦ F U + q * K U :=
      hF.add (continuous_const.mul hK)
    have hrp := ymExpect4D_site_reflection_positive_axis G μ hNμ hn hs hs_conj hs_inv β hcont
      fun U V hUV ↦ by rw [hF_supp U V hUV, hK_supp U V hUV]
    have c1 : Continuous fun U : Link4D N → G ↦ F (reflLinkConfigAxis μ U) * F U := hFθ.mul hF
    have c2 : Continuous fun U : Link4D N → G ↦ q * (F (reflLinkConfigAxis μ U) * K U) :=
      continuous_const.mul (hFθ.mul hK)
    have c3 : Continuous fun U : Link4D N → G ↦ q * (K (reflLinkConfigAxis μ U) * F U) :=
      continuous_const.mul (hKθ.mul hF)
    have c4 : Continuous fun U : Link4D N → G ↦ q * q * (K (reflLinkConfigAxis μ U) * K U) :=
      continuous_const.mul (hKθ.mul hK)
    have c12 : Continuous fun U : Link4D N → G ↦
        F (reflLinkConfigAxis μ U) * F U + q * (F (reflLinkConfigAxis μ U) * K U) := c1.add c2
    have c123 : Continuous fun U : Link4D N → G ↦
        (F (reflLinkConfigAxis μ U) * F U + q * (F (reflLinkConfigAxis μ U) * K U)) +
          q * (K (reflLinkConfigAxis μ U) * F U) := c12.add c3
    have hexp : (fun U : Link4D N → G ↦
        ((F (reflLinkConfigAxis μ U) * F U + q * (F (reflLinkConfigAxis μ U) * K U)) +
          q * (K (reflLinkConfigAxis μ U) * F U)) + q * q * (K (reflLinkConfigAxis μ U) * K U)) =
        fun U ↦ (F (reflLinkConfigAxis μ U) + q * K (reflLinkConfigAxis μ U)) *
          (F U + q * K U) := by
      funext U
      ring
    have hrp' : 0 ≤ ymExpect4D G s β N (fun U : Link4D N → G ↦
        ((F (reflLinkConfigAxis μ U) * F U + q * (F (reflLinkConfigAxis μ U) * K U)) +
          q * (K (reflLinkConfigAxis μ U) * F U)) +
            q * q * (K (reflLinkConfigAxis μ U) * K U)) := by
      rw [hexp]
      exact hrp
    rw [ymExpect4D_add G hs β N c123 c4, ymExpect4D_add G hs β N c12 c3,
      ymExpect4D_add G hs β N c1 c2,
      ymExpect4D_const_mul G s β N q (fun U ↦ F (reflLinkConfigAxis μ U) * K U),
      ymExpect4D_const_mul G s β N q (fun U ↦ K (reflLinkConfigAxis μ U) * F U),
      ymExpect4D_const_mul G s β N (q * q) (fun U ↦ K (reflLinkConfigAxis μ U) * K U),
      hsymm, ← hx, ← ha, ← hb] at hrp'
    have hring : b * (q * q) + 2 * x * q + a = a + q * x + q * x + q * q * b := by ring
    rw [hring]
    exact hrp'
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-- **THE SCHWARZ INEQUALITY OF THE REFLECTION AT ANY HYPERPLANE** `x μ = h`, for two functions
    that do not read the half behind the cut. -/
theorem ymExpect4D_cut_schwarz (μ : Fin 4) {n : ℕ} (hNμ : N μ = 2 * n) (hn : 0 < n)
    (h : ZMod (N μ)) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F K : (Link4D N → G) → ℝ} (hF : Continuous F) (hK : Continuous K)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAt μ n h e → U e = V e) → F U = F V)
    (hK_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAt μ n h e → U e = V e) → K U = K V) :
    (ymExpect4D G s β N (fun U ↦ F (reflAtConf μ h U) * K U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ F (reflAtConf μ h U) * F U) *
        ymExpect4D G s β N (fun U ↦ K (reflAtConf μ h U) * K U) := by
  have hshift : ∀ P Q : (Link4D N → G) → ℝ,
      ymExpect4D G s β N (fun U ↦ P (reflAtConf μ h U) * Q U) =
        ymExpect4D G s β N (fun U ↦ P (shiftConfig (axisSite μ h) (reflLinkConfigAxis μ U)) *
          Q (shiftConfig (axisSite μ h) U)) := by
    intro P Q
    rw [← ymExpect4D_shiftConfig s β (axisSite μ h) (fun U ↦ P (reflAtConf μ h U) * Q U)]
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    rw [reflAtConf_shiftConfig]
  have hagree : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ n e → U e = V e) →
      ∀ e : Link4D N, ¬ isNegHalfLinkAt μ n h e →
        shiftConfig (axisSite μ h) U e = shiftConfig (axisSite μ h) V e := by
    rintro U V hUV ⟨x, ν⟩ he
    rw [shiftConfig_eq_sub, shiftConfig_eq_sub]
    refine hUV _ fun hneg ↦ he ?_
    change if ν = μ then n ≤ ((x - axisSite μ h) μ).val else
      n < ((x - axisSite μ h) μ).val at hneg
    rwa [sub_axisSite_apply] at hneg
  have hc : Continuous (shiftConfig (G := G) (axisSite μ h)) := continuous_shiftConfig_sub _
  rw [hshift F K, hshift F F, hshift K K]
  exact ymExpect4D_axis_refl_schwarz μ hNμ hn hs hs_conj hs_inv β
    (F := fun U ↦ F (shiftConfig (axisSite μ h) U))
    (K := fun U ↦ K (shiftConfig (axisSite μ h) U)) (hF.comp hc) (hK.comp hc)
    (fun U V hUV ↦ hF_supp _ _ (hagree U V hUV)) fun U V hUV ↦ hK_supp _ _ (hagree U V hUV)

end Schwarz

/-! ## Section 4. The tiles of the torus and the configuration read from a tile -/

section Offsets

/-- The coordinate of the lower side of the tile `j` of an axis, for tiles of the side `L`. -/
def tileOff {m : ℕ} (M L : ℕ) (j : ZMod m) : ZMod M :=
  ((j.val * L : ℕ) : ZMod M)

theorem val_mirror_modEq {m : ℕ} [NeZero m] (c j : ZMod m) :
    (2 * c - 1 - j).val + j.val + 1 ≡ 2 * c.val [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  ring

theorem tileOff_mirror {m M L : ℕ} [NeZero m] (hM : M = m * L) (c j : ZMod m) :
    tileOff M L (2 * c - 1 - j) = 2 * tileOff M L c - (L : ZMod M) - tileOff M L j := by
  have h := (val_mirror_modEq c j).mul_right' L
  rw [← hM, ← ZMod.natCast_eq_natCast_iff] at h
  unfold tileOff
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  linear_combination h

theorem tileOff_sub {m M L : ℕ} [NeZero m] (hM : M = m * L) (j c : ZMod m) :
    tileOff M L j - tileOff M L c = (((j - c).val * L : ℕ) : ZMod M) := by
  have h0 : (j - c).val + c.val ≡ j.val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have h := h0.mul_right' L
  rw [← hM, ← ZMod.natCast_eq_natCast_iff] at h
  unfold tileOff
  simp only [Nat.cast_mul, Nat.cast_add] at h ⊢
  linear_combination -h

/-- The parity of the mirror image of a layer is the other one, on a ring of even length. -/
theorem val_mirror_odd {m : ℕ} [NeZero m] (h2 : 2 ∣ m) (c j : ZMod m) :
    (2 * c - 1 - j).val % 2 = 1 ↔ ¬ j.val % 2 = 1 := by
  have h := (val_mirror_modEq c j).of_dvd h2
  unfold Nat.ModEq at h
  omega

/-- A coordinate of a tile in the half from the cut, read from the cut. -/
theorem tileOff_add_val {m M L n : ℕ} [NeZero m] [NeZero M] (hM : M = m * L) (hm : m = 2 * n)
    {j c : ZMod m} (hj : (j - c).val < n) {b : ℕ} (hb : b ≤ L) :
    (tileOff M L j + (b : ZMod M) - tileOff M L c).val = (j - c).val * L + b := by
  have hk : (j - c).val * L + L ≤ n * L :=
    calc (j - c).val * L + L = ((j - c).val + 1) * L := by ring
      _ ≤ n * L := Nat.mul_le_mul_right L hj
  have hM2 : M = n * L + n * L := by
    rw [hM, hm]
    ring
  have hMpos : 0 < M := NeZero.pos M
  have hlt : (j - c).val * L + b < M := by omega
  have e : tileOff M L j + (b : ZMod M) - tileOff M L c =
      (((j - c).val * L + b : ℕ) : ZMod M) := by
    rw [Nat.cast_add, ← tileOff_sub hM j c]
    ring
  rw [e, ZMod.val_natCast_of_lt hlt]

end Offsets

section TileSites

variable {m N : Fin 4 → ℕ}

/-- The site of the tile `t` that corresponds to the site `x` of the base tile: the tiles with an
    odd coordinate on an axis are mirrored on that axis. -/
def tileSite (L : ℕ) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) : Site4D N :=
  fun κ ↦ if (t κ).val % 2 = 1 then tileOff (N κ) L (t κ) + (L : ZMod (N κ)) - x κ
    else tileOff (N κ) L (t κ) + x κ

theorem tileSite_odd {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : (t κ).val % 2 = 1)
    (x : Site4D N) : tileSite L t x κ = tileOff (N κ) L (t κ) + (L : ZMod (N κ)) - x κ :=
  ite_eq_left hp

theorem tileSite_even {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : ¬ (t κ).val % 2 = 1)
    (x : Site4D N) : tileSite L t x κ = tileOff (N κ) L (t κ) + x κ :=
  ite_eq_right hp

/-- The mirror at a cut moves the site of a tile to the site of the mirror image of the tile. -/
theorem tileSite_mirrorTile [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (h2 : ∀ μ, 2 ∣ m μ) (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) :
    tileSite L (mirrorTile μ c t) x =
      update (tileSite L t x) μ (2 * tileOff (N μ) L c - tileSite L t x μ) := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    have hpar : (mirrorTile κ c t κ).val % 2 = 1 ↔ ¬ (t κ).val % 2 = 1 := by
      rw [mirrorTile_same]
      exact val_mirror_odd (h2 κ) c (t κ)
    rw [update_self]
    by_cases hp : (t κ).val % 2 = 1
    · rw [tileSite_odd hp, tileSite_even fun h ↦ hpar.mp h hp, mirrorTile_same,
        tileOff_mirror (hN κ)]
      ring
    · rw [tileSite_even hp, tileSite_odd (hpar.mpr hp), mirrorTile_same,
        tileOff_mirror (hN κ)]
      ring
  · rw [update_of_ne hκ]
    unfold tileSite
    rw [mirrorTile_of_ne hκ]

/-- A link of the closed base tile `[0, L]⁴`. -/
def closedTileLink (L : ℕ) (e : Link4D N) : Prop :=
  (∀ κ, (e.1 κ).val ≤ L) ∧ (e.1 e.2).val < L

/-- A coordinate of a site of a closed tile. -/
theorem tileSite_eq_off_add [∀ μ, NeZero (N μ)] {L : ℕ} (t : ∀ κ, ZMod (m κ)) {x : Site4D N}
    {κ : Fin 4} (hx : (x κ).val ≤ L) :
    ∃ b : ℕ, b ≤ L ∧ tileSite L t x κ = tileOff (N κ) L (t κ) + (b : ZMod (N κ)) := by
  by_cases hp : (t κ).val % 2 = 1
  · refine ⟨L - (x κ).val, Nat.sub_le _ _, ?_⟩
    rw [tileSite_odd hp, Nat.cast_sub hx, ZMod.natCast_zmod_val]
    ring
  · refine ⟨(x κ).val, hx, ?_⟩
    rw [tileSite_even hp, ZMod.natCast_zmod_val]

end TileSites

section TilePull

variable {G : Type*} [Group G] {m N : Fin 4 → ℕ}

/-- The configuration read from the tile `t`: the pull back of `U` by the map of the base tile
    onto the tile `t`; a link reversed by the map carries the inverse. -/
def tilePull (L : ℕ) (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if (t e.2).val % 2 = 1 then
      (U (update (tileSite L t e.1) e.2 (tileSite L t e.1 e.2 - 1), e.2))⁻¹
    else U (tileSite L t e.1, e.2)

theorem tilePull_odd {L : ℕ} {t : ∀ κ, ZMod (m κ)} {ν : Fin 4} (hp : (t ν).val % 2 = 1)
    (U : Link4D N → G) (x : Site4D N) :
    tilePull L t U (x, ν) =
      (U (update (tileSite L t x) ν (tileSite L t x ν - 1), ν))⁻¹ :=
  ite_eq_left hp

theorem tilePull_even {L : ℕ} {t : ∀ κ, ZMod (m κ)} {ν : Fin 4} (hp : ¬ (t ν).val % 2 = 1)
    (U : Link4D N → G) (x : Site4D N) : tilePull L t U (x, ν) = U (tileSite L t x, ν) :=
  ite_eq_right hp

/-- **THE REFLECTION AT A FACE OF THE TILES MOVES THE CONFIGURATION READ FROM A TILE TO THE
    CONFIGURATION READ FROM ITS MIRROR IMAGE.** -/
theorem tilePull_reflAtConf [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (h2 : ∀ μ, 2 ∣ m μ) (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ))
    (U : Link4D N → G) :
    tilePull L t (reflAtConf μ (tileOff (N μ) L c) U) = tilePull L (mirrorTile μ c t) U := by
  funext ⟨x, ν⟩
  have hsite := tileSite_mirrorTile hN h2 μ c t x
  by_cases hν : ν = μ
  · subst hν
    have hpar : (mirrorTile ν c t ν).val % 2 = 1 ↔ ¬ (t ν).val % 2 = 1 := by
      rw [mirrorTile_same]
      exact val_mirror_odd (h2 ν) c (t ν)
    by_cases hp : (t ν).val % 2 = 1
    · have e : 2 * tileOff (N ν) L c - (tileSite L t x ν - 1) - 1 =
          2 * tileOff (N ν) L c - tileSite L t x ν := by ring
      rw [tilePull_odd hp, tilePull_even fun h ↦ hpar.mp h hp, reflAtConf_same, inv_inv, hsite,
        update_self, update_idem, e]
    · rw [tilePull_even hp, tilePull_odd (hpar.mpr hp), reflAtConf_same, hsite, update_self,
        update_idem]
  · have hsame : mirrorTile μ c t ν = t ν := mirrorTile_of_ne hν c t
    by_cases hp : (t ν).val % 2 = 1
    · have hp' : (mirrorTile μ c t ν).val % 2 = 1 := by rwa [hsame]
      rw [tilePull_odd hp, tilePull_odd hp', reflAtConf_of_ne hν, hsite, update_of_ne hν,
        update_of_ne (Ne.symm hν), update_comm hν]
    · have hp' : ¬ (mirrorTile μ c t ν).val % 2 = 1 := by rwa [hsame]
      rw [tilePull_even hp, tilePull_even hp', reflAtConf_of_ne hν, hsite]

/-- **THE SUPPORT.** Two configurations that agree on the half of the torus from a cut are read
    alike on the closed tiles of that half. -/
theorem tilePull_agree [∀ μ, NeZero (m μ)] [∀ μ, NeZero (N μ)] {L : ℕ} {n : Fin 4 → ℕ}
    (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {μ : Fin 4} {c : ZMod (m μ)}
    {t : ∀ κ, ZMod (m κ)} (ht : (t μ - c).val < n μ) {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLinkAt μ (n μ * L) (tileOff (N μ) L c) e → U e = V e)
    (e : Link4D N) (he : closedTileLink L e) : tilePull L t U e = tilePull L t V e := by
  obtain ⟨x, ν⟩ := e
  obtain ⟨hx, hxν⟩ := he
  change ∀ κ, (x κ).val ≤ L at hx
  change (x ν).val < L at hxν
  have hk : (t μ - c).val * L + L ≤ n μ * L :=
    calc (t μ - c).val * L + L = ((t μ - c).val + 1) * L := by ring
      _ ≤ n μ * L := Nat.mul_le_mul_right L ht
  have hread : ∀ y : Site4D N, ∀ b : ℕ, (ν = μ → b < L) → b ≤ L →
      y μ = tileOff (N μ) L (t μ) + (b : ZMod (N μ)) →
      ¬ isNegHalfLinkAt μ (n μ * L) (tileOff (N μ) L c) (y, ν) := by
    intro y b hb1 hb2 hy
    have hval := tileOff_add_val (hN μ) (hm μ) ht hb2
    change ¬ if ν = μ then n μ * L ≤ (y μ - tileOff (N μ) L c).val else
      n μ * L < (y μ - tileOff (N μ) L c).val
    rw [hy, hval]
    split_ifs with hν
    · have := hb1 hν
      omega
    · omega
  by_cases hp : (t ν).val % 2 = 1
  · rw [tilePull_odd hp, tilePull_odd hp]
    refine congrArg _ (hUV _ ?_)
    by_cases hν : ν = μ
    · subst hν
      refine hread _ (L - 1 - (x ν).val) (fun _ ↦ by omega) (by omega) ?_
      rw [update_self, tileSite_odd hp, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    · obtain ⟨b, hb, hyb⟩ := tileSite_eq_off_add t (hx μ)
      exact hread _ b (fun h ↦ absurd h hν) hb (by rw [update_of_ne (Ne.symm hν), hyb])
  · rw [tilePull_even hp, tilePull_even hp]
    refine hUV _ ?_
    by_cases hν : ν = μ
    · subst hν
      exact hread _ (x ν).val (fun _ ↦ hxν) hxν.le (by
        rw [tileSite_even hp, ZMod.natCast_zmod_val])
    · obtain ⟨b, hb, hyb⟩ := tileSite_eq_off_add t (hx μ)
      exact hread _ b (fun h ↦ absurd h hν) hb hyb

theorem continuous_tilePull [TopologicalSpace G] [IsTopologicalGroup G] (L : ℕ)
    (t : ∀ κ, ZMod (m κ)) : Continuous (tilePull L t : (Link4D N → G) → (Link4D N → G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hp : (t e.2).val % 2 = 1
  · have h : (fun U : Link4D N → G ↦ tilePull L t U e) = fun U ↦
        (U (update (tileSite L t e.1) e.2 (tileSite L t e.1 e.2 - 1), e.2))⁻¹ :=
      funext fun U ↦ tilePull_odd hp U e.1
    rw [h]
    exact (continuous_apply _).inv
  · have h : (fun U : Link4D N → G ↦ tilePull L t U e) = fun U ↦ U (tileSite L t e.1, e.2) :=
      funext fun U ↦ tilePull_even hp U e.1
    rw [h]
    exact continuous_apply _

/-- The configuration read from the tile `0` is the configuration. -/
theorem tilePull_zero (L : ℕ) (U : Link4D N → G) :
    tilePull L (0 : ∀ κ, ZMod (m κ)) U = U := by
  funext ⟨x, ν⟩
  have h0 : ∀ κ, ¬ ((0 : ∀ κ, ZMod (m κ)) κ).val % 2 = 1 := fun κ ↦ by
    rw [Pi.zero_apply, ZMod.val_zero]
    decide
  have hs : tileSite L (0 : ∀ κ, ZMod (m κ)) x = x := by
    funext κ
    rw [tileSite_even (h0 κ), Pi.zero_apply, tileOff, ZMod.val_zero, zero_mul, Nat.cast_zero,
      zero_add]
  rw [tilePull_even (h0 ν), hs]

end TilePull

/-! ## Section 5. The chessboard of closed tiles -/

section Chessboard

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- **THE CHESSBOARD OF CLOSED TILES, WITH WEIGHTS.** The torus is cut into closed tiles of the
    side `L`, an even number on every axis. For a family of continuous functions that are not
    negative and read only the links of the closed base tile: if the expectation of the product
    of the copies of the kind `a` on all tiles is at most `w a` to the power of the number of the
    tiles, then for every arrangement of kinds the expectation of the product is at most the
    product of the weights. -/
theorem ymExpect4D_tile_arrangement_le_prod (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} (g : A → (Link4D N → G) → ℝ) (hg_cont : ∀ a, Continuous (g a))
    (hg_nn : ∀ a U, 0 ≤ g a U)
    (hg_loc : ∀ a (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) → g a U = g a V)
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, ymExpect4D G s β N
      (fun U ↦ ∏ t : (∀ κ, ZMod (m κ)), g a (tilePull L t U)) ≤
        w a ^ Fintype.card (∀ κ, ZMod (m κ)))
    (τ : (∀ κ, ZMod (m κ)) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ t, g (τ t) (tilePull L t U)) ≤ ∏ t, w (τ t) := by
  refine tile_arrangement_le_prod hm
    (fun σ ↦ ymExpect4D G s β N fun U ↦ ∏ t, g (σ t) (tilePull L t U))
    (fun σ ↦ ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun t _ ↦ hg_nn _ _)
    ?_ w hw hconst τ
  intro μ c σ
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hNμ : N μ = 2 * (n μ * L) := by
    rw [hN, hm]
    ring
  have hnL : 0 < n μ * L := by
    have := NeZero.pos (N μ)
    omega
  exact mirror_inequality (r := mirrorTile μ c) (h := fun t ↦ (t μ - c).val < n μ)
    (ymExpect4D G s β N) (reflAtConf μ (tileOff (N μ) L c))
    (fun F ↦ Continuous F ∧ ∀ U V : Link4D N → G,
      (∀ e, ¬ isNegHalfLinkAt μ (n μ * L) (tileOff (N μ) L c) e → U e = V e) → F U = F V)
    (mirrorTile_involutive μ c) (fun t ↦ mirrorTile_half (hm μ) c t)
    (fun φ hφ ↦ ⟨continuous_finsetProd _ fun t ht ↦ (hφ t (Finset.mem_filter.mp ht).2).1,
      fun U V hUV ↦ Finset.prod_congr rfl fun t ht ↦
        (hφ t (Finset.mem_filter.mp ht).2).2 U V hUV⟩)
    (fun F K hF hK ↦ ymExpect4D_cut_schwarz μ hNμ hnL _ hs hs_conj hs_inv β hF.1 hK.1 hF.2 hK.2)
    (fun a t U ↦ g a (tilePull L t U))
    (fun a t ht ↦ ⟨(hg_cont a).comp (continuous_tilePull L t), fun U V hUV ↦
      hg_loc a _ _ fun e he ↦ tilePull_agree hN hm ht hUV e he⟩)
    (fun a t U ↦ congrArg (g a) (tilePull_reflAtConf hN h2 μ c t U)) σ

/-- **THE CHESSBOARD OF CLOSED TILES.** One function for each tile: the expectation of the
    product is at most the product of the all-tile means of the functions. -/
theorem ymExpect4D_closed_tile_chessboard (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (g : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hg_cont : ∀ t, Continuous (g t))
    (hg_nn : ∀ t U, 0 ≤ g t U)
    (hg_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      g t U = g t V) :
    ymExpect4D G s β N (fun U ↦ ∏ t, g t (tilePull L t U)) ≤
      ∏ t, ymExpect4D G s β N (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) ^
        ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
  have hM : ∀ t, 0 ≤ ymExpect4D G s β N
      (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) := fun t ↦
    ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun t' _ ↦ hg_nn _ _
  have hK : Fintype.card (∀ κ, ZMod (m κ)) ≠ 0 := Fintype.card_ne_zero
  have hε : ∀ ε : ℝ, 0 < ε → ymExpect4D G s β N (fun U ↦ ∏ t, g t (tilePull L t U)) ≤
      ∏ t, (ymExpect4D G s β N (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) + ε) ^
        ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := fun ε hε ↦
    ymExpect4D_tile_arrangement_le_prod hN hm hs hs_conj hs_inv β g hg_cont hg_nn hg_loc
      (fun t ↦ (ymExpect4D G s β N
        (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) + ε) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹))
      (fun t ↦ Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hM t) hε) _)
      (fun t ↦ by
        rw [Real.rpow_inv_natCast_pow (add_nonneg (hM t) hε.le) hK]
        exact le_add_of_nonneg_right hε.le) id
  have hcont : Continuous fun ε : ℝ ↦ ∏ t, (ymExpect4D G s β N
      (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) + ε) ^
        ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) :=
    continuous_finsetProd _ fun t _ ↦
      (Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg _))).comp
        (continuous_const.add continuous_id)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε' ↦ hε ε hε')

/-- **THE CHESSBOARD FOR A SET OF CLOSED TILES.** -/
theorem ymExpect4D_closed_tile_chessboard_finset (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (g : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ)
    (hg_cont : ∀ t, Continuous (g t)) (hg_nn : ∀ t U, 0 ≤ g t U)
    (hg_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      g t U = g t V) :
    ymExpect4D G s β N (fun U ↦ ∏ t ∈ B, g t (tilePull L t U)) ≤
      ∏ t ∈ B, ymExpect4D G s β N
        (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
  classical
  have hmain := ymExpect4D_closed_tile_chessboard hN hm hs hs_conj hs_inv β
    (fun t U ↦ if t ∈ B then g t U else 1)
    (fun t ↦ by
      by_cases ht : t ∈ B
      · simp only [ht, ↓reduceIte]
        exact hg_cont t
      · simp only [ht, ↓reduceIte]
        exact continuous_const)
    (fun t U ↦ by
      split_ifs
      · exact hg_nn t U
      · exact zero_le_one)
    (fun t U V hUV ↦ by rw [hg_loc t U V hUV])
  have e1 : (fun U : Link4D N → G ↦
      ∏ t, if t ∈ B then g t (tilePull L t U) else 1) = fun U ↦
        ∏ t ∈ B, g t (tilePull L t U) :=
    funext fun U ↦ Fintype.prod_ite_mem B fun t ↦ g t (tilePull L t U)
  have e2 : (∏ t, ymExpect4D G s β N (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)),
      if t ∈ B then g t (tilePull L t' U) else 1) ^
        ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹)) =
      ∏ t ∈ B, ymExpect4D G s β N
        (fun U ↦ ∏ t' : (∀ κ, ZMod (m κ)), g t (tilePull L t' U)) ^
          ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
    rw [← Fintype.prod_ite_mem B]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases ht : t ∈ B
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, Finset.prod_const_one]
      rw [ymExpect4D_const G hs β N 1, Real.one_rpow]
  rw [e1, e2] at hmain
  exact hmain

/-- **ONE CLOSED TILE.** The expectation of a function of one closed tile is at most the root of
    the expectation of the product of its mirrored copies on all tiles. -/
theorem ymExpect4D_closed_tile_le_rpow (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {g : (Link4D N → G) → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ U, 0 ≤ g U)
    (hg_loc : ∀ U V : Link4D N → G, (∀ e, closedTileLink L e → U e = V e) → g U = g V) :
    ymExpect4D G s β N g ≤
      ymExpect4D G s β N (fun U ↦ ∏ t : (∀ κ, ZMod (m κ)), g (tilePull L t U)) ^
        ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹) := by
  have h := ymExpect4D_closed_tile_chessboard_finset hN hm hs hs_conj hs_inv β
    {(0 : ∀ κ, ZMod (m κ))} (fun _ ↦ g) (fun _ ↦ hg_cont) (fun _ ↦ hg_nn) fun _ ↦ hg_loc
  simp only [Finset.prod_singleton, tilePull_zero] at h
  exact h

end Chessboard

end

end Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
