/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D
/-!
# The action of a level compares clean fields in a box anywhere on the torus

Namespace `Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D`.

## What it binds

`placeBox v lo hi`: the sites of a torus with the heights from `lo` up to below `hi` over the site
`v` on every axis. `energyIn U v lo hi`: the sum of the squares of the plaquettes of a field of
SU(2) with their first corner in this box. `Compares F t C₁ C₂ ε e R T`: of two fields that are
`t`-clean in a box of the size `T` and equal off a part of it with the margin `R` from the walls,
the first has in this part an energy of at most `C₁` times the drop `F U - F U'`, `ε` times its own
energy and `C₂` times that of the second in the part with the margin, and `e`. `LevelAction`: THE
ACTION OF A LEVEL over its coupling, the class of the actions that one block step hands to the next.

## What it proves

1. `mem_of_within`, `within_around`, `within_moved`, `movedLink_place`: the places that are read by
   the box round a site and by the boxes of the moves.
2. `energyIn_movedBy`, `cleanOn_movedBy`: energies and clean boxes under the shifts of the torus.
3. `compares_of_levelAction`: THE ACTION OF A LEVEL COMPARES CLEAN FIELDS, with the number
   `768 C shell δ` of the drop, `newShare` of the energy of the second field and `smallShare` of the
   energy of the first one near the part, at the margin of three cells of the tiles.

## The proof

The shift of the torus that takes `v` to the origin changes neither the action nor the energies. In
the box of the heights the moves that see the part, the sites that they read and the plaquettes near
them are within the margin, so set 1222tu applies.

## The row

The energy of a pair of field and frames of a block step that cannot save (roots 2996 to 2999) is
bounded by the comparison with a new pair in a window. For the first step the action is the energy
itself; for a later one this property takes its place, and nothing else of the action is read there.

## The constants at the values the hypotheses force

`768 C shell δ` and `64 massNumber δ C` are absolute numbers. With the size `t` a negative power of
the square root of the logarithm of the coupling and the cells of the tiles a fixed power of it, the
share `smallShare` is below every given number.

## The controls

For `F` the sum of the squares of the plaquettes the property holds with the numbers `1`, `1`, `0`
and `0`. The forged claim leaves out the energy of the second field.

## The field it works towards

The chance of a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the
second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`placeBox`; `placeBox_mono`; `place_of_within`; `mem_of_within`; `within_around`; `within_moved`;
`movedLink_place`; `shift_add_site`; `movedBy`; `hol_movedBy`; `loop_movedBy`; `mem_placeBox_add`;
`boxPlaqs`; `mem_boxPlaqs`; `energyIn`; `energyIn_nonneg`; `energyIn_mono`; `energyIn_movedBy`;
`Compares`; `LevelAction`; `cleanOn_movedBy`; `inner_of_place`; `around_subset`; `smallShare`;
`newShare`; `compares_of_levelAction`.

## The domain of the statements

Every torus in four dimensions that carries tiles with cells of the side `l`; every action of a
level; every site `v` and all heights with the margin `3 l` from the walls of the box.
-/

set_option autoImplicit false

namespace Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.TwistedSecondDerivative4D (hess)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.MovingMirror4D (loop)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
open Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D
open Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
open Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
open Aperanton.TheFormsOfALevelGiveTheRowsOfOneBoxWithNumbersFreeOfTheVolume4D
open Aperanton.TwoCleanFieldsAreComparedByTheActionOfALevelFromItsForms4D

/-! ## Section 1. The boxes of the torus -/

section Boxes

variable {N : Fin 4 → ℕ}

/-- **THE BOX AT THE SITE `v`** with the heights from `lo` up to below `hi` on every axis. -/
def placeBox (v : Site4D N) (lo hi : ℕ) : Set (Site4D N) :=
  {z | ∀ κ, ∃ a : ℕ, (lo ≤ a ∧ a < hi) ∧ z κ = v κ + (a : ZMod (N κ))}

theorem placeBox_mono {v : Site4D N} {lo hi lo' hi' : ℕ} (h : lo' ≤ lo) (h' : hi ≤ hi') :
    placeBox v lo hi ⊆ placeBox v lo' hi' := by
  intro z hz κ
  obtain ⟨a, ha, h1⟩ := hz κ
  exact ⟨a, ⟨h.trans ha.1, ha.2.trans_le h'⟩, h1⟩

/-- A place within `D` steps of a place of a box lies in the box that is `D` steps larger. -/
theorem place_of_within {n D lo hi a : ℕ} {u x y : ZMod n} (hD : D ≤ lo) (ha : lo ≤ a ∧ a < hi)
    (hx : x = u + (a : ZMod n)) (h : Within D x y) :
    ∃ b : ℕ, (lo - D ≤ b ∧ b < hi + D) ∧ y = u + (b : ZMod n) := by
  obtain ⟨k, hk, h1 | h1⟩ := h
  · refine ⟨a + k, ⟨by omega, by omega⟩, ?_⟩
    rw [h1, hx, Nat.cast_add, add_assoc]
  · refine ⟨a - k, ⟨by omega, by omega⟩, ?_⟩
    have h2 : ((a - k : ℕ) : ZMod n) = (a : ZMod n) - k := Nat.cast_sub (by omega)
    rw [h2, ← add_sub_assoc, ← hx, h1, add_sub_cancel_right]

theorem mem_of_within {v z z' : Site4D N} {D lo hi : ℕ} (hD : D ≤ lo) (hz : z ∈ placeBox v lo hi)
    (h : ∀ κ, Within D (z κ) (z' κ)) : z' ∈ placeBox v (lo - D) (hi + D) := by
  intro κ
  obtain ⟨a, ha, h1⟩ := hz κ
  exact place_of_within hD ha h1 (h κ)

/-- The sites of the box round a site are near it. -/
theorem within_around {m : ℕ} {x z : Site4D N} (h : z ∈ around m x) (κ : Fin 4) :
    Within (m + 1) (x κ) (z κ) := by
  obtain ⟨a, ha, rfl⟩ := h
  have h1 : a κ ≤ 2 * m + 1 := ha κ
  change Within (m + 1) (x κ) (x κ - (m : ZMod (N κ)) + (a κ : ZMod (N κ)))
  rcases le_total m (a κ) with h2 | h2
  · refine ⟨a κ - m, by omega, Or.inl ?_⟩
    rw [Nat.cast_sub h2]
    ring
  · refine ⟨m - a κ, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub h2]
    ring

/-- Two places of a box are near each other after a move. -/
theorem within_moved {n : ℕ} (σ : Fin 4 → Bool) (v : Site4D N) {a b : Fin 4 → ℕ} {κ : Fin 4}
    (ha : a κ < n) (hb : b κ < n) : Within n (onSites (isoMap σ v) (pt (0 : Site4D N) a) κ)
      (onSites (isoMap σ v) (pt (0 : Site4D N) b) κ) := by
  have e : ∀ c : Fin 4 → ℕ, onSites (isoMap σ v) (pt (0 : Site4D N) c) κ =
      if σ κ then (c κ : ZMod (N κ)) + v κ else v κ - (c κ : ZMod (N κ)) := by
    intro c
    change (if σ κ then (0 : ZMod (N κ)) + (c κ : ZMod (N κ)) + v κ
      else v κ - ((0 : ZMod (N κ)) + (c κ : ZMod (N κ)))) = _
    rw [zero_add]
  rw [e a, e b]
  rcases le_total (a κ) (b κ) with h | h
  · refine ⟨b κ - a κ, by omega, ?_⟩
    rw [Nat.cast_sub h]
    split_ifs
    · exact Or.inl (by ring)
    · exact Or.inr (by ring)
  · refine ⟨a κ - b κ, by omega, ?_⟩
    rw [Nat.cast_sub h]
    split_ifs
    · exact Or.inr (by ring)
    · exact Or.inl (by ring)

/-- The first site of the link that a move reads at a link of the box is the image of a place of
    the box. -/
theorem movedLink_place {n : ℕ} (σ : Fin 4 → Bool) (v : Site4D N) {e : Link4D N}
    (he : e ∈ boxSet (0 : Site4D N) n) : ∃ a : Fin 4 → ℕ, (∀ μ, a μ < n) ∧
      (movedLink σ v e).1 = onSites (isoMap σ v) (pt 0 a) := by
  obtain ⟨a, k, ha, hk, rfl⟩ := he
  unfold movedLink
  split_ifs
  · exact ⟨a, ha, rfl⟩
  · refine ⟨Function.update a k (a k + 1), fun μ ↦ ?_, ?_⟩
    · by_cases h : μ = k
      · rw [h, Function.update_self]
        exact hk
      · rw [Function.update_of_ne h]
        exact ha μ
    · exact congrArg (onSites (isoMap σ v))
        (Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D.shift_pt
          (0 : Site4D N) a k)

/-- The step of a site and a shift of the torus. -/
theorem shift_add_site (x v : Site4D N) (μ : Fin 4) :
    shiftSite4D (x + v) μ = shiftSite4D x μ + v := by
  funext κ
  change shiftSite4D (x + v) μ κ = shiftSite4D x μ κ + v κ
  by_cases h : κ = μ
  · subst h
    rw [shift_self_apply, shift_self_apply]
    change x κ + v κ + 1 = x κ + 1 + v κ
    ring
  · rw [shift_apply_of_ne _ h, shift_apply_of_ne _ h]
    rfl

/-- A field moved by a site of the torus. -/
def movedBy {G : Type*} (v : Site4D N) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U (e.1 + v, e.2)

theorem hol_movedBy {G : Type*} [Group G] (v : Site4D N) (U : Link4D N → G) (P : Plaquette4D N) :
    plaquetteHolonomy4D (movedBy v U) P = plaquetteHolonomy4D U (P.1 + v, P.2) := by
  change U (P.1 + v, P.2.1.1) * U (shiftSite4D P.1 P.2.1.1 + v, P.2.1.2) *
      (U (shiftSite4D P.1 P.2.1.2 + v, P.2.1.1))⁻¹ * (U (P.1 + v, P.2.1.2))⁻¹ =
    U (P.1 + v, P.2.1.1) * U (shiftSite4D (P.1 + v) P.2.1.1, P.2.1.2) *
      (U (shiftSite4D (P.1 + v) P.2.1.2, P.2.1.1))⁻¹ * (U (P.1 + v, P.2.1.2))⁻¹
  rw [shift_add_site, shift_add_site]

theorem loop_movedBy {G : Type*} [Group G] (v : Site4D N) (U : Link4D N → G) (x : Site4D N)
    (μ ν : Fin 4) : loop (movedBy v U) x μ ν = loop U (x + v) μ ν := by
  change U (x + v, μ) * U (shiftSite4D x μ + v, ν) * (U (shiftSite4D x ν + v, μ))⁻¹ *
      (U (x + v, ν))⁻¹ =
    U (x + v, μ) * U (shiftSite4D (x + v) μ, ν) * (U (shiftSite4D (x + v) ν, μ))⁻¹ *
      (U (x + v, ν))⁻¹
  rw [shift_add_site, shift_add_site]

theorem mem_placeBox_add {v z : Site4D N} {lo hi : ℕ} :
    z + v ∈ placeBox v lo hi ↔ z ∈ placeBox (0 : Site4D N) lo hi := by
  refine forall_congr' fun κ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  change z κ + v κ = v κ + (a : ZMod (N κ)) ↔ z κ = 0 + (a : ZMod (N κ))
  rw [zero_add, add_comm (z κ)]
  exact add_right_inj _

end Boxes

/-! ## Section 2. The energy in a box, and the comparison as a property of an action -/

section Energy

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

open Classical in
/-- The plaquettes with their first corner in a box. -/
def boxPlaqs (v : Site4D N) (lo hi : ℕ) : Finset (Plaquette4D N) :=
  univ.filter fun P ↦ P.1 ∈ placeBox v lo hi

theorem mem_boxPlaqs {v : Site4D N} {lo hi : ℕ} {P : Plaquette4D N} :
    P ∈ boxPlaqs v lo hi ↔ P.1 ∈ placeBox v lo hi := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ P))

/-- **THE ENERGY OF A FIELD IN A BOX.** -/
def energyIn (U : Link4D N → SU2Group) (v : Site4D N) (lo hi : ℕ) : ℝ :=
  ∑ P ∈ boxPlaqs v lo hi, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2

theorem energyIn_nonneg (U : Link4D N → SU2Group) (v : Site4D N) (lo hi : ℕ) :
    0 ≤ energyIn U v lo hi := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energyIn_mono (U : Link4D N → SU2Group) (v : Site4D N) {lo hi lo' hi' : ℕ} (h : lo' ≤ lo)
    (h' : hi ≤ hi') : energyIn U v lo hi ≤ energyIn U v lo' hi' :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hP ↦ mem_boxPlaqs.mpr (placeBox_mono h h' (mem_boxPlaqs.mp hP)))
    fun _ _ _ ↦ sq_nonneg _

/-- The energy of the moved field in the box at the origin. -/
theorem energyIn_movedBy (U : Link4D N → SU2Group) (v : Site4D N) (lo hi : ℕ) :
    energyIn (movedBy v U) 0 lo hi = energyIn U v lo hi := by
  unfold energyIn
  refine sum_nbij' (fun P ↦ (P.1 + v, P.2)) (fun P ↦ (P.1 - v, P.2)) (fun P hP ↦ ?_)
    (fun P hP ↦ ?_) (fun P _ ↦ ?_) (fun P _ ↦ ?_) fun P _ ↦ ?_
  · exact mem_boxPlaqs.mpr (mem_placeBox_add.mpr (mem_boxPlaqs.mp hP))
  · refine mem_boxPlaqs.mpr ((mem_placeBox_add (v := v)).mp ?_)
    change P.1 - v + v ∈ placeBox v lo hi
    rw [sub_add_cancel]
    exact mem_boxPlaqs.mp hP
  · exact Prod.ext (add_sub_cancel_right P.1 v) rfl
  · exact Prod.ext (sub_add_cancel P.1 v) rfl
  · rw [hol_movedBy]

/-- **AN ACTION COMPARES CLEAN FIELDS** with the numbers `C₁`, `C₂`, `ε`, `e` at the margin `R` in
    boxes of the size `T`. Of two fields that are `t`-clean in a box and equal off a part of it that
    keeps the margin `R` from its walls, the first has there an energy of at most `C₁` times its
    drop, `ε` times its energy and `C₂` times that of the second in the part with the margin, and
    `e`. -/
def Compares (F : (Link4D N → SU2Group) → ℝ) (t C₁ C₂ ε e : ℝ) (R T : ℕ) : Prop :=
  ∀ (v : Site4D N) (lo hi : ℕ) (U U' : Link4D N → SU2Group), R ≤ lo → hi + R ≤ T →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U →
    CleanOn (offOne quatHom) t (placeBox v 0 (T + 1)) U' →
    (∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ placeBox v lo hi) →
    energyIn U v lo hi ≤ C₁ * (F U - F U') + ε * energyIn U v (lo - R) (hi + R) +
      C₂ * energyIn U' v (lo - R) (hi + R) + e

/-- **THE ACTION OF A LEVEL**, over its coupling. The class of the actions that one block step hands
    to the next: the linear forms `W` of the level with their sites, the exchanges for one link and
    for a box with the errors `ηe`, `ηb` at the distance `D`, no change under gauge
    transformations and the moves of the torus, two derivatives in the chart of the unit field in
    the box of the half side `R₀` with rows that change by at most `h s` over the box of the half
    side `s`, and at the unit field the form of the second derivatives within `ε₁` of the squares
    of the linear forms. -/
structure LevelAction {β : Type*} [Fintype β] (W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ)
    (x : β → Site4D N) (δ C : ℝ) (F : (Link4D N → SU2Group) → ℝ) (t ηe ηb R₀ h ε₁ : ℝ)
    (D P : ℕ) : Prop where
  forms : LevelForms W x δ C
  link : LinkExchange (offOne quatHom) (t + 4 * t) D ηe F
  box : BoxExchange (offOne quatHom) t D P ηb F
  gauge : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V
  move : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V
  smooth : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R₀) →
    ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z
  rows : ∀ s, s ≤ R₀ → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
    ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s
  near : ∀ y : Link4D N × Fin dim2 → ℝ,
    |unitForm F y - ∑ k, ∑ b, W b (fun e ↦ y (e, k)) ^ 2| ≤ ε₁ * ∑ i, y i ^ 2

end Energy
/-! ## Section 3. The action of a level compares clean fields -/

section Compare

variable {N : Fin 4 → ℕ}

/-- A field that is clean in a box is clean, after the shift of the torus, in the box of the
    heights. -/
theorem cleanOn_movedBy {G : Type*} [Group G] {δ' : G → ℝ} {t : ℝ} {T : ℕ} {v : Site4D N}
    {V : Link4D N → G} (hV : CleanOn δ' t (placeBox v 0 (T + 1)) V) :
    CleanOn δ' t (heightBox N T) (movedBy v V) := by
  intro z μ ν hμν h1 h2 h3 h4
  have key : ∀ y ∈ heightBox N T, y + v ∈ placeBox v 0 (T + 1) := by
    intro y hy κ
    obtain ⟨b, hb, h5⟩ := hy κ
    have h6 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.1
    have h7 := hb.2
    refine ⟨b.toNat, ⟨Nat.zero_le _, by omega⟩, ?_⟩
    change y κ + v κ = v κ + ((b.toNat : ℕ) : ZMod (N κ))
    rw [h5, ← Int.cast_natCast, h6, add_comm]
  rw [loop_movedBy]
  refine hV (z + v) μ ν hμν (key z h1) ?_ ?_ ?_
  · rw [shift_add_site]
    exact key _ h2
  · rw [shift_add_site]
    exact key _ h3
  · rw [shift_add_site, shift_add_site]
    exact key _ h4

/-- A box that keeps a margin from the walls, with the next site on every axis. -/
theorem inner_of_place {T D lo hi : ℕ} (hlo : D + 2 ≤ lo) (hhi : hi + D + 1 < T) {z : Site4D N}
    (hz : z ∈ placeBox (0 : Site4D N) lo hi) (ν : Fin 4) :
    z ∈ innerBox N T (D + 1) ∧ shiftSite4D z ν ∈ innerBox N T (D + 1) := by
  constructor
  · intro κ
    obtain ⟨a, ha, h1⟩ := hz κ
    refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
    rw [h1]
    exact zero_add _
  · intro κ
    obtain ⟨a, ha, h1⟩ := hz κ
    have h2 : z κ = (a : ZMod (N κ)) := h1.trans (zero_add _)
    by_cases h : κ = ν
    · subst h
      refine ⟨a + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [shift_self_apply, h2, Nat.cast_add, Nat.cast_one]
    · refine ⟨a, ⟨by omega, by omega⟩, ?_⟩
      rw [shift_apply_of_ne _ h, h2]

/-- The box round a site of a box that keeps a margin from the walls. -/
theorem around_subset {m T lo hi : ℕ} (h1 : m + 1 ≤ lo) (h2 : hi + (m + 1) ≤ T + 1) {y : Site4D N}
    (hy : y ∈ placeBox (0 : Site4D N) lo hi) : around m y ⊆ heightBox N T := by
  intro z hz κ
  obtain ⟨a, ha, h3⟩ := mem_of_within h1 hy (within_around hz) κ
  refine ⟨(a : ℤ), ⟨Int.natCast_nonneg a, by omega⟩, ?_⟩
  rw [Int.cast_natCast, h3]
  exact zero_add _

variable [∀ μ, NeZero (N μ)] {β : Type*} [Fintype β]
  {W : β → (Link4D N → ℝ) →ₗ[ℝ] ℝ} {x : β → Site4D N} {δ C t ηe ηb R₀ h ε₁ : ℝ}
  {F : (Link4D N → SU2Group) → ℝ}

/-- The share of the energy of the first field that the comparison leaves. -/
def smallShare (δ C ε₁ η h t : ℝ) (m₀ k l : ℕ) : ℝ :=
  errNumber (2 * m₀ + 2) (2 * m₀ + 2 + k) (32 * (C * shell δ) ^ 2) (seeError δ C m₀ k) t *
      (6 * (2 * ((2 * m₀ + 2 + k : ℕ) : ℝ) + 2) ^ 4) +
    768 * C * shell δ * (26244 * (l : ℝ) ^ 4 * restOf δ C ε₁ η h t m₀ l)

/-- The number of the energy of the second field. -/
def newShare (δ C ε₁ η h t : ℝ) (m₀ l : ℕ) : ℝ :=
  768 * C * shell δ * (64 * massNumber δ C + 26244 * (l : ℝ) ^ 4 * restOf δ C ε₁ η h t m₀ l)

/-- **THE ACTION OF A LEVEL COMPARES CLEAN FIELDS** in every box of the size `(K + 1) l` with the
    margin `3 l`: the drop of the action has the number `768 C shell δ`, the energy of the second
    field the number `newShare`, the energy of the first field near the region the share
    `smallShare`. None of the numbers sees the region or the torus. -/
theorem compares_of_levelAction {D K l m₀ k : ℕ} {mt r : Fin 4 → ℕ}
    (hF : LevelAction W x δ C F t ηe ηb R₀ h ε₁ D ((K + 1) * l)) (hδ : 0 < δ)
    (T : TileNumbers N l K mt r) (hD : 2 * m₀ + 2 + 1 ≤ D) (hl : D + 1 ≤ l) (hk : k ≤ l)
    (h0 : 0 ≤ t) (hηe : 0 ≤ ηe) (hR : 0 < R₀) (hh0 : 0 ≤ h) (hε₁ : 0 ≤ ε₁) {η : ℝ} (hη : 0 < η)
    (hR3 : 3 * (6 * (l : ℝ) * t) ≤ R₀)
    (hρ : 3 / 2 * (6 * (l : ℝ) * t) < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (h6 : 6 * (6 * (l : ℝ) * t) ≤ 1)
    (h85 : 85 * ((2 * m₀ + 2 : ℕ) : ℝ) * (6 * (l : ℝ) * t) ≤ 1) :
    Compares F t (768 * C * shell δ) (newShare δ C ε₁ η h t m₀ l) (smallShare δ C ε₁ η h t m₀ k l)
      (768 * C * shell δ * exchangeError K l ηe ηb) (3 * l) ((K + 1) * l) := by
  classical
  intro v lo hi U U' hlo hhi hU hU' hch
  have hl0 : 0 < l := by omega
  have hN : ∀ μ, 2 * (2 * m₀ + 2 + k) + 2 < N μ := by
    intro μ
    have h1 := T.eight μ
    have h2 : 16 * l ≤ 2 * (2 * mt μ) * l := Nat.mul_le_mul_right l (by omega)
    rw [T.sides μ] at h2
    omega
  have hFv : ∀ V, F (movedBy v V) = F V := by
    intro V
    have h1 := hF.move (fun _ ↦ true) v V
    rw [← moveBy_eq_isoMap, pullBack_moveBy] at h1
    exact h1
  have hch' : ∀ z ν, movedBy v U' (z, ν) ≠ movedBy v U (z, ν) →
      z ∈ placeBox (0 : Site4D N) lo hi :=
    fun z ν h1 ↦ mem_placeBox_add.mp (hch (z + v) ν h1)
  -- the moves that see the region, and the sites that they read
  obtain ⟨J, hJd⟩ : ∃ J : Finset ((Fin 4 → Bool) × Site4D N), ∀ p, p ∈ J ↔
      ∃ a : Fin 4 → ℕ, (∀ μ, a μ < 2 * m₀ + 2) ∧ onSites (isoMap p.1 p.2) (pt 0 a) ∈
        placeBox (0 : Site4D N) (lo - (2 * m₀ + 2 + k + 1)) (hi + (2 * m₀ + 2 + k + 1)) :=
    ⟨univ.filter fun p ↦ ∃ a : Fin 4 → ℕ, (∀ μ, a μ < 2 * m₀ + 2) ∧
      onSites (isoMap p.1 p.2) (pt 0 a) ∈
        placeBox (0 : Site4D N) (lo - (2 * m₀ + 2 + k + 1)) (hi + (2 * m₀ + 2 + k + 1)),
      fun p ↦ mem_filter.trans (and_iff_right (mem_univ p))⟩
  obtain ⟨B, hBd⟩ : ∃ B : Finset (Site4D N), ∀ z, z ∈ B ↔ z ∈ placeBox (0 : Site4D N)
      (lo - (2 * m₀ + 2 + k + 1) - (2 * m₀ + 2)) (hi + (2 * m₀ + 2 + k + 1) + (2 * m₀ + 2)) :=
    ⟨univ.filter fun z ↦ z ∈ placeBox (0 : Site4D N)
      (lo - (2 * m₀ + 2 + k + 1) - (2 * m₀ + 2)) (hi + (2 * m₀ + 2 + k + 1) + (2 * m₀ + 2)),
      fun z ↦ mem_filter.trans (and_iff_right (mem_univ z))⟩
  have hin : ∀ z ν, movedBy v U' (z, ν) ≠ movedBy v U (z, ν) →
      z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
        shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1) := fun z ν h1 ↦
    inner_of_place (by omega) (by omega) (hch' z ν h1) ν
  have hP₁ : ∀ P ∈ boxPlaqs (0 : Site4D N) lo hi,
      around (2 * m₀ + 2 + k) P.1 ⊆ heightBox N ((K + 1) * l) := fun P hP ↦
    around_subset (by omega) (by omega) (mem_boxPlaqs.mp hP)
  have hJ : ∀ P ∈ boxPlaqs (0 : Site4D N) lo hi,
      nearMoves (2 * m₀ + 2) (2 * m₀ + 2 + k) P ⊆ J := by
    intro P hP p hp
    have h1 := (mem_filter.mp hp).2 (fun _ ↦ 0) fun _ ↦ Nat.succ_pos _
    exact (hJd p).mpr ⟨fun _ ↦ 0, fun _ ↦ Nat.succ_pos _,
      mem_of_within (by omega) (mem_boxPlaqs.mp hP) (within_around h1)⟩
  have hJ' : ∀ p, p ∉ J → ∀ e ∈ boxSet (0 : Site4D N) (2 * m₀ + 2),
      movedBy v U (movedLink p.1 p.2 e) = movedBy v U' (movedLink p.1 p.2 e) := by
    intro p hp e he
    by_contra hne
    obtain ⟨a, ha, h1⟩ := movedLink_place p.1 p.2 he
    have h2 := hch' (movedLink p.1 p.2 e).1 (movedLink p.1 p.2 e).2 fun h3 ↦ hne h3.symm
    rw [h1] at h2
    exact hp ((hJd p).mpr
      ⟨a, ha, placeBox_mono (Nat.sub_le _ _) (Nat.le_add_right _ _) h2⟩)
  have hB : ∀ p ∈ J, ∀ a : Fin 4 → ℕ, (∀ μ, a μ < 2 * m₀ + 2) →
      onSites (isoMap p.1 p.2) (pt 0 a) ∈ B := by
    intro p hp a ha
    obtain ⟨b, hb, h1⟩ := (hJd p).mp hp
    exact (hBd _).mpr (mem_of_within (by omega) h1 fun κ ↦ within_moved p.1 p.2 (hb κ) (ha κ))
  have hS : ∀ (p : Plaquette4D N) z ν, movedBy v U' (z, ν) ≠ movedBy v U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) →
        p ∈ boxPlaqs (0 : Site4D N) (lo - 3 * l) (hi + 3 * l) := fun p z ν h1 h2 ↦
    mem_boxPlaqs.mpr (placeBox_mono (by omega) (by omega)
      (mem_of_within (by omega) (hch' z ν h1) h2))
  have hS₁ : ∀ P ∈ boxPlaqs (0 : Site4D N) lo hi, ∀ P',
      squaresIn (around (2 * m₀ + 2 + k) P.1) P' →
        P' ∈ boxPlaqs (0 : Site4D N) (lo - 3 * l) (hi + 3 * l) := fun P hP P' h1 ↦
    mem_boxPlaqs.mpr (placeBox_mono (by omega) (by omega)
      (mem_of_within (by omega) (mem_boxPlaqs.mp hP) (within_around h1.1)))
  have hS₂ : ∀ P : Plaquette4D N, P.1 ∈ B →
      P ∈ boxPlaqs (0 : Site4D N) (lo - 3 * l) (hi + 3 * l) := fun P h1 ↦
    mem_boxPlaqs.mpr (placeBox_mono (by omega) (by omega) ((hBd _).mp h1))
  have main : energyIn (movedBy v U) 0 lo hi ≤
      768 * C * shell δ * (F (movedBy v U) - F (movedBy v U')) +
        smallShare δ C ε₁ η h t m₀ k l *
          energyIn (movedBy v U) 0 (lo - 3 * l) (hi + 3 * l) +
        newShare δ C ε₁ η h t m₀ l * energyIn (movedBy v U') 0 (lo - 3 * l) (hi + 3 * l) +
        768 * C * shell δ * exchangeError K l ηe ηb :=
    energy_le_drop_of_forms hF.forms hδ hN h0 hηe hD hl T hF.link hF.box hF.gauge hF.move hR hh0
      hF.smooth hF.rows hε₁ hη hF.near hR3 hρ h6 h85 (cleanOn_movedBy hU) (cleanOn_movedBy hU')
      hin hP₁ hJ hJ' hB hS hS₁ hS₂
  rw [energyIn_movedBy, energyIn_movedBy, energyIn_movedBy, hFv, hFv] at main
  exact main

end Compare

end

end Aperanton.TheActionOfALevelComparesCleanFieldsInABoxAnywhereOnTheTorus4D
