/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
/-!
# The energy of a clean field in a region is paid by the drop of the action of a level

Namespace `Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D`.

## What it binds

A real function `F` of the link fields of SU(2) on a torus, the action of a level. It is unchanged
by gauge transformations and by the moves of the torus, and it has the two exchanges `LinkExchange`
and `BoxExchange`: a change of one link, or of the links of a box, reads the field farther than `D`
places by at most a small number. `moveSum (boxSquares w c)` is the sum over all moves of the
squares of weighted sums of the links of one box: the quadratic part of the action. `SmallNearUnit`
says that at the fields near the unit field the action differs from it by at most `H` times the
square of the size of the field for each link. `U` and `U'` are two fields that are `t`-clean on a
box and equal off its inner part.

## What it proves

1. `abs_rest_sub_le`: WHAT THE ACTION IS BESIDE ITS SUM OF SQUARES changes between `U` and `U'` by
   at most `26244 l ^ 4 H` times the energies near the change, and the errors of the exchanges.
2. `energy_le_drop`: THE ENERGY OF `U` ON A SET OF PLAQUETTES is at most `4 C` times the drop
   `F U - F U'`, a small part of the energy of `U` near the region, a number times the energy of
   `U'` near the region, and the errors of the exchanges.

## The proof

The difference of the action and of its sum of squares has all the invariances of the action, and
both exchanges with the same errors, because the sum of squares reads one box at a time. So it
changes little by the comparison over tiles (set 1222tf). The change of the sum of squares is the
sum over the moves that read a changed link: the squares of `U` pay its energy (set 1222tn), and
those of `U'` are at most its energy (set 1222tk).

## The row

This is the comparison (P1) of the actions of two clean fields that agree off a region. The lemma of
growth for the chance of a rough place at the next level reads the energy of a field in a cube
through the action it would save by a filling, and it asks for constants that see neither the cube
nor the side of the block.

## The constants at the values the hypotheses force

`C` and `∑ mass ^ 2` are absolute numbers, because the weights of the chain above a level fall at an
absolute rate. `errNumber` and `H l ^ 4` are powers of the logarithm of the side times a power of
`t`, or times `κ ^ (- 1 / 4)`: small for clean fields. The errors of the exchanges are below every
power of the coupling, against a volume that is a power of the logarithm.

## The controls

`U = U'`: the drop is zero and the energy of the same field stands on both sides. The forged claim
leaves out the energy of the second field: exchange the two fields.

## The field it works towards

The chance of a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the
second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`abs_rest_sub_le`; `exchangeError`; `energy_le_drop`.

## The domain of the statements

Every torus in four dimensions whose sides fit the tiles of the box, with more than `2 m + 2` sites
a side; every function with the two exchanges and the invariances; every two clean fields of SU(2)
that agree off the inner part of the box.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt quatHom
  twoSided_quatHom)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D

/-! ## Section 1. An action less its sum of squares -/

section Rest

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n l K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ} {F : (Link4D N → SU2Group) → ℝ} {t η η' H : ℝ}
  {D : ℕ} {U U' : Link4D N → SU2Group}

/-- **WHAT AN ACTION IS BESIDE ITS SUM OF SQUARES CHANGES LITTLE** between two clean fields that
    agree off the inner part of a box: by a small number times the energies near the change, and the
    errors of its exchanges. -/
theorem abs_rest_sub_le (hc : Inside c) (h0 : 0 ≤ t) (hη : 0 ≤ η) (hH : 0 ≤ H) (hD : n + 1 ≤ D)
    (hl : D + 1 ≤ l) (T : TileNumbers N l K mt r)
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D η F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) η' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    (hs : SmallNearUnit (offOne quatHom) (fun V ↦ F V - moveSum (boxSquares w c) V) H (6 * l) t)
    (hU : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {S : Finset (Plaquette4D N)}
    (hS : ∀ (p : Plaquette4D N) z ν, U' (z, ν) ≠ U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) → p ∈ S) :
    |F U' - moveSum (boxSquares w c) U' - (F U - moveSum (boxSquares w c) U)| ≤
      26244 * (l : ℝ) ^ 4 * H * ∑ p ∈ S, (‖dev (plaquetteHolonomy4D U p)‖ ^ 2 +
        ‖dev (plaquetteHolonomy4D U' p)‖ ^ 2) +
      320 * ((4 * (K : ℝ) ^ 2 + 1) * ((K + 2) * l)) * ((K + 1) * l) ^ 4 * η + η' := by
  have tight := tight_boxSet (0 : Site4D N) n
  have reads := boxSquares_reads (N := N) (w := w) hc
  have k1 : LinkExchange (offOne quatHom) (t + 4 * t) D η
      fun V ↦ F V - moveSum (boxSquares w c) V := by
    have h := linkExchange_sub hF (linkExchange_mono hD le_rfl
      (linkExchange_moveSum (δ := offOne quatHom) tight reads (t + 4 * t)))
    rwa [add_zero] at h
  have k2 : BoxExchange (offOne quatHom) t D ((K + 1) * l) η'
      fun V ↦ F V - moveSum (boxSquares w c) V := by
    have h := boxExchange_sub hF' (boxExchange_mono hD le_rfl
      (boxExchange_moveSum (δ := offOne quatHom) tight reads t ((K + 1) * l)))
    rwa [add_zero] at h
  refine abs_sub_le_energy (Φ := fun V ↦ F V - moveSum (boxSquares w c) V) twoSided_quatHom h0 hη
    hH hl T k1 k2 (fun g V ↦ ?_) (fun v V ↦ ?_) (fun σ v V ↦ ?_) hs hU hU' hin hS
  · rw [hg, moveSum_gauge (E := boxSquares w c) fun g V ↦ boxSquares_gauge g V]
  · rw [moveSum_moveBy, moveBy_eq_isoMap, hiso]
  · rw [hiso, moveSum_isoMap]

end Rest

/-! ## Section 2. The energy of a clean field by the drop of the action -/

section Drop

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n m l K : ℕ} {mt r : Fin 4 → ℕ} {α : Type*}
  [Fintype α] {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} {F : (Link4D N → SU2Group) → ℝ}
  {t η η' H τ W C : ℝ} {D : ℕ} {U U' : Link4D N → SU2Group}

/-- The errors of the two exchanges of the action. -/
def exchangeError (K l : ℕ) (η η' : ℝ) : ℝ :=
  320 * ((4 * (K : ℝ) ^ 2 + 1) * ((K + 2) * l)) * ((K + 1) * l) ^ 4 * η + η'

/-- **THE ENERGY OF A CLEAN FIELD IN A REGION BY THE DROP OF THE ACTION.** Let `F` be an action with
    the two exchanges, unchanged by gauge transformations and by the moves of the torus, that is
    near its sum of squares at the fields near the unit field. Let `U` and `U'` be clean in a box
    and equal off its inner part. Then the energy of `U` on a set `P₁` of plaquettes is at most
    `4 C` times the drop `F U - F U'`, a small part of the energy of `U` near the region, and a
    number times the energy of `U'` near the region, up to the errors of the exchanges. -/
theorem energy_le_drop (hc : Inside c) (h0 : 0 ≤ t) (hη : 0 ≤ η) (hH : 0 ≤ H) (hD : n + 1 ≤ D)
    (hl : D + 1 ≤ l) (T : TileNumbers N l K mt r)
    (hF : LinkExchange (offOne quatHom) (t + 4 * t) D η F)
    (hF' : BoxExchange (offOne quatHom) t D ((K + 1) * l) η' F)
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, F (pullBack (isoMap σ v) V) = F V)
    (hs : SmallNearUnit (offOne quatHom) (fun V ↦ F V - moveSum (boxSquares w c) V) H (6 * l) t)
    (hω : ∀ P p a, 0 ≤ ω P p a) (hτ : 0 ≤ τ)
    (hsee : ∀ P, SeesPlaquette w c (ω P) (nearMoves n m P) τ P) (hN : ∀ κ, 2 * m + 2 < N κ)
    (hU : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne quatHom) t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {P₁ S : Finset (Plaquette4D N)}
    {J : Finset ((Fin 4 → Bool) × Site4D N)} {B : Finset (Site4D N)}
    (hP₁ : ∀ P ∈ P₁, around m P.1 ⊆ heightBox N ((K + 1) * l))
    (hJ : ∀ P ∈ P₁, nearMoves n m P ⊆ J)
    (hJ' : ∀ p, p ∉ J → ∀ e ∈ boxSet (0 : Site4D N) n,
      U (movedLink p.1 p.2 e) = U' (movedLink p.1 p.2 e))
    (hB : ∀ p ∈ J, ∀ a : Fin 4 → ℕ, (∀ μ, a μ < n) → onSites (isoMap p.1 p.2) (pt 0 a) ∈ B)
    (hS : ∀ (p : Plaquette4D N) z ν, U' (z, ν) ≠ U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) → p ∈ S)
    (hS₁ : ∀ P ∈ P₁, ∀ P', squaresIn (around m P.1) P' → P' ∈ S)
    (hS₂ : ∀ P : Plaquette4D N, P.1 ∈ B → P ∈ S) (hC0 : 0 ≤ C)
    (hC : ∀ p a, ∑ P ∈ P₁, ω P p a ≤ C) (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W) :
    ∑ P ∈ P₁, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 ≤
      4 * C * (F U - F U') +
        (errNumber n m W τ t * (6 * (2 * m + 2) ^ 4) + 4 * C * (26244 * (l : ℝ) ^ 4 * H)) *
          ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 +
        4 * C * (64 * (∑ a, mass (w a) (c a) ^ 2) + 26244 * (l : ℝ) ^ 4 * H) *
          ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U' P)‖ ^ 2 +
        4 * C * exchangeError K l η η' := by
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U P)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = ∑ P ∈ S, ‖dev (plaquetteHolonomy4D U' P)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ a, mass (w a) (c a) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  -- what is left of the action
  have h1 := abs_rest_sub_le hc h0 hη hH hD hl T hF hF' hg hiso hs hU hU' hin hS
  rw [sum_add_distrib, ← hE, ← hE'] at h1
  -- the squares of the moves of `J`
  have h2 := moveSum_sub_eq (boxSquares_reads (w := w) hc) hJ'
  rw [sum_sub_distrib] at h2
  have h3 := energy_le_squares hc hω hτ hsee hN h0 (fun P hP ↦ cleanOn_mono (hP₁ P hP) hU) hS₁ hJ
    hC hW0 hW
  rw [← hE] at h3
  have h4 := sum_boxSquares_le (w := w) hc U' hB
  have h5 : ∑ P ∈ B ×ˢ (univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
      ‖dev (plaquetteHolonomy4D U' P)‖ ^ 2 ≤ E' := by
    rw [hE']
    exact sum_le_sum_of_subset_of_nonneg (fun P hP ↦ hS₂ P (mem_product.mp hP).1)
      fun _ _ _ ↦ sq_nonneg _
  rw [← hM] at h4 ⊢
  rw [← hE, ← hE']
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ∑ p ∈ J, boxSquares w c (pullBack (isoMap p.1 p.2) U') := ⟨_, rfl⟩
  rw [← hQ, ← hQ'] at h2
  rw [← hQ] at h3
  rw [← hQ'] at h4
  have h6 : Q' ≤ 64 * M * E' := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have h7 : Q ≤ F U - F U' + 26244 * (l : ℝ) ^ 4 * H * (E + E') + exchangeError K l η η' +
      64 * M * E' := by
    have h8 := (abs_le.mp h1).2
    unfold exchangeError
    linarith only [h2, h6, h8]
  obtain ⟨X, hX⟩ : ∃ X, X = 26244 * (l : ℝ) ^ 4 * H := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = errNumber n m W τ t * (6 * (2 * (m : ℝ) + 2) ^ 4) := ⟨_, rfl⟩
  rw [← hX] at h7 ⊢
  rw [← hY] at h3 ⊢
  have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC0)
  linarith only [h3, h9]

end Drop

end

end Aperanton.TheEnergyOfACleanFieldInARegionIsPaidByTheDropOfTheActionOfALevel4D
