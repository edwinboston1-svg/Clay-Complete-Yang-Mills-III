/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
import Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D
/-!
# A torus field read on the lattice, and the energy of one coarse site of a block step

Namespace `Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D`.

## What it binds

`cornerEnergy`, `stepMean`, `noise`, `cubeLinks`, `blockWeight`, `coarseOf`, `NearBlock` of a block
step of SU(2) with frames (roots 2964 and 2966); `defect`, `run`, `shiftField` and `Field4`, the
fields of unit quaternions on the links of `ℤ⁴` of roots 2907, 2911 and 2978; the places `pt`,
`boxN` of the torus and the bounds of the module
`AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D`.

## What it proves

1. `Reads`, `fieldAt`, `exists_reads`: A FIELD OF SU(2) ON THE TORUS AND ITS READING ON THE LATTICE
   from a site and a place. `reads_cell`, `reads_run`: plaquettes and straight lines of the one are
   those of the other; every field of unit quaternions is the reading of a field of SU(2).
2. `sum_comp_le`, `sum_near_le`, `sum_cubes_le`: the cubes of side `3 L` of a set of coarse places
   use every fine place at most `81` times.
3. `siteEnergy`: THE ENERGY OF ONE COARSE SITE OF A STEP. The sum of three terms: the squares of the
   plaquettes of its block, `α₁` times the noise of its four links, and `α₂ / L ^ 2` times the
   energy of its frames above the least one that the fine field allows. `siteEnergy_le`: it is at
   most `(64 + 8 α₁ + 1296 α₂) L ^ 4` for every field and all frames. `siteEnergy_congr`: it reads
   the fine field near its block, the frames of its site and the frames of the four next sites, and
   it is the same for two pairs that agree there.
4. `linkCost`: the mean of the squares of the distances of the framed lines of a coarse link from
   its value, with the energies of the frames of its two ends over `L ^ 2`. `sum_linkCost_le`: THE
   LINKS NEAR A WALL ARE PAID BY THE ENERGIES THERE. The costs of the links from a set of coarse
   places add up to at most `9307872 + 2 / α₁ + 1064 / α₂` times the energies of the sites near the
   set.

## The proof

The energy of the frames of a site is its part above the least one and the least one, and the least
one is at most `108 L ^ 2` times the squares of the plaquettes of the cube (`su2_exists_corner_le`).
The lines of a link are within twice its noise and `132 / L ^ 2` times the energies of the frames of
its ends (`su2_line_spread_le`). A coarse site is an end of at most eight links, and a fine place
lies in at most `81` cubes.

## The row

Root 2966 bounds a coarse plaquette by the noise of its sides and the frames of its corners. The
statements here go the other way round: from the energy of the sites to the single lines and frames,
which a new pair of field and frames must meet at the wall of a window. The reading on `ℤ⁴` carries
the graded meshes of roots 2911, 2978 and 2979 to the torus.

## The constants at the values the hypotheses force

`9307872 = 1064 · 108 · 81`. In a step with the weight `κ` of the plaquettes and of the links and
the weight `m₀` of the frames, `κ / L ^ 2 ≤ m₀ ≤ κ`, the numbers are `α₁ = 2` and
`α₂ = L ^ 2 m₀ / κ`, which is at least one. AGAINST THE QUANTITY IT STANDS BESIDE: for all of these
the constant is below `10 ^ 7`, with no factor of `L`, and it multiplies the energy of the layer
near the wall.

## The controls

The field one with the frames one and the coarse field one: every energy and every cost is zero.
`α₁ = 0` is outside: a coarse link far from the mean of its lines costs in `linkCost` what no
plaquette and no frame pays. The forged claim leaves the condition on the frames of the next sites
out of `siteEnergy_congr`: the noise of a link reads the frames at its far end.

## The field it works towards

The energy of a new pair of field and frames in a window of a block step, paid at the wall of the
window by the old one; with it the statement that a pair which no change in a window can improve has
the energy of its coarse field, for the chance of a rough place at every outside and the orders of
the annulus means (root 2371) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`quat_injective`; `intAt`; `intAt_injective`; `intAt_update`; `intAt_succ`; `Reads`;
`cell_eq_norm_sub`; `reads_cell`; `reads_run`; `exists_reads`; `reads_link_eq`; `fieldAt`;
`unit_fieldAt`; `reads_fieldAt`; `shiftField_fieldAt`; `pt_rel`; `rel_lt`; `sum_comp_le`;
`mem_block`; `places`; `mem_places`; `sum_places`; `near_of_mem_cube`; `sum_near_le`;
`sum_cubes_le`; `blockPlaq`; `siteNoise`; `leastCorner`; `frameExcess`; `siteEnergy`;
`blockPlaq_nonneg`; `siteNoise_nonneg`; `cornerEnergy_nonneg`; `leastCorner_nonneg`;
`leastCorner_le`; `frameExcess_nonneg`; `frameExcess_le`; `siteEnergy_nonneg`; `block_injOn`;
`blockPlaq_pt`; `corner_le_excess`; `cell_le_two`; `norm_stepMean_le`; `siteEnergy_le`;
`nearBlock_pt`; `exists_place_of_block`; `update_lt_two_mul`; `blockPlaq_congr`; `stepMean_congr`;
`frameExcess_congr`; `siteEnergy_congr`; `exists_place_near`; `lineSpread`; `linkCost`;
`lineSpread_nonneg`; `linkCost_nonneg`; `linkCost_le`; `sum_linkCost_le`.

## The domain of the statements

SU(2) in four dimensions; every `L ≥ 1`, every torus with the sides `L * Nc μ`, coarse places with
room for their cubes, every fine field, all frames, every coarse field, `α₁`, `α₂` nonnegative or
positive as stated.
-/

set_option autoImplicit false

namespace Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs (su2OfPair su2_eq_su2OfPair su2_col0_normSq_sum)
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D (coordinate coordinate_pair)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne offOne_nonneg cell cell_nonneg squareHol squareHol_one)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat chi_entry)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq quat_inv
  norm_mul_inv_inv_sub_one)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField defect next run run_succ up
  up_self up_ne)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 shiftField)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D

/-! ## Section 1. A field of the torus read on the lattice -/

section Reading

variable {N : Fin 4 → ℕ}

/-- **(1) `quat_injective`.** An element of SU(2) is given by its quaternion. -/
theorem quat_injective : Function.Injective (quat : SU2Group → ℍ) := by
  have key : ∀ u : SU2Group, (u.1.1 0 0).re = (quat u).re ∧ (u.1.1 0 0).im = -(quat u).imK ∧
      (u.1.1 1 0).re = (quat u).imJ ∧ (u.1.1 1 0).im = -(quat u).imI := by
    intro u
    obtain ⟨h0, h1, h2⟩ := coordinate_pair (u.1.1 0 0) (u.1.1 1 0) (su2_col0_normSq_sum u)
    rw [← su2_eq_su2OfPair u] at h0 h1 h2
    have e0 : (quat u).re = charPlaq SU2Group su2FundRep u / 2 := rfl
    have e1 : (quat u).imI = -(coordinate 0 u / 2) := rfl
    have e2 : (quat u).imJ = -(coordinate 1 u / 2) := rfl
    have e3 : (quat u).imK = -(coordinate 2 u / 2) := rfl
    have e4 := chi_entry u
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have pair : ∀ (a b a' b' : ℂ) (h : Complex.normSq a + Complex.normSq b = 1)
      (h' : Complex.normSq a' + Complex.normSq b' = 1), a = a' → b = b' →
      su2OfPair a b h = su2OfPair a' b' h' := by
    rintro a b _ _ h h' rfl rfl
    rfl
  intro g g' h
  obtain ⟨a0, a1, a2, a3⟩ := key g
  obtain ⟨b0, b1, b2, b3⟩ := key g'
  rw [← h] at b0 b1 b2 b3
  exact (su2_eq_su2OfPair g).trans ((pair _ _ _ _ _ _
    (Complex.ext (a0.trans b0.symm) (a1.trans b1.symm))
    (Complex.ext (a2.trans b2.symm) (a3.trans b3.symm))).trans (su2_eq_su2OfPair g').symm)

/-- **(1) `intAt`.** The place `a` read from the place `b` of the lattice. -/
def intAt (a : Fin 4 → ℕ) (b : Fin 4 → ℤ) : Fin 4 → ℤ := fun i ↦ (a i : ℤ) - b i

theorem intAt_injective (b : Fin 4 → ℤ) : Function.Injective fun a ↦ intAt a b := fun a a' h ↦
  funext fun i ↦ by
    have h1 : (a i : ℤ) - b i = (a' i : ℤ) - b i := congrFun h i
    omega

theorem intAt_update (a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (κ : Fin 4) (n : ℕ) :
    intAt (Function.update a κ (a κ + n)) b = up (intAt a b) κ n := by
  funext i
  by_cases h : i = κ
  · subst h
    rw [up_self]
    change ((Function.update a i (a i + n) i : ℕ) : ℤ) - b i = (a i : ℤ) - b i + n
    rw [Function.update_self]
    push_cast
    ring
  · rw [up_ne _ _ h]
    change ((Function.update a κ (a κ + n) i : ℕ) : ℤ) - b i = (a i : ℤ) - b i
    rw [Function.update_of_ne h]

theorem intAt_succ (a : Fin 4 → ℕ) (b : Fin 4 → ℤ) (κ : Fin 4) :
    intAt (Function.update a κ (a κ + 1)) b = next (intAt a b) κ := by
  rw [intAt_update]
  unfold up next
  rw [Nat.cast_one]

/-- **(1) `Reads`.** The field `U` of the torus, read from the site `x₀` moved by `b`, is the field
    `W` of unit quaternions on the lattice. -/
def Reads (x₀ : Site4D N) (b : Fin 4 → ℤ) (U : Link4D N → SU2Group) (W : Field4) : Prop :=
  ∀ a : Fin 4 → ℕ, (∀ μ, a μ < N μ) → ∀ μ, quat (U (pt x₀ a, μ)) = W (intAt a b) μ

variable {x₀ : Site4D N} {b : Fin 4 → ℤ} {U U' : Link4D N → SU2Group} {W W' : Field4}

/-- **(1) `cell_eq_norm_sub`.** A plaquette of a field of SU(2) as the distance of the two ways to
    the opposite corner. -/
theorem cell_eq_norm_sub (U : Link4D N → SU2Group) (x : Site4D N) (κ i : Fin 4) :
    cell quatHom U x κ i = ‖quat (U (x, κ)) * quat (U (shiftSite4D x κ, i)) -
      quat (U (x, i)) * quat (U (shiftSite4D x i, κ))‖ := by
  have h1 : quatHom (U (x, κ) * U (shiftSite4D x κ, i) * (U (shiftSite4D x i, κ))⁻¹ *
      (U (x, i))⁻¹) = quat (U (x, κ)) * quat (U (shiftSite4D x κ, i)) *
        (quat (U (shiftSite4D x i, κ)))⁻¹ * (quat (U (x, i)))⁻¹ := by
    rw [map_mul, map_mul, map_mul, ← quat_inv, ← quat_inv]
    rfl
  unfold cell offOne
  rw [squareHol_one, h1, norm_mul_inv_inv_sub_one (norm_quat _) (norm_quat _)]

/-- **(1) `reads_cell`.** A plaquette of the torus is a plaquette of the reading. -/
theorem reads_cell (h : Reads x₀ b U W) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < N μ) {κ i : Fin 4}
    (hκ : a κ + 1 < N κ) (hi : a i + 1 < N i) :
    cell quatHom U (pt x₀ a) κ i = defect W (intAt a b) κ i := by
  rw [cell_eq_norm_sub, shift_pt, shift_pt, h a ha κ, h a ha i, h _ (update_succ_lt ha hκ),
    h _ (update_succ_lt ha hi), intAt_succ, intAt_succ]
  rfl

/-- **(1) `reads_run`.** A straight line of the torus is a run of the reading. -/
theorem reads_run (h : Reads x₀ b U W) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < N μ) (ν : Fin 4) (n : ℕ)
    (hn : a ν + n ≤ N ν) : quat (axisHol U (pt x₀ a) ν n) = run W (intAt a b) ν n := by
  induction n with
  | zero =>
    rw [axisHol_zero, quat_one]
    rfl
  | succ n ih =>
    have h1 : ∀ μ, Function.update a ν (a ν + n) μ < N μ := fun μ ↦ by
      by_cases hμ : μ = ν
      · subst hμ
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hμ]
        exact ha μ
    rw [axisHol_succ, quat_mul, ih (by omega), along_pt, h _ h1, intAt_update, run_succ]

/-- **(1) `exists_reads`.** Every field of unit quaternions is the reading of a field of SU(2). -/
theorem exists_reads (x₀ : Site4D N) (b : Fin 4 → ℤ) (hW : UnitField W) :
    ∃ U : Link4D N → SU2Group, Reads x₀ b U W := by
  choose g hg using fun e : Link4D N ↦ exists_quat_eq (hW (intAt (rel x₀ e.1) b) e.2)
  refine ⟨g, fun a ha μ ↦ ?_⟩
  have h1 : quat (g (pt x₀ a, μ)) = W (intAt (rel x₀ (pt x₀ a)) b) μ := hg (pt x₀ a, μ)
  rwa [rel_pt x₀ ha] at h1

/-- Two fields agree on a link on which their readings do. -/
theorem reads_link_eq (h : Reads x₀ b U W) (h' : Reads x₀ b U' W') {a : Fin 4 → ℕ}
    (ha : ∀ μ, a μ < N μ) {μ : Fin 4} (he : W' (intAt a b) μ = W (intAt a b) μ) :
    U' (pt x₀ a, μ) = U (pt x₀ a, μ) :=
  quat_injective (by rw [h' a ha μ, h a ha μ, he])

/-- **(1) `fieldAt`.** The reading of a field of the torus from the site `x₀` moved by `b`. -/
def fieldAt (x₀ : Site4D N) (b : Fin 4 → ℤ) (U : Link4D N → SU2Group) : Field4 := fun x μ ↦
  quat (U (fun i ↦ x₀ i + ((x i + b i : ℤ) : ZMod (N i)), μ))

theorem unit_fieldAt (x₀ : Site4D N) (b : Fin 4 → ℤ) (U : Link4D N → SU2Group) :
    UnitField (fieldAt x₀ b U) := fun _ _ ↦ norm_quat _

theorem reads_fieldAt (x₀ : Site4D N) (b : Fin 4 → ℤ) (U : Link4D N → SU2Group) :
    Reads x₀ b U (fieldAt x₀ b U) := fun a _ μ ↦ by
  have h1 : (fun i ↦ x₀ i + ((intAt a b i + b i : ℤ) : ZMod (N i))) = pt x₀ a :=
    funext fun i ↦ by
      change x₀ i + (((a i : ℤ) - b i + b i : ℤ) : ZMod (N i)) = x₀ i + (a i : ZMod (N i))
      rw [sub_add_cancel, Int.cast_natCast]
  change quat (U (pt x₀ a, μ)) =
    quat (U (fun i ↦ x₀ i + ((intAt a b i + b i : ℤ) : ZMod (N i)), μ))
  rw [h1]

theorem shiftField_fieldAt (x₀ : Site4D N) (b v : Fin 4 → ℤ) (U : Link4D N → SU2Group) :
    shiftField (fieldAt x₀ b U) v = fieldAt x₀ (b + v) U := by
  funext x μ
  have h1 : (fun i ↦ x₀ i + (((x + v) i + b i : ℤ) : ZMod (N i))) =
      fun i ↦ x₀ i + ((x i + (b + v) i : ℤ) : ZMod (N i)) := funext fun i ↦ by
    have h2 : (x + v) i + b i = x i + (b + v) i := by
      rw [Pi.add_apply, Pi.add_apply]
      ring
    rw [h2]
  change quat (U (fun i ↦ x₀ i + (((x + v) i + b i : ℤ) : ZMod (N i)), μ)) =
    quat (U (fun i ↦ x₀ i + ((x i + (b + v) i : ℤ) : ZMod (N i)), μ))
  rw [h1]

theorem pt_rel [∀ μ, NeZero (N μ)] (x₀ z : Site4D N) : pt x₀ (rel x₀ z) = z := funext fun μ ↦ by
  change x₀ μ + (((z μ - x₀ μ).val : ℕ) : ZMod (N μ)) = z μ
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

theorem rel_lt [∀ μ, NeZero (N μ)] (x₀ z : Site4D N) (μ : Fin 4) : rel x₀ z μ < N μ :=
  ZMod.val_lt _

end Reading

/-! ## Section 2. The places of blocks and cubes -/

section Places

variable {L : ℕ}

/-- A sum of a function of the values of `f` counts every value at most as often as it is taken. -/
theorem sum_comp_le {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β} (f : α → β)
    (n : ℕ) (hf : ∀ s ∈ S, f s ∈ B) (hn : ∀ b ∈ B, (S.filter fun s ↦ f s = b).card ≤ n)
    {g : β → ℝ} (hg : ∀ b ∈ B, 0 ≤ g b) : ∑ s ∈ S, g (f s) ≤ n * ∑ b ∈ B, g b := by
  rw [← Finset.sum_fiberwise_of_maps_to hf fun s ↦ g (f s), Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  have h1 : ∑ s ∈ S.filter (fun s ↦ f s = b), g (f s) =
      ∑ _s ∈ S.filter (fun s ↦ f s = b), g b :=
    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn b hb) (hg b hb)

theorem mem_block (hL : 0 < L) {c a : Fin 4 → ℕ} :
    a ∈ boxN (blockCorner L c) L ↔ ∀ μ, a μ / L = c μ := by
  rw [mem_boxN]
  refine forall_congr' fun μ ↦ ?_
  change L * c μ ≤ a μ ∧ a μ < L * c μ + L ↔ a μ / L = c μ
  constructor
  · rintro ⟨h1, h2⟩
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rwa [Nat.mul_comm]
    · rwa [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c μ)]
  · intro h
    rw [← h]
    have h1 := Nat.lt_mul_div_succ (a μ) hL
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact ⟨Nat.mul_div_le _ _, h1⟩

/-- **(2) `places`.** The places of the blocks of a set of coarse places. -/
def places (L : ℕ) (Y : Finset (Fin 4 → ℕ)) : Finset (Fin 4 → ℕ) :=
  Y.biUnion fun c ↦ boxN (blockCorner L c) L

theorem mem_places (hL : 0 < L) {Y : Finset (Fin 4 → ℕ)} {a : Fin 4 → ℕ} :
    a ∈ places L Y ↔ (fun μ ↦ a μ / L) ∈ Y := by
  unfold places
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, ha⟩
    have h1 : (fun μ ↦ a μ / L) = c := funext fun μ ↦ (mem_block hL).mp ha μ
    rwa [h1]
  · exact fun h ↦ ⟨_, h, (mem_block hL).mpr fun _ ↦ rfl⟩

theorem sum_places (hL : 0 < L) (Y : Finset (Fin 4 → ℕ)) (g : (Fin 4 → ℕ) → ℝ) :
    ∑ a ∈ places L Y, g a = ∑ c ∈ Y, ∑ a ∈ boxN (blockCorner L c) L, g a := by
  refine Finset.sum_biUnion fun c _ c' _ hne ↦ Finset.disjoint_left.mpr fun a h h' ↦ hne ?_
  exact funext fun μ ↦ ((mem_block hL).mp h μ).symm.trans ((mem_block hL).mp h' μ)

/-- The block of a place of a cube is the middle block of the cube or one of its neighbours. -/
theorem near_of_mem_cube (hL : 0 < L) {c a : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ)
    (ha : a ∈ boxN (cubeCorner L c) (3 * L)) (μ : Fin 4) :
    c μ ≤ a μ / L + 1 ∧ a μ / L ≤ c μ + 1 := by
  have h2 : L * (c μ - 1) ≤ a μ ∧ a μ < L * (c μ - 1) + 3 * L := mem_boxN.mp ha μ
  have h3 : c μ - 1 ≤ a μ / L := (Nat.le_div_iff_mul_le hL).mpr (by
    rw [Nat.mul_comm]
    exact h2.1)
  have h4 : a μ / L < c μ - 1 + 3 := (Nat.div_lt_iff_lt_mul hL).mpr (by
    rw [Nat.add_mul, Nat.mul_comm (c μ - 1)]
    exact h2.2)
  have h5 := hc μ
  omega

/-- **(2) `sum_near_le`.** Sums over parts of the cubes of a set of coarse places, read by one
    injective map of the places, use every value at most `81` times. -/
theorem sum_near_le (hL : 0 < L) {Z : Finset (Fin 4 → ℕ)} (hZ : ∀ c ∈ Z, ∀ μ, 1 ≤ c μ)
    {β : Type*} {φ : (Fin 4 → ℕ) → β} (hφ : Function.Injective φ)
    {S : (Fin 4 → ℕ) → Finset (Fin 4 → ℕ)}
    (hS : ∀ c ∈ Z, S c ⊆ boxN (cubeCorner L c) (3 * L)) {B : Finset β}
    (hB : ∀ c ∈ Z, ∀ a ∈ S c, φ a ∈ B) {g : β → ℝ} (hg : ∀ b ∈ B, 0 ≤ g b) :
    ∑ c ∈ Z, ∑ a ∈ S c, g (φ a) ≤ 81 * ∑ b ∈ B, g b := by
  classical
  rw [Finset.sum_sigma' Z S fun _ a ↦ g (φ a)]
  refine (sum_comp_le (S := Z.sigma S) (fun p ↦ φ p.2) 81 (fun p hp ↦ ?_) (fun b _ ↦ ?_)
    hg).trans (le_of_eq (by norm_num))
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    exact hB _ h1 _ h2
  · rcases ((Z.sigma S).filter fun p ↦ φ p.2 = b).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · rw [h0]
      exact Nat.zero_le _
    · have h3 : ∀ p ∈ (Z.sigma S).filter fun p ↦ φ p.2 = b, p.2 = p₀.2 := fun p hp ↦
        hφ ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp₀).2.symm)
      refine (Finset.card_le_card_of_injOn (fun p ↦ p.1) (t := Fintype.piFinset fun μ ↦
        Finset.Icc (p₀.2 μ / L - 1) (p₀.2 μ / L + 1)) (fun p hp ↦ ?_)
          fun p hp p' hp' h ↦ ?_).trans ?_
      · have hp1 := Finset.mem_coe.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp hp1).1
        refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun μ ↦ Finset.mem_Icc.mpr ?_)
        have h4 := near_of_mem_cube hL (hZ _ h1) (hS _ h1 h2) μ
        rw [h3 p hp1] at h4
        have h5 := hZ _ h1 μ
        change p₀.2 μ / L - 1 ≤ p.1 μ ∧ p.1 μ ≤ p₀.2 μ / L + 1
        omega
      · exact Sigma.ext h (heq_of_eq ((h3 p (Finset.mem_coe.mp hp)).trans
          (h3 p' (Finset.mem_coe.mp hp')).symm))
      · rw [Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ 3 fun μ _ ↦ ?_).trans (by
          rw [Finset.card_univ, Fintype.card_fin]
          norm_num)
        rw [Nat.card_Icc]
        omega

/-- **(2) `sum_cubes_le`.** The cubes of a set of coarse places use every place of the blocks near
    the set at most `81` times. -/
theorem sum_cubes_le (hL : 0 < L) {Z Y : Finset (Fin 4 → ℕ)} (hZ : ∀ c ∈ Z, ∀ μ, 1 ≤ c μ)
    (hY : ∀ c ∈ Z, ∀ c' : Fin 4 → ℕ, (∀ μ, c μ ≤ c' μ + 1 ∧ c' μ ≤ c μ + 1) → c' ∈ Y)
    {g : (Fin 4 → ℕ) → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ c ∈ Z, ∑ a ∈ boxN (cubeCorner L c) (3 * L), g a ≤
      81 * ∑ c ∈ Y, ∑ a ∈ boxN (blockCorner L c) L, g a := by
  rw [← sum_places hL]
  exact sum_near_le hL hZ (φ := id) Function.injective_id (fun _ _ ↦ subset_rfl)
    (fun c hc a ha ↦ (mem_places hL).mpr (hY c hc _ (near_of_mem_cube hL (hZ c hc) ha)))
    fun a _ ↦ hg a

end Places

/-! ## Section 3. The energy of one coarse site -/

section Energy

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(3) `blockPlaq`.** The sum of the squares of the plaquettes at the sites of the block of a
    coarse site, each plane in both orders. -/
def blockPlaq (L : ℕ) (U : Link4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y),
    ∑ κ, ∑ i, cell quatHom U z κ i ^ 2

/-- **(3) `siteNoise`.** The noise of the four coarse links from a coarse site. -/
def siteNoise (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y : Site4D Nc) : ℝ :=
  ∑ ν, noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν)))

/-- **(3) `leastCorner`.** The least energy that frames of a coarse site have over a fine field. -/
def leastCorner (L : ℕ) (U : Link4D Nf → SU2Group) (y : Site4D Nc) : ℝ :=
  ⨅ r : Site4D Nc × Site4D Nf → SU2Group, cornerEnergy (cubeLinks L) U r y

/-- **(3) `frameExcess`.** The energy of the frames of a coarse site above the least one. -/
def frameExcess (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : ℝ := cornerEnergy (cubeLinks L) U r y - leastCorner L U y

/-- **(3) `siteEnergy`.** THE ENERGY OF ONE COARSE SITE OF A STEP: the plaquettes of its block, `α₁`
    times the noise of its links, and `α₂ / L ^ 2` times the energy of its frames above the least
    one. -/
def siteEnergy (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) : ℝ :=
  blockPlaq L U y + α₁ * siteNoise L U r V y + α₂ * (frameExcess L U r y / (L : ℝ) ^ 2)

omit [∀ μ, NeZero (Nc μ)] in
theorem blockPlaq_nonneg (L : ℕ) (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ blockPlaq L U y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [∀ μ, NeZero (Nc μ)] in
theorem siteNoise_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y : Site4D Nc) :
    0 ≤ siteNoise L U r V y := Finset.sum_nonneg fun _ _ ↦ noise_nonneg (norm_quat _)

omit [∀ μ, NeZero (Nc μ)] in
theorem cornerEnergy_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ cornerEnergy (cubeLinks L) U r y := by
  rw [cornerEnergy_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [∀ μ, NeZero (Nc μ)] in
theorem leastCorner_nonneg (L : ℕ) (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    0 ≤ leastCorner L U y := Real.iInf_nonneg fun r ↦ cornerEnergy_nonneg L U r y

omit [∀ μ, NeZero (Nc μ)] in
theorem leastCorner_le (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : leastCorner L U y ≤ cornerEnergy (cubeLinks L) U r y :=
  ciInf_le ⟨0, by
    rintro _ ⟨r', rfl⟩
    exact cornerEnergy_nonneg L U r' y⟩ r

omit [∀ μ, NeZero (Nc μ)] in
theorem frameExcess_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : 0 ≤ frameExcess L U r y :=
  sub_nonneg.mpr (leastCorner_le L U r y)

omit [∀ μ, NeZero (Nc μ)] in
theorem frameExcess_le (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) : frameExcess L U r y ≤ cornerEnergy (cubeLinks L) U r y :=
  sub_le_self _ (leastCorner_nonneg L U y)

omit [∀ μ, NeZero (Nc μ)] in
theorem siteEnergy_nonneg {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (L : ℕ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y : Site4D Nc) : 0 ≤ siteEnergy α₁ α₂ L U r V y :=
  add_nonneg (add_nonneg (blockPlaq_nonneg L U y) (mul_nonneg h₁ (siteNoise_nonneg L U r V y)))
    (mul_nonneg h₂ (div_nonneg (frameExcess_nonneg L U r y) (sq_nonneg _)))

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The places of the block of a coarse place inside the torus are different sites. -/
theorem block_injOn (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {c : Fin 4 → ℕ}
    (hc : ∀ μ, c μ < Nc μ) : Set.InjOn (pt (blockBase L y₀ : Site4D Nf))
      (boxN (blockCorner L c) L : Set (Fin 4 → ℕ)) := fun a ha b hb h ↦ by
  have h3 : ∀ a ∈ boxN (blockCorner L c) L, ∀ μ, a μ < Nf μ := fun a ha μ ↦ by
    have h4 : L * c μ ≤ a μ ∧ a μ < L * c μ + L := mem_boxN.mp ha μ
    have h5 := Nat.mul_le_mul_left L (Nat.succ_le_of_lt (hc μ))
    rw [Nat.mul_succ] at h5
    rw [hNf μ]
    omega
  exact pt_inj (h3 a (Finset.mem_coe.mp ha)) (h3 b (Finset.mem_coe.mp hb)) h

/-- **(3) `blockPlaq_pt`.** The plaquettes of the block of a place of the window. -/
theorem blockPlaq_pt (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {c : Fin 4 → ℕ}
    (hc : ∀ μ, c μ < Nc μ) (U : Link4D Nf → SU2Group) :
    blockPlaq L U (pt y₀ c) = ∑ a ∈ boxN (blockCorner L c) L,
      ∑ κ, ∑ i, cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := by
  classical
  unfold blockPlaq
  rw [block_places hL hNf y₀ c, Finset.sum_image (block_injOn hNf y₀ hc)]

/-- **(3) `corner_le_excess`.** The energy of the frames of a coarse site of the window is at most
    its part above the least one and `108 L ^ 2` times the squares of the plaquettes of the cube. -/
theorem corner_le_excess (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 3 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    cornerEnergy (cubeLinks L) U r (pt y₀ c) ≤ frameExcess L U r (pt y₀ c) +
      108 * (L : ℝ) ^ 2 * ∑ a ∈ boxN (cubeCorner L c) (3 * L), ∑ κ, ∑ i,
        cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := by
  obtain ⟨r', hr'⟩ := su2_exists_corner_le hL hNf y₀ hc hc' U
  have h1 := (leastCorner_le L U r' (pt y₀ c)).trans hr'
  unfold frameExcess
  linarith

omit [∀ μ, NeZero (Nf μ)] in
theorem cell_le_two (U : Link4D Nf → SU2Group) (z : Site4D Nf) (κ i : Fin 4) :
    cell quatHom U z κ i ^ 2 ≤ 4 := by
  have h1 : cell quatHom U z κ i ≤ 2 := by
    unfold cell offOne
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖quatHom (squareHol U z κ i 1)‖ = 1 := norm_quat _
    rw [h2, norm_one]
    norm_num
  have h3 := pow_le_pow_left₀ (cell_nonneg quatHom U z κ i) h1 2
  linarith

theorem norm_stepMean_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) :
    ‖stepMean L (blockWeight L) U r ℓ‖ ≤ 1 := by
  unfold stepMean
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun z _ ↦ le_of_eq ?_)
    (le_of_eq (sum_blockWeight_eq_one hL hNf ℓ)))
  rw [norm_smul, Real.norm_of_nonneg (blockWeight_nonneg L ℓ z), norm_quat, mul_one]

/-- **(3) `siteEnergy_le`.** The energy of a coarse site of the window is at most a multiple of
    `L ^ 4` for every fine field, all frames and every coarse field. -/
theorem siteEnergy_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {c : Fin 4 → ℕ}
    (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ < Nc μ) {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) :
    siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤ (64 + 8 * α₁ + 1296 * α₂) * (L : ℝ) ^ 4 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have hp : blockPlaq L U (pt y₀ c) ≤ 64 * (L : ℝ) ^ 4 := by
    rw [blockPlaq_pt hL hNf y₀ hc' U]
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun i _ ↦
      cell_le_two U _ κ i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, card_boxN, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hn : siteNoise L U r V (pt y₀ c) ≤ 8 := by
    unfold siteNoise
    have h3 : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
        noise (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) ≤ 2 := by
      intro ν _
      have h4 := norm_stepMean_le hL hNf U r (pt y₀ c, ν)
      have h5 := neg_le_of_abs_le (abs_real_inner_le_norm
        (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))))
      rw [norm_quat, mul_one] at h5
      unfold noise
      linarith
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hx : frameExcess L U r (pt y₀ c) ≤ 1296 * (L : ℝ) ^ 4 := by
    refine (frameExcess_le L U r _).trans ((cornerEnergy_le_box hL hNf y₀ hc U r).trans ?_)
    have h3 : ∀ g : SU2Group, offOne quatHom g ^ 2 ≤ 4 := fun g ↦ by
      rw [sq_offOne_quatHom]
      have h4 : -2 ≤ charPlaq SU2Group su2FundRep g := by
        have h5 : ‖quat g - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_quat, norm_one]
          norm_num
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.charPlaq_eq_two_sub]
        linarith
      linarith
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ h3 _).trans (le_of_eq ?_)
    simp only [Finset.sum_const, card_boxN, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hx' : frameExcess L U r (pt y₀ c) / (L : ℝ) ^ 2 ≤ 1296 * (L : ℝ) ^ 4 :=
    (div_le_self (frameExcess_nonneg L U r _) hL2).trans hx
  unfold siteEnergy
  have h6 := mul_le_mul_of_nonneg_left hn h₁
  have h7 := mul_le_mul_of_nonneg_left hx' h₂
  have h8 : α₁ * 8 ≤ α₁ * 8 * (L : ℝ) ^ 4 := le_mul_of_one_le_right (by positivity) hL4
  linarith

omit [∀ μ, NeZero (Nf μ)] in
/-- A place less than two blocks from the first site of the block of `y` lies near `y`. -/
theorem nearBlock_pt (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) {a : Fin 4 → ℕ}
    (ha : ∀ μ, a μ < 2 * L) : NearBlock L y (pt (blockBase L y) a : Site4D Nf) := by
  have h1 : ∀ μ, a μ / L < 2 := fun μ ↦ (Nat.div_lt_iff_lt_mul hL).mpr (ha μ)
  refine ⟨fun μ ↦ ⟨a μ / L + 1, by have h2 := h1 μ; omega⟩, fun μ ↦ ?_⟩
  change (coarseOf L (pt (blockBase L y : Site4D Nf) a) : Site4D Nc) μ + 1 =
    y μ + ((a μ / L + 1 : ℕ) : ZMod (Nc μ))
  rw [coarseOf_pt hL hNf, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Every site of a block is a place less than `L` from the first site of the block. -/
theorem exists_place_of_block (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {y : Site4D Nc}
    {z : Site4D Nf} (h : (coarseOf L z : Site4D Nc) = y) :
    ∃ a : Fin 4 → ℕ, (∀ μ, a μ < L) ∧ z = pt (blockBase L y) a := by
  refine ⟨fun μ ↦ L * 0 + (z μ).val % L, fun μ ↦ ?_, eq_pt_of_coarseOf hNf y (fun _ ↦ 0) fun μ ↦ ?_⟩
  · change L * 0 + (z μ).val % L < L
    rw [Nat.mul_zero, Nat.zero_add]
    exact Nat.mod_lt _ hL
  · rw [h, Nat.cast_zero, add_zero]

theorem update_lt_two_mul {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < L) (κ : Fin 4) {n : ℕ} (hn : n ≤ L)
    (μ : Fin 4) : Function.update a κ (a κ + n) μ < 2 * L := by
  have h1 := ha μ
  by_cases h : μ = κ
  · subst h
    rw [Function.update_self]
    omega
  · rw [Function.update_of_ne h]
    omega

/-- **(3) `blockPlaq_congr`.** The plaquettes of a block read the links near it. -/
theorem blockPlaq_congr (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {U U' : Link4D Nf → SU2Group}
    {y : Site4D Nc} (hU : ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) :
    blockPlaq L U' y = blockPlaq L U y := by
  unfold blockPlaq
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun κ _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨a, ha, h2⟩ := exists_place_of_block hL hNf (Finset.mem_filter.mp hz).2
  have hz0 : NearBlock L y z := by
    rw [h2]
    exact nearBlock_pt hL hNf y fun μ ↦ by
      have h3 := ha μ
      omega
  have hz1 : ∀ κ, NearBlock L y (shiftSite4D z κ) := fun κ ↦ by
    rw [h2, shift_pt]
    exact nearBlock_pt hL hNf y (update_lt_two_mul ha κ hL)
  unfold cell
  rw [squareHol_one, squareHol_one, hU z κ hz0, hU _ i (hz1 κ), hU _ κ (hz1 i), hU z i hz0]

/-- **(3) `stepMean_congr`.** The mean of the lines of a coarse link reads the links near the block
    of its first end and the frames of its two ends. -/
theorem stepMean_congr (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {U U' : Link4D Nf → SU2Group}
    {r r' : Site4D Nc × Site4D Nf → SU2Group} {y : Site4D Nc} {ν : Fin 4}
    (hU : ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) (hr : ∀ z, r' (y, z) = r (y, z))
    (hr' : ∀ z, r' (shiftSite4D y ν, z) = r (shiftSite4D y ν, z)) :
    stepMean L (blockWeight L) U' r' (y, ν) = stepMean L (blockWeight L) U r (y, ν) := by
  unfold stepMean
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : (coarseOf L z : Site4D Nc) = y
  · obtain ⟨a, ha, h2⟩ := exists_place_of_block hL hNf hz
    have h4 : ∀ n ≤ L, axisHol U' z ν n = axisHol U z ν n := by
      intro n
      induction n with
      | zero =>
        intro _
        rw [axisHol_zero, axisHol_zero]
      | succ n ih =>
        intro hn
        have h5 : NearBlock L y (along z ν n) := by
          rw [h2, along_pt]
          exact nearBlock_pt hL hNf y (update_lt_two_mul ha ν (by omega))
        rw [axisHol_succ, axisHol_succ, ih (by omega), hU _ ν h5]
    have h5 : framedLine L U' r' (y, ν) z = framedLine L U r (y, ν) z := by
      change (r' (y, z))⁻¹ * axisHol U' z ν L * r' (shiftSite4D y ν, along z ν L) =
        (r (y, z))⁻¹ * axisHol U z ν L * r (shiftSite4D y ν, along z ν L)
      rw [h4 L le_rfl, hr, hr']
    rw [h5]
  · have h4 : blockWeight L ((y, ν) : Link4D Nc) z = 0 := by
      unfold blockWeight
      exact ite_eq_right hz
    rw [h4, zero_smul, zero_smul]

omit [∀ μ, NeZero (Nc μ)] in
/-- **(3) `frameExcess_congr`.** The energy of the frames of a coarse site above the least one reads
    the links near its block and its own frames. -/
theorem frameExcess_congr {U U' : Link4D Nf → SU2Group}
    {r r' : Site4D Nc × Site4D Nf → SU2Group} {y : Site4D Nc}
    (hU : ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) (hr : ∀ z, r' (y, z) = r (y, z)) :
    frameExcess L U' r' y = frameExcess L U r y := by
  classical
  have h4 : ∀ r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group, (∀ z, r₁ (y, z) = r₂ (y, z)) →
      cornerEnergy (cubeLinks L) U' r₁ y = cornerEnergy (cubeLinks L) U r₂ y := by
    intro r₁ r₂ h
    unfold cornerEnergy
    refine Finset.sum_congr rfl fun e he ↦ ?_
    unfold cubeLinks at he
    have h6 : U' e = U e := hU e.1 e.2 (Finset.mem_filter.mp he).2.1
    rw [h6, h, h]
  have h5 : leastCorner L U' y = leastCorner L U y := iInf_congr fun r₁ ↦ h4 r₁ r₁ fun _ ↦ rfl
  unfold frameExcess
  rw [h5, h4 r' r hr]

/-- **(3) `siteEnergy_congr`.** THE ENERGY OF A COARSE SITE READS THE FINE FIELD NEAR ITS BLOCK AND
    THE FRAMES OF ITS OWN SITE AND OF THE FOUR NEXT ONES. -/
theorem siteEnergy_congr (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (α₁ α₂ : ℝ)
    {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
    (V : Link4D Nc → SU2Group) {y : Site4D Nc}
    (hU : ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) (hr : ∀ z, r' (y, z) = r (y, z))
    (hr' : ∀ ν z, r' (shiftSite4D y ν, z) = r (shiftSite4D y ν, z)) :
    siteEnergy α₁ α₂ L U' r' V y = siteEnergy α₁ α₂ L U r V y := by
  have h6 : siteNoise L U' r' V y = siteNoise L U r V y := by
    unfold siteNoise
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [stepMean_congr hL hNf hU hr (hr' ν)]
  unfold siteEnergy
  rw [blockPlaq_congr hL hNf hU, h6, frameExcess_congr hU hr]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- A coarse site near a site of the block of a place `c` is a place next to `c`. -/
theorem exists_place_near (y₀ : Site4D Nc) {y : Site4D Nc} {z : Site4D Nf} {c : Fin 4 → ℕ}
    (hc : ∀ μ, 1 ≤ c μ) (h : NearBlock L y z) (hz : (coarseOf L z : Site4D Nc) = pt y₀ c) :
    ∃ c' : Fin 4 → ℕ, y = pt y₀ c' ∧ ∀ μ, c μ ≤ c' μ + 1 ∧ c' μ ≤ c μ + 1 := by
  obtain ⟨t, ht⟩ := h
  refine ⟨fun μ ↦ c μ + 1 - (t μ : ℕ), funext fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 : c μ + 1 - (t μ : ℕ) + (t μ : ℕ) = c μ + 1 := by
      have h2 := hc μ
      have h3 := (t μ).2
      omega
    have h2 := ht μ
    rw [hz] at h2
    have h3 : y₀ μ + ((c μ : ℕ) : ZMod (Nc μ)) + 1 = y μ + ((t μ : ℕ) : ZMod (Nc μ)) := h2
    have h4 : y μ + ((t μ : ℕ) : ZMod (Nc μ)) =
        y₀ μ + ((c μ + 1 - (t μ : ℕ) : ℕ) : ZMod (Nc μ)) + ((t μ : ℕ) : ZMod (Nc μ)) := by
      rw [← h3, add_assoc, add_assoc, ← Nat.cast_add, h1, Nat.cast_add, Nat.cast_one]
    exact add_right_cancel h4
  · change c μ ≤ c μ + 1 - (t μ : ℕ) + 1 ∧ c μ + 1 - (t μ : ℕ) ≤ c μ + 1
    have h3 := (t μ).2
    omega

end Energy

/-! ## Section 4. The links near the wall of a window are paid by the energies there -/

section Paid

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(4) `lineSpread`.** The mean over the block of the squares of the distances of the framed
    lines of a coarse link from its value. -/
def lineSpread (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (c : Fin 4 → ℕ) (ν : Fin 4) : ℝ :=
  ((boxN (blockCorner L c) L).card : ℝ)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L,
    ‖quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)) - quat (V (pt y₀ c, ν))‖ ^ 2

/-- **(4) `linkCost`.** The spread of the lines of a coarse link and the energies of the frames of
    its two ends over `L ^ 2`. -/
def linkCost (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (c : Fin 4 → ℕ) (ν : Fin 4) : ℝ :=
  lineSpread L U r V y₀ c ν + (cornerEnergy (cubeLinks L) U r (pt y₀ c) +
    cornerEnergy (cubeLinks L) U r (shiftSite4D (pt y₀ c) ν)) / (L : ℝ) ^ 2

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem lineSpread_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (c : Fin 4 → ℕ) (ν : Fin 4) : 0 ≤ lineSpread L U r V y₀ c ν :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [∀ μ, NeZero (Nc μ)] in
theorem linkCost_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (c : Fin 4 → ℕ) (ν : Fin 4) : 0 ≤ linkCost L U r V y₀ c ν :=
  add_nonneg (lineSpread_nonneg L U r V y₀ c ν) (div_nonneg (add_nonneg
    (cornerEnergy_nonneg L U r _) (cornerEnergy_nonneg L U r _)) (sq_nonneg _))

/-- **(4) `linkCost_le`.** The cost of one coarse link by its noise and the energies of the frames
    of its ends. -/
theorem linkCost_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc) {c : Fin 4 → ℕ}
    (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 3 ≤ Nc μ) (ν : Fin 4) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    linkCost L U r V y₀ c ν ≤
      2 * noise (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) +
        133 * (cornerEnergy (cubeLinks L) U r (pt y₀ c) / (L : ℝ) ^ 2) +
        133 * (cornerEnergy (cubeLinks L) U r (pt y₀ (Function.update c ν (c ν + 1))) /
          (L : ℝ) ^ 2) := by
  have h1 := su2_line_spread_le hL hNf y₀ hc hc' ν U r (norm_quat (V (pt y₀ c, ν)))
  unfold linkCost lineSpread
  rw [shift_pt] at h1 ⊢
  refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
  ring

/-- **(4) `sum_linkCost_le`.** THE LINKS NEAR THE WALL ARE PAID BY THE ENERGIES THERE. Let `Z`,
    `Z'`, `Y` be sets of coarse places with the ends of the links from `Z` in `Z'` and the
    neighbours of `Z'` in `Y`. The costs of the links from `Z` are at most a constant times the
    energies of the sites of `Y`. -/
theorem sum_linkCost_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {Z Z' Y : Finset (Fin 4 → ℕ)} (h1 : ∀ c ∈ Z', ∀ μ, 1 ≤ c μ) (h2 : ∀ c ∈ Z', ∀ μ, c μ + 3 ≤ Nc μ)
    (hZ : Z ⊆ Z') (hZ' : ∀ c ∈ Z, ∀ ν, Function.update c ν (c ν + 1) ∈ Z')
    (hY : ∀ c ∈ Z', ∀ c' : Fin 4 → ℕ, (∀ μ, c μ ≤ c' μ + 1 ∧ c' μ ≤ c μ + 1) → c' ∈ Y)
    (h3 : ∀ c ∈ Y, ∀ μ, c μ < Nc μ) {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) :
    ∑ c ∈ Z, ∑ ν, linkCost L U r V y₀ c ν ≤
      (9307872 + 2 / α₁ + 1064 / α₂) * ∑ c ∈ Y, siteEnergy α₁ α₂ L U r V (pt y₀ c) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨q, hq⟩ : ∃ q : (Fin 4 → ℕ) → ℝ, ∀ c, q c =
      cornerEnergy (cubeLinks L) U r (pt y₀ c) / (L : ℝ) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : (Fin 4 → ℕ) → ℝ, ∀ c, n c = siteNoise L U r V (pt y₀ c) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : (Fin 4 → ℕ) → ℝ, ∀ c, x c =
      frameExcess L U r (pt y₀ c) / (L : ℝ) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℕ) → ℝ, ∀ a, g a = ∑ κ, ∑ i,
      cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hq0 : ∀ c, 0 ≤ q c := fun c ↦ by
    rw [hq]
    exact div_nonneg (cornerEnergy_nonneg L U r _) (sq_nonneg _)
  have hn0 : ∀ c, 0 ≤ n c := fun c ↦ by
    rw [hn]
    exact siteNoise_nonneg L U r V _
  have hx0 : ∀ c, 0 ≤ x c := fun c ↦ by
    rw [hx]
    exact div_nonneg (frameExcess_nonneg L U r _) (sq_nonneg _)
  have hg0 : ∀ a, 0 ≤ g a := fun a ↦ by
    rw [hg]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZY : Z' ⊆ Y := fun c hc ↦ hY c hc c fun μ ↦ ⟨Nat.le_succ _, Nat.le_succ _⟩
  -- the links by the noises and the frames
  have h4 : ∑ c ∈ Z, ∑ ν, linkCost L U r V y₀ c ν ≤ 2 * ∑ c ∈ Z', n c + 1064 * ∑ c ∈ Z', q c := by
    have h5 : ∑ c ∈ Z, ∑ ν, linkCost L U r V y₀ c ν ≤ ∑ c ∈ Z, (2 * n c + 532 * q c) +
        133 * ∑ ν : Fin 4, ∑ c ∈ Z, q (Function.update c ν (c ν + 1)) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      refine (Finset.sum_le_sum fun ν _ ↦ linkCost_le hL hNf y₀ (h1 c (hZ hc)) (h2 c (hZ hc)) ν
        U r V).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
      simp only [← hq]
      unfold siteNoise
      push_cast
      ring
    have h6 : ∀ ν : Fin 4, ∑ c ∈ Z, q (Function.update c ν (c ν + 1)) ≤ ∑ c ∈ Z', q c := fun ν ↦
      sum_inj_le (f := fun c : Fin 4 → ℕ ↦ Function.update c ν (c ν + 1)) (fun c c' h ↦ by
        funext μ
        have h7 := congrFun h μ
        by_cases hμ : μ = ν
        · subst hμ
          simp only [Function.update_self] at h7
          omega
        · simp only [Function.update_of_ne hμ] at h7
          exact h7) (fun c hc ↦ hZ' c hc ν) hq0
    have h7 := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) ↦ h6 ν
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
    have h8 : ∑ c ∈ Z, (2 * n c + 532 * q c) ≤ 2 * ∑ c ∈ Z', n c + 532 * ∑ c ∈ Z', q c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg hZ fun c _ _ ↦ by
        have h9 := hn0 c
        have h10 := hq0 c
        positivity
    push_cast at h7
    linarith
  -- the frames by their parts above the least ones and the plaquettes
  have h5 : ∑ c ∈ Z', q c ≤ ∑ c ∈ Z', x c +
      108 * ∑ c ∈ Z', ∑ a ∈ boxN (cubeCorner L c) (3 * L), g a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have h6 := corner_le_excess hL hNf y₀ (h1 c hc) (h2 c hc) U r
    simp only [← hg] at h6
    rw [hq, hx, div_add' _ _ _ (by positivity)]
    refine div_le_div_of_nonneg_right (h6.trans (le_of_eq (by ring))) (by positivity)
  have h6 := sum_cubes_le hL h1 hY hg0
  have h7 : ∑ c ∈ Z', n c ≤ ∑ c ∈ Y, n c :=
    Finset.sum_le_sum_of_subset_of_nonneg hZY fun c _ _ ↦ hn0 c
  have h8 : ∑ c ∈ Z', x c ≤ ∑ c ∈ Y, x c :=
    Finset.sum_le_sum_of_subset_of_nonneg hZY fun c _ _ ↦ hx0 c
  have h9 : 2 * ∑ c ∈ Y, n c + 1064 * ∑ c ∈ Y, x c +
      9307872 * ∑ c ∈ Y, ∑ a ∈ boxN (blockCorner L c) L, g a ≤
      (9307872 + 2 / α₁ + 1064 / α₂) * ∑ c ∈ Y, siteEnergy α₁ α₂ L U r V (pt y₀ c) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    unfold siteEnergy
    rw [blockPlaq_pt hL hNf y₀ (h3 c hc) U, ← hn, ← hx]
    simp only [← hg]
    obtain ⟨p, hp⟩ : ∃ p, p = ∑ a ∈ boxN (blockCorner L c) L, g a := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by
      rw [hp]
      exact Finset.sum_nonneg fun a _ ↦ hg0 a
    rw [← hp]
    have h10 := hn0 c
    have h11 := hx0 c
    have e1 : (9307872 + 2 / α₁ + 1064 / α₂) * (p + α₁ * n c + α₂ * x c) =
        2 * n c + 1064 * x c + 9307872 * p + ((2 / α₁ + 1064 / α₂) * p +
          (9307872 + 1064 / α₂) * (α₁ * n c) + (9307872 + 2 / α₁) * (α₂ * x c)) := by
      field_simp
      ring
    rw [e1]
    have h12 : 0 ≤ (2 / α₁ + 1064 / α₂) * p + (9307872 + 1064 / α₂) * (α₁ * n c) +
        (9307872 + 2 / α₁) * (α₂ * x c) := by positivity
    linarith
  linarith

end Paid

end

end Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
