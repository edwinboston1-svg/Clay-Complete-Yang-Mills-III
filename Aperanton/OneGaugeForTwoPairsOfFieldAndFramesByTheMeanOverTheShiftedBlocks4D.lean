/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
/-!
# One gauge for two pairs of a fine field and frames, by the mean over the shifted blocks

Namespace `Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D`.

## What it binds

One block step of the side `L` in SU(2) with frames: a fine field `U` on the links of a torus of
four dimensions and, for every coarse site `y` and every fine site `z`, a frame `r (y, z)`. A turn
`g` of the fine sites acts on both: `turnedField g U` has the links `g(z) U(z, μ) g(z + μ)⁻¹` and
`turnedFrames g r` the frames `g(z) r(y, z)`. For two pairs `passage r₁ r₂ (y, z)` is the quaternion
of `r₁(y, z) r₂(y, z)⁻¹`. `NearBlock L y z` says that `z` lies in the cube of side `3 L` about the
block of `y`, and `framedLink U r e` is the link `e` read in the frames at its ends.

## What it proves

1. `framedLink_turned`, `framedLine_turned`, `siteEnergy_turned`, `cannotSave_turned`: the framed
   links, the framed lines and the energy of every coarse site do not change under a turn, and a
   pair that cannot save energy in a window (root 2999) cannot save after it.
2. `norm_sub_hatMean_le`, `norm_hatMean_link_le`: THE MEAN OVER THE SHIFTED BLOCKS. The mean of a
   function of the coarse sites near `z` over the `L ^ 4` moves of `z` by a place of a block is as
   near to each value as the values are to one another, and at the two ends of a link the two means
   differ by at most the differences at one coarse site and `T / L`.
3. `spread_of_steps`: values at neighbouring coarse sites within `t` give values within `16 t` over
   all coarse sites near one fine site.
4. `exists_common_gauge`: ONE GAUGE. For two families of frames there is a turn of the fine lattice
   after which, wherever the passages near a fine site are within `T ≤ 1/2` of one another, the
   frames of the two pairs are within `2 T` and the links within four times the differences of the
   framed links and `T / L`.

## The proof

The turn carries the mean of the passages at `z` to its length. The coarse sites of the moves of `z`
and those of the moves of `z + μ` are the same but for the last layer of the block, a part `1 / L`
of the places; so the means at the two ends of a link see the same coarse sites up to this part. A
unit quaternion times a number at least one half is known up to four times the error.

## The row

Root 2999 has the energy of one pair in a window. Here two pairs that were compared cube by cube, in
frames that belong to the coarse sites, are compared as fields on the fine lattice.

## The constants at the values the hypotheses force

`T ≤ 1/2`. AGAINST THE QUANTITY IT STANDS BESIDE: the difference of two passages at neighbouring
coarse sites is the quantity that the comparison of two pairs bounds; the part `T / L` summed over
the `4 L ^ 4` links of a block in the fourth powers is of the size `T ^ 4`, free of `L`.

## The controls

`r₁ = r₂`: all passages are one, and `T = 0` gives equal frames and links within four times the
differences of the framed links. The forged claim leaves `T / L` out: frames that turn slowly along
the coarse torus, with all links one, refute it.

## The field it works towards

Two pairs of a fine field and frames over one coarse field that cannot save energy agree in the
middle of a window up to a turn. The means of the orders of the annulus (root 2371) ask this at
every level, in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`turnedField`; `turnedFrames`; `turnedField_inv`; `turnedField_inv'`; `turnedFrames_inv`;
`turnedFrames_inv'`; `framedLink_turned`; `axisHol_turned`; `framedLine_turned`; `shift_shift`;
`cell_turned`; `cornerEnergy_turned`; `leastCorner_turned`; `siteEnergy_turned`; `window_turned`;
`cannotSave_turned`; `pt_pt`; `coarseOf_pt_site`; `nearBlock_pt_pt`; `hatMean`; `near_hat`;
`norm_sub_hatMean_le`; `cycle`; `sum_cycle`; `card_last_le`; `norm_hatMean_link_le`;
`norm_units_sub_le`; `passage`; `exists_turn`; `norm_frames_sub_le`; `norm_fields_sub_le`;
`spread_of_steps`; `exists_common_gauge`.

## The domain of the statements

Every torus with `Nf = L Nc`, every side `L > 0`, every two families of frames of SU(2).
-/

set_option autoImplicit false

namespace Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero along_succ cell
  cell_nonneg)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq quat_inv)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt quatHom)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN mem_boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (card_boxN)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)

/-! ## Section 1. A step read after a turn of the fine lattice -/

section Turn

variable {N Nf Nc : Fin 4 → ℕ}

/-- **(1) `turnedField`.** A field after the turn `g` of the sites of the fine lattice. -/
def turnedField (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) : Link4D N → SU2Group :=
  fun e ↦ g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹

/-- **(1) `turnedFrames`.** Frames after the turn `g` of the sites of the fine lattice. -/
def turnedFrames (g : Site4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    Site4D Nc × Site4D Nf → SU2Group := fun p ↦ g p.2 * r p

theorem turnedField_inv (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) :
    turnedField (fun z ↦ (g z)⁻¹) (turnedField g U) = U := by
  funext e
  unfold turnedField
  group

theorem turnedField_inv' (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) :
    turnedField g (turnedField (fun z ↦ (g z)⁻¹) U) = U := by
  funext e
  unfold turnedField
  group

theorem turnedFrames_inv (g : Site4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    turnedFrames (fun z ↦ (g z)⁻¹) (turnedFrames g r) = r := by
  funext p
  unfold turnedFrames
  group

theorem turnedFrames_inv' (g : Site4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    turnedFrames g (turnedFrames (fun z ↦ (g z)⁻¹) r) = r := by
  funext p
  unfold turnedFrames
  group

/-- **(1) `framedLink_turned`.** The framed links do not change. -/
theorem framedLink_turned (g : Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) (e : Link4D Nf) :
    framedLink (turnedField g U) (fun z ↦ turnedFrames g r (y, z)) e =
      framedLink U (fun z ↦ r (y, z)) e := by
  change (g e.1 * r (y, e.1))⁻¹ * (g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹) *
    (g (shiftSite4D e.1 e.2) * r (y, shiftSite4D e.1 e.2)) =
      (r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)
  group

theorem axisHol_turned (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) (z : Site4D N)
    (ν : Fin 4) (n : ℕ) :
    axisHol (turnedField g U) z ν n = g z * axisHol U z ν n * (g (along z ν n))⁻¹ := by
  induction n with
  | zero => rw [axisHol_zero, axisHol_zero, along_zero, mul_one, mul_inv_cancel]
  | succ n ih =>
    have h1 : turnedField g U (along z ν n, ν) = g (along z ν n) * U (along z ν n, ν) *
        (g (shiftSite4D (along z ν n) ν))⁻¹ := rfl
    rw [axisHol_succ, axisHol_succ, ih, along_succ, h1]
    group

/-- **(1) `framedLine_turned`.** The framed lines do not change. -/
theorem framedLine_turned (g : Site4D Nf → SU2Group) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (z : Site4D Nf) :
    framedLine L (turnedField g U) (turnedFrames g r) ℓ z = framedLine L U r ℓ z := by
  unfold framedLine
  rw [axisHol_turned]
  change (g z * r (ℓ.1, z))⁻¹ * (g z * axisHol U z ℓ.2 L * (g (along z ℓ.2 L))⁻¹) *
    (g (along z ℓ.2 L) * r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) =
      (r (ℓ.1, z))⁻¹ * axisHol U z ℓ.2 L * r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)
  group

theorem shift_shift (z : Site4D N) (κ i : Fin 4) :
    shiftSite4D (shiftSite4D z κ) i = shiftSite4D (shiftSite4D z i) κ := by
  by_cases h : κ = i
  · rw [h]
  · exact shiftSite4D_comm z h

theorem cell_turned (g : Site4D N → SU2Group) (U : Link4D N → SU2Group) (z : Site4D N)
    (κ i : Fin 4) : cell quatHom (turnedField g U) z κ i = cell quatHom U z κ i := by
  rw [cell_eq_norm_sub, cell_eq_norm_sub]
  have h1 : ∀ a b : Fin 4, quat (turnedField g U (z, a)) *
      quat (turnedField g U (shiftSite4D z a, b)) = quat (g z) * (quat (U (z, a)) *
        quat (U (shiftSite4D z a, b))) * quat (g (shiftSite4D (shiftSite4D z a) b))⁻¹ := by
    intro a b
    have h2 : turnedField g U (z, a) * turnedField g U (shiftSite4D z a, b) =
        g z * (U (z, a) * U (shiftSite4D z a, b)) *
          (g (shiftSite4D (shiftSite4D z a) b))⁻¹ := by
      change g z * U (z, a) * (g (shiftSite4D z a))⁻¹ * (g (shiftSite4D z a) *
        U (shiftSite4D z a, b) * (g (shiftSite4D (shiftSite4D z a) b))⁻¹) = _
      group
    rw [← quat_mul, h2, quat_mul, quat_mul, quat_mul]
  rw [h1, h1, shift_shift z i κ, ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_quat, norm_quat,
    one_mul, mul_one]

variable [∀ μ, NeZero (Nf μ)]

theorem cornerEnergy_turned (g : Site4D Nf → SU2Group) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) :
    cornerEnergy (cubeLinks L) (turnedField g U) (turnedFrames g r) y =
      cornerEnergy (cubeLinks L) U r y := by
  unfold cornerEnergy
  refine sum_congr rfl fun e _ ↦ ?_
  have h1 : (turnedFrames g r (y, e.1))⁻¹ * turnedField g U e *
      turnedFrames g r (y, shiftSite4D e.1 e.2) = (r (y, e.1))⁻¹ * U e *
        r (y, shiftSite4D e.1 e.2) := framedLink_turned g U r y e
  rw [h1]

theorem leastCorner_turned (g : Site4D Nf → SU2Group) (L : ℕ) (U : Link4D Nf → SU2Group)
    (y : Site4D Nc) : leastCorner L (turnedField g U) y = leastCorner L U y := by
  unfold leastCorner
  refine Function.Surjective.iInf_congr (turnedFrames fun z ↦ (g z)⁻¹) (fun r ↦
    ⟨turnedFrames g r, turnedFrames_inv g r⟩) fun r ↦ ?_
  have h1 := cornerEnergy_turned g L U (turnedFrames (fun z ↦ (g z)⁻¹) r) y
  rw [turnedFrames_inv'] at h1
  exact h1.symm

/-- **(1) `siteEnergy_turned`.** THE ENERGY OF A COARSE SITE DOES NOT CHANGE when the fine lattice
    is turned. -/
theorem siteEnergy_turned (g : Site4D Nf → SU2Group) (α₁ α₂ : ℝ) (L : ℕ)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
    (y : Site4D Nc) : siteEnergy α₁ α₂ L (turnedField g U) (turnedFrames g r) V y =
      siteEnergy α₁ α₂ L U r V y := by
  have h1 : blockPlaq L (turnedField g U) y = blockPlaq L U y := by
    unfold blockPlaq
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun κ _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [cell_turned]
  have h2 : siteNoise L (turnedField g U) (turnedFrames g r) V y = siteNoise L U r V y := by
    unfold siteNoise
    refine sum_congr rfl fun ν _ ↦ ?_
    have h3 : stepMean L (blockWeight L) (turnedField g U) (turnedFrames g r) (y, ν) =
        stepMean L (blockWeight L) U r (y, ν) := by
      unfold stepMean
      refine sum_congr rfl fun z _ ↦ ?_
      rw [framedLine_turned]
    rw [h3]
  unfold siteEnergy frameExcess
  rw [h1, h2, cornerEnergy_turned, leastCorner_turned]

variable [∀ μ, NeZero (Nc μ)]

omit [∀ μ, NeZero (Nc μ)] in
theorem window_turned (g : Site4D Nf → SU2Group) (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (S : Finset (Fin 4 → ℕ)) :
    ∑ c ∈ S, siteEnergy α₁ α₂ L (turnedField g U) (turnedFrames g r) V (pt y₀ c) =
      ∑ c ∈ S, siteEnergy α₁ α₂ L U r V (pt y₀ c) :=
  sum_congr rfl fun c _ ↦ siteEnergy_turned g α₁ α₂ L U r V (pt y₀ c)

omit [∀ μ, NeZero (Nc μ)] in
/-- **(1) `cannotSave_turned`.** A pair that cannot save energy in a window cannot save after a turn
    of the fine lattice. -/
theorem cannotSave_turned {α₁ α₂ : ℝ} {L : ℕ} {y₀ : Site4D Nc} {m : ℕ} {δ : ℝ}
    {U : Link4D Nf → SU2Group} {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}
    (h : CannotSave α₁ α₂ L y₀ m δ U r V) (g : Site4D Nf → SU2Group) :
    CannotSave α₁ α₂ L y₀ m δ (turnedField g U) (turnedFrames g r) V := by
  intro U' r' hU hr
  obtain ⟨U'', hU''⟩ : ∃ U'', U'' = turnedField (fun z ↦ (g z)⁻¹) U' := ⟨_, rfl⟩
  obtain ⟨r'', hr''⟩ : ∃ r'', r'' = turnedFrames (fun z ↦ (g z)⁻¹) r' := ⟨_, rfl⟩
  have e1 : turnedField g U'' = U' := by
    rw [hU'']
    exact turnedField_inv' g U'
  have e2 : turnedFrames g r'' = r' := by
    rw [hr'']
    exact turnedFrames_inv' g r'
  have h1 := h U'' r'' (fun z μ hz ↦ by
      have h2 : U'' (z, μ) = turnedField (fun z ↦ (g z)⁻¹) (turnedField g U) (z, μ) := by
        rw [hU'']
        change (g z)⁻¹ * U' (z, μ) * ((g (shiftSite4D z μ))⁻¹)⁻¹ =
          (g z)⁻¹ * turnedField g U (z, μ) * ((g (shiftSite4D z μ))⁻¹)⁻¹
        rw [hU z μ hz]
      rw [h2, turnedField_inv]) fun y hy z ↦ by
      have h2 : r'' (y, z) = turnedFrames (fun z ↦ (g z)⁻¹) (turnedFrames g r) (y, z) := by
        rw [hr'']
        change (g z)⁻¹ * r' (y, z) = (g z)⁻¹ * turnedFrames g r (y, z)
        rw [hr y hy z]
      rw [h2, turnedFrames_inv]
  have h3 := window_turned g α₁ α₂ L U'' r'' V y₀ (Win 1 m)
  rw [e1, e2] at h3
  rw [window_turned g α₁ α₂ L U r V y₀ (Win 1 m), h3]
  exact h1

end Turn

/-! ## Section 2. The blocks near a site and the mean over the shifted blocks -/

section Hats

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem pt_pt (z : Site4D Nf) (a b : Fin 4 → ℕ) : pt (pt z a) b = pt z (a + b) := by
  funext μ
  change z μ + (a μ : ZMod (Nf μ)) + (b μ : ZMod (Nf μ)) = z μ + ((a μ + b μ : ℕ) : ZMod (Nf μ))
  rw [Nat.cast_add, add_assoc]

/-- The coarse site of a fine site moved by less than one block and a place. -/
theorem coarseOf_pt_site (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (z : Site4D Nf)
    (a : Fin 4 → ℕ) (μ : Fin 4) : (coarseOf L (pt z a) : Site4D Nc) μ =
      (coarseOf L z : Site4D Nc) μ + ((((z μ).val % L + a μ) / L : ℕ) : ZMod (Nc μ)) := by
  have h1 : z = pt (blockBase L (coarseOf L z : Site4D Nc)) fun μ ↦ (z μ).val % L := by
    have h2 := eq_pt_of_coarseOf hNf (coarseOf L z : Site4D Nc) (fun _ ↦ 0) (z := z) fun μ ↦ by
      rw [Nat.cast_zero, add_zero]
    refine h2.trans ?_
    congr 1
    funext i
    rw [mul_zero, zero_add]
  have h3 : pt z a = pt (blockBase L (coarseOf L z : Site4D Nc))
      ((fun μ ↦ (z μ).val % L) + a) := by
    rw [← pt_pt, ← h1]
  rw [h3, coarseOf_pt hL hNf]
  rfl

/-- **(2) `nearBlock_pt_pt`.** Two moves of a site by at most the side `L` along every axis: the
    cube of the coarse site of the one contains the other. -/
theorem nearBlock_pt_pt (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (z : Site4D Nf)
    {a b : Fin 4 → ℕ} (ha : ∀ μ, a μ ≤ L) (hb : ∀ μ, b μ ≤ L) :
    NearBlock L (coarseOf L (pt z a) : Site4D Nc) (pt z b) := by
  have h1 : ∀ c : Fin 4 → ℕ, (∀ μ, c μ ≤ L) → ∀ μ, ((z μ).val % L + c μ) / L ≤ 1 := by
    intro c hc μ
    have h2 := Nat.mod_lt (z μ).val hL
    have h3 := hc μ
    have h4 : ((z μ).val % L + c μ) / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
    omega
  have g1 : ∀ p q : ℕ, p ≤ 1 → 1 + p - q < 3 := fun p q hp ↦ by omega
  have g2 : ∀ p q : ℕ, q ≤ 1 → p + 1 = q + (1 + p - q) := fun p q hq ↦ by omega
  refine ⟨fun μ ↦ ⟨1 + ((z μ).val % L + b μ) / L - ((z μ).val % L + a μ) / L,
    g1 _ _ (h1 b hb μ)⟩, fun μ ↦ ?_⟩
  have h2 := g2 (((z μ).val % L + b μ) / L) _ (h1 a ha μ)
  rw [coarseOf_pt_site hL hNf, coarseOf_pt_site hL hNf]
  change _ = (coarseOf L z : Site4D Nc) μ + ((((z μ).val % L + a μ) / L : ℕ) : ZMod (Nc μ)) +
    ((1 + ((z μ).val % L + b μ) / L - ((z μ).val % L + a μ) / L : ℕ) : ZMod (Nc μ))
  rw [add_assoc, add_assoc, ← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_add]
  exact congrArg (fun n : ℕ ↦ (coarseOf L z : Site4D Nc) μ + (n : ZMod (Nc μ))) h2

/-- **(2) `hatMean`.** The mean of a function of the coarse sites near a fine site `z`, over the
    `L ^ 4` coarse sites of the moves of `z` by a place of a block. Every coarse site near `z` has
    the weight of a tent. -/
def hatMean (L : ℕ) (h : Site4D Nc × Site4D Nf → ℍ) (z : Site4D Nf) : ℍ :=
  ((L : ℝ) ^ 4)⁻¹ • ∑ w ∈ boxN (fun _ ↦ 0) L, h (coarseOf L (pt z w), z)

theorem near_hat (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (z : Site4D Nf) {w : Fin 4 → ℕ}
    (hw : w ∈ boxN (fun _ ↦ 0) L) : NearBlock L (coarseOf L (pt z w) : Site4D Nc) z := by
  have h1 := nearBlock_pt_pt hL hNf z (a := w) (b := fun _ ↦ 0)
    (fun μ ↦ by
      have h2 := (mem_boxN.mp hw μ).2
      omega) fun _ ↦ Nat.zero_le _
  have h2 : pt z (fun _ ↦ 0) = z := by
    funext μ
    change z μ + ((0 : ℕ) : ZMod (Nf μ)) = z μ
    rw [Nat.cast_zero, add_zero]
  rwa [h2] at h1

/-- The mean is as near to the value at a coarse site as all values are to one another. -/
theorem norm_sub_hatMean_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {h : Site4D Nc × Site4D Nf → ℍ} {z : Site4D Nf} {T : ℝ}
    (hT : ∀ y y', NearBlock L y z → NearBlock L y' z → ‖h (y, z) - h (y', z)‖ ≤ T)
    {y : Site4D Nc} (hy : NearBlock L y z) : ‖h (y, z) - hatMean L h z‖ ≤ T := by
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hc : ((boxN (fun _ ↦ 0) L).card : ℝ) = (L : ℝ) ^ 4 := by
    rw [card_boxN, Nat.cast_pow]
  have h1 : h (y, z) - hatMean L h z = ((L : ℝ) ^ 4)⁻¹ •
      ∑ w ∈ boxN (fun _ ↦ 0) L, (h (y, z) - h (coarseOf L (pt z w), z)) := by
    unfold hatMean
    rw [sum_sub_distrib (fun _ ↦ h (y, z)) fun w ↦ h (coarseOf L (pt z w), z), sum_const,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, hc, smul_smul, inv_mul_cancel₀ hL4.ne', one_smul]
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hL4.le, inv_mul_le_iff₀ hL4]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w hw ↦ hT y _ hy (near_hat hL hNf z hw)).trans
    (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul, hc]

/-! ## Section 3. The mean at the two ends of a link -/

/-- One step ahead along the axis `μ` inside a block, from the last place back to the first. -/
def cycle (L : ℕ) (μ : Fin 4) (w : Fin 4 → ℕ) : Fin 4 → ℕ :=
  Function.update w μ (if w μ + 1 < L then w μ + 1 else 0)

theorem sum_cycle (hL : 0 < L) (μ : Fin 4) (F : (Fin 4 → ℕ) → ℍ) :
    ∑ w ∈ boxN (fun _ ↦ 0) L, F (cycle L μ w) = ∑ w ∈ boxN (fun _ ↦ 0) L, F w := by
  classical
  have h1 : ∀ w ∈ boxN (fun _ ↦ 0) L, cycle L μ w ∈ boxN (fun _ ↦ 0) L := fun w hw ↦ by
    refine mem_boxN.mpr fun i ↦ ?_
    have h2 := mem_boxN.mp hw i
    unfold cycle
    by_cases hi : i = μ
    · subst hi
      rw [Function.update_self]
      split_ifs <;> omega
    · rw [Function.update_of_ne hi]
      exact h2
  have h2 : Set.InjOn (cycle L μ) (boxN (fun _ ↦ 0) L : Set (Fin 4 → ℕ)) := by
    intro w hw w' hw' h
    have e : ∀ i, cycle L μ w i = cycle L μ w' i := fun i ↦ congrFun h i
    funext i
    have h3 := e i
    unfold cycle at h3
    by_cases hi : i = μ
    · subst hi
      rw [Function.update_self, Function.update_self] at h3
      have h4 := (mem_boxN.mp (mem_coe.mp hw) i).2
      have h5 := (mem_boxN.mp (mem_coe.mp hw') i).2
      split_ifs at h3 <;> omega
    · rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h3
  have h3 : (boxN (fun _ ↦ 0) L).image (cycle L μ) = boxN (fun _ ↦ 0) L := by
    refine eq_of_subset_of_card_le (fun w hw ↦ ?_) (le_of_eq (card_image_of_injOn h2).symm)
    obtain ⟨w', hw', rfl⟩ := mem_image.mp hw
    exact h1 w' hw'
  have h4 := sum_image (f := F) h2
  rw [h3] at h4
  exact h4.symm

/-- The places of a block in its last layer along one axis. -/
theorem card_last_le (L : ℕ) (μ : Fin 4) :
    ((boxN (fun _ ↦ 0) L).filter fun w ↦ ¬ w μ + 1 < L).card ≤ L ^ 3 := by
  classical
  have h1 : (Fintype.piFinset fun _ : Fin 3 ↦ range L).card = L ^ 3 := by
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_le_card_of_injOn (fun w i ↦ w (μ.succAbove i)) (fun w hw ↦ ?_) ?_
  · have h2 := (mem_filter.mp (mem_coe.mp hw)).1
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦ mem_range.mpr ?_)
    have h3 := (mem_boxN.mp h2 (μ.succAbove i)).2
    change w (μ.succAbove i) < L
    omega
  · intro w hw w' hw' h
    obtain ⟨h2, h3⟩ := mem_filter.mp (mem_coe.mp hw)
    obtain ⟨h4, h5⟩ := mem_filter.mp (mem_coe.mp hw')
    funext j
    by_cases hj : j = μ
    · subst hj
      have h6 := (mem_boxN.mp h2 j).2
      have h7 := (mem_boxN.mp h4 j).2
      omega
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun h i

/-- **(3) `norm_hatMean_link_le`.** The means at the two ends of a link, carried to the first end by
    two unit quaternions `X`, `Y`, are as near as the values at every coarse site near both ends, up
    to the part `1 / L` of the differences of the values at one end. -/
theorem norm_hatMean_link_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {h : Site4D Nc × Site4D Nf → ℍ} {z : Site4D Nf} {μ : Fin 4} {X Y : ℍ} (hY : ‖Y‖ = 1)
    {B T : ℝ} (T0 : 0 ≤ T)
    (hT : ∀ y y', NearBlock L y z → NearBlock L y' z → ‖h (y, z) - h (y', z)‖ ≤ T)
    (hB : ∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
      ‖X * h (y, shiftSite4D z μ) - h (y, z) * Y‖ ≤ B) :
    ‖X * hatMean L h (shiftSite4D z μ) - hatMean L h z * Y‖ ≤ B + T / L := by
  classical
  have hL1 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hs : ∀ w : Fin 4 → ℕ, pt (shiftSite4D z μ) w = pt z (Function.update w μ (w μ + 1)) := by
    intro w
    funext i
    change (shiftSite4D z μ) i + (w i : ZMod (Nf i)) =
      z i + ((Function.update w μ (w μ + 1) i : ℕ) : ZMod (Nf i))
    unfold shiftSite4D
    by_cases hi : i = μ
    · subst hi
      rw [Function.update_self, Function.update_self, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  -- the coarse sites of the moves are near both ends
  have hnear : ∀ w ∈ boxN (fun _ ↦ 0) L,
      NearBlock L (coarseOf L (pt (shiftSite4D z μ) w) : Site4D Nc) z ∧
        NearBlock L (coarseOf L (pt (shiftSite4D z μ) w) : Site4D Nc) (shiftSite4D z μ) := by
    intro w hw
    refine ⟨?_, near_hat hL hNf _ hw⟩
    have h1 := nearBlock_pt_pt hL hNf z (Nc := Nc) (a := Function.update w μ (w μ + 1))
      (b := fun _ ↦ 0) (fun i ↦ by
        have h2 := (mem_boxN.mp hw i).2
        by_cases hi : i = μ
        · subst hi
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hi]
          omega) fun _ ↦ Nat.zero_le _
    have h2 : pt z (fun _ ↦ 0) = z := by
      funext i
      change z i + ((0 : ℕ) : ZMod (Nf i)) = z i
      rw [Nat.cast_zero, add_zero]
    rw [h2] at h1
    rw [hs]
    exact h1
  have h1 : X * hatMean L h (shiftSite4D z μ) - hatMean L h z * Y = ((L : ℝ) ^ 4)⁻¹ •
      ∑ w ∈ boxN (fun _ ↦ 0) L, (X * h (coarseOf L (pt (shiftSite4D z μ) w), shiftSite4D z μ) -
        h (coarseOf L (pt z (cycle L μ w)), z) * Y) := by
    unfold hatMean
    rw [← sum_cycle hL μ fun w ↦ h (coarseOf L (pt z w), z), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, mul_sum, sum_mul, ← sum_sub_distrib]
  have h2 : ∀ w ∈ boxN (fun _ ↦ 0) L,
      ‖X * h (coarseOf L (pt (shiftSite4D z μ) w), shiftSite4D z μ) -
        h (coarseOf L (pt z (cycle L μ w)), z) * Y‖ ≤ B + if ¬ w μ + 1 < L then T else 0 := by
    intro w hw
    obtain ⟨n1, n2⟩ := hnear w hw
    have h3 := hB _ n1 n2
    by_cases hc : w μ + 1 < L
    · have h4 : cycle L μ w = Function.update w μ (w μ + 1) := by
        unfold cycle
        simp only [hc, ↓reduceIte]
      rw [h4, ← hs]
      simp only [hc, not_true_eq_false, ↓reduceIte, add_zero]
      exact h3
    · simp only [hc, not_false_eq_true, ↓reduceIte]
      have h5 : cycle L μ w ∈ boxN (fun _ ↦ 0) L := by
        refine mem_boxN.mpr fun i ↦ ?_
        have h6 := mem_boxN.mp hw i
        unfold cycle
        by_cases hi : i = μ
        · subst hi
          rw [Function.update_self]
          simp only [hc, ↓reduceIte]
          omega
        · rw [Function.update_of_ne hi]
          exact h6
      have h6 := hT _ _ n1 (near_hat hL hNf z h5)
      have h7 : X * h (coarseOf L (pt (shiftSite4D z μ) w), shiftSite4D z μ) -
          h (coarseOf L (pt z (cycle L μ w)), z) * Y =
          (X * h (coarseOf L (pt (shiftSite4D z μ) w), shiftSite4D z μ) -
            h (coarseOf L (pt (shiftSite4D z μ) w), z) * Y) +
              (h (coarseOf L (pt (shiftSite4D z μ) w), z) -
                h (coarseOf L (pt z (cycle L μ w)), z)) * Y := by
        rw [sub_mul]
        abel
      rw [h7]
      refine (norm_add_le _ _).trans (add_le_add h3 ?_)
      rw [norm_mul, hY, mul_one]
      exact h6
  rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hL4.le, inv_mul_le_iff₀ hL4]
  refine (norm_sum_le _ _).trans ((sum_le_sum h2).trans ?_)
  rw [sum_add_distrib, sum_const, card_boxN, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    Nat.cast_pow]
  have h8 : (((boxN (fun _ ↦ 0) L).filter fun w : Fin 4 → ℕ ↦ ¬ w μ + 1 < L).card : ℝ) ≤
      (L : ℝ) ^ 3 := by exact_mod_cast card_last_le L μ
  have h9 := mul_le_mul_of_nonneg_right h8 T0
  have h10 : (L : ℝ) ^ 4 * (B + T / L) = (L : ℝ) ^ 4 * B + (L : ℝ) ^ 3 * T := by
    field_simp
  rw [h10]
  exact add_le_add le_rfl h9

end Hats

/-! ## Section 4. One gauge for two pairs -/

section Gauge

/-- Two unit quaternions whose multiples by two numbers are near are near themselves. The numbers
    are near because the lengths are. -/
theorem norm_units_sub_le {X Y : ℍ} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) {a a' E : ℝ} (ha : 1 / 2 ≤ a)
    (ha' : 0 ≤ a') (hE : ‖a' • X - a • Y‖ ≤ E) : ‖X - Y‖ ≤ 4 * E := by
  have a0 : 0 ≤ a := by linarith
  have h3 : |a' - a| ≤ E := by
    have h4 := abs_norm_sub_norm_le (a' • X) (a • Y)
    rw [norm_smul, norm_smul, hX, hY, mul_one, mul_one, Real.norm_of_nonneg ha',
      Real.norm_of_nonneg a0] at h4
    exact h4.trans hE
  have h5 : a • (X - Y) = a' • X - a • Y - (a' - a) • X := by module
  have h6 : a * ‖X - Y‖ ≤ E + E := by
    calc a * ‖X - Y‖ = ‖a • (X - Y)‖ := by rw [norm_smul, Real.norm_of_nonneg a0]
      _ ≤ ‖a' • X - a • Y‖ + ‖(a' - a) • X‖ := by
        rw [h5]
        exact norm_sub_le _ _
      _ ≤ E + E := by
        refine add_le_add hE ?_
        rw [norm_smul, hX, mul_one, Real.norm_eq_abs]
        exact h3
  have h7 := mul_le_mul_of_nonneg_right ha (norm_nonneg (X - Y))
  linarith

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(4) `passage`.** The change from the frames of the second pair to those of the first one, at a
    coarse site and a fine site. -/
def passage (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) (p : Site4D Nc × Site4D Nf) : ℍ :=
  quat (r₁ p * (r₂ p)⁻¹)

omit [∀ μ, NeZero (Nf μ)] in
/-- A turn of the sites that carries given quaternions to their lengths. -/
theorem exists_turn (S : Site4D Nf → ℍ) :
    ∃ g : Site4D Nf → SU2Group, ∀ z, S z = ‖S z‖ • quat (g z) := by
  have h1 : ∀ z, ∃ g : SU2Group, S z = ‖S z‖ • quat g := fun z ↦ by
    by_cases h : S z = 0
    · exact ⟨1, by rw [h, norm_zero, zero_smul]⟩
    · have h0 : ‖S z‖ ≠ 0 := norm_ne_zero_iff.mpr h
      have h2 : ‖‖S z‖⁻¹ • S z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
      obtain ⟨g, hg⟩ := exists_quat_eq h2
      exact ⟨g, by rw [hg, smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  choose g hg using h1
  exact ⟨g, hg⟩

/-- **(4) `norm_frames_sub_le`.** After the turn that makes the mean of the passages at `z` positive
    the frames of the two pairs at `z` differ by at most twice the differences of the passages. -/
theorem norm_frames_sub_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group} {g : Site4D Nf → SU2Group} {z : Site4D Nf}
    (hg : hatMean L (passage r₁ r₂) z = ‖hatMean L (passage r₁ r₂) z‖ • quat (g z)) {T : ℝ}
    (hT : ∀ y y', NearBlock L y z → NearBlock L y' z →
      ‖passage r₁ r₂ (y, z) - passage r₁ r₂ (y', z)‖ ≤ T) {y : Site4D Nc}
    (hy : NearBlock L y z) : 1 - T ≤ ‖hatMean L (passage r₁ r₂) z‖ ∧
      ‖quat (r₁ (y, z)) - quat (turnedFrames g r₂ (y, z))‖ ≤ 2 * T := by
  obtain ⟨S, hS⟩ : ∃ S, S = hatMean L (passage r₁ r₂) z := ⟨_, rfl⟩
  have h1 := norm_sub_hatMean_le hL hNf hT hy
  rw [← hS] at h1 hg ⊢
  have h2 : ‖passage r₁ r₂ (y, z)‖ = 1 := norm_quat _
  have h3 : |‖S‖ - 1| ≤ T := by
    have h := abs_norm_sub_norm_le S (passage r₁ r₂ (y, z))
    rw [h2, norm_sub_rev] at h
    exact h.trans h1
  have h4 := abs_le.mp h3
  refine ⟨by linarith, ?_⟩
  have h5 : quat (r₁ (y, z)) - quat (turnedFrames g r₂ (y, z)) =
      (passage r₁ r₂ (y, z) - quat (g z)) * quat (r₂ (y, z)) := by
    unfold passage turnedFrames
    rw [sub_mul, ← quat_mul, ← quat_mul, inv_mul_cancel_right]
  have h6 : passage r₁ r₂ (y, z) - quat (g z) =
      passage r₁ r₂ (y, z) - S + (‖S‖ - 1) • quat (g z) := by
    rw [sub_smul, one_smul, ← hg]
    abel
  rw [h5, norm_mul, norm_quat, mul_one, h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_quat, mul_one, Real.norm_eq_abs]
  linarith

/-- **(4) `norm_fields_sub_le`.** After the turn the links of the two fields differ by at most four
    times the differences of the framed links, in all cubes that contain the link, and the part
    `1 / L` of the differences of the passages. -/
theorem norm_fields_sub_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    {U₁ U₂ : Link4D Nf → SU2Group} {r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group}
    {g : Site4D Nf → SU2Group}
    (hg : ∀ z, hatMean L (passage r₁ r₂) z = ‖hatMean L (passage r₁ r₂) z‖ • quat (g z))
    {z : Site4D Nf} {μ : Fin 4} {B T : ℝ} (T0 : 0 ≤ T) (T1 : T ≤ 1 / 2)
    (hT : ∀ y y', NearBlock L y z → NearBlock L y' z →
      ‖passage r₁ r₂ (y, z) - passage r₁ r₂ (y', z)‖ ≤ T)
    (hB : ∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
      ‖quat (framedLink U₁ (fun x ↦ r₁ (y, x)) (z, μ)) -
        quat (framedLink U₂ (fun x ↦ r₂ (y, x)) (z, μ))‖ ≤ B) :
    ‖quat (U₁ (z, μ)) - quat (turnedField g U₂ (z, μ))‖ ≤ 4 * (B + T / L) := by
  -- the values at the two ends of the link
  have h0 : ∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
      ‖quat (U₁ (z, μ)) * passage r₁ r₂ (y, shiftSite4D z μ) -
        passage r₁ r₂ (y, z) * quat (U₂ (z, μ))‖ ≤ B := by
    intro y hy hy'
    have e1 : U₁ (z, μ) * (r₁ (y, shiftSite4D z μ) * (r₂ (y, shiftSite4D z μ))⁻¹) =
        r₁ (y, z) * framedLink U₁ (fun x ↦ r₁ (y, x)) (z, μ) * (r₂ (y, shiftSite4D z μ))⁻¹ := by
      change _ = r₁ (y, z) * ((r₁ (y, z))⁻¹ * U₁ (z, μ) * r₁ (y, shiftSite4D z μ)) *
        (r₂ (y, shiftSite4D z μ))⁻¹
      group
    have e2 : r₁ (y, z) * (r₂ (y, z))⁻¹ * U₂ (z, μ) =
        r₁ (y, z) * framedLink U₂ (fun x ↦ r₂ (y, x)) (z, μ) * (r₂ (y, shiftSite4D z μ))⁻¹ := by
      change _ = r₁ (y, z) * ((r₂ (y, z))⁻¹ * U₂ (z, μ) * r₂ (y, shiftSite4D z μ)) *
        (r₂ (y, shiftSite4D z μ))⁻¹
      group
    have e : quat (U₁ (z, μ)) * passage r₁ r₂ (y, shiftSite4D z μ) -
        passage r₁ r₂ (y, z) * quat (U₂ (z, μ)) =
        quat (r₁ (y, z)) * (quat (framedLink U₁ (fun x ↦ r₁ (y, x)) (z, μ)) -
          quat (framedLink U₂ (fun x ↦ r₂ (y, x)) (z, μ))) *
            quat (r₂ (y, shiftSite4D z μ))⁻¹ := by
      unfold passage
      rw [← quat_mul, ← quat_mul, e1, e2, quat_mul, quat_mul, quat_mul, quat_mul, mul_sub, sub_mul]
    rw [e, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]
    exact hB y hy hy'
  have h1 := norm_hatMean_link_le hL hNf (h := passage r₁ r₂) (norm_quat (U₂ (z, μ))) T0 hT h0
  -- the length of the mean at the first end
  obtain ⟨w, hw⟩ : (boxN (fun _ ↦ 0) L).Nonempty := ⟨fun _ ↦ 0, mem_boxN.mpr fun _ ↦ by omega⟩
  have h2 := (norm_frames_sub_le hL hNf (hg z) hT (near_hat hL hNf z hw)).1
  -- two unit quaternions
  have h3 : ‖‖hatMean L (passage r₁ r₂) (shiftSite4D z μ)‖ •
        (quat (U₁ (z, μ)) * quat (g (shiftSite4D z μ))) -
      ‖hatMean L (passage r₁ r₂) z‖ • (quat (g z) * quat (U₂ (z, μ)))‖ ≤ B + T / L := by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← hg, ← hg]
    exact h1
  have h4 := norm_units_sub_le (by rw [norm_mul, norm_quat, norm_quat, mul_one])
    (by rw [norm_mul, norm_quat, norm_quat, mul_one]) (by linarith) (norm_nonneg _) h3
  have h5 : quat (U₁ (z, μ)) - quat (turnedField g U₂ (z, μ)) =
      (quat (U₁ (z, μ)) * quat (g (shiftSite4D z μ)) - quat (g z) * quat (U₂ (z, μ))) *
        quat (g (shiftSite4D z μ))⁻¹ := by
    change _ - quat (g z * U₂ (z, μ) * (g (shiftSite4D z μ))⁻¹) = _
    rw [sub_mul, ← quat_mul, ← quat_mul, ← quat_mul, ← quat_mul, mul_inv_cancel_right]
  rw [h5, norm_mul, norm_quat, mul_one]
  exact h4

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(4) `spread_of_steps`.** A function of the coarse sites near `z` whose steps are at most `t`
    has values within `16 t` of one another. -/
theorem spread_of_steps {E : Type*} [NormedAddCommGroup E] {f : Site4D Nc → E} {z : Site4D Nf}
    {t : ℝ} (h : ∀ y ν, NearBlock L y z → NearBlock L (shiftSite4D y ν) z →
      ‖f (shiftSite4D y ν) - f y‖ ≤ t) (t0 : 0 ≤ t) :
    ∀ y y', NearBlock L y z → NearBlock L y' z → ‖f y - f y'‖ ≤ 16 * t := by
  have key : ∀ (n : ℕ) (a : Fin 4 → ℕ), (∀ i, a i ≤ 2) → ∑ i, a i = n → ∀ y : Site4D Nc,
      (∀ μ, (coarseOf L z : Site4D Nc) μ + 1 = y μ + ((a μ : ℕ) : ZMod (Nc μ))) →
        ‖f y - f fun μ ↦ (coarseOf L z : Site4D Nc) μ + 1‖ ≤ n * t := by
    intro n
    induction n with
    | zero =>
      intro a _ hs y hy
      have h0 : ∀ i, a i = 0 := fun i ↦ (sum_eq_zero_iff.mp hs) i (mem_univ i)
      have e : y = fun μ ↦ (coarseOf L z : Site4D Nc) μ + 1 := funext fun μ ↦ by
        rw [hy μ, h0 μ, Nat.cast_zero, add_zero]
      rw [← e, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ n ih =>
      intro a ha hs y hy
      obtain ⟨ν, hν⟩ : ∃ ν, a ν ≠ 0 := by
        by_contra hc
        push Not at hc
        rw [sum_eq_zero fun i _ ↦ hc i] at hs
        omega
      obtain ⟨a', ha'⟩ : ∃ a' : Fin 4 → ℕ, a' = Function.update a ν (a ν - 1) := ⟨_, rfl⟩
      have h1 : ∀ i, a' i ≤ 2 := fun i ↦ by
        have h2 := ha i
        rw [ha']
        by_cases hi : i = ν
        · subst hi
          rw [Function.update_self]
          omega
        · rwa [Function.update_of_ne hi]
      have h2 : ∑ i, a' i = n := by
        have h3 := sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ ν) a
        have h4 := sum_update_of_mem (mem_univ ν) a (a ν - 1)
        rw [ha', h4]
        omega
      have h3 : ∀ μ, (coarseOf L z : Site4D Nc) μ + 1 =
          (shiftSite4D y ν) μ + ((a' μ : ℕ) : ZMod (Nc μ)) := fun μ ↦ by
        rw [hy μ, ha']
        unfold shiftSite4D
        by_cases hi : μ = ν
        · subst hi
          rw [Function.update_self, Function.update_self]
          obtain ⟨b, hb⟩ : ∃ b, a μ = b + 1 := ⟨a μ - 1, by omega⟩
          rw [hb, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      have h4 := ih a' h1 h2 _ h3
      have h5 := h y ν ⟨fun μ ↦ ⟨a μ, by have := ha μ; omega⟩, hy⟩
        ⟨fun μ ↦ ⟨a' μ, by have := h1 μ; omega⟩, h3⟩
      have h6 := norm_sub_le_norm_sub_add_norm_sub (f y) (f (shiftSite4D y ν))
        (f fun μ ↦ (coarseOf L z : Site4D Nc) μ + 1)
      rw [norm_sub_rev (f y) (f (shiftSite4D y ν))] at h6
      push_cast
      linarith
  intro y y' hy hy'
  obtain ⟨s, hs⟩ := hy
  obtain ⟨s', hs'⟩ := hy'
  have h1 := key _ (fun i ↦ (s i : ℕ)) (fun i ↦ by have := (s i).isLt; omega) rfl y hs
  have h2 := key _ (fun i ↦ (s' i : ℕ)) (fun i ↦ by have := (s' i).isLt; omega) rfl y' hs'
  have h3 : ∀ s : Fin 4 → Fin 3, ((∑ i, (s i : ℕ) : ℕ) : ℝ) ≤ 8 := fun s ↦ by
    have h4 : ∑ i, (s i : ℕ) ≤ ∑ _i : Fin 4, 2 := sum_le_sum fun i _ ↦ by
      have := (s i).isLt
      omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
    exact_mod_cast h4
  have h4 := mul_le_mul_of_nonneg_right (h3 s) t0
  have h5 := mul_le_mul_of_nonneg_right (h3 s') t0
  have h6 := norm_sub_le_norm_sub_add_norm_sub (f y)
    (f fun μ ↦ (coarseOf L z : Site4D Nc) μ + 1) (f y')
  rw [norm_sub_rev (f fun μ ↦ (coarseOf L z : Site4D Nc) μ + 1) (f y')] at h6
  linarith

/-- **(4) `exists_common_gauge`.** ONE GAUGE FOR TWO PAIRS of a fine field and frames over one
    coarse lattice. For any two families of frames there is a turn of the fine lattice such that, at
    a fine site where the passages at all coarse sites near it are within `T ≤ 1 / 2` of one
    another, the frames of the first pair and of the turned second pair are within `2 T`, and the
    links from this site are within four times the differences of the framed links and `T / L`. -/
theorem exists_common_gauge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (r₁ r₂ : Site4D Nc × Site4D Nf → SU2Group) : ∃ g : Site4D Nf → SU2Group,
      ∀ (z : Site4D Nf) (T : ℝ), 0 ≤ T → T ≤ 1 / 2 →
        (∀ y y', NearBlock L y z → NearBlock L y' z →
          ‖passage r₁ r₂ (y, z) - passage r₁ r₂ (y', z)‖ ≤ T) →
        (∀ y, NearBlock L y z →
          ‖quat (r₁ (y, z)) - quat (turnedFrames g r₂ (y, z))‖ ≤ 2 * T) ∧
        ∀ (U₁ U₂ : Link4D Nf → SU2Group) (μ : Fin 4) (B : ℝ),
          (∀ y, NearBlock L y z → NearBlock L y (shiftSite4D z μ) →
            ‖quat (framedLink U₁ (fun x ↦ r₁ (y, x)) (z, μ)) -
              quat (framedLink U₂ (fun x ↦ r₂ (y, x)) (z, μ))‖ ≤ B) →
          ‖quat (U₁ (z, μ)) - quat (turnedField g U₂ (z, μ))‖ ≤ 4 * (B + T / L) := by
  obtain ⟨g, hg⟩ := exists_turn fun z ↦ hatMean L (passage r₁ r₂) z
  exact ⟨g, fun z T T0 T1 hT ↦ ⟨fun y hy ↦ (norm_frames_sub_le hL hNf (hg z) hT hy).2,
    fun U₁ U₂ μ B hB ↦ norm_fields_sub_le hL hNf hg T0 T1 hT hB⟩⟩

end Gauge

end

end Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D
