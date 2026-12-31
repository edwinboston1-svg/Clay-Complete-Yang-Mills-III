/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
import Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
/-!
# The weight of a block step with frames is the exponential of its energies, up to counted numbers

Namespace
`Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D`.

## What it binds

`siteEnergy`, the energy of one coarse site of a block step of SU(2) with frames: the plaquettes of
its block, `α₁` times the noise of its links, `α₂ / L ^ 2` times the energy of its frames above the
least one (the module `ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D`);
`frameDensity`, the joint density of the frames and the coarse links of a step (root 2964), and its
product form `frameDensity_eq` with `smallBall`, the probability of a small ball of SU(2) (root
2967); `wilsonBoltzmann4D`, Wilson's weight.

## What it proves

1. `near_mass_eq`: the elements near given ones at the places of a finite set, with the probability
   `smallBall ε` for each place.
2. `siteEnergy_move_le`: a change of the links and of the frames near a coarse site by at most `η`
   raises its energy by at most `(256 + 24 α₁ + 5184 α₂) L ^ 4 η`.
3. `linkLaw_compare`: the law of one coarse link for two pairs of a field and its frames differs by
   the exponential of the difference of the noises, up to the factor `e / smallBall ε`.
   `frameNorm_compare`: the normalisation of the frames for two fields that agree off a set `P` of
   coarse sites differs by the exponential of the difference of the least energies, up to
   `e / smallBall ε` to the number of the frames that `P` reads.
4. `stepWeight`: THE WEIGHT OF A FINE FIELD AND THE FRAMES OF ONE STEP over a coarse field, Wilson's
   weight at the coupling `β` times the joint density of the frames and the coarse links.
   `stepWeight_compare`: THE WEIGHTS OF TWO PAIRS THAT AGREE OFF `P` differ by the exponential of
   `β / 2` times the difference of their energies on `P`, up to the counted normalisations.

## The proof

The defects of all plaquettes are half the plaquettes of all blocks, each plane being counted in
both orders, so Wilson's weight is the exponential of the first part of the energies. The law of a
coarse link has the exponential of its noise over an integral over SU(2), which lies between
`smallBall ε / e` and one. The normalisation of the frames is an integral over all frames of the
exponential of the energy of the frames; near a pair of least energy it is bounded from below at the
places that `P` reads, and at the other places the two integrands agree.

## The row

Root 2927 compares Wilson's weight with one plaquette energy. Here the weight has the normalised
density of the frames and of the coarse links of a step besides, and the normalisations, which
depend on the fine field, enter as counted numbers: `4 #P` for the links and the number of the
frames that `P` reads.

## The constants at the values the hypotheses force

For a window of `m ^ 4` coarse sites, `ε` of the order `(β m ^ 4 L ^ 4) ^ (-2)` meets both
conditions, and `smallBall ε` is at least a number times `ε ^ 4` (root 2967, `smallBall_ge`).
AGAINST THE QUANTITY IT STANDS BESIDE: the logarithm of the counted numbers is of the order
`(m L) ^ 4 log (β m L)`, against `β / 2` times an energy; an energy of the order
`(m L) ^ 4 log (β m L) / β` outweighs them, which is small for `β` above a power of `L`.

## The controls

`P` empty: the two weights agree and all factors are at least one. The same pair twice: the
exponential is one. `α₁ = α₂ = 0`: Wilson's weight alone. The forged claim leaves the normalisation
of the frames out of the factor: for a fine field with a larger least energy the normalisation is
smaller by an exponential.

## The field it works towards

The chance of a large energy inside a window of a block step at every outside, by the mechanism of
root 2926: an event whose fields can all save is rare. This chance is what the orders of the annulus
means (root 2371) ask at every level, in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`nearSet`; `mem_nearSet_iff`; `norm_sub_le_of_near`; `measurableSet_nearSet`; `measure_nearSet`;
`near_mass_eq`; `measurableSet_near`; `norm_mul_sub_le`; `norm_inv_sub_eq`; `norm_axisHol_sub_le`;
`noise_move_le`; `stepMean_move_le`; `siteNoise_move_le`; `blockPlaq_move_le`; `card_cube_le`;
`cornerEnergy_move_le`; `leastCorner_move_le`; `siteEnergy_move_le`; `linkDen`;
`integrable_linkDen`; `linkDen_le_one`; `linkDen_pos`; `linkDen_ge`; `linkLaw_eq`;
`linkLaw_compare`; `frameNorm`; `readFrames`; `mem_readFrames`; `exists_frames_near_least`;
`continuous_corner`; `continuous_frameWeight`; `restWeight`; `continuous_restWeight`;
`frameEnergy_split`; `restWeight_congr`; `frameNorm_le_rest`; `nearFrames`;
`measurableSet_nearFrames`; `near_energy_le`; `integral_near_mul_rest`; `rest_le_frameNorm`;
`frameNorm_compare`; `cell_symm`; `cell_self`; `sum_axes_eq`; `sum_defects_eq`; `StepAgree`;
`stepWeight`; `stepWeight_pos`; `wilson_compare`; `prod_linkLaw_compare`; `frames_compare`;
`stepWeight_compare`.

## The domain of the statements

SU(2) in four dimensions; every `L ≥ 1`, every torus with the sides `L * Nc μ`, `4 ≤ Nc μ`; every
fine field, all frames, every coarse field; `α₁`, `α₂`, `β` nonnegative.
-/

set_option autoImplicit false

namespace Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D



noncomputable section

open MeasureTheory Function
open scoped Quaternion ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne offOne_nonneg cell cell_nonneg squareHol squareHol_one)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub quat_inv)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (norm_quat_sub_sq continuous_quat smallBall smallBall_le_one smallBall_pos exists_noise_le
  continuous_cornerEnergy integral_mul_of_disjoint frameDensity_eq
  continuous_noise card_cubeLinks_le_side)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Elements near given ones -/

section Near

/-- **(1) `nearSet`.** The elements of SU(2) whose defect against `g` is at most `ε`. -/
def nearSet (ε : ℝ) (g : SU2Group) : Set SU2Group := {v | 2 - χ (v * g⁻¹) ≤ ε}

theorem mem_nearSet_iff {ε : ℝ} {g v : SU2Group} :
    v ∈ nearSet ε g ↔ ‖quat v - quat g‖ ^ 2 ≤ ε := by
  rw [norm_quat_sub_sq]
  rfl

theorem norm_sub_le_of_near {ε : ℝ} {g v : SU2Group} (h : v ∈ nearSet ε g) :
    ‖quat v - quat g‖ ≤ √ε :=
  Real.le_sqrt_of_sq_le (mem_nearSet_iff.mp h)

theorem measurableSet_nearSet (ε : ℝ) (g : SU2Group) : MeasurableSet (nearSet ε g) := by
  have h1 : nearSet ε g = {v | ‖quat v - quat g‖ ^ 2 ≤ ε} := Set.ext fun _ ↦ mem_nearSet_iff
  rw [h1]
  exact (isClosed_le ((continuous_quat.sub continuous_const).norm.pow 2)
    continuous_const).measurableSet

theorem measure_nearSet (ε : ℝ) (g : SU2Group) :
    (probHaar SU2Group).real (nearSet ε g) = smallBall ε := by
  have h1 := measure_preimage_mul_right (probHaar SU2Group) g⁻¹ {u : SU2Group | 2 - χ u ≤ ε}
  unfold smallBall
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal h1

/-- **(1) `near_mass_eq`.** The elements of a product of copies of SU(2) that are near given ones at
    the places of `Q` have the probability `smallBall ε ^ #Q`. -/
theorem near_mass_eq {I : Type*} [Fintype I] (Q : Finset I) (q : I → SU2Group) (ε : ℝ) :
    (Measure.pi fun _ : I ↦ probHaar SU2Group).real {x | ∀ i ∈ Q, x i ∈ nearSet ε (q i)} =
      smallBall ε ^ Q.card := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : I → Set SU2Group, ∀ i, S i =
      if i ∈ Q then nearSet ε (q i) else Set.univ := ⟨_, fun _ ↦ rfl⟩
  have h1 : {x : I → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε (q i)} = Set.pi Set.univ S := by
    ext x
    constructor
    · intro hx i _
      rw [hS]
      by_cases hi : i ∈ Q
      · simp only [hi, ↓reduceIte]
        exact hx i hi
      · simp only [hi, ↓reduceIte]
        exact Set.mem_univ _
    · intro hx i hi
      have h2 := hx i (Set.mem_univ i)
      rw [hS] at h2
      simp only [hi, ↓reduceIte] at h2
      exact h2
  have h2 : ∀ i, ((probHaar SU2Group) (S i)).toReal = if i ∈ Q then smallBall ε else 1 := by
    intro i
    rw [hS]
    by_cases hi : i ∈ Q
    · simp only [hi, ↓reduceIte]
      rw [← measureReal_def]
      exact measure_nearSet ε (q i)
    · simp only [hi, ↓reduceIte, measure_univ, ENNReal.toReal_one]
  rw [h1, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [h2]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem measurableSet_near {I : Type*} (Q : Finset I) (q : I → SU2Group) (ε : ℝ) :
    MeasurableSet {x : I → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε (q i)} := by
  have h1 : {x : I → SU2Group | ∀ i ∈ Q, x i ∈ nearSet ε (q i)} =
      ⋂ i ∈ Q, (fun x : I → SU2Group ↦ x i) ⁻¹' nearSet ε (q i) := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [h1]
  exact Finset.measurableSet_biInter Q fun i _ ↦
    measurable_pi_apply i (measurableSet_nearSet ε (q i))

end Near

/-! ## Section 2. The energies of a site move by a multiple of the largest move of a link -/

section Moves

theorem norm_mul_sub_le (g h g' h' : SU2Group) : ‖quat (g * h) - quat (g' * h')‖ ≤
    ‖quat g - quat g'‖ + ‖quat h - quat h'‖ := by
  have e : quat (g * h) - quat (g' * h') = (quat g - quat g') * quat h +
      quat g' * (quat h - quat h') := by
    rw [quat_mul, quat_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]

theorem norm_inv_sub_eq (g h : SU2Group) : ‖quat g⁻¹ - quat h⁻¹‖ = ‖quat g - quat h‖ := by
  have e : quat g⁻¹ - quat h⁻¹ = quat g⁻¹ * (quat h - quat g) * quat h⁻¹ := by
    rw [mul_sub, sub_mul, ← quat_mul, ← quat_mul, ← quat_mul, ← quat_mul, mul_inv_cancel_right,
      inv_mul_cancel, one_mul]
  rw [e, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one, norm_sub_rev]

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group} {y : Site4D Nc} {η : ℝ}

omit [∀ μ, NeZero (Nf μ)] in
theorem norm_axisHol_sub_le {z : Site4D Nf} {ν : Fin 4} (n : ℕ)
    (h : ∀ i < n, ‖quat (U' (along z ν i, ν)) - quat (U (along z ν i, ν))‖ ≤ η) :
    ‖quat (axisHol U' z ν n) - quat (axisHol U z ν n)‖ ≤ n * η := by
  induction n with
  | zero =>
    rw [axisHol_zero, axisHol_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [axisHol_succ, axisHol_succ]
    have h1 := ih fun i hi ↦ h i (by omega)
    have h2 := h n (Nat.lt_succ_self n)
    refine (norm_mul_sub_le _ _ _ _).trans ?_
    push_cast
    linarith

/-- **(2) `noise_move_le`.** The noise of an element moves by at most twice the move of the mean. -/
theorem noise_move_le (M M' : ℍ) {q : ℍ} (hq : ‖q‖ = 1) :
    noise M' q ≤ noise M q + 2 * ‖M' - M‖ := by
  have h1 : ‖M'‖ ≤ ‖M‖ + ‖M' - M‖ := by
    have h2 := norm_add_le M (M' - M)
    rwa [add_sub_cancel] at h2
  have h3 : inner ℝ M q ≤ inner ℝ M' q + ‖M' - M‖ := by
    have h4 : inner ℝ (M - M') q ≤ ‖M - M'‖ * ‖q‖ := real_inner_le_norm _ _
    rw [inner_sub_left, hq, mul_one, norm_sub_rev] at h4
    linarith
  unfold noise
  linarith

/-- **(2) `stepMean_move_le`.** The mean of the framed lines of a coarse link moves by at most
    `L + 2` times the largest move of a link near its first end or of a frame of its two ends. -/
theorem stepMean_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {ν : Fin 4}
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ η)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ η)
    (hr' : ∀ z, NearBlock L (shiftSite4D y ν) z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ η) :
    ‖stepMean L (blockWeight L) U' r' (y, ν) - stepMean L (blockWeight L) U r (y, ν)‖ ≤
      (L + 2) * η := by
  have h1 : stepMean L (blockWeight L) U' r' (y, ν) - stepMean L (blockWeight L) U r (y, ν) =
      ∑ z, blockWeight L ((y, ν) : Link4D Nc) z •
        (quat (framedLine L U' r' (y, ν) z) - quat (framedLine L U r (y, ν) z)) := by
    unfold stepMean
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ (smul_sub _ _ _).symm
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ z : Site4D Nf, ‖blockWeight L ((y, ν) : Link4D Nc) z •
      (quat (framedLine L U' r' (y, ν) z) - quat (framedLine L U r (y, ν) z))‖ ≤
      blockWeight L ((y, ν) : Link4D Nc) z * ((L + 2) * η) := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (blockWeight_nonneg L _ z)]
    by_cases hz : (coarseOf L z : Site4D Nc) = y
    · refine mul_le_mul_of_nonneg_left ?_ (blockWeight_nonneg L _ z)
      obtain ⟨a, ha, h2⟩ := exists_place_of_block hL hNf hz
      have h3 : NearBlock L y z := by
        rw [h2]
        exact nearBlock_pt hL hNf y fun μ ↦ by
          have h4 := ha μ
          omega
      have h4 : NearBlock L (shiftSite4D y ν) (along z ν L) := by
        refine ⟨fun _ ↦ 1, fun μ ↦ ?_⟩
        have h5 : (coarseOf L (along z ν L) : Site4D Nc) = shiftSite4D y ν := by
          have h6 : (coarseOf L (pt (blockBase L y : Site4D Nf)
              (Function.update a ν (a ν + L))) : Site4D Nc) = pt y fun μ ↦
                Function.update a ν (a ν + L) μ / L := funext fun μ ↦ coarseOf_pt hL hNf y _ μ
          have h7 : (fun μ ↦ Function.update a ν (a ν + L) μ / L) =
              Function.update (fun _ ↦ 0) ν (0 + 1) := funext fun μ ↦ by
            by_cases hμ : μ = ν
            · subst hμ
              rw [Function.update_self, Function.update_self, Nat.add_div_right _ hL,
                Nat.div_eq_of_lt (ha μ)]
            · rw [Function.update_of_ne hμ, Function.update_of_ne hμ, Nat.div_eq_of_lt (ha μ)]
          have h8 : pt y (fun _ ↦ 0) = y := funext fun μ ↦ by
            change y μ + ((0 : ℕ) : ZMod (Nc μ)) = y μ
            rw [Nat.cast_zero, add_zero]
          rw [h2, along_pt, h6, h7, ← shift_pt y (fun _ ↦ 0) ν, h8]
        rw [h5]
        change shiftSite4D y ν μ + 1 = shiftSite4D y ν μ + ((1 : ℕ) : ZMod (Nc μ))
        rw [Nat.cast_one]
      have h5 : ‖quat (axisHol U' z ν L) - quat (axisHol U z ν L)‖ ≤ L * η :=
        norm_axisHol_sub_le L fun i hi ↦ hU _ ν (by
          rw [h2, along_pt]
          exact nearBlock_pt hL hNf y (update_lt_two_mul ha ν (by omega)))
      have h6 := hr z h3
      have h7 := hr' _ h4
      change ‖quat ((r' (y, z))⁻¹ * axisHol U' z ν L * r' (shiftSite4D y ν, along z ν L)) -
        quat ((r (y, z))⁻¹ * axisHol U z ν L * r (shiftSite4D y ν, along z ν L))‖ ≤ _
      have h8 := norm_mul_sub_le ((r' (y, z))⁻¹ * axisHol U' z ν L)
        (r' (shiftSite4D y ν, along z ν L)) ((r (y, z))⁻¹ * axisHol U z ν L)
        (r (shiftSite4D y ν, along z ν L))
      have h9 := norm_mul_sub_le (r' (y, z))⁻¹ (axisHol U' z ν L) (r (y, z))⁻¹
        (axisHol U z ν L)
      rw [norm_inv_sub_eq] at h9
      linarith
    · have h4 : blockWeight L ((y, ν) : Link4D Nc) z = 0 := by
        unfold blockWeight
        exact ite_eq_right hz
      rw [h4, zero_mul, zero_mul]
  refine (Finset.sum_le_sum fun z _ ↦ h2 z).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sum_blockWeight_eq_one hL hNf, one_mul]

/-- **(2) `siteNoise_move_le`.** The noises of the four links of a coarse site. -/
theorem siteNoise_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (V : Link4D Nc → SU2Group)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ η)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ η)
    (hr' : ∀ ν z, NearBlock L (shiftSite4D y ν) z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ η) :
    siteNoise L U' r' V y ≤ siteNoise L U r V y + 8 * ((L + 2) * η) := by
  unfold siteNoise
  have h1 : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
      noise (stepMean L (blockWeight L) U' r' (y, ν)) (quat (V (y, ν))) ≤
        noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) +
          2 * ((L + 2) * η) := by
    intro ν _
    have h2 := noise_move_le (stepMean L (blockWeight L) U r (y, ν))
      (stepMean L (blockWeight L) U' r' (y, ν)) (norm_quat (V (y, ν)))
    have h3 := stepMean_move_le hL hNf hU hr (hr' ν)
    linarith
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **(2) `blockPlaq_move_le`.** The plaquettes of the block of a coarse site. -/
theorem blockPlaq_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hη : 0 ≤ η)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ η) :
    blockPlaq L U' y ≤ blockPlaq L U y + 256 * (L : ℝ) ^ 4 * η := by
  classical
  have h1 : ∀ z ∈ Finset.univ.filter (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y),
      ∀ κ i, cell quatHom U' z κ i ^ 2 ≤ cell quatHom U z κ i ^ 2 + 16 * η := by
    intro z hz κ i
    obtain ⟨a, ha, h2⟩ := exists_place_of_block hL hNf (Finset.mem_filter.mp hz).2
    have hz0 : NearBlock L y z := by
      rw [h2]
      exact nearBlock_pt hL hNf y fun μ ↦ by
        have h3 := ha μ
        omega
    have hz1 : ∀ κ, NearBlock L y (shiftSite4D z κ) := fun κ ↦ by
      rw [h2, shift_pt]
      exact nearBlock_pt hL hNf y (update_lt_two_mul ha κ hL)
    have h3 : cell quatHom U' z κ i ≤ cell quatHom U z κ i + 4 * η := by
      rw [cell_eq_norm_sub, cell_eq_norm_sub, ← quat_mul, ← quat_mul, ← quat_mul, ← quat_mul]
      have h4 := norm_mul_sub_le (U' (z, κ)) (U' (shiftSite4D z κ, i)) (U (z, κ))
        (U (shiftSite4D z κ, i))
      have h5 := norm_mul_sub_le (U' (z, i)) (U' (shiftSite4D z i, κ)) (U (z, i))
        (U (shiftSite4D z i, κ))
      have h6 := hU z κ hz0
      have h7 := hU _ i (hz1 κ)
      have h8 := hU z i hz0
      have h9 := hU _ κ (hz1 i)
      have h10 := norm_sub_le_norm_sub_add_norm_sub
        (quat (U' (z, κ) * U' (shiftSite4D z κ, i)))
        (quat (U (z, κ) * U (shiftSite4D z κ, i)))
        (quat (U' (z, i) * U' (shiftSite4D z i, κ)))
      have h11 := norm_sub_le_norm_sub_add_norm_sub
        (quat (U (z, κ) * U (shiftSite4D z κ, i)))
        (quat (U (z, i) * U (shiftSite4D z i, κ)))
        (quat (U' (z, i) * U' (shiftSite4D z i, κ)))
      have h12 := norm_sub_rev (quat (U (z, i) * U (shiftSite4D z i, κ)))
        (quat (U' (z, i) * U' (shiftSite4D z i, κ)))
      linarith
    have h4 := cell_nonneg quatHom U z κ i
    have h5 := cell_nonneg quatHom U' z κ i
    have h6 : cell quatHom U z κ i ≤ 2 := le_of_sq_le_sq (by
      have h7 := cell_le_two U z κ i
      linarith) (by norm_num)
    have h7 : cell quatHom U' z κ i ≤ 2 := le_of_sq_le_sq (by
      have h7 := cell_le_two U' z κ i
      linarith) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h6) hη, mul_nonneg (sub_nonneg.mpr h7) hη,
      mul_le_mul_of_nonneg_right h3 (add_nonneg h5 h4)]
  have h2 : (Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y).card ≤
      L ^ 4 := by
    have h3 : (Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y) ⊆
        (boxN (fun _ ↦ 0) L).image (pt (blockBase L y : Site4D Nf)) := by
      intro z hz
      obtain ⟨a, ha, h4⟩ := exists_place_of_block hL hNf (Finset.mem_filter.mp hz).2
      exact Finset.mem_image.mpr ⟨a, mem_boxN.mpr fun μ ↦ ⟨Nat.zero_le _, by
        have h5 := ha μ
        omega⟩, h4.symm⟩
    exact (Finset.card_le_card h3).trans (Finset.card_image_le.trans (le_of_eq (card_boxN _ _)))
  have h3 : ((Finset.univ.filter fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc) = y).card : ℝ) ≤
      (L : ℝ) ^ 4 := by exact_mod_cast h2
  unfold blockPlaq
  refine (Finset.sum_le_sum fun z hz ↦ Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum fun i _ ↦
    h1 z hz κ i).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 256 * η by positivity)
  push_cast
  linarith

/-- The number of the links of the cube of a coarse site. -/
theorem card_cube_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 324 * (L : ℝ) ^ 4 := by
  have h1 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ ((4 * (3 * L) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast card_cubeLinks_le_side hL hNf hNc y
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

omit [∀ μ, NeZero (Nc μ)] in
/-- **(2) `cornerEnergy_move_le`.** The energy of the frames of a coarse site when the links of its
    cube move by at most `ηl` and its frames by at most `ηf`. -/
theorem cornerEnergy_move_le {ηl ηf : ℝ} (hηl : 0 ≤ ηl) (hηf : 0 ≤ ηf)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ ηl)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ ηf) :
    cornerEnergy (cubeLinks L) U' r' y ≤ cornerEnergy (cubeLinks L) U r y +
      4 * (ηl + 2 * ηf) * ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) := by
  classical
  rw [cornerEnergy_eq_sum_sq, cornerEnergy_eq_sum_sq]
  have h1 : ∀ e ∈ (cubeLinks L y : Finset (Link4D Nf)),
      offOne quatHom (framedLink U' (fun z ↦ r' (y, z)) e) ^ 2 ≤
        offOne quatHom (framedLink U (fun z ↦ r (y, z)) e) ^ 2 + 4 * (ηl + 2 * ηf) := by
    intro e he
    unfold cubeLinks at he
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp he
    have h4 := hU e.1 e.2 h2
    have h5 := hr e.1 h2
    have h6 := hr _ h3
    have h7 := norm_mul_sub_le ((r' (y, e.1))⁻¹ * U' e) (r' (y, shiftSite4D e.1 e.2))
      ((r (y, e.1))⁻¹ * U e) (r (y, shiftSite4D e.1 e.2))
    have h8 := norm_mul_sub_le (r' (y, e.1))⁻¹ (U' e) (r (y, e.1))⁻¹ (U e)
    rw [norm_inv_sub_eq] at h8
    have h9 : offOne quatHom (framedLink U' (fun z ↦ r' (y, z)) e) ≤
        offOne quatHom (framedLink U (fun z ↦ r (y, z)) e) + (ηl + 2 * ηf) := by
      have h10 := norm_sub_le_norm_sub_add_norm_sub
        (quat ((r' (y, e.1))⁻¹ * U' e * r' (y, shiftSite4D e.1 e.2)))
        (quat ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2))) 1
      change ‖quat ((r' (y, e.1))⁻¹ * U' e * r' (y, shiftSite4D e.1 e.2)) - 1‖ ≤
        ‖quat ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)) - 1‖ + (ηl + 2 * ηf)
      have h11 : ‖quat (U' e) - quat (U e)‖ ≤ ηl := h4
      linarith
    have h10 : ∀ g : SU2Group, offOne quatHom g ≤ 2 := fun g ↦ by
      unfold offOne
      refine (norm_sub_le _ _).trans ?_
      have h11 : ‖quatHom g‖ = 1 := norm_quat g
      rw [h11, norm_one]
      norm_num
    have h11 := offOne_nonneg quatHom (framedLink U (fun z ↦ r (y, z)) e)
    have h12 := offOne_nonneg quatHom (framedLink U' (fun z ↦ r' (y, z)) e)
    have h13 := h10 (framedLink U (fun z ↦ r (y, z)) e)
    have h14 := h10 (framedLink U' (fun z ↦ r' (y, z)) e)
    have h15 : 0 ≤ ηl + 2 * ηf := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h13) h15, mul_nonneg (sub_nonneg.mpr h14) h15,
      mul_le_mul_of_nonneg_right h9 (add_nonneg h12 h11)]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

omit [∀ μ, NeZero (Nc μ)] in
/-- **(2) `leastCorner_move_le`.** The least energy of the frames of a coarse site. -/
theorem leastCorner_move_le (hη : 0 ≤ η)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ η) :
    leastCorner L U' y ≤ leastCorner L U y +
      4 * η * ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun r ↦ ?_
  have h1 := cornerEnergy_move_le (U := U) (U' := U') (r := r) (r' := r) hη le_rfl hU
    fun z _ ↦ by rw [sub_self, norm_zero]
  have h2 := leastCorner_le L U' r y
  linarith

/-- **(2) `siteEnergy_move_le`.** THE ENERGY OF A COARSE SITE WHEN ALL LINKS AND FRAMES IT READS
    MOVE BY AT MOST `η`: it rises by at most `(256 + 24 α₁ + 5184 α₂) L ^ 4 η`. -/
theorem siteEnergy_move_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {α₁ α₂ : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hη : 0 ≤ η) (V : Link4D Nc → SU2Group)
    (hU : ∀ z μ, NearBlock L y z → ‖quat (U' (z, μ)) - quat (U (z, μ))‖ ≤ η)
    (hr : ∀ z, NearBlock L y z → ‖quat (r' (y, z)) - quat (r (y, z))‖ ≤ η)
    (hr' : ∀ ν z, NearBlock L (shiftSite4D y ν) z →
      ‖quat (r' (shiftSite4D y ν, z)) - quat (r (shiftSite4D y ν, z))‖ ≤ η) :
    siteEnergy α₁ α₂ L U' r' V y ≤
      siteEnergy α₁ α₂ L U r V y + (256 + 24 * α₁ + 5184 * α₂) * (L : ℝ) ^ 4 * η := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have h3 := blockPlaq_move_le hL hNf hη hU
  have h4 := siteNoise_move_le hL hNf V hU hr hr'
  have h5 := cornerEnergy_move_le (U := U) (U' := U') (r := r) (r' := r') hη hη hU hr
  have h6 := leastCorner_move_le (U := U') (U' := U) (y := y) hη fun z μ hz ↦ by
    rw [norm_sub_rev]
    exact hU z μ hz
  have h7 := card_cube_le hL hNf hNc y
  have h8 : frameExcess L U' r' y ≤ frameExcess L U r y + 5184 * (L : ℝ) ^ 4 * η := by
    have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 16 * η by positivity)
    unfold frameExcess
    linarith
  have h9 : frameExcess L U' r' y / (L : ℝ) ^ 2 ≤
      frameExcess L U r y / (L : ℝ) ^ 2 + 5184 * (L : ℝ) ^ 4 * η := by
    refine (div_le_div_of_nonneg_right h8 (sq_nonneg _)).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (div_le_self (by positivity) hL2)
  have h10 : siteNoise L U' r' V y ≤ siteNoise L U r V y + 24 * (L : ℝ) ^ 4 * η := by
    have h11 := mul_le_mul_of_nonneg_right
      (show 8 * ((L : ℝ) + 2) ≤ 24 * (L : ℝ) ^ 4 by linarith) hη
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 h₁
  have h12 := mul_le_mul_of_nonneg_left h9 h₂
  unfold siteEnergy
  linarith

end Moves

/-! ## Section 3. The normalisations of a step -/

section Norms

/-- **(3) `linkDen`.** The integral over the group of the density `exp (- 2 a noise)` of a coarse
    link round the mean `M`. -/
def linkDen (a : ℝ) (M : ℍ) : ℝ :=
  ∫ u, Real.exp (-(2 * a * noise M (quat u))) ∂probHaar SU2Group

theorem integrable_linkDen (a : ℝ) (M : ℍ) :
    Integrable (fun u ↦ Real.exp (-(2 * a * noise M (quat u)))) (probHaar SU2Group) :=
  integrable_cont (Real.continuous_exp.comp (continuous_const.mul (continuous_noise M)).neg)

theorem linkDen_le_one {a : ℝ} (ha : 0 ≤ a) (M : ℍ) : linkDen a M ≤ 1 := by
  have h1 : linkDen a M ≤ ∫ _u : SU2Group, (1 : ℝ) ∂probHaar SU2Group :=
    integral_mono (integrable_linkDen a M) (integrable_const _) fun u ↦ by
      have h2 : 0 ≤ 2 * a * noise M (quat u) :=
        mul_nonneg (by positivity) (noise_nonneg (norm_quat u))
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h2)
  refine h1.trans (le_of_eq ?_)
  rw [integral_const, probReal_univ, one_smul]

theorem linkDen_pos (a : ℝ) (M : ℍ) : 0 < linkDen a M :=
  integral_exp_pos (integrable_linkDen a M)

/-- **(3) `linkDen_ge`.** The normalisation of a coarse link is at least `exp (- 1)` times the
    probability of the elements near a given one. -/
theorem linkDen_ge {a ε : ℝ} (ha : 0 ≤ a) (hε : a * ε ≤ 1) {M : ℍ} (hM : ‖M‖ ≤ 1) :
    Real.exp (-1) * smallBall ε ≤ linkDen a M := by
  obtain ⟨g, hg⟩ := exists_noise_le hM
  have h1 : ∫ u, (nearSet ε g).indicator (fun _ ↦ Real.exp (-1)) u ∂probHaar SU2Group =
      Real.exp (-1) * smallBall ε := by
    rw [integral_indicator_const _ (measurableSet_nearSet ε g), measure_nearSet, smul_eq_mul,
      mul_comm]
  rw [← h1]
  refine integral_mono ((integrable_const _).indicator (measurableSet_nearSet ε g))
    (integrable_linkDen a M) fun u ↦ ?_
  by_cases hu : u ∈ nearSet ε g
  · change (nearSet ε g).indicator (fun _ ↦ Real.exp (-1)) u ≤ _
    rw [Set.indicator_of_mem hu]
    have h2 : 2 - χ (u * g⁻¹) ≤ ε := hu
    have h3 := mul_le_mul_of_nonneg_left ((hg u).trans h2) ha
    exact Real.exp_le_exp.mpr (by linarith)
  · change (nearSet ε g).indicator (fun _ ↦ Real.exp (-1)) u ≤ _
    rw [Set.indicator_of_notMem hu]
    exact (Real.exp_pos _).le

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **(3) `linkLaw_eq`.** The law of a coarse link by its noise. -/
theorem linkLaw_eq (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (v : SU2Group) :
    linkLaw χ a L w U r ℓ v = Real.exp (-(2 * a * noise (stepMean L w U r ℓ) (quat v))) /
      linkDen a (stepMean L w U r ℓ) := by
  have h1 : ∀ u : SU2Group, Real.exp (a * linePull χ L w U r ℓ u) =
      Real.exp (2 * a * ‖stepMean L w U r ℓ‖) *
        Real.exp (-(2 * a * noise (stepMean L w U r ℓ) (quat u))) := fun u ↦ by
    rw [linePull_eq, ← Real.exp_add]
    congr 1
    ring
  unfold linkLaw linkDen
  simp only [h1]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **(3) `linkLaw_compare`.** Two laws of one coarse link differ by the exponential of the
    difference of the noises, up to one normalisation. -/
theorem linkLaw_compare {a ε : ℝ} (ha : 0 ≤ a) (hε0 : 0 < ε) (hε : a * ε ≤ 1) {L : ℕ}
    {w : Link4D Nc → Site4D Nf → ℝ} (U U' : Link4D Nf → SU2Group)
    (r r' : Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc)
    (hM : ‖stepMean L w U' r' ℓ‖ ≤ 1) (v : SU2Group) :
    linkLaw χ a L w U' r' ℓ v ≤ Real.exp 1 / smallBall ε *
      Real.exp (2 * a * (noise (stepMean L w U r ℓ) (quat v) -
        noise (stepMean L w U' r' ℓ) (quat v))) * linkLaw χ a L w U r ℓ v := by
  have hs := smallBall_pos hε0
  rw [linkLaw_eq, linkLaw_eq]
  obtain ⟨n, hn⟩ : ∃ n, n = noise (stepMean L w U r ℓ) (quat v) := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = noise (stepMean L w U' r' ℓ) (quat v) := ⟨_, rfl⟩
  rw [← hn, ← hn']
  have h1 := linkDen_ge ha hε hM
  have h2 := linkDen_le_one ha (stepMean L w U r ℓ)
  have h3 := linkDen_pos a (stepMean L w U r ℓ)
  have h4 : Real.exp (-(2 * a * n')) / linkDen a (stepMean L w U' r' ℓ) ≤
      Real.exp (-(2 * a * n')) / (Real.exp (-1) * smallBall ε) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h1
  have h5 : Real.exp (-(2 * a * n)) ≤ Real.exp (-(2 * a * n)) / linkDen a (stepMean L w U r ℓ) :=
    le_div_self (Real.exp_pos _).le h3 h2
  refine h4.trans ?_
  have h6 : Real.exp (-(2 * a * n')) / (Real.exp (-1) * smallBall ε) =
      Real.exp 1 / smallBall ε * Real.exp (2 * a * (n - n')) * Real.exp (-(2 * a * n)) := by
    have h7 : Real.exp (-(2 * a * n')) = Real.exp (2 * a * (n - n')) * Real.exp (-(2 * a * n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h7, Real.exp_neg 1]
    field_simp
  rw [h6]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

variable [∀ μ, NeZero (Nc μ)]

/-- **(3) `frameNorm`.** The integral over all frames of the exponential of their energies. -/
def frameNorm (L : ℕ) (m : ℝ) (U : Link4D Nf → SU2Group) : ℝ :=
  ∫ r, Real.exp (-(m * frameEnergy χ (cubeLinks L : Site4D Nc → Finset (Link4D Nf)) U r))
    ∂frameHaar SU2Group Nf Nc

open scoped Classical in
/-- **(3) `readFrames`.** The frames that the energies of the coarse sites of `P` read. -/
def readFrames (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (L : ℕ) (P : Finset (Site4D Nc)) :
    Finset (Site4D Nc × Site4D Nf) := Finset.univ.filter fun p ↦ p.1 ∈ P ∧ NearBlock L p.1 p.2

theorem mem_readFrames {L : ℕ} {P : Finset (Site4D Nc)} {p : Site4D Nc × Site4D Nf} :
    p ∈ readFrames Nf L P ↔ p.1 ∈ P ∧ NearBlock L p.1 p.2 := by
  classical
  unfold readFrames
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

omit [∀ μ, NeZero (Nc μ)] in
/-- Frames of least energy up to a given number. -/
theorem exists_frames_near_least (L : ℕ) (U : Link4D Nf → SU2Group) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : Site4D Nc × Site4D Nf → SU2Group, ∀ y,
      cornerEnergy (cubeLinks L) U q y ≤ leastCorner L U y + τ := by
  have h1 : ∀ y : Site4D Nc, ∃ r : Site4D Nc × Site4D Nf → SU2Group,
      cornerEnergy (cubeLinks L) U r y < leastCorner L U y + τ := fun y ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hτ)
  choose r hr using h1
  exact ⟨fun p ↦ r p.1 p, fun y ↦ (hr y).le⟩

omit [∀ μ, NeZero (Nc μ)] in
theorem continuous_corner (L : ℕ) (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦ cornerEnergy (cubeLinks L) U r y := by
  have h1 : Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦ (U, r) :=
    continuous_const.prodMk continuous_id
  have h2 := (continuous_cornerEnergy (cubeLinks L) y).comp h1
  exact h2

theorem continuous_frameWeight (L : ℕ) (m : ℝ) (U : Link4D Nf → SU2Group) :
    Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦
      Real.exp (-(m * frameEnergy χ (cubeLinks L) U r)) := by
  have h1 : (fun r : Site4D Nc × Site4D Nf → SU2Group ↦ frameEnergy χ (cubeLinks L) U r) =
      fun r ↦ ∑ y, cornerEnergy (cubeLinks L) U r y := funext fun r ↦ frameEnergy_eq _ U r
  have h2 : Continuous fun r : Site4D Nc × Site4D Nf → SU2Group ↦
      frameEnergy χ (cubeLinks L) U r := by
    rw [h1]
    exact continuous_finsetSum _ fun y _ ↦ continuous_corner L U y
  exact Real.continuous_exp.comp (continuous_const.mul h2).neg

/-- **(3) `restWeight`.** The exponential of the energies of the frames of the sites off `P`. -/
def restWeight (L : ℕ) (m : ℝ) (P : Finset (Site4D Nc)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : ℝ :=
  Real.exp (-(m * ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U r y))

theorem continuous_restWeight (L : ℕ) (m : ℝ) (P : Finset (Site4D Nc))
    (U : Link4D Nf → SU2Group) : Continuous (restWeight L m P U) :=
  Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun y _ ↦ continuous_corner L U y)).neg

theorem frameEnergy_split (L : ℕ) (P : Finset (Site4D Nc)) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    frameEnergy χ (cubeLinks L) U r = ∑ y ∈ P, cornerEnergy (cubeLinks L) U r y +
      ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U r y := by
  rw [frameEnergy_eq, Finset.sum_add_sum_compl]

/-- The energies off `P` for two fine fields that agree on the cubes off `P`. -/
theorem restWeight_congr {L : ℕ} (m : ℝ) (P : Finset (Site4D Nc)) {U U' : Link4D Nf → SU2Group}
    (hUU : ∀ y, y ∉ P → ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ))
    (r : Site4D Nc × Site4D Nf → SU2Group) : restWeight L m P U' r = restWeight L m P U r := by
  classical
  have h1 : ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U' r y =
      ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U r y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    unfold cornerEnergy
    refine Finset.sum_congr rfl fun e he ↦ ?_
    unfold cubeLinks at he
    have h1 : U' e = U e :=
      hUU y (Finset.mem_compl.mp hy) e.1 e.2 (Finset.mem_filter.mp he).2.1
    rw [h1]
  unfold restWeight
  rw [h1]

/-- **(3) `frameNorm_le_rest`.** The normalisation of the frames times the exponential of the least
    energies on `P` is at most the integral of the weights off `P`. -/
theorem frameNorm_le_rest (L : ℕ) {m : ℝ} (hm : 0 ≤ m) (P : Finset (Site4D Nc))
    (U : Link4D Nf → SU2Group) :
    Real.exp (m * ∑ y ∈ P, leastCorner L U y) * frameNorm (Nc := Nc) L m U ≤
      ∫ r, restWeight L m P U r ∂frameHaar SU2Group Nf Nc := by
  unfold frameNorm
  rw [← integral_const_mul]
  refine integral_mono ((integrable_cont (continuous_frameWeight L m U)).const_mul _)
    (integrable_cont (continuous_restWeight L m P U)) fun r ↦ ?_
  change Real.exp (m * ∑ y ∈ P, leastCorner L U y) *
    Real.exp (-(m * frameEnergy χ (cubeLinks L) U r)) ≤ restWeight L m P U r
  unfold restWeight
  rw [← Real.exp_add, frameEnergy_split L P]
  refine Real.exp_le_exp.mpr ?_
  have h1 : ∑ y ∈ P, leastCorner L U y ≤ ∑ y ∈ P, cornerEnergy (cubeLinks L) U r y :=
    Finset.sum_le_sum fun y _ ↦ leastCorner_le L U r y
  have h2 := mul_le_mul_of_nonneg_left h1 hm
  linarith

/-- **(3) `nearFrames`.** The frames that are near given ones at the places that `P` reads. -/
def nearFrames (L : ℕ) (P : Finset (Site4D Nc)) (ε : ℝ) (q : Site4D Nc × Site4D Nf → SU2Group) :
    Set (Site4D Nc × Site4D Nf → SU2Group) :=
  {r | ∀ p ∈ readFrames Nf L P, r p ∈ nearSet ε (q p)}

theorem measurableSet_nearFrames (L : ℕ) (P : Finset (Site4D Nc)) (ε : ℝ)
    (q : Site4D Nc × Site4D Nf → SU2Group) : MeasurableSet (nearFrames L P ε q) :=
  measurableSet_near _ _ _

/-- The energies on `P` of frames near least ones. -/
theorem near_energy_le {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 4 ≤ Nc μ) {m ε : ℝ} (hm : 0 ≤ m) (hε0 : 0 < ε) (P : Finset (Site4D Nc))
    (hε : P.card * (m * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1) {U : Link4D Nf → SU2Group}
    {q : Site4D Nc × Site4D Nf → SU2Group}
    (hq : ∀ y, cornerEnergy (cubeLinks L) U q y ≤
      leastCorner L U y + 1296 * (L : ℝ) ^ 4 * √ε)
    {r : Site4D Nc × Site4D Nf → SU2Group} (hr : r ∈ nearFrames L P ε q) :
    m * ∑ y ∈ P, cornerEnergy (cubeLinks L) U r y ≤ m * ∑ y ∈ P, leastCorner L U y + 1 := by
  have hsε : 0 < √ε := Real.sqrt_pos.mpr hε0
  have h1 : ∀ y ∈ P, cornerEnergy (cubeLinks L) U r y ≤
      leastCorner L U y + 3888 * (L : ℝ) ^ 4 * √ε := by
    intro y hy
    have h0 : ∀ z, NearBlock L y z → ‖quat (r (y, z)) - quat (q (y, z))‖ ≤ √ε := fun z hz ↦
      norm_sub_le_of_near (hr (y, z) (mem_readFrames.mpr ⟨hy, hz⟩))
    have h2 := cornerEnergy_move_le (U := U) (U' := U) (r := q) (r' := r) (y := y) le_rfl
      hsε.le (fun z μ _ ↦ by rw [sub_self, norm_zero]) h0
    have h3 := mul_le_mul_of_nonneg_left (card_cube_le hL hNf hNc y)
      (show 0 ≤ 8 * √ε by positivity)
    have h4 := hq y
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hm
  linarith

/-- **(3) `integral_near_mul_rest`.** The frames near given ones on `P` are independent of the
    weights off `P`. -/
theorem integral_near_mul_rest (L : ℕ) (m ε : ℝ) (P : Finset (Site4D Nc))
    (q : Site4D Nc × Site4D Nf → SU2Group) (U : Link4D Nf → SU2Group) :
    ∫ r, (nearFrames L P ε q).indicator (fun _ ↦ (1 : ℝ)) r * restWeight L m P U r
        ∂frameHaar SU2Group Nf Nc =
      smallBall ε ^ (readFrames Nf L P).card *
        ∫ r, restWeight L m P U r ∂frameHaar SU2Group Nf Nc := by
  classical
  unfold frameHaar
  rw [integral_mul_of_disjoint (fun p : Site4D Nc × Site4D Nf ↦ p.1 ∈ P)
    (F₁ := (nearFrames L P ε q).indicator fun _ ↦ (1 : ℝ)) (F₂ := restWeight L m P U)
    (fun x x' h ↦ ?_) fun x x' h ↦ ?_,
    integral_indicator_const _ (measurableSet_nearFrames L P ε q), smul_eq_mul, mul_one]
  · congr 1
    exact near_mass_eq (readFrames Nf L P) q ε
  · have h1 : x ∈ nearFrames L P ε q ↔ x' ∈ nearFrames L P ε q := by
      change (∀ p ∈ readFrames Nf L P, x p ∈ nearSet ε (q p)) ↔
        ∀ p ∈ readFrames Nf L P, x' p ∈ nearSet ε (q p)
      refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
      rw [h p (mem_readFrames.mp hp).1]
    by_cases hx : x ∈ nearFrames L P ε q
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h1.mp hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h2 ↦ hx (h1.mpr h2)]
  · have h1 : ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U x y =
        ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U x' y := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      unfold cornerEnergy
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [h (y, e.1) (Finset.mem_compl.mp hy),
        h (y, shiftSite4D e.1 e.2) (Finset.mem_compl.mp hy)]
    unfold restWeight
    rw [h1]

/-- **(3) `rest_le_frameNorm`.** The integral of the weights off `P` against the normalisation of
    the frames times the exponential of the least energies on `P`. -/
theorem rest_le_frameNorm {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 4 ≤ Nc μ) {m ε : ℝ} (hm : 0 ≤ m) (hε0 : 0 < ε) (P : Finset (Site4D Nc))
    (hε : P.card * (m * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1) (U : Link4D Nf → SU2Group) :
    Real.exp (-1) * (smallBall ε ^ (readFrames Nf L P).card *
      ∫ r, restWeight L m P U r ∂frameHaar SU2Group Nf Nc) ≤
        Real.exp (m * ∑ y ∈ P, leastCorner L U y) * frameNorm (Nc := Nc) L m U := by
  classical
  have hsε : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  obtain ⟨q, hq⟩ := exists_frames_near_least (Nc := Nc) L U
    (show 0 < 1296 * (L : ℝ) ^ 4 * √ε by positivity)
  rw [← integral_near_mul_rest L m ε P q U]
  unfold frameNorm
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ?_ ((integrable_cont (continuous_frameWeight L m U)).const_mul _)
    fun r ↦ ?_
  · refine Integrable.const_mul ?_ _
    refine ((integrable_cont (continuous_restWeight L m P U)).indicator
      (measurableSet_nearFrames L P ε q)).congr (Filter.Eventually.of_forall fun r ↦ ?_)
    change (nearFrames L P ε q).indicator (restWeight L m P U) r =
      (nearFrames L P ε q).indicator (fun _ ↦ (1 : ℝ)) r * restWeight L m P U r
    by_cases hr : r ∈ nearFrames L P ε q
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, one_mul]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, zero_mul]
  · change Real.exp (-1) * ((nearFrames L P ε q).indicator (fun _ ↦ (1 : ℝ)) r *
      restWeight L m P U r) ≤ Real.exp (m * ∑ y ∈ P, leastCorner L U y) *
        Real.exp (-(m * frameEnergy χ (cubeLinks L) U r))
    by_cases hr : r ∈ nearFrames L P ε q
    · unfold restWeight
      rw [Set.indicator_of_mem hr, one_mul, ← Real.exp_add, ← Real.exp_add,
        frameEnergy_split L P]
      have h1 := near_energy_le hL hNf hNc hm hε0 P hε hq hr
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hr, zero_mul, mul_zero]
      positivity

/-- **(3) `frameNorm_compare`.** THE NORMALISATIONS OF THE FRAMES OF TWO FINE FIELDS that agree on
    the cubes of all coarse sites off `P`, each times the exponential of the least energies on `P`:
    they differ by at most `exp 1` over the probability of the frames near given ones at the places
    that the sites of `P` read. -/
theorem frameNorm_compare {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (hNc : ∀ μ, 4 ≤ Nc μ) {m ε : ℝ} (hm : 0 ≤ m) (hε0 : 0 < ε) (P : Finset (Site4D Nc))
    (hε : P.card * (m * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1) {U U' : Link4D Nf → SU2Group}
    (hUU : ∀ y, y ∉ P → ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) :
    Real.exp (m * ∑ y ∈ P, leastCorner L U y) * frameNorm (Nc := Nc) L m U ≤
      Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card *
        (Real.exp (m * ∑ y ∈ P, leastCorner L U' y) * frameNorm (Nc := Nc) L m U') := by
  have hleft := frameNorm_le_rest (Nc := Nc) L hm P U
  have hright := rest_le_frameNorm hL hNf hNc hm hε0 P hε U'
  have h0 : restWeight L m P U' = restWeight L m P U :=
    funext fun r ↦ restWeight_congr m P hUU r
  rw [h0, Real.exp_neg] at hright
  refine hleft.trans ?_
  have hk : 0 < smallBall ε ^ (readFrames Nf L P).card := pow_pos (smallBall_pos hε0) _
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  have h1 := (inv_mul_le_iff₀ (Real.exp_pos 1)).mp hright
  linarith

end Norms

/-! ## Section 4. The weight of a step against its energies -/

section Compare

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

omit [∀ μ, NeZero (Nf μ)] in
theorem cell_symm (U : Link4D Nf → SU2Group) (z : Site4D Nf) (κ i : Fin 4) :
    cell quatHom U z κ i = cell quatHom U z i κ := by
  rw [cell_eq_norm_sub, cell_eq_norm_sub, norm_sub_rev]

omit [∀ μ, NeZero (Nf μ)] in
theorem cell_self (U : Link4D Nf → SU2Group) (z : Site4D Nf) (κ : Fin 4) :
    cell quatHom U z κ κ = 0 := by
  rw [cell_eq_norm_sub, sub_self, norm_zero]

/-- A symmetric function of two axes that vanishes on the diagonal: all ordered pairs are twice the
    increasing ones. -/
theorem sum_axes_eq (H : Fin 4 → Fin 4 → ℝ) (h : ∀ κ i, H κ i = H i κ) (h0 : ∀ κ, H κ κ = 0) :
    ∑ κ, ∑ i, H κ i = 2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, H d.1.1 d.1.2 := by
  have h1 : ∀ κ i : Fin 4, H κ i = (if κ < i then H κ i else 0) + if i < κ then H i κ else 0 := by
    intro κ i
    rcases lt_trichotomy κ i with h2 | h2 | h2
    · have h3 : ¬ i < κ := not_lt.mpr h2.le
      simp only [h2, h3, ↓reduceIte, add_zero]
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      exact h0 κ
    · have h3 : ¬ κ < i := not_lt.mpr h2.le
      simp only [h2, h3, ↓reduceIte, zero_add]
      exact h κ i
  have h2 : ∑ κ : Fin 4, ∑ i, (if κ < i then H κ i else 0) =
      ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, H d.1.1 d.1.2 := by
    rw [← sum_pairs H]
    exact Finset.sum_congr rfl fun κ _ ↦ (Finset.sum_filter _ _).symm
  have h3 : ∑ κ : Fin 4, ∑ i, (if i < κ then H i κ else 0) =
      ∑ κ : Fin 4, ∑ i, (if κ < i then H κ i else 0) := Finset.sum_comm
  calc ∑ κ, ∑ i, H κ i = ∑ κ : Fin 4, ∑ i, ((if κ < i then H κ i else 0) +
        if i < κ then H i κ else 0) :=
        Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun i _ ↦ h1 κ i
    _ = ∑ κ : Fin 4, ∑ i, (if κ < i then H κ i else 0) +
        ∑ κ : Fin 4, ∑ i, (if i < κ then H i κ else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = _ := by
        rw [h3, h2]
        ring

/-- **(4) `sum_defects_eq`.** The defects of all plaquettes are half the plaquettes of all
    blocks. -/
theorem sum_defects_eq (L : ℕ) (U : Link4D Nf → SU2Group) :
    ∑ p : Plaquette4D Nf, (2 - χ (plaquetteHolonomy4D U p)) =
      1 / 2 * ∑ y : Site4D Nc, blockPlaq L U y := by
  classical
  have h1 : ∑ y : Site4D Nc, blockPlaq L U y = ∑ z, ∑ κ, ∑ i, cell quatHom U z κ i ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun z : Site4D Nf ↦ (coarseOf L z : Site4D Nc))
      fun z ↦ ∑ κ, ∑ i, cell quatHom U z κ i ^ 2]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    unfold blockPlaq
    exact Finset.sum_congr (by
      ext z
      simp only [Finset.mem_filter]) fun _ _ ↦ rfl
  have h2 : ∀ z : Site4D Nf, ∑ κ, ∑ i, cell quatHom U z κ i ^ 2 =
      2 * ∑ d : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (2 - χ (plaquetteHolonomy4D U (z, d))) := by
    intro z
    rw [sum_axes_eq (fun κ i ↦ cell quatHom U z κ i ^ 2)
      (fun κ i ↦ by rw [cell_symm]) fun κ ↦ by rw [cell_self, zero_pow two_ne_zero]]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [cell_symm, cell_eq_plaq twoSided_quatHom U z d.2, sq_offOne_quatHom]
  rw [h1, Finset.sum_congr rfl fun z _ ↦ h2 z, ← Finset.mul_sum, Fintype.sum_prod_type, ← mul_assoc]
  norm_num

/-- **(4) `StepAgree`.** Two pairs of a fine field and its frames agree at every coarse site off
    `P`: on the links near its block, on its frames and on the frames of the four next sites. -/
structure StepAgree (L : ℕ) (P : Finset (Site4D Nc)) (U U' : Link4D Nf → SU2Group)
    (r r' : Site4D Nc × Site4D Nf → SU2Group) : Prop where
  link : ∀ y, y ∉ P → ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)
  frame : ∀ y, y ∉ P → ∀ z, r' (y, z) = r (y, z)
  next : ∀ y, y ∉ P → ∀ ν z, r' (shiftSite4D y ν, z) = r (shiftSite4D y ν, z)

/-- **(4) `stepWeight`.** THE WEIGHT OF A FINE FIELD AND THE FRAMES OF ONE STEP over the coarse
    field `V`: Wilson's weight at the coupling `β`, and the joint density of the frames and the
    coarse links, with the sharpness `α₁ β / 4` of the links and `α₂ β / (2 L ^ 2)` of the
    frames. -/
def stepWeight (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) : ℝ :=
  wilsonBoltzmann4D χ β U * frameDensity χ (cubeLinks L) (α₂ * β / (2 * (L : ℝ) ^ 2))
    (α₁ * β / 4) L (blockWeight L) U r V

theorem stepWeight_pos (α₁ α₂ β : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group) :
    0 < stepWeight α₁ α₂ β L V U r :=
  mul_pos (Real.exp_pos _) (frameDensity_pos (continuous_charPlaq SU2Group su2FundRep) _ _ _ _ _
    _ _ _)

variable {P : Finset (Site4D Nc)} {U U' : Link4D Nf → SU2Group}
  {r r' : Site4D Nc × Site4D Nf → SU2Group}

/-- Wilson's weight of two fields that agree off the blocks of `P`. -/
theorem wilson_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (β : ℝ)
    (h : ∀ y, y ∉ P → ∀ z μ, NearBlock L y z → U' (z, μ) = U (z, μ)) :
    wilsonBoltzmann4D χ β U' =
      Real.exp (β / 2 * (∑ y ∈ P, blockPlaq L U y - ∑ y ∈ P, blockPlaq L U' y)) *
        wilsonBoltzmann4D χ β U := by
  classical
  have h1 : ∀ U₁ : Link4D Nf → SU2Group, ∑ p : Plaquette4D Nf, χ (plaquetteHolonomy4D U₁ p) =
      2 * Fintype.card (Plaquette4D Nf) - 1 / 2 * ∑ y : Site4D Nc, blockPlaq L U₁ y := by
    intro U₁
    rw [← sum_defects_eq (Nc := Nc) L U₁, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have h2 : ∀ U₁ : Link4D Nf → SU2Group, ∑ y : Site4D Nc, blockPlaq L U₁ y =
      ∑ y ∈ P, blockPlaq L U₁ y + ∑ y ∈ Pᶜ, blockPlaq L U₁ y := fun U₁ ↦
    (Finset.sum_add_sum_compl P _).symm
  have h3 : ∑ y ∈ Pᶜ, blockPlaq L U' y = ∑ y ∈ Pᶜ, blockPlaq L U y :=
    Finset.sum_congr rfl fun y hy ↦
      blockPlaq_congr hL hNf fun z μ hz ↦ h y (Finset.mem_compl.mp hy) z μ hz
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add, h1, h1, h2 U, h2 U', h3]
  congr 1
  ring

/-- The laws of all coarse links of two pairs that agree off `P`. -/
theorem prod_linkLaw_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) {a ε : ℝ} (ha : 0 ≤ a)
    (hε0 : 0 < ε) (hε : a * ε ≤ 1) (V : Link4D Nc → SU2Group) (h : StepAgree L P U U' r r') :
    ∏ ℓ, linkLaw χ a L (blockWeight L) U' r' ℓ (V ℓ) ≤
      (Real.exp 1 / smallBall ε) ^ (4 * P.card) *
        Real.exp (2 * a * (∑ y ∈ P, siteNoise L U r V y - ∑ y ∈ P, siteNoise L U' r' V y)) *
          ∏ ℓ, linkLaw χ a L (blockWeight L) U r ℓ (V ℓ) := by
  classical
  have hs := smallBall_pos hε0
  have hχ := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨n, hn⟩ : ∃ n : Site4D Nc → Fin 4 → ℝ, ∀ y ν, n y ν =
      noise (stepMean L (blockWeight L) U r (y, ν)) (quat (V (y, ν))) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : Site4D Nc → Fin 4 → ℝ, ∀ y ν, n' y ν =
      noise (stepMean L (blockWeight L) U' r' (y, ν)) (quat (V (y, ν))) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Site4D Nc → ℝ, ∀ y, c y =
      if y ∈ P then Real.exp 1 / smallBall ε else 1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Site4D Nc → Fin 4 → ℝ, ∀ y ν, d y ν =
      if y ∈ P then 2 * a * (n y ν - n' y ν) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have h1 : ∀ ℓ : Link4D Nc, linkLaw χ a L (blockWeight L) U' r' ℓ (V ℓ) ≤
      c ℓ.1 * Real.exp (d ℓ.1 ℓ.2) * linkLaw χ a L (blockWeight L) U r ℓ (V ℓ) := by
    rintro ⟨y, ν⟩
    rw [hc, hd]
    by_cases hy : y ∈ P
    · simp only [hy, ↓reduceIte]
      rw [hn, hn']
      exact linkLaw_compare ha hε0 hε U U' r r' (y, ν) (norm_stepMean_le hL hNf U' r' (y, ν))
        (V (y, ν))
    · simp only [hy, ↓reduceIte]
      rw [Real.exp_zero, one_mul, one_mul, linkLaw_eq, linkLaw_eq,
        stepMean_congr hL hNf (h.link y hy) (h.frame y hy) (h.next y hy ν)]
  refine (Finset.prod_le_prod₀ (fun ℓ _ ↦ (linkLaw_pos hχ _ _ _ _ _ _ _).le)
    fun ℓ _ ↦ h1 ℓ).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have h2 : ∏ ℓ : Link4D Nc, c ℓ.1 = (Real.exp 1 / smallBall ε) ^ (4 * P.card) := by
    rw [Fintype.prod_prod_type]
    have h3 : ∀ y : Site4D Nc, ∏ _ν : Fin 4, c y =
        if y ∈ P then (Real.exp 1 / smallBall ε) ^ 4 else 1 := fun y ↦ by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hc]
      by_cases hy : y ∈ P
      · simp only [hy, ↓reduceIte]
      · simp only [hy, ↓reduceIte, one_pow]
    rw [Finset.prod_congr rfl fun y _ ↦ h3 y, Fintype.prod_ite_mem, Finset.prod_const, ← pow_mul]
  have h3 : ∑ ℓ : Link4D Nc, d ℓ.1 ℓ.2 =
      2 * a * (∑ y ∈ P, siteNoise L U r V y - ∑ y ∈ P, siteNoise L U' r' V y) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have h4 : ∀ y : Site4D Nc, ∑ ν : Fin 4, d y ν =
        if y ∈ P then 2 * a * (siteNoise L U r V y - siteNoise L U' r' V y) else 0 := fun y ↦ by
      by_cases hy : y ∈ P
      · simp only [hd, hy, ↓reduceIte]
        unfold siteNoise
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp only [hn, hn']
      · simp only [hd, hy, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun y _ ↦ h4 y, Fintype.sum_ite_mem]
  rw [h2, h3]

/-- The normalised weights of the frames of two pairs that agree off `P`. -/
theorem frames_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {m ε : ℝ} (hm : 0 ≤ m) (hε0 : 0 < ε) (hε : P.card * (m * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (h : StepAgree L P U U' r r') :
    Real.exp (-(m * frameEnergy χ (cubeLinks L) U' r')) / frameNorm (Nc := Nc) L m U' ≤
      Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card *
        Real.exp (m * (∑ y ∈ P, frameExcess L U r y - ∑ y ∈ P, frameExcess L U' r' y)) *
          (Real.exp (-(m * frameEnergy χ (cubeLinks L) U r)) / frameNorm (Nc := Nc) L m U) := by
  classical
  have hs := smallBall_pos hε0
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have hZ : 0 < frameNorm (Nc := Nc) L m U := frameNorm_pos hχ _ m U
  have hZ' : 0 < frameNorm (Nc := Nc) L m U' := frameNorm_pos hχ _ m U'
  have h1 := frameNorm_compare hL hNf hNc hm hε0 P hε (U := U) (U' := U') h.link
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  rw [← hK] at h1 ⊢
  have h2 : ∀ (U₁ : Link4D Nf → SU2Group) (r₁ : Site4D Nc × Site4D Nf → SU2Group),
      frameEnergy χ (cubeLinks L) U₁ r₁ = ∑ y ∈ P, frameExcess L U₁ r₁ y +
        ∑ y ∈ P, leastCorner L U₁ y + ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U₁ r₁ y :=
    fun U₁ r₁ ↦ by
      rw [frameEnergy_eq, ← Finset.sum_add_sum_compl P, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      unfold frameExcess
      ring
  have h3 : ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U' r' y =
      ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U r y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyP := Finset.mem_compl.mp hy
    unfold cornerEnergy
    refine Finset.sum_congr rfl fun e he ↦ ?_
    unfold cubeLinks at he
    have h4 : U' e = U e := h.link y hyP e.1 e.2 (Finset.mem_filter.mp he).2.1
    rw [h4, h.frame y hyP, h.frame y hyP]
  rw [h2 U', h2 U, h3, div_le_iff₀ hZ', mul_assoc, div_mul_eq_mul_div, mul_div_assoc',
    le_div_iff₀ hZ]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ y ∈ Pᶜ, cornerEnergy (cubeLinks L) U r y := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ y ∈ P, frameExcess L U r y := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = ∑ y ∈ P, frameExcess L U' r' y := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ∑ y ∈ P, leastCorner L U y := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = ∑ y ∈ P, leastCorner L U' y := ⟨_, rfl⟩
  rw [← hl, ← hl'] at h1
  rw [← hA, ← hx, ← hx', ← hl, ← hl']
  have h4 := mul_le_mul_of_nonneg_left h1
    (Real.exp_pos (-(m * (x' + l' + A)) - m * l)).le
  have e1 : Real.exp (-(m * (x' + l' + A)) - m * l) *
      (Real.exp (m * l) * frameNorm (Nc := Nc) L m U) =
      Real.exp (-(m * (x' + l' + A))) * frameNorm (Nc := Nc) L m U := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : Real.exp (-(m * (x' + l' + A)) - m * l) *
      (K * (Real.exp (m * l') * frameNorm (Nc := Nc) L m U')) =
      K * Real.exp (m * (x - x')) * (Real.exp (-(m * (x + l + A))) *
        frameNorm (Nc := Nc) L m U') := by
    have e3 : Real.exp (-(m * (x' + l' + A)) - m * l) * Real.exp (m * l') =
        Real.exp (m * (x - x')) * Real.exp (-(m * (x + l + A))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(m * (x' + l' + A)) - m * l) *
          (K * (Real.exp (m * l') * frameNorm (Nc := Nc) L m U')) =
        K * (Real.exp (-(m * (x' + l' + A)) - m * l) * Real.exp (m * l')) *
          frameNorm (Nc := Nc) L m U' := by ring
      _ = _ := by
          rw [e3]
          ring
  rw [e1, e2] at h4
  exact h4

/-- **(4) `stepWeight_compare`.** THE WEIGHTS OF TWO PAIRS THAT AGREE OFF `P` differ by the
    exponential of `β / 2` times the difference of their energies on `P`, up to counted
    normalisations: `4 #P` coarse links and the frames that the sites of `P` read. -/
theorem stepWeight_compare (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (hNc : ∀ μ, 4 ≤ Nc μ)
    {α₁ α₂ β ε : ℝ} (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hβ : 0 ≤ β) (hε0 : 0 < ε)
    (hε₁ : α₁ * β / 4 * ε ≤ 1)
    (hε₂ : P.card * (α₂ * β / (2 * (L : ℝ) ^ 2) * (3888 * (L : ℝ) ^ 4 * √ε)) ≤ 1)
    (V : Link4D Nc → SU2Group) (h : StepAgree L P U U' r r') :
    stepWeight α₁ α₂ β L V U' r' ≤ (Real.exp 1 / smallBall ε) ^ (4 * P.card) *
      (Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card) *
      Real.exp (β / 2 * (∑ y ∈ P, siteEnergy α₁ α₂ L U r V y -
        ∑ y ∈ P, siteEnergy α₁ α₂ L U' r' V y)) * stepWeight α₁ α₂ β L V U r := by
  have hs := smallBall_pos hε0
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have h3 : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  obtain ⟨a, ha⟩ : ∃ a, a = α₁ * β / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = α₂ * β / (2 * (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  have hm0 : 0 ≤ m := by
    rw [hm]
    positivity
  rw [← ha] at hε₁
  rw [← hm] at hε₂
  have e1 := wilson_compare hL hNf β h.link
  have e2 := prod_linkLaw_compare hL hNf ha0 hε0 hε₁ V h
  have e3 := frames_compare hL hNf hNc hm0 hε0 hε₂ h
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = (Real.exp 1 / smallBall ε) ^ (4 * P.card) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = Real.exp 1 / smallBall ε ^ (readFrames Nf L P).card := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by
    rw [hK₁]
    positivity
  have hK₂0 : 0 < K₂ := by
    rw [hK₂]
    positivity
  rw [← hK₁] at e2
  rw [← hK₂] at e3
  rw [← hK₁, ← hK₂]
  have hχ := continuous_charPlaq SU2Group su2FundRep
  have hsplit : ∀ (U₁ : Link4D Nf → SU2Group) (r₁ : Site4D Nc × Site4D Nf → SU2Group),
      stepWeight α₁ α₂ β L V U₁ r₁ = wilsonBoltzmann4D χ β U₁ *
        (Real.exp (-(m * frameEnergy χ (cubeLinks L) U₁ r₁)) / frameNorm (Nc := Nc) L m U₁ *
          ∏ ℓ, linkLaw χ a L (blockWeight L) U₁ r₁ ℓ (V ℓ)) := fun U₁ r₁ ↦ by
    unfold stepWeight
    rw [← ha, ← hm, frameDensity_eq]
    rfl
  have hen : ∀ (U₁ : Link4D Nf → SU2Group) (r₁ : Site4D Nc × Site4D Nf → SU2Group),
      ∑ y ∈ P, siteEnergy α₁ α₂ L U₁ r₁ V y = ∑ y ∈ P, blockPlaq L U₁ y +
        α₁ * ∑ y ∈ P, siteNoise L U₁ r₁ V y + α₂ / (L : ℝ) ^ 2 * ∑ y ∈ P, frameExcess L U₁ r₁ y :=
    fun U₁ r₁ ↦ by
      unfold siteEnergy
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit U' r', hsplit U r, hen U r, hen U' r', e1]
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ y ∈ P, blockPlaq L U y - ∑ y ∈ P, blockPlaq L U' y := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = ∑ y ∈ P, siteNoise L U r V y - ∑ y ∈ P, siteNoise L U' r' V y :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ∑ y ∈ P, frameExcess L U r y - ∑ y ∈ P, frameExcess L U' r' y :=
    ⟨_, rfl⟩
  rw [← hs'] at e2
  rw [← hf] at e3
  rw [← hx]
  obtain ⟨W, hW⟩ : ∃ W, W = wilsonBoltzmann4D χ β U := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (-(m * frameEnergy χ (cubeLinks L) U r)) /
    frameNorm (Nc := Nc) L m U := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ ℓ, linkLaw χ a L (blockWeight L) U r ℓ (V ℓ) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = Real.exp (-(m * frameEnergy χ (cubeLinks L) U' r')) /
    frameNorm (Nc := Nc) L m U' := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ∏ ℓ, linkLaw χ a L (blockWeight L) U' r' ℓ (V ℓ) := ⟨_, rfl⟩
  rw [← hQ, ← hQ'] at e2
  rw [← hF, ← hF'] at e3
  rw [← hW, ← hF, ← hQ, ← hF', ← hQ']
  have hW0 : 0 < W := by
    rw [hW]
    exact Real.exp_pos _
  have hF0 : 0 ≤ F := by
    rw [hF]
    exact div_nonneg (Real.exp_pos _).le (frameNorm_pos hχ _ m U).le
  have hF0' : 0 ≤ F' := by
    rw [hF']
    exact div_nonneg (Real.exp_pos _).le (frameNorm_pos hχ _ m U').le
  have hQ0' : 0 ≤ Q' := by
    rw [hQ']
    exact Finset.prod_nonneg fun ℓ _ ↦ (linkLaw_pos hχ _ _ _ _ _ _ _).le
  have h3 : F' * Q' ≤ K₂ * Real.exp (m * f) * F * (K₁ * Real.exp (2 * a * s) * Q) :=
    mul_le_mul e3 e2 hQ0' (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_pos (Real.exp_pos (β / 2 * x)) hW0).le
  refine h4.trans (le_of_eq ?_)
  have h5 : Real.exp (β / 2 * (∑ y ∈ P, blockPlaq L U y + α₁ * ∑ y ∈ P, siteNoise L U r V y +
      α₂ / (L : ℝ) ^ 2 * ∑ y ∈ P, frameExcess L U r y - (∑ y ∈ P, blockPlaq L U' y +
        α₁ * ∑ y ∈ P, siteNoise L U' r' V y +
          α₂ / (L : ℝ) ^ 2 * ∑ y ∈ P, frameExcess L U' r' y))) =
      Real.exp (β / 2 * x) * Real.exp (2 * a * s) * Real.exp (m * f) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hx, hs', hf, ha, hm]
    ring
  rw [h5]
  ring

end Compare

end

end Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
