/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
import Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D

/-!
# The move of the smooth lift in the block tree gauge: Wilson's half is the coarse energy

## What it binds

The right move in the block tree gauge `treeRightMove` with the exact form of Wilson's half
(root 1040), the curved trilinear smooth field `curvedTrilinearSmoothField4D` of a coarse
chart field with its energy bound (root 929), the pair deficit `pairDeficit`, the half-square
form of the deficit and the fibre mean of a sum with a constant (root 1038), the integrated
slice of the stapled kernel and the fibre mean `softFibreMean`.

## What it proves

* `SLC1` (`frobNorm_rho_plaquette_inv_sub_one_le`, `half_sq_curls_pair_le`). THE CURL OF THE
  INVERSE FIELD: the plaquette of `S⁻¹` is within the square of the size of the turns of the
  distance of the plaquette of `S` from the unit; so the two half squares of root 1040's
  identity are at most `c² + c T² + T⁴ / 2`, `c` the curl of `S` and `T` the size of its turns
  at the plaquette.
* `SLC2` (`sum_half_sq_curl_smoothField_le`). THE ENERGY OF THE SMOOTH FIELD IN HALF SQUARES:
  the sum over the fine plaquettes of half the squares of the curls of the smooth field of a
  coarse chart field `Y`, `‖Y‖ ≤ r_Y ≤ 1/20`, is at most `(1 + θ)²` times the summed deficit of
  the coarse plaquettes plus `527000 (1 + θ)(1 + τ) #plaq r_Y⁴`, `θ τ = 1` (root 929's bound).
* `SLC3` (`mixedTraceSum`, `continuous_mixedTraceSum_left`, `abs_mixedTraceSum_le`). THE MIXED
  SUM: `β` times the sum over the plaquettes of the real traces of the mixed matrices of the
  two signs. It is continuous in the field and at most `|β| ‖1‖ Σ_p τ_p T_p²`.
* `SLC4` (`rightMoveKernelTerm`,
  `stapled_integratedSlice_secondDifference_le_of_treeRightMove_energy`,
  `stapled_integratedSlice_secondDifference_le_of_smoothLift_coarseEnergy`). THE SECOND
  DIFFERENCE OF THE INTEGRATED SLICE WITH WILSON'S HALF READ AT THE COARSE ENERGY: for
  `0 ≤ β`, a field `S` that is the unit on the tree links and a bound `E` of the sum of its
  half squared curls, `F(V W) + F(V W⁻¹) − 2 F(V)` is at most
  `β (2 E + Σ_p (c_p T_p² + T_p⁴ / 2))` plus the kernel terms of root 1017 minus the fibre mean
  at `V` of the mixed sum at the tree-gauge field. AT THE SMOOTH LIFT of a coarse chart field:
  `E = (1 + θ)² Σ_P deficit(P) + 527000 (1 + θ)(1 + τ) #plaq r_Y⁴`, the coarse energy with the
  constant `(1 + θ)²` and a fourth-order remainder.

## How it meets the other roots

Root 1040 holds the right move in the block tree gauge and the identity of Wilson's half;
root 929's smooth field is the unit on the tree links, so root 1040 applies to it as it is.
The energy of the move then reads, through root 929's bound, the summed deficit of the coarse
plaquettes of the coarse field of the mode: the constant in front is `(1 + θ)²` for every
`θ > 0`, against the constant of the corners of the transported move of root 1014 (four fine
corner plaquettes carry each coarse plaquette there). This is the form in which Stage 1, item
2 of the operator's route of 2026-12-10 asks the upper side of part (d1) on smooth modes, for
Wilson's half. The count read from root 961 stays seven.

## Its strength

`SLC1` to `SLC3` take no hypothesis beyond the standing ones. `SLC4` takes `0 ≤ β` and the
field as the unit on the tree links (a theorem for the smooth field). The right side keeps
two terms that are not read here: the fibre mean of the mixed sum, which is of the first
order in the size of the tree-gauge fine field at each plaquette, and the kernel terms, which
are bounded by the sizes of the turns. The statement is an upper bound of the second
difference by a first-order (Gibbs) argument: it holds no subtraction of a fibre variance.

## The domain of the theorems

`SLC1`, `SLC3`: every continuous unitary representation, every field, every plaquette.
`SLC2` and the second statement of `SLC4`: every compact connected simple Lie group with its
carrier, every doubled torus, every coarse gauge function, every chart field of size at most
`1/20`. The first statement of `SLC4`: every compact second countable Hausdorff group, every
continuous unitary representation, every doubled torus, every sharpness, every `β ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.SmoothLiftMoveInTheBlockTreeGaugeAndCoarseEnergyOfWilsonHalf4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.FibreMeanOfWilsonDeficitAtMostTheFreeEnergyOfTheFibre4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

noncomputable section

/-! ## Section 1 (`SLC1`). The curl of the inverse field -/

/-- **`SLC1` (`frobNorm_rho_plaquette_inv_sub_one_le`).** THE CURL OF THE INVERSE FIELD: the
    plaquette of `S⁻¹` is at most the distance of the plaquette of `S` from the unit plus the
    square of the size of the turns on the four links. -/
theorem frobNorm_rho_plaquette_inv_sub_one_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : Link4D N → G)
    (p : Plaquette4D N) :
    frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ≤
      frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) + plaqTurnDist R S p ^ 2 := by
  have h := (pairMixClose_plaquetteHolonomy4D_rightMove R S S p).2.2.2.1
  have hid : R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1 =
      (R.ρ (plaquetteHolonomy4D S p) + R.ρ (plaquetteHolonomy4D S⁻¹ p) - (1 + 1)) +
        -(R.ρ (plaquetteHolonomy4D S p) - 1) := by
    abel
  rw [hid]
  have ht := frobNorm_add_le
    (R.ρ (plaquetteHolonomy4D S p) + R.ρ (plaquetteHolonomy4D S⁻¹ p) - (1 + 1))
    (-(R.ρ (plaquetteHolonomy4D S p) - 1))
  rw [frobNorm_neg] at ht
  linarith

/-- **`SLC1` (`half_sq_curls_pair_le`).** The two half squares of the curls of `S` and of `S⁻¹`
    at a plaquette are at most `c² + c T² + T⁴ / 2`. -/
theorem half_sq_curls_pair_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : Link4D N → G) (p : Plaquette4D N) :
    (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
        (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2 ≤
      frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
        (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) * plaqTurnDist R S p ^ 2 +
          (1 / 2 : ℝ) * plaqTurnDist R S p ^ 4) := by
  have h := frobNorm_rho_plaquette_inv_sub_one_le R S p
  have h0 : 0 ≤ frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) := frobNorm_nonneg _
  have hsq := pow_le_pow_left₀ h0 h 2
  nlinarith [hsq]

/-! ## Section 2 (`SLC2`). The energy of the smooth field in half squares -/

/-- **`SLC2` (`sum_half_sq_curl_smoothField_le`).** THE ENERGY OF THE SMOOTH FIELD IN HALF
    SQUARES: root 929's bound of the summed fine deficit of the curved trilinear smooth field,
    with each deficit written as half the square of the distance of the plaquette from the
    unit. -/
theorem sum_half_sq_curl_smoothField_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Wc : Link4D Nc → G)
    (hWc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Wc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    {r_Y : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20)
    (hY : ∀ ℓ : Link4D Nc, ‖Y ℓ‖ ≤ r_Y)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) :
    (∑ p : Plaquette4D Nf,
        (1 / 2 : ℝ) * frobNorm (L.carrier.rep.ρ
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c Y) p) - 1) ^ 2) ≤
      (1 + θ) ^ 2 *
          (∑ P : Plaquette4D Nc, pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Wc P)) +
        527000 * (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4 := by
  have h := curvedTrilinearSmoothField4D_global_wilsonEnergy_le L hNf g_c Y Wc hWc hr0 hr20
    hY hθ hθτ
  have hterm : ∀ p : Plaquette4D Nf,
      pairDeficit L.carrier.rep 1
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c Y) p) =
        (1 / 2 : ℝ) * frobNorm (L.carrier.rep.ρ
          (plaquetteHolonomy4D (curvedTrilinearSmoothField4D L hNf g_c Y) p) - 1) ^ 2 :=
    fun p ↦ by
      rw [pairDeficit_one_left, dim_sub_charPlaq_eq_half_sq]
  simp only [hterm] at h
  exact h

/-! ## Section 3 (`SLC3`). The mixed sum -/

/-- **`SLC3` (`mixedTraceSum`).** THE MIXED SUM of the right moves of the field `Y` by `S` and
    by `S⁻¹`: `β` times the sum over the plaquettes of the real traces of the two mixed
    matrices. -/
def mixedTraceSum {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (S Y : Link4D N → G) : ℝ :=
  β * ∑ p : Plaquette4D N,
    (Matrix.trace (plaqMixedMatrix R S Y p + plaqMixedMatrix R S⁻¹ Y p)).re

/-- **`SLC3` (`continuous_plaqMixedMatrix_left`).** The mixed matrix is continuous in the
    field. -/
theorem continuous_plaqMixedMatrix_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    (S : Link4D N → G) (p : Plaquette4D N) :
    Continuous fun Y : Link4D N → G ↦ plaqMixedMatrix R S Y p := by
  have hρc : Continuous R.ρ := continuous_matrix fun i j ↦ R.ρ_cont i j
  have h0 : Continuous fun Y : Link4D N → G ↦ R.ρ (plaquetteHolonomy4D Y p) :=
    hρc.comp (continuous_plaquetteHolonomy4D G p)
  unfold plaqMixedMatrix
  exact (((h0.comp (continuous_configRightMul S)).sub h0).sub continuous_const).add
    continuous_const

/-- **`SLC3` (`continuous_mixedTraceSum_left`).** The mixed sum is continuous in the field. -/
theorem continuous_mixedTraceSum_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (β : ℝ)
    (S : Link4D N → G) :
    Continuous fun Y : Link4D N → G ↦ mixedTraceSum R β S Y := by
  unfold mixedTraceSum
  exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    Complex.continuous_re.comp
      (((continuous_plaqMixedMatrix_left R S p).add
        (continuous_plaqMixedMatrix_left R S⁻¹ p)).matrix_trace))

/-- **`SLC3` (`abs_mixedTraceSum_le`).** The mixed sum is at most `|β| ‖1‖ Σ_p τ_p T_p²`: of the
    second order in the turns and of the first order in the field. -/
theorem abs_mixedTraceSum_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (S Y : Link4D N → G) :
    |mixedTraceSum R β S Y| ≤
      |β| * ∑ p : Plaquette4D N, frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        (plaqTurnDist R Y p * plaqTurnDist R S p ^ 2) := by
  unfold mixedTraceSum
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ abs_re_trace_plaqMixedMatrix_pair_le R S Y p)

/-! ## Section 4 (`SLC4`). The second difference with Wilson's half at the coarse energy -/

/-- **`SLC4` (`rightMoveKernelTerm`).** The kernel terms of root 1017 for a right move by `S`
    with the coarse turns `W`: the sum over the coarse links of twice the second bound of
    `RM2` and the square of the first. -/
def rightMoveKernelTerm {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (S : Link4D Nf → G) (W : Link4D Nc → G) : ℝ :=
  ∑ ℓ : Link4D Nc,
    (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
      ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1))) ^ 2)

/-- **`SLC4` (`stapled_integratedSlice_secondDifference_le_of_treeRightMove_energy`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE WITH THE ENERGY OF THE MOVE OUTSIDE THE FIBRE
    MEAN: for `0 ≤ β`, a field `S` that is the unit on the tree links and FROM a bound `E` of
    the sum over the fine plaquettes of half the squares of its curls, it is at most
    `β (2 E + Σ_p (c_p T_p² + T_p⁴ / 2))` plus the kernel terms minus the fibre mean at `V` of
    the mixed sum at the tree-gauge field. -/
theorem stapled_integratedSlice_secondDifference_le_of_treeRightMove_energy
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) {S : Link4D Nf → G}
    (hS : ∀ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf), S e = 1) {E : ℝ}
    (hE : (∑ p : Plaquette4D Nf,
      (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2) ≤ E)
    (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      β * (2 * E + ∑ p : Plaquette4D Nf,
          (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) * plaqTurnDist R S p ^ 2 +
            (1 / 2 : ℝ) * plaqTurnDist R S p ^ 4)) +
        rightMoveKernelTerm R a S W +
        softFibreMean G (charPlaq G R) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)
          (fun U ↦ -mixedTraceSum R β S (treeGaugeConfig hNf U)) := by
  have hs := continuous_charPlaq G R
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U V
  have hcont : Continuous fun U : Link4D Nf → G ↦
      -mixedTraceSum R β S (treeGaugeConfig hNf U) :=
    ((continuous_mixedTraceSum_left R β S).comp (continuous_treeGaugeConfig hNf)).neg
  have h := stapled_integratedSlice_secondDifference_le_of_treeRightMove G R hNf a β hS W V
  have hfun : (fun U : Link4D Nf → G ↦
        β * ∑ p : Plaquette4D Nf,
            ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
              (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2 -
              (Matrix.trace (plaqMixedMatrix R S (treeGaugeConfig hNf U) p +
                plaqMixedMatrix R S⁻¹ (treeGaugeConfig hNf U) p)).re) +
          ∑ ℓ : Link4D Nc,
            (2 * ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1)) ^ 2) +
              ((|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
                  (pathTurnDist R S ℓ η σ + frobNorm (R.ρ (W ℓ) - 1))) ^ 2)) =
      fun U ↦ -mixedTraceSum R β S (treeGaugeConfig hNf U) +
        (β * (∑ p : Plaquette4D Nf,
            ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
              (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2)) +
          rightMoveKernelTerm R a S W) := by
    funext U
    unfold mixedTraceSum rightMoveKernelTerm
    rw [Finset.sum_sub_distrib]
    ring
  have hsplit := softFibreMean_add_const G hs β hκ hκpos hcont
    (β * (∑ p : Plaquette4D Nf,
        ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
          (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2)) +
      rightMoveKernelTerm R a S W)
  have h2 := h.trans_eq ((congrArg (softFibreMean G (charPlaq G R) β
    (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) hfun).trans
    hsplit)
  have hsum2 : (∑ p : Plaquette4D Nf, frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2) =
      2 * ∑ p : Plaquette4D Nf,
        (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hA : (∑ p : Plaquette4D Nf,
        ((1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
          (1 / 2 : ℝ) * frobNorm (R.ρ (plaquetteHolonomy4D S⁻¹ p) - 1) ^ 2)) ≤
      2 * E + ∑ p : Plaquette4D Nf,
        (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) * plaqTurnDist R S p ^ 2 +
          (1 / 2 : ℝ) * plaqTurnDist R S p ^ 4) := by
    have hpt := Finset.sum_le_sum fun (p : Plaquette4D Nf) (_ : p ∈ Finset.univ) ↦
      half_sq_curls_pair_le R S p
    have hsplit2 : (∑ p : Plaquette4D Nf,
          (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2 +
            (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) * plaqTurnDist R S p ^ 2 +
              (1 / 2 : ℝ) * plaqTurnDist R S p ^ 4))) =
        (∑ p : Plaquette4D Nf, frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) ^ 2) +
          ∑ p : Plaquette4D Nf,
            (frobNorm (R.ρ (plaquetteHolonomy4D S p) - 1) * plaqTurnDist R S p ^ 2 +
              (1 / 2 : ℝ) * plaqTurnDist R S p ^ 4) := Finset.sum_add_distrib
    rw [hsplit2, hsum2] at hpt
    linarith
  have hβA := mul_le_mul_of_nonneg_left hA hβ
  linarith

/-- **`SLC4` (`stapled_integratedSlice_secondDifference_le_of_smoothLift_coarseEnergy`).** THE
    SECOND DIFFERENCE OF THE INTEGRATED SLICE AT THE SMOOTH LIFT, WITH WILSON'S HALF AT THE
    COARSE ENERGY: for `S` the curved trilinear smooth field of a coarse chart field `Y` with
    `‖Y‖ ≤ r_Y ≤ 1/20`, any coarse field `Wc` with the matrices of the coarse field of `Y`,
    `θ τ = 1` and `0 ≤ β`: the bound of the first statement with
    `E = (1 + θ)² Σ_P deficit(P(Wc)) + 527000 (1 + θ)(1 + τ) #plaq r_Y⁴`. -/
theorem stapled_integratedSlice_secondDifference_le_of_smoothLift_coarseEnergy
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (g_c : Site4D Nc → G)
    (Y : Link4D Nc → EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
    (Wc : Link4D Nc → G)
    (hWc : ∀ ℓ : Link4D Nc,
      carrierOnto L (Wc ℓ) =
        carrierOnto L (gaugeTransform4D g_c (curvedCoarseChartField4D L Y) ℓ))
    {r_Y : ℝ} (hr0 : 0 ≤ r_Y) (hr20 : r_Y ≤ 1 / 20)
    (hY : ∀ ℓ : Link4D Nc, ‖Y ℓ‖ ≤ r_Y)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {S : Link4D Nf → G} (hSdef : S = curvedTrilinearSmoothField4D L hNf g_c Y)
    (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G L.carrier.rep) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a U
            (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G L.carrier.rep) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a U
            (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G L.carrier.rep) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a U
            V)) ≤
      β * (2 * ((1 + θ) ^ 2 *
              (∑ P : Plaquette4D Nc,
                pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Wc P)) +
            527000 * (1 + θ) * (1 + τ) * (Fintype.card (Plaquette4D Nf) : ℝ) * r_Y ^ 4) +
          ∑ p : Plaquette4D Nf,
            (frobNorm (L.carrier.rep.ρ (plaquetteHolonomy4D S p) - 1) *
                plaqTurnDist L.carrier.rep S p ^ 2 +
              (1 / 2 : ℝ) * plaqTurnDist L.carrier.rep S p ^ 4)) +
        rightMoveKernelTerm L.carrier.rep a S W +
        softFibreMean G (charPlaq G L.carrier.rep) β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G L.carrier.rep) a U V)
          (fun U ↦ -mixedTraceSum L.carrier.rep β S (treeGaugeConfig hNf U)) := by
  subst hSdef
  exact stapled_integratedSlice_secondDifference_le_of_treeRightMove_energy G L.carrier.rep
    hNf a hβ (curvedTrilinearSmoothField4D_tree_and_corner_exact L hNf g_c Y).1
    (sum_half_sq_curl_smoothField_le L hNf g_c Y Wc hWc hr0 hr20 hY hθ hθτ) W V

end

end Aperanton.SmoothLiftMoveInTheBlockTreeGaugeAndCoarseEnergyOfWilsonHalf4D
