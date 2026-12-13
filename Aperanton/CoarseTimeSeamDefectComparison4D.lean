/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
import Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

/-!
# The swap defect through the ladder: the seam defect of the conditioned fibre and the defect
# of the coarse marginal
(`Aperanton.CoarseTimeSeamDefectComparison4D`, `CTS1` to `CTS5`)

The route to statement S2 of the operator's plan of 2026-12-10 (Stage 1, its third bridge): the
swap defect at the side `2 ^ r * L_c` is split, through the ladder of `r` block steps down to the
two boxes of the side `L_c`, into PIECE 1 (the weights of the two ladders at two reference
coarsest fields) and PIECE 2 (the two coarse marginals), with no remainder; Piece 2 is bounded
with no hypothesis by the sharpness of the bottom rung; the bottom rung is written through the
coarse-time slabs of root 1031.

## What it binds

`swapDefect4D`, `wilsonPartition4D`, `boxHalf4D`, `boxFull4D`, `scaleBox4D`,
`iterStapledBoltzmann4D` with `iterStapledBoltzmann4D_partition_eq`, `stepStapledWeight`,
`ladderUpperWeight` and `linkKerRatio_ge` of root 1042, `stapledBlockKer` with
`stapledBlockKer_eq_prod_coarseTimeSlabs` and `coarseTimeSlabKer` of root 1031.

## What it proves

1. **`CTS1` (`ladderMarginalRatio`, `log_wilsonPartition4D_scaleBox_eq`).** On any box and at
   any depth: `log Z = log W(V₀) + log ∫ W(V) / W(V₀) dV`, `W` the coarsest weight of the ladder
   and `V₀` any reference coarsest field.
2. **`CTS2` (`seamDefect`, `marginalDefect`, `swapDefect4D_eq_seamDefect_add_marginalDefect`).**
   THE SPLIT, an identity at every `0 ≤ β₀`, every depth, every sharpness sequence and every pair
   of reference fields: `swapDefect4D (2 ^ r * L_c) = seamDefect + marginalDefect`, with
   `seamDefect = 2 log W_half(V_h) - log W_full(V_f)` and
   `marginalDefect = 2 log ∫ W_half / W_half(V_h) - log ∫ W_full / W_full(V_f)`.
3. **`CTS3` (`stapledBlockKer_ge_exp_mul`, `stepStapledWeight_ge_exp_mul`,
   `abs_log_integral_div_le_of_ratio`, `abs_log_ladderMarginalRatio_le`).** For `|s| ≤ b`: two
   values of the block kernel at one fine field differ by at most the factor
   `exp (2 |a| b · #links)`; so do two values of the coarse weight of one block step over any
   continuous positive fine weight; and the logarithm of the marginal ratio of the ladder of
   depth `r + 1` is at most `2 |aSeq 0| b · #links` in size.
4. **`CTS4` (`abs_marginalDefect_le`, `abs_swapDefect4D_sub_seamDefect_le`,
   `swapDefect4D_le_of_seamDefect_le`, `seamDefect_eq_swapDefect4D_of_zero_sharpness`).** PIECE 2
   WITH NO HYPOTHESIS: `|marginalDefect| ≤ 2 |aSeq 0| b (2 #links_half + #links_full)` at the
   depth `r + 1`; so the swap defect is within that number of the seam defect, a bound `p` of
   the seam defect gives the swap defect at most `p` plus that number, and AT THE SHARPNESS
   `aSeq 0 = 0` THE SEAM DEFECT IS THE SWAP DEFECT: Piece 2 cannot be sent to `0` by the bottom
   sharpness without Piece 1 becoming the whole statement.
5. **`CTS5` (`stepStapledWeight_eq_integral_prod_coarseTimeSlabs`,
   `iterStapledBoltzmann4D_succ_eq_integral_prod_coarseTimeSlabs`).** THE BOTTOM RUNG THROUGH THE
   COARSE-TIME SLABS: the coarsest weight of the ladder of depth `r + 1` at `V` is the integral
   over the field of the level `1` of (the product over the coarse times of the slab kernels of
   root 1031 at `V`) times (the weight of the rungs above). In the half box the product has
   `L_c` slabs, in the full box `2 L_c`.

## Its strength

Every statement holds with no hypothesis beyond `0 ≤ β₀`, the continuity of the plaquette
function and, in items 3 and 4, a bound `b` of it. Statement S2 asks the swap defect at most
`1 / 80` at one side above the entrance: by item 4 it holds FROM a bound of the seam defect and
the size of the bottom sharpness; no bound of the seam defect is proved here.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function, every
base side `L_c ≥ 1`, every depth, every sharpness sequence, every pair of reference fields.

## The control

The swap defect claimed equal to the seam defect alone at every sharpness (the marginal defect
left out), rejected at the claim.
-/

set_option autoImplicit false

namespace Aperanton.CoarseTimeSeamDefectComparison4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSlabLocalityAndBandGapHarmonicS24D

noncomputable section

/-! ## Section 1 (`CTS1`). The partition function through the ladder at a reference field -/

/-- **`CTS1` (`ladderMarginalRatio`).** THE COARSE MARGINAL AT A REFERENCE FIELD: the Haar
    integral over the coarsest field `V` of the ladder's coarsest weight at `V` over its value
    at the reference field `V₀`. -/
def ladderMarginalRatio (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₀ : Link4D Nc → G) : ℝ :=
  ∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β₀ Nc r V /
    iterStapledBoltzmann4D G s aSeq β₀ Nc r V₀ ∂(linkHaar4D G Nc)

/-- **`CTS1` (`iterStapledBoltzmann4D_pos'`).** The coarsest weight of the ladder is positive. -/
theorem iterStapledBoltzmann4D_pos' (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
  iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
    (fun U ↦ wilsonBoltzmann4D_pos s β₀ U) V

/-- **`CTS1` (`continuous_iterStapledBoltzmann4D'`).** The coarsest weight of the ladder is
    continuous. -/
theorem continuous_iterStapledBoltzmann4D' (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (iterStapledBoltzmann4D G s aSeq β₀ Nc r) :=
  continuous_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)

/-- **`CTS1` (`ladderMarginalRatio_eq`).** The marginal ratio is the partition function of the
    fine box over the ladder's weight at the reference field. -/
theorem ladderMarginalRatio_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₀ : Link4D Nc → G) :
    ladderMarginalRatio G s aSeq β₀ Nc r V₀ =
      wilsonPartition4D G s β₀ (scaleBox4D r Nc) /
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V₀ := by
  unfold ladderMarginalRatio
  rw [integral_div, iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]

/-- **`CTS1` (`log_wilsonPartition4D_scaleBox_eq`).** THE PARTITION FUNCTION THROUGH THE LADDER
    AT A REFERENCE FIELD: `log Z = log W(V₀) + log ∫ W(V) / W(V₀) dV`. -/
theorem log_wilsonPartition4D_scaleBox_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₀ : Link4D Nc → G) :
    Real.log (wilsonPartition4D G s β₀ (scaleBox4D r Nc)) =
      Real.log (iterStapledBoltzmann4D G s aSeq β₀ Nc r V₀) +
        Real.log (ladderMarginalRatio G s aSeq β₀ Nc r V₀) := by
  have hW₀ : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V₀ :=
    iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc r V₀
  have hZ : 0 < wilsonPartition4D G s β₀ (scaleBox4D r Nc) := wilsonPartition4D_pos G hs β₀ _
  rw [ladderMarginalRatio_eq G hs aSeq β₀ Nc r V₀, Real.log_div hZ.ne' hW₀.ne']
  ring

/-! ## Section 2 (`CTS2`). The split of the swap defect -/

/-- **`CTS2` (`seamDefect`).** PIECE 1, THE SEAM DEFECT OF THE CONDITIONED FIBRE: twice the
    logarithm of the half box's ladder weight at its reference field minus the logarithm of the
    full box's ladder weight at its reference field. -/
def seamDefect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) : ℝ :=
  2 * Real.log (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) r V_h) -
    Real.log (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) r V_f)

/-- **`CTS2` (`marginalDefect`).** PIECE 2, THE DEFECT OF THE COARSE MARGINALS: twice the
    logarithm of the half box's marginal ratio minus the logarithm of the full box's. -/
def marginalDefect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) : ℝ :=
  2 * Real.log (ladderMarginalRatio G s aSeq β₀ (boxHalf4D L_c) r V_h) -
    Real.log (ladderMarginalRatio G s aSeq β₀ (boxFull4D L_c) r V_f)

/-- **`CTS2` (`swapDefect4D_eq_seamDefect_add_marginalDefect`).** THE SPLIT OF THE SWAP DEFECT
    THROUGH THE LADDER, with no remainder: at every `0 ≤ β₀`, every depth `r`, every sharpness
    sequence and every pair of reference coarsest fields,
    `swapDefect4D (2 ^ r * L_c) = seamDefect + marginalDefect`. -/
theorem swapDefect4D_eq_seamDefect_add_marginalDefect (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c]
    (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    swapDefect4D G s β₀ (2 ^ r * L_c) =
      seamDefect G s aSeq β₀ L_c r V_h V_f + marginalDefect G s aSeq β₀ L_c r V_h V_f := by
  have hL : 0 < 2 ^ r * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) r) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  have hNe : NeZero (2 ^ r * L_c) := ⟨hL.ne'⟩
  have hsw : swapDefect4D G s β₀ (2 ^ r * L_c) =
      2 * Real.log (wilsonPartition4D G s β₀ (boxHalf4D (2 ^ r * L_c))) -
        Real.log (wilsonPartition4D G s β₀ (boxFull4D (2 ^ r * L_c))) := by
    unfold swapDefect4D
    simp only [hL, ↓reduceDIte, max_eq_left hβ₀]
  have hh : wilsonPartition4D G s β₀ (boxHalf4D (2 ^ r * L_c)) =
      wilsonPartition4D G s β₀ (scaleBox4D r (boxHalf4D L_c)) :=
    wilsonPartition4D_congr_sides G (scaleBox4D_boxHalf4D r L_c).symm
  have hf : wilsonPartition4D G s β₀ (boxFull4D (2 ^ r * L_c)) =
      wilsonPartition4D G s β₀ (scaleBox4D r (boxFull4D L_c)) :=
    wilsonPartition4D_congr_sides G (scaleBox4D_boxFull4D r L_c).symm
  rw [hsw, hh, hf, log_wilsonPartition4D_scaleBox_eq G hs aSeq β₀ (boxHalf4D L_c) r V_h,
    log_wilsonPartition4D_scaleBox_eq G hs aSeq β₀ (boxFull4D L_c) r V_f]
  unfold seamDefect marginalDefect
  ring

/-! ## Section 3 (`CTS3`). Two values of the coarse weight, with no hypothesis -/

/-- **`CTS3` (`stapledBlockKer_ge_exp_mul`).** For `|s| ≤ b`, two values of the block kernel at
    one fine field differ by at most the factor `exp (2 |a| b)` per coarse link. -/
theorem stapledBlockKer_ge_exp_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (a : ℝ) (U : Link4D Nf → G) (V V₀ : Link4D Nc → G) :
    Real.exp (-(2 * (|a| * b))) ^ Fintype.card (Link4D Nc) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀ ≤
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V := by
  unfold stapledBlockKer
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun ℓ _ ↦ mul_nonneg (Real.exp_pos _).le (stapledLinkKer_pos G hs a U ℓ (V₀ ℓ)).le)
    fun ℓ _ ↦ ?_
  have hr := linkKerRatio_ge G hs hb a ℓ (V₀ ℓ) (V ℓ) U
  unfold linkKerRatio at hr
  rwa [le_div_iff₀ (stapledLinkKer_pos G hs a U ℓ (V₀ ℓ))] at hr

/-- **`CTS3` (`stepStapledWeight_ge_exp_mul`).** The same for the coarse weight of one block
    step over any continuous positive fine weight. -/
theorem stepStapledWeight_ge_exp_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (a : ℝ) {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V V₀ : Link4D Nc → G) :
    Real.exp (-(2 * (|a| * b))) ^ Fintype.card (Link4D Nc) *
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V₀ ≤
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V := by
  have hκ : ∀ V' : Link4D Nc → G, Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' * ω U :=
    fun V' ↦ (continuous_stapledBlockKer_left G hs a V').mul hω
  unfold stepStapledWeight
  rw [← integral_const_mul]
  refine integral_mono (integrable_continuous_linkHaar4D G (continuous_const.mul (hκ V₀)))
    (integrable_continuous_linkHaar4D G (hκ V)) fun U ↦ ?_
  dsimp only
  have h := stapledBlockKer_ge_exp_mul G hs hb a U V V₀
  calc Real.exp (-(2 * (|a| * b))) ^ Fintype.card (Link4D Nc) *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀ * ω U)
      = Real.exp (-(2 * (|a| * b))) ^ Fintype.card (Link4D Nc) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀ * ω U := by ring
    _ ≤ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U :=
        mul_le_mul_of_nonneg_right h (hωpos U).le

/-- **`CTS3` (`abs_log_integral_div_le_of_ratio`).** A continuous positive weight any two of
    whose values differ by at most the factor `1 / q` has the logarithm of its marginal ratio
    at most `-log q` in size. -/
theorem abs_log_integral_div_le_of_ratio (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {W : (Link4D N → G) → ℝ} (hWc : Continuous W) (hWpos : ∀ V, 0 < W V) {q : ℝ}
    (hq : 0 < q) (hratio : ∀ V V' : Link4D N → G, q * W V' ≤ W V) (V₀ : Link4D N → G) :
    |Real.log (∫ V : Link4D N → G, W V / W V₀ ∂(linkHaar4D G N))| ≤ -Real.log q := by
  have hint : Integrable (fun V : Link4D N → G ↦ W V / W V₀) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hWc.div_const _)
  have hlo : q ≤ ∫ V : Link4D N → G, W V / W V₀ ∂(linkHaar4D G N) := by
    have hconst : (∫ _V : Link4D N → G, q ∂(linkHaar4D G N)) = q := by
      simp only [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono (integrable_const q) hint fun V ↦ ?_
    dsimp only
    rw [le_div_iff₀ (hWpos V₀)]
    exact hratio V V₀
  have hhi : (∫ V : Link4D N → G, W V / W V₀ ∂(linkHaar4D G N)) ≤ q⁻¹ := by
    have hconst : (∫ _V : Link4D N → G, q⁻¹ ∂(linkHaar4D G N)) = q⁻¹ := by
      simp only [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono hint (integrable_const q⁻¹) fun V ↦ ?_
    dsimp only
    rw [div_le_iff₀ (hWpos V₀), inv_mul_eq_div, le_div_iff₀ hq]
    have h := hratio V₀ V
    linarith
  have hpos : 0 < ∫ V : Link4D N → G, W V / W V₀ ∂(linkHaar4D G N) := lt_of_lt_of_le hq hlo
  have h1 := Real.log_le_log hq hlo
  have h2 := Real.log_le_log hpos hhi
  rw [Real.log_inv] at h2
  rw [abs_le]
  exact ⟨by linarith, h2⟩

/-- **`CTS3` (`abs_log_ladderMarginalRatio_le`).** THE MARGINAL RATIO OF THE LADDER, WITH NO
    HYPOTHESIS: for `|s| ≤ b`, at the depth `r + 1` and at every reference field, its logarithm
    is at most `2 |aSeq 0| b` times the number of coarse links in size. -/
theorem abs_log_ladderMarginalRatio_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (V₀ : Link4D Nc → G) :
    |Real.log (ladderMarginalRatio G s aSeq β₀ Nc (r + 1) V₀)| ≤
      2 * (|aSeq 0| * b) * (Fintype.card (Link4D Nc) : ℝ) := by
  have hq : 0 < Real.exp (-(2 * (|aSeq 0| * b))) ^ Fintype.card (Link4D Nc) :=
    pow_pos (Real.exp_pos _) _
  have hratio : ∀ V V' : Link4D Nc → G,
      Real.exp (-(2 * (|aSeq 0| * b))) ^ Fintype.card (Link4D Nc) *
          iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V' ≤
        iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V := by
    intro V V'
    rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
    exact stepStapledWeight_ge_exp_mul G hs hb (aSeq 0)
      (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
      (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V V'
  have h := abs_log_integral_div_le_of_ratio G
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ Nc (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nc (r + 1) V) hq hratio V₀
  have hlog : -Real.log (Real.exp (-(2 * (|aSeq 0| * b))) ^ Fintype.card (Link4D Nc)) =
      2 * (|aSeq 0| * b) * (Fintype.card (Link4D Nc) : ℝ) := by
    rw [Real.log_pow, Real.log_exp]
    ring
  rw [hlog] at h
  exact h

/-! ## Section 4 (`CTS4`). Piece 2 with no hypothesis, and the seesaw -/

/-- **`CTS4` (`abs_marginalDefect_le`).** PIECE 2 WITH NO HYPOTHESIS: for `|s| ≤ b`, at the depth
    `r + 1`, the defect of the coarse marginals is at most
    `2 |aSeq 0| b (2 #links_half + #links_full)` in size. -/
theorem abs_marginalDefect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |marginalDefect G s aSeq β₀ L_c (r + 1) V_h V_f| ≤
      2 * (|aSeq 0| * b) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) := by
  have hh := abs_le.mp
    (abs_log_ladderMarginalRatio_le G hs hb aSeq β₀ (boxHalf4D L_c) r V_h)
  have hf := abs_le.mp
    (abs_log_ladderMarginalRatio_le G hs hb aSeq β₀ (boxFull4D L_c) r V_f)
  have he : 2 * (|aSeq 0| * b) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) =
      2 * (2 * (|aSeq 0| * b) * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ)) +
        2 * (|aSeq 0| * b) * (Fintype.card (Link4D (boxFull4D L_c)) : ℝ) := by ring
  unfold marginalDefect
  rw [he, abs_le]
  exact ⟨by linarith [hh.1, hf.2], by linarith [hh.2, hf.1]⟩

/-- **`CTS4` (`abs_swapDefect4D_sub_seamDefect_le`).** The swap defect at the side
    `2 ^ (r + 1) * L_c` is within `2 |aSeq 0| b (2 #links_half + #links_full)` of the seam
    defect, at every pair of reference fields. -/
theorem abs_swapDefect4D_sub_seamDefect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c]
    (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) -
        seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f| ≤
      2 * (|aSeq 0| * b) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) := by
  have hsplit := swapDefect4D_eq_seamDefect_add_marginalDefect G hs aSeq hβ₀ L_c (r + 1)
    V_h V_f
  have hm := abs_marginalDefect_le G hs hb aSeq β₀ L_c r V_h V_f
  have he : swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) -
      seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f =
      marginalDefect G s aSeq β₀ L_c (r + 1) V_h V_f := by
    rw [hsplit]
    ring
  rw [he]
  exact hm

/-- **`CTS4` (`swapDefect4D_le_of_seamDefect_le`).** FROM a bound `p` of the seam defect: the
    swap defect at the side `2 ^ (r + 1) * L_c` is at most
    `p + 2 |aSeq 0| b (2 #links_half + #links_full)`. -/
theorem swapDefect4D_le_of_seamDefect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c]
    (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f ≤ p) :
    swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) ≤
      p + 2 * (|aSeq 0| * b) *
        (2 * (Fintype.card (Link4D (boxHalf4D L_c)) : ℝ) +
          (Fintype.card (Link4D (boxFull4D L_c)) : ℝ)) := by
  have h := (abs_le.mp
    (abs_swapDefect4D_sub_seamDefect_le G hs hb aSeq hβ₀ L_c r V_h V_f)).2
  linarith

/-- **`CTS4` (`seamDefect_eq_swapDefect4D_of_zero_sharpness`).** THE SEESAW: at the bottom
    sharpness `aSeq 0 = 0` the seam defect IS the swap defect, at every pair of reference
    fields. Piece 2 is sent to `0` by the bottom sharpness only with Piece 1 becoming the whole
    statement. -/
theorem seamDefect_eq_swapDefect4D_of_zero_sharpness (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (h0 : aSeq 0 = 0)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f = swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) := by
  have h := abs_swapDefect4D_sub_seamDefect_le G hs hb aSeq hβ₀ L_c r V_h V_f
  rw [h0, abs_zero, zero_mul, mul_zero, zero_mul] at h
  have h' := abs_nonpos_iff.mp h
  linarith

/-! ## Section 5 (`CTS5`). The bottom rung through the coarse-time slabs -/

/-- **`CTS5` (`stepStapledWeight_eq_integral_prod_coarseTimeSlabs`).** The coarse weight of one
    block step is the integral over the fine field of (the product over the coarse times of the
    slab kernels) times (the fine weight). -/
theorem stepStapledWeight_eq_integral_prod_coarseTimeSlabs (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ω : (Link4D Nf → G) → ℝ)
    (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V =
      ∫ U : Link4D Nf → G,
        (∏ t_c : ZMod (Nc 0), coarseTimeSlabKer G s a U V t_c) * ω U ∂(linkHaar4D G Nf) := by
  unfold stepStapledWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [(stapledBlockKer_eq_prod_coarseTimeSlabs G hs a U V).1]

/-- **`CTS5` (`iterStapledBoltzmann4D_succ_eq_integral_prod_coarseTimeSlabs`).** THE COARSEST
    WEIGHT OF THE LADDER THROUGH THE COARSE-TIME SLABS OF THE BOTTOM RUNG: at the depth `r + 1`
    and the coarsest field `V` it is the integral over the field of the level `1` of (the
    product over the coarse times of the slab kernels of the sharpness `aSeq 0` at `V`) times
    (the weight of the rungs above). -/
theorem iterStapledBoltzmann4D_succ_eq_integral_prod_coarseTimeSlabs (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V =
      ∫ U : Link4D (scaleBox4D 1 Nc) → G,
        (∏ t_c : ZMod (Nc 0), coarseTimeSlabKer G s (aSeq 0) U V t_c) *
          ladderUpperWeight G s aSeq β₀ Nc r U ∂(linkHaar4D G (scaleBox4D 1 Nc)) := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  exact stepStapledWeight_eq_integral_prod_coarseTimeSlabs G hs (aSeq 0)
    (ladderUpperWeight G s aSeq β₀ Nc r) V

end

end Aperanton.CoarseTimeSeamDefectComparison4D
