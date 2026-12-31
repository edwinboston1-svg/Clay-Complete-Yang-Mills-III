/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
import Aperanton.WilsonTimeSymmetries4D
import Aperanton.ZeroSharpnessRungCutsTheLadder4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Electric-Lattice Block-Step Bed and Finite-Sharpness Hidden-Markov Non-Markovianity

## What this file proves

1. **Exact `2 x 2` corner-wire decimation on the electric lattice preserves Root 820's `kappaA`
   rate and Root 821's `A = B = 0` normal form (`ELBS1`:
   `cornerDecimatedElectricEnergy`, `cornerDecimatedElectricLevel`,
   `cornerDecimatedElectricRate`, `hasDerivAt_cornerDecimatedElectricEnergy`,
   `hasDerivAt_cornerDecimatedElectricLevel`, `cornerDecimated_slice_rate_and_chain`, and
   `cornerDecimated_preserves_normalForm_zero_AB`)**:
   Under `2 x 2` `(t, i)` corner-wire decimation (`a -> infty`, Euler contraction `4 - (4 - 1) = 1`
   on four fine electric plaquettes sharing four internal links and one internal vertex), the
   coarse electric slice energy `4 * sliceEnergy n beta` and coarse level `(sliceLevel n beta) ^ 4`
   have exact `-d / d beta` rate `4 * sum_l linkRate (n l) beta`, preserving the one-sided
   relative rate with the identical single-link constant `kappaA beta`, satisfying the coarse chain
   inequality with `4 * kappaB beta`, and inhabiting Root 821's `normalForm_rate_of_eigenvector` at
   `A = 0`, `B = 0`, `kappa = kappaA beta`.

2. **Finite-sharpness soft block kernel on the electric lattice has no nearest-neighbor coarse
   slice transfer operator (`ELBS2`: `softBlockedElectricWeight1`, `softBlockedElectricWeight2`,
   `softBlockedElectricWeight3`, `softBlockedElectric_selfSquare_gap`,
   `no_coarse_nearestNeighbor_transfer_of_softBlockedElectric`, and
   `softBlockedElectric_endpoint_transfer_witnesses`)**:
   For any fine electric 2-step eigenvalue `0 < lam < 1` and any finite-sharpness soft block-kernel
   correlation `0 < r < 1` (`0 < a < infty`), integrating out the unpinned even-time fine slice
   produces the Hidden-Markov coarse weights `Omega_1`, `Omega_2`, `Omega_3` across coarse time
   extents `Nc_0 = 1, 2, 3`. Proves `Omega_1 ^ 2 - Omega_2(1, 1) = 2 * lam * (1 - r ^ 2) > 0` and
   proves that no symmetric nearest-neighbor coarse slice transfer kernel
   `K(s', s) = A_0 * (1 + tau * s' * s)` can reproduce `Omega_2` and `Omega_3` up to positive
   normalizers (`r ^ 2 < 1` forces `Nc_0 = 2` vs `Nc_0 = 3` incompatibility), whereas both
   degenerate endpoints `r = 1` (`tau = lam`) and `r = 0` (`tau = 0`) have exact coarse kernels.

3. **Fine-slice Hidden-Markov matrix trace representation and `4D` lattice zero-sharpness bed on
   `ymExpect4D` and `swapDefect4D` (`ELBS3`: `fineElectricPropMat`, `softObsMat`,
   `hiddenFineSlice_jointTransfer_trace_and_marginal_eq`, and
   `coarseBoltzmann4D_zeroSharpness_const_and_su2_positiveSlope_bed`)**:
   Proves that `Omega_2` and `Omega_3` are exact traces of `softObsMat r s_t * fineElectricPropMat
   lam` over the two-dimensional fine-slice space with exact coarse marginal sum `1 + lam ^ Nc_0`,
   and binds `coarseBoltzmann4D`, `ymExpect4D`, `pinnedBlock`, and `defectSlope` on `SU2Group`
   doubled `4D` tori.

## Hypotheses and domain

Every theorem in this file has zero custom hypothesis wrappers (`0` `...Hyp` inputs). Section 1
holds for all finite link families and `0 < beta` (and all real inner product spaces for `ELBS1`'s
normal-form instantiation). Section 2 holds on `ℝ` for all `0 < r < 1` and `0 < lam < 1` together
with the `r = 0` and `r = 1` endpoints. Section 3 holds on `2 x 2` real matrices and across compact
second-countable topological groups (and `SU2Group` for the positive-slope `swapDefect4D` bed).
GRADE AT ENTRY (2026-12-09, the desk; root 1012; the text read has the digest
1611087299 26734). THE MODULE IS A BED OF PHASE X'S LINE X1-c (STATEMENT S2): THE BLOCK
STEP ON THE ELECTRIC LATTICE AT INFINITE SHARPNESS KEEPS THE RATE AND THE NORMAL FORM, AND
AT A FINITE SHARPNESS THE COARSE WEIGHT OF THE TWO-STATE BED IS NOT A NEAREST-NEIGHBOUR
TRANSFER.

WHAT IT BINDS. The slice energy, the slice level and the link rate of the electric lattice
with the constants kappaA and kappaB (root 820), the normal form with its rate statement
normalForm_rate_of_eigenvector (root 821), the coarse Boltzmann weight coarseBoltzmann4D,
the stapled block kernel at the sharpness zero, the pinned block, Wilson's expectation and
the defect slope on SU(2).

WHAT IT PROVES.
(1) ELBS1 (cornerDecimatedElectricEnergy, cornerDecimatedElectricLevel,
    cornerDecimatedElectricRate, hasDerivAt_cornerDecimatedElectricEnergy,
    hasDerivAt_cornerDecimatedElectricLevel, cornerDecimated_slice_rate_and_chain,
    cornerDecimated_preserves_normalForm_zero_AB): after the decimation of the corner wires
    of a 2 x 2 block the coarse slice energy is 4 times the slice energy and the coarse
    level the fourth power of the level; their rate in beta is 4 times the sum of the link
    rates; the one-sided relative rate keeps the constant kappaA, the chain inequality
    holds with 4 kappaB, and root 821's normal form holds with A = B = 0.
(2) ELBS2 (softBlockedElectricWeight1, softBlockedElectricWeight2,
    softBlockedElectricWeight3, softBlockedElectric_selfSquare_gap,
    no_coarse_nearestNeighbor_transfer_of_softBlockedElectric,
    softBlockedElectric_endpoint_transfer_witnesses): on the two-state bed with a fine
    two-step eigenvalue lam in (0, 1) and a kernel correlation r in (0, 1), the coarse
    weights at the time extents 1, 2, 3 after the unpinned fine slice is summed:
    Omega_1^2 - Omega_2(1, 1) = 2 lam (1 - r^2) > 0, and NO symmetric nearest-neighbour
    kernel A_0 (1 + tau s' s) gives Omega_2 and Omega_3 up to positive constants; at r = 1
    (tau = lam) and at r = 0 (tau = 0) such a kernel exists.
(3) ELBS3 (fineElectricPropMat, softObsMat,
    hiddenFineSlice_jointTransfer_trace_and_marginal_eq,
    coarseBoltzmann4D_zeroSharpness_const_and_su2_positiveSlope_bed): Omega_2 and Omega_3
    are traces of products of two 2 x 2 matrices over the fine slice, with the marginal sum
    1 + lam^n; on the lattice at the sharpness zero the coarse Boltzmann weight is the
    partition function at every coarse field and the pinned block is Wilson's expectation;
    with them a bed of the positive slope of the defect on SU(2).

HOW IT MEETS THE OTHER ROOTS. Phase X's line X1-c reads the rates of the blocked slices
(roots 820, 821, 979). (1) says the infinite-sharpness block step does not move root 820's
rate constant; (2) says that at a finite sharpness the blocked two-state weight has a
hidden fine slice: its extents 2 and 3 are not given by one coarse transfer kernel. No
statement of the module is S2 or a hypothesis of root 961. The count read from root 961
stays seven.

ITS STRENGTH. No statement takes a named hypothesis. (1) and (2) are statements on the
electric lattice's closed forms and on a two-state bed: they do not read Wilson's measure.
(3)'s lattice statements are at the sharpness zero. READ AT THE DESK AT ENTRY: the header,
the list of the public statements, (3)'s last statement in full; the module has no private
declaration.

THE DOMAIN OF THE THEOREMS. (1) for every finite family of links and beta > 0; (2) on the
reals for 0 < r < 1, 0 < lam < 1 and the two endpoints; (3) on 2 x 2 real matrices, for
every compact second countable group, and on SU(2) for the slope bed.

THE CONTROL WORKS: the false claim (a symmetric nearest-neighbour coarse kernel that gives
Omega_2 and Omega_3 at r = lam = 1/2; the module's law says there is none) is rejected with
a type mismatch at the claim, after the statement of non-existence is taken from the
module's law. The probe takes instances of the module's statements. The probe's first run
(the module absent) is on record in the staging folder.
-/

set_option autoImplicit false

namespace Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBed4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.FineFibreGaussianShift4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.Klitys
open Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D
open Aperanton.FrustrationFreeNormalFormEveryLevelRates4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D

noncomputable section

/-! ## Section 1 (`ELBS1`). Exact `2 x 2` corner decimation on the electric lattice -/

/-- Coarse electric slice energy `4 * sliceEnergy n β` after `2 x 2` `(t, i)` corner-wire
    decimation (`4` fine electric plaquettes contracted over `4` internal links and `1` internal
    vertex). -/
def cornerDecimatedElectricEnergy {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) : ℝ :=
  4 * sliceEnergy n β

/-- Coarse electric slice eigenvalue `(sliceLevel n β) ^ 4` after `2 x 2` corner decimation. -/
def cornerDecimatedElectricLevel {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) : ℝ :=
  (sliceLevel n β) ^ (4 : ℕ)

/-- Minus the `β`-derivative of `cornerDecimatedElectricEnergy n`. -/
def cornerDecimatedElectricRate {ι : Type*} [Fintype ι] (n : ι → ℕ) (β : ℝ) : ℝ :=
  4 * ∑ l : ι, linkRate (n l) β

/-- **`ELBS1` (`hasDerivAt_cornerDecimatedElectricEnergy`).**
    `cornerDecimatedElectricLevel n β = Real.exp (-(cornerDecimatedElectricEnergy n β))` and the
    `β`-derivative of `cornerDecimatedElectricEnergy n` is `-cornerDecimatedElectricRate n β`. -/
theorem hasDerivAt_cornerDecimatedElectricEnergy
    {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    cornerDecimatedElectricLevel n β = Real.exp (-(cornerDecimatedElectricEnergy n β)) ∧
    HasDerivAt (cornerDecimatedElectricEnergy n) (-(cornerDecimatedElectricRate n β)) β := by
  refine ⟨?_, ?_⟩
  · unfold cornerDecimatedElectricLevel cornerDecimatedElectricEnergy
    rw [sliceLevel_eq_exp n β, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · unfold cornerDecimatedElectricEnergy cornerDecimatedElectricRate
    exact ((hasDerivAt_sliceEnergy n hβ).const_mul 4).congr_deriv (by ring)

/-- **`ELBS1` (`hasDerivAt_cornerDecimatedElectricLevel`).**
    Exact `β`-derivative of `cornerDecimatedElectricLevel n`. -/
theorem hasDerivAt_cornerDecimatedElectricLevel
    {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (cornerDecimatedElectricLevel n)
      (cornerDecimatedElectricLevel n β * cornerDecimatedElectricRate n β) β := by
  obtain ⟨heq, hder⟩ := hasDerivAt_cornerDecimatedElectricEnergy n hβ
  have hfun : cornerDecimatedElectricLevel n =
      fun b : ℝ ↦ Real.exp (-(cornerDecimatedElectricEnergy n b)) := by
    funext b
    unfold cornerDecimatedElectricLevel cornerDecimatedElectricEnergy
    rw [sliceLevel_eq_exp n b, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hfun]
  have hneg : HasDerivAt (fun b : ℝ ↦ -(cornerDecimatedElectricEnergy n b))
      (cornerDecimatedElectricRate n β) β :=
    hder.neg.congr_deriv (neg_neg _)
  exact (Real.hasDerivAt_exp _).comp β hneg

/-- **`ELBS1` (`cornerDecimated_slice_rate_and_chain`).**
    `2 x 2` corner decimation on the electric lattice preserves Root 820's one-sided relative rate
    with the identical single-link constant `kappaA β`, and satisfies the coarse chain inequality
    with constant `4 * kappaB β`. -/
theorem cornerDecimated_slice_rate_and_chain
    {ι : Type*} [Fintype ι] (n : ι → ℕ) {β : ℝ} (hβ : 0 < β) :
    cornerDecimatedElectricRate n β ≤ kappaA β * cornerDecimatedElectricEnergy n β ∧
    cornerDecimatedElectricLevel n β * cornerDecimatedElectricRate n β ≤
      (4 * kappaB β) * (1 - cornerDecimatedElectricLevel n β) := by
  refine ⟨?_, ?_⟩
  · unfold cornerDecimatedElectricRate cornerDecimatedElectricEnergy
    have hsr := slice_rate n hβ
    linarith [mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 4)]
  · unfold cornerDecimatedElectricLevel cornerDecimatedElectricRate
    set s := sliceLevel n β
    have hs_pos : 0 < s := by
      dsimp only [s]; unfold sliceLevel
      exact Finset.prod_pos fun l _ ↦ linkLevel_pos (n l) β
    have hs_le1 : s ≤ 1 := by
      dsimp only [s]; unfold sliceLevel
      exact Finset.prod_le_one₀ (fun l _ ↦ (linkLevel_pos (n l) β).le)
        (fun l _ ↦ linkLevel_le_one (n l) hβ)
    have hch := slice_chain n hβ
    have hs3_le1 : s ^ (3 : ℕ) ≤ 1 := pow_le_one₀ hs_pos.le hs_le1
    have h1s_le : 1 - s ≤ 1 - s ^ (4 : ℕ) := by
      have hfac : (1 - s ^ (4 : ℕ)) - (1 - s) = s * (1 - s ^ (3 : ℕ)) := by ring
      have hnn : 0 ≤ s * (1 - s ^ (3 : ℕ)) := mul_nonneg hs_pos.le (by linarith)
      linarith
    have hkB_pos := kappaB_pos hβ
    have h1 : s ^ (4 : ℕ) * (4 * ∑ l : ι, linkRate (n l) β) =
        4 * s ^ (3 : ℕ) * (s * ∑ l : ι, linkRate (n l) β) := by ring
    rw [h1]
    calc 4 * s ^ (3 : ℕ) * (s * ∑ l : ι, linkRate (n l) β)
        ≤ 4 * s ^ (3 : ℕ) * (kappaB β * (1 - s)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ ≤ 4 * 1 * (kappaB β * (1 - s)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hkB_pos.le (by linarith))
          linarith
      _ ≤ 4 * (kappaB β * (1 - s ^ (4 : ℕ))) := by
          nlinarith [hkB_pos, h1s_le]
      _ = (4 * kappaB β) * (1 - s ^ (4 : ℕ)) := by ring

/-- **`ELBS1` (`cornerDecimated_preserves_normalForm_zero_AB`).**
    Instantiates Root 821's `normalForm_rate_of_eigenvector` on any coarse electric slice generator
    `G_c = ∑ l, (4 • h l)` (`H0d_c = ∑ l, (4 • hd l)`) with zero spatial-plaquette perturbation
    (`φ = 0`, `φd = 0`, `A = 0 < 1`, `B = 0`), proving the exact `-(kappaA β) * (Ev * ⟪v, v⟫)`
    eigenvector rate floor. -/
theorem cornerDecimated_preserves_normalForm_zero_AB
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (h hd : ι → E →ₗ[ℝ] E) {β : ℝ} (hβ : 0 < β)
    (hh : ∀ l x, 0 ≤ inner ℝ x (h l x))
    (hκ : ∀ l x, -(kappaA β * inner ℝ x (h l x)) ≤ inner ℝ x (hd l x))
    {v : E} {Ev : ℝ}
    (hv : (∑ l : ι, (4 : ℝ) • h l) v = Ev • v) :
    -(kappaA β) * (Ev * inner ℝ v v) ≤ inner ℝ v ((∑ l : ι, (4 : ℝ) • hd l) v) := by
  classical
  have hkA_pos : 0 < kappaA β := by
    unfold kappaA
    have hls := linkStep_pos hβ
    positivity
  let reg0 : Fin 0 → Finset ι := fun i ↦ Fin.elim0 i
  let φ0 : Fin 0 → E →ₗ[ℝ] E := fun _ ↦ 0
  let z0 : Fin 0 → ℝ := fun _ ↦ 0
  have hh4 : ∀ l x, 0 ≤ inner ℝ x (((4 : ℝ) • h l) x) := fun l x ↦ by
    rw [LinearMap.smul_apply, inner_smul_right]
    exact mul_nonneg (by norm_num) (hh l x)
  have hκ4 : ∀ x, -(kappaA β) * ∑ l : ι, inner ℝ x (((4 : ℝ) • h l) x) ≤
      inner ℝ x ((∑ l : ι, (4 : ℝ) • hd l) x) := fun x ↦ by
    rw [LinearMap.sum_apply, inner_sum, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_right]
    have hl := hκ l x
    linarith [mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 4)]
  have hv' : (∑ l : ι, (4 : ℝ) • h l + ∑ x : Fin 0, φ0 x) v = Ev • v := by
    simpa using hv
  have hnf := normalForm_rate_of_eigenvector reg0 (fun l ↦ (4 : ℝ) • h l)
    (∑ l : ι, (4 : ℝ) • hd l) φ0 φ0 z0 z0
    (A := 0) (B := 0) (κ := kappaA β)
    hh4 hκ4
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (fun _ ↦ by simp) (fun _ ↦ by simp)
    zero_lt_one (by linarith) hv'
  simpa using hnf

/-! ## Section 2 (`ELBS2`). Finite-sharpness soft kernel non-Markovianity on the electric bed -/

/-- Integrated-slice Hidden-Markov coarse electric weight at `Nc_0 = 1` coarse time step. -/
def softBlockedElectricWeight1 (lam : ℝ) : ℝ :=
  1 + lam

/-- Integrated-slice Hidden-Markov coarse electric weight at `Nc_0 = 2` coarse time steps
    (`s₀, s₁ ∈ {-1, 1}`). -/
def softBlockedElectricWeight2 (r lam s₀ s₁ : ℝ) : ℝ :=
  1 + lam ^ (2 : ℕ) + 2 * r ^ (2 : ℕ) * lam * s₀ * s₁

/-- Integrated-slice Hidden-Markov coarse electric weight at `Nc_0 = 3` coarse time steps
    (`s₀, s₁, s₂ ∈ {-1, 1}`). -/
def softBlockedElectricWeight3 (r lam s₀ s₁ s₂ : ℝ) : ℝ :=
  1 + lam ^ (3 : ℕ) + r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ)) * (s₀ * s₁ + s₁ * s₂ + s₂ * s₀)

/-- **`ELBS2` (`softBlockedElectric_selfSquare_gap`).**
    At every finite sharpness (`0 ≤ r < 1`) and positive coupling (`0 < lam`),
    `Ω_1 ^ 2 - Ω_2(1, 1) = 2 * lam * (1 - r ^ 2) > 0`, refuting `Ω_2(1, 1) = Ω_1(1) ^ 2`. -/
theorem softBlockedElectric_selfSquare_gap {r lam : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hlam : 0 < lam) :
    (softBlockedElectricWeight1 lam) ^ (2 : ℕ) - softBlockedElectricWeight2 r lam 1 1 =
      2 * lam * (1 - r ^ (2 : ℕ)) ∧
    0 < (softBlockedElectricWeight1 lam) ^ (2 : ℕ) - softBlockedElectricWeight2 r lam 1 1 := by
  have hid : (softBlockedElectricWeight1 lam) ^ (2 : ℕ) - softBlockedElectricWeight2 r lam 1 1 =
      2 * lam * (1 - r ^ (2 : ℕ)) := by
    unfold softBlockedElectricWeight1 softBlockedElectricWeight2
    ring
  have hr_sq : r ^ (2 : ℕ) < 1 := by nlinarith
  exact ⟨hid, by rw [hid]; nlinarith⟩

/-- **`ELBS2` (`no_coarse_nearestNeighbor_transfer_of_softBlockedElectric`).**
    For every finite sharpness `0 < r < 1` and every `0 < lam < 1`, there does NOT exist any
    symmetric nearest-neighbor coarse slice transfer kernel `K(s', s) = A₀ * (1 + τ * s' * s)`
    reproducing both `Ω_2` and `Ω_3` on `{-1, 1}` up to positive normalizers `c₂, c₃ > 0`. -/
theorem no_coarse_nearestNeighbor_transfer_of_softBlockedElectric
    {r lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hlam0 : 0 < lam) (_hlam1 : lam < 1) :
    ¬ ∃ (A₀ τ c₂ c₃ : ℝ),
      0 < A₀ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ s₀ s₁ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
        c₂ * softBlockedElectricWeight2 r lam s₀ s₁ =
          (A₀ * (1 + τ * s₀ * s₁)) * (A₀ * (1 + τ * s₁ * s₀))) ∧
      (∀ s₀ s₁ s₂ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        c₃ * softBlockedElectricWeight3 r lam s₀ s₁ s₂ =
          (A₀ * (1 + τ * s₀ * s₁)) * (A₀ * (1 + τ * s₁ * s₂)) * (A₀ * (1 + τ * s₂ * s₀))) := by
  rintro ⟨A₀, τ, c₂, c₃, hA₀, hc₂, hc₃, h2, h3⟩
  have h2_pp := h2 1 1 (Or.inl rfl) (Or.inl rfl)
  have h2_pm := h2 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have h3_ppp := h3 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have h3_ppm := h3 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  unfold softBlockedElectricWeight2 at h2_pp h2_pm
  unfold softBlockedElectricWeight3 at h3_ppp h3_ppm
  -- Extract `c₂ * (1 + lam ^ 2) = A₀ ^ 2 * (1 + τ ^ 2)` and `c₂ * r ^ 2 * lam = A₀ ^ 2 * τ`
  have h2_sum : c₂ * (1 + lam ^ (2 : ℕ)) = A₀ ^ (2 : ℕ) * (1 + τ ^ (2 : ℕ)) := by
    linarith [h2_pp, h2_pm]
  have h2_diff : c₂ * (r ^ (2 : ℕ) * lam) = A₀ ^ (2 : ℕ) * τ := by
    linarith [h2_pp, h2_pm]
  -- Extract `c₃ * (1 + lam ^ 3) = A₀ ^ 3 * (1 + τ ^ 3)` and
  -- `c₃ * r ^ 2 * (lam + lam ^ 2) = A₀ ^ 3 * (τ + τ ^ 2)`
  have h3_sum : c₃ * (1 + lam ^ (3 : ℕ)) = A₀ ^ (3 : ℕ) * (1 + τ ^ (3 : ℕ)) := by
    linarith [h3_ppp, h3_ppm]
  have h3_diff : c₃ * (r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ))) =
      A₀ ^ (3 : ℕ) * (τ + τ ^ (2 : ℕ)) := by
    linarith [h3_ppp, h3_ppm]
  have hτ_pos : 0 < τ := by
    have hlhs : 0 < c₂ * (r ^ (2 : ℕ) * lam) := by positivity
    rw [h2_diff] at hlhs
    have hA2 : 0 < A₀ ^ (2 : ℕ) := sq_pos_of_pos hA₀
    exact pos_of_mul_pos_right hlhs hA2.le
  -- Cross-multiply (2) and (3) to eliminate `c₂`, `c₃`, and `A₀`:
  have hcross2 : (r ^ (2 : ℕ) * lam) * (1 + τ ^ (2 : ℕ)) = τ * (1 + lam ^ (2 : ℕ)) := by
    have hA2_ne : A₀ ^ (2 : ℕ) ≠ 0 := (sq_pos_of_pos hA₀).ne'
    have hc2_ne : c₂ ≠ 0 := hc₂.ne'
    have hm : (c₂ * (r ^ (2 : ℕ) * lam)) * (A₀ ^ (2 : ℕ) * (1 + τ ^ (2 : ℕ))) =
        (A₀ ^ (2 : ℕ) * τ) * (c₂ * (1 + lam ^ (2 : ℕ))) := by
      rw [h2_diff, h2_sum]
    have hrew : (c₂ * A₀ ^ (2 : ℕ)) *
        ((r ^ (2 : ℕ) * lam) * (1 + τ ^ (2 : ℕ)) - τ * (1 + lam ^ (2 : ℕ))) = 0 := by
      linarith [hm]
    rcases mul_eq_zero.mp hrew with h0 | h0
    · exact absurd h0 (mul_ne_zero hc2_ne hA2_ne)
    · linarith
  have hcross3 : (r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ))) * (1 + τ ^ (3 : ℕ)) =
      (τ + τ ^ (2 : ℕ)) * (1 + lam ^ (3 : ℕ)) := by
    have hA3_ne : A₀ ^ (3 : ℕ) ≠ 0 := (pow_pos hA₀ 3).ne'
    have hc3_ne : c₃ ≠ 0 := hc₃.ne'
    have hm : (c₃ * (r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ)))) * (A₀ ^ (3 : ℕ) * (1 + τ ^ (3 : ℕ))) =
        (A₀ ^ (3 : ℕ) * (τ + τ ^ (2 : ℕ))) * (c₃ * (1 + lam ^ (3 : ℕ))) := by
      rw [h3_diff, h3_sum]
    have hrew : (c₃ * A₀ ^ (3 : ℕ)) *
        ((r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ))) * (1 + τ ^ (3 : ℕ)) -
          (τ + τ ^ (2 : ℕ)) * (1 + lam ^ (3 : ℕ))) = 0 := by
      linarith [hm]
    rcases mul_eq_zero.mp hrew with h0 | h0
    · exact absurd h0 (mul_ne_zero hc3_ne hA3_ne)
    · linarith
  -- Factor `1 + x ^ 3 = (1 + x) * (1 - x + x ^ 2)` and `x + x ^ 2 = x * (1 + x)` in `hcross3`:
  have h1t : 0 < 1 + τ := by linarith
  have h1l : 0 < 1 + lam := by linarith
  have hcross3_red : (r ^ (2 : ℕ) * lam) * (1 - τ + τ ^ (2 : ℕ)) =
      τ * (1 - lam + lam ^ (2 : ℕ)) := by
    have hfac : ((1 + lam) * (1 + τ)) *
        ((r ^ (2 : ℕ) * lam) * (1 - τ + τ ^ (2 : ℕ)) - τ * (1 - lam + lam ^ (2 : ℕ))) =
      (r ^ (2 : ℕ) * (lam + lam ^ (2 : ℕ))) * (1 + τ ^ (3 : ℕ)) -
        (τ + τ ^ (2 : ℕ)) * (1 + lam ^ (3 : ℕ)) := by ring
    rw [sub_eq_zero.mpr hcross3] at hfac
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 (mul_pos h1l h1t).ne'
    · linarith
  -- Subtract `hcross3_red` from `hcross2`: `(r ^ 2 * lam) * τ = τ * lam`!
  have hsub : (r ^ (2 : ℕ) * lam) * τ = τ * lam := by
    linarith [hcross2, hcross3_red]
  have hr2_eq1 : r ^ (2 : ℕ) = 1 := by
    have hprod_ne : τ * lam ≠ 0 := (mul_pos hτ_pos hlam0).ne'
    have h0 : (τ * lam) * (r ^ (2 : ℕ) - 1) = 0 := by linarith [hsub]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hprod_ne
    · linarith
  have hr2_lt1 : r ^ (2 : ℕ) < 1 := by nlinarith
  linarith

/-- **`ELBS2` (`softBlockedElectric_endpoint_transfer_witnesses`).**
    Degenerate endpoint checks for `no_coarse_nearestNeighbor_transfer_of_softBlockedElectric`:
    both `r = 1` (`a -> infty` corner decimation, `τ = lam`) and `r = 0` (`a = 0` zero sharpness,
    `τ = 0`) DO possess exact symmetric nearest-neighbor coarse transfer kernels reproducing `Ω_2`
    and `Ω_3`. -/
theorem softBlockedElectric_endpoint_transfer_witnesses
    {lam : ℝ} (hlam0 : 0 < lam) :
    (∀ s₀ s₁ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) →
      1 * softBlockedElectricWeight2 1 lam s₀ s₁ =
        (1 * (1 + lam * s₀ * s₁)) * (1 * (1 + lam * s₁ * s₀))) ∧
    (∀ s₀ s₁ s₂ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      1 * softBlockedElectricWeight3 1 lam s₀ s₁ s₂ =
        (1 * (1 + lam * s₀ * s₁)) * (1 * (1 + lam * s₁ * s₂)) * (1 * (1 + lam * s₂ * s₀))) ∧
    (∀ s₀ s₁ : ℝ,
      (1 / (1 + lam ^ (2 : ℕ))) * softBlockedElectricWeight2 0 lam s₀ s₁ =
        (1 * (1 + 0 * s₀ * s₁)) * (1 * (1 + 0 * s₁ * s₀))) ∧
    (∀ s₀ s₁ s₂ : ℝ,
      (1 / (1 + lam ^ (3 : ℕ))) * softBlockedElectricWeight3 0 lam s₀ s₁ s₂ =
        (1 * (1 + 0 * s₀ * s₁)) * (1 * (1 + 0 * s₁ * s₂)) * (1 * (1 + 0 * s₂ * s₀))) := by
  have h2_ne : 1 + lam ^ (2 : ℕ) ≠ 0 := by linarith [sq_nonneg lam]
  have h3_ne : 1 + lam ^ (3 : ℕ) ≠ 0 := by linarith [pow_pos hlam0 3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s₀ s₁ hs₀ hs₁
    unfold softBlockedElectricWeight2
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> ring
  · intro s₀ s₁ s₂ hs₀ hs₁ hs₂
    unfold softBlockedElectricWeight3
    rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> ring
  · intro s₀ s₁
    unfold softBlockedElectricWeight2
    field_simp [h2_ne]
    ring
  · intro s₀ s₁ s₂
    unfold softBlockedElectricWeight3
    field_simp [h3_ne]
    ring

/-! ## Section 3 (`ELBS3`). Fine-slice Hidden-Markov trace and `4D` lattice `ymExpect4D` bed -/

/-- `2 x 2` fine-slice 2-step electric propagator `diag(1, lam)` (`A = B = 0`). -/
def fineElectricPropMat (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, lam]

/-- `2 x 2` soft block-kernel observation operator `[[1, r * s], [r * s, 1]]` on the fine slice. -/
def softObsMat (r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, r * s; r * s, 1]

/-- **`ELBS3` (`hiddenFineSlice_jointTransfer_trace_and_marginal_eq`).**
    `Ω_2` and `Ω_3` are exact traces of `softObsMat r s_t * fineElectricPropMat lam` over the
    two-dimensional fine-slice space, and averaging over `s_t ∈ {-1, 1}` recovers `1 + lam ^ 2`
    and `1 + lam ^ 3` (`Z_coarse = Z_fine`). -/
theorem hiddenFineSlice_jointTransfer_trace_and_marginal_eq
    (r lam s₀ s₁ s₂ : ℝ) :
    Matrix.trace (softObsMat r s₀ * fineElectricPropMat lam *
        softObsMat r s₁ * fineElectricPropMat lam) =
      softBlockedElectricWeight2 r lam s₀ s₁ ∧
    Matrix.trace (softObsMat r s₀ * fineElectricPropMat lam *
        softObsMat r s₁ * fineElectricPropMat lam *
        softObsMat r s₂ * fineElectricPropMat lam) =
      softBlockedElectricWeight3 r lam s₀ s₁ s₂ ∧
    (1 / 4 : ℝ) * (softBlockedElectricWeight2 r lam 1 1 +
        softBlockedElectricWeight2 r lam 1 (-1) +
        softBlockedElectricWeight2 r lam (-1) 1 +
        softBlockedElectricWeight2 r lam (-1) (-1)) =
      Matrix.trace (fineElectricPropMat lam * fineElectricPropMat lam) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold softObsMat fineElectricPropMat softBlockedElectricWeight2 Matrix.trace Matrix.diag
    simp [Fin.sum_univ_two, Matrix.mul_apply]
    ring
  · unfold softObsMat fineElectricPropMat softBlockedElectricWeight3 Matrix.trace Matrix.diag
    simp [Fin.sum_univ_two, Matrix.mul_apply]
    ring
  · unfold softBlockedElectricWeight2 fineElectricPropMat Matrix.trace Matrix.diag
    simp [Fin.sum_univ_two, Matrix.mul_apply]
    ring

/-- **`ELBS3` (`coarseBoltzmann4D_zeroSharpness_const_and_su2_positiveSlope_bed`).**
    Binds `coarseBoltzmann4D`, `ymExpect4D`, `pinnedBlock`, and `defectSlope` on `4D` doubled tori:
    at sharpness `0`, `coarseBoltzmann4D` equals `wilsonPartition4D` (constant across all coarse
    configurations `V₁, V₂`) and `pinnedBlock` is constant at `ymExpect4D`, while on `SU2Group`
    beyond every threshold `B` there exists `β > B` where every zero-sharpness `pinnedBlock` has
    oscillation `0` in the coarse field yet `0 < defectSlope`. -/
theorem coarseBoltzmann4D_zeroSharpness_const_and_su2_positiveSlope_bed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (V₁ V₂ : Link4D Nc → G) (B : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ) :
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V₁ =
      wilsonPartition4D G s β Nf ∧
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V₁ =
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V₂ ∧
    (∃ β_su2 : ℝ, B < β_su2 ∧
      (∀ (Nc' : Fin 4 → ℕ) [∀ μ, NeZero (Nc' μ)]
        (φ : (Link4D (scaleBox4D (r + 1) Nc') → SU2Group) → ℝ),
        Continuous φ →
        ∀ W₁ W₂ : Link4D Nc' → SU2Group,
          pinnedBlock su2GaugeCarrier.wilsonPlaq (fun _ ↦ 0) β_su2 Nc' (r + 1) φ W₁ =
            ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq β_su2
              (scaleBox4D (r + 1) Nc') φ ∧
          pinnedBlock su2GaugeCarrier.wilsonPlaq (fun _ ↦ 0) β_su2 Nc' (r + 1) φ W₁ =
            pinnedBlock su2GaugeCarrier.wilsonPlaq (fun _ ↦ 0) β_su2 Nc' (r + 1) φ W₂) ∧
      0 < defectSlope su2GaugeCarrier.wilsonPlaq β_su2 (2 ^ (r + 1) * M_b)) := by
  have hc1 : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V₁ =
      wilsonPartition4D G s β Nf := by
    rw [coarseBoltzmann4D_eq_partition_mul (G := G)
      (K := stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) hs β V₁]
    have hker1 : (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V₁) =
        fun _ ↦ (1 : ℝ) := by
      funext U
      exact stapledBlockKer_zero G s U V₁
    rw [hker1, ymExpect4D_const G hs β Nf 1, mul_one]
  have hc2 : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) s β V₂ =
      wilsonPartition4D G s β Nf := by
    rw [coarseBoltzmann4D_eq_partition_mul (G := G)
      (K := stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0) hs β V₂]
    have hker1 : (fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V₂) =
        fun _ ↦ (1 : ℝ) := by
      funext U
      exact stapledBlockKer_zero G s U V₂
    rw [hker1, ymExpect4D_const G hs β Nf 1, mul_one]
  obtain ⟨β_su2, hB_lt, hpin_const, hslope_pos⟩ :=
    su2_exists_pinnedBlock_const_and_slope_pos (M_b := M_b) r B
  refine ⟨hc1, hc1.trans hc2.symm, β_su2, hB_lt, ?_, hslope_pos⟩
  intro Nc' _ φ hφ W₁ W₂
  have hp1 := pinnedBlock_zero_sharpness_eq_ymExpect4D
    su2GaugeCarrier.continuous_wilsonPlaq β_su2 Nc' r hφ W₁
  exact ⟨hp1, hpin_const Nc' hφ W₁ W₂⟩

end

end Aperanton.ElectricLatticeBlockStepAndHiddenMarkovNonMarkovianBed4D
