/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D
/-!
# A rough plaquette is rare over every coarse field of a step with random frames

Namespace `Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D`.

## What it binds

`su2_rough_chance_le` (the module `ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D`): a rough
plaquette of SU(2) is rare at every outside of a fixed ball, under Wilson's weight times any
positive continuous factor that moves by at most `exp b` over the ball; `lineHol`, `along` (the
module `TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D`): the
product of the field along a straight line; `stepSetCondExpectW`: the mean over a set of links with
all other links held; `probHaar`, `linkHaar4D`, `gaugeTransform4D`, `charPlaq`, `wilsonBoltzmann4D`.

## What it proves

1. `frameKer`, `frameDensity`: THE KERNEL OF ONE BLOCK STEP OF ANY SIDE `L` WITH FRAMES DRAWN AT
   RANDOM, for every compact group and every continuous `s`. Every coarse site `y` carries one
   element `r (y, z)` of the group at every fine site `z`. The frames are drawn with the density
   `exp (-m E)`, `E` the sum of the defects `s 1 - s` of the fine links of the sets `B y`, each read
   in the frames of `y` at its two ends. Then every coarse link is drawn with the density
   `exp (a P)`, `P` the weighted mean of `s` of the straight lines of `L` fine links, read in the
   frames of the two ends, against the link. Each density is divided by its own integral.
2. `frameKer_pos`, `continuous_frameKer`, `integral_frameKer`, `frameKer_gauge`: the kernel is
   positive and continuous, its integral over the coarse fields is one over EVERY fine field, and it
   stays the same under a change of gauge of the fine field and under one of the coarse field, each
   by its own elements, for every class function `s`.
3. `frameDensity_le_exp_mul`, `frameKer_le_exp_mul`: THE STEP HARDLY SEES A SMALL SET. If two fine
   fields agree off a set `D` of links, `|s| ≤ c`, every link lies in at most `K` of the sets `B y`,
   and the weights of the lines from one start add up to at most `W`, then the kernels differ by at
   most the factor `exp (4 c (m K + a W L) |D|)`, at EVERY coarse field, and so do the joint
   densities at EVERY frames.
4. `cubeLinks`, `blockWeight`, `card_cubeLinks_le`, `sum_blockWeight`: the cubes of side `3 L` about
   the coarse sites hold every link at most 81 times, and the blocks of side `L` with equal weights
   have `W = 1 / L ^ 4`.
5. `su2_rough_chance_over_every_coarse_field`, `su2_rough_chance_over_every_frame`: A ROUGH
   PLAQUETTE OF SU(2) IS RARE OVER EVERY COARSE FIELD AND AT EVERY OUTSIDE. For every `δ > 0` there
   are `R` and `C`, functions of `δ` alone, such that on every torus with sides above `2 R`, for
   every plaquette, every set of free links that holds the ball of radius `R` round it, EVERY COARSE
   FIELD, every value of the frames, EVERY VALUE of the held links and all `β, m, a ≥ 0`: the event
   `2 - Re tr U_p ≥ δ` has a chance of at most `C exp (C (K m + a / L ^ 3) - β δ / 4)` under
   Wilson's weight at `β` times the kernel.

## The proof

A change of the field on `D` moves the energy of the frames by at most `2 c K |D|`. A straight line
from `z` meets `D` in some number of links; summed over the starts with their weights this number is
at most `W L |D|`, because the shift of a line by one place is a bijection of the torus. So the
exponents of the two densities and the logarithms of their integrals each move by the numbers above.
The product with Wilson's weight is then a weight with a factor of the kind that
`su2_rough_chance_le` allows, with `b` the number above for the links of the ball.

## The row

Root 2860 gives the healing of a block step at every outside for a coarse field near the unit, and
`su2_rough_chance_le` the chance for Wilson's law with no coarse field. Here a coarse field of any
values stands above, a rough one also, and one place alone pays for what the step sees of its ball.

## The constants at the values the hypotheses force

`R` and `C₀` are the numbers of `su2_rough_chance_le` at `δ`, and `C = C₀ + 32 (2 R) ^ 4`. The bound
says something once `C (K m + a / L ^ 3)` is below `β δ / 4`. WITH THE CHOICE OF THE STEP: `a = β`
and `L ^ 3 ≥ 16 C / δ` make the second summand at most `β δ / 16`; `m ≤ β δ / (16 K C)` does it for
the first. So `L` and `m / β` are fixed by `δ` before `β`, the torus, the coarse field and the
outside.

## The controls

`a = m = 0`: the kernel is one and the statement is the one of `su2_rough_chance_le`. `L = 1` with
`a = β` and a rough coarse field: the sum `C (K m + a / L ^ 3)` is above `β δ / 4` and the bound is
above one, as it must be, since such a coarse field forces rough plaquettes. The forged claim leaves
out the bound on the weights of the starts: at `L = 1` a large weight binds the plaquettes of the
fine field to those of a rough coarse field.

## The field it works towards

The statement on rough places of the step of side `L` (section 11.12 of the page
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`),
which takes the place of the statement on groups of block steps in the class of the weights of the
levels, for the orders of the annulus means (root 2371) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`integrable_cont`; `integral_le_exp_mul`; `integral_pos_cont`; `continuous_integral_cont`;
`div_le_exp_mul_div`; `frameEnergy`; `framedLine`; `linePull`; `meets`; `meets_nonneg`;
`axisHol_congr`; `frameEnergy_sub_le`; `framedLine_sub_le`; `linePull_le`; `sum_meets`;
`sum_weight_meets_le`; `frameEnergy_gauge`; `framedLine_gauge`; `linePull_gauge`;
`continuous_axisHol`; `continuous_frameExp`; `continuous_linkExp`; `continuous_linkExp_right`;
`continuous_frameExp_right`; `linkLaw`; `linkNorm_pos`; `linkLaw_pos`; `integral_linkLaw`;
`linkLaw_le`; `prod_linkLaw_le`; `linkLaw_gauge`; `frameHaar`; `frameKer`; `frameDensity`;
`measurePreserving_reframe`; `integral_reframe`; `frameNorm_pos`; `continuous_frameWeight`;
`continuous_frameWeight_right`; `frameWeight_pos`; `frameKer_pos`; `continuous_frameKer`;
`integral_frameKer`; `frameKer_gauge`; `integral_frameDensity`; `frameDensity_pos`;
`continuous_frameDensity`; `frameDensity_le_exp_mul`; `frameKer_le_exp_mul`; `coarseOf`;
`NearBlock`; `cubeLinks`; `blockWeight`; `blockWeight_nonneg`; `sum_blockWeight`;
`card_cubeLinks_le`; `su2_rough_chance_of_factor`; `abs_su2_le`;
`su2_rough_chance_over_every_coarse_field`; `su2_rough_chance_over_every_frame`.

## The domain of the statements

Items 1 to 3: every compact group with a countable base, every continuous real `s`, every pair of
tori of four dimensions, every family of sets `B` and of weights. Item 5: SU(2) with Wilson's weight
in its fundamental representation, every torus with sides above `2 R`, every `β, m, a ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UnboundedCold Aperanton.GradedBridgeReduction4D
open Aperanton.SwapDefectEnlargement
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.LevelsHalveAboveAColdCouplingAndOneSideWindow4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltRungLadderCrossoverAndWeakStep4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_injective)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ, lineHol_gauge → axisHol_gauge
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D (BallLink card_ballLink_le)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (su2_rough_chance_le)

/-! ## Section 1. Integrals of continuous functions over a compact space -/

section Tools

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem integrable_cont [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_le_exp_mul [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f₁ f₂ : Y → ℝ} (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) {b : ℝ} (h : ∀ y, f₁ y ≤ Real.exp b * f₂ y) :
    ∫ y, f₁ y ∂ν ≤ Real.exp b * ∫ y, f₂ y ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_cont h₁) (integrable_cont (continuous_const.mul h₂)) h

theorem integral_pos_cont [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] [NeZero ν] {f : Y → ℝ} (hf : Continuous f)
    (h : ∀ y, 0 < f y) : 0 < ∫ y, f y ∂ν := by
  have h1 : (fun y ↦ Real.exp (Real.log (f y))) = f := funext fun y ↦ Real.exp_log (h y)
  have h2 : Integrable (fun y ↦ Real.exp (Real.log (f y))) ν := by
    rw [h1]
    exact integrable_cont hf
  have h3 : 0 < ∫ y, Real.exp (Real.log (f y)) ∂ν := integral_exp_pos h2
  rwa [h1] at h3

theorem continuous_integral_cont [FirstCountableTopology X] [LocallyCompactSpace X]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {f : X → Y → ℝ} (hf : Continuous fun q : X × Y ↦ f q.1 q.2) :
    Continuous fun x ↦ ∫ y, f x y ∂ν := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := ν) (f := f) hf isCompact_univ

/-- Two quotients whose numerators and denominators are within factors `exp τ₁` and `exp τ₂` of
    each other are within the factor `exp (τ₁ + τ₂)`. -/
theorem div_le_exp_mul_div {A₁ A₂ Z₁ Z₂ τ₁ τ₂ : ℝ} (hA₂ : 0 ≤ A₂) (hZ₁ : 0 < Z₁)
    (hZ₂ : 0 < Z₂) (h1 : A₁ ≤ Real.exp τ₁ * A₂) (h2 : Z₂ ≤ Real.exp τ₂ * Z₁) :
    A₁ / Z₁ ≤ Real.exp (τ₁ + τ₂) * (A₂ / Z₂) := by
  rw [div_le_iff₀ hZ₁, Real.exp_add]
  calc A₁ ≤ Real.exp τ₁ * A₂ := h1
    _ = Real.exp τ₁ * (A₂ / Z₂) * Z₂ := by rw [mul_assoc, div_mul_cancel₀ _ hZ₂.ne']
    _ ≤ Real.exp τ₁ * (A₂ / Z₂) * (Real.exp τ₂ * Z₁) :=
        mul_le_mul_of_nonneg_left h2
          (mul_nonneg (Real.exp_pos _).le (div_nonneg hA₂ hZ₂.le))
    _ = Real.exp τ₁ * Real.exp τ₂ * (A₂ / Z₂) * Z₁ := by ring

end Tools

/-! ## Section 2. The energy of the frames and the lines read in them -/

section Frames

variable {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}

/-- **(1) `frameEnergy`.** THE ENERGY OF THE FRAMES OVER A FINE FIELD. The frames `r` give every
    coarse site `y` one element of the group at every fine site. The energy adds up, over the
    coarse sites `y` and the fine links `e` of the set `B y`, the defect `s 1 - s (r⁻¹ U_e r')` of
    the link read in the frames of `y` at its two ends. -/
def frameEnergy [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf))
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) : ℝ :=
  ∑ y, ∑ e ∈ B y, (s 1 - s ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)))

/-- **(1) `framedLine`.** The straight line of `L` fine links from `z` along the axis of the coarse
    link `ℓ`, read in the frames of the two ends of `ℓ`. -/
def framedLine (L : ℕ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc)
    (z : Site4D Nf) : G :=
  (r (ℓ.1, z))⁻¹ * axisHol U z ℓ.2 L * r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)

/-- **(1) `linePull`.** The mean, with the weights `w ℓ z` of the starts `z`, of `s` of the framed
    lines against the element `v` of the coarse link `ℓ`. -/
def linePull [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v : G) : ℝ :=
  ∑ z, w ℓ z * s (framedLine L U r ℓ z * v⁻¹)

/-- **(1) `meets`.** The number of the `L` links of the line from `z` along the axis `ν` that lie in
    the set `D`. -/
def meets (D : Finset (Link4D Nf)) (L : ℕ) (ν : Fin 4) (z : Site4D Nf) : ℝ :=
  ∑ i ∈ Finset.range L, if (along z ν i, ν) ∈ D then 1 else 0

theorem meets_nonneg (D : Finset (Link4D Nf)) (L : ℕ) (ν : Fin 4) (z : Site4D Nf) :
    0 ≤ meets D L ν z := by
  unfold meets
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

theorem axisHol_congr {U₁ U₂ : Link4D Nf → G} {z : Site4D Nf} {ν : Fin 4} {L : ℕ}
    (h : ∀ i ∈ Finset.range L, U₁ (along z ν i, ν) = U₂ (along z ν i, ν)) :
    axisHol U₁ z ν L = axisHol U₂ z ν L := by
  unfold axisHol
  congr 1
  exact List.map_congr_left fun i hi ↦ h i (Finset.mem_range.mpr (List.mem_range.mp hi))

/-- A change of the fine field on the set `D` moves the energy of the frames by at most
    `2 c K |D|`, when `|s| ≤ c` and every fine link lies in at most `K` of the sets `B y`. -/
theorem frameEnergy_sub_le [∀ μ, NeZero (Nc μ)] {s : G → ℝ} {c : ℝ} (hc : ∀ g, |s g| ≤ c)
    {B : Site4D Nc → Finset (Link4D Nf)} {K : ℕ}
    (hK : ∀ e, (Finset.univ.filter fun y ↦ e ∈ B y).card ≤ K) {D : Finset (Link4D Nf)}
    {U₁ U₂ : Link4D Nf → G} (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (r : Site4D Nc × Site4D Nf → G) :
    frameEnergy s B U₁ r - frameEnergy s B U₂ r ≤ 2 * c * K * D.card := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  have h1 : ∀ y, ∀ e ∈ B y,
      (s 1 - s ((r (y, e.1))⁻¹ * U₁ e * r (y, shiftSite4D e.1 e.2))) -
        (s 1 - s ((r (y, e.1))⁻¹ * U₂ e * r (y, shiftSite4D e.1 e.2))) ≤
        if e ∈ D then 2 * c else 0 := by
    intro y e _
    by_cases he : e ∈ D
    · simp only [he, ↓reduceIte]
      have h3 := abs_le.mp (hc ((r (y, e.1))⁻¹ * U₁ e * r (y, shiftSite4D e.1 e.2)))
      have h4 := abs_le.mp (hc ((r (y, e.1))⁻¹ * U₂ e * r (y, shiftSite4D e.1 e.2)))
      linarith [h3.1, h4.2]
    · simp only [he, ↓reduceIte, hD e he, sub_self, le_refl]
  have h2 : ∀ e : Link4D Nf, ∑ y, (if e ∈ B y then 2 * c else 0) ≤ K * (2 * c) := by
    intro e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK e)) (by positivity)
  calc frameEnergy s B U₁ r - frameEnergy s B U₂ r
      = ∑ y, ∑ e ∈ B y, ((s 1 - s ((r (y, e.1))⁻¹ * U₁ e * r (y, shiftSite4D e.1 e.2))) -
          (s 1 - s ((r (y, e.1))⁻¹ * U₂ e * r (y, shiftSite4D e.1 e.2)))) := by
        unfold frameEnergy
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ y, ∑ e ∈ B y, (if e ∈ D then 2 * c else 0) :=
        Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum (h1 y)
    _ = ∑ y, ∑ e ∈ D, (if e ∈ B y then 2 * c else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]
    _ = ∑ e ∈ D, ∑ y, (if e ∈ B y then 2 * c else 0) := Finset.sum_comm
    _ ≤ ∑ _e ∈ D, (K : ℝ) * (2 * c) := Finset.sum_le_sum fun e _ ↦ h2 e
    _ = 2 * c * K * D.card := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- A change of the fine field on the set `D` moves `s` of one framed line by at most `2 c` times
    the number of its links in `D`. -/
theorem framedLine_sub_le {s : G → ℝ} {c : ℝ} (hc : ∀ g, |s g| ≤ c) {D : Finset (Link4D Nf)}
    {U₁ U₂ : Link4D Nf → G} (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ)
    (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (z : Site4D Nf) (v : G) :
    s (framedLine L U₁ r ℓ z * v⁻¹) - s (framedLine L U₂ r ℓ z * v⁻¹) ≤
      2 * c * meets D L ℓ.2 z := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  by_cases h : ∃ i ∈ Finset.range L, (along z ℓ.2 i, ℓ.2) ∈ D
  · obtain ⟨i, hi, hiD⟩ := h
    have h0 : ∀ j ∈ Finset.range L,
        (0 : ℝ) ≤ if (along z ℓ.2 j, ℓ.2) ∈ D then 1 else 0 := by
      intro j _
      split_ifs <;> norm_num
    have h1 : (1 : ℝ) ≤ meets D L ℓ.2 z := by
      have h2 := Finset.single_le_sum h0 hi
      simp only [hiD, ↓reduceIte] at h2
      exact h2
    have h3 := abs_le.mp (hc (framedLine L U₁ r ℓ z * v⁻¹))
    have h4 := abs_le.mp (hc (framedLine L U₂ r ℓ z * v⁻¹))
    have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hc0)
    linarith [h3.2, h4.1, h5]
  · have h1 : axisHol U₁ z ℓ.2 L = axisHol U₂ z ℓ.2 L :=
      axisHol_congr fun i hi ↦ hD _ fun hiD ↦ h ⟨i, hi, hiD⟩
    have h2 : framedLine L U₁ r ℓ z = framedLine L U₂ r ℓ z := by
      unfold framedLine
      rw [h1]
    rw [h2, sub_self]
    exact mul_nonneg (mul_nonneg zero_le_two hc0) (meets_nonneg D L ℓ.2 z)

theorem linePull_le [∀ μ, NeZero (Nf μ)] {s : G → ℝ} {c : ℝ} (hc : ∀ g, |s g| ≤ c)
    {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) {D : Finset (Link4D Nf)}
    {U₁ U₂ : Link4D Nf → G} (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ)
    (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    linePull s L w U₁ r ℓ v ≤
      linePull s L w U₂ r ℓ v + 2 * c * ∑ z, w ℓ z * meets D L ℓ.2 z := by
  unfold linePull
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (framedLine_sub_le hc hD L r ℓ z v) (hw ℓ z)
  linarith [h]

/-- Over all starts and axes the lines of length `L` meet the set `D` exactly `L |D|` times. -/
theorem sum_meets [∀ μ, NeZero (Nf μ)] (D : Finset (Link4D Nf)) (L : ℕ) :
    ∑ e : Link4D Nf, meets D L e.2 e.1 = L * D.card := by
  unfold meets
  rw [Finset.sum_comm]
  have h : ∀ i ∈ Finset.range L,
      ∑ e : Link4D Nf, (if (along e.1 e.2 i, e.2) ∈ D then (1 : ℝ) else 0) = D.card := by
    intro i _
    have hinj : Function.Injective fun e : Link4D Nf ↦ ((along e.1 e.2 i, e.2) : Link4D Nf) := by
      rintro ⟨x, μ⟩ ⟨y, ν⟩ h
      have h1 : along x μ i = along y ν i := congrArg Prod.fst h
      have h2 : μ = ν := congrArg Prod.snd h
      subst h2
      rw [along_injective μ i h1]
    have h2 : ∑ e : Link4D Nf, (if (along e.1 e.2 i, e.2) ∈ D then (1 : ℝ) else 0) =
        ∑ e : Link4D Nf, if e ∈ D then (1 : ℝ) else 0 :=
      (Finite.injective_iff_bijective.mp hinj).sum_comp
        fun e : Link4D Nf ↦ if e ∈ D then (1 : ℝ) else 0
    rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- When the weights of the starts over all coarse links of one axis add up to at most `W`, the
    lines through the set `D` carry the weight `W L |D|` at most. -/
theorem sum_weight_meets_le [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {w : Link4D Nc → Site4D Nf → ℝ} {W : ℝ} (hW : ∀ ν z, ∑ y, w (y, ν) z ≤ W)
    (D : Finset (Link4D Nf)) (L : ℕ) :
    ∑ ℓ : Link4D Nc, ∑ z, w ℓ z * meets D L ℓ.2 z ≤ W * (L * D.card) := by
  calc ∑ ℓ : Link4D Nc, ∑ z, w ℓ z * meets D L ℓ.2 z
      = ∑ ν, ∑ z, (∑ y, w (y, ν) z) * meets D L ν z := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ ν, ∑ z, W * meets D L ν z :=
        Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_right (hW ν z) (meets_nonneg D L ν z)
    _ = W * ∑ e : Link4D Nf, meets D L e.2 e.1 := by
        rw [Fintype.sum_prod_type_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ (Finset.mul_sum _ _ _).symm
    _ = W * (L * D.card) := by rw [sum_meets]

/-- The energy of the frames is the same after a change of gauge of the fine field `g` and of the
    coarse sites `k`, when the frames follow. -/
theorem frameEnergy_gauge [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : ∀ g u, s (g * u * g⁻¹) = s u)
    (B : Site4D Nc → Finset (Link4D Nf)) (g : Site4D Nf → G) (k : Site4D Nc → G)
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) :
    frameEnergy s B (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) =
      frameEnergy s B U r := by
  unfold frameEnergy
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have h : (g e.1 * r (y, e.1) * (k y)⁻¹)⁻¹ * (g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹) *
      (g (shiftSite4D e.1 e.2) * r (y, shiftSite4D e.1 e.2) * (k y)⁻¹) =
      k y * ((r (y, e.1))⁻¹ * U e * r (y, shiftSite4D e.1 e.2)) * (k y)⁻¹ := by group
  change s 1 - s ((g e.1 * r (y, e.1) * (k y)⁻¹)⁻¹ *
    (g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹) *
      (g (shiftSite4D e.1 e.2) * r (y, shiftSite4D e.1 e.2) * (k y)⁻¹)) = _
  rw [h, hs]

theorem framedLine_gauge (L : ℕ) (g : Site4D Nf → G) (k : Site4D Nc → G) (U : Link4D Nf → G)
    (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (z : Site4D Nf) :
    framedLine L (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ z =
      k ℓ.1 * framedLine L U r ℓ z * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹ := by
  unfold framedLine
  rw [axisHol_gauge]
  change (g z * r (ℓ.1, z) * (k ℓ.1)⁻¹)⁻¹ *
    (g z * axisHol U z ℓ.2 L * (g (along z ℓ.2 L))⁻¹) *
      (g (along z ℓ.2 L) * r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L) *
        (k (shiftSite4D ℓ.1 ℓ.2))⁻¹) = _
  group

theorem linePull_gauge [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : ∀ g u, s (g * u * g⁻¹) = s u)
    (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (g : Site4D Nf → G) (k : Site4D Nc → G)
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    linePull s L w (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ
      (k ℓ.1 * v * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹) = linePull s L w U r ℓ v := by
  unfold linePull
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h : k ℓ.1 * framedLine L U r ℓ z * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹ *
      (k ℓ.1 * v * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹)⁻¹ =
      k ℓ.1 * (framedLine L U r ℓ z * v⁻¹) * (k ℓ.1)⁻¹ := by group
  rw [framedLine_gauge, h, hs]

end Frames

/-! ## Section 3. Continuity in the fine field, the frames and the coarse link -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ}

theorem continuous_axisHol (z : Site4D Nf) (ν : Fin 4) (n : ℕ) :
    Continuous fun U : Link4D Nf → G ↦ axisHol U z ν n := by
  induction n with
  | zero =>
    simp only [axisHol_zero]
    exact continuous_const
  | succ n ih =>
    simp only [axisHol_succ]
    exact ih.mul (continuous_apply _)

theorem continuous_frameExp [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (B : Site4D Nc → Finset (Link4D Nf)) (m : ℝ) :
    Continuous fun q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B q.1 q.2)) := by
  have h1 : ∀ x, Continuous fun q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) ↦ q.2 x :=
    fun x ↦ (continuous_apply x).comp continuous_snd
  have h2 : ∀ e, Continuous fun q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) ↦ q.1 e :=
    fun e ↦ (continuous_apply e).comp continuous_fst
  have h3 : Continuous fun q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) ↦
      frameEnergy s B q.1 q.2 := by
    unfold frameEnergy
    exact continuous_finsetSum _ fun y _ ↦ continuous_finsetSum _ fun e _ ↦
      continuous_const.sub (hs.comp (((h1 _).inv.mul (h2 e)).mul (h1 _)))
  exact Real.continuous_exp.comp (continuous_const.mul h3).neg

theorem continuous_linkExp [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (ℓ : Link4D Nc) :
    Continuous fun q : ((Link4D Nf → G) × (Site4D Nc × Site4D Nf → G)) × G ↦
      Real.exp (a * linePull s L w q.1.1 q.1.2 ℓ q.2) := by
  have h1 : ∀ x, Continuous fun q : ((Link4D Nf → G) × (Site4D Nc × Site4D Nf → G)) × G ↦
      q.1.2 x := fun x ↦ (continuous_apply x).comp (continuous_snd.comp continuous_fst)
  have h2 : ∀ z, Continuous fun q : ((Link4D Nf → G) × (Site4D Nc × Site4D Nf → G)) × G ↦
      axisHol q.1.1 z ℓ.2 L := fun z ↦
    (continuous_axisHol z ℓ.2 L).comp (continuous_fst.comp continuous_fst)
  have h3 : Continuous fun q : ((Link4D Nf → G) × (Site4D Nc × Site4D Nf → G)) × G ↦
      linePull s L w q.1.1 q.1.2 ℓ q.2 := by
    unfold linePull framedLine
    exact continuous_finsetSum _ fun z _ ↦ continuous_const.mul
      (hs.comp ((((h1 _).inv.mul (h2 z)).mul (h1 _)).mul continuous_snd.inv))
  exact Real.continuous_exp.comp (continuous_const.mul h3)

theorem continuous_linkExp_right [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G)
    (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) :
    Continuous fun v : G ↦ Real.exp (a * linePull s L w U r ℓ v) := by
  have h : Continuous fun v : G ↦ ((U, r), v) := continuous_const.prodMk continuous_id
  have h2 := (continuous_linkExp hs a L w ℓ).comp h
  exact h2

theorem continuous_frameExp_right [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (B : Site4D Nc → Finset (Link4D Nf)) (m : ℝ) (U : Link4D Nf → G) :
    Continuous fun r : Site4D Nc × Site4D Nf → G ↦ Real.exp (-(m * frameEnergy s B U r)) := by
  have h : Continuous fun r : Site4D Nc × Site4D Nf → G ↦ (U, r) :=
    continuous_const.prodMk continuous_id
  have h2 := (continuous_frameExp hs B m).comp h
  exact h2

end Continuity

/-! ## Section 4. The law of one coarse link given the fine field and the frames -/

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ}

/-- **(1) `linkLaw`.** THE DENSITY OF ONE COARSE LINK round the mean of the framed lines, divided by
    its own integral over the group. -/
def linkLaw [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v : G) : ℝ :=
  Real.exp (a * linePull s L w U r ℓ v) /
    ∫ u, Real.exp (a * linePull s L w U r ℓ u) ∂probHaar G

theorem linkNorm_pos [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (ℓ : Link4D Nc) : 0 < ∫ u, Real.exp (a * linePull s L w U r ℓ u) ∂probHaar G :=
  integral_exp_pos (integrable_cont (continuous_linkExp_right hs a L w U r ℓ))

theorem linkLaw_pos [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (ℓ : Link4D Nc) (v : G) : 0 < linkLaw s a L w U r ℓ v :=
  div_pos (Real.exp_pos _) (linkNorm_pos hs a L w U r ℓ)

theorem integral_linkLaw [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (ℓ : Link4D Nc) : ∫ v, linkLaw s a L w U r ℓ v ∂probHaar G = 1 := by
  unfold linkLaw
  rw [integral_div, div_self (linkNorm_pos hs a L w U r ℓ).ne']

theorem linkLaw_le [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) {c : ℝ}
    (hc : ∀ g, |s g| ≤ c) {a : ℝ} (ha : 0 ≤ a) {w : Link4D Nc → Site4D Nf → ℝ}
    (hw : ∀ ℓ z, 0 ≤ w ℓ z) {D : Finset (Link4D Nf)} {U₁ U₂ : Link4D Nf → G}
    (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc)
    (v : G) :
    linkLaw s a L w U₁ r ℓ v ≤
      Real.exp (4 * a * c * ∑ z, w ℓ z * meets D L ℓ.2 z) * linkLaw s a L w U₂ r ℓ v := by
  have h1 : ∀ U U' : Link4D Nf → G, (∀ e, e ∉ D → U e = U' e) → ∀ u,
      Real.exp (a * linePull s L w U r ℓ u) ≤
        Real.exp (2 * a * c * ∑ z, w ℓ z * meets D L ℓ.2 z) *
          Real.exp (a * linePull s L w U' r ℓ u) := by
    intro U U' hU u
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (linePull_le hc hw hU L r ℓ u) ha
    linarith [h]
  have h2 : 4 * a * c * ∑ z, w ℓ z * meets D L ℓ.2 z =
      2 * a * c * (∑ z, w ℓ z * meets D L ℓ.2 z) +
        2 * a * c * ∑ z, w ℓ z * meets D L ℓ.2 z := by ring
  rw [h2]
  exact div_le_exp_mul_div (Real.exp_pos _).le (linkNorm_pos hs a L w U₁ r ℓ)
    (linkNorm_pos hs a L w U₂ r ℓ) (h1 U₁ U₂ hD v)
    (integral_le_exp_mul (continuous_linkExp_right hs a L w U₂ r ℓ)
      (continuous_linkExp_right hs a L w U₁ r ℓ) (h1 U₂ U₁ fun e he ↦ (hD e he).symm))

theorem prod_linkLaw_le [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) {c : ℝ} (hc : ∀ g, |s g| ≤ c) {a : ℝ} (ha : 0 ≤ a)
    {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) {W : ℝ}
    (hW : ∀ ν z, ∑ y, w (y, ν) z ≤ W) {D : Finset (Link4D Nf)} {U₁ U₂ : Link4D Nf → G}
    (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ) (r : Site4D Nc × Site4D Nf → G)
    (V : Link4D Nc → G) :
    ∏ ℓ, linkLaw s a L w U₁ r ℓ (V ℓ) ≤
      Real.exp (4 * a * c * (W * (L * D.card))) * ∏ ℓ, linkLaw s a L w U₂ r ℓ (V ℓ) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  calc ∏ ℓ, linkLaw s a L w U₁ r ℓ (V ℓ)
      ≤ ∏ ℓ, (Real.exp (4 * a * c * ∑ z, w ℓ z * meets D L ℓ.2 z) *
          linkLaw s a L w U₂ r ℓ (V ℓ)) :=
        Finset.prod_le_prod₀ (fun ℓ _ ↦ (linkLaw_pos hs a L w U₁ r ℓ (V ℓ)).le)
          fun ℓ _ ↦ linkLaw_le hs hc ha hw hD L r ℓ (V ℓ)
    _ = Real.exp (4 * a * c * ∑ ℓ : Link4D Nc, ∑ z, w ℓ z * meets D L ℓ.2 z) *
          ∏ ℓ, linkLaw s a L w U₂ r ℓ (V ℓ) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (4 * a * c * (W * (L * D.card))) * ∏ ℓ, linkLaw s a L w U₂ r ℓ (V ℓ) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (Finset.prod_nonneg fun ℓ _ ↦ (linkLaw_pos hs a L w U₂ r ℓ (V ℓ)).le)
        exact mul_le_mul_of_nonneg_left (sum_weight_meets_le hW D L) (by positivity)

theorem linkLaw_gauge [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : ∀ g u, s (g * u * g⁻¹) = s u)
    (a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (g : Site4D Nf → G) (k : Site4D Nc → G)
    (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    linkLaw s a L w (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ
      (k ℓ.1 * v * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹) = linkLaw s a L w U r ℓ v := by
  have h1 := integral_mul_left_eq_self (μ := probHaar G) (fun u ↦ Real.exp (a * linePull s L w
    (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ
      (u * (k (shiftSite4D ℓ.1 ℓ.2))⁻¹))) (k ℓ.1)
  have h2 := integral_mul_right_eq_self (μ := probHaar G) (fun u ↦ Real.exp (a * linePull s L w
    (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ u)) (k (shiftSite4D ℓ.1 ℓ.2))⁻¹
  have h3 := h1.trans h2
  simp only [linePull_gauge hs L w g k U r ℓ] at h3
  unfold linkLaw
  rw [linePull_gauge hs L w g k U r ℓ, ← h3]

end Law

/-! ## Section 5. The kernel of one block step with frames drawn at random -/

section Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
  [∀ μ, NeZero (Nc μ)]

/-- **(1) `frameHaar`.** The product of the Haar probabilities over all frames. -/
def frameHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] : Measure (Site4D Nc × Site4D Nf → G) :=
  Measure.pi fun _ ↦ probHaar G

instance instIsProbabilityMeasureFrameHaar : IsProbabilityMeasure (frameHaar G Nf Nc) := by
  unfold frameHaar
  infer_instance

/-- **(1) `frameKer`.** THE KERNEL OF ONE BLOCK STEP WITH FRAMES DRAWN AT RANDOM: over a fine field
    `U` the frames are drawn with the density `exp (-m E)` of their energy, and then every coarse
    link is drawn from its law round the mean of the lines of length `L` read in these frames. -/
def frameKer (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  (∫ r, Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ)
      ∂frameHaar G Nf Nc) /
    ∫ r, Real.exp (-(m * frameEnergy s B U r)) ∂frameHaar G Nf Nc

/-- **(1) `frameDensity`.** The joint density of the frames `r` and of the coarse field `V` over the
    fine field `U`, divided by the integral of the weight of the frames alone. -/
def frameDensity (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (V : Link4D Nc → G) : ℝ :=
  (Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ)) /
    ∫ r', Real.exp (-(m * frameEnergy s B U r')) ∂frameHaar G Nf Nc

theorem measurePreserving_reframe (g : Site4D Nf → G) (k : Site4D Nc → G) :
    MeasurePreserving (fun (r : Site4D Nc × Site4D Nf → G) x ↦ g x.2 * r x * (k x.1)⁻¹)
      (frameHaar G Nf Nc) (frameHaar G Nf Nc) := by
  unfold frameHaar
  exact measurePreserving_pi (fun _ ↦ probHaar G) (fun _ ↦ probHaar G)
    (f := fun (x : Site4D Nc × Site4D Nf) (u : G) ↦ g x.2 * u * (k x.1)⁻¹) fun x ↦
      (measurePreserving_mul_right (probHaar G) (k x.1)⁻¹).comp
        (measurePreserving_mul_left (probHaar G) (g x.2))

variable [SecondCountableTopology G]

theorem integral_reframe {F : (Site4D Nc × Site4D Nf → G) → ℝ} (hF : Continuous F)
    (g : Site4D Nf → G) (k : Site4D Nc → G) :
    ∫ r, F (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ∂frameHaar G Nf Nc = ∫ r, F r ∂frameHaar G Nf Nc := by
  have h := measurePreserving_reframe (G := G) g k
  have h1 := integral_map (μ := frameHaar G Nf Nc) h.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map
      (fun (r : Site4D Nc × Site4D Nf → G) x ↦ g x.2 * r x * (k x.1)⁻¹) (frameHaar G Nf Nc)))
  rw [h.map_eq] at h1
  exact h1.symm

theorem frameNorm_pos {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m : ℝ) (U : Link4D Nf → G) :
    0 < ∫ r, Real.exp (-(m * frameEnergy s B U r)) ∂frameHaar G Nf Nc :=
  integral_exp_pos (integrable_cont (continuous_frameExp_right hs B m U))

/-- The weight of the frames is continuous in the fine field, the coarse field and the frames. -/
theorem continuous_frameWeight {s : G → ℝ} (hs : Continuous s)
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) :
    Continuous fun q : ((Link4D Nf → G) × (Link4D Nc → G)) × (Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B q.1.1 q.2)) *
        ∏ ℓ, linkLaw s a L w q.1.1 q.2 ℓ (q.1.2 ℓ) := by
  have h1 : Continuous fun q : ((Link4D Nf → G) × (Link4D Nc → G)) ×
      (Site4D Nc × Site4D Nf → G) ↦ (q.1.1, q.2) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  refine ((continuous_frameExp hs B m).comp h1).mul (continuous_finsetProd _ fun ℓ _ ↦ ?_)
  have h2 : Continuous fun q : ((Link4D Nf → G) × (Link4D Nc → G)) ×
      (Site4D Nc × Site4D Nf → G) ↦ ((q.1.1, q.2), q.1.2 ℓ) :=
    h1.prodMk ((continuous_apply ℓ).comp (continuous_snd.comp continuous_fst))
  have h3 : Continuous fun q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G) ↦
      ∫ u, Real.exp (a * linePull s L w q.1 q.2 ℓ u) ∂probHaar G :=
    continuous_integral_cont (f := fun (q : (Link4D Nf → G) × (Site4D Nc × Site4D Nf → G))
      (u : G) ↦ Real.exp (a * linePull s L w q.1 q.2 ℓ u)) (continuous_linkExp hs a L w ℓ)
  exact ((continuous_linkExp hs a L w ℓ).comp h2).div (h3.comp h1) fun q ↦
    (linkNorm_pos hs a L w q.1.1 q.2 ℓ).ne'

theorem continuous_frameWeight_right {s : G → ℝ} (hs : Continuous s)
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (U : Link4D Nf → G) (V : Link4D Nc → G) :
    Continuous fun r : Site4D Nc × Site4D Nf → G ↦
      Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ) := by
  have h : Continuous fun r : Site4D Nc × Site4D Nf → G ↦ ((U, V), r) :=
    continuous_const.prodMk continuous_id
  have h2 := (continuous_frameWeight hs B m a L w).comp h
  exact h2

omit [SecondCountableTopology G] in
theorem frameWeight_pos {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G)
    (r : Site4D Nc × Site4D Nf → G) :
    0 < Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ) :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun ℓ _ ↦ linkLaw_pos hs a L w U r ℓ (V ℓ))

/-- **(2) `frameKer_pos`.** The kernel is positive at every fine and every coarse field. -/
theorem frameKer_pos {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    0 < frameKer s B m a L w U V :=
  div_pos (integral_pos_cont (continuous_frameWeight_right hs B m a L w U V)
    (frameWeight_pos hs B m a L w U V)) (frameNorm_pos hs B m U)

/-- **(2) `continuous_frameKer`.** The kernel is continuous in the fine and the coarse field. -/
theorem continuous_frameKer {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) :
    Continuous fun q : (Link4D Nf → G) × (Link4D Nc → G) ↦ frameKer s B m a L w q.1 q.2 := by
  have h1 : Continuous fun q : (Link4D Nf → G) × (Link4D Nc → G) ↦
      ∫ r, Real.exp (-(m * frameEnergy s B q.1 r)) * ∏ ℓ, linkLaw s a L w q.1 r ℓ (q.2 ℓ)
        ∂frameHaar G Nf Nc :=
    continuous_integral_cont (f := fun (q : (Link4D Nf → G) × (Link4D Nc → G))
      (r : Site4D Nc × Site4D Nf → G) ↦ Real.exp (-(m * frameEnergy s B q.1 r)) *
        ∏ ℓ, linkLaw s a L w q.1 r ℓ (q.2 ℓ)) (continuous_frameWeight hs B m a L w)
  have h2 : Continuous fun U : Link4D Nf → G ↦
      ∫ r, Real.exp (-(m * frameEnergy s B U r)) ∂frameHaar G Nf Nc :=
    continuous_integral_cont (f := fun (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B U r))) (continuous_frameExp hs B m)
  exact h1.div (h2.comp continuous_fst) fun q ↦ (frameNorm_pos hs B m q.1).ne'

/-- **(2) `integral_frameKer`.** THE KERNEL IS NORMALISED: over every fine field its integral over
    the coarse fields is one. -/
theorem integral_frameKer {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) :
    ∫ V, frameKer s B m a L w U V ∂linkHaar4D G Nc = 1 := by
  have h0 : Continuous fun q : (Link4D Nc → G) × (Site4D Nc × Site4D Nf → G) ↦
      ((U, q.1), q.2) := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have h1 : ∀ r : Site4D Nc × Site4D Nf → G,
      ∫ V, Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ)
        ∂linkHaar4D G Nc = Real.exp (-(m * frameEnergy s B U r)) := by
    intro r
    have h2 : ∫ V : Link4D Nc → G, ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ) ∂linkHaar4D G Nc = 1 := by
      unfold linkHaar4D
      rw [integral_fintype_prod_eq_prod (fun (ℓ : Link4D Nc) (v : G) ↦ linkLaw s a L w U r ℓ v)]
      exact Finset.prod_eq_one fun ℓ _ ↦ integral_linkLaw hs a L w U r ℓ
    rw [integral_const_mul, h2, mul_one]
  have h4 := (continuous_frameWeight hs B m a L w).comp h0
  have h5 := integrable_cont (ν := (linkHaar4D G Nc).prod (frameHaar G Nf Nc)) h4
  have h3 := integral_integral_swap (μ := linkHaar4D G Nc) (ν := frameHaar G Nf Nc)
    (f := fun (V : Link4D Nc → G) (r : Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B U r)) * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ)) h5
  simp only [h1] at h3
  unfold frameKer
  rw [integral_div, h3, div_self (frameNorm_pos hs B m U).ne']

/-- **(2) `frameKer_gauge`.** THE KERNEL IS COVARIANT: it is the same after a change of gauge of the
    fine field and after a change of gauge of the coarse field, each by its own elements. -/
theorem frameKer_gauge {s : G → ℝ} (hs : Continuous s) (hs' : ∀ g u, s (g * u * g⁻¹) = s u)
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (g : Site4D Nf → G) (k : Site4D Nc → G) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    frameKer s B m a L w (gaugeTransform4D g U) (gaugeTransform4D k V) =
      frameKer s B m a L w U V := by
  have hE := frameEnergy_gauge hs' B g k U
  have hL : ∀ r ℓ, linkLaw s a L w (gaugeTransform4D g U) (fun x ↦ g x.2 * r x * (k x.1)⁻¹) ℓ
      (gaugeTransform4D k V ℓ) = linkLaw s a L w U r ℓ (V ℓ) := fun r ℓ ↦
    linkLaw_gauge hs' a L w g k U r ℓ (V ℓ)
  have h1 := integral_reframe (continuous_frameWeight_right hs B m a L w (gaugeTransform4D g U)
    (gaugeTransform4D k V)) g k
  have h2 := integral_reframe (continuous_frameExp_right hs B m (gaugeTransform4D g U)) g k
  simp only [hE, hL] at h1 h2
  unfold frameKer
  rw [← h1, ← h2]

omit [SecondCountableTopology G] in
/-- The kernel is the integral of the joint density over the frames. -/
theorem integral_frameDensity (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    ∫ r, frameDensity s B m a L w U r V ∂frameHaar G Nf Nc = frameKer s B m a L w U V := by
  unfold frameDensity frameKer
  exact integral_div (∫ r', Real.exp (-(m * frameEnergy s B U r')) ∂frameHaar G Nf Nc) _

theorem frameDensity_pos {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf))
    (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G)
    (r : Site4D Nc × Site4D Nf → G) (V : Link4D Nc → G) :
    0 < frameDensity s B m a L w U r V :=
  div_pos (frameWeight_pos hs B m a L w U V r) (frameNorm_pos hs B m U)

/-- The joint density is continuous in the fine field. -/
theorem continuous_frameDensity {s : G → ℝ} (hs : Continuous s)
    (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ)
    (r : Site4D Nc × Site4D Nf → G) (V : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ frameDensity s B m a L w U r V := by
  have h1 : Continuous fun U : Link4D Nf → G ↦ ((U, V), r) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have h2 : Continuous fun U : Link4D Nf → G ↦
      ∫ r', Real.exp (-(m * frameEnergy s B U r')) ∂frameHaar G Nf Nc :=
    continuous_integral_cont (f := fun (U : Link4D Nf → G) (r' : Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B U r'))) (continuous_frameExp hs B m)
  have h3 := ((continuous_frameWeight hs B m a L w).comp h1).div h2 fun U ↦
    (frameNorm_pos hs B m U).ne'
  exact h3

/-- **(3) `frameDensity_le_exp_mul`.** A CHANGE OF THE FINE FIELD ON A SET OF LINKS MOVES THE STEP
    BY A BOUNDED FACTOR, FOR ALL FRAMES AND ALL COARSE FIELDS: with `|s| ≤ c`, at most `K` sets
    `B y` through a link and the weight `W` of the starts, the factor is
    `exp (4 c (m K + a W L) |D|)`. -/
theorem frameDensity_le_exp_mul {s : G → ℝ} (hs : Continuous s) {c : ℝ} (hc : ∀ g, |s g| ≤ c)
    {B : Site4D Nc → Finset (Link4D Nf)} {K : ℕ}
    (hK : ∀ e, (Finset.univ.filter fun y ↦ e ∈ B y).card ≤ K) {m a : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) {W : ℝ}
    (hW : ∀ ν z, ∑ y, w (y, ν) z ≤ W) {D : Finset (Link4D Nf)} {U₁ U₂ : Link4D Nf → G}
    (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ) (r : Site4D Nc × Site4D Nf → G)
    (V : Link4D Nc → G) :
    frameDensity s B m a L w U₁ r V ≤
      Real.exp (4 * c * (m * K + a * W * L) * D.card) * frameDensity s B m a L w U₂ r V := by
  have h1 : ∀ U U' : Link4D Nf → G, (∀ e, e ∉ D → U e = U' e) → ∀ r',
      Real.exp (-(m * frameEnergy s B U r')) ≤
        Real.exp (m * (2 * c * K * D.card)) * Real.exp (-(m * frameEnergy s B U' r')) := by
    intro U U' hU r'
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (frameEnergy_sub_le hc hK (fun e he ↦ (hU e he).symm) r') hm
    linarith [h]
  have h2 : 4 * c * (m * K + a * W * L) * D.card =
      m * (2 * c * K * D.card) + 4 * a * c * (W * (L * D.card)) +
        m * (2 * c * K * D.card) := by ring
  rw [h2]
  refine div_le_exp_mul_div (frameWeight_pos hs B m a L w U₂ V r).le (frameNorm_pos hs B m U₁)
    (frameNorm_pos hs B m U₂) ?_
    (integral_le_exp_mul (continuous_frameExp_right hs B m U₂) (continuous_frameExp_right hs B m U₁)
      (h1 U₂ U₁ fun e he ↦ (hD e he).symm))
  rw [Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 U₁ U₂ hD r) (prod_linkLaw_le hs hc ha hw hW hD L r V)
    (Finset.prod_nonneg fun ℓ _ ↦ (linkLaw_pos hs a L w U₁ r ℓ (V ℓ)).le) (by positivity)

/-- **(3) `frameKer_le_exp_mul`.** The same bound for the kernel, at every coarse field. -/
theorem frameKer_le_exp_mul {s : G → ℝ} (hs : Continuous s) {c : ℝ} (hc : ∀ g, |s g| ≤ c)
    {B : Site4D Nc → Finset (Link4D Nf)} {K : ℕ}
    (hK : ∀ e, (Finset.univ.filter fun y ↦ e ∈ B y).card ≤ K) {m a : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) {W : ℝ}
    (hW : ∀ ν z, ∑ y, w (y, ν) z ≤ W) {D : Finset (Link4D Nf)} {U₁ U₂ : Link4D Nf → G}
    (hD : ∀ e, e ∉ D → U₁ e = U₂ e) (L : ℕ) (V : Link4D Nc → G) :
    frameKer s B m a L w U₁ V ≤
      Real.exp (4 * c * (m * K + a * W * L) * D.card) * frameKer s B m a L w U₂ V := by
  have h1 : ∀ U : Link4D Nf → G, Continuous fun r ↦ frameDensity s B m a L w U r V := fun U ↦
    (continuous_frameWeight_right hs B m a L w U V).div_const _
  rw [← integral_frameDensity s B m a L w U₁ V, ← integral_frameDensity s B m a L w U₂ V]
  exact integral_le_exp_mul (h1 U₁) (h1 U₂) fun r ↦
    frameDensity_le_exp_mul hs hc hK hm ha hw hW hD L r V

end Kernel

/-! ## Section 6. The cubes of side `3 L` and the blocks of side `L` -/

section Blocks

variable {Nf Nc : Fin 4 → ℕ}

/-- **(4) `coarseOf`.** The coarse site of a fine site: the quotients of its coordinates by `L`. -/
def coarseOf (L : ℕ) (z : Site4D Nf) : Site4D Nc := fun μ ↦ (((z μ).val / L : ℕ) : ZMod (Nc μ))

/-- **(4) `NearBlock`.** The fine site `z` lies in a block at most one block away from the coarse
    site `y` along every axis. -/
def NearBlock (L : ℕ) (y : Site4D Nc) (z : Site4D Nf) : Prop :=
  ∃ t : Fin 4 → Fin 3, ∀ μ, (coarseOf L z : Site4D Nc) μ + 1 = y μ + ((t μ : ℕ) : ZMod (Nc μ))

open Classical in
/-- **(4) `cubeLinks`.** The fine links with both ends in the cube of side `3 L` about the coarse
    site `y`. -/
def cubeLinks [∀ μ, NeZero (Nf μ)] (L : ℕ) (y : Site4D Nc) : Finset (Link4D Nf) :=
  Finset.univ.filter fun e ↦ NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2)

/-- **(4) `blockWeight`.** The weight `1 / L⁴` of every start in the block of side `L` of the first
    end of the coarse link. -/
def blockWeight (L : ℕ) (ℓ : Link4D Nc) (z : Site4D Nf) : ℝ :=
  if (coarseOf L z : Site4D Nc) = ℓ.1 then ((L : ℝ) ^ 4)⁻¹ else 0

theorem blockWeight_nonneg (L : ℕ) (ℓ : Link4D Nc) (z : Site4D Nf) : 0 ≤ blockWeight L ℓ z := by
  unfold blockWeight
  split_ifs
  · positivity
  · exact le_rfl

theorem sum_blockWeight [∀ μ, NeZero (Nc μ)] (L : ℕ) (ν : Fin 4) (z : Site4D Nf) :
    ∑ y : Site4D Nc, blockWeight L (y, ν) z = ((L : ℝ) ^ 4)⁻¹ := by
  simp only [blockWeight, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Every fine link lies in at most `3⁴ = 81` of the cubes. -/
theorem card_cubeLinks_le [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (L : ℕ) (e : Link4D Nf) :
    (Finset.univ.filter fun y : Site4D Nc ↦ e ∈ cubeLinks L y).card ≤ 81 := by
  classical
  have h : (Finset.univ.filter fun y : Site4D Nc ↦ e ∈ cubeLinks L y) ⊆
      Finset.univ.image fun (t : Fin 4 → Fin 3) (μ : Fin 4) ↦
        (coarseOf L e.1 : Site4D Nc) μ + 1 - ((t μ : ℕ) : ZMod (Nc μ)) := by
    intro y hy
    have h1 := (Finset.mem_filter.mp hy).2
    unfold cubeLinks at h1
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp h1).2.1
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ t, funext fun μ ↦ ?_⟩
    rw [ht μ, add_sub_cancel_right]
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  simp

end Blocks

/-! ## Section 7. Rough plaquettes over every coarse field -/

section Chance

attribute [local irreducible] frameKer frameDensity

/-- A rough plaquette of SU(2) is rare at every outside, under Wilson's weight times any positive
    continuous factor that a change on a set `D` of links moves by at most the factor
    `exp (8 (K m + a / L³) |D|)`. -/
theorem su2_rough_chance_of_factor {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T] (K L : ℕ) (β m a : ℝ)
      (h : (Link4D Nf → SU2Group) → ℝ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → 0 < L → 0 ≤ β → 0 ≤ m → 0 ≤ a →
      Continuous h → (∀ U', 0 < h U') →
      (∀ (D : Finset (Link4D Nf)) (U₁ U₂ : Link4D Nf → SU2Group), (∀ e, e ∉ D → U₁ e = U₂ e) →
        h U₁ ≤ Real.exp (4 * 2 * (m * K + a * ((L : ℝ) ^ 4)⁻¹ * L) * D.card) * h U₂) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U' * h U') T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g}.indicator
          (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) V U ≤
          C * Real.exp (C * (K * m + a / L ^ 3) - β * (δ / 4)) := by
  obtain ⟨R, C₀, hC₀, hall⟩ := su2_rough_chance_le hδ
  refine ⟨R, C₀ + 8 * ((2 * R) ^ 4 * 4), by positivity, ?_⟩
  intro Nf Nc _ _ p T _ K L β m a h V U hN hT hL hβ hm ha hcont hpos hfac
  classical
  have hcard : ((Finset.univ.filter (BallLink p.1 R)).card : ℝ) ≤ (2 * R) ^ 4 * 4 := by
    exact_mod_cast card_ballLink_le p.1 R
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h1 : a * ((L : ℝ) ^ 4)⁻¹ * L = a / (L : ℝ) ^ 3 := by
    have h2 : (L : ℝ) ^ 4 = (L : ℝ) ^ 3 * L := pow_succ _ _
    rw [h2, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hL0.ne', mul_one, div_eq_mul_inv]
  obtain ⟨x, hx⟩ : ∃ x, x = a / (L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hR0 : (0 : ℝ) ≤ (2 * R) ^ 4 * 4 := by positivity
  have hK0 : (0 : ℝ) ≤ K * m := mul_nonneg (Nat.cast_nonneg K) hm
  have hb : 4 * 2 * (m * K + a * ((L : ℝ) ^ 4)⁻¹ * L) *
      ((Finset.univ.filter (BallLink p.1 R)).card : ℝ) ≤
      (C₀ + 8 * ((2 * R) ^ 4 * 4)) * (K * m + a / (L : ℝ) ^ 3) := by
    rw [h1, ← hx]
    have h3 : 4 * 2 * (m * K + x) * ((Finset.univ.filter (BallLink p.1 R)).card : ℝ) ≤
        8 * (K * m + x) * ((2 * R) ^ 4 * 4) := by
      refine mul_le_mul ?_ hcard (Nat.cast_nonneg _) (by positivity)
      linarith [mul_comm m (K : ℝ)]
    have h4 : 0 ≤ C₀ * (K * m + x) := by positivity
    linarith [h3, h4]
  have h := hall Nf Nc p T h β _ V U hN hT hcont hpos hβ fun U₁ U₂ hU ↦
    hfac (Finset.univ.filter (BallLink p.1 R)) U₁ U₂ fun e he ↦
      hU e fun hB ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hB⟩)
  refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
  · linarith
  · linarith [hb]

theorem abs_su2_le (g : SU2Group) : |charPlaq SU2Group su2FundRep g| ≤ 2 := by
  have h := abs_charPlaq_le_dim SU2Group su2FundRep g
  exact_mod_cast h

/-- **(5) `su2_rough_chance_over_every_coarse_field`.** A ROUGH PLAQUETTE OF SU(2) IS RARE OVER
    EVERY COARSE FIELD OF ONE BLOCK STEP AND AT EVERY OUTSIDE. For every `δ > 0` there are a
    radius `R` and a number `C`, functions of `δ` alone, such that for every torus with sides
    above `2 R`, every plaquette `p`, every set `T` of links that holds the ball of radius `R`
    round `p`, every side `L` of the step, every family of sets `B y` with at most `K` through a
    link, all weights `w ≥ 0` that add up to at most `1 / L⁴` over the coarse sites, EVERY COARSE
    FIELD `V`, EVERY VALUE `U` of the fine links off `T` and all couplings `β, m, a ≥ 0`: the mean
    over the links of `T`, under Wilson's weight at `β` times the kernel of the step at `V`, of the
    event `2 - Re tr U_p ≥ δ` is at most `C exp (C (K m + a / L³) - β δ / 4)`. The cubes of side
    `3 L` with the blocks of side `L` are such a family at `K = 81` (`card_cubeLinks_le`,
    `sum_blockWeight`). -/
theorem su2_rough_chance_over_every_coarse_field {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T] (K L : ℕ) (β m a : ℝ)
      (B : Site4D Nc → Finset (Link4D Nf)) (w : Link4D Nc → Site4D Nf → ℝ)
      (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → 0 < L → 0 ≤ β → 0 ≤ m → 0 ≤ a →
      (∀ e, (Finset.univ.filter fun y ↦ e ∈ B y).card ≤ K) → (∀ ℓ z, 0 ≤ w ℓ z) →
      (∀ ν z, ∑ y, w (y, ν) z ≤ ((L : ℝ) ^ 4)⁻¹) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U' *
          frameKer (charPlaq SU2Group su2FundRep) B m a L w U' V) T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g}.indicator
          (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) V U ≤
          C * Real.exp (C * (K * m + a / L ^ 3) - β * (δ / 4)) := by
  obtain ⟨R, C, hC, hall⟩ := su2_rough_chance_of_factor hδ
  refine ⟨R, C, hC, ?_⟩
  intro Nf Nc _ _ p T _ K L β m a B w V U hN hT hL hβ hm ha hB hw hW
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  have h5 : Continuous fun U' : Link4D Nf → SU2Group ↦ (U', V) :=
    continuous_id.prodMk continuous_const
  have h6 := (continuous_frameKer hs B m a L w).comp h5
  exact hall Nf Nc p T K L β m a (fun U' ↦ frameKer (charPlaq SU2Group su2FundRep) B m a L w U' V)
    V U hN hT hL hβ hm ha h6
    (fun U' ↦ frameKer_pos hs B m a L w U' V) fun D U₁ U₂ hD ↦
      frameKer_le_exp_mul hs abs_su2_le hB hm ha hw hW hD L V

/-- **(5) `su2_rough_chance_over_every_frame`.** The same chance when the frames `r` of the step are
    held as well: at every value of the frames, over every coarse field, at every outside. -/
theorem su2_rough_chance_over_every_frame {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧ ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (p : Plaquette4D Nf) (T : Link4D Nf → Prop) [DecidablePred T] (K L : ℕ) (β m a : ℝ)
      (B : Site4D Nc → Finset (Link4D Nf)) (w : Link4D Nc → Site4D Nf → ℝ)
      (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group),
      (∀ μ, 2 * R < Nf μ) → (∀ e, BallLink p.1 R e → T e) → 0 < L → 0 ≤ β → 0 ≤ m → 0 ≤ a →
      (∀ e, (Finset.univ.filter fun y ↦ e ∈ B y).card ≤ K) → (∀ ℓ z, 0 ≤ w ℓ z) →
      (∀ ν z, ∑ y, w (y, ν) z ≤ ((L : ℝ) ^ 4)⁻¹) →
      stepSetCondExpectW SU2Group (Nf := Nf) (Nc := Nc) (fun _ ↦ (0 : ℝ)) 0
        (fun U' ↦ wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U' *
          frameDensity (charPlaq SU2Group su2FundRep) B m a L w U' r V) T
        (fun U' ↦ {g : SU2Group | δ ≤ 2 - charPlaq SU2Group su2FundRep g}.indicator
          (fun _ ↦ (1 : ℝ)) (plaquetteHolonomy4D U' p)) V U ≤
          C * Real.exp (C * (K * m + a / L ^ 3) - β * (δ / 4)) := by
  obtain ⟨R, C, hC, hall⟩ := su2_rough_chance_of_factor hδ
  refine ⟨R, C, hC, ?_⟩
  intro Nf Nc _ _ p T _ K L β m a B w r V U hN hT hL hβ hm ha hB hw hW
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  exact hall Nf Nc p T K L β m a (fun U' ↦ frameDensity (charPlaq SU2Group su2FundRep) B m a L w
    U' r V) V U hN hT hL hβ hm ha (continuous_frameDensity hs B m a L w r V)
    (fun U' ↦ frameDensity_pos hs B m a L w U' r V) fun D U₁ U₂ hD ↦
      frameDensity_le_exp_mul hs abs_su2_le hB hm ha hw hW hD L r V

end Chance

end

end Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
