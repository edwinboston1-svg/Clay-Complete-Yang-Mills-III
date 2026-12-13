/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D

/-!
# The split weight's one-link conditional, and the discrepancy from a match of fibre means
(`Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D`, `SWC1` to `SWC5`)

The operator's plan for S2 of 2026-12-10, Stage 2, the third act of the repair of the error
term of roots 1044, 1045 and 1049. Root 1056 reads the mismatch of a base observable between
the half box and the full box FROM a discrepancy between the one-link conditionals of the full
box's ladder weight and of the split weight of the half box's. This module writes that
discrepancy in the quantities of the fibre: the one-link conditional of the split weight IS
the half box's own conditional, and the two boxes' conditionals at a link are within the
square of the factor by which the fibre means of the kernel ratio of that link match.

## What it binds

`embedSite0`, `embedSite1`, `halfProj0`, `halfProj1`, `splitLinkEquiv`, `splitWeight`
(`Aperanton.DressedDobrushinColdBase4D`); `Aperanton.Measure.cond`, `zsite`, `tv`,
`tv_le_of_pointwise`, `Discrep`; root 1042's `stepStapledWeight_update`, `stepFibreMean`,
`ladderUpperWeight`; root 1039's `linkKerRatio`; root 1049's `KernelRatioCovBound`; root 1056's
`abs_gibbs_ladder_half_sub_full_le`.

## What it proves

1. **`SWC1` (`halfProj0_update_embed0`, `halfProj1_update_embed0`, `halfProj1_update_embed1`,
   `halfProj0_update_embed1`).** A change of one link of the full box is a change of the same
   link in its own half and no change in the other half.
2. **`SWC2` (`cond_splitWeight_embed0`, `cond_splitWeight_embed1`).** THE ONE-LINK CONDITIONAL
   OF THE SPLIT WEIGHT IS THE HALF BOX'S OWN, for every weight of the half box.
3. **`SWC3` (`cond_le_sq_mul_cond_of_updateRatio`).** Two weights on two sets of sites whose
   update ratios at one site each are within a factor `ρ` of each other, both ways: the two
   one-site conditionals are within the factor `ρ ^ 2`.
4. **`SWC4` (`ladder_update_eq`, `FibreMeanMatch`,
   `discrep_ladder_full_splitWeight_of_fibreMeanMatch`).** THE DISCREPANCY FROM THE FIBRE. The
   ladder weight at a changed link is the weight times the fibre mean of the kernel ratio of
   that link. FROM a two-sided match within `ρ` of the fibre means of the kernel ratio of a
   link on the full box and on the half box (`FibreMeanMatch`): the one-link conditionals of
   the full box's ladder weight and of the split weight are at distance at most
   `1 - 1 / ρ ^ 2`.
5. **`SWC5` (`abs_gibbs_ladder_half_sub_full_le_of_fibre`).** THE MISMATCH OF A BASE OBSERVABLE
   FROM TWO STATEMENTS ABOUT FIBRE MEANS: the covariance bound of the kernel ratios on the
   full box with weighted rows, and the match of the fibre means of the two boxes.

## Its strength

`SWC1` to `SWC3` and `ladder_update_eq` have no hypothesis beyond the ones they name. `SWC4`
and `SWC5` hold FROM the match of the fibre means (and `SWC5` from the covariance bound);
neither is proved here. No statement about the swap defect is proved here. The count read
from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DobrushinComparisonWithWeightedRowsAndTheLadderWeight4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D

noncomputable section

/-! ## Section 1 (`SWC1`). A change of one link of the full box, read in the two halves -/

/-- The second embedding of the sites of the half box is injective. -/
theorem embedSite1_injective' (L : ℕ) [NeZero L] : Function.Injective (embedSite1 L) := by
  intro a b hab
  have := congrArg (projSite1 L) hab
  rwa [projSite1_embedSite1, projSite1_embedSite1] at this

/-- A link of the second half is not a link of the first half. -/
theorem embed1_link_ne_embed0_link (L : ℕ) [NeZero L] (q e : Link4D (boxHalf4D L)) :
    ((embedSite1 L q.1, q.2) : Link4D (boxFull4D L)) ≠ (embedSite0 L e.1, e.2) := by
  intro h
  have h0 : (embedSite1 L q.1 0).val = (embedSite0 L e.1 0).val :=
    congrArg ZMod.val (congrFun (Prod.ext_iff.mp h).1 0)
  rw [embedSite1_val_zero, embedSite0_val_zero] at h0
  have he : (e.1 0).val < boxHalf4D L 0 := ZMod.val_lt (e.1 0)
  have hbh : boxHalf4D L 0 = L := rfl
  omega

/-- **`SWC1` (`halfProj0_update_embed0`).** -/
theorem halfProj0_update_embed0 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (ω : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) (g : G) :
    halfProj0 G L (Function.update ω (embedSite0 L e.1, e.2) g) =
      Function.update (halfProj0 G L ω) e g := by
  funext q
  rw [halfProj0_apply]
  by_cases hqe : q = e
  · subst hqe
    rw [Function.update_self, Function.update_self]
  · have hq_ne : ((embedSite0 L q.1, q.2) : Link4D (boxFull4D L)) ≠
        (embedSite0 L e.1, e.2) := fun h ↦
      hqe (Prod.ext (embedSite0_injective L (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
    rw [Function.update_of_ne hq_ne, Function.update_of_ne hqe, halfProj0_apply]

/-- **`SWC1` (`halfProj1_update_embed0`).** -/
theorem halfProj1_update_embed0 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (ω : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) (g : G) :
    halfProj1 G L (Function.update ω (embedSite0 L e.1, e.2) g) = halfProj1 G L ω := by
  funext q
  rw [halfProj1_apply, halfProj1_apply,
    Function.update_of_ne (embed1_link_ne_embed0_link L q e)]

/-- **`SWC1` (`halfProj1_update_embed1`).** -/
theorem halfProj1_update_embed1 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (ω : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) (g : G) :
    halfProj1 G L (Function.update ω (embedSite1 L e.1, e.2) g) =
      Function.update (halfProj1 G L ω) e g := by
  funext q
  rw [halfProj1_apply]
  by_cases hqe : q = e
  · subst hqe
    rw [Function.update_self, Function.update_self]
  · have hq_ne : ((embedSite1 L q.1, q.2) : Link4D (boxFull4D L)) ≠
        (embedSite1 L e.1, e.2) := fun h ↦
      hqe (Prod.ext (embedSite1_injective' L (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
    rw [Function.update_of_ne hq_ne, Function.update_of_ne hqe, halfProj1_apply]

/-- **`SWC1` (`halfProj0_update_embed1`).** -/
theorem halfProj0_update_embed1 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (ω : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) (g : G) :
    halfProj0 G L (Function.update ω (embedSite1 L e.1, e.2) g) = halfProj0 G L ω := by
  funext q
  rw [halfProj0_apply, halfProj0_apply,
    Function.update_of_ne (embed1_link_ne_embed0_link L e q).symm]

/-! ## Section 2 (`SWC2`). The one-link conditional of the split weight -/

/-- **`SWC2` (`cond_splitWeight_embed0`).** THE ONE-LINK CONDITIONAL OF THE SPLIT WEIGHT AT A
    LINK OF THE FIRST HALF is the half box's own conditional at that link, at the first half
    of the field. -/
theorem cond_splitWeight_embed0 {G : Type*} [MeasurableSpace G] [Nonempty G]
    (μ : MeasureTheory.Measure G)
    {L : ℕ} [NeZero L] {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W_h m M) (ω : Link4D (boxFull4D L) → G)
    (e : Link4D (boxHalf4D L)) (g : G) :
    Aperanton.Measure.cond μ (splitWeight W_h) (embedSite0 L e.1, e.2) ω g =
      Aperanton.Measure.cond μ W_h e (halfProj0 G L ω) g := by
  have hc : W_h (halfProj1 G L ω) ≠ 0 := (hW.pos _).ne'
  unfold Aperanton.Measure.cond Aperanton.Measure.zsite splitWeight
  simp only [halfProj0_update_embed0, halfProj1_update_embed0]
  rw [integral_mul_const, mul_div_mul_right _ _ hc]

/-- **`SWC2` (`cond_splitWeight_embed1`).** The same at a link of the second half. -/
theorem cond_splitWeight_embed1 {G : Type*} [MeasurableSpace G] [Nonempty G]
    (μ : MeasureTheory.Measure G)
    {L : ℕ} [NeZero L] {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W_h m M) (ω : Link4D (boxFull4D L) → G)
    (e : Link4D (boxHalf4D L)) (g : G) :
    Aperanton.Measure.cond μ (splitWeight W_h) (embedSite1 L e.1, e.2) ω g =
      Aperanton.Measure.cond μ W_h e (halfProj1 G L ω) g := by
  have hc : W_h (halfProj0 G L ω) ≠ 0 := (hW.pos _).ne'
  unfold Aperanton.Measure.cond Aperanton.Measure.zsite splitWeight
  simp only [halfProj0_update_embed1, halfProj1_update_embed1]
  rw [integral_const_mul, mul_div_mul_left _ _ hc]

/-! ## Section 3 (`SWC3`). Conditionals of two weights from their update ratios -/

/-- **`SWC3` (`cond_le_sq_mul_cond_of_updateRatio`).** Two weights on two sets of sites, a
    site and a configuration of each. If the update ratios at the two sites are within the
    factor `ρ` of each other, both ways and at every value, then the one-site conditional of
    the first is at most `ρ ^ 2` times the one-site conditional of the second. -/
theorem cond_le_sq_mul_cond_of_updateRatio {S T : Type*} [Finite S] [DecidableEq S]
    [Finite T] [DecidableEq T] {G : Type*} [MeasurableSpace G] [Nonempty G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] {W : (S → G) → ℝ} {m M : ℝ}
    (hW : Aperanton.Measure.Weight W m M) {W' : (T → G) → ℝ} {m' M' : ℝ}
    (hW' : Aperanton.Measure.Weight W' m' M') (s : S) (t : T) (ω : S → G) (ω' : T → G)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ g, W (Function.update ω s g) * W' ω' ≤
      ρ * (W' (Function.update ω' t g) * W ω))
    (h2 : ∀ g, W' (Function.update ω' t g) * W ω ≤
      ρ * (W (Function.update ω s g) * W' ω'))
    (g : G) :
    Aperanton.Measure.cond μ W s ω g ≤ ρ ^ 2 * Aperanton.Measure.cond μ W' t ω' g := by
  have : Fintype S := Fintype.ofFinite S
  have : Fintype T := Fintype.ofFinite T
  have hZ : 0 < Aperanton.Measure.zsite μ W s ω := Aperanton.Measure.zsite_pos hW s ω
  have hZ' : 0 < Aperanton.Measure.zsite μ W' t ω' := Aperanton.Measure.zsite_pos hW' t ω'
  have ha : 0 < W ω := hW.pos ω
  have hb : 0 < W' ω' := hW'.pos ω'
  have hint : Aperanton.Measure.zsite μ W' t ω' * W ω ≤
      ρ * (Aperanton.Measure.zsite μ W s ω * W' ω') := by
    change (∫ g, W' (Function.update ω' t g) ∂μ) * W ω ≤
      ρ * ((∫ g, W (Function.update ω s g) ∂μ) * W' ω')
    calc (∫ g, W' (Function.update ω' t g) ∂μ) * W ω
        = ∫ g, W' (Function.update ω' t g) * W ω ∂μ := (integral_mul_const _ _).symm
      _ ≤ ∫ g, ρ * (W (Function.update ω s g) * W' ω') ∂μ :=
          integral_mono ((Aperanton.Measure.integrable_W_update hW' t ω').mul_const _)
            (((Aperanton.Measure.integrable_W_update hW s ω).mul_const _).const_mul _) h2
      _ = ρ * ((∫ g, W (Function.update ω s g) ∂μ) * W' ω') := by
          rw [integral_const_mul, integral_mul_const]
  unfold Aperanton.Measure.cond
  rw [div_le_iff₀ hZ, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hZ']
  have hB0 : 0 ≤ W' (Function.update ω' t g) := (hW'.pos _).le
  have key : W (Function.update ω s g) * W' ω' *
      (Aperanton.Measure.zsite μ W' t ω' * W ω) ≤
      ρ * (W' (Function.update ω' t g) * W ω) *
        (ρ * (Aperanton.Measure.zsite μ W s ω * W' ω')) :=
    mul_le_mul (h1 g) hint (mul_nonneg hZ'.le ha.le)
      (mul_nonneg hρ (mul_nonneg hB0 ha.le))
  have hab : 0 < W ω * W' ω' := mul_pos ha hb
  refine le_of_mul_le_mul_right ?_ hab
  calc W (Function.update ω s g) * Aperanton.Measure.zsite μ W' t ω' * (W ω * W' ω')
      = W (Function.update ω s g) * W' ω' *
          (Aperanton.Measure.zsite μ W' t ω' * W ω) := by ring
    _ ≤ ρ * (W' (Function.update ω' t g) * W ω) *
          (ρ * (Aperanton.Measure.zsite μ W s ω * W' ω')) := key
    _ = ρ ^ 2 * W' (Function.update ω' t g) * Aperanton.Measure.zsite μ W s ω *
          (W ω * W' ω') := by ring

/-! ## Section 4 (`SWC4`). The discrepancy from the fibre -/

/-- **`SWC4` (`ladder_update_eq`).** The ladder weight of depth `r + 1` at a field changed at
    one link is the weight at the field times the fibre mean of the kernel ratio of that link
    under the law of the level `1`. -/
theorem ladder_update_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) (ℓ : Link4D Nc)
    (g : G) :
    iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) (Function.update V ℓ g) =
      iterStapledBoltzmann4D G s aSeq β₀ Nc (r + 1) V *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) := by
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r]
  exact stepStapledWeight_update G hs (aSeq 0)
    (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
    (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V ℓ g

/-- **`SWC4` (`FibreMeanMatch`).** THE MATCH OF THE FIBRE MEANS OF THE TWO BOXES. At every link
    `e` of the half box, every field `V` of the full box and every value `g`: the fibre mean
    of the kernel ratio of the link on the full box, at `V`, and on the half box, at the half
    of `V` that holds the link, are within the factor `ρ₀ e` (first half) or `ρ₁ e` (second
    half) of each other, both ways. -/
def FibreMeanMatch (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (ρ₀ ρ₁ : Link4D (boxHalf4D L_c) → ℝ) : Prop :=
  ∀ (e : Link4D (boxHalf4D L_c)) (V : Link4D (boxFull4D L_c) → G) (g : G),
    (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
          (fun U ↦ linkKerRatio G s (aSeq 0)
            ((embedSite0 L_c e.1, e.2) : Link4D (boxFull4D L_c))
            (V (embedSite0 L_c e.1, e.2)) g U) ≤
        ρ₀ e * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r)
          (halfProj0 G L_c V)
          (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj0 G L_c V e) g U) ∧
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r)
          (halfProj0 G L_c V)
          (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj0 G L_c V e) g U) ≤
        ρ₀ e * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
          (fun U ↦ linkKerRatio G s (aSeq 0)
            ((embedSite0 L_c e.1, e.2) : Link4D (boxFull4D L_c))
            (V (embedSite0 L_c e.1, e.2)) g U)) ∧
    (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
          (fun U ↦ linkKerRatio G s (aSeq 0)
            ((embedSite1 L_c e.1, e.2) : Link4D (boxFull4D L_c))
            (V (embedSite1 L_c e.1, e.2)) g U) ≤
        ρ₁ e * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r)
          (halfProj1 G L_c V)
          (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj1 G L_c V e) g U) ∧
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r)
          (halfProj1 G L_c V)
          (fun U ↦ linkKerRatio G s (aSeq 0) e (halfProj1 G L_c V e) g U) ≤
        ρ₁ e * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r) V
          (fun U ↦ linkKerRatio G s (aSeq 0)
            ((embedSite1 L_c e.1, e.2) : Link4D (boxFull4D L_c))
            (V (embedSite1 L_c e.1, e.2)) g U))

/-- The update ratios of two ladder weights from a bound of their fibre means. -/
theorem ladder_update_mul_le_of_fibreMean_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Na Nb : Fin 4 → ℕ) [∀ μ, NeZero (Na μ)] [∀ μ, NeZero (Nb μ)] (r : ℕ)
    (Va : Link4D Na → G) (ℓa : Link4D Na) (Vb : Link4D Nb → G) (ℓb : Link4D Nb) (g : G)
    {ρ : ℝ}
    (h : stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Na r) Va
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓa (Va ℓa) g U) ≤
        ρ * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nb r) Vb
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓb (Vb ℓb) g U)) :
    iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) (Function.update Va ℓa g) *
        iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb ≤
      ρ * (iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) (Function.update Vb ℓb g) *
        iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va) := by
  have ha : 0 < iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va :=
    iterStapledBoltzmann4D_pos' G hs aSeq β₀ Na (r + 1) Va
  have hb : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb :=
    iterStapledBoltzmann4D_pos' G hs aSeq β₀ Nb (r + 1) Vb
  rw [ladder_update_eq G hs aSeq β₀ Na r Va ℓa g, ladder_update_eq G hs aSeq β₀ Nb r Vb ℓb g]
  have hk := mul_le_mul_of_nonneg_left h (mul_pos ha hb).le
  calc iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Na r) Va
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓa (Va ℓa) g U) *
        iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb
      = iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va *
          iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Na r) Va
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓa (Va ℓa) g U) := by ring
    _ ≤ iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va *
          iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb *
        (ρ * stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nb r) Vb
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓb (Vb ℓb) g U)) := hk
    _ = ρ * (iterStapledBoltzmann4D G s aSeq β₀ Nb (r + 1) Vb *
          stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nb r) Vb
            (fun U ↦ linkKerRatio G s (aSeq 0) ℓb (Vb ℓb) g U) *
          iterStapledBoltzmann4D G s aSeq β₀ Na (r + 1) Va) := by ring

/-- **`SWC4` (`discrep_ladder_full_splitWeight_of_fibreMeanMatch`).** THE DISCREPANCY OF THE
    FULL BOX'S LADDER WEIGHT AND THE SPLIT WEIGHT, FROM THE FIBRE. FROM the match of the
    fibre means of the two boxes within `ρ₀`, `ρ₁ ≥ 1`: the one-link conditionals of the full
    box's ladder weight and of the split weight of the half box's are at distance at most
    `1 - 1 / ρ₀ e ^ 2` at the link `e` of the first half and `1 - 1 / ρ₁ e ^ 2` at the link
    `e` of the second half. -/
theorem discrep_ladder_full_splitWeight_of_fibreMeanMatch (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ρ₀ ρ₁ : Link4D (boxHalf4D L_c) → ℝ} (hρ₀ : ∀ e, 1 ≤ ρ₀ e) (hρ₁ : ∀ e, 1 ≤ ρ₁ e)
    (hmatch : FibreMeanMatch G s aSeq β₀ L_c r ρ₀ ρ₁) :
    Aperanton.Measure.Discrep (probHaar G)
      (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
      (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
      (fun ℓ ↦ Sum.elim (fun e ↦ 1 - 1 / ρ₀ e ^ 2) (fun e ↦ 1 - 1 / ρ₁ e ^ 2)
        ((splitLinkEquiv L_c).symm ℓ)) := by
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  intro ℓ ω
  obtain ⟨x, rfl⟩ := (splitLinkEquiv L_c).surjective ℓ
  simp only [Equiv.symm_apply_apply]
  rcases x with e | e
  · rw [Sum.elim_inl, splitLinkEquiv_inl]
    have hsplit : Aperanton.Measure.cond (probHaar G)
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
        (embedSite0 L_c e.1, e.2) ω =
        Aperanton.Measure.cond (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) e
          (halfProj0 G L_c ω) :=
      funext fun g ↦ cond_splitWeight_embed0 (probHaar G) hWh ω e g
    rw [hsplit]
    refine Aperanton.Measure.tv_le_of_pointwise (probHaar G) _ _
      (fun g ↦ Aperanton.Measure.cond_nonneg hWf _ ω g)
      (Aperanton.Measure.cond_integrable hWf _ ω)
      (Aperanton.Measure.cond_integrable hWh e _)
      (Aperanton.Measure.cond_integral hWf _ ω)
      (Aperanton.Measure.cond_integral hWh e _) (ρ₀ e ^ 2) (one_le_pow₀ (hρ₀ e))
      (fun g ↦ ?_)
    refine cond_le_sq_mul_cond_of_updateRatio hWf hWh _ e ω (halfProj0 G L_c ω)
      (le_trans zero_le_one (hρ₀ e)) (fun g' ↦ ?_) (fun g' ↦ ?_) g
    · exact ladder_update_mul_le_of_fibreMean_le G hs aSeq β₀ (boxFull4D L_c)
        (boxHalf4D L_c) r ω (embedSite0 L_c e.1, e.2) (halfProj0 G L_c ω) e g'
        (hmatch e ω g').1.1
    · exact ladder_update_mul_le_of_fibreMean_le G hs aSeq β₀ (boxHalf4D L_c)
        (boxFull4D L_c) r (halfProj0 G L_c ω) e ω (embedSite0 L_c e.1, e.2) g'
        (hmatch e ω g').1.2
  · rw [Sum.elim_inr, splitLinkEquiv_inr]
    have hsplit : Aperanton.Measure.cond (probHaar G)
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))
        (embedSite1 L_c e.1, e.2) ω =
        Aperanton.Measure.cond (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) e
          (halfProj1 G L_c ω) :=
      funext fun g ↦ cond_splitWeight_embed1 (probHaar G) hWh ω e g
    rw [hsplit]
    refine Aperanton.Measure.tv_le_of_pointwise (probHaar G) _ _
      (fun g ↦ Aperanton.Measure.cond_nonneg hWf _ ω g)
      (Aperanton.Measure.cond_integrable hWf _ ω)
      (Aperanton.Measure.cond_integrable hWh e _)
      (Aperanton.Measure.cond_integral hWf _ ω)
      (Aperanton.Measure.cond_integral hWh e _) (ρ₁ e ^ 2) (one_le_pow₀ (hρ₁ e))
      (fun g ↦ ?_)
    refine cond_le_sq_mul_cond_of_updateRatio hWf hWh _ e ω (halfProj1 G L_c ω)
      (le_trans zero_le_one (hρ₁ e)) (fun g' ↦ ?_) (fun g' ↦ ?_) g
    · exact ladder_update_mul_le_of_fibreMean_le G hs aSeq β₀ (boxFull4D L_c)
        (boxHalf4D L_c) r ω (embedSite1 L_c e.1, e.2) (halfProj1 G L_c ω) e g'
        (hmatch e ω g').2.1
    · exact ladder_update_mul_le_of_fibreMean_le G hs aSeq β₀ (boxHalf4D L_c)
        (boxFull4D L_c) r (halfProj1 G L_c ω) e ω (embedSite1 L_c e.1, e.2) g'
        (hmatch e ω g').2.2

/-! ## Section 5 (`SWC5`). The mismatch of a base observable from two fibre statements -/

/-- **`SWC5` (`abs_gibbs_ladder_half_sub_full_le_of_fibre`).** THE MEAN OF A BASE OBSERVABLE ON
    THE HALF BOX AGAINST ITS MEAN ON THE FULL BOX, FROM TWO STATEMENTS ABOUT FIBRE MEANS: the
    covariance bound of the kernel ratios on the full base box with weighted rows at most
    `α < 1`, and the match of the fibre means of the two boxes with
    `1 - 1 / ρ ^ 2 ≤ B * w` at every link. -/
theorem abs_gibbs_ladder_half_sub_full_le_of_fibre (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {ε : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : KernelRatioCovBound G s aSeq β₀ (boxFull4D L_c) r ε)
    (w : Link4D (boxFull4D L_c) → ℝ) (hw : ∀ ℓ, 0 < w ℓ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1)
    (hrow : ∀ ℓ, ∑ ℓ', Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ' * w ℓ' ≤ α * w ℓ)
    {ρ₀ ρ₁ : Link4D (boxHalf4D L_c) → ℝ} (hρ₀ : ∀ e, 1 ≤ ρ₀ e) (hρ₁ : ∀ e, 1 ≤ ρ₁ e)
    (hmatch : FibreMeanMatch G s aSeq β₀ L_c r ρ₀ ρ₁)
    {g₀ : (Link4D (boxHalf4D L_c) → G) → ℝ} {K : ℝ} (hg₀ : Aperanton.Measure.Obs g₀ K)
    (d : Link4D (boxFull4D L_c) → ℝ)
    (hfd : Aperanton.Measure.OscBound
      (fun V : Link4D (boxFull4D L_c) → G ↦ g₀ (halfProj0 G L_c V)) d)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hbB : ∀ ℓ, Sum.elim (fun e ↦ 1 - 1 / ρ₀ e ^ 2) (fun e ↦ 1 - 1 / ρ₁ e ^ 2)
      ((splitLinkEquiv L_c).symm ℓ) ≤ B * w ℓ) :
    |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)) g₀ -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ g₀ (halfProj0 G L_c V))| ≤
      B * (∑ ℓ, w ℓ * d ℓ) / (1 - α) :=
  abs_gibbs_ladder_half_sub_full_le G hs hb aSeq β₀ L_c r hε hcov w hw hα0 hα1 hrow _
    (discrep_ladder_full_splitWeight_of_fibreMeanMatch G hs aSeq β₀ L_c r hρ₀ hρ₁ hmatch)
    hg₀ d hfd B hB0 hbB

end

end Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
