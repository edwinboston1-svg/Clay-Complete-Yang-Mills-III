/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
import Aperanton.SquareMeanOfAKernelOfPositiveTypeIsAtMostTheSquareOfTheMeanOfItsDiagonal4D
import Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D

/-!
# The centred condition of the first rung from the trace of one step, the pairs and the floor
# of an index set

Namespace
`Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D`.

For SU(2) with Wilson's weight `w = exp (β χ)`, `β ≥ 0`, on a slice, and a finite family of closed
walks `g i` with different links, not empty, of which every two differ by a link held by one and
not by the other. Write `q` for the total of the slice (`halfTotal`, the integral of `spatW`),
`C = vacLevel`, `t = spinLevel 1 β`, and `F i V = χ (walkVal (g i) V)`.

* `remK`: the remainder `layerOf V W / C − (1 + ∑ i, t^|g i| F i V · F i W)`; it is continuous,
  symmetric (`remK_comm`) and of positive type (`remK_posForm`), and the layer is `C` times the
  terms of the family with the constant one plus the remainder (`layerOf_eq_optSum`).
* `wint_div_sub_one_add_sum`, `wint_remK_diag`: the mean of the diagonal of the remainder
  under the weight of the slice is the trace of one step over `C` less `q` less the second
  moments of the family.
* `centred_le_of_trace_pairs_floor`, `centred_lt_of_trace_pairs_floor`: THE WELD. If
  - the trace of one step is at most `(1 + U) C q`: `∫ spatW(V) layerOf V V ≤ (1 + U) (C q)`,
  - the sum over the pairs is at most `P q⁴`:
    `∑ i j, t^|g i| t^|g j| (q ⟨F i F j⟩ − ⟨F i⟩ ⟨F j⟩)² ≤ P q⁴`, `⟨f⟩ = ∫ spatW f`,
  - the second moments of the family have the floor `Lw q ≤ ∑ i, t^|g i| ⟨F i ²⟩`,
  then `kernelSq q² − 2 halfImageSq q + t² ≤ (C q²)² (sqrt P + (U − Lw))²`, and the left side is
  under `ε (C q²)²` as soon as `(sqrt P + (U − Lw))² < ε`.
* `su2_first_rung_from_tenth_of_pieces`: THE FIRST RUNG OF SU(2) FROM THE START `1/10`. If for
  every `β` with `0.32956 ≤ β ≤ 0.32957` the three bounds hold on the slice `4³` with numbers
  `U, P, Lw` such that `(sqrt P + (U − Lw))² < 49 / 2000`, the first rung holds.

The proofs: the remainder is symmetric and of positive type (the eigen-equation and the
orthonormality of the characters of the walks), so its square mean is at most the square of the
mean of its diagonal; the mean of the diagonal is the trace of one step over `C` less `q` less
the second moments of the family; and the entries of the sum over the pairs with the constant
one are zero.

Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
open Aperanton.FirstRungOfSU2AtTheBarFortyNineTwoThousandthsByEightStagesOfTheChain4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Real lemmas -/

/-- The square of a sum of two numbers between zero and two ceilings. -/
theorem sq_add_le_of_le {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x ≤ a) (hyb : y ≤ b) :
    (x + y) ^ 2 ≤ (a + b) ^ 2 :=
  pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add hxa hyb) 2

/-- The diagonal of a continuous kernel is continuous. -/
theorem continuous_diag {X : Type*} [TopologicalSpace X] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) : Continuous fun x ↦ D x x :=
  hD.comp (continuous_id.prodMk continuous_id)

/-! ## Section 2. A weighted mean on a compact space -/

section Abstract

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- The weighted mean of a quotient less one and a finite sum of weighted squares. -/
theorem wint_div_sub_one_add_sum {ι : Type*} [Fintype ι] {ρ L : X → ℝ} (hρ : Continuous ρ)
    (hL : Continuous L) (c : ℝ) (τ : ι → ℝ) {F : ι → X → ℝ} (hF : ∀ i, Continuous (F i)) :
    wint μ ρ (fun x ↦ L x / c - (1 + ∑ i, τ i * (F i x * F i x))) =
      c⁻¹ * (∫ x, ρ x * L x ∂μ) - (∫ x, ρ x ∂μ) -
        ∑ i, τ i * wint μ ρ (fun x ↦ F i x * F i x) := by
  unfold wint
  have hpt : ∀ x, ρ x * (L x / c - (1 + ∑ i, τ i * (F i x * F i x))) =
      c⁻¹ * (ρ x * L x) - ρ x - ∑ i, τ i * (ρ x * (F i x * F i x)) := fun x ↦ by
    have es : ρ x * ∑ i, τ i * (F i x * F i x) = ∑ i, τ i * (ρ x * (F i x * F i x)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← es, div_eq_mul_inv]
    ring
  have hi1 : Integrable (fun x ↦ c⁻¹ * (ρ x * L x)) μ :=
    integrable_of_continuous_compact μ (continuous_const.mul (hρ.mul hL))
  have hi2 : Integrable (fun x ↦ ρ x) μ := integrable_of_continuous_compact μ hρ
  have hi3 : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun x ↦ τ i * (ρ x * (F i x * F i x))) μ := fun i _ ↦
    integrable_of_continuous_compact μ (continuous_const.mul (hρ.mul ((hF i).mul (hF i))))
  have hi4 : Integrable (fun x ↦ ∑ i, τ i * (ρ x * (F i x * F i x))) μ :=
    integrable_finsetSum _ hi3
  have hi12 : Integrable (fun x ↦ c⁻¹ * (ρ x * L x) - ρ x) μ := hi1.sub hi2
  have e1 : (fun x ↦ ρ x * (L x / c - (1 + ∑ i, τ i * (F i x * F i x)))) =
      fun x ↦ c⁻¹ * (ρ x * L x) - ρ x - ∑ i, τ i * (ρ x * (F i x * F i x)) := funext hpt
  rw [e1, integral_sub hi12 hi4, integral_sub hi1 hi2, integral_const_mul,
    integral_finsetSum _ hi3]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

end Abstract

/-! ## Section 3. The family with the constant one, and the remainder -/

section Slice

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D SU2Group M

/-- The coefficients of the family with the constant one. -/
def optCoef {ι : Type*} (β : ℝ) (g : ι → List (Link3D M × Bool)) : Option ι → ℝ
  | none => 1
  | some i => spinLevel 1 β ^ (g i).length

/-- The functions of the family with the constant one. -/
def optFn {ι : Type*} (g : ι → List (Link3D M × Bool)) :
    Option ι → (Link3D M → SU2Group) → ℝ
  | none => fun _ ↦ 1
  | some i => fun V ↦ χ (walkVal (g i) V)

/-- The remainder: the layer over its level at the constant one, less one and the terms of the
family. -/
def remK {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool))
    (V W : Link3D M → SU2Group) : ℝ :=
  layerOf SU2Group M (wilsonP χ β) V W / vacLevel SU2Group M (wilsonP χ β) -
    (1 + ∑ i, spinLevel 1 β ^ (g i).length * (χ (walkVal (g i) V) * χ (walkVal (g i) W)))

omit [∀ a, NeZero (M a)] in
theorem continuous_walkChar (p : List (Link3D M × Bool)) :
    Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)

omit [∀ a, NeZero (M a)] in
theorem continuous_optFn {ι : Type*} (g : ι → List (Link3D M × Bool)) (o : Option ι) :
    Continuous (optFn g o) := by
  cases o with
  | none => exact continuous_const
  | some i => exact continuous_walkChar (g i)

theorem vacLevel_wilsonP_pos (β : ℝ) : 0 < vacLevel SU2Group M (wilsonP χ β) :=
  vacLevel_pos SU2Group (fun _ ↦ continuous_weight β) fun _ _ ↦ Real.exp_pos _

theorem halfTotal_wilsonP_pos (β : ℝ) : 0 < halfTotal SU2Group M (wilsonP χ β) :=
  halfTotal_pos SU2Group (fun _ ↦ continuous_weight β) fun _ _ ↦ Real.exp_pos _

theorem continuous_remK {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool)) :
    Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦ remK β g p.1 p.2 := by
  unfold remK
  have h1 : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      layerOf SU2Group M (wilsonP χ β) p.1 p.2 :=
    continuous_layerOf SU2Group fun _ ↦ continuous_weight β
  have h2 : Continuous fun p : (Link3D M → SU2Group) × (Link3D M → SU2Group) ↦
      ∑ i, spinLevel 1 β ^ (g i).length * (χ (walkVal (g i) p.1) * χ (walkVal (g i) p.2)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((continuous_walkChar (g i)).comp continuous_fst).mul
        ((continuous_walkChar (g i)).comp continuous_snd))
  exact (h1.div_const _).sub (continuous_const.add h2)

theorem remK_comm {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool))
    (V W : Link3D M → SU2Group) : remK β g V W = remK β g W V := by
  unfold remK
  have e : ∑ i, spinLevel 1 β ^ (g i).length * (χ (walkVal (g i) V) * χ (walkVal (g i) W)) =
      ∑ i, spinLevel 1 β ^ (g i).length * (χ (walkVal (g i) W) * χ (walkVal (g i) V)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (χ (walkVal (g i) V))]
  rw [layerOf_wilsonP_comm β V W, e]

theorem remK_eq {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool))
    (V W : Link3D M → SU2Group) :
    remK β g V W = (vacLevel SU2Group M (wilsonP χ β))⁻¹ *
      (layerOf SU2Group M (wilsonP χ β) V W - vacLevel SU2Group M (wilsonP χ β) *
        (1 + ∑ i, spinLevel 1 β ^ (g i).length *
          (χ (walkVal (g i) V) * χ (walkVal (g i) W)))) := by
  unfold remK
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (vacLevel_wilsonP_pos β).ne', one_mul,
    div_eq_mul_inv, mul_comm]

/-- **The remainder is of positive type.** -/
theorem remK_posForm {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι]
    (g : ι → List (Link3D M × Bool)) (a : ι → Site3D M)
    (hch : ∀ i, Chained (a i) (g i) (a i))
    (hnd : ∀ i, ((g i).map Prod.fst).Nodup) (hne : ∀ i, g i ≠ [])
    (hdiff : ∀ i j, i ≠ j →
      ∃ e, (e ∈ (g i).map Prod.fst ∧ e ∉ (g j).map Prod.fst) ∨
        (e ∈ (g j).map Prod.fst ∧ e ∉ (g i).map Prod.fst))
    {f : (Link3D M → SU2Group) → ℝ} (hf : Continuous f) :
    0 ≤ ∫ V, f V * ∫ W, remK β g V W * f W ∂μS ∂μS := by
  have hpos := layer_sub_cycles_posForm (M := M) hβ (Finset.univ : Finset ι) g a
    (fun i _ ↦ hch i) (fun i _ ↦ hnd i) (fun i _ ↦ hne i)
    (fun i _ j _ hij ↦ hdiff i j hij) hf
  have e1 : ∀ V, ∫ W, remK β g V W * f W ∂μS = (vacLevel SU2Group M (wilsonP χ β))⁻¹ *
      ∫ W, (layerOf SU2Group M (wilsonP χ β) V W - vacLevel SU2Group M (wilsonP χ β) *
        (1 + ∑ i, spinLevel 1 β ^ (g i).length *
          (χ (walkVal (g i) V) * χ (walkVal (g i) W)))) * f W ∂μS := fun V ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    simp only [remK_eq β g V W, mul_assoc]
  have e2 : ∫ V, f V * ∫ W, remK β g V W * f W ∂μS ∂μS = (vacLevel SU2Group M (wilsonP χ β))⁻¹ *
      ∫ V, f V * ∫ W, (layerOf SU2Group M (wilsonP χ β) V W - vacLevel SU2Group M (wilsonP χ β) *
        (1 + ∑ i, spinLevel 1 β ^ (g i).length *
          (χ (walkVal (g i) V) * χ (walkVal (g i) W)))) * f W ∂μS ∂μS := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [e1 V]
    ring
  rw [e2]
  exact mul_nonneg (inv_nonneg.mpr (vacLevel_wilsonP_pos β).le) hpos

/-- The layer is its level at the constant one times the terms of the family with the constant
one plus the remainder. -/
theorem layerOf_eq_optSum {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool))
    (V W : Link3D M → SU2Group) :
    layerOf SU2Group M (wilsonP χ β) V W = vacLevel SU2Group M (wilsonP χ β) *
      (∑ o, optCoef β g o * (optFn g o V * optFn g o W) + remK β g V W) := by
  rw [Fintype.sum_option]
  simp only [optCoef, optFn]
  unfold remK
  have e : ∀ L S D : ℝ, D * (1 * (1 * 1) + S + (L / D - (1 + S))) = L * (D * D⁻¹) := fun L S D ↦ by
    rw [div_eq_mul_inv]
    ring
  rw [e, mul_inv_cancel₀ (vacLevel_wilsonP_pos β).ne', mul_one]

/-- The entries of the sum over the pairs with the constant one are zero. -/
theorem pairs_optSum {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool))
    (q : ℝ) (ρ : (Link3D M → SU2Group) → ℝ) (hq : wint μS ρ (fun _ ↦ (1 : ℝ)) = q) :
    ∑ o, ∑ o', optCoef β g o * optCoef β g o' *
        (q * wint μS ρ (fun V ↦ optFn g o V * optFn g o' V) -
          wint μS ρ (optFn g o) * wint μS ρ (optFn g o')) ^ 2 =
      ∑ i, ∑ j, spinLevel 1 β ^ (g i).length * spinLevel 1 β ^ (g j).length *
        (q * wint μS ρ (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g j) V)) -
          wint μS ρ (fun V ↦ χ (walkVal (g i) V)) *
            wint μS ρ (fun V ↦ χ (walkVal (g j) V))) ^ 2 := by
  have e2 : optFn (M := M) g none = fun _ ↦ (1 : ℝ) := rfl
  have h0 : ∀ o' : Option ι, optCoef β g none * optCoef β g o' *
      (q * wint μS ρ (fun V ↦ optFn g none V * optFn g o' V) -
        wint μS ρ (optFn g none) * wint μS ρ (optFn g o')) ^ 2 = 0 := fun o' ↦ by
    have e1 : (fun V ↦ optFn g none V * optFn g o' V) = optFn g o' := by
      funext V
      simp only [optFn, one_mul]
    rw [e1, e2, hq]
    ring
  have h1 : ∀ i : ι, optCoef β g (some i) * optCoef β g none *
      (q * wint μS ρ (fun V ↦ optFn g (some i) V * optFn g none V) -
        wint μS ρ (optFn g (some i)) * wint μS ρ (optFn g none)) ^ 2 = 0 := fun i ↦ by
    have e1 : (fun V ↦ optFn g (some i) V * optFn g none V) = optFn g (some i) := by
      funext V
      simp only [optFn, mul_one]
    rw [e1, e2, hq]
    ring
  rw [Fintype.sum_option, Finset.sum_eq_zero fun o' _ ↦ h0 o', zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option, h1 i, zero_add]
  simp only [optCoef, optFn]

/-- The mean of the diagonal of the remainder under the weight of the slice. -/
theorem wint_remK_diag {ι : Type*} [Fintype ι] (β : ℝ) (g : ι → List (Link3D M × Bool)) :
    wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ remK β g V V) =
      (vacLevel SU2Group M (wilsonP χ β))⁻¹ *
          (∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V ∂μS) -
        halfTotal SU2Group M (wilsonP χ β) -
        ∑ i, spinLevel 1 β ^ (g i).length *
          wint μS (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g i) V)) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun _ ↦ continuous_weight β
  have hw0 : ∀ p (u : SU2Group), 0 ≤ wilsonP χ β p u := fun _ _ ↦ (Real.exp_pos _).le
  have hρ : Continuous (spatW SU2Group (wilsonP χ β) : (Link3D M → SU2Group) → ℝ) :=
    continuous_spatW SU2Group hw
  have hcLd : Continuous fun V : Link3D M → SU2Group ↦ layerOf SU2Group M (wilsonP χ β) V V :=
    continuous_diag (D := layerOf SU2Group M (wilsonP χ β)) (continuous_layerOf SU2Group hw)
  rw [halfTotal_eq_integral_spatW SU2Group hw0]
  unfold remK
  exact wint_div_sub_one_add_sum (sliceHaar3D SU2Group M) hρ hcLd
    (vacLevel SU2Group M (wilsonP χ β)) (fun i ↦ spinLevel 1 β ^ (g i).length)
    fun i ↦ continuous_walkChar (g i)

/-! ## Section 4. The weld on a slice -/

/-- **The weld.** For `β ≥ 0` and a finite family of closed walks with different links, not
empty, of which every two differ by a link: from a ceiling `(1 + U) C q` of the trace of one
step, a ceiling `P q⁴` of the sum over the pairs and a floor `Lw q` of the second moments of
the family, `kernelSq q² − 2 halfImageSq q + t² ≤ (C q²)² (sqrt P + (U − Lw))²`. -/
theorem centred_le_of_trace_pairs_floor {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι]
    (g : ι → List (Link3D M × Bool)) (a : ι → Site3D M)
    (hch : ∀ i, Chained (a i) (g i) (a i))
    (hnd : ∀ i, ((g i).map Prod.fst).Nodup) (hne : ∀ i, g i ≠ [])
    (hdiff : ∀ i j, i ≠ j →
      ∃ e, (e ∈ (g i).map Prod.fst ∧ e ∉ (g j).map Prod.fst) ∨
        (e ∈ (g j).map Prod.fst ∧ e ∉ (g i).map Prod.fst))
    {U P Lw : ℝ} (hP0 : 0 ≤ P)
    (hU : ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V ∂μS ≤
      (1 + U) * (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)))
    (hP : ∑ i, ∑ j, spinLevel 1 β ^ (g i).length * spinLevel 1 β ^ (g j).length *
        (halfTotal SU2Group M (wilsonP χ β) *
            wint μS (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g j) V)) -
          wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g i) V)) *
            wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g j) V))) ^ 2 ≤
      P * halfTotal SU2Group M (wilsonP χ β) ^ 4)
    (hL : Lw * halfTotal SU2Group M (wilsonP χ β) ≤
      ∑ i, spinLevel 1 β ^ (g i).length *
        wint μS (spatW SU2Group (wilsonP χ β))
          (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g i) V))) :
    kernelSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)) +
        kernelForm SU2Group M (wilsonP χ β) (halfOf SU2Group (wilsonP χ β)) ^ 2 ≤
      (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2 *
        (Real.sqrt P + (U - Lw)) ^ 2 := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun _ ↦ continuous_weight β
  have hw0 : ∀ p (u : SU2Group), 0 ≤ wilsonP χ β p u := fun _ _ ↦ (Real.exp_pos _).le
  have hC : 0 < vacLevel SU2Group M (wilsonP χ β) := vacLevel_wilsonP_pos β
  have hq : 0 < halfTotal SU2Group M (wilsonP χ β) := halfTotal_wilsonP_pos β
  have hρ0 : ∀ V : Link3D M → SU2Group, 0 ≤ spatW SU2Group (wilsonP χ β) V := fun V ↦
    spatW_nonneg SU2Group hw0 V
  have hone : wint μS (spatW SU2Group (wilsonP χ β)) (fun _ ↦ (1 : ℝ)) = halfTotal SU2Group M
      (wilsonP χ β) := by
    rw [wint_one, halfTotal_eq_integral_spatW SU2Group hw0]
  have hΔp : ∀ f : (Link3D M → SU2Group) → ℝ, Continuous f →
      0 ≤ ∫ V, f V * ∫ W, remK β g V W * f W ∂μS ∂μS := fun f hf ↦
    remK_posForm hβ g a hch hnd hne hdiff hf
  -- the weld of the square mean of a remainder of positive type
  have hmain := centred_le_of_expansion_posType SU2Group hw hw0 (vacLevel SU2Group M (wilsonP χ β))
    (optCoef β g) (optFn g) (continuous_optFn g) (remK β g) (continuous_remK β g)
    (remK_comm β g) hΔp (layerOf_eq_optSum β g)
  rw [pairs_optSum β g _ _ hone] at hmain
  -- the sum over the pairs
  have hxle : Real.sqrt (∑ i, ∑ j, spinLevel 1 β ^ (g i).length * spinLevel 1 β ^ (g j).length *
      (halfTotal SU2Group M (wilsonP χ β) *
          wint μS (spatW SU2Group (wilsonP χ β))
            (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g j) V)) -
        wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g i) V)) *
          wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g j) V))) ^ 2) ≤
      Real.sqrt P * halfTotal SU2Group M (wilsonP χ β) ^ 2 := by
    have e : Real.sqrt P * halfTotal SU2Group M (wilsonP χ β) ^ 2 =
        Real.sqrt (P * halfTotal SU2Group M (wilsonP χ β) ^ 4) := by
      rw [Real.sqrt_mul hP0,
        show halfTotal SU2Group M (wilsonP χ β) ^ 4 = (halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2
            by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rw [e]
    exact Real.sqrt_le_sqrt hP
  -- the mean of the diagonal of the remainder
  have hdiag0 : ∀ V, 0 ≤ remK β g V V := fun V ↦ by
    have : (sliceHaar3D SU2Group M).IsOpenPosMeasure := by
      unfold sliceHaar3D
      infer_instance
    exact posType_diag_nonneg (sliceHaar3D SU2Group M) (continuous_remK β g) (remK_comm β g)
      hΔp V
  have hy0 : 0 ≤ halfTotal SU2Group M (wilsonP χ β) *
      wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ remK β g V V) := by
    refine mul_nonneg hq.le ?_
    unfold wint
    exact integral_nonneg fun V ↦ mul_nonneg (hρ0 V) (hdiag0 V)
  have hyle : halfTotal SU2Group M (wilsonP χ β) *
      wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ remK β g V V) ≤
      (U - Lw) * halfTotal SU2Group M (wilsonP χ β) ^ 2 := by
    have h1 : (vacLevel SU2Group M (wilsonP χ β))⁻¹ *
        (∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V ∂μS) ≤
        (1 + U) * halfTotal SU2Group M (wilsonP χ β) := by
      have h2 := mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hC.le)
      have e : (vacLevel SU2Group M (wilsonP χ β))⁻¹ * ((1 + U) * (vacLevel SU2Group M (wilsonP χ
          β) * halfTotal SU2Group M (wilsonP χ β))) =
          (1 + U) * halfTotal SU2Group M (wilsonP χ β) := by
        rw [← mul_assoc, mul_comm _ (1 + U), mul_assoc, ← mul_assoc _ (vacLevel SU2Group M (wilsonP
            χ β)),
          inv_mul_cancel₀ hC.ne', one_mul]
      rw [e] at h2
      exact h2
    have h3 : wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ remK β g V V) ≤
        (U - Lw) * halfTotal SU2Group M (wilsonP χ β) := by
      rw [wint_remK_diag β g]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hq.le
    have e : halfTotal SU2Group M (wilsonP χ β) * ((U - Lw) * halfTotal SU2Group M (wilsonP χ β)) =
        (U - Lw) * halfTotal SU2Group M (wilsonP χ β) ^ 2 := by ring
    rw [e] at h4
    exact h4
  -- the end
  have hsq := sq_add_le_of_le (Real.sqrt_nonneg _) hy0 hxle hyle
  have e : (Real.sqrt P * halfTotal SU2Group M (wilsonP χ β) ^ 2 + (U - Lw) * halfTotal SU2Group M
      (wilsonP χ β) ^ 2) ^ 2 =
      (halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2 * (Real.sqrt P + (U - Lw)) ^ 2 := by ring
  rw [e] at hsq
  have hfin := hmain.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg (vacLevel SU2Group M (wilsonP
      χ β))))
  have e2 : (vacLevel SU2Group M (wilsonP χ β)) ^ 2 * ((halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2
      * (Real.sqrt P + (U - Lw)) ^ 2) =
      (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2 * (Real.sqrt
          P + (U - Lw)) ^ 2 := by ring
  rw [e2] at hfin
  exact hfin

/-- **The weld with a bar.** Under the hypotheses of `centred_le_of_trace_pairs_floor`, if
`(sqrt P + (U − Lw))² < ε` the centred condition holds at the bar `ε`. -/
theorem centred_lt_of_trace_pairs_floor {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι]
    (g : ι → List (Link3D M × Bool)) (a : ι → Site3D M)
    (hch : ∀ i, Chained (a i) (g i) (a i))
    (hnd : ∀ i, ((g i).map Prod.fst).Nodup) (hne : ∀ i, g i ≠ [])
    (hdiff : ∀ i j, i ≠ j →
      ∃ e, (e ∈ (g i).map Prod.fst ∧ e ∉ (g j).map Prod.fst) ∨
        (e ∈ (g j).map Prod.fst ∧ e ∉ (g i).map Prod.fst))
    {ε : ℝ}
    {U P Lw : ℝ} (hP0 : 0 ≤ P)
    (hU : ∫ V, spatW SU2Group (wilsonP χ β) V * layerOf SU2Group M (wilsonP χ β) V V ∂μS ≤
      (1 + U) * (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)))
    (hP : ∑ i, ∑ j, spinLevel 1 β ^ (g i).length * spinLevel 1 β ^ (g j).length *
        (halfTotal SU2Group M (wilsonP χ β) *
            wint μS (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g j) V)) -
          wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g i) V)) *
            wint μS (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g j) V))) ^ 2 ≤
      P * halfTotal SU2Group M (wilsonP χ β) ^ 4)
    (hL : Lw * halfTotal SU2Group M (wilsonP χ β) ≤
      ∑ i, spinLevel 1 β ^ (g i).length *
        wint μS (spatW SU2Group (wilsonP χ β))
          (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g i) V)))
    (hnum : (Real.sqrt P + (U - Lw)) ^ 2 < ε) :
    kernelSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2 -
        2 * (halfImageSq SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β)) +
        kernelForm SU2Group M (wilsonP χ β) (halfOf SU2Group (wilsonP χ β)) ^ 2 <
      ε * (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2 := by
  have hle := centred_le_of_trace_pairs_floor hβ g a hch hnd hne hdiff hP0 hU hP hL
  have hC : 0 < vacLevel SU2Group M (wilsonP χ β) := vacLevel_wilsonP_pos β
  have hq : 0 < halfTotal SU2Group M (wilsonP χ β) := halfTotal_wilsonP_pos β
  have hpos : 0 < (vacLevel SU2Group M (wilsonP χ β) * halfTotal SU2Group M (wilsonP χ β) ^ 2) ^ 2
      := by positivity
  have h2 := mul_lt_mul_of_pos_left hnum hpos
  rw [mul_comm ε]
  exact lt_of_le_of_lt hle h2

end Slice

/-! ## Section 5. The first rung of SU(2) from the pieces -/

/-- **The first rung of SU(2) from the start `1/10`, from the trace of one step, the pairs and
the floor of an index set.** On the slice `4³`, for a finite family of closed walks with
different links, not empty, of which every two differ by a link: if for every `β` between
`0.32956` and `0.32957` there are numbers `U, P, Lw` with `P ≥ 0`, the trace of one step at
most `(1 + U) C q`, the sum over the pairs at most `P q⁴`, the second moments of the family at
least `Lw q` and `(sqrt P + (U − Lw))² < 49 / 2000`, then the coupling
`x₁ = carrierTwoLoopStep (1/10)` has a cold box, and there is a base side `M₁ > 0` such that for
every `M ≥ M₁` the box of the side `M` at `1/10` reads at most `1 / 700` and
`A(x₁; 2M) ≤ A(1/10; M) + 1 / 700`. -/
theorem su2_first_rung_from_tenth_of_pieces {ι : Type*} [Fintype ι]
    (g : ι → List (Link3D (fun _ : Fin 3 ↦ 2 * 2) × Bool)) (a : ι → Site3D (fun _ : Fin 3 ↦ 2 * 2))
    (hch : ∀ i, Chained (a i) (g i) (a i))
    (hnd : ∀ i, ((g i).map Prod.fst).Nodup) (hne : ∀ i, g i ≠ [])
    (hdiff : ∀ i j, i ≠ j →
      ∃ e, (e ∈ (g i).map Prod.fst ∧ e ∉ (g j).map Prod.fst) ∨
        (e ∈ (g j).map Prod.fst ∧ e ∉ (g i).map Prod.fst))
    (h : ∀ β : ℝ, 32956 / 100000 ≤ β → β ≤ 32957 / 100000 →
      ∃ U P Lw : ℝ, 0 ≤ P ∧
        (∫ V, spatW SU2Group (wilsonP χ β) V *
            layerOf SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) V V
              ∂(sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2)) ≤
          (1 + U) * (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β))) ∧
        (∑ i, ∑ j, spinLevel 1 β ^ (g i).length * spinLevel 1 β ^ (g j).length *
            (halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) *
                wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
                  (spatW SU2Group (wilsonP χ β))
                  (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g j) V)) -
              wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
                  (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g i) V)) *
                wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
                  (spatW SU2Group (wilsonP χ β)) (fun V ↦ χ (walkVal (g j) V))) ^ 2 ≤
          P * halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) ^ 4) ∧
        (Lw * halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) (wilsonP χ β) ≤
          ∑ i, spinLevel 1 β ^ (g i).length *
            wint (sliceHaar3D SU2Group (fun _ : Fin 3 ↦ 2 * 2))
              (spatW SU2Group (wilsonP χ β))
              (fun V ↦ χ (walkVal (g i) V) * χ (walkVal (g i) V))) ∧
        (Real.sqrt P + (U - Lw)) ^ 2 < 49 / 2000) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) (1 / 10)) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq (1 / 10) M + 1 / 700 := by
  refine su2_first_rung_from_tenth_of_centred_bar fun β h1 h2 w hw ↦ ?_
  have hrep : (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
      su2_carrier_faithful).rep = su2FundRep := rfl
  rw [hrep] at hw
  subst hw
  obtain ⟨U, P, Lw, hP0, hU, hP, hL, hnum⟩ := h β h1 h2
  have hβ : (0 : ℝ) ≤ β := le_trans (by norm_num) h1
  exact centred_lt_of_trace_pairs_floor hβ g a hch hnd hne hdiff hP0 hU hP hL hnum

end

end Aperanton.CentredConditionFromTheTraceThePairsAndTheFloor4D
