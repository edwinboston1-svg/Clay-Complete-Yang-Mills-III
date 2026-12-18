/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
import Aperanton.CentreFluxSwapSplit4D
import Aperanton.DressedBlockedTheory4D

/-!
# The step along the tilt from the coarse weight read on the fine box to the fine weight

The path block map reads a configuration of a fine box on the coarse box of half the sides: the
coarse link reads the product of the two fine links of its direction that leave the doubled
site. Wilson's weight of the coarse box at a setting `b`, read through this map, is a weight on
the FINE box. Its total is the total of the coarse box, so the comparison of the coarse boxes
is the comparison of two weights on the fine boxes, and the step between a coarse and a fine
setting is a tilt on the fine boxes with an explicit energy and no block kernel.

## What is proved

* **The image of the product Haar measure under the path block map is the product Haar measure
  of the coarse box** (`map_pathBlockConf_linkHaar4D`, `integral_comp_pathBlockConf`), for every
  fine box with the doubled sides. The two fine links of a coarse link are distinct links, and
  no fine link serves two coarse links (`pathFirst_injective`, `pathSecond_ne_pathFirst`); a
  left multiplication of the coarse configuration is the image of a left multiplication of the
  fine one (`liftField`, `pathBlockConf_liftField_mul`), and a left-invariant probability
  measure on a compact group is its Haar measure.
* **The coarse weight read on the fine box** (`coarseRead`, `integral_coarseRead`) has the
  total of the coarse box. With the energy `readEnergy`, Wilson's action of the fine box at `β`
  less Wilson's action of the coarse box at `b` read on the fine box,
  `exp (readEnergy) · coarseRead` is Wilson's weight of the fine box at `β`
  (`exp_readEnergy_mul_coarseRead`, `integral_exp_readEnergy_mul_coarseRead`).
* **The comparison along the tilt** (`readDefect`, `readShift`, `hasDerivAt_readDefect`,
  `readDefect_zero`, `readDefect_one`). For the half and the full box of a side `N`, the
  comparison `D(t)` of the weights `coarseRead · exp (t · readEnergy)` on the two fine boxes is
  `A(b; N)` at `t = 0` and `A(β; 2N)` at `t = 1`, exactly, and its derivative is the shift of
  the mean of the energy between the two tilted fine boxes. At every tilt the weight is the
  exponential of `t β` times the sum over the fine squares plus `(1 - t) b` times the sum over
  the coarse squares read on the fine box.
* **The two laws** (`one_sub_exp_neg_swapDefect4D_le_mul_exp_of_readShift`,
  `one_sub_exp_neg_swapDefect4D_le_rpow_of_readShift`, `swapDefect4D_le_of_readShift`): from
  the shift at most `Λ (exp D - 1)` on `[0, 1]`,
  `1 - exp (-A(β; 2N)) ≤ (1 - exp (-A(b; N))) exp Λ`; from the shift at most `κ relRate D` at the
  tilts of `[0, 1)` where `D > 0` and `1 - exp (-D) ≤ ū`, `1 - exp (-A(β; 2N)) ≤ w ^ exp (-κ')`;
  and `A(β; 2N) ≤ 1/45` where `A(b; N) ≤ w` and `w ^ exp (-κ') ≤ 1/46`.
* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_readShift_where_cold_at_a_depth`). For
  every compact connected simple Lie group: cold boxes at unbounded couplings, the mass gap
  `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and the divergence
  of those couplings, where at every coupling `β_f` and every side there is a colder coupling
  `β_c ≤ β_f - Δ` such that, if the box of the side `2K`, `K = 2 ^ J N · N`, at `β_c` is at most
  `deepBar (J N + 1)`, the shift of the mean of the energy along the tilt from the coarse weight
  at `β_c` read on the boxes of the side `4K` to the fine weight at `β_f` is at most `κ` times
  the relative size of the tilted comparison, `exp κ < 2 ^ J N + 1`. No block kernel, no
  remainder and no constant stands in the hypothesis.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
  (relRate le_of_one_sub_exp_neg_le_one_div_46 deepBar_succ_rpow_le)
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (val_dblSite4D dblSite4D_injective)
open Aperanton.CentreFluxSwapSplit4D (measurePreserving_link_mul)
open Aperanton.DressedBlockedTheory4D (boxHalf4D_double_eq boxFull4D_double_eq)

noncomputable section

/-! ## Part 1. The two fine links of a coarse link -/

section Links

/-- The first fine link of a coarse link: the link of its direction at the doubled site. -/
def pathFirst {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) : Link4D Nf :=
  (dblSite4D ℓ.1, ℓ.2)

/-- The second fine link of a coarse link: the link of its direction one step further. -/
def pathSecond {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) : Link4D Nf :=
  (shiftSite4D (dblSite4D ℓ.1) ℓ.2, ℓ.2)

/-- The path block map at a coarse link is the product of its two fine links. -/
lemma pathBlockConf_apply {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (U : Link4D Nf → G)
    (ℓ : Link4D Nc) :
    pathBlockConf G U ℓ = U (pathFirst ℓ) * U (pathSecond ℓ) := rfl

/-- Distinct coarse links have distinct first fine links. -/
lemma pathFirst_injective {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Function.Injective (pathFirst (Nc := Nc) (Nf := Nf)) := by
  intro ℓ ℓ' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  exact Prod.ext (dblSite4D_injective hNf h1) h2

/-- The coordinate of a shifted site in the direction of the shift, modulo two. -/
private lemma val_shift_self_mod_two {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf) (μ : Fin 4) :
    ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  have hs : (shiftSite4D x μ) μ = x μ + 1 := by
    unfold shiftSite4D
    exact Function.update_self _ _ _
  rw [hs, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

/-- No second fine link of a coarse link is the first fine link of a coarse link. -/
lemma pathSecond_ne_pathFirst {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ ℓ' : Link4D Nc) :
    pathSecond (Nf := Nf) ℓ ≠ pathFirst ℓ' := by
  intro h
  have h1 : shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2 = dblSite4D ℓ'.1 := congrArg Prod.fst h
  have hL : ((shiftSite4D (dblSite4D (Nf := Nf) ℓ.1) ℓ.2) ℓ.2).val % 2 = 1 := by
    rw [val_shift_self_mod_two hNf, val_dblSite4D hNf]
    omega
  have hR : ((dblSite4D (Nf := Nf) ℓ'.1) ℓ.2).val % 2 = 0 := by
    rw [val_dblSite4D hNf]
    omega
  rw [h1] at hL
  omega

/-- The fine field that is `g` at the first fine link of each coarse link and `1` at every
    other fine link. -/
def liftField {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (g : Link4D Nc → G) : Link4D Nf → G :=
  Function.extend (pathFirst (Nc := Nc) (Nf := Nf)) g 1

lemma liftField_pathFirst {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Link4D Nc → G) (ℓ : Link4D Nc) :
    liftField (Nf := Nf) g (pathFirst ℓ) = g ℓ :=
  (pathFirst_injective hNf).extend_apply g 1 ℓ

lemma liftField_pathSecond {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Link4D Nc → G) (ℓ : Link4D Nc) :
    liftField (Nf := Nf) g (pathSecond ℓ) = 1 := by
  have hne : ¬∃ ℓ' : Link4D Nc, pathFirst (Nf := Nf) ℓ' = pathSecond ℓ := by
    rintro ⟨ℓ', h⟩
    exact pathSecond_ne_pathFirst hNf ℓ ℓ' h.symm
  unfold liftField
  rw [Function.extend_apply' _ _ _ hne]
  rfl

/-- **A left multiplication of the coarse configuration is the image of a left multiplication
    of the fine one.** -/
lemma pathBlockConf_liftField_mul {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Link4D Nc → G)
    (U : Link4D Nf → G) :
    pathBlockConf G (Nc := Nc) (liftField g * U) = g * pathBlockConf G U := by
  funext ℓ
  simp only [pathBlockConf_apply, Pi.mul_apply, liftField_pathFirst hNf, liftField_pathSecond hNf,
    one_mul, mul_assoc]

end Links

/-! ## Part 2. The coarse weight read on the fine box, and the image of the Haar measure -/

section Read

variable (G : Type*) [Group G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}

/-- Wilson's weight of the coarse box at the setting `b`, read on the fine box through the path
    block map. -/
def coarseRead (s : G → ℝ) (b : ℝ) (U : Link4D Nf → G) : ℝ :=
  wilsonBoltzmann4D s b (pathBlockConf G (Nf := Nf) (Nc := Nc) U)

/-- The energy of the tilt: Wilson's action of the fine box at `β` less Wilson's action of the
    coarse box at `b` read on the fine box. -/
def readEnergy [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (b β : ℝ) (U : Link4D Nf → G) : ℝ :=
  wilsonAction4D s β U - wilsonAction4D s b (pathBlockConf G (Nf := Nf) (Nc := Nc) U)

lemma coarseRead_pos (s : G → ℝ) (b : ℝ) (U : Link4D Nf → G) : 0 < coarseRead G Nc s b U :=
  wilsonBoltzmann4D_pos s b _

/-- The exponential of the energy times the coarse weight read on the fine box is Wilson's
    weight of the fine box. -/
lemma exp_readEnergy_mul_coarseRead [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (b β : ℝ)
    (U : Link4D Nf → G) :
    Real.exp (readEnergy G Nc s b β U) * coarseRead G Nc s b U = wilsonBoltzmann4D s β U := by
  unfold readEnergy coarseRead wilsonBoltzmann4D
  rw [← Real.exp_add]
  congr 1
  ring

/-- At the tilt `t` the weight is the exponential of Wilson's action of the fine box at `t β`
    plus Wilson's action of the coarse box at `(1 - t) b` read on the fine box. -/
lemma exp_tilt_readEnergy_mul_coarseRead [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (b β t : ℝ)
    (U : Link4D Nf → G) :
    Real.exp (t * readEnergy G Nc s b β U) * coarseRead G Nc s b U =
      Real.exp (wilsonAction4D s (t * β) U +
        wilsonAction4D s ((1 - t) * b) (pathBlockConf G (Nf := Nf) (Nc := Nc) U)) := by
  unfold readEnergy coarseRead wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add]
  congr 1
  ring

end Read

section ReadContinuity

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}

lemma continuous_coarseRead {s : G → ℝ} (hs : Continuous s) (b : ℝ) :
    Continuous (coarseRead G Nc (Nf := Nf) s b) := by
  have h : Continuous fun U : Link4D Nf → G ↦
      wilsonBoltzmann4D s b (pathBlockConf G (Nf := Nf) (Nc := Nc) U) :=
    (continuous_wilsonBoltzmann4D G hs b).comp (continuous_pathBlockConf G)
  exact h

lemma continuous_readEnergy [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (b β : ℝ) :
    Continuous (readEnergy G Nc (Nf := Nf) s b β) := by
  have h : Continuous fun U : Link4D Nf → G ↦
      wilsonAction4D s β U - wilsonAction4D s b (pathBlockConf G (Nf := Nf) (Nc := Nc) U) :=
    (continuous_wilsonAction4D_eff G hs β).sub
      ((continuous_wilsonAction4D_eff G hs b).comp (continuous_pathBlockConf G))
  exact h

end ReadContinuity

section Decimation

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **The image of the product Haar measure of the fine box under the path block map is the
    product Haar measure of the coarse box.** -/
theorem map_pathBlockConf_linkHaar4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Measure.map (pathBlockConf G (Nf := Nf) (Nc := Nc)) (linkHaar4D G Nf) =
      linkHaar4D G Nc := by
  have hB : Measurable (pathBlockConf G (Nf := Nf) (Nc := Nc)) :=
    (continuous_pathBlockConf G).measurable
  have hprob : IsProbabilityMeasure
      (Measure.map (pathBlockConf G (Nf := Nf) (Nc := Nc)) (linkHaar4D G Nf)) :=
    ⟨by rw [Measure.map_apply hB MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : Measure.IsMulLeftInvariant
      (Measure.map (pathBlockConf G (Nf := Nf) (Nc := Nc)) (linkHaar4D G Nf)) := by
    refine ⟨fun g ↦ ?_⟩
    have hcomm : (fun V : Link4D Nc → G ↦ g * V) ∘ pathBlockConf G (Nf := Nf) (Nc := Nc) =
        pathBlockConf G (Nf := Nf) (Nc := Nc) ∘
          fun U : Link4D Nf → G ↦ liftField (Nf := Nf) g * U := by
      funext U
      exact (pathBlockConf_liftField_mul hNf g U).symm
    rw [Measure.map_map (measurePreserving_link_mul G g).measurable hB, hcomm,
      ← Measure.map_map hB (measurePreserving_link_mul G (liftField (Nf := Nf) g)).measurable,
      (measurePreserving_link_mul G (liftField (Nf := Nf) g)).map_eq]
  have hinv' : Measure.IsMulLeftInvariant (linkHaar4D G Nc) :=
    ⟨fun g ↦ (measurePreserving_link_mul G g).map_eq⟩
  have e1 := eq_probHaar_of_isMulLeftInvariant_prob (Link4D Nc → G)
    (Measure.map (pathBlockConf G (Nf := Nf) (Nc := Nc)) (linkHaar4D G Nf))
  have e2 := eq_probHaar_of_isMulLeftInvariant_prob (Link4D Nc → G) (linkHaar4D G Nc)
  exact e1.trans e2.symm

omit [T2Space G] in
/-- **The integral over the fine box of a function of the coarse configuration read through the
    path block map is its integral over the coarse box.** -/
theorem integral_comp_pathBlockConf {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {F : (Link4D Nc → G) → ℝ}
    (hF : Continuous F) :
    ∫ U : Link4D Nf → G, F (pathBlockConf G U) ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G, F V ∂(linkHaar4D G Nc) := by
  have hB : Measurable (pathBlockConf G (Nf := Nf) (Nc := Nc)) :=
    (continuous_pathBlockConf G).measurable
  rw [← map_pathBlockConf_linkHaar4D G hNf]
  exact (integral_map hB.aemeasurable hF.aestronglyMeasurable).symm

omit [T2Space G] in
/-- **The coarse weight read on the fine box has the total of the coarse box.** -/
theorem integral_coarseRead (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (b : ℝ) :
    ∫ U : Link4D Nf → G, coarseRead G Nc s b U ∂(linkHaar4D G Nf) =
      wilsonPartition4D G s b Nc := by
  unfold coarseRead wilsonPartition4D
  exact integral_comp_pathBlockConf G hNf (continuous_wilsonBoltzmann4D G hs b)

omit [T2Space G] [SecondCountableTopology G] in
/-- The coarse weight read on the fine box, tilted fully by the energy, has the total of the
    fine box. -/
theorem integral_exp_readEnergy_mul_coarseRead (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (b β : ℝ) :
    ∫ U : Link4D Nf → G, Real.exp (readEnergy G Nc s b β U) * coarseRead G Nc s b U
      ∂(linkHaar4D G Nf) = wilsonPartition4D G s β Nf := by
  unfold wilsonPartition4D
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦
    exp_readEnergy_mul_coarseRead G Nc s b β U)

end Decimation

/-! ## Part 3. The comparison along the tilt on the half and the full box -/

section Tilt

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The comparison along the tilt from the coarse weight at `b` read on the two fine boxes of
    the side `2N` to Wilson's weight of those boxes at `β`. -/
def readDefect (s : G → ℝ) (b β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  envDefect G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
    (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β)
    (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)
    (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) t

/-- The shift of the mean of the energy between the two tilted fine boxes: twice its tilted
    mean on the half box less its tilted mean on the full box. -/
def readShift (s : G → ℝ) (b β : ℝ) (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  2 * tiltMean G (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b)
      (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β) t -
    tiltMean G (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b)
      (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) t

/-- The weights and the energies of the two boxes: they are continuous, the weights are
    nonnegative, and their integrals are positive. -/
private lemma read_pair_facts {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N] :
    Continuous (coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxHalf4D N) (Nf := boxHalf4D (2 * N)) s b U
        ∂(linkHaar4D G (boxHalf4D (2 * N)))) ∧
      Continuous (coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b) ∧
      Continuous (readEnergy G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b β) ∧
      (∀ U, 0 ≤ coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U) ∧
      (0 < ∫ U, coarseRead G (boxFull4D N) (Nf := boxFull4D (2 * N)) s b U
        ∂(linkHaar4D G (boxFull4D (2 * N)))) := by
  refine ⟨continuous_coarseRead G (boxHalf4D N) hs b,
    continuous_readEnergy G (boxHalf4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxHalf4D N) s b U).le, ?_,
    continuous_coarseRead G (boxFull4D N) hs b,
    continuous_readEnergy G (boxFull4D N) hs b β,
    fun U ↦ (coarseRead_pos G (boxFull4D N) s b U).le, ?_⟩
  · rw [integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxHalf4D N)
  · rw [integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
    exact wilsonPartition4D_pos G hs b (boxFull4D N)

/-- **The derivative of the comparison along the tilt is the shift of the mean of the energy
    between the two tilted fine boxes.** -/
theorem hasDerivAt_readDefect {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ) [NeZero N]
    (t : ℝ) : HasDerivAt (readDefect G s b β N) (readShift G s b β N t) t := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  exact hasDerivAt_envDefect G hCh hXh hCh0 hZh hCf hXf hCf0 hZf t

/-- **At tilt zero the comparison is the comparison of the coarse boxes at `b`.** -/
theorem readDefect_zero {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : 0 ≤ b) (β : ℝ) (N : ℕ)
    [NeZero N] : readDefect G s b β N 0 = swapDefect4D G s b N := by
  unfold readDefect
  rw [envDefect_zero, integral_coarseRead G (boxHalf4D N) (boxHalf4D_double_eq N) hs b,
    integral_coarseRead G (boxFull4D N) (boxFull4D_double_eq N) hs b]
  exact (swapDefect4D_eq_logs (G := G) s hb N).symm

/-- **At tilt one the comparison is the comparison of the fine boxes at `β`.** -/
theorem readDefect_one (s : G → ℝ) (b : ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    readDefect G s b β N 1 = swapDefect4D G s β (2 * N) := by
  unfold readDefect
  rw [envDefect_one, integral_exp_readEnergy_mul_coarseRead G (boxHalf4D N) s b β,
    integral_exp_readEnergy_mul_coarseRead G (boxFull4D N) s b β]
  exact (swapDefect4D_eq_logs (G := G) s hβ (2 * N)).symm

/-- **The first-order law of the step, with no kernel.** If at every tilt of `[0, 1]` the shift
    of the mean of the energy between the two tilted fine boxes is at most `Λ (exp D - 1)`, `D`
    the comparison along the tilt, then

    `1 - exp (-A(β; 2N)) ≤ (1 - exp (-A(b; N))) exp Λ`. -/
theorem one_sub_exp_neg_swapDefect4D_le_mul_exp_of_readShift {s : G → ℝ} (hs : Continuous s)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {Λ : ℝ}
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      readShift G s b β N t ≤ Λ * (Real.exp (readDefect G s b β N t) - 1)) :
    1 - Real.exp (-swapDefect4D G s β (2 * N)) ≤
      (1 - Real.exp (-swapDefect4D G s b N)) * Real.exp Λ := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  have key := one_sub_exp_neg_envDefect_le_mul_exp G hCh hXh hCh0 hZh hCf hXf hCf0 hZf hbd
  have e0 := readDefect_zero G hs hb β N
  have e1 := readDefect_one G s b hβ N
  unfold readDefect at e0 e1
  rw [e0, e1] at key
  exact key

/-- **The relative law of the step, with no kernel.** Let `1 - exp (-A(b; N)) ≤ w`,
    `0 < w < 1`, `κ < κ'`, `0 ≤ κ'` and `w ^ exp (-κ') ≤ ū`. If at every tilt of `[0, 1)` where
    the comparison `D` along the tilt is positive and `1 - exp (-D) ≤ ū` the shift of the mean of
    the energy between the two tilted fine boxes is at most `κ relRate D`, then

    `1 - exp (-A(β; 2N)) ≤ w ^ exp (-κ')`. -/
theorem one_sub_exp_neg_swapDefect4D_le_rpow_of_readShift {s : G → ℝ} (hs : Continuous s)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w κ κ' ū : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-swapDefect4D G s b N) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hū : w ^ Real.exp (-κ') ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < readDefect G s b β N t →
      1 - Real.exp (-readDefect G s b β N t) ≤ ū →
      readShift G s b β N t ≤ κ * relRate (readDefect G s b β N t)) :
    1 - Real.exp (-swapDefect4D G s β (2 * N)) ≤ w ^ Real.exp (-κ') := by
  obtain ⟨hCh, hXh, hCh0, hZh, hCf, hXf, hCf0, hZf⟩ := read_pair_facts G hs b β N
  have h0' : 1 - Real.exp (-readDefect G s b β N 0) ≤ w := by
    rw [readDefect_zero G hs hb β N]
    exact h0
  have key := one_sub_exp_neg_envDefect_le_rpow G hCh hXh hCh0 hZh hCf hXf hCf0 hZf hw0 hw1
    h0' hκ hκ' hū h
  have e1 := readDefect_one G s b hβ N
  unfold readDefect at e1
  rw [e1] at key
  exact key

/-- **The step to the bar, with no kernel.** Let `A(b; N) ≤ w`, `0 < w < 1`, `κ < κ'`,
    `0 ≤ κ'` and `w ^ exp (-κ') ≤ 1/46`. If at every tilt of `[0, 1)` where the comparison `D`
    along the tilt is positive and `1 - exp (-D) ≤ 1/46` the shift of the mean of the energy
    between the two tilted fine boxes is at most `κ relRate D`, then `A(β; 2N) ≤ 1/45`. -/
theorem swapDefect4D_le_of_readShift {s : G → ℝ} (hs : Continuous s) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w κ κ' : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hcold : swapDefect4D G s b N ≤ w) (hκ : κ < κ') (hκ' : 0 ≤ κ')
    (hbud : w ^ Real.exp (-κ') ≤ 1 / 46)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < readDefect G s b β N t →
      1 - Real.exp (-readDefect G s b β N t) ≤ 1 / 46 →
      readShift G s b β N t ≤ κ * relRate (readDefect G s b β N t)) :
    swapDefect4D G s β (2 * N) ≤ 1 / 45 := by
  have hc : 1 - Real.exp (-swapDefect4D G s b N) ≤ w := by
    have := Real.add_one_le_exp (-swapDefect4D G s b N)
    linarith
  have key := one_sub_exp_neg_swapDefect4D_le_rpow_of_readShift G hs hb hβ N hw0 hw1 hc hκ hκ'
    hbud h
  exact le_of_one_sub_exp_neg_le_one_div_46 (le_trans key hbud)

end Tilt

/-! ## Part 4. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from a relative bound of the shift of the mean along the tilt from the coarse
    weight read on the fine boxes to the fine weight, asked where the colder box is deep cold.**
    Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a
    spacing, `Δ > 0` a shift and `J` any function of the side, `K = 2 ^ J N · N`. Suppose that
    for every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a
    coupling `β_c` of `[0, β_f - Δ]` such that, if the box of the side `2K` at `β_c` is at most
    `deepBar (J N + 1)`, there is a rate `κ ≥ 0` with `exp κ < 2 ^ J N + 1` and, at every tilt of
    `[0, 1)` where the comparison `D` along the tilt from the coarse weight at `β_c` read on the
    boxes of the side `4K` to Wilson's weight of those boxes at `β_f` is positive and
    `1 - exp (-D) ≤ 1/46`, the shift of the mean of the energy between the two tilted boxes is
    at most `κ relRate D`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readShift_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ κ : ℝ, 0 ≤ κ ∧ Real.exp κ < 2 ^ J N + 1 ∧
            ∀ t ∈ Set.Ico (0 : ℝ) 1,
              0 < readDefect G L.carrier.wilsonPlaq β_c β_f (2 * (2 ^ J N * N)) t →
              1 - Real.exp (-readDefect G L.carrier.wilsonPlaq β_c β_f
                (2 * (2 ^ J N * N)) t) ≤ 1 / 46 →
              readShift G L.carrier.wilsonPlaq β_c β_f (2 * (2 ^ J N * N)) t ≤
                κ * relRate (readDefect G L.carrier.wilsonPlaq β_c β_f
                  (2 * (2 ^ J N * N)) t))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_deep_step_below L M ha hΔ J ?_
  intro β_f N hN hβ
  have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  obtain ⟨β_c, h1, h2, hT⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
  obtain ⟨κ, hκ0, hκJ, hrel⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by linarith
  have hpow : (0 : ℝ) < 2 ^ J N + 1 := by positivity
  have hκ'e : Real.exp (Real.log ((2 : ℝ) ^ J N + 1)) = 2 ^ J N + 1 := Real.exp_log hpow
  have hκlt : κ < Real.log ((2 : ℝ) ^ J N + 1) := by
    apply Real.exp_lt_exp.mp
    rw [hκ'e]
    exact hκJ
  have hd0 := deepBar_pos (J N + 1)
  have hd1 : deepBar (J N + 1) < 1 := by
    have := deepBar_le (J N + 1)
    linarith
  have hbud := deepBar_succ_rpow_le (J N) (x := Real.log ((2 : ℝ) ^ J N + 1)) hκ'e.le
  exact swapDefect4D_le_of_readShift G hs h1 hy' (2 * (2 ^ J N * N)) hd0 hd1 hcold hκlt
    (by linarith) hbud hrel

end Simple

end

end Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
