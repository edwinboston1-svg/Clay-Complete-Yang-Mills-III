/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PathHomotopyUniversalCover4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D
import Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
import Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
import Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D

/-!
# The law of the fields of a few sets of links under a potential of link fields near the unit

Namespace `Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D`.

## What it binds

`unitOn` (root 2694): the matrices of a field with a set of links at the unit; `expMove`,
`rightDer`, `rightDers` (roots 2684, 2759): the moves from the right and the derivatives along
them; `logH`, `expH`, `ballH`, `chartRad0` (the module PathHomotopyUniversalCover4D): the logarithm
near the unit of the carrier of a compact connected simple Lie group; `canonicalLieBasis`: the
orthonormal basis of its Lie algebra; `matrixHom` (root 2741); `NearMoves`, `restPot`, `hess`,
`backNum`, `clusterLaw_of_moves`, `nearValues_of_law`, `abs_mean_sub_response_le_of_moves` (the
module PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D) and `ManyFrame`,
`ClusterFrame`, `jointLaw`, `clusterNum` (the module
LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D): clusters with all other variables integrated.

## What it holds

1. A LOGARITHM NEAR THE UNIT (`linkLog`, `LinkChart`, `LinkChart.log_mem`, `LinkChart.ex_inv`,
   `norm_mul_near_le`): measurable coordinates of the elements of a group near the unit and an
   exponential into the group. THE CARRIER OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP HAS ONE
   (`exists_linkChart`).
2. A FEW SETS OF LINKS TAKEN OUT OF A FIELD (`glue`, `glue_own`, `glue_off`): independent links in
   the sets and independent links everywhere else make the independent links of the field
   (`measurePreserving_glue`), also when the other links are moved from the right by a function of
   the fields of the sets (`movedGlue`, `measurePreserving_movedGlue`), and under a weight
   (`linkLaw`, `measurePreserving_jointLaw`).
3. THE LIFTS (`SetFrame`, `movedDir`, `shiftOf`, `moveOf`, `cutTo`, `pointOf`, `nearOn`, `DirOn`,
   with `movedDir_fst`, `movedDir_snd`, `movedDir_own`, `movedDir_off`, `movedDir_mem`,
   `dirOn_movedDir`, `dirOn_moveOf`, `measurable_shiftOf`, `expMove_fst`, `expMove_snd`,
   `expMove_moveOf`, `expMove_movedDir`, `norm_moveOf_le`): the other links near the sets are moved
   by the exponentials of the lifts of the fields of the sets and of the lift of the coarse field.
   `expMove_read`: THE FIELD IS THEN TWO MOVES FROM THE UNIT FIELD, wherever it is near.
4. `farPot`, `FarPart`, `nearMoves_of_links` (with `LinkChart.near_ex`, `near_mul_le`,
   `abs_smul_le`): THE POTENTIAL READ AS TWO MOVES. Links far from the sets are free: they enter
   through one function of the integrated links alone, and so does what the coarse field does with
   the integrated links; the coarse field needs no lift. Near the sets the potential is half of its
   second derivative at the unit field along the lifted coordinates, less a linear form of the
   coarse field, within a third order.
5. THE FRAMES (`measurableSet_nearOn`, `nearOn_ne_zero`, `continuous_held`, `exists_abs_le`,
   `integrableOn_exp_neg`, `manyFrame_links`, `clusterFrame_links`, `moveOf_eq_sum`,
   `mixed_moveOf`, `integrableOn_restPot`, `measurePreserving_shifted`,
   `integral_linkLaw_own`), the rough fields (`rough_le`): the event
   that a set or an integrated link is not near has at most the probability of a rough link near the
   sets; and the number of the density, near one (`abs_clusterNum_sub_one_le`).
6. THE MEANS (`setIntegral_abs_le`, `abs_responseSum_le`, `abs_selfPot_le`, `abs_selfForm_le`).
   `abs_mean_sub_response_of_links`: under the law of all links the mean of ANY bounded measurable
   function of the fields of the sets that does not see the first order is its response to the
   linear form of the coarse field, within `(4 ε³ + 10 η + σ) ∫ |Z| dν + b σ`.
   `nearValues_of_links`: the means of the products of such functions of four sets are near numbers
   of the pair forms and of the responses alone, free of the coarse field.

## From which hypotheses

A compact group with a countable basis, a continuous representation in a complete normed ring, and a
logarithm near the unit; a potential that is a smooth function of the matrices of the coarse and of
the fine links; `Λ` a finite set of links round the sets. Of the potential: it is local at `Λ`
(`FarPart`: the mixed clause of the class of a level, root 2727); at the unit field its slope along
the second move is at most `τ₁` and the mixed second derivative of the lifted coordinates with the
integrated links at most `κ₂` (the lifts are exact: root 2760); at fields within `ϑ` of the unit its
third derivative between directions at the links of `Λ` is at most `K₃`. The law of the links gives
a rough link near the sets the probability `σ` (healing: roots 2738, 2761, 2803).

## The constants at the values the hypotheses force

For a level of sharpness `κ` and near links within `(log κ / κ)^(1/2)` up to a power of `log κ`, the
directions are of this size, `K₃` is `κ` times a power of the number of the links of `Λ`, and `η`
is `κ⁻¹ᐟ²` times such a power: with the diameter of `Λ` a power of `log κ` it is small for large
`κ`. The size of the lattice enters no constant. AGAINST THE QUANTITY IT IS DIVIDED BY: for one set
in the field of a coarse field `n` levels above, `ε` is `4⁻ⁿ` up to a power of `log κ` and the
response is of the order `ε²`: the error `4 ε³` is smaller by `4⁻ⁿ`, and `10 η` by `16ⁿ κ⁻¹ᐟ²`.

## The controls

A coarse field at the unit, `w = 0`: the linear form is zero and the mean of such a function is at
most the errors. A potential that reads each link alone: the lifts and the pair forms are zero and
the sets are independent. No set of links: the glued field is the shifted field itself.

## The row

The two modules on clusters are stated for probability spaces and a potential that is read as two
moves. Here they are read on the links of a lattice: root 2762 has every level of a ladder as the
free energy of a potential of link fields of the levels below it, and the potential of that chain
is a function of matrices of link fields with some links at the unit.

## The field it works towards

The four-point clause of the second premise (`CoverCorrelatorsLayer2AHyp`, root 2718), a lower bound
of the fourth connected function of the rescaled cube fields: `abs_mean_sub_response_of_links` is
the step of the block of a cube field from one level to a coarser one, and `nearValues_of_links` the
four blocks round four places of one level.

## The names it supplies

`linkLog`; `LinkChart`; `LinkChart.log_mem`; `norm_mul_near_le`; `LinkChart.ex_inv`;
`exists_linkChart`; `glue`; `glue_own`; `glue_off`; `measurePreserving_glue`; `linkLaw`;
`movedGlue`; `measurePreserving_movedGlue`; `measurePreserving_jointLaw`; `SetFrame`; `movedDir`;
`shiftOf`; `moveOf`; `cutTo`; `pointOf`; `nearOn`; `DirOn`; `movedDir_fst`; `movedDir_snd`;
`movedDir_own`; `movedDir_off`; `movedDir_mem`; `dirOn_movedDir`; `dirOn_moveOf`;
`measurable_shiftOf`; `expMove_fst`; `expMove_snd`; `expMove_moveOf`; `expMove_movedDir`;
`expMove_read`; `farPot`; `FarPart`; `norm_moveOf_le`; `LinkChart.near_ex`; `near_mul_le`;
`abs_smul_le`; `nearMoves_of_links`; `measurableSet_nearOn`; `nearOn_ne_zero`; `continuous_held`;
`exists_abs_le`; `integrableOn_exp_neg`; `manyFrame_links`; `clusterFrame_links`; `moveOf_eq_sum`;
`mixed_moveOf`; `integrableOn_restPot`; `measurePreserving_shifted`; `integral_linkLaw_own`;
`rough_le`; `abs_clusterNum_sub_one_le`; `abs_responseSum_le`; `setIntegral_abs_le`;
`abs_selfPot_le`; `abs_selfForm_le`; `abs_mean_sub_response_of_links`; `nearValues_of_links`.

## The domain of the statement

1: every compact connected simple Lie group with its carrier. 2 to 6: every compact group with a
countable basis and a representation as named, every finite set of links, every number of sets
(four in `nearValues_of_links`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D

open MeasureTheory
open scoped ContDiff Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.PathHomotopyUniversalCover4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers rightDer_apply)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn continuous_unitOn)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D (expMove)
open Aperanton.FourthCumulantOfWeaklyCoupledClustersIsTheSumOfThreeCyclesOfTheirResponses4D
open Aperanton.LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D
open Aperanton.PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

/-! ## Section 1. A logarithm near the unit -/

section Chart

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] {B : Type*} [Fintype B]

/-- **(1) `linkLog`.** The element of the ring with the coordinates `co g` in a family `T`. -/
def linkLog (T : B → M) (co : B → G → ℝ) (g : G) : M := ∑ β, co β g • T β

/-- **(1) `LinkChart`.** A LOGARITHM NEAR THE UNIT of a group with a representation `ρ` in a normed
    ring: a family `T` in the space `T₀` of directions, measurable coordinates `co` whose
    combination `linkLog` is a logarithm of `ρ g` for every `g` within `ϑ₀` of the unit, and an
    exponential `ex` of the directions into the group. -/
structure LinkChart (ρ : G →* M) (T₀ : Submodule ℝ M) (T : B → M) (co : B → G → ℝ) (ex : M → G)
    (ϑ₀ : ℝ) : Prop where
  /-- the radius is positive -/
  radius_pos : 0 < ϑ₀
  /-- the family lies in the space of directions -/
  basis_mem : ∀ β, T β ∈ T₀
  /-- the coordinates are measurable -/
  co_meas : ∀ β, Measurable (co β)
  /-- the exponential is continuous on the directions -/
  ex_cont : ContinuousOn ex T₀
  /-- it is the exponential -/
  ex_eq : ∀ X ∈ T₀, ρ (ex X) = NormedSpace.exp X
  /-- the combination of the coordinates is a logarithm near the unit -/
  log_eq : ∀ g, ‖ρ g - 1‖ ≤ ϑ₀ → NormedSpace.exp (linkLog T co g) = ρ g
  /-- its size -/
  log_le : ∀ g, ‖ρ g - 1‖ ≤ ϑ₀ → ‖linkLog T co g‖ ≤ 2 * ‖ρ g - 1‖
  /-- the size of a coordinate -/
  co_le : ∀ β g, ‖ρ g - 1‖ ≤ ϑ₀ → |co β g| ≤ 2 * ‖ρ g - 1‖
  /-- the size of a small exponential less the unit -/
  exp_near : ∀ X ∈ T₀, ‖X‖ ≤ 1 / 10 → ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖

variable {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}

theorem LinkChart.log_mem (H : LinkChart ρ T₀ T co ex ϑ₀) (g : G) : linkLog T co g ∈ T₀ :=
  Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (H.basis_mem β)

/-- **(1) `norm_mul_near_le`.** A product of two elements near the unit is near the unit. -/
theorem norm_mul_near_le (x y : M) :
    ‖x * y - 1‖ ≤ ‖x - 1‖ * ‖y - 1‖ + ‖x - 1‖ + ‖y - 1‖ := by
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) le_rfl)) le_rfl)

/-- **(1) `LinkChart.ex_inv`.** The inverse of an exponential in the group. -/
theorem LinkChart.ex_inv [CompleteSpace M] (H : LinkChart ρ T₀ T co ex ϑ₀) {X : M} (hX : X ∈ T₀) :
    ρ (ex X)⁻¹ = NormedSpace.exp (-X) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  have h1 : ρ (ex X)⁻¹ * ρ (ex X) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  calc ρ (ex X)⁻¹ = ρ (ex X)⁻¹ * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
        rw [h2, mul_one]
    _ = ρ (ex X)⁻¹ * ρ (ex X) * NormedSpace.exp (-X) := by rw [H.ex_eq X hX, mul_assoc]
    _ = NormedSpace.exp (-X) := by rw [h1, one_mul]

end Chart

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- **(1) `exists_linkChart`.** THE CARRIER OF EVERY COMPACT CONNECTED SIMPLE LIE GROUP HAS A
    LOGARITHM NEAR THE UNIT, with an orthonormal basis of its Lie algebra as the family. -/
theorem exists_linkChart :
    ∃ (co : Fin (Module.finrank ℝ 𝔤) → carrierRange L → ℝ) (ex : 𝓜 → carrierRange L) (ϑ₀ : ℝ),
      LinkChart (matrixHom L) 𝔤 (fun β ↦ (canonicalLieBasis L β).1) co ex ϑ₀ := by
  classical
  obtain ⟨ex, hex⟩ : ∃ ex : 𝓜 → carrierRange L,
      ex = fun X ↦ if h : X ∈ 𝔤 then expH L ⟨X, h⟩ else 1 := ⟨_, rfl⟩
  obtain ⟨lg, hlg⟩ : ∃ lg : carrierRange L → 𝓜, lg = fun g ↦
      if h : g ∈ ballH L (4 * chartRad0 L) then (logH L g h).1 else 0 := ⟨_, rfl⟩
  have h0 := chartRad0_pos L
  have hin : ∀ g : carrierRange L, ‖matrixHom L g - 1‖ ≤ 2 * chartRad0 L →
      g ∈ ballH L (4 * chartRad0 L) := fun g hg ↦ by
    rw [ringNorm_eq_frobNorm] at hg
    change frobNorm (g.1.1 - 1) < 4 * chartRad0 L
    exact lt_of_le_of_lt hg (by linarith)
  have hlgi : ∀ g (h : g ∈ ballH L (4 * chartRad0 L)), lg g = (logH L g h).1 := fun g h ↦ by
    rw [hlg]
    exact dite_eq_left h
  have hlgm : ∀ g, lg g ∈ 𝔤 := fun g ↦ by
    by_cases h : g ∈ ballH L (4 * chartRad0 L)
    · rw [hlgi g h]
      exact (logH L g h).2
    · have e : lg g = 0 := by
        rw [hlg]
        exact dite_eq_right h
      rw [e]
      exact Submodule.zero_mem _
  have hlog : ∀ g, linkLog (fun β ↦ (canonicalLieBasis L β).1)
      (fun β g ↦ frobInner (canonicalLieBasis L β).1 (lg g)) g = lg g := fun g ↦
    (span_canonicalLieBasis L ⟨lg g, hlgm g⟩).symm
  have hle : ∀ g, ‖matrixHom L g - 1‖ ≤ 2 * chartRad0 L →
      frobNorm (lg g) ≤ 2 * ‖matrixHom L g - 1‖ := fun g hg ↦ by
    rw [hlgi g (hin g hg), ringNorm_eq_frobNorm]
    exact (logH_spec L g (hin g hg)).1
  refine ⟨fun β g ↦ frobInner (canonicalLieBasis L β).1 (lg g), ex, 2 * chartRad0 L,
    by linarith, fun β ↦ (canonicalLieBasis L β).2, fun β ↦ ?_, ?_, fun X hX ↦ ?_, fun g hg ↦ ?_,
    fun g hg ↦ ?_, fun β g hg ↦ ?_, fun X hX hX1 ↦ ?_⟩
  · have e : (fun g ↦ frobInner (canonicalLieBasis L β).1 (lg g)) = fun g ↦
        if h : g ∈ ballH L (4 * chartRad0 L) then
          (fun x : ballH L (4 * chartRad0 L) ↦
            frobInner (canonicalLieBasis L β).1 (logH L x.1 x.2).1) ⟨g, h⟩
        else (fun _ ↦ (0 : ℝ))
          (⟨g, h⟩ : ((ballH L (4 * chartRad0 L))ᶜ : Set (carrierRange L))) := by
      funext g
      by_cases h : g ∈ ballH L (4 * chartRad0 L)
      · rw [hlgi g h, dite_eq_left h]
      · have e0 : lg g = 0 := by
          rw [hlg]
          exact dite_eq_right h
        rw [e0, dite_eq_right h, frobInner_zero_right]
    rw [e]
    have h1 : Measurable fun x : ballH L (4 * chartRad0 L) ↦
        frobInner (canonicalLieBasis L β).1 (logH L x.1 x.2).1 :=
      (continuous_frobInner_pair continuous_const
        (continuous_subtype_val.comp (continuous_logH_on_ball4 L))).measurable
    exact Measurable.dite h1 measurable_const (isOpen_ballH L _).measurableSet
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_expH L).congr fun X ↦ ?_
    have e : (if h : X.1 ∈ 𝔤 then expH L ⟨X.1, h⟩ else 1) = expH L ⟨X.1, X.2⟩ :=
      dite_eq_left X.2
    change expH L X = ex X.1
    rw [hex]
    exact e.symm
  · have e : ex X = expH L ⟨X, hX⟩ := by
      rw [hex]
      exact dite_eq_left hX
    rw [e]
    exact expH_coe_mat L ⟨X, hX⟩
  · rw [hlog, hlgi g (hin g hg)]
    exact (expH_coe_mat L (logH L g (hin g hg))).symm.trans
      (congrArg (fun u : carrierRange L ↦ u.1.1) (logH_spec L g (hin g hg)).2.2)
  · rw [hlog, ringNorm_eq_frobNorm]
    exact hle g hg
  · refine (abs_frobInner_le_frobNorm_mul _ _).trans ?_
    rw [(isFrobOrthonormal_canonicalLieBasis L).1 β, one_mul]
    exact hle g hg
  · have hz : frobNorm (0 : 𝓜) ≤ 1 / 10 := by
      rw [frobNorm_zero]
      norm_num
    rw [ringNorm_eq_frobNorm] at hX1
    have k := (exp_biLipschitz_tenth hX1 hz).2
    rw [NormedSpace.exp_zero, sub_zero] at k
    rw [ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
    exact k.trans (mul_le_mul_of_nonneg_right (by norm_num) (frobNorm_nonneg _))

end Carrier

/-! ## Section 2. Sets of links glued into a field, and the law of a field -/

section Glue

variable {G A₀ C I : Type*}

open Classical in
/-- **(2) `glue`.** The field with the values `x a c` at the links `ι (a, c)` of a few sets, and
    with the values `y` at all other links. The values of `y` at the links of the sets are not
    read. -/
def glue (ι : A₀ × C → I) (x : A₀ → C → G) (y : I → G) (e : I) : G :=
  if h : ∃ p, ι p = e then x h.choose.1 h.choose.2 else y e

theorem glue_own {ι : A₀ × C → I} (hι : Function.Injective ι) (x : A₀ → C → G) (y : I → G)
    (p : A₀ × C) : glue ι x y (ι p) = x p.1 p.2 := by
  have h : ∃ q, ι q = ι p := ⟨p, rfl⟩
  have e : h.choose = p := hι h.choose_spec
  unfold glue
  rw [dite_eq_left h, e]

theorem glue_off {ι : A₀ × C → I} (x : A₀ → C → G) (y : I → G) {e : I} (he : ∀ p, ι p ≠ e) :
    glue ι x y e = y e := by
  unfold glue
  exact dite_eq_right fun ⟨p, hp⟩ ↦ he p hp

variable [Fintype A₀] [Fintype C] [Fintype I] [MeasurableSpace G]

/-- **(2) `measurePreserving_glue`.** THE GLUED FIELD HAS THE PRODUCT LAW: independent links in the
    sets and independent links everywhere, the second copy of the links of the sets unread. -/
theorem measurePreserving_glue {μ : Measure G} [IsProbabilityMeasure μ] {ι : A₀ × C → I}
    (hι : Function.Injective ι) :
    MeasurePreserving (fun p : (A₀ → C → G) × (I → G) ↦ glue ι p.1 p.2)
      ((Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ μ).prod (Measure.pi fun _ : I ↦ μ))
      (Measure.pi fun _ : I ↦ μ) := by
  classical
  have hm : Measurable fun p : (A₀ → C → G) × (I → G) ↦ glue ι p.1 p.2 := by
    refine measurable_pi_iff.mpr fun e ↦ ?_
    by_cases h : ∃ p, ι p = e
    · obtain ⟨q, rfl⟩ := h
      simp only [glue_own hι]
      exact (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_fst)
    · have h' : ∀ p, ι p ≠ e := fun p hp ↦ h ⟨p, hp⟩
      simp only [glue_off _ _ h']
      exact (measurable_pi_apply e).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e1 : (fun p : (A₀ → C → G) × (I → G) ↦ glue ι p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a ↦ Set.univ.pi fun c ↦ s (ι (a, c))) ×ˢ
        Set.univ.pi fun e ↦ if ∃ p, ι p = e then Set.univ else s e := by
    ext p
    constructor
    · intro h
      refine ⟨fun a _ c _ ↦ ?_, fun e _ ↦ ?_⟩
      · have k : glue ι p.1 p.2 (ι (a, c)) ∈ s (ι (a, c)) := h (ι (a, c)) (Set.mem_univ _)
        rwa [glue_own hι] at k
      · by_cases he : ∃ q, ι q = e
        · beta_reduce
          rw [ite_eq_left he]
          exact Set.mem_univ _
        · beta_reduce
          rw [ite_eq_right he]
          have k : glue ι p.1 p.2 e ∈ s e := h e (Set.mem_univ _)
          rwa [glue_off _ _ fun q hq ↦ he ⟨q, hq⟩] at k
    · rintro ⟨h1, h2⟩ e -
      change glue ι p.1 p.2 e ∈ s e
      by_cases he : ∃ q, ι q = e
      · obtain ⟨q, rfl⟩ := he
        rw [glue_own hι]
        exact h1 q.1 (Set.mem_univ _) q.2 (Set.mem_univ _)
      · have k := h2 e (Set.mem_univ _)
        beta_reduce at k
        rw [ite_eq_right he] at k
        rwa [glue_off _ _ fun q hq ↦ he ⟨q, hq⟩]
  rw [e1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [Measure.pi_pi]
  have e2 : ∏ e, μ (if ∃ p, ι p = e then Set.univ else s e) =
      ∏ e ∈ Finset.univ.filter fun e ↦ ¬∃ p, ι p = e, μ (s e) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : ∃ p, ι p = e
    · rw [ite_eq_left he, measure_univ, ite_eq_right (not_not.mpr he)]
    · rw [ite_eq_right he, ite_eq_left he]
  have e3 : ∏ a, ∏ c, μ (s (ι (a, c))) =
      ∏ e ∈ Finset.univ.filter fun e ↦ ∃ p, ι p = e, μ (s e) := by
    have e4 : (Finset.univ.filter fun e ↦ ∃ p, ι p = e) = Finset.univ.image ι := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [e4, Finset.prod_image fun p _ q _ h ↦ hι h, Fintype.prod_prod_type]
  rw [e2, e3]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

/-- **(2) `linkLaw`.** The law of a field of independent links with the weight `exp (-F)`. -/
def linkLaw (μ : Measure G) (F : (I → G) → ℝ) : Measure (I → G) :=
  (Measure.pi fun _ : I ↦ μ).tilted fun U ↦ -F U

/-- **(2) `movedGlue`.** The glued field with the links off the sets moved from the right by a
    function `t` of the fields of the sets. -/
def movedGlue [Mul G] (ι : A₀ × C → I) (t : (A₀ → C → G) → I → G)
    (p : (A₀ → C → G) × (I → G)) : I → G := glue ι p.1 (p.2 * t p.1)

theorem measurePreserving_movedGlue [Group G] [MeasurableMul₂ G] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] {ι : A₀ × C → I} (hι : Function.Injective ι)
    {t : (A₀ → C → G) → I → G} (ht : Measurable t) :
    MeasurePreserving (movedGlue ι t)
      ((Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ μ).prod (Measure.pi fun _ : I ↦ μ))
      (Measure.pi fun _ : I ↦ μ) := by
  have h : MeasurePreserving (fun p : (A₀ → C → G) × (I → G) ↦ (p.1, p.2 * t p.1))
      ((Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ μ).prod (Measure.pi fun _ : I ↦ μ))
      ((Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ μ).prod (Measure.pi fun _ : I ↦ μ)) :=
    (MeasurePreserving.id _).skew_product (g := fun x (y : I → G) ↦ y * t x)
      (measurable_snd.mul (ht.comp measurable_fst))
      (Filter.Eventually.of_forall fun x ↦
        (measurePreserving_mul_right (Measure.pi fun _ : I ↦ μ) (t x)).map_eq)
  exact (measurePreserving_glue hι).comp h

/-- **(2) `measurePreserving_jointLaw`.** A map that keeps two laws keeps them when both carry the
    weight of one function of the image. -/
theorem measurePreserving_jointLaw {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Ω] {m : Measure X} {l : Measure Y} {ν : Measure Ω} {θ : X × Y → Ω}
    (hθ : MeasurePreserving θ (m.prod l) ν) {F : Ω → ℝ} (hF : Measurable F) :
    MeasurePreserving θ (jointLaw m l fun p ↦ F (θ p)) (ν.tilted fun U ↦ -F U) := by
  refine ⟨hθ.measurable, Measure.ext fun A hA ↦ ?_⟩
  have e0 : ∫ p, Real.exp (-F (θ p)) ∂m.prod l = ∫ U, Real.exp (-F U) ∂ν := by
    have h := integral_map (μ := m.prod l) hθ.measurable.aemeasurable
      (f := fun U ↦ Real.exp (-F U)) (Real.measurable_exp.comp hF.neg).aestronglyMeasurable
    rw [hθ.map_eq] at h
    exact h.symm
  have hme : Measurable fun U ↦ ENNReal.ofReal (Real.exp (-F U) / ∫ U, Real.exp (-F U) ∂ν) :=
    ((Real.measurable_exp.comp hF.neg).div_const _).ennreal_ofReal
  rw [Measure.map_apply hθ.measurable hA]
  unfold jointLaw
  rw [tilted_apply' _ _ (hθ.measurable hA), tilted_apply' _ _ hA, e0]
  exact hθ.setLIntegral_comp_preimage hA hme

end Glue
/-! ## Section 3. The lifts of the sets, the shift of the other links, and the two moves -/

section Moves

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] {A₀ C B I J₀ : Type*} [Fintype A₀] [Fintype C] [Fintype B] [Fintype I]
  [Fintype J₀] [DecidableEq A₀] [DecidableEq C] [DecidableEq I]

/-- **(3) `SetFrame`.** A FEW SETS OF LINKS WITH THEIR LIFTS: the links `ι (a, c)`, no two equal and
    none held at the unit (`S`); a set `Λ` of other links round them, none held; for every
    coordinate of a set a direction `E`, the element of the family at its link and a lift to the
    links of `Λ' ⊆ Λ`; and a background `w`, a field of the coarse links `Λ₀` with its lift. -/
structure SetFrame (T₀ : Submodule ℝ M) (T : B → M) (ι : A₀ × C → I) (S Λ Λ' : Finset I)
    (Λ₀ : Finset J₀) (E : A₀ × (C × B) → (J₀ → M) × (I → M)) (w : (J₀ → M) × (I → M)) :
    Prop where
  /-- the links of the sets are different -/
  inj : Function.Injective ι
  /-- no link of a set is held -/
  own_free : ∀ p, ι p ∉ S
  /-- no link round the sets is held -/
  rest_free : ∀ e ∈ Λ, e ∉ S
  /-- the links round the sets are other links -/
  own_rest : ∀ p, ι p ∉ Λ
  /-- the lifts end inside -/
  sub : Λ' ⊆ Λ
  /-- a direction has no coarse part -/
  dir_coarse : ∀ i, (E i).1 = 0
  /-- a direction at the links of the sets -/
  dir_own : ∀ a c β p, (E (a, (c, β))).2 (ι p) = if p = (a, c) then T β else 0
  /-- a lift ends at `Λ'` -/
  dir_off : ∀ i e, e ∉ Λ' → (∀ p, ι p ≠ e) → (E i).2 e = 0
  /-- the values of a direction -/
  dir_mem : ∀ i e, (E i).2 e ∈ T₀
  /-- the background vanishes at the links of the sets -/
  back_own : ∀ p, w.2 (ι p) = 0
  /-- its lift ends at `Λ'` -/
  back_off : ∀ e, e ∉ Λ' → (∀ p, ι p ≠ e) → w.2 e = 0
  /-- the values of the lift -/
  back_mem : ∀ e, w.2 e ∈ T₀
  /-- the values of the coarse field -/
  back_coarse : ∀ ℓ, w.1 ℓ ∈ T₀
  /-- the coarse field ends at `Λ₀` -/
  back_coarse_off : ∀ ℓ, ℓ ∉ Λ₀ → w.1 ℓ = 0

/-- **(3) `movedDir`.** The second move: the coordinates of the fields of the sets along the
    directions `E`, and the background. -/
def movedDir (co : B → G → ℝ) (E : A₀ × (C × B) → (J₀ → M) × (I → M)) (w : (J₀ → M) × (I → M))
    (x : A₀ → C → G) : (J₀ → M) × (I → M) :=
  ∑ i : A₀ × (C × B), co i.2.2 (x i.1 i.2.1) • E i + w

/-- **(3) `shiftOf`.** The group elements that the integrated links are moved by. -/
def shiftOf (ex : M → G) (Λ' : Finset I) (X : I → M) (e : I) : G :=
  if e ∈ Λ' then ex (X e) else 1

/-- **(3) `moveOf`.** The first move: the logarithms of the integrated links of `Λ`. -/
def moveOf (T : B → M) (co : B → G → ℝ) (Λ : Finset I) (y : I → G) : (J₀ → M) × (I → M) :=
  (0, fun e ↦ if e ∈ Λ then linkLog T co (y e) else 0)

open Classical in
/-- **(3) `cutTo`.** A field with the unit at the links far from the sets. -/
def cutTo (Λ : Finset I) (ι : A₀ × C → I) (U : I → G) (e : I) : G :=
  if e ∈ Λ ∨ ∃ p, ι p = e then U e else 1

/-- **(3) `pointOf`.** The point of the ring with the matrices of two fields. -/
def pointOf (ρ : G →* M) (V : J₀ → G) (U : I → G) : (J₀ → M) × (I → M) :=
  (fun ℓ ↦ ρ (V ℓ), fun e ↦ ρ (U e))

/-- **(3) `nearOn`.** The fields within `ϑ` of the unit at the links of a set. -/
def nearOn {J : Type*} (ρ : G →* M) (ϑ : ℝ) (Λ : Set J) : Set (J → G) :=
  {U | ∀ e ∈ Λ, ‖ρ (U e) - 1‖ ≤ ϑ}

/-- **(3) `DirOn`.** A direction with values in `T₀` that vanishes off two sets of links. -/
structure DirOn (T₀ : Submodule ℝ M) (Λ₀ : Set J₀) (Λ : Set I) (X : (J₀ → M) × (I → M)) :
    Prop where
  /-- the coarse values -/
  coarse : ∀ ℓ, X.1 ℓ ∈ T₀
  /-- the fine values -/
  fine : ∀ e, X.2 e ∈ T₀
  /-- the coarse support -/
  coarse_off : ∀ ℓ, ℓ ∉ Λ₀ → X.1 ℓ = 0
  /-- the fine support -/
  fine_off : ∀ e, e ∉ Λ → X.2 e = 0

variable {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}
  {ι : A₀ × C → I} {S Λ Λ' : Finset I} {Λ₀ : Finset J₀}
  {E : A₀ × (C × B) → (J₀ → M) × (I → M)} {w : (J₀ → M) × (I → M)}

theorem movedDir_fst (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (x : A₀ → C → G) :
    (movedDir co E w x).1 = w.1 := by
  unfold movedDir
  rw [Prod.fst_add, Prod.fst_sum]
  simp only [Prod.smul_fst, H.dir_coarse, smul_zero, Finset.sum_const_zero, zero_add]

theorem movedDir_snd (x : A₀ → C → G) (e : I) : (movedDir co E w x).2 e =
    ∑ i : A₀ × (C × B), co i.2.2 (x i.1 i.2.1) • (E i).2 e + w.2 e := by
  unfold movedDir
  rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
  rfl

/-- The second move at a link of a set is the logarithm of its field. -/
theorem movedDir_own (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (x : A₀ → C → G) (p : A₀ × C) :
    (movedDir co E w x).2 (ι p) = linkLog T co (x p.1 p.2) := by
  rw [movedDir_snd, H.back_own, add_zero, Fintype.sum_prod_type,
    Finset.sum_eq_single p.1 (fun a _ ha ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h]
  · rw [Fintype.sum_prod_type,
      Finset.sum_eq_single p.2 (fun c _ hc ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h]
    · exact Finset.sum_congr rfl fun β _ ↦ congrArg (co β (x p.1 p.2) • ·)
        ((H.dir_own p.1 p.2 β p).trans (ite_eq_left rfl))
    · refine Finset.sum_eq_zero fun β _ ↦ ?_
      exact (congrArg (co β (x p.1 c) • ·) ((H.dir_own p.1 c β p).trans
        (ite_eq_right fun h ↦ hc (congrArg Prod.snd h).symm))).trans (smul_zero _)
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact (congrArg (co k.2 (x a k.1) • ·) ((H.dir_own a k.1 k.2 p).trans
      (ite_eq_right fun h ↦ ha (congrArg Prod.fst h).symm))).trans (smul_zero _)

theorem movedDir_off (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (x : A₀ → C → G) {e : I} (he : e ∉ Λ')
    (h : ∀ p, ι p ≠ e) : (movedDir co E w x).2 e = 0 := by
  rw [movedDir_snd, H.back_off e he h, add_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [H.dir_off i e he h, smul_zero]

theorem movedDir_mem (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (x : A₀ → C → G) (e : I) :
    (movedDir co E w x).2 e ∈ T₀ := by
  rw [movedDir_snd]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (H.dir_mem i e)) (H.back_mem e)

theorem dirOn_movedDir (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (x : A₀ → C → G) :
    DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} (movedDir co E w x) where
  coarse ℓ := by
    rw [movedDir_fst H]
    exact H.back_coarse ℓ
  fine := movedDir_mem H x
  coarse_off ℓ hℓ := by
    rw [movedDir_fst H]
    exact H.back_coarse_off ℓ hℓ
  fine_off e he := movedDir_off H x (fun h ↦ he (Or.inl (H.sub h))) fun p hp ↦ he (Or.inr ⟨p, hp⟩)

theorem dirOn_moveOf (hL : LinkChart ρ T₀ T co ex ϑ₀) (y : I → G) (Λ₀ : Set J₀) {R : Set I}
    (hR : ∀ e ∈ Λ, e ∈ R) : DirOn T₀ Λ₀ R (moveOf T co Λ y : (J₀ → M) × (I → M)) where
  coarse _ := Submodule.zero_mem _
  fine e := by
    change (if e ∈ Λ then linkLog T co (y e) else 0) ∈ T₀
    by_cases he : e ∈ Λ
    · rw [ite_eq_left he]
      exact hL.log_mem _
    · rw [ite_eq_right he]
      exact Submodule.zero_mem _
  coarse_off _ _ := rfl
  fine_off e he := ite_eq_right fun h ↦ he (hR e h)

/-- **(3) `measurable_shiftOf`.** The shift is a measurable function of the fields of the sets. -/
theorem measurable_shiftOf [BorelSpace G] (hL : LinkChart ρ T₀ T co ex ϑ₀)
    (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) :
    Measurable fun x : A₀ → C → G ↦ shiftOf ex Λ' (movedDir co E w x).2 := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  unfold shiftOf
  by_cases he : e ∈ Λ'
  · simp only [he, ↓reduceIte, movedDir_snd]
    have h1 : Continuous fun c : A₀ × (C × B) → ℝ ↦ ex (∑ i, c i • (E i).2 e + w.2 e) :=
      hL.ex_cont.comp_continuous ((continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).smul continuous_const).add continuous_const) fun c ↦
          Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (H.dir_mem i e)) (H.back_mem e)
    have h2 : Measurable fun (x : A₀ → C → G) (i : A₀ × (C × B)) ↦ co i.2.2 (x i.1 i.2.1) :=
      measurable_pi_iff.mpr fun i ↦ (hL.co_meas i.2.2).comp
        ((measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))
    exact h1.measurable.comp h2
  · simp only [he, ↓reduceIte]
    exact measurable_const

variable [CompleteSpace M]

theorem expMove_fst (u X : (J₀ → M) × (I → M)) (t : ℝ) (ℓ : J₀) :
    (expMove u X t).1 ℓ = u.1 ℓ * NormedSpace.exp (t • X.1 ℓ) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  have h1 : (NormedSpace.exp (t • X)).1 = NormedSpace.exp (t • X).1 := Prod.fst_exp _
  have h2 : NormedSpace.exp (t • X.1) ℓ = NormedSpace.exp ((t • X.1) ℓ) := Pi.coe_exp _ ℓ
  change u.1 ℓ * (NormedSpace.exp (t • X)).1 ℓ = _
  rw [h1]
  exact congrArg (u.1 ℓ * ·) h2

theorem expMove_snd (u X : (J₀ → M) × (I → M)) (t : ℝ) (e : I) :
    (expMove u X t).2 e = u.2 e * NormedSpace.exp (t • X.2 e) := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  have h1 : (NormedSpace.exp (t • X)).2 = NormedSpace.exp (t • X).2 := Prod.snd_exp _
  have h2 : NormedSpace.exp (t • X.2) e = NormedSpace.exp ((t • X.2) e) := Pi.coe_exp _ e
  change u.2 e * (NormedSpace.exp (t • X)).2 e = _
  rw [h1]
  exact congrArg (u.2 e * ·) h2

/-- The points of the first move are matrices of fields of the group. -/
theorem expMove_moveOf (hL : LinkChart ρ T₀ T co ex ϑ₀) (y : I → G) (t : ℝ) :
    expMove 1 (moveOf T co Λ y : (J₀ → M) × (I → M)) t =
      pointOf ρ 1 fun e ↦ if e ∈ Λ then ex (t • linkLog T co (y e)) else 1 := by
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · rw [expMove_fst]
    change (1 : M) * NormedSpace.exp (t • (0 : M)) = ρ 1
    rw [smul_zero, NormedSpace.exp_zero, mul_one, map_one]
  · rw [expMove_snd]
    change (1 : M) * NormedSpace.exp (t • if e ∈ Λ then linkLog T co (y e) else 0) =
      ρ (if e ∈ Λ then ex (t • linkLog T co (y e)) else 1)
    by_cases he : e ∈ Λ
    · rw [ite_eq_left he, ite_eq_left he, one_mul,
        hL.ex_eq _ (Submodule.smul_mem _ _ (hL.log_mem _))]
    · rw [ite_eq_right he, ite_eq_right he, smul_zero, NormedSpace.exp_zero, one_mul, map_one]

/-- The points of the second move are matrices of fields of the group. -/
theorem expMove_movedDir (hL : LinkChart ρ T₀ T co ex ϑ₀) (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w)
    (x : A₀ → C → G) (y : I → G) (t : ℝ) :
    expMove (expMove 1 (moveOf T co Λ y) 1) (movedDir co E w x) t =
      pointOf ρ (fun ℓ ↦ ex (t • w.1 ℓ)) fun e ↦
        (if e ∈ Λ then ex (linkLog T co (y e)) else 1) * ex (t • (movedDir co E w x).2 e) := by
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · rw [expMove_fst, expMove_moveOf hL, movedDir_fst H]
    change ρ 1 * NormedSpace.exp (t • w.1 ℓ) = ρ (ex (t • w.1 ℓ))
    rw [map_one, one_mul, hL.ex_eq _ (Submodule.smul_mem _ _ (H.back_coarse ℓ))]
  · rw [expMove_snd, expMove_moveOf hL]
    change ρ (if e ∈ Λ then ex ((1 : ℝ) • linkLog T co (y e)) else 1) *
      NormedSpace.exp (t • (movedDir co E w x).2 e) = ρ (_ * _)
    rw [map_mul, hL.ex_eq _ (Submodule.smul_mem _ _ (movedDir_mem H x e)), one_smul]

/-- **(3) `expMove_read`.** THE TWO MOVES GIVE THE FIELD: for near fields of the sets and near
    integrated links of `Λ` the point after the two moves is the coarse field of the background
    with the matrices of the glued field, the integrated links shifted, cut to the unit far from
    the sets. -/
theorem expMove_read (hL : LinkChart ρ T₀ T co ex ϑ₀) (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w)
    {x : A₀ → C → G} (hx : ∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₀) {y : I → G}
    (hy : ∀ e ∈ Λ, ‖ρ (y e) - 1‖ ≤ ϑ₀) :
    expMove (expMove 1 (moveOf T co Λ y) 1) (movedDir co E w x) 1 =
      (fun ℓ ↦ NormedSpace.exp (w.1 ℓ), unitOn S ρ (cutTo Λ ι
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) (x, y)))) := by
  rw [expMove_movedDir hL H]
  refine Prod.ext (funext fun ℓ ↦ ?_) (funext fun e ↦ ?_)
  · change ρ (ex ((1 : ℝ) • w.1 ℓ)) = NormedSpace.exp (w.1 ℓ)
    rw [one_smul, hL.ex_eq _ (H.back_coarse ℓ)]
  · obtain ⟨U, hU⟩ : ∃ U, U = movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) (x, y) :=
      ⟨_, rfl⟩
    rw [← hU]
    change ρ ((if e ∈ Λ then ex (linkLog T co (y e)) else 1) *
      ex ((1 : ℝ) • (movedDir co E w x).2 e)) = if e ∈ S then 1 else ρ (cutTo Λ ι U e)
    rw [one_smul, map_mul, hL.ex_eq _ (movedDir_mem H x e)]
    by_cases h : ∃ p, ι p = e
    · obtain ⟨p, rfl⟩ := h
      have e1 : cutTo Λ ι U (ι p) = x p.1 p.2 := by
        have k : cutTo Λ ι U (ι p) = U (ι p) := ite_eq_left (Or.inr ⟨p, rfl⟩)
        rw [k, hU]
        exact glue_own H.inj _ _ p
      rw [ite_eq_right (H.own_rest p), map_one, one_mul, movedDir_own H, hL.log_eq _ (hx p.1 p.2),
        ite_eq_right (H.own_free p), e1]
    · have h' : ∀ p, ι p ≠ e := fun p hp ↦ h ⟨p, hp⟩
      by_cases he : e ∈ Λ
      · have e1 : cutTo Λ ι U e = y e * shiftOf ex Λ' (movedDir co E w x).2 e := by
          have k : cutTo Λ ι U e = U e := ite_eq_left (Or.inl he)
          rw [k, hU]
          exact glue_off _ _ h'
        have e2 : ρ (shiftOf ex Λ' (movedDir co E w x).2 e) =
            NormedSpace.exp ((movedDir co E w x).2 e) := by
          unfold shiftOf
          by_cases he' : e ∈ Λ'
          · rw [ite_eq_left he', hL.ex_eq _ (movedDir_mem H x e)]
          · rw [ite_eq_right he', movedDir_off H x he' h', NormedSpace.exp_zero, map_one]
        rw [ite_eq_left he, hL.ex_eq _ (hL.log_mem _), hL.log_eq _ (hy e he),
          ite_eq_right (H.rest_free e he), e1, map_mul, e2]
      · have he' : e ∉ Λ' := fun h ↦ he (H.sub h)
        have e1 : cutTo Λ ι U e = 1 := ite_eq_right fun k ↦ k.elim he h
        rw [ite_eq_right he, map_one, one_mul, movedDir_off H x he' h', NormedSpace.exp_zero, e1,
          map_one]
        exact (ite_self _).symm

/-- **(3) `farPot`.** The part of the potential that far links and a far coarse field bring in: at
    the field with the unit in the sets, the potential less the potential of the cut field with the
    coarse field `V₁`. -/
def farPot (P : (J₀ → M) × (I → M) → ℝ) (V V₁ : J₀ → M) (S : Finset I) (ρ : G →* M) (Λ : Finset I)
    (ι : A₀ × C → I) (y : I → G) : ℝ :=
  P (V, unitOn S ρ (glue ι 1 y)) - P (V₁, unitOn S ρ (cutTo Λ ι (glue ι 1 y)))

/-- **(3) `FarPart`.** THE POTENTIAL IS LOCAL: the difference of the potential at a field and at the
    cut field, with two coarse fields, does not read the inner links, within `τ₀`, wherever the
    field is within `ϑ` of the unit round the sets; far links are free. -/
def FarPart (P : (J₀ → M) × (I → M) → ℝ) (V V₁ : J₀ → M) (S : Finset I) (ρ : G →* M)
    (Λ Λ' : Finset I) (ι : A₀ × C → I) (ϑ τ₀ : ℝ) : Prop :=
  ∀ U U' : I → G, (∀ e, e ∉ Λ' → (∀ p, ι p ≠ e) → U e = U' e) →
    (∀ e, (e ∈ Λ ∨ ∃ p, ι p = e) → ‖ρ (U e) - 1‖ ≤ ϑ) →
    (∀ e, (e ∈ Λ ∨ ∃ p, ι p = e) → ‖ρ (U' e) - 1‖ ≤ ϑ) →
    |(P (V, unitOn S ρ U) - P (V₁, unitOn S ρ (cutTo Λ ι U))) -
      (P (V, unitOn S ρ U') - P (V₁, unitOn S ρ (cutTo Λ ι U')))| ≤ τ₀

theorem norm_moveOf_le (hL : ∀ g, ‖ρ g - 1‖ ≤ ϑ₀ → ‖linkLog T co g‖ ≤ 2 * ‖ρ g - 1‖) {ϑ₁ : ℝ}
    (h0 : 0 ≤ ϑ₁) (h1 : ϑ₁ ≤ ϑ₀) {y : I → G} (hy : ∀ e ∈ Λ, ‖ρ (y e) - 1‖ ≤ ϑ₁) :
    ‖(moveOf T co Λ y : (J₀ → M) × (I → M))‖ ≤ 2 * ϑ₁ := by
  have h2 : 0 ≤ 2 * ϑ₁ := mul_nonneg zero_le_two h0
  refine norm_prod_le_iff.mpr ⟨?_, (pi_norm_le_iff_of_nonneg h2).mpr fun e ↦ ?_⟩
  · change ‖(0 : J₀ → M)‖ ≤ _
    rw [norm_zero]
    exact h2
  · change ‖if e ∈ Λ then linkLog T co (y e) else 0‖ ≤ _
    by_cases he : e ∈ Λ
    · rw [ite_eq_left he]
      exact (hL _ ((hy e he).trans h1)).trans (mul_le_mul_of_nonneg_left (hy e he) zero_le_two)
    · rw [ite_eq_right he, norm_zero]
      exact h2

end Moves
/-! ## Section 4. The potential of a few sets of links read as two moves -/

section Read

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] [CompleteSpace M] {A₀ C B I J₀ : Type*} [Fintype A₀] [Fintype C]
  [Fintype B] [Fintype I] [Fintype J₀] [DecidableEq A₀] [DecidableEq C] [DecidableEq I]
  {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}
  {ι : A₀ × C → I} {S Λ Λ' : Finset I} {Λ₀ : Finset J₀}
  {E : A₀ × (C × B) → (J₀ → M) × (I → M)} {w : (J₀ → M) × (I → M)}
  {P : (J₀ → M) × (I → M) → ℝ} {V : J₀ → M} {ϑ₁ ϑ₂ r ϑ κ₂ K₃ τ₀ τ₁ : ℝ}

/-- An exponential of a small direction is near the unit. -/
theorem LinkChart.near_ex (hL : LinkChart ρ T₀ T co ex ϑ₀) {X : M} (hX : X ∈ T₀) {s : ℝ}
    (h : ‖X‖ ≤ s) (hs : s ≤ 1 / 10) : ‖ρ (ex X) - 1‖ ≤ 2 * s := by
  rw [hL.ex_eq X hX]
  exact (hL.exp_near X hX (h.trans hs)).trans (mul_le_mul_of_nonneg_left h zero_le_two)

/-- A product of an element within `ϑ₁` and one within `2 r` of the unit, `r` at most `1 / 10`. -/
theorem near_mul_le {a b : M} (h1 : ‖a - 1‖ ≤ ϑ₁) (h2 : ‖b - 1‖ ≤ 2 * r)
    (hr : r ≤ 1 / 10) (hϑ : 2 * ϑ₁ + 2 * r ≤ ϑ) : ‖a * b - 1‖ ≤ ϑ := by
  have h0 : 0 ≤ ϑ₁ := (norm_nonneg _).trans h1
  have k := mul_le_mul h1 h2 (norm_nonneg _) h0
  have k2 : ϑ₁ * (2 * r) ≤ ϑ₁ := mul_le_of_le_one_right h0 (by linarith)
  linarith [norm_mul_near_le a b]

theorem abs_smul_le {X : M} {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : ‖X‖ ≤ s) : ‖t • X‖ ≤ s := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h

/-- **(4) `nearMoves_of_links`.** THE POTENTIAL OF THE FIELDS OF A FEW SETS OF LINKS AND OF ALL
    OTHER LINKS IS READ AS TWO MOVES FROM THE UNIT FIELD: the logarithms of the near links, then the
    fields of the sets with their lifts and the background. It asks of the potential: smoothness;
    the locality `FarPart`; at the unit field a slope of at most `τ₁` along the second move and a
    mixed second derivative of at most `κ₂` along the lifted coordinates; and a bound `K₃` of the
    third derivative at fields within `ϑ` of the unit, between directions near the sets. -/
theorem nearMoves_of_links (hL : LinkChart ρ T₀ T co ex ϑ₀)
    (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (hP : ContDiff ℝ ∞ P) (hϑ₁0 : 0 ≤ ϑ₁) (hϑ₁ : ϑ₁ ≤ ϑ₀)
    (hϑ₂ : ϑ₂ ≤ ϑ₀) (hϑ₁' : ϑ₁ ≤ 1 / 20) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 10)
    (hϑ : 8 * ϑ₁ + 2 * r ≤ ϑ) (hϑ₂' : ϑ₂ ≤ ϑ)
    (hsize : ∀ x : A₀ → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) → ‖movedDir co E w x‖ ≤ r)
    (hslope : ∀ x : A₀ → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) →
      |rightDer (movedDir co E w x) P 1| ≤ τ₁)
    (hlift : ∀ X, DirOn T₀ (∅ : Set J₀) (Λ : Set I) X → ∀ x : A₀ → C → G,
      (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) →
      |rightDers [X, ∑ i : A₀ × (C × B), co i.2.2 (x i.1 i.2.1) • E i] P 1| ≤ κ₂ * ‖X‖)
    (hκ₂ : 0 ≤ κ₂) (hK₃ : 0 ≤ K₃)
    (hthree : ∀ (V' : J₀ → G) (U : I → G), (∀ ℓ, ‖ρ (V' ℓ) - 1‖ ≤ ϑ) → (∀ e, ‖ρ (U e) - 1‖ ≤ ϑ) →
      ∀ X Y Z, DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} X →
        DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Y →
        DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Z →
        |rightDers [X, Y, Z] P (pointOf ρ V' U)| ≤ K₃ * (‖X‖ * ‖Y‖ * ‖Z‖))
    (hfar : FarPart P V (fun ℓ ↦ NormedSpace.exp (w.1 ℓ)) S ρ Λ Λ' ι ϑ τ₀) :
    NearMoves P 1 (moveOf T co Λ) E w
      (farPot P V (fun ℓ ↦ NormedSpace.exp (w.1 ℓ)) S ρ Λ ι)
      (fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1))
      (fun p ↦ P (V, unitOn S ρ
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ (Λ : Set I))
      (τ₀ + τ₁ + κ₂ * (2 * ϑ₁) +
        (K₃ * ((2 * ϑ₁) * (2 * ϑ₁) * r) + K₃ * ((2 * ϑ₁) * r * r) + K₃ * (r * r * r)) / 2) := by
  refine ⟨hP, τ₀, τ₁, κ₂ * (2 * ϑ₁), K₃ * ((2 * ϑ₁) * (2 * ϑ₁) * r), K₃ * ((2 * ϑ₁) * r * r),
    K₃ * (r * r * r), le_rfl, fun x hx y hy b hb ↦ ?_⟩
  have hx' : ∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂ := fun a c ↦ hx a (Set.mem_univ a) c (Set.mem_univ c)
  have hy' : ∀ e ∈ Λ, ‖ρ (y e) - 1‖ ≤ ϑ₁ := fun e he ↦ hy e he
  have hb' : b = movedDir co E w x := hb
  rw [hb']
  have hϑ0 : 0 ≤ ϑ := by linarith
  have nb := hsize x hx'
  have na : ‖(moveOf T co Λ y : (J₀ → M) × (I → M))‖ ≤ 2 * ϑ₁ :=
    norm_moveOf_le hL.log_le hϑ₁0 hϑ₁ hy'
  have nbe : ∀ e, ‖(movedDir co E w x).2 e‖ ≤ r := fun e ↦
    ((norm_le_pi_norm _ e).trans (norm_snd_le _)).trans nb
  have nbc : ∀ ℓ, ‖w.1 ℓ‖ ≤ r := fun ℓ ↦ by
    rw [← movedDir_fst H x (co := co)]
    exact ((norm_le_pi_norm _ ℓ).trans (norm_fst_le _)).trans nb
  have nlog : ∀ e ∈ Λ, ‖linkLog T co (y e)‖ ≤ 2 * ϑ₁ := fun e he ↦
    (hL.log_le _ ((hy' e he).trans hϑ₁)).trans
      (mul_le_mul_of_nonneg_left (hy' e he) zero_le_two)
  have one0 : ‖ρ 1 - 1‖ ≤ ϑ := by
    rw [map_one, sub_self, norm_zero]
    exact hϑ0
  have db := dirOn_movedDir (co := co) H x
  have da : DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e}
      (moveOf T co Λ y : (J₀ → M) × (I → M)) := dirOn_moveOf hL y _ fun e he ↦ Or.inl he
  -- the points of the two segments are fields of the group near the unit
  have p1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X Y Z, DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} X →
      DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Y →
      DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Z →
      |rightDers [X, Y, Z] P (expMove 1 (moveOf T co Λ y) t)| ≤ K₃ * (‖X‖ * ‖Y‖ * ‖Z‖) :=
    fun t ht ↦ by
      rw [expMove_moveOf hL]
      refine hthree _ _ (fun ℓ ↦ one0) fun e ↦ ?_
      by_cases he : e ∈ Λ
      · rw [ite_eq_left he]
        have k := hL.near_ex (Submodule.smul_mem _ t (hL.log_mem (y e)))
          (abs_smul_le ht (nlog e he)) (by linarith)
        linarith
      · rw [ite_eq_right he]
        exact one0
  have p2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ X Y Z, DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} X →
      DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Y →
      DirOn T₀ (Λ₀ : Set J₀) {e | e ∈ Λ ∨ ∃ p, ι p = e} Z →
      |rightDers [X, Y, Z] P (expMove (expMove 1 (moveOf T co Λ y) 1) (movedDir co E w x) t)| ≤
        K₃ * (‖X‖ * ‖Y‖ * ‖Z‖) := fun t ht ↦ by
      rw [expMove_movedDir hL H]
      refine hthree _ _ (fun ℓ ↦ ?_) fun e ↦ ?_
      · have k := hL.near_ex (Submodule.smul_mem _ t (H.back_coarse ℓ)) (abs_smul_le ht (nbc ℓ)) hr
        linarith
      · rw [map_mul]
        have k2 := hL.near_ex (Submodule.smul_mem _ t (movedDir_mem (co := co) H x e))
          (abs_smul_le ht (nbe e)) hr
        by_cases he : e ∈ Λ
        · rw [ite_eq_left he, hL.ex_eq _ (hL.log_mem _), hL.log_eq _ ((hy' e he).trans hϑ₁)]
          exact near_mul_le (hy' e he) k2 hr (by linarith)
        · rw [ite_eq_right he, map_one, one_mul]
          linarith
  refine ⟨?_, hslope x hx', ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [expMove_read hL H (fun a c ↦ (hx' a c).trans hϑ₂) fun e he ↦ (hy' e he).trans hϑ₁]
    obtain ⟨U, hU⟩ : ∃ U, U = movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) (x, y) :=
      ⟨_, rfl⟩
    rw [← hU]
    have k := hfar U (glue ι 1 y) (fun e he h ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
    · refine le_trans (le_of_eq (congrArg abs ?_)) k
      unfold farPot
      ring
    · rw [hU, glue_off _ _ h]
      change glue ι x (y * shiftOf ex Λ' (movedDir co E w x).2) e = y e
      rw [glue_off _ _ h, Pi.mul_apply]
      unfold shiftOf
      rw [ite_eq_right he, mul_one]
    · rw [hU]
      change ‖ρ (glue ι x (y * shiftOf ex Λ' (movedDir co E w x).2) e) - 1‖ ≤ ϑ
      by_cases h : ∃ p, ι p = e
      · obtain ⟨p, rfl⟩ := h
        rw [glue_own H.inj]
        exact (hx' p.1 p.2).trans hϑ₂'
      · have h' : ∀ p, ι p ≠ e := fun p hp ↦ h ⟨p, hp⟩
        have heΛ : e ∈ Λ := he.resolve_right h
        rw [glue_off _ _ h', Pi.mul_apply, map_mul]
        refine near_mul_le (hy' e heΛ) ?_ hr (by linarith)
        unfold shiftOf
        by_cases he' : e ∈ Λ'
        · rw [ite_eq_left he']
          exact hL.near_ex (movedDir_mem H x e) (nbe e) hr
        · rw [ite_eq_right he', map_one, sub_self, norm_zero]
          linarith
    · by_cases h : ∃ p, ι p = e
      · obtain ⟨p, rfl⟩ := h
        rw [glue_own H.inj]
        exact one0
      · have h' : ∀ p, ι p ≠ e := fun p hp ↦ h ⟨p, hp⟩
        rw [glue_off _ _ h']
        exact (hy' e (he.resolve_right h)).trans (by linarith)
  · exact (hlift _ (dirOn_moveOf hL y _ fun e he ↦ he) x hx').trans
      (mul_le_mul_of_nonneg_left na hκ₂)
  · refine (p1 t ht _ _ _ da da db).trans (mul_le_mul_of_nonneg_left ?_ hK₃)
    exact mul_le_mul (mul_le_mul na na (norm_nonneg _) (by linarith)) nb (norm_nonneg _)
      (mul_nonneg (by linarith) (by linarith))
  · refine (p1 t ht _ _ _ da db db).trans (mul_le_mul_of_nonneg_left ?_ hK₃)
    exact mul_le_mul (mul_le_mul na nb (norm_nonneg _) (by linarith)) nb (norm_nonneg _)
      (mul_nonneg (by linarith) hr0)
  · refine (p2 t ht _ _ _ db db db).trans (mul_le_mul_of_nonneg_left ?_ hK₃)
    exact mul_le_mul (mul_le_mul nb nb (norm_nonneg _) hr0) nb (norm_nonneg _)
      (mul_nonneg hr0 hr0)

end Read
/-! ## Section 5. The frames, the rough fields, and the means of functions of the sets -/

section Means

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] [CompleteSpace M] {A₀ C B I J₀ : Type*} [Fintype A₀] [Fintype C]
  [Fintype B] [Fintype I] [Fintype J₀] [DecidableEq A₀] [DecidableEq C] [DecidableEq I]
  {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G} {ϑ₀ : ℝ}
  {ι : A₀ × C → I} {S Λ Λ' : Finset I} {Λ₀ : Finset J₀}
  {E : A₀ × (C × B) → (J₀ → M) × (I → M)} {w : (J₀ → M) × (I → M)}
  {P : (J₀ → M) × (I → M) → ℝ} {ϑ₁ ϑ₂ r : ℝ}

theorem measurableSet_nearOn {J : Type*} [Fintype J] (hρ : Continuous ρ) (ϑ : ℝ) (Λ : Set J) :
    MeasurableSet (nearOn ρ ϑ Λ) := by
  have e : nearOn ρ ϑ Λ = ⋂ e ∈ Λ, {U : J → G | ‖ρ (U e) - 1‖ ≤ ϑ} := by
    ext U
    simp only [nearOn, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact (isClosed_biInter fun e _ ↦ isClosed_le (continuous_norm.comp
    ((hρ.comp (continuous_apply e)).sub continuous_const)) continuous_const).measurableSet

/-- The near fields are not a null set. -/
theorem nearOn_ne_zero {J : Type*} [Fintype J] (hρ : Continuous ρ) {ϑ : ℝ} (h : 0 < ϑ)
    (Λ : Set J) : (Measure.pi fun _ : J ↦ probHaar G) (nearOn ρ ϑ Λ) ≠ 0 := by
  have ho : IsOpen (Set.univ.pi fun _ : J ↦ {g : G | ‖ρ g - 1‖ < ϑ}) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦
      isOpen_lt (continuous_norm.comp (hρ.sub continuous_const)) continuous_const
  have hne : (Set.univ.pi fun _ : J ↦ {g : G | ‖ρ g - 1‖ < ϑ}).Nonempty := ⟨1, fun e _ ↦ by
    change ‖ρ 1 - 1‖ < ϑ
    rw [map_one, sub_self, norm_zero]
    exact h⟩
  have hs : (Set.univ.pi fun _ : J ↦ {g : G | ‖ρ g - 1‖ < ϑ}) ⊆ nearOn ρ ϑ Λ := fun U hU e _ ↦ by
    have k : ‖ρ (U e) - 1‖ < ϑ := hU e (Set.mem_univ e)
    exact k.le
  exact fun h0 ↦ ho.measure_ne_zero (Measure.pi fun _ : J ↦ probHaar G) hne
    (measure_mono_null hs h0)

theorem continuous_held (hρ : Continuous ρ) (hP : Continuous P) (S : Finset I) (V : J₀ → M) :
    Continuous fun U : I → G ↦ P (V, unitOn S ρ U) :=
  hP.comp (continuous_const.prodMk (continuous_unitOn S hρ))

theorem exists_abs_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {f : Ω → ℝ}
    (hf : Continuous f) : ∃ b : ℝ, ∀ U, |f U| ≤ b := by
  obtain ⟨b, hb⟩ := (isCompact_univ : IsCompact (Set.univ : Set Ω)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨b, fun U ↦ (Real.norm_eq_abs _).symm.trans_le (hb U (Set.mem_univ U))⟩

/-- A bounded measurable potential has an integrable weight on a measurable set. -/
theorem integrableOn_exp_neg {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) {b : ℝ}
    (hb : ∀ u ∈ A, |f u| ≤ b) : IntegrableOn (fun u ↦ Real.exp (-f u)) A ν := by
  refine Integrable.of_bound (C := Real.exp b)
    (Real.measurable_exp.comp hf.neg).aestronglyMeasurable
    ((ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb u hu)).1])

/-- **(5) `manyFrame_links`.** A few sets of links with the shifted potential are a `ManyFrame`. -/
theorem manyFrame_links (hρ : Continuous ρ) (hP : Continuous P) (hι : Function.Injective ι)
    {t : (A₀ → C → G) → I → G} (ht : Measurable t) (V : J₀ → M) {s : A₀ → (C → G) → ℝ}
    (hs : ∀ a, Measurable (s a)) {b : ℝ}
    (hb : ∀ a, ∀ u ∈ nearOn ρ ϑ₂ (Set.univ : Set C), |s a u| ≤ b) (hϑ₂ : 0 < ϑ₂) (ϑ₁ : ℝ)
    (Λ : Set I) :
    ManyFrame (fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Measure.pi fun _ : I ↦ probHaar G) (fun p ↦ P (V, unitOn S ρ (movedGlue ι t p)))
      (fun _ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ Λ) s where
  pot_meas := (continuous_held hρ hP S V).measurable.comp
    (measurePreserving_movedGlue (μ := probHaar G) hι ht).measurable
  int := by
    obtain ⟨b, hb⟩ := exists_abs_le (continuous_held hρ hP S V)
    exact integrableOn_univ.mp (integrableOn_exp_neg MeasurableSet.univ
      ((continuous_held hρ hP S V).measurable.comp
        (measurePreserving_movedGlue (μ := probHaar G) hι ht).measurable) fun p _ ↦ hb _)
  near_meas _ := measurableSet_nearOn hρ _ _
  near_pos _ := nearOn_ne_zero hρ hϑ₂ _
  rest_meas := measurableSet_nearOn hρ _ _
  self_meas := hs
  self_int a := integrableOn_exp_neg (measurableSet_nearOn hρ _ _) (hs a) (hb a)

/-- **(5) `clusterFrame_links`.** The same for all the sets as one cluster. -/
theorem clusterFrame_links (hρ : Continuous ρ) (hP : Continuous P) (hι : Function.Injective ι)
    {t : (A₀ → C → G) → I → G} (ht : Measurable t) (V : J₀ → M) {s : (A₀ → C → G) → ℝ}
    (hs : Measurable s) {b : ℝ}
    (hb : ∀ x ∈ Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C), |s x| ≤ b)
    (hϑ₂ : 0 < ϑ₂) (ϑ₁ : ℝ) (Λ : Set I) :
    ClusterFrame (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Measure.pi fun _ : I ↦ probHaar G) (fun p ↦ P (V, unitOn S ρ (movedGlue ι t p)))
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ Λ) s := by
  have F := (manyFrame_links (S := S) (s := fun (_ : A₀) (_ : C → G) ↦ 0) (b := 0) hρ hP hι ht V
    (fun _ ↦ measurable_const) (fun _ _ _ ↦ by rw [abs_zero]) hϑ₂ ϑ₁ Λ).frame
  exact ⟨F.pot_meas, F.int, F.near_meas, F.near_pos, F.rest_meas, hs,
    integrableOn_exp_neg F.near_meas hs hb⟩

/-- **(5) `moveOf_eq_sum`.** The first move as a linear combination of the family at the links. -/
theorem moveOf_eq_sum (y : I → G) : (moveOf T co Λ y : (J₀ → M) × (I → M)) =
    ∑ e ∈ Λ, ∑ β, co β (y e) • ((0 : J₀ → M), (Pi.single e (T β) : I → M)) := by
  refine Prod.ext ?_ (funext fun e' ↦ ?_)
  · rw [Prod.fst_sum]
    refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun β _ ↦ smul_zero _
  · have h : ∀ e, (∑ β, co β (y e) • ((0 : J₀ → M), (Pi.single e (T β) : I → M))).2 e' =
        if e' = e then linkLog T co (y e) else 0 := fun e ↦ by
      rw [Prod.snd_sum, Finset.sum_apply]
      by_cases he : e' = e
      · subst he
        rw [ite_eq_left rfl]
        unfold linkLog
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        change co β (y e') • (Pi.single e' (T β) : I → M) e' = _
        rw [Pi.single_eq_same]
      · rw [ite_eq_right he]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        change co β (y e) • (Pi.single e (T β) : I → M) e' = 0
        rw [Pi.single_eq_of_ne he, smul_zero]
    change (if e' ∈ Λ then linkLog T co (y e') else 0) = _
    rw [Prod.snd_sum, Finset.sum_apply]
    simp only [h]
    rw [Finset.sum_ite_eq]

/-- **(5) `mixed_moveOf`.** The mixed second derivative of the first move and a fixed direction is
    a measurable function of the integrated links, bounded on the near fields. -/
theorem mixed_moveOf (hL : LinkChart ρ T₀ T co ex ϑ₀) (hϑ₁ : ϑ₁ ≤ ϑ₀) :
    (Measurable fun y : I → G ↦ rightDers [(moveOf T co Λ y : (J₀ → M) × (I → M)), w] P 1) ∧
      ∃ b : ℝ, ∀ y ∈ nearOn ρ ϑ₁ (Λ : Set I),
        |rightDers [(moveOf T co Λ y : (J₀ → M) × (I → M)), w] P 1| ≤ b := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = fderiv ℝ (rightDer w P) 1 := ⟨_, rfl⟩
  have e : ∀ a : (J₀ → M) × (I → M), rightDers [a, w] P 1 = ℓ a := fun a ↦ by
    change rightDer a (rightDer w P) 1 = _
    rw [rightDer_apply, one_mul, hℓ]
  constructor
  · have k : (fun y : I → G ↦ rightDers [(moveOf T co Λ y : (J₀ → M) × (I → M)), w] P 1) =
        fun y ↦ ∑ e ∈ Λ, ∑ β, co β (y e) * ℓ ((0 : J₀ → M), (Pi.single e (T β) : I → M)) := by
      funext y
      rw [e, moveOf_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, smul_eq_mul]
    rw [k]
    exact Finset.measurable_fun_sum _ fun e' _ ↦ Finset.measurable_fun_sum _ fun β _ ↦
      ((hL.co_meas β).comp (measurable_pi_apply e')).mul_const _
  · refine ⟨‖ℓ‖ * (2 * max ϑ₁ 0), fun y hy ↦ ?_⟩
    rw [e, ← Real.norm_eq_abs]
    refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_moveOf_le hL.log_le (le_max_right _ _) (max_le hϑ₁ hL.radius_pos.le)
      fun e' he' ↦ (hy e' he').trans (le_max_left _ _)

/-- **(5) `integrableOn_restPot`.** The potential without the sets has an integrable weight on the
    near fields. -/
theorem integrableOn_restPot (hL : LinkChart ρ T₀ T co ex ϑ₀) (hρ : Continuous ρ)
    (hP : Continuous P) (hι : Function.Injective ι) (V V₁ : J₀ → M) (hϑ₁ : ϑ₁ ≤ ϑ₀) :
    IntegrableOn (fun y ↦ Real.exp (-restPot P 1 (moveOf T co Λ) w (farPot P V V₁ S ρ Λ ι) y))
      (nearOn ρ ϑ₁ (Λ : Set I)) (Measure.pi fun _ : I ↦ probHaar G) := by
  classical
  have hcut : Continuous fun U : I → G ↦ cutTo Λ ι U := continuous_pi fun e ↦ by
    unfold cutTo
    by_cases h : e ∈ Λ ∨ ∃ p, ι p = e
    · simp only [h, ↓reduceIte]
      exact continuous_apply e
    · simp only [h, ↓reduceIte]
      exact continuous_const
  have h1 := continuous_held hρ hP S V
  have h2 := (continuous_held hρ hP S V₁).comp hcut
  have h3 : Continuous fun U : I → G ↦ P (pointOf ρ (1 : J₀ → G) U) :=
    hP.comp (continuous_const.prodMk (continuous_pi fun e ↦ hρ.comp (continuous_apply e)))
  obtain ⟨b₁, hb₁⟩ := exists_abs_le h1
  obtain ⟨b₂, hb₂⟩ := exists_abs_le h2
  obtain ⟨b₃, hb₃⟩ := exists_abs_le h3
  have hg : Measurable fun y : I → G ↦ glue ι (1 : A₀ → C → G) y :=
    (measurePreserving_glue (μ := probHaar G) hι).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hk : Measurable fun (y : I → G) (e : I) ↦ if e ∈ Λ then y e else 1 :=
    measurable_pi_iff.mpr fun e ↦ by
      by_cases h : e ∈ Λ
      · simp only [h, ↓reduceIte]
        exact measurable_pi_apply e
      · simp only [h, ↓reduceIte]
        exact measurable_const
  obtain ⟨c, hc⟩ : ∃ c, c = rightDers [w, w] P 1 / 2 := ⟨_, rfl⟩
  obtain ⟨m₄, b₄, hb₄⟩ := mixed_moveOf (w := w) (P := P) (Λ := Λ) hL hϑ₁
  obtain ⟨u, hu⟩ : ∃ u : (I → G) → ℝ,
      u = fun y ↦ rightDers [(moveOf T co Λ y : (J₀ → M) × (I → M)), w] P 1 := ⟨_, rfl⟩
  rw [← hu] at m₄
  have hb₅ : ∀ y ∈ nearOn ρ ϑ₁ (Λ : Set I), |u y| ≤ b₄ := fun y hy ↦ by
    rw [hu]
    exact hb₄ y hy
  obtain ⟨h, hh⟩ : ∃ h : (I → G) → ℝ, h = fun y ↦ farPot P V V₁ S ρ Λ ι y +
      (P (pointOf ρ (1 : J₀ → G) fun e ↦ if e ∈ Λ then y e else 1) + u y + c) := ⟨_, rfl⟩
  have hm : Measurable h := by
    rw [hh]
    exact ((h1.measurable.comp hg).sub (h2.measurable.comp hg)).add
      (((h3.measurable.comp hk).add m₄).add_const c)
  have hb : ∀ y ∈ nearOn ρ ϑ₁ (Λ : Set I), |h y| ≤ b₁ + b₂ + (b₃ + b₄ + |c|) := fun y hy ↦ by
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hb₁ _) (hb₂ _)))
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hb₃ _) (hb₅ y hy))) le_rfl)))
  refine (integrableOn_exp_neg (measurableSet_nearOn hρ ϑ₁ (Λ : Set I)) hm
    hb).congr_fun (fun y hy ↦ ?_) (measurableSet_nearOn hρ _ _)
  have e1 : (expMove 1 (moveOf T co Λ y : (J₀ → M) × (I → M)) 1) =
      pointOf ρ (1 : J₀ → G) fun e ↦ if e ∈ Λ then y e else 1 := by
    rw [expMove_moveOf hL]
    refine Prod.ext rfl (funext fun e ↦ ?_)
    change ρ (if e ∈ Λ then ex ((1 : ℝ) • linkLog T co (y e)) else 1) =
      ρ (if e ∈ Λ then y e else 1)
    by_cases he : e ∈ Λ
    · rw [ite_eq_left he, ite_eq_left he, one_smul, hL.ex_eq _ (hL.log_mem _),
        hL.log_eq _ ((hy e he).trans hϑ₁)]
    · rw [ite_eq_right he, ite_eq_right he]
  have e2 : h y = farPot P V V₁ S ρ Λ ι y +
      (P (pointOf ρ (1 : J₀ → G) fun e ↦ if e ∈ Λ then y e else 1) + u y + c) := by rw [hh]
  refine congrArg (fun a ↦ Real.exp (-a)) ?_
  rw [e2, ← e1, hc, hu]
  rfl

/-- **(5) `measurePreserving_shifted`.** The glued and shifted field has the law of the links with
    the potential, when the sets and the integrated links have the law of the shifted potential. -/
theorem measurePreserving_shifted (hρ : Continuous ρ) (hP : Continuous P)
    (hι : Function.Injective ι) {t : (A₀ → C → G) → I → G} (ht : Measurable t) (V : J₀ → M) :
    MeasurePreserving (movedGlue ι t)
      (jointLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
        (Measure.pi fun _ : I ↦ probHaar G) fun p ↦ P (V, unitOn S ρ (movedGlue ι t p)))
      (linkLaw (probHaar G) fun U ↦ P (V, unitOn S ρ U)) :=
  measurePreserving_jointLaw (measurePreserving_movedGlue (μ := probHaar G) hι ht)
    (F := fun U ↦ P (V, unitOn S ρ U)) (continuous_held hρ hP S V).measurable

/-- **(5) `integral_linkLaw_own`.** The mean of a function of the fields of the sets. -/
theorem integral_linkLaw_own (hρ : Continuous ρ) (hP : Continuous P)
    (hι : Function.Injective ι) {t : (A₀ → C → G) → I → G} (ht : Measurable t) (V : J₀ → M)
    {g : (A₀ → C → G) → ℝ} (hg : Measurable g) :
    ∫ U, g (fun a c ↦ U (ι (a, c))) ∂linkLaw (probHaar G) (fun U ↦ P (V, unitOn S ρ U)) =
      ∫ p, g p.1 ∂jointLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
        (Measure.pi fun _ : I ↦ probHaar G) fun p ↦ P (V, unitOn S ρ (movedGlue ι t p)) := by
  have hθ := measurePreserving_shifted (S := S) hρ hP hι ht V
  have hm : Measurable fun U : I → G ↦ g fun a c ↦ U (ι (a, c)) :=
    hg.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun c ↦ measurable_pi_apply _)
  have h := integral_map (μ := jointLaw
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Measure.pi fun _ : I ↦ probHaar G) fun p ↦ P (V, unitOn S ρ (movedGlue ι t p)))
    hθ.measurable.aemeasurable
    (f := fun U : I → G ↦ g fun a c ↦ U (ι (a, c))) hm.aestronglyMeasurable
  rw [hθ.map_eq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ congrArg g ?_)
  funext a c
  exact glue_own hι _ _ (a, c)

/-- **(5) `rough_le`.** The fields of the sets and the integrated links are near but on an event
    whose probability is at most that of a rough link near the sets under the law of the links. -/
theorem rough_le (hL : LinkChart ρ T₀ T co ex ϑ₀) (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w)
    (hρ : Continuous ρ) (hP : Continuous P) (V : J₀ → M) (hr : r ≤ 1 / 10)
    (hϑ : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (hϑ₂ : 0 < ϑ₂)
    (hsize : ∀ x : A₀ → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) → ‖movedDir co E w x‖ ≤ r) :
    (jointLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
        (Measure.pi fun _ : I ↦ probHaar G) fun p ↦ P (V, unitOn S ρ
          (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p))).real
      ((Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) ×ˢ nearOn ρ ϑ₁ (Λ : Set I))ᶜ ≤
      (linkLaw (probHaar G) fun U ↦ P (V, unitOn S ρ U)).real
        (nearOn ρ ϑ₂ {e | e ∈ Λ ∨ ∃ p, ι p = e})ᶜ := by
  have ht := measurable_shiftOf hL H
  have hθ := measurePreserving_shifted (S := S) hρ hP H.inj ht V
  have F := (manyFrame_links (S := S) (s := fun (_ : A₀) (_ : C → G) ↦ 0) (b := 0) hρ hP H.inj ht
    V (fun _ ↦ measurable_const) (fun _ _ _ ↦ by rw [abs_zero]) hϑ₂ ϑ₁ (Λ : Set I)).frame
  have := isProbabilityMeasure_jointLaw F
  have e1 := hθ.measure_preimage
    (measurableSet_nearOn hρ ϑ₂ {e | e ∈ Λ ∨ ∃ p, ι p = e}).compl.nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← e1]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp hp' ↦ hp ?_)
  have hx : ∀ a c, ‖ρ (p.1 a c) - 1‖ ≤ ϑ₂ := fun a c ↦ by
    have k := hp' (ι (a, c)) (Or.inr ⟨(a, c), rfl⟩)
    rwa [show movedGlue ι _ p (ι (a, c)) = p.1 a c from glue_own H.inj _ _ (a, c)] at k
  refine ⟨fun a _ c _ ↦ hx a c, fun e he ↦ ?_⟩
  have k := hp' e (Or.inl he)
  have h' : ∀ q, ι q ≠ e := fun q hq ↦ H.own_rest q (by
    rw [hq]
    exact he)
  obtain ⟨g, hg⟩ : ∃ g, g = shiftOf ex Λ' (movedDir co E w p.1).2 e := ⟨_, rfl⟩
  have e2 : movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p e = p.2 e * g := by
    rw [hg]
    exact glue_off _ _ h'
  rw [e2] at k
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hsize p.1 hx)
  have hg1 : ‖ρ g⁻¹ - 1‖ ≤ 2 * r := by
    rw [hg]
    unfold shiftOf
    by_cases he' : e ∈ Λ'
    · rw [ite_eq_left he', hL.ex_inv (movedDir_mem H p.1 e)]
      have n1 : ‖-(movedDir co E w p.1).2 e‖ ≤ r := by
        rw [norm_neg]
        exact ((norm_le_pi_norm _ e).trans (norm_snd_le _)).trans (hsize p.1 hx)
      exact (hL.exp_near _ (Submodule.neg_mem _ (movedDir_mem H p.1 e)) (n1.trans hr)).trans
        (mul_le_mul_of_nonneg_left n1 zero_le_two)
    · rw [ite_eq_right he', inv_one, map_one, sub_self, norm_zero]
      linarith
  have e3 : ρ (p.2 e) = ρ (p.2 e * g) * ρ g⁻¹ := by
    rw [← map_mul, mul_inv_cancel_right]
  change ‖ρ (p.2 e) - 1‖ ≤ ϑ₁
  rw [e3]
  exact near_mul_le k hg1 hr hϑ

/-- **(5) `abs_clusterNum_sub_one_le`.** The number of the density of one cluster in a small field
    is near one. -/
theorem abs_clusterNum_sub_one_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {l : Measure Y} [IsProbabilityMeasure m] [IsProbabilityMeasure l]
    {Φ : X × Y → ℝ} {N : Set X} {M : Set Y} {s : X → ℝ} (H : ClusterFrame m l Φ N M s)
    {Φ₀ : Y → ℝ} (h0 : IntegrableOn (fun y ↦ Real.exp (-Φ₀ y)) M l) {D : X → ℝ} {ε η σ : ℝ}
    (hn : ∀ x ∈ N, ∀ y ∈ M, |Φ (x, y) - Φ₀ y - s x + D x| ≤ η) (hD : ∀ x ∈ N, |D x| ≤ ε)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (h1 : ε + η ≤ 1 / 4)
    (hσ : (jointLaw m l Φ).real (N ×ˢ M)ᶜ ≤ σ) :
    |clusterNum m l Φ Φ₀ N M s - 1| ≤ 2 * (ε + η) + σ := by
  have := isProbabilityMeasure_nearLaw H.near_pos H.self_int
  have := isProbabilityMeasure_jointLaw H
  obtain ⟨c, hc⟩ : ∃ c, c = clusterNum m l Φ Φ₀ N M s := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact clusterNum_nonneg
  have hae : ∀ᵐ x ∂nearLaw m N s, x ∈ N := nearLaw_ae H.near_meas
  have b1 : ∀ x ∈ N, c * Real.exp (-(ε + η)) ≤ clusterDensity m l Φ N M s x := fun x hx ↦ by
    have k := (clusterDensity_between H h0 hn hx).1
    rw [← hc] at k
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0).trans k
    linarith [(abs_le.mp (hD x hx)).1]
  have b2 : ∀ x ∈ N, clusterDensity m l Φ N M s x ≤ c * Real.exp (ε + η) := fun x hx ↦ by
    have k := (clusterDensity_between H h0 hn hx).2
    rw [← hc] at k
    refine k.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0)
    linarith [(abs_le.mp (hD x hx)).2]
  have iw : Integrable (clusterDensity m l Φ N M s) (nearLaw m N s) := by
    refine Integrable.of_bound (measurable_clusterDensity H).aestronglyMeasurable
      (c * Real.exp (ε + η)) (hae.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg hc0 (Real.exp_pos _).le).trans (b1 x hx))]
    exact b2 x hx
  have mass := integral_clusterDensity H
  have hq : (jointLaw m l Φ).real (N ×ˢ M) = 1 - (jointLaw m l Φ).real (N ×ˢ M)ᶜ := by
    rw [probReal_compl_eq_one_sub (H.near_meas.prod H.rest_meas), sub_sub_cancel]
  have k1 : c * Real.exp (-(ε + η)) ≤ 1 := by
    have e : ∫ _, c * Real.exp (-(ε + η)) ∂nearLaw m N s = c * Real.exp (-(ε + η)) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← e]
    refine (integral_mono_ae (integrable_const _) iw (hae.mono b1)).trans ?_
    rw [mass]
    exact measureReal_le_one
  have k2 : 1 - σ ≤ c * Real.exp (ε + η) := by
    have e : ∫ _, c * Real.exp (ε + η) ∂nearLaw m N s = c * Real.exp (ε + η) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← e]
    refine le_trans ?_ (integral_mono_ae iw (integrable_const _) (hae.mono b2))
    rw [mass, hq]
    linarith
  have hu0 : 0 ≤ ε + η := add_nonneg hε hη
  have x1 : Real.exp (ε + η) ≤ 1 + 2 * (ε + η) := by
    have k := Real.abs_exp_sub_one_le (x := ε + η) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg hu0] at k
    linarith [(abs_le.mp k).2]
  have x2 : 1 - (ε + η) ≤ Real.exp (-(ε + η)) := by linarith [Real.add_one_le_exp (-(ε + η))]
  have x3 : c = c * Real.exp (-(ε + η)) * Real.exp (ε + η) := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have x4 : c = c * Real.exp (ε + η) * Real.exp (-(ε + η)) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hσ0 : 0 ≤ σ := measureReal_nonneg.trans hσ
  have up : c ≤ 1 + 2 * (ε + η) := by
    rw [x3]
    calc c * Real.exp (-(ε + η)) * Real.exp (ε + η) ≤ 1 * Real.exp (ε + η) :=
          mul_le_mul_of_nonneg_right k1 (Real.exp_pos _).le
      _ ≤ 1 + 2 * (ε + η) := by rw [one_mul]; exact x1
  have lo : 1 - σ - (ε + η) ≤ c := by
    rw [x4]
    have hz := (Real.exp_pos (-(ε + η))).le
    have z1 := mul_le_mul_of_nonneg_right k2 hz
    have z2 : Real.exp (-(ε + η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left z2 hσ0]
  rw [← hc]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Means
/-! ## Section 6. The means of functions of the sets under the law of the links -/

section Final

/-- **(6) `abs_responseSum_le`.** The size of the response of a function to a field `h` of its
    legs. -/
theorem abs_responseSum_le {Y K J : Type*} [MeasurableSpace Y] [Fintype K] [Fintype J]
    {ν : Measure Y} [IsProbabilityMeasure ν] {f : K → Y → ℝ} {Z : Y → ℝ} {α : J → ℝ}
    {c : J → K → ℝ} (H : Response ν f Z α c) (hZm : Measurable Z) {b B : ℝ} (hZb : ∀ y, |Z y| ≤ b)
    (hf : ∀ k, Measurable (f k)) (hB : ∀ k y, Z y ≠ 0 → |f k y| ≤ B) (h : K → ℝ) {ε : ℝ}
    (hE : ∀ y, Z y ≠ 0 → |∑ k, h k * f k y| ≤ ε) :
    |∑ j, α j * (∑ k, h k * c j k) ^ 2| ≤ ε ^ 2 / 2 * ∫ y, |Z y| ∂ν := by
  have i1 : Integrable (fun y ↦ |Z y|) ν :=
    (Integrable.of_bound (C := b) hZm.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦
      (Real.norm_eq_abs _).trans_le (hZb y))).abs
  have i2 : ∀ k l, Integrable (fun y ↦ Z y * (f k y * f l y)) ν := fun k l ↦ by
    refine Integrable.of_bound (C := b * (B * B))
      (hZm.mul ((hf k).mul (hf l))).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    have hb := (abs_nonneg _).trans (hZb y)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hy : Z y = 0
    · rw [hy, abs_zero, zero_mul]
      exact mul_nonneg hb (mul_self_nonneg B)
    · exact mul_le_mul (hZb y) (mul_le_mul (hB k y hy) (hB l y hy) (abs_nonneg _)
        ((abs_nonneg _).trans (hB k y hy))) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb
  have e1 : ∫ y, Z y * (∑ k, h k * f k y) ^ 2 ∂ν = 2 * ∑ j, α j * (∑ k, h k * c j k) ^ 2 := by
    have e : ∀ y, Z y * (∑ k, h k * f k y) ^ 2 =
        ∑ k, ∑ l, h k * h l * (Z y * (f k y * f l y)) := fun y ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have e2 : ∀ k, ∫ y, ∑ l, h k * h l * (Z y * (f k y * f l y)) ∂ν =
        ∑ l, h k * h l * (2 * ∑ j, α j * (c j k * c j l)) := fun k ↦ by
      rw [integral_finsetSum _ fun l _ ↦ (i2 k l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, H.two]
    have e3 : ∀ j, (∑ k, h k * c j k) ^ 2 = ∑ k, ∑ l, h k * h l * (c j k * c j l) := fun j ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [e]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (i2 k l).const_mul _]
    simp only [e2, e3, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e4 : |∫ y, Z y * (∑ k, h k * f k y) ^ 2 ∂ν| ≤ ε ^ 2 * ∫ y, |Z y| ∂ν := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ abs_nonneg _)
      (i1.const_mul _) (Filter.Eventually.of_forall fun y ↦ ?_)
    change |Z y * (∑ k, h k * f k y) ^ 2| ≤ ε ^ 2 * |Z y|
    by_cases hy : Z y = 0
    · rw [hy, zero_mul, abs_zero, mul_zero]
    · rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hE y hy) 2)
        (abs_nonneg _)
  rw [e1, abs_mul, abs_of_pos two_pos] at e4
  linarith

/-- **(6) `setIntegral_abs_le`.** The integral of the modulus of a bounded function over a set. -/
theorem setIntegral_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {b σ : ℝ} (hb : ∀ x, |f x| ≤ b) (hb0 : 0 ≤ b) {A : Set Ω} (hA : μ.real A ≤ σ) :
    ∫ x in A, |f x| ∂μ ≤ b * σ := by
  have k := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := A) (f := fun x ↦ |f x|) (C := b)
    (measure_lt_top μ A) fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact hb x
  exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans k).trans
    (mul_le_mul_of_nonneg_left hA hb0))

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing M]
  [NormedAlgebra ℝ M] [CompleteSpace M] {A₀ C B I J₀ J : Type*} [Fintype A₀] [Fintype C]
  [Fintype B] [Fintype I] [Fintype J₀] [Fintype J] [DecidableEq A₀] [DecidableEq C]
  [DecidableEq I] {ρ : G →* M} {T₀ : Submodule ℝ M} {T : B → M} {co : B → G → ℝ} {ex : M → G}
  {ϑ₀ : ℝ} {S Λ Λ' : Finset I} {Λ₀ : Finset J₀} {w : (J₀ → M) × (I → M)}
  {P : (J₀ → M) × (I → M) → ℝ} {ϑ₁ ϑ₂ r ε η σ b : ℝ}

theorem abs_selfPot_le {X K : Type*} [Fintype K] (H : K → K → ℝ) {F : K → X → ℝ} {x : X}
    (hF : ∀ k, |F k x| ≤ 1) : |selfPot H F x| ≤ ∑ k, ∑ l, |H k l| := by
  have h0 : 0 ≤ ∑ k, ∑ l, |H k l| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : |∑ k, ∑ l, F k x * F l x * H k l| ≤ ∑ k, ∑ l, |H k l| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul (hF k) (hF l) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  unfold selfPot
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

theorem abs_selfForm_le {K : Type*} [Fintype K] (H : Fin 4 × K → Fin 4 × K → ℝ) (i : Fin 4)
    {u : K → ℝ} (hu : ∀ k, |u k| ≤ 1) :
    |selfForm H i u| ≤ ∑ i, ∑ k, ∑ l, |H (i, k) (i, l)| := by
  have h0 : ∀ i, 0 ≤ ∑ k, ∑ l, |H (i, k) (i, l)| := fun i ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : |∑ k, ∑ l, H (i, k) (i, l) * u k * u l| ≤ ∑ k, ∑ l, |H (i, k) (i, l)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_mul (hu k) (hu l) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have h2 := Finset.single_le_sum (f := fun i ↦ ∑ k, ∑ l, |H (i, k) (i, l)|) (fun i _ ↦ h0 i)
    (Finset.mem_univ i)
  unfold selfForm pairForm
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h3 := h0 i
  linarith

/-- **(6) `abs_mean_sub_response_of_links`.** THE MEAN OF A FUNCTION OF THE FIELDS OF A FEW SETS OF
    LINKS UNDER THE LAW OF ALL LINKS is its response to the linear form of the background: with `ν`
    the law of the sets alone, `h` minus the second derivative of the potential at the unit field
    between the background and the lifted coordinates, and `σ` the probability of a rough link near
    the sets, the mean is `∑ j, α j (h · c j)²` within
    `(4 ε³ + 10 η + σ) ∫ |Z| dν + b σ`. -/
theorem abs_mean_sub_response_of_links {ι : A₀ × C → I} {E : A₀ × (C × B) → (J₀ → M) × (I → M)}
    (hL : LinkChart ρ T₀ T co ex ϑ₀) (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (hρ : Continuous ρ)
    (hP : Continuous P) (V V₁ : J₀ → M) (hr : r ≤ 1 / 10)
    (hϑ : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (hϑ₂ : 0 < ϑ₂) (hϑ₁ : ϑ₁ ≤ ϑ₀) (hϑ₂1 : ϑ₂ ≤ 1 / 2)
    (hsize : ∀ x : A₀ → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) → ‖movedDir co E w x‖ ≤ r)
    (hN : NearMoves P 1 (moveOf T co Λ) E w (farPot P V V₁ S ρ Λ ι)
      (fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1))
      (fun p ↦ P (V, unitOn S ρ
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ (Λ : Set I)) η)
    {Z : (A₀ → C → G) → ℝ} {α : J → ℝ} {c : J → A₀ × (C × B) → ℝ} (hZm : Measurable Z)
    (hZb : ∀ x, |Z x| ≤ b)
    (hZo : ∀ x, x ∉ (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) → Z x = 0)
    (HR : Response (nearLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (selfPot (hess P 1 E)
        fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1)))
      (fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1)) Z α c)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (hE : ∀ x : A₀ → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) →
      |∑ i, backNum P 1 E w i * co i.2.2 (x i.1 i.2.1)| ≤ ε)
    (hσ : (linkLaw (probHaar G) fun U ↦ P (V, unitOn S ρ U)).real
      (nearOn ρ ϑ₂ {e | e ∈ Λ ∨ ∃ p, ι p = e})ᶜ ≤ σ) :
    |∫ U, Z (fun a c ↦ U (ι (a, c))) ∂linkLaw (probHaar G) (fun U ↦ P (V, unitOn S ρ U)) -
        ∑ j, α j * (∑ i, backNum P 1 E w i * c j i) ^ 2| ≤
      (4 * ε ^ 3 + 10 * η + σ) *
        ∫ x, |Z x| ∂nearLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
          (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (selfPot (hess P 1 E)
            fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1)) + b * σ := by
  have ht := measurable_shiftOf hL H
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hsize (fun _ _ ↦ 1) fun _ _ ↦ by
    rw [map_one, sub_self, norm_zero]
    exact hϑ₂.le)
  have hϑ₂0 : ϑ₂ ≤ ϑ₀ := by linarith
  have hf : ∀ i : A₀ × (C × B), Measurable fun x : A₀ → C → G ↦ co i.2.2 (x i.1 i.2.1) := fun i ↦
    (hL.co_meas i.2.2).comp ((measurable_pi_apply i.2.1).comp (measurable_pi_apply i.1))
  have hnear : ∀ x ∈ Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C), ∀ a c,
      ‖ρ (x a c) - 1‖ ≤ ϑ₂ := fun x hx a c ↦ hx a (Set.mem_univ a) c (Set.mem_univ c)
  have hB : ∀ i : A₀ × (C × B), ∀ x ∈ Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C),
      |co i.2.2 (x i.1 i.2.1)| ≤ 1 := fun i x hx ↦ by
    have k := hnear x hx i.1 i.2.1
    refine (hL.co_le i.2.2 _ (k.trans hϑ₂0)).trans ?_
    linarith
  have hsm : Measurable (selfPot (hess P 1 E)
      fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1)) := by
    unfold selfPot
    exact (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
      ((hf i).mul (hf j)).mul_const _).div_const _
  have HF := clusterFrame_links (S := S) hρ hP H.inj ht V hsm
    (fun x hx ↦ abs_selfPot_le (hess P 1 E) fun i ↦ hB i x hx) hϑ₂ ϑ₁ (Λ : Set I)
  have h0 := integrableOn_restPot (S := S) (Λ := Λ) (w := w) hL hρ hP H.inj V V₁ hϑ₁
  have hmass := (rough_le hL H hρ hP V hr hϑ hϑ₂ hsize).trans hσ
  have := isProbabilityMeasure_nearLaw HF.near_pos HF.self_int
  have := isProbabilityMeasure_jointLaw HF
  have hσ0 : 0 ≤ σ := measureReal_nonneg.trans hσ
  have hZi : Integrable Z (nearLaw (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (selfPot (hess P 1 E)
        fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1))) :=
    Integrable.of_bound (C := b) hZm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦
      (Real.norm_eq_abs _).trans_le (hZb x))
  have hZ' : ∀ x, Z x ≠ 0 → x ∈ Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C) :=
    fun x hx ↦ by
      by_contra h
      exact hx (hZo x h)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hZb fun _ _ ↦ 1)
  have hE' : ∀ x ∈ Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C),
      |∑ i, backNum P 1 E w i * co i.2.2 (x i.1 i.2.1)| ≤ ε := fun x hx ↦ hE x (hnear x hx)
  have k1 := abs_mean_sub_response_le_of_moves hN HF h0 HR hZm hZi hZo hf hB hη0 hη hε hE'
    (Integrable.of_bound (C := b) (hZm.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hZb p.1)))
    (τ := b * σ) (setIntegral_abs_le (f := fun p : (A₀ → C → G) × (I → G) ↦ Z p.1)
      (fun p ↦ hZb p.1) hb0 hmass)
  have k2 := abs_clusterNum_sub_one_le HF h0 (D := fun x ↦
    ∑ i, backNum P 1 E w i * co i.2.2 (x i.1 i.2.1)) (fun x hx y hy ↦ hN.abs_sub_le hx hy) hE'
    hε0 hη0 (by linarith) hmass
  have k3 := abs_responseSum_le HR hZm hZb hf (B := 1) (fun i x hx ↦ hB i x (hZ' x hx))
    (backNum P 1 E w) fun x hx ↦ hE' x (hZ' x hx)
  rw [← integral_linkLaw_own (S := S) hρ hP H.inj ht V hZm] at k1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = clusterNum
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Measure.pi fun _ : I ↦ probHaar G) (fun p ↦ P (V, unitOn S ρ
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (restPot P 1 (moveOf T co Λ) w (farPot P V V₁ S ρ Λ ι))
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ (Λ : Set I))
      (selfPot (hess P 1 E) fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦
        co i.2.2 (x i.1 i.2.1)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ j, α j * (∑ i, backNum P 1 E w i * c j i) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ x, |Z x| ∂nearLaw
      (Measure.pi fun _ : A₀ ↦ Measure.pi fun _ : C ↦ probHaar G)
      (Set.univ.pi fun _ : A₀ ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (selfPot (hess P 1 E)
        fun (i : A₀ × (C × B)) (x : A₀ → C → G) ↦ co i.2.2 (x i.1 i.2.1)) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [← hc₀, ← hs, ← hQ] at k1
  rw [← hc₀] at k2
  rw [← hs, ← hQ] at k3
  rw [← hs, ← hQ]
  have k4 : |(c₀ - 1) * s| ≤ (ε ^ 3 + η + σ) * Q := by
    rw [abs_mul]
    refine (mul_le_mul k2 k3 (abs_nonneg _) (by positivity)).trans ?_
    have a1 : (2 * (ε + η) + σ) * (ε ^ 2 / 2 * Q) =
        (ε ^ 3 + η * ε ^ 2 + σ * (ε ^ 2 / 2)) * Q := by ring
    rw [a1]
    have a2 : ε ^ 2 ≤ 1 := by nlinarith
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have a3 := mul_le_mul_of_nonneg_left a2 hη0
    have a4 : σ * (ε ^ 2 / 2) ≤ σ * 1 := mul_le_mul_of_nonneg_left (by linarith) hσ0
    linarith
  have a5 : ∀ I₀ : ℝ, I₀ - s = (I₀ - c₀ * s) + (c₀ - 1) * s := fun I₀ ↦ by ring
  rw [a5]
  refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans (le_of_eq ?_))
  ring

/-- **(6) `nearValues_of_links`.** THE MEANS OF THE PRODUCTS OF FUNCTIONS OF FOUR SETS OF LINKS
    UNDER THE LAW OF ALL LINKS are near numbers that are free of the background: the pair forms are
    minus the second derivative of the potential at the unit field between two lifted
    coordinates. -/
theorem nearValues_of_links {ι : Fin 4 × C → I} {E : Fin 4 × (C × B) → (J₀ → M) × (I → M)}
    (hL : LinkChart ρ T₀ T co ex ϑ₀) (H : SetFrame T₀ T ι S Λ Λ' Λ₀ E w) (hρ : Continuous ρ)
    (hP : Continuous P) (V V₁ : J₀ → M) (hr : r ≤ 1 / 10)
    (hϑ : 2 * ϑ₂ + 2 * r ≤ ϑ₁) (hϑ₂ : 0 < ϑ₂) (hϑ₁ : ϑ₁ ≤ ϑ₀) (hϑ₂1 : ϑ₂ ≤ 1 / 2)
    (hsize : ∀ x : Fin 4 → C → G, (∀ a c, ‖ρ (x a c) - 1‖ ≤ ϑ₂) → ‖movedDir co E w x‖ ≤ r)
    (hN : NearMoves P 1 (moveOf T co Λ) E w (farPot P V V₁ S ρ Λ ι)
      (fun (i : Fin 4 × (C × B)) (x : Fin 4 → C → G) ↦ co i.2.2 (x i.1 i.2.1))
      (fun p ↦ P (V, unitOn S ρ
        (movedGlue ι (fun x ↦ shiftOf ex Λ' (movedDir co E w x).2) p)))
      (Set.univ.pi fun _ : Fin 4 ↦ nearOn ρ ϑ₂ (Set.univ : Set C)) (nearOn ρ ϑ₁ (Λ : Set I)) η)
    {Z : Fin 4 → (C → G) → ℝ} {α : Fin 4 → J → ℝ} {c : Fin 4 → J → C × B → ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hb1 : 1 ≤ b) (hZb : ∀ i u, |Z i u| ≤ b)
    (hZo : ∀ i u, u ∉ nearOn ρ ϑ₂ (Set.univ : Set C) → Z i u = 0)
    (hZ1 : ∀ i, ∫ u, |Z i u| ∂nearLaw (Measure.pi fun _ : C ↦ probHaar G)
      (nearOn ρ ϑ₂ (Set.univ : Set C))
      (fun u ↦ selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1)) ≤ 1)
    (HR : ∀ i, Response (nearLaw (Measure.pi fun _ : C ↦ probHaar G)
      (nearOn ρ ϑ₂ (Set.univ : Set C))
      fun u ↦ selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1))
      (fun (k : C × B) (u : C → G) ↦ co k.2 (u k.1)) (Z i) (α i) (c i))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hη0 : 0 ≤ η) (hrest : 9 * η + b ^ 4 * σ ≤ 1 / 2)
    (hE : ∀ x : Fin 4 → C → G, (∀ i, x i ∈ nearOn ρ ϑ₂ (Set.univ : Set C)) →
      |pairSum (pairNum (crossForm (hess P 1 E))) (fun i (k : C × B) ↦ co k.2 (x i k.1)) +
        ∑ i, ∑ k : C × B, backNum P 1 E w (i, k) * co k.2 (x i k.1)| ≤ ε)
    (hσ : (linkLaw (probHaar G) fun U ↦ P (V, unitOn S ρ U)).real
      (nearOn ρ ϑ₂ {e | e ∈ Λ ∨ ∃ p, ι p = e})ᶜ ≤ σ) :
    NearValues (crossForm (hess P 1 E)) α c ε (9 * η + b ^ 4 * σ) fun s ↦
      ∫ U, ∏ i ∈ s, Z i (fun c ↦ U (ι (i, c)))
        ∂linkLaw (probHaar G) fun U ↦ P (V, unitOn S ρ U) := by
  have ht := measurable_shiftOf hL H
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hsize (fun _ _ ↦ 1) fun _ _ ↦ by
    rw [map_one, sub_self, norm_zero]
    exact hϑ₂.le)
  have hϑ₂0 : ϑ₂ ≤ ϑ₀ := by linarith
  have hf : ∀ (_ : Fin 4) (k : C × B), Measurable fun u : C → G ↦ co k.2 (u k.1) := fun _ k ↦
    (hL.co_meas k.2).comp (measurable_pi_apply k.1)
  have hB : ∀ (_ : Fin 4) (k : C × B), ∀ u ∈ nearOn ρ ϑ₂ (Set.univ : Set C),
      |co k.2 (u k.1)| ≤ 1 := fun _ k u hu ↦ by
    have h := hu k.1 (Set.mem_univ _)
    refine (hL.co_le k.2 _ (h.trans hϑ₂0)).trans ?_
    linarith
  have hsm : ∀ i : Fin 4, Measurable fun u : C → G ↦
      selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1) := fun i ↦ by
    unfold selfForm pairForm
    exact (Finset.measurable_fun_sum _ fun k _ ↦ Finset.measurable_fun_sum _ fun l _ ↦
      ((hf i k).const_mul _).mul (hf i l)).div_const _
  have HF := manyFrame_links (S := S) hρ hP H.inj ht V hsm
    (fun i u hu ↦ abs_selfForm_le (hess P 1 E) i fun k ↦ hB i k u hu) hϑ₂ ϑ₁ (Λ : Set I)
  have h0 := integrableOn_restPot (S := S) (Λ := Λ) (w := w) hL hρ hP H.inj V V₁ hϑ₁
  have hmass := (rough_le hL H hρ hP V hr hϑ hϑ₂ hsize).trans hσ
  have hσ0 : 0 ≤ σ := measureReal_nonneg.trans hσ
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have := isProbabilityMeasure_jointLaw HF.frame
  have : ∀ i, IsProbabilityMeasure (nearLaw (Measure.pi fun _ : C ↦ probHaar G)
      (nearOn ρ ϑ₂ (Set.univ : Set C)) fun u ↦
        selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1)) := fun i ↦
    isProbabilityMeasure_nearLaw (HF.near_pos i) (HF.self_int i)
  have law := clusterLaw_of_moves (f := fun (_ : Fin 4) (k : C × B) (u : C → G) ↦ co k.2 (u k.1))
    hN HF h0 hf (B := 1) le_rfl hB hε0 hε hη0 hrest hE
    (hmass.trans (le_mul_of_one_le_left hσ0 (one_le_pow₀ hb1)))
  have hZi : ∀ i, Integrable (Z i) (nearLaw (Measure.pi fun _ : C ↦ probHaar G)
      (nearOn ρ ϑ₂ (Set.univ : Set C)) fun u ↦
        selfForm (hess P 1 E) i fun k ↦ co k.2 (u k.1)) := fun i ↦
    Integrable.of_bound (C := b) (hZm i).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦
      (Real.norm_eq_abs _).trans_le (hZb i u))
  have hprod : ∀ (s : Finset (Fin 4)) (x : Fin 4 → C → G), |∏ i ∈ s, Z i (x i)| ≤ b ^ 4 :=
    fun s x ↦ by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hZb i (x i)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hb1 ((Finset.card_le_univ s).trans (le_of_eq (Fintype.card_fin 4)))
  have hpm : ∀ s : Finset (Fin 4), Measurable fun x : Fin 4 → C → G ↦ ∏ i ∈ s, Z i (x i) :=
    fun s ↦ Finset.measurable_fun_prod _ fun i _ ↦ (hZm i).comp (measurable_pi_apply i)
  have e9 : 9 * η + b ^ 4 * σ = 3 * (3 * η) + b ^ 4 * σ := by ring
  rw [e9]
  refine nearValues_of_law law hZm hZi hZo hZ1 HR fun s _ ↦ ?_
  have e1 := integral_linkLaw_own (S := S) hρ hP H.inj ht V (hpm s)
  refine le_trans (le_of_eq (congrArg abs (congrArg (· - _) e1))) ?_
  refine abs_mean_sub_law_le HF (G := fun x ↦ ∏ i ∈ s, Z i (x i))
    (Integrable.of_bound (C := b ^ 4) ((hpm s).comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hprod s p.1))) ?_
  exact setIntegral_abs_le (f := fun p : (Fin 4 → C → G) × (I → G) ↦ ∏ i ∈ s, Z i (p.1 i))
    (fun p ↦ hprod s p.1) (pow_nonneg hb0 4) hmass

end Final
end

end Aperanton.LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D
