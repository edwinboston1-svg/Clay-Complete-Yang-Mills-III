/-
  Aperanton.TouchSplitPocketWeightByRemovalInequality4D
  The one-rung conditional weight that every cell of a set is bad is at most the constants of
  the POCKET REGION alone times exp (mean gluing cost under the weight of the rest minus the
  gain of the bad cells): root 939's removal inequality tied to the density of one block step by
  the split of the fine links into the links that touch the pocket region and the rest.
-/
import Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D
import Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D

/-!
# The pocket weight at the touch split

## What it binds

The density `stapledBlockKer * wilsonBoltzmann4D` of one block step at a fixed coarse field,
through the one-rung integral `stepSetIntegral` and the one-rung conditional mean
`stepSetCondExpect` over a decidable set `S` of fine links (roots 894, 898), the link kernel
`stapledLinkKer` and its 192 stapled paths, the mean path deficit `stapledPathDeficit` of
root 918, the plaquette holonomies, the bad cells of root 923, and the removal inequality of
root 939 for the product Haar measure of `S`.

## What the module proves

* `TSW0` (`continuous_stapledPathDeficit_field`, `continuous_stapledLinkKer_field`). The mean
  path deficit and the link kernel of a coarse link are continuous in the fine field.
* `TSW1` (`stapledPathHolonomy_congr_ends`, `stapledLinkKer_congr_ends`). THE LINKS A KERNEL
  READS: a stapled path of a coarse link `ℓ`, and with it the kernel of `ℓ`, reads only fine
  links with BOTH ends in the two blocks of `ℓ` (the library's pair lemma asks agreement at
  every link based in the two blocks).
* `TSW2` (`linkTouchesRegion`, `plaqTouchesRegion`, `plaquetteHolonomy4D_congr_off_touch`,
  `stapledLinkKer_congr_off_touch`, `plaqTouchesRegion_empty`, `regActiveCoarseLinks_empty`).
  THE TOUCH SPLIT: a fine link touches a region of blocks when one of its two ends is in a
  block of the region; a plaquette touches it when one of its four corners is. Two fine fields
  that agree at every link that does not touch the region have the same holonomy at every
  plaquette that does not touch it and the same kernel at every coarse link that is not active
  for it.
* `TSW3` (`touchFactor`, `restFactor`, `touchCost`, `touchFactor_pos`, `restFactor_pos`,
  `blockStepDensity_eq_touch_mul_rest`, `restFactor_congr_off_touch`, `continuous_touchFactor`,
  `continuous_restFactor`, `continuous_touchCost`, `touchCost_empty`). THE FACTORIZATION:
  the density of the block step is `exp (β d |touch|)` times `touchFactor` (the kernels of the
  active coarse links times `exp (-β Σ deficits)` over the plaquettes that touch the region)
  times `restFactor` (the other kernels and plaquettes), and `restFactor` does not read the
  links that touch the region.
* `TSW4` (`touchFactor_le_of_badCells`, `exp_neg_touchCost_le_touchFactor`,
  `touchCost_le_of_linkwise`). THE GAIN AND THE FILLING: at a field at which every cell of
  `B ⊆ Λ` is bad, `touchFactor ≤ C_K^|active| exp (-|B| min (β δ_f) (a (δ_w / 2 - 128 δ_f)))`;
  at every field `exp (-touchCost) ≤ touchFactor`; and the cost at a field link-wise within `ε`
  of a reference field is at most `(1 + θ)` times the cost of the reference plus
  `(1 + τ) (16 β |touch| + 112 a |active|) ε`.
* `TSW5` (`glueSplit`, `touchHole`, `touchPatch`, `restWeight`, `gluingCost`,
  `removal_inequality_linkSet_of_integrands`, `touchSplit_removal_stepSetIntegral_le`,
  `touchSplit_pocket_stepSetCondExpect_le`). THE POCKET WEIGHT AT THE TOUCH SPLIT. For a
  region `Λ` of blocks, cells `B ⊆ Λ`, a measurable event `A` on which every cell of `B` is
  bad, a set `S` of fine links, a filling `c` of the hole (the links of `S` that touch `Λ`) and
  a measurable `g` with values in `[0, 1]` that does not read the links that touch `Λ`: FROM
  the hypothesis that the integral of `restWeight * gluingCost` over the rest is at most `c̄`
  times the integral of `restWeight` (`restWeight` the factor of the rest times `g`, at the
  hole frozen at `c`; `gluingCost` the cost `touchCost` of `Λ` at the same field),
  `(Haar mass of the ε-ball of c) * ∫ ρ 1_A g ≤
     C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m) * ∫ ρ g`,
  `m = min (β δ_f) (a (δ_w / 2 - 128 δ_f))`; and for `g = 1`: the one-rung conditional weight
  of `A` is at most that constant times `(M^(2 d²))^|hole|`.

## How it meets the other roots

It is part (c) of the rung theorem (the proof line's 16.36 to 16.42), in the form asked by the
obstruction of 16.36 (b): root 923 bounds the weight of a set of bad cells with the constants
of the WHOLE region of the one-rung mean and with the cost of a reference patch glued to the
outside as a SUPREMUM; here every constant is of the pocket region `Λ` alone (its active coarse
links, its plaquettes, the links of the hole), and the gluing cost enters as its MEAN under the
weight of the rest. The split is the one of the other session's handover of 2026-12-08: the hole
is every link with an end in `Λ`, so that the weight of the rest is the weight of the lattice
with the blocks of `Λ` deleted and no link of the rest loses all of its plaquettes.

## Its strength

`touchSplit_removal_stepSetIntegral_le` and `touchSplit_pocket_stepSetCondExpect_le` take the
mean gluing cost `c̄` as a hypothesis: the statement (EQ) of the proof line's 16.39, here the
inequality `∫ restWeight * gluingCost ≤ c̄ ∫ restWeight`. The other statements have no hypothesis
beyond their domains.

## The domain of the theorems

`TSW0` to `TSW3`: every compact group with its Haar measure, every continuous unitary
representation, every doubled 4D torus `Nf = 2 Nc`, every region, coarse field and fine field.
`TSW4`: `a ≥ 0`, `β ≥ 0`, `d ≥ 1`, `0 ≤ δ_f`, `256 δ_f ≤ δ_w`, `θ > 0`, `θ τ = 1`, `ε ≥ 0`.
`TSW5`: the same, every decidable set `S` of fine links, every configuration outside `S`, every
filling `c` of the hole; `M ≥ 1`, `4 d² < ε M²` for the conditional weight.
-/

set_option autoImplicit false

namespace Aperanton.TouchSplitPocketWeightByRemovalInequality4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

noncomputable section

/-! ## Section 0 (`TSW0`). The stapled paths: continuity in the fine field -/

private lemma continuous_condStepHol_tsw (G : Type*) [Group G] [TopologicalSpace G]
    {Nf : Fin 4 → ℕ} (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · exact continuous_const
  · exact continuous_apply (y, ν)

private lemma continuous_fwdTransPath_tsw (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  exact (((continuous_condStepHol_tsw G _ _ _).mul (continuous_condStepHol_tsw G _ _ _)).mul
    (continuous_condStepHol_tsw G _ _ _)).mul (continuous_condStepHol_tsw G _ _ _)

private lemma continuous_stapledPathHolonomy_tsw (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathHolonomy U ℓ η σ := by
  unfold stapledPathHolonomy longTwoStep
  exact ((continuous_fwdTransPath_tsw G _ η σ).mul
    ((continuous_apply _).mul (continuous_apply _))).mul
    (continuous_fwdTransPath_tsw G _ η σ).inv

/-- **`TSW0` (`continuous_stapledPathDeficit_field`).** The mean path deficit of a coarse link
    at a fixed coarse value is continuous in the fine field. -/
theorem continuous_stapledPathDeficit_field (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ}
    (ℓ : Link4D Nc) (v : G) :
    Continuous fun U : Link4D Nf → G ↦ stapledPathDeficit R U ℓ v := by
  unfold stapledPathDeficit
  refine continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_))
  exact (continuous_charPlaq G R).comp
    ((continuous_stapledPathHolonomy_tsw G ℓ η σ).inv.mul continuous_const)

/-- **`TSW0` (`continuous_stapledLinkKer_field`).** The link kernel of a coarse link at a fixed
    coarse value is continuous in the fine field. -/
theorem continuous_stapledLinkKer_field (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) (ℓ : Link4D Nc) (v : G) :
    Continuous fun U : Link4D Nf → G ↦ stapledLinkKer G s a U ℓ v := by
  have hact : Continuous fun U : Link4D Nf → G ↦ stapledLinkAct s a U ℓ v := by
    simp_rw [stapledLinkAct_def]
    refine continuous_const.mul
      (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦ ?_)
    exact hs.comp ((continuous_stapledPathHolonomy_tsw G ℓ η σ).inv.mul continuous_const)
  unfold stapledLinkKer
  exact (Real.continuous_exp.comp hact).div (continuous_stapledLinkNorm G Nf Nc hs a ℓ)
    (fun U ↦ (stapledLinkNorm_pos G hs a U ℓ).ne')

/-! ## Section 1 (`TSW1`). The links a stapled path reads -/

private lemma shiftSite4D_blockSite4D_false_tsw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_blockSite4D_false_tsw {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (b : Bool)
    (hb : b = true → ξ ν = false) :
    condStepSite (blockSite4D (Nf := Nf) z ξ) ν b =
      blockSite4D (Nf := Nf) z (Function.update ξ ν (b || ξ ν)) := by
  cases b
  · simp only [condStepSite, Bool.cond_false, Bool.false_or]
    rw [Function.update_eq_self]
  · dsimp only [condStepSite, Bool.cond_true, Bool.true_or]
    exact shiftSite4D_blockSite4D_false_tsw z (hb rfl)

private lemma fwdTransPath_congr_ends_tsw {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → G} (w : Site4D Nc)
    (hU : ∀ e : Link4D Nf, fineBlock4D hNf e.1 = w →
      fineBlock4D hNf (shiftSite4D e.1 e.2) = w → U₁ e = U₂ e)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath U₁ (dblSite4D (Nf := Nf) w) η σ =
      fwdTransPath U₂ (dblSite4D (Nf := Nf) w) η σ := by
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  let ζ1 : Fin 4 → Bool := Function.update ζ0 (σ 0) (η (σ 0) || ζ0 (σ 0))
  let ζ2 : Fin 4 → Bool := Function.update ζ1 (σ 1) (η (σ 1) || ζ1 (σ 1))
  let ζ3 : Fin 4 → Bool := Function.update ζ2 (σ 2) (η (σ 2) || ζ2 (σ 2))
  have h1_ζ : η (σ 1) = true → ζ1 (σ 1) = false := fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ1, ζ0, hne]
  have h2_ζ : η (σ 2) = true → ζ2 (σ 2) = false := fun _ ↦ by
    have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ2, ζ1, ζ0, hne21, hne20]
  have h3_ζ : η (σ 3) = true → ζ3 (σ 3) = false := fun _ ↦ by
    have hne32 : σ 3 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    have hne30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
    simp [ζ3, ζ2, ζ1, ζ0, hne32, hne31, hne30]
  have hy0 : dblSite4D (Nf := Nf) w = blockSite4D (Nf := Nf) w ζ0 :=
    (blockSite4D_zeroParity w).symm
  have hs0 := condStepSite_blockSite4D_false_tsw (Nf := Nf) w (ξ := ζ0) (ν := σ 0)
    (η (σ 0)) (fun _ ↦ rfl)
  have hs1 := condStepSite_blockSite4D_false_tsw (Nf := Nf) w (ξ := ζ1) (ν := σ 1)
    (η (σ 1)) h1_ζ
  have hs2 := condStepSite_blockSite4D_false_tsw (Nf := Nf) w (ξ := ζ2) (ν := σ 2)
    (η (σ 2)) h2_ζ
  have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool), (b = true → ζ ν = false) →
      condStepHol U₁ (blockSite4D (Nf := Nf) w ζ) ν b =
        condStepHol U₂ (blockSite4D (Nf := Nf) w ζ) ν b := fun ζ ν b hb ↦ by
    cases b
    · rfl
    · dsimp only [condStepHol, Bool.cond_true]
      refine hU _ (fineBlock4D_blockSite4D hNf w ζ) ?_
      change fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) w ζ) ν) = w
      rw [shiftSite4D_blockSite4D_false_tsw w (hb rfl)]
      exact fineBlock4D_blockSite4D hNf w _
  have hc0 := hc ζ0 (σ 0) (η (σ 0)) (fun _ ↦ rfl)
  have hc1 := hc ζ1 (σ 1) (η (σ 1)) h1_ζ
  have hc2 := hc ζ2 (σ 2) (η (σ 2)) h2_ζ
  have hc3 := hc ζ3 (σ 3) (η (σ 3)) h3_ζ
  unfold fwdTransPath
  dsimp only
  rw [hy0, hs0, hs1, hs2, hc0, hc1, hc2, hc3]

/-- **`TSW1` (`stapledPathHolonomy_congr_ends`).** A stapled path of a coarse link `ℓ` reads
    only fine links with both ends in the two blocks `ℓ.1` and `shiftSite4D ℓ.1 ℓ.2`. -/
theorem stapledPathHolonomy_congr_ends {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U₁ ℓ η σ = stapledPathHolonomy U₂ ℓ η σ := by
  have hη0 : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  have hf1 := fwdTransPath_congr_ends_tsw hNf ℓ.1
    (fun e he he' ↦ hU e (Or.inl he) (Or.inl he')) η σ
  have hf2 := fwdTransPath_congr_ends_tsw hNf (shiftSite4D ℓ.1 ℓ.2)
    (fun e he he' ↦ hU e (Or.inr he) (Or.inr he')) η σ
  have hb : fineBlock4D hNf (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) = ℓ.1 := by
    rw [shiftSite4D_blockSite4D_false_tsw ℓ.1 hη0]
    exact fineBlock4D_blockSite4D hNf ℓ.1 _
  have he1 : U₁ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) =
      U₂ (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) :=
    hU _ (Or.inl (fineBlock4D_blockSite4D hNf ℓ.1 η)) (Or.inl hb)
  have he2 : U₁ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) =
      U₂ (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2) := by
    refine hU _ (Or.inl hb) ?_
    rcases fineBlock4D_shiftSite4D_eq_or_shift hNf
      (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2) ℓ.2 with h | h
    · exact Or.inl (h.trans hb)
    · exact Or.inr (h.trans (congrArg (fun x ↦ shiftSite4D x ℓ.2) hb))
  have hlong : longTwoStep U₁ (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 =
      longTwoStep U₂ (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2 := by
    unfold longTwoStep
    rw [he1, he2]
  unfold stapledPathHolonomy
  rw [hf1, hf2, hlong]

/-- **`TSW1` (`stapledLinkKer_congr_ends`).** The link kernel of a coarse link `ℓ` reads only
    fine links with both ends in the two blocks of `ℓ`. -/
theorem stapledLinkKer_congr_ends (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    {U₁ U₂ : Link4D Nf → G} (ℓ : Link4D Nc)
    (hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      (fineBlock4D hNf (shiftSite4D e.1 e.2) = ℓ.1 ∨
        fineBlock4D hNf (shiftSite4D e.1 e.2) = shiftSite4D ℓ.1 ℓ.2) →
      U₁ e = U₂ e) (v : G) :
    stapledLinkKer G s a U₁ ℓ v = stapledLinkKer G s a U₂ ℓ v := by
  have hact : ∀ w : G,
      stapledLinkAct s a U₁ ℓ w = stapledLinkAct s a U₂ ℓ w := fun w ↦ by
    rw [stapledLinkAct_def, stapledLinkAct_def]
    congr 1
    refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [stapledPathHolonomy_congr_ends hNf ℓ hU hη σ]
  have hnorm : stapledLinkNorm G s a U₁ ℓ = stapledLinkNorm G s a U₂ ℓ := by
    unfold stapledLinkNorm
    simp_rw [hact]
  unfold stapledLinkKer
  rw [hact v, hnorm]

/-! ## Section 2 (`TSW2`). The touch split -/

/-- A fine link touches a region of blocks: one of its two ends is in a block of the region. -/
def linkTouchesRegion {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  fineBlock4D hNf e.1 ∈ Λ ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ

instance instDecidablePredLinkTouchesRegion {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    DecidablePred (linkTouchesRegion hNf Λ) :=
  fun e ↦ inferInstanceAs
    (Decidable (fineBlock4D hNf e.1 ∈ Λ ∨ fineBlock4D hNf (shiftSite4D e.1 e.2) ∈ Λ))

/-- The fine plaquettes that touch a region of blocks: one of the four corners is in a block of
    the region. -/
def plaqTouchesRegion {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Finset (Plaquette4D Nf) :=
  Finset.univ.filter fun p ↦
    fineBlock4D hNf p.1 ∈ Λ ∨
    fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ ∨
    fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ ∨
    fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ

/-- **`TSW2` (`plaquetteHolonomy4D_congr_off_touch`).** Two fine fields that agree at every link
    that does not touch `Λ` have the same holonomy at every plaquette that does not touch
    `Λ`. -/
theorem plaquetteHolonomy4D_congr_off_touch {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e)
    {p : Plaquette4D Nf} (hp : p ∉ plaqTouchesRegion hNf Λ) :
    plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
  have h : ¬ (fineBlock4D hNf p.1 ∈ Λ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∈ Λ ∨
      fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∈ Λ ∨
      fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∈ Λ) := fun hc ↦
    hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩)
  have h0 : fineBlock4D hNf p.1 ∉ Λ := fun hc ↦ h (Or.inl hc)
  have h1 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.1) ∉ Λ := fun hc ↦ h (Or.inr (Or.inl hc))
  have h2 : fineBlock4D hNf (shiftSite4D p.1 p.2.1.2) ∉ Λ :=
    fun hc ↦ h (Or.inr (Or.inr (Or.inl hc)))
  have h3 : fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2) ∉ Λ :=
    fun hc ↦ h (Or.inr (Or.inr (Or.inr hc)))
  have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
  have h3' : fineBlock4D hNf (shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1) ∉ Λ := by
    rw [← shiftSite4D_comm p.1 hne]
    exact h3
  have e1 : U₁ (p.1, p.2.1.1) = U₂ (p.1, p.2.1.1) :=
    hU _ (fun ht ↦ Or.elim ht h0 h1)
  have e2 : U₁ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = U₂ (shiftSite4D p.1 p.2.1.1, p.2.1.2) :=
    hU _ (fun ht ↦ Or.elim ht h1 h3)
  have e3 : U₁ (shiftSite4D p.1 p.2.1.2, p.2.1.1) = U₂ (shiftSite4D p.1 p.2.1.2, p.2.1.1) :=
    hU _ (fun ht ↦ Or.elim ht h2 h3')
  have e4 : U₁ (p.1, p.2.1.2) = U₂ (p.1, p.2.1.2) :=
    hU _ (fun ht ↦ Or.elim ht h0 h2)
  unfold plaquetteHolonomy4D
  dsimp only
  rw [e1, e2, e3, e4]

/-- **`TSW2` (`stapledLinkKer_congr_off_touch`).** Two fine fields that agree at every link that
    does not touch `Λ` have the same link kernel at every coarse link that is not active for
    `Λ`. -/
theorem stapledLinkKer_congr_off_touch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ) (Λ : Finset (Site4D Nc))
    {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e)
    {ℓ : Link4D Nc} (hℓ : ℓ ∉ regActiveCoarseLinks Nc Λ) (v : G) :
    stapledLinkKer G s a U₁ ℓ v = stapledLinkKer G s a U₂ ℓ v := by
  have hnot : ℓ.1 ∉ Λ ∧ shiftSite4D ℓ.1 ℓ.2 ∉ Λ := by
    have h := hℓ
    simp only [regActiveCoarseLinks, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at h
    exact h
  refine stapledLinkKer_congr_ends G hNf s a ℓ (fun e he he' ↦ hU e fun ht ↦ ?_) v
  rcases ht with ht | ht
  · rcases he with h | h
    · exact hnot.1 (h ▸ ht)
    · exact hnot.2 (h ▸ ht)
  · rcases he' with h | h
    · exact hnot.1 (h ▸ ht)
    · exact hnot.2 (h ▸ ht)

/-- **`TSW2` (`plaqTouchesRegion_empty`).** No plaquette touches the empty region. -/
theorem plaqTouchesRegion_empty {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    plaqTouchesRegion hNf (∅ : Finset (Site4D Nc)) = ∅ := by
  unfold plaqTouchesRegion
  refine Finset.filter_eq_empty_iff.mpr fun p _ h ↦ ?_
  rcases h with h | h | h | h <;> exact absurd h (Finset.notMem_empty _)

/-- **`TSW2` (`regActiveCoarseLinks_empty`).** No coarse link is active for the empty region. -/
theorem regActiveCoarseLinks_empty (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    regActiveCoarseLinks Nc (∅ : Finset (Site4D Nc)) = ∅ := by
  unfold regActiveCoarseLinks
  refine Finset.filter_eq_empty_iff.mpr fun ℓ _ h ↦ ?_
  rcases h with h | h <;> exact absurd h (Finset.notMem_empty _)

/-! ## Section 3 (`TSW3`). The factor of the region and the factor of the rest -/

/-- The factor of the density of the block step that reads the region `Λ`: the link kernels of
    the coarse links active for `Λ` times `exp (-β Σ deficits)` over the plaquettes that touch
    `Λ`. -/
def touchFactor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
    Real.exp (-(β * ∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p))))

/-- The factor of the rest: the link kernels of the coarse links that are not active for `Λ`
    times the Wilson weight of the plaquettes that do not touch `Λ`. -/
def restFactor (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  (∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
    Real.exp (β * ∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ,
      charPlaq G R (plaquetteHolonomy4D U p))

/-- The cost of a fine field on the region `Λ` at the touch split: `β` times the deficits of the
    plaquettes that touch `Λ`, plus `a` times the mean path deficits of the coarse values over
    the coarse links active for `Λ`. -/
def touchCost {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) : ℝ :=
  β * ∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) +
    a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U ℓ (Vc ℓ)

/-- The factor of the region is positive. -/
theorem touchFactor_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < touchFactor G R hNf a β Λ Vc U := by
  unfold touchFactor
  exact mul_pos (Finset.prod_pos fun ℓ _ ↦
    stapledLinkKer_pos G (continuous_charPlaq G R) a U ℓ (Vc ℓ)) (Real.exp_pos _)

/-- The factor of the rest is positive. -/
theorem restFactor_pos (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 < restFactor G R hNf a β Λ Vc U := by
  unfold restFactor
  exact mul_pos (Finset.prod_pos fun ℓ _ ↦
    stapledLinkKer_pos G (continuous_charPlaq G R) a U ℓ (Vc ℓ)) (Real.exp_pos _)

/-- **`TSW3` (`blockStepDensity_eq_touch_mul_rest`).** THE FACTORIZATION: the density of the
    block step is `exp (β d |touch|)` times the factor of the region times the factor of the
    rest. -/
theorem blockStepDensity_eq_touch_mul_rest (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stapledBlockKer G (charPlaq G R) a U Vc * wilsonBoltzmann4D (charPlaq G R) β U =
      Real.exp (β * ((d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ))) *
        (touchFactor G R hNf a β Λ Vc U * restFactor G R hNf a β Λ Vc U) := by
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = ∏ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ) := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = ∑ p ∈ plaqTouchesRegion hNf Λ,
      charPlaq G R (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ,
      charPlaq G R (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hK : stapledBlockKer G (charPlaq G R) a U Vc = K1 * K2 := by
    rw [hK1, hK2]
    exact (Finset.prod_mul_prod_compl (regActiveCoarseLinks Nc Λ)
      (fun ℓ ↦ stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))).symm
  have hW : wilsonBoltzmann4D (charPlaq G R) β U = Real.exp (β * (S1 + S2)) := by
    rw [hS1, hS2]
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [Finset.sum_add_sum_compl]
  have hdef : ∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) =
      (d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ) - S1 := by
    rw [hS1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexp : Real.exp (β * (S1 + S2)) =
      Real.exp (β * ((d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ))) *
        (Real.exp (-(β * ((d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ) - S1))) *
          Real.exp (β * S2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold touchFactor restFactor
  rw [hK, hW, hdef, ← hK1, ← hK2, ← hS2, hexp]
  ring

/-- **`TSW3` (`restFactor_congr_off_touch`).** The factor of the rest does not read the links
    that touch `Λ`. -/
theorem restFactor_congr_off_touch (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e) :
    restFactor G R hNf a β Λ Vc U₁ = restFactor G R hNf a β Λ Vc U₂ := by
  have h1 : ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ,
      stapledLinkKer G (charPlaq G R) a U₁ ℓ (Vc ℓ) =
      ∏ ℓ ∈ (regActiveCoarseLinks Nc Λ)ᶜ, stapledLinkKer G (charPlaq G R) a U₂ ℓ (Vc ℓ) :=
    Finset.prod_congr rfl fun ℓ hℓ ↦
      stapledLinkKer_congr_off_touch G hNf (charPlaq G R) a Λ hU (Finset.mem_compl.mp hℓ)
        (Vc ℓ)
  have h2 : ∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ, charPlaq G R (plaquetteHolonomy4D U₁ p) =
      ∑ p ∈ (plaqTouchesRegion hNf Λ)ᶜ, charPlaq G R (plaquetteHolonomy4D U₂ p) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [plaquetteHolonomy4D_congr_off_touch hNf Λ hU (Finset.mem_compl.mp hp)]
  unfold restFactor
  rw [h1, h2]

/-- **`TSW3` (`continuous_touchFactor`).** The factor of the region is continuous in the fine
    field. -/
theorem continuous_touchFactor (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ touchFactor G R hNf a β Λ Vc U := by
  unfold touchFactor
  refine (continuous_finsetProd _
    (f := fun (ℓ : Link4D Nc) (U : Link4D Nf → G) ↦
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))
    fun ℓ _ ↦ continuous_stapledLinkKer_field G (continuous_charPlaq G R) a ℓ (Vc ℓ)).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.sub
        ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p)))).neg)

/-- **`TSW3` (`continuous_restFactor`).** The factor of the rest is continuous in the fine
    field. -/
theorem continuous_restFactor (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ restFactor G R hNf a β Λ Vc U := by
  unfold restFactor
  refine (continuous_finsetProd _
    (f := fun (ℓ : Link4D Nc) (U : Link4D Nf → G) ↦
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))
    fun ℓ _ ↦ continuous_stapledLinkKer_field G (continuous_charPlaq G R) a ℓ (Vc ℓ)).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦
        (continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p))))

/-- **`TSW3` (`continuous_touchCost`).** The cost of the region is continuous in the fine
    field. -/
theorem continuous_touchCost (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (Vc : Link4D Nc → G) :
    Continuous fun U : Link4D Nf → G ↦ touchCost R hNf a β Λ Vc U := by
  unfold touchCost
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ continuous_const.sub
      ((continuous_charPlaq G R).comp (continuous_plaquetteHolonomy4D G p)))).add
    (continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
      continuous_stapledPathDeficit_field G R ℓ (Vc ℓ)))

/-- **`TSW3` (`touchCost_empty`).** The cost of the empty region is `0`. -/
theorem touchCost_empty {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    touchCost R hNf a β (∅ : Finset (Site4D Nc)) Vc U = 0 := by
  unfold touchCost
  rw [plaqTouchesRegion_empty, regActiveCoarseLinks_empty, Finset.sum_empty, Finset.sum_empty,
    mul_zero, mul_zero, add_zero]

/-! ## Section 4 (`TSW4`). The gain of the bad cells and the filling -/

/-- **`TSW4` (`touchFactor_le_of_badCells`).** THE GAIN: at a fine field at which every cell of
    `B ⊆ Λ` is bad, the factor of the region is at most
    `C_K^|active| exp (-|B| min (β δ_f) (a (δ_w / 2 - 128 δ_f)))`. -/
theorem touchFactor_le_of_badCells (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hbad : ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U (dblSite4D z) μ)⁻¹ * Vc (z, μ)))) :
    touchFactor G R hNf a β Λ Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) := by
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCK0 : 0 ≤ CK := by rw [hCK]; positivity
  rw [← hCK]
  have hPsub : ∀ z ∈ B, cellPlaqFinset (Nf := Nf) z ⊆ plaqTouchesRegion hNf Λ :=
    fun z hz q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ q, Or.inl (by
      rw [fineBlock4D_of_mem_cellPlaqFinset hNf hq]
      exact hB hz)⟩
  have hAsub : ∀ z ∈ B, ∀ μ : Fin 4, (z, μ) ∈ regActiveCoarseLinks Nc Λ :=
    fun z hz μ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hB hz)⟩
  obtain ⟨v₀, hv₀⟩ := badCellSet_gain_le G R hNf ha hβ hδf hgap B (plaqTouchesRegion hNf Λ)
    (regActiveCoarseLinks Nc Λ) hPsub hAsub U Vc hbad
  have hker : ∀ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ) ≤
        CK * Real.exp (-a * (stapledPathDeficit R U ℓ (Vc ℓ) -
          stapledPathDeficit R U ℓ (v₀ ℓ))) := fun ℓ _ ↦ by
    have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U ℓ (Vc ℓ) (v₀ ℓ)
    rw [abs_of_nonneg ha, ← hCK] at h
    exact h
  have hprod := Finset.prod_le_prod₀
    (fun ℓ _ ↦ (stapledLinkKer_pos G (continuous_charPlaq G R) a U ℓ (Vc ℓ)).le) hker
  have hexpo : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      -a * (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) =
      -(a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
        (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, hexpo] at hprod
  obtain ⟨Dp, hDp⟩ : ∃ Dp : ℝ, Dp = ∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) := ⟨_, rfl⟩
  obtain ⟨Dl, hDl⟩ : ∃ Dl : ℝ, Dl = ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      (stapledPathDeficit R U ℓ (Vc ℓ) - stapledPathDeficit R U ℓ (v₀ ℓ)) := ⟨_, rfl⟩
  rw [← hDp, ← hDl] at hv₀
  rw [← hDl] at hprod
  unfold touchFactor
  rw [← hDp]
  calc (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
        Real.exp (-(β * Dp))
      ≤ (CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (-(a * Dl))) *
        Real.exp (-(β * Dp)) := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (-(β * Dp + a * Dl)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ CK ^ (regActiveCoarseLinks Nc Λ).card *
        Real.exp (-((B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hCK0 _)

/-- **`TSW4` (`exp_neg_touchCost_le_touchFactor`).** THE FILLING: at every fine field the factor
    of the region is at least `exp (-touchCost)`. -/
theorem exp_neg_touchCost_le_touchFactor (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    Real.exp (-(touchCost R hNf a β Λ Vc U)) ≤ touchFactor G R hNf a β Λ Vc U := by
  have hprod := Finset.prod_le_prod₀
    (s := regActiveCoarseLinks Nc Λ)
    (f := fun ℓ ↦ Real.exp (-a * stapledPathDeficit R U ℓ (Vc ℓ)))
    (g := fun ℓ ↦ stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ))
    (fun ℓ _ ↦ (Real.exp_pos _).le)
    (fun ℓ _ ↦ exp_neg_mul_deficit_le_stapledLinkKer G R ha U ℓ (Vc ℓ))
  have hexpo : ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, -a * stapledPathDeficit R U ℓ (Vc ℓ) =
      -(a * ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledPathDeficit R U ℓ (Vc ℓ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [← Real.exp_sum, hexpo] at hprod
  obtain ⟨Dp, hDp⟩ : ∃ Dp : ℝ, Dp = ∑ p ∈ plaqTouchesRegion hNf Λ,
      ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D U p)) := ⟨_, rfl⟩
  obtain ⟨Dl, hDl⟩ : ∃ Dl : ℝ, Dl = ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledPathDeficit R U ℓ (Vc ℓ) := ⟨_, rfl⟩
  rw [← hDl] at hprod
  unfold touchCost touchFactor
  rw [← hDp, ← hDl]
  calc Real.exp (-(β * Dp + a * Dl))
      = Real.exp (-(a * Dl)) * Real.exp (-(β * Dp)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ (∏ ℓ ∈ regActiveCoarseLinks Nc Λ, stapledLinkKer G (charPlaq G R) a U ℓ (Vc ℓ)) *
        Real.exp (-(β * Dp)) := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

/-- **`TSW4` (`touchCost_le_of_linkwise`).** THE COST NEAR A REFERENCE FIELD: if the values of
    `U₁` and `U₂` at every link have a deficit at most `ε`, the cost of `U₁` is at most
    `(1 + θ)` times the cost of `U₂` plus `(1 + τ) (16 β |touch| + 112 a |active|) ε`. -/
theorem touchCost_le_of_linkwise {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) {U₁ U₂ : Link4D Nf → G}
    (hU : ∀ e : Link4D Nf, pairDeficit R (U₂ e) (U₁ e) ≤ ε) :
    touchCost R hNf a β Λ Vc U₁ ≤
      (1 + θ) * touchCost R hNf a β Λ Vc U₂ +
        (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
          112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := by
  have hP := Finset.sum_le_sum (s := plaqTouchesRegion hNf Λ) fun p _ ↦
    plaquetteDeficit_le_of_linkwise R hθ hθτ hU p
  have hA := Finset.sum_le_sum (s := regActiveCoarseLinks Nc Λ) fun ℓ _ ↦
    stapledPathDeficit_le_of_linkwise R hθ hθτ hε hU ℓ (Vc ℓ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hP
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hA
  have h1 := mul_le_mul_of_nonneg_left hP hβ
  have h2 := mul_le_mul_of_nonneg_left hA ha
  unfold touchCost
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## Section 5 (`TSW5`). The pocket weight at the touch split -/

/-- The values on a decidable part of an index set and the values on its complement, glued. -/
def glueSplit {ι Ω : Type*} (P : ι → Prop) [DecidablePred P]
    (z : ({i // P i} → Ω) × ({i // ¬ P i} → Ω)) : ι → Ω :=
  fun i ↦ if h : P i then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩

/-- On the part the glued function is the first component. -/
theorem glueSplit_of_pos {ι Ω : Type*} (P : ι → Prop) [DecidablePred P]
    (z : ({i // P i} → Ω) × ({i // ¬ P i} → Ω)) {i : ι} (h : P i) :
    glueSplit P z i = z.1 ⟨i, h⟩ := by
  unfold glueSplit
  simp only [h, ↓reduceDIte]

/-- Off the part the glued function is the second component. -/
theorem glueSplit_of_neg {ι Ω : Type*} (P : ι → Prop) [DecidablePred P]
    (z : ({i // P i} → Ω) × ({i // ¬ P i} → Ω)) {i : ι} (h : ¬ P i) :
    glueSplit P z i = z.2 ⟨i, h⟩ := by
  unfold glueSplit
  simp only [h, ↓reduceDIte]

/-- The gluing is continuous. -/
theorem continuous_glueSplit {ι Ω : Type*} [TopologicalSpace Ω] (P : ι → Prop)
    [DecidablePred P] : Continuous (glueSplit (Ω := Ω) P) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : P i
  · have hfun : (fun z : ({i // P i} → Ω) × ({i // ¬ P i} → Ω) ↦ glueSplit P z i) =
        fun z ↦ z.1 ⟨i, h⟩ := funext fun z ↦ glueSplit_of_pos P z h
    rw [hfun]
    exact (continuous_apply (⟨i, h⟩ : {i // P i})).comp continuous_fst
  · have hfun : (fun z : ({i // P i} → Ω) × ({i // ¬ P i} → Ω) ↦ glueSplit P z i) =
        fun z ↦ z.2 ⟨i, h⟩ := funext fun z ↦ glueSplit_of_neg P z h
    rw [hfun]
    exact (continuous_apply (⟨i, h⟩ : {i // ¬ P i})).comp continuous_snd

/-- The gluing undoes the split of a function into its two restrictions. -/
theorem glueSplit_piEquivPiSubtypeProd {ι Ω : Type*} [MeasurableSpace Ω] (P : ι → Prop)
    [DecidablePred P] (u : ι → Ω) :
    glueSplit P (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ Ω) P u) = u := by
  funext i
  by_cases h : P i
  · rw [glueSplit_of_pos P _ h]
    rfl
  · rw [glueSplit_of_neg P _ h]
    rfl

/-- The hole of the touch split: the links of `S` that touch the region `Λ`. -/
def touchHole {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop)
    (e : Subtype S) : Prop :=
  linkTouchesRegion hNf Λ e.1

instance instDecidablePredTouchHole {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (S : Link4D Nf → Prop) :
    DecidablePred (touchHole hNf Λ S) :=
  fun e ↦ inferInstanceAs (Decidable (linkTouchesRegion hNf Λ e.1))

/-- The fine field made of a filling of the hole, the values of the rest of `S`, and a
    configuration outside `S`. -/
def touchPatch {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G)
    (z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G)) : Link4D Nf → G :=
  patchLinks S (glueSplit (touchHole hNf Λ S) z) U

/-- The patched field is continuous in the pair (filling of the hole, values of the rest). -/
theorem continuous_touchPatch {G : Type*} [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G) :
    Continuous (touchPatch (G := G) hNf Λ S U) := by
  unfold touchPatch
  exact (continuous_patchLinks_pair G S).comp
    (continuous_const.prodMk (continuous_glueSplit (touchHole hNf Λ S)))

private lemma continuous_frozen_pair_tsw {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (c : X) : Continuous fun y : Y ↦ (c, y) :=
  continuous_const.prodMk continuous_id

/-- At a link that does not touch `Λ` the patched field does not read the filling of the
    hole. -/
theorem touchPatch_congr_off_touch {G : Type*}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (U : Link4D Nf → G)
    (x x' : {e : Subtype S // touchHole hNf Λ S e} → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G)
    {e : Link4D Nf} (he : ¬ linkTouchesRegion hNf Λ e) :
    touchPatch hNf Λ S U (x, y) e = touchPatch hNf Λ S U (x', y) e := by
  unfold touchPatch
  by_cases hS : S e
  · rw [patchLinks_of_pos S _ U hS, patchLinks_of_pos S _ U hS,
      glueSplit_of_neg (touchHole hNf Λ S) (x, y) (i := ⟨e, hS⟩) he,
      glueSplit_of_neg (touchHole hNf Λ S) (x', y) (i := ⟨e, hS⟩) he]
  · rw [patchLinks_of_neg S _ U hS, patchLinks_of_neg S _ U hS]

/-- The weight of the rest at a frozen filling `c` of the hole: the factor of the rest times a
    function `g` of the fine field. -/
def restWeight (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : {e : Subtype S // touchHole hNf Λ S e} → G) (g : (Link4D Nf → G) → ℝ)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) * g (touchPatch hNf Λ S U (c, y))

/-- The gluing cost of a frozen filling `c` of the hole to the values `y` of the rest: the cost
    of the region at the patched field. -/
def gluingCost {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Λ : Finset (Site4D Nc))
    (S : Link4D Nf → Prop) [DecidablePred S] (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (c : {e : Subtype S // touchHole hNf Λ S e} → G)
    (y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G) : ℝ :=
  touchCost R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y))

/-- **`TSW5` (`removal_inequality_linkSet_of_integrands`).** Root 939's removal inequality for
    the product Haar measure of a set of links, with the two integrands given as functions of
    the values on the whole set. -/
theorem removal_inequality_linkSet_of_integrands (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (S : Link4D Nf → Prop) [DecidablePred S]
    (P : Subtype S → Prop) [DecidablePred P]
    {φ : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ} {ψ : ({e // ¬ P e} → G) → ℝ}
    {w : ({e // P e} → G) × ({e // ¬ P e} → G) → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (({e // P e} → G) × ({e // ¬ P e} → G))} (hE : MeasurableSet E) {m : ℝ}
    (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set ({e // P e} → G)} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ}
    (hcost : ∀ x ∈ N,
      ∫ y, ψ y * w (x, y) ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)) ≤
        c * ∫ y, ψ y ∂(Measure.pi (fun _ : {e // ¬ P e} ↦ probHaar G)))
    {F₁ F₂ : (Subtype S → G) → ℝ}
    (hF₁ : ∀ u, F₁ u = E.indicator (fun z ↦ φ z * ψ z.2)
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u))
    (hF₂ : ∀ u, F₂ u = φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
      ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2) :
    (Measure.pi (fun _ : {e // P e} ↦ probHaar G)).real N *
        ∫ u, F₁ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) ≤
      Real.exp (-m + b + c) *
        ∫ u, F₂ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) := by
  have h := removal_inequality_linkSet G S P hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b hE
    hgain hN hfill hcost
  have e1 : ∫ u, F₁ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) =
      ∫ u, E.indicator (fun z ↦ φ z * ψ z.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u)
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    integral_congr_ae (Filter.Eventually.of_forall hF₁)
  have e2 : ∫ u, F₂ u ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) =
      ∫ u, φ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u) *
        ψ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) P u).2
        ∂(Measure.pi (fun _ : Subtype S ↦ probHaar G)) :=
    integral_congr_ae (Filter.Eventually.of_forall hF₂)
  rw [e1, e2]
  exact h

/-- **`TSW5` (`touchSplit_removal_stepSetIntegral_le`).** THE POCKET WEIGHT AT THE TOUCH SPLIT,
    IN INTEGRAL FORM. For a region `Λ` of blocks, cells `B ⊆ Λ`, a measurable event `A` on which
    every cell of `B` is bad, a set `S` of fine links, a filling `c` of the hole and a
    measurable `g` with values in `[0, 1]` that does not read the links that touch `Λ`: from
    `∫ restWeight * gluingCost ≤ c̄ ∫ restWeight`,
    `(Haar mass of the ε-ball of c) * ∫ ρ 1_A g ≤
      C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m) ∫ ρ g`. -/
theorem touchSplit_removal_stepSetIntegral_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : {e : Subtype S // touchHole hNf Λ S e} → G)
    {g : (Link4D Nf → G) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ U', 0 ≤ g U')
    (hg_b : ∀ U', g U' ≤ 1)
    (hg_loc : ∀ U₁ U₂ : Link4D Nf → G,
      (∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e → U₁ e = U₂ e) → g U₁ = g U₂)
    {cbar : ℝ}
    (hcost :
      ∫ y, restWeight G R hNf a β Λ S Vc U c g y * gluingCost R hNf a β Λ S Vc U c y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c g y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    (Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G).real
          {x | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S (A.indicator g) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S g Vc U := by
  -- the constants
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK =
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) := ⟨_, rfl⟩
  have hCKpos : 0 < CK := by
    rw [hCK]
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
    have h1a : (0 : ℝ) < 1 + a := by linarith
    exact mul_pos (Real.exp_pos 1)
      (pow_pos (mul_pos (mul_pos (by norm_num) (pow_pos hd0 3)) h1a) _)
  obtain ⟨mg, hmg⟩ : ∃ mg : ℝ, mg =
      (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m =
      mg - Real.log (CK ^ (regActiveCoarseLinks Nc Λ).card) := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ =
      (1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
        112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) := ⟨_, rfl⟩
  have hexpm : Real.exp (-m) = CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (-mg) := by
    rw [hm, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (pow_pos hCKpos _)]
  obtain ⟨Kβ, hKβ⟩ : ∃ Kβ : ℝ, Kβ =
      Real.exp (β * ((d : ℝ) * ((plaqTouchesRegion hNf Λ).card : ℝ))) := ⟨_, rfl⟩
  have hKβpos : 0 < Kβ := by
    rw [hKβ]
    exact Real.exp_pos _
  have hcancel : ∀ x y : ℝ, Kβ⁻¹ * (Kβ * x * y) = x * y := fun x y ↦ by
    rw [mul_assoc, ← mul_assoc Kβ⁻¹, inv_mul_cancel₀ hKβpos.ne', one_mul]
  -- continuity, measurability, bounds
  have hφc : Continuous fun z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) ↦
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) :=
    (continuous_touchFactor G R hNf a β Λ Vc).comp (continuous_touchPatch hNf Λ S U)
  have hrfc : Continuous fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
      restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) :=
    (continuous_restFactor G R hNf a β Λ Vc).comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_frozen_pair_tsw c))
  have hgcc : Continuous (gluingCost R hNf a β Λ S Vc U c) := by
    unfold gluingCost
    exact (continuous_touchCost G R hNf a β Λ Vc).comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_frozen_pair_tsw c))
  have hwc : Continuous fun z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) ↦
      (1 + θ) * gluingCost R hNf a β Λ S Vc U c z.2 :=
    continuous_const.mul (hgcc.comp continuous_snd)
  have hψm : Measurable (restWeight G R hNf a β Λ S Vc U c g) := by
    unfold restWeight
    exact hrfc.measurable.mul (hg_m.comp
      ((continuous_touchPatch hNf Λ S U).comp (continuous_frozen_pair_tsw c)).measurable)
  obtain ⟨Bφ, hBφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨Bψ, hBψ⟩ := isCompact_univ.exists_bound_of_continuousOn hrfc.continuousOn
  obtain ⟨Bw, hBw⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  have hψ_nn : ∀ y, 0 ≤ restWeight G R hNf a β Λ S Vc U c g y := fun y ↦ by
    unfold restWeight
    exact mul_nonneg (restFactor_pos G R hNf a β Λ Vc _).le (hg_nn _)
  have hψ_b : ∀ y, restWeight G R hNf a β Λ S Vc U c g y ≤ Bψ := fun y ↦ by
    unfold restWeight
    have h2 : restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) ≤ Bψ :=
      (Real.le_norm_self _).trans (hBψ y (Set.mem_univ y))
    have h3 := (restFactor_pos G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y))).le
    calc restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) *
          g (touchPatch hNf Λ S U (c, y))
        ≤ restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) * 1 :=
          mul_le_mul_of_nonneg_left (hg_b _) h3
      _ = restFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (c, y)) := mul_one _
      _ ≤ Bψ := h2
  -- the event and the ball
  have hE_m : MeasurableSet {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) | touchPatch hNf Λ S U z ∈ A} :=
    (continuous_touchPatch hNf Λ S U).measurable hA
  have hN_m : MeasurableSet {x : {e : Subtype S // touchHole hNf Λ S e} → G |
      ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} := by
    have hiInter : {x : {e : Subtype S // touchHole hNf Λ S e} → G |
        ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} =
        ⋂ i, {x : {e : Subtype S // touchHole hNf Λ S e} → G |
          (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hiInter]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_const.sub ((continuous_charPlaq G R).comp
        (continuous_const.mul (continuous_apply i))).measurable) measurable_const
  -- the gain on the event
  have hgain : ∀ z ∈ {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
      ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) | touchPatch hNf Λ S U z ∈ A},
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) ≤ Real.exp (-m) := fun z hz ↦ by
    rw [hexpm, hCK, hmg]
    exact touchFactor_le_of_badCells G R hd hNf ha hβ Λ B hB hδf hgap Vc _ (hAbad _ hz)
  -- the filling on the ball
  have hfill : ∀ x ∈ {x : {e : Subtype S // touchHole hNf Λ S e} → G |
      ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε},
      ∀ y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G,
      Real.exp (-(b₀ + (1 + θ) * gluingCost R hNf a β Λ S Vc U c y)) ≤
        touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U (x, y)) := fun x hx y ↦ by
    have hlink : ∀ e : Link4D Nf, pairDeficit R (touchPatch hNf Λ S U (c, y) e)
        (touchPatch hNf Λ S U (x, y) e) ≤ ε := fun e ↦ by
      by_cases ht : linkTouchesRegion hNf Λ e
      · by_cases hS : S e
        · have h1 : touchPatch hNf Λ S U (c, y) e = c ⟨⟨e, hS⟩, ht⟩ := by
            unfold touchPatch
            rw [patchLinks_of_pos S _ U hS,
              glueSplit_of_pos (touchHole hNf Λ S) (c, y) (i := ⟨e, hS⟩) ht]
          have h2 : touchPatch hNf Λ S U (x, y) e = x ⟨⟨e, hS⟩, ht⟩ := by
            unfold touchPatch
            rw [patchLinks_of_pos S _ U hS,
              glueSplit_of_pos (touchHole hNf Λ S) (x, y) (i := ⟨e, hS⟩) ht]
          rw [h1, h2]
          exact (hx ⟨⟨e, hS⟩, ht⟩).le
        · have h1 : touchPatch hNf Λ S U (c, y) e = U e := by
            unfold touchPatch
            rw [patchLinks_of_neg S _ U hS]
          have h2 : touchPatch hNf Λ S U (x, y) e = U e := by
            unfold touchPatch
            rw [patchLinks_of_neg S _ U hS]
          rw [h1, h2, pairDeficit_self]
          exact hε
      · rw [touchPatch_congr_off_touch hNf Λ S U c x y ht, pairDeficit_self]
        exact hε
    have hcostle := touchCost_le_of_linkwise R hNf ha hβ hθ hθτ hε Λ Vc hlink
    rw [← hb₀] at hcostle
    refine le_trans (Real.exp_le_exp.mpr ?_)
      (exp_neg_touchCost_le_touchFactor G R hNf ha β Λ Vc (touchPatch hNf Λ S U (x, y)))
    unfold gluingCost
    linarith
  -- the mean cost
  have hcostN : ∀ x ∈ {x : {e : Subtype S // touchHole hNf Λ S e} → G |
      ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε},
      ∫ y, restWeight G R hNf a β Λ S Vc U c g y *
          ((1 + θ) * gluingCost R hNf a β Λ S Vc U c y)
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      (1 + θ) * cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c g y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) :=
    fun x _ ↦ by
      have hfun : (fun y : {e : Subtype S // ¬ touchHole hNf Λ S e} → G ↦
          restWeight G R hNf a β Λ S Vc U c g y *
            ((1 + θ) * gluingCost R hNf a β Λ S Vc U c y)) =
          fun y ↦ (1 + θ) * (restWeight G R hNf a β Λ S Vc U c g y *
            gluingCost R hNf a β Λ S Vc U c y) := by
        funext y
        ring
      rw [hfun, integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcost (by linarith)
  -- the patched field at the split of a function on `S`
  have hW : ∀ u : Subtype S → G, touchPatch hNf Λ S U
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) =
      patchLinks S u U := fun u ↦ by
    unfold touchPatch
    rw [glueSplit_piEquivPiSubtypeProd]
  have hψu : ∀ u : Subtype S → G, restWeight G R hNf a β Λ S Vc U c g
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
        (touchHole hNf Λ S) u).2 =
      restFactor G R hNf a β Λ Vc (patchLinks S u U) * g (patchLinks S u U) := fun u ↦ by
    have hagree : ∀ e : Link4D Nf, ¬ linkTouchesRegion hNf Λ e →
        touchPatch hNf Λ S U (c, (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u).2) e = patchLinks S u U e :=
      fun e he ↦ by
        rw [← hW u]
        exact touchPatch_congr_off_touch hNf Λ S U c
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u).1
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u).2 he
    unfold restWeight
    rw [restFactor_congr_off_touch G R hNf a β Λ Vc hagree, hg_loc _ _ hagree]
  have hρ : ∀ u : Subtype S → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) =
        Kβ * (touchFactor G R hNf a β Λ Vc (patchLinks S u U) *
          restFactor G R hNf a β Λ Vc (patchLinks S u U)) := fun u ↦ by
    rw [hKβ]
    exact blockStepDensity_eq_touch_mul_rest G R hNf a β Λ Vc (patchLinks S u U)
  -- the two integrands
  have hF₁ : ∀ u : Subtype S → G,
      Kβ⁻¹ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) *
          A.indicator g (patchLinks S u U)) =
      ({z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
          ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
          touchPatch hNf Λ S U z ∈ A}).indicator
        (fun z ↦ touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z) *
          restWeight G R hNf a β Λ S Vc U c g z.2)
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u) := fun u ↦ by
    rw [hρ u]
    by_cases hu : patchLinks S u U ∈ A
    · have hz : MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u ∈
          {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
            ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
            touchPatch hNf Λ S U z ∈ A} := by
        change touchPatch hNf Λ S U (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) ∈ A
        rw [hW u]
        exact hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hz, hW u, hψu u, hcancel]
      ring
    · have hz : MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
          (touchHole hNf Λ S) u ∉
          {z : ({e : Subtype S // touchHole hNf Λ S e} → G) ×
            ({e : Subtype S // ¬ touchHole hNf Λ S e} → G) |
            touchPatch hNf Λ S U z ∈ A} := by
        change ¬ touchPatch hNf Λ S U (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Subtype S ↦ G) (touchHole hNf Λ S) u) ∈ A
        rw [hW u]
        exact hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hz, mul_zero, mul_zero]
  have hF₂ : ∀ u : Subtype S → G,
      Kβ⁻¹ * (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a (patchLinks S u U) Vc *
          wilsonBoltzmann4D (charPlaq G R) β (patchLinks S u U) * g (patchLinks S u U)) =
      touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u)) *
        restWeight G R hNf a β Λ S Vc U c g
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Subtype S ↦ G)
            (touchHole hNf Λ S) u).2 := fun u ↦ by
    rw [hρ u, hW u, hψu u, hcancel]
    ring
  -- root 939's inequality
  have hmain := removal_inequality_linkSet_of_integrands G S (touchHole hNf Λ S)
    (φ := fun z ↦ touchFactor G R hNf a β Λ Vc (touchPatch hNf Λ S U z))
    (ψ := restWeight G R hNf a β Λ S Vc U c g)
    (w := fun z ↦ (1 + θ) * gluingCost R hNf a β Λ S Vc U c z.2)
    hφc.measurable hψm hwc.measurable
    (fun z ↦ (touchFactor_pos G R hNf a β Λ Vc _).le) hψ_nn
    (Bφ := Bφ) (Bψ := Bψ) (Bw := Bw)
    (fun z ↦ (Real.le_norm_self _).trans (hBφ z (Set.mem_univ z))) hψ_b
    (fun z ↦ (Real.norm_eq_abs _).symm.le.trans (hBw z (Set.mem_univ z)))
    hE_m (m := m) hgain hN_m (b := b₀) hfill (c := (1 + θ) * cbar) hcostN hF₁ hF₂
  rw [integral_const_mul, integral_const_mul] at hmain
  obtain ⟨μN, hμN⟩ : ∃ μN : ℝ, μN =
      (Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G).real
        {x | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε} := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (A.indicator g) Vc U := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂ : ℝ, I₂ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S g Vc U := ⟨_, rfl⟩
  have hmain' : μN * (Kβ⁻¹ * I₁) ≤ Real.exp (-m + b₀ + (1 + θ) * cbar) * (Kβ⁻¹ * I₂) := by
    rw [hμN, hI₁, hI₂]
    exact hmain
  have hexp : Real.exp (-m + b₀ + (1 + θ) * cbar) =
      CK ^ (regActiveCoarseLinks Nc Λ).card * Real.exp (b₀ + (1 + θ) * cbar - mg) := by
    have h1 : -m + b₀ + (1 + θ) * cbar = -m + (b₀ + (1 + θ) * cbar) := by ring
    rw [h1, Real.exp_add, hexpm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [← hCK, ← hb₀, ← hmg, ← hμN, ← hI₁, ← hI₂, ← hexp]
  have hscale := mul_le_mul_of_nonneg_left hmain' hKβpos.le
  have hL : Kβ * (μN * (Kβ⁻¹ * I₁)) = μN * I₁ := by
    field_simp
  have hR : Kβ * (Real.exp (-m + b₀ + (1 + θ) * cbar) * (Kβ⁻¹ * I₂)) =
      Real.exp (-m + b₀ + (1 + θ) * cbar) * I₂ := by
    field_simp
  rw [hL, hR] at hscale
  exact hscale

/-- **`TSW5` (`touchSplit_pocket_stepSetCondExpect_le`).** THE POCKET WEIGHT AT THE TOUCH SPLIT.
    For a region `Λ` of blocks, cells `B ⊆ Λ`, a measurable event `A` on which every cell of `B`
    is bad, a set `S` of fine links and a filling `c` of the hole: from
    `∫ restWeight * gluingCost ≤ c̄ ∫ restWeight` (with `g = 1`), the one-rung conditional weight
    of `A` is at most
    `C_K^|active| exp ((1 + τ) (16 β |touch| + 112 a |active|) ε + (1 + θ) c̄ - |B| m)
      (M^(2 d²))^|hole|`. -/
theorem touchSplit_pocket_stepSetCondExpect_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ B : Finset (Site4D Nc)) (hB : B ⊆ Λ)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {A : Set (Link4D Nf → G)} (hA : MeasurableSet A)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hAbad : ∀ U' ∈ A, ∀ z ∈ B,
      (∃ q ∈ cellPlaqFinset (Nf := Nf) z,
        δ_f ≤ (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U' q)) ∨
      (∃ μ : Fin 4, δ_w ≤ (d : ℝ) - charPlaq G R
        ((longTwoStep U' (dblSite4D z) μ)⁻¹ * Vc (z, μ))))
    (c : {e : Subtype S // touchHole hNf Λ S e} → G) {cbar : ℝ}
    (hcost :
      ∫ y, restWeight G R hNf a β Λ S Vc U c (fun _ ↦ (1 : ℝ)) y *
          gluingCost R hNf a β Λ S Vc U c y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G) ≤
      cbar * ∫ y, restWeight G R hNf a β Λ S Vc U c (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ : {e : Subtype S // ¬ touchHole hNf Λ S e} ↦ probHaar G)) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S
        (A.indicator fun _ ↦ (1 : ℝ)) Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) *
        ((M : ℝ) ^ (d * (d * 2))) ^
          Fintype.card {e : Subtype S // touchHole hNf Λ S e} := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    have hε0 : ε ≤ 0 := (not_le.mp hneg).le
    have h1 : ε * (M : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε0 (sq_nonneg _)
    have h2 : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
    linarith
  have hmain := touchSplit_removal_stepSetIntegral_le G R hd hNf ha hβ Λ B hB hδf hgap hθ hθτ
    hε S hA Vc U hAbad c (g := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one)
    (fun _ ↦ le_refl 1) (fun _ _ _ ↦ rfl) hcost
  rw [← stepSetPartition_eq_stepSetIntegral] at hmain
  have hZ := stepSetPartition_pos G (Nf := Nf) (Nc := Nc) (continuous_charPlaq G R) a β S Vc U
  have hmass := pi_ball_mass_ge G R hM hMε c
  obtain ⟨Kx, hKx⟩ : ∃ Kx : ℝ, Kx =
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp ((1 + τ) * ((16 * β * ((plaqTouchesRegion hNf Λ).card : ℝ) +
              112 * a * ((regActiveCoarseLinks Nc Λ).card : ℝ)) * ε) +
            (1 + θ) * cbar -
            (B.card : ℝ) * min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) := ⟨_, rfl⟩
  have hKx0 : 0 ≤ Kx := by
    rw [hKx]
    positivity
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z =
      stepSetPartition G (Nf := Nf) (Nc := Nc) (charPlaq G R) a β S Vc U := ⟨_, rfl⟩
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : ℝ, I₁ = stepSetIntegral G (Nf := Nf) (Nc := Nc) (charPlaq G R)
      a β S (A.indicator fun _ ↦ (1 : ℝ)) Vc U := ⟨_, rfl⟩
  obtain ⟨μN, hμN⟩ : ∃ μN : ℝ, μN =
      ((Measure.pi fun _ : {e : Subtype S // touchHole hNf Λ S e} ↦ probHaar G)
        {x | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * x i) < ε}).toReal := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((M : ℝ) ^ (d * (d * 2))) ^
      Fintype.card {e : Subtype S // touchHole hNf Λ S e} := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    exact pow_pos (pow_pos (Nat.cast_pos.mpr hM) _) _
  have hmass' : Q⁻¹ ≤ μN := by
    rw [hQ, hμN, ← inv_pow]
    exact hmass
  have hmain' : μN * I₁ ≤ Kx * Z := by
    rw [hμN, hI₁, hKx, hZdef]
    exact hmain
  have hI₁0 : 0 ≤ I₁ := by
    rw [hI₁]
    unfold stepSetIntegral
    refine integral_nonneg fun u ↦ mul_nonneg (mul_nonneg
      (stapledBlockKer_pos G (continuous_charPlaq G R) a _ Vc).le
      (wilsonBoltzmann4D_pos _ β _).le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [stepSetCondExpect_eq_div, ← hKx, ← hQ, ← hI₁, ← hZdef]
  rw [← hZdef] at hZ
  rw [div_le_iff₀ hZ]
  have h1 : Q⁻¹ * I₁ ≤ Kx * Z := (mul_le_mul_of_nonneg_right hmass' hI₁0).trans hmain'
  have h2 : I₁ = Q * (Q⁻¹ * I₁) := by
    field_simp
  rw [h2]
  calc Q * (Q⁻¹ * I₁) ≤ Q * (Kx * Z) := mul_le_mul_of_nonneg_left h1 hQpos.le
    _ = Kx * Q * Z := by ring

end

end Aperanton.TouchSplitPocketWeightByRemovalInequality4D
