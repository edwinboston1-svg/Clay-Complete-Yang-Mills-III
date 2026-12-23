/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D
import Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D

/-!
# The link force in the four-point function with three plaquette energies at a fixed distance

Namespace
`Aperanton.LinkForceInTheFourPointFunctionWithThreePlaquetteEnergiesAtAFixedDistance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's law `law` of SU(2) on the cubic tori, the marks `mark` of the plaquettes (the scaled
and centred deficits), their fourth cumulant `cum4` (root 2282), the link force `linkForce`
and the staple sum `stapleSum` of a link (root 449), the equation of one link `sd_force_sq`
(root 2328), the kernel `quad` of four faces of the lattice projection and the law of four
plaquettes in one chart `free_quad` (root 2291), and the power window of root 2308.

## What it proves

* `sum_mark`: the sum of the marks of the six plaquettes of a link is minus the coupling
  times the centred staple sum.
* `forceCentred_mean`: THE EQUATION OF ONE LINK INSIDE A MEAN. For every continuous `H` that
  does not read the link `e`: `β E[(β f² - E[β f²]) H] = - Σ_p E[mark_p H]`, the sum over
  the six plaquettes of `e`.
* `beta_mul_forceCum4`: THE FOUR-POINT FUNCTION. For three plaquettes that do not contain the
  link, at every real `β`: `β` times the connected four-point function of `β f²` with the
  marks of the three plaquettes is minus the sum over the six plaquettes of the link of the
  fourth cumulants `cum4`.
* `starFace_mem`, `starFace_lift_injective`, `star_eq_image`, `star_sum`: the six plaquettes
  of the link `(z + y, μ₀)` are the lifts of the six faces `starFace y μ₀ a` of the integer
  lattice.
* `star_quad`: IN ONE CHART. `|β κ₄(β f²; marks) + Σ_a quad (starFace y μ₀ a) a₂ a₃ a₄|`
  is at most `6 quadCost`.
* `star_quad_window`: THE COEFFICIENT OF THE INVERSE COUPLING AT A FIXED LATTICE DISTANCE. For
  `T ≥ 2`, an even side `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`, at displacements of sup norm below
  `8 T`: `T` times the square of `β κ₄(β f²; marks) + Σ_a quad (starFace y μ₀ a) a₂ a₃ a₄`
  is at most `9216 quadPrice`.

## The domain of the theorems

SU(2) with its trace on the cubic tori. The identities hold for every side `M ≥ 2` and every
real coupling; the three plaquettes are asked not to contain the link. The laws in a chart
and on the power window ask an even side `M = 2 m`, `m ≥ 2`. No hypothesis of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: the coefficient of `1 / β` of Wilson's connected four-point
function at a fixed lattice distance, the first term of the growth that the floor
`CubeFieldFourPointFloorHyp` of root 1224 asks along the cold faithful two-loop schedules
(root 1244). Here the first of the four fields is `β f²`, the scaled square of the force of
a link, and the other three are plaquette energies: this four-point function has no term of
order one, and its coefficient of `1 / β` is minus the sum of the kernels of four faces over
the six faces of the link. The four-point function of four cube fields asks the same
coefficient where no field is a force.
-/

namespace Aperanton.LinkForceInTheFourPointFunctionWithThreePlaquetteEnergiesAtAFixedDistance4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D hiding remainder

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D hiding outer fourth
  column
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForThreeWilsonPlaquettesInAnAxialChart4D
open Aperanton.WickEstimateForFourWilsonPlaquettesInAnAxialChart4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D

open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
open Aperanton.ThirdCumulantOfThreeWilsonCubesOnThePowerWindow4D
open Aperanton.ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D
open Aperanton.FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D
  (quadPrice quad_scale quad_sizes)
open Aperanton.FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D
  (sd_force_sq force_sq)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M] {r : ℕ}
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ}
variable {K K₁ K₂ d T : ℕ}
variable {F H : (Link4D (cube4 M) → SU2Group) → ℝ}

/-! ## Section 1. The mean of Wilson's law -/

theorem mn_const (β c : ℝ) : mean β (fun _ : Ω ↦ c) = c := by
  simp [mean]

theorem mn_smul (β c : ℝ) (F : Ω → ℝ) : mean β (fun U ↦ c * F U) = c * mean β F :=
  integral_const_mul c F

theorem mn_sub (hf : Continuous F) (hh : Continuous H) :
    mean β (fun U ↦ F U - H U) = mean β F - mean β H :=
  integral_sub (integrable β hf) (integrable β hh)

theorem mn_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i ∈ s, Continuous (X i)) :
    mean β (fun U ↦ ∑ i ∈ s, X i U) = ∑ i ∈ s, mean β (X i) :=
  integral_finsetSum s fun i hi ↦ integrable β (hX i hi)

theorem mn_full (hf : Continuous F) : mean β F = ymExpect4D G₂ χ β N F := full β hf

/-! ## Section 2. Functions that do not read a link -/

/-- The mark of a plaquette that does not contain the link does not read the link. -/
theorem mark_fixed (β : ℝ) {e : L} {q : P} (hq : q ∉ linkStaplePlaquettes N e) (g : G₂)
    (U : Ω) : mark β q (linkMul e g U) = mark β q U := by
  simp only [mark, defect, face, plaquetteHolonomy4D_linkMul_of_not_mem_staple e g U hq]

/-- The product of three marks of plaquettes that do not contain the link. -/
theorem triple_fixed (β : ℝ) {e : L} {q t u : P} (hq : q ∉ linkStaplePlaquettes N e)
    (ht : t ∉ linkStaplePlaquettes N e) (hu : u ∉ linkStaplePlaquettes N e) (g : G₂)
    (U : Ω) : tripleMark β q t u (linkMul e g U) = tripleMark β q t u U := by
  simp only [tripleMark, pairMark, mark_fixed β hq, mark_fixed β ht, mark_fixed β hu]

/-! ## Section 3. The equation of one link inside a mean -/

/-- The sum of the marks of the six plaquettes of a link. -/
theorem sum_mark (hM : 2 ≤ M) (β : ℝ) (e : L) (U : Ω) :
    ∑ p ∈ linkStaplePlaquettes N e, mark β p U =
      -(β * (stapleSum e U - mean β (stapleSum e))) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun _ ↦ hM
  have hd (V : Ω) : ∑ p ∈ linkStaplePlaquettes N e, β * defect p V =
      β * (12 - stapleSum e V) := by
    rw [← Finset.mul_sum]
    exact congrArg (β * ·) (stapleDeficit_eq hN e V)
  have hmean : ∑ p ∈ linkStaplePlaquettes N e, mean β (fun V ↦ β * defect p V) =
      β * (12 - mean β (stapleSum e)) := by
    have hc (p : P) (_ : p ∈ linkStaplePlaquettes N e) :
        Continuous (fun V : Ω ↦ β * defect p V) := continuous_const.mul (defect_cont p)
    have c1 : Continuous (fun _ : Ω ↦ (12 : ℝ)) := continuous_const
    rw [← mn_sum _ (fun p V ↦ β * defect p V) hc]
    simp_rw [hd]
    rw [mn_smul, mn_sub c1 (continuous_stapleSum e), mn_const]
  unfold mark
  rw [Finset.sum_sub_distrib, hd, hmean]
  ring

/-- The scaled square of the force of a link, centred. -/
def forceCentred (β : ℝ) (e : L) (U : Ω) : ℝ :=
  β * linkForce e U ^ 2 - mean β (fun V ↦ β * linkForce e V ^ 2)

theorem forceCentred_cont (β : ℝ) (e : L) : Continuous (forceCentred β e) :=
  (continuous_const.mul ((continuous_linkForce e).pow 2)).sub continuous_const

/-- THE EQUATION OF ONE LINK INSIDE A MEAN: against every factor that does not read the link,
the coupling times the centred scaled square of the force is minus the sum of the marks of the
six plaquettes of the link. -/
theorem forceCentred_mean (hM : 2 ≤ M) (β : ℝ) (e : L) (hH : Continuous H)
    (hfix : ∀ (g : G₂) (U : Ω), H (linkMul e g U) = H U) :
    β * mean β (fun U ↦ forceCentred β e U * H U) =
      -∑ p ∈ linkStaplePlaquettes N e, mean β (fun U ↦ mark β p U * H U) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun _ ↦ hM
  have hσ := continuous_stapleSum e
  have hf := continuous_linkForce e
  have c1 : Continuous (fun U : Ω ↦ H U * stapleSum e U) := hH.mul hσ
  have c2 : Continuous (fun U : Ω ↦ H U * linkForce e U ^ 2) := hH.mul (hf.pow 2)
  have c3 : Continuous (fun U : Ω ↦ linkForce e U ^ 2) := hf.pow 2
  have c4 : Continuous (fun U : Ω ↦ β * (H U * linkForce e U ^ 2)) := continuous_const.mul c2
  have c5 : Continuous (fun U : Ω ↦ mean β (stapleSum e) * H U) := continuous_const.mul hH
  have s1 : mean β (fun U ↦ β * (H U * linkForce e U ^ 2)) =
      mean β (fun U ↦ H U * stapleSum e U) := by
    rw [mn_smul, mn_full c2, mn_full c1]
    exact (sd_force_sq hN e β hH hfix).symm
  have s2 : mean β (fun U ↦ β * linkForce e U ^ 2) = mean β (stapleSum e) := by
    rw [mn_smul, mn_full c3, mn_full hσ]
    exact force_sq hN e β
  have l1 : mean β (fun U ↦ forceCentred β e U * H U) =
      mean β (fun U ↦ H U * stapleSum e U) - mean β (stapleSum e) * mean β H := by
    have hfun : (fun U : Ω ↦ forceCentred β e U * H U) =
        fun U ↦ β * (H U * linkForce e U ^ 2) - mean β (stapleSum e) * H U := by
      funext U
      unfold forceCentred
      rw [s2]
      ring
    rw [hfun, mn_sub c4 c5, s1, mn_smul]
  have r1 : ∑ p ∈ linkStaplePlaquettes N e, mean β (fun U ↦ mark β p U * H U) =
      -(β * (mean β (fun U ↦ H U * stapleSum e U) - mean β (stapleSum e) * mean β H)) := by
    have hc (p : P) (_ : p ∈ linkStaplePlaquettes N e) :
        Continuous (fun U : Ω ↦ mark β p U * H U) := (mark_cont β p).mul hH
    rw [← mn_sum _ (fun p U ↦ mark β p U * H U) hc]
    have hfun : (fun U : Ω ↦ ∑ p ∈ linkStaplePlaquettes N e, mark β p U * H U) =
        fun U ↦ (-β) * (H U * stapleSum e U - mean β (stapleSum e) * H U) := by
      funext U
      rw [← Finset.sum_mul, sum_mark hM]
      ring
    rw [hfun, mn_smul, mn_sub c1 c5, mn_smul]
    ring
  rw [l1, r1]
  ring

/-! ## Section 4. The four-point function -/

/-- The connected four-point function of the scaled square of the force of a link with the
marks of three plaquettes. -/
def forceCum4 (β : ℝ) (e : L) (q t u : P) : ℝ :=
  mean β (fun U ↦ forceCentred β e U * tripleMark β q t u U) -
    mean β (fun U ↦ forceCentred β e U * mark β q U) * cov2 β t u -
    mean β (fun U ↦ forceCentred β e U * mark β t U) * cov2 β q u -
    mean β (fun U ↦ forceCentred β e U * mark β u U) * cov2 β q t

/-- THE FOUR-POINT FUNCTION OF THE SQUARE OF THE FORCE WITH THREE PLAQUETTE ENERGIES, at every
real coupling: for three plaquettes that do not contain the link, the coupling times it is
minus the sum over the six plaquettes of the link of the fourth cumulants of the marks. -/
theorem beta_mul_forceCum4 (hM : 2 ≤ M) (β : ℝ) (e : L) {q t u : P}
    (hq : q ∉ linkStaplePlaquettes N e) (ht : t ∉ linkStaplePlaquettes N e)
    (hu : u ∉ linkStaplePlaquettes N e) :
    β * forceCum4 β e q t u = -∑ p ∈ linkStaplePlaquettes N e, cum4 β p q t u := by
  have f1 : β * mean β (fun U ↦ forceCentred β e U * tripleMark β q t u U) =
      -∑ p ∈ linkStaplePlaquettes N e, fourth β p q t u :=
    forceCentred_mean hM β e (tripleMark_cont β q t u) (triple_fixed β hq ht hu)
  have f2 : β * mean β (fun U ↦ forceCentred β e U * mark β q U) =
      -∑ p ∈ linkStaplePlaquettes N e, cov2 β p q :=
    forceCentred_mean hM β e (mark_cont β q) (mark_fixed β hq)
  have f3 : β * mean β (fun U ↦ forceCentred β e U * mark β t U) =
      -∑ p ∈ linkStaplePlaquettes N e, cov2 β p t :=
    forceCentred_mean hM β e (mark_cont β t) (mark_fixed β ht)
  have f4 : β * mean β (fun U ↦ forceCentred β e U * mark β u U) =
      -∑ p ∈ linkStaplePlaquettes N e, cov2 β p u :=
    forceCentred_mean hM β e (mark_cont β u) (mark_fixed β hu)
  unfold forceCum4 cum4
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  linear_combination f1 - cov2 β t u * f2 - cov2 β q u * f3 - cov2 β q t * f4

/-! ## Section 5. The six faces of a link on the integer lattice -/

/-- The plane of the direction of a link and a transverse direction. -/
def linkPlane (μ₀ : Fin 4) (ν : {ν : Fin 4 // ν ≠ μ₀}) : Plane :=
  if h : μ₀ < ν.1 then ⟨(μ₀, ν.1), h⟩ else ⟨(ν.1, μ₀), lt_of_le_of_ne (not_lt.mp h) ν.2⟩

/-- The six faces of the integer lattice that contain the link `(y, μ₀)`. -/
def starFace (y : SiteZ4) (μ₀ : Fin 4) (a : {ν : Fin 4 // ν ≠ μ₀} × Bool) : Face :=
  (if a.2 then unshiftZ4 y a.1.1 else y, linkPlane μ₀ a.1)

omit [NeZero M] in
/-- The step forward from the site behind. -/
theorem shift_back (z : S) (y : SiteZ4) (ν : Fin 4) :
    shiftSite4D (atSite z (unshiftZ4 y ν)) ν = atSite z y := by
  funext i
  by_cases h : i = ν
  · subst h
    simp [atSite, unshiftZ4, shiftSite4D]
    ring
  · simp [atSite, unshiftZ4, shiftSite4D, h]

/-- The lift of a face of the link is a plaquette of the link. -/
theorem starFace_mem (z : S) (y : SiteZ4) (μ₀ : Fin 4) (a : {ν : Fin 4 // ν ≠ μ₀} × Bool) :
    liftFace z (starFace y μ₀ a) ∈ linkStaplePlaquettes N (atSite z y, μ₀) := by
  unfold linkStaplePlaquettes
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨⟨ν, hν⟩, neg⟩ := a
  cases neg
  · by_cases hlt : μ₀ < ν
    · left
      simp [liftFace, starFace, linkPlane, hlt]
    · right; right; right
      simp [liftFace, starFace, linkPlane, hlt]
  · by_cases hlt : μ₀ < ν
    · right; right; left
      simp [liftFace, starFace, linkPlane, hlt, shift_back]
    · right; left
      simp [liftFace, starFace, linkPlane, hlt, shift_back]

omit [NeZero M] in
/-- The site behind is another site. -/
theorem back_ne (hM : 2 ≤ M) (z : S) (y : SiteZ4) (ν : Fin 4) :
    atSite z (unshiftZ4 y ν) ≠ atSite z y := by
  intro h
  have hN : 2 ≤ N ν := hM
  have : Fact (1 < N ν) := ⟨by omega⟩
  have h1 : (1 : ZMod (N ν)) ≠ 0 := one_ne_zero
  have h' := congrFun h ν
  have e1 : unshiftZ4 y ν ν = y ν - 1 := by simp [unshiftZ4]
  have h3 : z ν + ((y ν - 1 : ℤ) : ZMod (N ν)) = z ν + ((y ν : ℤ) : ZMod (N ν)) := by
    rw [← e1]
    exact h'
  have h4 := add_left_cancel h3
  rw [Int.cast_sub, Int.cast_one] at h4
  exact h1 (sub_eq_self.mp h4)

omit [NeZero M] in
/-- The lifts of the six faces of a link are six plaquettes. -/
theorem starFace_lift_injective (hM : 2 ≤ M) (z : S) (y : SiteZ4) (μ₀ : Fin 4) :
    Function.Injective
      (fun a : {ν : Fin 4 // ν ≠ μ₀} × Bool ↦ liftFace z (starFace y μ₀ a)) := by
  rintro ⟨⟨ν₁, h₁⟩, n₁⟩ ⟨⟨ν₂, h₂⟩, n₂⟩ heq
  have hplane : linkPlane μ₀ ⟨ν₁, h₁⟩ = linkPlane μ₀ ⟨ν₂, h₂⟩ := congrArg Prod.snd heq
  have hν : ν₁ = ν₂ := by
    unfold linkPlane at hplane
    by_cases a1 : μ₀ < ν₁ <;> by_cases a2 : μ₀ < ν₂ <;>
      simp only [a1, a2, ↓reduceDIte] at hplane
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp hplane)).2
    · exact (h₂ (Prod.ext_iff.mp (Subtype.ext_iff.mp hplane)).1.symm).elim
    · exact (h₁ (Prod.ext_iff.mp (Subtype.ext_iff.mp hplane)).1).elim
    · exact (Prod.ext_iff.mp (Subtype.ext_iff.mp hplane)).1
  subst hν
  have hbase : atSite z (if n₁ then unshiftZ4 y ν₁ else y) =
      atSite z (if n₂ then unshiftZ4 y ν₁ else y) := congrArg Prod.fst heq
  have hne := back_ne hM z y ν₁
  cases n₁ <;> cases n₂
  · rfl
  · exact (hne (by simpa using hbase.symm)).elim
  · exact (hne (by simpa using hbase)).elim
  · rfl

/-- The six plaquettes of a link are the lifts of its six faces. -/
theorem star_eq_image (hM : 2 ≤ M) (z : S) (y : SiteZ4) (μ₀ : Fin 4) :
    linkStaplePlaquettes N (atSite z y, μ₀) =
      Finset.univ.image
        (fun a : {ν : Fin 4 // ν ≠ μ₀} × Bool ↦ liftFace z (starFace y μ₀ a)) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact starFace_mem z y μ₀ a
  · have h3 : ∀ μ₀ : Fin 4, Fintype.card {ν : Fin 4 // ν ≠ μ₀} = 3 := by decide
    have hc := @card_linkStaplePlaquettes (cube4 M) _ (fun _ ↦ hM) (atSite z y, μ₀)
    rw [hc, Finset.card_image_of_injective _ (starFace_lift_injective hM z y μ₀),
      Finset.card_univ, Fintype.card_prod, Fintype.card_bool, h3 μ₀]

/-- A sum over the six plaquettes of a link is a sum over its six faces. -/
theorem star_sum (hM : 2 ≤ M) (z : S) (y : SiteZ4) (μ₀ : Fin 4) (g : P → ℝ) :
    ∑ p ∈ linkStaplePlaquettes N (atSite z y, μ₀), g p =
      ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, g (liftFace z (starFace y μ₀ a)) := by
  rw [star_eq_image hM z y μ₀,
    Finset.sum_image fun a _ b _ h ↦ starFace_lift_injective hM z y μ₀ h]

/-- The faces of a link of the box are in the box. -/
theorem star_box {y : SiteZ4} (hy : infNormZ4 y + 1 ≤ 2 * d) (μ₀ : Fin 4)
    (a : {ν : Fin 4 // ν ≠ μ₀} × Bool) : (starFace y μ₀ a).1 ∈ boxZ4 (2 * d) := by
  rw [mem_boxZ4_iff]
  obtain ⟨ν, neg⟩ := a
  refine Finset.sup_le fun i hi ↦ ?_
  have h : (y i).natAbs ≤ infNormZ4 y :=
    Finset.le_sup (f := fun i ↦ (y i).natAbs) hi
  cases neg
  · simp only [starFace, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [starFace, ↓reduceIte, unshiftZ4]
    split <;> omega

/-! ## Section 6. The coefficient of the inverse coupling at a fixed lattice distance -/

/-- **In one chart.** The coupling times the four-point function of the scaled square of the
force of a link with three plaquette energies, plus the sum over the six faces of the link of
the kernels of four faces, is at most six times the error of the law of four plaquettes. -/
theorem star_quad (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hr : 2 * d + 2 * K + 1 < r) (hr₁ : 2 * d + 2 * K₁ + 1 < r)
    (hr₂ : 2 * d + 2 * K₂ + 1 < r)
    (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β) (ht₁ : 32 * (lineLength K₁ : ℝ) ^ 3 ≤ β)
    (ht₂ : 32 * (lineLength K₂ : ℝ) ^ 3 ≤ β)
    (z : S) {y : SiteZ4} (μ₀ : Fin 4) (hy : infNormZ4 y + 1 ≤ 2 * d)
    {a₂ a₃ a₄ : Face} (h₂ : a₂.1 ∈ boxZ4 (2 * d)) (h₃ : a₃.1 ∈ boxZ4 (2 * d))
    (h₄ : a₄.1 ∈ boxZ4 (2 * d))
    (n₂ : liftFace z a₂ ∉ linkStaplePlaquettes N (atSite z y, μ₀))
    (n₃ : liftFace z a₃ ∉ linkStaplePlaquettes N (atSite z y, μ₀))
    (n₄ : liftFace z a₄ ∉ linkStaplePlaquettes N (atSite z y, μ₀)) :
    |β * forceCum4 β (atSite z y, μ₀) (liftFace z a₂) (liftFace z a₃) (liftFace z a₄) +
      ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, quad (starFace y μ₀ a) a₂ a₃ a₄| ≤
      6 * quadCost β r K K₁ K₂ := by
  have h2M : 2 ≤ M := by omega
  have h3 : ∀ μ₀ : Fin 4, Fintype.card {ν : Fin 4 // ν ≠ μ₀} = 3 := by decide
  rw [beta_mul_forceCum4 h2M β _ n₂ n₃ n₄, star_sum h2M z y μ₀, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]
  calc |∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, (quad (starFace y μ₀ a) a₂ a₃ a₄ -
          cum4 β (liftFace z (starFace y μ₀ a)) (liftFace z a₂) (liftFace z a₃)
            (liftFace z a₄))|
      ≤ ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, |quad (starFace y μ₀ a) a₂ a₃ a₄ -
          cum4 β (liftFace z (starFace y μ₀ a)) (liftFace z a₂) (liftFace z a₃)
            (liftFace z a₄)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : {ν : Fin 4 // ν ≠ μ₀} × Bool, quadCost β r K K₁ K₂ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_sub_comm]
        exact free_quad he hm hb hM hK hK₁ hK₂ hr hr₁ hr₂ ht ht₁ ht₂ z
          (star_box hy μ₀ a) h₂ h₃ h₄
    _ = 6 * quadCost β r K K₁ K₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, h3 μ₀,
          nsmul_eq_mul]
        norm_num

/-- **THE COEFFICIENT OF THE INVERSE COUPLING AT A FIXED LATTICE DISTANCE.** For `T ≥ 2`, an
even side `M ≥ 16 T³⁶` and `β ≥ T³⁰⁰`, for a link and three faces of the box of radius `8 T`
whose plaquettes do not contain the link: `T` times the square of the sum of the coupling
times the four-point function of the scaled square of the force with the three plaquette
energies and of the kernels of four faces over the six faces of the link is at most
`9216 quadPrice`. -/
theorem star_quad_window (he : M = 2 * m) (hm : 2 ≤ m) (hT : 2 ≤ T)
    (hM : 16 * T ^ 36 ≤ M) (hb : (T : ℝ) ^ 300 ≤ β) (z : S) {y : SiteZ4} (μ₀ : Fin 4)
    (hy : infNormZ4 y + 1 ≤ 2 * (4 * T))
    {a₂ a₃ a₄ : Face} (h₂ : a₂.1 ∈ boxZ4 (2 * (4 * T))) (h₃ : a₃.1 ∈ boxZ4 (2 * (4 * T)))
    (h₄ : a₄.1 ∈ boxZ4 (2 * (4 * T)))
    (n₂ : liftFace z a₂ ∉ linkStaplePlaquettes N (atSite z y, μ₀))
    (n₃ : liftFace z a₃ ∉ linkStaplePlaquettes N (atSite z y, μ₀))
    (n₄ : liftFace z a₄ ∉ linkStaplePlaquettes N (atSite z y, μ₀)) :
    (T : ℝ) * (β * forceCum4 β (atSite z y, μ₀) (liftFace z a₂) (liftFace z a₃)
        (liftFace z a₄) +
      ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, quad (starFace y μ₀ a) a₂ a₃ a₄) ^ 2 ≤
      9216 * quadPrice := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw, hk, hk₁, hk₂, hr, hr₁, hr₂, hc, hc₁, hc₂⟩ := quad_sizes hT hM hb
  have h := star_quad he hm hp hw hk hk₁ hk₂ hr hr₁ hr₂ hc hc₁ hc₂ z μ₀ hy h₂ h₃ h₄ n₂ n₃ n₄
  have hs := quad_scale (T := T) (β := β) (by omega) hb
  have h2 : (β * forceCum4 β (atSite z y, μ₀) (liftFace z a₂) (liftFace z a₃)
        (liftFace z a₄) +
      ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, quad (starFace y μ₀ a) a₂ a₃ a₄) ^ 2 ≤
      (6 * quadCost β (reach T) T (innerRadius T) (outer T)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have e1 : (T : ℝ) * (6 * quadCost β (reach T) T (innerRadius T) (outer T)) ^ 2 =
      9216 * ((T : ℝ) * (quadCost β (reach T) T (innerRadius T) (outer T) / 16) ^ 2) := by
    ring
  calc (T : ℝ) * (β * forceCum4 β (atSite z y, μ₀) (liftFace z a₂) (liftFace z a₃)
          (liftFace z a₄) +
        ∑ a : {ν : Fin 4 // ν ≠ μ₀} × Bool, quad (starFace y μ₀ a) a₂ a₃ a₄) ^ 2
      ≤ (T : ℝ) * (6 * quadCost β (reach T) T (innerRadius T) (outer T)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hT0
    _ = 9216 * ((T : ℝ) * (quadCost β (reach T) T (innerRadius T) (outer T) / 16) ^ 2) := e1
    _ ≤ 9216 * quadPrice := mul_le_mul_of_nonneg_left hs (by norm_num)

end
end Aperanton.LinkForceInTheFourPointFunctionWithThreePlaquetteEnergiesAtAFixedDistance4D
