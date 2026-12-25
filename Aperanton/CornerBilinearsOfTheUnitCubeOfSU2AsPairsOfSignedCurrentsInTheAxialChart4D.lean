/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BilinearCurvatureOfSU2AsTheDotProductOfThePauliReadingsOfItsTwoPlaquettes4D
import Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D

/-!
# The corner bilinears of the unit cube of SU(2) as pairs of signed currents in the axial chart

Namespace `Aperanton.CornerBilinearsOfTheUnitCubeAsPairsOfSignedCurrents4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The corner plaquettes `orientedCornerPlaq U x ε μ ν` of the unit cube at a site `x` (root 383),
the bilinear curvature `curvBilinear χ` of two of them at one corner `ε` (the summands of the
pseudoscalar field and of the off-diagonal stress components, root 2494), the axial chart
`site v`, `frame v` of a site `v` with the area bounds of its frames (`AreaBound`, `adjacent`),
and the signed pairs `pair β (frame v) i p q` of the currents of two plaquettes (root 1733).

## What it proves

* `corner_conj`: for `μ < ν` the corner plaquette at the corner `ε` is the plaquette of the
  face, based at the corner `baseCorner ε μ ν` of the face, carried to `ε` along the path
  `cornerPath U x ε μ ν` of at most two links of the face.
* `site_ff`, `site_tf`, `site_ft`, `site_tt`: the site of the corner `ε` is the base site of the
  face moved by no step, one step or two steps, by the two bits of `ε` in the plane.
* `two_steps`, `corner_frame`: the frame of the chart at the base site of the face and the frame
  at the corner carried back along `cornerPath` differ within the area bound `lengthBound R`,
  when the cube lies in the chart box of side `R`.
* `corner_bilinear`: for elements `g₁⁻¹ P₁ g₁` and `g₂⁻¹ P₂ g₂` and any frame `h`,
  `curvBilinear χ` of the two is the sum over the colours of
  `reading (h g₁⁻¹) i P₁ * reading (h g₂⁻¹) i P₂`.
* `corner_pair`: THE CORNER BILINEAR IN THE CHART. For two different planes `μ < ν` and
  `ρ < σ` and a corner `ε` of a cube in the chart box:
  `β * curvBilinear χ (orientedCornerPlaq U x ε μ ν) (orientedCornerPlaq U x ε ρ σ)` less
  `∑ i, pair β (frame v) i p₁ p₂ U`, `p₁`, `p₂` the two faces, has a second moment under
  Wilson's law of at most `9 * (256 * lengthBound R ^ 2 * thirdBound / β)`.

## The constant at the values its hypotheses force

The error has the mean square of the order `R² / β`: with `lengthBound R = 8 R + 5` and
`thirdBound = 3125 / (4 e³)`, about `38.9`, it is at most about `9 · 10⁴ · (8 R + 5)² / β`,
against a summand `∑ i, pair` of the order one. It is small for `β` above `10⁵ R²` and on the
window of root 1800 (`R` of the order `T³⁶`, `β ≥ T³⁰⁰`).

## The controls

At the corner `ε` with both bits of both planes zero the two plaquettes are based at the
corner, the path is the unit and the two frames are the same: the difference is zero. For one
plane taken twice the statement is not made (`p₁ ≠ p₂` is used).

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42. The pseudoscalar field and the off-diagonal
stress components are sums over the sixteen corners of bilinears of two corner plaquettes; here
each summand is a sum over the colours of signed pairs of the chart, the letters in which the
Wick estimate for four currents is stated. It concludes no clause of the tower statement.
-/

namespace Aperanton.CornerBilinearsOfTheUnitCubeAsPairsOfSignedCurrents4D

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

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.GaugeCurvatureDualAndStress4D
  (curvBilinear orientedCornerPlaq orientedCornerPlaq_eq_conj_plaquetteHolonomy4D)
open Aperanton.BilinearCurvatureAsPauliReadings4D (curvBilinear_eq_sum_reading)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "L" => Link4D N
local notation "P" => Plaquette4D N
local notation "δ" => pairDeficit su2FundRep
local notation "S" => Site4D N
variable {β : ℝ} {m : ℕ} {R : ℕ}

/-! ## Section 1. The base corner of a face of the unit cube -/

/-- The corner of the face of the plane `(μ, ν)` of the unit cube that lies below the corner
`ε`: the two bits of the plane are set to zero. -/
def baseCorner (ε : Fin 4 → Bool) (μ ν : Fin 4) : Fin 4 → Bool :=
  Function.update (Function.update ε μ false) ν false

theorem base_left (ε : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    baseCorner ε μ ν μ = false := by
  unfold baseCorner
  rw [Function.update_of_ne hne,Function.update_self]

theorem base_right (ε : Fin 4 → Bool) (μ ν : Fin 4) : baseCorner ε μ ν ν = false := by
  unfold baseCorner
  rw [Function.update_self]

theorem base_else (ε : Fin 4 → Bool) {μ ν κ : Fin 4} (h1 : κ ≠ μ) (h2 : κ ≠ ν) :
    baseCorner ε μ ν κ = ε κ := by
  unfold baseCorner
  rw [Function.update_of_ne h2,Function.update_of_ne h1]

omit [NeZero M] in
theorem shift_apply_self (y : S) (i : Fin 4) : shiftSite4D y i i = y i + 1 := by
  unfold shiftSite4D
  rw [Function.update_self]

omit [NeZero M] in
theorem shift_apply_ne (y : S) {i κ : Fin 4} (h : κ ≠ i) : shiftSite4D y i κ = y κ := by
  unfold shiftSite4D
  rw [Function.update_of_ne h]

omit [NeZero M] in
/-- Both bits zero: the corner is the base corner of the face. -/
theorem site_ff (x : S) {ε : Fin 4 → Bool} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : ε μ = false) (hν : ε ν = false) :
    cubeShiftSite x (baseCorner ε μ ν) = cubeShiftSite x ε := by
  funext κ
  rw [cubeShiftSite_apply,cubeShiftSite_apply]
  by_cases h1 : κ = μ
  · rw [h1,base_left ε hne,hμ]
  · by_cases h2 : κ = ν
    · rw [h2,base_right,hν]
    · rw [base_else ε h1 h2]

omit [NeZero M] in
/-- The first bit one: the corner is one step from the base corner along the first axis. -/
theorem site_tf (x : S) {ε : Fin 4 → Bool} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : ε μ = true) (hν : ε ν = false) :
    shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ = cubeShiftSite x ε := by
  funext κ
  by_cases h1 : κ = μ
  · rw [h1,shift_apply_self,cubeShiftSite_apply,cubeShiftSite_apply,base_left ε hne,hμ]
    simp
  · rw [shift_apply_ne _ h1,cubeShiftSite_apply,cubeShiftSite_apply]
    by_cases h2 : κ = ν
    · rw [h2,base_right,hν]
    · rw [base_else ε h1 h2]

omit [NeZero M] in
/-- The second bit one: the corner is one step from the base corner along the second axis. -/
theorem site_ft (x : S) {ε : Fin 4 → Bool} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : ε μ = false) (hν : ε ν = true) :
    shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) ν = cubeShiftSite x ε := by
  funext κ
  by_cases h2 : κ = ν
  · rw [h2,shift_apply_self,cubeShiftSite_apply,cubeShiftSite_apply,base_right,hν]
    simp
  · rw [shift_apply_ne _ h2,cubeShiftSite_apply,cubeShiftSite_apply]
    by_cases h1 : κ = μ
    · rw [h1,base_left ε hne,hμ]
    · rw [base_else ε h1 h2]

omit [NeZero M] in
/-- Both bits one: the corner is two steps from the base corner. -/
theorem site_tt (x : S) {ε : Fin 4 → Bool} {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : ε μ = true) (hν : ε ν = true) :
    shiftSite4D (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ) ν =
      cubeShiftSite x ε := by
  funext κ
  by_cases h2 : κ = ν
  · rw [h2,shift_apply_self,shift_apply_ne _ (Ne.symm hne),cubeShiftSite_apply,
      cubeShiftSite_apply,base_right,hν]
    simp
  · rw [shift_apply_ne _ h2]
    by_cases h1 : κ = μ
    · rw [h1,shift_apply_self,cubeShiftSite_apply,cubeShiftSite_apply,base_left ε hne,hμ]
      simp
    · rw [shift_apply_ne _ h1,cubeShiftSite_apply,cubeShiftSite_apply,base_else ε h1 h2]

/-! ## Section 2. The corner plaquette as the plaquette of the face carried to the corner -/

/-- The path from the base corner of the face of the plane `(μ, ν)` to the corner `ε`: no link,
one link or two links of the face. -/
def cornerPath (U : Ω) (x : S) (ε : Fin 4 → Bool) (μ ν : Fin 4) : G₂ :=
  if ε μ then
    if ε ν then U (cubeShiftSite x (baseCorner ε μ ν), μ) *
      U (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ, ν)
    else U (cubeShiftSite x (baseCorner ε μ ν), μ)
  else if ε ν then U (cubeShiftSite x (baseCorner ε μ ν), ν) else 1

/-- The face of the plane `(μ, ν)` of the unit cube at `x` that contains the corner `ε`. -/
def cornerTile (x : S) (ε : Fin 4 → Bool) (μ ν : Fin 4) (h : μ < ν) : P :=
  (cubeShiftSite x (baseCorner ε μ ν), ⟨(μ, ν), h⟩)

omit [NeZero M] in
theorem cornerPath_cont (x : S) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    Continuous (fun U : Ω ↦ cornerPath U x ε μ ν) := by
  unfold cornerPath
  split_ifs
  · exact (continuous_apply _).mul (continuous_apply _)
  · exact continuous_apply _
  · exact continuous_apply _
  · exact continuous_const

omit [NeZero M] in
/-- **The corner plaquette is the plaquette of its face carried to the corner.** -/
theorem corner_conj (U : Ω) (x : S) (ε : Fin 4 → Bool) {μ ν : Fin 4} (hab : μ < ν) :
    orientedCornerPlaq U x ε μ ν =
      (cornerPath U x ε μ ν)⁻¹ * plaquetteHolonomy4D U (cornerTile x ε μ ν hab) *
        cornerPath U x ε μ ν := by
  rw [orientedCornerPlaq_eq_conj_plaquetteHolonomy4D U x ε hab]
  unfold cornerPath cornerTile baseCorner
  cases ε μ <;> cases ε ν <;>
    simp only [Bool.false_eq_true,↓reduceIte,inv_one,one_mul,mul_one]

/-! ## Section 3. The frame of the chart at the corner, carried back along the path -/

/-- The frames of the chart at a site and at the end of two steps, the second carried back along
the two links. -/
theorem two_steps (v y : S) (i j : Fin 4) (hi : ((y + v) i).val + 1 < M)
    (hj : ((shiftSite4D y i + v) j).val + 1 < M) :
    AreaBound ((height (y + v) : ℝ) + 1 + ((height (shiftSite4D y i + v) : ℝ) + 1))
      (site v y)
      (fun U ↦ site v (shiftSite4D (shiftSite4D y i) j) U *
        (U (y,i) * U (shiftSite4D y i,j))⁻¹) := by
  have hA := adjacent v y i hi
  have hB := adjacent v (shiftSite4D y i) j hj
  have hB' : AreaBound ((height (shiftSite4D y i + v) : ℝ) + 1)
      (fun U ↦ site v (shiftSite4D y i) U * (U (y,i))⁻¹)
      (fun U ↦ site v (shiftSite4D (shiftSite4D y i) j) U *
        (U (y,i) * U (shiftSite4D y i,j))⁻¹) :=
    hB.change fun U ↦ by rw [mul_inv_rev,← mul_assoc,pairDeficit_mul_right]
  exact hA.trans hB' (by positivity) (by positivity)

/-- **The frame of the chart at the base site of a face and the frame at a corner of the face
carried back along the path** differ within the area bound of the chart box. -/
theorem corner_frame (v x : S) (ε : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hbox : ∀ η : Fin 4 → Bool, inBox4D R (cubeShiftSite x η + v))
    (hstep : ∀ (η : Fin 4 → Bool) (i : Fin 4), ((cubeShiftSite x η + v) i).val + 1 < M) :
    AreaBound (lengthBound R) (site v (cubeShiftSite x (baseCorner ε μ ν)))
      (fun U ↦ site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹) := by
  have hh (η : Fin 4 → Bool) : (height (cubeShiftSite x η + v) : ℝ) ≤ 4 * (R : ℝ) :=
    height_le (hbox η)
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  cases hμ : ε μ <;> cases hν : ε ν
  · have e2 : (fun U : Ω ↦ site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹) =
        site v (cubeShiftSite x (baseCorner ε μ ν)) := by
      funext U
      rw [site_ff x hne hμ hν]
      unfold cornerPath
      simp only [hμ,hν,Bool.false_eq_true,↓reduceIte,inv_one,mul_one]
    rw [e2]
    exact AreaBound.refl _ _
  · have e2 : (fun U : Ω ↦ site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹) =
        fun U ↦ site v (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) ν) U *
          (U (cubeShiftSite x (baseCorner ε μ ν),ν))⁻¹ := by
      funext U
      rw [site_ft x hne hμ hν]
      unfold cornerPath
      simp only [hμ,hν,Bool.false_eq_true,↓reduceIte]
    rw [e2]
    exact (adjacent v _ ν (hstep _ ν)).mono (by positivity)
      (by unfold lengthBound; linarith only [hh (baseCorner ε μ ν),hR])
  · have e2 : (fun U : Ω ↦ site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹) =
        fun U ↦ site v (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ) U *
          (U (cubeShiftSite x (baseCorner ε μ ν),μ))⁻¹ := by
      funext U
      rw [site_tf x hne hμ hν]
      unfold cornerPath
      simp only [hμ,hν,Bool.false_eq_true,↓reduceIte]
    rw [e2]
    exact (adjacent v _ μ (hstep _ μ)).mono (by positivity)
      (by unfold lengthBound; linarith only [hh (baseCorner ε μ ν),hR])
  · have e2 : (fun U : Ω ↦ site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹) =
        fun U ↦ site v (shiftSite4D (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ) ν) U *
          (U (cubeShiftSite x (baseCorner ε μ ν),μ) *
            U (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ,ν))⁻¹ := by
      funext U
      rw [site_tt x hne hμ hν]
      unfold cornerPath
      simp only [hμ,hν,↓reduceIte]
    have e1 : shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ =
        cubeShiftSite x (Function.update ε ν false) := by
      have h' : (Function.update ε ν false) μ = true := by
        rw [Function.update_of_ne hne,hμ]
      have h'' : (Function.update ε ν false) ν = false := Function.update_self _ _ _
      have hb : baseCorner (Function.update ε ν false) μ ν = baseCorner ε μ ν := by
        funext κ
        by_cases h2 : κ = ν
        · rw [h2,base_right,base_right]
        · by_cases h1 : κ = μ
          · rw [h1,base_left _ hne,base_left _ hne]
          · rw [base_else _ h1 h2,base_else _ h1 h2,Function.update_of_ne h2]
      rw [← hb]
      exact site_tf x hne h' h''
    rw [e2]
    have hs2 : ((shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ + v) ν).val + 1 < M := by
      rw [e1]
      exact hstep _ ν
    have hh2 : (height (shiftSite4D (cubeShiftSite x (baseCorner ε μ ν)) μ + v) : ℝ) ≤
        4 * (R : ℝ) := by
      rw [e1]
      exact hh _
    exact (two_steps v _ μ ν (hstep _ μ) hs2).mono (by positivity)
      (by unfold lengthBound; linarith only [hh (baseCorner ε μ ν),hh2,hR])

/-! ## Section 4. The bilinear curvature of two carried plaquettes in one frame -/

/-- The reading of a carried element in a frame is the reading of the element in the frame
carried back. -/
theorem reading_conj (h g A : G₂) (i : Fin 3) :
    reading h i (g⁻¹ * A * g) = reading (h * g⁻¹) i A := by
  rw [reading_eq,reading_eq]
  congr 1
  group

/-- **The bilinear curvature of two carried elements** in the readings of one frame. -/
theorem corner_bilinear (h g₁ g₂ A₁ A₂ : G₂) :
    curvBilinear χ (g₁⁻¹ * A₁ * g₁) (g₂⁻¹ * A₂ * g₂) =
      ∑ i, reading (h * g₁⁻¹) i A₁ * reading (h * g₂⁻¹) i A₂ := by
  rw [curvBilinear_eq_sum_reading h]
  simp_rw [reading_conj]

/-! ## Section 5. The corner bilinear in the chart -/

/-- **The corner bilinear in the chart.** For two different planes and a corner of a cube in
the chart box, `β` times the bilinear curvature of the two corner plaquettes is the sum over the
colours of the signed pairs of the two faces in the frame of the chart, up to a function of
small second moment. -/
theorem corner_pair (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v x : S)
    (ε : Fin 4 → Bool) {μ ν ρ σ : Fin 4} (h₁ : μ < ν) (h₂ : ρ < σ)
    (hpl : (ρ, σ) ≠ (μ, ν))
    (hbox : ∀ η : Fin 4 → Bool, inBox4D R (cubeShiftSite x η + v))
    (hstep : ∀ (η : Fin 4 → Bool) (i : Fin 4), ((cubeShiftSite x η + v) i).val + 1 < M) :
    SqCost β (9 * (256 * lengthBound R ^ 2 * thirdBound / β))
      (fun U ↦ β * curvBilinear χ (orientedCornerPlaq U x ε μ ν)
          (orientedCornerPlaq U x ε ρ σ) -
        ∑ i, pair β (frame v) i (cornerTile x ε μ ν h₁) (cornerTile x ε ρ σ h₂) U) := by
  let F₁ (U : Ω) := site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹
  let F₂ (U : Ω) := site v (cubeShiftSite x ε) U * (cornerPath U x ε ρ σ)⁻¹
  let D (p : P) (U : Ω) : G₂ := if p = cornerTile x ε μ ν h₁ then F₁ U else F₂ U
  have hne : cornerTile x ε ρ σ h₂ ≠ cornerTile x ε μ ν h₁ := by
    intro h
    exact hpl (congrArg (fun q : P ↦ q.2.1) h)
  have hF₁ : Continuous F₁ := (site_cont v _).mul (cornerPath_cont x ε μ ν).inv
  have hF₂ : Continuous F₂ := (site_cont v _).mul (cornerPath_cont x ε ρ σ).inv
  have hD : ∀ p, Continuous (D p) := by
    intro p
    by_cases hp : p = cornerTile x ε μ ν h₁
    · have e : D p = F₁ := by
        funext U
        exact ite_eq_left hp
      rw [e]
      exact hF₁
    · have e : D p = F₂ := by
        funext U
        exact ite_eq_right hp
      rw [e]
      exact hF₂
  have e₁ (U : Ω) : D (cornerTile x ε μ ν h₁) U =
      site v (cubeShiftSite x ε) U * (cornerPath U x ε μ ν)⁻¹ := ite_eq_left rfl
  have e₂ (U : Ω) : D (cornerTile x ε ρ σ h₂) U =
      site v (cubeShiftSite x ε) U * (cornerPath U x ε ρ σ)⁻¹ := ite_eq_right hne
  have e₁' : D (cornerTile x ε μ ν h₁) = F₁ := by
    funext U
    exact ite_eq_left rfl
  have e₂' : D (cornerTile x ε ρ σ h₂) = F₂ := by
    funext U
    exact ite_eq_right hne
  have hA₁ : AreaBound (lengthBound R) (D (cornerTile x ε μ ν h₁))
      (frame v (cornerTile x ε μ ν h₁)) := by
    rw [e₁']
    exact (corner_frame v x ε (ne_of_lt h₁) hbox hstep).symm
  have hA₂ : AreaBound (lengthBound R) (D (cornerTile x ε ρ σ h₂))
      (frame v (cornerTile x ε ρ σ h₂)) := by
    rw [e₂']
    exact (corner_frame v x ε (ne_of_lt h₂) hbox hstep).symm
  let X (i : Fin 3) (U : Ω) :=
    β * changePair D (frame v) i (cornerTile x ε μ ν h₁) (cornerTile x ε ρ σ h₂) U
  have hX (i : Fin 3) : SqCost β (256 * lengthBound R ^ 2 * thirdBound / β) (X i) :=
    scaled_sq hb (changePair_cont hD (frame_cont v) i _ _)
      (changePair_bound he hm hb hD (frame_cont v) i hA₁ hA₂)
  have hs := SqCost.sum (Finset.univ : Finset (Fin 3)) (X := X) fun i _ ↦ hX i
  have hid (U : Ω) : β * curvBilinear χ (orientedCornerPlaq U x ε μ ν)
      (orientedCornerPlaq U x ε ρ σ) -
        ∑ i, pair β (frame v) i (cornerTile x ε μ ν h₁) (cornerTile x ε ρ σ h₂) U =
      ∑ i, X i U := by
    have hc : curvBilinear χ (orientedCornerPlaq U x ε μ ν) (orientedCornerPlaq U x ε ρ σ) =
        ∑ i, field D i (cornerTile x ε μ ν h₁) U * field D i (cornerTile x ε ρ σ h₂) U := by
      rw [corner_conj U x ε h₁,corner_conj U x ε h₂,
        corner_bilinear (site v (cubeShiftSite x ε) U)]
      unfold field
      rw [e₁ U,e₂ U]
    rw [hc,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold X changePair pair
    ring
  change SqCost β _ (fun U ↦ β * curvBilinear χ (orientedCornerPlaq U x ε μ ν)
    (orientedCornerPlaq U x ε ρ σ) -
      ∑ i, pair β (frame v) i (cornerTile x ε μ ν h₁) (cornerTile x ε ρ σ h₂) U)
  simp_rw [hid]
  refine hs.mono (le_of_eq ?_)
  rw [Finset.card_univ,Fintype.card_fin]
  push_cast
  ring

end

end Aperanton.CornerBilinearsOfTheUnitCubeAsPairsOfSignedCurrents4D
