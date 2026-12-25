/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D

/-!
# The Wick estimate for four signed Wilson currents of two colours in an axial chart

Namespace `Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's measure of SU(2) on an even torus, `law M β`; the signed currents
`field (frame v) j p` of the plaquettes in the axial chart `frame v` (roots 1715 to 1722), their
signed pairs `pair β (frame v) j p q = β * (field j p * field j q)` and the means
`corr β (frame v) j p q` of the pairs (root 1739); the moves `move e g j t` of one link in the
colour `j` (the module of the conditional identities in transported frames).

## What it proves

* `double_move`, `same_kick`, `sum_double_kick`: a plaquette of a link after a quarter turn in
  the colour `i` that follows a turn `τ` in the colour `j` is
  `cos τ` times its value at `τ = 0` plus `sin τ` times its value at `τ = π / 2`; two quarter
  turns of one colour reverse the plaquette; the squares of the three double quarter turns sum
  to `4` less the square of the single one.
* `field_cross_deriv`, `cross_square`: the derivative of a current of the colour `i` along the
  move of the colour `j` is `cross e g i j p`, the plaquette under the two quarter turns with
  the sign of the link, and for `i ≠ j` its square is at most `4 * defect p`.
* `triple_identity`: THE IDENTITY OF THREE CURRENTS OF ONE COLOUR at a link, in the frame adapted
  to the link: the mean of `pair j a b` against `β * field j c * row e j` is
  `Σ incidence e a * (the mean of face a * pair j b c)` over the three faces in turn.
* `cross_identity`: the same for a pair of the colour `i` and a third current of the colour `j`.
* `four_current`: THE WICK ESTIMATE FOR FOUR CURRENTS OF ONE COLOUR. For faces `a, b, c` of the
  chart box of a site `z` and a moved cube face `t = moved z u x`:
  `(dot (pair j a b) (pair j c t) - κ a b * κ c t - κ b c * κ a t - κ a c * κ b t)²` is at most
  `tripleContactPrice β r K`, with `κ p q = corr β (frame v) j p q`.
* `four_current_cross`: THE SAME FOR TWO COLOURS `i ≠ j`:
  `(dot (pair i a b) (pair j c t) - κᵢ a b * κⱼ c t)² ≤ crossContactPrice β r K`.

## The constants at the values their hypotheses force

`tripleContactPrice β r K = 2 * (16 * productPrice * mixConstant / K +
smoothingCost K (tripleLapPrice β (width r)))`: the first term falls like `1 / K` with the
constant of the fourth moment on lines (`lineConstant = 5¹⁴ · 9 · 64⁴ · cutConstant` under a
square root), the second is `(K² / 2)²` times a sum of terms of the orders `r² / β` and
`1 / β²`. Both are small on the window of root 1800 (`K = T⁷`, `r` of the order `T³⁶`,
`β ≥ T³⁰⁰`), and on no window with `β` below a power of `K`. The two prices are of the same
orders as `wickError` of root 1745.

## The controls

With `a = b` and the three colours summed, `pair j a a` is four times the plaquette energy less
its square, and the first statement is `wick_bound` of root 1745 with other constants. With
`i = j` the function `cross e g i i p` is `incidence e p * face p`, the contact of root 1739.
For the circle group there is one colour and no second statement.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42 (the floors of the reflected two-point
functions of the pseudoscalar field and of the stress component `(0, 1)`) and the states of
plaquette words of conjunct 43. Those fields are sums of products of two currents of two
plaquettes at one corner (the module of the bilinear curvature in Pauli readings); their pair
law at the scale of the lattice is the sum over the colours of the two statements here. The
chart chain of roots 1739 to 1800 holds one plaquette energy against a pair; here a pair stands
against a pair. It concludes no clause of the tower statement.
-/

namespace Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGaugeModel4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
  (ballCondGibbsMeasure ballCondExpect_eq_integral_gibbs
    ballCondExpect_linkVar_schwingerDyson_eq_zero)
open Aperanton.Psychrotes Aperanton.Klitys
open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D

open Aperanton.ConditionalWilsonIdentitiesInTransportedPauliFrames4D
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (law full integrable)
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D
  (current_difference conjugate_distance reverse_current four_characters)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.AnnulusMeanSecondMomentBound4D

open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D

open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.PlaquetteFourthCumulant4D (plaqThrough planeOf_of_lt planeOf_of_gt
  exists_plaqThrough_eq unshiftSite4D)
open Aperanton.PlaquetteSliceCumulant4D (shiftSite4D_unshiftSite4D)

open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
open Aperanton.ExactContactOfTwoDiscreteHarmonicAverages4D
open Aperanton.ConditionalVarianceShellDecomposition4D (torusInfDist_le_side)

open Aperanton.TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D
open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D
open Aperanton.CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D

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
variable {β : ℝ} {m : ℕ} {ρ : ℝ}

variable {R : ℕ} {v : Site4D (cube4 M)} {e : Link4D (cube4 M)}
  {B : Plaquette4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → SU2Group}
  {F : (Link4D (cube4 M) → SU2Group) → ℝ}

/-! ## Section 1. Squares of sums of two, three and four numbers -/

/-- The square of a difference of two numbers. -/
theorem two_sub {x y X Y : ℝ} (hx : x ^ 2 ≤ X) (hy : y ^ 2 ≤ Y) :
    (x - y) ^ 2 ≤ 2 * (X + Y) := by
  linarith only [hx,hy,sq_nonneg (x + y)]

/-- The square of a sum of three numbers. -/
theorem three_add {x y z X Y Z : ℝ} (hx : x ^ 2 ≤ X) (hy : y ^ 2 ≤ Y) (hz : z ^ 2 ≤ Z) :
    (x + y + z) ^ 2 ≤ 3 * (X + Y + Z) := by
  linarith only [hx,hy,hz,sq_nonneg (x - y),sq_nonneg (x - z),sq_nonneg (y - z)]

/-- The square of a sum of four numbers. -/
theorem four_add {x y z w X Y Z W : ℝ} (hx : x ^ 2 ≤ X) (hy : y ^ 2 ≤ Y) (hz : z ^ 2 ≤ Z)
    (hw : w ^ 2 ≤ W) : (x + y + z + w) ^ 2 ≤ 4 * (X + Y + Z + W) := by
  linarith only [hx,hy,hz,hw,sq_nonneg (x - y),sq_nonneg (x - z),sq_nonneg (x - w),
    sq_nonneg (y - z),sq_nonneg (y - w),sq_nonneg (z - w)]

/-- The square of one number less three others. -/
theorem four_sub {x y z w X Y Z W : ℝ} (hx : x ^ 2 ≤ X) (hy : y ^ 2 ≤ Y) (hz : z ^ 2 ≤ Z)
    (hw : w ^ 2 ≤ W) : (x - y - z - w) ^ 2 ≤ 4 * (X + Y + Z + W) := by
  linarith only [hx,hy,hz,hw,sq_nonneg (x + y),sq_nonneg (x + z),sq_nonneg (x + w),
    sq_nonneg (y - z),sq_nonneg (y - w),sq_nonneg (z - w)]

/-! ## Section 2. A quarter turn of one colour after a turn of another -/

omit [NeZero M] in
/-- Two moves of one link in two colours: the first move in the frame turned by the second. -/
theorem move_swap {g : Ω → G₂} (hge : Fixed e g) (i j : Fin 3) (s τ : ℝ) (U : Ω) :
    move e g i s (move e g j τ U) =
      move e (fun V ↦ g V * (rotation (g V) i s)⁻¹) j τ (move e g i s U) := by
  have h1 : g (linkMul e (rotation (g U) j τ) U) = g U := hge _ _
  have h2 : g (linkMul e (rotation (g U) i s) U) = g U := hge _ _
  have h3 : rotation (g U) i s * rotation (g U) j τ * (rotation (g U) i s)⁻¹ *
      rotation (g U) i s = rotation (g U) i s * rotation (g U) j τ := by group
  change linkMul e (rotation (g (linkMul e (rotation (g U) j τ) U)) i s)
      (linkMul e (rotation (g U) j τ) U) =
    linkMul e (rotation (g (linkMul e (rotation (g U) i s) U) *
      (rotation (g (linkMul e (rotation (g U) i s) U)) i s)⁻¹) j τ)
      (linkMul e (rotation (g U) i s) U)
  rw [h1,h2,linkMul_linkMul,linkMul_linkMul,← rotation_conj,h3]

/-- A plaquette of a link after a quarter turn in the colour `i` that follows a turn in the
colour `j`. -/
theorem double_move (hm : 2 ≤ M) {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i j : Fin 3) (τ : ℝ) (U : Ω) :
    face p (move e g i (Real.pi / 2) (move e g j τ U)) =
      Real.cos τ * face p (move e g i (Real.pi / 2) U) +
        Real.sin τ * face p (move e g i (Real.pi / 2) (move e g j (Real.pi / 2) U)) := by
  have h := incident_move hm hp (fun V ↦ g V * (rotation (g V) i (Real.pi / 2))⁻¹) j τ
    (move e g i (Real.pi / 2) U)
  rw [move_swap hge i j (Real.pi / 2) τ U,move_swap hge i j (Real.pi / 2) (Real.pi / 2) U,h]
  unfold kick
  ring

/-- Two quarter turns of one colour reverse the plaquette. -/
theorem same_kick (hm : 2 ≤ M) {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (V : Ω) :
    face p (move e g i (Real.pi / 2) (move e g i (Real.pi / 2) V)) = -face p V := by
  rw [move_add hge,incident_move hm hp,show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    Real.cos_pi,Real.sin_pi]
  ring

/-- The squares of the plaquette under a quarter turn in the colour `i` after a quarter turn in
each of the three colours. -/
theorem sum_double_kick (hm : 2 ≤ M) {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i : Fin 3) (V : Ω) :
    ∑ k, face p (move e g i (Real.pi / 2) (move e g k (Real.pi / 2) V)) ^ 2 =
      4 - face p (move e g i (Real.pi / 2) V) ^ 2 := by
  have hmv (k : Fin 3) : move e g i (Real.pi / 2) (move e g k (Real.pi / 2) V) =
      linkMul e (rotation (g V) i (Real.pi / 2) * rotation (g V) k (Real.pi / 2)) V := by
    have h1 : g (linkMul e (rotation (g V) k (Real.pi / 2)) V) = g V := hge _ _
    change linkMul e (rotation (g (linkMul e (rotation (g V) k (Real.pi / 2)) V)) i
      (Real.pi / 2)) (linkMul e (rotation (g V) k (Real.pi / 2)) V) = _
    rw [h1,linkMul_linkMul]
  have hm1 : move e g i (Real.pi / 2) V = linkMul e (rotation (g V) i (Real.pi / 2)) V := rfl
  simp_rw [hmv]
  rw [hm1]
  unfold face
  rcases plaquetteHolonomy4D_linkMul_shape («N» := N) (fun _ ↦ hm) e V hp with
    ⟨A,Q,-,h⟩ | ⟨A,Q,-,h⟩
  · simp_rw [h]
    have hk (k : Fin 3) :
        χ (A * (rotation (g V) i (Real.pi / 2) * rotation (g V) k (Real.pi / 2)) * Q) =
          -reading (g V) k (Q * (A * rotation (g V) i (Real.pi / 2))) := by
      rw [← mul_assoc A,char_between,Real.cos_pi_div_two,Real.sin_pi_div_two]
      ring
    simp_rw [hk,neg_sq]
    change power (g V) (Q * (A * rotation (g V) i (Real.pi / 2))) = _
    rw [power_eq,su2_charPlaq_comm Q (A * rotation (g V) i (Real.pi / 2))]
  · simp_rw [h]
    have hk (k : Fin 3) :
        χ (A * (rotation (g V) i (Real.pi / 2) * rotation (g V) k (Real.pi / 2))⁻¹ * Q) =
          reading (g V) k ((rotation (g V) i (Real.pi / 2))⁻¹ * Q * A) := by
      rw [mul_inv_rev,rotation_inv (g V) k,← mul_assoc A,
        mul_assoc (A * rotation (g V) k (-(Real.pi / 2))),char_between,Real.cos_neg,
        Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
      ring
    simp_rw [hk]
    change power (g V) ((rotation (g V) i (Real.pi / 2))⁻¹ * Q * A) = _
    rw [power_eq,su2_charPlaq_comm ((rotation (g V) i (Real.pi / 2))⁻¹ * Q) A,← mul_assoc]

/-- The derivative of a kick of the colour `i` along the move of the colour `j`. -/
theorem kick_cross_deriv (hm : 2 ≤ M) {p : P} (hp : p ∈ linkStaplePlaquettes N e)
    {g : Ω → G₂} (hge : Fixed e g) (i j : Fin 3) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ kick e g i p (move e g j τ U))
      (-face p (move e g i (Real.pi / 2) (move e g j (Real.pi / 2) (move e g j t U)))) t := by
  have hf (τ : ℝ) : kick e g i p (move e g j τ U) =
      Real.cos τ * -face p (move e g i (Real.pi / 2) U) +
        Real.sin τ * -face p (move e g i (Real.pi / 2) (move e g j (Real.pi / 2) U)) := by
    unfold kick
    rw [double_move hm hp hge i j τ U]
    ring
  simp_rw [hf]
  have h := ((Real.hasDerivAt_cos t).mul_const (-face p (move e g i (Real.pi / 2) U))).add
    ((Real.hasDerivAt_sin t).mul_const
      (-face p (move e g i (Real.pi / 2) (move e g j (Real.pi / 2) U))))
  refine h.congr_deriv ?_
  rw [move_add hge,double_move hm hp hge i j (Real.pi / 2 + t) U,Real.cos_add,Real.sin_add,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

/-- The plaquette of a link under two quarter turns, with the sign of the link: the derivative
of a current of the colour `i` along the move of the colour `j`. -/
def cross (e : L) (g : Ω → G₂) (i j : Fin 3) (p : P) (V : Ω) :=
  -(incidence e p * face p (move e g i (Real.pi / 2) (move e g j (Real.pi / 2) V)))

theorem cross_cont (e : L) {g : Ω → G₂} (hg : Continuous g) (i j : Fin 3) (p : P) :
    Continuous (cross e g i j p) :=
  (continuous_const.mul ((face_cont p).comp
    ((move_cont e hg i _).comp (move_cont e hg j _)))).neg

/-- The derivative of a current of the colour `i` along the move of the colour `j`. -/
theorem field_cross_deriv (hm : 2 ≤ M) {g : Ω → G₂} (hge : Fixed e g)
    {w : P → Ω → G₂} (hwe : ∀ p, p ∉ linkStaplePlaquettes N e → Fixed e (w p))
    (i j : Fin 3) (p : P) (U : Ω) (t : ℝ) :
    HasDerivAt (fun τ ↦ field (baseFrame e g w) i p (move e g j τ U))
      (cross e g i j p (move e g j t U)) t := by
  by_cases hp : p ∈ linkStaplePlaquettes N e
  · have hf (V : Ω) : field (baseFrame e g w) i p V = incidence e p * kick e g i p V := by
      rw [kick_field hm hp g w,← mul_assoc,← sq,incidence_sq hp,one_mul]
    simp_rw [hf]
    exact ((kick_cross_deriv hm hp hge i j U t).const_mul _).congr_deriv
      (by unfold cross; ring)
  have h (τ : ℝ) : field (baseFrame e g w) i p (move e g j τ U) =
      reading (w p U) i (plaquetteHolonomy4D U p) := by
    unfold field baseFrame move
    rw [ite_eq_right hp,hwe p hp,plaquetteHolonomy4D_linkMul_of_not_mem_staple _ _ _ hp]
  have hz : cross e g i j p (move e g j t U) = 0 := by
    unfold cross incidence
    rw [ite_eq_right hp,zero_mul,neg_zero]
  simp_rw [h]
  rw [hz]
  exact hasDerivAt_const _ _

/-- For two colours the square of the derivative of a current along the move is at most four
times the defect of its plaquette. -/
theorem cross_square (hm : 2 ≤ M) {g : Ω → G₂} (hge : Fixed e g) {i j : Fin 3} (hij : i ≠ j)
    (p : P) (V : Ω) : cross e g i j p V ^ 2 ≤ 4 * defect p V := by
  by_cases hp : p ∈ linkStaplePlaquettes N e
  · have hs := sum_double_kick hm hp hge i V
    have hsub : ∑ k ∈ ({i, j} : Finset (Fin 3)),
        face p (move e g i (Real.pi / 2) (move e g k (Real.pi / 2) V)) ^ 2 ≤
          ∑ k, face p (move e g i (Real.pi / 2) (move e g k (Real.pi / 2) V)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hij,hs,same_kick hm hp hge i V] at hsub
    unfold cross defect
    rw [neg_sq,mul_pow,incidence_sq hp,one_mul]
    nlinarith [hsub,sq_nonneg (face p (move e g i (Real.pi / 2) V)),
      sq_nonneg (face p V - 2)]
  unfold cross incidence
  rw [ite_eq_right hp,zero_mul,neg_zero]
  nlinarith [defect_nn p V]

/-! ## Section 3. Second moments -/

/-- A plaquette against a function: twice the mean less the defect against the function. -/
theorem face_dot (p : P) (hF : Continuous F) :
    dot β (face p) F = 2 * mean β F - dot β (defect p) F := by
  have h₁ : Integrable (fun U ↦ 2 * F U) (law M β) := (integrable β hF).const_mul 2
  have h₂ : Integrable (fun U ↦ defect p U * F U) (law M β) :=
    integrable β ((defect_cont p).mul hF)
  unfold dot mean
  rw [← integral_const_mul,← integral_sub h₁ h₂]
  congr 1
  funext U
  unfold defect
  ring

/-- The defect of a plaquette against a function of bounded second moment. -/
theorem defect_dot (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (p : P)
    (hF : SqCost β ρ F) : dot β (defect p) F ^ 2 ≤ secondPrice * ρ / β ^ 2 := by
  have hh := dot_bound (basic_defect he hm hb p) hF
  have hm' : dot β (fun U ↦ β * defect p U) F = β * dot β (defect p) F := by
    unfold dot
    rw [← integral_const_mul]
    congr 1
    funext U
    ring
  rw [hm',mul_pow] at hh
  rwa [le_div_iff₀ (by positivity : 0 < β ^ 2),mul_comm]

/-- The second moment of one current. -/
theorem field_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (p : P) :
    SqCost β (2 * (secondPrice + 1) / β) (field B j p) := by
  have hd := basic_defect he hm hb p
  have hc := field_cont hB j p
  have h (U : Ω) : β * field B j p U ^ 2 ≤ 2 * ((β * defect p U) ^ 2 + 1) := by
    have h₁ := mul_le_mul_of_nonneg_left (field_square B j p U) hb.le
    nlinarith [h₁,sq_nonneg (β * defect p U - 1)]
  have i₀ : Integrable (fun U ↦ β * field B j p U ^ 2) (law M β) :=
    (integrable β (hc.pow 2)).const_mul β
  have i₁ : Integrable (fun U ↦ (β * defect p U) ^ 2) (law M β) := integrable β (hd.1.pow 2)
  have i₂ : Integrable (fun _ : Ω ↦ (1 : ℝ)) (law M β) := integrable_const 1
  have hi : Integrable (fun U ↦ 2 * ((β * defect p U) ^ 2 + 1)) (law M β) :=
    (i₁.add i₂).const_mul 2
  have h₂ := integral_mono i₀ hi h
  rw [integral_const_mul,integral_const_mul,integral_add i₁ i₂,integral_const,
    probReal_univ,one_smul] at h₂
  have h₃ : (∫ U, (β * defect p U) ^ 2 ∂law M β) ≤ secondPrice := hd.2
  refine ⟨hc,?_⟩
  rw [le_div_iff₀ hb,mul_comm]
  linarith only [h₂,h₃]

/-- The second moment of the scaled flux of one face at a link. -/
theorem flux_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (hB : ∀ p, Continuous (B p)) (j : Fin 3) (q : P) (e : L) :
    SqCost β (36 * productPrice) (fun U ↦ β * flux e B j q U) := by
  let X (p : P) (U : Ω) := incidence e p * pair β B j q p U
  have hx (p) (hp : p ∈ linkStaplePlaquettes N e) : SqCost β productPrice (X p) := by
    have h := (pair_cost he hm hb hB j q p).smul (incidence e p)
    rw [incidence_sq hp,one_mul] at h
    exact h
  have hs := SqCost.sum _ (X := X) hx
  rw [card_linkStaplePlaquettes («N» := N) (fun _ ↦ by change 2 ≤ M; omega)] at hs
  have ht (U : Ω) : β * flux e B j q U = ∑ p ∈ linkStaplePlaquettes N e, X p U := by
    rw [flux,row,divergence,Finset.mul_sum,Finset.mul_sum]
    have hu : ∑ p ∈ linkStaplePlaquettes N e, X p U = ∑ p, X p U :=
      Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
        simp only [X,incidence,hp,↓reduceIte,zero_mul]
    rw [hu]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold X pair; ring
  simp_rw [ht]
  exact hs.mono (le_of_eq (by push_cast; ring))

/-- The second moment of a current of one colour times the derivative of a current of another
colour. -/
theorem cross_cost (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) {g : Ω → G₂}
    (hg : Continuous g) (hge : Fixed e g) (hB : ∀ p, Continuous (B p)) {i j : Fin 3}
    (hij : i ≠ j) (p q : P) :
    SqCost β productPrice (fun U ↦ β * (cross e g i j p U * field B i q U)) := by
  have hc : Continuous (fun U ↦ β * (cross e g i j p U * field B i q U)) :=
    continuous_const.mul ((cross_cont e hg i j p).mul (field_cont hB i q))
  have h (U : Ω) : (β * (cross e g i j p U * field B i q U)) ^ 2 ≤
      16 * (β * defect p U * (β * defect q U)) := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (cross_square (by omega) hge hij p U)
      (field_square B i q U) (sq_nonneg _) (by have := defect_nn p U; positivity))
      (sq_nonneg β)).trans_eq ?_
    ring
  have hp := basic_defect he hm hb p
  have hq := basic_defect he hm hb q
  have hi : Integrable (fun U ↦ β * defect p U * (β * defect q U)) (law M β) :=
    integrable β (hp.1.mul hq.1)
  refine ⟨hc,(integral_mono (integrable β (hc.pow 2)) (hi.const_mul 16) h).trans ?_⟩
  rw [integral_const_mul,productPrice]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_of_sq_le_sq (by rw [sq secondPrice]; exact dot_bound hp hq) hp.nonneg

/-- The normal test of a cycle difference has a small second moment. -/
theorem cycle_normal (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (j : Fin 3) (x : S)
    (l k n : Fin 4) (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) (p : P) :
    SqCost β (cycleCost β R) (normal β (frame v) j p (cycleDiff v j x l k n)) := by
  let F := cycleDiff v j x l k n
  have hf := signed_estimate he hm hb j v x l k n hx h
  have hh := scaled_sq hb (hf.1.mul (field_cont (frame_cont v) j p)) (hf.pair hb v j p)
  change SqCost β (cycleCost β R) (fun U ↦ β * (F U * field (frame v) j p U)) at hh
  simp_rw [mul_comm (F _)] at hh
  exact hh

/-- A function times a scaled current against a test. -/
theorem dot_pair (A : Ω → ℝ) (B : P → Ω → G₂) (j : Fin 3) (p : P) (Z : Ω → ℝ) :
    dot β (fun U ↦ A U * (β * field B j p U)) Z = dot β A (normal β B j p Z) := by
  unfold dot normal
  congr 1
  funext U
  ring

/-- A multiple of a scaled current against a test. -/
theorem dot_scaled (κ : ℝ) (B : P → Ω → G₂) (j : Fin 3) (p : P) (Z : Ω → ℝ) :
    dot β (fun U ↦ κ * (β * field B j p U)) Z = κ * mean β (normal β B j p Z) := by
  unfold dot mean normal
  rw [← integral_const_mul]
  congr 1
  funext U
  ring

/-! ## Section 4. The identity of three currents at a link, in the adapted frame -/

/-- **The identity of three signed currents of one colour** at a link, in the frame adapted to
the link. -/
theorem triple_identity (hm : 2 ≤ M) (β : ℝ) (v : S) (j : Fin 3) (a b c : P)
    {y : P} (hy : Bypass e y) :
    dot β (pair β (adapted v e y) j a b)
        (normal β (adapted v e y) j c (row e (adapted v e y) j)) =
      incidence e a * dot β (face a) (pair β (adapted v e y) j b c) +
        incidence e b * dot β (face b) (pair β (adapted v e y) j a c) +
          incidence e c * dot β (face c) (pair β (adapted v e y) j a b) := by
  let B := adapted v e y
  let g := fixedSite v e y
  let C := fixedFrames v e y
  let f (U : Ω) := pair β B j a b U * field B j c U
  let df (U : Ω) := incidence e a * (face a U * pair β B j b c U) +
    incidence e b * (face b U * pair β B j a c U) +
      incidence e c * (face c U * pair β B j a b U)
  have hg : Continuous g := fixedSite_cont _ _ _
  have hge : Fixed e g := site_fixed hm v hy
  have hce : ∀ t, t ∉ linkStaplePlaquettes N e → Fixed e (C t) :=
    fun t _ ↦ frames_fixed hm v hy t
  have hB : ∀ t, Continuous (B t) := adapted_cont v e y
  have hp (s t : P) : Continuous (pair β B j s t) :=
    normal_cont β hB j s (field_cont hB j t)
  have hf : Continuous f := (hp a b).mul (field_cont hB j c)
  have hs (s t u : P) : Continuous (fun U ↦ face s U * pair β B j t u U) :=
    (face_cont s).mul (hp t u)
  have i₁ : Integrable (fun U ↦ incidence e a * (face a U * pair β B j b c U)) (law M β) :=
    (integrable β (hs a b c)).const_mul _
  have i₂ : Integrable (fun U ↦ incidence e b * (face b U * pair β B j a c U)) (law M β) :=
    (integrable β (hs b a c)).const_mul _
  have i₃ : Integrable (fun U ↦ incidence e c * (face c U * pair β B j a b U)) (law M β) :=
    (integrable β (hs c a b)).const_mul _
  have i₁₂ : Integrable (fun U ↦ incidence e a * (face a U * pair β B j b c U) +
      incidence e b * (face b U * pair β B j a c U)) (law M β) := i₁.add i₂
  have hd : Continuous df :=
    ((continuous_const.mul (hs a b c)).add (continuous_const.mul (hs b a c))).add
      (continuous_const.mul (hs c a b))
  have hh (U t) : HasDerivAt (fun τ ↦ f (move e g j τ U)) (df (move e g j t U)) t := by
    refine ((((field_deriv hm hge hce j a U t).mul (field_deriv hm hge hce j b U t)).const_mul
      β).mul (field_deriv hm hge hce j c U t)).congr_deriv ?_
    unfold df pair B adapted g C
    simp only [Pi.mul_apply]
    ring
  have hE : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have h := moving_ward hm β 0 hE 1 hg hge j hf hd hh
  have hu : Continuous (fun U ↦ β * f U * force e g j U) :=
    (continuous_const.mul hf).mul (force_cont e hg j)
  have hv : Continuous (fun U ↦ df U - β * f U * force e g j U) := hd.sub hu
  have ha := ((ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M M 0 1).2 _ hv).trans h
  change mean β (fun U ↦ df U - β * f U * force e g j U) = 0 at ha
  rw [mean_sub hd hu] at ha
  have heq (U : Ω) : β * f U * force e g j U =
      pair β B j a b U * normal β B j c (row e B j) U := by
    rw [force_divergence hm e g C]
    change β * (pair β B j a b U * field B j c U) * row e B j U =
      pair β B j a b U * (β * (field B j c U * row e B j U))
    ring
  simp_rw [heq] at ha
  refine (sub_eq_zero.mp ha).symm.trans ?_
  unfold mean df
  rw [integral_add i₁₂ i₃,integral_add i₁ i₂,integral_const_mul,integral_const_mul,
    integral_const_mul]
  rfl

/-- **The identity of a pair of one colour and a current of another** at a link, in the frame
adapted to the link. -/
theorem cross_identity (hm : 2 ≤ M) (β : ℝ) (v : S) (i j : Fin 3) (a b c : P)
    {y : P} (hy : Bypass e y) :
    dot β (pair β (adapted v e y) i a b)
        (normal β (adapted v e y) j c (row e (adapted v e y) j)) =
      dot β (fun U ↦ β * (cross e (fixedSite v e y) i j a U * field (adapted v e y) i b U))
          (field (adapted v e y) j c) +
        dot β (fun U ↦ β * (cross e (fixedSite v e y) i j b U * field (adapted v e y) i a U))
          (field (adapted v e y) j c) +
          incidence e c * dot β (face c) (pair β (adapted v e y) i a b) := by
  let B := adapted v e y
  let g := fixedSite v e y
  let C := fixedFrames v e y
  let f (U : Ω) := pair β B i a b U * field B j c U
  let X₁ (U : Ω) := β * (cross e g i j a U * field B i b U)
  let X₂ (U : Ω) := β * (cross e g i j b U * field B i a U)
  let df (U : Ω) := X₁ U * field B j c U + X₂ U * field B j c U +
    incidence e c * (face c U * pair β B i a b U)
  have hg : Continuous g := fixedSite_cont _ _ _
  have hge : Fixed e g := site_fixed hm v hy
  have hce : ∀ t, t ∉ linkStaplePlaquettes N e → Fixed e (C t) :=
    fun t _ ↦ frames_fixed hm v hy t
  have hB : ∀ t, Continuous (B t) := adapted_cont v e y
  have hp : Continuous (pair β B i a b) := normal_cont β hB i a (field_cont hB i b)
  have hf : Continuous f := hp.mul (field_cont hB j c)
  have h₁ : Continuous X₁ :=
    continuous_const.mul ((cross_cont e hg i j a).mul (field_cont hB i b))
  have h₂ : Continuous X₂ :=
    continuous_const.mul ((cross_cont e hg i j b).mul (field_cont hB i a))
  have hs : Continuous (fun U ↦ face c U * pair β B i a b U) := (face_cont c).mul hp
  have i₁ : Integrable (fun U ↦ X₁ U * field B j c U) (law M β) :=
    integrable β (h₁.mul (field_cont hB j c))
  have i₂ : Integrable (fun U ↦ X₂ U * field B j c U) (law M β) :=
    integrable β (h₂.mul (field_cont hB j c))
  have i₃ : Integrable (fun U ↦ incidence e c * (face c U * pair β B i a b U)) (law M β) :=
    (integrable β hs).const_mul _
  have i₁₂ : Integrable (fun U ↦ X₁ U * field B j c U + X₂ U * field B j c U) (law M β) :=
    i₁.add i₂
  have hd : Continuous df :=
    ((h₁.mul (field_cont hB j c)).add (h₂.mul (field_cont hB j c))).add
      (continuous_const.mul hs)
  have hh (U t) : HasDerivAt (fun τ ↦ f (move e g j τ U)) (df (move e g j t U)) t := by
    refine ((((field_cross_deriv hm hge hce i j a U t).mul
      (field_cross_deriv hm hge hce i j b U t)).const_mul β).mul
        (field_deriv hm hge hce j c U t)).congr_deriv ?_
    unfold df X₁ X₂ pair B adapted g C
    simp only [Pi.mul_apply]
    ring
  have hE : ballLinkPred M M 0 e := torusInfDist_le_side _ _
  have h := moving_ward hm β 0 hE 1 hg hge j hf hd hh
  have hu : Continuous (fun U ↦ β * f U * force e g j U) :=
    (continuous_const.mul hf).mul (force_cont e hg j)
  have hv : Continuous (fun U ↦ df U - β * f U * force e g j U) := hd.sub hu
  have ha := ((ballCondExpect_eq_integral_gibbs G₂ (continuous_charPlaq G₂ su2FundRep)
    β M M 0 1).2 _ hv).trans h
  change mean β (fun U ↦ df U - β * f U * force e g j U) = 0 at ha
  rw [mean_sub hd hu] at ha
  have heq (U : Ω) : β * f U * force e g j U =
      pair β B i a b U * normal β B j c (row e B j) U := by
    rw [force_divergence hm e g C]
    change β * (pair β B i a b U * field B j c U) * row e B j U =
      pair β B i a b U * (β * (field B j c U * row e B j U))
    ring
  simp_rw [heq] at ha
  refine (sub_eq_zero.mp ha).symm.trans ?_
  unfold mean df
  rw [integral_add i₁₂ i₃,integral_add i₁ i₂,integral_const_mul]
  rfl

/-! ## Section 5. From the adapted frame to the frame of the chart -/

/-- The price of the change of the frame in the row test. -/
def framePrice (β : ℝ) (R : ℕ) :=
  2 * (changePrice R / β * (36 * productPrice) + productPrice * (fluxBound R / β))

/-- The row test of a pair in the frame of the chart and in the frame adapted to the link. -/
theorem frame_shift (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e) (y : P)
    (i j : Fin 3) {a b c : P} (ha : inBox4D R (a.1 + v)) (hb' : inBox4D R (b.1 + v))
    (hc : inBox4D R (c.1 + v)) :
    (dot β (pair β (frame v) i a b) (normal β (frame v) j c (row e (frame v) j)) -
      dot β (pair β (adapted v e y) i a b)
        (normal β (adapted v e y) j c (row e (adapted v e y) j))) ^ 2 ≤ framePrice β R := by
  let A := pair β (frame v) i a b
  let A' := pair β (adapted v e y) i a b
  let X (U : Ω) := β * flux e (frame v) j c U
  let X' (U : Ω) := β * flux e (adapted v e y) j c U
  have hA : SqCost β productPrice A := pair_cost he hm hb (frame_cont v) i a b
  have hA' : SqCost β productPrice A' := pair_cost he hm hb (adapted_cont v e y) i a b
  have hX : SqCost β (36 * productPrice) X := flux_cost he hm hb (frame_cont v) j c e
  have hX' : SqCost β (36 * productPrice) X' :=
    flux_cost he hm hb (adapted_cont v e y) j c e
  have hchg : SqCost β (changePrice R / β) (fun U ↦ A U - A' U) := by
    have h0 := scaled_sq hb (changePair_cont (frame_cont v) (adapted_cont v e y) i a b)
      (changePair_bound he hm hb (frame_cont v) (adapted_cont v e y) i
        (frame_close hin y a ha) (frame_close hin y b hb'))
    have e' : (fun U ↦ A U - A' U) =
        fun U ↦ β * changePair (frame v) (adapted v e y) i a b U := by
      funext U
      unfold A A' pair changePair
      ring
    rw [e']
    exact h0
  have hflux : SqCost β (fluxBound R / β) (fun U ↦ X U - X' U) := by
    have h0 := scaled_sq hb ((flux_cont e (frame_cont v) j c).sub
      (flux_cont e (adapted_cont v e y) j c)) (flux_error he hm hb hin y j hc)
    have e' : (fun U ↦ X U - X' U) =
        fun U ↦ β * (flux e (frame v) j c U - flux e (adapted v e y) j c U) := by
      funext U
      unfold X X'
      ring
    rw [e']
    exact h0
  have h₁ := dot_bound hchg hX
  have h₂ := dot_bound hA' hflux
  rw [dot_sub_left hA.1 hA'.1 hX.1] at h₁
  rw [dot_sub_right hA'.1 hX.1 hX'.1] at h₂
  change (dot β A X - dot β A' X') ^ 2 ≤ _
  unfold framePrice
  linarith only [h₁,h₂,sq_nonneg ((dot β A X - dot β A' X) - (dot β A' X - dot β A' X'))]

/-- The price of one face of the row test. -/
def localPrice (β : ℝ) (R : ℕ) :=
  3 * (4 * (changePrice R / β) + secondPrice * productPrice / β ^ 2 +
    productPrice * divCost β R)

/-- One face of the row test: the plaquette `p` at the link against the pair of the two other
faces, less the product of the two means. -/
theorem leg_bound (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e) (y : P)
    (i j : Fin 3) {p q t : P} (hp : inBox4D R (p.1 + v)) (hq : inBox4D R (q.1 + v))
    (ht : inBox4D R (t.1 + v)) :
    (incidence e p * dot β (face p) (pair β (adapted v e y) i q t) -
      corr β (frame v) i q t * mean β (normal β (frame v) j p (row e (frame v) j))) ^ 2 ≤
        localPrice β R := by
  have hpair : SqCost β productPrice (pair β (adapted v e y) i q t) :=
    pair_cost he hm hb (adapted_cont v e y) i q t
  have hF : dot β (face p) (pair β (adapted v e y) i q t) =
      2 * corr β (adapted v e y) i q t - dot β (defect p) (pair β (adapted v e y) i q t) :=
    face_dot p hpair.1
  have hx : (incidence e p * (corr β (frame v) i q t - corr β (adapted v e y) i q t)) ^ 2 ≤
      changePrice R / β := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (incidence_bound e p)).trans
      (corr_change he hm hb hin y i hq ht)
  have hw : (incidence e p * dot β (defect p) (pair β (adapted v e y) i q t)) ^ 2 ≤
      secondPrice * productPrice / β ^ 2 := by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (incidence_bound e p)).trans
      (defect_dot he hm hb p hpair)
  have hc2 := corr_sq he hm hb (frame_cont v) i q t
  have hz : (corr β (frame v) i q t *
      (mean β (normal β (frame v) j p (row e (frame v) j)) - 2 * incidence e p)) ^ 2 ≤
        productPrice * divCost β R := by
    rw [mul_pow]
    exact mul_le_mul hc2 (plain_row he hm hb hin j hp) (sq_nonneg _)
      ((sq_nonneg _).trans hc2)
  have h2x : (2 * (incidence e p *
      (corr β (frame v) i q t - corr β (adapted v e y) i q t))) ^ 2 ≤
        4 * (changePrice R / β) := by
    nlinarith [hx]
  have h3 := three_add h2x hw hz
  have e' : incidence e p * dot β (face p) (pair β (adapted v e y) i q t) -
      corr β (frame v) i q t * mean β (normal β (frame v) j p (row e (frame v) j)) =
      -(2 * (incidence e p * (corr β (frame v) i q t - corr β (adapted v e y) i q t)) +
        incidence e p * dot β (defect p) (pair β (adapted v e y) i q t) +
        corr β (frame v) i q t *
          (mean β (normal β (frame v) j p (row e (frame v) j)) - 2 * incidence e p)) := by
    rw [hF]
    ring
  rw [e',neg_sq]
  unfold localPrice
  exact h3

/-! ## Section 6. The connected part of three currents of one colour -/

/-- The connected part of three signed currents of one colour against a test. -/
def triple (β : ℝ) (v : S) (j : Fin 3) (a b c : P) (Z : Ω → ℝ) :=
  dot β (pair β (frame v) j a b) (normal β (frame v) j c Z) -
    corr β (frame v) j a b * mean β (normal β (frame v) j c Z) -
    corr β (frame v) j b c * mean β (normal β (frame v) j a Z) -
    corr β (frame v) j a c * mean β (normal β (frame v) j b Z)

/-- The price of the row test of three currents. -/
def tripleRowPrice (β : ℝ) (R : ℕ) :=
  4 * (framePrice β R + localPrice β R + localPrice β R + localPrice β R)

/-- The row test of three currents of one colour. -/
theorem triple_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e)
    (j : Fin 3) {a b c : P} (ha : inBox4D R (a.1 + v)) (hb' : inBox4D R (b.1 + v))
    (hc : inBox4D R (c.1 + v)) :
    triple β v j a b c (row e (frame v) j) ^ 2 ≤ tripleRowPrice β R := by
  obtain ⟨y,hy⟩ := bypass_exists e
  have h₀ := frame_shift he hm hb hin y j j ha hb' hc
  have hSD := triple_identity (by omega : 2 ≤ M) β v j a b c hy
  have la := leg_bound he hm hb hin y j j ha hb' hc
  have lb := leg_bound he hm hb hin y j j hb' ha hc
  have lc := leg_bound he hm hb hin y j j hc ha hb'
  have h4 := four_add h₀ la lb lc
  have e' : triple β v j a b c (row e (frame v) j) =
      (dot β (pair β (frame v) j a b) (normal β (frame v) j c (row e (frame v) j)) -
        dot β (pair β (adapted v e y) j a b)
          (normal β (adapted v e y) j c (row e (adapted v e y) j))) +
      (incidence e a * dot β (face a) (pair β (adapted v e y) j b c) -
        corr β (frame v) j b c * mean β (normal β (frame v) j a (row e (frame v) j))) +
      (incidence e b * dot β (face b) (pair β (adapted v e y) j a c) -
        corr β (frame v) j a c * mean β (normal β (frame v) j b (row e (frame v) j))) +
      (incidence e c * dot β (face c) (pair β (adapted v e y) j a b) -
        corr β (frame v) j a b * mean β (normal β (frame v) j c (row e (frame v) j))) := by
    unfold triple
    linear_combination hSD
  rw [e']
  unfold tripleRowPrice
  exact h4

/-- The cycle test of three currents of one colour. -/
theorem triple_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (j : Fin 3)
    (a b c : P) (x : S) (l k n : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    triple β v j a b c (cycleDiff v j x l k n) ^ 2 ≤ 16 * (productPrice * cycleCost β R) := by
  have ht (p : P) := cycle_normal he hm hb v j x l k n hx h p
  have hc (p q : P) := corr_sq he hm hb (frame_cont v) j p q
  have h₀ : dot β (pair β (frame v) j a b)
      (normal β (frame v) j c (cycleDiff v j x l k n)) ^ 2 ≤ productPrice * cycleCost β R :=
    dot_bound (pair_cost he hm hb (frame_cont v) j a b) (ht c)
  have h₁ (p q t : P) : (corr β (frame v) j p q *
      mean β (normal β (frame v) j t (cycleDiff v j x l k n))) ^ 2 ≤
        productPrice * cycleCost β R := by
    rw [mul_pow]
    exact mul_le_mul (hc p q) (cost_mean (ht t)) (sq_nonneg _) ((sq_nonneg _).trans (hc p q))
  have h4 := four_sub h₀ (h₁ a b c) (h₁ b c a) (h₁ a c b)
  unfold triple
  linarith only [h4]

/-- The function whose integral against a test is the connected part of three currents. -/
def tripleSource (β : ℝ) (v : S) (j : Fin 3) (a b c : P) : C(Ω, ℝ) :=
  ⟨fun U ↦ pair β (frame v) j a b U * (β * field (frame v) j c U) -
      corr β (frame v) j a b * (β * field (frame v) j c U) -
      corr β (frame v) j b c * (β * field (frame v) j a U) -
      corr β (frame v) j a c * (β * field (frame v) j b U), by
    have h (p : P) : Continuous (fun U : Ω ↦ β * field (frame v) j p U) :=
      continuous_const.mul (field_cont (frame_cont v) j p)
    have hp : Continuous (pair β (frame v) j a b) :=
      normal_cont β (frame_cont v) j a (field_cont (frame_cont v) j b)
    exact (((hp.mul (h c)).sub (continuous_const.mul (h c))).sub
      (continuous_const.mul (h a))).sub (continuous_const.mul (h b))⟩

/-- The connected part of three currents as a linear form of the test. -/
def tripleForm (β : ℝ) (v : S) (j : Fin 3) (a b c : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D.dotForm β
    (tripleSource β v j a b c)

theorem tripleForm_apply (β : ℝ) (v : S) (j : Fin 3) (a b c : P) (Z : C(Ω, ℝ)) :
    tripleForm β v j a b c Z = triple β v j a b c Z := by
  have hf (p : P) : Continuous (fun U : Ω ↦ β * field (frame v) j p U) :=
    continuous_const.mul (field_cont (frame_cont v) j p)
  have hp : Continuous (pair β (frame v) j a b) :=
    normal_cont β (frame_cont v) j a (field_cont (frame_cont v) j b)
  have hk (κ : ℝ) (p : P) : Continuous (fun U : Ω ↦ κ * (β * field (frame v) j p U)) :=
    continuous_const.mul (hf p)
  have h₀ : Continuous (fun U ↦ pair β (frame v) j a b U * (β * field (frame v) j c U)) :=
    hp.mul (hf c)
  have h₁ : Continuous (fun U ↦ pair β (frame v) j a b U * (β * field (frame v) j c U) -
      corr β (frame v) j a b * (β * field (frame v) j c U)) := h₀.sub (hk _ c)
  have h₂ : Continuous (fun U ↦ pair β (frame v) j a b U * (β * field (frame v) j c U) -
      corr β (frame v) j a b * (β * field (frame v) j c U) -
      corr β (frame v) j b c * (β * field (frame v) j a U)) := h₁.sub (hk _ a)
  have key : dot β (fun U ↦ pair β (frame v) j a b U * (β * field (frame v) j c U) -
      corr β (frame v) j a b * (β * field (frame v) j c U) -
      corr β (frame v) j b c * (β * field (frame v) j a U) -
      corr β (frame v) j a c * (β * field (frame v) j b U)) Z = triple β v j a b c Z := by
    unfold triple
    rw [dot_sub_left h₂ (hk _ b) Z.continuous,dot_sub_left h₁ (hk _ a) Z.continuous,
      dot_sub_left h₀ (hk _ c) Z.continuous,dot_scaled,dot_scaled,dot_scaled,dot_pair]
  exact key

theorem tripleForm_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e)
    (j : Fin 3) {a b c : P} (ha : inBox4D R (a.1 + v)) (hb' : inBox4D R (b.1 + v))
    (hc : inBox4D R (c.1 + v)) :
    tripleForm β v j a b c (rowC v j e) ^ 2 ≤ tripleRowPrice β R := by
  rw [tripleForm_apply]
  exact triple_row he hm hb hin j ha hb' hc

theorem tripleForm_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (j : Fin 3)
    (a b c : P) (x : S) (l k n : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ i, ((x + v) i).val + 1 < M) :
    tripleForm β v j a b c (bianchiC v j x l k n) ^ 2 ≤
      16 * (productPrice * cycleCost β R) := by
  rw [tripleForm_apply]
  exact triple_cycle he hm hb v j a b c x l k n hx h

/-! ## Section 7. The pair of one colour against a current of another -/

/-- A pair of the colour `i` against a current of the colour `j` and a test, less the product
of the two means. -/
def crossed (β : ℝ) (v : S) (i j : Fin 3) (a b c : P) (Z : Ω → ℝ) :=
  dot β (pair β (frame v) i a b) (normal β (frame v) j c Z) -
    corr β (frame v) i a b * mean β (normal β (frame v) j c Z)

/-- The price of the row test of two colours. -/
def crossRowPrice (β : ℝ) (R : ℕ) :=
  4 * (framePrice β R + productPrice * (2 * (secondPrice + 1) / β) +
    productPrice * (2 * (secondPrice + 1) / β) + localPrice β R)

/-- The row test of a pair of one colour against a current of another. -/
theorem crossed_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e)
    {i j : Fin 3} (hij : i ≠ j) {a b c : P} (ha : inBox4D R (a.1 + v))
    (hb' : inBox4D R (b.1 + v)) (hc : inBox4D R (c.1 + v)) :
    crossed β v i j a b c (row e (frame v) j) ^ 2 ≤ crossRowPrice β R := by
  obtain ⟨y,hy⟩ := bypass_exists e
  have hM : 2 ≤ M := by omega
  have h₀ := frame_shift he hm hb hin y i j ha hb' hc
  have hSD := cross_identity hM β v i j a b c hy
  have lc := leg_bound he hm hb hin y i j hc ha hb'
  have hg := fixedSite_cont v e y
  have hge := site_fixed hM v hy
  have hB := adapted_cont v e y
  have hfc := field_cost he hm hb hB j c
  have q₁ := dot_bound (cross_cost he hm hb hg hge hB hij a b) hfc
  have q₂ := dot_bound (cross_cost he hm hb hg hge hB hij b a) hfc
  have h4 := four_add h₀ q₁ q₂ lc
  have e' : crossed β v i j a b c (row e (frame v) j) =
      (dot β (pair β (frame v) i a b) (normal β (frame v) j c (row e (frame v) j)) -
        dot β (pair β (adapted v e y) i a b)
          (normal β (adapted v e y) j c (row e (adapted v e y) j))) +
      dot β (fun U ↦ β * (cross e (fixedSite v e y) i j a U * field (adapted v e y) i b U))
        (field (adapted v e y) j c) +
      dot β (fun U ↦ β * (cross e (fixedSite v e y) i j b U * field (adapted v e y) i a U))
        (field (adapted v e y) j c) +
      (incidence e c * dot β (face c) (pair β (adapted v e y) i a b) -
        corr β (frame v) i a b * mean β (normal β (frame v) j c (row e (frame v) j))) := by
    unfold crossed
    linear_combination hSD
  rw [e']
  unfold crossRowPrice
  exact h4

/-- The cycle test of a pair of one colour against a current of another. -/
theorem crossed_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (i j : Fin 3)
    (a b c : P) (x : S) (l k n : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ t, ((x + v) t).val + 1 < M) :
    crossed β v i j a b c (cycleDiff v j x l k n) ^ 2 ≤
      4 * (productPrice * cycleCost β R) := by
  have ht := cycle_normal he hm hb v j x l k n hx h c
  have hc := corr_sq he hm hb (frame_cont v) i a b
  have h₀ : dot β (pair β (frame v) i a b)
      (normal β (frame v) j c (cycleDiff v j x l k n)) ^ 2 ≤ productPrice * cycleCost β R :=
    dot_bound (pair_cost he hm hb (frame_cont v) i a b) ht
  have h₁ : (corr β (frame v) i a b *
      mean β (normal β (frame v) j c (cycleDiff v j x l k n))) ^ 2 ≤
        productPrice * cycleCost β R := by
    rw [mul_pow]
    exact mul_le_mul hc (cost_mean ht) (sq_nonneg _) ((sq_nonneg _).trans hc)
  have h2 := two_sub h₀ h₁
  unfold crossed
  linarith only [h2]

/-- The function whose integral against a test is the pair of one colour against a current of
another, less the product of the means. -/
def crossSource (β : ℝ) (v : S) (i j : Fin 3) (a b c : P) : C(Ω, ℝ) :=
  ⟨fun U ↦ pair β (frame v) i a b U * (β * field (frame v) j c U) -
      corr β (frame v) i a b * (β * field (frame v) j c U), by
    have h : Continuous (fun U : Ω ↦ β * field (frame v) j c U) :=
      continuous_const.mul (field_cont (frame_cont v) j c)
    have hp : Continuous (pair β (frame v) i a b) :=
      normal_cont β (frame_cont v) i a (field_cont (frame_cont v) i b)
    exact (hp.mul h).sub (continuous_const.mul h)⟩

/-- The pair of one colour against a current of another as a linear form of the test. -/
def crossForm (β : ℝ) (v : S) (i j : Fin 3) (a b c : P) : C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  CancellationOfTheContactInASignedWilsonPairWithAnEnergyInsertion4D.dotForm β
    (crossSource β v i j a b c)

theorem crossForm_apply (β : ℝ) (v : S) (i j : Fin 3) (a b c : P) (Z : C(Ω, ℝ)) :
    crossForm β v i j a b c Z = crossed β v i j a b c Z := by
  have hf : Continuous (fun U : Ω ↦ β * field (frame v) j c U) :=
    continuous_const.mul (field_cont (frame_cont v) j c)
  have hp : Continuous (pair β (frame v) i a b) :=
    normal_cont β (frame_cont v) i a (field_cont (frame_cont v) i b)
  have hk : Continuous (fun U : Ω ↦ corr β (frame v) i a b * (β * field (frame v) j c U)) :=
    continuous_const.mul hf
  have h₀ : Continuous (fun U ↦ pair β (frame v) i a b U * (β * field (frame v) j c U)) :=
    hp.mul hf
  have key : dot β (fun U ↦ pair β (frame v) i a b U * (β * field (frame v) j c U) -
      corr β (frame v) i a b * (β * field (frame v) j c U)) Z = crossed β v i j a b c Z := by
    unfold crossed
    rw [dot_sub_left h₀ hk Z.continuous,dot_scaled,dot_pair]
  exact key

theorem crossForm_row (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hin : inside v R e)
    {i j : Fin 3} (hij : i ≠ j) {a b c : P} (ha : inBox4D R (a.1 + v))
    (hb' : inBox4D R (b.1 + v)) (hc : inBox4D R (c.1 + v)) :
    crossForm β v i j a b c (rowC v j e) ^ 2 ≤ crossRowPrice β R := by
  rw [crossForm_apply]
  exact crossed_row he hm hb hin hij ha hb' hc

theorem crossForm_cycle (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (v : S) (i j : Fin 3)
    (a b c : P) (x : S) (l k n : Fin 4)
    (hx : inBox4D R (x + v)) (h : ∀ t, ((x + v) t).val + 1 < M) :
    crossForm β v i j a b c (bianchiC v j x l k n) ^ 2 ≤
      4 * (productPrice * cycleCost β R) := by
  rw [crossForm_apply]
  exact crossed_cycle he hm hb v i j a b c x l k n hx h

/-! ## Section 8. The value at a moved cube face -/

variable {K d : ℕ}

/-- The constant of the test of three currents at the outer shell. -/
def tripleTail := 16 * productPrice * mixConstant

/-- The connected part of three currents against a distant average. -/
theorem tripleForm_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (j : Fin 3) (a b c : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    tripleForm β v j a b c Y ^ 2 ≤ tripleTail / K := by
  have hx (t : P) := mixCost he hm hb v j t Y hK hy
  have hc (p q : P) := corr_sq he hm hb (frame_cont v) j p q
  have h₀ : dot β (pair β (frame v) j a b) (normal β (frame v) j c Y) ^ 2 ≤
      productPrice * (mixConstant / (K : ℝ)) :=
    dot_bound (pair_cost he hm hb (frame_cont v) j a b) (hx c)
  have h₁ (p q t : P) : (corr β (frame v) j p q * mean β (normal β (frame v) j t Y)) ^ 2 ≤
      productPrice * (mixConstant / (K : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul (hc p q) (cost_mean (hx t)) (sq_nonneg _) ((sq_nonneg _).trans (hc p q))
  have h4 := four_sub h₀ (h₁ a b c) (h₁ b c a) (h₁ a c b)
  rw [tripleForm_apply]
  unfold triple tripleTail
  rw [mul_div_assoc]
  linarith only [h4]

/-- The constant of the test of two colours at the outer shell. -/
def crossTail := 4 * productPrice * mixConstant

/-- The pair of one colour and a current of another against a distant average. -/
theorem crossForm_tail (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β)
    (v : S) (i j : Fin 3) (a b c : P) (Y : C(Ω, ℝ)) (hK : 1 ≤ K)
    (hy : TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.fourth β Y ≤
      lineConstant / (K : ℝ) ^ 2) :
    crossForm β v i j a b c Y ^ 2 ≤ crossTail / K := by
  have hx := mixCost he hm hb v j c Y hK hy
  have hc := corr_sq he hm hb (frame_cont v) i a b
  have h₀ : dot β (pair β (frame v) i a b) (normal β (frame v) j c Y) ^ 2 ≤
      productPrice * (mixConstant / (K : ℝ)) :=
    dot_bound (pair_cost he hm hb (frame_cont v) i a b) hx
  have h₁ : (corr β (frame v) i a b * mean β (normal β (frame v) j c Y)) ^ 2 ≤
      productPrice * (mixConstant / (K : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul hc (cost_mean hx) (sq_nonneg _) ((sq_nonneg _).trans hc)
  have h2 := two_sub h₀ h₁
  rw [crossForm_apply]
  unfold crossed crossTail
  rw [mul_div_assoc]
  linarith only [h2]

/-- The price of the lattice Laplacian of the values of three currents. -/
def tripleLapPrice (β : ℝ) (R : ℕ) :=
  32 * tripleRowPrice β R + 128 * (16 * (productPrice * cycleCost β R))

/-- The price of the Wick estimate for four currents of one colour. -/
def tripleContactPrice (β : ℝ) (r K : ℕ) :=
  2 * (tripleTail / (K : ℝ) + smoothingCost K (tripleLapPrice β (width r)))

/-- The connected part of three currents of one colour at a moved cube face. -/
theorem triple_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (u : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) {a b c : P}
    (ha : inBox4D (width r) (a.1 + chart r z)) (hb' : inBox4D (width r) (b.1 + chart r z))
    (hc : inBox4D (width r) (c.1 + chart r z)) :
    tripleForm β (chart r z) j a b c (readFace z (chart r z) j u x) ^ 2 ≤
      tripleContactPrice β r K := by
  let v := chart r z
  let J := tripleForm β v j a b c
  let f := values J v (origin z u) j u.1.2.1.1 u.1.2.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) : lapZ4 f (x + y) ^ 2 ≤ tripleLapPrice β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact zero_source (by omega) J v (origin z u) j _ _ (x + y)
      (local_stencil hM z u (by omega))
      (fun _ hin ↦ tripleForm_row he hm hb hin j ha hb' hc)
      (fun y i hy h ↦ tripleForm_cycle he hm hb v j a b c y i _ _ hy h)
  have hs := scalar_smear hK f x h
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j u hx
  have hl : J (displaced r K z j u x) ^ 2 ≤ tripleTail / K :=
    tripleForm_tail he hm hb v j a b c _ hK hy
  have e : J (displaced r K z j u x) = smear K (fun y ↦ f (x + y)) := by
    simp only [displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,smear,f,values,v]
  rw [e] at hl
  rw [readFace_eq]
  change f x ^ 2 ≤ _
  unfold tripleContactPrice
  linarith only [hl,hs,sq_nonneg (f x - 2 * smear K (fun y ↦ f (x + y)))]

/-- The price of the lattice Laplacian of the values of two colours. -/
def crossLapPrice (β : ℝ) (R : ℕ) :=
  32 * crossRowPrice β R + 128 * (4 * (productPrice * cycleCost β R))

/-- The price of the Wick estimate for four currents of two colours. -/
def crossContactPrice (β : ℝ) (r K : ℕ) :=
  2 * (crossTail / (K : ℝ) + smoothingCost K (crossLapPrice β (width r)))

/-- The pair of one colour against a current of another at a moved cube face. -/
theorem cross_contact (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {i j : Fin 3} (hij : i ≠ j) (u : CubeFace4D) {x : SiteZ4}
    (hx : x ∈ boxZ4 (2 * d)) {a b c : P}
    (ha : inBox4D (width r) (a.1 + chart r z)) (hb' : inBox4D (width r) (b.1 + chart r z))
    (hc : inBox4D (width r) (c.1 + chart r z)) :
    crossForm β (chart r z) i j a b c (readFace z (chart r z) j u x) ^ 2 ≤
      crossContactPrice β r K := by
  let v := chart r z
  let J := crossForm β v i j a b c
  let f := values J v (origin z u) j u.1.2.1.1 u.1.2.1.2
  have h (y) (hy : y ∈ boxZ4 (2 * K)) : lapZ4 f (x + y) ^ 2 ≤ crossLapPrice β (width r) := by
    have nx := (mem_boxZ4_iff _ _).mp hx
    have ny := (mem_boxZ4_iff _ _).mp hy
    have ns := norm_add x y
    exact zero_source (by omega) J v (origin z u) j _ _ (x + y)
      (local_stencil hM z u (by omega))
      (fun _ hin ↦ crossForm_row he hm hb hin hij ha hb' hc)
      (fun y i' hy h ↦ crossForm_cycle he hm hb v i j a b c y i' _ _ hy h)
  have hs := scalar_smear hK f x h
  have hy := displaced_fourth he hm hb hM hK hr.le ht z j u hx
  have hl : J (displaced r K z j u x) ^ 2 ≤ crossTail / K :=
    crossForm_tail he hm hb v i j a b c _ hK hy
  have e : J (displaced r K z j u x) = smear K (fun y ↦ f (x + y)) := by
    simp only [displaced,map_sum,map_smul,smul_eq_mul,readFace_eq,smear,f,values,v]
  rw [e] at hl
  rw [readFace_eq]
  change f x ^ 2 ≤ _
  unfold crossContactPrice
  linarith only [hl,hs,sq_nonneg (f x - 2 * smear K (fun y ↦ f (x + y)))]

/-! ## Section 9. The Wick estimate for four signed currents -/

/-- **The Wick estimate for four signed currents of one colour** in the axial chart of a site:
three faces of the chart box and a moved cube face. -/
theorem four_current (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) (j : Fin 3) (u : CubeFace4D) {x : SiteZ4} (hx : x ∈ boxZ4 (2 * d)) {a b c : P}
    (ha : inBox4D (width r) (a.1 + chart r z)) (hb' : inBox4D (width r) (b.1 + chart r z))
    (hc : inBox4D (width r) (c.1 + chart r z)) :
    (dot β (pair β (frame (chart r z)) j a b) (pair β (frame (chart r z)) j c (moved z u x)) -
      corr β (frame (chart r z)) j a b * corr β (frame (chart r z)) j c (moved z u x) -
      corr β (frame (chart r z)) j b c * corr β (frame (chart r z)) j a (moved z u x) -
      corr β (frame (chart r z)) j a c * corr β (frame (chart r z)) j b (moved z u x)) ^ 2 ≤
        tripleContactPrice β r K := by
  have h := triple_contact he hm hb hM hK hr ht z j u hx ha hb' hc
  rw [tripleForm_apply] at h
  exact h

/-- **The Wick estimate for four signed currents of two colours** in the axial chart of a site:
a pair of the colour `i` against a pair of the colour `j`. -/
theorem four_current_cross (he : M = 2 * m) (hm : 2 ≤ m) (hb : 0 < β) (hM : width r ≤ M)
    (hK : 1 ≤ K) (hr : 2 * d + 2 * K + 1 < r) (ht : 32 * (lineLength K : ℝ) ^ 3 ≤ β)
    (z : S) {i j : Fin 3} (hij : i ≠ j) (u : CubeFace4D) {x : SiteZ4}
    (hx : x ∈ boxZ4 (2 * d)) {a b c : P}
    (ha : inBox4D (width r) (a.1 + chart r z)) (hb' : inBox4D (width r) (b.1 + chart r z))
    (hc : inBox4D (width r) (c.1 + chart r z)) :
    (dot β (pair β (frame (chart r z)) i a b) (pair β (frame (chart r z)) j c (moved z u x)) -
      corr β (frame (chart r z)) i a b * corr β (frame (chart r z)) j c (moved z u x)) ^ 2 ≤
        crossContactPrice β r K := by
  have h := cross_contact he hm hb hM hK hr ht z hij u hx ha hb' hc
  rw [crossForm_apply] at h
  exact h

end

end Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D
