/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D

/-!
# The fourth cumulant of the link force of SU(2), and its coefficient in the inverse coupling

Namespace `Aperanton.FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Wilson's expectation `ymExpect4D` of SU(2) with its trace on the tori with every side at least
two; the staple sum `stapleSum` of a link (the sum of the characters of its six plaquettes) and
the link force `linkForce` (the derivative of the staple sum along the diagonal rotation of
the link: one component of the lattice divergence of the curvature at the link), both of root
449; the moments of a plaquette (`su2_plaquette_moment_bound_4D`, root 678) and the leading
coefficient of the action (`equipartition`, root 1936).

## What it proves

* `sd_monomial`: THE EQUATION OF ONE LINK FOR A MONOMIAL. For every continuous `H` that does
  not read the link and all `i`, `j`:
  `E[H (j σ^(i+1) f^(j-1) - i σ^(i-1) f^(j+1))] = β E[H σ^i f^(j+1)]`,
  with `σ` the staple sum and `f` the force of the link. It holds at every real `β`.
* `sd_mean`, `sd_force_sq`, `sd_staple_force_sq`, `sd_force_fourth`: its cases
  `β E[H f] = 0`, `E[H σ] = β E[H f²]`, `E[H (σ² - f²)] = β E[H σ f²]`,
  `3 E[H σ f²] = β E[H f⁴]`.
* `force_mean`, `force_sq`, `force_fourth_moment`: `β E[f] = 0`, `β E[f²] = E[σ]`,
  `β² E[f⁴] = 3 (E[σ²] - E[f²])`.
* `force_fourth_cumulant`: THE FOURTH CUMULANT OF THE FORCE, at every real `β` and every link:
  `β³ (E[f⁴] - 3 E[f²]²) = 3 β (E[σ²] - E[σ]²) - 3 E[σ]`.
* `force_fourth_cumulant_bounds`, `abs_force_cumulant_add_le`: ITS COEFFICIENT IN THE INVERSE
  COUPLING. On a torus whose side in the direction of the link is even and at least four, at
  every `β > 0`: `-36 ≤ β³ (E[f⁴] - 3 E[f²]²) ≤ -36 + forceConstant / β`.
* `sum_force_sq`, `mean_force_sq_coefficient`: THE SECOND CUMULANT. The sum over the links of
  `β (β E[f²] - 12)` is minus four times `β` times the mean of the total deficit of the
  action; on the tori with even periods the mean over the links of `β (β E[f²] - 12)` tends
  to `-9/2`, uniformly in the periods.

## The domain of the theorems

SU(2) with its trace. The identities hold on every torus with every side at least two and at
every real coupling. The two-sided bound of the fourth cumulant asks one even side, that of
the direction of the link, at least four, and `β > 0`. The statement on the second cumulant
holds on the tori of `equipartition`. No hypothesis of the measure.

## Its place

THE FIELD IT WORKS TOWARDS: the coefficient of `1 / β` of Wilson's connected four-point
function at a fixed lattice distance, the first term of the growth that the floor
`CubeFieldFourPointFloorHyp` of root 1224 asks along the cold faithful two-loop schedules
(root 1244). With `φ = sqrt β · f` the scaled force, `β · κ₄(φ)` is `β³ (E[f⁴] - 3 E[f²]²)`:
the fourth cumulant of `φ` has no term of order one and its coefficient of `1 / β` is `-36`.
It is the fourth cumulant at one link of the field that Wilson's law solves exactly, one link
given all the others; the fourth cumulant of the cube field at separated sites asks the same
coefficient for a field that the equation of one link does not close.
-/

namespace Aperanton.FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D (su2_plaquette_moment_bound_4D)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D (equipartition)

set_option autoImplicit false
noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Ex" => ymExpect4D SU2Group (charPlaq SU2Group su2FundRep)

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
local notation "Ω" => (Link4D N → SU2Group)

/-! ## The equation of one link for a monomial in the staple sum and the force -/

/-- The character of a plaquette of the link along the diagonal rotation of the link. -/
theorem plaq_deriv (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) (U : Ω) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) (t : ℝ) :
    ∃ dst : ℝ, HasDerivAt
        (fun τ ↦ χ (plaquetteHolonomy4D (linkMul e (su2DiagRot τ) U) p)) dst t ∧
      |dst| ≤ 4 ∧ (t = 0 → dst =
        χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p)) := by
  refine ⟨Real.cos t * χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p) +
    -Real.sin t * χ (plaquetteHolonomy4D U p), ?_, ?_, ?_⟩
  · have hd : HasDerivAt
        (fun τ : ℝ ↦ Real.sin τ *
            χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p) +
          Real.cos τ * χ (plaquetteHolonomy4D U p))
        (Real.cos t * χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p) +
          -Real.sin t * χ (plaquetteHolonomy4D U p)) t :=
      ((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
      (su2_plaq_rotation hN e U hp τ).trans (add_comm _ _))
  · have h := abs_trig_comb_le t
      (χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p))
      (χ (plaquetteHolonomy4D U p))
    have h1 := su2_abs_charPlaq_le_two
      (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p)
    have h2 := su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p)
    linarith
  · intro h0
    rw [h0, Real.cos_zero, Real.sin_zero]
    ring

/-- The equation of one link for a monomial in the staple sum and the force, with a factor that
does not read the link. -/
theorem sd_monomial (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) (β : ℝ)
    {H : Ω → ℝ} (hH : Continuous H) (hfix : ∀ (g : SU2Group) (U : Ω), H (linkMul e g U) = H U)
    (i j : ℕ) :
    Ex β N (fun U ↦ H U * ((j : ℝ) * stapleSum e U ^ (i + 1) * linkForce e U ^ (j - 1) -
        (i : ℝ) * stapleSum e U ^ (i - 1) * linkForce e U ^ (j + 1))) =
      β * Ex β N (fun U ↦ H U * stapleSum e U ^ i * linkForce e U ^ (j + 1)) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hσ := continuous_stapleSum (N := N) e
  have hf := continuous_linkForce (N := N) e
  let F : Ω → ℝ := fun U ↦ H U * stapleSum e U ^ i * linkForce e U ^ j
  let dF : Ω → ℝ := fun U ↦
    H U * ((j : ℝ) * stapleSum e U ^ (i + 1) * linkForce e U ^ (j - 1) -
      (i : ℝ) * stapleSum e U ^ (i - 1) * linkForce e U ^ (j + 1))
  have hFc : Continuous F := (hH.mul (hσ.pow i)).mul (hf.pow j)
  have hdFc : Continuous dF :=
    hH.mul (((continuous_const.mul (hσ.pow _)).mul (hf.pow _)).sub
      ((continuous_const.mul (hσ.pow _)).mul (hf.pow _)))
  let a : Ω → ℝ → ℝ := fun U τ ↦ Real.cos τ * stapleSum e U - Real.sin τ * linkForce e U
  let b : Ω → ℝ → ℝ := fun U τ ↦ Real.sin τ * stapleSum e U + Real.cos τ * linkForce e U
  have hval (U : Ω) (τ : ℝ) :
      F (linkMul e (su2DiagRot τ) U) = H U * a U τ ^ i * b U τ ^ j := by
    simp only [F, a, b, hfix, stapleSum_rot hN, linkForce_rot hN]
  let D : ℝ × Ω → ℝ := fun q ↦
    H q.2 * ((i : ℝ) * a q.2 q.1 ^ (i - 1) * (-b q.2 q.1) * b q.2 q.1 ^ j +
      a q.2 q.1 ^ i * ((j : ℝ) * b q.2 q.1 ^ (j - 1) * a q.2 q.1))
  have hDc : Continuous D := by
    have ha : Continuous (fun q : ℝ × Ω ↦ a q.2 q.1) :=
      ((Real.continuous_cos.comp continuous_fst).mul (hσ.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul (hf.comp continuous_snd))
    have hb : Continuous (fun q : ℝ × Ω ↦ b q.2 q.1) :=
      ((Real.continuous_sin.comp continuous_fst).mul (hσ.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul (hf.comp continuous_snd))
    exact (hH.comp continuous_snd).mul
      ((((continuous_const.mul (ha.pow _)).mul hb.neg).mul (hb.pow _)).add
        ((ha.pow _).mul ((continuous_const.mul (hb.pow _)).mul ha)))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Ω))).exists_bound_of_continuousOn hDc.continuousOn
  have hFd : ∀ (U : Ω) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ∃ dFt : ℝ, HasDerivAt (fun τ ↦ F (linkMul e (su2DiagRot τ) U)) dFt t ∧
        |dFt| ≤ C ∧ (t = 0 → dFt = dF U) := by
    intro U t ht
    refine ⟨D (t, U), ?_, ?_, ?_⟩
    · have ha : HasDerivAt (a U) (-b U t) t := by
        have h := ((Real.hasDerivAt_cos t).mul_const (stapleSum e U)).sub
          ((Real.hasDerivAt_sin t).mul_const (linkForce e U))
        exact h.congr_deriv (by simp only [b]; ring)
      have hb : HasDerivAt (b U) (a U t) t := by
        have h := ((Real.hasDerivAt_sin t).mul_const (stapleSum e U)).add
          ((Real.hasDerivAt_cos t).mul_const (linkForce e U))
        exact h.congr_deriv (by simp only [a]; ring)
      have h := ((ha.pow i).const_mul (H U)).mul (hb.pow j)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ hval U τ)).congr_deriv
        (by simp only [D, Pi.pow_apply]; ring)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h := hC (t, U) ⟨⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩, Set.mem_univ U⟩
      rwa [Real.norm_eq_abs] at h
    · intro h0
      subst h0
      simp only [D, a, b, dF, Real.cos_zero, Real.sin_zero]
      ring
  have hSD := ymExpect4D_linkMul_schwingerDyson_infinitesimal SU2Group (N := N) hs β e
    su2DiagRot su2DiagRot_zero hFc hdFc
    (fun p U ↦ χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p))
    (fun p _ ↦ hs.comp ((continuous_plaquetteHolonomy4D SU2Group p).comp
      (continuous_linkMul_config e _)))
    one_pos hFd (fun U p hp t _ ↦ plaq_deriv hN e U hp t)
    (fun t ↦ (continuous_wilsonBoltzmann4D SU2Group hs β).mul
      ((hFc.comp (continuous_linkMul_config e (su2DiagRot t))).mul
        (Real.continuous_exp.comp
          (continuous_linkMulDeltaAction_config hs β e (su2DiagRot t)))))
  have hfun : (fun U : Ω ↦ dF U + F U *
      (β * ∑ p ∈ linkStaplePlaquettes N e,
        χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p))) =
      fun U ↦ dF U - β * (H U * stapleSum e U ^ i * linkForce e U ^ (j + 1)) := by
    funext U
    have hq : ∑ p ∈ linkStaplePlaquettes N e,
        χ (plaquetteHolonomy4D (linkMul e (su2DiagRot (Real.pi / 2)) U) p) =
          -linkForce e U := by
      unfold linkForce stapleSum
      rw [neg_neg]
    rw [hq]
    simp only [F]
    ring
  have hGc : Continuous
      (fun U : Ω ↦ β * (H U * stapleSum e U ^ i * linkForce e U ^ (j + 1))) :=
    continuous_const.mul ((hH.mul (hσ.pow i)).mul (hf.pow (j + 1)))
  rw [hfun, ymExpect4D_sub SU2Group hs β N hdFc hGc, ymExpect4D_const_mul] at hSD
  exact sub_eq_zero.mp hSD

/-! ## Its cases -/

variable (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) (β : ℝ)

include hN in
/-- The force has mean zero against every factor that does not read the link. -/
theorem sd_mean {H : Ω → ℝ} (hH : Continuous H)
    (hfix : ∀ (g : SU2Group) (U : Ω), H (linkMul e g U) = H U) :
    β * Ex β N (fun U ↦ H U * linkForce e U) = 0 := by
  have h := sd_monomial hN e β hH hfix 0 0
  have h₁ : (fun U : Ω ↦ H U * (((0 : ℕ) : ℝ) * stapleSum e U ^ (0 + 1) *
      linkForce e U ^ (0 - 1) - ((0 : ℕ) : ℝ) * stapleSum e U ^ (0 - 1) *
        linkForce e U ^ (0 + 1))) = fun U ↦ (0 : ℝ) * 0 := by
    funext U
    simp
  have h₂ : (fun U : Ω ↦ H U * stapleSum e U ^ 0 * linkForce e U ^ (0 + 1)) =
      fun U ↦ H U * linkForce e U := by
    funext U
    simp
  rw [h₁, h₂, ymExpect4D_const_mul, zero_mul] at h
  exact h.symm

include hN in
/-- The square of the force is the staple sum over the coupling, against every factor that
does not read the link. -/
theorem sd_force_sq {H : Ω → ℝ} (hH : Continuous H)
    (hfix : ∀ (g : SU2Group) (U : Ω), H (linkMul e g U) = H U) :
    Ex β N (fun U ↦ H U * stapleSum e U) =
      β * Ex β N (fun U ↦ H U * linkForce e U ^ 2) := by
  have h := sd_monomial hN e β hH hfix 0 1
  have h₁ : (fun U : Ω ↦ H U * (((1 : ℕ) : ℝ) * stapleSum e U ^ (0 + 1) *
      linkForce e U ^ (1 - 1) - ((0 : ℕ) : ℝ) * stapleSum e U ^ (0 - 1) *
        linkForce e U ^ (1 + 1))) = fun U ↦ H U * stapleSum e U := by
    funext U
    simp
  have h₂ : (fun U : Ω ↦ H U * stapleSum e U ^ 0 * linkForce e U ^ (1 + 1)) =
      fun U ↦ H U * linkForce e U ^ 2 := by
    funext U
    simp
  rw [h₁, h₂] at h
  exact h

include hN in
/-- The mixed third moment of the staple sum and the force. -/
theorem sd_staple_force_sq {H : Ω → ℝ} (hH : Continuous H)
    (hfix : ∀ (g : SU2Group) (U : Ω), H (linkMul e g U) = H U) :
    Ex β N (fun U ↦ H U * (stapleSum e U ^ 2 - linkForce e U ^ 2)) =
      β * Ex β N (fun U ↦ H U * stapleSum e U * linkForce e U ^ 2) := by
  have h := sd_monomial hN e β hH hfix 1 1
  have h₁ : (fun U : Ω ↦ H U * (((1 : ℕ) : ℝ) * stapleSum e U ^ (1 + 1) *
      linkForce e U ^ (1 - 1) - ((1 : ℕ) : ℝ) * stapleSum e U ^ (1 - 1) *
        linkForce e U ^ (1 + 1))) =
      fun U ↦ H U * (stapleSum e U ^ 2 - linkForce e U ^ 2) := by
    funext U
    simp
  have h₂ : (fun U : Ω ↦ H U * stapleSum e U ^ 1 * linkForce e U ^ (1 + 1)) =
      fun U ↦ H U * stapleSum e U * linkForce e U ^ 2 := by
    funext U
    simp
  rw [h₁, h₂] at h
  exact h

include hN in
/-- The fourth power of the force. -/
theorem sd_force_fourth {H : Ω → ℝ} (hH : Continuous H)
    (hfix : ∀ (g : SU2Group) (U : Ω), H (linkMul e g U) = H U) :
    3 * Ex β N (fun U ↦ H U * stapleSum e U * linkForce e U ^ 2) =
      β * Ex β N (fun U ↦ H U * linkForce e U ^ 4) := by
  have h := sd_monomial hN e β hH hfix 0 3
  have h₁ : (fun U : Ω ↦ H U * (((3 : ℕ) : ℝ) * stapleSum e U ^ (0 + 1) *
      linkForce e U ^ (3 - 1) - ((0 : ℕ) : ℝ) * stapleSum e U ^ (0 - 1) *
        linkForce e U ^ (3 + 1))) =
      fun U ↦ 3 * (H U * stapleSum e U * linkForce e U ^ 2) := by
    funext U
    simp
    ring
  have h₂ : (fun U : Ω ↦ H U * stapleSum e U ^ 0 * linkForce e U ^ (3 + 1)) =
      fun U ↦ H U * linkForce e U ^ 4 := by
    funext U
    simp
  rw [h₁, h₂, ymExpect4D_const_mul] at h
  exact h

/-! ## The moments of the force -/

/-- The mean of the staple sum. -/
def stapleMean (β : ℝ) (e : Link4D N) : ℝ := Ex β N (stapleSum e)

/-- The mean of the square of the staple sum. -/
def stapleSquare (β : ℝ) (e : Link4D N) : ℝ := Ex β N (fun U ↦ stapleSum e U ^ 2)

/-- The variance of the staple sum. -/
def stapleVariance (β : ℝ) (e : Link4D N) : ℝ := stapleSquare β e - stapleMean β e ^ 2

/-- The mean of the square of the force. -/
def forceSquare (β : ℝ) (e : Link4D N) : ℝ := Ex β N (fun U ↦ linkForce e U ^ 2)

/-- The mean of the fourth power of the force. -/
def forceFourth (β : ℝ) (e : Link4D N) : ℝ := Ex β N (fun U ↦ linkForce e U ^ 4)

/-- The fourth cumulant of the force (the force has mean zero). -/
def forceCumulant4 (β : ℝ) (e : Link4D N) : ℝ := forceFourth β e - 3 * forceSquare β e ^ 2

include hN in
/-- The force has mean zero (times the coupling). -/
theorem force_mean : β * Ex β N (linkForce e) = 0 := by
  have h := sd_mean hN e β (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simpa only [one_mul] using h

include hN in
/-- The second moment of the force. -/
theorem force_sq : β * forceSquare β e = stapleMean β e := by
  have h := sd_force_sq hN e β (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [one_mul] at h
  exact h.symm

include hN in
/-- The mixed third moment. -/
theorem staple_force_sq :
    β * Ex β N (fun U ↦ stapleSum e U * linkForce e U ^ 2) =
      stapleSquare β e - forceSquare β e := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h := sd_staple_force_sq hN e β (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [one_mul] at h
  have c1 : Continuous (fun U : Ω ↦ stapleSum e U ^ 2) := (continuous_stapleSum e).pow 2
  have c2 : Continuous (fun U : Ω ↦ linkForce e U ^ 2) := (continuous_linkForce e).pow 2
  rw [ymExpect4D_sub SU2Group hs β N c1 c2] at h
  exact h.symm

include hN in
/-- The fourth moment of the force. -/
theorem force_fourth_moment :
    β ^ 2 * forceFourth β e = 3 * (stapleSquare β e - forceSquare β e) := by
  have h := sd_force_fourth hN e β (H := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [one_mul] at h
  have h' := staple_force_sq hN e β
  unfold forceFourth
  calc β ^ 2 * Ex β N (fun U ↦ linkForce e U ^ 4)
      = β * (β * Ex β N (fun U ↦ linkForce e U ^ 4)) := by ring
    _ = β * (3 * Ex β N (fun U ↦ stapleSum e U * linkForce e U ^ 2)) := by rw [h]
    _ = 3 * (β * Ex β N (fun U ↦ stapleSum e U * linkForce e U ^ 2)) := by ring
    _ = 3 * (stapleSquare β e - forceSquare β e) := by rw [h']

include hN in
/-- THE FOURTH CUMULANT OF THE FORCE, at every real coupling and every link. -/
theorem force_fourth_cumulant :
    β ^ 3 * forceCumulant4 β e = 3 * β * stapleVariance β e - 3 * stapleMean β e := by
  have h4 := force_fourth_moment hN e β
  have h2 := force_sq hN e β
  unfold forceCumulant4 stapleVariance
  have e1 : β ^ 3 * forceFourth β e = 3 * β * stapleSquare β e - 3 * stapleMean β e := by
    calc β ^ 3 * forceFourth β e = β * (β ^ 2 * forceFourth β e) := by ring
      _ = β * (3 * (stapleSquare β e - forceSquare β e)) := by rw [h4]
      _ = 3 * β * stapleSquare β e - 3 * (β * forceSquare β e) := by ring
      _ = 3 * β * stapleSquare β e - 3 * stapleMean β e := by rw [h2]
  have e2 : β ^ 3 * (3 * forceSquare β e ^ 2) = 3 * β * stapleMean β e ^ 2 := by
    calc β ^ 3 * (3 * forceSquare β e ^ 2) = 3 * β * (β * forceSquare β e) ^ 2 := by ring
      _ = 3 * β * stapleMean β e ^ 2 := by rw [h2]
  rw [mul_sub, e1, e2]
  ring

/-! ## The size of the staple sum -/

omit [∀ μ, NeZero (N μ)] in
/-- A plaquette of a link has the direction of the link among its two axes. -/
theorem staple_axis [∀ μ, NeZero (N μ)] (e : Link4D N) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) : p.2.1.1 = e.2 ∨ p.2.1.2 = e.2 := by
  unfold linkStaplePlaquettes at hp
  rcases (Finset.mem_filter.mp hp).2 with h | h | h | h
  · exact Or.inl (congrArg Prod.snd h)
  · exact Or.inr (congrArg Prod.snd h)
  · exact Or.inl (congrArg Prod.snd h)
  · exact Or.inr (congrArg Prod.snd h)

/-- The bound of the first moment of the scaled deficit of a plaquette. -/
def momentOne : ℝ := 3 / Real.exp 1 * (9 / 4)

/-- The bound of the second moment of the scaled deficit of a plaquette. -/
def momentTwo : ℝ := (4 / Real.exp 1) ^ 2 * 4

theorem momentOne_nn : 0 ≤ momentOne := by unfold momentOne; positivity

theorem momentTwo_nn : 0 ≤ momentTwo := by unfold momentTwo; positivity

variable {m : ℕ} {β}

/-- The first moment of the scaled deficit of a plaquette of the link. -/
theorem plaq_moment_one (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) :
    Ex β N (fun U ↦ β * (2 - χ (plaquetteHolonomy4D U p))) ≤ momentOne := by
  have h := su2_plaquette_moment_bound_4D (p := p) e.2 (staple_axis e hp) he hm hβ 1
  simp only [pow_one] at h
  refine h.trans_eq ?_
  unfold momentOne
  norm_num

/-- The second moment of the scaled deficit of a plaquette of the link. -/
theorem plaq_moment_two (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) {p : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) :
    Ex β N (fun U ↦ (β * (2 - χ (plaquetteHolonomy4D U p))) ^ 2) ≤ momentTwo := by
  have h := su2_plaquette_moment_bound_4D (p := p) e.2 (staple_axis e hp) he hm hβ 2
  refine h.trans_eq ?_
  unfold momentTwo
  norm_num

include hN in
/-- The mean of the deficit of the staple sum. -/
theorem deficit_mean_le (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) :
    β * (12 - stapleMean β e) ≤ 6 * momentOne := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hc (p : Plaquette4D N) :
      Continuous (fun U : Ω ↦ β * (2 - χ (plaquetteHolonomy4D U p))) :=
    continuous_const.mul (continuous_const.sub
      (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)))
  have hfun : (fun U : Ω ↦ β * (12 - stapleSum e U)) =
      fun U ↦ ∑ p ∈ linkStaplePlaquettes N e, β * (2 - χ (plaquetteHolonomy4D U p)) := by
    funext U
    rw [← Finset.mul_sum, stapleDeficit_eq hN e U]
  have hE : Ex β N (fun U ↦ β * (12 - stapleSum e U)) = β * (12 - stapleMean β e) := by
    rw [ymExpect4D_const_mul, ymExpect4D_sub SU2Group hs β N continuous_const
      (continuous_stapleSum e), ymExpect4D_const SU2Group hs β N]
    rfl
  rw [← hE, hfun, Aperanton.Peristrophe.ymExpect4D_sum hs β _ _ (fun p _ ↦ hc p)]
  calc ∑ p ∈ linkStaplePlaquettes N e,
        Ex β N (fun U ↦ β * (2 - χ (plaquetteHolonomy4D U p)))
      ≤ ∑ _p ∈ linkStaplePlaquettes N e, momentOne :=
        Finset.sum_le_sum fun p hp ↦ plaq_moment_one e he hm hβ hp
    _ = 6 * momentOne := by
        rw [Finset.sum_const, card_linkStaplePlaquettes hN e, nsmul_eq_mul]
        norm_num

include hN in
/-- The mean of the square of the deficit of the staple sum. -/
theorem deficit_sq_le (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) :
    β ^ 2 * (144 - 24 * stapleMean β e + stapleSquare β e) ≤ 36 * momentTwo := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hσ := continuous_stapleSum (N := N) e
  have hc (p : Plaquette4D N) :
      Continuous (fun U : Ω ↦ 6 * (β * (2 - χ (plaquetteHolonomy4D U p))) ^ 2) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.sub
      (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)))).pow 2)
  have hpt (U : Ω) : β ^ 2 * ((144 - 24 * stapleSum e U) + stapleSum e U ^ 2) ≤
      ∑ p ∈ linkStaplePlaquettes N e, 6 * (β * (2 - χ (plaquetteHolonomy4D U p))) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := linkStaplePlaquettes N e)
      (f := fun p ↦ β * (2 - χ (plaquetteHolonomy4D U p)))
    rw [← Finset.mul_sum, stapleDeficit_eq hN e U, card_linkStaplePlaquettes hN e] at h
    rw [← Finset.mul_sum]
    calc β ^ 2 * ((144 - 24 * stapleSum e U) + stapleSum e U ^ 2)
        = (β * (12 - stapleSum e U)) ^ 2 := by ring
      _ ≤ _ := by exact_mod_cast h
  have hE : Ex β N (fun U ↦ β ^ 2 * ((144 - 24 * stapleSum e U) + stapleSum e U ^ 2)) =
      β ^ 2 * (144 - 24 * stapleMean β e + stapleSquare β e) := by
    have c1 : Continuous (fun U : Ω ↦ 144 - 24 * stapleSum e U) :=
      continuous_const.sub (continuous_const.mul hσ)
    have c2 : Continuous (fun U : Ω ↦ stapleSum e U ^ 2) := hσ.pow 2
    have c3 : Continuous (fun _ : Ω ↦ (144 : ℝ)) := continuous_const
    have c4 : Continuous (fun U : Ω ↦ 24 * stapleSum e U) := continuous_const.mul hσ
    rw [ymExpect4D_const_mul, ymExpect4D_add SU2Group hs β N c1 c2,
      ymExpect4D_sub SU2Group hs β N c3 c4, ymExpect4D_const SU2Group hs β N,
      ymExpect4D_const_mul]
    rfl
  have cF : Continuous
      (fun U : Ω ↦ β ^ 2 * ((144 - 24 * stapleSum e U) + stapleSum e U ^ 2)) :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul hσ)).add (hσ.pow 2))
  have cS : Continuous (fun U : Ω ↦ ∑ p ∈ linkStaplePlaquettes N e,
      6 * (β * (2 - χ (plaquetteHolonomy4D U p))) ^ 2) :=
    continuous_finsetSum _ fun p _ ↦ hc p
  rw [← hE]
  refine (ymExpect4D_mono SU2Group hs β N cF cS hpt).trans ?_
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs β _ _ (fun p _ ↦ hc p)]
  calc ∑ p ∈ linkStaplePlaquettes N e,
        Ex β N (fun U ↦ 6 * (β * (2 - χ (plaquetteHolonomy4D U p))) ^ 2)
      ≤ ∑ _p ∈ linkStaplePlaquettes N e, 6 * momentTwo := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [ymExpect4D_const_mul]
        exact mul_le_mul_of_nonneg_left (plaq_moment_two e he hm hβ hp) (by norm_num)
    _ = 36 * momentTwo := by
        rw [Finset.sum_const, card_linkStaplePlaquettes hN e, nsmul_eq_mul]
        norm_num
        ring

include hN in
/-- The mean of the staple sum is at most twelve. -/
theorem stapleMean_le : stapleMean β e ≤ 12 := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h := ymExpect4D_mono SU2Group hs β N (F := stapleSum e) (F' := fun _ ↦ (12 : ℝ))
    (continuous_stapleSum e) continuous_const
    (fun U ↦ (abs_le.mp (abs_stapleSum_le hN e U)).2)
  rwa [ymExpect4D_const SU2Group hs β N] at h

/-- The variance of the staple sum is not negative. -/
theorem stapleVariance_nn : 0 ≤ stapleVariance β e := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hσ := continuous_stapleSum (N := N) e
  have h0 := ymExpect4D_nonneg SU2Group hs β N
    (F := fun U ↦ (stapleSum e U - stapleMean β e) ^ 2) (fun U ↦ sq_nonneg _)
  have hfun : (fun U : Ω ↦ (stapleSum e U - stapleMean β e) ^ 2) =
      fun U ↦ (stapleSum e U ^ 2 - 2 * stapleMean β e * stapleSum e U) +
        stapleMean β e ^ 2 := by
    funext U
    ring
  have c1 : Continuous
      (fun U : Ω ↦ stapleSum e U ^ 2 - 2 * stapleMean β e * stapleSum e U) :=
    (hσ.pow 2).sub (continuous_const.mul hσ)
  have c2 : Continuous (fun _ : Ω ↦ stapleMean β e ^ 2) := continuous_const
  have c3 : Continuous (fun U : Ω ↦ stapleSum e U ^ 2) := hσ.pow 2
  have c4 : Continuous (fun U : Ω ↦ 2 * stapleMean β e * stapleSum e U) :=
    continuous_const.mul hσ
  rw [hfun, ymExpect4D_add SU2Group hs β N c1 c2, ymExpect4D_sub SU2Group hs β N c3 c4,
    ymExpect4D_const_mul, ymExpect4D_const SU2Group hs β N] at h0
  have key : 0 ≤ stapleSquare β e - 2 * stapleMean β e * stapleMean β e +
      stapleMean β e ^ 2 := h0
  unfold stapleVariance
  linarith [key]

/-! ## The coefficient of the fourth cumulant -/

/-- The constant of the bound of the fourth cumulant of the force. -/
def forceConstant : ℝ := 108 * momentTwo + 18 * momentOne

theorem forceConstant_nn : 0 ≤ forceConstant := by
  unfold forceConstant
  linarith [momentOne_nn, momentTwo_nn]

include hN in
/-- THE COEFFICIENT OF THE FOURTH CUMULANT OF THE FORCE IN THE INVERSE COUPLING. On a torus
whose side in the direction of the link is even and at least four, at every positive
coupling. -/
theorem force_fourth_cumulant_bounds (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) :
    -36 ≤ β ^ 3 * forceCumulant4 β e ∧
      β ^ 3 * forceCumulant4 β e ≤ -36 + forceConstant / β := by
  have hid := force_fourth_cumulant hN e β
  have h1 := deficit_mean_le hN e he hm hβ
  have h2 := deficit_sq_le hN e he hm hβ
  have hv := stapleVariance_nn (N := N) e (β := β)
  have hl := stapleMean_le hN e (β := β)
  rw [hid]
  constructor
  · have := mul_nonneg hβ.le hv
    linarith
  · have e1 : β ^ 2 * stapleVariance β e ≤
        β ^ 2 * (144 - 24 * stapleMean β e + stapleSquare β e) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
      unfold stapleVariance
      nlinarith [sq_nonneg (12 - stapleMean β e)]
    have e2 : (3 * β * stapleVariance β e - 3 * stapleMean β e + 36) * β ≤ forceConstant := by
      unfold forceConstant
      nlinarith [e1, h1, h2]
    have e3 := (le_div_iff₀ hβ).mpr e2
    linarith

include hN in
/-- The distance of the scaled fourth cumulant of the force from its coefficient. -/
theorem abs_force_cumulant_add_le (he : N e.2 = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β) :
    |β ^ 3 * forceCumulant4 β e + 36| ≤ forceConstant / β := by
  obtain ⟨h1, h2⟩ := force_fourth_cumulant_bounds hN e he hm hβ
  rw [abs_le]
  have := div_nonneg forceConstant_nn hβ.le
  constructor <;> linarith

/-! ## The coefficient of the second cumulant -/

omit [∀ μ, NeZero (N μ)] in
/-- The number of the plaquettes is six times the number of the sites. -/
theorem card_plaquette [∀ μ, NeZero (N μ)] :
    (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
  have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
  change (Fintype.card (Site4D N × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) : ℝ) = _
  rw [Fintype.card_prod, h6]
  push_cast
  ring

include hN in
/-- The sum over the links of the second cumulant of the force, less its leading value. -/
theorem sum_force_sq (β : ℝ) :
    ∑ e : Link4D N, β * (β * forceSquare β e - 12) =
      -(4 * (β * (12 * (Fintype.card (Site4D N) : ℝ) - Ex β N (plaqSum χ)))) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hc (p : Plaquette4D N) :
      Continuous (fun U : Ω ↦ χ (plaquetteHolonomy4D U p)) :=
    hs.comp (continuous_plaquetteHolonomy4D SU2Group p)
  have hterm (e : Link4D N) : β * (β * forceSquare β e - 12) =
      β * ∑ p ∈ linkStaplePlaquettes N e,
        (Ex β N (fun U ↦ χ (plaquetteHolonomy4D U p)) - 2) := by
    rw [force_sq hN e β]
    unfold stapleMean
    have hfun : (stapleSum e : Ω → ℝ) =
        fun U ↦ ∑ p ∈ linkStaplePlaquettes N e, χ (plaquetteHolonomy4D U p) := rfl
    rw [hfun, Aperanton.Peristrophe.ymExpect4D_sum hs β _ _ (fun p _ ↦ hc p),
      Finset.sum_sub_distrib, Finset.sum_const, card_linkStaplePlaquettes hN e, nsmul_eq_mul]
    norm_num
  have hsum : Ex β N (plaqSum χ) =
      ∑ p : Plaquette4D N, Ex β N (fun U ↦ χ (plaquetteHolonomy4D U p)) := by
    unfold plaqSum
    exact Aperanton.Peristrophe.ymExpect4D_sum hs β _ _ (fun p _ ↦ hc p)
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_staple_eq_four_mul hN, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← hsum, card_plaquette]
  ring

/-- THE COEFFICIENT OF THE SECOND CUMULANT OF THE FORCE IN THE INVERSE COUPLING, in the mean
over the links: on the tori with even periods the mean over the links of
`β (β E[f²] - 12)` tends to `-9/2`, uniformly in the periods. -/
theorem mean_force_sq_coefficient {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (R : ℕ), 0 < T ∧ 0 < R ∧
      ∀ (M : Fin 4 → ℕ) [∀ i, NeZero (M i)], EvenPeriods M → (∀ i, R ≤ M i) →
        ∀ t : ℝ, T ≤ t →
          |(∑ e : Link4D M, t * (t * forceSquare t e - 12)) /
            (4 * (Fintype.card (Site4D M) : ℝ)) + 9 / 2| < ε := by
  obtain ⟨T, R, hT, hR, h⟩ := equipartition hε
  refine ⟨T, R, hT, hR, ?_⟩
  intro M _ hM hl t ht
  have hN : ∀ μ : Fin 4, 2 ≤ M μ := by
    intro μ
    obtain ⟨m, hm, hm2⟩ := hM μ
    omega
  have h' : |t * (12 * (Fintype.card (Site4D M) : ℝ) - Ex t M (plaqSum χ)) /
      (Fintype.card (Site4D M) : ℝ) - 9 / 2| < ε := h M hM hl t ht
  have hv : (0 : ℝ) < (Fintype.card (Site4D M) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (∑ e : Link4D M, t * (t * forceSquare t e - 12)) /
      (4 * (Fintype.card (Site4D M) : ℝ)) + 9 / 2 =
      -(t * (12 * (Fintype.card (Site4D M) : ℝ) - Ex t M (plaqSum χ)) /
        (Fintype.card (Site4D M) : ℝ) - 9 / 2) := by
    rw [sum_force_sq hN t]
    field_simp
    ring
  rw [he, abs_neg]
  exact h'

end
end Aperanton.FourthCumulantOfTheLinkForceOfSU2AndItsCoefficientInTheInverseCoupling4D
