/-
  Aperanton.LongitudinalStiffnessOnWavesOfItsOwnCoordinateAndTheLowestMode4D
  The longitudinal entry of the stiffness of the integrated slice on the waves of its own
  coordinate: at every momentum of the circle the total of the kernel plus the entry times the
  squared lattice momentum is at most one eighth of the fourth moment times its square; on
  the lowest mode of a circle of n sites the entry is at most
  |total| n² / 16 + (π² / 2) (fourth moment) / n².
-/
import Aperanton.LongitudinalStiffnessOfTheIntegratedSliceFromTheGaugeNullLaw4D

set_option linter.style.header false

/-!
# The longitudinal stiffness on the waves of its own coordinate, and the lowest mode

## What it binds
The Hessian kernel `hessKernel` of the integrated slice of one block step at the unit coarse
field, its longitudinal stiffness `stiffnessCoeff … μ μ`, its total `Σ_z dirKernel … μ z`, its
fourth moment `fourthMoment … μ μ`, the bound `hessMomentBound` of the moments, and the
transversality at the second order `abs_total_add_longitudinalStiffness_le`.

## What it proves
* `LSW1` (`circlePhase`, `circleCos`, `circleSin`, `centredCoord_add_one`,
  `circlePhase_add_one`, `circleCos_add_one`, `circleSin_add_one`). The wave of the integer
  momentum `m` on the circle `ZMod n`, in the centred coordinate, and its law under one step:
  a rotation by the phase of one step.
* `LSW2` (`circleP`, `circleQ`, `circleP_sq_add_circleQ_sq`, `turnA`, `turnB`, `turn_norm`,
  `circleP_step`, `circleQ_step`). The pair `(a cos − b sin, b cos + a sin)` has the squared
  norm `a² + b²` at every point; its forward difference is the pair of the turned coefficients,
  whose squared norm is `(a² + b²) (2 − 2 cos θ)`, `θ` the phase of one step.
* `LSW3` (`coordDiff_sums_of_steps`, `sum_circleP_sq_add_sum_circleQ_sq`, `latMomentumSq`,
  `sums_coordDiff_circlePair`). On the torus, for the two profiles of the coordinate `μ` that
  the pair gives: the squared norms of their forward differences add up to
  `(a² + b²) σ V`, the squared increments to `(a² + b²) σ² V`, the squared second increments
  to `(a² + b²) σ³ V`, with `σ = 2 − 2 cos θ` the squared lattice momentum and `V` the number
  of sites. No sum of a cosine over the circle is evaluated: the two waves of a pair add up to
  a constant at every site.
* `LSW4` (`pair_combine`, `latMomentumSq_nonneg`,
  `latMomentumSq_mul_abs_total_add_longitudinalStiffness_le`). THE LONGITUDINAL STIFFNESS AT
  EVERY MOMENTUM OF ITS OWN COORDINATE: `σ |T + κ_μμ σ| ≤ (1/8) M₄ σ³`, with `T` the total of
  the kernel of the direction `μ` and `M₄` its fourth moment along `μ`.
* `LSW5` (`centredCoord_one`, `latMomentumSq_one_eq`, `sixteen_div_sq_le_latMomentumSq_one`,
  `latMomentumSq_one_le`, `fourthMoment_nonneg`, `abs_le_of_mode`,
  `abs_longitudinalStiffness_le_lowestMode`,
  `abs_longitudinalStiffness_le_lowestMode_simpleGroup`,
  `abs_longitudinalStiffness_le_lowestMode_closedForm`). ON THE LOWEST MODE of a torus whose
  side along `μ` is `n ≥ 2`: `σ = 4 sin² (π / n)` lies between `16 / n²` and `(2π / n)²`, so
  `|κ_μμ| ≤ |T| n² / 16 + (π² / 2) M₄ / n²`; on every compact connected simple Lie group along
  every tangent vector; and with the fourth moment replaced by `hessMomentBound` at `p = 4`.

## How it meets the other roots
The Maxwell form asks the longitudinal entry of the stiffness tensor to be zero. The
transversality at the second order bounds the entry times the squared increments of a forward
difference; here the profile is chosen, and the bound is read as a number: the entry is at
most the mass coefficient times `n² / 16` plus `π² / 2` times the fourth moment over `n²`.

## Its strength
No named hypothesis: the plaquette function is continuous and invariant under conjugation,
the fine torus is the doubled coarse torus, the side along `μ` is at least 2. The transverse
entries, the entries between two different coordinates and the value of the stiffness are not
treated. The count read from the finish line of the named statements stays seven.

## The domain of the theorems
`LSW1` to `LSW3`: every torus. `LSW4`, `LSW5`: every compact second-countable Hausdorff group
with a regular one-parameter subgroup and a continuous class function as plaquette function,
every doubled torus, every sharpness and coupling; the closed form with the kernel's sharpness
`a_ker β`, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, `β ≥ β_sh`, `c_sw β ≥ 1`.
-/

set_option autoImplicit false

namespace Aperanton.LongitudinalStiffnessOnWavesOfItsOwnCoordinateAndTheLowestMode4D

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.LongitudinalStiffnessOfTheIntegratedSliceFromTheGaugeNullLaw4D

noncomputable section

/-! ## Section 1 (`LSW1`). The waves of the circle and one step -/

/-- **`LSW1` (`circlePhase`).** The phase of the wave of the integer momentum `m` at a point
    of the circle `ZMod n`, read in the centred coordinate. -/
def circlePhase {n : ℕ} (m : ℤ) (t : ZMod n) : ℝ :=
  2 * Real.pi * (m : ℝ) * centredCoord t / (n : ℝ)

/-- **`LSW1` (`circleCos`).** The cosine wave of the integer momentum `m` on the circle. -/
def circleCos {n : ℕ} (m : ℤ) (t : ZMod n) : ℝ := Real.cos (circlePhase m t)

/-- **`LSW1` (`circleSin`).** The sine wave of the integer momentum `m` on the circle. -/
def circleSin {n : ℕ} (m : ℤ) (t : ZMod n) : ℝ := Real.sin (circlePhase m t)

/-- **`LSW1` (`centredCoord_add_one`).** The centred coordinate after one step is the centred
    coordinate plus that of the step, up to a whole number of turns of the circle. -/
theorem centredCoord_add_one {n : ℕ} (t : ZMod n) :
    ∃ q : ℤ, centredCoord (t + 1) =
      centredCoord t + centredCoord (1 : ZMod n) + (n : ℝ) * (q : ℝ) := by
  have hcast : (((t.valMinAbs + (1 : ZMod n).valMinAbs : ℤ)) : ZMod n) =
      (((t + 1).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
  refine ⟨q, ?_⟩
  have h : ((t + 1).valMinAbs : ℤ) =
      t.valMinAbs + (1 : ZMod n).valMinAbs + (n : ℤ) * q := by linarith
  unfold centredCoord
  exact_mod_cast h

/-- **`LSW1` (`circlePhase_add_one`).** The phase after one step is the phase plus the phase
    of the step, up to a whole number of turns. -/
theorem circlePhase_add_one {n : ℕ} [NeZero n] (m : ℤ) (t : ZMod n) :
    ∃ K : ℤ, circlePhase m (t + 1) =
      circlePhase m t + circlePhase m (1 : ZMod n) + (K : ℝ) * (2 * Real.pi) := by
  obtain ⟨q, hq⟩ := centredCoord_add_one t
  refine ⟨m * q, ?_⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (2 * Real.pi * (m : ℝ) * ((n : ℝ) * (q : ℝ))) / (n : ℝ) =
      ((m * q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [show 2 * Real.pi * (m : ℝ) * ((n : ℝ) * (q : ℝ)) =
      (((m * q : ℤ) : ℝ) * (2 * Real.pi)) * (n : ℝ) by push_cast; ring]
    exact mul_div_cancel_right₀ _ hn
  unfold circlePhase
  rw [hq, ← e]
  ring

/-- **`LSW1` (`circleCos_add_one`).** The cosine wave after one step. -/
theorem circleCos_add_one {n : ℕ} [NeZero n] (m : ℤ) (t : ZMod n) :
    circleCos m (t + 1) =
      circleCos m t * circleCos m (1 : ZMod n) - circleSin m t * circleSin m (1 : ZMod n) := by
  obtain ⟨K, hK⟩ := circlePhase_add_one m t
  unfold circleCos circleSin
  rw [hK, Real.cos_add_int_mul_two_pi, Real.cos_add]

/-- **`LSW1` (`circleSin_add_one`).** The sine wave after one step. -/
theorem circleSin_add_one {n : ℕ} [NeZero n] (m : ℤ) (t : ZMod n) :
    circleSin m (t + 1) =
      circleSin m t * circleCos m (1 : ZMod n) + circleCos m t * circleSin m (1 : ZMod n) := by
  obtain ⟨K, hK⟩ := circlePhase_add_one m t
  unfold circleCos circleSin
  rw [hK, Real.sin_add_int_mul_two_pi, Real.sin_add]

/-! ## Section 2 (`LSW2`). A pair of waves and its forward difference -/

/-- **`LSW2` (`circleP`).** The first wave of the pair of the coefficients `(a, b)`. -/
def circleP {n : ℕ} (m : ℤ) (a b : ℝ) (t : ZMod n) : ℝ :=
  a * circleCos m t - b * circleSin m t

/-- **`LSW2` (`circleQ`).** The second wave of the pair of the coefficients `(a, b)`. -/
def circleQ {n : ℕ} (m : ℤ) (a b : ℝ) (t : ZMod n) : ℝ :=
  b * circleCos m t + a * circleSin m t

/-- **`LSW2` (`circleP_sq_add_circleQ_sq`).** The two waves of a pair have the squared norm
    `a² + b²` at every point of the circle. -/
theorem circleP_sq_add_circleQ_sq {n : ℕ} (m : ℤ) (a b : ℝ) (t : ZMod n) :
    circleP m a b t ^ 2 + circleQ m a b t ^ 2 = a ^ 2 + b ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (circlePhase m t)
  unfold circleP circleQ circleCos circleSin
  linear_combination (a ^ 2 + b ^ 2) * h

/-- **`LSW2` (`turnA`).** The first coefficient of the forward difference of a pair, for a
    step of cosine `c` and sine `s`. -/
def turnA (c s a b : ℝ) : ℝ := a * (c - 1) - b * s

/-- **`LSW2` (`turnB`).** The second coefficient of the forward difference of a pair. -/
def turnB (c s a b : ℝ) : ℝ := a * s + b * (c - 1)

/-- **`LSW2` (`turn_norm`).** The turned coefficients have the squared norm
    `(a² + b²) (2 − 2 c)`. -/
theorem turn_norm (c s a b : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    turnA c s a b ^ 2 + turnB c s a b ^ 2 = (a ^ 2 + b ^ 2) * (2 - 2 * c) := by
  unfold turnA turnB
  linear_combination (a ^ 2 + b ^ 2) * h

/-- **`LSW2` (`circleP_step`).** The forward difference of the first wave of a pair is the
    first wave of the turned pair. -/
theorem circleP_step {n : ℕ} [NeZero n] (m : ℤ) (a b : ℝ) (t : ZMod n) :
    circleP m a b (t + 1) - circleP m a b t =
      circleP m (turnA (circleCos m (1 : ZMod n)) (circleSin m (1 : ZMod n)) a b)
        (turnB (circleCos m (1 : ZMod n)) (circleSin m (1 : ZMod n)) a b) t := by
  unfold circleP turnA turnB
  rw [circleCos_add_one, circleSin_add_one]
  ring

/-- **`LSW2` (`circleQ_step`).** The forward difference of the second wave of a pair is the
    second wave of the turned pair. -/
theorem circleQ_step {n : ℕ} [NeZero n] (m : ℤ) (a b : ℝ) (t : ZMod n) :
    circleQ m a b (t + 1) - circleQ m a b t =
      circleQ m (turnA (circleCos m (1 : ZMod n)) (circleSin m (1 : ZMod n)) a b)
        (turnB (circleCos m (1 : ZMod n)) (circleSin m (1 : ZMod n)) a b) t := by
  unfold circleQ turnA turnB
  rw [circleCos_add_one, circleSin_add_one]
  ring

/-! ## Section 3 (`LSW3`). The three sums of a profile of one coordinate -/

/-- **`LSW3` (`coordDiff_sums_of_steps`).** For a function `f` of the coordinate `μ` whose
    forward differences of the orders one, two and three are `f₁`, `f₂`, `f₃`: the squared norm
    of the forward difference of `f` on the torus, its squared increments and its squared
    second increments along the coordinate are the sums of `f₁²`, `f₂²` and `f₃²`. -/
theorem coordDiff_sums_of_steps {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4)
    {f f₁ f₂ f₃ : ZMod (N μ) → ℝ}
    (h₁ : ∀ t, f (t + 1) - f t = f₁ t) (h₂ : ∀ t, f₁ (t + 1) - f₁ t = f₂ t)
    (h₃ : ∀ t, f₂ (t + 1) - f₂ t = f₃ t) :
    (∑ x : Site4D N, coordDiff μ f x ^ 2 = ∑ x : Site4D N, f₁ (x μ) ^ 2) ∧
    (incSq (coordDiff μ f) (coordStep μ) = ∑ x : Site4D N, f₂ (x μ) ^ 2) ∧
    (inc2Sq (coordDiff μ f) (coordStep μ) = ∑ x : Site4D N, f₃ (x μ) ^ 2) := by
  have hstep : ∀ x : Site4D N, (x + (coordStep μ : Site4D N)) μ = x μ + 1 := fun x ↦ by
    simp [coordStep]
  have hu : ∀ x : Site4D N, coordDiff μ f x = f₁ (x μ) := fun x ↦ h₁ (x μ)
  refine ⟨Finset.sum_congr rfl fun x _ ↦ by rw [hu x], ?_, ?_⟩
  · unfold incSq
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hu (x + coordStep μ), hu x, hstep x, h₂ (x μ)]
  · unfold inc2Sq
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hu (x + coordStep μ + coordStep μ), hu (x + coordStep μ), hu x,
      hstep (x + coordStep μ), hstep x]
    have e : f₁ (x μ + 1 + 1) - 2 * f₁ (x μ + 1) + f₁ (x μ) = f₃ (x μ) := by
      rw [← h₃ (x μ), ← h₂ (x μ + 1), ← h₂ (x μ)]
      ring
    rw [e]

/-- **`LSW3` (`sum_circleP_sq_add_sum_circleQ_sq`).** On the torus the squares of the two waves
    of a pair, read on the coordinate `μ`, add up to `(a² + b²)` times the number of sites. -/
theorem sum_circleP_sq_add_sum_circleQ_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4)
    (m : ℤ) (a b : ℝ) :
    ∑ x : Site4D N, circleP m a b (x μ) ^ 2 + ∑ x : Site4D N, circleQ m a b (x μ) ^ 2 =
      (a ^ 2 + b ^ 2) * (Fintype.card (Site4D N) : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ x : Site4D N, circleP m a b (x μ) ^ 2 + circleQ m a b (x μ) ^ 2 = a ^ 2 + b ^ 2 :=
    fun x ↦ circleP_sq_add_circleQ_sq m a b (x μ)
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **`LSW3` (`latMomentumSq`).** The squared lattice momentum of the wave of the integer
    momentum `m` on the circle of `n` sites: `2 − 2 cos θ`, `θ` the phase of one step. -/
def latMomentumSq (n : ℕ) (m : ℤ) : ℝ := 2 - 2 * circleCos m (1 : ZMod n)

/-- **`LSW3` (`sums_coordDiff_circlePair`).** For the two profiles of the coordinate `μ` that
    a pair of waves gives, the squared norms of the forward differences, their squared
    increments and their squared second increments add up to `(a² + b²) V` times the first,
    second and third power of the squared lattice momentum. -/
theorem sums_coordDiff_circlePair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4)
    (m : ℤ) (a b : ℝ) :
    (∑ x : Site4D N, coordDiff (N := N) μ (circleP m a b) x ^ 2 +
        ∑ x : Site4D N, coordDiff (N := N) μ (circleQ m a b) x ^ 2 =
      (a ^ 2 + b ^ 2) * latMomentumSq (N μ) m * (Fintype.card (Site4D N) : ℝ)) ∧
    (incSq (coordDiff (N := N) μ (circleP m a b)) (coordStep μ) +
        incSq (coordDiff (N := N) μ (circleQ m a b)) (coordStep μ) =
      (a ^ 2 + b ^ 2) * latMomentumSq (N μ) m ^ 2 * (Fintype.card (Site4D N) : ℝ)) ∧
    (inc2Sq (coordDiff (N := N) μ (circleP m a b)) (coordStep μ) +
        inc2Sq (coordDiff (N := N) μ (circleQ m a b)) (coordStep μ) =
      (a ^ 2 + b ^ 2) * latMomentumSq (N μ) m ^ 3 * (Fintype.card (Site4D N) : ℝ)) := by
  have hcs : circleSin m (1 : ZMod (N μ)) ^ 2 + circleCos m (1 : ZMod (N μ)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  obtain ⟨hP1, hP2, hP3⟩ := coordDiff_sums_of_steps (N := N) μ
    (circleP_step m a b) (circleP_step m _ _) (circleP_step m _ _)
  obtain ⟨hQ1, hQ2, hQ3⟩ := coordDiff_sums_of_steps (N := N) μ
    (circleQ_step m a b) (circleQ_step m _ _) (circleQ_step m _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hP1, hQ1, sum_circleP_sq_add_sum_circleQ_sq, turn_norm _ _ _ _ hcs]
    unfold latMomentumSq
    ring
  · rw [hP2, hQ2, sum_circleP_sq_add_sum_circleQ_sq, turn_norm _ _ _ _ hcs,
      turn_norm _ _ _ _ hcs]
    unfold latMomentumSq
    ring
  · rw [hP3, hQ3, sum_circleP_sq_add_sum_circleQ_sq, turn_norm _ _ _ _ hcs,
      turn_norm _ _ _ _ hcs, turn_norm _ _ _ _ hcs]
    unfold latMomentumSq
    ring

/-! ## Section 4 (`LSW4`). The longitudinal stiffness at every momentum -/

/-- **`LSW4` (`pair_combine`).** From the transversality at the second order on the two
    profiles of a pair, whose three sums add up to `σ V`, `σ² V`, `σ³ V`:
    `σ |T + κ σ| ≤ (1/8) M σ³`. -/
theorem pair_combine {T κ M σ V SP SQ IP IQ JP JQ : ℝ} (hV : 0 < V) (hσ : 0 ≤ σ)
    (hP : |T * SP + κ * IP| ≤ 1 / 8 * (M * JP)) (hQ : |T * SQ + κ * IQ| ≤ 1 / 8 * (M * JQ))
    (h1 : SP + SQ = σ * V) (h2 : IP + IQ = σ ^ 2 * V) (h3 : JP + JQ = σ ^ 3 * V) :
    σ * |T + κ * σ| ≤ 1 / 8 * (M * σ ^ 3) := by
  have hsum : |T * (σ * V) + κ * (σ ^ 2 * V)| ≤ 1 / 8 * (M * (σ ^ 3 * V)) := by
    have e : T * (σ * V) + κ * (σ ^ 2 * V) = (T * SP + κ * IP) + (T * SQ + κ * IQ) := by
      rw [← h1, ← h2]
      ring
    rw [e, ← h3]
    calc |(T * SP + κ * IP) + (T * SQ + κ * IQ)|
        ≤ |T * SP + κ * IP| + |T * SQ + κ * IQ| := abs_add_le _ _
      _ ≤ 1 / 8 * (M * JP) + 1 / 8 * (M * JQ) := add_le_add hP hQ
      _ = 1 / 8 * (M * (JP + JQ)) := by ring
  have e2 : T * (σ * V) + κ * (σ ^ 2 * V) = (σ * V) * (T + κ * σ) := by ring
  rw [e2, abs_mul, abs_of_nonneg (mul_nonneg hσ hV.le)] at hsum
  have h : (σ * |T + κ * σ|) * V ≤ (1 / 8 * (M * σ ^ 3)) * V := by
    calc (σ * |T + κ * σ|) * V = σ * V * |T + κ * σ| := by ring
      _ ≤ 1 / 8 * (M * (σ ^ 3 * V)) := hsum
      _ = (1 / 8 * (M * σ ^ 3)) * V := by ring
  exact le_of_mul_le_mul_right h hV

/-- **`LSW4` (`latMomentumSq_nonneg`).** The squared lattice momentum is not negative. -/
theorem latMomentumSq_nonneg (n : ℕ) (m : ℤ) : 0 ≤ latMomentumSq n m := by
  unfold latMomentumSq circleCos
  linarith [Real.cos_le_one (circlePhase m (1 : ZMod n))]

/-- **`LSW4` (`latMomentumSq_mul_abs_total_add_longitudinalStiffness_le`).** THE LONGITUDINAL
    STIFFNESS AT EVERY MOMENTUM OF ITS OWN COORDINATE: with `σ` the squared lattice momentum of
    the wave of the integer momentum `m` along `μ`, `T` the total of the kernel of the
    direction `μ` and `M₄` its fourth moment along `μ`: `σ |T + κ_μμ σ| ≤ (1/8) M₄ σ³`. -/
theorem latMomentumSq_mul_abs_total_add_longitudinalStiffness_le
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (m : ℤ) :
    latMomentumSq (Nc μ) m *
        |(∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z) +
          stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ μ * latMomentumSq (Nc μ) m| ≤
      1 / 8 * (fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ *
        latMomentumSq (Nc μ) m ^ 3) := by
  obtain ⟨h1, h2, h3⟩ := sums_coordDiff_circlePair (N := Nc) μ m 1 0
  have hV : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact pair_combine hV (latMomentumSq_nonneg (Nc μ) m)
    (abs_total_add_longitudinalStiffness_le G hNf hs hs_conj a β R μ (circleP m 1 0))
    (abs_total_add_longitudinalStiffness_le G hNf hs hs_conj a β R μ (circleQ m 1 0))
    (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring)

/-! ## Section 5 (`LSW5`). The lowest mode -/

/-- **`LSW5` (`centredCoord_one`).** On a circle of at least two sites the centred coordinate
    of one step is `1`. -/
theorem centredCoord_one {n : ℕ} (hn : 2 ≤ n) : centredCoord (1 : ZMod n) = 1 := by
  unfold centredCoord
  have h := ZMod.valMinAbs_natCast_of_le_half (n := n) (a := 1) (by omega)
  rw [Nat.cast_one] at h
  rw [h]
  norm_num

/-- **`LSW5` (`latMomentumSq_one_eq`).** The squared lattice momentum of the lowest mode of a
    circle of `n ≥ 2` sites is `4 sin² (π / n)`. -/
theorem latMomentumSq_one_eq {n : ℕ} (hn : 2 ≤ n) :
    latMomentumSq n 1 = 4 * Real.sin (Real.pi / (n : ℝ)) ^ 2 := by
  unfold latMomentumSq circleCos circlePhase
  rw [centredCoord_one hn]
  have h : 2 * Real.pi * ((1 : ℤ) : ℝ) * 1 / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) := by
    push_cast
    ring
  rw [h, Real.cos_two_mul]
  have h2 := Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))
  linarith

/-- **`LSW5` (`sixteen_div_sq_le_latMomentumSq_one`).** The squared lattice momentum of the
    lowest mode is at least `16 / n²`. -/
theorem sixteen_div_sq_le_latMomentumSq_one {n : ℕ} (hn : 2 ≤ n) :
    16 / (n : ℝ) ^ 2 ≤ latMomentumSq n 1 := by
  rw [latMomentumSq_one_eq hn]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 ≤ Real.pi / (n : ℝ) := div_nonneg Real.pi_pos.le hn0.le
  have hx1 : Real.pi / (n : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn2
  have hj := Real.mul_le_sin hx0 hx1
  have e : 2 / Real.pi * (Real.pi / (n : ℝ)) = 2 / (n : ℝ) := by
    field_simp
  rw [e] at hj
  have h2 : (0 : ℝ) ≤ 2 / (n : ℝ) := div_nonneg (by norm_num) hn0.le
  have hsq := mul_self_le_mul_self h2 hj
  have e2 : 16 / (n : ℝ) ^ 2 = 4 * (2 / (n : ℝ) * (2 / (n : ℝ))) := by
    field_simp
    ring
  rw [e2, pow_two]
  linarith

/-- **`LSW5` (`latMomentumSq_one_le`).** The squared lattice momentum of the lowest mode is at
    most `(2π / n)²`. -/
theorem latMomentumSq_one_le {n : ℕ} (hn : 2 ≤ n) :
    latMomentumSq n 1 ≤ (2 * Real.pi / (n : ℝ)) ^ 2 := by
  unfold latMomentumSq circleCos circlePhase
  rw [centredCoord_one hn]
  have h : 2 * Real.pi * ((1 : ℤ) : ℝ) * 1 / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by
    push_cast
    ring
  rw [h]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / (n : ℝ))
  linarith

/-- **`LSW5` (`fourthMoment_nonneg`).** The fourth moment of a kernel is not negative. -/
theorem fourthMoment_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (μ ν : Fin 4) : 0 ≤ fourthMoment (N := N) q μ ν := by
  unfold fourthMoment
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (abs_nonneg _) (by positivity)

/-- **`LSW5` (`abs_le_of_mode`).** From `σ |T + κ σ| ≤ (1/8) M σ³` at a momentum with
    `0 < lo ≤ σ ≤ hi` and `M ≥ 0`: `|κ| ≤ |T| / lo + (1/8) M hi`. -/
theorem abs_le_of_mode {T κ M σ lo hi : ℝ} (hM : 0 ≤ M) (hlo : 0 < lo) (h1 : lo ≤ σ)
    (h2 : σ ≤ hi) (h : σ * |T + κ * σ| ≤ 1 / 8 * (M * σ ^ 3)) :
    |κ| ≤ |T| / lo + 1 / 8 * M * hi := by
  have hσ : 0 < σ := lt_of_lt_of_le hlo h1
  have h' : |T + κ * σ| ≤ 1 / 8 * (M * σ ^ 2) := by
    have h0 : σ * |T + κ * σ| ≤ σ * (1 / 8 * (M * σ ^ 2)) := by
      calc σ * |T + κ * σ| ≤ 1 / 8 * (M * σ ^ 3) := h
        _ = σ * (1 / 8 * (M * σ ^ 2)) := by ring
    exact le_of_mul_le_mul_left h0 hσ
  have h3 : |κ| * σ ≤ |T| + 1 / 8 * (M * σ ^ 2) := by
    have e : κ * σ = (T + κ * σ) - T := by ring
    have h4 := abs_sub (T + κ * σ) T
    rw [← e, abs_mul, abs_of_pos hσ] at h4
    linarith
  have h5 : |κ| ≤ |T| / σ + 1 / 8 * M * σ := by
    have h6 : |κ| * σ ≤ (|T| / σ + 1 / 8 * M * σ) * σ := by
      have e : (|T| / σ + 1 / 8 * M * σ) * σ = |T| + 1 / 8 * (M * σ ^ 2) := by
        rw [add_mul, div_mul_cancel₀ _ hσ.ne']
        ring
      rw [e]
      exact h3
    exact le_of_mul_le_mul_right h6 hσ
  have h7 : |T| / σ ≤ |T| / lo := div_le_div_of_nonneg_left (abs_nonneg T) hlo h1
  have h8 : 1 / 8 * M * σ ≤ 1 / 8 * M * hi :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **`LSW5` (`abs_longitudinalStiffness_le_lowestMode`).** THE LONGITUDINAL STIFFNESS ON THE
    LOWEST MODE: on a torus whose side along `μ` is `n ≥ 2`,
    `|κ_μμ| ≤ |T| n² / 16 + (π² / 2) M₄ / n²`. -/
theorem abs_longitudinalStiffness_le_lowestMode
    (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ) (R : OneParamRegular G s)
    (μ : Fin 4) (hn : 2 ≤ Nc μ) :
    |stiffnessCoeff (N := Nc) (hessKernel G a β Nf R) μ μ| ≤
      |∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z| * (Nc μ : ℝ) ^ 2 / 16 +
        Real.pi ^ 2 / 2 * fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ /
          (Nc μ : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < (Nc μ : ℝ) := by exact_mod_cast (by omega : 0 < Nc μ)
  have hlo : (0 : ℝ) < 16 / (Nc μ : ℝ) ^ 2 := by positivity
  have h := abs_le_of_mode (fourthMoment_nonneg (hessKernel G a β Nf R) μ μ) hlo
    (sixteen_div_sq_le_latMomentumSq_one hn) (latMomentumSq_one_le hn)
    (latMomentumSq_mul_abs_total_add_longitudinalStiffness_le G hNf hs hs_conj a β R μ 1)
  have e1 : |∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z| /
      (16 / (Nc μ : ℝ) ^ 2) =
      |∑ z : Site4D Nc, dirKernel (hessKernel G a β Nf R) μ z| * (Nc μ : ℝ) ^ 2 / 16 := by
    field_simp
  have e2 : 1 / 8 * fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ *
      (2 * Real.pi / (Nc μ : ℝ)) ^ 2 =
      Real.pi ^ 2 / 2 * fourthMoment (N := Nc) (hessKernel G a β Nf R) μ μ /
        (Nc μ : ℝ) ^ 2 := by
    field_simp
    ring
  rw [e1, e2] at h
  exact h

/-- **`LSW5` (`abs_longitudinalStiffness_le_lowestMode_simpleGroup`).** The bound of the
    longitudinal stiffness on the lowest mode on every simple group of the target, along every
    tangent vector. -/
theorem abs_longitudinalStiffness_le_lowestMode_simpleGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L)
    (μ : Fin 4) (hn : 2 ≤ Nc μ) :
    |stiffnessCoeff (N := Nc)
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ μ| ≤
      |∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z| *
          (Nc μ : ℝ) ^ 2 / 16 +
        Real.pi ^ 2 / 2 * fourthMoment (N := Nc)
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ μ /
          (Nc μ : ℝ) ^ 2 :=
  abs_longitudinalStiffness_le_lowestMode (carrierRange L) hNf (continuous_matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) a β
    (simpleGroupOneParamRegular L X) μ hn

/-- **`LSW5` (`abs_longitudinalStiffness_le_lowestMode_closedForm`).** THE LONGITUDINAL
    STIFFNESS OF THE INTEGRATED SLICE AT THE FIRST RUNG, ON THE LOWEST MODE, with the fourth
    moment in closed form: `|κ_μμ| ≤ |T| n² / 16 + (π² / 2) hessMomentBound / n²` on every
    doubled torus whose side along `μ` is `n ≥ 2`. -/
theorem abs_longitudinalStiffness_le_lowestMode_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) (_hn : 2 ≤ Nc μ) {β : ℝ}
        (_hβ : β_sh ≤ β) (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L),
        |stiffnessCoeff (N := Nc)
              (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) μ μ| ≤
          |∑ z : Site4D Nc, dirKernel
              (hessKernel (carrierRange L) (a_ker * β) β Nf
                (simpleGroupOneParamRegular L X)) μ z| * (Nc μ : ℝ) ^ 2 / 16 +
            Real.pi ^ 2 / 2 *
              hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
                (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
                (∑ z : Site4D Nc, centredNorm z ^ 4) / (Nc μ : ℝ) ^ 2 := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ hn β hβ hβc X
  have h1 := abs_longitudinalStiffness_le_lowestMode_simpleGroup L hNf (a_ker * β) β X μ hn
  have h2 := fourthMoment_le_sum_centredNorm (N := Nc)
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ μ
  have h3 := hmom hNf μ hβ hβc X 4 (by norm_num)
  have hn0 : (0 : ℝ) < (Nc μ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Nc μ : ℝ) := by exact_mod_cast (by omega : 0 < Nc μ)
    positivity
  have h4 : Real.pi ^ 2 / 2 * fourthMoment (N := Nc)
      (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ μ /
        (Nc μ : ℝ) ^ 2 ≤
      Real.pi ^ 2 / 2 *
        hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
          (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
          (∑ z : Site4D Nc, centredNorm z ^ 4) / (Nc μ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)) hn0.le
  linarith

end

end Aperanton.LongitudinalStiffnessOnWavesOfItsOwnCoordinateAndTheLowestMode4D
