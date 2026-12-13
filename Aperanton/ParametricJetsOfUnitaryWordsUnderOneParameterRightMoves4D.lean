/-
  Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D
  A calculus of two derivatives for the words of the lattice under a one-parameter right move
  of the fine field: plaquettes, stapled paths and the kernel's words, Wilson's action, the
  action of a coarse link and the logarithm of the normalisation of its kernel, each with two
  derivative curves that are continuous in the fine field and bounded uniformly.
-/
import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
import Aperanton.KillingBasisForceIdentity4D

set_option linter.style.header false

/-!
# Two derivatives of the lattice's words under a one-parameter right move

## What it binds

A continuous unitary representation (`ContUnitaryRep`) and its character (`charPlaq`), the right
move of a fine field by a field of turns (`configRightMul`), the words of the block kernel
(`condStepHol`, `fwdTransPath`, `stapledPathHolonomy`), the plaquette (`plaquetteHolonomy4D`),
Wilson's action (`wilsonAction4D`), the action of a coarse link (`stapledLinkAct`) and the
normalisation of its kernel (`stapledLinkNorm`), the Frobenius norm (`frobNorm`), the Haar
probability measure (`probHaar`).

## What it proves

* `PScalarJet`: a real function of a parameter and of a real variable with two derivative
  curves in the variable, the three jointly continuous, bounded by three constants; closed under
  sums, real multiples, a change of the parameter (`PScalarJet.add`, `.sum`, `.const_mul`,
  `.neg`, `.comp`, `.mono`).
* `PScalarJet.log_integral_exp`: THE LOGARITHM OF AN INTEGRAL OF EXPONENTIALS. FROM a jet `h` over
  `P × X` with the bounds `c₀, c₁, c₂`, `X` compact with a probability measure: the function
  `log ∫ exp(h(p, v)) dv` is a jet over `P` with the bounds `c₀, c₁, c₂ + 2 c₁²`.
* `PJet`: a curve of group elements over a parameter whose matrix has two derivative curves,
  entry by entry, jointly continuous, of Frobenius norms at most `t` and `t²`; closed under
  products (the bounds add), inverses, a change of the parameter (`PJet.mul`, `.inv`, `.comp`,
  `.mono`); a constant has the bound `0` (`pJet_const`) and a one-parameter subgroup with the
  matrix generator `y` the bound `‖y‖` (`pJet_oneParam`).
* `PJet.pScalarJet_charPlaq`: the character along a `PJet` is a `PScalarJet` with the bounds
  `‖1‖², ‖1‖ t, ‖1‖ t²`.
* THE WORDS UNDER A RIGHT MOVE BY A ONE-PARAMETER FIELD OF TURNS with the matrix generators `Y`:
  a link, a conditional step, a transport, a stapled path, the kernel's word with a moving
  coarse factor and with a free coarse value, a plaquette (`pJet_link`, `pJet_condStepHol`,
  `pJet_fwdTransPath`, `pJet_stapledPathHolonomy`, `pJet_stapledWord`, `pJet_stapledWord_free`,
  `pJet_plaquetteHolonomy4D`), with the sizes `fwdTurnSize`, `pathTurnSize`, `plaqTurnSize` (the
  sums of the norms of the generators of the links the word reads).
* `pScalarJet_wilsonAction4D`, `pScalarJet_stapledLinkAct_moving`,
  `pScalarJet_stapledLinkAct_free`, `pScalarJet_log_stapledLinkNorm`: WILSON'S ACTION, THE ACTION
  OF A COARSE LINK with a coarse value moved along a one-parameter subgroup, the action as a
  function of a free coarse value, and THE LOGARITHM OF THE NORMALISATION OF THE LINK KERNEL,
  along the right move, each as a `PScalarJet` over the fine field with explicit bounds.

## How it meets the other roots

Root 1017 holds the same words under a right move in the calculus of paired differences
(`PairClose`); this module holds them in the calculus of two derivatives. Root 1207 asks, for
the form of the integrated slice in the words of a lift, the two joint derivatives of the fibre
potential along the lift with their continuity and their bounds: the potential is Wilson's
action, the actions of the coarse links and the logarithms of the normalisations, and the four
last statements here are those three along a right move.

## Its strength

The bounds are uniform in the fine field, in the parameter of the move and in the coarse
values; they are sums of the norms of the generators the words read and carry no smallness.

## The domain of the theorems

Every group with a continuous unitary representation; every one-parameter family of turn fields
whose matrices are the exponentials of a field of matrices; for the normalisation, a compact
second countable group with its Haar probability measure.
-/

set_option autoImplicit false

namespace Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.KillingBasisForceIdentity4D

noncomputable section

/-! ## Section 1 (`PJ1`). Real functions with two derivative curves over a parameter -/

/-- **`PJ1` (`PScalarJet`).** A real function of a parameter `p` and a real variable with two
    derivative curves in the variable; the function and the two curves are jointly continuous
    and bounded by `c₀`, `c₁`, `c₂`. -/
def PScalarJet {P : Type*} [TopologicalSpace P] (f : P → ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop :=
  ∃ f₁ f₂ : P → ℝ → ℝ,
    (∀ p ε, HasDerivAt (f p) (f₁ p ε) ε) ∧ (∀ p ε, HasDerivAt (f₁ p) (f₂ p ε) ε) ∧
    Continuous (fun q : P × ℝ ↦ f q.1 q.2) ∧ Continuous (fun q : P × ℝ ↦ f₁ q.1 q.2) ∧
    Continuous (fun q : P × ℝ ↦ f₂ q.1 q.2) ∧
    (∀ p ε, |f p ε| ≤ c₀) ∧ (∀ p ε, |f₁ p ε| ≤ c₁) ∧ (∀ p ε, |f₂ p ε| ≤ c₂)

/-- **`PJ1` (`pScalarJet_const`).** A continuous bounded function of the parameter alone. -/
theorem pScalarJet_const {P : Type*} [TopologicalSpace P] (c : P → ℝ) (hc : Continuous c)
    {c₀ : ℝ} (hb : ∀ p, |c p| ≤ c₀) : PScalarJet (fun p _ ↦ c p) c₀ 0 0 :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun p ε ↦ hasDerivAt_const ε (c p),
    fun _ ε ↦ hasDerivAt_const ε 0, hc.comp continuous_fst, continuous_const, continuous_const,
    fun p _ ↦ hb p, fun _ _ ↦ abs_zero.le, fun _ _ ↦ abs_zero.le⟩

/-- **`PJ1` (`PScalarJet.add`).** The sum of two jets; the bounds add. -/
theorem PScalarJet.add {P : Type*} [TopologicalSpace P] {f g : P → ℝ → ℝ}
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hf : PScalarJet f a₀ a₁ a₂) (hg : PScalarJet g b₀ b₁ b₂) :
    PScalarJet (fun p ε ↦ f p ε + g p ε) (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  obtain ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, bf, bf1, bf2⟩ := hf
  obtain ⟨g₁, g₂, hg1, hg2, cg, cg1, cg2, bg, bg1, bg2⟩ := hg
  exact ⟨fun p ε ↦ f₁ p ε + g₁ p ε, fun p ε ↦ f₂ p ε + g₂ p ε,
    fun p ε ↦ (hf1 p ε).add (hg1 p ε), fun p ε ↦ (hf2 p ε).add (hg2 p ε),
    cf.add cg, cf1.add cg1, cf2.add cg2,
    fun p ε ↦ (abs_add_le _ _).trans (add_le_add (bf p ε) (bg p ε)),
    fun p ε ↦ (abs_add_le _ _).trans (add_le_add (bf1 p ε) (bg1 p ε)),
    fun p ε ↦ (abs_add_le _ _).trans (add_le_add (bf2 p ε) (bg2 p ε))⟩

/-- **`PJ1` (`PScalarJet.const_mul`).** A real multiple of a jet. -/
theorem PScalarJet.const_mul {P : Type*} [TopologicalSpace P] {f : P → ℝ → ℝ}
    {a₀ a₁ a₂ : ℝ} (c : ℝ) (hf : PScalarJet f a₀ a₁ a₂) :
    PScalarJet (fun p ε ↦ c * f p ε) (|c| * a₀) (|c| * a₁) (|c| * a₂) := by
  obtain ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, bf, bf1, bf2⟩ := hf
  have hb : ∀ {x a : ℝ}, |x| ≤ a → |c * x| ≤ |c| * a := fun {x a} h ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg c)
  exact ⟨fun p ε ↦ c * f₁ p ε, fun p ε ↦ c * f₂ p ε,
    fun p ε ↦ (hf1 p ε).const_mul c, fun p ε ↦ (hf2 p ε).const_mul c,
    continuous_const.mul cf, continuous_const.mul cf1, continuous_const.mul cf2,
    fun p ε ↦ hb (bf p ε), fun p ε ↦ hb (bf1 p ε), fun p ε ↦ hb (bf2 p ε)⟩

/-- **`PJ1` (`PScalarJet.neg`).** The negative of a jet. -/
theorem PScalarJet.neg {P : Type*} [TopologicalSpace P] {f : P → ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hf : PScalarJet f a₀ a₁ a₂) : PScalarJet (fun p ε ↦ -f p ε) a₀ a₁ a₂ := by
  obtain ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, bf, bf1, bf2⟩ := hf
  exact ⟨fun p ε ↦ -f₁ p ε, fun p ε ↦ -f₂ p ε, fun p ε ↦ (hf1 p ε).neg,
    fun p ε ↦ (hf2 p ε).neg, cf.neg, cf1.neg, cf2.neg,
    fun p ε ↦ (abs_neg _).le.trans (bf p ε), fun p ε ↦ (abs_neg _).le.trans (bf1 p ε),
    fun p ε ↦ (abs_neg _).le.trans (bf2 p ε)⟩

/-- **`PJ1` (`PScalarJet.mono`).** The bounds of a jet may be enlarged. -/
theorem PScalarJet.mono {P : Type*} [TopologicalSpace P] {f : P → ℝ → ℝ}
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hf : PScalarJet f a₀ a₁ a₂) (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁)
    (h2 : a₂ ≤ b₂) : PScalarJet f b₀ b₁ b₂ := by
  obtain ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, bf, bf1, bf2⟩ := hf
  exact ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, fun p ε ↦ (bf p ε).trans h0,
    fun p ε ↦ (bf1 p ε).trans h1, fun p ε ↦ (bf2 p ε).trans h2⟩

/-- **`PJ1` (`PScalarJet.comp`).** A jet read through a continuous map of the parameters. -/
theorem PScalarJet.comp {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {f : P → ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : PScalarJet f a₀ a₁ a₂) (g : Q → P)
    (hg : Continuous g) : PScalarJet (fun q ε ↦ f (g q) ε) a₀ a₁ a₂ := by
  obtain ⟨f₁, f₂, hf1, hf2, cf, cf1, cf2, bf, bf1, bf2⟩ := hf
  have hgq : Continuous (fun q : Q × ℝ ↦ ((g q.1, q.2) : P × ℝ)) :=
    (hg.comp continuous_fst).prodMk continuous_snd
  exact ⟨fun q ε ↦ f₁ (g q) ε, fun q ε ↦ f₂ (g q) ε, fun q ε ↦ hf1 (g q) ε,
    fun q ε ↦ hf2 (g q) ε, cf.comp hgq, cf1.comp hgq, cf2.comp hgq,
    fun q ε ↦ bf (g q) ε, fun q ε ↦ bf1 (g q) ε, fun q ε ↦ bf2 (g q) ε⟩

/-- **`PJ1` (`PScalarJet.sum`).** A finite sum of jets; the bounds are summed. -/
theorem PScalarJet.sum {P ι : Type*} [TopologicalSpace P] (s : Finset ι)
    {f : ι → P → ℝ → ℝ} {a₀ a₁ a₂ : ι → ℝ}
    (h : ∀ i ∈ s, PScalarJet (f i) (a₀ i) (a₁ i) (a₂ i)) :
    PScalarJet (fun p ε ↦ ∑ i ∈ s, f i p ε) (∑ i ∈ s, a₀ i) (∑ i ∈ s, a₁ i)
      (∑ i ∈ s, a₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact pScalarJet_const (fun _ ↦ (0 : ℝ)) continuous_const (fun _ ↦ abs_zero.le)
  | @insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1

/-! ## Section 2 (`PJ2`). The logarithm of an integral of exponentials -/

/-- **`PJ2` (`PScalarJet.log_integral_exp`).** THE LOGARITHM OF AN INTEGRAL OF EXPONENTIALS.
    FROM a jet `h` over `P × X` with the bounds `c₀, c₁, c₂`, for a compact space `X` with a
    probability measure: `(p, ε) ↦ log ∫ exp (h (p, v) ε) dv` is a jet over `P` with the bounds
    `c₀, c₁, c₂ + 2 c₁²`. -/
theorem PScalarJet.log_integral_exp {P X : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h : P × X → ℝ → ℝ} {c₀ c₁ c₂ : ℝ} (hh : PScalarJet h c₀ c₁ c₂) :
    PScalarJet (fun (p : P) (ε : ℝ) ↦ Real.log (∫ v, Real.exp (h (p, v) ε) ∂μ)) c₀ c₁
      (c₂ + 2 * c₁ ^ 2) := by
  obtain ⟨h₁, h₂, d1, d2, ch, ch1, ch2, b0, b1, b2⟩ := hh
  -- the two maps of the variables
  have hv : ∀ (p : P) (ε : ℝ), Continuous (fun v : X ↦ (((p, v), ε) : (P × X) × ℝ)) :=
    fun p ε ↦ (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hx : ∀ v : X, Continuous (fun q : P × ℝ ↦ (((q.1, v), q.2) : (P × X) × ℝ)) :=
    fun v ↦ (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  -- continuity of the three integrands in the integration variable
  have cE : ∀ (p : P) (ε : ℝ), Continuous (fun v : X ↦ Real.exp (h (p, v) ε)) :=
    fun p ε ↦ Real.continuous_exp.comp (ch.comp (hv p ε))
  have cE1 : ∀ (p : P) (ε : ℝ),
      Continuous (fun v : X ↦ Real.exp (h (p, v) ε) * h₁ (p, v) ε) :=
    fun p ε ↦ (cE p ε).mul (ch1.comp (hv p ε))
  have cE2 : ∀ (p : P) (ε : ℝ), Continuous (fun v : X ↦
      Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
        Real.exp (h (p, v) ε) * h₂ (p, v) ε) :=
    fun p ε ↦ ((cE1 p ε).mul (ch1.comp (hv p ε))).add ((cE p ε).mul (ch2.comp (hv p ε)))
  -- continuity of the three integrands in the parameter and the variable
  have jE : ∀ v : X, Continuous (fun q : P × ℝ ↦ Real.exp (h (q.1, v) q.2)) :=
    fun v ↦ Real.continuous_exp.comp (ch.comp (hx v))
  have jE1 : ∀ v : X,
      Continuous (fun q : P × ℝ ↦ Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2) :=
    fun v ↦ (jE v).mul (ch1.comp (hx v))
  have jE2 : ∀ v : X, Continuous (fun q : P × ℝ ↦
      Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2 * h₁ (q.1, v) q.2 +
        Real.exp (h (q.1, v) q.2) * h₂ (q.1, v) q.2) :=
    fun v ↦ ((jE1 v).mul (ch1.comp (hx v))).add ((jE v).mul (ch2.comp (hx v)))
  -- the pointwise bounds
  have hc1 : ∀ (p : P) (v : X) (ε : ℝ), 0 ≤ c₁ := fun p v ε ↦
    (abs_nonneg _).trans (b1 (p, v) ε)
  have hc2 : ∀ (p : P) (v : X) (ε : ℝ), 0 ≤ c₂ := fun p v ε ↦
    (abs_nonneg _).trans (b2 (p, v) ε)
  have eE : ∀ (p : P) (v : X) (ε : ℝ), Real.exp (h (p, v) ε) ≤ Real.exp c₀ := fun p v ε ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans (b0 (p, v) ε))
  have bE : ∀ (p : P) (ε : ℝ) (v : X), ‖Real.exp (h (p, v) ε)‖ ≤ Real.exp c₀ := by
    intro p ε v
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact eE p v ε
  have pE1 : ∀ (p : P) (ε : ℝ) (v : X),
      |Real.exp (h (p, v) ε) * h₁ (p, v) ε| ≤ c₁ * Real.exp (h (p, v) ε) := by
    intro p ε v
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (b1 (p, v) ε) (Real.exp_pos _).le
  have pE2 : ∀ (p : P) (ε : ℝ) (v : X),
      |Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε| ≤
        (c₁ * c₁ + c₂) * Real.exp (h (p, v) ε) := by
    intro p ε v
    have he := (Real.exp_pos (h (p, v) ε)).le
    have h11 : |h₁ (p, v) ε| * |h₁ (p, v) ε| ≤ c₁ * c₁ :=
      mul_le_mul (b1 (p, v) ε) (b1 (p, v) ε) (abs_nonneg _) (hc1 p v ε)
    have ha : |Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε| =
        Real.exp (h (p, v) ε) * (|h₁ (p, v) ε| * |h₁ (p, v) ε|) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    have hb : |Real.exp (h (p, v) ε) * h₂ (p, v) ε| =
        Real.exp (h (p, v) ε) * |h₂ (p, v) ε| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left h11 he
    have h2 := mul_le_mul_of_nonneg_left (b2 (p, v) ε) he
    calc |Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
            Real.exp (h (p, v) ε) * h₂ (p, v) ε|
        ≤ |Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε| +
            |Real.exp (h (p, v) ε) * h₂ (p, v) ε| := abs_add_le _ _
      _ = Real.exp (h (p, v) ε) * (|h₁ (p, v) ε| * |h₁ (p, v) ε|) +
            Real.exp (h (p, v) ε) * |h₂ (p, v) ε| := by rw [ha, hb]
      _ ≤ Real.exp (h (p, v) ε) * (c₁ * c₁) + Real.exp (h (p, v) ε) * c₂ := add_le_add h1 h2
      _ = (c₁ * c₁ + c₂) * Real.exp (h (p, v) ε) := by ring
  have bE1 : ∀ (p : P) (ε : ℝ) (v : X),
      ‖Real.exp (h (p, v) ε) * h₁ (p, v) ε‖ ≤ c₁ * Real.exp c₀ := by
    intro p ε v
    rw [Real.norm_eq_abs]
    exact (pE1 p ε v).trans (mul_le_mul_of_nonneg_left (eE p v ε) (hc1 p v ε))
  have bE2 : ∀ (p : P) (ε : ℝ) (v : X),
      ‖Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε‖ ≤ (c₁ * c₁ + c₂) * Real.exp c₀ := by
    intro p ε v
    rw [Real.norm_eq_abs]
    exact (pE2 p ε v).trans (mul_le_mul_of_nonneg_left (eE p v ε)
      (add_nonneg (mul_nonneg (hc1 p v ε) (hc1 p v ε)) (hc2 p v ε)))
  -- integrability
  have iE : ∀ (p : P) (ε : ℝ), Integrable (fun v : X ↦ Real.exp (h (p, v) ε)) μ :=
    fun p ε ↦ (cE p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iE1 : ∀ (p : P) (ε : ℝ),
      Integrable (fun v : X ↦ Real.exp (h (p, v) ε) * h₁ (p, v) ε) μ :=
    fun p ε ↦ (cE1 p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iE2 : ∀ (p : P) (ε : ℝ), Integrable (fun v : X ↦
      Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
        Real.exp (h (p, v) ε) * h₂ (p, v) ε) μ :=
    fun p ε ↦ (cE2 p ε).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the derivatives of the integrals
  have hN : ∀ (p : P) (ε : ℝ), HasDerivAt (fun e : ℝ ↦ ∫ v, Real.exp (h (p, v) e) ∂μ)
      (∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) ε := by
    intro p ε
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (e : ℝ) (v : X) ↦ Real.exp (h (p, v) e))
      (F' := fun (e : ℝ) (v : X) ↦ Real.exp (h (p, v) e) * h₁ (p, v) e)
      (x₀ := ε) (bound := fun _ ↦ c₁ * Real.exp c₀) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun e ↦ (cE p e).aestronglyMeasurable) (iE p ε)
      (cE1 p ε).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v e _ ↦ bE1 p e v) (integrable_const _)
      (Filter.Eventually.of_forall fun v e _ ↦ (d1 (p, v) e).exp)).2
  have hN1 : ∀ (p : P) (ε : ℝ),
      HasDerivAt (fun e : ℝ ↦ ∫ v, Real.exp (h (p, v) e) * h₁ (p, v) e ∂μ)
        (∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ) ε := by
    intro p ε
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (e : ℝ) (v : X) ↦ Real.exp (h (p, v) e) * h₁ (p, v) e)
      (F' := fun (e : ℝ) (v : X) ↦ Real.exp (h (p, v) e) * h₁ (p, v) e * h₁ (p, v) e +
        Real.exp (h (p, v) e) * h₂ (p, v) e)
      (x₀ := ε) (bound := fun _ ↦ (c₁ * c₁ + c₂) * Real.exp c₀) (s := Set.univ)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun e ↦ (cE1 p e).aestronglyMeasurable) (iE1 p ε)
      (cE2 p ε).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v e _ ↦ bE2 p e v) (integrable_const _)
      (Filter.Eventually.of_forall fun v e _ ↦ ((d1 (p, v) e).exp).mul (d2 (p, v) e))).2
  -- positivity and the bounds of the integrals
  have hpos : ∀ (p : P) (ε : ℝ), 0 < ∫ v, Real.exp (h (p, v) ε) ∂μ :=
    fun p ε ↦ integral_exp_pos (iE p ε)
  have hN1b : ∀ (p : P) (ε : ℝ), |∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ| ≤
      c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ := by
    intro p ε
    calc |∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ|
        ≤ ∫ v, |Real.exp (h (p, v) ε) * h₁ (p, v) ε| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ v, c₁ * Real.exp (h (p, v) ε) ∂μ :=
          integral_mono (iE1 p ε).abs ((iE p ε).const_mul c₁) (fun v ↦ pE1 p ε v)
      _ = c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ := integral_const_mul c₁ _
  have hN2b : ∀ (p : P) (ε : ℝ),
      |∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ| ≤
        (c₁ * c₁ + c₂) * ∫ v, Real.exp (h (p, v) ε) ∂μ := by
    intro p ε
    calc |∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
            Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ|
        ≤ ∫ v, |Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
            Real.exp (h (p, v) ε) * h₂ (p, v) ε| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ v, (c₁ * c₁ + c₂) * Real.exp (h (p, v) ε) ∂μ :=
          integral_mono (iE2 p ε).abs ((iE p ε).const_mul (c₁ * c₁ + c₂))
            (fun v ↦ pE2 p ε v)
      _ = (c₁ * c₁ + c₂) * ∫ v, Real.exp (h (p, v) ε) ∂μ := integral_const_mul _ _
  -- continuity of the three integrals in the parameter and the variable
  have cN : Continuous (fun q : P × ℝ ↦ ∫ v, Real.exp (h (q.1, v) q.2) ∂μ) :=
    continuous_of_dominated (F := fun (q : P × ℝ) (v : X) ↦ Real.exp (h (q.1, v) q.2))
      (bound := fun _ ↦ Real.exp c₀)
      (fun q ↦ (cE q.1 q.2).aestronglyMeasurable)
      (fun q ↦ Filter.Eventually.of_forall fun v ↦ bE q.1 q.2 v) (integrable_const _)
      (Filter.Eventually.of_forall fun v ↦ jE v)
  have cN1 : Continuous (fun q : P × ℝ ↦
      ∫ v, Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2 ∂μ) :=
    continuous_of_dominated
      (F := fun (q : P × ℝ) (v : X) ↦ Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2)
      (bound := fun _ ↦ c₁ * Real.exp c₀)
      (fun q ↦ (cE1 q.1 q.2).aestronglyMeasurable)
      (fun q ↦ Filter.Eventually.of_forall fun v ↦ bE1 q.1 q.2 v) (integrable_const _)
      (Filter.Eventually.of_forall fun v ↦ jE1 v)
  have cN2 : Continuous (fun q : P × ℝ ↦
      ∫ v, (Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2 * h₁ (q.1, v) q.2 +
        Real.exp (h (q.1, v) q.2) * h₂ (q.1, v) q.2) ∂μ) :=
    continuous_of_dominated
      (F := fun (q : P × ℝ) (v : X) ↦
        Real.exp (h (q.1, v) q.2) * h₁ (q.1, v) q.2 * h₁ (q.1, v) q.2 +
          Real.exp (h (q.1, v) q.2) * h₂ (q.1, v) q.2)
      (bound := fun _ ↦ (c₁ * c₁ + c₂) * Real.exp c₀)
      (fun q ↦ (cE2 q.1 q.2).aestronglyMeasurable)
      (fun q ↦ Filter.Eventually.of_forall fun v ↦ bE2 q.1 q.2 v) (integrable_const _)
      (Filter.Eventually.of_forall fun v ↦ jE2 v)
  refine ⟨fun p ε ↦ (∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) /
      ∫ v, Real.exp (h (p, v) ε) ∂μ,
    fun p ε ↦ ((∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ) * (∫ v, Real.exp (h (p, v) ε) ∂μ) -
        (∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) *
          ∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) /
      (∫ v, Real.exp (h (p, v) ε) ∂μ) ^ 2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε
    exact (hN p ε).log (hpos p ε).ne'
  · intro p ε
    exact (hN1 p ε).fun_div (hN p ε) (hpos p ε).ne'
  · exact cN.log fun q ↦ (hpos q.1 q.2).ne'
  · exact cN1.div cN fun q ↦ (hpos q.1 q.2).ne'
  · exact ((cN2.mul cN).sub (cN1.mul cN1)).div (cN.pow 2)
      fun q ↦ (pow_pos (hpos q.1 q.2) 2).ne'
  · intro p ε
    have hle : ∫ v, Real.exp (h (p, v) ε) ∂μ ≤ Real.exp c₀ := by
      have h1 := integral_mono (iE p ε) (integrable_const (Real.exp c₀))
        (fun v ↦ eE p v ε)
      have h2 : ∫ _ : X, Real.exp c₀ ∂μ = Real.exp c₀ := by simp
      rw [h2] at h1
      exact h1
    have hge : Real.exp (-c₀) ≤ ∫ v, Real.exp (h (p, v) ε) ∂μ := by
      have h1 := integral_mono (integrable_const (Real.exp (-c₀))) (iE p ε)
        (fun v ↦ Real.exp_le_exp.mpr
          ((neg_le_neg (b0 (p, v) ε)).trans (neg_abs_le (h (p, v) ε))))
      have h2 : ∫ _ : X, Real.exp (-c₀) ∂μ = Real.exp (-c₀) := by simp
      rw [h2] at h1
      exact h1
    exact abs_le.mpr ⟨(Real.le_log_iff_exp_le (hpos p ε)).mpr hge,
      (Real.log_le_iff_le_exp (hpos p ε)).mpr hle⟩
  · intro p ε
    rw [abs_div, abs_of_pos (hpos p ε), div_le_iff₀ (hpos p ε)]
    exact hN1b p ε
  · intro p ε
    have hp := hpos p ε
    have hA := hN2b p ε
    have hB := hN1b p ε
    rw [abs_div, abs_of_pos (pow_pos hp 2), div_le_iff₀ (pow_pos hp 2)]
    have h1 : |(∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ) * ∫ v, Real.exp (h (p, v) ε) ∂μ| =
        |∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
          Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ| * ∫ v, Real.exp (h (p, v) ε) ∂μ := by
      rw [abs_mul, abs_of_pos hp]
    have h3 : |∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ| *
          |∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ| ≤
        (c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ) * (c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ) :=
      mul_le_mul hB hB (abs_nonneg _) ((abs_nonneg _).trans hB)
    have h4 := mul_le_mul_of_nonneg_right hA hp.le
    calc |(∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
            Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ) * (∫ v, Real.exp (h (p, v) ε) ∂μ) -
          (∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) *
            ∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ|
        ≤ |(∫ v, (Real.exp (h (p, v) ε) * h₁ (p, v) ε * h₁ (p, v) ε +
              Real.exp (h (p, v) ε) * h₂ (p, v) ε) ∂μ) * ∫ v, Real.exp (h (p, v) ε) ∂μ| +
            |(∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ) *
              ∫ v, Real.exp (h (p, v) ε) * h₁ (p, v) ε ∂μ| := abs_sub _ _
      _ ≤ (c₁ * c₁ + c₂) * (∫ v, Real.exp (h (p, v) ε) ∂μ) *
              (∫ v, Real.exp (h (p, v) ε) ∂μ) +
            (c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ) * (c₁ * ∫ v, Real.exp (h (p, v) ε) ∂μ) := by
          rw [h1, abs_mul]
          exact add_le_add h4 h3
      _ = (c₂ + 2 * c₁ ^ 2) * (∫ v, Real.exp (h (p, v) ε) ∂μ) ^ 2 := by ring

/-! ## Section 3 (`PJ3`). Entries of products, adjoints and exponentials of matrix curves -/

/-- **`PJ3` (`hasDerivAt_mul_entry`).** The product rule entry by entry: FROM the derivatives of
    the entries of two matrix curves, the derivative of an entry of their product. -/
theorem hasDerivAt_mul_entry {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {A' B' : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hA : ∀ i j, HasDerivAt (fun e : ℝ ↦ A e i j) (A' i j) ε)
    (hB : ∀ i j, HasDerivAt (fun e : ℝ ↦ B e i j) (B' i j) ε) (i j : Fin d) :
    HasDerivAt (fun e : ℝ ↦ (A e * B e) i j) ((A' * B ε + A ε * B') i j) ε := by
  have h : HasDerivAt (fun e : ℝ ↦ ∑ k, A e i k * B e k j)
      (∑ k, (A' i k * B ε k j + A ε i k * B' k j)) ε :=
    HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have hf : (fun e : ℝ ↦ (A e * B e) i j) = fun e ↦ ∑ k, A e i k * B e k j := by
    funext e
    exact Matrix.mul_apply
  have hval : (A' * B ε + A ε * B') i j = ∑ k, (A' i k * B ε k j + A ε i k * B' k j) := by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [hf, hval]
  exact h

/-- **`PJ3` (`continuous_mul_entry`).** The entries of a product of two matrix-valued maps with
    continuous entries are continuous. -/
theorem continuous_mul_entry {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    {A B : Z → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i j, Continuous (fun q ↦ A q i j))
    (hB : ∀ i j, Continuous (fun q ↦ B q i j)) (i j : Fin d) :
    Continuous (fun q ↦ (A q * B q) i j) := by
  have h : Continuous (fun q ↦ ∑ k, A q i k * B q k j) :=
    continuous_finsetSum _ fun k _ ↦ (hA i k).mul (hB k j)
  have hf : (fun q ↦ (A q * B q) i j) = fun q ↦ ∑ k, A q i k * B q k j := by
    funext q
    exact Matrix.mul_apply
  rw [hf]
  exact h

/-- **`PJ3` (`hasDerivAt_re_trace_entry`).** The real trace of a matrix curve with differentiable
    entries has the real trace of the derivative as its derivative. -/
theorem hasDerivAt_re_trace_entry {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {M' : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hM : ∀ i j, HasDerivAt (fun e : ℝ ↦ M e i j) (M' i j) ε) :
    HasDerivAt (fun e : ℝ ↦ (Matrix.trace (M e)).re) ((Matrix.trace M').re) ε := by
  have h : HasDerivAt (fun e : ℝ ↦ ∑ i, M e i i) (∑ i, M' i i) ε :=
    HasDerivAt.fun_sum fun i _ ↦ hM i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε h

/-- **`PJ3` (`continuous_re_trace_entry`).** The real trace of a matrix-valued map with continuous
    entries is continuous. -/
theorem continuous_re_trace_entry {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    {M : Z → Matrix (Fin d) (Fin d) ℂ} (hM : ∀ i j, Continuous (fun q ↦ M q i j)) :
    Continuous (fun q ↦ (Matrix.trace (M q)).re) := by
  have h : Continuous (fun q ↦ ∑ i, M q i i) :=
    continuous_finsetSum _ fun i _ ↦ hM i i
  exact Complex.continuous_re.comp h

section ExpEntry

open scoped Matrix.Norms.Frobenius

private lemma hasDerivAt_exp_mul_entry_frob {d : ℕ} (y C : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (i j : Fin d) :
    HasDerivAt (fun e : ℝ ↦ (NormedSpace.exp (e • y) * C) i j)
      ((NormedSpace.exp (ε • y) * (y * C)) i j) ε := by
  let φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun B ↦ (B * C) i j
      map_add' := fun B B' ↦ by
        change ((B + B') * C) i j = (B * C) i j + (B' * C) i j
        rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c B ↦ by
        change ((c • B) * C) i j = c • (B * C) i j
        rw [Matrix.smul_mul, Matrix.smul_apply] }
  have h := (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivAt ε
    (hasDerivAt_exp_real_smul y ε)
  have hval : (NormedSpace.exp (ε • y) * y * C) i j =
      (NormedSpace.exp (ε • y) * (y * C)) i j := by
    rw [Matrix.mul_assoc]
  exact h.congr_deriv hval

end ExpEntry

/-- **`PJ3` (`hasDerivAt_exp_mul_entry`).** The entries of `e ↦ exp (e y) C` have the derivatives of
    the entries of `exp (ε y) (y C)`. -/
theorem hasDerivAt_exp_mul_entry {d : ℕ} (y C : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (i j : Fin d) :
    HasDerivAt (fun e : ℝ ↦ (NormedSpace.exp (e • y) * C) i j)
      ((NormedSpace.exp (ε • y) * (y * C)) i j) ε :=
  hasDerivAt_exp_mul_entry_frob y C ε i j

/-! ## Section 4 (`PJ4`). Curves of group elements with two derivative curves of the matrix -/

/-- **`PJ4` (`PJet`).** A curve of group elements over a parameter whose matrix has two
    derivative curves entry by entry; the matrix and the two curves are jointly continuous, and
    the curves have Frobenius norms at most `t` and `t²`. -/
def PJet {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {P : Type*} [TopologicalSpace P] (x : P → ℝ → G) (t : ℝ) : Prop :=
  ∃ m₁ m₂ : P → ℝ → Matrix (Fin d) (Fin d) ℂ,
    (∀ p ε i j, HasDerivAt (fun e : ℝ ↦ R.ρ (x p e) i j) (m₁ p ε i j) ε) ∧
    (∀ p ε i j, HasDerivAt (fun e : ℝ ↦ m₁ p e i j) (m₂ p ε i j) ε) ∧
    (∀ i j, Continuous (fun q : P × ℝ ↦ R.ρ (x q.1 q.2) i j)) ∧
    (∀ i j, Continuous (fun q : P × ℝ ↦ m₁ q.1 q.2 i j)) ∧
    (∀ i j, Continuous (fun q : P × ℝ ↦ m₂ q.1 q.2 i j)) ∧
    (∀ p ε, frobNorm (m₁ p ε) ≤ t) ∧ (∀ p ε, frobNorm (m₂ p ε) ≤ t ^ 2)

/-- **`PJ4` (`pJet_const`).** A continuous function of the parameter alone has the bound `0`. -/
theorem pJet_const {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {P : Type*} [TopologicalSpace P] (u : P → G)
    (hu : Continuous u) : PJet R (fun p _ ↦ u p) 0 := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε i j
    exact hasDerivAt_const ε _
  · intro p ε i j
    exact hasDerivAt_const ε _
  · intro i j
    exact (R.ρ_cont i j).comp (hu.comp continuous_fst)
  · intro i j
    exact continuous_const
  · intro i j
    exact continuous_const
  · intro p ε
    exact frobNorm_zero.le
  · intro p ε
    exact frobNorm_zero.le.trans (by norm_num)

/-- **`PJ4` (`PJet.mono`).** The bound of a curve may be enlarged. -/
theorem PJet.mono {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P : Type*} [TopologicalSpace P] {x : P → ℝ → G} {t t' : ℝ}
    (hx : PJet R x t) (ht : 0 ≤ t) (hle : t ≤ t') : PJet R x t' := by
  obtain ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, bx1, bx2⟩ := hx
  exact ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, fun p ε ↦ (bx1 p ε).trans hle,
    fun p ε ↦ (bx2 p ε).trans (pow_le_pow_left₀ ht hle 2)⟩

/-- **`PJ4` (`PJet.comp`).** A curve read through a continuous map of the parameters. -/
theorem PJet.comp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {x : P → ℝ → G} {t : ℝ} (hx : PJet R x t) (g : Q → P) (hg : Continuous g) :
    PJet R (fun q ε ↦ x (g q) ε) t := by
  obtain ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, bx1, bx2⟩ := hx
  have hgq : Continuous (fun q : Q × ℝ ↦ ((g q.1, q.2) : P × ℝ)) :=
    (hg.comp continuous_fst).prodMk continuous_snd
  exact ⟨fun q ε ↦ x₁ (g q) ε, fun q ε ↦ x₂ (g q) ε, fun q ε i j ↦ hx1 (g q) ε i j,
    fun q ε i j ↦ hx2 (g q) ε i j, fun i j ↦ (cx i j).comp hgq, fun i j ↦ (cx1 i j).comp hgq,
    fun i j ↦ (cx2 i j).comp hgq, fun q ε ↦ bx1 (g q) ε, fun q ε ↦ bx2 (g q) ε⟩

/-- **`PJ4` (`PJet.mul`).** THE PRODUCT RULE: the bounds of two curves add. -/
theorem PJet.mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P : Type*} [TopologicalSpace P] {x y : P → ℝ → G} {t t' : ℝ}
    (hx : PJet R x t) (hy : PJet R y t') : PJet R (fun p ε ↦ x p ε * y p ε) (t + t') := by
  obtain ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, bx1, bx2⟩ := hx
  obtain ⟨y₁, y₂, hy1, hy2, cy, cy1, cy2, by1, by2⟩ := hy
  refine ⟨fun p ε ↦ x₁ p ε * R.ρ (y p ε) + R.ρ (x p ε) * y₁ p ε,
    fun p ε ↦ (x₂ p ε * R.ρ (y p ε) + x₁ p ε * y₁ p ε) +
      (x₁ p ε * y₁ p ε + R.ρ (x p ε) * y₂ p ε), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε i j
    have h := hasDerivAt_mul_entry (A := fun e ↦ R.ρ (x p e)) (B := fun e ↦ R.ρ (y p e))
      (hx1 p ε) (hy1 p ε) i j
    have hf : (fun e : ℝ ↦ R.ρ (x p e * y p e) i j) =
        fun e ↦ (R.ρ (x p e) * R.ρ (y p e)) i j := by
      funext e
      rw [R.ρ_mul]
    rw [hf]
    exact h
  · intro p ε i j
    exact (hasDerivAt_mul_entry (A := fun e ↦ x₁ p e) (B := fun e ↦ R.ρ (y p e))
        (hx2 p ε) (hy1 p ε) i j).add
      (hasDerivAt_mul_entry (A := fun e ↦ R.ρ (x p e)) (B := fun e ↦ y₁ p e)
        (hx1 p ε) (hy2 p ε) i j)
  · intro i j
    have hf : (fun q : P × ℝ ↦ R.ρ (x q.1 q.2 * y q.1 q.2) i j) =
        fun q ↦ (R.ρ (x q.1 q.2) * R.ρ (y q.1 q.2)) i j := by
      funext q
      rw [R.ρ_mul]
    rw [hf]
    exact continuous_mul_entry cx cy i j
  · intro i j
    exact (continuous_mul_entry cx1 cy i j).add (continuous_mul_entry cx cy1 i j)
  · intro i j
    exact ((continuous_mul_entry cx2 cy i j).add (continuous_mul_entry cx1 cy1 i j)).add
      ((continuous_mul_entry cx1 cy1 i j).add (continuous_mul_entry cx cy2 i j))
  · intro p ε
    have h1 : frobNorm (x₁ p ε * R.ρ (y p ε)) = frobNorm (x₁ p ε) := frobNorm_mul_rho R _ _
    have h2 : frobNorm (R.ρ (x p ε) * y₁ p ε) = frobNorm (y₁ p ε) :=
      frobNorm_unitary_mul_left (rhoUnitary R (x p ε)) (y₁ p ε)
    calc frobNorm (x₁ p ε * R.ρ (y p ε) + R.ρ (x p ε) * y₁ p ε)
        ≤ frobNorm (x₁ p ε * R.ρ (y p ε)) + frobNorm (R.ρ (x p ε) * y₁ p ε) :=
          frobNorm_add_le _ _
      _ = frobNorm (x₁ p ε) + frobNorm (y₁ p ε) := by rw [h1, h2]
      _ ≤ t + t' := add_le_add (bx1 p ε) (by1 p ε)
  · intro p ε
    have ht : 0 ≤ t := (frobNorm_nonneg _).trans (bx1 p ε)
    have h1 : frobNorm (x₂ p ε * R.ρ (y p ε)) = frobNorm (x₂ p ε) := frobNorm_mul_rho R _ _
    have h4 : frobNorm (R.ρ (x p ε) * y₂ p ε) = frobNorm (y₂ p ε) :=
      frobNorm_unitary_mul_left (rhoUnitary R (x p ε)) (y₂ p ε)
    have h23 : frobNorm (x₁ p ε * y₁ p ε) ≤ t * t' :=
      (frobNorm_mul_le _ _).trans (mul_le_mul (bx1 p ε) (by1 p ε) (frobNorm_nonneg _) ht)
    have ha := frobNorm_add_le (x₂ p ε * R.ρ (y p ε) + x₁ p ε * y₁ p ε)
      (x₁ p ε * y₁ p ε + R.ρ (x p ε) * y₂ p ε)
    have hb := frobNorm_add_le (x₂ p ε * R.ρ (y p ε)) (x₁ p ε * y₁ p ε)
    have hc := frobNorm_add_le (x₁ p ε * y₁ p ε) (R.ρ (x p ε) * y₂ p ε)
    have hx2' := bx2 p ε
    have hy2' := by2 p ε
    rw [h1] at hb
    rw [h4] at hc
    have hsq : (t + t') ^ 2 = t ^ 2 + t * t' + (t * t' + t' ^ 2) := by ring
    rw [hsq]
    linarith only [ha, hb, hc, hx2', hy2', h23]

/-- **`PJ4` (`PJet.inv`).** The inverses of a curve have the same bound. -/
theorem PJet.inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P : Type*} [TopologicalSpace P] {x : P → ℝ → G} {t : ℝ}
    (hx : PJet R x t) : PJet R (fun p ε ↦ (x p ε)⁻¹) t := by
  obtain ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, bx1, bx2⟩ := hx
  refine ⟨fun p ε ↦ (x₁ p ε)ᴴ, fun p ε ↦ (x₂ p ε)ᴴ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε i j
    have hf : (fun e : ℝ ↦ R.ρ (x p e)⁻¹ i j) = fun e ↦ star (R.ρ (x p e) j i) := by
      funext e
      rw [R.ρ_inv]
      rfl
    rw [hf]
    exact (hx1 p ε j i).star
  · intro p ε i j
    exact (hx2 p ε j i).star
  · intro i j
    have hf : (fun q : P × ℝ ↦ R.ρ (x q.1 q.2)⁻¹ i j) =
        fun q ↦ star (R.ρ (x q.1 q.2) j i) := by
      funext q
      rw [R.ρ_inv]
      rfl
    rw [hf]
    exact (cx j i).star
  · intro i j
    exact (cx1 j i).star
  · intro i j
    exact (cx2 j i).star
  · intro p ε
    exact (frobNorm_conjTranspose _).le.trans (bx1 p ε)
  · intro p ε
    exact (frobNorm_conjTranspose _).le.trans (bx2 p ε)

/-- **`PJ4` (`pJet_oneParam`).** A ONE-PARAMETER SUBGROUP whose matrices are the exponentials of
    the multiples of `y` has the bound `‖y‖`. -/
theorem pJet_oneParam {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {P : Type*} [TopologicalSpace P] (φ : ℝ → G)
    (y : Matrix (Fin d) (Fin d) ℂ) (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • y)) :
    PJet R (fun (_ : P) ε ↦ φ ε) (frobNorm y) := by
  have hcont : ∀ (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d),
      Continuous (fun q : P × ℝ ↦ (NormedSpace.exp (q.2 • y) * C) i j) := fun C i j ↦
    (continuous_iff_continuousAt.mpr fun ε ↦
      (hasDerivAt_exp_mul_entry y C ε i j).continuousAt).comp continuous_snd
  have hun : ∀ (ε : ℝ) (C : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (NormedSpace.exp (ε • y) * C) = frobNorm C := by
    intro ε C
    rw [← hφ ε]
    exact frobNorm_unitary_mul_left (rhoUnitary R (φ ε)) C
  refine ⟨fun _ ε ↦ NormedSpace.exp (ε • y) * (y * 1),
    fun _ ε ↦ NormedSpace.exp (ε • y) * (y * (y * 1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε i j
    have hf : (fun e : ℝ ↦ R.ρ (φ e) i j) =
        fun e ↦ (NormedSpace.exp (e • y) * (1 : Matrix (Fin d) (Fin d) ℂ)) i j := by
      funext e
      rw [hφ e, Matrix.mul_one]
    rw [hf]
    exact hasDerivAt_exp_mul_entry y 1 ε i j
  · intro p ε i j
    exact hasDerivAt_exp_mul_entry y (y * 1) ε i j
  · intro i j
    have hf : (fun q : P × ℝ ↦ R.ρ (φ q.2) i j) =
        fun q ↦ (NormedSpace.exp (q.2 • y) * (1 : Matrix (Fin d) (Fin d) ℂ)) i j := by
      funext q
      rw [hφ q.2, Matrix.mul_one]
    rw [hf]
    exact hcont 1 i j
  · intro i j
    exact hcont (y * 1) i j
  · intro i j
    exact hcont (y * (y * 1)) i j
  · intro p ε
    rw [hun ε (y * 1), Matrix.mul_one]
  · intro p ε
    rw [hun ε (y * (y * 1)), Matrix.mul_one, sq]
    exact frobNorm_mul_le y y

/-- **`PJ4` (`PJet.pScalarJet_charPlaq`).** THE CHARACTER ALONG A CURVE is a real jet with the
    bounds `‖1‖²`, `‖1‖ t`, `‖1‖ t²`. -/
theorem PJet.pScalarJet_charPlaq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P : Type*} [TopologicalSpace P] {x : P → ℝ → G} {t : ℝ}
    (hx : PJet R x t) :
    PScalarJet (fun p ε ↦ charPlaq G R (x p ε))
      (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ))
      (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * t)
      (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * t ^ 2) := by
  obtain ⟨x₁, x₂, hx1, hx2, cx, cx1, cx2, bx1, bx2⟩ := hx
  have hre : ∀ M : Matrix (Fin d) (Fin d) ℂ, |(Matrix.trace M).re| ≤
      frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm M := by
    intro M
    have h := abs_re_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) M
    rwa [Matrix.one_mul] at h
  refine ⟨fun p ε ↦ (Matrix.trace (x₁ p ε)).re, fun p ε ↦ (Matrix.trace (x₂ p ε)).re,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ε
    exact hasDerivAt_re_trace_entry (M := fun e ↦ R.ρ (x p e)) (hx1 p ε)
  · intro p ε
    exact hasDerivAt_re_trace_entry (M := fun e ↦ x₁ p e) (hx2 p ε)
  · exact continuous_re_trace_entry (M := fun q : P × ℝ ↦ R.ρ (x q.1 q.2)) cx
  · exact continuous_re_trace_entry (M := fun q : P × ℝ ↦ x₁ q.1 q.2) cx1
  · exact continuous_re_trace_entry (M := fun q : P × ℝ ↦ x₂ q.1 q.2) cx2
  · intro p ε
    have h := hre (R.ρ (x p ε))
    rw [frobNorm_rho_eq R (x p ε)] at h
    exact h
  · intro p ε
    exact (hre _).trans (mul_le_mul_of_nonneg_left (bx1 p ε) (frobNorm_nonneg _))
  · intro p ε
    exact (hre _).trans (mul_le_mul_of_nonneg_left (bx2 p ε) (frobNorm_nonneg _))

/-! ## Section 5 (`PJ5`). The words of the lattice under a one-parameter right move -/

/-- **`PJ5` (`pJet_link`).** A link of the fine field with the right factor of its turn. -/
theorem pJet_link {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : ℝ → Link4D N → G)
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (e : Link4D N) :
    PJet R (fun (U : Link4D N → G) ε ↦ U e * S ε e) (frobNorm (Y e)) := by
  have h := (pJet_const R (fun U : Link4D N → G ↦ U e) (continuous_apply e)).mul
    (pJet_oneParam R (P := Link4D N → G) (fun ε ↦ S ε e) (Y e) (fun ε ↦ hS ε e))
  rw [zero_add] at h
  exact h

/-- **`PJ5` (`pJet_condStepHol`).** One conditional step of a transport under the right move. -/
theorem pJet_condStepHol {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) :
    PJet R (fun (U : Link4D Nf → G) ε ↦ condStepHol (configRightMul (S ε) U) y ν b)
      (frobNorm (Y (y, ν))) := by
  cases b
  · exact (pJet_const R (fun _ : Link4D Nf → G ↦ (1 : G)) continuous_const).mono le_rfl
      (frobNorm_nonneg _)
  · exact pJet_link R S Y hS (y, ν)

/-- **`PJ5` (`fwdTurnSize`).** The sum of the norms of the generators of the four links a
    transport may read. -/
def fwdTurnSize {d : ℕ} {Nf : Fin 4 → ℕ} (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  frobNorm (Y (y0, σ 0)) + frobNorm (Y (y1, σ 1)) + frobNorm (Y (y2, σ 2)) +
    frobNorm (Y (y3, σ 3))

/-- **`PJ5` (`pJet_fwdTransPath`).** A transport under the right move. -/
theorem pJet_fwdTransPath {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    PJet R (fun (U : Link4D Nf → G) ε ↦ fwdTransPath (configRightMul (S ε) U) z η σ)
      (fwdTurnSize Y z η σ) := by
  unfold fwdTransPath fwdTurnSize
  exact (((pJet_condStepHol R S Y hS _ _ _).mul (pJet_condStepHol R S Y hS _ _ _)).mul
    (pJet_condStepHol R S Y hS _ _ _)).mul (pJet_condStepHol R S Y hS _ _ _)

/-- **`PJ5` (`pathTurnSize`).** The sum of the norms of the generators of the ten links a
    stapled path may read: the four of each transport and the two of the wire. -/
def pathTurnSize {d : ℕ} {Nc Nf : Fin 4 → ℕ} (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  fwdTurnSize Y (dblSite4D (Nf := Nf) ℓ.1) η σ +
    (frobNorm (Y (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2)) +
      frobNorm (Y (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2))) +
    fwdTurnSize Y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ

/-- **`PJ5` (`pJet_stapledPathHolonomy`).** A stapled path under the right move. -/
theorem pJet_stapledPathHolonomy {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    PJet R (fun (U : Link4D Nf → G) ε ↦ stapledPathHolonomy (configRightMul (S ε) U) ℓ η σ)
      (pathTurnSize Y ℓ η σ) := by
  unfold stapledPathHolonomy longTwoStep pathTurnSize
  exact ((pJet_fwdTransPath R S Y hS _ η σ).mul
    ((pJet_link R S Y hS _).mul (pJet_link R S Y hS _))).mul
    (pJet_fwdTransPath R S Y hS _ η σ).inv

/-- **`PJ5` (`pJet_stapledWord`).** THE WORD OF THE KERNEL'S ACTION WITH A MOVING COARSE FACTOR:
    the inverse stapled path times the coarse value `v` times a one-parameter subgroup `w` with
    the matrix generator `yw`. -/
theorem pJet_stapledWord {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : G) (w : ℝ → G)
    (yw : Matrix (Fin d) (Fin d) ℂ) (hw : ∀ ε, R.ρ (w ε) = NormedSpace.exp (ε • yw)) :
    PJet R (fun (U : Link4D Nf → G) ε ↦
        (stapledPathHolonomy (configRightMul (S ε) U) ℓ η σ)⁻¹ * (v * w ε))
      (pathTurnSize Y ℓ η σ + frobNorm yw) := by
  have h := (pJet_stapledPathHolonomy R S Y hS ℓ η σ).inv.mul
    ((pJet_const R (fun _ : Link4D Nf → G ↦ v) continuous_const).mul
      (pJet_oneParam R (P := Link4D Nf → G) w yw hw))
  rw [zero_add] at h
  exact h

/-- **`PJ5` (`pJet_stapledWord_free`).** THE WORD OF THE KERNEL'S ACTION AT A FREE COARSE VALUE:
    over the pairs of a fine field and a coarse value. -/
theorem pJet_stapledWord_free {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    PJet R (fun (q : (Link4D Nf → G) × G) ε ↦
        (stapledPathHolonomy (configRightMul (S ε) q.1) ℓ η σ)⁻¹ * q.2)
      (pathTurnSize Y ℓ η σ) := by
  have h := ((pJet_stapledPathHolonomy R S Y hS ℓ η σ).inv.comp
      (Prod.fst : (Link4D Nf → G) × G → (Link4D Nf → G)) continuous_fst).mul
    (pJet_const R (fun q : (Link4D Nf → G) × G ↦ q.2) continuous_snd)
  rw [add_zero] at h
  exact h

/-- **`PJ5` (`plaqTurnSize`).** The sum of the norms of the generators of the four links of a
    plaquette. -/
def plaqTurnSize {d : ℕ} {N : Fin 4 → ℕ} (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : ℝ :=
  frobNorm (Y (p.1, p.2.1.1)) + frobNorm (Y (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
    frobNorm (Y (shiftSite4D p.1 p.2.1.2, p.2.1.1)) + frobNorm (Y (p.1, p.2.1.2))

/-- **`PJ5` (`pJet_plaquetteHolonomy4D`).** A plaquette under the right move. -/
theorem pJet_plaquetteHolonomy4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : ℝ → Link4D N → G)
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (p : Plaquette4D N) :
    PJet R (fun (U : Link4D N → G) ε ↦ plaquetteHolonomy4D (configRightMul (S ε) U) p)
      (plaqTurnSize Y p) := by
  unfold plaquetteHolonomy4D plaqTurnSize
  exact (((pJet_link R S Y hS _).mul (pJet_link R S Y hS _)).mul
    (pJet_link R S Y hS _).inv).mul (pJet_link R S Y hS _).inv

/-! ## Section 6 (`PJ6`). Wilson's action, the action of a coarse link, the normalisation -/

/-- **`PJ6` (`pScalarJet_wilsonAction4D`).** WILSON'S ACTION ALONG THE RIGHT MOVE is a real jet
    over the fine field, with the bounds `|β| Σ_p ‖1‖²`, `|β| Σ_p ‖1‖ τ_p`, `|β| Σ_p ‖1‖ τ_p²`,
    `τ_p` the size of the plaquette. -/
theorem pScalarJet_wilsonAction4D {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (S : ℝ → Link4D N → G) (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) :
    PScalarJet (fun (U : Link4D N → G) ε ↦
        wilsonAction4D (charPlaq G R) β (configRightMul (S ε) U))
      (|β| * ∑ _p : Plaquette4D N, frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ))
      (|β| * ∑ p : Plaquette4D N, frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * plaqTurnSize Y p)
      (|β| * ∑ p : Plaquette4D N,
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * plaqTurnSize Y p ^ 2) := by
  unfold wilsonAction4D
  exact (PScalarJet.sum Finset.univ fun p _ ↦
    (pJet_plaquetteHolonomy4D R S Y hS p).pScalarJet_charPlaq).const_mul β

/-- **`PJ6` (`pScalarJet_stapledLinkAct_moving`).** THE ACTION OF A COARSE LINK ALONG THE RIGHT
    MOVE, the coarse value moved along a one-parameter subgroup, is a real jet over the fine
    field. -/
theorem pScalarJet_stapledLinkAct_moving {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc) (v : G)
    (w : ℝ → G) (yw : Matrix (Fin d) (Fin d) ℂ)
    (hw : ∀ ε, R.ρ (w ε) = NormedSpace.exp (ε • yw)) :
    PScalarJet (fun (U : Link4D Nf → G) ε ↦
        stapledLinkAct (charPlaq G R) a (configRightMul (S ε) U) ℓ (v * w ε))
      (|a / 192| * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ))
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * (pathTurnSize Y ℓ η σ + frobNorm yw))
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * (pathTurnSize Y ℓ η σ + frobNorm yw) ^ 2) := by
  simp only [stapledLinkAct_def]
  exact (PScalarJet.sum _ fun η _ ↦ PScalarJet.sum Finset.univ fun σ _ ↦
    (pJet_stapledWord R S Y hS ℓ η σ v w yw hw).pScalarJet_charPlaq).const_mul (a / 192)

/-- **`PJ6` (`pScalarJet_stapledLinkAct_free`).** THE ACTION OF A COARSE LINK ALONG THE RIGHT
    MOVE AS A FUNCTION OF A FREE COARSE VALUE is a real jet over the pairs of a fine field and a
    coarse value. -/
theorem pScalarJet_stapledLinkAct_free {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc) :
    PScalarJet (fun (q : (Link4D Nf → G) × G) ε ↦
        stapledLinkAct (charPlaq G R) a (configRightMul (S ε) q.1) ℓ q.2)
      (|a / 192| * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ))
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnSize Y ℓ η σ)
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnSize Y ℓ η σ ^ 2) := by
  simp only [stapledLinkAct_def]
  exact (PScalarJet.sum _ fun η _ ↦ PScalarJet.sum Finset.univ fun σ _ ↦
    (pJet_stapledWord_free R S Y hS ℓ η σ).pScalarJet_charPlaq).const_mul (a / 192)

/-- **`PJ6` (`pScalarJet_log_stapledLinkNorm`).** THE LOGARITHM OF THE NORMALISATION OF THE LINK
    KERNEL ALONG THE RIGHT MOVE is a real jet over the fine field: with `c₀, c₁, c₂` the bounds
    of the action at a free coarse value, its bounds are `c₀, c₁, c₂ + 2 c₁²`. -/
theorem pScalarJet_log_stapledLinkNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (a : ℝ) (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc) :
    PScalarJet (fun (U : Link4D Nf → G) ε ↦
        Real.log (stapledLinkNorm G (charPlaq G R) a (configRightMul (S ε) U) ℓ))
      (|a / 192| * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ))
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnSize Y ℓ η σ)
      (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnSize Y ℓ η σ ^ 2 +
        2 * (|a / 192| * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnSize Y ℓ η σ) ^ 2) := by
  unfold stapledLinkNorm
  exact (pScalarJet_stapledLinkAct_free R a S Y hS ℓ).log_integral_exp (probHaar G)

end

end Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D
