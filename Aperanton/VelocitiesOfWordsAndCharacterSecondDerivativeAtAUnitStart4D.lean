/-
  Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
  The second derivative at a unit start of the character along a curve of group elements is
  minus the square of the norm of its velocity; the velocities of the lattice's words at the
  unit fine field under a one-parameter right move; the second derivatives at the unit fine
  field of Wilson's action and of the action of a coarse link.
-/
import Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

set_option linter.style.header false

/-!
# Velocities of words, and the second derivative of a character at a unit start

## What it binds

A continuous unitary representation and its character (`ContUnitaryRep`, `charPlaq`), the curves
with two derivative curves of the matrix (`PJet`), the right move of the unit fine field by a
one-parameter field of turns (`configRightMul`), the words of the lattice (`condStepHol`,
`fwdTransPath`, `stapledPathHolonomy`, `plaquetteHolonomy4D`), Wilson's action and the action
of a coarse link (`wilsonAction4D`, `stapledLinkAct`), the Frobenius norm (`frobNorm`).

## What it proves

* `re_trace_second_deriv_of_unitary_curve`: UNITARITY DIFFERENTIATED TWICE. For a curve of
  unitary matrices with two derivative curves entry by entry, at a parameter where the matrix
  is the unit: the real trace of the second derivative is minus the square of the Frobenius
  norm of the first.
* `HasVel`: a curve of group elements through the unit at `0` with the velocity `v` of its
  matrix; the unit curve has the velocity `0`, a one-parameter subgroup with the generator `y`
  the velocity `y`, velocities add under products and are adjoined under inverses
  (`hasVel_const_one`, `hasVel_oneParam`, `HasVel.mul`, `HasVel.inv`).
* `HasJet2At`: a real function with a derivative everywhere whose derivative has a derivative
  at `0`, with the two values at `0`; `HasJet2At.deriv_zero` and `HasJet2At.deriv_deriv_zero`
  read them as `deriv f 0` and `deriv (deriv f) 0`; sums and real multiples (`HasJet2At.add`,
  `.sum`, `.const_mul`, `.neg`).
* `hasJet2At_charPlaq_of_pJet`: THE CHARACTER AT A UNIT START: along a curve with two derivative
  curves that passes through the unit at `0` with the velocity `v`, the character has at `0` the
  first derivative `Re tr v` and the second derivative `−‖v‖²`.
* THE VELOCITIES OF THE WORDS AT THE UNIT FINE FIELD under a right move by a one-parameter field
  of turns with generators `Y`: a link, a conditional step, a transport, a stapled path, a
  plaquette, the kernel's word with a moving coarse factor (`hasVel_link_unit`,
  `hasVel_condStepHol_unit`, `hasVel_fwdTransPath_unit`, `hasVel_stapledPathHolonomy_unit`,
  `hasVel_plaquetteHolonomy4D_unit`, `hasVel_stapledWord_unit`), with the velocities `condVel`,
  `fwdVel`, `pathVel`, `plaqVel`: the signed sums of the generators of the links the word reads.
* `hasJet2At_wilsonAction4D_unit`, `hasJet2At_stapledLinkAct_unit`: AT THE UNIT FINE FIELD the
  second derivative at `0` of Wilson's action along the move is `−β Σ_p ‖plaqVel_p‖²`, and that
  of the action of a coarse link at the unit coarse value moved along a subgroup with the
  generator `yw` is `−(a / 192) Σ ‖pathVelᴴ + yw‖²`, the sum over the wires and the orders.

## How it meets the other roots

Root 1211 holds the two derivatives of the words with bounds; it does not hold their values.
The form of the integrated slice along the tree right lift is the fibre mean of the second
derivative of the potential along the joint move minus the fibre variance of the first; the
values of that second derivative at the unit fine field are the quadratic form whose minimum
over the lift is the tree level of the stiffness. For anti-Hermitian generators `plaqVel` is
the lattice curl of the field of generators and `pathVelᴴ + yw` is the coarse generator minus
the sum of the fine generators along the stapled path.

## Its strength

Identities; the generators are any matrices. The logarithm of the normalisation of the link
kernel is not read here.

## The domain of the theorems

Every group with a continuous unitary representation, every one-parameter family of turn fields
whose matrices are the exponentials of a field of matrices.
-/

set_option autoImplicit false

namespace Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.ParametricJetsOfUnitaryWordsUnderOneParameterRightMoves4D

noncomputable section

/-! ## Section 1 (`VW1`). Unitarity differentiated twice -/

/-- **`VW1` (`re_trace_second_deriv_of_unitary_curve`).** UNITARITY DIFFERENTIATED TWICE. For a
    curve `M` of unitary matrices with a derivative curve `m₁` entry by entry and a second
    derivative `m₂` at `ε₀`, where `M ε₀` is the unit: `Re tr m₂ = −‖m₁ ε₀‖²`. -/
theorem re_trace_second_deriv_of_unitary_curve {d : ℕ}
    {M m₁ : ℝ → Matrix (Fin d) (Fin d) ℂ} {m₂ : Matrix (Fin d) (Fin d) ℂ} {ε₀ : ℝ}
    (hM : ∀ ε, M ε * (M ε)ᴴ = 1)
    (h1 : ∀ ε i j, HasDerivAt (fun e : ℝ ↦ M e i j) (m₁ ε i j) ε)
    (h2 : ∀ i j, HasDerivAt (fun e : ℝ ↦ m₁ e i j) (m₂ i j) ε₀) (h0 : M ε₀ = 1) :
    (Matrix.trace m₂).re = -(frobNorm (m₁ ε₀) ^ 2) := by
  -- the adjoint curves
  have h1s : ∀ ε i j, HasDerivAt (fun e : ℝ ↦ (M e)ᴴ i j) ((m₁ ε)ᴴ i j) ε :=
    fun ε i j ↦ (h1 ε j i).star
  have h2s : ∀ i j, HasDerivAt (fun e : ℝ ↦ (m₁ e)ᴴ i j) (m₂ᴴ i j) ε₀ :=
    fun i j ↦ (h2 j i).star
  -- the first derivative of unitarity, at every parameter
  have hA : ∀ ε, m₁ ε * (M ε)ᴴ + M ε * (m₁ ε)ᴴ = 0 := by
    intro ε
    ext i j
    have hp := hasDerivAt_mul_entry (A := M) (B := fun e ↦ (M e)ᴴ) (h1 ε) (h1s ε) i j
    have hc : (fun e : ℝ ↦ (M e * (M e)ᴴ) i j) =
        fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
      funext e
      rw [hM e]
    rw [hc] at hp
    exact hp.unique (hasDerivAt_const ε _)
  -- the second derivative of unitarity, at `ε₀`
  have hB : (m₂ * (M ε₀)ᴴ + m₁ ε₀ * (m₁ ε₀)ᴴ) + (m₁ ε₀ * (m₁ ε₀)ᴴ + M ε₀ * m₂ᴴ) = 0 := by
    ext i j
    have hp : HasDerivAt (fun e : ℝ ↦ (m₁ e * (M e)ᴴ) i j + (M e * (m₁ e)ᴴ) i j)
        ((m₂ * (M ε₀)ᴴ + m₁ ε₀ * (m₁ ε₀)ᴴ) i j + (m₁ ε₀ * (m₁ ε₀)ᴴ + M ε₀ * m₂ᴴ) i j) ε₀ :=
      (hasDerivAt_mul_entry (A := m₁) (B := fun e ↦ (M e)ᴴ) h2 (h1s ε₀) i j).add
        (hasDerivAt_mul_entry (A := M) (B := fun e ↦ (m₁ e)ᴴ) (h1 ε₀) h2s i j)
    have hc : (fun e : ℝ ↦ (m₁ e * (M e)ᴴ) i j + (M e * (m₁ e)ᴴ) i j) =
        fun _ ↦ (0 : ℂ) := by
      funext e
      have h := congrFun (congrFun (hA e) i) j
      exact h
    rw [hc] at hp
    exact hp.unique (hasDerivAt_const ε₀ _)
  rw [h0, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at hB
  -- the trace of the identity
  have htr := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ ↦ (Matrix.trace A).re) hB
  simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_zero, Complex.zero_re] at htr
  have hs : (Matrix.trace m₂ᴴ).re = (Matrix.trace m₂).re := by
    rw [Matrix.trace_conjTranspose]
    rfl
  have hn : (Matrix.trace (m₁ ε₀ * (m₁ ε₀)ᴴ)).re = frobNorm (m₁ ε₀) ^ 2 := by
    rw [Matrix.trace_mul_comm, ← frobInner_self_eq_frobNorm_sq]
    rfl
  rw [hs, hn] at htr
  linarith only [htr]

/-! ## Section 2 (`VW2`). The velocity of a curve through the unit -/

/-- **`VW2` (`HasVel`).** A curve of group elements whose matrix is the unit at `0` and has at
    `0` the derivative `v`, entry by entry. -/
def HasVel {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (x : ℝ → G) (v : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  R.ρ (x 0) = 1 ∧ ∀ i j, HasDerivAt (fun e : ℝ ↦ R.ρ (x e) i j) (v i j) 0

/-- **`VW2` (`hasVel_const_one`).** The unit curve has the velocity `0`. -/
theorem hasVel_const_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) : HasVel R (fun _ ↦ (1 : G)) 0 :=
  ⟨R.ρ_one, fun _ _ ↦ hasDerivAt_const 0 _⟩

/-- **`VW2` (`hasVel_oneParam`).** A one-parameter subgroup whose matrices are the exponentials
    of the multiples of `y` has the velocity `y`. -/
theorem hasVel_oneParam {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (φ : ℝ → G) (y : Matrix (Fin d) (Fin d) ℂ)
    (hφ : ∀ ε, R.ρ (φ ε) = NormedSpace.exp (ε • y)) : HasVel R φ y := by
  refine ⟨?_, ?_⟩
  · rw [hφ 0, zero_smul, NormedSpace.exp_zero]
  · intro i j
    have h := hasDerivAt_exp_mul_entry y (1 : Matrix (Fin d) (Fin d) ℂ) 0 i j
    have hf : (fun e : ℝ ↦ R.ρ (φ e) i j) =
        fun e ↦ (NormedSpace.exp (e • y) * (1 : Matrix (Fin d) (Fin d) ℂ)) i j := by
      funext e
      rw [hφ e, Matrix.mul_one]
    have hval : (NormedSpace.exp ((0 : ℝ) • y) * (y * (1 : Matrix (Fin d) (Fin d) ℂ))) i j =
        y i j := by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
    rw [hf]
    exact h.congr_deriv hval

/-- **`VW2` (`HasVel.mul`).** The velocities of two curves through the unit add under the
    product. -/
theorem HasVel.mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {x y : ℝ → G} {v w : Matrix (Fin d) (Fin d) ℂ}
    (hx : HasVel R x v) (hy : HasVel R y w) : HasVel R (fun e ↦ x e * y e) (v + w) := by
  refine ⟨?_, ?_⟩
  · change R.ρ (x 0 * y 0) = 1
    rw [R.ρ_mul, hx.1, hy.1, Matrix.one_mul]
  · intro i j
    have h := hasDerivAt_mul_entry (A := fun e ↦ R.ρ (x e)) (B := fun e ↦ R.ρ (y e))
      hx.2 hy.2 i j
    have hf : (fun e : ℝ ↦ R.ρ (x e * y e) i j) = fun e ↦ (R.ρ (x e) * R.ρ (y e)) i j := by
      funext e
      rw [R.ρ_mul]
    have hval : (v * R.ρ (y 0) + R.ρ (x 0) * w) i j = (v + w) i j := by
      rw [hx.1, hy.1, Matrix.mul_one, Matrix.one_mul]
    rw [hf]
    exact h.congr_deriv hval

/-- **`VW2` (`HasVel.inv`).** The inverses of a curve through the unit have the adjoint
    velocity. -/
theorem HasVel.inv {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {x : ℝ → G} {v : Matrix (Fin d) (Fin d) ℂ}
    (hx : HasVel R x v) : HasVel R (fun e ↦ (x e)⁻¹) vᴴ := by
  refine ⟨?_, ?_⟩
  · change R.ρ (x 0)⁻¹ = 1
    rw [R.ρ_inv, hx.1, Matrix.conjTranspose_one]
  · intro i j
    have hf : (fun e : ℝ ↦ R.ρ (x e)⁻¹ i j) = fun e ↦ star (R.ρ (x e) j i) := by
      funext e
      rw [R.ρ_inv]
      rfl
    rw [hf]
    exact (hx.2 j i).star

/-! ## Section 3 (`VW3`). The two derivatives at `0` of a real function -/

/-- **`VW3` (`HasJet2At`).** A real function with a derivative at every point whose derivative
    has a derivative at `0`: `a` is the first derivative at `0`, `b` the second. -/
def HasJet2At (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ f₁ : ℝ → ℝ, (∀ ε, HasDerivAt f (f₁ ε) ε) ∧ f₁ 0 = a ∧ HasDerivAt f₁ b 0

/-- **`VW3` (`HasJet2At.deriv_zero`).** The first value is the derivative at `0`. -/
theorem HasJet2At.deriv_zero {f : ℝ → ℝ} {a b : ℝ} (h : HasJet2At f a b) : deriv f 0 = a := by
  obtain ⟨f₁, h1, h0, _⟩ := h
  rw [(h1 0).deriv, h0]

/-- **`VW3` (`HasJet2At.deriv_deriv_zero`).** The second value is the second derivative at `0`. -/
theorem HasJet2At.deriv_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (h : HasJet2At f a b) :
    _root_.deriv (_root_.deriv f) 0 = b := by
  obtain ⟨f₁, h1, _, h2⟩ := h
  have hf : _root_.deriv f = f₁ := funext fun ε ↦ (h1 ε).deriv
  rw [hf]
  exact h2.deriv

/-- **`VW3` (`hasJet2At_const`).** A constant has the values `0`, `0`. -/
theorem hasJet2At_const (c : ℝ) : HasJet2At (fun _ ↦ c) 0 0 :=
  ⟨fun _ ↦ 0, fun ε ↦ hasDerivAt_const ε c, rfl, hasDerivAt_const 0 0⟩

/-- **`VW3` (`HasJet2At.add`).** The values of a sum are the sums of the values. -/
theorem HasJet2At.add {f g : ℝ → ℝ} {a b a' b' : ℝ} (hf : HasJet2At f a b)
    (hg : HasJet2At g a' b') : HasJet2At (fun ε ↦ f ε + g ε) (a + a') (b + b') := by
  obtain ⟨f₁, hf1, hf0, hf2⟩ := hf
  obtain ⟨g₁, hg1, hg0, hg2⟩ := hg
  exact ⟨fun ε ↦ f₁ ε + g₁ ε, fun ε ↦ (hf1 ε).add (hg1 ε), by simp only [hf0, hg0], hf2.add hg2⟩

/-- **`VW3` (`HasJet2At.const_mul`).** The values of a real multiple. -/
theorem HasJet2At.const_mul {f : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hf : HasJet2At f a b) :
    HasJet2At (fun ε ↦ c * f ε) (c * a) (c * b) := by
  obtain ⟨f₁, hf1, hf0, hf2⟩ := hf
  exact ⟨fun ε ↦ c * f₁ ε, fun ε ↦ (hf1 ε).const_mul c, by simp only [hf0], hf2.const_mul c⟩

/-- **`VW3` (`HasJet2At.neg`).** The values of the negative. -/
theorem HasJet2At.neg {f : ℝ → ℝ} {a b : ℝ} (hf : HasJet2At f a b) :
    HasJet2At (fun ε ↦ -f ε) (-a) (-b) := by
  obtain ⟨f₁, hf1, hf0, hf2⟩ := hf
  exact ⟨fun ε ↦ -f₁ ε, fun ε ↦ (hf1 ε).neg, by simp only [hf0], hf2.neg⟩

/-- **`VW3` (`HasJet2At.sum`).** The values of a finite sum are the sums of the values. -/
theorem HasJet2At.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i ∈ s, HasJet2At (f i) (a i) (b i)) :
    HasJet2At (fun ε ↦ ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasJet2At_const 0
  | @insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact h1

/-- **`VW3` (`hasJet2At_charPlaq_of_pJet`).** THE CHARACTER AT A UNIT START: along a curve with two
    derivative curves of its matrix that passes through the unit at `0` with the velocity `v`,
    the character has at `0` the first derivative `Re tr v` and the second derivative
    `−‖v‖²`. -/
theorem hasJet2At_charPlaq_of_pJet {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    {R : ContUnitaryRep G d} {P : Type*} [TopologicalSpace P] {x : P → ℝ → G} {t : ℝ}
    (hx : PJet R x t) (p : P) {v : Matrix (Fin d) (Fin d) ℂ} (hv : HasVel R (x p) v) :
    HasJet2At (fun ε ↦ charPlaq G R (x p ε)) ((Matrix.trace v).re) (-(frobNorm v ^ 2)) := by
  obtain ⟨m₁, m₂, h1, h2, _, _, _, _, _⟩ := hx
  have hm : m₁ p 0 = v := by
    ext i j
    exact (h1 p 0 i j).unique (hv.2 i j)
  have hun : ∀ ε : ℝ, R.ρ (x p ε) * (R.ρ (x p ε))ᴴ = 1 := fun ε ↦ R.ρ_unitary (x p ε)
  have hsec := re_trace_second_deriv_of_unitary_curve (M := fun e ↦ R.ρ (x p e))
    (m₁ := fun e ↦ m₁ p e) (m₂ := m₂ p 0) (ε₀ := 0) hun (fun ε i j ↦ h1 p ε i j)
    (fun i j ↦ h2 p 0 i j) hv.1
  rw [hm] at hsec
  refine ⟨fun ε ↦ (Matrix.trace (m₁ p ε)).re, ?_, ?_, ?_⟩
  · intro ε
    exact hasDerivAt_re_trace_entry (M := fun e ↦ R.ρ (x p e)) (h1 p ε)
  · change (Matrix.trace (m₁ p 0)).re = (Matrix.trace v).re
    rw [hm]
  · have h := hasDerivAt_re_trace_entry (M := fun e ↦ m₁ p e) (h2 p 0)
    rw [hsec] at h
    exact h

/-! ## Section 4 (`VW4`). The velocities of the words at the unit fine field -/

/-- **`VW4` (`hasVel_link_unit`).** A link of the unit fine field with the right factor of its
    turn has the velocity of the generator. -/
theorem hasVel_link_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : ℝ → Link4D N → G)
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (e : Link4D N) :
    HasVel R (fun ε ↦ (1 : G) * S ε e) (Y e) := by
  have h := (hasVel_const_one R).mul (hasVel_oneParam R (fun ε ↦ S ε e) (Y e) (fun ε ↦ hS ε e))
  rw [zero_add] at h
  exact h

/-- **`VW4` (`condVel`).** The velocity of one conditional step: the generator of its link, or
    `0`. -/
def condVel {d : ℕ} {Nf : Fin 4 → ℕ} (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  bif b then Y (y, ν) else 0

/-- **`VW4` (`hasVel_condStepHol_unit`).** One conditional step of a transport at the unit fine
    field. -/
theorem hasVel_condStepHol_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (y : Site4D Nf) (ν : Fin 4)
    (b : Bool) :
    HasVel R (fun ε ↦ condStepHol (configRightMul (S ε) (fun _ ↦ (1 : G))) y ν b)
      (condVel Y y ν b) := by
  cases b
  · exact hasVel_const_one R
  · exact hasVel_link_unit R S Y hS (y, ν)

/-- **`VW4` (`fwdVel`).** The velocity of a transport: the sum of the velocities of its four
    conditional steps. -/
def fwdVel {d : ℕ} {Nf : Fin 4 → ℕ} (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Matrix (Fin d) (Fin d) ℂ :=
  let y0 := z
  let y1 := condStepSite y0 (σ 0) (η (σ 0))
  let y2 := condStepSite y1 (σ 1) (η (σ 1))
  let y3 := condStepSite y2 (σ 2) (η (σ 2))
  condVel Y y0 (σ 0) (η (σ 0)) + condVel Y y1 (σ 1) (η (σ 1)) +
    condVel Y y2 (σ 2) (η (σ 2)) + condVel Y y3 (σ 3) (η (σ 3))

/-- **`VW4` (`hasVel_fwdTransPath_unit`).** A transport at the unit fine field. -/
theorem hasVel_fwdTransPath_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    HasVel R (fun ε ↦ fwdTransPath (configRightMul (S ε) (fun _ ↦ (1 : G))) z η σ)
      (fwdVel Y z η σ) := by
  unfold fwdTransPath fwdVel
  exact (((hasVel_condStepHol_unit R S Y hS _ _ _).mul
    (hasVel_condStepHol_unit R S Y hS _ _ _)).mul
    (hasVel_condStepHol_unit R S Y hS _ _ _)).mul (hasVel_condStepHol_unit R S Y hS _ _ _)

/-- **`VW4` (`pathVel`).** The velocity of a stapled path: the outward transport, the two links
    of the wire, and the adjoint of the return transport. -/
def pathVel {d : ℕ} {Nc Nf : Fin 4 → ℕ} (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Matrix (Fin d) (Fin d) ℂ :=
  fwdVel Y (dblSite4D (Nf := Nf) ℓ.1) η σ +
      (Y (blockSite4D (Nf := Nf) ℓ.1 η, ℓ.2) +
        Y (shiftSite4D (blockSite4D (Nf := Nf) ℓ.1 η) ℓ.2, ℓ.2)) +
    (fwdVel Y (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ)ᴴ

/-- **`VW4` (`hasVel_stapledPathHolonomy_unit`).** A stapled path at the unit fine field. -/
theorem hasVel_stapledPathHolonomy_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    HasVel R (fun ε ↦ stapledPathHolonomy (configRightMul (S ε) (fun _ ↦ (1 : G))) ℓ η σ)
      (pathVel Y ℓ η σ) := by
  unfold stapledPathHolonomy longTwoStep pathVel
  exact ((hasVel_fwdTransPath_unit R S Y hS _ η σ).mul
    ((hasVel_link_unit R S Y hS _).mul (hasVel_link_unit R S Y hS _))).mul
    (hasVel_fwdTransPath_unit R S Y hS _ η σ).inv

/-- **`VW4` (`plaqVel`).** The velocity of a plaquette: the generators of its first two links
    plus the adjoints of the generators of its last two. -/
def plaqVel {d : ℕ} {N : Fin 4 → ℕ} (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : Matrix (Fin d) (Fin d) ℂ :=
  Y (p.1, p.2.1.1) + Y (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
    (Y (shiftSite4D p.1 p.2.1.2, p.2.1.1))ᴴ + (Y (p.1, p.2.1.2))ᴴ

/-- **`VW4` (`hasVel_plaquetteHolonomy4D_unit`).** A plaquette at the unit fine field. -/
theorem hasVel_plaquetteHolonomy4D_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (S : ℝ → Link4D N → G)
    (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (p : Plaquette4D N) :
    HasVel R (fun ε ↦ plaquetteHolonomy4D (configRightMul (S ε) (fun _ ↦ (1 : G))) p)
      (plaqVel Y p) := by
  unfold plaquetteHolonomy4D plaqVel
  exact (((hasVel_link_unit R S Y hS _).mul (hasVel_link_unit R S Y hS _)).mul
    (hasVel_link_unit R S Y hS _).inv).mul (hasVel_link_unit R S Y hS _).inv

/-- **`VW4` (`hasVel_stapledWord_unit`).** THE WORD OF THE KERNEL'S ACTION AT THE UNIT FINE FIELD
    AND THE UNIT COARSE VALUE, the coarse value moved along a one-parameter subgroup with the
    generator `yw`: its velocity is the adjoint of the velocity of the path plus `yw`. -/
theorem hasVel_stapledWord_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (w : ℝ → G) (yw : Matrix (Fin d) (Fin d) ℂ)
    (hw : ∀ ε, R.ρ (w ε) = NormedSpace.exp (ε • yw)) :
    HasVel R (fun ε ↦ (stapledPathHolonomy (configRightMul (S ε) (fun _ ↦ (1 : G))) ℓ η σ)⁻¹ *
        ((1 : G) * w ε)) ((pathVel Y ℓ η σ)ᴴ + yw) := by
  have h := (hasVel_stapledPathHolonomy_unit R S Y hS ℓ η σ).inv.mul
    ((hasVel_const_one R).mul (hasVel_oneParam R w yw hw))
  rw [zero_add] at h
  exact h

/-! ## Section 5 (`VW5`). Wilson's action and the action of a coarse link at the unit field -/

/-- **`VW5` (`hasJet2At_wilsonAction4D_unit`).** AT THE UNIT FINE FIELD Wilson's action along the
    right move has at `0` the first derivative `β Σ_p Re tr plaqVel_p` and the second derivative
    `−β Σ_p ‖plaqVel_p‖²`. -/
theorem hasJet2At_wilsonAction4D_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (S : ℝ → Link4D N → G) (Y : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) :
    HasJet2At (fun ε ↦ wilsonAction4D (charPlaq G R) β
        (configRightMul (S ε) (fun _ ↦ (1 : G))))
      (β * ∑ p : Plaquette4D N, (Matrix.trace (plaqVel Y p)).re)
      (β * ∑ p : Plaquette4D N, -(frobNorm (plaqVel Y p) ^ 2)) := by
  unfold wilsonAction4D
  exact (HasJet2At.sum Finset.univ fun p _ ↦
    hasJet2At_charPlaq_of_pJet (pJet_plaquetteHolonomy4D R S Y hS p) (fun _ ↦ (1 : G))
      (hasVel_plaquetteHolonomy4D_unit R S Y hS p)).const_mul β

/-- **`VW5` (`hasJet2At_stapledLinkAct_unit`).** AT THE UNIT FINE FIELD AND THE UNIT COARSE VALUE
    the action of a coarse link along the right move, the coarse value moved along a subgroup
    with the generator `yw`, has at `0` the first derivative
    `(a / 192) Σ Re tr (pathVelᴴ + yw)` and the second derivative
    `−(a / 192) Σ ‖pathVelᴴ + yw‖²`, the sums over the wires and the orders. -/
theorem hasJet2At_stapledLinkAct_unit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S : ℝ → Link4D Nf → G)
    (Y : Link4D Nf → Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ ε e, R.ρ (S ε e) = NormedSpace.exp (ε • Y e)) (ℓ : Link4D Nc) (w : ℝ → G)
    (yw : Matrix (Fin d) (Fin d) ℂ) (hw : ∀ ε, R.ρ (w ε) = NormedSpace.exp (ε • yw)) :
    HasJet2At (fun ε ↦ stapledLinkAct (charPlaq G R) a
        (configRightMul (S ε) (fun _ ↦ (1 : G))) ℓ ((1 : G) * w ε))
      ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (Matrix.trace ((pathVel Y ℓ η σ)ᴴ + yw)).re)
      ((a / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        -(frobNorm ((pathVel Y ℓ η σ)ᴴ + yw) ^ 2)) := by
  simp only [stapledLinkAct_def]
  exact (HasJet2At.sum _ fun η _ ↦ HasJet2At.sum Finset.univ fun σ _ ↦
    hasJet2At_charPlaq_of_pJet (pJet_stapledWord R S Y hS ℓ η σ (1 : G) w yw hw)
      (fun _ ↦ (1 : G))
      (hasVel_stapledWord_unit R S Y hS ℓ η σ w yw hw)).const_mul (a / 192)

end

end Aperanton.VelocitiesOfWordsAndCharacterSecondDerivativeAtAUnitStart4D
