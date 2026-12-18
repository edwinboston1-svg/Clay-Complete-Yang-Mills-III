/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.TwoHalvesOfATwoFormAndAxisReflection4D
import Aperanton.UniversalHeatKernelTwist
import Aperanton.Su2SharpEquipartition4D
import Aperanton.LanglandsDualBionAsymmetry

/-!
# Three predicates of a gauge theory, and their independence

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 2 (G2-a to G2-d), staked at
`9837918ba0` before this file existed.

Three guards of the tree stood in three files. This file states them as three predicates of one
candidate and proves that no one of them follows from the other two.

A candidate is a real Lie algebra of matrices, its dual Coxeter number, the two weights of the
halves of a two-form, and the numbers of the adjoint Weyl fermions and of the adjoint real
scalars.

* `P1`: the centre of the algebra is zero (`SimpleLieKillingCasimir4D`: for a carrier of the tree
  this is `lieTangent_center_eq_bot`; for `u(2)` it fails, `u2_centralElement_counterexample`).
* `P2`: the density of the two halves is unchanged by the reflection of every axis, for every
  two-form (`TwoHalvesOfATwoFormAndAxisReflection4D`).
* `P3`: the one-loop beta function `oneLoopBetaFunction4D` of `UniversalHeatKernelTwist` is
  negative at every positive coupling.

## What this file proves
* `P2_iff`: `P2` holds exactly when the two weights are equal. `P3_iff`: `P3` holds exactly when
  the dual Coxeter number is positive and `4 N_W + N_S < 22`.
* `su2_centre`: the centre of `su(2)` is zero. `carrier_P1`: every carrier of the tree has `P1`.
* `u2Model_fails_P1_only`, `chiralModel_fails_P2_only`, `n4Model_fails_P3_only` (with
  `n4Model_beta_zero`: the one-loop beta function of that model is zero at every coupling),
  `ymModel_all`: three candidates each failing exactly one predicate, and one passing the three.
* `independence`: no predicate follows from the other two.
* `simple_types_pass`: with no matter and equal weights, every valid compact simple type passes
  `P2` and `P3`. `extended_diagrams_positive`: the edge form of the extended diagram is positive
  on every nonzero vector for `A r`, `B r` (`r ≥ 3`), `C r` (`r ≥ 2`), `D r` (`r ≥ 4`), `E₆`, `E₇`,
  `E₈`, `F₄`, `G₂` and the duals of `F₄` and `G₂`.

## What it does not prove
That the three predicates characterise the theories with a gap: this file proves their logical
independence and the membership of the simple types, and nothing about a measure or a spectrum.
The names of the three models are names of candidates: `chiralModel` has the weights `(1, 0)` and
`n4Model` the numbers `(4, 6)` of adjoint fields; no supersymmetry and no self-duality equation is
in this file.
-/

set_option autoImplicit false

namespace Aperanton.ThreeGaugePredicates

open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClayYangMillsDefs
open Aperanton.TwoHalvesOfATwoForm4D Aperanton.PureUVCellAveragedSymanzikIsotropyAndUrsell4D
open Aperanton.Thermotropia Aperanton.AllCompactSimpleLieGroups
open Aperanton.Su2SharpEquipartition4D
open Aperanton.AffineNode Aperanton.LanglandsDualBionAsymmetry
open scoped Matrix

/-- A candidate: a real Lie algebra of matrices, its dual Coxeter number, the two weights of the
halves of a two-form, and the numbers of adjoint Weyl fermions and of adjoint real scalars. -/
structure Candidate where
  /-- The size of the matrices. -/
  d : ℕ
  /-- The algebra. -/
  algebra : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)
  /-- The dual Coxeter number. -/
  hVee : ℕ
  /-- The weight of the first half of a two-form. -/
  a : ℝ
  /-- The weight of the second half of a two-form. -/
  b : ℝ
  /-- The number of adjoint Weyl fermions. -/
  NW : ℕ
  /-- The number of adjoint real scalars. -/
  NS : ℕ

/-- **The first predicate**: the centre of the algebra is zero. -/
def P1 (c : Candidate) : Prop :=
  ∀ Z ∈ c.algebra, (∀ Y ∈ c.algebra, Z * Y = Y * Z) → Z = 0

/-- **The second predicate**: the density of the two halves is unchanged by the reflection of
every axis, for every two-form. -/
def P2 (c : Candidate) : Prop :=
  ∀ (lam : Fin 4) (F : Fin 4 → Fin 4 → ℝ),
    twoHalvesDensity c.a c.b (axisReflect4D lam F) = twoHalvesDensity c.a c.b F

/-- **The third predicate**: the one-loop beta function is negative at every positive coupling. -/
def P3 (c : Candidate) : Prop :=
  ∀ g : ℝ, 0 < g → oneLoopBetaFunction4D c.hVee c.NW c.NS g < 0

/-- The second predicate holds exactly when the two weights are equal. -/
theorem P2_iff (c : Candidate) : P2 c ↔ c.a = c.b := by
  constructor
  · intro h
    exact (twoHalvesDensity_reflection_invariant_iff c.a c.b 0).mp (h 0)
  · intro h lam
    exact (twoHalvesDensity_reflection_invariant_iff c.a c.b lam).mpr h

/-- The third predicate holds exactly when the dual Coxeter number is positive and
`4 N_W + N_S < 22`. -/
theorem P3_iff (c : Candidate) : P3 c ↔ 0 < c.hVee ∧ 4 * c.NW + c.NS < 22 := by
  have hpi : (0 : ℝ) < 96 * Real.pi ^ 2 := by
    have := Real.pi_pos
    positivity
  constructor
  · intro h
    have h1 := h 1 one_pos
    unfold oneLoopBetaFunction4D at h1
    rw [one_pow, mul_one, neg_lt_zero] at h1
    have hK : 0 < (c.hVee : ℝ) * (22 - 4 * (c.NW : ℝ) - (c.NS : ℝ)) := by
      by_contra hneg
      have hle : (c.hVee : ℝ) * (22 - 4 * (c.NW : ℝ) - (c.NS : ℝ)) ≤ 0 := not_lt.mp hneg
      have := div_nonpos_of_nonpos_of_nonneg hle hpi.le
      linarith
    have hv : (0 : ℝ) ≤ (c.hVee : ℝ) := Nat.cast_nonneg _
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hK with ⟨h1', h2'⟩ | ⟨h1', _⟩
    · refine ⟨by exact_mod_cast h1', ?_⟩
      have h3 : 4 * (c.NW : ℝ) + (c.NS : ℝ) < 22 := by linarith
      exact_mod_cast h3
    · linarith
  · rintro ⟨hv, hm⟩ g hg
    unfold oneLoopBetaFunction4D
    have hv' : (0 : ℝ) < (c.hVee : ℝ) := Nat.cast_pos.mpr hv
    have hm' : 4 * (c.NW : ℝ) + (c.NS : ℝ) < 22 := by exact_mod_cast hm
    have hK : 0 < (c.hVee : ℝ) * (22 - 4 * (c.NW : ℝ) - (c.NS : ℝ)) :=
      mul_pos hv' (by linarith)
    have hq : 0 < (c.hVee : ℝ) * (22 - 4 * (c.NW : ℝ) - (c.NS : ℝ)) / (96 * Real.pi ^ 2) :=
      div_pos hK hpi
    have hg3 : 0 < g ^ 3 := pow_pos hg 3
    nlinarith [mul_pos hq hg3]

/-- **The centre of `su(2)` is zero.** -/
theorem su2_centre {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ skewTraceless2)
    (hc : ∀ Y ∈ skewTraceless2, Z * Y = Y * Z) : Z = 0 := by
  have hY1 : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewTraceless2 := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · simp [Matrix.trace_fin_two]
  have hY2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ skewTraceless2 := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · simp [Matrix.trace_fin_two]
  have h1 := hc _ hY1
  have h2 := hc _ hY2
  have e01 := congrFun (congrFun h1 0) 1
  have e10 := congrFun (congrFun h1 1) 0
  have f01 := congrFun (congrFun h2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Fin.isValue, mul_zero, zero_add, add_zero, zero_mul, mul_one, mul_neg, neg_mul,
    one_mul] at e01 e10 f01
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have z01 : Z 0 1 = 0 := by
    have h : Complex.I * (2 * Z 0 1) = 0 := by linear_combination -e01
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hI
    · exact (mul_eq_zero.mp h').resolve_left two_ne_zero
  have z10 : Z 1 0 = 0 := by
    have h : Complex.I * (2 * Z 1 0) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hI
    · exact (mul_eq_zero.mp h').resolve_left two_ne_zero
  have htr : Z 0 0 + Z 1 1 = 0 := by
    have := hZ.2
    rwa [Matrix.trace_fin_two] at this
  have z00 : Z 0 0 = 0 := by
    have h : 2 * Z 0 0 = 0 := by linear_combination htr + f01
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have z11 : Z 1 1 = 0 := by linear_combination htr - z00
  ext i j
  fin_cases i <;> fin_cases j
  · exact z00
  · exact z01
  · exact z10
  · exact z11

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Every carrier of the tree has the first predicate**: the Lie algebra of a faithful compact
connected simple matrix group has zero centre. -/
theorem carrier_P1 (L : IsCompactConnectedSimpleLieGroup G) (hVee : ℕ) (a b : ℝ) (NW NS : ℕ) :
    P1 ⟨L.repDim, lieTangent (carrierRange L) (isClosed_carrierRange L), hVee, a, b, NW, NS⟩ :=
  fun _ hZ hc => lieTangent_center_eq_bot L hZ hc

end Carrier

/-- `u(2)` with equal weights and no matter. -/
def u2Model : Candidate := ⟨2, skewSpace 2, 2, 1, 1, 0, 0⟩

/-- `su(2)` with the weights `(1, 0)` of one half alone, and no matter. -/
def chiralModel : Candidate := ⟨2, skewTraceless2, 2, 1, 0, 0, 0⟩

/-- `su(2)` with equal weights, four adjoint Weyl fermions and six adjoint real scalars. -/
def n4Model : Candidate := ⟨2, skewTraceless2, 2, 1, 1, 4, 6⟩

/-- `su(2)` with equal weights and no matter. -/
def ymModel : Candidate := ⟨2, skewTraceless2, 2, 1, 1, 0, 0⟩

/-- **`u(2)` fails the first predicate and no other.** -/
theorem u2Model_fails_P1_only : ¬ P1 u2Model ∧ P2 u2Model ∧ P3 u2Model := by
  refine ⟨?_, (P2_iff _).mpr rfl, (P3_iff _).mpr ⟨by decide, by decide⟩⟩
  intro h
  obtain ⟨_, Z₀, hmem, hne, hcent, _⟩ := u2_centralElement_counterexample
  exact hne (h Z₀ hmem hcent)

/-- **The weights `(1, 0)` fail the second predicate and no other.** -/
theorem chiralModel_fails_P2_only : P1 chiralModel ∧ ¬ P2 chiralModel ∧ P3 chiralModel := by
  refine ⟨fun _ hZ hc => su2_centre hZ hc, ?_, (P3_iff _).mpr ⟨by decide, by decide⟩⟩
  intro h
  have := (P2_iff _).mp h
  change (1 : ℝ) = 0 at this
  exact one_ne_zero this

/-- **Four adjoint Weyl fermions and six adjoint real scalars fail the third predicate and no
other.** -/
theorem n4Model_fails_P3_only : P1 n4Model ∧ P2 n4Model ∧ ¬ P3 n4Model := by
  refine ⟨fun _ hZ hc => su2_centre hZ hc, (P2_iff _).mpr rfl, ?_⟩
  intro h
  have := ((P3_iff _).mp h).2
  change 4 * 4 + 6 < 22 at this
  omega

/-- The one-loop beta function of that model is zero at every coupling, for every dual Coxeter
number. -/
theorem n4Model_beta_zero (hVee : ℕ) (g : ℝ) : oneLoopBetaFunction4D hVee 4 6 g = 0 := by
  unfold oneLoopBetaFunction4D
  norm_num

/-- `su(2)` with equal weights and no matter passes the three predicates. -/
theorem ymModel_all : P1 ymModel ∧ P2 ymModel ∧ P3 ymModel :=
  ⟨fun _ hZ hc => su2_centre hZ hc, (P2_iff _).mpr rfl, (P3_iff _).mpr ⟨by decide, by decide⟩⟩

/-- **THE THREE PREDICATES ARE INDEPENDENT**: no one of them follows from the other two. -/
theorem independence :
    (¬ ∀ c : Candidate, P2 c → P3 c → P1 c) ∧ (¬ ∀ c : Candidate, P1 c → P3 c → P2 c) ∧
      (¬ ∀ c : Candidate, P1 c → P2 c → P3 c) :=
  ⟨fun h => u2Model_fails_P1_only.1
      (h u2Model u2Model_fails_P1_only.2.1 u2Model_fails_P1_only.2.2),
    fun h => chiralModel_fails_P2_only.2.1
      (h chiralModel chiralModel_fails_P2_only.1 chiralModel_fails_P2_only.2.2),
    fun h => n4Model_fails_P3_only.2.2
      (h n4Model n4Model_fails_P3_only.1 n4Model_fails_P3_only.2.1)⟩

/-- **Every valid compact simple type passes the second and the third predicates**, with no matter
and equal weights. -/
theorem simple_types_pass (R : CompactSimpleRootType) (hR : R.isValid) (c : Candidate)
    (hv : c.hVee = R.dualCoxeter) (hab : c.a = c.b) (hW : c.NW = 0) (hS : c.NS = 0) :
    P2 c ∧ P3 c := by
  refine ⟨(P2_iff c).mpr hab, (P3_iff c).mpr ⟨?_, by rw [hW, hS]; norm_num⟩⟩
  have h := (all_compact_simple_positive_coxeter_and_asymptotic_freedom R hR).2.2.1
  rw [hv]
  omega

/-- **THE EXTENDED DIAGRAMS ARE POSITIVE.** The edge form of the extended diagram is positive on
every nonzero vector for `A r`, `B r` (`r ≥ 3`), `C r` (`r ≥ 2`), `D r` (`r ≥ 4`), `E₆`, `E₇`,
`E₈`, `F₄`, `G₂`, and for the duals of `F₄` and `G₂`. -/
theorem extended_diagrams_positive :
    (∀ (r : ℕ), 1 ≤ r → ∀ x : Fin r → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.A r) ((CartanMatrix.A r).mulVec (fun _ => 1)))
        (fun _ ↦ (((1 : ℤ)) : ℝ)) x) ∧
    (∀ (n : ℕ) (x : Fin (n + 3) → ℝ), x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.B (n + 3)) (Pi.single (1 : Fin (n + 3)) 1))
        (fun i ↦ (bComark (n + 3) i : ℝ)) x) ∧
    (∀ (n : ℕ) (x : Fin (n + 2) → ℝ), x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.C (n + 2)) (Pi.single (0 : Fin (n + 2)) 1))
        (fun i ↦ (cComark (n + 2) i : ℝ)) x) ∧
    (∀ (n : ℕ) (x : Fin (n + 4) → ℝ), x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.D (n + 4)) (Pi.single (1 : Fin (n + 4)) 1))
        (fun i ↦ (dComark (n + 4) i : ℝ)) x) ∧
    (∀ x : Fin 6 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.E 6) e6w) (fun i ↦ (e6a i : ℝ)) x) ∧
    (∀ x : Fin 7 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.E 7) e7w) (fun i ↦ (e7a i : ℝ)) x) ∧
    (∀ x : Fin 8 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.E 8) e8w) (fun i ↦ (e8a i : ℝ)) x) ∧
    (∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj CartanMatrix.F₄ f4w) (fun i ↦ (f4a i : ℝ)) x) ∧
    (∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj CartanMatrix.G₂ g2w) (fun i ↦ (g2a i : ℝ)) x) ∧
    (∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.F₄)ᵀ ((CartanMatrix.F₄)ᵀ.mulVec f4aDual))
        (fun i ↦ (f4aDual i : ℝ)) x) ∧
    (∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < edgeForm (affAdj (CartanMatrix.G₂)ᵀ ((CartanMatrix.G₂)ᵀ.mulVec g2aDual))
        (fun i ↦ (g2aDual i : ℝ)) x) :=
  ⟨A_edgeForm_pos, B_edgeForm_pos, C_edgeForm_pos, D_edgeForm_pos, e6_edgeForm_pos,
    e7_edgeForm_pos, e8_edgeForm_pos, f4_edgeForm_pos, g2_edgeForm_pos, f4Dual_edgeForm_pos,
    g2Dual_edgeForm_pos⟩

end Aperanton.ThreeGaugePredicates
