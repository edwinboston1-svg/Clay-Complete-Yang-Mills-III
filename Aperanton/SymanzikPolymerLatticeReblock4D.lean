/-
  Aperanton/SymanzikPolymerLatticeReblock4D.lean -- GENUINE 4D LATTICE SYMANZIK `R - 8 P`
  ORTHOGONALIZATION, `16`-SITE DYADIC SUBDIVISION `1` AND `1 / 4` SCALING IDENTITIES,
  NON-ASSUMED `2 - √3 < 1 / 2` POLYMER REBLOCKING CONTRACTION, AND EXACT `SPLR4` SHORT-POLYMER
  CONSERVATION & `localPatchAction4D` ROUTING ON `Site4D Nf → Site4D Nc`.

  Serves: DOCS/III-LATTICE-SYMANZIK-POLYMER-REBLOCK-CONTRACTION-4D-PREREGISTRATION.md
          (staked at 0389a1b85d, Section 4 addendum at c5fc6354aa, strictly before code).

  SUMMARY OF SECTIONS (`SPLR1`–`SPLR4`):
  - `SPLR1`: Exact 4D periodic-torus Frobenius parallelogram identity (zero Taylor truncation)
    for arbitrary antisymmetric 2-forms `F` (`curvOrthogQuad4D_eq_sum_grad_sq`), specializing both
    to `linCurv4D X` (`orthogSymanzikQuad4D_eq_sum_grad_sq`) and to non-abelian `latCurv4D a X`,
    where spatially constant non-commuting potentials `X(y, ρ) = A ρ` (`[A 0, A 1] ≠ 0`) witness
    `0 < curvPlaqQuad4D`, `curvRectQuad4D = 8 * curvPlaqQuad4D > 0`, and `curvOrthogQuad4D = 0`
    (`latCurv4D_const_eight_mul_and_pos`). Also defines `symanzikOrthogAction4D` (`R - 8 P`).
  - `SPLR2`: Genuine 4D lattice `1` (plaquette marginality `dyadic_subdiv_plaq_marginal_eq_one`,
    `16 * (1 / 4)² = 1`) and `1 / 4` (curvature-gradient contraction
    `dyadic_subdiv_grad_contraction_eq_quarter`, `16 * (1 / 8)² = 1 / 4`) identities summed over
    `Site4D Nf` (`Nf μ = 2 * Nc μ`) via `CovariantStapledBlockGauge4D.blockSiteEquiv`, plus the
    `plaqSum` / `symanzikRectAction4D` coupling transformation `dyadic_tree_coupling_matrix_step`.
  - `SPLR3`: Unconditional cyclic coordinate-halving span bound `2 * d_c ≤ d_f + 1`
    (`two_mul_coarseSpan_le_fineSpan_add_one`, valid even for wrapping polymers, with sharp witness
    at `d_c = 1, d_f = 1`), **non-assumed** Banach norm contraction
    `polymerBanachNorm_reblock_le_half` (`2 - √3 < 1 / 2` at `minSpan = 3`), and volume-normalized
    `sitePolymerNorm_reblock_le_half` (`16 * (2 - √3)³ < 1 / 2` at `minSpan = 7`), discharging
    `hreblock` in `kp_lattice_reblock_step_unconditional` and `dressedUVTube_lattice_reblock_step`.
  - `SPLR4`: Exact polymer sum conservation `reblockPolymer_sum_conservation` (zero dropped terms),
    sharp `ZMod 6` `{0, 2, 4}` counterexample `shortCoord_not_contained_zmod6`, unique covariant
    anchor bijection `shortPolymerEquivAnchorShape` (`3 * r₀ + 1 ≤ Nc μ`, so `7 ≤ Nc μ` at
    `r₀ = 2`), and exact routing `shortPolymerToPatch4D_sum_eq` into
    `DressedDobrushinColdBase4D.localPatchAction4D` with `Measure.OscBound` and volume-free
    `16 * sitePolymerNorm` supremum bounds (`shortPolymerToPatch4D_sup_and_osc_le`).

  CLASSICAL ATTRIBUTION (`W = 0`):
  Lüscher–Weisz Symanzik improvement (1985), Balaban block-averaging scaling (1984–1989), and
  Kotecký–Preiss polymer reblocking (1986) are classical (`W = 0`); only the exact 4D torus
  parallelogram identity, `blockSiteEquiv` lattice sums, unconditional cyclic span contraction,
  and exact `localPatchAction4D` routing in Lean 4 are earned here.

  WHAT IS NOT PROVED (LAW 51 CANDOR):
  `SPLR2` proves the exact `1` and `1 / 4` scaling on linearized Lie-algebra lattice fields across
  `blockSiteEquiv`, and `SPLR3`–`SPLR4` prove unconditional polymer reblocking contraction and
  exact `localPatchAction4D` routing given one-step `Φ_new` Peierls weights and small-field shifts.
  Proving the nonlinear saddle-point / Gaussian fluctuation remainder `|δ_rect| ≤ C_rect / β` and
  nucleated `Φ_new` Peierls bound from the 4D Haar integral over `CovariantStapledBlockGauge4D`
  belongs to Stage 2 (`M2.1`–`M2.5`). `(UNB)` and the 4D continuum mass gap are not proved here.
  Zero `sorry`, zero added axioms, zero `native_decide` on unbounded claims.
-/
import Aperanton.DressedDobrushinColdBase4D
import Aperanton.PlaquetteBCHSymanzikExpansion4D
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.PerturbativeUVDriftCone4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.SymanzikPolymerLatticeReblock4D

noncomputable section

open Finset MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D

/-! ## Section 1 (`SPLR1`): 4D Torus Parallelogram Identity & Non-Abelian `R - 8 P` Witness -/

/-- Linearized `1 × 2` rectangular holonomy around `(x, μ, ν)`
    (`2` steps along `μ`, `1` step along `ν`). -/
def linRectCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  X (x, μ) + X (shiftSite4D x μ, μ) + X (shiftSite4D (shiftSite4D x μ) μ, ν) -
    X (shiftSite4D (shiftSite4D x ν) μ, μ) - X (shiftSite4D x ν, μ) - X (x, ν)

/-- Every linearized `1 × 2` rectangular holonomy is the exact sum of the two adjacent unit
    plaquette curls `linCurv4D X x μ ν + linCurv4D X (shiftSite4D x μ) μ ν`
    (the shared interior bond cancels). -/
theorem linRectCurv4D_eq_add_shift {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    linRectCurv4D X x μ ν = linCurv4D X x μ ν + linCurv4D X (shiftSite4D x μ) μ ν := by
  have hcomm : shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
    rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single,
      shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
    abel_nf
  unfold linRectCurv4D linCurv4D
  rw [hcomm]
  abel_nf

/-- Plaquette Frobenius quadratic form `∑_{p : Plaquette4D N} ‖F p‖_F²` of any 2-form `F`. -/
def curvPlaqQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ p : Plaquette4D N, frobNorm (F p.1 p.2.1.1 p.2.1.2) ^ 2

/-- Adjacent-plaquette (`1 × 2` rectangular) Frobenius quadratic form of any 2-form `F`. -/
def curvRectQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ r : Rect1x2_4D N,
    frobNorm (F r.1 r.2.1.1 r.2.1.2 + F (shiftSite4D r.1 r.2.1.1) r.2.1.1 r.2.1.2) ^ 2

/-- Orthogonalized dimension-6 quadratic functional `8 * curvPlaqQuad4D F - curvRectQuad4D F`. -/
def curvOrthogQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  8 * curvPlaqQuad4D F - curvRectQuad4D F

/-- Quadratic linearized plaquette action `∑_{p : Plaquette4D N} ‖linCurv4D X p‖_F²`. -/
def linPlaqQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ p : Plaquette4D N, frobNorm (linCurv4D X p.1 p.2.1.1 p.2.1.2) ^ 2

/-- Quadratic linearized `1 × 2` rectangular action
    `∑_{r : Rect1x2_4D N} ‖linRectCurv4D X r‖_F²`. -/
def linRectQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ r : Rect1x2_4D N, frobNorm (linRectCurv4D X r.1 r.2.1.1 r.2.1.2) ^ 2

/-- Orthogonalized pure dimension-6 quadratic Symanzik functional
    `8 * linPlaqQuad4D X - linRectQuad4D X`. -/
def orthogSymanzikQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  8 * linPlaqQuad4D X - linRectQuad4D X

private lemma frobNorm_parallelogram {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A + B) ^ 2 + frobNorm (B - A) ^ 2 = 2 * frobNorm A ^ 2 + 2 * frobNorm B ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    ← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
    frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_symm B A]
  ring

private lemma frobNorm_neg_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (-A) = frobNorm A := by
  have h : (-A) = (-1 : ℝ) • A := by simp
  rw [h, frobNorm_smul, abs_neg, abs_one, one_mul]

private def distinctAxesEquivSum :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ⊕ { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃
      { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 } where
  toFun
    | Sum.inl pq => ⟨pq.1, ne_of_lt pq.2⟩
    | Sum.inr pq => ⟨(pq.1.2, pq.1.1), ne_of_gt pq.2⟩
  invFun μν :=
    if h : μν.1.1 < μν.1.2 then Sum.inl ⟨μν.1, h⟩
    else Sum.inr ⟨(μν.1.2, μν.1.1), lt_of_le_of_ne (not_lt.mp h) μν.2.symm⟩
  left_inv
    | Sum.inl pq => by simp [pq.2]
    | Sum.inr pq => by
      have hnot : ¬ pq.1.2 < pq.1.1 := asymm pq.2
      simp [hnot]
  right_inv μν := by
    by_cases h : μν.1.1 < μν.1.2 <;> simp [h]

private lemma sum_distinctAxes_eq_two_mul_orientedPlanes {g : Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ μ ν : Fin 4, g ν μ = g μ ν) :
    (∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 }, g μν.1.1 μν.1.2) =
      2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq.1.1 pq.1.2 := by
  rw [← Fintype.sum_equiv distinctAxesEquivSum
    (fun s : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ⊕ { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ↦
      Sum.elim (fun pq ↦ g pq.1.1 pq.1.2) (fun pq ↦ g pq.1.1 pq.1.2) s)
    (fun μν ↦ g μν.1.1 μν.1.2) fun s ↦ by
      cases s with
      | inl pq => rfl
      | inr pq => exact (hsym pq.1.1 pq.1.2).symm]
  rw [Fintype.sum_sum_type, two_mul]
  rfl

/-- **SPLR1a' (`curvOrthogQuad4D_eq_sum_grad_sq`):**
    Exact 4D periodic-torus Frobenius parallelogram identity for any antisymmetric 2-form `F`
    (`∀ x μ ν, F x ν μ = -F x μ ν`): `8 * curvPlaqQuad4D F - curvRectQuad4D F` equals
    `∑_{x : Site4D N} ∑_{μ ≠ ν} ‖F (shiftSite4D x μ) μ ν - F x μ ν‖_F²`. -/
theorem curvOrthogQuad4D_eq_sum_grad_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hswap : ∀ (x : Site4D N) (μ ν : Fin 4), F x ν μ = -F x μ ν) :
    curvOrthogQuad4D F =
      ∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 - F x μν.1.1 μν.1.2) ^ 2 := by
  unfold curvOrthogQuad4D curvPlaqQuad4D curvRectQuad4D
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrect_exp :
      (∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F x μν.1.1 μν.1.2 + F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2) ^ 2) +
      (∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 - F x μν.1.1 μν.1.2) ^ 2) =
      ∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        (2 * frobNorm (F x μν.1.1 μν.1.2) ^ 2 +
          2 * frobNorm (F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μν _ ↦ frobNorm_parallelogram _ _
  have hshift_sum :
      (∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2) ^ 2) =
      ∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F x μν.1.1 μν.1.2) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Site4D N))]
    refine Finset.sum_congr rfl fun μν _ ↦ ?_
    exact Fintype.sum_equiv (Equiv.addRight (Pi.single μν.1.1 1)) _ _ fun x ↦ by
      rw [shiftSite4D_eq_add_single]
      rfl
  have h4_eq_8 :
      (∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        (2 * frobNorm (F x μν.1.1 μν.1.2) ^ 2 +
          2 * frobNorm (F (shiftSite4D x μν.1.1) μν.1.1 μν.1.2) ^ 2)) =
      8 * ∑ x : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        frobNorm (F x pq.1.1 pq.1.2) ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hshift_sum]
    have h2 : ∀ x : Site4D N,
        (∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
          frobNorm (F x μν.1.1 μν.1.2) ^ 2) =
        2 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          frobNorm (F x pq.1.1 pq.1.2) ^ 2 := fun x ↦
      sum_distinctAxes_eq_two_mul_orientedPlanes
        (g := fun μ ν ↦ frobNorm (F x μ ν) ^ 2) fun μ ν ↦ by
          rw [hswap x ν μ, frobNorm_neg_eq]
    simp_rw [h2, ← Finset.mul_sum]
    ring
  linarith

private lemma orthogSymanzikQuad4D_eq_curvOrthogQuad4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    orthogSymanzikQuad4D X = curvOrthogQuad4D (linCurv4D X) := by
  unfold orthogSymanzikQuad4D curvOrthogQuad4D linPlaqQuad4D curvPlaqQuad4D
    linRectQuad4D curvRectQuad4D
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [linRectCurv4D_eq_add_shift]

/-- **SPLR1a (`orthogSymanzikQuad4D_eq_sum_grad_sq`):**
    Exact 4D periodic-torus decomposition (zero Taylor truncation, valid on every torus `N`):
    `8 * linPlaqQuad4D X - linRectQuad4D X` equals the sum of squared discrete curvature
    differences `∑_{x : Site4D N} ∑_{μ ≠ ν} ‖linCurv4D X (shiftSite4D x μ) μ ν -
    linCurv4D X x μ ν‖_F²`. -/
theorem orthogSymanzikQuad4D_eq_sum_grad_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    orthogSymanzikQuad4D X =
      ∑ x : Site4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (linCurv4D X (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          linCurv4D X x μν.1.1 μν.1.2) ^ 2 := by
  rw [orthogSymanzikQuad4D_eq_curvOrthogQuad4D]
  exact curvOrthogQuad4D_eq_sum_grad_sq (linCurv4D X) (linCurv4D_swap X)

theorem orthogSymanzikQuad4D_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ orthogSymanzikQuad4D X := by
  rw [orthogSymanzikQuad4D_eq_sum_grad_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **SPLR1b' (`curvRectQuad4D_eq_eight_mul_of_shift_const`):**
    For any antisymmetric 2-form `F` that is shift-constant along its first axis,
    `curvRectQuad4D F = 8 * curvPlaqQuad4D F` and `curvOrthogQuad4D F = 0`. -/
theorem curvRectQuad4D_eq_eight_mul_of_shift_const
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hswap : ∀ (x : Site4D N) (μ ν : Fin 4), F x ν μ = -F x μ ν)
    (hconst : ∀ (x : Site4D N) (μ ν : Fin 4), F (shiftSite4D x μ) μ ν = F x μ ν) :
    curvRectQuad4D F = 8 * curvPlaqQuad4D F ∧ curvOrthogQuad4D F = 0 := by
  have ho : curvOrthogQuad4D F = 0 := by
    rw [curvOrthogQuad4D_eq_sum_grad_sq F hswap]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun μν _ ↦ ?_
    rw [hconst x μν.1.1 μν.1.2, sub_self, frobNorm_zero, zero_pow two_ne_zero]
  refine ⟨?_, ho⟩
  unfold curvOrthogQuad4D at ho
  linarith

/-- **SPLR1b (`linRectQuad4D_eq_eight_mul_of_shift_const`):**
    Specialization of `curvRectQuad4D_eq_eight_mul_of_shift_const` to `linCurv4D X`. -/
theorem linRectQuad4D_eq_eight_mul_of_shift_const
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hconst : ∀ (x : Site4D N) (μ ν : Fin 4),
      linCurv4D X (shiftSite4D x μ) μ ν = linCurv4D X x μ ν) :
    linRectQuad4D X = 8 * linPlaqQuad4D X ∧ orthogSymanzikQuad4D X = 0 := by
  have ho : orthogSymanzikQuad4D X = 0 := by
    rw [orthogSymanzikQuad4D_eq_curvOrthogQuad4D]
    exact (curvRectQuad4D_eq_eight_mul_of_shift_const (linCurv4D X) (linCurv4D_swap X) hconst).2
  refine ⟨?_, ho⟩
  unfold orthogSymanzikQuad4D at ho
  linarith

/-- **SPLR1c (`latCurv4D_const_eight_mul_and_pos` — NON-VACUOUS NON-ABELIAN WITNESS):**
    Unlike abelian `linCurv4D` (whose constant curl vanishes on a periodic torus), a spatially
    uniform non-commuting gluon potential `X(y, ρ) = A ρ` (`[A 0, A 1] ≠ 0`, `a ≠ 0`) has strictly
    positive non-abelian curvature `0 < curvPlaqQuad4D (latCurv4D a X)` AND satisfies
    `curvRectQuad4D (latCurv4D a X) = 8 * curvPlaqQuad4D (latCurv4D a X) > 0` while
    `curvOrthogQuad4D (latCurv4D a X) = 0`. -/
theorem latCurv4D_const_eight_mul_and_pos
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    {a : ℝ} (ha : a ≠ 0) (A : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hcomm : lieBrack (A 0) (A 1) ≠ 0) :
    let X : Link4D N → Matrix (Fin d) (Fin d) ℂ := fun e ↦ A e.2
    0 < curvPlaqQuad4D (latCurv4D a X) ∧
      curvRectQuad4D (latCurv4D a X) = 8 * curvPlaqQuad4D (latCurv4D a X) ∧
      curvOrthogQuad4D (latCurv4D a X) = 0 := by
  intro X
  have hconst : ∀ (x : Site4D N) (μ ν : Fin 4),
      latCurv4D a X (shiftSite4D x μ) μ ν = latCurv4D a X x μ ν := by
    intro x μ ν
    rw [(latCurv4D_const_eq_commutator a A (shiftSite4D x μ) μ ν).2.2,
      (latCurv4D_const_eq_commutator a A x μ ν).2.2]
  obtain ⟨h8, ho⟩ :=
    curvRectQuad4D_eq_eight_mul_of_shift_const (latCurv4D a X) (latCurv4D_swap a X) hconst
  have hpos : 0 < curvPlaqQuad4D (latCurv4D a X) := by
    unfold curvPlaqQuad4D
    let p₀ : Plaquette4D N := ((0 : Site4D N), ⟨(0, 1), by decide⟩)
    have hp₀_ne : latCurv4D a X p₀.1 p₀.2.1.1 p₀.2.1.2 ≠ 0 := by
      change latCurv4D a X 0 0 1 ≠ 0
      rw [(latCurv4D_const_eq_commutator a A 0 0 1).2.2]
      exact smul_ne_zero ha hcomm
    have hp₀_pos : 0 < frobNorm (latCurv4D a X p₀.1 p₀.2.1.1 p₀.2.1.2) ^ 2 :=
      sq_pos_of_pos (frobNorm_pos_iff.mpr hp₀_ne)
    exact lt_of_lt_of_le hp₀_pos (Finset.single_le_sum
      (f := fun p : Plaquette4D N ↦ frobNorm (latCurv4D a X p.1 p.2.1.1 p.2.1.2) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p₀))
  exact ⟨hpos, h8, ho⟩

/-! ## Section 2 (`SPLR2`): Lattice `1` & `1 / 4` Dyadic Subdivision Across `blockSiteEquiv` -/

/-- Coarse block origin `x ∈ Site4D Nc` containing fine site `y ∈ Site4D Nf`
    under `Nf μ = 2 * Nc μ`. -/
def coarseOfFineSite {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) : Site4D Nc :=
  ((blockSiteEquiv hNf).symm y).1

private lemma coarseOfFineSite_blockSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (η : Fin 4 → Bool) :
    coarseOfFineSite hNf (blockSite4D (Nf := Nf) x η) = x := by
  unfold coarseOfFineSite
  change ((blockSiteEquiv hNf).symm (blockSiteEquiv hNf (x, η))).1 = x
  rw [Equiv.symm_apply_apply]

/-- Half-spacing subdivided plaquette curvature `(1 / 4) • F_c(x)` on each of the `16` fine sites
    of cell `x`. -/
def subdivCellCurv4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (F_c : Site4D Nc → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 4 : ℝ) • F_c (coarseOfFineSite hNf y) μ ν

/-- Half-spacing subdivided curvature difference `(1 / 8) • Δ_μ F_c(x)` on each of the `16` fine
    sites of cell `x`. -/
def subdivCellGrad4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {d : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (F_c : Site4D Nc → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D Nf) (μ ν : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 8 : ℝ) • (F_c (shiftSite4D (coarseOfFineSite hNf y) μ) μ ν -
    F_c (coarseOfFineSite hNf y) μ ν)

private lemma card_bool4_eq_16 : Fintype.card (Fin 4 → Bool) = 16 := by decide

/-- **SPLR2a (`dyadic_subdiv_plaq_marginal_eq_one`):**
    Genuine 4D lattice marginality (`16 * (1 / 4)² = 1`): summing `subdivCellCurv4D hNf F_c`
    squared over all `Plaquette4D Nf` on `Nf = 2 * Nc` equals `1 *` the coarse plaquette sum on
    `Plaquette4D Nc`. -/
theorem dyadic_subdiv_plaq_marginal_eq_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {d : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (F_c : Site4D Nc → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    (∑ p : Plaquette4D Nf, frobNorm (subdivCellCurv4D hNf F_c p.1 p.2.1.1 p.2.1.2) ^ 2) =
      ∑ q : Plaquette4D Nc, frobNorm (F_c q.1 q.2.1.1 q.2.1.2) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv (blockSiteEquiv hNf)
    (fun xη : Site4D Nc × (Fin 4 → Bool) ↦
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        frobNorm ((1 / 4 : ℝ) • F_c xη.1 pq.1.1 pq.1.2) ^ 2)
    (fun y : Site4D Nf ↦
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        frobNorm (subdivCellCurv4D hNf F_c y pq.1.1 pq.1.2) ^ 2)
    (fun ⟨x, η⟩ ↦ by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      unfold subdivCellCurv4D
      change frobNorm ((1 / 4 : ℝ) • F_c x pq.1.1 pq.1.2) ^ 2 =
        frobNorm ((1 / 4 : ℝ) • F_c (coarseOfFineSite hNf (blockSite4D x η)) pq.1.1 pq.1.2) ^ 2
      rw [coarseOfFineSite_blockSite4D hNf x η])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_bool4_eq_16, nsmul_eq_mul]
  have h16 : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      frobNorm ((1 / 4 : ℝ) • F_c x pq.1.1 pq.1.2) ^ 2 =
        (1 / 16 : ℝ) * frobNorm (F_c x pq.1.1 pq.1.2) ^ 2 := fun pq ↦ by
    rw [frobNorm_smul]
    norm_num
    ring
  simp_rw [h16, ← Finset.mul_sum]
  ring

/-- **SPLR2b (`dyadic_subdiv_grad_contraction_eq_quarter`):**
    Genuine 4D lattice `1 / 4` contraction (`16 * (1 / 8)² = 1 / 4`): summing
    `subdivCellGrad4D hNf F_c` squared over `Site4D Nf` on `Nf = 2 * Nc` equals `(1 / 4) *` the
    coarse curvature-difference sum on `Site4D Nc`. -/
theorem dyadic_subdiv_grad_contraction_eq_quarter
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {d : ℕ}
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (F_c : Site4D Nc → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    (∑ y : Site4D Nf, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (subdivCellGrad4D hNf F_c y μν.1.1 μν.1.2) ^ 2) =
      (1 / 4 : ℝ) * ∑ x : Site4D Nc, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2) ^ 2 := by
  rw [← Fintype.sum_equiv (blockSiteEquiv hNf)
    (fun xη : Site4D Nc × (Fin 4 → Bool) ↦
      ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm ((1 / 8 : ℝ) • (F_c (shiftSite4D xη.1 μν.1.1) μν.1.1 μν.1.2 -
          F_c xη.1 μν.1.1 μν.1.2)) ^ 2)
    (fun y : Site4D Nf ↦
      ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (subdivCellGrad4D hNf F_c y μν.1.1 μν.1.2) ^ 2)
    (fun ⟨x, η⟩ ↦ by
      refine Finset.sum_congr rfl fun μν _ ↦ ?_
      unfold subdivCellGrad4D
      have hc : coarseOfFineSite hNf (blockSite4D (Nf := Nf) x η) = x :=
        coarseOfFineSite_blockSite4D hNf x η
      change frobNorm ((1 / 8 : ℝ) •
          (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 - F_c x μν.1.1 μν.1.2)) ^ 2 =
        frobNorm ((1 / 8 : ℝ) •
          (F_c (shiftSite4D (coarseOfFineSite hNf (blockSite4D x η)) μν.1.1) μν.1.1 μν.1.2 -
            F_c (coarseOfFineSite hNf (blockSite4D x η)) μν.1.1 μν.1.2)) ^ 2
      rw [hc])]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : Site4D Nc,
      (∑ _η : Fin 4 → Bool, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm ((1 / 8 : ℝ) • (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2)) ^ 2) =
      (1 / 4 : ℝ) * ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2) ^ 2 := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, card_bool4_eq_16, nsmul_eq_mul]
    have h64 : ∀ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        frobNorm ((1 / 8 : ℝ) • (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2)) ^ 2 =
        (1 / 64 : ℝ) * frobNorm (F_c (shiftSite4D x μν.1.1) μν.1.1 μν.1.2 -
          F_c x μν.1.1 μν.1.2) ^ 2 := fun μν ↦ by
      rw [frobNorm_smul]
      norm_num
      ring
    simp_rw [h64, ← Finset.mul_sum]
    ring
  simp_rw [hrow, ← Finset.mul_sum]

/-- Orthogonalized nonlinear Symanzik action `symanzikRectAction4D s U - 8 * plaqSum s U` whose
    `O(a⁴)` constant-curvature projection vanishes identically, preventing `+6 c_rect` pollution
    of `β`. -/
def symanzikOrthogAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) : ℝ :=
  symanzikRectAction4D s U - 8 * plaqSum s U

/-- **SPLR2c (`dyadic_tree_coupling_matrix_step`):**
    Exact upper-triangular `(β, c_rect) ↦ (β + 6 * c_rect, (1 / 4) * c_rect)` tree-level coupling
    transformation on `plaqSum` and `symanzikRectAction4D` resulting from `plaqSum ↦ 1 * plaqSum`
    and `symanzikOrthogAction4D ↦ (1 / 4) * symanzikOrthogAction4D`. -/
theorem dyadic_tree_coupling_matrix_step
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) (β c_rect : ℝ) :
    (β + 8 * c_rect) * plaqSum s U +
        c_rect * ((1 / 4 : ℝ) * symanzikOrthogAction4D s U) =
      (β + 6 * c_rect) * plaqSum s U + ((1 / 4 : ℝ) * c_rect) * symanzikRectAction4D s U := by
  unfold symanzikOrthogAction4D
  ring

theorem dressedBoltzmann4D_orthog_reparam {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (β_orth c_rect : ℝ)
    (K : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    dressedBoltzmann4D s (β_orth - 8 * c_rect) c_rect K U =
      wilsonBoltzmann4D s β_orth U *
        Real.exp (c_rect * symanzikOrthogAction4D s U + K U) := by
  unfold dressedBoltzmann4D symanzikPolymerTilt symanzikOrthogAction4D
  rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-! ## Section 3 (`SPLR3`): Unconditional 4D Lattice Polymer Reblocking Contraction -/

/-- **SPLR3a (`two_mul_torusTimeDist_div2_le`):**
    On any doubled cyclic ring `ZMod (2 * n)` (`a, b < 2 * n`), halving coordinates satisfies
    `2 * torusTimeDist n (a / 2) (b / 2) ≤ torusTimeDist (2 * n) a b + 1` unconditionally
    (even across periodic wrap-around!). -/
private theorem two_mul_torusTimeDist_div2_le {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    2 * torusTimeDist n (a / 2) (b / 2) ≤ torusTimeDist (2 * n) a b + 1 := by
  unfold torusTimeDist Nat.dist
  omega

/-- Sharp witness at `n = 4, a = 1, b = 2`: `torusTimeDist 4 0 1 = 1` and `torusTimeDist 8 1 2 = 1`,
    attaining `2 * 1 = 1 + 1` with equality and proving that span-`1` polymers (`d_c = 1`) do NOT
    expand in span without the range-`r₀ = 2` (`span ≥ 3`) cutoff! -/
theorem two_mul_torusTimeDist_div2_sharp_witness :
    torusTimeDist 4 (1 / 2) (2 / 2) = 1 ∧ torusTimeDist 8 1 2 = 1 := by
  decide

/-- Pairwise cyclic `ℓ^∞` distance between two sites on `Site4D N`. -/
def torusPairDist4D {N : Fin 4 → ℕ} (x y : Site4D N) : ℕ :=
  Finset.univ.sup fun μ : Fin 4 ↦ torusTimeDist (N μ) (x μ).val (y μ).val

/-- Cyclic `ℓ^∞` diameter ("span") of a finite polymer `S : Finset (Site4D N)`. -/
def torusSpan4D (N : Fin 4 → ℕ) (S : Finset (Site4D N)) : ℕ :=
  (S ×ˢ S).sup fun p ↦ torusPairDist4D p.1 p.2

/-- Coarse polymer projection `γ ↦ γ.image (coarseOfFineSite hNf)` from `Site4D Nf`
    to `Site4D Nc`. -/
def coarsePolymerProj {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (γ : Finset (Site4D Nf)) : Finset (Site4D Nc) :=
  γ.image (coarseOfFineSite hNf)

private lemma coarseOfFineSite_val {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nf) (μ : Fin 4) :
    (coarseOfFineSite hNf y μ).val = (y μ).val / 2 := by
  have hy : (y μ).val < Nf μ := ZMod.val_lt (y μ)
  have hdiv : (y μ).val / 2 < Nc μ := by have := hNf μ; omega
  change ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))).val = (y μ).val / 2
  exact ZMod.val_natCast_of_lt hdiv

/-- **SPLR3b (`two_mul_coarseSpan_le_fineSpan_add_one`):**
    For every fine polymer `γ : Finset (Site4D Nf)` on `Nf μ = 2 * Nc μ`,
    `2 * torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ torusSpan4D Nf γ + 1`. -/
theorem two_mul_coarseSpan_le_fineSpan_add_one
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (γ : Finset (Site4D Nf)) :
    2 * torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ torusSpan4D Nf γ + 1 := by
  have hpair : ∀ y₁ ∈ γ, ∀ y₂ ∈ γ,
      2 * torusPairDist4D (coarseOfFineSite hNf y₁) (coarseOfFineSite hNf y₂) ≤
        torusSpan4D Nf γ + 1 := by
    intro y₁ hy₁ y₂ hy₂
    have hmem : (y₁, y₂) ∈ γ ×ˢ γ := Finset.mem_product.mpr ⟨hy₁, hy₂⟩
    have hp_le : torusPairDist4D y₁ y₂ ≤ torusSpan4D Nf γ :=
      Finset.le_sup (f := fun p : Site4D Nf × Site4D Nf ↦ torusPairDist4D p.1 p.2) hmem
    have hsup_c : torusPairDist4D (coarseOfFineSite hNf y₁) (coarseOfFineSite hNf y₂) ≤
        (torusSpan4D Nf γ + 1) / 2 := by
      unfold torusPairDist4D
      refine Finset.sup_le fun μ _ ↦ ?_
      have hμ_le : torusTimeDist (Nf μ) (y₁ μ).val (y₂ μ).val ≤
          torusPairDist4D y₁ y₂ :=
        Finset.le_sup (f := fun ρ : Fin 4 ↦ torusTimeDist (Nf ρ) (y₁ ρ).val (y₂ ρ).val)
          (Finset.mem_univ μ)
      rw [coarseOfFineSite_val hNf y₁ μ, coarseOfFineSite_val hNf y₂ μ]
      have ha : (y₁ μ).val < 2 * Nc μ := by rw [← hNf μ]; exact ZMod.val_lt (y₁ μ)
      have hb : (y₂ μ).val < 2 * Nc μ := by rw [← hNf μ]; exact ZMod.val_lt (y₂ μ)
      have h2 := two_mul_torusTimeDist_div2_le ha hb
      rw [← hNf μ] at h2
      omega
    omega
  have hsup : torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ (torusSpan4D Nf γ + 1) / 2 := by
    change ((coarsePolymerProj hNf γ ×ˢ coarsePolymerProj hNf γ).sup
      fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2) ≤ (torusSpan4D Nf γ + 1) / 2
    unfold coarsePolymerProj
    refine Finset.sup_le fun q hq ↦ ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := Finset.mem_image.mp hq1
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := Finset.mem_image.mp hq2
    rw [← hy₁_eq, ← hy₂_eq]
    have h2 := hpair y₁ hy₁ y₂ hy₂
    omega
  omega

theorem coarseSpan_add_two_le_fineSpan_of_ge_three
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {γ : Finset (Site4D Nf)}
    (h3 : 3 ≤ torusSpan4D Nc (coarsePolymerProj hNf γ)) :
    torusSpan4D Nc (coarsePolymerProj hNf γ) + 2 ≤ torusSpan4D Nf γ := by
  have h := two_mul_coarseSpan_le_fineSpan_add_one hNf γ
  omega

/-- Coarse-grained polymer activity summing `K_old γ` over all fine polymers `γ` projecting to
    `Γ_c` for non-local coarse polymers (`minSpan ≤ torusSpan4D Nc Γ_c`). -/
def reblockPolymerActivity {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (minSpan : ℕ)
    (K_old : Finset (Site4D Nf) → ℝ) (Γ_c : Finset (Site4D Nc)) : ℝ :=
  if minSpan ≤ torusSpan4D Nc Γ_c then
    ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nf) ↦ coarsePolymerProj hNf γ = Γ_c),
      K_old γ
  else 0

private lemma exp_neg_two_kappaBanachUV_lt_half :
    Real.exp (-2 * kappaBanachUV) = 2 - Real.sqrt 3 ∧
      2 - Real.sqrt 3 < 1 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2p : 0 < 2 + Real.sqrt 3 := by linarith
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    calc (2 + Real.sqrt 3) * (2 - Real.sqrt 3)
        = 4 - (Real.sqrt 3) ^ 2 := by ring
      _ = 4 - 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 1 := by norm_num
  have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
    inv_eq_of_mul_eq_one_right hprod
  have hexp : Real.exp (-2 * kappaBanachUV) = 2 - Real.sqrt 3 := by
    unfold kappaBanachUV kappaInf
    have hmul : -2 * ((1 / 2 : ℝ) * Real.log (2 + Real.sqrt 3)) =
        -Real.log (2 + Real.sqrt 3) := by ring
    rw [hmul, Real.exp_neg, Real.exp_log h2p, hinv]
  have hgt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hexp, by linarith⟩

/-- **SPLR3c (`polymerBanachNorm_reblock_le_half` — NON-ASSUMED 4D POLYMER CONTRACTION):**
    On every doubled 4D torus `Nf μ = 2 * Nc μ`, pushing any fine polymer activity `K_old` forward
    to coarse polymers of span `≥ 3` (`reblockPolymerActivity hNf 3 K_old`) contracts
    `polymerBanachNorm kappaBanachUV` by at least `2 - √3 < 1 / 2` **without any assumed
    `hreblock` hypothesis**! -/
theorem polymerBanachNorm_reblock_le_half
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (K_old : Finset (Site4D Nf) → ℝ) :
    polymerBanachNorm kappaBanachUV (torusSpan4D Nc) (reblockPolymerActivity hNf 3 K_old) ≤
      (2 - Real.sqrt 3) * polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old ∧
    polymerBanachNorm kappaBanachUV (torusSpan4D Nc) (reblockPolymerActivity hNf 3 K_old) ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
  have hk_pos : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
  obtain ⟨hexp_eq, hlt_half⟩ := exp_neg_two_kappaBanachUV_lt_half
  let wFine (γ : Finset (Site4D Nf)) : ℝ :=
    (2 - Real.sqrt 3) * (|K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)))
  have hmain : polymerBanachNorm kappaBanachUV (torusSpan4D Nc)
        (reblockPolymerActivity hNf 3 K_old) ≤
      (2 - Real.sqrt 3) * polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    unfold polymerBanachNorm reblockPolymerActivity
    have hterm : ∀ Γ_c : Finset (Site4D Nc),
        |(if 3 ≤ torusSpan4D Nc Γ_c then
            ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ
          else 0)| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) ≤
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine γ := by
      intro Γ_c
      split_ifs with h3
      · calc |∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ| *
              Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ))
            ≤ (∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|) *
                Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
          _ = ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c),
                |K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine γ := by
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
              have h3' : 3 ≤ torusSpan4D Nc (coarsePolymerProj hNf γ) := hproj ▸ h3
              have hspan := coarseSpan_add_two_le_fineSpan_of_ge_three hNf h3'
              rw [hproj] at hspan
              have hspan_r : (torusSpan4D Nc Γ_c : ℝ) ≤ (torusSpan4D Nf γ : ℝ) - 2 := by
                have hc : (torusSpan4D Nc Γ_c : ℝ) + 2 ≤ (torusSpan4D Nf γ : ℝ) := by
                  exact_mod_cast hspan
                linarith
              have hexp_le : Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) ≤
                  (2 - Real.sqrt 3) * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)) := by
                rw [← hexp_eq, ← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                nlinarith
              calc |K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ))
                  ≤ |K_old γ| * ((2 - Real.sqrt 3) *
                      Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ))) :=
                    mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
                _ = wFine γ := by unfold wFine; ring
      · rw [abs_zero, zero_mul]
        exact Finset.sum_nonneg fun γ _ ↦ by
          have h2s : 0 ≤ 2 - Real.sqrt 3 := by rw [← hexp_eq]; exact (Real.exp_pos _).le
          unfold wFine
          positivity
    refine (Finset.sum_le_sum fun Γ_c _ ↦ hterm Γ_c).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) wFine
  refine ⟨hmain, hmain.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hlt_half.le
    (polymerBanachNorm_nonneg kappaBanachUV (torusSpan4D Nf) K_old)

/-- Volume-normalized per-site polymer Banach norm
    `(1 / |Site4D N|) * polymerBanachNorm κ (torusSpan4D N) K`, invariant under torus volume
    growth `2^m M₀ → ∞` for translation-invariant polymer gases. -/
def sitePolymerNorm (κ : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K : Finset (Site4D N) → ℝ) : ℝ :=
  (1 / (Fintype.card (Site4D N) : ℝ)) * polymerBanachNorm κ (torusSpan4D N) K

private lemma card_site4D_fine_eq_sixteen_mul
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
  rw [← Fintype.card_congr (blockSiteEquiv hNf), Fintype.card_prod, card_bool4_eq_16, mul_comm]

private lemma sixteen_mul_cube_two_sub_sqrt3_lt_half :
    Real.exp (-6 * kappaBanachUV) = (2 - Real.sqrt 3) ^ 3 ∧
      16 * (2 - Real.sqrt 3) ^ 3 < 1 / 3 ∧
      16 * (2 - Real.sqrt 3) ^ 3 < 1 / 2 := by
  obtain ⟨hexp2, _⟩ := exp_neg_two_kappaBanachUV_lt_half
  have hexp6 : Real.exp (-6 * kappaBanachUV) = (2 - Real.sqrt 3) ^ 3 := by
    have h6 : (-6 : ℝ) * kappaBanachUV = (3 : ℕ) * (-2 * kappaBanachUV) := by norm_num; ring
    rw [h6, Real.exp_nat_mul, hexp2]
  have hcube : (2 - Real.sqrt 3) ^ 3 = 26 - 15 * Real.sqrt 3 := by
    calc (2 - Real.sqrt 3) ^ 3
        = 8 - 12 * Real.sqrt 3 + 6 * (Real.sqrt 3) ^ 2 -
            (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
      _ = 26 - 15 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]; ring
  have hsq : (1247 / 720 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1247 / 720)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hexp6, by linarith, by linarith⟩

/-- **SPLR3c' (`sitePolymerNorm_reblock_le_half` — VOLUME-NORMALIZED CONTRACTION):**
    At patch threshold `minSpan = 7` (`r₀ = 6`), `sitePolymerNorm kappaBanachUV` contracts by
    `16 * (2 - √3)³ < 1 / 3 < 1 / 2` across `Site4D Nf → Site4D Nc` (`Nf = 2 * Nc`), compensating
    the `16×` coarse-versus-fine site-density factor with zero torus-volume dependence! -/
theorem sitePolymerNorm_reblock_le_half
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (K_old : Finset (Site4D Nf) → ℝ) :
    sitePolymerNorm kappaBanachUV Nc (reblockPolymerActivity hNf 7 K_old) ≤
      16 * (2 - Real.sqrt 3) ^ 3 * sitePolymerNorm kappaBanachUV Nf K_old ∧
    sitePolymerNorm kappaBanachUV Nc (reblockPolymerActivity hNf 7 K_old) ≤
      (1 / 2 : ℝ) * sitePolymerNorm kappaBanachUV Nf K_old := by
  have hk_pos : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
  obtain ⟨hexp6, _, hlt_half⟩ := sixteen_mul_cube_two_sub_sqrt3_lt_half
  let wFine6 (γ : Finset (Site4D Nf)) : ℝ :=
    (2 - Real.sqrt 3) ^ 3 * (|K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)))
  have hraw : polymerBanachNorm kappaBanachUV (torusSpan4D Nc)
        (reblockPolymerActivity hNf 7 K_old) ≤
      (2 - Real.sqrt 3) ^ 3 * polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    unfold polymerBanachNorm reblockPolymerActivity
    have hterm : ∀ Γ_c : Finset (Site4D Nc),
        |(if 7 ≤ torusSpan4D Nc Γ_c then
            ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ
          else 0)| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) ≤
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine6 γ := by
      intro Γ_c
      split_ifs with h7
      · calc |∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), K_old γ| *
              Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ))
            ≤ (∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|) *
                Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
          _ = ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c),
                |K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), wFine6 γ := by
              refine Finset.sum_le_sum fun γ hγ ↦ ?_
              have hproj : coarsePolymerProj hNf γ = Γ_c := (Finset.mem_filter.mp hγ).2
              have h2 := two_mul_coarseSpan_le_fineSpan_add_one hNf γ
              rw [hproj] at h2
              have hspan : torusSpan4D Nc Γ_c + 6 ≤ torusSpan4D Nf γ := by omega
              have hspan_r : (torusSpan4D Nc Γ_c : ℝ) ≤ (torusSpan4D Nf γ : ℝ) - 6 := by
                have hc : (torusSpan4D Nc Γ_c : ℝ) + 6 ≤ (torusSpan4D Nf γ : ℝ) := by
                  exact_mod_cast hspan
                linarith
              have hexp_le : Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ)) ≤
                  (2 - Real.sqrt 3) ^ 3 * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)) := by
                rw [← hexp6, ← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                nlinarith
              calc |K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nc Γ_c : ℝ))
                  ≤ |K_old γ| * ((2 - Real.sqrt 3) ^ 3 *
                      Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ))) :=
                    mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
                _ = wFine6 γ := by unfold wFine6; ring
      · rw [abs_zero, zero_mul]
        exact Finset.sum_nonneg fun γ _ ↦ by
          have h2s : 0 ≤ (2 - Real.sqrt 3) ^ 3 := by rw [← hexp6]; exact (Real.exp_pos _).le
          unfold wFine6
          positivity
    refine (Finset.sum_le_sum fun Γ_c _ ↦ hterm Γ_c).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) wFine6
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    exact_mod_cast card_site4D_fine_eq_sixteen_mul hNf
  have hsite_nonneg : 0 ≤ sitePolymerNorm kappaBanachUV Nf K_old := by
    unfold sitePolymerNorm
    exact mul_nonneg (by positivity)
      (polymerBanachNorm_nonneg kappaBanachUV (torusSpan4D Nf) K_old)
  have hmain : sitePolymerNorm kappaBanachUV Nc (reblockPolymerActivity hNf 7 K_old) ≤
      16 * (2 - Real.sqrt 3) ^ 3 * sitePolymerNorm kappaBanachUV Nf K_old := by
    unfold sitePolymerNorm
    rw [hcard_eq]
    calc (1 / (Fintype.card (Site4D Nc) : ℝ)) *
            polymerBanachNorm kappaBanachUV (torusSpan4D Nc) (reblockPolymerActivity hNf 7 K_old)
        ≤ (1 / (Fintype.card (Site4D Nc) : ℝ)) *
            ((2 - Real.sqrt 3) ^ 3 *
              polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old) :=
          mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = 16 * (2 - Real.sqrt 3) ^ 3 *
            ((1 / (16 * (Fintype.card (Site4D Nc) : ℝ))) *
              polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old) := by
          field_simp [hcard_pos.ne']
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right hlt_half.le hsite_nonneg)⟩

/-- **SPLR3d (`kp_lattice_reblock_step_unconditional`):**
    Discharges `hreblock` of `KoteckyPreissSymanzikDress4D.kp_single_step_polymer_contraction` on
    the 4D lattice (`Nf μ = 2 * Nc μ`): **no `hreblock` hypothesis is assumed**! -/
theorem kp_lattice_reblock_step_unconditional
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (P : PolymerSystem (Finset (Site4D Nc)))
    (Φ_new : Finset (Site4D Nc) → ℂ)
    (K_old : Finset (Site4D Nf) → ℝ) {C_kp c_lf β : ℝ}
    (hKP : ∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ_new γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀)
    (hnew_peierls : (∑ γ : Finset (Site4D Nc), ‖Φ_new γ‖ * Real.exp (P.a γ) *
        Real.exp (kappaBanachUV * (torusSpan4D Nc γ : ℝ))) ≤ C_kp * Real.exp (-(c_lf * β)))
    (k : ℕ) :
    polymerBanachNorm kappaBanachUV (torusSpan4D Nc)
        (fun γ ↦ reblockPolymerActivity hNf 3 K_old γ + kpMajorant P Φ_new k γ) ≤
      (1 / 2 : ℝ) * polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old +
        C_kp * Real.exp (-(c_lf * β)) := by
  have htri := polymerBanachNorm_triangle kappaBanachUV (torusSpan4D Nc)
    (reblockPolymerActivity hNf 3 K_old) (kpMajorant P Φ_new k)
  have hreb := (polymerBanachNorm_reblock_le_half hNf K_old).2
  have hmaj : polymerBanachNorm kappaBanachUV (torusSpan4D Nc) (kpMajorant P Φ_new k) ≤
      C_kp * Real.exp (-(c_lf * β)) := by
    unfold polymerBanachNorm
    calc (∑ γ : Finset (Site4D Nc),
          |kpMajorant P Φ_new k γ| * Real.exp (kappaBanachUV * (torusSpan4D Nc γ : ℝ)))
        = ∑ γ : Finset (Site4D Nc),
            kpMajorant P Φ_new k γ * Real.exp (kappaBanachUV * (torusSpan4D Nc γ : ℝ)) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [abs_of_nonneg (kpMajorant_nonneg P Φ_new k γ)]
      _ ≤ ∑ γ : Finset (Site4D Nc),
            (‖Φ_new γ‖ * Real.exp (P.a γ)) *
              Real.exp (kappaBanachUV * (torusSpan4D Nc γ : ℝ)) :=
          Finset.sum_le_sum fun γ _ ↦
            mul_le_mul_of_nonneg_right (kp_pinned_depth_bound P Φ_new hKP k γ) (Real.exp_pos _).le
      _ ≤ C_kp * Real.exp (-(c_lf * β)) := hnew_peierls
  linarith

/-- **SPLR3e (`dressedUVTube_lattice_reblock_step`):**
    Concrete heterogeneous fine-to-coarse `DressedUVTube` invariance from `Site4D Nf`
    (`Nf = 2 * Nc`) to `Site4D Nc` with **neither `hreblock` nor `hK'` assumed as an input**! -/
theorem dressedUVTube_lattice_reblock_step
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {β_min C_rect C_kp c_lf : ℝ}
    (hβ_min : 0 < β_min) (hC_rect : 0 ≤ C_rect) (hC_kp : 0 ≤ C_kp) (hc_lf : 0 ≤ c_lf)
    {β c_rect β' δ_rect : ℝ}
    {K_old : Finset (Site4D Nf) → ℝ}
    (P : PolymerSystem (Finset (Site4D Nc)))
    (Φ_new : Finset (Site4D Nc) → ℂ) (k : ℕ)
    (htube : DressedUVTube (torusSpan4D Nf) β_min C_rect C_kp c_lf β c_rect K_old)
    (hβ'_floor : β_min ≤ β')
    (hβ'_le : β' ≤ 2 * β)
    (hδ_rect : |δ_rect| ≤ C_rect / β)
    (hKP : ∀ γ₀ : Finset (Site4D Nc),
      (∑ γ ∈ P.incompat γ₀, ‖Φ_new γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀)
    (hnew_peierls : (∑ γ : Finset (Site4D Nc), ‖Φ_new γ‖ * Real.exp (P.a γ) *
        Real.exp (kappaBanachUV * (torusSpan4D Nc γ : ℝ))) ≤ C_kp * Real.exp (-(c_lf * β))) :
    DressedUVTube (torusSpan4D Nc) β_min C_rect C_kp c_lf β' ((1 / 4 : ℝ) * c_rect + δ_rect)
      (fun γ ↦ reblockPolymerActivity hNf 3 K_old γ + kpMajorant P Φ_new k γ) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_min htube.hβ_floor
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ_min hβ'_floor
  have hratio : 1 / β ≤ 2 / β' := by
    rw [div_le_div_iff₀ hβ_pos hβ'_pos]; linarith
  have hrect_new : |(1 / 4 : ℝ) * c_rect + δ_rect| ≤ 4 * C_rect / β' := by
    have h1 : (1 / 4 : ℝ) * |c_rect| ≤ 2 * C_rect / β' := by
      calc (1 / 4 : ℝ) * |c_rect|
          ≤ (1 / 4 : ℝ) * (4 * C_rect / β) := by linarith [htube.hrect_bound]
        _ = C_rect * (1 / β) := by ring
        _ ≤ C_rect * (2 / β') := mul_le_mul_of_nonneg_left hratio hC_rect
        _ = 2 * C_rect / β' := by ring
    have h2 : |δ_rect| ≤ 2 * C_rect / β' := by
      calc |δ_rect| ≤ C_rect / β := hδ_rect
        _ = C_rect * (1 / β) := div_eq_mul_one_div _ _
        _ ≤ C_rect * (2 / β') := mul_le_mul_of_nonneg_left hratio hC_rect
        _ = 2 * C_rect / β' := by ring
    calc |(1 / 4 : ℝ) * c_rect + δ_rect|
        ≤ |(1 / 4 : ℝ) * c_rect| + |δ_rect| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |c_rect| + |δ_rect| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      _ ≤ 2 * C_rect / β' + 2 * C_rect / β' := by linarith
      _ = 4 * C_rect / β' := by ring
  have hpoly_step := kp_lattice_reblock_step_unconditional hNf P Φ_new K_old hKP hnew_peierls k
  have hexp_le : Real.exp (-(c_lf * β)) ≤ Real.exp (-(c_lf * β_min)) :=
    Real.exp_le_exp.mpr (by nlinarith [htube.hβ_floor])
  have hpoly_new : polymerBanachNorm kappaBanachUV (torusSpan4D Nc)
      (fun γ ↦ reblockPolymerActivity hNf 3 K_old γ + kpMajorant P Φ_new k γ) ≤
      2 * C_kp * Real.exp (-(c_lf * β_min)) := by
    nlinarith [htube.hpoly_bound, mul_le_mul_of_nonneg_left hexp_le hC_kp]
  exact ⟨hβ'_floor, hrect_new, hpoly_new⟩

/-! ## Section 4 (`SPLR4`): Exact Short-Polymer Conservation & `localPatchAction4D` Routing -/

/-- Coarse-grained short-polymer activity summing `W γ` over all fine polymers `γ` whose coarse
    projection `Γ_c` is non-empty and has cyclic span `≤ maxSpan` (never dropped to `0`!). -/
def reblockShortPolymerActivity {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (maxSpan : ℕ)
    (W : Finset (Site4D Nf) → ℝ) (Γ_c : Finset (Site4D Nc)) : ℝ :=
  if Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ maxSpan then
    ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nf) ↦ coarsePolymerProj hNf γ = Γ_c), W γ
  else 0

private lemma torusSpan4D_empty (N : Fin 4 → ℕ) : torusSpan4D N ∅ = 0 := by
  unfold torusSpan4D
  simp

private lemma filter_coarsePolymerProj_empty
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) :
    Finset.univ.filter (fun γ : Finset (Site4D Nf) ↦ coarsePolymerProj hNf γ = ∅) = {∅} := by
  ext γ
  simp [coarsePolymerProj]

/-- **SPLR4a (`reblockPolymer_sum_conservation` — ZERO DROPPED POLYMERS):**
    For every fine polymer map `W : Finset (Site4D Nf) → ℝ` and every patch range `r₀ : ℕ`,
    `∑_γ W γ` decomposes with exact equality into the vacuum term `W ∅`, the non-empty short
    polymers (`torusSpan4D Nc ≤ r₀`), and the long polymers (`r₀ + 1 ≤ torusSpan4D Nc`). -/
theorem reblockPolymer_sum_conservation
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (r₀ : ℕ) (W : Finset (Site4D Nf) → ℝ) :
    (∑ γ : Finset (Site4D Nf), W γ) =
      W ∅ +
        (∑ Γ_c : Finset (Site4D Nc), reblockShortPolymerActivity hNf r₀ W Γ_c) +
        (∑ Γ_c : Finset (Site4D Nc), reblockPolymerActivity hNf (r₀ + 1) W Γ_c) := by
  rw [← Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) W]
  have hfib : ∀ Γ_c : Finset (Site4D Nc),
      (∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), W γ) =
        (if Γ_c = ∅ then W ∅ else 0) +
          reblockShortPolymerActivity hNf r₀ W Γ_c +
          reblockPolymerActivity hNf (r₀ + 1) W Γ_c := by
    intro Γ_c
    by_cases h0 : Γ_c = ∅
    · subst h0
      rw [filter_coarsePolymerProj_empty hNf]
      simp [reblockShortPolymerActivity, reblockPolymerActivity, torusSpan4D_empty]
    · have hne : Γ_c.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases hr : torusSpan4D Nc Γ_c ≤ r₀
      · have hnot : ¬ (r₀ + 1 ≤ torusSpan4D Nc Γ_c) := by omega
        simp [h0, hne, hr, hnot, reblockShortPolymerActivity, reblockPolymerActivity]
      · have hge : r₀ + 1 ≤ torusSpan4D Nc Γ_c := by omega
        simp [h0, hr, hge, reblockShortPolymerActivity, reblockPolymerActivity]
  simp_rw [hfib, Finset.sum_add_distrib]
  simp

/-- **SPLR4b (`shortCoord_not_contained_zmod6` — SHARP `n = 6` EQUILATERAL-TRIANGLE FOIL):**
    On `ZMod 6`, `{0, 2, 4}` has pairwise cyclic distance `torusTimeDist 6 ≤ 2`, yet NO forward
    window `{a₀, a₀ + 1, a₀ + 2}` contains `{0, 2, 4}`, proving `7 ≤ Nc μ` (`3 * r₀ + 1 ≤ Nc μ`)
    is the sharp threshold for unique cube containment of span-`≤ 2` coarse polymers! -/
theorem shortCoord_not_contained_zmod6 :
    let S₆ : Finset (ZMod 6) := {0, 2, 4}
    (∀ u ∈ S₆, ∀ v ∈ S₆, torusTimeDist 6 u.val v.val ≤ 2) ∧
      ¬ ∃ a₀ : ZMod 6, ∀ u ∈ S₆, ∃ t : Fin 3, u = a₀ + (t.val : ZMod 6) := by
  decide

private lemma zmod_sub_val_cases {n : ℕ} [NeZero n] (u v : ZMod n) :
    v.val = u.val + (v - u).val ∨ v.val + n = u.val + (v - u).val := by
  have hcast : u + ((v - u).val : ZMod n) = v := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  simpa [hcast] using zmod_val_add_nat_cases u (ZMod.val_lt (v - u))

private lemma zmod_short_totality {n r₀ : ℕ} [NeZero n] {u v : ZMod n}
    (hdist : torusTimeDist n u.val v.val ≤ r₀) :
    (v - u).val ≤ r₀ ∨ (u - v).val ≤ r₀ := by
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  have hd1 := ZMod.val_lt (v - u)
  have hd2 := ZMod.val_lt (u - v)
  have hc1 := zmod_sub_val_cases u v
  have hc2 := zmod_sub_val_cases v u
  unfold torusTimeDist Nat.dist at hdist
  omega

private lemma zmod_short_antisymm {n r₀ : ℕ} [NeZero n] (hn : 2 * r₀ + 1 ≤ n)
    {u v : ZMod n} (h1 : (v - u).val ≤ r₀) (h2 : (u - v).val ≤ r₀) :
    u = v := by
  by_contra huv
  have hne1 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hne2 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hp1 : 0 < (v - u).val :=
    Nat.pos_of_ne_zero fun hz ↦ hne1 ((ZMod.val_eq_zero _).mp hz)
  have hp2 : 0 < (u - v).val :=
    Nat.pos_of_ne_zero fun hz ↦ hne2 ((ZMod.val_eq_zero _).mp hz)
  have hsum0 : ((v - u) + (u - v)).val = 0 := by
    have hz : (v - u) + (u - v) = 0 := by abel
    rw [hz, ZMod.val_zero]
  rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)] at hsum0
  omega

private lemma zmod_short_trans {n r₀ : ℕ} [NeZero n] (hn : 3 * r₀ + 1 ≤ n)
    {u v w : ZMod n} (hdist : torusTimeDist n u.val w.val ≤ r₀)
    (huv : (v - u).val ≤ r₀) (hwv : (w - v).val ≤ r₀) :
    (w - u).val ≤ r₀ := by
  have hwu_eq : w - u = (v - u) + (w - v) := by abel
  have hwu_le2 : (w - u).val ≤ 2 * r₀ := by
    rw [hwu_eq, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    omega
  rcases zmod_short_totality hdist with hwu | huw
  · exact hwu
  · by_cases heq : w = u
    · subst heq; simp
    · have hp1 : 0 < (w - u).val :=
        Nat.pos_of_ne_zero fun hz ↦ sub_ne_zero.mpr heq ((ZMod.val_eq_zero _).mp hz)
      have hp2 : 0 < (u - w).val :=
        Nat.pos_of_ne_zero fun hz ↦ sub_ne_zero.mpr (Ne.symm heq) ((ZMod.val_eq_zero _).mp hz)
      have hsum0 : ((w - u) + (u - w)).val = 0 := by
        have hz : (w - u) + (u - w) = 0 := by abel
        rw [hz, ZMod.val_zero]
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)] at hsum0
      omega

private lemma exists_shortAnchor1D_sub {n r₀ : ℕ} [NeZero n] (hn : 3 * r₀ + 1 ≤ n)
    {S : Finset (ZMod n)} (hspan : ∀ u ∈ S, ∀ v ∈ S, torusTimeDist n u.val v.val ≤ r₀) :
    ∀ T : Finset (ZMod n), T ⊆ S → T.Nonempty → ∃ a ∈ T, ∀ u ∈ T, (u - a).val ≤ r₀ := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
  | @insert x T _ ih =>
    intro hTS _
    by_cases hT : T.Nonempty
    · have hsub : T ⊆ S := (Finset.subset_insert x T).trans hTS
      obtain ⟨a, haT, ha_le⟩ := ih hsub hT
      have hxS : x ∈ S := hTS (Finset.mem_insert_self x T)
      have haS : a ∈ S := hsub haT
      rcases zmod_short_totality (hspan a haS x hxS) with hxa | hax
      · refine ⟨a, Finset.mem_insert_of_mem haT, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hxa
        · exact ha_le u huT
      · refine ⟨x, Finset.mem_insert_self x T, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huT
        · simp
        · exact zmod_short_trans hn (hspan x hxS u (hsub huT)) hax (ha_le u huT)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      exact ⟨x, Finset.mem_singleton_self x, fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu]; simp⟩

/-- Constructive 1D forward-window anchor on `ZMod n` for sets of cyclic diameter `≤ r₀`. -/
def anchorCoord1D {n : ℕ} [NeZero n] (r₀ : ℕ) (S : Finset (ZMod n)) : ZMod n :=
  ∑ a ∈ S.filter (fun a ↦ ∀ u ∈ S, (u - a).val ≤ r₀), a

private lemma anchorCoord1D_eq_of_mem {n r₀ : ℕ} [NeZero n] (hn : 2 * r₀ + 1 ≤ n)
    {S : Finset (ZMod n)} {a₀ : ZMod n} (ha₀ : a₀ ∈ S)
    (hle : ∀ u ∈ S, (u - a₀).val ≤ r₀) :
    anchorCoord1D r₀ S = a₀ := by
  have hflt : S.filter (fun a ↦ ∀ u ∈ S, (u - a).val ≤ r₀) = {a₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨ha, ha_le⟩ ↦ zmod_short_antisymm hn (ha_le a₀ ha₀) (hle a ha), ?_⟩
    rintro rfl
    exact ⟨ha₀, hle⟩
  unfold anchorCoord1D
  rw [hflt, Finset.sum_singleton]

attribute [irreducible] anchorCoord1D

private lemma anchorCoord1D_spec {n r₀ : ℕ} [NeZero n] (hn : 3 * r₀ + 1 ≤ n)
    {S : Finset (ZMod n)} (hne : S.Nonempty)
    (hspan : ∀ u ∈ S, ∀ v ∈ S, torusTimeDist n u.val v.val ≤ r₀) :
    anchorCoord1D r₀ S ∈ S ∧ ∀ u ∈ S, (u - anchorCoord1D r₀ S).val ≤ r₀ := by
  obtain ⟨a₀, ha₀, hle⟩ := exists_shortAnchor1D_sub hn hspan S Subset.rfl hne
  rw [anchorCoord1D_eq_of_mem (by omega) ha₀ hle]
  exact ⟨ha₀, hle⟩

/-- Constructive, translation-covariant 4D hypercube anchor of a polymer `Γ_c : Finset (Site4D Nc)`
    of cyclic span `≤ r₀`. -/
def anchorSite4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (r₀ : ℕ)
    (Γ_c : Finset (Site4D Nc)) : Site4D Nc :=
  fun μ ↦ anchorCoord1D r₀ (Γ_c.image (fun x ↦ x μ))

private lemma torusTimeDist_le_torusSpan4D {N : Fin 4 → ℕ} {S : Finset (Site4D N)}
    {x y : Site4D N} (hx : x ∈ S) (hy : y ∈ S) (μ : Fin 4) :
    torusTimeDist (N μ) (x μ).val (y μ).val ≤ torusSpan4D N S := by
  have hpair : torusPairDist4D (N := N) x y ≤ torusSpan4D N S := by
    unfold torusSpan4D
    exact Finset.le_sup (s := S ×ˢ S) (f := fun p ↦ torusPairDist4D (N := N) p.1 p.2)
      (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hcoord : torusTimeDist (N μ) (x μ).val (y μ).val ≤ torusPairDist4D (N := N) x y := by
    unfold torusPairDist4D
    exact Finset.le_sup (s := Finset.univ)
      (f := fun ρ : Fin 4 ↦ torusTimeDist (N ρ) (x ρ).val (y ρ).val) (Finset.mem_univ μ)
  exact hcoord.trans hpair

/-- **SPLR4c (`shortPolymer_mem_anchorCube`):**
    Whenever `∀ μ, 3 * r₀ + 1 ≤ Nc μ` (e.g. `7 ≤ Nc μ` at `r₀ = 2`), every non-empty coarse
    polymer `Γ_c` with `torusSpan4D Nc Γ_c ≤ r₀` lies inside the `[0, r₀]⁴` cube anchored at
    `anchorSite4D r₀ Γ_c`, and `anchorSite4D r₀` is translation-covariant! -/
theorem shortPolymer_mem_anchorCube
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    {Γ_c : Finset (Site4D Nc)} (hne : Γ_c.Nonempty) (hspan : torusSpan4D Nc Γ_c ≤ r₀) :
    (∀ y ∈ Γ_c, ∃ u : Fin 4 → Fin (r₀ + 1), y = offsetSite4D (anchorSite4D r₀ Γ_c) u) ∧
      ∀ v : Site4D Nc, anchorSite4D r₀ (Γ_c.image (· + v)) = anchorSite4D r₀ Γ_c + v := by
  have hcoord_span : ∀ (μ : Fin 4),
      ∀ u ∈ Γ_c.image (fun x ↦ x μ), ∀ w ∈ Γ_c.image (fun x ↦ x μ),
        torusTimeDist (Nc μ) u.val w.val ≤ r₀ := by
    intro μ u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact (torusTimeDist_le_torusSpan4D hx hy μ).trans hspan
  have hspec : ∀ μ : Fin 4,
      anchorSite4D r₀ Γ_c μ ∈ Γ_c.image (fun x ↦ x μ) ∧
        ∀ u ∈ Γ_c.image (fun x ↦ x μ), (u - anchorSite4D r₀ Γ_c μ).val ≤ r₀ :=
    fun μ ↦ anchorCoord1D_spec (hNc μ) (hne.image _) (hcoord_span μ)
  refine ⟨fun y hy ↦ ?_, fun v ↦ funext fun μ ↦ ?_⟩
  · refine ⟨fun μ ↦ ⟨(y μ - anchorSite4D r₀ Γ_c μ).val,
        Nat.lt_succ_of_le ((hspec μ).2 (y μ) (Finset.mem_image_of_mem _ hy))⟩, ?_⟩
    funext μ
    simp only [offsetSite4D]
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · change anchorCoord1D r₀ ((Γ_c.image (· + v)).image (fun x ↦ x μ)) =
      anchorSite4D r₀ Γ_c μ + v μ
    have himg : (Γ_c.image (· + v)).image (fun x ↦ x μ) =
        (Γ_c.image (fun x ↦ x μ)).image (· + v μ) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x μ, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x + v, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg]
    refine anchorCoord1D_eq_of_mem (by have := hNc μ; omega)
      (Finset.mem_image_of_mem _ (hspec μ).1) fun w hw ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hsub : (u + v μ) - (anchorSite4D r₀ Γ_c μ + v μ) = u - anchorSite4D r₀ Γ_c μ := by abel
    rw [hsub]
    exact (hspec μ).2 u hu

/-- Canonical non-empty polymer shape inside `[0, r₀]⁴` touching coordinate `0` on every axis `μ`
    (so every short coarse polymer factors uniquely as `(anchorSite4D, CanonicalPatchShape4D)`). -/
@[ext]
structure CanonicalPatchShape4D (r₀ : ℕ) where
  carrier : Finset (Fin 4 → Fin (r₀ + 1))
  nonempty : carrier.Nonempty
  coord_hits_zero : ∀ μ : Fin 4, ∃ u ∈ carrier, u μ = 0

private instance instFiniteCanonicalPatchShape4D (r₀ : ℕ) :
    Finite (CanonicalPatchShape4D r₀) :=
  Finite.of_injective (fun s ↦ s.carrier) fun _ _ h ↦ CanonicalPatchShape4D.ext h

instance instFintypeCanonicalPatchShape4D (r₀ : ℕ) : Fintype (CanonicalPatchShape4D r₀) :=
  Fintype.ofFinite (CanonicalPatchShape4D r₀)

private lemma offsetSite4D_injective {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hrN : ∀ μ : Fin 4, r₀ < Nc μ) (x₀ : Site4D Nc) :
    Function.Injective (offsetSite4D x₀ : (Fin 4 → Fin (r₀ + 1)) → Site4D Nc) := by
  intro u₁ u₂ h
  funext μ
  have hμ := congrArg (fun x : Site4D Nc ↦ x μ) h
  simp only [offsetSite4D, add_right_inj] at hμ
  have hv := congrArg ZMod.val hμ
  have hlt1 : (u₁ μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (u₁ μ).isLt) (hrN μ)
  have hlt2 : (u₂ μ).val < Nc μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (u₂ μ).isLt) (hrN μ)
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

private lemma torusSpan4D_image_offsetSite4D_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hrN : ∀ μ : Fin 4, r₀ < Nc μ) (x₀ : Site4D Nc)
    (c : Finset (Fin 4 → Fin (r₀ + 1))) :
    torusSpan4D Nc (c.image (offsetSite4D x₀)) ≤ r₀ := by
  unfold torusSpan4D
  refine Finset.sup_le fun ⟨x₁, x₂⟩ hp ↦ ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hp1
  obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hp2
  dsimp only
  unfold torusPairDist4D
  refine Finset.sup_le fun μ _ ↦ ?_
  have hn := hrN μ
  have hu1 : (u₁ μ).val ≤ r₀ := Nat.lt_succ_iff.mp (u₁ μ).isLt
  have hu2 : (u₂ μ).val ≤ r₀ := Nat.lt_succ_iff.mp (u₂ μ).isLt
  have ha := ZMod.val_lt (offsetSite4D x₀ u₁ μ)
  have hb := ZMod.val_lt (offsetSite4D x₀ u₂ μ)
  rcases Nat.le_total (u₁ μ).val (u₂ μ).val with h12 | h21
  · let d : ℕ := (u₂ μ).val - (u₁ μ).val
    have hd_lt : d < Nc μ := by omega
    have hadd : offsetSite4D x₀ u₁ μ + (d : ZMod (Nc μ)) = offsetSite4D x₀ u₂ μ := by
      simp only [offsetSite4D, add_assoc]
      congr 1
      rw [← Nat.cast_add]
      exact congrArg Nat.cast (Nat.add_sub_of_le h12)
    have hcases := zmod_val_add_nat_cases (offsetSite4D x₀ u₁ μ) hd_lt
    rw [hadd] at hcases
    unfold torusTimeDist Nat.dist
    omega
  · let d : ℕ := (u₁ μ).val - (u₂ μ).val
    have hd_lt : d < Nc μ := by omega
    have hadd : offsetSite4D x₀ u₂ μ + (d : ZMod (Nc μ)) = offsetSite4D x₀ u₁ μ := by
      simp only [offsetSite4D, add_assoc]
      congr 1
      rw [← Nat.cast_add]
      exact congrArg Nat.cast (Nat.add_sub_of_le h21)
    have hcases := zmod_val_add_nat_cases (offsetSite4D x₀ u₂ μ) hd_lt
    rw [hadd] at hcases
    unfold torusTimeDist Nat.dist
    omega

private lemma anchorSite4D_image_offsetSite4D
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ) (x₀ : Site4D Nc)
    (s : CanonicalPatchShape4D r₀) :
    anchorSite4D r₀ (s.carrier.image (offsetSite4D x₀)) = x₀ := by
  funext μ
  change anchorCoord1D r₀ ((s.carrier.image (offsetSite4D x₀)).image (fun x ↦ x μ)) = x₀ μ
  obtain ⟨u₀, hu₀, hu₀_zero⟩ := s.coord_hits_zero μ
  have hx₀_mem : x₀ μ ∈ (s.carrier.image (offsetSite4D x₀)).image (fun x ↦ x μ) := by
    refine Finset.mem_image.mpr ⟨offsetSite4D x₀ u₀, Finset.mem_image_of_mem _ hu₀, ?_⟩
    simp [offsetSite4D, hu₀_zero]
  refine anchorCoord1D_eq_of_mem (by have := hNc μ; omega) hx₀_mem fun w hw ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
  have hsub : offsetSite4D x₀ u μ - x₀ μ = ((u μ).val : ZMod (Nc μ)) := by
    simp [offsetSite4D]
  have hlt : (u μ).val < Nc μ := by
    have := Nat.lt_succ_iff.mp (u μ).isLt
    have := hNc μ
    omega
  rw [hsub, ZMod.val_natCast_of_lt hlt]
  exact Nat.lt_succ_iff.mp (u μ).isLt

private def shortShapeCarrier {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r₀ : ℕ) (Γ_c : Finset (Site4D Nc)) : Finset (Fin 4 → Fin (r₀ + 1)) :=
  Finset.univ.filter (fun u ↦ offsetSite4D (anchorSite4D r₀ Γ_c) u ∈ Γ_c)

@[simp]
private lemma mem_shortShapeCarrier {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r₀ : ℕ) (Γ_c : Finset (Site4D Nc)) (u : Fin 4 → Fin (r₀ + 1)) :
    u ∈ shortShapeCarrier r₀ Γ_c ↔ offsetSite4D (anchorSite4D r₀ Γ_c) u ∈ Γ_c := by
  unfold shortShapeCarrier
  simp

attribute [irreducible] shortShapeCarrier

private lemma shortShapeCarrier_nonempty {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    {Γ_c : Finset (Site4D Nc)} (hne : Γ_c.Nonempty) (hspan : torusSpan4D Nc Γ_c ≤ r₀) :
    (shortShapeCarrier r₀ Γ_c).Nonempty := by
  have ⟨y, hy⟩ := hne
  obtain ⟨u, rfl⟩ := (shortPolymer_mem_anchorCube hNc hne hspan).1 y hy
  exact ⟨u, (mem_shortShapeCarrier r₀ _ u).mpr hy⟩

private lemma shortShapeCarrier_coord_hits_zero {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    {Γ_c : Finset (Site4D Nc)} (hne : Γ_c.Nonempty) (hspan : torusSpan4D Nc Γ_c ≤ r₀)
    (μ : Fin 4) :
    ∃ u ∈ shortShapeCarrier r₀ Γ_c, u μ = 0 := by
  have hcoord_span : ∀ u ∈ Γ_c.image (fun x ↦ x μ), ∀ w ∈ Γ_c.image (fun x ↦ x μ),
      torusTimeDist (Nc μ) u.val w.val ≤ r₀ := by
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact (torusTimeDist_le_torusSpan4D hx hy μ).trans hspan
  have hx₀_mem : anchorSite4D r₀ Γ_c μ ∈ Γ_c.image (fun x ↦ x μ) :=
    (anchorCoord1D_spec (hNc μ) (hne.image _) hcoord_span).1
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hx₀_mem
  obtain ⟨u, rfl⟩ := (shortPolymer_mem_anchorCube hNc hne hspan).1 y hy
  refine ⟨u, (mem_shortShapeCarrier r₀ _ u).mpr hy, ?_⟩
  change offsetSite4D (anchorSite4D r₀ _) u μ = anchorSite4D r₀ _ μ at hy_eq
  simp only [offsetSite4D, add_eq_left] at hy_eq
  have hv := congrArg ZMod.val hy_eq
  have hlt : (u μ).val < Nc μ := by
    have := Nat.lt_succ_iff.mp (u μ).isLt
    have := hNc μ
    omega
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  exact Fin.ext hv

/-- **SPLR4d (`shortPolymerEquivAnchorShape`):**
    Exact constructive bijection between non-empty short coarse polymers
    `{ Γ_c : Finset (Site4D Nc) // Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ }` and
    `Site4D Nc × CanonicalPatchShape4D r₀` whenever `∀ μ, 3 * r₀ + 1 ≤ Nc μ`. -/
def shortPolymerEquivAnchorShape
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ) :
    { Γ_c : Finset (Site4D Nc) // Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ } ≃
      Site4D Nc × CanonicalPatchShape4D r₀ where
  toFun Γ :=
    (anchorSite4D r₀ Γ.1,
      ⟨shortShapeCarrier r₀ Γ.1,
        shortShapeCarrier_nonempty hNc Γ.2.1 Γ.2.2,
        shortShapeCarrier_coord_hits_zero hNc Γ.2.1 Γ.2.2⟩)
  invFun xs :=
    ⟨xs.2.carrier.image (offsetSite4D xs.1),
      xs.2.nonempty.image _,
      torusSpan4D_image_offsetSite4D_le (fun μ ↦ by have := hNc μ; omega) xs.1 xs.2.carrier⟩
  left_inv Γ := by
    apply Subtype.ext
    have hcube := (shortPolymer_mem_anchorCube hNc Γ.2.1 Γ.2.2).1
    ext y
    simp only [Finset.mem_image, mem_shortShapeCarrier]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · obtain ⟨u, rfl⟩ := hcube y hy
      exact ⟨u, hy, rfl⟩
  right_inv xs := by
    rcases xs with ⟨x₀, s⟩
    have han := anchorSite4D_image_offsetSite4D hNc x₀ s
    have hinj := offsetSite4D_injective (Nc := Nc) (r₀ := r₀)
      (fun μ ↦ by have := hNc μ; omega) x₀
    refine Prod.ext han (CanonicalPatchShape4D.ext ?_)
    ext u
    rw [mem_shortShapeCarrier, han]
    simp [hinj.eq_iff]

/-- Extension of a local patch configuration `p : PatchLinkIdx r₀ → G` anchored at `0 : Site4D Nc`
    to a global configuration on `Link4D Nc` (setting links outside the patch to `1`). -/
def extendPatchConfig4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ} {G : Type*} [One G]
    (p : PatchLinkIdx r₀ → G) (e : Link4D Nc) : G :=
  if h : ∃ i : PatchLinkIdx r₀, (offsetSite4D (0 : Site4D Nc) i.1, i.2) = e then
    p (Classical.choose h)
  else 1

lemma patchAt4D_extendPatchConfig4D {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {r₀ : ℕ}
    {G : Type*} [One G] (hrN : ∀ μ : Fin 4, r₀ < Nc μ) (p : PatchLinkIdx r₀ → G) :
    patchAt4D r₀ (extendPatchConfig4D (Nc := Nc) p) (0 : Site4D Nc) = p := by
  funext i
  have hex : ∃ j : PatchLinkIdx r₀,
      (offsetSite4D (0 : Site4D Nc) j.1, j.2) = (offsetSite4D (0 : Site4D Nc) i.1, i.2) :=
    ⟨i, rfl⟩
  simp only [patchAt4D, extendPatchConfig4D, hex, ↓reduceDIte]
  congr 1
  exact offsetLink_injective hrN (0 : Site4D Nc) (Classical.choose_spec hex)

/-- Fine-lattice site shift induced by a coarse translation `v : Site4D Nc`
    under `blockSiteEquiv`. -/
def equivShiftFineByCoarse {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) : Site4D Nf ≃ Site4D Nf :=
  (blockSiteEquiv hNf).symm.trans
    (((Equiv.addRight v).prodCongr (Equiv.refl _)).trans (blockSiteEquiv hNf))

/-- Fine-polymer bijection induced by a coarse translation `v : Site4D Nc`. -/
def equivShiftFinePolymer {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) :
    Finset (Site4D Nf) ≃ Finset (Site4D Nf) where
  toFun γ := γ.map (equivShiftFineByCoarse hNf v).toEmbedding
  invFun γ := γ.map (equivShiftFineByCoarse hNf v).symm.toEmbedding
  left_inv γ := by ext y; simp
  right_inv γ := by ext y; simp

private lemma coarseOfFineSite_equivShiftFineByCoarse
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) (y : Site4D Nf) :
    coarseOfFineSite hNf (equivShiftFineByCoarse hNf v y) = coarseOfFineSite hNf y + v := by
  unfold coarseOfFineSite equivShiftFineByCoarse
  simp

private lemma coarsePolymerProj_equivShiftFinePolymer
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (v : Site4D Nc) (γ : Finset (Site4D Nf)) :
    coarsePolymerProj hNf (equivShiftFinePolymer hNf v γ) =
      (coarsePolymerProj hNf γ).image (· + v) := by
  ext x
  change x ∈ (γ.map (equivShiftFineByCoarse hNf v).toEmbedding).image (coarseOfFineSite hNf) ↔
    x ∈ (γ.image (coarseOfFineSite hNf)).image (· + v)
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨y₀, hy₀, rfl⟩, rfl⟩
    exact ⟨coarseOfFineSite hNf y₀, ⟨y₀, hy₀, rfl⟩,
      (coarseOfFineSite_equivShiftFineByCoarse hNf v y₀).symm⟩
  · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
    exact ⟨equivShiftFineByCoarse hNf v y₀, ⟨y₀, hy₀, rfl⟩,
      coarseOfFineSite_equivShiftFineByCoarse hNf v y₀⟩

/-- Range-`r₀` patch potential collecting all non-empty coarse projections of span `≤ r₀`
    anchored at the origin (`DressedDobrushinColdBase4D.localPatchAction4D` compatible!). -/
def shortPolymerToPatch4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [One G] (r₀ : ℕ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (p : PatchLinkIdx r₀ → G) : ℝ :=
  ∑ s : CanonicalPatchShape4D r₀,
    ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nf) ↦
        coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D (0 : Site4D Nc))),
      W γ (extendPatchConfig4D (Nc := Nc) p)

/-- Anchor-pinned norm envelope `∑_{s} ∑_{π(γ) = s} |K_old γ|` controlling
    `shortPolymerToPatch4D`. -/
def shortAnchorNormBound {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (r₀ : ℕ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (K_old : Finset (Site4D Nf) → ℝ) : ℝ :=
  ∑ s : CanonicalPatchShape4D r₀,
    ∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nf) ↦
        coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D (0 : Site4D Nc))),
      |K_old γ|

theorem continuous_shortPolymerToPatch4D
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [TopologicalSpace G] [One G] (r₀ : ℕ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ}
    (hW : ∀ γ, Continuous (W γ)) :
    Continuous (shortPolymerToPatch4D r₀ hNf W) := by
  have hext : Continuous (extendPatchConfig4D (Nc := Nc) (r₀ := r₀) (G := G)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendPatchConfig4D
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const
  unfold shortPolymerToPatch4D
  exact continuous_finsetSum _ fun s _ ↦
    continuous_finsetSum _ fun γ _ ↦ (hW γ).comp hext

/-- **SPLR4e (`shortPolymerToPatch4D_sum_eq` — EXACT ROUTING INTO `localPatchAction4D`):**
    On any doubled 4D torus `Nf μ = 2 * Nc μ` with `∀ μ, 3 * r₀ + 1 ≤ Nc μ` (`7 ≤ Nc μ` at
    `r₀ = 2`), any patch-local, coarse-shift-covariant polymer weight `W(γ, V)` sums **with exact
    equality (`=`)** to `W(∅, V) + localPatchAction4D (shortPolymerToPatch4D r₀ hNf W) V +
    ∑_{span ≥ r₀ + 1} reblockPolymerActivity`. -/
theorem shortPolymerToPatch4D_sum_eq
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [One G] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (hloc : ∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D Nc → G),
      (coarsePolymerProj hNf γ).Nonempty →
      torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ r₀ →
      patchAt4D r₀ V₁ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) =
        patchAt4D r₀ V₂ (anchorSite4D r₀ (coarsePolymerProj hNf γ)) →
      W γ V₁ = W γ V₂)
    (hshift : ∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)) (V : Link4D Nc → G),
      W (equivShiftFinePolymer hNf v γ) V = W γ (fun e ↦ V (e.1 + v, e.2)))
    (V : Link4D Nc → G) :
    (∑ γ : Finset (Site4D Nf), W γ V) =
      W ∅ V +
        localPatchAction4D (shortPolymerToPatch4D r₀ hNf W) V +
        ∑ Γ_c : Finset (Site4D Nc),
          reblockPolymerActivity hNf (r₀ + 1) (fun γ ↦ W γ V) Γ_c := by
  rw [reblockPolymer_sum_conservation hNf r₀ (fun γ ↦ W γ V)]
  congr 1; congr 1
  have hrN : ∀ μ : Fin 4, r₀ < Nc μ := fun μ ↦ by have := hNc μ; omega
  have hshort_eq : (∑ Γ_c : Finset (Site4D Nc),
        reblockShortPolymerActivity hNf r₀ (fun γ ↦ W γ V) Γ_c) =
      ∑ Γ_s : { Γ_c : Finset (Site4D Nc) // Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ },
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), W γ V := by
    unfold reblockShortPolymerActivity
    rw [← Finset.sum_subtype (Finset.univ.filter
        (fun Γ_c : Finset (Site4D Nc) ↦ Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀))
      (fun _ ↦ by simp) (fun Γ_c ↦
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), W γ V)]
    rw [Finset.sum_filter]
  rw [hshort_eq, ← Fintype.sum_equiv (shortPolymerEquivAnchorShape hNc).symm
    (fun xs : Site4D Nc × CanonicalPatchShape4D r₀ ↦
      ∑ γ ∈ Finset.univ.filter (fun γ ↦
          coarsePolymerProj hNf γ = xs.2.carrier.image (offsetSite4D xs.1)), W γ V)
    (fun Γ_s ↦ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), W γ V)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  unfold localPatchAction4D shortPolymerToPatch4D
  refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only
  have himg_shift : (s.carrier.image (offsetSite4D (0 : Site4D Nc))).image (· + x₀) =
      s.carrier.image (offsetSite4D x₀) := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      funext μ
      simp [offsetSite4D, add_comm]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨offsetSite4D 0 u, ⟨u, hu, rfl⟩, ?_⟩
      funext μ
      simp [offsetSite4D, add_comm]
  have hpatch_eq : patchAt4D r₀ (extendPatchConfig4D (Nc := Nc) (patchAt4D r₀ V x₀))
        (0 : Site4D Nc) =
      patchAt4D r₀ (fun e : Link4D Nc ↦ V (e.1 + x₀, e.2)) (0 : Site4D Nc) := by
    rw [patchAt4D_extendPatchConfig4D hrN]
    funext p
    unfold patchAt4D offsetSite4D
    congr 1
    ext μ <;> simp [add_comm]
  refine (Finset.sum_nbij' (equivShiftFinePolymer hNf x₀)
    (equivShiftFinePolymer hNf x₀).symm
    (fun γ hγ ↦ ?_) (fun γ' hγ' ↦ ?_)
    (fun γ _ ↦ (equivShiftFinePolymer hNf x₀).left_inv γ)
    (fun γ' _ ↦ (equivShiftFinePolymer hNf x₀).right_inv γ')
    (fun γ hγ ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    rw [coarsePolymerProj_equivShiftFinePolymer, hγ, himg_shift]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
    have h1 := coarsePolymerProj_equivShiftFinePolymer hNf x₀
      ((equivShiftFinePolymer hNf x₀).symm γ')
    rw [(equivShiftFinePolymer hNf x₀).apply_symm_apply, hγ', ← himg_shift] at h1
    exact Finset.image_injective (add_left_injective x₀) h1.symm
  · have hproj0 : coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D (0 : Site4D Nc)) :=
      (Finset.mem_filter.mp hγ).2
    have hne0 : (coarsePolymerProj hNf γ).Nonempty := hproj0 ▸ (s.nonempty.image _)
    have hsp0 : torusSpan4D Nc (coarsePolymerProj hNf γ) ≤ r₀ :=
      hproj0 ▸ torusSpan4D_image_offsetSite4D_le hrN 0 s.carrier
    have han0 : anchorSite4D r₀ (coarsePolymerProj hNf γ) = 0 :=
      hproj0 ▸ anchorSite4D_image_offsetSite4D hNc 0 s
    rw [hshift x₀ γ V]
    exact hloc γ _ _ hne0 hsp0 (by rw [han0]; exact hpatch_eq)

/-- **SPLR4f (`shortPolymerToPatch4D_sup_and_osc_le` — SUPREMUM, `OscBound`, & VOLUME-FREE BOUND):**
    Whenever `|W γ V| ≤ K_old γ`, `shortPolymerToPatch4D r₀ hNf W` is bounded in supremum by
    `B := shortAnchorNormBound r₀ hNf K_old` and in `Measure.OscBound` by `fun _ ↦ 2 * B`, where:
    1. `B ≤ polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old` unconditionally; and
    2. For coarse-shift-invariant `K_old`, `B ≤ 16 * sitePolymerNorm kappaBanachUV Nf K_old`
       (**100% independent of torus volume `|Site4D Nc|`**!). -/
theorem shortPolymerToPatch4D_sup_and_osc_le
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {G : Type*} [One G] {r₀ : ℕ}
    (hNc : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ Nc μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W : Finset (Site4D Nf) → (Link4D Nc → G) → ℝ)
    (K_old : Finset (Site4D Nf) → ℝ)
    (hWK : ∀ (γ : Finset (Site4D Nf)) (V : Link4D Nc → G), |W γ V| ≤ |K_old γ|) :
    let B := shortAnchorNormBound r₀ hNf K_old
    0 ≤ B ∧
      (∀ p : PatchLinkIdx r₀ → G, |shortPolymerToPatch4D r₀ hNf W p| ≤ B) ∧
      Measure.OscBound (shortPolymerToPatch4D r₀ hNf W) (fun _ ↦ 2 * B) ∧
      B ≤ polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old ∧
      ((∀ (v : Site4D Nc) (γ : Finset (Site4D Nf)),
          |K_old (equivShiftFinePolymer hNf v γ)| = |K_old γ|) →
        B ≤ 16 * sitePolymerNorm kappaBanachUV Nf K_old) := by
  intro B
  have hrN : ∀ μ : Fin 4, r₀ < Nc μ := fun μ ↦ by have := hNc μ; omega
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsup : ∀ p : PatchLinkIdx r₀ → G, |shortPolymerToPatch4D r₀ hNf W p| ≤ B := by
    intro p
    unfold shortPolymerToPatch4D B shortAnchorNormBound
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun γ _ ↦ hWK γ (extendPatchConfig4D p))
  have hosc : Measure.OscBound (shortPolymerToPatch4D r₀ hNf W) (fun _ ↦ 2 * B) := by
    intro j p g g'
    calc |shortPolymerToPatch4D r₀ hNf W (Function.update p j g) -
            shortPolymerToPatch4D r₀ hNf W (Function.update p j g')|
        ≤ |shortPolymerToPatch4D r₀ hNf W (Function.update p j g)| +
            |shortPolymerToPatch4D r₀ hNf W (Function.update p j g')| := abs_sub _ _
      _ ≤ B + B := add_le_add (hsup _) (hsup _)
      _ = 2 * B := by ring
  have hk_nonneg : 0 ≤ kappaBanachUV := kappaBanachUV_gt_13_20.2.le
  have hsum_abs_le_banach : (∑ γ : Finset (Site4D Nf), |K_old γ|) ≤
      polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    unfold polymerBanachNorm
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    have h1 : (1 : ℝ) ≤ Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc |K_old γ| = |K_old γ| * 1 := (mul_one _).symm
      _ ≤ |K_old γ| * Real.exp (kappaBanachUV * (torusSpan4D Nf γ : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hshape_inj : ∀ x₀ : Site4D Nc,
      Function.Injective (fun s : CanonicalPatchShape4D r₀ ↦
        s.carrier.image (offsetSite4D x₀)) := by
    intro x₀ s₁ s₂ heq
    exact CanonicalPatchShape4D.ext
      (Finset.image_injective (offsetSite4D_injective hrN x₀) heq)
  have hB_le_banach : B ≤ polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    have hdisj : B = ∑ Γ_c ∈ Finset.univ.image
        (fun s : CanonicalPatchShape4D r₀ ↦ s.carrier.image (offsetSite4D (0 : Site4D Nc))),
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ| := by
      rw [Finset.sum_image fun s₁ _ s₂ _ h ↦ hshape_inj 0 h]
      rfl
    have hsub : (∑ Γ_c ∈ Finset.univ.image
        (fun s : CanonicalPatchShape4D r₀ ↦ s.carrier.image (offsetSite4D (0 : Site4D Nc))),
        ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|) ≤
        ∑ Γ_c : Finset (Site4D Nc),
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) (fun γ ↦ |K_old γ|)] at hsub
    exact (hdisj ▸ hsub).trans hsum_abs_le_banach
  refine ⟨hB_nonneg, hsup, hosc, hB_le_banach, fun hK_shift ↦ ?_⟩
  have hshift_const : ∀ x₀ : Site4D Nc,
      (∑ s : CanonicalPatchShape4D r₀,
        ∑ γ ∈ Finset.univ.filter (fun γ ↦
            coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ|) = B := by
    intro x₀
    unfold B shortAnchorNormBound
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have himg_shift : (s.carrier.image (offsetSite4D (0 : Site4D Nc))).image (· + x₀) =
        s.carrier.image (offsetSite4D x₀) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨offsetSite4D 0 u, ⟨u, hu, rfl⟩, funext fun μ ↦ by simp [offsetSite4D, add_comm]⟩
    refine (Finset.sum_nbij' (equivShiftFinePolymer hNf x₀)
      (equivShiftFinePolymer hNf x₀).symm
      (fun γ hγ ↦ ?_) (fun γ' hγ' ↦ ?_)
      (fun γ _ ↦ (equivShiftFinePolymer hNf x₀).left_inv γ)
      (fun γ' _ ↦ (equivShiftFinePolymer hNf x₀).right_inv γ')
      (fun γ _ ↦ (hK_shift x₀ γ).symm)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
      rw [coarsePolymerProj_equivShiftFinePolymer, hγ, himg_shift]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ' ⊢
      have h1 := coarsePolymerProj_equivShiftFinePolymer hNf x₀
        ((equivShiftFinePolymer hNf x₀).symm γ')
      rw [(equivShiftFinePolymer hNf x₀).apply_symm_apply, hγ', ← himg_shift] at h1
      exact Finset.image_injective (add_left_injective x₀) h1.symm
  have hall_le : (Fintype.card (Site4D Nc) : ℝ) * B ≤
      polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    have hcard_mul : (Fintype.card (Site4D Nc) : ℝ) * B =
        ∑ x₀ : Site4D Nc, ∑ s : CanonicalPatchShape4D r₀,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ| := by
      simp_rw [hshift_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hshort_tot : (∑ x₀ : Site4D Nc, ∑ s : CanonicalPatchShape4D r₀,
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = s.carrier.image (offsetSite4D x₀)), |K_old γ|) =
        ∑ Γ_s : { Γ_c : Finset (Site4D Nc) // Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ },
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ| := by
      rw [← Fintype.sum_equiv (shortPolymerEquivAnchorShape hNc).symm
        (fun xs : Site4D Nc × CanonicalPatchShape4D r₀ ↦
          ∑ γ ∈ Finset.univ.filter (fun γ ↦
              coarsePolymerProj hNf γ = xs.2.carrier.image (offsetSite4D xs.1)), |K_old γ|)
        (fun Γ_s ↦ ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ|)
        (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsub_all : (∑ Γ_s : { Γ_c : Finset (Site4D Nc) //
          Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀ },
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_s.1), |K_old γ|) ≤
        ∑ Γ_c : Finset (Site4D Nc),
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ| := by
      rw [← Finset.sum_subtype (Finset.univ.filter
          (fun Γ_c : Finset (Site4D Nc) ↦ Γ_c.Nonempty ∧ torusSpan4D Nc Γ_c ≤ r₀))
        (fun _ ↦ by simp) (fun Γ_c ↦
          ∑ γ ∈ Finset.univ.filter (fun γ ↦ coarsePolymerProj hNf γ = Γ_c), |K_old γ|)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Finset.sum_fiberwise Finset.univ (coarsePolymerProj hNf) (fun γ ↦ |K_old γ|)] at hsub_all
    exact (hcard_mul.trans hshort_tot ▸ hsub_all).trans hsum_abs_le_banach
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D Nc) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_eq : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    exact_mod_cast card_site4D_fine_eq_sixteen_mul hNf
  unfold sitePolymerNorm
  rw [hcard_eq]
  have hmul16 : 16 * ((1 / (16 * (Fintype.card (Site4D Nc) : ℝ))) *
      polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old) =
      (1 / (Fintype.card (Site4D Nc) : ℝ)) *
        polymerBanachNorm kappaBanachUV (torusSpan4D Nf) K_old := by
    field_simp [hcard_pos.ne']
  rw [hmul16]
  have h1 := mul_le_mul_of_nonneg_left hall_le
    (by positivity : 0 ≤ 1 / (Fintype.card (Site4D Nc) : ℝ))
  have h2 : (1 / (Fintype.card (Site4D Nc) : ℝ)) *
      ((Fintype.card (Site4D Nc) : ℝ) * B) = B := by
    field_simp [hcard_pos.ne']
  linarith

end

end Aperanton.SymanzikPolymerLatticeReblock4D
