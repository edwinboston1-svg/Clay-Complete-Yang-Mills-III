/-
  Hypercubic Spin-4 Representation Decomposition, Continuum Rotational Orthogonality,
  and Dimension-6 Irrelevant Suppression of Lattice Anisotropy in Four Dimensions
  (`Aperanton.AnisotropyDim6Suppression4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY A CUBIC GRID RESTORES CONTINUOUS 4D ROTATIONAL & LORENTZ INVARIANCE
  =====================================================================================================

  When quantum chromodynamics or pure Yang-Mills gauge theory is regularized on a four-dimensional
  hypercubic grid of spacing `a > 0`, the microscopic grid singles out four preferred coordinate
  directions `e₀, e₁, e₂, e₃`. Under arbitrary continuous four-dimensional rotations `Q ∈ O(4)` — the
  Euclidean counterpart of relativistic Lorentz boosts and spatial rotations — a square grid does NOT
  map onto itself! Instead, at finite spacing `a`, the lattice possesses only the discrete `384`-element
  hyperoctahedral symmetry group `B_4 = SignedPerm4 = (±1)⁴ ⋊ S₄` of coordinate permutations and sign
  reflections.

  Why, then, does continuous `O(4)` rotational symmetry (and hence relativistic Poincaré invariance
  after Wick rotation) emerge in the continuum limit `a → 0`, rather than leaving behind a permanent
  cubic crystal anisotropy in the physical world?

  1. NO SPIN-2 ANISOTROPY — LEADING ROTATIONAL BREAKING HAS SPIN 4 AND DIMENSION 6:
     Because all four grid axes enter on an equal footing and reverse cleanly under reflections, every
     `B_4`-invariant quadratic polynomial `∑_μ c_μ v_μ²` is forced to have `c₀ = c₁ = c₂ = c₃`, making
     it proportional to the `O(4)`-invariant squared Euclidean length `euclidNormSq4 v = ∑_μ v_μ²`.
     Consequently, the dimension-4 Yang-Mills curvature action `∑_{μ<ν} Tr(F_{μν}²)` is automatically
     `O(4)`-invariant!

     The first polynomial that distinguishes grid axes from diagonal directions appears at **fourth**
     degree (`∑_{μ=0}^3 v_μ⁴`), arising in the Wilson action at **dimension 6** (`O(a⁶)`, suppressed by
     `a²` relative to the `O(a⁴)` continuum action) from local curvature densities such as
     `a⁶ ∑_{μ,ν} Tr((D_μ F_{μν})²)` whose momentum symbol is `(∑_μ p_μ⁴) ‖p‖²`.

  2. EXACT `d = 4` HARMONIC DECOMPOSITION (`1 / 2`, NOT `3 / 5`) AND ZERO DOWNWARD RG MIXING:
     In `d = 4` dimensions, the quartic hypercubic sum splits into two irreducible representations of
     `O(4)` that both restrict to the trivial representation of `B_4`:
       `∑_{μ=0}^3 v_μ⁴ = (1 / 2) * (∑_{μ=0}^3 v_μ²)² + quarticHarmonic4 v`,
     where `quarticHarmonic4 v = ∑_μ v_μ⁴ - (1 / 2) ‖v‖⁴` satisfies `Δ_{ℝ⁴} quarticHarmonic4 = 0`
     (`12 ‖v‖² - (1/2)(24 ‖v‖²) = 0`).
     - Why `1 / 2` in four dimensions (whereas three-dimensional crystals use `3 / 5`)? On the unit
       3-sphere `S³ ⊂ ℝ⁴` (and on the 24-cell spherical 5-design of unit Hurwitz quaternions),
       `E[u_μ⁴] = 3 / (d(d + 2)) = 3 / 24 = 1 / 8`, so `E[∑_{μ=0}^3 u_μ⁴] = 4 × (1 / 8) = 1 / 2`.
     - Using the `24` orthogonal left-multiplication matrices of the unit Hurwitz quaternions in `SO(4)`,
       `quarticHarmonic4` integrates to **exact zero** over `probHaar O(4)` and against **every**
       `O(4)`-invariant radial kernel `W(‖p‖²)` on `ℝ⁴` (including Gaussian fluctuation measures and UV
       momentum shells `r₁ ≤ ‖p‖ ≤ r₂`). Therefore, spin-4 dimension-6 lattice artifacts have **zero
       downward renormalization-group mixing** into the marginal dimension-4 `O(4)`-scalar action!

  3. THE PYTHAGOREAN `(3/5, 4/5)` TEST ROTATION AND `O(a²)` SCHWINGER SUPPRESSION:
     By `ContinuumO4Restoration4D.closedSubmonoid_perm_and_rot01_eq_top`, exact `24`-axis permutation
     symmetry (which holds at every finite lattice spacing) together with vanishing rotational defect
     under the single rational Pythagorean plane rotation `rot01Orthogonal (3/5) (4/5)` generates the
     **entire** continuous group `O(4)`.
     - On unit axis vector `e₀ = (1, 0, 0, 0)`, `quarticHarmonic4` jumps under `(3/5, 4/5)` rotation by
       `-288 / 625 ≠ 0` (proving genuine spin-4 sensitivity of the Pythagorean test), yet when dressed
       by bare `a⁶` times canonical dimension-4 wave-function scaling `a⁻⁴`, its contribution scales as
       `a⁶ · a⁻⁴ = a²` (and `a² (1 + |log a|)^p → 0` with logarithmic anomalous dimensions).
     - Whenever the separated `k`-point lattice correlation `siteCorr` on `offDiagShell4D k δ ∩ ballN k R`
       approximates an `O(4)`-invariant continuum kernel up to `C · a²` (or `C · a² (1 + |log a|)^p`),
       the `(3/5, 4/5)` rotational defect of `latticeSchwinger` on `OffDiagSchwartzSubmodule k` is
       bounded by `2 C a² ∫ ‖F‖` and converges to `0` as `a → 0`, discharging the rotational restoration
       input `hrot` for all correlation orders `k`.
-/
import Aperanton.Hurwitz24CellSphericalDesign
import Aperanton.SymanzikImprovedPropagator4D
import Aperanton.GaugeCurvatureDualAndStress4D
import Aperanton.RescaledScheduleGroundedBridge4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Aperanton.AnisotropyDim6Suppression4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.LatticeGroup4D
open Aperanton.Hurwitz24CellSphericalDesign Aperanton.SymanzikImprovedPropagator4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.RescaledScheduleGroundedBridge4D
open SignedPerm4

noncomputable section

/-!
## Step 1: Hyperoctahedral `SignedPerm4` (`B_4`) Representation Split of Quartic & Dimension-6 Symbols

On four-dimensional Euclidean space `Spacetime4 = Fin 4 → ℝ`, `euclidNormSq4` and
`Hurwitz24CellSphericalDesign.normSq4` are definitionally identical (`∑_{μ=0}^3 v_μ²`).
The quartic axis sum `hypercubicQuartic4 v = ∑_{μ=0}^3 v_μ⁴` and the dimension-6 anisotropic momentum
symbol `dim6AnisoSymbol4D p = (∑_μ p_μ⁴) ‖p‖²` decompose into an `O(4)`-invariant radial piece plus
the unique traceless spin-4 harmonic `quarticHarmonic4`, which is invariant under all `384` elements
of `SignedPerm4` and satisfies the sharp two-sided bound `-(1/4) ‖v‖⁴ ≤ quarticHarmonic4 v ≤ (1/2) ‖v‖⁴`.
-/

section HyperoctahedralSpin4Decomposition

/-- Definitional agreement between `ClayYangMillsDefs.euclidNormSq4` and
    `Hurwitz24CellSphericalDesign.normSq4`. -/
@[simp]
theorem euclidNormSq4_eq_normSq4 (v : Spacetime4) :
    euclidNormSq4 v = normSq4 v := rfl

/-- Raw fourth-power hypercubic coordinate sum `∑_{μ=0}^3 v_μ⁴` on `Spacetime4`. -/
def hypercubicQuartic4 (v : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, (v μ) ^ 4

/-- Dimension-6 hypercubic anisotropic momentum symbol `(∑_{μ=0}^3 p_μ⁴) * ‖p‖²` generated at `O(a⁶)`
    by `∑_{μ,ν} Tr((D_μ F_{μν})²)` in the Symanzik effective action. -/
def dim6AnisoSymbol4D (p : Spacetime4) : ℝ :=
  hypercubicQuartic4 p * euclidNormSq4 p

/-- Exact `O(4)`-scalar `⊕` spin-4 harmonic decomposition of `hypercubicQuartic4` and
    `dim6AnisoSymbol4D` in four dimensions (`1 / 2` scalar trace coefficient). -/
theorem hypercubicQuartic4_and_dim6_decomp (v : Spacetime4) :
    hypercubicQuartic4 v = (1 / 2 : ℝ) * (euclidNormSq4 v) ^ 2 + quarticHarmonic4 v ∧
      dim6AnisoSymbol4D v =
        (1 / 2 : ℝ) * (euclidNormSq4 v) ^ 3 + quarticHarmonic4 v * euclidNormSq4 v := by
  unfold dim6AnisoSymbol4D hypercubicQuartic4 quarticHarmonic4 euclidNormSq4 normSq4
  constructor <;> ring

/-- Invariance of `quarticHarmonic4` under the `384`-element hyperoctahedral group `SignedPerm4`
    acting both by `g • v` and by orthogonal matrix multiplication `SignedPerm4.toOrthogonal g`. -/
theorem quarticHarmonic4_signedPerm4_invariant (g : SignedPerm4) (v : Spacetime4) :
    quarticHarmonic4 (g • v) = quarticHarmonic4 v ∧
      quarticHarmonic4 ((SignedPerm4.toOrthogonal g).1.mulVec v) = quarticHarmonic4 v ∧
      dim6AnisoSymbol4D ((SignedPerm4.toOrthogonal g).1.mulVec v) = dim6AnisoSymbol4D v := by
  have hsmul : quarticHarmonic4 (g • v) = quarticHarmonic4 v :=
    quarticHarmonic4_wb4_invariant g.perm g.neg v
  have hmat : quarticHarmonic4 ((SignedPerm4.toOrthogonal g).1.mulVec v) = quarticHarmonic4 v := by
    rw [SignedPerm4.toOrthogonal_mulVec]
    exact hsmul
  refine ⟨hsmul, hmat, ?_⟩
  have hnorm : euclidNormSq4 ((SignedPerm4.toOrthogonal g).1.mulVec v) = euclidNormSq4 v := by
    change euclidNormSq4 (o4Equiv4 (SignedPerm4.toOrthogonal g) v) = euclidNormSq4 v
    exact euclidNormSq4_o4Equiv4 (SignedPerm4.toOrthogonal g) v
  rw [(hypercubicQuartic4_and_dim6_decomp _).2, (hypercubicQuartic4_and_dim6_decomp v).2,
    hmat, hnorm]

/-- Sharp global extrema of `quarticHarmonic4` across `ℝ⁴`:
    `-(1/4) ‖v‖⁴ ≤ quarticHarmonic4 v ≤ (1/2) ‖v‖⁴` (attained at hypercube corners and coordinate axes),
    so `|quarticHarmonic4 (Q *ᵥ v) - quarticHarmonic4 v| ≤ (3/4) ‖v‖⁴` for every `Q ∈ O(4)`. -/
theorem quarticHarmonic4_sharp_enclosure (v : Spacetime4)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    -(1 / 4 : ℝ) * (euclidNormSq4 v) ^ 2 ≤ quarticHarmonic4 v ∧
      quarticHarmonic4 v ≤ (1 / 2 : ℝ) * (euclidNormSq4 v) ^ 2 ∧
      |quarticHarmonic4 v| ≤ (1 / 2 : ℝ) * (euclidNormSq4 v) ^ 2 ∧
      |quarticHarmonic4 (Q.1.mulVec v) - quarticHarmonic4 v| ≤
        (3 / 4 : ℝ) * (euclidNormSq4 v) ^ 2 := by
  have hlo : ∀ w : Spacetime4, -(1 / 4 : ℝ) * (euclidNormSq4 w) ^ 2 ≤ quarticHarmonic4 w := fun w ↦ by
    unfold quarticHarmonic4 euclidNormSq4 normSq4
    simp only [Fin.sum_univ_four]
    have hsos :
        0 ≤ ((w 0) ^ 2 - (w 1) ^ 2) ^ 2 + ((w 0) ^ 2 - (w 2) ^ 2) ^ 2 +
          ((w 0) ^ 2 - (w 3) ^ 2) ^ 2 + ((w 1) ^ 2 - (w 2) ^ 2) ^ 2 +
          ((w 1) ^ 2 - (w 3) ^ 2) ^ 2 + ((w 2) ^ 2 - (w 3) ^ 2) ^ 2 := by positivity
    linarith
  have hhi : ∀ w : Spacetime4, quarticHarmonic4 w ≤ (1 / 2 : ℝ) * (euclidNormSq4 w) ^ 2 := fun w ↦ by
    have h4 := sum_fourth_le_normSq4_sq w
    unfold normSq4 at h4
    unfold quarticHarmonic4 euclidNormSq4 normSq4
    linarith
  have hQ_norm : euclidNormSq4 (Q.1.mulVec v) = euclidNormSq4 v := by
    change euclidNormSq4 (o4Equiv4 Q v) = euclidNormSq4 v
    exact euclidNormSq4_o4Equiv4 Q v
  have hlo_v := hlo v
  have hhi_v := hhi v
  have hlo_Qv := hlo (Q.1.mulVec v)
  have hhi_Qv := hhi (Q.1.mulVec v)
  rw [hQ_norm] at hlo_Qv hhi_Qv
  have hnn : 0 ≤ (euclidNormSq4 v) ^ 2 := sq_nonneg _
  refine ⟨hlo_v, hhi_v, abs_le.mpr ⟨by linarith, hhi_v⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Uniqueness of the four-dimensional scalar subtraction coefficient `α = 1 / 2`:
    `∑_μ v_μ⁴ - α ‖v‖⁴` averages to `0` over the `24`-cell spherical `5`-design `hurwitz24Unit`
    **if and only if** `α = 1 / 2` (in contrast to the three-dimensional coefficient `3 / 5`, which
    leaves a non-zero residual `-1 / 10` in four dimensions). -/
theorem quartic_scalar_coeff_unique_half (α : ℝ) :
    (((1 / 24 : ℝ) *
        ∑ u : Hurwitz24Idx,
          (hypercubicQuartic4 (hurwitz24Unit u) - α * (euclidNormSq4 (hurwitz24Unit u)) ^ 2) = 0) ↔
      α = 1 / 2) ∧
      ((1 / 24 : ℝ) *
        ∑ u : Hurwitz24Idx,
          (hypercubicQuartic4 (hurwitz24Unit u) - (3 / 5 : ℝ) * (euclidNormSq4 (hurwitz24Unit u)) ^ 2)) =
        -(1 / 10 : ℝ) := by
  have hunit : ∀ u : Hurwitz24Idx, euclidNormSq4 (hurwitz24Unit u) = 1 :=
    (hurwitz24Cell_spherical_design 0).1
  have hq4_avg : (1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, quarticHarmonic4 (hurwitz24Unit u)) = 0 :=
    (hurwitz24Cell_spherical_design 0).2.2.2.2
  have hval : ∀ c : ℝ,
      (1 / 24 : ℝ) *
        (∑ u : Hurwitz24Idx,
          (hypercubicQuartic4 (hurwitz24Unit u) - c * (euclidNormSq4 (hurwitz24Unit u)) ^ 2)) =
      (1 / 2 : ℝ) - c := by
    intro c
    have hterm : ∀ u : Hurwitz24Idx,
        hypercubicQuartic4 (hurwitz24Unit u) - c * (euclidNormSq4 (hurwitz24Unit u)) ^ 2 =
          quarticHarmonic4 (hurwitz24Unit u) + ((1 / 2 : ℝ) - c) := fun u ↦ by
      rw [(hypercubicQuartic4_and_dim6_decomp (hurwitz24Unit u)).1, hunit u]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, mul_add, hq4_avg, zero_add, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card Hurwitz24Idx = 24 := by decide
    rw [hcard, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hval α]
    constructor <;> intro h <;> linarith
  · rw [hval (3 / 5 : ℝ)]
    norm_num

end HyperoctahedralSpin4Decomposition

/-!
## Step 2: Quaternion `SO(4)` 24-Cell Group Orbit, Continuous `O(4)` Haar & Radial Orthogonality,
   and Zero Downward RG Mixing into Dimension-4 Curvature

Viewing `q ∈ ℝ⁴` as a quaternion `q₀ + q₁ i + q₂ j + q₃ k`, left multiplication `v ↦ q · v` is
represented by the `4 × 4` real matrix `hurwitzLeftMat q` satisfying `(hurwitzLeftMat q)ᵀ * hurwitzLeftMat q = ‖q‖² I₄`.
Evaluating at the `24` unit Hurwitz quaternions `u : Hurwitz24Idx` produces `24` orthogonal matrices
`hurwitz24Orthogonal u ∈ O(4)` whose orbit average annihilates `quarticHarmonic4` **pointwise** at
every vector `v ∈ ℝ⁴`:
  `(1 / 24) ∑_{u ∈ C₂₄} quarticHarmonic4 (hurwitz24Orthogonal u *ᵥ v) = 0`.

From this pointwise spherical-design cancellation and left/Lebesgue measure invariance, we prove:
1. Exact vanishing over continuous Haar measure `probHaar (Matrix.orthogonalGroup (Fin 4) ℝ)`;
2. Exact `L²(ℝ⁴)` orthogonality against **every** `O(4)`-invariant scalar kernel `W : Spacetime4 → ℝ`
   (including Gaussians `exp(-α ‖p‖²)` and massive continuum propagators `(‖p‖² + m²)⁻ᵏ`);
3. Exact zero downward RG mixing over every UV momentum shell `{p | r₁² ≤ ‖p‖² ≤ r₂²}`,
   proving that dimension-6 spin-4 anisotropy never generates a marginal dimension-4 rotational defect!
-/

section HurwitzOrthogonalityAndZeroMixing

/-- Left quaternion multiplication matrix `v ↦ q · v` on `ℝ⁴ ≅ ℍ`. -/
def hurwitzLeftMat (q : Euclid4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q 0, -q 1, -q 2, -q 3;
     q 1,  q 0, -q 3,  q 2;
     q 2,  q 3,  q 0, -q 1;
     q 3, -q 2,  q 1,  q 0]

lemma hurwitzLeftMat_transpose_mul_self (q : Euclid4) :
    (hurwitzLeftMat q)ᵀ * hurwitzLeftMat q = normSq4 q • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitzLeftMat, normSq4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

/-- The `24` orthogonal `4 × 4` matrices in `O(4)` induced by left multiplication by the `24` unit
    Hurwitz quaternions `hurwitz24Unit u`. -/
def hurwitz24Orthogonal (u : Hurwitz24Idx) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨hurwitzLeftMat (hurwitz24Unit u), by
    rw [Matrix.mem_orthogonalGroup_iff']
    rw [hurwitzLeftMat_transpose_mul_self, (hurwitz24Cell_spherical_design 0).1 u, one_smul]⟩

/-- Pointwise `24`-element `O(4)` orbit cancellation: for EVERY `v ∈ ℝ⁴`, averaging `quarticHarmonic4`
    over `hurwitz24Orthogonal u` (`u : Hurwitz24Idx`) yields `0` identically. -/
theorem sum_hurwitz24Orthogonal_quarticHarmonic4_eq_zero (v : Spacetime4) :
    (∑ u : Hurwitz24Idx, quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) = 0 := by
  let w : Fin 4 → Euclid4 := fun μ ↦
    match μ with
    | 0 => ![v 0, -v 1, -v 2, -v 3]
    | 1 => ![v 1, v 0, v 3, -v 2]
    | 2 => ![v 2, -v 3, v 0, v 1]
    | 3 => ![v 3, v 2, -v 1, v 0]
  have hw_dot : ∀ (u : Hurwitz24Idx) (μ : Fin 4),
      ((hurwitz24Orthogonal u).1.mulVec v) μ = dot4 (hurwitz24Unit u) (w μ) := by
    intro u μ
    fin_cases μ <;>
      simp [hurwitz24Orthogonal, hurwitzLeftMat, Matrix.mulVec, dotProduct, dot4, w,
        Fin.sum_univ_four] <;>
      ring
  have hw_norm : ∀ μ : Fin 4, normSq4 (w μ) = normSq4 v := by
    intro μ
    fin_cases μ <;> simp [normSq4, w, Fin.sum_univ_four] <;> ring
  have hnorm_inv : ∀ u : Hurwitz24Idx,
      normSq4 ((hurwitz24Orthogonal u).1.mulVec v) = normSq4 v := fun u ↦ by
    rw [← euclidNormSq4_eq_normSq4, ← euclidNormSq4_eq_normSq4]
    exact euclidNormSq4_o4Equiv4 (hurwitz24Orthogonal u) v
  have hfourth_sum : ∀ μ : Fin 4,
      (∑ u : Hurwitz24Idx, (((hurwitz24Orthogonal u).1.mulVec v) μ) ^ 4) =
        3 * (normSq4 v) ^ 2 := by
    intro μ
    simp_rw [hw_dot]
    have hd := (hurwitz24Cell_spherical_design (w μ)).2.2.1
    rw [hw_norm μ] at hd
    linarith
  have hexp : ∀ u : Hurwitz24Idx,
      quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v) =
        (∑ μ : Fin 4, (((hurwitz24Orthogonal u).1.mulVec v) μ) ^ 4) -
          (1 / 2 : ℝ) * (normSq4 v) ^ 2 := fun u ↦ by
    unfold quarticHarmonic4
    rw [hnorm_inv u]
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [hfourth_sum]
  have hcard : Fintype.card Hurwitz24Idx = 24 := by decide
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
  norm_num
  ring

private lemma isCompact_orthogonalGroup4_set :
    IsCompact (Matrix.orthogonalGroup (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hB : IsCompact ((Metric.closedBall (0 : ℝ) 1).matrix : Set (Matrix (Fin 4) (Fin 4) ℝ)) :=
    (isCompact_closedBall (0 : ℝ) 1).matrix
  have heq : (Matrix.orthogonalGroup (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) =
      {M : Matrix (Fin 4) (Fin 4) ℝ | M * Mᵀ = 1} := by
    ext M
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by rwa [Matrix.mem_orthogonalGroup_iff] at h,
      fun h ↦ by rwa [Matrix.mem_orthogonalGroup_iff]⟩
  have hcont_mul : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M * Mᵀ) :=
    continuous_matrix fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun k _ ↦
        (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j k)
  have hcl : IsClosed (Matrix.orthogonalGroup (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [heq]
    exact isClosed_eq hcont_mul continuous_const
  refine hB.of_isClosed_subset hcl fun M hM i j ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hMM : M * Mᵀ = 1 := by
    have hm : M ∈ Matrix.orthogonalGroup (Fin 4) ℝ := hM
    rwa [Matrix.mem_orthogonalGroup_iff] at hm
  have hii : ∑ k : Fin 4, M i k * M i k = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun P : Matrix (Fin 4) (Fin 4) ℝ ↦ P i i) hMM
  have hij : (M i j) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [sq, one_pow, ← hii]
    exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (M i k)) (Finset.mem_univ j)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hij zero_le_one)

instance instCompactSpaceOrthogonal4 : CompactSpace (Matrix.orthogonalGroup (Fin 4) ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_orthogonalGroup4_set

/-- **Exact Continuous `O(4)` Haar Integral Vanishing (`integral_orthogonalGroup4_quarticHarmonic4_eq_zero`):**
    Averaging `quarticHarmonic4 (Q *ᵥ v)` over the compact orthogonal group `O(4)` with respect to
    `probHaar` gives `0` identically for every `v : Spacetime4`. -/
theorem integral_orthogonalGroup4_quarticHarmonic4_eq_zero (v : Spacetime4) :
    (∫ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      quarticHarmonic4 (Q.1.mulVec v)
        ∂(probHaar (Matrix.orthogonalGroup (Fin 4) ℝ))) = 0 := by
  let G4 := Matrix.orthogonalGroup (Fin 4) ℝ
  set I : ℝ := ∫ Q : G4, quarticHarmonic4 (Q.1.mulVec v) ∂(probHaar G4)
  have hcont : Continuous (fun Q : G4 ↦ quarticHarmonic4 (Q.1.mulVec v)) := by
    unfold quarticHarmonic4 normSq4
    have hcoord : ∀ μ : Fin 4, Continuous (fun Q : G4 ↦ (Q.1.mulVec v) μ) := fun μ ↦ by
      change Continuous (fun Q : G4 ↦ ∑ ν : Fin 4, Q.1 μ ν * v ν)
      refine continuous_finsetSum _ fun ν _ ↦ ?_
      exact (continuous_subtype_val.matrix_elem μ ν).mul continuous_const
    exact (continuous_finsetSum _ fun μ _ ↦ (hcoord μ).pow 4).sub
      (continuous_const.mul ((continuous_finsetSum _ fun μ _ ↦ (hcoord μ).pow 2).pow 2))
  have hint : ∀ u : Hurwitz24Idx,
      Integrable (fun Q : G4 ↦ quarticHarmonic4 (((hurwitz24Orthogonal u) * Q).1.mulVec v))
        (probHaar G4) := fun u ↦
    (hcont.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hleft_eq : ∀ u : Hurwitz24Idx,
      (∫ Q : G4, quarticHarmonic4 (((hurwitz24Orthogonal u) * Q).1.mulVec v) ∂(probHaar G4)) = I := by
    intro u
    have hm : Measurable (fun Q : G4 ↦ hurwitz24Orthogonal u * Q) := measurable_const_mul _
    have hmap := probHaar_mul_left G4 (hurwitz24Orthogonal u)
    have hsm : AEStronglyMeasurable (fun R : G4 ↦ quarticHarmonic4 (R.1.mulVec v))
        (Measure.map (fun Q : G4 ↦ hurwitz24Orthogonal u * Q) (probHaar G4)) := by
      rw [hmap]
      exact hcont.aestronglyMeasurable
    have hi := MeasureTheory.integral_map hm.aemeasurable hsm
    rw [hmap] at hi
    exact hi.symm
  have hsum24 : (∑ u : Hurwitz24Idx,
      ∫ Q : G4, quarticHarmonic4 (((hurwitz24Orthogonal u) * Q).1.mulVec v) ∂(probHaar G4)) = 24 * I := by
    simp_rw [hleft_eq]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card Hurwitz24Idx = 24 := by decide
    rw [hcard, nsmul_eq_mul]
    norm_num
  have hsum0 : (∑ u : Hurwitz24Idx,
      ∫ Q : G4, quarticHarmonic4 (((hurwitz24Orthogonal u) * Q).1.mulVec v) ∂(probHaar G4)) = 0 := by
    rw [← integral_finsetSum Finset.univ fun u _ ↦ hint u]
    have hpt : ∀ Q : G4,
        (∑ u : Hurwitz24Idx, quarticHarmonic4 (((hurwitz24Orthogonal u) * Q).1.mulVec v)) = 0 := fun Q ↦ by
      have hassoc : ∀ u : Hurwitz24Idx,
          ((hurwitz24Orthogonal u) * Q).1.mulVec v =
            (hurwitz24Orthogonal u).1.mulVec (Q.1.mulVec v) := fun u ↦ by
        change ((hurwitz24Orthogonal u).1 * Q.1).mulVec v = _
        rw [Matrix.mulVec_mulVec]
      simp_rw [hassoc]
      exact sum_hurwitz24Orthogonal_quarticHarmonic4_eq_zero (Q.1.mulVec v)
    simp_rw [hpt, integral_zero]
  linarith

/-- **Exact `L²(ℝ⁴)` Orthogonality Against Every `O(4)`-Invariant Scalar Kernel
    (`integral_radialProfile_mul_quarticHarmonic4_eq_zero`):**
    For every `O(4)`-invariant scalar weight `W : Spacetime4 → ℝ` (in particular any radial function
    `g(euclidNormSq4 v)` such as a 4D Gaussian `exp(-α ‖v‖²)`), `W * quarticHarmonic4` integrates to `0`
    over `ℝ⁴`. -/
theorem integral_radialProfile_mul_quarticHarmonic4_eq_zero
    {W : Spacetime4 → ℝ}
    (hW_inv : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4), W (Q.1.mulVec v) = W v)
    (hint : Integrable (fun v : Spacetime4 ↦ W v * quarticHarmonic4 v) volume) :
    (∫ v : Spacetime4, W v * quarticHarmonic4 v) = 0 := by
  set I : ℝ := ∫ v : Spacetime4, W v * quarticHarmonic4 v
  have hu_int : ∀ u : Hurwitz24Idx,
      Integrable (fun v : Spacetime4 ↦
        W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) volume := by
    intro u
    have hmp := measurePreserving_o4Equiv4 (hurwitz24Orthogonal u)
    have hcomp := hmp.integrable_comp_of_integrable hint
    refine hcomp.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    change W ((hurwitz24Orthogonal u).1.mulVec v) *
        quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v) = _
    rw [hW_inv (hurwitz24Orthogonal u) v]
  have hu_eq : ∀ u : Hurwitz24Idx,
      (∫ v : Spacetime4, W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) = I := by
    intro u
    have hmp := measurePreserving_o4Equiv4 (hurwitz24Orthogonal u)
    have hchg := MeasurePreserving.integral_comp'
      (f := (o4Equiv4 (hurwitz24Orthogonal u)).toHomeomorph.toMeasurableEquiv)
      hmp (fun y : Spacetime4 ↦ W y * quarticHarmonic4 y)
    dsimp [I]
    rw [← hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v) =
      W ((hurwitz24Orthogonal u).1.mulVec v) * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)
    rw [hW_inv (hurwitz24Orthogonal u) v]
  have h24 : (∑ u : Hurwitz24Idx,
      ∫ v : Spacetime4, W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) = 24 * I := by
    simp_rw [hu_eq]
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card Hurwitz24Idx = 24 := by decide
    rw [hcard, nsmul_eq_mul]
    norm_num
  have h0 : (∑ u : Hurwitz24Idx,
      ∫ v : Spacetime4, W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) = 0 := by
    rw [← integral_finsetSum Finset.univ fun u _ ↦ hu_int u]
    have hpt : ∀ v : Spacetime4,
        (∑ u : Hurwitz24Idx, W v * quarticHarmonic4 ((hurwitz24Orthogonal u).1.mulVec v)) = 0 := fun v ↦ by
      rw [← Finset.mul_sum, sum_hurwitz24Orthogonal_quarticHarmonic4_eq_zero v, mul_zero]
    simp_rw [hpt, integral_zero]
  linarith

/-- **Zero Downward RG Mixing on Every UV Momentum Shell (`annulus_integral_quarticHarmonic4_orthogonality`):**
    On any momentum shell `S = {p : Spacetime4 | r₁² ≤ euclidNormSq4 p ∧ euclidNormSq4 p ≤ r₂²}`
    (`0 ≤ r₂`) and any continuous radial weight `w : ℝ → ℝ` (such as a Gaussianpropagator/cutoff weight),
    the spin-4 harmonic `quarticHarmonic4 p` integrates to **exact zero** on `S`, and `dim6AnisoSymbol4D`
    projects purely onto its `O(4)`-scalar `(1/2) ‖p‖⁶` piece with zero marginal spin-4 leakage! -/
theorem annulus_integral_quarticHarmonic4_orthogonality (r₁ r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    {w : ℝ → ℝ} (hw : Continuous w) :
    let shell : Set Spacetime4 := {p : Spacetime4 | r₁ ^ 2 ≤ euclidNormSq4 p ∧ euclidNormSq4 p ≤ r₂ ^ 2}
    (∫ p : Spacetime4, shell.indicator (fun p ↦ w (euclidNormSq4 p)) p * quarticHarmonic4 p) = 0 ∧
      (∫ p : Spacetime4, shell.indicator (fun p ↦ w (euclidNormSq4 p)) p * dim6AnisoSymbol4D p) =
        (1 / 2 : ℝ) *
          ∫ p : Spacetime4,
            shell.indicator (fun p ↦ w (euclidNormSq4 p)) p * (euclidNormSq4 p) ^ 3 := by
  intro shell
  have hshell_meas : MeasurableSet shell :=
    (isClosed_le continuous_const continuous_euclidNormSq4).inter
      (isClosed_le continuous_euclidNormSq4 continuous_const) |>.measurableSet
  have hsub_ball : shell ⊆ Metric.closedBall (0 : Spacetime4) r₂ := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr₂]
    intro μ
    rw [Real.norm_eq_abs]
    have hμ : (p μ) ^ 2 ≤ r₂ ^ 2 := by
      have hle : (p μ) ^ 2 ≤ euclidNormSq4 p :=
        Finset.single_le_sum (fun ν _ ↦ sq_nonneg (p ν)) (Finset.mem_univ μ)
      exact hle.trans hp.2
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hr₂)
  have hcont_q4 : Continuous quarticHarmonic4 := by
    unfold quarticHarmonic4 normSq4
    exact (continuous_finsetSum _ fun μ _ ↦ (continuous_apply μ).pow 4).sub
      (continuous_const.mul ((continuous_finsetSum _ fun μ _ ↦ (continuous_apply μ).pow 2).pow 2))
  have hint_prod : ∀ {g : Spacetime4 → ℝ}, Continuous g →
      Integrable (fun p : Spacetime4 ↦ shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * g p) volume := by
    intro g hg
    have hc : Continuous (fun p : Spacetime4 ↦ w (euclidNormSq4 p) * g p) :=
      (hw.comp continuous_euclidNormSq4).mul hg
    have hball_int : IntegrableOn (fun p : Spacetime4 ↦ w (euclidNormSq4 p) * g p)
        (Metric.closedBall (0 : Spacetime4) r₂) volume :=
      hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Spacetime4) r₂)
    have hsh_int : IntegrableOn (fun p : Spacetime4 ↦ w (euclidNormSq4 p) * g p) shell volume :=
      hball_int.mono_set hsub_ball
    refine (hsh_int.integrable_indicator hshell_meas).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ shell <;> simp [hp]
  have hW_inv : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (p : Spacetime4),
      shell.indicator (fun q ↦ w (euclidNormSq4 q)) (Q.1.mulVec p) =
        shell.indicator (fun q ↦ w (euclidNormSq4 q)) p := by
    intro Q p
    have hn : euclidNormSq4 (Q.1.mulVec p) = euclidNormSq4 p :=
      euclidNormSq4_o4Equiv4 Q p
    have hmem : (Q.1.mulVec p ∈ shell) ↔ (p ∈ shell) := by
      simp only [shell, Set.mem_ofPred_eq, hn]
    by_cases hp : p ∈ shell
    · rw [Set.indicator_of_mem (hmem.mpr hp), Set.indicator_of_mem hp, hn]
    · rw [Set.indicator_of_notMem (mt hmem.mp hp), Set.indicator_of_notMem hp]
  have hz : (∫ p : Spacetime4, shell.indicator (fun p ↦ w (euclidNormSq4 p)) p * quarticHarmonic4 p) = 0 :=
    integral_radialProfile_mul_quarticHarmonic4_eq_zero hW_inv (hint_prod hcont_q4)
  refine ⟨hz, ?_⟩
  have hcont_n3 : Continuous (fun p : Spacetime4 ↦ (euclidNormSq4 p) ^ 3) :=
    continuous_euclidNormSq4.pow 3
  have hcont_qn : Continuous (fun p : Spacetime4 ↦ quarticHarmonic4 p * euclidNormSq4 p) :=
    hcont_q4.mul continuous_euclidNormSq4
  have hrew : (fun p : Spacetime4 ↦
      shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * dim6AnisoSymbol4D p) =
      fun p ↦
        (1 / 2 : ℝ) * (shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * (euclidNormSq4 p) ^ 3) +
          (shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * euclidNormSq4 p) * quarticHarmonic4 p := by
    funext p
    rw [(hypercubicQuartic4_and_dim6_decomp p).2]
    ring
  have hW2_inv : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (p : Spacetime4),
      (shell.indicator (fun q ↦ w (euclidNormSq4 q)) (Q.1.mulVec p) *
          euclidNormSq4 (Q.1.mulVec p)) =
        shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * euclidNormSq4 p := fun Q p ↦ by
    have hn : euclidNormSq4 (Q.1.mulVec p) = euclidNormSq4 p := euclidNormSq4_o4Equiv4 Q p
    rw [hW_inv Q p, hn]
  have hint2 : Integrable (fun p : Spacetime4 ↦
      (shell.indicator (fun q ↦ w (euclidNormSq4 q)) p * euclidNormSq4 p) * quarticHarmonic4 p) volume :=
    (hint_prod hcont_qn).congr (Filter.Eventually.of_forall fun p ↦ by ring)
  have hz2 := integral_radialProfile_mul_quarticHarmonic4_eq_zero hW2_inv hint2
  rw [hrew, integral_add ((hint_prod hcont_n3).const_mul (1 / 2 : ℝ)) hint2,
    integral_const_mul, hz2, add_zero]

end HurwitzOrthogonalityAndZeroMixing

/-!
## Step 3: Explicit Pythagorean `(3/5, 4/5)` Spin-4 Defect Identity & Irrelevant `a² |log a|^p` Decay

Evaluating `quarticHarmonic4 (rot01Matrix c s *ᵥ v) - quarticHarmonic4 v` for `c² + s² = 1` cancels
the `O(4)`-scalar `(1/2) ‖v‖⁴` piece identically and exhibits the pure spin-4 (`4θ` angular frequency)
rotational jump. At the canonical rational Pythagorean rotation `(3/5, 4/5)` and unit axis vector
`axisVec4 0 = (1, 0, 0, 0)`, the defect equals `-288 / 625 ≠ 0`.

When multiplied by bare `a⁶` and renormalized by `canonicalCubeScale c_R a_lat m = c_R⁻¹ a_m⁻⁴`,
dimension-6 anisotropy contracts as `c_R⁻¹ a_m²` — and even with arbitrary logarithmic anomalous-dimension
powers `(1 + |log a_m|)^p`, `C * a_m² * (1 + |log a_m|)^p → 0` as `a_m → 0⁺`.
-/

section PythagoreanDefectAndIrrelevantScaling

/-- Exact spin-4 rotational difference of `quarticHarmonic4` under any `(0, 1)`-plane rotation
    `rot01Matrix c s` (`c² + s² = 1`), together with the concrete Pythagorean `(3/5, 4/5)` values
    `-288 / 625` at `(1, 0, 0, 0)` and `+1152 / 625` at `(1, 1, 0, 0)`. -/
theorem quarticHarmonic4_rot01Matrix_and_pythagorean35_eval :
    (∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ∀ v : Spacetime4,
      quarticHarmonic4 ((rot01Matrix c s).mulVec v) - quarticHarmonic4 v =
        (c * v 0 - s * v 1) ^ 4 + (s * v 0 + c * v 1) ^ 4 - ((v 0) ^ 4 + (v 1) ^ 4)) ∧
      quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) -
        quarticHarmonic4 (axisVec4 0) = -(288 / 625 : ℝ) ∧
      quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) ≠
        quarticHarmonic4 (axisVec4 0) ∧
      quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (![(1 : ℝ), 1, 0, 0])) -
        quarticHarmonic4 (![(1 : ℝ), 1, 0, 0]) = (1152 / 625 : ℝ) := by
  have hgen : ∀ (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ∀ v : Spacetime4,
      quarticHarmonic4 ((rot01Matrix c s).mulVec v) - quarticHarmonic4 v =
        (c * v 0 - s * v 1) ^ 4 + (s * v 0 + c * v 1) ^ 4 - ((v 0) ^ 4 + (v 1) ^ 4) := by
    intro c s hcs v
    have hnorm : normSq4 ((rot01Matrix c s).mulVec v) = normSq4 v := by
      let R : Matrix.orthogonalGroup (Fin 4) ℝ := rot01Orthogonal c s hcs
      rw [← euclidNormSq4_eq_normSq4, ← euclidNormSq4_eq_normSq4]
      exact euclidNormSq4_o4Equiv4 R v
    unfold quarticHarmonic4
    rw [hnorm]
    have h0 : ((rot01Matrix c s).mulVec v) 0 = c * v 0 - s * v 1 := by
      simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]
    have h1 : ((rot01Matrix c s).mulVec v) 1 = s * v 0 + c * v 1 := by
      simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h2 : ((rot01Matrix c s).mulVec v) 2 = v 2 := by
      simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h3 : ((rot01Matrix c s).mulVec v) 3 = v 3 := by
      simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, h0, h1, h2, h3]
    ring
  have h35 : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hax : quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) -
      quarticHarmonic4 (axisVec4 0) = -(288 / 625 : ℝ) := by
    rw [hgen (3 / 5) (4 / 5) h35 (axisVec4 0)]
    simp [axisVec4]
    norm_num
  have hdiag : quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (![(1 : ℝ), 1, 0, 0])) -
      quarticHarmonic4 (![(1 : ℝ), 1, 0, 0]) = (1152 / 625 : ℝ) := by
    rw [hgen (3 / 5) (4 / 5) h35 (![(1 : ℝ), 1, 0, 0])]
    norm_num
  exact ⟨hgen, hax, by linarith, hdiag⟩

/-- Exact `a⁶ * a⁻⁴ = a²` power-counting identity under `canonicalCubeScale c_R a_lat m`, and
    convergence to `0` of `C * (a_lat m)² * (1 + |log(a_lat m)|)^p` for EVERY logarithmic exponent `p : ℕ`
    whenever `0 < a_lat m` and `a_lat m → 0`. -/
theorem dim6_canonicalScale_and_log_suppression
    (c_R : ℝ)
    {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (C : ℝ) (p : ℕ) :
    (∀ m : ℕ, (a_lat m) ^ 6 * canonicalCubeScale c_R a_lat m = c_R⁻¹ * (a_lat m) ^ 2) ∧
      Tendsto (fun m : ℕ ↦ C * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p) atTop (𝓝 0) := by
  have hscale : ∀ m : ℕ, (a_lat m) ^ 6 * canonicalCubeScale c_R a_lat m = c_R⁻¹ * (a_lat m) ^ 2 := by
    intro m
    unfold canonicalCubeScale
    have hne : a_lat m ≠ 0 := (ha_pos m).ne'
    field_simp [hne]
  refine ⟨hscale, ?_⟩
  have hcore : Tendsto (fun m : ℕ ↦ (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p) atTop (𝓝 0) := by
    have hev1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 := ha_zero.eventually (eventually_le_nhds one_pos)
    let K_p : ℝ := ((p + 1 : ℕ) : ℝ) ^ (p + 1)
    have hup : Tendsto (fun m : ℕ ↦ K_p * a_lat m) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul K_p
    refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_ hup
    filter_upwards [hev1] with m hm1
    set a := a_lat m
    have ha : 0 < a := ha_pos m
    have hinv_ge1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr hm1
    have hL_nn : 0 ≤ Real.log (a⁻¹) := Real.log_nonneg hinv_ge1
    have habs_log : |Real.log a| = Real.log (a⁻¹) := by
      rw [abs_of_nonpos (Real.log_nonpos ha.le hm1), ← Real.log_inv]
    rw [habs_log]
    set L : ℝ := Real.log (a⁻¹)
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hp1_ge1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    set z : ℝ := L / ((p + 1 : ℕ) : ℝ)
    have hz_nn : 0 ≤ z := div_nonneg hL_nn hp1_pos.le
    have hlin : 1 + L ≤ ((p + 1 : ℕ) : ℝ) * (1 + z) := by
      dsimp [z]
      have hmul : ((p + 1 : ℕ) : ℝ) * (1 + L / ((p + 1 : ℕ) : ℝ)) = ((p + 1 : ℕ) : ℝ) + L := by
        field_simp [hp1_pos.ne']
      rw [hmul]
      linarith
    have hpow_le : (1 + L) ^ p ≤ K_p * (1 + z) ^ (p + 1) := by
      calc (1 + L) ^ p
          ≤ (1 + L) ^ (p + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ p)
        _ ≤ (((p + 1 : ℕ) : ℝ) * (1 + z)) ^ (p + 1) :=
            pow_le_pow_left₀ (by linarith) hlin (p + 1)
        _ = K_p * (1 + z) ^ (p + 1) := by rw [mul_pow]
    have hexp_bound : (1 + z) ^ (p + 1) ≤ a⁻¹ := by
      have h1z : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      calc (1 + z) ^ (p + 1)
          ≤ (Real.exp z) ^ (p + 1) := pow_le_pow_left₀ (by linarith) h1z (p + 1)
        _ = Real.exp (((p + 1 : ℕ) : ℝ) * z) := (Real.exp_nat_mul z (p + 1)).symm
        _ = Real.exp L := by
            congr 1
            dsimp [z]
            field_simp [hp1_pos.ne']
        _ = a⁻¹ := Real.exp_log (inv_pos.mpr ha)
    calc a ^ 2 * (1 + L) ^ p
        ≤ a ^ 2 * (K_p * (1 + z) ^ (p + 1)) := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg a)
      _ ≤ a ^ 2 * (K_p * a⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_bound (by positivity)) (sq_nonneg a)
      _ = K_p * a := by field_simp [ha.ne']
  have hC := hcore.const_mul C
  simpa [mul_assoc] using hC

end PythagoreanDefectAndIrrelevantScaling

/-!
## Step 4: Quantitative `latticeSchwinger` / `siteCorr` / `ymExpect4D` Rotational Comparison on
   `OffDiagSchwartzSubmodule k` (Direct Input Bridge to `RS3b`'s `hrot`)

For any `k`-point off-diagonal Schwartz test function `F : OffDiagSchwartzSubmodule k`, its support
lies inside a separated compact shell `offDiagShell4D k δ ∩ ballN k R` (`0 < δ`, `0 < R`).
Because BOTH `offDiagShell4D k δ` and `ballN k R` are invariant under every orthogonal transformation
`Q ∈ O(4)`, changing variables `y = o4EquivN k Q x` in `latticeSchwinger` expresses the rotational
difference directly as
  `latticeSchwinger(Q · F) - latticeSchwinger(F) = ∫ F(y) (siteCorr(Q⁻¹ y) - siteCorr(y)) dy`.

Whenever `siteCorr` on `offDiagShell4D k δ ∩ ballN k R` approximates ANY `O(4)`-invariant kernel
`K_iso` up to `C * a²` (or `ε_m → 0`), the `O(4)`-invariant piece `K_iso(Q⁻¹ y) = K_iso(y)` cancels
identically, bounding the `latticeSchwinger` rotational defect by `2 * C * a² * ∫ ‖F‖`!
-/

section LatticeSchwingerRotationalComparison

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma o4EquivN_inv_mul_cancel (k : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN k) :
    o4EquivN k Q⁻¹ (o4EquivN k Q x) = x := by
  funext i μ
  change (Q⁻¹.1.mulVec (Q.1.mulVec (x i))) μ = x i μ
  rw [Matrix.mulVec_mulVec]
  have hinv : Q⁻¹.1 * Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  rw [hinv, Matrix.one_mulVec]

/-- Exact change-of-variables representation of `latticeSchwinger(Q · F) - latticeSchwinger(F)`
    against `siteCorr(o4EquivN k Q⁻¹ y) - siteCorr(y)`. -/
theorem latticeSchwinger_schwartzO4N_sub_eq_integral
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN k) ℂ) :
    latticeSchwinger s β N a φ k (schwartzO4N k Q F) - latticeSchwinger s β N a φ k F =
      ∫ y : SpacetimeN k,
        F y * (((siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) - siteCorr s β N a φ k y : ℝ)) : ℂ) := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hpoint : ∀ x : SpacetimeN k,
      schwartzO4N k Q F x * ((siteCorr s β N a φ k x : ℝ) : ℂ) =
        F (o4EquivN k Q x) * ((siteCorr s β N a φ k (o4EquivN k Q⁻¹ (o4EquivN k Q x)) : ℝ) : ℂ) := by
    intro x
    rw [o4EquivN_inv_mul_cancel]
    rfl
  have hchg : (∫ x : SpacetimeN k, schwartzO4N k Q F x * ((siteCorr s β N a φ k x : ℝ) : ℂ)) =
      ∫ y : SpacetimeN k, F y * ((siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) : ℝ) : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN k Q).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN k Q)
      (fun y : SpacetimeN k ↦ F y * ((siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) : ℝ) : ℂ))
  rw [hchg]
  have hF_int : Integrable (fun y : SpacetimeN k ↦ F y) volume := F.integrable
  have hint1 : Integrable
      (fun y : SpacetimeN k ↦ F y * ((siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) : ℝ) : ℂ)) volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN k ↦ ((siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp
        ((measurable_siteCorr s β N a φ k).comp (o4EquivN k Q⁻¹).continuous.measurable)).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s β N φ k) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s β N a φ k _
  have hint2 : Integrable
      (fun y : SpacetimeN k ↦ F y * ((siteCorr s β N a φ k y : ℝ) : ℂ)) volume := by
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN k ↦ ((siteCorr s β N a φ k y : ℝ) : ℂ)) volume :=
      (memLp_siteCorr s β N a φ k).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := siteCorrBound s β N φ k) hm
      (Filter.Eventually.of_forall fun y ↦ ?_)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s β N a φ k y
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  push_cast
  ring

/-- **Quantitative `O(a²)` Rotational Defect Bound on `OffDiagSchwartzSubmodule k`
    (`norm_latticeSchwinger_rot_sub_le_of_o4Kernel_approx`):**
    Whenever `F : OffDiagSchwartzSubmodule k` satisfies `IsOffDiagWithSep k δ R F.1` and separated
    `siteCorr` on `offDiagShell4D k δ ∩ ballN k R` differs from a `Q⁻¹`-invariant kernel `K_iso`
    by at most `C * a²`, the `Q`-rotational defect of `latticeSchwinger` is at most
    `(2 * C * a²) * ∫ y, ‖F.1 y‖`. -/
theorem norm_latticeSchwinger_rot_sub_le_of_o4Kernel_approx
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    {δ R : ℝ} (F : OffDiagSchwartzSubmodule k) (hsep : IsOffDiagWithSep k δ R F.1)
    {K_iso : SpacetimeN k → ℝ}
    (hK_inv : ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) →
      K_iso (o4EquivN k Q⁻¹ y) = K_iso y)
    (C : ℝ)
    (happrox : ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) →
      |siteCorr s β N a φ k y - K_iso y| ≤ C * a ^ 2) :
    ‖latticeSchwinger s β N a φ k (schwartzO4N k Q F.1) -
        latticeSchwinger s β N a φ k F.1‖ ≤
      (2 * C * a ^ 2) * ∫ y : SpacetimeN k, ‖F.1 y‖ := by
  rw [latticeSchwinger_schwartzO4N_sub_eq_integral, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((F.1.integrable (μ := volume)).norm.const_mul (2 * C * a ^ 2))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hFy : F.1 y = 0
  · simp [hFy]
  · have hy_bdd : ∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2 := (hsep.2.2 y hFy).1
    have hy_shell : y ∈ offDiagShell4D k δ := (hsep.2.2 y hFy).2
    have hQy_shell : o4EquivN k Q⁻¹ y ∈ offDiagShell4D k δ :=
      offDiagShell4D_o4 k δ Q⁻¹ hy_shell
    have hQy_bdd : ∀ i : Fin k, euclidNormSq4 (o4EquivN k Q⁻¹ y i) ≤ R ^ 2 := fun i ↦ by
      change euclidNormSq4 (o4Equiv4 Q⁻¹ (y i)) ≤ R ^ 2
      rw [euclidNormSq4_o4Equiv4 Q⁻¹ (y i)]
      exact hy_bdd i
    have h1 := happrox (o4EquivN k Q⁻¹ y) hQy_shell hQy_bdd
    have h2 := happrox y hy_shell hy_bdd
    have hdiff_le :
        |siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) - siteCorr s β N a φ k y| ≤ 2 * C * a ^ 2 := by
      have hid : siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) - siteCorr s β N a φ k y =
          (siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) - K_iso (o4EquivN k Q⁻¹ y)) -
            (siteCorr s β N a φ k y - K_iso y) := by
        rw [hK_inv y hy_shell hy_bdd]
        ring
      rw [hid]
      linarith [abs_sub (siteCorr s β N a φ k (o4EquivN k Q⁻¹ y) - K_iso (o4EquivN k Q⁻¹ y))
        (siteCorr s β N a φ k y - K_iso y)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg (F.1 y))

/-- Specialization of `norm_latticeSchwinger_rot_sub_le_of_o4Kernel_approx` to the canonical
    Pythagorean plane rotation `rot01Orthogonal (3 / 5) (4 / 5) _`. -/
theorem norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ)
    {δ R : ℝ} (F : OffDiagSchwartzSubmodule k) (hsep : IsOffDiagWithSep k δ R F.1)
    {K_iso : SpacetimeN k → ℝ}
    (hK_o4 : ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
      K_iso (o4EquivN k Q y) = K_iso y)
    (C : ℝ)
    (happrox : ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) →
      |siteCorr s β N a φ k y - K_iso y| ≤ C * a ^ 2) :
    ‖latticeSchwinger s β N a φ k
        (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
      latticeSchwinger s β N a φ k F.1‖ ≤
      (2 * C * a ^ 2) * ∫ y : SpacetimeN k, ‖F.1 y‖ :=
  norm_latticeSchwinger_rot_sub_le_of_o4Kernel_approx s β N a φ k
    (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F hsep
    (fun y _ _ ↦ hK_o4 _ y) C happrox

/-- **Parametric Asymptotic Schedule Transfer to `RS3b`'s `hrot`
    (`latticeSchwinger_rot01_tendsto_zero_of_o4Kernel_log_bound`):**
    For any lattice observable family `φ_fam m` (applicable uniformly across every Jaffe-Witten
    channel `0^{++}, 0^{-+}, 2^{++}`, curvature quadratics, and displaced loop combinations) along a
    schedule `(N_lat, a_lat, β_lat)` with `0 < a_lat m`, `a_lat m → 0`, and `N_lat m * a_lat m → ∞`:
    if on each fixed off-diagonal shell `offDiagShell4D k δ` inside the quarter-box radius
    `euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2` the separated correlation `siteCorr`
    approximates an `O(4)`-invariant kernel `K_iso m` up to
    `C_k * (a_lat m)² * (1 + |log(a_lat m)|)^{p_k}`, then the Pythagorean `(3/5, 4/5)` `latticeSchwinger`
    defect tends to `0` at every arity `k : ℕ` and every `F : OffDiagSchwartzSubmodule k`. -/
theorem latticeSchwinger_rot01_tendsto_zero_of_o4Kernel_log_bound
    (s : G → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (φ_fam : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (happrox : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k y - K_iso m y| ≤
            C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k) :
    ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k F.1)
        atTop (𝓝 0) := by
  intro k F
  obtain ⟨δ, R, hsep⟩ := F.2
  have hδ : 0 < δ := hsep.1
  have hR : 0 < R := hsep.2.1
  obtain ⟨K_iso, C_k, p_k, _hCk_nn, hK_o4, hev_app⟩ := happrox k hδ
  have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
    hIR.eventually (eventually_gt_atTop (4 * R))
  set I_F : ℝ := ∫ y : SpacetimeN k, ‖F.1 y‖
  have hdecay :=
    (dim6_canonicalScale_and_log_suppression 1 ha_pos ha_zero (2 * C_k * I_F) p_k).2
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [hev_app, hball_ev] with m hm_app hm_ball
  set C_eff : ℝ := C_k * (1 + |Real.log (a_lat m)|) ^ p_k
  have hsub_ball : ∀ y : SpacetimeN k, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R ^ 2) →
      (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) := by
    intro y hy i
    have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
    exact (hy i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
  have hbnd := norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq
    s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k F hsep
    (hK_o4 m) C_eff
    (fun y hy_sh hy_bd ↦ by
      have h := hm_app y hy_sh (hsub_ball y hy_bd)
      calc |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k y - K_iso m y|
          ≤ C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := h
        _ = C_eff * (a_lat m) ^ 2 := by dsimp [C_eff]; ring)
  calc ‖latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k
          (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
        latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_fam m) k F.1‖
      ≤ (2 * C_eff * (a_lat m) ^ 2) * I_F := hbnd
    _ = 2 * C_k * I_F * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := by
        dsimp [C_eff]; ring

/-- **Canonical `rescaledCubeField` Specialization (`rescaledCubeField_rot01_tendsto_zero_of_o4Kernel_log_bound`):**
    Immediate specialization of `latticeSchwinger_rot01_tendsto_zero_of_o4Kernel_log_bound` to
    `rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))`, directly matching the `hrot` input of
    `groundedYangMills4D_of_rescaledSchedule`. -/
theorem rescaledCubeField_rot01_tendsto_zero_of_o4Kernel_log_bound
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (happrox : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y - K_iso m y| ≤
            C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k) :
    ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0) :=
  latticeSchwinger_rot01_tendsto_zero_of_o4Kernel_log_bound C.wilsonPlaq N_lat a_lat ha_pos ha_zero
    hIR β_lat (fun m ↦ rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) happrox

end LatticeSchwingerRotationalComparison

end

end Aperanton.AnisotropyDim6Suppression4D

#print axioms Aperanton.AnisotropyDim6Suppression4D.hypercubicQuartic4_and_dim6_decomp
#print axioms Aperanton.AnisotropyDim6Suppression4D.quarticHarmonic4_signedPerm4_invariant
#print axioms Aperanton.AnisotropyDim6Suppression4D.quarticHarmonic4_sharp_enclosure
#print axioms Aperanton.AnisotropyDim6Suppression4D.quartic_scalar_coeff_unique_half
#print axioms Aperanton.AnisotropyDim6Suppression4D.sum_hurwitz24Orthogonal_quarticHarmonic4_eq_zero
#print axioms Aperanton.AnisotropyDim6Suppression4D.integral_orthogonalGroup4_quarticHarmonic4_eq_zero
#print axioms Aperanton.AnisotropyDim6Suppression4D.integral_radialProfile_mul_quarticHarmonic4_eq_zero
#print axioms Aperanton.AnisotropyDim6Suppression4D.annulus_integral_quarticHarmonic4_orthogonality
#print axioms Aperanton.AnisotropyDim6Suppression4D.quarticHarmonic4_rot01Matrix_and_pythagorean35_eval
#print axioms Aperanton.AnisotropyDim6Suppression4D.dim6_canonicalScale_and_log_suppression
#print axioms Aperanton.AnisotropyDim6Suppression4D.latticeSchwinger_schwartzO4N_sub_eq_integral
#print axioms Aperanton.AnisotropyDim6Suppression4D.norm_latticeSchwinger_rot_sub_le_of_o4Kernel_approx
#print axioms Aperanton.AnisotropyDim6Suppression4D.norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq
#print axioms Aperanton.AnisotropyDim6Suppression4D.latticeSchwinger_rot01_tendsto_zero_of_o4Kernel_log_bound
#print axioms Aperanton.AnisotropyDim6Suppression4D.rescaledCubeField_rot01_tendsto_zero_of_o4Kernel_log_bound
