/-
  Plaquette Baker-Campbell-Hausdorff Holonomy Expansion, Continuum Gluon Curvature Action Density,
  and Hyperoctahedral Odd-Parity Reflection Cancellation in Four Dimensions
  (`Aperanton.PlaquetteBCHSymanzikExpansion4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW PARALLEL TRANSPORT AROUND A TINY SQUARE MEASURES GLUON FIELD STRENGTH
  =====================================================================================================

  Imagine four-dimensional Euclidean spacetime modeled as a fine hypercubic crystal grid `Site4D N`
  whose nearest neighbors are separated by a microscopic distance `a > 0` (the lattice spacing).

  At each point `x` of this grid, subatomic matter carries an internal "color orientation" living in a
  compact simple non-abelian symmetry group `G` (represented faithfully up to finite center by unitary
  `d × d` complex matrices `carrierRange L ≤ U(d)`). Because internal reference frames at neighboring
  points have no built-in alignment, comparing a particle's internal state at `x` with its state one
  step away at `x + e_μ` requires a unitary parallel-transport rule `U(x, μ)` on the directed bond
  `(x, μ)`.

  1. FROM INFINITESIMAL GLUON POTENTIALS TO FINITE LINK TRANSPORTS:
     Near the continuum limit (`a → 0`), a smooth gluon potential assigns to each directed bond `e` an
     infinitesimal generator `X(e)` in the Lie algebra `𝔤 = lieTangent (carrierRange L)` of skew-Hermitian
     matrices (`X(e)ᴴ = -X(e)`). Stepping across one bond of length `a` rotates the internal frame by
     the unitary matrix exponential
       `U(e) = exp(a • X(e)) = 1 + a X(e) + (a² / 2) X(e)² + (a³ / 6) X(e)³ + ⋯`.

  2. WHY NON-COMMUTING GLUONS INTERACT WITH THEMSELVES (BAKER-CAMPBELL-HAUSDORFF CURVATURE):
     To measure the physical force field at `x` without depending on arbitrary local coordinate choices,
     we carry a color state around the four edges of an elementary `a × a` square ("plaquette") in the
     `(μ, ν)` plane:
       `U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹`.
     - If the symmetry group were commutative (like electromagnetism, where `A * B = B * A`), the
       exponentials would combine by ordinary addition:
         `exp(a X₁) exp(a X₂) exp(-a X₃) exp(-a X₄) = exp(a (X₁ + X₂ - X₃ - X₄))`.
       Here `linCurv4D X x μ ν = (X(x + e_μ, ν) - X(x, ν)) - (X(x + e_ν, μ) - X(x, μ))` is the discrete
       curl `a (∂_μ A_ν - ∂_ν A_μ)`. A spatially uniform potential (`X(y, ρ) = A_ρ`) has zero curl and
       produces zero electromagnetic field!
     - For nuclear gluons, however, matrices do NOT commute (`A * B ≠ B * A`). Expanding the two-step
       products `exp(a X₁) exp(a X₂)` and `exp(a X₄) exp(a X₃)` via the Baker-Campbell-Hausdorff series
       reveals an extra `O(a²)` commutator term `[X_μ, X_ν] = X_μ X_ν - X_ν X_μ` (`bchCurvComm4D`).
       Even when the potential is completely uniform in space (`linCurv4D = 0`), non-commuting gluons
       twist around the square and generate non-zero curvature `latCurv4D a X x μ ν = a [A_μ, A_ν]`.
       This non-abelian self-commutator is the microscopic origin of gluon self-interaction!

  3. EXACT TRACE VANISHING AT `O(a²)` AND EMERGENCE OF `-(1/2) ‖F_{μν}‖²` AT `O(a⁴)`:
     Wilson's lattice action evaluates the real trace `Re Tr(U_p)` (equivalently the unitary defect
     `d - Re Tr(U_p) = (1/2) ‖U_p - 1‖_F²`). Why does `Re Tr(U_p)` start at `O(a⁴)` with the exact
     continuum Yang-Mills action density `(1/2) ∑_{μ<ν} ‖F_{μν}‖_F²` rather than at `O(a²)`?
     - Every Lie-algebra element `Y ∈ 𝔤` of a compact simple group is both skew-Hermitian (`Yᴴ = -Y`,
       forcing `Re Tr(Y^{2k+1}) = 0` for all odd powers) and traceless (`Tr(Y) = 0` because `[𝔤, 𝔤] = 𝔤`).
       Thus the `O(a²)` linear trace `Tr(a • latCurv4D)` vanishes identically!
     - Using right-multiplication isometry `‖U₁ U₂ U₃⁻¹ U₄⁻¹ - 1‖_F = ‖U₁ U₂ - U₄ U₃‖_F` together with
       exact Frobenius orthogonality `⟨S, H⟩_F = 0` between skew-Hermitian (`Sᴴ = -S`) and Hermitian
       (`Hᴴ = +H`) matrices, the leading non-zero contribution to `d - Re Tr(U_p)` is `(a² / 2) ‖latCurv4D‖_F²`
       (`= (a⁴ / 2) ‖F_{μν}‖_F²`), while summing over all `24` boundary faces of the unit 4-cube `[x, x+1]⁴`
       in `plaqCubeCellField` yields the `O(4)`-scalar action density `(a² / (12 d)) ∑_{μ<ν} ‖F_{μν}‖_F²`.

  4. HYPEROCTAHEDRAL REFLECTION PARITY KILLING `O(a⁵)` ARTIFACTS INSIDE `ymExpect4D`:
     In Symanzik's local expansion of the lattice action and observables, local densities of engineering
     dimension `5` (`O(a⁵)`) carry an odd number of spacetime derivatives or odd lattice orientation
     parity, flipping sign (`F(g · U) = -F(U)`) under an improper reflection `g ∈ SignedPerm4` of the
     384-element hyperoctahedral group `B_4`. Because both `linkHaar4D` and `wilsonAction4D` are
     invariant under all `384` elements of `SignedPerm4` on every isotropic 4-torus `cube4 N`, every
     odd-parity `O(a⁵)` term integrates to **exact zero** inside `ymExpect4D`, leaving pure `O(a⁶)`
     dimension-6 Symanzik remainders (and `O(a⁸)` quartic-curvature remainders on commuting plaquettes).
-/
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.KillingBasisForceIdentity4D
import Aperanton.GaugeCurvatureDualAndStress4D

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

namespace Aperanton.PlaquetteBCHSymanzikExpansion4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Nat Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatticeGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.GaugeCurvatureDualAndStress4D
open SignedPerm4

noncomputable section

/-!
## Step 1: Discrete Gluon Potentials, Linearized Curl, and Baker-Campbell-Hausdorff Curvature

On a four-dimensional periodic lattice `Site4D N`, an infinitesimal gluon potential assigns a
`d × d` complex matrix `X(e)` to each directed bond `e = (x, μ)`. Around the elementary plaquette
`(x, μ, ν)` spanned by `A₁ = X(x, μ)`, `A₂ = X(x + e_μ, ν)`, `A₃ = X(x + e_ν, μ)`, and `A₄ = X(x, ν)`:
- `linCurv4D X x μ ν = A₁ + A₂ - A₃ - A₄` measures the abelian finite-difference curl
  `Δ_μ X_ν - Δ_ν X_μ`;
- `bchCurvComm4D X x μ ν = (1/2) ([A₁, A₂] + [A₃, A₄] - [A₁ + A₂, A₃ + A₄])` captures the quadratic
  Baker-Campbell-Hausdorff non-commutativity of the four link exponentials;
- `latCurv4D a X x μ ν = linCurv4D X x μ ν + a • bchCurvComm4D X x μ ν` combines both into the full
  non-abelian lattice field-strength 2-form inside the Lie algebra `lieTangent`.
-/

section DiscreteCurvatureAlgebra

/-- Matrix commutator `[A, B] = A * B - B * A` measuring non-commutativity of two infinitesimal
    symmetry generators. -/
def lieBrack {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

@[simp]
lemma lieBrack_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    lieBrack A A = 0 := by
  simp [lieBrack]

lemma lieBrack_swap {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    lieBrack B A = -lieBrack A B := by
  unfold lieBrack
  abel

lemma skew_lieBrack {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    (lieBrack A B)ᴴ = -lieBrack A B := by
  unfold lieBrack
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB]
  noncomm_ring

lemma trace_lieBrack {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (lieBrack A B) = 0 := by
  unfold lieBrack
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma frobNorm_lieBrack_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (lieBrack A B) ≤ 2 * (frobNorm A * frobNorm B) := by
  unfold lieBrack
  have h1 := frobNorm_sub_le (A * B) (B * A)
  have h2 := frobNorm_mul_le A B
  have h3 := frobNorm_mul_le B A
  linarith

/-- Linearized (abelian) lattice field-strength 2-form around the `(μ, ν)` plaquette at site `x`:
    `X(x, μ) + X(x + e_μ, ν) - X(x + e_ν, μ) - X(x, ν) = Δ_μ X_ν(x) - Δ_ν X_μ(x)`. -/
def linCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  X (x, μ) + X (shiftSite4D x μ, ν) - X (shiftSite4D x ν, μ) - X (x, ν)

/-- Quadratic Baker-Campbell-Hausdorff commutator 2-form around the `(μ, ν)` plaquette at `x`:
    `(1/2) ([X(x,μ), X(x+e_μ,ν)] + [X(x+e_ν,μ), X(x,ν)] - [X(x,μ)+X(x+e_μ,ν), X(x+e_ν,μ)+X(x,ν)])`.
    At spatially constant gluon potential `X(y, ρ) = A_ρ`, this reduces identically to `[A_μ, A_ν]`. -/
def bchCurvComm4D {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℝ) •
    (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)) +
      lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)) -
      lieBrack (X (x, μ) + X (shiftSite4D x μ, ν)) (X (shiftSite4D x ν, μ) + X (x, ν)))

/-- Full non-abelian discrete lattice curvature 2-form at spacing `a`:
    `latCurv4D a X x μ ν = linCurv4D X x μ ν + a • bchCurvComm4D X x μ ν`. -/
def latCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ :=
  linCurv4D X x μ ν + a • bchCurvComm4D X x μ ν

@[simp]
lemma linCurv4D_self {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ : Fin 4) :
    linCurv4D X x μ μ = 0 := by
  unfold linCurv4D
  abel

@[simp]
lemma bchCurvComm4D_self {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ : Fin 4) :
    bchCurvComm4D X x μ μ = 0 := by
  unfold bchCurvComm4D lieBrack
  have h0 :
      (X (x, μ) * X (shiftSite4D x μ, μ) - X (shiftSite4D x μ, μ) * X (x, μ) +
        (X (shiftSite4D x μ, μ) * X (x, μ) - X (x, μ) * X (shiftSite4D x μ, μ)) -
        ((X (x, μ) + X (shiftSite4D x μ, μ)) * (X (shiftSite4D x μ, μ) + X (x, μ)) -
          (X (shiftSite4D x μ, μ) + X (x, μ)) * (X (x, μ) + X (shiftSite4D x μ, μ)))) = 0 := by
    noncomm_ring
  rw [h0, smul_zero]

@[simp]
lemma latCurv4D_self {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ : Fin 4) :
    latCurv4D a X x μ μ = 0 := by
  simp [latCurv4D]

/-- Antisymmetry `linCurv4D X x ν μ = -linCurv4D X x μ ν` under reversing plaquette orientation. -/
theorem linCurv4D_swap {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    linCurv4D X x ν μ = -linCurv4D X x μ ν := by
  unfold linCurv4D
  abel

/-- Antisymmetry `bchCurvComm4D X x ν μ = -bchCurvComm4D X x μ ν` under reversing plaquette orientation. -/
theorem bchCurvComm4D_swap {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    bchCurvComm4D X x ν μ = -bchCurvComm4D X x μ ν := by
  unfold bchCurvComm4D lieBrack
  rw [← smul_neg]
  congr 1
  noncomm_ring

/-- Exact 2-form antisymmetry `latCurv4D a X x ν μ = -latCurv4D a X x μ ν`. -/
theorem latCurv4D_swap {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    latCurv4D a X x ν μ = -latCurv4D a X x μ ν := by
  unfold latCurv4D
  rw [linCurv4D_swap, bchCurvComm4D_swap, smul_neg]
  abel

/-- On a spatially uniform gluon background `X(y, ρ) = A ρ`, the abelian curl `linCurv4D` vanishes
    identically while `latCurv4D` isolates the pure non-abelian self-commutator `a • [A μ, A ν]`. -/
theorem latCurv4D_const_eq_commutator {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (A : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    linCurv4D (fun e : Link4D N ↦ A e.2) x μ ν = 0 ∧
      bchCurvComm4D (fun e : Link4D N ↦ A e.2) x μ ν = lieBrack (A μ) (A ν) ∧
      latCurv4D a (fun e : Link4D N ↦ A e.2) x μ ν = a • lieBrack (A μ) (A ν) := by
  have hlin : linCurv4D (fun e : Link4D N ↦ A e.2) x μ ν = 0 := by
    unfold linCurv4D
    abel
  have hbch : bchCurvComm4D (fun e : Link4D N ↦ A e.2) x μ ν = lieBrack (A μ) (A ν) := by
    unfold bchCurvComm4D lieBrack
    have h2 :
        (A μ * A ν - A ν * A μ + (A μ * A ν - A ν * A μ) -
          ((A μ + A ν) * (A μ + A ν) - (A μ + A ν) * (A μ + A ν))) =
        (2 : ℝ) • (A μ * A ν - A ν * A μ) := by
      rw [sub_self, sub_zero, two_smul]
    rw [h2, smul_smul]
    norm_num
  refine ⟨hlin, hbch, ?_⟩
  unfold latCurv4D
  rw [hlin, hbch, zero_add]

/-- When all link matrices around a plaquette commute pairwise (as in abelian `U(1)` gauge theory),
    `bchCurvComm4D` vanishes identically and `latCurv4D` reduces to the linear curl `linCurv4D`. -/
theorem latCurv4D_of_commute_eq_linCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4)
    (hc12 : Commute (X (x, μ)) (X (shiftSite4D x μ, ν)))
    (hc34 : Commute (X (shiftSite4D x ν, μ)) (X (x, ν)))
    (hc_sum : Commute (X (x, μ) + X (shiftSite4D x μ, ν)) (X (shiftSite4D x ν, μ) + X (x, ν))) :
    bchCurvComm4D X x μ ν = 0 ∧ latCurv4D a X x μ ν = linCurv4D X x μ ν := by
  have hb : bchCurvComm4D X x μ ν = 0 := by
    unfold bchCurvComm4D lieBrack
    rw [hc12.eq, hc34.eq, hc_sum.eq]
    simp
  exact ⟨hb, by simp [latCurv4D, hb]⟩

/-- Rewriting `bchCurvComm4D` in terms of the two corner commutators minus `[linCurv4D, A₃ + A₄]`:
    shows `frobNorm (bchCurvComm4D X x μ ν) ≤ 2 * M₀² + 2 * M₀ * frobNorm (linCurv4D X x μ ν)`. -/
lemma bchCurvComm4D_eq_half_corners_sub_lin {N : Fin 4 → ℕ} {d : ℕ}
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    bchCurvComm4D X x μ ν =
      (1 / 2 : ℝ) •
        (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)) +
          lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)) -
          lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν))) := by
  unfold bchCurvComm4D linCurv4D lieBrack
  congr 1
  noncomm_ring

/-- Every closed matrix subgroup `H ≤ U(d)` keeps `linCurv4D`, `bchCurvComm4D`, and `latCurv4D`
    strictly inside its von Neumann tangent Lie algebra `lieTangent H hClosed`. -/
theorem latCurv4D_mem_lieTangent {N : Fin 4 → ℕ} {d : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (a : ℝ) {X : Link4D N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ e : Link4D N, X e ∈ lieTangent H hClosed)
    (x : Site4D N) (μ ν : Fin 4) :
    linCurv4D X x μ ν ∈ lieTangent H hClosed ∧
      bchCurvComm4D X x μ ν ∈ lieTangent H hClosed ∧
      latCurv4D a X x μ ν ∈ lieTangent H hClosed := by
  let 𝔤 := lieTangent H hClosed
  have h1 : X (x, μ) ∈ 𝔤 := hX (x, μ)
  have h2 : X (shiftSite4D x μ, ν) ∈ 𝔤 := hX (shiftSite4D x μ, ν)
  have h3 : X (shiftSite4D x ν, μ) ∈ 𝔤 := hX (shiftSite4D x ν, μ)
  have h4 : X (x, ν) ∈ 𝔤 := hX (x, ν)
  have hlin : linCurv4D X x μ ν ∈ 𝔤 :=
    𝔤.sub_mem (𝔤.sub_mem (𝔤.add_mem h1 h2) h3) h4
  have hbch : bchCurvComm4D X x μ ν ∈ 𝔤 := by
    refine 𝔤.smul_mem (1 / 2 : ℝ) (𝔤.sub_mem (𝔤.add_mem ?_ ?_) ?_)
    · exact lieTangent_commutator_mem h1 h2
    · exact lieTangent_commutator_mem h3 h4
    · exact lieTangent_commutator_mem (𝔤.add_mem h1 h2) (𝔤.add_mem h3 h4)
  exact ⟨hlin, hbch, 𝔤.add_mem hlin (𝔤.smul_mem a hbch)⟩

lemma skew_linCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (x : Site4D N) (μ ν : Fin 4) :
    (linCurv4D X x μ ν)ᴴ = -linCurv4D X x μ ν := by
  unfold linCurv4D
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    hX (x, μ), hX (shiftSite4D x μ, ν), hX (shiftSite4D x ν, μ), hX (x, ν)]
  abel

lemma skew_bchCurvComm4D {N : Fin 4 → ℕ} {d : ℕ}
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (x : Site4D N) (μ ν : Fin 4) :
    (bchCurvComm4D X x μ ν)ᴴ = -bchCurvComm4D X x μ ν := by
  unfold bchCurvComm4D
  rw [conjTranspose_real_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    skew_lieBrack (hX _) (hX _), skew_lieBrack (hX _) (hX _),
    skew_lieBrack (skew_add (hX _) (hX _)) (skew_add (hX _) (hX _)), ← smul_neg]
  congr 1
  abel

lemma skew_latCurv4D {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (x : Site4D N) (μ ν : Fin 4) :
    (latCurv4D a X x μ ν)ᴴ = -latCurv4D a X x μ ν := by
  unfold latCurv4D
  exact skew_add (skew_linCurv4D hX x μ ν) (skew_real_smul a (skew_bchCurvComm4D hX x μ ν))

end DiscreteCurvatureAlgebra

/-!
## Step 2: Exact Vanishing of `O(a²)` Linear and Odd-Power Traces, Skew-Hermitian Orthogonality,
   and Universal Matrix Exponential Taylor Enclosures

Why does the Wilson plaquette action `Re Tr(U_p)` begin at fourth order `O(a⁴)` with the positive
quadratic curvature density `(1/2) ‖F_{μν}‖_F²` rather than at `O(a²)` or `O(a³)`?
1. For any compact connected simple Lie group `L`, `[𝔤, 𝔤] = 𝔤` forces every Lie-algebra element
   `Y ∈ lieTangent (carrierRange L)` to have **exact zero complex trace** (`Tr(Y) = 0`), killing the
   `O(a²)` linear term `Tr(a • latCurv4D)` identically.
2. For every skew-Hermitian matrix `Ω` (`Ωᴴ = -Ω`), every odd power `Ω^{2k+1}` is again skew-Hermitian,
   so `Re Tr(Ω^{2k+1}) = 0` for all `k ∈ ℕ` (`O(a²)`, `O(a⁶)` cubic trace, etc. all vanish in `Re Tr`).
3. Decomposing any matrix perturbation into skew-Hermitian (`Sᴴ = -S`) and Hermitian (`Hᴴ = +H`)
   pieces obeys exact Frobenius Pythagoras `‖S + H‖_F² = ‖S‖_F² + ‖H‖_F²` (`⟨S, H⟩_F = 0`), which
   eliminates cross-terms between odd and even orders of `exp` without any `√d` dimension loss.
-/

section TraceVanishingAndExpEnclosures

lemma herm_even_pow {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℂ} (hΩ : Ωᴴ = -Ω) (k : ℕ) :
    (Ω ^ (2 * k))ᴴ = Ω ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h2 : (Ω ^ 2)ᴴ = Ω ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, hΩ, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Matrix.conjTranspose_mul, h2, ih,
      ← pow_add, show 2 + 2 * m = 2 * m + 2 by omega, ← pow_add]

lemma skew_odd_pow {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℂ} (hΩ : Ωᴴ = -Ω) (k : ℕ) :
    (Ω ^ (2 * k + 1))ᴴ = -Ω ^ (2 * k + 1) := by
  calc (Ω ^ (2 * k + 1))ᴴ
      = (Ω ^ (2 * k) * Ω)ᴴ := by rw [pow_succ]
    _ = Ωᴴ * (Ω ^ (2 * k))ᴴ := Matrix.conjTranspose_mul _ _
    _ = (-Ω) * Ω ^ (2 * k) := by rw [hΩ, herm_even_pow hΩ k]
    _ = -(Ω * Ω ^ (2 * k)) := Matrix.neg_mul _ _
    _ = -Ω ^ (2 * k + 1) := by rw [← pow_succ']

/-- Exact vanishing of the `O(a²)` linear complex trace `Matrix.trace (a • latCurv4D a X x μ ν) = 0`
    on every compact connected simple Lie group `L`, together with vanishing of `Re Tr` on all odd
    powers `(latCurv4D a X x μ ν)^{2k+1}`. -/
theorem latCurv4D_trace_and_odd_re_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {N : Fin 4 → ℕ} (a : ℝ)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e : Link4D N, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (x : Site4D N) (μ ν : Fin 4) (k : ℕ) :
    Matrix.trace (linCurv4D X x μ ν) = 0 ∧
      Matrix.trace (latCurv4D a X x μ ν) = 0 ∧
      Matrix.trace (a • latCurv4D a X x μ ν) = 0 ∧
      (Matrix.trace ((latCurv4D a X x μ ν) ^ (2 * k + 1))).re = 0 := by
  obtain ⟨hlin_mem, _, hlat_mem⟩ := latCurv4D_mem_lieTangent a hX x μ ν
  have htr_lin : Matrix.trace (linCurv4D X x μ ν) = 0 :=
    lieTangent_trace_eq_zero_general L hlin_mem
  have htr_lat : Matrix.trace (latCurv4D a X x μ ν) = 0 :=
    lieTangent_trace_eq_zero_general L hlat_mem
  have htr_smul : Matrix.trace (a • latCurv4D a X x μ ν) = 0 := by
    rw [Matrix.trace_smul, htr_lat, smul_zero]
  have hskew : (latCurv4D a X x μ ν)ᴴ = -latCurv4D a X x μ ν :=
    skew_latCurv4D a (fun e ↦ (hX e).1) x μ ν
  exact ⟨htr_lin, htr_lat, htr_smul, re_trace_eq_zero_of_skew (skew_odd_pow hskew k)⟩

/-- Exact Frobenius orthogonality `⟨S, H⟩_F = 0` between any skew-Hermitian matrix `S` (`Sᴴ = -S`)
    and any Hermitian matrix `H` (`Hᴴ = H`). -/
theorem frobInner_skew_herm_eq_zero {d : ℕ} {S H : Matrix (Fin d) (Fin d) ℂ}
    (hS : Sᴴ = -S) (hH : Hᴴ = H) :
    frobInner S H = 0 := by
  have h1 : frobInner S H = -(Matrix.trace (S * H)).re := by
    unfold frobInner
    rw [hS, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have h2 : frobInner S H = (Matrix.trace (S * H)).re := by
    rw [frobInner_symm]
    unfold frobInner
    rw [hH, Matrix.trace_mul_comm]
  linarith

/-- Pythagorean Frobenius norm decomposition `‖S + H‖_F² = ‖S‖_F² + ‖H‖_F²` for skew-Hermitian `S`
    and Hermitian `H`. -/
theorem frobNorm_add_skew_herm_sq {d : ℕ} {S H : Matrix (Fin d) (Fin d) ℂ}
    (hS : Sᴴ = -S) (hH : Hᴴ = H) :
    frobNorm (S + H) ^ 2 = frobNorm S ^ 2 + frobNorm H ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_symm H S, frobInner_skew_herm_eq_zero hS hH,
    frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq]
  ring

/-- Cauchy-Schwarz inequality `|⟨A, B⟩_F| ≤ ‖A‖_F ‖B‖_F` for the real Frobenius inner product. -/
lemma abs_frobInner_le_frobNorm_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hB : frobNorm B = 0
  · rw [frobNorm_eq_zero.mp hB, frobInner_zero_right, frobNorm_zero, abs_zero, mul_zero]
  · have hB_pos : 0 < frobNorm B := lt_of_le_of_ne (frobNorm_nonneg B) (Ne.symm hB)
    have hB2_pos : 0 < frobNorm B ^ 2 := sq_pos_of_pos hB_pos
    set c : ℝ := frobInner A B / frobNorm B ^ 2
    have hnn : 0 ≤ frobInner (A - c • B) (A - c • B) := by
      rw [frobInner_self_eq_frobNorm_sq]
      exact sq_nonneg _
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_right, frobInner_smul_left, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hnn
    have hsq : frobInner A B ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hnn hB2_pos.le
      dsimp [c] at hm
      field_simp [hB_pos.ne'] at hm
      nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))

/-- Truncated degree-`< m` matrix exponential Taylor polynomial `∑_{j < m} (j!)⁻¹ • A^j`. -/
def expTaylorPoly {d : ℕ} (m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ j ∈ Finset.range m, ((j ! : ℝ)⁻¹) • A ^ j

lemma expTaylorPoly_two {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    expTaylorPoly 2 A = 1 + A := by
  unfold expTaylorPoly
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.factorial]

lemma expTaylorPoly_three {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    expTaylorPoly 3 A = 1 + A + (1 / 2 : ℝ) • A ^ 2 := by
  unfold expTaylorPoly
  rw [Finset.sum_range_succ]
  change expTaylorPoly 2 A + ((2 ! : ℝ)⁻¹) • A ^ 2 = _
  rw [expTaylorPoly_two]
  have hf2 : ((2 ! : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
  rw [hf2]

lemma expTaylorPoly_four {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    expTaylorPoly 4 A = 1 + A + (1 / 2 : ℝ) • A ^ 2 + (1 / 6 : ℝ) • A ^ 3 := by
  unfold expTaylorPoly
  rw [Finset.sum_range_succ]
  change expTaylorPoly 3 A + ((3 ! : ℝ)⁻¹) • A ^ 3 = _
  rw [expTaylorPoly_three]
  have hf3 : ((3 ! : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
  rw [hf3]

/-- Universal dimension-independent Taylor remainder bound for `NormedSpace.exp A` (`m ≥ 1`):
    `‖exp(A) - ∑_{j < m} (j!)⁻¹ A^j‖_F ≤ (m!)⁻¹ ‖A‖_F^m exp(‖A‖_F)`. -/
theorem exp_sub_taylorPoly_frobNorm_le {d : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp A - expTaylorPoly m A) ≤
      ((m ! : ℝ)⁻¹) * frobNorm A ^ m * Real.exp (frobNorm A) := by
  have hfun_eq :
      (fun n : ℕ ↦ ((n ! : ℚ)⁻¹) • A ^ n) = (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • A ^ n) :=
    funext fun n ↦ rat_inv_factorial_smul_eq_real n (A ^ n)
  have hexp_real : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    rw [← hfun_eq]
    exact matrix_exp_hasSum A
  have hshift := (hasSum_nat_add_iff' m).mpr hexp_real
  let b : ℕ → ℝ := fun k ↦ (((m ! : ℝ)⁻¹) * frobNorm A ^ m) * ((k ! : ℝ)⁻¹ * frobNorm A ^ k)
  have hb_has : HasSum b ((((m ! : ℝ)⁻¹) * frobNorm A ^ m) * Real.exp (frobNorm A)) :=
    (real_exp_hasSum (frobNorm A)).mul_left (((m ! : ℝ)⁻¹) * frobNorm A ^ m)
  have hterm : ∀ k : ℕ, frobNorm ((((k + m)! : ℝ)⁻¹) • A ^ (k + m)) ≤ b k := by
    intro k
    rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hkm_pos : 1 ≤ k + m := le_trans hm (Nat.le_add_left m k)
    have hpow : frobNorm (A ^ (k + m)) ≤ frobNorm A ^ m * frobNorm A ^ k := by
      calc frobNorm (A ^ (k + m))
          ≤ frobNorm A ^ (k + m) := frobNorm_pow_le_of_pos hkm_pos A
        _ = frobNorm A ^ m * frobNorm A ^ k := by rw [pow_add, mul_comm]
    have hfac_le : (((k + m)! : ℝ)⁻¹) ≤ ((m ! : ℝ)⁻¹) * ((k ! : ℝ)⁻¹) := by
      have hch : 1 ≤ (k + m).choose m := Nat.choose_pos (Nat.le_add_left m k)
      have hid : (k + m).choose m * m ! * k ! = (k + m)! := by
        simpa [Nat.add_sub_cancel_right] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
      have hmul_le : m ! * k ! ≤ (k + m)! := by
        calc m ! * k ! = 1 * (m ! * k !) := (one_mul _).symm
          _ ≤ (k + m).choose m * (m ! * k !) := Nat.mul_le_mul_right _ hch
          _ = (k + m)! := by rw [← mul_assoc, hid]
      have hpos_mk : (0 : ℝ) < ((m ! * k ! : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos k))
      have hinv := inv_anti₀ hpos_mk (Nat.cast_le.mpr hmul_le)
      rwa [Nat.cast_mul, mul_inv] at hinv
    calc (((k + m)! : ℝ)⁻¹) * frobNorm (A ^ (k + m))
        ≤ (((m ! : ℝ)⁻¹) * ((k ! : ℝ)⁻¹)) * (frobNorm A ^ m * frobNorm A ^ k) :=
          mul_le_mul hfac_le hpow (frobNorm_nonneg _) (by positivity)
      _ = b k := by dsimp [b]; ring
  have htsum := (hasSum_matrix_and_frobNorm_le hb_has.summable hterm).2
  rw [hshift.tsum_eq, hb_has.tsum_eq] at htsum
  unfold expTaylorPoly
  linarith

/-- Quartic remainder bound for `d - Re Tr(exp Ω)` on any skew-Hermitian matrix `Ω` (`Ωᴴ = -Ω`):
    because `Re Tr(Ω) = Re Tr(Ω³) = 0`, the quadratic curvature term `(1/2) ‖Ω‖_F²` is exact up to
    fourth order `(7/24) ‖Ω‖_F⁴ exp(2 ‖Ω‖_F)` (hence `O(a⁸)` whenever `Ω = O(a²)`). -/
theorem unitary_exp_deviation_quartic_bound {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℂ}
    (hΩ : Ωᴴ = -Ω) :
    |(d : ℝ) - (Matrix.trace (NormedSpace.exp Ω)).re - (1 / 2 : ℝ) * frobNorm Ω ^ 2| ≤
      (7 / 24 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) := by
  have hud : (d : ℝ) - (Matrix.trace (NormedSpace.exp Ω)).re =
      (1 / 2 : ℝ) * frobNorm (NormedSpace.exp Ω - 1) ^ 2 := by
    have h1 := unitaryDefect_eq_half_frobNorm_sub_sq (expUnitary Ω hΩ)
    rw [frobNorm_sub_rev] at h1
    exact h1
  rw [hud]
  set R₂ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp Ω - expTaylorPoly 2 Ω
  set R₃ : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp Ω - expTaylorPoly 3 Ω
  have hR₂_le : frobNorm R₂ ≤ (1 / 2 : ℝ) * frobNorm Ω ^ 2 * Real.exp (frobNorm Ω) := by
    simpa using exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) Ω
  have hR₃_le : frobNorm R₃ ≤ (1 / 6 : ℝ) * frobNorm Ω ^ 3 * Real.exp (frobNorm Ω) := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) Ω
    have hf3 : ((3 ! : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rwa [hf3] at h
  have hexp1 : NormedSpace.exp Ω - 1 = Ω + R₂ := by
    dsimp [R₂]
    rw [expTaylorPoly_two]
    abel
  have hR₂_eq : R₂ = (1 / 2 : ℝ) • Ω ^ 2 + R₃ := by
    dsimp [R₂, R₃]
    rw [expTaylorPoly_two, expTaylorPoly_three]
    abel
  have horth : frobInner Ω ((1 / 2 : ℝ) • Ω ^ 2) = 0 := by
    have hherm : (((1 / 2 : ℝ) • Ω ^ 2)ᴴ) = (1 / 2 : ℝ) • Ω ^ 2 := by
      rw [conjTranspose_real_smul]
      have h2 := herm_even_pow hΩ 1
      simpa using congrArg ((1 / 2 : ℝ) • ·) h2
    exact frobInner_skew_herm_eq_zero hΩ hherm
  have hsq_diff :
      (1 / 2 : ℝ) * frobNorm (NormedSpace.exp Ω - 1) ^ 2 - (1 / 2 : ℝ) * frobNorm Ω ^ 2 =
        frobInner Ω R₃ + (1 / 2 : ℝ) * frobNorm R₂ ^ 2 := by
    rw [hexp1, ← frobInner_self_eq_frobNorm_sq (Ω + R₂), frobInner_add_left,
      frobInner_add_right, frobInner_add_right, frobInner_symm R₂ Ω,
      frobInner_self_eq_frobNorm_sq Ω, frobInner_self_eq_frobNorm_sq R₂]
    have hinner : frobInner Ω R₂ = frobInner Ω R₃ := by
      rw [hR₂_eq, frobInner_add_right, horth, zero_add]
    rw [hinner]
    ring
  rw [hsq_diff]
  have hexp_ge1 : 1 ≤ Real.exp (frobNorm Ω) :=
    Real.one_le_exp (frobNorm_nonneg Ω)
  have hexp_le_2 : Real.exp (frobNorm Ω) ≤ Real.exp (2 * frobNorm Ω) :=
    Real.exp_le_exp.mpr (by linarith [frobNorm_nonneg Ω])
  have hexp_sq : Real.exp (frobNorm Ω) ^ 2 = Real.exp (2 * frobNorm Ω) := by
    rw [sq, ← Real.exp_add, two_mul]
  have hterm1 : |frobInner Ω R₃| ≤ (1 / 6 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) := by
    calc |frobInner Ω R₃|
        ≤ frobNorm Ω * frobNorm R₃ := abs_frobInner_le_frobNorm_mul Ω R₃
      _ ≤ frobNorm Ω * ((1 / 6 : ℝ) * frobNorm Ω ^ 3 * Real.exp (frobNorm Ω)) :=
          mul_le_mul_of_nonneg_left hR₃_le (frobNorm_nonneg Ω)
      _ = (1 / 6 : ℝ) * frobNorm Ω ^ 4 * Real.exp (frobNorm Ω) := by ring
      _ ≤ (1 / 6 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) :=
          mul_le_mul_of_nonneg_left hexp_le_2 (by positivity)
  have hterm2 : (1 / 2 : ℝ) * frobNorm R₂ ^ 2 ≤
      (1 / 8 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) := by
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg R₂) hR₂_le 2
    calc (1 / 2 : ℝ) * frobNorm R₂ ^ 2
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * frobNorm Ω ^ 2 * Real.exp (frobNorm Ω)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (1 / 8 : ℝ) * frobNorm Ω ^ 4 * Real.exp (frobNorm Ω) ^ 2 := by ring
      _ = (1 / 8 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) := by rw [hexp_sq]
  have habs := abs_add_le (frobInner Ω R₃) ((1 / 2 : ℝ) * frobNorm R₂ ^ 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * frobNorm R₂ ^ 2)] at habs
  linarith

end TraceVanishingAndExpEnclosures

/-!
## Step 3: Quantitative Plaquette BCH Holonomy & Hypercube Cell Action Density Bounds
   (`O(a⁴)` Curvature Density with `O(a⁵)`, `O(a⁶)`, and `O(a⁸)` Remainders)

Given link tangent generators `X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ` in
`lieTangent (carrierRange L)`, exponentiating `U(e) = exp(a • X(e))` defines a genuine configuration
`expLinkCarrierRange L a X hX : Link4D N → carrierRange L`.

Using right-multiplication unitary invariance `‖U₁ U₂ U₃⁻¹ U₄⁻¹ - 1‖_F = ‖U₁ U₂ - U₄ U₃‖_F`:
1. **General spatially varying fields (`plaquetteHolonomy4D_bch_curv_bound`):** When `‖X(e)‖_F ≤ M₀`,
   `‖linCurv4D X x μ ν‖_F ≤ |a| * M₁`, and `|a| * M₀ ≤ 1`, the plaquette action deficit satisfies
     `|(d - s(U_p)) - (a² / 2) ‖latCurv4D a X x μ ν‖_F²| ≤ C(M₀, M₁) |a|⁵`,
   and `1 - plaqCubeCellField` concentrates onto the `O(4)`-scalar sum `(a² / (24 d)) ∑_f ‖latCurv4D‖_F²`.
2. **Constant non-abelian gluon backgrounds (`plaquetteHolonomy4D_const_bch_o6_bound`):** On spatially
   uniform non-commuting potentials `X(y, ρ) = A_ρ`, `s(U_p(-a)) = s(U_p(a))` holds to all orders in `a`
   (killing every odd power `a^{2k+1}` identically!), the cubic difference `(a³/2)([A_μ², A_ν] + [A_μ, A_ν²])`
   is purely Hermitian (orthogonal to skew-Hermitian `a² [A_μ, A_ν]`), and BOTH `plaquetteHolonomy4D`
   and `plaqCubeCellField` approximate `(a⁴ / 2) ‖[A_μ, A_ν]‖_F²` and `(a⁴ / (12 d)) ∑_{μ<ν} ‖[A_μ, A_ν]‖_F²`
   to **sixth order `O(a⁶)`**!
3. **Commuting / flat-bracket plaquettes (`plaquetteHolonomy4D_commuting_o8_bound`):** When the four
   links of a plaquette commute (`bchCurvComm4D = 0`), `U_p = exp(a • linCurv4D)` holds without error,
   delivering an **eighth-order `O(a⁸)`** remainder `(7/24) M₁⁴ a⁸ exp(2 a² M₁)`!
-/

section PlaquetteBCHBounds

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := exp_le_two_of_le_half le_rfl
  calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

private lemma exp_le_four_of_le_one {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 4 :=
  (Real.exp_le_exp.mpr hx).trans exp_one_le_four

/-- Link configuration in `U(d)` generated by exponentiating `a • X(e)` on each bond `e`. -/
def expLinkUnitary {N : Fin 4 → ℕ} {d : ℕ} (a : ℝ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e) :
    Link4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun e ↦ expUnitary (a • X e) (skew_real_smul a (hX e))

/-- Link configuration in `carrierRange L` generated by exponentiating `a • X(e)` for Lie-algebra
    coordinates `X(e) ∈ lieTangent (carrierRange L)`. -/
def expLinkCarrierRange
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    (X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    Link4D N → carrierRange L :=
  fun e ↦ ⟨expUnitary (a • X e) (skew_real_smul a (hX e).1), (hX e).2 a⟩

@[simp]
lemma expLinkCarrierRange_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    expLinkCarrierRange L 0 X hX = 1 := by
  funext e
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • X e) = 1
  rw [zero_smul, NormedSpace.exp_zero]

/-- Exact unitary plaquette isometry: for ANY unitary link configuration `U` on `carrierRange L`,
    `d - matrixPlaq L (U_p) = (1/2) ‖U(x,μ) U(x+e_μ,ν) - U(x,ν) U(x+e_ν,μ)‖_F²`, eliminating
    matrix inversions before expanding! -/
theorem plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (U : Link4D N → carrierRange L) (x : Site4D N)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U (x, pq)) =
      (1 / 2 : ℝ) *
        frobNorm
          (((U (x, pq.1.1)).1.1 * (U (shiftSite4D x pq.1.1, pq.1.2)).1.1) -
            ((U (x, pq.1.2)).1.1 * (U (shiftSite4D x pq.1.2, pq.1.1)).1.1)) ^ 2 := by
  set u1 : Matrix.unitaryGroup (Fin L.repDim) ℂ := (U (x, pq.1.1)).1
  set u2 : Matrix.unitaryGroup (Fin L.repDim) ℂ := (U (shiftSite4D x pq.1.1, pq.1.2)).1
  set u3 : Matrix.unitaryGroup (Fin L.repDim) ℂ := (U (shiftSite4D x pq.1.2, pq.1.1)).1
  set u4 : Matrix.unitaryGroup (Fin L.repDim) ℂ := (U (x, pq.1.2)).1
  have hud : (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U (x, pq)) =
      unitaryDefect (u1 * u2 * u3⁻¹ * u4⁻¹) := rfl
  rw [hud, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev]
  have hnorm_eq :
      frobNorm (((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) =
        frobNorm (u1.1 * u2.1 - u4.1 * u3.1) := by
    have hunit : frobNorm (((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) =
        frobNorm ((((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) * ((u4 * u3 : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
            Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) :=
      (frobNorm_unitary_mul_right _ (u4 * u3)).symm
    rw [hunit]
    have hmul : (u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3) = u1 * u2 := by group
    have hval := congrArg (Subtype.val : Matrix.unitaryGroup (Fin L.repDim) ℂ →
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ) hmul
    have hmat : ((((u1 * u2 * u3⁻¹ * u4⁻¹ : Matrix.unitaryGroup (Fin L.repDim) ℂ) :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) *
      ((u4 * u3 : Matrix.unitaryGroup (Fin L.repDim) ℂ) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) =
      u1.1 * u2.1 - u4.1 * u3.1 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      change ((u1 * u2 * u3⁻¹ * u4⁻¹) * (u4 * u3)).1 - (u4 * u3).1 = u1.1 * u2.1 - u4.1 * u3.1
      rw [hval]
      rfl
    rw [hmat]
  rw [hnorm_eq]

/-- Second-order polynomial approximation `1 + a(A + B) + (a²/2)(A² + 2AB + B²)` to `exp(aA) exp(aB)`. -/
def twoExpQuad {d : ℕ} (a : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  1 + a • (A + B) + (a ^ 2 / 2 : ℝ) • (A ^ 2 + (2 : ℝ) • (A * B) + B ^ 2)

/-- Third-order polynomial approximation to `exp(aA) exp(aB)`. -/
def twoExpCubic {d : ℕ} (a : ℝ) (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  twoExpQuad a A B +
    (a ^ 3 / 6 : ℝ) • (A ^ 3 + (3 : ℝ) • (A ^ 2 * B) + (3 : ℝ) • (A * B ^ 2) + B ^ 3)

private lemma twoExpQuad_sub_eq_curv {N : Fin 4 → ℕ} {d : ℕ}
    (a : ℝ) (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) (μ ν : Fin 4) :
    twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν)) -
        twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ)) =
      a • latCurv4D a X x μ ν +
        (a ^ 2 / 2 : ℝ) •
          (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))) := by
  set A₁ := X (x, μ)
  set A₂ := X (shiftSite4D x μ, ν)
  set A₃ := X (shiftSite4D x ν, μ)
  set A₄ := X (x, ν)
  have hring :
      (A₁ ^ 2 + A₁ * A₂ + A₁ * A₂ + A₂ ^ 2) - (A₄ ^ 2 + A₄ * A₃ + A₄ * A₃ + A₃ ^ 2) =
        (lieBrack A₁ A₂ + lieBrack A₃ A₄ - lieBrack (A₁ + A₂) (A₃ + A₄)) +
          (A₁ + A₂ - A₃ - A₄) * (A₁ + A₂ + A₃ + A₄) := by
    unfold lieBrack
    noncomm_ring
  have h2A : ∀ P Q : Matrix (Fin d) (Fin d) ℂ, (2 : ℝ) • (P * Q) = P * Q + P * Q :=
    fun P Q ↦ two_smul ℝ (P * Q)
  unfold twoExpQuad latCurv4D bchCurvComm4D linCurv4D
  rw [h2A A₁ A₂, h2A A₄ A₃]
  have hsub :
      (1 + a • (A₁ + A₂) + (a ^ 2 / 2 : ℝ) • (A₁ ^ 2 + (A₁ * A₂ + A₁ * A₂) + A₂ ^ 2)) -
        (1 + a • (A₄ + A₃) + (a ^ 2 / 2 : ℝ) • (A₄ ^ 2 + (A₄ * A₃ + A₄ * A₃) + A₃ ^ 2)) =
      a • (A₁ + A₂ - A₃ - A₄) +
        (a ^ 2 / 2 : ℝ) •
          ((A₁ ^ 2 + A₁ * A₂ + A₁ * A₂ + A₂ ^ 2) - (A₄ ^ 2 + A₄ * A₃ + A₄ * A₃ + A₃ ^ 2)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  rw [hsub, hring]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  dsimp only [A₁, A₂, A₃, A₄]
  push_cast
  ring

private lemma exp_mul_exp_sub_twoExpQuad_le {d : ℕ} (a : ℝ)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hAn : frobNorm A ≤ M₀) (hBn : frobNorm B ≤ M₀) (haM : |a| * M₀ ≤ 1) :
    frobNorm (NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpQuad a A B) ≤
      4 * M₀ ^ 3 * |a| ^ 3 := by
  set t : ℝ := |a| * M₀
  have ht_nn : 0 ≤ t := by positivity
  have haA : frobNorm (a • A) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hAn (abs_nonneg a)
  have haB : frobNorm (a • B) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hBn (abs_nonneg a)
  set RA := NormedSpace.exp (a • A) - expTaylorPoly 3 (a • A)
  set RB := NormedSpace.exp (a • B) - expTaylorPoly 3 (a • B)
  have hRA : frobNorm RA ≤ (2 / 3 : ℝ) * t ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) (a • A)
    have hf3 : ((3 ! : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm (a • A)) ≤ 4 := exp_le_four_of_le_one (haA.trans haM)
    have hp3 : frobNorm (a • A) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) haA 3
    calc frobNorm RA
        ≤ (1 / 6 : ℝ) * frobNorm (a • A) ^ 3 * Real.exp (frobNorm (a • A)) := h
      _ ≤ (1 / 6 : ℝ) * t ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4 (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * t ^ 3 := by ring
  have hRB : frobNorm RB ≤ (2 / 3 : ℝ) * t ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) (a • B)
    have hf3 : ((3 ! : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hexp4 : Real.exp (frobNorm (a • B)) ≤ 4 := exp_le_four_of_le_one (haB.trans haM)
    have hp3 : frobNorm (a • B) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) haB 3
    calc frobNorm RB
        ≤ (1 / 6 : ℝ) * frobNorm (a • B) ^ 3 * Real.exp (frobNorm (a • B)) := h
      _ ≤ (1 / 6 : ℝ) * t ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) hexp4 (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * t ^ 3 := by ring
  set PA := expTaylorPoly 3 (a • A)
  set PB := expTaylorPoly 3 (a • B)
  have hEA : NormedSpace.exp (a • A) = PA + RA := by dsimp [RA, PA]; abel
  have hEB : NormedSpace.exp (a • B) = PB + RB := by dsimp [RB, PB]; abel
  have hPA_eq : PA = 1 + a • A + (a ^ 2 / 2 : ℝ) • A ^ 2 := by
    dsimp [PA]
    rw [expTaylorPoly_three, smul_pow, smul_smul]
    have hc : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    rw [hc]
  have hPB_eq : PB = 1 + a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 := by
    dsimp [PB]
    rw [expTaylorPoly_three, smul_pow, smul_smul]
    have hc : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    rw [hc]
  have hPB_sub_1 : frobNorm (PB - 1) ≤ (3 / 2 : ℝ) * t := by
    have heq : PB - 1 = a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 := by rw [hPB_eq]; abel
    rw [heq]
    have h1 := frobNorm_add_le (a • B) ((a ^ 2 / 2 : ℝ) • B ^ 2)
    have h2 : frobNorm ((a ^ 2 / 2 : ℝ) • B ^ 2) ≤ (1 / 2 : ℝ) * t ^ 2 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      have hb2 : frobNorm (B ^ 2) ≤ M₀ ^ 2 :=
        (frobNorm_pow_le_of_pos (by decide) B).trans (pow_le_pow_left₀ (frobNorm_nonneg B) hBn 2)
      calc (a ^ 2 / 2 : ℝ) * frobNorm (B ^ 2)
          ≤ (a ^ 2 / 2 : ℝ) * M₀ ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = (1 / 2 : ℝ) * t ^ 2 := by dsimp [t]; rw [mul_pow, sq_abs]; ring
    have ht2_le_t : t ^ 2 ≤ t := by nlinarith
    linarith
  have hpoly : PA * PB - twoExpQuad a A B =
      (a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2) + (a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2) := by
    rw [hPA_eq, hPB_eq]
    unfold twoExpQuad
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, two_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hpoly_le : frobNorm (PA * PB - twoExpQuad a A B) ≤ (5 / 4 : ℝ) * t ^ 3 := by
    rw [hpoly]
    have h1 := frobNorm_add_le ((a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2))
      ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2))
    have hA2 : frobNorm (A ^ 2) ≤ M₀ ^ 2 :=
      (frobNorm_pow_le_of_pos (by decide) A).trans (pow_le_pow_left₀ (frobNorm_nonneg A) hAn 2)
    have hB2 : frobNorm (B ^ 2) ≤ M₀ ^ 2 :=
      (frobNorm_pow_le_of_pos (by decide) B).trans (pow_le_pow_left₀ (frobNorm_nonneg B) hBn 2)
    have hA2B : frobNorm (A ^ 2 * B) ≤ M₀ ^ 3 := by
      calc frobNorm (A ^ 2 * B) ≤ frobNorm (A ^ 2) * frobNorm B := frobNorm_mul_le _ _
        _ ≤ M₀ ^ 2 * M₀ := mul_le_mul hA2 hBn (frobNorm_nonneg _) (by positivity)
        _ = M₀ ^ 3 := by ring
    have hAB2 : frobNorm (A * B ^ 2) ≤ M₀ ^ 3 := by
      calc frobNorm (A * B ^ 2) ≤ frobNorm A * frobNorm (B ^ 2) := frobNorm_mul_le _ _
        _ ≤ M₀ * M₀ ^ 2 := mul_le_mul hAn hB2 (frobNorm_nonneg _) hM₀
        _ = M₀ ^ 3 := by ring
    have hA2B2 : frobNorm (A ^ 2 * B ^ 2) ≤ M₀ ^ 4 := by
      calc frobNorm (A ^ 2 * B ^ 2) ≤ frobNorm (A ^ 2) * frobNorm (B ^ 2) := frobNorm_mul_le _ _
        _ ≤ M₀ ^ 2 * M₀ ^ 2 := mul_le_mul hA2 hB2 (frobNorm_nonneg _) (by positivity)
        _ = M₀ ^ 4 := by ring
    have hc3 : frobNorm ((a ^ 3 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2)) ≤ t ^ 3 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsum := frobNorm_add_le (A ^ 2 * B) (A * B ^ 2)
      calc (|a| ^ 3 / 2) * frobNorm (A ^ 2 * B + A * B ^ 2)
          ≤ (|a| ^ 3 / 2) * (2 * M₀ ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = t ^ 3 := by dsimp [t]; rw [mul_pow]; ring
    have hc4 : frobNorm ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2)) ≤ (1 / 4 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc (|a| ^ 4 / 4) * frobNorm (A ^ 2 * B ^ 2)
          ≤ (|a| ^ 4 / 4) * M₀ ^ 4 := mul_le_mul_of_nonneg_left hA2B2 (by positivity)
        _ = (1 / 4 : ℝ) * t ^ 4 := by dsimp [t]; rw [mul_pow]; ring
    have ht4_le : t ^ 4 ≤ t ^ 3 := by
      calc t ^ 4 = t ^ 3 * t := by ring
        _ ≤ t ^ 3 * 1 := mul_le_mul_of_nonneg_left haM (by positivity)
        _ = t ^ 3 := mul_one _
    linarith
  have hsplit : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpQuad a A B =
      (PA * PB - twoExpQuad a A B) + NormedSpace.exp (a • A) * RB +
        (RA + RA * (PB - 1)) := by
    have h1 : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) =
        NormedSpace.exp (a • A) * PB + NormedSpace.exp (a • A) * RB := by
      rw [hEB, Matrix.mul_add]
    have h2 : NormedSpace.exp (a • A) * PB = PA * PB + RA * PB := by
      rw [hEA, Matrix.add_mul]
    have h3 : RA + RA * (PB - 1) = RA * PB := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [h1, h2, h3]
    abel
  rw [hsplit]
  have huRB : frobNorm (NormedSpace.exp (a • A) * RB) = frobNorm RB :=
    frobNorm_unitary_mul_left (expUnitary (a • A) (skew_real_smul a hA)) RB
  have hRAPB : frobNorm (RA + RA * (PB - 1)) ≤ (5 / 3 : ℝ) * t ^ 3 := by
    have h1 := frobNorm_add_le RA (RA * (PB - 1))
    have h2 := frobNorm_mul_le RA (PB - 1)
    have hpb1 : 1 + frobNorm (PB - 1) ≤ 5 / 2 := by linarith [hPB_sub_1, haM]
    calc frobNorm (RA + RA * (PB - 1))
        ≤ frobNorm RA * (1 + frobNorm (PB - 1)) := by linarith
      _ ≤ ((2 / 3 : ℝ) * t ^ 3) * (5 / 2 : ℝ) :=
          mul_le_mul hRA hpb1 (by linarith [frobNorm_nonneg (PB - 1)]) (by positivity)
      _ = (5 / 3 : ℝ) * t ^ 3 := by ring
  have hs1 := frobNorm_add_le
    ((PA * PB - twoExpQuad a A B) + NormedSpace.exp (a • A) * RB) (RA + RA * (PB - 1))
  have hs2 := frobNorm_add_le (PA * PB - twoExpQuad a A B) (NormedSpace.exp (a • A) * RB)
  rw [huRB] at hs2
  have ht3_eq : M₀ ^ 3 * |a| ^ 3 = t ^ 3 := by dsimp [t]; ring
  have ht3_nn : 0 ≤ t ^ 3 := by positivity
  rw [show 4 * M₀ ^ 3 * |a| ^ 3 = 4 * (M₀ ^ 3 * |a| ^ 3) by ring, ht3_eq]
  linarith

/-- **Quantitative Non-Abelian Plaquette BCH Expansion (`plaquetteHolonomy4D_bch_curv_bound`):**
    For any compact connected simple Lie group `L`, lattice spacing `a`, and Lie-algebra link
    coordinates `X(e) ∈ lieTangent (carrierRange L)` with `‖X(e)‖_F ≤ M₀`, discrete curl bound
    `‖linCurv4D X x μ ν‖_F ≤ |a| * M₁`, and `|a| * M₀ ≤ 1`, the plaquette action deficit around
    `(x, μ < ν)` equals `(a² / 2) ‖latCurv4D a X x μ ν‖_F²` up to `O(|a|⁵)`:
      `|(d - matrixPlaq L U_p) - (a² / 2) ‖latCurv4D a X x μ ν‖_F²| ≤ 100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5`. -/
theorem plaquetteHolonomy4D_bch_curv_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (hlin_bdd : frobNorm (linCurv4D X x pq.1.1 pq.1.2) ≤ |a| * M₁)
    (haM : |a| * M₀ ≤ 1) :
    |(L.repDim : ℝ) -
        matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (x, pq)) -
        (a ^ 2 / 2 : ℝ) * frobNorm (latCurv4D a X x pq.1.1 pq.1.2) ^ 2| ≤
      100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5 := by
  set μ := pq.1.1
  set ν := pq.1.2
  rw [plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq]
  change |(1 / 2 : ℝ) *
      frobNorm
        ((NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν))) -
          (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)))) ^ 2 -
      (a ^ 2 / 2 : ℝ) * frobNorm (latCurv4D a X x μ ν) ^ 2| ≤ _
  set F := latCurv4D a X x μ ν
  set D_actual :=
    (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν))) -
      (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)))
  set E := D_actual - a • F
  have h12 := exp_mul_exp_sub_twoExpQuad_le a (hX (x, μ)).1 hM₀
    (hX_bdd (x, μ)) (hX_bdd (shiftSite4D x μ, ν)) haM
  have h43 := exp_mul_exp_sub_twoExpQuad_le a (hX (x, ν)).1 hM₀
    (hX_bdd (x, ν)) (hX_bdd (shiftSite4D x ν, μ)) haM
  have hE_eq : E =
      (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
          twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν))) -
        (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
          twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ))) +
        (a ^ 2 / 2 : ℝ) •
          (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))) := by
    have hq := twoExpQuad_sub_eq_curv a X x μ ν
    have hF_eq : a • latCurv4D a X x μ ν =
        (twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν)) -
          twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ))) -
          (a ^ 2 / 2 : ℝ) •
            (linCurv4D X x μ ν *
              (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))) :=
      eq_sub_of_add_eq hq.symm
    dsimp [E, D_actual, F]
    rw [hF_eq]
    abel
  have hsum4 : frobNorm (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)) ≤
      4 * M₀ := by
    have s1 := frobNorm_add_le (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ)) (X (x, ν))
    have s2 := frobNorm_add_le (X (x, μ) + X (shiftSite4D x μ, ν)) (X (shiftSite4D x ν, μ))
    have s3 := frobNorm_add_le (X (x, μ)) (X (shiftSite4D x μ, ν))
    linarith [hX_bdd (x, μ), hX_bdd (shiftSite4D x μ, ν), hX_bdd (shiftSite4D x ν, μ), hX_bdd (x, ν)]
  have hmid_le : frobNorm ((a ^ 2 / 2 : ℝ) •
      (linCurv4D X x μ ν *
        (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)))) ≤
      2 * M₀ * M₁ * |a| ^ 3 := by
    rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hm := (frobNorm_mul_le _ _).trans
      (mul_le_mul hlin_bdd hsum4 (frobNorm_nonneg _) (mul_nonneg (abs_nonneg a) hM₁))
    calc (a ^ 2 / 2 : ℝ) *
          frobNorm (linCurv4D X x μ ν *
            (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν)))
        ≤ (a ^ 2 / 2 : ℝ) * ((|a| * M₁) * (4 * M₀)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 * M₀ * M₁ * |a| ^ 3 := by rw [← sq_abs a]; ring
  have hE_le : frobNorm E ≤ (8 * M₀ ^ 3 + 2 * M₀ * M₁) * |a| ^ 3 := by
    rw [hE_eq]
    have t1 := frobNorm_add_le
      ((NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
          twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν))) -
        (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
          twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ))))
      ((a ^ 2 / 2 : ℝ) •
        (linCurv4D X x μ ν *
          (X (x, μ) + X (shiftSite4D x μ, ν) + X (shiftSite4D x ν, μ) + X (x, ν))))
    have t2 := frobNorm_sub_le
      (NormedSpace.exp (a • X (x, μ)) * NormedSpace.exp (a • X (shiftSite4D x μ, ν)) -
        twoExpQuad a (X (x, μ)) (X (shiftSite4D x μ, ν)))
      (NormedSpace.exp (a • X (x, ν)) * NormedSpace.exp (a • X (shiftSite4D x ν, μ)) -
        twoExpQuad a (X (x, ν)) (X (shiftSite4D x ν, μ)))
    linarith
  have hbch_le : frobNorm (bchCurvComm4D X x μ ν) ≤ 2 * M₀ ^ 2 + 2 * M₀ * (|a| * M₁) := by
    rw [bchCurvComm4D_eq_half_corners_sub_lin, frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have c1 : frobNorm (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν))) ≤ 2 * M₀ ^ 2 := by
      calc frobNorm (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)))
          ≤ 2 * (frobNorm (X (x, μ)) * frobNorm (X (shiftSite4D x μ, ν))) := frobNorm_lieBrack_le _ _
        _ ≤ 2 * (M₀ * M₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hX_bdd _) (hX_bdd _) (frobNorm_nonneg _) hM₀) (by norm_num)
        _ = 2 * M₀ ^ 2 := by ring
    have c2 : frobNorm (lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν))) ≤ 2 * M₀ ^ 2 := by
      calc frobNorm (lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)))
          ≤ 2 * (frobNorm (X (shiftSite4D x ν, μ)) * frobNorm (X (x, ν))) := frobNorm_lieBrack_le _ _
        _ ≤ 2 * (M₀ * M₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hX_bdd _) (hX_bdd _) (frobNorm_nonneg _) hM₀) (by norm_num)
        _ = 2 * M₀ ^ 2 := by ring
    have c3 : frobNorm (lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν))) ≤
        4 * M₀ * (|a| * M₁) := by
      have hs := (frobNorm_add_le (X (shiftSite4D x ν, μ)) (X (x, ν))).trans
        (by linarith [hX_bdd (shiftSite4D x ν, μ), hX_bdd (x, ν)] :
          frobNorm (X (shiftSite4D x ν, μ)) + frobNorm (X (x, ν)) ≤ 2 * M₀)
      calc frobNorm (lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν)))
          ≤ 2 * (frobNorm (linCurv4D X x μ ν) * frobNorm (X (shiftSite4D x ν, μ) + X (x, ν))) :=
            frobNorm_lieBrack_le _ _
        _ ≤ 2 * ((|a| * M₁) * (2 * M₀)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hlin_bdd hs (frobNorm_nonneg _) (by positivity)) (by norm_num)
        _ = 4 * M₀ * (|a| ^ 1 * M₁) := by ring
        _ = 4 * M₀ * (|a| * M₁) := by ring
    have s1 := frobNorm_sub_le
      (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)) + lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)))
      (lieBrack (linCurv4D X x μ ν) (X (shiftSite4D x ν, μ) + X (x, ν)))
    have s2 := frobNorm_add_le (lieBrack (X (x, μ)) (X (shiftSite4D x μ, ν)))
      (lieBrack (X (shiftSite4D x ν, μ)) (X (x, ν)))
    linarith
  have hF_le : frobNorm F ≤ |a| * (3 * M₁ + 2 * M₀ ^ 2) := by
    dsimp [F]
    unfold latCurv4D
    have h1 := frobNorm_add_le (linCurv4D X x μ ν) (a • bchCurvComm4D X x μ ν)
    rw [frobNorm_smul] at h1
    have h2 : |a| * frobNorm (bchCurvComm4D X x μ ν) ≤ |a| * (2 * M₀ ^ 2 + 2 * M₁) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)
      have hm1 : 2 * M₀ * (|a| * M₁) = 2 * (|a| * M₀) * M₁ := by ring
      rw [hm1] at hbch_le
      nlinarith [hbch_le, mul_le_mul_of_nonneg_right haM hM₁]
    linarith
  have hD_eq : D_actual = a • F + E := by dsimp [E]; abel
  have hdiff_sq :
      |(1 / 2 : ℝ) * frobNorm D_actual ^ 2 - (a ^ 2 / 2 : ℝ) * frobNorm F ^ 2| ≤
        |a| * frobNorm F * frobNorm E + (1 / 2 : ℝ) * frobNorm E ^ 2 := by
    rw [hD_eq, ← frobInner_self_eq_frobNorm_sq (a • F + E), frobInner_add_left,
      frobInner_add_right, frobInner_add_right, frobInner_symm E (a • F),
      frobInner_self_eq_frobNorm_sq (a • F), frobInner_self_eq_frobNorm_sq E,
      frobNorm_smul, mul_pow, sq_abs]
    have hrew :
        (1 / 2 : ℝ) * (a ^ 2 * frobNorm F ^ 2 + frobInner (a • F) E +
            (frobInner (a • F) E + frobNorm E ^ 2)) -
          (a ^ 2 / 2 : ℝ) * frobNorm F ^ 2 =
        frobInner (a • F) E + (1 / 2 : ℝ) * frobNorm E ^ 2 := by ring
    rw [hrew]
    have hcs := abs_frobInner_le_frobNorm_mul (a • F) E
    rw [frobNorm_smul] at hcs
    have hab := abs_add_le (frobInner (a • F) E) ((1 / 2 : ℝ) * frobNorm E ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * frobNorm E ^ 2)] at hab
    linarith
  set K : ℝ := M₀ + M₁ + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hM0_K : M₀ ≤ K := by dsimp [K]; linarith
  have hM1_K : M₁ ≤ K := by dsimp [K]; linarith
  have hF_K : frobNorm F ≤ 5 * K ^ 2 * |a| := by
    have h3 : 3 * M₁ + 2 * M₀ ^ 2 ≤ 5 * K ^ 2 := by
      have hm02 : M₀ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hM₀ hM0_K 2
      have hm12 : M₁ ≤ K ^ 2 := by nlinarith
      linarith
    calc frobNorm F ≤ |a| * (3 * M₁ + 2 * M₀ ^ 2) := hF_le
      _ ≤ |a| * (5 * K ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg a)
      _ = 5 * K ^ 2 * |a| := by ring
  have hE_K : frobNorm E ≤ 10 * K ^ 3 * |a| ^ 3 := by
    have h8 : 8 * M₀ ^ 3 + 2 * M₀ * M₁ ≤ 10 * K ^ 3 := by
      have hm03 : M₀ ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hM₀ hM0_K 3
      have hm01 : M₀ * M₁ ≤ K ^ 2 := by
        rw [sq]
        exact mul_le_mul hM0_K hM1_K hM₁ (by linarith)
      have hk23 : K ^ 2 ≤ K ^ 3 := by nlinarith
      linarith
    exact hE_le.trans (mul_le_mul_of_nonneg_right h8 (by positivity))
  have hk56 : K ^ 5 ≤ K ^ 6 := pow_le_pow_right₀ hK1 (by decide)
  have hFE_K : |a| * frobNorm F * frobNorm E ≤ 50 * K ^ 6 * |a| ^ 5 := by
    have hp : frobNorm F * frobNorm E ≤ (5 * K ^ 2 * |a|) * (10 * K ^ 3 * |a| ^ 3) :=
      mul_le_mul hF_K hE_K (frobNorm_nonneg E) (by positivity)
    calc |a| * frobNorm F * frobNorm E
        = |a| * (frobNorm F * frobNorm E) := mul_assoc _ _ _
      _ ≤ |a| * ((5 * K ^ 2 * |a|) * (10 * K ^ 3 * |a| ^ 3)) :=
          mul_le_mul_of_nonneg_left hp (abs_nonneg a)
      _ = 50 * K ^ 5 * |a| ^ 5 := by ring
      _ ≤ 50 * K ^ 6 * |a| ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk56 (by norm_num)) (by positivity)
  have hE2_K : (1 / 2 : ℝ) * frobNorm E ^ 2 ≤ 50 * K ^ 6 * |a| ^ 5 := by
    have hE_alt : frobNorm E ≤ (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := by
      calc frobNorm E ≤ (8 * M₀ ^ 3 + 2 * M₀ * M₁) * |a| ^ 3 := hE_le
        _ = (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := by ring
    have h1 : 8 * M₀ ^ 2 + 2 * M₁ ≤ 10 * K ^ 2 := by
      have hm02 : M₀ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hM₀ hM0_K 2
      nlinarith
    have hE_sq1 : frobNorm E ≤ 10 * K ^ 2 * |a| ^ 2 := by
      calc frobNorm E ≤ (8 * M₀ ^ 2 + 2 * M₁) * (|a| * M₀) * |a| ^ 2 := hE_alt
        _ ≤ (8 * M₀ ^ 2 + 2 * M₁) * 1 * |a| ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left haM (by positivity)) (by positivity)
        _ ≤ (10 * K ^ 2) * 1 * |a| ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 zero_le_one) (by positivity)
        _ = 10 * K ^ 2 * |a| ^ 2 := by ring
    have hprod : frobNorm E ^ 2 ≤ (10 * K ^ 2 * |a| ^ 2) * (10 * K ^ 3 * |a| ^ 3) := by
      rw [sq]
      exact mul_le_mul hE_sq1 hE_K (frobNorm_nonneg E) (by positivity)
    calc (1 / 2 : ℝ) * frobNorm E ^ 2
        ≤ (1 / 2 : ℝ) * ((10 * K ^ 2 * |a| ^ 2) * (10 * K ^ 3 * |a| ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 50 * K ^ 5 * |a| ^ 5 := by ring
      _ ≤ 50 * K ^ 6 * |a| ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk56 (by norm_num)) (by positivity)
  linarith

lemma matrixPlaq_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    matrixPlaq L 1 = (L.repDim : ℝ) := by
  have hud : (L.repDim : ℝ) - matrixPlaq L 1 =
      unitaryDefect (1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) := rfl
  have h0 := unitaryDefect_eq_half_frobNorm_sub_sq (1 : Matrix.unitaryGroup (Fin L.repDim) ℂ)
  change unitaryDefect (1 : Matrix.unitaryGroup (Fin L.repDim) ℂ) =
    (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 at h0
  rw [sub_self, frobNorm_zero] at h0
  linarith

lemma one_sub_plaqCubeCellField_matrixPlaq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (x : Site4D N) (U : Link4D N → carrierRange L) :
    1 - plaqCubeCellField (matrixPlaq L) x U =
      (∑ f : CubeFace4D,
        ((L.repDim : ℝ) -
          matrixPlaq L (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) /
        (24 * (L.repDim : ℝ)) := by
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  unfold plaqCubeCellField
  rw [matrixPlaq_one L, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_cubeFace4D, nsmul_eq_mul]
  field_simp [hd_pos.ne']
  ring

/-- **24-Face Hypercube Cell Action Density BCH Bound (`plaqCubeCellField_bch_curv_bound`):**
    Normalised across all `24` boundary faces of `[x, x + 1]⁴`, `1 - plaqCubeCellField` concentrates
    onto `(a² / (48 d)) ∑_f ‖latCurv4D a X (cubeShiftSite x f)‖_F²` up to `(100 / d) (M₀ + M₁ + 1)⁶ |a|⁵`. -/
theorem plaqCubeCellField_bch_curv_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (x : Site4D N)
    (hlin_bdd : ∀ f : CubeFace4D,
      frobNorm (linCurv4D X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ≤ |a| * M₁)
    (haM : |a| * M₀ ≤ 1) :
    |(1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a X hX)) -
        (a ^ 2 / (48 * (L.repDim : ℝ))) *
          ∑ f : CubeFace4D,
            frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2| ≤
      (100 / (L.repDim : ℝ)) * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5 := by
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have h24d_pos : (0 : ℝ) < 24 * (L.repDim : ℝ) := by positivity
  rw [one_sub_plaqCubeCellField_matrixPlaq L x (expLinkCarrierRange L a X hX)]
  have hrew :
      (∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (cubeShiftSite x f.1.1, f.1.2)))) /
          (24 * (L.repDim : ℝ)) -
        (a ^ 2 / (48 * (L.repDim : ℝ))) *
          ∑ f : CubeFace4D,
            frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 =
      (∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (cubeShiftSite x f.1.1, f.1.2)) -
            (a ^ 2 / 2 : ℝ) *
              frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2)) /
        (24 * (L.repDim : ℝ)) := by
    have h1 :
        (a ^ 2 / (48 * (L.repDim : ℝ))) *
          ∑ f : CubeFace4D,
            frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2 =
        (∑ f : CubeFace4D,
          (a ^ 2 / 2 : ℝ) *
            frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2) /
          (24 * (L.repDim : ℝ)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp [hd_pos.ne']
      ring
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hrew, abs_div, abs_of_pos h24d_pos]
  have hsum_le :
      |∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (cubeShiftSite x f.1.1, f.1.2)) -
            (a ^ 2 / 2 : ℝ) *
              frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2)| ≤
        24 * (100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5) := by
    calc |∑ f : CubeFace4D, _|
        ≤ ∑ f : CubeFace4D,
            |(L.repDim : ℝ) -
              matrixPlaq L
                (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (cubeShiftSite x f.1.1, f.1.2)) -
              (a ^ 2 / 2 : ℝ) *
                frobNorm (latCurv4D a X (cubeShiftSite x f.1.1) f.1.2.1.1 f.1.2.1.2) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : CubeFace4D, (100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5) :=
          Finset.sum_le_sum fun f _ ↦
            plaquetteHolonomy4D_bch_curv_bound L a hX hM₀ hM₁ hX_bdd
              (cubeShiftSite x f.1.1) f.1.2 (hlin_bdd f) haM
      _ = 24 * (100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5) := by
          rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
          ring
  calc |∑ f : CubeFace4D, _| / (24 * (L.repDim : ℝ))
      ≤ (24 * (100 * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5)) / (24 * (L.repDim : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le h24d_pos.le
    _ = (100 / (L.repDim : ℝ)) * (M₀ + M₁ + 1) ^ 6 * |a| ^ 5 := by
        field_simp [hd_pos.ne']

private lemma herm_lieBrack_sq_skew {d : ℕ} {B D : Matrix (Fin d) (Fin d) ℂ}
    (hB : Bᴴ = -B) (hD : Dᴴ = -D) :
    (lieBrack (B ^ 2) D + lieBrack B (D ^ 2))ᴴ =
      lieBrack (B ^ 2) D + lieBrack B (D ^ 2) := by
  have hB2 : (B ^ 2)ᴴ = B ^ 2 := by simpa using herm_even_pow hB 1
  have hD2 : (D ^ 2)ᴴ = D ^ 2 := by simpa using herm_even_pow hD 1
  unfold lieBrack
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB2, hD2, hB, hD]
  noncomm_ring

private lemma twoExpCubic_sub_comm {d : ℕ} (a : ℝ) (B D : Matrix (Fin d) (Fin d) ℂ) :
    twoExpCubic a B D - twoExpCubic a D B =
      (a ^ 2 : ℝ) • lieBrack B D +
        (a ^ 3 / 2 : ℝ) • (lieBrack (B ^ 2) D + lieBrack B (D ^ 2)) := by
  unfold twoExpCubic twoExpQuad lieBrack
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

private lemma exp_mul_exp_sub_twoExpCubic_le {d : ℕ} (a : ℝ)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hAn : frobNorm A ≤ M₀) (hBn : frobNorm B ≤ M₀) (haM : |a| * M₀ ≤ 1) :
    frobNorm (NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpCubic a A B) ≤
      2 * M₀ ^ 4 * a ^ 4 := by
  set t : ℝ := |a| * M₀
  have ht_nn : 0 ≤ t := by positivity
  have haA : frobNorm (a • A) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hAn (abs_nonneg a)
  have haB : frobNorm (a • B) ≤ t := by
    rw [frobNorm_smul]; exact mul_le_mul_of_nonneg_left hBn (abs_nonneg a)
  set RA := NormedSpace.exp (a • A) - expTaylorPoly 4 (a • A)
  set RB := NormedSpace.exp (a • B) - expTaylorPoly 4 (a • B)
  have hf4 : (((4 ! : ℕ) : ℝ)⁻¹) = (1 / 24 : ℝ) := by norm_num [Nat.factorial]
  have hRA : frobNorm RA ≤ (1 / 6 : ℝ) * t ^ 4 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 4) (a • A)
    rw [hf4] at h
    have hexp4 : Real.exp (frobNorm (a • A)) ≤ 4 := exp_le_four_of_le_one (haA.trans haM)
    have hp4 : frobNorm (a • A) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (frobNorm_nonneg _) haA 4
    calc frobNorm RA
        ≤ (1 / 24 : ℝ) * frobNorm (a • A) ^ 4 * Real.exp (frobNorm (a • A)) := h
      _ ≤ (1 / 24 : ℝ) * t ^ 4 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hexp4 (Real.exp_pos _).le (by positivity)
      _ = (1 / 6 : ℝ) * t ^ 4 := by ring
  have hRB : frobNorm RB ≤ (1 / 6 : ℝ) * t ^ 4 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 4) (a • B)
    rw [hf4] at h
    have hexp4 : Real.exp (frobNorm (a • B)) ≤ 4 := exp_le_four_of_le_one (haB.trans haM)
    have hp4 : frobNorm (a • B) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (frobNorm_nonneg _) haB 4
    calc frobNorm RB
        ≤ (1 / 24 : ℝ) * frobNorm (a • B) ^ 4 * Real.exp (frobNorm (a • B)) := h
      _ ≤ (1 / 24 : ℝ) * t ^ 4 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hexp4 (Real.exp_pos _).le (by positivity)
      _ = (1 / 6 : ℝ) * t ^ 4 := by ring
  set PA := expTaylorPoly 4 (a • A)
  set PB := expTaylorPoly 4 (a • B)
  have hEA : NormedSpace.exp (a • A) = PA + RA := by dsimp [RA, PA]; abel
  have hEB : NormedSpace.exp (a • B) = PB + RB := by dsimp [RB, PB]; abel
  have hPA_eq : PA = 1 + a • A + (a ^ 2 / 2 : ℝ) • A ^ 2 + (a ^ 3 / 6 : ℝ) • A ^ 3 := by
    dsimp [PA]
    rw [expTaylorPoly_four, smul_pow, smul_pow, smul_smul, smul_smul]
    have hc2 : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    have hc3 : (1 / 6 : ℝ) * a ^ 3 = a ^ 3 / 6 := by ring
    rw [hc2, hc3]
  have hPB_eq : PB = 1 + a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 + (a ^ 3 / 6 : ℝ) • B ^ 3 := by
    dsimp [PB]
    rw [expTaylorPoly_four, smul_pow, smul_pow, smul_smul, smul_smul]
    have hc2 : (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 := by ring
    have hc3 : (1 / 6 : ℝ) * a ^ 3 = a ^ 3 / 6 := by ring
    rw [hc2, hc3]
  have hA2 : frobNorm (A ^ 2) ≤ M₀ ^ 2 :=
    (frobNorm_pow_le_of_pos (by decide) A).trans (pow_le_pow_left₀ (frobNorm_nonneg A) hAn 2)
  have hB2 : frobNorm (B ^ 2) ≤ M₀ ^ 2 :=
    (frobNorm_pow_le_of_pos (by decide) B).trans (pow_le_pow_left₀ (frobNorm_nonneg B) hBn 2)
  have hA3 : frobNorm (A ^ 3) ≤ M₀ ^ 3 :=
    (frobNorm_pow_le_of_pos (by decide) A).trans (pow_le_pow_left₀ (frobNorm_nonneg A) hAn 3)
  have hB3 : frobNorm (B ^ 3) ≤ M₀ ^ 3 :=
    (frobNorm_pow_le_of_pos (by decide) B).trans (pow_le_pow_left₀ (frobNorm_nonneg B) hBn 3)
  have ht2_le : t ^ 2 ≤ t := by nlinarith
  have ht3_le : t ^ 3 ≤ t := by
    have ht32 : t ^ 3 ≤ t ^ 2 := by
      calc t ^ 3 = t ^ 2 * t := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left haM (by positivity)
        _ = t ^ 2 := mul_one _
    linarith
  have hPB_sub_1 : frobNorm (PB - 1) ≤ (5 / 3 : ℝ) * t := by
    have heq : PB - 1 = a • B + (a ^ 2 / 2 : ℝ) • B ^ 2 + (a ^ 3 / 6 : ℝ) • B ^ 3 := by
      rw [hPB_eq]; abel
    rw [heq]
    have s1 := frobNorm_add_le (a • B + (a ^ 2 / 2 : ℝ) • B ^ 2) ((a ^ 3 / 6 : ℝ) • B ^ 3)
    have s2 := frobNorm_add_le (a • B) ((a ^ 2 / 2 : ℝ) • B ^ 2)
    have b2 : frobNorm ((a ^ 2 / 2 : ℝ) • B ^ 2) ≤ (1 / 2 : ℝ) * t ^ 2 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity)]
      calc (a ^ 2 / 2 : ℝ) * frobNorm (B ^ 2) ≤ (a ^ 2 / 2 : ℝ) * M₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = (1 / 2 : ℝ) * t ^ 2 := by dsimp [t]; rw [mul_pow, sq_abs]; ring
    have b3 : frobNorm ((a ^ 3 / 6 : ℝ) • B ^ 3) ≤ (1 / 6 : ℝ) * t ^ 3 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc (|a| ^ 3 / 6) * frobNorm (B ^ 3) ≤ (|a| ^ 3 / 6) * M₀ ^ 3 :=
            mul_le_mul_of_nonneg_left hB3 (by positivity)
        _ = (1 / 6 : ℝ) * t ^ 3 := by dsimp [t]; rw [mul_pow]; ring
    linarith
  have hpoly : PA * PB - twoExpCubic a A B =
      (a ^ 4 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2) +
        (a ^ 5 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3) +
        (a ^ 6 / 36 : ℝ) • (A ^ 3 * B ^ 3) := by
    rw [hPA_eq, hPB_eq]
    unfold twoExpCubic twoExpQuad
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hpoly_le : frobNorm (PA * PB - twoExpCubic a A B) ≤ t ^ 4 := by
    rw [hpoly]
    have p31 : frobNorm (A ^ 3 * B + A * B ^ 3) ≤ 2 * M₀ ^ 4 := by
      have m1 : frobNorm (A ^ 3 * B) ≤ M₀ ^ 4 := by
        calc frobNorm (A ^ 3 * B) ≤ frobNorm (A ^ 3) * frobNorm B := frobNorm_mul_le _ _
          _ ≤ M₀ ^ 3 * M₀ := mul_le_mul hA3 hBn (frobNorm_nonneg _) (by positivity)
          _ = M₀ ^ 4 := by ring
      have m2 : frobNorm (A * B ^ 3) ≤ M₀ ^ 4 := by
        calc frobNorm (A * B ^ 3) ≤ frobNorm A * frobNorm (B ^ 3) := frobNorm_mul_le _ _
          _ ≤ M₀ * M₀ ^ 3 := mul_le_mul hAn hB3 (frobNorm_nonneg _) hM₀
          _ = M₀ ^ 4 := by ring
      linarith [frobNorm_add_le (A ^ 3 * B) (A * B ^ 3)]
    have p22 : frobNorm (A ^ 2 * B ^ 2) ≤ M₀ ^ 4 := by
      calc frobNorm (A ^ 2 * B ^ 2) ≤ frobNorm (A ^ 2) * frobNorm (B ^ 2) := frobNorm_mul_le _ _
        _ ≤ M₀ ^ 2 * M₀ ^ 2 := mul_le_mul hA2 hB2 (frobNorm_nonneg _) (by positivity)
        _ = M₀ ^ 4 := by ring
    have p32 : frobNorm (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3) ≤ 2 * M₀ ^ 5 := by
      have m1 : frobNorm (A ^ 3 * B ^ 2) ≤ M₀ ^ 5 := by
        calc frobNorm (A ^ 3 * B ^ 2) ≤ frobNorm (A ^ 3) * frobNorm (B ^ 2) := frobNorm_mul_le _ _
          _ ≤ M₀ ^ 3 * M₀ ^ 2 := mul_le_mul hA3 hB2 (frobNorm_nonneg _) (by positivity)
          _ = M₀ ^ 5 := by ring
      have m2 : frobNorm (A ^ 2 * B ^ 3) ≤ M₀ ^ 5 := by
        calc frobNorm (A ^ 2 * B ^ 3) ≤ frobNorm (A ^ 2) * frobNorm (B ^ 3) := frobNorm_mul_le _ _
          _ ≤ M₀ ^ 2 * M₀ ^ 3 := mul_le_mul hA2 hB3 (frobNorm_nonneg _) (by positivity)
          _ = M₀ ^ 5 := by ring
      linarith [frobNorm_add_le (A ^ 3 * B ^ 2) (A ^ 2 * B ^ 3)]
    have p33 : frobNorm (A ^ 3 * B ^ 3) ≤ M₀ ^ 6 := by
      calc frobNorm (A ^ 3 * B ^ 3) ≤ frobNorm (A ^ 3) * frobNorm (B ^ 3) := frobNorm_mul_le _ _
        _ ≤ M₀ ^ 3 * M₀ ^ 3 := mul_le_mul hA3 hB3 (frobNorm_nonneg _) (by positivity)
        _ = M₀ ^ 6 := by ring
    have ha4 : a ^ 4 = |a| ^ 4 := by
      have h : |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
      rw [h, sq_abs]; ring
    have ha6 : a ^ 6 = |a| ^ 6 := by
      have h : |a| ^ 6 = (|a| ^ 2) ^ 3 := by ring
      rw [h, sq_abs]; ring
    have c1 : frobNorm ((a ^ 4 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3)) ≤ (1 / 3 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity), ha4]
      calc (|a| ^ 4 / 6) * frobNorm (A ^ 3 * B + A * B ^ 3)
          ≤ (|a| ^ 4 / 6) * (2 * M₀ ^ 4) := mul_le_mul_of_nonneg_left p31 (by positivity)
        _ = (1 / 3 : ℝ) * t ^ 4 := by dsimp [t]; rw [mul_pow]; ring
    have c2 : frobNorm ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2)) ≤ (1 / 4 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity), ha4]
      calc (|a| ^ 4 / 4) * frobNorm (A ^ 2 * B ^ 2)
          ≤ (|a| ^ 4 / 4) * M₀ ^ 4 := mul_le_mul_of_nonneg_left p22 (by positivity)
        _ = (1 / 4 : ℝ) * t ^ 4 := by dsimp [t]; rw [mul_pow]; ring
    have c3 : frobNorm ((a ^ 5 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)) ≤ (1 / 6 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have ht54 : t ^ 5 ≤ t ^ 4 := by
        calc t ^ 5 = t ^ 4 * t := by ring
          _ ≤ t ^ 4 * 1 := mul_le_mul_of_nonneg_left haM (by positivity)
          _ = t ^ 4 := mul_one _
      have hm5 : (|a| ^ 5 / 12) * frobNorm (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3) ≤ (1 / 6 : ℝ) * t ^ 5 := by
        calc (|a| ^ 5 / 12) * frobNorm (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3)
            ≤ (|a| ^ 5 / 12) * (2 * M₀ ^ 5) := mul_le_mul_of_nonneg_left p32 (by positivity)
          _ = (1 / 6 : ℝ) * t ^ 5 := by dsimp [t]; rw [mul_pow]; ring
      linarith
    have c4 : frobNorm ((a ^ 6 / 36 : ℝ) • (A ^ 3 * B ^ 3)) ≤ (1 / 36 : ℝ) * t ^ 4 := by
      rw [frobNorm_smul, abs_of_nonneg (by positivity), ha6]
      have ht64 : t ^ 6 ≤ t ^ 4 := by
        have ht21 : t ^ 2 ≤ 1 := by nlinarith
        calc t ^ 6 = t ^ 4 * t ^ 2 := by ring
          _ ≤ t ^ 4 * 1 := mul_le_mul_of_nonneg_left ht21 (by positivity)
          _ = t ^ 4 := mul_one _
      have hm6 : (|a| ^ 6 / 36) * frobNorm (A ^ 3 * B ^ 3) ≤ (1 / 36 : ℝ) * t ^ 6 := by
        calc (|a| ^ 6 / 36) * frobNorm (A ^ 3 * B ^ 3)
            ≤ (|a| ^ 6 / 36) * M₀ ^ 6 := mul_le_mul_of_nonneg_left p33 (by positivity)
          _ = (1 / 36 : ℝ) * t ^ 6 := by dsimp [t]; rw [mul_pow]; ring
      linarith
    have u1 := frobNorm_add_le
      ((a ^ 4 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2) +
        (a ^ 5 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3))
      ((a ^ 6 / 36 : ℝ) • (A ^ 3 * B ^ 3))
    have u2 := frobNorm_add_le
      ((a ^ 4 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3) + (a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2))
      ((a ^ 5 / 12 : ℝ) • (A ^ 3 * B ^ 2 + A ^ 2 * B ^ 3))
    have u3 := frobNorm_add_le ((a ^ 4 / 6 : ℝ) • (A ^ 3 * B + A * B ^ 3))
      ((a ^ 4 / 4 : ℝ) • (A ^ 2 * B ^ 2))
    have ht4_nn : 0 ≤ t ^ 4 := by positivity
    linarith
  have hsplit : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) - twoExpCubic a A B =
      (PA * PB - twoExpCubic a A B) + NormedSpace.exp (a • A) * RB +
        (RA + RA * (PB - 1)) := by
    have h1 : NormedSpace.exp (a • A) * NormedSpace.exp (a • B) =
        NormedSpace.exp (a • A) * PB + NormedSpace.exp (a • A) * RB := by
      rw [hEB, Matrix.mul_add]
    have h2 : NormedSpace.exp (a • A) * PB = PA * PB + RA * PB := by
      rw [hEA, Matrix.add_mul]
    have h3 : RA + RA * (PB - 1) = RA * PB := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [h1, h2, h3]
    abel
  rw [hsplit]
  have huRB : frobNorm (NormedSpace.exp (a • A) * RB) = frobNorm RB :=
    frobNorm_unitary_mul_left (expUnitary (a • A) (skew_real_smul a hA)) RB
  have hRAPB : frobNorm (RA + RA * (PB - 1)) ≤ (4 / 9 : ℝ) * t ^ 4 := by
    have h1 := frobNorm_add_le RA (RA * (PB - 1))
    have h2 := frobNorm_mul_le RA (PB - 1)
    have hpb1 : 1 + frobNorm (PB - 1) ≤ 8 / 3 := by linarith [hPB_sub_1, haM]
    calc frobNorm (RA + RA * (PB - 1))
        ≤ frobNorm RA * (1 + frobNorm (PB - 1)) := by linarith
      _ ≤ ((1 / 6 : ℝ) * t ^ 4) * (8 / 3 : ℝ) :=
          mul_le_mul hRA hpb1 (by linarith [frobNorm_nonneg (PB - 1)]) (by positivity)
      _ = (4 / 9 : ℝ) * t ^ 4 := by ring
  have hs1 := frobNorm_add_le
    ((PA * PB - twoExpCubic a A B) + NormedSpace.exp (a • A) * RB) (RA + RA * (PB - 1))
  have hs2 := frobNorm_add_le (PA * PB - twoExpCubic a A B) (NormedSpace.exp (a • A) * RB)
  rw [huRB] at hs2
  have ht4_eq : M₀ ^ 4 * a ^ 4 = t ^ 4 := by
    have ha4 : |a| ^ 4 = a ^ 4 := by
      have h : |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
      rw [h, sq_abs]; ring
    dsimp [t]; rw [mul_pow, ha4]; ring
  have ht4_nn : 0 ≤ t ^ 4 := by positivity
  rw [show 2 * M₀ ^ 4 * a ^ 4 = 2 * (M₀ ^ 4 * a ^ 4) by ring, ht4_eq]
  linarith

private lemma frobNorm_add_sq {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (P + Q) ^ 2 = frobNorm P ^ 2 + 2 * frobInner P Q + frobNorm Q ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq (P + Q), frobInner_add_left, frobInner_add_right,
    frobInner_add_right, frobInner_symm Q P, frobInner_self_eq_frobNorm_sq P,
    frobInner_self_eq_frobNorm_sq Q]
  ring

private lemma expUnitary_neg_smul {d : ℕ} (a : ℝ) {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : Bᴴ = -B) :
    expUnitary ((-a) • B) (skew_real_smul (-a) hB) =
      (expUnitary (a • B) (skew_real_smul a hB))⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply Subtype.ext
  change NormedSpace.exp ((-a) • B) * NormedSpace.exp (a • B) = 1
  have hcomm : Commute ((-a) • B) (a • B) :=
    (Commute.refl B).smul_left (-a) |>.smul_right a
  have hadd : NormedSpace.exp (((-a) • B) + (a • B)) =
      NormedSpace.exp ((-a) • B) * NormedSpace.exp (a • B) :=
    Matrix.exp_add_of_commute ((-a) • B) (a • B) hcomm
  rw [← hadd, neg_smul, neg_add_cancel, NormedSpace.exp_zero]

/-- **All-Orders `a ↦ -a` Parity and Sixth-Order `O(a⁶)` Non-Abelian Commutator Expansion
    (`plaquetteHolonomy4D_const_even_and_bch_o6_bound`):**
    On any spatially uniform non-abelian gluon potential `X(y, ρ) = A_ρ` (`‖A_ρ‖_F ≤ M₀`, `|a| M₀ ≤ 1`):
    1. `matrixPlaq L (U_p(-a)) = matrixPlaq L (U_p(a))` holds identically to **all orders in `a`**
       (every odd power `a^{2k+1}` vanishes identically!);
    2. Because `(a³/2)([A_μ², A_ν] + [A_μ, A_ν²])` is purely Hermitian and Frobenius-orthogonal to
       skew-Hermitian `a² [A_μ, A_ν]`, the `O(a⁴)` non-abelian field-strength density
       `(a⁴ / 2) ‖[A_μ, A_ν]‖_F²` is accurate up to **sixth order `26 * M₀⁶ * a⁶`**. -/
theorem plaquetteHolonomy4D_const_even_and_bch_o6_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {A : Fin 4 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hA : ∀ μ, A μ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hA_bdd : ∀ μ, frobNorm (A μ) ≤ M₀)
    (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (haM : |a| * M₀ ≤ 1) :
    let hX : ∀ e : Link4D N, A e.2 ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      fun e ↦ hA e.2
    matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L (-a) (fun e ↦ A e.2) hX) (x, pq)) =
        matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX) (x, pq)) ∧
      |(L.repDim : ℝ) -
          matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX) (x, pq)) -
          (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2| ≤
        26 * M₀ ^ 6 * a ^ 6 := by
  intro hX
  set B := A pq.1.1
  set D := A pq.1.2
  have hB : Bᴴ = -B := (hA pq.1.1).1
  have hD : Dᴴ = -D := (hA pq.1.2).1
  have heven :
      matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L (-a) (fun e ↦ A e.2) hX) (x, pq)) =
        matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX) (x, pq)) := by
    have hd1 := plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L
      (expLinkCarrierRange L (-a) (fun e ↦ A e.2) hX) x pq
    have hd2 := plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L
      (expLinkCarrierRange L a (fun e ↦ A e.2) hX) x pq
    set uB := expUnitary (a • B) (skew_real_smul a hB)
    set uD := expUnitary (a • D) (skew_real_smul a hD)
    have hnB : expUnitary ((-a) • B) (skew_real_smul (-a) hB) = uB⁻¹ := expUnitary_neg_smul a hB
    have hnD : expUnitary ((-a) • D) (skew_real_smul (-a) hD) = uD⁻¹ := expUnitary_neg_smul a hD
    have hnorm_eq :
        frobNorm (uB⁻¹.1 * uD⁻¹.1 - uD⁻¹.1 * uB⁻¹.1) = frobNorm (uB.1 * uD.1 - uD.1 * uB.1) := by
      have hl := (frobNorm_unitary_mul_left (uD * uB) (uB⁻¹.1 * uD⁻¹.1 - uD⁻¹.1 * uB⁻¹.1)).symm
      have hr := (frobNorm_unitary_mul_right ((uD * uB).1 * (uB⁻¹.1 * uD⁻¹.1 - uD⁻¹.1 * uB⁻¹.1))
        (uB * uD)).symm
      rw [hl, hr]
      congr 1
      have hg1 : (uD * uB) * (uB⁻¹ * uD⁻¹) * (uB * uD) = uB * uD := by group
      have hg2 : (uD * uB) * (uD⁻¹ * uB⁻¹) * (uB * uD) = uD * uB := by group
      have hv1 := congrArg (Subtype.val : Matrix.unitaryGroup (Fin L.repDim) ℂ → _) hg1
      have hv2 := congrArg (Subtype.val : Matrix.unitaryGroup (Fin L.repDim) ℂ → _) hg2
      change (uD * uB).1 * (uB⁻¹.1 * uD⁻¹.1 - uD⁻¹.1 * uB⁻¹.1) * (uB * uD).1 =
        (uB * uD).1 - (uD * uB).1
      rw [Matrix.mul_sub, Matrix.sub_mul]
      exact congrArg₂ Sub.sub hv1 hv2
    change (L.repDim : ℝ) - _ =
      (1 / 2 : ℝ) *
        frobNorm
          ((expUnitary ((-a) • B) (skew_real_smul (-a) hB)).1 *
              (expUnitary ((-a) • D) (skew_real_smul (-a) hD)).1 -
            (expUnitary ((-a) • D) (skew_real_smul (-a) hD)).1 *
              (expUnitary ((-a) • B) (skew_real_smul (-a) hB)).1) ^ 2 at hd1
    change (L.repDim : ℝ) - _ =
      (1 / 2 : ℝ) * frobNorm (uB.1 * uD.1 - uD.1 * uB.1) ^ 2 at hd2
    rw [hnB, hnD, hnorm_eq] at hd1
    linarith
  refine ⟨heven, ?_⟩
  rw [plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq]
  change |(1 / 2 : ℝ) *
      frobNorm
        (NormedSpace.exp (a • B) * NormedSpace.exp (a • D) -
          NormedSpace.exp (a • D) * NormedSpace.exp (a • B)) ^ 2 -
      (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack B D) ^ 2| ≤ _
  set S₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := (a ^ 2 : ℝ) • lieBrack B D
  set H₃ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (a ^ 3 / 2 : ℝ) • (lieBrack (B ^ 2) D + lieBrack B (D ^ 2))
  set E₄ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (NormedSpace.exp (a • B) * NormedSpace.exp (a • D) - twoExpCubic a B D) -
      (NormedSpace.exp (a • D) * NormedSpace.exp (a • B) - twoExpCubic a D B)
  set R : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := H₃ + E₄
  have hdiff_eq :
      NormedSpace.exp (a • B) * NormedSpace.exp (a • D) -
          NormedSpace.exp (a • D) * NormedSpace.exp (a • B) =
        S₂ + R := by
    have hc := twoExpCubic_sub_comm a B D
    dsimp [R, S₂, H₃, E₄]
    rw [← add_assoc, ← hc]
    abel
  have horth : frobInner S₂ H₃ = 0 := by
    have hS₂ : S₂ᴴ = -S₂ := skew_real_smul (a ^ 2) (skew_lieBrack hB hD)
    have hH₃ : H₃ᴴ = H₃ := by
      dsimp [H₃]
      rw [conjTranspose_real_smul, herm_lieBrack_sq_skew hB hD]
    exact frobInner_skew_herm_eq_zero hS₂ hH₃
  have hS₂_sq : (1 / 2 : ℝ) * frobNorm S₂ ^ 2 = (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack B D) ^ 2 := by
    dsimp [S₂]
    rw [frobNorm_smul, mul_pow, sq_abs]
    ring
  have hSR : frobInner S₂ R = frobInner S₂ E₄ := by
    dsimp [R]
    rw [frobInner_add_right, horth, zero_add]
  rw [hdiff_eq, ← hS₂_sq, frobNorm_add_sq S₂ R, hSR]
  have hrew :
      (1 / 2 : ℝ) * (frobNorm S₂ ^ 2 + 2 * frobInner S₂ E₄ + frobNorm R ^ 2) -
        (1 / 2 : ℝ) * frobNorm S₂ ^ 2 =
      frobInner S₂ E₄ + (1 / 2 : ℝ) * frobNorm (H₃ + E₄) ^ 2 := by
    dsimp [R]
    ring
  rw [hrew]
  have hE₄_le : frobNorm E₄ ≤ 4 * M₀ ^ 4 * a ^ 4 := by
    have e1 := exp_mul_exp_sub_twoExpCubic_le a hB hM₀ (hA_bdd pq.1.1) (hA_bdd pq.1.2) haM
    have e2 := exp_mul_exp_sub_twoExpCubic_le a hD hM₀ (hA_bdd pq.1.2) (hA_bdd pq.1.1) haM
    linarith [frobNorm_sub_le
      (NormedSpace.exp (a • B) * NormedSpace.exp (a • D) - twoExpCubic a B D)
      (NormedSpace.exp (a • D) * NormedSpace.exp (a • B) - twoExpCubic a D B)]
  have hS₂_le : frobNorm S₂ ≤ 2 * M₀ ^ 2 * a ^ 2 := by
    dsimp [S₂]
    rw [frobNorm_smul, abs_of_nonneg (sq_nonneg a)]
    have hb : frobNorm (lieBrack B D) ≤ 2 * M₀ ^ 2 := by
      calc frobNorm (lieBrack B D) ≤ 2 * (frobNorm B * frobNorm D) := frobNorm_lieBrack_le B D
        _ ≤ 2 * (M₀ * M₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hA_bdd _) (hA_bdd _) (frobNorm_nonneg _) hM₀) (by norm_num)
        _ = 2 * M₀ ^ 2 := by ring
    calc a ^ 2 * frobNorm (lieBrack B D) ≤ a ^ 2 * (2 * M₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg a)
      _ = 2 * M₀ ^ 2 * a ^ 2 := by ring
  have hH₃_le : frobNorm H₃ ≤ 2 * M₀ ^ 3 * |a| ^ 3 := by
    dsimp [H₃]
    rw [frobNorm_smul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hB2 : frobNorm (B ^ 2) ≤ M₀ ^ 2 :=
      (frobNorm_pow_le_of_pos (by decide) B).trans (pow_le_pow_left₀ (frobNorm_nonneg B) (hA_bdd _) 2)
    have hD2 : frobNorm (D ^ 2) ≤ M₀ ^ 2 :=
      (frobNorm_pow_le_of_pos (by decide) D).trans (pow_le_pow_left₀ (frobNorm_nonneg D) (hA_bdd _) 2)
    have c1 : frobNorm (lieBrack (B ^ 2) D) ≤ 2 * M₀ ^ 3 := by
      calc frobNorm (lieBrack (B ^ 2) D) ≤ 2 * (frobNorm (B ^ 2) * frobNorm D) := frobNorm_lieBrack_le _ _
        _ ≤ 2 * (M₀ ^ 2 * M₀) := mul_le_mul_of_nonneg_left
            (mul_le_mul hB2 (hA_bdd _) (frobNorm_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * M₀ ^ 3 := by ring
    have c2 : frobNorm (lieBrack B (D ^ 2)) ≤ 2 * M₀ ^ 3 := by
      calc frobNorm (lieBrack B (D ^ 2)) ≤ 2 * (frobNorm B * frobNorm (D ^ 2)) := frobNorm_lieBrack_le _ _
        _ ≤ 2 * (M₀ * M₀ ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hA_bdd _) hD2 (frobNorm_nonneg _) hM₀) (by norm_num)
        _ = 2 * M₀ ^ 3 := by ring
    have hs := frobNorm_add_le (lieBrack (B ^ 2) D) (lieBrack B (D ^ 2))
    calc (|a| ^ 3 / 2) * frobNorm (lieBrack (B ^ 2) D + lieBrack B (D ^ 2))
        ≤ (|a| ^ 3 / 2) * (4 * M₀ ^ 3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * M₀ ^ 3 * |a| ^ 3 := by ring
  have hHE_le : frobNorm (H₃ + E₄) ≤ 6 * M₀ ^ 3 * |a| ^ 3 := by
    have ha4 : a ^ 4 = |a| ^ 4 := by
      have h : |a| ^ 4 = (|a| ^ 2) ^ 2 := by ring
      rw [h, sq_abs]; ring
    have hE4_3 : frobNorm E₄ ≤ 4 * M₀ ^ 3 * |a| ^ 3 := by
      calc frobNorm E₄ ≤ 4 * M₀ ^ 4 * |a| ^ 4 := by rwa [← ha4]
        _ = (4 * M₀ ^ 3 * |a| ^ 3) * (|a| * M₀) := by ring
        _ ≤ (4 * M₀ ^ 3 * |a| ^ 3) * 1 := mul_le_mul_of_nonneg_left haM (by positivity)
        _ = 4 * M₀ ^ 3 * |a| ^ 3 := mul_one _
    linarith [frobNorm_add_le H₃ E₄]
  have ha6 : (|a| ^ 3) ^ 2 = a ^ 6 := by
    have h : (|a| ^ 3) ^ 2 = (|a| ^ 2) ^ 3 := by ring
    rw [h, sq_abs]; ring
  have hterm1 : |frobInner S₂ E₄| ≤ 8 * M₀ ^ 6 * a ^ 6 := by
    calc |frobInner S₂ E₄| ≤ frobNorm S₂ * frobNorm E₄ := abs_frobInner_le_frobNorm_mul S₂ E₄
      _ ≤ (2 * M₀ ^ 2 * a ^ 2) * (4 * M₀ ^ 4 * a ^ 4) :=
          mul_le_mul hS₂_le hE₄_le (frobNorm_nonneg E₄) (by positivity)
      _ = 8 * M₀ ^ 6 * a ^ 6 := by ring
  have hterm2 : (1 / 2 : ℝ) * frobNorm (H₃ + E₄) ^ 2 ≤ 18 * M₀ ^ 6 * a ^ 6 := by
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg (H₃ + E₄)) hHE_le 2
    calc (1 / 2 : ℝ) * frobNorm (H₃ + E₄) ^ 2
        ≤ (1 / 2 : ℝ) * (6 * M₀ ^ 3 * |a| ^ 3) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 18 * M₀ ^ 6 * (|a| ^ 3) ^ 2 := by ring
      _ = 18 * M₀ ^ 6 * a ^ 6 := by rw [ha6]
  have hab := abs_add_le (frobInner S₂ E₄) ((1 / 2 : ℝ) * frobNorm (H₃ + E₄) ^ 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * frobNorm (H₃ + E₄) ^ 2)] at hab
  linarith

private lemma card_two_false {i j a b : Fin 4}
    (hia : a ≠ i) (hib : b ≠ i) (hja : a ≠ j) (hjb : b ≠ j) (hab : b ≠ a)
    (hcov : ∀ k : Fin 4, k = i ∨ k = j ∨ k = a ∨ k = b) :
    Fintype.card { η : Fin 4 → Bool // η i = false ∧ η j = false } = 4 := by
  let e : (Bool × Bool) ≃ { η : Fin 4 → Bool // η i = false ∧ η j = false } := {
    toFun := fun p ↦ ⟨Function.update (Function.update (fun _ ↦ false) a p.1) b p.2,
      ⟨by simp [Function.update_of_ne hib.symm, Function.update_of_ne hia.symm],
       by simp [Function.update_of_ne hjb.symm, Function.update_of_ne hja.symm]⟩⟩
    invFun := fun η ↦ (η.1 a, η.1 b)
    left_inv := fun ⟨p1, p2⟩ ↦ by
      simp [Function.update_self, Function.update_of_ne hab.symm]
    right_inv := fun ⟨η, hi, hj⟩ ↦ by
      apply Subtype.ext
      funext k
      rcases hcov k with rfl | rfl | rfl | rfl
      · simp [Function.update_of_ne hib.symm, Function.update_of_ne hia.symm, hi]
      · simp [Function.update_of_ne hjb.symm, Function.update_of_ne hja.symm, hj]
      · simp [Function.update_of_ne hab.symm]
      · simp
  }
  simpa using (Fintype.card_congr e).symm

private lemma card_transverse_bool_four_raw (μ ν : Fin 4) (hlt : μ < ν) :
    Fintype.card { η : Fin 4 → Bool // η μ = false ∧ η ν = false } = 4 := by
  revert hlt
  fin_cases μ <;> fin_cases ν <;> intro hlt
  · exact absurd hlt (by decide)
  · exact card_two_false (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact card_two_false (a := 1) (b := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact card_two_false (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact card_two_false (a := 0) (b := 3) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact card_two_false (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact card_two_false (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun k ↦ by fin_cases k <;> simp)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private def cubeFaceSigmaEquiv :
    (Σ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }) ≃ CubeFace4D where
  toFun x := ⟨(x.2.1, x.1), x.2.2⟩
  invFun f := ⟨f.1.2, ⟨f.1.1, f.2⟩⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma sum_cubeFace4D_plane_only (g : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) :
    (∑ cf : CubeFace4D, g cf.1.2) =
      4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, g pq := by
  have hcomp := Equiv.sum_comp cubeFaceSigmaEquiv (fun cf : CubeFace4D ↦ g cf.1.2)
  rw [← hcomp]
  dsimp only [cubeFaceSigmaEquiv]
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  have hconst :
      (∑ x : { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }, g pq) =
        4 * g pq := by
    rw [Finset.sum_const, Finset.card_univ, card_transverse_bool_four_raw pq.1.1 pq.1.2 pq.2,
      nsmul_eq_mul]
    norm_num
  exact hconst

/-- **24-Face Hypercube Cell `O(4)`-Scalar Curvature Density at `O(a⁶)`
    (`plaqCubeCellField_const_o4Scalar_bch_o6_bound`):**
    On a spatially uniform non-abelian potential `X(y, ρ) = A_ρ` (`‖A_ρ‖_F ≤ M₀`, `|a| M₀ ≤ 1`),
    `plaqCubeCellField` is strictly even in `a` (`U(-a)` gives the identical value to `U(a)`) and
    `1 - plaqCubeCellField` reproduces the continuum `O(4)`-invariant Yang-Mills action density
      `(a ^ 4 / (12 * d)) * ∑_{μ < ν} ‖[A_μ, A_ν]‖_F²`
    with pure **dimension-6 remainder `(26 / d) * M₀ ^ 6 * a ^ 6`**! -/
theorem plaqCubeCellField_const_o4Scalar_bch_o6_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {A : Fin 4 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hA : ∀ μ, A μ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hA_bdd : ∀ μ, frobNorm (A μ) ≤ M₀)
    (x : Site4D N) (haM : |a| * M₀ ≤ 1) :
    let hX : ∀ e : Link4D N, A e.2 ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      fun e ↦ hA e.2
    plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L (-a) (fun e ↦ A e.2) hX) =
        plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a (fun e ↦ A e.2) hX) ∧
      |(1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a (fun e ↦ A e.2) hX)) -
          (a ^ 4 / (12 * (L.repDim : ℝ))) *
            ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2| ≤
        (26 / (L.repDim : ℝ)) * M₀ ^ 6 * a ^ 6 := by
  intro hX
  have heven :
      plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L (-a) (fun e ↦ A e.2) hX) =
        plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L a (fun e ↦ A e.2) hX) := by
    unfold plaqCubeCellField
    apply congrArg (· / (24 * matrixPlaq L 1))
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact (plaquetteHolonomy4D_const_even_and_bch_o6_bound L a hA hM₀ hA_bdd
      (cubeShiftSite x f.1.1) f.1.2 haM).1
  refine ⟨heven, ?_⟩
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have h24d_pos : (0 : ℝ) < 24 * (L.repDim : ℝ) := by positivity
  have hcube_sum :
      (∑ cf : CubeFace4D, frobNorm (lieBrack (A cf.1.2.1.1) (A cf.1.2.1.2)) ^ 2) =
        4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2 :=
    sum_cubeFace4D_plane_only (fun pq ↦ frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2)
  rw [one_sub_plaqCubeCellField_matrixPlaq L x (expLinkCarrierRange L a (fun e ↦ A e.2) hX)]
  have hrew :
      (∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX)
                (cubeShiftSite x f.1.1, f.1.2)))) /
          (24 * (L.repDim : ℝ)) -
        (a ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2 =
      (∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX)
                (cubeShiftSite x f.1.1, f.1.2)) -
            (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A f.1.2.1.1) (A f.1.2.1.2)) ^ 2)) /
        (24 * (L.repDim : ℝ)) := by
    have h1 :
        (a ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2 =
        (∑ f : CubeFace4D,
          (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A f.1.2.1.1) (A f.1.2.1.2)) ^ 2) /
          (24 * (L.repDim : ℝ)) := by
      have hmul :
          (∑ f : CubeFace4D,
            (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A f.1.2.1.1) (A f.1.2.1.2)) ^ 2) =
          (a ^ 4 / 2 : ℝ) *
            (4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
              frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2) := by
        rw [← Finset.mul_sum, hcube_sum]
      rw [hmul]
      field_simp [hd_pos.ne']
      ring
    rw [h1, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hrew, abs_div, abs_of_pos h24d_pos]
  have hsum_le :
      |∑ f : CubeFace4D,
          ((L.repDim : ℝ) -
            matrixPlaq L
              (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX)
                (cubeShiftSite x f.1.1, f.1.2)) -
            (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A f.1.2.1.1) (A f.1.2.1.2)) ^ 2)| ≤
        24 * (26 * M₀ ^ 6 * a ^ 6) := by
    calc |∑ f : CubeFace4D, _|
        ≤ ∑ f : CubeFace4D,
            |(L.repDim : ℝ) -
              matrixPlaq L
                (plaquetteHolonomy4D (expLinkCarrierRange L a (fun e ↦ A e.2) hX)
                  (cubeShiftSite x f.1.1, f.1.2)) -
              (a ^ 4 / 2 : ℝ) * frobNorm (lieBrack (A f.1.2.1.1) (A f.1.2.1.2)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : CubeFace4D, (26 * M₀ ^ 6 * a ^ 6) :=
          Finset.sum_le_sum fun f _ ↦
            (plaquetteHolonomy4D_const_even_and_bch_o6_bound L a hA hM₀ hA_bdd
              (cubeShiftSite x f.1.1) f.1.2 haM).2
      _ = 24 * (26 * M₀ ^ 6 * a ^ 6) := by
          rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
          ring
  calc |∑ f : CubeFace4D, _| / (24 * (L.repDim : ℝ))
      ≤ (24 * (26 * M₀ ^ 6 * a ^ 6)) / (24 * (L.repDim : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le h24d_pos.le
    _ = (26 / (L.repDim : ℝ)) * M₀ ^ 6 * a ^ 6 := by
        field_simp [hd_pos.ne']

/-- **Eighth-Order `O(a⁸)` Quartic-Curvature Remainder on Commuting Plaquettes
    (`plaquetteHolonomy4D_commuting_o8_bound`):**
    Whenever the four Lie-algebra link generators around `(x, pq)` commute pairwise (e.g. inside
    any Cartan torus or abelianized patch), `U_p = exp(a • linCurv4D X x μ ν)` holds without BCH
    error and `d - matrixPlaq L U_p` equals `(a² / 2) ‖linCurv4D‖_F²` up to
    `(7 / 24) * M₁⁴ * a⁸ * exp(2 a² M₁)`. -/
theorem plaquetteHolonomy4D_commuting_o8_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} (a : ℝ)
    {X : Link4D N → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (hc12 : Commute (X (x, pq.1.1)) (X (shiftSite4D x pq.1.1, pq.1.2)))
    (hc13 : Commute (X (x, pq.1.1)) (X (shiftSite4D x pq.1.2, pq.1.1)))
    (hc14 : Commute (X (x, pq.1.1)) (X (x, pq.1.2)))
    (hc23 : Commute (X (shiftSite4D x pq.1.1, pq.1.2)) (X (shiftSite4D x pq.1.2, pq.1.1)))
    (hc24 : Commute (X (shiftSite4D x pq.1.1, pq.1.2)) (X (x, pq.1.2)))
    (hc34 : Commute (X (shiftSite4D x pq.1.2, pq.1.1)) (X (x, pq.1.2)))
    {M₁ : ℝ}
    (hlin_bdd : frobNorm (linCurv4D X x pq.1.1 pq.1.2) ≤ |a| * M₁) :
    |(L.repDim : ℝ) -
        matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (x, pq)) -
        (a ^ 2 / 2 : ℝ) * frobNorm (linCurv4D X x pq.1.1 pq.1.2) ^ 2| ≤
      (7 / 24 : ℝ) * M₁ ^ 4 * a ^ 8 * Real.exp (2 * a ^ 2 * M₁) := by
  set μ := pq.1.1
  set ν := pq.1.2
  set A₁ := X (x, μ)
  set A₂ := X (shiftSite4D x μ, ν)
  set A₃ := X (shiftSite4D x ν, μ)
  set A₄ := X (x, ν)
  have hhol_val :
      ((plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (x, pq)).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        NormedSpace.exp (a • linCurv4D X x μ ν) := by
    have hn3 : ((expUnitary (a • A₃) (skew_real_smul a (hX _).1))⁻¹ :
        Matrix.unitaryGroup (Fin L.repDim) ℂ).1 = NormedSpace.exp ((-a) • A₃) :=
      congrArg Subtype.val (expUnitary_neg_smul a (hX (shiftSite4D x ν, μ)).1).symm
    have hn4 : ((expUnitary (a • A₄) (skew_real_smul a (hX _).1))⁻¹ :
        Matrix.unitaryGroup (Fin L.repDim) ℂ).1 = NormedSpace.exp ((-a) • A₄) :=
      congrArg Subtype.val (expUnitary_neg_smul a (hX (x, ν)).1).symm
    change NormedSpace.exp (a • A₁) * NormedSpace.exp (a • A₂) *
        ((expUnitary (a • A₃) (skew_real_smul a (hX _).1))⁻¹).1 *
        ((expUnitary (a • A₄) (skew_real_smul a (hX _).1))⁻¹).1 = _
    rw [hn3, hn4]
    have c12 : Commute (a • A₁) (a • A₂) := (hc12.smul_left a).smul_right a
    have c12_3 : Commute (a • A₁ + a • A₂) ((-a) • A₃) :=
      ((hc13.smul_left a).smul_right (-a)).add_left ((hc23.smul_left a).smul_right (-a))
    have c123_4 : Commute (a • A₁ + a • A₂ + (-a) • A₃) ((-a) • A₄) :=
      (((hc14.smul_left a).smul_right (-a)).add_left ((hc24.smul_left a).smul_right (-a))).add_left
        ((hc34.smul_left (-a)).smul_right (-a))
    have e12 : NormedSpace.exp (a • A₁ + a • A₂) =
        NormedSpace.exp (a • A₁) * NormedSpace.exp (a • A₂) :=
      Matrix.exp_add_of_commute (a • A₁) (a • A₂) c12
    have e123 : NormedSpace.exp (a • A₁ + a • A₂ + (-a) • A₃) =
        NormedSpace.exp (a • A₁ + a • A₂) * NormedSpace.exp ((-a) • A₃) :=
      Matrix.exp_add_of_commute (a • A₁ + a • A₂) ((-a) • A₃) c12_3
    have e1234 : NormedSpace.exp (a • A₁ + a • A₂ + (-a) • A₃ + (-a) • A₄) =
        NormedSpace.exp (a • A₁ + a • A₂ + (-a) • A₃) * NormedSpace.exp ((-a) • A₄) :=
      Matrix.exp_add_of_commute (a • A₁ + a • A₂ + (-a) • A₃) ((-a) • A₄) c123_4
    rw [← e12, ← e123, ← e1234]
    congr 1
    unfold linCurv4D
    dsimp only [A₁, A₂, A₃, A₄]
    rw [neg_smul, neg_smul, smul_sub, smul_sub, smul_add]
    abel
  have hmp : matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (x, pq)) =
      (Matrix.trace (NormedSpace.exp (a • linCurv4D X x μ ν))).re := by
    change (Matrix.trace ((plaquetteHolonomy4D (expLinkCarrierRange L a X hX) (x, pq)).1.1)).re = _
    rw [hhol_val]
  rw [hmp]
  set Ω := a • linCurv4D X x μ ν
  have hΩ_skew : Ωᴴ = -Ω :=
    skew_real_smul a (skew_linCurv4D (fun e ↦ (hX e).1) x μ ν)
  have hΩ_sq : (1 / 2 : ℝ) * frobNorm Ω ^ 2 =
      (a ^ 2 / 2 : ℝ) * frobNorm (linCurv4D X x μ ν) ^ 2 := by
    dsimp [Ω]
    rw [frobNorm_smul, mul_pow, sq_abs]
    ring
  rw [← hΩ_sq]
  have hq := unitary_exp_deviation_quartic_bound hΩ_skew
  have hΩ_le : frobNorm Ω ≤ a ^ 2 * M₁ := by
    dsimp [Ω]
    rw [frobNorm_smul]
    calc |a| * frobNorm (linCurv4D X x μ ν) ≤ |a| * (|a| * M₁) :=
          mul_le_mul_of_nonneg_left hlin_bdd (abs_nonneg a)
      _ = |a| ^ 2 * M₁ := by ring
      _ = a ^ 2 * M₁ := by rw [sq_abs]
  have hp4 : frobNorm Ω ^ 4 ≤ M₁ ^ 4 * a ^ 8 := by
    calc frobNorm Ω ^ 4 ≤ (a ^ 2 * M₁) ^ 4 := pow_le_pow_left₀ (frobNorm_nonneg Ω) hΩ_le 4
      _ = M₁ ^ 4 * a ^ 8 := by ring
  have hexp_le : Real.exp (2 * frobNorm Ω) ≤ Real.exp (2 * a ^ 2 * M₁) :=
    Real.exp_le_exp.mpr (by linarith)
  calc |(L.repDim : ℝ) - (Matrix.trace (NormedSpace.exp Ω)).re - (1 / 2 : ℝ) * frobNorm Ω ^ 2|
      ≤ (7 / 24 : ℝ) * frobNorm Ω ^ 4 * Real.exp (2 * frobNorm Ω) := hq
    _ ≤ (7 / 24 : ℝ) * (M₁ ^ 4 * a ^ 8) * Real.exp (2 * a ^ 2 * M₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hexp_le
          (Real.exp_pos _).le (by positivity)
    _ = (7 / 24 : ℝ) * M₁ ^ 4 * a ^ 8 * Real.exp (2 * a ^ 2 * M₁) := by ring

end PlaquetteBCHBounds


/-!
## Step 4: Hyperoctahedral `SignedPerm4` Reflection Parity Cancellation of `O(a⁵)` Densities
   and `O(a⁶)` Symanzik Remainder Bound Inside `ymExpect4D`

On every isotropic periodic 4-torus `cube4 N`, both the product Haar measure `linkHaar4D` and the
Wilson plaquette action `wilsonAction4D` are invariant under all `384` elements `g : SignedPerm4`
of the four-dimensional hyperoctahedral group `B_4 = (±1)⁴ ⋊ S₄` (`ymExpect4D_actConfIso`).

Consequently:
1. Every observable `F` that flips sign under an improper reflection or signed permutation
   `g : SignedPerm4` (`∀ U, F (actConfIso G g U) = -F U`, such as any engineering-dimension-5
   `O(a⁵)` parity-odd derivative or orientation-odd lattice artifact under `reflAxis μ`) has
   **exact zero** Wilson expectation `ymExpect4D G s β (cube4 N) F = 0` at every finite `β` and `N`.
2. Every `k`-point product of `plaqCubeCellField` is invariant under all `384` elements `g : SignedPerm4`
   inside `ymExpect4D`.
3. In any local Symanzik decomposition `F_full = F_even + a⁵ F_odd + R₆` on `carrierRange L` where
   `F_odd` is odd under some `g : SignedPerm4` and `|R₆(W)| ≤ M₆ * a⁶`, lifting along `carrierOnto L`
   annihilates the `a⁵ F_odd` term identically and bounds the `ymExpect4D` discrepancy on `G` by
   `M₆ * a⁶`!
-/

section SignedPermOddCancellationAndSymanzikExpect

private lemma ymExpect4D_neg_fun
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ -F U) = -ymExpect4D G s β N F := by
  unfold ymExpect4D
  simp_rw [mul_neg]
  rw [integral_neg, neg_div]

/-- **Exact Vanishing of `SignedPerm4`-Odd Observables in `ymExpect4D`
    (`ymExpect4D_eq_zero_of_signedPerm_odd`):**
    If `F (actConfIso G g U) = -F U` for every link configuration `U : Link4D (cube4 N) → G` under
    some `g : SignedPerm4` (in particular any single-axis reflection `reflAxis μ`), then
    `ymExpect4D G s β (cube4 N) F = 0` identically at every coupling `β` and torus size `N`. -/
theorem ymExpect4D_eq_zero_of_signedPerm_odd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : ℕ) [NeZero N] (g : SignedPerm4)
    {F : (Link4D (cube4 N) → G) → ℝ}
    (hodd : ∀ U : Link4D (cube4 N) → G, F (actConfIso G g U) = -F U) :
    ymExpect4D G s β (cube4 N) F = 0 := by
  haveI : ∀ μ : Fin 4, NeZero (cube4 N μ) := fun _ ↦ inferInstance
  have hinv : ymExpect4D G s β (cube4 N) (fun U ↦ F (actConfIso G g U)) =
      ymExpect4D G s β (cube4 N) F :=
    ymExpect4D_actConfIso G g hs_conj hs_inv β F
  have hneg : (fun U : Link4D (cube4 N) → G ↦ F (actConfIso G g U)) = fun U ↦ -F U :=
    funext hodd
  rw [hneg, ymExpect4D_neg_fun] at hinv
  linarith

/-- **384-Element `SignedPerm4` Invariance of Multi-Point `plaqCubeCellField` Correlations
    (`ymExpect4D_plaqCubeCellField_prod_actConfIso`):**
    For every `g : SignedPerm4`, coupling `β`, torus side `N`, and `k`-tuple of cell centers `xs`,
    transforming all cell centers by `actCellIso g` leaves the `k`-point `ymExpect4D` correlation of
    `plaqCubeCellField` unchanged. -/
theorem ymExpect4D_plaqCubeCellField_prod_actConfIso
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : ℕ) [NeZero N] (g : SignedPerm4) {k : ℕ} (xs : Fin k → Site4D (cube4 N)) :
    ymExpect4D G s β (cube4 N)
        (fun U ↦ ∏ i : Fin k, plaqCubeCellField s (actCellIso g (xs i)) U) =
      ymExpect4D G s β (cube4 N)
        (fun U ↦ ∏ i : Fin k, plaqCubeCellField s (xs i) U) := by
  haveI : ∀ μ : Fin 4, NeZero (cube4 N μ) := fun _ ↦ inferInstance
  have hinv : ymExpect4D G s β (cube4 N)
      (fun U ↦ ∏ i : Fin k, plaqCubeCellField s (actCellIso g (xs i)) (actConfIso G g U)) =
      ymExpect4D G s β (cube4 N)
        (fun U ↦ ∏ i : Fin k, plaqCubeCellField s (actCellIso g (xs i)) U) :=
    ymExpect4D_actConfIso G g hs_conj hs_inv β
      (fun U ↦ ∏ i : Fin k, plaqCubeCellField s (actCellIso g (xs i)) U)
  rw [← hinv]
  congr 1
  funext U
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact plaqCubeCellField_actConfIso g s hs_conj hs_inv (xs i) U

/-- **Symanzik `O(a⁵)` Odd-Parity Annihilation & `O(a⁶)` Remainder Bound in `ymExpect4D`
    (`ymExpect4D_symanzik_odd_vanishes_and_o6_bound`):**
    For any compact connected simple Lie group `L`, torus side `N` (`[NeZero N]`), coupling `β`,
    spacing `a`, and continuous `carrierRange L` observables `F_full, F_even, F_odd` with
    `F_full W = F_even W + a⁵ * F_odd W + R₆ W`, where `F_odd` is odd under some `g : SignedPerm4`
    and `|R₆ W| ≤ M₆ * a⁶`:
    1. `F_odd` has exact zero expectation both on `carrierRange L` and lifted to `G` via `carrierOnto L`;
    2. `|⟨F_full ∘ carrierOnto⟩_{G, β, N} - ⟨F_even ∘ carrierOnto⟩_{G, β, N}| ≤ M₆ * a⁶`! -/
theorem ymExpect4D_symanzik_odd_vanishes_and_o6_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β a M₆ : ℝ) (N : ℕ) [NeZero N] (g : SignedPerm4)
    {F_full F_even F_odd R₆ : (Link4D (cube4 N) → carrierRange L) → ℝ}
    (hF_full : Continuous F_full) (hF_even : Continuous F_even) (hF_odd : Continuous F_odd)
    (hdecomp : ∀ W : Link4D (cube4 N) → carrierRange L,
      F_full W = F_even W + a ^ 5 * F_odd W + R₆ W)
    (hodd : ∀ W : Link4D (cube4 N) → carrierRange L,
      F_odd (actConfIso (carrierRange L) g W) = -F_odd W)
    (hR₆ : ∀ W : Link4D (cube4 N) → carrierRange L, |R₆ W| ≤ M₆ * a ^ 6) :
    ymExpect4D (carrierRange L) (matrixPlaq L) β (cube4 N) F_odd = 0 ∧
      ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
        (fun U ↦ F_odd (fun e ↦ carrierOnto L (U e))) = 0 ∧
      |ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
          (fun U ↦ F_full (fun e ↦ carrierOnto L (U e))) -
        ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
          (fun U ↦ F_even (fun e ↦ carrierOnto L (U e)))| ≤
        M₆ * a ^ 6 := by
  haveI : ∀ μ : Fin 4, NeZero (cube4 N μ) := fun _ ↦ inferInstance
  have hs_conj : ∀ h u : carrierRange L, matrixPlaq L (h * u * h⁻¹) = matrixPlaq L u :=
    fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u
  have hs_inv : ∀ u : carrierRange L, matrixPlaq L u⁻¹ = matrixPlaq L u :=
    fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u
  have hodd_zero : ymExpect4D (carrierRange L) (matrixPlaq L) β (cube4 N) F_odd = 0 :=
    ymExpect4D_eq_zero_of_signedPerm_odd (matrixPlaq L) hs_conj hs_inv β N g hodd
  have hodd_G : ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
      (fun U ↦ F_odd (fun e ↦ carrierOnto L (U e))) = 0 := by
    rw [ymExpect4D_carrierOnto L (N := cube4 N) β hF_odd]
    exact hodd_zero
  refine ⟨hodd_zero, hodd_G, ?_⟩
  rw [ymExpect4D_carrierOnto L (N := cube4 N) β hF_full,
    ymExpect4D_carrierOnto L (N := cube4 N) β hF_even,
    ← Peristrophe.ymExpect4D_sub (continuous_matrixPlaq L) β hF_full hF_even]
  have hR₆_eq : R₆ = fun W ↦ F_full W - F_even W - a ^ 5 * F_odd W := by
    funext W
    have hd := hdecomp W
    linarith
  have hR₆_cont : Continuous R₆ := by
    rw [hR₆_eq]
    exact (hF_full.sub hF_even).sub (continuous_const.mul hF_odd)
  let F_neg : (Link4D (cube4 N) → carrierRange L) → ℝ := fun W ↦ -(a ^ 5 * F_odd W)
  have hF_neg_cont : Continuous F_neg := (continuous_const.mul hF_odd).neg
  have hsub_eq : (fun W : Link4D (cube4 N) → carrierRange L ↦ F_full W - F_even W) =
      fun W ↦ R₆ W - F_neg W := by
    funext W
    dsimp [F_neg]
    have hd := hdecomp W
    linarith
  have ha5_odd_zero :
      ymExpect4D (carrierRange L) (matrixPlaq L) β (cube4 N) F_neg = 0 :=
    ymExpect4D_eq_zero_of_signedPerm_odd (matrixPlaq L) hs_conj hs_inv β N g (F := F_neg) fun W ↦ by
      dsimp [F_neg]
      rw [hodd W]
      ring
  rw [hsub_eq,
    Peristrophe.ymExpect4D_sub (F := R₆) (H := F_neg) (continuous_matrixPlaq L) β hR₆_cont hF_neg_cont,
    ha5_odd_zero, sub_zero]
  calc |ymExpect4D (carrierRange L) (matrixPlaq L) β (cube4 N) R₆|
      ≤ ymExpect4D (carrierRange L) (matrixPlaq L) β (cube4 N) (fun _ ↦ M₆ * a ^ 6) :=
        Peristrophe.abs_ymExpect4D_le (continuous_matrixPlaq L) β R₆ continuous_const hR₆
    _ = M₆ * a ^ 6 := Peristrophe.ymExpect4D_const (continuous_matrixPlaq L) β (M₆ * a ^ 6)

/-- **Triangle-Inequality Transfer of `ymExpect4D` Bounds Across `O(a⁵)` Odd-Parity Cancellation
    (`ymExpect4D_abs_le_of_symanzik_o6`):**
    Any bound `|⟨F_even ∘ carrierOnto⟩_{G, β, N}| ≤ B₀` transfers at the same coupling `β` to
    `|⟨F_full ∘ carrierOnto⟩_{G, β, N}| ≤ B₀ + M₆ * a⁶`, annihilating the `a⁵ F_odd` term. -/
theorem ymExpect4D_abs_le_of_symanzik_o6
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β a B₀ M₆ : ℝ) (N : ℕ) [NeZero N] (g : SignedPerm4)
    {F_full F_even F_odd R₆ : (Link4D (cube4 N) → carrierRange L) → ℝ}
    (hF_full : Continuous F_full) (hF_even : Continuous F_even) (hF_odd : Continuous F_odd)
    (hdecomp : ∀ W : Link4D (cube4 N) → carrierRange L,
      F_full W = F_even W + a ^ 5 * F_odd W + R₆ W)
    (hodd : ∀ W : Link4D (cube4 N) → carrierRange L,
      F_odd (actConfIso (carrierRange L) g W) = -F_odd W)
    (hR₆ : ∀ W : Link4D (cube4 N) → carrierRange L, |R₆ W| ≤ M₆ * a ^ 6)
    (heven_bdd :
      |ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
        (fun U ↦ F_even (fun e ↦ carrierOnto L (U e)))| ≤ B₀) :
    |ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
        (fun U ↦ F_full (fun e ↦ carrierOnto L (U e)))| ≤ B₀ + M₆ * a ^ 6 := by
  have hdiff := (ymExpect4D_symanzik_odd_vanishes_and_o6_bound L β a M₆ N g
    hF_full hF_even hF_odd hdecomp hodd hR₆).2.2
  set E_full := ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
    (fun U ↦ F_full (fun e ↦ carrierOnto L (U e)))
  set E_even := ymExpect4D G L.carrier.wilsonPlaq β (cube4 N)
    (fun U ↦ F_even (fun e ↦ carrierOnto L (U e)))
  have htri := abs_add_le (E_full - E_even) E_even
  have heq : (E_full - E_even) + E_even = E_full := sub_add_cancel E_full E_even
  rw [heq] at htri
  linarith

end SignedPermOddCancellationAndSymanzikExpect

end

end Aperanton.PlaquetteBCHSymanzikExpansion4D

#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.latCurv4D_swap
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.latCurv4D_const_eq_commutator
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.latCurv4D_of_commute_eq_linCurv4D
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.latCurv4D_mem_lieTangent
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.latCurv4D_trace_and_odd_re_eq_zero
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.frobInner_skew_herm_eq_zero
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.frobNorm_add_skew_herm_sq
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.exp_sub_taylorPoly_frobNorm_le
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.unitary_exp_deviation_quartic_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaquetteHolonomy4D_bch_curv_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaqCubeCellField_bch_curv_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaquetteHolonomy4D_const_even_and_bch_o6_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaqCubeCellField_const_o4Scalar_bch_o6_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.plaquetteHolonomy4D_commuting_o8_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.ymExpect4D_eq_zero_of_signedPerm_odd
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.ymExpect4D_plaqCubeCellField_prod_actConfIso
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.ymExpect4D_symanzik_odd_vanishes_and_o6_bound
#print axioms Aperanton.PlaquetteBCHSymanzikExpansion4D.ymExpect4D_abs_le_of_symanzik_o6
