/-
  Exponential Coordinates, Curved Symmetry Volume, and the Haar Measure Jacobian in Four Dimensions
  (`Aperanton.LieExpHaarJacobian4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW FLAT GLUON COORDINATES PARAMETERIZE CURVED SYMMETRY SPACE
  =====================================================================================================

  To study subatomic particles and nuclear forces mathematically from first principles, spacetime is
  modeled at finite resolution by a four-dimensional grid of points `x` (sites) connected by directed
  nearest-neighbor segments `(x, μ)` (links) running along the four coordinate axes `μ ∈ {0, 1, 2, 3}`.
  At each site, a matter particle such as a quark carries an internal state vector in `ℂ^d` ("color"
  degrees of freedom). Because no global coordinate convention aligns internal color frames across
  separate points of spacetime, comparing states at adjacent sites requires a unitary matrix
  `U(x, μ) ∈ H ≤ U(d)` attached to each directed link — a parallel transporter, or gauge link variable,
  belonging to a compact matrix symmetry group `H`. Quantum expectations average observables over all
  possible field histories by integrating every link variable against the uniform group volume
  (`probHaar H`), the unique probability measure on `H` unchanged by multiplying all group elements on
  the left (`u ↦ a * u`) or on the right (`u ↦ u * b`).

  At very short physical distances — where the lattice stiffness `β` is large — neighboring parallel
  transports are forced into tight alignment, so quantum fluctuations concentrate in a small
  neighborhood of the identity transformation `1 ∈ H`. To calculate those short-distance fluctuations
  analytically, we need a coordinate chart that identifies a neighborhood of `1` in the curved group
  `H` with a ball around `0` in a flat vector space: the tangent Lie algebra `𝔥 = lieTangent H hClosed`
  consisting of skew-Hermitian matrices `X` (`Xᴴ = -X`) whose one-parameter subgroups `t ↦ exp(t X)`
  remain inside `H`.

  1. WHY NON-COMMUTATIVITY BENDS INFINITESIMAL STEPS (`HJ1` & `HJ2`):
     In an abelian symmetry group such as electromagnetism (`U(1)`), matrices commute (`X * Y = Y * X`),
     so `exp(X + Y) = exp(X) * exp(Y)`. A small shift `Y` in flat tangent coordinates simply multiplies
     the group element `exp(X)` on the right by `exp(Y) ≈ 1 + Y`, and flat Euclidean volume translates
     to curved group volume with zero distortion (`J(X) = 1`).

     In a non-abelian nuclear symmetry group (`SU(2)`, `SU(3)`, or any compact simple Lie group),
     `X * Y ≠ Y * X`. Differentiating `t ↦ exp(-t X) * exp(t (X + Y))` across `t ∈ [0, 1]` and applying
     the fundamental theorem of calculus yields the exact Duhamel formula (`exp_add_eq_duhamel`, `HJ1`):
       `exp(X + Y) = exp(X) + exp(X) * ∫₀¹ exp(-s X) * Y * exp(s (X + Y)) ds`,
     requiring no infinite power series. Replacing `exp(s (X + Y))` inside the integral by `exp(s X)`
     isolates the exact first-order linear differential of the exponential map (`adIntegral`):
       `Φ_X(Y) = ∫₀¹ exp(-s X) * Y * exp(s X) ds`,
     with explicit quadratic remainder (`exp_add_sub_first_order_le`, `HJ2`):
       `‖exp(-X) * exp(X + Y) - 1 - Φ_X(Y)‖_F ≤ 4 * ‖Y‖_F^2`  whenever `‖X‖_F, ‖Y‖_F ≤ 1 / 10`.

  2. PRESERVATION OF THE SYMMETRY ALGEBRA AND THE VOLUME FACTOR `J(X)` (`HJ3`):
     When `X` and `Y` belong to the tangent space `𝔥`, every intermediate rotation `exp(-s X)` lies in
     `H`, so conjugation `exp(-s X) * Y * exp(s X)` keeps the integrand inside `𝔥` (`adKer_mem`), and
     integrating over `s ∈ [0, 1]` maps `𝔥` linearly into itself (`adIntegral_mem`, `adSeriesOp`).
     Its determinant
       `haarExpJacobian X = det(Φ_X | 𝔥)`
     is the factor by which curved group multiplication distorts an infinitesimal Euclidean box `dX`
     when transported from `0` to `exp(X)`. On the Frobenius ball `‖X‖_F ≤ 1 / 10`, `Φ_X` stays within
     `5 ‖X‖_F ≤ 1 / 2` of the identity map, guaranteeing `‖Y‖_F ≤ 2 ‖Φ_X(Y)‖_F` and `J(X) ≠ 0`.

  3. POSITIVE GROUP CURVATURE SHRINKS VOLUME ELEMENTS (`HJ4`):
     On flat Euclidean space a circle of geodesic radius `θ` has circumference `2π θ`, whereas on a positively
     curved sphere its circumference shrinks to `2π sin θ < 2π θ`. Every compact non-abelian Lie group
     carries non-negative sectional curvature (`(1/4) ‖[X, Y]‖_F^2`). Because `X` is skew-Hermitian,
     conjugation by `exp(-s X)` is unitary and preserves Frobenius length, forcing `‖Φ_X(Y)‖_F ≤ ‖Y‖_F`
     and `Φ_{-X} = (Φ_X)*`. Consequently, in any Frobenius-orthonormal basis `e` of `𝔥`, the matrix
     `M(x)` of `Φ_X` satisfies `M(-x) = M(x)ᵀ`, so `Q(x) = M(x)ᵀ M(x)` is real symmetric with all
     eigenvalues in `[1/4, 1]` on `‖X‖_F ≤ 1 / 10`. This yields `0 < J(X) ≤ 1` (`haarExpJacobian_pos`,
     `haarExpJacobian_le_one`) without dividing by zero on Cartan walls.

     Expanding `Φ_X` to third order via four-fold commutator telescoping cancels all odd powers `ad_X`
     and `ad_X^3` identically inside `Q(x) = M(x)ᵀ M(x) = I + (1/12) (adMat X)^2 + O(‖X‖_F^4)`. On any
     compact connected simple Lie group `L`, Schur-Killing proportionality gives
     `Tr((adMat X)^2) = -killingRatio L * ‖X‖_F^2`, proving the universal curvature expansion
     (`log_haarExpJacobian_expansion`, `HJ4`):
       `|log J(X) + (killingRatio L / 24) * ‖X‖_F^2| ≤ C * ‖X‖_F^4`  for all `‖X‖_F ≤ 1 / 10`.

  4. BINDING THE HAAR PROBABILITY MEASURE ON ONE GROUP AND ONE LATTICE LINK (`HJ5` & `HJ6`):
     Right-multiplying `exp(X)` by a nearby element `y ∈ H` induces a coordinate map `T_y` on Euclidean
     space whose Fréchet derivative is `(Φ_{X'})⁻¹ ∘ Ad(y⁻¹) ∘ Φ_X`. Because `Ad(y⁻¹)` is orthogonal on
     `𝔥` (`|det Ad(y⁻¹)| = 1`), the Euclidean change-of-variables theorem yields
     `|det DT_y(x)| = J(x) / J(T_y x)`, making the `J`-weighted Lebesgue integral locally right-invariant.
     Combined with evenness `J(-X) = J(X)` under group inversion `exp(-X) = (exp X)⁻¹` and left
     invariance of `probHaar H`, Fubini's theorem locks the chart functional to `probHaar H` up to a
     single positive normalization constant `haarChartConst H hClosed > 0` (`probHaar_expBall_eq_integral_jacobian`,
     `HJ5`), and Fubini on the product lattice measure lifts the chart formula to any single link of a
     four-dimensional gauge configuration (`linkHaar4D_link_expBall_eq`, `HJ6`).
-/
import Aperanton.KillingBasisForceIdentity4D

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

open Filter Set Topology Matrix Finset MeasureTheory WithLp
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.Psychrotes

namespace Aperanton.LieExpHaarJacobian4D

noncomputable section

/-!
## Step 1: The Exact Duhamel Formula and First-Order Exponential Remainder (`HJ1` & `HJ2`)

When two matrices `X` and `Y` do not commute, `exp(X + Y)` differs from `exp(X) * exp(Y)`. To track
the exact effect of adding `Y` to `X` without expanding infinite power series, we interpolate between
`X` and `X + Y` via `t ↦ exp(-t X) * exp(t (X + Y))` for `t ∈ [0, 1]`. Its derivative at time `s` is
`duhamelKer X Y s = exp(-s X) * Y * exp(s (X + Y))`, so integrating from `0` to `1` and multiplying on
the left by `exp(X)` yields the exact Duhamel identity (`exp_add_eq_duhamel`). Freezing the right factor
at `exp(s X)` extracts the linear map `adIntegral X Y = ∫₀¹ exp(-s X) * Y * exp(s X) ds` with a
sharp `4 ‖Y‖_F^2` quadratic remainder on the Frobenius ball of radius `1 / 10` (`exp_add_sub_first_order_le`).
-/

section Duhamel

open scoped Matrix.Norms.Frobenius

variable {d : ℕ}

/-- The integrand of the exact Duhamel formula: `exp(-s X) * Y * exp(s (X + Y))`. -/
def duhamelKer (X Y : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • (X + Y))

/-- The integrand of the linearized exponential differential `Φ_X`: `exp(-s X) * Y * exp(s X)`. -/
def adKer (X Y : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  NormedSpace.exp (s • (-X)) * Y * NormedSpace.exp (s • X)

theorem continuous_exp_smul (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt

theorem continuous_duhamelKer (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (duhamelKer X Y) := by
  unfold duhamelKer
  exact ((continuous_exp_smul (-X)).mul continuous_const).mul (continuous_exp_smul (X + Y))

theorem continuous_adKer (X Y : Matrix (Fin d) (Fin d) ℂ) : Continuous (adKer X Y) := by
  unfold adKer
  exact ((continuous_exp_smul (-X)).mul continuous_const).mul (continuous_exp_smul X)

theorem exp_mul_exp_neg (X : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- `t ↦ exp(-t X) * exp(t (X + Y))` has derivative `exp(-s X) * Y * exp(s (X + Y))` at `t = s`. -/
theorem hasDerivAt_exp_neg_mul_exp (X Y : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (X + Y)))
      (duhamelKer X Y s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-X)))
      (NormedSpace.exp (s • (-X)) * (-X)) s := hasDerivAt_exp_smul_const (-X) s
  have h2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (X + Y)))
      ((X + Y) * NormedSpace.exp (s • (X + Y))) s := hasDerivAt_exp_smul_const' (X + Y) s
  have h := h1.mul h2
  have hval : NormedSpace.exp (s • (-X)) * (-X) * NormedSpace.exp (s • (X + Y)) +
      NormedSpace.exp (s • (-X)) * ((X + Y) * NormedSpace.exp (s • (X + Y))) =
      duhamelKer X Y s := by
    unfold duhamelKer
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    abel
  exact h.congr_deriv hval

/-- `exp(-X) * exp(X + Y) - 1` equals the `[0, 1]` integral of `duhamelKer X Y`. -/
theorem exp_neg_mul_exp_add_sub_one (X Y : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp (X + Y) - 1 =
      ∫ s in (0 : ℝ)..1, duhamelKer X Y s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • (X + Y)))
    (f' := duhamelKer X Y) (a := 0) (b := 1)
    (fun s _ ↦ hasDerivAt_exp_neg_mul_exp X Y s)
    ((continuous_duhamelKer X Y).intervalIntegrable 0 1)
  rw [h]
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, mul_one]

/-- **`HJ1` (`exp_add_eq_duhamel`):** Exact Duhamel integral identity for all `d × d` complex matrices:
    `exp(X + Y) = exp(X) + exp(X) * ∫₀¹ exp(-s X) * Y * exp(s (X + Y)) ds`. -/
theorem exp_add_eq_duhamel (X Y : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X +
      NormedSpace.exp X * ∫ s in (0 : ℝ)..1, duhamelKer X Y s := by
  rw [← exp_neg_mul_exp_add_sub_one X Y, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    exp_mul_exp_neg X, Matrix.one_mul]
  abel

/-- The first-order exponential differential map `Φ_X(Y) = ∫₀¹ exp(-s X) * Y * exp(s X) ds`. -/
def adIntegral (X Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∫ s in (0 : ℝ)..1, adKer X Y s

theorem frobNorm_exp_sub_one_le {A : Matrix (Fin d) (Fin d) ℂ} (hA : frobNorm A ≤ 1 / 2) :
    frobNorm (NormedSpace.exp A - 1) ≤ 2 * frobNorm A := by
  have h := exp_sub_exp_sub_linear_bound A 0
  simp only [NormedSpace.exp_zero, sub_zero, frobNorm_zero, add_zero] at h
  have hexp : Real.exp (frobNorm A) ≤ 2 := exp_le_two_of_le_half hA
  have hA0 := frobNorm_nonneg A
  have hsplit : NormedSpace.exp A - 1 = (NormedSpace.exp A - 1 - A) + A := by abel
  have htri : frobNorm (NormedSpace.exp A - 1) ≤
      frobNorm (NormedSpace.exp A - 1 - A) + frobNorm A := by
    have h0 := frobNorm_add_le (NormedSpace.exp A - 1 - A) A
    rwa [← hsplit] at h0
  have h2 : frobNorm A * Real.exp (frobNorm A) * frobNorm A ≤ frobNorm A := by
    have h3 : frobNorm A * Real.exp (frobNorm A) ≤ 1 := by nlinarith [Real.exp_pos (frobNorm A)]
    nlinarith
  linarith

theorem frobNorm_exp_sub_exp_le {A B : Matrix (Fin d) (Fin d) ℂ}
    (hAB : frobNorm A + frobNorm B ≤ 1 / 2) :
    frobNorm (NormedSpace.exp A - NormedSpace.exp B) ≤ 2 * frobNorm (A - B) := by
  have h := exp_sub_exp_sub_linear_bound A B
  have hexp : Real.exp (frobNorm A + frobNorm B) ≤ 2 := exp_le_two_of_le_half hAB
  have hA0 := frobNorm_nonneg A
  have hB0 := frobNorm_nonneg B
  have hD0 := frobNorm_nonneg (A - B)
  have hsplit : NormedSpace.exp A - NormedSpace.exp B =
      (NormedSpace.exp A - NormedSpace.exp B - (A - B)) + (A - B) := by abel
  have htri : frobNorm (NormedSpace.exp A - NormedSpace.exp B) ≤
      frobNorm (NormedSpace.exp A - NormedSpace.exp B - (A - B)) + frobNorm (A - B) := by
    have h0 := frobNorm_add_le (NormedSpace.exp A - NormedSpace.exp B - (A - B)) (A - B)
    rwa [← hsplit] at h0
  have h2 : (frobNorm A + frobNorm B) * Real.exp (frobNorm A + frobNorm B) * frobNorm (A - B) ≤
      frobNorm (A - B) := by
    have h3 : (frobNorm A + frobNorm B) * Real.exp (frobNorm A + frobNorm B) ≤ 1 := by
      nlinarith [Real.exp_pos (frobNorm A + frobNorm B)]
    nlinarith
  linarith

/-- Integral form of the first-order exponential remainder `exp(-X) * exp(X + Y) - 1 - Φ_X(Y)`. -/
theorem exp_add_sub_first_order_eq (X Y : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp (X + Y) - 1 - adIntegral X Y =
      ∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (-X)) * Y *
        (NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • X)) := by
  rw [exp_neg_mul_exp_add_sub_one X Y]
  unfold adIntegral
  rw [← intervalIntegral.integral_sub ((continuous_duhamelKer X Y).intervalIntegrable 0 1)
    ((continuous_adKer X Y).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [duhamelKer, adKer, Matrix.mul_sub]

/-- **`HJ2` (`exp_add_sub_first_order_le`):** First-order expansion of the matrix exponential at `X`
    with explicit quadratic remainder: for `frobNorm X ≤ 1 / 10` and `frobNorm Y ≤ 1 / 10`,
    `frobNorm (exp(-X) * exp(X + Y) - 1 - adIntegral X Y) ≤ 4 * frobNorm Y ^ 2`. -/
theorem exp_add_sub_first_order_le {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : frobNorm X ≤ 1 / 10) (hY : frobNorm Y ≤ 1 / 10) :
    frobNorm (NormedSpace.exp (-X) * NormedSpace.exp (X + Y) - 1 - adIntegral X Y) ≤
      4 * frobNorm Y ^ 2 := by
  rw [exp_add_sub_first_order_eq X Y, frobNorm_eq_frob]
  have hX0 := frobNorm_nonneg X
  have hY0 := frobNorm_nonneg Y
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp (s • (-X)) * Y *
        (NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • X))‖ ≤ 4 * frobNorm Y ^ 2 := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [← frobNorm_eq_frob]
    have hsabs : |s| ≤ 1 := by rw [abs_of_pos hs0]; exact hs1
    have hsabs0 : 0 ≤ |s| := abs_nonneg s
    have hsX : frobNorm (s • (-X)) ≤ 1 / 10 := by
      rw [frobNorm_smul, frobNorm_neg]
      nlinarith
    have hsX' : frobNorm (s • X) ≤ 1 / 10 := by
      rw [frobNorm_smul]
      nlinarith
    have hXY : frobNorm (X + Y) ≤ 2 / 10 := (frobNorm_add_le X Y).trans (by linarith)
    have hsXY : frobNorm (s • (X + Y)) ≤ 2 / 10 := by
      rw [frobNorm_smul]
      nlinarith [frobNorm_nonneg (X + Y)]
    have hE1 : frobNorm (NormedSpace.exp (s • (-X)) * Y) ≤ 2 * frobNorm Y := by
      have h1 := frobNorm_exp_sub_one_le (A := s • (-X)) (by linarith)
      have hsplit : NormedSpace.exp (s • (-X)) * Y =
          Y + (NormedSpace.exp (s • (-X)) - 1) * Y := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        abel
      have h2 := frobNorm_mul_le (NormedSpace.exp (s • (-X)) - 1) Y
      have h3 := frobNorm_add_le Y ((NormedSpace.exp (s • (-X)) - 1) * Y)
      rw [hsplit]
      nlinarith [frobNorm_nonneg (NormedSpace.exp (s • (-X)) - 1)]
    have hD : frobNorm (NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • X)) ≤
        2 * frobNorm Y := by
      have h2 := frobNorm_exp_sub_exp_le (A := s • (X + Y)) (B := s • X) (by linarith)
      have hdiff : s • (X + Y) - s • X = s • Y := by
        rw [smul_add]
        abel
      rw [hdiff, frobNorm_smul] at h2
      nlinarith
    have hmul := frobNorm_mul_le (NormedSpace.exp (s • (-X)) * Y)
      (NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • X))
    have hE0 := frobNorm_nonneg (NormedSpace.exp (s • (-X)) * Y)
    have hD0 := frobNorm_nonneg (NormedSpace.exp (s • (X + Y)) - NormedSpace.exp (s • X))
    nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h
  exact h

theorem adKer_add (X Y Z : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    adKer X (Y + Z) s = adKer X Y s + adKer X Z s := by
  unfold adKer
  rw [Matrix.mul_add, Matrix.add_mul]

theorem adKer_smul (X : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (Y : Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ) : adKer X (c • Y) s = c • adKer X Y s := by
  unfold adKer
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem adIntegral_add (X Y Z : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral X (Y + Z) = adIntegral X Y + adIntegral X Z := by
  unfold adIntegral
  rw [← intervalIntegral.integral_add ((continuous_adKer X Y).intervalIntegrable 0 1)
    ((continuous_adKer X Z).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun s _ ↦ adKer_add X Y Z s

theorem adIntegral_smul (X : Matrix (Fin d) (Fin d) ℂ) (c : ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) : adIntegral X (c • Y) = c • adIntegral X Y := by
  unfold adIntegral
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun s _ ↦ adKer_smul X c Y s

/-- Fundamental theorem of calculus evaluation of `adIntegral X Y` from an antiderivative of `adKer X Y`. -/
theorem adIntegral_eq_of_hasDerivAt (X Y : Matrix (Fin d) (Fin d) ℂ)
    (F : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hF : ∀ s : ℝ, HasDerivAt F (adKer X Y s) s) :
    adIntegral X Y = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    ((continuous_adKer X Y).intervalIntegrable 0 1)

@[simp]
theorem adIntegral_zero_left (Y : Matrix (Fin d) (Fin d) ℂ) :
    adIntegral 0 Y = Y := by
  unfold adIntegral adKer
  have hker : ∀ s : ℝ, NormedSpace.exp (s • (-(0 : Matrix (Fin d) (Fin d) ℂ))) * Y *
      NormedSpace.exp (s • (0 : Matrix (Fin d) (Fin d) ℂ)) = Y := fun s ↦ by
    simp
  simp_rw [hker]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-- Proximity of `Φ_X` to the identity: `frobNorm (adIntegral X Y - Y) ≤ 5 * frobNorm X * frobNorm Y`
    whenever `frobNorm X ≤ 1 / 10`. -/
theorem frobNorm_adIntegral_sub_le {X : Matrix (Fin d) (Fin d) ℂ} (hX : frobNorm X ≤ 1 / 10)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adIntegral X Y - Y) ≤ 5 * frobNorm X * frobNorm Y := by
  have hconst : (∫ _s in (0 : ℝ)..1, Y) = Y := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have heq : adIntegral X Y - Y = ∫ s in (0 : ℝ)..1, (adKer X Y s - Y) := by
    unfold adIntegral
    rw [intervalIntegral.integral_sub ((continuous_adKer X Y).intervalIntegrable 0 1)
      intervalIntegrable_const, hconst]
  rw [heq, frobNorm_eq_frob]
  have hX0 := frobNorm_nonneg X
  have hY0 := frobNorm_nonneg Y
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - Y‖ ≤ 5 * frobNorm X * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [← frobNorm_eq_frob]
    have hsabs : |s| ≤ 1 := by rw [abs_of_pos hs0]; exact hs1
    have hsabs0 : 0 ≤ |s| := abs_nonneg s
    have hn1 : frobNorm (s • (-X)) ≤ frobNorm X := by
      rw [frobNorm_smul, frobNorm_neg]
      nlinarith
    have hn3 : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul]
      nlinarith
    have hE1 := frobNorm_exp_sub_one_le (A := s • (-X)) (by linarith)
    have hE3 := frobNorm_exp_sub_one_le (A := s • X) (by linarith)
    have ha : frobNorm (NormedSpace.exp (s • (-X)) - 1) ≤ 2 * frobNorm X := by linarith
    have hc : frobNorm (NormedSpace.exp (s • X) - 1) ≤ 2 * frobNorm X := by linarith
    have hc0 := frobNorm_nonneg (NormedSpace.exp (s • X) - 1)
    have hsplit : adKer X Y s - Y =
        (NormedSpace.exp (s • (-X)) - 1) * Y + Y * (NormedSpace.exp (s • X) - 1) +
          (NormedSpace.exp (s • (-X)) - 1) * Y * (NormedSpace.exp (s • X) - 1) := by
      unfold adKer
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have h1 : frobNorm ((NormedSpace.exp (s • (-X)) - 1) * Y) ≤
        2 * frobNorm X * frobNorm Y :=
      (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha hY0)
    have h2 : frobNorm (Y * (NormedSpace.exp (s • X) - 1)) ≤ 2 * frobNorm X * frobNorm Y := by
      have h := (frobNorm_mul_le Y (NormedSpace.exp (s • X) - 1)).trans
        (mul_le_mul_of_nonneg_left hc hY0)
      linarith
    have h3 : frobNorm ((NormedSpace.exp (s • (-X)) - 1) * Y *
        (NormedSpace.exp (s • X) - 1)) ≤ frobNorm X * frobNorm Y := by
      have hmul := frobNorm_mul_le ((NormedSpace.exp (s • (-X)) - 1) * Y)
        (NormedSpace.exp (s • X) - 1)
      have h10 : frobNorm ((NormedSpace.exp (s • (-X)) - 1) * Y) *
          frobNorm (NormedSpace.exp (s • X) - 1) ≤
          (2 * frobNorm X * frobNorm Y) * (2 * frobNorm X) :=
        mul_le_mul h1 hc hc0 (by positivity)
      have hXY0 : 0 ≤ frobNorm X * frobNorm Y := mul_nonneg hX0 hY0
      nlinarith [mul_nonneg hXY0 (by linarith : (0 : ℝ) ≤ 1 - 4 * frobNorm X)]
    rw [hsplit]
    have t1 := frobNorm_add_le
      ((NormedSpace.exp (s • (-X)) - 1) * Y + Y * (NormedSpace.exp (s • X) - 1))
      ((NormedSpace.exp (s • (-X)) - 1) * Y * (NormedSpace.exp (s • X) - 1))
    have t2 := frobNorm_add_le ((NormedSpace.exp (s • (-X)) - 1) * Y)
      (Y * (NormedSpace.exp (s • X) - 1))
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h
  exact h

/-- When `X` is skew-Hermitian, `exp(±s X)` are unitary, so `adKer X Y s` preserves `frobNorm Y`. -/
theorem frobNorm_adKer_of_skew {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    frobNorm (adKer X Y s) = frobNorm Y := by
  unfold adKer
  have hnX : (-X)ᴴ = -(-X) := by rw [Matrix.conjTranspose_neg, hX, neg_neg]
  let u₁ := expUnitary (s • (-X)) (skew_real_smul s hnX)
  let u₂ := expUnitary (s • X) (skew_real_smul s hX)
  change frobNorm (u₁.1 * Y * u₂.1) = frobNorm Y
  rw [frobNorm_unitary_mul_right, frobNorm_unitary_mul_left]

/-- Non-expansion of `Φ_X` for skew-Hermitian `X`: averaging unitary rotations cannot stretch norms. -/
theorem frobNorm_adIntegral_le_of_skew {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adIntegral X Y) ≤ frobNorm Y := by
  unfold adIntegral
  rw [frobNorm_eq_frob]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖adKer X Y s‖ ≤ frobNorm Y := fun s _ ↦ by
    rw [← frobNorm_eq_frob, frobNorm_adKer_of_skew hX Y s]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h
  exact h

/-- Continuity of `X ↦ adIntegral X Y` for fixed `Y`. -/
theorem continuous_adIntegral_left (Y : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun X : Matrix (Fin d) (Fin d) ℂ ↦ adIntegral X Y := by
  rw [continuous_iff_continuousAt]
  intro X₀
  apply tendsto_matrix_of_tendsto_frobNorm
  have hlip_exp : ∀ (A B : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (NormedSpace.exp A - NormedSpace.exp B) ≤
        (1 + (frobNorm A + frobNorm B) * Real.exp (frobNorm A + frobNorm B)) * frobNorm (A - B) := by
    intro A B
    have hsplit : NormedSpace.exp A - NormedSpace.exp B =
        (A - B) + (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by abel
    rw [hsplit]
    have h1 := frobNorm_add_le (A - B) (NormedSpace.exp A - NormedSpace.exp B - (A - B))
    have h2 := exp_sub_exp_sub_linear_bound A B
    linarith
  have hnorm_exp : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      frobNorm (NormedSpace.exp A) ≤ frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
        frobNorm A * (1 + frobNorm A * Real.exp (frobNorm A)) := by
    intro A
    have hsplit : NormedSpace.exp A = 1 + (NormedSpace.exp A - 1) := by abel
    rw [hsplit]
    have h1 := frobNorm_add_le (1 : Matrix (Fin d) (Fin d) ℂ) (NormedSpace.exp A - 1)
    have h2 := exp_sub_one_bound A
    linarith
  let K : Matrix (Fin d) (Fin d) ℂ → ℝ := fun X ↦
    (1 + (frobNorm X + frobNorm X₀) * Real.exp (frobNorm X + frobNorm X₀)) * frobNorm Y *
      (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
        frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)) +
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
        frobNorm X₀ * (1 + frobNorm X₀ * Real.exp (frobNorm X₀)))
  have hK_cont : Continuous K := by
    dsimp [K]
    exact (((continuous_const.add ((continuous_frobNorm.add continuous_const).mul
      (Real.continuous_exp.comp (continuous_frobNorm.add continuous_const)))).mul continuous_const).mul
      ((((continuous_const.add (continuous_frobNorm.mul (continuous_const.add
        (continuous_frobNorm.mul (Real.continuous_exp.comp continuous_frobNorm))))).add
        continuous_const).add continuous_const)))
  have hupper : Tendsto (fun X : Matrix (Fin d) (Fin d) ℂ ↦ K X * frobNorm (X - X₀))
      (𝓝 X₀) (𝓝 0) := by
    have h0 := tendsto_frobNorm_of_tendsto_matrix (tendsto_id (x := 𝓝 X₀))
    simpa using (hK_cont.tendsto X₀).mul h0
  refine squeeze_zero (fun _ ↦ frobNorm_nonneg _) (fun X ↦ ?_) hupper
  have heq : adIntegral X Y - adIntegral X₀ Y =
      ∫ s in (0 : ℝ)..1, (adKer X Y s - adKer X₀ Y s) := by
    unfold adIntegral
    exact (intervalIntegral.integral_sub ((continuous_adKer X Y).intervalIntegrable 0 1)
      ((continuous_adKer X₀ Y).intervalIntegrable 0 1)).symm
  rw [heq, frobNorm_eq_frob]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - adKer X₀ Y s‖ ≤ K X * frobNorm (X - X₀) := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [← frobNorm_eq_frob]
    have hs_nn : 0 ≤ s := hs0.le
    have hsplit : adKer X Y s - adKer X₀ Y s =
        (NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) * Y * NormedSpace.exp (s • X) +
          NormedSpace.exp (s • (-X₀)) * Y * (NormedSpace.exp (s • X) - NormedSpace.exp (s • X₀)) := by
      unfold adKer
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have hsX : frobNorm (s • X) ≤ frobNorm X := by
      rw [frobNorm_smul, abs_of_nonneg hs_nn]
      exact mul_le_of_le_one_left (frobNorm_nonneg X) hs1
    have hsX₀ : frobNorm (s • X₀) ≤ frobNorm X₀ := by
      rw [frobNorm_smul, abs_of_nonneg hs_nn]
      exact mul_le_of_le_one_left (frobNorm_nonneg X₀) hs1
    have hsnX : frobNorm (s • (-X)) ≤ frobNorm X := by rw [smul_neg, frobNorm_neg]; exact hsX
    have hsnX₀ : frobNorm (s • (-X₀)) ≤ frobNorm X₀ := by rw [smul_neg, frobNorm_neg]; exact hsX₀
    set Lfac : ℝ := 1 + (frobNorm X + frobNorm X₀) * Real.exp (frobNorm X + frobNorm X₀)
    have hLfac_nn : 0 ≤ Lfac := by
      dsimp [Lfac]
      exact add_nonneg zero_le_one (mul_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
        (Real.exp_pos _).le)
    have hd1 : frobNorm (NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) ≤
        Lfac * frobNorm (X - X₀) := by
      have h1 := hlip_exp (s • (-X)) (s • (-X₀))
      have hsub : frobNorm (s • (-X) - s • (-X₀)) ≤ frobNorm (X - X₀) := by
        have he : s • (-X) - s • (-X₀) = -(s • (X - X₀)) := by
          rw [smul_neg, smul_neg, smul_sub]; abel
        rw [he, frobNorm_neg, frobNorm_smul, abs_of_nonneg hs_nn]
        exact mul_le_of_le_one_left (frobNorm_nonneg _) hs1
      have hmon : 1 + (frobNorm (s • (-X)) + frobNorm (s • (-X₀))) *
            Real.exp (frobNorm (s • (-X)) + frobNorm (s • (-X₀))) ≤ Lfac := by
        dsimp [Lfac]
        have hsum : frobNorm (s • (-X)) + frobNorm (s • (-X₀)) ≤ frobNorm X + frobNorm X₀ :=
          add_le_add hsnX hsnX₀
        exact add_le_add_right (mul_le_mul hsum (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))) 1
      exact h1.trans (mul_le_mul hmon hsub (frobNorm_nonneg _) hLfac_nn)
    have hd2 : frobNorm (NormedSpace.exp (s • X) - NormedSpace.exp (s • X₀)) ≤
        Lfac * frobNorm (X - X₀) := by
      have h1 := hlip_exp (s • X) (s • X₀)
      have hsub : frobNorm (s • X - s • X₀) ≤ frobNorm (X - X₀) := by
        rw [← smul_sub, frobNorm_smul, abs_of_nonneg hs_nn]
        exact mul_le_of_le_one_left (frobNorm_nonneg _) hs1
      have hmon : 1 + (frobNorm (s • X) + frobNorm (s • X₀)) *
            Real.exp (frobNorm (s • X) + frobNorm (s • X₀)) ≤ Lfac := by
        dsimp [Lfac]
        have hsum : frobNorm (s • X) + frobNorm (s • X₀) ≤ frobNorm X + frobNorm X₀ :=
          add_le_add hsX hsX₀
        exact add_le_add_right (mul_le_mul hsum (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le
          (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))) 1
      exact h1.trans (mul_le_mul hmon hsub (frobNorm_nonneg _) hLfac_nn)
    have hb1 : frobNorm (NormedSpace.exp (s • X)) ≤
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)) := by
      refine (hnorm_exp (s • X)).trans (add_le_add_right ?_ _)
      exact mul_le_mul hsX (add_le_add_right
        (mul_le_mul hsX (Real.exp_le_exp.mpr hsX) (Real.exp_pos _).le (frobNorm_nonneg X)) 1)
        (add_nonneg zero_le_one (mul_nonneg (frobNorm_nonneg _) (Real.exp_pos _).le))
        (frobNorm_nonneg X)
    have hb2 : frobNorm (NormedSpace.exp (s • (-X₀))) ≤
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          frobNorm X₀ * (1 + frobNorm X₀ * Real.exp (frobNorm X₀)) := by
      refine (hnorm_exp (s • (-X₀))).trans (add_le_add_right ?_ _)
      exact mul_le_mul hsnX₀ (add_le_add_right
        (mul_le_mul hsnX₀ (Real.exp_le_exp.mpr hsnX₀) (Real.exp_pos _).le (frobNorm_nonneg X₀)) 1)
        (add_nonneg zero_le_one (mul_nonneg (frobNorm_nonneg _) (Real.exp_pos _).le))
        (frobNorm_nonneg X₀)
    have hterm1 : frobNorm ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) * Y *
        NormedSpace.exp (s • X)) ≤
        (Lfac * frobNorm Y * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          frobNorm X * (1 + frobNorm X * Real.exp (frobNorm X)))) * frobNorm (X - X₀) := by
      have hm1 := frobNorm_mul_le
        ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) * Y) (NormedSpace.exp (s • X))
      have hm2 := frobNorm_mul_le (NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) Y
      have hp1 : frobNorm ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) * Y) ≤
          Lfac * frobNorm (X - X₀) * frobNorm Y :=
        hm2.trans (mul_le_mul_of_nonneg_right hd1 (frobNorm_nonneg Y))
      have hp2 := hm1.trans (mul_le_mul hp1 hb1 (frobNorm_nonneg _)
        (mul_nonneg (mul_nonneg hLfac_nn (frobNorm_nonneg _)) (frobNorm_nonneg Y)))
      linarith
    have hterm2 : frobNorm (NormedSpace.exp (s • (-X₀)) * Y *
        (NormedSpace.exp (s • X) - NormedSpace.exp (s • X₀))) ≤
        (Lfac * frobNorm Y * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          frobNorm X₀ * (1 + frobNorm X₀ * Real.exp (frobNorm X₀)))) * frobNorm (X - X₀) := by
      have hm1 := frobNorm_mul_le (NormedSpace.exp (s • (-X₀)) * Y)
        (NormedSpace.exp (s • X) - NormedSpace.exp (s • X₀))
      have hm2 := frobNorm_mul_le (NormedSpace.exp (s • (-X₀))) Y
      have hp1 : frobNorm (NormedSpace.exp (s • (-X₀)) * Y) ≤
          (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
            frobNorm X₀ * (1 + frobNorm X₀ * Real.exp (frobNorm X₀))) * frobNorm Y :=
        hm2.trans (mul_le_mul_of_nonneg_right hb2 (frobNorm_nonneg Y))
      have hp2 := hm1.trans (mul_le_mul hp1 hd2 (frobNorm_nonneg _)
        (mul_nonneg (add_nonneg (frobNorm_nonneg _)
          (mul_nonneg (frobNorm_nonneg _) (add_nonneg zero_le_one
            (mul_nonneg (frobNorm_nonneg _) (Real.exp_pos _).le)))) (frobNorm_nonneg Y)))
      linarith
    rw [hsplit]
    have htri := frobNorm_add_le
      ((NormedSpace.exp (s • (-X)) - NormedSpace.exp (s • (-X₀))) * Y * NormedSpace.exp (s • X))
      (NormedSpace.exp (s • (-X₀)) * Y * (NormedSpace.exp (s • X) - NormedSpace.exp (s • X₀)))
    dsimp [K, Lfac] at hterm1 hterm2 ⊢
    linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_one, mul_one] at h
  exact h

end Duhamel

/-!
## Step 2: Restricting `Φ_X` to the Symmetry Algebra, Chart Translation, and Inversion (`HJ3`)

For any closed matrix subgroup `H ≤ U(d)` with tangent Lie algebra `𝔥 = lieTangent H hClosed`,
conjugating `Y ∈ 𝔥` by `exp(-s X) ∈ H` leaves the result inside `𝔥`, so `Φ_X` restricts to an
endomorphism `adSeriesOp X : 𝔥 →ₗ[ℝ] 𝔥` (`HJ3`). Its determinant `haarExpJacobian X` is non-zero
throughout `frobNorm X.1 ≤ 1 / 10`. Right-multiplying `exp(X)` by a unitary `y` intertwines `Φ_X`
and `Φ_{X'}` to first order (`adIntegral_translate_le`), while reversing `X ↦ -X` takes the Frobenius
adjoint of `Φ_X` (`frobInner_adIntegral_neg`), making the coordinate matrix satisfy
`jacMat e (-x) = (jacMat e x)ᵀ` and forcing `det(jacMat e (-x)) = det(jacMat e x)` (`det_jacMat_neg`).
-/

section Tangent

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}

/-- The integrand of `Φ_X(Y)` remains inside `lieTangent H hClosed` at every `s ∈ ℝ`. -/
theorem adKer_mem {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed)
    (hY : Y ∈ lieTangent H hClosed) (s : ℝ) : adKer X Y s ∈ lieTangent H hClosed := by
  have hnX : -X ∈ lieTangent H hClosed := (lieTangent H hClosed).neg_mem hX
  have hmem := lieTangent_ad_mem (lieTangent_exp_mem hnX s) hY
  have hstar : (NormedSpace.exp (s • (-X)))ᴴ = NormedSpace.exp (s • X) := by
    rw [← Matrix.exp_conjTranspose, skew_real_smul s hnX.1, smul_neg, neg_neg]
  simp only [expUnitary_val] at hmem
  rw [hstar] at hmem
  exact hmem

/-- **`HJ3` (`adSeriesOp_mem` / `adIntegral_mem`):** `Φ_X` maps `lieTangent H hClosed` into itself. -/
theorem adIntegral_mem {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed)
    (hY : Y ∈ lieTangent H hClosed) : adIntegral X Y ∈ lieTangent H hClosed := by
  unfold adIntegral
  rw [intervalIntegral.integral_of_le zero_le_one]
  haveI hprob : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; simp⟩
  exact Convex.integral_mem (lieTangent H hClosed).convex (isClosed_lieTangent H hClosed)
    (Filter.Eventually.of_forall fun s ↦ adKer_mem hX hY s)
    (continuous_adKer X Y).integrableOn_Ioc

alias adSeriesOp_mem := adIntegral_mem

/-- **`HJ3` (`adSeriesOp`):** The linear differential map `Φ_X` restricted to `lieTangent H hClosed`. -/
def adSeriesOp (X : lieTangent H hClosed) :
    lieTangent H hClosed →ₗ[ℝ] lieTangent H hClosed where
  toFun Y := ⟨adIntegral X.1 Y.1, adIntegral_mem X.2 Y.2⟩
  map_add' Y Z := Subtype.ext (adIntegral_add X.1 Y.1 Z.1)
  map_smul' c Y := Subtype.ext (adIntegral_smul X.1 c Y.1)

theorem adSeriesOp_apply (X Y : lieTangent H hClosed) :
    ((adSeriesOp X Y : lieTangent H hClosed) : Matrix (Fin d) (Fin d) ℂ) =
      adIntegral X.1 Y.1 := rfl

@[simp]
theorem adSeriesOp_zero :
    adSeriesOp (0 : lieTangent H hClosed) = LinearMap.id := by
  ext Y i j
  change adIntegral (0 : Matrix (Fin d) (Fin d) ℂ) Y.1 i j = Y.1 i j
  rw [adIntegral_zero_left]

/-- **`HJ3` (`haarExpJacobian`):** The exponential-coordinate volume factor `J(X) = det(Φ_X | 𝔥)`. -/
def haarExpJacobian (X : lieTangent H hClosed) : ℝ :=
  LinearMap.det (adSeriesOp X)

@[simp]
theorem haarExpJacobian_zero :
    haarExpJacobian (0 : lieTangent H hClosed) = 1 := by
  unfold haarExpJacobian
  rw [adSeriesOp_zero, LinearMap.det_id]

/-- Coercive lower bound on `Φ_X`: `frobNorm Y.1 ≤ 2 * frobNorm (adSeriesOp X Y).1` on `frobNorm X.1 ≤ 1 / 10`. -/
theorem frobNorm_le_two_mul_adSeriesOp {X : lieTangent H hClosed}
    (hX : frobNorm X.1 ≤ 1 / 10) (Y : lieTangent H hClosed) :
    frobNorm Y.1 ≤ 2 * frobNorm (adSeriesOp X Y).1 := by
  have h := frobNorm_adIntegral_sub_le hX Y.1
  have hX0 := frobNorm_nonneg X.1
  have hY0 := frobNorm_nonneg Y.1
  have hsplit : Y.1 = adIntegral X.1 Y.1 - (adIntegral X.1 Y.1 - Y.1) := by abel
  have htri : frobNorm Y.1 ≤ frobNorm (adIntegral X.1 Y.1) +
      frobNorm (adIntegral X.1 Y.1 - Y.1) := by
    have h0 := frobNorm_sub_le (adIntegral X.1 Y.1) (adIntegral X.1 Y.1 - Y.1)
    rwa [← hsplit] at h0
  rw [adSeriesOp_apply]
  nlinarith

theorem haarExpJacobian_ne_zero {X : lieTangent H hClosed} (hX : frobNorm X.1 ≤ 1 / 10) :
    haarExpJacobian X ≠ 0 := by
  have hker : LinearMap.ker (adSeriesOp X) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro Y hY
    have h := frobNorm_le_two_mul_adSeriesOp hX Y
    rw [hY] at h
    have hz : frobNorm ((0 : lieTangent H hClosed) : Matrix (Fin d) (Fin d) ℂ) = 0 :=
      frobNorm_zero
    rw [hz, mul_zero] at h
    exact Subtype.ext (frobNorm_eq_zero.mp (le_antisymm h (frobNorm_nonneg _)))
  intro h0
  exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' hker

end Tangent

section TranslationAndSymmetry

open scoped Matrix.Norms.Frobenius

variable {d : ℕ}

theorem unitary_mul_conjTranspose (y : Matrix.unitaryGroup (Fin d) ℂ) : y.1 * y.1ᴴ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp y.2
  rwa [Matrix.star_eq_conjTranspose] at h

/-- Unitary conjugation `A ↦ yᴴ * A * y` preserves `frobNorm`. -/
theorem frobNorm_conj_unitary (y : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) : frobNorm (y.1ᴴ * A * y.1) = frobNorm A := by
  have h := frobInner_unitary_conj y (y.1ᴴ * A * y.1) (y.1ᴴ * A * y.1)
  have hy := unitary_mul_conjTranspose y
  have hback : y.1 * (y.1ᴴ * A * y.1) * y.1ᴴ = A := by
    calc y.1 * (y.1ᴴ * A * y.1) * y.1ᴴ = (y.1 * y.1ᴴ) * A * (y.1 * y.1ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hy, Matrix.one_mul, Matrix.mul_one]
  rw [hback] at h
  unfold frobNorm
  rw [h]

/-- Right-translation intertwining in exponential coordinates to first order: if `exp X' = exp X * y`
    and `exp(X' + h') = exp(X + h) * y` on the ball of radius `1 / 10`, then
    `frobNorm (adIntegral X' h' - yᴴ * adIntegral X h * y) ≤ 4 * frobNorm h ^ 2 + 4 * frobNorm h' ^ 2`. -/
theorem adIntegral_translate_le {X X' h h' : Matrix (Fin d) (Fin d) ℂ}
    (y : Matrix.unitaryGroup (Fin d) ℂ)
    (hX : frobNorm X ≤ 1 / 10) (hh : frobNorm h ≤ 1 / 10)
    (hX' : frobNorm X' ≤ 1 / 10) (hh' : frobNorm h' ≤ 1 / 10)
    (h0 : NormedSpace.exp X' = NormedSpace.exp X * y.1)
    (h1 : NormedSpace.exp (X' + h') = NormedSpace.exp (X + h) * y.1) :
    frobNorm (adIntegral X' h' - y.1ᴴ * adIntegral X h * y.1) ≤
      4 * frobNorm h ^ 2 + 4 * frobNorm h' ^ 2 := by
  have hy := unitary_mul_conjTranspose y
  have hy' : y.1ᴴ * y.1 = 1 := unitary_conjTranspose_mul_self y
  have e1 : NormedSpace.exp (-X') * NormedSpace.exp X' = 1 := by
    have h2 := exp_mul_exp_neg (-X')
    rwa [neg_neg] at h2
  have hone : NormedSpace.exp X * y.1 * (y.1ᴴ * NormedSpace.exp (-X)) = 1 := by
    calc NormedSpace.exp X * y.1 * (y.1ᴴ * NormedSpace.exp (-X))
        = NormedSpace.exp X * (y.1 * y.1ᴴ) * NormedSpace.exp (-X) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hy, Matrix.mul_one, exp_mul_exp_neg]
  have hinv : NormedSpace.exp (-X') = y.1ᴴ * NormedSpace.exp (-X) := by
    calc NormedSpace.exp (-X')
        = NormedSpace.exp (-X') *
            (NormedSpace.exp X * y.1 * (y.1ᴴ * NormedSpace.exp (-X))) := by
          rw [hone, Matrix.mul_one]
      _ = NormedSpace.exp (-X') * NormedSpace.exp X' * (y.1ᴴ * NormedSpace.exp (-X)) := by
          rw [h0]
          simp only [Matrix.mul_assoc]
      _ = y.1ᴴ * NormedSpace.exp (-X) := by rw [e1, Matrix.one_mul]
  have hconj : NormedSpace.exp (-X') * NormedSpace.exp (X' + h') =
      y.1ᴴ * (NormedSpace.exp (-X) * NormedSpace.exp (X + h)) * y.1 := by
    rw [hinv, h1]
    simp only [Matrix.mul_assoc]
  have hE := exp_add_sub_first_order_le hX' hh'
  have hF := exp_add_sub_first_order_le hX hh
  have hF' := frobNorm_conj_unitary y
    (NormedSpace.exp (-X) * NormedSpace.exp (X + h) - 1 - adIntegral X h)
  have hid : adIntegral X' h' - y.1ᴴ * adIntegral X h * y.1 =
      y.1ᴴ * (NormedSpace.exp (-X) * NormedSpace.exp (X + h) - 1 - adIntegral X h) * y.1 -
        (NormedSpace.exp (-X') * NormedSpace.exp (X' + h') - 1 - adIntegral X' h') := by
    rw [hconj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hy']
    abel
  rw [hid]
  have htri := frobNorm_sub_le
    (y.1ᴴ * (NormedSpace.exp (-X) * NormedSpace.exp (X + h) - 1 - adIntegral X h) * y.1)
    (NormedSpace.exp (-X') * NormedSpace.exp (X' + h') - 1 - adIntegral X' h')
  rw [hF'] at htri
  linarith

/-- Bi-Lipschitz step control on the ball of radius `1 / 20`: `frobNorm h' ≤ 3 * frobNorm h`. -/
theorem frobNorm_translate_le {X X' h h' : Matrix (Fin d) (Fin d) ℂ}
    (y : Matrix.unitaryGroup (Fin d) ℂ)
    (hX : frobNorm X ≤ 1 / 20) (hh : frobNorm h ≤ 1 / 20)
    (hX' : frobNorm X' ≤ 1 / 20) (hh' : frobNorm h' ≤ 1 / 20)
    (h0 : NormedSpace.exp X' = NormedSpace.exp X * y.1)
    (h1 : NormedSpace.exp (X' + h') = NormedSpace.exp (X + h) * y.1) :
    frobNorm h' ≤ 3 * frobNorm h := by
  have hb' := (exp_biLipschitz_tenth (A := X' + h') (B := X')
    ((frobNorm_add_le X' h').trans (by linarith)) (by linarith)).1
  have hb := (exp_biLipschitz_tenth (A := X + h) (B := X)
    ((frobNorm_add_le X h).trans (by linarith)) (by linarith)).2
  have hdiff : NormedSpace.exp (X' + h') - NormedSpace.exp X' =
      (NormedSpace.exp (X + h) - NormedSpace.exp X) * y.1 := by
    rw [h1, h0, Matrix.sub_mul]
  rw [hdiff, frobNorm_unitary_mul_right] at hb'
  have e1 : X' + h' - X' = h' := by abel
  have e2 : X + h - X = h := by abel
  rw [e1] at hb'
  rw [e2] at hb
  linarith

/-- Pointwise Frobenius adjointness `⟨adKer (-X) Y s, Z⟩_F = ⟨Y, adKer X Z s⟩_F` for skew-Hermitian `X`. -/
theorem frobInner_adKer_neg {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y Z : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) :
    frobInner (adKer (-X) Y s) Z = frobInner Y (adKer X Z s) := by
  have hustar : (NormedSpace.exp (s • X))ᴴ = NormedSpace.exp (s • (-X)) := by
    rw [← Matrix.exp_conjTranspose, skew_real_smul s hX, smul_neg]
  have hinv := frobInner_unitary_conj (expUnitary (s • X) (skew_real_smul s hX)) Y
    ((NormedSpace.exp (s • X))ᴴ * Z * NormedSpace.exp (s • X))
  have hy := unitary_mul_conjTranspose (expUnitary (s • X) (skew_real_smul s hX))
  simp only [expUnitary_val] at hinv hy
  have hback : NormedSpace.exp (s • X) *
      ((NormedSpace.exp (s • X))ᴴ * Z * NormedSpace.exp (s • X)) *
        (NormedSpace.exp (s • X))ᴴ = Z := by
    calc NormedSpace.exp (s • X) *
          ((NormedSpace.exp (s • X))ᴴ * Z * NormedSpace.exp (s • X)) *
            (NormedSpace.exp (s • X))ᴴ
        = (NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᴴ) * Z *
            (NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [hy, Matrix.one_mul, Matrix.mul_one]
  rw [hback, hustar] at hinv
  unfold adKer
  rw [neg_neg]
  exact hinv

/-- Frobenius pairing with fixed right matrix as a continuous `ℝ`-linear functional. -/
def frobLeftL (Z : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ frobInner A Z
      map_add' := fun A B ↦ frobInner_add_left A B Z
      map_smul' := fun c A ↦ frobInner_smul_left c A Z }

/-- Frobenius pairing with fixed left matrix as a continuous `ℝ`-linear functional. -/
def frobRightL (Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ frobInner Y A
      map_add' := fun A B ↦ frobInner_add_right Y A B
      map_smul' := fun c A ↦ frobInner_smul_right Y A c }

theorem frobInner_adIntegral_left (X Y Z : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (adIntegral X Y) Z = ∫ s in (0 : ℝ)..1, frobInner (adKer X Y s) Z := by
  unfold adIntegral
  exact ((frobLeftL Z).intervalIntegral_comp_comm
    ((continuous_adKer X Y).intervalIntegrable 0 1)).symm

theorem frobInner_adIntegral_right (X Y Z : Matrix (Fin d) (Fin d) ℂ) :
    frobInner Y (adIntegral X Z) = ∫ s in (0 : ℝ)..1, frobInner Y (adKer X Z s) := by
  unfold adIntegral
  exact ((frobRightL Y).intervalIntegral_comp_comm
    ((continuous_adKer X Z).intervalIntegrable 0 1)).symm

/-- `Φ_{-X}` is the Frobenius adjoint of `Φ_X` for every skew-Hermitian `X`. -/
theorem frobInner_adIntegral_neg {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X)
    (Y Z : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (adIntegral (-X) Y) Z = frobInner Y (adIntegral X Z) := by
  rw [frobInner_adIntegral_left, frobInner_adIntegral_right]
  exact intervalIntegral.integral_congr fun s _ ↦ frobInner_adKer_neg hX Y Z s

/-- `Φ_X` packaged as an `ℝ`-linear map on `M_d(ℂ)`. -/
def adIntegralL (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun := adIntegral X
  map_add' := adIntegral_add X
  map_smul' := adIntegral_smul X

end TranslationAndSymmetry

section Coordinates

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {m : ℕ}

/-- Real matrix `M(x)` representing `Φ_{linComb e x}` in a family `e : Fin m → lieTangent H hClosed`. -/
def jacMat (e : Fin m → lieTangent H hClosed) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ frobInner (e i).1 (adIntegral (linComb e x) (e j).1)

theorem linComb_zero (e : Fin m → lieTangent H hClosed) :
    linComb e (0 : Fin m → ℝ) = 0 := by
  unfold linComb
  simp

theorem linComb_neg (e : Fin m → lieTangent H hClosed) (x : Fin m → ℝ) :
    linComb e (-x) = -linComb e x := by
  unfold linComb
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.neg_apply, neg_smul]

theorem linComb_smul (e : Fin m → lieTangent H hClosed) (c : ℝ) (x : Fin m → ℝ) :
    linComb e (c • x) = c • linComb e x := by
  unfold linComb
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul]

theorem linComb_add (e : Fin m → lieTangent H hClosed) (x y : Fin m → ℝ) :
    linComb e (x + y) = linComb e x + linComb e y := by
  unfold linComb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, add_smul]

/-- Inversion transpose symmetry: `jacMat e (-x) = (jacMat e x)ᵀ`. -/
theorem jacMat_neg (e : Fin m → lieTangent H hClosed) (x : Fin m → ℝ) :
    jacMat e (-x) = (jacMat e x)ᵀ := by
  ext i j
  have hsk : (linComb e x)ᴴ = -linComb e x := lieTangent_skew (linComb_mem e x)
  change frobInner (e i).1 (adIntegral (linComb e (-x)) (e j).1) =
    frobInner (e j).1 (adIntegral (linComb e x) (e i).1)
  rw [linComb_neg, frobInner_symm, frobInner_adIntegral_neg hsk]

/-- Evenness of the coordinate Jacobian under inversion: `(jacMat e (-x)).det = (jacMat e x).det`. -/
theorem det_jacMat_neg (e : Fin m → lieTangent H hClosed) (x : Fin m → ℝ) :
    (jacMat e (-x)).det = (jacMat e x).det := by
  rw [jacMat_neg, Matrix.det_transpose]

theorem adIntegral_linComb (X : Matrix (Fin d) (Fin d) ℂ) (e : Fin m → lieTangent H hClosed)
    (h : Fin m → ℝ) :
    adIntegral X (linComb e h) = ∑ j : Fin m, h j • adIntegral X (e j).1 := by
  change adIntegralL X (linComb e h) = ∑ j : Fin m, h j • adIntegralL X (e j).1
  unfold linComb
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _

/-- Coordinates of `Φ_X(linComb e h)` equal `(jacMat e x).mulVec h`. -/
theorem frobInner_adIntegral_linComb (e : Fin m → lieTangent H hClosed) (x h : Fin m → ℝ)
    (i : Fin m) :
    frobInner (e i).1 (adIntegral (linComb e x) (linComb e h)) = (jacMat e x).mulVec h i := by
  rw [adIntegral_linComb, frobInner_sum_right_general]
  simp only [Matrix.mulVec, dotProduct, jacMat]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [frobInner_smul_right, mul_comm]

/-- At `x = 0`, `jacMat e 0` is the `m × m` identity matrix for any orthonormal family `e`. -/
theorem jacMat_zero {e : Fin m → lieTangent H hClosed} (he : IsFrobOrthonormal e) :
    jacMat e 0 = 1 := by
  ext i j
  unfold jacMat
  rw [linComb_zero, adIntegral_zero_left]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow]
  · rw [Matrix.one_apply_ne hij]
    exact he.2 i j hij

/-- Continuity of `x ↦ jacMat e x`. -/
theorem continuous_jacMat (e : Fin m → lieTangent H hClosed) :
    Continuous (jacMat e) := by
  have hlin : Continuous (linComb e : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℂ) := by
    unfold linComb
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  refine continuous_matrix fun i j ↦ ?_
  unfold jacMat
  exact continuous_frobInner_pair (continuous_const (y := (e i).1))
    ((continuous_adIntegral_left (e j).1).comp hlin)

/-- Linear equivalence `(Fin m → ℝ) ≃ₗ[ℝ] lieTangent H hClosed` induced by a Frobenius-orthonormal
    spanning basis `e`. -/
def basisCoordEquiv (e : Fin m → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) :
    (Fin m → ℝ) ≃ₗ[ℝ] lieTangent H hClosed where
  toFun x := ⟨linComb e x, linComb_mem e x⟩
  map_add' x y := Subtype.ext (linComb_add e x y)
  map_smul' c x := Subtype.ext (linComb_smul e c x)
  invFun Y := fun i ↦ frobInner (e i).1 Y.1
  left_inv x := funext fun i ↦ frobInner_orthonormal_linComb he i x
  right_inv Y := Subtype.ext (hspan Y).symm

/-- Exact equality `haarExpJacobian X = (jacMat e x).det` in any Frobenius-orthonormal spanning basis. -/
theorem haarExpJacobian_eq_det_jacMat (e : Fin m → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (X : lieTangent H hClosed) (x : Fin m → ℝ) (hx : X.1 = linComb e x) :
    haarExpJacobian X = (jacMat e x).det := by
  let φ := basisCoordEquiv e he hspan
  have hconj : φ.symm.toLinearMap ∘ₗ adSeriesOp X ∘ₗ φ.toLinearMap = Matrix.toLin' (jacMat e x) := by
    ext h i
    change frobInner (e i).1 (adIntegral X.1 (linComb e (Pi.single h 1))) =
      (jacMat e x).mulVec (Pi.single h 1) i
    rw [hx]
    exact frobInner_adIntegral_linComb e x (Pi.single h 1) i
  have hdet_conj : LinearMap.det (φ.symm.toLinearMap ∘ₗ adSeriesOp X ∘ₗ φ.toLinearMap) =
      LinearMap.det (adSeriesOp X) :=
    LinearMap.det_conj (adSeriesOp X) φ.symm
  rw [← LinearMap.det_toLin' (jacMat e x), ← hconj, hdet_conj]
  rfl

/-- Evenness of `haarExpJacobian`: `haarExpJacobian (-X) = haarExpJacobian X`. -/
theorem haarExpJacobian_neg (X : lieTangent H hClosed) :
    haarExpJacobian (-X) = haarExpJacobian X := by
  obtain ⟨e, he, hspan⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
  set x : Fin (Module.finrank ℝ (lieTangent H hClosed)) → ℝ := fun i ↦ frobInner (e i).1 X.1
  have hx : X.1 = linComb e x := hspan X
  have hnx : (-X : lieTangent H hClosed).1 = linComb e (-x) := by
    change -X.1 = linComb e (-x)
    rw [linComb_neg, hx]
  rw [haarExpJacobian_eq_det_jacMat e he hspan (-X) (-x) hnx,
    haarExpJacobian_eq_det_jacMat e he hspan X x hx, det_jacMat_neg]

end Coordinates

/-!
## Step 3: Positivity `0 < J(X) ≤ 1` and Universal Curvature Expansion (`HJ4`)

Because `X ∈ 𝔥` is skew-Hermitian, unitary conjugation `Y ↦ exp(-s X) * Y * exp(s X)` preserves
Frobenius norms, so `‖Φ_X(Y)‖_F ≤ ‖Y‖_F`. In any Frobenius-orthonormal basis `e`, the real symmetric
matrix `Q(x) = (jacMat e x)ᵀ * jacMat e x` therefore has all eigenvalues bounded above by `1` (and
bounded below by `1 / 4` on `frobNorm X.1 ≤ 1 / 10`), while intermediate-value connectivity from
`J(0) = 1` along `[0, 1] • X` fixes the positive sign `0 < J(X) ≤ 1`.

To extract the exact quadratic curvature coefficient without singular eigenvalue denominators, we
differentiate `t ↦ exp(-(s - t) X) * P_3(t) * exp((s - t) X)` where `P_3(t)` is the cubic Taylor
polynomial in `ad_X`. Every commutator of degree `1, 2, 3` telescopes cleanly, leaving only
`-(t^3 / 6) ad_X^4(Y)`. Forming `Q(x) = M(x)ᵀ * M(x)` cancels all odd powers `A` and `A^3` identically,
leaving `Q(x) = I + (1/12) A^2 + O(‖X‖_F^4)` and proving
`|log J(X) + (killingRatio L / 24) * ‖X‖_F^2| ≤ C * ‖X‖_F^4`.
-/

section CurvatureAndHJ4

section SubgroupBounds

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}

/-- **`HJ4` (`haarExpJacobian_pos`):** On `frobNorm X.1 ≤ 1 / 10`, `0 < haarExpJacobian X`. -/
theorem haarExpJacobian_pos {X : lieTangent H hClosed} (hX : frobNorm X.1 ≤ 1 / 10) :
    0 < haarExpJacobian X := by
  obtain ⟨e, he, hspan⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
  set x : Fin (Module.finrank ℝ (lieTangent H hClosed)) → ℝ := fun i ↦ frobInner (e i).1 X.1
  have hx : X.1 = linComb e x := hspan X
  let g : ℝ → ℝ := fun t ↦ (jacMat e (t • x)).det
  have hg_cont : Continuous g :=
    ((continuous_jacMat e).comp (continuous_id.smul continuous_const)).matrix_det
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [zero_smul, jacMat_zero he, Matrix.det_one]
  have hg1 : g 1 = haarExpJacobian X := by
    dsimp [g]
    rw [one_smul, ← haarExpJacobian_eq_det_jacMat e he hspan X x hx]
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ⟨ht0, ht1⟩
    let Xt : lieTangent H hClosed := t • X
    have hXt_eq : Xt.1 = linComb e (t • x) := by
      change t • X.1 = linComb e (t • x)
      rw [linComb_smul, hx]
    have hXt_norm : frobNorm Xt.1 ≤ 1 / 10 := by
      change frobNorm (t • X.1) ≤ 1 / 10
      rw [frobNorm_smul, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_left (frobNorm_nonneg X.1) ht1).trans hX
    dsimp [g]
    rw [← haarExpJacobian_eq_det_jacMat e he hspan Xt (t • x) hXt_eq]
    exact haarExpJacobian_ne_zero hXt_norm
  by_contra hnot
  have hle : g 1 ≤ 0 := by rw [hg1]; exact not_lt.mp hnot
  have hlt : g 1 < 0 := lt_of_le_of_ne hle (hg_ne 1 ⟨zero_le_one, le_rfl⟩)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hlt.le, by rw [hg0]; exact zero_le_one⟩
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn hmem0
  exact hg_ne t₀ ht₀_mem ht₀_zero

private lemma symm_gram_isHermitian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.IsHermitian (Mᵀ * M) := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma symm_gram_eigenvalue_eq_sum_sq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m) :
    (symm_gram_isHermitian M).eigenvalues k =
      ∑ i : Fin m, (M.mulVec ((symm_gram_isHermitian M).eigenvectorBasis k).ofLp i) ^ 2 := by
  let hQ := symm_gram_isHermitian M
  let v : Fin m → ℝ := (hQ.eigenvectorBasis k).ofLp
  rw [hQ.eigenvalues_eq k]
  simp only [RCLike.re_to_real, star_trivial]
  change dotProduct v ((Mᵀ * M).mulVec v) = ∑ i : Fin m, (M.mulVec v i) ^ 2
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (M.mulVec v i)).symm

private lemma prod_fin_bounds : ∀ {m : ℕ} {f : Fin m → ℝ} {c : ℝ}, 0 ≤ c →
    (∀ k : Fin m, c ≤ f k) → (∀ k : Fin m, f k ≤ 1) →
    c ^ m ≤ ∏ k : Fin m, f k ∧ (∏ k : Fin m, f k) ≤ 1
  | 0, _, _, _, _, _ => by simp
  | m + 1, f, c, hc, hlo, hhi => by
    obtain ⟨ih_lo, ih_hi⟩ := prod_fin_bounds hc (fun k ↦ hlo k.succ) (fun k ↦ hhi k.succ)
    have hf0 : 0 ≤ f 0 := hc.trans (hlo 0)
    have hprod0 : 0 ≤ ∏ k : Fin m, f k.succ := (pow_nonneg hc m).trans ih_lo
    rw [Fin.prod_univ_succ, pow_succ']
    exact ⟨mul_le_mul (hlo 0) ih_lo (pow_nonneg hc m) hf0,
      (mul_le_mul (hhi 0) ih_hi hprod0 zero_le_one).trans (by norm_num)⟩

private lemma jacMat_mulVec_sum_sq_eq {m : ℕ} (e : Fin m → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (X : lieTangent H hClosed) (x v : Fin m → ℝ) (hx : X.1 = linComb e x) :
    ∑ i : Fin m, ((jacMat e x).mulVec v i) ^ 2 =
      frobNorm (adIntegral X.1 (linComb e v)) ^ 2 := by
  have hmem : adIntegral X.1 (linComb e v) ∈ lieTangent H hClosed :=
    adIntegral_mem X.2 (linComb_mem e v)
  have hp := frobInner_parseval hspan hmem (adIntegral X.1 (linComb e v))
  rw [frobInner_self_eq_frobNorm_sq] at hp
  rw [hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx, frobInner_adIntegral_linComb e x v i, sq]

private lemma jacMat_gram_eigenvalue_bounds {m : ℕ} (e : Fin m → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (X : lieTangent H hClosed) (x : Fin m → ℝ) (hx : X.1 = linComb e x) (k : Fin m) :
    0 ≤ (symm_gram_isHermitian (jacMat e x)).eigenvalues k ∧
      (symm_gram_isHermitian (jacMat e x)).eigenvalues k ≤ 1 ∧
      (frobNorm X.1 ≤ 1 / 10 →
        1 / 4 ≤ (symm_gram_isHermitian (jacMat e x)).eigenvalues k) := by
  set hQ := symm_gram_isHermitian (jacMat e x)
  set v : Fin m → ℝ := (hQ.eigenvectorBasis k).ofLp
  have hv_sq : ∑ i : Fin m, (v i) ^ 2 = 1 := by
    have hn : ‖hQ.eigenvectorBasis k‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 k
    have hsq := EuclideanSpace.real_norm_sq_eq (hQ.eigenvectorBasis k)
    rw [hn, one_pow] at hsq
    exact hsq.symm
  have hv_frob : frobNorm (linComb e v) ^ 2 = 1 := by
    rw [frobNorm_linComb_sq he v, hv_sq]
  have heig : hQ.eigenvalues k = frobNorm (adIntegral X.1 (linComb e v)) ^ 2 := by
    rw [symm_gram_eigenvalue_eq_sum_sq (jacMat e x) k]
    exact jacMat_mulVec_sum_sq_eq e he hspan X x v hx
  rw [heig]
  refine ⟨sq_nonneg _, ?_, fun hX10 ↦ ?_⟩
  · have hle := frobNorm_adIntegral_le_of_skew (lieTangent_skew X.2) (linComb e v)
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
    linarith [hv_frob]
  · let Y : lieTangent H hClosed := ⟨linComb e v, linComb_mem e v⟩
    have hco := frobNorm_le_two_mul_adSeriesOp hX10 Y
    rw [adSeriesOp_apply] at hco
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg Y.1) hco 2
    have hY_sq : frobNorm Y.1 ^ 2 = 1 := hv_frob
    nlinarith

/-- `(haarExpJacobian X) ^ 2 ≤ 1` for every `X ∈ lieTangent H hClosed`. -/
theorem haarExpJacobian_sq_le_one (X : lieTangent H hClosed) :
    haarExpJacobian X ^ 2 ≤ 1 := by
  obtain ⟨e, he, hspan⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
  let x : Fin (Module.finrank ℝ (lieTangent H hClosed)) → ℝ := fun i ↦ frobInner (e i).1 X.1
  have hx : X.1 = linComb e x := hspan X
  rw [haarExpJacobian_eq_det_jacMat e he hspan X x hx]
  let M := jacMat e x
  let hQ := symm_gram_isHermitian M
  have hdet_sq : M.det ^ 2 = (Mᵀ * M).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet_sq, hQ.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact (prod_fin_bounds le_rfl
    (fun k ↦ (jacMat_gram_eigenvalue_bounds e he hspan X x hx k).1)
    (fun k ↦ (jacMat_gram_eigenvalue_bounds e he hspan X x hx k).2.1)).2

/-- **`HJ4` (`haarExpJacobian_le_one`):** On `frobNorm X.1 ≤ 1 / 10`,
    `0 < haarExpJacobian X ∧ haarExpJacobian X ≤ 1`. -/
theorem haarExpJacobian_le_one {X : lieTangent H hClosed} (hX : frobNorm X.1 ≤ 1 / 10) :
    0 < haarExpJacobian X ∧ haarExpJacobian X ≤ 1 := by
  have hpos := haarExpJacobian_pos hX
  have hsq := haarExpJacobian_sq_le_one X
  exact ⟨hpos, by nlinarith⟩

/-- Quantitative lower bound `(1 / 2) ^ m ≤ haarExpJacobian X` on `frobNorm X.1 ≤ 1 / 10`. -/
theorem inv_two_pow_le_haarExpJacobian {X : lieTangent H hClosed}
    (hX : frobNorm X.1 ≤ 1 / 10) :
    (1 / 2 : ℝ) ^ (Module.finrank ℝ (lieTangent H hClosed)) ≤ haarExpJacobian X := by
  obtain ⟨e, he, hspan⟩ := exists_frobOrthonormal_basis (lieTangent H hClosed)
  let m := Module.finrank ℝ (lieTangent H hClosed)
  let x : Fin m → ℝ := fun i ↦ frobInner (e i).1 X.1
  have hx : X.1 = linComb e x := hspan X
  have hpos := haarExpJacobian_pos hX
  let M := jacMat e x
  let hQ := symm_gram_isHermitian M
  have hsq_ge : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ haarExpJacobian X ^ 2 := by
    rw [haarExpJacobian_eq_det_jacMat e he hspan X x hx]
    have hdet_sq : M.det ^ 2 = (Mᵀ * M).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hdet_sq, hQ.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hpow : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    rw [hpow]
    exact (prod_fin_bounds (by positivity)
      (fun k ↦ (jacMat_gram_eigenvalue_bounds e he hspan X x hx k).2.2 hX)
      (fun k ↦ (jacMat_gram_eigenvalue_bounds e he hspan X x hx k).2.1)).1
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) m]

end SubgroupBounds

section TaylorAndSimpleGroupHJ4

open scoped Matrix.Norms.Frobenius

/-- Iterated commutator `(ad_X)^k(Y)`. -/
def commIter {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  | 0, Y => Y
  | k + 1, Y => X * commIter X k Y - commIter X k Y * X

private lemma frobNorm_commIter_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (k : ℕ) (Y : Matrix (Fin d) (Fin d) ℂ),
      frobNorm (commIter X k Y) ≤ (2 * frobNorm X) ^ k * frobNorm Y
  | 0, Y => by simp [commIter]
  | k + 1, Y => by
    simp only [commIter]
    have hsub := frobNorm_sub_le (X * commIter X k Y) (commIter X k Y * X)
    have hm1 := frobNorm_mul_le X (commIter X k Y)
    have hm2 := frobNorm_mul_le (commIter X k Y) X
    have ih := frobNorm_commIter_le X k Y
    have hsum : frobNorm (X * commIter X k Y - commIter X k Y * X) ≤
        2 * frobNorm X * frobNorm (commIter X k Y) := by linarith
    calc frobNorm (X * commIter X k Y - commIter X k Y * X)
        ≤ 2 * frobNorm X * frobNorm (commIter X k Y) := hsum
      _ ≤ 2 * frobNorm X * ((2 * frobNorm X) ^ k * frobNorm Y) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg zero_le_two (frobNorm_nonneg X))
      _ = (2 * frobNorm X) ^ (k + 1) * frobNorm Y := by rw [pow_succ']; ring

/-- Cubic commutator Taylor polynomial for `adKer X Y t`. -/
private def adTaylorPoly3 {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Y - t • commIter X 1 Y + (t ^ 2 / 2) • commIter X 2 Y - (t ^ 3 / 6) • commIter X 3 Y

private lemma hasDerivAt_adTaylorPoly3 {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (adTaylorPoly3 X Y)
      (-commIter X 1 Y + t • commIter X 2 Y - (t ^ 2 / 2) • commIter X 3 Y) t := by
  unfold adTaylorPoly3
  have hd0 : HasDerivAt (fun _ : ℝ ↦ Y) 0 t := hasDerivAt_const t Y
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ • commIter X 1 Y) (commIter X 1 Y) t :=
    ((hasDerivAt_id' t).smul_const (commIter X 1 Y)).congr_deriv (one_smul ℝ _)
  have hd2 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) • commIter X 2 Y) (t • commIter X 2 Y) t := by
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hp.smul_const (commIter X 2 Y)
  have hd3 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 3 / 6) • commIter X 3 Y)
      ((t ^ 2 / 2) • commIter X 3 Y) t := by
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact hp.smul_const (commIter X 3 Y)
  exact (((hd0.sub hd1).add hd2).sub hd3).congr_deriv (by abel)

private lemma comm_adTaylorPoly3_add_deriv {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (X * adTaylorPoly3 X Y t - adTaylorPoly3 X Y t * X) +
      (-commIter X 1 Y + t • commIter X 2 Y - (t ^ 2 / 2) • commIter X 3 Y) =
      (-(t ^ 3 / 6)) • commIter X 4 Y := by
  have hcomm : X * adTaylorPoly3 X Y t - adTaylorPoly3 X Y t * X =
      commIter X 1 Y - t • commIter X 2 Y + (t ^ 2 / 2) • commIter X 3 Y -
        (t ^ 3 / 6) • commIter X 4 Y := by
    unfold adTaylorPoly3
    have p0 : X * Y - Y * X = commIter X 1 Y := rfl
    have p1 : X * (t • commIter X 1 Y) - (t • commIter X 1 Y) * X = t • commIter X 2 Y := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]; rfl
    have p2 : X * ((t ^ 2 / 2) • commIter X 2 Y) - ((t ^ 2 / 2) • commIter X 2 Y) * X =
        (t ^ 2 / 2) • commIter X 3 Y := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]; rfl
    have p3 : X * ((t ^ 3 / 6) • commIter X 3 Y) - ((t ^ 3 / 6) • commIter X 3 Y) * X =
        (t ^ 3 / 6) • commIter X 4 Y := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]; rfl
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul]
    conv_rhs => rw [← p0, ← p1, ← p2, ← p3]
    abel
  rw [hcomm, neg_smul]
  abel

/-- Third-order commutator expansion of `adIntegral X Y` with quartic remainder
    `3 * frobNorm X ^ 4 * frobNorm Y` for skew-Hermitian `X`. -/
theorem frobNorm_adIntegral_sub_taylor3_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (Y : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adIntegral X Y -
      (Y - (1 / 2 : ℝ) • commIter X 1 Y + (1 / 6 : ℝ) • commIter X 2 Y -
        (1 / 24 : ℝ) • commIter X 3 Y)) ≤
      3 * frobNorm X ^ 4 * frobNorm Y := by
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      frobNorm (adKer X Y s - adTaylorPoly3 X Y s) ≤ 3 * frobNorm X ^ 4 * frobNorm Y := by
    intro s ⟨hs0, hs1⟩
    let Hfn : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦
      NormedSpace.exp ((s - t) • (-X)) * adTaylorPoly3 X Y t * NormedSpace.exp ((s - t) • X)
    let Hder : ℝ → Matrix (Fin d) (Fin d) ℂ := fun t ↦
      NormedSpace.exp ((s - t) • (-X)) * ((-(t ^ 3 / 6)) • commIter X 4 Y) *
        NormedSpace.exp ((s - t) • X)
    have hH_deriv : ∀ t : ℝ, HasDerivAt Hfn (Hder t) t := by
      intro t
      have hlin : HasDerivAt (fun τ : ℝ ↦ s - τ) (-1) t :=
        ((hasDerivAt_const t s).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have he1 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((s - τ) • (-X)))
          (NormedSpace.exp ((s - t) • (-X)) * X) t := by
        have hcomp := HasDerivAt.scomp (h := fun τ : ℝ ↦ s - τ) t
          (hasDerivAt_exp_smul_const (-X) (s - t)) hlin
        refine hcomp.congr_deriv ?_
        rw [Matrix.mul_neg, neg_smul, one_smul, neg_neg]
        rfl
      have he2 : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((s - τ) • X))
          (-(X * NormedSpace.exp ((s - t) • X))) t := by
        have hcomp := HasDerivAt.scomp (h := fun τ : ℝ ↦ s - τ) t
          (hasDerivAt_exp_smul_const' X (s - t)) hlin
        refine hcomp.congr_deriv ?_
        rw [neg_smul, one_smul]
        rfl
      have hp := hasDerivAt_adTaylorPoly3 X Y t
      have hprod := (he1.mul hp).mul he2
      refine hprod.congr_deriv ?_
      dsimp [Hder]
      rw [← comm_adTaylorPoly3_add_deriv X Y t]
      simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
      abel
    have hH_cont : Continuous Hder := by
      dsimp [Hder]
      have hc1 : Continuous fun t : ℝ ↦ NormedSpace.exp ((s - t) • (-X)) :=
        (continuous_exp_smul (-X)).comp (continuous_const.sub continuous_id)
      have hc2 : Continuous fun t : ℝ ↦ (-(t ^ 3 / 6)) • commIter X 4 Y :=
        (((continuous_id.pow 3).div_const 6).neg).smul continuous_const
      have hc3 : Continuous fun t : ℝ ↦ NormedSpace.exp ((s - t) • X) :=
        (continuous_exp_smul X).comp (continuous_const.sub continuous_id)
      exact (hc1.mul hc2).mul hc3
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Hfn) (f' := Hder) (a := 0) (b := s)
      (fun t _ ↦ hH_deriv t) (hH_cont.intervalIntegrable 0 s)
    have hHs : Hfn s = adTaylorPoly3 X Y s := by
      dsimp [Hfn]
      simp
    have hH0 : Hfn 0 = adKer X Y s := by
      dsimp [Hfn, adKer, adTaylorPoly3]
      simp
    rw [hHs, hH0] at hftc
    have hdiff : adKer X Y s - adTaylorPoly3 X Y s = -(∫ t in (0 : ℝ)..s, Hder t) := by
      rw [hftc]; abel
    rw [hdiff, frobNorm_neg, frobNorm_eq_frob]
    have hbnd : ∀ t ∈ Set.uIoc (0 : ℝ) s, ‖Hder t‖ ≤ 3 * frobNorm X ^ 4 * frobNorm Y := by
      intro t ht
      rw [Set.uIoc_of_le hs0] at ht
      obtain ⟨ht0, hts⟩ := ht
      have ht1 : t ≤ 1 := hts.trans hs1
      rw [← frobNorm_eq_frob]
      have hnX : (-X)ᴴ = -(-X) := by rw [Matrix.conjTranspose_neg, hX, neg_neg]
      let u₁ := expUnitary ((s - t) • (-X)) (skew_real_smul _ hnX)
      let u₂ := expUnitary ((s - t) • X) (skew_real_smul _ hX)
      change frobNorm (u₁.1 * ((-(t ^ 3 / 6)) • commIter X 4 Y) * u₂.1) ≤ _
      rw [frobNorm_unitary_mul_right, frobNorm_unitary_mul_left, frobNorm_smul]
      have ht_pow : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
      have habs : |-(t ^ 3 / 6)| ≤ 1 / 6 := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith
      have hc4 := frobNorm_commIter_le X 4 Y
      have h16 : (2 * frobNorm X) ^ 4 * frobNorm Y = 16 * frobNorm X ^ 4 * frobNorm Y := by ring
      rw [h16] at hc4
      calc |-(t ^ 3 / 6)| * frobNorm (commIter X 4 Y)
          ≤ (1 / 6 : ℝ) * (16 * frobNorm X ^ 4 * frobNorm Y) :=
            mul_le_mul habs hc4 (frobNorm_nonneg _) (by positivity)
        _ ≤ 3 * frobNorm X ^ 4 * frobNorm Y := by
            nlinarith [mul_nonneg (pow_nonneg (frobNorm_nonneg X) 4) (frobNorm_nonneg Y)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    rw [sub_zero, abs_of_nonneg hs0] at hint
    have hnn : 0 ≤ 3 * frobNorm X ^ 4 * frobNorm Y :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (frobNorm_nonneg X) 4)) (frobNorm_nonneg Y)
    exact hint.trans (mul_le_of_le_one_right hnn hs1)
  have hpoly_int : (∫ s in (0 : ℝ)..1, adTaylorPoly3 X Y s) =
      Y - (1 / 2 : ℝ) • commIter X 1 Y + (1 / 6 : ℝ) • commIter X 2 Y -
        (1 / 24 : ℝ) • commIter X 3 Y := by
    let Fpoly : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦
      s • Y - (s ^ 2 / 2) • commIter X 1 Y + (s ^ 3 / 6) • commIter X 2 Y -
        (s ^ 4 / 24) • commIter X 3 Y
    have hFp : ∀ s : ℝ, HasDerivAt Fpoly (adTaylorPoly3 X Y s) s := by
      intro s
      have d0 : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y s :=
        ((hasDerivAt_id' s).smul_const Y).congr_deriv (one_smul ℝ _)
      have d1 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) • commIter X 1 Y) (s • commIter X 1 Y) s :=
        (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).smul_const (commIter X 1 Y)
      have d2 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 3 / 6) • commIter X 2 Y)
          ((s ^ 2 / 2) • commIter X 2 Y) s :=
        (((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring)).smul_const (commIter X 2 Y)
      have d3 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 4 / 24) • commIter X 3 Y)
          ((s ^ 3 / 6) • commIter X 3 Y) s :=
        (((hasDerivAt_pow 4 s).div_const 24).congr_deriv (by ring)).smul_const (commIter X 3 Y)
      exact ((d0.sub d1).add d2).sub d3
    have hcont_p : Continuous (adTaylorPoly3 X Y) := by
      unfold adTaylorPoly3
      exact (((continuous_const.sub (continuous_id.smul continuous_const)).add
        (((continuous_id.pow 2).div_const 2).smul continuous_const)).sub
        (((continuous_id.pow 3).div_const 6).smul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hFp s) (hcont_p.intervalIntegrable 0 1)
    rw [hftc]
    dsimp [Fpoly]
    simp
  have hcont_p2 : Continuous (adTaylorPoly3 X Y) := by
    unfold adTaylorPoly3
    exact (((continuous_const.sub (continuous_id.smul continuous_const)).add
      (((continuous_id.pow 2).div_const 2).smul continuous_const)).sub
      (((continuous_id.pow 3).div_const 6).smul continuous_const))
  have heq : adIntegral X Y -
      (Y - (1 / 2 : ℝ) • commIter X 1 Y + (1 / 6 : ℝ) • commIter X 2 Y -
        (1 / 24 : ℝ) • commIter X 3 Y) =
      ∫ s in (0 : ℝ)..1, (adKer X Y s - adTaylorPoly3 X Y s) := by
    unfold adIntegral
    rw [← hpoly_int, intervalIntegral.integral_sub
      ((continuous_adKer X Y).intervalIntegrable 0 1) (hcont_p2.intervalIntegrable 0 1)]
  rw [heq, frobNorm_eq_frob]
  have hbnd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖adKer X Y s - adTaylorPoly3 X Y s‖ ≤ 3 * frobNorm X ^ 4 * frobNorm Y := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [← frobNorm_eq_frob]
    exact hpoint s ⟨hs.1.le, hs.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [sub_zero, abs_one, mul_one] at h
  exact h

private lemma commIter_mem_lieTangent {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed)
    (hY : Y ∈ lieTangent H hClosed) :
    ∀ k : ℕ, commIter X k Y ∈ lieTangent H hClosed
  | 0 => hY
  | k + 1 => lieTangent_commutator_mem hX (commIter_mem_lieTangent hX hY k)

private lemma adMat_transpose_eq_neg {d m : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) {X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) :
    (adMat e X)ᵀ = -adMat e X := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, adMat]
  have had := frobInner_commutator_skew hX (e j).1 (e i).1
  rw [frobInner_symm (X * (e j).1 - (e j).1 * X) (e i).1] at had
  linarith

private lemma frobInner_commIter_eq_adMat_pow {d m : ℕ}
    {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) :
    ∀ (k : ℕ) (i j : Fin m),
      frobInner (e i).1 (commIter X k (e j).1) = (adMat e X ^ k) i j
  | 0, i, j => by
    simp only [commIter, pow_zero]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow]
    · rw [Matrix.one_apply_ne hij]
      exact he.2 i j hij
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    simp only [commIter]
    set Z := commIter X k (e j).1
    have hZ : Z ∈ lieTangent H hClosed := commIter_mem_lieTangent hX (e j).2 k
    have had := frobInner_commutator_skew (lieTangent_skew hX) (e i).1 Z
    have h1 : frobInner (e i).1 (X * Z - Z * X) = -frobInner (X * (e i).1 - (e i).1 * X) Z := by
      linarith
    rw [h1, frobInner_parseval hspan (lieTangent_commutator_mem hX (e i).2) Z, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have ih := frobInner_commIter_eq_adMat_pow e he hspan hX k l j
    change -(frobInner (e l).1 (X * (e i).1 - (e i).1 * X) * frobInner (e l).1 Z) =
      adMat e X i l * (adMat e X ^ k) l j
    rw [ih]
    have hskew := congrFun (congrFun (adMat_transpose_eq_neg e (lieTangent_skew hX)) i) l
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adMat] at hskew ⊢
    rw [hskew, neg_mul, neg_neg]

private lemma abs_frobInner_le_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hAp : 0 < frobNorm A := frobNorm_pos_iff.mpr hA0
    let t : ℝ := frobInner A B / frobNorm A ^ 2
    have hnn : 0 ≤ frobInner (B - t • A) (B - t • A) := by
      rw [frobInner_self_eq_frobNorm_sq]; positivity
    rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
      frobInner_smul_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right,
      frobInner_symm B A, frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hnn
    have hsimp : frobNorm B ^ 2 - t * frobInner A B - (t * frobInner A B - t * (t * frobNorm A ^ 2)) =
        frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2 := by
      dsimp [t]
      field_simp [hAp.ne']
      ring
    rw [hsimp] at hnn
    have hmul := mul_nonneg hnn (sq_nonneg (frobNorm A))
    have hsq : |frobInner A B| ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [sq_abs]
      have hdiv : (frobNorm B ^ 2 - (frobInner A B) ^ 2 / frobNorm A ^ 2) * frobNorm A ^ 2 =
          (frobNorm A * frobNorm B) ^ 2 - (frobInner A B) ^ 2 := by
        field_simp [hAp.ne']
      linarith
    nlinarith [abs_nonneg (frobInner A B), mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

private lemma matrix_mul_entry_abs_le {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hP : ∀ i j, |P i j| ≤ a) (hQ : ∀ i j, |Q i j| ≤ b) (i j : Fin m) :
    |(P * Q) i j| ≤ (m : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  have ha : 0 ≤ a := (abs_nonneg (P i j)).trans (hP i j)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin m, |P i l * Q l j|
      ≤ ∑ _l : Fin m, a * b := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ha
    _ = (m : ℝ) * a * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma adMat_pow_entry_abs_le {d m : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin m → lieTangent H hClosed) (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ lieTangent H hClosed) (k : ℕ) (i j : Fin m) :
    |(adMat e X ^ k) i j| ≤ (2 * frobNorm X) ^ k := by
  rw [← frobInner_commIter_eq_adMat_pow e he hspan hX k i j]
  refine (abs_frobInner_le_mul _ _).trans ?_
  rw [he.1 i, one_mul]
  have h := frobNorm_commIter_le X k (e j).1
  rwa [he.1 j, mul_one] at h

/-- Logarithmic remainder `|Real.log (1 - u) + u| ≤ 2 * u ^ 2` for all `0 ≤ u ≤ 3 / 4`. -/
private lemma abs_log_one_sub_add_le_two_sq {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 3 / 4) :
    |Real.log (1 - u) + u| ≤ 2 * u ^ 2 := by
  have hupper : Real.log (1 - u) + u ≤ 0 := by
    have hpos : 0 < 1 - u := by linarith
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.log (1 - x) + x + 2 * x ^ 2) (Set.Icc 0 (3 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 4)) ?_ ?_ ?_
    · refine ((Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) ?_).add
        continuousOn_id).add (continuousOn_const.mul (continuousOn_id.pow 2))
      intro x ⟨_, hx⟩
      dsimp
      exact ne_of_gt (by linarith)
    · intro x hx
      have hx_hi : x < 3 / 4 := (interior_Icc (a := (0 : ℝ)) (b := 3 / 4) ▸ hx).2
      have hpos : (1 - x : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 / (1 - x))) x := by
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
        exact (HasDerivAt.comp (h := fun y : ℝ ↦ 1 - y) x
          (Real.hasDerivAt_log hpos) hsub).congr_deriv (by ring)
      have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) + y + 2 * y ^ 2)
          (-(1 / (1 - x)) + 1 + 4 * x) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x :=
          ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
        exact (hd1.add (hasDerivAt_id' x)).add hp
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨hx0, hx3⟩ := (interior_Icc (a := (0 : ℝ)) (b := 3 / 4) ▸ hx)
      have h1x : 0 < 1 - x := by linarith
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 / (1 - x))) x := by
        have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
        exact (HasDerivAt.comp (h := fun y : ℝ ↦ 1 - y) x
          (Real.hasDerivAt_log h1x.ne') hsub).congr_deriv (by ring)
      have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) + y + 2 * y ^ 2)
          (-(1 / (1 - x)) + 1 + 4 * x) x := by
        have hp : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x :=
          ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
        exact (hd1.add (hasDerivAt_id' x)).add hp
      rw [hd.deriv]
      have halg : -(1 / (1 - x)) + 1 + 4 * x = x * (3 - 4 * x) / (1 - x) := by
        field_simp [h1x.ne']
        ring
      rw [halg]
      exact div_nonneg (mul_nonneg hx0.le (by linarith)) h1x.le
  have hlower0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu3⟩ hu0
  simp only [sub_zero, Real.log_one, add_zero, zero_pow two_ne_zero, mul_zero] at hlower0
  rw [abs_le]
  exact ⟨by linarith, by linarith [sq_nonneg u]⟩

/-- **`HJ4` (`log_haarExpJacobian_expansion`):** Universal positive-curvature expansion of the Haar
    exponential Jacobian on every compact connected simple Lie group `(G, L)`:
    there exists `C > 0` depending only on `L` such that for all `X ∈ lieTangent (carrierRange L)`
    with `frobNorm X.1 ≤ 1 / 10`,
    `|Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2| ≤ C * frobNorm X.1 ^ 4`. -/
theorem log_haarExpJacobian_expansion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ C > 0, ∀ X : lieTangent (carrierRange L) (isClosed_carrierRange L),
      frobNorm X.1 ≤ 1 / 10 →
      |Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2| ≤
        C * frobNorm X.1 ^ 4 := by
  let H := carrierRange L
  let hClosed := isClosed_carrierRange L
  let 𝔤 := lieTangent H hClosed
  let m := Module.finrank ℝ 𝔤
  let e : Fin m → 𝔤 := canonicalLieBasis L
  have he : IsFrobOrthonormal e := isFrobOrthonormal_canonicalLieBasis L
  have hspan := span_canonicalLieBasis L
  have hm3 : 3 ≤ m := three_le_finrank_lieTangent L
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let C_rq : ℝ := 1 + 14 * (m : ℝ) + 9 * (m : ℝ)
  let C_mu : ℝ := (m : ℝ) ^ 2 * (4 + C_rq)
  let C_tot : ℝ := (m : ℝ) * C_rq / 2 + (m : ℝ) * C_mu ^ 2 + 1
  refine ⟨C_tot, by positivity, fun X hX ↦ ?_⟩
  let x : Fin m → ℝ := fun i ↦ frobInner (e i).1 X.1
  have hx : X.1 = linComb e x := hspan X
  let M := jacMat e x
  let A := adMat e X.1
  have hA_skew : Aᵀ = -A := adMat_transpose_eq_neg e (lieTangent_skew X.2)
  let T3 : Matrix (Fin m) (Fin m) ℝ :=
    1 - (1 / 2 : ℝ) • A + (1 / 6 : ℝ) • A ^ 2 - (1 / 24 : ℝ) • A ^ 3
  let RM : Matrix (Fin m) (Fin m) ℝ := M - T3
  have hRM_le : ∀ i j : Fin m, |RM i j| ≤ 3 * frobNorm X.1 ^ 4 := by
    intro i j
    have hent : RM i j = frobInner (e i).1
        (adIntegral X.1 (e j).1 -
          ((e j).1 - (1 / 2 : ℝ) • commIter X.1 1 (e j).1 +
            (1 / 6 : ℝ) • commIter X.1 2 (e j).1 -
            (1 / 24 : ℝ) • commIter X.1 3 (e j).1)) := by
      dsimp [RM, M, T3, jacMat, A]
      rw [← hx]
      have h0 := frobInner_commIter_eq_adMat_pow e he hspan X.2 0 i j
      have h1 := frobInner_commIter_eq_adMat_pow e he hspan X.2 1 i j
      have h2 := frobInner_commIter_eq_adMat_pow e he hspan X.2 2 i j
      have h3 := frobInner_commIter_eq_adMat_pow e he hspan X.2 3 i j
      rw [commIter, pow_zero] at h0
      rw [pow_one] at h1
      rw [frobInner_sub_right, frobInner_sub_right, frobInner_add_right, frobInner_sub_right,
        frobInner_smul_right, frobInner_smul_right, frobInner_smul_right, h0, h1, h2, h3]
    rw [hent]
    refine (abs_frobInner_le_mul _ _).trans ?_
    rw [he.1 i, one_mul]
    have hb := frobNorm_adIntegral_sub_taylor3_le (lieTangent_skew X.2) (e j).1
    rwa [he.1 j, mul_one] at hb
  have hT3_le : ∀ i j : Fin m, |T3 i j| ≤ 2 := by
    intro i j
    dsimp [T3]
    have h0 : |(1 : Matrix (Fin m) (Fin m) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.one_apply_ne hij]; simp
    have h1 := adMat_pow_entry_abs_le e he hspan X.2 1 i j
    have h2 := adMat_pow_entry_abs_le e he hspan X.2 2 i j
    have h3 := adMat_pow_entry_abs_le e he hspan X.2 3 i j
    rw [pow_one] at h1
    have hf0 := frobNorm_nonneg X.1
    have hx1 : 2 * frobNorm X.1 ≤ 1 / 5 := by linarith
    have hx2 : (2 * frobNorm X.1) ^ 2 ≤ 1 / 25 := by nlinarith
    have hx3 : (2 * frobNorm X.1) ^ 3 ≤ 1 / 125 := by nlinarith
    change |A i j| ≤ _ at h1
    change |(A ^ 2) i j| ≤ _ at h2
    change |(A ^ 3) i j| ≤ _ at h3
    have htri1 := abs_sub ((1 : Matrix (Fin m) (Fin m) ℝ) i j - 1 / 2 * A i j + 1 / 6 * (A ^ 2) i j) (1 / 24 * (A ^ 3) i j)
    have htri2 := abs_add_le ((1 : Matrix (Fin m) (Fin m) ℝ) i j - 1 / 2 * A i j) (1 / 6 * (A ^ 2) i j)
    have htri3 := abs_sub ((1 : Matrix (Fin m) (Fin m) ℝ) i j) (1 / 2 * A i j)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri3
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 6)] at htri2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 24)] at htri1
    linarith
  have hT3_tr : T3ᵀ = 1 + (1 / 2 : ℝ) • A + (1 / 6 : ℝ) • A ^ 2 + (1 / 24 : ℝ) • A ^ 3 := by
    dsimp [T3]
    have hA2 : (A ^ 2)ᵀ = A ^ 2 := by
      rw [sq, Matrix.transpose_mul, hA_skew, neg_mul_neg, ← sq]
    have hA3 : (A ^ 3)ᵀ = -(A ^ 3) := by
      have hp3 : A ^ 3 = A ^ 2 * A := pow_succ A 2
      rw [hp3, Matrix.transpose_mul, hA_skew, hA2, Matrix.neg_mul]
      have hcomm : A * A ^ 2 = A ^ 2 * A := by rw [← pow_succ', ← pow_succ]
      rw [hcomm]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, hA_skew, hA2, hA3, smul_neg, sub_neg_eq_add]
  have hT3_prod : T3ᵀ * T3 =
      1 + (1 / 12 : ℝ) • A ^ 2 - (1 / 72 : ℝ) • A ^ 4 - (1 / 576 : ℝ) • A ^ 6 := by
    rw [hT3_tr]
    dsimp [T3]
    ext i j
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have p2 : A * A = A ^ 2 := (sq A).symm
    have p3a : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
    have p3b : A ^ 2 * A = A ^ 3 := (pow_succ A 2).symm
    have p4a : A * A ^ 3 = A ^ 4 := (pow_succ' A 3).symm
    have p4b : A ^ 2 * A ^ 2 = A ^ 4 := (pow_add A 2 2).symm
    have p4c : A ^ 3 * A = A ^ 4 := (pow_succ A 3).symm
    have p5a : A ^ 2 * A ^ 3 = A ^ 5 := (pow_add A 2 3).symm
    have p5b : A ^ 3 * A ^ 2 = A ^ 5 := (pow_add A 3 2).symm
    have p6 : A ^ 3 * A ^ 3 = A ^ 6 := (pow_add A 3 3).symm
    rw [p2, p3a, p3b, p4a, p4b, p4c, p5a, p5b, p6]
    ring
  let Q := Mᵀ * M
  let RQ : Matrix (Fin m) (Fin m) ℝ :=
    -(1 / 72 : ℝ) • A ^ 4 - (1 / 576 : ℝ) • A ^ 6 + T3ᵀ * RM + RMᵀ * T3 + RMᵀ * RM
  have hQ_decomp : Q = 1 + (1 / 12 : ℝ) • A ^ 2 + RQ := by
    have hM_eq : M = T3 + RM := by dsimp [RM]; abel
    dsimp [Q, RQ]
    rw [hM_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hT3_prod]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hRQ_le : ∀ i j : Fin m, |RQ i j| ≤ C_rq * frobNorm X.1 ^ 4 := by
    intro i j
    have ha4 := adMat_pow_entry_abs_le e he hspan X.2 4 i j
    have ha6 := adMat_pow_entry_abs_le e he hspan X.2 6 i j
    have h16 : (2 * frobNorm X.1) ^ 4 = 16 * frobNorm X.1 ^ 4 := by ring
    have h64 : (2 * frobNorm X.1) ^ 6 ≤ 64 * frobNorm X.1 ^ 4 := by
      have hf0 := frobNorm_nonneg X.1
      have hsq : frobNorm X.1 ^ 2 ≤ 1 := by nlinarith
      calc (2 * frobNorm X.1) ^ 6 = (64 * frobNorm X.1 ^ 4) * frobNorm X.1 ^ 2 := by ring
        _ ≤ (64 * frobNorm X.1 ^ 4) * 1 :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (pow_nonneg hf0 4))
        _ = 64 * frobNorm X.1 ^ 4 := mul_one _
    have hT3t_le : ∀ r s : Fin m, |T3ᵀ r s| ≤ 2 := fun r s ↦ hT3_le s r
    have hRMt_le : ∀ r s : Fin m, |RMᵀ r s| ≤ 3 * frobNorm X.1 ^ 4 := fun r s ↦ hRM_le s r
    have hm_nn : 0 ≤ 3 * frobNorm X.1 ^ 4 := mul_nonneg (by positivity) (pow_nonneg (frobNorm_nonneg _) 4)
    have hp1 := matrix_mul_entry_abs_le hm_nn hT3t_le hRM_le i j
    have hp2 := matrix_mul_entry_abs_le (by positivity) hRMt_le hT3_le i j
    have hp3 := matrix_mul_entry_abs_le hm_nn hRMt_le hRM_le i j
    have hX4_le1 : frobNorm X.1 ^ 4 ≤ 1 := by
      have hf0 := frobNorm_nonneg X.1
      exact pow_le_one₀ hf0 (by linarith)
    have hp3' : |(RMᵀ * RM) i j| ≤ 9 * (m : ℝ) * frobNorm X.1 ^ 4 := by
      have hmul : (m : ℝ) * (3 * frobNorm X.1 ^ 4) * (3 * frobNorm X.1 ^ 4) ≤
          9 * (m : ℝ) * frobNorm X.1 ^ 4 := by
        calc (m : ℝ) * (3 * frobNorm X.1 ^ 4) * (3 * frobNorm X.1 ^ 4)
            = (9 * (m : ℝ) * frobNorm X.1 ^ 4) * frobNorm X.1 ^ 4 := by ring
          _ ≤ (9 * (m : ℝ) * frobNorm X.1 ^ 4) * 1 :=
              mul_le_mul_of_nonneg_left hX4_le1
                (mul_nonneg (by positivity) (pow_nonneg (frobNorm_nonneg _) 4))
          _ = 9 * (m : ℝ) * frobNorm X.1 ^ 4 := mul_one _
      exact hp3.trans hmul
    change |(A ^ 4) i j| ≤ _ at ha4
    change |(A ^ 6) i j| ≤ _ at ha6
    dsimp [RQ, C_rq]
    have t1 := abs_add_le
      (-(1 / 72 : ℝ) * (A ^ 4) i j - 1 / 576 * (A ^ 6) i j + (T3ᵀ * RM) i j + (RMᵀ * T3) i j)
      ((RMᵀ * RM) i j)
    have t2 := abs_add_le
      (-(1 / 72 : ℝ) * (A ^ 4) i j - 1 / 576 * (A ^ 6) i j + (T3ᵀ * RM) i j) ((RMᵀ * T3) i j)
    have t3 := abs_add_le (-(1 / 72 : ℝ) * (A ^ 4) i j - 1 / 576 * (A ^ 6) i j) ((T3ᵀ * RM) i j)
    have t4 := abs_sub (-(1 / 72 : ℝ) * (A ^ 4) i j) (1 / 576 * (A ^ 6) i j)
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 72),
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 576)] at t4
    nlinarith [mul_nonneg hm_pos.le (pow_nonneg (frobNorm_nonneg X.1) 4),
      pow_nonneg (frobNorm_nonneg X.1) 4]
  have h1subQ_le : ∀ i j : Fin m, |(1 - Q) i j| ≤ (4 + C_rq) * frobNorm X.1 ^ 2 := by
    intro i j
    have heq : (1 - Q) i j = -(1 / 12 : ℝ) * (A ^ 2) i j - RQ i j := by
      rw [hQ_decomp]
      change (1 : Matrix (Fin m) (Fin m) ℝ) i j -
        ((1 : Matrix (Fin m) (Fin m) ℝ) i j + (1 / 12 : ℝ) * (A ^ 2) i j + RQ i j) = _
      ring
    rw [heq]
    have ha2 := adMat_pow_entry_abs_le e he hspan X.2 2 i j
    have ha2' : |(A ^ 2) i j| ≤ 4 * frobNorm X.1 ^ 2 := by
      have h4 : (2 * frobNorm X.1) ^ 2 = 4 * frobNorm X.1 ^ 2 := by ring
      dsimp [A]
      linarith
    have hrq := hRQ_le i j
    have hX2_le1 : frobNorm X.1 ^ 2 ≤ 1 := pow_le_one₀ (frobNorm_nonneg _) (by linarith)
    have hrq2 : |RQ i j| ≤ C_rq * frobNorm X.1 ^ 2 := by
      refine hrq.trans ?_
      calc C_rq * frobNorm X.1 ^ 4 = (C_rq * frobNorm X.1 ^ 2) * frobNorm X.1 ^ 2 := by ring
        _ ≤ (C_rq * frobNorm X.1 ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hX2_le1
              (mul_nonneg (by positivity) (sq_nonneg _))
        _ = C_rq * frobNorm X.1 ^ 2 := mul_one _
    have htri := abs_sub (-(1 / 12 : ℝ) * (A ^ 2) i j) (RQ i j)
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 12)] at htri
    linarith [sq_nonneg (frobNorm X.1)]
  let hQ := symm_gram_isHermitian M
  let μ : Fin m → ℝ := fun k ↦ 1 - hQ.eigenvalues k
  have hμ_bounds : ∀ k : Fin m, 0 ≤ μ k ∧ μ k ≤ 3 / 4 ∧ μ k ≤ C_mu * frobNorm X.1 ^ 2 := by
    intro k
    obtain ⟨h0, h1, h4⟩ := jacMat_gram_eigenvalue_bounds e he hspan X x hx k
    have h4' := h4 hX
    refine ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith, ?_⟩
    let v : Fin m → ℝ := (hQ.eigenvectorBasis k).ofLp
    have hv_abs : ∀ i : Fin m, |v i| ≤ 1 := by
      intro i
      have hn : ‖hQ.eigenvectorBasis k‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 k
      have hsq := EuclideanSpace.real_norm_sq_eq (hQ.eigenvectorBasis k)
      rw [hn, one_pow] at hsq
      have hsingle : (v i) ^ 2 ≤ ∑ l : Fin m, (v l) ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin m ↦ (v l) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      rw [← hsq, ← sq_abs] at hsingle
      nlinarith [abs_nonneg (v i)]
    have hμ_dot : μ k = ∑ i : Fin m, ∑ j : Fin m, v i * (1 - Q) i j * v j := by
      have hv_sq : ∑ i : Fin m, (v i) ^ 2 = 1 := by
        have hn : ‖hQ.eigenvectorBasis k‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 k
        have hsq := EuclideanSpace.real_norm_sq_eq (hQ.eigenvectorBasis k)
        rw [hn, one_pow] at hsq
        exact hsq.symm
      have heig := hQ.eigenvalues_eq k
      simp only [RCLike.re_to_real, star_trivial, dotProduct, Matrix.mulVec] at heig
      dsimp [μ, Q] at heig ⊢
      rw [heig]
      have h1_dot : (1 : ℝ) = ∑ i : Fin m, ∑ j : Fin m, v i * (1 : Matrix (Fin m) (Fin m) ℝ) i j * v j := by
        rw [← hv_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [Matrix.one_apply_eq]; ring
        · intro j _ hji; rw [Matrix.one_apply_ne (Ne.symm hji)]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      nth_rw 1 [h1_dot]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change v i * (1 : Matrix (Fin m) (Fin m) ℝ) i j * v j - v i * ((Mᵀ * M) i j * v j) =
        v i * ((1 : Matrix (Fin m) (Fin m) ℝ) i j - (Mᵀ * M) i j) * v j
      ring
    rw [hμ_dot]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ i : Fin m, |∑ j : Fin m, v i * (1 - Q) i j * v j|
        ≤ ∑ _i : Fin m, (m : ℝ) * ((4 + C_rq) * frobNorm X.1 ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j : Fin m, |v i * (1 - Q) i j * v j|
              ≤ ∑ _j : Fin m, (4 + C_rq) * frobNorm X.1 ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_mul]
                have hvi := hv_abs i
                have hvj := hv_abs j
                have hq := h1subQ_le i j
                have hp1 : |v i| * |(1 - Q) i j| ≤ 1 * ((4 + C_rq) * frobNorm X.1 ^ 2) :=
                  mul_le_mul hvi hq (abs_nonneg _) zero_le_one
                have hp2 : (|v i| * |(1 - Q) i j|) * |v j| ≤
                    ((4 + C_rq) * frobNorm X.1 ^ 2) * 1 :=
                  mul_le_mul (by linarith) hvj (abs_nonneg _)
                    (mul_nonneg (by positivity) (sq_nonneg _))
                linarith
            _ = (m : ℝ) * ((4 + C_rq) * frobNorm X.1 ^ 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = C_mu * frobNorm X.1 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C_mu]; ring
  have h2log : 2 * Real.log (haarExpJacobian X) = ∑ k : Fin m, Real.log (1 - μ k) := by
    have hpos := haarExpJacobian_pos hX
    have hdet_sq : haarExpJacobian X ^ 2 = Q.det := by
      calc haarExpJacobian X ^ 2
          = M.det ^ 2 := by rw [haarExpJacobian_eq_det_jacMat e he hspan X x hx]
        _ = Mᵀ.det * M.det := by rw [sq, Matrix.det_transpose]
        _ = Q.det := (Matrix.det_mul Mᵀ M).symm
    have hprod_pos : ∀ k ∈ (Finset.univ : Finset (Fin m)), 0 < hQ.eigenvalues k := fun k _ ↦ by
      have := (jacMat_gram_eigenvalue_bounds e he hspan X x hx k).2.2 hX
      linarith
    have hlog_sq : Real.log (haarExpJacobian X ^ 2) = 2 * Real.log (haarExpJacobian X) := by
      rw [Real.log_pow]; ring
    rw [← hlog_sq, hdet_sq, hQ.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod fun k hk ↦ (hprod_pos k hk).ne']
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [μ]; congr 1; ring
  have hsum_μ : ∑ k : Fin m, μ k = (killingRatio L / 12) * frobNorm X.1 ^ 2 - RQ.trace := by
    have htr_eigs : ∑ k : Fin m, hQ.eigenvalues k = Q.trace := by
      have h := hQ.trace_eq_sum_eigenvalues
      simpa using h.symm
    have hsum1 : ∑ k : Fin m, μ k = (m : ℝ) - Q.trace := by
      dsimp [μ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, htr_eigs]
    have htr_Q : Q.trace = (m : ℝ) + (1 / 12 : ℝ) * (A ^ 2).trace + RQ.trace := by
      rw [hQ_decomp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
        Matrix.trace_smul, smul_eq_mul]
    have htr_A2 : (A ^ 2).trace = -(killingRatio L * frobNorm X.1 ^ 2) := by
      have hk := killingBilinear_eq_neg_trace_adMat (fun _ hW ↦ lieTangent_skew hW)
        (fun _ hA _ hB ↦ lieTangent_commutator_mem hA hB) e hspan X.2 (Y := X.1)
      have hc := adjointCasimirSq_eq_killingRatio L e hspan X.2
      rw [killingBilinear_self_eq_adjointCasimirSq, hc] at hk
      rw [sq]
      dsimp [A]
      linarith
    rw [hsum1, htr_Q, htr_A2]
    ring
  have htr_RQ_le : |RQ.trace| ≤ (m : ℝ) * C_rq * frobNorm X.1 ^ 4 := by
    unfold Matrix.trace
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin m, |RQ.diag i|
        ≤ ∑ _i : Fin m, C_rq * frobNorm X.1 ^ 4 := Finset.sum_le_sum fun i _ ↦ hRQ_le i i
      _ = (m : ℝ) * C_rq * frobNorm X.1 ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlog_sum_le : |∑ k : Fin m, (Real.log (1 - μ k) + μ k)| ≤
      2 * (m : ℝ) * C_mu ^ 2 * frobNorm X.1 ^ 4 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin m, |Real.log (1 - μ k) + μ k|
        ≤ ∑ _k : Fin m, 2 * (C_mu * frobNorm X.1 ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          obtain ⟨h0, h3, hmu⟩ := hμ_bounds k
          have hlog := abs_log_one_sub_add_le_two_sq h0 h3
          have hsq := pow_le_pow_left₀ h0 hmu 2
          linarith
      _ = 2 * (m : ℝ) * C_mu ^ 2 * frobNorm X.1 ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hident : 2 * (Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2) =
      (∑ k : Fin m, (Real.log (1 - μ k) + μ k)) + RQ.trace := by
    rw [Finset.sum_add_distrib, ← h2log, hsum_μ]
    ring
  have h2abs : 2 * |Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2| ≤
      2 * C_tot * frobNorm X.1 ^ 4 := by
    have h1 : 2 * |Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2| =
        |2 * (Real.log (haarExpJacobian X) + (killingRatio L / 24) * frobNorm X.1 ^ 2)| := by
      have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [abs_mul, h2]
    rw [h1, hident]
    have htri := abs_add_le (∑ k : Fin m, (Real.log (1 - μ k) + μ k)) RQ.trace
    dsimp [C_tot]
    linarith [pow_nonneg (frobNorm_nonneg X.1) 4]
  linarith

end TaylorAndSimpleGroupHJ4

end CurvatureAndHJ4

/-!
## Step 4: Binding `probHaar` and `linkHaar4D` via Local Translation and Inversion Uniqueness (`HJ5` & `HJ6`)

We now push the Euclidean Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin m)` forward along an
orthonormal basis of `𝔥 = lieTangent H hClosed` to define the Frobenius Lebesgue measure `lieLebesgue`,
independent of which Frobenius-orthonormal basis is chosen (`lieLebesgue_eq_map_of_orthonormal`).

Near the identity `1 ∈ H`, right multiplication `exp(X) ↦ exp(X) * y` pulls back to a chart map `T_y`
on `EuclideanSpace ℝ (Fin m)` whose Fréchet derivative has determinant `± J(x) / J(T_y x)` because
`Ad(y⁻¹)` preserves `frobInner` (`|det Ad(y⁻¹)| = 1`). Applying the Euclidean change-of-variables
formula (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`) proves local right-invariance
of the `J`-weighted chart integral, while `det_jacMat_neg` provides inversion symmetry. Combining right
invariance and inversion of the chart integral with left invariance of `probHaar H` via Fubini's
theorem locks the two functionals together up to a positive constant `haarChartConst H hClosed > 0`,
establishing `probHaar_expBall_eq_integral_jacobian` (`HJ5`) and its single-link lattice Fubini lift
`linkHaar4D_link_expBall_eq` (`HJ6`).
-/

section HaarChartMeasureAndHJ5

section EuclideanMatrixBridge

/-- Continuous linear endomorphism of `EuclideanSpace ℝ (Fin m)` represented by `M : Matrix (Fin m) (Fin m) ℝ`. -/
def euclLinOfMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap (Matrix.toLin' M))).comp
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap

@[simp]
theorem euclLinOfMat_ofLp {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (euclLinOfMat M x).ofLp = M.mulVec x.ofLp := rfl

theorem euclLinOfMat_comp {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ) :
    (euclLinOfMat M₁).comp (euclLinOfMat M₂) = euclLinOfMat (M₁ * M₂) := by
  ext x i
  change (M₁.mulVec (M₂.mulVec x.ofLp)) i = ((M₁ * M₂).mulVec x.ofLp) i
  rw [Matrix.mulVec_mulVec]

theorem det_euclLinOfMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (euclLinOfMat M).det = M.det := by
  let φ : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.symm
  change LinearMap.det (φ.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ φ.symm.toLinearMap) = M.det
  rw [LinearMap.det_conj (Matrix.toLin' M) φ, LinearMap.det_toLin']

end EuclideanMatrixBridge

section ChartDefinitions

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- Dimension `m = finrank ℝ (lieTangent H hClosed)`. -/
abbrev lieDimSubgroup : ℕ :=
  Module.finrank ℝ (lieTangent H hClosed)

/-- Canonical Frobenius-orthonormal spanning basis of `lieTangent H hClosed`. -/
def lieBasis : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed :=
  Classical.choose (exists_frobOrthonormal_basis (lieTangent H hClosed))

theorem isFrobOrthonormal_lieBasis :
    IsFrobOrthonormal (lieBasis H hClosed) :=
  (Classical.choose_spec (exists_frobOrthonormal_basis (lieTangent H hClosed))).1

theorem span_lieBasis :
    ∀ w : lieTangent H hClosed,
      w.1 = linComb (lieBasis H hClosed) (fun i ↦ frobInner (lieBasis H hClosed i).1 w.1) :=
  (Classical.choose_spec (exists_frobOrthonormal_basis (lieTangent H hClosed))).2

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin m) ≃L[ℝ] lieTangent H hClosed` induced by any
    Frobenius-orthonormal spanning basis `e`. -/
def basisEuclEquiv {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ≃L[ℝ] lieTangent H hClosed :=
  LinearEquiv.toContinuousLinearEquiv
    ((EuclideanSpace.equiv (Fin (lieDimSubgroup H hClosed)) ℝ).toLinearEquiv.trans
      (basisCoordEquiv e he hspan))

@[simp]
theorem basisEuclEquiv_val {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    (basisEuclEquiv e he hspan x).1 = linComb e x.ofLp := rfl

@[simp]
theorem basisEuclEquiv_symm_ofLp {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (Y : lieTangent H hClosed) (i : Fin (lieDimSubgroup H hClosed)) :
    ((basisEuclEquiv e he hspan).symm Y).ofLp i = frobInner (e i).1 Y.1 := rfl

theorem frobNorm_basisEuclEquiv {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
    {hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}
    (e : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1))
    (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    frobNorm (basisEuclEquiv e he hspan x).1 = ‖x‖ := by
  rw [basisEuclEquiv_val]
  have hsq : frobNorm (linComb e x.ofLp) ^ 2 = ‖x‖ ^ 2 := by
    rw [frobNorm_linComb_sq he x.ofLp, EuclideanSpace.real_norm_sq_eq x]
  nlinarith [frobNorm_nonneg (linComb e x.ofLp), norm_nonneg x]

/-- Canonical chart `EuclideanSpace ℝ (Fin m) ≃L[ℝ] lieTangent H hClosed`. -/
def chartToLie :
    EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ≃L[ℝ] lieTangent H hClosed :=
  basisEuclEquiv (lieBasis H hClosed) (isFrobOrthonormal_lieBasis H hClosed)
    (span_lieBasis H hClosed)

@[simp]
theorem frobNorm_chartToLie (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    frobNorm (chartToLie H hClosed x).1 = ‖x‖ :=
  frobNorm_basisEuclEquiv (lieBasis H hClosed) (isFrobOrthonormal_lieBasis H hClosed)
    (span_lieBasis H hClosed) x

/-- The canonical Frobenius Lebesgue measure on `lieTangent H hClosed`. -/
def lieLebesgue : Measure (lieTangent H hClosed) :=
  Measure.map (chartToLie H hClosed) volume

/-- Basis-independence of `lieLebesgue`: pushing `volume` forward along ANY Frobenius-orthonormal
    spanning basis of `lieTangent H hClosed` produces the exact same measure `lieLebesgue H hClosed`. -/
theorem lieLebesgue_eq_map_of_orthonormal
    (e : Fin (lieDimSubgroup H hClosed) → lieTangent H hClosed)
    (he : IsFrobOrthonormal e)
    (hspan : ∀ w : lieTangent H hClosed, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) :
    Measure.map (basisEuclEquiv e he hspan) volume = lieLebesgue H hClosed := by
  let ψ₁ := chartToLie H hClosed
  let ψ₂ := basisEuclEquiv e he hspan
  let iso : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
    { toLinearEquiv := ψ₂.toLinearEquiv.trans ψ₁.symm.toLinearEquiv
      norm_map' := fun x ↦ by
        have h1 : frobNorm (ψ₁ (ψ₁.symm (ψ₂ x))).1 = ‖ψ₁.symm (ψ₂ x)‖ :=
          frobNorm_chartToLie H hClosed (ψ₁.symm (ψ₂ x))
        rw [ψ₁.apply_symm_apply] at h1
        have h2 := frobNorm_basisEuclEquiv e he hspan x
        exact h1.symm.trans h2 }
  have hcomp : (ψ₂ : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) → lieTangent H hClosed) =
      ψ₁ ∘ iso := by
    funext x
    exact (ψ₁.apply_symm_apply (ψ₂ x)).symm
  rw [hcomp, ← Measure.map_map ψ₁.continuous.measurable iso.continuous.measurable,
    iso.measurePreserving.map_eq]
  rfl

/-- Open Frobenius ball `{X ∈ 𝔥 | frobNorm X.1 < r}` in `lieTangent H hClosed`. -/
def lieBall (r : ℝ) : Set (lieTangent H hClosed) :=
  {X : lieTangent H hClosed | frobNorm X.1 < r}

/-- Exponential map `expLie H hClosed : lieTangent H hClosed → H`. -/
def expLie (X : lieTangent H hClosed) : H :=
  ⟨expUnitary X.1 X.2.1, lieTangent_exp_one_mem X.2⟩

/-- Image `expBall H hClosed r = expLie '' lieBall H hClosed r` of the Frobenius ball of radius `r`. -/
def expBall (r : ℝ) : Set H :=
  expLie H hClosed '' lieBall H hClosed r

theorem continuous_expLie : Continuous (expLie H hClosed) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact continuous_matrix_exp.comp continuous_subtype_val

@[simp]
theorem expLie_zero : expLie H hClosed 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.exp (0 : Matrix (Fin d) (Fin d) ℂ) = 1
  exact NormedSpace.exp_zero

theorem expLie_neg (X : lieTangent H hClosed) :
    expLie H hClosed (-X) = (expLie H hClosed X)⁻¹ := by
  apply Subtype.ext
  exact expUnitary_neg X.1 X.2.1

theorem chartToLie_image_ball (r : ℝ) :
    chartToLie H hClosed '' Metric.ball 0 r = lieBall H hClosed r := by
  ext X
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    change frobNorm (chartToLie H hClosed x).1 < r
    rwa [frobNorm_chartToLie]
  · intro hX
    refine ⟨(chartToLie H hClosed).symm X, ?_, (chartToLie H hClosed).apply_symm_apply X⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hn := frobNorm_chartToLie H hClosed ((chartToLie H hClosed).symm X)
    rw [(chartToLie H hClosed).apply_symm_apply X] at hn
    rw [← hn]
    exact hX

theorem measurableSet_lieBall (r : ℝ) : MeasurableSet (lieBall H hClosed r) := by
  have hopen : IsOpen (lieBall H hClosed r) :=
    isOpen_lt (continuous_frobNorm.comp continuous_subtype_val) continuous_const
  exact hopen.measurableSet

/-- Pulling back a `lieLebesgue` integral over `lieBall H hClosed r` to `EuclideanSpace ℝ (Fin m)`. -/
theorem setIntegral_lieLebesgue_lieBall (r : ℝ) (g : lieTangent H hClosed → ℝ) :
    (∫ X in lieBall H hClosed r, g X ∂(lieLebesgue H hClosed)) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) r,
        g (chartToLie H hClosed x) ∂volume := by
  unfold lieLebesgue
  have hemb : MeasurableEmbedding (chartToLie H hClosed) :=
    (chartToLie H hClosed).toHomeomorph.measurableEmbedding
  rw [← chartToLie_image_ball H hClosed r, hemb.setIntegral_map,
    Set.preimage_image_eq _ (chartToLie H hClosed).injective]

end ChartDefinitions

section LocalChartCalculus

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

private def deltaRaw : ℝ :=
  min (Classical.choose (exists_ball_subset_exp_lieTangent H hClosed)) (1 / 20)

private lemma deltaRaw_pos : 0 < deltaRaw H hClosed :=
  lt_min (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hClosed)).1 (by norm_num)

private lemma deltaRaw_le : deltaRaw H hClosed ≤ 1 / 20 :=
  min_le_right _ _

private def rBase : ℝ :=
  deltaRaw H hClosed / 20

private lemma rBase_pos : 0 < rBase H hClosed := by
  unfold rBase
  exact div_pos (deltaRaw_pos H hClosed) (by norm_num)

private lemma rBase_le : rBase H hClosed ≤ 1 / 400 := by
  unfold rBase
  linarith [deltaRaw_le H hClosed]

/-- Canonical positive exponential-chart radius `haarChartRadius H hClosed > 0` (`≤ 1 / 3600`). -/
def haarChartRadius : ℝ :=
  rBase H hClosed / 9

theorem haarChartRadius_pos : 0 < haarChartRadius H hClosed := by
  unfold haarChartRadius
  exact div_pos (rBase_pos H hClosed) (by norm_num)

theorem haarChartRadius_le_tenth : haarChartRadius H hClosed ≤ 1 / 10 := by
  unfold haarChartRadius
  linarith [rBase_le H hClosed]

/-- Euclidean chart map `expEucl H hClosed : EuclideanSpace ℝ (Fin m) → H`. -/
def expEucl (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) : H :=
  expLie H hClosed (chartToLie H hClosed x)

theorem continuous_expEucl : Continuous (expEucl H hClosed) :=
  (continuous_expLie H hClosed).comp (chartToLie H hClosed).continuous

@[simp]
theorem expEucl_zero : expEucl H hClosed 0 = 1 := by
  unfold expEucl
  rw [map_zero, expLie_zero]

theorem expEucl_zero_mat :
    (((expEucl H hClosed 0).1 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [expEucl_zero]
  rfl

theorem expEucl_neg (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    expEucl H hClosed (-x) = (expEucl H hClosed x)⁻¹ := by
  unfold expEucl
  rw [map_neg, expLie_neg]

theorem expEucl_image_ball (r : ℝ) :
    expEucl H hClosed '' Metric.ball 0 r = expBall H hClosed r := by
  unfold expEucl expBall
  rw [← Set.image_image, chartToLie_image_ball]

/-- Injectivity of `expLie` on `frobNorm X.1 ≤ 1 / 10`. -/
theorem expLie_inj_tenth {X₁ X₂ : lieTangent H hClosed}
    (h₁ : frobNorm X₁.1 ≤ 1 / 10) (h₂ : frobNorm X₂.1 ≤ 1 / 10)
    (heq : expLie H hClosed X₁ = expLie H hClosed X₂) : X₁ = X₂ := by
  have hexp : NormedSpace.exp X₁.1 = NormedSpace.exp X₂.1 :=
    congrArg (fun g : H ↦ (g.1 : Matrix (Fin d) (Fin d) ℂ)) heq
  have hlip := (exp_biLipschitz_tenth h₁ h₂).1
  rw [hexp, sub_self, frobNorm_zero] at hlip
  have h0 : frobNorm (X₁.1 - X₂.1) = 0 := le_antisymm (by linarith) (frobNorm_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (frobNorm_eq_zero.mp h0))

/-- Bi-Lipschitz inequalities for `expEucl` on `‖x‖ ≤ 1 / 10`. -/
theorem expEucl_biLipschitz_tenth {x₁ x₂ : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (h₁ : ‖x₁‖ ≤ 1 / 10) (h₂ : ‖x₂‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) * ‖x₁ - x₂‖ ≤
        frobNorm (((expEucl H hClosed x₁).1 : Matrix (Fin d) (Fin d) ℂ) -
          ((expEucl H hClosed x₂).1 : Matrix (Fin d) (Fin d) ℂ)) ∧
      frobNorm (((expEucl H hClosed x₁).1 : Matrix (Fin d) (Fin d) ℂ) -
          ((expEucl H hClosed x₂).1 : Matrix (Fin d) (Fin d) ℂ)) ≤
        (3 / 2 : ℝ) * ‖x₁ - x₂‖ := by
  have hn1 : frobNorm (chartToLie H hClosed x₁).1 ≤ 1 / 10 := by
    rwa [frobNorm_chartToLie]
  have hn2 : frobNorm (chartToLie H hClosed x₂).1 ≤ 1 / 10 := by
    rwa [frobNorm_chartToLie]
  have hn_sub : frobNorm ((chartToLie H hClosed x₁).1 - (chartToLie H hClosed x₂).1) =
      ‖x₁ - x₂‖ := by
    rw [← Submodule.coe_sub, ← map_sub, frobNorm_chartToLie]
  have hlip := exp_biLipschitz_tenth hn1 hn2
  rw [hn_sub] at hlip
  exact hlip

theorem expEucl_sub_one_le {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : ‖x‖ ≤ 1 / 10) :
    frobNorm (((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ 1 / 10 := by
    rw [norm_zero]; norm_num
  have hlip := (expEucl_biLipschitz_tenth H hClosed (x₁ := x) (x₂ := 0) hx h0).2
  rwa [expEucl_zero_mat H hClosed, sub_zero] at hlip

theorem expEucl_inj_tenth {x₁ x₂ : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (h₁ : ‖x₁‖ ≤ 1 / 10) (h₂ : ‖x₂‖ ≤ 1 / 10)
    (heq : expEucl H hClosed x₁ = expEucl H hClosed x₂) : x₁ = x₂ := by
  have hlip := (expEucl_biLipschitz_tenth H hClosed h₁ h₂).1
  rw [heq, sub_self, frobNorm_zero] at hlip
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

open Classical in
/-- Local inverse logarithm `logVec H hClosed : H → EuclideanSpace ℝ (Fin m)` on `‖x‖ ≤ 1 / 10`. -/
def logVec (g : H) : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
  if hex : ∃ x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)),
      ‖x‖ ≤ 1 / 10 ∧ expEucl H hClosed x = g
  then Classical.choose hex else 0

theorem logVec_expEucl {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : ‖x‖ ≤ 1 / 10) :
    logVec H hClosed (expEucl H hClosed x) = x := by
  unfold logVec
  split_ifs with hex
  · obtain ⟨hx', heq'⟩ := Classical.choose_spec hex
    exact expEucl_inj_tenth H hClosed hx' hx heq'
  · exact absurd ⟨x, hx, rfl⟩ hex

theorem expEucl_logVec_of_lt_deltaRaw {g : H}
    (hg : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < deltaRaw H hClosed) :
    ‖logVec H hClosed g‖ ≤ 2 * frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ∧
      ‖logVec H hClosed g‖ ≤ 1 / 10 ∧
      expEucl H hClosed (logVec H hClosed g) = g := by
  have hlt0 : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) <
      Classical.choose (exists_ball_subset_exp_lieTangent H hClosed) :=
    hg.trans_le (min_le_left _ _)
  obtain ⟨P, hP, hP_le, hP_eq⟩ :=
    (Classical.choose_spec (exists_ball_subset_exp_lieTangent H hClosed)).2 g.1 g.2 hlt0
  let xP := (chartToLie H hClosed).symm ⟨P, hP⟩
  have hxP_norm : ‖xP‖ = frobNorm P := by
    have h := frobNorm_chartToLie H hClosed xP
    rw [(chartToLie H hClosed).apply_symm_apply] at h
    exact h.symm
  have hxP_tenth : ‖xP‖ ≤ 1 / 10 := by
    rw [hxP_norm]
    have hd := deltaRaw_le H hClosed
    linarith
  have hexp_xP : expEucl H hClosed xP = g := by
    apply Subtype.ext
    apply Subtype.ext
    have hg_mat : (g.1 : Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp P :=
      congrArg Subtype.val hP_eq
    rw [hg_mat]
    change NormedSpace.exp (chartToLie H hClosed xP).1 = NormedSpace.exp P
    exact congrArg (fun M ↦ NormedSpace.exp M)
      (congrArg Subtype.val ((chartToLie H hClosed).apply_symm_apply ⟨P, hP⟩))
  have hlog : logVec H hClosed g = xP := by
    rw [← hexp_xP, logVec_expEucl H hClosed hxP_tenth]
  rw [hlog, hxP_norm]
  exact ⟨hP_le, by rw [← hxP_norm]; exact hxP_tenth, hexp_xP⟩

/-- Every `expBall H hClosed r` with `r ≤ 5 * rBase H hClosed` is an open subset of `H`. -/
theorem isOpen_expBall_of_le {r : ℝ} (hr : r ≤ 5 * rBase H hClosed) :
    IsOpen (expBall H hClosed r) := by
  rw [isOpen_iff_mem_nhds]
  rintro g₀ ⟨X₀, hX₀_ball, rfl⟩
  let x₀ := (chartToLie H hClosed).symm X₀
  have hx₀_eq : expEucl H hClosed x₀ = expLie H hClosed X₀ := by
    unfold expEucl; rw [(chartToLie H hClosed).apply_symm_apply]
  have hx₀_lt : ‖x₀‖ < r := by
    have hn := frobNorm_chartToLie H hClosed x₀
    rw [(chartToLie H hClosed).apply_symm_apply] at hn
    rw [← hn]
    exact hX₀_ball
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg x₀) hx₀_lt
  have hx₀_tenth : ‖x₀‖ ≤ 1 / 10 := by
    linarith [rBase_le H hClosed]
  let ε : ℝ := min ((r - ‖x₀‖) / 2) (deltaRaw H hClosed / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (deltaRaw_pos H hClosed) (by norm_num))
  let U_nhd : Set H :=
    {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
      ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ)) < ε}
  have hU_open : IsOpen U_nhd :=
    isOpen_lt (continuous_frobNorm.comp
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)) continuous_const
  have hg₀_U : expLie H hClosed X₀ ∈ U_nhd := by
    change frobNorm (_ - _) < ε
    simpa using hε_pos
  refine Filter.mem_of_superset (hU_open.mem_nhds hg₀_U) fun g hg ↦ ?_
  have hg₀_1 : frobNorm (((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
      (3 / 2 : ℝ) * ‖x₀‖ := by
    rw [← hx₀_eq]
    exact expEucl_sub_one_le H hClosed hx₀_tenth
  have hg_1 : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < deltaRaw H hClosed := by
    have hsplit : (g.1 : Matrix (Fin d) (Fin d) ℂ) - 1 =
        ((g.1 : Matrix (Fin d) (Fin d) ℂ) - ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ)) +
          (((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by abel
    have htri := frobNorm_add_le
      ((g.1 : Matrix (Fin d) (Fin d) ℂ) - ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ))
      (((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ) - 1)
    rw [← hsplit] at htri
    have hg_ε : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
        ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ)) <
        deltaRaw H hClosed / 4 := lt_of_lt_of_le hg (min_le_right _ _)
    have hr_del : 5 * rBase H hClosed = deltaRaw H hClosed / 4 := by
      unfold rBase; ring
    linarith
  obtain ⟨_, hx_tenth, hx_exp⟩ := expEucl_logVec_of_lt_deltaRaw H hClosed hg_1
  have hdist : (1 / 2 : ℝ) * ‖logVec H hClosed g - x₀‖ ≤
      frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
        ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ)) := by
    have hlip := (expEucl_biLipschitz_tenth H hClosed hx_tenth hx₀_tenth).1
    rwa [hx_exp, hx₀_eq] at hlip
  have hg_r : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
      ((expLie H hClosed X₀).1 : Matrix (Fin d) (Fin d) ℂ)) <
      (r - ‖x₀‖) / 2 := lt_of_lt_of_le hg (min_le_left _ _)
  have hlt_r : ‖logVec H hClosed g‖ < r := by
    have htri : ‖logVec H hClosed g‖ ≤ ‖x₀‖ + ‖logVec H hClosed g - x₀‖ := by
      simpa using norm_add_le x₀ (logVec H hClosed g - x₀)
    linarith
  rw [← expEucl_image_ball]
  exact ⟨logVec H hClosed g, by simpa using hlt_r, hx_exp⟩

theorem isOpen_expBall {r : ℝ} (hr : r ≤ haarChartRadius H hClosed) :
    IsOpen (expBall H hClosed r) :=
  isOpen_expBall_of_le H hClosed (hr.trans (by unfold haarChartRadius; linarith [rBase_pos H hClosed]))

theorem measurableSet_expBall {r : ℝ} (hr : r ≤ haarChartRadius H hClosed) :
    MeasurableSet (expBall H hClosed r) :=
  (isOpen_expBall H hClosed hr).measurableSet

/-- Right translation in the chart: `rightTransChart H hClosed y x = logVec (expEucl x * y)`. -/
def rightTransChart (y : H) (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
  logVec H hClosed (expEucl H hClosed x * y)

/-- Adjoint action matrix of `u ∈ H` in `lieBasis H hClosed`. -/
def adGroupMat (u : H) :
    Matrix (Fin (lieDimSubgroup H hClosed)) (Fin (lieDimSubgroup H hClosed)) ℝ :=
  fun i j ↦ frobInner (lieBasis H hClosed i).1
    (u.1.1 * (lieBasis H hClosed j).1 * u.1.1ᴴ)

private lemma adGroupMat_orth (u : H) :
    (adGroupMat H hClosed u)ᵀ * adGroupMat H hClosed u = 1 := by
  set e := lieBasis H hClosed
  have he := isFrobOrthonormal_lieBasis H hClosed
  have hspan := span_lieBasis H hClosed
  ext i j
  rw [Matrix.mul_apply]
  have hmem : u.1.1 * (e i).1 * u.1.1ᴴ ∈ lieTangent H hClosed :=
    lieTangent_ad_mem u.2 (e i).2
  have hp := frobInner_parseval hspan hmem (u.1.1 * (e j).1 * u.1.1ᴴ)
  have hinv := frobInner_unitary_conj u.1 (e i).1 (e j).1
  have hsum : (∑ l, (adGroupMat H hClosed u)ᵀ i l * adGroupMat H hClosed u l j) =
      frobInner (e i).1 (e j).1 := by
    rw [← hinv, hp]
    rfl
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, frobInner_self_eq_frobNorm_sq, he.1 i, one_pow]
  · rw [Matrix.one_apply_ne hij]
    exact he.2 i j hij

private lemma abs_det_adGroupMat (u : H) :
    |(adGroupMat H hClosed u).det| = 1 := by
  have hsq : |(adGroupMat H hClosed u).det| ^ 2 = 1 := by
    rw [sq_abs]
    calc (adGroupMat H hClosed u).det ^ 2
        = (adGroupMat H hClosed u)ᵀ.det * (adGroupMat H hClosed u).det := by
            rw [Matrix.det_transpose, sq]
      _ = ((adGroupMat H hClosed u)ᵀ * adGroupMat H hClosed u).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [adGroupMat_orth H hClosed u, Matrix.det_one]
  nlinarith [abs_nonneg (adGroupMat H hClosed u).det]

/-- Fréchet derivative matrix `(jacMat x')⁻¹ * adGroupMat y⁻¹ * jacMat x` of `rightTransChart y` at `x`. -/
def rightTransDerivCLM (y : H) (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) →L[ℝ]
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
  let e := lieBasis H hClosed
  let x' := rightTransChart H hClosed y x
  euclLinOfMat ((jacMat e x'.ofLp)⁻¹ * adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp)

/-- Euclidean Jacobian function `jacEucl H hClosed x = haarExpJacobian (chartToLie x)`. -/
def jacEucl (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) : ℝ :=
  haarExpJacobian (chartToLie H hClosed x)

theorem jacEucl_eq_det (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    jacEucl H hClosed x = (jacMat (lieBasis H hClosed) x.ofLp).det :=
  haarExpJacobian_eq_det_jacMat (lieBasis H hClosed) (isFrobOrthonormal_lieBasis H hClosed)
    (span_lieBasis H hClosed) (chartToLie H hClosed x) x.ofLp rfl

theorem continuous_jacEucl : Continuous (jacEucl H hClosed) := by
  have heq : jacEucl H hClosed =
      fun x ↦ (jacMat (lieBasis H hClosed) ((EuclideanSpace.equiv _ ℝ) x)).det :=
    funext (jacEucl_eq_det H hClosed)
  rw [heq]
  exact ((continuous_jacMat _).comp (EuclideanSpace.equiv _ ℝ).continuous).matrix_det

theorem jacEucl_neg (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    jacEucl H hClosed (-x) = jacEucl H hClosed x := by
  unfold jacEucl
  rw [map_neg, haarExpJacobian_neg]

private lemma rightTransChart_props {y : H}
    (hy : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < rBase H hClosed)
    {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : x ∈ Metric.ball 0 (5 * rBase H hClosed)) :
    ‖rightTransChart H hClosed y x‖ ≤ 1 / 20 ∧
      expEucl H hClosed (rightTransChart H hClosed y x) = expEucl H hClosed x * y := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hrB := rBase_le H hClosed
  have hx_tenth : ‖x‖ ≤ 1 / 10 := by linarith
  have hexp_x : frobNorm (((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
      (3 / 2 : ℝ) * ‖x‖ := expEucl_sub_one_le H hClosed hx_tenth
  have hprod_1 : frobNorm ((((expEucl H hClosed x * y).1 : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) - 1) < 9 * rBase H hClosed := by
    have hsplit : (((expEucl H hClosed x * y).1 : Matrix.unitaryGroup (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) - 1 =
        (((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ) - 1) *
          (y.1 : Matrix (Fin d) (Fin d) ℂ) +
          ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by
      change (expEucl H hClosed x).1.1 * y.1.1 - 1 = _
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [hsplit]
    have htri := frobNorm_add_le
      ((((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ) - 1) *
        (y.1 : Matrix (Fin d) (Fin d) ℂ))
      ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1)
    rw [frobNorm_unitary_mul_right _ y.1] at htri
    have hrB_pos := rBase_pos H hClosed
    linarith
  have hlt_del : 9 * rBase H hClosed < deltaRaw H hClosed := by
    unfold rBase; linarith [deltaRaw_pos H hClosed]
  obtain ⟨hle2, _, hexp_eq⟩ :=
    expEucl_logVec_of_lt_deltaRaw H hClosed (hprod_1.trans hlt_del)
  refine ⟨?_, hexp_eq⟩
  unfold rightTransChart
  have h18 : 2 * (9 * rBase H hClosed) ≤ 1 / 20 := by linarith
  linarith

private lemma injOn_rightTransChart {y : H}
    (hy : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < rBase H hClosed) :
    Set.InjOn (rightTransChart H hClosed y) (Metric.ball 0 (5 * rBase H hClosed)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hp1 := (rightTransChart_props H hClosed hy hx₁).2
  have hp2 := (rightTransChart_props H hClosed hy hx₂).2
  rw [heq] at hp1
  have hmul_eq : expEucl H hClosed x₁ * y = expEucl H hClosed x₂ * y := hp1.symm.trans hp2
  have hexp_eq : expEucl H hClosed x₁ = expEucl H hClosed x₂ := mul_right_cancel hmul_eq
  rw [Metric.mem_ball, dist_zero_right] at hx₁ hx₂
  have hrB := rBase_le H hClosed
  exact expEucl_inj_tenth H hClosed (by linarith) (by linarith) hexp_eq

private lemma abs_det_rightTransDerivCLM {y : H}
    (hy : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < rBase H hClosed)
    {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : x ∈ Metric.ball 0 (5 * rBase H hClosed)) :
    |(rightTransDerivCLM H hClosed y x).det| =
      jacEucl H hClosed x / jacEucl H hClosed (rightTransChart H hClosed y x) := by
  let x' := rightTransChart H hClosed y x
  obtain ⟨hx'_20, _⟩ := rightTransChart_props H hClosed hy hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hrB := rBase_le H hClosed
  have hJx_pos : 0 < jacEucl H hClosed x :=
    haarExpJacobian_pos (by rw [frobNorm_chartToLie]; linarith)
  have hJx'_pos : 0 < jacEucl H hClosed x' :=
    haarExpJacobian_pos (by rw [frobNorm_chartToLie]; linarith)
  unfold rightTransDerivCLM
  rw [det_euclLinOfMat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_mul,
    abs_det_adGroupMat H hClosed y⁻¹, mul_one, ← jacEucl_eq_det H hClosed x,
    ← jacEucl_eq_det H hClosed x', abs_inv, abs_of_pos hJx'_pos, abs_of_pos hJx_pos,
    inv_mul_eq_div]

private lemma rightTrans_residual_vec_norm (y : H)
    (x x' u u' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) :
    let e := lieBasis H hClosed
    ‖euclLinOfMat (jacMat e x'.ofLp) u' -
      euclLinOfMat (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u‖ =
      frobNorm (adIntegral (linComb e x'.ofLp) (linComb e u'.ofLp) -
        y.1.1ᴴ * adIntegral (linComb e x.ofLp) (linComb e u.ofLp) * y.1.1) := by
  intro e
  have he := isFrobOrthonormal_lieBasis H hClosed
  have hspan := span_lieBasis H hClosed
  let X := linComb e x.ofLp
  let X' := linComb e x'.ofLp
  let hm := linComb e u.ofLp
  let hm' := linComb e u'.ofLp
  let w_vec : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
    euclLinOfMat (jacMat e x'.ofLp) u' -
      euclLinOfMat (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u
  have hw_coord : ∀ i : Fin (lieDimSubgroup H hClosed),
      w_vec.ofLp i = frobInner (e i).1 (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1) := by
    intro i
    change (euclLinOfMat (jacMat e x'.ofLp) u').ofLp i -
      (euclLinOfMat (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u).ofLp i = _
    rw [euclLinOfMat_ofLp, euclLinOfMat_ofLp]
    rw [← frobInner_adIntegral_linComb e x'.ofLp u'.ofLp i, frobInner_sub_right]
    congr 1
    rw [← Matrix.mulVec_mulVec]
    change ∑ j, adGroupMat H hClosed y⁻¹ i j * (jacMat e x.ofLp).mulVec u.ofLp j =
      frobInner (e i).1 (y.1.1ᴴ * adIntegral X hm * y.1.1)
    have hmem_ad : adIntegral X hm ∈ lieTangent H hClosed :=
      adIntegral_mem (linComb_mem e x.ofLp) (linComb_mem e u.ofLp)
    have hparse : adIntegral X hm =
        ∑ j, (frobInner (e j).1 (adIntegral X hm)) • (e j).1 := hspan ⟨_, hmem_ad⟩
    conv_rhs => rw [hparse, Finset.mul_sum, Finset.sum_mul, frobInner_sum_right_general]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change frobInner (e i).1 ((y⁻¹ : H).1.1 * (e j).1 * (y⁻¹ : H).1.1ᴴ) *
        (jacMat e x.ofLp).mulVec u.ofLp j =
      frobInner (e i).1 (y.1.1ᴴ * ((frobInner (e j).1 (adIntegral X hm)) • (e j).1) * y.1.1)
    have hy_inv_val : (y⁻¹ : H).1.1 = y.1.1ᴴ := rfl
    rw [hy_inv_val, Matrix.conjTranspose_conjTranspose]
    dsimp [X, hm]
    rw [frobInner_adIntegral_linComb e x.ofLp u.ofLp j, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, frobInner_smul_right, mul_comm]
  have hmem1 : adIntegral X' hm' ∈ lieTangent H hClosed :=
    adIntegral_mem (linComb_mem e x'.ofLp) (linComb_mem e u'.ofLp)
  have hmem2 : y.1.1ᴴ * adIntegral X hm * y.1.1 ∈ lieTangent H hClosed := by
    have hmem_ad : adIntegral X hm ∈ lieTangent H hClosed :=
      adIntegral_mem (linComb_mem e x.ofLp) (linComb_mem e u.ofLp)
    have h := lieTangent_ad_mem (H.inv_mem y.2) hmem_ad
    have hy1 : ((y.1)⁻¹).1 = y.1.1ᴴ := rfl
    rw [hy1, Matrix.conjTranspose_conjTranspose] at h
    exact h
  have hdiff_mem := (lieTangent H hClosed).sub_mem hmem1 hmem2
  have hp := frobInner_parseval hspan hdiff_mem
    (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1)
  rw [frobInner_self_eq_frobNorm_sq] at hp
  have hsq : ‖w_vec‖ ^ 2 =
      frobNorm (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, hp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_coord i, sq]
  have h_eq : ‖w_vec‖ = frobNorm (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1) := by
    nlinarith [norm_nonneg w_vec,
      frobNorm_nonneg (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1)]
  exact h_eq

private lemma norm_inv_jacMat_mul_le
    {x' w_vec : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx'_10 : ‖x'‖ ≤ 1 / 10) :
    ‖euclLinOfMat (jacMat (lieBasis H hClosed) x'.ofLp)⁻¹ w_vec‖ ≤ 2 * ‖w_vec‖ := by
  let e := lieBasis H hClosed
  have he := isFrobOrthonormal_lieBasis H hClosed
  have hspan := span_lieBasis H hClosed
  have hJx'_pos : 0 < jacEucl H hClosed x' :=
    haarExpJacobian_pos (by rw [frobNorm_chartToLie]; exact hx'_10)
  have hMx'_unit : IsUnit (jacMat e x'.ofLp).det := by
    rw [isUnit_iff_ne_zero, ← jacEucl_eq_det H hClosed x']
    exact hJx'_pos.ne'
  let q := euclLinOfMat (jacMat e x'.ofLp)⁻¹ w_vec
  have hMq : euclLinOfMat (jacMat e x'.ofLp) q = w_vec := by
    dsimp [q]
    rw [← ContinuousLinearMap.comp_apply, euclLinOfMat_comp, Matrix.mul_nonsing_inv _ hMx'_unit]
    ext i; simp [euclLinOfMat]
  have hX'_obj : frobNorm (chartToLie H hClosed x').1 ≤ 1 / 10 := by
    rwa [frobNorm_chartToLie]
  have hco := frobNorm_le_two_mul_adSeriesOp hX'_obj (chartToLie H hClosed q)
  rw [frobNorm_chartToLie] at hco
  have hMq_norm : ‖w_vec‖ =
      frobNorm (adSeriesOp (chartToLie H hClosed x') (chartToLie H hClosed q)).1 := by
    have hsq : ‖euclLinOfMat (jacMat e x'.ofLp) q‖ ^ 2 =
        frobNorm (adIntegral (linComb e x'.ofLp) (linComb e q.ofLp)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact jacMat_mulVec_sum_sq_eq e he hspan (chartToLie H hClosed x') x'.ofLp q.ofLp rfl
    rw [hMq] at hsq
    change ‖w_vec‖ = frobNorm (adIntegral (linComb e x'.ofLp) (linComb e q.ofLp))
    nlinarith [norm_nonneg w_vec, frobNorm_nonneg (adIntegral (linComb e x'.ofLp) (linComb e q.ofLp))]
  rwa [← hMq_norm] at hco

/-- Exact Fréchet derivative and Jacobian determinant of `rightTransChart H hClosed y` on
    `Metric.ball 0 (5 * rBase H hClosed)`. -/
private lemma hasFDerivAt_and_det_rightTransChart {y : H}
    (hy : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < rBase H hClosed)
    {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (hx : x ∈ Metric.ball 0 (5 * rBase H hClosed)) :
    HasFDerivAt (rightTransChart H hClosed y) (rightTransDerivCLM H hClosed y x) x ∧
      |(rightTransDerivCLM H hClosed y x).det| =
        jacEucl H hClosed x / jacEucl H hClosed (rightTransChart H hClosed y x) := by
  refine ⟨?_, abs_det_rightTransDerivCLM H hClosed hy hx⟩
  let e := lieBasis H hClosed
  have he := isFrobOrthonormal_lieBasis H hClosed
  have hspan := span_lieBasis H hClosed
  let x' := rightTransChart H hClosed y x
  obtain ⟨hx'_20, hexp0⟩ := rightTransChart_props H hClosed hy hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hrB := rBase_le H hClosed
  have hx_20 : ‖x‖ ≤ 1 / 20 := by linarith
  have hJx'_pos : 0 < jacEucl H hClosed x' :=
    haarExpJacobian_pos (by rw [frobNorm_chartToLie]; linarith)
  have hMx'_unit : IsUnit (jacMat e x'.ofLp).det := by
    rw [isUnit_iff_ne_zero, ← jacEucl_eq_det H hClosed x']
    exact hJx'_pos.ne'
  rw [hasFDerivAt_iff_tendsto]
  let δ : ℝ := min (5 * rBase H hClosed - ‖x‖) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hupper : Tendsto
      (fun z : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦ 80 * ‖z - x‖)
      (𝓝 x) (𝓝 0) := by
    have h0 : Tendsto
        (fun z : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦ ‖z - x‖)
        (𝓝 x) (𝓝 0) := by
      have hsub : Tendsto (fun z : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦ z - x)
          (𝓝 x) (𝓝 (x - x)) := tendsto_id.sub tendsto_const_nhds
      have hn := hsub.norm
      rwa [sub_self, norm_zero] at hn
    have hmul := (tendsto_const_nhds (x := (80 : ℝ))).mul h0
    rwa [mul_zero] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    ?_
  filter_upwards [Metric.ball_mem_nhds x hδ_pos] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  by_cases hzx : z = x
  · subst hzx; simp
  · let u := z - x
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    have hz_ball : z ∈ Metric.ball 0 (5 * rBase H hClosed) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hlt1 : ‖u‖ < 5 * rBase H hClosed - ‖x‖ := hz.trans_le (min_le_left _ _)
      have htri : ‖z‖ ≤ ‖x‖ + ‖u‖ := by
        have hez : z = x + u := by dsimp [u]; abel
        rw [hez]; exact norm_add_le x u
      linarith
    obtain ⟨hz'_20, hexp1⟩ := rightTransChart_props H hClosed hy hz_ball
    let u' := rightTransChart H hClosed y z - x'
    have hu_20 : ‖u‖ ≤ 1 / 20 := (hz.trans_le (min_le_right _ _)).le
    have hu'_small : ‖u'‖ ≤ 1 / 20 := by
      have hdiff_exp : frobNorm (((expEucl H hClosed (rightTransChart H hClosed y z)).1 :
          Matrix (Fin d) (Fin d) ℂ) - ((expEucl H hClosed x').1 : Matrix (Fin d) (Fin d) ℂ)) ≤
          (3 / 2 : ℝ) * ‖u‖ := by
        rw [hexp1, hexp0]
        have hmul_eq : (((expEucl H hClosed z * y).1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) -
            (((expEucl H hClosed x * y).1 : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) =
            (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) -
              ((expEucl H hClosed x).1 : Matrix (Fin d) (Fin d) ℂ)) *
              (y.1 : Matrix (Fin d) (Fin d) ℂ) := by
          change (expEucl H hClosed z).1.1 * y.1.1 - (expEucl H hClosed x).1.1 * y.1.1 = _
          rw [Matrix.sub_mul]
        rw [hmul_eq, frobNorm_unitary_mul_right _ y.1]
        have hz_10 : ‖z‖ ≤ 1 / 10 := by
          rw [Metric.mem_ball, dist_zero_right] at hz_ball; linarith
        exact (expEucl_biLipschitz_tenth H hClosed (x₁ := z) (x₂ := x) hz_10 (by linarith)).2
      have hlo := (expEucl_biLipschitz_tenth H hClosed
        (x₁ := rightTransChart H hClosed y z) (x₂ := x')
        (by linarith) (by dsimp [x']; linarith)).1
      change (1 / 2 : ℝ) * ‖u'‖ ≤ _ at hlo
      have hu_60 : ‖u‖ < 5 * rBase H hClosed := by
        have hlt1 : ‖u‖ < 5 * rBase H hClosed - ‖x‖ := hz.trans_le (min_le_left _ _)
        linarith [norm_nonneg x]
      linarith
    let X := linComb e x.ofLp
    let X' := linComb e x'.ofLp
    let hm := linComb e u.ofLp
    let hm' := linComb e u'.ofLp
    have hfX : frobNorm X = ‖x‖ := frobNorm_basisEuclEquiv e he hspan x
    have hfX' : frobNorm X' = ‖x'‖ := frobNorm_basisEuclEquiv e he hspan x'
    have hfh : frobNorm hm = ‖u‖ := frobNorm_basisEuclEquiv e he hspan u
    have hfh' : frobNorm hm' = ‖u'‖ := frobNorm_basisEuclEquiv e he hspan u'
    have h0_mat : NormedSpace.exp X' = NormedSpace.exp X * y.1.1 :=
      congrArg (fun g : H ↦ (g.1 : Matrix (Fin d) (Fin d) ℂ)) hexp0
    have h1_mat : NormedSpace.exp (X' + hm') = NormedSpace.exp (X + hm) * y.1.1 := by
      have hz_eq : X + hm = linComb e z.ofLp := by
        dsimp [X, hm, u]; rw [← linComb_add]; congr 1; ext i; simp
      have hz'_eq : X' + hm' = linComb e (rightTransChart H hClosed y z).ofLp := by
        dsimp [X', hm', u']; rw [← linComb_add]; congr 1; ext i; simp
      rw [hz_eq, hz'_eq]
      exact congrArg (fun g : H ↦ (g.1 : Matrix (Fin d) (Fin d) ℂ)) hexp1
    have htranslate_norm := frobNorm_translate_le y.1
      (by linarith) (by linarith) (by linarith) (by linarith) h0_mat h1_mat
    rw [hfh, hfh'] at htranslate_norm
    have htranslate_ad := adIntegral_translate_le y.1
      (by linarith) (by linarith) (by linarith) (by linarith) h0_mat h1_mat
    rw [hfh, hfh'] at htranslate_ad
    let w_vec : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) :=
      euclLinOfMat (jacMat e x'.ofLp) u' -
        euclLinOfMat (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u
    have hw_norm : ‖w_vec‖ = frobNorm (adIntegral X' hm' - y.1.1ᴴ * adIntegral X hm * y.1.1) :=
      rightTrans_residual_vec_norm H hClosed y x x' u u'
    have herr_eq : u' - rightTransDerivCLM H hClosed y x u =
        euclLinOfMat (jacMat e x'.ofLp)⁻¹ w_vec := by
      symm
      calc euclLinOfMat (jacMat e x'.ofLp)⁻¹ w_vec
          = euclLinOfMat (jacMat e x'.ofLp)⁻¹ (euclLinOfMat (jacMat e x'.ofLp) u') -
              euclLinOfMat (jacMat e x'.ofLp)⁻¹
                (euclLinOfMat (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u) :=
            ContinuousLinearMap.map_sub _ _ _
        _ = u' - rightTransDerivCLM H hClosed y x u := by
            rw [← ContinuousLinearMap.comp_apply, euclLinOfMat_comp,
              Matrix.nonsing_inv_mul _ hMx'_unit,
              ← ContinuousLinearMap.comp_apply, euclLinOfMat_comp]
            have hid : euclLinOfMat (1 : Matrix (Fin (lieDimSubgroup H hClosed))
                (Fin (lieDimSubgroup H hClosed)) ℝ) u' = u' := by
              ext i; simp [euclLinOfMat]
            rw [hid]
            change u' - euclLinOfMat
              ((jacMat e x'.ofLp)⁻¹ * (adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp)) u =
              u' - euclLinOfMat
                ((jacMat e x'.ofLp)⁻¹ * adGroupMat H hClosed y⁻¹ * jacMat e x.ofLp) u
            rw [Matrix.mul_assoc]
    have hinv_norm : ‖euclLinOfMat (jacMat e x'.ofLp)⁻¹ w_vec‖ ≤ 2 * ‖w_vec‖ :=
      norm_inv_jacMat_mul_le H hClosed (by linarith)
    have herr_le : ‖u' - rightTransDerivCLM H hClosed y x u‖ ≤ 80 * ‖u‖ ^ 2 := by
      rw [herr_eq]
      have hw40 : ‖w_vec‖ ≤ 40 * ‖u‖ ^ 2 := by
        rw [hw_norm]
        have hsq3 : ‖u'‖ ^ 2 ≤ 9 * ‖u‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg u') htranslate_norm 2
          linarith
        linarith
      linarith
    calc ‖u‖⁻¹ * ‖u' - rightTransDerivCLM H hClosed y x u‖
        ≤ ‖u‖⁻¹ * (80 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left herr_le (inv_nonneg.mpr hu_pos.le)
      _ = 80 * ‖u‖ := by field_simp [hu_pos.ne']

end LocalChartCalculus

section FubiniUniquenessAndHJ5

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  [CompactSpace H] (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- Unnormalized local chart integral functional `chartFunctional H hClosed f` on `5 * rBase`. -/
def chartFunctional (f : H → ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (5 * rBase H hClosed),
    f (expEucl H hClosed x) * jacEucl H hClosed x ∂volume

private lemma chartFunctional_inv (f : H → ℝ) :
    chartFunctional H hClosed (fun g ↦ f g⁻¹) = chartFunctional H hClosed f := by
  unfold chartFunctional
  let negIso := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))
  have hmp : MeasurePreserving negIso volume volume := negIso.measurePreserving
  have hemb : MeasurableEmbedding negIso := negIso.toHomeomorph.measurableEmbedding
  have himg : negIso '' Metric.ball 0 (5 * rBase H hClosed) = Metric.ball 0 (5 * rBase H hClosed) := by
    ext x
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    refine ⟨?_, fun hx ↦ ⟨-x, by simpa using hx, neg_neg x⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa [negIso] using hy
  conv_rhs =>
    rw [← himg, ← hmp.map_eq, hemb.setIntegral_map, Set.preimage_image_eq _ negIso.injective]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
  change f (expEucl H hClosed x)⁻¹ * jacEucl H hClosed x =
    f (expEucl H hClosed (-x)) * jacEucl H hClosed (-x)
  rw [expEucl_neg, jacEucl_neg]

private lemma chartFunctional_mul_right {f : H → ℝ}
    (hf_supp : ∀ g : H, g ∉ expBall H hClosed (rBase H hClosed) → f g = 0)
    {y : H} (hy : y ∈ expBall H hClosed (rBase H hClosed / 3)) :
    chartFunctional H hClosed (fun u ↦ f (u * y)) = chartFunctional H hClosed f := by
  let S := Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (5 * rBase H hClosed)
  obtain ⟨wy, hwy_lt, hwy_eq⟩ := (expEucl_image_ball H hClosed (rBase H hClosed / 3)) ▸ hy
  rw [Metric.mem_ball, dist_zero_right] at hwy_lt
  have hrB := rBase_le H hClosed
  have hy_norm : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < rBase H hClosed := by
    rw [← hwy_eq]
    have hlip := expEucl_sub_one_le H hClosed (x := wy) (by linarith)
    have hrB_pos := rBase_pos H hClosed
    linarith
  have hy_half : frobNorm ((y.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ rBase H hClosed / 2 := by
    rw [← hwy_eq]
    have hlip := expEucl_sub_one_le H hClosed (x := wy) (by linarith)
    linarith
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := S) (f := rightTransChart H hClosed y) (f' := rightTransDerivCLM H hClosed y)
    Metric.isOpen_ball.measurableSet
    (fun x hx ↦ (hasFDerivAt_and_det_rightTransChart H hClosed hy_norm hx).1.hasFDerivWithinAt)
    (injOn_rightTransChart H hClosed hy_norm)
    (fun z ↦ f (expEucl H hClosed z) * jacEucl H hClosed z)
  have hrhs_eq : (∫ x in S, |(rightTransDerivCLM H hClosed y x).det| •
      (f (expEucl H hClosed (rightTransChart H hClosed y x)) *
        jacEucl H hClosed (rightTransChart H hClosed y x)) ∂volume) =
      chartFunctional H hClosed (fun u ↦ f (u * y)) := by
    unfold chartFunctional
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    obtain ⟨hx'_20, hexp_xy⟩ := rightTransChart_props H hClosed hy_norm hx
    have hdet := (hasFDerivAt_and_det_rightTransChart H hClosed hy_norm hx).2
    have hJx'_pos : 0 < jacEucl H hClosed (rightTransChart H hClosed y x) := by
      unfold jacEucl
      refine haarExpJacobian_pos ?_
      rw [frobNorm_chartToLie]; linarith
    rw [hdet, hexp_xy, smul_eq_mul]
    field_simp [hJx'_pos.ne']
  have hlhs_eq : (∫ z in rightTransChart H hClosed y '' S,
      f (expEucl H hClosed z) * jacEucl H hClosed z ∂volume) =
      chartFunctional H hClosed f := by
    unfold chartFunctional
    have hmeas_img : MeasurableSet (rightTransChart H hClosed y '' S) :=
      measurable_image_of_fderivWithin Metric.isOpen_ball.measurableSet
        (fun x hx ↦ (hasFDerivAt_and_det_rightTransChart H hClosed hy_norm hx).1.hasFDerivWithinAt)
        (injOn_rightTransChart H hClosed hy_norm)
    rw [← integral_indicator hmeas_img, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hfz : f (expEucl H hClosed z) = 0
    · by_cases hz1 : z ∈ rightTransChart H hClosed y '' S <;>
        by_cases hz2 : z ∈ S <;> simp [S, hz1, hz2, hfz]
    · have hz_exp : expEucl H hClosed z ∈ expBall H hClosed (rBase H hClosed) := by
        by_contra hnot
        exact hfz (hf_supp _ hnot)
      obtain ⟨z₀, hz₀_lt, hz₀_eq⟩ := (expEucl_image_ball H hClosed (rBase H hClosed)) ▸ hz_exp
      rw [Metric.mem_ball, dist_zero_right] at hz₀_lt
      by_cases hz_tenth : ‖z‖ ≤ 1 / 10
      · have hz_eq_z₀ : z = z₀ :=
          expEucl_inj_tenth H hClosed hz_tenth (by linarith) hz₀_eq.symm
        subst hz_eq_z₀
        have hz_in_S : z ∈ S := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith [rBase_pos H hClosed]
        have hyinv_norm : frobNorm (((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
            rBase H hClosed / 2 := by
          have hid : ((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) - 1 =
              y.1.1ᴴ * (1 - y.1.1) := by
            change y.1.1ᴴ - 1 = y.1.1ᴴ * (1 - y.1.1)
            rw [Matrix.mul_sub, Matrix.mul_one, unitary_conjTranspose_mul_self y.1]
          rw [hid]
          have hunit : frobNorm (((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) * (1 - y.1.1)) =
              frobNorm (1 - y.1.1) := frobNorm_unitary_mul_left (y⁻¹ : H).1 (1 - y.1.1)
          change frobNorm (((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) * (1 - y.1.1)) ≤ _
          rw [hunit, frobNorm_sub_rev]
          exact hy_half
        have hz_yinv : frobNorm ((((expEucl H hClosed z * y⁻¹).1 : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) - 1) < 2 * rBase H hClosed := by
          have hsplit : (((expEucl H hClosed z * y⁻¹).1 : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) - 1 =
              (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1) * (y⁻¹).1.1 +
                (((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by
            change (expEucl H hClosed z).1.1 * (y⁻¹).1.1 - 1 = _
            rw [Matrix.sub_mul, Matrix.one_mul]; abel
          rw [hsplit]
          have htri := frobNorm_add_le
            ((((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1) * (y⁻¹).1.1)
            (((y⁻¹ : H).1 : Matrix (Fin d) (Fin d) ℂ) - 1)
          rw [frobNorm_unitary_mul_right _ (y⁻¹ : H).1] at htri
          have hlip_z : frobNorm (((expEucl H hClosed z).1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤
              (3 / 2 : ℝ) * ‖z‖ := expEucl_sub_one_le H hClosed hz_tenth
          linarith
        have hlt_del : 2 * rBase H hClosed < deltaRaw H hClosed := by
          unfold rBase; linarith [deltaRaw_pos H hClosed]
        obtain ⟨hx_pre_le, _, hx_pre_exp⟩ :=
          expEucl_logVec_of_lt_deltaRaw H hClosed (hz_yinv.trans hlt_del)
        set x_pre := logVec H hClosed (expEucl H hClosed z * y⁻¹)
        have hx_pre_S : x_pre ∈ S := by
          rw [Metric.mem_ball, dist_zero_right]
          linarith [rBase_pos H hClosed]
        have hx_pre_map : rightTransChart H hClosed y x_pre = z := by
          unfold rightTransChart
          rw [hx_pre_exp, mul_assoc, inv_mul_cancel, mul_one, logVec_expEucl H hClosed hz_tenth]
        have hz_in_img : z ∈ rightTransChart H hClosed y '' S :=
          ⟨x_pre, hx_pre_S, hx_pre_map⟩
        simp [S, hz_in_img, hz_in_S]
      · have hz_not_S : z ∉ S := by
          intro hmem
          rw [Metric.mem_ball, dist_zero_right] at hmem
          exact hz_tenth (by linarith)
        have hz_not_img : z ∉ rightTransChart H hClosed y '' S := by
          rintro ⟨x, hx, rfl⟩
          have hx'_25 := (rightTransChart_props H hClosed hy_norm hx).1
          exact hz_tenth (by linarith)
        simp [S, hz_not_img, hz_not_S]
  rw [← hrhs_eq, ← hcov, hlhs_eq]

/-- Pairwise Fubini uniqueness for continuous functions vanishing outside `expBall (haarChartRadius)`. -/
private lemma probHaar_mul_chartFunctional_comm {f g : H → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf_supp : ∀ u : H, u ∉ expBall H hClosed (haarChartRadius H hClosed) → f u = 0)
    (hg_supp : ∀ u : H, u ∉ expBall H hClosed (haarChartRadius H hClosed) → g u = 0) :
    (∫ y : H, g y ∂(probHaar H)) * chartFunctional H hClosed f =
      (∫ z : H, f z ∂(probHaar H)) * chartFunctional H hClosed g := by
  set S := Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) (5 * rBase H hClosed)
  set μS := volume.restrict S
  haveI : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hsub_rB : expBall H hClosed (haarChartRadius H hClosed) ⊆
      expBall H hClosed (rBase H hClosed) := by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨X, ?_, rfl⟩
    change frobNorm X.1 < _ at hX ⊢
    refine lt_of_lt_of_le hX ?_
    unfold haarChartRadius; linarith [rBase_pos H hClosed]
  have hsub_third : expBall H hClosed (haarChartRadius H hClosed) ⊆
      expBall H hClosed (rBase H hClosed / 3) := by
    rintro _ ⟨X, hX, rfl⟩
    refine ⟨X, ?_, rfl⟩
    change frobNorm X.1 < _ at hX ⊢
    refine lt_of_lt_of_le hX ?_
    unfold haarChartRadius; linarith [rBase_pos H hClosed]
  have hf_rB : ∀ u : H, u ∉ expBall H hClosed (rBase H hClosed) → f u = 0 :=
    fun u hu ↦ hf_supp u fun hmem ↦ hu (hsub_rB hmem)
  have hg_rB : ∀ u : H, u ∉ expBall H hClosed (rBase H hClosed) → g u = 0 :=
    fun u hu ↦ hg_supp u fun hmem ↦ hu (hsub_rB hmem)
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hMf_nn : 0 ≤ Mf := (norm_nonneg (f 1)).trans (hMf 1 (Set.mem_univ 1))
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 1)).trans (hMg 1 (Set.mem_univ 1))
  let Φ₁ : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) × H → ℝ :=
    fun p ↦ g p.2 * (f (expEucl H hClosed p.1 * p.2) * jacEucl H hClosed p.1)
  have hΦ₁_cont : Continuous Φ₁ :=
    (hg.comp continuous_snd).mul
      ((hf.comp (((continuous_expEucl H hClosed).comp continuous_fst).mul continuous_snd)).mul
        ((continuous_jacEucl H hClosed).comp continuous_fst))
  have hJ_le1 : ∀ x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)),
      |jacEucl H hClosed x| ≤ 1 := fun x ↦ by
    have hsq := haarExpJacobian_sq_le_one (chartToLie H hClosed x)
    have habs : |jacEucl H hClosed x| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg (jacEucl H hClosed x)]
  have hΦ₁_int : Integrable Φ₁ (μS.prod (probHaar H)) := by
    refine Integrable.mono' (integrable_const (Mg * Mf)) hΦ₁_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Φ₁]
    simp only [Real.norm_eq_abs, abs_mul]
    have hb1 : |g p.2| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg p.2 (Set.mem_univ _)
    have hb2 : |f (expEucl H hClosed p.1 * p.2)| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
    have hb3 := hJ_le1 p.1
    have hp12 : |g p.2| * |f (expEucl H hClosed p.1 * p.2)| ≤ Mg * Mf :=
      mul_le_mul hb1 hb2 (abs_nonneg _) hMg_nn
    calc |g p.2| * (|f (expEucl H hClosed p.1 * p.2)| * |jacEucl H hClosed p.1|)
        = (|g p.2| * |f (expEucl H hClosed p.1 * p.2)|) * |jacEucl H hClosed p.1| := by ring
      _ ≤ (Mg * Mf) * 1 := mul_le_mul hp12 hb3 (abs_nonneg _) (mul_nonneg hMg_nn hMf_nn)
      _ = Mg * Mf := mul_one _
  let Φ₂ : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) × H → ℝ :=
    fun p ↦ f p.2 * (g ((expEucl H hClosed p.1)⁻¹ * p.2) * jacEucl H hClosed p.1)
  have hΦ₂_cont : Continuous Φ₂ :=
    (hf.comp continuous_snd).mul
      ((hg.comp ((((continuous_expEucl H hClosed).comp continuous_fst).inv).mul continuous_snd)).mul
        ((continuous_jacEucl H hClosed).comp continuous_fst))
  have hΦ₂_int : Integrable Φ₂ (μS.prod (probHaar H)) := by
    refine Integrable.mono' (integrable_const (Mf * Mg)) hΦ₂_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Φ₂]
    simp only [Real.norm_eq_abs, abs_mul]
    have hb1 : |f p.2| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf p.2 (Set.mem_univ _)
    have hb2 : |g ((expEucl H hClosed p.1)⁻¹ * p.2)| ≤ Mg := by
      simpa [Real.norm_eq_abs] using hMg _ (Set.mem_univ _)
    have hb3 := hJ_le1 p.1
    have hp12 : |f p.2| * |g ((expEucl H hClosed p.1)⁻¹ * p.2)| ≤ Mf * Mg :=
      mul_le_mul hb1 hb2 (abs_nonneg _) hMf_nn
    calc |f p.2| * (|g ((expEucl H hClosed p.1)⁻¹ * p.2)| * |jacEucl H hClosed p.1|)
        = (|f p.2| * |g ((expEucl H hClosed p.1)⁻¹ * p.2)|) * |jacEucl H hClosed p.1| := by ring
      _ ≤ (Mf * Mg) * 1 := mul_le_mul hp12 hb3 (abs_nonneg _) (mul_nonneg hMf_nn hMg_nn)
      _ = Mf * Mg := mul_one _
  have hlhs : (∫ y : H, g y ∂(probHaar H)) * chartFunctional H hClosed f =
      ∫ p, Φ₁ p ∂(μS.prod (probHaar H)) := by
    rw [MeasureTheory.integral_prod_symm _ hΦ₁_int, ← MeasureTheory.integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hinner : (∫ x, Φ₁ (x, y) ∂μS) = g y * chartFunctional H hClosed (fun u ↦ f (u * y)) := by
      dsimp [Φ₁, μS, chartFunctional]
      rw [MeasureTheory.integral_const_mul]
    rw [hinner]
    by_cases hy : y ∈ expBall H hClosed (haarChartRadius H hClosed)
    · rw [chartFunctional_mul_right H hClosed hf_rB (hsub_third hy)]
    · rw [hg_supp y hy, zero_mul, zero_mul]
  have hmid : (∫ p, Φ₁ p ∂(μS.prod (probHaar H))) =
      ∫ p, Φ₂ p ∂(μS.prod (probHaar H)) := by
    rw [MeasureTheory.integral_prod _ hΦ₁_int, MeasureTheory.integral_prod _ hΦ₂_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [Φ₁, Φ₂]
    have h1 : (∫ y : H, g y * (f (expEucl H hClosed x * y) * jacEucl H hClosed x) ∂(probHaar H)) =
        jacEucl H hClosed x * ∫ y : H, g y * f (expEucl H hClosed x * y) ∂(probHaar H) := by
      have heq : (fun y : H ↦ g y * (f (expEucl H hClosed x * y) * jacEucl H hClosed x)) =
          fun y ↦ jacEucl H hClosed x * (g y * f (expEucl H hClosed x * y)) := by ext y; ring
      rw [heq, MeasureTheory.integral_const_mul]
    have h2 : (∫ z : H, f z * (g ((expEucl H hClosed x)⁻¹ * z) * jacEucl H hClosed x) ∂(probHaar H)) =
        jacEucl H hClosed x * ∫ z : H, f z * g ((expEucl H hClosed x)⁻¹ * z) ∂(probHaar H) := by
      have heq : (fun z : H ↦ f z * (g ((expEucl H hClosed x)⁻¹ * z) * jacEucl H hClosed x)) =
          fun z ↦ jacEucl H hClosed x * (f z * g ((expEucl H hClosed x)⁻¹ * z)) := by ext z; ring
      rw [heq, MeasureTheory.integral_const_mul]
    rw [h1, h2]
    congr 1
    have hhaar := integral_mul_left_eq_self
      (μ := probHaar H)
      (fun z : H ↦ f z * g ((expEucl H hClosed x)⁻¹ * z)) (expEucl H hClosed x)
    refine Eq.trans ?_ hhaar
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [inv_mul_cancel_left, mul_comm]
  have hrhs : (∫ p, Φ₂ p ∂(μS.prod (probHaar H))) =
      (∫ z : H, f z ∂(probHaar H)) * chartFunctional H hClosed g := by
    rw [MeasureTheory.integral_prod_symm _ hΦ₂_int, ← MeasureTheory.integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hinner : (∫ x, Φ₂ (x, z) ∂μS) =
        f z * chartFunctional H hClosed (fun u ↦ g (u⁻¹ * z)) := by
      dsimp [Φ₂, μS, chartFunctional]
      rw [MeasureTheory.integral_const_mul]
    rw [hinner]
    by_cases hz : z ∈ expBall H hClosed (haarChartRadius H hClosed)
    · have hinv := chartFunctional_inv H hClosed (fun u ↦ g (u * z))
      rw [hinv, chartFunctional_mul_right H hClosed hg_rB (hsub_third hz)]
    · rw [hf_supp z hz, zero_mul, zero_mul]
  exact hlhs.trans (hmid.trans hrhs)

/-- Radial linear ramp `radialRamp a b t ∈ [0, 1]`, equal to `1` on `t ≤ a` and `0` on `t ≥ b`. -/
private def radialRamp (a b t : ℝ) : ℝ :=
  max 0 (min 1 ((b - t) / (b - a)))

private lemma continuous_radialRamp (a b : ℝ) : Continuous (radialRamp a b) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

private lemma radialRamp_bounds {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 ≤ radialRamp a b t ∧ radialRamp a b t ≤ 1 ∧
      (t ≤ a → radialRamp a b t = 1) ∧ (b ≤ t → radialRamp a b t = 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold radialRamp
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), fun hta ↦ ?_, fun hbt ↦ ?_⟩
  · have hge1 : 1 ≤ (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  · have hle0 : (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

open Classical in
/-- Continuous radial bump function on `expBall H hClosed r` equal to `1` on `expBall a` and `0`
    outside `expBall b` (`0 < a < b < r ≤ haarChartRadius`). -/
def expBallCutoff (r a b : ℝ) (g : H) : ℝ :=
  if g ∈ expBall H hClosed r then radialRamp a b ‖logVec H hClosed g‖ else 0

private lemma continuous_and_props_expBallCutoff {r a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hbr : b < r) (hr : r ≤ haarChartRadius H hClosed) :
    Continuous (expBallCutoff H hClosed r a b) ∧
      (∀ g : H, 0 ≤ expBallCutoff H hClosed r a b g ∧ expBallCutoff H hClosed r a b g ≤ 1) ∧
      (∀ g ∈ expBall H hClosed a, expBallCutoff H hClosed r a b g = 1) ∧
      (∀ g : H, g ∉ expBall H hClosed r → expBallCutoff H hClosed r a b g = 0) := by
  have hr_tenth : r ≤ 1 / 10 := hr.trans (haarChartRadius_le_tenth H hClosed)
  have hbounds : ∀ g : H, 0 ≤ expBallCutoff H hClosed r a b g ∧
      expBallCutoff H hClosed r a b g ≤ 1 := by
    intro g
    unfold expBallCutoff
    split_ifs
    · exact ⟨(radialRamp_bounds hab _).1, (radialRamp_bounds hab _).2.1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have h_one : ∀ g ∈ expBall H hClosed a, expBallCutoff H hClosed r a b g = 1 := by
    rintro g ⟨X, hX, rfl⟩
    have hXr : X ∈ lieBall H hClosed r := lt_trans hX (lt_trans hab hbr)
    have hmem_r : expLie H hClosed X ∈ expBall H hClosed r := ⟨X, hXr, rfl⟩
    unfold expBallCutoff
    simp only [hmem_r, ↓reduceIte]
    let x := (chartToLie H hClosed).symm X
    have hx_eq : expEucl H hClosed x = expLie H hClosed X := by
      unfold expEucl; rw [(chartToLie H hClosed).apply_symm_apply]
    have hx_norm : ‖x‖ = frobNorm X.1 := by
      have hn := frobNorm_chartToLie H hClosed x
      rw [(chartToLie H hClosed).apply_symm_apply] at hn
      exact hn.symm
    have hx_tenth : ‖x‖ ≤ 1 / 10 := by
      rw [hx_norm]; exact hXr.le.trans hr_tenth
    rw [← hx_eq, logVec_expEucl H hClosed hx_tenth]
    exact (radialRamp_bounds hab _).2.2.1 (by rw [hx_norm]; exact hX.le)
  have h_zero : ∀ g : H, g ∉ expBall H hClosed r → expBallCutoff H hClosed r a b g = 0 := by
    intro g hg
    unfold expBallCutoff
    simp only [hg, ↓reduceIte]
  refine ⟨?_, hbounds, h_one, h_zero⟩
  rw [continuous_iff_continuousAt]
  intro g₀
  by_cases hg₀ : g₀ ∈ expBall H hClosed r
  · have hopen := isOpen_expBall H hClosed hr
    have hlog_cont : ContinuousAt (logVec H hClosed) g₀ := by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hop2 : IsOpen {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2} :=
        isOpen_lt (continuous_frobNorm.comp
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
          continuous_const
      have hg₀_2 : g₀ ∈ {g : H | frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2} := by
        change frobNorm (_ - _) < ε / 2
        simpa using half_pos hε
      filter_upwards [hopen.mem_nhds hg₀, hop2.mem_nhds hg₀_2] with g hg_r hg_dist
      obtain ⟨x, hx_lt, hx_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg_r
      obtain ⟨x₀, hx₀_lt, hx₀_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg₀
      rw [Metric.mem_ball, dist_zero_right] at hx_lt hx₀_lt
      have hx_10 : ‖x‖ ≤ 1 / 10 := hx_lt.le.trans hr_tenth
      have hx₀_10 : ‖x₀‖ ≤ 1 / 10 := hx₀_lt.le.trans hr_tenth
      have hlog_g : logVec H hClosed g = x := by
        rw [← hx_eq, logVec_expEucl H hClosed hx_10]
      have hlog_g₀ : logVec H hClosed g₀ = x₀ := by
        rw [← hx₀_eq, logVec_expEucl H hClosed hx₀_10]
      rw [hlog_g, hlog_g₀, dist_eq_norm]
      have hlip := (expEucl_biLipschitz_tenth H hClosed hx_10 hx₀_10).1
      rw [hx_eq, hx₀_eq] at hlip
      have hlt : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) -
          (g₀.1 : Matrix (Fin d) (Fin d) ℂ)) < ε / 2 := hg_dist
      linarith
    have hramp_cont : ContinuousAt (fun g : H ↦ radialRamp a b ‖logVec H hClosed g‖) g₀ :=
      (continuous_radialRamp a b).continuousAt.comp (continuous_norm.continuousAt.comp hlog_cont)
    refine hramp_cont.congr ?_
    filter_upwards [hopen.mem_nhds hg₀] with g hg
    unfold expBallCutoff
    simp only [hg, ↓reduceIte]
  · set K_b : Set H := expEucl H hClosed '' Metric.closedBall 0 b
    have hKb_closed : IsClosed K_b :=
      ((ProperSpace.isCompact_closedBall 0 b).image (continuous_expEucl H hClosed)).isClosed
    by_cases hg₀_Kb : g₀ ∈ K_b
    · exfalso
      obtain ⟨x, hx_cl, rfl⟩ := hg₀_Kb
      rw [Metric.mem_closedBall, dist_zero_right] at hx_cl
      apply hg₀
      rw [← expEucl_image_ball]
      exact ⟨x, by rw [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩
    · have hcompl_nhds : K_bᶜ ∈ 𝓝 g₀ := hKb_closed.isOpen_compl.mem_nhds hg₀_Kb
      refine (continuousAt_const : ContinuousAt (fun _ : H ↦ (0 : ℝ)) g₀).congr ?_
      filter_upwards [hcompl_nhds] with g hg_not_Kb
      unfold expBallCutoff
      split_ifs with hg_r
      · obtain ⟨x, hx_lt, hx_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hg_r
        rw [Metric.mem_ball, dist_zero_right] at hx_lt
        have hx_10 : ‖x‖ ≤ 1 / 10 := hx_lt.le.trans hr_tenth
        have hlog_g : logVec H hClosed g = x := by
          rw [← hx_eq, logVec_expEucl H hClosed hx_10]
        have hb_lt : b < ‖x‖ := by
          by_contra hle
          exact hg_not_Kb ⟨x, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hx_eq⟩
        rw [hlog_g, (radialRamp_bounds hab ‖x‖).2.2.2 hb_lt.le]
      · rfl

/-- Canonical reference bump function inside `expBall (haarChartRadius)`. -/
private def refBump (g : H) : ℝ :=
  expBallCutoff H hClosed (haarChartRadius H hClosed)
    (haarChartRadius H hClosed / 3) (haarChartRadius H hClosed / 2) g

private lemma refBump_props :
    Continuous (refBump H hClosed) ∧
      (∀ g : H, 0 ≤ refBump H hClosed g ∧ refBump H hClosed g ≤ 1) ∧
      (∀ g ∈ expBall H hClosed (haarChartRadius H hClosed / 3), refBump H hClosed g = 1) ∧
      (∀ g : H, g ∉ expBall H hClosed (haarChartRadius H hClosed) → refBump H hClosed g = 0) := by
  have hr := haarChartRadius_pos H hClosed
  exact continuous_and_props_expBallCutoff H hClosed (by positivity) (by linarith) (by linarith) le_rfl

private lemma chartFunctional_refBump_pos :
    0 < chartFunctional H hClosed (refBump H hClosed) := by
  obtain ⟨href_cont, href_bds, href_one, _⟩ := refBump_props H hClosed
  set m := lieDimSubgroup H hClosed
  set S := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (5 * rBase H hClosed)
  set B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (haarChartRadius H hClosed / 3)
  have hrad_pos : 0 < haarChartRadius H hClosed / 3 :=
    div_pos (haarChartRadius_pos H hClosed) (by norm_num)
  have hB₀_sub : B₀ ⊆ S := by
    refine Metric.ball_subset_ball ?_
    unfold haarChartRadius
    linarith [rBase_pos H hClosed]
  have hS_fin : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have hB₀_pos : 0 < volume.real B₀ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hrad_pos).ne'
      measure_ball_lt_top.ne
  have hint_fn : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin m) ↦ refBump H hClosed (expEucl H hClosed x) * jacEucl H hClosed x)
      S volume := by
    have hcont : Continuous (fun x ↦ refBump H hClosed (expEucl H hClosed x) * jacEucl H hClosed x) :=
      (href_cont.comp (continuous_expEucl H hClosed)).mul (continuous_jacEucl H hClosed)
    haveI : IsFiniteMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    refine Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 : |refBump H hClosed (expEucl H hClosed x)| ≤ 1 := by
      rw [abs_of_nonneg (href_bds _).1]
      exact (href_bds _).2
    have hb2 : |jacEucl H hClosed x| ≤ 1 := by
      have hsq := haarExpJacobian_sq_le_one (chartToLie H hClosed x)
      have habs : |jacEucl H hClosed x| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
      nlinarith [abs_nonneg (jacEucl H hClosed x)]
    nlinarith [abs_nonneg (jacEucl H hClosed x)]
  have hpt_nn : ∀ x ∈ S, 0 ≤ refBump H hClosed (expEucl H hClosed x) * jacEucl H hClosed x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hrB := rBase_le H hClosed
    have hJp : 0 < jacEucl H hClosed x := by
      unfold jacEucl
      refine haarExpJacobian_pos ?_
      rw [frobNorm_chartToLie]; linarith
    exact mul_nonneg (href_bds _).1 hJp.le
  have hmono_set : (∫ x in B₀, refBump H hClosed (expEucl H hClosed x) * jacEucl H hClosed x ∂volume) ≤
      chartFunctional H hClosed (refBump H hClosed) := by
    unfold chartFunctional
    exact setIntegral_mono_set hint_fn
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Filter.Eventually.of_forall hpt_nn))
      hB₀_sub.eventuallyLE
  have hB₀_lower : (1 / 2 : ℝ) ^ m * volume.real B₀ ≤
      ∫ x in B₀, refBump H hClosed (expEucl H hClosed x) * jacEucl H hClosed x ∂volume := by
    haveI : IsFiniteMeasure (volume.restrict B₀) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) ^ m) B₀ volume :=
      integrable_const ((1 / 2 : ℝ) ^ m)
    have hm := setIntegral_mono_on hconst_int
      (hint_fn.mono_set hB₀_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
    · rw [setIntegral_const, smul_eq_mul, mul_comm] at hm
      exact hm
    · have hexp_mem : expEucl H hClosed x ∈ expBall H hClosed (haarChartRadius H hClosed / 3) := by
        rw [← expEucl_image_ball]
        exact ⟨x, hx, rfl⟩
      rw [href_one _ hexp_mem, one_mul]
      unfold jacEucl
      refine inv_two_pow_le_haarExpJacobian ?_
      rw [frobNorm_chartToLie]
      rw [Metric.mem_ball, dist_zero_right] at hx
      linarith [haarChartRadius_le_tenth H hClosed]
  exact lt_of_lt_of_le (mul_pos (by positivity) hB₀_pos) (hB₀_lower.trans hmono_set)

private lemma probHaar_refBump_pos :
    0 < ∫ g : H, refBump H hClosed g ∂(probHaar H) := by
  obtain ⟨href_cont, href_bds, href_one, _⟩ := refBump_props H hClosed
  set ρ := min (haarChartRadius H hClosed / 8) (deltaRaw H hClosed / 2)
  have hρ_pos : 0 < ρ :=
    lt_min (div_pos (haarChartRadius_pos H hClosed) (by norm_num))
      (div_pos (deltaRaw_pos H hClosed) (by norm_num))
  have hball_pos := probHaar_haarBall_pos H hρ_pos
  have hsub : haarBall H ρ ⊆ expBall H hClosed (haarChartRadius H hClosed / 3) := by
    intro g hg
    have hg_lt : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) < deltaRaw H hClosed := by
      have hle : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ ρ := hg
      have hρ_del : ρ ≤ deltaRaw H hClosed / 2 := min_le_right _ _
      linarith [deltaRaw_pos H hClosed]
    obtain ⟨hlog_le, _, hexp_eq⟩ := expEucl_logVec_of_lt_deltaRaw H hClosed hg_lt
    rw [← expEucl_image_ball]
    refine ⟨logVec H hClosed g, ?_, hexp_eq⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hle : frobNorm ((g.1 : Matrix (Fin d) (Fin d) ℂ) - 1) ≤ ρ := hg
    have hρ_r : ρ ≤ haarChartRadius H hClosed / 8 := min_le_left _ _
    linarith [haarChartRadius_pos H hClosed]
  have hint_ref : Integrable (refBump H hClosed) (probHaar H) :=
    href_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable ((haarBall H ρ).indicator fun _ : H ↦ (1 : ℝ)) (probHaar H) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_haarBall H ρ)
  have hmono := integral_mono hint_ind hint_ref fun g ↦ by
    by_cases hg : g ∈ haarBall H ρ
    · rw [Set.indicator_of_mem hg, href_one g (hsub hg)]
    · rw [Set.indicator_of_notMem hg]
      exact (href_bds g).1
  rw [integral_indicator_const _ (measurableSet_haarBall H ρ), smul_eq_mul, mul_one] at hmono
  exact lt_of_lt_of_le hball_pos hmono

/-- Canonical positive normalization constant `haarChartConst H hClosed > 0` relating `probHaar H`
    to `haarExpJacobian`-weighted `lieLebesgue H hClosed`. -/
def haarChartConst : ℝ :=
  (∫ g : H, refBump H hClosed g ∂(probHaar H)) / chartFunctional H hClosed (refBump H hClosed)

theorem haarChartConst_pos : 0 < haarChartConst H hClosed :=
  div_pos (probHaar_refBump_pos H hClosed) (chartFunctional_refBump_pos H hClosed)

private lemma probHaar_eq_haarChartConst_mul_of_supp {f : H → ℝ} (hf : Continuous f)
    (hf_supp : ∀ g : H, g ∉ expBall H hClosed (haarChartRadius H hClosed) → f g = 0) :
    (∫ g : H, f g ∂(probHaar H)) = haarChartConst H hClosed * chartFunctional H hClosed f := by
  obtain ⟨href_cont, _, _, href_supp⟩ := refBump_props H hClosed
  have hcomm := probHaar_mul_chartFunctional_comm H hClosed hf href_cont hf_supp href_supp
  have hc_pos := chartFunctional_refBump_pos H hClosed
  unfold haarChartConst
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hc_pos.ne').mpr (by linarith)

/-- **`HJ5` (`probHaar_expBall_eq_integral_jacobian`):**
    For every compact closed matrix subgroup `H ≤ U(d)`, every continuous function `f : H → ℝ`,
    and every radius `0 < r ≤ haarChartRadius H hClosed`, the `probHaar H` integral of `f` over
    `expBall H hClosed r` equals `haarChartConst H hClosed` times the `lieLebesgue H hClosed`
    integral of `f(expLie X) * haarExpJacobian X` over `lieBall H hClosed r`. -/
theorem probHaar_expBall_eq_integral_jacobian
    {f : H → ℝ} (hf : Continuous f) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius H hClosed) :
    (∫ g in expBall H hClosed r, f g ∂(probHaar H)) =
      haarChartConst H hClosed *
        ∫ X in lieBall H hClosed r,
          f (expLie H hClosed X) * haarExpJacobian X ∂(lieLebesgue H hClosed) := by
  set m := lieDimSubgroup H hClosed
  set S := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (5 * rBase H hClosed)
  set Br := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r
  have hBr_sub_S : Br ⊆ S := by
    refine Metric.ball_subset_ball ?_
    have h1 := hr
    unfold haarChartRadius at h1
    linarith [rBase_pos H hClosed]
  let aSeq : ℕ → ℝ := fun n ↦ (1 - 1 / (n + 2 : ℝ)) * r
  let bSeq : ℕ → ℝ := fun n ↦ (1 - 1 / (2 * (n + 2 : ℝ))) * r
  have habr : ∀ n : ℕ, 0 < aSeq n ∧ aSeq n < bSeq n ∧ bSeq n < r := by
    intro n
    dsimp [aSeq, bSeq]
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by linarith
    have hd1 : 1 / (n + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2
    have hd2 : 1 / (2 * (n + 2 : ℝ)) < 1 / (n + 2 : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hpos_n]; linarith
    have hd3 : 0 < 1 / (2 * (n + 2 : ℝ)) := by positivity
    refine ⟨mul_pos (by linarith) hr0,
      mul_lt_mul_of_pos_right (by linarith) hr0,
      ?_⟩
    nlinarith
  let χ : ℕ → H → ℝ := fun n ↦ expBallCutoff H hClosed r (aSeq n) (bSeq n)
  have hχ_props : ∀ n : ℕ,
      Continuous (χ n) ∧
      (∀ g : H, 0 ≤ χ n g ∧ χ n g ≤ 1) ∧
      (∀ g ∈ expBall H hClosed (aSeq n), χ n g = 1) ∧
      (∀ g : H, g ∉ expBall H hClosed r → χ n g = 0) :=
    fun n ↦ continuous_and_props_expBallCutoff H hClosed (habr n).1 (habr n).2.1 (habr n).2.2 hr
  have hstep_eq : ∀ n : ℕ,
      (∫ g : H, f g * χ n g ∂(probHaar H)) =
        haarChartConst H hClosed *
          ∫ x in Br, f (expEucl H hClosed x) * χ n (expEucl H hClosed x) * jacEucl H hClosed x ∂volume := by
    intro n
    obtain ⟨hχc, _, _, hχ0⟩ := hχ_props n
    have hsupp_n : ∀ g : H, g ∉ expBall H hClosed (haarChartRadius H hClosed) →
        f g * χ n g = 0 := by
      intro g hg
      have hnot_r : g ∉ expBall H hClosed r := by
        rintro ⟨X, hX, rfl⟩
        exact hg ⟨X, lt_of_lt_of_le hX hr, rfl⟩
      rw [hχ0 g hnot_r, mul_zero]
    have hfχ_cont : Continuous (fun g : H ↦ f g * χ n g) := hf.mul hχc
    rw [probHaar_eq_haarChartConst_mul_of_supp H hClosed hfχ_cont hsupp_n]
    congr 1
    unfold chartFunctional
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx_Br : x ∈ Br
    · rw [Set.indicator_of_mem (hBr_sub_S hx_Br), Set.indicator_of_mem hx_Br]
    · rw [Set.indicator_of_notMem hx_Br]
      by_cases hx_S : x ∈ S
      · rw [Set.indicator_of_mem hx_S]
        have hx_not_exp : expEucl H hClosed x ∉ expBall H hClosed r := by
          intro hmem
          obtain ⟨y, hy_Br, hy_eq⟩ := (expEucl_image_ball H hClosed r) ▸ hmem
          have hy_lt : ‖y‖ < r := by simpa [Br, Metric.mem_ball, dist_zero_right] using hy_Br
          rw [Metric.mem_ball, dist_zero_right] at hx_S
          have hrB := rBase_le H hClosed
          have hx_10 : ‖x‖ ≤ 1 / 10 := by linarith
          have hy_10 : ‖y‖ ≤ 1 / 10 := hy_lt.le.trans (hr.trans (haarChartRadius_le_tenth H hClosed))
          have hxy : x = y := expEucl_inj_tenth H hClosed hx_10 hy_10 hy_eq.symm
          exact hx_Br (hxy ▸ hy_Br)
        dsimp only
        rw [hχ0 _ hx_not_exp]
        ring
      · rw [Set.indicator_of_notMem hx_S]
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hMf_nn : 0 ≤ Mf := (norm_nonneg (f 1)).trans (hMf 1 (Set.mem_univ 1))
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ g : H, f g * χ n g ∂(probHaar H)) atTop
      (𝓝 (∫ g in expBall H hClosed r, f g ∂(probHaar H))) := by
    rw [← integral_indicator (measurableSet_expBall H hClosed hr)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : H ↦ Mf)
      (fun n ↦ (hf.mul (hχ_props n).1).aestronglyMeasurable)
      (integrable_const Mf)
      (fun n ↦ Filter.Eventually.of_forall fun g ↦ ?_)
      (Filter.Eventually.of_forall fun g ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hχ_props n).2.1 g).1]
      have h1 : |f g| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf g (Set.mem_univ g)
      exact (mul_le_of_le_one_right (abs_nonneg _) ((hχ_props n).2.1 g).2).trans h1
    · by_cases hg : g ∈ expBall H hClosed r
      · rw [Set.indicator_of_mem hg]
        obtain ⟨X, hX_lt, rfl⟩ := hg
        have hgap : 0 < r - frobNorm X.1 := sub_pos.mpr hX_lt
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / (r - frobNorm X.1))
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
        have hn_lt : r / (r - frobNorm X.1) < (n + 2 : ℝ) := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hX_an : frobNorm X.1 < aSeq n := by
          dsimp [aSeq]
          have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
          have hmul : r < (n + 2 : ℝ) * (r - frobNorm X.1) := (div_lt_iff₀ hgap).mp hn_lt
          have hdiv : r / (n + 2 : ℝ) < r - frobNorm X.1 := (div_lt_iff₀ hpos_n).mpr (by linarith)
          have ha_eq : (1 - 1 / (n + 2 : ℝ)) * r = r - r / (n + 2 : ℝ) := by ring
          linarith
        have hmem_an : expLie H hClosed X ∈ expBall H hClosed (aSeq n) := ⟨X, hX_an, rfl⟩
        rw [(hχ_props n).2.2.1 _ hmem_an, mul_one]
      · rw [Set.indicator_of_notMem hg]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        rw [(hχ_props n).2.2.2 g hg, mul_zero]
  have hrhs_lim : Tendsto (fun n : ℕ ↦ haarChartConst H hClosed *
      ∫ x in Br, f (expEucl H hClosed x) * χ n (expEucl H hClosed x) * jacEucl H hClosed x ∂volume)
      atTop
      (𝓝 (haarChartConst H hClosed *
        ∫ x in Br, f (expEucl H hClosed x) * jacEucl H hClosed x ∂volume)) := by
    refine Tendsto.const_mul (haarChartConst H hClosed) ?_
    haveI : IsFiniteMeasure (volume.restrict Br) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Mf)
      (fun n ↦ (((hf.comp (continuous_expEucl H hClosed)).mul
        ((hχ_props n).1.comp (continuous_expEucl H hClosed))).mul
        (continuous_jacEucl H hClosed)).aestronglyMeasurable)
      (integrable_const Mf)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx ↦ ?_))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg ((hχ_props n).2.1 (expEucl H hClosed x)).1]
      have hb1 : |f (expEucl H hClosed x)| ≤ Mf := by
        simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
      have hb2 : χ n (expEucl H hClosed x) ≤ 1 := ((hχ_props n).2.1 _).2
      have hb3 : |jacEucl H hClosed x| ≤ 1 := by
        have hsq := haarExpJacobian_sq_le_one (chartToLie H hClosed x)
        have habs : |jacEucl H hClosed x| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
        nlinarith [abs_nonneg (jacEucl H hClosed x)]
      have hp1 : |f (expEucl H hClosed x)| * χ n (expEucl H hClosed x) ≤ Mf :=
        (mul_le_of_le_one_right (abs_nonneg _) hb2).trans hb1
      exact (mul_le_of_le_one_right
        (mul_nonneg (abs_nonneg _) (((hχ_props n).2.1 _).1)) hb3).trans hp1
    · rw [Metric.mem_ball, dist_zero_right] at hx
      have hgap : 0 < r - ‖x‖ := sub_pos.mpr hx
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r / (r - ‖x‖))
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hn_lt : r / (r - ‖x‖) < (n + 2 : ℝ) := by
        have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hx_an : ‖x‖ < aSeq n := by
        dsimp [aSeq]
        have hpos_n : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        have hmul : r < (n + 2 : ℝ) * (r - ‖x‖) := (div_lt_iff₀ hgap).mp hn_lt
        have hdiv : r / (n + 2 : ℝ) < r - ‖x‖ := (div_lt_iff₀ hpos_n).mpr (by linarith)
        have ha_eq : (1 - 1 / (n + 2 : ℝ)) * r = r - r / (n + 2 : ℝ) := by ring
        linarith
      have hmem_an : expEucl H hClosed x ∈ expBall H hClosed (aSeq n) := by
        rw [← expEucl_image_ball]
        exact ⟨x, by rw [Metric.mem_ball, dist_zero_right]; exact hx_an, rfl⟩
      rw [(hχ_props n).2.2.1 _ hmem_an, mul_one]
  have heq_lim := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hstep_eq n).symm)
  rw [heq_lim, setIntegral_lieLebesgue_lieBall H hClosed r]
  rfl

/-- Existential summary of `HJ5` (`exists_probHaar_expBall_eq_integral_jacobian`). -/
theorem exists_probHaar_expBall_eq_integral_jacobian :
    ∃ r₀ > 0, ∃ c > 0, ∀ (f : H → ℝ), Continuous f → ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∫ g in expBall H hClosed r, f g ∂(probHaar H)) =
        c * ∫ X in lieBall H hClosed r,
          f (expLie H hClosed X) * haarExpJacobian X ∂(lieLebesgue H hClosed) :=
  ⟨haarChartRadius H hClosed, haarChartRadius_pos H hClosed,
    haarChartConst H hClosed, haarChartConst_pos H hClosed,
    fun _ hf _ hr0 hr ↦ probHaar_expBall_eq_integral_jacobian H hClosed hf hr0 hr⟩

/-- Single-link slice version of `HJ6` holding all other links of `U` fixed via `Function.update`. -/
theorem probHaar_linkUpdate_expBall_eq {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (U : Link4D N → H) {F : (Link4D N → H) → ℝ} (hF : Continuous F)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hClosed) :
    (∫ g in expBall H hClosed r, F (Function.update U e₀ g) ∂(probHaar H)) =
      haarChartConst H hClosed *
        ∫ X in lieBall H hClosed r,
          F (Function.update U e₀ (expLie H hClosed X)) * haarExpJacobian X
          ∂(lieLebesgue H hClosed) := by
  have hupd : Continuous (fun g : H ↦ Function.update U e₀ g) := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e = e₀
    · subst he; simp only [Function.update_self]; exact continuous_id'
    · simp only [Function.update_of_ne he]; exact continuous_const
  exact probHaar_expBall_eq_integral_jacobian H hClosed (hF.comp hupd) hr0 hr

/-- Single-link perturbation version of `HJ6` multiplying link `e₀` on the left by `expLie X`. -/
theorem probHaar_linkMul_expBall_eq {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (U : Link4D N → H) {F : (Link4D N → H) → ℝ} (hF : Continuous F)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hClosed) :
    (∫ g in expBall H hClosed r, F (linkMul e₀ g U) ∂(probHaar H)) =
      haarChartConst H hClosed *
        ∫ X in lieBall H hClosed r,
          F (linkMul e₀ (expLie H hClosed X) U) * haarExpJacobian X
          ∂(lieLebesgue H hClosed) := by
  have hmul : Continuous (fun g : H ↦ linkMul e₀ g U) := by
    refine continuous_pi fun e ↦ ?_
    unfold linkMul
    split_ifs
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  exact probHaar_expBall_eq_integral_jacobian H hClosed (hF.comp hmul) hr0 hr

/-- **`HJ6` (`linkHaar4D_link_expBall_eq`):**
    Single-link exponential-coordinate chart integral in the 4D lattice product measure `linkHaar4D H N`,
    holding all links `e ≠ e₀` integrated under `linkHaar4D H N`. -/
theorem linkHaar4D_link_expBall_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N)
    {F : (Link4D N → H) → ℝ} (hF : Continuous F)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hClosed) :
    (∫ U in {U : Link4D N → H | U e₀ ∈ expBall H hClosed r}, F U ∂(linkHaar4D H N)) =
      haarChartConst H hClosed *
        ∫ U : Link4D N → H,
          (∫ X in lieBall H hClosed r,
            F (Function.update U e₀ (expLie H hClosed X)) * haarExpJacobian X
            ∂(lieLebesgue H hClosed))
          ∂(linkHaar4D H N) := by
  let P : Link4D N → Prop := fun e ↦ e = e₀
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D N ↦ H) P
  let μ_single : Measure (Subtype P → H) := Measure.pi (fun _ ↦ probHaar H)
  let μ_rest : Measure ({e : Link4D N // ¬ P e} → H) := Measure.pi (fun _ ↦ probHaar H)
  have hmp_split : MeasurePreserving me.symm (μ_single.prod μ_rest) (linkHaar4D H N) := by
    unfold linkHaar4D
    have h := (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D N ↦ probHaar H) P).symm
    convert h
  haveI huniq : Unique (Subtype P) :=
    { default := ⟨e₀, rfl⟩
      uniq := fun ⟨e, he⟩ ↦ Subtype.ext he }
  have hmp_uniq : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Subtype P ↦ H)) μ_single (probHaar H) :=
    MeasureTheory.measurePreserving_piUnique (fun _ : Subtype P ↦ probHaar H)
  have hmeas_set : MeasurableSet {U : Link4D N → H | U e₀ ∈ expBall H hClosed r} :=
    (measurableSet_expBall H hClosed hr).preimage (measurable_pi_apply e₀)
  conv_lhs =>
    rw [← integral_indicator hmeas_set, ← hmp_split.map_eq, me.symm.measurableEmbedding.integral_map]
  have hsymm_cont : Continuous me.symm := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : P e
    · have h_eq : (fun p : (Subtype P → H) × ({e' : Link4D N // ¬ P e'} → H) ↦ me.symm p e) =
          fun p ↦ p.1 (⟨e, he⟩ : Subtype P) := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h_eq]
      exact (continuous_apply (⟨e, he⟩ : Subtype P)).comp continuous_fst
    · have h_eq : (fun p : (Subtype P → H) × ({e' : Link4D N // ¬ P e'} → H) ↦ me.symm p e) =
          fun p ↦ p.2 (⟨e, he⟩ : {e' : Link4D N // ¬ P e'}) := by
        funext p
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, he]
      rw [h_eq]
      exact (continuous_apply (⟨e, he⟩ : {e' : Link4D N // ¬ P e'})).comp continuous_snd
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hint_ind : Integrable
      (fun p : (Subtype P → H) × ({e : Link4D N // ¬ P e} → H) ↦
        ({U : Link4D N → H | U e₀ ∈ expBall H hClosed r}).indicator F (me.symm p))
      (μ_single.prod μ_rest) := by
    have hcont_F : Continuous (fun p ↦ F (me.symm p)) := hF.comp hsymm_cont
    have hmeas_pre : MeasurableSet (me.symm ⁻¹' {U : Link4D N → H | U e₀ ∈ expBall H hClosed r}) :=
      hmeas_set.preimage me.symm.measurable
    exact (hcont_F.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hmeas_pre
  rw [MeasureTheory.integral_prod_symm _ hint_ind]
  have hinner_slice : ∀ w : {e : Link4D N // ¬ P e} → H,
      (∫ u : Subtype P → H,
        ({U : Link4D N → H | U e₀ ∈ expBall H hClosed r}).indicator F (me.symm (u, w))
        ∂μ_single) =
      haarChartConst H hClosed *
        ∫ X in lieBall H hClosed r,
          F (Function.update (me.symm (fun _ ↦ 1, w)) e₀ (expLie H hClosed X)) * haarExpJacobian X
          ∂(lieLebesgue H hClosed) := by
    intro w
    have hmp_u := hmp_uniq.symm
    rw [← hmp_u.map_eq,
      (MeasurableEquiv.piUnique (fun _ : Subtype P ↦ H)).symm.measurableEmbedding.integral_map]
    have hupd_eq : ∀ g : H,
        me.symm ((MeasurableEquiv.piUnique (fun _ : Subtype P ↦ H)).symm g, w) =
          Function.update (me.symm (fun _ ↦ 1, w)) e₀ g := by
      intro g
      funext e
      by_cases he : e = e₀
      · subst he
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, P]
      · simp [Function.update_of_ne he, me, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd, P, he]
    have hind_eq : (fun g : H ↦
        ({U : Link4D N → H | U e₀ ∈ expBall H hClosed r}).indicator F
          (me.symm ((MeasurableEquiv.piUnique (fun _ : Subtype P ↦ H)).symm g, w))) =
        (expBall H hClosed r).indicator
          (fun g : H ↦ F (Function.update (me.symm (fun _ ↦ 1, w)) e₀ g)) := by
      funext g
      rw [hupd_eq g]
      by_cases hg : g ∈ expBall H hClosed r <;> simp [hg]
    rw [hind_eq, integral_indicator (measurableSet_expBall H hClosed hr)]
    exact probHaar_linkUpdate_expBall_eq H hClosed e₀ (me.symm (fun _ ↦ 1, w)) hF hr0 hr
  simp_rw [hinner_slice, MeasureTheory.integral_const_mul]
  congr 1
  let Ψ : (Link4D N → H) → ℝ := fun U ↦
    ∫ X in lieBall H hClosed r,
      F (Function.update U e₀ (expLie H hClosed X)) * haarExpJacobian X
      ∂(lieLebesgue H hClosed)
  change (∫ w : {e : Link4D N // ¬ P e} → H, Ψ (me.symm (fun _ ↦ 1, w)) ∂μ_rest) =
    ∫ U : Link4D N → H, Ψ U ∂(linkHaar4D H N)
  symm
  rw [← hmp_split.map_eq, me.symm.measurableEmbedding.integral_map]
  have hΨ_indep : ∀ (u : Subtype P → H) (w : {e : Link4D N // ¬ P e} → H),
      Ψ (me.symm (u, w)) = Ψ (me.symm (fun _ ↦ 1, w)) := by
    intro u w
    dsimp [Ψ]
    congr 1
    funext X
    have hsame : Function.update (me.symm (u, w)) e₀ (expLie H hClosed X) =
        Function.update (me.symm (fun _ ↦ 1, w)) e₀ (expLie H hClosed X) := by
      funext e
      by_cases he : e = e₀
      · subst he; simp
      · simp [Function.update_of_ne he, me, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd, P, he]
    rw [hsame]
  have hΨ_meas_int : Integrable (fun p : (Subtype P → H) × ({e : Link4D N // ¬ P e} → H) ↦
      Ψ (me.symm p)) (μ_single.prod μ_rest) := by
    have hjoint_cont : Continuous
        (fun q : ((Subtype P → H) × ({e : Link4D N // ¬ P e} → H)) ×
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
          F (Function.update (me.symm q.1) e₀ (expEucl H hClosed q.2)) * jacEucl H hClosed q.2) := by
      refine (hF.comp ?_).mul ((continuous_jacEucl H hClosed).comp continuous_snd)
      refine continuous_pi fun e ↦ ?_
      by_cases he : e = e₀
      · have h_eq : (fun q : ((Subtype P → H) × ({e : Link4D N // ¬ P e} → H)) ×
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
            Function.update (me.symm q.1) e₀ (expEucl H hClosed q.2) e) =
            fun q ↦ expEucl H hClosed q.2 := by
          funext q; rw [he, Function.update_self]
        rw [h_eq]
        exact (continuous_expEucl H hClosed).comp continuous_snd
      · have h_eq : (fun q : ((Subtype P → H) × ({e : Link4D N // ¬ P e} → H)) ×
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
            Function.update (me.symm q.1) e₀ (expEucl H hClosed q.2) e) =
            fun q ↦ me.symm q.1 e := by
          funext q; simp [Function.update_of_ne he]
        rw [h_eq]
        exact (continuous_apply e).comp (hsymm_cont.comp continuous_fst)
    have hΨ_eq : (fun p : (Subtype P → H) × ({e : Link4D N // ¬ P e} → H) ↦ Ψ (me.symm p)) =
        fun p ↦ ∫ x in Metric.ball 0 r,
          F (Function.update (me.symm p) e₀ (expEucl H hClosed x)) * jacEucl H hClosed x ∂volume := by
      funext p
      dsimp [Ψ]
      exact setIntegral_lieLebesgue_lieBall H hClosed r _
    rw [hΨ_eq]
    set μB := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) r)
    haveI : IsFiniteMeasure μB := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_ball_lt_top⟩
    have hint_prod : Integrable
        (fun q : ((Subtype P → H) × ({e : Link4D N // ¬ P e} → H)) ×
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
          F (Function.update (me.symm q.1) e₀ (expEucl H hClosed q.2)) * jacEucl H hClosed q.2)
        ((μ_single.prod μ_rest).prod μB) := by
      refine Integrable.mono' (integrable_const (|MF| + 1)) hjoint_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |F (Function.update (me.symm q.1) e₀ (expEucl H hClosed q.2))| ≤ MF := by
        simpa [Real.norm_eq_abs] using hMF _ (Set.mem_univ _)
      have hb2 : |jacEucl H hClosed q.2| ≤ 1 := by
        have hsq := haarExpJacobian_sq_le_one (chartToLie H hClosed q.2)
        have habs : |jacEucl H hClosed q.2| ^ 2 ≤ 1 := by rw [sq_abs]; exact hsq
        nlinarith [abs_nonneg (jacEucl H hClosed q.2)]
      have hMF_le : MF ≤ |MF| + 1 := by linarith [le_abs_self MF]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb2).trans (hb1.trans hMF_le)
    exact hint_prod.integral_prod_left
  rw [MeasureTheory.integral_prod_symm _ hΨ_meas_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  simp_rw [hΨ_indep _ w]
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

end FubiniUniquenessAndHJ5

end HaarChartMeasureAndHJ5

end

end Aperanton.LieExpHaarJacobian4D

#print axioms Aperanton.LieExpHaarJacobian4D.exp_add_eq_duhamel
#print axioms Aperanton.LieExpHaarJacobian4D.exp_add_sub_first_order_le
#print axioms Aperanton.LieExpHaarJacobian4D.frobNorm_adIntegral_sub_le
#print axioms Aperanton.LieExpHaarJacobian4D.adIntegral_mem
#print axioms Aperanton.LieExpHaarJacobian4D.adSeriesOp
#print axioms Aperanton.LieExpHaarJacobian4D.haarExpJacobian
#print axioms Aperanton.LieExpHaarJacobian4D.haarExpJacobian_ne_zero
#print axioms Aperanton.LieExpHaarJacobian4D.haarExpJacobian_pos
#print axioms Aperanton.LieExpHaarJacobian4D.haarExpJacobian_le_one
#print axioms Aperanton.LieExpHaarJacobian4D.log_haarExpJacobian_expansion
#print axioms Aperanton.LieExpHaarJacobian4D.lieLebesgue_eq_map_of_orthonormal
#print axioms Aperanton.LieExpHaarJacobian4D.haarChartRadius_pos
#print axioms Aperanton.LieExpHaarJacobian4D.haarChartConst_pos
#print axioms Aperanton.LieExpHaarJacobian4D.probHaar_expBall_eq_integral_jacobian
#print axioms Aperanton.LieExpHaarJacobian4D.exists_probHaar_expBall_eq_integral_jacobian
#print axioms Aperanton.LieExpHaarJacobian4D.linkHaar4D_link_expBall_eq

