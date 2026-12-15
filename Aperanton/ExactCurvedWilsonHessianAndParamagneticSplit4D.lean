/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.LatticeGaugeModel4D
import Aperanton.LieExpHaarJacobian4D
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D

/-!
# Exact Curved Wilson Plaquette Hessian, Three-Channel Splitting, and Paramagnetic Casimir Floor

The second variation of the Wilson plaquette at an arbitrary background, its three channels, and
the paramagnetic channel block by block.

## What this file proves
- `ECWH1`: Exact all-`t` 4-link holonomy left-transport identity
  `P_p(U · exp(t X)) = exp(t Y₁) exp(t Y₂) exp(t Y₃) exp(t Y₄) P_p(U)`, exact `Ad_{g(x)}` local
  gauge covariance of `Y_1..4, C_p, M_p` and invariance of `q_curl, q_cos, q_para`, exact
  `HasDerivAt` 1st and 2nd derivatives of the Wilson plaquette deficit at `t = 0` yielding
  `f_p''(0) = q_curl + q_cos + q_para`, and unconditional non-positivity `q_cos ≤ 0`.
- `ECWH2`: Exact real symmetric matrix extraction `H_total = H_curl + H_cos + H_para` on
  `Link4D N × Fin m`, link-block-diagonal vanishing `H_para (e, a) (e, b) = 0` (`Tr(H_para) = 0`
  and `Tr(D * H_para) = 0` for every link-block-diagonal `D`) on every torus `∀ μ, 2 ≤ N μ`, and
  exact Abelian collapse (`H_para = 0`, `H_curl U = H_curl 1`, `H_total U ≤ H_curl 1`) instantiated
  on `4D U(1)`.
- `ECWH3`: Explicit orthonormal skew-Hermitian bases `su2OrthoBasis` (`3` generators) and
  `su3OrthoBasis` (`8` Gell-Mann generators), exact adjoint-Casimir commutator sums `4` (`SU(2)`)
  vs. `6` (`#P1 SU(3)`) vs. `0` (`U(1)`), and explicit single-link-twist 4D torus witness proving
  exact off-diagonal entry `-Real.sin θ` and block Frobenius norm `2 sin² θ` (`SU(2)`) vs.
  `3 sin² θ` (`#P1 SU(3)`) vs. `0` (`U(1)`).
- `ECWH4`: Trace negativity `Tr(H₀⁻¹ A) ≤ 0` for coercive `H₀` and negative-semidefinite `A`, exact
  three-channel 1-loop `log det` upper bound (with pure non-positive `U(1)` `log det` bound), and
  `FaithfulGaugeCarrier` / `linkHaar4D (SUNGroup 3)` instantiation.
- `ECWH5` (`Aperanton.ParamagneticBlocks`: `ColorFrame`, `mixed_block`, `twelve_blocks`,
  `mixed_orthogonal`): for `n × n` complex matrices and two frames `X`, `Y` of skew-Hermitian
  traceless matrices, orthonormal for the Frobenius form and spanning the traceless matrices, and a
  skew-Hermitian traceless `B` (with any multiple `z` of the identity added):
  `∑ᵢⱼ ((1 / 2) ⟨[Xᵢ, Yⱼ], B + z⟩) ^ 2 = (n / 2) ⟨B, B⟩`; over twelve ordered pairs of links of each
  plaquette `p` the sum is `6 n ∑ₚ ⟨Bₚ, Bₚ⟩`; and
  `∑ᵢⱼ ⟨[Xᵢ, Yⱼ], B⟩ ⟨Xᵢ S, Yⱼ S⟩ = 0` for every matrix `S` (the paramagnetic block is orthogonal
  to the block `⟨Xᵢ S, Yⱼ S⟩`).
- `ECWH6` (`Aperanton.ParamagneticWholeField`): THE PARAMAGNETIC MATRIX OF THE WHOLE FIELD.
  `plaqLink`: the four links of a plaquette; `plaqLink_injective`: distinct on a torus with every
  period at least `2`; `plaq_eq_of_two_links`: on a torus with every period at least `3`, two
  plaquettes with two distinct links in common are one plaquette. `plaqFrame_colorFrame`: the
  generators of a frame, transported to the base point of a plaquette from each of its four
  positions, form a frame. `para_entry`: the entry of the paramagnetic matrix of a plaquette at
  two of its links is `± (1 / 2) ⟨[Fₐ c, F_b c'], Sₚ⟩`. `plaqHessPara_sq_sum`: the sum of the
  squares of the entries of the paramagnetic matrix of one plaquette is `6 d ⟨Bₚ, Bₚ⟩`, `Bₚ`
  (`plaqForce`) the traceless part of the skew-Hermitian part of its holonomy.
  `wilsonHessMatPara_sq_sum`: on a torus with every period at least `3`, for every field of
  unitary `d × d` matrices on the links and every frame, `∑ᵢⱼ (H_para)ᵢⱼ ^ 2 = 6 d ∑ₚ ⟨Bₚ, Bₚ⟩`.
  `wilsonHessMat_curlCos_para_sum`: on the same tori `∑ᵢⱼ (H_curl + H_cos)ᵢⱼ (H_para)ᵢⱼ = 0`;
  `wilsonHessMatTotal_sq_sum`: the sum of the squares of the entries of the whole matrix is
  `∑ᵢⱼ (H_curl + H_cos)ᵢⱼ ^ 2 + 6 d ∑ₚ ⟨Bₚ, Bₚ⟩`. `logDet_add_le_trace_sub_sq`: for symmetric
  `H`, `P` with the forms of `H` and of `H + P` between `c > 0` and `Λ` times the sum of the
  squares, `(1 / 2) (log det (H + P) - log det H) ≤ (1 / 2) Tr (H⁻¹ P) - ∑ᵢⱼ Pᵢⱼ ^ 2 / (4 Λ ^ 2)`
  (from the first-order bound at `n` equal steps of the segment, `n` to infinity).
  `wilsonHessMatPara_logDet_le`: with `P` the paramagnetic matrix, the last term is
  `(3 d / (2 Λ ^ 2)) ∑ₚ ⟨Bₚ, Bₚ⟩`.
  `wilsonGrad`: the first order of the total deficit in the direction of one generator at one
  link, `∑ₚ ⟨Cₚ, Sₚ⟩` (`hasDerivAt_totalDeficit`). `card_plaqLink_fibre_le`: a link is the link of
  at most six pairs of a plaquette and a position. `wilsonGrad_sq_sum_le`: on every torus,
  `∑ᵢ (grad)ᵢ ^ 2 ≤ 24 ∑ₚ ⟨Bₚ, Bₚ⟩`. `wilsonGrad_sq_sum_le_para`: on a torus with every period at
  least `3`, `d ∑ᵢ (grad)ᵢ ^ 2 ≤ 4 ∑ᵢⱼ (H_para)ᵢⱼ ^ 2`.

## What is classical here
`W = 0` on the differentiation of matrix exponentials, the trace identities of unitary matrices,
the polarization of real symmetric matrices, and the concavity of the spectral `log det`.
-/

set_option autoImplicit false

namespace Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D

open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Frobenius
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open MeasureTheory

noncomputable section

/-! ### Section 1 (`ECWH1`): Exact 4-Link Holonomy Conjugation, Gauge Covariance & 2nd Variation -/

/-- Hermitian cosine part `(1 / 2) (P + Pᴴ)` of a complex matrix `P`. -/
def unitaryCosPart {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (P + Pᴴ)

/-- Skew-Hermitian sine part `(1 / 2) (P - Pᴴ)` of a complex matrix `P`. -/
def unitarySinPart {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (P - Pᴴ)

lemma unitaryCosPart_add_sinPart {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    unitaryCosPart P + unitarySinPart P = P := by
  ext i j
  simp only [unitaryCosPart, unitarySinPart, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma unitaryCosPart_isHerm {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    (unitaryCosPart P)ᴴ = unitaryCosPart P := by
  unfold unitaryCosPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

lemma unitarySinPart_isSkew {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    (unitarySinPart P)ᴴ = -unitarySinPart P := by
  unfold unitarySinPart
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

lemma frobNorm_conj_unitary_left {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (g.1 * A * g.1ᴴ) = frobNorm A := by
  have h1 : frobNorm (g.1 * A * g.1ᴴ) = frobNorm (g.1 * A) :=
    frobNorm_unitary_mul_right (g.1 * A) g⁻¹
  rw [h1, frobNorm_unitary_mul_left g A]

lemma unitarySinPart_conj_unitary {d : ℕ} (g : Matrix.unitaryGroup (Fin d) ℂ)
    (P : Matrix (Fin d) (Fin d) ℂ) :
    unitarySinPart (g.1 * P * g.1ᴴ) = g.1 * unitarySinPart P * g.1ᴴ := by
  unfold unitarySinPart
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Matrix.mul_assoc]

lemma trace_re_herm_mul_skew_eq_zero {d : ℕ} {H S : Matrix (Fin d) (Fin d) ℂ}
    (hH : Hᴴ = H) (hS : Sᴴ = -S) :
    (Matrix.trace (H * S)).re = 0 := by
  have h1 : star (Matrix.trace (H * S)) = -Matrix.trace (H * S) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hS, hH, Matrix.neg_mul,
      Matrix.trace_neg, Matrix.trace_mul_comm]
  have hre := congrArg Complex.re h1
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

lemma frobInner_skew_eq_neg_trace_re {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : Aᴴ = -A) :
    frobInner A B = -(Matrix.trace (A * B)).re := by
  unfold frobInner
  rw [hA, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

lemma frobInner_skew_unitary_eq_sinPart {d : ℕ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hS : Sᴴ = -S) (P : Matrix (Fin d) (Fin d) ℂ) :
    -(Matrix.trace (S * P)).re = frobInner S (unitarySinPart P) := by
  conv_lhs => rw [← unitaryCosPart_add_sinPart P]
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h0 : (Matrix.trace (S * unitaryCosPart P)).re = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_re_herm_mul_skew_eq_zero (unitaryCosPart_isHerm P) hS
  rw [h0, zero_add]
  exact (frobInner_skew_eq_neg_trace_re hS).symm

lemma neg_trace_re_skewSq_mul_unitary {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ} (hC : Cᴴ = -C)
    (P : Matrix.unitaryGroup (Fin d) ℂ) :
    -(Matrix.trace (C * C * P.1)).re =
      frobNorm C ^ 2 - (1 / 2 : ℝ) * frobNorm (C * (P.1 - 1)ᴴ) ^ 2 := by
  have hC2_herm : (C * C)ᴴ = C * C := by
    rw [Matrix.conjTranspose_mul, hC, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hsin0 : (Matrix.trace (C * C * unitarySinPart P.1)).re = 0 :=
    trace_re_herm_mul_skew_eq_zero hC2_herm (unitarySinPart_isSkew P.1)
  have hcos_id : (1 : Matrix (Fin d) (Fin d) ℂ) - unitaryCosPart P.1 =
      ((1 / 2 : ℝ) : ℂ) • ((P.1 - 1)ᴴ * (P.1 - 1)) := by
    have hPu : P.1ᴴ * P.1 = 1 := unitary_conjTranspose_mul_self P
    have hexp : (P.1 - 1)ᴴ * (P.1 - 1) =
        (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (P.1 + P.1ᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, hPu, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, two_smul]
      abel
    have h12 : ((1 / 2 : ℝ) : ℂ) * 2 = 1 := by norm_num
    unfold unitaryCosPart
    rw [hexp, smul_sub, smul_smul, h12, one_smul]
  have hdecomp : P.1 = (1 : Matrix (Fin d) (Fin d) ℂ) - (1 - unitaryCosPart P.1) +
      unitarySinPart P.1 := by
    rw [sub_sub_cancel, unitaryCosPart_add_sinPart]
  have htr : -(Matrix.trace (C * C * P.1)).re =
      -(Matrix.trace (C * C)).re + (Matrix.trace (C * C * (1 - unitaryCosPart P.1))).re := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, hsin0, add_zero]
    ring
  rw [htr]
  have h1 : -(Matrix.trace (C * C)).re = frobNorm C ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq C, frobInner_skew_eq_neg_trace_re hC]
  have h2 : (Matrix.trace (C * C * (1 - unitaryCosPart P.1))).re =
      -(1 / 2 : ℝ) * frobNorm (C * (P.1 - 1)ᴴ) ^ 2 := by
    rw [hcos_id, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcyc : Matrix.trace (C * C * ((P.1 - 1)ᴴ * (P.1 - 1))) =
        -Matrix.trace ((C * (P.1 - 1)ᴴ)ᴴ * (C * (P.1 - 1)ᴴ)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.trace_neg, neg_neg]
      calc Matrix.trace (C * C * ((P.1 - 1)ᴴ * (P.1 - 1)))
          = Matrix.trace ((C * (C * (P.1 - 1)ᴴ)) * (P.1 - 1)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((P.1 - 1) * (C * (C * (P.1 - 1)ᴴ))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((P.1 - 1) * C * (C * (P.1 - 1)ᴴ)) := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, Complex.neg_re]
    have hf : (Matrix.trace ((C * (P.1 - 1)ᴴ)ᴴ * (C * (P.1 - 1)ᴴ))).re =
        frobNorm (C * (P.1 - 1)ᴴ) ^ 2 := by
      rw [← frobInner_self_eq_frobNorm_sq (C * (P.1 - 1)ᴴ)]
      rfl
    rw [hf]
    ring
  rw [h1, h2]
  ring

lemma exp_conj_unitary_ecwh {d : ℕ} (W : Matrix.unitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (W.1 * A * W.1ᴴ) = W.1 * NormedSpace.exp A * W.1ᴴ := by
  let u : (Matrix (Fin d) (Fin d) ℂ)ˣ :=
    { val := W.1
      inv := W.1ᴴ
      val_inv := unitary_mul_conjTranspose_self W
      inv_val := unitary_conjTranspose_mul_self W }
  exact Matrix.exp_units_conj u A

/-- Right-exponentially perturbed unitary link field `U_e(t) = U_e * exp(t X_e)`. -/
def rightExpLinkField {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ e, (X e)ᴴ = -X e) (t : ℝ) : Link4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun e ↦ U e * expUnitary (t • X e) (skew_real_smul t (hX e))

/-- The four basepoint-transported skew-Hermitian link generators `(Y₁, Y₂, Y₃, Y₄)` of
    plaquette `p = (x, μ, ν)` under right-exponential perturbation `U_e · exp(t X_e)`. -/
def plaqBaseTransportedLinks {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : Fin 4 → Matrix (Fin d) (Fin d) ℂ :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let W₁ := U (x, μ)
  let W₂ := U (x, μ) * U (shiftSite4D x μ, ν)
  let W₄ := U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹
  fun k ↦ match k with
    | ⟨0, _⟩ => W₁.1 * X (x, μ) * W₁.1ᴴ
    | ⟨1, _⟩ => W₂.1 * X (shiftSite4D x μ, ν) * W₂.1ᴴ
    | ⟨2, _⟩ => -(W₂.1 * X (shiftSite4D x ν, μ) * W₂.1ᴴ)
    | ⟨3, _⟩ => -(W₄.1 * X (x, ν) * W₄.1ᴴ)

lemma plaqBaseTransportedLinks_skew {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) (k : Fin 4) :
    (plaqBaseTransportedLinks U X p k)ᴴ = -plaqBaseTransportedLinks U X p k := by
  fin_cases k <;> simp only [plaqBaseTransportedLinks, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc, neg_neg]

lemma plaqBaseTransportedLinks_add {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (k : Fin 4) :
    plaqBaseTransportedLinks U (fun e ↦ X e + Z e) p k =
      plaqBaseTransportedLinks U X p k + plaqBaseTransportedLinks U Z p k := by
  fin_cases k <;>
    simp only [plaqBaseTransportedLinks, Matrix.mul_add, Matrix.add_mul, neg_add]

lemma plaqBaseTransportedLinks_smul {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (k : Fin 4) :
    plaqBaseTransportedLinks U (fun e ↦ c • X e) p k =
      c • plaqBaseTransportedLinks U X p k := by
  fin_cases k <;>
    simp only [plaqBaseTransportedLinks, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_neg]

lemma plaqBaseTransportedLinks_zero {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) (k : Fin 4) :
    plaqBaseTransportedLinks U (fun _ ↦ 0) p k = 0 := by
  fin_cases k <;> simp [plaqBaseTransportedLinks]

/-- Exact covariant plaquette curl `C_p(U, X) = Y₁ + Y₂ + Y₃ + Y₄`. -/
def plaqCovCurlExact {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : Matrix (Fin d) (Fin d) ℂ :=
  plaqBaseTransportedLinks U X p 0 + plaqBaseTransportedLinks U X p 1 +
    plaqBaseTransportedLinks U X p 2 + plaqBaseTransportedLinks U X p 3

lemma plaqCovCurlExact_skew {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) :
    (plaqCovCurlExact U X p)ᴴ = -plaqCovCurlExact U X p := by
  unfold plaqCovCurlExact
  simp only [Matrix.conjTranspose_add, plaqBaseTransportedLinks_skew U hX p]
  abel

lemma plaqCovCurlExact_add {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCovCurlExact U (fun e ↦ X e + Z e) p =
      plaqCovCurlExact U X p + plaqCovCurlExact U Z p := by
  unfold plaqCovCurlExact
  simp only [plaqBaseTransportedLinks_add]
  abel

lemma plaqCovCurlExact_smul {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCovCurlExact U (fun e ↦ c • X e) p = c • plaqCovCurlExact U X p := by
  unfold plaqCovCurlExact
  simp only [plaqBaseTransportedLinks_smul, smul_add]

lemma plaqCovCurlExact_zero {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCovCurlExact U (fun _ ↦ 0) p = 0 := by
  unfold plaqCovCurlExact
  simp [plaqBaseTransportedLinks_zero]

/-- Exact ordered pairwise commutator bilinear form `∑_{1 ≤ i < j ≤ 4} [Y_i(X), Y_j(Z)]`. -/
def plaqCommutatorBilin {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : Matrix (Fin d) (Fin d) ℂ :=
  let YX := plaqBaseTransportedLinks U X p
  let YZ := plaqBaseTransportedLinks U Z p
  (YX 0 * YZ 1 - YZ 1 * YX 0) + (YX 0 * YZ 2 - YZ 2 * YX 0) +
    (YX 0 * YZ 3 - YZ 3 * YX 0) + (YX 1 * YZ 2 - YZ 2 * YX 1) +
    (YX 1 * YZ 3 - YZ 3 * YX 1) + (YX 2 * YZ 3 - YZ 3 * YX 2)

/-- Exact commutator sum `M_p(U, X) = ∑_{1 ≤ i < j ≤ 4} [Y_i, Y_j]`. -/
def plaqCommutatorSumExact {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) : Matrix (Fin d) (Fin d) ℂ :=
  plaqCommutatorBilin U X X p

lemma plaqCommutatorSumExact_skew {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {X : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) :
    (plaqCommutatorSumExact U X p)ᴴ = -plaqCommutatorSumExact U X p := by
  have hcomm_skew : ∀ i j : Fin 4,
      (plaqBaseTransportedLinks U X p i * plaqBaseTransportedLinks U X p j -
        plaqBaseTransportedLinks U X p j * plaqBaseTransportedLinks U X p i)ᴴ =
      -(plaqBaseTransportedLinks U X p i * plaqBaseTransportedLinks U X p j -
        plaqBaseTransportedLinks U X p j * plaqBaseTransportedLinks U X p i) := fun i j ↦ by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      plaqBaseTransportedLinks_skew U hX p i, plaqBaseTransportedLinks_skew U hX p j]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  unfold plaqCommutatorSumExact plaqCommutatorBilin
  dsimp only
  simp only [Matrix.conjTranspose_add, hcomm_skew]
  abel

/-- Covariant-curl quadratic term `q_curl(U, X, p) = ‖C_p(U, X)‖_F²`. -/
def wilsonPlaqQuadCurl {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) : ℝ :=
  frobNorm (plaqCovCurlExact U X p) ^ 2

/-- Exact non-positive cosine-softening quadratic term
    `q_cos(U, X, p) = -(1 / 2) ‖C_p(U, X) * (P_p - 1)ᴴ‖_F² ≤ 0`. -/
def wilsonPlaqQuadCos {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) : ℝ :=
  -(1 / 2 : ℝ) * frobNorm (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) ^ 2

/-- Exact non-Abelian spin-curvature paramagnetic quadratic term
    `q_para(U, X, p) = frobInner (M_p(U, X)) (unitarySinPart P_p)`. -/
def wilsonPlaqQuadPara {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) : ℝ :=
  frobInner (plaqCommutatorSumExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1)

lemma wilsonPlaqQuadCos_nonpos {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    wilsonPlaqQuadCos U X p ≤ 0 := by
  unfold wilsonPlaqQuadCos
  have hsq : 0 ≤ frobNorm (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) ^ 2 :=
    sq_nonneg _
  linarith

/-- **`ECWH1a` (`plaqRightExpHolonomy_eq_leftTransport_mul`):**
    Exact all-`t` algebraic identity pushing all 4 link exponentials to the plaquette basepoint:
    `P_p(U · exp(t X)) = exp(t Y₁) * exp(t Y₂) * exp(t Y₃) * exp(t Y₄) * P_p(U)`. -/
theorem plaqRightExpHolonomy_eq_leftTransport_mul {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (t : ℝ) (p : Plaquette4D N) :
    (plaquetteHolonomy4D (rightExpLinkField U X hX t) p).1 =
      NormedSpace.exp (t • plaqBaseTransportedLinks U X p 0) *
      NormedSpace.exp (t • plaqBaseTransportedLinks U X p 1) *
      NormedSpace.exp (t • plaqBaseTransportedLinks U X p 2) *
      NormedSpace.exp (t • plaqBaseTransportedLinks U X p 3) *
      (plaquetteHolonomy4D U p).1 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  set U₁ := U (x, μ)
  set U₂ := U (shiftSite4D x μ, ν)
  set U₃ := U (shiftSite4D x ν, μ)
  set U₄ := U (x, ν)
  set X₁ := X (x, μ)
  set X₂ := X (shiftSite4D x μ, ν)
  set X₃ := X (shiftSite4D x ν, μ)
  set X₄ := X (x, ν)
  set W₂ := U₁ * U₂
  set W₄ := U₁ * U₂ * U₃⁻¹
  have hE0 : NormedSpace.exp (t • (U₁.1 * X₁ * U₁.1ᴴ)) =
      U₁.1 * NormedSpace.exp (t • X₁) * U₁.1ᴴ := by
    have hsm : t • (U₁.1 * X₁ * U₁.1ᴴ) = U₁.1 * (t • X₁) * U₁.1ᴴ := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hsm, exp_conj_unitary_ecwh U₁]
  have hE1 : NormedSpace.exp (t • (W₂.1 * X₂ * W₂.1ᴴ)) =
      W₂.1 * NormedSpace.exp (t • X₂) * W₂.1ᴴ := by
    have hsm : t • (W₂.1 * X₂ * W₂.1ᴴ) = W₂.1 * (t • X₂) * W₂.1ᴴ := by
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hsm, exp_conj_unitary_ecwh W₂]
  have hE2 : NormedSpace.exp (t • (-(W₂.1 * X₃ * W₂.1ᴴ))) =
      W₂.1 * NormedSpace.exp (-(t • X₃)) * W₂.1ᴴ := by
    have hsm : t • (-(W₂.1 * X₃ * W₂.1ᴴ)) = W₂.1 * (-(t • X₃)) * W₂.1ᴴ := by
      rw [smul_neg, Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hsm, exp_conj_unitary_ecwh W₂]
  have hE3 : NormedSpace.exp (t • (-(W₄.1 * X₄ * W₄.1ᴴ))) =
      W₄.1 * NormedSpace.exp (-(t • X₄)) * W₄.1ᴴ := by
    have hsm : t • (-(W₄.1 * X₄ * W₄.1ᴴ)) = W₄.1 * (-(t • X₄)) * W₄.1ᴴ := by
      rw [smul_neg, Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [hsm, exp_conj_unitary_ecwh W₄]
  have hinv_exp : ∀ e : Link4D N,
      ((U e * expUnitary (t • X e) (skew_real_smul t (hX e)))⁻¹ :
        Matrix.unitaryGroup (Fin d) ℂ).1 =
        NormedSpace.exp (-(t • X e)) * (U e).1ᴴ := fun e ↦ by
    rw [mul_inv_rev, Submonoid.coe_mul, ← expUnitary_neg (t • X e) (skew_real_smul t (hX e)),
      expUnitary_val]
    rfl
  have hW₂_val : W₂.1 = U₁.1 * U₂.1 := rfl
  have hW₁W₂ : U₁.1ᴴ * W₂.1 = U₂.1 := by
    rw [hW₂_val, ← Matrix.mul_assoc, unitary_conjTranspose_mul_self U₁, Matrix.one_mul]
  have hW₂W₂ : W₂.1ᴴ * W₂.1 = 1 := unitary_conjTranspose_mul_self W₂
  have hW₂W₄ : W₂.1ᴴ * W₄.1 = U₃.1ᴴ := by
    change W₂.1ᴴ * (W₂.1 * U₃.1ᴴ) = U₃.1ᴴ
    rw [← Matrix.mul_assoc, hW₂W₂, Matrix.one_mul]
  have hW₄W₄ : W₄.1ᴴ * W₄.1 = 1 := unitary_conjTranspose_mul_self W₄
  have hP_val : (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 = W₄.1 * U₄.1ᴴ := rfl
  have hlhs : (plaquetteHolonomy4D (rightExpLinkField U X hX t) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 =
      U₁.1 * NormedSpace.exp (t • X₁) * (U₂.1 * NormedSpace.exp (t • X₂)) *
        (NormedSpace.exp (-(t • X₃)) * U₃.1ᴴ) * (NormedSpace.exp (-(t • X₄)) * U₄.1ᴴ) := by
    unfold plaquetteHolonomy4D rightExpLinkField
    simp only [Submonoid.coe_mul, expUnitary_val, hinv_exp]
    rfl
  rw [hlhs]
  unfold plaqBaseTransportedLinks
  dsimp only
  change U₁.1 * NormedSpace.exp (t • X₁) * (U₂.1 * NormedSpace.exp (t • X₂)) *
      (NormedSpace.exp (-(t • X₃)) * U₃.1ᴴ) * (NormedSpace.exp (-(t • X₄)) * U₄.1ᴴ) =
      NormedSpace.exp (t • (U₁.1 * X₁ * U₁.1ᴴ)) *
      NormedSpace.exp (t • (W₂.1 * X₂ * W₂.1ᴴ)) *
      NormedSpace.exp (t • (-(W₂.1 * X₃ * W₂.1ᴴ))) *
      NormedSpace.exp (t • (-(W₄.1 * X₄ * W₄.1ᴴ))) *
      (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1
  rw [hE0, hE1, hE2, hE3, hP_val]
  calc U₁.1 * NormedSpace.exp (t • X₁) * (U₂.1 * NormedSpace.exp (t • X₂)) *
        (NormedSpace.exp (-(t • X₃)) * U₃.1ᴴ) * (NormedSpace.exp (-(t • X₄)) * U₄.1ᴴ)
      = U₁.1 * NormedSpace.exp (t • X₁) * (U₁.1ᴴ * W₂.1) * NormedSpace.exp (t • X₂) *
          (W₂.1ᴴ * W₂.1) * NormedSpace.exp (-(t • X₃)) * (W₂.1ᴴ * W₄.1) *
          NormedSpace.exp (-(t • X₄)) * (W₄.1ᴴ * W₄.1) * U₄.1ᴴ := by
          rw [hW₁W₂, hW₂W₂, hW₂W₄, hW₄W₄]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U₁.1 * NormedSpace.exp (t • X₁) * U₁.1ᴴ * (W₂.1 * NormedSpace.exp (t • X₂) * W₂.1ᴴ) *
        (W₂.1 * NormedSpace.exp (-(t • X₃)) * W₂.1ᴴ) *
        (W₄.1 * NormedSpace.exp (-(t • X₄)) * W₄.1ᴴ) * (W₄.1 * U₄.1ᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Local gauge transformation of right-exponentially transported link fluctuations:
    `X^g(x, μ) = g(x + e_μ) X(x, μ) g(x + e_μ)ᴴ`. -/
def gaugeTransformSkewField {N : Fin 4 → ℕ} {d : ℕ}
    (g : Site4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) : Link4D N → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ (g (shiftSite4D e.1 e.2)).1 * X e * (g (shiftSite4D e.1 e.2)).1ᴴ

/-- **`ECWH1b` (`plaqCovCurlExact_and_quads_gauge_invariant`):**
    Under every local site gauge transformation `g`, all four `Y_k`, `C_p`, and `M_p` transform
    by `Ad_{g(p.1)}` at the plaquette basepoint, and `q_curl`, `q_cos`, `q_para` are invariant. -/
theorem plaqCovCurlExact_and_quads_gauge_invariant {N : Fin 4 → ℕ} {d : ℕ}
    (g : Site4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    (∀ k : Fin 4,
      plaqBaseTransportedLinks (gaugeTransform4D g U) (gaugeTransformSkewField g X) p k =
      (g p.1).1 * plaqBaseTransportedLinks U X p k * (g p.1).1ᴴ) ∧
    plaqCovCurlExact (gaugeTransform4D g U) (gaugeTransformSkewField g X) p =
      (g p.1).1 * plaqCovCurlExact U X p * (g p.1).1ᴴ ∧
    plaqCommutatorSumExact (gaugeTransform4D g U) (gaugeTransformSkewField g X) p =
      (g p.1).1 * plaqCommutatorSumExact U X p * (g p.1).1ᴴ ∧
    wilsonPlaqQuadCurl (gaugeTransform4D g U) (gaugeTransformSkewField g X) p =
      wilsonPlaqQuadCurl U X p ∧
    wilsonPlaqQuadCos (gaugeTransform4D g U) (gaugeTransformSkewField g X) p =
      wilsonPlaqQuadCos U X p ∧
    wilsonPlaqQuadPara (gaugeTransform4D g U) (gaugeTransformSkewField g X) p =
      wilsonPlaqQuadPara U X p := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have hcomm : shiftSite4D (shiftSite4D x ν) μ = shiftSite4D (shiftSite4D x μ) ν :=
    shiftSite4D_comm x hne.symm
  have hconj_mul : ∀ (W : Matrix.unitaryGroup (Fin d) ℂ) (gx gy : Matrix.unitaryGroup (Fin d) ℂ)
      (A : Matrix (Fin d) (Fin d) ℂ),
      (gx * W * gy⁻¹).1 * (gy.1 * A * gy.1ᴴ) * (gx * W * gy⁻¹).1ᴴ =
        gx.1 * (W.1 * A * W.1ᴴ) * gx.1ᴴ := fun W gx gy A ↦ by
    have hgy_inv : (gy⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 = gy.1ᴴ := rfl
    have h1 : gy.1ᴴ * gy.1 = 1 := unitary_conjTranspose_mul_self gy
    have h2 : gy.1 * gy.1ᴴ = 1 := unitary_mul_conjTranspose_self gy
    simp only [Submonoid.coe_mul, hgy_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc gx.1 * W.1 * gy.1ᴴ * (gy.1 * A * gy.1ᴴ) * (gy.1 * (W.1ᴴ * gx.1ᴴ))
        = gx.1 * W.1 * (gy.1ᴴ * gy.1) * A * (gy.1ᴴ * gy.1) * W.1ᴴ * gx.1ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = gx.1 * (W.1 * A * W.1ᴴ) * gx.1ᴴ := by
            rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hY : ∀ k : Fin 4,
      plaqBaseTransportedLinks (gaugeTransform4D g U) (gaugeTransformSkewField g X)
        ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k =
      (g x).1 * plaqBaseTransportedLinks U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k * (g x).1ᴴ := fun k ↦ by
    fin_cases k
    · simpa [plaqBaseTransportedLinks, gaugeTransform4D, gaugeTransformSkewField] using
        hconj_mul (U (x, μ)) (g x) (g (shiftSite4D x μ)) (X (x, μ))
    · have hW2 : gaugeTransform4D g U (x, μ) * gaugeTransform4D g U (shiftSite4D x μ, ν) =
          g x * (U (x, μ) * U (shiftSite4D x μ, ν)) * (g (shiftSite4D (shiftSite4D x μ) ν))⁻¹ := by
        simp only [gaugeTransform4D]; group
      simpa [plaqBaseTransportedLinks, gaugeTransformSkewField, hW2] using
        hconj_mul (U (x, μ) * U (shiftSite4D x μ, ν)) (g x)
          (g (shiftSite4D (shiftSite4D x μ) ν)) (X (shiftSite4D x μ, ν))
    · have hW2 : gaugeTransform4D g U (x, μ) * gaugeTransform4D g U (shiftSite4D x μ, ν) =
          g x * (U (x, μ) * U (shiftSite4D x μ, ν)) * (g (shiftSite4D (shiftSite4D x μ) ν))⁻¹ := by
        simp only [gaugeTransform4D]; group
      have hsub := hconj_mul (U (x, μ) * U (shiftSite4D x μ, ν)) (g x)
        (g (shiftSite4D (shiftSite4D x μ) ν)) (X (shiftSite4D x ν, μ))
      simp only [plaqBaseTransportedLinks, gaugeTransformSkewField, hW2, hcomm]
      rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
    · have hW4 : gaugeTransform4D g U (x, μ) * gaugeTransform4D g U (shiftSite4D x μ, ν) *
          (gaugeTransform4D g U (shiftSite4D x ν, μ))⁻¹ =
          g x * (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹) *
            (g (shiftSite4D x ν))⁻¹ := by
        simp only [gaugeTransform4D, hcomm]; group
      have hsub := hconj_mul (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹)
        (g x) (g (shiftSite4D x ν)) (X (x, ν))
      simp only [plaqBaseTransportedLinks, gaugeTransformSkewField, hW4]
      rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
  have hC : plaqCovCurlExact (gaugeTransform4D g U) (gaugeTransformSkewField g X)
      ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ =
      (g x).1 * plaqCovCurlExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ * (g x).1ᴴ := by
    unfold plaqCovCurlExact
    simp only [hY, ← Matrix.mul_add, ← Matrix.add_mul]
  have hcomm_conj : ∀ A B : Matrix (Fin d) (Fin d) ℂ,
      ((g x).1 * A * (g x).1ᴴ) * ((g x).1 * B * (g x).1ᴴ) -
        ((g x).1 * B * (g x).1ᴴ) * ((g x).1 * A * (g x).1ᴴ) =
      (g x).1 * (A * B - B * A) * (g x).1ᴴ := fun A B ↦ by
    have hgu : (g x).1ᴴ * (g x).1 = 1 := unitary_conjTranspose_mul_self (g x)
    have hprod : ∀ P Q : Matrix (Fin d) (Fin d) ℂ,
        ((g x).1 * P * (g x).1ᴴ) * ((g x).1 * Q * (g x).1ᴴ) = (g x).1 * (P * Q) * (g x).1ᴴ := by
      intro P Q
      calc (g x).1 * P * (g x).1ᴴ * ((g x).1 * Q * (g x).1ᴴ)
          = (g x).1 * P * ((g x).1ᴴ * (g x).1) * Q * (g x).1ᴴ := by simp only [Matrix.mul_assoc]
        _ = (g x).1 * (P * Q) * (g x).1ᴴ := by
              rw [hgu]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hprod A B, hprod B A, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hM : plaqCommutatorSumExact (gaugeTransform4D g U) (gaugeTransformSkewField g X)
      ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ =
      (g x).1 * plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ * (g x).1ᴴ := by
    unfold plaqCommutatorSumExact plaqCommutatorBilin
    dsimp only
    simp only [hY, hcomm_conj, ← Matrix.add_mul, ← Matrix.mul_add]
  have hP : (plaquetteHolonomy4D (gaugeTransform4D g U) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 =
      (g x).1 * (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 * (g x).1ᴴ := by
    rw [plaquetteHolonomy4D_gaugeTransform]
    rfl
  have hq_curl : wilsonPlaqQuadCurl (gaugeTransform4D g U) (gaugeTransformSkewField g X)
      ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ = wilsonPlaqQuadCurl U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := by
    unfold wilsonPlaqQuadCurl
    rw [hC, frobNorm_conj_unitary_left (g x)]
  have hq_cos : wilsonPlaqQuadCos (gaugeTransform4D g U) (gaugeTransformSkewField g X)
      ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ = wilsonPlaqQuadCos U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := by
    unfold wilsonPlaqQuadCos
    have hPsub : ((plaquetteHolonomy4D (gaugeTransform4D g U) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ =
        (g x).1 * ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ * (g x).1ᴴ := by
      have h1 : (g x).1 * (1 : Matrix (Fin d) (Fin d) ℂ) * (g x).1ᴴ = 1 := by
        rw [Matrix.mul_one, unitary_mul_conjTranspose_self]
      conv_lhs => rw [hP, ← h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hgu : (g x).1ᴴ * (g x).1 = 1 := unitary_conjTranspose_mul_self (g x)
    have hmul : plaqCovCurlExact (gaugeTransform4D g U) (gaugeTransformSkewField g X)
          ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ *
          ((plaquetteHolonomy4D (gaugeTransform4D g U) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ =
        (g x).1 * (plaqCovCurlExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ *
          ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ) * (g x).1ᴴ := by
      rw [hC, hPsub]
      calc (g x).1 * plaqCovCurlExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ * (g x).1ᴴ *
            ((g x).1 * ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ * (g x).1ᴴ)
          = (g x).1 * plaqCovCurlExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ * ((g x).1ᴴ * (g x).1) *
              ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ * (g x).1ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = (g x).1 * (plaqCovCurlExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ *
              ((plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 - 1)ᴴ) * (g x).1ᴴ := by
              rw [hgu]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hmul, frobNorm_conj_unitary_left (g x)]
  have hq_para : wilsonPlaqQuadPara (gaugeTransform4D g U) (gaugeTransformSkewField g X)
      ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ = wilsonPlaqQuadPara U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := by
    unfold wilsonPlaqQuadPara frobInner
    rw [hM, hP, unitarySinPart_conj_unitary (g x)]
    have hgu : (g x).1ᴴ * (g x).1 = 1 := unitary_conjTranspose_mul_self (g x)
    have hgu' : (g x).1 * (g x).1ᴴ = 1 := unitary_mul_conjTranspose_self (g x)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have htr : Matrix.trace ((g x).1 * (plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
          (g x).1ᴴ * ((g x).1 * unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 *
          (g x).1ᴴ)) =
        Matrix.trace ((plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
          unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1) := by
      calc Matrix.trace ((g x).1 * (plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
              (g x).1ᴴ * ((g x).1 * unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1 *
              (g x).1ᴴ))
          = Matrix.trace (((g x).1 * (plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
              ((g x).1ᴴ * (g x).1) *
              unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1) * (g x).1ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((g x).1ᴴ * ((g x).1 *
              (plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
              unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1)) := by
              rw [hgu, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = Matrix.trace ((plaqCommutatorSumExact U X ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩)ᴴ *
              unitarySinPart (plaquetteHolonomy4D U ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩).1) := by
              simp only [← Matrix.mul_assoc, hgu, Matrix.one_mul]
    simpa [Matrix.mul_assoc] using congrArg Complex.re htr
  exact ⟨hY, hC, hM, hq_curl, hq_cos, hq_para⟩

/-- Exact single-plaquette Wilson deficit `f_p(t) = d - Re Tr(P_p(U · exp(t X)))`. -/
def wilsonPlaqDeficitCurve {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) (t : ℝ) : ℝ :=
  (d : ℝ) - (Matrix.trace (plaquetteHolonomy4D (rightExpLinkField U X hX t) p).1).re

/-- Exact first-derivative curve `f_p'(t)` of `wilsonPlaqDeficitCurve`. -/
def wilsonPlaqDeficitDeriv1Curve {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (t : ℝ) : ℝ :=
  let Y := plaqBaseTransportedLinks U X p
  let E0 := NormedSpace.exp (t • Y 0)
  let E1 := NormedSpace.exp (t • Y 1)
  let E2 := NormedSpace.exp (t • Y 2)
  let E3 := NormedSpace.exp (t • Y 3)
  let F' := (E0 * Y 0) * E1 * E2 * E3 + E0 * (E1 * Y 1) * E2 * E3 +
    E0 * E1 * (E2 * Y 2) * E3 + E0 * E1 * E2 * (E3 * Y 3);
  -(Matrix.trace (F' * (plaquetteHolonomy4D U p).1)).re

private def traceReMulRightL_ecwh {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ where
  toFun := fun A ↦ (Matrix.trace (A * P)).re
  map_add' := fun A B ↦ by
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  map_smul' := fun r A ↦ by
    simp only [Algebra.smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RingHom.id_apply, smul_eq_mul]

private lemma hasDerivAt_exp_prod4_trace_re_ecwh {d : ℕ}
    (Y : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Matrix.trace ((NormedSpace.exp (s • Y 0) * NormedSpace.exp (s • Y 1) *
        NormedSpace.exp (s • Y 2) * NormedSpace.exp (s • Y 3)) * P)).re)
      ((Matrix.trace (((NormedSpace.exp (t • Y 0) * Y 0) * NormedSpace.exp (t • Y 1) *
          NormedSpace.exp (t • Y 2) * NormedSpace.exp (t • Y 3) +
        NormedSpace.exp (t • Y 0) * (NormedSpace.exp (t • Y 1) * Y 1) *
          NormedSpace.exp (t • Y 2) * NormedSpace.exp (t • Y 3) +
        NormedSpace.exp (t • Y 0) * NormedSpace.exp (t • Y 1) *
          (NormedSpace.exp (t • Y 2) * Y 2) * NormedSpace.exp (t • Y 3) +
        NormedSpace.exp (t • Y 0) * NormedSpace.exp (t • Y 1) *
          NormedSpace.exp (t • Y 2) * (NormedSpace.exp (t • Y 3) * Y 3)) * P)).re) t := by
  have h0 := hasDerivAt_exp_smul_const (Y 0) t
  have h1 := hasDerivAt_exp_smul_const (Y 1) t
  have h2 := hasDerivAt_exp_smul_const (Y 2) t
  have h3 := hasDerivAt_exp_smul_const (Y 3) t
  have h0123 := ((h0.mul h1).mul h2).mul h3
  let L := LinearMap.toContinuousLinearMap (traceReMulRightL_ecwh P)
  have htr := L.hasFDerivAt.comp_hasDerivAt t h0123
  refine htr.congr_deriv ?_
  change (Matrix.trace (_ * P)).re = (Matrix.trace (_ * P)).re
  congr 2
  simp only [Pi.mul_apply, Matrix.add_mul, Matrix.mul_assoc]
  abel

private lemma hasDerivAt_exp_prod4_deriv1_zero_trace_re_ecwh {d : ℕ}
    (Y : Fin 4 → Matrix (Fin d) (Fin d) ℂ) (P : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt
      (fun s : ℝ ↦ (Matrix.trace ((
        (NormedSpace.exp (s • Y 0) * Y 0) * NormedSpace.exp (s • Y 1) *
          NormedSpace.exp (s • Y 2) * NormedSpace.exp (s • Y 3) +
        NormedSpace.exp (s • Y 0) * (NormedSpace.exp (s • Y 1) * Y 1) *
          NormedSpace.exp (s • Y 2) * NormedSpace.exp (s • Y 3) +
        NormedSpace.exp (s • Y 0) * NormedSpace.exp (s • Y 1) *
          (NormedSpace.exp (s • Y 2) * Y 2) * NormedSpace.exp (s • Y 3) +
        NormedSpace.exp (s • Y 0) * NormedSpace.exp (s • Y 1) *
          NormedSpace.exp (s • Y 2) * (NormedSpace.exp (s • Y 3) * Y 3)) * P)).re)
      ((Matrix.trace (((Y 0 + Y 1 + Y 2 + Y 3) * (Y 0 + Y 1 + Y 2 + Y 3) +
        ((Y 0 * Y 1 - Y 1 * Y 0) + (Y 0 * Y 2 - Y 2 * Y 0) +
          (Y 0 * Y 3 - Y 3 * Y 0) + (Y 1 * Y 2 - Y 2 * Y 1) +
          (Y 1 * Y 3 - Y 3 * Y 1) + (Y 2 * Y 3 - Y 3 * Y 2))) * P)).re) 0 := by
  have he : ∀ k : Fin 4, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Y k)) (Y k) 0 := fun k ↦
    (hasDerivAt_exp_smul_const (Y k) (0 : ℝ)).congr_deriv
      (by simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul])
  have heY := fun k : Fin 4 ↦ (he k).mul_const (Y k)
  have ht0 := (((heY 0).mul (he 1)).mul (he 2)).mul (he 3)
  have ht1 := (((he 0).mul (heY 1)).mul (he 2)).mul (he 3)
  have ht2 := (((he 0).mul (he 1)).mul (heY 2)).mul (he 3)
  have ht3 := (((he 0).mul (he 1)).mul (he 2)).mul (heY 3)
  have htsum := ((ht0.add ht1).add ht2).add ht3
  let L := LinearMap.toContinuousLinearMap (traceReMulRightL_ecwh P)
  have htr := L.hasFDerivAt.comp_hasDerivAt 0 htsum
  refine htr.congr_deriv ?_
  change (Matrix.trace (_ * P)).re = (Matrix.trace (_ * P)).re
  congr 2
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    Matrix.mul_one]
  noncomm_ring

/-- **`ECWH1c` (`wilsonPlaqDeficit_hasDerivAt_first_and_second_exact`):**
    Exact unconditional `HasDerivAt` 1st and 2nd derivatives of the Wilson plaquette deficit
    `f_p(t) = d - Re Tr(P_p(U · exp(t X)))` at `t = 0`:
    1. `HasDerivAt (wilsonPlaqDeficitCurve U X hX p) (wilsonPlaqDeficitDeriv1Curve U X p t) t`
       for every `t : ℝ`, with `f_p'(0) = frobInner (plaqCovCurlExact U X p) (unitarySinPart P_p)`;
    2. `HasDerivAt (wilsonPlaqDeficitDeriv1Curve U X p) (q_curl + q_cos + q_para) 0`;
    3. `q_cos ≤ 0` unconditionally everywhere. -/
theorem wilsonPlaqDeficit_hasDerivAt_first_and_second_exact {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) :
    (∀ t : ℝ, HasDerivAt (wilsonPlaqDeficitCurve U X hX p)
      (wilsonPlaqDeficitDeriv1Curve U X p t) t) ∧
    wilsonPlaqDeficitDeriv1Curve U X p 0 =
      frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) ∧
    HasDerivAt (wilsonPlaqDeficitDeriv1Curve U X p)
      (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p) 0 ∧
    wilsonPlaqQuadCos U X p ≤ 0 := by
  have hcurve_eq : wilsonPlaqDeficitCurve U X hX p = fun t ↦ (d : ℝ) -
      (Matrix.trace ((NormedSpace.exp (t • plaqBaseTransportedLinks U X p 0) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 1) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 2) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 3)) *
        (plaquetteHolonomy4D U p).1)).re := by
    funext t
    unfold wilsonPlaqDeficitCurve
    rw [plaqRightExpHolonomy_eq_leftTransport_mul U X hX t p]
  have hd1 : ∀ t : ℝ, HasDerivAt (wilsonPlaqDeficitCurve U X hX p)
      (wilsonPlaqDeficitDeriv1Curve U X p t) t := fun t ↦ by
    rw [hcurve_eq]
    have htr := hasDerivAt_exp_prod4_trace_re_ecwh (plaqBaseTransportedLinks U X p)
      (plaquetteHolonomy4D U p).1 t
    exact ((hasDerivAt_const t (d : ℝ)).sub htr).congr_deriv
      (by unfold wilsonPlaqDeficitDeriv1Curve; ring)
  have hd1_zero : wilsonPlaqDeficitDeriv1Curve U X p 0 =
      frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) := by
    unfold wilsonPlaqDeficitDeriv1Curve
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
    change -(Matrix.trace (plaqCovCurlExact U X p * (plaquetteHolonomy4D U p).1)).re = _
    exact frobInner_skew_unitary_eq_sinPart (plaqCovCurlExact_skew U hX p)
      (plaquetteHolonomy4D U p).1
  have hd2 : HasDerivAt (wilsonPlaqDeficitDeriv1Curve U X p)
      (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p + wilsonPlaqQuadPara U X p) 0 := by
    have htr2 := hasDerivAt_exp_prod4_deriv1_zero_trace_re_ecwh (plaqBaseTransportedLinks U X p)
      (plaquetteHolonomy4D U p).1
    have hneg : HasDerivAt (wilsonPlaqDeficitDeriv1Curve U X p)
        (-(Matrix.trace (((plaqBaseTransportedLinks U X p 0 + plaqBaseTransportedLinks U X p 1 +
            plaqBaseTransportedLinks U X p 2 + plaqBaseTransportedLinks U X p 3) *
          (plaqBaseTransportedLinks U X p 0 + plaqBaseTransportedLinks U X p 1 +
            plaqBaseTransportedLinks U X p 2 + plaqBaseTransportedLinks U X p 3) +
          ((plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 1 -
              plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 0) +
            (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 2 -
              plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 0) +
            (plaqBaseTransportedLinks U X p 0 * plaqBaseTransportedLinks U X p 3 -
              plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 0) +
            (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 2 -
              plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 1) +
            (plaqBaseTransportedLinks U X p 1 * plaqBaseTransportedLinks U X p 3 -
              plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 1) +
            (plaqBaseTransportedLinks U X p 2 * plaqBaseTransportedLinks U X p 3 -
              plaqBaseTransportedLinks U X p 3 * plaqBaseTransportedLinks U X p 2))) *
          (plaquetteHolonomy4D U p).1)).re) 0 := htr2.neg
    refine hneg.congr_deriv ?_
    change -(Matrix.trace ((plaqCovCurlExact U X p * plaqCovCurlExact U X p +
      plaqCommutatorSumExact U X p) * (plaquetteHolonomy4D U p).1)).re = _
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, neg_add,
      neg_trace_re_skewSq_mul_unitary (plaqCovCurlExact_skew U hX p) (plaquetteHolonomy4D U p),
      frobInner_skew_unitary_eq_sinPart (plaqCommutatorSumExact_skew U hX p)
        (plaquetteHolonomy4D U p).1]
    unfold wilsonPlaqQuadCurl wilsonPlaqQuadCos wilsonPlaqQuadPara
    ring
  exact ⟨hd1, hd1_zero, hd2, wilsonPlaqQuadCos_nonpos U X p⟩


/-! ### Section 2 (`ECWH2`): Symmetric Real Hessian Matrices, Link-Diagonal Vanishing & `U(1)` -/

/-- Expand a real coordinate vector `v : Link4D N × Fin m → ℝ` into a matrix link field
    `X(e) = ∑ a, v (e, a) • T a`. -/
def vecToSkewField {N : Fin 4 → ℕ} {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (v : Link4D N × Fin m → ℝ) :
    Link4D N → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ ∑ a : Fin m, (v (e, a)) • T a

/-- Single basis-mode matrix link field supported at link `e₀` with generator `T a₀`. -/
def basisLinkSkewField {N : Fin 4 → ℕ} {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (i : Link4D N × Fin m) :
    Link4D N → Matrix (Fin d) (Fin d) ℂ :=
  fun e ↦ if e = i.1 then T i.2 else 0

lemma vecToSkewField_skew {N : Fin 4 → ℕ} {d m : ℕ}
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ∀ a, (T a)ᴴ = -T a)
    (v : Link4D N × Fin m → ℝ) (e : Link4D N) :
    (vecToSkewField T v e)ᴴ = -vecToSkewField T v e := by
  unfold vecToSkewField
  rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [conjTranspose_real_smul, hT a, smul_neg]

lemma vecToSkewField_eq_sum_basis {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (v : Link4D N × Fin m → ℝ) (e : Link4D N) :
    vecToSkewField T v e = ∑ i : Link4D N × Fin m, (v i) • basisLinkSkewField T i e := by
  rw [Fintype.sum_prod_type]
  unfold vecToSkewField basisLinkSkewField
  rw [Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp
  · intro e' _ hne
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [Ne.symm hne]
  · intro he; exact absurd (Finset.mem_univ e) he

lemma plaqBaseTransportedLinks_sum_ecwh {N : Fin 4 → ℕ} {d : ℕ} {ι : Type*} (s : Finset ι)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : ι → Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (k : Fin 4) :
    plaqBaseTransportedLinks U (fun e ↦ ∑ i ∈ s, X i e) p k =
      ∑ i ∈ s, plaqBaseTransportedLinks U (X i) p k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [plaqBaseTransportedLinks_zero]
  | insert a s ha ih =>
    have hfun : (fun e ↦ ∑ i ∈ insert a s, X i e) =
        (fun e ↦ X a e + ∑ i ∈ s, X i e) := by
      funext e; exact Finset.sum_insert ha
    rw [hfun, plaqBaseTransportedLinks_add, ih, Finset.sum_insert ha]

lemma plaqCovCurlExact_sum_ecwh {N : Fin 4 → ℕ} {d : ℕ} {ι : Type*} (s : Finset ι)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : ι → Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCovCurlExact U (fun e ↦ ∑ i ∈ s, X i e) p =
      ∑ i ∈ s, plaqCovCurlExact U (X i) p := by
  unfold plaqCovCurlExact
  simp only [plaqBaseTransportedLinks_sum_ecwh, Finset.sum_add_distrib]

/-- Symmetric bilinear form of the covariant-curl Hessian channel at plaquette `p`. -/
def wilsonPlaqBilinCurl {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  frobInner (plaqCovCurlExact U X p) (plaqCovCurlExact U Z p)

/-- Symmetric bilinear form of the cosine-softening Hessian channel at plaquette `p`. -/
def wilsonPlaqBilinCos {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  -(1 / 2 : ℝ) *
    frobInner (plaqCovCurlExact U X p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)
      (plaqCovCurlExact U Z p * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)

/-- Symmetric bilinear form of the non-Abelian paramagnetic Hessian channel at plaquette `p`. -/
def wilsonPlaqBilinPara {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    (frobInner (plaqCommutatorBilin U X Z p) (unitarySinPart (plaquetteHolonomy4D U p).1) +
      frobInner (plaqCommutatorBilin U Z X p) (unitarySinPart (plaquetteHolonomy4D U p).1))

lemma frobInner_sum_left_ecwh {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B :=
  frobInner_sum_left_general s A B

private lemma plaqCommutatorBilin_sum_left_ecwh {N : Fin 4 → ℕ} {d : ℕ} {ι : Type*} (s : Finset ι)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : ι → Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCommutatorBilin U (fun e ↦ ∑ i ∈ s, X i e) Z p =
      ∑ i ∈ s, plaqCommutatorBilin U (X i) Z p := by
  have hterm : ∀ k l : Fin 4,
      (plaqBaseTransportedLinks U (fun e ↦ ∑ i ∈ s, X i e) p k *
          plaqBaseTransportedLinks U Z p l -
        plaqBaseTransportedLinks U Z p l *
          plaqBaseTransportedLinks U (fun e ↦ ∑ i ∈ s, X i e) p k) =
      ∑ i ∈ s, (plaqBaseTransportedLinks U (X i) p k * plaqBaseTransportedLinks U Z p l -
        plaqBaseTransportedLinks U Z p l * plaqBaseTransportedLinks U (X i) p k) := fun k l ↦ by
    rw [plaqBaseTransportedLinks_sum_ecwh, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  unfold plaqCommutatorBilin
  dsimp only
  simp only [hterm, Finset.sum_add_distrib]

private lemma plaqCommutatorBilin_sum_right_ecwh {N : Fin 4 → ℕ} {d : ℕ} {ι : Type*} (s : Finset ι)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (Z : ι → Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCommutatorBilin U X (fun e ↦ ∑ i ∈ s, Z i e) p =
      ∑ i ∈ s, plaqCommutatorBilin U X (Z i) p := by
  have hterm : ∀ k l : Fin 4,
      (plaqBaseTransportedLinks U X p k *
          plaqBaseTransportedLinks U (fun e ↦ ∑ i ∈ s, Z i e) p l -
        plaqBaseTransportedLinks U (fun e ↦ ∑ i ∈ s, Z i e) p l *
          plaqBaseTransportedLinks U X p k) =
      ∑ i ∈ s, (plaqBaseTransportedLinks U X p k * plaqBaseTransportedLinks U (Z i) p l -
        plaqBaseTransportedLinks U (Z i) p l * plaqBaseTransportedLinks U X p k) := fun k l ↦ by
    rw [plaqBaseTransportedLinks_sum_ecwh, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  unfold plaqCommutatorBilin
  dsimp only
  simp only [hterm, Finset.sum_add_distrib]

private lemma plaqCommutatorBilin_smul_left_ecwh {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCommutatorBilin U (fun e ↦ c • X e) Z p = c • plaqCommutatorBilin U X Z p := by
  unfold plaqCommutatorBilin
  dsimp only
  simp only [plaqBaseTransportedLinks_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_sub, smul_add]

private lemma plaqCommutatorBilin_smul_right_ecwh {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ)
    (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    plaqCommutatorBilin U X (fun e ↦ c • Z e) p = c • plaqCommutatorBilin U X Z p := by
  unfold plaqCommutatorBilin
  dsimp only
  simp only [plaqBaseTransportedLinks_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_sub, smul_add]

/-- Exact real symmetric covariant-curl Hessian matrix `H_curl(U)` on `Link4D N × Fin m`. -/
def wilsonHessMatCurl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Plaquette4D N, wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j)

/-- Exact real symmetric cosine-softening Hessian matrix `H_cos(U)` on `Link4D N × Fin m`. -/
def wilsonHessMatCos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Plaquette4D N, wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j)

/-- Exact real symmetric paramagnetic spin-curvature Hessian matrix `H_para(U)`. -/
def wilsonHessMatPara {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Plaquette4D N, wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)

/-- Exact total real symmetric Wilson Hessian matrix `H_total = H_curl + H_cos + H_para`. -/
def wilsonHessMatTotal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  wilsonHessMatCurl U T + wilsonHessMatCos U T + wilsonHessMatPara U T

private lemma bilin_vec_quad_eq_ecwh {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (B : (Link4D N → Matrix (Fin d) (Fin d) ℂ) → (Link4D N → Matrix (Fin d) (Fin d) ℂ) → ℝ)
    (hsumL : ∀ (s : Finset (Link4D N × Fin m))
      (X : (Link4D N × Fin m) → Link4D N → Matrix (Fin d) (Fin d) ℂ) Z,
      B (fun e ↦ ∑ i ∈ s, X i e) Z = ∑ i ∈ s, B (X i) Z)
    (hsumR : ∀ (s : Finset (Link4D N × Fin m)) X
      (Z : (Link4D N × Fin m) → Link4D N → Matrix (Fin d) (Fin d) ℂ),
      B X (fun e ↦ ∑ j ∈ s, Z j e) = ∑ j ∈ s, B X (Z j))
    (hsmulL : ∀ (c : ℝ) X Z, B (fun e ↦ c • X e) Z = c * B X Z)
    (hsmulR : ∀ (c : ℝ) X Z, B X (fun e ↦ c • Z e) = c * B X Z)
    (v : Link4D N × Fin m → ℝ) :
    dotProduct v ((Matrix.of fun i j ↦
        B (basisLinkSkewField T i) (basisLinkSkewField T j)).mulVec v) =
      B (vecToSkewField T v) (vecToSkewField T v) := by
  have hv_eq : vecToSkewField T v =
      fun e ↦ ∑ i : Link4D N × Fin m, (v i) • basisLinkSkewField T i e := by
    funext e; exact vecToSkewField_eq_sum_basis T v e
  rw [hv_eq, hsumL Finset.univ]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmulL,
    hsumR Finset.univ (basisLinkSkewField T i) (fun j e ↦ (v j) • basisLinkSkewField T j e),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmulR]
  simp only [Matrix.of_apply]
  ring

/-- **`ECWH2a` (`wilsonHessMat_symm_and_threeTerm_split`):**
    All four matrices `H_curl`, `H_cos`, `H_para`, `H_total` are real symmetric, satisfy
    `H_total = H_curl + H_cos + H_para`, match the exact plaquette-sum quadratic forms
    `∑_p q_curl`, `∑_p q_cos`, `∑_p q_para`, and satisfy `vᵀ H_cos v ≤ 0` everywhere. -/
theorem wilsonHessMat_symm_and_threeTerm_split {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (wilsonHessMatCurl U T).IsSymm ∧
    (wilsonHessMatCos U T).IsSymm ∧
    (wilsonHessMatPara U T).IsSymm ∧
    (wilsonHessMatTotal U T).IsSymm ∧
    (∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatCurl U T).mulVec v) =
        ∑ p : Plaquette4D N, wilsonPlaqQuadCurl U (vecToSkewField T v) p) ∧
    (∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatCos U T).mulVec v) =
        ∑ p : Plaquette4D N, wilsonPlaqQuadCos U (vecToSkewField T v) p) ∧
    (∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatPara U T).mulVec v) =
        ∑ p : Plaquette4D N, wilsonPlaqQuadPara U (vecToSkewField T v) p) ∧
    (∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatTotal U T).mulVec v) =
        ∑ p : Plaquette4D N, (wilsonPlaqQuadCurl U (vecToSkewField T v) p +
          wilsonPlaqQuadCos U (vecToSkewField T v) p +
          wilsonPlaqQuadPara U (vecToSkewField T v) p)) ∧
    (∀ v : Link4D N × Fin m → ℝ, dotProduct v ((wilsonHessMatCos U T).mulVec v) ≤ 0) := by
  have hsym_curl : (wilsonHessMatCurl U T).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, wilsonHessMatCurl, Matrix.of_apply, wilsonPlaqBilinCurl]
    exact Finset.sum_congr rfl fun p _ ↦ frobInner_symm _ _
  have hsym_cos : (wilsonHessMatCos U T).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, wilsonHessMatCos, Matrix.of_apply, wilsonPlaqBilinCos]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [frobInner_symm]
  have hsym_para : (wilsonHessMatPara U T).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, wilsonHessMatPara, Matrix.of_apply, wilsonPlaqBilinPara]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hsym_tot : (wilsonHessMatTotal U T).IsSymm := by
    unfold wilsonHessMatTotal
    exact (hsym_curl.add hsym_cos).add hsym_para
  have hq_curl : ∀ v, dotProduct v ((wilsonHessMatCurl U T).mulVec v) =
      ∑ p : Plaquette4D N, wilsonPlaqQuadCurl U (vecToSkewField T v) p := fun v ↦ by
    have h := bilin_vec_quad_eq_ecwh T
      (fun X Z ↦ ∑ p : Plaquette4D N, wilsonPlaqBilinCurl U p X Z)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinCurl, plaqCovCurlExact_sum_ecwh, frobInner_sum_left_ecwh]
        exact Finset.sum_comm)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinCurl, plaqCovCurlExact_sum_ecwh, frobInner_sum_right_general]
        exact Finset.sum_comm)
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinCurl, plaqCovCurlExact_smul, frobInner_smul_left,
          ← Finset.mul_sum])
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinCurl, plaqCovCurlExact_smul, frobInner_smul_right,
          ← Finset.mul_sum])
      v
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    exact frobInner_self_eq_frobNorm_sq _
  have hq_cos : ∀ v, dotProduct v ((wilsonHessMatCos U T).mulVec v) =
      ∑ p : Plaquette4D N, wilsonPlaqQuadCos U (vecToSkewField T v) p := fun v ↦ by
    have h := bilin_vec_quad_eq_ecwh T
      (fun X Z ↦ ∑ p : Plaquette4D N, wilsonPlaqBilinCos U p X Z)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinCos, plaqCovCurlExact_sum_ecwh, Finset.sum_mul,
          frobInner_sum_left_ecwh, Finset.mul_sum]
        exact Finset.sum_comm)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinCos, plaqCovCurlExact_sum_ecwh, Finset.sum_mul,
          frobInner_sum_right_general, Finset.mul_sum]
        exact Finset.sum_comm)
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinCos, plaqCovCurlExact_smul, Algebra.smul_mul_assoc,
          frobInner_smul_left]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring)
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinCos, plaqCovCurlExact_smul, Algebra.smul_mul_assoc,
          frobInner_smul_right]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring)
      v
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    unfold wilsonPlaqBilinCos wilsonPlaqQuadCos
    rw [frobInner_self_eq_frobNorm_sq]
  have hq_para : ∀ v, dotProduct v ((wilsonHessMatPara U T).mulVec v) =
      ∑ p : Plaquette4D N, wilsonPlaqQuadPara U (vecToSkewField T v) p := fun v ↦ by
    have h := bilin_vec_quad_eq_ecwh T
      (fun X Z ↦ ∑ p : Plaquette4D N, wilsonPlaqBilinPara U p X Z)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinPara, plaqCommutatorBilin_sum_left_ecwh,
          plaqCommutatorBilin_sum_right_ecwh, frobInner_sum_left_ecwh,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_comm)
      (fun s X Z ↦ by
        simp only [wilsonPlaqBilinPara, plaqCommutatorBilin_sum_left_ecwh,
          plaqCommutatorBilin_sum_right_ecwh, frobInner_sum_left_ecwh,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_comm)
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinPara, plaqCommutatorBilin_smul_left_ecwh,
          plaqCommutatorBilin_smul_right_ecwh, frobInner_smul_left]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring)
      (fun c X Z ↦ by
        simp only [wilsonPlaqBilinPara, plaqCommutatorBilin_smul_left_ecwh,
          plaqCommutatorBilin_smul_right_ecwh, frobInner_smul_left]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring)
      v
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    unfold wilsonPlaqBilinPara wilsonPlaqQuadPara plaqCommutatorSumExact
    ring
  have hq_tot : ∀ v, dotProduct v ((wilsonHessMatTotal U T).mulVec v) =
      ∑ p : Plaquette4D N, (wilsonPlaqQuadCurl U (vecToSkewField T v) p +
        wilsonPlaqQuadCos U (vecToSkewField T v) p +
        wilsonPlaqQuadPara U (vecToSkewField T v) p) := fun v ↦ by
    unfold wilsonHessMatTotal
    simp only [Matrix.add_mulVec, dotProduct_add, hq_curl v, hq_cos v, hq_para v,
      Finset.sum_add_distrib]
  have hcos_le : ∀ v, dotProduct v ((wilsonHessMatCos U T).mulVec v) ≤ 0 := fun v ↦ by
    rw [hq_cos v]
    exact Finset.sum_nonpos fun p _ ↦ wilsonPlaqQuadCos_nonpos U (vecToSkewField T v) p
  exact ⟨hsym_curl, hsym_cos, hsym_para, hsym_tot, hq_curl, hq_cos, hq_para, hq_tot, hcos_le⟩

lemma shiftSite4D_ne_self_of_two_le {N : Fin 4 → ℕ} (hN2 : ∀ μ, 2 ≤ N μ)
    (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ ≠ x := by
  intro heq
  have hcoord : shiftSite4D x μ μ = x μ := congrFun heq μ
  simp only [shiftSite4D, Function.update_self] at hcoord
  have h10 : (1 : ZMod (N μ)) = 0 := by
    have := congrArg (fun z : ZMod (N μ) ↦ z - x μ) hcoord
    simpa using this
  have hne0 : NeZero (N μ) := ⟨by have := hN2 μ; omega⟩
  have hval : (1 : ZMod (N μ)).val = (0 : ZMod (N μ)).val := congrArg ZMod.val h10
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := hN2 μ; omega)] at hval
  exact one_ne_zero hval

/-- **`ECWH2b` (`wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero`):**
    On EVERY 4D torus with `∀ μ, 2 ≤ N μ`, all 4 links of every plaquette are pairwise distinct,
    forcing EVERY link-diagonal `m × m` block `H_para (e, a) (e, b) = 0`, hence
    `Matrix.trace (wilsonHessMatPara U T) = 0` and `Matrix.trace (D * wilsonHessMatPara U T) = 0`
    for every link-block-diagonal matrix `D`. -/
theorem wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ} (hN2 : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (∀ (e : Link4D N) (a b : Fin m), wilsonHessMatPara U T (e, a) (e, b) = 0) ∧
    Matrix.trace (wilsonHessMatPara U T) = 0 ∧
    (∀ D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ,
      (∀ e₁ e₂ a b, e₁ ≠ e₂ → D (e₁, a) (e₂, b) = 0) →
      Matrix.trace (D * wilsonHessMatPara U T) = 0) := by
  have hdiag : ∀ (e : Link4D N) (a b : Fin m), wilsonHessMatPara U T (e, a) (e, b) = 0 := by
    intro e a b
    unfold wilsonHessMatPara
    simp only [Matrix.of_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hμν : μ ≠ ν := ne_of_lt hlt
    have hne01 : (x, μ) ≠ (shiftSite4D x μ, ν) := fun h ↦ hμν (congrArg Prod.snd h)
    have hne02 : (x, μ) ≠ (shiftSite4D x ν, μ) := fun h ↦
      shiftSite4D_ne_self_of_two_le hN2 x ν (congrArg Prod.fst h).symm
    have hne03 : (x, μ) ≠ (x, ν) := fun h ↦ hμν (congrArg Prod.snd h)
    have hne12 : (shiftSite4D x μ, ν) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hμν.symm (congrArg Prod.snd h)
    have hne13 : (shiftSite4D x μ, ν) ≠ (x, ν) := fun h ↦
      shiftSite4D_ne_self_of_two_le hN2 x μ (congrArg Prod.fst h)
    have hne23 : (shiftSite4D x ν, μ) ≠ (x, ν) := fun h ↦ hμν (congrArg Prod.snd h)
    have hcb : ∀ c₁ c₂ : Fin m,
        plaqCommutatorBilin U (basisLinkSkewField T (e, c₁))
          (basisLinkSkewField T (e, c₂)) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ = 0 := fun c₁ c₂ ↦ by
      unfold plaqCommutatorBilin plaqBaseTransportedLinks basisLinkSkewField
      dsimp only
      by_cases h0 : (x, μ) = e
      · have h1 : (shiftSite4D x μ, ν) ≠ e := by rw [← h0]; exact hne01.symm
        have h2 : (shiftSite4D x ν, μ) ≠ e := by rw [← h0]; exact hne02.symm
        have h3 : (x, ν) ≠ e := by rw [← h0]; exact hne03.symm
        simp [h0, h1, h2, h3]
      · by_cases h1 : (shiftSite4D x μ, ν) = e
        · have h2 : (shiftSite4D x ν, μ) ≠ e := by rw [← h1]; exact hne12.symm
          have h3 : (x, ν) ≠ e := by rw [← h1]; exact hne13.symm
          simp [h0, h1, h2, h3]
        · by_cases h2 : (shiftSite4D x ν, μ) = e
          · have h3 : (x, ν) ≠ e := by rw [← h2]; exact hne23.symm
            simp [h0, h1, h2, h3]
          · simp [h0, h1, h2]
    unfold wilsonPlaqBilinPara
    rw [hcb a b, hcb b a, frobInner_zero_left, add_zero, mul_zero]
  have htr : Matrix.trace (wilsonHessMatPara U T) = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun ⟨e, a⟩ _ ↦ hdiag e a a
  have htrD : ∀ D : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ,
      (∀ e₁ e₂ a b, e₁ ≠ e₂ → D (e₁, a) (e₂, b) = 0) →
      Matrix.trace (D * wilsonHessMatPara U T) = 0 := fun D hD ↦ by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun ⟨e, a⟩ _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ⟨e', b⟩ _ ↦ ?_
    by_cases he : e = e'
    · subst he; rw [hdiag e b a, mul_zero]
    · rw [hD e e' a b he, zero_mul]
  exact ⟨hdiag, htr, htrD⟩

/-- Canonical `4D U(1)` generator `T_0 = i • I_1` (`frobNorm T_0 = 1`, `T_0ᴴ = -T_0`). -/
def u1OrthoBasis : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ ↦ Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)

lemma u1OrthoBasis_skew_and_unit :
    (∀ a : Fin 1, (u1OrthoBasis a)ᴴ = -u1OrthoBasis a) ∧
    (∀ a b : Fin 1, frobInner (u1OrthoBasis a) (u1OrthoBasis b) = if a = b then 1 else 0) := by
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a
    unfold u1OrthoBasis
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I,
      neg_smul]
  · fin_cases a; fin_cases b
    unfold u1OrthoBasis frobInner
    simp [Matrix.trace]

/-- **`ECWH2c` (`wilsonHessMat_abelian_collapse_and_u1_instantiation`):**
    Exact Abelian collapse: whenever all link matrices `U e` and basis matrices `T a` commute,
    `H_para(U) = 0` entrywise, `H_curl(U) = H_curl(1)` entrywise (zero orbital diamagnetism),
    and `H_total(U) = H_curl(1) + H_cos(U) ≤ H_curl(1)`. Explicitly instantiated on `4D U(1)`. -/
theorem wilsonHessMat_abelian_collapse_and_u1_instantiation
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hcommUT : ∀ e a, (U e).1 * T a = T a * (U e).1)
    (hcommTT : ∀ a b, T a * T b = T b * T a) :
    wilsonHessMatPara U T = 0 ∧
    wilsonHessMatCurl U T = wilsonHessMatCurl (fun _ ↦ 1) T ∧
    wilsonHessMatTotal U T = wilsonHessMatCurl (fun _ ↦ 1) T + wilsonHessMatCos U T ∧
    (∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatTotal U T).mulVec v) ≤
        dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T).mulVec v)) := by
  have hcommU_adj : ∀ e a, (U e).1ᴴ * T a = T a * (U e).1ᴴ := fun e a ↦ by
    have h1 : (U e).1ᴴ * ((U e).1 * T a) * (U e).1ᴴ = (U e).1ᴴ * (T a * (U e).1) * (U e).1ᴴ :=
      congrArg (fun M ↦ (U e).1ᴴ * M * (U e).1ᴴ) (hcommUT e a)
    have hL : (U e).1ᴴ * ((U e).1 * T a) * (U e).1ᴴ = T a * (U e).1ᴴ := by
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul_self (U e), Matrix.one_mul]
    have hR : (U e).1ᴴ * (T a * (U e).1) * (U e).1ᴴ = (U e).1ᴴ * T a := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_mul_conjTranspose_self (U e), Matrix.mul_one]
    rw [hL, hR] at h1
    exact h1.symm
  have hconj_eq : ∀ (W : Matrix.unitaryGroup (Fin d) ℂ) (a : Fin m),
      (W.1 * T a = T a * W.1) → W.1 * T a * W.1ᴴ = T a := fun W a hW ↦ by
    rw [hW, Matrix.mul_assoc, unitary_mul_conjTranspose_self W, Matrix.mul_one]
  have hY_eq : ∀ (i : Link4D N × Fin m) (p : Plaquette4D N) (k : Fin 4),
      plaqBaseTransportedLinks U (basisLinkSkewField T i) p k =
        plaqBaseTransportedLinks (fun _ ↦ 1) (basisLinkSkewField T i) p k := by
    intro ⟨e₀, a⟩ ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k
    have hW1 : (U (x, μ)).1 * T a * (U (x, μ)).1ᴴ = T a := hconj_eq _ a (hcommUT (x, μ) a)
    have hW2_comm : (U (x, μ) * U (shiftSite4D x μ, ν)).1 * T a =
        T a * (U (x, μ) * U (shiftSite4D x μ, ν)).1 := by
      change (U (x, μ)).1 * (U (shiftSite4D x μ, ν)).1 * T a =
        T a * ((U (x, μ)).1 * (U (shiftSite4D x μ, ν)).1)
      rw [Matrix.mul_assoc, hcommUT (shiftSite4D x μ, ν) a, ← Matrix.mul_assoc,
        hcommUT (x, μ) a, Matrix.mul_assoc]
    have hW2 : (U (x, μ) * U (shiftSite4D x μ, ν)).1 * T a *
        (U (x, μ) * U (shiftSite4D x μ, ν)).1ᴴ = T a := hconj_eq _ a hW2_comm
    have hW4_comm : (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 * T a =
        T a * (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 := by
      change (U (x, μ) * U (shiftSite4D x μ, ν)).1 * (U (shiftSite4D x ν, μ)).1ᴴ * T a =
        T a * ((U (x, μ) * U (shiftSite4D x μ, ν)).1 * (U (shiftSite4D x ν, μ)).1ᴴ)
      rw [Matrix.mul_assoc, hcommU_adj (shiftSite4D x ν, μ) a, ← Matrix.mul_assoc, hW2_comm,
        Matrix.mul_assoc]
    have hW4 : (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1 * T a *
        (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹).1ᴴ = T a :=
      hconj_eq _ a hW4_comm
    fin_cases k <;> unfold plaqBaseTransportedLinks basisLinkSkewField <;> dsimp only
    · split_ifs
      · rw [hW1]; simp
      · simp
    · split_ifs
      · rw [hW2]; simp
      · simp
    · split_ifs
      · rw [hW2]; simp
      · simp
    · split_ifs
      · rw [hW4]; simp
      · simp
  have hY_comm : ∀ (i j : Link4D N × Fin m) (p : Plaquette4D N) (k l : Fin 4),
      plaqBaseTransportedLinks U (basisLinkSkewField T i) p k *
        plaqBaseTransportedLinks U (basisLinkSkewField T j) p l =
      plaqBaseTransportedLinks U (basisLinkSkewField T j) p l *
        plaqBaseTransportedLinks U (basisLinkSkewField T i) p k := fun i j p k l ↦ by
    rw [hY_eq i p k, hY_eq j p l]
    rcases i with ⟨e₁, a⟩; rcases j with ⟨e₂, b⟩; rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    fin_cases k <;> fin_cases l <;>
      simp only [plaqBaseTransportedLinks, basisLinkSkewField, OneMemClass.coe_one,
        Matrix.conjTranspose_one, Matrix.one_mul, mul_one, inv_one] <;>
      split_ifs <;> simp [hcommTT a b]
  have hpara0 : wilsonHessMatPara U T = 0 := by
    ext i j
    simp only [wilsonHessMatPara, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hcb : ∀ i' j' : Link4D N × Fin m,
        plaqCommutatorBilin U (basisLinkSkewField T i') (basisLinkSkewField T j') p = 0 := by
      intro i' j'
      unfold plaqCommutatorBilin
      dsimp only
      simp only [hY_comm i' j' p, sub_self, add_zero]
    unfold wilsonPlaqBilinPara
    rw [hcb i j, hcb j i, frobInner_zero_left, add_zero, mul_zero]
  have hcurl_eq : wilsonHessMatCurl U T = wilsonHessMatCurl (fun _ ↦ 1) T := by
    ext i j
    simp only [wilsonHessMatCurl, Matrix.of_apply, wilsonPlaqBilinCurl]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hC : ∀ idx : Link4D N × Fin m,
        plaqCovCurlExact U (basisLinkSkewField T idx) p =
          plaqCovCurlExact (fun _ ↦ 1) (basisLinkSkewField T idx) p := fun idx ↦ by
      unfold plaqCovCurlExact
      simp only [hY_eq idx p]
    rw [hC i, hC j]
  have htot_eq :
      wilsonHessMatTotal U T = wilsonHessMatCurl (fun _ ↦ 1) T + wilsonHessMatCos U T := by
    unfold wilsonHessMatTotal
    rw [hcurl_eq, hpara0, add_zero]
  have hle : ∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((wilsonHessMatTotal U T).mulVec v) ≤
        dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T).mulVec v) := fun v ↦ by
    rw [htot_eq, Matrix.add_mulVec, dotProduct_add]
    have hcos := (wilsonHessMat_symm_and_threeTerm_split U T).2.2.2.2.2.2.2.2 v
    linarith
  exact ⟨hpara0, hcurl_eq, htot_eq, hle⟩

/-- Explicit `4D U(1)` instantiation of exact Abelian collapse (`H_para = 0`, `ΔH_orb = 0`). -/
theorem wilsonHessMat_u1_exact_collapse {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin 1) ℂ) :
    wilsonHessMatPara U u1OrthoBasis = 0 ∧
    wilsonHessMatCurl U u1OrthoBasis = wilsonHessMatCurl (fun _ ↦ 1) u1OrthoBasis ∧
    wilsonHessMatTotal U u1OrthoBasis =
      wilsonHessMatCurl (fun _ ↦ 1) u1OrthoBasis + wilsonHessMatCos U u1OrthoBasis ∧
    (∀ v : Link4D N × Fin 1 → ℝ,
      dotProduct v ((wilsonHessMatTotal U u1OrthoBasis).mulVec v) ≤
        dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) u1OrthoBasis).mulVec v)) := by
  refine wilsonHessMat_abelian_collapse_and_u1_instantiation U u1OrthoBasis ?_ ?_
  · intro e a
    ext i j
    fin_cases i; fin_cases j; fin_cases a
    simp [u1OrthoBasis, Matrix.mul_apply, mul_comm]
  · intro a b
    fin_cases a; fin_cases b; rfl


/-! ### Section 3 (`ECWH3`): Explicit `SU(2)` & `#P1 SU(3)` Paramagnetic Casimir `C_A = N` Floor -/

/-- Raw skew-Hermitian Pauli generators `i σ_1, i σ_2, i σ_3` (squared Frobenius norm `2`). -/
def su2RawBasis : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, Complex.I; Complex.I, 0]
  | ⟨1, _⟩ => !![0, 1; -1, 0]
  | ⟨2, _⟩ => !![Complex.I, 0; 0, -Complex.I]

/-- Explicit Frobenius-orthonormal skew-Hermitian basis `T_a = (1/√2) i σ_a` of `su(2)`. -/
def su2OrthoBasis (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • su2RawBasis a

/-- Raw skew-Hermitian Gell-Mann generators `i λ_1 .. i λ_7` (norm² `2`) and `i √3 λ_8`. -/
def su3RawBasis : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | ⟨2, _⟩ => !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0]
  | ⟨3, _⟩ => !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | ⟨4, _⟩ => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | ⟨5, _⟩ => !![0, 0, 0; 0, 0, Complex.I; 0, Complex.I, 0]
  | ⟨6, _⟩ => !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  | ⟨7, _⟩ => !![Complex.I, 0, 0; 0, Complex.I, 0; 0, 0, -(2 : ℂ) * Complex.I]

/-- Explicit Frobenius-orthonormal skew-Hermitian basis `T_a = (1/√2) i λ_a` of `#P1 su(3)`. -/
def su3OrthoBasis (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  if a.1 = 7 then ((Real.sqrt 6)⁻¹ : ℝ) • su3RawBasis a
  else ((Real.sqrt 2)⁻¹ : ℝ) • su3RawBasis a

lemma su2OrthoBasis_skew_and_orthonormal :
    (∀ a : Fin 3, (su2OrthoBasis a)ᴴ = -su2OrthoBasis a) ∧
    (∀ a b : Fin 3, frobInner (su2OrthoBasis a) (su2OrthoBasis b) = if a = b then 1 else 0) := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · unfold su2OrthoBasis
    rw [conjTranspose_real_smul, ← smul_neg]
    congr 1
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [su2RawBasis, Matrix.conjTranspose_apply]
  · unfold su2OrthoBasis
    rw [frobInner_smul_left, frobInner_smul_right, ← mul_assoc, hsq2]
    fin_cases a <;> fin_cases b <;>
      simp [frobInner, su2RawBasis, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply] <;>
      norm_num

lemma su3OrthoBasis_skew_and_orthonormal :
    (∀ a : Fin 8, (su3OrthoBasis a)ᴴ = -su3OrthoBasis a) ∧
    (∀ a b : Fin 8, frobInner (su3OrthoBasis a) (su3OrthoBasis b) = if a = b then 1 else 0) := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · have hraw : (su3RawBasis a)ᴴ = -su3RawBasis a := by
      fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [su3RawBasis, Matrix.conjTranspose_apply]
    unfold su3OrthoBasis
    split_ifs <;> rw [conjTranspose_real_smul, hraw, smul_neg]
  · have hraw_inner : ∀ x y : Fin 8,
        frobInner (su3RawBasis x) (su3RawBasis y) =
          if x = y then (if x.1 = 7 then 6 else 2) else 0 := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [frobInner, su3RawBasis, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
          Matrix.conjTranspose_apply] <;>
        norm_num
    unfold su3OrthoBasis
    by_cases ha : a.1 = 7 <;> by_cases hb : b.1 = 7
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      subst hab
      simp only [ha, ↓reduceIte, frobInner_smul_left, frobInner_smul_right, hraw_inner]
      rw [← mul_assoc, hsq6]
      norm_num
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      simp only [ha, hb, hne, ↓reduceIte, frobInner_smul_left, frobInner_smul_right, hraw_inner,
        mul_zero]
    · have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
      simp only [ha, hb, hne, ↓reduceIte, frobInner_smul_left, frobInner_smul_right, hraw_inner,
        mul_zero]
    · simp only [ha, hb, ↓reduceIte, frobInner_smul_left, frobInner_smul_right, hraw_inner]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, ← mul_assoc, hsq2]; norm_num
      · simp [hab]

private lemma frobInner_su2_T2_eq_ecwh (M : Matrix (Fin 2) (Fin 2) ℂ) :
    frobInner M (su2OrthoBasis 2) =
      (Real.sqrt 2)⁻¹ * ((M 0 0).im - (M 1 1).im) := by
  unfold su2OrthoBasis
  rw [frobInner_smul_right]
  congr 1
  unfold frobInner
  simp [su2RawBasis, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  ring

private lemma frobInner_su3_T2_eq_ecwh (M : Matrix (Fin 3) (Fin 3) ℂ) :
    frobInner M (su3OrthoBasis 2) =
      (Real.sqrt 2)⁻¹ * ((M 0 0).im - (M 1 1).im) := by
  have h2 : su3OrthoBasis 2 = ((Real.sqrt 2)⁻¹ : ℝ) • su3RawBasis 2 := by
    unfold su3OrthoBasis; simp
  rw [h2, frobInner_smul_right]
  congr 1
  unfold frobInner
  simp [su3RawBasis, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  ring

private lemma su2_comm_T2_entry_ecwh (a b : Fin 3) :
    frobInner (su2OrthoBasis a * su2OrthoBasis b - su2OrthoBasis b * su2OrthoBasis a)
        (su2OrthoBasis 2) =
      if a = 0 ∧ b = 1 then -Real.sqrt 2
      else if a = 1 ∧ b = 0 then Real.sqrt 2
      else 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2sq : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hs := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpos]
    linarith
  have hcomm_smul :
      su2OrthoBasis a * su2OrthoBasis b - su2OrthoBasis b * su2OrthoBasis a =
        ((1 / 2 : ℝ)) • (su2RawBasis a * su2RawBasis b - su2RawBasis b * su2RawBasis a) := by
    unfold su2OrthoBasis
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_smul, hsq2, ← smul_sub]
  rw [hcomm_smul, frobInner_smul_left, frobInner_su2_T2_eq_ecwh]
  fin_cases a <;> fin_cases b <;>
    simp [su2RawBasis] <;>
    linarith [h2sq]

private lemma su3_comm_T2_entry_ecwh (a b : Fin 8) :
    frobInner (su3OrthoBasis a * su3OrthoBasis b - su3OrthoBasis b * su3OrthoBasis a)
        (su3OrthoBasis 2) =
      if a = 0 ∧ b = 1 then -Real.sqrt 2
      else if a = 1 ∧ b = 0 then Real.sqrt 2
      else if a = 3 ∧ b = 4 then -(Real.sqrt 2)⁻¹
      else if a = 4 ∧ b = 3 then (Real.sqrt 2)⁻¹
      else if a = 5 ∧ b = 6 then (Real.sqrt 2)⁻¹
      else if a = 6 ∧ b = 5 then -(Real.sqrt 2)⁻¹
      else 0 := by
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2sq : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hs := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpos]
    linarith
  have hraw : ∀ x y : Fin 8,
      ((su3RawBasis x * su3RawBasis y - su3RawBasis y * su3RawBasis x) 0 0).im -
        ((su3RawBasis x * su3RawBasis y - su3RawBasis y * su3RawBasis x) 1 1).im =
      if x = 0 ∧ y = 1 then -4
      else if x = 1 ∧ y = 0 then 4
      else if x = 3 ∧ y = 4 then -2
      else if x = 4 ∧ y = 3 then 2
      else if x = 5 ∧ y = 6 then 2
      else if x = 6 ∧ y = 5 then -2
      else 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [su3RawBasis] <;>
      norm_num
  have hscale : ∀ x : Fin 8,
      su3OrthoBasis x = (if x.1 = 7 then (Real.sqrt 6)⁻¹ else (Real.sqrt 2)⁻¹) • su3RawBasis x := by
    intro x; unfold su3OrthoBasis; split_ifs <;> rfl
  rw [hscale a, hscale b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm (if b.1 = 7 then _ else _), ← smul_sub,
    frobInner_smul_left, frobInner_su3_T2_eq_ecwh, hraw a b]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero,
      one_ne_zero, and_self, and_false, false_and, ↓reduceIte] <;>
    (try norm_num) <;>
    (try rw [hsq2]) <;>
    (try linarith [h2sq])

/-- **`ECWH3a` (`su2_su3_paramagnetic_casimir_exact_vs_u1`):**
    Exact adjoint-Casimir commutator sum identity distinguishing non-Abelian `SU(2)` (`2 C_A = 4`)
    and `#P1 SU(3)` (`2 C_A = 6`, exact `3 / 2` Casimir ratio!) from Abelian `U(1)` (`0`). -/
theorem su2_su3_paramagnetic_casimir_exact_vs_u1 :
    (∑ a : Fin 3, ∑ b : Fin 3,
      (frobInner (su2OrthoBasis a * su2OrthoBasis b - su2OrthoBasis b * su2OrthoBasis a)
        (su2OrthoBasis 2)) ^ 2) = 4 ∧
    (∑ a : Fin 8, ∑ b : Fin 8,
      (frobInner (su3OrthoBasis a * su3OrthoBasis b - su3OrthoBasis b * su3OrthoBasis a)
        (su3OrthoBasis 2)) ^ 2) = 6 ∧
    (∑ a : Fin 1, ∑ b : Fin 1,
      (frobInner (u1OrthoBasis a * u1OrthoBasis b - u1OrthoBasis b * u1OrthoBasis a)
        (u1OrthoBasis 0)) ^ 2) = 0 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, hsq2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [su2_comm_T2_entry_ecwh]
    simp only [Fin.sum_univ_three]
    norm_num [hsq2]
  · simp_rw [su3_comm_T2_entry_ecwh]
    simp only [Fin.sum_univ_eight]
    norm_num [hsq2, hinv2]
  · simp [u1OrthoBasis, frobInner_zero_left]

/-- Explicit `SU(2)` diagonal Cartan rotation `diag(e^{i θ}, e^{-i θ}) ∈ U(2)`. -/
def su2CartanRot (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I, 0;
      0, (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, map_add, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I, map_zero, mul_zero, zero_mul, add_zero,
        zero_add] <;>
      (try linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq)⟩

/-- Explicit `#P1 SU(3)` diagonal Cartan rotation `diag(e^{i θ}, e^{-i θ}, 1) ∈ U(3)`. -/
def su3CartanRot (θ : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨!![(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I, 0, 0;
      0, (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I, 0;
      0, 0, 1], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, Fin.reduceEq, Matrix.conjTranspose_apply,
        Matrix.cons_val, Fin.reduceFinMk,
        Matrix.mul_apply, Fin.sum_univ_three, Complex.star_def, map_add, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I, map_zero, map_one, mul_zero, zero_mul,
        add_zero, zero_add, mul_one] <;>
      (try linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq)⟩

lemma unitarySinPart_su2CartanRot (θ : ℝ) :
    unitarySinPart (su2CartanRot θ).1 = (Real.sqrt 2 * Real.sin θ) • su2OrthoBasis 2 := by
  have hsqrt : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  unfold su2OrthoBasis
  rw [smul_smul, mul_assoc, mul_comm (Real.sin θ), ← mul_assoc, hsqrt, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, unitarySinPart, su2CartanRot, su2RawBasis,
      Complex.real_smul] <;>
    ring

lemma unitarySinPart_su3CartanRot (θ : ℝ) :
    unitarySinPart (su3CartanRot θ).1 = (Real.sqrt 2 * Real.sin θ) • su3OrthoBasis 2 := by
  have hsqrt : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have h2 : su3OrthoBasis 2 = ((Real.sqrt 2)⁻¹ : ℝ) • su3RawBasis 2 := by
    unfold su3OrthoBasis; simp
  rw [h2, smul_smul, mul_assoc, mul_comm (Real.sin θ), ← mul_assoc, hsqrt, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, unitarySinPart, su3CartanRot, su3RawBasis,
      Complex.real_smul] <;>
    ring

/-- Single-link-twist 4D torus background placing `P₀⁻¹` on link `(0, 1)` and `1` elsewhere. -/
def singleLinkTwistConfig {N : Fin 4 → ℕ} {d : ℕ}
    (P₀ : Matrix.unitaryGroup (Fin d) ℂ) : Link4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun e ↦ if e = ((0 : Site4D N), (1 : Fin 4)) then P₀⁻¹ else 1

private lemma singleLinkTwist_para_entry_ecwh {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (hN2 : ∀ μ, 2 ≤ N μ) (P₀ : Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (a b : Fin m) :
    wilsonHessMatPara (singleLinkTwistConfig P₀) T
        (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b) =
      (1 / 2 : ℝ) * frobInner (T a * T b - T b * T a) (unitarySinPart P₀.1) := by
  let e₁ : Link4D N := (0, 0)
  let e₂ : Link4D N := (shiftSite4D 0 0, 1)
  let p₀ : Plaquette4D N := ⟨0, ⟨⟨0, 1⟩, by decide⟩⟩
  unfold wilsonHessMatPara
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single p₀]
  · have hne01 : ((0 : Site4D N), (0 : Fin 4)) ≠ (0, 1) :=
      fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
    have hne11 : (shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)) ≠ (0, 1) := fun h ↦
      shiftSite4D_ne_self_of_two_le hN2 0 0 (congrArg Prod.fst h)
    have hne21 : (shiftSite4D (0 : Site4D N) 1, (0 : Fin 4)) ≠ (0, 1) :=
      fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
    have hP0 : plaquetteHolonomy4D (singleLinkTwistConfig P₀) p₀ = P₀ := by
      simp [plaquetteHolonomy4D, p₀, singleLinkTwistConfig, hne01, hne11, hne21]
    have hne_e1_e2 : e₁ ≠ e₂ := fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
    have hne_e1_2 : (shiftSite4D (0 : Site4D N) 1, (0 : Fin 4)) ≠ e₁ := fun h ↦
      shiftSite4D_ne_self_of_two_le hN2 0 1 (congrArg Prod.fst h)
    have hne_e1_3 : ((0 : Site4D N), (1 : Fin 4)) ≠ e₁ :=
      fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h).symm
    have hne_e2_2 : (shiftSite4D (0 : Site4D N) 1, (0 : Fin 4)) ≠ e₂ :=
      fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)
    have hne_e2_3 : ((0 : Site4D N), (1 : Fin 4)) ≠ e₂ := hne11.symm
    have hcb1 : plaqCommutatorBilin (singleLinkTwistConfig P₀)
        (basisLinkSkewField T (e₁, a)) (basisLinkSkewField T (e₂, b)) p₀ =
        T a * T b - T b * T a := by
      unfold plaqCommutatorBilin plaqBaseTransportedLinks basisLinkSkewField
      simp [p₀, singleLinkTwistConfig, hne01, hne11, hne21, hne_e1_e2, hne_e1_e2.symm,
        hne_e1_2, hne_e1_3, hne_e2_2, hne_e2_3, e₁, e₂]
    have hcb2 : plaqCommutatorBilin (singleLinkTwistConfig P₀)
        (basisLinkSkewField T (e₂, b)) (basisLinkSkewField T (e₁, a)) p₀ = 0 := by
      unfold plaqCommutatorBilin plaqBaseTransportedLinks basisLinkSkewField
      simp [p₀, singleLinkTwistConfig, hne01, hne11, hne21, hne_e1_e2, hne_e1_e2.symm,
        hne_e1_2, hne_e1_3, hne_e2_2, hne_e2_3, e₁, e₂]
    unfold wilsonPlaqBilinPara
    rw [hP0, hcb1, hcb2, frobInner_zero_left, add_zero]
  · intro p _ hpne
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    -- Either `e₁` is absent from `p` or `e₂` is absent from `p`.
    have hmiss : ((x, μ) ≠ e₁ ∧ (shiftSite4D x μ, ν) ≠ e₁ ∧
          (shiftSite4D x ν, μ) ≠ e₁ ∧ (x, ν) ≠ e₁) ∨
        ((x, μ) ≠ e₂ ∧ (shiftSite4D x μ, ν) ≠ e₂ ∧
          (shiftSite4D x ν, μ) ≠ e₂ ∧ (x, ν) ≠ e₂) := by
      by_cases hμ0 : μ = 0
      · subst hμ0
        by_cases hν1 : ν = 1
        · subst hν1
          have hxne : x ≠ 0 := fun hx ↦ hpne (by subst hx; rfl)
          by_cases hx_s : shiftSite4D x 1 = 0
          · right
            refine ⟨fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h),
              fun h ↦ ?_,
              fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h),
              fun h ↦ ?_⟩
            · have h1 : shiftSite4D x 0 = shiftSite4D 0 0 := congrArg Prod.fst h
              have hc := congrFun h1 1
              have hxc := congrFun hx_s 1
              simp only [shiftSite4D, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
                Function.update_self, Pi.zero_apply] at hc hxc
              have h10 : (1 : ZMod (N 1)) = 0 := by simpa [hc] using hxc
              have hne0 : NeZero (N 1) := ⟨by have := hN2 1; omega⟩
              have hv := congrArg ZMod.val h10
              rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
                Nat.mod_eq_of_lt (by have := hN2 1; omega)] at hv
              exact one_ne_zero hv
            · have h1 : x = shiftSite4D 0 0 := congrArg Prod.fst h
              have hxc := congrFun hx_s 0
              simp only [h1, shiftSite4D, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
                Function.update_self, Pi.zero_apply, zero_add] at hxc
              have hne0 : NeZero (N 0) := ⟨by have := hN2 0; omega⟩
              have hv := congrArg ZMod.val hxc
              rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
                Nat.mod_eq_of_lt (by have := hN2 0; omega)] at hv
              exact one_ne_zero hv
          · left
            refine ⟨fun h ↦ hxne (congrArg Prod.fst h),
              fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h).symm,
              fun h ↦ hx_s (congrArg Prod.fst h),
              fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h).symm⟩
        · right
          refine ⟨fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h),
            fun h ↦ hν1 (congrArg Prod.snd h),
            fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h),
            fun h ↦ hν1 (congrArg Prod.snd h)⟩
      · left
        have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
        refine ⟨fun h ↦ hμ0 (congrArg Prod.snd h),
          fun h ↦ hν0 (congrArg Prod.snd h),
          fun h ↦ hμ0 (congrArg Prod.snd h),
          fun h ↦ hν0 (congrArg Prod.snd h)⟩
    have hcb0 : ∀ (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ),
        ((∀ k : Fin 4, plaqBaseTransportedLinks (singleLinkTwistConfig P₀) X
            ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k = 0) ∨
          (∀ k : Fin 4, plaqBaseTransportedLinks (singleLinkTwistConfig P₀) Z
            ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k = 0)) →
        plaqCommutatorBilin (singleLinkTwistConfig P₀) X Z ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ = 0 := by
      intro X Z hXZ
      unfold plaqCommutatorBilin
      rcases hXZ with hX0 | hZ0
      · simp [hX0]
      · simp [hZ0]
    rcases hmiss with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · have hX0 : ∀ k : Fin 4, plaqBaseTransportedLinks (singleLinkTwistConfig P₀)
          (basisLinkSkewField T (e₁, a)) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k = 0 := fun k ↦ by
        fin_cases k <;> simp [plaqBaseTransportedLinks, basisLinkSkewField, h0, h1, h2, h3]
      unfold wilsonPlaqBilinPara
      rw [hcb0 _ _ (Or.inl hX0), hcb0 _ _ (Or.inr hX0), frobInner_zero_left, add_zero, mul_zero]
    · have hZ0 : ∀ k : Fin 4, plaqBaseTransportedLinks (singleLinkTwistConfig P₀)
          (basisLinkSkewField T (e₂, b)) ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ k = 0 := fun k ↦ by
        fin_cases k <;> simp [plaqBaseTransportedLinks, basisLinkSkewField, h0, h1, h2, h3]
      unfold wilsonPlaqBilinPara
      rw [hcb0 _ _ (Or.inr hZ0), hcb0 _ _ (Or.inl hZ0), frobInner_zero_left, add_zero, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p₀) hp

/-- **`ECWH3b` (`su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1`):**
    On EVERY 4D torus with `∀ μ, 2 ≤ N μ` and EVERY twist angle `θ : ℝ`:
    1. Exact entry `-Real.sin θ` on `4D SU(2)` and `#P1 4D SU(3)` at `((e₁, 0), (e₂, 1))`;
    2. Exact adjoint-Casimir block Frobenius norms `2 * (Real.sin θ) ^ 2` (`4D SU(2)`) vs.
       `3 * (Real.sin θ) ^ 2` (`#P1 4D SU(3)`) vs. `0` identically on `4D U(1)`! -/
theorem su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ, 2 ≤ N μ) (θ : ℝ)
    (U_u1 : Link4D N → Matrix.unitaryGroup (Fin 1) ℂ) :
    let e₁ : Link4D N := (0, 0)
    let e₂ : Link4D N := (shiftSite4D 0 0, 1)
    wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis (e₁, 0) (e₂, 1) =
      -Real.sin θ ∧
    wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis (e₁, 0) (e₂, 1) =
      -Real.sin θ ∧
    (∑ a : Fin 3, ∑ b : Fin 3,
      (wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis
        (e₁, a) (e₂, b)) ^ 2) = 2 * (Real.sin θ) ^ 2 ∧
    (∑ a : Fin 8, ∑ b : Fin 8,
      (wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis
        (e₁, a) (e₂, b)) ^ 2) = 3 * (Real.sin θ) ^ 2 ∧
    (∑ a : Fin 1, ∑ b : Fin 1,
      (wilsonHessMatPara U_u1 u1OrthoBasis (e₁, a) (e₂, b)) ^ 2) = 0 := by
  dsimp only
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsu2_ent : ∀ a b : Fin 3,
      wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis
          (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b) =
        ((1 / 2 : ℝ) * (Real.sqrt 2 * Real.sin θ)) *
          frobInner (su2OrthoBasis a * su2OrthoBasis b - su2OrthoBasis b * su2OrthoBasis a)
            (su2OrthoBasis 2) := fun a b ↦ by
    rw [singleLinkTwist_para_entry_ecwh hN2, unitarySinPart_su2CartanRot, frobInner_smul_right]
    ring
  have hsu3_ent : ∀ a b : Fin 8,
      wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis
          (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b) =
        ((1 / 2 : ℝ) * (Real.sqrt 2 * Real.sin θ)) *
          frobInner (su3OrthoBasis a * su3OrthoBasis b - su3OrthoBasis b * su3OrthoBasis a)
            (su3OrthoBasis 2) := fun a b ↦ by
    rw [singleLinkTwist_para_entry_ecwh hN2, unitarySinPart_su3CartanRot, frobInner_smul_right]
    ring
  have h01_su2 : wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis
      (((0 : Site4D N), (0 : Fin 4)), 0) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), 1) =
      -Real.sin θ := by
    rw [hsu2_ent 0 1, su2_comm_T2_entry_ecwh]
    simp only [and_self, ↓reduceIte]
    have hcalc : (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sin θ) * -Real.sqrt 2 =
        -(1 / 2 : ℝ) * Real.sqrt 2 ^ 2 * Real.sin θ := by ring
    rw [hcalc, hsq2]
    ring
  have h01_su3 : wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis
      (((0 : Site4D N), (0 : Fin 4)), 0) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), 1) =
      -Real.sin θ := by
    rw [hsu3_ent 0 1, su3_comm_T2_entry_ecwh]
    simp only [and_self, ↓reduceIte]
    have hcalc : (1 / 2 : ℝ) * (Real.sqrt 2 * Real.sin θ) * -Real.sqrt 2 =
        -(1 / 2 : ℝ) * Real.sqrt 2 ^ 2 * Real.sin θ := by ring
    rw [hcalc, hsq2]
    ring
  have hcas := su2_su3_paramagnetic_casimir_exact_vs_u1
  have hnorm_su2 : (∑ a : Fin 3, ∑ b : Fin 3,
      (wilsonHessMatPara (singleLinkTwistConfig (su2CartanRot θ)) su2OrthoBasis
        (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b)) ^ 2) =
      2 * (Real.sin θ) ^ 2 := by
    simp_rw [hsu2_ent, mul_pow, ← Finset.mul_sum]
    rw [hcas.1, hsq2]
    ring
  have hnorm_su3 : (∑ a : Fin 8, ∑ b : Fin 8,
      (wilsonHessMatPara (singleLinkTwistConfig (su3CartanRot θ)) su3OrthoBasis
        (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b)) ^ 2) =
      3 * (Real.sin θ) ^ 2 := by
    simp_rw [hsu3_ent, mul_pow, ← Finset.mul_sum]
    rw [hcas.2.1, hsq2]
    ring
  have hnorm_u1 : (∑ a : Fin 1, ∑ b : Fin 1,
      (wilsonHessMatPara U_u1 u1OrthoBasis
        (((0 : Site4D N), (0 : Fin 4)), a) ((shiftSite4D (0 : Site4D N) 0, (1 : Fin 4)), b)) ^ 2) =
      0 := by
    rw [(wilsonHessMat_u1_exact_collapse U_u1).1]
    simp
  exact ⟨h01_su2, h01_su3, hnorm_su2, hnorm_su3, hnorm_u1⟩


/-! ### Section 4 (`ECWH4`): Cosine Trace Negativity, 3-Channel `log det` & `linkHaar4D` Split -/

private lemma quadForm_orth_mulVec_ecwh {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (lam : I → ℝ) (u : I → ℝ) :
    dotProduct (U.mulVec u) ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)) =
      ∑ i : I, lam i * (u i) ^ 2 := by
  have hrhs : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u) =
      U.mulVec ((Matrix.diagonal lam).mulVec u) := by
    calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec u)
        = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec u := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal lam).mulVec u) := by
            rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma spectral_inv_and_invSqrt_ecwh {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsSymm) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v : I → ℝ, c * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H.mulVec v)) :
    ∃ (U : Matrix I I ℝ) (lam : I → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (∀ i, c ≤ lam i) ∧ (∀ i, 0 < lam i) ∧
      H = U * Matrix.diagonal lam * Uᵀ ∧
      H⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ ∧
      H.det = ∏ i : I, lam i ∧ 0 < H.det := by
  have hH_herm : H.IsHermitian := hH
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data H hH_herm
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hH_herm.eigenvalues
  have hH_diag : H = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hUdet2 : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hlam_ge : ∀ i : I, c ≤ lam i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUtU, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq : dotProduct (U.mulVec ei) (H.mulVec (U.mulVec ei)) = lam i := by
      rw [hH_diag, quadForm_orth_mulVec_ecwh hUtU lam ei, Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h1 := hco (U.mulVec ei)
    rw [hnorm, mul_one, hq] at h1
    exact h1
  have hlam_pos : ∀ i : I, 0 < lam i := fun i ↦ lt_of_lt_of_le hc (hlam_ge i)
  have hinv_right : H * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ) = 1 := by
    rw [hH_diag]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ lam i * (lam i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
            have h1 : (fun i : I ↦ lam i * (lam i)⁻¹) = fun _ ↦ (1 : ℝ) := by
              funext i; exact mul_inv_cancel₀ (ne_of_gt (hlam_pos i))
            rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hH_inv : H⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ :=
    Matrix.inv_eq_right_inv hinv_right
  have hdet_eq : H.det = ∏ i : I, lam i := by
    rw [hH_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc U.det * (∏ i : I, lam i) * U.det
        = (U.det * U.det) * (∏ i : I, lam i) := by ring
      _ = ∏ i : I, lam i := by rw [hUdet2, one_mul]
  have hdet_pos : 0 < H.det := hdet_eq ▸ Finset.prod_pos fun i _ ↦ hlam_pos i
  exact ⟨U, lam, hUtU, hUUt, hlam_ge, hlam_pos, hH_diag, hH_inv, hdet_eq, hdet_pos⟩

/-- **`ECWH4a` (`posDef_trace_mul_negSemidef_le_zero`):**
    For EVERY finite index type `I`, every real symmetric coercive matrix `H₀` (`0 < c₀`),
    and every real matrix `A` with non-positive quadratic form `∀ v, vᵀ A v ≤ 0`,
    `Matrix.trace (H₀⁻¹ * A) ≤ 0`. -/
theorem posDef_trace_mul_negSemidef_le_zero {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ A : Matrix I I ℝ) (hH₀ : H₀.IsSymm) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hA_le : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ 0) :
    Matrix.trace (H₀⁻¹ * A) ≤ 0 := by
  obtain ⟨U, lam, _, _, _, hlam_pos, _, hH₀_inv, _, _⟩ :=
    spectral_inv_and_invSqrt_ecwh H₀ hH₀ hc₀ hco₀
  rw [hH₀_inv]
  have hcyc : Matrix.trace (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ * A) =
      Matrix.trace (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * A * U)) := by
    calc Matrix.trace (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ * A)
        = Matrix.trace (U * (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * A))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * A)) * U) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal (fun i ↦ (lam i)⁻¹) * (Uᵀ * A * U)) := by
            simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  set B : Matrix I I ℝ := Uᵀ * A * U
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    have hdiag_eq : B i i =
        dotProduct (U.mulVec (Pi.single i 1)) (A.mulVec (U.mulVec (Pi.single i 1))) := by
      have hcol : ∀ j : I, U.mulVec (Pi.single i 1) j = U j i := fun j ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hAcol : ∀ j : I, A.mulVec (U.mulVec (Pi.single i 1)) j = ∑ k : I, A j k * U k i :=
        fun j ↦ by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]
      rw [show B = Uᵀ * A * U from rfl]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, hcol, hAcol,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiag_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hlam_pos i).le)
      (hA_le (U.mulVec (Pi.single i 1)))
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma posDef_logDet_le_trace_sub_ecwh {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ H₁ : Matrix I I ℝ) (hH₀ : H₀.IsSymm) (hH₁ : H₁.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hco₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₀.mulVec v))
    (hco₁ : ∀ v : I → ℝ, c₁ * (∑ i : I, (v i) ^ 2) ≤ dotProduct v (H₁.mulVec v)) :
    0 < H₀.det ∧ 0 < H₁.det ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (H₁ - H₀)) := by
  obtain ⟨U, lam, hUtU, hUUt, _, hlam_pos, hH₀_diag, hH₀_inv, hdet₀_eq, hdet₀_pos⟩ :=
    spectral_inv_and_invSqrt_ecwh H₀ hH₀ hc₀ hco₀
  obtain ⟨_, _, _, _, _, _, _, _, _, hdet₁_pos⟩ :=
    spectral_inv_and_invSqrt_ecwh H₁ hH₁ hc₁ hco₁
  set S : Matrix I I ℝ := U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ with hS_def
  have hS_symm : Sᵀ = S := by
    rw [hS_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSS : S * S = H₀⁻¹ := by
    rw [hS_def, hH₀_inv]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · rw [← mul_inv, Real.mul_self_sqrt (hlam_pos i).le]
            · rfl
  have hSH₀S : S * H₀ * S = 1 := by
    rw [hS_def, hH₀_diag]
    calc U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ *
          (U * Matrix.diagonal lam * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * Uᵀ)
        = U * (Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal lam * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply]
            split_ifs
            · have hs : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
                Real.mul_self_sqrt (hlam_pos i).le
              field_simp [hs]
              linarith
            · rfl
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  have hSdet2 : S.det * S.det = H₀.det⁻¹ := by
    have h1 : (S * H₀ * S).det = 1 := by rw [hSH₀S, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have hne : H₀.det ≠ 0 := ne_of_gt hdet₀_pos
    field_simp [hne]
    linarith
  set M : Matrix I I ℝ := S * H₁ * S with hM_def
  have hM_symm : M.IsSymm := by
    change (S * H₁ * S)ᵀ = S * H₁ * S
    rw [Matrix.transpose_mul (S * H₁) S, Matrix.transpose_mul S H₁, hS_symm, hH₁.eq]
    exact (Matrix.mul_assoc S H₁ S).symm
  have hM_herm : M.IsHermitian := hM_symm
  obtain ⟨V, hVhV, hVVh, hM_spec⟩ := Aperanton.ClusterTrace.spectral_data M hM_herm
  have hVt_eq : Vᴴ = Vᵀ := Matrix.conjTranspose_eq_transpose_of_trivial V
  have hVtV : Vᵀ * V = 1 := hVt_eq ▸ hVhV
  have hVVt : V * Vᵀ = 1 := hVt_eq ▸ hVVh
  set μ : I → ℝ := hM_herm.eigenvalues
  have hM_diag : M = V * Matrix.diagonal μ * Vᵀ := hVt_eq ▸ hM_spec
  have hVdet2 : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hVtV
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hμ_pos : ∀ i : I, 0 < μ i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    let w : I → ℝ := V.mulVec ei
    let z : I → ℝ := S.mulVec w
    have hμ_eq : μ i = dotProduct z (H₁.mulVec z) := by
      have h1 : dotProduct w (M.mulVec w) = μ i := by
        rw [hM_diag, quadForm_orth_mulVec_ecwh hVtV μ ei, Finset.sum_eq_single i]
        · simp [ei]
        · intro j _ hji; simp [ei, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← h1]
      change dotProduct w ((S * H₁ * S).mulVec w) = dotProduct (S.mulVec w) (H₁.mulVec (S.mulVec w))
      rw [← Matrix.mulVec_mulVec w (S * H₁) S, ← Matrix.mulVec_mulVec (S.mulVec w) S H₁,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : (Vᵀ * V).mulVec ei = 0 := by rw [← Matrix.mulVec_mulVec]; simp [w, hw0]
      rw [hVtV, Matrix.one_mulVec] at h1
      have hi := congrFun h1 i
      simp [ei] at hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h1 : (S * H₀ * S).mulVec w = 0 := by
        rw [← Matrix.mulVec_mulVec]
        change (S * H₀).mulVec z = 0
        rw [hz0, Matrix.mulVec_zero]
      rw [hSH₀S, Matrix.one_mulVec] at h1
      exact hw_ne h1
    have hsum_pos : 0 < ∑ j : I, (z j) ^ 2 := by
      have hex : ∃ j : I, z j ≠ 0 := by
        by_contra hall
        apply hz_ne
        funext j
        by_contra hzj
        exact hall ⟨j, hzj⟩
      obtain ⟨j₀, hj₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ j₀))
    rw [hμ_eq]
    exact lt_of_lt_of_le (mul_pos hc₁ hsum_pos) (hco₁ z)
  have hMdet_eq : M.det = ∏ i : I, μ i := by
    rw [hM_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc V.det * (∏ i : I, μ i) * V.det
        = (V.det * V.det) * (∏ i : I, μ i) := by ring
      _ = ∏ i : I, μ i := by rw [hVdet2, one_mul]
  have hMdet_ratio : M.det = H₁.det / H₀.det := by
    rw [hM_def, Matrix.det_mul, Matrix.det_mul, div_eq_mul_inv]
    calc S.det * H₁.det * S.det = H₁.det * (S.det * S.det) := by ring
      _ = H₁.det * H₀.det⁻¹ := by rw [hSdet2]
  have hlog_eq : Real.log H₁.det - Real.log H₀.det = ∑ i : I, Real.log (μ i) := by
    rw [← Real.log_div (ne_of_gt hdet₁_pos) (ne_of_gt hdet₀_pos), ← hMdet_ratio, hMdet_eq,
      Real.log_prod fun i _ ↦ ne_of_gt (hμ_pos i)]
  have htr_M : Matrix.trace M = ∑ i : I, μ i := by
    rw [hM_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr_sub : Matrix.trace (H₀⁻¹ * (H₁ - H₀)) = ∑ i : I, (μ i - 1) := by
    have h1 : Matrix.trace (H₀⁻¹ * (H₁ - H₀)) = Matrix.trace (M - 1) := by
      have hmid : S * (H₁ - H₀) * S = M - 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hSH₀S]
      calc Matrix.trace (H₀⁻¹ * (H₁ - H₀)) = Matrix.trace (S * S * (H₁ - H₀)) := by rw [hSS]
        _ = Matrix.trace (S * (S * (H₁ - H₀))) := by rw [Matrix.mul_assoc S S (H₁ - H₀)]
        _ = Matrix.trace (S * (H₁ - H₀) * S) := Matrix.trace_mul_comm S (S * (H₁ - H₀))
        _ = Matrix.trace (M - 1) := by rw [hmid]
    rw [h1, Matrix.trace_sub, htr_M, Matrix.trace_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  have hle : ∑ i : I, Real.log (μ i) ≤ ∑ i : I, (μ i - 1) :=
    Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hμ_pos i)
  refine ⟨hdet₀_pos, hdet₁_pos, ?_⟩
  rw [hlog_eq, htr_sub]
  linarith

/-- **`ECWH4b` (`wilsonHessMat_logDet_threeChannel_upper_bound`):**
    Exact three-channel 1-loop `log det` upper bound for the full Wilson + gauge-fixing/staple
    Hessian `H₁ = H_total(U) + H_st` vs. flat reference `H₀ = H_curl(1) + H_st₀`:
    1. `H_cos(U)` strictly lowers the 1st-order trace (`Tr(H₀⁻¹ H_cos(U)) ≤ 0`), giving
       `(1/2) (log det H₁ - log det H₀) ≤ (1/2) Tr(H₀⁻¹ (ΔH_curl + H_para + ΔH_st))`;
    2. On `4D U(1)` with `H_st = H_st₀`, the orbital and paramagnetic channels vanish identically,
       giving `(1/2) (log det (H_total(U) + H_st) - log det (H_curl(1) + H_st)) ≤ 0`! -/
theorem wilsonHessMat_logDet_threeChannel_upper_bound
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d m : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (H_st₀ H_st : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ)
    (hHst₀ : H_st₀.IsSymm) (hHst : H_st.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hco₀ : ∀ v : Link4D N × Fin m → ℝ,
      c₀ * (∑ i, (v i) ^ 2) ≤
        dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) T + H_st₀).mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin m → ℝ,
      c₁ * (∑ i, (v i) ^ 2) ≤
        dotProduct v ((wilsonHessMatTotal U T + H_st).mulVec v)) :
    let H₀ := wilsonHessMatCurl (fun _ ↦ 1) T + H_st₀
    let H₁ := wilsonHessMatTotal U T + H_st
    0 < H₀.det ∧ 0 < H₁.det ∧
    Matrix.trace (H₀⁻¹ * wilsonHessMatCos U T) ≤ 0 ∧
    (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ *
        ((wilsonHessMatCurl U T - wilsonHessMatCurl (fun _ ↦ 1) T) +
          wilsonHessMatPara U T + (H_st - H_st₀))) := by
  dsimp only
  set H₀ := wilsonHessMatCurl (fun _ ↦ 1) T + H_st₀
  set H₁ := wilsonHessMatTotal U T + H_st
  have hsp1 := wilsonHessMat_symm_and_threeTerm_split
    (fun _ : Link4D N ↦ (1 : Matrix.unitaryGroup (Fin d) ℂ)) T
  have hspU := wilsonHessMat_symm_and_threeTerm_split U T
  have hH₀_symm : H₀.IsSymm := hsp1.1.add hHst₀
  have hH₁_symm : H₁.IsSymm := hspU.2.2.2.1.add hHst
  have hlog := posDef_logDet_le_trace_sub_ecwh H₀ H₁ hH₀_symm hH₁_symm hc₀ hc₁ hco₀ hco₁
  have hcos_tr : Matrix.trace (H₀⁻¹ * wilsonHessMatCos U T) ≤ 0 :=
    posDef_trace_mul_negSemidef_le_zero H₀ (wilsonHessMatCos U T) hH₀_symm hc₀ hco₀
      hspU.2.2.2.2.2.2.2.2
  have hdiff : H₁ - H₀ =
      ((wilsonHessMatCurl U T - wilsonHessMatCurl (fun _ ↦ 1) T) +
        wilsonHessMatPara U T + (H_st - H_st₀)) + wilsonHessMatCos U T := by
    dsimp [H₁, H₀, wilsonHessMatTotal]
    abel
  have htr_split : Matrix.trace (H₀⁻¹ * (H₁ - H₀)) =
      Matrix.trace (H₀⁻¹ * ((wilsonHessMatCurl U T - wilsonHessMatCurl (fun _ ↦ 1) T) +
        wilsonHessMatPara U T + (H_st - H_st₀))) +
      Matrix.trace (H₀⁻¹ * wilsonHessMatCos U T) := by
    rw [hdiff, Matrix.mul_add, Matrix.trace_add]
  refine ⟨hlog.1, hlog.2.1, hcos_tr, ?_⟩
  linarith [hlog.2.2, htr_split]

/-- Explicit `4D U(1)` corollary: pure cosine softening forces `log det H₁ ≤ log det H₀`. -/
theorem wilsonHessMat_u1_logDet_nonpos
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin 1) ℂ)
    (H_st : Matrix (Link4D N × Fin 1) (Link4D N × Fin 1) ℝ) (hHst : H_st.IsSymm)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hco₀ : ∀ v : Link4D N × Fin 1 → ℝ,
      c₀ * (∑ i, (v i) ^ 2) ≤
        dotProduct v ((wilsonHessMatCurl (fun _ ↦ 1) u1OrthoBasis + H_st).mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin 1 → ℝ,
      c₁ * (∑ i, (v i) ^ 2) ≤
        dotProduct v ((wilsonHessMatTotal U u1OrthoBasis + H_st).mulVec v)) :
    (1 / 2 : ℝ) * (Real.log (wilsonHessMatTotal U u1OrthoBasis + H_st).det -
      Real.log (wilsonHessMatCurl (fun _ ↦ 1) u1OrthoBasis + H_st).det) ≤ 0 := by
  have h := (wilsonHessMat_logDet_threeChannel_upper_bound U u1OrthoBasis H_st H_st
    hHst hHst hc₀ hc₁ hco₀ hco₁).2.2.2
  have hu1 := wilsonHessMat_u1_exact_collapse U
  rw [hu1.1, hu1.2.1, sub_self, sub_self, add_zero, add_zero, Matrix.mul_zero,
    Matrix.trace_zero, mul_zero] at h
  exact h

/-- Push a `G`-valued lattice configuration into `U(d)` through a `FaithfulGaugeCarrier G d`. -/
def carrierLinkUnitary {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (U : Link4D N → G) :
    Link4D N → Matrix.unitaryGroup (Fin d) ℂ :=
  fun e ↦ ⟨F.rep.ρ (U e), unitaryGroup_mem_of_rep F.rep (U e)⟩

/-- **`ECWH4c` (`wilsonHessMat_faithfulCarrier_haar_almostEverywhere_split`):**
    Complete lattice-measure (`linkHaar4D G`) instantiation of the exact three-channel Wilson
    Hessian split, universal link-block-diagonal paramagnetic vanishing (`Tr(H_para) = 0`),
    unconditional cosine negativity (`vᵀ H_cos v ≤ 0`), and exact `Ad_{g(x)}` gauge invariance
    across every `FaithfulGaugeCarrier G d` (instantiated on `4D SU(2)` and `#P1 4D SU(3)`). -/
theorem wilsonHessMat_faithfulCarrier_haar_almostEverywhere_split
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {d m : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ, 2 ≤ N μ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (hT : ∀ a, (T a)ᴴ = -T a) :
    linkHaar4D G N (Set.univ : Set (Link4D N → G)) = 1 ∧
    ∀ᵐ U : Link4D N → G ∂(linkHaar4D G N),
      let U_mat := carrierLinkUnitary F U
      (wilsonHessMatTotal U_mat T =
        wilsonHessMatCurl U_mat T + wilsonHessMatCos U_mat T + wilsonHessMatPara U_mat T) ∧
      (∀ (e : Link4D N) (a b : Fin m), wilsonHessMatPara U_mat T (e, a) (e, b) = 0) ∧
      Matrix.trace (wilsonHessMatPara U_mat T) = 0 ∧
      (∀ v : Link4D N × Fin m → ℝ, dotProduct v ((wilsonHessMatCos U_mat T).mulVec v) ≤ 0) ∧
      (∀ (v : Link4D N × Fin m → ℝ) (p : Plaquette4D N),
        HasDerivAt (wilsonPlaqDeficitDeriv1Curve U_mat (vecToSkewField T v) p)
          (wilsonPlaqQuadCurl U_mat (vecToSkewField T v) p +
            wilsonPlaqQuadCos U_mat (vecToSkewField T v) p +
            wilsonPlaqQuadPara U_mat (vecToSkewField T v) p) 0) := by
  refine ⟨measure_univ, Filter.Eventually.of_forall fun U ↦ ?_⟩
  dsimp only
  set U_mat := carrierLinkUnitary F U
  have hsp := wilsonHessMat_symm_and_threeTerm_split U_mat T
  have hpara := wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero hN2 U_mat T
  refine ⟨rfl, hpara.1, hpara.2.1, hsp.2.2.2.2.2.2.2.2, fun v p ↦ ?_⟩
  exact (wilsonPlaqDeficit_hasDerivAt_first_and_second_exact U_mat
    (vecToSkewField T v) (vecToSkewField_skew hT v) p).2.2.1

end

end Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D


/-! ### Section 5 (`ECWH5`): the paramagnetic blocks in an arbitrary pair of frames -/

namespace Aperanton.ParamagneticBlocks

open Matrix Aperanton.SimpleLieMatrixReduction4D
open scoped Matrix ComplexConjugate
noncomputable section
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n k : ℕ}

private theorem tr_cyclic (X Y Z : Mat n) :
    trace ((X * Y - Y * X) * Z) = trace (X * (Y * Z - Z * Y)) := by
  rw [sub_mul,mul_sub,trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_cycle X Z Y]

private theorem tr_skew {X Y : Mat n} (hx : Xᴴ = -X) (hy : Yᴴ = -Y) :
    (frobInner X Y : ℂ) = -trace (X * Y) := by
  have h : star (trace (X*Y)) = trace (X*Y) := by
    rw [← trace_conjTranspose,conjTranspose_mul,hx,hy,neg_mul_neg,trace_mul_comm]
  have hi := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at hi
  unfold frobInner
  rw [hx,neg_mul,trace_neg]
  exact Complex.ext (by simp) (by simp; linarith)

private theorem bracket_skew {X Y : Mat n} (hx : Xᴴ = -X) (hy : Yᴴ = -Y) :
    (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := by
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hx,hy,neg_mul_neg,neg_mul_neg,
    neg_sub]

/-- The spanning condition is expressed in the complexified traceless matrix space. -/
structure ColorFrame (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop where
  skew : ∀ i, (X i)ᴴ = -X i
  traceless : ∀ i, trace (X i) = 0
  orth : ∀ i j, frobInner (X i) (X j) = if i = j then 1 else 0
  span : ∀ Z : Matrix (Fin n) (Fin n) ℂ, trace Z = 0 →
    ∃ u : Fin k → ℂ, Z = ∑ i, u i • X i

variable {X Y : Fin k → Mat n}
private theorem parseval_tr (hx : ColorFrame X) (A B : Mat n) (ha : trace A = 0) :
    ∑ i, trace (X i * A) * trace (X i * B) = -trace (A * B) := by
  obtain ⟨u,hu⟩ := hx.span A ha
  have h (i : Fin k) : trace (X i * A) = -u i := by
    rw [hu,Finset.mul_sum,Matrix.trace_sum,Finset.sum_eq_single i]
    · rw [Matrix.mul_smul,trace_smul,smul_eq_mul,← neg_neg (trace _),
        ← tr_skew (hx.skew i) (hx.skew i),hx.orth]
      simp
    · intro j _ hji
      rw [Matrix.mul_smul,trace_smul,smul_eq_mul,← neg_neg (trace _),
        ← tr_skew (hx.skew i) (hx.skew j),hx.orth]
      simp [Ne.symm hji]
    · simp
  simp_rw [h]
  rw [hu,Finset.sum_mul,Matrix.trace_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,neg_mul]

private theorem unit_calc (B : Mat n) (i j : Fin n) :
    let E : Mat n := single i j 1
    let F : Mat n := single j i 1
    trace ((B * F - F * B) * (B * E - E * B)) =
      2 * B i i * B j j - (B * B) i i - (B * B) j j := by
  intro E F
  have hab : (B*E*B) i j = B i i * B j j := by
    unfold E
    simp [Matrix.mul_apply,Matrix.single,ite_and]
  have he : (B*F-F*B) = -(F*B-B*F) := by abel
  rw [he,neg_mul,trace_neg,tr_cyclic,show F = single j i 1 from rfl,trace_single_mul,
    smul_eq_mul,one_mul,mul_sub,sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc E B B,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,hab]
  unfold E
  rw [single_mul_apply_same,mul_single_apply_same]
  ring

private theorem sum_ad (hy : ColorFrame Y) (B : Mat n) (ht : trace B = 0) :
    ∑ j, trace ((Y j * B - B * Y j) * (Y j * B - B * Y j)) = 2 * (n : ℂ) * trace (B * B) := by
  let E : Fin n → Fin n → Mat n := fun i j ↦ single i j 1
  have he (A : Mat n) (i j : Fin n) : A i j = trace (A * E j i) := by
    unfold E
    rw [trace_mul_comm,trace_single_mul,smul_eq_mul,one_mul]
  have he' (i j : Fin n) :
      ∑ l, (Y l*B-B*Y l) i j * (Y l*B-B*Y l) j i =
        - (2 * B i i * B j j - (B*B) i i - (B*B) j j) := by
    have hf : trace (B * E j i - E j i * B) = 0 := by rw [trace_sub,trace_mul_comm,sub_self]
    have hcalc (l : Fin k) (p q : Fin n) : (Y l*B-B*Y l) p q = trace (Y l*(B*E q p - E q p*B)) :=
      (he _ p q).trans (tr_cyclic _ _ _)
    simp_rw [hcalc]
    rw [parseval_tr hy _ _ hf]
    exact congrArg Neg.neg (unit_calc B i j)
  simp only [Matrix.trace,diag_apply] at ht
  conv_lhs =>
    arg 2; ext l
    rw [Matrix.trace]
    simp only [diag_apply]
    arg 2; ext i
    rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  have hsum (i : Fin n) : (∑ l, ∑ j, (Y l*B-B*Y l) i j * (Y l*B-B*Y l) j i) =
      ∑ j, -(2 * B i i * B j j - (B*B) i i - (B*B) j j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ he' i j
  simp_rw [hsum]
  simp only [Finset.sum_neg_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,ht,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Matrix.trace,diag_apply,
    mul_zero]
  ring

/-- A single ordered block in *independently transported* Frobenius bases.
    The scalar part of the skew plaquette does not contribute. -/
theorem mixed_block (hx : ColorFrame X) (hy : ColorFrame Y)
    (B : Matrix (Fin n) (Fin n) ℂ) (hs : Bᴴ = -B) (ht : trace B = 0) (z : ℂ) :
    (∑ i, ∑ j, ((1 / 2 : ℝ) * frobInner (X i * Y j - Y j * X i) (B + z • 1)) ^ 2) =
       (n : ℝ) / 2 * frobInner B B := by
  have htr (i j : Fin k) :
      (frobInner (X i*Y j - Y j*X i) (B + z • 1) : ℂ) =
        -trace (X i*(Y j*B-B*Y j)) := by
    have hz : trace ((X i*Y j-Y j*X i)ᴴ * (z • (1:Mat n))) = 0 := by
      rw [bracket_skew (hx.skew i) (hy.skew j),Matrix.mul_smul,mul_one,trace_smul,trace_neg,
        trace_sub,trace_mul_comm,sub_self,neg_zero,smul_zero]
    have e : frobInner (X i*Y j-Y j*X i) (B + z • 1) = frobInner (X i*Y j-Y j*X i) B := by
      unfold frobInner
      rw [mul_add,trace_add,hz,add_zero]
    rw [e,tr_skew (bracket_skew (hx.skew i) (hy.skew j)) hs,tr_cyclic]
  have hsq (j : Fin k) :
      ∑ i, (trace (X i*(Y j*B-B*Y j)))^2 =
      -trace ((Y j*B-B*Y j)*(Y j*B-B*Y j)) := by
    simp_rw [pow_two]
    exact parseval_tr hx _ _ (by rw [trace_sub,trace_mul_comm,sub_self])
  apply Complex.ofReal_injective
  push_cast
  simp_rw [htr,mul_pow,neg_sq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,hsq]
  rw [Finset.sum_neg_distrib,sum_ad hy B ht,tr_skew hs hs]
  ring

theorem twelve_blocks {P : Type*} [Fintype P]
    (U V : P → Fin 12 → Fin k → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ p e, ColorFrame (U p e)) (hv : ∀ p e, ColorFrame (V p e))
    (B : P → Matrix (Fin n) (Fin n) ℂ) (hs : ∀ p, (B p)ᴴ = -B p)
    (ht : ∀ p, trace (B p) = 0) (z : P → ℂ) :
    (∑ p, ∑ e, ∑ i, ∑ j, ((1 / 2 : ℝ) *
      frobInner (U p e i * V p e j - V p e j * U p e i) (B p + z p • 1)) ^ 2) =
       6 * (n : ℝ) * ∑ p, frobInner (B p) (B p) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h (e : Fin 12) := mixed_block (hu p e) (hv p e) (B p) (hs p) (ht p) (z p)
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

private theorem contract (hy : ColorFrame Y) {A B : Mat n} (ha : Aᴴ = -A) (hb : Bᴴ = -B)
    (S : Mat n) :
    ∑ j, frobInner (A * Y j - Y j * A) B * frobInner (A * S) (Y j * S) =
      (trace ((B * A - A * B) * (S * (A * S)ᴴ))).re := by
  let T := S*(A*S)ᴴ
  have htr (j : Fin k) : (frobInner (A*Y j-Y j*A) B : ℂ) = -trace (Y j*(B*A-A*B)) := by
    rw [tr_skew (bracket_skew ha (hy.skew j)) hb,tr_cyclic,mul_sub,mul_sub,
      trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,trace_mul_cycle (Y j) B A,trace_mul_cycle A B (Y j)]
  have hs (j : Fin k) : frobInner (A*S) (Y j*S) = (trace (Y j*T)).re := by
    unfold frobInner T
    rw [trace_mul_comm,Matrix.mul_assoc]
  have ht : trace (B*A-A*B) = 0 := by rw [trace_sub,trace_mul_comm,sub_self]
  have h := congrArg Complex.re (parseval_tr hy _ T ht)
  rw [Complex.re_sum,Complex.neg_re] at h
  change _ = (trace ((B*A-A*B)*T)).re
  rw [← neg_neg (trace ((B*A-A*B)*T)).re,← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have r (u : ℝ) (v : ℂ) : u * v.re = ((u:ℂ)*v).re := by simp
  rw [hs,r,htr,neg_mul,Complex.neg_re]

/-- Orthogonality to any common right factor, including the curl and cosine factors. -/
theorem mixed_orthogonal (hx : ColorFrame X) (hy : ColorFrame Y)
    {B : Matrix (Fin n) (Fin n) ℂ} (hb : Bᴴ = -B) (S : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, frobInner (X i * Y j - Y j * X i) B * frobInner (X i * S) (Y j * S)) = 0 := by
  let f := fun i j ↦ frobInner (X i*X j-X j*X i) B * frobInner (X i*S) (X j*S)
  have hsk (i j : Fin k) : f i j = -f j i := by
    unfold f
    rw [frobInner_symm (X i*S),show X i*X j-X j*X i = (-1:ℝ) • (X j*X i-X i*X j) by
      rw [neg_one_smul,neg_sub],frobInner_smul_left]
    ring
  have he : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    calc
      _ = ∑ i, ∑ j, -f j i := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsk i j
      _ = -(∑ i, ∑ j, f i j) := by
        simp only [Finset.sum_neg_distrib]; exact congrArg Neg.neg (Finset.sum_comm)
  have h0 : (∑ i, ∑ j, f i j) = 0 := by linarith
  refine Eq.trans ?_ h0
  exact Finset.sum_congr rfl fun i _ ↦ (contract hy (hx.skew i) hb S).trans
    (contract hx (hx.skew i) hb S).symm

end
end Aperanton.ParamagneticBlocks

/-! ### Section 6 (`ECWH6`): the paramagnetic matrix of the whole field -/

namespace Aperanton.ParamagneticWholeField

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks

noncomputable section

/-! #### The four links of a plaquette -/

/-- The integer coordinate `κ` of the offset, from the base site, of the link at the position
    `a` of a plaquette of the directions `μ`, `ν`. -/
def offCoef (μ ν a κ : Fin 4) : ℤ :=
  (if a = 1 ∧ κ = μ then 1 else 0) + (if a = 2 ∧ κ = ν then 1 else 0)

/-- The direction of the link at the position `a` of a plaquette of the directions `μ`, `ν`. -/
def linkDir (μ ν a : Fin 4) : Fin 4 := if a = 0 ∨ a = 2 then μ else ν

/-- A coordinate of an offset is `0` or `1`. -/
theorem offCoef_zero_or_one :
    ∀ μ ν a κ : Fin 4, offCoef μ ν a κ = 0 ∨ offCoef μ ν a κ = 1 := by decide

/-- The direction and the offset of a link of a plaquette give its position. -/
theorem position_of_link : ∀ μ ν : Fin 4, μ < ν → ∀ a b : Fin 4,
    linkDir μ ν a = linkDir μ ν b → (∀ κ, offCoef μ ν a κ = offCoef μ ν b κ) → a = b := by
  decide

/-- Two distinct links give the plane of the plaquette and their positions in it: if the links
    at two distinct positions of a plaquette of the directions `μ < ν` have the directions, and
    the difference of offsets, of the links at two positions of a plaquette of the directions
    `α < β`, then `μ = α`, `ν = β` and the offsets agree. -/
theorem plane_of_two_links : ∀ μ ν α β : Fin 4, μ < ν → α < β → ∀ a b a' b' : Fin 4, a ≠ b →
    linkDir μ ν a = linkDir α β a' → linkDir μ ν b = linkDir α β b' →
    (∀ κ, offCoef μ ν a κ - offCoef μ ν b κ = offCoef α β a' κ - offCoef α β b' κ) →
    μ = α ∧ ν = β ∧ ∀ κ, offCoef μ ν a κ = offCoef α β a' κ := by
  decide +kernel

/-- Two integers at a distance at most `m < n` that agree modulo `n` are equal. -/
theorem int_eq_of_zmod_eq {n m : ℕ} (hmn : m < n) {c c' : ℤ} (hc : |c - c'| ≤ m)
    (h : ((c : ℤ) : ZMod n) = ((c' : ℤ) : ZMod n)) : c = c' := by
  have hd : (n : ℤ) ∣ c' - c := (ZMod.intCast_eq_intCast_iff_dvd_sub c c' n).mp h
  have h0 : c' - c = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_sub_comm]
    exact lt_of_le_of_lt hc (by exact_mod_cast hmn))
  omega

variable {N : Fin 4 → ℕ}

/-- The four links of a plaquette `(x, μ < ν)`: `(x, μ)`, `(x + μ̂, ν)`, `(x + ν̂, μ)`,
    `(x, ν)`. -/
def plaqLink (p : Plaquette4D N) (a : Fin 4) : Link4D N :=
  (fun κ ↦ p.1 κ + ((offCoef p.2.1.1 p.2.1.2 a κ : ℤ) : ZMod (N κ)),
    linkDir p.2.1.1 p.2.1.2 a)

theorem plaqLink_zero (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqLink (⟨x, ⟨⟨μ, ν⟩, h⟩⟩ : Plaquette4D N) 0 = (x, μ) := by
  refine Prod.ext (funext fun κ ↦ ?_) ?_
  · simp [plaqLink, offCoef]
  · simp [plaqLink, linkDir]

theorem plaqLink_one (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqLink (⟨x, ⟨⟨μ, ν⟩, h⟩⟩ : Plaquette4D N) 1 = (shiftSite4D x μ, ν) := by
  refine Prod.ext (funext fun κ ↦ ?_) ?_
  · by_cases hκ : κ = μ
    · subst hκ
      simp [plaqLink, offCoef, shiftSite4D]
    · simp [plaqLink, offCoef, shiftSite4D, hκ]
  · simp [plaqLink, linkDir]

theorem plaqLink_two (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqLink (⟨x, ⟨⟨μ, ν⟩, h⟩⟩ : Plaquette4D N) 2 = (shiftSite4D x ν, μ) := by
  refine Prod.ext (funext fun κ ↦ ?_) ?_
  · by_cases hκ : κ = ν
    · subst hκ
      simp [plaqLink, offCoef, shiftSite4D]
    · simp [plaqLink, offCoef, shiftSite4D, hκ]
  · simp [plaqLink, linkDir]

theorem plaqLink_three (x : Site4D N) (μ ν : Fin 4) (h : μ < ν) :
    plaqLink (⟨x, ⟨⟨μ, ν⟩, h⟩⟩ : Plaquette4D N) 3 = (x, ν) := by
  refine Prod.ext (funext fun κ ↦ ?_) ?_
  · simp [plaqLink, offCoef]
  · simp [plaqLink, linkDir]

/-- On a torus with every period at least `2` the four links of a plaquette are distinct. -/
theorem plaqLink_injective (hN : ∀ μ, 2 ≤ N μ) (p : Plaquette4D N) :
    Function.Injective (plaqLink p) := by
  intro a b hab
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  refine position_of_link μ ν hlt a b (congrArg Prod.snd hab) fun κ ↦ ?_
  have h1 : x κ + ((offCoef μ ν a κ : ℤ) : ZMod (N κ)) =
      x κ + ((offCoef μ ν b κ : ℤ) : ZMod (N κ)) := congrFun (congrArg Prod.fst hab) κ
  refine int_eq_of_zmod_eq (m := 1) (hN κ) ?_ (add_left_cancel h1)
  rcases offCoef_zero_or_one μ ν a κ with h | h <;>
    rcases offCoef_zero_or_one μ ν b κ with h' | h' <;> rw [h, h'] <;> norm_num

/-- On a torus with every period at least `3`, two plaquettes with two distinct links in
    common are one plaquette. -/
theorem plaq_eq_of_two_links (hN : ∀ μ, 3 ≤ N μ) {p q : Plaquette4D N} {a b a' b' : Fin 4}
    (hab : a ≠ b) (h1 : plaqLink p a = plaqLink q a') (h2 : plaqLink p b = plaqLink q b') :
    p = q := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  obtain ⟨y, ⟨⟨α, β⟩, hlt'⟩⟩ := q
  have hd1 : linkDir μ ν a = linkDir α β a' := congrArg Prod.snd h1
  have hd2 : linkDir μ ν b = linkDir α β b' := congrArg Prod.snd h2
  have hs1 : ∀ κ, x κ + ((offCoef μ ν a κ : ℤ) : ZMod (N κ)) =
      y κ + ((offCoef α β a' κ : ℤ) : ZMod (N κ)) := fun κ ↦
    congrFun (congrArg Prod.fst h1) κ
  have hs2 : ∀ κ, x κ + ((offCoef μ ν b κ : ℤ) : ZMod (N κ)) =
      y κ + ((offCoef α β b' κ : ℤ) : ZMod (N κ)) := fun κ ↦
    congrFun (congrArg Prod.fst h2) κ
  have hcoef : ∀ κ, offCoef μ ν a κ - offCoef μ ν b κ =
      offCoef α β a' κ - offCoef α β b' κ := by
    intro κ
    refine int_eq_of_zmod_eq (m := 2) (hN κ) ?_ ?_
    · have e1 := offCoef_zero_or_one μ ν a κ
      have e2 := offCoef_zero_or_one μ ν b κ
      have e3 := offCoef_zero_or_one α β a' κ
      have e4 := offCoef_zero_or_one α β b' κ
      rw [abs_le]
      constructor <;> push_cast <;> omega
    · push_cast
      linear_combination hs1 κ - hs2 κ
  obtain ⟨rfl, rfl, hc⟩ := plane_of_two_links μ ν α β hlt hlt' a b a' b' hab hd1 hd2 hcoef
  have hxy : x = y := funext fun κ ↦ by
    have h := hs1 κ
    rw [hc κ] at h
    exact add_right_cancel h
  subst hxy
  rfl

/-! #### The transported frames and the entries of the matrix of one plaquette -/

variable {d m : ℕ}

/-- The generators transported to the base point of the plaquette `p` from its position `k`. -/
def plaqFrame (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (k : Fin 4) :
    Fin m → Matrix (Fin d) (Fin d) ℂ :=
  fun c ↦ plaqBaseTransportedLinks U (fun _ ↦ T c) p k

/-- The field of one generator on one link, transported: the transported generator at the
    position of that link, and zero at the other positions. -/
theorem transported_basis (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (e : Link4D N) (c : Fin m)
    (k : Fin 4) :
    plaqBaseTransportedLinks U (basisLinkSkewField T (e, c)) p k =
      if plaqLink p k = e then plaqFrame U T p k c else 0 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  fin_cases k <;>
    simp [plaqBaseTransportedLinks, basisLinkSkewField, plaqFrame, plaqLink_zero, plaqLink_one,
      plaqLink_two, plaqLink_three] <;> split_ifs <;> simp

/-- Conjugation by a unitary matrix keeps a frame. -/
theorem colorFrame_conj {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (W : Matrix.unitaryGroup (Fin d) ℂ) : ColorFrame fun c ↦ W.1 * T c * W.1ᴴ := by
  have hWl : W.1ᴴ * W.1 = 1 := unitary_conjTranspose_mul_self W
  have hWr : W.1 * W.1ᴴ = 1 := unitary_mul_conjTranspose_self W
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c c' ↦ ?_, fun Z hZ ↦ ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hT.skew c, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWl, Matrix.one_mul, hT.traceless c]
  · rw [← hT.orth c c']
    unfold frobInner
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
    have e : W.1 * T c' * W.1ᴴ * (W.1 * ((T c)ᴴ * W.1ᴴ)) = W.1 * (T c' * (T c)ᴴ) * W.1ᴴ := by
      calc W.1 * T c' * W.1ᴴ * (W.1 * ((T c)ᴴ * W.1ᴴ))
          = W.1 * T c' * (W.1ᴴ * W.1) * ((T c)ᴴ * W.1ᴴ) := by simp only [Matrix.mul_assoc]
        _ = W.1 * (T c' * (T c)ᴴ) * W.1ᴴ := by
            rw [hWl, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWl, Matrix.one_mul,
      Matrix.trace_mul_comm]
  · have hZ' : trace (W.1ᴴ * Z * W.1) = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWr, Matrix.one_mul, hZ]
    obtain ⟨u, hu⟩ := hT.span _ hZ'
    refine ⟨u, ?_⟩
    have e : Z = W.1 * (W.1ᴴ * Z * W.1) * W.1ᴴ := by
      calc Z = (W.1 * W.1ᴴ) * Z * (W.1 * W.1ᴴ) := by rw [hWr, Matrix.one_mul, Matrix.mul_one]
        _ = W.1 * (W.1ᴴ * Z * W.1) * W.1ᴴ := by simp only [Matrix.mul_assoc]
    rw [e, hu, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The negative of a frame is a frame. -/
theorem colorFrame_neg {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T) :
    ColorFrame fun c ↦ -T c := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c c' ↦ ?_, fun Z hZ ↦ ?_⟩
  · rw [Matrix.conjTranspose_neg, hT.skew c]
  · rw [Matrix.trace_neg, hT.traceless c, neg_zero]
  · rw [frobInner_neg_left, frobInner_neg_right, neg_neg, hT.orth c c']
  · obtain ⟨u, hu⟩ := hT.span Z hZ
    refine ⟨fun i ↦ -u i, ?_⟩
    rw [hu]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_neg, neg_smul, neg_neg]

/-- The transported generators of a plaquette form a frame at each of its four positions. -/
theorem plaqFrame_colorFrame {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) (k : Fin 4) :
    ColorFrame (plaqFrame U T p k) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  fin_cases k
  · exact colorFrame_conj hT (U (x, μ))
  · exact colorFrame_conj hT (U (x, μ) * U (shiftSite4D x μ, ν))
  · exact colorFrame_neg (colorFrame_conj hT (U (x, μ) * U (shiftSite4D x μ, ν)))
  · exact colorFrame_neg (colorFrame_conj hT
      (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹))

/-- The commutator form of a plaquette on the fields of one generator at two of its links. -/
theorem commutatorBilin_basis (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (a b : Fin 4) (c c' : Fin m) :
    plaqCommutatorBilin U (basisLinkSkewField T (plaqLink p a, c))
        (basisLinkSkewField T (plaqLink p b, c')) p =
      if a < b then plaqFrame U T p a c * plaqFrame U T p b c' -
        plaqFrame U T p b c' * plaqFrame U T p a c else 0 := by
  have hinj := plaqLink_injective hN p
  unfold plaqCommutatorBilin
  simp only [transported_basis, hinj.eq_iff]
  fin_cases a <;> fin_cases b <;> simp

/-- The paramagnetic form of a plaquette is symmetric. -/
theorem wilsonPlaqBilinPara_comm (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) (X Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    wilsonPlaqBilinPara U p X Z = wilsonPlaqBilinPara U p Z X := by
  unfold wilsonPlaqBilinPara
  rw [add_comm]

/-- The entry of the paramagnetic matrix of a plaquette at two of its links. -/
theorem para_entry (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (a b : Fin 4) (c c' : Fin m) :
    wilsonPlaqBilinPara U p (basisLinkSkewField T (plaqLink p a, c))
        (basisLinkSkewField T (plaqLink p b, c')) =
      (if a < b then (1 : ℝ) else if b < a then -1 else 0) *
        ((1 / 2 : ℝ) * frobInner (plaqFrame U T p a c * plaqFrame U T p b c' -
          plaqFrame U T p b c' * plaqFrame U T p a c)
          (unitarySinPart (plaquetteHolonomy4D U p).1)) := by
  unfold wilsonPlaqBilinPara
  rw [commutatorBilin_basis hN U T p a b c c', commutatorBilin_basis hN U T p b a c' c]
  rcases lt_trichotomy a b with h | h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte]
    rw [frobInner_zero_left, add_zero, one_mul]
  · subst h
    simp only [lt_irrefl, ↓reduceIte]
    rw [frobInner_zero_left, add_zero, mul_zero, zero_mul]
  · simp only [h, not_lt_of_gt h, ↓reduceIte]
    rw [frobInner_zero_left, zero_add,
      ← neg_sub (plaqFrame U T p a c * plaqFrame U T p b c')
        (plaqFrame U T p b c' * plaqFrame U T p a c), frobInner_neg_left]
    ring

/-- The paramagnetic form of a plaquette vanishes on the field of a generator at a link that is
    not one of its four links. -/
theorem para_eq_zero_of_not_link (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {e : Link4D N}
    (he : ∀ k, plaqLink p k ≠ e) (c : Fin m) (Z : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    wilsonPlaqBilinPara U p (basisLinkSkewField T (e, c)) Z = 0 := by
  unfold wilsonPlaqBilinPara plaqCommutatorBilin
  simp only [transported_basis, he, ↓reduceIte, zero_mul, mul_zero, sub_self, add_zero,
    frobInner_zero_left]

/-! #### The matrix of one plaquette, and of the whole field -/

/-- The paramagnetic matrix of one plaquette. -/
def plaqHessPara (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦ wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)

/-- The traceless part of the skew-Hermitian part of the holonomy of a plaquette. -/
def plaqForce (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  unitarySinPart (plaquetteHolonomy4D U p).1 -
    (trace (unitarySinPart (plaquetteHolonomy4D U p).1) / (d : ℂ)) •
      (1 : Matrix (Fin d) (Fin d) ℂ)

/-- A sum over all links of a function that vanishes off the four links of a plaquette is the
    sum over the four positions. -/
theorem sum_links_eq_sum_positions {ι : Type*} [Fintype ι] {ℓ : Fin 4 → ι}
    (hℓ : Function.Injective ℓ) (h : ι → ℝ) (h0 : ∀ e, (∀ k, ℓ k ≠ e) → h e = 0) :
    ∑ e, h e = ∑ a, h (ℓ a) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ℓ)) fun e _ he ↦
      h0 e fun k hk ↦ he (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩),
    Finset.sum_image fun x _ y _ hxy ↦ hℓ hxy]

/-- The sum of the squares of the entries of the paramagnetic matrix of one plaquette, in a
    frame of `d × d` generators, on a torus with every period at least `2`: `6 d` times the
    square of the norm of the traceless part of the skew-Hermitian part of its holonomy. -/
theorem plaqHessPara_sq_sum [NeZero d] [∀ μ, NeZero (N μ)] (hN : ∀ μ, 2 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    ∑ i, ∑ j, (plaqHessPara U T p i j) ^ 2 =
      6 * (d : ℝ) * frobInner (plaqForce U p) (plaqForce U p) := by
  classical
  have hinj := plaqLink_injective hN p
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix (Fin d) (Fin d) ℂ,
      S = unitarySinPart (plaquetteHolonomy4D U p).1 := ⟨_, rfl⟩
  have hSskew : Sᴴ = -S := by
    rw [hSdef]
    exact unitarySinPart_isSkew _
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = trace S / (d : ℂ) := ⟨_, rfl⟩
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hB : plaqForce U p = S - z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hzdef, hSdef]
    rfl
  have hSB : S = plaqForce U p + z • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hB, sub_add_cancel]
  have hzim : star z = -z := by
    have h1 : star (trace S) = -trace S := by
      rw [← Matrix.trace_conjTranspose, hSskew, Matrix.trace_neg]
    rw [hzdef, star_div₀, h1, neg_div]
    congr 1
    simp
  have hBskew : (plaqForce U p)ᴴ = -plaqForce U p := by
    rw [hB, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hSskew, hzim, neg_smul, neg_sub']
  have hBtr : trace (plaqForce U p) = 0 := by
    rw [hB, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hzdef,
      smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]
  -- the blocks at two positions
  have hblock : ∀ a b : Fin 4, ∑ c, ∑ c',
      (wilsonPlaqBilinPara U p (basisLinkSkewField T (plaqLink p a, c))
        (basisLinkSkewField T (plaqLink p b, c'))) ^ 2 =
      if a = b then 0 else (d : ℝ) / 2 * frobInner (plaqForce U p) (plaqForce U p) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [para_entry hN, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), zero_mul]
      exact zero_pow two_ne_zero
    · rw [ite_eq_right hab, ← mixed_block (plaqFrame_colorFrame hT U p a)
        (plaqFrame_colorFrame hT U p b) (plaqForce U p) hBskew hBtr z, ← hSB, hSdef]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [para_entry hN, mul_pow]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [ite_eq_left h, one_pow, one_mul]
      · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, neg_one_sq, one_mul]
  -- the sum over the links is the sum over the positions
  have hsum : ∑ i, ∑ j, (plaqHessPara U T p i j) ^ 2 =
      ∑ e, ∑ e', ∑ c, ∑ c', (wilsonPlaqBilinPara U p (basisLinkSkewField T (e, c))
        (basisLinkSkewField T (e', c'))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl fun c _ ↦ Fintype.sum_prod_type
      (fun j : Link4D N × Fin m ↦ (plaqHessPara U T p (e, c) j) ^ 2)]
    exact Finset.sum_comm
  rw [hsum, sum_links_eq_sum_positions hinj _ fun e he ↦
    Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      rw [para_eq_zero_of_not_link U T p he]
      exact zero_pow two_ne_zero]
  have hinner : ∀ a : Fin 4, ∑ e', ∑ c, ∑ c',
      (wilsonPlaqBilinPara U p (basisLinkSkewField T (plaqLink p a, c))
        (basisLinkSkewField T (e', c'))) ^ 2 =
      ∑ b, if a = b then 0 else (d : ℝ) / 2 * frobInner (plaqForce U p) (plaqForce U p) := by
    intro a
    rw [sum_links_eq_sum_positions hinj _ fun e' he' ↦
      Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
        rw [wilsonPlaqBilinPara_comm, para_eq_zero_of_not_link U T p he']
        exact zero_pow two_ne_zero]
    exact Finset.sum_congr rfl fun b _ ↦ hblock a b
  simp_rw [hinner]
  simp only [Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte]
  ring

/-- The entry of the paramagnetic matrix of the whole field is the sum over the plaquettes. -/
theorem wilsonHessMatPara_apply [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j : Link4D N × Fin m) :
    wilsonHessMatPara U T i j = ∑ p, plaqHessPara U T p i j := rfl

/-- A nonzero entry of the paramagnetic matrix of a plaquette stands at two distinct links of
    the plaquette. -/
theorem exists_positions_of_ne_zero (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) {i j : Link4D N × Fin m} (h : plaqHessPara U T p i j ≠ 0) :
    ∃ a b : Fin 4, a ≠ b ∧ plaqLink p a = i.1 ∧ plaqLink p b = j.1 := by
  obtain ⟨e, c⟩ := i
  obtain ⟨e', c'⟩ := j
  by_contra hcon
  apply h
  change wilsonPlaqBilinPara U p (basisLinkSkewField T (e, c)) (basisLinkSkewField T (e', c')) = 0
  by_cases he : ∃ a, plaqLink p a = e
  · obtain ⟨a, rfl⟩ := he
    by_cases he' : ∃ b, plaqLink p b = e'
    · obtain ⟨b, rfl⟩ := he'
      have hab : a = b := by
        by_contra hab
        exact hcon ⟨a, b, hab, rfl, rfl⟩
      subst hab
      rw [para_entry hN, ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), zero_mul]
    · rw [wilsonPlaqBilinPara_comm]
      exact para_eq_zero_of_not_link U T p (fun k hk ↦ he' ⟨k, hk⟩) c' _
  · exact para_eq_zero_of_not_link U T p (fun k hk ↦ he ⟨k, hk⟩) c _

/-- **The paramagnetic matrix of the whole field.** On a torus with every period at least `3`,
    for every field of unitary `d × d` matrices on the links and every frame of generators: the
    sum of the squares of the entries of the paramagnetic matrix is `6 d` times the sum, over the
    plaquettes, of the square of the norm of the traceless part of the skew-Hermitian part of the
    holonomy of the plaquette. -/
theorem wilsonHessMatPara_sq_sum [NeZero d] [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ i, ∑ j, (wilsonHessMatPara U T i j) ^ 2 =
      6 * (d : ℝ) * ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  have hdisj : ∀ (i j : Link4D N × Fin m) (p q : Plaquette4D N), p ≠ q →
      plaqHessPara U T p i j * plaqHessPara U T q i j = 0 := by
    intro i j p q hpq
    by_contra hne
    obtain ⟨a, b, hab, h1, h2⟩ :=
      exists_positions_of_ne_zero hN2 U T p (left_ne_zero_of_mul hne)
    obtain ⟨a', b', -, h1', h2'⟩ :=
      exists_positions_of_ne_zero hN2 U T q (right_ne_zero_of_mul hne)
    exact hpq (plaq_eq_of_two_links hN hab (h1.trans h1'.symm) (h2.trans h2'.symm))
  have hsq : ∀ i j : Link4D N × Fin m, (wilsonHessMatPara U T i j) ^ 2 =
      ∑ p, (plaqHessPara U T p i j) ^ 2 := by
    intro i j
    rw [wilsonHessMatPara_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p (fun q _ hq ↦ hdisj i j p q (Ne.symm hq))
      (fun h ↦ absurd (Finset.mem_univ p) h), sq]
  simp_rw [hsq]
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun p _ ↦ plaqHessPara_sq_sum hN2 hT U p]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

/-! #### The curl and cosine channels against the paramagnetic channel -/

/-- The covariant curl of the field of one generator at a link of a plaquette is the transported
    generator at the position of that link. -/
theorem covCurl_basis (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (a : Fin 4) (c : Fin m) :
    plaqCovCurlExact U (basisLinkSkewField T (plaqLink p a, c)) p = plaqFrame U T p a c := by
  have hinj := plaqLink_injective hN p
  unfold plaqCovCurlExact
  simp only [transported_basis, hinj.eq_iff]
  fin_cases a <;> simp

/-- The covariant curl of the field of one generator at a link that is not one of the four links
    of a plaquette is zero. -/
theorem covCurl_eq_zero_of_not_link (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {e : Link4D N}
    (he : ∀ k, plaqLink p k ≠ e) (c : Fin m) :
    plaqCovCurlExact U (basisLinkSkewField T (e, c)) p = 0 := by
  unfold plaqCovCurlExact
  simp only [transported_basis, he, ↓reduceIte, add_zero]

/-- The matrix of the curl and cosine channels of one plaquette. -/
def plaqHessCurlCos (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) :
    Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ :=
  Matrix.of fun i j ↦
    wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
      wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j)

/-- The entry of the sum of the curl matrix and the cosine matrix of the whole field is the sum
    over the plaquettes. -/
theorem curlCos_apply [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j : Link4D N × Fin m) :
    (wilsonHessMatCurl U T + wilsonHessMatCos U T) i j = ∑ p, plaqHessCurlCos U T p i j := by
  change (∑ p, wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j)) +
      (∑ p, wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j)) =
    ∑ p, (wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
      wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j))
  exact Finset.sum_add_distrib.symm

/-- The entry of the curl and cosine matrix of a plaquette at two of its links. -/
theorem curlCos_entry (hN : ∀ μ, 2 ≤ N μ)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (p : Plaquette4D N) (a b : Fin 4) (c c' : Fin m) :
    plaqHessCurlCos U T p (plaqLink p a, c) (plaqLink p b, c') =
      frobInner (plaqFrame U T p a c) (plaqFrame U T p b c') -
        (1 / 2 : ℝ) * frobInner
          (plaqFrame U T p a c * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)
          (plaqFrame U T p b c' * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) := by
  change wilsonPlaqBilinCurl U p (basisLinkSkewField T (plaqLink p a, c))
      (basisLinkSkewField T (plaqLink p b, c')) +
    wilsonPlaqBilinCos U p (basisLinkSkewField T (plaqLink p a, c))
      (basisLinkSkewField T (plaqLink p b, c')) = _
  unfold wilsonPlaqBilinCurl wilsonPlaqBilinCos
  rw [covCurl_basis hN, covCurl_basis hN]
  ring

/-- The curl and cosine matrix of a plaquette is symmetric. -/
theorem plaqHessCurlCos_comm (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (i j : Link4D N × Fin m) :
    plaqHessCurlCos U T p i j = plaqHessCurlCos U T p j i := by
  change wilsonPlaqBilinCurl U p (basisLinkSkewField T i) (basisLinkSkewField T j) +
      wilsonPlaqBilinCos U p (basisLinkSkewField T i) (basisLinkSkewField T j) =
    wilsonPlaqBilinCurl U p (basisLinkSkewField T j) (basisLinkSkewField T i) +
      wilsonPlaqBilinCos U p (basisLinkSkewField T j) (basisLinkSkewField T i)
  unfold wilsonPlaqBilinCurl wilsonPlaqBilinCos
  rw [frobInner_symm (plaqCovCurlExact U (basisLinkSkewField T i) p),
    frobInner_symm (plaqCovCurlExact U (basisLinkSkewField T i) p * _)]

/-- The curl and cosine matrix of a plaquette vanishes at a link that is not one of its four
    links. -/
theorem curlCos_eq_zero_of_not_link (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {e : Link4D N}
    (he : ∀ k, plaqLink p k ≠ e) (c : Fin m) (j : Link4D N × Fin m) :
    plaqHessCurlCos U T p (e, c) j = 0 := by
  change wilsonPlaqBilinCurl U p (basisLinkSkewField T (e, c)) (basisLinkSkewField T j) +
    wilsonPlaqBilinCos U p (basisLinkSkewField T (e, c)) (basisLinkSkewField T j) = 0
  unfold wilsonPlaqBilinCurl wilsonPlaqBilinCos
  rw [covCurl_eq_zero_of_not_link U T p he c, Matrix.zero_mul, frobInner_zero_left,
    frobInner_zero_left, mul_zero, add_zero]

/-- A nonzero entry of the curl and cosine matrix of a plaquette stands at two links of the
    plaquette. -/
theorem exists_positions_of_curlCos_ne_zero (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {i j : Link4D N × Fin m}
    (h : plaqHessCurlCos U T p i j ≠ 0) :
    ∃ a b : Fin 4, plaqLink p a = i.1 ∧ plaqLink p b = j.1 := by
  obtain ⟨e, c⟩ := i
  obtain ⟨e', c'⟩ := j
  by_contra hcon
  apply h
  by_cases he : ∃ a, plaqLink p a = e
  · obtain ⟨a, rfl⟩ := he
    rw [plaqHessCurlCos_comm]
    exact curlCos_eq_zero_of_not_link U T p (fun k hk ↦ hcon ⟨a, k, rfl, hk⟩) c' _
  · exact curlCos_eq_zero_of_not_link U T p (fun k hk ↦ he ⟨k, hk⟩) c _

/-- The curl and cosine matrix of one plaquette against its paramagnetic matrix: the sum of the
    products of the entries is zero, in a frame of generators, on a torus with every period at
    least `2`. -/
theorem plaq_curlCos_para_sum [∀ μ, NeZero (N μ)] (hN : ∀ μ, 2 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    ∑ i, ∑ j, plaqHessCurlCos U T p i j * plaqHessPara U T p i j = 0 := by
  have hinj := plaqLink_injective hN p
  have hSskew : (unitarySinPart (plaquetteHolonomy4D U p).1)ᴴ =
      -unitarySinPart (plaquetteHolonomy4D U p).1 := unitarySinPart_isSkew _
  have hblock : ∀ a b : Fin 4, ∑ c, ∑ c',
      plaqHessCurlCos U T p (plaqLink p a, c) (plaqLink p b, c') *
        plaqHessPara U T p (plaqLink p a, c) (plaqLink p b, c') = 0 := by
    intro a b
    have h1 := mixed_orthogonal (plaqFrame_colorFrame hT U p a) (plaqFrame_colorFrame hT U p b)
      hSskew (1 : Matrix (Fin d) (Fin d) ℂ)
    have h2 := mixed_orthogonal (plaqFrame_colorFrame hT U p a) (plaqFrame_colorFrame hT U p b)
      hSskew (((plaquetteHolonomy4D U p).1 - 1)ᴴ)
    simp only [Matrix.mul_one] at h1
    have hterm : ∀ c c' : Fin m,
        plaqHessCurlCos U T p (plaqLink p a, c) (plaqLink p b, c') *
          plaqHessPara U T p (plaqLink p a, c) (plaqLink p b, c') =
        (if a < b then (1 : ℝ) else if b < a then -1 else 0) * (1 / 2 : ℝ) *
            (frobInner (plaqFrame U T p a c * plaqFrame U T p b c' -
                plaqFrame U T p b c' * plaqFrame U T p a c)
                (unitarySinPart (plaquetteHolonomy4D U p).1) *
              frobInner (plaqFrame U T p a c) (plaqFrame U T p b c')) -
          (if a < b then (1 : ℝ) else if b < a then -1 else 0) * (1 / 4 : ℝ) *
            (frobInner (plaqFrame U T p a c * plaqFrame U T p b c' -
                plaqFrame U T p b c' * plaqFrame U T p a c)
                (unitarySinPart (plaquetteHolonomy4D U p).1) *
              frobInner (plaqFrame U T p a c * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)
                (plaqFrame U T p b c' * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)) := by
      intro c c'
      rw [curlCos_entry hN]
      change _ * wilsonPlaqBilinPara U p (basisLinkSkewField T (plaqLink p a, c))
        (basisLinkSkewField T (plaqLink p b, c')) = _
      rw [para_entry hN]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_zero, sub_self]
  have hsum : ∑ i, ∑ j, plaqHessCurlCos U T p i j * plaqHessPara U T p i j =
      ∑ e, ∑ e', ∑ c, ∑ c', plaqHessCurlCos U T p (e, c) (e', c') *
        plaqHessPara U T p (e, c) (e', c') := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl fun c _ ↦ Fintype.sum_prod_type
      (fun j : Link4D N × Fin m ↦ plaqHessCurlCos U T p (e, c) j * plaqHessPara U T p (e, c) j)]
    exact Finset.sum_comm
  rw [hsum, sum_links_eq_sum_positions hinj _ fun e he ↦
    Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      rw [curlCos_eq_zero_of_not_link U T p he, zero_mul]]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [sum_links_eq_sum_positions hinj _ fun e' he' ↦
    Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
      rw [plaqHessCurlCos_comm, curlCos_eq_zero_of_not_link U T p he', zero_mul]]
  exact Finset.sum_eq_zero fun b _ ↦ hblock a b

/-- **The curl and cosine channels against the paramagnetic channel, on the whole field.** On a
    torus with every period at least `3`, for every field of unitary `d × d` matrices on the links
    and every frame of generators: the sum, over the entries, of the product of the entry of the
    sum of the curl matrix and the cosine matrix with the entry of the paramagnetic matrix is
    zero. -/
theorem wilsonHessMat_curlCos_para_sum [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ i, ∑ j, (wilsonHessMatCurl U T + wilsonHessMatCos U T) i j *
      wilsonHessMatPara U T i j = 0 := by
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  have hdisj : ∀ (i j : Link4D N × Fin m) (p q : Plaquette4D N), q ≠ p →
      plaqHessCurlCos U T q i j * plaqHessPara U T p i j = 0 := by
    intro i j p q hqp
    by_contra hne
    obtain ⟨a', b', h1', h2'⟩ :=
      exists_positions_of_curlCos_ne_zero U T q (left_ne_zero_of_mul hne)
    obtain ⟨a, b, hab, h1, h2⟩ :=
      exists_positions_of_ne_zero hN2 U T p (right_ne_zero_of_mul hne)
    exact hqp (plaq_eq_of_two_links hN hab (h1.trans h1'.symm) (h2.trans h2'.symm)).symm
  have hprod : ∀ i j : Link4D N × Fin m,
      (wilsonHessMatCurl U T + wilsonHessMatCos U T) i j * wilsonHessMatPara U T i j =
        ∑ p, plaqHessCurlCos U T p i j * plaqHessPara U T p i j := by
    intro i j
    rw [curlCos_apply, wilsonHessMatPara_apply, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.sum_eq_single p (fun q _ hq ↦ hdisj i j p q hq)
      (fun h ↦ absurd (Finset.mem_univ p) h)
  simp_rw [hprod]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_eq_zero fun p _ ↦ plaq_curlCos_para_sum hN2 hT U p

/-- **The square of the norm of the Hessian matrix is the sum of two squares.** On a torus with
    every period at least `3`, for every field of unitary `d × d` matrices on the links and every
    frame of generators: the sum of the squares of the entries of the whole matrix is the sum of
    the squares of the entries of the sum of the curl matrix and the cosine matrix, plus `6 d`
    times the sum, over the plaquettes, of the square of the norm of the traceless part of the
    skew-Hermitian part of the holonomy of the plaquette. -/
theorem wilsonHessMatTotal_sq_sum [NeZero d] [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ i, ∑ j, (wilsonHessMatTotal U T i j) ^ 2 =
      ∑ i, ∑ j, ((wilsonHessMatCurl U T + wilsonHessMatCos U T) i j) ^ 2 +
        6 * (d : ℝ) * ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
  rw [← wilsonHessMatPara_sq_sum hN hT U]
  have hexp : ∀ i j : Link4D N × Fin m, (wilsonHessMatTotal U T i j) ^ 2 =
      ((wilsonHessMatCurl U T + wilsonHessMatCos U T) i j) ^ 2 +
        2 * ((wilsonHessMatCurl U T + wilsonHessMatCos U T) i j * wilsonHessMatPara U T i j) +
        (wilsonHessMatPara U T i j) ^ 2 := by
    intro i j
    change ((wilsonHessMatCurl U T + wilsonHessMatCos U T) i j +
      wilsonHessMatPara U T i j) ^ 2 = _
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [wilsonHessMat_curlCos_para_sum hN hT U]
  ring

/-! #### The second-order bound of the logarithm of a determinant -/

/-- The sum of the squares of the entries of a real matrix is the trace of the matrix times its
    transpose. -/
theorem sum_sq_eq_trace_mul_transpose {I : Type*} [Fintype I] (M : Matrix I I ℝ) :
    ∑ i, ∑ j, (M i j) ^ 2 = Matrix.trace (M * Mᵀ) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_apply, sq]

/-- The sum of the squares of the entries does not change under `M ↦ Uᵀ M V`, `U` and `V`
    orthogonal. -/
theorem sum_sq_orthogonal {I : Type*} [Fintype I] [DecidableEq I] {U V : Matrix I I ℝ}
    (hUUt : U * Uᵀ = 1) (hVVt : V * Vᵀ = 1) (M : Matrix I I ℝ) :
    ∑ i, ∑ j, ((Uᵀ * M * V) i j) ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [sum_sq_eq_trace_mul_transpose, sum_sq_eq_trace_mul_transpose]
  calc Matrix.trace (Uᵀ * M * V * (Uᵀ * M * V)ᵀ)
      = Matrix.trace (Uᵀ * (M * (V * Vᵀ) * Mᵀ) * U) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Uᵀ * (M * Mᵀ) * U) := by rw [hVVt, Matrix.mul_one]
    _ = Matrix.trace (U * (Uᵀ * (M * Mᵀ))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (M * Mᵀ) := by rw [← Matrix.mul_assoc, hUUt, Matrix.one_mul]

/-- The numbers `λ` of `U diag(λ) Uᵀ`, `U` orthogonal, are at most `Λ` when the form of the matrix
    is at most `Λ` times the sum of the squares. -/
theorem eigen_le_of_form_le {I : Type*} [Fintype I] [DecidableEq I] {U : Matrix I I ℝ}
    (hUtU : Uᵀ * U = 1) (lam : I → ℝ) {Λ : ℝ}
    (hle : ∀ v : I → ℝ, dotProduct v ((U * Matrix.diagonal lam * Uᵀ).mulVec v) ≤
      Λ * ∑ i, (v i) ^ 2) (i : I) : lam i ≤ Λ := by
  have hnorm : (∑ j : I, (U.mulVec (Pi.single i (1 : ℝ)) j) ^ 2) = 1 := by
    have hdp : (∑ j : I, (U.mulVec (Pi.single i (1 : ℝ)) j) ^ 2) =
        dotProduct (U.mulVec (Pi.single i 1)) (U.mulVec (Pi.single i 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]
    unfold dotProduct
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hq : dotProduct (U.mulVec (Pi.single i (1 : ℝ)))
      ((U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec (Pi.single i 1))) = lam i := by
    rw [quadForm_orth_mulVec_ecwh hUtU lam (Pi.single i 1), Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 := hle (U.mulVec (Pi.single i 1))
  rw [hnorm, mul_one, hq] at h1
  exact h1

/-- For symmetric matrices `A`, `B` whose forms lie between `c > 0` and `Λ` times the sum of the
    squares, and a symmetric matrix `P`: the trace of `A⁻¹ P B⁻¹ P` is at least the sum of the
    squares of the entries of `P` over `Λ ^ 2`. -/
theorem trace_inv_mul_inv_mul_ge {I : Type*} [Fintype I] [DecidableEq I] {A B P : Matrix I I ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hP : P.IsSymm) {c Λ : ℝ} (hc : 0 < c)
    (hAco : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (A.mulVec v))
    (hBco : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (B.mulVec v))
    (hAle : ∀ v : I → ℝ, dotProduct v (A.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hBle : ∀ v : I → ℝ, dotProduct v (B.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2) :
    (∑ i, ∑ j, (P i j) ^ 2) / Λ ^ 2 ≤ Matrix.trace (A⁻¹ * P * B⁻¹ * P) := by
  obtain ⟨U, a, hUtU, hUUt, -, ha_pos, hA_diag, hA_inv, -, -⟩ :=
    spectral_inv_and_invSqrt_ecwh A hA hc hAco
  obtain ⟨V, b, hVtV, hVVt, -, hb_pos, hB_diag, hB_inv, -, -⟩ :=
    spectral_inv_and_invSqrt_ecwh B hB hc hBco
  have ha_le : ∀ i, a i ≤ Λ := eigen_le_of_form_le hUtU a fun v ↦ by
    rw [← hA_diag]
    exact hAle v
  have hb_le : ∀ i, b i ≤ Λ := eigen_le_of_form_le hVtV b fun v ↦ by
    rw [← hB_diag]
    exact hBle v
  have hcyc : Matrix.trace (A⁻¹ * P * B⁻¹ * P) =
      Matrix.trace (Matrix.diagonal (fun i ↦ (a i)⁻¹) * (Uᵀ * P * V) *
        Matrix.diagonal (fun i ↦ (b i)⁻¹) * (Uᵀ * P * V)ᵀ) := by
    rw [hA_inv, hB_inv]
    calc Matrix.trace (U * Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ * P *
            (V * Matrix.diagonal (fun i ↦ (b i)⁻¹) * Vᵀ) * P)
        = Matrix.trace (U * (Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ * P * V *
            Matrix.diagonal (fun i ↦ (b i)⁻¹) * Vᵀ * P)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal (fun i ↦ (a i)⁻¹) * Uᵀ * P * V *
            Matrix.diagonal (fun i ↦ (b i)⁻¹) * Vᵀ * P * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal (fun i ↦ (a i)⁻¹) * (Uᵀ * P * V) *
            Matrix.diagonal (fun i ↦ (b i)⁻¹) * (Uᵀ * P * V)ᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
          simp only [Matrix.mul_assoc]
  have hentry : Matrix.trace (Matrix.diagonal (fun i ↦ (a i)⁻¹) * (Uᵀ * P * V) *
        Matrix.diagonal (fun i ↦ (b i)⁻¹) * (Uᵀ * P * V)ᵀ) =
      ∑ i, ∑ j, (a i)⁻¹ * (b j)⁻¹ * ((Uᵀ * P * V) i j) ^ 2 := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  rw [hcyc, hentry, ← sum_sq_orthogonal hUUt hVVt P, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hΛ : 0 < Λ := lt_of_lt_of_le (ha_pos i) (ha_le i)
  have h1 : 1 / Λ ≤ (a i)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (ha_pos i) (ha_le i)
  have h2 : 1 / Λ ≤ (b j)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (hb_pos j) (hb_le j)
  calc ((Uᵀ * P * V) i j) ^ 2 / Λ ^ 2
      = 1 / Λ * (1 / Λ) * ((Uᵀ * P * V) i j) ^ 2 := by ring
    _ ≤ (a i)⁻¹ * (b j)⁻¹ * ((Uᵀ * P * V) i j) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (div_nonneg zero_le_one hΛ.le) (inv_nonneg.mpr (ha_pos i).le))
          (sq_nonneg _)

/-- The form of `H + t • P` is the mean, with the weights `1 - t` and `t`, of the forms of `H`
    and of `H + P`. -/
theorem form_add_smul {I : Type*} [Fintype I] (H P : Matrix I I ℝ) (t : ℝ) (v : I → ℝ) :
    dotProduct v ((H + t • P).mulVec v) =
      (1 - t) * dotProduct v (H.mulVec v) + t * dotProduct v ((H + P).mulVec v) := by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  ring

/-- A lower bound of the forms of `H` and of `H + P` is a lower bound of the form of
    `H + t • P`, `0 ≤ t ≤ 1`. -/
theorem coercive_add_smul {I : Type*} [Fintype I] {H P : Matrix I I ℝ} {c : ℝ}
    (hco₀ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (hco₁ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((H + P).mulVec v))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : I → ℝ) :
    c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((H + t • P).mulVec v) := by
  rw [form_add_smul]
  have h0 := mul_le_mul_of_nonneg_left (hco₀ v) (sub_nonneg.mpr ht1)
  have h1 := mul_le_mul_of_nonneg_left (hco₁ v) ht0
  linarith

/-- An upper bound of the forms of `H` and of `H + P` is an upper bound of the form of
    `H + t • P`, `0 ≤ t ≤ 1`. -/
theorem form_add_smul_le {I : Type*} [Fintype I] {H P : Matrix I I ℝ} {Λ : ℝ}
    (hle₀ : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : I → ℝ, dotProduct v ((H + P).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (v : I → ℝ) :
    dotProduct v ((H + t • P).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2 := by
  rw [form_add_smul]
  have h0 := mul_le_mul_of_nonneg_left (hle₀ v) (sub_nonneg.mpr ht1)
  have h1 := mul_le_mul_of_nonneg_left (hle₁ v) ht0
  linarith

/-- The trace of `(H + s • P)⁻¹ P` is the trace of `H⁻¹ P` less `s` times the trace of
    `(H + s • P)⁻¹ P H⁻¹ P`. -/
theorem trace_inv_add_smul_mul {I : Type*} [Fintype I] [DecidableEq I] {H P : Matrix I I ℝ}
    (s : ℝ) (hH : IsUnit H.det) (hC : IsUnit (H + s • P).det) :
    Matrix.trace ((H + s • P)⁻¹ * P) =
      Matrix.trace (H⁻¹ * P) - s * Matrix.trace ((H + s • P)⁻¹ * P * H⁻¹ * P) := by
  have h1 : (H + s • P)⁻¹ * (H + s • P) = 1 := Matrix.nonsing_inv_mul _ hC
  have h2 : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ hH
  have h3 : (H + s • P)⁻¹ * H = 1 - s • ((H + s • P)⁻¹ * P) := by
    rw [Matrix.mul_add, Matrix.mul_smul] at h1
    exact eq_sub_of_add_eq h1
  have hres : (H + s • P)⁻¹ = H⁻¹ - s • ((H + s • P)⁻¹ * P * H⁻¹) := by
    calc (H + s • P)⁻¹ = (H + s • P)⁻¹ * (H * H⁻¹) := by rw [h2, Matrix.mul_one]
      _ = (H + s • P)⁻¹ * H * H⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (1 - s • ((H + s • P)⁻¹ * P)) * H⁻¹ := by rw [h3]
      _ = H⁻¹ - s • ((H + s • P)⁻¹ * P * H⁻¹) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  calc Matrix.trace ((H + s • P)⁻¹ * P)
      = Matrix.trace ((H⁻¹ - s • ((H + s • P)⁻¹ * P * H⁻¹)) * P) := by rw [← hres]
    _ = Matrix.trace (H⁻¹ * P) - s * Matrix.trace ((H + s • P)⁻¹ * P * H⁻¹ * P) := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- One step along the segment from `H` to `H + P`: for `0 ≤ s ≤ t ≤ 1`, the logarithm of the
    determinant rises from `s` to `t` by at most `(t - s) (Tr (H⁻¹ P) - s ‖P‖² / Λ²)`. -/
theorem logDet_step_le {I : Type*} [Fintype I] [DecidableEq I] {H P : Matrix I I ℝ}
    (hH : H.IsSymm) (hP : P.IsSymm) {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (hco₁ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((H + P).mulVec v))
    (hle₀ : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : I → ℝ, dotProduct v ((H + P).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    Real.log (H + t • P).det - Real.log (H + s • P).det ≤
      (t - s) * (Matrix.trace (H⁻¹ * P) - s * ((∑ i, ∑ j, (P i j) ^ 2) / Λ ^ 2)) := by
  have hs1 : s ≤ 1 := hst.trans ht1
  have ht0 : 0 ≤ t := hs0.trans hst
  have hCs : (H + s • P).IsSymm := hH.add (hP.smul s)
  have hCt : (H + t • P).IsSymm := hH.add (hP.smul t)
  obtain ⟨hdet_s, -, hfirst⟩ := posDef_logDet_le_trace_sub_ecwh (H + s • P) (H + t • P) hCs hCt
    hc hc (coercive_add_smul hco₀ hco₁ hs0 hs1) (coercive_add_smul hco₀ hco₁ ht0 ht1)
  obtain ⟨hdet_0, -, -⟩ := posDef_logDet_le_trace_sub_ecwh H H hH hH hc hc hco₀ hco₀
  have hdiff : (H + t • P) - (H + s • P) = (t - s) • P := by
    rw [sub_smul]
    abel
  rw [hdiff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hfirst
  have hres := trace_inv_add_smul_mul (H := H) (P := P) s
    (isUnit_iff_ne_zero.mpr hdet_0.ne') (isUnit_iff_ne_zero.mpr hdet_s.ne')
  have htr := trace_inv_mul_inv_mul_ge hCs hH hP hc (coercive_add_smul hco₀ hco₁ hs0 hs1) hco₀
    (form_add_smul_le hle₀ hle₁ hs0 hs1) hle₀
  have hmain : Matrix.trace ((H + s • P)⁻¹ * P) ≤
      Matrix.trace (H⁻¹ * P) - s * ((∑ i, ∑ j, (P i j) ^ 2) / Λ ^ 2) := by
    rw [hres]
    have hmul := mul_le_mul_of_nonneg_left htr hs0
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain (sub_nonneg.mpr hst)
  linarith

/-- A sum of steps along a segment cut in `n` equal parts. -/
theorem path_sum_le {φ : ℝ → ℝ} {τ K : ℝ} {n : ℕ}
    (hstep : ∀ k : ℕ, k < n → φ (((k : ℝ) + 1) / n) - φ ((k : ℝ) / n) ≤
      1 / (n : ℝ) * (τ - (k : ℝ) / n * K)) :
    ∀ k : ℕ, k ≤ n → φ ((k : ℝ) / n) - φ 0 ≤
      (k : ℝ) / n * τ - K * ((k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have h1 := hstep k (Nat.lt_of_succ_le hk)
    have h2 := ih (Nat.le_of_succ_le hk)
    have key : 1 / (n : ℝ) * (τ - (k : ℝ) / n * K) +
        ((k : ℝ) / n * τ - K * ((k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) ^ 2))) =
        ((k : ℝ) + 1) / n * τ -
          K * (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) / (2 * (n : ℝ) ^ 2)) := by
      ring
    push_cast
    linarith

/-- **The second-order bound of the logarithm of a determinant.** For symmetric matrices `H` and
    `P` such that the forms of `H` and of `H + P` lie between `c > 0` and `Λ` times the sum of the
    squares: half the rise of the logarithm of the determinant from `H` to `H + P` is at most
    half the trace of `H⁻¹ P` less the sum of the squares of the entries of `P` over `4 Λ ^ 2`. -/
theorem logDet_add_le_trace_sub_sq {I : Type*} [Fintype I] [DecidableEq I] {H P : Matrix I I ℝ}
    (hH : H.IsSymm) (hP : P.IsSymm) {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (H.mulVec v))
    (hco₁ : ∀ v : I → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((H + P).mulVec v))
    (hle₀ : ∀ v : I → ℝ, dotProduct v (H.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : I → ℝ, dotProduct v ((H + P).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2) :
    (1 / 2 : ℝ) * (Real.log (H + P).det - Real.log H.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (H⁻¹ * P) - (∑ i, ∑ j, (P i j) ^ 2) / (4 * Λ ^ 2) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∑ i, ∑ j, (P i j) ^ 2) / Λ ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Matrix.trace (H⁻¹ * P) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (sq_nonneg _)
  have hbound : ∀ n : ℕ, 0 < n →
      Real.log (H + P).det - Real.log H.det ≤ τ - K * (1 / 2 - 1 / (2 * (n : ℝ))) := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
    have h := path_sum_le (φ := fun t ↦ Real.log (H + t • P).det) (τ := τ) (K := K) (n := n)
      (fun k hk ↦ by
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        have hs0 : (0 : ℝ) ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn'.le
        have hst : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
          div_le_div_of_nonneg_right (by linarith) hn'.le
        have ht1 : ((k : ℝ) + 1) / n ≤ 1 := (div_le_one hn').mpr hk'
        have hstep := logDet_step_le hH hP hc hco₀ hco₁ hle₀ hle₁ hs0 hst ht1
        have hsub : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by ring
        rw [hsub, ← hτ, ← hK] at hstep
        exact hstep) n le_rfl
    simp only [zero_smul, add_zero, div_self hn0, one_smul] at h
    have hfrac : (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) = 1 / 2 - 1 / (2 * (n : ℝ)) := by
      rw [eq_sub_iff_add_eq, div_add_div _ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0))
        (mul_ne_zero two_ne_zero hn0),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0))
          (mul_ne_zero two_ne_zero hn0)) two_ne_zero]
      ring
    rw [hfrac] at h
    linarith
  have hfinal : Real.log (H + P).det - Real.log H.det ≤ τ - K / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.log (H + P).det - Real.log H.det - (τ - K / 2) :=
      ⟨_, rfl⟩
    have hXpos : 0 < X := by
      rw [hX]
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * X))
    have h2X : (0 : ℝ) < 2 * X := by linarith
    have hn' : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hK0 h2X.le) hn
    have hn0 : 0 < n := by exact_mod_cast hn'
    have h2n : (0 : ℝ) < 2 * n := by linarith
    have hKn : K < n * (2 * X) := (div_lt_iff₀ h2X).mp hn
    have h1 : K * (1 / (2 * (n : ℝ))) < X := by
      rw [mul_one_div]
      exact (div_lt_iff₀ h2n).mpr (by linarith)
    have hb := hbound n hn0
    linarith
  rw [hτ, hK] at hfinal
  have h4 : (∑ i, ∑ j, (P i j) ^ 2) / (4 * Λ ^ 2) = (∑ i, ∑ j, (P i j) ^ 2) / Λ ^ 2 / 4 := by
    ring
  rw [h4]
  linarith

/-- **The paramagnetic channel under the determinant.** On a torus with every period at least
    `3`, for every field of unitary `d × d` matrices on the links, every frame of generators and
    every symmetric matrix `B` such that the forms of `B` and of `B` plus the paramagnetic matrix
    lie between `c > 0` and `Λ` times the sum of the squares: half the rise of the logarithm of
    the determinant, from `B` to `B` plus the paramagnetic matrix, is at most half the trace of
    `B⁻¹` times the paramagnetic matrix, less `3 d / (2 Λ ^ 2)` times the sum, over the
    plaquettes, of the square of the norm of the traceless part of the skew-Hermitian part of the
    holonomy of the plaquette. -/
theorem wilsonHessMatPara_logDet_le [NeZero d] [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    {B : Matrix (Link4D N × Fin m) (Link4D N × Fin m) ℝ} (hB : B.IsSymm)
    {c Λ : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : Link4D N × Fin m → ℝ, c * (∑ i, (v i) ^ 2) ≤ dotProduct v (B.mulVec v))
    (hco₁ : ∀ v : Link4D N × Fin m → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ dotProduct v ((B + wilsonHessMatPara U T).mulVec v))
    (hle₀ : ∀ v : Link4D N × Fin m → ℝ, dotProduct v (B.mulVec v) ≤ Λ * ∑ i, (v i) ^ 2)
    (hle₁ : ∀ v : Link4D N × Fin m → ℝ,
      dotProduct v ((B + wilsonHessMatPara U T).mulVec v) ≤ Λ * ∑ i, (v i) ^ 2) :
    (1 / 2 : ℝ) * (Real.log (B + wilsonHessMatPara U T).det - Real.log B.det) ≤
      (1 / 2 : ℝ) * Matrix.trace (B⁻¹ * wilsonHessMatPara U T) -
        3 * (d : ℝ) / (2 * Λ ^ 2) *
          ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
  have hPsymm : (wilsonHessMatPara U T).IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    change ∑ p, wilsonPlaqBilinPara U p (basisLinkSkewField T j) (basisLinkSkewField T i) =
      ∑ p, wilsonPlaqBilinPara U p (basisLinkSkewField T i) (basisLinkSkewField T j)
    exact Finset.sum_congr rfl fun p _ ↦ wilsonPlaqBilinPara_comm U p _ _
  have h := logDet_add_le_trace_sub_sq hB hPsymm hc hco₀ hco₁ hle₀ hle₁
  rw [wilsonHessMatPara_sq_sum hN hT U] at h
  have h4 : 6 * (d : ℝ) * (∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p)) /
      (4 * Λ ^ 2) = 3 * (d : ℝ) / (2 * Λ ^ 2) *
        ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
    ring
  rw [h4] at h
  exact h

/-! #### The first order of the total deficit against the paramagnetic channel -/

/-- The other direction of a plaquette of the directions `μ`, `ν`, seen from its link at the
    position `a`. -/
def otherDir (μ ν a : Fin 4) : Fin 4 := if a = 0 ∨ a = 2 then ν else μ

/-- The direction of a link of a plaquette, the other direction of the plaquette, and whether
    the link stands at one of the positions `1`, `2`, give the plane of the plaquette and the
    position of the link. -/
theorem position_of_key : ∀ μ ν α β : Fin 4, μ < ν → α < β → ∀ a b : Fin 4,
    linkDir μ ν a = linkDir α β b → otherDir μ ν a = otherDir α β b →
    (a = 1 ∨ a = 2 ↔ b = 1 ∨ b = 2) → μ = α ∧ ν = β ∧ a = b := by
  decide +kernel

/-- The other direction of a plaquette is not the direction of the link. -/
theorem otherDir_ne_linkDir : ∀ μ ν : Fin 4, μ < ν → ∀ a : Fin 4,
    otherDir μ ν a ≠ linkDir μ ν a := by
  decide

/-- A link is the link of at most six pairs of a plaquette and a position. -/
theorem card_plaqLink_fibre_le [∀ μ, NeZero (N μ)] (e : Link4D N) :
    (Finset.univ.filter fun q : Plaquette4D N × Fin 4 ↦ plaqLink q.1 q.2 = e).card ≤ 6 := by
  have hcard : ∀ μ : Fin 4,
      (Finset.univ.filter fun ob : Fin 4 × Bool ↦ ob.1 ≠ μ).card = 6 := by decide
  rw [← hcard e.2]
  refine Finset.card_le_card_of_injOn
    (fun q ↦ (otherDir q.1.2.1.1 q.1.2.1.2 q.2, decide (q.2 = 1 ∨ q.2 = 2))) ?_ ?_
  · intro q hq
    have hq' : plaqLink q.1 q.2 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    obtain ⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, k⟩ := q
    intro h
    exact otherDir_ne_linkDir μ ν hlt k (h.trans (congrArg Prod.snd hq').symm)
  · intro q hq q' hq' hff
    have h1 : plaqLink q.1 q.2 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    have h2 : plaqLink q'.1 q'.2 = e := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
    obtain ⟨⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩, a⟩ := q
    obtain ⟨⟨y, ⟨⟨α, β⟩, hlt'⟩⟩, b⟩ := q'
    have hlink : plaqLink (⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ : Plaquette4D N) a =
        plaqLink (⟨y, ⟨⟨α, β⟩, hlt'⟩⟩ : Plaquette4D N) b := h1.trans h2.symm
    have hdir : linkDir μ ν a = linkDir α β b := congrArg Prod.snd hlink
    have hoth : otherDir μ ν a = otherDir α β b := congrArg Prod.fst hff
    have hbit : (a = 1 ∨ a = 2 ↔ b = 1 ∨ b = 2) :=
      decide_eq_decide.mp (congrArg Prod.snd hff)
    obtain ⟨rfl, rfl, rfl⟩ := position_of_key μ ν α β hlt hlt' a b hdir hoth hbit
    have hxy : x = y := funext fun κ ↦
      add_right_cancel (congrFun (congrArg Prod.fst hlink) κ)
    subst hxy
    rfl

/-- The square of a sum over the pairs of a plaquette and a position that have a given link is
    at most six times the sum of the squares. -/
theorem sq_sum_fibre_le [∀ μ, NeZero (N μ)] (e : Link4D N)
    (g : Plaquette4D N × Fin 4 → ℝ) :
    (∑ q : Plaquette4D N × Fin 4, if plaqLink q.1 q.2 = e then g q else 0) ^ 2 ≤
      6 * ∑ q : Plaquette4D N × Fin 4, if plaqLink q.1 q.2 = e then (g q) ^ 2 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter fun q : Plaquette4D N × Fin 4 ↦ plaqLink q.1 q.2 = e)
    (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hc : (((Finset.univ.filter fun q : Plaquette4D N × Fin 4 ↦
      plaqLink q.1 q.2 = e).card : ℕ) : ℝ) ≤ 6 := by
    exact_mod_cast card_plaqLink_fibre_le e
  exact h.trans (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun q _ ↦ sq_nonneg _))

/-- A sum over the links, the generators and the pairs of a plaquette and a position, of a term
    that stands only where the pair has the link, is the sum over the pairs and the generators. -/
theorem sum_fibre [∀ μ, NeZero (N μ)] (A : Plaquette4D N × Fin 4 → Fin m → ℝ) :
    ∑ e : Link4D N, ∑ c, ∑ q : Plaquette4D N × Fin 4,
      (if plaqLink q.1 q.2 = e then A q c else 0) = ∑ q, ∑ c, A q c := by
  rw [Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- In a frame, the squares of the products of the members with a traceless skew-Hermitian
    matrix `B` sum to `⟨B, B⟩`. -/
theorem frame_parseval {X : Fin m → Matrix (Fin d) (Fin d) ℂ} (hX : ColorFrame X)
    {B : Matrix (Fin d) (Fin d) ℂ} (hs : Bᴴ = -B) (ht : trace B = 0) :
    ∑ c, (frobInner (X c) B) ^ 2 = frobInner B B := by
  have h1 := parseval_tr hX B B ht
  have h2 : ∀ c, trace (X c * B) = -((frobInner (X c) B : ℝ) : ℂ) := fun c ↦ by
    rw [tr_skew (hX.skew c) hs, neg_neg]
  have h3 : ((frobInner B B : ℝ) : ℂ) = -trace (B * B) := tr_skew hs hs
  simp_rw [h2] at h1
  rw [← h3] at h1
  have h4 : ((∑ c, (frobInner (X c) B) ^ 2 : ℝ) : ℂ) = ((frobInner B B : ℝ) : ℂ) := by
    rw [← h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Complex.ofReal_pow]
    ring
  exact_mod_cast h4

/-- The traceless part of the skew-Hermitian part of the holonomy of a plaquette is
    skew-Hermitian. -/
theorem plaqForce_skew (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    (plaqForce U p)ᴴ = -plaqForce U p := by
  have hS : (unitarySinPart (plaquetteHolonomy4D U p).1)ᴴ =
      -unitarySinPart (plaquetteHolonomy4D U p).1 := unitarySinPart_isSkew _
  have hz : star (trace (unitarySinPart (plaquetteHolonomy4D U p).1) / (d : ℂ)) =
      -(trace (unitarySinPart (plaquetteHolonomy4D U p).1) / (d : ℂ)) := by
    have h1 : star (trace (unitarySinPart (plaquetteHolonomy4D U p).1)) =
        -trace (unitarySinPart (plaquetteHolonomy4D U p).1) := by
      rw [← Matrix.trace_conjTranspose, hS, Matrix.trace_neg]
    rw [star_div₀, h1, neg_div]
    congr 1
    simp
  unfold plaqForce
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS, hz,
    neg_smul, neg_sub']

/-- The traceless part of the skew-Hermitian part of the holonomy of a plaquette has trace
    zero. -/
theorem plaqForce_trace [NeZero d] (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) : trace (plaqForce U p) = 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold plaqForce
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hd, sub_self]

/-- Against a traceless skew-Hermitian matrix, the skew-Hermitian part of the holonomy of a
    plaquette and its traceless part have the same product. -/
theorem frobInner_sinPart_eq_plaqForce {X : Matrix (Fin d) (Fin d) ℂ} (hXs : Xᴴ = -X)
    (hXt : trace X = 0) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (p : Plaquette4D N) :
    frobInner X (unitarySinPart (plaquetteHolonomy4D U p).1) = frobInner X (plaqForce U p) := by
  have h0 : frobInner X ((trace (unitarySinPart (plaquetteHolonomy4D U p).1) / (d : ℂ)) •
      (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hXs, Matrix.trace_neg, hXt,
      neg_zero, smul_zero, Complex.zero_re]
  unfold plaqForce
  rw [frobInner_sub_right, h0, sub_zero]

/-- The first order of the total deficit of the box in the direction of one generator at one
    link: the sum, over the plaquettes, of `⟨C_p, S_p⟩`. -/
def wilsonGrad [∀ μ, NeZero (N μ)] (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (i : Link4D N × Fin m) : ℝ :=
  ∑ p : Plaquette4D N, frobInner (plaqCovCurlExact U (basisLinkSkewField T i) p)
    (unitarySinPart (plaquetteHolonomy4D U p).1)

/-- The first order of the total deficit is the derivative, at `0`, of the total deficit along
    the further turn of one generator at one link. -/
theorem hasDerivAt_totalDeficit [∀ μ, NeZero (N μ)]
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i : Link4D N × Fin m)
    (hX : ∀ e, (basisLinkSkewField T i e)ᴴ = -basisLinkSkewField T i e) :
    HasDerivAt (fun t ↦ ∑ p : Plaquette4D N,
        wilsonPlaqDeficitCurve U (basisLinkSkewField T i) hX p t) (wilsonGrad U T i) 0 := by
  unfold wilsonGrad
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h := wilsonPlaqDeficit_hasDerivAt_first_and_second_exact U (basisLinkSkewField T i) hX p
  rw [← h.2.1]
  exact h.1 0

/-- **The first order of the total deficit against the mismatch of the plaquettes.** For every
    torus, every field of unitary `d × d` matrices on the links and every frame of generators:
    the sum of the squares of the first order of the total deficit, over the links and the
    generators, is at most `24` times the sum, over the plaquettes, of the square of the norm of
    the traceless part of the skew-Hermitian part of the holonomy of the plaquette. -/
theorem wilsonGrad_sq_sum_le [NeZero d] [∀ μ, NeZero (N μ)]
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ i, (wilsonGrad U T i) ^ 2 ≤
      24 * ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
  have hgrad : ∀ (e : Link4D N) (c : Fin m), wilsonGrad U T (e, c) =
      ∑ q : Plaquette4D N × Fin 4, if plaqLink q.1 q.2 = e then
        frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1) else 0 := by
    intro e c
    unfold wilsonGrad
    refine Eq.trans ?_ (Fintype.sum_prod_type (fun q : Plaquette4D N × Fin 4 ↦
      if plaqLink q.1 q.2 = e then
        frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1) else 0)).symm
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcurl : plaqCovCurlExact U (basisLinkSkewField T (e, c)) p =
        ∑ k : Fin 4, if plaqLink p k = e then plaqFrame U T p k c else 0 := by
      unfold plaqCovCurlExact
      simp only [transported_basis, Fin.sum_univ_four]
    rw [hcurl, frobInner_sum_left_ecwh]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change frobInner (if plaqLink p k = e then plaqFrame U T p k c else 0) _ =
      if plaqLink p k = e then frobInner (plaqFrame U T p k c) (plaqForce U p) else 0
    by_cases hk : plaqLink p k = e
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact frobInner_sinPart_eq_plaqForce ((plaqFrame_colorFrame hT U p k).skew c)
        ((plaqFrame_colorFrame hT U p k).traceless c) U p
    · rw [ite_eq_right hk, ite_eq_right hk, frobInner_zero_left]
  have hpars : ∀ (p : Plaquette4D N) (k : Fin 4),
      ∑ c, (frobInner (plaqFrame U T p k c) (plaqForce U p)) ^ 2 =
        frobInner (plaqForce U p) (plaqForce U p) := fun p k ↦
    frame_parseval (plaqFrame_colorFrame hT U p k) (plaqForce_skew U p) (plaqForce_trace U p)
  have hfib := sum_fibre (N := N) (m := m)
    (fun q c ↦ (frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1)) ^ 2)
  beta_reduce at hfib
  calc ∑ i, (wilsonGrad U T i) ^ 2
      = ∑ e, ∑ c, (∑ q : Plaquette4D N × Fin 4, if plaqLink q.1 q.2 = e then
          frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1) else 0) ^ 2 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hgrad e c]
    _ ≤ ∑ e, ∑ c, 6 * ∑ q : Plaquette4D N × Fin 4, if plaqLink q.1 q.2 = e then
          (frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1)) ^ 2 else 0 :=
        Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun c _ ↦ sq_sum_fibre_le e _
    _ = 6 * ∑ q : Plaquette4D N × Fin 4, ∑ c,
          (frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1)) ^ 2 := by
        rw [← hfib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 24 * ∑ p : Plaquette4D N, frobInner (plaqForce U p) (plaqForce U p) := by
        rw [Fintype.sum_prod_type (fun q : Plaquette4D N × Fin 4 ↦
          ∑ c, (frobInner (plaqFrame U T q.1 q.2 c) (plaqForce U q.1)) ^ 2)]
        simp only [hpars, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        rw [← Finset.mul_sum]
        ring

/-- **The paramagnetic matrix is at least as large as the first order.** On a torus with every
    period at least `3`, for every field of unitary `d × d` matrices on the links and every frame
    of generators: `d` times the sum of the squares of the first order of the total deficit is
    at most `4` times the sum of the squares of the entries of the paramagnetic matrix. -/
theorem wilsonGrad_sq_sum_le_para [NeZero d] [∀ μ, NeZero (N μ)] (hN : ∀ μ, 3 ≤ N μ)
    {T : Fin m → Matrix (Fin d) (Fin d) ℂ} (hT : ColorFrame T)
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ) :
    (d : ℝ) * ∑ i, (wilsonGrad U T i) ^ 2 ≤
      4 * ∑ i, ∑ j, (wilsonHessMatPara U T i j) ^ 2 := by
  rw [wilsonHessMatPara_sq_sum hN hT U]
  have h := mul_le_mul_of_nonneg_left (wilsonGrad_sq_sum_le hT U)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  linarith

end
end Aperanton.ParamagneticWholeField
