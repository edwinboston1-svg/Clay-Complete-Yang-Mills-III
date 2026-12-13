/-
Copyright (c) 2026 III Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

CLAIM Z — Exact Full-Zone 64-Link `{0,1}^4` Fluctuation Coercivity & Stakes `Z1–Z4`
(`Aperanton/ClaimZFullZoneSecular.lean`).
Complete constructive Lean 4 kernel proof (0 unproved goals, 0 custom postulates, 0 VM evaluations).
-/
import Aperanton.MassGapChain

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open scoped BigOperators ComplexConjugate

namespace Aperanton.ClaimZ

noncomputable section

/-! ## Section 1. Position-Space `{0,1}^d` Fluctuation Operator & Unitary Walsh–Bloch Reduction -/

/-- Fine cell hypercube `{0,1}^d` represented as `Fin d → Bool` (`2^d` sites). -/
abbrev ParityCube (d : ℕ) := Fin d → Bool

/-- Origin site `0 = (false, ..., false)` of `{0,1}^d`. -/
def zeroCube (d : ℕ) : ParityCube d := fun _ ↦ false

/-- Neighbor `x ⊕ e_μ` obtained by flipping bit `μ` on `{0,1}^d`. -/
def flipCube {d : ℕ} (x : ParityCube d) (μ : Fin d) : ParityCube d :=
  Function.update x μ (!x μ)

/-- Complex link gauge fluctuation `A_μ(x) ∈ ℂ` on `{0,1}^d` (`d * 2^d` complex links; `64` at `d = 4`). -/
abbrev ComplexLinkField (d : ℕ) := ParityCube d → Fin d → ℂ

/-- Real Walsh–Bloch fluctuation field `B_μ(s) ∈ ℝ` on `{0,1}^d`. -/
abbrev RealWalshField (d : ℕ) := ParityCube d → Fin d → ℝ

/-- Squared `ℓ^2` norm of a complex link field on `{0,1}^d`. -/
def posNormSq (d : ℕ) (A : ComplexLinkField d) : ℝ :=
  ∑ x : ParityCube d, ∑ μ : Fin d, Complex.normSq (A x μ)

/-- Twisted plaquette curl `(∂_{q,μ} A_ν - ∂_{q,ν} A_μ)(x)` on `{0,1}^d`, carrying Bloch phase
    `e^{i q_μ}` on links exiting bit `x_μ = true`. -/
def posPlaquetteCurl (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d)
    (x : ParityCube d) (μ ν : Fin d) : ℂ :=
  ((if x μ then Complex.exp (Complex.I * (q μ : ℂ)) else 1) * A (flipCube x μ) ν - A x ν) -
  ((if x ν then Complex.exp (Complex.I * (q ν : ℂ)) else 1) * A (flipCube x ν) μ - A x μ)

/-- Exact position-space fluctuation curl quadratic form `H^{(d)}(q)[A]` summing `|F_{μ,ν}(x)|^2`
    over all `d(d-1)/2 * 2^d` unoriented plaquettes (`96` plaquettes at `d = 4`). -/
def posCurlEnergy (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : ParityCube d, ∑ μ : Fin d, ∑ ν : Fin d,
    Complex.normSq (posPlaquetteCurl d q A x μ ν)

/-- Coarse wire constraint `(W)`: `A_μ(0) + A_μ(e_μ) = 0` for each `μ = 0..d-1`. -/
def posWireConstraint (d : ℕ) (A : ComplexLinkField d) : Prop :=
  ∀ μ : Fin d, A (zeroCube d) μ + A (flipCube (zeroCube d) μ) μ = 0

/-- Twisted site divergence `(d_q^* A)(x) = ∑_μ [e^{-i q_μ 1_{x_μ=false}} A_μ(x ⊕ e_μ) - A_μ(x)]`. -/
def posSiteDiv (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) (x : ParityCube d) : ℂ :=
  ∑ μ : Fin d,
    ((if x μ then (1 : ℂ) else Complex.exp (-Complex.I * (q μ : ℂ))) * A (flipCube x μ) μ - A x μ)

/-- Non-origin divergence constraint `(D)`: `(d_q^* A)(x) = 0` at all `2^d - 1` sites `x ≠ 0`
    (`15` sites at `d = 4`). -/
def posDivConstraint (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) : Prop :=
  ∀ x : ParityCube d, x ≠ zeroCube d → posSiteDiv d q A x = 0

/-- Full constrained fluctuation subspace `K^{(d)}(q)` (`45` complex dimensions at `d = 4`). -/
def inPosFluctSubspace (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) : Prop :=
  posWireConstraint d A ∧ posDivConstraint d q A

/-- Half-quarter-angle Bloch sine `σ_μ(q) = 2 sin(q_μ / 4)`. -/
def blochSigma (θ : ℝ) : ℝ := 2 * Real.sin (θ / 4)

/-- Half-quarter-angle Bloch cosine `γ_μ(q) = 2 cos(q_μ / 4)`. -/
def blochGamma (θ : ℝ) : ℝ := 2 * Real.cos (θ / 4)

/-- Squared acoustic coordinate `x_μ(q) = σ_μ(q)^2 = 4 sin^2(q_μ / 4)`. -/
def blochX (θ : ℝ) : ℝ := (blochSigma θ) ^ 2

/-- Coarse Brillouin chord `p_μ(q) = 2 sin(q_μ / 2)`. -/
def blochChord (θ : ℝ) : ℝ := 2 * Real.sin (θ / 2)

/-- Real Walsh wavevector `z_μ(q, s) = σ_μ(q)` (`s_μ = false`) or `γ_μ(q)` (`s_μ = true`). -/
def walshZ {d : ℕ} (q : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) : ℝ :=
  if s μ then blochGamma (q μ) else blochSigma (q μ)

/-- Complementary Walsh wire weight `t_μ(q, s) = γ_μ(q)` (`s_μ = false`) or `σ_μ(q)` (`s_μ = true`). -/
def walshT {d : ℕ} (q : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) : ℝ :=
  if s μ then blochSigma (q μ) else blochGamma (q μ)

/-- Squared Walsh wavevector weight `w(q, s) = ∑_μ z_μ(q, s)^2`. -/
def walshW {d : ℕ} (q : Fin d → ℝ) (s : ParityCube d) : ℝ :=
  ∑ μ : Fin d, (walshZ q s μ) ^ 2

/-- Real Walsh squared norm `∑_s ∑_μ B_μ(s)^2`. -/
def walshNormSq (d : ℕ) (B : RealWalshField d) : ℝ :=
  ∑ s : ParityCube d, ∑ μ : Fin d, (B s μ) ^ 2

/-- Real Walsh curl energy `∑_s [w(s) ‖B(s)‖^2 - (z(s) · B(s))^2]`. -/
def walshCurlEnergy (d : ℕ) (q : Fin d → ℝ) (B : RealWalshField d) : ℝ :=
  ∑ s : ParityCube d,
    (walshW q s * (∑ μ : Fin d, (B s μ) ^ 2) - (∑ μ : Fin d, walshZ q s μ * B s μ) ^ 2)

/-- Real Walsh fluctuation constraints `(W_real)` and `(D_real)` with uniform divergence scalar `α`. -/
def inWalshFluctSubspace (d : ℕ) (q : Fin d → ℝ) (B : RealWalshField d) (α : ℝ) : Prop :=
  (∀ μ : Fin d, (∑ s : ParityCube d, walshT q s μ * B s μ) = 0) ∧
  (∀ s : ParityCube d, (∑ μ : Fin d, walshZ q s μ * B s μ) = α)

lemma bloch_trig_identities (θ : ℝ) :
    blochSigma θ ^ 2 + blochGamma θ ^ 2 = 4 ∧
    blochSigma θ * blochGamma θ = blochChord θ ∧
    blochChord θ ^ 2 = blochX θ * (4 - blochX θ) := by
  have hsc := Real.sin_sq_add_cos_sq (θ / 4)
  have h1 : blochSigma θ ^ 2 + blochGamma θ ^ 2 = 4 := by
    unfold blochSigma blochGamma
    linear_combination 4 * hsc
  have h2 : blochSigma θ * blochGamma θ = blochChord θ := by
    unfold blochSigma blochGamma blochChord
    have hd : θ / 2 = 2 * (θ / 4) := by ring
    rw [hd, Real.sin_two_mul]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  unfold blochX
  linear_combination (blochSigma θ) ^ 2 * h1

lemma walshZ_mul_walshT {d : ℕ} (q : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) :
    walshZ q s μ * walshT q s μ = blochChord (q μ) := by
  unfold walshZ walshT
  cases s μ
  · exact (bloch_trig_identities (q μ)).2.1
  · dsimp; rw [mul_comm]; exact (bloch_trig_identities (q μ)).2.1

/-- Lagrange–Binet 2-form identity in Walsh space:
    `(1/2) ∑_{μ,ν} (z_μ B_ν - z_ν B_μ)^2 = w(s) ∑_μ B_μ^2 - (∑_μ z_μ B_μ)^2` (`W = 0` Lagrange 1773). -/
lemma walsh_bivector_lagrange_identity {d : ℕ} (z b : Fin d → ℝ) :
    (1 / 2 : ℝ) * (∑ μ : Fin d, ∑ ν : Fin d, (z μ * b ν - z ν * b μ) ^ 2) =
      (∑ μ : Fin d, z μ ^ 2) * (∑ μ : Fin d, b μ ^ 2) - (∑ μ : Fin d, z μ * b μ) ^ 2 := by
  have hexp : ∀ μ ν : Fin d,
      (z μ * b ν - z ν * b μ) ^ 2 =
        z μ ^ 2 * b ν ^ 2 + z ν ^ 2 * b μ ^ 2 - 2 * ((z μ * b μ) * (z ν * b ν)) := by
    intro μ ν; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin d, ∑ y : Fin d, z x ^ 2 * b y ^ 2) =
      (∑ x : Fin d, z x ^ 2) * (∑ y : Fin d, b y ^ 2) := by
    rw [Finset.sum_mul_sum]
  have h2 : (∑ x : Fin d, ∑ y : Fin d, z y ^ 2 * b x ^ 2) =
      (∑ y : Fin d, z y ^ 2) * (∑ x : Fin d, b x ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have h3 : (∑ x : Fin d, ∑ y : Fin d, 2 * ((z x * b x) * (z y * b y))) =
      2 * (∑ x : Fin d, z x * b x) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [Finset.mul_sum]
  rw [h1, h2, h3]
  ring

/-- 1D twisted Walsh–Bloch character on `Bool`:
    `φ_θ(s, x) = (1/√2) e^{i (θ/2) x} (-1)^{s ∧ x}`. -/
def bitWalsh (θ : ℝ) (s x : Bool) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (if x then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) else 1) *
    (if s && x then (-1 : ℂ) else 1)

/-- `d`-dimensional twisted Walsh–Bloch basis `Ψ_q(s, x) = ∏_μ φ_{q_μ}(s_μ, x_μ)` on `{0,1}^d`. -/
def walshBasis (d : ℕ) (q : Fin d → ℝ) (s x : ParityCube d) : ℂ :=
  ∏ μ : Fin d, bitWalsh (q μ) (s μ) (x μ)

/-- Unit phase `e_μ(θ, b) = -e^{i θ/4}` (`b = true`) or `i e^{i θ/4}` (`b = false`) canceling
    all complex phases out of curl, divergence, and coarse-wire equations simultaneously. -/
def linkPhase (θ : ℝ) (b : Bool) : ℂ :=
  (if b then (-1 : ℂ) else Complex.I) * Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))

lemma conj_exp_I_mul_real (t : ℝ) :
    conj (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

lemma exp_neg_mul_exp_pos (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have hz : -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 := by ring
  rw [hz, Complex.exp_zero]

lemma conj_linkPhase_mul_self (θ : ℝ) (b : Bool) :
    conj (linkPhase θ b) * linkPhase θ b = 1 := by
  unfold linkPhase
  rw [map_mul, conj_exp_I_mul_real]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, map_neg, map_one, Complex.conj_I]
  · calc (-Complex.I * Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ))) *
          (Complex.I * Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)))
        = (-Complex.I * Complex.I) * (Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))) := by ring
      _ = 1 := by rw [exp_neg_mul_exp_pos]; simp
  · calc (-1 * Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ))) *
          (-1 * Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)))
        = Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)) := by ring
      _ = 1 := exp_neg_mul_exp_pos (θ / 4)

lemma inv_sqrt2_mul_self_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hs2_real : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
    linarith
  rw [← Complex.ofReal_mul, hs2_real]
  push_cast
  rfl

lemma bitWalsh_orthonormal (θ : ℝ) (s₁ s₂ : Bool) :
    (∑ x : Bool, conj (bitWalsh θ s₁ x) * bitWalsh θ s₂ x) = if s₁ = s₂ then 1 else 0 := by
  rw [Fintype.sum_bool]
  unfold bitWalsh
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc2 : c * c = (1 / 2 : ℂ) := inv_sqrt2_mul_self_complex
  have hc_conj : conj c = c := Complex.conj_ofReal _
  have hexp_conj : conj (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := conj_exp_I_mul_real (θ / 2)
  have hexp := exp_neg_mul_exp_pos (θ / 2)
  cases s₁ <;> cases s₂ <;>
    simp only [Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      map_mul, map_one, map_neg, hc_conj, hexp_conj]
  · linear_combination 2 * hc2 + (c * c) * hexp
  · linear_combination -(c * c) * hexp
  · linear_combination -(c * c) * hexp
  · linear_combination 2 * hc2 + (c * c) * hexp

lemma bitWalsh_dual_orthonormal (θ : ℝ) (x₁ x₂ : Bool) :
    (∑ s : Bool, conj (bitWalsh θ s x₁) * bitWalsh θ s x₂) = if x₁ = x₂ then 1 else 0 := by
  rw [Fintype.sum_bool]
  unfold bitWalsh
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc2 : c * c = (1 / 2 : ℂ) := inv_sqrt2_mul_self_complex
  have hc_conj : conj c = c := Complex.conj_ofReal _
  have hexp_conj : conj (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := conj_exp_I_mul_real (θ / 2)
  have hexp := exp_neg_mul_exp_pos (θ / 2)
  cases x₁ <;> cases x₂ <;>
    simp only [Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      map_mul, map_one, map_neg, hc_conj, hexp_conj]
  · linear_combination 2 * hc2
  · ring
  · ring
  · linear_combination 2 * hc2 + 2 * (c * c) * hexp

lemma walshBasis_orthonormal (d : ℕ) (q : Fin d → ℝ) (s₁ s₂ : ParityCube d) :
    (∑ x : ParityCube d, conj (walshBasis d q s₁ x) * walshBasis d q s₂ x) =
      if s₁ = s₂ then 1 else 0 := by
  unfold walshBasis
  have hprod : ∀ x : ParityCube d,
      conj (∏ μ : Fin d, bitWalsh (q μ) (s₁ μ) (x μ)) *
        (∏ μ : Fin d, bitWalsh (q μ) (s₂ μ) (x μ)) =
      ∏ μ : Fin d, (conj (bitWalsh (q μ) (s₁ μ) (x μ)) * bitWalsh (q μ) (s₂ μ) (x μ)) := by
    intro x
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun μ b ↦ conj (bitWalsh (q μ) (s₁ μ) b) * bitWalsh (q μ) (s₂ μ) b)]
  simp_rw [bitWalsh_orthonormal]
  by_cases h : s₁ = s₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ μ : Fin d, s₁ μ ≠ s₂ μ := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨μ₀, hμ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [hμ₀])

lemma walshBasis_dual_orthonormal (d : ℕ) (q : Fin d → ℝ) (x₁ x₂ : ParityCube d) :
    (∑ s : ParityCube d, conj (walshBasis d q s x₁) * walshBasis d q s x₂) =
      if x₁ = x₂ then 1 else 0 := by
  unfold walshBasis
  have hprod : ∀ s : ParityCube d,
      conj (∏ μ : Fin d, bitWalsh (q μ) (s μ) (x₁ μ)) *
        (∏ μ : Fin d, bitWalsh (q μ) (s μ) (x₂ μ)) =
      ∏ μ : Fin d, (conj (bitWalsh (q μ) (s μ) (x₁ μ)) * bitWalsh (q μ) (s μ) (x₂ μ)) := by
    intro s
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun μ b ↦ conj (bitWalsh (q μ) b (x₁ μ)) * bitWalsh (q μ) b (x₂ μ))]
  simp_rw [bitWalsh_dual_orthonormal]
  by_cases h : x₁ = x₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ μ : Fin d, x₁ μ ≠ x₂ μ := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hex with ⟨μ₀, hμ₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ μ₀) (by simp [hμ₀])

lemma blochGamma_complex_euler (θ : ℝ) :
    ((blochGamma θ : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)) +
      (Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)))⁻¹ := by
  unfold blochGamma
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg]
  have h1 : ((θ / 4 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 4 : ℝ) : ℂ) := mul_comm _ _
  have h2 : -((θ / 4 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 4 : ℝ) : ℂ)) := by ring
  rw [h1, h2]
  ring

lemma blochSigma_complex_euler (θ : ℝ) :
    ((blochSigma θ : ℝ) : ℂ) =
      -Complex.I * (Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)) -
      (Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)))⁻¹) := by
  unfold blochSigma
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg]
  have h1 : ((θ / 4 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 4 : ℝ) : ℂ) := mul_comm _ _
  have h2 : -((θ / 4 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((θ / 4 : ℝ) : ℂ)) := by ring
  rw [h1, h2]
  ring

lemma bitWalsh_fwd_eigen (θ : ℝ) (b x : Bool) :
    (if x then Complex.exp (Complex.I * (θ : ℂ)) else 1) * bitWalsh θ b (!x) - bitWalsh θ b x =
      linkPhase θ b * ((if b then blochGamma θ else blochSigma θ : ℝ) : ℂ) * bitWalsh θ b x := by
  set u : ℂ := Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hu4 : Complex.exp (Complex.I * (θ : ℂ)) = u ^ 4 := by
    have h4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    rw [h4, ← hu2, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : ((blochGamma θ : ℝ) : ℂ) = u + u⁻¹ := blochGamma_complex_euler θ
  have hsin : ((blochSigma θ : ℝ) : ℂ) = -Complex.I * (u - u⁻¹) := blochSigma_complex_euler θ
  unfold bitWalsh linkPhase
  change (if x then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (if !x then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) else 1) *
        (if b && !x then (-1 : ℂ) else 1)) -
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (if x then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) else 1) *
        (if b && x then (-1 : ℂ) else 1)) =
      ((if b then (-1 : ℂ) else Complex.I) * u) *
        ((if b then blochGamma θ else blochSigma θ : ℝ) : ℂ) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (if x then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) else 1) *
        (if b && x then (-1 : ℂ) else 1))
  rw [hu2, hu4]
  cases b <;> cases x <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      ↓reduceIte, Bool.false_eq_true]
  · rw [hsin]; field_simp [hu]; ring_nf; simp only [Complex.I_sq]; ring
  · rw [hsin]; field_simp [hu]; ring_nf; simp only [Complex.I_sq]; ring
  · rw [hcos]; field_simp [hu]; ring
  · rw [hcos]; field_simp [hu]; ring

lemma bitWalsh_bwd_eigen (θ : ℝ) (b x : Bool) :
    (if x then (1 : ℂ) else Complex.exp (-Complex.I * (θ : ℂ))) * bitWalsh θ b (!x) - bitWalsh θ b x =
      conj (linkPhase θ b) * ((if b then blochGamma θ else blochSigma θ : ℝ) : ℂ) * bitWalsh θ b x := by
  set u : ℂ := Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hum4 : Complex.exp (-Complex.I * (θ : ℂ)) = (u ^ 4)⁻¹ := by
    have h4 : u ^ 4 = Complex.exp (Complex.I * (θ : ℂ)) := by
      have h : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      rw [h, ← hu2, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h4, ← Complex.exp_neg]; congr 1; ring
  have hconj_u : conj (linkPhase θ b) = (if b then (-1 : ℂ) else -Complex.I) * u⁻¹ := by
    unfold linkPhase
    rw [map_mul, conj_exp_I_mul_real]
    have he : Complex.exp (-Complex.I * ((θ / 4 : ℝ) : ℂ)) = u⁻¹ := by
      dsimp [u]; rw [← Complex.exp_neg]; congr 1; ring
    rw [he]
    cases b <;> simp
  have hcos : ((blochGamma θ : ℝ) : ℂ) = u + u⁻¹ := blochGamma_complex_euler θ
  have hsin : ((blochSigma θ : ℝ) : ℂ) = -Complex.I * (u - u⁻¹) := blochSigma_complex_euler θ
  rw [hconj_u, hum4]
  unfold bitWalsh
  rw [hu2]
  cases b <;> cases x <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      ↓reduceIte, Bool.false_eq_true]
  · rw [hsin]; field_simp [hu]; ring_nf; simp only [Complex.I_sq]; ring
  · rw [hsin]; field_simp [hu]; ring_nf; simp only [Complex.I_sq]; ring
  · rw [hcos]; field_simp [hu]; ring
  · rw [hcos]; field_simp [hu]; ring

lemma bitWalsh_wire_sum (θ : ℝ) (b : Bool) :
    (bitWalsh θ b false + bitWalsh θ b true) * linkPhase θ b =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) *
        ((if b then blochSigma θ else blochGamma θ : ℝ) : ℂ) := by
  set u : ℂ := Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have he : Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ)) = u := rfl
  have hu2 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : ((blochGamma θ : ℝ) : ℂ) = u + u⁻¹ := blochGamma_complex_euler θ
  have hsin : ((blochSigma θ : ℝ) : ℂ) = -Complex.I * (u - u⁻¹) := blochSigma_complex_euler θ
  unfold bitWalsh linkPhase
  rw [hu2, he]
  cases b <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
  · rw [hcos]; field_simp [hu]; ring
  · rw [hsin]; field_simp [hu]; ring_nf; simp only [Complex.I_sq]; ring

/-! ## Section 1b. `d`-Dimensional Plancherel Reduction & `2πℤ^d` Zone Periodicity -/

lemma walshBasis_flipCube_fwd (d : ℕ) (q : Fin d → ℝ) (s x : ParityCube d) (μ : Fin d) :
    (if x μ then Complex.exp (Complex.I * (q μ : ℂ)) else 1) * walshBasis d q s (flipCube x μ) -
      walshBasis d q s x =
      linkPhase (q μ) (s μ) * ((walshZ q s μ : ℝ) : ℂ) * walshBasis d q s x := by
  unfold walshBasis
  have hmem : μ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ μ
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ bitWalsh (q κ) (s κ) (flipCube x μ κ)) hmem]
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ bitWalsh (q κ) (s κ) (x κ)) hmem]
  have hflip_self : flipCube x μ μ = !(x μ) := by unfold flipCube; exact Function.update_self μ (!x μ) x
  have hflip_rest : (∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (flipCube x μ κ)) =
      ∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (x κ) := by
    refine Finset.prod_congr rfl (fun κ hκ ↦ ?_)
    have hne : κ ≠ μ := Finset.ne_of_mem_erase hκ
    unfold flipCube
    rw [Function.update_of_ne hne]
  rw [hflip_self, hflip_rest]
  set P : ℂ := ∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (x κ)
  have h1d := bitWalsh_fwd_eigen (q μ) (s μ) (x μ)
  have hz : (if s μ then blochGamma (q μ) else blochSigma (q μ)) = walshZ q s μ := rfl
  rw [hz] at h1d
  linear_combination P * h1d

lemma walshBasis_flipCube_bwd (d : ℕ) (q : Fin d → ℝ) (s x : ParityCube d) (μ : Fin d) :
    (if x μ then (1 : ℂ) else Complex.exp (-Complex.I * (q μ : ℂ))) * walshBasis d q s (flipCube x μ) -
      walshBasis d q s x =
      conj (linkPhase (q μ) (s μ)) * ((walshZ q s μ : ℝ) : ℂ) * walshBasis d q s x := by
  unfold walshBasis
  have hmem : μ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ μ
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ bitWalsh (q κ) (s κ) (flipCube x μ κ)) hmem]
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ bitWalsh (q κ) (s κ) (x κ)) hmem]
  have hflip_self : flipCube x μ μ = !(x μ) := by unfold flipCube; exact Function.update_self μ (!x μ) x
  have hflip_rest : (∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (flipCube x μ κ)) =
      ∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (x κ) := by
    refine Finset.prod_congr rfl (fun κ hκ ↦ ?_)
    have hne : κ ≠ μ := Finset.ne_of_mem_erase hκ
    unfold flipCube
    rw [Function.update_of_ne hne]
  rw [hflip_self, hflip_rest]
  set P : ℂ := ∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (x κ)
  have h1d := bitWalsh_bwd_eigen (q μ) (s μ) (x μ)
  have hz : (if s μ then blochGamma (q μ) else blochSigma (q μ)) = walshZ q s μ := rfl
  rw [hz] at h1d
  linear_combination P * h1d

lemma bitWalsh_zero (θ : ℝ) (b : Bool) :
    bitWalsh θ b false = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  unfold bitWalsh
  simp

lemma walshBasis_zeroCube (d : ℕ) (q : Fin d → ℝ) (s : ParityCube d) :
    walshBasis d q s (zeroCube d) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ d := by
  unfold walshBasis zeroCube
  simp_rw [bitWalsh_zero]
  simp

def wireScale (d : ℕ) (q : Fin d → ℝ) (μ : Fin d) : ℂ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ d *
    (Complex.I * Complex.exp (Complex.I * ((q μ / 2 : ℝ) : ℂ)))

lemma wireScale_ne_zero (d : ℕ) (q : Fin d → ℝ) (μ : Fin d) :
    wireScale d q μ ≠ 0 := by
  unfold wireScale
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have hr : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
      div_ne_zero one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    exact Complex.ofReal_ne_zero.mpr hr
  exact mul_ne_zero (pow_ne_zero d hc)
    (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))

lemma walshBasis_wire_sum (d : ℕ) (q : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) :
    (walshBasis d q s (zeroCube d) + walshBasis d q s (flipCube (zeroCube d) μ)) *
      linkPhase (q μ) (s μ) =
      wireScale d q μ * ((walshT q s μ : ℝ) : ℂ) := by
  unfold walshBasis
  have hmem : μ ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ μ
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ bitWalsh (q κ) (s κ) (zeroCube d κ)) hmem]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun κ ↦ bitWalsh (q κ) (s κ) (flipCube (zeroCube d) μ κ)) hmem]
  have hz0 : zeroCube d μ = false := rfl
  have hzf : flipCube (zeroCube d) μ μ = true := by
    unfold flipCube zeroCube
    exact Function.update_self μ true (fun _ : Fin d ↦ false)
  have hrest0 : (∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (zeroCube d κ)) =
      ∏ _κ ∈ Finset.univ.erase μ, ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl (fun κ _ ↦ bitWalsh_zero (q κ) (s κ))
  have hrestf : (∏ κ ∈ Finset.univ.erase μ, bitWalsh (q κ) (s κ) (flipCube (zeroCube d) μ κ)) =
      ∏ _κ ∈ Finset.univ.erase μ, ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    refine Finset.prod_congr rfl (fun κ hκ ↦ ?_)
    have hne : κ ≠ μ := Finset.ne_of_mem_erase hκ
    unfold flipCube
    rw [Function.update_of_ne hne]
    exact bitWalsh_zero (q κ) (s κ)
  rw [hz0, hzf, hrest0, hrestf]
  set P : ℂ := ∏ _κ ∈ Finset.univ.erase μ, ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hP : P * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ d := by
    dsimp [P]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun _ : Fin d ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)) hmem]
    simp
  have h1d := bitWalsh_wire_sum (q μ) (s μ)
  have ht : (if s μ then blochSigma (q μ) else blochGamma (q μ)) = walshT q s μ := rfl
  rw [ht] at h1d
  unfold wireScale
  rw [← hP]
  linear_combination P * h1d

/-- Forward unitary Walsh–Bloch transform on link fields. -/
def walshTransform (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) : ComplexLinkField d :=
  fun s μ ↦ ∑ x : ParityCube d, conj (walshBasis d q s x * linkPhase (q μ) (s μ)) * A x μ

/-- Inverse unitary Walsh–Bloch transform on link fields. -/
def invWalshTransform (d : ℕ) (q : Fin d → ℝ) (C : ComplexLinkField d) : ComplexLinkField d :=
  fun x μ ↦ ∑ s : ParityCube d, (walshBasis d q s x * linkPhase (q μ) (s μ)) * C s μ

lemma invWalshTransform_walshTransform (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) :
    invWalshTransform d q (walshTransform d q A) = A := by
  ext x μ
  unfold invWalshTransform walshTransform
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ y : ParityCube d,
      (∑ s : ParityCube d, (walshBasis d q s x * linkPhase (q μ) (s μ)) *
        (conj (walshBasis d q s y * linkPhase (q μ) (s μ)) * A y μ)) =
      (if y = x then (1 : ℂ) else 0) * A y μ := by
    intro y
    have h1 : ∀ s : ParityCube d,
        (walshBasis d q s x * linkPhase (q μ) (s μ)) *
          (conj (walshBasis d q s y * linkPhase (q μ) (s μ)) * A y μ) =
        (conj (walshBasis d q s y) * walshBasis d q s x) * A y μ := by
      intro s
      rw [map_mul]
      calc (walshBasis d q s x * linkPhase (q μ) (s μ)) *
              ((conj (walshBasis d q s y) * conj (linkPhase (q μ) (s μ))) * A y μ)
          = (conj (linkPhase (q μ) (s μ)) * linkPhase (q μ) (s μ)) *
              (conj (walshBasis d q s y) * walshBasis d q s x) * A y μ := by ring
        _ = (conj (walshBasis d q s y) * walshBasis d q s x) * A y μ := by
              rw [conj_linkPhase_mul_self, one_mul]
    simp_rw [h1, ← Finset.sum_mul, walshBasis_dual_orthonormal]
  simp_rw [hterm]
  simp

lemma normSq_eq_conj_mul_re (z : ℂ) : Complex.normSq z = (conj z * z).re := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- Plancherel identity for `walshBasis` twisted by any mode-indexed unit phase `φ(s)`. -/
lemma walshBasis_parseval (d : ℕ) (q : Fin d → ℝ)
    (φ : ParityCube d → ℂ) (hφ : ∀ s : ParityCube d, conj (φ s) * φ s = 1)
    (c : ParityCube d → ℂ) :
    (∑ x : ParityCube d, Complex.normSq (∑ s : ParityCube d, (walshBasis d q s x * φ s) * c s)) =
      ∑ s : ParityCube d, Complex.normSq (c s) := by
  simp_rw [normSq_eq_conj_mul_re, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ s : ParityCube d, ∑ x : ParityCube d, ∑ t : ParityCube d,
      (conj ((walshBasis d q s x * φ s) * c s) * ((walshBasis d q t x * φ t) * c t)).re) =
      ∑ s : ParityCube d, ∑ t : ParityCube d, ∑ x : ParityCube d,
      (conj ((walshBasis d q s x * φ s) * c s) * ((walshBasis d q t x * φ t) * c t)).re := by
    refine Finset.sum_congr rfl (fun s _ ↦ Finset.sum_comm)
  rw [hswap]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  have dinner : ∀ t : ParityCube d,
      (∑ x : ParityCube d,
        (conj ((walshBasis d q s x * φ s) * c s) * ((walshBasis d q t x * φ t) * c t)).re) =
      if s = t then (conj (c s) * c s).re else 0 := by
    intro t
    rw [← Complex.re_sum]
    have halg : ∀ x : ParityCube d,
        conj ((walshBasis d q s x * φ s) * c s) * ((walshBasis d q t x * φ t) * c t) =
        (conj (φ s) * φ t * conj (c s) * c t) *
          (conj (walshBasis d q s x) * walshBasis d q t x) := by
      intro x; simp only [map_mul]; ring
    simp_rw [halg, ← Finset.mul_sum, walshBasis_orthonormal]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, mul_one, hφ s, one_mul]
    · simp only [hst, ↓reduceIte, mul_zero, Complex.zero_re]
  simp_rw [dinner]
  simp

lemma posNormSq_invWalsh (d : ℕ) (q : Fin d → ℝ) (C : ComplexLinkField d) :
    posNormSq d (invWalshTransform d q C) =
      walshNormSq d (fun s μ ↦ (C s μ).re) + walshNormSq d (fun s μ ↦ (C s μ).im) := by
  unfold posNormSq invWalshTransform walshNormSq
  rw [Finset.sum_comm]
  have hμ : ∀ μ : Fin d,
      (∑ x : ParityCube d,
        Complex.normSq (∑ s : ParityCube d, (walshBasis d q s x * linkPhase (q μ) (s μ)) * C s μ)) =
      ∑ s : ParityCube d, ((C s μ).re ^ 2 + (C s μ).im ^ 2) := by
    intro μ
    rw [walshBasis_parseval d q (fun s ↦ linkPhase (q μ) (s μ))
      (fun s ↦ conj_linkPhase_mul_self (q μ) (s μ)) (fun s ↦ C s μ)]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    rw [Complex.normSq_apply]; ring
  simp_rw [hμ]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [Finset.sum_add_distrib]

lemma posPlaquetteCurl_invWalsh (d : ℕ) (q : Fin d → ℝ) (C : ComplexLinkField d)
    (x : ParityCube d) (μ ν : Fin d) :
    posPlaquetteCurl d q (invWalshTransform d q C) x μ ν =
      ∑ s : ParityCube d,
        (walshBasis d q s x * (linkPhase (q μ) (s μ) * linkPhase (q ν) (s ν))) *
        (((walshZ q s μ : ℝ) : ℂ) * C s ν - ((walshZ q s ν : ℝ) : ℂ) * C s μ) := by
  unfold posPlaquetteCurl invWalshTransform
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  have hμ := walshBasis_flipCube_fwd d q s x μ
  have hν := walshBasis_flipCube_fwd d q s x ν
  linear_combination (linkPhase (q ν) (s ν) * C s ν) * hμ -
    (linkPhase (q μ) (s μ) * C s μ) * hν

lemma posCurlEnergy_invWalsh (d : ℕ) (q : Fin d → ℝ) (C : ComplexLinkField d) :
    posCurlEnergy d q (invWalshTransform d q C) =
      walshCurlEnergy d q (fun s μ ↦ (C s μ).re) +
      walshCurlEnergy d q (fun s μ ↦ (C s μ).im) := by
  unfold posCurlEnergy
  simp_rw [posPlaquetteCurl_invWalsh]
  have hswap1 : (∑ x : ParityCube d, ∑ μ : Fin d, ∑ ν : Fin d,
      Complex.normSq (∑ s : ParityCube d,
        (walshBasis d q s x * (linkPhase (q μ) (s μ) * linkPhase (q ν) (s ν))) *
        (((walshZ q s μ : ℝ) : ℂ) * C s ν - ((walshZ q s ν : ℝ) : ℂ) * C s μ))) =
      ∑ μ : Fin d, ∑ ν : Fin d, ∑ s : ParityCube d,
        Complex.normSq (((walshZ q s μ : ℝ) : ℂ) * C s ν - ((walshZ q s ν : ℝ) : ℂ) * C s μ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ν _ ↦ ?_)
    refine walshBasis_parseval d q (fun s ↦ linkPhase (q μ) (s μ) * linkPhase (q ν) (s ν))
      (fun s ↦ ?_) _
    rw [map_mul]
    calc (conj (linkPhase (q μ) (s μ)) * conj (linkPhase (q ν) (s ν))) *
            (linkPhase (q μ) (s μ) * linkPhase (q ν) (s ν))
        = (conj (linkPhase (q μ) (s μ)) * linkPhase (q μ) (s μ)) *
            (conj (linkPhase (q ν) (s ν)) * linkPhase (q ν) (s ν)) := by ring
      _ = 1 := by rw [conj_linkPhase_mul_self, conj_linkPhase_mul_self, one_mul]
  rw [hswap1]
  have hreim : ∀ μ ν : Fin d, ∀ s : ParityCube d,
      Complex.normSq (((walshZ q s μ : ℝ) : ℂ) * C s ν - ((walshZ q s ν : ℝ) : ℂ) * C s μ) =
      (walshZ q s μ * (C s ν).re - walshZ q s ν * (C s μ).re) ^ 2 +
      (walshZ q s μ * (C s ν).im - walshZ q s ν * (C s μ).im) ^ 2 := by
    intro μ ν s
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hreim]
  have hswap2 : (∑ μ : Fin d, ∑ ν : Fin d, ∑ s : ParityCube d,
      ((walshZ q s μ * (C s ν).re - walshZ q s ν * (C s μ).re) ^ 2 +
       (walshZ q s μ * (C s ν).im - walshZ q s ν * (C s μ).im) ^ 2)) =
      ∑ s : ParityCube d,
        ((∑ μ : Fin d, ∑ ν : Fin d, (walshZ q s μ * (C s ν).re - walshZ q s ν * (C s μ).re) ^ 2) +
         (∑ μ : Fin d, ∑ ν : Fin d, (walshZ q s μ * (C s ν).im - walshZ q s ν * (C s μ).im) ^ 2)) := by
    trans (∑ μ : Fin d, ∑ s : ParityCube d, ∑ ν : Fin d,
      ((walshZ q s μ * (C s ν).re - walshZ q s ν * (C s μ).re) ^ 2 +
       (walshZ q s μ * (C s ν).im - walshZ q s ν * (C s μ).im) ^ 2))
    · refine Finset.sum_congr rfl (fun μ _ ↦ Finset.sum_comm)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      simp_rw [Finset.sum_add_distrib]
  rw [hswap2, Finset.mul_sum]
  unfold walshCurlEnergy walshW
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [mul_add, walsh_bivector_lagrange_identity (walshZ q s) (fun μ ↦ (C s μ).re),
    walsh_bivector_lagrange_identity (walshZ q s) (fun μ ↦ (C s μ).im)]

lemma posSiteDiv_invWalsh (d : ℕ) (q : Fin d → ℝ) (C : ComplexLinkField d) (x : ParityCube d) :
    posSiteDiv d q (invWalshTransform d q C) x =
      ∑ s : ParityCube d, walshBasis d q s x *
        (∑ μ : Fin d, ((walshZ q s μ : ℝ) : ℂ) * C s μ) := by
  unfold posSiteDiv invWalshTransform
  have hμ : ∀ μ : Fin d,
      (if x μ then (1 : ℂ) else Complex.exp (-Complex.I * (q μ : ℂ))) *
        (∑ s : ParityCube d, (walshBasis d q s (flipCube x μ) * linkPhase (q μ) (s μ)) * C s μ) -
      (∑ s : ParityCube d, (walshBasis d q s x * linkPhase (q μ) (s μ)) * C s μ) =
      ∑ s : ParityCube d, walshBasis d q s x * (((walshZ q s μ : ℝ) : ℂ) * C s μ) := by
    intro μ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    have hb := walshBasis_flipCube_bwd d q s x μ
    have hc := conj_linkPhase_mul_self (q μ) (s μ)
    calc (if x μ then (1 : ℂ) else Complex.exp (-Complex.I * (q μ : ℂ))) *
            ((walshBasis d q s (flipCube x μ) * linkPhase (q μ) (s μ)) * C s μ) -
          (walshBasis d q s x * linkPhase (q μ) (s μ)) * C s μ
        = ((if x μ then (1 : ℂ) else Complex.exp (-Complex.I * (q μ : ℂ))) *
            walshBasis d q s (flipCube x μ) - walshBasis d q s x) *
          linkPhase (q μ) (s μ) * C s μ := by ring
      _ = (conj (linkPhase (q μ) (s μ)) * linkPhase (q μ) (s μ)) *
            (walshBasis d q s x * (((walshZ q s μ : ℝ) : ℂ) * C s μ)) := by rw [hb]; ring
      _ = walshBasis d q s x * (((walshZ q s μ : ℝ) : ℂ) * C s μ) := by rw [hc, one_mul]
  simp_rw [hμ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ ↦ (Finset.mul_sum _ _ _).symm)

/-- Exact unitary equivalence (forward direction): every complex position-space field `A ∈ K^{(d)}(q)`
    decomposes into two real Walsh–Bloch fields `(B_re, α_re)` and `(B_im, α_im)` preserving norm and curl. -/
theorem pos_to_walsh_fluct_reduction (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d)
    (hA : inPosFluctSubspace d q A) :
    ∃ (B_re B_im : RealWalshField d) (α_re α_im : ℝ),
      posNormSq d A = walshNormSq d B_re + walshNormSq d B_im ∧
      posCurlEnergy d q A = walshCurlEnergy d q B_re + walshCurlEnergy d q B_im ∧
      inWalshFluctSubspace d q B_re α_re ∧
      inWalshFluctSubspace d q B_im α_im := by
  let C := walshTransform d q A
  have hAC : invWalshTransform d q C = A := invWalshTransform_walshTransform d q A
  let B_re : RealWalshField d := fun s μ ↦ (C s μ).re
  let B_im : RealWalshField d := fun s μ ↦ (C s μ).im
  let α_C : ℂ := conj ((((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ d) * posSiteDiv d q A (zeroCube d)
  have hW_C : ∀ μ : Fin d, (∑ s : ParityCube d, ((walshT q s μ : ℝ) : ℂ) * C s μ) = 0 := by
    intro μ
    have hw := hA.1 μ
    rw [← hAC] at hw
    unfold invWalshTransform at hw
    rw [← Finset.sum_add_distrib] at hw
    have hfactor : (∑ s : ParityCube d,
        ((walshBasis d q s (zeroCube d) * linkPhase (q μ) (s μ)) * C s μ +
         (walshBasis d q s (flipCube (zeroCube d) μ) * linkPhase (q μ) (s μ)) * C s μ)) =
        wireScale d q μ * (∑ s : ParityCube d, ((walshT q s μ : ℝ) : ℂ) * C s μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      have hws := walshBasis_wire_sum d q s μ
      linear_combination C s μ * hws
    rw [hfactor] at hw
    exact (mul_eq_zero.mp hw).resolve_left (wireScale_ne_zero d q μ)
  have hD_C : ∀ s : ParityCube d,
      (∑ μ : Fin d, ((walshZ q s μ : ℝ) : ℂ) * C s μ) = α_C := by
    intro s
    have horth : (∑ x : ParityCube d, conj (walshBasis d q s x) * posSiteDiv d q A x) =
        ∑ μ : Fin d, ((walshZ q s μ : ℝ) : ℂ) * C s μ := by
      have hdiv : ∀ x : ParityCube d, posSiteDiv d q A x =
          ∑ t : ParityCube d, walshBasis d q t x *
            (∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ) := by
        intro x; rw [← hAC]; exact posSiteDiv_invWalsh d q C x
      have hdiv_sum : (∑ x : ParityCube d, conj (walshBasis d q s x) * posSiteDiv d q A x) =
          ∑ x : ParityCube d, ∑ t : ParityCube d, conj (walshBasis d q s x) *
            (walshBasis d q t x * ∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ) := by
        refine Finset.sum_congr rfl (fun x _ ↦ ?_)
        rw [hdiv x, Finset.mul_sum]
      rw [hdiv_sum, Finset.sum_comm]
      have ht : ∀ t : ParityCube d,
          (∑ x : ParityCube d, conj (walshBasis d q s x) *
            (walshBasis d q t x * ∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ)) =
          (if s = t then (1 : ℂ) else 0) * ∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ := by
        intro t
        have hassoc : ∀ x : ParityCube d,
            conj (walshBasis d q s x) *
              (walshBasis d q t x * ∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ) =
            (conj (walshBasis d q s x) * walshBasis d q t x) *
              ∑ μ : Fin d, ((walshZ q t μ : ℝ) : ℂ) * C t μ := fun _ ↦ by ring
        simp_rw [hassoc, ← Finset.sum_mul, walshBasis_orthonormal]
      rw [Finset.sum_congr rfl (fun t _ ↦ ht t)]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← horth]
    have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hmem0]
    have herase : (∑ x ∈ Finset.univ.erase (zeroCube d),
        conj (walshBasis d q s x) * posSiteDiv d q A x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx ↦ ?_)
      rw [hA.2 x (Finset.ne_of_mem_erase hx), mul_zero]
    rw [herase, add_zero, walshBasis_zeroCube]
  refine ⟨B_re, B_im, α_C.re, α_C.im, ?_, ?_, ⟨fun μ ↦ ?_, fun s ↦ ?_⟩, ⟨fun μ ↦ ?_, fun s ↦ ?_⟩⟩
  · rw [← hAC]; exact posNormSq_invWalsh d q C
  · rw [← hAC]; exact posCurlEnergy_invWalsh d q C
  · have hre := congrArg Complex.re (hW_C μ)
    rw [Complex.re_sum, Complex.zero_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl (fun s _ ↦ ?_); simp [B_re]
  · have hre := congrArg Complex.re (hD_C s)
    rw [Complex.re_sum] at hre
    convert hre using 1
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_); simp [B_re]
  · have him := congrArg Complex.im (hW_C μ)
    rw [Complex.im_sum, Complex.zero_im] at him
    convert him using 1
    refine Finset.sum_congr rfl (fun s _ ↦ ?_); simp [B_im]
  · have him := congrArg Complex.im (hD_C s)
    rw [Complex.im_sum] at him
    convert him using 1
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_); simp [B_im]

/-- Exact witness lift (inverse direction): any real Walsh–Bloch field `(B, α)` lifts via
    `invWalshTransform` to a complex position-space field `A ∈ K^{(d)}(q)` with the exact same
    norm and curl energy. -/
theorem walsh_to_pos_fluct_witness (d : ℕ) (q : Fin d → ℝ) (B : RealWalshField d) (α : ℝ)
    (hB : inWalshFluctSubspace d q B α) :
    let A := invWalshTransform d q (fun s μ ↦ ((B s μ : ℝ) : ℂ))
    inPosFluctSubspace d q A ∧
      posNormSq d A = walshNormSq d B ∧
      posCurlEnergy d q A = walshCurlEnergy d q B := by
  set C : ComplexLinkField d := fun s μ ↦ ((B s μ : ℝ) : ℂ)
  set A := invWalshTransform d q C
  have hCre : (fun s μ ↦ (C s μ).re) = B := by ext s μ; simp [C]
  have hCim : (fun s μ ↦ (C s μ).im) = fun _ _ ↦ (0 : ℝ) := by ext s μ; simp [C]
  have hnorm0 : walshNormSq d (fun _ _ ↦ (0 : ℝ)) = 0 := by unfold walshNormSq; simp
  have hcurl0 : walshCurlEnergy d q (fun _ _ ↦ (0 : ℝ)) = 0 := by unfold walshCurlEnergy; simp
  refine ⟨⟨fun μ ↦ ?_, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · unfold A invWalshTransform
    rw [← Finset.sum_add_distrib]
    have hfactor : (∑ s : ParityCube d,
        ((walshBasis d q s (zeroCube d) * linkPhase (q μ) (s μ)) * C s μ +
         (walshBasis d q s (flipCube (zeroCube d) μ) * linkPhase (q μ) (s μ)) * C s μ)) =
        wireScale d q μ * ((∑ s : ParityCube d, walshT q s μ * B s μ : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      have hws := walshBasis_wire_sum d q s μ
      dsimp [C]
      linear_combination ((B s μ : ℝ) : ℂ) * hws
    rw [hfactor, hB.1 μ, Complex.ofReal_zero, mul_zero]
  · dsimp [A]
    rw [posSiteDiv_invWalsh]
    have hD_C : ∀ s : ParityCube d,
        (∑ μ : Fin d, ((walshZ q s μ : ℝ) : ℂ) * C s μ) = (α : ℂ) := by
      intro s; dsimp [C]; norm_cast; exact hB.2 s
    simp_rw [hD_C, ← Finset.sum_mul]
    set c0 : ℂ := (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ d
    have hc0_ne : c0 ≠ 0 := by
      have hr : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
        div_ne_zero one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      exact pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr)
    have hconj0 : ∀ s : ParityCube d, conj (walshBasis d q s (zeroCube d)) = c0 := by
      intro s
      rw [walshBasis_zeroCube, map_pow, Complex.conj_ofReal]
    have hsum0 : c0 * (∑ s : ParityCube d, walshBasis d q s x) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ s : ParityCube d,
          c0 * walshBasis d q s x = conj (walshBasis d q s (zeroCube d)) * walshBasis d q s x := by
        intro s; rw [hconj0]
      have hne0 : zeroCube d ≠ x := Ne.symm hx
      simp_rw [hterm, walshBasis_dual_orthonormal]
      simp only [hne0, ↓reduceIte, Finset.sum_const_zero]
    have hsum_z : (∑ s : ParityCube d, walshBasis d q s x) = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left hc0_ne
    rw [hsum_z, zero_mul]
  · dsimp [A]; rw [posNormSq_invWalsh, hCre, hCim, hnorm0, add_zero]
  · dsimp [A]; rw [posCurlEnergy_invWalsh, hCre, hCim, hcurl0, add_zero]

/-! ### `2πℤ^d` Periodicity & Fundamental Zone Reduction `[-π, π)^d` -/

lemma real_cos_sin_int_two_pi (θ : ℝ) (k : ℤ) :
    Real.cos (θ - 2 * Real.pi * (k : ℝ)) = Real.cos θ ∧
    Real.sin (θ - 2 * Real.pi * (k : ℝ)) = Real.sin θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : θ - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) =
        (θ - 2 * Real.pi * ((n : ℤ) : ℝ)) - 2 * Real.pi := by push_cast; ring
    rw [harg, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    exact ih
  | pred n ih =>
    have harg : θ - 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) =
        (θ - 2 * Real.pi * (-(n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    push_cast at ih ⊢
    exact ih

lemma exp_I_sub_int_two_pi (θ : ℝ) (k : ℤ) :
    Complex.exp (Complex.I * ((θ - 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) ∧
    Complex.exp (-Complex.I * ((θ - 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
  have hcs := real_cos_sin_int_two_pi θ k
  have heuler : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) =
      (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
    intro t
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  refine ⟨?_, ?_⟩
  · rw [heuler, heuler, hcs.1, hcs.2]
  · have hneg1 : -Complex.I * ((θ - 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
        Complex.I * ((-(θ - 2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    have hneg2 : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
    rw [hneg1, hneg2, heuler, heuler]
    have harg : -(θ - 2 * Real.pi * (k : ℝ)) = (-θ) - 2 * Real.pi * ((-k : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, (real_cos_sin_int_two_pi (-θ) (-k)).1, (real_cos_sin_int_two_pi (-θ) (-k)).2]

lemma blochChord_sq_sub_int_two_pi (θ : ℝ) (k : ℤ) :
    blochChord (θ - 2 * Real.pi * (k : ℝ)) ^ 2 = blochChord θ ^ 2 := by
  have hsin_pi : ∀ (t : ℝ) (m : ℤ), Real.sin (t - Real.pi * (m : ℝ)) ^ 2 = Real.sin t ^ 2 := by
    intro t m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have harg : t - Real.pi * ((n + 1 : ℤ) : ℝ) = (t - Real.pi * (n : ℝ)) - Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_sub_pi, neg_sq]
      push_cast at ih ⊢
      exact ih
    | pred n ih =>
      have harg : t - Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ) =
          (t - Real.pi * (-(n : ℤ) : ℝ)) + Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_pi, neg_sq]
      push_cast at ih ⊢
      exact ih
  unfold blochChord
  have hd : (θ - 2 * Real.pi * (k : ℝ)) / 2 = θ / 2 - Real.pi * (k : ℝ) := by ring
  rw [hd]
  calc (2 * Real.sin (θ / 2 - Real.pi * (k : ℝ))) ^ 2
      = 4 * Real.sin (θ / 2 - Real.pi * (k : ℝ)) ^ 2 := by ring
    _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hsin_pi]
    _ = (2 * Real.sin (θ / 2)) ^ 2 := by ring

/-- Fundamental-zone representative `modTwoPi θ ∈ [-π, π)` modulo `2πℤ`. -/
def modTwoPi (θ : ℝ) : ℝ :=
  θ - 2 * Real.pi * (⌊(θ + Real.pi) / (2 * Real.pi)⌋ : ℝ)

lemma modTwoPi_props (θ : ℝ) :
    -Real.pi ≤ modTwoPi θ ∧ modTwoPi θ < Real.pi ∧
    (modTwoPi θ = 0 ↔ ∃ k : ℤ, θ = 2 * Real.pi * (k : ℝ)) := by
  unfold modTwoPi
  set m : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hfl_le : (m : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hlt_fl : (θ + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul1 : (m : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ h2pi).mp hfl_le
  have hmul2 : θ + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hlt_fl
  refine ⟨by linarith, by linarith, ⟨fun h0 ↦ ⟨m, by linarith⟩, ?_⟩⟩
  rintro ⟨k, hk⟩
  have hkm1 : -Real.pi ≤ 2 * Real.pi * ((k - m : ℤ) : ℝ) := by push_cast; linarith
  have hkm2 : 2 * Real.pi * ((k - m : ℤ) : ℝ) < Real.pi := by push_cast; linarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hb1 : (-1 : ℝ) < ((k - m : ℤ) : ℝ) := by nlinarith
  have hb2 : ((k - m : ℤ) : ℝ) < 1 := by nlinarith
  have hi1 : (-1 : ℤ) < k - m := by exact_mod_cast hb1
  have hi2 : k - m < (1 : ℤ) := by exact_mod_cast hb2
  have hkm0 : k = m := by omega
  subst hkm0
  linarith

lemma pos_periodic_modTwoPi (d : ℕ) (q : Fin d → ℝ) (A : ComplexLinkField d) :
    (inPosFluctSubspace d (fun μ ↦ modTwoPi (q μ)) A ↔ inPosFluctSubspace d q A) ∧
    posCurlEnergy d (fun μ ↦ modTwoPi (q μ)) A = posCurlEnergy d q A := by
  have hexp : ∀ μ : Fin d,
      Complex.exp (Complex.I * ((modTwoPi (q μ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (q μ : ℂ)) ∧
      Complex.exp (-Complex.I * ((modTwoPi (q μ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (q μ : ℂ)) :=
    fun μ ↦ exp_I_sub_int_two_pi (q μ) ⌊(q μ + Real.pi) / (2 * Real.pi)⌋
  have hcurl : ∀ x μ ν,
      posPlaquetteCurl d (fun κ ↦ modTwoPi (q κ)) A x μ ν = posPlaquetteCurl d q A x μ ν := by
    intro x μ ν
    unfold posPlaquetteCurl
    rw [(hexp μ).1, (hexp ν).1]
  have hdiv : ∀ x,
      posSiteDiv d (fun κ ↦ modTwoPi (q κ)) A x = posSiteDiv d q A x := by
    intro x
    unfold posSiteDiv
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
    rw [(hexp μ).2]
  refine ⟨?_, ?_⟩
  · unfold inPosFluctSubspace posDivConstraint
    simp_rw [hdiv]
  · unfold posCurlEnergy
    simp_rw [hcurl]

/-! ## Section 2. Universal Full-Zone Acoustic Bound & Stake `Z3` (Zone Boundary) -/

lemma bloch_zone_bounds {θ : ℝ} (hlo : -Real.pi ≤ θ) (hhi : θ ≤ Real.pi) :
    0 ≤ blochX θ ∧ blochX θ ≤ 2 ∧
    0 < blochGamma θ ∧ 2 ≤ blochGamma θ ^ 2 ∧ blochGamma θ ^ 2 = 4 - blochX θ ∧
    (blochX θ = 0 ↔ θ = 0) := by
  have hcos_half : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_qtr : 0 < Real.cos (θ / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdouble : Real.cos (θ / 2) = 2 * Real.cos (θ / 4) ^ 2 - 1 := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul]
  have hg2 : blochGamma θ ^ 2 = 2 + 2 * Real.cos (θ / 2) := by
    unfold blochGamma; linarith
  have hsum := (bloch_trig_identities θ).1
  have hx_eq : blochGamma θ ^ 2 = 4 - blochX θ := by unfold blochX; linarith
  refine ⟨sq_nonneg _, by linarith, by unfold blochGamma; linarith, by linarith, hx_eq, ?_⟩
  constructor
  · intro hx0
    unfold blochX blochSigma at hx0
    have hsin0 : Real.sin (θ / 4) = 0 := by nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 0 < -θ / 4 := by linarith
      have hpi : -θ / 4 < Real.pi := by linarith [Real.pi_pos]
      have hs := Real.sin_pos_of_pos_of_lt_pi hp hpi
      rw [show -θ / 4 = -(θ / 4) by ring, Real.sin_neg] at hs
      linarith
    · have hp : 0 < θ / 4 := by linarith
      have hpi : θ / 4 < Real.pi := by linarith [Real.pi_pos]
      have hs := Real.sin_pos_of_pos_of_lt_pi hp hpi
      linarith
  · rintro rfl
    unfold blochX blochSigma
    simp

lemma blochX_at_boundary {θ : ℝ} (h : θ = Real.pi ∨ θ = -Real.pi) :
    blochX θ = 2 ∧ blochGamma θ = Real.sqrt 2 := by
  have hcos0 : Real.cos (θ / 2) = 0 := by
    rcases h with rfl | rfl
    · exact Real.cos_pi_div_two
    · rw [show (-Real.pi) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hdouble : Real.cos (θ / 2) = 2 * Real.cos (θ / 4) ^ 2 - 1 := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul]
  have hg_pos : 0 < blochGamma θ := by
    rcases h with rfl | rfl
    · exact (bloch_zone_bounds (by linarith [Real.pi_pos]) (le_refl _)).2.2.1
    · exact (bloch_zone_bounds (le_refl _) (by linarith [Real.pi_pos])).2.2.1
  have hg2 : blochGamma θ ^ 2 = 2 := by unfold blochGamma; linarith
  have hx2 : blochX θ = 2 := by
    have hs := (bloch_trig_identities θ).1
    unfold blochX; linarith
  refine ⟨hx2, ?_⟩
  rw [← Real.sqrt_sq (le_of_lt hg_pos), hg2]

/-- Transverse component `B^⊥(s) = B(s) - (α / w(s)) z(s)` orthogonal to `z(s)`. -/
def walshPerp {d : ℕ} (q : Fin d → ℝ) (B : RealWalshField d) (α : ℝ)
    (s : ParityCube d) (μ : Fin d) : ℝ :=
  B s μ - (α / walshW q s) * walshZ q s μ

lemma walshPerp_orthog {d : ℕ} (q : Fin d → ℝ) (B : RealWalshField d) (α : ℝ)
    (s : ParityCube d) (hd : (∑ μ : Fin d, walshZ q s μ * B s μ) = α)
    (hw : walshW q s ≠ 0) :
    (∑ μ : Fin d, walshZ q s μ * walshPerp q B α s μ) = 0 ∧
    (∑ μ : Fin d, (B s μ) ^ 2) =
      (∑ μ : Fin d, (walshPerp q B α s μ) ^ 2) + α ^ 2 / walshW q s ∧
    walshW q s * (∑ μ : Fin d, (B s μ) ^ 2) - (∑ μ : Fin d, walshZ q s μ * B s μ) ^ 2 =
      walshW q s * (∑ μ : Fin d, (walshPerp q B α s μ) ^ 2) := by
  have horth : (∑ μ : Fin d, walshZ q s μ * walshPerp q B α s μ) = 0 := by
    unfold walshPerp
    have hlin : ∀ μ : Fin d,
        walshZ q s μ * (B s μ - α / walshW q s * walshZ q s μ) =
        walshZ q s μ * B s μ - (α / walshW q s) * (walshZ q s μ) ^ 2 := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ μ : Fin d, walshZ q s μ * B s μ) - (α / walshW q s) * walshW q s = 0
    rw [hd, div_mul_cancel₀ _ hw, sub_self]
  have hpyth : (∑ μ : Fin d, (B s μ) ^ 2) =
      (∑ μ : Fin d, (walshPerp q B α s μ) ^ 2) + α ^ 2 / walshW q s := by
    have hsplit : ∀ μ : Fin d, B s μ = walshPerp q B α s μ + (α / walshW q s) * walshZ q s μ := by
      intro μ; unfold walshPerp; ring
    have hsq : ∀ μ : Fin d, (B s μ) ^ 2 =
        (walshPerp q B α s μ) ^ 2 +
        2 * (α / walshW q s) * (walshZ q s μ * walshPerp q B α s μ) +
        (α / walshW q s) ^ 2 * (walshZ q s μ) ^ 2 := by
      intro μ; rw [hsplit μ]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ μ : Fin d, (walshPerp q B α s μ) ^ 2) +
        2 * (α / walshW q s) * (∑ μ : Fin d, walshZ q s μ * walshPerp q B α s μ) +
        (α / walshW q s) ^ 2 * walshW q s = _
    rw [horth, mul_zero, add_zero]
    congr 1
    field_simp [hw]
  refine ⟨horth, hpyth, ?_⟩
  rw [hpyth, hd]
  field_simp [hw]
  ring

/-- Finite-sum Cauchy–Schwarz inequality `(∑_{i ∈ S} a_i b_i)^2 ≤ (∑_{i ∈ S} a_i^2)(∑_{i ∈ S} b_i^2)`. -/
lemma finset_cauchy_schwarz {ι : Type*} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2) := by
  have hlag : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hexp : ∀ i j : ι,
      (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j)) :=
    fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hlag
  have h1 : (∑ i ∈ S, ∑ j ∈ S, a i ^ 2 * b j ^ 2) = (∑ i ∈ S, a i ^ 2) * (∑ j ∈ S, b j ^ 2) := by
    rw [Finset.sum_mul_sum]
  have h2 : (∑ i ∈ S, ∑ j ∈ S, a j ^ 2 * b i ^ 2) = (∑ j ∈ S, a j ^ 2) * (∑ i ∈ S, b i ^ 2) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have h3 : (∑ i ∈ S, ∑ j ∈ S, 2 * ((a i * b i) * (a j * b j))) =
      2 * (∑ i ∈ S, a i * b i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [Finset.mul_sum]
  rw [h1, h2, h3] at hlag
  linarith

/-- Orthogonal-projection norm bound in `ℝ^d`: if `z · y = 0` and `w = ∑_μ z_μ^2 > 0`, then
    `(u · y)^2 ≤ (‖u‖^2 - (u · z)^2 / w) ‖y‖^2`. -/
lemma orthog_proj_inner_sq_le {d : ℕ} (z u y : Fin d → ℝ)
    (hy : (∑ μ : Fin d, z μ * y μ) = 0) (hw : 0 < ∑ μ : Fin d, (z μ) ^ 2) :
    (∑ μ : Fin d, u μ * y μ) ^ 2 ≤
      ((∑ μ : Fin d, (u μ) ^ 2) - (∑ μ : Fin d, u μ * z μ) ^ 2 / (∑ μ : Fin d, (z μ) ^ 2)) *
      (∑ μ : Fin d, (y μ) ^ 2) := by
  set w : ℝ := ∑ μ : Fin d, (z μ) ^ 2
  set uz : ℝ := ∑ μ : Fin d, u μ * z μ
  set p : Fin d → ℝ := fun μ ↦ u μ - (uz / w) * z μ
  have hne : w ≠ 0 := ne_of_gt hw
  have hdot : (∑ μ : Fin d, u μ * y μ) = ∑ μ : Fin d, p μ * y μ := by
    have hterm : ∀ μ : Fin d, p μ * y μ = u μ * y μ - (uz / w) * (z μ * y μ) := by
      intro μ; dsimp [p]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, mul_zero, sub_zero]
  have hp2 : (∑ μ : Fin d, (p μ) ^ 2) = (∑ μ : Fin d, (u μ) ^ 2) - uz ^ 2 / w := by
    have hterm : ∀ μ : Fin d, (p μ) ^ 2 =
        (u μ) ^ 2 - 2 * (uz / w) * (u μ * z μ) + (uz / w) ^ 2 * (z μ) ^ 2 := by
      intro μ; dsimp [p]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ μ : Fin d, (u μ) ^ 2) - 2 * (uz / w) * uz + (uz / w) ^ 2 * w = _
    field_simp [hne]
    ring
  rw [hdot, ← hp2]
  exact finset_cauchy_schwarz Finset.univ p y

lemma walshW_diff_zeroCube {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi) (s : ParityCube d) :
    walshW r s - walshW r (zeroCube d) =
      ∑ μ : Fin d, if s μ then (4 - 2 * blochX (r μ)) else 0 := by
  unfold walshW walshZ zeroCube
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
  have hb := (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.2.2.1
  cases s μ
  · simp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold blochX at hb ⊢
    linarith

lemma walshW_ge_zeroCube {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi) (s : ParityCube d) :
    walshW r (zeroCube d) ≤ walshW r s := by
  have hd := walshW_diff_zeroCube r hr s
  have hnonneg : 0 ≤ ∑ μ : Fin d, if s μ then (4 - 2 * blochX (r μ)) else 0 := by
    refine Finset.sum_nonneg (fun μ _ ↦ ?_)
    have hx := (bloch_zone_bounds (hr μ).1 (hr μ).2).2.1
    split_ifs <;> linarith
  linarith

/-- Key orthogonal-projection inequality on `z(s)^⊥` for `v_μ(s) = (σ_μ / γ_μ) t_μ(s)`:
    for `r ∈ [-π, π]^d` with `w_0 > 0`, `‖P^⊥(s) v(s)‖^2 ≤ w_0 (w(s) - w_0) / w(s)`. -/
lemma walsh_wire_proj_sq_bound {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (hw0 : 0 < walshW r (zeroCube d)) (s : ParityCube d)
    (y : Fin d → ℝ) (hy : (∑ μ : Fin d, walshZ r s μ * y μ) = 0) :
    (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * y μ) ^ 2 ≤
      (walshW r (zeroCube d) / walshW r s) *
      ((walshW r s - walshW r (zeroCube d)) * (∑ μ : Fin d, (y μ) ^ 2)) := by
  have hws_ge := walshW_ge_zeroCube r hr s
  have hws_pos : 0 < walshW r s := lt_of_lt_of_le hw0 hws_ge
  set u : Fin d → ℝ := fun μ ↦
    walshZ r s μ - (blochSigma (r μ) / blochGamma (r μ)) * walshT r s μ
  have hu_val : ∀ μ : Fin d,
      u μ = if s μ then (4 - 2 * blochX (r μ)) / blochGamma (r μ) else 0 := by
    intro μ
    dsimp [u]
    unfold walshZ walshT
    have hb := bloch_zone_bounds (hr μ).1 (hr μ).2
    have hg_ne : blochGamma (r μ) ≠ 0 := ne_of_gt hb.2.2.1
    have hg2 : blochGamma (r μ) ^ 2 = 4 - blochX (r μ) := hb.2.2.2.2.1
    cases s μ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hg_ne]
      ring
    · simp only [↓reduceIte]
      field_simp [hg_ne]
      unfold blochX at hg2 ⊢
      linarith
  have hv_dot : (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * y μ) ^ 2 =
      (∑ μ : Fin d, u μ * y μ) ^ 2 := by
    have hsub : (∑ μ : Fin d, u μ * y μ) =
        -(∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * y μ) := by
      have hterm : ∀ μ : Fin d, u μ * y μ =
          walshZ r s μ * y μ - (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * y μ := by
        intro μ; dsimp [u]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hy, zero_sub]
    rw [hsub, neg_sq]
  rw [hv_dot]
  have huz : (∑ μ : Fin d, u μ * walshZ r s μ) = walshW r s - walshW r (zeroCube d) := by
    rw [walshW_diff_zeroCube r hr s]
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
    rw [hu_val μ]
    unfold walshZ
    have hg_ne : blochGamma (r μ) ≠ 0 := ne_of_gt (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.1
    cases s μ
    · simp
    · simp only [↓reduceIte]; field_simp [hg_ne]
  have hu2_le : (∑ μ : Fin d, (u μ) ^ 2) ≤ walshW r s - walshW r (zeroCube d) := by
    rw [walshW_diff_zeroCube r hr s]
    refine Finset.sum_le_sum (fun μ _ ↦ ?_)
    rw [hu_val μ]
    have hb := bloch_zone_bounds (hr μ).1 (hr μ).2
    have hg2 : blochGamma (r μ) ^ 2 = 4 - blochX (r μ) := hb.2.2.2.2.1
    have hx_lo : 0 ≤ blochX (r μ) := hb.1
    have hx_hi : blochX (r μ) ≤ 2 := hb.2.1
    cases s μ
    · simp
    · simp only [↓reduceIte]
      rw [div_pow, hg2]
      have hden_pos : 0 < 4 - blochX (r μ) := by linarith
      rw [div_le_iff₀ hden_pos]
      nlinarith
  have hproj := orthog_proj_inner_sq_le (walshZ r s) u y hy hws_pos
  change (∑ μ : Fin d, u μ * y μ) ^ 2 ≤
      ((∑ μ : Fin d, (u μ) ^ 2) - (∑ μ : Fin d, u μ * walshZ r s μ) ^ 2 / walshW r s) *
      (∑ μ : Fin d, (y μ) ^ 2) at hproj
  rw [huz] at hproj
  have hcoef : (∑ μ : Fin d, (u μ) ^ 2) -
      (walshW r s - walshW r (zeroCube d)) ^ 2 / walshW r s ≤
      (walshW r (zeroCube d) / walshW r s) * (walshW r s - walshW r (zeroCube d)) := by
    have hne : walshW r s ≠ 0 := ne_of_gt hws_pos
    have hident : (walshW r s - walshW r (zeroCube d)) -
        (walshW r s - walshW r (zeroCube d)) ^ 2 / walshW r s =
        (walshW r (zeroCube d) / walshW r s) * (walshW r s - walshW r (zeroCube d)) := by
      field_simp [hne]; ring
    linarith
  calc (∑ μ : Fin d, u μ * y μ) ^ 2
      ≤ ((∑ μ : Fin d, (u μ) ^ 2) -
          (walshW r s - walshW r (zeroCube d)) ^ 2 / walshW r s) *
        (∑ μ : Fin d, (y μ) ^ 2) := hproj
    _ ≤ ((walshW r (zeroCube d) / walshW r s) * (walshW r s - walshW r (zeroCube d))) *
        (∑ μ : Fin d, (y μ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    _ = (walshW r (zeroCube d) / walshW r s) *
        ((walshW r s - walshW r (zeroCube d)) * (∑ μ : Fin d, (y μ) ^ 2)) := by ring

/-- **Theorem 1 (`walsh_acoustic_lower_bound`).** For every dimension `d`, every `r ∈ [-π, π]^d`,
    and every real Walsh fluctuation `(B, α)`, `H_walsh(r)[B] ≥ w_0(r) ‖B‖^2`. -/
theorem walsh_acoustic_lower_bound (d : ℕ) (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (B : RealWalshField d) (α : ℝ) (hB : inWalshFluctSubspace d r B α) :
    walshCurlEnergy d r B ≥ walshW r (zeroCube d) * walshNormSq d B := by
  have hw0_nonneg : 0 ≤ walshW r (zeroCube d) := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  by_cases hw0_zero : walshW r (zeroCube d) = 0
  · rw [hw0_zero, zero_mul]
    unfold walshCurlEnergy walshW
    refine Finset.sum_nonneg (fun s _ ↦ ?_)
    rw [← walsh_bivector_lagrange_identity (walshZ r s) (B s)]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
  · have hw0_pos : 0 < walshW r (zeroCube d) := lt_of_le_of_ne hw0_nonneg (Ne.symm hw0_zero)
    have hws_pos : ∀ s : ParityCube d, 0 < walshW r s :=
      fun s ↦ lt_of_lt_of_le hw0_pos (walshW_ge_zeroCube r hr s)
    set w0 : ℝ := walshW r (zeroCube d)
    set S_nz : Finset (ParityCube d) := Finset.univ.erase (zeroCube d)
    set S1 : ℝ := ∑ s ∈ S_nz, (1 / walshW r s)
    have hS1_nonneg : 0 ≤ S1 :=
      Finset.sum_nonneg (fun s _ ↦ div_nonneg zero_le_one (le_of_lt (hws_pos s)))
    have h1w0S1_pos : 0 < 1 + w0 * S1 := by nlinarith
    have hdiff_id : walshCurlEnergy d r B - w0 * walshNormSq d B =
        (∑ s ∈ S_nz, (walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2)) -
        α ^ 2 * (1 + w0 * S1) := by
      unfold walshCurlEnergy walshNormSq
      have hperp := fun s ↦ walshPerp_orthog r B α s (hB.2 s) (ne_of_gt (hws_pos s))
      have hterm : ∀ s : ParityCube d,
          (walshW r s * (∑ μ : Fin d, (B s μ) ^ 2) - (∑ μ : Fin d, walshZ r s μ * B s μ) ^ 2) -
          w0 * (∑ μ : Fin d, (B s μ) ^ 2) =
          (walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2) -
          w0 * (α ^ 2 / walshW r s) := by
        intro s
        rw [(hperp s).2.2, (hperp s).2.1]
        ring
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ
        (fun s ↦ (walshW r s - w0) * ∑ μ : Fin d, (walshPerp r B α s μ) ^ 2) hmem0]
      rw [← Finset.add_sum_erase Finset.univ (fun s ↦ w0 * (α ^ 2 / walshW r s)) hmem0]
      have hz0_term : (walshW r (zeroCube d) - w0) *
          (∑ μ : Fin d, (walshPerp r B α (zeroCube d) μ) ^ 2) = 0 := by
        dsimp [w0]; ring
      have ha0_term : w0 * (α ^ 2 / walshW r (zeroCube d)) = α ^ 2 := by
        dsimp [w0]; exact mul_div_cancel₀ _ (ne_of_gt hw0_pos)
      have ha_rest : (∑ s ∈ S_nz, w0 * (α ^ 2 / walshW r s)) = α ^ 2 * (w0 * S1) := by
        dsimp [S1]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ ↦ by ring)
      rw [hz0_term, zero_add, ha0_term, ha_rest]
      ring
    have halpha_eq : α * (1 + w0 * S1) =
        -(∑ s ∈ S_nz, ∑ μ : Fin d,
          (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ) := by
      have hW_comb : (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ)) *
          (∑ s : ParityCube d, walshT r s μ * B s μ)) = 0 := by
        simp_rw [hB.1, mul_zero, Finset.sum_const_zero]
      simp_rw [Finset.mul_sum] at hW_comb
      rw [Finset.sum_comm] at hW_comb
      have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ hmem0] at hW_comb
      have hs0 : (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ)) *
          (walshT r (zeroCube d) μ * B (zeroCube d) μ)) = α := by
        rw [← hB.2 (zeroCube d)]
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        unfold walshT walshZ zeroCube
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hg_ne : blochGamma (r μ) ≠ 0 :=
          ne_of_gt (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.1
        field_simp [hg_ne]
      have hsnz : ∀ s ∈ S_nz,
          (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ)) * (walshT r s μ * B s μ)) =
          (∑ μ : Fin d, (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) *
            walshPerp r B α s μ) + α * (w0 / walshW r s) := by
        intro s _
        have hBs : ∀ μ : Fin d, B s μ =
            walshPerp r B α s μ + (α / walshW r s) * walshZ r s μ := by
          intro μ; unfold walshPerp; ring
        have hlin : ∀ μ : Fin d,
            (blochSigma (r μ) / blochGamma (r μ)) * (walshT r s μ * B s μ) =
            (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ +
            (α / walshW r s) * ((blochSigma (r μ) / blochGamma (r μ)) *
              (walshT r s μ * walshZ r s μ)) := by
          intro μ; rw [hBs μ]; ring
        simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        have hzt : ∀ μ : Fin d,
            (blochSigma (r μ) / blochGamma (r μ)) * (walshT r s μ * walshZ r s μ) =
            blochX (r μ) := by
          intro μ
          rw [mul_comm (walshT r s μ), walshZ_mul_walshT, ← (bloch_trig_identities (r μ)).2.1]
          have hg_ne : blochGamma (r μ) ≠ 0 :=
            ne_of_gt (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.1
          unfold blochX
          field_simp [hg_ne]
        simp_rw [hzt]
        have hw0_x : (∑ μ : Fin d, blochX (r μ)) = w0 := by
          dsimp [w0]; unfold walshW walshZ zeroCube blochX; simp
        rw [hw0_x]
        ring
      rw [hs0, Finset.sum_congr rfl hsnz, Finset.sum_add_distrib] at hW_comb
      have haS1 : (∑ s ∈ S_nz, α * (w0 / walshW r s)) = α * (w0 * S1) := by
        dsimp [S1]; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [haS1] at hW_comb
      linarith
    set E_perp : ℝ := ∑ s ∈ S_nz, (walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2)
    have hE_nonneg : 0 ≤ E_perp := by
      refine Finset.sum_nonneg (fun s _ ↦ mul_nonneg ?_ (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
      linarith [walshW_ge_zeroCube r hr s]
    have hcs_sum : (α * (1 + w0 * S1)) ^ 2 ≤ (w0 * S1) * E_perp := by
      rw [halpha_eq, neg_sq]
      set a_fn : ParityCube d → ℝ := fun s ↦ Real.sqrt (w0 / walshW r s)
      set b_fn : ParityCube d → ℝ := fun s ↦
        Real.sqrt ((walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2))
      have hterm_le : ∀ s ∈ S_nz,
          |∑ μ : Fin d,
            (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ| ≤
          a_fn s * b_fn s := by
        intro s _
        have horth_s := (walshPerp_orthog r B α s (hB.2 s) (ne_of_gt (hws_pos s))).1
        have hsq_le := walsh_wire_proj_sq_bound r hr hw0_pos s (walshPerp r B α s) horth_s
        have ha_nn : 0 ≤ w0 / walshW r s := div_nonneg (le_of_lt hw0_pos) (le_of_lt (hws_pos s))
        have hb_nn : 0 ≤ (walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2) :=
          mul_nonneg (by linarith [walshW_ge_zeroCube r hr s])
            (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
        rw [← Real.sqrt_sq_eq_abs]
        calc Real.sqrt ((∑ μ : Fin d,
                (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ) ^ 2)
            ≤ Real.sqrt ((w0 / walshW r s) *
                ((walshW r s - w0) * (∑ μ : Fin d, (walshPerp r B α s μ) ^ 2))) :=
              Real.sqrt_le_sqrt hsq_le
          _ = a_fn s * b_fn s := Real.sqrt_mul ha_nn _
      have habs_sum : |∑ s ∈ S_nz, ∑ μ : Fin d,
          (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ| ≤
          ∑ s ∈ S_nz, a_fn s * b_fn s :=
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_le)
      have hsq_sum : (∑ s ∈ S_nz, ∑ μ : Fin d,
          (blochSigma (r μ) / blochGamma (r μ) * walshT r s μ) * walshPerp r B α s μ) ^ 2 ≤
          (∑ s ∈ S_nz, a_fn s * b_fn s) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_sum 2
      have hcs := finset_cauchy_schwarz S_nz a_fn b_fn
      have ha2 : (∑ s ∈ S_nz, (a_fn s) ^ 2) = w0 * S1 := by
        dsimp [a_fn, S1]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        rw [Real.sq_sqrt (div_nonneg (le_of_lt hw0_pos) (le_of_lt (hws_pos s)))]
        ring
      have hb2 : (∑ s ∈ S_nz, (b_fn s) ^ 2) = E_perp := by
        dsimp [b_fn, E_perp]
        refine Finset.sum_congr rfl (fun s _ ↦ ?_)
        exact Real.sq_sqrt (mul_nonneg (by linarith [walshW_ge_zeroCube r hr s])
          (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
      rw [ha2, hb2] at hcs
      exact le_trans hsq_sum hcs
    have hfinal : α ^ 2 * (1 + w0 * S1) ≤ E_perp := by
      have h1 : α ^ 2 * (1 + w0 * S1) ^ 2 ≤ (1 + w0 * S1) * E_perp := by
        calc α ^ 2 * (1 + w0 * S1) ^ 2
            = (α * (1 + w0 * S1)) ^ 2 := by ring
          _ ≤ (w0 * S1) * E_perp := hcs_sum
          _ ≤ (1 + w0 * S1) * E_perp := by nlinarith
      nlinarith
    linarith [hdiff_id]

lemma sum_two_points {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b)
    (f : α → ℝ) (h0 : ∀ x : α, x ≠ a → x ≠ b → f x = 0) :
    (∑ x : α, f x) = f a + f b := by
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  rw [← Finset.add_sum_erase Finset.univ f ha]
  have hb : b ∈ (Finset.univ : Finset α).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ f hb]
  have hrest : (∑ x ∈ (Finset.univ.erase a).erase b, f x) = 0 := by
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact h0 x hxa hxb
  rw [hrest, add_zero]

/-- **Stake `Z3` (`claimz_Z3_zone_boundary_axis_beats_diagonal`).**
    On the `d = 4` Brillouin zone boundary `∂[-π, π]^4`:
    1. Every boundary momentum `q` satisfies `H(q)[A] ≥ 2 ‖A‖^2` for all `A ∈ K^{(4)}(q)`.
    2. The axis boundary point `q_axis = (π, 0, 0, 0)` attains `2` sharply on a nonzero `A_axis`.
    3. The body-diagonal corner `q_diag = (π, π, π, π)` satisfies `H(q_diag)[A] = 8 ‖A‖^2`
       identically on all of `K^{(4)}(q_diag)` (with nonzero inhabitant `A_diag`), so axis `2 < 8`
       strictly beats the diagonal. -/
theorem claimz_Z3_zone_boundary_axis_beats_diagonal :
    (∀ q : Fin 4 → ℝ, (∀ μ : Fin 4, -Real.pi ≤ q μ ∧ q μ ≤ Real.pi) →
      (∃ μ₀ : Fin 4, q μ₀ = Real.pi ∨ q μ₀ = -Real.pi) →
      ∀ A : ComplexLinkField 4, inPosFluctSubspace 4 q A →
        posCurlEnergy 4 q A ≥ 2 * posNormSq 4 A) ∧
    (∃ A_axis : ComplexLinkField 4,
      let q_axis : Fin 4 → ℝ := ![Real.pi, 0, 0, 0]
      inPosFluctSubspace 4 q_axis A_axis ∧ posNormSq 4 A_axis > 0 ∧
      posCurlEnergy 4 q_axis A_axis = 2 * posNormSq 4 A_axis) ∧
    (let q_diag : Fin 4 → ℝ := fun _ ↦ Real.pi
     (∀ A : ComplexLinkField 4, inPosFluctSubspace 4 q_diag A →
        posCurlEnergy 4 q_diag A = 8 * posNormSq 4 A) ∧
     (∃ A_diag : ComplexLinkField 4,
        inPosFluctSubspace 4 q_diag A_diag ∧ posNormSq 4 A_diag > 0)) ∧
    ((2 : ℝ) < 8) := by
  let s_star : ParityCube 4 := flipCube (zeroCube 4) 0
  have hs_ne : zeroCube 4 ≠ s_star := by
    intro heq
    have h0 := congrFun heq 0
    dsimp [s_star, flipCube, zeroCube] at h0
    rw [Function.update_self] at h0
    exact Bool.false_ne_true h0
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · -- Part 1: Boundary lower bound `≥ 2` everywhere on `∂[-π, π]^4`
    intro q hq ⟨μ₀, hμ₀⟩ A hA
    rcases pos_to_walsh_fluct_reduction 4 q A hA with ⟨Bre, Bim, αre, αim, hn, hc, hBre, hBim⟩
    have hw0_ge2 : 2 ≤ walshW q (zeroCube 4) := by
      have hx0 : blochX (q μ₀) = 2 := (blochX_at_boundary hμ₀).1
      have hle : blochX (q μ₀) ≤ walshW q (zeroCube 4) := by
        unfold walshW walshZ zeroCube blochX
        exact Finset.single_le_sum (f := fun μ : Fin 4 ↦ (if false = true then blochGamma (q μ) else blochSigma (q μ)) ^ 2)
          (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ μ₀)
      linarith
    have hre := walsh_acoustic_lower_bound 4 q hq Bre αre hBre
    have him := walsh_acoustic_lower_bound 4 q hq Bim αim hBim
    have hnre : 0 ≤ walshNormSq 4 Bre :=
      Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    have hnim : 0 ≤ walshNormSq 4 Bim :=
      Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    rw [hc, hn]
    nlinarith
  · -- Part 2: Sharp axis witness at `q_axis = ![π, 0, 0, 0]`
    let q_axis : Fin 4 → ℝ := ![Real.pi, 0, 0, 0]
    let B_ax : RealWalshField 4 := fun s μ ↦
      if μ = (1 : Fin 4) then (if s = zeroCube 4 then 1 else if s = s_star then -1 else 0) else 0
    have hq_vals : q_axis 0 = Real.pi ∧ q_axis 1 = 0 ∧ q_axis 2 = 0 ∧ q_axis 3 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hsig0 : blochSigma 0 = 0 := by unfold blochSigma; simp
    have hB_in : inWalshFluctSubspace 4 q_axis B_ax 0 := by
      refine ⟨fun μ ↦ ?_, fun s ↦ ?_⟩
      · by_cases hμ1 : μ = 1
        · subst hμ1
          rw [sum_two_points (zeroCube 4) s_star hs_ne _
            (fun x h1 h2 ↦ by simp [B_ax, h1, h2])]
          have ht0 : walshT q_axis (zeroCube 4) 1 = blochGamma 0 := by
            unfold walshT zeroCube; simp [hq_vals.2.1]
          have hts : walshT q_axis s_star 1 = blochGamma 0 := by
            unfold walshT; dsimp [s_star, flipCube, zeroCube]
            rw [hq_vals.2.1]
          simp [B_ax, hs_ne, hs_ne.symm, ht0, hts]
        · refine Finset.sum_eq_zero (fun s _ ↦ by simp [B_ax, hμ1])
      · refine Finset.sum_eq_zero (fun μ _ ↦ ?_)
        by_cases hμ1 : μ = 1
        · subst hμ1
          by_cases hs0 : s = zeroCube 4
          · subst hs0; unfold walshZ zeroCube; simp [hq_vals.2.1, hsig0]
          · by_cases hss : s = s_star
            · subst hss; unfold walshZ; dsimp [s_star, flipCube, zeroCube]
              rw [hq_vals.2.1, hsig0, zero_mul]
            · simp [B_ax, hs0, hss]
        · simp [B_ax, hμ1]
    have hB_norm : walshNormSq 4 B_ax = 2 := by
      unfold walshNormSq
      rw [sum_two_points (zeroCube 4) s_star hs_ne _ (fun s h1 h2 ↦ by
        refine Finset.sum_eq_zero (fun μ _ ↦ ?_); simp [B_ax, h1, h2])]
      simp [Fin.sum_univ_four, B_ax, hs_ne, hs_ne.symm]
      norm_num
    have hw_0 : walshW q_axis (zeroCube 4) = 2 := by
      unfold walshW walshZ zeroCube
      rw [Fin.sum_univ_four]
      have hxpi : blochSigma Real.pi ^ 2 = 2 := (blochX_at_boundary (Or.inl rfl)).1
      simp [hq_vals.1, hq_vals.2.1, hq_vals.2.2.1, hq_vals.2.2.2, hsig0, hxpi]
    have hw_s : walshW q_axis s_star = 2 := by
      unfold walshW walshZ
      rw [Fin.sum_univ_four]
      have hgpi : blochGamma Real.pi ^ 2 = 2 := by
        rw [(blochX_at_boundary (Or.inl rfl)).2, Real.sq_sqrt (by norm_num)]
      have hs0 : s_star 0 = true := by dsimp [s_star, flipCube, zeroCube]; simp
      have hs1 : s_star 1 = false := by
        dsimp [s_star, flipCube, zeroCube]; rw [Function.update_of_ne (by decide)]; rfl
      have hs2 : s_star 2 = false := by
        dsimp [s_star, flipCube, zeroCube]; rw [Function.update_of_ne (by decide)]; rfl
      have hs3 : s_star 3 = false := by
        dsimp [s_star, flipCube, zeroCube]; rw [Function.update_of_ne (by decide)]; rfl
      simp [hs0, hs1, hs2, hs3, hq_vals.1, hq_vals.2.1, hq_vals.2.2.1, hq_vals.2.2.2, hsig0, hgpi]
    have hB_curl : walshCurlEnergy 4 q_axis B_ax = 4 := by
      unfold walshCurlEnergy
      have hdiv0 : ∀ s : ParityCube 4, (∑ μ : Fin 4, walshZ q_axis s μ * B_ax s μ) ^ 2 = 0 := by
        intro s; rw [hB_in.2 s]; ring
      simp_rw [hdiv0, sub_zero]
      rw [sum_two_points (zeroCube 4) s_star hs_ne _ (fun s h1 h2 ↦ by
        have hz : (∑ μ : Fin 4, (B_ax s μ) ^ 2) = 0 :=
          Finset.sum_eq_zero (fun μ _ ↦ by simp [B_ax, h1, h2])
        rw [hz, mul_zero])]
      rw [hw_0, hw_s]
      simp [Fin.sum_univ_four, B_ax, hs_ne, hs_ne.symm]
      norm_num
    have hwit := walsh_to_pos_fluct_witness 4 q_axis B_ax 0 hB_in
    refine ⟨invWalshTransform 4 q_axis (fun s μ ↦ ((B_ax s μ : ℝ) : ℂ)),
      hwit.1, ?_, ?_⟩
    · rw [hwit.2.1, hB_norm]; norm_num
    · rw [hwit.2.2, hwit.2.1, hB_curl, hB_norm]; norm_num
  · -- Part 3: Diagonal identity `H(π, π, π, π)[A] = 8 ‖A‖^2` and nonzero inhabitant
    let q_diag : Fin 4 → ℝ := fun _ ↦ Real.pi
    have hq_diag_zone : ∀ μ : Fin 4, -Real.pi ≤ q_diag μ ∧ q_diag μ ≤ Real.pi :=
      fun _ ↦ ⟨by linarith [Real.pi_pos], le_refl _⟩
    have hw_diag : ∀ s : ParityCube 4, walshW q_diag s = 8 := by
      intro s
      unfold walshW walshZ
      have hz2 : ∀ μ : Fin 4,
          (if s μ then blochGamma (q_diag μ) else blochSigma (q_diag μ)) ^ 2 = 2 := by
        intro μ
        have hxpi : blochSigma Real.pi ^ 2 = 2 := (blochX_at_boundary (Or.inl rfl)).1
        have hgpi : blochGamma Real.pi ^ 2 = 2 := by
          rw [(blochX_at_boundary (Or.inl rfl)).2, Real.sq_sqrt (by norm_num)]
        cases s μ <;> simp [q_diag, hxpi, hgpi]
      simp_rw [hz2]
      norm_num
    refine ⟨fun A hA ↦ ?_, ?_⟩
    · rcases pos_to_walsh_fluct_reduction 4 q_diag A hA with ⟨Bre, Bim, αre, αim, hn, hc, hBre, hBim⟩
      have hge_re := walsh_acoustic_lower_bound 4 q_diag hq_diag_zone Bre αre hBre
      have hge_im := walsh_acoustic_lower_bound 4 q_diag hq_diag_zone Bim αim hBim
      rw [hw_diag (zeroCube 4)] at hge_re hge_im
      have hle_walsh : ∀ B : RealWalshField 4,
          walshCurlEnergy 4 q_diag B ≤ 8 * walshNormSq 4 B := by
        intro B
        unfold walshCurlEnergy walshNormSq
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun s _ ↦ ?_)
        rw [hw_diag s]
        linarith [sq_nonneg (∑ μ : Fin 4, walshZ q_diag s μ * B s μ)]
      have h1 := hle_walsh Bre
      have h2 := hle_walsh Bim
      rw [hc, hn]
      linarith
    · -- Nonzero inhabitant in `K(q_diag)`
      let B_dg : RealWalshField 4 := fun s μ ↦
        if s = zeroCube 4 then (if μ = 0 then 1 else if μ = 1 then -1 else 0)
        else if s = s_star then (if μ = 0 then -1 else if μ = 1 then 1 else 0)
        else 0
      have hsig_pi : blochSigma Real.pi = Real.sqrt 2 := by
        have hsin_pos : 0 < blochSigma Real.pi := by
          unfold blochSigma
          have hp : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
          have hlt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
          linarith [Real.sin_pos_of_pos_of_lt_pi hp hlt]
        have hx2 : blochSigma Real.pi ^ 2 = 2 := (blochX_at_boundary (Or.inl rfl)).1
        rw [← Real.sqrt_sq (le_of_lt hsin_pos), hx2]
      have hgam_pi : blochGamma Real.pi = Real.sqrt 2 := (blochX_at_boundary (Or.inl rfl)).2
      have hzt_diag : ∀ (s : ParityCube 4) (μ : Fin 4),
          walshZ q_diag s μ = Real.sqrt 2 ∧ walshT q_diag s μ = Real.sqrt 2 := by
        intro s μ; unfold walshZ walshT; cases s μ <;> simp [q_diag, hsig_pi, hgam_pi]
      have hB_in : inWalshFluctSubspace 4 q_diag B_dg 0 := by
        refine ⟨fun μ ↦ ?_, fun s ↦ ?_⟩
        · simp_rw [(hzt_diag _ μ).2, ← Finset.mul_sum]
          rw [sum_two_points (zeroCube 4) s_star hs_ne _ (fun s h1 h2 ↦ by simp [B_dg, h1, h2])]
          fin_cases μ <;> simp [B_dg, hs_ne, hs_ne.symm]
        · simp_rw [(hzt_diag s _).1, ← Finset.mul_sum]
          by_cases hs0 : s = zeroCube 4
          · subst hs0; simp [Fin.sum_univ_four, B_dg]
          · by_cases hss : s = s_star
            · subst hss; simp [Fin.sum_univ_four, B_dg, hs_ne.symm]
            · simp [Fin.sum_univ_four, B_dg, hs0, hss]
      have hB_norm : walshNormSq 4 B_dg = 4 := by
        unfold walshNormSq
        rw [sum_two_points (zeroCube 4) s_star hs_ne _ (fun s h1 h2 ↦ by
          refine Finset.sum_eq_zero (fun μ _ ↦ by simp [B_dg, h1, h2]))]
        dsimp [B_dg]
        simp [Fin.sum_univ_four, hs_ne, hs_ne.symm]
        norm_num
      have hwit := walsh_to_pos_fluct_witness 4 q_diag B_dg 0 hB_in
      refine ⟨invWalshTransform 4 q_diag (fun s μ ↦ ((B_dg s μ : ℝ) : ℂ)), hwit.1, ?_⟩
      rw [hwit.2.1, hB_norm]; norm_num

/-! ## Section 3. Secular Matrix, Lemma 5.3 Coercivity, & Exact Zero-Momentum Minimum -/

/-- Diagonal secular sum `a_μ(r; λ) = ∑_s t_μ(r, s)^2 / (w(r, s) - λ)` (`claimZ.md` Lemma 4.1(iv)). -/
def secularDiagA {d : ℕ} (r : Fin d → ℝ) (lam : ℝ) (μ : Fin d) : ℝ :=
  ∑ s : ParityCube d, (walshT r s μ) ^ 2 / (walshW r s - lam)

/-- Scalar secular trace `g(r; λ) = ∑_s 1 / (w(r, s) - λ)` (`claimZ.md` Lemma 4.1(iv)). -/
def secularSumG {d : ℕ} (r : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∑ s : ParityCube d, 1 / (walshW r s - lam)

/-- **Lemma 5.3(a) (`secular_neg_def_quadratic`).** When `w_0(r) < λ < w(r, s)` for all `s ≠ 0`
    and `a_μ(r; λ) ≤ 0` for all `μ`, the real secular quadratic form
    `W_R(λ)[y] = ∑_μ a_μ y_μ^2 - (g / λ) (p · y)^2` is nonpositive (and strictly negative on every
    `y ≠ 0` whenever `a_μ(r; λ) < 0` for all `μ`). -/
lemma secular_neg_def_quadratic {d : ℕ} (r : Fin d → ℝ) (lam : ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (hlam_pos : 0 < lam)
    (hw0_lt : walshW r (zeroCube d) < lam)
    (hopt : ∀ s : ParityCube d, s ≠ zeroCube d → lam < walshW r s) :
    ((∀ μ : Fin d, secularDiagA r lam μ ≤ 0) →
      ∀ y : Fin d → ℝ,
        (∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2) -
          (secularSumG r lam / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 ≤ 0) ∧
    ((∀ μ : Fin d, secularDiagA r lam μ < 0) →
      ∀ y : Fin d → ℝ, 0 < (∑ μ : Fin d, (y μ) ^ 2) →
        (∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2) -
          (secularSumG r lam / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 < 0) := by
  have hdiff_ge : ∀ μ : Fin d,
      0 ≤ (blochGamma (r μ)) ^ 2 * secularSumG r lam - secularDiagA r lam μ := by
    intro μ
    unfold secularSumG secularDiagA
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hmem0]
    have hz0 : (blochGamma (r μ)) ^ 2 * (1 / (walshW r (zeroCube d) - lam)) -
        (walshT r (zeroCube d) μ) ^ 2 / (walshW r (zeroCube d) - lam) = 0 := by
      unfold walshT zeroCube; simp; ring
    rw [hz0, zero_add]
    refine Finset.sum_nonneg (fun s hs ↦ ?_)
    have hws_pos : 0 < walshW r s - lam := sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))
    have hnum : 0 ≤ (blochGamma (r μ)) ^ 2 - (walshT r s μ) ^ 2 := by
      have hb := bloch_zone_bounds (hr μ).1 (hr μ).2
      unfold walshT
      cases s μ
      · simp
      · simp only [↓reduceIte]
        have hg2 : blochGamma (r μ) ^ 2 = 4 - blochX (r μ) := hb.2.2.2.2.1
        have hx_hi : blochX (r μ) ≤ 2 := hb.2.1
        unfold blochX at hg2 hx_hi
        linarith
    have hrew : (blochGamma (r μ)) ^ 2 * (1 / (walshW r s - lam)) -
        (walshT r s μ) ^ 2 / (walshW r s - lam) =
        ((blochGamma (r μ)) ^ 2 - (walshT r s μ) ^ 2) / (walshW r s - lam) := by ring
    rw [hrew]
    exact div_nonneg hnum (le_of_lt hws_pos)
  have hcore : ∀ (ha : ∀ μ : Fin d, secularDiagA r lam μ ≤ 0) (y : Fin d → ℝ),
      (∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2) -
        (secularSumG r lam / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 ≤
      if 0 ≤ secularSumG r lam then ∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2
      else -((1 - walshW r (zeroCube d) / lam) *
        ∑ μ : Fin d, (-secularDiagA r lam μ) * (y μ) ^ 2) := by
    intro ha y
    split_ifs with hg_nn
    · have h1 : 0 ≤ (secularSumG r lam / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 :=
        mul_nonneg (div_nonneg hg_nn (le_of_lt hlam_pos)) (sq_nonneg _)
      linarith
    · push Not at hg_nn
      set gn : ℝ := -secularSumG r lam
      have hgn_pos : 0 < gn := by dsimp [gn]; linarith
      set an : Fin d → ℝ := fun μ ↦ -secularDiagA r lam μ
      have han_ge : ∀ μ : Fin d, (blochGamma (r μ)) ^ 2 * gn ≤ an μ := by
        intro μ; dsimp [an, gn]; linarith [hdiff_ge μ]
      have han_pos : ∀ μ : Fin d, 0 < an μ := by
        intro μ
        have hg_pos : 0 < blochGamma (r μ) := (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.1
        exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hg_pos) hgn_pos) (han_ge μ)
      set u : Fin d → ℝ := fun μ ↦ blochChord (r μ) / Real.sqrt (an μ)
      set v : Fin d → ℝ := fun μ ↦ Real.sqrt (an μ) * y μ
      have huv : (∑ μ : Fin d, blochChord (r μ) * y μ) = ∑ μ : Fin d, u μ * v μ := by
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        dsimp [u, v]
        have hs_ne : Real.sqrt (an μ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (han_pos μ))
        field_simp [hs_ne]
      have hcs := finset_cauchy_schwarz Finset.univ u v
      rw [← huv] at hcs
      have hv2 : (∑ μ : Fin d, (v μ) ^ 2) = ∑ μ : Fin d, an μ * (y μ) ^ 2 := by
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        dsimp [v]
        rw [mul_pow, Real.sq_sqrt (le_of_lt (han_pos μ))]
      have hu2_le : gn * (∑ μ : Fin d, (u μ) ^ 2) ≤ walshW r (zeroCube d) := by
        rw [Finset.mul_sum]
        unfold walshW walshZ zeroCube
        refine Finset.sum_le_sum (fun μ _ ↦ ?_)
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp [u]
        rw [div_pow, Real.sq_sqrt (le_of_lt (han_pos μ)),
          ← (bloch_trig_identities (r μ)).2.1]
        have han_p := han_pos μ
        have hge := han_ge μ
        have h1 : gn * ((blochSigma (r μ) * blochGamma (r μ)) ^ 2 / an μ) =
            (blochSigma (r μ)) ^ 2 * ((blochGamma (r μ)) ^ 2 * gn) / an μ := by ring
        rw [h1, div_le_iff₀ han_p]
        exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
      rw [hv2] at hcs
      have hmul_cs : (gn / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 ≤
          (walshW r (zeroCube d) / lam) * (∑ μ : Fin d, an μ * (y μ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hcs (div_nonneg (le_of_lt hgn_pos) (le_of_lt hlam_pos))
        have h2 : (gn / lam) * ((∑ μ : Fin d, (u μ) ^ 2) * (∑ μ : Fin d, an μ * (y μ) ^ 2)) =
            ((gn * ∑ μ : Fin d, (u μ) ^ 2) / lam) * (∑ μ : Fin d, an μ * (y μ) ^ 2) := by ring
        rw [h2] at h1
        have h3 : (gn * ∑ μ : Fin d, (u μ) ^ 2) / lam ≤ walshW r (zeroCube d) / lam :=
          div_le_div_of_nonneg_right hu2_le (le_of_lt hlam_pos)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h3
          (Finset.sum_nonneg (fun μ _ ↦ mul_nonneg (le_of_lt (han_pos μ)) (sq_nonneg _))))
      have hsum_an : (∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2) =
          -(∑ μ : Fin d, an μ * (y μ) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun μ _ ↦ by dsimp [an]; ring)
      have hcomb : (∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2) -
          (secularSumG r lam / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 =
          -(∑ μ : Fin d, an μ * (y μ) ^ 2) +
          (gn / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 := by
        rw [hsum_an]; dsimp [gn]; ring
      rw [hcomb]
      change -(∑ μ : Fin d, an μ * (y μ) ^ 2) +
          (gn / lam) * (∑ μ : Fin d, blochChord (r μ) * y μ) ^ 2 ≤
          -((1 - walshW r (zeroCube d) / lam) * ∑ μ : Fin d, an μ * (y μ) ^ 2)
      linear_combination hmul_cs
  refine ⟨fun ha y ↦ ?_, fun ha_lt y hy_pos ↦ ?_⟩
  · have hc := hcore ha y
    split_ifs at hc with hg_nn
    · have hnp : ∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2 ≤ 0 :=
        Finset.sum_nonpos (fun μ _ ↦ mul_nonpos_of_nonpos_of_nonneg (ha μ) (sq_nonneg _))
      linarith
    · have hw_div : 0 ≤ 1 - walshW r (zeroCube d) / lam := by
        have h := (div_lt_one hlam_pos).mpr hw0_lt; linarith
      have hsum_nn : 0 ≤ ∑ μ : Fin d, (-secularDiagA r lam μ) * (y μ) ^ 2 :=
        Finset.sum_nonneg (fun μ _ ↦ mul_nonneg (by linarith [ha μ]) (sq_nonneg _))
      nlinarith
  · have ha_le : ∀ μ : Fin d, secularDiagA r lam μ ≤ 0 := fun μ ↦ le_of_lt (ha_lt μ)
    have hc := hcore ha_le y
    have hex_nz : ∃ μ₀ : Fin d, (y μ₀) ^ 2 > 0 := by
      by_contra hall; push Not at hall
      have hz : (∑ μ : Fin d, (y μ) ^ 2) ≤ 0 := Finset.sum_nonpos (fun μ _ ↦ hall μ)
      linarith
    rcases hex_nz with ⟨μ₀, hμ₀⟩
    have hsum_pos : 0 < ∑ μ : Fin d, (-secularDiagA r lam μ) * (y μ) ^ 2 := by
      have h0 : 0 < (-secularDiagA r lam μ₀) * (y μ₀) ^ 2 :=
        mul_pos (by linarith [ha_lt μ₀]) hμ₀
      have hle : (-secularDiagA r lam μ₀) * (y μ₀) ^ 2 ≤
          ∑ μ : Fin d, (-secularDiagA r lam μ) * (y μ) ^ 2 :=
        Finset.single_le_sum (f := fun μ : Fin d ↦ (-secularDiagA r lam μ) * (y μ) ^ 2)
          (fun μ _ ↦ mul_nonneg (by linarith [ha_lt μ]) (sq_nonneg _)) (Finset.mem_univ μ₀)
      linarith
    split_ifs at hc with hg_nn
    · have hsum_neg : ∑ μ : Fin d, secularDiagA r lam μ * (y μ) ^ 2 =
          -(∑ μ : Fin d, (-secularDiagA r lam μ) * (y μ) ^ 2) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
      linarith
    · have hw_div : 0 < 1 - walshW r (zeroCube d) / lam := by
        have h := (div_lt_one hlam_pos).mpr hw0_lt; linarith
      nlinarith

/-- **Lemma 5.3(b) (`walsh_one_below_secular_coercivity`).** Let `r ∈ [-π, π]^d` satisfy
    `0 < w_0(r) < λ` and `λ < w(r, s)` for all `s ≠ 0`.
    1. If `a_μ(r; λ) ≤ 0` for all `μ`, then `H_walsh(r)[B] ≥ λ ‖B‖^2` for all `(B, α) ∈ K_walsh(r)`.
    2. If `a_μ(r; λ) < 0` for all `μ`, then `H_walsh(r)[B] > λ ‖B‖^2` for every nonzero `(B, α)`. -/
theorem walsh_one_below_secular_coercivity {d : ℕ} (r : Fin d → ℝ) (lam : ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (hw0 : 0 < walshW r (zeroCube d))
    (hw0_lt : walshW r (zeroCube d) < lam)
    (hopt : ∀ s : ParityCube d, s ≠ zeroCube d → lam < walshW r s)
    (B : RealWalshField d) (α : ℝ) (hB : inWalshFluctSubspace d r B α) :
    ((∀ μ : Fin d, secularDiagA r lam μ ≤ 0) →
      walshCurlEnergy d r B ≥ lam * walshNormSq d B) ∧
    ((∀ μ : Fin d, secularDiagA r lam μ < 0) → 0 < walshNormSq d B →
      walshCurlEnergy d r B > lam * walshNormSq d B) := by
  have hlam_pos : 0 < lam := lt_trans hw0 hw0_lt
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hws_pos : ∀ s : ParityCube d, 0 < walshW r s :=
    fun s ↦ lt_of_lt_of_le hw0 (walshW_ge_zeroCube r hr s)
  set w0 : ℝ := walshW r (zeroCube d)
  set δ : ℝ := lam - w0
  have hδ_pos : 0 < δ := sub_pos.mpr hw0_lt
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  have hw0_ne : w0 ≠ 0 := ne_of_gt hw0
  set S_nz : Finset (ParityCube d) := Finset.univ.erase (zeroCube d)
  set G : ℝ := ∑ s : ParityCube d, (1 / walshW r s)
  have hG_pos : 0 < G := by
    have h0 : 0 < 1 / w0 := div_pos one_pos hw0
    have hle : 1 / walshW r (zeroCube d) ≤ G :=
      Finset.single_le_sum (f := fun s : ParityCube d ↦ 1 / walshW r s)
        (fun s _ ↦ div_nonneg zero_le_one (le_of_lt (hws_pos s))) (Finset.mem_univ (zeroCube d))
    linarith
  set T : ParityCube d → Fin d → ℝ := walshPerp r B α
  have hperp := fun s ↦ walshPerp_orthog r B α s (hB.2 s) (ne_of_gt (hws_pos s))
  set E_pos : ℝ := ∑ s ∈ S_nz, (walshW r s - lam) * (∑ μ : Fin d, (T s μ) ^ 2)
  set E_neg : ℝ := δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) + lam * G * α ^ 2
  have hE_pos_nn : 0 ≤ E_pos := Finset.sum_nonneg (fun s hs ↦
    mul_nonneg (le_of_lt (sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))))
      (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
  have hE_neg_nn : 0 ≤ E_neg := add_nonneg
    (mul_nonneg (le_of_lt hδ_pos) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hG_pos)) (sq_nonneg _))
  have hQ_split : walshCurlEnergy d r B - lam * walshNormSq d B = E_pos - E_neg := by
    unfold walshCurlEnergy walshNormSq
    have hterm : ∀ s : ParityCube d,
        (walshW r s * (∑ μ : Fin d, (B s μ) ^ 2) - (∑ μ : Fin d, walshZ r s μ * B s μ) ^ 2) -
        lam * (∑ μ : Fin d, (B s μ) ^ 2) =
        (walshW r s - lam) * (∑ μ : Fin d, (T s μ) ^ 2) - lam * (1 / walshW r s) * α ^ 2 := by
      intro s
      rw [(hperp s).2.2, (hperp s).2.1]
      ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ
      (fun s ↦ (walshW r s - lam) * ∑ μ : Fin d, (T s μ) ^ 2) hmem0]
    have haG : (∑ s : ParityCube d, lam * (1 / walshW r s) * α ^ 2) = lam * G * α ^ 2 := by
      dsimp [G]
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [haG]
    dsimp [E_pos, E_neg, δ, w0, S_nz]
    ring
  -- Construct optimal dual multiplier y_star
  set v_star : Fin d → ℝ := fun μ ↦
    δ * T (zeroCube d) μ + (lam / w0) * α * blochSigma (r μ)
  set y_star : Fin d → ℝ := fun μ ↦ v_star μ / blochGamma (r μ)
  have hg_ne : ∀ μ : Fin d, blochGamma (r μ) ≠ 0 :=
    fun μ ↦ ne_of_gt (bloch_zone_bounds (hr μ).1 (hr μ).2).2.2.1
  have hgy : ∀ μ : Fin d, blochGamma (r μ) * y_star μ = v_star μ :=
    fun μ ↦ mul_div_cancel₀ (v_star μ) (hg_ne μ)
  have hpy_term : ∀ μ : Fin d, blochChord (r μ) * y_star μ = blochSigma (r μ) * v_star μ := by
    intro μ
    rw [← (bloch_trig_identities (r μ)).2.1]
    dsimp [y_star]
    field_simp [hg_ne μ]
  have hsig_T0 : (∑ μ : Fin d, blochSigma (r μ) * T (zeroCube d) μ) = 0 := by
    have h0 := (hperp (zeroCube d)).1
    convert h0 using 1
    refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
    dsimp [T]
    unfold walshZ zeroCube; simp
  have hsig_sq : (∑ μ : Fin d, (blochSigma (r μ)) ^ 2) = w0 := by
    dsimp [w0]; unfold walshW walshZ zeroCube; simp
  set py : ℝ := ∑ μ : Fin d, blochChord (r μ) * y_star μ
  have hpy_val : py = lam * α := by
    dsimp [py]
    simp_rw [hpy_term]
    have hexp : ∀ μ : Fin d, blochSigma (r μ) * v_star μ =
        δ * (blochSigma (r μ) * T (zeroCube d) μ) +
        ((lam / w0) * α) * (blochSigma (r μ)) ^ 2 := fun μ ↦ by dsimp [v_star]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsig_T0, hsig_sq]
    field_simp [hw0_ne]
    ring
  have hv2_val : (∑ μ : Fin d, (v_star μ) ^ 2) =
      δ ^ 2 * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) + (lam * α) ^ 2 / w0 := by
    have hexp : ∀ μ : Fin d, (v_star μ) ^ 2 =
        δ ^ 2 * (T (zeroCube d) μ) ^ 2 +
        2 * δ * ((lam / w0) * α) * (blochSigma (r μ) * T (zeroCube d) μ) +
        ((lam / w0) * α) ^ 2 * (blochSigma (r μ)) ^ 2 := fun μ ↦ by dsimp [v_star]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsig_T0, hsig_sq]
    field_simp [hw0_ne]
    ring
  -- Wire relation paired against y_star
  have hwire_pair : E_neg =
      -(∑ s ∈ S_nz, ∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ) := by
    have hW0 : (∑ μ : Fin d, y_star μ * (∑ s : ParityCube d, walshT r s μ * B s μ)) = 0 := by
      simp_rw [hB.1, mul_zero, Finset.sum_const_zero]
    have hBs : ∀ s μ, B s μ = T s μ + (α / walshW r s) * walshZ r s μ := by
      intro s μ; dsimp [T]; unfold walshPerp; ring
    have hμ_exp : ∀ μ : Fin d,
        y_star μ * (∑ s : ParityCube d, walshT r s μ * B s μ) =
        (∑ s : ParityCube d, (y_star μ * walshT r s μ) * T s μ) +
        α * G * (blochChord (r μ) * y_star μ) := by
      intro μ
      have hs_exp : ∀ s : ParityCube d,
          y_star μ * (walshT r s μ * B s μ) =
          (y_star μ * walshT r s μ) * T s μ +
          α * (blochChord (r μ) * y_star μ) * (1 / walshW r s) := by
        intro s
        rw [hBs s μ]
        have hzt := walshZ_mul_walshT r s μ
        calc y_star μ * (walshT r s μ * (T s μ + α / walshW r s * walshZ r s μ))
            = (y_star μ * walshT r s μ) * T s μ +
              α * ((walshZ r s μ * walshT r s μ) * y_star μ) * (1 / walshW r s) := by ring
          _ = (y_star μ * walshT r s μ) * T s μ +
              α * (blochChord (r μ) * y_star μ) * (1 / walshW r s) := by rw [hzt]
      rw [Finset.mul_sum]
      simp_rw [hs_exp, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [G]
      ring
    simp_rw [hμ_exp, Finset.sum_add_distrib, ← Finset.mul_sum] at hW0
    rw [Finset.sum_comm] at hW0
    have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase Finset.univ _ hmem0] at hW0
    have hs0_val : (∑ μ : Fin d, (y_star μ * walshT r (zeroCube d) μ) * T (zeroCube d) μ) =
        δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) := by
      have ht0 : ∀ μ : Fin d, (y_star μ * walshT r (zeroCube d) μ) * T (zeroCube d) μ =
          δ * (T (zeroCube d) μ) ^ 2 +
          ((lam / w0) * α) * (blochSigma (r μ) * T (zeroCube d) μ) := by
        intro μ
        have hwT : walshT r (zeroCube d) μ = blochGamma (r μ) := by unfold walshT zeroCube; simp
        rw [hwT, mul_comm (y_star μ), hgy μ]
        dsimp [v_star]; ring
      simp_rw [ht0, Finset.sum_add_distrib, ← Finset.mul_sum, hsig_T0, mul_zero, add_zero]
    rw [hs0_val] at hW0
    change (δ * ∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) +
        (∑ s ∈ S_nz, ∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ) + α * G * py = 0 at hW0
    rw [hpy_val] at hW0
    dsimp [E_neg]
    linarith
  -- Cauchy-Schwarz over s ∈ S_nz
  set c_fn : ParityCube d → ℝ := fun s ↦
    ((∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) - py ^ 2 / walshW r s) / (walshW r s - lam)
  have hc_nn : ∀ s ∈ S_nz, 0 ≤ c_fn s := by
    intro s hs
    have hds_pos : 0 < walshW r s - lam := sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))
    have hcs_z := finset_cauchy_schwarz Finset.univ
      (fun μ : Fin d ↦ y_star μ * walshT r s μ) (walshZ r s)
    have hdot_py : (∑ μ : Fin d, (y_star μ * walshT r s μ) * walshZ r s μ) = py := by
      dsimp [py]
      refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
      have hzt := walshZ_mul_walshT r s μ
      calc (y_star μ * walshT r s μ) * walshZ r s μ
          = (walshZ r s μ * walshT r s μ) * y_star μ := by ring
        _ = blochChord (r μ) * y_star μ := by rw [hzt]
    rw [hdot_py] at hcs_z
    change py ^ 2 ≤ (∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) * walshW r s at hcs_z
    have hnum_nn : 0 ≤ (∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) - py ^ 2 / walshW r s := by
      have hdiv_le : py ^ 2 / walshW r s ≤ ∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2 :=
        (div_le_iff₀ (hws_pos s)).mpr hcs_z
      linarith
    exact div_nonneg hnum_nn (le_of_lt hds_pos)
  have hE_neg_sq : E_neg ^ 2 ≤ (∑ s ∈ S_nz, c_fn s) * E_pos := by
    rw [hwire_pair, neg_sq]
    set a_fn : ParityCube d → ℝ := fun s ↦ Real.sqrt (c_fn s)
    set b_fn : ParityCube d → ℝ := fun s ↦
      Real.sqrt ((walshW r s - lam) * (∑ μ : Fin d, (T s μ) ^ 2))
    have hterm_le : ∀ s ∈ S_nz,
        |∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ| ≤ a_fn s * b_fn s := by
      intro s hs
      have hds_pos : 0 < walshW r s - lam := sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))
      have hproj := orthog_proj_inner_sq_le (walshZ r s)
        (fun μ ↦ y_star μ * walshT r s μ) (T s) (hperp s).1 (hws_pos s)
      have hdot_py : (∑ μ : Fin d, (y_star μ * walshT r s μ) * walshZ r s μ) = py := by
        dsimp [py]
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        rw [show (y_star μ * walshT r s μ) * walshZ r s μ =
          (walshZ r s μ * walshT r s μ) * y_star μ by ring, walshZ_mul_walshT]
      rw [hdot_py] at hproj
      change (∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ) ^ 2 ≤
          ((∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) - py ^ 2 / walshW r s) *
          (∑ μ : Fin d, (T s μ) ^ 2) at hproj
      have hrew : ((∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) - py ^ 2 / walshW r s) *
          (∑ μ : Fin d, (T s μ) ^ 2) =
          c_fn s * ((walshW r s - lam) * (∑ μ : Fin d, (T s μ) ^ 2)) := by
        dsimp [c_fn]; field_simp [ne_of_gt hds_pos]
      rw [hrew] at hproj
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ) ^ 2)
          ≤ Real.sqrt (c_fn s * ((walshW r s - lam) * (∑ μ : Fin d, (T s μ) ^ 2))) :=
            Real.sqrt_le_sqrt hproj
        _ = a_fn s * b_fn s := Real.sqrt_mul (hc_nn s hs) _
    have habs : |∑ s ∈ S_nz, ∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ| ≤
        ∑ s ∈ S_nz, a_fn s * b_fn s :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_le)
    have hsq : (∑ s ∈ S_nz, ∑ μ : Fin d, (y_star μ * walshT r s μ) * T s μ) ^ 2 ≤
        (∑ s ∈ S_nz, a_fn s * b_fn s) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcs := finset_cauchy_schwarz S_nz a_fn b_fn
    have ha2 : (∑ s ∈ S_nz, (a_fn s) ^ 2) = ∑ s ∈ S_nz, c_fn s :=
      Finset.sum_congr rfl (fun s hs ↦ Real.sq_sqrt (hc_nn s hs))
    have hb2 : (∑ s ∈ S_nz, (b_fn s) ^ 2) = E_pos := by
      dsimp [b_fn, E_pos]
      refine Finset.sum_congr rfl (fun s hs ↦ Real.sq_sqrt (mul_nonneg
        (le_of_lt (sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))))
        (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))))
    rw [ha2, hb2] at hcs
    exact le_trans hsq hcs
  -- Identify ∑_{s ∈ S_nz} c_fn s = W_R(y_star) + E_neg
  set WR_y : ℝ := (∑ μ : Fin d, secularDiagA r lam μ * (y_star μ) ^ 2) -
    (secularSumG r lam / lam) * py ^ 2
  have hc_sum_eq : (∑ s ∈ S_nz, c_fn s) = WR_y + E_neg := by
    have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
    have hc_split : ∀ s : ParityCube d,
        c_fn s = (∑ μ : Fin d, (y_star μ) ^ 2 * ((walshT r s μ) ^ 2 / (walshW r s - lam))) -
          py ^ 2 * (1 / (walshW r s * (walshW r s - lam))) := by
      intro s
      dsimp [c_fn]
      have hmul_eq : (∑ μ : Fin d, (y_star μ * walshT r s μ) ^ 2) / (walshW r s - lam) =
          ∑ μ : Fin d, (y_star μ) ^ 2 * ((walshT r s μ) ^ 2 / (walshW r s - lam)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [sub_div, hmul_eq, div_div]
      ring
    simp_rw [hc_split, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpart1 : (∑ s ∈ S_nz, ∑ μ : Fin d,
        (y_star μ) ^ 2 * ((walshT r s μ) ^ 2 / (walshW r s - lam))) =
        (∑ μ : Fin d, secularDiagA r lam μ * (y_star μ) ^ 2) +
        (1 / δ) * (∑ μ : Fin d, (v_star μ) ^ 2) := by
      have hall1 : (∑ s : ParityCube d, ∑ μ : Fin d,
          (y_star μ) ^ 2 * ((walshT r s μ) ^ 2 / (walshW r s - lam))) =
          ∑ μ : Fin d, secularDiagA r lam μ * (y_star μ) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        rw [← Finset.mul_sum, mul_comm]
        rfl
      rw [← Finset.add_sum_erase Finset.univ _ hmem0] at hall1
      have hz1 : (∑ μ : Fin d,
          (y_star μ) ^ 2 * ((walshT r (zeroCube d) μ) ^ 2 / (walshW r (zeroCube d) - lam))) =
          -(1 / δ) * (∑ μ : Fin d, (v_star μ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
        have hwT : walshT r (zeroCube d) μ = blochGamma (r μ) := by unfold walshT zeroCube; simp
        have hw0_sub : walshW r (zeroCube d) - lam = -δ := by dsimp [δ, w0]; ring
        rw [hwT, hw0_sub, ← hgy μ]
        field_simp [hδ_ne]
      linear_combination hall1 - hz1
    have hpart2 : (∑ s ∈ S_nz, (1 / (walshW r s * (walshW r s - lam)))) =
        (secularSumG r lam - G) / lam + 1 / (w0 * δ) := by
      have hpfrac : ∀ s : ParityCube d, walshW r s - lam ≠ 0 →
          1 / (walshW r s * (walshW r s - lam)) =
          (1 / (walshW r s - lam) - 1 / walshW r s) / lam := by
        intro s hds
        have hws := ne_of_gt (hws_pos s)
        field_simp [hws, hds, hlam_ne]
        ring
      have hall2 : (∑ s : ParityCube d, (1 / (walshW r s * (walshW r s - lam)))) =
          (secularSumG r lam - G) / lam := by
        have hcongr : ∀ s ∈ (Finset.univ : Finset (ParityCube d)),
            1 / (walshW r s * (walshW r s - lam)) =
            (1 / (walshW r s - lam) - 1 / walshW r s) / lam := by
          intro s _
          by_cases hs0 : s = zeroCube d
          · subst hs0; exact hpfrac _ (by dsimp [w0] at hw0_lt; linarith only [hw0_lt])
          · exact hpfrac s (ne_of_gt (sub_pos.mpr (hopt s hs0)))
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div, Finset.sum_sub_distrib]
        rfl
      rw [← Finset.add_sum_erase Finset.univ _ hmem0] at hall2
      have hz2 : 1 / (walshW r (zeroCube d) * (walshW r (zeroCube d) - lam)) = -1 / (w0 * δ) := by
        have hw0_sub : walshW r (zeroCube d) - lam = -δ := by dsimp [δ, w0]; ring
        rw [hw0_sub]; change 1 / (w0 * -δ) = -1 / (w0 * δ)
        field_simp [hw0_ne, hδ_ne]
      linear_combination hall2 - hz2
    rw [hpart1, hpart2, hv2_val]
    dsimp [WR_y, E_neg]
    rw [hpy_val]
    field_simp [hδ_ne, hw0_ne, hlam_ne]
    ring
  rw [hc_sum_eq] at hE_neg_sq
  have hsec := secular_neg_def_quadratic r lam hr hlam_pos hw0_lt hopt
  refine ⟨fun ha_le ↦ ?_, fun ha_lt hnorm_pos ↦ ?_⟩
  · have hWR_np : WR_y ≤ 0 := hsec.1 ha_le y_star
    by_cases hEn0 : E_neg = 0
    · linarith only [hQ_split, hE_pos_nn, hEn0]
    · have hEn_pos : 0 < E_neg := lt_of_le_of_ne hE_neg_nn (Ne.symm hEn0)
      have hle1 : E_neg ^ 2 ≤ E_neg * E_pos :=
        le_trans hE_neg_sq (mul_le_mul_of_nonneg_right (by linarith only [hWR_np]) hE_pos_nn)
      have hEn_le_Ep : E_neg ≤ E_pos := by
        have hsub : 0 ≤ E_neg * (E_pos - E_neg) := by linear_combination hle1
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub hEn_pos)
      linarith only [hQ_split, hEn_le_Ep]
  · by_cases hEn0 : E_neg = 0
    · have h1_nn : 0 ≤ δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) :=
        mul_nonneg (le_of_lt hδ_pos) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
      have h2_nn : 0 ≤ lam * G * α ^ 2 :=
        mul_nonneg (mul_nonneg (le_of_lt hlam_pos) (le_of_lt hG_pos)) (sq_nonneg _)
      have hEn_def : E_neg = δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) + lam * G * α ^ 2 := rfl
      have hT0_z : (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) = 0 := by
        have hd0 : δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) = 0 := by
          linarith only [hEn0, hEn_def, h1_nn, h2_nn]
        exact (mul_eq_zero.mp hd0).resolve_left hδ_ne
      have hα_z : α ^ 2 = 0 := by
        have ha0 : (lam * G) * α ^ 2 = 0 := by
          linarith only [hEn0, hEn_def, h1_nn, h2_nn]
        exact (mul_eq_zero.mp ha0).resolve_left (ne_of_gt (mul_pos hlam_pos hG_pos))
      have hnorm_split : walshNormSq d B = ∑ s ∈ S_nz, ∑ μ : Fin d, (T s μ) ^ 2 := by
        unfold walshNormSq
        have hs_eq : ∀ s : ParityCube d, (∑ μ : Fin d, (B s μ) ^ 2) = ∑ μ : Fin d, (T s μ) ^ 2 := by
          intro s; rw [(hperp s).2.1, hα_z, zero_div, add_zero]
        simp_rw [hs_eq]
        have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase Finset.univ _ hmem0, hT0_z, zero_add]
      rw [hnorm_split] at hnorm_pos
      have hex_s : ∃ s ∈ S_nz, 0 < ∑ μ : Fin d, (T s μ) ^ 2 := by
        by_contra hall; push Not at hall
        have hz : (∑ s ∈ S_nz, ∑ μ : Fin d, (T s μ) ^ 2) ≤ 0 := Finset.sum_nonpos hall
        linarith only [hnorm_pos, hz]
      rcases hex_s with ⟨s₁, hs₁, hTs₁⟩
      have hEp_pos : 0 < E_pos := by
        have hds₁ : 0 < walshW r s₁ - lam := sub_pos.mpr (hopt s₁ (Finset.ne_of_mem_erase hs₁))
        have hle : (walshW r s₁ - lam) * (∑ μ : Fin d, (T s₁ μ) ^ 2) ≤ E_pos :=
          Finset.single_le_sum (f := fun s ↦ (walshW r s - lam) * ∑ μ : Fin d, (T s μ) ^ 2)
            (fun s hs ↦ mul_nonneg (le_of_lt (sub_pos.mpr (hopt s (Finset.ne_of_mem_erase hs))))
              (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))) hs₁
        exact lt_of_lt_of_le (mul_pos hds₁ hTs₁) hle
      linarith only [hQ_split, hEp_pos, hEn0]
    · have hEn_pos : 0 < E_neg := lt_of_le_of_ne hE_neg_nn (Ne.symm hEn0)
      have hv_pos : 0 < ∑ μ : Fin d, (v_star μ) ^ 2 := by
        rw [hv2_val]
        by_cases hα0 : α = 0
        · have hEn_z : E_neg = δ * (∑ μ : Fin d, (T (zeroCube d) μ) ^ 2) := by
            dsimp [E_neg]; rw [hα0]; ring
          have hT0_pos : 0 < ∑ μ : Fin d, (T (zeroCube d) μ) ^ 2 :=
            pos_of_mul_pos_right (by linarith only [hEn_pos, hEn_z]) (le_of_lt hδ_pos)
          have h1 : 0 < δ ^ 2 * ∑ μ : Fin d, (T (zeroCube d) μ) ^ 2 :=
            mul_pos (sq_pos_of_pos hδ_pos) hT0_pos
          rw [hα0]; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_div, add_zero]
          exact h1
        · have h1 : 0 < (lam * α) ^ 2 / w0 :=
            div_pos (sq_pos_of_ne_zero (mul_ne_zero hlam_ne hα0)) hw0
          have h2 : 0 ≤ δ ^ 2 * ∑ μ : Fin d, (T (zeroCube d) μ) ^ 2 :=
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
          linarith only [h1, h2]
      have hy_pos : 0 < ∑ μ : Fin d, (y_star μ) ^ 2 := by
        by_contra hall; push Not at hall
        have hy0 : ∀ μ : Fin d, y_star μ = 0 := by
          intro μ
          have hle : (y_star μ) ^ 2 ≤ ∑ κ : Fin d, (y_star κ) ^ 2 :=
            Finset.single_le_sum (f := fun κ : Fin d ↦ (y_star κ) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
          have hsq0 : (y_star μ) ^ 2 ≤ 0 := le_trans hle hall
          exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        have hv0 : (∑ μ : Fin d, (v_star μ) ^ 2) = 0 := by
          refine Finset.sum_eq_zero (fun μ _ ↦ ?_)
          rw [← hgy μ, hy0 μ, mul_zero, sq, zero_mul]
        linarith only [hv_pos, hv0]
      have hWR_lt : WR_y < 0 := hsec.2 ha_lt y_star hy_pos
      have hEp_pos : 0 < E_pos := by
        by_contra hEp0; push Not at hEp0
        have hEp_z : E_pos = 0 := le_antisymm hEp0 hE_pos_nn
        rw [hEp_z, mul_zero] at hE_neg_sq
        have hsq_pos : 0 < E_neg ^ 2 := sq_pos_of_pos hEn_pos
        linarith only [hE_neg_sq, hsq_pos]
      have hlt1 : E_neg ^ 2 < E_neg * E_pos :=
        lt_of_le_of_lt hE_neg_sq (mul_lt_mul_of_pos_right (by linarith only [hWR_lt]) hEp_pos)
      have hEn_lt_Ep : E_neg < E_pos := by
        have hsub : 0 < E_neg * (E_pos - E_neg) := by linear_combination hlt1
        exact sub_pos.mp (pos_of_mul_pos_right hsub (le_of_lt hEn_pos))
      linarith only [hQ_split, hEn_lt_Ep]

/-- **Theorem 7.1 (`walsh_zero_momentum_coercivity`).** At `r = 0` (`q ∈ 2πℤ^d`), if `0 < λ < 4`
    satisfies `secularDiagA 0 λ μ ≤ 0` for all `μ : Fin d`, then `H_walsh(0)[B] ≥ λ ‖B‖^2`
    for every `(B, α) ∈ K_walsh(0)`. -/
theorem walsh_zero_momentum_coercivity {d : ℕ} (lam : ℝ)
    (hlam_pos : 0 < lam) (hlam_lt4 : lam < 4)
    (ha0 : ∀ μ : Fin d, secularDiagA (fun _ : Fin d ↦ (0 : ℝ)) lam μ ≤ 0)
    (B : RealWalshField d) (α : ℝ)
    (hB : inWalshFluctSubspace d (fun _ : Fin d ↦ (0 : ℝ)) B α) :
    walshCurlEnergy d (fun _ : Fin d ↦ (0 : ℝ)) B ≥ lam * walshNormSq d B := by
  let r0 : Fin d → ℝ := fun _ ↦ 0
  have hsig0 : blochSigma 0 = 0 := by unfold blochSigma; simp
  have hgam0 : blochGamma 0 = 2 := by unfold blochGamma; simp
  have hw0_z : walshW r0 (zeroCube d) = 0 := by
    unfold walshW walshZ zeroCube; simp [r0, hsig0]
  have hα0 : α = 0 := by
    rw [← hB.2 (zeroCube d)]
    unfold walshZ zeroCube
    simp [r0, hsig0]
  set S_nz : Finset (ParityCube d) := Finset.univ.erase (zeroCube d)
  have hws_ge4 : ∀ s ∈ S_nz, 4 ≤ walshW r0 s := by
    intro s hs
    have hne : s ≠ zeroCube d := Finset.ne_of_mem_erase hs
    have hex : ∃ κ : Fin d, s κ = true := by
      by_contra hall; push Not at hall
      apply hne; ext κ
      cases hsk : s κ
      · rfl
      · exfalso; exact hall κ hsk
    rcases hex with ⟨κ₀, hκ₀⟩
    unfold walshW walshZ
    have hle := Finset.single_le_sum
      (f := fun μ : Fin d ↦ (if s μ then blochGamma (r0 μ) else blochSigma (r0 μ)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ₀)
    have h4 : (if s κ₀ then blochGamma (r0 κ₀) else blochSigma (r0 κ₀)) ^ 2 = 4 := by
      simp [hκ₀, r0, hgam0]; norm_num
    linarith only [hle, h4]
  have hmem0 : zeroCube d ∈ (Finset.univ : Finset (ParityCube d)) := Finset.mem_univ _
  have hsum_inv : ∀ μ : Fin d,
      (∑ s ∈ S_nz, if s μ then (0 : ℝ) else 1 / (walshW r0 s - lam)) ≤ 1 / lam := by
    intro μ
    have haμ := ha0 μ
    unfold secularDiagA at haμ
    change (∑ s : ParityCube d, (walshT r0 s μ) ^ 2 / (walshW r0 s - lam)) ≤ 0 at haμ
    rw [← Finset.add_sum_erase Finset.univ _ hmem0] at haμ
    have hz0 : (walshT r0 (zeroCube d) μ) ^ 2 / (walshW r0 (zeroCube d) - lam) = -4 * (1 / lam) := by
      rw [hw0_z]; unfold walshT zeroCube; simp [r0, hgam0]; ring
    have hrest : (∑ s ∈ S_nz, (walshT r0 s μ) ^ 2 / (walshW r0 s - lam)) =
        4 * (∑ s ∈ S_nz, if s μ then (0 : ℝ) else 1 / (walshW r0 s - lam)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      unfold walshT
      cases s μ <;> simp [r0, hsig0, hgam0]
      ring
    rw [hz0, hrest] at haμ
    linarith only [haμ]
  have hB0_bound : ∀ μ : Fin d,
      lam * (B (zeroCube d) μ) ^ 2 ≤
        ∑ s ∈ S_nz, (walshW r0 s - lam) * (B s μ) ^ 2 := by
    intro μ
    have hwμ := hB.1 μ
    change (∑ s : ParityCube d, walshT r0 s μ * B s μ) = 0 at hwμ
    rw [← Finset.add_sum_erase Finset.univ _ hmem0] at hwμ
    have ht0 : walshT r0 (zeroCube d) μ * B (zeroCube d) μ = 2 * B (zeroCube d) μ := by
      unfold walshT zeroCube; simp [r0, hgam0]
    have ht_rest : (∑ s ∈ S_nz, walshT r0 s μ * B s μ) =
        2 * (∑ s ∈ S_nz, if s μ then (0 : ℝ) else B s μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      unfold walshT
      cases s μ <;> simp [r0, hsig0, hgam0]
    rw [ht0, ht_rest] at hwμ
    have hB0_eq : B (zeroCube d) μ = -(∑ s ∈ S_nz, if s μ then (0 : ℝ) else B s μ) := by linarith
    set u_fn : ParityCube d → ℝ := fun s ↦
      if s μ then 0 else 1 / Real.sqrt (walshW r0 s - lam)
    set v_fn : ParityCube d → ℝ := fun s ↦
      Real.sqrt (walshW r0 s - lam) * B s μ
    have huv : (∑ s ∈ S_nz, if s μ then (0 : ℝ) else B s μ) =
        ∑ s ∈ S_nz, u_fn s * v_fn s := by
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      dsimp [u_fn, v_fn]
      have hds_pos : 0 < walshW r0 s - lam := by linarith [hws_ge4 s hs]
      have hsq_ne : Real.sqrt (walshW r0 s - lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hds_pos)
      cases s μ
      · simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hsq_ne]
      · simp
    have hcs := finset_cauchy_schwarz S_nz u_fn v_fn
    rw [← huv] at hcs
    have hu2 : (∑ s ∈ S_nz, (u_fn s) ^ 2) =
        ∑ s ∈ S_nz, if s μ then (0 : ℝ) else 1 / (walshW r0 s - lam) := by
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      dsimp [u_fn]
      have hds_pos : 0 < walshW r0 s - lam := by linarith [hws_ge4 s hs]
      cases s μ
      · simp only [Bool.false_eq_true, ↓reduceIte, div_pow, one_pow,
          Real.sq_sqrt (le_of_lt hds_pos)]
      · simp
    have hv2 : (∑ s ∈ S_nz, (v_fn s) ^ 2) =
        ∑ s ∈ S_nz, (walshW r0 s - lam) * (B s μ) ^ 2 := by
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      dsimp [v_fn]
      have hds_pos : 0 < walshW r0 s - lam := by linarith [hws_ge4 s hs]
      rw [mul_pow, Real.sq_sqrt (le_of_lt hds_pos)]
    rw [hu2, hv2] at hcs
    have hB0_sq : (B (zeroCube d) μ) ^ 2 ≤
        (1 / lam) * (∑ s ∈ S_nz, (walshW r0 s - lam) * (B s μ) ^ 2) := by
      rw [hB0_eq, neg_sq]
      exact le_trans hcs (mul_le_mul_of_nonneg_right (hsum_inv μ)
        (Finset.sum_nonneg (fun s hs ↦ mul_nonneg (by linarith [hws_ge4 s hs]) (sq_nonneg _))))
    have hmul := mul_le_mul_of_nonneg_left hB0_sq (le_of_lt hlam_pos)
    rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hlam_pos), one_mul] at hmul
  have hsum_μ := Finset.sum_le_sum (fun μ (_ : μ ∈ Finset.univ) ↦ hB0_bound μ)
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum_μ
  have hsum_pull : (∑ x ∈ S_nz, ∑ i : Fin d, (walshW r0 x - lam) * (B x i) ^ 2) =
      ∑ x ∈ S_nz, (walshW r0 x - lam) * ∑ i : Fin d, (B x i) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hsum_pull] at hsum_μ
  have hcurl_eq : walshCurlEnergy d r0 B =
      ∑ s ∈ S_nz, walshW r0 s * (∑ μ : Fin d, (B s μ) ^ 2) := by
    unfold walshCurlEnergy
    have hdiv_z : ∀ s : ParityCube d, (∑ μ : Fin d, walshZ r0 s μ * B s μ) ^ 2 = 0 := by
      intro s
      rw [hB.2 s, hα0]; ring
    simp_rw [hdiv_z, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ hmem0, hw0_z, zero_mul, zero_add]
  have hnorm_eq : lam * walshNormSq d B =
      lam * (∑ μ : Fin d, (B (zeroCube d) μ) ^ 2) +
      ∑ s ∈ S_nz, lam * (∑ μ : Fin d, (B s μ) ^ 2) := by
    unfold walshNormSq
    rw [← Finset.add_sum_erase Finset.univ (fun s ↦ ∑ μ : Fin d, (B s μ) ^ 2) hmem0,
      mul_add, Finset.mul_sum S_nz (fun s ↦ ∑ μ : Fin d, (B s μ) ^ 2) lam]
  have hdiff : (∑ s ∈ S_nz, (walshW r0 s - lam) * ∑ μ : Fin d, (B s μ) ^ 2) =
      (∑ s ∈ S_nz, walshW r0 s * ∑ μ : Fin d, (B s μ) ^ 2) -
      (∑ s ∈ S_nz, lam * ∑ μ : Fin d, (B s μ) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun _ _ ↦ by ring)
  linarith only [hsum_μ, hcurl_eq, hnorm_eq, hdiff]


/-! ## Section 4. Cube Coordinates, Coordinate-Flip Pairing (Lemma 5.4), & Theorem 6.1 -/

/-- Cube coordinate `t_κ(r) = 1 - x_κ(r) / 2 = cos(r_κ / 2) ∈ [0, 1]`. -/
def cubeCoord {d : ℕ} (r : Fin d → ℝ) : Fin d → ℝ := fun κ ↦ 1 - blochX (r κ) / 2

/-- Walsh weight in cube coordinates `s_σ(t) = ∑_κ 2 (1 + σ_κ t_κ)`, sign `σ_κ = -1` iff `s κ = false`. -/
def cubeW {d : ℕ} (t : Fin d → ℝ) (s : ParityCube d) : ℝ :=
  ∑ κ : Fin d, if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)

/-- Squared wire weight in cube coordinates. -/
def cubeT2 {d : ℕ} (t : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) : ℝ :=
  if s μ then 2 * (1 - t μ) else 2 * (1 + t μ)

/-- Diagonal secular sum in cube coordinates `a_μ(t; λ)`. -/
def cubeDiagA {d : ℕ} (t : Fin d → ℝ) (lam : ℝ) (μ : Fin d) : ℝ :=
  ∑ s : ParityCube d, cubeT2 t s μ / (cubeW t s - lam)

lemma walshW_eq_cubeW {d : ℕ} (r : Fin d → ℝ) (s : ParityCube d) :
    walshW r s = cubeW (cubeCoord r) s := by
  unfold walshW cubeW
  refine Finset.sum_congr rfl (fun κ _ ↦ ?_)
  have h := (bloch_trig_identities (r κ)).1
  unfold walshZ cubeCoord blochX
  split_ifs <;> linarith

lemma walshT_sq_eq_cubeT2 {d : ℕ} (r : Fin d → ℝ) (s : ParityCube d) (μ : Fin d) :
    (walshT r s μ) ^ 2 = cubeT2 (cubeCoord r) s μ := by
  have h := (bloch_trig_identities (r μ)).1
  unfold walshT cubeT2 cubeCoord blochX
  split_ifs <;> linarith

lemma secularDiagA_eq_cubeDiagA {d : ℕ} (r : Fin d → ℝ) (lam : ℝ) (μ : Fin d) :
    secularDiagA r lam μ = cubeDiagA (cubeCoord r) lam μ := by
  unfold secularDiagA cubeDiagA
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [walshT_sq_eq_cubeT2, walshW_eq_cubeW]

lemma cubeCoord_mem {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi) (κ : Fin d) :
    0 ≤ cubeCoord r κ ∧ cubeCoord r κ ≤ 1 := by
  have hb := bloch_zone_bounds (hr κ).1 (hr κ).2
  unfold cubeCoord
  constructor <;> linarith [hb.1, hb.2.1]

lemma cubeW_term_nonneg {d : ℕ} (t : Fin d → ℝ) (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1)
    (s : ParityCube d) (κ : Fin d) :
    0 ≤ (if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)) := by
  have h := ht κ
  split_ifs <;> linarith

lemma cubeW_term_le {d : ℕ} (t : Fin d → ℝ) (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1)
    (s : ParityCube d) (κ : Fin d) :
    (if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)) ≤ cubeW t s := by
  unfold cubeW
  exact Finset.single_le_sum (f := fun κ ↦ if s κ then 2 * (1 + t κ) else 2 * (1 - t κ))
    (fun κ _ ↦ cubeW_term_nonneg t ht s κ) (Finset.mem_univ κ)

lemma cubeW_nonzero_ge_two {d : ℕ} (t : Fin d → ℝ) (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1)
    (s : ParityCube d) (hs : s ≠ zeroCube d) : 2 ≤ cubeW t s := by
  have hex : ∃ κ : Fin d, s κ = true := by
    by_contra hall
    push Not at hall
    apply hs
    funext κ
    simpa [zeroCube] using hall κ
  obtain ⟨κ, hκ⟩ := hex
  have h := cubeW_term_le t ht s κ
  simp only [hκ, ↓reduceIte] at h
  linarith [(ht κ).1]

lemma cubeW_zero_anti {d : ℕ} (t t' : Fin d → ℝ) (htt : ∀ κ, t κ ≤ t' κ) :
    cubeW t' (zeroCube d) ≤ cubeW t (zeroCube d) := by
  unfold cubeW zeroCube
  refine Finset.sum_le_sum (fun κ _ ↦ ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [htt κ]

lemma sum_diff_single {d : ℕ} (g h : Fin d → ℝ) (ν : Fin d)
    (hgh : ∀ κ, κ ≠ ν → g κ = h κ) :
    ∑ κ : Fin d, g κ = ∑ κ : Fin d, h κ + (g ν - h ν) := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ν),
    ← Finset.add_sum_erase Finset.univ h (Finset.mem_univ ν)]
  have hrest : ∑ κ ∈ Finset.univ.erase ν, g κ = ∑ κ ∈ Finset.univ.erase ν, h κ :=
    Finset.sum_congr rfl (fun κ hκ ↦ hgh κ (Finset.ne_of_mem_erase hκ))
  rw [hrest]; ring

lemma flipCube_flipCube {d : ℕ} (s : ParityCube d) (ν : Fin d) :
    flipCube (flipCube s ν) ν = s := by
  funext κ
  by_cases h : κ = ν
  · subst h; simp [flipCube]
  · simp [flipCube, Function.update_of_ne h]

lemma flipCube_apply_ne {d : ℕ} (s : ParityCube d) (ν κ : Fin d) (h : κ ≠ ν) :
    flipCube s ν κ = s κ := by
  simp [flipCube, Function.update_of_ne h]

lemma flipCube_apply_self {d : ℕ} (s : ParityCube d) (ν : Fin d) :
    flipCube s ν ν = !s ν := by
  simp [flipCube]


/-- Off-diagonal parity-flip pairing: `C/(M-2u) + C/(M+2u)` is nondecreasing in `u ≥ 0`
    while the four denominators keep the sign pattern of Lemma 5.4. -/
lemma pair_bracket_offdiag (M u u' C : ℝ) (hM : 0 < M) (hu : 0 ≤ u) (huu : u ≤ u')
    (hC : 0 ≤ C) (hP : 0 < (M - 2 * u) * (M - 2 * u')) :
    C / (M - 2 * u) + C / (M + 2 * u) ≤ C / (M - 2 * u') + C / (M + 2 * u') := by
  have hp1 : 0 < M + 2 * u := by linarith
  have hp2 : 0 < M + 2 * u' := by linarith
  have ha : M - 2 * u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hP; exact lt_irrefl 0 hP
  have hb : M - 2 * u' ≠ 0 := fun h ↦ by rw [h, mul_zero] at hP; exact lt_irrefl 0 hP
  have hden : 0 < ((M - 2 * u) * (M - 2 * u')) * ((M + 2 * u) * (M + 2 * u')) :=
    mul_pos hP (mul_pos hp1 hp2)
  have key : C / (M - 2 * u') + C / (M + 2 * u') - (C / (M - 2 * u) + C / (M + 2 * u)) =
      8 * C * M * (u' ^ 2 - u ^ 2) /
        (((M - 2 * u) * (M - 2 * u')) * ((M + 2 * u) * (M + 2 * u'))) := by
    field_simp
    ring
  have hnum : 0 ≤ 8 * C * M * (u' ^ 2 - u ^ 2) := by
    have : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hC) hM.le) this
    linarith
  have := div_nonneg hnum hden.le
  linarith

/-- Diagonal parity-flip pairing: `2(1+u)/(M-2u) + 2(1-u)/(M+2u)` is nondecreasing in `u ≥ 0`. -/
lemma pair_bracket_diag (M u u' : ℝ) (hM : 0 < M) (hu : 0 ≤ u) (huu : u ≤ u')
    (hP : 0 < (M - 2 * u) * (M - 2 * u')) :
    2 * (1 + u) / (M - 2 * u) + 2 * (1 - u) / (M + 2 * u) ≤
      2 * (1 + u') / (M - 2 * u') + 2 * (1 - u') / (M + 2 * u') := by
  have hp1 : 0 < M + 2 * u := by linarith
  have hp2 : 0 < M + 2 * u' := by linarith
  have ha : M - 2 * u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hP; exact lt_irrefl 0 hP
  have hb : M - 2 * u' ≠ 0 := fun h ↦ by rw [h, mul_zero] at hP; exact lt_irrefl 0 hP
  have hden : 0 < ((M - 2 * u) * (M - 2 * u')) * ((M + 2 * u) * (M + 2 * u')) :=
    mul_pos hP (mul_pos hp1 hp2)
  have key : 2 * (1 + u') / (M - 2 * u') + 2 * (1 - u') / (M + 2 * u') -
      (2 * (1 + u) / (M - 2 * u) + 2 * (1 - u) / (M + 2 * u)) =
      8 * M * (M + 2) * (u' ^ 2 - u ^ 2) /
        (((M - 2 * u) * (M - 2 * u')) * ((M + 2 * u) * (M + 2 * u'))) := by
    field_simp
    ring
  have hnum : 0 ≤ 8 * M * (M + 2) * (u' ^ 2 - u ^ 2) := by
    have : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hM.le)
      (by linarith : (0:ℝ) ≤ M + 2)) this
    linarith
  have := div_nonneg hnum hden.le
  linarith

lemma sum_flip_invariant {d : ℕ} (f : ParityCube d → ℝ) (ν : Fin d) :
    ∑ s : ParityCube d, f (flipCube s ν) = ∑ s : ParityCube d, f s := by
  have hinv : Function.Involutive (fun s : ParityCube d ↦ flipCube s ν) :=
    fun s ↦ flipCube_flipCube s ν
  exact Equiv.sum_comp (Function.Involutive.toPerm _ hinv) f

/-- **Lemma 5.4 (one coordinate step).** Raising one cube coordinate `t_ν ↦ u' ≤ 1` does not decrease
    `a_μ(t; λ)` for `λ < 2` below the acoustic surface (`s_0(t) < λ`); proof by the parity-flip pairing
    `σ_+ ↔ σ_-` with the rational identities of `pair_bracket_offdiag` and `pair_bracket_diag`. -/
lemma cubeDiagA_coord_step {d : ℕ} (t : Fin d → ℝ) (ν : Fin d) (u' lam : ℝ) (μ : Fin d)
    (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1) (hu : t ν ≤ u') (hu1 : u' ≤ 1)
    (hlam : lam < 2) (h0 : cubeW t (zeroCube d) < lam) :
    cubeDiagA t lam μ ≤ cubeDiagA (Function.update t ν u') lam μ := by
  obtain ⟨t', ht'def⟩ : ∃ t' : Fin d → ℝ, t' = Function.update t ν u' := ⟨_, rfl⟩
  rw [← ht'def]
  have ht'κ : ∀ κ, κ ≠ ν → t' κ = t κ := fun κ h ↦ by rw [ht'def]; exact Function.update_of_ne h _ _
  have ht'ν : t' ν = u' := by rw [ht'def]; exact Function.update_self ν u' t
  have ht' : ∀ κ, 0 ≤ t' κ ∧ t' κ ≤ 1 := by
    intro κ
    by_cases h : κ = ν
    · rw [h, ht'ν]; exact ⟨le_trans (ht ν).1 hu, hu1⟩
    · rw [ht'κ κ h]; exact ht κ
  have htt' : ∀ κ, t κ ≤ t' κ := by
    intro κ
    by_cases h : κ = ν
    · rw [h, ht'ν]; exact hu
    · rw [ht'κ κ h]
  have hpair_false : ∀ s : ParityCube d, s ν = false →
      cubeT2 t s μ / (cubeW t s - lam) + cubeT2 t (flipCube s ν) μ / (cubeW t (flipCube s ν) - lam) ≤
        cubeT2 t' s μ / (cubeW t' s - lam) +
          cubeT2 t' (flipCube s ν) μ / (cubeW t' (flipCube s ν) - lam) := by
    intro s hsν
    have hfl : flipCube s ν ν = true := by rw [flipCube_apply_self, hsν]; rfl
    have hW1 := sum_diff_single
      (fun κ ↦ if flipCube s ν κ then 2 * (1 + t κ) else 2 * (1 - t κ))
      (fun κ ↦ if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)) ν
      (fun κ h ↦ by simp only [flipCube_apply_ne s ν κ h])
    have hW2 := sum_diff_single
      (fun κ ↦ if s κ then 2 * (1 + t' κ) else 2 * (1 - t' κ))
      (fun κ ↦ if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)) ν
      (fun κ h ↦ by simp only [ht'κ κ h])
    have hW3 := sum_diff_single
      (fun κ ↦ if flipCube s ν κ then 2 * (1 + t' κ) else 2 * (1 - t' κ))
      (fun κ ↦ if s κ then 2 * (1 + t κ) else 2 * (1 - t κ)) ν
      (fun κ h ↦ by simp only [flipCube_apply_ne s ν κ h, ht'κ κ h])
    simp only [hfl, hsν, ht'ν, ↓reduceIte, Bool.false_eq_true] at hW1 hW2 hW3
    change cubeW t (flipCube s ν) = cubeW t s + _ at hW1
    change cubeW t' s = cubeW t s + _ at hW2
    change cubeW t' (flipCube s ν) = cubeW t s + _ at hW3
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = cubeW t s + 2 * t ν - lam := ⟨_, rfl⟩
    have e0 : cubeW t s - lam = M - 2 * t ν := by rw [hMdef]; ring
    have e1 : cubeW t (flipCube s ν) - lam = M + 2 * t ν := by rw [hW1, hMdef]; ring
    have e2 : cubeW t' s - lam = M - 2 * u' := by rw [hW2, hMdef]; ring
    have e3 : cubeW t' (flipCube s ν) - lam = M + 2 * u' := by rw [hW3, hMdef]; ring
    have hM : 0 < M := by
      have h := cubeW_term_le t ht s ν
      simp only [hsν, ↓reduceIte, Bool.false_eq_true] at h
      rw [hMdef]; linarith
    have hP : 0 < (M - 2 * t ν) * (M - 2 * u') := by
      rw [← e0, ← e2]
      by_cases hs0 : s = zeroCube d
      · rw [hs0]
        have ha := cubeW_zero_anti t t' htt'
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have h1 := cubeW_nonzero_ge_two t ht s hs0
        have h2 := cubeW_nonzero_ge_two t' ht' s hs0
        exact mul_pos (by linarith) (by linarith)
    rw [e0, e1, e2, e3]
    by_cases hμ : μ = ν
    · rw [hμ]
      have n0 : cubeT2 t s ν = 2 * (1 + t ν) := by simp [cubeT2, hsν]
      have n1 : cubeT2 t (flipCube s ν) ν = 2 * (1 - t ν) := by simp [cubeT2, hfl]
      have n2 : cubeT2 t' s ν = 2 * (1 + u') := by simp [cubeT2, hsν, ht'ν]
      have n3 : cubeT2 t' (flipCube s ν) ν = 2 * (1 - u') := by simp [cubeT2, hfl, ht'ν]
      rw [n0, n1, n2, n3]
      exact pair_bracket_diag M (t ν) u' hM (ht ν).1 hu hP
    · have n1 : cubeT2 t (flipCube s ν) μ = cubeT2 t s μ := by
        simp only [cubeT2, flipCube_apply_ne s ν μ hμ]
      have n2 : cubeT2 t' s μ = cubeT2 t s μ := by simp only [cubeT2, ht'κ μ hμ]
      have n3 : cubeT2 t' (flipCube s ν) μ = cubeT2 t s μ := by
        simp only [cubeT2, flipCube_apply_ne s ν μ hμ, ht'κ μ hμ]
      have hC : 0 ≤ cubeT2 t s μ := by
        have h := ht μ
        unfold cubeT2; split_ifs <;> linarith
      rw [n1, n2, n3]
      exact pair_bracket_offdiag M (t ν) u' (cubeT2 t s μ) hM (ht ν).1 hu hC hP
  have hpt : ∀ s : ParityCube d,
      cubeT2 t s μ / (cubeW t s - lam) + cubeT2 t (flipCube s ν) μ / (cubeW t (flipCube s ν) - lam) ≤
        cubeT2 t' s μ / (cubeW t' s - lam) +
          cubeT2 t' (flipCube s ν) μ / (cubeW t' (flipCube s ν) - lam) := by
    intro s
    cases hsν : s ν
    · exact hpair_false s hsν
    · have h := hpair_false (flipCube s ν) (by rw [flipCube_apply_self, hsν]; rfl)
      rw [flipCube_flipCube] at h
      linarith
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) ↦ hpt s)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_flip_invariant (fun s ↦ cubeT2 t s μ / (cubeW t s - lam)) ν,
    sum_flip_invariant (fun s ↦ cubeT2 t' s μ / (cubeW t' s - lam)) ν] at hsum
  unfold cubeDiagA
  linarith


/-- Partial corner path `t^{(k)}`: the first `k` coordinates raised to `1`. -/
def stepCoord {d : ℕ} (t : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun κ ↦ if κ.val < k then 1 else t κ

/-- **Lemma 5.4 (integrated to the corner).** For `λ < 2` and `s_0(t) < λ` on `[0, 1]^d`,
    `a_μ(t; λ) ≤ a_μ(1; λ)`, stepping `t = t^{(0)} → t^{(1)} → ... → t^{(d)} = 1`. -/
lemma cubeDiagA_le_corner {d : ℕ} (t : Fin d → ℝ) (lam : ℝ) (μ : Fin d)
    (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1) (hlam : lam < 2) (h0 : cubeW t (zeroCube d) < lam) :
    cubeDiagA t lam μ ≤ cubeDiagA (fun _ : Fin d ↦ (1 : ℝ)) lam μ := by
  have hmem : ∀ k κ, 0 ≤ stepCoord t k κ ∧ stepCoord t k κ ≤ 1 := by
    intro k κ
    unfold stepCoord
    split_ifs
    · norm_num
    · exact ht κ
  have hge : ∀ k κ, t κ ≤ stepCoord t k κ := by
    intro k κ
    unfold stepCoord
    split_ifs
    · exact (ht κ).2
    · exact le_rfl
  have hstep : ∀ k, k ≤ d → cubeDiagA t lam μ ≤ cubeDiagA (stepCoord t k) lam μ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h : stepCoord t 0 = t := funext fun κ ↦ by simp [stepCoord]
      rw [h]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hkd : k < d := by omega
      have hupd : stepCoord t (k + 1) = Function.update (stepCoord t k) ⟨k, hkd⟩ 1 := by
        funext κ
        by_cases h : κ = ⟨k, hkd⟩
        · rw [h, Function.update_self]
          simp [stepCoord]
        · rw [Function.update_of_ne h]
          have hv : κ.val ≠ k := fun hv ↦ h (Fin.ext hv)
          unfold stepCoord
          by_cases hl : κ.val < k
          · simp [hl, show κ.val < k + 1 from by omega]
          · simp [hl, show ¬ κ.val < k + 1 from by omega]
      rw [hupd]
      have h0k : cubeW (stepCoord t k) (zeroCube d) < lam :=
        lt_of_le_of_lt (cubeW_zero_anti t _ (hge k)) h0
      exact le_trans ih' (cubeDiagA_coord_step _ _ 1 lam μ (hmem k) (hmem k _).2 le_rfl hlam h0k)
  have hfin : stepCoord t d = fun _ ↦ 1 := funext fun κ ↦ by simp [stepCoord, κ.isLt]
  have := hstep d le_rfl
  rwa [hfin] at this

lemma cubeCoord_zero {d : ℕ} : cubeCoord (fun _ : Fin d ↦ (0 : ℝ)) = fun _ ↦ 1 := by
  funext κ
  simp [cubeCoord, blochX, blochSigma]

lemma walshNormSq_nonneg {d : ℕ} (B : RealWalshField d) : 0 ≤ walshNormSq d B :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- **Theorem 6.1 (Walsh form, `λ < 2`).** If `0 < λ < 2` and the corner value `a_μ(1; λ) ≤ 0`
    for all `μ`, then `H_walsh(r)[B] ≥ λ ‖B‖^2` on the whole zone `[-π, π]^d`. -/
theorem walsh_full_zone_coercivity_below_two {d : ℕ} (lam : ℝ) (hlam0 : 0 < lam) (hlam2 : lam < 2)
    (hcorner : ∀ μ : Fin d, secularDiagA (fun _ : Fin d ↦ (0 : ℝ)) lam μ ≤ 0)
    (r : Fin d → ℝ) (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (B : RealWalshField d) (α : ℝ) (hB : inWalshFluctSubspace d r B α) :
    walshCurlEnergy d r B ≥ lam * walshNormSq d B := by
  have hN := walshNormSq_nonneg B
  have hac := walsh_acoustic_lower_bound d r hr B α hB
  by_cases hge : lam ≤ walshW r (zeroCube d)
  · have := mul_le_mul_of_nonneg_right hge hN
    linarith
  push Not at hge
  have hcc : ∀ κ, 0 ≤ cubeCoord r κ ∧ cubeCoord r κ ≤ 1 := cubeCoord_mem r hr
  have hcorner1 : ∀ μ, cubeDiagA (fun _ : Fin d ↦ (1 : ℝ)) lam μ ≤ 0 := by
    intro μ
    have h := hcorner μ
    rwa [secularDiagA_eq_cubeDiagA, cubeCoord_zero] at h
  have hdiag : ∀ μ, secularDiagA r lam μ ≤ 0 := by
    intro μ
    rw [secularDiagA_eq_cubeDiagA]
    have h0 : cubeW (cubeCoord r) (zeroCube d) < lam := by rw [← walshW_eq_cubeW]; exact hge
    exact le_trans (cubeDiagA_le_corner _ lam μ hcc hlam2 h0) (hcorner1 μ)
  by_cases hw0 : 0 < walshW r (zeroCube d)
  · have hopt : ∀ s : ParityCube d, s ≠ zeroCube d → lam < walshW r s := fun s hs ↦ by
      rw [walshW_eq_cubeW]; linarith [cubeW_nonzero_ge_two _ hcc s hs]
    exact (walsh_one_below_secular_coercivity r lam hr hw0 hge hopt B α hB).1 hdiag
  · have hw0z : walshW r (zeroCube d) ≤ 0 := not_lt.mp hw0
    have hr0 : r = fun _ ↦ 0 := by
      funext κ
      have hb := bloch_zone_bounds (hr κ).1 (hr κ).2
      have hle : blochX (r κ) ≤ walshW r (zeroCube d) := by
        unfold walshW
        have h := Finset.single_le_sum (f := fun μ ↦ (walshZ r (zeroCube d) μ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ)
        simpa [walshZ, zeroCube, blochX] using h
      exact hb.2.2.2.2.2.mp (le_antisymm (by linarith) hb.1)
    subst hr0
    exact walsh_zero_momentum_coercivity lam hlam0 (by linarith) hcorner B α hB

/-- Transfer of a full-zone Walsh bound to the position-space form on all of `ℝ^d`
    (periodicity `pos_periodic_modTwoPi` + unitary reduction `pos_to_walsh_fluct_reduction`). -/
theorem pos_coercivity_of_walsh {d : ℕ} (lam : ℝ)
    (hW : ∀ r : Fin d → ℝ, (∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi) →
      ∀ (B : RealWalshField d) (α : ℝ), inWalshFluctSubspace d r B α →
        walshCurlEnergy d r B ≥ lam * walshNormSq d B)
    (q : Fin d → ℝ) (A : ComplexLinkField d) (hA : inPosFluctSubspace d q A) :
    posCurlEnergy d q A ≥ lam * posNormSq d A := by
  have hper := pos_periodic_modTwoPi d q A
  have hAr := hper.1.mpr hA
  have hr : ∀ μ : Fin d, -Real.pi ≤ modTwoPi (q μ) ∧ modTwoPi (q μ) ≤ Real.pi :=
    fun μ ↦ ⟨(modTwoPi_props (q μ)).1, (modTwoPi_props (q μ)).2.1.le⟩
  obtain ⟨Br, Bi, ar, ai, hn, hc, hbr, hbi⟩ :=
    pos_to_walsh_fluct_reduction d (fun μ ↦ modTwoPi (q μ)) A hAr
  have h1 := hW _ hr Br ar hbr
  have h2 := hW _ hr Bi ai hbi
  rw [← hper.2, hc, hn]
  linarith


lemma sum_cube_succ {n : ℕ} (f : ParityCube (n + 1) → ℝ) :
    ∑ s : ParityCube (n + 1), f s =
      ∑ s : ParityCube n, (f (Matrix.vecCons false s) + f (Matrix.vecCons true s)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.sum_bool]
  rw [Finset.sum_add_distrib, add_comm]
  rfl

lemma cubeDiagA_corner_d2 (lam : ℝ) (μ : Fin 2) :
    secularDiagA (fun _ : Fin 2 ↦ (0 : ℝ)) lam μ = 4 * (1 / (0 - lam) + 1 / (4 - lam)) := by
  rw [secularDiagA_eq_cubeDiagA, cubeCoord_zero]
  unfold cubeDiagA
  simp only [sum_cube_succ, Fintype.sum_unique]
  fin_cases μ <;> simp [cubeT2, cubeW, Fin.sum_univ_two] <;> ring

lemma cubeDiagA_corner_d3 (lam : ℝ) (μ : Fin 3) :
    secularDiagA (fun _ : Fin 3 ↦ (0 : ℝ)) lam μ =
      4 * (1 / (0 - lam) + 2 / (4 - lam) + 1 / (8 - lam)) := by
  rw [secularDiagA_eq_cubeDiagA, cubeCoord_zero]
  unfold cubeDiagA
  simp only [sum_cube_succ, Fintype.sum_unique]
  fin_cases μ <;> simp [cubeT2, cubeW, Fin.sum_univ_three] <;> ring

lemma cubeDiagA_corner_d4 (lam : ℝ) (μ : Fin 4) :
    secularDiagA (fun _ : Fin 4 ↦ (0 : ℝ)) lam μ =
      4 * (1 / (0 - lam) + 3 / (4 - lam) + 3 / (8 - lam) + 1 / (12 - lam)) := by
  rw [secularDiagA_eq_cubeDiagA, cubeCoord_zero]
  unfold cubeDiagA
  simp only [sum_cube_succ, Fintype.sum_unique]
  fin_cases μ <;> simp [cubeT2, cubeW, Fin.sum_univ_four] <;> ring


/-- **Lemma 5.5 (`d = 4`).** `A_4(λ) := -1/λ + 3/(4-λ) + 3/(8-λ) + 1/(12-λ) = 0` at every root of
    `λ^2 - 12 λ + 8` in `(0, 4)`, by the identity `P_4 = -8 (x - 6)(x^2 - 12 x + 8)` (`zq7.awk` F2). -/
lemma corner4_root (K : ℝ) (hq : K ^ 2 - 12 * K + 8 = 0) (h0 : 0 < K) (h4 : K < 4) :
    1 / (0 - K) + 3 / (4 - K) + 3 / (8 - K) + 1 / (12 - K) = 0 := by
  have h1 : (0 : ℝ) - K ≠ 0 := by linarith
  have h2 : (4 : ℝ) - K ≠ 0 := by linarith
  have h3 : (8 : ℝ) - K ≠ 0 := by linarith
  have h5 : (12 : ℝ) - K ≠ 0 := by linarith
  have hid : 1 / (0 - K) + 3 / (4 - K) + 3 / (8 - K) + 1 / (12 - K) =
      (-8 * (K - 6) * (K ^ 2 - 12 * K + 8)) / ((0 - K) * (4 - K) * (8 - K) * (12 - K)) := by
    field_simp
    ring
  rw [hid, hq]
  simp

/-- **Lemma 5.5 (`d = 3`).** `A_3(λ) = -1/λ + 2/(4-λ) + 1/(8-λ) = 0` at every root of `λ^2 - 8 λ + 8`
    in `(0, 4)` (`P_3 = 4 (x^2 - 8 x + 8)`). -/
lemma corner3_root (K : ℝ) (hq : K ^ 2 - 8 * K + 8 = 0) (h0 : 0 < K) (h4 : K < 4) :
    1 / (0 - K) + 2 / (4 - K) + 1 / (8 - K) = 0 := by
  have h1 : (0 : ℝ) - K ≠ 0 := by linarith
  have h2 : (4 : ℝ) - K ≠ 0 := by linarith
  have h3 : (8 : ℝ) - K ≠ 0 := by linarith
  have hid : 1 / (0 - K) + 2 / (4 - K) + 1 / (8 - K) =
      (4 * (K ^ 2 - 8 * K + 8)) / ((0 - K) * (4 - K) * (8 - K)) := by
    field_simp
    ring
  rw [hid, hq]
  simp

/-- **Lemma 5.5 (`d = 2`).** `A_2(λ) = -1/λ + 1/(4-λ) ≤ 0` for `0 < λ ≤ 2` (`P_2 = -2 (x - 2)`). -/
lemma corner2_nonpos (x : ℝ) (h0 : 0 < x) (h2 : x ≤ 2) : 1 / (0 - x) + 1 / (4 - x) ≤ 0 := by
  have e : 1 / (0 - x) = -(1 / x) := by rw [zero_sub, div_neg]
  have h := one_div_le_one_div_of_le h0 (by linarith : x ≤ 4 - x)
  rw [e]; linarith

lemma sqrt2_facts : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 ∧
    (4 - 2 * Real.sqrt 2) ^ 2 - 8 * (4 - 2 * Real.sqrt 2) + 8 = 0 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  refine ⟨by nlinarith, by nlinarith, by linear_combination 4 * h2⟩

/-- The secular eigenvector at zero momentum: `B_μ(s) = t_μ(0, s) / (w(0, s) - λ)`. When every
    corner sum `a_μ(1; λ)` vanishes it lies in `K_walsh(0)` and attains `H = λ ‖B‖^2`. -/
theorem walsh_zero_momentum_attained {d : ℕ} (lam : ℝ) (hlam : 0 < lam) (hd : 0 < d)
    (hcorner : ∀ μ : Fin d, secularDiagA (fun _ : Fin d ↦ (0 : ℝ)) lam μ = 0) :
    ∃ B : RealWalshField d, inWalshFluctSubspace d (fun _ : Fin d ↦ (0 : ℝ)) B 0 ∧
      0 < walshNormSq d B ∧
      walshCurlEnergy d (fun _ : Fin d ↦ (0 : ℝ)) B = lam * walshNormSq d B := by
  set r0 : Fin d → ℝ := fun _ ↦ 0 with hr0
  set B : RealWalshField d := fun s μ ↦ walshT r0 s μ / (walshW r0 s - lam) with hBdef
  have hZT : ∀ s μ, walshZ r0 s μ * walshT r0 s μ = 0 := by
    intro s μ
    rw [walshZ_mul_walshT]
    simp [r0, blochChord]
  have hdiv : ∀ s, (∑ μ : Fin d, walshZ r0 s μ * B s μ) = 0 := by
    intro s
    refine Finset.sum_eq_zero (fun μ _ ↦ ?_)
    simp only [hBdef]
    rw [← mul_div_assoc, hZT, zero_div]
  have hwire : ∀ μ, (∑ s : ParityCube d, walshT r0 s μ * B s μ) = 0 := by
    intro μ
    rw [← hcorner μ]
    unfold secularDiagA
    refine Finset.sum_congr rfl (fun s _ ↦ ?_)
    simp only [hBdef]
    ring
  refine ⟨B, ⟨hwire, hdiv⟩, ?_, ?_⟩
  · have hsig0 : blochSigma 0 = 0 := by unfold blochSigma; simp
    have hgam0 : blochGamma 0 = 2 := by unfold blochGamma; simp
    have hw0 : walshW r0 (zeroCube d) = 0 := by
      unfold walshW walshZ zeroCube; simp [r0, hsig0]
    set μ0 : Fin d := ⟨0, hd⟩
    have hB0 : B (zeroCube d) μ0 = 2 / (0 - lam) := by
      simp only [hBdef, hw0]
      unfold walshT zeroCube; simp [r0, hgam0]
    have hpos : 0 < (B (zeroCube d) μ0) ^ 2 := by
      rw [hB0]
      have : (2 : ℝ) / (0 - lam) ≠ 0 := div_ne_zero (by norm_num) (by linarith)
      positivity
    have hin : (B (zeroCube d) μ0) ^ 2 ≤ ∑ μ : Fin d, (B (zeroCube d) μ) ^ 2 :=
      Finset.single_le_sum (f := fun μ ↦ (B (zeroCube d) μ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ μ0)
    have hout : (∑ μ : Fin d, (B (zeroCube d) μ) ^ 2) ≤ walshNormSq d B := by
      unfold walshNormSq
      exact Finset.single_le_sum (f := fun s ↦ ∑ μ : Fin d, (B s μ) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ _)
    linarith
  · have hterm : ∀ s μ, (walshW r0 s - lam) * (B s μ) ^ 2 =
        (walshT r0 s μ) ^ 2 / (walshW r0 s - lam) := by
      intro s μ
      simp only [hBdef]
      by_cases hx : walshW r0 s - lam = 0
      · rw [hx]; simp
      · field_simp
    have hE : walshCurlEnergy d r0 B = ∑ s : ParityCube d, walshW r0 s * ∑ μ : Fin d, (B s μ) ^ 2 := by
      unfold walshCurlEnergy
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      rw [hdiv s]; ring
    have hN : lam * walshNormSq d B = ∑ s : ParityCube d, lam * ∑ μ : Fin d, (B s μ) ^ 2 := by
      unfold walshNormSq; rw [Finset.mul_sum]
    have hD : ∑ s : ParityCube d, walshW r0 s * ∑ μ : Fin d, (B s μ) ^ 2 -
        ∑ s : ParityCube d, lam * ∑ μ : Fin d, (B s μ) ^ 2 =
        ∑ s : ParityCube d, ∑ μ : Fin d, (walshT r0 s μ) ^ 2 / (walshW r0 s - lam) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ ↦ ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
      rw [← hterm s μ]; ring
    have hC : ∑ s : ParityCube d, ∑ μ : Fin d, (walshT r0 s μ) ^ 2 / (walshW r0 s - lam) =
        ∑ μ : Fin d, secularDiagA r0 lam μ := by
      unfold secularDiagA; exact Finset.sum_comm
    have hz : ∑ μ : Fin d, secularDiagA r0 lam μ = 0 :=
      Finset.sum_eq_zero (fun μ _ ↦ hcorner μ)
    linarith


/-- `√7 ∈ (2.6457, 2.6458)`, hence `k₀ = 6 - 2√7 ∈ (0.7084, 0.7086)`. -/
lemma sqrt7_bounds : (26457 / 10000 : ℝ) < Real.sqrt 7 ∧ Real.sqrt 7 < 26458 / 10000 := by
  have h7 := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have h0 := Real.sqrt_nonneg 7
  constructor <;> nlinarith

lemma k0_bounds : (7084 / 10000 : ℝ) < 6 - 2 * Real.sqrt 7 ∧ 6 - 2 * Real.sqrt 7 < 7086 / 10000 := by
  have h := sqrt7_bounds
  constructor <;> linarith [h.1, h.2]

lemma k0_quadratic : (6 - 2 * Real.sqrt 7) ^ 2 - 12 * (6 - 2 * Real.sqrt 7) + 8 = 0 := by
  have h7 := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  nlinarith

lemma corner_d4_vanishes (μ : Fin 4) :
    secularDiagA (fun _ : Fin 4 ↦ (0 : ℝ)) (6 - 2 * Real.sqrt 7) μ = 0 := by
  have hK := k0_bounds
  rw [cubeDiagA_corner_d4, corner4_root _ k0_quadratic (by linarith [hK.1]) (by linarith [hK.2]),
    mul_zero]

lemma corner_d3_vanishes (μ : Fin 3) :
    secularDiagA (fun _ : Fin 3 ↦ (0 : ℝ)) (4 - 2 * Real.sqrt 2) μ = 0 := by
  obtain ⟨h1, h2, hq⟩ := sqrt2_facts
  rw [cubeDiagA_corner_d3, corner3_root _ hq (by linarith) (by linarith), mul_zero]

lemma corner_d2_vanishes (μ : Fin 2) :
    secularDiagA (fun _ : Fin 2 ↦ (0 : ℝ)) 2 μ = 0 := by
  rw [cubeDiagA_corner_d2]; norm_num

/-- `SN`: the false constant `18/25 = 0.72` makes the corner sum positive at `d = 4` (`zq7.awk` F3-SN),
    so the corner hypothesis of Theorem 6.1 refuses it. -/
lemma corner_d4_refuses_eighteen_over_twentyfive (μ : Fin 4) :
    0 < secularDiagA (fun _ : Fin 4 ↦ (0 : ℝ)) (18 / 25) μ := by
  rw [cubeDiagA_corner_d4]; norm_num

/-- Position-space attainment from a Walsh witness at zero momentum. -/
lemma pos_attained_of_walsh {d : ℕ} (lam : ℝ) (hlam : 0 < lam) (hd : 0 < d)
    (hcorner : ∀ μ : Fin d, secularDiagA (fun _ : Fin d ↦ (0 : ℝ)) lam μ = 0) :
    ∃ A : ComplexLinkField d, inPosFluctSubspace d (fun _ : Fin d ↦ (0 : ℝ)) A ∧
      0 < posNormSq d A ∧ posCurlEnergy d (fun _ : Fin d ↦ (0 : ℝ)) A = lam * posNormSq d A := by
  obtain ⟨B, hB, hpos, heq⟩ := walsh_zero_momentum_attained lam hlam hd hcorner
  have hw := walsh_to_pos_fluct_witness d (fun _ : Fin d ↦ (0 : ℝ)) B 0 hB
  refine ⟨_, hw.1, ?_, ?_⟩
  · rw [hw.2.1]; exact hpos
  · rw [hw.2.2, hw.2.1, heq]

/-- **Theorem 6.1 at `d = 4` / Stake `Z1`.** On the whole Brillouin zone `ℝ^4`,
    `H^{(4)}(q)[A] ≥ (6 - 2√7) ‖A‖^2` on `K^{(4)}(q)`, and the constant is attained at `q = 0`. -/
theorem claimz_Z1_full_zone_d4_coercivity :
    (∀ (q : Fin 4 → ℝ) (A : ComplexLinkField 4), inPosFluctSubspace 4 q A →
      posCurlEnergy 4 q A ≥ (6 - 2 * Real.sqrt 7) * posNormSq 4 A) ∧
    (∃ A : ComplexLinkField 4, inPosFluctSubspace 4 (fun _ : Fin 4 ↦ (0 : ℝ)) A ∧
      0 < posNormSq 4 A ∧
      posCurlEnergy 4 (fun _ : Fin 4 ↦ (0 : ℝ)) A = (6 - 2 * Real.sqrt 7) * posNormSq 4 A) := by
  have hK := k0_bounds
  refine ⟨fun q A hA ↦ ?_, pos_attained_of_walsh _ (by linarith [hK.1]) (by norm_num)
    corner_d4_vanishes⟩
  exact pos_coercivity_of_walsh _ (fun r hr B α hB ↦
    walsh_full_zone_coercivity_below_two _ (by linarith [hK.1]) (by linarith [hK.2])
      (fun μ ↦ (corner_d4_vanishes μ).le) r hr B α hB) q A hA

/-- `d = 2` on the zone: `H_walsh ≥ 2 ‖B‖^2`, as the limit of the `λ < 2` bounds. -/
theorem walsh_d2_full_zone (r : Fin 2 → ℝ) (hr : ∀ μ : Fin 2, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (B : RealWalshField 2) (α : ℝ) (hB : inWalshFluctSubspace 2 r B α) :
    walshCurlEnergy 2 r B ≥ 2 * walshNormSq 2 B := by
  have hlam : ∀ lam : ℝ, 0 < lam → lam < 2 → walshCurlEnergy 2 r B ≥ lam * walshNormSq 2 B :=
    fun lam h0 h2 ↦ walsh_full_zone_coercivity_below_two lam h0 h2
      (fun μ ↦ by rw [cubeDiagA_corner_d2]; nlinarith [corner2_nonpos lam h0 h2.le]) r hr B α hB
  have hN := walshNormSq_nonneg B
  by_contra hcon
  push Not at hcon
  have h1 := hlam 1 one_pos (by norm_num)
  have hNpos : 0 < walshNormSq 2 B := by linarith
  set H := walshCurlEnergy 2 r B
  set N := walshNormSq 2 B
  have hlt : H / (2 * N) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hge0 : 0 ≤ H / (2 * N) := div_nonneg (by linarith) (by linarith)
  have h2 := hlam (H / (2 * N) + 1) (by linarith) (by linarith)
  have e : (H / (2 * N) + 1) * N = H / 2 + N := by field_simp
  rw [e] at h2
  linarith

/-- **Stake `Z4`.** `d = 3`: `H^{(3)}(q) ≥ (4 - 2√2) ‖A‖^2` on `ℝ^3`, attained at `q = 0`;
    `d = 2`: `H^{(2)}(q) ≥ 2 ‖A‖^2` on `ℝ^2`, attained at `q = 0`. -/
theorem claimz_Z4_d2_and_d3_full_zone :
    (∀ (q : Fin 3 → ℝ) (A : ComplexLinkField 3), inPosFluctSubspace 3 q A →
      posCurlEnergy 3 q A ≥ (4 - 2 * Real.sqrt 2) * posNormSq 3 A) ∧
    (∃ A : ComplexLinkField 3, inPosFluctSubspace 3 (fun _ : Fin 3 ↦ (0 : ℝ)) A ∧
      0 < posNormSq 3 A ∧
      posCurlEnergy 3 (fun _ : Fin 3 ↦ (0 : ℝ)) A = (4 - 2 * Real.sqrt 2) * posNormSq 3 A) ∧
    (∀ (q : Fin 2 → ℝ) (A : ComplexLinkField 2), inPosFluctSubspace 2 q A →
      posCurlEnergy 2 q A ≥ 2 * posNormSq 2 A) ∧
    (∃ A : ComplexLinkField 2, inPosFluctSubspace 2 (fun _ : Fin 2 ↦ (0 : ℝ)) A ∧
      0 < posNormSq 2 A ∧ posCurlEnergy 2 (fun _ : Fin 2 ↦ (0 : ℝ)) A = 2 * posNormSq 2 A) := by
  obtain ⟨h1, h2, _⟩ := sqrt2_facts
  refine ⟨fun q A hA ↦ ?_, pos_attained_of_walsh _ (by linarith) (by norm_num) corner_d3_vanishes,
    fun q A hA ↦ ?_, pos_attained_of_walsh _ (by norm_num) (by norm_num) corner_d2_vanishes⟩
  · exact pos_coercivity_of_walsh _ (fun r hr B α hB ↦
      walsh_full_zone_coercivity_below_two _ (by linarith) (by linarith)
        (fun μ ↦ (corner_d3_vanishes μ).le) r hr B α hB) q A hA
  · exact pos_coercivity_of_walsh _ (fun r hr B α hB ↦ walsh_d2_full_zone r hr B α hB) q A hA


/-! ## Section 5. Lemma 8.5: the `zglobal` one-variable inequality, derivative-free -/

/-- `eps(w) = K - w/2` (`θ = 1/2`). -/
def zEps (K w : ℝ) : ℝ := K - w / 2

/-- `Delta_j(w) = 4 j - K - (3/2) w`. -/
def zDel (K j w : ℝ) : ℝ := 4 * j - K - 3 / 2 * w

/-- `Phi1(w) = ∑_{j=1}^{3} C(3, j) / Delta_j(w)`. -/
def zPhi1 (K w : ℝ) : ℝ := 3 / zDel K 1 w + 3 / zDel K 2 w + 1 / zDel K 3 w

/-- `Phi2(w) = ∑_{j=1}^{4} C(3, j-1) / Delta_j(w)`. -/
def zPhi2 (K w : ℝ) : ℝ := 1 / zDel K 1 w + 3 / zDel K 2 w + 3 / zDel K 3 w + 1 / zDel K 4 w

/-- `Psi(w) = 1/eps(w) - Phi1(w) - (w / (4 - w)) Phi2(w)`. -/
def zPsi (K w : ℝ) : ℝ := 1 / zEps K w - zPhi1 K w - w / (4 - w) * zPhi2 K w

/-- Lower slope bound `P(u) = (1/2) / eps(u)^2`. -/
def zP (K u : ℝ) : ℝ := (1 / 2) / (zEps K u) ^ 2

/-- Upper slope bound `N(v)`. -/
def zN (K v : ℝ) : ℝ :=
  3 / 2 * (3 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 + 1 / (zDel K 3 v) ^ 2) +
  4 / (4 - v) ^ 2 * zPhi2 K v +
  v / (4 - v) * (3 / 2 * (1 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 +
    3 / (zDel K 3 v) ^ 2 + 1 / (zDel K 4 v) ^ 2))

/-- Secant of `1/(c - k w)` from above. -/
lemma inv_aff_secant_le (c k a b v : ℝ) (hk : 0 ≤ k) (hab : a ≤ b) (hbv : b ≤ v)
    (hv : 0 < c - k * v) :
    1 / (c - k * b) - 1 / (c - k * a) ≤ (b - a) * (k / (c - k * v) ^ 2) := by
  have hb : c - k * v ≤ c - k * b := by nlinarith
  have ha : c - k * b ≤ c - k * a := by nlinarith
  have hb0 : 0 < c - k * b := lt_of_lt_of_le hv hb
  have ha0 : 0 < c - k * a := lt_of_lt_of_le hb0 ha
  have key : 1 / (c - k * b) - 1 / (c - k * a) = k * (b - a) / ((c - k * a) * (c - k * b)) := by
    field_simp
    ring
  rw [key, show (b - a) * (k / (c - k * v) ^ 2) = k * (b - a) / (c - k * v) ^ 2 by ring]
  apply div_le_div_of_nonneg_left (mul_nonneg hk (by linarith)) (pow_pos hv 2)
  nlinarith

/-- Secant of `1/(c - k w)` from below. -/
lemma inv_aff_secant_ge (c k u a b : ℝ) (hk : 0 ≤ k) (hua : u ≤ a) (hab : a ≤ b)
    (hb : 0 < c - k * b) :
    (b - a) * (k / (c - k * u) ^ 2) ≤ 1 / (c - k * b) - 1 / (c - k * a) := by
  have ha : c - k * b ≤ c - k * a := by nlinarith
  have hu : c - k * a ≤ c - k * u := by nlinarith
  have ha0 : 0 < c - k * a := lt_of_lt_of_le hb ha
  have hu0 : 0 < c - k * u := lt_of_lt_of_le ha0 hu
  have key : 1 / (c - k * b) - 1 / (c - k * a) = k * (b - a) / ((c - k * a) * (c - k * b)) := by
    field_simp
    ring
  rw [key, show (b - a) * (k / (c - k * u) ^ 2) = k * (b - a) / (c - k * u) ^ 2 by ring]
  apply div_le_div_of_nonneg_left (mul_nonneg hk (by linarith)) (mul_pos ha0 hb)
  nlinarith

/-- Monotonicity of `1/(c - k w)` (nondecreasing in `w` for `k ≥ 0`). -/
lemma inv_aff_mono (c k a b : ℝ) (hk : 0 ≤ k) (hab : a ≤ b) (hb : 0 < c - k * b) :
    1 / (c - k * a) ≤ 1 / (c - k * b) := by
  apply one_div_le_one_div_of_le hb
  nlinarith

lemma div_anti_pos (c x y : ℝ) (hc : 0 ≤ c) (hy : 0 < y) (hyx : y ≤ x) : c / x ≤ c / y :=
  div_le_div_of_nonneg_left hc hy hyx

lemma div_sq_anti_pos (c x y : ℝ) (hc : 0 ≤ c) (hy : 0 < y) (hyx : y ≤ x) :
    c / x ^ 2 ≤ c / y ^ 2 :=
  div_le_div_of_nonneg_left hc (pow_pos hy 2) (pow_le_pow_left₀ hy.le hyx 2)

/-- **Secant form of `Psi' ≥ P(u) - N(v)`** (no derivative, no mean value theorem):
    for `u ≤ a ≤ b ≤ v`, `Psi(b) - Psi(a) ≥ (b - a)(P(u) - N(v))`. -/
lemma zPsi_secant (K u a b v : ℝ) (hu0 : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hv4 : v < 4) (hbe : 0 < zEps K b) (hD1 : 0 < zDel K 1 v) :
    (b - a) * (zP K u - zN K v) ≤ zPsi K b - zPsi K a := by
  have eE : ∀ w, zEps K w = K - 1 / 2 * w := fun w ↦ by unfold zEps; ring
  have eD : ∀ j w, zDel K j w = (4 * j - K) - 3 / 2 * w := fun j w ↦ by unfold zDel; ring
  have hDv : ∀ j : ℝ, 1 ≤ j → 0 < zDel K j v := fun j hj ↦ by
    have := hD1; unfold zDel at this ⊢; linarith
  have hE := inv_aff_secant_ge K (1 / 2) u a b (by norm_num) hua hab (by rw [← eE]; exact hbe)
  rw [← eE, ← eE, ← eE] at hE
  have hDs : ∀ j : ℝ, 1 ≤ j →
      1 / zDel K j b - 1 / zDel K j a ≤ (b - a) * ((3 / 2) / (zDel K j v) ^ 2) := by
    intro j hj
    have h := inv_aff_secant_le (4 * j - K) (3 / 2) a b v (by norm_num) hab hbv
      (by rw [← eD]; exact hDv j hj)
    rwa [← eD, ← eD, ← eD] at h
  have hDm : ∀ j : ℝ, 1 ≤ j → 1 / zDel K j a ≤ 1 / zDel K j b := by
    intro j hj
    have hb' : 0 < zDel K j b := by have := hDv j hj; unfold zDel at this ⊢; linarith
    have h := inv_aff_mono (4 * j - K) (3 / 2) a b (by norm_num) hab (by rw [← eD]; exact hb')
    rwa [← eD, ← eD] at h
  have hDmv : ∀ j : ℝ, 1 ≤ j → 1 / zDel K j b ≤ 1 / zDel K j v := by
    intro j hj
    have h := inv_aff_mono (4 * j - K) (3 / 2) b v (by norm_num) hbv (by rw [← eD]; exact hDv j hj)
    rwa [← eD, ← eD] at h
  have hDpos : ∀ j : ℝ, 1 ≤ j → 0 < 1 / zDel K j b := by
    intro j hj
    have hb' : 0 < zDel K j b := by have := hDv j hj; unfold zDel at this ⊢; linarith
    positivity
  have eH : ∀ w : ℝ, w < 4 → w / (4 - w) = 4 * (1 / (4 - 1 * w)) - 1 := by
    intro w hw
    have : (4 : ℝ) - w ≠ 0 := by linarith
    have : (4 : ℝ) - 1 * w ≠ 0 := by linarith
    field_simp
    ring
  have ha4 : a < 4 := by linarith
  have hb4 : b < 4 := by linarith
  have h4v : 0 < 4 - 1 * v := by linarith
  have hH := inv_aff_secant_le 4 1 a b v (by norm_num) hab hbv h4v
  have hHm := inv_aff_mono 4 1 a b (by norm_num) hab (by linarith)
  have hHv := inv_aff_mono 4 1 a v (by norm_num) (le_trans hab hbv) h4v
  have hHa0 : 0 ≤ a / (4 - a) := div_nonneg (by linarith) (by linarith)
  have hHav : a / (4 - a) ≤ v / (4 - v) := by rw [eH a ha4, eH v hv4]; linarith
  have hHba : b / (4 - b) - a / (4 - a) ≤ (b - a) * (4 / (4 - v) ^ 2) := by
    rw [eH a ha4, eH b hb4]
    have : (b - a) * (4 / (4 - v) ^ 2) = 4 * ((b - a) * (1 / (4 - 1 * v) ^ 2)) := by ring
    rw [this]; linarith
  have hHba0 : 0 ≤ b / (4 - b) - a / (4 - a) := by rw [eH a ha4, eH b hb4]; linarith
  have hP2b0 : 0 ≤ zPhi2 K b := by
    unfold zPhi2
    have h1 := hDpos 1 le_rfl; have h2 := hDpos 2 (by norm_num)
    have h3 := hDpos 3 (by norm_num); have h4 := hDpos 4 (by norm_num)
    have e3 : 3 / zDel K 2 b = 3 * (1 / zDel K 2 b) := by ring
    have e3' : 3 / zDel K 3 b = 3 * (1 / zDel K 3 b) := by ring
    rw [e3, e3']; linarith
  have hP2bv : zPhi2 K b ≤ zPhi2 K v := by
    unfold zPhi2
    have h1 := hDmv 1 le_rfl; have h2 := hDmv 2 (by norm_num)
    have h3 := hDmv 3 (by norm_num); have h4 := hDmv 4 (by norm_num)
    have e : ∀ x : ℝ, 3 / x = 3 * (1 / x) := fun x ↦ by ring
    rw [e (zDel K 2 b), e (zDel K 3 b), e (zDel K 2 v), e (zDel K 3 v)]; linarith
  set S2 : ℝ := 3 / 2 * (1 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 +
    3 / (zDel K 3 v) ^ 2 + 1 / (zDel K 4 v) ^ 2) with hS2
  have hP2ba : zPhi2 K b - zPhi2 K a ≤ (b - a) * S2 := by
    unfold zPhi2
    have h1 := hDs 1 le_rfl; have h2 := hDs 2 (by norm_num)
    have h3 := hDs 3 (by norm_num); have h4 := hDs 4 (by norm_num)
    have e : ∀ x : ℝ, 3 / x = 3 * (1 / x) := fun x ↦ by ring
    rw [e (zDel K 2 b), e (zDel K 3 b), e (zDel K 2 a), e (zDel K 3 a), hS2]
    have : (b - a) * (3 / 2 * (1 / zDel K 1 v ^ 2 + 3 / zDel K 2 v ^ 2 + 3 / zDel K 3 v ^ 2 +
        1 / zDel K 4 v ^ 2)) =
        (b - a) * ((3 / 2) / (zDel K 1 v) ^ 2) + 3 * ((b - a) * ((3 / 2) / (zDel K 2 v) ^ 2)) +
        3 * ((b - a) * ((3 / 2) / (zDel K 3 v) ^ 2)) + (b - a) * ((3 / 2) / (zDel K 4 v) ^ 2) := by
      ring
    rw [this]; linarith
  have hP2ba0 : 0 ≤ zPhi2 K b - zPhi2 K a := by
    unfold zPhi2
    have h1 := hDm 1 le_rfl; have h2 := hDm 2 (by norm_num)
    have h3 := hDm 3 (by norm_num); have h4 := hDm 4 (by norm_num)
    have e : ∀ x : ℝ, 3 / x = 3 * (1 / x) := fun x ↦ by ring
    rw [e (zDel K 2 b), e (zDel K 3 b), e (zDel K 2 a), e (zDel K 3 a)]; linarith
  have hprod1 : (b / (4 - b) - a / (4 - a)) * zPhi2 K b ≤
      ((b - a) * (4 / (4 - v) ^ 2)) * zPhi2 K v :=
    mul_le_mul hHba hP2bv hP2b0 (le_trans hHba0 hHba)
  have hprod2 : a / (4 - a) * (zPhi2 K b - zPhi2 K a) ≤ v / (4 - v) * ((b - a) * S2) :=
    mul_le_mul hHav hP2ba hP2ba0 (le_trans hHa0 hHav)
  have h1 := hDs 1 le_rfl; have h2 := hDs 2 (by norm_num); have h3 := hDs 3 (by norm_num)
  have hsplit : zPsi K b - zPsi K a =
      (1 / zEps K b - 1 / zEps K a) -
      ((1 / zDel K 1 b - 1 / zDel K 1 a) * 3 + (1 / zDel K 2 b - 1 / zDel K 2 a) * 3 +
        (1 / zDel K 3 b - 1 / zDel K 3 a)) -
      ((b / (4 - b) - a / (4 - a)) * zPhi2 K b + a / (4 - a) * (zPhi2 K b - zPhi2 K a)) := by
    unfold zPsi zPhi1; ring
  have htarget : (b - a) * (zP K u - zN K v) =
      (b - a) * ((1 / 2) / (zEps K u) ^ 2) -
      ((b - a) * ((3 / 2) / (zDel K 1 v) ^ 2) * 3 + (b - a) * ((3 / 2) / (zDel K 2 v) ^ 2) * 3 +
        (b - a) * ((3 / 2) / (zDel K 3 v) ^ 2)) -
      (((b - a) * (4 / (4 - v) ^ 2)) * zPhi2 K v + v / (4 - v) * ((b - a) * S2)) := by
    unfold zP zN; rw [hS2]; ring
  rw [hsplit, htarget]
  linarith


/-- `P` is antitone in `K` while `eps > 0`. -/
lemma zP_anti_K (K K' u : ℝ) (hKK : K ≤ K') (he : 0 < zEps K u) : zP K' u ≤ zP K u := by
  unfold zP
  apply div_sq_anti_pos _ _ _ (by norm_num) he
  unfold zEps at he ⊢; linarith

/-- `N` is monotone in `(K, v)` while `Delta_1 > 0` and `v < 4`. -/
lemma zN_mono (K K' v v' : ℝ) (hKK : K ≤ K') (hv0 : 0 ≤ v) (hvv : v ≤ v') (hv4 : v' < 4)
    (hD : 0 < zDel K' 1 v') : zN K v ≤ zN K' v' := by
  have hDj : ∀ j : ℝ, 1 ≤ j → 0 < zDel K' j v' ∧ zDel K' j v' ≤ zDel K j v := by
    intro j hj
    unfold zDel at hD ⊢
    constructor <;> linarith
  have hs : ∀ (c j : ℝ), 0 ≤ c → 1 ≤ j → c / (zDel K j v) ^ 2 ≤ c / (zDel K' j v') ^ 2 :=
    fun c j hc hj ↦ div_sq_anti_pos c _ _ hc (hDj j hj).1 (hDj j hj).2
  have hi : ∀ (c j : ℝ), 0 ≤ c → 1 ≤ j → c / zDel K j v ≤ c / zDel K' j v' :=
    fun c j hc hj ↦ div_anti_pos c _ _ hc (hDj j hj).1 (hDj j hj).2
  have hpos : ∀ (c j : ℝ), 0 ≤ c → 1 ≤ j → 0 ≤ c / zDel K j v := fun c j hc hj ↦
    div_nonneg hc (le_trans (hDj j hj).1.le (hDj j hj).2)
  have hpos2 : ∀ (c j : ℝ), 0 ≤ c → 1 ≤ j → 0 ≤ c / (zDel K j v) ^ 2 := fun c j hc hj ↦
    div_nonneg hc (sq_nonneg _)
  have h4 : 4 / (4 - v) ^ 2 ≤ 4 / (4 - v') ^ 2 :=
    div_sq_anti_pos 4 _ _ (by norm_num) (by linarith) (by linarith)
  have h4p : 0 ≤ 4 / (4 - v) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hh : v / (4 - v) ≤ v' / (4 - v') := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hhp : 0 ≤ v / (4 - v) := div_nonneg hv0 (by linarith)
  have hP2 : zPhi2 K v ≤ zPhi2 K' v' := by
    unfold zPhi2
    linarith [hi 1 1 (by norm_num) le_rfl, hi 3 2 (by norm_num) (by norm_num),
      hi 3 3 (by norm_num) (by norm_num), hi 1 4 (by norm_num) (by norm_num)]
  have hP2p : 0 ≤ zPhi2 K v := by
    unfold zPhi2
    linarith [hpos 1 1 (by norm_num) le_rfl, hpos 3 2 (by norm_num) (by norm_num),
      hpos 3 3 (by norm_num) (by norm_num), hpos 1 4 (by norm_num) (by norm_num)]
  have hA : 3 / 2 * (3 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 + 1 / (zDel K 3 v) ^ 2) ≤
      3 / 2 * (3 / (zDel K' 1 v') ^ 2 + 3 / (zDel K' 2 v') ^ 2 + 1 / (zDel K' 3 v') ^ 2) := by
    linarith [hs 3 1 (by norm_num) le_rfl, hs 3 2 (by norm_num) (by norm_num),
      hs 1 3 (by norm_num) (by norm_num)]
  have hB : (1 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 + 3 / (zDel K 3 v) ^ 2 +
      1 / (zDel K 4 v) ^ 2) ≤
      (1 / (zDel K' 1 v') ^ 2 + 3 / (zDel K' 2 v') ^ 2 + 3 / (zDel K' 3 v') ^ 2 +
      1 / (zDel K' 4 v') ^ 2) := by
    linarith [hs 1 1 (by norm_num) le_rfl, hs 3 2 (by norm_num) (by norm_num),
      hs 3 3 (by norm_num) (by norm_num), hs 1 4 (by norm_num) (by norm_num)]
  have hBp : 0 ≤ (1 / (zDel K 1 v) ^ 2 + 3 / (zDel K 2 v) ^ 2 + 3 / (zDel K 3 v) ^ 2 +
      1 / (zDel K 4 v) ^ 2) := by
    linarith [hpos2 1 1 (by norm_num) le_rfl, hpos2 3 2 (by norm_num) (by norm_num),
      hpos2 3 3 (by norm_num) (by norm_num), hpos2 1 4 (by norm_num) (by norm_num)]
  have hm1 := mul_le_mul h4 hP2 hP2p (le_trans h4p h4)
  have hm2 := mul_le_mul hh (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (mul_nonneg (by norm_num) hBp) (le_trans hhp hh)
  unfold zN
  linarith

/-- The seven exact interval facts of `zglobal.awk` (`G3`), at the rational upper end `K = 0.7086`. -/
lemma zglobal_seven_intervals :
    zN (7086 / 10000) (1 / 5) < zP (7086 / 10000) 0 ∧
    zN (7086 / 10000) (2 / 5) < zP (7086 / 10000) (1 / 5) ∧
    zN (7086 / 10000) (3 / 5) < zP (7086 / 10000) (2 / 5) ∧
    zN (7086 / 10000) (4 / 5) < zP (7086 / 10000) (3 / 5) ∧
    zN (7086 / 10000) 1 < zP (7086 / 10000) (4 / 5) ∧
    zN (7086 / 10000) (6 / 5) < zP (7086 / 10000) 1 ∧
    zN (7086 / 10000) (14172 / 10000) < zP (7086 / 10000) (6 / 5) := by
  unfold zN zP zPhi2 zEps zDel
  norm_num

/-- `zglobal` sighted negative (`SN6`): at `θ = 3/4` (the constant `3/16`) the slope at `w = 0` is
    already negative, `P(0) = (1/4)/k₀² < (7/4) ∑_{j=1}^{3} C(3, j)/(4j - k₀)² ≤ N(0)`. -/
lemma zglobal_sighted_negative_theta_three_quarters :
    (1 / 4) / (6 - 2 * Real.sqrt 7) ^ 2 <
      7 / 4 * (3 / (4 - (6 - 2 * Real.sqrt 7)) ^ 2 + 3 / (8 - (6 - 2 * Real.sqrt 7)) ^ 2 +
        1 / (12 - (6 - 2 * Real.sqrt 7)) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := k0_bounds
  set K := 6 - 2 * Real.sqrt 7
  have hL : (1 / 4) / K ^ 2 ≤ (1 / 4) / (7084 / 10000 : ℝ) ^ 2 :=
    div_sq_anti_pos _ _ _ (by norm_num) (by norm_num) hlo.le
  have h1 : 3 / (4 - 7084 / 10000 : ℝ) ^ 2 ≤ 3 / (4 - K) ^ 2 :=
    div_sq_anti_pos _ _ _ (by norm_num) (by linarith) (by linarith)
  have h2 : 3 / (8 - 7084 / 10000 : ℝ) ^ 2 ≤ 3 / (8 - K) ^ 2 :=
    div_sq_anti_pos _ _ _ (by norm_num) (by linarith) (by linarith)
  have h3 : 1 / (12 - 7084 / 10000 : ℝ) ^ 2 ≤ 1 / (12 - K) ^ 2 :=
    div_sq_anti_pos _ _ _ (by norm_num) (by linarith) (by linarith)
  have hnum : (1 / 4) / (7084 / 10000 : ℝ) ^ 2 <
      7 / 4 * (3 / (4 - 7084 / 10000 : ℝ) ^ 2 + 3 / (8 - 7084 / 10000 : ℝ) ^ 2 +
        1 / (12 - 7084 / 10000 : ℝ) ^ 2) := by norm_num
  linarith


lemma zPsi_zero (K : ℝ) (hq : K ^ 2 - 12 * K + 8 = 0) (h0 : 0 < K) (h4 : K < 4) :
    zPsi K 0 = 0 := by
  have h := corner4_root K hq h0 h4
  have e : zPsi K 0 = -(1 / (0 - K) + 3 / (4 - K) + 3 / (8 - K) + 1 / (12 - K)) := by
    unfold zPsi zPhi1 zPhi2 zEps zDel
    ring
  rw [e, h, neg_zero]

/-- One partition step of Lemma 8.5 (clamped at `w`). -/
lemma zPsi_step (K u v w : ℝ) (hK : 7084 / 10000 < K ∧ K < 7086 / 10000)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * K) (hPN : zN K v < zP K u) (hw : w < 2 * K) :
    zPsi K (min w u) ≤ zPsi K (min w v) := by
  by_cases hwu : w ≤ u
  · rw [min_eq_left hwu, min_eq_left (le_trans hwu huv)]
  · push Not at hwu
    rw [min_eq_right hwu.le]
    have hb1 : u ≤ min w v := le_min hwu.le huv
    have hb2 : min w v ≤ v := min_le_right _ _
    have hb3 : min w v ≤ w := min_le_left _ _
    have hsec := zPsi_secant K u u (min w v) v hu0 le_rfl hb1 hb2 (by linarith)
      (by unfold zEps; linarith) (by unfold zDel; linarith)
    have : 0 ≤ (min w v - u) * (zP K u - zN K v) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Interval transfer from the rational end `K' = 0.7086` to the true `k₀`. -/
lemma zPN_transfer (K u v v' : ℝ) (hK : 7084 / 10000 < K ∧ K < 7086 / 10000)
    (_hu0 : 0 ≤ u) (hu : u ≤ 6 / 5) (hv0 : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 14172 / 10000)
    (hnum : zN (7086 / 10000) v' < zP (7086 / 10000) u) : zN K v < zP K u := by
  have h1 := zN_mono K (7086 / 10000) v v' hK.2.le hv0 hvv (by linarith)
    (by unfold zDel; linarith)
  have h2 := zP_anti_K K (7086 / 10000) u hK.2.le (by unfold zEps; linarith)
  linarith

/-- **Lemma 8.5.** `Psi(w) > 0` for `0 < w < 2 k₀`, `k₀ = 6 - 2√7`: `Psi(0) = 0` (Lemma 5.5) and the
    seven exact interval facts of `zglobal.awk` on `[0, 1/5, 2/5, 3/5, 4/5, 1, 6/5, 2 k₀]`. -/
theorem zglobal_lemma_8_5 (w : ℝ) (hw0 : 0 < w) (hw : w < 2 * (6 - 2 * Real.sqrt 7)) :
    0 < zPsi (6 - 2 * Real.sqrt 7) w := by
  have hK := k0_bounds
  set K := 6 - 2 * Real.sqrt 7 with hKdef
  have hq : K ^ 2 - 12 * K + 8 = 0 := k0_quadratic
  have hP0 := zPsi_zero K hq (by linarith [hK.1]) (by linarith [hK.2])
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := zglobal_seven_intervals
  have t1 := zPN_transfer K 0 (1 / 5) (1 / 5) hK le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) n1
  have t2 := zPN_transfer K (1 / 5) (2 / 5) (2 / 5) hK (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) n2
  have t3 := zPN_transfer K (2 / 5) (3 / 5) (3 / 5) hK (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) n3
  have t4 := zPN_transfer K (3 / 5) (4 / 5) (4 / 5) hK (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) n4
  have t5 := zPN_transfer K (4 / 5) 1 1 hK (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) n5
  have t6 := zPN_transfer K 1 (6 / 5) (6 / 5) hK (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) n6
  have t7 := zPN_transfer K (6 / 5) (2 * K) (14172 / 10000) hK (by norm_num) le_rfl
    (by linarith [hK.1]) (by linarith [hK.2]) le_rfl n7
  have s2 := zPsi_step K (1 / 5) (2 / 5) w hK (by norm_num) (by norm_num) (by linarith [hK.1]) t2 hw
  have s3 := zPsi_step K (2 / 5) (3 / 5) w hK (by norm_num) (by norm_num) (by linarith [hK.1]) t3 hw
  have s4 := zPsi_step K (3 / 5) (4 / 5) w hK (by norm_num) (by norm_num) (by linarith [hK.1]) t4 hw
  have s5 := zPsi_step K (4 / 5) 1 w hK (by norm_num) (by norm_num) (by linarith [hK.1]) t5 hw
  have s6 := zPsi_step K 1 (6 / 5) w hK (by norm_num) (by norm_num) (by linarith [hK.1]) t6 hw
  have s7 := zPsi_step K (6 / 5) (2 * K) w hK (by norm_num) (by linarith [hK.1]) le_rfl t7 hw
  rw [min_eq_left hw.le] at s7
  have hb0 : 0 < min w (1 / 5) := lt_min hw0 (by norm_num)
  have hsec := zPsi_secant K 0 0 (min w (1 / 5)) (1 / 5) le_rfl le_rfl hb0.le (min_le_right _ _)
    (by norm_num) (by unfold zEps; have := min_le_left w (1 / 5); linarith)
    (by unfold zDel; linarith [hK.2])
  have hfirst : 0 < (min w (1 / 5) - 0) * (zP K 0 - zN K (1 / 5)) :=
    mul_pos (by linarith) (by linarith)
  linarith


/-- Number of `true` bits `|S|` of a cube vertex, as a real. -/
def cubeCnt {d : ℕ} (s : ParityCube d) : ℝ := ∑ κ : Fin d, if s κ then 1 else 0

lemma cubeW_ge_cnt {d : ℕ} (t : Fin d → ℝ) (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1) (s : ParityCube d) :
    4 * cubeCnt s - cubeW t (zeroCube d) ≤ cubeW t s := by
  unfold cubeW cubeCnt zeroCube
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun κ _ ↦ ?_)
  have h := ht κ
  by_cases hs : s κ <;> simp [hs] <;> linarith

lemma cubeCnt_ge_one {d : ℕ} (s : ParityCube d) (hs : s ≠ zeroCube d) : 1 ≤ cubeCnt s := by
  have hex : ∃ κ : Fin d, s κ = true := by
    by_contra hall
    push Not at hall
    apply hs
    funext κ
    simpa [zeroCube] using hall κ
  obtain ⟨κ, hκ⟩ := hex
  unfold cubeCnt
  have h := Finset.single_le_sum (f := fun κ ↦ if s κ then (1 : ℝ) else 0)
    (fun κ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ κ)
  simp only [hκ, ↓reduceIte] at h
  exact h

lemma cubeCnt_zero {d : ℕ} : cubeCnt (zeroCube d) = 0 := by
  simp [cubeCnt, zeroCube]

/-- Grouping of the `16` vertices of `{0,1}^4` by `|S|` (`C(3, j)` without `μ`, `C(3, j-1)` with `μ`). -/
lemma cube_sum_cnt_d4 (t : Fin 4 → ℝ) (K w : ℝ) (μ : Fin 4) :
    ∑ s : ParityCube 4, cubeT2 t s μ / zDel K (cubeCnt s) w =
      2 * (1 + t μ) * (1 / zDel K 0 w + zPhi1 K w) + 2 * (1 - t μ) * zPhi2 K w := by
  simp only [sum_cube_succ, Fintype.sum_unique, cubeCnt, Fin.sum_univ_four]
  fin_cases μ <;> simp [cubeT2, zPhi1, zPhi2, zDel] <;> ring


lemma zone_eq_zero_of_w0_nonpos {d : ℕ} (r : Fin d → ℝ)
    (hr : ∀ μ : Fin d, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi) (h : walshW r (zeroCube d) ≤ 0) :
    r = fun _ ↦ 0 := by
  funext κ
  have hb := bloch_zone_bounds (hr κ).1 (hr κ).2
  have hle : blochX (r κ) ≤ walshW r (zeroCube d) := by
    unfold walshW
    have h := Finset.single_le_sum (f := fun μ ↦ (walshZ r (zeroCube d) μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ κ)
    simpa [walshZ, zeroCube, blochX] using h
  exact hb.2.2.2.2.2.mp (le_antisymm (by linarith) hb.1)

/-- **Theorem 8.4 (secular half).** For `0 < w = s_min(t) < 2 k₀` and `λ = k₀ + w/2`,
    `a_μ(t; λ) ≤ -y_μ Psi(w) < 0` on `{0,1}^4`. -/
lemma cubeDiagA_dispersion_d4 (t : Fin 4 → ℝ) (ht : ∀ κ, 0 ≤ t κ ∧ t κ ≤ 1) (μ : Fin 4)
    (hw0 : 0 < cubeW t (zeroCube 4)) (hw2 : cubeW t (zeroCube 4) < 2 * (6 - 2 * Real.sqrt 7)) :
    cubeDiagA t ((6 - 2 * Real.sqrt 7) + cubeW t (zeroCube 4) / 2) μ < 0 := by
  have hK := k0_bounds
  set K := 6 - 2 * Real.sqrt 7 with hKdef
  set w := cubeW t (zeroCube 4) with hwdef
  set lam := K + w / 2 with hlamdef
  have hPsi := zglobal_lemma_8_5 w hw0 hw2
  rw [← hKdef] at hPsi
  have hDelpos : ∀ j : ℝ, 1 ≤ j → 0 < zDel K j w := fun j hj ↦ by
    unfold zDel; linarith [hK.2]
  have hDle : ∀ s : ParityCube 4, zDel K (cubeCnt s) w ≤ cubeW t s - lam := fun s ↦ by
    have := cubeW_ge_cnt t ht s
    unfold zDel; rw [hlamdef]; linarith
  have hT : ∀ s : ParityCube 4, 0 ≤ cubeT2 t s μ := fun s ↦ by
    have h := ht μ
    unfold cubeT2; split_ifs <;> linarith
  set g : ParityCube 4 → ℝ := fun s ↦ cubeT2 t s μ / zDel K (cubeCnt s) w with hgdef
  have hrest : ∑ s ∈ Finset.univ.erase (zeroCube 4), cubeT2 t s μ / (cubeW t s - lam) ≤
      ∑ s ∈ Finset.univ.erase (zeroCube 4), g s := by
    refine Finset.sum_le_sum (fun s hs ↦ ?_)
    have hne := Finset.ne_of_mem_erase hs
    exact div_le_div_of_nonneg_left (hT s) (hDelpos _ (cubeCnt_ge_one s hne)) (hDle s)
  have hfull : ∑ s ∈ Finset.univ.erase (zeroCube 4), g s =
      ∑ s : ParityCube 4, g s - g (zeroCube 4) := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (zeroCube 4))]; ring
  have hT0 : cubeT2 t (zeroCube 4) μ = 2 * (1 + t μ) := by simp [cubeT2, zeroCube]
  have hg0 : g (zeroCube 4) = 2 * (1 + t μ) / zDel K 0 w := by
    simp only [hgdef, cubeCnt_zero, hT0]
  have hgsum : ∑ s : ParityCube 4, g s =
      2 * (1 + t μ) * (1 / zDel K 0 w + zPhi1 K w) + 2 * (1 - t μ) * zPhi2 K w :=
    cube_sum_cnt_d4 t K w μ
  have hf0 : cubeT2 t (zeroCube 4) μ / (cubeW t (zeroCube 4) - lam) =
      -(2 * (1 + t μ) / zEps K w) := by
    rw [hT0, ← hwdef, hlamdef, show w - (K + w / 2) = -(zEps K w) by unfold zEps; ring, div_neg]
  have hsplit : cubeDiagA t lam μ = cubeT2 t (zeroCube 4) μ / (cubeW t (zeroCube 4) - lam) +
      ∑ s ∈ Finset.univ.erase (zeroCube 4), cubeT2 t s μ / (cubeW t s - lam) := by
    unfold cubeDiagA
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroCube 4))]
  have hx : 2 * (1 - t μ) ≤ w := by
    have h := cubeW_term_le t ht (zeroCube 4) μ
    simpa [zeroCube] using h
  have hw4 : w < 4 := by linarith [hK.2]
  have hP2 : 0 ≤ zPhi2 K w := by
    unfold zPhi2
    have h1 := hDelpos 1 le_rfl; have h2 := hDelpos 2 (by norm_num)
    have h3 := hDelpos 3 (by norm_num); have h4 := hDelpos 4 (by norm_num)
    positivity
  have hxy : 2 * (1 - t μ) ≤ 2 * (1 + t μ) * (w / (4 - w)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith
  have hxP : 2 * (1 - t μ) * zPhi2 K w ≤ 2 * (1 + t μ) * (w / (4 - w)) * zPhi2 K w :=
    mul_le_mul_of_nonneg_right hxy hP2
  have hy : 0 < 2 * (1 + t μ) := by linarith [(ht μ).1]
  have hyPsi : 0 < 2 * (1 + t μ) * zPsi K w := mul_pos hy hPsi
  have eyPsi : 2 * (1 + t μ) * zPsi K w = 2 * (1 + t μ) / zEps K w -
      2 * (1 + t μ) * zPhi1 K w - 2 * (1 + t μ) * (w / (4 - w)) * zPhi2 K w := by
    unfold zPsi; ring
  have ecomb : 2 * (1 + t μ) * (1 / zDel K 0 w + zPhi1 K w) + 2 * (1 - t μ) * zPhi2 K w -
      2 * (1 + t μ) / zDel K 0 w = 2 * (1 + t μ) * zPhi1 K w + 2 * (1 - t μ) * zPhi2 K w := by
    ring
  rw [hsplit, hf0]
  have := hrest
  rw [hfull, hgsum, hg0] at this
  linarith

/-- **Theorem 8.4 (Walsh form).** On `[-π, π]^4`, `H_walsh(r)[B] ≥ (k₀ + s_min(r)/2) ‖B‖^2`. -/
theorem walsh_secular_dispersion_d4 (r : Fin 4 → ℝ) (hr : ∀ μ : Fin 4, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi)
    (B : RealWalshField 4) (α : ℝ) (hB : inWalshFluctSubspace 4 r B α) :
    walshCurlEnergy 4 r B ≥ ((6 - 2 * Real.sqrt 7) + walshW r (zeroCube 4) / 2) * walshNormSq 4 B := by
  have hK := k0_bounds
  set K := 6 - 2 * Real.sqrt 7 with hKdef
  set w := walshW r (zeroCube 4) with hwdef
  have hN := walshNormSq_nonneg B
  have hac := walsh_acoustic_lower_bound 4 r hr B α hB
  rw [← hwdef] at hac
  by_cases hw2 : 2 * K ≤ w
  · have := mul_le_mul_of_nonneg_right (show K + w / 2 ≤ w by linarith) hN
    linarith
  push Not at hw2
  by_cases hw0 : 0 < w
  · have hcc := cubeCoord_mem r hr
    have hweq : cubeW (cubeCoord r) (zeroCube 4) = w := (walshW_eq_cubeW r _).symm
    have hopt : ∀ s : ParityCube 4, s ≠ zeroCube 4 → K + w / 2 < walshW r s := fun s hs ↦ by
      rw [walshW_eq_cubeW]
      have h1 := cubeW_ge_cnt (cubeCoord r) hcc s
      have h2 := cubeCnt_ge_one s hs
      rw [hweq] at h1
      linarith [hK.2]
    have hdiag : ∀ μ, secularDiagA r (K + w / 2) μ ≤ 0 := fun μ ↦ by
      rw [secularDiagA_eq_cubeDiagA]
      have h := cubeDiagA_dispersion_d4 (cubeCoord r) hcc μ (by rw [hweq]; exact hw0)
        (by rw [hweq]; exact hw2)
      rw [hweq] at h
      exact h.le
    exact (walsh_one_below_secular_coercivity r (K + w / 2) hr hw0 (by linarith) hopt B α hB).1 hdiag
  · have hr0 := zone_eq_zero_of_w0_nonpos r hr (not_lt.mp hw0)
    have hw00 : w = 0 := le_antisymm (not_lt.mp hw0) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    rw [hw00, zero_div, add_zero]
    subst hr0
    exact walsh_zero_momentum_coercivity K (by linarith [hK.1]) (by linarith [hK.2])
      (fun μ ↦ (corner_d4_vanishes μ).le) B α hB


lemma posNormSq_nonneg {d : ℕ} (A : ComplexLinkField d) : 0 ≤ posNormSq d A :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))

/-- **Theorem 8.4 / Stake `Z2`.** For every `q ∈ ℝ^4` and `A ∈ K^{(4)}(q)`:
    `H^{(4)}(q)[A] - (6 - 2√7) ‖A‖^2 ≥ (1/8) ∑_μ (2 sin(q_μ/2))^2 ‖A‖^2`
    (in fact `κ(q) ≥ κ(0) + s_min(q)/2`, with `κ(0) = 6 - 2√7` attained by `claimz_Z1`). -/
theorem claimz_Z2_global_dispersion :
    ∀ (q : Fin 4 → ℝ) (A : ComplexLinkField 4), inPosFluctSubspace 4 q A →
      posCurlEnergy 4 q A - (6 - 2 * Real.sqrt 7) * posNormSq 4 A ≥
        (1 / 8 : ℝ) * (∑ μ : Fin 4, blochChord (q μ) ^ 2) * posNormSq 4 A := by
  intro q A hA
  set K := 6 - 2 * Real.sqrt 7 with hKdef
  set r : Fin 4 → ℝ := fun μ ↦ modTwoPi (q μ) with hrdef
  have hper := pos_periodic_modTwoPi 4 q A
  have hAr := hper.1.mpr hA
  have hr : ∀ μ : Fin 4, -Real.pi ≤ r μ ∧ r μ ≤ Real.pi :=
    fun μ ↦ ⟨(modTwoPi_props (q μ)).1, (modTwoPi_props (q μ)).2.1.le⟩
  obtain ⟨Br, Bi, ar, ai, hn, hc, hbr, hbi⟩ := pos_to_walsh_fluct_reduction 4 r A hAr
  set w := walshW r (zeroCube 4) with hwdef
  have h1 := walsh_secular_dispersion_d4 r hr Br ar hbr
  have h2 := walsh_secular_dispersion_d4 r hr Bi ai hbi
  rw [← hKdef, ← hwdef] at h1 h2
  have hmain : posCurlEnergy 4 q A ≥ (K + w / 2) * posNormSq 4 A := by
    rw [← hper.2, hc, hn, mul_add]
    linarith
  have hchord : ∀ μ : Fin 4, blochChord (q μ) ^ 2 ≤ 4 * blochX (r μ) := by
    intro μ
    have hper_c : blochChord (r μ) ^ 2 = blochChord (q μ) ^ 2 := by
      simp only [hrdef]
      unfold modTwoPi
      exact blochChord_sq_sub_int_two_pi _ _
    rw [← hper_c, (bloch_trig_identities (r μ)).2.2]
    have hx : 0 ≤ blochX (r μ) := sq_nonneg _
    nlinarith
  have hwsum : w = ∑ μ : Fin 4, blochX (r μ) := by
    rw [hwdef]; unfold walshW walshZ zeroCube blochX; simp
  have hsum : (1 / 8 : ℝ) * (∑ μ : Fin 4, blochChord (q μ) ^ 2) ≤ w / 2 := by
    have := Finset.sum_le_sum (fun μ (_ : μ ∈ Finset.univ) ↦ hchord μ)
    rw [← Finset.mul_sum, ← hwsum] at this
    linarith
  have hN := posNormSq_nonneg A
  have hprod := mul_le_mul_of_nonneg_right hsum hN
  have e : (K + w / 2) * posNormSq 4 A = K * posNormSq 4 A + w / 2 * posNormSq 4 A := by ring
  linarith

/-- **`zq7.awk` F4 / `claimZ.md` §8.2 (`KA7`).** Exact `ℚ(√7)` corner secular derivatives at `d = 4`,
    `k₀ = 6 - 2√7`: `β = 56√7 / 9`, `a_λ = 28 / 3`, `α = (128 + 8√7) / 9`, `β < α`, and sharp local
    corner dispersion constant `β / (8 a_λ) = √7 / 12`. -/
theorem claimz_Z2_corner_derivatives_q7 :
    let k0 := 6 - 2 * Real.sqrt 7
    let D0 := -k0
    let D1 := 4 - k0
    let D2 := 8 - k0
    let D3 := 12 - k0
    let D4 := 16 - k0
    let beta := 8 * (1 / D0 ^ 2 + 1 / D1 ^ 2 - 1 / D2 ^ 2 - 1 / D3 ^ 2)
    let a_lam := 4 * (1 / D0 ^ 2 + 3 / D1 ^ 2 + 3 / D2 ^ 2 + 1 / D3 ^ 2)
    let alpha := 2 * ((D1 / D0 ^ 2 - 1 / D1) + 3 * (D2 / D1 ^ 2 - 1 / D2) +
      3 * (D3 / D2 ^ 2 - 1 / D3) + (D4 / D3 ^ 2 - 1 / D4))
    beta = 56 * Real.sqrt 7 / 9 ∧
    a_lam = 28 / 3 ∧
    alpha = (128 + 8 * Real.sqrt 7) / 9 ∧
    beta < alpha ∧
    beta / (8 * a_lam) = Real.sqrt 7 / 12 := by
  have hs := sqrt7_bounds
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  dsimp only
  have hD0 : -(6 - 2 * Real.sqrt 7) ≠ 0 := by linarith [hs.1, hs.2]
  have hD1 : 4 - (6 - 2 * Real.sqrt 7) ≠ 0 := by linarith [hs.1, hs.2]
  have hD2 : 8 - (6 - 2 * Real.sqrt 7) ≠ 0 := by linarith [hs.1, hs.2]
  have hD3 : 12 - (6 - 2 * Real.sqrt 7) ≠ 0 := by linarith [hs.1, hs.2]
  have hD4 : 16 - (6 - 2 * Real.sqrt 7) ≠ 0 := by linarith [hs.1, hs.2]
  have i0 : 1 / (-(6 - 2 * Real.sqrt 7)) = -(6 + 2 * Real.sqrt 7) / 8 := by
    rw [div_eq_div_iff hD0 (by norm_num)]; nlinarith [h7]
  have i1 : 1 / (4 - (6 - 2 * Real.sqrt 7)) = (1 + Real.sqrt 7) / 12 := by
    rw [div_eq_div_iff hD1 (by norm_num)]; nlinarith [h7]
  have i2 : 1 / (8 - (6 - 2 * Real.sqrt 7)) = (Real.sqrt 7 - 1) / 12 := by
    rw [div_eq_div_iff hD2 (by norm_num)]; nlinarith [h7]
  have i3 : 1 / (12 - (6 - 2 * Real.sqrt 7)) = (3 - Real.sqrt 7) / 4 := by
    rw [div_eq_div_iff hD3 (by norm_num)]; nlinarith [h7]
  have i4 : 1 / (16 - (6 - 2 * Real.sqrt 7)) = (5 - Real.sqrt 7) / 36 := by
    rw [div_eq_div_iff hD4 (by norm_num)]; nlinarith [h7]
  have e_sq : ∀ x : ℝ, 1 / x ^ 2 = (1 / x) ^ 2 := fun x ↦ by ring
  have e_num : ∀ a x : ℝ, a / x ^ 2 = a * (1 / x) ^ 2 := fun a x ↦ by ring
  have hbeta : 8 * (1 / (-(6 - 2 * Real.sqrt 7)) ^ 2 + 1 / (4 - (6 - 2 * Real.sqrt 7)) ^ 2 -
      1 / (8 - (6 - 2 * Real.sqrt 7)) ^ 2 - 1 / (12 - (6 - 2 * Real.sqrt 7)) ^ 2) =
      56 * Real.sqrt 7 / 9 := by
    simp only [e_sq, i0, i1, i2, i3]; nlinarith [h7]
  have halam : 4 * (1 / (-(6 - 2 * Real.sqrt 7)) ^ 2 + 3 / (4 - (6 - 2 * Real.sqrt 7)) ^ 2 +
      3 / (8 - (6 - 2 * Real.sqrt 7)) ^ 2 + 1 / (12 - (6 - 2 * Real.sqrt 7)) ^ 2) = 28 / 3 := by
    simp only [e_sq, e_num, i0, i1, i2, i3]; nlinarith [h7]
  have halpha : 2 * (((4 - (6 - 2 * Real.sqrt 7)) / (-(6 - 2 * Real.sqrt 7)) ^ 2 -
      1 / (4 - (6 - 2 * Real.sqrt 7))) +
      3 * ((8 - (6 - 2 * Real.sqrt 7)) / (4 - (6 - 2 * Real.sqrt 7)) ^ 2 -
        1 / (8 - (6 - 2 * Real.sqrt 7))) +
      3 * ((12 - (6 - 2 * Real.sqrt 7)) / (8 - (6 - 2 * Real.sqrt 7)) ^ 2 -
        1 / (12 - (6 - 2 * Real.sqrt 7))) +
      ((16 - (6 - 2 * Real.sqrt 7)) / (12 - (6 - 2 * Real.sqrt 7)) ^ 2 -
        1 / (16 - (6 - 2 * Real.sqrt 7)))) = (128 + 8 * Real.sqrt 7) / 9 := by
    simp only [e_num, i0, i1, i2, i3, i4]
    ring_nf
    rw [show Real.sqrt 7 ^ 3 = Real.sqrt 7 ^ 2 * Real.sqrt 7 by ring, h7]
    ring
  refine ⟨hbeta, halam, halpha, ?_, ?_⟩
  · rw [hbeta, halpha]; linarith [hs.2]
  · rw [hbeta, halam]; ring

end
end Aperanton.ClaimZ
