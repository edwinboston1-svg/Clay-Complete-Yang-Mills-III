/-
  Aperanton/DiscriminantEigen.lean

  `Δ` IS AN EIGENFORM OF THE HECKE OPERATOR OF EVERY PRIME (MORDELL 1917), ITS COEFFICIENTS ARE MULTIPLICATIVE, AND ITS
  `L`-FUNCTION HAS ITS EULER PRODUCT, ITS CONTINUATION AND ITS FUNCTIONAL EQUATION.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 13.2, items T4 to T7, staked at 568ee8c63e before this file existed.  Seat iii-6f, 2026-11-16.
  It is step R1 of the head item of 13.1 (the law of `Δ` at every prime); it does not prove that law: the trace formula
  (R2) and Deuring's count (R3) are open.

  `tau n` is the `n`-th coefficient of the `q`-expansion of `Δ` (Mathlib's `CuspForm.discriminant`), a complex number.

  WHAT THIS FILE PROVES.
    T4  `heckeMF_delta`: `T_p Δ = tau p • Δ` for every prime `p`; `tau_hecke_eigen`:
        `heckeOp p (p ^ 11) 1 tau = tau p • tau`.
    T5  `tau_mul_of_coprime`: `tau (m * n) = tau m * tau n` for coprime `m`, `n`; `tau_prime_pow`:
        `tau (p ^ n) = heckeSeq (tau p) (p ^ 11) n`.
    T6  `tau_summable`: the Dirichlet series of `tau` converges absolutely on `7 < Re s`; `tau_eulerProduct`: there it is
        `∏_p (1 - tau p * p^(-s) + p^11 * (p^(-s))^2)⁻¹`; `LSeries_tau_eq_L`: its sum is Mathlib's `ModularForm.L` of `Δ`;
        `differentiable_LDelta`: that function is differentiable on `ℂ`; `LambdaDelta_functional_equation`:
        `Λ (12 - s) = Λ s`; `LDelta_eq_LambdaDelta`: `L s = Λ s * (2 / Gammaℂ s)`, by definition.
    T7  `heckeMF_E`: `T_p E_k = (1 + p^(k-1)) • E_k` at every even `k ≥ 4`, by the bridge T3 and `sigmaSeq_eigen`;
        `heckeMF_E_of_rank_one`: the same when the space has rank one, by a road that does not use T3 (the limit at `i∞`
        of each term of T0); `heckeMF_E₄_limit`, `heckeMF_E₆_limit`.
    K11 `tau_two : tau 2 = -24`, `tau_three : tau 3 = 252`, from `Δ = (E₄³ - E₆²) / 1728` and the coefficients of `E₄`, `E₆`.

  Textbook mathematics (Mordell 1917, Hecke 1937), W = 0: the claim is the build.  No theorem here is a reciprocity law.
-/
module

public import Mathlib
public import Aperanton.HeckeLevelOne
public import Aperanton.HeckeEulerProduct
public import Aperanton.HeckeSigmaEigen

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.DiscriminantEigen

open UpperHalfPlane ModularForm Filter EisensteinSeries
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.HeckeEuler Aperanton.HeckeSigma

noncomputable section

/-! ### Coefficients -/

/-- The coefficients of the `q`-expansion of a modular form of level one. -/
def coeffSeq {k : ℤ} (f : ModularForm 𝒮ℒ k) : ℕ → ℂ :=
  fun n => PowerSeries.coeff n (qExpansion 1 f)

theorem coeffSeq_smul {k : ℤ} (c : ℂ) (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    coeffSeq (c • f) n = c * coeffSeq f n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := c • f)
    (c := fun m => c * coeffSeq f m)
    (fun τ => by
      have h := (hasSum_coeff f τ).mul_left c
      have e : (fun m : ℕ => (c * coeffSeq f m) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
          = fun m => c * (PowerSeries.coeff m (qExpansion 1 f) *
              Function.Periodic.qParam 1 (τ : ℂ) ^ m) := by
        funext m
        change c * coeffSeq f m * Function.Periodic.qParam 1 (τ : ℂ) ^ m
          = c * (coeffSeq f m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
        ring
      rw [e]
      exact h) n).symm

/-! ### `Δ` and its coefficients -/

/-- `Δ` as a modular form of weight 12 and level one. -/
def deltaMF : ModularForm 𝒮ℒ 12 := CuspForm.toModularFormₗ CuspForm.discriminant

theorem coe_deltaMF : (⇑deltaMF : ℍ → ℂ) = ModularForm.discriminant := rfl

theorem deltaMF_isCuspForm : IsCuspForm deltaMF :=
  CuspForm.isCuspForm_toModularFormₗ CuspForm.discriminant

/-- The Ramanujan function: the coefficients of `Δ`. -/
def tau : ℕ → ℂ := coeffSeq deltaMF

theorem tau_zero : tau 0 = 0 :=
  (isCuspForm_iff_coeffZero_eq_zero deltaMF).mp deltaMF_isCuspForm

theorem tau_one : tau 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one

/-! ### T4: Mordell's theorem -/

/-- **T4 (Mordell 1917).** `Δ` is an eigenform of the Hecke operator of every prime, with eigenvalue `tau p`. -/
theorem heckeMF_delta (p : ℕ) [hp : Fact p.Prime] : heckeMF p 12 deltaMF = tau p • deltaMF := by
  have hcusp : IsCuspForm (heckeMF p 12 deltaMF) := heckeMF_isCuspForm p 12 deltaMF_isCuspForm
  have h0 := (isCuspForm_iff_coeffZero_eq_zero _).mp hcusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (toCuspForm (heckeMF p 12 deltaMF) h0)
  have hfun : heckeMF p 12 deltaMF = c • deltaMF := by
    ext z
    exact (congrArg (fun g : CuspForm 𝒮ℒ 12 => g z) hc).symm
  have h1 : coeffSeq (heckeMF p 12 deltaMF) 1 = tau p := by
    unfold coeffSeq
    rw [qExpansion_heckeMF, heckeOp_one_apply, mul_one,
      ifNeg (by rw [Nat.dvd_one]; exact hp.out.ne_one), add_zero]
    rfl
  have h2 := coeffSeq_smul c deltaMF 1
  rw [← hfun, h1] at h2
  have hc' : c = tau p := by
    rw [h2]
    change c = c * tau 1
    rw [tau_one, mul_one]
  rw [hfun, hc']

theorem zpow_twelve_sub_one (x : ℂ) : x ^ ((12 : ℤ) - 1) = x ^ 11 := by
  rw [show ((12 : ℤ) - 1) = ((11 : ℕ) : ℤ) by norm_num, zpow_natCast]

/-- **T4, on sequences.** `tau` is an eigen-sequence of the operator of every prime, with `c = p ^ 11`. -/
theorem tau_hecke_eigen (p : ℕ) [Fact p.Prime] :
    heckeOp p ((p : ℂ) ^ 11) 1 tau = tau p • tau := by
  funext n
  have h := qExpansion_heckeMF p 12 deltaMF n
  rw [zpow_twelve_sub_one] at h
  have h2 : PowerSeries.coeff n (qExpansion 1 (heckeMF p 12 deltaMF)) = tau p * tau n := by
    rw [heckeMF_delta]
    exact coeffSeq_smul (tau p) deltaMF n
  rw [Pi.smul_apply, smul_eq_mul, ← h2, h]
  rfl

/-! ### T5: multiplicativity and the recursion, through the kernel's own theorems -/

/-- **T5.** `tau` is multiplicative. -/
theorem tau_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) : tau (m * n) = tau m * tau n :=
  eigen_multiplicative (c := fun p => (p : ℂ) ^ 11) (lam := tau)
    (fun p hp => by
      have : Fact p.Prime := ⟨hp⟩
      exact tau_hecke_eigen p) tau_one m n h

/-- **T5.** At the powers of a prime, `tau` is the Hecke sequence of `tau p` and `p ^ 11`. -/
theorem tau_prime_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    tau (p ^ n) = heckeSeq (tau p) ((p : ℂ) ^ 11) n := by
  rw [heckeOp_eigen_coeff hp.out.two_le (tau_hecke_eigen p) n, tau_one, mul_one]

/-! ### T6: the `L`-function of `Δ` -/

theorem tau_isBigO : tau =O[atTop] fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) - 1) := by
  have h := CuspFormClass.qExpansion_isBigO (k := 12) (Γ := 𝒮ℒ) CuspForm.discriminant
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  have e : (((12 : ℤ) : ℝ) / 2) = (7 : ℝ) - 1 := by norm_num
  rw [e] at h
  exact h

/-- **T6.** The Dirichlet series of `tau` converges absolutely on `7 < Re s`. -/
theorem tau_summable {s : ℂ} (hs : 7 < s.re) : LSeriesSummable tau s :=
  LSeriesSummable_of_isBigO_rpow hs tau_isBigO

/-- **T6.** The Euler product of the `L`-series of `Δ`. -/
theorem tau_eulerProduct {s : ℂ} (hs : 7 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        (1 - tau p * (p : ℂ) ^ (-s) + (p : ℂ) ^ 11 * ((p : ℂ) ^ (-s)) ^ 2)⁻¹)
      (LSeries tau s) :=
  hecke_LSeries_eulerProduct (c := fun p => (p : ℂ) ^ 11) (lam := tau)
    (fun p hp => by
      have : Fact p.Prime := ⟨hp⟩
      exact tau_hecke_eigen p) tau_one
    (by
      intro h0
      rw [h0, Complex.zero_re] at hs
      linarith) (tau_summable hs)

/-- Mathlib's `L`-function of `Δ`. -/
def LDelta : ℂ → ℂ := ModularForm.L (k := 12) (by norm_num) CuspForm.discriminant

/-- Mathlib's completed `L`-function of `Δ`. -/
def LambdaDelta : ℂ → ℂ := ModularForm.Λ (k := 12) (by norm_num) CuspForm.discriminant

/-- **T6.** The function with the functional equation completes the one with the Euler product. -/
theorem LDelta_eq_LambdaDelta (s : ℂ) : LDelta s = LambdaDelta s * (2 / Complex.Gammaℂ s) := rfl

/-- **T6.** On `7 < Re s` the `L`-series of `tau` is Mathlib's `L`-function of `Δ`. -/
theorem LSeries_tau_eq_L {s : ℂ} (hs : 7 < s.re) : LSeries tau s = LDelta s := by
  have hk : (0 : ℤ) < 12 := by norm_num
  have hs' : ((12 : ℤ) : ℝ) / 2 + 1 < s.re := by
    have e : ((12 : ℤ) : ℝ) / 2 + 1 = 7 := by norm_num
    rw [e]
    exact hs
  have h := CuspForm.hasSum_L hk CuspForm.discriminant hs'
  rw [Subgroup.strictWidthInfty_SL2Z, Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have e : (fun n : ℕ => LSeries.term tau s n)
      = fun n => PowerSeries.coeff n (qExpansion 1 CuspForm.discriminant) / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [LSeries.term_zero]
      change (0 : ℂ) = tau 0 / _
      rw [tau_zero, zero_div]
    · rw [LSeries.term_of_ne_zero hn.ne']
      rfl
  unfold LSeries
  rw [e]
  exact h.tsum_eq

/-- **T6.** Mathlib's `L`-function of `Δ` is differentiable on the whole plane. -/
theorem differentiable_LDelta : Differentiable ℂ LDelta :=
  CuspForm.differentiable_L (k := 12) (by norm_num) CuspForm.discriminant

/-- **T6.** The functional equation of the completed `L`-function of `Δ`. -/
theorem LambdaDelta_functional_equation (s : ℂ) : LambdaDelta (12 - s) = LambdaDelta s := by
  have hk : (0 : ℤ) < 12 := by norm_num
  have hstrong := CuspForm.isStrongFEPair hk CuspForm.discriminant
  have hfe := (ModularForm.weakFEPair hk CuspForm.discriminant).functional_equation s
  have hg : (ModularForm.weakFEPair hk CuspForm.discriminant).g
      = (ModularForm.weakFEPair hk CuspForm.discriminant).f := by
    funext t
    rw [ModularForm.weakFEPair_g, ModularForm.weakFEPair_f, ModularForm.coe_translate]
    exact congrFun ModularForm.discriminant_S_invariant _
  have hsymm : (ModularForm.weakFEPair hk CuspForm.discriminant).symm.Λ
      = (ModularForm.weakFEPair hk CuspForm.discriminant).Λ := by
    rw [hstrong.symm_Λ_eq, hstrong.Λ_eq, hg]
  have hI : Complex.I ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, show (12 : ℕ) = 4 * 3 from rfl,
      pow_mul, Complex.I_pow_four, one_pow]
  have h12 : (((12 : ℤ) : ℝ) : ℂ) = 12 := by norm_num
  rw [hsymm, ModularForm.weakFEPair_k, ModularForm.weakFEPair_ε, hI, one_smul, h12] at hfe
  exact hfe

/-! ### K11: `tau 2` and `tau 3`, from `Δ = (E₄³ - E₆²) / 1728` -/

/-- `E₄³ - E₆²` as a modular form of weight 12. -/
def e4e6 : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

theorem e4e6_apply (z : ℍ) : e4e6 z = E₄ z ^ 3 - E₆ z ^ 2 := by
  simp only [e4e6, ModularForm.coe_mcast, ModularForm.coe_pow, sub_apply, Pi.pow_apply]

theorem e4e6_qExpansion :
    qExpansion 1 e4e6 = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ -
      qExpansion 1 E₆ * qExpansion 1 E₆ := by
  simp only [e4e6, FunLike.coe_sub, ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  ring

theorem e4e6_eq : e4e6 = (1728 : ℂ) • deltaMF := by
  ext z
  rw [e4e6_apply]
  change _ = (1728 : ℂ) * ModularForm.discriminant z
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
  ring

theorem E4_coeff_zero : PowerSeries.coeff 0 (qExpansion 1 E₄) = 1 :=
  E_qExpansion_coeff_zero _ ⟨2, rfl⟩

theorem E6_coeff_zero : PowerSeries.coeff 0 (qExpansion 1 E₆) = 1 :=
  E_qExpansion_coeff_zero _ ⟨3, rfl⟩

theorem E4_coeff_two : PowerSeries.coeff 2 (qExpansion 1 E₄) = 2160 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel,
    show ArithmeticFunction.sigma 3 2 = 9 by decide]

theorem E4_coeff_three : PowerSeries.coeff 3 (qExpansion 1 E₄) = 6720 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel,
    show ArithmeticFunction.sigma 3 3 = 28 by decide]

theorem E6_coeff_two : PowerSeries.coeff 2 (qExpansion 1 E₆) = -16632 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel,
    show ArithmeticFunction.sigma 5 2 = 33 by decide]

theorem E6_coeff_three : PowerSeries.coeff 3 (qExpansion 1 E₆) = -122976 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel,
    show ArithmeticFunction.sigma 5 3 = 244 by decide]

/-- **K11.** `tau 2 = -24`, derived from `Δ = (E₄³ - E₆²) / 1728`. -/
theorem tau_two : tau 2 = -24 := by
  have h := coeffSeq_smul (1728 : ℂ) deltaMF 2
  rw [← e4e6_eq] at h
  have h2 : coeffSeq e4e6 2 = -41472 := by
    unfold coeffSeq
    rw [e4e6_qExpansion]
    norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      -PowerSeries.coeff_zero_eq_constantCoeff, E4_coeff_zero, E6_coeff_zero,
      ModularForm.E₄_qExpansion_coeff_one, ModularForm.E₆_qExpansion_coeff_one, E4_coeff_two,
      E6_coeff_two]
  rw [h2] at h
  change coeffSeq deltaMF 2 = -24
  linear_combination (-1 / 1728 : ℂ) * h

/-- **K11.** `tau 3 = 252`, derived from `Δ = (E₄³ - E₆²) / 1728`. -/
theorem tau_three : tau 3 = 252 := by
  have h := coeffSeq_smul (1728 : ℂ) deltaMF 3
  rw [← e4e6_eq] at h
  have h3 : coeffSeq e4e6 3 = 435456 := by
    unfold coeffSeq
    rw [e4e6_qExpansion]
    norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
      -PowerSeries.coeff_zero_eq_constantCoeff, E4_coeff_zero, E6_coeff_zero,
      ModularForm.E₄_qExpansion_coeff_one, ModularForm.E₆_qExpansion_coeff_one, E4_coeff_two,
      E6_coeff_two, E4_coeff_three, E6_coeff_three]
  rw [h3] at h
  change coeffSeq deltaMF 3 = 252
  linear_combination (-1 / 1728 : ℂ) * h

/-! ### T7: the control, on the Eisenstein series -/

theorem zpow_natCast_sub_one (x : ℂ) {k : ℕ} (hk : 1 ≤ k) : x ^ ((k : ℤ) - 1) = x ^ (k - 1) := by
  rw [← Nat.cast_pred hk, zpow_natCast]

/-- **T7, by the bridge.** `E_k` is an eigenform of the Hecke operator of every prime, with eigenvalue
`1 + p ^ (k - 1)`: T3 and the eigen-sequence of the divisor sums (S2). -/
theorem heckeMF_E (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    heckeMF p (k : ℤ) (E hk) = (1 + (p : ℂ) ^ (k - 1)) • E hk := by
  rw [← ModularForm.qExpansion_inj one_pos one_mem_strictPeriods_SL]
  ext n
  change coeffSeq (heckeMF p (k : ℤ) (E hk)) n = coeffSeq ((1 + (p : ℂ) ^ (k - 1)) • E hk) n
  rw [coeffSeq_smul]
  unfold coeffSeq
  rw [qExpansion_heckeMF, zpow_natCast_sub_one _ (by omega), heckeOp_one_apply]
  have hσ := congrFun (sigmaSeq_eigen ℂ (k - 1) hp.out) n
  rw [heckeOp_one_apply, Pi.smul_apply, smul_eq_mul] at hσ
  unfold sigmaSeq at hσ
  simp only [E_qExpansion_coeff hk hk2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpn : p * n ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero hn.ne'
    rw [ifNeg hpn, ifNeg hn.ne']
    by_cases hd : p ∣ n
    · have hq : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hp.out.pos).ne'
      rw [ifPos hd, ifNeg hq]
      rw [ifPos hd] at hσ
      linear_combination (-(2 * (k : ℂ) / bernoulli k)) * hσ
    · rw [ifNeg hd]
      rw [ifNeg hd] at hσ
      linear_combination (-(2 * (k : ℂ) / bernoulli k)) * hσ

section Limit

variable (p : ℕ) [hp : Fact p.Prime]

theorem tendsto_matD_smul : Tendsto (fun z : ℍ => matD p • z) atImInfty atImInfty := by
  have h : (UpperHalfPlane.im ∘ fun z : ℍ => matD p • z) = fun z => (p : ℝ) * z.im := by
    funext z
    have := congrArg Complex.im (coe_matD_smul p z)
    simpa using this
  rw [atImInfty, tendsto_comap_iff, h]
  exact Tendsto.const_mul_atTop (natCast_real_pos p) tendsto_comap

theorem tendsto_matV_smul (m : ℤ) : Tendsto (fun z : ℍ => matV p m • z) atImInfty atImInfty := by
  have h : (UpperHalfPlane.im ∘ fun z : ℍ => matV p m • z) = fun z => z.im / (p : ℝ) := by
    funext z
    have := congrArg Complex.im (coe_matV_smul p m z)
    simpa [Complex.div_natCast_im] using this
  rw [atImInfty, tendsto_comap_iff, h]
  exact Tendsto.atTop_div_const (natCast_real_pos p) tendsto_comap

/-- The limit at `i∞` of `heckeFun p k f`, term by term. -/
theorem tendsto_heckeFun (k : ℤ) {f : ℍ → ℂ} {L : ℂ} (hf : Tendsto f atImInfty (𝓝 L)) :
    Tendsto (heckeFun p k f) atImInfty
      (𝓝 ((p : ℂ) ^ (k - 1) * L + (p : ℂ)⁻¹ * ∑ _b ∈ Finset.range p, L)) := by
  have h := ((hf.comp (tendsto_matD_smul p)).const_mul ((p : ℂ) ^ (k - 1))).add
    ((tendsto_finsetSum (Finset.range p)
      fun b _ => hf.comp (tendsto_matV_smul p (b : ℤ))).const_mul ((p : ℂ)⁻¹))
  exact h.congr fun z => (heckeFun_apply p k f z).symm

/-- **T7, by a road that does not use the bridge.** When the space of modular forms of weight `k` has rank one, `E_k`
is an eigenform and the eigenvalue is read from the limit at `i∞` of each term of T0. -/
theorem heckeMF_E_of_rank_one {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k)
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = 1) :
    heckeMF p (k : ℤ) (E hk) = (1 + (p : ℂ) ^ ((k : ℤ) - 1)) • E hk := by
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = 1 :=
    Module.finrank_eq_of_rank_eq (by rw [hrank, Nat.cast_one])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (E hk) (E_ne_zero hk hk2)).mp hfin
    (heckeMF p (k : ℤ) (E hk))
  have hlimE : Tendsto (E hk : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty hk hk2
  have h1 : Tendsto (heckeMF p (k : ℤ) (E hk) : ℍ → ℂ) atImInfty
      (𝓝 ((p : ℂ) ^ ((k : ℤ) - 1) * 1 + (p : ℂ)⁻¹ * ∑ _b ∈ Finset.range p, (1 : ℂ))) :=
    tendsto_heckeFun p (k : ℤ) hlimE
  have h2 : Tendsto (heckeMF p (k : ℤ) (E hk) : ℍ → ℂ) atImInfty (𝓝 (c * 1)) := by
    rw [← hc]
    exact hlimE.const_mul c
  have hval := tendsto_nhds_unique h1 h2
  have hp0 := natCast_complex_ne_zero p
  have hc' : c = 1 + (p : ℂ) ^ ((k : ℤ) - 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_one, mul_one,
      inv_mul_cancel₀ hp0] at hval
    rw [← hval]
    ring
  rw [← hc, hc']

/-- **T7 at weight 4, by the limit.** -/
theorem heckeMF_E₄_limit : heckeMF p 4 E₄ = (1 + (p : ℂ) ^ 3) • E₄ := by
  have h := heckeMF_E_of_rank_one p (k := 4) (by norm_num) ⟨2, rfl⟩
    ModularForm.levelOne_weight_four_rank_one
  rw [zpow_natCast_sub_one _ (by norm_num)] at h
  exact h

/-- **T7 at weight 6, by the limit.** -/
theorem heckeMF_E₆_limit : heckeMF p 6 E₆ = (1 + (p : ℂ) ^ 5) • E₆ := by
  have h := heckeMF_E_of_rank_one p (k := 6) (by norm_num) ⟨3, rfl⟩
    ModularForm.levelOne_weight_six_rank_one
  rw [zpow_natCast_sub_one _ (by norm_num)] at h
  exact h

end Limit

end

end Aperanton.DiscriminantEigen

#print axioms Aperanton.DiscriminantEigen.heckeMF_delta
#print axioms Aperanton.DiscriminantEigen.tau_hecke_eigen
#print axioms Aperanton.DiscriminantEigen.tau_mul_of_coprime
#print axioms Aperanton.DiscriminantEigen.tau_prime_pow
#print axioms Aperanton.DiscriminantEigen.tau_summable
#print axioms Aperanton.DiscriminantEigen.tau_eulerProduct
#print axioms Aperanton.DiscriminantEigen.LSeries_tau_eq_L
#print axioms Aperanton.DiscriminantEigen.differentiable_LDelta
#print axioms Aperanton.DiscriminantEigen.LDelta_eq_LambdaDelta
#print axioms Aperanton.DiscriminantEigen.LambdaDelta_functional_equation
#print axioms Aperanton.DiscriminantEigen.tau_two
#print axioms Aperanton.DiscriminantEigen.tau_three
#print axioms Aperanton.DiscriminantEigen.heckeMF_E
#print axioms Aperanton.DiscriminantEigen.heckeMF_E_of_rank_one
#print axioms Aperanton.DiscriminantEigen.heckeMF_E₄_limit
#print axioms Aperanton.DiscriminantEigen.heckeMF_E₆_limit
