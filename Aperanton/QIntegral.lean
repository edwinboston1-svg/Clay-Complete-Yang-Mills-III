/-
  Aperanton/QIntegral.lean

  THE `q`-EXPANSION OF A PERIODIC HOLOMORPHIC FUNCTION BOUNDED AT `i∞`, AND THE RING ITS COEFFICIENTS LIE IN.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 23.4 (the thirteenth stake, L2 whole), the calculus the node J3 runs on.  Staked at da4de4775c before this
  file existed.  Seat iii-6f, 2026-11-17.

  WHAT THIS FILE PROVES.
    Q1  `Nice h f`: `f` has period `h`, is holomorphic on the upper half plane and bounded at `i∞`.  Closed under
        sums, products, powers, finite products, constants; under `τ ↦ (τ + b)/p` (width 1 to width `p`), under
        `τ ↦ pτ`, under widening; under the inverse of a function with no zero whose constant coefficient is not 0.
    Q2  `IntQ R h f`: every coefficient of the `q`-expansion of `f` at width `h` lies in the subring `R`.  Closed
        under the same operations (the inverse asks the constant coefficient 1), and it DESCENDS: a function of
        period 1 with coefficients in `R` at width `p` has them at width 1.
    Q3  The coefficients after `τ ↦ (τ + b)/p` are twisted by a root of unity; after `τ ↦ pτ` and after widening
        they are spread; the constant coefficient is the limit at `i∞`.
    Q4  The base: `E₄` and `Δ` have integer coefficients; `Δ = q·u` with `u = ∏ (1 - qⁿ)²⁴`, `u` has integer
        coefficients, constant coefficient 1 and no zero.

  Textbook mathematics, W = 0: the claim is the build.  The uniqueness of coefficients is Mathlib's argument for
  modular forms, redone for a function (Mathlib's lemma asks a `FunLike` type; a function type has no instance).
-/
module

public import Mathlib
public import Aperanton.HeckeLevelOne
public import Aperanton.DiscriminantEigen
public import Aperanton.DeltaLaw

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.QIntegral

open UpperHalfPlane ModularForm Matrix Filter Function
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen

noncomputable section

local notation "𝕢" => Periodic.qParam

/-! ### Q1. Functions with a `q`-expansion -/

/-- A function on the upper half plane with a `q`-expansion at width `h`: of period `h`, holomorphic, bounded at
`i∞`. -/
structure Nice (h : ℝ) (f : ℍ → ℂ) : Prop where
  per : ∀ τ : ℍ, f (h +ᵥ τ) = f τ
  hol : MDiff f
  bdd : IsBoundedAtImInfty f

variable {h : ℝ} {f g : ℍ → ℂ}

theorem Nice.analytic (hh : 0 < h) (hf : Nice h f) : AnalyticAt ℂ (cuspFunction h f) 0 :=
  analyticAt_cuspFunction_zero hh (periodic_comp_ofComplex hf.per) hf.hol hf.bdd

/-- The function is the sum of its `q`-expansion. -/
theorem Nice.hasSum (hh : 0 < h) (hf : Nice h f) (τ : ℍ) :
    HasSum (fun m : ℕ => (qExpansion h f).coeff m * 𝕢 h τ ^ m) (f τ) := by
  have := UpperHalfPlane.hasSum_qExpansion hh (periodic_comp_ofComplex hf.per) hf.hol hf.bdd τ
  simpa only [smul_eq_mul] using this

/-- The coefficients are unique: a sequence that sums to `f` everywhere is the `q`-expansion. -/
theorem Nice.coeff_eq (hh : 0 < h) (hf : Nice h f) {c : ℕ → ℂ}
    (hc : ∀ τ : ℍ, HasSum (fun m : ℕ => c m * 𝕢 h τ ^ m) (f τ)) (m : ℕ) :
    (qExpansion h f).coeff m = c m := by
  have hc' : ∀ τ : ℍ, HasSum (fun m : ℕ => c m • 𝕢 h τ ^ m) (f τ) := fun τ => by
    simpa only [smul_eq_mul] using hc τ
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh (hf.analytic hh) hc').hasFPowerSeriesAt
  have h2 := (hf.analytic hh).hasFPowerSeriesAt
  have h3 := congrArg (fun s => FormalMultilinearSeries.coeff s m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [qExpansion_coeff, h3, div_eq_inv_mul]

/-- The limit at `i∞` is the constant coefficient. -/
theorem Nice.tendsto (hh : 0 < h) (hf : Nice h f) :
    Tendsto f atImInfty (𝓝 ((qExpansion h f).coeff 0)) :=
  tendsto_atImInfty_of_hasSum_qExpansion hh
    (UpperHalfPlane.hasSum_qExpansion hh (periodic_comp_ofComplex hf.per) hf.hol hf.bdd)

theorem Nice.coeff_zero (hh : 0 < h) (hf : Nice h f) {c : ℂ} (hc : Tendsto f atImInfty (𝓝 c)) :
    (qExpansion h f).coeff 0 = c :=
  tendsto_nhds_unique (hf.tendsto hh) hc

theorem Nice.const (h : ℝ) (c : ℂ) : Nice h (fun _ => c) :=
  ⟨fun _ => rfl, mdifferentiable_const, const_boundedAtFilter _ c⟩

theorem Nice.add (hf : Nice h f) (hg : Nice h g) : Nice h (f + g) :=
  ⟨fun τ => by rw [Pi.add_apply, Pi.add_apply, hf.per τ, hg.per τ], hf.hol.add hg.hol,
    BoundedAtFilter.add hf.bdd hg.bdd⟩

theorem Nice.neg (hf : Nice h f) : Nice h (-f) :=
  ⟨fun τ => by rw [Pi.neg_apply, Pi.neg_apply, hf.per τ], hf.hol.neg, BoundedAtFilter.neg hf.bdd⟩

theorem Nice.sub (hf : Nice h f) (hg : Nice h g) : Nice h (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Nice.mul (hf : Nice h f) (hg : Nice h g) : Nice h (f * g) :=
  ⟨fun τ => by rw [Pi.mul_apply, Pi.mul_apply, hf.per τ, hg.per τ], hf.hol.mul hg.hol,
    BoundedAtFilter.mul hf.bdd hg.bdd⟩

theorem Nice.pow (hf : Nice h f) (n : ℕ) : Nice h (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Nice.const h 1
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf

theorem Nice.prod {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, Nice h (F i)) :
    Nice h (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Nice.const h 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- The period, repeated. -/
theorem Nice.per_nat (hf : Nice h f) (n : ℕ) (τ : ℍ) : f (((n : ℝ) * h) +ᵥ τ) = f τ := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_vadd]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * h = h + (n : ℝ) * h := by push_cast; ring
    rw [e, add_vadd, hf.per, ih]

/-! ### Q2. The ring of the coefficients -/

/-- Every coefficient of the `q`-expansion at width `h` lies in the subring `R`. -/
def IntQ (R : Subring ℂ) (h : ℝ) (f : ℍ → ℂ) : Prop := ∀ n, (qExpansion h f).coeff n ∈ R

variable {R : Subring ℂ}

theorem IntQ.add (hh : 0 < h) (hf : Nice h f) (hg : Nice h g) (jf : IntQ R h f) (jg : IntQ R h g) :
    IntQ R h (f + g) := fun n => by
  rw [qExpansion_add (hf.analytic hh) (hg.analytic hh), map_add]
  exact R.add_mem (jf n) (jg n)

theorem IntQ.sub (hh : 0 < h) (hf : Nice h f) (hg : Nice h g) (jf : IntQ R h f) (jg : IntQ R h g) :
    IntQ R h (f - g) := fun n => by
  rw [qExpansion_sub (hf.analytic hh) (hg.analytic hh), map_sub]
  exact R.sub_mem (jf n) (jg n)

theorem IntQ.mul (hh : 0 < h) (hf : Nice h f) (hg : Nice h g) (jf : IntQ R h f) (jg : IntQ R h g) :
    IntQ R h (f * g) := fun n => by
  rw [qExpansion_mul (hf.analytic hh) (hg.analytic hh), PowerSeries.coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (jf x.1) (jg x.2)

/-- The `q`-expansion of a constant. -/
theorem coeff_const (hh : 0 < h) (c : ℂ) (n : ℕ) :
    (qExpansion h (fun _ : ℍ => c)).coeff n = if n = 0 then c else 0 := by
  refine (Nice.const h c).coeff_eq hh (c := fun m => if m = 0 then c else 0) (fun τ => ?_) n
  have e : (fun m : ℕ => (if m = 0 then c else 0) * 𝕢 h τ ^ m) = fun m : ℕ => if m = 0 then c else 0 := by
    funext m
    by_cases hm : m = 0
    · rw [ite_eq_left hm, hm, pow_zero, mul_one]
    · rw [ite_eq_right hm, zero_mul]
  rw [e]
  exact hasSum_ite_eq 0 c

theorem IntQ.const (hh : 0 < h) {c : ℂ} (hc : c ∈ R) : IntQ R h (fun _ => c) := fun n => by
  rw [coeff_const hh]
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    exact hc
  · rw [ite_eq_right hn]
    exact R.zero_mem

theorem IntQ.pow (hh : 0 < h) (hf : Nice h f) (jf : IntQ R h f) (n : ℕ) : IntQ R h (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact IntQ.const hh R.one_mem
  | succ n ih =>
    rw [pow_succ]
    exact IntQ.mul hh (hf.pow n) hf ih jf

theorem IntQ.prod (hh : 0 < h) {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, Nice h (F i))
    (jF : ∀ i ∈ s, IntQ R h (F i)) : IntQ R h (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact IntQ.const hh R.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact IntQ.mul hh (hF a (Finset.mem_insert_self a s))
      (Nice.prod s F fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (jF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) fun i hi => jF i (Finset.mem_insert_of_mem hi))

/-! ### The inverse -/

/-- The inverse of a function with no zero whose limit at `i∞` is not zero. -/
theorem Nice.inv (hh : 0 < h) (hf : Nice h f) (hne : ∀ τ, f τ ≠ 0) (h0 : (qExpansion h f).coeff 0 ≠ 0) :
    Nice h (fun τ => (f τ)⁻¹) := by
  refine ⟨fun τ => by rw [hf.per τ], ?_, ?_⟩
  · have e : (fun τ => (f τ)⁻¹) = (fun _ : ℍ => (1 : ℂ)) / f := by
      funext τ
      rw [Pi.div_apply, one_div]
    rw [e]
    exact (mdifferentiable_const).div hf.hol hne
  · exact ((hf.tendsto hh).inv₀ h0).isBigO_one ℝ

/-- The inverse of a series with constant coefficient 1 has its coefficients in the same ring. -/
theorem IntQ.inv (hh : 0 < h) (hf : Nice h f) (hne : ∀ τ, f τ ≠ 0) (h0 : (qExpansion h f).coeff 0 = 1)
    (jf : IntQ R h f) : IntQ R h (fun τ => (f τ)⁻¹) := by
  have h0' : (qExpansion h f).coeff 0 ≠ 0 := by
    rw [h0]
    exact one_ne_zero
  have hi := hf.inv hh hne h0'
  have hprod : qExpansion h f * qExpansion h (fun τ => (f τ)⁻¹) = 1 := by
    rw [← qExpansion_mul (hf.analytic hh) (hi.analytic hh)]
    have e : f * (fun τ => (f τ)⁻¹) = (1 : ℍ → ℂ) := by
      funext τ
      rw [Pi.mul_apply, Pi.one_apply, mul_inv_cancel₀ (hne τ)]
    rw [e, qExpansion_one]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrArg (PowerSeries.coeff n) hprod
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      ← Finset.add_sum_erase _ _ (show (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n from
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)), h0, one_mul] at hn
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        (qExpansion h f).coeff x.1 * (qExpansion h (fun τ => (f τ)⁻¹)).coeff x.2 ∈ R := by
      refine R.sum_mem fun x hx => R.mul_mem (jf x.1) (ih x.2 ?_)
      have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hne' : x ≠ (0, n) := Finset.ne_of_mem_erase hx
      have hx1 : x.1 ≠ 0 := fun h1 => hne' (Prod.ext h1 (by rw [← hmem, h1, zero_add]))
      omega
    have e : (qExpansion h (fun τ => (f τ)⁻¹)).coeff n
        = (if n = 0 then (1 : ℂ) else 0)
          - ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
            (qExpansion h f).coeff x.1 * (qExpansion h (fun τ => (f τ)⁻¹)).coeff x.2 := by
      rw [← hn]
      ring
    rw [e]
    refine R.sub_mem ?_ hrest
    by_cases hn0 : n = 0
    · rw [ite_eq_left hn0]
      exact R.one_mem
    · rw [ite_eq_right hn0]
      exact R.zero_mem

/-! ### The powers of the parameter -/

/-- `τ ↦ 𝕢 h τ ^ k`. -/
def qPow (h : ℝ) (k : ℕ) : ℍ → ℂ := fun τ => 𝕢 h τ ^ k

theorem qParam_vadd (hh : h ≠ 0) (τ : ℍ) : 𝕢 h ((h +ᵥ τ : ℍ) : ℂ) = 𝕢 h (τ : ℂ) := by
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [coe_vadd, Periodic.qParam, Periodic.qParam]
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) + (τ : ℂ)) / (h : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / (h : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
    ring
  rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem nice_qPow (hh : 0 < h) (k : ℕ) : Nice h (qPow h k) := by
  refine ⟨fun τ => ?_, ?_, ?_⟩
  · unfold qPow
    rw [qParam_vadd hh.ne' τ]
  · have hd : Differentiable ℂ (fun z : ℂ => 𝕢 h z ^ k) := by
      unfold Periodic.qParam
      fun_prop
    exact hd.mdifferentiable.comp mdifferentiable_coe
  · have ht : Tendsto (qPow h k) atImInfty (𝓝 ((0 : ℂ) ^ k)) := (qParam_tendsto_atImInfty hh).pow k
    exact ht.isBigO_one ℝ

theorem coeff_qPow (hh : 0 < h) (k n : ℕ) : (qExpansion h (qPow h k)).coeff n = if n = k then 1 else 0 := by
  refine (nice_qPow hh k).coeff_eq hh (c := fun m => if m = k then 1 else 0) (fun τ => ?_) n
  have e : (fun m : ℕ => (if m = k then (1 : ℂ) else 0) * 𝕢 h τ ^ m)
      = fun m : ℕ => if m = k then 𝕢 h τ ^ k else 0 := by
    funext m
    by_cases hm : m = k
    · rw [ite_eq_left hm, ite_eq_left hm, hm, one_mul]
    · rw [ite_eq_right hm, ite_eq_right hm, zero_mul]
  rw [e]
  exact hasSum_ite_eq k (𝕢 h τ ^ k)

theorem intQ_qPow (hh : 0 < h) (k : ℕ) : IntQ R h (qPow h k) := fun n => by
  rw [coeff_qPow hh]
  by_cases hn : n = k
  · rw [ite_eq_left hn]
    exact R.one_mem
  · rw [ite_eq_right hn]
    exact R.zero_mem

/-! ### Q3. Spreading a series -/

/-- A series in `x ^ p` is a series in `x` with its coefficients spread. -/
theorem hasSum_spread {p : ℕ} (hp : 0 < p) {a : ℕ → ℂ} {x s : ℂ} (hs : HasSum (fun j => a j * (x ^ p) ^ j) s) :
    HasSum (fun m => (if p ∣ m then a (m / p) else 0) * x ^ m) s := by
  have hinj : Injective (fun j : ℕ => p * j) := fun i j hij => Nat.eq_of_mul_eq_mul_left hp hij
  have hzero : ∀ m ∉ Set.range (fun j : ℕ => p * j), (if p ∣ m then a (m / p) else 0) * x ^ m = 0 := by
    intro m hm
    have hnd : ¬p ∣ m := fun ⟨j, hj⟩ => hm ⟨j, hj.symm⟩
    rw [ite_eq_right hnd, zero_mul]
  refine (hinj.hasSum_iff hzero).mp ?_
  have e : ((fun m => (if p ∣ m then a (m / p) else 0) * x ^ m) ∘ fun j : ℕ => p * j)
      = fun j => a j * (x ^ p) ^ j := by
    funext j
    rw [Function.comp_apply, ite_eq_left (dvd_mul_right p j), Nat.mul_div_cancel_left j hp, pow_mul]
  rw [e]
  exact hs

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- The primitive `p`-th root of unity `e^{2πi/p}`. -/
def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

variable {p}

omit hp in
/-- A function of period 1 has period `p`. -/
theorem Nice.widen (hf : Nice 1 f) : Nice (p : ℝ) f :=
  ⟨fun τ => by simpa only [mul_one] using hf.per_nat p τ, hf.hol, hf.bdd⟩

/-- At width `p` the coefficients are spread. -/
theorem Nice.coeff_widen (hf : Nice 1 f) (n : ℕ) :
    (qExpansion (p : ℝ) f).coeff n = if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0 := by
  refine (hf.widen (p := p)).coeff_eq (natCast_real_pos p)
    (c := fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) (fun τ => ?_) n
  refine hasSum_spread hp.out.pos (a := fun j => (qExpansion 1 f).coeff j) (x := 𝕢 (p : ℝ) (τ : ℂ)) ?_
  rw [qParam_p_pow]
  exact hf.hasSum one_pos τ

/-- **Descent.** A function of period 1: coefficients in `R` at width `p` are coefficients in `R` at width 1. -/
theorem IntQ.descend (hf : Nice 1 f) (jf : IntQ R (p : ℝ) f) : IntQ R 1 f := fun m => by
  have h := hf.coeff_widen (p := p) (p * m)
  rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.out.pos] at h
  rw [← h]
  exact jf (p * m)

theorem IntQ.widen (hf : Nice 1 f) (jf : IntQ R 1 f) : IntQ R (p : ℝ) f := fun n => by
  rw [hf.coeff_widen]
  by_cases hn : p ∣ n
  · rw [ite_eq_left hn]
    exact jf _
  · rw [ite_eq_right hn]
    exact R.zero_mem

/-- `τ ↦ f ((τ + b) / p)`. -/
theorem Nice.comp_matV (hf : Nice 1 f) (b : ℕ) : Nice (p : ℝ) (fun τ => f (matV p (b : ℤ) • τ)) := by
  have hp0 := natCast_complex_ne_zero p
  refine ⟨fun τ => ?_, ?_, ?_⟩
  · have e : matV p (b : ℤ) • ((p : ℝ) +ᵥ τ) = (1 : ℝ) +ᵥ (matV p (b : ℤ) • τ) := by
      apply UpperHalfPlane.ext
      rw [coe_matV_smul, coe_vadd, coe_vadd, coe_matV_smul]
      push_cast
      field_simp
      ring
    rw [e, hf.per]
  · have e : (fun τ => f (matV p (b : ℤ) • τ)) = (fun _ : ℍ => (p : ℂ)) * (f ∣[(0 : ℤ)] matV p (b : ℤ)) := by
      funext τ
      rw [Pi.mul_apply, slash_matV_apply, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    rw [e]
    exact mdifferentiable_const.mul (hf.hol.slash 0 _)
  · exact hf.bdd.comp_tendsto (tendsto_matV_smul p (b : ℤ))

/-- After `τ ↦ (τ + b)/p` the coefficients are twisted by the root of unity. -/
theorem Nice.coeff_comp_matV (hf : Nice 1 f) (b n : ℕ) :
    (qExpansion (p : ℝ) (fun τ => f (matV p (b : ℤ) • τ))).coeff n
      = (qExpansion 1 f).coeff n * (zeta p ^ b) ^ n := by
  refine (hf.comp_matV (p := p) b).coeff_eq (natCast_real_pos p)
    (c := fun m => (qExpansion 1 f).coeff m * (zeta p ^ b) ^ m) (fun τ => ?_) n
  have hs := hf.hasSum one_pos (matV p (b : ℤ) • τ)
  rw [qParam_matV] at hs
  have e : (fun m : ℕ => (qExpansion 1 f).coeff m * (𝕢 (p : ℝ) (τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I / p) ^ b) ^ m)
      = fun m : ℕ => (qExpansion 1 f).coeff m * (zeta p ^ b) ^ m * 𝕢 (p : ℝ) (τ : ℂ) ^ m := by
    funext m
    unfold zeta
    rw [mul_pow]
    ring
  rw [e] at hs
  exact hs

theorem IntQ.comp_matV (hf : Nice 1 f) (jf : IntQ R 1 f) (hz : zeta p ∈ R) (b : ℕ) :
    IntQ R (p : ℝ) (fun τ => f (matV p (b : ℤ) • τ)) := fun n => by
  rw [hf.coeff_comp_matV]
  exact R.mul_mem (jf n) (R.pow_mem (R.pow_mem hz b) n)

/-- `τ ↦ f (p τ)`. -/
theorem Nice.comp_matD (hf : Nice 1 f) : Nice 1 (fun τ => f (matD p • τ)) := by
  have hp0 := natCast_complex_ne_zero p
  refine ⟨fun τ => ?_, ?_, ?_⟩
  · have e : matD p • ((1 : ℝ) +ᵥ τ) = ((p : ℝ) * 1) +ᵥ (matD p • τ) := by
      apply UpperHalfPlane.ext
      rw [coe_matD_smul, coe_vadd, coe_vadd, coe_matD_smul]
      push_cast
      ring
    rw [e, hf.per_nat]
  · have e : (fun τ => f (matD p • τ)) = (fun _ : ℍ => (p : ℂ)) * (f ∣[(0 : ℤ)] matD p) := by
      funext τ
      rw [Pi.mul_apply, slash_matD_apply, zero_sub, _root_.zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    rw [e]
    exact mdifferentiable_const.mul (hf.hol.slash 0 _)
  · exact hf.bdd.comp_tendsto (tendsto_matD_smul p)

/-- After `τ ↦ pτ` the coefficients are spread. -/
theorem Nice.coeff_comp_matD (hf : Nice 1 f) (n : ℕ) :
    (qExpansion 1 (fun τ => f (matD p • τ))).coeff n = if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0 := by
  refine (hf.comp_matD (p := p)).coeff_eq one_pos
    (c := fun m => if p ∣ m then (qExpansion 1 f).coeff (m / p) else 0) (fun τ => ?_) n
  refine hasSum_spread hp.out.pos (a := fun j => (qExpansion 1 f).coeff j) (x := 𝕢 1 (τ : ℂ)) ?_
  have hs := hf.hasSum one_pos (matD p • τ)
  rw [qParam_matD] at hs
  exact hs

theorem IntQ.comp_matD (hf : Nice 1 f) (jf : IntQ R 1 f) : IntQ R 1 (fun τ => f (matD p • τ)) := fun n => by
  rw [hf.coeff_comp_matD]
  by_cases hn : p ∣ n
  · rw [ite_eq_left hn]
    exact jf _
  · rw [ite_eq_right hn]
    exact R.zero_mem

end Prime

/-! ### Q4. The base: `E₄`, `Δ`, and `u = Δ / q` -/

/-- A modular form of level one is `Nice` at width 1. -/
theorem nice_of_modularForm {k : ℤ} (F : ModularForm 𝒮ℒ k) : Nice 1 (⇑F) :=
  ⟨fun τ => SlashInvariantForm.vAdd_apply_of_mem_strictPeriods F τ one_mem_strictPeriods_SL,
    ModularFormClass.holo F, ModularFormClass.bdd_at_infty F⟩

theorem intQ_E₄ : IntQ R 1 (⇑E₄) := fun n => by
  rw [Aperanton.DeltaLaw.qExpansion_E4, PowerSeries.coeff_map, eq_intCast]
  exact intCast_mem R _

theorem intQ_Δ : IntQ R 1 ModularForm.discriminant := fun n => by
  have h := Aperanton.DeltaLaw.tauZ_cast n
  have e : (qExpansion 1 ModularForm.discriminant).coeff n = tau n := by
    rw [← coe_deltaMF]
    rfl
  rw [e, ← h]
  exact intCast_mem R _

/-- `u = ∏ (1 - qⁿ)²⁴`, so that `Δ = q·u`. -/
def uFun : ℍ → ℂ := fun τ => ∏' n : ℕ, (1 - eta_q n (τ : ℂ)) ^ 24

theorem discriminant_eq_qPow_mul_uFun : ModularForm.discriminant = qPow 1 1 * uFun := by
  funext τ
  rw [Pi.mul_apply, discriminant_eq_q_prod]
  unfold qPow uFun
  rw [pow_one]

theorem uFun_ne_zero (τ : ℍ) : uFun τ ≠ 0 := by
  intro h0
  apply discriminant_ne_zero τ
  rw [discriminant_eq_qPow_mul_uFun, Pi.mul_apply, h0, mul_zero]

theorem tendsto_uFun : Tendsto uFun atImInfty (𝓝 1) := tendsto_atImInfty_tprod_one_sub_eta_q_pow

theorem nice_uFun : Nice 1 uFun := by
  have hΔ := nice_of_modularForm deltaMF
  rw [coe_deltaMF] at hΔ
  have hq : ∀ τ : ℍ, qPow 1 1 τ ≠ 0 := fun τ => by
    unfold qPow
    rw [pow_one]
    exact Periodic.qParam_ne_zero _
  have e : uFun = ModularForm.discriminant / qPow 1 1 := by
    funext τ
    rw [Pi.div_apply, discriminant_eq_qPow_mul_uFun, Pi.mul_apply, mul_div_cancel_left₀ _ (hq τ)]
  refine ⟨fun τ => ?_, ?_, tendsto_uFun.isBigO_one ℝ⟩
  · rw [e, Pi.div_apply, Pi.div_apply, hΔ.per τ, (nice_qPow one_pos 1).per τ]
  · rw [e]
    exact hΔ.hol.div (nice_qPow one_pos 1).hol hq

/-- The coefficients of `u` are those of `Δ`, shifted: `τ(n + 1)`. -/
theorem coeff_uFun (n : ℕ) : (qExpansion 1 uFun).coeff n = (qExpansion 1 ModularForm.discriminant).coeff (n + 1) := by
  have hX : qExpansion 1 (qPow 1 1) = PowerSeries.X := by
    ext m
    rw [coeff_qPow one_pos, PowerSeries.coeff_X]
  rw [discriminant_eq_qPow_mul_uFun, qExpansion_mul ((nice_qPow one_pos 1).analytic one_pos) (nice_uFun.analytic one_pos),
    hX, PowerSeries.coeff_succ_X_mul]

theorem intQ_uFun : IntQ R 1 uFun := fun n => by
  rw [coeff_uFun]
  exact intQ_Δ (n + 1)

theorem coeff_zero_uFun : (qExpansion 1 uFun).coeff 0 = 1 := nice_uFun.coeff_zero one_pos tendsto_uFun

end

end Aperanton.QIntegral

#print axioms Aperanton.QIntegral.Nice.coeff_eq
#print axioms Aperanton.QIntegral.IntQ.mul
#print axioms Aperanton.QIntegral.IntQ.inv
#print axioms Aperanton.QIntegral.IntQ.descend
#print axioms Aperanton.QIntegral.Nice.coeff_comp_matV
#print axioms Aperanton.QIntegral.Nice.coeff_comp_matD
#print axioms Aperanton.QIntegral.intQ_E₄
#print axioms Aperanton.QIntegral.intQ_Δ
#print axioms Aperanton.QIntegral.nice_uFun
#print axioms Aperanton.QIntegral.intQ_uFun
#print axioms Aperanton.QIntegral.coeff_zero_uFun
