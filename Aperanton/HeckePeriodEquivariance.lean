/-
  Aperanton/HeckePeriodEquivariance.lean

  THE HECKE OPERATOR OF A PRIME ON THE PERIOD VECTOR OF A CUSP FORM OF LEVEL ONE, AT EVERY EVEN WEIGHT, IS THE
  OPERATOR `pzTtilde p` OF THE GROUP RING.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 69, items HP1 to HP4 (the node N3 of the route of 63.3, and N1e), staked at 524425b4d3 before this
  file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.  The weight is `m + 2`, `p` a prime.
    HP1  `slashRp_periodOf_eq`: for `m` even and `g` of period one on the upper half plane, with
         `periodOf m g z = g z - z^m g(-1/z)`:
         `slashRp m (periodOf m g) (pzTtilde p) z = periodOf m (slashRp m g (TpInf p)) z`.
    HP2  `eichlerInt_hecke` (every `m`): for a modular form `f` of weight `m + 2` and level one,
         `eichlerInt f (p z) + p^m Σ_{b < p} eichlerInt f ((z + b)/p) = eichlerInt (heckeMF p (m + 2) f) z`.
    HP3  `periodVec_heckeMF`: for `m` even and a cusp form `f` of weight `m + 2`,
         `periodVec (heckeMF p (m + 2) f) = matRpC m (pzTtilde p) *ᵥ periodVec f`.
    HP4  `pzTtilde_mulVec_e0C`: for `m` even, `matRpC m (pzTtilde p) *ᵥ e0C m = (1 + p^(m+1)) • e0C m`, with
         `e0C m` the vector of `X^m - 1`.

  HOW.  HP1: `pz_propA_of_prime` (property (A) in the group ring, desk agy-r2) read through `slashRp m`.  HP2:
  `hasSum_heckeFun` at the weight `-m` for the series of `eichlerInt f`; `p^(m+1) heckeOp p (p^(-m-1)) 1` of
  the coefficients `a n n^(-(m+1))` is the coefficient of `heckeMF p (m + 2) f`, by `qExpansion_heckeMF`.  HP3:
  on the upper half plane `evalPoly m (matRpC m T̃ *ᵥ periodVec f)` is `slashRp m (periodFun f) T̃`, which is
  `periodFun (heckeMF p f)` by HP1 and HP2; the uniqueness of the period vector.  HP4: HP1 at the constant `-1`.

  The weight-twelve statements are `slashRp_eichlerPeriod10_eq`, `eichlerG_hecke_inf`, `pzTtilde_mulVec_pVec`,
  `pzTtilde_mulVec_e0C` of `EichlerSelbergTwelve` and `EichlerBridgeTwelve` (desk agy-r2), for `Δ`; this file
  follows their proofs with the weight and the form as parameters.

  NOT IN THIS FILE: the independence of the periods, the trace of `symMat m`, the trace formula.

  Textbook mathematics (Eichler 1957; Shimura 1959; Popa and Zagier 2020), W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.SymmetricPowerAction
public import Aperanton.EichlerPeriodWeightK

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.HeckePeriodEquivariance

open Finset Filter Set Topology UpperHalfPlane ModularForm
open scoped MatrixGroups
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
open Aperanton.PopaZagierCones
open Aperanton.PopaZagierAlgebra (TpInf cuspInf cuspSub pz_propA_of_prime)
open Aperanton.EichlerBridgeTwelve (UHP uhp_ne_zero neg_inv_mem_UHP)
open Aperanton.EichlerSelbergTwelve (moebius_mem_UHP_of_det_pos)
open Aperanton.EichlerPeriodWeightK Aperanton.SymmetricPowerAction

noncomputable section

/-! ### A. The slash action at two matrices, and its dependence on the function -/

theorem slashM_matS (m : ℕ) (h : ℂ → ℂ) (w : ℂ) : slashM m h matS w = w ^ m * h (-w⁻¹) := by
  unfold slashM matS
  dsimp only
  push_cast
  have harg : (0 * w + (-1 : ℂ)) / (1 * w + 0) = -w⁻¹ := by
    rw [zero_mul, zero_add, one_mul, add_zero, neg_div, one_div]
  rw [harg, one_mul, add_zero]

theorem slashM_matT (m : ℕ) (g : ℂ → ℂ) (w : ℂ) : slashM m g matT w = g (w + 1) := by
  unfold slashM matT
  dsimp only
  push_cast
  have harg : (1 * w + (1 : ℂ)) / (0 * w + 1) = w + 1 := by
    rw [zero_mul, zero_add, one_mul, div_one]
  rw [harg, zero_mul, zero_add, one_pow, one_mul]

theorem slashM_congr (m : ℕ) {f₁ f₂ : ℂ → ℂ} (M : Mat2Z) (z : ℂ)
    (h : f₁ (((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ))) =
      f₂ (((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ)))) :
    slashM m f₁ M z = slashM m f₂ M z := by
  unfold slashM
  rw [h]

/-- Two functions that agree on the upper half plane have the same slash by the group ring there. -/
theorem slashRp_congr (m : ℕ) {f₁ f₂ : ℂ → ℂ} (h : ∀ w ∈ UHP, f₁ w = f₂ w) (ξ : Rp) {z : ℂ}
    (hz : z ∈ UHP) : slashRp m f₁ ξ z = slashRp m f₂ ξ z := by
  unfold slashRp Finsupp.sum
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [slashM_congr m M.1 z (h _ (moebius_mem_UHP_of_det_pos M.2.1 hz))]

theorem slashM_sub_fun (m : ℕ) (f₁ f₂ : ℂ → ℂ) (M : Mat2Z) (z : ℂ) :
    slashM m (fun w ↦ f₁ w - f₂ w) M z = slashM m f₁ M z - slashM m f₂ M z := by
  unfold slashM
  ring

theorem slashRp_sub_fun (m : ℕ) (f₁ f₂ : ℂ → ℂ) (ξ : Rp) (z : ℂ) :
    slashRp m (fun w ↦ f₁ w - f₂ w) ξ z = slashRp m f₁ ξ z - slashRp m f₂ ξ z := by
  unfold slashRp Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [slashM_sub_fun]
  ring

/-! ### B. HP1: property (A) on functions -/

/-- The period function of `g` at the exponent `m`: `g z - z^m g(-1/z)`. -/
def periodOf (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ := g z - z ^ m * g (-z⁻¹)

theorem periodFun_eq_periodOf {m : ℕ} (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (z : ℂ) :
    periodFun f z = periodOf m (eichlerInt f) z := rfl

/-- **HP1 (property (A) of Popa and Zagier, on functions).** For `m` even and `g` of period one on the upper
half plane, the operator `pzTtilde p` on the period function of `g` is the period function of `g` under the
Hecke operator at infinity. -/
theorem slashRp_periodOf_eq (m : ℕ) (hm : Even m) {p : ℕ} (hp : p.Prime) (g : ℂ → ℂ)
    (hper : ∀ w ∈ UHP, g (w + 1) = g w) {z : ℂ} (hz : z ∈ UHP) :
    slashRp m (periodOf m g) (pzTtilde p) z =
      periodOf m (fun w ↦ slashRp m g (TpInf p) w) z := by
  obtain ⟨Q, _, hA⟩ := pz_propA_of_prime hp
  have hT : ∀ w ∈ UHP, slashM m g matT w = g w := fun w hw ↦ by
    rw [slashM_matT, hper w hw]
  have hRHS0 : slashRp m g (Q - lT Q) z = 0 := by
    rw [slashRp_sub, lT, slashRp_lAct m hm g equivLeftT matT (fun _ ↦ rfl) Q hz,
      slashRp_congr m hT Q hz, sub_self]
  have heval := congrArg (fun ξ ↦ slashRp m g ξ z) hA
  rw [hRHS0, slashRp_sub, slashRp_sub, slashRp_sub] at heval
  have hlS_eq : slashRp m g (lS (pzTtilde p)) z =
      slashRp m (fun w ↦ slashM m g matS w) (pzTtilde p) z :=
    slashRp_lAct m hm g equivLeftS matS (fun _ ↦ rfl) (pzTtilde p) hz
  have hrS_eq : slashRp m g (rS (TpInf p)) z =
      slashM m (fun w ↦ slashRp m g (TpInf p) w) matS z :=
    slashRp_rAct m hm g equivRightS matS (by decide) (fun _ ↦ rfl) (TpInf p) hz
  have hper_fun : slashRp m (periodOf m g) (pzTtilde p) z =
      slashRp m g (pzTtilde p) z - slashRp m (fun w ↦ slashM m g matS w) (pzTtilde p) z := by
    rw [← slashRp_sub_fun]
    refine slashRp_congr m (fun w _ ↦ ?_) (pzTtilde p) hz
    show periodOf m g w = g w - slashM m g matS w
    unfold periodOf
    rw [slashM_matS]
  rw [hlS_eq, hrS_eq, slashM_matS] at heval
  rw [hper_fun]
  change _ = slashRp m g (TpInf p) z - z ^ m * slashRp m g (TpInf p) (-z⁻¹)
  linear_combination heval

/-- The Hecke operator at infinity on a function. -/
theorem slashRp_TpInf_apply (m : ℕ) {p : ℕ} (hp : p.Prime) (g : ℂ → ℂ) (z : ℂ) :
    slashRp m g (TpInf p) z =
      g ((p : ℂ) * z) + (p : ℂ) ^ m * ∑ r ∈ Finset.range p, g ((z + (r : ℂ)) / (p : ℂ)) := by
  have hlin : ∀ s : Finset ℕ,
      slashRp m g (∑ r ∈ s, Finsupp.single (cuspSub p hp.pos r) 1) z =
        ∑ r ∈ s, slashRp m g (Finsupp.single (cuspSub p hp.pos r) 1) z := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [slashRp]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, slashRp_add, ih]
  unfold TpInf
  simp only [hp.pos, ↓reduceDIte]
  rw [slashRp_add, hlin]
  have h0 : slashRp m g (Finsupp.single (cuspInf p hp.pos) 1) z = g ((p : ℂ) * z) := by
    rw [slashRp_single]
    unfold slashM cuspInf
    dsimp only
    push_cast
    have harg : ((p : ℂ) * z + 0) / (0 * z + 1) = (p : ℂ) * z := by
      rw [zero_mul, zero_add, div_one, add_zero]
    rw [harg, zero_mul, zero_add, one_pow, one_mul, one_mul]
  have h1 : ∀ r ∈ Finset.range p,
      slashRp m g (Finsupp.single (cuspSub p hp.pos r) 1) z =
        (p : ℂ) ^ m * g ((z + (r : ℂ)) / (p : ℂ)) := by
    intro r _
    rw [slashRp_single]
    unfold slashM cuspSub
    dsimp only
    push_cast
    rw [one_mul, zero_mul, zero_add, one_mul]
  rw [h0, Finset.sum_congr rfl h1, ← Finset.mul_sum]

/-! ### C. HP2: the Hecke operator on the Eichler series -/

section HeckeEichler

variable {m : ℕ}

/-- The series of the Eichler integral, with the powers of `q`. -/
theorem hasSum_eichlerInt {k : ℕ} (f : ModularForm 𝒮ℒ (k : ℤ)) {z : ℂ} (hz : z ∈ UHP) :
    HasSum (fun n : ℕ ↦ eichCoeff f 0 n * Function.Periodic.qParam 1 z ^ n) (eichlerInt f z) := by
  have heq : (fun n : ℕ ↦ eichCoeff f 0 n * Function.Periodic.qParam 1 z ^ n) =
      fun n : ℕ ↦ eichCoeff f 0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
    funext n
    rw [qParam_one_pow]
  rw [heq]
  exact (summable_eichSeries f 0 hz).hasSum

/-- The coefficients of the Eichler series of `heckeMF p (m + 2) f`. -/
theorem eichCoeff_heckeMF (p : ℕ) [hp : Fact p.Prime] (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
    (n : ℕ) :
    (p : ℂ) ^ (m + 1) * heckeOp p ((p : ℂ) ^ (-(m : ℤ) - 1)) 1 (eichCoeff f 0) n =
      eichCoeff (heckeMF p ((m + 2 : ℕ) : ℤ) f) 0 n := by
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpz : (p : ℂ) ^ (-(m : ℤ) - 1) = ((p : ℂ) ^ (m + 1))⁻¹ := by
    have hexp : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast]
  have hpk : (p : ℂ) ^ ((((m + 2 : ℕ) : ℤ)) - 1) = (p : ℂ) ^ (m + 1) := by
    have hexp : (((m + 2 : ℕ) : ℤ)) - 1 = ((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_natCast]
  have hcanc : (p : ℂ) ^ (m + 1) * ((p : ℂ) ^ (m + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hpc)
  have hexp0 : m + 2 - 1 - 0 = m + 1 := by omega
  have hT : coeffSeq (heckeMF p ((m + 2 : ℕ) : ℤ) f) n =
      coeffSeq f (p * n) + (if p ∣ n then (p : ℂ) ^ (m + 1) * coeffSeq f (n / p) else 0) := by
    have h := qExpansion_heckeMF p ((m + 2 : ℕ) : ℤ) f n
    rw [heckeOp_one_apply, hpk] at h
    exact h
  rw [heckeOp_one_apply, hpz]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eichCoeff]
  · have hpn : p * n ≠ 0 := Nat.mul_ne_zero hp.out.ne_zero hn.ne'
    have hpn_inv : ((↑(p * n) : ℂ)⁻¹) ^ (m + 1) = ((p : ℂ) ^ (m + 1))⁻¹ * ((n : ℂ)⁻¹) ^ (m + 1) := by
      rw [Nat.cast_mul, mul_inv, mul_pow, inv_pow]
    unfold eichCoeff
    rw [ifNeg hpn, ifNeg hn.ne', hexp0, pow_zero, mul_one, mul_one, hT, hpn_inv]
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hn'0 : n' ≠ 0 := fun h ↦ by simp [h] at hn
      have hd' : p ∣ p * n' := dvd_mul_right p n'
      have hn'_inv : ((↑(p * n') : ℂ)⁻¹) ^ (m + 1) =
          ((p : ℂ) ^ (m + 1))⁻¹ * ((n' : ℂ)⁻¹) ^ (m + 1) := by
        rw [Nat.cast_mul, mul_inv, mul_pow, inv_pow]
      rw [ifPos hd', ifPos hd', Nat.mul_div_cancel_left n' hp.out.pos, ifNeg hn'0, hn'_inv]
      linear_combination (coeffSeq f (p * (p * n')) * ((p : ℂ) ^ (m + 1))⁻¹ *
        ((n' : ℂ)⁻¹) ^ (m + 1)) * hcanc
    · rw [ifNeg hd, ifNeg hd, add_zero, add_zero]
      linear_combination (coeffSeq f (p * n) * ((n : ℂ)⁻¹) ^ (m + 1)) * hcanc

/-- **HP2.** The Hecke operator of the prime `p` on the Eichler series. -/
theorem eichlerInt_hecke (p : ℕ) [hp : Fact p.Prime] (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
    {z : ℂ} (hz : z ∈ UHP) :
    eichlerInt f ((p : ℂ) * z) +
        (p : ℂ) ^ m * ∑ b ∈ Finset.range p, eichlerInt f ((z + (b : ℂ)) / (p : ℂ)) =
      eichlerInt (heckeMF p ((m + 2 : ℕ) : ℤ) f) z := by
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum := hasSum_heckeFun p (-(m : ℤ))
    (f := fun w : ℍ ↦ eichlerInt f (w : ℂ)) (a := eichCoeff f 0)
    (fun w ↦ hasSum_eichlerInt f w.2) ⟨z, hz⟩
  have hmul := hsum.mul_left ((p : ℂ) ^ (m + 1))
  have hpz : (p : ℂ) ^ (-(m : ℤ) - 1) = ((p : ℂ) ^ (m + 1))⁻¹ := by
    have hexp : (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast]
  have hcanc : (p : ℂ) ^ (m + 1) * ((p : ℂ) ^ (m + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hpc)
  have hpm : (p : ℂ) ^ (m + 1) * (p : ℂ)⁻¹ = (p : ℂ) ^ m := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hpc, mul_one]
  have hrhs : (p : ℂ) ^ (m + 1) * heckeFun p (-(m : ℤ)) (fun w : ℍ ↦ eichlerInt f (w : ℂ)) ⟨z, hz⟩ =
      eichlerInt f ((p : ℂ) * z) +
        (p : ℂ) ^ m * ∑ b ∈ Finset.range p, eichlerInt f ((z + (b : ℂ)) / (p : ℂ)) := by
    rw [heckeFun_apply, hpz]
    have hD : ((matD p • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) = (p : ℂ) * z := coe_matD_smul p ⟨z, hz⟩
    have hV : ∀ b ∈ Finset.range p,
        eichlerInt f ((matV p (b : ℤ) • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) =
          eichlerInt f ((z + (b : ℂ)) / (p : ℂ)) := by
      intro b _
      have h := coe_matV_smul p (b : ℤ) ⟨z, hz⟩
      rw [Int.cast_natCast] at h
      exact congrArg (eichlerInt f) h
    rw [hD, Finset.sum_congr rfl hV]
    linear_combination (eichlerInt f ((p : ℂ) * z)) * hcanc +
      (∑ b ∈ Finset.range p, eichlerInt f ((z + (b : ℂ)) / (p : ℂ))) * hpm
  have hlhs : (fun n : ℕ ↦ (p : ℂ) ^ (m + 1) *
        (heckeOp p ((p : ℂ) ^ (-(m : ℤ) - 1)) 1 (eichCoeff f 0) n *
          Function.Periodic.qParam 1 z ^ n)) =
      fun n : ℕ ↦ eichCoeff (heckeMF p ((m + 2 : ℕ) : ℤ) f) 0 n *
        Function.Periodic.qParam 1 z ^ n := by
    funext n
    rw [← mul_assoc, eichCoeff_heckeMF]
  rw [hrhs] at hmul
  change HasSum (fun n : ℕ ↦ (p : ℂ) ^ (m + 1) *
    (heckeOp p ((p : ℂ) ^ (-(m : ℤ) - 1)) 1 (eichCoeff f 0) n *
      Function.Periodic.qParam 1 z ^ n)) _ at hmul
  rw [hlhs] at hmul
  exact hmul.unique (hasSum_eichlerInt (heckeMF p ((m + 2 : ℕ) : ℤ) f) hz)

end HeckeEichler

/-! ### D. HP3: the equivariance -/

/-- **HP3 (the Hecke operator on the period vector).** For `m` even and a cusp form `f` of weight `m + 2` and
level one, the period vector of `heckeMF p (m + 2) f` is `pzTtilde p` on the period vector of `f`. -/
theorem periodVec_heckeMF {m : ℕ} (hm : Even m) (p : ℕ) [hp : Fact p.Prime]
    (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) (hf : IsCuspForm f) :
    periodVec (heckeMF p ((m + 2 : ℕ) : ℤ) f) = (matRpC m (pzTtilde p)).mulVec (periodVec f) := by
  refine periodVec_unique _ (heckeMF_isCuspForm p _ hf) _ fun z hz ↦ ?_
  have hinv : -z⁻¹ ∈ UHP := neg_inv_mem_UHP hz
  have h1 : slashRp m (evalPoly m (periodVec f)) (pzTtilde p) z =
      slashRp m (periodOf m (eichlerInt f)) (pzTtilde p) z :=
    slashRp_congr m (fun w hw ↦ (periodFun_eq f hf hw).symm) (pzTtilde p) hz
  have h2 := slashRp_periodOf_eq m hm hp.out (eichlerInt f) (fun w _ ↦ eichlerInt_periodic f w) hz
  have h3 : ∀ w ∈ UHP, slashRp m (eichlerInt f) (TpInf p) w =
      eichlerInt (heckeMF p ((m + 2 : ℕ) : ℤ) f) w := fun w hw ↦ by
    rw [slashRp_TpInf_apply m hp.out, eichlerInt_hecke p f hw]
  have h4 := slashRp_evalPoly m (periodVec f) (pzTtilde p) hz
  change periodOf m (eichlerInt (heckeMF p ((m + 2 : ℕ) : ℤ) f)) z =
    evalPoly m ((matRpC m (pzTtilde p)).mulVec (periodVec f)) z
  rw [← h4, h1, h2]
  unfold periodOf
  dsimp only
  rw [h3 z hz, h3 _ hinv]

/-! ### E. HP4: the vector of `X^m - 1` -/

/-- The vector of the polynomial `X^m - 1`. -/
def e0C (m : ℕ) : Fin (m + 1) → ℂ :=
  fun i ↦ (if i.val = 0 then 1 else 0) - (if i.val = m then 1 else 0)

theorem evalPoly_e0C (m : ℕ) (z : ℂ) : evalPoly m (e0C m) z = z ^ m - 1 := by
  unfold evalPoly e0C
  have h1 : ∑ j : Fin (m + 1), (if j.val = 0 then (1 : ℂ) else 0) * z ^ (m - j.val) = z ^ m := by
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      rw [ifNeg hne, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∑ j : Fin (m + 1), (if j.val = m then (1 : ℂ) else 0) * z ^ (m - j.val) = 1 := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro j _ hj
      have hne : j.val ≠ m := fun h ↦ hj (Fin.ext (by rw [h, Fin.val_last]))
      rw [ifNeg hne, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∑ j : Fin (m + 1),
      ((if j.val = 0 then (1 : ℂ) else 0) - (if j.val = m then 1 else 0)) * z ^ (m - j.val) =
      ∑ j : Fin (m + 1), (if j.val = 0 then (1 : ℂ) else 0) * z ^ (m - j.val) -
        ∑ j : Fin (m + 1), (if j.val = m then (1 : ℂ) else 0) * z ^ (m - j.val) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3, h1, h2]

theorem evalPoly_smul (m : ℕ) (c : ℂ) (v : Fin (m + 1) → ℂ) (z : ℂ) :
    evalPoly m (c • v) z = c * evalPoly m v z := by
  unfold evalPoly
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **HP4 (N1e).** For `m` even the vector of `X^m - 1` is an eigenvector of `pzTtilde p`, with the eigenvalue
`1 + p^(m+1)`. -/
theorem pzTtilde_mulVec_e0C (m : ℕ) (hm : Even m) {p : ℕ} (hp : p.Prime) :
    (matRpC m (pzTtilde p)).mulVec (e0C m) = (1 + (p : ℂ) ^ (m + 1)) • e0C m := by
  apply poly_eq_of_eqOn_UHP m
  intro z hz
  change evalPoly m ((matRpC m (pzTtilde p)).mulVec (e0C m)) z =
    evalPoly m ((1 + (p : ℂ) ^ (m + 1)) • e0C m) z
  have hfun : ∀ w ∈ UHP, evalPoly m (e0C m) w = periodOf m (fun _ ↦ (-1 : ℂ)) w := fun w _ ↦ by
    rw [evalPoly_e0C]
    unfold periodOf
    ring
  have hTp : ∀ w : ℂ, slashRp m (fun _ ↦ (-1 : ℂ)) (TpInf p) w = -(1 + (p : ℂ) ^ (m + 1)) := by
    intro w
    rw [slashRp_TpInf_apply m hp]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [← slashRp_evalPoly m (e0C m) (pzTtilde p) hz, slashRp_congr m hfun (pzTtilde p) hz,
    slashRp_periodOf_eq m hm hp (fun _ ↦ (-1 : ℂ)) (fun _ _ ↦ rfl) hz, evalPoly_smul, evalPoly_e0C]
  unfold periodOf
  dsimp only
  rw [hTp z, hTp (-z⁻¹)]
  ring

end

end Aperanton.HeckePeriodEquivariance
