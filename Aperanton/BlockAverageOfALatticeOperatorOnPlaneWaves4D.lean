/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D

/-!
# The block average of a lattice operator on plane waves

Namespace `Aperanton.BlockAverageOfALatticeOperatorOnPlaneWaves4D`.

Fields are functions on the lattice `ι → ℤ` with complex values. The block sum adds a field
over the `2^d` sites of the block of a coarse site; its transpose gives every fine site the
value of the coarse field at the block of the site. For an operator `G` on the fine fields,

    blockCov G = 2^(-(d+2)) • blockSum ∘ G ∘ prolong

is the operator of the covariance of the block average with the factor `2^(-(d+2)/2)`.

## What it proves
* `wave1_half`: `exp (i κ ⌊n/2⌋)` is the sum over the two aliases `(κ + 2π b) / 2` of
  `acoef κ b * exp (i (κ + 2π b) n / 2)`.
* `prolongL_planeWave`: the transpose of the block sum carries the plane wave of the coarse
  momentum `k` to the sum over the `2^d` aliases `l` of a coefficient times the plane wave of
  the fine momentum `(k + 2π l) / 2`.
* `blockSumL_planeWave`: the block sum carries the plane wave of the momentum `p` to
  `∏ μ, (1 + exp (i p μ))` times the plane wave of the momentum `2p`.
* `blockCov_planeWave`: if `G` multiplies the plane wave of each alias of `k` by `g`, then
  `blockCov G` multiplies the plane wave of `k` by `blockStep g k`.
* `hasSymbolOn_iterate`: on a set of momenta closed under the aliases, if `G` has the symbol
  `g` then `blockCov^[J] G` has the symbol `blockStep^[J] g`.
* `negLapL_planeWave`: the lattice Laplacian multiplies the plane wave of the momentum `p` by
  `lapSymbol p`.
* `hasSymbolOn_latticeCov_of_green`: an operator `G` with `G (-Δ ψ) = ψ` on the plane waves of
  the momenta where the symbol is not zero has the symbol `latticeCov` there.
* `block_averages_of_a_green_operator`: for such `G`, every `J` and every momentum `k` where the
  symbol is not zero, `blockCov^[J] G` multiplies the plane wave of `k` by a real number within
  `1 / 4 ^ (J + 1)` of `fixedPointCov 0 k`.
-/

set_option autoImplicit false

namespace Aperanton.BlockAverageOfALatticeOperatorOnPlaneWaves4D

open Aperanton.BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D

noncomputable section

/-! ## Section 1. The wave of one coordinate -/

/-- The wave of one coordinate: `exp (i θ n)`. -/
def wave1 (θ : ℝ) (n : ℤ) : ℂ := Complex.exp ((θ * n : ℝ) * Complex.I)

theorem wave1_add_int (θ : ℝ) (n m : ℤ) : wave1 θ (n + m) = wave1 θ n * wave1 θ m := by
  unfold wave1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave1_add_angle (θ θ' : ℝ) (n : ℤ) : wave1 (θ + θ') n = wave1 θ n * wave1 θ' n := by
  unfold wave1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave1_mul_two (θ : ℝ) (m : ℤ) : wave1 θ (2 * m) = wave1 (2 * θ) m := by
  unfold wave1
  congr 1
  push_cast
  ring

theorem wave1_zero_int (θ : ℝ) : wave1 θ 0 = 1 := by
  unfold wave1
  simp

theorem wave1_zero_angle (n : ℤ) : wave1 0 n = 1 := by
  unfold wave1
  simp

theorem wave1_two_pi (m : ℤ) : wave1 (2 * Real.pi) m = 1 := by
  unfold wave1
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem wave1_one (θ : ℝ) :
    wave1 θ 1 = Complex.cos θ + Complex.sin θ * Complex.I := by
  unfold wave1
  rw [← Complex.exp_mul_I]
  congr 1
  simp

theorem wave1_neg_one (θ : ℝ) :
    wave1 θ (-1) = Complex.cos θ - Complex.sin θ * Complex.I := by
  unfold wave1
  have h : ((θ * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

theorem wave1_pi_one : wave1 Real.pi 1 = -1 := by
  rw [wave1_one]
  simp

theorem wave1_pi_neg_one : wave1 Real.pi (-1) = -1 := by
  rw [wave1_neg_one]
  simp

theorem wave1_pi_two_mul (m : ℤ) : wave1 Real.pi (2 * m) = 1 := by
  rw [wave1_mul_two]
  exact wave1_two_pi m

theorem wave1_aliasShift (b : Bool) (n : ℤ) : wave1 (aliasShift b) n = 1 := by
  cases b
  · exact wave1_zero_angle n
  · exact wave1_two_pi n

/-- `(1 + e^{-iθ}) / 2 * (1 + e^{iθ}) = 2 cos² (θ/2)`. -/
theorem half_one_add_wave_mul (θ : ℝ) :
    (1 + wave1 θ (-1)) / 2 * (1 + wave1 θ 1) = ((2 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have h2 : ((2 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) = 1 + Complex.cos (θ : ℂ) := by
    rw [Real.cos_sq (x := θ / 2), show 2 * (θ / 2) = θ by ring]
    push_cast
    ring
  have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
  rw [h2, wave1_one, wave1_neg_one]
  linear_combination (1 / 2 : ℂ) * hcs - (Complex.sin (θ : ℂ) ^ 2 / 2) * Complex.I_sq

/-- `2 - e^{iθ} - e^{-iθ} = 4 sin² (θ/2)`. -/
theorem two_sub_wave_sub_wave (θ : ℝ) :
    2 - wave1 θ 1 - wave1 θ (-1) = ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have h2 : ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = 2 - 2 * Complex.cos (θ : ℂ) := by
    rw [Real.sin_sq_eq_half_sub (x := θ / 2), show 2 * (θ / 2) = θ by ring]
    push_cast
    ring
  rw [h2, wave1_one, wave1_neg_one]
  ring

/-- The coefficient of the alias bit `b` in the wave at `⌊n/2⌋`. -/
def acoef (κ : ℝ) (b : Bool) : ℂ := (1 + wave1 ((κ + aliasShift b) / 2) (-1)) / 2

/-- **The wave at the half site.** -/
theorem wave1_half (κ : ℝ) (n : ℤ) :
    wave1 κ (n / 2) = acoef κ false * wave1 ((κ + aliasShift false) / 2) n +
      acoef κ true * wave1 ((κ + aliasShift true) / 2) n := by
  have e0 : (κ + aliasShift false) / 2 = κ / 2 := by
    change (κ + 0) / 2 = κ / 2
    rw [add_zero]
  have e1 : (κ + aliasShift true) / 2 = κ / 2 + Real.pi := by
    change (κ + 2 * Real.pi) / 2 = κ / 2 + Real.pi
    ring
  unfold acoef
  rw [e0, e1]
  have hn : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
  have hw : ∀ θ : ℝ, wave1 θ n = wave1 (2 * θ) (n / 2) * wave1 θ (n % 2) := fun θ ↦ by
    conv_lhs => rw [hn]
    rw [wave1_add_int, wave1_mul_two]
  have hX : wave1 (κ / 2) n = wave1 κ (n / 2) * wave1 (κ / 2) (n % 2) := by
    have h := hw (κ / 2)
    rwa [show 2 * (κ / 2) = κ by ring] at h
  have hπn : wave1 Real.pi n = wave1 Real.pi (n % 2) := by
    conv_lhs => rw [hn]
    rw [wave1_add_int, wave1_pi_two_mul, one_mul]
  have hE : wave1 (κ / 2 + Real.pi) (-1) = -wave1 (κ / 2) (-1) := by
    rw [wave1_add_angle, wave1_pi_neg_one]
    ring
  rw [wave1_add_angle (κ / 2) Real.pi n, hX, hπn, hE]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · rw [h, wave1_zero_int, wave1_zero_int]
    ring
  · rw [h, wave1_pi_one]
    have hWE : wave1 (κ / 2) 1 * wave1 (κ / 2) (-1) = 1 := by
      rw [← wave1_add_int, show ((1 : ℤ) + -1) = 0 by norm_num, wave1_zero_int]
    linear_combination (-(wave1 κ (n / 2))) * hWE

/-! ## Section 2. Plane waves, the block sum and its transpose -/

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum over `{0,1}^d` of a product over the coordinates is the product of the sums. -/
theorem sum_bool_prod_complex (g : ι → Bool → ℂ) :
    ∑ l : ι → Bool, ∏ μ, g μ (l μ) = ∏ μ, (g μ false + g μ true) := by
  have h := Finset.prod_univ_sum (fun _ : ι ↦ (Finset.univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- The plane wave of the momentum `p`. -/
def planeWave (p : ι → ℝ) (x : ι → ℤ) : ℂ := ∏ μ, wave1 (p μ) (x μ)

/-- The corner of a block: `0` or `1`. -/
def bitInt : Bool → ℤ
  | false => 0
  | true => 1

/-- The fine site of the corner `e` of the block of the coarse site `x'`. -/
def fineSite (x' : ι → ℤ) (e : ι → Bool) : ι → ℤ := fun μ ↦ 2 * x' μ + bitInt (e μ)

/-- The block sum: the sum of a field over the `2^d` sites of a block. -/
def blockSumL : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ) where
  toFun ψ := fun x' ↦ ∑ e : ι → Bool, ψ (fineSite x' e)
  map_add' ψ φ := by
    funext x'
    exact Finset.sum_add_distrib
  map_smul' c ψ := by
    funext x'
    exact (Finset.mul_sum _ _ _).symm

/-- The transpose of the block sum: every fine site takes the value at its block. -/
def prolongL : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ) where
  toFun φ := fun x ↦ φ fun μ ↦ x μ / 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator of the covariance of the block average of a field with the covariance `G`. -/
def blockCov (G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ)) :
    ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ) :=
  ((1 : ℂ) / 2 ^ (Fintype.card ι + 2)) • (blockSumL ∘ₗ G ∘ₗ prolongL)

/-- **The block sum of a plane wave.** -/
theorem blockSumL_planeWave (p : ι → ℝ) :
    blockSumL (planeWave p) = (∏ μ, (1 + wave1 (p μ) 1)) • planeWave fun μ ↦ 2 * p μ := by
  funext x'
  change ∑ e : ι → Bool, ∏ μ, wave1 (p μ) (2 * x' μ + bitInt (e μ)) =
    (∏ μ, (1 + wave1 (p μ) 1)) * ∏ μ, wave1 (2 * p μ) (x' μ)
  rw [sum_bool_prod_complex (fun μ b ↦ wave1 (p μ) (2 * x' μ + bitInt b)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  change wave1 (p μ) (2 * x' μ + 0) + wave1 (p μ) (2 * x' μ + 1) =
    (1 + wave1 (p μ) 1) * wave1 (2 * p μ) (x' μ)
  rw [add_zero, wave1_add_int, wave1_mul_two]
  ring

/-- **The transpose of the block sum on a plane wave.** -/
theorem prolongL_planeWave (k : ι → ℝ) :
    prolongL (planeWave k) =
      ∑ l : ι → Bool, (∏ μ, acoef (k μ) (l μ)) • planeWave (halfMom k l) := by
  funext x
  rw [Finset.sum_apply]
  change ∏ μ, wave1 (k μ) (x μ / 2) = ∑ l : ι → Bool,
    (∏ μ, acoef (k μ) (l μ)) * ∏ μ, wave1 ((k μ + aliasShift (l μ)) / 2) (x μ)
  have h : ∀ l : ι → Bool,
      (∏ μ, acoef (k μ) (l μ)) * ∏ μ, wave1 ((k μ + aliasShift (l μ)) / 2) (x μ) =
        ∏ μ, (acoef (k μ) (l μ) * wave1 ((k μ + aliasShift (l μ)) / 2) (x μ)) := fun _ ↦
    Finset.prod_mul_distrib.symm
  rw [Finset.sum_congr rfl fun l _ ↦ h l,
    sum_bool_prod_complex (fun μ b ↦ acoef (k μ) b * wave1 ((k μ + aliasShift b) / 2) (x μ))]
  exact Finset.prod_congr rfl fun μ _ ↦ wave1_half (k μ) (x μ)

omit [DecidableEq ι] in
/-- The plane wave of twice an alias of `k` is the plane wave of `k`. -/
theorem planeWave_two_mul_halfMom (k : ι → ℝ) (l : ι → Bool) :
    (planeWave fun μ ↦ 2 * halfMom k l μ) = planeWave k := by
  funext x
  change ∏ μ, wave1 (2 * ((k μ + aliasShift (l μ)) / 2)) (x μ) = ∏ μ, wave1 (k μ) (x μ)
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [show 2 * ((k μ + aliasShift (l μ)) / 2) = k μ + aliasShift (l μ) by ring,
    wave1_add_angle, wave1_aliasShift, mul_one]

omit [DecidableEq ι] in
/-- The two coefficients of an alias multiply to `2^d` times its weight. -/
theorem acoef_mul (k : ι → ℝ) (l : ι → Bool) :
    (∏ μ, acoef (k μ) (l μ)) * ∏ μ, (1 + wave1 (halfMom k l μ) 1) =
      ((2 ^ Fintype.card ι * aliasWeight k l : ℝ) : ℂ) := by
  have h : ∀ μ, acoef (k μ) (l μ) * (1 + wave1 (halfMom k l μ) 1) =
      ((2 * Real.cos (halfMom k l μ / 2) ^ 2 : ℝ) : ℂ) := fun μ ↦
    half_one_add_wave_mul (halfMom k l μ)
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun μ _ ↦ h μ]
  unfold aliasWeight
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **The block average of an operator on a plane wave.** If `G` multiplies the plane wave of
    each alias of `k` by `g`, then `blockCov G` multiplies the plane wave of `k` by
    `blockStep g k`. -/
theorem blockCov_planeWave (G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ)) (g : (ι → ℝ) → ℝ)
    (k : ι → ℝ)
    (hG : ∀ l : ι → Bool, G (planeWave (halfMom k l)) =
      ((g (halfMom k l) : ℝ) : ℂ) • planeWave (halfMom k l)) :
    blockCov G (planeWave k) = ((blockStep g k : ℝ) : ℂ) • planeWave k := by
  have hS : ∀ l : ι → Bool, blockSumL (planeWave (halfMom k l)) =
      (∏ μ, (1 + wave1 (halfMom k l μ) 1)) • planeWave k := fun l ↦ by
    rw [blockSumL_planeWave, planeWave_two_mul_halfMom]
  have h1 : G (prolongL (planeWave k)) = ∑ l : ι → Bool,
      ((∏ μ, acoef (k μ) (l μ)) * ((g (halfMom k l) : ℝ) : ℂ)) • planeWave (halfMom k l) := by
    rw [prolongL_planeWave, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hG l, smul_smul]
  have h2 : blockSumL (G (prolongL (planeWave k))) =
      (∑ l : ι → Bool, ((2 ^ Fintype.card ι * aliasWeight k l : ℝ) : ℂ) *
        ((g (halfMom k l) : ℝ) : ℂ)) • planeWave k := by
    rw [h1, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hS l, smul_smul, ← acoef_mul k l]
    congr 1
    ring
  have hc : (1 : ℂ) / 2 ^ (Fintype.card ι + 2) * 2 ^ Fintype.card ι = 1 / 4 := by
    have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [pow_add, one_div, mul_inv, mul_assoc, mul_comm ((2 : ℂ) ^ 2)⁻¹, ← mul_assoc,
      inv_mul_cancel₀ h2]
    norm_num
  change ((1 : ℂ) / 2 ^ (Fintype.card ι + 2)) • blockSumL (G (prolongL (planeWave k))) = _
  rw [h2, smul_smul]
  congr 1
  unfold blockStep
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  linear_combination ((aliasWeight k l : ℂ) * ((g (halfMom k l) : ℝ) : ℂ)) * hc

/-- `G` multiplies the plane waves of the momenta of `S` by the symbol `g`. -/
def HasSymbolOn (S : Set (ι → ℝ)) (G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ))
    (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ p ∈ S, G (planeWave p) = ((g p : ℝ) : ℂ) • planeWave p

theorem hasSymbolOn_blockCov {S : Set (ι → ℝ)} (hS : AliasClosed S)
    {G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ)} {g : (ι → ℝ) → ℝ} (h : HasSymbolOn S G g) :
    HasSymbolOn S (blockCov G) (blockStep g) := fun k hk ↦
  blockCov_planeWave G g k fun l ↦ h _ (hS k hk l)

/-- **Every rung.** If `G` has the symbol `g` on a set of momenta closed under the aliases,
    then `blockCov^[J] G` has the symbol `blockStep^[J] g` there. -/
theorem hasSymbolOn_iterate {S : Set (ι → ℝ)} (hS : AliasClosed S)
    {G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ)} {g : (ι → ℝ) → ℝ} (h : HasSymbolOn S G g)
    (J : ℕ) : HasSymbolOn S (blockCov^[J] G) (blockStep^[J] g) := by
  induction J with
  | zero => exact h
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hasSymbolOn_blockCov hS ih

/-! ## Section 3. The lattice Laplacian -/

theorem planeWave_add_single (p : ι → ℝ) (x : ι → ℤ) (μ : ι) (n : ℤ) :
    planeWave p (x + Pi.single μ n) = planeWave p x * wave1 (p μ) n := by
  change ∏ ν, wave1 (p ν) (x ν + (Pi.single μ n : ι → ℤ) ν) =
    (∏ ν, wave1 (p ν) (x ν)) * wave1 (p μ) n
  have h : ∀ ν, wave1 (p ν) (x ν + (Pi.single μ n : ι → ℤ) ν) =
      wave1 (p ν) (x ν) * wave1 (p ν) ((Pi.single μ n : ι → ℤ) ν) := fun ν ↦
    wave1_add_int _ _ _
  rw [Finset.prod_congr rfl fun ν _ ↦ h ν, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single μ]
  · rw [Pi.single_eq_same]
  · intro ν _ hν
    rw [Pi.single_eq_of_ne hν, wave1_zero_int]
  · intro hμ
    exact absurd (Finset.mem_univ μ) hμ

/-- The lattice Laplacian with the sign that makes it non-negative:
    `(-Δ ψ)(x) = ∑ μ, (2 ψ(x) - ψ(x + e_μ) - ψ(x - e_μ))`. -/
def negLapL : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ) where
  toFun ψ := fun x ↦ ∑ μ, (2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x + Pi.single μ (-1)))
  map_add' ψ φ := by
    funext x
    change ∑ μ, (2 * (ψ x + φ x) - (ψ (x + Pi.single μ 1) + φ (x + Pi.single μ 1)) -
        (ψ (x + Pi.single μ (-1)) + φ (x + Pi.single μ (-1)))) =
      ∑ μ, (2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x + Pi.single μ (-1))) +
        ∑ μ, (2 * φ x - φ (x + Pi.single μ 1) - φ (x + Pi.single μ (-1)))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  map_smul' c ψ := by
    funext x
    change ∑ μ, (2 * (c * ψ x) - c * ψ (x + Pi.single μ 1) - c * ψ (x + Pi.single μ (-1))) =
      c * ∑ μ, (2 * ψ x - ψ (x + Pi.single μ 1) - ψ (x + Pi.single μ (-1)))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- **The lattice Laplacian on a plane wave.** -/
theorem negLapL_planeWave (p : ι → ℝ) :
    negLapL (planeWave p) = ((lapSymbol p : ℝ) : ℂ) • planeWave p := by
  funext x
  change ∑ μ, (2 * planeWave p x - planeWave p (x + Pi.single μ 1) -
      planeWave p (x + Pi.single μ (-1))) = ((lapSymbol p : ℝ) : ℂ) * planeWave p x
  unfold lapSymbol
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [planeWave_add_single, planeWave_add_single, ← two_sub_wave_sub_wave (p μ)]
  ring

/-- **A Green operator of the lattice Laplacian has the symbol of the lattice covariance.** -/
theorem hasSymbolOn_latticeCov_of_green (G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ))
    (hG : ∀ p : ι → ℝ, lapSymbol p ≠ 0 → G (negLapL (planeWave p)) = planeWave p) :
    HasSymbolOn (regularMomenta : Set (ι → ℝ)) G latticeCov := by
  intro p hp
  have hp' : lapSymbol p ≠ 0 := hp
  have h := hG p hp'
  rw [negLapL_planeWave, map_smul] at h
  have hc : ((lapSymbol p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp'
  unfold latticeCov
  rw [Complex.ofReal_inv]
  calc G (planeWave p)
      = ((lapSymbol p : ℝ) : ℂ)⁻¹ • ((lapSymbol p : ℝ) : ℂ) • G (planeWave p) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = ((lapSymbol p : ℝ) : ℂ)⁻¹ • planeWave p := by rw [h]

/-- **The block averages of a Green operator of the lattice Laplacian.** For every `J` and
    every momentum `k` where the symbol is not zero, `blockCov^[J] G` multiplies the plane wave
    of `k` by `blockStep^[J] latticeCov k`, a number within `1 / 4 ^ (J + 1)` of
    `fixedPointCov 0 k`. -/
theorem block_averages_of_a_green_operator (G : ((ι → ℤ) → ℂ) →ₗ[ℂ] ((ι → ℤ) → ℂ))
    (hG : ∀ p : ι → ℝ, lapSymbol p ≠ 0 → G (negLapL (planeWave p)) = planeWave p) (J : ℕ)
    {k : ι → ℝ} (hk : lapSymbol k ≠ 0) :
    (blockCov^[J] G) (planeWave k) =
        ((blockStep^[J] latticeCov k : ℝ) : ℂ) • planeWave k ∧
      |blockStep^[J] latticeCov k - fixedPointCov 0 k| ≤ 1 / 4 ^ (J + 1) :=
  ⟨hasSymbolOn_iterate aliasClosed_regularMomenta (hasSymbolOn_latticeCov_of_green G hG) J k hk,
    abs_blockStep_iterate_latticeCov_sub_le J hk⟩

end Lattice

end

end Aperanton.BlockAverageOfALatticeOperatorOnPlaneWaves4D
