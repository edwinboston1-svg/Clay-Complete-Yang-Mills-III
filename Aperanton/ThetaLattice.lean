/-
  Aperanton/ThetaLattice.lean

  THE THETA SERIES OF `ℤ⁴` WITH THE INVARIANT HARMONIC SEXTIC, SPHERE BY SPHERE: module C of the
  thirty-fourth stake (Langlands page, section 75, staked at `60328daa43` before any line of this file).

  `P(x) = x₀⁶ - 15 x₀⁴ x₁² + 30 x₀² x₁² x₂²` on `ℤ⁴`, and `c(N) = ∑_{|x|² = N} P(x)`.

  WHAT THIS FILE PROVES.
    TL1  `sphere4 N`, the `x ∈ ℤ⁴` with `|x|² = N`, a `Finset` (`mem_sphere4`); `sixCoeff N = c(N)`.
    TL2  `hasSum_thetaSix`: for `Im τ > 0`, `thetaSix τ = ∑_N c(N) e^(π i N τ)`.
    TL3  `hasSum_thetaEven`: for `Im z > 0`,
         `(thetaSix z + thetaSix (z + 1)) / 2 = ∑_n c(2n) (e^(2 π i z))^n`.

  The road: the product of four absolutely convergent sums over `ℤ` is the sum over `ℤ⁴` of the products
  (`hasSum_term4`); a sum over `ℤ⁴` is taken along the fibres of `x ↦ |x|²` (`hasSum_fiberwise`).
  Textbook mathematics: W = 0.
-/
module

public import Mathlib
public import Aperanton.ThetaMoments

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.ThetaLattice

open Complex Real Filter Topology
open Aperanton.ThetaMoments

noncomputable section

/-! ### TL1: the spheres of `ℤ⁴` -/

/-- `ℤ⁴`, as nested pairs. -/
abbrev Z4 := ℤ × ℤ × ℤ × ℤ

/-- The square of the norm. -/
def normSq4 (x : Z4) : ℤ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

theorem normSq4_nonneg (x : Z4) : 0 ≤ normSq4 x := by
  unfold normSq4
  positivity

/-- The box `[-B, B]⁴`. -/
def box4 (B : ℕ) : Finset Z4 :=
  (Finset.Icc (-(B : ℤ)) B) ×ˢ ((Finset.Icc (-(B : ℤ)) B) ×ˢ
    ((Finset.Icc (-(B : ℤ)) B) ×ˢ (Finset.Icc (-(B : ℤ)) B)))

/-- **TL1.** The sphere of the points of `ℤ⁴` of square norm `N`. -/
def sphere4 (N : ℕ) : Finset Z4 := (box4 (Nat.sqrt N)).filter fun x ↦ normSq4 x = (N : ℤ)

theorem mem_Icc_sqrt {N : ℕ} {t : ℤ} (ht : t ^ 2 ≤ (N : ℤ)) :
    t ∈ Finset.Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ) := by
  have habs : t.natAbs ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    have hz : ((t.natAbs ^ 2 : ℕ) : ℤ) ≤ (N : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      exact ht
    exact_mod_cast hz
  have hle : |t| ≤ (Nat.sqrt N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast habs
  exact Finset.mem_Icc.mpr (abs_le.mp hle)

/-- **TL1.** The sphere is the set of the points of square norm `N`. -/
theorem mem_sphere4 {N : ℕ} {x : Z4} : x ∈ sphere4 N ↔ normSq4 x = (N : ℤ) := by
  unfold sphere4
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨x0, x1, x2, x3⟩ := x
  have h' : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = (N : ℤ) := h
  unfold box4
  simp only [Finset.mem_product]
  exact ⟨mem_Icc_sqrt (by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]),
    mem_Icc_sqrt (by nlinarith [sq_nonneg x0, sq_nonneg x2, sq_nonneg x3]),
    mem_Icc_sqrt (by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x3]),
    mem_Icc_sqrt (by nlinarith [sq_nonneg x0, sq_nonneg x1, sq_nonneg x2])⟩

/-- The invariant harmonic sextic, in one of its forms. -/
def sixPoly (x : Z4) : ℤ :=
  x.1 ^ 6 - 15 * x.1 ^ 4 * x.2.1 ^ 2 + 30 * x.1 ^ 2 * x.2.1 ^ 2 * x.2.2.1 ^ 2

/-- **TL1.** `c(N)`, the sum of the sextic over the sphere of square norm `N`. -/
def sixCoeff (N : ℕ) : ℤ := ∑ x ∈ sphere4 N, sixPoly x

/-! ### The product of four sums over `ℤ` -/

theorem hasSum_mul_of_summable_norm' {ι ι' : Type*} {f : ι → ℂ} {g : ι' → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) (hfn : Summable fun x ↦ ‖f x‖)
    (hgn : Summable fun x ↦ ‖g x‖) :
    HasSum (fun z : ι × ι' ↦ f z.1 * g z.2) (a * b) ∧
      Summable (fun z : ι × ι' ↦ ‖f z.1 * g z.2‖) := by
  refine ⟨?_, (summable_mul_of_summable_norm hfn hgn).norm⟩
  have h := (summable_mul_of_summable_norm hfn hgn).hasSum
  rwa [← tsum_mul_tsum_of_summable_norm hfn hgn, hf.tsum_eq, hg.tsum_eq] at h

/-- The exponential of a point of `ℤ⁴`. -/
def expo4 (x : Z4) (τ : ℂ) : ℂ := cexp (π * I * (normSq4 x : ℂ) * τ)

/-- The product of four terms. -/
def term4 (a b c : ℕ) (x : Z4) (τ : ℂ) : ℂ :=
  thetaTerm a x.1 τ * (thetaTerm b x.2.1 τ * (thetaTerm c x.2.2.1 τ * thetaTerm 0 x.2.2.2 τ))

theorem term4_eq (a b c : ℕ) (x : Z4) (τ : ℂ) :
    term4 a b c x τ =
      (x.1 : ℂ) ^ (2 * a) * (x.2.1 : ℂ) ^ (2 * b) * (x.2.2.1 : ℂ) ^ (2 * c) * expo4 x τ := by
  unfold term4 thetaTerm expo4 normSq4
  have h : (π : ℂ) * I * ((x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 : ℤ) : ℂ) * τ =
      π * I * (x.1 : ℂ) ^ 2 * τ + π * I * (x.2.1 : ℂ) ^ 2 * τ + π * I * (x.2.2.1 : ℂ) ^ 2 * τ
        + π * I * (x.2.2.2 : ℂ) ^ 2 * τ := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  simp only [mul_zero, pow_zero, one_mul]
  ring

theorem hasSum_term4 (a b c : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x : Z4 ↦ term4 a b c x τ)
      (thetaMoment a τ * (thetaMoment b τ * (thetaMoment c τ * thetaMoment 0 τ))) := by
  have p2 := hasSum_mul_of_summable_norm' (hasSum_thetaTerm c hτ) (hasSum_thetaTerm 0 hτ)
    (summable_norm_thetaTerm c hτ) (summable_norm_thetaTerm 0 hτ)
  have p3 := hasSum_mul_of_summable_norm' (hasSum_thetaTerm b hτ) p2.1
    (summable_norm_thetaTerm b hτ) p2.2
  have p4 := hasSum_mul_of_summable_norm' (hasSum_thetaTerm a hτ) p3.1
    (summable_norm_thetaTerm a hτ) p3.2
  exact p4.1

/-- `Ψ` is the theta series of `ℤ⁴` with the sextic. -/
theorem hasSum_six4 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x : Z4 ↦ (sixPoly x : ℂ) * expo4 x τ) (thetaSix τ) := by
  have h1 := hasSum_term4 3 0 0 hτ
  have h2 := hasSum_term4 2 1 0 hτ
  have h3 := hasSum_term4 1 1 1 hτ
  have h := (h1.sub (h2.mul_left 15)).add (h3.mul_left 30)
  have hval : thetaMoment 3 τ * (thetaMoment 0 τ * (thetaMoment 0 τ * thetaMoment 0 τ))
      - 15 * (thetaMoment 2 τ * (thetaMoment 1 τ * (thetaMoment 0 τ * thetaMoment 0 τ)))
      + 30 * (thetaMoment 1 τ * (thetaMoment 1 τ * (thetaMoment 1 τ * thetaMoment 0 τ)))
      = thetaSix τ := by
    unfold thetaSix
    ring
  rw [hval] at h
  have hfun : (fun x : Z4 ↦ (sixPoly x : ℂ) * expo4 x τ) =
      fun x ↦ term4 3 0 0 x τ - 15 * term4 2 1 0 x τ + 30 * term4 1 1 1 x τ := by
    funext x
    rw [term4_eq, term4_eq, term4_eq]
    unfold sixPoly
    push_cast
    ring
  rw [hfun]
  exact h

/-! ### A sum along the fibres of a map to `ℕ` -/

theorem hasSum_fiberwise {ι : Type*} {F : ι → ℂ} {a : ℂ} (hF : HasSum F a) (N : ι → ℕ)
    (s : ℕ → Finset ι) (hs : ∀ M x, x ∈ s M ↔ N x = M) :
    HasSum (fun M ↦ ∑ x ∈ s M, F x) a := by
  classical
  have h1 : HasSum (F ∘ (Equiv.sigmaFiberEquiv N)) a := (Equiv.sigmaFiberEquiv N).hasSum_iff.mpr hF
  refine h1.sigma fun M ↦ ?_
  have hz : ∀ x ∉ s M, Set.indicator {x | N x = M} F x = 0 := by
    intro x hx
    have hne : x ∉ {x : ι | N x = M} := fun h ↦ hx ((hs M x).mpr h)
    exact Set.indicator_of_notMem hne F
  have hsum : HasSum (Set.indicator {x | N x = M} F)
      (∑ x ∈ s M, Set.indicator {x | N x = M} F x) := hasSum_sum_of_ne_finset_zero hz
  have he : ∑ x ∈ s M, Set.indicator {x | N x = M} F x = ∑ x ∈ s M, F x :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hmem : x ∈ {x : ι | N x = M} := (hs M x).mp hx
      exact Set.indicator_of_mem hmem F
  rw [he] at hsum
  exact (hasSum_subtype_iff_indicator (s := {x | N x = M})).mpr hsum

/-! ### TL2 and TL3 -/

theorem expo4_of_mem {N : ℕ} {x : Z4} (hx : x ∈ sphere4 N) (τ : ℂ) :
    expo4 x τ = cexp (π * I * (N : ℂ) * τ) := by
  unfold expo4
  rw [mem_sphere4.mp hx, Int.cast_natCast]

/-- **TL2.** `Ψ(τ) = ∑_N c(N) e^(π i N τ)`. -/
theorem hasSum_thetaSix {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun N : ℕ ↦ (sixCoeff N : ℂ) * cexp (π * I * (N : ℂ) * τ)) (thetaSix τ) := by
  have hs : ∀ (M : ℕ) (x : Z4), x ∈ sphere4 M ↔ (normSq4 x).toNat = M := by
    intro M x
    rw [mem_sphere4]
    constructor
    · intro h
      rw [h, Int.toNat_natCast]
    · intro h
      rw [← h, Int.toNat_of_nonneg (normSq4_nonneg x)]
  have h := hasSum_fiberwise (hasSum_six4 hτ) (fun x ↦ (normSq4 x).toNat) sphere4 hs
  have hfun : (fun N : ℕ ↦ (sixCoeff N : ℂ) * cexp (π * I * (N : ℂ) * τ)) =
      fun M ↦ ∑ x ∈ sphere4 M, (sixPoly x : ℂ) * expo4 x τ := by
    funext M
    unfold sixCoeff
    rw [Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [expo4_of_mem hx]
  rw [hfun]
  exact h

theorem cexp_pi_nat (M : ℕ) : cexp (π * I * (M : ℂ)) = (-1) ^ M := by
  rw [show (π : ℂ) * I * (M : ℂ) = (M : ℂ) * (π * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

/-- **TL3.** `(Ψ(z) + Ψ(z + 1)) / 2 = ∑_n c(2n) q^n` with `q = e^(2 π i z)`. -/
theorem hasSum_thetaEven {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ ↦ (sixCoeff (2 * n) : ℂ) * cexp (2 * π * I * z) ^ n)
      ((thetaSix z + thetaSix (z + 1)) / 2) := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have h := ((hasSum_thetaSix hz).add (hasSum_thetaSix hz1)).div_const 2
  have hshift : ∀ M : ℕ, cexp (π * I * (M : ℂ) * (z + 1)) =
      cexp (π * I * (M : ℂ) * z) * (-1) ^ M := by
    intro M
    rw [show (π : ℂ) * I * (M : ℂ) * (z + 1) = π * I * (M : ℂ) * z + π * I * (M : ℂ) by ring,
      Complex.exp_add, cexp_pi_nat]
  have hodd : ∀ M : ℕ, M ∉ Set.range (fun n : ℕ ↦ 2 * n) →
      ((sixCoeff M : ℂ) * cexp (π * I * (M : ℂ) * z)
        + (sixCoeff M : ℂ) * cexp (π * I * (M : ℂ) * (z + 1))) / 2 = 0 := by
    intro M hM
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' M
    · exact absurd ⟨k, hk.symm⟩ hM
    · rw [hshift, hk, Odd.neg_one_pow (odd_two_mul_add_one k)]
      ring
  have heven : ∀ n : ℕ, ((sixCoeff (2 * n) : ℂ) * cexp (π * I * ((2 * n : ℕ) : ℂ) * z)
      + (sixCoeff (2 * n) : ℂ) * cexp (π * I * ((2 * n : ℕ) : ℂ) * (z + 1))) / 2 =
      (sixCoeff (2 * n) : ℂ) * cexp (2 * π * I * z) ^ n := by
    intro n
    rw [hshift, Even.neg_one_pow (even_two_mul n), ← Complex.exp_nat_mul]
    have he : (π : ℂ) * I * ((2 * n : ℕ) : ℂ) * z = (n : ℂ) * (2 * π * I * z) := by
      push_cast
      ring
    rw [he]
    ring
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by
    have : 2 * a = 2 * b := hab
    omega
  have h' := (hinj.hasSum_iff hodd).mpr h
  have hfe : (fun n : ℕ ↦ (sixCoeff (2 * n) : ℂ) * cexp (2 * π * I * z) ^ n) =
      (fun M : ℕ ↦ ((sixCoeff M : ℂ) * cexp (π * I * (M : ℂ) * z)
        + (sixCoeff M : ℂ) * cexp (π * I * (M : ℂ) * (z + 1))) / 2) ∘ fun n : ℕ ↦ 2 * n := by
    funext n
    exact (heven n).symm
  rw [hfe]
  exact h'

end

end Aperanton.ThetaLattice
