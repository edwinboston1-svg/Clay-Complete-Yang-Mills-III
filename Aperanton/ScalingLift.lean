/-
  Aperanton/ScalingLift.lean -- A SCALING OF TWO REDUCED CURVES THAT COMMUTES WITH THE TWO FROBENIUS
  MAPS IS THE REDUCTION OF A HOMOTHETY OF THE TWO LATTICES; THE PART AT `p` IN A RING WITH A NORM;
  THE COMPOSITE OF TWO SCALINGS; THE POWER STATEMENT FOR THE STABILISERS.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 43 (staked before this module, commit 23a1d7a45d).  Seat iii-6f, 2026-11-17.  The third
  module of the Lane 2 glue.  It rests on `redMap`, `redEnd`, `pairRing`, `degMap` and the scalings
  of seat bb5b99c7 (`MapsOfACurve`, `MapsOfTwoCurves`, `FrobeniusOnTheModel`) and on
  `KernelHomothety` of this seat.

    SL1 `norm_intCast_mul`, SL2 `norm_lin`: a ring with a norm.
    SL3 `exists_coprime_multiple`: a member that commutes with `π` (`N π = p`, `T(π) = t`,
        `t² < 4p`) has a multiple by a natural number prime to `p` in `ℤπ + ℤ`.
        `exists_coprime_lift`: with a partner `β α = n`, `p ∤ n`, the norm of that multiple is
        positive and prime to `p`.
    SL4 `scaleMap_comp`, and `scaleMap_one`.
    SL5 `scaling_lift`: the homothety.
    SL6 `scaling_pow_eq_one`: the power statement.

  WHAT THIS IS NOT.  The commutation of a scaling with the two Frobenius maps is a hypothesis of SL5
  and SL6; the lattice of a reduced form is not here.  `DeuringLiftAt p t` is not proved for any
  `p`, `t`.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.KernelHomothety
public import Aperanton.FrobeniusOnTheModel
public import Aperanton.ReductionSqueeze

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.ScalingLift

open Aperanton.ReductionOfPoints Aperanton.EvaluationValuation Aperanton.TwistDegree
  Aperanton.TwistComposition Aperanton.ReductionOfComposition Aperanton.ReductionOfValues
  Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization Aperanton.WeierstrassIsogeny
  Aperanton.MapsOfACurve Aperanton.ReductionOfLatticeMaps Aperanton.MapsOfTwoCurves
  Aperanton.FrobeniusOnTheModel Aperanton.KernelHomothety

noncomputable section

/-! ### A. A ring with a norm -/

section NormRing

variable {R : Type*} [Ring R] {N : R → ℤ}

/-- **SL1.** The norm of an integer multiple. -/
theorem norm_intCast_mul (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) (n : ℤ)
    (x : R) : N ((n : R) * x) = n ^ 2 * N x := by
  rw [← zsmul_eq_mul, norm_zsmul_of_par hpar]

/-- **SL2.** The norm on `ℤπ + ℤ`. -/
theorem norm_lin (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) (h1 : N 1 = 1)
    (π : R) (x y : ℤ) :
    N (x • π + y • (1 : R)) = x ^ 2 * N π + x * y * normTrace N π + y ^ 2 := by
  have h := ReductionSqueeze.quad_two N hpar π 1 x y
  rw [h]
  simp only [normTrace, h1]
  ring

/-- **SL3, the part at `p`.** A member that commutes with `π`, `N π = p`, `T(π) = t`, `t² < 4p`, has a
multiple by a natural number prime to `p` in `ℤπ + ℤ`. -/
theorem exists_coprime_multiple
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y) (hzero : ∀ x, N x = 0 ↔ x = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℤ} {π α : R} (hNπ : N π = p)
    (hT : normTrace N π = t) (hlt : t ^ 2 < 4 * (p : ℤ)) (hcomm : π * α = α * π) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ¬ p ∣ N₀ ∧ ∃ x y : ℤ, (N₀ : ℤ) • α = x • π + y • (1 : R) := by
  have hD := comm_disc_smul_eq hpar h1 hmul hzero hcomm
  rw [hNπ, hT] at hD
  have hDpos : 0 < 4 * (p : ℤ) - t ^ 2 := by linarith
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (p : ℤ) ≠ 0 := by omega
  by_cases hdvd : (p : ℤ) ∣ 4 * (p : ℤ) - t ^ 2
  · -- then `t = 0`
    have hpt2 : (p : ℤ) ∣ t ^ 2 := by
      have h4 : (p : ℤ) ∣ 4 * (p : ℤ) := Dvd.intro_left 4 rfl
      have := Int.dvd_sub h4 hdvd
      simpa using this
    obtain ⟨t', ht'⟩ := hpint.dvd_of_dvd_pow hpt2
    have ht0 : t = 0 := by
      have h0 : t' = 0 := by
        by_contra hne
        have h1' : 1 ≤ t' ^ 2 := by
          have := sq_nonneg t'
          have h2 : t' ^ 2 ≠ 0 := pow_ne_zero 2 hne
          omega
        rw [ht', mul_pow] at hlt
        have h3 : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ 2 * t' ^ 2 :=
          mul_le_mul_of_nonneg_left h1' (sq_nonneg _)
        have h4 := mul_nonneg (sub_nonneg.mpr hp5') (by omega : (0 : ℤ) ≤ p)
        nlinarith
      rw [ht', h0, mul_zero]
    subst ht0
    set Tα := normTrace N α with hTα
    set Af := normForm N π α with hAf
    have hD' : (4 * (p : ℤ)) • α = (2 * Af) • π + (2 * Tα * (p : ℤ)) • (1 : R) := by
      have e1 : 4 * (p : ℤ) - 0 ^ 2 = 4 * (p : ℤ) := by ring
      have e2 : 2 * Af - 0 * Tα = 2 * Af := by ring
      have e3 : 2 * Tα * (p : ℤ) - 0 * Af = 2 * Tα * (p : ℤ) := by ring
      rw [e1, e2, e3] at hD
      exact hD
    have hN := congrArg N hD'
    rw [norm_zsmul_of_par hpar, norm_lin hpar h1, hNπ, hT] at hN
    have hA2 : (2 * Af) ^ 2 = (p : ℤ) * (16 * N α - 4 * Tα ^ 2) := by
      apply mul_left_cancel₀ hp0
      linear_combination -hN
    obtain ⟨A', hA'⟩ := hpint.dvd_of_dvd_pow ⟨_, hA2⟩
    have he : (p : ℤ) • ((4 : ℤ) • α - A' • π - (2 * Tα) • (1 : R)) = 0 := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      have e1 : (p : ℤ) * 4 = 4 * (p : ℤ) := by ring
      have e2 : (p : ℤ) * A' = 2 * Af := hA'.symm
      have e3 : (p : ℤ) * (2 * Tα) = 2 * Tα * (p : ℤ) := by ring
      rw [e1, e2, e3, hD']
      abel
    have hNe := congrArg N he
    rw [norm_zsmul_of_par hpar, norm_zero_of_par hpar] at hNe
    have he0 : N ((4 : ℤ) • α - A' • π - (2 * Tα) • (1 : R)) = 0 := by
      rcases mul_eq_zero.mp hNe with h | h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hp0
      · exact h
    have hz := (hzero _).mp he0
    refine ⟨4, by norm_num, ?_, A', 2 * Tα, ?_⟩
    · intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    · rw [sub_eq_zero, sub_eq_iff_eq_add] at hz
      rw [Nat.cast_ofNat, hz, add_comm]
  · refine ⟨(4 * (p : ℤ) - t ^ 2).toNat, by omega, ?_,
      2 * normForm N π α - t * normTrace N α,
      2 * normTrace N α * (p : ℤ) - t * normForm N π α, ?_⟩
    · intro h
      apply hdvd
      have e : (((4 * (p : ℤ) - t ^ 2).toNat : ℕ) : ℤ) = 4 * (p : ℤ) - t ^ 2 :=
        Int.toNat_of_nonneg hDpos.le
      rw [← e]
      exact Int.natCast_dvd_natCast.mpr h
    · rw [Int.toNat_of_nonneg hDpos.le]
      exact hD

/-- **SL3, with a partner.** If moreover `β α = n` with `p ∤ n` and the norm is not negative, the norm
`x² p + x y t + y²` of the multiple is positive and prime to `p`. -/
theorem exists_coprime_lift
    (hpar : ∀ x y, N (x + y) + N (x - y) = 2 * N x + 2 * N y) (h1 : N 1 = 1)
    (hmul : ∀ x y, N (x * y) = N x * N y) (hzero : ∀ x, N x = 0 ↔ x = 0)
    (hnn : ∀ x, 0 ≤ N x) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℤ} {π α β : R}
    (hNπ : N π = p) (hT : normTrace N π = t) (hlt : t ^ 2 < 4 * (p : ℤ))
    (hcomm : π * α = α * π) {n : ℕ} (hn0 : 0 < n) (hn : ¬ p ∣ n)
    (hβα : β * α = ((n : ℤ) : R)) :
    ∃ (N₀ : ℕ) (x y : ℤ), 0 < N₀ ∧ ¬ p ∣ N₀ ∧ (N₀ : ℤ) • α = x • π + y • (1 : R) ∧
      0 < x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 ∧
      ¬ (p : ℤ) ∣ x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 := by
  obtain ⟨N₀, hN₀, hpN₀, x, y, hrel⟩ :=
    exists_coprime_multiple hpar h1 hmul hzero hp hp5 hNπ hT hlt hcomm
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdeg : N β * N α = (n : ℤ) ^ 2 := by
    rw [← hmul, hβα]
    have h := norm_intCast_mul hpar (n : ℤ) (1 : R)
    rw [mul_one, h1, mul_one] at h
    exact h
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  have hα0 : N α ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdeg
    have h3 : (0 : ℤ) < (n : ℤ) ^ 2 := pow_pos hn0' 2
    omega
  have hαpos : 0 < N α := lt_of_le_of_ne (hnn α) (Ne.symm hα0)
  have hpα : ¬ (p : ℤ) ∣ N α := by
    intro hdv
    have h1' : (p : ℤ) ∣ (n : ℤ) ^ 2 := by
      rw [← hdeg]
      exact Dvd.dvd.mul_left hdv _
    exact hn (Int.natCast_dvd_natCast.mp (hpint.dvd_of_dvd_pow h1'))
  have hm : x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 = (N₀ : ℤ) ^ 2 * N α := by
    rw [← norm_zsmul_of_par hpar, hrel, norm_lin hpar h1, hNπ, hT]
  have hN₀' : (0 : ℤ) < N₀ := by exact_mod_cast hN₀
  refine ⟨N₀, x, y, hN₀, hpN₀, hrel, ?_, ?_⟩
  · rw [hm]
    exact mul_pos (pow_pos hN₀' 2) hαpos
  · rw [hm]
    intro h
    rcases hpint.dvd_or_dvd h with h | h
    · exact hpN₀ (Int.natCast_dvd_natCast.mp (hpint.dvd_of_dvd_pow h))
    · exact hpα h

end NormRing

/-! ### B. The composite of two scalings -/

section Scale

variable {k : Type*} [Field k] [DecidableEq k]

/-- **SL4.** The scaling by `v₂` after the scaling by `v₁` is the scaling by `v₂ v₁`. -/
theorem scaleMap_comp {a b a' b' a'' b'' : k} (h2 : (2 : k) ≠ 0)
    (hd' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) (hd'' : 4 * a'' ^ 3 + 27 * b'' ^ 2 ≠ 0)
    (v₁ v₂ : k) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (ha₁ : a' = v₁ ^ 4 * a) (hb₁ : b' = v₁ ^ 6 * b)
    (ha₂ : a'' = v₂ ^ 4 * a') (hb₂ : b'' = v₂ ^ 6 * b')
    (ha : a'' = (v₂ * v₁) ^ 4 * a) (hb : b'' = (v₂ * v₁) ^ 6 * b) :
    (scaleMap h2 hd'' v₂ hv₂ ha₂ hb₂).comp (scaleMap h2 hd' v₁ hv₁ ha₁ hb₁) =
      scaleMap h2 hd'' (v₂ * v₁) (mul_ne_zero hv₂ hv₁) ha hb := by
  ext P
  rcases eq_zero_or_some P with rfl | ⟨x, y, h, rfl⟩
  · simp only [map_zero]
  · obtain ⟨h', e⟩ := scaleMap_some h2 hd' v₁ hv₁ ha₁ hb₁ h
    obtain ⟨h'', e2⟩ := scaleMap_some h2 hd'' v₂ hv₂ ha₂ hb₂ h'
    obtain ⟨h3, e3⟩ := scaleMap_some h2 hd'' (v₂ * v₁) (mul_ne_zero hv₂ hv₁) ha hb h
    show scaleMap h2 hd'' v₂ hv₂ ha₂ hb₂
      (scaleMap h2 hd' v₁ hv₁ ha₁ hb₁ (WeierstrassCurve.Affine.Point.some x y h)) =
      scaleMap h2 hd'' (v₂ * v₁) (mul_ne_zero hv₂ hv₁) ha hb
        (WeierstrassCurve.Affine.Point.some x y h)
    rw [e, e2, e3]
    refine WeierstrassIsogeny.point_some_congr _ _ ?_ ?_ <;> ring

/-- The scaling by `1` is the identity map. -/
theorem scaleMap_one {a b : k} (h2 : (2 : k) ≠ 0) (hd : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (ha : a = (1 : k) ^ 4 * a) (hb : b = (1 : k) ^ 6 * b) :
    scaleMap h2 hd 1 one_ne_zero ha hb = AddMonoidHom.id _ := by
  ext P
  rcases eq_zero_or_some P with rfl | ⟨x, y, h, rfl⟩
  · simp only [map_zero]
  · obtain ⟨h', e⟩ := scaleMap_some h2 hd 1 one_ne_zero ha hb h
    show scaleMap h2 hd 1 one_ne_zero ha hb (WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x y h
    rw [e]
    refine WeierstrassIsogeny.point_some_congr _ _ ?_ ?_ <;> ring

end Scale

/-! ### C. The lift -/

section Lift

variable (A : ValuationSubring ℂ) [IsAlgClosed (ResidueField A)]

omit [IsAlgClosed (ResidueField A)] in
open Classical in
/-- The reduction of the point of an integer multiple. -/
theorem redSp_ptL_intCast_mul {a b : A} (hg : Good A a b) (L : PeriodPair)
    (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L) (m : ℤ) (z : ℂ) :
    redSp A hg ha hb (ptL L ((m : ℂ) * z)) = m • redSp A hg ha hb (ptL L z) := by
  have e : ptL L ((m : ℂ) * z) = m • ptL L z := by
    have h := map_zsmul (ptHom L) m z
    rw [zsmul_eq_mul] at h
    exact h
  rw [e, map_zsmul]

omit [IsAlgClosed (ResidueField A)] in
/-- An integer prime to the residue characteristic is a unit of the place. -/
theorem isUnit_intCast_of_not_dvd {p : ℕ} [CharP (ResidueField A) p] {j : ℤ}
    (hj : ¬ (p : ℤ) ∣ j) : IsUnit ((j : ℤ) : A) := by
  apply isUnit_of_residue_ne_zero (ρ := residue A)
  rw [map_intCast]
  intro h0
  exact hj ((CharP.intCast_eq_zero_iff (ResidueField A) p j).mp h0)

open Classical in
/-- **SL5, the lift.** A scaling of the two reduced curves that commutes with the two Frobenius maps is
the reduction of a homothety of the two lattices. -/
theorem scaling_lift {a₁ b₁ a₂ b₂ : A} (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂)
    (L₁ L₂ : PeriodPair) (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁)
    (ha₂ : (a₂ : ℂ) = aL L₂) (hb₂ : (b₂ : ℂ) = bL L₂) {ω : ℂ}
    (hω₁ : ∀ z ∈ L₁.lattice, ω * z ∈ L₁.lattice) (hω₂ : ∀ z ∈ L₂.lattice, ω * z ∈ L₂.lattice)
    {t : ℤ} {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p] (hp : 0 < p) (hp5 : 5 ≤ p)
    (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0) {lam : ℂ} {n : ℕ}
    (H : IsMap L₁ L₂ lam n) (hn : ¬ p ∣ n) (v : ResidueField A) (hv : v ≠ 0)
    (hav : residue A a₂ = v ^ 4 * residue A a₁) (hbv : residue A b₂ = v ^ 6 * residue A b₁)
    (hcomm : ∀ P,
      scaleMap (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A)) v hv hav hbv
        (redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ (isMap_of_quadratic L₁ hω₁ hp hq) P) =
      redMap A hg₂ hg₂ L₂ L₂ ha₂ hb₂ ha₂ hb₂ (isMap_of_quadratic L₂ hω₂ hp hq)
        (scaleMap (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A)) v hv hav hbv P)) :
    ∃ (N₀ : ℕ) (x y : ℤ), 0 < N₀ ∧ ¬ p ∣ N₀ ∧ (y : ℂ) + x * ω ≠ 0 ∧
      (∀ z : ℂ, (N₀ : ℤ) • redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H
          (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
        scaleMap (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A)) v hv hav hbv
          (redSp A hg₁ ha₁ hb₁ (ptL L₁ (((y : ℂ) + x * ω) * z)))) ∧
      ∀ w : ℂ, w ∈ L₁.lattice ↔ (N₀ : ℂ) * lam / ((y : ℂ) + x * ω) * w ∈ L₂.lattice := by
  have hpr : p.Prime := Fact.out
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpr
  have h2k : (2 : ResidueField A) ≠ 0 := hg₁.two_ne_zero (residue A)
  have hd₁ : 4 * residue A a₁ ^ 3 + 27 * residue A b₁ ^ 2 ≠ 0 := hg₁.disc_ne_zero (residue A)
  have hd₂ : 4 * residue A a₂ ^ 3 + 27 * residue A b₂ ^ 2 ≠ 0 := hg₂.disc_ne_zero (residue A)
  obtain ⟨hav', hbv'⟩ := scale_back_eqs hv hav hbv
  set σ := scaleMap (hg₂.two_ne_zero (residue A)) (hg₂.disc_ne_zero (residue A)) v hv hav hbv
    with hσdef
  set ψ := redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H with hψdef
  set π₁ := redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ (isMap_of_quadratic L₁ hω₁ hp hq) with hπ₁def
  set π₂ := redMap A hg₂ hg₂ L₂ L₂ ha₂ hb₂ ha₂ hb₂ (isMap_of_quadratic L₂ hω₂ hp hq) with hπ₂def
  let σ' : (short (residue A a₂) (residue A b₂)).Point →+
      (short (residue A a₁) (residue A b₁)).Point :=
    scaleMap h2k hd₁ v⁻¹ (inv_ne_zero hv) hav' hbv'
  let ψb := redMap A hg₂ hg₁ L₂ L₁ ha₂ hb₂ ha₁ hb₁ H.back
  -- pointwise facts
  have hσ'σ : ∀ P, σ' (σ P) = P := fun P =>
    DFunLike.congr_fun (scaleMap_back h2k hd₁ hd₂ v hv hav hbv hav' hbv') P
  have hσσ' : ∀ Q, σ (σ' Q) = Q := fun Q =>
    DFunLike.congr_fun (scaleMap_forth h2k hd₁ hd₂ v hv hav hbv hav' hbv') Q
  have hsurj₁ : ∀ Q : (short (residue A a₁) (residue A b₁)).Point,
      ∃ z : ℂ, redSp A hg₁ ha₁ hb₁ (ptL L₁ z) = Q := by
    intro Q
    obtain ⟨P, rfl⟩ := redSp_surjective A hg₁ ha₁ hb₁ Q
    obtain ⟨z, rfl⟩ := ptL_surjective L₁ P
    exact ⟨z, rfl⟩
  have hψ : ∀ z : ℂ, ψ (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
      redSp A hg₂ ha₂ hb₂ (ptL L₂ (lam * z)) :=
    fun z => redMap_apply A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H z
  have hψb : ∀ z : ℂ, ψb (redSp A hg₂ ha₂ hb₂ (ptL L₂ z)) =
      redSp A hg₁ ha₁ hb₁ (ptL L₁ ((n : ℂ) / lam * z)) :=
    fun z => redMap_apply A hg₂ hg₁ L₂ L₁ ha₂ hb₂ ha₁ hb₁ H.back z
  have hπ₁ : ∀ z : ℂ, π₁ (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
      redSp A hg₁ ha₁ hb₁ (ptL L₁ (ω * z)) :=
    fun z => redMap_apply A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ (isMap_of_quadratic L₁ hω₁ hp hq) z
  have hπ₂ : ∀ z : ℂ, π₂ (redSp A hg₂ ha₂ hb₂ (ptL L₂ z)) =
      redSp A hg₂ ha₂ hb₂ (ptL L₂ (ω * z)) :=
    fun z => redMap_apply A hg₂ hg₂ L₂ L₂ ha₂ hb₂ ha₂ hb₂ (isMap_of_quadratic L₂ hω₂ hp hq) z
  have hψπ : ∀ Q, ψ (π₁ Q) = π₂ (ψ Q) := by
    intro Q
    obtain ⟨z, rfl⟩ := hsurj₁ Q
    rw [hπ₁, hψ, hψ, hπ₂]
    have e : lam * (ω * z) = ω * (lam * z) := by ring
    rw [e]
  have hσ'π : ∀ Q, σ' (π₂ Q) = π₁ (σ' Q) := by
    intro Q
    have h := hcomm (σ' Q)
    rw [hσσ'] at h
    rw [← h, hσ'σ]
  -- the three members of the ring of the first reduced curve
  have hαag := AgreesH.comp (agreesH_redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H)
    (agreesH_scale (hg₂.two_ne_zero (residue A)) hd₁ v⁻¹ (inv_ne_zero hv) hav' hbv')
    (uDeg_redTw_pointT_pos A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H)
  have hβag := AgreesH.comp
    (agreesH_scale (hg₁.two_ne_zero (residue A)) hd₂ v hv hav hbv)
    (agreesH_redMap A hg₂ hg₁ L₂ L₁ ha₂ hb₂ ha₁ hb₁ H.back)
    (by rw [uDeg_scalePt _ hd₂ v hv hav hbv]; exact one_pos)
  let αR : pairRing h2k hd₁ := ⟨σ'.comp ψ, (mem_pairRing h2k hd₁).mpr ⟨_, hαag⟩⟩
  let βR : pairRing h2k hd₁ := ⟨ψb.comp σ, (mem_pairRing h2k hd₁).mpr ⟨_, hβag⟩⟩
  let πR : pairRing h2k hd₁ := redEnd A hg₁ L₁ ha₁ hb₁ (isMap_of_quadratic L₁ hω₁ hp hq)
  have hcommR : πR * αR = αR * πR := by
    apply Subtype.ext
    refine AddMonoidHom.ext fun Q => ?_
    show π₁ (σ' (ψ Q)) = σ' (ψ (π₁ Q))
    rw [hψπ, hσ'π]
  have hβα : βR * αR = ((n : ℤ) : pairRing h2k hd₁) := by
    apply Subtype.ext
    refine AddMonoidHom.ext fun Q => ?_
    obtain ⟨z, rfl⟩ := hsurj₁ Q
    show ψb (σ (σ' (ψ (redSp A hg₁ ha₁ hb₁ (ptL L₁ z))))) =
      (n : ℤ) • redSp A hg₁ ha₁ hb₁ (ptL L₁ z)
    rw [hσσ', hψ, hψb, ← redSp_ptL_intCast_mul A hg₁ L₁ ha₁ hb₁]
    have e : (n : ℂ) / lam * (lam * z) = ((n : ℤ) : ℂ) * z := by
      rw [Int.cast_natCast]
      field_simp [H.ne]
    rw [e]
  have hNπ : degMap h2k hd₁ πR = p :=
    degMap_redEnd_quadratic A hg₁ L₁ ha₁ hb₁ hω₁ hp hlt hq
  have hTπ : normTrace (degMap h2k hd₁) πR = t :=
    normTrace_redEnd_quadratic A hg₁ L₁ ha₁ hb₁ hω₁ hp hlt hq
  have hnn : ∀ e : pairRing h2k hd₁, 0 ≤ degMap h2k hd₁ e := fun e => by
    unfold degMap
    exact Int.natCast_nonneg _
  obtain ⟨N₀, x, y, hN₀, hpN₀, hrel, hmpos, hpm⟩ :=
    exists_coprime_lift (degMap_par h2k hd₁) (degMap_one h2k hd₁) (degMap_mul h2k hd₁)
      (degMap_eq_zero h2k hd₁) hnn hpr hp5 hNπ hTπ hlt hcommR H.pos hn hβα
  -- the multiplication `μ = y + xω`
  have hμμ : ((y : ℂ) + x * ω) * ((y : ℂ) + x * ((t : ℂ) - ω)) =
      ((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 : ℤ) : ℂ) := by
    push_cast
    linear_combination (-(x : ℂ) ^ 2) * hq
  have hμ : (y : ℂ) + x * ω ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hμμ
    have h3 : ((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr hmpos.ne'
    exact h3 hμμ.symm
  have hmnat : (((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2).toNat : ℕ) : ℤ) =
      x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 := Int.toNat_of_nonneg hmpos.le
  have hstab : ∀ (c d : ℤ) (z : ℂ), z ∈ L₁.lattice → ((c : ℂ) + d * ω) * z ∈ L₁.lattice := by
    intro c d z hz
    have e : ((c : ℂ) + d * ω) * z = c • z + d • (ω * z) := by
      simp only [zsmul_eq_mul]
      ring
    rw [e]
    exact add_mem (zsmul_mem hz c) (zsmul_mem (hω₁ z hz) d)
  have H' : IsMap L₁ L₁ ((y : ℂ) + x * ω) (x ^ 2 * (p : ℤ) + x * y * t + y ^ 2).toNat :=
    { ne := hμ
      pos := by omega
      map := fun z hz => hstab y x z hz
      dual := fun s hs => by
        have e0 : (((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2).toNat : ℕ) : ℂ) =
            ((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2 : ℤ) : ℂ) := by
          rw [← hmnat, Int.cast_natCast, hmnat]
        have e : (((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2).toNat : ℕ) : ℂ) * s =
            ((((y + x * t : ℤ) : ℤ) : ℂ) + ((-x : ℤ) : ℂ) * ω) * (((y : ℂ) + x * ω) * s) := by
          rw [e0, ← hμμ]
          push_cast
          ring
        rw [e]
        exact hstab _ _ _ hs }
  have H'' : IsMap L₁ L₂ ((N₀ : ℂ) * lam) (N₀ * n) :=
    { ne := mul_ne_zero (Nat.cast_ne_zero.mpr hN₀.ne') H.ne
      pos := Nat.mul_pos hN₀ H.pos
      map := fun z hz => by
        have e : (N₀ : ℂ) * lam * z = (N₀ : ℤ) • (lam * z) := by
          rw [zsmul_eq_mul, Int.cast_natCast]
          ring
        rw [e]
        exact zsmul_mem (H.map z hz) _
      dual := fun s hs => by
        have h := H.dual ((N₀ : ℂ) * s) (by
          have e : lam * ((N₀ : ℂ) * s) = (N₀ : ℂ) * lam * s := by ring
          rw [e]
          exact hs)
        have e : ((N₀ * n : ℕ) : ℂ) * s = (n : ℂ) * ((N₀ : ℂ) * s) := by
          push_cast
          ring
        rw [e]
        exact h }
  have hu1 : IsUnit ((((N₀ * n : ℕ) : ℤ)) : A) := by
    apply isUnit_intCast_of_not_dvd A (p := p)
    intro h
    rw [Nat.cast_mul] at h
    rcases hpint.dvd_or_dvd h with h | h
    · exact hpN₀ (Int.natCast_dvd_natCast.mp h)
    · exact hn (Int.natCast_dvd_natCast.mp h)
  have hu2 : IsUnit (((((x ^ 2 * (p : ℤ) + x * y * t + y ^ 2).toNat : ℕ) : ℤ)) : A) := by
    rw [hmnat]
    exact isUnit_intCast_of_not_dvd A hpm
  -- (i)
  have hrel' : ((y : pairRing h2k hd₁) + (x : pairRing h2k hd₁) * πR) =
      ((N₀ : ℤ) : pairRing h2k hd₁) * αR := by
    have h := hrel
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_one] at h
    rw [h, add_comm]
  have hi : ∀ z : ℂ, (N₀ : ℤ) • ψ (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
      σ (redSp A hg₁ ha₁ hb₁ (ptL L₁ (((y : ℂ) + x * ω) * z))) := by
    intro z
    have h1 : ((((y : pairRing h2k hd₁) + (x : pairRing h2k hd₁) * πR : pairRing h2k hd₁)) :
        AddMonoid.End (short (residue A a₁) (residue A b₁)).Point)
          (redSp A hg₁ ha₁ hb₁ (ptL L₁ z)) =
        redSp A hg₁ ha₁ hb₁ (ptL L₁ (((y : ℂ) + x * ω) * z)) :=
      redEnd_order_apply A hg₁ L₁ ha₁ hb₁ hω₁ hp hq y x z
    rw [hrel', Subring.coe_mul, Subring.coe_intCast] at h1
    have h4 : (N₀ : ℤ) • σ' (ψ (redSp A hg₁ ha₁ hb₁ (ptL L₁ z))) =
        redSp A hg₁ ha₁ hb₁ (ptL L₁ (((y : ℂ) + x * ω) * z)) := by
      rw [← AddMonoid.End.intCast_apply]
      exact h1
    rw [← h4, map_zsmul, hσσ']
  -- (ii)
  have hσinj : Function.Injective σ := Function.LeftInverse.injective hσ'σ
  have hcomp : ∀ P, redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H'' P =
      σ (redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' P) := by
    intro P
    obtain ⟨z, rfl⟩ := hsurj₁ P
    rw [redMap_apply, redMap_apply, ← hi z, hψ, ← redSp_ptL_intCast_mul A hg₂ L₂ ha₂ hb₂]
    have e : (N₀ : ℂ) * lam * z = ((N₀ : ℤ) : ℂ) * (lam * z) := by
      rw [Int.cast_natCast]
      ring
    rw [e]
  exact ⟨N₀, x, y, hN₀, hpN₀, hμ, hi,
    mem_iff_div_mul_mem A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H'' H' hu1 hu2 σ hσinj hcomp⟩

open Classical in
/-- **SL6, the power statement.** If `N₀ • R z = σ (R (μ z))` at every `z` for the scaling `σ` by `v`
of one reduced curve, and `(N₀/μ)^j = 1`, then `v^j = 1`. -/
theorem scaling_pow_eq_one {a b : A} (hg : Good A a b) (L : PeriodPair) (ha : (a : ℂ) = aL L)
    (hb : (b : ℂ) = bL L) (v : ResidueField A) (hv : v ≠ 0)
    (hav : residue A a = v ^ 4 * residue A a) (hbv : residue A b = v ^ 6 * residue A b)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {μ : ℂ} (hμ : μ ≠ 0)
    (hrel : ∀ z : ℂ, (N₀ : ℤ) • redSp A hg ha hb (ptL L z) =
      scaleMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) v hv hav hbv
        (redSp A hg ha hb (ptL L (μ * z))))
    {j : ℕ} (hj : ((N₀ : ℂ) / μ) ^ j = 1) : v ^ j = 1 := by
  have h2k : (2 : ResidueField A) ≠ 0 := hg.two_ne_zero (residue A)
  have hd : 4 * residue A a ^ 3 + 27 * residue A b ^ 2 ≠ 0 := hg.disc_ne_zero (residue A)
  have hmem : (scaleMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) v hv hav hbv :
      AddMonoid.End (short (residue A a) (residue A b)).Point) ∈ pairRing h2k hd :=
    (mem_pairRing h2k hd).mpr ⟨_, agreesH_scale h2k hd v hv hav hbv⟩
  set σ := scaleMap (hg.two_ne_zero (residue A)) (hg.disc_ne_zero (residue A)) v hv hav hbv
    with hσdef
  let σE : AddMonoid.End (short (residue A a) (residue A b)).Point := σ
  let s : pairRing h2k hd := ⟨σE, hmem⟩
  have hsurj : ∀ Q : (short (residue A a) (residue A b)).Point,
      ∃ z : ℂ, redSp A hg ha hb (ptL L z) = Q := by
    intro Q
    obtain ⟨P, rfl⟩ := redSp_surjective A hg ha hb Q
    obtain ⟨z, rfl⟩ := ptL_surjective L P
    exact ⟨z, rfl⟩
  have hit : ∀ (i : ℕ) (z : ℂ), ((N₀ : ℤ) ^ i) • redSp A hg ha hb (ptL L z) =
      (σE ^ i) (redSp A hg ha hb (ptL L (μ ^ i * z))) := by
    intro i
    induction i with
    | zero =>
      intro z
      rw [pow_zero, pow_zero, pow_zero, one_smul, one_mul]
      rfl
    | succ i ih =>
      intro z
      have h1 : ((N₀ : ℤ) ^ (i + 1)) • redSp A hg ha hb (ptL L z) =
          ((N₀ : ℤ) ^ i) • σ (redSp A hg ha hb (ptL L (μ * z))) := by
        rw [pow_succ, mul_smul, hrel z]
      have h2 : ((N₀ : ℤ) ^ i) • σ (redSp A hg ha hb (ptL L (μ * z))) =
          σ (((N₀ : ℤ) ^ i) • redSp A hg ha hb (ptL L (μ * z))) := (map_zsmul σ _ _).symm
      have h3 : (σE ^ (i + 1)) (redSp A hg ha hb (ptL L (μ ^ (i + 1) * z))) =
          σ ((σE ^ i) (redSp A hg ha hb (ptL L (μ ^ i * (μ * z))))) := by
        rw [pow_succ' σE i, pow_succ μ i, mul_assoc]
        rfl
      rw [h1, h2, ih (μ * z), h3]
  have hμj : μ ^ j = (N₀ : ℂ) ^ j := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero j hμ)] at hj
    exact hj.symm
  have hfix : ∀ Q, ((N₀ : ℤ) ^ j) • ((σE ^ j) Q - Q) = 0 := by
    intro Q
    obtain ⟨z, rfl⟩ := hsurj Q
    have h := hit j z
    rw [hμj] at h
    have e : redSp A hg ha hb (ptL L ((N₀ : ℂ) ^ j * z)) =
        ((N₀ : ℤ) ^ j) • redSp A hg ha hb (ptL L z) := by
      rw [← redSp_ptL_intCast_mul A hg L ha hb]
      push_cast
      rfl
    rw [e, map_zsmul] at h
    rw [smul_sub, ← h, sub_self]
  -- in the ring: `s^j = 1`
  have hs : s ^ j = 1 := by
    have hz : (((N₀ : ℤ) ^ j : ℤ) : pairRing h2k hd) * (s ^ j - 1) = 0 := by
      apply Subtype.ext
      refine AddMonoidHom.ext fun Q => ?_
      show ((N₀ : ℤ) ^ j) • ((σE ^ j) Q - Q) = 0
      exact hfix Q
    have hN := congrArg (degMap h2k hd) hz
    rw [norm_intCast_mul (degMap_par h2k hd), degMap_zero] at hN
    have hN₀' : ((N₀ : ℤ) ^ j) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (pow_ne_zero j (Int.natCast_ne_zero.mpr hN₀.ne'))
    have h0 := (mul_eq_zero.mp hN).resolve_left hN₀'
    exact sub_eq_zero.mp ((degMap_eq_zero h2k hd _).mp h0)
  have hpt : ∀ Q, (σE ^ j) Q = Q := by
    intro Q
    have h := congrArg (fun e : pairRing h2k hd =>
      (e : AddMonoid.End (short (residue A a) (residue A b)).Point) Q) hs
    exact h
  -- the coordinates of a point under `σ^i`
  have hcoord : ∀ (i : ℕ) (x y : ResidueField A)
      (h : (short (residue A a) (residue A b)).Nonsingular x y),
      ∃ h', (σE ^ i) (WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some (x * (v ^ i) ^ 2) (y * (v ^ i) ^ 3) h' := by
    intro i
    induction i with
    | zero =>
      intro x y h
      have hx : x = x * (v ^ 0) ^ 2 := by rw [pow_zero, one_pow, mul_one]
      have hy : y = y * (v ^ 0) ^ 3 := by rw [pow_zero, one_pow, mul_one]
      have h' : (short (residue A a) (residue A b)).Nonsingular (x * (v ^ 0) ^ 2)
          (y * (v ^ 0) ^ 3) := by
        rw [← hx, ← hy]
        exact h
      exact ⟨h', WeierstrassIsogeny.point_some_congr h h' hx hy⟩
    | succ i ih =>
      intro x y h
      obtain ⟨h1, e1⟩ := scaleMap_some (hg.two_ne_zero (residue A))
        (hg.disc_ne_zero (residue A)) v hv hav hbv h
      have e1' : σ (WeierstrassCurve.Affine.Point.some x y h) =
          WeierstrassCurve.Affine.Point.some (x * v ^ 2) (y * v ^ 3) h1 := e1
      obtain ⟨h2', e2⟩ := ih (x * v ^ 2) (y * v ^ 3) h1
      have hx : x * v ^ 2 * (v ^ i) ^ 2 = x * (v ^ (i + 1)) ^ 2 := by ring
      have hy : y * v ^ 3 * (v ^ i) ^ 3 = y * (v ^ (i + 1)) ^ 3 := by ring
      have h' : (short (residue A a) (residue A b)).Nonsingular (x * (v ^ (i + 1)) ^ 2)
          (y * (v ^ (i + 1)) ^ 3) := by
        rw [← hx, ← hy]
        exact h2'
      refine ⟨h', ?_⟩
      have h3 : (σE ^ (i + 1)) (WeierstrassCurve.Affine.Point.some x y h) =
          (σE ^ i) (σ (WeierstrassCurve.Affine.Point.some x y h)) := by
        rw [pow_succ σE i]
        rfl
      rw [h3, e1', e2]
      exact WeierstrassIsogeny.point_some_congr h2' h' hx hy
  -- a point with both coordinates not zero
  obtain ⟨Q, ⟨x, y, h, rfl, hy0, hx0⟩, -⟩ := exists_generic h2k hd {0} ∅
  have hx0' : x ≠ 0 := fun h0 => hx0 (by rw [h0]; exact Finset.mem_singleton_self 0)
  obtain ⟨h', e⟩ := hcoord j x y h
  have hfixQ := hpt (WeierstrassCurve.Affine.Point.some x y h)
  rw [e] at hfixQ
  have hinj := WeierstrassCurve.Affine.Point.some.inj hfixQ
  have h2e : (v ^ j) ^ 2 = 1 := by
    have h3 : x * (v ^ j) ^ 2 = x * 1 := by rw [mul_one]; exact hinj.1
    exact mul_left_cancel₀ hx0' h3
  have h3e : (v ^ j) ^ 3 = 1 := by
    have h3 : y * (v ^ j) ^ 3 = y * 1 := by rw [mul_one]; exact hinj.2
    exact mul_left_cancel₀ hy0 h3
  have h5 : (v ^ j) ^ 3 = (v ^ j) ^ 2 * v ^ j := by ring
  rw [h3e, h2e, one_mul] at h5
  exact h5.symm

end Lift

end

end Aperanton.ScalingLift

#print axioms Aperanton.ScalingLift.exists_coprime_multiple
#print axioms Aperanton.ScalingLift.exists_coprime_lift
#print axioms Aperanton.ScalingLift.scaleMap_comp
#print axioms Aperanton.ScalingLift.scaling_lift
#print axioms Aperanton.ScalingLift.scaling_pow_eq_one
