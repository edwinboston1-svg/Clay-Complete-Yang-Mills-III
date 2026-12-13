/-
  Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
  Part (d1) of the rung tool, the clause on smooth modes: the Hessian form of the integrated
  slice on a plane wave is the cosine transform of its kernel, and that transform is the mass
  plus the stiffness tensor on the momentum up to the fourth moment of the kernel times the
  fourth power of the momentum, with any weight of the fine field that is unchanged by the
  doubled shifts, so at every rung of the ladder.
-/
import Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D

set_option linter.style.header false

/-!
# The symbol of the Hessian form on plane waves, and the fourth-moment remainder

Root 1060 reads the Hessian form of the integrated slice on a profile of one direction as
`(Σ_z k z) Σ_x u(x)² − ½ Σ_z k z Σ_x (u(x + z) − u(x))²`, `k` the kernel of that direction.
On a plane wave this is one number times the squared norm of the wave, the cosine transform
of the kernel, and the transform is read at its second order in the momentum.

* `SPW0` (`wavePhase`, `waveCos`, `waveSin`, `wavePhase_add`, `wavePhase_neg`, `waveCos_add`,
  `waveCos_neg`, `waveSin_neg`, `abs_wavePhase_le`). The plane waves of the torus in the
  centred coordinates: the phase is additive and odd up to whole turns, the cosine wave has
  its addition formula, and the phase is at most the largest momentum times the centred norm.
* `SPW1` (`sum_mul_eq_zero_of_even_odd`, `sum_sq_increment_cosSinPair`, `dirForm_cosSinPair`).
  A TRANSLATION-INVARIANT FORM ON A COSINE WAVE IS THE COSINE TRANSFORM OF ITS KERNEL:
  `dirForm q μ c = (Σ_z k(z) c(z)) Σ_x c(x)²`.
* `SPW2` (`abs_cos_sub_one_add_half_sq_le`, `abs_sum_mul_cos_sub_quadratic_le`, `stiffTensor`,
  `half_sum_mul_wavePhase_sq`, `abs_dirForm_waveCos_sub_mass_add_stiffness_le`). THE MASS, THE
  STIFFNESS TENSOR AND THE FOURTH MOMENT: the transform differs from
  `Σ_z k(z) + Σ_{ν,ρ} p_ν p_ρ T_{νρ}`, `T_{νρ} = −½ Σ_z k(z) z_ν z_ρ`, by at most
  `½ P⁴ Σ_z |k(z)| |z|⁴` when every component of the momentum is at most `P`.
* `SPW3` (`hessFormW_profileField_waveCos`, `abs_hessFormW_waveCos_sub_mass_add_stiffness_le`
  and their forms `_ladder`). THE HESSIAN FORM OF THE INTEGRATED SLICE ON PLANE WAVES, with
  any continuous weight of the fine field that is unchanged by the doubled shifts, and at
  every rung of the ladder with no hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.Peristrophe
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.KillingBasisForceIdentity4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D

open Aperanton.ProfileFormOfTheIntegratedSliceAtEveryRungOfTheLadder4D

noncomputable section

/-! ## Section 0 (`SPW0`). Plane waves on the torus, in centred coordinates -/

/-- **`SPW0` (`wavePhase`).** The phase of the plane wave of the integer momentum `n` at a
    site, read in the centred coordinates. -/
def wavePhase {N : Fin 4 → ℕ} (n : Fin 4 → ℤ) (z : Site4D N) : ℝ :=
  ∑ ν : Fin 4, 2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ)

/-- **`SPW0` (`waveCos`).** The cosine wave of the integer momentum `n`. -/
def waveCos {N : Fin 4 → ℕ} (n : Fin 4 → ℤ) (z : Site4D N) : ℝ := Real.cos (wavePhase n z)

/-- **`SPW0` (`waveSin`).** The sine wave of the integer momentum `n`. -/
def waveSin {N : Fin 4 → ℕ} (n : Fin 4 → ℤ) (z : Site4D N) : ℝ := Real.sin (wavePhase n z)

private lemma centredCoord_add_spw {n : ℕ} (a b : ZMod n) :
    ∃ q : ℤ, centredCoord (a + b) = centredCoord a + centredCoord b + (n : ℝ) * (q : ℝ) := by
  have hcast : (((a.valMinAbs + b.valMinAbs : ℤ)) : ZMod n) =
      (((a + b).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
  refine ⟨q, ?_⟩
  have h : ((a + b).valMinAbs : ℤ) = a.valMinAbs + b.valMinAbs + (n : ℤ) * q := by linarith
  unfold centredCoord
  exact_mod_cast h

private lemma centredCoord_neg_spw {n : ℕ} (a : ZMod n) :
    ∃ q : ℤ, centredCoord (-a) = -centredCoord a + (n : ℝ) * (q : ℝ) := by
  have hcast : (((-a.valMinAbs : ℤ)) : ZMod n) = (((-a).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_neg, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp hcast
  refine ⟨q, ?_⟩
  have h : ((-a).valMinAbs : ℤ) = -a.valMinAbs + (n : ℤ) * q := by linarith
  unfold centredCoord
  exact_mod_cast h

/-- **`SPW0` (`wavePhase_add`).** The phase is additive up to a whole number of turns. -/
theorem wavePhase_add {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x z : Site4D N) :
    ∃ K : ℤ, wavePhase n (x + z) =
      wavePhase n x + wavePhase n z + (K : ℝ) * (2 * Real.pi) := by
  choose q hq using fun ν : Fin 4 ↦ centredCoord_add_spw (x ν) (z ν)
  refine ⟨∑ ν : Fin 4, n ν * q ν, ?_⟩
  have hterm : ∀ ν : Fin 4,
      2 * Real.pi * (n ν : ℝ) * centredCoord ((x + z) ν) / (N ν : ℝ) =
        2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ) +
          2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ) +
          ((n ν * q ν : ℤ) : ℝ) * (2 * Real.pi) := by
    intro ν
    have hN : (N ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N ν))
    have hx : (x + z) ν = x ν + z ν := rfl
    have hcancel : (N ν : ℝ) * (q ν : ℝ) / (N ν : ℝ) = (q ν : ℝ) :=
      mul_div_cancel_left₀ _ hN
    rw [hx, hq ν, Int.cast_mul]
    calc 2 * Real.pi * (n ν : ℝ) *
            (centredCoord (x ν) + centredCoord (z ν) + (N ν : ℝ) * (q ν : ℝ)) / (N ν : ℝ)
        = 2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ) +
            2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ) +
            2 * Real.pi * (n ν : ℝ) * ((N ν : ℝ) * (q ν : ℝ) / (N ν : ℝ)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hsum : (∑ ν : Fin 4, 2 * Real.pi * (n ν : ℝ) * centredCoord ((x + z) ν) / (N ν : ℝ)) =
      ∑ ν : Fin 4, (2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ) +
        2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ) +
        ((n ν * q ν : ℤ) : ℝ) * (2 * Real.pi)) := Finset.sum_congr rfl fun ν _ ↦ hterm ν
  unfold wavePhase
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul]

/-- **`SPW0` (`wavePhase_neg`).** The phase is odd up to a whole number of turns. -/
theorem wavePhase_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x : Site4D N) :
    ∃ K : ℤ, wavePhase n (-x) = -wavePhase n x + (K : ℝ) * (2 * Real.pi) := by
  choose q hq using fun ν : Fin 4 ↦ centredCoord_neg_spw (x ν)
  refine ⟨∑ ν : Fin 4, n ν * q ν, ?_⟩
  have hterm : ∀ ν : Fin 4,
      2 * Real.pi * (n ν : ℝ) * centredCoord ((-x) ν) / (N ν : ℝ) =
        -(2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ)) +
          ((n ν * q ν : ℤ) : ℝ) * (2 * Real.pi) := by
    intro ν
    have hN : (N ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N ν))
    have hx : (-x) ν = -(x ν) := rfl
    have hcancel : (N ν : ℝ) * (q ν : ℝ) / (N ν : ℝ) = (q ν : ℝ) :=
      mul_div_cancel_left₀ _ hN
    rw [hx, hq ν, Int.cast_mul]
    calc 2 * Real.pi * (n ν : ℝ) * (-centredCoord (x ν) + (N ν : ℝ) * (q ν : ℝ)) / (N ν : ℝ)
        = -(2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ)) +
            2 * Real.pi * (n ν : ℝ) * ((N ν : ℝ) * (q ν : ℝ) / (N ν : ℝ)) := by ring
      _ = _ := by rw [hcancel]; ring
  have hsum : (∑ ν : Fin 4, 2 * Real.pi * (n ν : ℝ) * centredCoord ((-x) ν) / (N ν : ℝ)) =
      ∑ ν : Fin 4, (-(2 * Real.pi * (n ν : ℝ) * centredCoord (x ν) / (N ν : ℝ)) +
        ((n ν * q ν : ℤ) : ℝ) * (2 * Real.pi)) := Finset.sum_congr rfl fun ν _ ↦ hterm ν
  unfold wavePhase
  rw [hsum, Finset.sum_add_distrib, Finset.sum_neg_distrib, Int.cast_sum, Finset.sum_mul]

/-- **`SPW0` (`waveCos_add`).** The addition formula of the cosine wave. -/
theorem waveCos_add {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x z : Site4D N) :
    waveCos n (x + z) = waveCos n x * waveCos n z - waveSin n x * waveSin n z := by
  obtain ⟨K, hK⟩ := wavePhase_add n x z
  unfold waveCos waveSin
  rw [hK, Real.cos_add_int_mul_two_pi, Real.cos_add]

/-- **`SPW0` (`waveCos_neg`).** The cosine wave is even. -/
theorem waveCos_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x : Site4D N) :
    waveCos n (-x) = waveCos n x := by
  obtain ⟨K, hK⟩ := wavePhase_neg n x
  unfold waveCos
  rw [hK, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- **`SPW0` (`waveSin_neg`).** The sine wave is odd. -/
theorem waveSin_neg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℤ) (x : Site4D N) :
    waveSin n (-x) = -waveSin n x := by
  obtain ⟨K, hK⟩ := wavePhase_neg n x
  unfold waveSin
  rw [hK, Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- **`SPW0` (`abs_wavePhase_le`).** The phase is at most the largest momentum times the
    centred norm of the site. -/
theorem abs_wavePhase_le {N : Fin 4 → ℕ} (n : Fin 4 → ℤ) {P : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)| ≤ P) (z : Site4D N) :
    |wavePhase n z| ≤ P * centredNorm z := by
  unfold wavePhase centredNorm
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  have h : 2 * Real.pi * (n ν : ℝ) * centredCoord (z ν) / (N ν : ℝ) =
      (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * centredCoord (z ν) := by ring
  rw [h, abs_mul]
  exact mul_le_mul_of_nonneg_right (hP ν) (abs_nonneg _)

/-! ## Section 1 (`SPW1`). A translation-invariant form on a cosine wave -/

/-- **`SPW1` (`sum_mul_eq_zero_of_even_odd`).** The sum over the torus of an even function
    times an odd function is zero. -/
theorem sum_mul_eq_zero_of_even_odd {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {c s : Site4D N → ℝ} (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) :
    ∑ x : Site4D N, c x * s x = 0 := by
  have h : ∑ x : Site4D N, c (-x) * s (-x) = ∑ x : Site4D N, c x * s x :=
    Equiv.sum_comp (Equiv.neg (Site4D N)) (fun x ↦ c x * s x)
  have h2 : ∑ x : Site4D N, c (-x) * s (-x) = -∑ x : Site4D N, c x * s x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hc x, hs x]; ring
  linarith

/-- **`SPW1` (`sum_sq_increment_cosSinPair`).** The summed squared increments of a cosine of
    a cosine and sine pair: `Σ_x (c(x + z) − c(x))² = 2 (1 − c(z)) Σ_x c(x)²`. -/
theorem sum_sq_increment_cosSinPair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {c s : Site4D N → ℝ} (hadd : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) (z : Site4D N) :
    ∑ x : Site4D N, (c (x + z) - c x) ^ 2 = 2 * (1 - c z) * ∑ x : Site4D N, c x ^ 2 := by
  have hshift : ∑ x : Site4D N, c (x + z) ^ 2 = ∑ x : Site4D N, c x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight z) (fun x ↦ c x ^ 2)
  have hcs := sum_mul_eq_zero_of_even_odd hc hs
  have hcross : ∑ x : Site4D N, c (x + z) * c x = c z * ∑ x : Site4D N, c x ^ 2 := by
    have h1 : ∑ x : Site4D N, c (x + z) * c x =
        ∑ x : Site4D N, (c z * c x ^ 2 - s z * (c x * s x)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hadd x z]; ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcs, mul_zero,
      sub_zero]
  have hexp : ∑ x : Site4D N, (c (x + z) - c x) ^ 2 =
      ∑ x : Site4D N, c (x + z) ^ 2 + ∑ x : Site4D N, c x ^ 2 -
        2 * ∑ x : Site4D N, c (x + z) * c x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hexp, hshift, hcross]; ring

/-- **`SPW1` (`dirForm_cosSinPair`).** A TRANSLATION-INVARIANT FORM ON A COSINE WAVE IS THE
    COSINE TRANSFORM OF ITS KERNEL: `dirForm q μ c = (Σ_z k(z) c(z)) Σ_x c(x)²`, `k` the
    kernel of the direction `μ`. -/
theorem dirForm_cosSinPair {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) {c s : Site4D N → ℝ} (hadd : ∀ x z, c (x + z) = c x * c z - s x * s z)
    (hc : ∀ x, c (-x) = c x) (hs : ∀ x, s (-x) = -s x) :
    dirForm q μ c = (∑ z : Site4D N, dirKernel q μ z * c z) * ∑ x : Site4D N, c x ^ 2 := by
  have hinc : ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, (c (x + z) - c x) ^ 2 =
      ∑ z : Site4D N, dirKernel q μ z * (2 * (1 - c z) * ∑ x : Site4D N, c x ^ 2) :=
    Finset.sum_congr rfl fun z _ ↦ by rw [sum_sq_increment_cosSinPair hadd hc hs z]
  have h1 : (∑ z : Site4D N, dirKernel q μ z) * ∑ x : Site4D N, c x ^ 2 =
      ∑ z : Site4D N, dirKernel q μ z * ∑ x : Site4D N, c x ^ 2 := Finset.sum_mul _ _ _
  have h2 : (1 / 2 : ℝ) *
      ∑ z : Site4D N, dirKernel q μ z * (2 * (1 - c z) * ∑ x : Site4D N, c x ^ 2) =
      ∑ z : Site4D N,
        (1 / 2 : ℝ) * (dirKernel q μ z * (2 * (1 - c z) * ∑ x : Site4D N, c x ^ 2)) :=
    Finset.mul_sum _ _ _
  have h3 : (∑ z : Site4D N, dirKernel q μ z * c z) * ∑ x : Site4D N, c x ^ 2 =
      ∑ z : Site4D N, dirKernel q μ z * c z * ∑ x : Site4D N, c x ^ 2 :=
    Finset.sum_mul _ _ _
  rw [dirForm_eq_total_mul_sq_sub_half_increments q hT μ c, hinc, h1, h2, h3,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-! ## Section 2 (`SPW2`). The quadratic part and the fourth-moment remainder -/

/-- **`SPW2` (`abs_cos_sub_one_add_half_sq_le`).** At every real `t`:
    `|cos t − (1 − t²/2)| ≤ t⁴/2`. -/
theorem abs_cos_sub_one_add_half_sq_le (t : ℝ) :
    |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 2 := by
  have h4 : |t| ^ 4 = t ^ 4 := by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  have hnn : 0 ≤ t ^ 4 := by positivity
  by_cases ht : |t| ≤ 1
  · have h := Real.cos_bound ht
    rw [h4] at h
    linarith
  · have ht1 : 1 < |t| := not_le.mp ht
    have hlow := Real.one_sub_sq_div_two_le_cos (x := t)
    have hup := Real.cos_le_one t
    have hsq : 1 ≤ t ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    have h42 : t ^ 2 ≤ t ^ 4 := by nlinarith [sq_nonneg t]
    have h0 : 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by linarith
    rw [abs_of_nonneg h0]
    linarith

/-- **`SPW2` (`abs_sum_mul_cos_sub_quadratic_le`).** THE COSINE TRANSFORM AGAINST ITS
    QUADRATIC PART: `|Σ k cos φ − (Σ k − ½ Σ k φ²)| ≤ ½ Σ |k| φ⁴`. -/
theorem abs_sum_mul_cos_sub_quadratic_le {ι : Type*} [Fintype ι] (k φ : ι → ℝ) :
    |∑ z, k z * Real.cos (φ z) - (∑ z, k z - 1 / 2 * ∑ z, k z * φ z ^ 2)| ≤
      1 / 2 * ∑ z, |k z| * φ z ^ 4 := by
  have h : ∑ z, k z * Real.cos (φ z) - (∑ z, k z - 1 / 2 * ∑ z, k z * φ z ^ 2) =
      ∑ z, k z * (Real.cos (φ z) - (1 - φ z ^ 2 / 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [abs_mul]
  have hb := abs_cos_sub_one_add_half_sq_le (φ z)
  have hm := mul_le_mul_of_nonneg_left hb (abs_nonneg (k z))
  linarith

/-- **`SPW2` (`stiffTensor`).** The stiffness tensor of a kernel of one direction: minus half
    its second moments in the centred coordinates. -/
def stiffTensor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ) (ν ρ : Fin 4) : ℝ :=
  -(1 / 2) * ∑ z : Site4D N, k z * centredCoord (z ν) * centredCoord (z ρ)

/-- **`SPW2` (`half_sum_mul_wavePhase_sq`).** Half the kernel-weighted squared phase is minus
    the stiffness tensor on the momentum. -/
theorem half_sum_mul_wavePhase_sq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (n : Fin 4 → ℤ) :
    1 / 2 * ∑ z : Site4D N, k z * wavePhase n z ^ 2 =
      -∑ ν : Fin 4, ∑ ρ : Fin 4,
        (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
          stiffTensor k ν ρ := by
  have hφ : ∀ z : Site4D N, wavePhase n z ^ 2 =
      ∑ ν : Fin 4, ∑ ρ : Fin 4,
        (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
          (centredCoord (z ν) * centredCoord (z ρ)) := by
    intro z
    have hw : wavePhase n z =
        ∑ ν : Fin 4, (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * centredCoord (z ν) := by
      unfold wavePhase
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hw, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have h1 : ∑ z : Site4D N, k z * wavePhase n z ^ 2 =
      ∑ ν : Fin 4, ∑ ρ : Fin 4,
        (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
          ∑ z : Site4D N, k z * centredCoord (z ν) * centredCoord (z ρ) := by
    calc ∑ z : Site4D N, k z * wavePhase n z ^ 2
        = ∑ z : Site4D N, ∑ ν : Fin 4, ∑ ρ : Fin 4,
            (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
              (k z * centredCoord (z ν) * centredCoord (z ρ)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hφ z, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      _ = ∑ ν : Fin 4, ∑ z : Site4D N, ∑ ρ : Fin 4,
            (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
              (k z * centredCoord (z ν) * centredCoord (z ρ)) := Finset.sum_comm
      _ = ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ z : Site4D N,
            (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
              (k z * centredCoord (z ν) * centredCoord (z ρ)) :=
          Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.mul_sum]
  unfold stiffTensor
  rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

/-- **`SPW2` (`abs_dirForm_waveCos_sub_mass_add_stiffness_le`).** A TRANSLATION-INVARIANT
    FORM ON A PLANE WAVE IS ITS MASS PLUS ITS STIFFNESS TENSOR ON THE MOMENTUM, UP TO THE
    FOURTH MOMENT: for the cosine wave of the momentum `n` with every component at most `P`,
    the form over the squared norm of the wave differs from
    `Σ_z k(z) + Σ_{ν,ρ} p_ν p_ρ T_{νρ}` by at most `½ P⁴ Σ_z |k(z)| |z|⁴`. -/
theorem abs_dirForm_waveCos_sub_mass_add_stiffness_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hT : ∀ (z x y : Site4D N) (μ ν : Fin 4), q (x + z, μ) (y + z, ν) = q (x, μ) (y, ν))
    (μ : Fin 4) (n : Fin 4 → ℤ) {P : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)| ≤ P) :
    |dirForm q μ (waveCos n) -
        (∑ z : Site4D N, dirKernel q μ z +
          ∑ ν : Fin 4, ∑ ρ : Fin 4,
            (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
              stiffTensor (dirKernel q μ) ν ρ) *
          ∑ x : Site4D N, waveCos n x ^ 2| ≤
      1 / 2 * P ^ 4 * (∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 4) *
        ∑ x : Site4D N, waveCos n x ^ 2 := by
  have hS : 0 ≤ ∑ x : Site4D N, waveCos n x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hsym := dirForm_cosSinPair q hT μ (c := waveCos n) (s := waveSin n)
    (waveCos_add n) (waveCos_neg n) (waveSin_neg n)
  have htay : |∑ z : Site4D N, dirKernel q μ z * waveCos n z -
      (∑ z : Site4D N, dirKernel q μ z -
        1 / 2 * ∑ z : Site4D N, dirKernel q μ z * wavePhase n z ^ 2)| ≤
      1 / 2 * ∑ z : Site4D N, |dirKernel q μ z| * wavePhase n z ^ 4 :=
    abs_sum_mul_cos_sub_quadratic_le (dirKernel q μ) (wavePhase n)
  have hquad := half_sum_mul_wavePhase_sq (dirKernel q μ) n
  have hφ4 : ∀ z : Site4D N, wavePhase n z ^ 4 ≤ P ^ 4 * centredNorm z ^ 4 := by
    intro z
    have h := abs_wavePhase_le n hP z
    have h4 := pow_le_pow_left₀ (abs_nonneg (wavePhase n z)) h 4
    have he : |wavePhase n z| ^ 4 = wavePhase n z ^ 4 := by
      calc |wavePhase n z| ^ 4 = (|wavePhase n z| ^ 2) ^ 2 := by ring
        _ = (wavePhase n z ^ 2) ^ 2 := by rw [sq_abs]
        _ = wavePhase n z ^ 4 := by ring
    rw [he, mul_pow] at h4
    exact h4
  have hsum4 : ∑ z : Site4D N, |dirKernel q μ z| * wavePhase n z ^ 4 ≤
      P ^ 4 * ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hm := mul_le_mul_of_nonneg_left (hφ4 z) (abs_nonneg (dirKernel q μ z))
    linarith
  have hrew : dirForm q μ (waveCos n) -
      (∑ z : Site4D N, dirKernel q μ z +
        ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (2 * Real.pi * (n ν : ℝ) / (N ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (N ρ : ℝ)) *
            stiffTensor (dirKernel q μ) ν ρ) *
        ∑ x : Site4D N, waveCos n x ^ 2 =
      (∑ z : Site4D N, dirKernel q μ z * waveCos n z -
        (∑ z : Site4D N, dirKernel q μ z -
          1 / 2 * ∑ z : Site4D N, dirKernel q μ z * wavePhase n z ^ 2)) *
        ∑ x : Site4D N, waveCos n x ^ 2 := by
    rw [hsym, hquad]; ring
  rw [hrew, abs_mul, abs_of_nonneg hS]
  have h1 := htay.trans (mul_le_mul_of_nonneg_left hsum4 (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact (mul_le_mul_of_nonneg_right h1 hS).trans (le_of_eq (by ring))

/-! ## Section 3 (`SPW3`). The Hessian form of the integrated slice on plane waves -/

/-- **`SPW3` (`hessFormW_profileField_waveCos`).** THE HESSIAN FORM ON A COSINE WAVE IS THE
    COSINE TRANSFORM OF ITS KERNEL, with any continuous weight of the fine field that is
    unchanged by the doubled shifts. -/
theorem hessFormW_profileField_waveCos (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) (n : Fin 4 → ℤ) :
    hessFormW G a β Nf ω R (profileField μ (waveCos (N := Nc) n))
        (profileField μ (waveCos (N := Nc) n)) =
      (∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z * waveCos n z) *
        ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  rw [hessFormW_profileField G hs a β hω R μ (waveCos (N := Nc) n)]
  exact dirForm_cosSinPair (hessKernelW G a β Nf ω R)
    (fun z x y μ ν ↦ hessKernelW_translation G hNf a β hω_shift R z x y μ ν) μ
    (c := waveCos n) (s := waveSin n) (waveCos_add n) (waveCos_neg n) (waveSin_neg n)

/-- **`SPW3` (`abs_hessFormW_waveCos_sub_mass_add_stiffness_le`).** THE HESSIAN FORM ON A
    PLANE WAVE IS ITS MASS PLUS ITS STIFFNESS TENSOR ON THE MOMENTUM, UP TO THE FOURTH MOMENT
    OF ITS KERNEL, with any continuous weight of the fine field that is unchanged by the
    doubled shifts. -/
theorem abs_hessFormW_waveCos_sub_mass_add_stiffness_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω)
    (hω_shift : ∀ (v : Site4D Nc) (U : Link4D Nf → G),
      ω (shiftConfig (dblSite4D (Nf := Nf) v) U) = ω U)
    (R : OneParamRegular G s) (μ : Fin 4) (n : Fin 4 → ℤ) {P : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)| ≤ P) :
    |hessFormW G a β Nf ω R (profileField μ (waveCos (N := Nc) n))
        (profileField μ (waveCos (N := Nc) n)) -
        (∑ z : Site4D Nc, dirKernel (hessKernelW G a β Nf ω R) μ z +
          ∑ ν : Fin 4, ∑ ρ : Fin 4,
            (2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (Nc ρ : ℝ)) *
              stiffTensor (N := Nc) (dirKernel (hessKernelW G a β Nf ω R) μ) ν ρ) *
          ∑ x : Site4D Nc, waveCos n x ^ 2| ≤
      1 / 2 * P ^ 4 *
          (∑ z : Site4D Nc, |dirKernel (hessKernelW G a β Nf ω R) μ z| * centredNorm z ^ 4) *
        ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  rw [hessFormW_profileField G hs a β hω R μ (waveCos (N := Nc) n)]
  exact abs_dirForm_waveCos_sub_mass_add_stiffness_le (hessKernelW G a β Nf ω R)
    (fun z x y μ ν ↦ hessKernelW_translation G hNf a β hω_shift R z x y μ ν) μ n hP

/-- **`SPW3` (`hessFormW_profileField_waveCos_ladder`).** AT EVERY RUNG OF THE LADDER the
    Hessian form on a cosine wave is the cosine transform of its kernel. -/
theorem hessFormW_profileField_waveCos_ladder (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ)
    (R : OneParamRegular G s) (μ : Fin 4) (n : Fin 4 → ℤ) :
    hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R
        (profileField μ (waveCos (N := Nc) n)) (profileField μ (waveCos (N := Nc) n)) =
      (∑ z : Site4D Nc, dirKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z *
          waveCos n z) *
        ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  obtain ⟨hc, _, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact hessFormW_profileField_waveCos G hNf hs a β hc
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r
      (dblSite4D (Nf := Nf) v) U) R μ n

/-- **`SPW3` (`abs_hessFormW_waveCos_sub_mass_add_stiffness_le_ladder`).** AT EVERY RUNG OF
    THE LADDER the Hessian form on a plane wave is its mass plus its stiffness tensor on the
    momentum, up to the fourth moment of its kernel. -/
theorem abs_hessFormW_waveCos_sub_mass_add_stiffness_le_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ : Fin 4)
    (n : Fin 4 → ℤ) {P : ℝ}
    (hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)| ≤ P) :
    |hessFormW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R
          (profileField μ (waveCos (N := Nc) n)) (profileField μ (waveCos (N := Nc) n)) -
        (∑ z : Site4D Nc, dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z +
          ∑ ν : Fin 4, ∑ ρ : Fin 4,
            (2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)) * (2 * Real.pi * (n ρ : ℝ) / (Nc ρ : ℝ)) *
              stiffTensor (N := Nc) (dirKernel
                (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ) ν ρ) *
          ∑ x : Site4D Nc, waveCos n x ^ 2| ≤
      1 / 2 * P ^ 4 *
          (∑ z : Site4D Nc, |dirKernel
            (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ z| *
            centredNorm z ^ 4) *
        ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  obtain ⟨hc, _, _⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact abs_hessFormW_waveCos_sub_mass_add_stiffness_le G hNf hs a β hc
    (fun v U ↦ iterStapledBoltzmann4D_shiftConfig G s aSeq β₀ Nf r
      (dblSite4D (Nf := Nf) v) U) R μ n hP

end

end Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
