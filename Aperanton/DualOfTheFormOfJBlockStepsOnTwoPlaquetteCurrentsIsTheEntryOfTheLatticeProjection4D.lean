/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrentsAtASeparationAtEveryDepth4D
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D

/-!
# The two-point law of the dual of the form of J block steps: the entry of the lattice projection

Namespace `Aperanton.DualOfTheFormOfJBlockStepsIsTheEntryOfTheLatticeProjection4D`.

## What it binds

`exists_level_pairing_bound` of root 2614 (the pairing of the potentials of two plaquette
currents is `16^J` times the entry of `ℤ⁴` at `2^J D`, within an explicit error free of `J`);
the limit of the entries at large distance, `tendsto_entry`, with its limit `pim` and the
numerators `pnum`, `tt` (root 2350); `normSq`, `sq_infNorm_le_normSq` (root 2339); the entry
`entry` (root 1788) and the faces `planeTile` (root 1753).

## What it proves

1. `normSq_two_pow_mul`, `tt_two_pow_mul`, `pnum_two_pow_mul`, `pim_two_pow_mul`: the limit
   `pim a b` of `|x|⁴` times an entry is unchanged when the displacement is multiplied by `2^J`.
2. `exists_entry_scale_bound`: THE ENTRIES AT `2^J D` AGAINST THE ENTRIES AT `D`. For every
   `η > 0` there is `B` such that for every displacement `D` with `B < infNormZ4 D`, every `J`
   and all planes `a`, `b`:

       |16^J · entry (2^J D) (planeTile a) (planeTile b) - entry D (planeTile a) (planeTile b)|
         · (infNormZ4 D)⁴ ≤ η.

3. `errA`, `errB`: the two errors of the level bound times the fourth power of the distance
   are at most `ε / 3`, the first for a collar `K₁` times the distance with
   `K₁⁴ ≥ 4777152909696 / ε`, the second for a distance at least `64` and at least
   `38217223277568 · C / ε`.
4. `exists_two_point_window`: THE TWO-POINT LAW OF THE DUAL OF THE FORM OF `J` BLOCK STEPS, AT
   EVERY DEPTH. For every `ε > 0` there are `Rsep` and `K` such that for every depth `J`, every
   torus `Nc` of four equal sides `M₀`, every sequence `aSeq`, two plaquettes `P`, `P'` with
   `P.1 = P'.1 + D`, the chains of the currents of the two plaquettes (pulls for `i < J`, the
   recursion `u i = stapAvg (u (i + 1)) + (aSeq i)⁻¹ • h i`, and the two finest potentials), with
   `Rsep ≤ infNormZ4 D` and `K · infNormZ4 D ≤ M₀`:

       |linkPair (h' 0) (u 0) - entry D (planeTile P'.2) (planeTile P.2)| · (infNormZ4 D)⁴ ≤ ε.

   `Rsep` and `K` hold `ε` alone: no `J`, no `aSeq`, no side.

## From which hypotheses

Statement 4: the currents of the level `0` are the currents of two plaquettes at the
displacement `D`; the chains; `Rsep ≤ infNormZ4 D`; `K · infNormZ4 D ≤ M₀`.

## The constants at the values the hypotheses force

`K = 16 K₁ + 3` with `K₁ = ⌈(4777152909696 / ε)^(1/4)⌉ + 1`: about `2.4 · 10⁴ ε^(-1/4)`, so the
law is read at the separations up to the side over `2.4 · 10⁴ ε^(-1/4)`.
`Rsep = max (98, B + 1, ⌈38217223277568 · C / ε⌉ + 64)`, with `C` the constant of the steps of
the entries (root 2594) and `B` the radius beyond which `|x|⁴ entry x` is within `ε / 6` of its
limit (root 2350). The entry itself is of the size `1 / (4 π² |D|⁴)` times a number of absolute
value at most `4` (`abs_pim_le`, root 2350): the law holds it to the share `4 π² ε` of that
size.

## The controls

At `J = 0` the statement is the pairing of the potentials of two plaquette currents under the
curl form of one lattice against the entry of `ℤ⁴`, the law of the free lattice field on a
torus. Two plaquettes at a displacement above the side over `K` are excluded by the window:
there the torus holds the entry of an image.

## The field it works towards

The member `cov_leading` of the class of a level
(`hand_20261210b/proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md` section 4): the covariance
of the Gaussian part of the weight of a level against the entry of the lattice projection at a
separation, which the two-point clause and the four-point conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every level, for the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). `linkPair (h' 0) (u 0)` is the value
at the two currents of the dual of the form of `J` block steps over the curl form of the finest
lattice (root 2499, `isPotential_descendBlockSchurForm4D`): the covariance of the curls at the
two plaquettes times the sharpness. Statement 4 is that member for real fields, in the form of
potentials: `projEntry` is the entry of root 1788 at the displacement, `projScale` the fourth
power of the inverse sup distance, the window `Rsep ≤ distance` and `K · distance ≤ side`.

## The row

On file before this module: the pairing at every depth with the entry at `2^J D` (root 2614);
the limit of `|x|⁴ entry x` along the cofinite filter of `ℤ⁴` (root 2350); the steps of the
entries (root 2594). This module joins them: the limit is unchanged by a doubling of the
displacement, so the factor `16^J` and the displacement `2^J D` leave together.

## The proofs

Statement 2: beyond a radius both `|D|⁴ entry D` and `|2^J D|⁴ entry (2^J D)` are within
`η / 2` of `pim a b D`, and `|2^J D|⁴ = 16^J |D|⁴`. Statement 4: the level bound with the
collar `K₁ · infNormZ4 D`, statement 2 with `η = ε / 3`, and statement 3.
-/

namespace Aperanton.DualOfTheFormOfJBlockStepsIsTheEntryOfTheLatticeProjection4D

open Filter
open scoped Real Topology
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls (Plane)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (planeTile)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq sq_infNorm_le_normSq)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
  (tt pnum pim tendsto_entry)
open Aperanton.DualOfTheFormOfJBlockStepsOnTwoPlaquetteCurrents4D
  (infNormZ4_two_pow_mul exists_level_pairing_bound)

set_option autoImplicit false
noncomputable section

/-! ## The limit of an entry is unchanged by a doubling of the displacement -/

theorem two_pow_sq (J : ℕ) : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem normSq_two_pow_mul (J : ℕ) (x : SiteZ4) :
    normSq (fun μ ↦ (2 : ℤ) ^ J * x μ) = (4 : ℝ) ^ J * normSq x := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← two_pow_sq]
  push_cast
  ring

theorem tt_two_pow_mul (J : ℕ) (i j : Fin 4) (x : SiteZ4) :
    tt i j (fun μ ↦ (2 : ℤ) ^ J * x μ) = (4 : ℝ) ^ J * tt i j x := by
  unfold tt
  rw [normSq_two_pow_mul, ← two_pow_sq]
  push_cast
  ring

theorem pnum_two_pow_mul (J : ℕ) (a b : Plane) (x : SiteZ4) :
    pnum a b (fun μ ↦ (2 : ℤ) ^ J * x μ) = (4 : ℝ) ^ J * pnum a b x := by
  unfold pnum
  rw [tt_two_pow_mul, tt_two_pow_mul, tt_two_pow_mul, tt_two_pow_mul]
  ring

/-- The limit of `|x|⁴` times an entry is unchanged when the displacement is multiplied by
`2^J`. -/
theorem pim_two_pow_mul (J : ℕ) (a b : Plane) (x : SiteZ4) :
    pim a b (fun μ ↦ (2 : ℤ) ^ J * x μ) = pim a b x := by
  unfold pim
  rw [pnum_two_pow_mul, normSq_two_pow_mul]
  have h4 : (4 : ℝ) ^ J ≠ 0 := by positivity
  have e : 4 * π ^ 2 * ((4 : ℝ) ^ J * normSq x) = (4 : ℝ) ^ J * (4 * π ^ 2 * normSq x) := by
    ring
  rw [e, mul_div_mul_left _ _ h4]

/-! ## The entries at `2^J D` against the entries at `D` -/

/-- **THE ENTRIES AT `2^J D` AGAINST THE ENTRIES AT `D`:** beyond a radius, `16^J` times the
entry at `2^J D` is the entry at `D` within `η` times the fourth power of the inverse
distance. -/
theorem exists_entry_scale_bound {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∀ D : SiteZ4, B < infNormZ4 D → ∀ (J : ℕ) (a b : Plane),
      |(16 : ℝ) ^ J * entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile a) (planeTile b) -
        entry D (planeTile a) (planeTile b)| * (infNormZ4 D : ℝ) ^ 4 ≤ η := by
  have hev : ∀ᶠ x : SiteZ4 in cofinite, ∀ a b : Plane,
      |normSq x ^ 2 * entry x (planeTile a) (planeTile b) - pim a b x| < η / 2 := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    have h := (Metric.tendsto_nhds.mp (tendsto_entry (planeTile a) (planeTile b))) (η / 2)
      (by linarith)
    refine h.mono fun x hx ↦ ?_
    rw [Real.dist_eq, sub_zero] at hx
    exact hx
  have hfin := Filter.eventually_cofinite.mp hev
  refine ⟨hfin.toFinset.sup infNormZ4, fun D hD J a b ↦ ?_⟩
  have hout : ∀ x : SiteZ4, hfin.toFinset.sup infNormZ4 < infNormZ4 x → ∀ a b : Plane,
      |normSq x ^ 2 * entry x (planeTile a) (planeTile b) - pim a b x| < η / 2 := by
    intro x hx
    by_contra hcon
    have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hcon
    exact absurd (Finset.le_sup (f := infNormZ4) hmem) (not_le.mpr hx)
  have hD2 : hfin.toFinset.sup infNormZ4 < infNormZ4 (fun μ ↦ (2 : ℤ) ^ J * D μ) := by
    rw [infNormZ4_two_pow_mul]
    have h1 := Nat.one_le_two_pow (n := J)
    calc hfin.toFinset.sup infNormZ4 < infNormZ4 D := hD
      _ = 1 * infNormZ4 D := (one_mul _).symm
      _ ≤ 2 ^ J * infNormZ4 D := Nat.mul_le_mul_right _ h1
  have h1 := hout D hD a b
  have h2 := hout _ hD2 a b
  rw [pim_two_pow_mul, normSq_two_pow_mul] at h2
  have e16 : ((4 : ℝ) ^ J * normSq D) ^ 2 = (16 : ℝ) ^ J * normSq D ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]
    norm_num
  rw [e16] at h2
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = entry D (planeTile a) (planeTile b) := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2 : ℝ,
      e2 = entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile a) (planeTile b) := ⟨_, rfl⟩
  rw [← he1] at h1 ⊢
  rw [← he2] at h2 ⊢
  have h3 : normSq D ^ 2 * |(16 : ℝ) ^ J * e2 - e1| < η := by
    have e : normSq D ^ 2 * ((16 : ℝ) ^ J * e2 - e1) =
        ((16 : ℝ) ^ J * normSq D ^ 2 * e2 - pim a b D) - (normSq D ^ 2 * e1 - pim a b D) := by
      ring
    have h5 := abs_sub ((16 : ℝ) ^ J * normSq D ^ 2 * e2 - pim a b D)
      (normSq D ^ 2 * e1 - pim a b D)
    have h6 : |normSq D ^ 2 * ((16 : ℝ) ^ J * e2 - e1)| < η := by
      rw [e]
      linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg (normSq D))] at h6
    exact h6
  have h4 : (infNormZ4 D : ℝ) ^ 4 ≤ normSq D ^ 2 := by
    have h7 := sq_infNorm_le_normSq D
    calc (infNormZ4 D : ℝ) ^ 4 = ((infNormZ4 D : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ normSq D ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
  calc |(16 : ℝ) ^ J * e2 - e1| * (infNormZ4 D : ℝ) ^ 4
      ≤ |(16 : ℝ) ^ J * e2 - e1| * normSq D ^ 2 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = normSq D ^ 2 * |(16 : ℝ) ^ J * e2 - e1| := mul_comm _ _
    _ ≤ η := h3.le

/-! ## The two errors of the level bound times the fourth power of the distance -/

theorem errA {ε K N : ℝ} (hε : 0 < ε) (hK : 0 < K) (hN : 0 < N)
    (hK4 : 4777152909696 / ε ≤ K ^ 4) : 128 / (K * N) ^ 4 * 12440502369 * N ^ 4 ≤ ε / 3 := by
  have hKne : K ≠ 0 := hK.ne'
  have hNne : N ≠ 0 := hN.ne'
  have e : 128 / (K * N) ^ 4 * 12440502369 * N ^ 4 = 1592384303232 / K ^ 4 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero 4 (mul_ne_zero hKne hNne)) (pow_ne_zero 4 hKne)]
    ring
  rw [e, div_le_iff₀ (pow_pos hK 4)]
  rw [div_le_iff₀ hε] at hK4
  linarith

theorem errB {ε C N : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hN : 64 ≤ N)
    (hN2 : 38217223277568 * C / ε ≤ N) :
    C * 32 / (N - 32) ^ 5 * 12440502369 * N ^ 4 ≤ ε / 3 := by
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have h1 : N / 2 ≤ N - 32 := by linarith
  have h2 : 0 < (N / 2) ^ 5 := by positivity
  have hp : (N / 2) ^ 5 ≤ (N - 32) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
  have h3 : C * 32 / (N - 32) ^ 5 ≤ C * 32 / (N / 2) ^ 5 :=
    div_le_div_of_nonneg_left (by positivity) h2 hp
  have e : C * 32 / (N / 2) ^ 5 * 12440502369 * N ^ 4 = 12739074425856 * C / N := by
    have e5 : (N / 2) ^ 5 = N ^ 5 / 32 := by
      rw [div_pow]
      norm_num
    rw [e5, div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero 5 hNne) hNne]
    ring
  have hA : (0 : ℝ) ≤ 12440502369 * N ^ 4 := by positivity
  have h4 : C * 32 / (N - 32) ^ 5 * 12440502369 * N ^ 4 ≤
      C * 32 / (N / 2) ^ 5 * 12440502369 * N ^ 4 := by
    calc C * 32 / (N - 32) ^ 5 * 12440502369 * N ^ 4
        = C * 32 / (N - 32) ^ 5 * (12440502369 * N ^ 4) := by ring
      _ ≤ C * 32 / (N / 2) ^ 5 * (12440502369 * N ^ 4) := mul_le_mul_of_nonneg_right h3 hA
      _ = C * 32 / (N / 2) ^ 5 * 12440502369 * N ^ 4 := by ring
  refine h4.trans ?_
  rw [e, div_le_iff₀ hN0]
  rw [div_le_iff₀ hε] at hN2
  linarith

/-! ## The two-point law at every depth -/

/-- **THE TWO-POINT LAW OF THE DUAL OF THE FORM OF `J` BLOCK STEPS, AT EVERY DEPTH.** -/
theorem exists_two_point_window {ε : ℝ} (hε : 0 < ε) :
    ∃ Rsep K : ℕ, ∀ (M₀ J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)], (∀ μ, Nc μ = M₀) →
      ∀ (aSeq : ℕ → ℝ) (h h' u u' : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ)
        (P P' : Plaquette4D Nc) (D : SiteZ4),
        (∀ μ, P.1 μ = P'.1 μ + ((D μ : ℤ) : ZMod (Nc μ))) →
        (∀ Y : Link4D Nc → ℝ, linkPair (h 0) Y = linPlaqCurl Y P) →
        (∀ Y : Link4D Nc → ℝ, linkPair (h' 0) Y = linPlaqCurl Y P') →
        (∀ i, i < J → IsPull (h i) (h (i + 1))) →
        (∀ i, i < J → IsPull (h' i) (h' (i + 1))) →
        (∀ i, i < J → u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i) →
        (∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y) →
        (∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h' J) Y = curlPair (u' J) Y) →
        Rsep ≤ infNormZ4 D → K * infNormZ4 D ≤ M₀ →
        |linkPair (h' 0) (u 0) - entry D (planeTile P'.2) (planeTile P.2)| *
            (infNormZ4 D : ℝ) ^ 4 ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_level_pairing_bound
  obtain ⟨B, hB⟩ := exists_entry_scale_bound (η := ε / 3) (by linarith)
  -- the collar in units of the separation
  obtain ⟨K₁, hK1, hK4⟩ : ∃ K₁ : ℕ, 1 ≤ K₁ ∧ 4777152909696 / ε ≤ (K₁ : ℝ) ^ 4 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈Real.sqrt (Real.sqrt (4777152909696 / ε))⌉₊ + 1 :=
      ⟨_, rfl⟩
    refine ⟨m, by omega, ?_⟩
    have hy : (0 : ℝ) ≤ 4777152909696 / ε := by positivity
    have h1 : Real.sqrt (Real.sqrt (4777152909696 / ε)) ≤ (m : ℝ) := by
      rw [hm]
      push_cast
      linarith [Nat.le_ceil (Real.sqrt (Real.sqrt (4777152909696 / ε)))]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h2
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt hy] at h3
    calc 4777152909696 / ε ≤ ((m : ℝ) ^ 2) ^ 2 := h3
      _ = (m : ℝ) ^ 4 := by ring
  refine ⟨max (max 98 (B + 1)) (⌈38217223277568 * C / ε⌉₊ + 64), 16 * K₁ + 3, ?_⟩
  intro M₀ J Nc inst hNc aSeq h h' u u' P P' D hz hh0 hh0' hpull hpull' hu hb hb' hR hK
  have hR1 := le_trans (le_max_left _ _) hR
  have hn98 : 98 ≤ infNormZ4 D := le_trans (le_max_left _ _) hR1
  have hnB : B < infNormZ4 D := lt_of_lt_of_le (Nat.lt_succ_self B)
    (le_trans (le_max_right _ _) hR1)
  have hnC : ⌈38217223277568 * C / ε⌉₊ + 64 ≤ infNormZ4 D := le_trans (le_max_right _ _) hR
  have hwin : 2 * infNormZ4 D + 16 * (K₁ * infNormZ4 D) + 14 < M₀ := by
    have e : (16 * K₁ + 3) * infNormZ4 D = 16 * (K₁ * infNormZ4 D) + 3 * infNormZ4 D := by
      ring
    rw [e] at hK
    omega
  have hd1 : 1 ≤ K₁ * infNormZ4 D := Nat.mul_le_mul hK1 (show 1 ≤ infNormZ4 D by omega)
  have hA := hC M₀ J Nc hNc aSeq h h' u u' P P' D (K₁ * infNormZ4 D) hz hh0 hh0' hpull hpull'
    hu hb hb' hd1 hn98 hwin
  have hS := hB D hnB J P'.2 P.2
  rw [Nat.cast_mul] at hA
  -- the real variables
  have hNC : 38217223277568 * C / ε ≤ (infNormZ4 D : ℝ) := by
    have h1 : 38217223277568 * C / ε ≤ (⌈38217223277568 * C / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈38217223277568 * C / ε⌉₊ + 64 : ℕ) : ℝ) ≤ (infNormZ4 D : ℝ) := by
      exact_mod_cast hnC
    push_cast at h2
    linarith
  have hN98 : (98 : ℝ) ≤ (infNormZ4 D : ℝ) := by exact_mod_cast hn98
  have hK0 : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast hK1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (infNormZ4 D : ℝ) := ⟨_, rfl⟩
  rw [← hN] at hA hS hNC hN98 ⊢
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = linkPair (h' 0) (u 0) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = (16 : ℝ) ^ J *
      entry (fun μ ↦ (2 : ℤ) ^ J * D μ) (planeTile P'.2) (planeTile P.2) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = entry D (planeTile P'.2) (planeTile P.2) := ⟨_, rfl⟩
  rw [← hL, ← hE₂] at hA
  rw [← hE₂, ← hE₁] at hS
  rw [← hL, ← hE₁]
  have hN0 : 0 < N := by linarith
  have hN4 : (0 : ℝ) ≤ N ^ 4 := by positivity
  have htri := abs_sub_le L E₂ E₁
  have h1 : |L - E₁| * N ^ 4 ≤ |L - E₂| * N ^ 4 + |E₂ - E₁| * N ^ 4 := by
    have h5 := mul_le_mul_of_nonneg_right htri hN4
    rw [add_mul] at h5
    exact h5
  have h2 : |L - E₂| * N ^ 4 ≤
      (128 / ((K₁ : ℝ) * N) ^ 4 + C * 32 / (N - 32) ^ 5) * 12440502369 * N ^ 4 :=
    mul_le_mul_of_nonneg_right hA hN4
  have h3 : (128 / ((K₁ : ℝ) * N) ^ 4 + C * 32 / (N - 32) ^ 5) * 12440502369 * N ^ 4 =
      128 / ((K₁ : ℝ) * N) ^ 4 * 12440502369 * N ^ 4 +
        C * 32 / (N - 32) ^ 5 * 12440502369 * N ^ 4 := by ring
  have ea := errA hε hK0 hN0 hK4
  have eb := errB hε hC0 (by linarith) hNC
  linarith

end

end Aperanton.DualOfTheFormOfJBlockStepsIsTheEntryOfTheLatticeProjection4D
