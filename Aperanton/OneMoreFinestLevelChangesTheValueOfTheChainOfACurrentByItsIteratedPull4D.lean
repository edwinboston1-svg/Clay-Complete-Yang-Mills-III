/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ValueOfTheChainOfACurrentIsTheCurlFormOfItsPotentialWithinItsSquaredNorm4D
import Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
/-!
# One more finest level changes the value of the chain of a current by its iterated pull

Namespace
`Aperanton.OneMoreFinestLevelChangesTheValueOfTheChainOfACurrentByItsIteratedPull4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED.
The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.

## What it binds

`linkPair`, `IsPotential`, `IsPull`, `PotChain`, `ClosedNull`, `exists_isPull`,
`exists_potChain`, `isPotential_of_potChain`, `closedNull_of_isPull`,
`exists_isPotential_iterBlockSchurForm4D`, `linkPair_self` of root 2499; `linkNormSq_pull_le`
of root 2524; `PullChain`, `pullChain_zero`, `pullChain_succ`, `pullChain_norm_le`, `longSq`
of root 2588 (the exact law of the pull of a real current through `J` levels);
`coarseCurlForm_potential_pull_two_sided`, `lowGeom`, `lowGeom_le`, `lowGeom_nonneg`,
`isPotential_value_unique` of root 2620; `StapContracts` of root 2477; `stapContracts_real` of
root 2482; `iterBlockSchurForm4D` of root 872; `linkNormSq` of root 2417; `scaleBox4D` of
root 491.

## What it proves

In a chain of the depth `J` with the sharpnesses `aSeq` (root 2499) the step at the coarsest
level has the sharpness `aSeq (J - 1)` and the step at the finest level has `aSeq 0`. So a
chain of the depth `J + k` with the sharpnesses `aSeq` and a chain of the depth `J` with the
sharpnesses `aSeq (i + k)` have the same sharpnesses at their `J` upper steps, and the first
goes on for `k` more steps at the fine end.

1. THE PULL OF A CURRENT IS UNIQUE. `linkPair_sub_left`; `eq_of_linkPair_eq` (two link fields
   with the same pairing against every link field are equal); `isPull_unique`.
2. THE SQUARED NORM OF THE PULL THROUGH `J` LEVELS. `PullNorm E J Nc h n` says that `n` is the
   squared norm of the pull of the current `h` through `J` levels (`pullNorm_zero`,
   `pullNorm_succ`, `exists_pullNorm`). `pullNorm_le`: under the contraction `b > 0` of the
   stapled average, for a current that annihilates the closed fields, `n ≤ b^J * linkNormSq h`.
   `exists_pullChain_of_pullNorm`, `pullNorm_real_le`: for a real current that annihilates the
   closed fields, `n ≤ 17 * (1/4)^J * linkNormSq h` (the exact law of root 2588).
3. ONE MORE FINEST LEVEL. `potChain_one_more_level`: for a current `h` that annihilates the
   closed fields, a chain of the depth `J + 1` of `h` with the sharpnesses `aSeq` and the value
   `d`, a chain of the depth `J` of `h` with the sharpnesses `aSeq (k + 1)` and the value `d₂`,
   and `n` the squared norm of the pull of `h` through `J` levels:

       -(103/20) n ≤ d - d₂ ≤ (6980 b + 1 / aSeq 0) n.

   `potChain_one_more_level_le`: with statement 2,
   `-(103/20) b^J |h|² ≤ d - d₂ ≤ (6980 b + 1 / aSeq 0) b^J |h|²`.
   `potChain_one_more_level_real`: for real fields,
   `-(1751/20) 4^(-J) |h|² ≤ d - d₂ ≤ 17 (29665/9 + 1 / aSeq 0) 4^(-J) |h|²`.
4. MORE FINEST LEVELS. `lowGeom_succ_last` (the sum `1 + ρ + … + ρ^(k-1)` gains its last term);
   `potChain_value_unique` (two chains of one depth, one sequence of sharpnesses and one
   current have one value); `potChain_more_levels_of_one` (a bound of one level at a rate `ρ`
   gives the bound of `k` levels with the factor `1 + ρ + … + ρ^(k-1)`);
   `potChain_more_levels_real`: for real fields, sharpnesses at least `amin > 0`, a current
   `h` that annihilates the closed fields, a chain of the depth `J + k` with the sharpnesses
   `aSeq` and the value `d`, and a chain of the depth `J` with the sharpnesses `aSeq (i + k)`
   and the value `d₂`:

       -(1751/15) 4^(-J) |h|² ≤ d - d₂ ≤ (68/3) (29665/9 + 1 / amin) 4^(-J) |h|².

   `isPotential_more_levels_real`: the same for the values `d`, `d₂` of any two potentials of
   `h` under the forms `iterBlockSchurForm4D ℝ aSeq (J + k) Nc` and
   `iterBlockSchurForm4D ℝ (fun i ↦ aSeq (i + k)) J Nc`.

## The argument of statement 3

Both chains pull `h` through their `J` upper steps with the same sharpnesses; the pull is
unique (statement 1), so the two chains hold the same currents at every level and the same
compliances at the upper steps, and their values differ by the last step of the first chain
alone: the compliance `|h_J|² / aSeq 0` of the pull `h_J` of `h` through `J` levels plus the
curl form of the potential of the pull of `h_J` less the curl form of the potential of `h_J`.
Root 2620 places that difference between `-(103/20) |h_J|²` and `6980` times the squared
norm of the pull of `h_J`, which is at most `6980 b |h_J|²`.

## From which hypotheses

Statement 1: no hypothesis. Statement 2: the contraction `StapContracts` with a constant
`b > 0` and a current that annihilates the closed fields; for real currents the hypothesis
is the current alone. Statement 3: a finite-dimensional real inner product space, the
contraction, positive sharpnesses, a current that annihilates the closed fields; for real
fields positive sharpnesses and the current. Statement 4: sharpnesses at least `amin > 0`.

## The row

On file before this module (a search by name over the statement index of 2026-12-22, 356371
statements, and of the files of the library, on 2026-12-25 at 14:38 EST): the values of the
chains at one depth (roots 2499, 2524, 2608, 2620), the chain of a profile of one coordinate
in closed form (root 2547), the exact law of the pull through `J` levels for real currents
(root 2588), the existence of a pull (root 2499). Here the pull is shown unique, and the
values of the chains of one current at two depths are compared.

## The constants at the values the hypotheses force

`1751/15 = 116.7` on the lower side and `(68/3) (29665/9 + 1 / amin) = 74712 + 22.67 / amin`
on the upper side. The curl form of the potential of `h` is at least `|h|² / 16` (the lattice
identity of root 2600 with `(a - b)² ≤ 2 a² + 2 b²`), and by root 2620 the values are that
curl form within a multiple of `|h|²`. At `amin = 1` the change of the value by the levels
below the depth `J` is at most `1.2 · 10⁶ · 4^(-J)` times that curl form: below one hundredth
of it from `J = 14` on; on a current of the wave number `k` it is at most
`74735 k² 4^(-J)` times it.

## The controls

At the desk, on a profile of one coordinate: root 2547 gives the value of the chain of the
depth `J` as `incSq - dualGain J * inc2Sq + compBound (1/4) aSeq J * inc2Sq` with
`|h|² = inc2Sq`; `dualGain (J + 1) - dualGain J = (1/8) 4^(-J)` and, by the recursion
`compBound b aSeq (J + 1) = b * compBound b aSeq J + 1 / aSeq J` of root 2524, the difference
of the two bounds of the compliances is `4^(-J) / aSeq 0`. So on a profile
`d - d₂ = (1 / aSeq 0 - 1/8) 4^(-J) |h|²` exactly: the rate `4^(-J)` of statements 3 and 4 is
attained, and the constants `1751/20` and `17 (29665/9 + 1 / aSeq 0)` of statement 3 stand
where the profile has `1/8` and `1 / aSeq 0`. The depth `J = 0` of statement 3 is the
one-level statement of root 2620 with the compliance `|h|² / aSeq 0` added. At `k = 0` the two
chains of statement 4 have one depth and one sequence, `d = d₂`, and the factor
`1 + ρ + … + ρ^(k-1)` is zero.

## The field it works towards

THE CLASSICAL CLAUSE OF THE CLASS OF A LEVEL (`wall2_1221/PLAN.md` section 24.65, consequence
(i): the convergence of the classical data at the rate `1/4`). The value of a chain is the
dual of the form of the level at the current; statement 4 says that the dual of the form of a
level changes by at most a constant times `4^(-J)` times the squared norm of the current when
levels are added below the depth `J`, with a constant that holds neither the depth nor the
number of the added levels: within that error the dual of the form of a level is the same
for every finer start of the tower. It is the leading covariance of the Gaussian part of the
weight of every level, which the two-point clause and the four-point conjunct of
`CoverAnnulusOrdersLayer2AHyp` (root 2371) read at every level, for the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).
-/

set_option autoImplicit false

namespace Aperanton.OneMoreFinestLevelChangesTheValueOfTheChainOfACurrentByItsIteratedPull4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
open Aperanton.StapledAverageOfTheBlockStepIsTheStapledReadingAndContractsOnEuclideanFields4D
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormWithTheCoefficientOneAtEveryDepth4D
open Aperanton.FormOfJBlockStepsFromBelowByTheCurlFormLessTheMaxwellCurrentAtEveryDepth4D
open Aperanton.ExactLawOfTheIteratedPullOfACurrentThatAnnihilatesTheClosedFields4D
open Aperanton.ValueOfTheChainOfACurrentIsTheCurlFormOfItsPotentialWithinItsSquaredNorm4D

noncomputable section

open scoped BigOperators
open scoped InnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
  (blockSchurStepForm4D iterBlockSchurForm4D)

/-! ## Section 1. The pull of a current is unique -/

theorem linkPair_sub_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (h₁ h₂ A : Link4D N → E) :
    linkPair (h₁ - h₂) A = linkPair h₁ A - linkPair h₂ A := by
  unfold linkPair
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Pi.sub_apply, inner_sub_left]

/-- Two link fields with the same pairing against every link field are equal. -/
theorem eq_of_linkPair_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {h₁ h₂ : Link4D N → E}
    (hp : ∀ A : Link4D N → E, linkPair h₁ A = linkPair h₂ A) : h₁ = h₂ := by
  have h0 : linkNormSq (h₁ - h₂) = 0 := by
    rw [← linkPair_self, linkPair_sub_left, hp (h₁ - h₂), sub_self]
  funext ℓ
  have hℓ : ‖(h₁ - h₂) ℓ‖ ^ 2 = 0 := by
    unfold linkNormSq at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0 ℓ
      (Finset.mem_univ ℓ)
  have hz : (h₁ - h₂) ℓ = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hℓ)
  rw [Pi.sub_apply] at hz
  exact sub_eq_zero.mp hz

/-- **THE PULL OF A CURRENT THROUGH THE STAPLED AVERAGE IS UNIQUE.** -/
theorem isPull_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {h : Link4D Nc → E}
    {h₁ h₂ : Link4D Nf → E} (hp₁ : IsPull h h₁) (hp₂ : IsPull h h₂) : h₁ = h₂ :=
  eq_of_linkPair_eq fun A ↦ (hp₁ A).trans (hp₂ A).symm

/-! ## Section 2. The squared norm of the pull through J levels -/

/-- THE SQUARED NORM OF THE PULL OF A CURRENT THROUGH `J` LEVELS: at the depth `0` the squared
    norm of the current; at the depth `J + 1` the number of the depth `J` of a pull of the
    current. -/
def PullNorm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (J : ℕ) → ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)], (Link4D Nc → E) → ℝ → Prop
  | 0, _, _, h, n => n = linkNormSq h
  | J + 1, Nc, _, h, n =>
      ∃ h' : Link4D (scaleBox4D 1 Nc) → E, IsPull h h' ∧ PullNorm E J (scaleBox4D 1 Nc) h' n

theorem pullNorm_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → E) (n : ℝ) :
    PullNorm E 0 Nc h n ↔ n = linkNormSq h := by
  simp only [PullNorm]

theorem pullNorm_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → E) (n : ℝ) :
    PullNorm E (J + 1) Nc h n ↔
      ∃ h' : Link4D (scaleBox4D 1 Nc) → E,
        IsPull h h' ∧ PullNorm E J (scaleBox4D 1 Nc) h' n := by
  simp only [PullNorm]

/-- Every current has such a number at every depth. -/
theorem exists_pullNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : Link4D Nc → E), ∃ n : ℝ, PullNorm E J Nc h n
  | 0, Nc, _, h => ⟨linkNormSq h, (pullNorm_zero Nc h _).mpr rfl⟩
  | J + 1, Nc, _, h => by
      obtain ⟨h', hpull⟩ := exists_isPull (Nf := scaleBox4D 1 Nc) h
      obtain ⟨n, hn⟩ := exists_pullNorm J (scaleBox4D 1 Nc) h'
      exact ⟨n, (pullNorm_succ J Nc h n).mpr ⟨h', hpull, hn⟩⟩

/-- **UNDER THE CONTRACTION `b` OF THE STAPLED AVERAGE THE SQUARED NORM OF THE PULL THROUGH `J`
    LEVELS OF A CURRENT THAT ANNIHILATES THE CLOSED FIELDS IS AT MOST `b^J` TIMES ITS SQUARED
    NORM.** -/
theorem pullNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ℝ}
    (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h : Link4D Nc → E) (n : ℝ),
      ClosedNull h → PullNorm E J Nc h n → n ≤ b ^ J * linkNormSq h
  | 0, Nc, _, h, n, _, hn => by
      rw [(pullNorm_zero Nc h n).mp hn, pow_zero, one_mul]
  | J + 1, Nc, _, h, n, hcl, hn => by
      obtain ⟨h', hpull, hn'⟩ := (pullNorm_succ J Nc h n).mp hn
      have hcl' : ClosedNull h' :=
        closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hcl hpull
      have ih := pullNorm_le hb hcon J (scaleBox4D 1 Nc) h' n hcl' hn'
      have hnorm : linkNormSq h' ≤ b * linkNormSq h :=
        linkNormSq_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb (hcon Nc)
          hcl hpull
      have h1 := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hb.le J)
      have e : b ^ (J + 1) * linkNormSq h = b ^ J * (b * linkNormSq h) := by
        rw [pow_succ]
        ring
      rw [e]
      linarith

/-- For a real current the number of the depth `J` is the squared norm of a chain of pulls of
    root 2588. -/
theorem exists_pullChain_of_pullNorm : ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (h : Link4D Nc → ℝ) (n : ℝ), PullNorm ℝ J Nc h n → ∃ l : ℝ, PullChain J Nc h n l
  | 0, Nc, _, h, n, hn =>
      ⟨longSq h, (pullChain_zero Nc h n _).mpr ⟨(pullNorm_zero Nc h n).mp hn, rfl⟩⟩
  | J + 1, Nc, _, h, n, hn => by
      obtain ⟨h', hpull, hn'⟩ := (pullNorm_succ J Nc h n).mp hn
      obtain ⟨l, hl⟩ := exists_pullChain_of_pullNorm J (scaleBox4D 1 Nc) h' n hn'
      exact ⟨l, (pullChain_succ J Nc h n l).mpr ⟨h', hpull, hl⟩⟩

/-- **FOR A REAL CURRENT THAT ANNIHILATES THE CLOSED FIELDS THE SQUARED NORM OF THE PULL THROUGH
    `J` LEVELS IS AT MOST `17 · 4^(-J)` TIMES ITS SQUARED NORM** (the exact law of root 2588). -/
theorem pullNorm_real_le {J : ℕ} {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {h : Link4D Nc → ℝ}
    {n : ℝ} (hcl : ClosedNull h) (hn : PullNorm ℝ J Nc h n) :
    n ≤ 17 * (1 / 4 : ℝ) ^ J * linkNormSq h := by
  obtain ⟨l, hl⟩ := exists_pullChain_of_pullNorm J Nc h n hn
  exact pullChain_norm_le hcl hl

/-! ## Section 3. One more finest level -/

/-- **ONE MORE FINEST LEVEL.** For a finite-dimensional `E`, under the contraction `b > 0` of
    the stapled average between every lattice and its double, for positive sharpnesses, a
    current `h` that annihilates the closed fields, a chain of the depth `J + 1` of `h` with
    the sharpnesses `aSeq` and the value `d`, a chain of the depth `J` of `h` with the
    sharpnesses `aSeq (k + 1)` and the value `d₂` (the same sharpnesses at the `J` upper
    steps; the first chain has one more step, at the finest level, with the sharpness
    `aSeq 0`), and `n` the squared norm of the pull of `h` through `J` levels:

        -(103/20) n ≤ d - d₂ ≤ (6980 b + 1 / aSeq 0) n. -/
theorem potChain_one_more_level {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) :
    ∀ (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (h u u₂ : Link4D Nc → E) (d d₂ n : ℝ),
      ClosedNull h → PotChain E aSeq (J + 1) Nc h u d →
        PotChain E (fun k ↦ aSeq (k + 1)) J Nc h u₂ d₂ → PullNorm E J Nc h n →
          -(103 / 20 : ℝ) * n ≤ d - d₂ ∧ d - d₂ ≤ (6980 * b + 1 / aSeq 0) * n
  | 0, Nc, _, h, u, u₂, d, d₂, n, hcl, hc, hc₂, hn => by
      obtain ⟨h', u', d', hpull, hch, -, hd⟩ := (potChain_succ aSeq 0 Nc h u d).mp hc
      obtain ⟨hY', hd'⟩ := (potChain_zero aSeq (scaleBox4D 1 Nc) h' u' d').mp hch
      obtain ⟨hY₂, hd₂⟩ := (potChain_zero (fun k ↦ aSeq (k + 1)) Nc h u₂ d₂).mp hc₂
      have hn0 : n = linkNormSq h := (pullNorm_zero Nc h n).mp hn
      obtain ⟨hlo, hup⟩ := coarseCurlForm_potential_pull_two_sided (Nc := Nc)
        (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hY₂ hY' hpull
      have hnorm : linkNormSq h' ≤ b * linkNormSq h :=
        linkNormSq_pull_le (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hb (hcon Nc)
          hcl hpull
      have hN : 0 ≤ linkNormSq h := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hapos : 0 ≤ linkNormSq h / aSeq 0 := div_nonneg hN (ha 0).le
      have e2 : (6980 * b + 1 / aSeq 0) * linkNormSq h =
          6980 * (b * linkNormSq h) + linkNormSq h / aSeq 0 := by ring
      rw [hd, hd', hd₂, hn0]
      refine ⟨by linarith, ?_⟩
      rw [e2]
      linarith
  | J + 1, Nc, _, h, u, u₂, d, d₂, n, hcl, hc, hc₂, hn => by
      obtain ⟨h', u', d', hpull, hch, -, hd⟩ := (potChain_succ aSeq (J + 1) Nc h u d).mp hc
      obtain ⟨h'', u'', d'', hpull₂, hch₂, -, hd₂⟩ :=
        (potChain_succ (fun k ↦ aSeq (k + 1)) J Nc h u₂ d₂).mp hc₂
      obtain ⟨h₃, hpull₃, hn'⟩ := (pullNorm_succ J Nc h n).mp hn
      have e2 : h'' = h' := isPull_unique hpull₂ hpull
      have e3 : h₃ = h' := isPull_unique hpull₃ hpull
      rw [e2] at hch₂
      rw [e3] at hn'
      have hcl' : ClosedNull h' :=
        closedNull_of_isPull (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) hcl hpull
      have ih := potChain_one_more_level hb hcon ha J (scaleBox4D 1 Nc) h' u' u'' d' d'' n
        hcl' hch hch₂ hn'
      have hd₂' : d₂ = d'' + linkNormSq h / aSeq (J + 1) := hd₂
      have e : d - d₂ = d' - d'' := by
        rw [hd, hd₂']
        ring
      rw [e]
      exact ih

/-- **THE SAME WITH THE CONTRACTION:** `-(103/20) b^J |h|² ≤ d - d₂ ≤ (6980 b + 1 / aSeq 0) b^J
    |h|²`. -/
theorem potChain_one_more_level_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {b : ℝ} (hb : 0 < b)
    (hcon : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)], StapContracts E M (scaleBox4D 1 M) b)
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h u u₂ : Link4D Nc → E} {d d₂ : ℝ} (hcl : ClosedNull h)
    (hc : PotChain E aSeq (J + 1) Nc h u d)
    (hc₂ : PotChain E (fun k ↦ aSeq (k + 1)) J Nc h u₂ d₂) :
    -(103 / 20 : ℝ) * (b ^ J * linkNormSq h) ≤ d - d₂ ∧
      d - d₂ ≤ (6980 * b + 1 / aSeq 0) * (b ^ J * linkNormSq h) := by
  obtain ⟨n, hn⟩ := exists_pullNorm J Nc h
  obtain ⟨h1, h2⟩ := potChain_one_more_level hb hcon ha J Nc h u u₂ d d₂ n hcl hc hc₂ hn
  have hle := pullNorm_le hb hcon J Nc h n hcl hn
  have hK : 0 ≤ 6980 * b + 1 / aSeq 0 :=
    add_nonneg (mul_nonneg (by norm_num) hb.le) (one_div_nonneg.mpr (ha 0).le)
  have h3 := mul_le_mul_of_nonneg_left hle hK
  exact ⟨by linarith, by linarith⟩

/-- **THE SAME FOR REAL FIELDS, AT THE RATE `1/4`:**
    `-(1751/20) 4^(-J) |h|² ≤ d - d₂ ≤ 17 (29665/9 + 1 / aSeq 0) 4^(-J) |h|²`. -/
theorem potChain_one_more_level_real {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {h u u₂ : Link4D Nc → ℝ} {d d₂ : ℝ}
    (hcl : ClosedNull h) (hc : PotChain ℝ aSeq (J + 1) Nc h u d)
    (hc₂ : PotChain ℝ (fun k ↦ aSeq (k + 1)) J Nc h u₂ d₂) :
    -(1751 / 20 : ℝ) * ((1 / 4 : ℝ) ^ J * linkNormSq h) ≤ d - d₂ ∧
      d - d₂ ≤ 17 * (29665 / 9 + 1 / aSeq 0) * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by
  obtain ⟨n, hn⟩ := exists_pullNorm J Nc h
  obtain ⟨h1, h2⟩ := potChain_one_more_level (E := ℝ) (b := 17 / 36) (by norm_num)
    (fun M _ ↦ stapContracts_real (fun _ ↦ rfl)) ha J Nc h u u₂ d d₂ n hcl hc hc₂ hn
  have hle := pullNorm_real_le hcl hn
  have hK : (0 : ℝ) ≤ 29665 / 9 + 1 / aSeq 0 :=
    add_nonneg (by norm_num) (one_div_nonneg.mpr (ha 0).le)
  have e : (6980 * (17 / 36 : ℝ) + 1 / aSeq 0) = 29665 / 9 + 1 / aSeq 0 := by norm_num
  rw [e] at h2
  have h3 := mul_le_mul_of_nonneg_left hle hK
  exact ⟨by linarith, by linarith⟩

/-! ## Section 4. More finest levels: the values of the chains along the depth -/

/-- The sum `1 + ρ + … + ρ^(k-1)` gains its last term. -/
theorem lowGeom_succ_last (ρ : ℝ) : ∀ k : ℕ, lowGeom ρ (k + 1) = lowGeom ρ k + ρ ^ k
  | 0 => by
      rw [lowGeom_succ, lowGeom_zero]
      norm_num
  | k + 1 => by
      have ih := lowGeom_succ_last ρ k
      have e2 := lowGeom_succ ρ k
      rw [lowGeom_succ ρ (k + 1)]
      linear_combination ρ * ih - e2

/-- Two chains of one depth, one sequence of positive sharpnesses and one current have one
    value. -/
theorem potChain_value_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {aSeq : ℕ → ℝ} (ha : ∀ k, 0 < aSeq k) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h u u₂ : Link4D Nc → E} {d d₂ : ℝ} (hc : PotChain E aSeq J Nc h u d)
    (hc₂ : PotChain E aSeq J Nc h u₂ d₂) : d = d₂ :=
  isPotential_value_unique (isPotential_of_potChain ha J Nc h u d hc)
    (isPotential_of_potChain ha J Nc h u₂ d₂ hc₂)

/-- **MORE FINEST LEVELS, FROM A BOUND OF ONE LEVEL AT THE RATE `ρ`.** If for all sharpnesses
    at least `amin` one more finest level changes the value of a chain of the depth `J` by at
    least `-A ρ^J |h|²` and at most `B ρ^J |h|²`, then `k` more finest levels change it by at
    least `-A ρ^J (1 + ρ + … + ρ^(k-1)) |h|²` and at most `B ρ^J (1 + ρ + … + ρ^(k-1)) |h|²`. -/
theorem potChain_more_levels_of_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {amin A B ρ : ℝ} (hamin : 0 < amin)
    (hone : ∀ (aSeq : ℕ → ℝ), (∀ i, amin ≤ aSeq i) → ∀ (J : ℕ) (Nc : Fin 4 → ℕ)
      [∀ μ, NeZero (Nc μ)] (h u u₂ : Link4D Nc → E) (d d₂ : ℝ), ClosedNull h →
        PotChain E aSeq (J + 1) Nc h u d → PotChain E (fun i ↦ aSeq (i + 1)) J Nc h u₂ d₂ →
          -A * (ρ ^ J * linkNormSq h) ≤ d - d₂ ∧ d - d₂ ≤ B * (ρ ^ J * linkNormSq h)) :
    ∀ (k : ℕ) (aSeq : ℕ → ℝ), (∀ i, amin ≤ aSeq i) → ∀ (J : ℕ) (Nc : Fin 4 → ℕ)
      [∀ μ, NeZero (Nc μ)] (h u u₂ : Link4D Nc → E) (d d₂ : ℝ), ClosedNull h →
        PotChain E aSeq (J + k) Nc h u d → PotChain E (fun i ↦ aSeq (i + k)) J Nc h u₂ d₂ →
          -A * (ρ ^ J * lowGeom ρ k * linkNormSq h) ≤ d - d₂ ∧
            d - d₂ ≤ B * (ρ ^ J * lowGeom ρ k * linkNormSq h)
  | 0, aSeq, ha, J, Nc, _, h, u, u₂, d, d₂, _, hc, hc₂ => by
      have ha0 : ∀ i, 0 < aSeq i := fun i ↦ hamin.trans_le (ha i)
      have hc' : PotChain E aSeq J Nc h u d := hc
      have hc₂' : PotChain E aSeq J Nc h u₂ d₂ := hc₂
      have e : d = d₂ := potChain_value_unique ha0 J Nc hc' hc₂'
      rw [e, lowGeom_zero]
      constructor <;> simp
  | k + 1, aSeq, ha, J, Nc, _, h, u, u₂, d, d₂, hcl, hc, hc₂ => by
      obtain ⟨u₁, d₁, hc₁⟩ := exists_potChain (fun i ↦ aSeq (i + 1)) (J + k) Nc h hcl
      have hcA : PotChain E aSeq (J + k + 1) Nc h u d := hc
      obtain ⟨o1, o2⟩ := hone aSeq ha (J + k) Nc h u u₁ d d₁ hcl hcA hc₁
      have hcB : PotChain E (fun i ↦ (fun j ↦ aSeq (j + 1)) (i + k)) J Nc h u₂ d₂ := hc₂
      obtain ⟨i1, i2⟩ := potChain_more_levels_of_one hamin hone k (fun i ↦ aSeq (i + 1))
        (fun i ↦ ha (i + 1)) J Nc h u₁ u₂ d₁ d₂ hcl hc₁ hcB
      have e1 : ρ ^ (J + k) = ρ ^ J * ρ ^ k := pow_add ρ J k
      rw [e1] at o1 o2
      rw [lowGeom_succ_last]
      constructor
      · have e : -A * (ρ ^ J * (lowGeom ρ k + ρ ^ k) * linkNormSq h) =
            -A * (ρ ^ J * ρ ^ k * linkNormSq h) + -A * (ρ ^ J * lowGeom ρ k * linkNormSq h) := by
          ring
        rw [e]
        linarith
      · have e : B * (ρ ^ J * (lowGeom ρ k + ρ ^ k) * linkNormSq h) =
            B * (ρ ^ J * ρ ^ k * linkNormSq h) + B * (ρ ^ J * lowGeom ρ k * linkNormSq h) := by
          ring
        rw [e]
        linarith

/-- **THE VALUES OF THE CHAINS OF A REAL CURRENT ALONG THE DEPTH, AT THE RATE `1/4`.** With
    sharpnesses at least `amin > 0`, a real current `h` that annihilates the closed fields, a
    chain of the depth `J + k` of `h` with the sharpnesses `aSeq` and the value `d`, and a
    chain of the depth `J` of `h` with the sharpnesses `aSeq (i + k)` and the value `d₂`:

        -(1751/15) 4^(-J) |h|² ≤ d - d₂ ≤ (68/3) (29665/9 + 1 / amin) 4^(-J) |h|². -/
theorem potChain_more_levels_real {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ i, amin ≤ aSeq i) (k J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h u u₂ : Link4D Nc → ℝ} {d d₂ : ℝ} (hcl : ClosedNull h)
    (hc : PotChain ℝ aSeq (J + k) Nc h u d)
    (hc₂ : PotChain ℝ (fun i ↦ aSeq (i + k)) J Nc h u₂ d₂) :
    -(1751 / 15 : ℝ) * ((1 / 4 : ℝ) ^ J * linkNormSq h) ≤ d - d₂ ∧
      d - d₂ ≤ 68 / 3 * (29665 / 9 + 1 / amin) * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by
  have hone : ∀ (aS : ℕ → ℝ), (∀ i, amin ≤ aS i) → ∀ (J : ℕ) (Nc : Fin 4 → ℕ)
      [∀ μ, NeZero (Nc μ)] (h u u₂ : Link4D Nc → ℝ) (d d₂ : ℝ), ClosedNull h →
        PotChain ℝ aS (J + 1) Nc h u d → PotChain ℝ (fun i ↦ aS (i + 1)) J Nc h u₂ d₂ →
          -(1751 / 20 : ℝ) * ((1 / 4 : ℝ) ^ J * linkNormSq h) ≤ d - d₂ ∧
            d - d₂ ≤ 17 * (29665 / 9 + 1 / amin) * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by
    intro aS haS J Nc _ h u u₂ d d₂ hcl hc hc₂
    have ha0 : ∀ i, 0 < aS i := fun i ↦ hamin.trans_le (haS i)
    obtain ⟨h1, h2⟩ := potChain_one_more_level_real ha0 J Nc hcl hc hc₂
    have hN : 0 ≤ (1 / 4 : ℝ) ^ J * linkNormSq h :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hinv : 1 / aS 0 ≤ 1 / amin := one_div_le_one_div_of_le hamin (haS 0)
    have hK : 17 * (29665 / 9 + 1 / aS 0) ≤ 17 * (29665 / 9 + 1 / amin) := by linarith
    have h3 := mul_le_mul_of_nonneg_right hK hN
    exact ⟨h1, by linarith⟩
  obtain ⟨m1, m2⟩ := potChain_more_levels_of_one (E := ℝ) (A := 1751 / 20)
    (B := 17 * (29665 / 9 + 1 / amin)) (ρ := 1 / 4) hamin hone k aSeq ha J Nc h u u₂ d d₂ hcl
    hc hc₂
  have hL := lowGeom_le (b := 1 / 4) (by norm_num) (by norm_num) k
  have hL0 := lowGeom_nonneg (b := 1 / 4) (by norm_num) k
  have e43 : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [e43] at hL
  have hP : 0 ≤ (1 / 4 : ℝ) ^ J * linkNormSq h :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hKB : (0 : ℝ) ≤ 17 * (29665 / 9 + 1 / amin) :=
    mul_nonneg (by norm_num) (add_nonneg (by norm_num) (one_div_nonneg.mpr hamin.le))
  have hx : (1 / 4 : ℝ) ^ J * lowGeom (1 / 4) k * linkNormSq h ≤
      4 / 3 * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by
    have h5 := mul_le_mul_of_nonneg_right hL hP
    have e : (1 / 4 : ℝ) ^ J * lowGeom (1 / 4) k * linkNormSq h =
        lowGeom (1 / 4) k * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by ring
    rw [e]
    exact h5
  have hA := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 1751 / 20)
  have hB := mul_le_mul_of_nonneg_left hx hKB
  exact ⟨by linarith, by linarith⟩

/-- **THE VALUES OF THE POTENTIALS OF A REAL CURRENT UNDER THE FORMS OF THE TOWER ALONG THE
    DEPTH, AT THE RATE `1/4`.** With sharpnesses at least `amin > 0` and a real current `h` that
    annihilates the closed fields: IF `d` is the value of a potential of `h` under the form of
    `J + k` block steps with the sharpnesses `aSeq` and `d₂` the value of a potential of `h`
    under the form of `J` block steps with the sharpnesses `aSeq (i + k)` THEN

        -(1751/15) 4^(-J) |h|² ≤ d - d₂ ≤ (68/3) (29665/9 + 1 / amin) 4^(-J) |h|². -/
theorem isPotential_more_levels_real {aSeq : ℕ → ℝ} {amin : ℝ} (hamin : 0 < amin)
    (ha : ∀ i, amin ≤ aSeq i) (k J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    {h u u₂ : Link4D Nc → ℝ} {d d₂ : ℝ} (hcl : ClosedNull h)
    (hp : IsPotential (iterBlockSchurForm4D ℝ aSeq (J + k) Nc) h u d)
    (hp₂ : IsPotential (iterBlockSchurForm4D ℝ (fun i ↦ aSeq (i + k)) J Nc) h u₂ d₂) :
    -(1751 / 15 : ℝ) * ((1 / 4 : ℝ) ^ J * linkNormSq h) ≤ d - d₂ ∧
      d - d₂ ≤ 68 / 3 * (29665 / 9 + 1 / amin) * ((1 / 4 : ℝ) ^ J * linkNormSq h) := by
  have ha0 : ∀ i, 0 < aSeq i := fun i ↦ hamin.trans_le (ha i)
  have ha1 : ∀ i, 0 < aSeq (i + k) := fun i ↦ ha0 (i + k)
  obtain ⟨v, e, hc, hq⟩ := exists_isPotential_iterBlockSchurForm4D ha0 (J + k) Nc h hcl
  obtain ⟨v₂, e₂, hc₂, hq₂⟩ :=
    exists_isPotential_iterBlockSchurForm4D (aSeq := fun i ↦ aSeq (i + k)) ha1 J Nc h hcl
  have hd : d = e := isPotential_value_unique hp hq
  have hd₂ : d₂ = e₂ := isPotential_value_unique hp₂ hq₂
  rw [hd, hd₂]
  exact potChain_more_levels_real hamin ha k J Nc hcl hc hc₂

end

end Aperanton.OneMoreFinestLevelChangesTheValueOfTheChainOfACurrentByItsIteratedPull4D
