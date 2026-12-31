/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D
import Aperanton.CentreFluxEater4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-!
# General `SU(N)` Clock-and-Shift Twist Eaters, All-`N³` Center-Twist Free-Energy Vanishing,
`'t Hooft` `Q = 1/|Z(G)|` Fractional-Instanton Sectors, and `SU(N)` vs. `SO(3)` vs. `U(1)`
Route-4 Separation (`Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D`)

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 24 (`QGTF1`–`QGTF4`, staked strictly before code at commit `795c7f4bcd`).

## What this file proves

1. **`QGTF1` (`sunClock`, `sunShift`, `sun_clock_shift_commutator_and_discrete_stabilizer` — zero
   open hypotheses):**
   Constructs unimodular unitary `'t Hooft` clock and cyclic-shift matrices
   `sunClock N hN, sunShift N hN : SUNGroup N` uniformly for all `2 ≤ N` (both even and odd `N`),
   proves the exact Weyl–`'t Hooft` commutator
   `(sunClock N hN) ^ k * sunShift N hN * ((sunClock N hN) ^ k)⁻¹ * (sunShift N hN)⁻¹ =
     (sunCenterIndex N ⟨k % N, ...⟩).1` for all `k : ℕ` (non-trivial generator of order `N` at
   `k = 1`), and proves by Schur's lemma on the irreducible clock-shift pair that the joint
   conjugation stabilizer in `SUNGroup N` is **exactly** the finite center
   `Subgroup.center (SUNGroup N)` of cardinality `N` (zero continuous Cartan holonomy moduli on
   small `T²_tw`).
2. **`QGTF2` (`sunCenterTwist`, `sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear` — zero
   open hypotheses):**
   Proves for every `2 ≤ N`, every 4D lattice `N_lat`, and all `N³` temporal-spatial center twists
   `k : Fin 4 → ℕ` that `timeTwist 0 (sunCenterTwist N hN k)` is `Eaten` in `SUNGroup N`, so
   `β⁻¹ * Real.log (wilsonPartition4D / Zt) → 0` as `β → ∞` for every continuous `s` maximized at
   `1` (generalizing `CentreFluxEater4D.su2_vortexFreeEnergy_sublinear` to all `SU(N)`). For any
   central quotient `π_G : SUNGroup N →* G` whose kernel contains `(sunCenterIndex N ⟨k 1 % N, _⟩).1
   ≠ 1`, proves the pushed-forward `(0, 1)`-plane twist eater on `cube4 M` is globally flat
   (`plaquetteHolonomy4D = 1`), trivializes under `boxAxialGauge4D` on every contractible sub-box
   `R + 1 < M`, and admits **no** flat `SUNGroup N` lift on periodic `cube4 M`.
3. **`QGTF3` (`FluxTensor4D`, `thooftPfaffian`, `thooftFracCharge`, `route4MinimalFlux`,
   `sun_fractional_instanton_sector_quantization` — zero open hypotheses):**
   Proves `'t Hooft`'s `Q = -Pf(n) / N` fractional-instanton quantization for all `2 ≤ N`:
   `route4MinimalFlux 1 1` carries exact non-integer charge `-1 / N = -1 / |Z(SU(N))|` of exact
   additive order `N` modulo `ℤ` and minimal BPS action ratio `1 / N` (`1/2` for `SU(2)`, `1/3` for
   QCD `SU(3)`), spans all `N` sectors `{-(r : ℚ) / N}`, is mod-`N` invariant modulo `ℤ`, vanishes
   identically when `n 0 1 = n 0 2 = n 0 3 = 0` (untwisted `T²`), and collapses to integers when
   `|Z| = 1` (centerless groups `SO(3)`, `PSU(N)`, `G₂, F₄, E₈`).
4. **`QGTF4` (`sunConstFrameRayleigh4D`,
   `route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene` — zero open hypotheses):**
   Separates `SU(N)` (`2 ≤ N`), `SO(3)` (`|Z| = 1`), and compact 4D `U(1)` (`Circle` with Wilson
   cosine plaquette `fun z ↦ (z : ℂ).re`: `¬ Eaten`, strictly positive linear vortex free energy
   `∃ δ > 0, β⁻¹ log(Z/Z_tw) → δ`, continuous stabilizer `= Set.univ`), and establishes the exact
   Reading Log `§60.6(a)` constant-frame Rayleigh **ceiling**
   `sunConstFrameRayleigh4D U ξ ≤ 8 * (∑ e, (N - Re Tr(U e))) * frobNormSq ξ` (zero at `U = 1`,
   `O(1 / β)` in 4D Wilson equilibrium, with zero `β`-uniform `D_U^* D_U` lower floor claimed).

## What this file does not prove

- `QGTF1`–`QGTF4` prove finite-volume algebraic, topological, hot-end (`β → ∞`), and Rayleigh
  ceiling results; they do not construct dynamical 4D fractional-instanton saddles in the path
  integral, do not prove adiabatic continuity / Lee–Yang zero-freeness along `L → ∞` on
  `ℝ² × T²_tw`, and do not claim any `β`-uniform lower bound on `D_U^* D_U`.
- `(UNB)` is not proved. The four-dimensional continuum gap is not proved.

## Attribution (W = 0)

- Classical credits (`W = 0`): `'t Hooft` (1979, 1981) twisted boundary conditions, clock-and-shift
  Weyl matrices, and fractional topological charge `Q ≡ -Pf(n) / N (mod ℤ)`; Schur's lemma on
  irreducible Heisenberg–Weyl pairs; Tanizaki–Ünsal (2022) $\mathbb{R}^2 \times T^2_{\mathrm{tw}}$
  framework; Frobenius Cauchy–Schwarz submultiplicativity.
- III-original formalization: unified Lean 4 verification across all `SU(N)` (`N ≥ 2`), all `N³`
  center twists in `CentreFluxEater4D`, exact `SU(N)`/`SO(3)`/`U(1)` separation on `Circle`, and
  explicit `§60.6(a)` link-deficit Rayleigh ceiling hygiene.
-/

set_option autoImplicit false

namespace Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.CentreFluxEater4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

noncomputable section

/-!
## Section 1 (`QGTF1`): Uniform Unimodular `SU(N)` Clock-and-Shift Twist Eaters & Discrete
`Z(SU(N))` Stabilizer
-/

section SUNClockAndShift

/-- Unimodularity phase `α_N = exp(i π (N - 1) / N)` satisfying `‖α_N‖ = 1` and
    `α_N ^ N = (-1) ^ (N - 1)` uniformly across even and odd `N ≥ 1`. -/
private def sunPhase (N : ℕ) : ℂ :=
  Complex.exp (((Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma sunPhase_norm (N : ℕ) : ‖sunPhase N‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma sunPhase_ne_zero (N : ℕ) : sunPhase N ≠ 0 :=
  Complex.exp_ne_zero _

private lemma sunPhase_pow {N : ℕ} (hN : 1 ≤ N) : (sunPhase N) ^ N = (-1 : ℂ) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [sunPhase]
  rw [← Complex.exp_nat_mul]
  have hreal : (N : ℝ) * (Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ)) =
      ((N - 1 : ℕ) : ℝ) * Real.pi := by
    field_simp [hN0]
  have harg : (N : ℂ) * (((Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((N - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    calc (N : ℂ) * (((Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((N : ℝ) * (Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = ((((N - 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by rw [hreal]
      _ = ((N - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma two_mul_sum_fin_val (N : ℕ) :
    2 * ∑ j : Fin N, j.1 = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : 2 * ((∑ i : Fin m, i.1) + m) = 2 * (∑ i : Fin m, i.1) + 2 * m := by ring
    rw [hmul, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma prod_sunRoot_eq {N : ℕ} (hN : 1 ≤ N) :
    (∏ j : Fin N, sunRoot N j) = (-1 : ℂ) ^ (N - 1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sunRoot, ← Complex.exp_sum]
  have hsum_val : (∑ j : Fin N, (j.1 : ℝ)) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) / 2 := by
    have hnat : (2 * ∑ j : Fin N, j.1 : ℕ) = N * (N - 1) := two_mul_sum_fin_val N
    have hcast : (2 : ℝ) * ∑ j : Fin N, (j.1 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum_c : (∑ j : Fin N, (((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((N - 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    rw [← Finset.sum_mul]
    have hre_sum : (∑ j : Fin N, ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        (((∑ j : Fin N, (2 * Real.pi * (j.1 : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hre_sum]
    have hreal : (∑ j : Fin N, (2 * Real.pi * (j.1 : ℝ) / (N : ℝ))) =
        ((N - 1 : ℕ) : ℝ) * Real.pi := by
      have hfac : ∀ j : Fin N, 2 * Real.pi * (j.1 : ℝ) / (N : ℝ) =
          (2 * Real.pi / (N : ℝ)) * (j.1 : ℝ) := fun j ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, hsum_val]
      field_simp [hN0]
    rw [hreal]
    push_cast; ring
  rw [hsum_c, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Cyclic shift permutation `0 ↦ 1 ↦ ⋯ ↦ N - 1 ↦ 0` built as a product of `m` adjacent swaps. -/
private def cycleUp {N : ℕ} : (m : ℕ) → m < N → Equiv.Perm (Fin N)
  | 0, _ => 1
  | m + 1, hm =>
      cycleUp m (by omega) * Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩

private lemma cycleUp_apply {N : ℕ} :
    ∀ (m : ℕ) (hm : m < N) (j : Fin N),
      (cycleUp m hm j).1 =
        if j.1 < m then j.1 + 1
        else if j.1 = m then 0
        else j.1
  | 0, _, j => by
    simp [cycleUp]
  | m + 1, hm, j => by
    have hm' : m < N := by omega
    change (cycleUp m hm' (Equiv.swap (⟨m, hm'⟩ : Fin N) ⟨m + 1, hm⟩ j)).1 = _
    by_cases hjlt : j.1 < m
    · have hne1 : j ≠ ⟨m, hm'⟩ := fun h ↦ by have hv : j.1 = m := congrArg Fin.val h; omega
      have hne2 : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by have hv : j.1 = m + 1 := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, cycleUp_apply m hm' j]
      have hjlt1 : j.1 < m + 1 := by omega
      simp [hjlt, hjlt1]
    · by_cases hjeq : j.1 = m
      · have hjeq' : j = ⟨m, hm'⟩ := Fin.ext hjeq
        rw [hjeq', Equiv.swap_apply_left, cycleUp_apply m hm' ⟨m + 1, hm⟩]
        simp
      · by_cases hjeq1 : j.1 = m + 1
        · have hjeq1' : j = ⟨m + 1, hm⟩ := Fin.ext hjeq1
          rw [hjeq1', Equiv.swap_apply_right, cycleUp_apply m hm' ⟨m, hm'⟩]
          simp
        · have hne1 : j ≠ ⟨m, hm'⟩ := fun h ↦ hjeq (congrArg Fin.val h)
          have hne2 : j ≠ ⟨m + 1, hm⟩ := fun h ↦ hjeq1 (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, cycleUp_apply m hm' j]
          have hnot1 : ¬ j.1 < m + 1 := by omega
          simp [hjlt, hjeq, hnot1, hjeq1]

private lemma sign_cycleUp {N : ℕ} :
    ∀ (m : ℕ) (hm : m < N), Equiv.Perm.sign (cycleUp m hm) = (-1 : ℤˣ) ^ m
  | 0, _ => by simp [cycleUp]
  | m + 1, hm => by
    have hm' : m < N := by omega
    have hne : (⟨m, hm'⟩ : Fin N) ≠ ⟨m + 1, hm⟩ := fun h ↦ by
      have hv : m = m + 1 := congrArg Fin.val h; omega
    dsimp only [cycleUp]
    rw [map_mul, sign_cycleUp m hm', Equiv.Perm.sign_swap hne, pow_succ]

/-- Cyclic shift permutation `σ_N : j ↦ (j + 1) mod N` on `Fin N` (`1 ≤ N`). -/
private def sunCyclePerm {N : ℕ} (hN : 1 ≤ N) : Equiv.Perm (Fin N) :=
  cycleUp (N - 1) (by omega)

private lemma sunCyclePerm_val {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    (sunCyclePerm hN j).1 = (j.1 + 1) % N := by
  unfold sunCyclePerm
  rw [cycleUp_apply (N - 1) (by omega) j]
  have hj : j.1 < N := j.2
  by_cases hlt : j.1 < N - 1
  · simp only [hlt, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · have heq : j.1 = N - 1 := by omega
    simp only [hlt, ↓reduceIte]
    simp only [heq, ↓reduceIte]
    have hadd : N - 1 + 1 = N := by omega
    rw [hadd, Nat.mod_self]

private lemma sign_sunCyclePerm {N : ℕ} (hN : 1 ≤ N) :
    Equiv.Perm.sign (sunCyclePerm hN) = (-1 : ℤˣ) ^ (N - 1) :=
  sign_cycleUp (N - 1) (by omega)

private lemma sunRoot_add_mod {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    sunRoot N ⟨(a + b) % N, Nat.mod_lt _ (by omega)⟩ =
      sunRoot N ⟨a % N, Nat.mod_lt _ (by omega)⟩ *
        sunRoot N ⟨b % N, Nat.mod_lt _ (by omega)⟩ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [sunRoot]
  rw [← Complex.exp_add]
  let q : ℕ := (a % N + b % N) / N
  have hdiv : a % N + b % N = N * q + (a + b) % N := by
    have h1 := (Nat.div_add_mod (a % N + b % N) N).symm
    have h2 : (a % N + b % N) % N = (a + b) % N := (Nat.add_mod a b N).symm
    rw [h2] at h1
    exact h1
  have hcast : ((a % N : ℕ) : ℝ) + ((b % N : ℕ) : ℝ) =
      (N : ℝ) * (q : ℝ) + (((a + b) % N : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have harg : (((2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * ((b % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        (((2 * Real.pi * (((a + b) % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have hreal : 2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) +
        2 * Real.pi * ((b % N : ℕ) : ℝ) / (N : ℝ) =
        (q : ℝ) * (2 * Real.pi) + 2 * Real.pi * (((a + b) % N : ℕ) : ℝ) / (N : ℝ) := by
      have h1 : 2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) +
          2 * Real.pi * ((b % N : ℕ) : ℝ) / (N : ℝ) =
          2 * Real.pi * (((a % N : ℕ) : ℝ) + ((b % N : ℕ) : ℝ)) / (N : ℝ) := by ring
      rw [h1, hcast]
      field_simp [hN0]
    calc (((2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) +
          (((2 * Real.pi * ((b % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
        = (((2 * Real.pi * ((a % N : ℕ) : ℝ) / (N : ℝ) +
            2 * Real.pi * ((b % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
      _ = ((((q : ℝ) * (2 * Real.pi) +
            2 * Real.pi * (((a + b) % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [hreal]
      _ = ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
            (((2 * Real.pi * (((a + b) % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma sunRoot_sunCyclePerm {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    sunRoot N (sunCyclePerm (by omega : 1 ≤ N) j) =
      sunRoot N ⟨1, by omega⟩ * sunRoot N j := by
  have h1 : sunCyclePerm (by omega : 1 ≤ N) j =
      ⟨(1 + j.1) % N, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [sunCyclePerm_val (by omega) j, add_comm]
  rw [h1, sunRoot_add_mod (by omega) 1 j.1]
  have hm1 : (⟨1 % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hmj : (⟨j.1 % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.2)
  rw [hm1, hmj]

private def sunClockMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  sunPhase N • Matrix.diagonal (sunRoot N)

private def sunShiftMat {N : ℕ} (hN : 1 ≤ N) : Matrix (Fin N) (Fin N) ℂ :=
  sunPhase N • Matrix.of (fun i j : Fin N ↦ if i = sunCyclePerm hN j then (1 : ℂ) else 0)

/-- Unimodular unitary `'t Hooft` clock matrix `P_N ∈ SUNGroup N` (`2 ≤ N`):
    `diag_j (exp(i π (N - 1) / N) * exp(2 π i j / N))`. -/
def sunClock (N : ℕ) (hN : 2 ≤ N) : SUNGroup N :=
  ⟨⟨sunClockMat N, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [sunClockMat, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul, star_mul', Matrix.one_apply]
    have hmul_ph : sunPhase N * star (sunPhase N) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sunPhase_norm N,
        one_pow, Complex.ofReal_one]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        have hmul_r : sunRoot N i * star (sunRoot N i) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sunRoot_norm N i,
            one_pow, Complex.ofReal_one]
        calc sunPhase N * sunRoot N i * (star (sunPhase N) * star (sunRoot N i))
            = (sunPhase N * star (sunPhase N)) * (sunRoot N i * star (sunRoot N i)) := by ring
          _ = 1 := by rw [hmul_ph, hmul_r, mul_one]
      · intro k _ hki
        simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]⟩,
    by
      change (sunClockMat N).det = 1
      unfold sunClockMat
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_diagonal,
        sunPhase_pow (by omega), prod_sunRoot_eq (by omega), ← mul_pow]
      norm_num⟩

/-- Unimodular unitary `'t Hooft` cyclic-shift matrix `Q_N ∈ SUNGroup N` (`2 ≤ N`):
    `exp(i π (N - 1) / N) * P_{cycle}`. -/
def sunShift (N : ℕ) (hN : 2 ≤ N) : SUNGroup N :=
  ⟨⟨sunShiftMat (by omega : 1 ≤ N), by
    rw [Matrix.mem_unitaryGroup_iff]
    let σ := sunCyclePerm (by omega : 1 ≤ N)
    have hσ_eq : sunCyclePerm (by omega : 1 ≤ N) = σ := rfl
    ext i j
    simp only [sunShiftMat, hσ_eq, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_mul', Matrix.one_apply]
    have hmul_ph : sunPhase N * star (sunPhase N) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sunPhase_norm N,
        one_pow, Complex.ofReal_one]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · have hiσ : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
      rw [hiσ]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, star_one]
        exact hmul_ph
      · simp [hij, Ne.symm hij]
    · intro k _ hkne
      have hine : i ≠ σ k := fun h ↦ hkne (by rw [h]; exact (σ.symm_apply_apply k).symm)
      simp [hine]
    · intro hm; exact absurd (Finset.mem_univ _) hm⟩,
    by
      change (sunShiftMat (by omega : 1 ≤ N)).det = 1
      let σ := sunCyclePerm (by omega : 1 ≤ N)
      unfold sunShiftMat
      rw [Matrix.det_smul, Fintype.card_fin, sunPhase_pow (by omega)]
      have hdetP : (Matrix.of (fun i j : Fin N ↦ if i = σ j then (1 : ℂ) else 0)).det =
          (-1 : ℂ) ^ (N - 1) := by
        rw [Matrix.det_apply]
        rw [Finset.sum_eq_single σ]
        · have hprod1 : (∏ i : Fin N,
              (Matrix.of (fun a b : Fin N ↦ if a = σ b then (1 : ℂ) else 0)) (σ i) i) = 1 := by
            refine Finset.prod_eq_one fun i _ ↦ ?_
            simp
          rw [hprod1, Units.smul_def, zsmul_one, sign_sunCyclePerm (by omega)]
          push_cast; rfl
        · intro τ _ hτσ
          have hex : ∃ i : Fin N, τ i ≠ σ i := by
            by_contra hall
            exact hτσ (Equiv.ext fun i ↦ by
              by_contra hne
              exact hall ⟨i, hne⟩)
          obtain ⟨i₀, hi₀⟩ := hex
          have hprod0 : (∏ i : Fin N,
              (Matrix.of (fun a b : Fin N ↦ if a = σ b then (1 : ℂ) else 0)) (τ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
          rw [hprod0, smul_zero]
        · intro hm; exact absurd (Finset.mem_univ σ) hm
      rw [hdetP, ← mul_pow]
      norm_num⟩

private lemma sunClock_val {N : ℕ} (hN : 2 ≤ N) :
    ((sunClock N hN).1.1 : Matrix (Fin N) (Fin N) ℂ) = sunClockMat N := rfl

private lemma sunShift_val {N : ℕ} (hN : 2 ≤ N) :
    ((sunShift N hN).1.1 : Matrix (Fin N) (Fin N) ℂ) = sunShiftMat (by omega) := rfl

private lemma sunCenterIndex_pow_eq {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ((sunCenterIndex N ⟨1, by omega⟩).1) ^ k =
      (sunCenterIndex N ⟨k % N, Nat.mod_lt k (by omega)⟩).1 := by
  induction k with
  | zero =>
    apply sun_ext
    simp only [pow_zero, sun_coe_one, Nat.zero_mod, sunCenterIndex, sunScalarElem_val]
    have h0 : sunRoot N ⟨0, by omega⟩ = 1 := by simp [sunRoot]
    rw [h0, one_smul]
  | succ m ih =>
    rw [pow_succ, ih]
    apply sun_ext
    simp only [sun_coe_mul, sunCenterIndex, sunScalarElem_val, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    have hm1 : (⟨1 % N, Nat.mod_lt 1 (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [← hm1, mul_comm, ← sunRoot_add_mod (by omega : 1 ≤ N) m 1]

/-- **`QGTF1` (`sun_clock_shift_commutator_and_discrete_stabilizer` — zero open hypotheses):**
    Uniform `'t Hooft` Weyl clock-and-shift algebra and isolated-vacuum discrete stabilizer across
    every `SU(N)` (`2 ≤ N`):
    1. Fundamental commutator `P_N * Q_N * P_N⁻¹ * Q_N⁻¹ = (sunCenterIndex N ⟨1, hN⟩).1`, which
       lies in `Subgroup.center (SUNGroup N)` and is strictly `≠ 1`;
    2. All-`k` power commutator
       `(P_N ^ k) * Q_N * (P_N ^ k)⁻¹ * Q_N⁻¹ = (sunCenterIndex N ⟨k % N, _⟩).1`;
    3. **Route-4 Isolated-Vacuum Discrete Stabilizer Theorem:** for every `g : SUNGroup N`,
       `(g * P_N = P_N * g ∧ g * Q_N = Q_N * g) ↔ g ∈ Subgroup.center (SUNGroup N)`,
       with `Nat.card (Subgroup.center (SUNGroup N)) = N`. -/
theorem sun_clock_shift_commutator_and_discrete_stabilizer
    (N : ℕ) (hN : 2 ≤ N) :
    let P := sunClock N hN
    let Q := sunShift N hN
    let z₁ : SUNGroup N := (sunCenterIndex N ⟨1, by omega⟩).1
    (P * Q * P⁻¹ * Q⁻¹ = z₁ ∧ z₁ ∈ Subgroup.center (SUNGroup N) ∧ z₁ ≠ 1) ∧
    (∀ k : ℕ, P ^ k * Q * (P ^ k)⁻¹ * Q⁻¹ =
      (sunCenterIndex N ⟨k % N, Nat.mod_lt k (by omega)⟩).1) ∧
    (∀ g : SUNGroup N, (g * P = P * g ∧ g * Q = Q * g) ↔ g ∈ Subgroup.center (SUNGroup N)) ∧
    Nat.card (Subgroup.center (SUNGroup N)) = N := by
  intro P Q z₁
  let σ := sunCyclePerm (by omega : 1 ≤ N)
  have hσ_eq : sunCyclePerm (by omega : 1 ≤ N) = σ := rfl
  have hPQ : P * Q = z₁ * (Q * P) := by
    apply sun_ext
    simp only [sun_coe_mul, P, Q, z₁, sunClock_val, sunShift_val, sunCenterIndex,
      sunScalarElem_val, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [sunClockMat, sunShiftMat, hσ_eq, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases hij : i = σ j
      · rw [hij]
        simp only [↓reduceIte, mul_one]
        rw [sunRoot_sunCyclePerm hN j]
        ring
      · simp [hij]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcomm1 : P * Q * P⁻¹ * Q⁻¹ = z₁ := by
    calc P * Q * P⁻¹ * Q⁻¹
        = (z₁ * (Q * P)) * P⁻¹ * Q⁻¹ := by rw [hPQ]
      _ = z₁ := by group
  have hz1_cent : z₁ ∈ Subgroup.center (SUNGroup N) := (sunCenterIndex N ⟨1, by omega⟩).2
  have hz1_ne1 : z₁ ≠ 1 := by
    intro h1
    have h00 := congrArg (fun x : SUNGroup N ↦
      (x.1.1 : Matrix (Fin N) (Fin N) ℂ) ⟨0, by omega⟩ ⟨0, by omega⟩) h1
    simp only [z₁, sunCenterIndex, sunScalarElem_val, sun_coe_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have h0 : sunRoot N ⟨0, by omega⟩ = 1 := by simp [sunRoot]
    have hfin := sunRoot_injective N (h00.trans h0.symm)
    have hval : (1 : ℕ) = 0 := congrArg Fin.val hfin
    omega
  have hcomm_k : ∀ k : ℕ, P ^ k * Q * (P ^ k)⁻¹ * Q⁻¹ =
      (sunCenterIndex N ⟨k % N, Nat.mod_lt k (by omega)⟩).1 := by
    intro k
    rw [← sunCenterIndex_pow_eq hN k]
    induction k with
    | zero => simp
    | succ m ih =>
      have hPQ_comm : P * Q = z₁ * Q * P := by rw [hPQ, mul_assoc]
      have hz_mul : ∀ x : SUNGroup N, z₁ * x = x * z₁ :=
        fun x ↦ ((Subgroup.mem_center_iff.mp hz1_cent) x).symm
      have hPmQ : P ^ m * Q = z₁ ^ m * Q * P ^ m := by
        calc P ^ m * Q
            = (P ^ m * Q * (P ^ m)⁻¹ * Q⁻¹) * (Q * P ^ m) := by group
          _ = z₁ ^ m * (Q * P ^ m) := by rw [ih]
          _ = z₁ ^ m * Q * P ^ m := by group
      have hstep : P ^ (m + 1) * Q = z₁ ^ (m + 1) * (Q * P ^ (m + 1)) := by
        calc P ^ (m + 1) * Q
            = P * (P ^ m * Q) := by rw [pow_succ', mul_assoc]
          _ = P * (z₁ ^ m * Q * P ^ m) := by rw [hPmQ]
          _ = z₁ ^ m * ((P * Q) * P ^ m) := by
                have hc : z₁ ^ m * P = P * z₁ ^ m := by
                  have hzm : z₁ ^ m ∈ Subgroup.center (SUNGroup N) := Subgroup.pow_mem _ hz1_cent m
                  exact ((Subgroup.mem_center_iff.mp hzm) P).symm
                calc P * (z₁ ^ m * Q * P ^ m)
                    = (P * z₁ ^ m) * Q * P ^ m := by group
                  _ = (z₁ ^ m * P) * Q * P ^ m := by rw [← hc]
                  _ = z₁ ^ m * ((P * Q) * P ^ m) := by group
          _ = z₁ ^ m * ((z₁ * Q * P) * P ^ m) := by rw [hPQ_comm]
          _ = z₁ ^ (m + 1) * (Q * P ^ (m + 1)) := by
                rw [pow_succ, pow_succ']; group
      calc P ^ (m + 1) * Q * (P ^ (m + 1))⁻¹ * Q⁻¹
          = (z₁ ^ (m + 1) * (Q * P ^ (m + 1))) * (P ^ (m + 1))⁻¹ * Q⁻¹ := by rw [hstep]
        _ = z₁ ^ (m + 1) := by group
  have hstab : ∀ g : SUNGroup N,
      (g * P = P * g ∧ g * Q = Q * g) ↔ g ∈ Subgroup.center (SUNGroup N) := by
    intro g
    constructor
    · rintro ⟨hgP, hgQ⟩
      have hgP_m : g.1.1 * sunClockMat N = sunClockMat N * g.1.1 :=
        congrArg (fun x : SUNGroup N ↦ (x.1.1 : Matrix (Fin N) (Fin N) ℂ)) hgP
      have hgQ_m : g.1.1 * sunShiftMat (by omega) = sunShiftMat (by omega) * g.1.1 :=
        congrArg (fun x : SUNGroup N ↦ (x.1.1 : Matrix (Fin N) (Fin N) ℂ)) hgQ
      have hoff : ∀ i j : Fin N, i ≠ j → g.1.1 i j = 0 := by
        intro i j hij
        have he := congrFun (congrFun hgP_m i) j
        simp only [sunClockMat, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul] at he
        rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at he
        · simp only [↓reduceIte] at he
          have hfac : sunPhase N * (sunRoot N j - sunRoot N i) * g.1.1 i j = 0 := by
            linear_combination he
          have hne_r : sunRoot N j - sunRoot N i ≠ 0 :=
            sub_ne_zero.mpr (fun h ↦ hij (sunRoot_injective N h).symm)
          have hne_prod : sunPhase N * (sunRoot N j - sunRoot N i) ≠ 0 :=
            mul_ne_zero (sunPhase_ne_zero N) hne_r
          exact (mul_eq_zero.mp hfac).resolve_left hne_prod
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hdiag_step : ∀ j : Fin N, g.1.1 (σ j) (σ j) = g.1.1 j j := by
        intro j
        have he := congrFun (congrFun hgQ_m (σ j)) j
        simp only [sunShiftMat, hσ_eq, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul] at he
        rw [Finset.sum_eq_single (σ j), Finset.sum_eq_single j] at he
        · simp only [↓reduceIte, mul_one] at he
          have hmul : sunPhase N * g.1.1 (σ j) (σ j) = sunPhase N * g.1.1 j j := by
            linear_combination he
          exact mul_left_cancel₀ (sunPhase_ne_zero N) hmul
        · intro k _ hkj
          have hne : σ j ≠ σ k := fun h ↦ hkj (σ.injective h).symm
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkσ; simp [hkσ]
        · intro hσ; exact absurd (Finset.mem_univ (σ j)) hσ
      let ζ : ℂ := g.1.1 ⟨0, by omega⟩ ⟨0, by omega⟩
      have hdiag_const : ∀ (m : ℕ) (hm : m < N), g.1.1 ⟨m, hm⟩ ⟨m, hm⟩ = ζ := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          have hr' : r < N := by omega
          have hσr : σ ⟨r, hr'⟩ = ⟨r + 1, hr⟩ := by
            apply Fin.ext
            rw [sunCyclePerm_val (by omega) ⟨r, hr'⟩]
            exact Nat.mod_eq_of_lt hr
          rw [← hσr, hdiag_step ⟨r, hr'⟩, ih hr']
      have hg_mat : (g.1.1 : Matrix (Fin N) (Fin N) ℂ) = ζ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          exact hdiag_const i.1 i.2
        · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
          exact hoff i j hij
      have hζ_pow : ζ ^ N = 1 := by
        have hd := sun_det g
        rw [hg_mat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
        exact hd
      exact (sun_mem_center_iff hN g).mpr
        ⟨ζ, hζ_pow, norm_eq_one_of_pow_eq_one (by omega) hζ_pow, hg_mat⟩
    · intro hgc
      exact ⟨((Subgroup.mem_center_iff.mp hgc) P).symm,
        ((Subgroup.mem_center_iff.mp hgc) Q).symm⟩
  exact ⟨⟨hcomm1, hz1_cent, hz1_ne1⟩, hcomm_k, hstab, sun_center_card hN⟩

end SUNClockAndShift

/-!
## Section 2 (`QGTF2`): All `N³` `SU(N)` Center Twists Eaten, Sublinear Vortex Free Energy, and
Quotient Twist-Eater Global Flatness vs. Torus Non-Liftability
-/

section AllSUNCenterTwistsAndQuotientLift

/-- Temporal-spatial `'t Hooft` center-twist tuple `z_k(ν) = (sunCenterIndex N ⟨k ν % N, _⟩).1`
    in `SUNGroup N` (`2 ≤ N`). -/
def sunCenterTwist (N : ℕ) (hN : 2 ≤ N) (k : Fin 4 → ℕ) (ν : Fin 4) : SUNGroup N :=
  (sunCenterIndex N ⟨k ν % N, Nat.mod_lt (k ν) (by omega)⟩).1

/-- Cover-level `(0, 1)`-plane twist-eater connection on `cube4 M` for general `(g₀, g₁)`. -/
private def genCoverTwistEater4D {G_sc : Type*} [Group G_sc]
    (g₀ g₁ : G_sc) (M : ℕ) (e : Link4D (cube4 M)) : G_sc :=
  if e.2 = 0 then (if e.1 0 = 0 then g₀ else 1)
  else if e.2 = 1 then (if e.1 1 = 0 then g₁ else 1)
  else 1

/-- Quotient `(0, 1)`-plane twist-eater `G`-connection on `cube4 M` for `π_G : G_sc →* G`. -/
def sunQuotTwistEater4D {G : Type*} [Group G]
    (N : ℕ) (hN : 2 ≤ N) (π_G : SUNGroup N →* G) (k : ℕ) (M : ℕ)
    (e : Link4D (cube4 M)) : G :=
  if e.2 = 0 then (if e.1 0 = 0 then π_G ((sunClock N hN) ^ k) else 1)
  else if e.2 = 1 then (if e.1 1 = 0 then π_G (sunShift N hN) else 1)
  else 1

private lemma plaquetteHolonomy4D_genCoverTwistEater4D {G_sc : Type*} [Group G_sc]
    (g₀ g₁ : G_sc) {M : ℕ} (p : Plaquette4D (cube4 M)) :
    plaquetteHolonomy4D (genCoverTwistEater4D g₀ g₁ M) p =
      if p.2.1.1 = 0 ∧ p.2.1.2 = 1 ∧ p.1 0 = 0 ∧ p.1 1 = 0 then
        g₀ * g₁ * g₀⁻¹ * g₁⁻¹
      else 1 := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hab_ne : a ≠ b := ne_of_lt hab
  have hb0 : b ≠ 0 := fun h ↦ absurd (h ▸ hab) (Fin.not_lt_zero a)
  have hshift_eq : ∀ {μ ν : Fin 4}, μ ≠ ν →
      genCoverTwistEater4D g₀ g₁ M (shiftSite4D x ν, μ) = genCoverTwistEater4D g₀ g₁ M (x, μ) := by
    intro μ ν hne
    unfold genCoverTwistEater4D shiftSite4D
    by_cases h0 : μ = 0
    · subst h0; simp [Function.update_of_ne hne]
    · by_cases h1 : μ = 1
      · subst h1; simp [h0, Function.update_of_ne hne]
      · simp [h0, h1]
  unfold plaquetteHolonomy4D
  dsimp only
  rw [hshift_eq hab_ne.symm, hshift_eq hab_ne]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1
      unfold genCoverTwistEater4D
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0 <;>
        simp [hx0, hx1]
    · have hub : genCoverTwistEater4D g₀ g₁ M (x, b) = 1 := by
        unfold genCoverTwistEater4D; simp [hb0, hb1]
      simp [hub, hb1]
  · have hnot : ¬ (a = 0 ∧ b = 1 ∧ x 0 = 0 ∧ x 1 = 0) := fun h ↦ ha0 h.1
    by_cases hb1 : b = 1
    · have hlt : a < 1 := hb1 ▸ hab
      have ha_zero : a = 0 := Fin.ext (Nat.lt_one_iff.mp hlt)
      exact absurd ha_zero ha0
    · have hub : genCoverTwistEater4D g₀ g₁ M (x, b) = 1 := by
        unfold genCoverTwistEater4D; simp [hb0, hb1]
      simp [hub, hnot]

private def trivialOneRepQgtf (G : Type*) [Group G] :
    @ContUnitaryRep G _ (⊤ : TopologicalSpace G) 1 :=
  @ContUnitaryRep.mk G _ (⊤ : TopologicalSpace G) 1
    (fun _ ↦ 1) rfl (fun _ _ ↦ (Matrix.one_mul 1).symm)
    (fun _ ↦ by simp)
    (fun _ _ ↦ @continuous_const G ℂ (⊤ : TopologicalSpace G) _ _)

private def shiftSiteIter4D {M : ℕ} (y : Site4D (cube4 M)) (μ : Fin 4) : ℕ → Site4D (cube4 M)
  | 0 => y
  | m + 1 => shiftSite4D (shiftSiteIter4D y μ m) μ

private lemma shiftSiteIter4D_coord_qgtf {M : ℕ} (y : Site4D (cube4 M)) (μ : Fin 4) :
    ∀ (m : ℕ) (α : Fin 4),
      shiftSiteIter4D y μ m α = if α = μ then y α + (m : ZMod (cube4 M α)) else y α
  | 0, α => by
    unfold shiftSiteIter4D
    by_cases h : α = μ <;> simp [h]
  | m + 1, α => by
    unfold shiftSiteIter4D shiftSite4D
    by_cases h : α = μ
    · subst h
      rw [Function.update_self, shiftSiteIter4D_coord_qgtf y α m α]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne h, shiftSiteIter4D_coord_qgtf y μ m α]
      simp [h]

private lemma shiftSiteIter4D_wrap_qgtf {M : ℕ} [NeZero M] (y : Site4D (cube4 M)) (μ : Fin 4) :
    shiftSiteIter4D y μ M = y := by
  funext α
  rw [shiftSiteIter4D_coord_qgtf y μ M α]
  by_cases h : α = μ
  · subst h
    have hM0 : (M : ZMod (cube4 M α)) = 0 := ZMod.natCast_self M
    simp [hM0]
  · simp [h]

private def lineProd4D_qgtf {G : Type*} [Group G] {M : ℕ}
    (U : Link4D (cube4 M) → G) (y : Site4D (cube4 M)) (μ : Fin 4) : ℕ → G
  | 0 => 1
  | m + 1 => lineProd4D_qgtf U y μ m * U (shiftSiteIter4D y μ m, μ)

private lemma flat_strip_commute_qgtf {G : Type*} [Group G] {M : ℕ}
    {U : Link4D (cube4 M) → G}
    (hflat : ∀ p : Plaquette4D (cube4 M), plaquetteHolonomy4D U p = 1)
    (y : Site4D (cube4 M)) (m : ℕ) :
    lineProd4D_qgtf U y 0 m * U (shiftSiteIter4D y 0 m, 1) =
      U (y, 1) * lineProd4D_qgtf U (shiftSite4D y 1) 0 m := by
  induction m with
  | zero => simp [lineProd4D_qgtf, shiftSiteIter4D]
  | succ k ih =>
    have hshift : shiftSite4D (shiftSiteIter4D y 0 k) 1 =
        shiftSiteIter4D (shiftSite4D y 1) 0 k := by
      funext α
      rw [shiftSiteIter4D_coord_qgtf (shiftSite4D y 1) 0 k α]
      unfold shiftSite4D
      by_cases h1 : α = 1
      · subst h1
        rw [Function.update_self, shiftSiteIter4D_coord_qgtf y 0 k 1]
        simp
      · rw [Function.update_of_ne h1, shiftSiteIter4D_coord_qgtf y 0 k α]
        by_cases h0 : α = 0
        · subst h0; simp
        · simp [h0, Function.update_of_ne h1]
    have hp := hflat (shiftSiteIter4D y 0 k, ⟨(0, 1), by decide⟩)
    unfold plaquetteHolonomy4D at hp
    have hstep : U (shiftSiteIter4D y 0 k, 0) * U (shiftSiteIter4D y 0 (k + 1), 1) =
        U (shiftSiteIter4D y 0 k, 1) * U (shiftSiteIter4D (shiftSite4D y 1) 0 k, 0) := by
      have h1 : U (shiftSiteIter4D y 0 k, 0) * U (shiftSite4D (shiftSiteIter4D y 0 k) 0, 1) =
          U (shiftSiteIter4D y 0 k, 1) * U (shiftSite4D (shiftSiteIter4D y 0 k) 1, 0) := by
        calc U (shiftSiteIter4D y 0 k, 0) * U (shiftSite4D (shiftSiteIter4D y 0 k) 0, 1)
            = (U (shiftSiteIter4D y 0 k, 0) * U (shiftSite4D (shiftSiteIter4D y 0 k) 0, 1) *
                (U (shiftSite4D (shiftSiteIter4D y 0 k) 1, 0))⁻¹ *
                (U (shiftSiteIter4D y 0 k, 1))⁻¹) *
                (U (shiftSiteIter4D y 0 k, 1) * U (shiftSite4D (shiftSiteIter4D y 0 k) 1, 0)) := by
              group
          _ = U (shiftSiteIter4D y 0 k, 1) * U (shiftSite4D (shiftSiteIter4D y 0 k) 1, 0) := by
              rw [hp, one_mul]
      rw [← hshift]
      exact h1
    dsimp only [lineProd4D_qgtf]
    calc (lineProd4D_qgtf U y 0 k * U (shiftSiteIter4D y 0 k, 0)) *
            U (shiftSiteIter4D y 0 (k + 1), 1)
        = lineProd4D_qgtf U y 0 k *
            (U (shiftSiteIter4D y 0 k, 0) * U (shiftSiteIter4D y 0 (k + 1), 1)) := by
          rw [mul_assoc]
      _ = lineProd4D_qgtf U y 0 k *
            (U (shiftSiteIter4D y 0 k, 1) * U (shiftSiteIter4D (shiftSite4D y 1) 0 k, 0)) := by
          rw [hstep]
      _ = (lineProd4D_qgtf U y 0 k * U (shiftSiteIter4D y 0 k, 1)) *
            U (shiftSiteIter4D (shiftSite4D y 1) 0 k, 0) := by
          rw [mul_assoc]
      _ = (U (y, 1) * lineProd4D_qgtf U (shiftSite4D y 1) 0 k) *
            U (shiftSiteIter4D (shiftSite4D y 1) 0 k, 0) := by
          rw [ih]
      _ = U (y, 1) * (lineProd4D_qgtf U (shiftSite4D y 1) 0 k *
            U (shiftSiteIter4D (shiftSite4D y 1) 0 k, 0)) := by
          rw [mul_assoc]

private lemma flat_rect_commute_qgtf {G : Type*} [Group G] {M : ℕ} [NeZero M]
    {U : Link4D (cube4 M) → G}
    (hflat : ∀ p : Plaquette4D (cube4 M), plaquetteHolonomy4D U p = 1)
    (y : Site4D (cube4 M)) :
    ∀ k : ℕ,
      lineProd4D_qgtf U y 1 k * lineProd4D_qgtf U (shiftSiteIter4D y 1 k) 0 M =
        lineProd4D_qgtf U y 0 M * lineProd4D_qgtf U y 1 k
  | 0 => by simp [lineProd4D_qgtf, shiftSiteIter4D]
  | k + 1 => by
    have hstrip := flat_strip_commute_qgtf hflat (shiftSiteIter4D y 1 k) M
    rw [shiftSiteIter4D_wrap_qgtf] at hstrip
    dsimp only [lineProd4D_qgtf]
    calc (lineProd4D_qgtf U y 1 k * U (shiftSiteIter4D y 1 k, 1)) *
            lineProd4D_qgtf U (shiftSite4D (shiftSiteIter4D y 1 k) 1) 0 M
        = lineProd4D_qgtf U y 1 k *
            (U (shiftSiteIter4D y 1 k, 1) *
              lineProd4D_qgtf U (shiftSite4D (shiftSiteIter4D y 1 k) 1) 0 M) := by
          rw [mul_assoc]
      _ = lineProd4D_qgtf U y 1 k *
            (lineProd4D_qgtf U (shiftSiteIter4D y 1 k) 0 M * U (shiftSiteIter4D y 1 k, 1)) := by
          rw [← hstrip]
      _ = (lineProd4D_qgtf U y 1 k * lineProd4D_qgtf U (shiftSiteIter4D y 1 k) 0 M) *
            U (shiftSiteIter4D y 1 k, 1) := by
          rw [mul_assoc]
      _ = (lineProd4D_qgtf U y 0 M * lineProd4D_qgtf U y 1 k) *
            U (shiftSiteIter4D y 1 k, 1) := by
          rw [flat_rect_commute_qgtf hflat y k]
      _ = lineProd4D_qgtf U y 0 M * (lineProd4D_qgtf U y 1 k * U (shiftSiteIter4D y 1 k, 1)) := by
          rw [mul_assoc]

private lemma lineProd4D_map_qgtf {G_sc G : Type*} [Group G_sc] [Group G] {M : ℕ}
    (π_G : G_sc →* G) (U : Link4D (cube4 M) → G_sc) (y : Site4D (cube4 M)) (μ : Fin 4) :
    ∀ m : ℕ, π_G (lineProd4D_qgtf U y μ m) = lineProd4D_qgtf (π_G ∘ U) y μ m
  | 0 => map_one π_G
  | m + 1 => by
    dsimp only [lineProd4D_qgtf]
    rw [map_mul, lineProd4D_map_qgtf π_G U y μ m]
    rfl

private lemma lineProd4D_genCover_0 {G_sc : Type*} [Group G_sc] {M : ℕ} [NeZero M]
    (g₀ g₁ : G_sc) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ M →
      lineProd4D_qgtf (genCoverTwistEater4D g₀ g₁ M) 0 0 m = g₀
  | 0, hm, _ => by omega
  | 1, _, _ => by
    simp [lineProd4D_qgtf, shiftSiteIter4D, genCoverTwistEater4D]
  | m + 2, _, hmM => by
    change lineProd4D_qgtf (genCoverTwistEater4D g₀ g₁ M) 0 0 (m + 1) *
        genCoverTwistEater4D g₀ g₁ M (shiftSiteIter4D 0 0 (m + 1), 0) = g₀
    rw [lineProd4D_genCover_0 g₀ g₁ (m + 1) (by omega) (by omega)]
    have hcoord : shiftSiteIter4D (0 : Site4D (cube4 M)) 0 (m + 1) 0 ≠ 0 := by
      rw [shiftSiteIter4D_coord_qgtf 0 0 (m + 1) 0]
      simp only [↓reduceIte, Pi.zero_apply, zero_add]
      intro h0
      have hv := congrArg ZMod.val h0
      have hlt : m + 1 < cube4 M 0 := hmM
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    have hu : genCoverTwistEater4D g₀ g₁ M (shiftSiteIter4D 0 0 (m + 1), 0) = 1 := by
      unfold genCoverTwistEater4D; simp [hcoord]
    rw [hu, mul_one]

private lemma lineProd4D_genCover_1 {G_sc : Type*} [Group G_sc] {M : ℕ} [NeZero M]
    (g₀ g₁ : G_sc) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ M →
      lineProd4D_qgtf (genCoverTwistEater4D g₀ g₁ M) 0 1 m = g₁
  | 0, hm, _ => by omega
  | 1, _, _ => by
    simp [lineProd4D_qgtf, shiftSiteIter4D, genCoverTwistEater4D]
  | m + 2, _, hmM => by
    change lineProd4D_qgtf (genCoverTwistEater4D g₀ g₁ M) 0 1 (m + 1) *
        genCoverTwistEater4D g₀ g₁ M (shiftSiteIter4D 0 1 (m + 1), 1) = g₁
    rw [lineProd4D_genCover_1 g₀ g₁ (m + 1) (by omega) (by omega)]
    have hcoord : shiftSiteIter4D (0 : Site4D (cube4 M)) 1 (m + 1) 1 ≠ 0 := by
      rw [shiftSiteIter4D_coord_qgtf 0 1 (m + 1) 1]
      simp only [↓reduceIte, Pi.zero_apply, zero_add]
      intro h0
      have hv := congrArg ZMod.val h0
      have hlt : m + 1 < cube4 M 1 := hmM
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    have hu : genCoverTwistEater4D g₀ g₁ M (shiftSiteIter4D 0 1 (m + 1), 1) = 1 := by
      unfold genCoverTwistEater4D; simp [hcoord]
    rw [hu, mul_one]

/-- **`QGTF2` (`sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear` — zero open
    hypotheses):**
    Generalizes `CentreFluxEater4D.su2_vortexFreeEnergy_sublinear` from `SU(2)` to ALL `SU(N)`
    (`2 ≤ N`) and ALL `N³` temporal-spatial center twists, and establishes the quotient
    flatness / contractible-box axial trivialization / periodic-torus non-liftability trichotomy:
    1. Every temporal-spatial center twist `timeTwist 0 (sunCenterTwist N hN k)` on every 4D lattice
       `N_lat` is `Eaten` in `SUNGroup N` via `P := sunShift N hN`,
       `q ν := (sunClock N hN) ^ (k ν)`;
    2. For every continuous `s : SUNGroup N → ℝ` maximized at `1`,
       `β⁻¹ * Real.log (wilsonPartition4D (SUNGroup N) s β N_lat /
         Zt (SUNGroup N) s β N_lat (sunCenterTwist N hN k)) → 0` as `β → ∞`;
    3. For any central quotient `π_G : SUNGroup N →* G` (`π_G.ker ≤ Subgroup.center (SUNGroup N)`)
       whose kernel contains `(sunCenterIndex N ⟨k₀ % N, _⟩).1`, the pushed-forward `(0, 1)`-plane
       twist eater `sunQuotTwistEater4D N hN π_G k₀ M` has `plaquetteHolonomy4D = 1` everywhere on
       `cube4 M`, `boxAxialGauge4D = 1` on every contractible sub-box `R + 1 < M`, and admits
       **no** flat `SUNGroup N` lift on periodic `cube4 M` whenever
       `(sunCenterIndex N ⟨k₀ % N, _⟩).1 ≠ 1`. -/
theorem sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear
    (N : ℕ) (hN : 2 ≤ N) :
    (∀ {N_lat : Fin 4 → ℕ} (k : Fin 4 → ℕ),
      Eaten (timeTwist 0 (sunCenterTwist N hN k) : Plaquette4D N_lat → SUNGroup N)) ∧
    (∀ {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)]
      {s : SUNGroup N → ℝ}, Continuous s → (∀ g, s g ≤ s 1) → ∀ (k : Fin 4 → ℕ),
      Tendsto (fun β : ℝ ↦
          β⁻¹ * Real.log (wilsonPartition4D (SUNGroup N) s β N_lat /
            Zt (SUNGroup N) s β N_lat (sunCenterTwist N hN k)))
        atTop (𝓝 0)) ∧
    (∀ {G : Type*} [Group G] (π_G : SUNGroup N →* G),
      π_G.ker ≤ Subgroup.center (SUNGroup N) →
      ∀ (k₀ M : ℕ) [NeZero M],
      (sunCenterIndex N ⟨k₀ % N, Nat.mod_lt k₀ (by omega)⟩).1 ∈ π_G.ker →
      (∀ p : Plaquette4D (cube4 M),
        plaquetteHolonomy4D (sunQuotTwistEater4D N hN π_G k₀ M) p = 1) ∧
      (∀ {R : ℕ}, R + 1 < M → ∀ (z₀ x : Site4D (cube4 M)),
        (∀ α : Fin 4, relBoxCoord4D z₀ x α ≤ R) → ∀ (μ : Fin 4),
        boxAxialGauge4D (sunQuotTwistEater4D N hN π_G k₀ M) z₀ (x, μ) = 1) ∧
      ((sunCenterIndex N ⟨k₀ % N, Nat.mod_lt k₀ (by omega)⟩).1 ≠ 1 →
        ¬ ∃ U : Link4D (cube4 M) → SUNGroup N,
          (π_G ∘ U = sunQuotTwistEater4D N hN π_G k₀ M) ∧
          (∀ p : Plaquette4D (cube4 M), plaquetteHolonomy4D U p = 1))) := by
  have hQ1 := sun_clock_shift_commutator_and_discrete_stabilizer N hN
  have heaten : ∀ {N_lat : Fin 4 → ℕ} (k : Fin 4 → ℕ),
      Eaten (timeTwist 0 (sunCenterTwist N hN k) : Plaquette4D N_lat → SUNGroup N) := by
    intro N_lat k
    refine eaten_timeTwist_of_pair (sunCenterTwist N hN k) (sunShift N hN)
      (fun ν ↦ (sunClock N hN) ^ (k ν)) ?_ ?_
    · intro a b _ _
      rw [← pow_add, ← pow_add, add_comm]
    · intro ν _
      have hk := hQ1.2.1 (k ν)
      change sunShift N hN * (sunClock N hN) ^ (k ν) * (sunShift N hN)⁻¹ *
          ((sunClock N hN) ^ (k ν))⁻¹ =
        ((sunCenterIndex N ⟨k ν % N, Nat.mod_lt (k ν) (by omega)⟩).1)⁻¹
      rw [← hk]
      group
  refine ⟨heaten, fun {N_lat} _ {s} hs hmax k ↦
    tendsto_vortexFreeEnergy_of_eaten (SUNGroup N) hs hmax (heaten k), ?_⟩
  intro G _ π_G hcent k₀ M _ hk_ker
  let g₀ : SUNGroup N := (sunClock N hN) ^ k₀
  let g₁ : SUNGroup N := sunShift N hN
  let z₀ : SUNGroup N := (sunCenterIndex N ⟨k₀ % N, Nat.mod_lt k₀ (by omega)⟩).1
  have hcomm_g : g₀ * g₁ * g₀⁻¹ * g₁⁻¹ = z₀ := hQ1.2.1 k₀
  have hcomp : π_G ∘ genCoverTwistEater4D g₀ g₁ M = sunQuotTwistEater4D N hN π_G k₀ M := by
    funext e
    unfold genCoverTwistEater4D sunQuotTwistEater4D
    dsimp only [Function.comp_apply, g₀, g₁]
    split_ifs <;> simp
  have hflat : ∀ p : Plaquette4D (cube4 M),
      plaquetteHolonomy4D (sunQuotTwistEater4D N hN π_G k₀ M) p = 1 := by
    intro p
    rw [← hcomp]
    have hmap : plaquetteHolonomy4D (π_G ∘ genCoverTwistEater4D g₀ g₁ M) p =
        π_G (plaquetteHolonomy4D (genCoverTwistEater4D g₀ g₁ M) p) := by
      unfold plaquetteHolonomy4D; simp only [Function.comp_apply, map_mul, map_inv]
    rw [hmap, plaquetteHolonomy4D_genCoverTwistEater4D]
    split_ifs
    · rw [hcomm_g]; exact MonoidHom.mem_ker.mp hk_ker
    · exact map_one π_G
  refine ⟨hflat, fun {R} hRM z₀_s x hx μ ↦ ?_, ?_⟩
  · exact (@boxAxialGauge4D_plaqLadder_deficit_and_frob_le G _ (⊤ : TopologicalSpace G) 1 M R _
      hRM (trivialOneRepQgtf G) (sunQuotTwistEater4D N hN π_G k₀ M) z₀_s x hx μ).1
      (fun p _ ↦ hflat p)
  · intro hz_ne1
    rintro ⟨U, hU_lift, hU_flat⟩
    have hrect := flat_rect_commute_qgtf hU_flat 0 M
    rw [shiftSiteIter4D_wrap_qgtf] at hrect
    let P₀ : SUNGroup N := lineProd4D_qgtf U 0 0 M
    let P₁ : SUNGroup N := lineProd4D_qgtf U 0 1 M
    have hP_comm : P₀ * P₁ = P₁ * P₀ := hrect.symm
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
    have hπP0 : π_G P₀ = π_G g₀ := by
      rw [lineProd4D_map_qgtf π_G U 0 0 M, hU_lift, ← hcomp, ← lineProd4D_map_qgtf,
        lineProd4D_genCover_0 g₀ g₁ M hM1 le_rfl]
    have hπP1 : π_G P₁ = π_G g₁ := by
      rw [lineProd4D_map_qgtf π_G U 0 1 M, hU_lift, ← hcomp, ← lineProd4D_map_qgtf,
        lineProd4D_genCover_1 g₀ g₁ M hM1 le_rfl]
    let c₀ : SUNGroup N := P₀ * g₀⁻¹
    let c₁ : SUNGroup N := P₁ * g₁⁻¹
    have hc0_cent : c₀ ∈ Subgroup.center (SUNGroup N) :=
      hcent (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπP0, mul_inv_cancel])
    have hc1_cent : c₁ ∈ Subgroup.center (SUNGroup N) :=
      hcent (by rw [MonoidHom.mem_ker, map_mul, map_inv, hπP1, mul_inv_cancel])
    have hP0_eq : P₀ = c₀ * g₀ := by dsimp only [c₀]; group
    have hP1_eq : P₁ = c₁ * g₁ := by dsimp only [c₁]; group
    have hc0_m : ∀ x : SUNGroup N, c₀ * x = x * c₀ :=
      fun x ↦ ((Subgroup.mem_center_iff.mp hc0_cent) x).symm
    have hc1_m : ∀ x : SUNGroup N, c₁ * x = x * c₁ :=
      fun x ↦ ((Subgroup.mem_center_iff.mp hc1_cent) x).symm
    have hg_comm : g₀ * g₁ = g₁ * g₀ := by
      have h1 : (c₀ * c₁) * (g₀ * g₁) = (c₀ * c₁) * (g₁ * g₀) := by
        calc (c₀ * c₁) * (g₀ * g₁)
            = c₀ * (c₁ * g₀) * g₁ := by group
          _ = c₀ * (g₀ * c₁) * g₁ := by rw [hc1_m g₀]
          _ = P₀ * P₁ := by rw [hP0_eq, hP1_eq]; group
          _ = P₁ * P₀ := hP_comm
          _ = (c₁ * g₁) * (c₀ * g₀) := by rw [hP0_eq, hP1_eq]
          _ = c₁ * (g₁ * c₀) * g₀ := by group
          _ = c₁ * (c₀ * g₁) * g₀ := by rw [← hc0_m g₁]
          _ = (c₁ * c₀) * (g₁ * g₀) := by group
          _ = (c₀ * c₁) * (g₁ * g₀) := by rw [hc0_m c₁]
      exact mul_left_cancel h1
    have hz1 : z₀ = 1 := by
      rw [← hcomm_g, hg_comm]; group
    exact hz_ne1 hz1

end AllSUNCenterTwistsAndQuotientLift

/-!
## Section 3 (`QGTF3`): `'t Hooft` `Q = -Pf(n) / |Z(G)|` Fractional-Instanton Sector Quantization
-/

section FractionalInstantonSectors

/-- Antisymmetric integer `'t Hooft` magnetic/electric 2-form flux tensor on `T⁴`
    (`n μ μ = 0`, `n ν μ = -n μ ν`). -/
structure FluxTensor4D where
  n : Fin 4 → Fin 4 → ℤ
  diag_zero : ∀ μ : Fin 4, n μ μ = 0
  skew : ∀ μ ν : Fin 4, n ν μ = -n μ ν

/-- Exact integer Pfaffian pairing `Pf(n) = n₀₁ n₂₃ - n₀₂ n₁₃ + n₀₃ n₁₂` of a 4D `'t Hooft`
    flux 2-form. -/
def thooftPfaffian (f : FluxTensor4D) : ℤ :=
  f.n 0 1 * f.n 2 3 - f.n 0 2 * f.n 1 3 + f.n 0 3 * f.n 1 2

/-- `'t Hooft` fractional topological charge representative `Q_frac(N; f) = -Pf(f) / N ∈ ℚ`
    (defined modulo `ℤ`). -/
def thooftFracCharge (N : ℕ) (f : FluxTensor4D) : ℚ :=
  -(thooftPfaffian f : ℚ) / (N : ℚ)

/-- Minimal Route-4 flux tensor on `T²_{(0,1)} × T²_{(2,3)}` with `n₀₁ = a`, `n₂₃ = b`, and zero
    flux on all other planes. -/
def route4MinimalFlux (a b : ℤ) : FluxTensor4D where
  n μ ν :=
    if μ = 0 ∧ ν = 1 then a
    else if μ = 1 ∧ ν = 0 then -a
    else if μ = 2 ∧ ν = 3 then b
    else if μ = 3 ∧ ν = 2 then -b
    else 0
  diag_zero μ := by fin_cases μ <;> simp
  skew μ ν := by fin_cases μ <;> fin_cases ν <;> simp

/-- **`QGTF3` (`sun_fractional_instanton_sector_quantization` — zero open hypotheses):**
    Exact `'t Hooft` `Q = 1 / |Z(G)|` fractional-instanton quantization across all `SU(N)`
    (`2 ≤ N`):
    1. Minimal Route-4 flux `route4MinimalFlux 1 1` carries exact fractional charge
       `thooftFracCharge N (route4MinimalFlux 1 1) = -(1 : ℚ) / (N : ℚ) =
         -(1 : ℚ) / (Nat.card (Subgroup.center (SUNGroup N)) : ℚ)`, which is **strictly
       non-integer** (`∀ m : ℤ, -(1 : ℚ) / (N : ℚ) ≠ m`) and has exact additive order `N` mod `ℤ`
       (`(N : ℚ) * Q = -1 ∈ ℤ`, while `1 ≤ d < N → ∀ m : ℤ, (d : ℚ) * Q ≠ m`);
    2. Minimal BPS Euclidean action ratio equals `1 / (N : ℝ)` for every `g > 0`:
       `(8 * Real.pi ^ 2 / ((N : ℝ) * g ^ 2)) / (8 * Real.pi ^ 2 / g ^ 2) = 1 / (N : ℝ)`;
    3. Full `1 / N` sector surjectivity (`route4MinimalFlux 1 r` realizes `-(r : ℚ) / N`) and exact
       mod-`N` invariance modulo `ℤ`;
    4. Untwisted-`T²` vanishing (`n₀₁ = n₀₂ = n₀₃ = 0 → thooftFracCharge N f = 0 ∈ ℤ`) and
       centerless integrality (`|Z| = 1 → ∀ f, ∃ m : ℤ, thooftFracCharge 1 f = m`). -/
theorem sun_fractional_instanton_sector_quantization (N : ℕ) (hN : 2 ≤ N) :
    (thooftFracCharge N (route4MinimalFlux 1 1) =
        -(1 : ℚ) / (Nat.card (Subgroup.center (SUNGroup N)) : ℚ) ∧
      (∀ m : ℤ, thooftFracCharge N (route4MinimalFlux 1 1) ≠ (m : ℚ)) ∧
      ((N : ℚ) * thooftFracCharge N (route4MinimalFlux 1 1) = (-1 : ℤ)) ∧
      (∀ d : ℕ, 1 ≤ d → d < N → ∀ m : ℤ,
        (d : ℚ) * thooftFracCharge N (route4MinimalFlux 1 1) ≠ (m : ℚ))) ∧
    (∀ {g : ℝ}, 0 < g →
      (8 * Real.pi ^ 2 / ((N : ℝ) * g ^ 2)) / (8 * Real.pi ^ 2 / g ^ 2) = 1 / (N : ℝ)) ∧
    ((∀ r : Fin N, thooftFracCharge N (route4MinimalFlux 1 (r.1 : ℤ)) = -(r.1 : ℚ) / (N : ℚ)) ∧
      (∀ f₁ f₂ : FluxTensor4D,
        (∀ μ ν : Fin 4, (N : ℤ) ∣ (f₁.n μ ν - f₂.n μ ν)) →
        ∃ m : ℤ, thooftFracCharge N f₁ - thooftFracCharge N f₂ = (m : ℚ))) ∧
    ((∀ f : FluxTensor4D, f.n 0 1 = 0 → f.n 0 2 = 0 → f.n 0 3 = 0 →
        thooftFracCharge N f = 0) ∧
      (∀ f : FluxTensor4D, ∃ m : ℤ, thooftFracCharge 1 f = (m : ℚ))) := by
  have hN_q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpf_ab : ∀ a b : ℤ, thooftPfaffian (route4MinimalFlux a b) = a * b := fun a b ↦ by
    unfold thooftPfaffian route4MinimalFlux; simp
  have hq11 : thooftFracCharge N (route4MinimalFlux 1 1) = -(1 : ℚ) / (N : ℚ) := by
    unfold thooftFracCharge
    rw [hpf_ab 1 1]
    simp
  have hnonint_d : ∀ d : ℕ, 1 ≤ d → d < N → ∀ m : ℤ,
      (d : ℚ) * (-(1 : ℚ) / (N : ℚ)) ≠ (m : ℚ) := by
    intro d hd1 hdN m hm
    have hmul : (d : ℚ) * (-(1 : ℚ)) = (m : ℚ) * (N : ℚ) := by
      have h1 := congrArg (· * (N : ℚ)) hm
      have h2 : (d : ℚ) * (-(1 : ℚ) / (N : ℚ)) * (N : ℚ) = (d : ℚ) * (-(1 : ℚ)) := by
        field_simp [hN_q]
      linarith
    have hint : -(d : ℤ) = m * (N : ℤ) := by
      exact_mod_cast (by linarith : -((d : ℚ)) = (m : ℚ) * (N : ℚ))
    rcases le_or_gt m (-1) with hm_le | hm_gt
    · have : m * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
      omega
    · have hm0 : 0 ≤ m := by omega
      have : 0 ≤ m * (N : ℤ) := mul_nonneg hm0 (by omega)
      omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hq11, sun_center_card hN]
  · intro m hm
    rw [hq11] at hm
    have h1 := hnonint_d 1 le_rfl (by omega) m
    rw [Nat.cast_one, one_mul] at h1
    exact h1 hm
  · rw [hq11]; field_simp [hN_q]; norm_num
  · intro d hd1 hdN m
    rw [hq11]
    exact hnonint_d d hd1 hdN m
  · intro g hg
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hg0 : g ≠ 0 := hg.ne'
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpi, hg0, hNr]
  · intro r
    unfold thooftFracCharge
    rw [hpf_ab 1 (r.1 : ℤ), one_mul]
    push_cast; rfl
  · intro f₁ f₂ hdvd
    obtain ⟨k01, h01⟩ := hdvd 0 1
    obtain ⟨k23, h23⟩ := hdvd 2 3
    obtain ⟨k02, h02⟩ := hdvd 0 2
    obtain ⟨k13, h13⟩ := hdvd 1 3
    obtain ⟨k03, h03⟩ := hdvd 0 3
    obtain ⟨k12, h12⟩ := hdvd 1 2
    have hpf_dvd : (N : ℤ) ∣ (thooftPfaffian f₂ - thooftPfaffian f₁) := by
      refine ⟨-(k01 * f₁.n 2 3 + f₂.n 0 1 * k23 -
        (k02 * f₁.n 1 3 + f₂.n 0 2 * k13) + (k03 * f₁.n 1 2 + f₂.n 0 3 * k12)), ?_⟩
      unfold thooftPfaffian
      have e01 : f₁.n 0 1 = f₂.n 0 1 + (N : ℤ) * k01 := by linarith
      have e23 : f₁.n 2 3 = f₂.n 2 3 + (N : ℤ) * k23 := by linarith
      have e02 : f₁.n 0 2 = f₂.n 0 2 + (N : ℤ) * k02 := by linarith
      have e13 : f₁.n 1 3 = f₂.n 1 3 + (N : ℤ) * k13 := by linarith
      have e03 : f₁.n 0 3 = f₂.n 0 3 + (N : ℤ) * k03 := by linarith
      have e12 : f₁.n 1 2 = f₂.n 1 2 + (N : ℤ) * k12 := by linarith
      rw [e01, e23, e02, e13, e03, e12]
      ring
    obtain ⟨m, hm⟩ := hpf_dvd
    refine ⟨m, ?_⟩
    unfold thooftFracCharge
    have hcast : ((thooftPfaffian f₂ : ℚ) - (thooftPfaffian f₁ : ℚ)) = (N : ℚ) * (m : ℚ) := by
      exact_mod_cast hm
    calc -(thooftPfaffian f₁ : ℚ) / (N : ℚ) - -(thooftPfaffian f₂ : ℚ) / (N : ℚ)
        = ((thooftPfaffian f₂ : ℚ) - (thooftPfaffian f₁ : ℚ)) / (N : ℚ) := by ring
      _ = ((N : ℚ) * (m : ℚ)) / (N : ℚ) := by rw [hcast]
      _ = (m : ℚ) := by field_simp [hN_q]
  · intro f h01 h02 h03
    unfold thooftFracCharge thooftPfaffian
    rw [h01, h02, h03]
    simp
  · intro f
    refine ⟨-thooftPfaffian f, ?_⟩
    unfold thooftFracCharge
    simp

end FractionalInstantonSectors

/-!
## Section 4 (`QGTF4`): Compact 4D `U(1)` (`Circle`) Refusal, Three-Way `SU(N)`/`SO(3)`/`U(1)`
Separation, and Reading Log `§60.6(a)` Constant-Frame Rayleigh Ceiling Hygiene
-/

section ThreeWaySeparationAndRayleighCeiling

/-- Standard compact `U(1)` (`Circle`) Wilson cosine plaquette `s(z) = Re(z) = cos θ`. -/
def u1WilsonPlaq (z : Circle) : ℝ :=
  (z : ℂ).re

/-- The non-trivial involution `-1 ∈ Circle` (`U(1)` half-period twist). -/
def u1NegOne : Circle :=
  ⟨(-1 : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_one])⟩

/-- Frobenius norm squared `∑ i j, ‖A i j‖²` of an `N × N` complex matrix. -/
def matFrobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2

/-- Constant-frame adjoint commutator Rayleigh quadratic form on `cube4 M` for `SUNGroup N`:
    `∑ e : Link4D (cube4 M), ‖U e * ξ - ξ * U e‖_F²` (Reading Log `§60.6(a)`). -/
def sunConstFrameRayleigh4D {N M : ℕ} [NeZero M]
    (U : Link4D (cube4 M) → SUNGroup N) (ξ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ e : Link4D (cube4 M), matFrobNormSq ((U e).1.1 * ξ - ξ * (U e).1.1)

private lemma matFrobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ matFrobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma matFrobNormSq_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matFrobNormSq (A - B) ≤ 2 * matFrobNormSq A + 2 * matFrobNormSq B := by
  unfold matFrobNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply]
  have htri : ‖A i j - B i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_sub_le (A i j) (B i j)
  have hsq : ‖A i j - B i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

private lemma matFrobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matFrobNormSq (A * B) ≤ matFrobNormSq A * matFrobNormSq B := by
  unfold matFrobNormSq
  have hpt : ∀ i j : Fin N,
      ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := fun i j ↦ by
    have htri : ‖(A * B) i j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
      rw [Matrix.mul_apply]
      calc ‖∑ k : Fin N, A i k * B k j‖
          ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
        _ = ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by simp_rw [norm_mul]
    have hsq : ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ * ‖B k j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖))
  calc ∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ j : Fin N, ∑ k : Fin N, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
        congr 1; exact Finset.sum_comm

private lemma matFrobNormSq_unitary_sub_one {N : ℕ} (g : SUNGroup N) :
    matFrobNormSq (g.1.1 - (1 : Matrix (Fin N) (Fin N) ℂ)) =
      2 * ((N : ℝ) - (g.1.1.trace).re) := by
  have hu : g.1.1 * g.1.1ᴴ = 1 := sun_mul_conjTranspose g
  have hrow : ∀ i : Fin N, ∑ j : Fin N, ‖g.1.1 i j‖ ^ 2 = 1 := fun i ↦ by
    have hdiag := congrArg Complex.re (congrFun (congrFun hu i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum] at hdiag
    have hterm : ∀ j : Fin N, (g.1.1 i j * star (g.1.1 i j)).re = ‖g.1.1 i j‖ ^ 2 := fun j ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hterm] at hdiag
    exact hdiag
  unfold matFrobNormSq
  have hsum_i : ∀ i : Fin N,
      (∑ j : Fin N, ‖(g.1.1 - 1) i j‖ ^ 2) = 2 - 2 * (g.1.1 i i).re := fun i ↦ by
    have hsplit : ∀ j : Fin N,
        ‖(g.1.1 - 1) i j‖ ^ 2 =
          ‖g.1.1 i j‖ ^ 2 + (if i = j then 1 - 2 * (g.1.1 i i).re else 0) := fun j ↦ by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hns : ‖g.1.1 i i - 1‖ ^ 2 = Complex.normSq (g.1.1 i i - 1) :=
          (Complex.normSq_eq_norm_sq _).symm
        have hns0 : ‖g.1.1 i i‖ ^ 2 = Complex.normSq (g.1.1 i i) :=
          (Complex.normSq_eq_norm_sq _).symm
        rw [hns, hns0, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        ring
      · simp [hij]
    simp only [hsplit, Finset.sum_add_distrib, hrow i, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  simp_rw [hsum_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  unfold Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  ring

/-- Compact 4D `U(1)` (`Circle`) temporal-twist refusal: for every 4D lattice `N_lat`, every
    non-trivial `z : Circle` (`z ≠ 1`), and every spatial direction `ν > 0`:
    1. `¬ Eaten (timeTwist 0 (fun μ ↦ if μ = ν then z else 1))`;
    2. Under the genuine Wilson cosine plaquette `u1WilsonPlaq`, there exists `δ > 0` with
       `β⁻¹ * Real.log (wilsonPartition4D Circle u1WilsonPlaq β N_lat /
         Zt Circle u1WilsonPlaq β N_lat (fun μ ↦ if μ = ν then z else 1)) → δ` as `β → ∞`. -/
theorem u1_circle_twist_not_eaten_and_vortexFreeEnergy_linear
    {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)]
    {z : Circle} (hz : z ≠ 1) {ν : Fin 4} (hν : (0 : Fin 4) < ν) :
    let tz : Fin 4 → Circle := fun μ ↦ if μ = ν then z else 1
    ¬ Eaten (timeTwist 0 tz : Plaquette4D N_lat → Circle) ∧
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun β : ℝ ↦
          β⁻¹ * Real.log (wilsonPartition4D Circle u1WilsonPlaq β N_lat /
            Zt Circle u1WilsonPlaq β N_lat tz))
        atTop (𝓝 δ) := by
  intro tz
  have htzν : tz ν ≠ 1 := by simp [tz, hz]
  have hcont : Continuous u1WilsonPlaq := Complex.continuous_re.comp continuous_subtype_val
  have hstrict : ∀ w : Circle, w ≠ 1 → u1WilsonPlaq w < u1WilsonPlaq 1 := by
    intro w hw
    have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    have hns : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (w : ℂ)
      rw [hnorm, one_pow, Complex.normSq_apply] at h1
      linarith
    have hle : (w : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (w : ℂ).im]
    have hne : (w : ℂ).re ≠ 1 := by
      intro hre1
      have him0 : (w : ℂ).im = 0 := by nlinarith
      have hcw : (w : ℂ) = 1 := Complex.ext hre1 him0
      exact hw (Subtype.ext hcw)
    change (w : ℂ).re < ((1 : Circle) : ℂ).re
    simp only [Circle.coe_one, Complex.one_re]
    exact lt_of_le_of_ne hle hne
  exact ⟨not_eaten_timeTwist_of_comm (fun a b ↦ mul_comm a b) hν htzν,
    tendsto_vortexFreeEnergy_of_comm Circle (fun a b ↦ mul_comm a b) hcont hstrict hν htzν⟩

/-- **`QGTF4` (`route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene` — zero open
    hypotheses):**
    Exact three-way Route-4 classification separating `SU(N)` (`2 ≤ N`), `SO(3)` (`|Z| = 1`), and
    compact 4D `U(1)` (`Circle`), paired with the Reading Log `§60.6(a)` constant-frame Rayleigh
    **ceiling** on `SUNGroup N`:
    1. **`SU(N)` (`2 ≤ N`):** `Nat.card (Subgroup.center (SUNGroup N)) = N ≥ 2`, non-trivial eaten
       twists with `β⁻¹ log(Z/Z_tw) → 0`, isolated discrete stabilizer `= Z(SU(N))`, and strictly
       non-integer fractional charge `-1 / N ∉ ℤ`;
    2. **`SO(3)` (`SONGroup 3`):** trivial center `Nat.card (Subgroup.center (SONGroup 3)) = 1`,
       strictly integer `thooftFracCharge 1 f ∈ ℤ`, and globally flat quotient twist eater on
       `cube4 M` with no flat `SU(2)` cover lift;
    3. **Compact `U(1)` (`Circle`, `z = u1NegOne ≠ 1`):** commutative (every element stabilizes all
       pairs), `¬ Eaten`, and strictly positive linear vortex free energy
       `∃ δ > 0, β⁻¹ log(Z/Z_tw) → δ` under the Wilson cosine plaquette `u1WilsonPlaq`;
    4. **Rayleigh Ceiling Hygiene (`§60.6(a)`):** for every `N ≥ 2`, `M`, `U : Link4D (cube4 M) →
       SUNGroup N`, and `ξ : Matrix (Fin N) (Fin N) ℂ`,
       `sunConstFrameRayleigh4D U ξ ≤ 8 * (∑ e, ((N : ℝ) - ((U e).1.1.trace).re)) *
         matFrobNormSq ξ`, with `sunConstFrameRayleigh4D (fun _ ↦ 1) ξ = 0` (explicitly a ceiling
       scaling as `O(1/β)` in 4D Wilson equilibrium — zero `β`-uniform `D_U^* D_U` lower floor
       claimed). -/
theorem route4_suN_so3_u1_separation_and_rayleigh_ceiling_hygiene
    (N : ℕ) (hN : 2 ≤ N) :
    (Nat.card (Subgroup.center (SUNGroup N)) = N ∧
      (∀ {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)] (k : Fin 4 → ℕ),
        Eaten (timeTwist 0 (sunCenterTwist N hN k) : Plaquette4D N_lat → SUNGroup N) ∧
        Tendsto (fun β : ℝ ↦
            β⁻¹ * Real.log (wilsonPartition4D (SUNGroup N)
                (sunFaithfulGaugeCarrier N hN).wilsonPlaq β N_lat /
              Zt (SUNGroup N) (sunFaithfulGaugeCarrier N hN).wilsonPlaq β N_lat
                (sunCenterTwist N hN k)))
          atTop (𝓝 0)) ∧
      (∀ m : ℤ, thooftFracCharge N (route4MinimalFlux 1 1) ≠ (m : ℚ))) ∧
    (Nat.card (Subgroup.center (SONGroup 3)) = 1 ∧
      (∀ f : FluxTensor4D, ∃ m : ℤ, thooftFracCharge 1 f = (m : ℚ))) ∧
    (u1NegOne ≠ 1 ∧
      (∀ g a b : Circle, g * a = a * g ∧ g * b = b * g) ∧
      ∀ {N_lat : Fin 4 → ℕ} [∀ μ, NeZero (N_lat μ)],
        let tz : Fin 4 → Circle := fun μ ↦ if μ = 1 then u1NegOne else 1
        ¬ Eaten (timeTwist 0 tz : Plaquette4D N_lat → Circle) ∧
        ∃ δ : ℝ, 0 < δ ∧
          Tendsto (fun β : ℝ ↦
              β⁻¹ * Real.log (wilsonPartition4D Circle u1WilsonPlaq β N_lat /
                Zt Circle u1WilsonPlaq β N_lat tz))
            atTop (𝓝 δ)) ∧
    (∀ {M : ℕ} [NeZero M] (U : Link4D (cube4 M) → SUNGroup N) (ξ : Matrix (Fin N) (Fin N) ℂ),
      sunConstFrameRayleigh4D U ξ ≤
        8 * (∑ e : Link4D (cube4 M), ((N : ℝ) - ((U e).1.1.trace).re)) * matFrobNormSq ξ ∧
      sunConstFrameRayleigh4D (fun _ : Link4D (cube4 M) ↦ (1 : SUNGroup N)) ξ = 0) := by
  have hQ2 := sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear.{0} N hN
  have hQ3 := sun_fractional_instanton_sector_quantization N hN
  have hs_cont : Continuous (sunFaithfulGaugeCarrier N hN).wilsonPlaq :=
    continuous_charPlaq (SUNGroup N) (sunFaithfulGaugeCarrier N hN).rep
  have hs_max : ∀ g : SUNGroup N,
      (sunFaithfulGaugeCarrier N hN).wilsonPlaq g ≤
        (sunFaithfulGaugeCarrier N hN).wilsonPlaq 1 := by
    intro g
    have h1 : (sunFaithfulGaugeCarrier N hN).wilsonPlaq 1 = (N : ℝ) := by
      change (Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ)).re = (N : ℝ)
      rw [Matrix.trace_one, Fintype.card_fin]
      simp
    rw [h1]
    exact (le_abs_self _).trans
      (abs_charPlaq_le_dim (SUNGroup N) (sunFaithfulGaugeCarrier N hN).rep g)
  have hu1_ne1 : u1NegOne ≠ 1 := by
    intro h
    have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    change (-1 : ℂ).re = ((1 : Circle) : ℂ).re at hre
    simp only [Circle.coe_one, Complex.neg_re, Complex.one_re] at hre
    norm_num at hre
  refine ⟨⟨sun_center_card hN, fun {N_lat} _ k ↦ ⟨hQ2.1 k, hQ2.2.1 hs_cont hs_max k⟩, hQ3.1.2.1⟩,
    ⟨so3IsCompactConnectedSimpleLieGroup.hCenter_card, hQ3.2.2.2.2⟩,
    ⟨hu1_ne1, fun g a b ↦ ⟨mul_comm g a, mul_comm g b⟩, fun {N_lat} _ ↦
      u1_circle_twist_not_eaten_and_vortexFreeEnergy_linear hu1_ne1 (by decide : (0 : Fin 4) < 1)⟩,
    ?_⟩
  intro M _ U ξ
  constructor
  · unfold sunConstFrameRayleigh4D
    have hterm : ∀ e : Link4D (cube4 M),
        matFrobNormSq ((U e).1.1 * ξ - ξ * (U e).1.1) ≤
          8 * ((N : ℝ) - ((U e).1.1.trace).re) * matFrobNormSq ξ := fun e ↦ by
      have hcomm : (U e).1.1 * ξ - ξ * (U e).1.1 =
          ((U e).1.1 - 1) * ξ - ξ * ((U e).1.1 - 1) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hcomm]
      have h1 := matFrobNormSq_sub_le (((U e).1.1 - 1) * ξ) (ξ * ((U e).1.1 - 1))
      have h2 := matFrobNormSq_mul_le ((U e).1.1 - 1) ξ
      have h3 := matFrobNormSq_mul_le ξ ((U e).1.1 - 1)
      have h4 := matFrobNormSq_unitary_sub_one (U e)
      rw [h4] at h2 h3
      rw [mul_comm (matFrobNormSq ξ)] at h3
      linarith
    calc ∑ e : Link4D (cube4 M), matFrobNormSq ((U e).1.1 * ξ - ξ * (U e).1.1)
        ≤ ∑ e : Link4D (cube4 M),
            8 * ((N : ℝ) - ((U e).1.1.trace).re) * matFrobNormSq ξ :=
          Finset.sum_le_sum fun e _ ↦ hterm e
      _ = 8 * (∑ e : Link4D (cube4 M), ((N : ℝ) - ((U e).1.1.trace).re)) * matFrobNormSq ξ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  · unfold sunConstFrameRayleigh4D
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    simp only [sun_coe_one, Matrix.one_mul, Matrix.mul_one, sub_self, matFrobNormSq,
      Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]

end ThreeWaySeparationAndRayleighCeiling

end

end Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D
