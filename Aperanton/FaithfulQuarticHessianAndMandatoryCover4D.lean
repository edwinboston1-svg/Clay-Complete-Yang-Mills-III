/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicRigorousBox
import Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Fourth-Order Multiplicative Saddle Plaquette Expansion, Resolvent Cumulant `-2 c₁ ln 2` Step,
`SU(2)` Exit-Volume Global-`L¹` Falsifier, and Mandatory-Cover Patch Routing (`FQMC1`–`FQMC4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 40
(staked at `02d3987915` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`FQMC1` (`faithfulAdjointConj`, `frobNorm_faithfulAdjointConj`,
   `plaqParallelTransportFluct`, `plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg`,
   `bchPlaqComm4`, `plaqQuarticOrbitalQuad`, `plaqParamagneticSpinQuad`,
   `faithful_plaquette_quartic_saddle_expansion`):**
   Proves `Ad(G)`-invariance of `F.lieAlg` via `F.hLie_maximal` on every
   `F : FaithfulGaugeCarrier G d` (`Spin(4k)` Dirac included), defines isometric basepoint
   parallel transport `plaqParallelTransportFluct`, proves the exact group-level factorization of
   `plaquetteHolonomy4D (U_bg * exp Y)`, and proves the `d`-independent 4th-order multiplicative
   saddle plaquette expansion isolating `plaqQuarticOrbitalQuad` (`O(Y²) + O(B² Y²)`) and
   `plaqParamagneticSpinQuad` (`O(B Y²)`, vanishing on commuting Lie subalgebras) with remainder
   `≤ 640 * (r_bg * r_f ^ 3 + r_f ^ 4)`.
2. **`FQMC2` (`hermitian_log_det_second_order_cumulant_bound`,
   `faithful_adjoint_trace_zero_and_casimir_trace_eq`, `faithfulOneLoopShift2`,
   `faithful_nielsenHughes_dyadic_shift_and_exit_landing`):**
   Proves from `FCSI1a` (`hermitian_log_det_sub_eq_resolvent_integral`) and the 2nd-order
   resolvent identity the `log det(H₀ + V)` cumulant bound up to
   `(2 / 3) * |I| * (δ / c_lo) ^ 3 / (1 - δ / c_lo)` (`δ ≤ c_lo / 2`), proves skew-symmetry
   vanishing `Tr_{F.lieAlg}(ad_X) = 0` (`O(B)` tadpole cancellation) and `F.hKilling_prop`
   Casimir trace `F.c_R * frobInner X Y`, and proves the Nielsen–Hughes dyadic shift
   `faithfulOneLoopShift2 F > 0` together with `m`-step downward landing into an `m`-independent
   terminal window around `β_exit`.
3. **`FQMC3` (`su2_exitVolume_globalPeierls_blowup_and_wrapping_superexp`,
   `mandatoryCovers4D`, `mandatoryCoverSum4D`, `mandatoryCover_empty_and_disjoint_split`):**
   Proves on `SUNGroup 2` (`c_R = 4`) that `faithfulOneLoopSlope F₂ = 11 / (6 * π²) < 1 / 5`
   forces `(M₀ : ℝ) ^ 4 * exp(-4 * H) ≥ exp(16 * H) → +∞` at correlation-length exit box side
   `M₀ ≥ exp(H / c₁)` while wrapping remainders decay doubly exponentially, and proves exact
   algebraic non-wrapping/wrapping conservation and the pinned-seed wrapping majorant for
   `mandatoryCoverSum4D`.
4. **`FQMC4` (`nonWrappingPolymer_to_generalRangeExitTube`,
   `faithfulFormB_of_mandatoryCoverExit_and_cutMidCov`):**
   Routes coarse-shift-invariant non-wrapping polymers via `SPLR4` into `localPatchAction4D` with
   `M₀`-independent ceiling `B_Φ = 16 * B_site` inside `InGeneralRangeCoupledExitTube`, and welds
   `FQMC4` + `FCSI4d` + `CubicColdBoxEquivalence4D` to `swapDefect4D ≤ 1 / 80` and
   `[SimplyConnectedSpace G_sc]` `cubicDefect ≤ 1 / 120`.

## Attribution & Candor (`W = 0` on classical tools)

Background-field Baker–Campbell–Hausdorff expansion, Nielsen–Hughes (1981) spin-1 paramagnetic
decomposition, resolvent determinant perturbation theory, and Bałaban / Kupiainen mandatory-cover
polymer localization carry `W = 0`.

## What this file does not prove

* In `FQMC4`, the `m`-step mandatory-cover exit witness and the finite-`M₀`
  `dressedCutMidBoltzmann4D` covariance bound remain explicit hypotheses; neither full `m`-step
  nonlinear mandatory-cover closure from bare Wilson nor the finite-`M₀` crossover covariance
  bound is proved here.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.UVOctaveScales4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1 (`FQMC1`): `Ad(G)` Parallel Transport & 4th-Order Saddle Plaquette Expansion -/

private lemma rep_inv_eq_conjTranspose_fqmc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g⁻¹ = (R.ρ g)ᴴ := by
  calc R.ρ g⁻¹ = 1 * R.ρ g⁻¹ := (Matrix.one_mul _).symm
    _ = ((R.ρ g)ᴴ * R.ρ g) * R.ρ g⁻¹ := by rw [R.ρ_conjTranspose_mul g]
    _ = (R.ρ g)ᴴ * (R.ρ g * R.ρ g⁻¹) := Matrix.mul_assoc _ _ _
    _ = (R.ρ g)ᴴ := by rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one, Matrix.mul_one]

private lemma rep_mul_conjTranspose_eq_one_fqmc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g * (R.ρ g)ᴴ = 1 := by
  rw [← rep_inv_eq_conjTranspose_fqmc R g, ← R.ρ_mul, mul_inv_cancel, R.ρ_one]

private def unitaryConjAddHom_fqmc {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ where
  toFun X := U * X * Uᴴ
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]

private lemma unitary_conj_exp_fqmc {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hUhU : Uᴴ * U = 1) (hUUh : U * Uᴴ = 1) (A : Matrix (Fin d) (Fin d) ℂ) :
    U * NormedSpace.exp A * Uᴴ = NormedSpace.exp (U * A * Uᴴ) := by
  have hpow : ∀ n : ℕ, (U * A * Uᴴ) ^ n = U * A ^ n * Uᴴ := by
    intro n
    induction n with
    | zero => simp [hUUh]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (U * A ^ n * Uᴴ) * (U * A * Uᴴ)
          = U * A ^ n * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (A ^ n * A) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hcont : Continuous (unitaryConjAddHom_fqmc U) :=
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hL := (matrix_exp_hasSum A).map (unitaryConjAddHom_fqmc U) hcont
  have hR := matrix_exp_hasSum (U * A * Uᴴ)
  have hq : ∀ (q : ℚ) (B : Matrix (Fin d) (Fin d) ℂ), q • B = (q : ℝ) • B := fun q B ↦ by
    ext i j; simp [Rat.smul_def, Complex.real_smul]
  have hterms : ∀ n : ℕ,
      unitaryConjAddHom_fqmc U ((n.factorial : ℚ)⁻¹ • A ^ n) =
        (n.factorial : ℚ)⁻¹ • (U * A * Uᴴ) ^ n := fun n ↦ by
    change U * ((n.factorial : ℚ)⁻¹ • A ^ n) * Uᴴ = _
    rw [hq, hq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hpow n]
  exact (hL.congr_fun fun n ↦ (hterms n).symm).unique hR

/-- **`FQMC1a` (`faithfulAdjointConj`):**
    `Ad(G)`-covariant Lie-algebra parallel transport `Y ↦ ρ(g) Y ρ(g)ᴴ ∈ F.lieAlg` for any
    `F : FaithfulGaugeCarrier G d` (proved via `F.hLie_maximal`, requiring zero irreducibility and
    covering `Spin(4k)` Dirac carriers). -/
def faithfulAdjointConj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Y : F.lieAlg) : F.lieAlg :=
  ⟨F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ, by
    have hUhU := F.rep.ρ_conjTranspose_mul g
    have hUUh := rep_mul_conjTranspose_eq_one_fqmc F.rep g
    have hskewY := F.hLie_skew Y.1 Y.2
    have hskew : (F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ)ᴴ = -(F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hskewY, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
    refine F.hLie_maximal _ hskew fun t ↦ ?_
    obtain ⟨k, hk⟩ := F.hLie_exp Y.1 Y.2 t
    refine ⟨g * k * g⁻¹, ?_⟩
    rw [F.rep.ρ_mul, F.rep.ρ_mul, rep_inv_eq_conjTranspose_fqmc F.rep g, hk,
      unitary_conj_exp_fqmc hUhU hUUh (t • Y.1), Algebra.mul_smul_comm, Algebra.smul_mul_assoc]⟩

@[simp]
lemma faithfulAdjointConj_neg {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Y : F.lieAlg) :
    (faithfulAdjointConj F g (-Y)).1 = -(faithfulAdjointConj F g Y).1 := by
  change F.rep.ρ g * (-Y.1) * (F.rep.ρ g)ᴴ = -(F.rep.ρ g * Y.1 * (F.rep.ρ g)ᴴ)
  rw [Matrix.mul_neg, Matrix.neg_mul]

/-- **`FQMC1b` (`frobNorm_faithfulAdjointConj`):**
    Exact Frobenius isometry `‖Ad_g(Y)‖_F = ‖Y‖_F` of `faithfulAdjointConj`. -/
theorem frobNorm_faithfulAdjointConj {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Y : F.lieAlg) :
    frobNorm (faithfulAdjointConj F g Y).1 = frobNorm Y.1 := by
  let u := repToUnitaryHom F.rep g
  have hu_inv : (u⁻¹).1 = (F.rep.ρ g)ᴴ := by
    rw [← map_inv (repToUnitaryHom F.rep) g]
    exact rep_inv_eq_conjTranspose_fqmc F.rep g
  have heq : (faithfulAdjointConj F g Y).1 = u.1 * Y.1 * (u⁻¹).1 := by
    rw [hu_inv]; rfl
  rw [heq, Matrix.mul_assoc, frobNorm_unitary_mul_left u, frobNorm_unitary_mul_right Y.1 u⁻¹]

/-- **`FQMC1c` (`plaqParallelTransportFluct`):**
    Parallel-transported Lie-algebra fluctuations `(Ỹ₀, Ỹ₁, Ỹ₂, Ỹ₃) : Fin 4 → F.lieAlg` at the
    basepoint `p.1` of plaquette `p = (x, μ < ν)` along prefixes `U_bg e₀`, `U_bg e₀ * U_bg e₁`,
    `U_bg e₀ * U_bg e₁`, and `U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹`. -/
def plaqParallelTransportFluct {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → G) (Y : Link4D N → F.lieAlg) (p : Plaquette4D N) :
    Fin 4 → F.lieAlg :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let e₀ : Link4D N := (x, μ)
  let e₁ : Link4D N := (shiftSite4D x μ, ν)
  let e₂ : Link4D N := (shiftSite4D x ν, μ)
  let e₃ : Link4D N := (x, ν)
  ![faithfulAdjointConj F (U_bg e₀) (Y e₀),
    faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁),
    faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₂),
    faithfulAdjointConj F (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹) (Y e₃)]

private lemma exp_skew_conjTranspose_fqmc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A) := by
  let u := expUnitary A hA
  have hu_val : u.1 = NormedSpace.exp A := rfl
  have h1 : u.1ᴴ * u.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.2)
  have h2 : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  calc (NormedSpace.exp A)ᴴ = u.1ᴴ * 1 := (Matrix.mul_one _).symm
    _ = u.1ᴴ * (u.1 * NormedSpace.exp (-A)) := by rw [← h2, hu_val]
    _ = (u.1ᴴ * u.1) * NormedSpace.exp (-A) := (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (-A) := by rw [h1, Matrix.one_mul]

private lemma exp_faithfulAdjointConj_pull_fqmc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (Z : F.lieAlg) :
    NormedSpace.exp (faithfulAdjointConj F g Z).1 * F.rep.ρ g =
      F.rep.ρ g * NormedSpace.exp Z.1 ∧
    NormedSpace.exp (-(faithfulAdjointConj F g Z).1) * F.rep.ρ g =
      F.rep.ρ g * NormedSpace.exp (-Z.1) := by
  have hUhU := F.rep.ρ_conjTranspose_mul g
  have hUUh := rep_mul_conjTranspose_eq_one_fqmc F.rep g
  refine ⟨?_, ?_⟩
  · change NormedSpace.exp (F.rep.ρ g * Z.1 * (F.rep.ρ g)ᴴ) * F.rep.ρ g = _
    rw [← unitary_conj_exp_fqmc hUhU hUUh Z.1, Matrix.mul_assoc, hUhU, Matrix.mul_one]
  · have hneg : -(faithfulAdjointConj F g Z).1 = F.rep.ρ g * (-Z.1) * (F.rep.ρ g)ᴴ := by
      change -(F.rep.ρ g * Z.1 * (F.rep.ρ g)ᴴ) = _
      rw [Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg, ← unitary_conj_exp_fqmc hUhU hUUh (-Z.1), Matrix.mul_assoc, hUhU, Matrix.mul_one]

/-- **`FQMC1d` (`plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg`):**
    Exact non-abelian group-level factorization of `plaquetteHolonomy4D` under multiplicative
    left-invariant fluctuations `U e = U_bg e * exp(Y e)` into `(exp Ỹ₀ * exp Ỹ₁ * exp (-Ỹ₂) *
    exp (-Ỹ₃)) * ρ(plaquetteHolonomy4D U_bg p)`. -/
theorem plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → G) (Y : Link4D N → F.lieAlg) (p : Plaquette4D N) :
    let Yt := plaqParallelTransportFluct F U_bg Y p
    F.rep.ρ (plaquetteHolonomy4D
        (fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2) p) =
      (NormedSpace.exp (Yt 0).1 * NormedSpace.exp (Yt 1).1 *
        NormedSpace.exp (-(Yt 2).1) * NormedSpace.exp (-(Yt 3).1)) *
      F.rep.ρ (plaquetteHolonomy4D U_bg p) := by
  intro Yt
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  let e₀ : Link4D N := (x, μ)
  let e₁ : Link4D N := (shiftSite4D x μ, ν)
  let e₂ : Link4D N := (shiftSite4D x ν, μ)
  let e₃ : Link4D N := (x, ν)
  have hinv_exp : ∀ (g : G) (Z : F.lieAlg),
      F.rep.ρ ((g * expElemFaithful F Z.1 Z.2)⁻¹) =
        NormedSpace.exp (-Z.1) * F.rep.ρ g⁻¹ := fun g Z ↦ by
    rw [_root_.mul_inv_rev, F.rep.ρ_mul,
      rep_inv_eq_conjTranspose_fqmc F.rep (expElemFaithful F Z.1 Z.2),
      rep_expElemFaithful, exp_skew_conjTranspose_fqmc (F.hLie_skew Z.1 Z.2)]
  have hpos_exp : ∀ (g : G) (Z : F.lieAlg),
      F.rep.ρ (g * expElemFaithful F Z.1 Z.2) = F.rep.ρ g * NormedSpace.exp Z.1 := fun g Z ↦ by
    rw [F.rep.ρ_mul, rep_expElemFaithful]
  have hp_lhs : F.rep.ρ (plaquetteHolonomy4D
      (fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2) p) =
      (F.rep.ρ (U_bg e₀) * NormedSpace.exp (Y e₀).1) *
        (F.rep.ρ (U_bg e₁) * NormedSpace.exp (Y e₁).1) *
        (NormedSpace.exp (-(Y e₂).1) * F.rep.ρ (U_bg e₂)⁻¹) *
        (NormedSpace.exp (-(Y e₃).1) * F.rep.ρ (U_bg e₃)⁻¹) := by
    change F.rep.ρ ((U_bg e₀ * expElemFaithful F (Y e₀).1 (Y e₀).2) *
      (U_bg e₁ * expElemFaithful F (Y e₁).1 (Y e₁).2) *
      (U_bg e₂ * expElemFaithful F (Y e₂).1 (Y e₂).2)⁻¹ *
      (U_bg e₃ * expElemFaithful F (Y e₃).1 (Y e₃).2)⁻¹) = _
    rw [F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_mul, hpos_exp, hpos_exp, hinv_exp, hinv_exp]
  have hp_bg : F.rep.ρ (plaquetteHolonomy4D U_bg p) =
      F.rep.ρ (U_bg e₀) * F.rep.ρ (U_bg e₁) * F.rep.ρ (U_bg e₂)⁻¹ * F.rep.ρ (U_bg e₃)⁻¹ := by
    change F.rep.ρ (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹ * (U_bg e₃)⁻¹) = _
    rw [F.rep.ρ_mul, F.rep.ρ_mul, F.rep.ρ_mul]
  have hY0 : Yt 0 = faithfulAdjointConj F (U_bg e₀) (Y e₀) := rfl
  have hY1 : Yt 1 = faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁) := rfl
  have hY2 : Yt 2 = faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₂) := rfl
  have hY3 : Yt 3 = faithfulAdjointConj F (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹) (Y e₃) := rfl
  rw [hp_lhs, hp_bg, hY0, hY1, hY2, hY3]
  have hp3 := (exp_faithfulAdjointConj_pull_fqmc F (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹) (Y e₃)).2
  have hp2 := (exp_faithfulAdjointConj_pull_fqmc F (U_bg e₀ * U_bg e₁) (Y e₂)).2
  have hp1 := (exp_faithfulAdjointConj_pull_fqmc F (U_bg e₀ * U_bg e₁) (Y e₁)).1
  have hp0 := (exp_faithfulAdjointConj_pull_fqmc F (U_bg e₀) (Y e₀)).1
  rw [F.rep.ρ_mul, F.rep.ρ_mul] at hp3
  rw [F.rep.ρ_mul] at hp2 hp1
  symm
  calc (NormedSpace.exp (faithfulAdjointConj F (U_bg e₀) (Y e₀)).1 *
          NormedSpace.exp (faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁)).1 *
          NormedSpace.exp (-(faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₂)).1) *
          NormedSpace.exp
            (-(faithfulAdjointConj F (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹) (Y e₃)).1)) *
        (F.rep.ρ (U_bg e₀) * F.rep.ρ (U_bg e₁) * F.rep.ρ (U_bg e₂)⁻¹ * F.rep.ρ (U_bg e₃)⁻¹)
      = NormedSpace.exp (faithfulAdjointConj F (U_bg e₀) (Y e₀)).1 *
          NormedSpace.exp (faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁)).1 *
          NormedSpace.exp (-(faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₂)).1) *
          (NormedSpace.exp
            (-(faithfulAdjointConj F (U_bg e₀ * U_bg e₁ * (U_bg e₂)⁻¹) (Y e₃)).1) *
            (F.rep.ρ (U_bg e₀) * F.rep.ρ (U_bg e₁) * F.rep.ρ (U_bg e₂)⁻¹)) *
          F.rep.ρ (U_bg e₃)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (faithfulAdjointConj F (U_bg e₀) (Y e₀)).1 *
          NormedSpace.exp (faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁)).1 *
          (NormedSpace.exp (-(faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₂)).1) *
            (F.rep.ρ (U_bg e₀) * F.rep.ρ (U_bg e₁))) *
          F.rep.ρ (U_bg e₂)⁻¹ *
          (NormedSpace.exp (-(Y e₃).1) * F.rep.ρ (U_bg e₃)⁻¹) := by
          rw [hp3]; simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (faithfulAdjointConj F (U_bg e₀) (Y e₀)).1 *
          (NormedSpace.exp (faithfulAdjointConj F (U_bg e₀ * U_bg e₁) (Y e₁)).1 *
            (F.rep.ρ (U_bg e₀) * F.rep.ρ (U_bg e₁))) *
          (NormedSpace.exp (-(Y e₂).1) * F.rep.ρ (U_bg e₂)⁻¹) *
          (NormedSpace.exp (-(Y e₃).1) * F.rep.ρ (U_bg e₃)⁻¹) := by
          rw [hp2]; simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp (faithfulAdjointConj F (U_bg e₀) (Y e₀)).1 * F.rep.ρ (U_bg e₀)) *
          (F.rep.ρ (U_bg e₁) * NormedSpace.exp (Y e₁).1) *
          (NormedSpace.exp (-(Y e₂).1) * F.rep.ρ (U_bg e₂)⁻¹) *
          (NormedSpace.exp (-(Y e₃).1) * F.rep.ρ (U_bg e₃)⁻¹) := by
          rw [hp1]; simp only [Matrix.mul_assoc]
    _ = (F.rep.ρ (U_bg e₀) * NormedSpace.exp (Y e₀).1) *
          (F.rep.ρ (U_bg e₁) * NormedSpace.exp (Y e₁).1) *
          (NormedSpace.exp (-(Y e₂).1) * F.rep.ρ (U_bg e₂)⁻¹) *
          (NormedSpace.exp (-(Y e₃).1) * F.rep.ρ (U_bg e₃)⁻¹) := by rw [hp0]

/-- **`FQMC1e` (`bchPlaqComm4`):**
    4-factor Baker–Campbell–Hausdorff commutator 2-form `(1/2)([Ỹ₀, Ỹ₁] + [Ỹ₂, Ỹ₃] -
    [Ỹ₀ + Ỹ₁, Ỹ₂ + Ỹ₃])` of `exp(Ỹ₀) exp(Ỹ₁) exp(-Ỹ₂) exp(-Ỹ₃)`, vanishing identically on
    commuting Lie subalgebras. -/
def bchPlaqComm4 {d : ℕ} (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℝ) •
    (lieBrack (Yt 0) (Yt 1) + lieBrack (Yt 2) (Yt 3) -
      lieBrack (Yt 0 + Yt 1) (Yt 2 + Yt 3))

/-- **`FQMC1f` (`plaqQuarticOrbitalQuad`):**
    Orbital (kinetic + `O(B² Y²)` background curvature) quadratic fluctuation form
    `(1/2) ‖C₁(Ỹ)‖_F² + (1/4) ⟨(P₀ - 1)ᴴ (P₀ - 1), C₁(Ỹ)²⟩_F` at plaquette holonomy `P₀`. -/
def plaqQuarticOrbitalQuad {d : ℕ}
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let C₁ := Yt 0 + Yt 1 - Yt 2 - Yt 3
  (1 / 2 : ℝ) * frobNorm C₁ ^ 2 +
    (1 / 4 : ℝ) * frobInner ((P₀ - 1)ᴴ * (P₀ - 1)) (C₁ ^ 2)

/-- **`FQMC1g` (`plaqParamagneticSpinQuad`):**
    Paramagnetic spin-1 `O(B Y²)` commutator vertex `(1/2) ⟨P₀ - P₀ᴴ, bchPlaqComm4 Ỹ⟩_F`,
    coupling background field strength `(1/2)(P₀ - P₀ᴴ)` to `bchPlaqComm4 Ỹ` (identically `0` on
    abelian subalgebras). -/
def plaqParamagneticSpinQuad {d : ℕ}
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / 2 : ℝ) * frobInner (P₀ - P₀ᴴ) (bchPlaqComm4 Yt)

private lemma exp_two_quad_approx_fqmc {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hAn : frobNorm A ≤ r) (hBn : frobNorm B ≤ r) :
    frobNorm (NormedSpace.exp A * NormedSpace.exp B -
        (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B))) ≤
      4 * r ^ 3 := by
  have hexp4 : ∀ u : ℝ, u ≤ 1 → Real.exp u ≤ 4 := fun u hu ↦
    (Real.exp_le_exp.mpr hu).trans (by linarith [Real.exp_one_lt_d9])
  set RA := NormedSpace.exp A - expTaylorPoly 3 A
  set RB := NormedSpace.exp B - expTaylorPoly 3 B
  have hRA : frobNorm RA ≤ (2 / 3 : ℝ) * r ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) A
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hp3 : frobNorm A ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) hAn 3
    calc frobNorm RA ≤ (1 / 6 : ℝ) * frobNorm A ^ 3 * Real.exp (frobNorm A) := h
      _ ≤ (1 / 6 : ℝ) * r ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (hexp4 _ (hAn.trans hr1))
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * r ^ 3 := by ring
  have hRB : frobNorm RB ≤ (2 / 3 : ℝ) * r ^ 3 := by
    have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 3) B
    have hf3 : ((Nat.factorial 3 : ℝ)⁻¹) = (1 / 6 : ℝ) := by norm_num [Nat.factorial]
    rw [hf3] at h
    have hp3 : frobNorm B ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg _) hBn 3
    calc frobNorm RB ≤ (1 / 6 : ℝ) * frobNorm B ^ 3 * Real.exp (frobNorm B) := h
      _ ≤ (1 / 6 : ℝ) * r ^ 3 * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (hexp4 _ (hBn.trans hr1))
            (Real.exp_pos _).le (by positivity)
      _ = (2 / 3 : ℝ) * r ^ 3 := by ring
  set PA := expTaylorPoly 3 A
  set PB := expTaylorPoly 3 B
  have hEA : NormedSpace.exp A = PA + RA := by dsimp [RA, PA]; abel
  have hEB : NormedSpace.exp B = PB + RB := by dsimp [RB, PB]; abel
  have hB2 : frobNorm (B ^ 2) ≤ r ^ 2 := by
    rw [sq]; exact (frobNorm_mul_le B B).trans
      (by simpa [sq] using mul_le_mul hBn hBn (frobNorm_nonneg B) hr0)
  have hA2 : frobNorm (A ^ 2) ≤ r ^ 2 := by
    rw [sq]; exact (frobNorm_mul_le A A).trans
      (by simpa [sq] using mul_le_mul hAn hAn (frobNorm_nonneg A) hr0)
  have hPB_1 : frobNorm (PB - 1) ≤ (3 / 2 : ℝ) * r := by
    have heq : PB - 1 = B + (1 / 2 : ℝ) • B ^ 2 := by
      dsimp [PB]; rw [expTaylorPoly_three]; abel
    rw [heq]
    have h1 := frobNorm_add_le B ((1 / 2 : ℝ) • B ^ 2)
    rw [frobNorm_smul, abs_of_pos (by norm_num)] at h1
    have hr2_r : r ^ 2 ≤ r := by nlinarith
    linarith
  have hpoly : PA * PB - (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B)) =
      (1 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2) + (1 / 4 : ℝ) • (A ^ 2 * B ^ 2) := by
    dsimp [PA, PB]
    rw [expTaylorPoly_three, expTaylorPoly_three]
    unfold lieBrack
    simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_add, smul_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hpoly_le : frobNorm (PA * PB -
      (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B))) ≤ (5 / 4 : ℝ) * r ^ 3 := by
    rw [hpoly]
    have hA2B : frobNorm (A ^ 2 * B) ≤ r ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm (A ^ 2) * frobNorm B ≤ r ^ 2 * r :=
              mul_le_mul hA2 hBn (frobNorm_nonneg _) (by positivity)
          _ = r ^ 3 := by ring)
    have hAB2 : frobNorm (A * B ^ 2) ≤ r ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm A * frobNorm (B ^ 2) ≤ r * r ^ 2 :=
              mul_le_mul hAn hB2 (frobNorm_nonneg _) hr0
          _ = r ^ 3 := by ring)
    have hA2B2 : frobNorm (A ^ 2 * B ^ 2) ≤ r ^ 4 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm (A ^ 2) * frobNorm (B ^ 2) ≤ r ^ 2 * r ^ 2 :=
              mul_le_mul hA2 hB2 (frobNorm_nonneg _) (by positivity)
          _ = r ^ 4 := by ring)
    have h1 := frobNorm_add_le ((1 / 2 : ℝ) • (A ^ 2 * B + A * B ^ 2))
      ((1 / 4 : ℝ) • (A ^ 2 * B ^ 2))
    rw [frobNorm_smul, frobNorm_smul, abs_of_pos (by norm_num), abs_of_pos (by norm_num)] at h1
    have hsum := frobNorm_add_le (A ^ 2 * B) (A * B ^ 2)
    have hr4_3 : r ^ 4 ≤ r ^ 3 := by
      calc r ^ 4 = r ^ 3 * r := by ring
        _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 3)
        _ = r ^ 3 := mul_one _
    linarith
  have hsplit : NormedSpace.exp A * NormedSpace.exp B -
        (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B)) =
      (PA * PB - (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B))) +
        NormedSpace.exp A * RB + (RA + RA * (PB - 1)) := by
    have h1 : NormedSpace.exp A * NormedSpace.exp B =
        NormedSpace.exp A * PB + NormedSpace.exp A * RB := by rw [hEB, Matrix.mul_add]
    have h2 : NormedSpace.exp A * PB = PA * PB + RA * PB := by rw [hEA, Matrix.add_mul]
    have h3 : RA + RA * (PB - 1) = RA * PB := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [h1, h2, h3]; abel
  rw [hsplit]
  have huRB : frobNorm (NormedSpace.exp A * RB) = frobNorm RB :=
    frobNorm_unitary_mul_left (expUnitary A hA) RB
  have hRAPB : frobNorm (RA + RA * (PB - 1)) ≤ (5 / 3 : ℝ) * r ^ 3 := by
    have h1 := frobNorm_add_le RA (RA * (PB - 1))
    have h2 := frobNorm_mul_le RA (PB - 1)
    have hpb : 1 + frobNorm (PB - 1) ≤ 5 / 2 := by linarith
    calc frobNorm (RA + RA * (PB - 1)) ≤ frobNorm RA * (1 + frobNorm (PB - 1)) := by linarith
      _ ≤ ((2 / 3 : ℝ) * r ^ 3) * (5 / 2 : ℝ) :=
          mul_le_mul hRA hpb (by linarith [frobNorm_nonneg (PB - 1)]) (by positivity)
      _ = (5 / 3 : ℝ) * r ^ 3 := by ring
  have hs1 := frobNorm_add_le
    ((PA * PB - (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B))) +
      NormedSpace.exp A * RB)
    (RA + RA * (PB - 1))
  have hs2 := frobNorm_add_le
    (PA * PB - (1 + (A + B) + (1 / 2 : ℝ) • ((A + B) ^ 2 + lieBrack A B)))
    (NormedSpace.exp A * RB)
  rw [huRB] at hs2
  have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  linarith

private lemma exp_four_bch_quad_approx_fqmc {d : ℕ}
    (Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hskew : ∀ k : Fin 4, (Yt k)ᴴ = -Yt k)
    {r_f : ℝ} (hr0 : 0 ≤ r_f) (hr_le : r_f ≤ 1 / 20)
    (hY : ∀ k : Fin 4, frobNorm (Yt k) ≤ r_f) :
    let C₁ := Yt 0 + Yt 1 - Yt 2 - Yt 3
    let Q₂ := (1 / 2 : ℝ) • C₁ ^ 2 + bchPlaqComm4 Yt
    let E4 := NormedSpace.exp (Yt 0) * NormedSpace.exp (Yt 1) *
      NormedSpace.exp (-Yt 2) * NormedSpace.exp (-Yt 3)
    frobNorm (E4 - (1 + C₁ + Q₂)) ≤ 18 * r_f ^ 3 := by
  intro C₁ Q₂ E4
  have hr1 : r_f ≤ 1 := hr_le.trans (by norm_num)
  set U := Yt 0 + Yt 1
  set S := Yt 2 + Yt 3
  set W_U := (1 / 2 : ℝ) • (U ^ 2 + lieBrack (Yt 0) (Yt 1))
  set W_S := (1 / 2 : ℝ) • (S ^ 2 + lieBrack (Yt 2) (Yt 3))
  set E12 := NormedSpace.exp (Yt 0) * NormedSpace.exp (Yt 1)
  set E34 := NormedSpace.exp (-Yt 2) * NormedSpace.exp (-Yt 3)
  set R12 := E12 - (1 + U + W_U)
  have hneg_quad : (-Yt 2 + -Yt 3) ^ 2 + lieBrack (-Yt 2) (-Yt 3) =
      S ^ 2 + lieBrack (Yt 2) (Yt 3) := by
    dsimp [S]; unfold lieBrack; noncomm_ring
  set R34 := E34 - (1 - S + W_S)
  have hR12 : frobNorm R12 ≤ 4 * r_f ^ 3 :=
    exp_two_quad_approx_fqmc (hskew 0) hr0 hr1 (hY 0) (hY 1)
  have hR34 : frobNorm R34 ≤ 4 * r_f ^ 3 := by
    have h := exp_two_quad_approx_fqmc (by rw [Matrix.conjTranspose_neg, hskew 2, neg_neg])
      hr0 hr1 (by rw [frobNorm_neg]; exact hY 2) (by rw [frobNorm_neg]; exact hY 3)
    have heq : 1 + (-Yt 2 + -Yt 3) +
        (1 / 2 : ℝ) • ((-Yt 2 + -Yt 3) ^ 2 + lieBrack (-Yt 2) (-Yt 3)) = 1 - S + W_S := by
      rw [hneg_quad]; dsimp [S, W_S]; abel
    rwa [heq] at h
  have hU_bd : frobNorm U ≤ 2 * r_f := (frobNorm_add_le _ _).trans (by linarith [hY 0, hY 1])
  have hS_bd : frobNorm S ≤ 2 * r_f := (frobNorm_add_le _ _).trans (by linarith [hY 2, hY 3])
  have hpoly_id : (1 + U + W_U) * (1 - S + W_S) - (1 + C₁ + Q₂) =
      U * W_S - W_U * S + W_U * W_S := by
    have hC1 : C₁ = U - S := by dsimp [C₁, U, S]; abel
    have hQ2 : Q₂ = W_U + W_S - U * S := by
      dsimp [Q₂, W_U, W_S, U, S]
      unfold bchPlaqComm4 lieBrack
      rw [hC1]
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub, smul_add, smul_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hC1, hQ2]
    noncomm_ring
  have hsplit : E4 - (1 + C₁ + Q₂) =
      ((1 + U + W_U) * (1 - S + W_S) - (1 + C₁ + Q₂)) +
        E12 * R34 + (R12 + R12 * (-S + W_S)) := by
    have hE4 : E4 = E12 * E34 := by dsimp [E4, E12, E34]; simp only [Matrix.mul_assoc]
    have h1 : E12 * E34 = E12 * (1 - S + W_S) + E12 * R34 := by
      have he : E34 = (1 - S + W_S) + R34 := by dsimp [R34]; abel
      rw [he, Matrix.mul_add]
    have h2 : E12 * (1 - S + W_S) = (1 + U + W_U) * (1 - S + W_S) + R12 * (1 - S + W_S) := by
      have he : E12 = (1 + U + W_U) + R12 := by dsimp [R12]; abel
      rw [he, Matrix.add_mul]
    have h3 : R12 + R12 * (-S + W_S) = R12 * (1 - S + W_S) := by noncomm_ring
    rw [hE4, h1, h2, ← h3]; abel
  rw [hsplit, hpoly_id]
  have huE12 : frobNorm (E12 * R34) = frobNorm R34 := by
    let u01 := expUnitary (Yt 0) (hskew 0) * expUnitary (Yt 1) (hskew 1)
    exact frobNorm_unitary_mul_left u01 R34
  have hr4_3 : r_f ^ 4 ≤ (1 / 20 : ℝ) * r_f ^ 3 := by
    calc r_f ^ 4 = r_f ^ 3 * r_f := by ring
      _ ≤ r_f ^ 3 * (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hr_le (pow_nonneg hr0 3)
      _ = (1 / 20 : ℝ) * r_f ^ 3 := by ring
  have hWU_sharp : frobNorm W_U ≤ 2 * r_f ^ 2 := by
    have hid : W_U = (1 / 2 : ℝ) • (Yt 0 ^ 2 + (Yt 0 * Yt 1 + Yt 0 * Yt 1) + Yt 1 ^ 2) := by
      dsimp [W_U, U]; unfold lieBrack; congr 1; noncomm_ring
    rw [hid, frobNorm_smul, abs_of_pos (by norm_num)]
    have h00 : frobNorm (Yt 0 ^ 2) ≤ r_f ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 0) (hY 0) (frobNorm_nonneg _) hr0)
    have h11 : frobNorm (Yt 1 ^ 2) ≤ r_f ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 1) (hY 1) (frobNorm_nonneg _) hr0)
    have h01 : frobNorm (Yt 0 * Yt 1) ≤ r_f ^ 2 :=
      (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 0) (hY 1) (frobNorm_nonneg _) hr0)
    have hs1 := frobNorm_add_le (Yt 0 ^ 2 + (Yt 0 * Yt 1 + Yt 0 * Yt 1)) (Yt 1 ^ 2)
    have hs2 := frobNorm_add_le (Yt 0 ^ 2) (Yt 0 * Yt 1 + Yt 0 * Yt 1)
    have hs3 := frobNorm_add_le (Yt 0 * Yt 1) (Yt 0 * Yt 1)
    linarith
  have hWS_sharp : frobNorm W_S ≤ 2 * r_f ^ 2 := by
    have hid : W_S = (1 / 2 : ℝ) • (Yt 2 ^ 2 + (Yt 2 * Yt 3 + Yt 2 * Yt 3) + Yt 3 ^ 2) := by
      dsimp [W_S, S]; unfold lieBrack; congr 1; noncomm_ring
    rw [hid, frobNorm_smul, abs_of_pos (by norm_num)]
    have h22 : frobNorm (Yt 2 ^ 2) ≤ r_f ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 2) (hY 2) (frobNorm_nonneg _) hr0)
    have h33 : frobNorm (Yt 3 ^ 2) ≤ r_f ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 3) (hY 3) (frobNorm_nonneg _) hr0)
    have h23 : frobNorm (Yt 2 * Yt 3) ≤ r_f ^ 2 :=
      (frobNorm_mul_le _ _).trans
        (by simpa [sq] using mul_le_mul (hY 2) (hY 3) (frobNorm_nonneg _) hr0)
    have hs1 := frobNorm_add_le (Yt 2 ^ 2 + (Yt 2 * Yt 3 + Yt 2 * Yt 3)) (Yt 3 ^ 2)
    have hs2 := frobNorm_add_le (Yt 2 ^ 2) (Yt 2 * Yt 3 + Yt 2 * Yt 3)
    have hs3 := frobNorm_add_le (Yt 2 * Yt 3) (Yt 2 * Yt 3)
    linarith
  have hSWS_bd : frobNorm (-S + W_S) ≤ 1 / 4 := by
    have ht := frobNorm_add_le (-S) W_S
    rw [frobNorm_neg] at ht
    have hr2_le : r_f ^ 2 ≤ (1 / 20 : ℝ) * r_f := by nlinarith
    linarith
  have hR12_tot : frobNorm (R12 + R12 * (-S + W_S)) ≤ 5 * r_f ^ 3 := by
    have ht := frobNorm_add_le R12 (R12 * (-S + W_S))
    have hm := frobNorm_mul_le R12 (-S + W_S)
    calc frobNorm (R12 + R12 * (-S + W_S))
        ≤ frobNorm R12 * (1 + frobNorm (-S + W_S)) := by linarith
      _ ≤ (4 * r_f ^ 3) * (5 / 4 : ℝ) :=
          mul_le_mul hR12 (by linarith) (by linarith [frobNorm_nonneg (-S + W_S)])
            (by positivity)
      _ = 5 * r_f ^ 3 := by ring
  have hp_sharp : frobNorm (U * W_S - W_U * S + W_U * W_S) ≤ 9 * r_f ^ 3 := by
    have hm1 : frobNorm (U * W_S) ≤ 4 * r_f ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm U * frobNorm W_S ≤ (2 * r_f) * (2 * r_f ^ 2) :=
              mul_le_mul hU_bd hWS_sharp (frobNorm_nonneg _) (by positivity)
          _ = 4 * r_f ^ 3 := by ring)
    have hm2 : frobNorm (W_U * S) ≤ 4 * r_f ^ 3 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm W_U * frobNorm S ≤ (2 * r_f ^ 2) * (2 * r_f) :=
              mul_le_mul hWU_sharp hS_bd (frobNorm_nonneg _) (by positivity)
          _ = 4 * r_f ^ 3 := by ring)
    have hm3 : frobNorm (W_U * W_S) ≤ 4 * r_f ^ 4 :=
      (frobNorm_mul_le _ _).trans (by
        calc frobNorm W_U * frobNorm W_S ≤ (2 * r_f ^ 2) * (2 * r_f ^ 2) :=
              mul_le_mul hWU_sharp hWS_sharp (frobNorm_nonneg _) (by positivity)
          _ = 4 * r_f ^ 4 := by ring)
    have ht1 := frobNorm_add_le (U * W_S - W_U * S) (W_U * W_S)
    have ht2 := frobNorm_sub_le (U * W_S) (W_U * S)
    have hr3_nn : 0 ≤ r_f ^ 3 := pow_nonneg hr0 3
    linarith
  have hs1 := frobNorm_add_le ((U * W_S - W_U * S + W_U * W_S) + E12 * R34)
    (R12 + R12 * (-S + W_S))
  have hs2 := frobNorm_add_le (U * W_S - W_U * S + W_U * W_S) (E12 * R34)
  rw [huE12] at hs2
  linarith

private lemma unitary_plaq_diff_eq_frob_fqmc {d : ℕ}
    (E P₀ : Matrix.unitaryGroup (Fin d) ℂ) :
    ((d : ℝ) - (Matrix.trace (E.1 * P₀.1)).re) - ((d : ℝ) - (Matrix.trace P₀.1).re) =
      (1 / 2 : ℝ) * frobNorm (E.1 - 1) ^ 2 - frobInner (P₀.1ᴴ - 1) (E.1 - 1) := by
  have hud : (d : ℝ) - (Matrix.trace E.1).re = (1 / 2 : ℝ) * frobNorm (E.1 - 1) ^ 2 := by
    have h := unitaryDefect_eq_half_frobNorm_sub_sq E
    rw [frobNorm_sub_rev] at h
    exact h
  have hfi : frobInner (P₀.1ᴴ - 1) (E.1 - 1) =
      (Matrix.trace (P₀.1 * E.1)).re - (Matrix.trace P₀.1).re -
        (Matrix.trace E.1).re + (d : ℝ) := by
    unfold frobInner
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    have hexp : (P₀.1 - 1) * (E.1 - 1) = P₀.1 * E.1 - P₀.1 - E.1 + 1 := by noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin]
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
  have hcomm : Matrix.trace (E.1 * P₀.1) = Matrix.trace (P₀.1 * E.1) :=
    Matrix.trace_mul_comm E.1 P₀.1
  rw [hcomm]
  linarith

private lemma unitary_four_prod_sub_one_le_fqmc {d : ℕ}
    (u₀ u₁ u₂ u₃ : Matrix.unitaryGroup (Fin d) ℂ) {r : ℝ}
    (h0 : frobNorm (u₀.1 - 1) ≤ r) (h1 : frobNorm (u₁.1 - 1) ≤ r)
    (h2 : frobNorm (u₂.1 - 1) ≤ r) (h3 : frobNorm (u₃.1 - 1) ≤ r) :
    frobNorm ((u₀ * u₁ * u₂⁻¹ * u₃⁻¹).1 - 1) ≤ 4 * r := by
  have hmul : ∀ (a b : Matrix.unitaryGroup (Fin d) ℂ),
      frobNorm ((a * b).1 - 1) ≤ frobNorm (a.1 - 1) + frobNorm (b.1 - 1) := fun a b ↦ by
    have hsp : (a * b).1 - 1 = (a.1 - 1) * b.1 + (b.1 - 1) := by
      change a.1 * b.1 - 1 = _; noncomm_ring
    rw [hsp]
    exact (frobNorm_add_le _ _).trans (by rw [frobNorm_unitary_mul_right])
  have hinv : ∀ a : Matrix.unitaryGroup (Fin d) ℂ,
      frobNorm ((a⁻¹).1 - 1) = frobNorm (a.1 - 1) := fun a ↦ by
    rw [← frobNorm_unitary_mul_right ((a⁻¹).1 - 1) a]
    have hsp : ((a⁻¹).1 - 1) * a.1 = -(a.1 - 1) := by
      have ha : (a⁻¹).1 * a.1 = 1 := by change (a⁻¹ * a).1 = 1; rw [inv_mul_cancel]; rfl
      rw [Matrix.sub_mul, ha, Matrix.one_mul]; abel
    rw [hsp, frobNorm_neg]
  have s1 := hmul (u₀ * u₁ * u₂⁻¹) u₃⁻¹
  have s2 := hmul (u₀ * u₁) u₂⁻¹
  have s3 := hmul u₀ u₁
  rw [hinv u₃] at s1
  rw [hinv u₂] at s2
  linarith

/-- **`FQMC1h` (`faithful_plaquette_quartic_saddle_expansion`):**
    `d`-independent 4th-order multiplicative saddle plaquette expansion for any
    `F : FaithfulGaugeCarrier G d` on `‖ρ(U_bg e) - 1‖_F ≤ r_bg ≤ 1 / 20`,
    `‖(Y e).1‖_F ≤ r_f ≤ 1 / 20`:
    1. On commuting Lie subalgebras, `bchPlaqComm4` and `plaqParamagneticSpinQuad` vanish
       identically;
    2. The even-symmetrized plaquette deficit shift equals
       `plaqQuarticOrbitalQuad P₀ Ỹ + plaqParamagneticSpinQuad P₀ Ỹ` up to
       `≤ 640 * (r_bg * r_f ^ 3 + r_f ^ 4)` (`0` factors of `d` or `dim G`). -/
theorem faithful_plaquette_quartic_saddle_expansion
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {N : Fin 4 → ℕ}
    (U_bg : Link4D N → G) (Y : Link4D N → F.lieAlg)
    {r_bg r_f : ℝ} (hr_bg0 : 0 ≤ r_bg) (_hr_bg : r_bg ≤ 1 / 20)
    (hr_f0 : 0 ≤ r_f) (hr_f : r_f ≤ 1 / 20)
    (hbg : ∀ e : Link4D N, frobNorm (F.rep.ρ (U_bg e) - 1) ≤ r_bg)
    (hY : ∀ e : Link4D N, frobNorm (Y e).1 ≤ r_f)
    (p : Plaquette4D N) :
    let U_pos : Link4D N → G := fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2
    let U_neg : Link4D N → G := fun e ↦ U_bg e * expElemFaithful F (-(Y e)).1 (-(Y e)).2
    let P₀ : Matrix (Fin d) (Fin d) ℂ := F.rep.ρ (plaquetteHolonomy4D U_bg p)
    let Yt : Fin 4 → Matrix (Fin d) (Fin d) ℂ :=
      fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1
    ((∀ i j : Fin 4, Commute (Yt i) (Yt j)) →
      bchPlaqComm4 Yt = 0 ∧ plaqParamagneticSpinQuad P₀ Yt = 0) ∧
    |(1 / 2 : ℝ) *
        (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
        (plaqQuarticOrbitalQuad P₀ Yt + plaqParamagneticSpinQuad P₀ Yt)| ≤
      640 * (r_bg * r_f ^ 3 + r_f ^ 4) := by
  intro U_pos U_neg P₀ Yt
  have hcomm_vanish : (∀ i j : Fin 4, Commute (Yt i) (Yt j)) →
      bchPlaqComm4 Yt = 0 ∧ plaqParamagneticSpinQuad P₀ Yt = 0 := fun hc ↦ by
    have hb : bchPlaqComm4 Yt = 0 := by
      unfold bchPlaqComm4 lieBrack
      have h01 := (hc 0 1).eq
      have h23 := (hc 2 3).eq
      have hsum : (Yt 0 + Yt 1) * (Yt 2 + Yt 3) = (Yt 2 + Yt 3) * (Yt 0 + Yt 1) := by
        have c02 := (hc 0 2).eq; have c03 := (hc 0 3).eq
        have c12 := (hc 1 2).eq; have c13 := (hc 1 3).eq
        simp only [Matrix.add_mul, Matrix.mul_add, c02, c03, c12, c13]
        abel
      rw [h01, h23, hsum]
      simp only [sub_self, add_zero, smul_zero]
    exact ⟨hb, by unfold plaqParamagneticSpinQuad; rw [hb, frobInner_zero_right, mul_zero]⟩
  refine ⟨hcomm_vanish, ?_⟩
  have hskew : ∀ k : Fin 4, (Yt k)ᴴ = -Yt k := fun k ↦
    F.hLie_skew _ (plaqParallelTransportFluct F U_bg Y p k).2
  have hYt_bd : ∀ k : Fin 4, frobNorm (Yt k) ≤ r_f := fun k ↦ by
    fin_cases k <;>
      (dsimp [Yt, plaqParallelTransportFluct];
       rw [frobNorm_faithfulAdjointConj]; exact hY _)
  have hYt_neg : ∀ k : Fin 4, (plaqParallelTransportFluct F U_bg (-Y) p k).1 = -Yt k := fun k ↦ by
    fin_cases k <;> exact faithfulAdjointConj_neg F _ _
  -- Group factorization on `+Y` and `-Y`.
  have hfac_pos := plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg F U_bg Y p
  have hfac_neg := plaquetteHolonomy4D_mul_exp_eq_transport_mul_bg F U_bg (-Y) p
  let uP₀ : Matrix.unitaryGroup (Fin d) ℂ := repToUnitaryHom F.rep (plaquetteHolonomy4D U_bg p)
  have huP₀_val : uP₀.1 = P₀ := rfl
  let uE_pos : Matrix.unitaryGroup (Fin d) ℂ :=
    expUnitary (Yt 0) (hskew 0) * expUnitary (Yt 1) (hskew 1) *
      expUnitary (-Yt 2) (by rw [Matrix.conjTranspose_neg, hskew 2, neg_neg]) *
      expUnitary (-Yt 3) (by rw [Matrix.conjTranspose_neg, hskew 3, neg_neg])
  let uE_neg : Matrix.unitaryGroup (Fin d) ℂ :=
    expUnitary (-Yt 0) (by rw [Matrix.conjTranspose_neg, hskew 0, neg_neg]) *
      expUnitary (-Yt 1) (by rw [Matrix.conjTranspose_neg, hskew 1, neg_neg]) *
      expUnitary (Yt 2) (hskew 2) * expUnitary (Yt 3) (hskew 3)
  have huE_pos_val : uE_pos.1 =
      NormedSpace.exp (Yt 0) * NormedSpace.exp (Yt 1) *
        NormedSpace.exp (-Yt 2) * NormedSpace.exp (-Yt 3) := by
    dsimp only [uE_pos]
    simp only [Submonoid.coe_mul, expUnitary_val]
  have huE_neg_val : uE_neg.1 =
      NormedSpace.exp (-Yt 0) * NormedSpace.exp (-Yt 1) *
        NormedSpace.exp (Yt 2) * NormedSpace.exp (Yt 3) := by
    dsimp only [uE_neg]
    simp only [Submonoid.coe_mul, expUnitary_val]
  have hd_pos : ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) -
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) =
      (1 / 2 : ℝ) * frobNorm (uE_pos.1 - 1) ^ 2 - frobInner (P₀ᴴ - 1) (uE_pos.1 - 1) := by
    have htr : F.wilsonPlaq (plaquetteHolonomy4D U_pos p) =
        (Matrix.trace (uE_pos.1 * uP₀.1)).re := by
      dsimp only [U_pos]
      dsimp only at hfac_pos
      change (Matrix.trace (F.rep.ρ (plaquetteHolonomy4D
        (fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2) p))).re = _
      rw [hfac_pos, huE_pos_val, huP₀_val]
    have hbg_tr : F.wilsonPlaq (plaquetteHolonomy4D U_bg p) = (Matrix.trace uP₀.1).re := rfl
    rw [htr, hbg_tr, ← huP₀_val]
    exact unitary_plaq_diff_eq_frob_fqmc uE_pos uP₀
  have hd_neg : ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p)) -
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) =
      (1 / 2 : ℝ) * frobNorm (uE_neg.1 - 1) ^ 2 - frobInner (P₀ᴴ - 1) (uE_neg.1 - 1) := by
    have htr : F.wilsonPlaq (plaquetteHolonomy4D U_neg p) =
        (Matrix.trace (uE_neg.1 * uP₀.1)).re := by
      dsimp only [U_neg]
      dsimp only at hfac_neg
      change (Matrix.trace (F.rep.ρ (plaquetteHolonomy4D
        (fun e ↦ U_bg e * expElemFaithful F ((-Y) e).1 ((-Y) e).2) p))).re = _
      rw [hfac_neg, hYt_neg 0, hYt_neg 1, hYt_neg 2, hYt_neg 3, neg_neg, neg_neg,
        huE_neg_val, huP₀_val]
    have hbg_tr : F.wilsonPlaq (plaquetteHolonomy4D U_bg p) = (Matrix.trace uP₀.1).re := rfl
    rw [htr, hbg_tr, ← huP₀_val]
    exact unitary_plaq_diff_eq_frob_fqmc uE_neg uP₀
  set C₁ := Yt 0 + Yt 1 - Yt 2 - Yt 3
  set Q₂ := (1 / 2 : ℝ) • C₁ ^ 2 + bchPlaqComm4 Yt
  set R_p := uE_pos.1 - (1 + C₁ + Q₂)
  set R_m := uE_neg.1 - (1 - C₁ + Q₂)
  have hRp_bd : frobNorm R_p ≤ 18 * r_f ^ 3 := by
    dsimp only [R_p]
    rw [huE_pos_val]
    exact exp_four_bch_quad_approx_fqmc Yt hskew hr_f0 hr_f hYt_bd
  have hRm_bd : frobNorm R_m ≤ 18 * r_f ^ 3 := by
    have h := exp_four_bch_quad_approx_fqmc (fun k ↦ -Yt k)
      (fun k ↦ by rw [Matrix.conjTranspose_neg, hskew k, neg_neg])
      hr_f0 hr_f (fun k ↦ by rw [frobNorm_neg]; exact hYt_bd k)
    dsimp only at h
    have hC_neg : (-Yt 0 + -Yt 1 - -Yt 2 - -Yt 3) = -C₁ := by dsimp [C₁]; abel
    have hQ_neg : (1 / 2 : ℝ) • (-C₁) ^ 2 + bchPlaqComm4 (fun k ↦ -Yt k) = Q₂ := by
      dsimp [Q₂]
      rw [neg_sq]
      congr 1
      unfold bchPlaqComm4 lieBrack
      congr 1; noncomm_ring
    have hE_neg : NormedSpace.exp (-Yt 0) * NormedSpace.exp (-Yt 1) *
        NormedSpace.exp (- -Yt 2) * NormedSpace.exp (- -Yt 3) = uE_neg.1 := by
      rw [neg_neg, neg_neg, huE_neg_val]
    rw [hC_neg, hQ_neg, hE_neg, ← sub_eq_add_neg 1 C₁] at h
    exact h
  -- Skew/Hermitian orthogonal split of `-frobInner (P₀ᴴ - 1) Q₂`.
  have hC1_skew : C₁ᴴ = -C₁ := by
    dsimp [C₁]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      hskew 0, hskew 1, hskew 2, hskew 3]
    abel
  have hC1_sq_herm : (C₁ ^ 2)ᴴ = C₁ ^ 2 := by
    simpa using herm_even_pow hC1_skew 1
  have hbch_skew : (bchPlaqComm4 Yt)ᴴ = -bchPlaqComm4 Yt := by
    unfold bchPlaqComm4
    rw [conjTranspose_real_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      skew_lieBrack (hskew 0) (hskew 1), skew_lieBrack (hskew 2) (hskew 3),
      skew_lieBrack (skew_add (hskew 0) (hskew 1)) (skew_add (hskew 2) (hskew 3)), ← smul_neg]
    congr 1; abel
  have hP₀_decomp : P₀ᴴ - 1 =
      -(1 / 2 : ℝ) • (P₀ - P₀ᴴ) - (1 / 2 : ℝ) • ((P₀ - 1)ᴴ * (P₀ - 1)) := by
    have hunit : P₀ᴴ * P₀ = 1 := uP₀.2.1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      hunit, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hSbg_skew : ((P₀ - P₀ᴴ))ᴴ = -(P₀ - P₀ᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; abel
  have hDbg_herm : ((P₀ - 1)ᴴ * (P₀ - 1))ᴴ = (P₀ - 1)ᴴ * (P₀ - 1) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hfi_Q2 : -frobInner (P₀ᴴ - 1) Q₂ =
      (1 / 4 : ℝ) * frobInner ((P₀ - 1)ᴴ * (P₀ - 1)) (C₁ ^ 2) +
        plaqParamagneticSpinQuad P₀ Yt := by
    dsimp [Q₂]
    rw [hP₀_decomp, frobInner_sub_left,
      frobInner_smul_left, frobInner_smul_left, frobInner_add_right, frobInner_add_right,
      frobInner_smul_right, frobInner_smul_right,
      frobInner_skew_herm_eq_zero hSbg_skew hC1_sq_herm,
      frobInner_symm ((P₀ - 1)ᴴ * (P₀ - 1)) (bchPlaqComm4 Yt),
      frobInner_skew_herm_eq_zero hbch_skew hDbg_herm]
    unfold plaqParamagneticSpinQuad
    ring
  -- Norm bounds on `C₁`, `Q₂`, and `P₀ᴴ - 1`.
  have hC1_bd : frobNorm C₁ ≤ 4 * r_f := by
    dsimp [C₁]
    have s1 := frobNorm_sub_le (Yt 0 + Yt 1 - Yt 2) (Yt 3)
    have s2 := frobNorm_sub_le (Yt 0 + Yt 1) (Yt 2)
    have s3 := frobNorm_add_le (Yt 0) (Yt 1)
    linarith [hYt_bd 0, hYt_bd 1, hYt_bd 2, hYt_bd 3]
  have hQ2_bd : frobNorm Q₂ ≤ 14 * r_f ^ 2 := by
    dsimp [Q₂]
    have hC1_2 : frobNorm (C₁ ^ 2) ≤ 16 * r_f ^ 2 := by
      rw [sq]; exact (frobNorm_mul_le C₁ C₁).trans
        (by nlinarith [hC1_bd, frobNorm_nonneg C₁])
    have hb_bd : frobNorm (bchPlaqComm4 Yt) ≤ 6 * r_f ^ 2 := by
      unfold bchPlaqComm4 lieBrack
      rw [frobNorm_smul, abs_of_pos (by norm_num)]
      have b01 : frobNorm (Yt 0 * Yt 1 - Yt 1 * Yt 0) ≤ 2 * r_f ^ 2 := by
        have t := frobNorm_sub_le (Yt 0 * Yt 1) (Yt 1 * Yt 0)
        have m1 := (frobNorm_mul_le _ _).trans
          (mul_le_mul (hYt_bd 0) (hYt_bd 1) (frobNorm_nonneg _) hr_f0)
        have m2 := (frobNorm_mul_le _ _).trans
          (mul_le_mul (hYt_bd 1) (hYt_bd 0) (frobNorm_nonneg _) hr_f0)
        nlinarith
      have b23 : frobNorm (Yt 2 * Yt 3 - Yt 3 * Yt 2) ≤ 2 * r_f ^ 2 := by
        have t := frobNorm_sub_le (Yt 2 * Yt 3) (Yt 3 * Yt 2)
        have m1 := (frobNorm_mul_le _ _).trans
          (mul_le_mul (hYt_bd 2) (hYt_bd 3) (frobNorm_nonneg _) hr_f0)
        have m2 := (frobNorm_mul_le _ _).trans
          (mul_le_mul (hYt_bd 3) (hYt_bd 2) (frobNorm_nonneg _) hr_f0)
        nlinarith
      have u_bd : frobNorm (Yt 0 + Yt 1) ≤ 2 * r_f :=
        (frobNorm_add_le _ _).trans (by linarith [hYt_bd 0, hYt_bd 1])
      have s_bd : frobNorm (Yt 2 + Yt 3) ≤ 2 * r_f :=
        (frobNorm_add_le _ _).trans (by linarith [hYt_bd 2, hYt_bd 3])
      have bus : frobNorm ((Yt 0 + Yt 1) * (Yt 2 + Yt 3) - (Yt 2 + Yt 3) * (Yt 0 + Yt 1)) ≤
          8 * r_f ^ 2 := by
        have t := frobNorm_sub_le ((Yt 0 + Yt 1) * (Yt 2 + Yt 3)) ((Yt 2 + Yt 3) * (Yt 0 + Yt 1))
        have m1 := (frobNorm_mul_le _ _).trans
          (mul_le_mul u_bd s_bd (frobNorm_nonneg _) (by positivity))
        have m2 := (frobNorm_mul_le _ _).trans
          (mul_le_mul s_bd u_bd (frobNorm_nonneg _) (by positivity))
        nlinarith
      have t1 := frobNorm_sub_le
        (Yt 0 * Yt 1 - Yt 1 * Yt 0 + (Yt 2 * Yt 3 - Yt 3 * Yt 2))
        ((Yt 0 + Yt 1) * (Yt 2 + Yt 3) - (Yt 2 + Yt 3) * (Yt 0 + Yt 1))
      have t2 := frobNorm_add_le (Yt 0 * Yt 1 - Yt 1 * Yt 0) (Yt 2 * Yt 3 - Yt 3 * Yt 2)
      linarith
    have t := frobNorm_add_le ((1 / 2 : ℝ) • C₁ ^ 2) (bchPlaqComm4 Yt)
    rw [frobNorm_smul, abs_of_pos (by norm_num)] at t
    linarith
  have hP₀_bd : frobNorm (P₀ᴴ - 1) ≤ 4 * r_bg := by
    have hconj : frobNorm (P₀ᴴ - 1) = frobNorm (P₀ - 1) := by
      have hc : P₀ᴴ - 1 = (P₀ - 1)ᴴ := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
      rw [hc, frobNorm_conjTranspose]
    rw [hconj, ← huP₀_val]
    let x := p.1; let μ := p.2.1.1; let ν := p.2.1.2
    have huP₀_eq : uP₀ =
        repToUnitaryHom F.rep (U_bg (x, μ)) *
          repToUnitaryHom F.rep (U_bg (shiftSite4D x μ, ν)) *
          (repToUnitaryHom F.rep (U_bg (shiftSite4D x ν, μ)))⁻¹ *
          (repToUnitaryHom F.rep (U_bg (x, ν)))⁻¹ := by
      change repToUnitaryHom F.rep (U_bg (x, μ) * U_bg (shiftSite4D x μ, ν) *
        (U_bg (shiftSite4D x ν, μ))⁻¹ * (U_bg (x, ν))⁻¹) = _
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [huP₀_eq]
    exact unitary_four_prod_sub_one_le_fqmc
      (repToUnitaryHom F.rep (U_bg (x, μ)))
      (repToUnitaryHom F.rep (U_bg (shiftSite4D x μ, ν)))
      (repToUnitaryHom F.rep (U_bg (shiftSite4D x ν, μ)))
      (repToUnitaryHom F.rep (U_bg (x, ν)))
      (hbg _) (hbg _) (hbg _) (hbg _)
  -- Combine even average of `hd_pos` and `hd_neg`; odd `⟨C₁, Q₂⟩_F` cancels identically!
  have hEp_sub : uE_pos.1 - 1 = C₁ + (Q₂ + R_p) := by dsimp [R_p]; abel
  have hEm_sub : uE_neg.1 - 1 = -C₁ + (Q₂ + R_m) := by dsimp [R_m]; abel
  have hsq_p : frobNorm (uE_pos.1 - 1) ^ 2 =
      frobNorm C₁ ^ 2 + 2 * frobInner C₁ Q₂ + 2 * frobInner C₁ R_p + frobNorm (Q₂ + R_p) ^ 2 := by
    rw [hEp_sub, ← frobInner_self_eq_frobNorm_sq,
      frobInner_add_left C₁ (Q₂ + R_p) (C₁ + (Q₂ + R_p)),
      frobInner_add_right C₁ C₁ (Q₂ + R_p),
      frobInner_add_right C₁ Q₂ R_p,
      frobInner_add_right (Q₂ + R_p) C₁ (Q₂ + R_p),
      frobInner_symm (Q₂ + R_p) C₁,
      frobInner_add_right C₁ Q₂ R_p,
      frobInner_self_eq_frobNorm_sq C₁,
      frobInner_self_eq_frobNorm_sq (Q₂ + R_p)]
    ring
  have hsq_m : frobNorm (uE_neg.1 - 1) ^ 2 =
      frobNorm C₁ ^ 2 - 2 * frobInner C₁ Q₂ - 2 * frobInner C₁ R_m + frobNorm (Q₂ + R_m) ^ 2 := by
    rw [hEm_sub, ← frobInner_self_eq_frobNorm_sq,
      frobInner_add_left (-C₁) (Q₂ + R_m) (-C₁ + (Q₂ + R_m)),
      frobInner_add_right (-C₁) (-C₁) (Q₂ + R_m),
      frobInner_add_right (-C₁) Q₂ R_m,
      frobInner_add_right (Q₂ + R_m) (-C₁) (Q₂ + R_m),
      frobInner_symm (Q₂ + R_m) (-C₁),
      frobInner_add_right (-C₁) Q₂ R_m,
      frobInner_self_eq_frobNorm_sq (Q₂ + R_m),
      frobInner_neg_left C₁ (-C₁), frobInner_neg_right C₁ C₁, neg_neg,
      frobInner_self_eq_frobNorm_sq C₁,
      frobInner_neg_left C₁ Q₂, frobInner_neg_left C₁ R_m]
    ring
  have hsum_E : (uE_pos.1 - 1) + (uE_neg.1 - 1) = (2 : ℝ) • Q₂ + (R_p + R_m) := by
    rw [hEp_sub, hEm_sub, two_smul]; abel
  have hexact_rem :
      (1 / 2 : ℝ) *
        (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
        (plaqQuarticOrbitalQuad P₀ Yt + plaqParamagneticSpinQuad P₀ Yt) =
      (1 / 2 : ℝ) * (frobInner C₁ R_p - frobInner C₁ R_m) +
        (1 / 4 : ℝ) * (frobNorm (Q₂ + R_p) ^ 2 + frobNorm (Q₂ + R_m) ^ 2) -
        (1 / 2 : ℝ) * frobInner (P₀ᴴ - 1) (R_p + R_m) := by
    have havg : (1 / 2 : ℝ) *
        (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) =
      (1 / 2 : ℝ) *
        ((((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) -
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p))) +
          (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p)) -
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)))) := by ring
    rw [havg, hd_pos, hd_neg, hsq_p, hsq_m]
    have hlin_fi : frobInner (P₀ᴴ - 1) (uE_pos.1 - 1) + frobInner (P₀ᴴ - 1) (uE_neg.1 - 1) =
        2 * frobInner (P₀ᴴ - 1) Q₂ + frobInner (P₀ᴴ - 1) (R_p + R_m) := by
      rw [← frobInner_add_right, hsum_E, frobInner_add_right, frobInner_smul_right]
    unfold plaqQuarticOrbitalQuad
    dsimp only
    linarith [hlin_fi, hfi_Q2]
  rw [hexact_rem]
  have hQRp : frobNorm (Q₂ + R_p) ^ 2 ≤ 225 * r_f ^ 4 := by
    have ht := frobNorm_add_le Q₂ R_p
    have hr3_2 : r_f ^ 3 ≤ (1 / 20 : ℝ) * r_f ^ 2 := by
      calc r_f ^ 3 = r_f ^ 2 * r_f := by ring
        _ ≤ r_f ^ 2 * (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hr_f (sq_nonneg r_f)
        _ = (1 / 20 : ℝ) * r_f ^ 2 := by ring
    have h15 : frobNorm (Q₂ + R_p) ≤ 15 * r_f ^ 2 := by linarith [sq_nonneg r_f]
    calc frobNorm (Q₂ + R_p) ^ 2 ≤ (15 * r_f ^ 2) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h15 2
      _ = 225 * r_f ^ 4 := by ring
  have hQRm : frobNorm (Q₂ + R_m) ^ 2 ≤ 225 * r_f ^ 4 := by
    have ht := frobNorm_add_le Q₂ R_m
    have hr3_2 : r_f ^ 3 ≤ (1 / 20 : ℝ) * r_f ^ 2 := by
      calc r_f ^ 3 = r_f ^ 2 * r_f := by ring
        _ ≤ r_f ^ 2 * (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left hr_f (sq_nonneg r_f)
        _ = (1 / 20 : ℝ) * r_f ^ 2 := by ring
    have h15 : frobNorm (Q₂ + R_m) ≤ 15 * r_f ^ 2 := by linarith [sq_nonneg r_f]
    calc frobNorm (Q₂ + R_m) ^ 2 ≤ (15 * r_f ^ 2) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h15 2
      _ = 225 * r_f ^ 4 := by ring
  have hcs_p : |frobInner C₁ R_p| ≤ 72 * r_f ^ 4 :=
    (abs_frobInner_le_frobNorm_mul C₁ R_p).trans (by
      calc frobNorm C₁ * frobNorm R_p ≤ (4 * r_f) * (18 * r_f ^ 3) :=
            mul_le_mul hC1_bd hRp_bd (frobNorm_nonneg _) (by positivity)
        _ = 72 * r_f ^ 4 := by ring)
  have hcs_m : |frobInner C₁ R_m| ≤ 72 * r_f ^ 4 :=
    (abs_frobInner_le_frobNorm_mul C₁ R_m).trans (by
      calc frobNorm C₁ * frobNorm R_m ≤ (4 * r_f) * (18 * r_f ^ 3) :=
            mul_le_mul hC1_bd hRm_bd (frobNorm_nonneg _) (by positivity)
        _ = 72 * r_f ^ 4 := by ring)
  have hcs_bg : |frobInner (P₀ᴴ - 1) (R_p + R_m)| ≤ 144 * (r_bg * r_f ^ 3) := by
    have hsumR : frobNorm (R_p + R_m) ≤ 36 * r_f ^ 3 :=
      (frobNorm_add_le R_p R_m).trans (by linarith)
    exact (abs_frobInner_le_frobNorm_mul _ _).trans (by
      calc frobNorm (P₀ᴴ - 1) * frobNorm (R_p + R_m) ≤ (4 * r_bg) * (36 * r_f ^ 3) :=
            mul_le_mul hP₀_bd hsumR (frobNorm_nonneg _) (by positivity)
        _ = 144 * (r_bg * r_f ^ 3) := by ring)
  have ht1 := abs_sub ((1 / 2 : ℝ) * (frobInner C₁ R_p - frobInner C₁ R_m) +
      (1 / 4 : ℝ) * (frobNorm (Q₂ + R_p) ^ 2 + frobNorm (Q₂ + R_m) ^ 2))
    ((1 / 2 : ℝ) * frobInner (P₀ᴴ - 1) (R_p + R_m))
  have ht2 := abs_add_le ((1 / 2 : ℝ) * (frobInner C₁ R_p - frobInner C₁ R_m))
    ((1 / 4 : ℝ) * (frobNorm (Q₂ + R_p) ^ 2 + frobNorm (Q₂ + R_m) ^ 2))
  have ht3 : |(1 / 2 : ℝ) * (frobInner C₁ R_p - frobInner C₁ R_m)| ≤ 72 * r_f ^ 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have hs := abs_sub (frobInner C₁ R_p) (frobInner C₁ R_m)
    linarith
  have ht4 : |(1 / 4 : ℝ) * (frobNorm (Q₂ + R_p) ^ 2 + frobNorm (Q₂ + R_m) ^ 2)| ≤
      (225 / 2 : ℝ) * r_f ^ 4 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have ht5 : |(1 / 2 : ℝ) * frobInner (P₀ᴴ - 1) (R_p + R_m)| ≤ 72 * (r_bg * r_f ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hnn_bg : 0 ≤ r_bg * r_f ^ 3 := mul_nonneg hr_bg0 (pow_nonneg hr_f0 3)
  have hnn_f4 : 0 ≤ r_f ^ 4 := pow_nonneg hr_f0 4
  linarith

/-! ## Section 2 (`FQMC2`): 2nd-Order Cumulant `log det`, `Tr(ad_X) = 0`, & `-2 c₁ ln 2` Step -/

private lemma scalar_log_one_add_second_order_bound_fqmc
    {x r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hx : |x| ≤ r) :
    0 < 1 + x ∧
      |Real.log (1 + x) - (x - (1 / 2 : ℝ) * x ^ 2)| ≤
        (1 / 3 : ℝ) * r ^ 3 / (1 - r) := by
  have hx_lo : -r ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ r := (abs_le.mp hx).2
  have h1r_pos : 0 < 1 - r := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  refine ⟨h1x_pos, ?_⟩
  have h1tx_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + t * x := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    nlinarith [ht.1, ht.2]
  have hftc : (∫ t in (0 : ℝ)..1, x / (1 + t * x)) = Real.log (1 + x) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.log (1 + t * x))
      (f' := fun t : ℝ ↦ x / (1 + t * x)) (a := 0) (b := 1)
      (fun t ht ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ 1 + s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x |>.const_add 1
        simpa [div_eq_inv_mul, mul_comm] using hd.log (h1tx_pos t ht).ne')
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun t ht ↦ (h1tx_pos t ht).ne'))
    simpa using h
  have hpoly_int : (∫ t in (0 : ℝ)..1, (x - t * x ^ 2)) = x - (1 / 2 : ℝ) * x ^ 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t * x - (1 / 2 : ℝ) * t ^ 2 * x ^ 2)
      (f' := fun t : ℝ ↦ x - t * x ^ 2) (a := 0) (b := 1)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * x ^ 2) (t * x ^ 2) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_pow 2 t)
          simpa [mul_assoc] using (hp.const_mul (1 / 2 : ℝ)).mul_const (x ^ 2) |>.congr_deriv
            (by ring)
        exact h1.sub h2)
      (Continuous.intervalIntegrable (by continuity) 0 1)
    linarith [show (1 : ℝ) * x - (1 / 2 : ℝ) * 1 ^ 2 * x ^ 2 -
        ((0 : ℝ) * x - (1 / 2 : ℝ) * 0 ^ 2 * x ^ 2) = x - (1 / 2 : ℝ) * x ^ 2 by ring, h]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ x / (1 + t * x)) volume 0 1 :=
    ContinuousOn.intervalIntegrable
      (continuousOn_const.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ (h1tx_pos t ht).ne')
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ x - t * x ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by continuity) 0 1
  rw [← hftc, ← hpoly_int, ← intervalIntegral.integral_sub hint1 hint2]
  have hrem_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      x / (1 + t * x) - (x - t * x ^ 2) = t ^ 2 * x ^ 3 / (1 + t * x) := fun t ht ↦ by
    have hne := (h1tx_pos t ht).ne'
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
  rw [intervalIntegral.integral_congr hrem_eq]
  have hint_rem : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * x ^ 3 / (1 + t * x)) volume 0 1 :=
    (hint1.sub hint2).congr fun t ht ↦ (hrem_eq t (Set.uIoc_subset_uIcc ht))
  have hint_maj : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * (r ^ 3 / (1 - r))) volume 0 1 :=
    Continuous.intervalIntegrable (by continuity) 0 1
  have hmaj_int : (∫ t in (0 : ℝ)..1, t ^ 2 * (r ^ 3 / (1 - r))) =
      (1 / 3 : ℝ) * r ^ 3 / (1 - r) := by
    have ht2 : (∫ t in (0 : ℝ)..1, t ^ 2) = (1 / 3 : ℝ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3)
        (f' := fun t : ℝ ↦ t ^ 2) (a := 0) (b := 1)
        (fun t _ ↦ by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
            simpa using hasDerivAt_pow 3 t
          simpa using (hp.const_mul (1 / 3 : ℝ)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by continuity) 0 1)
      linarith [show (1 / 3 : ℝ) * 1 ^ 3 - (1 / 3 : ℝ) * 0 ^ 3 = 1 / 3 by norm_num, h]
    rw [intervalIntegral.integral_mul_const, ht2]
    ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in (0 : ℝ)..1, t ^ 2 * x ^ 3 / (1 + t * x)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖t ^ 2 * x ^ 3 / (1 + t * x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ 2 * (r ^ 3 / (1 - r)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_rem.norm hint_maj fun t ht ↦ ?_
        have htx_ge : 1 - r ≤ 1 + t * x := by nlinarith [ht.1, ht.2, hx_lo, hx_hi]
        have hx3 : |x| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_pow x 3,
          abs_of_pos (lt_of_lt_of_le h1r_pos htx_ge), mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right hx3 (lt_of_lt_of_le h1r_pos htx_ge).le).trans
            (div_le_div_of_nonneg_left (pow_nonneg hr0 3) h1r_pos htx_ge))
          (sq_nonneg t)
    _ = (1 / 3 : ℝ) * r ^ 3 / (1 - r) := hmaj_int

private lemma orthogonal_det_sq_one_fqmc {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) :
    U.det * U.det = 1 := by
  have h := congrArg Matrix.det hUtU
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

private lemma quadFormMat_eq_dotProduct_mulVec_fqmc {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat A v = dotProduct v (A.mulVec v) := by
  simp only [quadFormMat, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc (v i) (A i j) (v j)

private lemma quadFormMat_mulVec_orth_fqmc {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hUtU : Uᵀ * U = 1) (d : I → ℝ) (v : I → ℝ) :
    quadFormMat (U * Matrix.diagonal d * Uᵀ) (U.mulVec v) =
      ∑ i : I, d i * (v i) ^ 2 := by
  rw [quadFormMat_eq_dotProduct_mulVec_fqmc]
  have hstep1 : (U * Matrix.diagonal d * Uᵀ).mulVec (U.mulVec v) =
      U.mulVec ((Matrix.diagonal d).mulVec v) := by
    calc (U * Matrix.diagonal d * Uᵀ).mulVec (U.mulVec v)
        = ((U * Matrix.diagonal d * Uᵀ) * U).mulVec v := Matrix.mulVec_mulVec v _ _
      _ = (U * Matrix.diagonal d * (Uᵀ * U)).mulVec v := by rw [Matrix.mul_assoc]
      _ = (U * Matrix.diagonal d).mulVec v := by rw [hUtU, Matrix.mul_one]
      _ = U.mulVec ((Matrix.diagonal d).mulVec v) :=
          (Matrix.mulVec_mulVec v U (Matrix.diagonal d)).symm
  rw [hstep1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hUtU, Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **`FQMC2a` (`hermitian_log_det_second_order_cumulant_bound`):**
    Proves from `FCSI1a` (`hermitian_log_det_sub_eq_resolvent_integral`) and the 2nd-order
    resolvent expansion `(1 + t A)⁻¹ = 1 - t A + t² (1 + t A)⁻¹ A²` that for coercive symmetric
    `H₀` (`0 < c_lo`) and symmetric perturbation `V` (`|quadFormMat V v| ≤ δ ‖v‖₂²` with
    `δ ≤ c_lo / 2`), `0 < H₀.det`, `0 < (H₀ + V).det`, and
    `|Real.log (H₀ + V).det - Real.log H₀.det - (Tr(H₀⁻¹ V) - (1/2) Tr((H₀⁻¹ V)²))| ≤
    (2 / 3) * |I| * (δ / c_lo) ^ 3 / (1 - δ / c_lo)`. -/
theorem hermitian_log_det_second_order_cumulant_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ V : Matrix I I ℝ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {c_lo δ : ℝ} (hc_lo : 0 < c_lo) (hδ_nn : 0 ≤ δ) (hδ : δ ≤ c_lo / 2)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hV_bd : ∀ v : I → ℝ, |quadFormMat V v| ≤ δ * (∑ i : I, (v i) ^ 2)) :
    0 < H₀.det ∧
    0 < (H₀ + V).det ∧
    |Real.log (H₀ + V).det - Real.log H₀.det -
        (Matrix.trace (H₀⁻¹ * V) - (1 / 2 : ℝ) * Matrix.trace ((H₀⁻¹ * V) ^ 2))| ≤
      (2 / 3 : ℝ) * (Fintype.card I : ℝ) * (δ / c_lo) ^ 3 / (1 - δ / c_lo) := by
  -- Upper bound on `H₀` so `FCSI1a` gives `0 < H₀.det`.
  obtain ⟨U₀, hU₀h, hU₀h', hspec₀⟩ := Aperanton.ClusterTrace.spectral_data H₀ hH₀
  have hU₀t_eq : U₀ᴴ = U₀ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U₀
  have hU₀tU₀ : U₀ᵀ * U₀ = 1 := hU₀t_eq ▸ hU₀h
  have hU₀U₀t : U₀ * U₀ᵀ = 1 := hU₀t_eq ▸ hU₀h'
  set d₀ : I → ℝ := hH₀.eigenvalues
  have hH₀_diag : H₀ = U₀ * Matrix.diagonal d₀ * U₀ᵀ := hU₀t_eq ▸ hspec₀
  have hd₀_ge : ∀ i : I, c_lo ≤ d₀ i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hn : (∑ j : I, (U₀.mulVec ei j) ^ 2) = 1 := by
      have h1 : (∑ j : I, (U₀.mulVec ei j) ^ 2) = dotProduct (U₀.mulVec ei) (U₀.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hU₀tU₀, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hq : quadFormMat H₀ (U₀.mulVec ei) = d₀ i := by
      rw [hH₀_diag, quadFormMat_mulVec_orth_fqmc hU₀tU₀ d₀ ei,
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hc := hco (U₀.mulVec ei)
    rw [hn, mul_one, hq] at hc
    exact hc
  have hd₀_pos : ∀ i : I, 0 < d₀ i := fun i ↦ lt_of_lt_of_le hc_lo (hd₀_ge i)
  set c_hi₀ : ℝ := c_lo + ∑ i : I, |d₀ i|
  have hub₀ : ∀ v : I → ℝ, quadFormMat H₀ v ≤ c_hi₀ * (∑ i : I, (v i) ^ 2) := fun v ↦ by
    let w : I → ℝ := U₀ᵀ.mulVec v
    have hvw : U₀.mulVec w = v := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hU₀U₀t, Matrix.one_mulVec]
    have hnorm_w : (∑ i : I, (w i) ^ 2) = ∑ i : I, (v i) ^ 2 := by
      have h1 : (∑ i : I, (w i) ^ 2) = dotProduct w w := Finset.sum_congr rfl fun _ _ ↦ sq _
      have h2 : (∑ i : I, (v i) ^ 2) = dotProduct v v := Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [h1, h2]
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU₀U₀t, Matrix.one_mulVec]
    have hq_w : quadFormMat H₀ v = ∑ i : I, d₀ i * (w i) ^ 2 := by
      rw [← hvw, hH₀_diag, quadFormMat_mulVec_orth_fqmc hU₀tU₀ d₀ w]
    rw [hq_w, ← hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_i : d₀ i ≤ c_hi₀ := by
      have hmem : |d₀ i| ≤ ∑ j : I, |d₀ j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (d₀ j)) (Finset.mem_univ i)
      dsimp [c_hi₀]; linarith [le_abs_self (d₀ i)]
    exact mul_le_mul_of_nonneg_right hle_i (sq_nonneg _)
  have hle_c0 : c_lo ≤ c_hi₀ := by
    dsimp [c_hi₀]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (d₀ i)]
  obtain ⟨hdet_H₀_pos, _, _⟩ :=
    hermitian_log_det_sub_eq_resolvent_integral H₀ hH₀ hc_lo hle_c0 hco hub₀
  -- Symmetric inverse square root `Sinv = H₀^{-1/2}` and whitened `W = Sinv * V * Sinv`.
  let s_inv : I → ℝ := fun i ↦ (Real.sqrt (d₀ i))⁻¹
  let Sinv : Matrix I I ℝ := U₀ * Matrix.diagonal s_inv * U₀ᵀ
  have hSinv_sym : Sinvᵀ = Sinv := by
    dsimp [Sinv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSinv_sq_mul_H₀ : Sinv * H₀ * Sinv = 1 := by
    dsimp [Sinv]
    rw [hH₀_diag]
    calc (U₀ * Matrix.diagonal s_inv * U₀ᵀ) * (U₀ * Matrix.diagonal d₀ * U₀ᵀ) *
            (U₀ * Matrix.diagonal s_inv * U₀ᵀ)
        = U₀ * Matrix.diagonal s_inv * (U₀ᵀ * U₀) * Matrix.diagonal d₀ * (U₀ᵀ * U₀) *
            Matrix.diagonal s_inv * U₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = U₀ * (Matrix.diagonal s_inv * Matrix.diagonal d₀ * Matrix.diagonal s_inv) * U₀ᵀ := by
          rw [hU₀tU₀, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          have hd1 : (fun i : I ↦ s_inv i * d₀ i * s_inv i) = fun _ ↦ (1 : ℝ) := funext fun i ↦ by
            dsimp [s_inv]
            calc (Real.sqrt (d₀ i))⁻¹ * d₀ i * (Real.sqrt (d₀ i))⁻¹
                = (Real.sqrt (d₀ i))⁻¹ ^ 2 * d₀ i := by ring
              _ = (d₀ i)⁻¹ * d₀ i := by rw [inv_pow, Real.sq_sqrt (hd₀_pos i).le]
              _ = 1 := inv_mul_cancel₀ (hd₀_pos i).ne'
          rw [hd1, Matrix.diagonal_one, Matrix.mul_one, hU₀U₀t]
  have hH₀_unit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hdet_H₀_pos.ne'
  have hSinv_sq_eq_inv : Sinv * Sinv = H₀⁻¹ := by
    have hmul1 : H₀ * (Sinv * Sinv) = 1 := by
      have hc : (Sinv * Sinv) * H₀ = 1 := by
        dsimp [Sinv]
        rw [hH₀_diag]
        calc ((U₀ * Matrix.diagonal s_inv * U₀ᵀ) * (U₀ * Matrix.diagonal s_inv * U₀ᵀ)) *
                (U₀ * Matrix.diagonal d₀ * U₀ᵀ)
            = U₀ * Matrix.diagonal s_inv * (U₀ᵀ * U₀) * Matrix.diagonal s_inv *
                (U₀ᵀ * U₀) * Matrix.diagonal d₀ * U₀ᵀ := by simp only [Matrix.mul_assoc]
          _ = U₀ * (Matrix.diagonal s_inv * Matrix.diagonal s_inv * Matrix.diagonal d₀) *
                U₀ᵀ := by
              rw [hU₀tU₀, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd1 : (fun i : I ↦ s_inv i * s_inv i * d₀ i) = fun _ ↦ (1 : ℝ) :=
                funext fun i ↦ by
                  dsimp [s_inv]
                  calc (Real.sqrt (d₀ i))⁻¹ * (Real.sqrt (d₀ i))⁻¹ * d₀ i
                      = (Real.sqrt (d₀ i))⁻¹ ^ 2 * d₀ i := by ring
                    _ = (d₀ i)⁻¹ * d₀ i := by rw [inv_pow, Real.sq_sqrt (hd₀_pos i).le]
                    _ = 1 := inv_mul_cancel₀ (hd₀_pos i).ne'
              rw [hd1, Matrix.diagonal_one, Matrix.mul_one, hU₀U₀t]
      exact mul_eq_one_comm.mp hc
    calc Sinv * Sinv = H₀⁻¹ * (H₀ * (Sinv * Sinv)) := by
          rw [← Matrix.mul_assoc H₀⁻¹ H₀ (Sinv * Sinv),
            Matrix.nonsing_inv_mul H₀ hH₀_unit, Matrix.one_mul]
      _ = H₀⁻¹ := by rw [hmul1, Matrix.mul_one]
  let W : Matrix I I ℝ := Sinv * V * Sinv
  have hW_herm : W.IsHermitian := by
    change Wᴴ = W
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    change (Sinv * V * Sinv)ᵀ = Sinv * V * Sinv
    rw [Matrix.transpose_mul (Sinv * V) Sinv, Matrix.transpose_mul Sinv V, hSinv_sym,
      ← Matrix.conjTranspose_eq_transpose_of_trivial V, hV.eq, ← Matrix.mul_assoc Sinv V Sinv]
  set r : ℝ := δ / c_lo
  have hr0 : 0 ≤ r := div_nonneg hδ_nn hc_lo.le
  have hr_half : r ≤ 1 / 2 := by
    dsimp [r]; rw [div_le_iff₀ hc_lo]; linarith
  have hW_quad : ∀ u : I → ℝ, |quadFormMat W u| ≤ r * (∑ i : I, (u i) ^ 2) := fun u ↦ by
    have hq_eq : quadFormMat W u = quadFormMat V (Sinv.mulVec u) := by
      rw [quadFormMat_eq_dotProduct_mulVec_fqmc W u,
        quadFormMat_eq_dotProduct_mulVec_fqmc V (Sinv.mulVec u)]
      change dotProduct u ((Sinv * V * Sinv).mulVec u) =
        dotProduct (Sinv.mulVec u) (V.mulVec (Sinv.mulVec u))
      rw [Matrix.mul_assoc Sinv V Sinv, ← Matrix.mulVec_mulVec u Sinv (V * Sinv),
        ← Matrix.mulVec_mulVec u V Sinv, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hSinv_sym]
    have hnorm_le : (∑ i : I, (Sinv.mulVec u i) ^ 2) ≤ (1 / c_lo) * (∑ i : I, (u i) ^ 2) := by
      let z : I → ℝ := U₀ᵀ.mulVec u
      have hz_norm : (∑ i : I, (z i) ^ 2) = ∑ i : I, (u i) ^ 2 := by
        have a1 : (∑ i : I, (z i) ^ 2) = dotProduct z z := Finset.sum_congr rfl fun _ _ ↦ sq _
        have a2 : (∑ i : I, (u i) ^ 2) = dotProduct u u := Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [a1, a2]; dsimp [z]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hU₀U₀t, Matrix.one_mulVec]
      have hSu_eq : Sinv.mulVec u = U₀.mulVec (fun i ↦ s_inv i * z i) := by
        change (U₀ * Matrix.diagonal s_inv * U₀ᵀ).mulVec u = U₀.mulVec (fun i ↦ s_inv i * z i)
        rw [Matrix.mul_assoc U₀ (Matrix.diagonal s_inv) U₀ᵀ,
          ← Matrix.mulVec_mulVec u U₀ (Matrix.diagonal s_inv * U₀ᵀ),
          ← Matrix.mulVec_mulVec u (Matrix.diagonal s_inv) U₀ᵀ]
        change U₀.mulVec ((Matrix.diagonal s_inv).mulVec z) = U₀.mulVec (fun i ↦ s_inv i * z i)
        congr 1
        ext i; simp [Matrix.mulVec_diagonal]
      have hSu_norm : (∑ i : I, (Sinv.mulVec u i) ^ 2) = ∑ i : I, (s_inv i) ^ 2 * (z i) ^ 2 := by
        rw [hSu_eq]
        have a1 : (∑ i : I, (U₀.mulVec (fun j ↦ s_inv j * z j) i) ^ 2) =
            dotProduct (U₀.mulVec (fun j ↦ s_inv j * z j))
              (U₀.mulVec (fun j ↦ s_inv j * z j)) :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [a1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hU₀tU₀, Matrix.one_mulVec]
        unfold dotProduct
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hSu_norm, ← hz_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsi2 : (s_inv i) ^ 2 ≤ 1 / c_lo := by
        dsimp [s_inv]
        rw [inv_pow, Real.sq_sqrt (hd₀_pos i).le, one_div]
        exact inv_anti₀ hc_lo (hd₀_ge i)
      exact mul_le_mul_of_nonneg_right hsi2 (sq_nonneg _)
    rw [hq_eq]
    calc |quadFormMat V (Sinv.mulVec u)|
        ≤ δ * (∑ i : I, (Sinv.mulVec u i) ^ 2) := hV_bd _
      _ ≤ δ * ((1 / c_lo) * (∑ i : I, (u i) ^ 2)) := mul_le_mul_of_nonneg_left hnorm_le hδ_nn
      _ = r * (∑ i : I, (u i) ^ 2) := by dsimp [r]; ring
  -- Spectral diagonalization of `W` and scalar resolvent bound on each eigenvalue `μ i`.
  obtain ⟨Q, hQhQ, hQQh, hspecW⟩ := Aperanton.ClusterTrace.spectral_data W hW_herm
  have hQt_eq : Qᴴ = Qᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Q
  have hQtQ : Qᵀ * Q = 1 := hQt_eq ▸ hQhQ
  have hQQt : Q * Qᵀ = 1 := hQt_eq ▸ hQQh
  have hQ_det2 : Q.det * Q.det = 1 := orthogonal_det_sq_one_fqmc hQtQ
  set μ : I → ℝ := hW_herm.eigenvalues
  have hW_diag : W = Q * Matrix.diagonal μ * Qᵀ := hQt_eq ▸ hspecW
  have hμ_abs : ∀ i : I, |μ i| ≤ r := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hn : (∑ j : I, (Q.mulVec ei j) ^ 2) = 1 := by
      have h1 : (∑ j : I, (Q.mulVec ei j) ^ 2) = dotProduct (Q.mulVec ei) (Q.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hQtQ, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hq : quadFormMat W (Q.mulVec ei) = μ i := by
      rw [hW_diag, quadFormMat_mulVec_orth_fqmc hQtQ μ ei,
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hb := hW_quad (Q.mulVec ei)
    rwa [hn, mul_one, hq] at hb
  have h1W_det : (1 + W).det = ∏ i : I, (1 + μ i) := by
    have h1_diag : (1 : Matrix I I ℝ) = Q * Matrix.diagonal (fun _ : I ↦ (1 : ℝ)) * Qᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hQQt]
    have hsum_diag : 1 + W = Q * Matrix.diagonal (fun i ↦ 1 + μ i) * Qᵀ := by
      conv_lhs => rw [h1_diag, hW_diag]
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    rw [hsum_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    calc Q.det * (∏ i : I, (1 + μ i)) * Q.det
        = (Q.det * Q.det) * (∏ i : I, (1 + μ i)) := by ring
      _ = ∏ i : I, (1 + μ i) := by rw [hQ_det2, one_mul]
  have h1μ_pos : ∀ i : I, 0 < 1 + μ i :=
    fun i ↦ (scalar_log_one_add_second_order_bound_fqmc hr0 hr_half (hμ_abs i)).1
  have h1W_pos : 0 < (1 + W).det := h1W_det ▸ Finset.prod_pos fun i _ ↦ h1μ_pos i
  have hdet_rel : (H₀ + V).det = H₀.det * (1 + W).det := by
    have h1 : Sinv * (H₀ + V) * Sinv = 1 + W := by
      rw [Matrix.mul_add, Matrix.add_mul, hSinv_sq_mul_H₀]
    have hd1 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul] at hd1
    have hd_sinv : Sinv.det * Sinv.det * H₀.det = 1 := by
      have hs := congrArg Matrix.det hSinv_sq_mul_H₀
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hs
      linarith
    calc (H₀ + V).det
        = (Sinv.det * Sinv.det * H₀.det) * (H₀ + V).det := by rw [hd_sinv, one_mul]
      _ = H₀.det * (Sinv.det * (H₀ + V).det * Sinv.det) := by ring
      _ = H₀.det * (1 + W).det := by rw [hd1]
  have hHV_pos : 0 < (H₀ + V).det := hdet_rel ▸ mul_pos hdet_H₀_pos h1W_pos
  have htr1 : Matrix.trace (H₀⁻¹ * V) = ∑ i : I, μ i := by
    have hc : Matrix.trace (H₀⁻¹ * V) = Matrix.trace W := by
      rw [← hSinv_sq_eq_inv]
      dsimp [W]
      rw [Matrix.mul_assoc Sinv Sinv V, Matrix.trace_mul_comm Sinv (Sinv * V), Matrix.mul_assoc]
    rw [hc, hW_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul,
      Matrix.trace_diagonal]
  have htr2 : Matrix.trace ((H₀⁻¹ * V) ^ 2) = ∑ i : I, (μ i) ^ 2 := by
    have hc : Matrix.trace ((H₀⁻¹ * V) ^ 2) = Matrix.trace (W ^ 2) := by
      rw [sq, sq, ← hSinv_sq_eq_inv]
      dsimp [W]
      calc Matrix.trace ((Sinv * Sinv * V) * (Sinv * Sinv * V))
          = Matrix.trace (Sinv * (Sinv * V * Sinv * Sinv * V)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Sinv * V * Sinv * Sinv * V) * Sinv) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Sinv * V * Sinv) * (Sinv * V * Sinv)) := by simp only [Matrix.mul_assoc]
    have hW2_diag : W ^ 2 = Q * Matrix.diagonal (fun i ↦ (μ i) ^ 2) * Qᵀ := by
      rw [sq, hW_diag]
      calc (Q * Matrix.diagonal μ * Qᵀ) * (Q * Matrix.diagonal μ * Qᵀ)
          = Q * Matrix.diagonal μ * (Qᵀ * Q) * Matrix.diagonal μ * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal μ * Matrix.diagonal μ) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * Matrix.diagonal (fun i ↦ (μ i) ^ 2) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i ↦ μ i * μ i) = (fun i ↦ (μ i) ^ 2) from funext fun i ↦ (sq (μ i)).symm]
    rw [hc, hW2_diag, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul,
      Matrix.trace_diagonal]
  refine ⟨hdet_H₀_pos, hHV_pos, ?_⟩
  have hlog_eq : Real.log (H₀ + V).det - Real.log H₀.det = ∑ i : I, Real.log (1 + μ i) := by
    rw [hdet_rel, Real.log_mul hdet_H₀_pos.ne' h1W_pos.ne', add_sub_cancel_left, h1W_det,
      Real.log_prod fun i _ ↦ (h1μ_pos i).ne']
  rw [hlog_eq, htr1, htr2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc |∑ i : I, (Real.log (1 + μ i) - (μ i - (1 / 2 : ℝ) * (μ i) ^ 2))|
      ≤ ∑ i : I, |Real.log (1 + μ i) - (μ i - (1 / 2 : ℝ) * (μ i) ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, ((1 / 3 : ℝ) * r ^ 3 / (1 - r)) :=
        Finset.sum_le_sum fun i _ ↦
          (scalar_log_one_add_second_order_bound_fqmc hr0 hr_half (hμ_abs i)).2
    _ = (1 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 / (1 - r) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 / (1 - r) := by
        have hpos_num : 0 ≤ (Fintype.card I : ℝ) * r ^ 3 :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 3)
        have hnum_le : (1 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 ≤
            (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 := by
          linarith [show (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 -
            (1 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 =
            (1 / 3 : ℝ) * ((Fintype.card I : ℝ) * r ^ 3) by ring]
        exact div_le_div_of_nonneg_right hnum_le (by linarith)

/-- **`FQMC2a'` (`gaussian_twoVertex_log_det_contact_plus_variance_bound`):**
    Two-vertex Gaussian fluctuation determinant expansion for `-(1 / 2) log det(H₀ + V₁ + V₂)`:
    when `Matrix.trace (H₀⁻¹ * V₁) = 0` (`O(B)` tadpole zero from `FQMC2b`), `-(1 / 2) *
    (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det)` isolates BOTH the 1st-order quartic contact
    trace `-(1 / 2) * Matrix.trace (H₀⁻¹ * V₂)` AND the 2nd-order cubic paramagnetic variance trace
    `+(1 / 4) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2)`, with pure cubic remainder when `δ₁ = O(r_bg)` and
    `δ₂ = O(r_bg²)`. -/
theorem gaussian_twoVertex_log_det_contact_plus_variance_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ V₁ V₂ : Matrix I I ℝ)
    (hH₀ : H₀.IsHermitian) (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    {c_lo δ₁ δ₂ : ℝ} (hc_lo : 0 < c_lo)
    (hδ₁_nn : 0 ≤ δ₁) (hδ₂_nn : 0 ≤ δ₂) (hδ_sum : δ₁ + δ₂ ≤ c_lo / 2)
    (hco : ∀ v : I → ℝ, c_lo * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hV₁_bd : ∀ v : I → ℝ, |quadFormMat V₁ v| ≤ δ₁ * (∑ i : I, (v i) ^ 2))
    (hV₂_bd : ∀ v : I → ℝ, |quadFormMat V₂ v| ≤ δ₂ * (∑ i : I, (v i) ^ 2))
    (htad₁ : Matrix.trace (H₀⁻¹ * V₁) = 0) :
    0 < H₀.det ∧
    0 < (H₀ + (V₁ + V₂)).det ∧
    |-(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V₂) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2))| ≤
      (Fintype.card I : ℝ) *
        ((2 / 3 : ℝ) * ((δ₁ + δ₂) / c_lo) ^ 3 +
          (1 / 2 : ℝ) * (δ₁ / c_lo) * (δ₂ / c_lo) +
          (1 / 4 : ℝ) * (δ₂ / c_lo) ^ 2) := by
  have hV12 : (V₁ + V₂).IsHermitian := hV₁.add hV₂
  have hq_add : ∀ v : I → ℝ, quadFormMat (V₁ + V₂) v = quadFormMat V₁ v + quadFormMat V₂ v :=
    fun v ↦ by
      unfold quadFormMat
      simp only [Matrix.add_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hV12_bd : ∀ v : I → ℝ, |quadFormMat (V₁ + V₂) v| ≤ (δ₁ + δ₂) * (∑ i : I, (v i) ^ 2) :=
    fun v ↦ by
      rw [hq_add v, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hV₁_bd v) (hV₂_bd v))
  obtain ⟨hdet₀, hdet12, hcum⟩ := hermitian_log_det_second_order_cumulant_bound
    H₀ (V₁ + V₂) hH₀ hV12 hc_lo (add_nonneg hδ₁_nn hδ₂_nn) hδ_sum hco hV12_bd
  refine ⟨hdet₀, hdet12, ?_⟩
  set r₁ : ℝ := δ₁ / c_lo
  set r₂ : ℝ := δ₂ / c_lo
  set r : ℝ := (δ₁ + δ₂) / c_lo
  have hr₁_nn : 0 ≤ r₁ := div_nonneg hδ₁_nn hc_lo.le
  have hr_nn : 0 ≤ r := div_nonneg (add_nonneg hδ₁_nn hδ₂_nn) hc_lo.le
  have hr_half : r ≤ 1 / 2 := by dsimp [r]; rw [div_le_iff₀ hc_lo]; linarith
  have h1r_ge : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  have hhalf_cum : |-(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
      (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (V₁ + V₂)) +
        (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2))| ≤
      (Fintype.card I : ℝ) * ((2 / 3 : ℝ) * r ^ 3) := by
    have hlhs : -(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (V₁ + V₂)) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2)) =
        -(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det -
          (Matrix.trace (H₀⁻¹ * (V₁ + V₂)) -
            (1 / 2 : ℝ) * Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2))) := by ring
    rw [hlhs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hdiv_le : (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 / (1 - r) ≤
        (4 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 := by
      have hnum_nn : 0 ≤ (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 := by positivity
      calc (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 / (1 - r)
          ≤ (2 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 / (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hnum_nn (by norm_num) h1r_ge
        _ = (4 / 3 : ℝ) * (Fintype.card I : ℝ) * r ^ 3 := by ring
    have hc1 := hcum.trans hdiv_le
    linarith
  have htr_lin : Matrix.trace (H₀⁻¹ * (V₁ + V₂)) = Matrix.trace (H₀⁻¹ * V₂) := by
    rw [Matrix.mul_add, Matrix.trace_add, htad₁, zero_add]
  -- Whitening `W₁ = Sinv * V₁ * Sinv`, `W₂ = Sinv * V₂ * Sinv` to bound `2 Tr(W₁ W₂) + Tr(W₂²)`.
  obtain ⟨U₀, hU₀h, hU₀h', hspec₀⟩ := Aperanton.ClusterTrace.spectral_data H₀ hH₀
  have hU₀t_eq : U₀ᴴ = U₀ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U₀
  have hU₀tU₀ : U₀ᵀ * U₀ = 1 := hU₀t_eq ▸ hU₀h
  have hU₀U₀t : U₀ * U₀ᵀ = 1 := hU₀t_eq ▸ hU₀h'
  set d₀ : I → ℝ := hH₀.eigenvalues
  have hH₀_diag : H₀ = U₀ * Matrix.diagonal d₀ * U₀ᵀ := hU₀t_eq ▸ hspec₀
  have hd₀_ge : ∀ i : I, c_lo ≤ d₀ i := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hn : (∑ j : I, (U₀.mulVec ei j) ^ 2) = 1 := by
      have h1 : (∑ j : I, (U₀.mulVec ei j) ^ 2) = dotProduct (U₀.mulVec ei) (U₀.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hU₀tU₀, Matrix.one_mulVec]
      unfold dotProduct
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hq : quadFormMat H₀ (U₀.mulVec ei) = d₀ i := by
      rw [hH₀_diag, quadFormMat_mulVec_orth_fqmc hU₀tU₀ d₀ ei,
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hc := hco (U₀.mulVec ei)
    rwa [hn, mul_one, hq] at hc
  have hd₀_pos : ∀ i : I, 0 < d₀ i := fun i ↦ lt_of_lt_of_le hc_lo (hd₀_ge i)
  let s_inv : I → ℝ := fun i ↦ (Real.sqrt (d₀ i))⁻¹
  let Sinv : Matrix I I ℝ := U₀ * Matrix.diagonal s_inv * U₀ᵀ
  have hSinv_sym : Sinvᵀ = Sinv := by
    dsimp [Sinv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hH₀_unit : IsUnit H₀.det := isUnit_iff_ne_zero.mpr hdet₀.ne'
  have hSinv_sq : Sinv * Sinv = H₀⁻¹ := by
    have hc : (Sinv * Sinv) * H₀ = 1 := by
      dsimp [Sinv]; rw [hH₀_diag]
      calc ((U₀ * Matrix.diagonal s_inv * U₀ᵀ) * (U₀ * Matrix.diagonal s_inv * U₀ᵀ)) *
              (U₀ * Matrix.diagonal d₀ * U₀ᵀ)
          = U₀ * Matrix.diagonal s_inv * (U₀ᵀ * U₀) * Matrix.diagonal s_inv *
              (U₀ᵀ * U₀) * Matrix.diagonal d₀ * U₀ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₀ * (Matrix.diagonal s_inv * Matrix.diagonal s_inv * Matrix.diagonal d₀) * U₀ᵀ := by
            rw [hU₀tU₀, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            have hd1 : (fun i : I ↦ s_inv i * s_inv i * d₀ i) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ by
                dsimp [s_inv]
                calc (Real.sqrt (d₀ i))⁻¹ * (Real.sqrt (d₀ i))⁻¹ * d₀ i
                    = (Real.sqrt (d₀ i))⁻¹ ^ 2 * d₀ i := by ring
                  _ = (d₀ i)⁻¹ * d₀ i := by rw [inv_pow, Real.sq_sqrt (hd₀_pos i).le]
                  _ = 1 := inv_mul_cancel₀ (hd₀_pos i).ne'
            rw [hd1, Matrix.diagonal_one, Matrix.mul_one, hU₀U₀t]
    calc Sinv * Sinv = H₀⁻¹ * (H₀ * (Sinv * Sinv)) := by
          rw [← Matrix.mul_assoc H₀⁻¹ H₀ (Sinv * Sinv),
            Matrix.nonsing_inv_mul H₀ hH₀_unit, Matrix.one_mul]
      _ = H₀⁻¹ := by rw [mul_eq_one_comm.mp hc, Matrix.mul_one]
  have hSinv_norm : ∀ u : I → ℝ,
      (∑ i : I, (Sinv.mulVec u i) ^ 2) ≤ (1 / c_lo) * (∑ i : I, (u i) ^ 2) := fun u ↦ by
    let z : I → ℝ := U₀ᵀ.mulVec u
    have hz_norm : (∑ i : I, (z i) ^ 2) = ∑ i : I, (u i) ^ 2 := by
      have a1 : (∑ i : I, (z i) ^ 2) = dotProduct z z := Finset.sum_congr rfl fun _ _ ↦ sq _
      have a2 : (∑ i : I, (u i) ^ 2) = dotProduct u u := Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [a1, a2]; dsimp [z]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU₀U₀t, Matrix.one_mulVec]
    have hSu_eq : Sinv.mulVec u = U₀.mulVec (fun i ↦ s_inv i * z i) := by
      change (U₀ * Matrix.diagonal s_inv * U₀ᵀ).mulVec u = U₀.mulVec (fun i ↦ s_inv i * z i)
      rw [Matrix.mul_assoc U₀ (Matrix.diagonal s_inv) U₀ᵀ,
        ← Matrix.mulVec_mulVec u U₀ (Matrix.diagonal s_inv * U₀ᵀ),
        ← Matrix.mulVec_mulVec u (Matrix.diagonal s_inv) U₀ᵀ]
      change U₀.mulVec ((Matrix.diagonal s_inv).mulVec z) = U₀.mulVec (fun i ↦ s_inv i * z i)
      congr 1; ext i; simp [Matrix.mulVec_diagonal]
    have hSu_norm : (∑ i : I, (Sinv.mulVec u i) ^ 2) = ∑ i : I, (s_inv i) ^ 2 * (z i) ^ 2 := by
      rw [hSu_eq]
      have a1 : (∑ i : I, (U₀.mulVec (fun j ↦ s_inv j * z j) i) ^ 2) =
          dotProduct (U₀.mulVec (fun j ↦ s_inv j * z j))
            (U₀.mulVec (fun j ↦ s_inv j * z j)) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [a1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hU₀tU₀, Matrix.one_mulVec]
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hSu_norm, ← hz_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsi2 : (s_inv i) ^ 2 ≤ 1 / c_lo := by
      dsimp [s_inv]
      rw [inv_pow, Real.sq_sqrt (hd₀_pos i).le, one_div]
      exact inv_anti₀ hc_lo (hd₀_ge i)
    exact mul_le_mul_of_nonneg_right hsi2 (sq_nonneg _)
  let W₁ : Matrix I I ℝ := Sinv * V₁ * Sinv
  let W₂ : Matrix I I ℝ := Sinv * V₂ * Sinv
  have htr_sq_eq : ∀ M : Matrix I I ℝ,
      Matrix.trace ((H₀⁻¹ * M) ^ 2) = Matrix.trace ((Sinv * M * Sinv) ^ 2) := fun M ↦ by
    rw [sq, sq, ← hSinv_sq]
    calc Matrix.trace ((Sinv * Sinv * M) * (Sinv * Sinv * M))
        = Matrix.trace (Sinv * (Sinv * M * Sinv * Sinv * M)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Sinv * M * Sinv * Sinv * M) * Sinv) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Sinv * M * Sinv) * (Sinv * M * Sinv)) := by simp only [Matrix.mul_assoc]
  have hW_quad_rel : ∀ (M : Matrix I I ℝ) (u : I → ℝ),
      quadFormMat (Sinv * M * Sinv) u = quadFormMat M (Sinv.mulVec u) := fun M u ↦ by
    rw [quadFormMat_eq_dotProduct_mulVec_fqmc (Sinv * M * Sinv) u,
      quadFormMat_eq_dotProduct_mulVec_fqmc M (Sinv.mulVec u),
      Matrix.mul_assoc Sinv M Sinv, ← Matrix.mulVec_mulVec u Sinv (M * Sinv),
      ← Matrix.mulVec_mulVec u M Sinv, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hSinv_sym]
  have hW₁_quad : ∀ u : I → ℝ, |quadFormMat W₁ u| ≤ r₁ * (∑ i : I, (u i) ^ 2) := fun u ↦ by
    dsimp [W₁]; rw [hW_quad_rel]
    exact (hV₁_bd _).trans ((mul_le_mul_of_nonneg_left (hSinv_norm u) hδ₁_nn).trans_eq
      (by dsimp [r₁]; ring))
  have hW₂_quad : ∀ u : I → ℝ, |quadFormMat W₂ u| ≤ r₂ * (∑ i : I, (u i) ^ 2) := fun u ↦ by
    dsimp [W₂]; rw [hW_quad_rel]
    exact (hV₂_bd _).trans ((mul_le_mul_of_nonneg_left (hSinv_norm u) hδ₂_nn).trans_eq
      (by dsimp [r₂]; ring))
  have hW₂_herm : W₂.IsHermitian := by
    change W₂ᴴ = W₂
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    change (Sinv * V₂ * Sinv)ᵀ = Sinv * V₂ * Sinv
    rw [Matrix.transpose_mul (Sinv * V₂) Sinv, Matrix.transpose_mul Sinv V₂, hSinv_sym,
      ← Matrix.conjTranspose_eq_transpose_of_trivial V₂, hV₂.eq, ← Matrix.mul_assoc Sinv V₂ Sinv]
  obtain ⟨Q₂, hQ₂h, _, hspec₂⟩ := Aperanton.ClusterTrace.spectral_data W₂ hW₂_herm
  have hQ₂t_eq : Q₂ᴴ = Q₂ᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Q₂
  have hQ₂tQ₂ : Q₂ᵀ * Q₂ = 1 := hQ₂t_eq ▸ hQ₂h
  set μ₂ : I → ℝ := hW₂_herm.eigenvalues
  have hW₂_diag : W₂ = Q₂ * Matrix.diagonal μ₂ * Q₂ᵀ := hQ₂t_eq ▸ hspec₂
  have hQ₂_ei_norm : ∀ i : I, (∑ j : I, (Q₂.mulVec (Pi.single i 1) j) ^ 2) = 1 := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have h1 : (∑ j : I, (Q₂.mulVec ei j) ^ 2) = dotProduct (Q₂.mulVec ei) (Q₂.mulVec ei) :=
      Finset.sum_congr rfl fun _ _ ↦ sq _
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hQ₂tQ₂, Matrix.one_mulVec]
    unfold dotProduct
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp [ei]
  have hμ₂_abs : ∀ i : I, |μ₂ i| ≤ r₂ := fun i ↦ by
    let ei : I → ℝ := Pi.single i 1
    have hq : quadFormMat W₂ (Q₂.mulVec ei) = μ₂ i := by
      rw [hW₂_diag, quadFormMat_mulVec_orth_fqmc hQ₂tQ₂ μ₂ ei,
        Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp [ei]
    have hb := hW₂_quad (Q₂.mulVec ei)
    rwa [hQ₂_ei_norm i, mul_one, hq] at hb
  have htr_W2_sq : |Matrix.trace (W₂ ^ 2)| ≤ (Fintype.card I : ℝ) * r₂ ^ 2 := by
    have hW2_d : W₂ ^ 2 = Q₂ * Matrix.diagonal (fun i ↦ (μ₂ i) ^ 2) * Q₂ᵀ := by
      rw [sq, hW₂_diag]
      calc (Q₂ * Matrix.diagonal μ₂ * Q₂ᵀ) * (Q₂ * Matrix.diagonal μ₂ * Q₂ᵀ)
          = Q₂ * Matrix.diagonal μ₂ * (Q₂ᵀ * Q₂) * Matrix.diagonal μ₂ * Q₂ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q₂ * (Matrix.diagonal μ₂ * Matrix.diagonal μ₂) * Q₂ᵀ := by
            rw [hQ₂tQ₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q₂ * Matrix.diagonal (fun i ↦ (μ₂ i) ^ 2) * Q₂ᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i ↦ μ₂ i * μ₂ i) = (fun i ↦ (μ₂ i) ^ 2) from
                funext fun i ↦ (sq (μ₂ i)).symm]
    have htr_eq : Matrix.trace (W₂ ^ 2) = ∑ i : I, (μ₂ i) ^ 2 := by
      rw [hW2_d, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂tQ₂, Matrix.one_mul,
        Matrix.trace_diagonal]
    rw [htr_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc (∑ i : I, (μ₂ i) ^ 2)
        ≤ ∑ _i : I, r₂ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ₂_abs i) 2
      _ = (Fintype.card I : ℝ) * r₂ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htr_W12 : |Matrix.trace (W₁ * W₂)| ≤ (Fintype.card I : ℝ) * (r₁ * r₂) := by
    have htr_eq : Matrix.trace (W₁ * W₂) = ∑ i : I, (Q₂ᵀ * W₁ * Q₂) i i * μ₂ i := by
      rw [hW₂_diag]
      have hcyc : Matrix.trace (W₁ * (Q₂ * Matrix.diagonal μ₂ * Q₂ᵀ)) =
          Matrix.trace ((Q₂ᵀ * W₁ * Q₂) * Matrix.diagonal μ₂) := by
        calc Matrix.trace (W₁ * (Q₂ * Matrix.diagonal μ₂ * Q₂ᵀ))
            = Matrix.trace ((W₁ * Q₂ * Matrix.diagonal μ₂) * Q₂ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Q₂ᵀ * (W₁ * Q₂ * Matrix.diagonal μ₂)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Q₂ᵀ * W₁ * Q₂) * Matrix.diagonal μ₂) := by
              simp only [Matrix.mul_assoc]
      rw [hcyc]
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Matrix.diagonal_apply_ne _ hj, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [htr_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdiag_le : ∀ i : I, |(Q₂ᵀ * W₁ * Q₂) i i| ≤ r₁ := fun i ↦ by
      let ei : I → ℝ := Pi.single i 1
      have hq_eq : quadFormMat W₁ (Q₂.mulVec ei) = (Q₂ᵀ * W₁ * Q₂) i i := by
        rw [quadFormMat_eq_dotProduct_mulVec_fqmc W₁ (Q₂.mulVec ei),
          Matrix.mulVec_mulVec ei W₁ Q₂, dotProduct_comm,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc Q₂ᵀ W₁ Q₂]
        unfold dotProduct
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [ei, hk])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
        simp only [ei, Pi.single_eq_same, mul_one, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
        simp
      have hb := hW₁_quad (Q₂.mulVec ei)
      rwa [hQ₂_ei_norm i, mul_one, hq_eq] at hb
    calc (∑ i : I, |(Q₂ᵀ * W₁ * Q₂) i i * μ₂ i|)
        ≤ ∑ _i : I, (r₁ * r₂) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hdiag_le i) (hμ₂_abs i) (abs_nonneg _) hr₁_nn
      _ = (Fintype.card I : ℝ) * (r₁ * r₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq_diff : Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2) - Matrix.trace ((H₀⁻¹ * V₁) ^ 2) =
      2 * Matrix.trace (W₁ * W₂) + Matrix.trace (W₂ ^ 2) := by
    rw [htr_sq_eq (V₁ + V₂), htr_sq_eq V₁]
    have hadd_W : Sinv * (V₁ + V₂) * Sinv = W₁ + W₂ := by
      dsimp [W₁, W₂]; rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd_W]
    have hexp_sq : (W₁ + W₂) ^ 2 = W₁ ^ 2 + W₁ * W₂ + W₂ * W₁ + W₂ ^ 2 := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add]; abel
    rw [hexp_sq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm W₂ W₁]
    ring
  have hsplit : -(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * V₂) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * V₁) ^ 2)) =
      (-(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
        (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (V₁ + V₂)) +
          (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2))) +
        (1 / 4 : ℝ) * (Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2) -
          Matrix.trace ((H₀⁻¹ * V₁) ^ 2)) := by
    rw [htr_lin]; ring
  rw [hsplit, hsq_diff]
  have htri1 := abs_add_le
    (-(1 / 2 : ℝ) * (Real.log (H₀ + (V₁ + V₂)).det - Real.log H₀.det) -
      (-(1 / 2 : ℝ) * Matrix.trace (H₀⁻¹ * (V₁ + V₂)) +
        (1 / 4 : ℝ) * Matrix.trace ((H₀⁻¹ * (V₁ + V₂)) ^ 2)))
    ((1 / 4 : ℝ) * (2 * Matrix.trace (W₁ * W₂) + Matrix.trace (W₂ ^ 2)))
  have htri2 : |(1 / 4 : ℝ) * (2 * Matrix.trace (W₁ * W₂) + Matrix.trace (W₂ ^ 2))| ≤
      (1 / 2 : ℝ) * |Matrix.trace (W₁ * W₂)| + (1 / 4 : ℝ) * |Matrix.trace (W₂ ^ 2)| := by
    have heq : (1 / 4 : ℝ) * (2 * Matrix.trace (W₁ * W₂) + Matrix.trace (W₂ ^ 2)) =
        (1 / 2 : ℝ) * Matrix.trace (W₁ * W₂) + (1 / 4 : ℝ) * Matrix.trace (W₂ ^ 2) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [htri1, hhalf_cum, htri2, htr_W12, htr_W2_sq,
    show (Fintype.card I : ℝ) * ((2 / 3 : ℝ) * r ^ 3 + (1 / 2 : ℝ) * r₁ * r₂ +
        (1 / 4 : ℝ) * r₂ ^ 2) =
      (Fintype.card I : ℝ) * ((2 / 3 : ℝ) * r ^ 3) +
        (1 / 2 : ℝ) * ((Fintype.card I : ℝ) * (r₁ * r₂)) +
        (1 / 4 : ℝ) * ((Fintype.card I : ℝ) * r₂ ^ 2) by ring]

/-- **`FQMC2b` (`faithful_adjoint_trace_zero_and_casimir_trace_eq`):**
    On every `F : FaithfulGaugeCarrier G d` and spanning family `e : Fin k → F.lieAlg`:
    1. `∑ a, frobInner (e a).1 (lieBrack X (e a).1) = 0` (`Tr(ad_X) = 0`, killing the `O(B)`
       paramagnetic tadpole identically);
    2. `∑ a, frobInner (lieBrack X (e a).1) (lieBrack Y (e a).1) = F.c_R * frobInner X Y`
       (`> 0` for every `0 ≠ X ∈ F.lieAlg`, and `= 0` on every commutative Lie subalgebra). -/
theorem faithful_adjoint_trace_zero_and_casimir_trace_eq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) :
    (∃ (k : ℕ) (e : Fin k → F.lieAlg),
      IsFrobOrthonormal e ∧
      ∀ w : F.lieAlg, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) ∧
    (∀ {k : ℕ} (e : Fin k → F.lieAlg),
      (∀ w : F.lieAlg, w.1 = linComb e (fun i ↦ frobInner (e i).1 w.1)) →
      ∀ {X Y : Matrix (Fin d) (Fin d) ℂ}, X ∈ F.lieAlg → Y ∈ F.lieAlg →
      (∑ a : Fin k, frobInner (e a).1 (lieBrack X (e a).1)) = 0 ∧
      (∑ a : Fin k, frobInner (lieBrack X (e a).1) (lieBrack Y (e a).1)) =
        F.c_R * frobInner X Y ∧
      (X ≠ 0 → 0 < ∑ a : Fin k, frobInner (lieBrack X (e a).1) (lieBrack X (e a).1))) ∧
    (∀ {k : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      (∀ A ∈ V, ∀ B ∈ V, A * B = B * A) →
      ∀ (eV : Fin k → V) {X Y : Matrix (Fin d) (Fin d) ℂ}, X ∈ V →
        (∑ a : Fin k, frobInner (lieBrack X (eV a).1) (lieBrack Y (eV a).1)) = 0) := by
  refine ⟨⟨Module.finrank ℝ F.lieAlg, exists_frobOrthonormal_basis F.lieAlg⟩,
    fun {k} e hspan {X Y} hX hY ↦ ?_,
    fun {k} V hab eV {X Y} hXV ↦ ?_⟩
  · have hskewX : Xᴴ = -X := F.hLie_skew X hX
    have htad : (∑ a : Fin k, frobInner (e a).1 (lieBrack X (e a).1)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have h := frobInner_commutator_skew hskewX (e a).1 (e a).1
        rw [frobInner_symm (X * (e a).1 - (e a).1 * X) (e a).1] at h
        unfold lieBrack
        linarith
    have hcas_eq : ∀ {A B : Matrix (Fin d) (Fin d) ℂ}, A ∈ F.lieAlg → B ∈ F.lieAlg →
        (∑ a : Fin k, frobInner (lieBrack A (e a).1) (lieBrack B (e a).1)) =
          F.c_R * frobInner A B := fun {A B} hA hB ↦ by
      have hterm : ∀ a : Fin k,
          frobInner (lieBrack A (e a).1) (lieBrack B (e a).1) =
            frobInner ((e a).1 * A - A * (e a).1) ((e a).1 * B - B * (e a).1) := fun a ↦ by
        have nA : lieBrack A (e a).1 = -((e a).1 * A - A * (e a).1) := by unfold lieBrack; abel
        have nB : lieBrack B (e a).1 = -((e a).1 * B - B * (e a).1) := by unfold lieBrack; abel
        rw [nA, nB, frobInner_neg_left, frobInner_neg_right, neg_neg]
      simp_rw [hterm]
      exact F.hKilling_prop e hspan A hA B hB
    refine ⟨htad, hcas_eq hX hY, fun hX_ne ↦ ?_⟩
    rw [hcas_eq hX hX, frobInner_self_eq_frobNorm_sq]
    have hfn_ne : frobNorm X ≠ 0 := fun h0 ↦ hX_ne (frobNorm_eq_zero.mp h0)
    exact mul_pos F.hc_R_pos (sq_pos_of_ne_zero hfn_ne)
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hc : lieBrack X (eV a).1 = 0 := by
      unfold lieBrack
      rw [hab X hXV (eV a).1 (eV a).2, sub_self]
    rw [hc, frobInner_zero_left]

/-- **`FQMC2c` (`faithfulOneLoopShift2`):**
    Representation-faithful dyadic 1-loop stiffness shift `faithfulOneLoopSlope F * Real.log 2`
    for any `F : FaithfulGaugeCarrier G d` (`(11 ln 2 / (24 π²)) * F.c_R > 0`). -/
def faithfulOneLoopShift2 {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : ℝ :=
  faithfulOneLoopSlope F * Real.log 2

private lemma faithfulOneLoopShift2_eq_mul_oneLoopBetaShift2_fqmc
    {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
    [MeasurableSpace G'] [BorelSpace G']
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (L : IsCompactConnectedSimpleLieGroup G') :
    faithfulOneLoopShift2 F = killingCouplingRatio F L * oneLoopBetaShift2 G' L := by
  have hk : killingRatio L ≠ 0 := (killingRatio_pos L).ne'
  unfold faithfulOneLoopShift2 faithfulOneLoopSlope killingCouplingRatio oneLoopBetaShift2
  calc (11 / (24 * Real.pi ^ 2)) * F.c_R * Real.log 2
      = (F.c_R / killingRatio L * killingRatio L) *
          (11 * Real.log 2 / (24 * Real.pi ^ 2)) := by
        rw [div_mul_cancel₀ _ hk]; ring
    _ = F.c_R / killingRatio L *
          ((11 * Real.log 2 / (24 * Real.pi ^ 2)) * killingRatio L) := by
        ring

private lemma inv_add_log2_sq_le_four_sub_inv_sqrt_fqmc {w : ℝ} (hw2 : 2 ≤ w) :
    1 / (w + Real.log 2) ^ 2 ≤
      4 * (1 / Real.sqrt w - 1 / Real.sqrt (w + Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_lo : (1 / 2 : ℝ) < Real.log 2 := by
    by_contra hle
    have hle' : Real.log 2 ≤ 1 / 2 := le_of_not_gt hle
    have hexp := Real.exp_le_exp.mpr hle'
    rw [Real.exp_log zero_lt_two] at hexp
    have h1 : (9 / 16 : ℝ) ≤ Real.exp (-7 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-7 / 16 : ℝ)]
    have h3 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hprod : Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hmul := mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  set d := Real.log 2
  have hw_pos : 0 < w := by linarith
  have hw' : 0 < w + d := by linarith
  set sw := Real.sqrt w
  set sv := Real.sqrt (w + d)
  have hsw : 0 < sw := Real.sqrt_pos.mpr hw_pos
  have hsv : 0 < sv := Real.sqrt_pos.mpr hw'
  have hsv_sq : sv ^ 2 = w + d := Real.sq_sqrt hw'.le
  have hsw_sq : sw ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hbase : d / (2 * (w + d) * sv) ≤ 1 / sw - 1 / sv := by
    have hd_eq : (sv - sw) * (sv + sw) = d := by nlinarith [hsv_sq, hsw_sq]
    have hden_pos : 0 < sw * sv * (sv + sw) := by positivity
    have hle_sv : sw ≤ sv := Real.sqrt_le_sqrt (by linarith)
    have hden_le : sw * sv * (sv + sw) ≤ 2 * (w + d) * sv := by
      have h1 : sw * sv ≤ w + d := by
        nlinarith [hsv_sq, mul_le_mul_of_nonneg_right hle_sv hsv.le]
      nlinarith
    have hdiv := div_le_div_of_nonneg_left hlog2.le hden_pos hden_le
    have hid : d / (sw * sv * (sv + sw)) = 1 / sw - 1 / sv := by
      have hs_ne : sv + sw ≠ 0 := (add_pos hsv hsw).ne'
      rw [← hd_eq]; field_simp [hsw.ne', hsv.ne', hs_ne]
    linarith
  have hsv_ge1 : 1 ≤ sv := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hden : 2 * (w + d) * sv ≤ 4 * d * (w + d) ^ 2 := by
    have h1 : sv ≤ w + d := by nlinarith [hsv_sq, hsv_ge1]
    have h2 : (2 : ℝ) ≤ 4 * d := by dsimp [d]; linarith
    calc 2 * (w + d) * sv ≤ 2 * (w + d) * (w + d) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (w + d) ^ 2 := by ring
      _ ≤ 4 * d * (w + d) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hstep : 1 / (w + d) ^ 2 ≤ (4 * d) / (2 * (w + d) * sv) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have heq4 : (4 * d) / (2 * (w + d) * sv) = 4 * (d / (2 * (w + d) * sv)) := by ring
  linarith

private lemma twoLoop_step_recursion_fqmc
    {c₁ c₂ C_pos δ₀ : ℝ} {u B βseq : ℕ → ℝ} (m : ℕ)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2)
    (hC_nn : 0 ≤ C_pos)
    (hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2)
    (hu_ge2 : ∀ n : ℕ, 2 ≤ u n)
    (hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n)
    (href : ∀ j : ℕ,
      |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))))
    (hδm : |δ₀| ≤ (1 / 4 : ℝ) * c₁)
    (hcap : (8 * c₁ + 16 * C_pos / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁)
    (h0_diff : βseq 0 - B m = δ₀)
    (hstep : ∀ k < m, (1 / 2 : ℝ) * B (m - k) ≤ βseq k →
      |βseq (k + 1) - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)| ≤ C_pos / (βseq k) ^ 2) :
    |βseq m - B 0| ≤
      |δ₀| + (8 * c₁ + 16 * C_pos / c₁ ^ 2) / Real.sqrt (u 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M_err : ℝ := 8 * c₁ + 16 * C_pos / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  have hu_mono : ∀ n : ℕ, u 0 ≤ u n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hu_step n]; linarith
  have hind : ∀ k ≤ m,
      |βseq k - B (m - k)| ≤
        |δ₀| + M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [h0_diff]
    | succ k ih =>
      intro hk1
      have hkm : k < m := Nat.lt_of_succ_le hk1
      have hprev := ih hkm.le
      set j := m - (k + 1)
      have hmj1 : m - k = j + 1 := by dsimp [j]; omega
      rw [hmj1] at hprev
      have hinv_le : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
          1 / Real.sqrt (u 0) := by
        have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
            (Real.sqrt_le_sqrt (hu_mono (j + 1)))
        have h2 : 0 ≤ 1 / Real.sqrt (u m) := by
          have := hu_ge2 m; positivity
        linarith
      have herr_half : |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ := by
        have hm_part : M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) ≤
            (1 / 4 : ℝ) * c₁ := by
          calc M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m))
              ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left hinv_le hM_nn
            _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
            _ ≤ (1 / 4 : ℝ) * c₁ := hcap
        linarith [hprev, hδm, hm_part]
      have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
        have h1 : c₁ * 2 ≤ c₁ * u (j + 1) :=
          mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
        linarith [hB_ge (j + 1)]
      have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
        linarith [hBj1_ge2c, (abs_le.mp herr_half).1]
      have hβ_half_mk : (1 / 2 : ℝ) * B (m - k) ≤ βseq k := by rwa [hmj1]
      have hrk := hstep k hkm hβ_half_mk
      have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
      have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) (hB_ge (j + 1))
      have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ βseq k :=
        (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
      have hβ_pos : 0 < βseq k := lt_of_lt_of_le (by positivity) hβ_cu
      have hr3_raw := inv_add_log2_sq_le_four_sub_inv_sqrt_fqmc (hu_ge2 j)
      rw [← hu_step j] at hr3_raw
      let Δs : ℝ := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
      have hr3 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := hr3_raw
      have hlip : |c₂ * (1 / B (j + 1) - 1 / βseq k)| ≤ 4 * c₁ * Δs := by
        have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / βseq k) =
            c₂ * (βseq k - B (j + 1)) / (B (j + 1) * βseq k) := by
          field_simp [hBj1_pos.ne', hβ_pos.ne']
        rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hc₂_pos,
          abs_of_pos (mul_pos hBj1_pos hβ_pos)]
        have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * βseq k := by
          have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
          linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
            (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
        have hnum : c₂ * |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
          have herr_c1 : |βseq k - B (j + 1)| ≤ c₁ := by linarith
          calc c₂ * |βseq k - B (j + 1)| ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
                mul_le_mul hc₂_le herr_c1 (abs_nonneg _) (by positivity)
            _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
        have hs1 : c₂ * |βseq k - B (j + 1)| / (B (j + 1) * βseq k) ≤
            ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
            c₁ * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
        rw [hsimp] at hs1
        exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
      have hrem_bd : C_pos / (βseq k) ^ 2 ≤ (16 * C_pos / c₁ ^ 2) * Δs := by
        have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ (βseq k) ^ 2 := by
          have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
          linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
            (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
        have hs1 : C_pos / (βseq k) ^ 2 ≤ C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
          div_le_div_of_nonneg_left hC_nn (by positivity) hsq
        have hsimp : C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
            (4 * C_pos / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by
          field_simp [hc₁.ne', huj1_pos.ne']
        rw [hsimp] at hs1
        exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring))
      have hδB : |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤ 4 * c₁ * Δs := href j
      let r_step := βseq (k + 1) - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)
      let δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
      have hdecomp : βseq (k + 1) - B j =
          (βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step + δ_ref := by
        dsimp [r_step, δ_ref]; ring
      have htri : |βseq (k + 1) - B j| ≤
          |βseq k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / βseq k)| +
            |r_step| + |δ_ref| := by
        rw [hdecomp]
        linarith [abs_add_le
            ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k) + r_step) δ_ref,
          abs_add_le ((βseq k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / βseq k)) r_step,
          abs_add_le (βseq k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / βseq k))]
      calc |βseq (k + 1) - B j|
          ≤ |βseq k - B (j + 1)| + M_err * Δs := by
            dsimp [M_err]; linarith [htri, hlip, hrk, hrem_bd, hδB]
        _ ≤ |δ₀| + M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
            linarith [hprev]
        _ = |δ₀| + M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
            dsimp [Δs]; ring
  have hm_bd := hind m le_rfl
  simp only [Nat.sub_self] at hm_bd
  have hpos_um : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
  calc |βseq m - B 0|
      ≤ |δ₀| + M_err * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm_bd
    _ ≤ |δ₀| + M_err * (1 / Real.sqrt (u 0)) := by
        linarith [mul_le_mul_of_nonneg_left
          (show 1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) by linarith) hM_nn]
    _ = |δ₀| + M_err / Real.sqrt (u 0) := by rw [mul_one_div]

/-- **`FQMC2d` (`faithful_nielsenHughes_dyadic_shift_and_exit_landing`):**
    1. `0 < faithfulOneLoopShift2 F` and Nielsen–Hughes `(4 - 1/3) * (ln 2 / (8 π²)) * F.c_R =
       faithfulOneLoopShift2 F`;
    2. Exact covariance `faithfulOneLoopShift2 F_sc = killingCouplingRatio F_sc L *
       oneLoopBetaShift2 G L` and `Spin(4k)` Dirac `1 / 2` factor;
    3. `m`-step downward running from `faithfulTwoLoopBetaSchedule F β_exit δβ m` into an
       `m`-independent window around `faithfulTwoLoopTargetCenter F β_exit`. -/
theorem faithful_nielsenHughes_dyadic_shift_and_exit_landing
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) :
    0 < faithfulOneLoopShift2 F ∧
    ((4 : ℝ) - 1 / 3) * (Real.log 2 / (8 * Real.pi ^ 2)) * F.c_R =
      faithfulOneLoopShift2 F ∧
    (-(1 / 2 : ℝ) *
        Matrix.trace (((2 : ℝ) • lorentzSpin1Gen 0 1) * ((2 : ℝ) • lorentzSpin1Gen 0 1)) -
        ((4 - 2 : ℝ) * (1 / 6 : ℝ))) *
      (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) *
      F.c_R = faithfulOneLoopShift2 F ∧
    (∀ {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
      [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
      [MeasurableSpace G'] [BorelSpace G']
      (L : IsCompactConnectedSimpleLieGroup G'),
      faithfulOneLoopShift2 F = killingCouplingRatio F L * oneLoopBetaShift2 G' L) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k),
      faithfulOneLoopShift2 (spin4kDiracFaithfulCarrier k hk) =
        (1 / 2 : ℝ) *
          oneLoopBetaShift2 (Spin4kGroup k) (spin4kIsCompactConnectedSimpleLieGroup k hk)) ∧
    (∀ {β_exit C_rem : ℝ} (δβ : ℕ → ℝ) (m : ℕ) (βseq : ℕ → ℝ),
      2 * faithfulOneLoopSlope F ≤ β_exit →
      |δβ m| ≤ (1 / 4 : ℝ) * faithfulOneLoopSlope F →
      (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
          Real.sqrt (β_exit / faithfulOneLoopSlope F) ≤
        (1 / 4 : ℝ) * faithfulOneLoopSlope F →
      βseq 0 = faithfulTwoLoopBetaSchedule F β_exit δβ m →
      (∀ k < m,
        (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_exit (fun _ ↦ 0) (m - k) ≤ βseq k →
        |βseq (k + 1) - (βseq k - faithfulOneLoopShift2 F -
            ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / βseq k)| ≤
          max C_rem 0 / (βseq k) ^ 2) →
      |βseq m - faithfulTwoLoopTargetCenter F β_exit| ≤
        |δβ m| +
          (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
            Real.sqrt (β_exit / faithfulOneLoopSlope F) ∧
      |βseq m - faithfulTwoLoopTargetCenter F β_exit| ≤
        (1 / 2 : ℝ) * faithfulOneLoopSlope F) := by
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope F := by unfold faithfulOneLoopSlope; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hnh_alg : ((4 : ℝ) - 1 / 3) * (Real.log 2 / (8 * Real.pi ^ 2)) * F.c_R =
      faithfulOneLoopShift2 F := by
    unfold faithfulOneLoopShift2 faithfulOneLoopSlope
    ring
  have hnh_int : (-(1 / 2 : ℝ) *
        Matrix.trace (((2 : ℝ) • lorentzSpin1Gen 0 1) * ((2 : ℝ) • lorentzSpin1Gen 0 1)) -
        ((4 - 2 : ℝ) * (1 / 6 : ℝ))) *
      (∫ k in (1 / 2 : ℝ)..1, (2 * Real.pi ^ 2 / (2 * Real.pi) ^ 4) * k⁻¹) *
      F.c_R = faithfulOneLoopShift2 F := by
    rw [(nielsenHughes_spin1_minus_orbital_eq_11_div_3 (μ := 0) (ν := 1) (by decide)).2]
    have hsh := dyadic_4d_momentum_shell_integral (Λ := 1) one_pos
    rw [hsh]
    unfold faithfulOneLoopShift2 faithfulOneLoopSlope
    ring
  have hspin : ∀ (k : ℕ) (hk : 2 ≤ k),
      faithfulOneLoopShift2 (spin4kDiracFaithfulCarrier k hk) =
        (1 / 2 : ℝ) *
          oneLoopBetaShift2 (Spin4kGroup k) (spin4kIsCompactConnectedSimpleLieGroup k hk) :=
    fun k hk ↦ by
      rw [faithfulOneLoopShift2_eq_mul_oneLoopBetaShift2_fqmc
          (spin4kDiracFaithfulCarrier k hk) (spin4kIsCompactConnectedSimpleLieGroup k hk),
        (spin4k_killingRatio_eq_two_mul_dirac_and_slope_half k hk).2.1]
  refine ⟨hpos, hnh_alg, hnh_int,
    fun L ↦ faithfulOneLoopShift2_eq_mul_oneLoopBetaShift2_fqmc F L, hspin, ?_⟩
  intro β_exit C_rem δβ m βseq hβc hδm hcap h0 hstep
  let c₁ := faithfulOneLoopSlope F
  let c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  let u := fun n : ℕ ↦ β_exit / c₁ + (n : ℝ) * Real.log 2
  let B := fun n : ℕ ↦ faithfulTwoLoopBetaSchedule F β_exit (fun _ ↦ 0) n
  obtain ⟨href, _, _⟩ := faithfulTwoLoop_step_drift_telescope F hβc m
  have hu0_eq : u 0 = β_exit / c₁ := by dsimp [u]; simp
  have hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2 := fun n ↦ by
    dsimp [u]; push_cast; ring
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have hdiv : 2 ≤ β_exit / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    dsimp [B, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hln : 0 < Real.log (β_exit / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_exit / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h1 : c₁ * (β_exit / c₁ + (n : ℝ) * Real.log 2) =
        β_exit + (n : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_left_comm]
    linarith
  have hd_hi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hp2 := pow_le_pow_left₀ (by norm_num) ha 2
    have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hp2
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
    dsimp [c₂]
    have m1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
    exact m1.trans (by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁))
  have h0_diff : βseq 0 - B m = δβ m := by
    rw [h0]
    dsimp [B]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only; ring
  have hcap_u0 : (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁ := by
    rwa [hu0_eq]
  have hmain_u0 := twoLoop_step_recursion_fqmc m hc₁ hc₂_pos hc₂_le (le_max_right C_rem 0)
    hu_step hu_ge2 hB_ge href hδm hcap_u0 h0_diff hstep
  rw [hu0_eq] at hmain_u0
  exact ⟨hmain_u0, hmain_u0.trans (by linarith [hδm, hcap])⟩

/-! ## Section 3 (`FQMC3`): `SU(2)` Exit-Volume Global-`L¹` Falsifier & Mandatory Cover `Ξ_cover` -/

private lemma c_R_eq_killingRatio_of_lieAlg_eq_fqmc
    {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    {d : ℕ} (F : FaithfulGaugeCarrier G₁ d)
    (L : IsCompactConnectedSimpleLieGroup G₂)
    (hd : d = L.repDim)
    (h_eq : F.lieAlg = hd ▸ lieTangent (carrierRange L) (isClosed_carrierRange L)) :
    F.c_R = killingRatio L := by
  subst hd
  have hne_bot : F.lieAlg ≠ ⊥ := by
    intro hbot
    have hdim := F.hLie_dim
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let Φ : F.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L) :=
    LinearEquiv.ofEq F.lieAlg (lieTangent (carrierRange L) (isClosed_carrierRange L)) h_eq
  have hmatch := killingMatched_frobNorm_sq_eq F L Φ (fun _ _ ↦ rfl) ⟨X₀, hX₀_mem⟩
  change F.c_R * frobNorm X₀ ^ 2 = killingRatio L * frobNorm X₀ ^ 2 at hmatch
  have hfn_ne : frobNorm X₀ ≠ 0 := fun h0 ↦ hX₀_ne (frobNorm_eq_zero.mp h0)
  exact mul_right_cancel₀ (pow_ne_zero 2 hfn_ne) hmatch

private lemma nat_cast_le_two_pow_fqmc (s : ℕ) : (s : ℝ) ≤ (2 : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- **`FQMC3a` (`su2_exitVolume_globalPeierls_blowup_and_wrapping_superexp`):**
    1. On `SUNGroup 2` (`F₂ := sunFaithfulGaugeCarrier 2 (by decide)`), `F₂.c_R = 4` and
       `faithfulOneLoopSlope F₂ = 11 / (6 * Real.pi ^ 2) < 1 / 5`;
    2. Consequently, at correlation-length exit box side `exp(H / faithfulOneLoopSlope F₂) ≤ M₀`,
       even the full maximal single-plaquette Peierls penalty `exp(-4 * H)` (`δ_max = 4` on `d = 2`)
       multiplied by `M₀⁴` satisfies `exp(16 * H) ≤ (M₀ : ℝ) ^ 4 * exp(-4 * H)` (`→ +∞`),
       falsifying global-`L¹` routing of non-wrapping bad-cell polymers;
    3. Conversely, torus-wrapping polymers at UV step `s` (`span ≥ 2^s * M₀`) satisfy the
       double-exponential bound `(M₀ : ℝ) ^ 4 * 16 ^ s * exp(-κ * (2 ^ s * M₀)) ≤
       (16 / κ) ^ 4 * exp(-(κ / 4) * (2 ^ s * M₀))` whenever `0 < κ` and
       `8 * Real.log 2 ≤ κ * (M₀ : ℝ)`. -/
theorem su2_exitVolume_globalPeierls_blowup_and_wrapping_superexp :
    let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
    F₂.c_R = 4 ∧
    faithfulOneLoopSlope F₂ = 11 / (6 * Real.pi ^ 2) ∧
    faithfulOneLoopSlope F₂ < 1 / 5 ∧
    (∀ {H : ℝ} {M₀ : ℕ},
      0 < H →
      Real.exp (H / faithfulOneLoopSlope F₂) ≤ (M₀ : ℝ) →
      Real.exp (16 * H) ≤ (M₀ : ℝ) ^ 4 * Real.exp (-4 * H)) ∧
    (∀ {κ : ℝ} {M₀ s : ℕ},
      0 < κ →
      8 * Real.log 2 ≤ κ * (M₀ : ℝ) →
      (M₀ : ℝ) ^ 4 * (16 : ℝ) ^ s * Real.exp (-κ * ((2 : ℝ) ^ s * (M₀ : ℝ))) ≤
        (16 / κ) ^ 4 * Real.exp (-(κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ)))) := by
  intro F₂
  let L₂ := su2IsCompactConnectedSimpleLieGroup
  have hrange₂ : carrierRange (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) =
      carrierRange L₂ := by
    ext u
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, g.2⟩, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨⟨g.1, g.2⟩, rfl⟩
  have hlie₂ : F₂.lieAlg = lieTangent (carrierRange L₂) (isClosed_carrierRange L₂) := by
    change lieTangent (carrierRange (sunIsCompactConnectedSimpleLieGroup 2 (by decide)))
        (isClosed_carrierRange (sunIsCompactConnectedSimpleLieGroup 2 (by decide))) =
      lieTangent (carrierRange L₂) (isClosed_carrierRange L₂)
    ext X
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂ ▸ h2 t⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun t ↦ hrange₂.symm ▸ h2 t⟩
  have hcR : F₂.c_R = 4 :=
    (c_R_eq_killingRatio_of_lieAlg_eq_fqmc F₂ L₂ rfl hlie₂).trans killingRatio_su2_eq_kappaFund.1
  have hsl_eq : faithfulOneLoopSlope F₂ = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope
    rw [hcR]; ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsl_pos : 0 < faithfulOneLoopSlope F₂ := by
    rw [hsl_eq]; positivity
  have hsl_lt : faithfulOneLoopSlope F₂ < 1 / 5 := by
    rw [hsl_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hpi_lo]
  refine ⟨hcR, hsl_eq, hsl_lt, fun {H M₀} hH hM₀ ↦ ?_, fun {κ M₀ s} hκ hM₀_log ↦ ?_⟩
  · have h5H : 5 * H < H / faithfulOneLoopSlope F₂ := by
      rw [lt_div_iff₀ hsl_pos]
      nlinarith [hsl_lt]
    have hM4 : Real.exp (20 * H) ≤ (M₀ : ℝ) ^ 4 := by
      have hexp4 : (Real.exp (H / faithfulOneLoopSlope F₂)) ^ 4 =
          Real.exp (4 * (H / faithfulOneLoopSlope F₂)) := by
        rw [← Real.exp_nat_mul]; norm_num
      calc Real.exp (20 * H)
          ≤ Real.exp (4 * (H / faithfulOneLoopSlope F₂)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (H / faithfulOneLoopSlope F₂)) ^ 4 := hexp4.symm
        _ ≤ (M₀ : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hM₀ 4
    calc Real.exp (16 * H)
        = Real.exp (20 * H) * Real.exp (-4 * H) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (M₀ : ℝ) ^ 4 * Real.exp (-4 * H) :=
          mul_le_mul_of_nonneg_right hM4 (Real.exp_pos _).le
  · have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hM_le : (M₀ : ℝ) ≤ (16 / κ) * Real.exp ((κ / 16) * (M₀ : ℝ)) := by
      have h1 : (κ / 16) * (M₀ : ℝ) ≤ Real.exp ((κ / 16) * (M₀ : ℝ)) := by
        linarith [Real.add_one_le_exp ((κ / 16) * (M₀ : ℝ))]
      calc (M₀ : ℝ) = (16 / κ) * ((κ / 16) * (M₀ : ℝ)) := by field_simp [hκ.ne']
        _ ≤ (16 / κ) * Real.exp ((κ / 16) * (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hM4_le : (M₀ : ℝ) ^ 4 ≤
        (16 / κ) ^ 4 * Real.exp ((κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ))) := by
      have hp4 := pow_le_pow_left₀ (Nat.cast_nonneg M₀) hM_le 4
      rw [mul_pow, ← Real.exp_nat_mul] at hp4
      have hexp_mono : Real.exp ((4 : ℕ) * ((κ / 16) * (M₀ : ℝ))) ≤
          Real.exp ((κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hM_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
        have hκM_nn : 0 ≤ (κ / 4) * (M₀ : ℝ) := mul_nonneg (by positivity) hM_nn
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h2s_ge1 hκM_nn]
      exact hp4.trans (mul_le_mul_of_nonneg_left hexp_mono (by positivity))
    have h16_le : (16 : ℝ) ^ s ≤ Real.exp ((κ / 2) * ((2 : ℝ) ^ s * (M₀ : ℝ))) := by
      have h16_eq : (16 : ℝ) ^ s = Real.exp ((s : ℝ) * (4 * Real.log 2)) := by
        have h16 : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
          have h24 : (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by
            rw [Real.log_pow]; norm_num
          rw [h24, Real.exp_log (by positivity)]; norm_num
        conv_lhs => rw [h16]
        rw [← Real.exp_nat_mul]
      rw [h16_eq]
      refine Real.exp_le_exp.mpr ?_
      have hlog_pos : 0 < 4 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
      have hkm_ge : 4 * Real.log 2 ≤ (κ / 2) * (M₀ : ℝ) := by linarith
      calc (s : ℝ) * (4 * Real.log 2)
          ≤ (2 : ℝ) ^ s * (4 * Real.log 2) :=
            mul_le_mul_of_nonneg_right (nat_cast_le_two_pow_fqmc s) hlog_pos.le
        _ ≤ (2 : ℝ) ^ s * ((κ / 2) * (M₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hkm_ge (by positivity)
        _ = (κ / 2) * ((2 : ℝ) ^ s * (M₀ : ℝ)) := by ring
    have hm12 := mul_le_mul hM4_le h16_le (by positivity) (by positivity)
    calc (M₀ : ℝ) ^ 4 * (16 : ℝ) ^ s * Real.exp (-κ * ((2 : ℝ) ^ s * (M₀ : ℝ)))
        ≤ ((16 / κ) ^ 4 * Real.exp ((κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ))) *
            Real.exp ((κ / 2) * ((2 : ℝ) ^ s * (M₀ : ℝ)))) *
            Real.exp (-κ * ((2 : ℝ) ^ s * (M₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hm12 (Real.exp_pos _).le
      _ = (16 / κ) ^ 4 * (Real.exp ((κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ))) *
            Real.exp ((κ / 2) * ((2 : ℝ) ^ s * (M₀ : ℝ))) *
            Real.exp (-κ * ((2 : ℝ) ^ s * (M₀ : ℝ)))) := by ring
      _ = (16 / κ) ^ 4 * Real.exp (-(κ / 4) * ((2 : ℝ) ^ s * (M₀ : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

local instance instFintypeSite4D_fqmc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Fintype (Site4D N) :=
  inferInstance

local instance instDecidableEqSite4D_fqmc {N : Fin 4 → ℕ} :
    DecidableEq (Site4D N) :=
  Fintype.decidablePiFintype

local instance instFintypeFinsetSite4D_fqmc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Fintype (Finset (Site4D N)) :=
  Finset.fintype

local instance instDecidableEqFinsetSite4D_fqmc {N : Fin 4 → ℕ} :
    DecidableEq (Finset (Site4D N)) :=
  Finset.decidableEq

local instance instFintypeFinsetFinsetSite4D_fqmc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Fintype (Finset (Finset (Site4D N))) :=
  Finset.fintype

local instance instDecidableEqFinsetFinsetSite4D_fqmc {N : Fin 4 → ℕ} :
    DecidableEq (Finset (Finset (Site4D N))) :=
  Finset.decidableEq

private def isMandatoryCoverPred_fqmc {N : Fin 4 → ℕ} (D : Finset (Site4D N))
    (𝒞 : Finset (Finset (Site4D N))) : Prop :=
  (∀ γ ∈ 𝒞, (γ ∩ D).Nonempty) ∧
  (∀ γ₁ ∈ 𝒞, ∀ γ₂ ∈ 𝒞, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) ∧
  D ⊆ 𝒞.biUnion id

private local instance instDecidableIsMandatoryCoverPred_fqmc {N : Fin 4 → ℕ}
    (D : Finset (Site4D N)) (𝒞 : Finset (Finset (Site4D N))) :
    Decidable (isMandatoryCoverPred_fqmc D 𝒞) := by
  unfold isMandatoryCoverPred_fqmc
  haveI d1 : Decidable (∀ γ ∈ 𝒞, (γ ∩ D).Nonempty) := Finset.decidableDforallFinset
  haveI d2 : ∀ γ₁ : Finset (Site4D N), Decidable (∀ γ₂ ∈ 𝒞, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) :=
    fun _ ↦ Finset.decidableDforallFinset
  haveI d3 : Decidable (∀ γ₁ ∈ 𝒞, ∀ γ₂ ∈ 𝒞, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) :=
    Finset.decidableDforallFinset
  haveI d4 : Decidable (D ⊆ 𝒞.biUnion id) := inferInstance
  haveI d24 : Decidable ((∀ γ₁ ∈ 𝒞, ∀ γ₂ ∈ 𝒞, γ₁ ≠ γ₂ → Disjoint γ₁ γ₂) ∧ D ⊆ 𝒞.biUnion id) :=
    instDecidableAnd
  exact instDecidableAnd

/-- **`FQMC3b` (`mandatoryCovers4D`):**
    Family of pairwise-disjoint seeded polymer covers `𝒞 : Finset (Finset (Site4D N))` of bad-cell
    region `D : Finset (Site4D N)` (`Reading Log §§48.2, 53.16`): every `γ ∈ 𝒞` intersects `D`,
    distinct `γ₁, γ₂ ∈ 𝒞` are disjoint, and `D ⊆ 𝒞.biUnion id`. -/
def mandatoryCovers4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (D : Finset (Site4D N)) :
    Finset (Finset (Finset (Site4D N))) :=
  Finset.univ.filter (isMandatoryCoverPred_fqmc D)

/-- **`FQMC3c` (`mandatoryCoverSum4D`):**
    Mandatory-cover partition sum `Ξ_cover(D, w) = ∑_{𝒞 ∈ mandatoryCovers4D N D} ∏_{γ ∈ 𝒞} w γ`
    (retaining signed fluctuation weights without taking logarithms of signed sums). -/
def mandatoryCoverSum4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (D : Finset (Site4D N))
    (w : Finset (Site4D N) → ℝ) : ℝ :=
  ∑ 𝒞 ∈ mandatoryCovers4D N D, ∏ γ ∈ 𝒞, w γ

/-- **`FQMC3d` (`mandatoryCover_empty_and_disjoint_split`):**
    1. Pure small-field identity: `mandatoryCovers4D N ∅ = {∅}` and `mandatoryCoverSum4D N ∅ w = 1`;
    2. Exact algebraic decomposition into non-wrapping (`∀ γ ∈ 𝒞, torusSpan4D N γ ≤ r₀`) plus
       wrapping (`∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ`) covers with zero `Real.log`;
    3. Pinned-seed wrapping majorant bounding the wrapping sum by
       `∑_{x₀ ∈ D} ∑_{γ₀ ∋ x₀, span ≥ r₀ + 1} |w γ₀| * mandatoryCoverSum4D N (D \ γ₀) |w|`. -/
theorem mandatoryCover_empty_and_disjoint_split
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (D : Finset (Site4D N))
    (r₀ : ℕ) (w : Finset (Site4D N) → ℝ) :
    mandatoryCovers4D N ∅ = {∅} ∧
    mandatoryCoverSum4D N ∅ w = 1 ∧
    mandatoryCoverSum4D N D w =
      (∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∀ γ ∈ 𝒞, torusSpan4D N γ ≤ r₀),
          ∏ γ ∈ 𝒞, w γ) +
        (∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ),
          ∏ γ ∈ 𝒞, w γ) ∧
    |∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ),
        ∏ γ ∈ 𝒞, w γ| ≤
      ∑ x₀ ∈ D,
        ∑ γ₀ ∈ Finset.univ.filter (fun γ : Finset (Site4D N) ↦
            x₀ ∈ γ ∧ r₀ + 1 ≤ torusSpan4D N γ),
          |w γ₀| * mandatoryCoverSum4D N (D \ γ₀) (fun γ ↦ |w γ|) := by
  have hemp : mandatoryCovers4D N ∅ = {∅} := by
    ext 𝒞
    simp only [mandatoryCovers4D, isMandatoryCoverPred_fqmc, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.inter_empty, Finset.not_nonempty_empty, Finset.empty_subset, and_true,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, _⟩
      exact Finset.eq_empty_of_forall_notMem h1
    · rintro rfl
      simp
  have hsum_emp : mandatoryCoverSum4D N ∅ w = 1 := by
    unfold mandatoryCoverSum4D
    rw [hemp, Finset.sum_singleton, Finset.prod_empty]
  have hsplit : mandatoryCoverSum4D N D w =
      (∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∀ γ ∈ 𝒞, torusSpan4D N γ ≤ r₀),
          ∏ γ ∈ 𝒞, w γ) +
        (∑ 𝒞 ∈ (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ),
          ∏ γ ∈ 𝒞, w γ) := by
    unfold mandatoryCoverSum4D
    rw [← Finset.sum_filter_add_sum_filter_not (mandatoryCovers4D N D)
      (fun 𝒞 ↦ ∀ γ ∈ 𝒞, torusSpan4D N γ ≤ r₀)]
    congr 2
    ext 𝒞
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    push Not
    exact exists_congr fun γ ↦ and_congr_right fun _ ↦ Nat.lt_iff_add_one_le
  refine ⟨hemp, hsum_emp, hsplit, ?_⟩
  let S_wrap := (mandatoryCovers4D N D).filter (fun 𝒞 ↦ ∃ γ ∈ 𝒞, r₀ + 1 ≤ torusSpan4D N γ)
  let Pabs : Finset (Finset (Site4D N)) → ℝ := fun 𝒞 ↦ ∏ γ ∈ 𝒞, |w γ|
  have hP_nn : ∀ 𝒞, 0 ≤ Pabs 𝒞 := fun 𝒞 ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  let F_long : Site4D N → Finset (Finset (Site4D N)) := fun x₀ ↦
    Finset.univ.filter (fun γ : Finset (Site4D N) ↦ x₀ ∈ γ ∧ r₀ + 1 ≤ torusSpan4D N γ)
  have h1 : |∑ 𝒞 ∈ S_wrap, ∏ γ ∈ 𝒞, w γ| ≤ ∑ 𝒞 ∈ S_wrap, Pabs 𝒞 :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun 𝒞 _ ↦ Finset.abs_prod _ _)
  have h2 : ∀ 𝒞 ∈ S_wrap,
      Pabs 𝒞 ≤ ∑ x₀ ∈ D, ∑ γ₀ ∈ F_long x₀, (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) := by
    intro 𝒞 h𝒞
    obtain ⟨hmem_mc, ⟨γ₀, hγ₀_mem, hγ₀_span⟩⟩ := Finset.mem_filter.mp h𝒞
    obtain ⟨hseed, _, _⟩ := (Finset.mem_filter.mp hmem_mc).2
    obtain ⟨x₀, hx₀_inter⟩ := hseed γ₀ hγ₀_mem
    obtain ⟨hx₀_γ, hx₀_D⟩ := Finset.mem_inter.mp hx₀_inter
    have hγ₀_F : γ₀ ∈ F_long x₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_γ, hγ₀_span⟩
    have h_inner : Pabs 𝒞 ≤ ∑ γ ∈ F_long x₀, (if γ ∈ 𝒞 then Pabs 𝒞 else 0) := by
      calc Pabs 𝒞
          = (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) := by simp [hγ₀_mem]
        _ ≤ ∑ γ ∈ F_long x₀, (if γ ∈ 𝒞 then Pabs 𝒞 else 0) :=
            Finset.single_le_sum (f := fun γ ↦ if γ ∈ 𝒞 then Pabs 𝒞 else 0)
              (fun γ _ ↦ by split_ifs <;> [exact hP_nn 𝒞; exact le_rfl]) hγ₀_F
    exact h_inner.trans (Finset.single_le_sum
      (f := fun x ↦ ∑ γ ∈ F_long x, (if γ ∈ 𝒞 then Pabs 𝒞 else 0))
      (fun x _ ↦ Finset.sum_nonneg fun γ _ ↦ by split_ifs <;> [exact hP_nn 𝒞; exact le_rfl])
      hx₀_D)
  have h3 : (∑ 𝒞 ∈ S_wrap, Pabs 𝒞) ≤
      ∑ x₀ ∈ D, ∑ γ₀ ∈ F_long x₀, ∑ 𝒞 ∈ S_wrap, (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) := by
    calc (∑ 𝒞 ∈ S_wrap, Pabs 𝒞)
        ≤ ∑ 𝒞 ∈ S_wrap, ∑ x₀ ∈ D, ∑ γ₀ ∈ F_long x₀, (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) :=
          Finset.sum_le_sum h2
      _ = ∑ x₀ ∈ D, ∑ 𝒞 ∈ S_wrap, ∑ γ₀ ∈ F_long x₀, (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) :=
          Finset.sum_comm
      _ = ∑ x₀ ∈ D, ∑ γ₀ ∈ F_long x₀, ∑ 𝒞 ∈ S_wrap, (if γ₀ ∈ 𝒞 then Pabs 𝒞 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  refine h1.trans (h3.trans ?_)
  refine Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun γ₀ _ ↦ ?_
  rw [← Finset.sum_filter]
  let S_pin := S_wrap.filter (fun 𝒞 ↦ γ₀ ∈ 𝒞)
  have herase_mem : ∀ 𝒞 ∈ S_pin, 𝒞.erase γ₀ ∈ mandatoryCovers4D N (D \ γ₀) := by
    intro 𝒞 h𝒞
    obtain ⟨h𝒞_wrap, hγ₀_𝒞⟩ := Finset.mem_filter.mp h𝒞
    have hmc_pred : isMandatoryCoverPred_fqmc D 𝒞 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp h𝒞_wrap).1).2
    obtain ⟨hseed, hdisj, hcov⟩ := hmc_pred
    unfold mandatoryCovers4D
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold isMandatoryCoverPred_fqmc
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ_er
      obtain ⟨hγ_ne, hγ_𝒞⟩ := Finset.mem_erase.mp hγ_er
      obtain ⟨z, hz⟩ := hseed γ hγ_𝒞
      obtain ⟨hz_γ, hz_D⟩ := Finset.mem_inter.mp hz
      have hz_not : z ∉ γ₀ := Finset.disjoint_left.mp (hdisj γ hγ_𝒞 γ₀ hγ₀_𝒞 hγ_ne) hz_γ
      exact ⟨z, Finset.mem_inter.mpr ⟨hz_γ, Finset.mem_sdiff.mpr ⟨hz_D, hz_not⟩⟩⟩
    · intro γ₁ h1_er γ₂ h2_er hne
      exact hdisj γ₁ (Finset.mem_of_mem_erase h1_er) γ₂ (Finset.mem_of_mem_erase h2_er) hne
    · intro y hy
      obtain ⟨hy_D, hy_not⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨γ, hγ_𝒞, hy_γ⟩ := Finset.mem_biUnion.mp (hcov hy_D)
      have hne : γ ≠ γ₀ := fun heq ↦ hy_not (heq ▸ hy_γ)
      exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_erase.mpr ⟨hne, hγ_𝒞⟩, hy_γ⟩
  have herase_inj : ∀ 𝒞₁ ∈ S_pin, ∀ 𝒞₂ ∈ S_pin, 𝒞₁.erase γ₀ = 𝒞₂.erase γ₀ → 𝒞₁ = 𝒞₂ := by
    intro 𝒞₁ h1_p 𝒞₂ h2_p heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h1_p).2, heq,
      Finset.insert_erase (Finset.mem_filter.mp h2_p).2]
  have hprod_fac : ∀ 𝒞 ∈ S_pin, Pabs 𝒞 = |w γ₀| * Pabs (𝒞.erase γ₀) := fun 𝒞 h𝒞 ↦
    (Finset.mul_prod_erase 𝒞 (fun γ ↦ |w γ|) (Finset.mem_filter.mp h𝒞).2).symm
  calc (∑ 𝒞 ∈ S_pin, Pabs 𝒞)
      = ∑ 𝒞 ∈ S_pin, |w γ₀| * Pabs (𝒞.erase γ₀) := Finset.sum_congr rfl hprod_fac
    _ = |w γ₀| * ∑ 𝒞 ∈ S_pin, Pabs (𝒞.erase γ₀) := (Finset.mul_sum _ _ _).symm
    _ = |w γ₀| * ∑ 𝒞' ∈ S_pin.image (fun 𝒞 ↦ 𝒞.erase γ₀), Pabs 𝒞' := by
        rw [Finset.sum_image herase_inj]
    _ ≤ |w γ₀| * ∑ 𝒞' ∈ mandatoryCovers4D N (D \ γ₀), Pabs 𝒞' := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun 𝒞' h𝒞' ↦ by
            obtain ⟨𝒞, h𝒞, rfl⟩ := Finset.mem_image.mp h𝒞'
            exact herase_mem 𝒞 h𝒞)
          (fun 𝒞' _ _ ↦ hP_nn 𝒞')
    _ = |w γ₀| * mandatoryCoverSum4D N (D \ γ₀) (fun γ ↦ |w γ|) := rfl

/-! ## Section 4 (`FQMC4`): Volume-Free `SPLR4` Patch Routing & `Layer1UnbContract` Weld -/

local instance instNeZeroBoxHalf_fqmc (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFull_fqmc (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroDyadicOne_fqmc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    ∀ μ : Fin 4, NeZero (dyadicGrid N 1 μ) := fun μ ↦
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩

/-- **`FQMC4a` (`nonWrappingPolymer_to_generalRangeExitTube`):**
    Welds `SPLR4e`–`SPLR4f` (`shortPolymerToPatch4D_sum_eq`, `shortPolymerToPatch4D_sup_and_osc_le`)
    with `FCSI4a`–`FCSI4b` (`GeneralRangeCoupledExitTheory`, `InGeneralRangeCoupledExitTube`):
    on `3 * r₀ + 1 ≤ M₀` (`2 ≤ r₀`), coarse-shift-invariant fine polymers (`sitePolymerNorm ≤
    B_site`) decompose into `localPatchAction4D Φ_loc` with `M₀`-independent ceiling
    `B_Φ = 16 * B_site` plus wrapping coarse polymers (`span ≥ r₀ + 1`) and wrapping-only
    `linkHaar4D` `L¹` remainders. -/
theorem nonWrappingPolymer_to_generalRangeExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀) (hM₀ : 3 * r₀ + 1 ≤ M₀)
    (B_site β_lo β_hi C_rect β_eff c_rect β_bare z_half : ℝ)
    (hB_site : 0 ≤ B_site)
    (hβ_lo : β_lo ≤ β_eff) (hβ_hi : β_eff ≤ β_hi) (hrect : |c_rect| ≤ C_rect)
    (hβ_bare : 0 ≤ β_bare) (hz_half : 0 < z_half)
    (sharpnesses : List ℝ) (hsharp_pos : ∀ a ∈ sharpnesses, 0 < a)
    (W_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) → (Link4D (boxHalf4D M₀) → G) → ℝ)
    (K_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) → ℝ)
    (W_f : Finset (Site4D (dyadicGrid (boxFull4D M₀) 1)) → (Link4D (boxFull4D M₀) → G) → ℝ)
    (E_lf_h : (Link4D (boxHalf4D M₀) → G) → ℝ)
    (E_lf_f : (Link4D (boxFull4D M₀) → G) → ℝ)
    (hW_h_cont : ∀ γ, Continuous (W_h γ))
    (hW_f_cont : ∀ γ, Continuous (W_f γ))
    (hE_h_cont : Continuous E_lf_h)
    (hE_f_cont : Continuous E_lf_f)
    (hW_h_emp : ∀ U, W_h ∅ U = 0)
    (hW_f_emp : ∀ V, W_f ∅ V = 0)
    (hΦ_gi : IsPatchGaugeInvariant
      (shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h))
    (hpatch_match : shortPolymerToPatch4D (Nc := boxFull4D M₀) r₀ (fun _ ↦ rfl) W_f =
      shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h)
    (hloc_h : ∀ γ U₁ U₂,
      (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ).Nonempty →
      torusSpan4D (boxHalf4D M₀)
        (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ) ≤ r₀ →
      patchAt4D r₀ U₁ (anchorSite4D r₀
          (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ)) =
        patchAt4D r₀ U₂ (anchorSite4D r₀
          (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ)) →
      W_h γ U₁ = W_h γ U₂)
    (hshift_h : ∀ (v : Site4D (boxHalf4D M₀)) γ U,
      W_h (equivShiftFinePolymer (Nc := boxHalf4D M₀) (fun _ ↦ rfl) v γ) U =
        W_h γ (fun e ↦ U (e.1 + v, e.2)))
    (hloc_f : ∀ γ V₁ V₂,
      (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ).Nonempty →
      torusSpan4D (boxFull4D M₀)
        (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ) ≤ r₀ →
      patchAt4D r₀ V₁ (anchorSite4D r₀
          (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ)) =
        patchAt4D r₀ V₂ (anchorSite4D r₀
          (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ)) →
      W_f γ V₁ = W_f γ V₂)
    (hshift_f : ∀ (v : Site4D (boxFull4D M₀)) γ V,
      W_f (equivShiftFinePolymer (Nc := boxFull4D M₀) (fun _ ↦ rfl) v γ) V =
        W_f γ (fun e ↦ V (e.1 + v, e.2)))
    (hWK_h : ∀ γ U, |W_h γ U| ≤ |K_h γ|)
    (hK_shift : ∀ (v : Site4D (boxHalf4D M₀)) γ,
      |K_h (equivShiftFinePolymer (Nc := boxHalf4D M₀) (fun _ ↦ rfl) v γ)| = |K_h γ|)
    (hK_site : sitePolymerNorm kappaBanachUV (dyadicGrid (boxHalf4D M₀) 1) K_h ≤ B_site)
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G,
      |∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
          reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl) (r₀ + 1)
            (fun γ ↦ W_h γ U) Γ_c| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G,
      |∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
          reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl) (r₀ + 1)
            (fun γ ↦ W_f γ V) Γ_c| ≤ 1 / 1280)
    (hdens_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      ((GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
          (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)) M₀).half U =
        z_half * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
          (fun U' ↦ ∑ γ, W_h γ U') U + E_lf_h U)
    (hdens_f : ∀ V : Link4D (boxFull4D M₀) → G,
      ((GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
          (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)) M₀).full V =
        z_half ^ 2 * dressedBoltzmann4D F.wilsonPlaq β_eff c_rect
          (fun V' ↦ ∑ γ, W_f γ V') V + E_lf_f V)
    (hElf_h_l1 : ∫ U, |E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
      (1 / 5120 : ℝ) *
        (z_half * dressedPartition4D G F.wilsonPlaq β_eff c_rect (boxHalf4D M₀)
          (fun U' ↦ localPatchAction4D
              (shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h) U' +
            ∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
              reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl) (r₀ + 1)
                (fun γ ↦ W_h γ U') Γ_c)))
    (hElf_f_l1 : ∫ V, |E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) *
        (z_half ^ 2 * dressedPartition4D G F.wilsonPlaq β_eff c_rect (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D
              (shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h) V' +
            ∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
              reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl) (r₀ + 1)
                (fun γ ↦ W_f γ V') Γ_c))) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ (16 * B_site) M₀,
      T.β_eff = β_eff ∧
      T.c_rect = c_rect ∧
      T.β_bare = β_bare ∧
      T.sharpnesses = sharpnesses ∧
      T.Φ_loc = shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h ∧
      InGeneralRangeCoupledExitTube G F r₀ (16 * B_site) β_lo β_hi C_rect T := by
  have hNc_h : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ boxHalf4D M₀ μ := fun μ ↦ by
    fin_cases μ <;> (dsimp [boxHalf4D]; omega)
  have hNc_f : ∀ μ : Fin 4, 3 * r₀ + 1 ≤ boxFull4D M₀ μ := fun μ ↦ by
    fin_cases μ <;> (dsimp [boxFull4D]; omega)
  let Φ_loc : (PatchLinkIdx r₀ → G) → ℝ :=
    shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) W_h
  have hΦ_cont : Continuous Φ_loc :=
    continuous_shortPolymerToPatch4D (Nc := boxHalf4D M₀) r₀ (fun _ ↦ rfl) hW_h_cont
  let R_wrap_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
    ∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
      reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl) (r₀ + 1) (fun γ ↦ W_h γ U) Γ_c
  let R_wrap_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
    ∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
      reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl) (r₀ + 1) (fun γ ↦ W_f γ V) Γ_c
  have hRh_cont : Continuous R_wrap_h := by
    refine continuous_finsetSum _ fun Γ_c _ ↦ ?_
    unfold reblockPolymerActivity
    split_ifs
    · exact continuous_finsetSum _ fun γ _ ↦ hW_h_cont γ
    · exact continuous_const
  have hRf_cont : Continuous R_wrap_f := by
    refine continuous_finsetSum _ fun Γ_c _ ↦ ?_
    unfold reblockPolymerActivity
    split_ifs
    · exact continuous_finsetSum _ fun γ _ ↦ hW_f_cont γ
    · exact continuous_const
  have hsum_h : (fun U' ↦ ∑ γ, W_h γ U') = fun U' ↦ localPatchAction4D Φ_loc U' + R_wrap_h U' := by
    funext U'
    have heq : ∑ γ, W_h γ U' = W_h ∅ U' + localPatchAction4D Φ_loc U' + R_wrap_h U' :=
      shortPolymerToPatch4D_sum_eq (Nc := boxHalf4D M₀) hNc_h (fun _ ↦ rfl) W_h hloc_h hshift_h U'
    rw [heq, hW_h_emp U', zero_add]
  have hsum_f : (fun V' ↦ ∑ γ, W_f γ V') = fun V' ↦ localPatchAction4D Φ_loc V' + R_wrap_f V' := by
    funext V'
    have heq : ∑ γ, W_f γ V' =
        W_f ∅ V' + localPatchAction4D
          (shortPolymerToPatch4D (Nc := boxFull4D M₀) r₀ (fun _ ↦ rfl) W_f) V' + R_wrap_f V' :=
      shortPolymerToPatch4D_sum_eq (Nc := boxFull4D M₀) hNc_f (fun _ ↦ rfl) W_f hloc_f hshift_f V'
    rw [heq, hW_f_emp V', zero_add, hpatch_match]
  obtain ⟨_, hsup_B, _, _, hsite_16⟩ :=
    shortPolymerToPatch4D_sup_and_osc_le (Nc := boxHalf4D M₀) hNc_h (fun _ ↦ rfl) W_h K_h hWK_h
  have hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ_loc p| ≤ 16 * B_site := fun p ↦
    (hsup_B p).trans ((hsite_16 hK_shift).trans (mul_le_mul_of_nonneg_left hK_site (by norm_num)))
  let T : GeneralRangeCoupledExitTheory G d F r₀ (16 * B_site) M₀ :=
    { sideTheory := GradedBridgeReduction4D.blockAlong G F.continuous_wilsonPlaq sharpnesses
        (GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare)
      β_eff := β_eff
      c_rect := c_rect
      Φ_loc := Φ_loc
      hΦ_cont := hΦ_cont
      hΦ_gi := hΦ_gi
      β_bare := β_bare
      hβ_bare := hβ_bare
      sharpnesses := sharpnesses
      hsharp_pos := hsharp_pos
      hpush := rfl
      z_half := z_half
      hz_half_pos := hz_half
      R_wrap_h := R_wrap_h
      R_wrap_f := R_wrap_f
      E_lf_h := E_lf_h
      E_lf_f := E_lf_f
      hR_h_cont := hRh_cont
      hR_f_cont := hRf_cont
      hE_h_cont := hE_h_cont
      hE_f_cont := hE_f_cont
      hdensity_half := fun U ↦ by rw [← hsum_h]; exact hdens_h U
      hdensity_full := fun V ↦ by rw [← hsum_f]; exact hdens_f V }
  refine ⟨T, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { hr₀ := hr₀
      hBΦ_nn := mul_nonneg (by norm_num) hB_site
      hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      hrect_bd := hrect
      hΦ_bd := hΦ_bd
      hRw_h_bd := hRw_h_bd
      hRw_f_bd := hRw_f_bd
      hElf_h_l1 := hElf_h_l1
      hElf_f_l1 := hElf_f_l1 }

/-- **`FQMC4b` (`faithfulFormB_of_mandatoryCoverExit_and_cutMidCov`):**
    Welds `FCSI4d` (`generalRangeCoupledExit_cold_of_dressedCutMid_cov`) +
    `GradedBridgeReduction4D.theoryDefect_blockAlong` +
    `CubicColdBoxEquivalence4D.cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar` on any simply
    connected compact group `[SimplyConnectedSpace G_sc]` and
    `F_sc : FaithfulGaugeCarrier G_sc d_sc` to prove
    `swapDefect4D G_sc F_sc.wilsonPlaq (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
    (dyadicConfBase M₀ m) ≤ 1 / 80` and `cubicDefect ≤ 1 / 120` from an `m`-step exit theory `T`
    and the finite-`M₀` `dressedCutMidBoltzmann4D` covariance bound. -/
theorem faithfulFormB_of_mandatoryCoverExit_and_cutMidCov
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hM₀6 : 6 * r₀ ≤ M₀)
    (B_Φ β_lo β_hi C_rect C_cov β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ) (m : ℕ)
    (hC_nn : 0 ≤ C_cov)
    (hcov_small : 384 * (r₀ : ℝ) ^ 2 * (M₀ : ℝ) ^ 6 * C_cov ≤ 1 / 160)
    (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀)
    (hm_len : T.sharpnesses.length = m)
    (hβ_bare_eq : T.β_bare = faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
    (htube : InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_lo β_hi C_rect T)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ r₀,
      ∀ y ∈ dressedMidSites4D (boxHalf4D M₀) M₀ r₀,
        |gibbsCov (probHaar G_sc)
          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
            F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc x)
          (dressedSiteTerm F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D M₀) M₀ r₀,
      ∀ y ∈ dressedMidSites4D (boxFull4D M₀) M₀ r₀,
        |gibbsCov (probHaar G_sc)
          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
            F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc τ u)
          (dressedSiteTerm F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc (embedSite0 M₀ x))
          (dressedSiteTerm F_sc.wilsonPlaq T.β_eff T.c_rect T.Φ_loc y)| ≤ C_cov) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
    cubicDefect G_sc F_sc.rep
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := by
  have hsc : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have htd := generalRangeCoupledExit_cold_of_dressedCutMid_cov
    G_sc F_sc r₀ B_Φ β_lo β_hi C_rect C_cov hM₀6 hC_nn hcov_small T htube hcov_half hcov_full
  have hNb_pos : 0 < dyadicConfBase M₀ m :=
    dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) m
  have : NeZero (2 ^ T.sharpnesses.length * M₀) :=
    ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
  have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T.sideTheory M₀ =
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) := by
    rw [T.hpush,
      GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
        T.sharpnesses _ M₀,
      GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq T.hβ_bare
        (2 ^ T.sharpnesses.length * M₀),
      hβ_bare_eq, hm_len]
    rfl
  have hswap_bar : swapDefect4D G_sc F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    htd_eq ▸ htd
  have hβ_nn : 0 ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m := hβ_bare_eq ▸ T.hβ_bare
  have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
    hβ_nn hNb_pos hswap_bar).1
  exact ⟨hsc, hswap_bar, hcub⟩

end

end Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
