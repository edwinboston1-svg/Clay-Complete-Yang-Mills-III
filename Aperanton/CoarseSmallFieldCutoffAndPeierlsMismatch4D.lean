import Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D

set_option linter.style.header false

/-!
# Coarse Small-Field Cutoff, Peierls Mismatch, and Small-Field-Domain Descent (`UNB §52`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 52 (`CSFP1`–`CSFP4`), strictly before any code in this file was written.

Section 50 (`IntrinsicOrbitLaplacianAndBanachStep4D`) still required the `Λ = ∅` small-field
Boltzmann identity `cellCustomPolymerWeight ... ∅ V = z_cell^|Site4D Nc| * dressedBoltzmann4D ... V`
to hold pointwise for **every** coarse configuration `V : Link4D Nc → G`, including maximally rough
coarse fields where `plaquetteHolonomy4D V p` is far from `1`. That global pointwise requirement is
untenable whenever `a₀ ≠ β'_eff`, because a fine small-field configuration `U ∈ {Λ = ∅}` cannot
match a rough coarse configuration `V` without paying a large `stapledBlockKer` mismatch penalty.

This module removes that obstruction non-perturbatively and gauge-invariantly (without gauge fixing
or small-link assumptions on `U`, and without any `exp(+c |Site4D Nc|)` volume blowup):

1. **`CSFP1`:** Exact non-Abelian `2 × 2` 4-conjugate fine-plaquette factorization of
   `longTwoStepPlaq4D U p`, exact `F.wilsonPlaq 1 - F.wilsonPlaq g = (1/2) * frobNorm (ρ g - 1)^2`,
   uniform `≤ 6 * √(2 * δ_f)` discrepancy across all `192` `stapledPathHolonomy` wires, and exact
   coarse-rough / fine-smooth `stapledLinkAct` deficit `≥ a₀*(√(2*δ_c) - 28*√(2*δ_f))^2 / 32`.
2. **`CSFP2`:** Gauge invariance and finite-product union inequality on
   `BlockedWeightSchurExtraction4D.coarseSmallFieldCutoff`, and the self-consistent `L¹` bootstrap
   `stapled_smallFieldDomain_l1_bootstrap` requiring `W_∅ ≈ z_cell^|Nc| * B_c` **only** on the
   coarse small-field domain `{V | ∀ p, F.wilsonPlaq 1 - F.wilsonPlaq (V_p) < 2 * δ_c}`.
3. **`CSFP3`:** Unconditional continuous-bump `probHaar` lower bound on `stapledLinkNorm`, pointwise
   mismatch kernel bound on `stapledLinkKer`, zero-exponential-volume-blowup (`24 * |Site4D Nc|`)
   coarse-rough / fine-smooth Peierls `L¹` bound via `integral_fintype_pi_prod` + Fubini, and exact
   Fubini reduction of `∫ |∑_{Λ ≠ ∅} W_Λ|` to the pure fine large-field integral `∫ (1 - ∏ χ) * w`.
4. **`CSFP4`:** Finite-depth `Fin (K + 1)` graded Banach polymer tower `FiniteBanachPolymerTower`,
   DAG-pure `SmallFieldDomainSingleStepWitness` (discharging both coarse-rough mismatch and `Λ ≠ ∅`
   Fubini reduction unconditionally via `CSFP3`), downward step + `K`-step bare-Wilson iteration,
   and weld into `IOBS4` (`10 ≤ M₀ * m_gap`, `∀ K, 6 * boxMomentumRenyi2Cube (M₀*m_gap) K < 1/80`,
   `Layer1UnbContract.formB_faithful`, and `UnboundedCold` for all `[SimplyConnectedSpace G]`).

`W = 0` on classical Frobenius-norm triangle inequalities, non-Abelian plaquette-conjugation
identities, Fubini product-measure integration, and finite-product union bounds.

## From which hypotheses

Each statement takes the hypotheses it names.  The plaquette union bound of `CSFP3` keeps the
linear volume prefactor `24 * |Site4D Nc|` (so `ε_mis < 1` at depth `K` asks `a₀` large against
`log |Site4D Nc|`; a bound without that factor is a coarse polymer cluster expansion and is not
among the statements here).  In `CSFP4` the coarse small-field-domain (`∀ p, < 2 * δ_c`) curved
saddle `L¹` matching bound, the coarse large-field Peierls bound `δ_cr`, the pure fine Boltzmann
large-field Peierls bound `δ_flf`, and the Poincaré lower bound `γ₀ > 0` of
`dressedCutMidBoltzmann4D` on `[β_floor, β_target]` are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the sixth of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CoarseSmallFieldCutoffAndPeierlsMismatch4D.lean`.  As found it did not compile (55 errors on
the repaired texts below it).  The repairs of 2026-12-14 are in proof bodies (the scripts
`chain_generic.cjs`, `chain6_fix1.cjs` to `chain6_fix6.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the library's small-field set met
through its indicator, integrals of sums and swaps of two integrals with their functions
written out, the invariant of the induction of `CSFP4d` with the budget of the tower as a
number of its own, and identities of quotients.  Statements: the private lemma
`measurable_cellCustomSmallFieldInd_csfp` takes `[SecondCountableTopology G]` (as found it did
not elaborate: the Borel sets of the product ask it); in `CSFP4d` the family of exit theories
is written with an arrow (`ℕ → ...`, the same type); one private lemma is added
(`mul_le_one_csfp`, in the place of a deprecated one); every other statement is as found.
`CSFP4d` is compiled with a budget of 1600000 heartbeats.
-/

set_option autoImplicit false

namespace Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.ColdClassHotWilsonGuard4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.SmallFieldPolymerReblockAndFormBWeld4D
open Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D

noncomputable section

/-! ## Section 1 (`CSFP1`): Exact `2 × 2` Plaquette Factorization & `192`-Wire Mismatch Deficit -/

section CSFP1

private lemma shiftSite4D_eq_add_single_csfp {N : Fin 4 → ℕ} (y : Site4D N) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private lemma shiftSite4D_comm_any_csfp {N : Fin 4 → ℕ} (x : Site4D N) (μ ν : Fin 4) :
    shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
  simp only [shiftSite4D_eq_add_single_csfp]
  abel

private lemma condStepSite_eq_add_single_csfp {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    condStepSite y ν b = y + Pi.single ν (boolStep b : ZMod (Nf ν)) := by
  cases b
  · simp [condStepSite, boolStep]
  · simp [condStepSite, boolStep, shiftSite4D_eq_add_single_csfp]

private lemma condStepSite_shiftSite4D_comm_csfp {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D y μ) ν b = shiftSite4D (condStepSite y ν b) μ := by
  simp only [condStepSite_eq_add_single_csfp, shiftSite4D_eq_add_single_csfp]
  abel

private lemma sum_perm_single_fineOffset_csfp {Nf : Fin 4 → ℕ}
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (∑ i : Fin 4, Pi.single (σ i) (boolStep (η (σ i)) : ZMod (Nf (σ i)))) =
      fineOffset (Nf := Nf) η := by
  rw [Equiv.sum_comp σ (fun ν : Fin 4 ↦ Pi.single ν (boolStep (η ν) : ZMod (Nf ν)))]
  funext ρ
  simp only [Finset.sum_apply, fineOffset]
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro ν _ hν; exact Pi.single_eq_of_ne (Ne.symm hν) _
  · intro h; exact absurd (Finset.mem_univ ρ) h

private lemma condStepSite_four_eq_add_fineOffset_csfp {Nf : Fin 4 → ℕ}
    (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    condStepSite
      (condStepSite
        (condStepSite
          (condStepSite z (σ 0) (η (σ 0)))
          (σ 1) (η (σ 1)))
        (σ 2) (η (σ 2)))
      (σ 3) (η (σ 3)) = z + fineOffset (Nf := Nf) η := by
  simp only [condStepSite_eq_add_single_csfp]
  rw [← sum_perm_single_fineOffset_csfp η σ, Fin.sum_univ_four]
  abel

private lemma shiftSite4D_shiftSite4D_dblSite4D_csfp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) x) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    set s : ℕ := (x ν).val + 1
    have hpos_c : 0 < Nc ν := Nat.pos_of_ne_zero (NeZero.ne (Nc ν))
    have hval_add : (x ν + 1).val = s % Nc ν := by
      rcases eq_or_ne (Nc ν) 1 with h1 | hne1
      · have hx10 : (x ν + 1).val = 0 := by
          have := ZMod.val_lt (x ν + 1); omega
        rw [hx10, h1, Nat.mod_one]
      · have : Fact (1 < Nc ν) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ν + Nc ν * (s / Nc ν) = s := Nat.mod_add_div s (Nc ν)
    have hmul : 2 * (s % Nc ν) + Nf ν * (s / Nc ν) = 2 * (x ν).val + 2 := by
      rw [hNf ν]
      have h2 : 2 * (s % Nc ν) + 2 * Nc ν * (s / Nc ν) =
          2 * (s % Nc ν + Nc ν * (s / Nc ν)) := by ring
      rw [h2, hdiv]
      dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ν))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, hν, dblSite4D]

private def repUnitary_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma frobNorm_rep_mul_left_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_csfp F g) A

private lemma frobNorm_rep_mul_right_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_csfp F g)

private lemma rep_inv_eq_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_sub_one_inv_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_csfp F g).1]
  rw [← frobNorm_rep_mul_left_csfp F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_csfp F h).1]
  rw [heq, frobNorm_rep_mul_right_csfp F _ h⁻¹, frobNorm_rep_mul_left_csfp F h _]

private lemma frobNorm_rep_sub_one_mul_le_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ (g * h) - 1) ≤ frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := by
  have heq : F.rep.ρ (g * h) - 1 = F.rep.ρ g * (F.rep.ρ h - 1) + (F.rep.ρ g - 1) := by
    rw [F.rep.ρ_mul, mul_sub, mul_one]; abel
  rw [heq]
  have h1 := frobNorm_add_le (F.rep.ρ g * (F.rep.ρ h - 1)) (F.rep.ρ g - 1)
  rw [frobNorm_rep_mul_left_csfp F g _] at h1
  linarith

private lemma frobNorm_rep_sub_eq_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ g - F.rep.ρ h) = frobNorm (F.rep.ρ (h⁻¹ * g) - 1) := by
  have heq : F.rep.ρ h⁻¹ * (F.rep.ρ g - F.rep.ρ h) = F.rep.ρ (h⁻¹ * g) - 1 := by
    rw [mul_sub, ← F.rep.ρ_mul, (rep_inv_eq_csfp F h).2]
  rw [← frobNorm_rep_mul_left_csfp F h⁻¹ (F.rep.ρ g - F.rep.ρ h), heq]

/-- **`CSFP1a` (`faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq`):**
    Exact identity `F.wilsonPlaq 1 - F.wilsonPlaq g = (1 / 2) * frobNorm (F.rep.ρ g - 1) ^ 2`
    valid for every `FaithfulGaugeCarrier G d` and every `g : G`. -/
theorem faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq 1 - F.wilsonPlaq g = (1 / 2 : ℝ) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have h2 : F.wilsonPlaq g = (Matrix.trace (F.rep.ρ g)).re := rfl
  have hud := unitaryDefect_eq_half_frobNorm_sub_sq (repUnitary_csfp F g)
  unfold unitaryDefect at hud
  change (d : ℝ) - (Matrix.trace (F.rep.ρ g)).re =
      (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin d) (Fin d) ℂ) - F.rep.ρ g) ^ 2 at hud
  rw [h1, h2, hud, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_le_sqrt_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {g : G} {δ : ℝ}
    (h : F.wilsonPlaq 1 - F.wilsonPlaq g ≤ δ) :
    frobNorm (F.rep.ρ g - 1) ≤ Real.sqrt (2 * δ) := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have hsq : frobNorm (F.rep.ρ g - 1) ^ 2 ≤ 2 * δ := by linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _)] at h1

private lemma sqrt_le_frobNorm_rep_sub_one_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {g : G} {δ : ℝ}
    (h : δ ≤ F.wilsonPlaq 1 - F.wilsonPlaq g) :
    Real.sqrt (2 * δ) ≤ frobNorm (F.rep.ρ g - 1) := by
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have hsq : 2 * δ ≤ frobNorm (F.rep.ρ g - 1) ^ 2 := by linarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frobNorm_nonneg _)] at h1

/-- Two-by-two longitudinal loop holonomy around coarse plaquette `p : Plaquette4D Nc` built
    from the four `longTwoStep` edges on the fine lattice `Nf = 2 * Nc`. -/
def longTwoStepPlaq4D {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    (U : Link4D Nf → G) (p : Plaquette4D Nc) : G :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  longTwoStep U (dblSite4D x) μ *
    longTwoStep U (dblSite4D (shiftSite4D x μ)) ν *
    (longTwoStep U (dblSite4D (shiftSite4D x ν)) μ)⁻¹ *
    (longTwoStep U (dblSite4D x) ν)⁻¹

/-- **`CSFP1b` (`longTwoStepPlaq4D_eq_four_conj_fine_plaq`):**
    Exact non-Abelian group identity factoring `longTwoStepPlaq4D U p` as a product of four
    conjugated `1 × 1` fine plaquettes inside the `2 × 2` square at `dblSite4D p.1`. -/
theorem longTwoStepPlaq4D_eq_four_conj_fine_plaq {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (U : Link4D Nf → G) (p : Plaquette4D Nc) :
    let z00 : Site4D Nf := dblSite4D p.1
    let μ := p.2.1.1
    let ν := p.2.1.2
    let z10 : Site4D Nf := shiftSite4D z00 μ
    let z01 : Site4D Nf := shiftSite4D z00 ν
    let z11 : Site4D Nf := shiftSite4D z10 ν
    let g1 : G := U (z00, μ) * U (z10, μ) * U (shiftSite4D z10 μ, ν) * (U (z11, μ))⁻¹
    let g2 : G := U (z00, μ)
    let g3 : G := U (z00, μ) * U (z10, ν) * (U (z01, μ))⁻¹
    longTwoStepPlaq4D (Nf := Nf) U p =
      (g1 * plaquetteHolonomy4D U (z11, p.2) * g1⁻¹) *
        (g2 * plaquetteHolonomy4D U (z10, p.2) * g2⁻¹) *
        (g3 * plaquetteHolonomy4D U (z01, p.2) * g3⁻¹) *
        plaquetteHolonomy4D U (z00, p.2) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  dsimp only
  set z00 : Site4D Nf := dblSite4D x
  set z10 : Site4D Nf := shiftSite4D z00 μ
  set z01 : Site4D Nf := shiftSite4D z00 ν
  set z11 : Site4D Nf := shiftSite4D z10 ν
  have h2μ : dblSite4D (Nf := Nf) (shiftSite4D x μ) = shiftSite4D z10 μ :=
    (shiftSite4D_shiftSite4D_dblSite4D_csfp hNf x μ).symm
  have h2ν : dblSite4D (Nf := Nf) (shiftSite4D x ν) = shiftSite4D z01 ν :=
    (shiftSite4D_shiftSite4D_dblSite4D_csfp hNf x ν).symm
  have hz01μ : shiftSite4D z01 μ = z11 := shiftSite4D_comm_any_csfp z00 ν μ
  have hz11μ : shiftSite4D z11 μ = shiftSite4D (shiftSite4D z10 μ) ν :=
    shiftSite4D_comm_any_csfp z10 ν μ
  have hz11ν : shiftSite4D z11 ν = shiftSite4D (shiftSite4D z01 ν) μ := by
    rw [← hz01μ]; exact shiftSite4D_comm_any_csfp z01 μ ν
  unfold longTwoStepPlaq4D longTwoStep plaquetteHolonomy4D
  dsimp only
  rw [h2μ, h2ν, hz01μ, hz11μ, hz11ν]
  simp only [z00, z10, z01, z11]
  group

/-- **`CSFP1c` (`longTwoStepPlaq4D_frobNorm_le_four_fine`):**
    On any fine small-field `U` (`∀ p_f, F.wilsonPlaq 1 - F.wilsonPlaq (U_{p_f}) ≤ δ_f`),
    every coarse `2 × 2` longitudinal holonomy satisfies `frobNorm (ρ(longTwoStepPlaq4D U p) - 1) ≤
    4 * √(2 * δ_f)`. -/
theorem longTwoStepPlaq4D_frobNorm_le_four_fine
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (p : Plaquette4D Nc) :
    frobNorm (F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p) - 1) ≤ 4 * Real.sqrt (2 * δ_f) := by
  have hfac := longTwoStepPlaq4D_eq_four_conj_fine_plaq hNf U p
  dsimp only at hfac
  rw [hfac]
  set z00 : Site4D Nf := dblSite4D p.1
  set μ := p.2.1.1
  set ν := p.2.1.2
  set z10 : Site4D Nf := shiftSite4D z00 μ
  set z01 : Site4D Nf := shiftSite4D z00 ν
  set z11 : Site4D Nf := shiftSite4D z10 ν
  set g1 : G := U (z00, μ) * U (z10, μ) * U (shiftSite4D z10 μ, ν) * (U (z11, μ))⁻¹
  set g2 : G := U (z00, μ)
  set g3 : G := U (z00, μ) * U (z10, ν) * (U (z01, μ))⁻¹
  have h1234 := frobNorm_rep_sub_one_mul_le_csfp F
    ((g1 * plaquetteHolonomy4D U (z11, p.2) * g1⁻¹) *
      (g2 * plaquetteHolonomy4D U (z10, p.2) * g2⁻¹) *
      (g3 * plaquetteHolonomy4D U (z01, p.2) * g3⁻¹))
    (plaquetteHolonomy4D U (z00, p.2))
  have h123 := frobNorm_rep_sub_one_mul_le_csfp F
    ((g1 * plaquetteHolonomy4D U (z11, p.2) * g1⁻¹) *
      (g2 * plaquetteHolonomy4D U (z10, p.2) * g2⁻¹))
    (g3 * plaquetteHolonomy4D U (z01, p.2) * g3⁻¹)
  have h12 := frobNorm_rep_sub_one_mul_le_csfp F
    (g1 * plaquetteHolonomy4D U (z11, p.2) * g1⁻¹)
    (g2 * plaquetteHolonomy4D U (z10, p.2) * g2⁻¹)
  rw [frobNorm_rep_sub_one_conj_csfp F g1, frobNorm_rep_sub_one_conj_csfp F g2] at h12
  rw [frobNorm_rep_sub_one_conj_csfp F g3] at h123
  have hb11 := frobNorm_rep_sub_one_le_sqrt_csfp F (hU (z11, p.2))
  have hb10 := frobNorm_rep_sub_one_le_sqrt_csfp F (hU (z10, p.2))
  have hb01 := frobNorm_rep_sub_one_le_sqrt_csfp F (hU (z01, p.2))
  have hb00 := frobNorm_rep_sub_one_le_sqrt_csfp F (hU (z00, p.2))
  linarith

private lemma fine_rect_pair_frobNorm_le_csfp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ}
    {U : Link4D Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (y : Site4D Nf) {μ ν : Fin 4} (hne : μ ≠ ν) :
    frobNorm (F.rep.ρ (U (y, μ) * U (shiftSite4D y μ, ν) *
        (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹) - 1) ≤ Real.sqrt (2 * δ_f) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact frobNorm_rep_sub_one_le_sqrt_csfp F (hU (y, ⟨(μ, ν), hlt⟩))
  · have hinv : U (y, μ) * U (shiftSite4D y μ, ν) *
        (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹ =
        (plaquetteHolonomy4D U (y, ⟨(ν, μ), hgt⟩))⁻¹ := by
      unfold plaquetteHolonomy4D; dsimp only; group
    rw [hinv, frobNorm_rep_sub_one_inv_csfp F]
    exact frobNorm_rep_sub_one_le_sqrt_csfp F (hU (y, ⟨(ν, μ), hgt⟩))

private lemma oneStep_ladder_frobNorm_le_csfp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {Nf : Fin 4 → ℕ}
    {U : Link4D Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) (hdisj : b = true → ν ≠ μ) :
    let w := shiftSite4D (shiftSite4D y μ) μ
    let L0 := longTwoStep U y μ
    let L1 := condStepHol U y ν b * longTwoStep U (condStepSite y ν b) μ *
      (condStepHol U w ν b)⁻¹
    frobNorm (F.rep.ρ (L0 * L1⁻¹) - 1) ≤ if b then 2 * Real.sqrt (2 * δ_f) else 0 := by
  cases b
  · simp only [condStepHol, condStepSite, Bool.cond_false, mul_one, one_mul, inv_one]
    rw [mul_inv_cancel, F.rep.ρ_one, sub_self, frobNorm_zero]
    simp
  · have hne : μ ≠ ν := (hdisj rfl).symm
    dsimp only [condStepHol, condStepSite, Bool.cond_true]
    have hshift : shiftSite4D (shiftSite4D y ν) μ = shiftSite4D (shiftSite4D y μ) ν :=
      shiftSite4D_comm_any_csfp y ν μ
    set Q0 : G := U (y, μ) * U (shiftSite4D y μ, ν) * (U (shiftSite4D y ν, μ))⁻¹ * (U (y, ν))⁻¹
    set Q1 : G := U (shiftSite4D y μ, μ) * U (shiftSite4D (shiftSite4D y μ) μ, ν) *
      (U (shiftSite4D (shiftSite4D y μ) ν, μ))⁻¹ * (U (shiftSite4D y μ, ν))⁻¹
    have hfac : longTwoStep U y μ *
        (U (y, ν) * longTwoStep U (shiftSite4D y ν) μ *
          (U (shiftSite4D (shiftSite4D y μ) μ, ν))⁻¹)⁻¹ =
        (U (y, μ) * Q1 * (U (y, μ))⁻¹) * Q0 := by
      unfold longTwoStep
      rw [hshift]
      dsimp only [Q0, Q1]
      group
    rw [hfac, ite_eq_left (rfl : true = true)]
    have hmul := frobNorm_rep_sub_one_mul_le_csfp F (U (y, μ) * Q1 * (U (y, μ))⁻¹) Q0
    rw [frobNorm_rep_sub_one_conj_csfp F] at hmul
    have hQ0 := fine_rect_pair_frobNorm_le_csfp F hU y hne
    have hQ1 := fine_rect_pair_frobNorm_le_csfp F hU (shiftSite4D y μ) hne
    linarith

/-- **`CSFP1d` (`stapledPathHolonomy_vs_longTwoStep_frobNorm_le`):**
    On any fine small-field `U` (`∀ p_f, F.wilsonPlaq 1 - F.wilsonPlaq (U_{p_f}) ≤ δ_f`),
    every one of the `192` symmetrized stapled paths (`η ∈ faceOffsets4D ℓ.2`, `σ : Perm (Fin 4)`)
    lies within `≤ 6 * √(2 * δ_f)` of the straight `longTwoStep` holonomy in Frobenius distance
    (sweeping at most `3` transverse `2 × 1` strips of `2` fine plaquettes each). -/
theorem stapledPathHolonomy_vs_longTwoStep_frobNorm_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {δ_f : ℝ}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    frobNorm (F.rep.ρ ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ *
        longTwoStep U (dblSite4D ℓ.1) ℓ.2) - 1) ≤ 6 * Real.sqrt (2 * δ_f) := by
  have hημ : η ℓ.2 = false := by
    unfold faceOffsets4D at hη
    exact (Finset.mem_filter.mp hη).2
  set μ := ℓ.2
  set y0 : Site4D Nf := dblSite4D ℓ.1
  set y1 : Site4D Nf := condStepSite y0 (σ 0) (η (σ 0))
  set y2 : Site4D Nf := condStepSite y1 (σ 1) (η (σ 1))
  set y3 : Site4D Nf := condStepSite y2 (σ 2) (η (σ 2))
  set y4 : Site4D Nf := condStepSite y3 (σ 3) (η (σ 3))
  set w0 : Site4D Nf := dblSite4D (shiftSite4D ℓ.1 μ)
  set w1 : Site4D Nf := condStepSite w0 (σ 0) (η (σ 0))
  set w2 : Site4D Nf := condStepSite w1 (σ 1) (η (σ 1))
  set w3 : Site4D Nf := condStepSite w2 (σ 2) (η (σ 2))
  have hw0 : w0 = shiftSite4D (shiftSite4D y0 μ) μ :=
    (shiftSite4D_shiftSite4D_dblSite4D_csfp hNf ℓ.1 μ).symm
  have hw1 : w1 = shiftSite4D (shiftSite4D y1 μ) μ := by
    dsimp only [w1, y1]; rw [hw0, condStepSite_shiftSite4D_comm_csfp,
      condStepSite_shiftSite4D_comm_csfp]
  have hw2 : w2 = shiftSite4D (shiftSite4D y2 μ) μ := by
    dsimp only [w2, y2]; rw [hw1, condStepSite_shiftSite4D_comm_csfp,
      condStepSite_shiftSite4D_comm_csfp]
  have hw3 : w3 = shiftSite4D (shiftSite4D y3 μ) μ := by
    dsimp only [w3, y3]; rw [hw2, condStepSite_shiftSite4D_comm_csfp,
      condStepSite_shiftSite4D_comm_csfp]
  have hy4 : y4 = blockSite4D ℓ.1 η :=
    condStepSite_four_eq_add_fineOffset_csfp y0 η σ
  set u0 := condStepHol U y0 (σ 0) (η (σ 0))
  set u1 := condStepHol U y1 (σ 1) (η (σ 1))
  set u2 := condStepHol U y2 (σ 2) (η (σ 2))
  set u3 := condStepHol U y3 (σ 3) (η (σ 3))
  set v0 := condStepHol U w0 (σ 0) (η (σ 0))
  set v1 := condStepHol U w1 (σ 1) (η (σ 1))
  set v2 := condStepHol U w2 (σ 2) (η (σ 2))
  set v3 := condStepHol U w3 (σ 3) (η (σ 3))
  set L0 : G := longTwoStep U y0 μ
  set L1 : G := u0 * longTwoStep U y1 μ * v0⁻¹
  set L2 : G := (u0 * u1) * longTwoStep U y2 μ * (v0 * v1)⁻¹
  set L3 : G := (u0 * u1 * u2) * longTwoStep U y3 μ * (v0 * v1 * v2)⁻¹
  set L4 : G := (u0 * u1 * u2 * u3) * longTwoStep U y4 μ * (v0 * v1 * v2 * v3)⁻¹
  have hL4_eq : L4 = stapledPathHolonomy (Nf := Nf) U ℓ η σ :=
    congrArg (fun z ↦ (u0 * u1 * u2 * u3) * longTwoStep U z μ * (v0 * v1 * v2 * v3)⁻¹) hy4
  have hdisj : ∀ i : Fin 4, η (σ i) = true → σ i ≠ μ := by
    intro i hi hEq
    rw [hEq, hημ] at hi
    exact Bool.false_ne_true hi
  have hs0 : frobNorm (F.rep.ρ (L0 * L1⁻¹) - 1) ≤
      if η (σ 0) then 2 * Real.sqrt (2 * δ_f) else 0 := by
    have h := oneStep_ladder_frobNorm_le_csfp F hU y0 μ (σ 0) (η (σ 0)) (hdisj 0)
    dsimp only at h
    rwa [← hw0] at h
  have hs1 : frobNorm (F.rep.ρ (L1 * L2⁻¹) - 1) ≤
      if η (σ 1) then 2 * Real.sqrt (2 * δ_f) else 0 := by
    have h := oneStep_ladder_frobNorm_le_csfp F hU y1 μ (σ 1) (η (σ 1)) (hdisj 1)
    dsimp only at h
    rw [← hw1] at h
    have hconj : L1 * L2⁻¹ =
        u0 * (longTwoStep U y1 μ * (u1 * longTwoStep U y2 μ * v1⁻¹)⁻¹) * u0⁻¹ := by
      dsimp only [L1, L2]; group
    rw [hconj, frobNorm_rep_sub_one_conj_csfp F]
    exact h
  have hs2 : frobNorm (F.rep.ρ (L2 * L3⁻¹) - 1) ≤
      if η (σ 2) then 2 * Real.sqrt (2 * δ_f) else 0 := by
    have h := oneStep_ladder_frobNorm_le_csfp F hU y2 μ (σ 2) (η (σ 2)) (hdisj 2)
    dsimp only at h
    rw [← hw2] at h
    have hconj : L2 * L3⁻¹ =
        (u0 * u1) * (longTwoStep U y2 μ * (u2 * longTwoStep U y3 μ * v2⁻¹)⁻¹) * (u0 * u1)⁻¹ := by
      dsimp only [L2, L3]; group
    rw [hconj, frobNorm_rep_sub_one_conj_csfp F]
    exact h
  have hs3 : frobNorm (F.rep.ρ (L3 * L4⁻¹) - 1) ≤
      if η (σ 3) then 2 * Real.sqrt (2 * δ_f) else 0 := by
    have h := oneStep_ladder_frobNorm_le_csfp F hU y3 μ (σ 3) (η (σ 3)) (hdisj 3)
    dsimp only at h
    rw [← hw3] at h
    have hconj : L3 * L4⁻¹ =
        (u0 * u1 * u2) * (longTwoStep U y3 μ * (u3 * longTwoStep U y4 μ * v3⁻¹)⁻¹) *
          (u0 * u1 * u2)⁻¹ := by
      dsimp only [L3, L4]; group
    rw [hconj, frobNorm_rep_sub_one_conj_csfp F]
    exact h
  have htel : L0 * L4⁻¹ = (L0 * L1⁻¹) * (L1 * L2⁻¹) * (L2 * L3⁻¹) * (L3 * L4⁻¹) := by group
  have hL40 : frobNorm (F.rep.ρ (L4⁻¹ * L0) - 1) = frobNorm (F.rep.ρ (L0 * L4⁻¹) - 1) := by
    have hconj : L4⁻¹ * L0 = L4⁻¹ * (L0 * L4⁻¹) * (L4⁻¹)⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_csfp F]
  have htot : frobNorm (F.rep.ρ (L0 * L4⁻¹) - 1) ≤
      frobNorm (F.rep.ρ (L0 * L1⁻¹) - 1) + frobNorm (F.rep.ρ (L1 * L2⁻¹) - 1) +
        frobNorm (F.rep.ρ (L2 * L3⁻¹) - 1) + frobNorm (F.rep.ρ (L3 * L4⁻¹) - 1) := by
    rw [htel]
    have h1 := frobNorm_rep_sub_one_mul_le_csfp F
      ((L0 * L1⁻¹) * (L1 * L2⁻¹) * (L2 * L3⁻¹)) (L3 * L4⁻¹)
    have h2 := frobNorm_rep_sub_one_mul_le_csfp F ((L0 * L1⁻¹) * (L1 * L2⁻¹)) (L2 * L3⁻¹)
    have h3 := frobNorm_rep_sub_one_mul_le_csfp F (L0 * L1⁻¹) (L1 * L2⁻¹)
    linarith
  have hiμ : η (σ (σ.symm μ)) = false := by rw [Equiv.apply_symm_apply]; exact hημ
  have hsum_le :
      (if η (σ 0) then 2 * Real.sqrt (2 * δ_f) else 0) +
        (if η (σ 1) then 2 * Real.sqrt (2 * δ_f) else 0) +
        (if η (σ 2) then 2 * Real.sqrt (2 * δ_f) else 0) +
        (if η (σ 3) then 2 * Real.sqrt (2 * δ_f) else 0) ≤ 6 * Real.sqrt (2 * δ_f) := by
    have hsq_nn : 0 ≤ Real.sqrt (2 * δ_f) := Real.sqrt_nonneg _
    have hle : ∀ b : Bool, (if b then 2 * Real.sqrt (2 * δ_f) else 0) ≤ 2 * Real.sqrt (2 * δ_f) :=
      fun b ↦ by cases b <;> simp
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ.symm μ = k := ⟨_, rfl⟩
    rw [hk] at hiμ
    fin_cases k
    · rw [show η (σ 0) = false from hiμ]; simp only [Bool.false_eq_true, ite_false]
      linarith [hle (η (σ 1)), hle (η (σ 2)), hle (η (σ 3))]
    · rw [show η (σ 1) = false from hiμ]; simp only [Bool.false_eq_true, ite_false]
      linarith [hle (η (σ 0)), hle (η (σ 2)), hle (η (σ 3))]
    · rw [show η (σ 2) = false from hiμ]; simp only [Bool.false_eq_true, ite_false]
      linarith [hle (η (σ 0)), hle (η (σ 1)), hle (η (σ 3))]
    · rw [show η (σ 3) = false from hiμ]; simp only [Bool.false_eq_true, ite_false]
      linarith [hle (η (σ 0)), hle (η (σ 1)), hle (η (σ 2))]
  rw [← hL4_eq, hL40]
  linarith

private lemma frobNorm_prod4_diff_le_csfp
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (v0 v1 v2 v3 w0 w1 w2 w3 : G) :
    frobNorm (F.rep.ρ (v0 * v1 * v2⁻¹ * v3⁻¹) - F.rep.ρ (w0 * w1 * w2⁻¹ * w3⁻¹)) ≤
      frobNorm (F.rep.ρ (w0⁻¹ * v0) - 1) + frobNorm (F.rep.ρ (w1⁻¹ * v1) - 1) +
        frobNorm (F.rep.ρ (w2⁻¹ * v2) - 1) + frobNorm (F.rep.ρ (w3⁻¹ * v3) - 1) := by
  have hstep : ∀ (a b c e : G),
      frobNorm (F.rep.ρ (a * b) - F.rep.ρ (c * e)) ≤
        frobNorm (F.rep.ρ a - F.rep.ρ c) + frobNorm (F.rep.ρ b - F.rep.ρ e) := by
    intro a b c e
    have heq : F.rep.ρ (a * b) - F.rep.ρ (c * e) =
        (F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b + F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e) := by
      rw [F.rep.ρ_mul, F.rep.ρ_mul, sub_mul, mul_sub]; abel
    rw [heq]
    have h1 := frobNorm_add_le ((F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b)
      (F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e))
    rw [frobNorm_rep_mul_right_csfp F _ b, frobNorm_rep_mul_left_csfp F c _] at h1
    exact h1
  have hinv_diff : ∀ (v w : G),
      frobNorm (F.rep.ρ v⁻¹ - F.rep.ρ w⁻¹) = frobNorm (F.rep.ρ (w⁻¹ * v) - 1) := by
    intro v w
    rw [frobNorm_rep_sub_eq_csfp F v⁻¹ w⁻¹, inv_inv]
    have hconj : w * v⁻¹ = w * (w⁻¹ * v)⁻¹ * w⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_csfp F, frobNorm_rep_sub_one_inv_csfp F]
  have h1 := hstep (v0 * v1 * v2⁻¹) v3⁻¹ (w0 * w1 * w2⁻¹) w3⁻¹
  have h2 := hstep (v0 * v1) v2⁻¹ (w0 * w1) w2⁻¹
  have h3 := hstep v0 v1 w0 w1
  rw [frobNorm_rep_sub_eq_csfp F v0 w0, frobNorm_rep_sub_eq_csfp F v1 w1] at h3
  rw [hinv_diff v2 w2] at h2
  rw [hinv_diff v3 w3] at h1
  linarith

/-- **`CSFP1e` (`coarseRough_fineSmooth_exists_link_deficit`):**
    Exact non-perturbative coarse-rough / fine-smooth action deficit: if every fine plaquette of `U`
    obeys `F.wilsonPlaq 1 - F.wilsonPlaq (U_{p_f}) ≤ δ_f` while coarse plaquette `p = (x, (μ, ν))`
    of `V` obeys `δ_c ≤ F.wilsonPlaq 1 - F.wilsonPlaq (V_p)` with `28 * √(2 * δ_f) ≤ √(2 * δ_c)`,
    then at least one of the four coarse links `ℓ` of `p` satisfies both:
    1. `frobNorm (ρ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) - 1) ≥ (√(2*δ_c) - 4*√(2*δ_f))/4`,
    2. `a₀*d - stapledLinkAct F.wilsonPlaq a₀ U ℓ (V ℓ) ≥ a₀ * (√(2*δ_c) - 28*√(2*δ_f))^2 / 32`. -/
theorem coarseRough_fineSmooth_exists_link_deficit
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f δ_c : ℝ} (ha₀ : 0 ≤ a₀)
    (hsep : 28 * Real.sqrt (2 * δ_f) ≤ Real.sqrt (2 * δ_c))
    {U : Link4D Nf → G}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (V : Link4D Nc → G) (p : Plaquette4D Nc)
    (hVp : δ_c ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)) :
    let x := p.1
    let μ := p.2.1.1
    let ν := p.2.1.2
    ∃ ℓ : Link4D Nc,
      (ℓ = (x, μ) ∨ ℓ = (shiftSite4D x μ, ν) ∨ ℓ = (shiftSite4D x ν, μ) ∨ ℓ = (x, ν)) ∧
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 ≤
        frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) - 1) ∧
      a₀ * (Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32 ≤
        a₀ * (d : ℝ) - stapledLinkAct F.wilsonPlaq a₀ U ℓ (V ℓ) := by
  intro x μ ν
  set ℓ0 : Link4D Nc := (x, μ)
  set ℓ1 : Link4D Nc := (shiftSite4D x μ, ν)
  set ℓ2 : Link4D Nc := (shiftSite4D x ν, μ)
  set ℓ3 : Link4D Nc := (x, ν)
  set W0 : G := longTwoStep U (dblSite4D ℓ0.1) ℓ0.2
  set W1 : G := longTwoStep U (dblSite4D ℓ1.1) ℓ1.2
  set W2 : G := longTwoStep U (dblSite4D ℓ2.1) ℓ2.2
  set W3 : G := longTwoStep U (dblSite4D ℓ3.1) ℓ3.2
  have hPV : Real.sqrt (2 * δ_c) ≤ frobNorm (F.rep.ρ (plaquetteHolonomy4D V p) - 1) :=
    sqrt_le_frobNorm_rep_sub_one_csfp F hVp
  have hPW : frobNorm (F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p) - 1) ≤
      4 * Real.sqrt (2 * δ_f) :=
    longTwoStepPlaq4D_frobNorm_le_four_fine F hNf hU p
  have htri : frobNorm (F.rep.ρ (plaquetteHolonomy4D V p) - 1) ≤
      frobNorm (F.rep.ρ (plaquetteHolonomy4D V p) - F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p)) +
        frobNorm (F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p) - 1) := by
    have heq : F.rep.ρ (plaquetteHolonomy4D V p) - 1 =
        (F.rep.ρ (plaquetteHolonomy4D V p) - F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p)) +
          (F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p) - 1) := by abel
    rw [heq]; exact frobNorm_add_le _ _
  have hdiff : frobNorm (F.rep.ρ (plaquetteHolonomy4D V p) -
      F.rep.ρ (longTwoStepPlaq4D (Nf := Nf) U p)) ≤
      frobNorm (F.rep.ρ (W0⁻¹ * V ℓ0) - 1) + frobNorm (F.rep.ρ (W1⁻¹ * V ℓ1) - 1) +
        frobNorm (F.rep.ρ (W2⁻¹ * V ℓ2) - 1) + frobNorm (F.rep.ρ (W3⁻¹ * V ℓ3) - 1) :=
    frobNorm_prod4_diff_le_csfp F (V ℓ0) (V ℓ1) (V ℓ2) (V ℓ3) W0 W1 W2 W3
  have hsum_ge : Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f) ≤
      frobNorm (F.rep.ρ (W0⁻¹ * V ℓ0) - 1) + frobNorm (F.rep.ρ (W1⁻¹ * V ℓ1) - 1) +
        frobNorm (F.rep.ρ (W2⁻¹ * V ℓ2) - 1) + frobNorm (F.rep.ρ (W3⁻¹ * V ℓ3) - 1) := by
    linarith
  have hdef_of_link : ∀ ℓ : Link4D Nc,
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 ≤
        frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * V ℓ) - 1) →
      a₀ * (Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32 ≤
        a₀ * (d : ℝ) - stapledLinkAct F.wilsonPlaq a₀ U ℓ (V ℓ) := by
    intro ℓ hℓ
    have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
    have hgap_nn : 0 ≤ (Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) / 4 := by linarith
    have hpath : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        (Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32 ≤
          (d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * V ℓ) := by
      intro η hη σ
      set Γ := stapledPathHolonomy (Nf := Nf) U ℓ η σ
      set W := longTwoStep U (dblSite4D ℓ.1) ℓ.2
      have hstap := stapledPathHolonomy_vs_longTwoStep_frobNorm_le F hNf hU ℓ hη σ
      have hmul := frobNorm_rep_sub_one_mul_le_csfp F (W⁻¹ * Γ) (Γ⁻¹ * V ℓ)
      have hcancel : (W⁻¹ * Γ) * (Γ⁻¹ * V ℓ) = W⁻¹ * V ℓ := by group
      rw [hcancel] at hmul
      have hinv_eq : frobNorm (F.rep.ρ (W⁻¹ * Γ) - 1) = frobNorm (F.rep.ρ (Γ⁻¹ * W) - 1) := by
        rw [← frobNorm_rep_sub_one_inv_csfp F (Γ⁻¹ * W)]
        congr 2; group
      rw [hinv_eq] at hmul
      have hdist : (Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) / 4 ≤
          frobNorm (F.rep.ρ (Γ⁻¹ * V ℓ) - 1) := by linarith
      have hsq : ((Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) / 4) ^ 2 ≤
          frobNorm (F.rep.ρ (Γ⁻¹ * V ℓ) - 1) ^ 2 :=
        pow_le_pow_left₀ hgap_nn hdist 2
      have hwil := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (Γ⁻¹ * V ℓ)
      rw [hs1] at hwil
      linarith
    have hcard_face : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
      exact_mod_cast card_faceOffsets4D ℓ.2
    have hcard_perm : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
      have : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      exact_mod_cast this
    have hsum_def :
        192 * ((Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32) ≤
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * V ℓ)) := by
      have h1 : ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            ((Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32) ≤
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * V ℓ)) :=
        Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath η hη σ
      have hconst : ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            ((Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32) =
          192 * ((Real.sqrt (2 * δ_c) - 28 * Real.sqrt (2 * δ_f)) ^ 2 / 32) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_face, hcard_perm]
        ring
      linarith
    have hsum_d :
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ) = 192 * (d : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_face, hcard_perm]; ring
    have hrew : a₀ * (d : ℝ) - stapledLinkAct F.wilsonPlaq a₀ U ℓ (V ℓ) =
        (a₀ / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          ((d : ℝ) - F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * V ℓ)) := by
      rw [stapledLinkAct_def]
      simp_rw [Finset.sum_sub_distrib, hsum_d]
      ring
    rw [hrew]
    have hmul_a := mul_le_mul_of_nonneg_left hsum_def (div_nonneg ha₀ (by norm_num : (0 : ℝ) ≤ 192))
    linarith
  by_contra hnone
  push Not at hnone
  have h0 : frobNorm (F.rep.ρ (W0⁻¹ * V ℓ0) - 1) <
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 := by
    by_contra hge; push Not at hge
    exact (hnone ℓ0 (Or.inl rfl) hge).not_ge (hdef_of_link ℓ0 hge)
  have h1 : frobNorm (F.rep.ρ (W1⁻¹ * V ℓ1) - 1) <
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 := by
    by_contra hge; push Not at hge
    exact (hnone ℓ1 (Or.inr (Or.inl rfl)) hge).not_ge (hdef_of_link ℓ1 hge)
  have h2 : frobNorm (F.rep.ρ (W2⁻¹ * V ℓ2) - 1) <
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 := by
    by_contra hge; push Not at hge
    exact (hnone ℓ2 (Or.inr (Or.inr (Or.inl rfl))) hge).not_ge (hdef_of_link ℓ2 hge)
  have h3 : frobNorm (F.rep.ρ (W3⁻¹ * V ℓ3) - 1) <
      (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 := by
    by_contra hge; push Not at hge
    exact (hnone ℓ3 (Or.inr (Or.inr (Or.inr rfl))) hge).not_ge (hdef_of_link ℓ3 hge)
  linarith

end CSFP1

/-! ## Section 2 (`CSFP2`): `coarseSmallFieldCutoff` Union Bound & Self-Consistent `L¹` Bootstrap -/

section CSFP2

/-- Single-plaquette continuous `[0, 1]` cutoff factor of
    `BlockedWeightSchurExtraction4D.coarseSmallFieldCutoff`. -/
def coarsePlaqCutoffFactor {Nc : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (δ_c : ℝ) (p : Plaquette4D Nc) (V : Link4D Nc → G) : ℝ :=
  max 0 (min 1 (2 - (s 1 - s (plaquetteHolonomy4D V p)) / δ_c))

private lemma one_sub_prod_le_sum_one_sub_csfp {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h01 : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, (1 - f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha01 := h01 a (Finset.mem_insert_self a s)
    have hs01 : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi ↦ h01 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs01
    have hprod_le1 : ∏ i ∈ s, f i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ (hs01 i hi).1) (fun i hi ↦ (hs01 i hi).2)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ (hs01 i hi).1
    nlinarith

/-- **`CSFP2a` (`coarseSmallFieldCutoff_gaugeInv_and_union_le`):**
    Properties of `BlockedWeightSchurExtraction4D.coarseSmallFieldCutoff`:
    1. Continuity, `[0, 1]` bounds, `= 1` on `{∀ p, ≤ δ_c}`, and `= 0` on `{∃ p, ≥ 2 * δ_c}`;
    2. Exact local gauge invariance (`IsGaugeInvariantObs`) for every conjugation-invariant `s`;
    3. Exact finite-product union inequality
       `1 - coarseSmallFieldCutoff s δ_c V ≤ ∑ p, (1 - coarsePlaqCutoffFactor s δ_c p V)`,
       with `1 - coarsePlaqCutoffFactor s δ_c p V = 0` whenever `s 1 - s (V_p) ≤ δ_c`. -/
theorem coarseSmallFieldCutoff_gaugeInv_and_union_le
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {δ_c : ℝ} (hδ_c : 0 < δ_c) :
    Continuous (coarseSmallFieldCutoff (Nc := Nc) s δ_c) ∧
    IsGaugeInvariantObs (coarseSmallFieldCutoff (Nc := Nc) s δ_c) ∧
    (∀ V : Link4D Nc → G,
      0 ≤ coarseSmallFieldCutoff (Nc := Nc) s δ_c V ∧
      coarseSmallFieldCutoff (Nc := Nc) s δ_c V ≤ 1) ∧
    (∀ V : Link4D Nc → G,
      (∀ p : Plaquette4D Nc, s 1 - s (plaquetteHolonomy4D V p) ≤ δ_c) →
      coarseSmallFieldCutoff (Nc := Nc) s δ_c V = 1) ∧
    (∀ V : Link4D Nc → G,
      (∃ p : Plaquette4D Nc, 2 * δ_c ≤ s 1 - s (plaquetteHolonomy4D V p)) →
      coarseSmallFieldCutoff (Nc := Nc) s δ_c V = 0) ∧
    (∀ V : Link4D Nc → G,
      1 - coarseSmallFieldCutoff (Nc := Nc) s δ_c V ≤
        ∑ p : Plaquette4D Nc, (1 - coarsePlaqCutoffFactor s δ_c p V)) ∧
    (∀ (V : Link4D Nc → G) (p : Plaquette4D Nc),
      0 ≤ 1 - coarsePlaqCutoffFactor s δ_c p V ∧
      1 - coarsePlaqCutoffFactor s δ_c p V ≤ 1 ∧
      (s 1 - s (plaquetteHolonomy4D V p) ≤ δ_c → 1 - coarsePlaqCutoffFactor s δ_c p V = 0)) := by
  have hfac_01 : ∀ (V : Link4D Nc → G) (p : Plaquette4D Nc),
      0 ≤ coarsePlaqCutoffFactor s δ_c p V ∧ coarsePlaqCutoffFactor s δ_c p V ≤ 1 := fun V p ↦ by
    unfold coarsePlaqCutoffFactor
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hfac_one : ∀ (V : Link4D Nc → G) (p : Plaquette4D Nc),
      s 1 - s (plaquetteHolonomy4D V p) ≤ δ_c → coarsePlaqCutoffFactor s δ_c p V = 1 := by
    intro V p hp
    unfold coarsePlaqCutoffFactor
    have hq : (s 1 - s (plaquetteHolonomy4D V p)) / δ_c ≤ 1 := (div_le_one hδ_c).mpr hp
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 - (s 1 - s (plaquetteHolonomy4D V p)) / δ_c)]
    exact max_eq_right zero_le_one
  have hcont : Continuous (coarseSmallFieldCutoff (Nc := Nc) s δ_c) := by
    unfold coarseSmallFieldCutoff
    refine continuous_finsetProd Finset.univ fun p _ ↦ ?_
    exact continuous_const.max
      (continuous_const.min
        (continuous_const.sub
          ((continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))).div_const δ_c)))
  have hgi : IsGaugeInvariantObs (coarseSmallFieldCutoff (Nc := Nc) s δ_c) := by
    intro g V
    unfold coarseSmallFieldCutoff
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform g V p, hs_conj]
  refine ⟨hcont, hgi, fun V ↦ ?_, fun V hV ↦ ?_, fun V hV ↦ ?_, fun V ↦ ?_, fun V p ↦ ?_⟩
  · unfold coarseSmallFieldCutoff
    exact ⟨Finset.prod_nonneg fun p _ ↦ (hfac_01 V p).1,
      Finset.prod_le_one₀ (fun p _ ↦ (hfac_01 V p).1) (fun p _ ↦ (hfac_01 V p).2)⟩
  · unfold coarseSmallFieldCutoff
    exact Finset.prod_eq_one fun p _ ↦ hfac_one V p (hV p)
  · rcases hV with ⟨p₀, hp₀⟩
    unfold coarseSmallFieldCutoff
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    have hq : 2 ≤ (s 1 - s (plaquetteHolonomy4D V p₀)) / δ_c := (le_div_iff₀ hδ_c).mpr (by linarith)
    exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  · exact one_sub_prod_le_sum_one_sub_csfp Finset.univ
      (fun p ↦ coarsePlaqCutoffFactor s δ_c p V) (fun p _ ↦ hfac_01 V p)
  · refine ⟨by linarith [(hfac_01 V p).2], by linarith [(hfac_01 V p).1], fun hp ↦ ?_⟩
    rw [hfac_one V p hp, sub_self]

/-- **`CSFP2b` (`stapled_smallFieldDomain_l1_bootstrap`):**
    Self-consistent `L¹` bootstrap eliminating pointwise rough-field matching and any separate
    `Z_f / (z_cell^|Nc| * Z_c)` assumption:
    routing `ΔE V := χ_c V * (W_∅ V - z_cell^|Nc| * B_c V) + (1 - χ_c V) * W_∅ V -
    (1 - χ_c V) * (z_cell^|Nc| * B_c V) + ∑_{Λ ≠ ∅} W_Λ V` yields:
    1. Exact pointwise identity `stepStapledWeight B_f V = z_cell^|Nc| * B_c V + ΔE V`, with
       `Continuous ΔE`;
    2. Whenever `ε_mis + δ_flf < 1`,
       `∫ |ΔE V| dV ≤ ((δ_sf + δ_cr + ε_mis + δ_flf) / (1 - ε_mis - δ_flf)) * (z_cell^|Nc| * Z_c)`.
    In particular, the small-field term `χ_c V * |W_∅ V - z_cell^|Nc| * B_c V|` vanishes identically
    wherever `∃ p, 2 * δ_c ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)`. -/
theorem stapled_smallFieldDomain_l1_bootstrap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {δ_f δ_c a₀ z_cell δ_sf δ_cr ε_mis δ_flf : ℝ}
    (hδ_c : 0 < δ_c) (hz_cell : 0 < z_cell)
    (hε_nn : 0 ≤ ε_mis) (hδflf_nn : 0 ≤ δ_flf) (hsum_lt1 : ε_mis + δ_flf < 1)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f)
    {B_c : (Link4D Nc → G) → ℝ} (hBc_cont : Continuous B_c) (hBc_nn : ∀ V, 0 ≤ B_c V)
    (hsmall_l1 :
      ∫ V : Link4D Nc → G,
        coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c V *
          |cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf B_f ∅ V -
            z_cell ^ (Fintype.card (Site4D Nc)) * B_c V| ∂(linkHaar4D G Nc) ≤
        δ_sf * (z_cell ^ (Fintype.card (Site4D Nc)) * ∫ V, B_c V ∂(linkHaar4D G Nc)))
    (hcr_l1 :
      ∫ V : Link4D Nc → G,
        (1 - coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c V) * B_c V ∂(linkHaar4D G Nc) ≤
        δ_cr * ∫ V, B_c V ∂(linkHaar4D G Nc))
    (hmis_l1 :
      ∫ V : Link4D Nc → G,
        (1 - coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c V) *
          |cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf B_f ∅ V| ∂(linkHaar4D G Nc) ≤
        ε_mis * ∫ U, B_f U ∂(linkHaar4D G Nf))
    (hflf_l1 :
      ∫ V : Link4D Nc → G,
        |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
            cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf B_f Λ V| ∂(linkHaar4D G Nc) ≤
        δ_flf * ∫ U, B_f U ∂(linkHaar4D G Nf)) :
    let χ := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
    let zV := z_cell ^ (Fintype.card (Site4D Nc))
    let W0 := cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf B_f ∅
    let Wm : (Link4D Nc → G) → ℝ := fun V ↦
      ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
        cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf B_f Λ V
    let ΔE : (Link4D Nc → G) → ℝ := fun V ↦
      χ V * (W0 V - zV * B_c V) + (1 - χ V) * W0 V - (1 - χ V) * (zV * B_c V) + Wm V
    Continuous ΔE ∧
    (∀ V : Link4D Nc → G,
      stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ B_f V = zV * B_c V + ΔE V) ∧
    (∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      ((δ_sf + δ_cr + ε_mis + δ_flf) / (1 - ε_mis - δ_flf)) *
        (zV * ∫ V, B_c V ∂(linkHaar4D G Nc))) := by
  classical
  intro χ zV W0 Wm ΔE
  have hs := F.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := fun h u ↦ by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
      inv_mul_cancel, F.rep.ρ_one, one_mul]
  obtain ⟨hχ_cont, _, hχ_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs hs_conj hδ_c
  have hW0_cont : Continuous W0 := continuous_cellCustomPolymerWeight G hs δ_f a₀ hNf hBf_cont ∅
  have hWm_cont : Continuous Wm :=
    continuous_finsetSum _ fun Λ _ ↦
      continuous_cellCustomPolymerWeight G hs δ_f a₀ hNf hBf_cont Λ
  have hΔE_cont : Continuous ΔE :=
    (((hχ_cont.mul (hW0_cont.sub (continuous_const.mul hBc_cont))).add
      ((continuous_const.sub hχ_cont).mul hW0_cont)).sub
      ((continuous_const.sub hχ_cont).mul (continuous_const.mul hBc_cont))).add hWm_cont
  obtain ⟨_, _, hmayer_eq, _, _⟩ := faithful_cellCustom_mayer_partition_and_peierls_le G F
  have hpush : ∀ V : Link4D Nc → G,
      stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ B_f V = zV * B_c V + ΔE V := by
    intro V
    have hm := hmayer_eq hNf δ_f a₀ hBf_cont V
    rw [← hm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    dsimp only [ΔE, W0, Wm]
    ring
  -- Fubini identity: `∫ stepStapledWeight B_f V dV = ∫ B_f U dU`.
  have hZf_eq : ∫ U : Link4D Nf → G, B_f U ∂(linkHaar4D G Nf) =
      ∫ V : Link4D Nc → G,
        stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ B_f V ∂(linkHaar4D G Nc) := by
    have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * B_f p.2 :=
      ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
        (continuous_snd.prodMk continuous_fst)).mul (hBf_cont.comp continuous_snd)
    have hint_prod : Integrable
        (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * B_f p.2)
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
      hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun V Uf ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ Uf V * B_f Uf)
      hint_prod
    dsimp only [stepStapledWeight]
    rw [hswap]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const,
      CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs a₀ U, one_mul]
  have hBc_int : Integrable (fun V ↦ zV * B_c V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hBc_cont)
  have hΔE_int : Integrable ΔE (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G hΔE_cont
  have hZf_le : ∫ U : Link4D Nf → G, B_f U ∂(linkHaar4D G Nf) ≤
      zV * ∫ V, B_c V ∂(linkHaar4D G Nc) + ∫ V, |ΔE V| ∂(linkHaar4D G Nc) := by
    rw [hZf_eq]
    simp_rw [hpush]
    rw [MeasureTheory.integral_add hBc_int hΔE_int, MeasureTheory.integral_const_mul]
    have hle : ∫ V, ΔE V ∂(linkHaar4D G Nc) ≤ ∫ V, |ΔE V| ∂(linkHaar4D G Nc) :=
      MeasureTheory.integral_mono hΔE_int hΔE_int.abs (fun V ↦ le_abs_self (ΔE V))
    linarith
  -- Pointwise triangle bound on `|ΔE V|` and integration.
  let T1 : (Link4D Nc → G) → ℝ := fun V ↦ χ V * |W0 V - zV * B_c V|
  let T2 : (Link4D Nc → G) → ℝ := fun V ↦ (1 - χ V) * |W0 V|
  let T3 : (Link4D Nc → G) → ℝ := fun V ↦ (1 - χ V) * (zV * B_c V)
  let T4 : (Link4D Nc → G) → ℝ := fun V ↦ |Wm V|
  have hT1_int : Integrable T1 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    (hχ_cont.mul (hW0_cont.sub (continuous_const.mul hBc_cont)).abs)
  have hT2_int : Integrable T2 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    ((continuous_const.sub hχ_cont).mul hW0_cont.abs)
  have hT3_int : Integrable T3 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G
    ((continuous_const.sub hχ_cont).mul (continuous_const.mul hBc_cont))
  have hT4_int : Integrable T4 (linkHaar4D G Nc) := integrable_continuous_linkHaar4D G hWm_cont.abs
  have hzV_pos : 0 < zV := pow_pos hz_cell _
  have hpt_abs : ∀ V : Link4D Nc → G, |ΔE V| ≤ T1 V + T2 V + T3 V + T4 V := fun V ↦ by
    have hχ0 := (hχ_01 V).1
    have hχ1 := (hχ_01 V).2
    have h1 := abs_add_le
      (χ V * (W0 V - zV * B_c V) + (1 - χ V) * W0 V - (1 - χ V) * (zV * B_c V)) (Wm V)
    have h2 := abs_sub (χ V * (W0 V - zV * B_c V) + (1 - χ V) * W0 V)
      ((1 - χ V) * (zV * B_c V))
    have h3 := abs_add_le (χ V * (W0 V - zV * B_c V)) ((1 - χ V) * W0 V)
    have ha1 : |χ V * (W0 V - zV * B_c V)| = T1 V := by
      dsimp only [T1]; rw [abs_mul, abs_of_nonneg hχ0]
    have ha2 : |(1 - χ V) * W0 V| = T2 V := by
      dsimp only [T2]; rw [abs_mul, abs_of_nonneg (by linarith)]
    have ha3 : |(1 - χ V) * (zV * B_c V)| = T3 V := by
      dsimp only [T3]
      exact abs_of_nonneg (mul_nonneg (by linarith) (mul_nonneg hzV_pos.le (hBc_nn V)))
    linarith
  have hI_le_sum : ∫ V, |ΔE V| ∂(linkHaar4D G Nc) ≤
      (∫ V, T1 V ∂(linkHaar4D G Nc)) + (∫ V, T2 V ∂(linkHaar4D G Nc)) +
        (∫ V, T3 V ∂(linkHaar4D G Nc)) + (∫ V, T4 V ∂(linkHaar4D G Nc)) := by
    have hmono := MeasureTheory.integral_mono hΔE_int.abs
      (((hT1_int.add hT2_int).add hT3_int).add hT4_int) hpt_abs
    rw [MeasureTheory.integral_add' ((hT1_int.add hT2_int).add hT3_int) hT4_int,
      MeasureTheory.integral_add' (hT1_int.add hT2_int) hT3_int,
      MeasureTheory.integral_add' hT1_int hT2_int] at hmono
    exact hmono
  have hT3_le : ∫ V, T3 V ∂(linkHaar4D G Nc) ≤
      δ_cr * (zV * ∫ V, B_c V ∂(linkHaar4D G Nc)) := by
    have hrew : (fun V ↦ T3 V) = fun V ↦ zV * ((1 - χ V) * B_c V) := by
      funext V; dsimp only [T3]; ring
    rw [hrew, MeasureTheory.integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left hcr_l1 hzV_pos.le
    linarith
  set Zc : ℝ := zV * ∫ V, B_c V ∂(linkHaar4D G Nc)
  set I : ℝ := ∫ V, |ΔE V| ∂(linkHaar4D G Nc)
  set Zf : ℝ := ∫ U, B_f U ∂(linkHaar4D G Nf)
  have hI_comb : I ≤ (δ_sf + δ_cr) * Zc + (ε_mis + δ_flf) * Zf := by
    linarith [hI_le_sum, hsmall_l1, hT3_le, hmis_l1, hflf_l1]
  have hI_boot : (1 - ε_mis - δ_flf) * I ≤ (δ_sf + δ_cr + ε_mis + δ_flf) * Zc := by
    have hmul := mul_le_mul_of_nonneg_left hZf_le (add_nonneg hε_nn hδflf_nn)
    nlinarith
  have hden_pos : 0 < 1 - ε_mis - δ_flf := by linarith
  refine ⟨hΔE_cont, hpush, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

end CSFP2

/-! ## Section 3 (`CSFP3`): Unconditional Linear-Volume Peierls Mismatch & Exact Fubini Reduction -/

section CSFP3

private lemma continuous_rep_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.rep.ρ :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ F.rep.ρ_cont i j

/-- Continuous `[0, 1]` bump around the identity `1 ∈ G` in the faithful carrier Frobenius metric:
    `haarBumpFn F r g = if 0 < r then max 0 (1 - frobNorm (F.rep.ρ g - 1) / r) else 0`. -/
def haarBumpFn {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (r : ℝ) (g : G) : ℝ :=
  if 0 < r then max 0 (1 - frobNorm (F.rep.ρ g - 1) / r) else 0

/-- Haar integral of `haarBumpFn F r` over `probHaar G`: a strictly positive, torus-independent
    lower bound on the single-link partition normalizer mass inside the ball of radius `r`. -/
def haarBumpMass (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (r : ℝ) : ℝ :=
  ∫ g : G, haarBumpFn F r g ∂(probHaar G)

private lemma continuous_haarBumpFn_csfp {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (r : ℝ) : Continuous (haarBumpFn F r) := by
  unfold haarBumpFn
  by_cases hr : 0 < r
  · simp only [ite_eq_left hr]
    exact continuous_const.max
      (continuous_const.sub
        ((continuous_frobNorm.comp ((continuous_rep_csfp F).sub continuous_const)).div_const r))
  · simp only [ite_eq_right hr]
    exact continuous_const

/-- **`CSFP3a` (`haarBumpMass_pos`):**
    For every `FaithfulGaugeCarrier G d` and every `r > 0`, `0 < haarBumpMass G F r`. -/
theorem haarBumpMass_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {r : ℝ} (hr : 0 < r) :
    0 < haarBumpMass G F r := by
  have hc : Continuous (haarBumpFn F r) := continuous_haarBumpFn_csfp F r
  have h1 : haarBumpFn F r 1 = 1 := by
    unfold haarBumpFn
    rw [ite_eq_left hr, F.rep.ρ_one, sub_self, frobNorm_zero, zero_div, sub_zero]
    exact max_eq_right zero_le_one
  have hne : haarBumpFn F r 1 ≠ 0 := by rw [h1]; exact one_ne_zero
  have hnn : ∀ g : G, 0 ≤ haarBumpFn F r g := fun g ↦ by
    unfold haarBumpFn; rw [ite_eq_left hr]; exact le_max_left 0 _
  unfold haarBumpMass
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hc
    (continuous_integrable_probHaar hc) hnn hne

/-- **`CSFP3b` (`stapledLinkNorm_ge_haarBumpMass`):**
    Gauge-invariant, torus-independent lower bound on the single-link normalizer `stapledLinkNorm`
    on any fine small-field configuration `U` (`≤ δ_f`, `0 ≤ δ_f`, `0 ≤ a₀`, `0 < r`):
    `haarBumpMass G F r * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) ≤
      stapledLinkNorm G F.wilsonPlaq a₀ U ℓ`. -/
theorem stapledLinkNorm_ge_haarBumpMass
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r : ℝ} (ha₀ : 0 ≤ a₀) (hδf : 0 ≤ δ_f) (hr : 0 < r)
    {U : Link4D Nf → G}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (ℓ : Link4D Nc) :
    haarBumpMass G F r * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) ≤
      stapledLinkNorm G F.wilsonPlaq a₀ U ℓ := by
  set W : G := longTwoStep U (dblSite4D ℓ.1) ℓ.2
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hcard_face : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
    exact_mod_cast card_faceOffsets4D ℓ.2
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
    have : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    exact_mod_cast this
  have hpt : ∀ v : G,
      haarBumpFn F r (W⁻¹ * v) * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) ≤
        Real.exp (stapledLinkAct F.wilsonPlaq a₀ U ℓ v) := fun v ↦ by
    by_cases hball : frobNorm (F.rep.ρ (W⁻¹ * v) - 1) < r
    · have hbump_le1 : haarBumpFn F r (W⁻¹ * v) ≤ 1 := by
        unfold haarBumpFn
        rw [ite_eq_left hr]
        refine max_le zero_le_one ?_
        have hq : 0 ≤ frobNorm (F.rep.ρ (W⁻¹ * v) - 1) / r :=
          div_nonneg (frobNorm_nonneg _) hr.le
        linarith
      have hpath_ge : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          (d : ℝ) - 72 * δ_f - r ^ 2 ≤
            F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) := by
        intro η hη σ
        set Γ := stapledPathHolonomy (Nf := Nf) U ℓ η σ
        have hstap := stapledPathHolonomy_vs_longTwoStep_frobNorm_le F hNf hU ℓ hη σ
        have hmul := frobNorm_rep_sub_one_mul_le_csfp F (Γ⁻¹ * W) (W⁻¹ * v)
        have hcan : (Γ⁻¹ * W) * (W⁻¹ * v) = Γ⁻¹ * v := by group
        rw [hcan] at hmul
        have hdist_le : frobNorm (F.rep.ρ (Γ⁻¹ * v) - 1) ≤ 6 * Real.sqrt (2 * δ_f) + r := by
          linarith
        have hsq_le : frobNorm (F.rep.ρ (Γ⁻¹ * v) - 1) ^ 2 ≤
            (6 * Real.sqrt (2 * δ_f) + r) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hdist_le 2
        have hamgm : (6 * Real.sqrt (2 * δ_f) + r) ^ 2 ≤
            2 * (6 * Real.sqrt (2 * δ_f)) ^ 2 + 2 * r ^ 2 := by
          nlinarith [sq_nonneg (6 * Real.sqrt (2 * δ_f) - r)]
        have hsq_rt : (6 * Real.sqrt (2 * δ_f)) ^ 2 = 72 * δ_f := by
          have h1 : Real.sqrt (2 * δ_f) ^ 2 = 2 * δ_f := Real.sq_sqrt (by linarith)
          nlinarith
        have hwil := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (Γ⁻¹ * v)
        rw [hs1] at hwil
        linarith
      have hact_ge : a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2) ≤
          stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
        rw [stapledLinkAct_def]
        have hsum_ge :
            192 * ((d : ℝ) - 72 * δ_f - r ^ 2) ≤
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) := by
          have h1 : ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                ((d : ℝ) - 72 * δ_f - r ^ 2) ≤
              ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) :=
            Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath_ge η hη σ
          have hconst : ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                ((d : ℝ) - 72 * δ_f - r ^ 2) = 192 * ((d : ℝ) - 72 * δ_f - r ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_face, hcard_perm]
            ring
          linarith
        have hm := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg ha₀ (by norm_num : (0 : ℝ) ≤ 192))
        linarith
      calc haarBumpFn F r (W⁻¹ * v) * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2))
          ≤ 1 * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) :=
            mul_le_mul_of_nonneg_right hbump_le1 (Real.exp_pos _).le
        _ = Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) := one_mul _
        _ ≤ Real.exp (stapledLinkAct F.wilsonPlaq a₀ U ℓ v) := Real.exp_le_exp.mpr hact_ge
    · push Not at hball
      have hq : 1 ≤ frobNorm (F.rep.ρ (W⁻¹ * v) - 1) / r := (one_le_div hr).mpr hball
      have hzero : haarBumpFn F r (W⁻¹ * v) = 0 := by
        unfold haarBumpFn; rw [ite_eq_left hr]; exact max_eq_left (by linarith)
      rw [hzero, zero_mul]
      exact (Real.exp_pos _).le
  have hcont_l : Continuous fun v : G ↦
      haarBumpFn F r (W⁻¹ * v) * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) :=
    ((continuous_haarBumpFn_csfp F r).comp (continuous_const.mul continuous_id)).mul
      continuous_const
  have hcont_r : Continuous fun v : G ↦ Real.exp (stapledLinkAct F.wilsonPlaq a₀ U ℓ v) := by
    have hact_c : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          F.continuous_wilsonPlaq.comp (continuous_const.mul continuous_id))
    exact Real.continuous_exp.comp hact_c
  have hint := MeasureTheory.integral_mono
    (continuous_integrable_probHaar hcont_l) (continuous_integrable_probHaar hcont_r) hpt
  rw [MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_left_eq_self (haarBumpFn F r) W⁻¹] at hint
  exact hint

/-- **`CSFP3c` (`stapledLinkKer_mismatch_le`):**
    Pointwise upper bound on the normalized single-link transition density `stapledLinkKer`
    whenever `v : G` deviates from `longTwoStep U (dblSite4D ℓ.1) ℓ.2` by at least `Δ_lo`
    (`6 * √(2 * δ_f) ≤ Δ_lo`) on fine small-field `U`: `exp(a₀ * d)` cancels identically. -/
theorem stapledLinkKer_mismatch_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f r Δ_lo : ℝ} (ha₀ : 0 ≤ a₀) (hδf : 0 ≤ δ_f) (hr : 0 < r)
    (hΔ : 6 * Real.sqrt (2 * δ_f) ≤ Δ_lo)
    {U : Link4D Nf → G}
    (hU : ∀ p_f : Plaquette4D Nf, F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f)
    (ℓ : Link4D Nc) {v : G}
    (hv : Δ_lo ≤ frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1)) :
    stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤
      (haarBumpMass G F r)⁻¹ *
        Real.exp (-a₀ * ((Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 - 72 * δ_f - r ^ 2)) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hcard_face : ((faceOffsets4D ℓ.2).card : ℝ) = 8 := by
    exact_mod_cast card_faceOffsets4D ℓ.2
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by
    have : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    exact_mod_cast this
  have hpath_le : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
      F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) ≤
        (d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 := by
    intro η hη σ
    set Γ := stapledPathHolonomy (Nf := Nf) U ℓ η σ
    set W := longTwoStep U (dblSite4D ℓ.1) ℓ.2
    have hstap := stapledPathHolonomy_vs_longTwoStep_frobNorm_le F hNf hU ℓ hη σ
    have hmul := frobNorm_rep_sub_one_mul_le_csfp F (W⁻¹ * Γ) (Γ⁻¹ * v)
    have hcan : (W⁻¹ * Γ) * (Γ⁻¹ * v) = W⁻¹ * v := by group
    rw [hcan] at hmul
    have hinv_eq : frobNorm (F.rep.ρ (W⁻¹ * Γ) - 1) = frobNorm (F.rep.ρ (Γ⁻¹ * W) - 1) := by
      rw [← frobNorm_rep_sub_one_inv_csfp F (Γ⁻¹ * W)]; congr 2; group
    rw [hinv_eq] at hmul
    have hdist : Δ_lo - 6 * Real.sqrt (2 * δ_f) ≤ frobNorm (F.rep.ρ (Γ⁻¹ * v) - 1) := by linarith
    have hsq : (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 ≤ frobNorm (F.rep.ρ (Γ⁻¹ * v) - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hdist 2
    have hwil := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (Γ⁻¹ * v)
    rw [hs1] at hwil
    linarith
  have hact_le : stapledLinkAct F.wilsonPlaq a₀ U ℓ v ≤
      a₀ * ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2) := by
    rw [stapledLinkAct_def]
    have hsum_le :
        ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) ≤
          192 * ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2) := by
      have h1 : ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            F.wilsonPlaq ((stapledPathHolonomy (Nf := Nf) U ℓ η σ)⁻¹ * v) ≤
          ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2) :=
        Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hpath_le η hη σ
      have hconst : ∑ η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
            ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2) =
          192 * ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_face, hcard_perm]
        ring
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_le (div_nonneg ha₀ (by norm_num : (0 : ℝ) ≤ 192))
    linarith
  have hnum : Real.exp (stapledLinkAct F.wilsonPlaq a₀ U ℓ v) ≤
      Real.exp (a₀ * ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2)) :=
    Real.exp_le_exp.mpr hact_le
  have hden := stapledLinkNorm_ge_haarBumpMass G F hNf ha₀ hδf hr hU ℓ
  have hbm_pos : 0 < haarBumpMass G F r := haarBumpMass_pos G F hr
  have hden_pos : 0 < haarBumpMass G F r * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2)) :=
    mul_pos hbm_pos (Real.exp_pos _)
  unfold stapledLinkKer
  calc Real.exp (stapledLinkAct F.wilsonPlaq a₀ U ℓ v) / stapledLinkNorm G F.wilsonPlaq a₀ U ℓ
      ≤ Real.exp (a₀ * ((d : ℝ) - (Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2)) /
          (haarBumpMass G F r * Real.exp (a₀ * ((d : ℝ) - 72 * δ_f - r ^ 2))) :=
        div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
    _ = (haarBumpMass G F r)⁻¹ *
          Real.exp (-a₀ * ((Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 - 72 * δ_f - r ^ 2)) := by
        rw [div_mul_eq_div_div, div_right_comm, ← Real.exp_sub, div_eq_inv_mul]
        congr 2
        ring

private lemma mul_le_one_csfp {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb₀ zero_le_one).trans_eq (mul_one 1)

private lemma measurable_cellCustomSmallFieldInd_csfp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (δ : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) :
    Measurable (cellCustomSmallFieldInd s δ hNf x : (Link4D Nf → G) → ℝ) := by
  classical
  have : ∀ μ, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  unfold cellCustomSmallFieldInd
  have hopen : IsOpen
      {U : Link4D Nf → G | ∀ p ∈ cellPlaqFinset (Nf := Nf) x,
        s 1 - s (plaquetteHolonomy4D U p) < δ} := by
    have heq :
        {U : Link4D Nf → G | ∀ p ∈ cellPlaqFinset (Nf := Nf) x,
          s 1 - s (plaquetteHolonomy4D U p) < δ} =
        ⋂ p ∈ cellPlaqFinset (Nf := Nf) x,
          {U : Link4D Nf → G | s 1 - s (plaquetteHolonomy4D U p) < δ} := by
      ext U; simp
    rw [heq]
    exact isOpen_biInter_finset fun p _ ↦
      isOpen_lt (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
        continuous_const
  exact measurable_const.indicator hopen.measurableSet

private lemma cellCustomSmallFieldInd_bounds_csfp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (U : Link4D Nf → G) :
    0 ≤ cellCustomSmallFieldInd s δ hNf x U ∧
    cellCustomSmallFieldInd s δ hNf x U ≤ 1 ∧
    0 ≤ 1 - cellCustomSmallFieldInd s δ hNf x U ∧
    1 - cellCustomSmallFieldInd s δ hNf x U ≤ 1 := by
  classical
  unfold cellCustomSmallFieldInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

private lemma all_fine_plaq_le_of_prod_ind_ne_zero_csfp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (δ : ℝ) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G}
    (hprod : (∏ x : Site4D Nc, cellCustomSmallFieldInd s δ hNf x U) ≠ 0) :
    ∀ p_f : Plaquette4D Nf, s 1 - s (plaquetteHolonomy4D U p_f) ≤ δ := by
  classical
  intro p_f
  let eqv := blockSiteEquiv hNf
  let x : Site4D Nc := (eqv.symm p_f.1).1
  let η : Fin 4 → Bool := (eqv.symm p_f.1).2
  have hmem : p_f ∈ cellPlaqFinset (Nf := Nf) x := by
    unfold cellPlaqFinset
    refine Finset.mem_image.mpr ⟨(η, p_f.2), Finset.mem_univ _, ?_⟩
    have hsite : blockSite4D (Nf := Nf) x η = p_f.1 := eqv.apply_symm_apply p_f.1
    exact Prod.ext hsite rfl
  have hne_x : cellCustomSmallFieldInd s δ hNf x U ≠ 0 := by
    intro hx0
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ x) hx0)
  unfold cellCustomSmallFieldInd at hne_x
  rw [Set.indicator_apply] at hne_x
  by_contra hgt
  push Not at hgt
  have hnot : ¬ ∀ p ∈ cellPlaqFinset (Nf := Nf) x, s 1 - s (plaquetteHolonomy4D U p) < δ := by
    intro hall; linarith [hall p_f hmem]
  exact hne_x (ite_eq_right hnot)

private lemma integral_oneLink_mul_stapledBlockKer_csfp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ)
    (U : Link4D Nf → G) (ℓ₀ : Link4D Nc) {φ : G → ℝ} (hφ : Continuous φ) :
    ∫ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V ∂(linkHaar4D G Nc) =
    ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
  classical
  let f : Link4D Nc → G → ℝ := fun ℓ v ↦
    if ℓ = ℓ₀ then φ v * stapledLinkKer G s a₀ U ℓ v else stapledLinkKer G s a₀ U ℓ v
  have hker_cont : ∀ ℓ : Link4D Nc, Continuous (fun v : G ↦ stapledLinkKer G s a₀ U ℓ v) := by
    intro ℓ
    have hact_c : Continuous fun v : G ↦ stapledLinkAct s a₀ U ℓ v := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
    unfold stapledLinkKer
    exact (Real.continuous_exp.comp hact_c).div_const _
  have hf_cont : ∀ ℓ : Link4D Nc, Continuous (f ℓ) := fun ℓ ↦ by
    dsimp only [f]
    by_cases h : ℓ = ℓ₀
    · simp only [ite_eq_left h]; exact hφ.mul (hker_cont ℓ)
    · simp only [ite_eq_right h]; exact hker_cont ℓ
  have hprod_eq : ∀ V : Link4D Nc → G,
      φ (V ℓ₀) * stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ U V =
        ∏ ℓ : Link4D Nc, f ℓ (V ℓ) := fun V ↦ by
    unfold stapledBlockKer
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ stapledLinkKer G s a₀ U ℓ (V ℓ))
      (Finset.mem_univ ℓ₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ f ℓ (V ℓ)) (Finset.mem_univ ℓ₀)]
    have h0 : f ℓ₀ (V ℓ₀) = φ (V ℓ₀) * stapledLinkKer G s a₀ U ℓ₀ (V ℓ₀) := by
      dsimp only [f]; simp
    have hrest : ∏ ℓ ∈ Finset.univ.erase ℓ₀, f ℓ (V ℓ) =
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, stapledLinkKer G s a₀ U ℓ (V ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      dsimp only [f]; exact ite_eq_right hne
    rw [h0, hrest, mul_assoc]
  simp_rw [hprod_eq]
  unfold linkHaar4D
  rw [integral_fintype_pi_prod (probHaar G) f hf_cont]
  rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ ∫ v : G, f ℓ v ∂(probHaar G))
    (Finset.mem_univ ℓ₀)]
  have h0_int : ∫ v : G, f ℓ₀ v ∂(probHaar G) =
      ∫ v : G, φ v * stapledLinkKer G s a₀ U ℓ₀ v ∂(probHaar G) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f]; simp
  have hrest_one : ∏ ℓ ∈ Finset.univ.erase ℓ₀, ∫ v : G, f ℓ v ∂(probHaar G) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
    have heq : (fun v ↦ f ℓ v) = fun v ↦ stapledLinkKer G s a₀ U ℓ v := by
      funext v; dsimp only [f]; exact ite_eq_right hne
    rw [heq, CovariantStapledBlockGauge4D.integral_stapledLinkKer G hs a₀ U ℓ]
  rw [h0_int, hrest_one, mul_one]

/-- **`CSFP3d` (`stapled_coarseRough_fineSmooth_l1_le`):**
    Unconditional, **zero-exponential-volume-blowup** coarse-rough / fine-smooth Peierls `L¹`
    bound via `integral_fintype_pi_prod` + Fubini: for **every** compact group `G`, **every**
    `FaithfulGaugeCarrier G d`, **every** doubled lattice `Nf = 2 * Nc`, and **every** continuous
    nonnegative weight `w : (Link4D Nf → G) → ℝ`,
    `∫ V, (1 - coarseSmallFieldCutoff F.wilsonPlaq δ_c V) *
        cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf w ∅ V ∂(linkHaar4D G Nc) ≤
      24 * |Site4D Nc| * (haarBumpMass G F r)⁻¹ *
        exp(-a₀ * ((Δ_lo - 6 * √(2 * δ_f))^2 / 2 - 72 * δ_f - r^2)) * ∫ U, w U`. -/
theorem stapled_coarseRough_fineSmooth_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f δ_c r Δ_lo : ℝ}
    (ha₀ : 0 ≤ a₀) (hδf : 0 ≤ δ_f) (hδc : 0 < δ_c) (hr : 0 < r)
    (hΔ_lo : 6 * Real.sqrt (2 * δ_f) ≤ Δ_lo)
    (hΔ_lt : Δ_lo < (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4)
    {w : (Link4D Nf → G) → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ U, 0 ≤ w U) :
    ∫ V : Link4D Nc → G,
      (1 - coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c V) *
        cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf w ∅ V ∂(linkHaar4D G Nc) ≤
      24 * (Fintype.card (Site4D Nc) : ℝ) * (haarBumpMass G F r)⁻¹ *
        Real.exp (-a₀ * ((Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 - 72 * δ_f - r ^ 2)) *
        ∫ U : Link4D Nf → G, w U ∂(linkHaar4D G Nf) := by
  classical
  have hs := F.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := fun h u ↦ by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
      inv_mul_cancel, F.rep.ρ_one, one_mul]
  obtain ⟨hχ_cont, _, hχ_01, _, _, hχ_union, hfac_props⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs hs_conj hδc
  let χ : (Link4D Nc → G) → ℝ := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
  let ind_all : (Link4D Nf → G) → ℝ := fun U ↦
    ∏ x : Site4D Nc, cellCustomSmallFieldInd F.wilsonPlaq δ_f hNf x U
  have hind_01 : ∀ U, 0 ≤ ind_all U ∧ ind_all U ≤ 1 := fun U ↦
    ⟨Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp F.wilsonPlaq δ_f hNf x U).1,
     Finset.prod_le_one₀
       (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp F.wilsonPlaq δ_f hNf x U).1)
       (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp F.wilsonPlaq δ_f hNf x U).2.1)⟩
  have hind_meas : Measurable ind_all :=
    Finset.measurable_prod Finset.univ fun x _ ↦
      measurable_cellCustomSmallFieldInd_csfp G hs δ_f hNf x
  -- Rewrite LHS as iterated integral and swap via Fubini.
  have hcell_emp : ∀ V : Link4D Nc → G,
      (1 - χ V) * cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf w ∅ V =
        ∫ U : Link4D Nf → G,
          (1 - χ V) * (ind_all U * (stapledBlockKer G F.wilsonPlaq a₀ U V * w U))
          ∂(linkHaar4D G Nf) := fun V ↦ by
    unfold cellCustomPolymerWeight
    have hcompl : (∅ : Finset (Site4D Nc))ᶜ = Finset.univ := by ext x; simp
    simp only [hcompl, Finset.prod_empty, mul_one]
    rw [← MeasureTheory.integral_const_mul]
  have hK_cont : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * w p.2 :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      (continuous_snd.prodMk continuous_fst)).mul (hw_cont.comp continuous_snd)
  have : Nonempty G := ⟨1⟩
  obtain ⟨M_Kw, hM_Kw⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hprod_int : Integrable
      (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        (1 - χ p.1) * (ind_all p.2 *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * w p.2)))
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
    have hmeas : Measurable
        (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          (1 - χ p.1) * (ind_all p.2 *
            (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ p.2 p.1 * w p.2))) :=
      ((continuous_const.sub hχ_cont).measurable.comp measurable_fst).mul
        ((hind_meas.comp measurable_snd).mul hK_cont.measurable)
    refine (integrable_const (max M_Kw 0)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have h1 := hM_Kw p (Set.mem_univ p)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by linarith [(hχ_01 p.1).2]), abs_of_nonneg (hind_01 p.2).1]
    have hK_le : |stapledBlockKer G F.wilsonPlaq a₀ p.2 p.1 * w p.2| ≤ max M_Kw 0 :=
      (by simpa [Real.norm_eq_abs] using h1 : _ ≤ M_Kw).trans (le_max_left _ _)
    calc (1 - χ p.1) * (ind_all p.2 * |stapledBlockKer G F.wilsonPlaq a₀ p.2 p.1 * w p.2|)
        ≤ 1 * (1 * max M_Kw 0) :=
          mul_le_mul (by linarith [(hχ_01 p.1).1])
            (mul_le_mul (hind_01 p.2).2 hK_le (abs_nonneg _) zero_le_one)
            (mul_nonneg (hind_01 p.2).1 (abs_nonneg _)) zero_le_one
      _ = max M_Kw 0 := by ring
  set C_mis : ℝ := (haarBumpMass G F r)⁻¹ *
    Real.exp (-a₀ * ((Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 - 72 * δ_f - r ^ 2))
  have hCmis_nn : 0 ≤ C_mis :=
    mul_nonneg (inv_nonneg.mpr (haarBumpMass_pos G F hr).le) (Real.exp_pos _).le
  set Δ_hi : ℝ := (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4
  have hΔ_gap : 0 < Δ_hi - Δ_lo := sub_pos.mpr hΔ_lt
  -- Inner bound for each fixed fine configuration `U : Link4D Nf → G`.
  have hinner : ∀ U : Link4D Nf → G,
      ∫ V : Link4D Nc → G,
        (1 - χ V) * (ind_all U * (stapledBlockKer G F.wilsonPlaq a₀ U V * w U))
        ∂(linkHaar4D G Nc) ≤
      (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * w U := fun U ↦ by
    by_cases hU0 : ind_all U = 0
    · simp only [hU0, zero_mul, mul_zero, MeasureTheory.integral_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCmis_nn)
        (hw_nn U)
    · have hU_sm : ∀ p_f : Plaquette4D Nf,
          F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ δ_f :=
        all_fine_plaq_le_of_prod_ind_ne_zero_csfp F.wilsonPlaq δ_f hNf hU0
      -- Define continuous 1-link mismatch ramp `ψ_ℓ(v)` for each coarse link `ℓ`.
      let ψ : Link4D Nc → G → ℝ := fun ℓ v ↦
        max 0 (min 1 ((frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) -
          Δ_lo) / (Δ_hi - Δ_lo)))
      have hψ_cont : ∀ ℓ : Link4D Nc, Continuous (ψ ℓ) := fun ℓ ↦
        continuous_const.max (continuous_const.min
          (((continuous_frobNorm.comp
            (((continuous_rep_csfp F).comp (continuous_const.mul continuous_id)).sub
              continuous_const)).sub continuous_const).div_const _))
      have hψ_01 : ∀ ℓ v, 0 ≤ ψ ℓ v ∧ ψ ℓ v ≤ 1 := fun ℓ v ↦
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      have hψ_one : ∀ ℓ v, Δ_hi ≤
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) →
          ψ ℓ v = 1 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : 1 ≤ (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) - Δ_lo) /
            (Δ_hi - Δ_lo) := (one_le_div hΔ_gap).mpr (by linarith)
        rw [min_eq_left hq]; exact max_eq_right zero_le_one
      have hψ_zero : ∀ ℓ v,
          frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) ≤ Δ_lo →
          ψ ℓ v = 0 := fun ℓ v hv ↦ by
        dsimp only [ψ]
        have hq : (frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1) - Δ_lo) /
            (Δ_hi - Δ_lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ_gap.le
        exact max_eq_left ((min_le_right 1 _).trans hq)
      have hsep : 28 * Real.sqrt (2 * δ_f) ≤ Real.sqrt (2 * δ_c) := by
        have hΔ_hi_eq : Δ_hi = (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4 := rfl
        linarith
      have hplaq_dom : ∀ (V : Link4D Nc → G) (p : Plaquette4D Nc),
          1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_c p V ≤
            ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) +
              ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
              ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) +
              ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) := fun V p ↦ by
        by_cases hp : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p) ≤ δ_c
        · rw [(hfac_props V p).2.2 hp]
          have h0 := (hψ_01 (p.1, p.2.1.1) (V (p.1, p.2.1.1))).1
          have h1 := (hψ_01 (shiftSite4D p.1 p.2.1.1, p.2.1.2)
            (V (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1
          have h2 := (hψ_01 (shiftSite4D p.1 p.2.1.2, p.2.1.1)
            (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1
          have h3 := (hψ_01 (p.1, p.2.1.2) (V (p.1, p.2.1.2))).1
          linarith
        · push Not at hp
          obtain ⟨ℓ, hℓ_mem, hℓ_dist, _⟩ :=
            coarseRough_fineSmooth_exists_link_deficit F hNf ha₀ hsep hU_sm V p hp.le
          have hle1 := (hfac_props V p).2.1
          have h0 := (hψ_01 (p.1, p.2.1.1) (V (p.1, p.2.1.1))).1
          have h1 := (hψ_01 (shiftSite4D p.1 p.2.1.1, p.2.1.2)
            (V (shiftSite4D p.1 p.2.1.1, p.2.1.2))).1
          have h2 := (hψ_01 (shiftSite4D p.1 p.2.1.2, p.2.1.1)
            (V (shiftSite4D p.1 p.2.1.2, p.2.1.1))).1
          have h3 := (hψ_01 (p.1, p.2.1.2) (V (p.1, p.2.1.2))).1
          rcases hℓ_mem with rfl | rfl | rfl | rfl
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
          · have hq := hψ_one _ _ hℓ_dist; linarith
      have hlink_int_le : ∀ ℓ : Link4D Nc,
          ∫ V : Link4D Nc → G,
            ψ ℓ (V ℓ) * stapledBlockKer G F.wilsonPlaq a₀ U V ∂(linkHaar4D G Nc) ≤ C_mis := by
        intro ℓ
        rw [integral_oneLink_mul_stapledBlockKer_csfp G hs a₀ U ℓ (hψ_cont ℓ)]
        have hker_c : Continuous fun v : G ↦ stapledLinkKer G F.wilsonPlaq a₀ U ℓ v := by
          have hact_c : Continuous fun v : G ↦ stapledLinkAct F.wilsonPlaq a₀ U ℓ v := by
            simp_rw [stapledLinkAct_def]
            exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
              continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
          unfold stapledLinkKer
          exact (Real.continuous_exp.comp hact_c).div_const _
        have hpt_v : ∀ v : G, ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v ≤ C_mis := fun v ↦ by
          by_cases hv : Δ_lo ≤ frobNorm (F.rep.ρ ((longTwoStep U (dblSite4D ℓ.1) ℓ.2)⁻¹ * v) - 1)
          · have hker := stapledLinkKer_mismatch_le G F hNf ha₀ hδf hr hΔ_lo hU_sm ℓ hv
            calc ψ ℓ v * stapledLinkKer G F.wilsonPlaq a₀ U ℓ v
                ≤ 1 * C_mis := mul_le_mul (hψ_01 ℓ v).2 hker
                  (CovariantStapledBlockGauge4D.stapledLinkKer_pos G hs a₀ U ℓ v).le zero_le_one
              _ = C_mis := one_mul C_mis
          · push Not at hv
            rw [hψ_zero ℓ v hv.le, zero_mul]
            exact hCmis_nn
        have hmono := MeasureTheory.integral_mono
          (continuous_integrable_probHaar ((hψ_cont ℓ).mul hker_c))
          (integrable_const C_mis) hpt_v
        rw [MeasureTheory.integral_const] at hmono
        simpa using hmono
      have hV_ker_cont : Continuous fun V : Link4D Nc → G ↦
          stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ U V :=
        (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
          (continuous_const.prodMk continuous_id)
      have hfactor_out :
          ∫ V : Link4D Nc → G,
            (1 - χ V) * (ind_all U * (stapledBlockKer G F.wilsonPlaq a₀ U V * w U))
            ∂(linkHaar4D G Nc) =
          (ind_all U * w U) *
            ∫ V : Link4D Nc → G, (1 - χ V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
      rw [hfactor_out]
      have hpt_V : ∀ V : Link4D Nc → G,
          (1 - χ V) * stapledBlockKer G F.wilsonPlaq a₀ U V ≤
            ∑ p : Plaquette4D Nc,
              (ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) * stapledBlockKer G F.wilsonPlaq a₀ U V) := by
        intro V
        have hkpos := (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
        calc (1 - χ V) * stapledBlockKer G F.wilsonPlaq a₀ U V
            ≤ (∑ p : Plaquette4D Nc, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_c p V)) *
                stapledBlockKer G F.wilsonPlaq a₀ U V :=
              mul_le_mul_of_nonneg_right (hχ_union V) hkpos
          _ = ∑ p : Plaquette4D Nc,
                (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_c p V) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V := Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun p _ ↦ by
              have h1 := mul_le_mul_of_nonneg_right (hplaq_dom V p) hkpos
              linarith
      have hint_link : ∀ ℓ : Link4D Nc,
          Integrable (fun V : Link4D Nc → G ↦
            ψ ℓ (V ℓ) * stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) := fun ℓ ↦
        integrable_continuous_linkHaar4D G
          (((hψ_cont ℓ).comp (continuous_apply ℓ)).mul hV_ker_cont)
      have hker_bound :
          ∫ V : Link4D Nc → G, (1 - χ V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc) ≤
            24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis := by
        have hmono := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hV_ker_cont))
          (integrable_finsetSum Finset.univ fun p _ ↦
            (((hint_link _).add (hint_link _)).add (hint_link _)).add (hint_link _))
          hpt_V
        rw [integral_finsetSum Finset.univ fun p _ ↦
          (((hint_link _).add (hint_link _)).add (hint_link _)).add (hint_link _)] at hmono
        have hsum_le :
            ∑ p : Plaquette4D Nc,
              ∫ V : Link4D Nc → G,
                (ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                    stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                    stapledBlockKer G F.wilsonPlaq a₀ U V +
                  ψ (p.1, p.2.1.2) (V (p.1, p.2.1.2)) * stapledBlockKer G F.wilsonPlaq a₀ U V)
                ∂(linkHaar4D G Nc) ≤
              ∑ _p : Plaquette4D Nc, (4 * C_mis) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h12 : MeasureTheory.Integrable (fun V : Link4D Nc → G ↦
              ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) :=
            (hint_link (p.1, p.2.1.1)).add (hint_link (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          have h123 : MeasureTheory.Integrable (fun V : Link4D Nc → G ↦
              ψ (p.1, p.2.1.1) (V (p.1, p.2.1.1)) * stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.1, p.2.1.2) (V (shiftSite4D p.1 p.2.1.1, p.2.1.2)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V +
                ψ (shiftSite4D p.1 p.2.1.2, p.2.1.1) (V (shiftSite4D p.1 p.2.1.2, p.2.1.1)) *
                  stapledBlockKer G F.wilsonPlaq a₀ U V) (linkHaar4D G Nc) :=
            h12.add (hint_link (shiftSite4D p.1 p.2.1.2, p.2.1.1))
          rw [MeasureTheory.integral_add h123 (hint_link (p.1, p.2.1.2)),
            MeasureTheory.integral_add h12 (hint_link (shiftSite4D p.1 p.2.1.2, p.2.1.1)),
            MeasureTheory.integral_add (hint_link (p.1, p.2.1.1))
              (hint_link (shiftSite4D p.1 p.2.1.1, p.2.1.2))]
          linarith [hlink_int_le (p.1, p.2.1.1), hlink_int_le (shiftSite4D p.1 p.2.1.1, p.2.1.2),
            hlink_int_le (shiftSite4D p.1 p.2.1.2, p.2.1.1), hlink_int_le (p.1, p.2.1.2)]
        have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) =
            6 * (Fintype.card (Site4D Nc) : ℝ) := by
          have hc1 := card_plaquette4D Nc
          have hc2 := card_site4D Nc
          rw [hc1, hc2]; push_cast; ring
        have hconst : ∑ _p : Plaquette4D Nc, (4 * C_mis) =
            24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]; ring
        exact hmono.trans (hsum_le.trans_eq hconst)
      have hiw_le : ind_all U * w U ≤ w U :=
        (mul_le_mul_of_nonneg_right (hind_01 U).2 (hw_nn U)).trans_eq (one_mul _)
      have hiw_nn : 0 ≤ ind_all U * w U := mul_nonneg (hind_01 U).1 (hw_nn U)
      have hkb_nn : 0 ≤ 24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis := by positivity
      calc (ind_all U * w U) *
            ∫ V : Link4D Nc → G, (1 - χ V) * stapledBlockKer G F.wilsonPlaq a₀ U V
              ∂(linkHaar4D G Nc)
          ≤ (ind_all U * w U) * (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) :=
            mul_le_mul_of_nonneg_left hker_bound hiw_nn
        _ ≤ w U * (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) :=
            mul_le_mul_of_nonneg_right hiw_le hkb_nn
        _ = (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * w U := mul_comm _ _
  -- Assemble the Fubini integral inequality.
  change ∫ V, (1 - χ V) * cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ hNf w ∅ V
    ∂(linkHaar4D G Nc) ≤ _
  simp_rw [hcell_emp]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hint_lhs : Integrable
      (fun U : Link4D Nf → G ↦ ∫ V : Link4D Nc → G,
        (1 - χ V) * (ind_all U * (stapledBlockKer G F.wilsonPlaq a₀ U V * w U))
        ∂(linkHaar4D G Nc))
      (linkHaar4D G Nf) := hprod_int.integral_prod_right
  have hint_rhs : Integrable
      (fun U : Link4D Nf → G ↦ (24 * (Fintype.card (Site4D Nc) : ℝ) * C_mis) * w U)
      (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hw_cont)
  have hfinal := MeasureTheory.integral_mono hint_lhs hint_rhs hinner
  rw [MeasureTheory.integral_const_mul] at hfinal
  refine hfinal.trans_eq ?_
  simp only [C_mis]
  ring

/-- **`CSFP3e` (`integral_cellCustomMayer_nonempty_eq_fineLargeField`):**
    Exact Fubini identity decoupling the `Λ ≠ ∅` cell-Mayer `L¹` pushforward mass completely from
    `stapledBlockKer`: for every continuous nonnegative weight `w : (Link4D Nf → G) → ℝ`,
    `∫ V, |∑ Λ ∈ univ.erase ∅, cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V| ∂(linkHaar4D G Nc) =
      ∫ U, (1 - ∏ x, cellCustomSmallFieldInd s δ_f hNf x U) * w U ∂(linkHaar4D G Nf)`. -/
theorem integral_cellCustomMayer_nonempty_eq_fineLargeField
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (δ_f a₀ : ℝ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {w : (Link4D Nf → G) → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ U, 0 ≤ w U) :
    ∫ V : Link4D Nc → G,
      |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
          cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V| ∂(linkHaar4D G Nc) =
    ∫ U : Link4D Nf → G,
      (1 - ∏ x : Site4D Nc, cellCustomSmallFieldInd s δ_f hNf x U) * w U ∂(linkHaar4D G Nf) := by
  classical
  have hcell_nn : ∀ (Λ : Finset (Site4D Nc)) (V : Link4D Nc → G),
      0 ≤ cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V := fun Λ V ↦ by
    unfold cellCustomPolymerWeight
    refine MeasureTheory.integral_nonneg fun U ↦
      mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ (hw_nn U))
    · exact Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).1
    · exact Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1
    · exact (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ U V).le
  have habs_eq : ∀ V : Link4D Nc → G,
      |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
          cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V| =
        ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D Nc))).erase ∅,
          cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V := fun V ↦
    abs_of_nonneg (Finset.sum_nonneg fun Λ _ ↦ hcell_nn Λ V)
  simp_rw [habs_eq]
  have hint_Λ : ∀ Λ : Finset (Site4D Nc),
      Integrable (fun V : Link4D Nc → G ↦ cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V)
        (linkHaar4D G Nc) := fun Λ ↦
    integrable_continuous_linkHaar4D G
      (continuous_cellCustomPolymerWeight G hs δ_f a₀ hNf hw_cont Λ)
  rw [integral_finsetSum _ fun Λ _ ↦ hint_Λ Λ]
  -- Fubini swap on each `Λ` individually.
  have hK_cont : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ p.2 p.1 * w p.2 :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      (continuous_snd.prodMk continuous_fst)).mul (hw_cont.comp continuous_snd)
  have : Nonempty G := ⟨1⟩
  obtain ⟨M_Kw, hM_Kw⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hswap_Λ : ∀ Λ : Finset (Site4D Nc),
      ∫ V : Link4D Nc → G, cellCustomPolymerWeight G s δ_f a₀ hNf w Λ V ∂(linkHaar4D G Nc) =
      ∫ U : Link4D Nf → G,
        ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
          (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))) * w U ∂(linkHaar4D G Nf) := by
    intro Λ
    let chiΛ : (Link4D Nf → G) → ℝ := fun U ↦
      (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
        (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))
    have hchi_meas : Measurable chiΛ :=
      (Finset.measurable_prod Λᶜ fun x _ ↦
          measurable_cellCustomSmallFieldInd_csfp G hs δ_f hNf x).mul
        (Finset.measurable_prod Λ fun x _ ↦
          measurable_const.sub (measurable_cellCustomSmallFieldInd_csfp G hs δ_f hNf x))
    have hchi_01 : ∀ U, 0 ≤ chiΛ U ∧ chiΛ U ≤ 1 := fun U ↦
      ⟨mul_nonneg
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).1)
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1),
       mul_le_one_csfp
          (Finset.prod_le_one₀
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).1)
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.1))
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1)
          (Finset.prod_le_one₀
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1)
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.2))⟩
    have hprod_int : Integrable
        (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
          chiΛ p.2 * (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a₀ p.2 p.1 * w p.2))
        ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by
      refine (integrable_const (max M_Kw 0)).mono'
        ((hchi_meas.comp measurable_snd).mul hK_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have h1 := hM_Kw p (Set.mem_univ p)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hchi_01 p.2).1]
      have hK_le : |stapledBlockKer G s a₀ p.2 p.1 * w p.2| ≤ max M_Kw 0 :=
        (by simpa [Real.norm_eq_abs] using h1 : _ ≤ M_Kw).trans (le_max_left _ _)
      calc chiΛ p.2 * |stapledBlockKer G s a₀ p.2 p.1 * w p.2|
          ≤ 1 * max M_Kw 0 := mul_le_mul (hchi_01 p.2).2 hK_le (abs_nonneg _) zero_le_one
        _ = max M_Kw 0 := one_mul _
    unfold cellCustomPolymerWeight
    change ∫ V : Link4D Nc → G, ∫ U : Link4D Nf → G,
        chiΛ U * (stapledBlockKer G s a₀ U V * w U) ∂(linkHaar4D G Nf) ∂(linkHaar4D G Nc) = _
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hrew : (fun V : Link4D Nc → G ↦ chiΛ U * (stapledBlockKer G s a₀ U V * w U)) =
        fun V ↦ (chiΛ U * w U) * stapledBlockKer G s a₀ U V := by
      funext V; ring
    rw [hrew, MeasureTheory.integral_const_mul,
      CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs a₀ U, mul_one]
  simp_rw [hswap_Λ]
  -- Pull sum back inside `∫ U` and evaluate the Mayer inclusion-exclusion sum.
  obtain ⟨W_max, hW_max⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hint_U : ∀ Λ : Finset (Site4D Nc),
      Integrable (fun U : Link4D Nf → G ↦
        ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
          (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))) * w U)
        (linkHaar4D G Nf) := fun Λ ↦ by
    have hmeas : Measurable (fun U : Link4D Nf → G ↦
        ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
          (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))) * w U) :=
      ((Finset.measurable_prod Λᶜ fun x _ ↦
          measurable_cellCustomSmallFieldInd_csfp G hs δ_f hNf x).mul
        (Finset.measurable_prod Λ fun x _ ↦
          measurable_const.sub (measurable_cellCustomSmallFieldInd_csfp G hs δ_f hNf x))).mul
        hw_cont.measurable
    refine (integrable_const (max W_max 0)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U ↦ ?_)
    have h1 := hW_max U (Set.mem_univ U)
    have h01 : 0 ≤ (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
        (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U)) ∧
        (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
          (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U)) ≤ 1 :=
      ⟨mul_nonneg
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).1)
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1),
       mul_le_one_csfp
          (Finset.prod_le_one₀
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).1)
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.1))
          (Finset.prod_nonneg fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1)
          (Finset.prod_le_one₀
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.1)
            (fun x _ ↦ (cellCustomSmallFieldInd_bounds_csfp s δ_f hNf x U).2.2.2))⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1]
    have hw_le : |w U| ≤ max W_max 0 :=
      (by simpa [Real.norm_eq_abs] using h1 : _ ≤ W_max).trans (le_max_left _ _)
    calc ((∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
            (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))) * |w U|
        ≤ 1 * max W_max 0 := mul_le_mul h01.2 hw_le (abs_nonneg _) zero_le_one
      _ = max W_max 0 := one_mul _
  rw [← integral_finsetSum _ fun Λ _ ↦ hint_U Λ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  have hmayer :
      (∑ Λ : Finset (Site4D Nc),
          (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
            (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U))) = 1 := by
    have hprod := Finset.prod_add
      (fun x : Site4D Nc ↦ 1 - cellCustomSmallFieldInd s δ_f hNf x U)
      (fun x : Site4D Nc ↦ cellCustomSmallFieldInd s δ_f hNf x U) Finset.univ
    have h1 : (∏ x ∈ (Finset.univ : Finset (Site4D Nc)),
        ((1 - cellCustomSmallFieldInd s δ_f hNf x U) +
          cellCustomSmallFieldInd s δ_f hNf x U)) = 1 :=
      Finset.prod_eq_one fun x _ ↦ by ring
    rw [h1] at hprod
    have hpow : (Finset.univ : Finset (Site4D Nc)).powerset = Finset.univ := by ext Λ; simp
    rw [hpow] at hprod
    calc (∑ Λ : Finset (Site4D Nc),
            (∏ x ∈ Λᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
              (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U)))
        = ∑ Λ : Finset (Site4D Nc),
            (∏ x ∈ Λ, (1 - cellCustomSmallFieldInd s δ_f hNf x U)) *
              (∏ x ∈ Finset.univ \ Λ, cellCustomSmallFieldInd s δ_f hNf x U) := by
          refine Finset.sum_congr rfl fun Λ _ ↦ ?_
          have hc : Finset.univ \ Λ = Λᶜ := by ext x; simp
          rw [hc, mul_comm]
      _ = 1 := hprod.symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)] at hmayer
  have hemp : (∏ x ∈ (∅ : Finset (Site4D Nc))ᶜ, cellCustomSmallFieldInd s δ_f hNf x U) *
      (∏ x ∈ (∅ : Finset (Site4D Nc)), (1 - cellCustomSmallFieldInd s δ_f hNf x U)) =
      ∏ x : Site4D Nc, cellCustomSmallFieldInd s δ_f hNf x U := by
    have hc : (∅ : Finset (Site4D Nc))ᶜ = Finset.univ := by ext x; simp
    rw [hc, Finset.prod_empty, mul_one]
  linarith

end CSFP3

/-! ## Section 4 (`CSFP4`): Finite-Depth Small-Field-Domain Descent & Weld to `Form B` -/

section CSFP4

local instance instNeZeroBoxHalf_csfp4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_csfp4 (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

private lemma card_boxHalf_and_Full_eq_csfp (L : ℕ) [NeZero L] :
    (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 ∧
    (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
  have hh : (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    rw [Fintype.card_pi, Fin.prod_univ_four, ZMod.card (boxHalf4D L 0),
      ZMod.card (boxHalf4D L 1), ZMod.card (boxHalf4D L 2), ZMod.card (boxHalf4D L 3)]
    dsimp [boxHalf4D]; push_cast; ring
  have hf : (Fintype.card (Site4D (boxFull4D L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [(boxFull4D_site_card_eq_two_mul_boxHalf4D L).1, Nat.cast_mul, Nat.cast_ofNat, hh]; ring
  exact ⟨hh, hf⟩

private lemma blockTheory_blockAlong_eq_append_csfp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ) :
    ∀ (as : List ℝ) (W : GradedBridgeReduction4D.SideTheory G),
      GradedBridgeReduction4D.blockTheory G hs a₀
        (GradedBridgeReduction4D.blockAlong G hs as W) =
      GradedBridgeReduction4D.blockAlong G hs (as ++ [a₀]) W
  | [], _ => rfl
  | a :: rest, W =>
      blockTheory_blockAlong_eq_append_csfp hs a₀ rest
        (GradedBridgeReduction4D.blockTheory G hs a W)

/-- **`CSFP4a` (`FiniteBanachPolymerTower`):**
    Finite-depth (`Fin (K + 1)`) graded Banach polymer tower covering levels `0, 1, ..., K` at
    dyadic sides `2 ^ j.val * M₀` (so every torus side is bounded by `2 ^ K * M₀`, matching the
    exact finite `m`-step bare-Wilson descent without requiring an infinite tower `∀ j : ℕ`). -/
structure FiniteBanachPolymerTower
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : FaithfulGaugeCarrier G d)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 : ℝ) (M₀ : ℕ) [NeZero M₀] (K : ℕ) where
  β_bare : ℝ
  β_eff : ℝ
  c_rect : ℝ
  Φ_loc : (PatchLinkIdx 6 → G) → ℝ
  sharpnesses : List ℝ
  level : ∀ j : Fin (K + 1), BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j.val * M₀)
  hbare_eq : ∀ j : Fin (K + 1), (level j).base.β_bare = β_bare
  hsharp_eq : ∀ j : Fin (K + 1), (level j).base.sharpnesses = sharpnesses
  heff_eq : ∀ j : Fin (K + 1), (level j).base.β_eff = β_eff
  hrect_eq : ∀ j : Fin (K + 1), (level j).base.c_rect = c_rect
  hΦ_eq : ∀ j : Fin (K + 1), (level j).base.Φ_loc = Φ_loc
  htube : ∀ j : Fin (K + 1),
    InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 (level j)

/-- **`CSFP4b` (`SmallFieldDomainSingleStepWitness`):**
    DAG-pure single-step witness descending `FiniteBanachPolymerTower ... (K + 1) → K`:
    - requires `hsmall_h_l1` / `hsmall_f_l1` **ONLY** on the coarse small-field domain under
      `coarseSmallFieldCutoff F.wilsonPlaq δ_c` (vanishing identically on coarse rough fields
      `∃ p, 2 * δ_c ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D V p)`);
    - requires only coarse large-field bound `δ_cr` and pure fine Boltzmann large-field bound
      `δ_flf` (zero `stapledBlockKer` coupling in `hflf_*`);
    - `CSFP3` unconditionally discharges BOTH the coarse-rough / fine-smooth mismatch `ε_mis` and
      the exact `Λ ≠ ∅` Fubini reduction! -/
structure SmallFieldDomainSingleStepWitness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀] (K : ℕ)
    (B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 κ B_banach : ℝ)
    (ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp : ℝ)
    (W : FiniteBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀ (K + 1)) where
  a₀ : ℝ
  ha₀ : 0 < a₀
  δ_f : ℝ
  δ_c : ℝ
  r_bump : ℝ
  Δ_lo : ℝ
  hδf_nn : 0 ≤ δ_f
  hδc_pos : 0 < δ_c
  hr_pos : 0 < r_bump
  hΔ_lo : 6 * Real.sqrt (2 * δ_f) ≤ Δ_lo
  hΔ_lt : Δ_lo < (Real.sqrt (2 * δ_c) - 4 * Real.sqrt (2 * δ_f)) / 4
  z_cell : ℝ
  hz_cell : 0 < z_cell
  β'_eff : ℝ
  c'_rect : ℝ
  hβ_drift :
    |β'_eff - (W.β_eff - faithfulOneLoopShift2 F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / W.β_eff)| ≤
      C_rem / W.β_eff ^ 2
  hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff
  Φ_reblock : (PatchLinkIdx 6 → G) → ℝ
  hreb_cont : Continuous Φ_reblock
  hreb_gi : IsPatchGaugeInvariant Φ_reblock
  hreb_bd : ∀ p : PatchLinkIdx 6 → G, |Φ_reblock p| ≤ ρ_p * B_Φ
  w_cube : Finset (FineCubeSite4D 6) → (PatchLinkIdx 6 → G) → ℝ
  k_cube : Finset (FineCubeSite4D 6) → ℝ
  hw_cont : ∀ γ₀ : Finset (FineCubeSite4D 6), Continuous (w_cube γ₀)
  hw_gi : ∀ γ₀ : Finset (FineCubeSite4D 6), IsPatchGaugeInvariant (w_cube γ₀)
  hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D 6)) (p : PatchLinkIdx 6 → G),
    |w_cube γ₀ p| ≤ |k_cube γ₀|
  hk_new : (∑ γ₀ : Finset (FineCubeSite4D 6), |k_cube γ₀|) ≤
    C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2
  hNf_h : ∀ (j : Fin (K + 1)) (μ : Fin 4),
    boxHalf4D (2 ^ (j.val + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j.val * M₀) μ
  hNf_f : ∀ (j : Fin (K + 1)) (μ : Fin 4),
    boxFull4D (2 ^ (j.val + 1) * M₀) μ = 2 * boxFull4D (2 ^ j.val * M₀) μ
  W_tot_h : ∀ j : Fin (K + 1), Finset (Site4D (boxHalf4D (2 ^ (j.val + 1) * M₀))) →
    (Link4D (boxHalf4D (2 ^ j.val * M₀)) → G) → ℝ
  K_tot_h : ∀ j : Fin (K + 1), Finset (Site4D (boxHalf4D (2 ^ (j.val + 1) * M₀))) → ℝ
  W_tot_f : ∀ j : Fin (K + 1), Finset (Site4D (boxFull4D (2 ^ (j.val + 1) * M₀))) →
    (Link4D (boxFull4D (2 ^ j.val * M₀)) → G) → ℝ
  K_tot_f : ∀ j : Fin (K + 1), Finset (Site4D (boxFull4D (2 ^ (j.val + 1) * M₀))) → ℝ
  hWt_h_cont : ∀ (j : Fin (K + 1)) γ, Continuous (W_tot_h j γ)
  hWt_f_cont : ∀ (j : Fin (K + 1)) γ, Continuous (W_tot_f j γ)
  hWKt_h : ∀ (j : Fin (K + 1)) γ U, |W_tot_h j γ U| ≤ |K_tot_h j γ|
  hWKt_f : ∀ (j : Fin (K + 1)) γ V, |W_tot_f j γ V| ≤ |K_tot_f j γ|
  hKt_h_norm : ∀ j : Fin (K + 1),
    sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀)) (K_tot_h j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  hKt_f_norm : ∀ j : Fin (K + 1),
    sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀)) (K_tot_f j) ≤
      B_poly + C_kp * Real.exp (-c_lf * W.β_eff)
  R'_true_h : ∀ j : Fin (K + 1), (Link4D (boxHalf4D (2 ^ j.val * M₀)) → G) → ℝ
  R'_true_f : ∀ j : Fin (K + 1), (Link4D (boxFull4D (2 ^ j.val * M₀)) → G) → ℝ
  hRt'_h_cont : ∀ j : Fin (K + 1), Continuous (R'_true_h j)
  hRt'_f_cont : ∀ j : Fin (K + 1), Continuous (R'_true_f j)
  hRt'_h_ct : ∀ (j : Fin (K + 1)) (U : Link4D (boxHalf4D (2 ^ j.val * M₀)) → G),
    |R'_true_h j U| ≤
      (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ))
  hRt'_f_ct : ∀ (j : Fin (K + 1)) (V : Link4D (boxFull4D (2 ^ j.val * M₀)) → G),
    |R'_true_f j V| ≤
      (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ))
  δ_sf : ℝ
  δ_cr : ℝ
  δ_flf : ℝ
  hδsf_nn : 0 ≤ δ_sf
  hδcr_nn : 0 ≤ δ_cr
  hδflf_nn : 0 ≤ δ_flf
  hsmall_h_l1 : ∀ j : Fin (K + 1),
    let B_fh := dressedBoltzmann4D F.wilsonPlaq (W.level j.succ).base.β_eff
      (W.level j.succ).base.c_rect
      (fun Uf' ↦ localPatchAction4D (W.level j.succ).base.Φ_loc Uf' +
        (W.level j.succ).base.R_wrap_h Uf')
    let B_ch := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun U' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
          R'_true_h j U'))
    ∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀)) F.wilsonPlaq δ_c U *
        |cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ (hNf_h j) B_fh ∅ U -
          z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀)))) * B_ch U|
        ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))) ≤
      δ_sf * (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀)))) *
        ∫ U, B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))))
  hsmall_f_l1 : ∀ j : Fin (K + 1),
    let B_ff := dressedBoltzmann4D F.wilsonPlaq (W.level j.succ).base.β_eff
      (W.level j.succ).base.c_rect
      (fun Vf' ↦ localPatchAction4D (W.level j.succ).base.Φ_loc Vf' +
        (W.level j.succ).base.R_wrap_f Vf')
    let B_cf := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun V' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
          R'_true_f j V'))
    ∫ V, coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀)) F.wilsonPlaq δ_c V *
        |cellCustomPolymerWeight G F.wilsonPlaq δ_f a₀ (hNf_f j) B_ff ∅ V -
          z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀)))) * B_cf V|
        ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))) ≤
      (2 * δ_sf) * (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀)))) *
        ∫ V, B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))))
  hcr_h_l1 : ∀ j : Fin (K + 1),
    let B_ch := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun U' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) U' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_h j) 7 (fun γ ↦ W_tot_h j γ U') Γ_c) +
          R'_true_h j U'))
    ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D (2 ^ j.val * M₀)) F.wilsonPlaq δ_c U) *
        B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀))) ≤
      δ_cr * ∫ U, B_ch U ∂(linkHaar4D G (boxHalf4D (2 ^ j.val * M₀)))
  hcr_f_l1 : ∀ j : Fin (K + 1),
    let B_cf := dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
      (fun V' ↦ localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule 6 w_cube p) V' +
        ((∑ Γ_c, reblockPolymerActivity (hNf_f j) 7 (fun γ ↦ W_tot_f j γ V') Γ_c) +
          R'_true_f j V'))
    ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D (2 ^ j.val * M₀)) F.wilsonPlaq δ_c V) *
        B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀))) ≤
      (2 * δ_cr) * ∫ V, B_cf V ∂(linkHaar4D G (boxFull4D (2 ^ j.val * M₀)))
  hflf_h_l1 : ∀ j : Fin (K + 1),
    let B_fh := dressedBoltzmann4D F.wilsonPlaq (W.level j.succ).base.β_eff
      (W.level j.succ).base.c_rect
      (fun Uf' ↦ localPatchAction4D (W.level j.succ).base.Φ_loc Uf' +
        (W.level j.succ).base.R_wrap_h Uf')
    ∫ Uf, (1 - ∏ x : Site4D (boxHalf4D (2 ^ j.val * M₀)),
          cellCustomSmallFieldInd F.wilsonPlaq δ_f (hNf_h j) x Uf) * B_fh Uf
        ∂(linkHaar4D G (boxHalf4D (2 ^ (j.val + 1) * M₀))) ≤
      δ_flf * ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 ^ (j.val + 1) * M₀)))
  hflf_f_l1 : ∀ j : Fin (K + 1),
    let B_ff := dressedBoltzmann4D F.wilsonPlaq (W.level j.succ).base.β_eff
      (W.level j.succ).base.c_rect
      (fun Vf' ↦ localPatchAction4D (W.level j.succ).base.Φ_loc Vf' +
        (W.level j.succ).base.R_wrap_f Vf')
    ∫ Vf, (1 - ∏ x : Site4D (boxFull4D (2 ^ j.val * M₀)),
          cellCustomSmallFieldInd F.wilsonPlaq δ_f (hNf_f j) x Vf) * B_ff Vf
        ∂(linkHaar4D G (boxFull4D (2 ^ (j.val + 1) * M₀))) ≤
      (2 * δ_flf) * ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 ^ (j.val + 1) * M₀)))
  hboot_bd : ∀ j : Fin (K + 1),
    let C_mis : ℝ := (haarBumpMass G F r_bump)⁻¹ *
      Real.exp (-a₀ * ((Δ_lo - 6 * Real.sqrt (2 * δ_f)) ^ 2 / 2 - 72 * δ_f - r_bump ^ 2))
    let ε_h : ℝ := 24 * (Fintype.card (Site4D (boxHalf4D (2 ^ j.val * M₀))) : ℝ) * C_mis
    let ε_f : ℝ := 24 * (Fintype.card (Site4D (boxFull4D (2 ^ j.val * M₀))) : ℝ) * C_mis
    let δ_step : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
    ε_h + δ_flf < 1 ∧
    ε_f + 2 * δ_flf < 1 ∧
    (δ_sf + δ_cr + ε_h + δ_flf) / (1 - ε_h - δ_flf) ≤ δ_step ∧
    (2 * δ_sf + 2 * δ_cr + ε_f + 2 * δ_flf) / (1 - ε_f - 2 * δ_flf) ≤ 2 * δ_step

/-- **`CSFP4c` (`finiteBanachTower_smallFieldDomain_step`):**
    Downward contraction step `FiniteBanachPolymerTower ... (K + 1) → K` discharging coarse-rough
    mismatch via `CSFP3d`, `Λ ≠ ∅` Fubini pushforward via `CSFP3e`, small-field-domain `L¹` closure
    via `CSFP2b`, and `< 1 / 2` polymer Banach contraction via `SPLR3c'` (`minSpan = 7`). -/
theorem finiteBanachTower_smallFieldDomain_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀] (K : ℕ)
    {B_Φ B_poly β_lo β_target β_hi C_rect η_wrap η_l1 κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hβt_pos : 0 < β_target) (hCr_nn : 0 ≤ C_rect) (hBΦ_nn : 0 ≤ B_Φ) (hBp_nn : 0 ≤ B_poly)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hA2_nn : 0 ≤ A_2) (hA0_nn : 0 ≤ A_0)
    (W : FiniteBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 M₀ (K + 1))
    (hhot : β_target < W.β_eff)
    (S : SmallFieldDomainSingleStepWitness G F M₀ K B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1
      κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)
    (hkp_le : C_kp * Real.exp (-c_lf * W.β_eff) ≤ B_poly)
    (hβ'_lo : β_lo ≤ S.β'_eff) (hβ'_hi : S.β'_eff ≤ β_hi)
    (hrect_cap : C_r1 / β_target ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / β_target + C_p2 / β_target ^ 2 ≤ (1 - ρ_p) * B_Φ) :
    let Φ'_loc : (PatchLinkIdx 6 → G) → ℝ :=
      fun p ↦ S.Φ_reblock p + patchFromFineCubeRule 6 S.w_cube p
    let η'_w : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
    let δ_l1 : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
    ∃ W' : FiniteBanachPolymerTower G d F B_Φ B_poly β_lo β_hi C_rect
        η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) M₀ K,
      W'.β_bare = W.β_bare ∧
      W'.sharpnesses = W.sharpnesses ++ [S.a₀] ∧
      W'.β_eff = S.β'_eff ∧
      W'.c_rect = S.c'_rect ∧
      W'.Φ_loc = Φ'_loc := by
  intro Φ'_loc η'_w δ_l1
  have hη'w_nn : 0 ≤ η'_w := by dsimp [η'_w]; positivity
  have hδl1_nn : 0 ≤ δ_l1 := by dsimp [δ_l1]; positivity
  obtain ⟨hc_cont, hc_gi, hc_sup⟩ :=
    continuous_and_gaugeInv_patchFromFineCubeRule 6 S.hw_cont S.hw_gi S.hw_bd
  have hrect_in : |W.c_rect| ≤ C_rect := by
    rw [← W.hrect_eq ⟨0, Nat.zero_lt_succ _⟩]; exact (W.htube ⟨0, Nat.zero_lt_succ _⟩).hrect_bd
  obtain ⟨hc'_bd, hpatch_two⟩ :=
    symanzikRect_and_patch_twoChannel_contraction hβt_pos hhot hCr_nn hBΦ_nn
      hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hrect_in S.hrect_step hrect_cap
  have hΦ'_cont : Continuous Φ'_loc := S.hreb_cont.add hc_cont
  have hΦ'_gi : IsPatchGaugeInvariant Φ'_loc := fun g P ↦ by
    dsimp [Φ'_loc]; rw [S.hreb_gi g P, hc_gi g P]
  have hΦ'_bd : ∀ p : PatchLinkIdx 6 → G, |Φ'_loc p| ≤ B_Φ :=
    hpatch_two S.Φ_reblock (patchFromFineCubeRule 6 S.w_cube) S.hreb_bd
      (fun p ↦ (hc_sup p).trans S.hk_new) hpatch_cap
  have hwrap_h_j : ∀ (j : Fin (K + 1)) (U : Link4D (boxHalf4D (2 ^ j.val * M₀)) → G),
      |S.R'_true_h j U| ≤ η'_w := fun j U ↦ by
    have hct := S.hRt'_h_ct j U
    rw [(card_boxHalf_and_Full_eq_csfp (2 ^ j.val * M₀)).1] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j.val
    have heq : 8 * (((2 ^ j.val * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ)) =
        8 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j.val := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  have hwrap_f_j : ∀ (j : Fin (K + 1)) (V : Link4D (boxFull4D (2 ^ j.val * M₀)) → G),
      |S.R'_true_f j V| ≤ 2 * η'_w := fun j V ↦ by
    have hct := S.hRt'_f_ct j V
    rw [(card_boxHalf_and_Full_eq_csfp (2 ^ j.val * M₀)).2] at hct
    have henv := (dyadicWrapEnvelope_antitone_of_four_le (half_pos hκ).le h4_le).2 j.val
    have heq : 16 * (((2 ^ j.val * M₀ : ℕ) : ℝ) ^ 4) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j.val * M₀ : ℕ) : ℝ)) =
        16 * B_banach * dyadicWrapEnvelope (κ / 2) M₀ j.val := by
      dsimp [dyadicWrapEnvelope]; ring
    rw [heq] at hct
    exact hct.trans ((mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq
      (by dsimp [η'_w]; ring))
  -- Construct coarse level `j : Fin (K + 1)` from fine level `j.succ : Fin (K + 2)`.
  have hex_j : ∀ j : Fin (K + 1),
      ∃ T'_j : BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ j.val * M₀),
        T'_j.base.β_bare = W.β_bare ∧
        T'_j.base.sharpnesses = W.sharpnesses ++ [S.a₀] ∧
        T'_j.base.β_eff = S.β'_eff ∧
        T'_j.base.c_rect = S.c'_rect ∧
        T'_j.base.Φ_loc = Φ'_loc ∧
        InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect
          η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T'_j := fun j ↦ by
    let L := 2 ^ j.val * M₀
    let Tf := W.level j.succ
    have hTf_tb := W.htube j.succ
    have hpow_succ : 2 * L = 2 ^ (j.val + 1) * M₀ := by dsimp [L]; ring
    -- Reblock coarse polymer channels (`minSpan = 7`) and verify `< 1 / 2` contraction.
    let W'_p_h : Finset (Site4D (boxHalf4D L)) → (Link4D (boxHalf4D L) → G) → ℝ :=
      fun Γ_c U ↦ reblockPolymerActivity (S.hNf_h j) 7 (fun γ ↦ S.W_tot_h j γ U) Γ_c
    let K'_p_h : Finset (Site4D (boxHalf4D L)) → ℝ :=
      reblockPolymerActivity (S.hNf_h j) 7 (fun γ ↦ |S.K_tot_h j γ|)
    let W'_p_f : Finset (Site4D (boxFull4D L)) → (Link4D (boxFull4D L) → G) → ℝ :=
      fun Γ_c V ↦ reblockPolymerActivity (S.hNf_f j) 7 (fun γ ↦ S.W_tot_f j γ V) Γ_c
    let K'_p_f : Finset (Site4D (boxFull4D L)) → ℝ :=
      reblockPolymerActivity (S.hNf_f j) 7 (fun γ ↦ |S.K_tot_f j γ|)
    have hW'p_h_cont : ∀ Γ_c, Continuous (W'_p_h Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_h]; unfold reblockPolymerActivity; split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ S.hWt_h_cont j γ
      · exact continuous_const
    have hW'p_f_cont : ∀ Γ_c, Continuous (W'_p_f Γ_c) := fun Γ_c ↦ by
      dsimp [W'_p_f]; unfold reblockPolymerActivity; split_ifs
      · exact continuous_finsetSum _ fun γ _ ↦ S.hWt_f_cont j γ
      · exact continuous_const
    have hWK'_h : ∀ Γ_c U, |W'_p_h Γ_c U| ≤ |K'_p_h Γ_c| := fun Γ_c U ↦ by
      dsimp [W'_p_h, K'_p_h]; unfold reblockPolymerActivity; split_ifs
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ S.hWKt_h j γ U).trans (le_abs_self _))
      · simp
    have hWK'_f : ∀ Γ_c V, |W'_p_f Γ_c V| ≤ |K'_p_f Γ_c| := fun Γ_c V ↦ by
      dsimp [W'_p_f, K'_p_f]; unfold reblockPolymerActivity; split_ifs
      · exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun γ _ ↦ S.hWKt_f j γ V).trans (le_abs_self _))
      · simp
    have hK'p_h_norm : sitePolymerNorm kappaBanachUV (boxHalf4D L) K'_p_h ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (S.hNf_h j) (fun γ ↦ |S.K_tot_h j γ|)).2
      have habs : sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀))
          (fun γ ↦ |S.K_tot_h j γ|) =
          sitePolymerNorm kappaBanachUV (boxHalf4D (2 ^ (j.val + 1) * M₀)) (S.K_tot_h j) := by
        unfold sitePolymerNorm polymerBanachNorm; simp only [abs_abs]
      rw [habs] at hc; linarith [S.hKt_h_norm j]
    have hK'p_f_norm : sitePolymerNorm kappaBanachUV (boxFull4D L) K'_p_f ≤ B_poly := by
      have hc := (sitePolymerNorm_reblock_le_half (S.hNf_f j) (fun γ ↦ |S.K_tot_f j γ|)).2
      have habs : sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀))
          (fun γ ↦ |S.K_tot_f j γ|) =
          sitePolymerNorm kappaBanachUV (boxFull4D (2 ^ (j.val + 1) * M₀)) (S.K_tot_f j) := by
        unfold sitePolymerNorm polymerBanachNorm; simp only [abs_abs]
      rw [habs] at hc; linarith [S.hKt_f_norm j]
    let R'_tot_h : (Link4D (boxHalf4D L) → G) → ℝ :=
      fun U ↦ (∑ Γ_c, W'_p_h Γ_c U) + S.R'_true_h j U
    let R'_tot_f : (Link4D (boxFull4D L) → G) → ℝ :=
      fun V ↦ (∑ Γ_c, W'_p_f Γ_c V) + S.R'_true_f j V
    have hR'_tot_h_cont : Continuous R'_tot_h :=
      (continuous_finsetSum _ fun Γ_c _ ↦ hW'p_h_cont Γ_c).add (S.hRt'_h_cont j)
    have hR'_tot_f_cont : Continuous R'_tot_f :=
      (continuous_finsetSum _ fun Γ_c _ ↦ hW'p_f_cont Γ_c).add (S.hRt'_f_cont j)
    -- Discharge coarse-rough mismatch (`CSFP3d`), `Λ ≠ ∅` Fubini (`CSFP3e`), and `CSFP2b`.
    have hstep_L : ∀ {Mf : ℕ} [NeZero Mf] (hMf : Mf = 2 * L)
        (T_f : GeneralRangeCoupledExitTheory G d F 6 B_Φ Mf)
        (hNfh : ∀ μ : Fin 4, boxHalf4D Mf μ = 2 * boxHalf4D L μ)
        (hNff : ∀ μ : Fin 4, boxFull4D Mf μ = 2 * boxFull4D L μ),
        (∫ U, |T_f.E_lf_h U| ∂(linkHaar4D G (boxHalf4D Mf)) ≤
          η_l1 * (T_f.z_half * dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect
            (boxHalf4D Mf) (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf'))) →
        (∫ V, |T_f.E_lf_f V| ∂(linkHaar4D G (boxFull4D Mf)) ≤
          (2 * η_l1) * (T_f.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect
            (boxFull4D Mf) (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf'))) →
        (∫ U, coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U *
            |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh
                (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                  (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')) ∅ U -
              S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
                dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                  (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U') U|
            ∂(linkHaar4D G (boxHalf4D L)) ≤
          S.δ_sf * (S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            ∫ U, dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U') U
              ∂(linkHaar4D G (boxHalf4D L)))) →
        (∫ V, coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V *
            |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff
                (dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
                  (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')) ∅ V -
              S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
                dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
                  (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V') V|
            ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * S.δ_sf) * (S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            ∫ V, dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V') V
              ∂(linkHaar4D G (boxFull4D L)))) →
        (∫ Uf, (1 - ∏ x : Site4D (boxHalf4D L),
              cellCustomSmallFieldInd F.wilsonPlaq S.δ_f hNfh x Uf) *
            dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
              (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf') Uf
            ∂(linkHaar4D G (boxHalf4D Mf)) ≤
          S.δ_flf * ∫ Uf, dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
            (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf') Uf
            ∂(linkHaar4D G (boxHalf4D Mf))) →
        (∫ Vf, (1 - ∏ x : Site4D (boxFull4D L),
              cellCustomSmallFieldInd F.wilsonPlaq S.δ_f hNff x Vf) *
            dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
              (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf') Vf
            ∂(linkHaar4D G (boxFull4D Mf)) ≤
          (2 * S.δ_flf) * ∫ Vf, dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
            (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf') Vf
            ∂(linkHaar4D G (boxFull4D Mf))) →
        ∃ T_c : GeneralRangeCoupledExitTheory G d F 6 B_Φ L,
          T_c.β_bare = T_f.β_bare ∧
          T_c.sharpnesses = T_f.sharpnesses ++ [S.a₀] ∧
          T_c.β_eff = S.β'_eff ∧
          T_c.c_rect = S.c'_rect ∧
          T_c.Φ_loc = Φ'_loc ∧
          T_c.R_wrap_h = R'_tot_h ∧
          T_c.R_wrap_f = R'_tot_f ∧
          (∫ U, |T_c.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
            (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) *
              (T_c.z_half * dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxHalf4D L)
                (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U'))) ∧
          (∫ V, |T_c.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
            (2 * (η_l1 + δ_l1 + 2 * η_l1 * δ_l1)) *
              (T_c.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxFull4D L)
                (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V'))) := by
      intro Mf _ hMf T_f hNfh hNff hEf_h hEf_f hsm_h hsm_f hfl_h hfl_f
      subst hMf
      have hs := F.continuous_wilsonPlaq
      let B_fh := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf')
      let B_ff := dressedBoltzmann4D F.wilsonPlaq T_f.β_eff T_f.c_rect
        (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf')
      let B_ch := dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
        (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')
      let B_cf := dressedBoltzmann4D F.wilsonPlaq S.β'_eff S.c'_rect
        (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')
      have hBfh_cont : Continuous B_fh :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add T_f.hR_h_cont)))
      have hBff_cont : Continuous B_ff :=
        (continuous_wilsonBoltzmann4D G hs T_f.β_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D T_f.hΦ_cont).add T_f.hR_f_cont)))
      have hBch_cont : Continuous B_ch :=
        (continuous_wilsonBoltzmann4D G hs S.β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add hR'_tot_h_cont)))
      have hBcf_cont : Continuous B_cf :=
        (continuous_wilsonBoltzmann4D G hs S.β'_eff).mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add
              ((continuous_localPatchAction4D hΦ'_cont).add hR'_tot_f_cont)))
      have hBfh_nn : ∀ U, 0 ≤ B_fh U := fun U ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBff_nn : ∀ V, 0 ≤ B_ff V := fun V ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBch_nn : ∀ U, 0 ≤ B_ch U := fun U ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hBcf_nn : ∀ V, 0 ≤ B_cf V := fun V ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      -- Apply `CSFP3d` (`stapled_coarseRough_fineSmooth_l1_le`) on both half and full boxes.
      have hmis_h_raw := stapled_coarseRough_fineSmooth_l1_le G F hNfh S.ha₀.le S.hδf_nn
        S.hδc_pos S.hr_pos S.hΔ_lo S.hΔ_lt hBfh_cont hBfh_nn
      have hmis_f_raw := stapled_coarseRough_fineSmooth_l1_le G F hNff S.ha₀.le S.hδf_nn
        S.hδc_pos S.hr_pos S.hΔ_lo S.hΔ_lt hBff_cont hBff_nn
      have hW0_h_nn : ∀ U, 0 ≤ cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh ∅ U :=
        fun U ↦ MeasureTheory.integral_nonneg fun Uf ↦ mul_nonneg
          (mul_nonneg
            (Finset.prod_nonneg fun x _ ↦
              (cellCustomSmallFieldInd_bounds_csfp F.wilsonPlaq S.δ_f hNfh x Uf).1)
            (by simp))
          (mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs S.a₀ Uf U).le
            (hBfh_nn Uf))
      have hW0_f_nn : ∀ V, 0 ≤ cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff ∅ V :=
        fun V ↦ MeasureTheory.integral_nonneg fun Vf ↦ mul_nonneg
          (mul_nonneg
            (Finset.prod_nonneg fun x _ ↦
              (cellCustomSmallFieldInd_bounds_csfp F.wilsonPlaq S.δ_f hNff x Vf).1)
            (by simp))
          (mul_nonneg (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs S.a₀ Vf V).le
            (hBff_nn Vf))
      have hmis_h : ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U) *
          |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh ∅ U|
          ∂(linkHaar4D G (boxHalf4D L)) ≤
          (24 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * (haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2))) *
          ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) := by
        simpa only [abs_of_nonneg (hW0_h_nn _)] using hmis_h_raw
      have hmis_f : ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V) *
          |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff ∅ V|
          ∂(linkHaar4D G (boxFull4D L)) ≤
          (24 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) * (haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2))) *
          ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) := by
        simpa only [abs_of_nonneg (hW0_f_nn _)] using hmis_f_raw
      -- Apply `CSFP3e` (`integral_cellCustomMayer_nonempty_eq_fineLargeField`) on both boxes.
      have hmayer_h_eq := integral_cellCustomMayer_nonempty_eq_fineLargeField G hs S.δ_f S.a₀ hNfh
        hBfh_cont hBfh_nn
      have hmayer_f_eq := integral_cellCustomMayer_nonempty_eq_fineLargeField G hs S.δ_f S.a₀ hNff
        hBff_cont hBff_nn
      have hflf_h' : ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh Λ U|
          ∂(linkHaar4D G (boxHalf4D L)) ≤
          S.δ_flf * ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) := by
        rw [hmayer_h_eq]; exact hfl_h
      have hflf_f' : ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
          cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff Λ V|
          ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * S.δ_flf) * ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) := by
        rw [hmayer_f_eq]; exact hfl_f
      -- Apply `CSFP2b` (`stapled_smallFieldDomain_l1_bootstrap`) on both half and full boxes!
      obtain ⟨hεh_lt1, hεf_lt1, hεh_bd, hεf_bd⟩ := S.hboot_bd j
      have hCmis_nn : 0 ≤ (haarBumpMass G F S.r_bump)⁻¹ *
          Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
            S.r_bump ^ 2)) :=
        mul_nonneg (inv_nonneg.mpr (haarBumpMass_pos G F S.hr_pos).le) (Real.exp_pos _).le
      have hεh_nn : 0 ≤ 24 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) *
          ((haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2))) := by positivity
      have hεf_nn : 0 ≤ 24 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) *
          ((haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2))) := by positivity
      have hmis_h_assoc : ∫ U,
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U) *
          |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh ∅ U|
          ∂(linkHaar4D G (boxHalf4D L)) ≤
          (24 * (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * ((haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2)))) *
          ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) := by
        simpa only [mul_assoc] using hmis_h
      have hmis_f_assoc : ∫ V,
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V) *
          |cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff ∅ V|
          ∂(linkHaar4D G (boxFull4D L)) ≤
          (24 * (Fintype.card (Site4D (boxFull4D L)) : ℝ) * ((haarBumpMass G F S.r_bump)⁻¹ *
            Real.exp (-S.a₀ * ((S.Δ_lo - 6 * Real.sqrt (2 * S.δ_f)) ^ 2 / 2 - 72 * S.δ_f -
              S.r_bump ^ 2)))) *
          ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) := by
        simpa only [mul_assoc] using hmis_f
      obtain ⟨hΔEh_cont, hpush_h, hΔEh_l1_raw⟩ := stapled_smallFieldDomain_l1_bootstrap G F hNfh
        S.hδc_pos S.hz_cell hεh_nn S.hδflf_nn hεh_lt1 hBfh_cont hBch_cont hBch_nn
        hsm_h (S.hcr_h_l1 j) hmis_h_assoc hflf_h'
      obtain ⟨hΔEf_cont, hpush_f, hΔEf_l1_raw⟩ := stapled_smallFieldDomain_l1_bootstrap G F hNff
        S.hδc_pos S.hz_cell hεf_nn (by linarith [S.hδflf_nn]) hεf_lt1 hBff_cont hBcf_cont hBcf_nn
        hsm_f (S.hcr_f_l1 j) hmis_f_assoc hflf_f'
      let ΔE_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U *
            (cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh ∅ U -
              S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * B_ch U) +
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U) *
            cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh ∅ U -
          (1 - coarseSmallFieldCutoff (Nc := boxHalf4D L) F.wilsonPlaq S.δ_c U) *
            (S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * B_ch U) +
          ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D L)))).erase ∅,
            cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNfh B_fh Λ U
      let ΔE_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V *
            (cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff ∅ V -
              S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * B_cf V) +
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V) *
            cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff ∅ V -
          (1 - coarseSmallFieldCutoff (Nc := boxFull4D L) F.wilsonPlaq S.δ_c V) *
            (S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * B_cf V) +
          ∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D L)))).erase ∅,
            cellCustomPolymerWeight G F.wilsonPlaq S.δ_f S.a₀ hNff B_ff Λ V
      have hZch_nn : 0 ≤ S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
          ∫ U, B_ch U ∂(linkHaar4D G (boxHalf4D L)) :=
        mul_nonneg (pow_pos S.hz_cell _).le (MeasureTheory.integral_nonneg hBch_nn)
      have hZcf_nn : 0 ≤ S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
          ∫ V, B_cf V ∂(linkHaar4D G (boxFull4D L)) :=
        mul_nonneg (pow_pos S.hz_cell _).le (MeasureTheory.integral_nonneg hBcf_nn)
      have hΔEh_l1 : ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
          δ_l1 * (S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxHalf4D L)
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')) :=
        hΔEh_l1_raw.trans (mul_le_mul_of_nonneg_right hεh_bd hZch_nn)
      have hΔEf_l1 : ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * δ_l1) * (S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxFull4D L)
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')) :=
        hΔEf_l1_raw.trans (mul_le_mul_of_nonneg_right hεf_bd hZcf_nn)
      -- Assemble coarse `GeneralRangeCoupledExitTheory` using `stapledBlockKer_l1_pushforward_le`.
      obtain ⟨hKEh_cont, _, hKEh_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs S.a₀ T_f.hE_h_cont
      obtain ⟨hKEf_cont, _, hKEf_l1⟩ := stapledBlockKer_l1_pushforward_le G
        (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs S.a₀ T_f.hE_f_cont
      let z_coarse : ℝ := T_f.z_half * S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L)))
      have hzc_pos : 0 < z_coarse := mul_pos T_f.hz_half_pos (pow_pos S.hz_cell _)
      have hzc_sq : z_coarse ^ 2 =
          T_f.z_half ^ 2 * S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) :=
        (boxFull4D_site_card_eq_two_mul_boxHalf4D L).2 T_f.z_half S.z_cell
      let E'_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
        T_f.z_half * ΔE_h U +
          ∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
              F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf ∂(linkHaar4D G (boxHalf4D (2 * L)))
      let E'_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
        T_f.z_half ^ 2 * ΔE_f V +
          ∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf ∂(linkHaar4D G (boxFull4D (2 * L)))
      let T_c : GeneralRangeCoupledExitTheory G d F 6 B_Φ L :=
        { sideTheory := GradedBridgeReduction4D.blockTheory G hs S.a₀ T_f.sideTheory
          β_eff := S.β'_eff
          c_rect := S.c'_rect
          Φ_loc := Φ'_loc
          hΦ_cont := hΦ'_cont
          hΦ_gi := hΦ'_gi
          β_bare := T_f.β_bare
          hβ_bare := T_f.hβ_bare
          sharpnesses := T_f.sharpnesses ++ [S.a₀]
          hsharp_pos := fun a ha ↦ by
            rcases List.mem_append.mp ha with h1 | h2
            · exact T_f.hsharp_pos a h1
            · rw [List.mem_singleton.mp h2]; exact S.ha₀
          hpush := by
            rw [T_f.hpush, blockTheory_blockAlong_eq_append_csfp hs S.a₀]
          z_half := z_coarse
          hz_half_pos := hzc_pos
          R_wrap_h := R'_tot_h
          R_wrap_f := R'_tot_f
          E_lf_h := E'_h
          E_lf_f := E'_f
          hR_h_cont := hR'_tot_h_cont
          hR_f_cont := hR'_tot_f_cont
          hE_h_cont := (continuous_const.mul hΔEh_cont).add hKEh_cont
          hE_f_cont := (continuous_const.mul hΔEf_cont).add hKEf_cont
          hdensity_half := fun U ↦ by
            change (∫ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                F.wilsonPlaq S.a₀ Uf U * (T_f.sideTheory (2 * L)).half Uf
                ∂(linkHaar4D G (boxHalf4D (2 * L)))) = _
            have hpt : ∀ Uf, stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                F.wilsonPlaq S.a₀ Uf U * (T_f.sideTheory (2 * L)).half Uf =
                T_f.z_half * (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                  F.wilsonPlaq S.a₀ Uf U * B_fh Uf) +
                  stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
                    F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf := fun Uf ↦ by
              rw [T_f.hdensity_half Uf]; dsimp [B_fh]; ring
            simp_rw [hpt]
            have hK_left := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
              (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs S.a₀ U
            have hi1 : MeasureTheory.Integrable (fun Uf ↦ T_f.z_half *
                (stapledBlockKer G F.wilsonPlaq S.a₀ Uf U * B_fh Uf))
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBfh_cont))
            have hi2 : MeasureTheory.Integrable
                (fun Uf ↦ stapledBlockKer G F.wilsonPlaq S.a₀ Uf U * T_f.E_lf_h Uf)
                (linkHaar4D G (boxHalf4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_h_cont)
            rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul]
            change T_f.z_half * stepStapledWeight G F.wilsonPlaq S.a₀ B_fh U + _ = _
            rw [hpush_h U]; dsimp only [z_coarse, E'_h]; ring
          hdensity_full := fun V ↦ by
            change (∫ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                F.wilsonPlaq S.a₀ Vf V * (T_f.sideTheory (2 * L)).full Vf
                ∂(linkHaar4D G (boxFull4D (2 * L)))) = _
            have hpt : ∀ Vf, stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                F.wilsonPlaq S.a₀ Vf V * (T_f.sideTheory (2 * L)).full Vf =
                T_f.z_half ^ 2 * (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                  F.wilsonPlaq S.a₀ Vf V * B_ff Vf) +
                  stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
                    F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf := fun Vf ↦ by
              rw [T_f.hdensity_full Vf]; dsimp [B_ff]; ring
            simp_rw [hpt]
            have hK_left := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
              (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs S.a₀ V
            have hi1 : MeasureTheory.Integrable (fun Vf ↦ T_f.z_half ^ 2 *
                (stapledBlockKer G F.wilsonPlaq S.a₀ Vf V * B_ff Vf))
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (continuous_const.mul (hK_left.mul hBff_cont))
            have hi2 : MeasureTheory.Integrable
                (fun Vf ↦ stapledBlockKer G F.wilsonPlaq S.a₀ Vf V * T_f.E_lf_f Vf)
                (linkHaar4D G (boxFull4D (2 * L))) :=
              integrable_continuous_linkHaar4D G (hK_left.mul T_f.hE_f_cont)
            rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul]
            change T_f.z_half ^ 2 * stepStapledWeight G F.wilsonPlaq S.a₀ B_ff V + _ = _
            rw [hpush_f V, hzc_sq]; dsimp only [E'_f]; ring }
      -- Propagate `L¹` bounds from `η_l1` and `δ_l1` to `η_l1 + δ_l1 + 2 * η_l1 * δ_l1`.
      have hZf_h_le : dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect (boxHalf4D (2 * L))
            (fun Uf' ↦ localPatchAction4D T_f.Φ_loc Uf' + T_f.R_wrap_h Uf') ≤
          (1 + δ_l1) * (S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) *
            dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxHalf4D L)
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')) := by
        have hswap : ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) =
            ∫ U, stepStapledWeight G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
              F.wilsonPlaq S.a₀ B_fh U ∂(linkHaar4D G (boxHalf4D L)) := by
          have hj : Continuous fun p :
              (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D (2 * L)) → G) ↦
              stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * B_fh p.2 :=
            ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs S.a₀).comp
              (continuous_snd.prodMk continuous_fst)).mul (hBfh_cont.comp continuous_snd)
          have hint_prod : MeasureTheory.Integrable
              (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D (2 * L)) → G) ↦
                stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * B_fh p.2)
              ((linkHaar4D G (boxHalf4D L)).prod (linkHaar4D G (boxHalf4D (2 * L)))) :=
            hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hsw := MeasureTheory.integral_integral_swap
            (f := fun (U : Link4D (boxHalf4D L) → G) (Uf : Link4D (boxHalf4D (2 * L)) → G) ↦
              stapledBlockKer G F.wilsonPlaq S.a₀ Uf U * B_fh Uf) hint_prod
          dsimp only [stepStapledWeight]
          rw [hsw]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Uf ↦ ?_)
          dsimp only
          rw [MeasureTheory.integral_mul_const,
            CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs S.a₀ Uf, one_mul]
        unfold dressedPartition4D
        change ∫ Uf, B_fh Uf ∂(linkHaar4D G (boxHalf4D (2 * L))) ≤ _
        rw [hswap]
        simp_rw [hpush_h]
        have hi1 : MeasureTheory.Integrable (fun U ↦
            S.z_cell ^ (Fintype.card (Site4D (boxHalf4D L))) * B_ch U)
            (linkHaar4D G (boxHalf4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul hBch_cont)
        rw [MeasureTheory.integral_add hi1 (integrable_continuous_linkHaar4D G hΔEh_cont),
          MeasureTheory.integral_const_mul]
        have hle := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G hΔEh_cont)
          (integrable_continuous_linkHaar4D G hΔEh_cont.abs) (fun U ↦ le_abs_self (ΔE_h U))
        unfold dressedPartition4D at hΔEh_l1
        linarith
      have hZf_f_le : dressedPartition4D G F.wilsonPlaq T_f.β_eff T_f.c_rect (boxFull4D (2 * L))
            (fun Vf' ↦ localPatchAction4D T_f.Φ_loc Vf' + T_f.R_wrap_f Vf') ≤
          (1 + 2 * δ_l1) * (S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) *
            dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxFull4D L)
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')) := by
        have hswap : ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) =
            ∫ V, stepStapledWeight G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
              F.wilsonPlaq S.a₀ B_ff V ∂(linkHaar4D G (boxFull4D L)) := by
          have hj : Continuous fun p :
              (Link4D (boxFull4D L) → G) × (Link4D (boxFull4D (2 * L)) → G) ↦
              stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * B_ff p.2 :=
            ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G hs S.a₀).comp
              (continuous_snd.prodMk continuous_fst)).mul (hBff_cont.comp continuous_snd)
          have hint_prod : MeasureTheory.Integrable
              (fun p : (Link4D (boxFull4D L) → G) × (Link4D (boxFull4D (2 * L)) → G) ↦
                stapledBlockKer G F.wilsonPlaq S.a₀ p.2 p.1 * B_ff p.2)
              ((linkHaar4D G (boxFull4D L)).prod (linkHaar4D G (boxFull4D (2 * L)))) :=
            hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hsw := MeasureTheory.integral_integral_swap
            (f := fun (V : Link4D (boxFull4D L) → G) (Vf : Link4D (boxFull4D (2 * L)) → G) ↦
              stapledBlockKer G F.wilsonPlaq S.a₀ Vf V * B_ff Vf) hint_prod
          dsimp only [stepStapledWeight]
          rw [hsw]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Vf ↦ ?_)
          dsimp only
          rw [MeasureTheory.integral_mul_const,
            CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs S.a₀ Vf, one_mul]
        unfold dressedPartition4D
        change ∫ Vf, B_ff Vf ∂(linkHaar4D G (boxFull4D (2 * L))) ≤ _
        rw [hswap]
        simp_rw [hpush_f]
        have hi1 : MeasureTheory.Integrable (fun V ↦
            S.z_cell ^ (Fintype.card (Site4D (boxFull4D L))) * B_cf V)
            (linkHaar4D G (boxFull4D L)) :=
          integrable_continuous_linkHaar4D G (continuous_const.mul hBcf_cont)
        rw [MeasureTheory.integral_add hi1 (integrable_continuous_linkHaar4D G hΔEf_cont),
          MeasureTheory.integral_const_mul]
        have hle := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G hΔEf_cont)
          (integrable_continuous_linkHaar4D G hΔEf_cont.abs) (fun V ↦ le_abs_self (ΔE_f V))
        unfold dressedPartition4D at hΔEf_l1
        linarith
      have hTc_l1_h : ∫ U, |T_c.E_lf_h U| ∂(linkHaar4D G (boxHalf4D L)) ≤
          (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) *
            (T_c.z_half * dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxHalf4D L)
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')) := by
        have htri := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G T_c.hE_h_cont.abs)
          ((integrable_continuous_linkHaar4D G (continuous_const.mul hΔEh_cont).abs).add
            (integrable_continuous_linkHaar4D G hKEh_cont.abs))
          (fun U ↦ abs_add_le _ _)
        rw [MeasureTheory.integral_add'
          (integrable_continuous_linkHaar4D G (continuous_const.mul hΔEh_cont).abs)
          (integrable_continuous_linkHaar4D G hKEh_cont.abs)] at htri
        simp only [Pi.mul_apply] at htri
        have h1 : ∫ U, |T_f.z_half * ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) =
            T_f.z_half * ∫ U, |ΔE_h U| ∂(linkHaar4D G (boxHalf4D L)) := by
          simp_rw [abs_mul, abs_of_pos T_f.hz_half_pos]; exact MeasureTheory.integral_const_mul _ _
        rw [h1] at htri
        have h2 := mul_le_mul_of_nonneg_left hΔEh_l1 T_f.hz_half_pos.le
        have h3 := hKEh_l1.trans hEf_h
        have h4 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZf_h_le T_f.hz_half_pos.le) hTf_tb.hηl1_nn
        have hηδ_nn : 0 ≤ η_l1 * δ_l1 * (z_coarse *
            dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxHalf4D L)
              (fun U' ↦ localPatchAction4D Φ'_loc U' + R'_tot_h U')) :=
          mul_nonneg (mul_nonneg hTf_tb.hηl1_nn hδl1_nn)
            (mul_nonneg hzc_pos.le (MeasureTheory.integral_nonneg hBch_nn))
        dsimp only [T_c, z_coarse] at htri h2 h3 h4 hηδ_nn ⊢
        linarith
      have hTc_l1_f : ∫ V, |T_c.E_lf_f V| ∂(linkHaar4D G (boxFull4D L)) ≤
          (2 * (η_l1 + δ_l1 + 2 * η_l1 * δ_l1)) *
            (T_c.z_half ^ 2 * dressedPartition4D G F.wilsonPlaq S.β'_eff S.c'_rect (boxFull4D L)
              (fun V' ↦ localPatchAction4D Φ'_loc V' + R'_tot_f V')) := by
        have htri := MeasureTheory.integral_mono
          (integrable_continuous_linkHaar4D G T_c.hE_f_cont.abs)
          ((integrable_continuous_linkHaar4D G (continuous_const.mul hΔEf_cont).abs).add
            (integrable_continuous_linkHaar4D G hKEf_cont.abs))
          (fun V ↦ abs_add_le _ _)
        rw [MeasureTheory.integral_add'
          (integrable_continuous_linkHaar4D G (continuous_const.mul hΔEf_cont).abs)
          (integrable_continuous_linkHaar4D G hKEf_cont.abs)] at htri
        simp only [Pi.mul_apply] at htri
        have h1 : ∫ V, |T_f.z_half ^ 2 * ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) =
            T_f.z_half ^ 2 * ∫ V, |ΔE_f V| ∂(linkHaar4D G (boxFull4D L)) := by
          simp_rw [abs_mul, abs_of_pos (pow_pos T_f.hz_half_pos 2)]
          exact MeasureTheory.integral_const_mul _ _
        rw [h1] at htri
        have h2 := mul_le_mul_of_nonneg_left hΔEf_l1 (pow_pos T_f.hz_half_pos 2).le
        have h3 := hKEf_l1.trans hEf_f
        have h4 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZf_f_le (pow_pos T_f.hz_half_pos 2).le)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hTf_tb.hηl1_nn)
        dsimp only [T_c] at htri h2 h3 h4 ⊢
        rw [hzc_sq]
        linarith
      exact ⟨T_c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTc_l1_h, hTc_l1_f⟩
    obtain ⟨T_c, hcb, hcs, hce, hcr, hcΦ, hcRh, hcRf, hcl1_h, hcl1_f⟩ :=
      hstep_L hpow_succ.symm Tf.base (S.hNf_h j) (S.hNf_f j) hTf_tb.hElf_h_l1 hTf_tb.hElf_f_l1
        (S.hsmall_h_l1 j) (S.hsmall_f_l1 j) (S.hflf_h_l1 j) (S.hflf_f_l1 j)
    let T'_j : BanachPolymerExitTheory G d F B_Φ B_poly L :=
      { base := T_c
        W_poly_h := W'_p_h
        K_poly_h := K'_p_h
        W_poly_f := W'_p_f
        K_poly_f := K'_p_f
        R_true_h := S.R'_true_h j
        R_true_f := S.R'_true_f j
        hWp_h_cont := hW'p_h_cont
        hWp_f_cont := hW'p_f_cont
        hRt_h_cont := S.hRt'_h_cont j
        hRt_f_cont := S.hRt'_f_cont j
        hR_split_h := hcRh
        hR_split_f := hcRf }
    have htb' : InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect
        η'_w (η_l1 + δ_l1 + 2 * η_l1 * δ_l1) T'_j :=
      { hBΦ_nn := hBΦ_nn
        hBp_nn := hBp_nn
        hηw_nn := hη'w_nn
        hηl1_nn := by
          have h1 := hTf_tb.hηl1_nn
          nlinarith
        hβ_lo := by dsimp [T'_j]; rw [hce]; exact hβ'_lo
        hβ_hi := by dsimp [T'_j]; rw [hce]; exact hβ'_hi
        hrect_bd := by dsimp [T'_j]; rw [hcr]; exact hc'_bd
        hΦ_bd := fun p ↦ by dsimp [T'_j]; rw [hcΦ]; exact hΦ'_bd p
        hWK_h := hWK'_h
        hWK_f := hWK'_f
        hKp_h_norm := hK'p_h_norm
        hKp_f_norm := hK'p_f_norm
        hRt_h_bd := hwrap_h_j j
        hRt_f_bd := hwrap_f_j j
        hElf_h_l1 := by dsimp [T'_j]; rwa [hce, hcr, hcΦ, hcRh]
        hElf_f_l1 := by dsimp [T'_j]; rwa [hce, hcr, hcΦ, hcRf] }
    exact ⟨T'_j, hcb.trans (W.hbare_eq j.succ), by rw [hcs, W.hsharp_eq j.succ],
      hce, hcr, hcΦ, htb'⟩
  choose lev hlev_b hlev_sh hlev_eff hlev_rect hlev_Φ hlev_tb using hex_j
  exact ⟨{ β_bare := W.β_bare
           β_eff := S.β'_eff
           c_rect := S.c'_rect
           Φ_loc := Φ'_loc
           sharpnesses := W.sharpnesses ++ [S.a₀]
           level := lev
           hbare_eq := hlev_b
           hsharp_eq := hlev_sh
           heff_eq := hlev_eff
           hrect_eq := hlev_rect
           hΦ_eq := hlev_Φ
           htube := hlev_tb }, rfl, rfl, rfl, rfl, rfl⟩

private lemma inv_add_log2_sq_le_four_sub_inv_sqrt_csfp {x : ℝ} (hx : 2 ≤ x) :
    1 / (x + Real.log 2) ^ 2 ≤ 4 * (1 / Real.sqrt x - 1 / Real.sqrt (x + Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd_hi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hp2 := pow_le_pow_left₀ (by norm_num) ha 2
    have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hp2
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith)
  have hd_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hinv := Real.add_one_le_exp (-(1 / 2 : ℝ))
      have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.le_log_iff_exp_le zero_lt_two).mpr he1
  set y := x + Real.log 2
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by dsimp [y]; linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsy_le : Real.sqrt y ≤ y := by
    have hy1 : 1 ≤ y := by dsimp [y]; linarith
    have hsq : y ≤ y ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hy_pos.le)
  have hsum_le : Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt y := by
    have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt (by dsimp [y]; linarith)
    linarith
  have hmul_pos : 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) := by positivity
  have hdiff_id : 1 / Real.sqrt x - 1 / Real.sqrt y =
      Real.log 2 / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    have hsq_diff : Real.sqrt y ^ 2 - Real.sqrt x ^ 2 = Real.log 2 := by
      rw [Real.sq_sqrt hy_pos.le, Real.sq_sqrt hx_pos.le]; dsimp [y]; ring
    field_simp [hsx.ne', hsy.ne', (add_pos hsx hsy).ne']
    nlinarith [hsq_diff]
  have hden_le : Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) ≤ 2 * y ^ 2 := by
    have h1 : Real.sqrt x * Real.sqrt y ≤ y := by
      have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt (by dsimp [y]; linarith)
      calc Real.sqrt x * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
            mul_le_mul_of_nonneg_right hle hsy.le
        _ = y := Real.mul_self_sqrt hy_pos.le
    calc Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)
        ≤ y * (2 * Real.sqrt y) :=
          mul_le_mul h1 hsum_le (add_pos hsx hsy).le hy_pos.le
      _ ≤ y * (2 * y) := mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
      _ = 2 * y ^ 2 := by ring
  rw [hdiff_id]
  have h4log : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith
  have hfrac : (2 : ℝ) / (2 * y ^ 2) ≤ (4 * Real.log 2) /
      (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by
    calc (2 : ℝ) / (2 * y ^ 2)
        ≤ (4 * Real.log 2) / (2 * y ^ 2) :=
          div_le_div_of_nonneg_right h4log (by positivity)
      _ ≤ (4 * Real.log 2) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) :=
          div_le_div_of_nonneg_left (by positivity) hmul_pos hden_le
  have hsimp : (2 : ℝ) / (2 * y ^ 2) = 1 / y ^ 2 := by field_simp [hy_pos.ne']
  have hsimp2 : 4 * (Real.log 2 / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y))) =
      (4 * Real.log 2) / (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) := by ring
  linarith

private lemma twoLoop_oneStep_advance_core_csfp
    {c₁ c₂ C_pos β_k β'_eff : ℝ} {u B : ℕ → ℝ} (j m : ℕ)
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2)
    (hC_nn : 0 ≤ C_pos)
    (hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2)
    (hu_ge2 : ∀ n : ℕ, 2 ≤ u n)
    (hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n)
    (hBj_le_Bm : B j ≤ B m)
    (href_j :
      |B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)| ≤
        4 * c₁ * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))))
    (hcap : (8 * c₁ + 16 * C_pos / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁)
    (hprev :
      |β_k - B (j + 1)| ≤
        (8 * c₁ + 16 * C_pos / c₁ ^ 2) *
          (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)))
    (hstep :
      |β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)| ≤ C_pos / β_k ^ 2) :
    let M_err : ℝ := 8 * c₁ + 16 * C_pos / c₁ ^ 2
    |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) ∧
    0 ≤ β'_eff ∧
    β'_eff ≤ B m + c₁ := by
  intro M_err
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  have hu0_le : ∀ n : ℕ, u 0 ≤ u n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hu_step n]; linarith
  have hinv_le : ∀ n : ℕ,
      1 / Real.sqrt (u n) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := fun n ↦ by
    have h1 : 1 / Real.sqrt (u n) ≤ 1 / Real.sqrt (u 0) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
        (Real.sqrt_le_sqrt (hu0_le n))
    have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
    linarith
  have herr_qtr : |β_k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β_k - B (j + 1)|
        ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le (j + 1)) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
    have h1 : c₁ * 2 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
    linarith [hB_ge (j + 1)]
  have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ β_k := by
    linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
  have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
  have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) (hB_ge (j + 1))
  have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ β_k :=
    (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
  have hβ_pos : 0 < β_k := lt_of_lt_of_le (by positivity) hβ_cu
  have hr3_raw := inv_add_log2_sq_le_four_sub_inv_sqrt_csfp (hu_ge2 j)
  rw [← hu_step j] at hr3_raw
  let Δs : ℝ := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hr3 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := hr3_raw
  have hlip : |c₂ * (1 / B (j + 1) - 1 / β_k)| ≤ 4 * c₁ * Δs := by
    have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / β_k) =
        c₂ * (β_k - B (j + 1)) / (B (j + 1) * β_k) := by
      field_simp [hBj1_pos.ne', hβ_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hc₂_pos,
      abs_of_pos (mul_pos hBj1_pos hβ_pos)]
    have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * β_k := by
      have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
      linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
        (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hnum : c₂ * |β_k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
      have herr_c1 : |β_k - B (j + 1)| ≤ c₁ := by linarith
      calc c₂ * |β_k - B (j + 1)| ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
            mul_le_mul hc₂_le herr_c1 (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
    have hs1 : c₂ * |β_k - B (j + 1)| / (B (j + 1) * β_k) ≤
        ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        c₁ * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
  have hrem_bd : C_pos / β_k ^ 2 ≤ (16 * C_pos / c₁ ^ 2) * Δs := by
    have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ β_k ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
      linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
        (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hs1 : C_pos / β_k ^ 2 ≤ C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      div_le_div_of_nonneg_left hC_nn (by positivity) hsq
    have hsimp : C_pos / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        (4 * C_pos / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring))
  let r_step := β'_eff - (β_k - c₁ * Real.log 2 - c₂ / β_k)
  let δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
  have hdecomp : β'_eff - B j =
      (β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step + δ_ref := by
    dsimp [r_step, δ_ref]; ring
  have htri : |β'_eff - B j| ≤
      |β_k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / β_k)| + |r_step| + |δ_ref| := by
    rw [hdecomp]
    linarith [abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step) δ_ref,
      abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k)) r_step,
      abs_add_le (β_k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / β_k))]
  have hmain : |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
    calc |β'_eff - B j|
        ≤ |β_k - B (j + 1)| + M_err * Δs := by
          dsimp [M_err]; linarith [htri, hlip, hstep, hrem_bd, href_j]
      _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
          linarith [hprev]
      _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
          dsimp [Δs]; ring
  have herr'_qtr : |β'_eff - B j| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β'_eff - B j|
        ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := hmain
      _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (hinv_le j) hM_nn
      _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj_ge2c : 2 * c₁ ≤ B j := by
    have h1 : c₁ * 2 ≤ c₁ * u j := mul_le_mul_of_nonneg_left (hu_ge2 j) hc₁.le
    linarith [hB_ge j]
  exact ⟨hmain, by linarith [(abs_le.mp herr'_qtr).1, hBj_ge2c],
    by linarith [(abs_le.mp herr'_qtr).2, hBj_le_Bm]⟩

set_option maxHeartbeats 1600000 in
-- one long weld: the default budget of heartbeats ends inside its proof
/-- **`CSFP4d` (`iterated_smallFieldDomain_twoLoop_from_bareWilson`):**
    Iterates `finiteBanachTower_smallFieldDomain_step` (`CSFP4c`) from finite height `m` down to
    height `0` (`M₀`), starting from bare `wilsonBoltzmann4D` at
    `faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m` and never touching any torus larger than
    `2 ^ m * M₀`, discharging coarse-rough mismatch and `Λ ≠ ∅` Fubini reduction unconditionally
    at every step via `CSFP3`. -/
theorem iterated_smallFieldDomain_twoLoop_from_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    {B_Φ C_rect κ B_banach β_sc₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀)
    (hcap : (8 * faithfulOneLoopSlope F +
        16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
        Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤ (1 / 4 : ℝ) * faithfulOneLoopSlope F)
    (hrect_cap : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ)
    (hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 12000)
    (hstep_rg : ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
      (W : FiniteBanachPolymerTower G d F B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
      β_uv_min < W.β_eff →
      Nonempty (SmallFieldDomainSingleStepWitness G F M₀ K B_Φ B_poly 0 β_top C_rect η_w η_l1
        κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)) :
    let c₁ := faithfulOneLoopSlope F
    let β_center := faithfulTwoLoopTargetCenter F β_sc₀
    let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
    ∃ (T_exit : ℕ → BanachPolymerExitTheory G d F B_Φ B_poly M₀)
      (η_w η_l1 : ℕ → ℝ),
      (∀ m : ℕ, (T_exit m).base.β_bare = faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m) ∧
      (∀ m : ℕ, (T_exit m).base.sharpnesses.length = m) ∧
      (∀ m : ℕ, η_w m ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))) ∧
      (∀ m : ℕ, η_l1 m ≤ 1 / 5120) ∧
      (∀ m : ℕ,
        InBanachPolymerGradedTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect (η_w m) (η_l1 m) (T_exit m)) := by
  intro c₁ β_center B_poly
  have hc₁ : 0 < c₁ := by dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift_pos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hβ0_pos : 0 < β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  have hBp_nn : 0 ≤ B_poly := by dsimp [B_poly]; positivity
  let c₂ : ℝ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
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
  let u : ℕ → ℝ := fun n ↦ β_sc₀ / c₁ + (n : ℝ) * Real.log 2
  let B : ℕ → ℝ := fun n ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
  let M_err : ℝ := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  let η_w_ceil : ℝ := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
  have hηw_ceil_nn : 0 ≤ η_w_ceil := by dsimp [η_w_ceil]; positivity
  obtain ⟨href, _, _⟩ := faithfulTwoLoop_step_drift_telescope F hβ0 0
  have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
  have hu_step : ∀ n : ℕ, u (n + 1) = u n + Real.log 2 := fun n ↦ by
    dsimp [u]; push_cast; ring
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have h0 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hB_ge_cu : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    dsimp [B, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hln : 0 < Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h1 : c₁ * (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) =
        β_sc₀ + (n : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_left_comm]
    linarith
  have hB_ge : ∀ n : ℕ, β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F ≤ B n := fun n ↦ by
    have h1 := hB_ge_cu n
    have h2 : c₁ * u n = β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F := by
      dsimp [u]; unfold faithfulOneLoopShift2
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne']; ring
    linarith
  have hB_mono : ∀ {j m : ℕ}, j ≤ m → B j ≤ B m := fun {j m} hjm ↦ by
    dsimp [B]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    have h1 : (j : ℝ) * (c₁ * Real.log 2) ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_le_mul_of_nonneg_right hj_le_m (by positivity)
    have huj_pos : 0 < β_sc₀ / c₁ + (j : ℝ) * Real.log 2 := lt_of_lt_of_le zero_lt_two (hu_ge2 j)
    have hln_le : Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_le_log huj_pos (by
        have := mul_le_mul_of_nonneg_right hj_le_m hlog2.le; linarith)
    have h2 : c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hln_le (by positivity)
    linarith
  have hcap_u0 : (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) / Real.sqrt (u 0) ≤ (1 / 4 : ℝ) * c₁ := by
    rwa [hu0_eq]
  have hex_m : ∀ m : ℕ,
      ∃ (T_m : BanachPolymerExitTheory G d F B_Φ B_poly M₀) (ηw_m ηl1_m : ℝ),
        T_m.base.β_bare = B m ∧
        T_m.base.sharpnesses.length = m ∧
        ηw_m ≤ η_w_ceil ∧
        ηl1_m ≤ 1 / 5120 ∧
        InBanachPolymerGradedTube G F B_Φ B_poly (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect ηw_m ηl1_m T_m := fun m ↦ by
    let β_bare := B m
    let B_top := β_bare + c₁
    have hβ_bare_ge : β_sc₀ ≤ β_bare := by
      have h := hB_ge m
      have hn : 0 ≤ (m : ℝ) * faithfulOneLoopShift2 F :=
        mul_nonneg (Nat.cast_nonneg m) hshift_pos.le
      dsimp [β_bare]; linarith
    have hβ_bare_nn : 0 ≤ β_bare := by linarith
    have hbare_le_top : β_bare ≤ B_top := by dsimp [B_top]; linarith
    obtain ⟨W₀_inf, hW₀b, hW₀sh, hW₀eff, _, _⟩ :=
      banachPolymerTower_bareWilson_base G F M₀ hBΦ_pos.le hBp_nn hCr_pos.le
        hβ_bare_nn hβ_bare_nn hbare_le_top
    let W₀ : FiniteBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect 0 0 M₀ m :=
      { β_bare := W₀_inf.β_bare
        β_eff := W₀_inf.β_eff
        c_rect := W₀_inf.c_rect
        Φ_loc := W₀_inf.Φ_loc
        sharpnesses := W₀_inf.sharpnesses
        level := fun j ↦ W₀_inf.level j.val
        hbare_eq := fun j ↦ W₀_inf.hbare_eq j.val
        hsharp_eq := fun j ↦ W₀_inf.hsharp_eq j.val
        heff_eq := fun j ↦ W₀_inf.heff_eq j.val
        hrect_eq := fun j ↦ W₀_inf.hrect_eq j.val
        hΦ_eq := fun j ↦ W₀_inf.hΦ_eq j.val
        htube := fun j ↦ W₀_inf.htube j.val }
    have hind : ∀ k ≤ m,
        ∃ (βseq : ℕ → ℝ) (ηseq : ℕ → ℝ) (η_w η_l : ℝ)
          (W : FiniteBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w η_l M₀ (m - k)),
          η_l = ηseq k ∧
          ηseq 0 = 0 ∧
          (∀ s ≤ k, 0 ≤ ηseq s) ∧
          (∀ s < k,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq s ∧
            ηseq (s + 1) ≤ ηseq s +
              (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
              2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) ∧
          W.β_bare = β_bare ∧
          W.sharpnesses.length = k ∧
          W.β_eff = βseq k ∧
          η_w ≤ η_w_ceil ∧
          |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ β_bare, fun _ ↦ 0, 0, 0, W₀, rfl, rfl, fun _ _ ↦ le_rfl,
          fun _ hs ↦ absurd hs (Nat.not_lt_zero _), hW₀b,
          by change W₀_inf.sharpnesses.length = 0; rw [hW₀sh]; rfl, hW₀eff,
          hηw_ceil_nn, by dsimp [β_bare]; simp⟩
      | succ k ih =>
        intro hk1
        have hkm : k < m := Nat.lt_of_succ_le hk1
        obtain ⟨βseq, ηseq, η_w, η_l, W_raw, hηl, hη0, hη_nn, hhist, hWb, hWlen, hWeff, _, hprev⟩ :=
          ih hkm.le
        subst hηl
        set j := m - (k + 1)
        have hjm : j < m := by dsimp [j]; omega
        have hmk : m - k = j + 1 := by dsimp [j]; omega
        rw [hmk] at hprev
        -- Cast `W_raw` from height `m - k` to height `j + 1` via `hmk`.
        have hcast_in : ∀ {K₁ K₂ : ℕ} (hK : K₁ = K₂)
            (T : FiniteBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ K₁),
            T.β_bare = β_bare → T.sharpnesses.length = k → T.β_eff = βseq k →
            ∃ T' : FiniteBanachPolymerTower G d F B_Φ B_poly 0 B_top C_rect η_w (ηseq k) M₀ K₂,
              T'.β_bare = β_bare ∧ T'.sharpnesses.length = k ∧ T'.β_eff = βseq k := by
          intro K₁ K₂ hK T hb hl he; subst hK; exact ⟨T, hb, hl, he⟩
        obtain ⟨W, hWb', hWlen', hWeff'⟩ := hcast_in hmk W_raw hWb hWlen hWeff
        have hu0_le : u 0 ≤ u (j + 1) := by
          dsimp [u]
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
          linarith
        have hinv_j1 : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
            1 / Real.sqrt (u 0) := by
          have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_two (hu_ge2 0)))
              (Real.sqrt_le_sqrt hu0_le)
          have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
          linarith
        have herr_qtr : |βseq k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
          calc |βseq k - B (j + 1)|
              ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
            _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left hinv_j1 hM_nn
            _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
            _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
        have hBj1_gt : β_sc₀ + faithfulOneLoopShift2 F ≤ B (j + 1) := by
          have h := hB_ge (j + 1)
          have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          have hm1 := mul_le_mul_of_nonneg_right hj_ge1 hshift_pos.le
          linarith
        have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by linarith
        have hβk_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
          linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
        have hhot_half : (1 / 2 : ℝ) * β_sc₀ < W.β_eff := by
          rw [hWeff']; linarith [hBj1_gt, hβk_half, hshift_pos]
        have hhot_uv : β_uv_min < W.β_eff := lt_of_le_of_lt huv hhot_half
        obtain ⟨S⟩ := hstep_rg W hhot_uv
        have hdrift_max : |S.β'_eff - (βseq k - c₁ * Real.log 2 - c₂ / βseq k)| ≤
            max C_rem 0 / (βseq k) ^ 2 := by
          rw [← hWeff']
          exact S.hβ_drift.trans
            (div_le_div_of_nonneg_right (le_max_left C_rem 0) (sq_nonneg W.β_eff))
        obtain ⟨hnext_drift, hβ'_nn, hβ'_top⟩ :=
          twoLoop_oneStep_advance_core_csfp j m hc₁ hc₂_pos hc₂_le (le_max_right C_rem 0)
            hu_step hu_ge2 hB_ge_cu (hB_mono hjm.le) (href j) hcap_u0 hprev hdrift_max
        let δ_k : ℝ := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
        have hkp_le : C_kp * Real.exp (-c_lf * W.β_eff) ≤ B_poly := by
          dsimp [B_poly]
          have hexp_le : Real.exp (-c_lf * W.β_eff) ≤ Real.exp (-(c_lf / 2) * β_sc₀) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h1 := mul_le_mul_of_nonneg_left hexp_le hC_kp
          have hnn : 0 ≤ C_kp * Real.exp (-(c_lf / 2) * β_sc₀) := by positivity
          linarith
        obtain ⟨W', hW'b, hW'sh, hW'eff, _, _⟩ :=
          finiteBanachTower_smallFieldDomain_step G F M₀ j
            hκ hB_ban h4_le hhalf_pos hCr_pos.le hBΦ_pos.le hBp_nn
            hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn hA2 hA0
            W hhot_half S hkp_le hβ'_nn hβ'_top hrect_cap hpatch_cap
        let βseq' : ℕ → ℝ := fun n ↦ if n ≤ k then βseq n else S.β'_eff
        let η_next : ℝ := ηseq k + δ_k + 2 * ηseq k * δ_k
        let ηseq' : ℕ → ℝ := fun n ↦ if n ≤ k then ηseq n else η_next
        have hη'0 : ηseq' 0 = 0 := by simp [ηseq', hη0]
        have hη'_k1 : ηseq' (k + 1) = η_next := by
          dsimp [ηseq']; rw [ite_eq_right (by omega)]
        have hβ'_k1 : βseq' (k + 1) = S.β'_eff := by
          dsimp [βseq']; rw [ite_eq_right (by omega)]
        have hδ_nn : 0 ≤ δ_k := by dsimp [δ_k]; positivity
        have hη_next_nn : 0 ≤ η_next := by
          dsimp [η_next]; have := hη_nn k le_rfl; positivity
        have hη'_nn : ∀ s ≤ k + 1, 0 ≤ ηseq' s := fun s hs ↦ by
          dsimp [ηseq']; split_ifs with hle
          · exact hη_nn s hle
          · exact hη_next_nn
        have hhist' : ∀ s < k + 1,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq' s ∧
            ηseq' (s + 1) ≤ ηseq' s +
              (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) +
              2 * ηseq' s * (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
          · have h1 : s ≤ k := hlt.le
            have h2 : s + 1 ≤ k := hlt
            have hs_old := hhist s hlt
            simp only [βseq', ηseq', ite_eq_left h1, ite_eq_left h2]
            exact hs_old
          · rw [hsk]
            have hk_le : k ≤ k := le_rfl
            have hβk : βseq' k = βseq k := by dsimp [βseq']; rw [ite_eq_left hk_le]
            have hηk : ηseq' k = ηseq k := by dsimp [ηseq']; rw [ite_eq_left hk_le]
            have hδ_eq : δ_k = A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) := by
              dsimp [δ_k]; rw [hWeff']
            rw [hη'_k1, hβk, hηk]
            refine ⟨by rw [hmk]; exact hβk_half, le_of_eq ?_⟩
            dsimp only [η_next]
            rw [hδ_eq]
        have hW'len : W'.sharpnesses.length = k + 1 := by
          rw [hW'sh, List.length_append, hWlen']; rfl
        have hη_cast : ηseq k + δ_k + 2 * ηseq k * δ_k = ηseq' (k + 1) := hη'_k1.symm
        refine ⟨βseq', ηseq', η_w_ceil, _, W', hη_cast, hη'0, hη'_nn, hhist', hW'b.trans hWb',
          hW'len, ?_, le_rfl, ?_⟩
        · rw [hβ'_k1]; exact hW'eff
        · rw [hβ'_k1]; exact hnext_drift
    obtain ⟨βseq, ηseq, η_w, η_l, W_m, hηl, hη0, _, hhist, hWmb, hWmlen, hWmeff, hηw_bd,
      hm_drift⟩ := hind m le_rfl
    subst hηl
    simp only [Nat.sub_self] at hm_drift
    have hcenter_eq : B 0 = β_center := rfl
    rw [hcenter_eq] at hm_drift
    have hm_qtr : |βseq m - β_center| ≤ (1 / 4 : ℝ) * c₁ := by
      have hum_nn : 0 ≤ 1 / Real.sqrt (u m) := by positivity
      calc |βseq m - β_center|
          ≤ M_err * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm_drift
        _ ≤ M_err * (1 / Real.sqrt (u 0)) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
        _ = M_err / Real.sqrt (u 0) := mul_one_div _ _
        _ ≤ (1 / 4 : ℝ) * c₁ := hcap_u0
    have hlo_m : β_center - (1 / 2 : ℝ) * c₁ ≤ W_m.β_eff := by
      linarith [(abs_le.mp hm_qtr).1, hc₁]
    have hhi_m : W_m.β_eff ≤ β_center + (1 / 2 : ℝ) * c₁ := by
      linarith [(abs_le.mp hm_qtr).2, hc₁]
    let δseq : ℕ → ℝ := fun s ↦ A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)
    have hδ_nn_all : ∀ s < m, 0 ≤ δseq s := fun s _ ↦ by dsimp [δseq]; positivity
    have hsum_δ_le : (∑ s ∈ Finset.range m, δseq s) ≤ 1 / 12000 :=
      (twoLoop_schedule_tube_sum_invSq_and_exp_le F hβ0 hα hA2 hA0 m βseq
        (fun s hs ↦ (hhist s hs).1)).trans hl1_cap
    have hηm_le : ηseq m ≤ 1 / 5120 :=
      (nonlinear_l1_step_gronwall_le ηseq δseq m hη0 hδ_nn_all
        (fun s hs ↦ (hhist s hs).2)).2.2 hsum_δ_le
    let j0 : Fin (m - m + 1) := ⟨0, Nat.zero_lt_succ _⟩
    let T₀ : BanachPolymerExitTheory G d F B_Φ B_poly (2 ^ 0 * M₀) := W_m.level j0
    have hT₀_tb : InBanachPolymerGradedTube G F B_Φ B_poly
        (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
        C_rect η_w (ηseq m) T₀ :=
      { hBΦ_nn := (W_m.htube j0).hBΦ_nn
        hBp_nn := (W_m.htube j0).hBp_nn
        hηw_nn := (W_m.htube j0).hηw_nn
        hηl1_nn := (W_m.htube j0).hηl1_nn
        hβ_lo := (W_m.heff_eq j0).symm ▸ hlo_m
        hβ_hi := (W_m.heff_eq j0).symm ▸ hhi_m
        hrect_bd := (W_m.htube j0).hrect_bd
        hΦ_bd := (W_m.htube j0).hΦ_bd
        hWK_h := (W_m.htube j0).hWK_h
        hWK_f := (W_m.htube j0).hWK_f
        hKp_h_norm := (W_m.htube j0).hKp_h_norm
        hKp_f_norm := (W_m.htube j0).hKp_f_norm
        hRt_h_bd := (W_m.htube j0).hRt_h_bd
        hRt_f_bd := (W_m.htube j0).hRt_f_bd
        hElf_h_l1 := (W_m.htube j0).hElf_h_l1
        hElf_f_l1 := (W_m.htube j0).hElf_f_l1 }
    have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
    have hcast_bp : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
        (T : BanachPolymerExitTheory G d F B_Φ B_poly L),
        T.base.β_bare = B m →
        T.base.sharpnesses.length = m →
        InBanachPolymerGradedTube G F B_Φ B_poly
          (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
          C_rect η_w (ηseq m) T →
        ∃ T_m : BanachPolymerExitTheory G d F B_Φ B_poly M₀,
          T_m.base.β_bare = B m ∧
          T_m.base.sharpnesses.length = m ∧
          InBanachPolymerGradedTube G F B_Φ B_poly
            (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
            C_rect η_w (ηseq m) T_m := by
      intro L _ hL T hb hlen htb; subst hL; exact ⟨T, hb, hlen, htb⟩
    obtain ⟨T_m, hTmb, hTmlen, hTm_tb⟩ := hcast_bp hpow0 T₀
      ((W_m.hbare_eq j0).trans hWmb)
      (by rw [W_m.hsharp_eq j0, hWmlen])
      hT₀_tb
    exact ⟨T_m, η_w, ηseq m, hTmb, hTmlen, hηw_bd, hηm_le, hTm_tb⟩
  exact ⟨fun m ↦ (hex_m m).choose,
    fun m ↦ (hex_m m).choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.2⟩

private lemma explicit_exitSide_heatBath_bound_csfp
    (d M₀ : ℕ) {B_Φ β_max C_rect γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect) (hγ₀ : 0 < γ₀)
    (hM_ge_K1 : Real.exp 1 + (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ) ≤
      (M₀ : ℝ))
    (hM_ge_sq :
      (8 * max (500 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8))
        (1000 * (6 : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) / γ₀)) ^ 2 ≤ (M₀ : ℝ))
    {β_eff c_rect : ℝ} (hβ : |β_eff| ≤ β_max) (hcr : |c_rect| ≤ C_rect) :
    500 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
    1000 * ((6 : ℕ) : ℝ) * (4 * ((6 + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  have hΔ_pos : 0 < Δ_6 := by dsimp [Δ_6]; positivity
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  have hCc_pos : 0 < C_coeff := lt_max_of_lt_left (by positivity)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ)
  have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
  have hM_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  set s := Real.sqrt (M₀ : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM_pos.le
  have h8C_le_s : 8 * C_coeff ≤ s := by
    have h1 := Real.sqrt_le_sqrt hM_ge_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C_coeff)] at h1
  have hK_cur_le : (6 : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤ K_amp := by
    dsimp [K_amp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ)),
      mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))]
  let Λ : ℝ := Real.exp 1 +
    ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]
    have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
        (M₀ : ℝ) ^ 3 := by positivity
    linarith [Real.exp_pos 1]
  have hΛ_le_s8 : Λ ≤ s ^ 8 := by
    have hM3_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM_ge1
    have h1 : Λ ≤ (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 := by
      dsimp only [Λ]
      have hK' : ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤
          K_amp := by simpa using hK_cur_le
      have hm := mul_le_mul_of_nonneg_right hK' (by positivity : (0 : ℝ) ≤ (M₀ : ℝ) ^ 3)
      have he_le : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hM3_ge1
      linarith
    have h2 : (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 ≤ (M₀ : ℝ) ^ 4 := by
      calc (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3
          ≤ (M₀ : ℝ) * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_ge_K1 (by positivity)
        _ = (M₀ : ℝ) ^ 4 := by ring
    have hs8 : (M₀ : ℝ) ^ 4 = s ^ 8 := by
      calc (M₀ : ℝ) ^ 4 = (s ^ 2) ^ 4 := by rw [hs_sq]
        _ = s ^ 8 := by ring
    linarith
  have hlogΛ_le : Real.log Λ ≤ 8 * s := by
    have hl1 : Real.log Λ ≤ Real.log (s ^ 8) := Real.log_le_log hΛ_pos hΛ_le_s8
    rw [Real.log_pow] at hl1
    have hl2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    push_cast at hl1; linarith
  have hlog_nn : 0 ≤ Real.log Λ := by
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp only [Λ]
      have hnn : 0 ≤ ((6 : ℕ) : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by positivity
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg hΛ_ge1
  have hmain_Cc : C_coeff * Real.log Λ ≤ (M₀ : ℝ) := by
    calc C_coeff * Real.log Λ
        ≤ C_coeff * (8 * s) := mul_le_mul_of_nonneg_left hlogΛ_le hCc_pos.le
      _ = (8 * C_coeff) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right h8C_le_s hs_pos.le
      _ = (M₀ : ℝ) := by rw [← sq, hs_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : 500 * ((6 : ℕ) : ℝ) * Δ_6 ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 hlog_nn).trans hmain_Cc
  · rw [div_le_iff₀ hM_pos]
    have hc2 : 1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ ≤ C_coeff := by
      rw [Nat.cast_ofNat]; exact le_max_right _ _
    have hm := (mul_le_mul_of_nonneg_right hc2 hlog_nn).trans hmain_Cc
    have hm' := mul_le_mul_of_nonneg_right hm hγ₀.le
    have hlhs : (1000 * ((6 : ℕ) : ℝ) * Δ_6 / γ₀ * Real.log Λ) * γ₀ =
        1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ := by field_simp [hγ₀.ne']
    have hgoal : 1000 * ((6 : ℕ) : ℝ) * Δ_6 * Real.log Λ ≤ γ₀ * (M₀ : ℝ) :=
      hlhs.symm.le.trans (hm'.trans_eq (mul_comm _ _))
    exact hgoal

/-- **`CSFP4e` (`faithful_smallFieldDomain_formB_and_momentumCold_weld`):**
    Top-level Layer-1A synthesis on `[SimplyConnectedSpace G_sc]` and
    `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` reducible Dirac included, contrasted with
    `¬ SimplyConnectedSpace (SONGroup 3)`):
    replaces global pointwise rough-field matching with `SmallFieldDomainSingleStepWitness`
    (small-field matching ONLY on `{∀ p, < 2 * δ_c}` + coarse/fine Peierls bounds, with `CSFP3`
    unconditionally discharging coarse-rough mismatch and `Λ ≠ ∅` Fubini reduction), welding
    directly into `IOBS4a`, `IOBS1d`, `Layer1UnbContract.formB_faithful`, `10 ≤ M₀ * m_gap`,
    `∀ K, 6 * boxMomentumRenyi2Cube (M₀ * m_gap) K < 1 / 80`, and `UnboundedCold`! -/
theorem faithful_smallFieldDomain_formB_and_momentumCold_weld
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {B_Φ C_rect κ B_banach m_gap γ₀ : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ}
    (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hm_gap : 0 < m_gap) (hγ₀ : 0 < γ₀)
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hc_lf : 0 < c_lf) (hC_kp : 0 ≤ C_kp)
    (hstep_rg : ∀ (M₀ : ℕ) [NeZero M₀],
      48 ≤ M₀ →
      4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
        (W : FiniteBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect η_w η_l1 M₀ (K + 1)),
        β_uv_min < W.β_eff →
        Nonempty (SmallFieldDomainSingleStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top C_rect
          η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W))
    (hexit_poinc : ∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
      ∃ β_sc₀ : ℝ,
        β_min ≤ β_sc₀ ∧
        ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {β_eff c_rect : ℝ},
            faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤
              β_eff →
            β_eff ≤
              faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
            |c_rect| ≤ C_rect →
            ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
              Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f) ∧
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ∃ (ℓ_conf : ℝ) (_ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
      (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      10 ≤ (M₀ : ℝ) * m_gap ∧
      (∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80) ∧
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  obtain ⟨β_min₀, hβmin₀_ge, hcaps₀⟩ :=
    exists_twoLoop_exitCoupling_for_drift_and_caps F_sc
      (C_r1 := C_r1) (C_p1 := C_p1) (C_rem := C_rem) (β_uv_min := β_uv_min)
      hBΦ_pos hCr_pos hρr_lt1 hρp_lt1 hCp2_nn hα hA2 hA0
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 5120)
  let M_corr : ℕ := max 1 (Nat.ceil (10 / m_gap))
  have hMc_pos : 0 < M_corr := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let Δ_6 : ℝ := 4 * ((6 + 1 : ℕ) : ℝ) ^ 8
  let C_coeff : ℝ := max (500 * (6 : ℝ) * Δ_6) (1000 * (6 : ℝ) * Δ_6 / γ₀)
  let C_const : ℝ := (M_corr : ℝ) + (M_wrap : ℝ) + 50 + Real.exp 1 + (8 * C_coeff) ^ 2 +
    72 * (d_sc : ℝ) * C_rect + 6 * B_Φ
  let C_lin : ℝ := C_const + 108 * (d_sc : ℝ)
  have hClin_pos : 0 < C_lin := by dsimp [C_lin, C_const, C_coeff, Δ_6]; positivity
  let α_lf : ℝ := c_lf / 2
  have hα_lf : 0 < α_lf := half_pos hc_lf
  let β_abs_req : ℝ := 5120 * (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) + 1
  let β_min : ℝ := max β_min₀ (max 1 β_abs_req)
  have hβmin_ge : 2 * faithfulOneLoopSlope F_sc ≤ β_min := hβmin₀_ge.trans (le_max_left _ _)
  obtain ⟨β_sc₀, hβ_ge, hwin_poinc⟩ := hexit_poinc β_min hβmin_ge
  have hβ_ge0 : β_min₀ ≤ β_sc₀ := (le_max_left _ _).trans hβ_ge
  have hβ_ge1 : (1 : ℝ) ≤ β_sc₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_ge_abs : β_abs_req ≤ β_sc₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_ge)
  have hβ_pos : 0 < β_sc₀ := by linarith
  obtain ⟨hβ0, huv, hcap, hrect_cap, hpatch_cap, hl1_cap⟩ := hcaps₀ hβ_ge0
  set β_floor := faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  set β_target := faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  have hβ_max_le : max (|β_floor|) (|β_target|) ≤ 3 * β_sc₀ := by
    have hlog_le : Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
        β_sc₀ / faithfulOneLoopSlope F_sc :=
      (Real.log_le_sub_one_of_pos (div_pos hβ_pos hc₁)).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) :=
      Real.log_nonneg (by
        have h2 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F_sc := (le_div_iff₀ hc₁).mpr hβ0
        linarith)
    have hctr_hi : faithfulTwoLoopTargetCenter F_sc β_sc₀ ≤ 2 * β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hm1 : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) ≤
          faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) * (β_sc₀ / faithfulOneLoopSlope F_sc) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hsimp : faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
            (β_sc₀ / faithfulOneLoopSlope F_sc) = (51 / 121 : ℝ) * β_sc₀ := by
        field_simp [hc₁.ne']
      linarith
    have hctr_lo : β_sc₀ ≤ faithfulTwoLoopTargetCenter F_sc β_sc₀ := by
      unfold faithfulTwoLoopTargetCenter faithfulTwoLoopBetaSchedule; dsimp only
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hnn : 0 ≤ faithfulOneLoopSlope F_sc * (51 / 121 : ℝ) *
          Real.log (β_sc₀ / faithfulOneLoopSlope F_sc) := by positivity
      linarith
    have hfl_nn : 0 ≤ β_floor := by dsimp [β_floor]; linarith
    have htg_nn : 0 ≤ β_target := by dsimp [β_target]; linarith
    rw [max_le_iff, abs_of_nonneg hfl_nn, abs_of_nonneg htg_nn]
    exact ⟨by dsimp [β_floor]; linarith, by dsimp [β_target]; linarith⟩
  let β_max : ℝ := max (|β_floor|) (|β_target|)
  have hβ_max_nn : 0 ≤ β_max := le_trans (abs_nonneg _) (le_max_left _ _)
  let K_amp : ℝ := (6 : ℝ) * (6 * (d_sc : ℝ) * β_max + 12 * (d_sc : ℝ) * C_rect + B_Φ)
  let X_thresh : ℝ := max (Real.exp 1 + K_amp) ((8 * C_coeff) ^ 2)
  let M_hb : ℕ := max 48 (Nat.ceil X_thresh + 1)
  let M₀ : ℕ := max M_corr (max M_wrap M_hb)
  have hM₀_ge_corr : M_corr ≤ M₀ := le_max_left _ _
  have hM₀_ge_wrap : M_wrap ≤ M₀ := le_trans (le_max_left M_wrap M_hb) (le_max_right _ _)
  have hM₀_ge_hb : M_hb ≤ M₀ := le_trans (le_max_right M_wrap M_hb) (le_max_right _ _)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMc_pos hM₀_ge_corr
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h48_M₀ : 48 ≤ M₀ := (le_max_left 48 _).trans hM₀_ge_hb
  have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
    have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
    exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
  have hM_ge_X : X_thresh ≤ (M₀ : ℝ) := by
    have hceil : Nat.ceil X_thresh + 1 ≤ M₀ := (le_max_right 48 _).trans hM₀_ge_hb
    exact (Nat.le_ceil X_thresh).trans (by exact_mod_cast (by omega : Nat.ceil X_thresh ≤ M₀))
  have hM_ge_K1 : Real.exp 1 + K_amp ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM_ge_X
  have hM_ge_sq : (8 * C_coeff) ^ 2 ≤ (M₀ : ℝ) := (le_max_right _ _).trans hM_ge_X
  have hM₀_le_lin : (M₀ : ℝ) ≤ C_lin * β_sc₀ := by
    have hX_nn : 0 ≤ X_thresh := le_trans (sq_nonneg (8 * C_coeff)) (le_max_right _ _)
    have hK_le : K_amp ≤ 108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [K_amp]
      have hm := mul_le_mul_of_nonneg_left hβ_max_le (by positivity : (0 : ℝ) ≤ 6 * (d_sc : ℝ))
      linarith
    have hX_le : X_thresh ≤ Real.exp 1 + (8 * C_coeff) ^ 2 +
        108 * (d_sc : ℝ) * β_sc₀ + 72 * (d_sc : ℝ) * C_rect + 6 * B_Φ := by
      dsimp [X_thresh]
      have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
      exact max_le (by linarith [sq_nonneg (8 * C_coeff)])
        (by linarith [Real.exp_pos 1, hK_nn, hK_le])
    have hceil_lt : (Nat.ceil X_thresh : ℝ) < X_thresh + 1 := Nat.ceil_lt_add_one hX_nn
    have hMhb_le : (M_hb : ℝ) ≤ max 48 (X_thresh + 2) := by
      dsimp [M_hb]; push_cast; exact max_le_max_left 48 (by linarith)
    have hM₀_le_sum : (M₀ : ℝ) ≤ (M_corr : ℝ) + (M_wrap : ℝ) + 50 + X_thresh := by
      have hm1 : (M₀ : ℝ) = max (M_corr : ℝ) (max (M_wrap : ℝ) (M_hb : ℝ)) := by
        dsimp [M₀]; push_cast; rfl
      rw [hm1]
      refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) M_wrap]) (max_le ?_ ?_)
      · linarith [Nat.cast_nonneg (α := ℝ) M_corr]
      · have hc_nn : (0 : ℝ) ≤ (M_corr : ℝ) := Nat.cast_nonneg M_corr
        have hw_nn : (0 : ℝ) ≤ (M_wrap : ℝ) := Nat.cast_nonneg M_wrap
        exact hMhb_le.trans (max_le (by linarith) (by linarith))
    have h1 : (M₀ : ℝ) ≤ C_const + 108 * (d_sc : ℝ) * β_sc₀ := by dsimp [C_const]; linarith
    have hCc_nn : 0 ≤ C_const := by dsimp [C_const]; positivity
    have hCc_mul : C_const ≤ C_const * β_sc₀ := le_mul_of_one_le_right hCc_nn hβ_ge1
    dsimp [C_lin]; linarith
  let B_poly : ℝ := 2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)
  have hpoly_abs_le : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤ 1 / 5120 := by
    have hM4 : (M₀ : ℝ) ^ 4 ≤ (C_lin * β_sc₀) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le_lin 4
    have hq := quartic_mul_exp_neg_le_inv_side hα_lf hβ_pos
    have hstep1 : 8 * (M₀ : ℝ) ^ 4 * B_poly ≤
        16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) := by
      dsimp [B_poly, α_lf]
      have hexp_nn : 0 ≤ Real.exp (-(c_lf / 2) * β_sc₀) := (Real.exp_pos _).le
      have hrew1 : 8 * (M₀ : ℝ) ^ 4 * (2 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (M₀ : ℝ) ^ 4 := by ring
      have hrew2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-(c_lf / 2) * β_sc₀)) =
          (16 * C_kp * Real.exp (-(c_lf / 2) * β_sc₀)) * (C_lin * β_sc₀) ^ 4 := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left hM4 (by positivity)
    have hstep2 : 16 * C_kp * C_lin ^ 4 * (β_sc₀ ^ 4 * Real.exp (-α_lf * β_sc₀)) ≤
        (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ :=
      (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)
    have hstep3 : (16 * C_kp * C_lin ^ 4 * (5 / α_lf) ^ 5) / β_sc₀ ≤ 1 / 5120 := by
      rw [div_le_iff₀ hβ_pos]; dsimp [β_abs_req] at hβ_ge_abs; linarith
    exact hstep1.trans (hstep2.trans hstep3)
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 5120 := by
    have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
    have hcard_M₀ : (Fintype.card (Site4D (boxHalf4D (2 ^ 0 * M₀))) : ℝ) = 8 * (M₀ : ℝ) ^ 4 := by
      simpa using (card_boxHalf_and_Full_eq_csfp M₀).1
    have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
    rwa [hcard_M₀, hpow0_r] at h0
  have h10_mass : 10 ≤ (M₀ : ℝ) * m_gap := by
    have h1 : (Nat.ceil (10 / m_gap) : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hM₀_ge_corr
    have h2 : 10 / m_gap ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans h1
    exact (div_le_iff₀ hm_gap).mp h2
  have h6_mom : ∀ K : ℕ, 6 * boxMomentumRenyi2Cube ((M₀ : ℝ) * m_gap) K < 1 / 80 :=
    fun K ↦ boxMomentumRenyi2Cube_cold_one_and_six_species.2.2 K h10_mass
  obtain ⟨T_exit, η_w, η_l1, hTbare, hTlen, hηw_bd, hηl1_bd, hT_tb⟩ :=
    iterated_smallFieldDomain_twoLoop_from_bareWilson G_sc F_sc M₀
      hκ hB_ban h4_M₀ hBΦ_pos hCr_pos hρr_nn hρr_lt1 hCr1_nn
      hρp_nn hρp_lt1 hCp1_nn hCp2_nn hα hA2 hA0 hc_lf hC_kp
      hβ0 huv hcap hrect_cap hpatch_cap hl1_cap (hstep_rg M₀ h48_M₀ h4_M₀)
  have hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ (fun _ : ℕ ↦ (0 : ℝ)) m :=
    fun _ ↦ by linarith
  have hδ_zero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc
    (hℓ := zero_lt_one) hM₀_pos hβ0 hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m :=
    hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0)) atTop atTop :=
    hasymp.2.2.1
  have hrung : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := fun m ↦ by
    have habs_m : 8 * (M₀ : ℝ) ^ 4 * B_poly + η_w m ≤ 1 / 2560 := by
      have hw_m : η_w m ≤ 1 / 5120 := (hηw_bd m).trans hηw_M₀
      linarith
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc 6 B_Φ β_floor β_target C_rect
        (T_exit m).base :=
      (banachPolymer_exit_absorption_to_gradedBudget G_sc F_sc M₀ (T_exit m)
        (hT_tb m) habs_m).2 le_rfl (hηl1_bd m)
    have hβ_abs : |(T_exit m).base.β_eff| ≤ β_max := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ β_max := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ β_max := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := explicit_exitSide_heatBath_bound_csfp d_sc M₀
      hBΦ_pos.le hβ_max_nn hCr_pos.le hγ₀ hM_ge_K1 hM_ge_sq hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h48_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd (T_exit m).base.hΦ_cont (T_exit m).base.hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc 6 M₀ (T_exit m).base hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hdm_pos : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀_pos m
    have hside_eq : 2 ^ (T_exit m).base.sharpnesses.length * M₀ = dyadicConfBase M₀ m := by
      rw [hTlen m]; rfl
    have : NeZero (2 ^ (T_exit m).base.sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc (T_exit m).base.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) := by
      rw [(T_exit m).base.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).base.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).base.hβ_bare (2 ^ (T_exit m).base.sharpnesses.length * M₀),
        hTbare m, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      (hsched_pos m).le hdm_pos hbridge).1
    exact ⟨hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨m₁, hm₁⟩ := (hsched_top.eventually_ge_atTop B_min).exists
    exact ⟨faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m₁, hm₁,
      dyadicConfBase M₀ m₁, dyadicConfBase_pos hM₀_pos m₁, (hrung m₁).1⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hnot_so3, 1, zero_lt_one, M₀, inferInstance, β_sc₀, fun _ ↦ 0,
    h10_mass, h6_mom, hβ0, hδ_lo, hδ_zero, hrung, hunb_swap, hunb_cub⟩

end CSFP4

end

end Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
