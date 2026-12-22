/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Single-shell conditional sub-Gamma / Hubbard–Stratonovich & `§9AU` active-collar Riccati bridge
  (`Aperanton.SingleShellGoodEventSubGammaRiccati4D`)

Reduces single-shell multiscale MGF steps (`CWMT4` / `W2A4`) above the coupling radius to local
`2 * r`-ball conditional Haar-Gibbs sub-Gaussian mode bounds while incorporating the `§9AU`
(`5425a96616`) geometric support separation between `evenCollarBandGoodEvent4D` and `CL2`:

1. **Conditional Gibbs probability measure, Cauchy–Schwarz, & explicit Cole–Hopf potential step
   (`SSGR1`):**
   Realizes `ballCondExpect G s β M r z · W` as integration against the genuine Borel probability
   measure `ballCondGibbsMeasure G s β M r z W` on `Subtype (ballLinkPred M r z) → G` (making
   `CSHM2` `herbst_lsi_subgaussian_mgf_le` apply directly), proves conditional Cauchy–Schwarz on
   `ballCondExpect`, and constructs the explicit continuity-preserving Polchinski–Cole–Hopf step
   `coleHopfRiccatiStep` (`Φ_cost W + (1 / 2) * log E_{B_{2r}}[exp(2 * V_prev) | W]`).
2. **Uncentered-to-centered sub-Gamma / Bernstein upgrade & reference-subtracted `r`-ball split
   (`SSGR2`):**
   Using `W4` (`ballCondExpect_increment_condMean_zero`), power-series domination, and `SH2`
   (`ballCondExpect_exp_ballIncrement_le_of_bernstein_half`), any uncentered exponential-scale bound
   `ballCondExpect (2 * r) z (exp (lam₀ * |ballIncrement r (2 * r) z Φ|)) W ≤ M_0` with
   `2 * √M_0 * r ^ 4 ≤ C_sh * lam₀` automatically upgrades to the centered quadratic MGF bound
   `≤ exp ((1 / 2) * (C_sh / r ^ 4) ^ 2 * t ^ 2)` for all `|t| * C_sh ≤ r ^ 4`. Subtracting any
   constant reference `c_ref` (such as `κ_r(1)`, avoiding the `ψ_0(1) - ψ_0(U) = Θ(β⁻¹)` bare-UV
   trap) bounds `E_{B_{2r}}[exp(lam₀ * |Δ_{r,2r}|) | W]` by
   `(E_{B_{2r}}[exp(lam₀ * |κ_r - c_ref|) | W]) ^ 2`.
3. **Multi-mode Herbst + Hubbard–Stratonovich quadratic-sum MGF (`SSGR3`):**
   Proves by 1D Hubbard–Stratonovich peeling (`UCOL2` `hubbard_stratonovich_one_dim` + Gaussian
   integration) on any probability space `(Ω_f, μ_f)` that if `M_mode` bounded modes `μ_comp j`
   have `σ_max`-sub-Gaussian linear combinations, then for `2 * lam * σ_max ^ 2 < 1`:
   `∫ exp(lam * ∑_j (μ_comp j)^2) ∂μ_f ≤ (1 / √(1 - 2 * lam * σ_max ^ 2)) ^ M_mode ≤
   exp (M_mode * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))` (`≤ 2 ^ M_mode` when
   `4 * lam * σ_max ^ 2 ≤ 1`, and `≤ 2` dimension-independently when
   `2 * (M_mode + 1) * lam * σ_max ^ 2 ≤ 1 / 2`).
4. **Single-shell quadratic-mode MGF, `§9AU` support-separation theorem, active `CL2` thin-collar
   weld, & `M_bad = 0` Cole–Hopf Riccati chain weld (`SSGR4`, `SSGR5a`, `SSGR5b`, `SSGR6`):**
   - `SSGR4`: converts `|κ_r - c_ref| ≤ ∑_j (μ_mode j)^2 + B_rem` into the centered `r ^ (-4)` shell
     MGF bound at a single `W`.
   - `SSGR5a` (`evenCollarBandGoodEvent4D_v0_iff_forall_exterior`): compiles `§9AU` directly in the
     kernel, proving that since `evenCollarBandGoodEvent4D` reads only `torusInfDist ≥ 2 * r + 3`
     while `ballCondExpect (2 * r)` of a shell increment reads links at `torusInfDist ≤ 2 * r + 2`
     (`CL2`), any `V = 0` shell bound on `evenCollarBandGoodEvent4D` is logically equivalent (`↔`)
     to an unconditioned bound at **every** exterior configuration `W`.
   - `SSGR5b`: defines the active `CL2` outer-collar predicate `thinOuterCollarLinkPred`
     (`¬ ballLinkPred M (2 * r) z e ∧ torusInfDist M z e.1 ≤ 2 * r + 2`), proves
     `thinOuterCollarSublevelEvent` is open, exterior to `B_{2r}`, and immune to cutoff-beyond-
     `2 * r + 2` collapse, and proves `spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes`
     absorbing arbitrary `(M_mode, C_harm, C_rem)` via `1 / β_sc m → 0` on active-collar good events
     with explicit thin-collar complement tail `≤ M_bad_col` (`max 12 (8 + M_bad_col) ≤ M_mgf`).
   - `SSGR6`: proves Cauchy–Schwarz `ymExpect4D_mul_sq_le` on `ymExpect4D`, defines the inductive
     Polchinski–Cole–Hopf chain `coleHopfRiccatiDyadicChain` on `Set.univ` (`M_bad = 0`), and proves
     `spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost` requiring only the **integrated**
     top-scale partition bound `ymExpect4D (exp (2 * V_top)) ≤ 2` (no pointwise `sup_W V_top W`
     ceiling) alongside `ColdCollarCondExpectDecayHyp` (`12 ≤ M_mgf`).

## What this file proves

- `SSGR1` (`ballCondGibbsMeasure`, `isProbabilityMeasure_ballCondGibbsMeasure`,
  `integral_ballCondGibbsMeasure_eq_ballCondExpect`, `ballCondExpect_herbst_lsi_mgf_le`,
  `ballCondExpect_mul_sq_le`, `coleHopfRiccatiStep`, `continuous_coleHopfRiccatiStep`,
  `ballCondExpect_coleHopfRiccati_step_le`): conditional Gibbs probability measure, Herbst LSI on
  `ballCondExpect`, conditional Cauchy–Schwarz, and explicit Cole–Hopf Riccati potential step.
- `SSGR2` (`ballCondExpect_subgaussian_of_exp_abs_increment`,
  `ballCondExpect_exp_abs_increment_le_of_ball_ref`): uncentered-to-centered sub-Gamma upgrade and
  reference-subtracted `r`-ball reduction.
- `SSGR3` (`herbst_hubbard_stratonovich_multi_sq_mgf_le`,
  `ballCondExpect_multi_sq_mgf_le`): sharp multi-mode Hubbard–Stratonovich quadratic-sum MGF on
  general probability spaces and on `ballCondExpect`.
- `SSGR4` (`ballCondExpect_increment_subgaussian_of_quadratic_modes`): single-shell centered
  `r ^ (-4)` sub-Gaussian MGF from `M_mode` sub-Gaussian modes + remainder `B_rem`.
- `SSGR5a` (`evenCollarBandGoodEvent4D_v0_iff_forall_exterior`): exact kernel proof of `§9AU`
  equivalence between `V = 0` shell bounds on `evenCollarBandGoodEvent4D` and at all exterior `W`.
- `SSGR5b` (`thinOuterCollarLinkPred`, `thinOuterCollarSublevelEvent`,
  `thinOuterCollarSublevelEvent_open_exterior_and_active`,
  `spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes`): active `2 * r + 1, 2 * r + 2`
  outer-collar event infrastructure and `1 / β_sc m → 0` quadratic-mode `hmgf` & `hoffB` weld.
- `SSGR6` (`ymExpect4D_mul_sq_le`, `coleHopfRiccatiDyadicChain`,
  `continuous_coleHopfRiccatiDyadicChain`,
  `spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost`): `ymExpect4D` Cauchy–Schwarz and
  `M_bad = 0` Cole–Hopf Riccati chain `hmgf` & `hoffB` weld under integrated `ymExpect4D (exp (2 *
  V_top)) ≤ 2`.

## What this file does not prove

- By `SSGR5a` (`§9AU`), `evenCollarBandGoodEvent4D` (`torusInfDist ≥ 2 * r + 3`) is disjoint from
  `thinOuterCollarLinkPred` (`torusInfDist ≤ 2 * r + 2`), so at `V = 0` conditioning on
  `evenCollarBandGoodEvent4D` cannot exclude a magnetic background cut off beyond `2 * r + 2`
  (`SCHF4`). Restricting `ballCondExpect (2 * r)` at `V = 0` requires an active-collar event on
  `thinOuterCollarLinkPred` (controlling the field smoothed at scale `r`, `SSGR5b`), together with a
  separate proof of its complement tail `M_bad_col`; alternatively, carrying collar fluctuations in
  `coleHopfRiccatiDyadicChain` (`SSGR6`) avoids `M_bad_col` (`M_bad = 0`) and pointwise `V_top`
  ceilings, leaving the integrated top-scale bound `ymExpect4D (exp (2 * V_top)) ≤ 2` open.
- Existence of the `M_mode` sub-Gaussian modes `μ_mode` (`σ_max ^ 2 ≤ C_harm / (β * r ^ 4)`),
  remainder `B_rem ≤ C_rem / (β * r ^ 4)`, thin-collar complement tail `≤ M_bad_col` (`SSGR5b`),
  integrated Cole–Hopf chain bound `ymExpect4D (exp (2 * V_top)) ≤ 2` (`SSGR6`), and
  `ColdCollarCondExpectDecayHyp` above `(β / (1 + log β)) ^ (1 / 4)` are not proved unconditionally.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SingleShellGoodEventSubGammaRiccati4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

/-! ## Section 1 (`SSGR1`). Conditional Gibbs measure, Cauchy–Schwarz, & Cole–Hopf Riccati step -/

private lemma continuous_patchBallLinks_left_loc (G : Type*) [TopologicalSpace G]
    {M : ℕ} (r : ℕ) (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    Continuous (fun u_in : Subtype (ballLinkPred M r z) → G ↦ patchBallLinks M r z u_in W) := by
  refine continuous_pi fun e ↦ ?_
  unfold patchBallLinks
  by_cases he : ballLinkPred M r z e
  · simp only [he, ↓reduceDIte]
    exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r z))
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- Normalized conditional Wilson Boltzmann probability measure on interior ball links
    `Subtype (ballLinkPred M r z) → G` given exterior link configuration `W`. -/
def ballCondGibbsMeasure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (W : Link4D (cube4 M) → G) : Measure (Subtype (ballLinkPred M r z) → G) :=
  (ballLinkHaar G M r z).withDensity (fun u_in ↦
    ENNReal.ofReal (wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) /
      ballCondPartition G s β M r z W))

/-- **`SSGR1a` (`instIsProbabilityMeasureBallCondGibbs`).**
    For continuous `s`, `ballCondGibbsMeasure G s β M r z W` is a probability measure. -/
theorem isProbabilityMeasure_ballCondGibbsMeasure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (W : Link4D (cube4 M) → G) :
    IsProbabilityMeasure (ballCondGibbsMeasure G s β M r z W) := by
  have hprob_haar : IsProbabilityMeasure (ballLinkHaar G M r z) := by
    unfold ballLinkHaar; infer_instance
  have hZ : 0 < ballCondPartition G s β M r z W := ballCondPartition_pos G hs β M r z W
  let w : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) / ballCondPartition G s β M r z W
  have hw_cont : Continuous w :=
    ((continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp
      (continuous_patchBallLinks_left_loc G r z W)).div_const _
  have hw_int : Integrable w (ballLinkHaar G M r z) :=
    hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw_nn : 0 ≤ᶠ[ae (ballLinkHaar G M r z)] w :=
    Eventually.of_forall fun u_in ↦ div_nonneg (wilsonBoltzmann4D_pos s β _).le hZ.le
  have hw_one : ∫ u_in, w u_in ∂(ballLinkHaar G M r z) = 1 := by
    dsimp [w]
    rw [integral_div]
    exact div_self hZ.ne'
  refine ⟨?_⟩
  rw [ballCondGibbsMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int hw_nn, hw_one, ENNReal.ofReal_one]

/-- **`SSGR1b` (`integral_ballCondGibbsMeasure_eq_ballCondExpect`).**
    Integrating `u_in ↦ Φ (patchBallLinks M r z u_in W)` against `ballCondGibbsMeasure` equals
    `ballCondExpect G s β M r z Φ W`. -/
theorem integral_ballCondGibbsMeasure_eq_ballCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M]
    (z : Site4D (cube4 M)) (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) :
    (∫ u_in, Φ (patchBallLinks M r z u_in W) ∂(ballCondGibbsMeasure G s β M r z W)) =
      ballCondExpect G s β M r z Φ W := by
  have hZ : 0 < ballCondPartition G s β M r z W := ballCondPartition_pos G hs β M r z W
  let w : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦
    wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) / ballCondPartition G s β M r z W
  have hw_cont : Continuous w :=
    ((continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp
      (continuous_patchBallLinks_left_loc G r z W)).div_const _
  have hw_meas : Measurable (fun u_in ↦ Real.toNNReal (w u_in)) :=
    (continuous_real_toNNReal.comp hw_cont).measurable
  change (∫ u_in, Φ (patchBallLinks M r z u_in W)
      ∂(ballLinkHaar G M r z).withDensity (fun u_in ↦ (Real.toNNReal (w u_in) : ENNReal))) =
    ballCondExpect G s β M r z Φ W
  rw [integral_withDensity_eq_integral_smul hw_meas]
  have hpt : (fun u_in : Subtype (ballLinkPred M r z) → G ↦
        Real.toNNReal (w u_in) • Φ (patchBallLinks M r z u_in W)) =
      fun u_in ↦ (wilsonBoltzmann4D s β (patchBallLinks M r z u_in W) *
        Φ (patchBallLinks M r z u_in W)) / ballCondPartition G s β M r z W := by
    funext u_in
    have hnn : 0 ≤ w u_in := div_nonneg (wilsonBoltzmann4D_pos s β _).le hZ.le
    rw [NNReal.smul_def, Real.coe_toNNReal (w u_in) hnn]
    dsimp [w]
    ring
  rw [hpt, integral_div]
  rfl

/-- **`SSGR1c` (`ballCondExpect_herbst_lsi_mgf_le`).**
    Direct lift of `CSHM2` (`herbst_lsi_subgaussian_mgf_le`) to `ballCondExpect G s β M r z · W`
    via `SSGR1a`–`SSGR1b`. -/
theorem ballCondExpect_herbst_lsi_mgf_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {κ_lsi L_lip : ℝ} (hκ : 0 < κ_lsi) (W : Link4D (cube4 M) → G)
    (hmean : ballCondExpect G s β M r z Φ W = 0)
    (hlsi : ∀ α : ℝ,
      α * ballCondExpect G s β M r z (fun U ↦ Φ U * Real.exp (α * Φ U)) W -
        ballCondExpect G s β M r z (fun U ↦ Real.exp (α * Φ U)) W *
          Real.log (ballCondExpect G s β M r z (fun U ↦ Real.exp (α * Φ U)) W) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * α ^ 2 *
        ballCondExpect G s β M r z (fun U ↦ Real.exp (α * Φ U)) W)
    (t : ℝ) :
    ballCondExpect G s β M r z (fun U ↦ Real.exp (t * Φ U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := by
  let μ_f := ballCondGibbsMeasure G s β M r z W
  have : IsProbabilityMeasure μ_f := isProbabilityMeasure_ballCondGibbsMeasure G hs β M r z W
  let X : (Subtype (ballLinkPred M r z) → G) → ℝ := fun u_in ↦ Φ (patchBallLinks M r z u_in W)
  have hX_cont : Continuous X := hΦ.comp (continuous_patchBallLinks_left_loc G r z W)
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hX_cont.abs.continuousOn
  have hmean_X : ∫ u_in, X u_in ∂μ_f = 0 := by
    rw [integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z Φ W, hmean]
  have hlsi_X : ∀ α : ℝ,
      α * (∫ u_in, X u_in * Real.exp (α * X u_in) ∂μ_f) -
        (∫ u_in, Real.exp (α * X u_in) ∂μ_f) * Real.log (∫ u_in, Real.exp (α * X u_in) ∂μ_f) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * α ^ 2 * (∫ u_in, Real.exp (α * X u_in) ∂μ_f) := by
    intro α
    have h1 := integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z
      (fun U ↦ Φ U * Real.exp (α * Φ U)) W
    have h2 := integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z
      (fun U ↦ Real.exp (α * Φ U)) W
    dsimp [X, μ_f]
    rw [h1, h2]
    exact hlsi α
  have hres := herbst_lsi_subgaussian_mgf_le μ_f hX_cont.aestronglyMeasurable hκ
    (fun u_in ↦ hu_max (Set.mem_univ u_in)) hmean_X hlsi_X t
  rwa [integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z
    (fun U ↦ Real.exp (t * Φ U)) W] at hres

private lemma ballCondExpect_add_loc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ₁ Φ₂ : (Link4D (cube4 M) → G) → ℝ} (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (fun U ↦ Φ₁ U + Φ₂ U) W =
      ballCondExpect G s β M r z Φ₁ W + ballCondExpect G s β M r z Φ₂ W := by
  have heq : (fun U ↦ Φ₁ U + Φ₂ U) = fun U ↦ Φ₁ U - (0 + (-1) * Φ₂ U) := by funext U; ring
  have hc_sub : Continuous (fun U ↦ 0 + (-1) * Φ₂ U) :=
    continuous_const.add (continuous_const.mul h₂)
  rw [heq, ballCondExpect_sub G hs β z h₁ hc_sub W,
    ballCondExpect_affine G hs β z h₂ 0 (-1) W]
  ring

private lemma ballCondExpect_nonneg_loc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ) (h0 : ∀ U, 0 ≤ Φ U)
    (W : Link4D (cube4 M) → G) :
    0 ≤ ballCondExpect G s β M r z Φ W := by
  have hc0 : Continuous (fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) := continuous_const
  have hmono := ballCondExpect_mono G hs β (r := r) z hc0 hΦ h0 W
  have hzero : ballCondExpect G s β M r z (fun _ ↦ (0 : ℝ)) W = 0 := by
    have heq : (fun _ : Link4D (cube4 M) → G ↦ (0 : ℝ)) = fun U ↦ 0 + 0 * Φ U := by
      funext _; ring
    rw [heq, ballCondExpect_affine G hs β z hΦ 0 0 W]
    ring
  linarith

/-- **`SSGR1d` (`ballCondExpect_mul_sq_le`).**
    Conditional Cauchy–Schwarz inequality for `ballCondExpect G s β M r z · W`. -/
theorem ballCondExpect_mul_sq_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (W : Link4D (cube4 M) → G) :
    (ballCondExpect G s β M r z (fun U ↦ F₁ U * F₂ U) W) ^ 2 ≤
      ballCondExpect G s β M r z (fun U ↦ (F₁ U) ^ 2) W *
        ballCondExpect G s β M r z (fun U ↦ (F₂ U) ^ 2) W := by
  set A := ballCondExpect G s β M r z (fun U ↦ (F₁ U) ^ 2) W
  set B := ballCondExpect G s β M r z (fun U ↦ F₁ U * F₂ U) W
  set C := ballCondExpect G s β M r z (fun U ↦ (F₂ U) ^ 2) W
  have hC_nn : 0 ≤ C := ballCondExpect_nonneg_loc G hs β z (h₂.pow 2) (fun _ ↦ sq_nonneg _) W
  have hquad : ∀ α : ℝ, 0 ≤ A + 2 * α * B + α ^ 2 * C := fun α ↦ by
    let hlin_sq : (Link4D (cube4 M) → G) → ℝ := fun U ↦ (F₁ U + α * F₂ U) ^ 2
    have hc_lin_sq : Continuous hlin_sq := (h₁.add (continuous_const.mul h₂)).pow 2
    have hnn := ballCondExpect_nonneg_loc G hs β (r := r) z hc_lin_sq (fun _ ↦ sq_nonneg _) W
    let gA : (Link4D (cube4 M) → G) → ℝ := fun U ↦ (F₁ U) ^ 2
    let gB : (Link4D (cube4 M) → G) → ℝ := fun U ↦ 0 + (2 * α) * (F₁ U * F₂ U)
    let gC : (Link4D (cube4 M) → G) → ℝ := fun U ↦ 0 + α ^ 2 * (F₂ U) ^ 2
    let gBC : (Link4D (cube4 M) → G) → ℝ := fun U ↦ gB U + gC U
    have hcA : Continuous gA := h₁.pow 2
    have hcB : Continuous gB := continuous_const.add (continuous_const.mul (h₁.mul h₂))
    have hcC : Continuous gC := continuous_const.add (continuous_const.mul (h₂.pow 2))
    have hcBC : Continuous gBC := hcB.add hcC
    have hexp : hlin_sq = fun U ↦ gA U + gBC U := by
      funext U; dsimp [hlin_sq, gA, gB, gC, gBC]; ring
    rw [hexp, ballCondExpect_add_loc G hs β (r := r) z hcA hcBC W] at hnn
    dsimp only [gBC] at hnn
    rw [ballCondExpect_add_loc G hs β (r := r) z hcB hcC W] at hnn
    dsimp only [gA, gB, gC] at hnn
    have h12 : Continuous (fun U ↦ F₁ U * F₂ U) := h₁.mul h₂
    have h22 : Continuous (fun U ↦ (F₂ U) ^ 2) := h₂.pow 2
    rw [ballCondExpect_affine G hs β (r := r) z h12 0 (2 * α) W,
      ballCondExpect_affine G hs β (r := r) z h22 0 (α ^ 2) W] at hnn
    dsimp [A, B, C]
    linarith
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · rw [← hC0, mul_zero]
    by_contra hBpos
    have hBne : B ≠ 0 := fun h0 ↦ hBpos (by rw [h0]; norm_num)
    have hq := hquad (-(A + 1) / (2 * B))
    rw [← hC0, mul_zero, add_zero] at hq
    have hsimp : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hBne]
    linarith
  · have hq := hquad (-B / C)
    have hmul := mul_nonneg hCpos.le hq
    have hident : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
      ring
    linarith

/-- Explicit Polchinski–Cole–Hopf Riccati potential step on `ballCondExpect G s β M r z`:
    `Φ_cost W + (1 / 2) * log E_{B_r}[exp(2 * V_prev) | W]`. -/
def coleHopfRiccatiStep
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ_cost V_prev : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) : ℝ :=
  Φ_cost W +
    (1 / 2 : ℝ) * Real.log (ballCondExpect G s β M r z (fun U ↦ Real.exp (2 * V_prev U)) W)

private lemma ballCondExpect_exp_pos_loc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {H : (Link4D (cube4 M) → G) → ℝ} (hH : Continuous H) (W : Link4D (cube4 M) → G) :
    0 < ballCondExpect G s β M r z (fun U ↦ Real.exp (H U)) W := by
  obtain ⟨U₀, _, hU₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hH.continuousOn
  have hc_min : Continuous (fun _ : Link4D (cube4 M) → G ↦ Real.exp (H U₀)) := continuous_const
  have hc_exp : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (H U)) :=
    Real.continuous_exp.comp hH
  have hmono := ballCondExpect_mono G hs β (r := r) z hc_min hc_exp
    (fun U ↦ Real.exp_le_exp.mpr (hU₀ (Set.mem_univ U))) W
  have hconst : ballCondExpect G s β M r z (fun _ ↦ Real.exp (H U₀)) W = Real.exp (H U₀) := by
    have heq : (fun _ : Link4D (cube4 M) → G ↦ Real.exp (H U₀)) =
        fun U ↦ Real.exp (H U₀) + 0 * H U := by funext _; ring
    rw [heq, ballCondExpect_affine G hs β z hH (Real.exp (H U₀)) 0 W]
    ring
  rw [hconst] at hmono
  exact (Real.exp_pos _).trans_le hmono

/-- **`SSGR1e` (`continuous_coleHopfRiccatiStep` & `ballCondExpect_coleHopfRiccati_step_le`).**
    `coleHopfRiccatiStep` preserves continuity in `W`, and turns any state-dependent `2 * t`
    increment MGF bound `≤ exp ((C_sh / r ^ 4) ^ 2 * t ^ 2 + 2 * Φ_cost W)` into the exact Riccati
    step of `RP2`/`W2A4`/`CWMT4` via conditional Cauchy–Schwarz (`SSGR1d`). -/
theorem continuous_coleHopfRiccatiStep
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M r : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ_cost V_prev : (Link4D (cube4 M) → G) → ℝ}
    (hΦ_cost : Continuous Φ_cost) (hV_prev : Continuous V_prev) :
    Continuous (coleHopfRiccatiStep G s β M r z Φ_cost V_prev) := by
  have hexp : Continuous (fun U : Link4D (cube4 M) → G ↦ Real.exp (2 * V_prev U)) :=
    Real.continuous_exp.comp (continuous_const.mul hV_prev)
  have hcond : Continuous (ballCondExpect G s β M r z (fun U ↦ Real.exp (2 * V_prev U))) :=
    (continuous_ballCondExpect G hs β M r z hexp).2
  have hpos : ∀ W, ballCondExpect G s β M r z (fun U ↦ Real.exp (2 * V_prev U)) W ≠ 0 :=
    fun W ↦ (ballCondExpect_exp_pos_loc G hs β z (continuous_const.mul hV_prev) W).ne'
  exact hΦ_cost.add (continuous_const.mul (hcond.log hpos))

theorem ballCondExpect_coleHopfRiccati_step_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {Φ Φ_cost V_prev : (Link4D (cube4 M) → G) → ℝ}
    (hΦ : Continuous Φ) (hV_prev : Continuous V_prev)
    {C_sh t : ℝ} (W : Link4D (cube4 M) → G)
    (hinc2 : ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp ((2 * t) * ballIncrement G s β M r (2 * r) z Φ U)) W ≤
        Real.exp ((C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + 2 * Φ_cost W)) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V_prev U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
        coleHopfRiccatiStep G s β M (2 * r) z Φ_cost V_prev W) := by
  let F₁ : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U)
  let F₂ : (Link4D (cube4 M) → G) → ℝ := fun U ↦ Real.exp (V_prev U)
  have hinc_cont := continuous_ballIncrement G hs β r (2 * r) z hΦ
  have hF₁ : Continuous F₁ := Real.continuous_exp.comp (continuous_const.mul hinc_cont)
  have hF₂ : Continuous F₂ := Real.continuous_exp.comp hV_prev
  have hprod : (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V_prev U)) =
      fun U ↦ F₁ U * F₂ U := funext fun U ↦ Real.exp_add _ _
  have hsq₁ : (fun U ↦ (F₁ U) ^ 2) =
      fun U ↦ Real.exp ((2 * t) * ballIncrement G s β M r (2 * r) z Φ U) := by
    funext U; dsimp [F₁]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq₂ : (fun U ↦ (F₂ U) ^ 2) = fun U ↦ Real.exp (2 * V_prev U) := by
    funext U; dsimp [F₂]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hcs := ballCondExpect_mul_sq_le G hs β (r := 2 * r) z hF₁ hF₂ W
  rw [← hprod, hsq₁, hsq₂] at hcs
  have hV2_cont : Continuous (fun U ↦ 2 * V_prev U) := continuous_const.mul hV_prev
  have hV_pos := ballCondExpect_exp_pos_loc G hs β (r := 2 * r) z hV2_cont W
  have hbound_sq :
      (ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U + V_prev U)) W) ^ 2 ≤
      (Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
        coleHopfRiccatiStep G s β M (2 * r) z Φ_cost V_prev W)) ^ 2 := by
    refine hcs.trans ?_
    have hrhs_eq :
        (Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
          coleHopfRiccatiStep G s β M (2 * r) z Φ_cost V_prev W)) ^ 2 =
        Real.exp ((C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + 2 * Φ_cost W) *
          ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (2 * V_prev U)) W := by
      rw [← Real.exp_nat_mul]
      unfold coleHopfRiccatiStep
      have harg : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
            (Φ_cost W + (1 / 2 : ℝ) *
              Real.log (ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (2 * V_prev U)) W))) =
          ((C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + 2 * Φ_cost W) +
            Real.log (ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (2 * V_prev U)) W) := by
        push_cast; ring
      rw [harg, Real.exp_add, Real.exp_log hV_pos]
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_right hinc2 hV_pos.le
  exact le_of_sq_le_sq hbound_sq (Real.exp_pos _).le

/-! ## Section 2 (`SSGR2`). Uncentered-to-centered sub-Gamma upgrade & `r`-ball reference split -/

private lemma pow_div_factorial_le_exp_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum k fun n _ ↦ div_nonneg (pow_nonneg hx n) (by positivity)

/-- **`SSGR2a` (`ballCondExpect_subgaussian_of_exp_abs_increment`).**
    Uncentered-to-centered sub-Gamma / Bernstein upgrade (`W4` + `SH2`): if at exterior `W`,
    `ballCondExpect r₂ z (exp (lam₀ * |ballIncrement r₁ r₂ z Φ|)) W ≤ M_0` with `1 ≤ M_0`,
    `0 < C_sh`, `0 < lam₀`, and `2 * √M_0 * r₁ ^ 4 ≤ C_sh * lam₀`, then for **every** `t : ℝ` with
    `|t| * C_sh ≤ r₁ ^ 4`,
    `ballCondExpect r₂ z (exp (t * ballIncrement r₁ r₂ z Φ)) W ≤
      exp ((1 / 2) * (C_sh / r₁ ^ 4) ^ 2 * t ^ 2)`. -/
theorem ballCondExpect_subgaussian_of_exp_abs_increment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r₁ r₂ : ℕ} [NeZero M]
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {M_0 C_sh lam₀ : ℝ} (hM0 : 1 ≤ M_0) (hC_sh : 0 < C_sh) (hlam₀ : 0 < lam₀)
    (hscale : 2 * Real.sqrt M_0 * (r₁ : ℝ) ^ 4 ≤ C_sh * lam₀)
    (W : Link4D (cube4 M) → G)
    (hexp_abs : ballCondExpect G s β M r₂ z
      (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r₁ r₂ z Φ U|)) W ≤ M_0)
    {t : ℝ} (ht : |t| * C_sh ≤ (r₁ : ℝ) ^ 4) :
    ballCondExpect G s β M r₂ z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r₁ r₂ z Φ U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (C_sh / (r₁ : ℝ) ^ 4) ^ 2 * t ^ 2) := by
  obtain ⟨U_max, _, hU_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hΦ.abs.continuousOn
  set B_Φ : ℝ := max 0 (|Φ U_max|)
  have hB0 : 0 ≤ B_Φ := le_max_left _ _
  have hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ := fun U ↦ (hU_max (Set.mem_univ U)).trans (le_max_right _ _)
  set v : ℝ := Real.sqrt (2 * M_0) / lam₀
  set b : ℝ := 1 / lam₀
  have hv : 0 ≤ v := by positivity
  have hb : 0 ≤ b := by positivity
  have hsqrt_ge1 : 1 ≤ Real.sqrt M_0 :=
    (Real.le_sqrt zero_le_one (by linarith)).mpr (by norm_num; exact hM0)
  have h2r_le : 2 * (r₁ : ℝ) ^ 4 ≤ C_sh * lam₀ := by
    calc 2 * (r₁ : ℝ) ^ 4 = 2 * 1 * (r₁ : ℝ) ^ 4 := by ring
      _ ≤ 2 * Real.sqrt M_0 * (r₁ : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge1 zero_le_two)
            (by positivity)
      _ ≤ C_sh * lam₀ := hscale
  have htb : |t| * b ≤ 1 / 2 := by
    have h1 : 2 * (|t| * C_sh) ≤ C_sh * lam₀ :=
      (mul_le_mul_of_nonneg_left ht zero_le_two).trans h2r_le
    have h2 : 2 * |t| ≤ lam₀ := le_of_mul_le_mul_right (by linarith) hC_sh
    dsimp [b]
    rw [mul_one_div, div_le_iff₀ hlam₀]
    linarith
  have hmom : ∀ k : ℕ, 2 ≤ k →
      ballCondExpect G s β M r₂ z
        (fun U ↦ |ballIncrement G s β M r₁ r₂ z Φ U| ^ k) W ≤
          ((k.factorial : ℝ) / 2) * v ^ 2 * b ^ (k - 2) := by
    intro k hk2
    have hinc_cont := continuous_ballIncrement G hs β r₁ r₂ z hΦ
    have hc_lhs : Continuous (fun U ↦ |ballIncrement G s β M r₁ r₂ z Φ U| ^ k) :=
      hinc_cont.abs.pow k
    have hc_exp : Continuous (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r₁ r₂ z Φ U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hinc_cont.abs)
    have hc_rhs : Continuous (fun U ↦
        0 + ((k.factorial : ℝ) / lam₀ ^ k) *
          Real.exp (lam₀ * |ballIncrement G s β M r₁ r₂ z Φ U|)) :=
      continuous_const.add (continuous_const.mul hc_exp)
    have hpt : ∀ U : Link4D (cube4 M) → G,
        |ballIncrement G s β M r₁ r₂ z Φ U| ^ k ≤
          0 + ((k.factorial : ℝ) / lam₀ ^ k) *
            Real.exp (lam₀ * |ballIncrement G s β M r₁ r₂ z Φ U|) := fun U ↦ by
      have hp := pow_div_factorial_le_exp_nonneg
        (mul_nonneg hlam₀.le (abs_nonneg (ballIncrement G s β M r₁ r₂ z Φ U))) k
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hlamk_pos : 0 < lam₀ ^ k := pow_pos hlam₀ k
      rw [mul_pow] at hp
      have hm := mul_le_mul_of_nonneg_left hp (div_nonneg hfac_pos.le hlamk_pos.le)
      have hl : ((k.factorial : ℝ) / lam₀ ^ k) *
          (lam₀ ^ k * |ballIncrement G s β M r₁ r₂ z Φ U| ^ k / (k.factorial : ℝ)) =
          |ballIncrement G s β M r₁ r₂ z Φ U| ^ k := by
        field_simp [hfac_pos.ne', hlamk_pos.ne']
      linarith
    have hmono := ballCondExpect_mono G hs β (r := r₂) z hc_lhs hc_rhs hpt W
    rw [ballCondExpect_affine G hs β (r := r₂) z hc_exp 0 ((k.factorial : ℝ) / lam₀ ^ k) W,
      zero_add] at hmono
    have hfac_nn : 0 ≤ (k.factorial : ℝ) / lam₀ ^ k := by positivity
    have hstep := hmono.trans (mul_le_mul_of_nonneg_left hexp_abs hfac_nn)
    refine hstep.trans_eq ?_
    dsimp [v, b]
    have hsq_v : (Real.sqrt (2 * M_0) / lam₀) ^ 2 = 2 * M_0 / lam₀ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
    rw [hsq_v, one_div_pow]
    have hk_split : lam₀ ^ k = lam₀ ^ 2 * lam₀ ^ (k - 2) := by
      conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]
    rw [hk_split]
    field_simp [hlam₀.ne']
  have hbern := ballCondExpect_exp_ballIncrement_le_of_bernstein_half G hs β hr z hΦ
    hB0 hΦ_bdd hv hb htb W hmom
  refine hbern.trans (Real.exp_le_exp.mpr ?_)
  have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) ^ 4 := pow_pos (by exact_mod_cast hr₁) 4
  have hv_le : v ^ 2 ≤ (1 / 2 : ℝ) * (C_sh / (r₁ : ℝ) ^ 4) ^ 2 := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hsq_scale := pow_le_pow_left₀ (by positivity) hscale 2
    have hl : (2 * Real.sqrt M_0 * (r₁ : ℝ) ^ 4) ^ 2 =
        4 * M_0 * ((r₁ : ℝ) ^ 4) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hl, mul_pow] at hsq_scale
    rw [div_pow, div_le_iff₀ (pow_pos hlam₀ 2)]
    have hr8_pos : 0 < ((r₁ : ℝ) ^ 4) ^ 2 := pow_pos hr₁_pos 2
    rw [show (1 / 2 : ℝ) * (C_sh ^ 2 / ((r₁ : ℝ) ^ 4) ^ 2) * lam₀ ^ 2 =
      (C_sh ^ 2 * lam₀ ^ 2) / (2 * ((r₁ : ℝ) ^ 4) ^ 2) by ring]
    rw [le_div_iff₀ (mul_pos zero_lt_two hr8_pos)]
    linarith
  exact mul_le_mul_of_nonneg_right hv_le (sq_nonneg t)

/-- **`SSGR2b` (`ballCondExpect_exp_abs_increment_le_of_ball_ref`).**
    Reference-subtracted `r`-ball reduction: for any constant `c_ref : ℝ` (such as the vacuum
    expectation `ballCondExpect r 0 (ψ 0) 1`, cancelling all interior `B_r` UV loops!) and
    `0 ≤ lam₀`, `ballCondExpect (2 * r) z (exp (lam₀ * |ballIncrement r (2 * r) z Φ|)) W ≤
      (ballCondExpect (2 * r) z (exp (lam₀ * |ballCondExpect r z Φ - c_ref|)) W) ^ 2`. -/
theorem ballCondExpect_exp_abs_increment_le_of_ball_ref
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c_ref : ℝ) {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r (2 * r) z Φ U|)) W ≤
      (ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (lam₀ * |ballCondExpect G s β M r z Φ U - c_ref|)) W) ^ 2 := by
  let h : (Link4D (cube4 M) → G) → ℝ := fun U ↦ ballCondExpect G s β M r z Φ U - c_ref
  have hh_cont : Continuous h :=
    (continuous_ballCondExpect G hs β M r z hΦ).2.sub continuous_const
  have hr_le : r ≤ 2 * r := Nat.le_mul_of_pos_left r two_pos
  have hZ : 0 < ballCondPartition G s β M (2 * r) z W :=
    ballCondPartition_pos G hs β M (2 * r) z W
  have hpatch_ext : ∀ u_in : Subtype (ballLinkPred M (2 * r) z) → G,
      ballCondExpect G s β M (2 * r) z Φ (patchBallLinks M (2 * r) z u_in W) =
        ballCondExpect G s β M (2 * r) z Φ W := fun u_in ↦
    ballCondExpect_congr_exterior G s β z Φ fun e he ↦ by
      unfold patchBallLinks; simp only [he, ↓reduceDIte]
  have hmean_h : ballCondExpect G s β M (2 * r) z h W =
      ballCondExpect G s β M (2 * r) z Φ W - c_ref := by
    have heq : h = fun U ↦ -c_ref + 1 * ballCondExpect G s β M r z Φ U := by
      funext U; dsimp [h]; ring
    rw [heq, ballCondExpect_affine G hs β (r := 2 * r) z
      (continuous_ballCondExpect G hs β M r z hΦ).2 (-c_ref) 1 W,
      ballCondExpect_tower G hs β hr_le z hΦ W]
    ring
  have hpt : ∀ u_in : Subtype (ballLinkPred M (2 * r) z) → G,
      Real.exp (lam₀ * |ballIncrement G s β M r (2 * r) z Φ (patchBallLinks M (2 * r) z u_in W)|) ≤
        Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
          Real.exp (lam₀ * |h (patchBallLinks M (2 * r) z u_in W)|) := fun u_in ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hlam₀
    have hid : ballIncrement G s β M r (2 * r) z Φ (patchBallLinks M (2 * r) z u_in W) =
        h (patchBallLinks M (2 * r) z u_in W) - ballCondExpect G s β M (2 * r) z h W := by
      unfold ballIncrement
      rw [hpatch_ext u_in, hmean_h]
      dsimp [h]
      ring
    rw [hid, add_comm]
    exact abs_sub _ _
  have : IsProbabilityMeasure (ballLinkHaar G M (2 * r) z) := by
    unfold ballLinkHaar; infer_instance
  have hpatch_c := continuous_patchBallLinks_left_loc G (2 * r) z W
  have hw_c : Continuous (fun u_in : Subtype (ballLinkPred M (2 * r) z) → G ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * r) z u_in W)) :=
    (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).comp hpatch_c
  have hinc_c := continuous_ballIncrement G hs β r (2 * r) z hΦ
  have hlhs_int : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * r) z u_in W) *
        Real.exp (lam₀ *
          |ballIncrement G s β M r (2 * r) z Φ (patchBallLinks M (2 * r) z u_in W)|))
      (ballLinkHaar G M (2 * r) z) :=
    (hw_c.mul ((Real.continuous_exp.comp (continuous_const.mul hinc_c.abs)).comp
      hpatch_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrhs_int : Integrable (fun u_in ↦
      wilsonBoltzmann4D s β (patchBallLinks M (2 * r) z u_in W) *
        (Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
          Real.exp (lam₀ * |h (patchBallLinks M (2 * r) z u_in W)|)))
      (ballLinkHaar G M (2 * r) z) :=
    (hw_c.mul (continuous_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul hh_cont.abs)).comp hpatch_c))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le := integral_mono hlhs_int hrhs_int fun u_in ↦
    mul_le_mul_of_nonneg_left (hpt u_in) (wilsonBoltzmann4D_pos s β _).le
  have hpull : (∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (2 * r) z u_in W) *
        (Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
          Real.exp (lam₀ * |h (patchBallLinks M (2 * r) z u_in W)|))
        ∂(ballLinkHaar G M (2 * r) z)) =
      Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
        ∫ u_in, wilsonBoltzmann4D s β (patchBallLinks M (2 * r) z u_in W) *
          Real.exp (lam₀ * |h (patchBallLinks M (2 * r) z u_in W)|)
          ∂(ballLinkHaar G M (2 * r) z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hpull] at hint_le
  have hdiv := div_le_div_of_nonneg_right hint_le hZ.le
  rw [mul_div_assoc] at hdiv
  change ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r (2 * r) z Φ U|)) W ≤
    Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
      ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W at hdiv
  have hjensen := ballCondExpect_exp_abs_le G hs β (r := 2 * r) z hh_cont hlam₀ W
  have hnn_rhs : 0 ≤ ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W :=
    (Real.exp_pos _).le.trans hjensen
  calc ballCondExpect G s β M (2 * r) z
          (fun U ↦ Real.exp (lam₀ * |ballIncrement G s β M r (2 * r) z Φ U|)) W
      ≤ Real.exp (lam₀ * |ballCondExpect G s β M (2 * r) z h W|) *
          ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W := hdiv
    _ ≤ ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W *
          ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W :=
        mul_le_mul_of_nonneg_right hjensen hnn_rhs
    _ = (ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (lam₀ * |h U|)) W) ^ 2 := (sq _).symm

/-! ## Section 3 (`SSGR3`). Multi-mode Herbst + Hubbard–Stratonovich quadratic-sum MGF -/

private lemma gaussian_one_dim_pos_loc {c : ℝ} (hc : 0 < c) :
    (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * c * u ^ 2)) = Real.sqrt (2 * Real.pi / c) := by
  have heq : (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * c * u ^ 2)) =
      fun u : ℝ ↦ Real.exp (-(c / 2) * u ^ 2) := by
    funext u; congr 1; ring
  rw [heq, integral_gaussian (c / 2)]
  congr 1
  field_simp [hc.ne']

private lemma multi_sq_mgf_range_aux
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {N_tot : ℕ} (μ_comp : (ℕ → Ω_f → ℝ))
    (hm : ∀ j < N_tot, AEStronglyMeasurable (μ_comp j) μ_f)
    {B_comp σ_max lam : ℝ} (_hB_nn : 0 ≤ B_comp) (_hσ : 0 < σ_max) (hlam_nn : 0 ≤ lam)
    (hlam_lt : 2 * lam * σ_max ^ 2 < 1)
    (hb : ∀ j < N_tot, ∀ x, |μ_comp j x| ≤ B_comp)
    (hsubg : ∀ s : ℕ → ℝ,
      ∫ x, Real.exp (∑ j ∈ Finset.range N_tot, s j * μ_comp j x) ∂μ_f ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (s j) ^ 2)) :
    ∀ k ≤ N_tot, ∀ a : ℕ → ℝ, (∀ j < k, a j = 0) →
      ∫ x, Real.exp ((∑ j ∈ Finset.range N_tot, a j * μ_comp j x) +
          lam * ∑ j ∈ Finset.range k, (μ_comp j x) ^ 2) ∂μ_f ≤
        (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k *
          Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (a j) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro _ a _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, one_mul]
    exact hsubg a
  | succ k' ih =>
    intro hk_le a ha0
    have hk'_lt : k' < N_tot := Nat.lt_of_succ_le hk_le
    have hc_pos : 0 < 1 - 2 * lam * σ_max ^ 2 := by linarith
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
    have hsum_meas : ∀ (m₀ : ℕ) (g : ℕ → Ω_f → ℝ),
        (∀ j < m₀, AEStronglyMeasurable (g j) μ_f) →
        AEStronglyMeasurable (fun x ↦ ∑ j ∈ Finset.range m₀, g j x) μ_f := by
      intro m₀ g hg
      induction m₀ with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact aestronglyMeasurable_const
      | succ j ih_m =>
        have h1 := ih_m fun i hi ↦ hg i (Nat.lt_succ_of_lt hi)
        have h2 := hg j (Nat.lt_succ_self j)
        exact (h1.add h2).congr (Eventually.of_forall fun x ↦
          (Finset.sum_range_succ (fun i ↦ g i x) j).symm)
    let L_x : Ω_f → ℝ := fun x ↦
      (∑ j ∈ Finset.range N_tot, a j * μ_comp j x) +
        lam * ∑ j ∈ Finset.range k', (μ_comp j x) ^ 2
    have hL_meas : AEStronglyMeasurable L_x μ_f :=
      (hsum_meas N_tot (fun j x ↦ a j * μ_comp j x) fun j hj ↦ (hm j hj).const_mul (a j)).add
        ((hsum_meas k' (fun j x ↦ (μ_comp j x) ^ 2) fun j hj ↦
          (hm j (hj.trans hk'_lt)).pow 2).const_mul lam)
    let B_L : ℝ := (∑ j ∈ Finset.range N_tot, |a j| * B_comp) + lam * ((k' : ℝ) * B_comp ^ 2)
    have hL_bdd : ∀ x, |L_x x| ≤ B_L := fun x ↦ by
      dsimp [L_x, B_L]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb j (Finset.mem_range.mp hj) x) (abs_nonneg _)
      · have hsum_nn : 0 ≤ lam * ∑ j ∈ Finset.range k', (μ_comp j x) ^ 2 :=
          mul_nonneg hlam_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [abs_of_nonneg hsum_nn]
        refine mul_le_mul_of_nonneg_left ?_ hlam_nn
        calc ∑ j ∈ Finset.range k', (μ_comp j x) ^ 2
            ≤ ∑ _j ∈ Finset.range k', B_comp ^ 2 := Finset.sum_le_sum fun j hj ↦ by
              have hle := hb j ((Finset.mem_range.mp hj).trans hk'_lt) x
              have h1 := pow_le_pow_left₀ (abs_nonneg _) hle 2
              rwa [sq_abs] at h1
          _ = (k' : ℝ) * B_comp ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpt_hs : ∀ x : Ω_f,
        Real.exp ((∑ j ∈ Finset.range N_tot, a j * μ_comp j x) +
          lam * ∑ j ∈ Finset.range (k' + 1), (μ_comp j x) ^ 2) =
        (1 / Real.sqrt (2 * Real.pi)) *
          ∫ u : ℝ, Real.exp (L_x x + Real.sqrt (2 * lam) * μ_comp k' x * u -
            (1 / 2 : ℝ) * u ^ 2) := fun x ↦ by
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      change Real.exp (L_x x + lam * (μ_comp k' x) ^ 2) = _
      have hb_sq : (1 / 2 : ℝ) * (Real.sqrt (2 * lam) * μ_comp k' x) ^ 2 =
          lam * (μ_comp k' x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [Real.exp_add, ← hb_sq,
        ← hubbard_stratonovich_one_dim (Real.sqrt (2 * lam) * μ_comp k' x)]
      rw [← mul_assoc, mul_comm (Real.exp (L_x x)), mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1; ring
    simp_rw [hpt_hs]
    rw [integral_const_mul]
    let f_cur : Ω_f → ℝ → ℝ := fun x u ↦
      Real.exp (L_x x + Real.sqrt (2 * lam) * μ_comp k' x * u - (1 / 2 : ℝ) * u ^ 2)
    let F_prod : Ω_f × ℝ → ℝ := Function.uncurry f_cur
    have hF_meas : AEStronglyMeasurable F_prod (μ_f.prod (volume : Measure ℝ)) := by
      have h1 : AEStronglyMeasurable (fun p : Ω_f × ℝ ↦ L_x p.1) (μ_f.prod volume) :=
        hL_meas.comp_fst
      have h2 : AEStronglyMeasurable (fun p : Ω_f × ℝ ↦ μ_comp k' p.1) (μ_f.prod volume) :=
        (hm k' hk'_lt).comp_fst
      have h3 : AEStronglyMeasurable (fun p : Ω_f × ℝ ↦ p.2) (μ_f.prod volume) :=
        measurable_snd.aestronglyMeasurable
      exact Real.continuous_exp.comp_aestronglyMeasurable
        ((h1.add ((h2.const_mul (Real.sqrt (2 * lam))).mul h3)).sub
          ((h3.pow 2).const_mul (1 / 2 : ℝ)))
    let C_top : ℝ := B_L + 2 * lam * B_comp ^ 2
    have hF_dom : ∀ p : Ω_f × ℝ, ‖F_prod p‖ ≤ Real.exp C_top * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) :=
      fun p ↦ by
        dsimp only [F_prod, Function.uncurry, f_cur]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hLx : L_x p.1 ≤ B_L := (le_abs_self _).trans (hL_bdd p.1)
        have hmk : |μ_comp k' p.1| ≤ B_comp := hb k' hk'_lt p.1
        have hlin : Real.sqrt (2 * lam) * μ_comp k' p.1 * p.2 ≤
            2 * lam * B_comp ^ 2 + (1 / 4 : ℝ) * p.2 ^ 2 := by
          have h1 : Real.sqrt (2 * lam) * μ_comp k' p.1 * p.2 ≤
              (Real.sqrt (2 * lam) * B_comp) * |p.2| := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmk (Real.sqrt_nonneg _)) (abs_nonneg _)
          have hsq : 0 ≤ (Real.sqrt (2 * lam) * B_comp - (1 / 2 : ℝ) * |p.2|) ^ 2 := sq_nonneg _
          have hexp : (Real.sqrt (2 * lam) * B_comp - (1 / 2 : ℝ) * |p.2|) ^ 2 =
              2 * lam * B_comp ^ 2 - (Real.sqrt (2 * lam) * B_comp) * |p.2| +
                (1 / 4 : ℝ) * p.2 ^ 2 := by
            have hs1 : (Real.sqrt (2 * lam) * B_comp) ^ 2 = 2 * lam * B_comp ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hs2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs p.2
            calc (Real.sqrt (2 * lam) * B_comp - (1 / 2 : ℝ) * |p.2|) ^ 2
                = (Real.sqrt (2 * lam) * B_comp) ^ 2 -
                    (Real.sqrt (2 * lam) * B_comp) * |p.2| + (1 / 4 : ℝ) * |p.2| ^ 2 := by ring
              _ = 2 * lam * B_comp ^ 2 - (Real.sqrt (2 * lam) * B_comp) * |p.2| +
                    (1 / 4 : ℝ) * p.2 ^ 2 := by rw [hs1, hs2]
          linarith
        dsimp [C_top]
        linarith
    have hdom_int : Integrable (fun p : Ω_f × ℝ ↦
        Real.exp C_top * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)) (μ_f.prod volume) :=
      (integrable_const (Real.exp C_top)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))
    have hF_int : Integrable (Function.uncurry f_cur) (μ_f.prod volume) :=
      hdom_int.mono' hF_meas (Eventually.of_forall hF_dom)
    have hswap := integral_integral_swap hF_int
    dsimp [f_cur] at hswap
    rw [hswap]
    have hu_slice : ∀ u : ℝ,
        (∫ x, Real.exp (L_x x + Real.sqrt (2 * lam) * μ_comp k' x * u - (1 / 2 : ℝ) * u ^ 2)
          ∂μ_f) ≤
        ((1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k' *
          Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (a j) ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2) := fun u ↦ by
      have hpull_u : (fun x : Ω_f ↦
          Real.exp (L_x x + Real.sqrt (2 * lam) * μ_comp k' x * u - (1 / 2 : ℝ) * u ^ 2)) =
          fun x ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
            Real.exp (L_x x + (Real.sqrt (2 * lam) * u) * μ_comp k' x) := by
        funext x; rw [← Real.exp_add]; congr 1; ring
      rw [hpull_u, integral_const_mul]
      let a' : ℕ → ℝ := fun j ↦ if j = k' then Real.sqrt (2 * lam) * u else a j
      have ha'0 : ∀ j < k', a' j = 0 := fun j hj ↦ by
        have hne : j ≠ k' := Nat.ne_of_lt hj
        simp only [a', hne, ↓reduceIte]
        exact ha0 j (Nat.lt_succ_of_lt hj)
      have hak'_zero : a k' = 0 := ha0 k' (Nat.lt_succ_self k')
      have hlin_eq : ∀ x : Ω_f,
          L_x x + (Real.sqrt (2 * lam) * u) * μ_comp k' x =
            (∑ j ∈ Finset.range N_tot, a' j * μ_comp j x) +
              lam * ∑ j ∈ Finset.range k', (μ_comp j x) ^ 2 := fun x ↦ by
        dsimp [L_x]
        have hsum_diff : (∑ j ∈ Finset.range N_tot, a' j * μ_comp j x) =
            (∑ j ∈ Finset.range N_tot, a j * μ_comp j x) +
              (Real.sqrt (2 * lam) * u) * μ_comp k' x := by
          have hmem : k' ∈ Finset.range N_tot := Finset.mem_range.mpr hk'_lt
          rw [← Finset.sum_erase_add _ _ hmem]
          conv_rhs => rw [← Finset.sum_erase_add (Finset.range N_tot) _ hmem]
          have herase : ∑ j ∈ (Finset.range N_tot).erase k', a' j * μ_comp j x =
              ∑ j ∈ (Finset.range N_tot).erase k', a j * μ_comp j x :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne : j ≠ k' := Finset.ne_of_mem_erase hj
              simp only [a', hne, ↓reduceIte]
          rw [herase]
          simp only [a', ↓reduceIte, hak'_zero, zero_mul]
          ring
        rw [hsum_diff]; ring
      have hsq_sum : ∑ j ∈ Finset.range N_tot, (a' j) ^ 2 =
          (∑ j ∈ Finset.range N_tot, (a j) ^ 2) + 2 * lam * u ^ 2 := by
        have hmem : k' ∈ Finset.range N_tot := Finset.mem_range.mpr hk'_lt
        rw [← Finset.sum_erase_add _ _ hmem]
        conv_rhs => rw [← Finset.sum_erase_add (Finset.range N_tot) _ hmem]
        have herase : ∑ j ∈ (Finset.range N_tot).erase k', (a' j) ^ 2 =
            ∑ j ∈ (Finset.range N_tot).erase k', (a j) ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hne : j ≠ k' := Finset.ne_of_mem_erase hj
            simp only [a', hne, ↓reduceIte]
        rw [herase]
        simp only [a', ↓reduceIte, hak'_zero]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      simp_rw [hlin_eq]
      have hih := ih hk'_lt.le a' ha'0
      rw [hsq_sum] at hih
      have hexp_1 : (1 / 2 : ℝ) * σ_max ^ 2 *
            ((∑ j ∈ Finset.range N_tot, (a j) ^ 2) + 2 * lam * u ^ 2) =
          (1 / 2 : ℝ) * σ_max ^ 2 * (∑ j ∈ Finset.range N_tot, (a j) ^ 2) +
            lam * σ_max ^ 2 * u ^ 2 := by ring
      have hexp_2 : -(1 / 2 : ℝ) * u ^ 2 + lam * σ_max ^ 2 * u ^ 2 =
          -(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2 := by ring
      calc Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
              (∫ x, Real.exp ((∑ j ∈ Finset.range N_tot, a' j * μ_comp j x) +
                lam * ∑ j ∈ Finset.range k', (μ_comp j x) ^ 2) ∂μ_f)
          ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
              ((1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k' *
                Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 *
                  ((∑ j ∈ Finset.range N_tot, (a j) ^ 2) + 2 * lam * u ^ 2))) :=
            mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = ((1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k' *
              Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (a j) ^ 2)) *
              (Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.exp (lam * σ_max ^ 2 * u ^ 2)) := by
            rw [hexp_1, Real.exp_add]; ring
        _ = ((1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k' *
              Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (a j) ^ 2)) *
              Real.exp (-(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2) := by
            rw [← Real.exp_add, hexp_2]
    have hint_lhs : Integrable (fun u : ℝ ↦
        ∫ x, Real.exp (L_x x + Real.sqrt (2 * lam) * μ_comp k' x * u - (1 / 2 : ℝ) * u ^ 2)
          ∂μ_f) volume := hF_int.integral_prod_right
    have hint_rhs : Integrable (fun u : ℝ ↦
        ((1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ k' *
          Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range N_tot, (a j) ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2)) volume := by
      have hc2 : 0 < (1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) := by positivity
      have hg_int : Integrable
          (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2)) volume := by
        have heq_g : (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2) * u ^ 2)) =
            fun u ↦ Real.exp (-((1 / 2 : ℝ) * (1 - 2 * lam * σ_max ^ 2)) * u ^ 2) := by
          funext u; congr 1; ring
        rw [heq_g]
        exact integrable_exp_neg_mul_sq hc2
      exact hg_int.const_mul _
    have hmono_u := integral_mono hint_lhs hint_rhs hu_slice
    rw [integral_const_mul, gaussian_one_dim_pos_loc hc_pos] at hmono_u
    have hmul_2pi := mul_le_mul_of_nonneg_left hmono_u
      (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
    refine hmul_2pi.trans_eq ?_
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := h2pi_pos.ne'
    have hsqrt_c_ne : Real.sqrt (1 - 2 * lam * σ_max ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      pow_succ (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) k']
    field_simp [h2pi_ne, hsqrt_c_ne]

/-- **`SSGR3a` (`herbst_hubbard_stratonovich_multi_sq_mgf_le`).**
    Multi-mode Hubbard–Stratonovich quadratic-sum MGF (`DOSSIER_H` §2.3 + dimension-free small-tilt
    upgrade): on any probability space `(Ω_f, μ_f)`, if `M` bounded measurable modes `μ_comp j`
    have `σ_max`-sub-Gaussian linear combinations, then:
    1. for `2 * lam * σ_max ^ 2 < 1`, `∫ exp(lam * ∑_j (μ_comp j)^2) ∂μ_f ≤
       (1 / √(1 - 2 * lam * σ_max ^ 2)) ^ M ≤
       exp (M * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))`;
    2. for `4 * lam * σ_max ^ 2 ≤ 1`, `∫ exp(lam * ∑_j (μ_comp j)^2) ∂μ_f ≤ (2 : ℝ) ^ M`;
    3. for `2 * (M + 1) * lam * σ_max ^ 2 ≤ 1 / 2`,
       `∫ exp(lam * ∑_j (μ_comp j)^2) ∂μ_f ≤ 2` (independent of `M`). -/
theorem herbst_hubbard_stratonovich_multi_sq_mgf_le
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {M : ℕ} (μ_comp : Fin M → Ω_f → ℝ)
    (hm : ∀ j : Fin M, AEStronglyMeasurable (μ_comp j) μ_f)
    {B_comp σ_max lam : ℝ} (hσ : 0 < σ_max) (hlam_nn : 0 ≤ lam)
    (hlam_lt : 2 * lam * σ_max ^ 2 < 1)
    (hb : ∀ (j : Fin M) (x : Ω_f), |μ_comp j x| ≤ B_comp)
    (hsubg : ∀ s : Fin M → ℝ,
      ∫ x, Real.exp (∑ j : Fin M, s j * μ_comp j x) ∂μ_f ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M, (s j) ^ 2)) :
    (∫ x, Real.exp (lam * ∑ j : Fin M, (μ_comp j x) ^ 2) ∂μ_f ≤
      (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ M) ∧
    (∫ x, Real.exp (lam * ∑ j : Fin M, (μ_comp j x) ^ 2) ∂μ_f ≤
      Real.exp ((M : ℝ) * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))) ∧
    (4 * lam * σ_max ^ 2 ≤ 1 →
      ∫ x, Real.exp (lam * ∑ j : Fin M, (μ_comp j x) ^ 2) ∂μ_f ≤ (2 : ℝ) ^ M) ∧
    (2 * ((M : ℝ) + 1) * lam * σ_max ^ 2 ≤ 1 / 2 →
      ∫ x, Real.exp (lam * ∑ j : Fin M, (μ_comp j x) ^ 2) ∂μ_f ≤ 2) := by
  let B₀ : ℝ := max 0 B_comp
  let μ_nat : ℕ → Ω_f → ℝ := fun j x ↦ if hj : j < M then μ_comp ⟨j, hj⟩ x else 0
  have hm_nat : ∀ j < M, AEStronglyMeasurable (μ_nat j) μ_f := fun j hj ↦ by
    have heq : μ_nat j = μ_comp ⟨j, hj⟩ := funext fun x ↦ by simp only [μ_nat, hj, ↓reduceDIte]
    rw [heq]; exact hm ⟨j, hj⟩
  have hb_nat : ∀ j < M, ∀ x, |μ_nat j x| ≤ B₀ := fun j hj x ↦ by
    simp only [μ_nat, hj, ↓reduceDIte, B₀]
    exact (hb ⟨j, hj⟩ x).trans (le_max_right 0 B_comp)
  have hsubg_nat : ∀ s : ℕ → ℝ,
      ∫ x, Real.exp (∑ j ∈ Finset.range M, s j * μ_nat j x) ∂μ_f ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j ∈ Finset.range M, (s j) ^ 2) := fun s ↦ by
    have hsum1 : ∀ x, ∑ j ∈ Finset.range M, s j * μ_nat j x =
        ∑ j : Fin M, s j.1 * μ_comp j x := fun x ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [μ_nat, j.2, ↓reduceDIte]
    have hsum2 : ∑ j ∈ Finset.range M, (s j) ^ 2 = ∑ j : Fin M, (s j.1) ^ 2 :=
      (Fin.sum_univ_eq_sum_range (fun j ↦ (s j) ^ 2) M).symm
    simp_rw [hsum1, hsum2]
    exact hsubg (fun j ↦ s j.1)
  have haux := multi_sq_mgf_range_aux μ_f μ_nat hm_nat (le_max_left 0 B_comp) hσ hlam_nn hlam_lt
    hb_nat hsubg_nat M le_rfl (fun _ ↦ 0) (fun _ _ ↦ rfl)
  simp only [zero_mul, Finset.sum_const_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Real.exp_zero, mul_one] at haux
  have hsum_sq_eq : ∀ x, ∑ j ∈ Finset.range M, (μ_nat j x) ^ 2 =
      ∑ j : Fin M, (μ_comp j x) ^ 2 := fun x ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [μ_nat, j.2, ↓reduceDIte]
  simp_rw [hsum_sq_eq] at haux
  have hc_pos : 0 < 1 - 2 * lam * σ_max ^ 2 := by linarith
  have hexp_bd : (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ M ≤
      Real.exp ((M : ℝ) * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2)) := by
    have h1_step : 1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2) ≤
        Real.exp (lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2)) := by
      have hsq : (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ 2 ≤
          (Real.exp (lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hc_pos.le, ← Real.exp_nat_mul]
        have h1_inv : 1 / (1 - 2 * lam * σ_max ^ 2) =
            1 + 2 * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2) := by
          field_simp [hc_pos.ne']; ring
        rw [h1_inv]
        have h1 : 1 + 2 * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2) ≤
            Real.exp (2 * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2)) := by
          linarith [Real.add_one_le_exp (2 * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))]
        refine h1.trans_eq ?_
        congr 1; push_cast; ring
      exact le_of_sq_le_sq hsq (Real.exp_pos _).le
    calc (1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2)) ^ M
        ≤ (Real.exp (lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))) ^ M :=
          pow_le_pow_left₀ (by positivity) h1_step M
      _ = Real.exp ((M : ℝ) * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨haux, haux.trans hexp_bd,
    fun h4 ↦ haux.trans ?_, fun hdim ↦ (haux.trans hexp_bd).trans ?_⟩
  · have hstep2 : 1 / Real.sqrt (1 - 2 * lam * σ_max ^ 2) ≤ 2 := by
      have hquarter : (1 / 4 : ℝ) ≤ 1 - 2 * lam * σ_max ^ 2 := by linarith
      have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 2 * lam * σ_max ^ 2) := by
        have h1 := Real.sqrt_le_sqrt hquarter
        have hs14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num
        rwa [hs14] at h1
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc_pos)]
      linarith
    exact pow_le_pow_left₀ (by positivity) hstep2 M
  · have h2lam_le : 2 * lam * σ_max ^ 2 ≤ 1 / 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
      have h1 : 2 * 1 * lam * σ_max ^ 2 ≤ 2 * ((M : ℝ) + 1) * lam * σ_max ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 zero_le_two) hlam_nn)
          (sq_nonneg _)
      linarith
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - 2 * lam * σ_max ^ 2 := by linarith
    have hfrac_le : (M : ℝ) * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hc_pos]
      have hnum : (M : ℝ) * lam * σ_max ^ 2 ≤ 1 / 4 := by
        have hnn : 0 ≤ lam * σ_max ^ 2 := by positivity
        nlinarith
      nlinarith
    exact (Real.exp_le_exp.mpr hfrac_le).trans real_exp_half_le_two

/-- **`SSGR3b` (`ballCondExpect_multi_sq_mgf_le`).**
    Direct lift of `SSGR3a` to `ballCondExpect G s β M r z · W` via `ballCondGibbsMeasure`. -/
theorem ballCondExpect_multi_sq_mgf_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r M_mode : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (μ_mode : Fin M_mode → (Link4D (cube4 M) → G) → ℝ)
    (hμ_cont : ∀ j : Fin M_mode, Continuous (μ_mode j))
    {σ_max lam : ℝ} (hσ : 0 < σ_max) (hlam_nn : 0 ≤ lam)
    (hlam_lt : 2 * lam * σ_max ^ 2 < 1) (W : Link4D (cube4 M) → G)
    (hsubg : ∀ α : Fin M_mode → ℝ,
      ballCondExpect G s β M r z (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M_mode, (α j) ^ 2)) :
    (ballCondExpect G s β M r z
      (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) W ≤
        Real.exp ((M_mode : ℝ) * lam * σ_max ^ 2 / (1 - 2 * lam * σ_max ^ 2))) ∧
    (2 * ((M_mode : ℝ) + 1) * lam * σ_max ^ 2 ≤ 1 / 2 →
      ballCondExpect G s β M r z
        (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) W ≤ 2) := by
  let μ_f := ballCondGibbsMeasure G s β M r z W
  have : IsProbabilityMeasure μ_f := isProbabilityMeasure_ballCondGibbsMeasure G hs β M r z W
  let hpatch := continuous_patchBallLinks_left_loc G r z W
  let μ_comp : Fin M_mode → (Subtype (ballLinkPred M r z) → G) → ℝ :=
    fun j u_in ↦ μ_mode j (patchBallLinks M r z u_in W)
  have hm : ∀ j : Fin M_mode, AEStronglyMeasurable (μ_comp j) μ_f :=
    fun j ↦ ((hμ_cont j).comp hpatch).aestronglyMeasurable
  let B_fn : (Subtype (ballLinkPred M r z) → G) → ℝ :=
    fun u_in ↦ ∑ j : Fin M_mode, |μ_comp j u_in|
  have hB_cont : Continuous B_fn :=
    continuous_finsetSum _ fun j _ ↦ ((hμ_cont j).comp hpatch).abs
  obtain ⟨u_max, _, hu_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hB_cont.continuousOn
  have hb : ∀ (j : Fin M_mode) u_in, |μ_comp j u_in| ≤ B_fn u_max := fun j u_in ↦ by
    have h1 : |μ_comp j u_in| ≤ B_fn u_in :=
      Finset.single_le_sum (f := fun k ↦ |μ_comp k u_in|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    exact h1.trans (hu_max (Set.mem_univ u_in))
  have hsubg_f : ∀ α : Fin M_mode → ℝ,
      ∫ u_in, Real.exp (∑ j : Fin M_mode, α j * μ_comp j u_in) ∂μ_f ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M_mode, (α j) ^ 2) := fun α ↦ by
    have heq := integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z
      (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W
    dsimp [μ_f, μ_comp]
    rw [heq]
    exact hsubg α
  have hres := herbst_hubbard_stratonovich_multi_sq_mgf_le μ_f μ_comp hm hσ hlam_nn hlam_lt hb
    hsubg_f
  have hgoal_eq := integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M r z
    (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) W
  dsimp [μ_f, μ_comp] at hres
  rw [hgoal_eq] at hres
  exact ⟨hres.2.1, hres.2.2.2⟩

/-! ## Section 4 (`SSGR4`, `SSGR5`). Single-shell quadratic-mode MGF & `1 / β_m → 0` `hoffB` weld -/

/-- **`SSGR4` (`ballCondExpect_increment_subgaussian_of_quadratic_modes`).**
    Single-shell centered `r ^ (-4)` sub-Gaussian MGF from `M_mode` sub-Gaussian modes + remainder:
    if `|ballCondExpect r z Φ (patch (2 * r) z u_in W) - c_ref| ≤ ∑_j (μ_mode j)^2 + B_rem` with
    `32 * (M_mode + 1) * σ_max ^ 2 ≤ C_sh / r ^ 4` and `16 * B_rem ≤ C_sh / r ^ 4`, then
    `ballCondExpect (2 * r) z (exp (t * ballIncrement r (2 * r) z Φ)) W ≤
      exp ((1 / 2) * (C_sh / r ^ 4) ^ 2 * t ^ 2)` for all `|t| * C_sh ≤ r ^ 4`. -/
theorem ballCondExpect_increment_subgaussian_of_quadratic_modes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r M_mode : ℕ} [NeZero M] (hr : 1 ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (c_ref : ℝ) (μ_mode : Fin M_mode → (Link4D (cube4 M) → G) → ℝ)
    (hμ_cont : ∀ j : Fin M_mode, Continuous (μ_mode j))
    {σ_max B_rem C_sh : ℝ} (hσ : 0 < σ_max) (_hB_nn : 0 ≤ B_rem) (hC_sh : 0 < C_sh)
    (hvar_small : 32 * ((M_mode : ℝ) + 1) * σ_max ^ 2 ≤ C_sh / (r : ℝ) ^ 4)
    (hrem_small : 16 * B_rem ≤ C_sh / (r : ℝ) ^ 4)
    (W : Link4D (cube4 M) → G)
    (hdom : ∀ u_in : Subtype (ballLinkPred M (2 * r) z) → G,
      |ballCondExpect G s β M r z Φ (patchBallLinks M (2 * r) z u_in W) - c_ref| ≤
        (∑ j : Fin M_mode, (μ_mode j (patchBallLinks M (2 * r) z u_in W)) ^ 2) + B_rem)
    (hsubg : ∀ α : Fin M_mode → ℝ,
      ballCondExpect G s β M (2 * r) z (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W ≤
        Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M_mode, (α j) ^ 2))
    {t : ℝ} (ht : |t| * C_sh ≤ (r : ℝ) ^ 4) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z Φ U)) W ≤
      Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2) := by
  have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos (by exact_mod_cast hr) 4
  set lam : ℝ := 8 * (r : ℝ) ^ 4 / C_sh
  have hlam_pos : 0 < lam := div_pos (by positivity) hC_sh
  have hdim_half : 2 * ((M_mode : ℝ) + 1) * lam * σ_max ^ 2 ≤ 1 / 2 := by
    dsimp [lam]
    have hmul := mul_le_mul_of_nonneg_right hvar_small (div_nonneg hr4_pos.le hC_sh.le)
    have hrhs : (C_sh / (r : ℝ) ^ 4) * ((r : ℝ) ^ 4 / C_sh) = 1 := by
      field_simp [hr4_pos.ne', hC_sh.ne']
    rw [hrhs] at hmul
    have hlhs : 2 * ((M_mode : ℝ) + 1) * (8 * (r : ℝ) ^ 4 / C_sh) * σ_max ^ 2 =
        (1 / 2 : ℝ) * (32 * ((M_mode : ℝ) + 1) * σ_max ^ 2 * ((r : ℝ) ^ 4 / C_sh)) := by ring
    rw [hlhs]
    linarith
  have h2lam_lt : 2 * lam * σ_max ^ 2 < 1 := by
    have hM1 : (1 : ℝ) ≤ (M_mode : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M_mode]
    have h1 : 2 * 1 * lam * σ_max ^ 2 ≤ 2 * ((M_mode : ℝ) + 1) * lam * σ_max ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 zero_le_two) hlam_pos.le)
        (sq_nonneg _)
    linarith
  have hsq_le2 : ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) W ≤ 2 :=
    (ballCondExpect_multi_sq_mgf_le G hs β (r := 2 * r) z μ_mode hμ_cont hσ hlam_pos.le h2lam_lt
      W hsubg).2 hdim_half
  have hrem_exp_le2 : Real.exp (lam * B_rem) ≤ 2 := by
    have hprod : lam * B_rem ≤ 1 / 2 := by
      dsimp [lam]
      have hmul := mul_le_mul_of_nonneg_right hrem_small (div_nonneg hr4_pos.le hC_sh.le)
      have hrhs : (C_sh / (r : ℝ) ^ 4) * ((r : ℝ) ^ 4 / C_sh) = 1 := by
        field_simp [hr4_pos.ne', hC_sh.ne']
      rw [hrhs] at hmul
      have hlhs : 8 * (r : ℝ) ^ 4 / C_sh * B_rem =
          (1 / 2 : ℝ) * (16 * B_rem * ((r : ℝ) ^ 4 / C_sh)) := by ring
      rw [hlhs]
      linarith
    exact (Real.exp_le_exp.mpr hprod).trans real_exp_half_le_two
  have href_le4 : ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp (lam * |ballCondExpect G s β M r z Φ U - c_ref|)) W ≤ 4 := by
    let μ_f := ballCondGibbsMeasure G s β M (2 * r) z W
    have : IsProbabilityMeasure μ_f :=
      isProbabilityMeasure_ballCondGibbsMeasure G hs β M (2 * r) z W
    let hpatch := continuous_patchBallLinks_left_loc G (2 * r) z W
    have hh_c : Continuous (fun U ↦ ballCondExpect G s β M r z Φ U - c_ref) :=
      (continuous_ballCondExpect G hs β M r z hΦ).2.sub continuous_const
    have hq_c : Continuous (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hμ_cont j).pow 2))
    have h1 := (integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M (2 * r) z
      (fun U ↦ Real.exp (lam * |ballCondExpect G s β M r z Φ U - c_ref|)) W).symm
    have h2 := (integral_ballCondGibbsMeasure_eq_ballCondExpect G hs β M (2 * r) z
      (fun U ↦ Real.exp (lam * ∑ j : Fin M_mode, (μ_mode j U) ^ 2)) W).symm
    rw [h1]
    have hint_l : Integrable (fun u_in ↦
        Real.exp (lam *
          |ballCondExpect G s β M r z Φ (patchBallLinks M (2 * r) z u_in W) - c_ref|)) μ_f :=
      ((Real.continuous_exp.comp (continuous_const.mul hh_c.abs)).comp
        hpatch).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_r : Integrable (fun u_in ↦ Real.exp (lam * B_rem) *
        Real.exp (lam * ∑ j : Fin M_mode,
          (μ_mode j (patchBallLinks M (2 * r) z u_in W)) ^ 2)) μ_f :=
      (continuous_const.mul (hq_c.comp hpatch)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono hint_l hint_r fun u_in ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd := mul_le_mul_of_nonneg_left (hdom u_in) hlam_pos.le
      linarith
    rw [integral_const_mul] at hmono
    dsimp [μ_f] at hmono
    rw [h2] at hsq_le2
    have hq_nn : 0 ≤ ∫ u_in, Real.exp (lam * ∑ j : Fin M_mode,
        (μ_mode j (patchBallLinks M (2 * r) z u_in W)) ^ 2)
        ∂(ballCondGibbsMeasure G s β M (2 * r) z W) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    calc ∫ u_in, Real.exp (lam *
            |ballCondExpect G s β M r z Φ (patchBallLinks M (2 * r) z u_in W) - c_ref|)
            ∂(ballCondGibbsMeasure G s β M (2 * r) z W)
        ≤ Real.exp (lam * B_rem) *
            ∫ u_in, Real.exp (lam * ∑ j : Fin M_mode,
              (μ_mode j (patchBallLinks M (2 * r) z u_in W)) ^ 2)
              ∂(ballCondGibbsMeasure G s β M (2 * r) z W) := hmono
      _ ≤ 2 * 2 := mul_le_mul hrem_exp_le2 hsq_le2 hq_nn zero_le_two
      _ = 4 := by norm_num
  have hinc_le16 : ballCondExpect G s β M (2 * r) z
      (fun U ↦ Real.exp (lam * |ballIncrement G s β M r (2 * r) z Φ U|)) W ≤ 16 := by
    have href :=
      ballCondExpect_exp_abs_increment_le_of_ball_ref G hs β (r := r) z hΦ c_ref hlam_pos.le W
    have hc_arg : Continuous (fun U ↦ lam * |ballCondExpect G s β M r z Φ U - c_ref|) :=
      continuous_const.mul
        (((continuous_ballCondExpect G hs β M r z hΦ).2.sub continuous_const).abs)
    have hnn : 0 ≤ ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (lam * |ballCondExpect G s β M r z Φ U - c_ref|)) W :=
      (ballCondExpect_exp_pos_loc G hs β (r := 2 * r) z hc_arg W).le
    have hsq16 : (ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (lam * |ballCondExpect G s β M r z Φ U - c_ref|)) W) ^ 2 ≤ 16 := by
      have h1 := pow_le_pow_left₀ hnn href_le4 2
      norm_num at h1 ⊢
      exact h1
    exact href.trans hsq16
  have hscale16 : 2 * Real.sqrt 16 * (r : ℝ) ^ 4 ≤ C_sh * lam := by
    have hs16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
    rw [hs16]
    dsimp [lam]
    field_simp [hC_sh.ne']
    linarith
  exact ballCondExpect_subgaussian_of_exp_abs_increment G hs β hr
    (Nat.le_mul_of_pos_left r two_pos) z hΦ (by norm_num : (1 : ℝ) ≤ 16) hC_sh hlam_pos
    hscale16 W hinc_le16 ht

/-! ## Section 5 (`SSGR5a`, `SSGR5b`, `SSGR6`). `§9AU` theorem, active-collar & Cole–Hopf welds -/

private lemma evenBandSite_val_eq_loc {M r : ℕ} [NeZero M] (hM : 8 * r + 8 ≤ M)
    (c : Fin 4 → Fin r) (μ : Fin 4) :
    (evenBandSite M r c μ : ZMod M).val = 2 * r + 4 + 2 * (c μ).1 := by
  have hc : (c μ).1 < r := (c μ).2
  have hlt : 2 * r + 4 + 2 * (c μ).1 < M := by omega
  change (((2 * r + 4 + 2 * (c μ).1 : ℕ) : ZMod M)).val = _
  exact ZMod.val_natCast_of_lt hlt

private lemma torusInfDist_evenBandSite_ge_loc {M r : ℕ} [NeZero M] (_hr : 1 ≤ r)
    (hM : 8 * r + 8 ≤ M) (c : Fin 4 → Fin r) :
    2 * r + 4 ≤ torusInfDist M 0 (evenBandSite M r c) := by
  have hc0 : (c 0).1 < r := (c 0).2
  set val0 : ℕ := 2 * r + 4 + 2 * (c 0).1
  have _hval_lt : val0 < M := by omega
  let u : ZMod M := evenBandSite M r c 0
  have hu_val : u.val = val0 := evenBandSite_val_eq_loc hM c 0
  have hneg_eq : (-u : ZMod M) = ((M - val0 : ℕ) : ZMod M) := by
    have hu_cast : u = (val0 : ZMod M) := rfl
    have hsum : ((M - val0 : ℕ) : ZMod M) + u = 0 := by
      rw [hu_cast, ← Nat.cast_add, show M - val0 + val0 = M by omega, ZMod.natCast_self]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  have hneg_val : (-u : ZMod M).val = M - val0 := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (by omega)
  have hcoord : 2 * r + 4 ≤ torusCoordDist M 0 u := by
    unfold torusCoordDist
    rw [zero_sub, sub_zero, hneg_val, hu_val]
    omega
  have hle_sup : torusCoordDist M ((0 : Site4D (cube4 M)) 0) (evenBandSite M r c 0) ≤
      torusInfDist M 0 (evenBandSite M r c) := by
    unfold torusInfDist
    exact Finset.le_sup (f := fun μ : Fin 4 ↦
      torusCoordDist M ((0 : Site4D (cube4 M)) μ) (evenBandSite M r c μ)) (Finset.mem_univ 0)
  exact hcoord.trans hle_sup

/-- **`SSGR5a` (`evenCollarBandGoodEvent4D_v0_iff_forall_exterior` — `§9AU` kernel theorem).**
    Because `evenCollarBandGoodEvent4D` reads only links at `torusInfDist ≥ 2 * r + 3` while
    `ballCondExpect (2 * r) 0 (g ∘ ballIncrement r (2 * r) 0 (plaqCubeCellField s 0))` depends only
    on links at `torusInfDist ≤ 2 * r + 2` (`CL2`), for `1 ≤ r`, `8 * r + 8 ≤ M`, and `0 < δ_band`
    bounding that `V = 0` conditional expectation on `evenCollarBandGoodEvent4D` is logically
    equivalent (`↔`) to bounding it at **every** exterior configuration `W`. -/
theorem evenCollarBandGoodEvent4D_v0_iff_forall_exterior
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {δ_band : ℝ} (hδ : 0 < δ_band)
    (β : ℝ) {M r : ℕ} [NeZero M] (hr : 1 ≤ r) (hM : 8 * r + 8 ≤ M)
    (g : ℝ → ℝ) (B : ℝ) :
    (∀ W ∈ evenCollarBandGoodEvent4D F δ_band M r,
      ballCondExpect G F.wilsonPlaq β M (2 * r) 0
        (fun V ↦ g (ballIncrement G F.wilsonPlaq β M r (2 * r) 0
          (plaqCubeCellField F.wilsonPlaq 0) V)) W ≤ B) ↔
    (∀ W : Link4D (cube4 M) → G,
      ballCondExpect G F.wilsonPlaq β M (2 * r) 0
        (fun V ↦ g (ballIncrement G F.wilsonPlaq β M r (2 * r) 0
          (plaqCubeCellField F.wilsonPlaq 0) V)) W ≤ B) := by
  constructor
  · intro hband W
    let W' : Link4D (cube4 M) → G :=
      fun e ↦ if torusInfDist M 0 e.1 ≤ 2 * r + 2 then W e else 1
    have hW'_mem : W' ∈ evenCollarBandGoodEvent4D F δ_band M r := by
      have hs1_eq : F.wilsonPlaq 1 = (d : ℝ) := by
        change charPlaq G F.rep 1 = (d : ℝ)
        exact CarrierSmallBallRate4D.charPlaq_one_dim F.rep
      have hterm0 : ∀ p ∈ evenBandPlaqSet M r,
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D W' p) = 0 := by
        intro p hp
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
        have hx_ge : 2 * r + 4 ≤ torusInfDist M 0 (evenBandSite M r c) :=
          torusInfDist_evenBandSite_ge_loc hr hM c
        have hx_not : ¬ torusInfDist M 0 (evenBandSite M r c) ≤ 2 * r + 2 := by omega
        have hs_not : ∀ μ : Fin 4,
            ¬ torusInfDist M 0 (shiftSite4D (evenBandSite M r c) μ) ≤ 2 * r + 2 :=
          fun μ hle ↦ by
            have htr :=
              torusInfDist_triangle (M := M) 0 (shiftSite4D (evenBandSite M r c) μ)
                (evenBandSite M r c)
            have hs1 := torusInfDist_shiftSite4D_le_one (evenBandSite M r c) μ
            rw [torusInfDist_symm] at hs1
            omega
        have hhol1 : plaquetteHolonomy4D W' (evenBandPlaq M r c) = 1 := by
          unfold plaquetteHolonomy4D evenBandPlaq
          dsimp only [W']
          simp only [hx_not, hs_not, ↓reduceIte, mul_one, inv_one]
        rw [hhol1, hs1_eq, sub_self]
      change (∑ p ∈ evenBandPlaqSet M r,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D W' p))) < δ_band * ((r : ℝ) ^ 4)
      rw [Finset.sum_eq_zero hterm0]
      exact mul_pos hδ (pow_pos (by exact_mod_cast hr) 4)
    have hcongr := ballCondExpect_ballIncrement_fn_congr_outerCollar G F.wilsonPlaq β
      (Nat.le_mul_of_pos_left r two_pos) 0
      (fun U₁ U₂ hU ↦ plaqCubeCellField_congr_ballLinkPred F.wilsonPlaq hr 0 hU) g
      (W₁ := W) (W₂ := W') (fun e _ hdist ↦ by simp only [W', hdist, ↓reduceIte])
    rw [hcongr]
    exact hband W' hW'_mem
  · exact fun hall W _ ↦ hall W

/-- Active 2-link outer collar predicate (`CL2`) for the `(r, 2 * r)` dyadic shell around `z`:
    links outside `ballLinkPred M (2 * r) z` whose base site has `torusInfDist M z e.1 ≤ 2 * r + 2`
    (i.e. `torusInfDist ∈ {2 * r + 1, 2 * r + 2}`). -/
def thinOuterCollarLinkPred (M r : ℕ) (z : Site4D (cube4 M)) (e : Link4D (cube4 M)) : Prop :=
  ¬ ballLinkPred M (2 * r) z e ∧ torusInfDist M z e.1 ≤ 2 * r + 2

/-- Open exterior collar good event defined as the `< δ_col` sublevel of a scale-`r` smoothed
    collar functional `S_col` supported on `thinOuterCollarLinkPred M r z`. -/
def thinOuterCollarSublevelEvent {G : Type*} {M : ℕ}
    (S_col : (Link4D (cube4 M) → G) → ℝ) (δ_col : ℝ) : Set (Link4D (cube4 M) → G) :=
  {W | S_col W < δ_col}

/-- **`SSGR5b₁` (`thinOuterCollarSublevelEvent_open_exterior_and_active`).**
    If `S_col` is continuous and depends only on `thinOuterCollarLinkPred M r z`, then
    `thinOuterCollarSublevelEvent S_col δ_col` is open, Borel measurable, exterior to
    `ballLinkPred M (2 * r) z` (so `MM3`/`RP2` apply), and **immune to `§9AU` cutoff-beyond-
    `2 * r + 2` collapse**: no modification outside `thinOuterCollarLinkPred M r z` can move a
    rough collar configuration `δ_col ≤ S_col W_rough` into the event. -/
theorem thinOuterCollarSublevelEvent_open_exterior_and_active
    {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M r : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {S_col : (Link4D (cube4 M) → G) → ℝ} (hS_cont : Continuous S_col)
    (hS_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), thinOuterCollarLinkPred M r z e → U₁ e = U₂ e) →
        S_col U₁ = S_col U₂)
    (δ_col : ℝ) :
    IsOpen (thinOuterCollarSublevelEvent S_col δ_col) ∧
    MeasurableSet (thinOuterCollarSublevelEvent S_col δ_col) ∧
    (∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) z e → U₁ e = U₂ e) →
        (U₁ ∈ thinOuterCollarSublevelEvent S_col δ_col ↔
          U₂ ∈ thinOuterCollarSublevelEvent S_col δ_col)) ∧
    (∀ W_rough W' : Link4D (cube4 M) → G,
      δ_col ≤ S_col W_rough →
      (∀ e : Link4D (cube4 M), thinOuterCollarLinkPred M r z e → W' e = W_rough e) →
      W' ∉ thinOuterCollarSublevelEvent S_col δ_col) := by
  have hopen : IsOpen (thinOuterCollarSublevelEvent S_col δ_col) :=
    isOpen_lt hS_cont continuous_const
  refine ⟨hopen, hopen.measurableSet, ?_, ?_⟩
  · intro U₁ U₂ hU
    change S_col U₁ < δ_col ↔ S_col U₂ < δ_col
    rw [hS_loc U₁ U₂ (fun e he ↦ hU e he.1)]
  · intro W_rough W' hge hagree hmem
    change S_col W' < δ_col at hmem
    rw [hS_loc W' W_rough hagree] at hmem
    linarith

/-- **`SSGR5b₂` (`spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes`).**
    Active `CL2` outer-collar `V = 0` master weld (`§9AU`-compliant): along `m ≤ K m` eventually
    and `Tendsto β_sc atTop atTop`, if `E_col m r` is a Borel-measurable event depending only on
    `thinOuterCollarLinkPred M_m r 0` (such as a scale-`r` smoothed magnetic collar bound
    `thinOuterCollarSublevelEvent`), with dyadic union complement tail `≤ M_bad_col`
    (`max 12 (8 + M_bad_col) ≤ M_mgf`, so `M_bad_col ≤ 4` keeps `M_mgf = 12`) and `1 / β_sc m → 0`
    sub-Gaussian quadratic modes (`C_harm / (β_sc m * r ^ 4)`, `C_rem / (β_sc m * r ^ 4)`) on
    `W ∈ E_col m r` (`r < mesoConfCutoff 18 18 M₁ m`), then `ColdCollarCondExpectDecayHyp`
    discharges `hmgf`, `hann_uv`, and linear-`k!` & `(k!) ^ 2` `hoffB`. -/
theorem spanningCutSet_hmgf_and_hoffB_of_thinCollarQuadraticModes
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_bad_col M_mgf δ_uv ε₀ C_cl C_harm C_rem : ℝ} (M_mode : ℕ),
        0 < ℓ_conf → 1 ≤ C_ann₀ → 0 ≤ M_bad_col → max 12 (8 + M_bad_col) ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ →
        0 < C_harm → 0 ≤ C_rem →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, (∀ᶠ m : ℕ in atTop, m ≤ K m) →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
      ∀ (E_col : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
        (∀ m r : ℕ, MeasurableSet (E_col m r)) →
        (∀ m r : ℕ, ∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
            thinOuterCollarLinkPred (twoLoopTorusSide M₁ K m) r 0 e → U₁ e = U₂ e) →
          (U₁ ∈ E_col m r ↔ U₂ ∈ E_col m r)) →
        ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((⋂ j ∈ Finset.range (dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m)),
              E_col m (2 ^ j * R))ᶜ.indicator
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ M_bad_col) →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ), 1 ≤ R →
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∀ r : ℕ, R ≤ r → r < mesoConfCutoff 18 18 M₁ m →
          ∀ W ∈ E_col m r,
            ∃ (c_ref : ℝ)
              (μ_mode : Fin M_mode → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
              (∀ j : Fin M_mode, Continuous (μ_mode j)) ∧
              (∀ u_in : Subtype (ballLinkPred (twoLoopTorusSide M₁ K m) (2 * r) 0) → G,
                |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
                  (plaqCubeCellField F.wilsonPlaq 0)
                  (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * r) 0 u_in W) - c_ref| ≤
                (∑ j : Fin M_mode,
                  (μ_mode j (patchBallLinks (twoLoopTorusSide M₁ K m) (2 * r) 0 u_in W)) ^ 2) +
                  C_rem / (β_sc m * (r : ℝ) ^ 4)) ∧
              (∀ α : Fin M_mode → ℝ,
                ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                  (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W ≤
                Real.exp ((1 / 2 : ℝ) * (C_harm / (β_sc m * (r : ℝ) ^ 4)) *
                  ∑ j : Fin M_mode, (α j) ^ 2))) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ := spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_bad_col M_mgf δ_uv ε₀ C_cl C_harm C_rem}
    M_mode hℓ hC₀ _hMbad_nn hM_max huv_pos huv_le1 hε₀ hCharm hCrem {M₁} _ {K} hK_ev {β_sc}
    hβ_top E_col hE_meas hE_col hdecay htail_col hmodes ↦ ?_⟩
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono' atTop hK_ev tendsto_id
  have hM12 : 12 ≤ M_mgf := (le_max_left 12 _).trans hM_max
  have hM8bad : 8 + M_bad_col ≤ M_mgf := (le_max_right 12 _).trans hM_max
  have hM1 : 1 ≤ M_mgf := by linarith
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hMir2 := mesoConfCutoff_ir_mgf_eventually_le_two F hℓ hcR huv_pos.le
    (le_refl 18) 18 hK_ev hdecay
  let β_min : ℝ := max 1
    (max (32 * ((M_mode : ℝ) + 1) * C_harm / (F.c_R * C_ann₀))
      (16 * C_rem / (F.c_R * C_ann₀)))
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hmodes, htail_col, hMir2, hβ_top.eventually_ge_atTop β_min] with m hm_modes
      htm hirm hβ_ge R hR1 hbig hRa
    let M_m : ℕ := twoLoopTorusSide M₁ K m
    let R_cut : ℕ := mesoConfCutoff 18 18 M₁ m
    let K_st : ℕ := dyadicStepsTo R hR1 R_cut
    let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hβ_pos : 0 < β_sc m := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hβ_ge)
    have hβ_harm : 32 * ((M_mode : ℝ) + 1) * C_harm / (F.c_R * C_ann₀) ≤ β_sc m :=
      (le_trans (le_max_left _ _) (le_max_right 1 _)).trans hβ_ge
    have hβ_rem : 16 * C_rem / (F.c_R * C_ann₀) ≤ β_sc m :=
      (le_trans (le_max_right _ _) (le_max_right 1 _)).trans hβ_ge
    have hshell_zero : ∀ r : ℕ, R ≤ r → r < R_cut →
        ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
        ∀ W ∈ E_col m r,
          ballCondExpect G F.wilsonPlaq (β_sc m) M_m (2 * r) 0
            (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m) M_m r (2 * r) 0
              (plaqCubeCellField F.wilsonPlaq 0) U + 0)) W ≤
            Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + 0) := by
      intro r hr_ge hr_lt t ht W hW
      have hr1 : 1 ≤ r := hR1.trans hr_ge
      have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := pow_pos (by exact_mod_cast hr1) 4
      obtain ⟨c_ref, μ_mode, hμ_c, hdom, hsubg⟩ := hm_modes R hR1 hbig hRa r hr_ge hr_lt W hW
      set σ_max : ℝ := Real.sqrt (C_harm / (β_sc m * (r : ℝ) ^ 4))
      have hσ_pos : 0 < σ_max := Real.sqrt_pos.mpr (div_pos hCharm (mul_pos hβ_pos hr4_pos))
      have hσ_sq : σ_max ^ 2 = C_harm / (β_sc m * (r : ℝ) ^ 4) :=
        Real.sq_sqrt (div_nonneg hCharm.le (by positivity))
      have hvar_small : 32 * ((M_mode : ℝ) + 1) * σ_max ^ 2 ≤
          (F.c_R * C_ann₀) / (r : ℝ) ^ 4 := by
        rw [hσ_sq]
        have hm1 := (div_le_iff₀ hcR).mp hβ_harm
        have hden_pos : 0 < β_sc m * (r : ℝ) ^ 4 := mul_pos hβ_pos hr4_pos
        rw [show 32 * ((M_mode : ℝ) + 1) * (C_harm / (β_sc m * (r : ℝ) ^ 4)) =
          (32 * ((M_mode : ℝ) + 1) * C_harm) / (β_sc m * (r : ℝ) ^ 4) by ring]
        rw [div_le_div_iff₀ hden_pos hr4_pos]
        nlinarith
      have hrem_small : 16 * (C_rem / (β_sc m * (r : ℝ) ^ 4)) ≤
          (F.c_R * C_ann₀) / (r : ℝ) ^ 4 := by
        have hm1 := (div_le_iff₀ hcR).mp hβ_rem
        have hden_pos : 0 < β_sc m * (r : ℝ) ^ 4 := mul_pos hβ_pos hr4_pos
        rw [show 16 * (C_rem / (β_sc m * (r : ℝ) ^ 4)) =
          (16 * C_rem) / (β_sc m * (r : ℝ) ^ 4) by ring]
        rw [div_le_div_iff₀ hden_pos hr4_pos]
        nlinarith
      have hsubg' : ∀ α : Fin M_mode → ℝ,
          ballCondExpect G F.wilsonPlaq (β_sc m) M_m (2 * r) 0
            (fun U ↦ Real.exp (∑ j : Fin M_mode, α j * μ_mode j U)) W ≤
          Real.exp ((1 / 2 : ℝ) * σ_max ^ 2 * ∑ j : Fin M_mode, (α j) ^ 2) := by
        rw [hσ_sq]; exact hsubg
      have hstep := ballCondExpect_increment_subgaussian_of_quadratic_modes G hs (β_sc m) hr1 0
        (continuous_plaqCubeCellField hs 0) c_ref μ_mode hμ_c hσ_pos
        (div_nonneg hCrem (by positivity)) hcR hvar_small hrem_small W hdom hsubg' ht
      simpa only [add_zero] using hstep
    have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m))) :=
      continuous_plaqCubeCellField hs 0
    have hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m (2 * r) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ E_col m r ↔ U₂ ∈ E_col m r) :=
      fun r _ _ U₁ U₂ hU ↦ hE_col m r U₁ U₂ (fun e he ↦ hU e he.1)
    let E_all : Set (Link4D (cube4 M_m) → G) := ⋂ j ∈ Finset.range K_st, E_col m (2 ^ j * R)
    have hE_all_meas : MeasurableSet E_all :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦ hE_meas m (2 ^ j * R)
    let c_mean : ℝ := fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)
    let X : (Link4D (cube4 M_m) → G) → ℝ :=
      fun U ↦ ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0 (plaqCubeCellField F.wilsonPlaq 0) U -
        c_mean
    have hX_cont : Continuous X :=
      (continuous_ballCondExpect G hs (β_sc m) M_m R 0 hψ0).2.sub continuous_const
    have hexp_abs : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * |X U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
    have hexp_pos_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have hexp_neg_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp ((-a) * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have ht_pos : ∀ r : ℕ, R ≤ r → |a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_of_nonneg ha]
      exact haC.trans (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hr) 4)
    have ht_neg : ∀ r : ℕ, R ≤ r → |-a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_neg]; exact ht_pos r hr
    let V0 : ℕ → (Link4D (cube4 M_m) → G) → ℝ := fun _ _ ↦ 0
    have hV0_cont : ∀ r : ℕ, R ≤ r → Continuous (V0 r) := fun _ _ ↦ continuous_const
    have hpos_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 hψ0 c_mean (F.c_R * C_ann₀) a V0 hV0_cont (fun _ ↦ rfl)
      (E_col m) (fun r _ _ ↦ hE_meas m r) hE_ext
      (fun r hr1 hr2 W hW ↦ hshell_zero r hr1 hr2 (ht_pos r hr1) W hW)
    have hneg_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 hψ0 c_mean (F.c_R * C_ann₀) (-a) V0 hV0_cont (fun _ ↦ rfl)
      (E_col m) (fun r _ _ ↦ hE_meas m r) hE_ext
      (fun r hr1 hr2 W hW ↦ hshell_zero r hr1 hr2 (ht_neg r hr1) W hW)
    have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by exact_mod_cast hR1) 4
    have hprod_le1 : ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2 ≤ 1 := by
      have hdiv : ((F.c_R * C_ann₀) * a) / (R : ℝ) ^ 4 ≤ 1 :=
        (div_le_one hR4_pos).mpr (by linarith [haC])
      have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
      rw [one_pow] at hsq
      refine (le_of_eq ?_).trans hsq
      rw [div_pow, div_pow, mul_pow]; ring
    have hexp_128 :
        Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) *
          ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) ≤ Real.exp (128 / 255 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      calc (256 / 255 : ℝ) * (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2
          = (128 / 255 : ℝ) * (((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) := by ring
        _ ≤ (128 / 255 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
        _ = 128 / 255 := mul_one _
    have hneg_sq : (-a) ^ 2 = a ^ 2 := by ring
    dsimp only at hpos_rp hneg_rp
    rw [hneg_sq] at hneg_rp
    have hpos_ir := hirm R hR1 hRa (V0 (2 ^ K_st * R)) (fun _ ↦ by norm_num) (ht_pos R le_rfl)
    have hneg_ir := hirm R hR1 hRa (V0 (2 ^ K_st * R)) (fun _ ↦ by norm_num) (ht_neg R le_rfl)
    have hpos_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hpos_rp.trans (mul_le_mul hexp_128 hpos_ir
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    have hneg_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp ((-a) * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hneg_rp.trans (mul_le_mul hexp_128 hneg_ir
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    have hind_good : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * |X U|))) ≤ 8 := by
      have hpt_sum : ∀ U ∈ E_all,
          Real.exp (a * |X U|) ≤ Real.exp (a * X U) + Real.exp ((-a) * X U) := fun U _ ↦ by
        rcases le_or_gt 0 (X U) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-a) * X U)]
        · rw [abs_of_neg h0, show a * (-X U) = (-a) * X U by ring]
          linarith [Real.exp_pos (a * X U)]
      have hexp_sum_cont : Continuous (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) :=
        hexp_pos_X.add hexp_neg_X
      have hmono := ymExpect4D_indicator_mono G hs (β_sc m) (cube4 M_m) hE_all_meas hE_all_meas
        (Set.Subset.refl E_all) hexp_abs hexp_sum_cont
        (fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hpt_sum
      have hind_add : E_all.indicator (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) =
          fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
            E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU]
      have hsum_int : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp (a * X V'))) +
            ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp ((-a) * X V'))) := by
        have hw1 := (integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_pos_X).indicator hE_all_meas
        have hw2 := (integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_neg_X).indicator hE_all_meas
        unfold ymExpect4D
        rw [← add_div]
        congr 1
        have hpt : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              (E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
                E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U)) =
            fun U ↦ E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) U := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU, mul_add]
        have h1 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp (a * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        have h2 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        rw [hpt, h1, h2]
        exact integral_add hw1 hw2
      rw [hind_add, hsum_int] at hmono
      linarith [two_mul_exp_128_div_255_le_four]
    have hbad_le : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_allᶜ.indicator (fun U ↦ Real.exp (a * |X U|))) ≤ M_bad_col :=
      htm R hR1 hbig hRa
    have htot_ball : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp (a * |X U|)) ≤ 8 + M_bad_col := by
      rw [ymExpect4D_eq_indicator_add_compl G hs (β_sc m) (cube4 M_m) hE_all_meas hexp_abs]
      linarith
    have hψ : ∀ z : Site4D (cube4 M_m), Continuous (plaqCubeCellField F.wilsonPlaq z) :=
      fun z ↦ continuous_plaqCubeCellField hs z
    have hann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R (plaqCubeCellField F.wilsonPlaq) 0 U) :=
      continuous_annulusCondCentred G hs (β_sc m) hψ 0
    have hE_ann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
    let S_sp := spanningCutSetGoodEvent4D F ε₀ M_m R
    have hind_span : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (S_sp.indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
      have hZ := wilsonPartition4D_pos G hs (β_sc m) (cube4 M_m)
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono_of_nonneg
        (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
        (integrable_boltzmann_mul G hs (β_sc m) (cube4 M_m) hE_ann_cont)
        (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
          (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
          (wilsonBoltzmann4D_pos _ _ U).le)) hZ.le
    have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs (β_sc m) hR1
      (ψ := plaqCubeCellField F.wilsonPlaq) 0 hψ0 ha
    exact ((hind_span.trans hMJ3).trans htot_ball).trans hM8bad
  have hmgf := hC3 F hplaq hC₀_pos hM12 K β_sc (hβ_top.eventually_ge_atTop 1) hlarge
  have hoff :=
    faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
      F hℓ hC₀ hM1 huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hmgf, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2⟩

/-- **`SSGR6a` (`ymExpect4D_mul_sq_le`).**
    Cauchy–Schwarz inequality for `ymExpect4D G s β (cube4 M)`. -/
theorem ymExpect4D_mul_sq_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M]
    {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂) :
    (ymExpect4D G s β (cube4 M) (fun U ↦ F₁ U * F₂ U)) ^ 2 ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ (F₁ U) ^ 2) *
        ymExpect4D G s β (cube4 M) (fun U ↦ (F₂ U) ^ 2) := by
  set A := ymExpect4D G s β (cube4 M) (fun U ↦ (F₁ U) ^ 2)
  set B := ymExpect4D G s β (cube4 M) (fun U ↦ F₁ U * F₂ U)
  set C := ymExpect4D G s β (cube4 M) (fun U ↦ (F₂ U) ^ 2)
  have hC_nn : 0 ≤ C := ymExpect4D_nonneg G hs β (cube4 M) (fun _ ↦ sq_nonneg _)
  have hquad : ∀ α : ℝ, 0 ≤ A + 2 * α * B + α ^ 2 * C := fun α ↦ by
    let gA : (Link4D (cube4 M) → G) → ℝ := fun U ↦ (F₁ U) ^ 2
    let gB : (Link4D (cube4 M) → G) → ℝ := fun U ↦ (2 * α) * (F₁ U * F₂ U)
    let gC : (Link4D (cube4 M) → G) → ℝ := fun U ↦ α ^ 2 * (F₂ U) ^ 2
    let gBC : (Link4D (cube4 M) → G) → ℝ := fun U ↦ gB U + gC U
    have hcA : Continuous gA := h₁.pow 2
    have hcB : Continuous gB := continuous_const.mul (h₁.mul h₂)
    have hcC : Continuous gC := continuous_const.mul (h₂.pow 2)
    have hcBC : Continuous gBC := hcB.add hcC
    have hnn : 0 ≤ ymExpect4D G s β (cube4 M) (fun U ↦ (F₁ U + α * F₂ U) ^ 2) :=
      ymExpect4D_nonneg G hs β (cube4 M) (fun _ ↦ sq_nonneg _)
    have hexp : (fun U ↦ (F₁ U + α * F₂ U) ^ 2) = fun U ↦ gA U + gBC U := by
      funext U; dsimp [gA, gB, gC, gBC]; ring
    rw [hexp, ymExpect4D_add G hs β (cube4 M) hcA hcBC] at hnn
    dsimp only [gBC] at hnn
    rw [ymExpect4D_add G hs β (cube4 M) hcB hcC] at hnn
    dsimp only [gA, gB, gC] at hnn
    rw [ymExpect4D_const_mul G s β (cube4 M) (2 * α) (fun U ↦ F₁ U * F₂ U),
        ymExpect4D_const_mul G s β (cube4 M) (α ^ 2) (fun U ↦ (F₂ U) ^ 2)] at hnn
    dsimp [A, B, C]
    linarith
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · rw [← hC0, mul_zero]
    by_contra hBpos
    have hBne : B ≠ 0 := fun h0 ↦ hBpos (by rw [h0]; norm_num)
    have hq := hquad (-(A + 1) / (2 * B))
    rw [← hC0, mul_zero, add_zero] at hq
    have hsimp : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hBne]
    linarith
  · have hq := hquad (-B / C)
    have hmul := mul_nonneg hCpos.le hq
    have hident : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
      ring
    linarith

/-- Inductive Polchinski–Cole–Hopf Riccati potential chain along dyadic radii `2 ^ j * R`,
    starting from `V_0 = 0` and advancing by `coleHopfRiccatiStep` with collar cost
    `Φ_cost (2 ^ j * R)`. -/
def coleHopfRiccatiDyadicChain
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (Φ_cost : ℕ → (Link4D (cube4 M) → G) → ℝ) :
    ℕ → (Link4D (cube4 M) → G) → ℝ
  | 0 => fun _ ↦ 0
  | j + 1 =>
      coleHopfRiccatiStep G s β M (2 * (2 ^ j * R)) z (Φ_cost (2 ^ j * R))
        (coleHopfRiccatiDyadicChain G s β M R z Φ_cost j)

/-- **`SSGR6b` (`continuous_coleHopfRiccatiDyadicChain`).**
    Continuity of `coleHopfRiccatiDyadicChain` at every dyadic step `j : ℕ`. -/
theorem continuous_coleHopfRiccatiDyadicChain
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {Φ_cost : ℕ → (Link4D (cube4 M) → G) → ℝ}
    (hΦ_cost : ∀ r : ℕ, Continuous (Φ_cost r)) (j : ℕ) :
    Continuous (coleHopfRiccatiDyadicChain G s β M R z Φ_cost j) := by
  induction j with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_coleHopfRiccatiStep G hs β M (2 * (2 ^ k * R)) z (hΦ_cost (2 ^ k * R)) ih

private lemma geom_sum_1_256_le_loc (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 256 : ℝ) ^ j ≤ 256 / 255 := by
  suffices h : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 256 : ℝ) ^ j =
      (256 / 255 : ℝ) * (1 - (1 / 256 : ℝ) ^ k) by
    rw [h n]
    have hpow : 0 ≤ (1 / 256 : ℝ) ^ n := by positivity
    linarith
  intro k
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **`SSGR6c` (`spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost`).**
    `M_bad = 0` collar-potential master weld (`§9AU`-compliant, no pointwise `sup_W V_top W`
    ceiling): if state-dependent collar costs `Φ_cost r` bound doubled-tilt shell increments
    `ballCondExpect (2 * r) 0 (exp ((2 * t) * Δ_r)) W ≤ exp ((F.c_R * C_ann₀ / r ^ 4) ^ 2 * t ^ 2
    + 2 * Φ_cost r W)` across all `W` for `r = 2 ^ j * R` (`j < dyadicStepsTo R hR1
    (mesoConfCutoff 18 18 M₁ m)`), and the **integrated** top-scale Cole–Hopf potential partition
    function satisfies `ymExpect4D (exp (2 * V_top)) ≤ 2`, then `ColdCollarCondExpectDecayHyp`
    discharges `hmgf`, `hann_uv`, and linear-`k!` & `(k!) ^ 2` `hoffB` at `12 ≤ M_mgf`. -/
theorem spanningCutSet_hmgf_and_hoffB_of_coleHopfRiccatiCollarCost
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ C_cl : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, (∀ᶠ m : ℕ in atTop, m ≤ K m) →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ Φ_cost : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
            (∀ r : ℕ, Continuous (Φ_cost r)) ∧
            (ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ Real.exp (2 * coleHopfRiccatiDyadicChain G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m) R 0 Φ_cost
                (dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m)) U)) ≤ 2) ∧
            (∀ j < dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m),
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ ((2 ^ j * R : ℕ) : ℝ) ^ 4 →
              ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
                ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (2 * (2 ^ j * R)) 0
                  (fun U ↦ Real.exp ((2 * t) * ballIncrement G F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) (2 ^ j * R) (2 * (2 ^ j * R)) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U)) W ≤
                Real.exp (((F.c_R * C_ann₀) / ((2 ^ j * R : ℕ) : ℝ) ^ 4) ^ 2 * t ^ 2 +
                  2 * Φ_cost (2 ^ j * R) W))) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ := spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ C_cl}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ {M₁} _ {K} hK_ev {β_sc} hβ_top hdecay hch ↦ ?_⟩
  have hK_top : Tendsto K atTop atTop := tendsto_atTop_mono' atTop hK_ev tendsto_id
  have hM1 : 1 ≤ M_mgf := by linarith
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hMir_half := mesoConfCutoff_ir_mgf_eventually_le_two F hℓ (half_pos hcR) huv_pos.le
    (le_refl 18) 18 hK_ev hdecay
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hch, hMir_half] with m hm hirm R hR1 hbig hRa
    let M_m : ℕ := twoLoopTorusSide M₁ K m
    let R_cut : ℕ := mesoConfCutoff 18 18 M₁ m
    let K_st : ℕ := dyadicStepsTo R hR1 R_cut
    let r : ℕ → ℕ := fun j ↦ 2 ^ j * R
    let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    obtain ⟨Φ_cost, hΦc_cont, hVtop_int, hshell2⟩ := hm R hR1 hbig hRa
    let V_ch := coleHopfRiccatiDyadicChain G F.wilsonPlaq (β_sc m) M_m R 0 Φ_cost
    have hV_cont : ∀ j : ℕ, Continuous (V_ch j) :=
      continuous_coleHopfRiccatiDyadicChain G hs (β_sc m) M_m R 0 hΦc_cont
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq (0 : Site4D (cube4 M_m))) :=
      continuous_plaqCubeCellField hs 0
    have hr_step : ∀ j : ℕ, r (j + 1) = 2 * r j := fun j ↦ by dsimp [r]; rw [pow_succ]; ring
    have hr_mono : ∀ j < K_st, r j ≤ r (j + 1) := fun j _ ↦ by rw [hr_step]; omega
    have hr_ge : ∀ j : ℕ, R ≤ r j := fun j ↦ by
      dsimp [r]
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      calc R = 1 * R := (one_mul R).symm
        _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
    let c_mean : ℝ := fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)
    let H_out : (Link4D (cube4 M_m) → G) → ℝ :=
      fun U ↦ ballCondExpect G F.wilsonPlaq (β_sc m) M_m (r K_st) 0
        (plaqCubeCellField F.wilsonPlaq 0) U - c_mean
    have hH_cont : Continuous H_out :=
      (continuous_ballCondExpect G hs (β_sc m) M_m (r K_st) 0 hψ0).2.sub continuous_const
    have hH_ext : ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m (r K_st) 0 e → U₁ e = U₂ e) →
          H_out U₁ = H_out U₂ := fun U₁ U₂ hU ↦ by
      dsimp only [H_out]; rw [ballCondExpect_congr_exterior G F.wilsonPlaq (β_sc m) 0 _ hU]
    have htele : ∀ n : ℕ, ∀ U : Link4D (cube4 M_m) → G,
        ∑ j ∈ Finset.range n, ballIncrement G F.wilsonPlaq (β_sc m) M_m (r j) (r (j + 1)) 0
          (plaqCubeCellField F.wilsonPlaq 0) U =
          ballCondExpect G F.wilsonPlaq (β_sc m) M_m (r 0) 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
          ballCondExpect G F.wilsonPlaq (β_sc m) M_m (r n) 0
            (plaqCubeCellField F.wilsonPlaq 0) U := by
      intro n U
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; unfold ballIncrement; ring
    have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by exact_mod_cast hR1) 4
    have hone_side : ∀ t : ℝ, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (t * (ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
            (plaqCubeCellField F.wilsonPlaq 0) U - c_mean))) ≤
          Real.exp (128 / 255 : ℝ) * 2 := by
      intro t htR
      let v : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r j : ℝ) ^ 4) ^ 2 * t ^ 2
      have h1 := ymExpect4D_indicator_exp_riccati_potential_le G hs (β_sc m) 0 hψ0 K_st r hr_mono
        (fun _ ↦ 1) v t H_out hH_cont hH_ext V_ch (fun j _ ↦ hV_cont j) (fun _ ↦ Set.univ)
        (fun _ _ ↦ MeasurableSet.univ) (fun _ _ _ _ _ ↦ by simp)
        (fun j hj W _ ↦ by
          rw [hr_step j]
          have htj : |t| * (F.c_R * C_ann₀) ≤ (r j : ℝ) ^ 4 :=
            htR.trans (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr (hr_ge j)) 4)
          dsimp only [v, V_ch, coleHopfRiccatiDyadicChain, r]
          rw [mul_one]
          exact ballCondExpect_coleHopfRiccati_step_le G hs (β_sc m)
            (r := 2 ^ j * R) 0 hψ0 (hV_cont j) W (hshell2 j hj htj W))
      have huniv_ind :
          (⋂ j ∈ Finset.range K_st, (Set.univ : Set (Link4D (cube4 M_m) → G))).indicator
            (fun U ↦ Real.exp (t * (H_out U + ∑ j ∈ Finset.range K_st,
              1 * ballIncrement G F.wilsonPlaq (β_sc m) M_m (r j) (r (j + 1)) 0
                (plaqCubeCellField F.wilsonPlaq 0) U) + V_ch 0 U)) =
          fun U ↦ Real.exp (t * (ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0
            (plaqCubeCellField F.wilsonPlaq 0) U - c_mean)) := by
        funext U
        have hmem : U ∈ ⋂ j ∈ Finset.range K_st, (Set.univ : Set (Link4D (cube4 M_m) → G)) := by
          simp
        rw [Set.indicator_of_mem hmem]
        simp only [one_mul]
        rw [htele K_st U]
        dsimp only [H_out, r, V_ch, coleHopfRiccatiDyadicChain]
        simp only [pow_zero, one_mul, add_zero]
        congr 1; ring
      rw [huniv_ind] at h1
      have hsum_v : ∑ j ∈ Finset.range K_st, v j ≤ 128 / 255 := by
        have hv_eq : ∀ j : ℕ, v j =
            ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * t ^ 2) * (1 / 256 : ℝ) ^ j :=
          fun j ↦ by
            dsimp only [v, r]
            push_cast
            have h256 : (((2 : ℝ) ^ j) ^ 4) ^ 2 = (256 : ℝ) ^ j := by
              rw [← pow_mul, ← pow_mul]
              have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
              rw [show j * (4 * 2) = 8 * j by ring, pow_mul, h28]
            rw [div_pow, div_pow, mul_pow ((2 : ℝ) ^ j) (R : ℝ) 4,
              mul_pow (((2 : ℝ) ^ j) ^ 4) ((R : ℝ) ^ 4) 2, one_div_pow, h256]
            ring
        simp_rw [hv_eq, ← Finset.mul_sum]
        have hprod_le1 : ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * t ^ 2 ≤ 1 := by
          have hdiv : (|t| * (F.c_R * C_ann₀)) / (R : ℝ) ^ 4 ≤ 1 := (div_le_one hR4_pos).mpr htR
          have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
          rw [one_pow, div_pow, mul_pow, sq_abs] at hsq
          refine (le_of_eq ?_).trans hsq
          rw [div_pow]; ring
        calc ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
              ∑ j ∈ Finset.range K_st, (1 / 256 : ℝ) ^ j
            ≤ ((1 / 2 : ℝ) * 1) * (256 / 255) :=
              mul_le_mul
                (by linarith) (geom_sum_1_256_le_loc K_st)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
          _ = 128 / 255 := by norm_num
      have htop_le2 : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (t * H_out U + V_ch K_st U)) ≤ 2 := by
        let F₁ : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦ Real.exp (t * H_out U)
        let F₂ : (Link4D (cube4 M_m) → G) → ℝ := fun U ↦ Real.exp (V_ch K_st U)
        have hF₁ : Continuous F₁ := Real.continuous_exp.comp (continuous_const.mul hH_cont)
        have hF₂ : Continuous F₂ := Real.continuous_exp.comp (hV_cont K_st)
        have hprod : (fun U ↦ Real.exp (t * H_out U + V_ch K_st U)) = fun U ↦ F₁ U * F₂ U :=
          funext fun _ ↦ Real.exp_add _ _
        have hsq₁ : (fun U ↦ (F₁ U) ^ 2) = fun U ↦ Real.exp ((2 * t) * H_out U + 0) := by
          funext U; dsimp [F₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have hsq₂ : (fun U ↦ (F₂ U) ^ 2) = fun U ↦ Real.exp (2 * V_ch K_st U) := by
          funext U; dsimp [F₂]; rw [← Real.exp_nat_mul]; push_cast; rfl
        have hcs := ymExpect4D_mul_sq_le G hs (β_sc m) M_m hF₁ hF₂
        rw [← hprod, hsq₁, hsq₂] at hcs
        have ht2 : |2 * t| * ((F.c_R * C_ann₀) / 2) ≤ (R : ℝ) ^ 4 := by
          rw [abs_mul, abs_of_pos zero_lt_two]
          calc 2 * |t| * ((F.c_R * C_ann₀) / 2) = |t| * (F.c_R * C_ann₀) := by ring
            _ ≤ (R : ℝ) ^ 4 := htR
        have hir2 : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ Real.exp ((2 * t) * H_out U + 0)) ≤ 2 :=
          hirm R hR1 hRa (fun _ ↦ 0) (fun _ ↦ by norm_num) ht2
        have hsq_le4 : (ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ Real.exp (t * H_out U + V_ch K_st U))) ^ 2 ≤ 2 ^ 2 := by
          refine hcs.trans ?_
          have hm4 : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ Real.exp ((2 * t) * H_out U + 0)) *
              ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
                (fun U ↦ Real.exp (2 * V_ch K_st U)) ≤ 2 * 2 :=
            mul_le_mul hir2 hVtop_int
              (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
              zero_le_two
          exact hm4.trans_eq (by norm_num)
        exact le_of_sq_le_sq hsq_le4 zero_le_two
      exact h1.trans (mul_le_mul (Real.exp_le_exp.mpr hsum_v) htop_le2
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    let X : (Link4D (cube4 M_m) → G) → ℝ :=
      fun U ↦ ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0 (plaqCubeCellField F.wilsonPlaq 0) U -
        c_mean
    have hX_cont : Continuous X :=
      (continuous_ballCondExpect G hs (β_sc m) M_m R 0 hψ0).2.sub continuous_const
    have hexp_abs : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * |X U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
    have hexp_pos_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have hexp_neg_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp ((-a) * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have hpos_x : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp (a * X U)) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hone_side a (by rwa [abs_of_nonneg ha])
    have hneg_x : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp ((-a) * X U)) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hone_side (-a) (by rwa [abs_neg, abs_of_nonneg ha])
    have htot_ball : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp (a * |X U|)) ≤ 8 := by
      have hexp_sum_X : Continuous (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) :=
        hexp_pos_X.add hexp_neg_X
      have hmono := ymExpect4D_mono G hs (β_sc m) (cube4 M_m) hexp_abs hexp_sum_X fun U ↦ by
        rcases le_or_gt 0 (X U) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-a) * X U)]
        · rw [abs_of_neg h0, show a * (-X U) = (-a) * X U by ring]
          linarith [Real.exp_pos (a * X U)]
      rw [ymExpect4D_add G hs (β_sc m) (cube4 M_m) hexp_pos_X hexp_neg_X] at hmono
      linarith [two_mul_exp_128_div_255_le_four]
    have hψ : ∀ z : Site4D (cube4 M_m), Continuous (plaqCubeCellField F.wilsonPlaq z) :=
      fun z ↦ continuous_plaqCubeCellField hs z
    have hann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R (plaqCubeCellField F.wilsonPlaq) 0 U) :=
      continuous_annulusCondCentred G hs (β_sc m) hψ 0
    have hE_ann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
    let S_sp := spanningCutSetGoodEvent4D F ε₀ M_m R
    have hind_span : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (S_sp.indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
      have hZ := wilsonPartition4D_pos G hs (β_sc m) (cube4 M_m)
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono_of_nonneg
        (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
        (integrable_boltzmann_mul G hs (β_sc m) (cube4 M_m) hE_ann_cont)
        (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
          (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
          (wilsonBoltzmann4D_pos _ _ U).le)) hZ.le
    have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs (β_sc m) hR1
      (ψ := plaqCubeCellField F.wilsonPlaq) 0 hψ0 ha
    exact ((hind_span.trans hMJ3).trans htot_ball).trans (by linarith)
  have hmgf := hC3 F hplaq hC₀_pos hM12 K β_sc (hβ_top.eventually_ge_atTop 1) hlarge
  have hoff :=
    faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
      F hℓ hC₀ hM1 huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hmgf, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2⟩

end

end Aperanton.SingleShellGoodEventSubGammaRiccati4D
