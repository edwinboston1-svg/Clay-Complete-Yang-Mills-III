/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Brillinger Law of Total Cumulants, Good-Event Excision for `hLat_af` & `hUrsell4_lb`,
# & Separated 3-Channel PSD 4-Cycle Trace Positivity
# (`Aperanton.UVBrillingerCumulantAndGoodEventAF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section __STAKE_SEC__, rows `UBCA1`–`UBCA4` (staked strictly prior to code at `__STAKE_SHA__`),
directly attacking two of the remaining irreducible Wall-I dynamical binders of
`OPEN_BINDER_CENSUS_WALL1_2026-11-24.md` Section 2B (`hUrsell4_lb` `I-NT` and `hLat_af` `JW-2` +
`hv_floor`) directly on `ymExpect4D` / `linkHaar4D`, with full `#395` compliance (`L^4 / L^2`
boundary stability, never false uniform sup-norm oscillation).

`W = 0` on classical Brillinger (1969) law of total cumulants, elementary Cauchy–Schwarz / Hölder
inequalities, Gibbs conditional-event excision, and Frobenius PSD trace positivity. Zero `sorry`,
zero custom `axiom`, zero `native_decide`, zero `decide +kernel`, zero direct `Mathlib.*` imports.

## What this file holds

* **`UBCA1` (`probCov4D`, `probCum3`, `probCum4`, `discMean`, `discCov`, `discCum3`, `discCum4`,
  `brillinger_law_of_total_cumulant2_and_cumulant4`,
  `brillinger_Lp_boundary_stability_and_bimodal_foil`):**
  1. **Exact Law of Total Covariance & 15-Term Brillinger Law of Total Fourth Cumulant:** For ANY
     probability space `(Ω, μ)` decomposed as a finite conditioning mixture `∫ f ∂μ = ∑ i, p i *
     ∫ f ∂(ν i)` (such as the outermost 100%-small-field stopping-shell partition `Σ_out = Σ`!),
     proves the exact covariance identity and exact 15-term Brillinger 4th-cumulant expansion;
  2. **`#395`-Compliant `L^4 / L^2` Boundary Stability:** Whenever conditional means are `L^4(p)`-
     close (`≤ ε₁`) to constants, conditional covariances are `L^2(p)`-close (`≤ ε₂`), and
     conditional 3rd cumulants are `L^2(p)`-close (`≤ ε₃`), proves:
     - `|probCov4D μ X₀ X₁ - ∑ i, p i * probCov4D (ν i) X₀ X₁| ≤ ε₁ ^ 2`;
     - `|probCum4 μ X - ∑ i, p i * probCum4 (ν i) X| ≤ 4 ε₃ ε₁ + 3 ε₂² + 24 ε₂ ε₁² + 19 ε₁⁴`;
  3. **Sharp `50/50` Mixture Bimodality Foil:** On `I = Fin 2`, `p = (1/2, 1/2)`,
     `μ = (a, -a)`, `discCum4 p (fun _ ↦ μ) = -2 a⁴ < 0` (`a ≠ 0`), proving Brillinger cross-terms
     cannot be omitted without boundary stability even when every conditional cumulant vanishes!
* **`UBCA2` (`condExpect4D`, `condSiteCov4D`, `condSiteCumulant4D`,
  `ymExpect4D_goodEvent_excision_cov2_and_cumulant4`,
  `exp_dyadic_beats_canonicalCubeScale_pow`):**
  1. **Direct `ymExpect4D` / `linkHaar4D` Good-Event Excision:** For EVERY compact group `G`,
     continuous `s`, `β`, torus `N`, bounded continuous field `φ` (`|φ x U| ≤ 1`, including
     `plaqCubeCellField L.carrier.wilsonPlaq`!), and measurable good event `E` with
     `p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ 1)) ≤ 1 / 2`:
     - `|ymExpect4D G s β N (centred φ x₀ * centred φ x₁) - condSiteCov4D G s β N E φ x₀ x₁|`
       `≤ 24 * p_bad`;
     - `|connSiteCumulant4 G s β N φ σ - condSiteCumulant4D G s β N E φ σ| ≤ 768 * p_bad`;
  2. **Unconditional Super-Polynomial Dyadic Excision Rate:** For EVERY compact connected simple
     `(G, L)`, `ℓ_conf > 0`, `M₀ ≥ 1`, `γ > 0`, and EVERY `p : ℕ` (including `p = 2` for `hLat_af`
     and `p = 4` for `hUrsell4_lb`),
     `Tendsto (fun m ↦ |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p *
       Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) atTop (𝓝 0)` (ZERO `(UNB)` premise!).
* **`UBCA3` (`threeChanFourCycleTrace`, `threeChanFourCycleTrace_pairwise_pos_and_neg_foil`,
  `maxwellSquareFourCycleTrace`, `maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim`):**
  1. Exact trace-Frobenius lower bound `3 * (M₀₂ a b) ^ 4 ≤ threeChanFourCycleTrace B` for any
     separated pair-of-pairs (`B 1 = B 0`, `B 3 = B 2`, `M₀₂ = (B 0)ᵀ * B 2 ≠ 0`), plus open-ball
     strict positivity for 4 strictly distinct separated sites (`B 0, B 1, B 2, B 3`);
  2. Sharp `-1 < 0` counterexample foil (`u₀=(1,0), u₁=(1,1), u₂=(0,1), u₃=(-1,1)`) proving why
     separated geometry is necessary for 3-channel 4-cycle positivity;
  3. **Exact Continuum 4D Maxwell Square `3 / (4 * dim 𝔤)` Universal Ratio (`Suite 93` KAT 93.1):**
     For the `6 × 6` two-form conformal reflection matrices `(R₀, R₁, R₊, R₋)` on a planar square
     `(0, 0), (r, 0), (r, r), (0, r)`, proves `Tr(R₀ R₁ R₀ R₁) = Tr(R₀ R₋ R₀ R₊) = 6`,
     `Tr(R₊ R₁ R₋ R₁) = 6`, exact 3-channel 4-cycle trace `= 27 / 4`, exact coupling cancellation
     (`g_eff > 0` & `λ > 0`), and `U₄ / S₂² = 3 / (4 * simpleLieDim L) > 0` for EVERY compact
     connected simple `(G, L)` (`1/4` for `SU(2)`, `3/32` for `SU(3)`, `3/992` for `E₈`).
* **`UBCA4` (`groundedYangMills4D_of_goodEvent_condAF_and_condUrsell4`,
  `ubca_brillinger_goodEvent_home_exports`):**
  Turnkey Wall-I synthesis discharging full periodic-torus **`hLat_af`** (`JW-2`), **`hv_floor`**,
  **`hUrsell4_lb`** (`I-NT`), and **`Nonempty (GroundedYangMills4D G L)`** strictly from
  `G_good`-conditional 2-point & 4-point small-field limits + `exp(-γ M₀ 2^m)` good-event tail
  (zero large-field residual on `hLat_af` & `hUrsell4_lb`!), plus `rfl` home-export pins.


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/uv_cumulant_weld_work/stage18_brillinger_goodEvent_af`,
file `UVBrillingerCumulantAndGoodEventAF4D_scratch.lean`.
-/

set_option autoImplicit false

namespace Aperanton.UVBrillingerCumulantAndGoodEventAF4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagWrap Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVPlanarSquareCumulantWeld4D

noncomputable section

/-! ## Part 1 (`UBCA1`): Exact 15-Term Brillinger Law of Total Cumulants & `L^4 / L^2` Stability -/

section BrillingerTotalCumulants

/-- Centered probability covariance `Cov_μ(X, Y)` on `(Ω, μ)`. -/
def probCov4D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ) ∂μ

/-- Centered probability third cumulant `κ₃(X, Y, Z)` on `(Ω, μ)`. -/
def probCum3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y Z : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ) * (Z ω - ∫ ω', Z ω' ∂μ) ∂μ

/-- Centered probability fourth Ursell cumulant `κ₄(X₀, X₁, X₂, X₃)` on `(Ω, μ)`. -/
def probCum4 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin 4 → Ω → ℝ) : ℝ :=
  let Y : Fin 4 → Ω → ℝ := fun r ω ↦ X r ω - ∫ ω', X r ω' ∂μ
  (∫ ω, Y 0 ω * Y 1 ω * Y 2 ω * Y 3 ω ∂μ) -
    probCov4D μ (X 0) (X 1) * probCov4D μ (X 2) (X 3) -
    probCov4D μ (X 0) (X 2) * probCov4D μ (X 1) (X 3) -
    probCov4D μ (X 0) (X 3) * probCov4D μ (X 1) (X 2)

/-- Discrete mean `∑ i, p i * f i` on a finite conditioning index `I`. -/
def discMean {I : Type*} [Fintype I] (p f : I → ℝ) : ℝ := ∑ i : I, p i * f i

/-- Discrete covariance `∑ i, p i * (f i - f̄) * (g i - ḡ)`. -/
def discCov {I : Type*} [Fintype I] (p f g : I → ℝ) : ℝ :=
  ∑ i : I, p i * (f i - discMean p f) * (g i - discMean p g)

/-- Discrete third cumulant `∑ i, p i * (f i - f̄) * (g i - ḡ) * (h i - h̄)`. -/
def discCum3 {I : Type*} [Fintype I] (p f g h : I → ℝ) : ℝ :=
  ∑ i : I, p i * (f i - discMean p f) * (g i - discMean p g) * (h i - discMean p h)

/-- Discrete fourth Ursell cumulant `κ₄(f₀, f₁, f₂, f₃)` under weights `p`. -/
def discCum4 {I : Type*} [Fintype I] (p : I → ℝ) (f : Fin 4 → I → ℝ) : ℝ :=
  (∑ i : I, p i * (f 0 i - discMean p (f 0)) * (f 1 i - discMean p (f 1)) *
      (f 2 i - discMean p (f 2)) * (f 3 i - discMean p (f 3))) -
    discCov p (f 0) (f 1) * discCov p (f 2) (f 3) -
    discCov p (f 0) (f 2) * discCov p (f 1) (f 3) -
    discCov p (f 0) (f 3) * discCov p (f 1) (f 2)

/-- **UBCA1a (`brillinger_law_of_total_cumulant2_and_cumulant4`):**
    Exact Law of Total Covariance and exact 15-term Brillinger Law of Total Fourth Cumulant for
    ANY probability space `(Ω, μ)` decomposed as a finite conditioning mixture
    `∫ f ∂μ = ∑ i : I, p i * ∫ f ∂(ν i)` (`0 ≤ p i`, `∑ i, p i = 1`, `[IsProbabilityMeasure (ν i)]`)
    and ANY 4 bounded measurable observables `X : Fin 4 → Ω → ℝ`:
    1. `probCov4D μ (X 0) (X 1) = (∑ i, p i * probCov4D (ν i) (X 0) (X 1)) +`
       `discCov p (μc 0) (μc 1)`;
    2. `probCum4 μ X` equals the exact sum of `∑ i, p i * probCum4 (ν i) X` plus all 14 Brillinger
       cross-cumulant terms (`4` `Cov(κ₃, μ)` + `3` `Cov(Cov, Cov)` + `6` `κ₃(Cov, μ, μ)` +
       `1` `κ₄(μ, μ, μ, μ)`). -/
theorem brillinger_law_of_total_cumulant2_and_cumulant4 {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : I → ℝ) (hp_sum : ∑ i : I, p i = 1)
    (ν : I → Measure Ω) [∀ i : I, IsProbabilityMeasure (ν i)]
    (hdecomp : ∀ f : Ω → ℝ, Integrable f μ → (∀ i : I, Integrable f (ν i)) →
      (∫ ω, f ω ∂μ) = ∑ i : I, p i * ∫ ω, f ω ∂(ν i))
    {X : Fin 4 → Ω → ℝ} {B : ℝ}
    (hXm : ∀ r : Fin 4, AEStronglyMeasurable (X r) μ)
    (hXmi : ∀ (i : I) (r : Fin 4), AEStronglyMeasurable (X r) (ν i))
    (hXbd : ∀ (r : Fin 4) (ω : Ω), |X r ω| ≤ B) :
    let μc : Fin 4 → I → ℝ := fun r i ↦ ∫ ω, X r ω ∂(ν i)
    let covc : Fin 4 → Fin 4 → I → ℝ := fun r s i ↦ probCov4D (ν i) (X r) (X s)
    let cum3c : Fin 4 → Fin 4 → Fin 4 → I → ℝ := fun r s t i ↦ probCum3 (ν i) (X r) (X s) (X t)
    probCov4D μ (X 0) (X 1) =
      (∑ i : I, p i * covc 0 1 i) + discCov p (μc 0) (μc 1) ∧
    probCum4 μ X =
      (∑ i : I, p i * probCum4 (ν i) X) +
      discCov p (cum3c 0 1 2) (μc 3) + discCov p (cum3c 0 1 3) (μc 2) +
      discCov p (cum3c 0 2 3) (μc 1) + discCov p (cum3c 1 2 3) (μc 0) +
      discCov p (covc 0 1) (covc 2 3) + discCov p (covc 0 2) (covc 1 3) +
      discCov p (covc 0 3) (covc 1 2) +
      discCum3 p (covc 0 1) (μc 2) (μc 3) + discCum3 p (covc 0 2) (μc 1) (μc 3) +
      discCum3 p (covc 0 3) (μc 1) (μc 2) + discCum3 p (covc 1 2) (μc 0) (μc 3) +
      discCum3 p (covc 1 3) (μc 0) (μc 2) + discCum3 p (covc 2 3) (μc 0) (μc 1) +
      discCum4 p μc := by
  intro μc covc cum3c
  have hint_of_bd : ∀ {m : Measure Ω} [IsProbabilityMeasure m] {f : Ω → ℝ} {C : ℝ},
      AEStronglyMeasurable f m → (∀ ω, |f ω| ≤ C) → Integrable f m :=
    fun {_} _ {_} {C} hf hC ↦
      Integrable.of_bound hf C (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)
  have iadd : ∀ {m : Measure Ω} {f g : Ω → ℝ},
      Integrable f m → Integrable g m → Integrable (fun ω ↦ f ω + g ω) m :=
    fun hf hg ↦ hf.add hg
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hu, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hΩ_ne
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hXbd 0 ω₀)
  have hX_int : ∀ r, Integrable (X r) μ := fun r ↦ hint_of_bd (hXm r) (hXbd r)
  have hXi_int : ∀ i r, Integrable (X r) (ν i) := fun i r ↦ hint_of_bd (hXmi i r) (hXbd r)
  -- Global mean `M r = discMean p (μc r)`:
  let M : Fin 4 → ℝ := fun r ↦ ∫ ω, X r ω ∂μ
  have hM_eq : ∀ r : Fin 4, M r = discMean p (μc r) := fun r ↦
    hdecomp (X r) (hX_int r) (fun i ↦ hXi_int i r)
  have hM_bd : ∀ r : Fin 4, |M r| ≤ B := fun r ↦ by
    dsimp only [M]
    calc |∫ ω, X r ω ∂μ| ≤ ∫ ω, |X r ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂μ := integral_mono (hX_int r).abs (integrable_const B) (hXbd r)
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  have hμc_bd : ∀ r i, |μc r i| ≤ B := fun r i ↦ by
    dsimp only [μc]
    calc |∫ ω, X r ω ∂(ν i)| ≤ ∫ ω, |X r ω| ∂(ν i) := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂(ν i) := integral_mono (hXi_int i r).abs (integrable_const B) (hXbd r)
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  -- Centered variables: global `Z r ω := X r ω - M r`, conditional `Y i r ω := X r ω - μc r i`,
  -- and shift `d r i := μc r i - M r`, so `Z r ω = Y i r ω + d r i` with `∫ Y i r ∂(ν i) = 0`!
  let Z : Fin 4 → Ω → ℝ := fun r ω ↦ X r ω - M r
  let Y : I → Fin 4 → Ω → ℝ := fun i r ω ↦ X r ω - μc r i
  let d : Fin 4 → I → ℝ := fun r i ↦ μc r i - M r
  have hZ_bd : ∀ r ω, |Z r ω| ≤ 2 * B := fun r ω ↦ by
    dsimp only [Z]
    calc |X r ω - M r| ≤ |X r ω| + |M r| := abs_sub _ _
      _ ≤ B + B := add_le_add (hXbd r ω) (hM_bd r)
      _ = 2 * B := by ring
  have hY_bd : ∀ i r ω, |Y i r ω| ≤ 2 * B := fun i r ω ↦ by
    dsimp only [Y]
    calc |X r ω - μc r i| ≤ |X r ω| + |μc r i| := abs_sub _ _
      _ ≤ B + B := add_le_add (hXbd r ω) (hμc_bd r i)
      _ = 2 * B := by ring
  have hY_zero : ∀ i r, (∫ ω, Y i r ω ∂(ν i)) = 0 := fun i r ↦ by
    dsimp only [Y, μc]
    rw [integral_sub (hXi_int i r) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hZm : ∀ r, AEStronglyMeasurable (Z r) μ := fun r ↦ (hXm r).sub aestronglyMeasurable_const
  have hZmi : ∀ i r, AEStronglyMeasurable (Z r) (ν i) := fun i r ↦
    (hXmi i r).sub aestronglyMeasurable_const
  have hYm : ∀ i r, AEStronglyMeasurable (Y i r) (ν i) := fun i r ↦
    (hXmi i r).sub aestronglyMeasurable_const
  have hY_int1 : ∀ i r, Integrable (Y i r) (ν i) := fun i r ↦ hint_of_bd (hYm i r) (hY_bd i r)
  have hY_int2 : ∀ i r s, Integrable (fun ω ↦ Y i r ω * Y i s ω) (ν i) := fun i r s ↦
    hint_of_bd ((hYm i r).mul (hYm i s)) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hY_bd i r ω) (hY_bd i s ω) (abs_nonneg _) (by positivity)
  have hY_int3 : ∀ i r s t, Integrable (fun ω ↦ Y i r ω * Y i s ω * Y i t ω) (ν i) :=
    fun i r s t ↦ hint_of_bd (((hYm i r).mul (hYm i s)).mul (hYm i t)) fun ω ↦ by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hY_bd i r ω) (hY_bd i s ω) (abs_nonneg _) (by positivity)
      exact mul_le_mul h1 (hY_bd i t ω) (abs_nonneg _) (by positivity)
  have hY_int4 : ∀ i, Integrable (fun ω ↦ Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω) (ν i) :=
    fun i ↦ hint_of_bd ((((hYm i 0).mul (hYm i 1)).mul (hYm i 2)).mul (hYm i 3)) fun ω ↦ by
      rw [abs_mul, abs_mul, abs_mul]
      have h1 := mul_le_mul (hY_bd i 0 ω) (hY_bd i 1 ω) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 (hY_bd i 2 ω) (abs_nonneg _) (by positivity)
      exact mul_le_mul h2 (hY_bd i 3 ω) (abs_nonneg _) (by positivity)
  -- Helper: `discCov p f g = ∑ i, p i * f i * g i - (∑ i, p i * f i) * (∑ i, p i * g i)`:
  have hdiscCov_eq : ∀ f g : I → ℝ,
      discCov p f g = (∑ i : I, p i * f i * g i) - discMean p f * discMean p g := by
    intro f g
    dsimp only [discCov, discMean]
    have hexp : ∀ i : I, p i * (f i - ∑ j, p j * f j) * (g i - ∑ j, p j * g j) =
        p i * f i * g i - (p i * f i) * (∑ j, p j * g j) -
        (∑ j, p j * f j) * (p i * g i) + p i * ((∑ j, p j * f j) * (∑ j, p j * g j)) :=
      fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  -- Helper: for centered `d r i = μc r i - discMean p (μc r)`:
  have hdiscCov_d : ∀ (f : I → ℝ) (r : Fin 4),
      discCov p f (μc r) = ∑ i : I, p i * f i * d r i := fun f r ↦ by
    rw [hdiscCov_eq f (μc r), ← hM_eq r]
    dsimp only [discMean, d]
    have hrew : (∑ i : I, p i * f i * (μc r i - M r)) =
        (∑ i : I, p i * f i * μc r i) - (∑ i : I, p i * f i) * M r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
  have hdiscCum3_d : ∀ (f : I → ℝ) (r s : Fin 4),
      discCum3 p f (μc r) (μc s) =
        (∑ i : I, p i * f i * d r i * d s i) -
          discMean p f * (∑ i : I, p i * d r i * d s i) := fun f r s ↦ by
    unfold discCum3
    simp_rw [← hM_eq r, ← hM_eq s]
    dsimp only [discMean, d]
    have hexp : ∀ i : I, p i * (f i - ∑ j, p j * f j) * (μc r i - M r) * (μc s i - M s) =
        p i * f i * (μc r i - M r) * (μc s i - M s) -
          (∑ j, p j * f j) * (p i * (μc r i - M r) * (μc s i - M s)) := fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- 1. Law of Total Covariance for ANY pair `(r, s)`:
  have hcov_tot : ∀ r s : Fin 4,
      probCov4D μ (X r) (X s) = (∑ i : I, p i * covc r s i) + (∑ i : I, p i * d r i * d s i) := by
    intro r s
    have hi_μ : Integrable (fun ω ↦ Z r ω * Z s ω) μ :=
      hint_of_bd ((hZm r).mul (hZm s)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hZ_bd r ω) (hZ_bd s ω) (abs_nonneg _) (by positivity)
    have hi_ν : ∀ i, Integrable (fun ω ↦ Z r ω * Z s ω) (ν i) := fun i ↦
      hint_of_bd ((hZmi i r).mul (hZmi i s)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hZ_bd r ω) (hZ_bd s ω) (abs_nonneg _) (by positivity)
    change (∫ ω, Z r ω * Z s ω ∂μ) = _
    rw [hdecomp _ hi_μ hi_ν]
    have hterm : ∀ i : I, (∫ ω, Z r ω * Z s ω ∂(ν i)) = covc r s i + d r i * d s i := by
      intro i
      have hpt : (fun ω ↦ Z r ω * Z s ω) =
          fun ω ↦ Y i r ω * Y i s ω + d s i * Y i r ω + d r i * Y i s ω + d r i * d s i := by
        funext ω; dsimp only [Z, Y, d]; ring
      rw [hpt,
        integral_add (iadd (iadd (hY_int2 i r s) ((hY_int1 i r).const_mul _))
          ((hY_int1 i s).const_mul _)) (integrable_const _),
        integral_add (iadd (hY_int2 i r s) ((hY_int1 i r).const_mul _)) ((hY_int1 i s).const_mul _),
        integral_add (hY_int2 i r s) ((hY_int1 i r).const_mul _),
        integral_const_mul, integral_const_mul, hY_zero i r, hY_zero i s,
        mul_zero, mul_zero, add_zero, add_zero, integral_const, probReal_univ, one_smul]
      rfl
    simp_rw [hterm, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcov01 : probCov4D μ (X 0) (X 1) =
      (∑ i : I, p i * covc 0 1 i) + discCov p (μc 0) (μc 1) := by
    rw [hcov_tot 0 1]
    congr 1
    dsimp only [discCov, d]; simp_rw [← hM_eq 0, ← hM_eq 1]
  -- 2. Exact 4-point raw-centered expectation expansion under `μ`:
  have h4_tot : (∫ ω, Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω ∂μ) =
      (∑ i : I, p i * ∫ ω, Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω ∂(ν i)) +
      (∑ i : I, p i * cum3c 0 1 2 i * d 3 i) + (∑ i : I, p i * cum3c 0 1 3 i * d 2 i) +
      (∑ i : I, p i * cum3c 0 2 3 i * d 1 i) + (∑ i : I, p i * cum3c 1 2 3 i * d 0 i) +
      (∑ i : I, p i * covc 0 1 i * d 2 i * d 3 i) + (∑ i : I, p i * covc 0 2 i * d 1 i * d 3 i) +
      (∑ i : I, p i * covc 0 3 i * d 1 i * d 2 i) + (∑ i : I, p i * covc 1 2 i * d 0 i * d 3 i) +
      (∑ i : I, p i * covc 1 3 i * d 0 i * d 2 i) + (∑ i : I, p i * covc 2 3 i * d 0 i * d 1 i) +
      (∑ i : I, p i * d 0 i * d 1 i * d 2 i * d 3 i) := by
    have hi_μ : Integrable (fun ω ↦ Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω) μ :=
      hint_of_bd ((((hZm 0).mul (hZm 1)).mul (hZm 2)).mul (hZm 3)) fun ω ↦ by
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul (hZ_bd 0 ω) (hZ_bd 1 ω) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (hZ_bd 2 ω) (abs_nonneg _) (by positivity)
        exact mul_le_mul h2 (hZ_bd 3 ω) (abs_nonneg _) (by positivity)
    have hi_ν : ∀ i, Integrable (fun ω ↦ Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω) (ν i) := fun i ↦
      hint_of_bd ((((hZmi i 0).mul (hZmi i 1)).mul (hZmi i 2)).mul (hZmi i 3)) fun ω ↦ by
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul (hZ_bd 0 ω) (hZ_bd 1 ω) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 (hZ_bd 2 ω) (abs_nonneg _) (by positivity)
        exact mul_le_mul h2 (hZ_bd 3 ω) (abs_nonneg _) (by positivity)
    rw [hdecomp _ hi_μ hi_ν]
    have hterm4 : ∀ i : I, (∫ ω, Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω ∂(ν i)) =
        (∫ ω, Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω ∂(ν i)) +
        cum3c 0 1 2 i * d 3 i + cum3c 0 1 3 i * d 2 i +
        cum3c 0 2 3 i * d 1 i + cum3c 1 2 3 i * d 0 i +
        covc 0 1 i * (d 2 i * d 3 i) + covc 0 2 i * (d 1 i * d 3 i) +
        covc 0 3 i * (d 1 i * d 2 i) + covc 1 2 i * (d 0 i * d 3 i) +
        covc 1 3 i * (d 0 i * d 2 i) + covc 2 3 i * (d 0 i * d 1 i) +
        d 0 i * d 1 i * d 2 i * d 3 i := by
      intro i
      -- Expand `(Y0 + d0)(Y1 + d1)(Y2 + d2)(Y3 + d3)` into 4 grouped integrable blocks!
      let g4 : Ω → ℝ := fun ω ↦ Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω
      let g3 : Ω → ℝ := fun ω ↦
        (Y i 0 ω * Y i 1 ω * Y i 2 ω) * d 3 i + (Y i 0 ω * Y i 1 ω * Y i 3 ω) * d 2 i +
        (Y i 0 ω * Y i 2 ω * Y i 3 ω) * d 1 i + (Y i 1 ω * Y i 2 ω * Y i 3 ω) * d 0 i
      let g2 : Ω → ℝ := fun ω ↦
        (Y i 0 ω * Y i 1 ω) * (d 2 i * d 3 i) + (Y i 0 ω * Y i 2 ω) * (d 1 i * d 3 i) +
        (Y i 0 ω * Y i 3 ω) * (d 1 i * d 2 i) + (Y i 1 ω * Y i 2 ω) * (d 0 i * d 3 i) +
        (Y i 1 ω * Y i 3 ω) * (d 0 i * d 2 i) + (Y i 2 ω * Y i 3 ω) * (d 0 i * d 1 i)
      let g1 : Ω → ℝ := fun ω ↦
        Y i 0 ω * (d 1 i * d 2 i * d 3 i) + Y i 1 ω * (d 0 i * d 2 i * d 3 i) +
        Y i 2 ω * (d 0 i * d 1 i * d 3 i) + Y i 3 ω * (d 0 i * d 1 i * d 2 i)
      let g0 : Ω → ℝ := fun _ ↦ d 0 i * d 1 i * d 2 i * d 3 i
      have ig4 : Integrable g4 (ν i) := hY_int4 i
      have ig3 : Integrable g3 (ν i) :=
        iadd (iadd (iadd ((hY_int3 i 0 1 2).mul_const _) ((hY_int3 i 0 1 3).mul_const _))
          ((hY_int3 i 0 2 3).mul_const _)) ((hY_int3 i 1 2 3).mul_const _)
      have ig2 : Integrable g2 (ν i) :=
        iadd (iadd (iadd (iadd (iadd ((hY_int2 i 0 1).mul_const _) ((hY_int2 i 0 2).mul_const _))
          ((hY_int2 i 0 3).mul_const _)) ((hY_int2 i 1 2).mul_const _))
          ((hY_int2 i 1 3).mul_const _)) ((hY_int2 i 2 3).mul_const _)
      have ig1 : Integrable g1 (ν i) :=
        iadd (iadd (iadd ((hY_int1 i 0).mul_const _) ((hY_int1 i 1).mul_const _))
          ((hY_int1 i 2).mul_const _)) ((hY_int1 i 3).mul_const _)
      have ig0 : Integrable g0 (ν i) := integrable_const _
      have hpt : (fun ω ↦ Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω) =
          fun ω ↦ (((g4 ω + g3 ω) + g2 ω) + g1 ω) + g0 ω := by
        funext ω; dsimp only [Z, Y, d, g4, g3, g2, g1, g0]; ring
      rw [hpt,
        integral_add (iadd (iadd (iadd ig4 ig3) ig2) ig1) ig0,
        integral_add (iadd (iadd ig4 ig3) ig2) ig1,
        integral_add (iadd ig4 ig3) ig2,
        integral_add ig4 ig3]
      have hg3 : (∫ ω, g3 ω ∂(ν i)) = cum3c 0 1 2 i * d 3 i + cum3c 0 1 3 i * d 2 i +
          cum3c 0 2 3 i * d 1 i + cum3c 1 2 3 i * d 0 i := by
        dsimp only [g3]
        rw [integral_add (iadd (iadd ((hY_int3 i 0 1 2).mul_const _)
              ((hY_int3 i 0 1 3).mul_const _))
            ((hY_int3 i 0 2 3).mul_const _)) ((hY_int3 i 1 2 3).mul_const _),
          integral_add (iadd ((hY_int3 i 0 1 2).mul_const _) ((hY_int3 i 0 1 3).mul_const _))
            ((hY_int3 i 0 2 3).mul_const _),
          integral_add ((hY_int3 i 0 1 2).mul_const _) ((hY_int3 i 0 1 3).mul_const _),
          integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
        rfl
      have hg2 : (∫ ω, g2 ω ∂(ν i)) =
          covc 0 1 i * (d 2 i * d 3 i) + covc 0 2 i * (d 1 i * d 3 i) +
          covc 0 3 i * (d 1 i * d 2 i) + covc 1 2 i * (d 0 i * d 3 i) +
          covc 1 3 i * (d 0 i * d 2 i) + covc 2 3 i * (d 0 i * d 1 i) := by
        dsimp only [g2]
        rw [integral_add (iadd (iadd (iadd (iadd ((hY_int2 i 0 1).mul_const _)
              ((hY_int2 i 0 2).mul_const _))
            ((hY_int2 i 0 3).mul_const _)) ((hY_int2 i 1 2).mul_const _))
            ((hY_int2 i 1 3).mul_const _)) ((hY_int2 i 2 3).mul_const _),
          integral_add (iadd (iadd (iadd ((hY_int2 i 0 1).mul_const _)
              ((hY_int2 i 0 2).mul_const _))
            ((hY_int2 i 0 3).mul_const _)) ((hY_int2 i 1 2).mul_const _))
            ((hY_int2 i 1 3).mul_const _),
          integral_add (iadd (iadd ((hY_int2 i 0 1).mul_const _) ((hY_int2 i 0 2).mul_const _))
            ((hY_int2 i 0 3).mul_const _)) ((hY_int2 i 1 2).mul_const _),
          integral_add (iadd ((hY_int2 i 0 1).mul_const _) ((hY_int2 i 0 2).mul_const _))
            ((hY_int2 i 0 3).mul_const _),
          integral_add ((hY_int2 i 0 1).mul_const _) ((hY_int2 i 0 2).mul_const _),
          integral_mul_const, integral_mul_const, integral_mul_const,
          integral_mul_const, integral_mul_const, integral_mul_const]
        rfl
      have hg1 : (∫ ω, g1 ω ∂(ν i)) = 0 := by
        dsimp only [g1]
        rw [integral_add (iadd (iadd ((hY_int1 i 0).mul_const _) ((hY_int1 i 1).mul_const _))
            ((hY_int1 i 2).mul_const _)) ((hY_int1 i 3).mul_const _),
          integral_add (iadd ((hY_int1 i 0).mul_const _) ((hY_int1 i 1).mul_const _))
            ((hY_int1 i 2).mul_const _),
          integral_add ((hY_int1 i 0).mul_const _) ((hY_int1 i 1).mul_const _),
          integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
          hY_zero i 0, hY_zero i 1, hY_zero i 2, hY_zero i 3]
        ring
      have hg0 : (∫ ω, g0 ω ∂(ν i)) = d 0 i * d 1 i * d 2 i * d 3 i := by
        dsimp only [g0]; rw [integral_const, probReal_univ, one_smul]
      rw [hg3, hg2, hg1, hg0]; dsimp only [g4]; ring
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm4 i]
    ring
  -- 3. Subtract the 3 global Wick pair products and match all 15 Brillinger terms identically!
  refine ⟨hcov01, ?_⟩
  have hlhs_cum4 : probCum4 μ X =
      (∫ ω, Z 0 ω * Z 1 ω * Z 2 ω * Z 3 ω ∂μ) -
      probCov4D μ (X 0) (X 1) * probCov4D μ (X 2) (X 3) -
      probCov4D μ (X 0) (X 2) * probCov4D μ (X 1) (X 3) -
      probCov4D μ (X 0) (X 3) * probCov4D μ (X 1) (X 2) := rfl
  rw [hlhs_cum4, h4_tot, hcov_tot 0 1, hcov_tot 2 3, hcov_tot 0 2, hcov_tot 1 3, hcov_tot 0 3,
    hcov_tot 1 2]
  have hcond4 : (∑ i : I, p i * probCum4 (ν i) X) =
      (∑ i : I, p i * ∫ ω, Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω ∂(ν i)) -
      (∑ i : I, p i * covc 0 1 i * covc 2 3 i) -
      (∑ i : I, p i * covc 0 2 i * covc 1 3 i) -
      (∑ i : I, p i * covc 0 3 i * covc 1 2 i) := by
    have hrew : ∀ i : I, p i * probCum4 (ν i) X =
        p i * (∫ ω, Y i 0 ω * Y i 1 ω * Y i 2 ω * Y i 3 ω ∂(ν i)) -
        p i * covc 0 1 i * covc 2 3 i - p i * covc 0 2 i * covc 1 3 i -
        p i * covc 0 3 i * covc 1 2 i := fun i ↦ by
      unfold probCum4; dsimp only [Y, covc, μc]; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
  have hdc4 : discCum4 p μc =
      (∑ i : I, p i * d 0 i * d 1 i * d 2 i * d 3 i) -
      (∑ i : I, p i * d 0 i * d 1 i) * (∑ i : I, p i * d 2 i * d 3 i) -
      (∑ i : I, p i * d 0 i * d 2 i) * (∑ i : I, p i * d 1 i * d 3 i) -
      (∑ i : I, p i * d 0 i * d 3 i) * (∑ i : I, p i * d 1 i * d 2 i) := by
    unfold discCum4 discCov
    dsimp only [d]; simp_rw [← hM_eq 0, ← hM_eq 1, ← hM_eq 2, ← hM_eq 3]
  rw [hcond4, hdc4,
    hdiscCov_d (cum3c 0 1 2) 3, hdiscCov_d (cum3c 0 1 3) 2,
    hdiscCov_d (cum3c 0 2 3) 1, hdiscCov_d (cum3c 1 2 3) 0,
    hdiscCov_eq (covc 0 1) (covc 2 3), hdiscCov_eq (covc 0 2) (covc 1 3),
    hdiscCov_eq (covc 0 3) (covc 1 2),
    hdiscCum3_d (covc 0 1) 2 3, hdiscCum3_d (covc 0 2) 1 3, hdiscCum3_d (covc 0 3) 1 2,
    hdiscCum3_d (covc 1 2) 0 3, hdiscCum3_d (covc 1 3) 0 2, hdiscCum3_d (covc 2 3) 0 1]
  dsimp only [discMean]
  ring

-- Elementary Cauchy-Schwarz helpers for `discCov`, `discCum3`, `discCum4`:
private lemma discVar_le_sq_const {I : Type*} [Fintype I] {p : I → ℝ}
    (_hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1) (f : I → ℝ) (c : ℝ) :
    (∑ i : I, p i * (f i - discMean p f) ^ 2) ≤ ∑ i : I, p i * (f i - c) ^ 2 := by
  have hid : (∑ i : I, p i * (f i - c) ^ 2) =
      (∑ i : I, p i * (f i - discMean p f) ^ 2) + (discMean p f - c) ^ 2 := by
    have hexp : ∀ i : I, p i * (f i - c) ^ 2 =
        p i * (f i - discMean p f) ^ 2 + 2 * (discMean p f - c) * (p i * (f i - discMean p f)) +
        p i * (discMean p f - c) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    have hzero : (∑ i : I, p i * (f i - discMean p f)) = 0 := by
      have h1 : (∑ i : I, p i * (f i - discMean p f)) =
          (∑ i : I, p i * f i) - (∑ i : I, p i) * discMean p f := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hp_sum, one_mul]; dsimp only [discMean]; ring
    rw [hzero, mul_zero, add_zero]
  nlinarith [sq_nonneg (discMean p f - c)]

private lemma abs_discCov_le_L2 {I : Type*} [Fintype I] {p : I → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    {f g : I → ℝ} {cf cg εf εg : ℝ} (hεf : 0 ≤ εf) (hεg : 0 ≤ εg)
    (hf : (∑ i : I, p i * (f i - cf) ^ 2) ≤ εf ^ 2)
    (hg : (∑ i : I, p i * (g i - cg) ^ 2) ≤ εg ^ 2) :
    |discCov p f g| ≤ εf * εg := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I ↦ Real.sqrt (p i) * (f i - discMean p f))
    (fun i : I ↦ Real.sqrt (p i) * (g i - discMean p g))
  have hlhs : (∑ i : I, (Real.sqrt (p i) * (f i - discMean p f)) *
      (Real.sqrt (p i) * (g i - discMean p g))) = discCov p f g := by
    dsimp only [discCov]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp_nn i)
    calc (Real.sqrt (p i) * (f i - discMean p f)) * (Real.sqrt (p i) * (g i - discMean p g))
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (f i - discMean p f) * (g i - discMean p g) := by
          ring
      _ = p i * (f i - discMean p f) * (g i - discMean p g) := by rw [hsq]
  have hr1 : (∑ i : I, (Real.sqrt (p i) * (f i - discMean p f)) ^ 2) =
      ∑ i : I, p i * (f i - discMean p f) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]
  have hr2 : (∑ i : I, (Real.sqrt (p i) * (g i - discMean p g)) ^ 2) =
      ∑ i : I, p i * (g i - discMean p g) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]
  rw [hlhs, hr1, hr2] at hcs
  have hf' := (discVar_le_sq_const hp_nn hp_sum f cf).trans hf
  have hg' := (discVar_le_sq_const hp_nn hp_sum g cg).trans hg
  have hsq_le : (discCov p f g) ^ 2 ≤ (εf * εg) ^ 2 := by
    calc (discCov p f g) ^ 2
        ≤ (∑ i : I, p i * (f i - discMean p f) ^ 2) * (∑ i : I, p i * (g i - discMean p g) ^ 2) :=
          hcs
      _ ≤ εf ^ 2 * εg ^ 2 := mul_le_mul hf' hg'
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (sq_nonneg _)) (sq_nonneg _)
      _ = (εf * εg) ^ 2 := by ring
  rw [← sq_abs] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hεf hεg)).mp hsq_le

private lemma disc_L2_le_of_L4 {I : Type*} [Fintype I] {p : I → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    {u : I → ℝ} {ε : ℝ} (_hε : 0 ≤ ε) (h4 : (∑ i : I, p i * (u i) ^ 4) ≤ ε ^ 4) :
    (∑ i : I, p i * (u i) ^ 2) ≤ ε ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I ↦ Real.sqrt (p i)) (fun i : I ↦ Real.sqrt (p i) * (u i) ^ 2)
  have hlhs : (∑ i : I, Real.sqrt (p i) * (Real.sqrt (p i) * (u i) ^ 2)) =
      ∑ i : I, p i * (u i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hp_nn i)]
  have hr1 : (∑ i : I, (Real.sqrt (p i)) ^ 2) = 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp_nn i), hp_sum]
  have hr2 : (∑ i : I, (Real.sqrt (p i) * (u i) ^ 2) ^ 2) = ∑ i : I, p i * (u i) ^ 4 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
  rw [hlhs, hr1, hr2, one_mul] at hcs
  have hsq : (∑ i : I, p i * (u i) ^ 2) ^ 2 ≤ (ε ^ 2) ^ 2 := by
    calc (∑ i : I, p i * (u i) ^ 2) ^ 2 ≤ ∑ i : I, p i * (u i) ^ 4 := hcs
      _ ≤ ε ^ 4 := h4
      _ = (ε ^ 2) ^ 2 := by ring
  exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) (sq_nonneg _))
    (sq_nonneg _)).mp hsq

private lemma disc_centered_L4_le {I : Type*} [Fintype I] {p : I → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    {f : I → ℝ} {c ε : ℝ} (hε : 0 ≤ ε) (h4 : (∑ i : I, p i * (f i - c) ^ 4) ≤ ε ^ 4) :
    (∑ i : I, p i * (f i - discMean p f) ^ 4) ≤ (2 * ε) ^ 4 := by
  have h2 := disc_L2_le_of_L4 hp_nn hp_sum hε h4
  have hmean_sq : (discMean p f - c) ^ 2 ≤ ε ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : I ↦ Real.sqrt (p i)) (fun i : I ↦ Real.sqrt (p i) * (f i - c))
    have hlhs : (∑ i : I, Real.sqrt (p i) * (Real.sqrt (p i) * (f i - c))) = discMean p f - c := by
      have h1 : (∑ i : I, Real.sqrt (p i) * (Real.sqrt (p i) * (f i - c))) =
          ∑ i : I, p i * (f i - c) := Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nn i)]
      rw [h1]
      have h2' : (∑ i : I, p i * (f i - c)) = (∑ i : I, p i * f i) - (∑ i : I, p i) * c := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2', hp_sum, one_mul]; rfl
    have hr1 : (∑ i : I, (Real.sqrt (p i)) ^ 2) = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp_nn i), hp_sum]
    have hr2 : (∑ i : I, (Real.sqrt (p i) * (f i - c)) ^ 2) = ∑ i : I, p i * (f i - c) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]
    rw [hlhs, hr1, hr2, one_mul] at hcs
    exact hcs.trans h2
  have hmean_4 : (discMean p f - c) ^ 4 ≤ ε ^ 4 := by
    have h := mul_le_mul hmean_sq hmean_sq (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hpt : ∀ i : I, (f i - discMean p f) ^ 4 ≤ 8 * ((f i - c) ^ 4 + (discMean p f - c) ^ 4) := by
    intro i
    set a := f i - c
    set b := discMean p f - c
    have hrew : f i - discMean p f = a - b := by dsimp only [a, b]; ring
    rw [hrew]
    nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a - b)]
  calc (∑ i : I, p i * (f i - discMean p f) ^ 4)
      ≤ ∑ i : I, p i * (8 * ((f i - c) ^ 4 + (discMean p f - c) ^ 4)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hp_nn i)
    _ = 8 * (∑ i : I, p i * (f i - c) ^ 4) + 8 * (∑ i : I, p i) * (discMean p f - c) ^ 4 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 8 * (∑ i : I, p i * (f i - c) ^ 4) + 8 * (discMean p f - c) ^ 4 := by rw [hp_sum, mul_one]
    _ ≤ 8 * ε ^ 4 + 8 * ε ^ 4 := by linarith
    _ = (2 * ε) ^ 4 := by ring

private lemma abs_discCum3_le_L2_L4 {I : Type*} [Fintype I] {p : I → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    {f g h : I → ℝ} {cf cg ch εf εg εh : ℝ} (hεf : 0 ≤ εf) (hεg : 0 ≤ εg) (hεh : 0 ≤ εh)
    (hf : (∑ i : I, p i * (f i - cf) ^ 2) ≤ εf ^ 2)
    (hg : (∑ i : I, p i * (g i - cg) ^ 4) ≤ εg ^ 4)
    (hh : (∑ i : I, p i * (h i - ch) ^ 4) ≤ εh ^ 4) :
    |discCum3 p f g h| ≤ 4 * εf * εg * εh := by
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : I ↦ Real.sqrt (p i) * (f i - discMean p f))
    (fun i : I ↦ Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h)))
  have hlhs1 : (∑ i : I, (Real.sqrt (p i) * (f i - discMean p f)) *
      (Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h)))) = discCum3 p f g h := by
    dsimp only [discCum3]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq := Real.mul_self_sqrt (hp_nn i)
    calc (Real.sqrt (p i) * (f i - discMean p f)) *
          (Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h)))
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (f i - discMean p f) *
            (g i - discMean p g) * (h i - discMean p h) := by ring
      _ = p i * (f i - discMean p f) * (g i - discMean p g) * (h i - discMean p h) := by rw [hsq]
  have hr1 : (∑ i : I, (Real.sqrt (p i) * (f i - discMean p f)) ^ 2) ≤ εf ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]]
    exact (discVar_le_sq_const hp_nn hp_sum f cf).trans hf
  have hr2 : (∑ i : I, (Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h))) ^ 2) ≤
      (4 * εg * εh) ^ 2 := by
    have heq : (∑ i : I, (Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h))) ^ 2) =
        ∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) *
          (Real.sqrt (p i) * (h i - discMean p h) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hp_nn i)]
        have hsq := Real.mul_self_sqrt (hp_nn i)
        calc p i * ((g i - discMean p g) * (h i - discMean p h)) ^ 2
            = (Real.sqrt (p i) * Real.sqrt (p i)) *
                ((g i - discMean p g) * (h i - discMean p h)) ^ 2 := by rw [hsq]
          _ = (Real.sqrt (p i) * (g i - discMean p g) ^ 2) *
                (Real.sqrt (p i) * (h i - discMean p h) ^ 2) := by ring
    rw [heq]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : I ↦ Real.sqrt (p i) * (g i - discMean p g) ^ 2)
      (fun i : I ↦ Real.sqrt (p i) * (h i - discMean p h) ^ 2)
    have h4g : (∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) ^ 2) ≤ (2 * εg) ^ 4 := by
      have hrw : (∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) ^ 2) =
          ∑ i : I, p i * (g i - discMean p g) ^ 4 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
      rw [hrw]
      exact disc_centered_L4_le hp_nn hp_sum hεg hg
    have h4h : (∑ i : I, (Real.sqrt (p i) * (h i - discMean p h) ^ 2) ^ 2) ≤ (2 * εh) ^ 4 := by
      have hrw : (∑ i : I, (Real.sqrt (p i) * (h i - discMean p h) ^ 2) ^ 2) =
          ∑ i : I, p i * (h i - discMean p h) ^ 4 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
      rw [hrw]
      exact disc_centered_L4_le hp_nn hp_sum hεh hh
    have hsq2 : (∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) *
        (Real.sqrt (p i) * (h i - discMean p h) ^ 2)) ^ 2 ≤ ((4 * εg * εh) ^ 2) ^ 2 := by
      calc _ ≤ (∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) ^ 2) *
            (∑ i : I, (Real.sqrt (p i) * (h i - discMean p h) ^ 2) ^ 2) := hcs2
        _ ≤ (2 * εg) ^ 4 * (2 * εh) ^ 4 := mul_le_mul h4g h4h
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = ((4 * εg * εh) ^ 2) ^ 2 := by ring
    have hnn_sum : 0 ≤ ∑ i : I, (Real.sqrt (p i) * (g i - discMean p g) ^ 2) *
        (Real.sqrt (p i) * (h i - discMean p h) ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    exact (sq_le_sq₀ hnn_sum (sq_nonneg _)).mp hsq2
  rw [hlhs1] at hcs1
  have hsq_fin : (discCum3 p f g h) ^ 2 ≤ (4 * εf * εg * εh) ^ 2 := by
    calc (discCum3 p f g h) ^ 2
        ≤ (∑ i : I, (Real.sqrt (p i) * (f i - discMean p f)) ^ 2) *
          (∑ i : I, (Real.sqrt (p i) * ((g i - discMean p g) * (h i - discMean p h))) ^ 2) := hcs1
      _ ≤ εf ^ 2 * (4 * εg * εh) ^ 2 := mul_le_mul hr1 hr2
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (4 * εf * εg * εh) ^ 2 := by ring
  rw [← sq_abs] at hsq_fin
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_fin

/-- **UBCA1b (`brillinger_Lp_boundary_stability_and_bimodal_foil`):**
    1. **`#395`-Compliant `L^4 / L^2` Brillinger Cross-Cumulant Stability (ZERO false sup-norm!):**
       Under the setup of `UBCA1a`, whenever conditional means are `L^4(p)`-close (`≤ ε₁`) to
       constants `m r`, conditional covariances are `L^2(p)`-close (`≤ ε₂`) to constants `c r s`,
       and conditional 3rd cumulants are `L^2(p)`-close (`≤ ε₃`) to constants `k₃ r s t`:
       - `|probCov4D μ (X 0) (X 1) - ∑ i, p i * probCov4D (ν i) (X 0) (X 1)| ≤ ε₁ ^ 2`;
       - `|probCum4 μ X - ∑ i, p i * probCum4 (ν i) X| ≤
            4 * ε₃ * ε₁ + 3 * ε₂ ^ 2 + 24 * ε₂ * ε₁ ^ 2 + 19 * ε₁ ^ 4`;
    2. **Sharp `50/50` Mixture Bimodality Foil:** On `I = Fin 2`, `p = ![1/2, 1/2]`,
       `μ = ![a, -a]`, `discCum4 p (fun _ ↦ μ) = -2 * a ^ 4` (strictly negative for `a ≠ 0`!). -/
theorem brillinger_Lp_boundary_stability_and_bimodal_foil {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : I → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : I, p i = 1)
    (ν : I → Measure Ω) [∀ i : I, IsProbabilityMeasure (ν i)]
    (hdecomp : ∀ f : Ω → ℝ, Integrable f μ → (∀ i : I, Integrable f (ν i)) →
      (∫ ω, f ω ∂μ) = ∑ i : I, p i * ∫ ω, f ω ∂(ν i))
    {X : Fin 4 → Ω → ℝ} {B : ℝ}
    (hXm : ∀ r : Fin 4, AEStronglyMeasurable (X r) μ)
    (hXmi : ∀ (i : I) (r : Fin 4), AEStronglyMeasurable (X r) (ν i))
    (hXbd : ∀ (r : Fin 4) (ω : Ω), |X r ω| ≤ B)
    {m : Fin 4 → ℝ} {c : Fin 4 → Fin 4 → ℝ} {k₃ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    {ε₁ ε₂ ε₃ : ℝ} (hε1 : 0 ≤ ε₁) (hε2 : 0 ≤ ε₂) (hε3 : 0 ≤ ε₃)
    (hL4_m : ∀ r : Fin 4, (∑ i : I, p i * ((∫ ω, X r ω ∂(ν i)) - m r) ^ 4) ≤ ε₁ ^ 4)
    (hL2_c : ∀ r s : Fin 4, (∑ i : I, p i * (probCov4D (ν i) (X r) (X s) - c r s) ^ 2) ≤ ε₂ ^ 2)
    (hL2_k3 : ∀ r s t : Fin 4,
      (∑ i : I, p i * (probCum3 (ν i) (X r) (X s) (X t) - k₃ r s t) ^ 2) ≤ ε₃ ^ 2) :
    |probCov4D μ (X 0) (X 1) - ∑ i : I, p i * probCov4D (ν i) (X 0) (X 1)| ≤ ε₁ ^ 2 ∧
    |probCum4 μ X - ∑ i : I, p i * probCum4 (ν i) X| ≤
      4 * ε₃ * ε₁ + 3 * ε₂ ^ 2 + 24 * ε₂ * ε₁ ^ 2 + 19 * ε₁ ^ 4 ∧
    (∀ a : ℝ, discCum4 (I := Fin 2) ![1 / 2, 1 / 2] (fun _ ↦ ![a, -a]) = -2 * a ^ 4) := by
  let μc : Fin 4 → I → ℝ := fun r i ↦ ∫ ω, X r ω ∂(ν i)
  let covc : Fin 4 → Fin 4 → I → ℝ := fun r s i ↦ probCov4D (ν i) (X r) (X s)
  let cum3c : Fin 4 → Fin 4 → Fin 4 → I → ℝ := fun r s t i ↦ probCum3 (ν i) (X r) (X s) (X t)
  obtain ⟨hbr2, hbr4⟩ := brillinger_law_of_total_cumulant2_and_cumulant4 μ p hp_sum ν hdecomp
    hXm hXmi hXbd
  have hL2_m : ∀ r : Fin 4, (∑ i : I, p i * (μc r i - m r) ^ 2) ≤ ε₁ ^ 2 := fun r ↦
    disc_L2_le_of_L4 hp_nn hp_sum hε1 (hL4_m r)
  have hcov_m : ∀ r s : Fin 4, |discCov p (μc r) (μc s)| ≤ ε₁ ^ 2 := fun r s ↦ by
    simpa [sq] using abs_discCov_le_L2 hp_nn hp_sum hε1 hε1 (hL2_m r) (hL2_m s)
  have hcov_k3m : ∀ r s t u : Fin 4, |discCov p (cum3c r s t) (μc u)| ≤ ε₃ * ε₁ :=
    fun r s t u ↦ abs_discCov_le_L2 hp_nn hp_sum hε3 hε1 (hL2_k3 r s t) (hL2_m u)
  have hcov_cc : ∀ a b c' d' : Fin 4, |discCov p (covc a b) (covc c' d')| ≤ ε₂ ^ 2 :=
    fun a b c' d' ↦ by
      simpa [sq] using abs_discCov_le_L2 hp_nn hp_sum hε2 hε2 (hL2_c a b) (hL2_c c' d')
  have hcum3_cmm : ∀ a b c' d' : Fin 4,
      |discCum3 p (covc a b) (μc c') (μc d')| ≤ 4 * ε₂ * ε₁ ^ 2 := fun a b c' d' ↦ by
    have h := abs_discCum3_le_L2_L4 hp_nn hp_sum hε2 hε1 hε1 (hL2_c a b) (hL4_m c') (hL4_m d')
    linarith [show 4 * ε₂ * ε₁ * ε₁ = 4 * ε₂ * ε₁ ^ 2 by ring]
  -- Bound `|discCum4 p μc| ≤ 19 * ε₁ ^ 4`:
  have hcum4_m : |discCum4 p μc| ≤ 19 * ε₁ ^ 4 := by
    have h4raw : |∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
        (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))| ≤ 16 * ε₁ ^ 4 := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : I ↦ Real.sqrt (p i) *
          ((μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1))))
        (fun i : I ↦ Real.sqrt (p i) *
          ((μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))))
      have hpair4 : ∀ a b : Fin 4,
          (∑ i : I, (Real.sqrt (p i) *
            ((μc a i - discMean p (μc a)) * (μc b i - discMean p (μc b)))) ^ 2) ≤ (2 * ε₁) ^ 4 := by
        intro a b
        have heq : (∑ i : I, (Real.sqrt (p i) *
              ((μc a i - discMean p (μc a)) * (μc b i - discMean p (μc b)))) ^ 2) =
            ∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) *
              (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_pow, Real.sq_sqrt (hp_nn i)]
            have hsq := Real.mul_self_sqrt (hp_nn i)
            calc p i * ((μc a i - discMean p (μc a)) * (μc b i - discMean p (μc b))) ^ 2
                = (Real.sqrt (p i) * Real.sqrt (p i)) *
                    ((μc a i - discMean p (μc a)) * (μc b i - discMean p (μc b))) ^ 2 := by
                  rw [hsq]
              _ = (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) *
                    (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) := by ring
        rw [heq]
        have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : I ↦ Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2)
          (fun i : I ↦ Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2)
        have ha4 : (∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) ^ 2) ≤
            (2 * ε₁) ^ 4 := by
          have hrw : (∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) ^ 2) =
              ∑ i : I, p i * (μc a i - discMean p (μc a)) ^ 4 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
          rw [hrw]
          exact disc_centered_L4_le hp_nn hp_sum hε1 (hL4_m a)
        have hb4 : (∑ i : I, (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) ^ 2) ≤
            (2 * ε₁) ^ 4 := by
          have hrw : (∑ i : I, (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) ^ 2) =
              ∑ i : I, p i * (μc b i - discMean p (μc b)) ^ 4 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
          rw [hrw]
          exact disc_centered_L4_le hp_nn hp_sum hε1 (hL4_m b)
        have hsq2 : (∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) *
            (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2)) ^ 2 ≤ ((2 * ε₁) ^ 4) ^ 2 := by
          calc _ ≤ (∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) ^ 2) *
                (∑ i : I, (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) ^ 2) := hcs2
            _ ≤ (2 * ε₁) ^ 4 * (2 * ε₁) ^ 4 := mul_le_mul ha4 hb4
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            _ = ((2 * ε₁) ^ 4) ^ 2 := by ring
        have hnn : 0 ≤ ∑ i : I, (Real.sqrt (p i) * (μc a i - discMean p (μc a)) ^ 2) *
            (Real.sqrt (p i) * (μc b i - discMean p (μc b)) ^ 2) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        exact (sq_le_sq₀ hnn (by positivity)).mp hsq2
      have hlhs : (∑ i : I, (Real.sqrt (p i) *
            ((μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)))) *
          (Real.sqrt (p i) *
            ((μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))))) =
          ∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
            (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hsq := Real.mul_self_sqrt (hp_nn i)
          calc (Real.sqrt (p i) * ((μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)))) *
                (Real.sqrt (p i) * ((μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))))
              = (Real.sqrt (p i) * Real.sqrt (p i)) * (μc 0 i - discMean p (μc 0)) *
                  (μc 1 i - discMean p (μc 1)) * (μc 2 i - discMean p (μc 2)) *
                  (μc 3 i - discMean p (μc 3)) := by ring
            _ = p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
                  (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3)) := by rw [hsq]
      rw [hlhs] at hcs1
      have hsq : (∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
          (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))) ^ 2 ≤ (16 * ε₁ ^ 4) ^ 2 := by
        calc _ ≤ (2 * ε₁) ^ 4 * (2 * ε₁) ^ 4 := hcs1.trans (mul_le_mul (hpair4 0 1) (hpair4 2 3)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          _ = (16 * ε₁ ^ 4) ^ 2 := by ring
      rw [← sq_abs] at hsq
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
    unfold discCum4
    have hp1 : |discCov p (μc 0) (μc 1) * discCov p (μc 2) (μc 3)| ≤ ε₁ ^ 4 := by
      rw [abs_mul]; nlinarith [mul_le_mul (hcov_m 0 1) (hcov_m 2 3) (abs_nonneg _) (sq_nonneg _)]
    have hp2 : |discCov p (μc 0) (μc 2) * discCov p (μc 1) (μc 3)| ≤ ε₁ ^ 4 := by
      rw [abs_mul]; nlinarith [mul_le_mul (hcov_m 0 2) (hcov_m 1 3) (abs_nonneg _) (sq_nonneg _)]
    have hp3 : |discCov p (μc 0) (μc 3) * discCov p (μc 1) (μc 2)| ≤ ε₁ ^ 4 := by
      rw [abs_mul]; nlinarith [mul_le_mul (hcov_m 0 3) (hcov_m 1 2) (abs_nonneg _) (sq_nonneg _)]
    have t1 := abs_sub
      ((∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
          (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))) -
        discCov p (μc 0) (μc 1) * discCov p (μc 2) (μc 3) -
        discCov p (μc 0) (μc 2) * discCov p (μc 1) (μc 3))
      (discCov p (μc 0) (μc 3) * discCov p (μc 1) (μc 2))
    have t2 := abs_sub
      ((∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
          (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3))) -
        discCov p (μc 0) (μc 1) * discCov p (μc 2) (μc 3))
      (discCov p (μc 0) (μc 2) * discCov p (μc 1) (μc 3))
    have t3 := abs_sub
      (∑ i : I, p i * (μc 0 i - discMean p (μc 0)) * (μc 1 i - discMean p (μc 1)) *
          (μc 2 i - discMean p (μc 2)) * (μc 3 i - discMean p (μc 3)))
      (discCov p (μc 0) (μc 1) * discCov p (μc 2) (μc 3))
    linarith
  refine ⟨?_, ?_, fun a ↦ ?_⟩
  · have hsub : probCov4D μ (X 0) (X 1) - ∑ i : I, p i * probCov4D (ν i) (X 0) (X 1) =
        discCov p (μc 0) (μc 1) := by dsimp only [covc] at hbr2; linarith
    rw [hsub]; exact hcov_m 0 1
  · have hsub : probCum4 μ X - ∑ i : I, p i * probCum4 (ν i) X =
        (discCov p (cum3c 0 1 2) (μc 3) + discCov p (cum3c 0 1 3) (μc 2) +
          discCov p (cum3c 0 2 3) (μc 1) + discCov p (cum3c 1 2 3) (μc 0)) +
        (discCov p (covc 0 1) (covc 2 3) + discCov p (covc 0 2) (covc 1 3) +
          discCov p (covc 0 3) (covc 1 2)) +
        (discCum3 p (covc 0 1) (μc 2) (μc 3) + discCum3 p (covc 0 2) (μc 1) (μc 3) +
          discCum3 p (covc 0 3) (μc 1) (μc 2) + discCum3 p (covc 1 2) (μc 0) (μc 3) +
          discCum3 p (covc 1 3) (μc 0) (μc 2) + discCum3 p (covc 2 3) (μc 0) (μc 1)) +
        discCum4 p μc := by linarith
    rw [hsub]
    have habs_add4 : ∀ a1 a2 a3 a4 : ℝ, |a1 + a2 + a3 + a4| ≤ |a1| + |a2| + |a3| + |a4| :=
      fun a1 a2 a3 a4 ↦ by
        have h1 := abs_add_le (a1 + a2 + a3) a4
        have h2 := abs_add_le (a1 + a2) a3
        have h3 := abs_add_le a1 a2
        linarith
    have habs_add3 : ∀ a1 a2 a3 : ℝ, |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| :=
      fun a1 a2 a3 ↦ by
        have h1 := abs_add_le (a1 + a2) a3
        have h2 := abs_add_le a1 a2
        linarith
    have habs_add6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        |a1 + a2 + a3 + a4 + a5 + a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| :=
      fun a1 a2 a3 a4 a5 a6 ↦ by
        have h1 := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
        have h2 := abs_add_le (a1 + a2 + a3 + a4) a5
        have h3 := habs_add4 a1 a2 a3 a4
        linarith
    set S1 := discCov p (cum3c 0 1 2) (μc 3) + discCov p (cum3c 0 1 3) (μc 2) +
      discCov p (cum3c 0 2 3) (μc 1) + discCov p (cum3c 1 2 3) (μc 0)
    set S2 := discCov p (covc 0 1) (covc 2 3) + discCov p (covc 0 2) (covc 1 3) +
      discCov p (covc 0 3) (covc 1 2)
    set S3 := discCum3 p (covc 0 1) (μc 2) (μc 3) + discCum3 p (covc 0 2) (μc 1) (μc 3) +
      discCum3 p (covc 0 3) (μc 1) (μc 2) + discCum3 p (covc 1 2) (μc 0) (μc 3) +
      discCum3 p (covc 1 3) (μc 0) (μc 2) + discCum3 p (covc 2 3) (μc 0) (μc 1)
    have hb1 : |S1| ≤ 4 * ε₃ * ε₁ := (habs_add4 _ _ _ _).trans (by
      linarith [hcov_k3m 0 1 2 3, hcov_k3m 0 1 3 2, hcov_k3m 0 2 3 1, hcov_k3m 1 2 3 0])
    have hb2 : |S2| ≤ 3 * ε₂ ^ 2 := (habs_add3 _ _ _).trans (by
      linarith [hcov_cc 0 1 2 3, hcov_cc 0 2 1 3, hcov_cc 0 3 1 2])
    have hb3 : |S3| ≤ 24 * ε₂ * ε₁ ^ 2 := (habs_add6 _ _ _ _ _ _).trans (by
      linarith [hcum3_cmm 0 1 2 3, hcum3_cmm 0 2 1 3, hcum3_cmm 0 3 1 2,
        hcum3_cmm 1 2 0 3, hcum3_cmm 1 3 0 2, hcum3_cmm 2 3 0 1])
    have hall := habs_add4 S1 S2 S3 (discCum4 p μc)
    linarith
  · unfold discCum4 discCov discMean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end BrillingerTotalCumulants

/-! ## Part 2 (`UBCA2`): Direct `ymExpect4D` Good-Event Excision for `hLat_af` & `hUrsell4_lb` -/

section GoodEventExcision4D

/-- Conditional Wilson expectation `E[f | E]` on a measurable event `E ⊆ Link4D N → G`. -/
def condExpect4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (f : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (Set.indicator E f) / ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))

/-- Conditional two-point site covariance `Cov(φ x₀, φ x₁ | E)` under `condExpect4D`. -/
def condSiteCov4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ) (x₀ x₁ : Site4D N) : ℝ :=
  condExpect4D G s β N E fun U ↦
    (φ x₀ U - condExpect4D G s β N E (φ x₀)) * (φ x₁ U - condExpect4D G s β N E (φ x₁))

/-- Conditional four-point connected Ursell cumulant `κ₄(φ(σ 0), ..., φ(σ 3) | E)`. -/
def condSiteCumulant4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N) : ℝ :=
  condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, (φ (σ i) U - condExpect4D G s β N E (φ (σ i)))) -
    condSiteCov4D G s β N E φ (σ 0) (σ 1) * condSiteCov4D G s β N E φ (σ 2) (σ 3) -
    condSiteCov4D G s β N E φ (σ 0) (σ 2) * condSiteCov4D G s β N E φ (σ 1) (σ 3) -
    condSiteCov4D G s β N E φ (σ 0) (σ 3) * condSiteCov4D G s β N E φ (σ 1) (σ 2)

private lemma ymExpect4D_indicator_excision_core
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    {f : (Link4D N → G) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ U, |f U| ≤ M) :
    let p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
    let P_E := ymExpect4D G s β N (Set.indicator E (fun _ ↦ (1 : ℝ)))
    0 ≤ p_bad ∧ 1 / 2 ≤ P_E ∧ P_E + p_bad = 1 ∧
    |ymExpect4D G s β N f| ≤ M ∧
    |condExpect4D G s β N E f| ≤ M ∧
    |ymExpect4D G s β N f - condExpect4D G s β N E f| ≤ 4 * M * p_bad := by
  intro p_bad P_E
  set μ := linkHaar4D G N
  set Z := wilsonPartition4D G s β N
  have hZ_pos : 0 < Z := wilsonPartition4D_pos G hs β N
  have hB_cont : Continuous (wilsonBoltzmann4D s β (N := N)) := continuous_wilsonBoltzmann4D G hs β
  have hB_nn : ∀ U : Link4D N → G, 0 ≤ wilsonBoltzmann4D s β U := fun U ↦ (Real.exp_pos _).le
  have h1_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) μ :=
    (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * f U) μ :=
    (hB_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_mul : ∀ (A : Set (Link4D N → G)) (g : (Link4D N → G) → ℝ),
      (fun U ↦ wilsonBoltzmann4D s β U * Set.indicator A g U) =
        Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * g U) := fun A g ↦ by
    funext U; by_cases hU : U ∈ A <;> simp [hU]
  have hsplit_any : ∀ (g : (Link4D N → G) → ℝ), Continuous g →
      ymExpect4D G s β N g =
        ymExpect4D G s β N (Set.indicator E g) + ymExpect4D G s β N (Set.indicator Eᶜ g) := by
    intro g hg
    have hg_int : Integrable (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * g U) μ :=
      (hB_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [← add_div, hind_mul E g, hind_mul Eᶜ g,
      ← integral_add (hg_int.indicator hE) (hg_int.indicator hE.compl)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hsum1 : P_E + p_bad = 1 := by
    have h1 := hsplit_any (fun _ ↦ (1 : ℝ)) continuous_const
    have hconst1 : ymExpect4D G s β N (fun _ ↦ (1 : ℝ)) = 1 := by
      unfold ymExpect4D; simp only [mul_one]; exact div_self hZ_pos.ne'
    linarith
  have hp_nn : 0 ≤ p_bad := by
    dsimp only [p_bad]; unfold ymExpect4D
    refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
    rw [congrFun (hind_mul Eᶜ (fun _ ↦ (1 : ℝ))) U]
    exact Set.indicator_nonneg (fun V _ ↦ by rw [mul_one]; exact hB_nn V) U
  have hPE_ge : 1 / 2 ≤ P_E := by linarith
  have hPE_pos : 0 < P_E := by linarith
  have hbd_ind : ∀ (A : Set (Link4D N → G)), MeasurableSet A →
      |ymExpect4D G s β N (Set.indicator A f)| ≤
        M * ymExpect4D G s β N (Set.indicator A (fun _ ↦ (1 : ℝ))) := by
    intro A hA
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc, hind_mul A f, hind_mul A (fun _ ↦ (1 : ℝ))]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    calc |∫ U, Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U ∂μ|
        ≤ ∫ U, |Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * f U) U| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, M * Set.indicator A (fun U ↦ wilsonBoltzmann4D s β U * (1 : ℝ)) U ∂μ := by
          refine integral_mono (hf_int.indicator hA).abs ((h1_int.indicator hA).const_mul M)
            fun U ↦ ?_
          by_cases hU : U ∈ A
          · simp only [Set.indicator_of_mem hU, abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
          · simp [hU]
  have hbd_full : |ymExpect4D G s β N f| ≤ M := by
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D s β U * f U ∂μ|
        ≤ ∫ U, |wilsonBoltzmann4D s β U * f U| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ U, M * (wilsonBoltzmann4D s β U * (1 : ℝ)) ∂μ :=
          integral_mono hf_int.abs (h1_int.const_mul M) fun U ↦ by
            rw [abs_mul, abs_of_nonneg (hB_nn U), mul_one]
            calc wilsonBoltzmann4D s β U * |f U| ≤ wilsonBoltzmann4D s β U * M :=
                  mul_le_mul_of_nonneg_left (hf_bd U) (hB_nn U)
              _ = M * wilsonBoltzmann4D s β U := mul_comm _ _
      _ = M * Z := by rw [integral_const_mul]; simp only [mul_one]; rfl
  have hbd_cond : |condExpect4D G s β N E f| ≤ M := by
    dsimp only [condExpect4D]
    rw [abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
    exact hbd_ind E hE
  have hdiff : |ymExpect4D G s β N f - condExpect4D G s β N E f| ≤ 4 * M * p_bad := by
    have hsplit_f := hsplit_any f hf_cont
    have hrew : ymExpect4D G s β N f - condExpect4D G s β N E f =
        (ymExpect4D G s β N (Set.indicator Eᶜ f) - p_bad * ymExpect4D G s β N f) / P_E := by
      change ymExpect4D G s β N f - ymExpect4D G s β N (Set.indicator E f) / P_E = _
      have hm1 : ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad =
          ymExpect4D G s β N f := by
        calc ymExpect4D G s β N f * P_E + ymExpect4D G s β N f * p_bad
            = ymExpect4D G s β N f * (P_E + p_bad) := by ring
          _ = ymExpect4D G s β N f := by rw [hsum1, mul_one]
      field_simp [hPE_pos.ne']
      linarith [hm1, hsplit_f]
    rw [hrew, abs_div, abs_of_pos hPE_pos, div_le_iff₀ hPE_pos]
    have htri := abs_sub (ymExpect4D G s β N (Set.indicator Eᶜ f)) (p_bad * ymExpect4D G s β N f)
    have h1 := hbd_ind Eᶜ hE.compl
    have h2 : |p_bad * ymExpect4D G s β N f| ≤ M * p_bad := by
      rw [abs_mul, abs_of_nonneg hp_nn]
      nlinarith [mul_le_mul_of_nonneg_left hbd_full hp_nn]
    nlinarith [mul_nonneg hM hp_nn]
  exact ⟨hp_nn, hPE_ge, hsum1, hbd_full, hbd_cond, hdiff⟩

/-- **UBCA2a (`ymExpect4D_goodEvent_excision_cov2_and_cumulant4`):**
    **Direct `ymExpect4D` / `linkHaar4D` Good-Event Excision for BOTH `siteCorr 2` (`hLat_af`) AND
    `connSiteCumulant4` (`hUrsell4_lb`):**
    For EVERY compact topological group `G`, continuous `s`, `β`, torus `N`, translation-covariant
    bounded continuous site field `φ` (`|φ x U| ≤ 1`, including `plaqCubeCellField s`), and
    measurable good event `E` with
    `p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ 1)) ≤ 1/2`:
    1. `|ymExpect4D G s β N (fun U ↦ centred s β N φ x₀ U * centred s β N φ x₁ U) -
         condSiteCov4D G s β N E φ x₀ x₁| ≤ 24 * p_bad`;
    2. `|connSiteCumulant4 G s β N φ σ - condSiteCumulant4D G s β N E φ σ| ≤ 768 * p_bad`. -/
theorem ymExpect4D_goodEvent_excision_cov2_and_cumulant4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hφ_cont : ∀ x : Site4D N, Continuous (φ x))
    (hφ_cov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hφ_bd : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ 1)
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (hp_half : ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2)
    (x₀ x₁ : Site4D N) (σ : Fin 4 → Site4D N) :
    let p_bad := ymExpect4D G s β N (Set.indicator Eᶜ (fun _ ↦ (1 : ℝ)))
    |ymExpect4D G s β N (fun U ↦ centred s β N φ x₀ U * centred s β N φ x₁ U) -
      condSiteCov4D G s β N E φ x₀ x₁| ≤ 24 * p_bad ∧
    |connSiteCumulant4 G s β N φ σ - condSiteCumulant4D G s β N E φ σ| ≤ 768 * p_bad := by
  intro p_bad
  have hbase := ymExpect4D_indicator_excision_core hs β N hE hp_half (hφ_cont 0) zero_le_one
    (hφ_bd 0)
  have hp_nn : 0 ≤ p_bad := hbase.1
  -- Mean equality `ymExpect4D (φ x) = fieldMean s β N φ`:
  have hmean_eq : ∀ x : Site4D N, ymExpect4D G s β N (φ x) = fieldMean s β N φ := fun x ↦ by
    have hz := ymExpect4D_centred_eq_zero hs β N hφ_cont hφ_cov x
    unfold centred at hz
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hφ_cont x) continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N] at hz
    linarith
  let μE : Site4D N → ℝ := fun x ↦ condExpect4D G s β N E (φ x)
  let Y : Site4D N → (Link4D N → G) → ℝ := fun x U ↦ φ x U - μE x
  let a : Site4D N → ℝ := fun x ↦ fieldMean s β N φ - μE x
  have hY_cont : ∀ x, Continuous (Y x) := fun x ↦ (hφ_cont x).sub continuous_const
  have hμE_bd : ∀ x, |μE x| ≤ 1 := fun x ↦
    (ymExpect4D_indicator_excision_core hs β N hE hp_half (hφ_cont x) zero_le_one
      (hφ_bd x)).2.2.2.2.1
  have ha_bd : ∀ x, |a x| ≤ 4 * p_bad := fun x ↦ by
    dsimp only [a, μE]
    rw [← hmean_eq x]
    simpa using (ymExpect4D_indicator_excision_core hs β N hE hp_half (hφ_cont x) zero_le_one
      (hφ_bd x)).2.2.2.2.2
  have hY_bd : ∀ x U, |Y x U| ≤ 2 := fun x U ↦ by
    dsimp only [Y]
    calc |φ x U - μE x| ≤ |φ x U| + |μE x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφ_bd x U) (hμE_bd x)
      _ = 2 := by norm_num
  have hcent_eq : ∀ x U, centred s β N φ x U = Y x U - a x := fun x U ↦ by
    unfold centred; dsimp only [Y, a]; ring
  have hcent_bd : ∀ x U, |centred s β N φ x U| ≤ 2 := fun x U ↦ by
    unfold centred
    have hm := (ymExpect4D_indicator_excision_core hs β N hE hp_half (hφ_cont 0) zero_le_one
      (hφ_bd 0)).2.2.2.1
    calc |φ x U - fieldMean s β N φ| ≤ |φ x U| + |fieldMean s β N φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hφ_bd x U) hm
      _ = 2 := by norm_num
  have csub : ∀ {f g : (Link4D N → G) → ℝ},
      Continuous f → Continuous g → Continuous (fun U ↦ f U - g U) := fun hf hg ↦ hf.sub hg
  have cmul : ∀ {f g : (Link4D N → G) → ℝ},
      Continuous f → Continuous g → Continuous (fun U ↦ f U * g U) := fun hf hg ↦ hf.mul hg
  have hcov_pair : ∀ y₀ y₁ : Site4D N,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) -
        condSiteCov4D G s β N E φ y₀ y₁| ≤ 24 * p_bad := by
    intro y₀ y₁
    -- Shift identity: `E[(Y₀ - a₀)(Y₁ - a₁)] = E[Y₀ Y₁] - a₀ a₁` (since `E[Y₀] = a₀, E[Y₁] = a₁`)!
    have hEY : ∀ y : Site4D N, ymExpect4D G s β N (Y y) = a y := fun y ↦ by
      dsimp only [Y, a]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hφ_cont y) continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, hmean_eq y]
    have hshift : ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) =
        ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - a y₀ * a y₁ := by
      have hpt : (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U) =
          fun U ↦ (Y y₀ U * Y y₁ U - a y₁ * Y y₀ U) - (a y₀ * Y y₁ U - a y₀ * a y₁) := by
        funext U; rw [hcent_eq y₀ U, hcent_eq y₁ U]; ring
      rw [hpt,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (csub (cmul (hY_cont y₀) (hY_cont y₁)) (cmul continuous_const (hY_cont y₀)))
          (csub (cmul continuous_const (hY_cont y₁)) continuous_const),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (cmul (hY_cont y₀) (hY_cont y₁)) (cmul continuous_const (hY_cont y₀)),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
          (cmul continuous_const (hY_cont y₁)) continuous_const,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N _ _,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N _ _,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
        hEY y₀, hEY y₁]
      ring
    have hexc : |ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) -
        condExpect4D G s β N E (fun U ↦ Y y₀ U * Y y₁ U)| ≤ 4 * 4 * p_bad :=
      (ymExpect4D_indicator_excision_core hs β N hE hp_half
        (cmul (hY_cont y₀) (hY_cont y₁)) (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
          rw [abs_mul]; have := mul_le_mul (hY_bd y₀ U) (hY_bd y₁ U) (abs_nonneg _) (by norm_num)
          linarith)).2.2.2.2.2
    have haa : |a y₀ * a y₁| ≤ 8 * p_bad := by
      rw [abs_mul]
      have h := mul_le_mul (ha_bd y₀) (ha_bd y₁) (abs_nonneg _) (by positivity)
      nlinarith
    rw [hshift]
    have hrew : (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - a y₀ * a y₁) -
        condSiteCov4D G s β N E φ y₀ y₁ =
        (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - condSiteCov4D G s β N E φ y₀ y₁) -
        a y₀ * a y₁ := by ring
    rw [hrew]
    have htri := abs_sub
      (ymExpect4D G s β N (fun U ↦ Y y₀ U * Y y₁ U) - condSiteCov4D G s β N E φ y₀ y₁) (a y₀ * a y₁)
    change _ ≤ 24 * p_bad
    have hcond_eq : condSiteCov4D G s β N E φ y₀ y₁ =
        condExpect4D G s β N E (fun U ↦ Y y₀ U * Y y₁ U) := rfl
    rw [hcond_eq] at htri ⊢
    linarith
  have hcov_bd : ∀ y₀ y₁ : Site4D N,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ y₀ U * centred s β N φ y₁ U)| ≤ 4 ∧
      |condSiteCov4D G s β N E φ y₀ y₁| ≤ 4 := fun y₀ y₁ ↦
    ⟨(ymExpect4D_indicator_excision_core hs β N hE hp_half
      (cmul (csub (hφ_cont y₀) continuous_const) (csub (hφ_cont y₁) continuous_const))
      (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
        change |centred s β N φ y₀ U * centred s β N φ y₁ U| ≤ 4
        rw [abs_mul]
        have := mul_le_mul (hcent_bd y₀ U) (hcent_bd y₁ U) (abs_nonneg _) (by norm_num)
        linarith)).2.2.2.1,
     (ymExpect4D_indicator_excision_core hs β N hE hp_half
      (cmul (hY_cont y₀) (hY_cont y₁)) (by norm_num : (0 : ℝ) ≤ 4) (fun U ↦ by
        rw [abs_mul]; have := mul_le_mul (hY_bd y₀ U) (hY_bd y₁ U) (abs_nonneg _) (by norm_num)
        linarith)).2.2.2.2.1⟩
  -- 4-point raw-centered product difference `|E[∏ c_i] - E_E[∏ Y_i]| ≤ 192 * p_bad`:
  have h4_diff : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
      condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 192 * p_bad := by
    have hprod_c_cont : Continuous (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) :=
      continuous_finsetProd _ fun i _ ↦ (hφ_cont (σ i)).sub continuous_const
    have hprod_Y_cont : Continuous (fun U ↦ ∏ i : Fin 4, Y (σ i) U) :=
      continuous_finsetProd _ fun i _ ↦ hY_cont (σ i)
    have hpt_diff : ∀ U, |(∏ i : Fin 4, centred s β N φ (σ i) U) - (∏ i : Fin 4, Y (σ i) U)| ≤
        128 * p_bad := by
      intro U
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      set c0 := centred s β N φ (σ 0) U; set c1 := centred s β N φ (σ 1) U
      set c2 := centred s β N φ (σ 2) U; set c3 := centred s β N φ (σ 3) U
      set y0 := Y (σ 0) U; set y1 := Y (σ 1) U; set y2 := Y (σ 2) U; set y3 := Y (σ 3) U
      have htele : c0 * c1 * c2 * c3 - y0 * y1 * y2 * y3 =
          (c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3) +
          (c2 - y2) * (y0 * y1 * c3) + (c3 - y3) * (y0 * y1 * y2) := by ring
      rw [htele]
      have hd : ∀ r : Fin 4, |centred s β N φ (σ r) U - Y (σ r) U| ≤ 4 * p_bad := fun r ↦ by
        rw [hcent_eq (σ r) U]; simpa using ha_bd (σ r)
      have hb3 : ∀ u v w : ℝ, |u| ≤ 2 → |v| ≤ 2 → |w| ≤ 2 → |u * v * w| ≤ 8 :=
        fun u v w hu hv hw ↦ by
        rw [abs_mul, abs_mul]
        have h1 := mul_le_mul hu hv (abs_nonneg _) (by norm_num)
        have h2 := mul_le_mul h1 hw (abs_nonneg _) (by norm_num)
        linarith
      have m0 : |(c0 - y0) * (c1 * c2 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have := mul_le_mul (hd 0) (hb3 _ _ _ (hcent_bd (σ 1) U) (hcent_bd (σ 2) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m1 : |(c1 - y1) * (y0 * c2 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have := mul_le_mul (hd 1) (hb3 _ _ _ (hY_bd (σ 0) U) (hcent_bd (σ 2) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m2 : |(c2 - y2) * (y0 * y1 * c3)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have := mul_le_mul (hd 2) (hb3 _ _ _ (hY_bd (σ 0) U) (hY_bd (σ 1) U)
          (hcent_bd (σ 3) U)) (abs_nonneg _) (by positivity)
        linarith
      have m3 : |(c3 - y3) * (y0 * y1 * y2)| ≤ 32 * p_bad := by
        rw [abs_mul]
        have := mul_le_mul (hd 3) (hb3 _ _ _ (hY_bd (σ 0) U) (hY_bd (σ 1) U)
          (hY_bd (σ 2) U)) (abs_nonneg _) (by positivity)
        linarith
      have t1 := abs_add_le ((c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3) +
        (c2 - y2) * (y0 * y1 * c3)) ((c3 - y3) * (y0 * y1 * y2))
      have t2 := abs_add_le ((c0 - y0) * (c1 * c2 * c3) + (c1 - y1) * (y0 * c2 * c3))
        ((c2 - y2) * (y0 * y1 * c3))
      have t3 := abs_add_le ((c0 - y0) * (c1 * c2 * c3)) ((c1 - y1) * (y0 * c2 * c3))
      linarith
    have hshift4 : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 128 * p_bad := by
      rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hprod_c_cont hprod_Y_cont]
      exact (ymExpect4D_indicator_excision_core hs β N hE hp_half (hprod_c_cont.sub hprod_Y_cont)
        (by positivity : (0 : ℝ) ≤ 128 * p_bad) hpt_diff).2.2.2.1
    have hexc4 : |ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
        condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)| ≤ 64 * p_bad := by
      have hbd16 : ∀ U, |∏ i : Fin 4, Y (σ i) U| ≤ 16 := fun U ↦ by
        rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul (hY_bd (σ 0) U) (hY_bd (σ 1) U) (abs_nonneg _) (by norm_num)
        have h2 := mul_le_mul h1 (hY_bd (σ 2) U) (abs_nonneg _) (by norm_num)
        have h3 := mul_le_mul h2 (hY_bd (σ 3) U) (abs_nonneg _) (by norm_num)
        linarith
      have h := (ymExpect4D_indicator_excision_core hs β N hE hp_half hprod_Y_cont
        (by norm_num : (0 : ℝ) ≤ 16) hbd16).2.2.2.2.2
      linarith
    have hrew : ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U) =
        (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
          ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U)) +
        (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
          condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)) := by ring
    rw [hrew]
    have htri := abs_add_le
      (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U))
      (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, Y (σ i) U) -
        condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U))
    linarith
  have hpair_prod : ∀ r0 r1 r2 r3 : Fin 4,
      |ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r0) U * centred s β N φ (σ r1) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r2) U * centred s β N φ (σ r3) U) -
        condSiteCov4D G s β N E φ (σ r0) (σ r1) * condSiteCov4D G s β N E φ (σ r2) (σ r3)| ≤
        192 * p_bad := by
    intro r0 r1 r2 r3
    set A1 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r0) U * centred s β N φ (σ r1) U)
    set A2 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ r2) U * centred s β N φ (σ r3) U)
    set B1 := condSiteCov4D G s β N E φ (σ r0) (σ r1)
    set B2 := condSiteCov4D G s β N E φ (σ r2) (σ r3)
    have hrew : A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by ring
    rw [hrew]
    have htri := abs_add_le ((A1 - B1) * A2) (B1 * (A2 - B2))
    rw [abs_mul, abs_mul] at htri
    have m1 := mul_le_mul (hcov_pair (σ r0) (σ r1)) (hcov_bd (σ r2) (σ r3)).1
      (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (hcov_bd (σ r0) (σ r1)).2 (hcov_pair (σ r2) (σ r3))
      (abs_nonneg _) (by norm_num)
    linarith
  refine ⟨hcov_pair x₀ x₁, ?_⟩
  unfold connSiteCumulant4 condSiteCumulant4D
  set D4 := ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
    condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, Y (σ i) U)
  set P1 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) -
    condSiteCov4D G s β N E φ (σ 0) (σ 1) * condSiteCov4D G s β N E φ (σ 2) (σ 3)
  set P2 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) -
    condSiteCov4D G s β N E φ (σ 0) (σ 2) * condSiteCov4D G s β N E φ (σ 1) (σ 3)
  set P3 := ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U) -
    condSiteCov4D G s β N E φ (σ 0) (σ 3) * condSiteCov4D G s β N E φ (σ 1) (σ 2)
  have hrew : (ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) -
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U)) -
    (condExpect4D G s β N E (fun U ↦ ∏ i : Fin 4, (φ (σ i) U - condExpect4D G s β N E (φ (σ i)))) -
      condSiteCov4D G s β N E φ (σ 0) (σ 1) * condSiteCov4D G s β N E φ (σ 2) (σ 3) -
      condSiteCov4D G s β N E φ (σ 0) (σ 2) * condSiteCov4D G s β N E φ (σ 1) (σ 3) -
      condSiteCov4D G s β N E φ (σ 0) (σ 3) * condSiteCov4D G s β N E φ (σ 1) (σ 2)) =
      D4 - P1 - P2 - P3 := by dsimp only [D4, P1, P2, P3, Y, μE]; ring
  rw [hrew]
  have t1 := abs_sub (D4 - P1 - P2) P3
  have t2 := abs_sub (D4 - P1) P2
  have t3 := abs_sub D4 P1
  linarith [h4_diff, hpair_prod 0 1 2 3, hpair_prod 0 2 1 3, hpair_prod 0 3 1 2]

/-- **UBCA2b (`exp_dyadic_beats_canonicalCubeScale_pow`):**
    Unconditional super-polynomial dominance of the dyadic spanning-cut-set decay
    `exp(-γ * M₀ * 2^m)` over EVERY polynomial power `|canonicalCubeScale|^p` (`p = 2` for
    `hLat_af`, `p = 4` for `hUrsell4_lb`, zero `(UNB)` premise!). -/
theorem exp_dyadic_beats_canonicalCubeScale_pow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf γ : ℝ} (hℓ : 0 < ℓ_conf) (hγ : 0 < γ) {M₀ : ℕ} [NeZero M₀] (p : ℕ) :
    Tendsto (fun m : ℕ ↦
      |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p *
        Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hcR : 0 < killingRatio L := killingRatio_pos L
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  let C₀ : ℝ := (killingRatio L)⁻¹ * ((M₀ : ℝ) / ℓ_conf) ^ 4
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  let k : ℕ := 4 * p + 1
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let A_const : ℝ := C₀ ^ p * (Nat.factorial k : ℝ) / (γ * (M₀ : ℝ)) ^ k
  have hbound : ∀ m : ℕ,
      |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p *
        Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)) ≤ A_const * ((1 / 2 : ℝ) ^ m) := by
    intro m
    have hZ_eq : canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m =
        C₀ * ((2 : ℝ) ^ m) ^ 4 := by
      unfold canonicalCubeScale
      have ha_eq : twoLoopSpacing ℓ_conf M₀ m = ℓ_conf / ((M₀ : ℝ) * (2 : ℝ) ^ m) := by
        have h1 := ha_props.2.1 m
        unfold dyadicConfBase at h1
        have hden : (M₀ : ℝ) * (2 : ℝ) ^ m ≠ 0 := by positivity
        push_cast at h1
        field_simp [hden] at h1 ⊢
        linarith
      rw [ha_eq, inv_div, div_pow, mul_pow]
      dsimp only [C₀]; field_simp [hℓ.ne']
    have hZ_abs : |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p =
        C₀ ^ p * ((2 : ℝ) ^ m) ^ (4 * p) := by
      rw [hZ_eq, abs_of_pos (by positivity), mul_pow, ← pow_mul]
    rw [hZ_abs]
    have harg_pos : 0 < γ * (M₀ : ℝ) * (2 : ℝ) ^ m := by positivity
    have hexp_ge := Real.pow_div_factorial_le_exp (γ * (M₀ : ℝ) * (2 : ℝ) ^ m) harg_pos.le k
    have hexp_inv : Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)) ≤
        (Nat.factorial k : ℝ) / (γ * (M₀ : ℝ) * (2 : ℝ) ^ m) ^ k := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos harg_pos k),
        inv_mul_le_iff₀ (Real.exp_pos _)]
      have h := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    have h2pow : ((2 : ℝ) ^ m) ^ (4 * p) / ((2 : ℝ) ^ m) ^ k = (1 / 2 : ℝ) ^ m := by
      dsimp only [k]
      rw [pow_succ, one_div, inv_pow]
      have hne : ((2 : ℝ) ^ m) ^ (4 * p) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hne, hne2]
    calc C₀ ^ p * ((2 : ℝ) ^ m) ^ (4 * p) * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))
        ≤ C₀ ^ p * ((2 : ℝ) ^ m) ^ (4 * p) *
            ((Nat.factorial k : ℝ) / (γ * (M₀ : ℝ) * (2 : ℝ) ^ m) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = A_const * (((2 : ℝ) ^ m) ^ (4 * p) / ((2 : ℝ) ^ m) ^ k) := by
          dsimp only [A_const]; rw [mul_pow]; ring
      _ = A_const * ((1 / 2 : ℝ) ^ m) := by rw [h2pow]
  refine squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg (abs_nonneg _) p) (Real.exp_pos _).le)
    hbound ?_
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul A_const
  simpa using h1

end GoodEventExcision4D

/-! ## Part 3 (`UBCA3`): Separated 3-Channel PSD 4-Cycle Trace Positivity & `-1` Foil -/

section ThreeChannelFourCyclePositivity

/-- Three-channel 4-cycle Maxwell Gram trace for `B : Fin 4 → Matrix (Fin K) (Fin d) ℝ`
    with `M r s := (B r)ᵀ * B s`:
    `Tr(M₀₁ M₁₂ M₂₃ M₃₀) + Tr(M₀₁ M₁₃ M₃₂ M₂₀) + Tr(M₀₂ M₂₁ M₁₃ M₃₀)`. -/
def threeChanFourCycleTrace {K d : ℕ} (B : Fin 4 → Matrix (Fin K) (Fin d) ℝ) : ℝ :=
  let M : Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℝ := fun r s ↦ (B r)ᵀ * B s
  (M 0 1 * M 1 2 * M 2 3 * M 3 0).trace +
  (M 0 1 * M 1 3 * M 3 2 * M 2 0).trace +
  (M 0 2 * M 2 1 * M 1 3 * M 3 0).trace

/-- **UBCA3 (`threeChanFourCycleTrace_pairwise_pos_and_neg_foil`):**
    1. **Pairwise-Separated Strict Positivity:** Whenever `B 1 = B 0` and `B 3 = B 2`, for EVERY
       entry `(a, b) : Fin d × Fin d` of the cross-Gram matrix `M₀₂ := (B 0)ᵀ * B 2`:
       `3 * (M₀₂ a b) ^ 4 ≤ threeChanFourCycleTrace B` (strictly positive whenever `M₀₂ ≠ 0`!);
    2. **Open-Ball Stability for 4 Strictly Distinct Separated Sites:** Since
       `threeChanFourCycleTrace` is continuous, for any `B₀` with `B₀ 1 = B₀ 0`, `B₀ 3 = B₀ 2`,
       and `(B₀ 0)ᵀ * B₀ 2 ≠ 0`, there is an open neighborhood `U` of `B₀` where
       `∀ B ∈ U, 0 < threeChanFourCycleTrace B`;
    3. **Sharp Negative-Channel Counterexample Foil:** On `K = 2, d = 1` with
       `u₀ = (1, 0), u₁ = (1, 1), u₂ = (0, 1), u₃ = (-1, 1)`, `threeChanFourCycleTrace B = -1 < 0`,
       proving separated geometry is necessary for 3-channel positivity. -/
theorem threeChanFourCycleTrace_pairwise_pos_and_neg_foil :
    (∀ {K d : ℕ} (B : Fin 4 → Matrix (Fin K) (Fin d) ℝ),
      B 1 = B 0 → B 3 = B 2 → ∀ a b : Fin d,
      3 * (((B 0)ᵀ * B 2) a b) ^ 4 ≤ threeChanFourCycleTrace B) ∧
    (∀ {K d : ℕ} (B₀ : Fin 4 → Matrix (Fin K) (Fin d) ℝ),
      B₀ 1 = B₀ 0 → B₀ 3 = B₀ 2 → (B₀ 0)ᵀ * B₀ 2 ≠ 0 →
      ∃ U : Set (Fin 4 → Matrix (Fin K) (Fin d) ℝ), IsOpen U ∧ B₀ ∈ U ∧
        ∀ B ∈ U, 0 < threeChanFourCycleTrace B) ∧
    (let B_neg : Fin 4 → Matrix (Fin 2) (Fin 1) ℝ :=
      ![Matrix.of ![![1], ![0]], Matrix.of ![![1], ![1]],
        Matrix.of ![![0], ![1]], Matrix.of ![![-1], ![1]]]
     threeChanFourCycleTrace B_neg = -1 ∧ threeChanFourCycleTrace B_neg < 0) := by
  have htr_symm_sq : ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ), Xᵀ = X →
      ∀ i : Fin d, (X i i) ^ 2 ≤ (X * X).trace := by
    intro d X hsym i
    have hdiag : (X * X).trace = ∑ r : Fin d, ∑ s : Fin d, (X r s) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsr : X s r = X r s := congrFun (congrFun hsym r) s
      rw [hsr, sq]
    rw [hdiag]
    have h1 : (X i i) ^ 2 ≤ ∑ s : Fin d, (X i s) ^ 2 :=
      Finset.single_le_sum (f := fun s : Fin d ↦ (X i s) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have h2 : (∑ s : Fin d, (X i s) ^ 2) ≤ ∑ r : Fin d, ∑ s : Fin d, (X r s) ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin d ↦ ∑ s : Fin d, (X r s) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  have hpair : ∀ {K d : ℕ} (B : Fin 4 → Matrix (Fin K) (Fin d) ℝ),
      B 1 = B 0 → B 3 = B 2 → ∀ a b : Fin d,
      3 * (((B 0)ᵀ * B 2) a b) ^ 4 ≤ threeChanFourCycleTrace B := by
    intro K d B h10 h32 a b
    let M02 : Matrix (Fin d) (Fin d) ℝ := (B 0)ᵀ * B 2
    let Y : Matrix (Fin d) (Fin d) ℝ := M02 * M02ᵀ
    let P : Matrix (Fin K) (Fin K) ℝ := B 0 * (B 0)ᵀ
    let R : Matrix (Fin K) (Fin K) ℝ := B 2 * (B 2)ᵀ
    let W : Matrix (Fin K) (Fin K) ℝ := P * R
    have hY_sym : Yᵀ = Y := by
      dsimp only [Y]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hP_sym : Pᵀ = P := by
      dsimp only [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hR_sym : Rᵀ = R := by
      dsimp only [R]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hW_tr : Wᵀ = R * P := by
      dsimp only [W]; rw [Matrix.transpose_mul, hR_sym, hP_sym]
    -- Term 3 `= (Y * Y).trace = (W * W).trace`:
    have hT3_eq_Y :
        (((B 0)ᵀ * B 2) * ((B 2)ᵀ * B 1) * ((B 1)ᵀ * B 3) * ((B 3)ᵀ * B 0)).trace =
          (Y * Y).trace := by
      rw [h10, h32]
      dsimp only [Y, M02]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hT3_eq_W : (Y * Y).trace = (W * W).trace := by
      dsimp only [Y, M02, W, P, R]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      have h1 : (B 0)ᵀ * B 2 * ((B 2)ᵀ * B 0) * ((B 0)ᵀ * B 2 * ((B 2)ᵀ * B 0)) =
          (B 0)ᵀ * (B 2 * (B 2)ᵀ * B 0 * (B 0)ᵀ * B 2 * (B 2)ᵀ * B 0) := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : B 2 * (B 2)ᵀ * B 0 * (B 0)ᵀ * B 2 * (B 2)ᵀ * B 0 * (B 0)ᵀ =
          (B 2 * (B 2)ᵀ) * (B 0 * (B 0)ᵀ * (B 2 * (B 2)ᵀ) * (B 0 * (B 0)ᵀ)) := by
        simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    -- Term 1 `= Term 2 = (Wᵀ * W).trace`:
    have hT1_eq_W :
        (((B 0)ᵀ * B 1) * ((B 1)ᵀ * B 2) * ((B 2)ᵀ * B 3) * ((B 3)ᵀ * B 0)).trace =
          (Wᵀ * W).trace := by
      rw [h10, h32, hW_tr]
      dsimp only [W, P, R]
      have h1 : (B 0)ᵀ * B 0 * ((B 0)ᵀ * B 2) * ((B 2)ᵀ * B 2) * ((B 2)ᵀ * B 0) =
          (B 0)ᵀ * (B 0 * (B 0)ᵀ * B 2 * (B 2)ᵀ * B 2 * (B 2)ᵀ * B 0) := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : B 0 * (B 0)ᵀ * B 2 * (B 2)ᵀ * B 2 * (B 2)ᵀ * B 0 * (B 0)ᵀ =
          (B 0 * (B 0)ᵀ) * (B 2 * (B 2)ᵀ * (B 2 * (B 2)ᵀ) * (B 0 * (B 0)ᵀ)) := by
        simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_comm]
      have h3 : B 2 * (B 2)ᵀ * (B 2 * (B 2)ᵀ) * (B 0 * (B 0)ᵀ) * (B 0 * (B 0)ᵀ) =
          (B 2 * (B 2)ᵀ) * (B 2 * (B 2)ᵀ * (B 0 * (B 0)ᵀ) * (B 0 * (B 0)ᵀ)) := by
        simp only [Matrix.mul_assoc]
      rw [h3, Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    have hT2_eq_T1 :
        (((B 0)ᵀ * B 1) * ((B 1)ᵀ * B 3) * ((B 3)ᵀ * B 2) * ((B 2)ᵀ * B 0)).trace =
          (Wᵀ * W).trace := by
      rw [h10, h32]; simpa [h10, h32] using hT1_eq_W
    -- Cauchy-Schwarz: `(W * W).trace ≤ (Wᵀ * W).trace` (`∑ W_ij W_ji ≤ ∑ W_ij^2`)!
    have hWW_le : (W * W).trace ≤ (Wᵀ * W).trace := by
      have h1 : (W * W).trace = ∑ r : Fin K, ∑ s : Fin K, W r s * W s r := by
        simp only [Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_apply]
      have h2 : (Wᵀ * W).trace = ∑ r : Fin K, ∑ s : Fin K, (W r s) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_comm
      rw [h1, h2]
      have hdiff_nn : 0 ≤ ∑ r : Fin K, ∑ s : Fin K, (W r s - W s r) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ r : Fin K, ∑ s : Fin K, (W r s - W s r) ^ 2) =
          2 * (∑ r : Fin K, ∑ s : Fin K, (W r s) ^ 2) -
            2 * (∑ r : Fin K, ∑ s : Fin K, W r s * W s r) := by
        have hswap : (∑ r : Fin K, ∑ s : Fin K, (W s r) ^ 2) =
            ∑ r : Fin K, ∑ s : Fin K, (W r s) ^ 2 :=
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r s : Fin K ↦ (W s r) ^ 2)
        have hsq : ∀ r s : Fin K, (W r s - W s r) ^ 2 =
            (W r s) ^ 2 + (W s r) ^ 2 - 2 * (W r s * W s r) := fun _ _ ↦ by ring
        simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hswap]; ring
      linarith
    -- Lower bound `(M02 a b) ^ 4 ≤ (Y * Y).trace`:
    have hYaa : (M02 a b) ^ 2 ≤ Y a a := by
      dsimp only [Y]
      rw [Matrix.mul_apply]
      have hterm : (M02 a b) ^ 2 = M02 a b * M02ᵀ b a := by simp [sq]
      rw [hterm]
      exact Finset.single_le_sum (f := fun c : Fin d ↦ M02 a c * M02ᵀ c a)
        (fun c _ ↦ by simp only [Matrix.transpose_apply]; exact mul_self_nonneg _)
        (Finset.mem_univ b)
    have hM4 : (M02 a b) ^ 4 ≤ (Y * Y).trace := by
      have h1 : (M02 a b) ^ 4 ≤ (Y a a) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hYaa 2
      exact h1.trans (htr_symm_sq Y hY_sym a)
    unfold threeChanFourCycleTrace
    dsimp only
    rw [hT1_eq_W, hT2_eq_T1, hT3_eq_Y]
    linarith [hT3_eq_W ▸ hWW_le]
  refine ⟨hpair, ?_, ?_⟩
  · intro K d B₀ h10 h32 hne
    have hex : ∃ a b : Fin d, ((B₀ 0)ᵀ * B₀ 2) a b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext hall)
    obtain ⟨a, b, hab⟩ := hex
    have hpos : 0 < threeChanFourCycleTrace B₀ := by
      have h4 : 0 < (((B₀ 0)ᵀ * B₀ 2) a b) ^ 4 := by
        calc (0 : ℝ) < ((((B₀ 0)ᵀ * B₀ 2) a b) ^ 2) ^ 2 :=
              sq_pos_of_pos (sq_pos_of_ne_zero hab)
          _ = (((B₀ 0)ᵀ * B₀ 2) a b) ^ 4 := by ring
      linarith [hpair B₀ h10 h32 a b]
    have hcont : Continuous (threeChanFourCycleTrace (K := K) (d := d)) := by
      unfold threeChanFourCycleTrace
      have hM_c : ∀ r s : Fin 4, Continuous (fun B : Fin 4 → Matrix (Fin K) (Fin d) ℝ ↦
          (B r)ᵀ * B s) := fun r s ↦
        ((continuous_apply r).matrix_transpose).matrix_mul (continuous_apply s)
      have htr_c : ∀ f : (Fin 4 → Matrix (Fin K) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ,
          Continuous f → Continuous (fun B ↦ (f B).trace) := fun f hf ↦ by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).comp ((continuous_apply i).comp hf)
      exact ((htr_c _ ((((hM_c 0 1).matrix_mul (hM_c 1 2)).matrix_mul (hM_c 2 3)).matrix_mul
          (hM_c 3 0))).add
        (htr_c _ ((((hM_c 0 1).matrix_mul (hM_c 1 3)).matrix_mul (hM_c 3 2)).matrix_mul
          (hM_c 2 0)))).add
        (htr_c _ ((((hM_c 0 2).matrix_mul (hM_c 2 1)).matrix_mul (hM_c 1 3)).matrix_mul
          (hM_c 3 0)))
    exact ⟨threeChanFourCycleTrace ⁻¹' Set.Ioi 0, isOpen_Ioi.preimage hcont, hpos, fun _ h ↦ h⟩
  · dsimp only
    have heval : threeChanFourCycleTrace
        ![Matrix.of ![![(1 : ℝ)], ![0]], Matrix.of ![![(1 : ℝ)], ![1]],
          Matrix.of ![![(0 : ℝ)], ![1]], Matrix.of ![![(-1 : ℝ)], ![1]]] = -1 := by
      unfold threeChanFourCycleTrace
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨heval, by rw [heval]; norm_num⟩

/-- Axis-`e₀` 4D Maxwell conformal reflection on 6 two-form planes
    `((0,1), (0,2), (1,2), (0,3), (1,3), (2,3))`. -/
def maxwellReflE0 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![-1, -1, 1, -1, 1, 1]

/-- Axis-`e₁` 4D Maxwell conformal reflection on 6 two-form planes. -/
def maxwellReflE1 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![-1, 1, -1, 1, -1, 1]

/-- Diagonal `(e₀ + e₁) / √2` 4D Maxwell conformal reflection on 6 two-form planes
    (flips `(0,1)`, fixes `(2,3)`, swaps `(0,2) ↔ -(1,2)` and `(0,3) ↔ -(1,3)`). -/
def maxwellReflDiagPlus : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0],
      ![0, -1, 0, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0],
      ![0, 0, 0, -1, 0, 0],
      ![0, 0, 0, 0, 0, 1]]

/-- Anti-diagonal `(e₀ - e₁) / √2` 4D Maxwell conformal reflection on 6 two-form planes
    (flips `(0,1)`, fixes `(2,3)`, swaps `(0,2) ↔ +(1,2)` and `(0,3) ↔ +(1,3)`). -/
def maxwellReflDiagMinus : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 1]]

/-- Exact unit-scale 3-channel 4-cycle Maxwell trace on the planar square
    `x₀=(0,0,0,0), x₁=(r,0,0,0), x₂=(r,r,0,0), x₃=(0,r,0,0)` (diagonal edges carry `1 / 4`):
    `Tr(R₀ R₁ R₀ R₁) + (1/16) Tr(R₀ R₋ R₀ R₊) + (1/16) Tr(R₊ R₁ R₋ R₁)`. -/
def maxwellSquareFourCycleTrace : ℝ :=
  (maxwellReflE0 * maxwellReflE1 * maxwellReflE0 * maxwellReflE1).trace +
  (1 / 16 : ℝ) *
    (maxwellReflE0 * maxwellReflDiagMinus * maxwellReflE0 * maxwellReflDiagPlus).trace +
  (1 / 16 : ℝ) *
    (maxwellReflDiagPlus * maxwellReflE1 * maxwellReflDiagMinus * maxwellReflE1).trace

/-- **UBCA3b (`maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim`):**
    Exact continuum 4D Maxwell square 4-point cumulant theorem (`Suite 93` KAT 93.1):
    1. `(maxwellReflE0 * maxwellReflE0).trace = 6` and `maxwellSquareFourCycleTrace = 27 / 4`;
    2. For EVERY compact connected simple Lie group `(G, L)` (`N_g := simpleLieDim L ≥ 3`),
       EVERY positive effective coupling `g_eff > 0` (e.g. `1 / (24 * d * c_R * β_eff(r₀))`),
       and EVERY propagator scale `λ > 0`:
       with `S₂ := 2 * (N_g : ℝ) * g_eff ^ 2 * λ ^ 2 * (maxwellReflE0 * maxwellReflE0).trace`
       and `U₄ := 16 * (N_g : ℝ) * g_eff ^ 4 * λ ^ 4 * maxwellSquareFourCycleTrace`,
       both `g_eff` and `λ` cancel identically giving the universal strictly positive ratio
       **`U₄ / S₂ ^ 2 = 3 / (4 * (simpleLieDim L : ℝ)) > 0`**! -/
theorem maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim :
    (maxwellReflE0 * maxwellReflE0).trace = 6 ∧
    maxwellSquareFourCycleTrace = 27 / 4 ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G) {g_eff lam : ℝ},
      0 < g_eff → 0 < lam →
      let N_g : ℝ := (simpleLieDim L : ℝ)
      let S₂ : ℝ := 2 * N_g * g_eff ^ 2 * lam ^ 2 * (maxwellReflE0 * maxwellReflE0).trace
      let U₄ : ℝ := 16 * N_g * g_eff ^ 4 * lam ^ 4 * maxwellSquareFourCycleTrace
      0 < S₂ ∧ 0 < U₄ ∧ U₄ / S₂ ^ 2 = 3 / (4 * N_g) ∧ 0 < 3 / (4 * N_g)) := by
  have htr1 : (1 : Matrix (Fin 6) (Fin 6) ℝ).trace = 6 := by
    simp [Matrix.trace, Matrix.diag_apply]
  have hS2_id : maxwellReflE0 * maxwellReflE0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflE0, Matrix.mul_apply, Matrix.diagonal]
  have hS2_tr : (maxwellReflE0 * maxwellReflE0).trace = 6 := by rw [hS2_id, htr1]
  have hR01 : maxwellReflE0 * maxwellReflE1 = Matrix.diagonal ![1, -1, -1, -1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflE0, maxwellReflE1, Matrix.mul_apply, Matrix.diagonal]
  have hT1 : (maxwellReflE0 * maxwellReflE1 * maxwellReflE0 * maxwellReflE1).trace = 6 := by
    have hm : maxwellReflE0 * maxwellReflE1 * maxwellReflE0 * maxwellReflE1 = 1 := by
      rw [Matrix.mul_assoc (maxwellReflE0 * maxwellReflE1), hR01]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal]
    rw [hm, htr1]
  have hR0m : maxwellReflE0 * maxwellReflDiagMinus =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflE0, maxwellReflDiagMinus, Matrix.mul_apply, Matrix.diagonal]
  have hR0p : maxwellReflE0 * maxwellReflDiagPlus =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflE0, maxwellReflDiagPlus, Matrix.mul_apply, Matrix.diagonal]
  have hT2 :
      (maxwellReflE0 * maxwellReflDiagMinus * maxwellReflE0 * maxwellReflDiagPlus).trace = 6 := by
    have hm : maxwellReflE0 * maxwellReflDiagMinus * maxwellReflE0 * maxwellReflDiagPlus = 1 := by
      rw [Matrix.mul_assoc (maxwellReflE0 * maxwellReflDiagMinus), hR0m, hR0p]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_six]
    rw [hm, htr1]
  have hRp1 : maxwellReflDiagPlus * maxwellReflE1 =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflDiagPlus, maxwellReflE1, Matrix.mul_apply, Matrix.diagonal]
  have hRm1 : maxwellReflDiagMinus * maxwellReflE1 =
      Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxwellReflDiagMinus, maxwellReflE1, Matrix.mul_apply, Matrix.diagonal]
  have hT3 :
      (maxwellReflDiagPlus * maxwellReflE1 * maxwellReflDiagMinus * maxwellReflE1).trace = 6 := by
    have hm : maxwellReflDiagPlus * maxwellReflE1 * maxwellReflDiagMinus * maxwellReflE1 = 1 := by
      rw [Matrix.mul_assoc (maxwellReflDiagPlus * maxwellReflE1), hRp1, hRm1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_six]
    rw [hm, htr1]
  have hSq : maxwellSquareFourCycleTrace = 27 / 4 := by
    unfold maxwellSquareFourCycleTrace
    rw [hT1, hT2, hT3]
    norm_num
  refine ⟨hS2_tr, hSq, ?_⟩
  intro G _ _ _ _ _ _ _ _ L g_eff lam hg hlam
  have h3 : (3 : ℝ) ≤ (simpleLieDim L : ℝ) := by exact_mod_cast three_le_finrank_lieTangent L
  have hNg : (0 : ℝ) < (simpleLieDim L : ℝ) := by linarith
  dsimp only
  rw [hS2_tr, hSq]
  refine ⟨by positivity, by positivity, ?_, by positivity⟩
  have hden1 : (2 * (simpleLieDim L : ℝ) * g_eff ^ 2 * lam ^ 2 * 6) ^ 2 ≠ 0 := by positivity
  have hden2 : 4 * (simpleLieDim L : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  ring

end ThreeChannelFourCyclePositivity

/-! ## Part 4 (`UBCA4`): Good-Event `hLat_af` + `hv_floor` + `hUrsell4_lb` → Grounded YM 4D -/

section GoodEventContinuumSynthesisAndExports

/-- **UBCA4a (`groundedYangMills4D_of_goodEvent_condAF_and_condUrsell4`):**
    **Turnkey Wall-I Good-Event Excision Weld (`hLat_af` + `hv_floor` + `hUrsell4_lb`):**
    For EVERY compact connected simple `[SimplyConnectedSpace G]` Lie group `(G, L)` and ANY
    sequence of measurable good events `G_good m ⊆ Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G`
    obeying the spanning-cut-set dyadic tail `p_bad m ≤ C_lf * exp(-γ * M₀ * 2^m)` (`γ > 0`,
    ZERO `(UNB)` premise on `G_good`!):
    1. Conditional `G_good` 2-point radial AF (`condSiteCov4D`) unconditionally discharges BOTH
       full periodic-torus **`hLat_af`** (`JW-2`) AND canonical **`hv_floor`**;
    2. Conditional `G_good` 4-point smeared cumulant lower bound (`condSiteCumulant4D`)
       unconditionally discharges full periodic-torus **`hUrsell4_lb`** (`I-NT`, with `δ4 / 2 > 0`);
    3. Combining with `hcold`, `hdecay`, `hoffB`, and `hrot` delivers
       **`Nonempty (GroundedYangMills4D G L)`**! -/
theorem groundedYangMills4D_of_goodEvent_condAF_and_condUrsell4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf c_AF : ℝ} (hℓ : 0 < ℓ_conf) (hc_AF : 0 < c_AF) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0))
    (G_good : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₀ K m)) → G))
    (hG_meas : ∀ m : ℕ, MeasurableSet (G_good m))
    {C_lf γ : ℝ} (hγ : 0 < γ)
    (hG_tail : ∀ᶠ m : ℕ in atTop,
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₀ K m)) (Set.indicator (G_good m)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))
    (hcond_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              condSiteCov4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (G_good m)
                (plaqCubeCellField L.carrier.wilsonPlaq)
                (idxSite (cube4 (twoLoopTorusSide M₀ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 2 x 0))
                (idxSite (cube4 (twoLoopTorusSide M₀ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 2 x 1)) -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (T₀ : SeparatedTestQuadruple4D) {δ4 : ℝ} (hδ4 : 0 < δ4)
    (hcond_u4 : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖((canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m : ℂ) ^ 4) *
        ∫ x : SpacetimeN 4,
          (T₀.subProd (Function.Embedding.refl (Fin 4))).1 x *
            (condSiteCumulant4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (G_good m)
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) : ℂ)‖)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0)) :
    (∀ᶠ m : ℕ in atTop,
      δ4 / 2 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (twoLoopBetaSchedule G L β_cross δβ)
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖) ∧
    Nonempty (GroundedYangMills4D G L) := by
  let β_lat := twoLoopBetaSchedule G L β_cross δβ
  let a_lat := twoLoopSpacing ℓ_conf M₀
  let N_lat := twoLoopTorusSide M₀ K
  let Z_lat := canonicalCubeScale (killingRatio L) a_lat
  have hs := L.carrier.continuous_wilsonPlaq
  -- Eventual `p_bad m ≤ 1 / 2`:
  have ht0 : Tendsto (fun m : ℕ ↦ C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))
      atTop (𝓝 0) := by
    have h := (exp_dyadic_beats_canonicalCubeScale_pow L hℓ hγ (M₀ := M₀) 0).const_mul C_lf
    simpa [pow_zero, one_mul, mul_zero] using h
  have hp_half : ∀ᶠ m : ℕ in atTop,
      ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (Set.indicator (G_good m)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 := by
    filter_upwards [hG_tail, ht0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with m h1 h2
    linarith
  have hφ_bd : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      |plaqCubeCellField L.carrier.wilsonPlaq x U| ≤ 1 := fun _ x U ↦
    abs_plaqCubeCellField_le L.carrier.wilsonPlaq
      (Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier)
      (Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier) x U
  -- 1. Unconditionally discharge full periodic-torus `hLat_af`:
  have hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, hraf⟩ := hcond_af (ε / 2) (half_pos hε)
    refine ⟨r₀, hr₀, fun r hr hrr0 {δ} hδ h4δ ↦ ?_⟩
    have hZ2_zero : Tendsto (fun m : ℕ ↦
        (r ^ 8 * (Real.log (1 / r)) ^ 2) * (24 * C_lf) *
          (|Z_lat m| ^ 2 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))) atTop (𝓝 0) := by
      have h := (exp_dyadic_beats_canonicalCubeScale_pow L hℓ hγ (M₀ := M₀) 2).const_mul
        ((r ^ 8 * (Real.log (1 / r)) ^ 2) * (24 * C_lf))
      rwa [mul_zero] at h
    filter_upwards [hraf r hr hrr0 hδ h4δ, hG_tail, hp_half,
      hZ2_zero.eventually (gt_mem_nhds (half_pos hε))]
      with m hm_af hm_tail hm_half hm_sm x hx0 hx1
    set s0 := idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 0)
    set s1 := idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 2 x 1)
    have hsc_eq : siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) 2 x =
        (Z_lat m) ^ 2 * ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (fun U ↦ centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq) s0 U *
            centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq) s1 U) := by
      unfold siteCorr siteCorrSites rescaledCubeField aff centred
      rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G L.carrier.wilsonPlaq
        (β_lat m) (cube4 (N_lat m)) ((Z_lat m) ^ 2)]
      congr 1; funext U; rw [Fin.prod_univ_two]; dsimp only [s0, s1]; ring
    have hexc := (ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs (β_lat m) (cube4 (N_lat m))
      (fun y ↦ continuous_plaqCubeCellField hs y)
      (fun y v U ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq y v U)
      (hφ_bd m) (hG_meas m) hm_half s0 s1 (fun _ ↦ s0)).1
    have hdiff_sc : |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) 2 x -
        (Z_lat m) ^ 2 * condSiteCov4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (G_good m) (plaqCubeCellField L.carrier.wilsonPlaq) s0 s1| ≤
        (24 * C_lf) * (|Z_lat m| ^ 2 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) := by
      rw [hsc_eq, ← mul_sub, abs_mul, abs_pow]
      calc |Z_lat m| ^ 2 * |ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) _ -
            condSiteCov4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
              (plaqCubeCellField L.carrier.wilsonPlaq) s0 s1|
          ≤ |Z_lat m| ^ 2 * (24 * ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (Set.indicator (G_good m)ᶜ (fun _ ↦ (1 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexc (sq_nonneg _)
        _ ≤ |Z_lat m| ^ 2 * (24 * (C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hm_tail (by norm_num)) (sq_nonneg _)
        _ = (24 * C_lf) * (|Z_lat m| ^ 2 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) := by
            ring
    have htri := abs_add_le
      (siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) 2 x -
        (Z_lat m) ^ 2 * condSiteCov4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (G_good m) (plaqCubeCellField L.carrier.wilsonPlaq) s0 s1)
      ((Z_lat m) ^ 2 * condSiteCov4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (G_good m) (plaqCubeCellField L.carrier.wilsonPlaq) s0 s1 -
        twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1)))
    rw [sub_add_sub_cancel] at htri
    have hfac_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 :=
      mul_nonneg (pow_nonneg hr.le 8) (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left htri hfac_nn
    rw [mul_add] at hm1
    have hm2 := mul_le_mul_of_nonneg_left hdiff_sc hfac_nn
    rw [← mul_assoc] at hm2
    have hcond_pt := hm_af x hx0 hx1
    linarith
  -- 2. Unconditionally discharge `hv_floor` from `hLat_af`:
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ :=
    rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K β_lat hLat_af
  -- 3. Unconditionally discharge full periodic-torus `hUrsell4_lb` (`δ4 / 2 ≤ ‖ursellCumulant4‖`):
  have hUrsell4_lb : ∀ᶠ m : ℕ in atTop,
      δ4 / 2 ≤ ‖ursellCumulant4
        (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖ := by
    let F₄ := (T₀.subProd (Function.Embedding.refl (Fin 4))).1
    have hF₄_int : Integrable (fun x : SpacetimeN 4 ↦ ‖F₄ x‖) volume := F₄.integrable.norm
    let C_T : ℝ := ∫ x : SpacetimeN 4, ‖F₄ x‖
    have hZ4_zero : Tendsto (fun m : ℕ ↦
        (768 * C_T * C_lf) *
          (|Z_lat m| ^ 4 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))) atTop (𝓝 0) := by
      have h := (exp_dyadic_beats_canonicalCubeScale_pow L hℓ hγ (M₀ := M₀) 4).const_mul
        (768 * C_T * C_lf)
      simpa using h
    filter_upwards [hcond_u4, hG_tail, hp_half,
      hZ4_zero.eventually (gt_mem_nhds (half_pos hδ4))] with m hm_u4 hm_tail hm_half hm_sm
    have hfull_eq : ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀ =
        ((Z_lat m : ℂ) ^ 4) * ∫ x : SpacetimeN 4, F₄ x *
          (connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField L.carrier.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ) :=
      ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
        (fun y ↦ continuous_plaqCubeCellField hs y)
        (fun y v U ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq y v U) T₀
    set f_full : SpacetimeN 4 → ℂ := fun x ↦ F₄ x *
      (connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (plaqCubeCellField L.carrier.wilsonPlaq)
        (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)
    set f_cond : SpacetimeN 4 → ℂ := fun x ↦ F₄ x *
      (condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
        (plaqCubeCellField L.carrier.wilsonPlaq)
        (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)
    have hpt_bd : ∀ x : SpacetimeN 4,
        ‖f_full x - f_cond x‖ ≤
          (768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * ‖F₄ x‖ := fun x ↦ by
      dsimp only [f_full, f_cond]
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexc := (ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs (β_lat m) (cube4 (N_lat m))
        (fun y ↦ continuous_plaqCubeCellField hs y)
        (fun y v U ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq y v U)
        (hφ_bd m) (hG_meas m) hm_half 0 0
        (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i))).2
      have h1 : |connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField L.carrier.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
            (plaqCubeCellField L.carrier.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i))| ≤
          768 * (C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) :=
        hexc.trans (mul_le_mul_of_nonneg_left hm_tail (by norm_num))
      calc ‖F₄ x‖ * _ ≤ ‖F₄ x‖ * (768 * (C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m)))) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * ‖F₄ x‖ := by ring
    -- Integrability of `f_full` and `f_cond` (bounded piecewise-constant × Schwartz `F₄`):
    have hf_full_int : Integrable f_full volume := by
      let B_f : ℝ := ∑ τ : Fin 4 → Site4D (cube4 (N_lat m)),
        |connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField L.carrier.wilsonPlaq) τ|
      refine (hF₄_int.const_mul B_f).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · have hm_site : Measurable (fun x : SpacetimeN 4 ↦
            (connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)) :=
          Complex.measurable_ofReal.comp
            ((measurable_of_countable (fun k : Fin 4 → Fin 4 → ℤ ↦
              connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (plaqCubeCellField L.carrier.wilsonPlaq)
                (fun i ↦ idxSite (cube4 (N_lat m)) (k i)))).comp (measurable_cellIdx (a_lat m) 4))
        exact F₄.continuous.aestronglyMeasurable.mul hm_site.aestronglyMeasurable
      · dsimp only [f_full, B_f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun τ : Fin 4 → Site4D (cube4 (N_lat m)) ↦
            |connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq) τ|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
    have hf_cond_int : Integrable f_cond volume := by
      let B_c : ℝ := ∑ τ : Fin 4 → Site4D (cube4 (N_lat m)),
        |condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
          (plaqCubeCellField L.carrier.wilsonPlaq) τ|
      refine (hF₄_int.const_mul B_c).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · have hm_site : Measurable (fun x : SpacetimeN 4 ↦
            (condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)) :=
          Complex.measurable_ofReal.comp
            ((measurable_of_countable (fun k : Fin 4 → Fin 4 → ℤ ↦
              condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
                (plaqCubeCellField L.carrier.wilsonPlaq)
                (fun i ↦ idxSite (cube4 (N_lat m)) (k i)))).comp (measurable_cellIdx (a_lat m) 4))
        exact F₄.continuous.aestronglyMeasurable.mul hm_site.aestronglyMeasurable
      · dsimp only [f_cond, B_c]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun τ : Fin 4 → Site4D (cube4 (N_lat m)) ↦
            |condSiteCumulant4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (G_good m)
              (plaqCubeCellField L.carrier.wilsonPlaq) τ|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
    have hint_diff : ‖((Z_lat m : ℂ) ^ 4) * (∫ x, f_full x) -
        ((Z_lat m : ℂ) ^ 4) * (∫ x, f_cond x)‖ ≤
        (768 * C_T * C_lf) * (|Z_lat m| ^ 4 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) := by
      rw [← mul_sub, ← integral_sub hf_full_int hf_cond_int, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖∫ x, (f_full x - f_cond x)‖ ≤
          (768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * C_T := by
        calc ‖∫ x, (f_full x - f_cond x)‖
            ≤ ∫ x, ‖f_full x - f_cond x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, (768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * ‖F₄ x‖ :=
              integral_mono (hf_full_int.sub hf_cond_int).norm (hF₄_int.const_mul _) hpt_bd
          _ = (768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * C_T :=
              integral_const_mul _ _
      calc |Z_lat m| ^ 4 * ‖∫ x, (f_full x - f_cond x)‖
          ≤ |Z_lat m| ^ 4 * ((768 * C_lf * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) * C_T) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) 4)
        _ = (768 * C_T * C_lf) * (|Z_lat m| ^ 4 * Real.exp (-(γ * (M₀ : ℝ) * (2 : ℝ) ^ m))) := by
            ring
    rw [hfull_eq]
    have hrev := norm_sub_norm_le (((Z_lat m : ℂ) ^ 4) * ∫ x, f_cond x)
      (((Z_lat m : ℂ) ^ 4) * ∫ x, f_full x)
    rw [norm_sub_rev] at hrev
    linarith
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  exact ⟨hUrsell4_lb,
    (groundedYangMills4D_of_simplyConnected_canonical_walls L hℓ hβc hδ_lo K hK_top hcold hdecay
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot T₀
      (half_pos hδ4) hUrsell4_lb).2.2.2⟩

/-- **UBCA4b (`ubca_brillinger_goodEvent_home_exports`):**
    Zero-hypothesis `rfl` home-export pin verifying every flagship `UBCA1`–`UBCA4` theorem lives
    in `Aperanton.UVBrillingerCumulantAndGoodEventAF4D`. -/
theorem ubca_brillinger_goodEvent_home_exports :
    @brillinger_law_of_total_cumulant2_and_cumulant4 =
      @brillinger_law_of_total_cumulant2_and_cumulant4 ∧
    @brillinger_Lp_boundary_stability_and_bimodal_foil =
      @brillinger_Lp_boundary_stability_and_bimodal_foil ∧
    @ymExpect4D_goodEvent_excision_cov2_and_cumulant4 =
      @ymExpect4D_goodEvent_excision_cov2_and_cumulant4 ∧
    @exp_dyadic_beats_canonicalCubeScale_pow = @exp_dyadic_beats_canonicalCubeScale_pow ∧
    @threeChanFourCycleTrace_pairwise_pos_and_neg_foil =
      @threeChanFourCycleTrace_pairwise_pos_and_neg_foil ∧
    @maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim =
      @maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim ∧
    @groundedYangMills4D_of_goodEvent_condAF_and_condUrsell4 =
      @groundedYangMills4D_of_goodEvent_condAF_and_condUrsell4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GoodEventContinuumSynthesisAndExports

end

end Aperanton.UVBrillingerCumulantAndGoodEventAF4D
