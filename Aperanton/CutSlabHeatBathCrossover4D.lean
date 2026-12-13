/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DobrushinMeasure
import Aperanton.DressedDobrushinColdBase4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.QuotientDatumLabelGuard4D
import Aperanton.TorusH2ExactClassification4D
import Aperanton.GroundedYangMillsSimplyConnected4D

/-!
# Single-Coupling Cut-and-Mid-Slab Opening, `β`-Free Lazy Heat-Bath Lieb–Robinson Decay,
Two-Sided Abelian / Quotient Falsifiers, and UV-Exit Form-B Bridge
(`Aperanton.CutSlabHeatBathCrossover4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 30, rows `CSH1`–`CSH5` (staked at `e452dae232` before this file existed).

`W = 0` on classical reversible Markov-chain `L²` Cauchy–Schwarz contraction, finite-range
oscillation / Lieb–Robinson propagation, single-site Dobrushin interdependence, and closed
normal subgroup dichotomy on compact connected simple Lie groups. Zero `sorry`, zero custom
`axiom`, zero `native_decide`.

## What this file holds

* **`CSH1` (`bulkCoexistenceDefect`, `bulkCoexistenceDefect_bar_and_quartic_slope`,
  `cutOpenedBoltzmann4D`, `cutMidSlabBoltzmann4D`, `cutOpened_swapDefect_eq_zero`,
  `cutMidSlab_zero_expect_eq`, `swapDefect4D_le_of_cutMidSlab_cov`,
  `dressedCutMidSlab_swapDefect_le`):**
  Proves the explicit two-state bulk coexistence foil (`= Real.log 2 > 1 / 80` at `β_bulk`,
  `≤ 1 / 80` at `β₁ = β_bulk - 1 / (L^4 Δe)`, and `β`-slope `≥ (1 / 4096) Δe L^4` inside
  `{defect ≤ 1 / 75}`). At a **single fixed coupling `β ≥ 0`** (`6 ≤ L`), interpolates only
  the temporal cut plaquettes (`τ ∈ [0, 1]`) and mid-slab plaquettes (`u ∈ [0, 1]`), proving
  zero defect at `τ = 0`, exact `boxHalf4D` vs `boxFull4D` cut-plaquette expectation equality
  at `u = 0` via `splitConfigEquiv` + `gibbs_splitWeight_fst` + `L / 2` time shift, and
  `swapDefect4D G s β L ≤ 3456 * β^2 * L^6 * C_cov` (plus the range-`r₀` dressed companion
  `≤ 384 * r₀^2 * L^6 * C_cov` for `2 ≤ r₀`, `6 * r₀ ≤ L`).
* **`CSH2` (`heatBathDirichlet`, `gibbsVar`, `gibbsCov`, `unifHeatBathStep`, `lazyBallStep`,
  `lazyHeatBathStep`, `adjStep`, `gibbsCov_le_of_lazyHeatBath_gap_and_rangeOne`,
  `swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`,
  `dressedSwapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`):**
  Formulates the reversible lazy single-site heat-bath step on `(S → G, Measure.conf μ)`
  without `S^3` manifold coordinates or Banach-algebra ODEs. Using `(1 - condExp_s) g₀ = 0`
  outside `B_G` to telescope `⟨L_step^m f₀, g₀⟩_W` without subset Hamiltonians and
  cancelling `|S|` in the binomial oscillation series, proves `|S|`-free and
  `β`-velocity-free Lieb–Robinson covariance decay across level separation `R`
  (`Δ_deg = 18` via `plaqAdjC`), and deduces `swapDefect4D G s β L ≤ 1 / 80` from a
  sublinear gauge-invariant heat-bath gap `30000 * log(e + b * β * L^3) / L ≤ γ` under
  `16000 * log(e + b * β * L^3) ≤ L`.
* **`CSH3` (`gibbs_cauchy_schwarz`, `gibbs_condExp_mul_eq`, `heatBathDirichlet_ge_of_interdep`,
  `wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin`):**
  Proves `(1 - α) * gibbsVar μ W h ≤ heatBathDirichlet μ W h` from `Measure.Interdep μ W C`
  with row sum `≤ α ≤ 1` via `2^m`-iterated self-adjoint Cauchy–Schwarz (zero spectral
  theorem dependency, zero `|S|` loss), and supplies it unconditionally on
  `cutMidSlabBoltzmann4D` whenever `18 * b * β ≤ 1 - γ₀` (`36 * d * β ≤ 1 - γ₀` on
  `FaithfulGaugeCarrier G d`).
* **`CSH4` (`linearMaxwell_fourierMode_dirichlet_le_inv_sq`,
  `circle_cylinderSheet_interior_osc_zero`, `simpleLie_continuous_circleHom_eq_one`,
  `so3_and_chiral_cocycle_vs_simplyConnected_faithful`):**
  Proves `O(1 / L^2)` single-link difference cancellation on the transverse Fourier plaquette
  mode in linear Maxwell (`Link4D (boxFull4D L) → ℝ`), proves interior zero single-link
  oscillation (`condExp e f = f` at every weight `W`) on the compact `Circle` (`U(1)`)
  plaquette cylinder sheet vs `φ = 1` for every continuous `φ : G →* Circle` on a compact
  connected simple Lie group `(G, L)`, and contrasts `so3Relabelled` (`pi1Order = 1` on
  `SONGroup 3`), chiral `Spin(4k)` non-injectivity, and `64` `TorusH2` `ℤ_2` cocycles vs
  open-box `BoxH2` collapse against `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d`.
* **`CSH5` (`faithfulFormB_of_uvExit_cutMidSlab_heatBath_gap`):**
  Welds `GradedBridgeReduction4D.theoryDefect_blockAlong`,
  `faithfulTwoLoopBetaSchedule_subseq_asymptotics`, and `CSH2` into a conditional UV-exit
  bridge to Form B and `UnboundedCold (swapDefect4D G F.wilsonPlaq)`.

## What this file does not prove

* `bulkCoexistenceDefect` in `CSH1` is an explicit analytic two-state coexistence function,
  not the partition ratio of a 4D lattice gauge weight; `swapDefect4D_le_of_cutMidSlab_cov`
  and `dressedCutMidSlab_swapDefect_le` take the cut-to-mid-slab covariance bound `C_cov` as
  an explicit hypothesis.
* `CSH2` (`swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`,
  `dressedSwapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`) and `CSH5`
  (`faithfulFormB_of_uvExit_cutMidSlab_heatBath_gap`) take the sublinear gauge-invariant
  heat-bath Poincaré bound `30000 * log(e + b * β * L^3) / L ≤ γ` (and in `CSH5`, the
  coarse blocking comparison `hblock_le`) as explicit hypotheses. Nothing in this file proves
  a heat-bath Poincaré lower bound above the strong-coupling Dobrushin window
  `18 * b * β ≤ 1 - γ₀` (`CSH3`, `β < 1 / (36 d)`).
* **Diffusive `z = 2` critical slowing down on unblocked fine lattices:** Along a UV scaling
  sequence `(β_m, L_m = 2^m M₀)` at fixed physical box size `ℓ_conf = L_m a_m`, single-link
  heat-bath updates advance fields by one fine lattice spacing per sweep (`z = 2`), so even a
  massive continuum mode has fine-lattice Dirichlet gap `(m_phys ℓ_conf)^2 / L_m^2 = Θ(4^{-m})`,
  which falls faster than `log(L_m) / L_m = Θ(m · 2^{-m})`. Unblocked fine-lattice `CSH2`
  alone therefore cannot cross `m → ∞`; multiscale UV blocking down to a fixed `m`-independent
  coarse scale `M₀` (`CSH5`) is mandatory.
* **Quantitative crossover gap:** Strong-coupling Dobrushin (`DressedDobrushinColdBase4D`,
  requiring `β_eff < 1 / (72 d)`) and single-link Bakry–Émery curvature positivity (which
  flips sign at the `SU(2)` antipode above `β = 1 / 6`, `HopfLiouvilleBianchi4D`) lie strictly
  at strong coupling, and `IntraBlockHessianDecay4D`'s conservative coercivity floor
  `1 / 46208` gives `nonTreeCTRate 8 ≈ 4.35 × 10^{-13}` (`r₀ ≈ 3.18 × 10^{12}`) without an
  `O(1)` cell-Hessian upgrade. Neither UV Schur extraction nor `CSH1`–`CSH5` carries the
  blocked theory or its spectral gap across the `β ~ O(1)` non-abelian crossover window.
* `(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CutSlabHeatBathCrossover4D

section Part1Scope
open MeasureTheory Finset
noncomputable section

section Definitions

variable {S : Type*} [Fintype S] [DecidableEq S]
  {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)

/-- Single-site heat-bath Dirichlet energy `∑ s, E_W[(f - E_W[f | s^c])^2]`. -/
def heatBathDirichlet (W : (S → G) → ℝ) (f : (S → G) → ℝ) : ℝ :=
  ∑ s : S, Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2)

/-- Gibbs variance `E_W[(f - E_W[f])^2]`. -/
def gibbsVar (W : (S → G) → ℝ) (f : (S → G) → ℝ) : ℝ :=
  Measure.gibbs μ W (fun ω ↦ (f ω - Measure.gibbs μ W f) ^ 2)

/-- Gibbs covariance `E_W[(f - E_W[f]) * (g - E_W[g])]`. -/
def gibbsCov (W : (S → G) → ℝ) (f g : (S → G) → ℝ) : ℝ :=
  Measure.gibbs μ W (fun ω ↦ (f ω - Measure.gibbs μ W f) * (g ω - Measure.gibbs μ W g))

/-- Uniform single-site heat-bath average `|S|⁻¹ ∑ s, condExp s f`. -/
def unifHeatBathStep (W : (S → G) → ℝ) (f : (S → G) → ℝ) (ω : S → G) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ s : S, Measure.condExp μ W s f ω

/-- Lazy single-site heat-bath step localized to a subset `A ⊆ S`:
    `(1 - |A| / (2 |S|)) f + (1 / (2 |S|)) ∑_{s ∈ A} condExp s f`. -/
def lazyBallStep (W : (S → G) → ℝ) (A : Finset S)
    (f : (S → G) → ℝ) (ω : S → G) : ℝ :=
  (1 - (A.card : ℝ) / (2 * (Fintype.card S : ℝ))) * f ω +
    (1 / (2 * (Fintype.card S : ℝ))) * ∑ s ∈ A, Measure.condExp μ W s f ω

/-- Full-volume lazy heat-bath step `(1/2) f + (1/2) unifHeatBathStep W f`. -/
def lazyHeatBathStep (W : (S → G) → ℝ) (f : (S → G) → ℝ) : (S → G) → ℝ :=
  lazyBallStep μ W Finset.univ f

/-- Adjacency-step operator `(adjStep C d) t = ∑ s, C s t * d s` (`Aperanton.CT`). -/
def adjStep (C : S → S → ℝ) (d : S → ℝ) (t : S) : ℝ :=
  Aperanton.CT C d t

end Definitions

/-! ### Private observable, expectation, and conditional-expectation algebra -/

lemma obs_const {S G : Type*} [MeasurableSpace G] (c : ℝ) :
    Measure.Obs (fun _ : S → G ↦ c) |c| :=
  ⟨measurable_const, fun _ ↦ le_rfl⟩

lemma obs_sub {S G : Type*} [MeasurableSpace G]
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.Obs (fun ω ↦ f ω - g ω) (Kf + Kg) :=
  ⟨hf.meas.sub hg.meas, fun ω ↦ (abs_sub _ _).trans (add_le_add (hf.bd ω) (hg.bd ω))⟩

lemma obs_add {S G : Type*} [MeasurableSpace G]
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.Obs (fun ω ↦ f ω + g ω) (Kf + Kg) :=
  ⟨hf.meas.add hg.meas, fun ω ↦ (abs_add_le _ _).trans (add_le_add (hf.bd ω) (hg.bd ω))⟩

lemma obs_smul {S G : Type*} [MeasurableSpace G]
    (c : ℝ) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (fun ω ↦ c * f ω) (|c| * Kf) :=
  ⟨measurable_const.mul hf.meas, fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bd ω) (abs_nonneg c)⟩

lemma obs_mul {S G : Type*} [Finite S] [MeasurableSpace G] [Nonempty G]
    {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.Obs (fun ω ↦ f ω * g ω) (Kf * Kg) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  refine ⟨hf.meas.mul hg.meas, fun ω ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf.bd ω) (hg.bd ω) (abs_nonneg _) hf.nonneg_K

lemma obs_sq {S G : Type*} [Finite S] [MeasurableSpace G] [Nonempty G]
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.Obs (fun ω ↦ f ω ^ 2) (Kf * Kf) := by
  simpa [sq] using obs_mul hf hf

lemma obs_finset_sum {S G ι : Type*} [MeasurableSpace G]
    (I : Finset ι) {F : ι → (S → G) → ℝ} {B : ι → ℝ}
    (hF : ∀ i ∈ I, Measure.Obs (F i) (B i)) :
    Measure.Obs (fun ω ↦ ∑ i ∈ I, F i ω) (∑ i ∈ I, B i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const, fun _ ↦ by simp⟩
  | @insert a J ha ih =>
    have ha_obs := hF a (Finset.mem_insert_self a J)
    have hJ_obs := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have hcomb := obs_add ha_obs hJ_obs
    refine ⟨?_, fun ω ↦ ?_⟩
    · simpa [Finset.sum_insert ha] using hcomb.meas
    · simpa [Finset.sum_insert ha] using hcomb.bd ω

lemma gibbs_const {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M) (c : ℝ) :
    Measure.gibbs μ W (fun _ ↦ c) = c := by
  classical
  unfold Measure.gibbs
  simp_rw [mul_comm _ c]
  rw [MeasureTheory.integral_const_mul, mul_div_assoc,
      div_self (Measure.integral_W_pos (μ := μ) hW).ne', mul_one]

lemma gibbs_add {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ} (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ f ω + g ω) =
      Measure.gibbs μ W f + Measure.gibbs μ W g := by
  classical
  have hng : Measure.Obs (fun ω ↦ -g ω) Kg :=
    ⟨hg.meas.neg, fun ω ↦ by rw [abs_neg]; exact hg.bd ω⟩
  have h1 := Measure.gibbs_sub (μ := μ) hW hf hng
  have h2 := Measure.gibbs_sub (μ := μ) hW (obs_const (S := S) (G := G) 0) hg
  rw [gibbs_const μ hW 0] at h2
  simp only [sub_neg_eq_add, zero_sub] at h1 h2
  linarith

lemma gibbs_smul {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G}
    (c : ℝ) (W : (S → G) → ℝ) (f : (S → G) → ℝ) :
    Measure.gibbs μ W (fun ω ↦ c * f ω) = c * Measure.gibbs μ W f := by
  unfold Measure.gibbs
  have hpt : (fun ω ↦ W ω * (c * f ω)) = fun ω ↦ c * (W ω * f ω) := by
    funext ω; ring
  rw [hpt, MeasureTheory.integral_const_mul, mul_div_assoc]

lemma gibbs_finset_sum {S ι : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    (I : Finset ι) {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {F : ι → (S → G) → ℝ} {B : ι → ℝ} (hF : ∀ i ∈ I, Measure.Obs (F i) (B i)) :
    Measure.gibbs μ W (fun ω ↦ ∑ i ∈ I, F i ω) =
      ∑ i ∈ I, Measure.gibbs μ W (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using gibbs_const μ hW 0
  | @insert a J ha ih =>
    have ha_obs := hF a (Finset.mem_insert_self a J)
    have hJ : ∀ i ∈ J, Measure.Obs (F i) (B i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hJ_obs := obs_finset_sum J hJ
    have hpt : (fun ω ↦ ∑ i ∈ insert a J, F i ω) =
        fun ω ↦ F a ω + ∑ i ∈ J, F i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hpt, gibbs_add hW ha_obs hJ_obs, ih hJ, Finset.sum_insert ha]

lemma gibbs_nonneg {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) (h0 : ∀ ω, 0 ≤ f ω) :
    0 ≤ Measure.gibbs μ W f := by
  classical
  exact Measure.le_gibbs_of_le (μ := μ) hW hf 0 h0

/-- Cauchy–Schwarz inequality in `L²(gibbs μ W)`, proved via discriminant nonpositivity. -/
theorem gibbs_cauchy_schwarz {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ} (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    (Measure.gibbs μ W (fun ω ↦ f ω * g ω)) ^ 2 ≤
      Measure.gibbs μ W (fun ω ↦ f ω ^ 2) * Measure.gibbs μ W (fun ω ↦ g ω ^ 2) := by
  classical
  set A := Measure.gibbs μ W (fun ω ↦ f ω ^ 2)
  set B := Measure.gibbs μ W (fun ω ↦ f ω * g ω)
  set C := Measure.gibbs μ W (fun ω ↦ g ω ^ 2)
  have hA0 : 0 ≤ A := gibbs_nonneg hW (obs_sq hf) (fun _ ↦ sq_nonneg _)
  have hC0 : 0 ≤ C := gibbs_nonneg hW (obs_sq hg) (fun _ ↦ sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hlin := obs_add (obs_smul t hf) hg
    have hnn : 0 ≤ Measure.gibbs μ W (fun ω ↦ (t * f ω + g ω) ^ 2) :=
      gibbs_nonneg hW (obs_sq hlin) (fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ (t * f ω + g ω) ^ 2) =
        fun ω ↦ t ^ 2 * (f ω ^ 2) + (2 * t * (f ω * g ω) + g ω ^ 2) := by
      funext ω; ring
    rw [hexp, gibbs_add hW (obs_smul (t ^ 2) (obs_sq hf))
          (obs_add (obs_smul (2 * t) (obs_mul hf hg)) (obs_sq hg)),
        gibbs_smul (t ^ 2) W _,
        gibbs_add hW (obs_smul (2 * t) (obs_mul hf hg)) (obs_sq hg),
        gibbs_smul (2 * t) W _] at hnn
    linarith
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · by_contra hcon
    have hBne : B ≠ 0 := by
      intro hBz
      rw [hBz, ← hAz] at hcon
      norm_num at hcon
    have hspec := hquad (-(C + 1) / (2 * B))
    rw [← hAz, zero_mul, zero_add] at hspec
    have hcalc : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
      field_simp [hBne]
      ring
    linarith
  · have hspec := hquad (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']
      ring
    rw [hcalc] at hspec
    have hmul := mul_le_mul_of_nonneg_left hspec hApos.le
    have hsimp : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by
      field_simp [hApos.ne']
    linarith

private lemma condExp_const {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) (c : ℝ) (ω : S → G) :
    Measure.condExp μ W s (fun _ ↦ c) ω = c := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma condExp_sub {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ f ω' - g ω') ω =
      Measure.condExp μ W s f ω - Measure.condExp μ W s g ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hif : Integrable (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
  have hig : Integrable (fun x ↦ Measure.cond μ W s ω x * g (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hg.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg.bd _)
  have hpt :
      (fun x ↦ Measure.cond μ W s ω x *
          (f (Function.update ω s x) - g (Function.update ω s x))) =
        fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x) -
          Measure.cond μ W s ω x * g (Function.update ω s x) := by
    funext x; ring
  rw [hpt, MeasureTheory.integral_sub hif hig]

private lemma condExp_add {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ f ω' + g ω') ω =
      Measure.condExp μ W s f ω + Measure.condExp μ W s g ω := by
  have hng : Measure.Obs (fun ω' ↦ -g ω') Kg :=
    ⟨hg.meas.neg, fun ω' ↦ by rw [abs_neg]; exact hg.bd ω'⟩
  have h1 := condExp_sub (μ := μ) hW s hf hng ω
  have h2 := condExp_sub (μ := μ) hW s (obs_const (S := S) (G := G) 0) hg ω
  rw [condExp_const (μ := μ) hW s 0 ω] at h2
  simp only [sub_neg_eq_add, zero_sub] at h1 h2
  linarith

private lemma condExp_eq_self_of_update_inv {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ}
    (hinv : ∀ ω g, f (Function.update ω s g) = f ω) (ω : S → G) :
    Measure.condExp μ W s f ω = f ω := by
  let _ : Fintype S := Fintype.ofFinite S
  unfold Measure.condExp
  have hpt : (fun g ↦ Measure.cond μ W s ω g * f (Function.update ω s g)) =
      fun g ↦ Measure.cond μ W s ω g * f ω := by
    funext g; rw [hinv ω g]
  rw [hpt, MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

private lemma condExp_pull_condExp {S : Type*} [DecidableEq S]
    {G : Type*} [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    (W : (S → G) → ℝ) (s : S) (f g : (S → G) → ℝ) (ω : S → G) :
    Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s f ω' * g ω') ω =
      Measure.condExp μ W s f ω * Measure.condExp μ W s g ω := by
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W s ω x *
        ((∫ y, Measure.cond μ W s (Function.update ω s x) y *
            f (Function.update (Function.update ω s x) s y) ∂μ) *
          g (Function.update ω s x))) =
      fun x ↦ (∫ y, Measure.cond μ W s ω y * f (Function.update ω s y) ∂μ) *
        (Measure.cond μ W s ω x * g (Function.update ω s x)) := by
    funext x
    have hc : Measure.cond μ W s (Function.update ω s x) = Measure.cond μ W s ω := by
      funext g'
      simp only [Measure.cond, Measure.zsite, Function.update_idem]
    rw [hc]
    simp only [Function.update_idem]
    ring
  rw [hpt, MeasureTheory.integral_const_mul]

private lemma abs_sub_condExp_le_osc {S : Type*} [Finite S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    {d : S → ℝ} (hd : Measure.OscBound f d) (s : S) (ω : S → G) :
    |f ω - Measure.condExp μ W s f ω| ≤ d s := by
  let _ : Fintype S := Fintype.ofFinite S
  have hint_f : Integrable (fun x ↦ Measure.cond μ W s ω x * f (Function.update ω s x)) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_bdd
      (hf.meas.comp (Measure.measurable_update_spin ω s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf.bd _)
  have hint_c : Integrable (fun x ↦ Measure.cond μ W s ω x * f ω) μ :=
    (Measure.cond_integrable (μ := μ) hW s ω).mul_const (f ω)
  have hrepr : f ω - Measure.condExp μ W s f ω =
      ∫ x, Measure.cond μ W s ω x * (f ω - f (Function.update ω s x)) ∂μ := by
    unfold Measure.condExp
    have h1 : f ω = ∫ x, Measure.cond μ W s ω x * f ω ∂μ := by
      rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]
    conv_lhs => rw [h1]
    rw [← MeasureTheory.integral_sub hint_c hint_f]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hrepr]
  calc |∫ x, Measure.cond μ W s ω x * (f ω - f (Function.update ω s x)) ∂μ|
      ≤ ∫ x, |Measure.cond μ W s ω x * (f ω - f (Function.update ω s x))| ∂μ :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, Measure.cond μ W s ω x * d s ∂μ := by
        apply MeasureTheory.integral_mono
        · exact (hint_c.sub hint_f).congr
            (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring) |>.abs
        · exact (Measure.cond_integrable (μ := μ) hW s ω).mul_const (d s)
        · intro x
          dsimp only
          rw [abs_mul, abs_of_nonneg (Measure.cond_nonneg (μ := μ) hW s ω x)]
          refine mul_le_mul_of_nonneg_left ?_ (Measure.cond_nonneg (μ := μ) hW s ω x)
          have hself : f ω = f (Function.update ω s (ω s)) := by simp
          rw [hself]
          exact hd s ω (ω s) x
    _ = d s := by
        rw [MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW s ω, one_mul]

/-- Exact self-adjointness and projection identity of `condExp μ W s` in `gibbs μ W`. -/
theorem gibbs_condExp_mul_eq {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
    (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg) :
    Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s f ω * Measure.condExp μ W s g ω) ∧
    Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s f ω * g ω) =
      Measure.gibbs μ W (fun ω ↦ f ω * Measure.condExp μ W s g ω) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcg := Measure.condExp_obs (μ := μ) hW s hg
  have h1 : Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s f ω * g ω) =
      Measure.gibbs μ W
        (Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s f ω' * g ω')) :=
    (Measure.gibbs_condExp (μ := μ) hW s (obs_mul hcf hg)).symm
  have hpt1 : Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s f ω' * g ω') =
      fun ω ↦ Measure.condExp μ W s f ω * Measure.condExp μ W s g ω :=
    funext (condExp_pull_condExp (μ := μ) W s f g)
  rw [hpt1] at h1
  have h2 : Measure.gibbs μ W (fun ω ↦ Measure.condExp μ W s g ω * f ω) =
      Measure.gibbs μ W
        (Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s g ω' * f ω')) :=
    (Measure.gibbs_condExp (μ := μ) hW s (obs_mul hcg hf)).symm
  have hpt2 : Measure.condExp μ W s (fun ω' ↦ Measure.condExp μ W s g ω' * f ω') =
      fun ω ↦ Measure.condExp μ W s g ω * Measure.condExp μ W s f ω :=
    funext (condExp_pull_condExp (μ := μ) W s g f)
  rw [hpt2] at h2
  refine ⟨h1, ?_⟩
  have hcommL : (fun ω ↦ f ω * Measure.condExp μ W s g ω) =
      fun ω ↦ Measure.condExp μ W s g ω * f ω := by funext ω; ring
  have hcommR : (fun ω ↦ Measure.condExp μ W s f ω * Measure.condExp μ W s g ω) =
      fun ω ↦ Measure.condExp μ W s g ω * Measure.condExp μ W s f ω := by funext ω; ring
  rw [hcommL, h2, ← hcommR, ← h1]

private lemma gibbs_sq_sub_condExp_sq {S : Type*} [Fintype S] [DecidableEq S]
    {G : Type*} [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (s : S) {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf) :
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ f ω ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) ∧
    Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) := by
  have hcf := Measure.condExp_obs (μ := μ) hW s hf
  have hcross := gibbs_condExp_mul_eq μ hW s hf hf
  have hexp1 : (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      fun ω ↦ (f ω ^ 2 + (Measure.condExp μ W s f ω) ^ 2) -
        2 * (Measure.condExp μ W s f ω * f ω) := by
    funext ω; ring
  have hcalc1 : Measure.gibbs μ W (fun ω ↦ (f ω - Measure.condExp μ W s f ω) ^ 2) =
      Measure.gibbs μ W (fun ω ↦ f ω ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) := by
    rw [hexp1,
        Measure.gibbs_sub (μ := μ) hW
          (obs_add (obs_sq hf) (obs_sq hcf)) (obs_smul 2 (obs_mul hcf hf)),
        gibbs_add hW (obs_sq hf) (obs_sq hcf), gibbs_smul 2 W _, hcross.1]
    ring
  have hexp2 : (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) =
      fun ω ↦ f ω ^ 2 - f ω * Measure.condExp μ W s f ω := by
    funext ω; ring
  have hcalc2 : Measure.gibbs μ W (fun ω ↦ f ω * (f ω - Measure.condExp μ W s f ω)) =
      Measure.gibbs μ W (fun ω ↦ f ω ^ 2) -
        Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s f ω) ^ 2) := by
    have hsq : (fun ω ↦ Measure.condExp μ W s f ω * Measure.condExp μ W s f ω) =
        fun ω ↦ (Measure.condExp μ W s f ω) ^ 2 := by funext ω; ring
    rw [hexp2, Measure.gibbs_sub (μ := μ) hW (obs_sq hf) (obs_mul hf hcf),
        ← hcross.2, hcross.1, hsq]
  exact ⟨hcalc1, hcalc1.trans hcalc2.symm⟩

private lemma heatBathDirichlet_eq_card_mul_sub {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {G : Type*} [MeasurableSpace G]
    (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    let u : (S → G) → ℝ := fun ω ↦ h ω - Measure.gibbs μ W h
    heatBathDirichlet μ W h =
      (Fintype.card S : ℝ) * (Measure.gibbs μ W (fun ω ↦ u ω ^ 2) -
        Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω)) := by
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set μh := Measure.gibbs μ W h
  set u : (S → G) → ℝ := fun ω ↦ h ω - μh
  have hu : Measure.Obs u (Kh + |μh|) := obs_sub hh (obs_const μh)
  unfold heatBathDirichlet
  have hterm : ∀ s : S,
      Measure.gibbs μ W (fun ω ↦ (h ω - Measure.condExp μ W s h ω) ^ 2) =
        Measure.gibbs μ W (fun ω ↦ u ω ^ 2) -
          Measure.gibbs μ W (fun ω ↦ u ω * Measure.condExp μ W s u ω) := by
    intro s
    have heq : (fun ω ↦ (h ω - Measure.condExp μ W s h ω) ^ 2) =
        fun ω ↦ (u ω - Measure.condExp μ W s u ω) ^ 2 := by
      funext ω
      dsimp only [u]
      rw [condExp_sub (μ := μ) hW s hh (obs_const μh) ω,
          condExp_const (μ := μ) hW s μh ω]
      ring
    rw [heq, (gibbs_sq_sub_condExp_sq (μ := μ) hW s hu).2]
    have hexp : (fun ω ↦ u ω * (u ω - Measure.condExp μ W s u ω)) =
        fun ω ↦ u ω ^ 2 - u ω * Measure.condExp μ W s u ω := by
      funext ω; ring
    rw [hexp, Measure.gibbs_sub (μ := μ) hW (obs_sq hu)
          (obs_mul hu (Measure.condExp_obs (μ := μ) hW s hu))]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum_u : Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        Measure.gibbs μ W (fun ω ↦ u ω * Measure.condExp μ W s u ω) := by
    unfold unifHeatBathStep
    have hpt :
        (fun ω ↦ u ω * ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, Measure.condExp μ W s u ω)) =
          fun ω ↦ (Fintype.card S : ℝ)⁻¹ *
            ∑ s : S, (u ω * Measure.condExp μ W s u ω) := by
      funext ω
      rw [← mul_assoc, mul_comm (u ω), mul_assoc, Finset.mul_sum]
    rw [hpt, gibbs_smul _ W _,
        gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul hu (Measure.condExp_obs (μ := μ) hW s hu))]
  rw [hsum_u]
  field_simp [hN_pos.ne']

/-! ### Row CSH3: Dobrushin interdependence supplies Poincaré inequality without `|S|` loss -/

/-- **CSH3 (`heatBathDirichlet_ge_of_interdep`):**
    Under `Measure.Interdep μ W C` with row sum `∀ s, ∑ t, C s t ≤ α` and `0 ≤ α ≤ 1`,
    every bounded observable `h` satisfies `(1 - α) * gibbsVar μ W h ≤ heatBathDirichlet μ W h`
    (proved by `2^m`-iterated self-adjoint Cauchy–Schwarz without the spectral theorem). -/
theorem heatBathDirichlet_ge_of_interdep
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hCW : Measure.Interdep μ W C)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hrow : ∀ s : S, ∑ t : S, C s t ≤ α)
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    (1 - α) * gibbsVar μ W h ≤ heatBathDirichlet μ W h := by
  have hcard_pos : 0 < Fintype.card S := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hcard_pos
  set μh := Measure.gibbs μ W h
  set u : (S → G) → ℝ := fun ω ↦ h ω - μh
  have hu : Measure.Obs u (Kh + |μh|) := obs_sub hh (obs_const μh)
  have hu_mean : Measure.gibbs μ W u = 0 := by
    change Measure.gibbs μ W (fun ω ↦ h ω - μh) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hh (obs_const μh), gibbs_const μ hW μh, sub_self]
  have hdir_u : heatBathDirichlet μ W h =
      (Fintype.card S : ℝ) * (Measure.gibbs μ W (fun ω ↦ u ω ^ 2) -
        Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω)) :=
    heatBathDirichlet_eq_card_mul_sub μ hW hh
  have hdir_nonneg : 0 ≤ heatBathDirichlet μ W h :=
    Finset.sum_nonneg fun s _ ↦
      gibbs_nonneg hW (obs_sq (obs_sub hh (Measure.condExp_obs (μ := μ) hW s hh)))
        (fun _ ↦ sq_nonneg _)
  set V := Measure.gibbs μ W (fun ω ↦ u ω ^ 2)
  have hV_eq : gibbsVar μ W h = V := rfl
  rw [hV_eq]
  rcases le_or_gt V 0 with hV0 | hVpos
  · have h1m : 0 ≤ 1 - α := by linarith
    have hnp : (1 - α) * V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1m hV0
    linarith
  · let T := unifHeatBathStep μ W
    have hT_obs : ∀ {f : (S → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → Measure.Obs (T f) Kf := by
      intro f Kf hf
      unfold T unifHeatBathStep
      have hsum := obs_finset_sum Finset.univ
        (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hf)
      refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      have hb := hsum.bd ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
      calc (Fintype.card S : ℝ)⁻¹ * |∑ s : S, Measure.condExp μ W s f ω|
          ≤ (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * Kf) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN_pos.le)
        _ = Kf := inv_mul_cancel_left₀ hN_pos.ne' Kf
    have hT_symm : ∀ {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg),
        Measure.gibbs μ W (fun ω ↦ T f ω * g ω) =
          Measure.gibbs μ W (fun ω ↦ f ω * T g ω) := by
      intro f g Kf Kg hf hg
      unfold T unifHeatBathStep
      have hL :
          (fun ω ↦ ((Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, Measure.condExp μ W s f ω) * g ω) =
            fun ω ↦ (Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, (Measure.condExp μ W s f ω * g ω) := by
        funext ω
        rw [mul_assoc, Finset.sum_mul]
      have hR :
          (fun ω ↦ f ω * ((Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, Measure.condExp μ W s g ω)) =
            fun ω ↦ (Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, (f ω * Measure.condExp μ W s g ω) := by
        funext ω
        rw [← mul_assoc, mul_comm (f ω), mul_assoc, Finset.mul_sum]
      rw [hL, hR, gibbs_smul _ W _, gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ obs_mul (Measure.condExp_obs (μ := μ) hW s hf) hg),
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ obs_mul hf (Measure.condExp_obs (μ := μ) hW s hg))]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ (gibbs_condExp_mul_eq μ hW s hf hg).2
    have hT_mean : ∀ {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf),
        Measure.gibbs μ W (T f) = Measure.gibbs μ W f := by
      intro f Kf hf
      unfold T unifHeatBathStep
      rw [gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hf)]
      simp_rw [Measure.gibbs_condExp (μ := μ) hW _ hf]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hN_pos.ne']
    have hT_iter_obs_gen : ∀ (k : ℕ) {f : (S → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → Measure.Obs (T^[k] f) Kf := by
      intro k
      induction k with
      | zero => intro f Kf hf; exact hf
      | succ k ih =>
        intro f Kf hf
        rw [Function.iterate_succ']
        exact hT_obs (ih hf)
    have hT_iter_obs : ∀ k : ℕ, Measure.Obs (T^[k] u) (Kh + |μh|) :=
      fun k ↦ hT_iter_obs_gen k hu
    have hT_iter_mean : ∀ k : ℕ, Measure.gibbs μ W (T^[k] u) = 0 := by
      intro k
      induction k with
      | zero => exact hu_mean
      | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply, hT_mean (hT_iter_obs k), ih]
    have hT_iter_symm : ∀ (k : ℕ) {f g : (S → G) → ℝ} {Kf Kg : ℝ}
        (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg),
        Measure.gibbs μ W (fun ω ↦ (T^[k] f) ω * g ω) =
          Measure.gibbs μ W (fun ω ↦ f ω * (T^[k] g) ω) := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro f g Kf Kg hf hg
        have hstepL : T^[k + 1] f = T (T^[k] f) := Function.iterate_succ_apply' T k f
        have hstepR : T^[k + 1] g = T^[k] (T g) := Function.iterate_succ_apply T k g
        rw [hstepL, hstepR, hT_symm (hT_iter_obs_gen k hf) hg, ih hf (hT_obs hg)]
    set K0 := 2 * (Kh + |μh|)
    have hd0 : Measure.OscBound u (fun _ : S ↦ K0) := by
      intro s ω g₁ g₂
      calc |u (Function.update ω s g₁) - u (Function.update ω s g₂)|
          ≤ |u (Function.update ω s g₁)| + |u (Function.update ω s g₂)| := abs_sub _ _
        _ ≤ (Kh + |μh|) + (Kh + |μh|) := add_le_add (hu.bd _) (hu.bd _)
        _ = K0 := by ring
    set ρ := 1 - (1 - α) / (Fintype.card S : ℝ)
    have hα_nonneg : 0 ≤ α := by
      obtain ⟨s₀⟩ : Nonempty S := inferInstance
      have h0 : (0 : ℝ) ≤ ∑ t : S, C s₀ t := Finset.sum_nonneg fun t _ ↦ hC0 s₀ t
      exact h0.trans (hrow s₀)
    have hρ_nonneg : 0 ≤ ρ := by
      dsimp only [ρ]
      have hdiv : (1 - α) / (Fintype.card S : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard_pos
        linarith
      linarith
    have hT_osc_step : ∀ {f : (S → G) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
        {d : S → ℝ} (hd : Measure.OscBound f d),
        ∃ d' : S → ℝ, Measure.OscBound (T f) d' ∧
          ∑ t : S, d' t ≤ ρ * ∑ t : S, d t := by
      intro f Kf hf d hd
      refine ⟨fun t ↦ (Fintype.card S : ℝ)⁻¹ * ∑ s : S, stepB C s d t, ?_, ?_⟩
      · intro t ω g₁ g₂
        unfold T unifHeatBathStep
        have hsub :
            (Fintype.card S : ℝ)⁻¹ *
                (∑ s : S, Measure.condExp μ W s f (Function.update ω t g₁)) -
              (Fintype.card S : ℝ)⁻¹ *
                (∑ s : S, Measure.condExp μ W s f (Function.update ω t g₂)) =
            (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
              (Measure.condExp μ W s f (Function.update ω t g₁) -
                Measure.condExp μ W s f (Function.update ω t g₂)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        exact Measure.oscBound_condExp hW C hCW hf d hd s t ω g₁ g₂
      · have hcomm : (∑ t : S, (Fintype.card S : ℝ)⁻¹ * ∑ s : S, stepB C s d t) =
            (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ t : S, stepB C s d t := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        rw [hcomm]
        have hinner : ∀ s : S,
            ∑ t : S, stepB C s d t ≤ (∑ t : S, d t) - (1 - α) * d s := by
          intro s
          have hd_nn := Measure.oscBound_nonneg hd s
          have hsplit : ∑ t : S, stepB C s d t =
              ∑ t ∈ Finset.univ.erase s, (d t + C s t * d s) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), stepB_self, zero_add]
            exact Finset.sum_congr rfl fun t ht ↦
              stepB_of_ne C s d (Finset.ne_of_mem_erase ht)
          rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
          have herase_d : ∑ t ∈ Finset.univ.erase s, d t = (∑ t : S, d t) - d s := by
            have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ s)
            linarith
          have herase_C : ∑ t ∈ Finset.univ.erase s, C s t ≤ α := by
            have h0 : 0 ≤ C s s := hC0 s s
            have hall := hrow s
            have := Finset.add_sum_erase Finset.univ (fun t ↦ C s t) (Finset.mem_univ s)
            linarith
          have hCmul : (∑ t ∈ Finset.univ.erase s, C s t) * d s ≤ α * d s :=
            mul_le_mul_of_nonneg_right herase_C hd_nn
          linarith
        have hsum_le : ∑ s : S, ∑ t : S, stepB C s d t ≤
            ∑ s : S, ((∑ t : S, d t) - (1 - α) * d s) :=
          Finset.sum_le_sum fun s _ ↦ hinner s
        calc (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ∑ t : S, stepB C s d t
            ≤ (Fintype.card S : ℝ)⁻¹ * ∑ s : S, ((∑ t : S, d t) - (1 - α) * d s) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
          _ = ρ * ∑ t : S, d t := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  ← Finset.mul_sum]
              dsimp only [ρ]
              field_simp [hN_pos.ne']
    have hT_iter_osc : ∀ k : ℕ, ∃ d : S → ℝ,
        Measure.OscBound (T^[k] u) d ∧
          ∑ t : S, d t ≤ ρ ^ k * ((Fintype.card S : ℝ) * K0) := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun _ ↦ K0, hd0, ?_⟩
        simp [Finset.sum_const, nsmul_eq_mul]
      | succ k ih =>
        obtain ⟨d, hd, hsum⟩ := ih
        obtain ⟨d', hd', hsum'⟩ := hT_osc_step (hT_iter_obs k) hd
        refine ⟨d', ?_, ?_⟩
        · rwa [Function.iterate_succ_apply']
        · calc ∑ t : S, d' t ≤ ρ * ∑ t : S, d t := hsum'
            _ ≤ ρ * (ρ ^ k * ((Fintype.card S : ℝ) * K0)) :=
                mul_le_mul_of_nonneg_left hsum hρ_nonneg
            _ = ρ ^ (k + 1) * ((Fintype.card S : ℝ) * K0) := by rw [pow_succ']; ring
    have hT_sup : ∀ (k : ℕ) (ω : S → G),
        |(T^[k] u) ω| ≤ ρ ^ k * ((Fintype.card S : ℝ) * K0) := by
      intro k ω
      obtain ⟨d, hd, hsum⟩ := hT_iter_osc k
      have hm0 := hT_iter_mean k
      have hhi : (T^[k] u) ω ≤ ∑ t : S, d t := by
        have hpt : ∀ ω' : S → G, (T^[k] u) ω - ∑ t : S, d t ≤ (T^[k] u) ω' := by
          intro ω'
          have := (abs_le.mp (Measure.abs_sub_le_sum_osc (T^[k] u) d hd ω ω')).2
          linarith
        have hle := Measure.le_gibbs_of_le (μ := μ) hW (hT_iter_obs k) _ hpt
        linarith
      have hlo : -(∑ t : S, d t) ≤ (T^[k] u) ω := by
        have hpt : ∀ ω' : S → G, (T^[k] u) ω' ≤ (T^[k] u) ω + ∑ t : S, d t := by
          intro ω'
          have := (abs_le.mp (Measure.abs_sub_le_sum_osc (T^[k] u) d hd ω' ω)).2
          linarith
        have hle := Measure.gibbs_le_of_le (μ := μ) hW (hT_iter_obs k) _ hpt
        linarith
      exact (abs_le.mpr ⟨hlo, hhi⟩).trans hsum
    let a : ℕ → ℝ := fun m ↦ Measure.gibbs μ W (fun ω ↦ u ω * (T^[2 ^ m] u) ω)
    have ha0_nonneg : 0 ≤ a 0 := by
      change 0 ≤ Measure.gibbs μ W (fun ω ↦ u ω * T u ω)
      unfold T unifHeatBathStep
      have hpt :
          (fun ω ↦ u ω * ((Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, Measure.condExp μ W s u ω)) =
            fun ω ↦ (Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, (u ω * Measure.condExp μ W s u ω) := by
        funext ω
        rw [← mul_assoc, mul_comm (u ω), mul_assoc, Finset.mul_sum]
      rw [hpt, gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ obs_mul hu (Measure.condExp_obs (μ := μ) hW s hu))]
      refine mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun s _ ↦ ?_)
      have hcs := gibbs_condExp_mul_eq μ hW s hu hu
      rw [← hcs.2, hcs.1]
      have hsq_eq :
          (fun ω ↦ Measure.condExp μ W s u ω * Measure.condExp μ W s u ω) =
            fun ω ↦ (Measure.condExp μ W s u ω) ^ 2 := by
        funext ω; ring
      rw [hsq_eq]
      exact gibbs_nonneg hW
        (obs_sq (Measure.condExp_obs (μ := μ) hW s hu)) (fun _ ↦ sq_nonneg _)
    have ha_step : ∀ m : ℕ, (a m) ^ 2 ≤ V * a (m + 1) := by
      intro m
      have hcs := gibbs_cauchy_schwarz μ hW hu (hT_iter_obs (2 ^ m))
      have hsym := hT_iter_symm (2 ^ m) hu (hT_iter_obs (2 ^ m))
      have hcomp : T^[2 ^ m] (T^[2 ^ m] u) = T^[2 ^ (m + 1)] u := by
        rw [← Function.iterate_add_apply, ← two_mul, pow_succ']
      have heq : Measure.gibbs μ W (fun ω ↦ ((T^[2 ^ m] u) ω) ^ 2) = a (m + 1) := by
        have hsq : (fun ω ↦ ((T^[2 ^ m] u) ω) ^ 2) =
            fun ω ↦ (T^[2 ^ m] u) ω * (T^[2 ^ m] u) ω := by funext ω; ring
        rw [hsq, hsym, hcomp]
      simpa [a, V, heq] using hcs
    have ha_pow : ∀ m : ℕ, (a 0 / V) ^ (2 ^ m) ≤ a m / V := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hdiv0 : 0 ≤ (a 0 / V) ^ (2 ^ m) :=
          pow_nonneg (div_nonneg ha0_nonneg hVpos.le) _
        have hsq := pow_le_pow_left₀ hdiv0 ih 2
        have hstep_div : (a m / V) ^ 2 ≤ a (m + 1) / V := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hVpos 2) hVpos]
          have := mul_le_mul_of_nonneg_right (ha_step m) hVpos.le
          linarith [sq V]
        calc (a 0 / V) ^ (2 ^ (m + 1)) = ((a 0 / V) ^ (2 ^ m)) ^ 2 := by
              rw [pow_succ, pow_mul]
          _ ≤ (a m / V) ^ 2 := hsq
          _ ≤ a (m + 1) / V := hstep_div
    have ha0_le : a 0 / V ≤ ρ := by
      by_contra hgt
      replace hgt : ρ < a 0 / V := not_le.mp hgt
      set M_const := (Kh + |μh|) * ((Fintype.card S : ℝ) * K0) / V + 1
      rcases eq_or_lt_of_le hρ_nonneg with hρz | hρpos
      · have ha1_bd : |a 1| ≤ (Kh + |μh|) * (ρ ^ 2 * ((Fintype.card S : ℝ) * K0)) := by
          dsimp only [a]
          refine Measure.abs_gibbs_le (μ := μ) hW (obs_mul hu (hT_iter_obs 2)) _ fun ω ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hu.bd ω) (hT_sup 2 ω) (abs_nonneg _)
            (by linarith [hh.nonneg_K, abs_nonneg μh])
        rw [← hρz] at ha1_bd
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
          abs_nonpos_iff] at ha1_bd
        have hp1 := ha_pow 1
        rw [ha1_bd, zero_div] at hp1
        have hpos_pow : 0 < (a 0 / V) ^ 2 := pow_pos (by linarith) 2
        linarith
      · set r := (a 0 / V) / ρ
        have hr1 : 1 < r := (one_lt_div hρpos).mpr hgt
        have hbdd : ∀ m : ℕ, r ^ (2 ^ m) ≤ M_const := by
          intro m
          have ham_bd : a m ≤
              (Kh + |μh|) * (ρ ^ (2 ^ m) * ((Fintype.card S : ℝ) * K0)) := by
            have habs : |a m| ≤
                (Kh + |μh|) * (ρ ^ (2 ^ m) * ((Fintype.card S : ℝ) * K0)) := by
              dsimp only [a]
              refine Measure.abs_gibbs_le (μ := μ) hW
                (obs_mul hu (hT_iter_obs (2 ^ m))) _ fun ω ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hu.bd ω) (hT_sup (2 ^ m) ω) (abs_nonneg _)
                (by linarith [hh.nonneg_K, abs_nonneg μh])
            exact (le_abs_self _).trans habs
          have hdiv_le : (a m / V) / (ρ ^ (2 ^ m)) ≤ M_const := by
            have hρm_pos : 0 < ρ ^ (2 ^ m) := pow_pos hρpos _
            rw [div_le_iff₀ hρm_pos, div_le_iff₀ hVpos]
            dsimp only [M_const]
            have hcalc :
                ((Kh + |μh|) * ((Fintype.card S : ℝ) * K0) / V + 1) * ρ ^ (2 ^ m) * V =
                  (Kh + |μh|) * (ρ ^ (2 ^ m) * ((Fintype.card S : ℝ) * K0)) +
                    ρ ^ (2 ^ m) * V := by
              field_simp [hVpos.ne']
            linarith [mul_pos hρm_pos hVpos]
          calc r ^ (2 ^ m) = (a 0 / V) ^ (2 ^ m) / ρ ^ (2 ^ m) := div_pow _ _ _
            _ ≤ (a m / V) / ρ ^ (2 ^ m) :=
                div_le_div_of_nonneg_right (ha_pow m) (pow_nonneg hρpos.le _)
            _ ≤ M_const := hdiv_le
        obtain ⟨n₀, hn₀⟩ :=
          ((tendsto_pow_atTop_atTop_of_one_lt hr1).eventually_gt_atTop M_const).exists
        have hlt_pow : n₀ < 2 ^ n₀ := Nat.lt_two_pow_self
        have hle_n₀ : r ^ n₀ ≤ r ^ (2 ^ n₀) := pow_le_pow_right₀ hr1.le hlt_pow.le
        linarith [hbdd n₀]
    have ha0_mul : a 0 ≤ ρ * V := (div_le_iff₀ hVpos).mp ha0_le
    have ha0_def : a 0 = Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω) := rfl
    rw [ha0_def] at ha0_mul
    rw [hdir_u]
    have hfin : (Fintype.card S : ℝ) * (V - ρ * V) = (1 - α) * V := by
      dsimp only [ρ]
      field_simp [hN_pos.ne']
      ring
    have hmul_le :
        (Fintype.card S : ℝ) * (V - ρ * V) ≤
          (Fintype.card S : ℝ) *
            (V - Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left ha0_mul V) hN_pos.le
    linarith

/-! ### Row CSH2: Lazy heat-bath contraction and `β`-free Lieb–Robinson covariance decay -/

lemma lazyHeatBathStep_eq {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    (W : (S → G) → ℝ) (f : (S → G) → ℝ) (ω : S → G) :
    lazyHeatBathStep μ W f ω =
      (1 / 2 : ℝ) * f ω + (1 / 2 : ℝ) * unifHeatBathStep μ W f ω := by
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold lazyHeatBathStep lazyBallStep unifHeatBathStep
  rw [Finset.card_univ]
  field_simp [hN_pos.ne']
  ring

private lemma finset_sq_sum_le_card_mul_sum_sq {S : Type*} [Fintype S] (x : S → ℝ) :
    (∑ s : S, x s) ^ 2 ≤ (Fintype.card S : ℝ) * ∑ s : S, (x s) ^ 2 := by
  have hnn : 0 ≤ ∑ s : S, ∑ t : S, (x s - x t) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  have hexp : (∑ s : S, ∑ t : S, (x s - x t) ^ 2) =
      2 * ((Fintype.card S : ℝ) * ∑ s : S, (x s) ^ 2 - (∑ s : S, x s) ^ 2) := by
    have hinner : ∀ s : S, ∑ t : S, (x s - x t) ^ 2 =
        (Fintype.card S : ℝ) * (x s) ^ 2 - 2 * x s * (∑ t : S, x t) +
          ∑ t : S, (x t) ^ 2 := by
      intro s
      have hpt : ∀ t : S, (x s - x t) ^ 2 = ((x s) ^ 2 - 2 * x s * x t) + (x t) ^ 2 :=
        fun t ↦ by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmid : (∑ s : S, 2 * x s * ∑ t : S, x t) = 2 * (∑ s : S, x s) ^ 2 := by
      have h1 : (fun s : S ↦ 2 * x s * ∑ t : S, x t) =
          fun s : S ↦ (2 * ∑ t : S, x t) * x s := by funext s; ring
      rw [h1, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

private lemma lazyHeatBathStep_sq_le {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {u : (S → G) → ℝ} {Ku : ℝ} (hu : Measure.Obs u Ku) (hmean : Measure.gibbs μ W u = 0) :
    Measure.gibbs μ W (fun ω ↦ (lazyHeatBathStep μ W u ω) ^ 2) ≤
      Measure.gibbs μ W (fun ω ↦ u ω ^ 2) -
        (2 * (Fintype.card S : ℝ))⁻¹ * heatBathDirichlet μ W u := by
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_obs : Measure.Obs (unifHeatBathStep μ W u) Ku := by
    unfold unifHeatBathStep
    have hsum := obs_finset_sum Finset.univ
      (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hu)
    refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hb := hsum.bd ω
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    calc (Fintype.card S : ℝ)⁻¹ * |∑ s : S, Measure.condExp μ W s u ω|
        ≤ (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * Ku) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN_pos.le)
      _ = Ku := inv_mul_cancel_left₀ hN_pos.ne' Ku
  have hT_sq_le : Measure.gibbs μ W (fun ω ↦ (unifHeatBathStep μ W u ω) ^ 2) ≤
      Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω) := by
    have hpt : ∀ ω : S → G, (unifHeatBathStep μ W u ω) ^ 2 ≤
        (Fintype.card S : ℝ)⁻¹ * ∑ s : S, (Measure.condExp μ W s u ω) ^ 2 := by
      intro ω
      unfold unifHeatBathStep
      rw [mul_pow]
      have hcs := finset_sq_sum_le_card_mul_sum_sq (fun s : S ↦ Measure.condExp μ W s u ω)
      calc ((Fintype.card S : ℝ)⁻¹) ^ 2 * (∑ s : S, Measure.condExp μ W s u ω) ^ 2
          ≤ ((Fintype.card S : ℝ)⁻¹) ^ 2 *
              ((Fintype.card S : ℝ) * ∑ s : S, (Measure.condExp μ W s u ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (Fintype.card S : ℝ)⁻¹ * ∑ s : S, (Measure.condExp μ W s u ω) ^ 2 := by
            field_simp [hN_pos.ne']
    have hrhs_obs := obs_smul (Fintype.card S : ℝ)⁻¹
      (obs_finset_sum Finset.univ (fun s _ ↦ obs_sq (Measure.condExp_obs (μ := μ) hW s hu)))
    have hdiff_nn : 0 ≤ Measure.gibbs μ W
        (fun ω ↦ (Fintype.card S : ℝ)⁻¹ * (∑ s : S, (Measure.condExp μ W s u ω) ^ 2) -
          (unifHeatBathStep μ W u ω) ^ 2) :=
      gibbs_nonneg hW (obs_sub hrhs_obs (obs_sq hT_obs)) (fun ω ↦ sub_nonneg.mpr (hpt ω))
    rw [Measure.gibbs_sub (μ := μ) hW hrhs_obs (obs_sq hT_obs),
        gibbs_smul _ W _,
        gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_sq (Measure.condExp_obs (μ := μ) hW s hu))] at hdiff_nn
    have hsum_eq : (∑ s : S, Measure.gibbs μ W (fun ω ↦ (Measure.condExp μ W s u ω) ^ 2)) =
        ∑ s : S, Measure.gibbs μ W (fun ω ↦ u ω * Measure.condExp μ W s u ω) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcs := gibbs_condExp_mul_eq μ hW s hu hu
      have hsq : (fun ω ↦ (Measure.condExp μ W s u ω) ^ 2) =
          fun ω ↦ Measure.condExp μ W s u ω * Measure.condExp μ W s u ω := by
        funext ω; ring
      rw [hsq, ← hcs.1, hcs.2]
    have hunif_eq : Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω) =
        (Fintype.card S : ℝ)⁻¹ *
          ∑ s : S, Measure.gibbs μ W (fun ω ↦ u ω * Measure.condExp μ W s u ω) := by
      unfold unifHeatBathStep
      have h1 :
          (fun ω ↦ u ω * ((Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, Measure.condExp μ W s u ω)) =
            fun ω ↦ (Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, (u ω * Measure.condExp μ W s u ω) := by
        funext ω
        rw [← mul_assoc, mul_comm (u ω), mul_assoc, Finset.mul_sum]
      rw [h1, gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ obs_mul hu (Measure.condExp_obs (μ := μ) hW s hu))]
    rw [hsum_eq, ← hunif_eq] at hdiff_nn
    linarith
  have hexp_lazy : (fun ω ↦ (lazyHeatBathStep μ W u ω) ^ 2) =
      fun ω ↦ ((1 / 4 : ℝ) * u ω ^ 2 + (1 / 2 : ℝ) * (u ω * unifHeatBathStep μ W u ω)) +
        (1 / 4 : ℝ) * (unifHeatBathStep μ W u ω) ^ 2 := by
    funext ω
    rw [lazyHeatBathStep_eq]
    ring
  rw [hexp_lazy,
      gibbs_add hW
        (obs_add (obs_smul (1 / 4) (obs_sq hu)) (obs_smul (1 / 2) (obs_mul hu hT_obs)))
        (obs_smul (1 / 4) (obs_sq hT_obs)),
      gibbs_add hW (obs_smul (1 / 4) (obs_sq hu)) (obs_smul (1 / 2) (obs_mul hu hT_obs)),
      gibbs_smul (1 / 4) W _, gibbs_smul (1 / 2) W _, gibbs_smul (1 / 4) W _]
  have hdir : heatBathDirichlet μ W u =
      (Fintype.card S : ℝ) *
        (Measure.gibbs μ W (fun ω ↦ (u ω - Measure.gibbs μ W u) ^ 2) -
          Measure.gibbs μ W
            (fun ω ↦ (u ω - Measure.gibbs μ W u) *
              unifHeatBathStep μ W (fun ω' ↦ u ω' - Measure.gibbs μ W u) ω)) :=
    heatBathDirichlet_eq_card_mul_sub μ hW hu
  simp_rw [hmean, sub_zero] at hdir
  have hdir_nn : 0 ≤ heatBathDirichlet μ W u :=
    Finset.sum_nonneg fun s _ ↦
      gibbs_nonneg hW (obs_sq (obs_sub hu (Measure.condExp_obs (μ := μ) hW s hu)))
        (fun _ ↦ sq_nonneg _)
  have hdir_div : Measure.gibbs μ W (fun ω ↦ u ω ^ 2) -
      Measure.gibbs μ W (fun ω ↦ u ω * unifHeatBathStep μ W u ω) =
        (Fintype.card S : ℝ)⁻¹ * heatBathDirichlet μ W u := by
    rw [hdir, inv_mul_cancel_left₀ hN_pos.ne']
  have hhalf_le : (2 * (Fintype.card S : ℝ))⁻¹ * heatBathDirichlet μ W u ≤
      (3 / 4 : ℝ) * ((Fintype.card S : ℝ)⁻¹ * heatBathDirichlet μ W u) := by
    have hpos_inv : 0 ≤ (Fintype.card S : ℝ)⁻¹ * heatBathDirichlet μ W u :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) hdir_nn
    have hrew : (2 * (Fintype.card S : ℝ))⁻¹ * heatBathDirichlet μ W u =
        (1 / 2 : ℝ) * ((Fintype.card S : ℝ)⁻¹ * heatBathDirichlet μ W u) := by ring
    linarith
  linarith

private lemma sum_range_choose_cast (m k : ℕ) :
    (∑ n ∈ Finset.range m, if k ≤ n then (n.choose k : ℝ) else 0) =
      (m.choose (k + 1) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      have hsucc : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
        Nat.choose_succ_succ m k
      have hcomm : m.choose (k + 1) + m.choose k = (m + 1).choose (k + 1) := by omega
      exact_mod_cast hcomm
    · simp only [hkm, ↓reduceIte, add_zero]
      have hlt : m < k := Nat.lt_of_not_ge hkm
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt),
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]

private def lazyOscVec {S : Type*} [Fintype S] (C : S → S → ℝ) (n : ℕ)
    (df : S → ℝ) (t : S) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k * Aperanton.CTpow C k df t

private lemma lazyOscVec_step {S : Type*} [Fintype S] (C : S → S → ℝ) (n : ℕ)
    (df : S → ℝ) (t : S) :
    lazyOscVec C n df t +
        (2 * (Fintype.card S : ℝ))⁻¹ * Aperanton.CT C (lazyOscVec C n df) t =
      lazyOscVec C (n + 1) df t := by
  set q : ℝ := (2 * (Fintype.card S : ℝ))⁻¹
  have hCT : Aperanton.CT C (lazyOscVec C n df) t =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * q ^ k * Aperanton.CTpow C (k + 1) df t := by
    unfold Aperanton.CT lazyOscVec
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun s _ ↦
          show C s t * ((n.choose k : ℝ) * q ^ k * Aperanton.CTpow C k df s) =
            ((n.choose k : ℝ) * q ^ k) * (C s t * Aperanton.CTpow C k df s) by ring,
        ← Finset.mul_sum]
    rfl
  rw [hCT, Finset.mul_sum]
  unfold lazyOscVec
  have hshift1 :
      ∑ k ∈ Finset.range (n + 2), (n.choose k : ℝ) * q ^ k * Aperanton.CTpow C k df t =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ k * Aperanton.CTpow C k df t := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, zero_mul, add_zero]
  have hshift2 :
      (∑ k ∈ Finset.range (n + 1),
          q * ((n.choose k : ℝ) * q ^ k * Aperanton.CTpow C (k + 1) df t)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * q ^ (k + 1) * Aperanton.CTpow C (k + 1) df t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hshift2, ← hshift1]
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Aperanton.CTpow]
  have hcomb :
      (∑ k ∈ Finset.range (n + 1),
          (n.choose (k + 1) : ℝ) * q ^ (k + 1) * Aperanton.CT C (Aperanton.CTpow C k df) t) +
        df t +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * q ^ (k + 1) * Aperanton.CT C (Aperanton.CTpow C k df) t) =
      (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) + (n.choose (k + 1) : ℝ)) *
            q ^ (k + 1) * Aperanton.CT C (Aperanton.CTpow C k df) t) + df t := by
    rw [add_right_comm _ (df t), ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcomb]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_succ_succ n k
  rw [hch]

/-- **CSH2 (`gibbsCov_le_of_lazyHeatBath_gap_and_rangeOne`):**
    `β`-free and `S^3`-free Lieb–Robinson covariance decay for `lazyHeatBathStep` over any
    `RangeOne C φ` interaction graph of row degree `Δ_deg ≥ 1`, restricted to any
    `lazyHeatBathStep`-invariant observable class `Inv` carrying Poincaré constant `γ ≥ 0`. -/
theorem gibbsCov_le_of_lazyHeatBath_gap_and_rangeOne
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {W : (S → G) → ℝ} {m₀ M₀ : ℝ} (hW : Measure.Weight W m₀ M₀)
    (C : S → S → ℝ) (hC0 : ∀ s t, 0 ≤ C s t) (hCW : Measure.Interdep μ W C)
    {Δ_deg : ℝ} (hΔ1 : 1 ≤ Δ_deg) (hrow : ∀ s : S, ∑ t : S, C s t ≤ Δ_deg)
    (φ : S → ℕ) (hrange : RangeOne C φ)
    (Inv : ((S → G) → ℝ) → Prop)
    (hInv_sub_const : ∀ {u : (S → G) → ℝ} (c : ℝ), Inv u → Inv (fun ω ↦ u ω - c))
    (hInv_lazy : ∀ {u : (S → G) → ℝ}, Inv u → Inv (lazyHeatBathStep μ W u))
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hgap : ∀ {u : (S → G) → ℝ} {Ku : ℝ},
      Measure.Obs u Ku → Inv u → γ * gibbsVar μ W u ≤ heatBathDirichlet μ W u)
    {f g : (S → G) → ℝ} {Kf Kg : ℝ} (hf : Measure.Obs f Kf) (hg : Measure.Obs g Kg)
    (hf_inv : Inv f)
    {df : S → ℝ} (hdf : Measure.OscBound f df)
    (a R : ℕ) (hdf_supp : ∀ s : S, a < φ s → df s = 0)
    (B_G : Finset S)
    (hg_supp : ∀ s : S, s ∉ B_G →
      ∀ (ω : S → G) (x : G), g (Function.update ω s x) = g ω)
    (hsep : ∀ t ∈ B_G, a + R < φ t) :
    |gibbsCov μ W f g| ≤
      2 * Kf * Kg * Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg)) +
        Kg * (∑ s : S, df s) * Δ_deg⁻¹ * Real.exp (-((R : ℝ) + 2) / 2) := by
  have hcard_pos : 0 < Fintype.card S := Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hcard_pos
  have h1_le_N : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard_pos
  have hΔ_pos : 0 < Δ_deg := lt_of_lt_of_le zero_lt_one hΔ1
  set γ₁ := min γ 2
  have hγ₁_nn : 0 ≤ γ₁ := le_min hγ0 (by norm_num)
  have hγ₁_le2 : γ₁ ≤ 2 := min_le_right _ _
  have hγ₁_le : γ₁ ≤ γ := min_le_left _ _
  set μf := Measure.gibbs μ W f
  set μg := Measure.gibbs μ W g
  set f₀ : (S → G) → ℝ := fun ω ↦ f ω - μf
  set g₀ : (S → G) → ℝ := fun ω ↦ g ω - μg
  have hf₀_obs : Measure.Obs f₀ (Kf + |μf|) := obs_sub hf (obs_const μf)
  have hg₀_obs : Measure.Obs g₀ (Kg + |μg|) := obs_sub hg (obs_const μg)
  have hf₀_mean : Measure.gibbs μ W f₀ = 0 := by
    change Measure.gibbs μ W (fun ω ↦ f ω - μf) = 0
    rw [Measure.gibbs_sub (μ := μ) hW hf (obs_const μf), gibbs_const μ hW μf, sub_self]
  have hf₀_inv : Inv f₀ := hInv_sub_const μf hf_inv
  have hf₀_osc : Measure.OscBound f₀ df := by
    intro s ω g₁ g₂
    simpa [f₀] using hdf s ω g₁ g₂
  have hdf_nn : ∀ s : S, 0 ≤ df s := fun s ↦ Measure.oscBound_nonneg hdf s
  let L_step := lazyHeatBathStep μ W
  have hL_obs : ∀ {u : (S → G) → ℝ} {Ku : ℝ},
      Measure.Obs u Ku → Measure.Obs (L_step u) Ku := by
    intro u Ku hu
    have hT_obs : Measure.Obs (unifHeatBathStep μ W u) Ku := by
      unfold unifHeatBathStep
      have hsum := obs_finset_sum Finset.univ
        (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hu)
      refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      have hb := hsum.bd ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
      calc (Fintype.card S : ℝ)⁻¹ * |∑ s : S, Measure.condExp μ W s u ω|
          ≤ (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * Ku) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN_pos.le)
        _ = Ku := inv_mul_cancel_left₀ hN_pos.ne' Ku
    have heq : L_step u =
        fun ω ↦ (1 / 2 : ℝ) * u ω + (1 / 2 : ℝ) * unifHeatBathStep μ W u ω :=
      funext (lazyHeatBathStep_eq μ W u)
    rw [heq]
    have hcomb := obs_add (obs_smul (1 / 2 : ℝ) hu) (obs_smul (1 / 2 : ℝ) hT_obs)
    refine ⟨hcomb.meas, fun ω ↦ (hcomb.bd ω).trans ?_⟩
    norm_num
    linarith
  have hL_mean : ∀ {u : (S → G) → ℝ} {Ku : ℝ} (hu : Measure.Obs u Ku),
      Measure.gibbs μ W (L_step u) = Measure.gibbs μ W u := by
    intro u Ku hu
    have hT_obs : Measure.Obs (unifHeatBathStep μ W u) Ku := by
      unfold unifHeatBathStep
      have hsum := obs_finset_sum Finset.univ
        (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hu)
      refine ⟨measurable_const.mul hsum.meas, fun ω ↦ ?_⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      have hb := hsum.bd ω
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
      calc (Fintype.card S : ℝ)⁻¹ * |∑ s : S, Measure.condExp μ W s u ω|
          ≤ (Fintype.card S : ℝ)⁻¹ * ((Fintype.card S : ℝ) * Ku) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN_pos.le)
        _ = Ku := inv_mul_cancel_left₀ hN_pos.ne' Ku
    have heq : L_step u =
        fun ω ↦ (1 / 2 : ℝ) * u ω + (1 / 2 : ℝ) * unifHeatBathStep μ W u ω :=
      funext (lazyHeatBathStep_eq μ W u)
    rw [heq, gibbs_add hW (obs_smul (1 / 2) hu) (obs_smul (1 / 2) hT_obs),
        gibbs_smul (1 / 2) W _, gibbs_smul (1 / 2) W _]
    have hunif : Measure.gibbs μ W (unifHeatBathStep μ W u) = Measure.gibbs μ W u := by
      unfold unifHeatBathStep
      rw [gibbs_smul _ W _,
          gibbs_finset_sum Finset.univ hW
            (fun s _ ↦ Measure.condExp_obs (μ := μ) hW s hu)]
      simp_rw [Measure.gibbs_condExp (μ := μ) hW _ hu]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hN_pos.ne']
    rw [hunif]
    ring
  have hiter_obs : ∀ n : ℕ, Measure.Obs (L_step^[n] f₀) (Kf + |μf|) := by
    intro n
    induction n with
    | zero => exact hf₀_obs
    | succ n ih => rw [Function.iterate_succ']; exact hL_obs ih
  have hiter_mean : ∀ n : ℕ, Measure.gibbs μ W (L_step^[n] f₀) = 0 := by
    intro n
    induction n with
    | zero => exact hf₀_mean
    | succ n ih => rw [Function.iterate_succ', Function.comp_apply, hL_mean (hiter_obs n), ih]
  have hiter_inv : ∀ n : ℕ, Inv (L_step^[n] f₀) := by
    intro n
    induction n with
    | zero => exact hf₀_inv
    | succ n ih => rw [Function.iterate_succ']; exact hInv_lazy ih
  have hiter_osc : ∀ n : ℕ, Measure.OscBound (L_step^[n] f₀) (lazyOscVec C n df) := by
    intro n
    induction n with
    | zero =>
      have h0 : lazyOscVec C 0 df = df := by
        funext t
        simp [lazyOscVec, Aperanton.CTpow]
      rw [h0]
      exact hf₀_osc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro t ω g₁ g₂
      have hv_nn : ∀ s : S, 0 ≤ lazyOscVec C n df s := fun s ↦ Measure.oscBound_nonneg ih s
      dsimp only [L_step]
      rw [lazyHeatBathStep_eq, lazyHeatBathStep_eq]
      have hsplit :
          ((1 / 2 : ℝ) * (L_step^[n] f₀) (Function.update ω t g₁) +
              (1 / 2 : ℝ) * unifHeatBathStep μ W (L_step^[n] f₀) (Function.update ω t g₁)) -
            ((1 / 2 : ℝ) * (L_step^[n] f₀) (Function.update ω t g₂) +
              (1 / 2 : ℝ) * unifHeatBathStep μ W (L_step^[n] f₀) (Function.update ω t g₂)) =
          (1 / 2 : ℝ) *
              ((L_step^[n] f₀) (Function.update ω t g₁) -
                (L_step^[n] f₀) (Function.update ω t g₂)) +
            (2 * (Fintype.card S : ℝ))⁻¹ * ∑ s : S,
              (Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₁) -
                Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₂)) := by
        unfold unifHeatBathStep
        have hsub_sum :
            (∑ s : S,
                (Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₁) -
                  Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₂))) =
              (∑ s : S, Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₁)) -
                ∑ s : S, Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₂) :=
          Finset.sum_sub_distrib _ _
        rw [hsub_sum]
        field_simp [hN_pos.ne']
        ring
      rw [hsplit]
      have h1 :
          |(1 / 2 : ℝ) *
              ((L_step^[n] f₀) (Function.update ω t g₁) -
                (L_step^[n] f₀) (Function.update ω t g₂))| ≤
            (1 / 2 : ℝ) * lazyOscVec C n df t := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (ih t ω g₁ g₂) (by norm_num)
      have h2 :
          |(2 * (Fintype.card S : ℝ))⁻¹ * ∑ s : S,
              (Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₁) -
                Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₂))| ≤
            (2 * (Fintype.card S : ℝ))⁻¹ *
              ((Fintype.card S : ℝ) * lazyOscVec C n df t +
                Aperanton.CT C (lazyOscVec C n df) t) := by
        have h2pos : (0 : ℝ) < 2 * (Fintype.card S : ℝ) := by linarith
        rw [abs_mul, abs_of_pos (inv_pos.mpr h2pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pos.le)
        have hstep_sum :
            ∑ s : S, stepB C s (lazyOscVec C n df) t ≤
              (Fintype.card S : ℝ) * lazyOscVec C n df t +
                Aperanton.CT C (lazyOscVec C n df) t := by
          have hle_each : ∀ s : S, stepB C s (lazyOscVec C n df) t ≤
              lazyOscVec C n df t + C s t * lazyOscVec C n df s := by
            intro s
            by_cases hts : t = s
            · subst hts
              rw [stepB_self]
              exact add_nonneg (hv_nn t) (mul_nonneg (hC0 t t) (hv_nn t))
            · rw [stepB_of_ne C s _ hts]
          calc ∑ s : S, stepB C s (lazyOscVec C n df) t
              ≤ ∑ s : S, (lazyOscVec C n df t + C s t * lazyOscVec C n df s) :=
                Finset.sum_le_sum fun s _ ↦ hle_each s
            _ = (Fintype.card S : ℝ) * lazyOscVec C n df t +
                  Aperanton.CT C (lazyOscVec C n df) t := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                rfl
        exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
          Measure.oscBound_condExp hW C hCW (hiter_obs n) _ ih s t ω g₁ g₂)).trans hstep_sum
      calc |(1 / 2 : ℝ) *
              ((L_step^[n] f₀) (Function.update ω t g₁) -
                (L_step^[n] f₀) (Function.update ω t g₂)) +
            (2 * (Fintype.card S : ℝ))⁻¹ * ∑ s : S,
              (Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₁) -
                Measure.condExp μ W s (L_step^[n] f₀) (Function.update ω t g₂))|
          ≤ (1 / 2 : ℝ) * lazyOscVec C n df t +
              (2 * (Fintype.card S : ℝ))⁻¹ *
                ((Fintype.card S : ℝ) * lazyOscVec C n df t +
                  Aperanton.CT C (lazyOscVec C n df) t) :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ = lazyOscVec C n df t +
              (2 * (Fintype.card S : ℝ))⁻¹ * Aperanton.CT C (lazyOscVec C n df) t := by
            field_simp [hN_pos.ne']
            ring
        _ = lazyOscVec C (n + 1) df t := lazyOscVec_step C n df t
  set rate := 1 - γ₁ / (2 * (Fintype.card S : ℝ))
  have hrate_nn : 0 ≤ rate := by
    dsimp only [rate]
    have : γ₁ / (2 * (Fintype.card S : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hiter_l2 : ∀ n : ℕ,
      Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) ≤
        rate ^ n * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hsq := lazyHeatBathStep_sq_le μ hW (hiter_obs n) (hiter_mean n)
      have hpoinc := hgap (hiter_obs n) (hiter_inv n)
      have hvar_eq : gibbsVar μ W (L_step^[n] f₀) =
          Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) := by
        unfold gibbsVar
        simp_rw [hiter_mean n, sub_zero]
      rw [hvar_eq] at hpoinc
      have hvar_nn : 0 ≤ Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) :=
        gibbs_nonneg hW (obs_sq (hiter_obs n)) (fun _ ↦ sq_nonneg _)
      have hγ₁_poinc :
          γ₁ * Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) ≤
            heatBathDirichlet μ W (L_step^[n] f₀) :=
        (mul_le_mul_of_nonneg_right hγ₁_le hvar_nn).trans hpoinc
      have hstep : Measure.gibbs μ W (fun ω ↦ (L_step (L_step^[n] f₀) ω) ^ 2) ≤
          rate * Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) := by
        have h2pos : (0 : ℝ) < 2 * (Fintype.card S : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hγ₁_poinc (inv_nonneg.mpr h2pos.le)
        dsimp only [rate, L_step]
        have hrew : (2 * (Fintype.card S : ℝ))⁻¹ *
            (γ₁ * Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2)) =
              (γ₁ / (2 * (Fintype.card S : ℝ))) *
                Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) := by ring
        linarith
      calc Measure.gibbs μ W (fun ω ↦ (L_step (L_step^[n] f₀) ω) ^ 2)
          ≤ rate * Measure.gibbs μ W (fun ω ↦ ((L_step^[n] f₀) ω) ^ 2) := hstep
        _ ≤ rate * (rate ^ n * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2)) :=
            mul_le_mul_of_nonneg_left ih hrate_nn
        _ = rate ^ (n + 1) * Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) := by rw [pow_succ']; ring
  have hvar_f_le : Measure.gibbs μ W (fun ω ↦ f₀ ω ^ 2) ≤ Kf ^ 2 := by
    have hexp : (fun ω ↦ f₀ ω ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * μf * f ω) + μf ^ 2 := by
      funext ω; dsimp only [f₀]; ring
    rw [hexp,
        gibbs_add hW (obs_sub (obs_sq hf) (obs_smul (2 * μf) hf)) (obs_const (μf ^ 2)),
        Measure.gibbs_sub (μ := μ) hW (obs_sq hf) (obs_smul (2 * μf) hf),
        gibbs_smul (2 * μf) W f, gibbs_const μ hW (μf ^ 2)]
    have hf2_le : Measure.gibbs μ W (fun ω ↦ f ω ^ 2) ≤ Kf ^ 2 :=
      Measure.gibbs_le_of_le (μ := μ) hW (obs_sq hf) (Kf ^ 2) fun ω ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.bd ω) 2
    have hμf_sq : 0 ≤ μf ^ 2 := sq_nonneg μf
    have hcancel : 2 * μf * Measure.gibbs μ W f - μf ^ 2 = μf ^ 2 := by
      dsimp only [μf]; ring
    linarith
  have hvar_g_le : Measure.gibbs μ W (fun ω ↦ g₀ ω ^ 2) ≤ Kg ^ 2 := by
    have hexp : (fun ω ↦ g₀ ω ^ 2) = fun ω ↦ (g ω ^ 2 - 2 * μg * g ω) + μg ^ 2 := by
      funext ω; dsimp only [g₀]; ring
    rw [hexp,
        gibbs_add hW (obs_sub (obs_sq hg) (obs_smul (2 * μg) hg)) (obs_const (μg ^ 2)),
        Measure.gibbs_sub (μ := μ) hW (obs_sq hg) (obs_smul (2 * μg) hg),
        gibbs_smul (2 * μg) W g, gibbs_const μ hW (μg ^ 2)]
    have hg2_le : Measure.gibbs μ W (fun ω ↦ g ω ^ 2) ≤ Kg ^ 2 :=
      Measure.gibbs_le_of_le (μ := μ) hW (obs_sq hg) (Kg ^ 2) fun ω ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg.bd ω) 2
    have hμg_sq : 0 ≤ μg ^ 2 := sq_nonneg μg
    have hcancel : 2 * μg * Measure.gibbs μ W g - μg ^ 2 = μg ^ 2 := by
      dsimp only [μg]; ring
    linarith
  have hstep_diff : ∀ n : ℕ,
      |Measure.gibbs μ W (fun ω ↦ (L_step^[n] f₀) ω * g₀ ω) -
          Measure.gibbs μ W (fun ω ↦ (L_step^[n + 1] f₀) ω * g₀ ω)| ≤
        (2 * (Fintype.card S : ℝ))⁻¹ * Kg * ∑ s ∈ B_G, lazyOscVec C n df s := by
    intro n
    set hn := L_step^[n] f₀
    have hhn_obs := hiter_obs n
    have hsub_pt : (fun ω ↦ hn ω * g₀ ω - (L_step^[n + 1] f₀) ω * g₀ ω) =
        fun ω ↦ (2 * (Fintype.card S : ℝ))⁻¹ *
          ∑ s : S, ((hn ω - Measure.condExp μ W s hn ω) * g₀ ω) := by
      funext ω
      rw [Function.iterate_succ_apply']
      dsimp only [L_step]
      rw [lazyHeatBathStep_eq]
      unfold unifHeatBathStep
      have h1 : hn ω - ((1 / 2 : ℝ) * hn ω +
          (1 / 2 : ℝ) * ((Fintype.card S : ℝ)⁻¹ *
            ∑ s : S, Measure.condExp μ W s hn ω)) =
            (2 * (Fintype.card S : ℝ))⁻¹ *
              ∑ s : S, (hn ω - Measure.condExp μ W s hn ω) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hN_pos.ne']
        ring
      calc hn ω * g₀ ω - ((1 / 2 : ℝ) * hn ω +
            (1 / 2 : ℝ) * ((Fintype.card S : ℝ)⁻¹ *
              ∑ s : S, Measure.condExp μ W s hn ω)) * g₀ ω
          = (hn ω - ((1 / 2 : ℝ) * hn ω +
              (1 / 2 : ℝ) * ((Fintype.card S : ℝ)⁻¹ *
                ∑ s : S, Measure.condExp μ W s hn ω))) * g₀ ω := by
            ring
        _ = ((2 * (Fintype.card S : ℝ))⁻¹ *
              ∑ s : S, (hn ω - Measure.condExp μ W s hn ω)) * g₀ ω := by rw [h1]
        _ = (2 * (Fintype.card S : ℝ))⁻¹ *
              ∑ s : S, ((hn ω - Measure.condExp μ W s hn ω) * g₀ ω) := by
            rw [mul_assoc, Finset.sum_mul]
    rw [← Measure.gibbs_sub (μ := μ) hW (obs_mul hhn_obs hg₀_obs)
          (obs_mul (hiter_obs (n + 1)) hg₀_obs),
        hsub_pt, gibbs_smul _ W _,
        gibbs_finset_sum Finset.univ hW
          (fun s _ ↦ obs_mul (obs_sub hhn_obs (Measure.condExp_obs (μ := μ) hW s hhn_obs))
            hg₀_obs)]
    have hrestrict :
        (∑ s : S,
            Measure.gibbs μ W (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g₀ ω)) =
          ∑ s ∈ B_G,
            Measure.gibbs μ W (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g ω) := by
      rw [← Finset.sum_subset (Finset.subset_univ B_G)]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hexp : (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g₀ ω) =
            fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g ω -
              μg * (hn ω - Measure.condExp μ W s hn ω) := by
          funext ω; dsimp only [g₀]; ring
        have hdiff_s := obs_sub hhn_obs (Measure.condExp_obs (μ := μ) hW s hhn_obs)
        rw [hexp, Measure.gibbs_sub (μ := μ) hW (obs_mul hdiff_s hg) (obs_smul μg hdiff_s),
            gibbs_smul μg W _,
            Measure.gibbs_sub (μ := μ) hW hhn_obs (Measure.condExp_obs (μ := μ) hW s hhn_obs),
            Measure.gibbs_condExp (μ := μ) hW s hhn_obs, sub_self, mul_zero, sub_zero]
      · intro s _ hs_not
        have hg₀_inv : ∀ ω x, g₀ (Function.update ω s x) = g₀ ω := by
          intro ω x
          dsimp only [g₀]
          rw [hg_supp s hs_not ω x]
        have hexp : (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g₀ ω) =
            fun ω ↦ hn ω * g₀ ω - Measure.condExp μ W s hn ω * g₀ ω := by
          funext ω; ring
        rw [hexp,
            Measure.gibbs_sub (μ := μ) hW (obs_mul hhn_obs hg₀_obs)
              (obs_mul (Measure.condExp_obs (μ := μ) hW s hhn_obs) hg₀_obs),
            (gibbs_condExp_mul_eq μ hW s hhn_obs hg₀_obs).2]
        have hcond_g₀ : Measure.condExp μ W s g₀ = g₀ :=
          funext (condExp_eq_self_of_update_inv (μ := μ) hW s hg₀_inv)
        rw [hcond_g₀, sub_self]
    rw [hrestrict]
    have h2pos : (0 : ℝ) < 2 * (Fintype.card S : ℝ) := by linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr h2pos), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pos.le)
    calc |∑ s ∈ B_G,
            Measure.gibbs μ W (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g ω)|
        ≤ ∑ s ∈ B_G,
            |Measure.gibbs μ W (fun ω ↦ (hn ω - Measure.condExp μ W s hn ω) * g ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ B_G, lazyOscVec C n df s * Kg := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hdiff_s := obs_sub hhn_obs (Measure.condExp_obs (μ := μ) hW s hhn_obs)
          refine Measure.abs_gibbs_le (μ := μ) hW (obs_mul hdiff_s hg) _ fun ω ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (abs_sub_condExp_le_osc (μ := μ) hW hhn_obs (hiter_osc n) s ω)
            (hg.bd ω) (abs_nonneg _) (Measure.oscBound_nonneg (hiter_osc n) s)
      _ = Kg * ∑ s ∈ B_G, lazyOscVec C n df s := by rw [← Finset.sum_mul, mul_comm]
  set m : ℕ := Nat.floor (((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg))
  have htele : ∀ K : ℕ,
      Measure.gibbs μ W (fun ω ↦ f₀ ω * g₀ ω) =
        (∑ n ∈ Finset.range K,
          (Measure.gibbs μ W (fun ω ↦ (L_step^[n] f₀) ω * g₀ ω) -
            Measure.gibbs μ W (fun ω ↦ (L_step^[n + 1] f₀) ω * g₀ ω))) +
        Measure.gibbs μ W (fun ω ↦ (L_step^[K] f₀) ω * g₀ ω) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hcov_split : |gibbsCov μ W f g| ≤
      |Measure.gibbs μ W (fun ω ↦ (L_step^[m] f₀) ω * g₀ ω)| +
        ∑ n ∈ Finset.range m,
          |Measure.gibbs μ W (fun ω ↦ (L_step^[n] f₀) ω * g₀ ω) -
            Measure.gibbs μ W (fun ω ↦ (L_step^[n + 1] f₀) ω * g₀ ω)| := by
    unfold gibbsCov
    change |Measure.gibbs μ W (fun ω ↦ f₀ ω * g₀ ω)| ≤ _
    rw [htele m, add_comm]
    exact (abs_add_le _ _).trans
      (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have hpiece1 :
      |Measure.gibbs μ W (fun ω ↦ (L_step^[m] f₀) ω * g₀ ω)| ≤
        2 * Kf * Kg * Real.exp (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg)) := by
    have hK_nn : 0 ≤ Kf * Kg := mul_nonneg hf.nonneg_K hg.nonneg_K
    set B1 := Kf * Kg * Real.exp (-(m : ℝ) * γ₁ / (4 * (Fintype.card S : ℝ)))
    have hB1_nn : 0 ≤ B1 := mul_nonneg hK_nn (Real.exp_nonneg _)
    have hrem_B1 : |Measure.gibbs μ W (fun ω ↦ (L_step^[m] f₀) ω * g₀ ω)| ≤ B1 := by
      have hcs := gibbs_cauchy_schwarz μ hW (hiter_obs m) hg₀_obs
      have hl2 := hiter_l2 m
      have hrate_exp : rate ≤ Real.exp (-γ₁ / (2 * (Fintype.card S : ℝ))) := by
        dsimp only [rate]
        have he := Real.add_one_le_exp (-(γ₁ / (2 * (Fintype.card S : ℝ))))
        have hneg : -(γ₁ / (2 * (Fintype.card S : ℝ))) =
            -γ₁ / (2 * (Fintype.card S : ℝ)) := by ring
        rw [hneg] at he
        linarith
      have hpow_exp :
          rate ^ m ≤ Real.exp (-(m : ℝ) * γ₁ / (2 * (Fintype.card S : ℝ))) := by
        calc rate ^ m
            ≤ (Real.exp (-γ₁ / (2 * (Fintype.card S : ℝ)))) ^ m :=
              pow_le_pow_left₀ hrate_nn hrate_exp m
          _ = Real.exp ((m : ℝ) * (-γ₁ / (2 * (Fintype.card S : ℝ)))) :=
              (Real.exp_nat_mul _ m).symm
          _ = Real.exp (-(m : ℝ) * γ₁ / (2 * (Fintype.card S : ℝ))) := by ring_nf
      have hsq_le :
          (Measure.gibbs μ W (fun ω ↦ (L_step^[m] f₀) ω * g₀ ω)) ^ 2 ≤ B1 ^ 2 := by
        have h1 : Measure.gibbs μ W (fun ω ↦ ((L_step^[m] f₀) ω) ^ 2) *
            Measure.gibbs μ W (fun ω ↦ g₀ ω ^ 2) ≤
              (rate ^ m * Kf ^ 2) * Kg ^ 2 := by
          refine mul_le_mul (hl2.trans (mul_le_mul_of_nonneg_left hvar_f_le
            (pow_nonneg hrate_nn m))) hvar_g_le
            (gibbs_nonneg hW (obs_sq hg₀_obs) (fun _ ↦ sq_nonneg _))
            (mul_nonneg (pow_nonneg hrate_nn m) (sq_nonneg Kf))
        have h2 : (rate ^ m * Kf ^ 2) * Kg ^ 2 ≤ B1 ^ 2 := by
          dsimp only [B1]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have hexp_eq :
              ((2 : ℕ) : ℝ) * (-(m : ℝ) * γ₁ / (4 * (Fintype.card S : ℝ))) =
                -(m : ℝ) * γ₁ / (2 * (Fintype.card S : ℝ)) := by
            push_cast; ring
          rw [hexp_eq]
          have hKsq : 0 ≤ Kf ^ 2 * Kg ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          calc (rate ^ m * Kf ^ 2) * Kg ^ 2 = rate ^ m * (Kf ^ 2 * Kg ^ 2) := by ring
            _ ≤ Real.exp (-(m : ℝ) * γ₁ / (2 * (Fintype.card S : ℝ))) *
                  (Kf ^ 2 * Kg ^ 2) :=
                mul_le_mul_of_nonneg_right hpow_exp hKsq
            _ = Kf ^ 2 * Kg ^ 2 *
                  Real.exp (-(m : ℝ) * γ₁ / (2 * (Fintype.card S : ℝ))) := by
                ring
        exact hcs.trans (h1.trans h2)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hB1_nn)
    have hfloor_gt :
        ((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg) - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one
        (((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg))
      linarith
    have hexp_arg :
        -(m : ℝ) * γ₁ / (4 * (Fintype.card S : ℝ)) ≤
          (1 / 2 : ℝ) + (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg)) := by
      have h4N_pos : (0 : ℝ) < 4 * (Fintype.card S : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hfloor_gt.le hγ₁_nn
      have hdiv := div_le_div_of_nonneg_right hmul h4N_pos.le
      have hsimp :
          (((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg) - 1) * γ₁ /
              (4 * (Fintype.card S : ℝ)) =
            γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg) -
              γ₁ / (4 * (Fintype.card S : ℝ)) := by
        have he1 : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [hN_pos.ne', he1, hΔ_pos.ne']
      rw [hsimp] at hdiv
      have hneg_eq : -(m : ℝ) * γ₁ / (4 * (Fintype.card S : ℝ)) =
          -((m : ℝ) * γ₁ / (4 * (Fintype.card S : ℝ))) := by ring
      have hneg_eq2 : -γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg) =
          -(γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg)) := by ring
      rw [hneg_eq, hneg_eq2]
      have hsmall : γ₁ / (4 * (Fintype.card S : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h4N_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h1]
        linarith [Real.exp_one_lt_d9]
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    calc |Measure.gibbs μ W (fun ω ↦ (L_step^[m] f₀) ω * g₀ ω)|
        ≤ B1 := hrem_B1
      _ ≤ Kf * Kg *
            Real.exp ((1 / 2 : ℝ) + (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hK_nn
      _ = Real.exp (1 / 2 : ℝ) *
            (Kf * Kg * Real.exp (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg))) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * (Kf * Kg * Real.exp (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg))) :=
          mul_le_mul_of_nonneg_right hexp_half_le_two (mul_nonneg hK_nn (Real.exp_nonneg _))
      _ = 2 * Kf * Kg * Real.exp (-γ₁ * ((R : ℝ) + 2) / (4 * Real.exp 1 * Δ_deg)) := by ring
  have hpiece2 :
      (∑ n ∈ Finset.range m,
        |Measure.gibbs μ W (fun ω ↦ (L_step^[n] f₀) ω * g₀ ω) -
          Measure.gibbs μ W (fun ω ↦ (L_step^[n + 1] f₀) ω * g₀ ω)|) ≤
        Kg * (∑ s : S, df s) * Δ_deg⁻¹ * Real.exp (-((R : ℝ) + 2) / 2) := by
    set p : ℝ := Δ_deg / (2 * (Fintype.card S : ℝ))
    have hp_nn : 0 ≤ p := div_nonneg hΔ_pos.le (by linarith)
    have hsum_df_nn : 0 ≤ ∑ s : S, df s := Finset.sum_nonneg fun s _ ↦ hdf_nn s
    calc (∑ n ∈ Finset.range m,
          |Measure.gibbs μ W (fun ω ↦ (L_step^[n] f₀) ω * g₀ ω) -
            Measure.gibbs μ W (fun ω ↦ (L_step^[n + 1] f₀) ω * g₀ ω)|)
        ≤ ∑ n ∈ Finset.range m,
            (2 * (Fintype.card S : ℝ))⁻¹ * Kg * ∑ t ∈ B_G, lazyOscVec C n df t :=
          Finset.sum_le_sum fun n _ ↦ hstep_diff n
      _ ≤ ∑ n ∈ Finset.range m,
            (2 * (Fintype.card S : ℝ))⁻¹ * Kg *
              ((∑ s : S, df s) *
                ∑ k ∈ (Finset.range m).filter (R < ·),
                  if k ≤ n then (n.choose k : ℝ) * p ^ k else 0) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnm : n < m := Finset.mem_range.mp hn
          have hcoef : 0 ≤ (2 * (Fintype.card S : ℝ))⁻¹ * Kg :=
            mul_nonneg (inv_nonneg.mpr (by linarith)) hg.nonneg_K
          refine mul_le_mul_of_nonneg_left ?_ hcoef
          unfold lazyOscVec
          rw [Finset.sum_comm]
          have hterm_le : ∀ k ∈ Finset.range (n + 1),
              ∑ t ∈ B_G,
                  (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k *
                    Aperanton.CTpow C k df t ≤
                if R < k then (∑ s : S, df s) * ((n.choose k : ℝ) * p ^ k) else 0 := by
            intro k _
            by_cases hRk : R < k
            · simp only [hRk, ↓reduceIte]
              have hcoef_nn : 0 ≤ (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k :=
                mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg (inv_nonneg.mpr (by linarith)) k)
              have hsub :
                  ∑ t ∈ B_G, Aperanton.CTpow C k df t ≤ ∑ t : S, Aperanton.CTpow C k df t :=
                Finset.sum_le_univ_sum_of_nonneg fun t ↦
                  Aperanton.CTpow_nonneg C hC0 k df hdf_nn t
              have htot := Aperanton.sum_CTpow_le C hC0 Δ_deg hΔ_pos.le hrow k df hdf_nn
              rw [← Finset.mul_sum]
              calc (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k *
                    ∑ t ∈ B_G, Aperanton.CTpow C k df t
                  ≤ (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k *
                      (Δ_deg ^ k * ∑ s : S, df s) :=
                    mul_le_mul_of_nonneg_left (hsub.trans htot) hcoef_nn
                _ = (∑ s : S, df s) * ((n.choose k : ℝ) * p ^ k) := by
                    dsimp only [p]
                    rw [div_pow, inv_pow]
                    ring
            · simp only [hRk, ↓reduceIte]
              have hkR : k ≤ R := Nat.le_of_not_lt hRk
              refine le_of_eq (Finset.sum_eq_zero fun t ht ↦ ?_)
              have hlt : a + k < φ t :=
                Nat.lt_of_le_of_lt (Nat.add_le_add_left hkR a) (hsep t ht)
              rw [Aperanton.CTpow_level C φ hrange k df a hdf_supp t hlt, mul_zero]
          calc ∑ k ∈ Finset.range (n + 1), ∑ t ∈ B_G,
                (n.choose k : ℝ) * ((2 * (Fintype.card S : ℝ))⁻¹) ^ k *
                  Aperanton.CTpow C k df t
              ≤ ∑ k ∈ Finset.range (n + 1),
                  if R < k then (∑ s : S, df s) * ((n.choose k : ℝ) * p ^ k) else 0 :=
                Finset.sum_le_sum hterm_le
            _ = (∑ s : S, df s) *
                  ∑ k ∈ (Finset.range m).filter (R < ·),
                    if k ≤ n then (n.choose k : ℝ) * p ^ k else 0 := by
                rw [Finset.mul_sum, Finset.sum_filter]
                have hsub_range : Finset.range (n + 1) ⊆ Finset.range m :=
                  Finset.range_mono (Nat.succ_le_of_lt hnm)
                rw [← Finset.sum_subset hsub_range]
                · refine Finset.sum_congr rfl fun k hk ↦ ?_
                  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                  by_cases hRk : R < k
                  · simp only [hRk, hkn, ↓reduceIte]
                  · simp only [hRk, ↓reduceIte]
                · intro k _ hk_not
                  have hkn : ¬ k ≤ n :=
                    fun h ↦ hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
                  by_cases hRk : R < k
                  · simp only [hRk, hkn, ↓reduceIte, mul_zero]
                  · simp only [hRk, ↓reduceIte]
      _ = Kg * (∑ s : S, df s) * Δ_deg⁻¹ *
            ∑ k ∈ (Finset.range m).filter (R < ·),
              (m.choose (k + 1) : ℝ) * p ^ (k + 1) := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum, Finset.sum_comm]
          have hhs :
              (∑ k ∈ (Finset.range m).filter (R < ·),
                  ∑ n ∈ Finset.range m,
                    if k ≤ n then (n.choose k : ℝ) * p ^ k else 0) =
                ∑ k ∈ (Finset.range m).filter (R < ·), (m.choose (k + 1) : ℝ) * p ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1 : (fun n : ℕ ↦ if k ≤ n then (n.choose k : ℝ) * p ^ k else 0) =
                fun n : ℕ ↦ (if k ≤ n then (n.choose k : ℝ) else 0) * p ^ k := by
              funext n; split_ifs <;> ring
            simp_rw [h1]
            rw [← Finset.sum_mul, sum_range_choose_cast m k]
          rw [hhs]
          have hpull :
              (2 * (Fintype.card S : ℝ))⁻¹ * Kg * (∑ s : S, df s) *
                  (∑ k ∈ (Finset.range m).filter (R < ·), (m.choose (k + 1) : ℝ) * p ^ k) =
                Kg * (∑ s : S, df s) * Δ_deg⁻¹ *
                  ∑ k ∈ (Finset.range m).filter (R < ·),
                    (m.choose (k + 1) : ℝ) * p ^ (k + 1) := by
            have hp_step : ∀ k : ℕ,
                (2 * (Fintype.card S : ℝ))⁻¹ * ((m.choose (k + 1) : ℝ) * p ^ k) =
                  Δ_deg⁻¹ * ((m.choose (k + 1) : ℝ) * p ^ (k + 1)) := by
              intro k
              dsimp only [p]
              rw [pow_succ']
              field_simp [hN_pos.ne', hΔ_pos.ne']
            calc (2 * (Fintype.card S : ℝ))⁻¹ * Kg * (∑ s : S, df s) *
                  (∑ k ∈ (Finset.range m).filter (R < ·), (m.choose (k + 1) : ℝ) * p ^ k)
                = Kg * (∑ s : S, df s) *
                    ∑ k ∈ (Finset.range m).filter (R < ·),
                      (2 * (Fintype.card S : ℝ))⁻¹ * ((m.choose (k + 1) : ℝ) * p ^ k) := by
                  rw [← Finset.mul_sum]; ring
              _ = Kg * (∑ s : S, df s) *
                    ∑ k ∈ (Finset.range m).filter (R < ·),
                      Δ_deg⁻¹ * ((m.choose (k + 1) : ℝ) * p ^ (k + 1)) := by
                  congr 1; exact Finset.sum_congr rfl fun k _ ↦ hp_step k
              _ = Kg * (∑ s : S, df s) * Δ_deg⁻¹ *
                    ∑ k ∈ (Finset.range m).filter (R < ·),
                      (m.choose (k + 1) : ℝ) * p ^ (k + 1) := by
                  rw [← Finset.mul_sum]; ring
          exact hpull
      _ ≤ Kg * (∑ s : S, df s) * Δ_deg⁻¹ * Real.exp (-((R : ℝ) + 2) / 2) := by
          have hpref_nn : 0 ≤ Kg * (∑ s : S, df s) * Δ_deg⁻¹ :=
            mul_nonneg (mul_nonneg hg.nonneg_K hsum_df_nn) (inv_nonneg.mpr hΔ_pos.le)
          refine mul_le_mul_of_nonneg_left ?_ hpref_nn
          have hchern :
              (∑ k ∈ (Finset.range m).filter (R < ·),
                  (m.choose (k + 1) : ℝ) * p ^ (k + 1)) ≤
                Real.exp (-((R : ℝ) + 2)) * (Real.exp 1 * p + 1) ^ m := by
            have hterm : ∀ k ∈ (Finset.range m).filter (R < ·),
                (m.choose (k + 1) : ℝ) * p ^ (k + 1) ≤
                  Real.exp (-((R : ℝ) + 2)) *
                    ((Real.exp 1 * p) ^ (k + 1) * 1 ^ (m - (k + 1)) *
                      (m.choose (k + 1) : ℝ)) := by
              intro k hk
              have hRk : R + 2 ≤ k + 1 := by
                have := (Finset.mem_filter.mp hk).2
                omega
              have hexp_ge : 1 ≤ Real.exp (-((R : ℝ) + 2)) * (Real.exp 1) ^ (k + 1) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]
                refine Real.one_le_exp ?_
                have hcast : ((R : ℝ) + 2) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hRk
                linarith
              have hbase_nn : 0 ≤ (m.choose (k + 1) : ℝ) * p ^ (k + 1) :=
                mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_nn _)
              calc (m.choose (k + 1) : ℝ) * p ^ (k + 1)
                  = 1 * ((m.choose (k + 1) : ℝ) * p ^ (k + 1)) := (one_mul _).symm
                _ ≤ (Real.exp (-((R : ℝ) + 2)) * (Real.exp 1) ^ (k + 1)) *
                      ((m.choose (k + 1) : ℝ) * p ^ (k + 1)) :=
                    mul_le_mul_of_nonneg_right hexp_ge hbase_nn
                _ = Real.exp (-((R : ℝ) + 2)) *
                      ((Real.exp 1 * p) ^ (k + 1) * 1 ^ (m - (k + 1)) *
                        (m.choose (k + 1) : ℝ)) := by
                    rw [mul_pow, one_pow, mul_one]
                    ring
            calc (∑ k ∈ (Finset.range m).filter (R < ·),
                    (m.choose (k + 1) : ℝ) * p ^ (k + 1))
                ≤ ∑ k ∈ (Finset.range m).filter (R < ·),
                    Real.exp (-((R : ℝ) + 2)) *
                      ((Real.exp 1 * p) ^ (k + 1) * 1 ^ (m - (k + 1)) *
                        (m.choose (k + 1) : ℝ)) :=
                  Finset.sum_le_sum hterm
              _ = Real.exp (-((R : ℝ) + 2)) *
                    ∑ k ∈ (Finset.range m).filter (R < ·),
                      (Real.exp 1 * p) ^ (k + 1) * 1 ^ (m - (k + 1)) *
                        (m.choose (k + 1) : ℝ) := by
                  rw [← Finset.mul_sum]
              _ ≤ Real.exp (-((R : ℝ) + 2)) * (Real.exp 1 * p + 1) ^ m := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
                  rw [add_pow]
                  let g_bin : ℕ → ℝ := fun j ↦
                    (Real.exp 1 * p) ^ j * 1 ^ (m - j) * (m.choose j : ℝ)
                  have hinj : Set.InjOn (· + 1)
                      (((Finset.range m).filter (R < ·) : Finset ℕ) : Set ℕ) :=
                    fun _ _ _ _ h ↦ Nat.succ.inj h
                  have hmap : ((Finset.range m).filter (R < ·)).image (· + 1) ⊆
                      Finset.range (m + 1) := by
                    intro j hj
                    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
                    have hkm : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
                    exact Finset.mem_range.mpr (Nat.succ_lt_succ hkm)
                  change (∑ k ∈ (Finset.range m).filter (R < ·), g_bin (k + 1)) ≤
                    ∑ j ∈ Finset.range (m + 1), g_bin j
                  rw [← Finset.sum_image hinj]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hmap fun j _ _ ↦
                    mul_nonneg
                      (mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_nonneg _) hp_nn) j)
                        (by norm_num))
                      (Nat.cast_nonneg _)
          have hbinom_exp : (Real.exp 1 * p + 1) ^ m ≤ Real.exp (((R : ℝ) + 2) / 2) := by
            have h1 : (Real.exp 1 * p + 1) ^ m ≤ (Real.exp (Real.exp 1 * p)) ^ m :=
              pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
            rw [← Real.exp_nat_mul] at h1
            have hm_le :
                (m : ℝ) ≤
                  ((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg) :=
              Nat.floor_le (by positivity)
            have hexp_le : (m : ℝ) * (Real.exp 1 * p) ≤ ((R : ℝ) + 2) / 2 := by
              have hmul := mul_le_mul_of_nonneg_right hm_le
                (mul_nonneg (Real.exp_nonneg 1) hp_nn)
              have hsimp :
                  (((R : ℝ) + 2) * (Fintype.card S : ℝ) / (Real.exp 1 * Δ_deg)) *
                      (Real.exp 1 * p) =
                    ((R : ℝ) + 2) / 2 := by
                dsimp only [p]
                have he1 : (Real.exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
                field_simp [hN_pos.ne', he1, hΔ_pos.ne']
              linarith
            exact h1.trans (Real.exp_le_exp.mpr hexp_le)
          calc (∑ k ∈ (Finset.range m).filter (R < ·),
                  (m.choose (k + 1) : ℝ) * p ^ (k + 1))
              ≤ Real.exp (-((R : ℝ) + 2)) * (Real.exp 1 * p + 1) ^ m := hchern
            _ ≤ Real.exp (-((R : ℝ) + 2)) * Real.exp (((R : ℝ) + 2) / 2) :=
                mul_le_mul_of_nonneg_left hbinom_exp (Real.exp_nonneg _)
            _ = Real.exp (-((R : ℝ) + 2) / 2) := by
                rw [← Real.exp_add]
                congr 1
                ring
  linarith [hcov_split, hpiece1, hpiece2]


end
end Part1Scope

section Part2Scope
open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.DefectSlopeLocalShift4D
noncomputable section

/-! ### Row CSH1a: Bulk-transition coexistence foil (`log 2 > 1 / 80` and quartic `L^4` slope) -/

/-- Explicit two-phase bulk coexistence swap defect
    `log ((1 + exp x)^2 / (1 + exp (2 x)))` with `x = 8 L^4 Δe (β - β_bulk)` modeling first-order
    lattice bulk transitions (`SU(N ≥ 5)`, Bhanot–Creutz fundamental-adjoint actions). -/
def bulkCoexistenceDefect (Δe β_bulk β : ℝ) (L : ℕ) : ℝ :=
  let x := 8 * (L : ℝ) ^ 4 * Δe * (β - β_bulk)
  Real.log ((1 + Real.exp x) ^ 2 / (1 + Real.exp (2 * x)))

/-- **CSH1 (`bulkCoexistenceDefect_bar_and_quartic_slope`):**
    1. At `β = β_bulk`, `bulkCoexistenceDefect = Real.log 2 > 1 / 80`;
    2. At `β₁ = β_bulk - 1 / (L^4 Δe) < β_bulk`,
       `bulkCoexistenceDefect ≤ 1 / 80 ≤ 1 / 75`;
    3. Differentiating globally in `β` produces the exact formula
       `(16 e^x (1 - e^x) / ((1 + e^x)(1 + e^{2x}))) Δe L^4`, which is `≥ (1 / 4096) Δe L^4` at
       `β₁` inside `{defect ≤ 1 / 75}`, refuting volume-uniform `[0, β]` sublevel-slope bounds
       across bulk phase transitions. -/
theorem bulkCoexistenceDefect_bar_and_quartic_slope
    {Δe : ℝ} (hΔe : 0 < Δe) (β_bulk : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    let β₁ := β_bulk - 1 / ((L : ℝ) ^ 4 * Δe)
    (bulkCoexistenceDefect Δe β_bulk β_bulk L = Real.log 2 ∧
      (1 / 80 : ℝ) < Real.log 2) ∧
    (β₁ < β_bulk ∧
      bulkCoexistenceDefect Δe β_bulk β₁ L ≤ 1 / 80 ∧
      bulkCoexistenceDefect Δe β_bulk β₁ L ≤ 1 / 75) ∧
    (∀ β : ℝ,
      let x := 8 * (L : ℝ) ^ 4 * Δe * (β - β_bulk)
      HasDerivAt (fun b ↦ bulkCoexistenceDefect Δe β_bulk b L)
        ((16 * Real.exp x * (1 - Real.exp x) /
            ((1 + Real.exp x) * (1 + Real.exp (2 * x)))) *
          Δe * (L : ℝ) ^ 4) β) ∧
    (let x₁ := 8 * (L : ℝ) ^ 4 * Δe * (β₁ - β_bulk)
     (1 / 4096 : ℝ) * Δe * (L : ℝ) ^ 4 ≤
      (16 * Real.exp x₁ * (1 - Real.exp x₁) /
          ((1 + Real.exp x₁) * (1 + Real.exp (2 * x₁)))) *
        Δe * (L : ℝ) ^ 4) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL4_pos : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos hL_pos 4
  have hden_pos : 0 < (L : ℝ) ^ 4 * Δe := mul_pos hL4_pos hΔe
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp8_gt256 : (256 : ℝ) < Real.exp 8 := by
    have hpow : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ hexp1_gt2 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hexp8_lt6561 : Real.exp 8 < 6561 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ h1 (Real.exp_nonneg 1) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold bulkCoexistenceDefect
      simp only [sub_self, mul_zero, Real.exp_zero]
      norm_num
    · have hexp_lt2 : Real.exp (1 / 80 : ℝ) < 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
          rw [h1]
          linarith [Real.exp_one_lt_d9]
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 :=
          (abs_le_of_sq_le_sq' hsq.le (by norm_num)).2
        exact (Real.exp_lt_exp.mpr (by norm_num : (1 / 80 : ℝ) < 1 / 2)).trans_le hhalf
      calc (1 / 80 : ℝ) = Real.log (Real.exp (1 / 80 : ℝ)) := (Real.log_exp _).symm
        _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp_lt2
  · set β₁ := β_bulk - 1 / ((L : ℝ) ^ 4 * Δe)
    have hβ₁_lt : β₁ < β_bulk := sub_lt_self _ (div_pos one_pos hden_pos)
    have hx₁ : 8 * (L : ℝ) ^ 4 * Δe * (β₁ - β_bulk) = -8 := by
      dsimp only [β₁]
      field_simp [hL4_pos.ne', hΔe.ne']
      ring
    have hdef_le : bulkCoexistenceDefect Δe β_bulk β₁ L ≤ 1 / 80 := by
      unfold bulkCoexistenceDefect
      dsimp only
      rw [hx₁]
      have hem8_lt : Real.exp (-8 : ℝ) < 1 / 256 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 8) (by norm_num)]
        exact hexp8_gt256
      have hrat_pos : 0 < (1 + Real.exp (-8 : ℝ)) ^ 2 / (1 + Real.exp (2 * (-8 : ℝ))) :=
        div_pos (pow_pos (by positivity) 2) (by positivity)
      have hrat_le :
          (1 + Real.exp (-8 : ℝ)) ^ 2 / (1 + Real.exp (2 * (-8 : ℝ))) ≤
            Real.exp (1 / 80 : ℝ) := by
        have h1 : (1 + Real.exp (-8 : ℝ)) ^ 2 / (1 + Real.exp (2 * (-8 : ℝ))) ≤
            1 + 2 * Real.exp (-8 : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hsq_eq : Real.exp (2 * (-8 : ℝ)) = (Real.exp (-8 : ℝ)) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hsq_eq]
          have he0 : 0 ≤ Real.exp (-8 : ℝ) := Real.exp_nonneg _
          nlinarith [pow_nonneg he0 3]
        have h2 : 1 + 2 * Real.exp (-8 : ℝ) ≤ 1 + 1 / 80 := by linarith
        have h3 : (1 : ℝ) + 1 / 80 ≤ Real.exp (1 / 80 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 80 : ℝ)]
        exact h1.trans (h2.trans h3)
      calc Real.log ((1 + Real.exp (-8 : ℝ)) ^ 2 / (1 + Real.exp (2 * (-8 : ℝ))))
          ≤ Real.log (Real.exp (1 / 80 : ℝ)) := Real.log_le_log hrat_pos hrat_le
        _ = 1 / 80 := Real.log_exp _
    exact ⟨hβ₁_lt, hdef_le, hdef_le.trans (by norm_num)⟩
  · intro β
    set c := 8 * (L : ℝ) ^ 4 * Δe
    set x := c * (β - β_bulk)
    have hlin : HasDerivAt (fun b : ℝ ↦ c * (b - β_bulk)) c β := by
      have h1 : HasDerivAt (fun b : ℝ ↦ b - β_bulk) 1 β :=
        (hasDerivAt_id β).sub_const β_bulk
      simpa using h1.const_mul c
    have hexp_x : HasDerivAt (fun b : ℝ ↦ Real.exp (c * (b - β_bulk))) (Real.exp x * c) β :=
      hlin.exp
    have hlin2 : HasDerivAt (fun b : ℝ ↦ 2 * (c * (b - β_bulk))) (2 * c) β :=
      hlin.const_mul 2
    have hexp_2x :
        HasDerivAt (fun b : ℝ ↦ Real.exp (2 * (c * (b - β_bulk))))
          (Real.exp (2 * x) * (2 * c)) β :=
      hlin2.exp
    have h1p_x :
        HasDerivAt (fun b : ℝ ↦ 1 + Real.exp (c * (b - β_bulk))) (Real.exp x * c) β :=
      hexp_x.const_add 1
    have h1p_2x :
        HasDerivAt (fun b : ℝ ↦ 1 + Real.exp (2 * (c * (b - β_bulk))))
          (Real.exp (2 * x) * (2 * c)) β :=
      hexp_2x.const_add 1
    have hlog1 :
        HasDerivAt (fun b : ℝ ↦ 2 * Real.log (1 + Real.exp (c * (b - β_bulk))))
          (2 * (Real.exp x * c / (1 + Real.exp x))) β :=
      (h1p_x.log (by positivity)).const_mul 2
    have hlog2 :
        HasDerivAt (fun b : ℝ ↦ Real.log (1 + Real.exp (2 * (c * (b - β_bulk)))))
          (Real.exp (2 * x) * (2 * c) / (1 + Real.exp (2 * x))) β :=
      h1p_2x.log (by positivity)
    have hsub := hlog1.sub hlog2
    have hfn_eq : (fun b : ℝ ↦ bulkCoexistenceDefect Δe β_bulk b L) =
        (fun b : ℝ ↦ 2 * Real.log (1 + Real.exp (c * (b - β_bulk)))) -
          fun b : ℝ ↦ Real.log (1 + Real.exp (2 * (c * (b - β_bulk)))) := by
      funext b
      unfold bulkCoexistenceDefect
      dsimp only [c, Pi.sub_apply]
      rw [Real.log_div (pow_pos (by positivity) 2).ne' (by positivity),
          Real.log_pow, Nat.cast_two]
    rw [hfn_eq]
    refine hsub.congr_deriv ?_
    have h1p : (1 + Real.exp x : ℝ) ≠ 0 := by positivity
    have h2p : (1 + Real.exp (2 * x) : ℝ) ≠ 0 := by positivity
    have hexp2_sq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [two_mul, Real.exp_add]
    dsimp only [c]
    field_simp [h1p, h2p]
    rw [hexp2_sq]
    ring
  · set β₁ := β_bulk - 1 / ((L : ℝ) ^ 4 * Δe)
    have hx₁ : 8 * (L : ℝ) ^ 4 * Δe * (β₁ - β_bulk) = -8 := by
      dsimp only [β₁]
      field_simp [hL4_pos.ne', hΔe.ne']
      ring
    rw [hx₁]
    have hem8_gt : (1 / 6561 : ℝ) < Real.exp (-8 : ℝ) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 8)]
      exact hexp8_lt6561
    have hem8_lt : Real.exp (-8 : ℝ) < 1 / 256 := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 8) (by norm_num)]
      exact hexp8_gt256
    have hem16_lt : Real.exp (2 * (-8 : ℝ)) < 1 := by
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hcoef :
        (1 / 4096 : ℝ) ≤
          16 * Real.exp (-8 : ℝ) * (1 - Real.exp (-8 : ℝ)) /
            ((1 + Real.exp (-8 : ℝ)) * (1 + Real.exp (2 * (-8 : ℝ)))) := by
      rw [le_div_iff₀ (by positivity)]
      have hnum : (8 / 6561 : ℝ) ≤ 16 * Real.exp (-8 : ℝ) * (1 - Real.exp (-8 : ℝ)) := by
        nlinarith [hem8_gt, hem8_lt]
      have hden_ub :
          (1 + Real.exp (-8 : ℝ)) * (1 + Real.exp (2 * (-8 : ℝ))) ≤ 4 := by
        nlinarith [hem8_lt, hem16_lt, Real.exp_pos (-8 : ℝ), Real.exp_pos (2 * (-8 : ℝ))]
      calc (1 / 4096 : ℝ) * ((1 + Real.exp (-8 : ℝ)) * (1 + Real.exp (2 * (-8 : ℝ))))
          ≤ (1 / 4096 : ℝ) * 4 := mul_le_mul_of_nonneg_left hden_ub (by norm_num)
        _ ≤ 8 / 6561 := by norm_num
        _ ≤ 16 * Real.exp (-8 : ℝ) * (1 - Real.exp (-8 : ℝ)) := hnum
    have hpos_fac : 0 ≤ Δe * (L : ℝ) ^ 4 := mul_nonneg hΔe.le hL4_pos.le
    calc (1 / 4096 : ℝ) * Δe * (L : ℝ) ^ 4
        = (1 / 4096 : ℝ) * (Δe * (L : ℝ) ^ 4) := by ring
      _ ≤ (16 * Real.exp (-8 : ℝ) * (1 - Real.exp (-8 : ℝ)) /
              ((1 + Real.exp (-8 : ℝ)) * (1 + Real.exp (2 * (-8 : ℝ))))) *
            (Δe * (L : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hcoef hpos_fac
      _ = (16 * Real.exp (-8 : ℝ) * (1 - Real.exp (-8 : ℝ)) /
              ((1 + Real.exp (-8 : ℝ)) * (1 + Real.exp (2 * (-8 : ℝ))))) *
            Δe * (L : ℝ) ^ 4 := by ring

/-! ### General differentiation of log-partition and Gibbs expectation on `(S → G, conf μ)` -/

private lemma hasDerivAt_integral_exp_tilt {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G) [IsProbabilityMeasure μ]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) [Nonempty G] (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.exp (S₀ ω + t * R ω) ∂(Measure.conf μ))
      (∫ ω, Real.exp (S₀ ω + t₀ * R ω) * R ω ∂(Measure.conf μ)) t₀ := by
  classical
  have hKR_nn : 0 ≤ KR := hR.nonneg_K
  set M_exp : ℝ := K₀ + (|t₀| + 1) * KR
  have h_meas : ∀ t : ℝ,
      AEStronglyMeasurable (fun ω : S → G ↦ Real.exp (S₀ ω + t * R ω)) (Measure.conf μ) :=
    fun t ↦ (Real.continuous_exp.measurable.comp
      (hS₀.meas.add (measurable_const.mul hR.meas))).aestronglyMeasurable
  have h_int0 :
      Integrable (fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω)) (Measure.conf μ) :=
    Measure.integrable_of_abs_le (Measure.conf μ) _ (h_meas t₀) (Real.exp M_exp) fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t₀ * R ω ≤ (|t₀| + 1) * KR := by
        calc t₀ * R ω ≤ |t₀ * R ω| := le_abs_self _
          _ = |t₀| * |R ω| := abs_mul _ _
          _ ≤ (|t₀| + 1) * KR :=
              mul_le_mul (by linarith) (hR.bd ω) (abs_nonneg _) (by positivity)
      dsimp only [M_exp]
      linarith
  have h_bound : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S₀ ω + t * R ω) * R ω‖ ≤ Real.exp M_exp * KR := by
    refine Filter.Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (S₀ ω + t * R ω) ≤ Real.exp M_exp := by
      apply Real.exp_le_exp.mpr
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t * R ω ≤ (|t₀| + 1) * KR :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul ht1 (hR.bd ω) (abs_nonneg _) (by positivity))
      dsimp only [M_exp]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp (hR.bd ω) (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S₀ ω + τ * R ω))
        (Real.exp (S₀ ω + t * R ω) * R ω) t := by
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S₀ ω + τ * R ω) (R ω) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (R ω)).const_add (S₀ ω)
    exact hlin.exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Measure.conf μ)
    (F := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω))
    (F' := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * R ω)
    (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * KR)
    (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall h_meas)
    h_int0
    ((h_meas t₀).mul hR.meas.aestronglyMeasurable)
    h_bound (integrable_const _) h_diff).2

private lemma exp_tilt_weight {S : Type*} {G : Type*} [MeasurableSpace G]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (t : ℝ) :
    Measure.Weight (fun ω ↦ Real.exp (S₀ ω + t * R ω))
      (Real.exp (-(K₀ + |t| * KR))) (Real.exp (K₀ + |t| * KR)) where
  meas := Real.continuous_exp.measurable.comp (hS₀.meas.add (measurable_const.mul hR.meas))
  mpos := Real.exp_pos _
  lo ω := Real.exp_le_exp.mpr (by
    have h1 := neg_abs_le (S₀ ω)
    have h2 := hS₀.bd ω
    have h3 : -( |t| * KR ) ≤ t * R ω := by
      have habs : |t * R ω| ≤ |t| * KR := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t)
      linarith [neg_abs_le (t * R ω)]
    linarith)
  hi ω := Real.exp_le_exp.mpr (by
    have h1 := (le_abs_self (S₀ ω)).trans (hS₀.bd ω)
    have h2 : t * R ω ≤ |t| * KR :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hR.bd ω) (abs_nonneg t))
    linarith)

private lemma hasDerivAt_log_exp_tilt {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {S₀ R : (S → G) → ℝ} {K₀ KR : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (∫ ω, Real.exp (S₀ ω + t * R ω) ∂(Measure.conf μ)))
      (Measure.gibbs μ (fun ω ↦ Real.exp (S₀ ω + t₀ * R ω)) R) t₀ := by
  classical
  have hW := exp_tilt_weight hS₀ hR t₀
  have hZpos := Measure.integral_W_pos (μ := μ) hW
  exact (hasDerivAt_integral_exp_tilt μ hS₀ hR t₀).log hZpos.ne'

private lemma hasDerivAt_gibbs_exp_tilt {S : Type*} [Fintype S]
    {G : Type*} [MeasurableSpace G] (μ : MeasureTheory.Measure G)
    [IsProbabilityMeasure μ] [Nonempty G]
    {S₀ R F : (S → G) → ℝ} {K₀ KR KF : ℝ}
    (hS₀ : Measure.Obs S₀ K₀) (hR : Measure.Obs R KR) (hF : Measure.Obs F KF) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Measure.gibbs μ (fun ω ↦ Real.exp (S₀ ω + t * R ω)) F)
      (gibbsCov μ (fun ω ↦ Real.exp (S₀ ω + t₀ * R ω)) F R) t₀ := by
  classical
  have hKR_nn : 0 ≤ KR := hR.nonneg_K
  have hKF_nn : 0 ≤ KF := hF.nonneg_K
  set M_exp : ℝ := K₀ + (|t₀| + 1) * KR
  have h_measF : ∀ t : ℝ,
      AEStronglyMeasurable (fun ω : S → G ↦ Real.exp (S₀ ω + t * R ω) * F ω)
        (Measure.conf μ) :=
    fun t ↦ ((Real.continuous_exp.measurable.comp
      (hS₀.meas.add (measurable_const.mul hR.meas))).mul hF.meas).aestronglyMeasurable
  have hW₀ := exp_tilt_weight hS₀ hR t₀
  have h_intF0 :
      Integrable (fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω) * F ω) (Measure.conf μ) :=
    Measure.integrable_W_mul (μ := μ) hW₀ hF
  have h_boundF : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (S₀ ω + t * R ω) * (F ω * R ω)‖ ≤ Real.exp M_exp * (KF * KR) := by
    refine Filter.Eventually.of_forall fun ω t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hexp : Real.exp (S₀ ω + t * R ω) ≤ Real.exp M_exp := by
      apply Real.exp_le_exp.mpr
      have h1 : S₀ ω ≤ K₀ := (le_abs_self _).trans (hS₀.bd ω)
      have h2 : t * R ω ≤ (|t₀| + 1) * KR :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul ht1 (hR.bd ω) (abs_nonneg _) (by positivity))
      dsimp only [M_exp]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp
      (mul_le_mul (hF.bd ω) (hR.bd ω) (abs_nonneg _) hKF_nn)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have h_diffF : ∀ᵐ ω ∂(Measure.conf μ), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (S₀ ω + τ * R ω) * F ω)
        (Real.exp (S₀ ω + t * R ω) * (F ω * R ω)) t := by
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hlin : HasDerivAt (fun τ : ℝ ↦ S₀ ω + τ * R ω) (R ω) t := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (R ω)).const_add (S₀ ω)
    have hm := hlin.exp.mul_const (F ω)
    exact hm.congr_deriv (by ring)
  have hN_deriv : HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Real.exp (S₀ ω + t * R ω) * F ω ∂(Measure.conf μ))
      (∫ ω, Real.exp (S₀ ω + t₀ * R ω) * (F ω * R ω) ∂(Measure.conf μ)) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := Measure.conf μ)
      (F := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * F ω)
      (F' := fun (t : ℝ) (ω : S → G) ↦ Real.exp (S₀ ω + t * R ω) * (F ω * R ω))
      (x₀ := t₀) (bound := fun _ ↦ Real.exp M_exp * (KF * KR))
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall h_measF)
      h_intF0
      (((Real.continuous_exp.measurable.comp
        (hS₀.meas.add (measurable_const.mul hR.meas))).mul
          (hF.meas.mul hR.meas)).aestronglyMeasurable)
      h_boundF (integrable_const _) h_diffF).2
  have hZ_deriv := hasDerivAt_integral_exp_tilt μ hS₀ hR t₀
  have hZpos := Measure.integral_W_pos (μ := μ) hW₀
  have hquot := hN_deriv.div hZ_deriv hZpos.ne'
  refine hquot.congr_deriv ?_
  set W₀ := fun ω : S → G ↦ Real.exp (S₀ ω + t₀ * R ω)
  set Z₀ := ∫ ω, W₀ ω ∂(Measure.conf μ)
  have hcov_eq : gibbsCov μ W₀ F R =
      Measure.gibbs μ W₀ (fun ω ↦ F ω * R ω) -
        Measure.gibbs μ W₀ F * Measure.gibbs μ W₀ R := by
    unfold gibbsCov
    set μF := Measure.gibbs μ W₀ F
    set μR := Measure.gibbs μ W₀ R
    have hFR : Measure.Obs (fun ω ↦ F ω * R ω) (KF * KR) :=
      ⟨hF.meas.mul hR.meas, fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul (hF.bd ω) (hR.bd ω) (abs_nonneg _) hKF_nn⟩
    unfold Measure.gibbs
    have hi_FR := Measure.integrable_W_mul (μ := μ) hW₀ hFR
    have hpt : (fun ω ↦ W₀ ω * ((F ω - μF) * (R ω - μR))) =
        fun ω ↦ (W₀ ω * (F ω * R ω) - μF * (W₀ ω * R ω)) +
          (-μR * (W₀ ω * F ω) + (μF * μR) * W₀ ω) := by
      funext ω; ring
    have hi1 : Integrable
        (fun ω ↦ W₀ ω * (F ω * R ω) - μF * (W₀ ω * R ω)) (Measure.conf μ) :=
      hi_FR.sub ((Measure.integrable_W_mul (μ := μ) hW₀ hR).const_mul μF)
    have hi2 : Integrable
        (fun ω ↦ -μR * (W₀ ω * F ω) + (μF * μR) * W₀ ω) (Measure.conf μ) :=
      ((Measure.integrable_W_mul (μ := μ) hW₀ hF).const_mul (-μR)).add
        ((Measure.integrable_W (μ := μ) hW₀).const_mul (μF * μR))
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrFun hpt ω),
        MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_sub hi_FR
          ((Measure.integrable_W_mul (μ := μ) hW₀ hR).const_mul μF),
        MeasureTheory.integral_add
          ((Measure.integrable_W_mul (μ := μ) hW₀ hF).const_mul (-μR))
          ((Measure.integrable_W (μ := μ) hW₀).const_mul (μF * μR)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    change (_ / Z₀) = (_ / Z₀) - μF * μR
    have hZne : Z₀ ≠ 0 := hZpos.ne'
    have hμF_def : (∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) = μF * Z₀ :=
      (div_eq_iff hZne).mp rfl
    have hμR_def : (∫ ω, W₀ ω * R ω ∂(Measure.conf μ)) = μR * Z₀ :=
      (div_eq_iff hZne).mp rfl
    have hZ_def : (∫ ω, W₀ ω ∂(Measure.conf μ)) = Z₀ := rfl
    rw [hμF_def, hμR_def, hZ_def]
    field_simp [hZne]
    ring
  rw [hcov_eq]
  unfold Measure.gibbs
  change ((∫ ω, W₀ ω * (F ω * R ω) ∂(Measure.conf μ)) * Z₀ -
      (∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) *
        (∫ ω, W₀ ω * R ω ∂(Measure.conf μ))) / Z₀ ^ 2 =
    (∫ ω, W₀ ω * (F ω * R ω) ∂(Measure.conf μ)) / Z₀ -
      ((∫ ω, W₀ ω * F ω ∂(Measure.conf μ)) / Z₀) *
        ((∫ ω, W₀ ω * R ω ∂(Measure.conf μ)) / Z₀)
  field_simp [hZpos.ne']

/-! ### Row CSH1b: Single-coupling temporal cut & mid-slab opening on `boxHalf4D` / `boxFull4D` -/

/-- Temporal cut plaquette predicate at slice `L - 1 (mod L)`. -/
def isCutPlaq4D {N : Fin 4 → ℕ} (L : ℕ) (p : Plaquette4D N) : Bool :=
  decide ((p.1 0).val % L = L - 1 ∧ p.2.1.1 = 0)

/-- Temporal mid-slab plaquette predicate at slice `L / 2 - 1 (mod L)`. -/
def isMidSlabPlaq4D {N : Fin 4 → ℕ} (L : ℕ) (p : Plaquette4D N) : Bool :=
  decide ((p.1 0).val % L = L / 2 - 1 ∧ p.2.1.1 = 0)

/-- Finset of temporal cut plaquettes on `N` with period `L`. -/
def cutPlaquettes4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) :
    Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ isCutPlaq4D L p

/-- Finset of temporal mid-slab plaquettes on `N` with period `L`. -/
def midSlabPlaquettes4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L : ℕ) :
    Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ isMidSlabPlaq4D L p

/-- Per-plaquette coupling along `(τ, u)` cut-and-mid-slab interpolation at fixed `β`. -/
def cutMidPlaqCoupling {N : Fin 4 → ℕ} (L : ℕ) (β τ u : ℝ) (p : Plaquette4D N) : ℝ :=
  if isCutPlaq4D L p then τ * β
  else if isMidSlabPlaq4D L p then u * β
  else β

/-- Two-parameter `(τ, u)` cut-and-mid-slab Boltzmann weight at a single fixed coupling `β`. -/
def cutMidSlabBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (L : ℕ) (s : G → ℝ) (β τ u : ℝ) (U : Link4D N → G) : ℝ :=
  Real.exp (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p))

/-- Temporal cut-opened Boltzmann weight (`u = 1`, interpolating only the cut `τ ∈ [0, 1]`). -/
def cutOpenedBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (L : ℕ) (s : G → ℝ) (β τ : ℝ) (U : Link4D N → G) : ℝ :=
  cutMidSlabBoltzmann4D L s β τ 1 U

private lemma shiftSite4D_embedSite0_of_ne_zero {L : ℕ} [NeZero L]
    (y : Site4D (boxHalf4D L)) {μ : Fin 4} (hμ : μ ≠ 0) :
    shiftSite4D (embedSite0 L y) μ = embedSite0 L (shiftSite4D y μ) := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm hμ)]
    change embedSite0 L y 0 =
      (((Function.update y μ (y μ + 1) 0).val : ℕ) : ZMod (boxFull4D L 0))
    rw [Function.update_of_ne (Ne.symm hμ)]
    rfl
  · change Function.update (embedSite0 L y) μ (embedSite0 L y μ + 1) i.succ =
      Function.update y μ (y μ + 1) i.succ
    by_cases hi : i.succ = μ
    · subst hi; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl

private lemma shiftSite4D_embedSite1_of_lt {L : ℕ} [NeZero L]
    {y : Site4D (boxHalf4D L)} (hy : (y 0).val + 1 < L) (μ : Fin 4) :
    shiftSite4D (embedSite1 L y) μ = embedSite1 L (shiftSite4D y μ) := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · by_cases hμ0 : μ = 0
    · subst hμ0
      change shiftSite4D (embedSite1 L y) 0 0 =
        (((shiftSite4D y 0 0).val + L : ℕ) : ZMod (boxFull4D L 0))
      unfold shiftSite4D
      rw [Function.update_self, Function.update_self]
      have h1L : 1 < boxHalf4D L 0 := by simp only [boxHalf4D_zero]; omega
      have hc := zmod_val_add_nat_cases (y 0) (u := 1) h1L
      have hbh : boxHalf4D L 0 = L := rfl
      have hval : (y 0 + 1).val = (y 0).val + 1 := by
        rw [Nat.cast_one] at hc
        rcases hc with hc | hc <;> omega
      rw [hval]
      change (((y 0).val + L : ℕ) : ZMod (boxFull4D L 0)) + 1 =
        (((y 0).val + 1 + L : ℕ) : ZMod (boxFull4D L 0))
      push_cast
      ring
    · unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hμ0)]
      change embedSite1 L y 0 =
        (((Function.update y μ (y μ + 1) 0).val + L : ℕ) : ZMod (boxFull4D L 0))
      rw [Function.update_of_ne (Ne.symm hμ0)]
      rfl
  · change Function.update (embedSite1 L y) μ (embedSite1 L y μ + 1) i.succ =
      Function.update y μ (y μ + 1) i.succ
    by_cases hi : i.succ = μ
    · subst hi; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl

private lemma shiftSite4D_embedSite1_of_ne_zero {L : ℕ} [NeZero L]
    (y : Site4D (boxHalf4D L)) {μ : Fin 4} (hμ : μ ≠ 0) :
    shiftSite4D (embedSite1 L y) μ = embedSite1 L (shiftSite4D y μ) := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm hμ)]
    change embedSite1 L y 0 =
      (((Function.update y μ (y μ + 1) 0).val + L : ℕ) : ZMod (boxFull4D L 0))
    rw [Function.update_of_ne (Ne.symm hμ)]
    rfl
  · change Function.update (embedSite1 L y) μ (embedSite1 L y μ + 1) i.succ =
      Function.update y μ (y μ + 1) i.succ
    by_cases hi : i.succ = μ
    · subst hi; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl

private lemma plaqHolonomy_embedSite0_of_not_cut {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} [NeZero L] (V : Link4D (boxFull4D L) → G)
    (p : Plaquette4D (boxHalf4D L)) (hnc : isCutPlaq4D L p = false) :
    plaquetteHolonomy4D V (embedSite0 L p.1, p.2) =
      plaquetteHolonomy4D (halfProj0 G L V) p := by
  have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
  by_cases ht : (p.1 0).val + 1 < L
  · unfold plaquetteHolonomy4D
    dsimp only [halfProj0_apply]
    rw [shiftSite4D_embedSite0 ht, shiftSite4D_embedSite0 ht]
  · have hval : (p.1 0).val = L - 1 := by omega
    have hmod : (p.1 0).val % L = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt, hval]
    have hp1_ne : p.2.1.1 ≠ 0 := by
      intro hp0
      have : isCutPlaq4D L p = true := decide_eq_true ⟨hmod, hp0⟩
      rw [hnc] at this
      exact Bool.noConfusion this
    have hp2_ne : p.2.1.2 ≠ 0 := by
      have hlt := p.2.2
      omega
    unfold plaquetteHolonomy4D
    dsimp only [halfProj0_apply]
    rw [shiftSite4D_embedSite0_of_ne_zero p.1 hp1_ne,
        shiftSite4D_embedSite0_of_ne_zero p.1 hp2_ne]

private lemma plaqHolonomy_embedSite1_of_not_cut {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} [NeZero L] (V : Link4D (boxFull4D L) → G)
    (p : Plaquette4D (boxHalf4D L)) (hnc : isCutPlaq4D L p = false) :
    plaquetteHolonomy4D V (embedSite1 L p.1, p.2) =
      plaquetteHolonomy4D (halfProj1 G L V) p := by
  have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
  by_cases ht : (p.1 0).val + 1 < L
  · unfold plaquetteHolonomy4D
    dsimp only [halfProj1_apply]
    rw [shiftSite4D_embedSite1_of_lt ht, shiftSite4D_embedSite1_of_lt ht]
  · have hval : (p.1 0).val = L - 1 := by omega
    have hmod : (p.1 0).val % L = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt, hval]
    have hp1_ne : p.2.1.1 ≠ 0 := by
      intro hp0
      have : isCutPlaq4D L p = true := decide_eq_true ⟨hmod, hp0⟩
      rw [hnc] at this
      exact Bool.noConfusion this
    have hp2_ne : p.2.1.2 ≠ 0 := by
      have hlt := p.2.2
      omega
    unfold plaquetteHolonomy4D
    dsimp only [halfProj1_apply]
    rw [shiftSite4D_embedSite1_of_ne_zero p.1 hp1_ne,
        shiftSite4D_embedSite1_of_ne_zero p.1 hp2_ne]

private lemma isCutPlaq4D_embedSite0 {L : ℕ} [NeZero L] (p : Plaquette4D (boxHalf4D L)) :
    isCutPlaq4D L ((embedSite0 L p.1, p.2) : Plaquette4D (boxFull4D L)) = isCutPlaq4D L p := by
  unfold isCutPlaq4D
  dsimp only
  rw [embedSite0_val_zero]

private lemma isCutPlaq4D_embedSite1 {L : ℕ} [NeZero L] (p : Plaquette4D (boxHalf4D L)) :
    isCutPlaq4D L ((embedSite1 L p.1, p.2) : Plaquette4D (boxFull4D L)) = isCutPlaq4D L p := by
  unfold isCutPlaq4D
  dsimp only
  rw [embedSite1_val_zero, Nat.add_mod_right]

private lemma isMidSlabPlaq4D_embedSite0 {L : ℕ} [NeZero L] (p : Plaquette4D (boxHalf4D L)) :
    isMidSlabPlaq4D L ((embedSite0 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
      isMidSlabPlaq4D L p := by
  unfold isMidSlabPlaq4D
  dsimp only
  rw [embedSite0_val_zero]

private lemma isMidSlabPlaq4D_embedSite1 {L : ℕ} [NeZero L] (p : Plaquette4D (boxHalf4D L)) :
    isMidSlabPlaq4D L ((embedSite1 L p.1, p.2) : Plaquette4D (boxFull4D L)) =
      isMidSlabPlaq4D L p := by
  unfold isMidSlabPlaq4D
  dsimp only
  rw [embedSite1_val_zero, Nat.add_mod_right]

private lemma cutMidSlab_weight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ u : ℝ) :
    ∃ m M : ℝ, Measure.Weight (cutMidSlabBoltzmann4D (N := N) L s β τ u) m M := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  set C_max := (|τ * β| + |u * β| + |β|) * b * (Fintype.card (Plaquette4D N) : ℝ)
  have hcont : Continuous (cutMidSlabBoltzmann4D (N := N) L s β τ u) := by
    unfold cutMidSlabBoltzmann4D
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun p _ ↦ ?_)
    exact continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hbd : ∀ U : Link4D N → G,
      |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| ≤
        C_max := by
    intro U
    have hterm : ∀ p : Plaquette4D N,
        |cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| ≤
          (|τ * β| + |u * β| + |β|) * b := by
      intro p
      rw [abs_mul]
      refine mul_le_mul ?_ (hb _) (abs_nonneg _) (by positivity)
      unfold cutMidPlaqCoupling
      split_ifs <;> linarith [abs_nonneg (τ * β), abs_nonneg (u * β), abs_nonneg β]
    calc |∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)|
        ≤ ∑ p : Plaquette4D N, |cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Plaquette4D N, (|τ * β| + |u * β| + |β|) * b :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = C_max := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [C_max]
          ring
  refine ⟨Real.exp (-C_max), Real.exp C_max,
    ⟨hcont.measurable, Real.exp_pos _, fun U ↦ ?_, fun U ↦ ?_⟩⟩
  · apply Real.exp_le_exp.mpr
    have hna := neg_abs_le
      (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p))
    have hbdU := hbd U
    linarith
  · exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbd U))

private def splitPlaqEquiv (L : ℕ) [NeZero L] :
    Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) ≃ Plaquette4D (boxFull4D L) :=
  (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L))
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }).symm.trans
    ((splitSiteEquiv L).prodCongr (Equiv.refl _))

/-- **CSH1 (`cutOpened_swapDefect_eq_zero`):**
    At `τ = 0` (temporal cut plaquettes opened), the `boxFull4D L` Boltzmann weight factors
    identically into two independent copies of `boxHalf4D L` under `splitConfigEquiv`, so
    `2 * log Z_half(0) - log Z_full(0) = 0` at every coupling `β`. -/
theorem cutOpened_swapDefect_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) [NeZero L] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β : ℝ) :
    2 * Real.log (∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 U
          ∂(linkHaar4D G (boxHalf4D L))) -
      Real.log (∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0 V
          ∂(linkHaar4D G (boxFull4D L))) = 0 := by
  have hsplit_pt : ∀ V : Link4D (boxFull4D L) → G,
      cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0 V =
        splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0) V := by
    intro V
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D splitWeight
    rw [← Real.exp_add]
    congr 1
    rw [← Equiv.sum_comp (splitPlaqEquiv L), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      change cutMidPlaqCoupling L β 0 1 (embedSite0 L p.1, p.2) *
          s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) = _
      unfold cutMidPlaqCoupling
      rw [isCutPlaq4D_embedSite0, isMidSlabPlaq4D_embedSite0]
      cases hcut : isCutPlaq4D L p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [plaqHolonomy_embedSite0_of_not_cut V p hcut]
      · simp
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      change cutMidPlaqCoupling L β 0 1 (embedSite1 L p.1, p.2) *
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)) = _
      unfold cutMidPlaqCoupling
      rw [isCutPlaq4D_embedSite1, isMidSlabPlaq4D_embedSite1]
      cases hcut : isCutPlaq4D L p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [plaqHolonomy_embedSite1_of_not_cut V p hcut]
      · simp
  obtain ⟨mh, Mh, hWh⟩ := cutMidSlab_weight (N := boxHalf4D L) L hs hb β 0 1
  have hZpos : 0 < ∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 U
      ∂(linkHaar4D G (boxHalf4D L)) := Measure.integral_W_pos (μ := probHaar G) hWh
  have hmp := measurePreserving_splitConfigEquiv G L
  have hZfull :
      (∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β 0 V
          ∂(linkHaar4D G (boxFull4D L))) =
        (∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 U
            ∂(linkHaar4D G (boxHalf4D L))) *
          (∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 U
            ∂(linkHaar4D G (boxHalf4D L))) := by
    simp_rw [hsplit_pt]
    change (∫ V, splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0) V
        ∂(Measure.conf (probHaar G))) = _
    rw [← hmp.integral_comp' (splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0))]
    have heq :
        (fun q : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
          splitWeight (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0)
            (splitConfigEquiv G L q)) =
          fun q ↦ cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 q.1 *
            cutOpenedBoltzmann4D (N := boxHalf4D L) L s β 0 q.2 := by
      funext q
      unfold splitWeight halfProj0 halfProj1
      rw [MeasurableEquiv.symm_apply_apply]
    rw [heq]
    exact MeasureTheory.integral_prod_mul _ _
  rw [hZfull, Real.log_mul hZpos.ne' hZpos.ne']
  ring

private lemma gibbs_comp_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (v : Site4D N) (W F : (Link4D N → G) → ℝ) :
    Measure.gibbs (probHaar G) (fun U ↦ W (shiftConfig v U)) (fun U ↦ F (shiftConfig v U)) =
      Measure.gibbs (probHaar G) W F := by
  have hmp := measurePreserving_shiftConfig (G := G) (N := N) v
  unfold Measure.gibbs
  have hnum : (∫ U, W (shiftConfig v U) * F (shiftConfig v U) ∂(Measure.conf (probHaar G))) =
      ∫ U, W U * F U ∂(Measure.conf (probHaar G)) :=
    hmp.integral_comp' (fun U ↦ W U * F U)
  have hden : (∫ U, W (shiftConfig v U) ∂(Measure.conf (probHaar G))) =
      ∫ U, W U ∂(Measure.conf (probHaar G)) :=
    hmp.integral_comp' W
  rw [hnum, hden]

/-- **CSH1 (`cutMidSlab_zero_expect_eq`):**
    At `u = 0` (mid-slab plaquettes at `L / 2 - 1 (mod L)` opened) and ANY `τ : ℝ` (`6 ≤ L`),
    time-shifting by `L / 2` moves the open mid-slab to the wrap seam `L - 1 (mod L)` while
    placing every cut plaquette `p₀ ∈ cutPlaquettes4D (boxHalf4D L) L` strictly inside the
    first block, yielding exact expectation equality between `boxHalf4D L` and `boxFull4D L`. -/
theorem cutMidSlab_zero_expect_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β τ : ℝ)
    {p₀ : Plaquette4D (boxHalf4D L)} (hp₀ : p₀ ∈ cutPlaquettes4D (boxHalf4D L) L) :
    Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ 0)
        (fun U ↦ s (plaquetteHolonomy4D U p₀)) =
      Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ 0)
        (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p₀.1, p₀.2))) := by
  set m : ℕ := L / 2
  have hm3 : 3 ≤ m := by omega
  have hm_lt_L : m < L := by omega
  let vh : Site4D (boxHalf4D L) := Fin.cases ((m : ℕ) : ZMod (boxHalf4D L 0)) (fun _ ↦ 0)
  let vf : Site4D (boxFull4D L) := Fin.cases ((m : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hvh0 : (vh 0).val = m := ZMod.val_natCast_of_lt (by simp only [boxHalf4D_zero]; omega)
  have hvf0 : (vf 0).val = m := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
  let W_h' : (Link4D (boxHalf4D L) → G) → ℝ :=
    fun U ↦ cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ 0 (shiftConfig vh U)
  let W_f' : (Link4D (boxFull4D L) → G) → ℝ :=
    fun V ↦ cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ 0 (shiftConfig vf V)
  -- Mod-L identity for shifted embedded times
  have hmod_emb0 : ∀ y : Site4D (boxHalf4D L),
      ((embedSite0 L y + vf) 0).val % L = ((y + vh) 0).val % L := by
    intro y
    have hy : (y 0).val < L := ZMod.val_lt (y 0)
    have h1 : ((embedSite0 L y + vf) 0).val = (y 0).val + m := by
      change (embedSite0 L y 0 + vf 0).val = _
      have hc := zmod_val_add_nat_cases (embedSite0 L y 0)
        (u := m) (by simp only [boxFull4D_zero]; omega)
      have heq_vf : vf 0 = ((m : ℕ) : ZMod (boxFull4D L 0)) := rfl
      rw [← heq_vf] at hc
      have he0 := embedSite0_val_zero L y
      have hbf : boxFull4D L 0 = 2 * L := rfl
      rcases hc with hc | hc <;> omega
    have h2 : ((y + vh) 0).val % L = ((y 0).val + m) % L := by
      change (y 0 + vh 0).val % L = _
      rw [ZMod.val_add, hvh0]
      change ((y 0).val + m) % L % L = ((y 0).val + m) % L
      exact Nat.mod_mod _ _
    rw [h1, h2]
  have hmod_emb1 : ∀ y : Site4D (boxHalf4D L),
      ((embedSite1 L y + vf) 0).val % L = ((y + vh) 0).val % L := by
    intro y
    have hy : (y 0).val < L := ZMod.val_lt (y 0)
    have h1 : ((embedSite1 L y + vf) 0).val % L = ((y 0).val + m) % L := by
      change (embedSite1 L y 0 + vf 0).val % L = _
      rw [ZMod.val_add, embedSite1_val_zero, hvf0]
      have hbf : boxFull4D L 0 = 2 * L := rfl
      rw [hbf]
      rcases Nat.lt_or_ge ((y 0).val + L + m) (2 * L) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        have : (y 0).val + L + m = ((y 0).val + m) + L := by omega
        rw [this, Nat.add_mod_right]
      · have hsub : ((y 0).val + L + m) % (2 * L) = (y 0).val + m - L := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hsub]
        have hlt2 : (y 0).val + m - L < L := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have hge2 : L ≤ (y 0).val + m := by omega
        rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2]
    have h2 : ((y + vh) 0).val % L = ((y 0).val + m) % L := by
      change (y 0 + vh 0).val % L = _
      rw [ZMod.val_add, hvh0]
      change ((y 0).val + m) % L % L = ((y 0).val + m) % L
      exact Nat.mod_mod _ _
    rw [h1, h2]
  -- W_f' factors as splitWeight W_h'
  have hsplit : ∀ V : Link4D (boxFull4D L) → G, W_f' V = splitWeight W_h' V := by
    intro V
    dsimp only [W_f', W_h']
    unfold cutMidSlabBoltzmann4D splitWeight
    rw [← Real.exp_add]
    congr 1
    have hsum_f :
        (∑ q : Plaquette4D (boxFull4D L),
            cutMidPlaqCoupling L β τ 0 q * s (plaquetteHolonomy4D (shiftConfig vf V) q)) =
          ∑ q : Plaquette4D (boxFull4D L),
            cutMidPlaqCoupling L β τ 0 (q.1 + vf, q.2) * s (plaquetteHolonomy4D V q) := by
      rw [← Equiv.sum_comp ((Equiv.addRight vf).prodCongr (Equiv.refl _))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change cutMidPlaqCoupling L β τ 0 (q.1 + vf, q.2) *
          s (plaquetteHolonomy4D (shiftConfig vf V) (q.1 + vf, q.2)) = _
      rw [plaquetteHolonomy4D_shiftConfig]
    have hsum_h : ∀ U : Link4D (boxHalf4D L) → G,
        (∑ p : Plaquette4D (boxHalf4D L),
            cutMidPlaqCoupling L β τ 0 p * s (plaquetteHolonomy4D (shiftConfig vh U) p)) =
          ∑ p : Plaquette4D (boxHalf4D L),
            cutMidPlaqCoupling L β τ 0 (p.1 + vh, p.2) * s (plaquetteHolonomy4D U p) := by
      intro U
      rw [← Equiv.sum_comp ((Equiv.addRight vh).prodCongr (Equiv.refl _))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change cutMidPlaqCoupling L β τ 0 (p.1 + vh, p.2) *
          s (plaquetteHolonomy4D (shiftConfig vh U) (p.1 + vh, p.2)) = _
      rw [plaquetteHolonomy4D_shiftConfig]
    rw [hsum_f, hsum_h (halfProj0 G L V), hsum_h (halfProj1 G L V),
        ← Equiv.sum_comp (splitPlaqEquiv L), Fintype.sum_sum_type]
    have hcoup0 : ∀ p : Plaquette4D (boxHalf4D L),
        cutMidPlaqCoupling L β τ 0 (embedSite0 L p.1 + vf, p.2) =
          cutMidPlaqCoupling L β τ 0 (p.1 + vh, p.2) := by
      intro p
      unfold cutMidPlaqCoupling isCutPlaq4D isMidSlabPlaq4D
      dsimp only
      rw [hmod_emb0 p.1]
    have hcoup1 : ∀ p : Plaquette4D (boxHalf4D L),
        cutMidPlaqCoupling L β τ 0 (embedSite1 L p.1 + vf, p.2) =
          cutMidPlaqCoupling L β τ 0 (p.1 + vh, p.2) := by
      intro p
      unfold cutMidPlaqCoupling isCutPlaq4D isMidSlabPlaq4D
      dsimp only
      rw [hmod_emb1 p.1]
    have hwrap_zero : ∀ p : Plaquette4D (boxHalf4D L),
        isCutPlaq4D L p = true → cutMidPlaqCoupling L β τ 0 (p.1 + vh, p.2) = 0 := by
      intro p hcut
      obtain ⟨hmod_p, hp0⟩ := of_decide_eq_true hcut
      have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
      have hy_eq : (p.1 0).val = L - 1 := by
        rw [Nat.mod_eq_of_lt hy_lt] at hmod_p; exact hmod_p
      have hsh_mod : ((p.1 + vh) 0).val % L = m - 1 := by
        change (p.1 0 + vh 0).val % L = m - 1
        rw [ZMod.val_add, hy_eq, hvh0]
        have hbh : boxHalf4D L 0 = L := rfl
        rw [hbh, Nat.mod_mod]
        have hsum_eq : L - 1 + m = (m - 1) + L := by omega
        rw [hsum_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnot_cut : isCutPlaq4D L (p.1 + vh, p.2) = false := by
        unfold isCutPlaq4D; dsimp only
        rw [decide_eq_false_iff_not]
        intro ⟨hc, _⟩; rw [hsh_mod] at hc; omega
      have his_mid : isMidSlabPlaq4D L (p.1 + vh, p.2) = true := by
        unfold isMidSlabPlaq4D; dsimp only
        exact decide_eq_true ⟨hsh_mod, hp0⟩
      unfold cutMidPlaqCoupling
      rw [hnot_cut, his_mid]
      simp
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      change cutMidPlaqCoupling L β τ 0 (embedSite0 L p.1 + vf, p.2) *
          s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) = _
      rw [hcoup0 p]
      cases hcut : isCutPlaq4D L p
      · rw [plaqHolonomy_embedSite0_of_not_cut V p hcut]
      · rw [hwrap_zero p hcut, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      change cutMidPlaqCoupling L β τ 0 (embedSite1 L p.1 + vf, p.2) *
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)) = _
      rw [hcoup1 p]
      cases hcut : isCutPlaq4D L p
      · rw [plaqHolonomy_embedSite1_of_not_cut V p hcut]
      · rw [hwrap_zero p hcut, zero_mul, zero_mul]
  -- Locate shifted preimage y₀ = p₀.1 - vh inside first block (y₀ 0 < L - 1)
  let y₀ : Site4D (boxHalf4D L) := p₀.1 - vh
  have hp₀_cut : isCutPlaq4D L p₀ = true := (Finset.mem_filter.mp hp₀).2
  obtain ⟨hp₀_mod, _⟩ := of_decide_eq_true hp₀_cut
  have hp₀_val : (p₀.1 0).val = L - 1 := by
    have hlt : (p₀.1 0).val < L := ZMod.val_lt (p₀.1 0)
    rw [Nat.mod_eq_of_lt hlt] at hp₀_mod
    exact hp₀_mod
  have hy₀_add_vh : y₀ + vh = p₀.1 := sub_add_cancel p₀.1 vh
  have hy₀_val : (y₀ 0).val = L - 1 - m := by
    have h1 : ((y₀ + vh) 0).val = L - 1 := by rw [hy₀_add_vh, hp₀_val]
    change (y₀ 0 + vh 0).val = L - 1 at h1
    have hc := zmod_val_add_nat_cases (y₀ 0) (u := m) (by simp only [boxHalf4D_zero]; omega)
    have heq_vh : vh 0 = ((m : ℕ) : ZMod (boxHalf4D L 0)) := rfl
    rw [← heq_vh] at hc
    have hy₀_lt : (y₀ 0).val < boxHalf4D L 0 := ZMod.val_lt (y₀ 0)
    have hbh : boxHalf4D L 0 = L := rfl
    rcases hc with hc | hc <;> omega
  have hy₀_lt : (y₀ 0).val + 1 < L := by omega
  have hemb_add_vf : embedSite0 L y₀ + vf = embedSite0 L p₀.1 := by
    funext ρ
    refine Fin.cases ?_ (fun i ↦ ?_) ρ
    · change embedSite0 L y₀ 0 + vf 0 = embedSite0 L p₀.1 0
      apply ZMod.val_injective
      have h1 : (embedSite0 L y₀ 0 + vf 0).val = (y₀ 0).val + m := by
        have hc := zmod_val_add_nat_cases (embedSite0 L y₀ 0)
          (u := m) (by simp only [boxFull4D_zero]; omega)
        have heq_vf : vf 0 = ((m : ℕ) : ZMod (boxFull4D L 0)) := rfl
        rw [← heq_vf] at hc
        have he0 := embedSite0_val_zero L y₀
        have hbf : boxFull4D L 0 = 2 * L := rfl
        rcases hc with hc | hc <;> omega
      rw [h1, embedSite0_val_zero, hp₀_val, hy₀_val]
      omega
    · change y₀ i.succ + 0 = p₀.1 i.succ
      rw [add_zero]
      change p₀.1 i.succ - 0 = p₀.1 i.succ
      exact sub_zero _
  obtain ⟨mh, Mh, hWh⟩ := cutMidSlab_weight (N := boxHalf4D L) L hs hb β τ 0
  have hWh' : Measure.Weight W_h' mh Mh :=
    ⟨hWh.meas.comp (shiftConfig vh).measurable, hWh.mpos,
      fun U ↦ hWh.lo (shiftConfig vh U), fun U ↦ hWh.hi (shiftConfig vh U)⟩
  have hobs_y₀ : Measure.Obs (fun U : Link4D (boxHalf4D L) → G ↦
      s (plaquetteHolonomy4D U (y₀, p₀.2))) b :=
    plaq_obs hs hb (y₀, p₀.2)
  calc Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ 0)
        (fun U ↦ s (plaquetteHolonomy4D U p₀))
      = Measure.gibbs (probHaar G) W_h'
          (fun U ↦ s (plaquetteHolonomy4D (shiftConfig vh U) p₀)) :=
        (gibbs_comp_shiftConfig vh _ _).symm
    _ = Measure.gibbs (probHaar G) W_h'
          (fun U ↦ s (plaquetteHolonomy4D U (y₀, p₀.2))) := by
        congr 1; funext U
        have hp_eq : p₀ = (y₀ + vh, p₀.2) := Prod.ext hy₀_add_vh.symm rfl
        conv_lhs => rw [hp_eq]
        rw [plaquetteHolonomy4D_shiftConfig]
    _ = Measure.gibbs (probHaar G) (splitWeight W_h')
          (fun V ↦ s (plaquetteHolonomy4D (halfProj0 G L V) (y₀, p₀.2))) :=
        (gibbs_splitWeight_fst hWh' hobs_y₀).symm
    _ = Measure.gibbs (probHaar G) W_f'
          (fun V ↦ s (plaquetteHolonomy4D (shiftConfig vf V) (embedSite0 L p₀.1, p₀.2))) := by
        rw [← funext hsplit]
        congr 1; funext V
        rw [← hemb_add_vf, plaquetteHolonomy4D_shiftConfig]
        have hnc : isCutPlaq4D L (y₀, p₀.2) = false := by
          unfold isCutPlaq4D; dsimp only
          rw [decide_eq_false_iff_not]
          intro ⟨hc, _⟩
          have : (y₀ 0).val < L := ZMod.val_lt (y₀ 0)
          rw [Nat.mod_eq_of_lt this] at hc
          omega
        rw [plaqHolonomy_embedSite0_of_not_cut V (y₀, p₀.2) hnc]
    _ = Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ 0)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p₀.1, p₀.2))) :=
        gibbs_comp_shiftConfig vf
          (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ 0)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p₀.1, p₀.2)))

private lemma card_cutPlaquettes_half_le (L : ℕ) [NeZero L] :
    (cutPlaquettes4D (boxHalf4D L) L).card ≤ 24 * L ^ 3 := by
  let f : (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3 →
      Plaquette4D (boxHalf4D L) := fun q ↦
    let x : Site4D (boxHalf4D L) :=
      Fin.cases (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.1 i)
    let pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
      ⟨(0, q.2.succ), Fin.succ_pos q.2⟩
    (x, pq)
  have hsub : cutPlaquettes4D (boxHalf4D L) L ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨hmod, hp0⟩ := of_decide_eq_true (Finset.mem_filter.mp hp).2
    have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
    have hy_eq : (p.1 0).val = L - 1 := by rw [Nat.mod_eq_of_lt hy_lt] at hmod; exact hmod
    have hp2_ne : p.2.1.2 ≠ 0 := by have := p.2.2; omega
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
    refine Finset.mem_image.mpr ⟨(fun i ↦ p.1 i.succ, j), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ (Subtype.ext (Prod.ext hp0.symm hj))
    funext ρ
    refine Fin.cases ?_ (fun _ ↦ rfl) ρ
    change (((L - 1 : ℕ) : ZMod (boxHalf4D L 0))) = p.1 0
    rw [← hy_eq, ZMod.natCast_zmod_val]
  calc (cutPlaquettes4D (boxHalf4D L) L).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3)).card :=
        Finset.card_image_le
    _ = 24 * L ^ 3 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three,
            ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
        dsimp [boxHalf4D]
        ring

private lemma card_midSlabPlaquettes_half_le (L : ℕ) [NeZero L] :
    (midSlabPlaquettes4D (boxHalf4D L) L).card ≤ 24 * L ^ 3 := by
  let f : (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3 →
      Plaquette4D (boxHalf4D L) := fun q ↦
    let x : Site4D (boxHalf4D L) :=
      Fin.cases (((L / 2 - 1 : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.1 i)
    let pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
      ⟨(0, q.2.succ), Fin.succ_pos q.2⟩
    (x, pq)
  have hsub : midSlabPlaquettes4D (boxHalf4D L) L ⊆ Finset.univ.image f := by
    intro p hp
    obtain ⟨hmod, hp0⟩ := of_decide_eq_true (Finset.mem_filter.mp hp).2
    have hy_lt : (p.1 0).val < L := ZMod.val_lt (p.1 0)
    have hy_eq : (p.1 0).val = L / 2 - 1 := by rw [Nat.mod_eq_of_lt hy_lt] at hmod; exact hmod
    have hp2_ne : p.2.1.2 ≠ 0 := by have := p.2.2; omega
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp2_ne
    refine Finset.mem_image.mpr ⟨(fun i ↦ p.1 i.succ, j), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ (Subtype.ext (Prod.ext hp0.symm hj))
    funext ρ
    refine Fin.cases ?_ (fun _ ↦ rfl) ρ
    change (((L / 2 - 1 : ℕ) : ZMod (boxHalf4D L 0))) = p.1 0
    rw [← hy_eq, ZMod.natCast_zmod_val]
  calc (midSlabPlaquettes4D (boxHalf4D L) L).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) × Fin 3)).card :=
        Finset.card_image_le
    _ = 24 * L ^ 3 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fin.prod_univ_three,
            ZMod.card, ZMod.card, ZMod.card, Fintype.card_fin]
        dsimp [boxHalf4D]
        ring

private lemma card_midSlabPlaquettes_full_le (L : ℕ) [NeZero L] :
    (midSlabPlaquettes4D (boxFull4D L) L).card ≤ 48 * L ^ 3 := by
  let f : Plaquette4D (boxHalf4D L) ⊕ Plaquette4D (boxHalf4D L) → Plaquette4D (boxFull4D L) :=
    splitPlaqEquiv L
  have himg : midSlabPlaquettes4D (boxFull4D L) L =
      (midSlabPlaquettes4D (boxHalf4D L) L).map
        ⟨fun p ↦ f (Sum.inl p),
          fun a b h ↦ Sum.inl.inj ((splitPlaqEquiv L).injective h)⟩ ∪
      (midSlabPlaquettes4D (boxHalf4D L) L).map
        ⟨fun p ↦ f (Sum.inr p),
          fun a b h ↦ Sum.inr.inj ((splitPlaqEquiv L).injective h)⟩ := by
    ext q
    simp only [midSlabPlaquettes4D, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map]
    constructor
    · intro hq
      obtain ⟨s, rfl⟩ := (splitPlaqEquiv L).surjective q
      rcases s with p | p
      · left; refine ⟨p, ?_, rfl⟩
        rw [← isMidSlabPlaq4D_embedSite0]; exact hq
      · right; refine ⟨p, ?_, rfl⟩
        rw [← isMidSlabPlaq4D_embedSite1]; exact hq
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · change isMidSlabPlaq4D L (embedSite0 L p.1, p.2) = true
        rw [isMidSlabPlaq4D_embedSite0]; exact hp
      · change isMidSlabPlaq4D L (embedSite1 L p.1, p.2) = true
        rw [isMidSlabPlaq4D_embedSite1]; exact hp
  rw [himg]
  have hc := card_midSlabPlaquettes_half_le L
  have hu := Finset.card_union_le
    ((midSlabPlaquettes4D (boxHalf4D L) L).map
      ⟨fun p ↦ f (Sum.inl p), fun a b h ↦ Sum.inl.inj ((splitPlaqEquiv L).injective h)⟩)
    ((midSlabPlaquettes4D (boxHalf4D L) L).map
      ⟨fun p ↦ f (Sum.inr p), fun a b h ↦ Sum.inr.inj ((splitPlaqEquiv L).injective h)⟩)
  rw [Finset.card_map, Finset.card_map] at hu
  omega

/-- **CSH1 (`swapDefect4D_le_of_cutMidSlab_cov`):**
    Single-coupling (`0 ≤ β`, `6 ≤ L`) cut-and-mid-slab representation of `swapDefect4D`:
    differentiating only `τ ∈ [0, 1]` on `cutPlaquettes4D` (from `cutOpened_swapDefect_eq_zero`)
    and `u ∈ [0, 1]` on `midSlabPlaquettes4D` (from `cutMidSlab_zero_expect_eq`) bounds
    `swapDefect4D G s β L` by `3456 * β^2 * L^6 * C_cov` at the single coupling `β`,
    bypassing `[0, β]` bulk phase transitions completely. -/
theorem swapDefect4D_le_of_cutMidSlab_cov
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 6 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β C_cov : ℝ} (hβ : 0 ≤ β) (hC_nn : 0 ≤ C_cov)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u)
          (fun U ↦ s (plaquetteHolonomy4D U p))
          (fun U ↦ s (plaquetteHolonomy4D U q))| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      ∀ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))
          (fun V ↦ s (plaquetteHolonomy4D V q))| ≤ C_cov) :
    swapDefect4D G s β L ≤ 3456 * β ^ 2 * (L : ℝ) ^ 6 * C_cov := by
  have : NeZero L := ⟨by omega⟩
  have hL_pos : 0 < L := by omega
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hdisj : ∀ {N : Fin 4 → ℕ} (p : Plaquette4D N),
      isCutPlaq4D L p = true → isMidSlabPlaq4D L p = false := by
    intro N p hcut
    obtain ⟨hm1, _⟩ := of_decide_eq_true hcut
    unfold isMidSlabPlaq4D
    rw [decide_eq_false_iff_not]
    intro ⟨hm2, _⟩
    rw [hm1] at hm2
    omega
  -- Action decomposition into base + τ * K + u * D
  let K_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ cutPlaquettes4D N L, s (plaquetteHolonomy4D U p)
  let D_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ q ∈ midSlabPlaquettes4D N L, s (plaquetteHolonomy4D U q)
  let B_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ β * ∑ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ !isCutPlaq4D L p && !isMidSlabPlaq4D L p),
        s (plaquetteHolonomy4D U p)
  have hact_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ u : ℝ) (U : Link4D N → G),
      (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)) =
        B_act N U + τ * K_act N U + u * D_act N U := by
    intro N _ τ u U
    dsimp only [B_act, K_act, D_act]
    rw [← mul_assoc, ← mul_assoc, cutPlaquettes4D, midSlabPlaquettes4D,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold cutMidPlaqCoupling
    cases hc : isCutPlaq4D L p
    · cases hm : isMidSlabPlaq4D L p <;> simp
    · rw [hdisj p hc]
      simp
  have hobs_B : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KB, Measure.Obs (B_act N) KB := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ plaq_obs hs hb p)⟩
  have hobs_K : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KK, Measure.Obs (K_act N) KK := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun p _ ↦ plaq_obs hs hb p)⟩
  have hobs_D : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ∃ KD, Measure.Obs (D_act N) KD := fun N _ ↦
    ⟨_, obs_smul β (obs_finset_sum _ fun q _ ↦ plaq_obs hs hb q)⟩
  obtain ⟨KBh, hKBh⟩ := hobs_B (boxHalf4D L)
  obtain ⟨KBf, hKBf⟩ := hobs_B (boxFull4D L)
  obtain ⟨KKh, hKKh⟩ := hobs_K (boxHalf4D L)
  obtain ⟨KKf, hKKf⟩ := hobs_K (boxFull4D L)
  obtain ⟨KDh, hKDh⟩ := hobs_D (boxHalf4D L)
  obtain ⟨KDf, hKDf⟩ := hobs_D (boxFull4D L)
  -- Step 1: Differentiate along τ ∈ [0, 1] at u = 1
  let Z_h : ℝ → ℝ := fun τ ↦
    ∫ U, Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
      τ * K_act (boxHalf4D L) U) ∂(Measure.conf (probHaar G))
  let Z_f : ℝ → ℝ := fun τ ↦
    ∫ V, Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
      τ * K_act (boxFull4D L) V) ∂(Measure.conf (probHaar G))
  have hZh_eq : ∀ τ : ℝ, Z_h τ =
      ∫ U, cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ U
        ∂(linkHaar4D G (boxHalf4D L)) := by
    intro τ
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    rw [hact_eq _ τ 1 U]
    exact congrArg Real.exp (by ring)
  have hZf_eq : ∀ τ : ℝ, Z_f τ =
      ∫ V, cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ V
        ∂(linkHaar4D G (boxFull4D L)) := by
    intro τ
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
    rw [hact_eq _ τ 1 V]
    exact congrArg Real.exp (by ring)
  let g_τ : ℝ → ℝ := fun τ ↦ 2 * Real.log (Z_h τ) - Real.log (Z_f τ)
  let g_τ' : ℝ → ℝ := fun τ ↦
    2 * Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ)
          (K_act (boxHalf4D L)) -
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ)
          (K_act (boxFull4D L))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g_τ (g_τ' τ) τ := by
    intro τ
    have hd_h := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBh hKDh) hKKh τ
    have hd_f := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBf hKDf) hKKf τ
    have hw_h : (fun U ↦ Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
        τ * K_act (boxHalf4D L) U)) = cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ := by
      funext U; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
      rw [hact_eq _ τ 1 U]; exact congrArg Real.exp (by ring)
    have hw_f : (fun V ↦ Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
        τ * K_act (boxFull4D L) V)) = cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ := by
      funext V; unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D
      rw [hact_eq _ τ 1 V]; exact congrArg Real.exp (by ring)
    rw [hw_h] at hd_h
    rw [hw_f] at hd_f
    exact (hd_h.const_mul 2).sub hd_f
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := exists_hasDerivAt_eq_slope g_τ g_τ' zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hτ₀_eq
  have hg0 : g_τ 0 = 0 := by
    dsimp only [g_τ]
    rw [hZh_eq 0, hZf_eq 0]
    exact cutOpened_swapDefect_eq_zero G L hs hb β
  have hg1 : g_τ 1 = swapDefect4D G s β L := by
    dsimp only [g_τ]
    rw [hZh_eq 1, hZf_eq 1, swapDefect4D_of_nonneg G s hβ hL_pos]
    have hW1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        cutOpenedBoltzmann4D (N := N) L s β 1 = wilsonBoltzmann4D s β := by
      intro N _
      funext U
      unfold cutOpenedBoltzmann4D cutMidSlabBoltzmann4D cutMidPlaqCoupling
        wilsonBoltzmann4D wilsonAction4D
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    unfold wilsonPartition4D
    rw [hW1 (boxHalf4D L), hW1 (boxFull4D L)]
  have hdef_eq_g' : swapDefect4D G s β L = g_τ' τ₀ := by linarith
  rw [hdef_eq_g']
  -- Step 2: Use +L shift symmetry on boxFull4D L to fold K_act(full) onto cutPlaquettes4D(half)
  let vL : Site4D (boxFull4D L) := Fin.cases ((L : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hvL0 : (vL 0).val = L := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
  have hWf_vL : ∀ u : ℝ, ∀ V : Link4D (boxFull4D L) → G,
      cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u (shiftConfig vL V) =
        cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u V := by
    intro u V
    unfold cutMidSlabBoltzmann4D
    congr 1
    rw [← Equiv.sum_comp ((Equiv.addRight vL).prodCongr (Equiv.refl _))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change cutMidPlaqCoupling L β τ₀ u (q.1 + vL, q.2) *
        s (plaquetteHolonomy4D (shiftConfig vL V) (q.1 + vL, q.2)) = _
    rw [plaquetteHolonomy4D_shiftConfig]
    congr 1
    unfold cutMidPlaqCoupling isCutPlaq4D isMidSlabPlaq4D
    dsimp only
    have hmod_vL : ((q.1 + vL) 0).val % L = (q.1 0).val % L := by
      change (q.1 0 + vL 0).val % L = (q.1 0).val % L
      rw [ZMod.val_add, hvL0]
      change ((q.1 0).val + L) % (2 * L) % L = (q.1 0).val % L
      have hq_lt : (q.1 0).val < 2 * L := ZMod.val_lt (q.1 0)
      rcases Nat.lt_or_ge ((q.1 0).val + L) (2 * L) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right]
      · have hsub : ((q.1 0).val + L) % (2 * L) = (q.1 0).val - L := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub]
        have hlt2 : (q.1 0).val - L < L := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_sub_mod (by omega : L ≤ (q.1 0).val),
            Nat.mod_eq_of_lt hlt2]
    rw [hmod_vL]
  have hemb0_add_vL : ∀ y : Site4D (boxHalf4D L), embedSite0 L y + vL = embedSite1 L y := by
    intro y
    funext ρ
    refine Fin.cases ?_ (fun i ↦ by change y i.succ + 0 = y i.succ; exact add_zero _) ρ
    change embedSite0 L y 0 + vL 0 = embedSite1 L y 0
    apply ZMod.val_injective
    have hy : (y 0).val < L := ZMod.val_lt (y 0)
    have hc := zmod_val_add_nat_cases (embedSite0 L y 0)
      (u := L) (by simp only [boxFull4D_zero]; omega)
    have heq_vL : vL 0 = ((L : ℕ) : ZMod (boxFull4D L 0)) := rfl
    rw [← heq_vL] at hc
    have he0 := embedSite0_val_zero L y
    have he1 := embedSite1_val_zero L y
    have hbf : boxFull4D L 0 = 2 * L := rfl
    rcases hc with hc | hc <;> omega
  obtain ⟨mh1, Mh1, hWh1⟩ := cutMidSlab_weight (N := boxHalf4D L) L hs hb β τ₀ 1
  obtain ⟨mf1, Mf1, hWf1⟩ := cutMidSlab_weight (N := boxFull4D L) L hs hb β τ₀ 1
  have hKf_fold :
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
          (K_act (boxFull4D L)) =
        2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
    have hK_split : ∀ V : Link4D (boxFull4D L) → G,
        K_act (boxFull4D L) V = β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          (s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) := by
      intro V
      dsimp only [K_act]
      congr 1
      rw [cutPlaquettes4D, cutPlaquettes4D, Finset.sum_filter,
          ← Equiv.sum_comp (splitPlaqEquiv L), Fintype.sum_sum_type,
          ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (if isCutPlaq4D L (embedSite0 L p.1, p.2) then _ else 0) +
          (if isCutPlaq4D L (embedSite1 L p.1, p.2) then _ else 0) = _
      rw [isCutPlaq4D_embedSite0, isCutPlaq4D_embedSite1]
      cases isCutPlaq4D L p
      · simp
      · simp; rfl
    have hpt_eq : K_act (boxFull4D L) = fun V ↦ β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        (s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
          s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) := funext hK_split
    unfold cutOpenedBoltzmann4D
    rw [hpt_eq, gibbs_smul β _ _,
        gibbs_finset_sum _ hWf1 (fun p _ ↦ obs_add
          (plaq_obs hs hb (embedSite0 L p.1, p.2))
          (plaq_obs hs hb (embedSite1 L p.1, p.2)))]
    have hpair : ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) +
            s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2))) =
        2 * Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) := by
      intro p _
      rw [gibbs_add hWf1 (plaq_obs hs hb _) (plaq_obs hs hb _)]
      have hsh := gibbs_comp_shiftConfig vL
        (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
        (fun V ↦ s (plaquetteHolonomy4D V (embedSite1 L p.1, p.2)))
      simp_rw [hWf_vL 1] at hsh
      have hhol : (fun V : Link4D (boxFull4D L) → G ↦
          s (plaquetteHolonomy4D (shiftConfig vL V) (embedSite1 L p.1, p.2))) =
            fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) := by
        funext V
        rw [← hemb0_add_vL p.1, plaquetteHolonomy4D_shiftConfig]
      rw [hhol] at hsh
      linarith
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    ring
  have hKh_sum :
      Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
          (K_act (boxHalf4D L)) =
        β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
            (fun U ↦ s (plaquetteHolonomy4D U p)) := by
    unfold cutOpenedBoltzmann4D
    dsimp only [K_act]
    rw [gibbs_smul β _ _, gibbs_finset_sum _ hWh1 (fun p _ ↦ plaq_obs hs hb p)]
  dsimp only [g_τ']
  rw [hKh_sum, hKf_fold]
  have hdiff_sum :
      2 * (β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀)
            (fun U ↦ s (plaquetteHolonomy4D U p))) -
        2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          Measure.gibbs (probHaar G) (cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) =
        2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          (Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 1)
              (fun U ↦ s (plaquetteHolonomy4D U p)) -
            Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
              (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))) := by
    have h1 : cutOpenedBoltzmann4D (N := boxHalf4D L) L s β τ₀ =
        cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 1 := rfl
    have h2 : cutOpenedBoltzmann4D (N := boxFull4D L) L s β τ₀ =
        cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1 := rfl
    rw [h1, h2, ← mul_assoc 2 β, ← mul_sub (2 * β), ← Finset.sum_sub_distrib]
  rw [hdiff_sum]
  -- Step 3: Differentiate each cut plaquette shift along u ∈ [0, 1] from u = 0
  have hsingle_p : ∀ p ∈ cutPlaquettes4D (boxHalf4D L) L,
      |Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 1)
          (fun U ↦ s (plaquetteHolonomy4D U p)) -
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))| ≤
        72 * β * (L : ℝ) ^ 3 * C_cov := by
    intro p hp
    let φ_u : ℝ → ℝ := fun u ↦
      Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u)
          (fun U ↦ s (plaquetteHolonomy4D U p)) -
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))
    let φ_u' : ℝ → ℝ := fun u ↦
      gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u)
          (fun U ↦ s (plaquetteHolonomy4D U p)) (D_act (boxHalf4D L)) -
        gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u)
          (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) (D_act (boxFull4D L))
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ_u (φ_u' u) u := by
      intro u
      have hd1 := hasDerivAt_gibbs_exp_tilt (probHaar G)
        (obs_add hKBh (obs_smul τ₀ hKKh)) hKDh (plaq_obs hs hb p) u
      have hd2 := hasDerivAt_gibbs_exp_tilt (probHaar G)
        (obs_add hKBf (obs_smul τ₀ hKKf)) hKDf (plaq_obs hs hb (embedSite0 L p.1, p.2)) u
      have hw1 : ∀ t : ℝ, (fun U ↦ Real.exp ((B_act (boxHalf4D L) U +
          τ₀ * K_act (boxHalf4D L) U) + t * D_act (boxHalf4D L) U)) =
            cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ t := by
        intro t; funext U; unfold cutMidSlabBoltzmann4D; rw [hact_eq _ τ₀ t U]
      have hw2 : ∀ t : ℝ, (fun V ↦ Real.exp ((B_act (boxFull4D L) V +
          τ₀ * K_act (boxFull4D L) V) + t * D_act (boxFull4D L) V)) =
            cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ t := by
        intro t; funext V; unfold cutMidSlabBoltzmann4D; rw [hact_eq _ τ₀ t V]
      simp_rw [hw1] at hd1
      simp_rw [hw2] at hd2
      exact hd1.sub hd2
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := exists_hasDerivAt_eq_slope φ_u φ_u' zero_lt_one
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
    rw [sub_zero, div_one] at hu₀_eq
    have hφ0 : φ_u 0 = 0 := sub_eq_zero.mpr (cutMidSlab_zero_expect_eq hL hs hb β τ₀ hp)
    have hφ1 : φ_u 1 = φ_u' u₀ := by linarith
    change |φ_u 1| ≤ _
    rw [hφ1]
    have hτ_icc : τ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₀_mem.1.le, hτ₀_mem.2.le⟩
    have hu_icc : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀_mem.1.le, hu₀_mem.2.le⟩
    obtain ⟨mhu, Mhu, hWhu⟩ := cutMidSlab_weight (N := boxHalf4D L) L hs hb β τ₀ u₀
    obtain ⟨mfu, Mfu, hWfu⟩ := cutMidSlab_weight (N := boxFull4D L) L hs hb β τ₀ u₀
    -- Expand gibbsCov(..., D_act) linearly over midSlabPlaquettes4D
    have hcov_D_half :
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
            (fun U ↦ s (plaquetteHolonomy4D U p)) (D_act (boxHalf4D L))| ≤
          24 * β * (L : ℝ) ^ 3 * C_cov := by
      unfold gibbsCov
      set μp : ℝ :=
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
          (fun U' ↦ s (plaquetteHolonomy4D U' p))
      set fp : (Link4D (boxHalf4D L) → G) → ℝ :=
        fun U ↦ s (plaquetteHolonomy4D U p) - μp
      have hfp_obs := obs_sub (plaq_obs hs hb p) (obs_const μp)
      have hD_mean :
          Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
            (D_act (boxHalf4D L)) =
          β * ∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
            Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
              (fun U ↦ s (plaquetteHolonomy4D U q)) := by
        dsimp only [D_act]
        rw [gibbs_smul β _ _, gibbs_finset_sum _ hWhu (fun q _ ↦ plaq_obs hs hb q)]
      have hpt :
          (fun U ↦ fp U * (D_act (boxHalf4D L) U -
              Measure.gibbs (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
                (D_act (boxHalf4D L)))) =
            fun U ↦ β * ∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
              fp U * (s (plaquetteHolonomy4D U q) -
                Measure.gibbs (probHaar G)
                  (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
                  (fun U' ↦ s (plaquetteHolonomy4D U' q))) := by
        funext U
        rw [hD_mean]
        dsimp only [D_act]
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (fp U) β,
            mul_assoc, Finset.mul_sum]
      rw [hpt, gibbs_smul β _ _,
          gibbs_finset_sum (midSlabPlaquettes4D (boxHalf4D L) L) hWhu (fun q _ ↦
            obs_mul hfp_obs (obs_sub (plaq_obs hs hb q)
              (obs_const (Measure.gibbs (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
                (fun U' ↦ s (plaquetteHolonomy4D U' q)))))),
          abs_mul, abs_of_nonneg hβ]
      have hsum_le :
          |∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L,
              gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ u₀)
                (fun U ↦ s (plaquetteHolonomy4D U p))
                (fun U ↦ s (plaquetteHolonomy4D U q))| ≤
            (24 * (L : ℝ) ^ 3) * C_cov := by
        calc |∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L, _|
            ≤ ∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L, |gibbsCov _ _ _ _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ midSlabPlaquettes4D (boxHalf4D L) L, C_cov :=
              Finset.sum_le_sum fun q hq ↦ hcov_half τ₀ hτ_icc u₀ hu_icc p hp q hq
          _ = ((midSlabPlaquettes4D (boxHalf4D L) L).card : ℝ) * C_cov := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (24 * (L : ℝ) ^ 3) * C_cov := by
              refine mul_le_mul_of_nonneg_right ?_ hC_nn
              exact_mod_cast card_midSlabPlaquettes_half_le L
      calc β * |∑ q ∈ midSlabPlaquettes4D (boxHalf4D L) L, _|
          ≤ β * ((24 * (L : ℝ) ^ 3) * C_cov) := mul_le_mul_of_nonneg_left hsum_le hβ
        _ = 24 * β * (L : ℝ) ^ 3 * C_cov := by ring
    have hcov_D_full :
        |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
            (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))) (D_act (boxFull4D L))| ≤
          48 * β * (L : ℝ) ^ 3 * C_cov := by
      unfold gibbsCov
      set μp : ℝ :=
        Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
          (fun V' ↦ s (plaquetteHolonomy4D V' (embedSite0 L p.1, p.2)))
      set fp : (Link4D (boxFull4D L) → G) → ℝ :=
        fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)) - μp
      have hfp_obs := obs_sub (plaq_obs hs hb (embedSite0 L p.1, p.2)) (obs_const μp)
      have hD_mean :
          Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
            (D_act (boxFull4D L)) =
          β * ∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
            Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
              (fun V ↦ s (plaquetteHolonomy4D V q)) := by
        dsimp only [D_act]
        rw [gibbs_smul β _ _, gibbs_finset_sum _ hWfu (fun q _ ↦ plaq_obs hs hb q)]
      have hpt :
          (fun V ↦ fp V * (D_act (boxFull4D L) V -
              Measure.gibbs (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
                (D_act (boxFull4D L)))) =
            fun V ↦ β * ∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
              fp V * (s (plaquetteHolonomy4D V q) -
                Measure.gibbs (probHaar G)
                  (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
                  (fun V' ↦ s (plaquetteHolonomy4D V' q))) := by
        funext V
        rw [hD_mean]
        dsimp only [D_act]
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (fp V) β,
            mul_assoc, Finset.mul_sum]
      rw [hpt, gibbs_smul β _ _,
          gibbs_finset_sum (midSlabPlaquettes4D (boxFull4D L) L) hWfu (fun q _ ↦
            obs_mul hfp_obs (obs_sub (plaq_obs hs hb q)
              (obs_const (Measure.gibbs (probHaar G)
                (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
                (fun V' ↦ s (plaquetteHolonomy4D V' q)))))),
          abs_mul, abs_of_nonneg hβ]
      have hsum_le :
          |∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L,
              gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ u₀)
                (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2)))
                (fun V ↦ s (plaquetteHolonomy4D V q))| ≤
            (48 * (L : ℝ) ^ 3) * C_cov := by
        calc |∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L, _|
            ≤ ∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L, |gibbsCov _ _ _ _| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q ∈ midSlabPlaquettes4D (boxFull4D L) L, C_cov :=
              Finset.sum_le_sum fun q hq ↦ hcov_full τ₀ hτ_icc u₀ hu_icc p hp q hq
          _ = ((midSlabPlaquettes4D (boxFull4D L) L).card : ℝ) * C_cov := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (48 * (L : ℝ) ^ 3) * C_cov := by
              refine mul_le_mul_of_nonneg_right ?_ hC_nn
              exact_mod_cast card_midSlabPlaquettes_full_le L
      calc β * |∑ q ∈ midSlabPlaquettes4D (boxFull4D L) L, _|
          ≤ β * ((48 * (L : ℝ) ^ 3) * C_cov) := mul_le_mul_of_nonneg_left hsum_le hβ
        _ = 48 * β * (L : ℝ) ^ 3 * C_cov := by ring
    dsimp only [φ_u']
    calc |gibbsCov _ _ _ (D_act (boxHalf4D L)) - gibbsCov _ _ _ (D_act (boxFull4D L))|
        ≤ |gibbsCov _ _ _ (D_act (boxHalf4D L))| + |gibbsCov _ _ _ (D_act (boxFull4D L))| :=
          abs_sub _ _
      _ ≤ 24 * β * (L : ℝ) ^ 3 * C_cov + 48 * β * (L : ℝ) ^ 3 * C_cov :=
          add_le_add hcov_D_half hcov_D_full
      _ = 72 * β * (L : ℝ) ^ 3 * C_cov := by ring
  -- Step 4: Sum over p ∈ cutPlaquettes4D (boxHalf4D L) L (≤ 24 * L^3 terms)
  have hsum_cut :
      |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L,
          (Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ₀ 1)
              (fun U ↦ s (plaquetteHolonomy4D U p)) -
            Measure.gibbs (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ₀ 1)
              (fun V ↦ s (plaquetteHolonomy4D V (embedSite0 L p.1, p.2))))| ≤
        (24 * (L : ℝ) ^ 3) * (72 * β * (L : ℝ) ^ 3 * C_cov) := by
    calc |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _|
        ≤ ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ cutPlaquettes4D (boxHalf4D L) L, (72 * β * (L : ℝ) ^ 3 * C_cov) :=
          Finset.sum_le_sum hsingle_p
      _ = ((cutPlaquettes4D (boxHalf4D L) L).card : ℝ) * (72 * β * (L : ℝ) ^ 3 * C_cov) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * (L : ℝ) ^ 3) * (72 * β * (L : ℝ) ^ 3 * C_cov) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_cutPlaquettes_half_le L
  calc 2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _
      ≤ |2 * β * ∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _| := le_abs_self _
    _ = 2 * β * |∑ p ∈ cutPlaquettes4D (boxHalf4D L) L, _| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
    _ ≤ 2 * β * ((24 * (L : ℝ) ^ 3) * (72 * β * (L : ℝ) ^ 3 * C_cov)) :=
        mul_le_mul_of_nonneg_left hsum_cut (by positivity)
    _ = 3456 * β ^ 2 * (L : ℝ) ^ 6 * C_cov := by ring

/-! ### Row CSH1c: Range-`r₀` dressed cut-and-mid-slab collar (`2 ≤ r₀`, `6 * r₀ ≤ L`) -/

/-- `r₀`-thick temporal cut site collar `L - r₀ ≤ (x 0).val % L`. -/
def isDressedCutSite4D {N : Fin 4 → ℕ} (L r₀ : ℕ) (x : Site4D N) : Bool :=
  decide (L - r₀ ≤ (x 0).val % L)

/-- `r₀`-thick temporal mid-slab site collar `L / 2 - r₀ ≤ (x 0).val % L < L / 2`. -/
def isDressedMidSite4D {N : Fin 4 → ℕ} (L r₀ : ℕ) (x : Site4D N) : Bool :=
  decide (L / 2 - r₀ ≤ (x 0).val % L ∧ (x 0).val % L < L / 2)

/-- Finset of `r₀`-thick temporal cut sites on `N`. -/
def dressedCutSites4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L r₀ : ℕ) :
    Finset (Site4D N) :=
  Finset.univ.filter fun x ↦ isDressedCutSite4D L r₀ x

/-- Finset of `r₀`-thick temporal mid-slab sites on `N`. -/
def dressedMidSites4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (L r₀ : ℕ) :
    Finset (Site4D N) :=
  Finset.univ.filter fun x ↦ isDressedMidSite4D L r₀ x

/-- Range-`r₀` dressed `(τ, u)` cut-and-mid-slab Boltzmann weight interpolating only the
    `r₀`-thick temporal cut and mid-slab collars of `dressedSiteTerm`. -/
def dressedCutMidBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G]
    (L : ℕ) (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (τ u : ℝ) (U : Link4D N → G) : ℝ :=
  Real.exp (∑ x : Site4D N,
    (if isDressedCutSite4D L r₀ x then τ
     else if isDressedMidSite4D L r₀ x then u
     else 1) * dressedSiteTerm s β c_rect Φ x U)

private lemma dressedSiteTerm_halfProj0_of_lt {G : Type*} [Group G] [MeasurableSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (V : Link4D (boxFull4D L) → G)
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    {y : Site4D (boxHalf4D L)} (hy : (y 0).val + r₀ < L) :
    dressedSiteTerm s β c_rect Φ (embedSite0 L y) V =
      dressedSiteTerm s β c_rect Φ y (halfProj0 G L V) := by
  have ht1 : (y 0).val + 1 < L := by omega
  have ht2 : (y 0).val + 2 < L := by omega
  unfold dressedSiteTerm
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
      unfold plaquetteHolonomy4D
      dsimp only [halfProj0_apply]
      rw [shiftSite4D_embedSite0 ht1, shiftSite4D_embedSite0 ht1]
    · congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ congrArg s ?_
      have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      exact (rect1x2Holonomy4D_halfProj0 V (y, ⟨(μ, ν), hne⟩) ht2).symm
  · exact congrArg Φ (patchAt4D_halfProj0 V y hy).symm

private lemma dressedSiteTerm_halfProj1_of_lt {G : Type*} [Group G] [MeasurableSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (V : Link4D (boxFull4D L) → G)
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    {y : Site4D (boxHalf4D L)} (hy : (y 0).val + r₀ < L) :
    dressedSiteTerm s β c_rect Φ (embedSite1 L y) V =
      dressedSiteTerm s β c_rect Φ y (halfProj1 G L V) := by
  let vL : Site4D (boxFull4D L) := Fin.cases ((L : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hemb : ∀ z : Site4D (boxHalf4D L), embedSite0 L z + vL = embedSite1 L z := by
    intro z
    funext ρ
    refine Fin.cases ?_ (fun i ↦ by change z i.succ + 0 = z i.succ; exact add_zero _) ρ
    change embedSite0 L z 0 + vL 0 = embedSite1 L z 0
    apply ZMod.val_injective
    have hc := zmod_val_add_nat_cases (embedSite0 L z 0)
      (u := L) (by simp only [boxFull4D_zero]; omega)
    have heq_vL : vL 0 = ((L : ℕ) : ZMod (boxFull4D L 0)) := rfl
    rw [← heq_vL] at hc
    have he0 := embedSite0_val_zero L z
    have he1 := embedSite1_val_zero L z
    have hz_lt : (z 0).val < L := ZMod.val_lt (z 0)
    have hbf : boxFull4D L 0 = 2 * L := rfl
    rcases hc with hc | hc <;> omega
  have hhp1 : halfProj1 G L V = halfProj0 G L (shiftConfig (-vL) V) := by
    funext e
    rw [halfProj1_apply, halfProj0_apply]
    have h1 : (embedSite0 L e.1 : Site4D (boxFull4D L)) = (embedSite0 L e.1 + vL) + (-vL) := by
      abel
    conv_rhs => rw [h1, shiftConfig_apply, hemb e.1]
  rw [hhp1, ← dressedSiteTerm_halfProj0_of_lt hr₀ (shiftConfig (-vL) V) s β c_rect Φ hy]
  have h2 : embedSite0 L y = embedSite1 L y + (-vL) := by rw [← hemb y]; abel
  conv_rhs => rw [h2, dressedSiteTerm_shiftConfig]

private lemma card_dressedCutSites_half_le (L r₀ : ℕ) [NeZero L] :
    (dressedCutSites4D (boxHalf4D L) L r₀).card ≤ 8 * r₀ * L ^ 3 := by
  by_cases hr0 : r₀ = 0
  · subst hr0
    have hemp : dressedCutSites4D (boxHalf4D L) L 0 = ∅ := by
      ext x
      simp only [dressedCutSites4D, isDressedCutSite4D, Nat.sub_zero, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, decide_eq_true_eq]
      have hx : (x 0).val < L := ZMod.val_lt (x 0)
      rw [Nat.mod_eq_of_lt hx]
      omega
    simp [hemp]
  · let f : Fin r₀ × (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) →
        Site4D (boxHalf4D L) := fun q ↦
      Fin.cases (((L - r₀ + q.1.val : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.2 i)
    have hsub : dressedCutSites4D (boxHalf4D L) L r₀ ⊆ Finset.univ.image f := by
      intro x hx
      have hge := of_decide_eq_true (Finset.mem_filter.mp hx).2
      have hx_lt : (x 0).val < L := ZMod.val_lt (x 0)
      rw [Nat.mod_eq_of_lt hx_lt] at hge
      let k : ℕ := (x 0).val - (L - r₀)
      have hk_lt : k < r₀ := by omega
      refine Finset.mem_image.mpr ⟨(⟨k, hk_lt⟩, fun i ↦ x i.succ), Finset.mem_univ _, ?_⟩
      funext ρ
      refine Fin.cases ?_ (fun _ ↦ rfl) ρ
      change (((L - r₀ + k : ℕ) : ZMod (boxHalf4D L 0))) = x 0
      have hval_eq : L - r₀ + k = (x 0).val := by omega
      rw [hval_eq, ZMod.natCast_zmod_val]
    calc (dressedCutSites4D (boxHalf4D L) L r₀).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin r₀ × (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)))).card :=
          Finset.card_image_le
      _ = 8 * r₀ * L ^ 3 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
              Fin.prod_univ_three, ZMod.card, ZMod.card, ZMod.card]
          dsimp [boxHalf4D]
          ring

private lemma card_dressedMidSites_half_le (L r₀ : ℕ) [NeZero L] :
    (dressedMidSites4D (boxHalf4D L) L r₀).card ≤ 8 * r₀ * L ^ 3 := by
  by_cases hr0 : r₀ = 0
  · subst hr0
    have hemp : dressedMidSites4D (boxHalf4D L) L 0 = ∅ := by
      ext x
      simp only [dressedMidSites4D, isDressedMidSite4D, Nat.sub_zero, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, decide_eq_true_eq]
      omega
    simp [hemp]
  · let f : Fin r₀ × (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)) →
        Site4D (boxHalf4D L) := fun q ↦
      Fin.cases (((L / 2 - r₀ + q.1.val : ℕ) : ZMod (boxHalf4D L 0))) (fun i ↦ q.2 i)
    have hsub : dressedMidSites4D (boxHalf4D L) L r₀ ⊆ Finset.univ.image f := by
      intro x hx
      obtain ⟨hge, hlt⟩ := of_decide_eq_true (Finset.mem_filter.mp hx).2
      have hx_lt : (x 0).val < L := ZMod.val_lt (x 0)
      rw [Nat.mod_eq_of_lt hx_lt] at hge hlt
      let k : ℕ := (x 0).val - (L / 2 - r₀)
      have hk_lt : k < r₀ := by omega
      refine Finset.mem_image.mpr ⟨(⟨k, hk_lt⟩, fun i ↦ x i.succ), Finset.mem_univ _, ?_⟩
      funext ρ
      refine Fin.cases ?_ (fun _ ↦ rfl) ρ
      change (((L / 2 - r₀ + k : ℕ) : ZMod (boxHalf4D L 0))) = x 0
      have hval_eq : L / 2 - r₀ + k = (x 0).val := by omega
      rw [hval_eq, ZMod.natCast_zmod_val]
    calc (dressedMidSites4D (boxHalf4D L) L r₀).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin r₀ × (∀ i : Fin 3, ZMod (boxHalf4D L i.succ)))).card :=
          Finset.card_image_le
      _ = 8 * r₀ * L ^ 3 := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
              Fin.prod_univ_three, ZMod.card, ZMod.card, ZMod.card]
          dsimp [boxHalf4D]
          ring

private lemma card_dressedMidSites_full_le (L r₀ : ℕ) [NeZero L] :
    (dressedMidSites4D (boxFull4D L) L r₀).card ≤ 16 * r₀ * L ^ 3 := by
  have hinj1 : Function.Injective (embedSite1 L) := fun a b h ↦ by
    have := congrArg (projSite1 L) h
    rwa [projSite1_embedSite1, projSite1_embedSite1] at this
  have himg : dressedMidSites4D (boxFull4D L) L r₀ =
      (dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite0 L, embedSite0_injective L⟩ ∪
      (dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite1 L, hinj1⟩ := by
    ext x
    simp only [dressedMidSites4D, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      obtain ⟨s, rfl⟩ := (splitSiteEquiv L).surjective x
      rcases s with y | y
      · left; refine ⟨y, ?_, rfl⟩
        change isDressedMidSite4D L r₀ (embedSite0 L y) = true at hx
        unfold isDressedMidSite4D at hx ⊢
        rwa [embedSite0_val_zero] at hx
      · right; refine ⟨y, ?_, rfl⟩
        change isDressedMidSite4D L r₀ (embedSite1 L y) = true at hx
        unfold isDressedMidSite4D at hx ⊢
        rwa [embedSite1_val_zero, Nat.add_mod_right] at hx
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · unfold isDressedMidSite4D at hy ⊢; rwa [embedSite0_val_zero]
      · unfold isDressedMidSite4D at hy ⊢; rwa [embedSite1_val_zero, Nat.add_mod_right]
  rw [himg]
  have hc := card_dressedMidSites_half_le L r₀
  have hu := Finset.card_union_le
    ((dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite0 L, embedSite0_injective L⟩)
    ((dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite1 L, hinj1⟩)
  rw [Finset.card_map, Finset.card_map] at hu
  calc ((dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite0 L, embedSite0_injective L⟩ ∪
        (dressedMidSites4D (boxHalf4D L) L r₀).map ⟨embedSite1 L, hinj1⟩).card
      ≤ (dressedMidSites4D (boxHalf4D L) L r₀).card +
          (dressedMidSites4D (boxHalf4D L) L r₀).card := hu
    _ ≤ 8 * r₀ * L ^ 3 + 8 * r₀ * L ^ 3 := Nat.add_le_add hc hc
    _ = 16 * r₀ * L ^ 3 := by ring

/-- **CSH1 (`dressedCutMidSlab_swapDefect_le`):**
    Range-`r₀` (`2 ≤ r₀`, `6 * r₀ ≤ L`) cut-and-mid-slab representation for
    `dressedSwapDefect4D` at a single fixed coupling triple `(β, c_rect, Φ)`: bounds
    `|dressedSwapDefect4D|` by `384 * r₀^2 * L^6 * C_cov` over cut-vs-mid-slab
    `dressedSiteTerm` covariances. -/
theorem dressedCutMidSlab_swapDefect_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ C_cov : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (hC_nn : 0 ≤ C_cov)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      ∀ y ∈ dressedMidSites4D (boxHalf4D L) L r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ u)
          (dressedSiteTerm s β c_rect Φ x)
          (dressedSiteTerm s β c_rect Φ y)| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      ∀ y ∈ dressedMidSites4D (boxFull4D L) L r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ u)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))
          (dressedSiteTerm s β c_rect Φ y)| ≤ C_cov) :
    |dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ)| ≤
        384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 * C_cov := by
  have hdisj : ∀ {N : Fin 4 → ℕ} (x : Site4D N),
      isDressedCutSite4D L r₀ x = true → isDressedMidSite4D L r₀ x = false := by
    intro N x hcut
    have hm1 := of_decide_eq_true hcut
    unfold isDressedMidSite4D
    rw [decide_eq_false_iff_not]
    intro ⟨_, hm2⟩
    omega
  have hW_w : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ u : ℝ),
      ∃ m M, Measure.Weight (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) m M := by
    intro N _ τ u
    have hS : ∃ K, Measure.Obs (fun U : Link4D N → G ↦ ∑ x : Site4D N,
        (if isDressedCutSite4D L r₀ x then τ
         else if isDressedMidSite4D L r₀ x then u else 1) *
          dressedSiteTerm s β c_rect Φ x U) K :=
      ⟨_, obs_finset_sum _ fun x _ ↦
        obs_smul _ (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x)⟩
    obtain ⟨KS, hKS⟩ := hS
    refine ⟨Real.exp (-KS), Real.exp KS,
      ⟨Real.continuous_exp.measurable.comp hKS.meas,
        Real.exp_pos _,
        fun U ↦ Real.exp_le_exp.mpr (by
          have h1 := neg_abs_le (∑ x : Site4D N,
            (if isDressedCutSite4D L r₀ x then τ
             else if isDressedMidSite4D L r₀ x then u else 1) *
              dressedSiteTerm s β c_rect Φ x U)
          have h2 := hKS.bd U
          linarith),
        fun U ↦ Real.exp_le_exp.mpr ((le_abs_self _).trans (hKS.bd U))⟩⟩
  let K_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ ∑ x ∈ dressedCutSites4D N L r₀, dressedSiteTerm s β c_rect Φ x U
  let D_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ ∑ y ∈ dressedMidSites4D N L r₀, dressedSiteTerm s β c_rect Φ y U
  let B_act : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], (Link4D N → G) → ℝ :=
    fun N _ U ↦ ∑ x ∈ Finset.univ.filter
      (fun x : Site4D N ↦ !isDressedCutSite4D L r₀ x && !isDressedMidSite4D L r₀ x),
        dressedSiteTerm s β c_rect Φ x U
  have hact_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ u : ℝ) (U : Link4D N → G),
      (∑ x : Site4D N,
        (if isDressedCutSite4D L r₀ x then τ
         else if isDressedMidSite4D L r₀ x then u else 1) *
          dressedSiteTerm s β c_rect Φ x U) =
        B_act N U + τ * K_act N U + u * D_act N U := by
    intro N _ τ u U
    dsimp only [B_act, K_act, D_act]
    rw [dressedCutSites4D, dressedMidSites4D,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hc : isDressedCutSite4D L r₀ x
    · cases hm : isDressedMidSite4D L r₀ x <;> simp
    · rw [hdisj x hc]; simp
  obtain ⟨KBh, hKBh⟩ : ∃ K, Measure.Obs (B_act (boxHalf4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  obtain ⟨KBf, hKBf⟩ : ∃ K, Measure.Obs (B_act (boxFull4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  obtain ⟨KKh, hKKh⟩ : ∃ K, Measure.Obs (K_act (boxHalf4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  obtain ⟨KKf, hKKf⟩ : ∃ K, Measure.Obs (K_act (boxFull4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  obtain ⟨KDh, hKDh⟩ : ∃ K, Measure.Obs (D_act (boxHalf4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  obtain ⟨KDf, hKDf⟩ : ∃ K, Measure.Obs (D_act (boxFull4D L)) K :=
    ⟨_, obs_finset_sum _ fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x⟩
  -- Zero defect at τ = 0, u = 1
  have hzero_τ0 :
      2 * Real.log (∫ U, dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 U
            ∂(Measure.conf (probHaar G))) -
        Real.log (∫ V, dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ 0 1 V
            ∂(Measure.conf (probHaar G))) = 0 := by
    have hsplit_pt : ∀ V : Link4D (boxFull4D L) → G,
        dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ 0 1 V =
          splitWeight (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1) V := by
      intro V
      unfold dressedCutMidBoltzmann4D splitWeight
      rw [← Real.exp_add]
      congr 1
      rw [← Equiv.sum_comp (splitSiteEquiv L), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcut0 : isDressedCutSite4D L r₀ (embedSite0 L y) = isDressedCutSite4D L r₀ y := by
          unfold isDressedCutSite4D; rw [embedSite0_val_zero]
        have hmid0 : isDressedMidSite4D L r₀ (embedSite0 L y) = isDressedMidSite4D L r₀ y := by
          unfold isDressedMidSite4D; rw [embedSite0_val_zero]
        change (if isDressedCutSite4D L r₀ (embedSite0 L y) then 0
            else if isDressedMidSite4D L r₀ (embedSite0 L y) then 1 else 1) *
          dressedSiteTerm s β c_rect Φ (embedSite0 L y) V = _
        rw [hcut0, hmid0]
        cases hc : isDressedCutSite4D L r₀ y
        · have hy_lt : (y 0).val + r₀ < L := by
            unfold isDressedCutSite4D at hc
            rw [decide_eq_false_iff_not] at hc
            have h1 : (y 0).val < L := ZMod.val_lt (y 0)
            rw [Nat.mod_eq_of_lt h1] at hc
            omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dressedSiteTerm_halfProj0_of_lt hr₀ V s β c_rect Φ hy_lt]
        · simp
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcut1 : isDressedCutSite4D L r₀ (embedSite1 L y) = isDressedCutSite4D L r₀ y := by
          unfold isDressedCutSite4D; rw [embedSite1_val_zero, Nat.add_mod_right]
        have hmid1 : isDressedMidSite4D L r₀ (embedSite1 L y) = isDressedMidSite4D L r₀ y := by
          unfold isDressedMidSite4D; rw [embedSite1_val_zero, Nat.add_mod_right]
        change (if isDressedCutSite4D L r₀ (embedSite1 L y) then 0
            else if isDressedMidSite4D L r₀ (embedSite1 L y) then 1 else 1) *
          dressedSiteTerm s β c_rect Φ (embedSite1 L y) V = _
        rw [hcut1, hmid1]
        cases hc : isDressedCutSite4D L r₀ y
        · have hy_lt : (y 0).val + r₀ < L := by
            unfold isDressedCutSite4D at hc
            rw [decide_eq_false_iff_not] at hc
            have h1 : (y 0).val < L := ZMod.val_lt (y 0)
            rw [Nat.mod_eq_of_lt h1] at hc
            omega
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dressedSiteTerm_halfProj1_of_lt hr₀ V s β c_rect Φ hy_lt]
        · simp
    obtain ⟨mh, Mh, hWh⟩ := hW_w (boxHalf4D L) 0 1
    have hZpos := Measure.integral_W_pos (μ := probHaar G) hWh
    have hmp := measurePreserving_splitConfigEquiv G L
    have hZf :
        (∫ V, dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ 0 1 V
            ∂(Measure.conf (probHaar G))) =
          (∫ U, dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 U
              ∂(Measure.conf (probHaar G))) *
            (∫ U, dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 U
                ∂(Measure.conf (probHaar G))) := by
      simp_rw [hsplit_pt]
      rw [← hmp.integral_comp'
        (splitWeight (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1))]
      have heq :
          (fun q : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
            splitWeight (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1)
              (splitConfigEquiv G L q)) =
            fun q ↦ dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 q.1 *
              dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 q.2 := by
        funext q; unfold splitWeight halfProj0 halfProj1; rw [MeasurableEquiv.symm_apply_apply]
      rw [heq]
      exact MeasureTheory.integral_prod_mul _ _
    rw [hZf, Real.log_mul hZpos.ne' hZpos.ne']
    ring
  -- Exact expectation equality at u = 0 for every x ∈ dressedCutSites4D (boxHalf4D L) L r₀
  have hzero_u0 : ∀ (τ : ℝ) {x₀ : Site4D (boxHalf4D L)},
      x₀ ∈ dressedCutSites4D (boxHalf4D L) L r₀ →
      Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ 0)
          (dressedSiteTerm s β c_rect Φ x₀) =
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 0)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x₀)) := by
    intro τ x₀ hx₀
    -- Shift by m = L - L / 2 so [L/2 - r₀, L/2) moves to [L - r₀, L)
    set m : ℕ := L - L / 2
    have hm_pos : 3 * r₀ ≤ m := by omega
    have hm_lt : m < L := by omega
    let vh : Site4D (boxHalf4D L) := Fin.cases ((L / 2 : ℕ) : ZMod (boxHalf4D L 0)) (fun _ ↦ 0)
    let vf : Site4D (boxFull4D L) := Fin.cases ((L / 2 : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
    have hvh0 : (vh 0).val = L / 2 := ZMod.val_natCast_of_lt (by simp only [boxHalf4D_zero]; omega)
    have hvf0 : (vf 0).val = L / 2 := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
    let W_h' := fun U ↦
      dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ 0 (shiftConfig vh U)
    let W_f' := fun V ↦
      dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 0 (shiftConfig vf V)
    have hmod0 : ∀ y : Site4D (boxHalf4D L),
        ((embedSite0 L y + vf) 0).val % L = ((y + vh) 0).val % L := by
      intro y
      have hy : (y 0).val < L := ZMod.val_lt (y 0)
      have h1 : ((embedSite0 L y + vf) 0).val = (y 0).val + L / 2 := by
        change (embedSite0 L y 0 + vf 0).val = _
        have hc := zmod_val_add_nat_cases (embedSite0 L y 0)
          (u := L / 2) (by simp only [boxFull4D_zero]; omega)
        have heq_vf : vf 0 = ((L / 2 : ℕ) : ZMod (boxFull4D L 0)) := rfl
        rw [← heq_vf] at hc
        have he0 := embedSite0_val_zero L y
        have hbf : boxFull4D L 0 = 2 * L := rfl
        rcases hc with hc | hc <;> omega
      have h2 : ((y + vh) 0).val % L = ((y 0).val + L / 2) % L := by
        change (y 0 + vh 0).val % L = _
        rw [ZMod.val_add, hvh0]
        change ((y 0).val + L / 2) % L % L = ((y 0).val + L / 2) % L
        exact Nat.mod_mod _ _
      rw [h1, h2]
    have hmod1 : ∀ y : Site4D (boxHalf4D L),
        ((embedSite1 L y + vf) 0).val % L = ((y + vh) 0).val % L := by
      intro y
      have hy : (y 0).val < L := ZMod.val_lt (y 0)
      have h1 : ((embedSite1 L y + vf) 0).val % L = ((y 0).val + L / 2) % L := by
        change (embedSite1 L y 0 + vf 0).val % L = _
        rw [ZMod.val_add, embedSite1_val_zero, hvf0]
        have hbf : boxFull4D L 0 = 2 * L := rfl
        rw [hbf]
        rcases Nat.lt_or_ge ((y 0).val + L + L / 2) (2 * L) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]
          have : (y 0).val + L + L / 2 = ((y 0).val + L / 2) + L := by omega
          rw [this, Nat.add_mod_right]
        · have hsub : ((y 0).val + L + L / 2) % (2 * L) = (y 0).val + L / 2 - L := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsub]
          have hlt2 : (y 0).val + L / 2 - L < L := by omega
          rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_sub_mod (by omega : L ≤ (y 0).val + L / 2),
              Nat.mod_eq_of_lt hlt2]
      have h2 : ((y + vh) 0).val % L = ((y 0).val + L / 2) % L := by
        change (y 0 + vh 0).val % L = _
        rw [ZMod.val_add, hvh0]
        change ((y 0).val + L / 2) % L % L = ((y 0).val + L / 2) % L
        exact Nat.mod_mod _ _
      rw [h1, h2]
    have hsplit : ∀ V : Link4D (boxFull4D L) → G, W_f' V = splitWeight W_h' V := by
      intro V
      dsimp only [W_f', W_h']
      unfold dressedCutMidBoltzmann4D splitWeight
      rw [← Real.exp_add]
      congr 1
      have hsf : (∑ q : Site4D (boxFull4D L),
          (if isDressedCutSite4D L r₀ q then τ
           else if isDressedMidSite4D L r₀ q then (0 : ℝ) else 1) *
            dressedSiteTerm s β c_rect Φ q (shiftConfig vf V)) =
          ∑ q : Site4D (boxFull4D L),
            (if isDressedCutSite4D L r₀ (q + vf) then τ
             else if isDressedMidSite4D L r₀ (q + vf) then (0 : ℝ) else 1) *
              dressedSiteTerm s β c_rect Φ q V := by
        rw [← Equiv.sum_comp (Equiv.addRight vf)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change (if isDressedCutSite4D L r₀ (q + vf) then τ
            else if isDressedMidSite4D L r₀ (q + vf) then (0 : ℝ) else 1) *
          dressedSiteTerm s β c_rect Φ (q + vf) (shiftConfig vf V) = _
        rw [dressedSiteTerm_shiftConfig]
      have hsh : ∀ U : Link4D (boxHalf4D L) → G,
          (∑ y : Site4D (boxHalf4D L),
            (if isDressedCutSite4D L r₀ y then τ
             else if isDressedMidSite4D L r₀ y then (0 : ℝ) else 1) *
              dressedSiteTerm s β c_rect Φ y (shiftConfig vh U)) =
          ∑ y : Site4D (boxHalf4D L),
            (if isDressedCutSite4D L r₀ (y + vh) then τ
             else if isDressedMidSite4D L r₀ (y + vh) then (0 : ℝ) else 1) *
              dressedSiteTerm s β c_rect Φ y U := by
        intro U
        rw [← Equiv.sum_comp (Equiv.addRight vh)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        change (if isDressedCutSite4D L r₀ (y + vh) then τ
            else if isDressedMidSite4D L r₀ (y + vh) then (0 : ℝ) else 1) *
          dressedSiteTerm s β c_rect Φ (y + vh) (shiftConfig vh U) = _
        rw [dressedSiteTerm_shiftConfig]
      rw [hsf, hsh (halfProj0 G L V), hsh (halfProj1 G L V),
          ← Equiv.sum_comp (splitSiteEquiv L), Fintype.sum_sum_type]
      have hwrap_off : ∀ y : Site4D (boxHalf4D L), L ≤ (y 0).val + r₀ →
          (if isDressedCutSite4D L r₀ (y + vh) then τ
           else if isDressedMidSite4D L r₀ (y + vh) then (0 : ℝ) else 1) = 0 := by
        intro y hy_ge
        have hy_lt : (y 0).val < L := ZMod.val_lt (y 0)
        have hmod_yh : ((y + vh) 0).val % L = (y 0).val + L / 2 - L := by
          change (y 0 + vh 0).val % L = _
          rw [ZMod.val_add, hvh0]
          change ((y 0).val + L / 2) % L % L = (y 0).val + L / 2 - L
          rw [Nat.mod_mod]
          have hge : L ≤ (y 0).val + L / 2 := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        have hnc : isDressedCutSite4D L r₀ (y + vh) = false := by
          unfold isDressedCutSite4D; rw [decide_eq_false_iff_not, hmod_yh]; omega
        have hmid : isDressedMidSite4D L r₀ (y + vh) = true := by
          unfold isDressedMidSite4D; rw [decide_eq_true_eq, hmod_yh]; omega
        rw [hnc, hmid]; simp
      congr 1
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        change (if isDressedCutSite4D L r₀ (embedSite0 L y + vf) then τ
            else if isDressedMidSite4D L r₀ (embedSite0 L y + vf) then (0 : ℝ) else 1) *
          dressedSiteTerm s β c_rect Φ (embedSite0 L y) V = _
        have hc0 : isDressedCutSite4D L r₀ (embedSite0 L y + vf) =
            isDressedCutSite4D L r₀ (y + vh) := by
          unfold isDressedCutSite4D; rw [hmod0 y]
        have hm0 : isDressedMidSite4D L r₀ (embedSite0 L y + vf) =
            isDressedMidSite4D L r₀ (y + vh) := by
          unfold isDressedMidSite4D; rw [hmod0 y]
        rw [hc0, hm0]
        by_cases hy_lt : (y 0).val + r₀ < L
        · rw [dressedSiteTerm_halfProj0_of_lt hr₀ V s β c_rect Φ hy_lt]
        · rw [hwrap_off y (by omega), zero_mul, zero_mul]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        change (if isDressedCutSite4D L r₀ (embedSite1 L y + vf) then τ
            else if isDressedMidSite4D L r₀ (embedSite1 L y + vf) then (0 : ℝ) else 1) *
          dressedSiteTerm s β c_rect Φ (embedSite1 L y) V = _
        have hc1 : isDressedCutSite4D L r₀ (embedSite1 L y + vf) =
            isDressedCutSite4D L r₀ (y + vh) := by
          unfold isDressedCutSite4D; rw [hmod1 y]
        have hm1 : isDressedMidSite4D L r₀ (embedSite1 L y + vf) =
            isDressedMidSite4D L r₀ (y + vh) := by
          unfold isDressedMidSite4D; rw [hmod1 y]
        rw [hc1, hm1]
        by_cases hy_lt : (y 0).val + r₀ < L
        · rw [dressedSiteTerm_halfProj1_of_lt hr₀ V s β c_rect Φ hy_lt]
        · rw [hwrap_off y (by omega), zero_mul, zero_mul]
    let y₀ : Site4D (boxHalf4D L) := x₀ - vh
    have hx₀_cut := of_decide_eq_true (Finset.mem_filter.mp hx₀).2
    have hx₀_lt : (x₀ 0).val < L := ZMod.val_lt (x₀ 0)
    rw [Nat.mod_eq_of_lt hx₀_lt] at hx₀_cut
    have hy₀_add : y₀ + vh = x₀ := sub_add_cancel x₀ vh
    have hy₀_val : (y₀ 0).val = (x₀ 0).val - L / 2 := by
      have h1 : ((y₀ + vh) 0).val = (x₀ 0).val := by rw [hy₀_add]
      change (y₀ 0 + vh 0).val = (x₀ 0).val at h1
      have hc := zmod_val_add_nat_cases (y₀ 0) (u := L / 2)
        (by simp only [boxHalf4D_zero]; omega)
      have heq_vh : vh 0 = ((L / 2 : ℕ) : ZMod (boxHalf4D L 0)) := rfl
      rw [← heq_vh] at hc
      have hy_lt : (y₀ 0).val < boxHalf4D L 0 := ZMod.val_lt (y₀ 0)
      have hbh : boxHalf4D L 0 = L := rfl
      rcases hc with hc | hc <;> omega
    have hy₀_moat : (y₀ 0).val + r₀ < L := by omega
    have hemb_add : embedSite0 L y₀ + vf = embedSite0 L x₀ := by
      funext ρ
      refine Fin.cases ?_ (fun i ↦ ?_) ρ
      · change embedSite0 L y₀ 0 + vf 0 = embedSite0 L x₀ 0
        apply ZMod.val_injective
        have hc := zmod_val_add_nat_cases (embedSite0 L y₀ 0)
          (u := L / 2) (by simp only [boxFull4D_zero]; omega)
        have heq_vf : vf 0 = ((L / 2 : ℕ) : ZMod (boxFull4D L 0)) := rfl
        rw [← heq_vf] at hc
        have he0 := embedSite0_val_zero L y₀
        have hex := embedSite0_val_zero L x₀
        have hbf : boxFull4D L 0 = 2 * L := rfl
        rcases hc with hc | hc <;> omega
      · change y₀ i.succ + 0 = x₀ i.succ
        rw [add_zero]
        change x₀ i.succ - 0 = x₀ i.succ
        exact sub_zero _
    obtain ⟨mh, Mh, hWh⟩ := hW_w (boxHalf4D L) τ 0
    have hWh' : Measure.Weight W_h' mh Mh :=
      ⟨hWh.meas.comp (shiftConfig vh).measurable, hWh.mpos,
        fun U ↦ hWh.lo (shiftConfig vh U), fun U ↦ hWh.hi (shiftConfig vh U)⟩
    calc Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ 0)
          (dressedSiteTerm s β c_rect Φ x₀)
        = Measure.gibbs (probHaar G) W_h'
            (fun U ↦ dressedSiteTerm s β c_rect Φ x₀ (shiftConfig vh U)) :=
          (gibbs_comp_shiftConfig vh _ _).symm
      _ = Measure.gibbs (probHaar G) W_h' (dressedSiteTerm s β c_rect Φ y₀) := by
          congr 1; funext U; rw [← hy₀_add, dressedSiteTerm_shiftConfig]
      _ = Measure.gibbs (probHaar G) (splitWeight W_h')
            (fun V ↦ dressedSiteTerm s β c_rect Φ y₀ (halfProj0 G L V)) :=
          (gibbs_splitWeight_fst hWh'
            (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb y₀)).symm
      _ = Measure.gibbs (probHaar G) W_f'
            (fun V ↦ dressedSiteTerm s β c_rect Φ (embedSite0 L x₀) (shiftConfig vf V)) := by
          rw [← funext hsplit]
          congr 1; funext V
          rw [← hemb_add, dressedSiteTerm_shiftConfig,
              dressedSiteTerm_halfProj0_of_lt hr₀ V s β c_rect Φ hy₀_moat]
      _ = Measure.gibbs (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 0)
            (dressedSiteTerm s β c_rect Φ (embedSite0 L x₀)) :=
          gibbs_comp_shiftConfig vf
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 0)
            (dressedSiteTerm s β c_rect Φ (embedSite0 L x₀))
  -- Differentiate along τ ∈ [0, 1] and u ∈ [0, 1]
  let g_τ : ℝ → ℝ := fun τ ↦
    2 * Real.log (∫ U, Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
          τ * K_act (boxHalf4D L) U) ∂(Measure.conf (probHaar G))) -
      Real.log (∫ V, Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
          τ * K_act (boxFull4D L) V) ∂(Measure.conf (probHaar G)))
  let g_τ' : ℝ → ℝ := fun τ ↦
    2 * Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ 1)
          (K_act (boxHalf4D L)) -
      Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 1)
          (K_act (boxFull4D L))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g_τ (g_τ' τ) τ := by
    intro τ
    have hd_h := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBh hKDh) hKKh τ
    have hd_f := hasDerivAt_log_exp_tilt (probHaar G) (obs_add hKBf hKDf) hKKf τ
    have hw_h : (fun U ↦ Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
        τ * K_act (boxHalf4D L) U)) =
          dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ 1 := by
      funext U; unfold dressedCutMidBoltzmann4D
      rw [hact_eq _ τ 1 U]; exact congrArg Real.exp (by ring)
    have hw_f : (fun V ↦ Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
        τ * K_act (boxFull4D L) V)) =
          dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ 1 := by
      funext V; unfold dressedCutMidBoltzmann4D
      rw [hact_eq _ τ 1 V]; exact congrArg Real.exp (by ring)
    rw [hw_h] at hd_h
    rw [hw_f] at hd_f
    exact (hd_h.const_mul 2).sub hd_f
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := exists_hasDerivAt_eq_slope g_τ g_τ' zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
  rw [sub_zero, div_one] at hτ₀_eq
  have hg0 : g_τ 0 = 0 := by
    have heq_h : (∫ U, Real.exp ((B_act (boxHalf4D L) U + D_act (boxHalf4D L) U) +
        0 * K_act (boxHalf4D L) U) ∂(Measure.conf (probHaar G))) =
          ∫ U, dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ 0 1 U
            ∂(Measure.conf (probHaar G)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      unfold dressedCutMidBoltzmann4D; rw [hact_eq _ 0 1 U]; exact congrArg Real.exp (by ring)
    have heq_f : (∫ V, Real.exp ((B_act (boxFull4D L) V + D_act (boxFull4D L) V) +
        0 * K_act (boxFull4D L) V) ∂(Measure.conf (probHaar G))) =
          ∫ V, dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ 0 1 V
            ∂(Measure.conf (probHaar G)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      unfold dressedCutMidBoltzmann4D; rw [hact_eq _ 0 1 V]; exact congrArg Real.exp (by ring)
    dsimp only [g_τ]; rw [heq_h, heq_f]; exact hzero_τ0
  have hg1 : g_τ 1 = dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ) := by
    have hW1 : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (U : Link4D N → G),
        Real.exp ((B_act N U + D_act N U) + 1 * K_act N U) =
          dressedBoltzmann4D (N := N) s β c_rect (localPatchAction4D Φ) U := by
      intro N _ U
      have h1 := hact_eq N 1 1 U
      simp only [ite_self, one_mul] at h1
      have hsum : B_act N U + K_act N U + D_act N U =
          ∑ x : Site4D N, dressedSiteTerm s β c_rect Φ x U := h1.symm
      have hord : (B_act N U + D_act N U) + 1 * K_act N U =
          B_act N U + K_act N U + D_act N U := by ring
      rw [hord, hsum, sum_dressedSiteTerm_eq]
      unfold dressedBoltzmann4D symanzikPolymerTilt wilsonBoltzmann4D wilsonAction4D plaqSum
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    dsimp only [g_τ]
    unfold dressedSwapDefect4D dressedPartition4D
    simp_rw [hW1]
    rfl
  have hdef_eq : dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ) = g_τ' τ₀ := by linarith
  rw [hdef_eq]
  -- Fold K_act(boxFull4D L) onto 2 * ∑_{x ∈ dressedCutSites4D (boxHalf4D L)} embedSite0 L x
  let vL : Site4D (boxFull4D L) := Fin.cases ((L : ℕ) : ZMod (boxFull4D L 0)) (fun _ ↦ 0)
  have hvL0 : (vL 0).val = L := ZMod.val_natCast_of_lt (by simp only [boxFull4D_zero]; omega)
  have hWf_vL : ∀ V : Link4D (boxFull4D L) → G,
      dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1 (shiftConfig vL V) =
        dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1 V := by
    intro V
    unfold dressedCutMidBoltzmann4D
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight vL)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (if isDressedCutSite4D L r₀ (q + vL) then τ₀
        else if isDressedMidSite4D L r₀ (q + vL) then (1 : ℝ) else 1) *
      dressedSiteTerm s β c_rect Φ (q + vL) (shiftConfig vL V) = _
    rw [dressedSiteTerm_shiftConfig]
    have hmod_vL : ((q + vL) 0).val % L = (q 0).val % L := by
      change (q 0 + vL 0).val % L = (q 0).val % L
      rw [ZMod.val_add, hvL0]
      change ((q 0).val + L) % (2 * L) % L = (q 0).val % L
      have hq_lt : (q 0).val < 2 * L := ZMod.val_lt (q 0)
      rcases Nat.lt_or_ge ((q 0).val + L) (2 * L) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Nat.add_mod_right]
      · have hsub : ((q 0).val + L) % (2 * L) = (q 0).val - L := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsub]
        have hlt2 : (q 0).val - L < L := by omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_sub_mod (by omega : L ≤ (q 0).val),
            Nat.mod_eq_of_lt hlt2]
    have hc : isDressedCutSite4D L r₀ (q + vL) = isDressedCutSite4D L r₀ q := by
      unfold isDressedCutSite4D; rw [hmod_vL]
    have hm : isDressedMidSite4D L r₀ (q + vL) = isDressedMidSite4D L r₀ q := by
      unfold isDressedMidSite4D; rw [hmod_vL]
    rw [hc, hm]
  obtain ⟨mh1, Mh1, hWh1⟩ := hW_w (boxHalf4D L) τ₀ 1
  obtain ⟨mf1, Mf1, hWf1⟩ := hW_w (boxFull4D L) τ₀ 1
  have hg'_fold : g_τ' τ₀ = 2 * ∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      (Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ 1)
          (dressedSiteTerm s β c_rect Φ x) -
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))) := by
    dsimp only [g_τ', K_act]
    have hKf_split : (fun V ↦ ∑ q ∈ dressedCutSites4D (boxFull4D L) L r₀,
        dressedSiteTerm s β c_rect Φ q V) =
          fun V ↦ ∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
            (dressedSiteTerm s β c_rect Φ (embedSite0 L x) V +
              dressedSiteTerm s β c_rect Φ (embedSite1 L x) V) := by
      funext V
      rw [dressedCutSites4D, dressedCutSites4D, Finset.sum_filter,
          ← Equiv.sum_comp (splitSiteEquiv L), Fintype.sum_sum_type,
          ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (if isDressedCutSite4D L r₀ (embedSite0 L x) then
            dressedSiteTerm s β c_rect Φ (embedSite0 L x) V else 0) +
          (if isDressedCutSite4D L r₀ (embedSite1 L x) then
            dressedSiteTerm s β c_rect Φ (embedSite1 L x) V else 0) = _
      have hc0 : isDressedCutSite4D L r₀ (embedSite0 L x) = isDressedCutSite4D L r₀ x := by
        unfold isDressedCutSite4D; rw [embedSite0_val_zero]
      have hc1 : isDressedCutSite4D L r₀ (embedSite1 L x) = isDressedCutSite4D L r₀ x := by
        unfold isDressedCutSite4D; rw [embedSite1_val_zero, Nat.add_mod_right]
      rw [hc0, hc1]
      cases isDressedCutSite4D L r₀ x <;> simp
    rw [gibbs_finset_sum _ hWh1 (fun x _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x),
        hKf_split,
        gibbs_finset_sum _ hWf1 (fun x _ ↦ obs_add
          (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (embedSite0 L x))
          (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (embedSite1 L x)))]
    have hpair : ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
          (fun V ↦ dressedSiteTerm s β c_rect Φ (embedSite0 L x) V +
            dressedSiteTerm s β c_rect Φ (embedSite1 L x) V) =
        2 * Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x)) := by
      intro x _
      rw [gibbs_add hWf1
        (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb _)
        (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb _)]
      have hsh := gibbs_comp_shiftConfig vL
        (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
        (dressedSiteTerm s β c_rect Φ (embedSite1 L x))
      simp_rw [hWf_vL] at hsh
      have hemb : embedSite0 L x + vL = embedSite1 L x := by
        funext ρ
        refine Fin.cases ?_ (fun i ↦ by change x i.succ + 0 = x i.succ; exact add_zero _) ρ
        change embedSite0 L x 0 + vL 0 = embedSite1 L x 0
        apply ZMod.val_injective
        have hc := zmod_val_add_nat_cases (embedSite0 L x 0)
          (u := L) (by simp only [boxFull4D_zero]; omega)
        have heq_vL : vL 0 = ((L : ℕ) : ZMod (boxFull4D L 0)) := rfl
        rw [← heq_vL] at hc
        have he0 := embedSite0_val_zero L x
        have he1 := embedSite1_val_zero L x
        have hx_lt : (x 0).val < L := ZMod.val_lt (x 0)
        have hbf : boxFull4D L 0 = 2 * L := rfl
        rcases hc with hc | hc <;> omega
      have hterm_eq :
          (fun V ↦ dressedSiteTerm s β c_rect Φ (embedSite1 L x) (shiftConfig vL V)) =
            dressedSiteTerm s β c_rect Φ (embedSite0 L x) := by
        funext V; rw [← hemb, dressedSiteTerm_shiftConfig]
      rw [hterm_eq] at hsh
      linarith
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hg'_fold]
  have hsingle_x : ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      |Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ 1)
          (dressedSiteTerm s β c_rect Φ x) -
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))| ≤
        24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by
    intro x hx
    let φ_u : ℝ → ℝ := fun u ↦
      Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u)
          (dressedSiteTerm s β c_rect Φ x) -
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))
    let φ_u' : ℝ → ℝ := fun u ↦
      gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u)
          (dressedSiteTerm s β c_rect Φ x) (D_act (boxHalf4D L)) -
        gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x)) (D_act (boxFull4D L))
    have hφ_deriv : ∀ u : ℝ, HasDerivAt φ_u (φ_u' u) u := by
      intro u
      have hd1 := hasDerivAt_gibbs_exp_tilt (probHaar G)
        (obs_add hKBh (obs_smul τ₀ hKKh)) hKDh
        (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x) u
      have hd2 := hasDerivAt_gibbs_exp_tilt (probHaar G)
        (obs_add hKBf (obs_smul τ₀ hKKf)) hKDf
        (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (embedSite0 L x)) u
      have hw1 : ∀ t : ℝ, (fun U ↦ Real.exp ((B_act (boxHalf4D L) U +
          τ₀ * K_act (boxHalf4D L) U) + t * D_act (boxHalf4D L) U)) =
            dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ t := by
        intro t; funext U; unfold dressedCutMidBoltzmann4D; rw [hact_eq _ τ₀ t U]
      have hw2 : ∀ t : ℝ, (fun V ↦ Real.exp ((B_act (boxFull4D L) V +
          τ₀ * K_act (boxFull4D L) V) + t * D_act (boxFull4D L) V)) =
            dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ t := by
        intro t; funext V; unfold dressedCutMidBoltzmann4D; rw [hact_eq _ τ₀ t V]
      simp_rw [hw1] at hd1; simp_rw [hw2] at hd2
      exact hd1.sub hd2
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := exists_hasDerivAt_eq_slope φ_u φ_u' zero_lt_one
      (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hφ_deriv u)
    rw [sub_zero, div_one] at hu₀_eq
    have hφ0 : φ_u 0 = 0 := sub_eq_zero.mpr (hzero_u0 τ₀ hx)
    have hφ1 : φ_u 1 = φ_u' u₀ := by linarith
    change |φ_u 1| ≤ _
    rw [hφ1]
    have hτ_icc : τ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ₀_mem.1.le, hτ₀_mem.2.le⟩
    have hu_icc : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀_mem.1.le, hu₀_mem.2.le⟩
    obtain ⟨mhu, Mhu, hWhu⟩ := hW_w (boxHalf4D L) τ₀ u₀
    obtain ⟨mfu, Mfu, hWfu⟩ := hW_w (boxFull4D L) τ₀ u₀
    have hcov_h :
        |gibbsCov (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
            (dressedSiteTerm s β c_rect Φ x) (D_act (boxHalf4D L))| ≤
          8 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by
      unfold gibbsCov
      set μx : ℝ :=
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
          (dressedSiteTerm s β c_rect Φ x)
      set fx := fun U ↦ dressedSiteTerm s β c_rect Φ x U - μx
      have hfx_obs := obs_sub (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb x) (obs_const μx)
      have hDm : Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
          (D_act (boxHalf4D L)) =
            ∑ y ∈ dressedMidSites4D (boxHalf4D L) L r₀,
              Measure.gibbs (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
                (dressedSiteTerm s β c_rect Φ y) :=
        gibbs_finset_sum _ hWhu fun y _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb y
      have hpt :
          (fun U ↦ fx U * (D_act (boxHalf4D L) U -
              Measure.gibbs (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
                (D_act (boxHalf4D L)))) =
            fun U ↦ ∑ y ∈ dressedMidSites4D (boxHalf4D L) L r₀,
              fx U * (dressedSiteTerm s β c_rect Φ y U -
                Measure.gibbs (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
                  (dressedSiteTerm s β c_rect Φ y)) := by
        funext U; rw [hDm]; dsimp only [D_act]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hpt, gibbs_finset_sum (dressedMidSites4D (boxHalf4D L) L r₀) hWhu (fun y _ ↦
        obs_mul hfx_obs (obs_sub (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb y)
          (obs_const (Measure.gibbs (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ u₀)
            (dressedSiteTerm s β c_rect Φ y)))))]
      calc |∑ y ∈ dressedMidSites4D (boxHalf4D L) L r₀, _|
          ≤ ∑ y ∈ dressedMidSites4D (boxHalf4D L) L r₀, |gibbsCov _ _ _ _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ dressedMidSites4D (boxHalf4D L) L r₀, C_cov :=
            Finset.sum_le_sum fun y hy ↦ hcov_half τ₀ hτ_icc u₀ hu_icc x hx y hy
        _ = ((dressedMidSites4D (boxHalf4D L) L r₀).card : ℝ) * C_cov := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (r₀ : ℝ) * (L : ℝ) ^ 3) * C_cov := by
            refine mul_le_mul_of_nonneg_right ?_ hC_nn
            exact_mod_cast card_dressedMidSites_half_le L r₀
        _ = 8 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by ring
    have hcov_f :
        |gibbsCov (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
            (dressedSiteTerm s β c_rect Φ (embedSite0 L x)) (D_act (boxFull4D L))| ≤
          16 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by
      unfold gibbsCov
      set μx : ℝ :=
        Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))
      set fx := fun V ↦ dressedSiteTerm s β c_rect Φ (embedSite0 L x) V - μx
      have hfx_obs :=
        obs_sub (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (embedSite0 L x)) (obs_const μx)
      have hDm : Measure.gibbs (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
          (D_act (boxFull4D L)) =
            ∑ y ∈ dressedMidSites4D (boxFull4D L) L r₀,
              Measure.gibbs (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
                (dressedSiteTerm s β c_rect Φ y) :=
        gibbs_finset_sum _ hWfu fun y _ ↦ dressedSiteTerm_obs hs hb β c_rect hΦ hΦb y
      have hpt :
          (fun V ↦ fx V * (D_act (boxFull4D L) V -
              Measure.gibbs (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
                (D_act (boxFull4D L)))) =
            fun V ↦ ∑ y ∈ dressedMidSites4D (boxFull4D L) L r₀,
              fx V * (dressedSiteTerm s β c_rect Φ y V -
                Measure.gibbs (probHaar G)
                  (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
                  (dressedSiteTerm s β c_rect Φ y)) := by
        funext V; rw [hDm]; dsimp only [D_act]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hpt, gibbs_finset_sum (dressedMidSites4D (boxFull4D L) L r₀) hWfu (fun y _ ↦
        obs_mul hfx_obs (obs_sub (dressedSiteTerm_obs hs hb β c_rect hΦ hΦb y)
          (obs_const (Measure.gibbs (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ u₀)
            (dressedSiteTerm s β c_rect Φ y)))))]
      calc |∑ y ∈ dressedMidSites4D (boxFull4D L) L r₀, _|
          ≤ ∑ y ∈ dressedMidSites4D (boxFull4D L) L r₀, |gibbsCov _ _ _ _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ dressedMidSites4D (boxFull4D L) L r₀, C_cov :=
            Finset.sum_le_sum fun y hy ↦ hcov_full τ₀ hτ_icc u₀ hu_icc x hx y hy
        _ = ((dressedMidSites4D (boxFull4D L) L r₀).card : ℝ) * C_cov := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (r₀ : ℝ) * (L : ℝ) ^ 3) * C_cov := by
            refine mul_le_mul_of_nonneg_right ?_ hC_nn
            exact_mod_cast card_dressedMidSites_full_le L r₀
        _ = 16 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by ring
    dsimp only [φ_u']
    calc |gibbsCov _ _ _ (D_act (boxHalf4D L)) - gibbsCov _ _ _ (D_act (boxFull4D L))|
        ≤ |gibbsCov _ _ _ (D_act (boxHalf4D L))| + |gibbsCov _ _ _ (D_act (boxFull4D L))| :=
          abs_sub _ _
      _ ≤ 8 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov + 16 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov :=
          add_le_add hcov_h hcov_f
      _ = 24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov := by ring
  set Δ_x : Site4D (boxHalf4D L) → ℝ := fun x ↦
    Measure.gibbs (probHaar G)
        (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ₀ 1)
        (dressedSiteTerm s β c_rect Φ x) -
      Measure.gibbs (probHaar G)
        (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ₀ 1)
        (dressedSiteTerm s β c_rect Φ (embedSite0 L x))
  change |2 * ∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀, Δ_x x| ≤ _
  rw [abs_mul, abs_of_pos zero_lt_two]
  have hsum_cut :
      |∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀, Δ_x x| ≤
        (8 * (r₀ : ℝ) * (L : ℝ) ^ 3) * (24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov) := by
    calc |∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀, Δ_x x|
        ≤ ∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀, |Δ_x x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
            (24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov) :=
          Finset.sum_le_sum hsingle_x
      _ = ((dressedCutSites4D (boxHalf4D L) L r₀).card : ℝ) *
            (24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (r₀ : ℝ) * (L : ℝ) ^ 3) * (24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_dressedCutSites_half_le L r₀
  calc 2 * |∑ x ∈ dressedCutSites4D (boxHalf4D L) L r₀, Δ_x x|
      ≤ 2 * ((8 * (r₀ : ℝ) * (L : ℝ) ^ 3) * (24 * (r₀ : ℝ) * (L : ℝ) ^ 3 * C_cov)) :=
        mul_le_mul_of_nonneg_left hsum_cut zero_le_two
    _ = 384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 * C_cov := by ring

/-! ### Row CSH2b & CSH3b: Lattice `β`-free adjacency, Dobrushin supplier, and cold consequences -/

/-- `β`-independent plaquette adjacency matrix on `Link4D N`: `1` if `e ≠ e'` share a plaquette,
    `0` otherwise. -/
def plaqAdjC {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e e' : Link4D N) : ℝ :=
  if e = e' then 0 else if commonPlaq e e' = 0 then 0 else 1

/-- Gauge-invariance predicate for observables on `Link4D N → G`. -/
def IsGaugeInvariantObs {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (f : (Link4D N → G) → ℝ) : Prop :=
  ∀ (g : Site4D N → G) (U : Link4D N → G), f (gaugeTransform4D g U) = f U

private lemma plaqAdjC_interdep_cutMidSlab
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β τ u : ℝ) :
    Measure.Interdep (probHaar G)
      (cutMidSlabBoltzmann4D (N := N) L s β τ u) (plaqAdjC (N := N)) := by
  intro e e' hne ω h
  obtain ⟨mW, MW, hW⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  unfold plaqAdjC
  simp only [hne, ↓reduceIte]
  split_ifs with hcp
  · have hcond_eq :
        Measure.cond (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) e ω =
          Measure.cond (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) e
            (Function.update ω e' h) := by
      let S_e : (Link4D N → G) → G → ℝ := fun U g' ↦
        ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
          cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D (Function.update U e g') p)
      have hSe_eq : ∀ g' : G, S_e (Function.update ω e' h) g' = S_e ω g' := by
        intro g'
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have he_mem : e ∈ plaqBoundary p := (Finset.mem_filter.mp hp).2
        have he'_not : e' ∉ plaqBoundary p := by
          intro he'_mem
          have hpos : 0 < commonPlaq e e' := Finset.card_pos.mpr
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, he_mem, he'_mem⟩⟩
          omega
        rw [Function.update_comm hne.symm,
            plaquetteHolonomy4D_update_of_not_mem _ he'_not h]
      have hfact : ∀ U : Link4D N → G, ∃ C_U : ℝ, 0 < C_U ∧
          ∀ g' : G, cutMidSlabBoltzmann4D (N := N) L s β τ u (Function.update U e g') =
            C_U * Real.exp (S_e U g') := by
        intro U
        let R_U : ℝ :=
          ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ ¬ e ∈ plaqBoundary p),
            cutMidPlaqCoupling L β τ u p * s (plaquetteHolonomy4D U p)
        refine ⟨Real.exp R_U, Real.exp_pos _, fun g' ↦ ?_⟩
        unfold cutMidSlabBoltzmann4D
        rw [← Real.exp_add]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ e ∈ plaqBoundary p),
            add_comm]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [plaquetteHolonomy4D_update_of_not_mem U (Finset.mem_filter.mp hp).2 g']
      obtain ⟨C₁, hC₁, hf₁⟩ := hfact ω
      obtain ⟨C₂, hC₂, hf₂⟩ := hfact (Function.update ω e' h)
      funext g'
      unfold Measure.cond Measure.zsite
      simp_rw [hf₁, hf₂, hSe_eq]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          mul_div_mul_left _ _ hC₁.ne', mul_div_mul_left _ _ hC₂.ne']
    rw [hcond_eq, Measure.tv_self]
  · exact Measure.tv_le_one (probHaar G) _ _
      (Measure.cond_nonneg hW e ω) (Measure.cond_nonneg hW e _)
      (Measure.cond_integrable hW e ω) (Measure.cond_integrable hW e _)
      (Measure.cond_integral hW e ω) (Measure.cond_integral hW e _)

private lemma rowsum_plaqAdjC_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e : Link4D N) :
    ∑ e' : Link4D N, plaqAdjC e e' ≤ 18 := by
  have hle : ∀ e' : Link4D N,
      plaqAdjC e e' ≤ ((if e = e' then 0 else commonPlaq e e' : ℕ) : ℝ) := by
    intro e'
    unfold plaqAdjC
    split_ifs with h1 h2
    · simp
    · simp [h2]
    · have hpos : 1 ≤ commonPlaq e e' := Nat.pos_of_ne_zero h2
      exact_mod_cast hpos
  refine (Finset.sum_le_sum fun e' _ ↦ hle e').trans ?_
  rw [← Nat.cast_sum]
  exact_mod_cast sum_commonPlaq_le hN e

/-- Modulo-`L` circle-distance level on `Link4D N` separating `cutPlaquettes4D` (`≤ 1`) from
    `midSlabPlaquettes4D` (`≥ L / 2 - 1`). -/
def modTorusLev {N : Fin 4 → ℕ} (L : ℕ) (e : Link4D N) : ℕ :=
  torusTimeDist L (linkTime e % L) 0

private lemma rangeOne_plaqAdjC_modTorusLev {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {L : ℕ} [NeZero L] (hL : 6 ≤ L) (hdvd : L ∣ N 0) :
    RangeOne (plaqAdjC (N := N)) (modTorusLev L) := by
  intro e e' hlev
  unfold plaqAdjC
  split_ifs with heq hcp
  · rfl
  · rfl
  · exfalso
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcp)
    obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hp1
    obtain ⟨v, hv, he'_v⟩ := offset_of_mem_plaqBoundary hp2
    have hmod_add : ∀ (w : ℕ), w ≤ 1 →
        (p.1 0 + (w : ZMod (N 0))).val % L =
          (((p.1 0).val % L : ZMod L) + (w : ZMod L)).val := by
      intro w hw
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso; apply NeZero.ne (N 0); rw [hk, mul_zero]
        · exact hpos
      have hLk : L ≤ N 0 := by rw [hk]; exact Nat.le_mul_of_pos_right L hk_pos
      have hc := zmod_val_add_nat_cases (p.1 0) (u := w) (by omega : w < N 0)
      have hlhs : (p.1 0 + (w : ZMod (N 0))).val % L = ((p.1 0).val + w) % L := by
        rcases hc with hc | hc
        · rw [hc]
        · have hsub : (p.1 0 + (w : ZMod (N 0))).val = (p.1 0).val + w - N 0 := by omega
          rw [hsub]
          have heq_add : (p.1 0).val + w = ((p.1 0).val + w - N 0) + L * k := by
            rw [← hk]; omega
          conv_rhs => rw [heq_add, Nat.add_mul_mod_self_left]
      rw [hlhs, ZMod.val_add, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
          ZMod.val_natCast_of_lt (by omega : w < L), Nat.mod_add_mod]
    have ht_e : linkTime e % L = (((p.1 0).val % L : ZMod L) + (u : ZMod L)).val := by
      unfold linkTime; rw [he_u, hmod_add u hu]
    have ht_e' : linkTime e' % L = (((p.1 0).val % L : ZMod L) + (v : ZMod L)).val := by
      unfold linkTime; rw [he'_v, hmod_add v hv]
    have hpair := torusTimeDist_of_common_base (n := L) (r₀ := 1) (by omega)
      ((p.1 0).val % L : ZMod L) hu hv
    rw [← ht_e, ← ht_e'] at hpair
    have htri := torusTimeDist_triangle
      (Nat.mod_lt (linkTime e') (by omega))
      (Nat.mod_lt (linkTime e) (by omega))
      (by omega : 0 < L)
    have hsym : torusTimeDist L (linkTime e' % L) (linkTime e % L) =
        torusTimeDist L (linkTime e % L) (linkTime e' % L) := by
      unfold torusTimeDist; rw [Nat.dist_comm]
    rw [hsym] at htri
    unfold modTorusLev at hlev
    omega

private lemma lazyHeatBathStep_gaugeInvariant
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {W : (Link4D N → G) → ℝ} (hW_inv : IsGaugeInvariantObs W)
    {u : (Link4D N → G) → ℝ} (hu_inv : IsGaugeInvariantObs u) :
    IsGaugeInvariantObs (lazyHeatBathStep (probHaar G) W u) := by
  intro g U
  rw [lazyHeatBathStep_eq, lazyHeatBathStep_eq, hu_inv g U]
  congr 2
  unfold unifHeatBathStep
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  -- Bi-invariance of probHaar G under h ↦ g(e.1) * h * g(shift e.1 e.2)⁻¹
  let a := g e.1
  let b := (g (shiftSite4D e.1 e.2))⁻¹
  have hupd_eq : ∀ h : G,
      Function.update (gaugeTransform4D g U) e (a * h * b) =
        gaugeTransform4D g (Function.update U e h) := by
    intro h
    funext e'
    by_cases hee : e' = e
    · subst hee
      rw [Function.update_self]
      unfold gaugeTransform4D
      rw [Function.update_self]
    · rw [Function.update_of_ne hee]
      unfold gaugeTransform4D
      rw [Function.update_of_ne hee]
  let mulEquiv : G ≃ᵐ G := (MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight b)
  have hmp_mul : MeasurePreserving mulEquiv (probHaar G) (probHaar G) := by
    have hL : MeasurePreserving (MeasurableEquiv.mulLeft a) (probHaar G) (probHaar G) :=
      MeasureTheory.measurePreserving_mul_left (probHaar G) a
    have hR : MeasurePreserving (MeasurableEquiv.mulRight b) (probHaar G) (probHaar G) :=
      MeasureTheory.measurePreserving_mul_right (probHaar G) b
    exact hR.comp hL
  have hmul_apply : ∀ h : G, mulEquiv h = a * h * b := fun _ ↦ rfl
  have hz_eq : Measure.zsite (probHaar G) W e (gaugeTransform4D g U) =
      Measure.zsite (probHaar G) W e U := by
    unfold Measure.zsite
    rw [← hmp_mul.integral_comp' (fun x ↦ W (Function.update (gaugeTransform4D g U) e x))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [hmul_apply h, hupd_eq h, hW_inv g (Function.update U e h)]
  unfold Measure.condExp Measure.cond
  rw [← hmp_mul.integral_comp' (fun x ↦
    W (Function.update (gaugeTransform4D g U) e x) /
      Measure.zsite (probHaar G) W e (gaugeTransform4D g U) *
    u (Function.update (gaugeTransform4D g U) e x))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [hmul_apply h, hz_eq, hupd_eq h,
      hW_inv g (Function.update U e h), hu_inv g (Function.update U e h)]

/-- **CSH2 (`swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`):**
    At a single coupling `β ≥ 0` and side `6 ≤ L` satisfying the non-femto-universe
    condition `16000 * log(e + b * β * L^3) ≤ L`, if the gauge-invariant heat-bath
    Poincaré constant along `cutMidSlabBoltzmann4D` satisfies
    `30000 * log(e + b * β * L^3) / L ≤ γ` (sublinear in `1 / L`, with zero `β`
    velocity penalty), then `swapDefect4D G s β L ≤ 1 / 80`. -/
theorem swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} (hL : 6 ≤ L)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h x : G, s (h * x * h⁻¹) = s x)
    {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ)
    (hlen : 16000 * Real.log (Real.exp 1 + b * β * (L : ℝ) ^ 3) ≤ (L : ℝ))
    (hgap_scale : 30000 * Real.log (Real.exp 1 + b * β * (L : ℝ) ^ 3) / (L : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ {f : (Link4D (boxHalf4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f ≤
          heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := boxHalf4D L) L s β τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      letI : NeZero L := ⟨by omega⟩
      ∀ {f : (Link4D (boxFull4D L) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f ≤
          heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := boxFull4D L) L s β τ u) f) :
    swapDefect4D G s β L ≤ 1 / 80 := by
  have : NeZero L := ⟨by omega⟩
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  set R : ℕ := L / 2 - 3
  have hR2 : R + 2 = L / 2 - 1 := by omega
  set C_cov : ℝ :=
    2 * b * b * Real.exp (-min γ 2 * ((R : ℝ) + 2) / (4 * Real.exp 1 * 18)) +
      b * (8 * b) * (18 : ℝ)⁻¹ * Real.exp (-((R : ℝ) + 2) / 2)
  have hC_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  -- Uniform covariance bound on any box N with N 0 ∈ {L, 2L}
  have hcov_box : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (hN2 : ∀ μ, 2 ≤ N μ) (hdvd : L ∣ N 0)
      (τ u : ℝ)
      (hpoinc : ∀ {f : (Link4D N → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f ≤
          heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) f)
      {p q : Plaquette4D N}
      (hp : isCutPlaq4D L p = true) (hq : isMidSlabPlaq4D L q = true),
      |gibbsCov (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u)
        (fun U ↦ s (plaquetteHolonomy4D U p))
        (fun U ↦ s (plaquetteHolonomy4D U q))| ≤ C_cov := by
    intro N _ hN2 hdvd τ u hpoinc p q hp hq
    obtain ⟨mW, MW, hW⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
    have hW_gi : IsGaugeInvariantObs (cutMidSlabBoltzmann4D (N := N) L s β τ u) := by
      intro g U
      unfold cutMidSlabBoltzmann4D
      congr 1
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
    have hp_gi : IsGaugeInvariantObs (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) :=
      fun g U ↦ by dsimp only; rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]
    -- Level support of plaqOsc b p (≤ 1) and plaqBoundary q (> 1 + R)
    have hmod_add : ∀ (r : Plaquette4D N) (w : ℕ), w ≤ 1 →
        (r.1 0 + (w : ZMod (N 0))).val % L = ((r.1 0).val % L + w) % L := by
      intro r w hw
      obtain ⟨k, hk⟩ := hdvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso; apply NeZero.ne (N 0); rw [hk, mul_zero]
        · exact hpos
      have hLk : L ≤ N 0 := by rw [hk]; exact Nat.le_mul_of_pos_right L hk_pos
      have hc := zmod_val_add_nat_cases (r.1 0) (u := w) (by omega : w < N 0)
      rw [Nat.mod_add_mod]
      rcases hc with hc | hc
      · rw [hc]
      · have hsub : (r.1 0 + (w : ZMod (N 0))).val = (r.1 0).val + w - N 0 := by omega
        rw [hsub]
        have heq_add : (r.1 0).val + w = ((r.1 0).val + w - N 0) + L * k := by
          rw [← hk]; omega
        conv_rhs => rw [heq_add, Nat.add_mul_mod_self_left]
    have hp_supp : ∀ e : Link4D N, 1 < modTorusLev L e → plaqOsc b p e = 0 := by
      intro e hlev
      unfold plaqOsc
      split_ifs with he
      · exfalso
        obtain ⟨hp_mod, _⟩ := of_decide_eq_true hp
        obtain ⟨w, hw, he_w⟩ := offset_of_mem_plaqBoundary he
        have ht : linkTime e % L = (L - 1 + w) % L := by
          unfold linkTime; rw [he_w, hmod_add p w hw, hp_mod]
        unfold modTorusLev torusTimeDist Nat.dist at hlev
        rw [ht] at hlev
        rcases Nat.eq_zero_or_pos w with rfl | hw1
        · simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hlev; omega
        · have hw_eq : w = 1 := by omega
          subst hw_eq
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self] at hlev
          omega
      · rfl
    have hq_sep : ∀ e ∈ plaqBoundary q, 1 + R < modTorusLev L e := by
      intro e he
      obtain ⟨hq_mod, _⟩ := of_decide_eq_true hq
      obtain ⟨w, hw, he_w⟩ := offset_of_mem_plaqBoundary he
      have ht : linkTime e % L = L / 2 - 1 + w := by
        unfold linkTime; rw [he_w, hmod_add q w hw, hq_mod, Nat.mod_eq_of_lt (by omega)]
      unfold modTorusLev torusTimeDist Nat.dist
      rw [ht]
      omega
    have hlr := gibbsCov_le_of_lazyHeatBath_gap_and_rangeOne (probHaar G) hW
      plaqAdjC (fun e e' ↦ by unfold plaqAdjC; split_ifs <;> norm_num)
      (plaqAdjC_interdep_cutMidSlab L hs hb β τ u)
      (Δ_deg := 18) (by norm_num) (rowsum_plaqAdjC_le hN2)
      (modTorusLev L) (rangeOne_plaqAdjC_modTorusLev hL hdvd)
      IsGaugeInvariantObs
      (fun {u} c hu g U ↦ by dsimp only; rw [hu g U])
      (fun hu ↦ lazyHeatBathStep_gaugeInvariant hW_gi hu)
      hγ0 hpoinc
      (plaq_obs hs hb p) (plaq_obs hs hb q) hp_gi
      (plaq_oscBound hb p) 1 R hp_supp
      (plaqBoundary q)
      (fun e he U x ↦ congrArg s (plaquetteHolonomy4D_update_of_not_mem U he x))
      hq_sep
    have hsum_osc : ∑ e : Link4D N, plaqOsc b p e ≤ 8 * b := sum_plaqOsc_le hb0 p
    have h2_mono :
        b * (∑ e : Link4D N, plaqOsc b p e) * (18 : ℝ)⁻¹ *
            Real.exp (-((R : ℝ) + 2) / 2) ≤
          b * (8 * b) * (18 : ℝ)⁻¹ * Real.exp (-((R : ℝ) + 2) / 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_osc hb0) (by norm_num))
        (Real.exp_nonneg _)
    exact hlr.trans (by dsimp only [C_cov]; linarith)
  have hN2_half : ∀ μ : Fin 4, 2 ≤ boxHalf4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxHalf4D] <;> omega
  have hN2_full : ∀ μ : Fin 4, 2 ≤ boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> simp [boxFull4D] <;> omega
  have hmain := swapDefect4D_le_of_cutMidSlab_cov hL hs hb hβ hC_nn
    (fun τ hτ u hu p hp q hq ↦ hcov_box (boxHalf4D L) hN2_half ⟨1, by simp [boxHalf4D]⟩
      τ u (hpoinc_half τ hτ u hu) (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
    (fun τ hτ u hu p hp q hq ↦
      hcov_box (boxFull4D L) hN2_full ⟨2, by simp [boxFull4D]; ring⟩
      τ u (hpoinc_full τ hτ u hu)
      (by rw [isCutPlaq4D_embedSite0]; exact (Finset.mem_filter.mp hp).2)
      (Finset.mem_filter.mp hq).2)
  -- Numerical bound: 3456 * β^2 * L^6 * C_cov ≤ 1 / 160 + 1 / 160 = 1 / 80
  set Λ : ℝ := Real.exp 1 + b * β * (L : ℝ) ^ 3
  have hΛ_ge_e : Real.exp 1 ≤ Λ := by
    have hnn : 0 ≤ b * β * (L : ℝ) ^ 3 := by positivity
    dsimp only [Λ]; linarith
  have hlogΛ_ge1 : 1 ≤ Real.log Λ := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Λ := Real.log_le_log (Real.exp_pos 1) hΛ_ge_e
  have hscale_sq : (b * β * (L : ℝ) ^ 3) ^ 2 ≤ Real.exp (2 * Real.log Λ) := by
    have hle : b * β * (L : ℝ) ^ 3 ≤ Real.exp (Real.log Λ) := by
      rw [Real.exp_log (lt_of_lt_of_le (Real.exp_pos 1) hΛ_ge_e)]
      dsimp only [Λ]; linarith [Real.exp_pos 1]
    calc (b * β * (L : ℝ) ^ 3) ^ 2 ≤ (Real.exp (Real.log Λ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = Real.exp (2 * Real.log Λ) := by
          rw [← Real.exp_nat_mul]; push_cast; rfl
  have hexp21_gt : (1105920 : ℝ) ≤ Real.exp (21 * Real.log Λ) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
    have hp21 : (2 : ℝ) ^ 21 < (Real.exp 1) ^ 21 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp21
    have hnum : (1105920 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
    have hmono : Real.exp (((21 : ℕ) : ℝ) * 1) ≤ Real.exp (21 * Real.log Λ) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    linarith
  have hR2_real : (L : ℝ) / 6 ≤ (R : ℝ) + 2 := by
    have hnat : L ≤ 6 * (R + 2) := by omega
    have hcast : (L : ℝ) ≤ 6 * ((R : ℝ) + 2) := by exact_mod_cast hnat
    linarith
  have hterm1 :
      6912 * (b * β * (L : ℝ) ^ 3) ^ 2 *
          Real.exp (-min γ 2 * ((R : ℝ) + 2) / (72 * Real.exp 1)) ≤ 1 / 160 := by
    have hexp_decay : 23 * Real.log Λ ≤ min γ 2 * ((R : ℝ) + 2) / (72 * Real.exp 1) := by
      have he_le3 : 72 * Real.exp 1 ≤ 216 := by linarith [Real.exp_one_lt_d9]
      have h72_pos : 0 < 72 * Real.exp 1 := by positivity
      rcases le_or_gt γ 2 with hγ2 | hγ2
      · rw [min_eq_left hγ2, le_div_iff₀ h72_pos]
        have h1 : 30000 * Real.log Λ ≤ γ * (L : ℝ) := (div_le_iff₀ hL_pos).mp hgap_scale
        have h2 : γ * ((L : ℝ) / 6) ≤ γ * ((R : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hR2_real hγ0
        have h3 : 23 * Real.log Λ * (72 * Real.exp 1) ≤ 23 * Real.log Λ * 216 :=
          mul_le_mul_of_nonneg_left he_le3 (by positivity)
        linarith
      · rw [min_eq_right hγ2.le, le_div_iff₀ h72_pos]
        have h3 : 23 * Real.log Λ * (72 * Real.exp 1) ≤ 23 * Real.log Λ * 216 :=
          mul_le_mul_of_nonneg_left he_le3 (by positivity)
        linarith
    calc 6912 * (b * β * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-min γ 2 * ((R : ℝ) + 2) / (72 * Real.exp 1))
        = (1 / 160 : ℝ) * (1105920 * (b * β * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-min γ 2 * ((R : ℝ) + 2) / (72 * Real.exp 1))) := by ring
      _ ≤ (1 / 160 : ℝ) * (Real.exp (21 * Real.log Λ) * Real.exp (2 * Real.log Λ) *
            Real.exp (-23 * Real.log Λ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul
            (mul_le_mul hexp21_gt hscale_sq (sq_nonneg _) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr (by rw [neg_mul, neg_div, neg_mul]; exact neg_le_neg hexp_decay))
            (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = 1 / 160 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : 21 * Real.log Λ + 2 * Real.log Λ + (-23 * Real.log Λ) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hterm2 :
      1536 * (b * β * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) ≤ 1 / 160 := by
    have hexp_decay2 : 23 * Real.log Λ ≤ ((R : ℝ) + 2) / 2 := by linarith
    calc 1536 * (b * β * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2)
        ≤ 6912 * (b * β * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) := by
          have : 0 ≤ (b * β * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-((R : ℝ) + 2) / 2) := by positivity
          linarith
      _ = (1 / 160 : ℝ) * (1105920 * (b * β * (L : ℝ) ^ 3) ^ 2 *
            Real.exp (-((R : ℝ) + 2) / 2)) := by ring
      _ ≤ (1 / 160 : ℝ) * (Real.exp (21 * Real.log Λ) * Real.exp (2 * Real.log Λ) *
            Real.exp (-23 * Real.log Λ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul
            (mul_le_mul hexp21_gt hscale_sq (sq_nonneg _) (Real.exp_nonneg _))
            (Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hexp_decay2))
            (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = 1 / 160 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have h0 : 21 * Real.log Λ + 2 * Real.log Λ + (-23 * Real.log Λ) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one]
  have hexpand : 3456 * β ^ 2 * (L : ℝ) ^ 6 * C_cov =
      6912 * (b * β * (L : ℝ) ^ 3) ^ 2 *
        Real.exp (-min γ 2 * ((R : ℝ) + 2) / (72 * Real.exp 1)) +
      1536 * (b * β * (L : ℝ) ^ 3) ^ 2 * Real.exp (-((R : ℝ) + 2) / 2) := by
    dsimp only [C_cov]
    have h72 : (4 : ℝ) * Real.exp 1 * 18 = 72 * Real.exp 1 := by ring
    rw [h72]
    ring
  linarith

/-- **CSH2 (`dressedSwapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`):**
    Range-`r₀` (`2 ≤ r₀`, `6 * r₀ ≤ L`) companion bounding
    `|dressedSwapDefect4D| ≤ 1 / 80` from a sublinear `lazyHeatBathStep` covariance
    bound across `dressedCutMidBoltzmann4D`. -/
theorem dressedSwapDefect4D_le_bar_of_cutMidSlab_heatBath_gap
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ C_cov : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (hC_nn : 0 ≤ C_cov)
    (hC_small : 384 * (r₀ : ℝ) ^ 2 * (L : ℝ) ^ 6 * C_cov ≤ 1 / 80)
    (hcov_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      ∀ y ∈ dressedMidSites4D (boxHalf4D L) L r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxHalf4D L) L s β c_rect Φ τ u)
          (dressedSiteTerm s β c_rect Φ x)
          (dressedSiteTerm s β c_rect Φ y)| ≤ C_cov)
    (hcov_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ dressedCutSites4D (boxHalf4D L) L r₀,
      ∀ y ∈ dressedMidSites4D (boxFull4D L) L r₀,
        |gibbsCov (probHaar G)
          (dressedCutMidBoltzmann4D (N := boxFull4D L) L s β c_rect Φ τ u)
          (dressedSiteTerm s β c_rect Φ (embedSite0 L x))
          (dressedSiteTerm s β c_rect Φ y)| ≤ C_cov) :
    |dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ)| ≤ 1 / 80 :=
  (dressedCutMidSlab_swapDefect_le
    hr₀ hL hs hb β c_rect hΦ hΦb hC_nn hcov_half hcov_full).trans hC_small

/-- **CSH3 (`wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin`):**
    Unconditional Dobrushin Poincaré supplier on `cutMidSlabBoltzmann4D` across every
    `(G, N)` with `∀ μ, 2 ≤ N μ`, `τ, u ∈ [0, 1]`, `0 ≤ γ₀ ≤ 1`, and
    `18 * b * β ≤ 1 - γ₀` (in particular across the entire strong-coupling window
    `36 * d * β ≤ 1 - γ₀`): `γ₀ * gibbsVar ≤ heatBathDirichlet` for every bounded
    observable `h`. -/
theorem wilson_cutMidSlab_heatBathDirichlet_ge_of_dobrushin
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN2 : ∀ μ : Fin 4, 2 ≤ N μ)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    {β τ u γ₀ : ℝ} (hβ : 0 ≤ β)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hwin : 18 * b * β ≤ 1 - γ₀)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) h ≤
      heatBathDirichlet (probHaar G) (cutMidSlabBoltzmann4D (N := N) L s β τ u) h := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  obtain ⟨mW, MW, hW⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  -- Interdep with oneLinkC b β via tv_cond_le_of_ratio
  have hinter : Measure.Interdep (probHaar G)
      (cutMidSlabBoltzmann4D (N := N) L s β τ u) (oneLinkC b β) := by
    intro e e' hne ω x
    have hcoup_bd : ∀ p : Plaquette4D N, |cutMidPlaqCoupling L β τ u p| ≤ β := by
      intro p
      unfold cutMidPlaqCoupling
      split_ifs
      · rw [abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg hβ]
        exact mul_le_of_le_one_left hβ hτ.2
      · rw [abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hβ]
        exact mul_le_of_le_one_left hβ hu.2
      · exact (abs_of_nonneg hβ).le
    let T_const : ℝ := ∑ p : Plaquette4D N,
      if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
        cutMidPlaqCoupling L β τ u p *
          (s (plaquetteHolonomy4D (Function.update ω e' x) p) - s (plaquetteHolonomy4D ω p))
      else 0
    have hkey : ∀ g : G,
        |(∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p *
            s (plaquetteHolonomy4D (Function.update (Function.update ω e' x) e g) p)) -
          (∑ p : Plaquette4D N, cutMidPlaqCoupling L β τ u p *
            s (plaquetteHolonomy4D (Function.update ω e g) p)) - T_const| ≤
          2 * b * β * (commonPlaq e e' : ℝ) := by
      intro g
      dsimp only [T_const]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hterm : ∀ p : Plaquette4D N,
          |cutMidPlaqCoupling L β τ u p *
              s (plaquetteHolonomy4D (Function.update (Function.update ω e' x) e g) p) -
            cutMidPlaqCoupling L β τ u p *
              s (plaquetteHolonomy4D (Function.update ω e g) p) -
            (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
              cutMidPlaqCoupling L β τ u p *
                (s (plaquetteHolonomy4D (Function.update ω e' x) p) -
                  s (plaquetteHolonomy4D ω p))
            else 0)| ≤
          if e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p then 2 * b * β else 0 := by
        intro p
        by_cases he' : e' ∈ plaqBoundary p
        · by_cases he : e ∈ plaqBoundary p
          · simp only [he, he', not_true_eq_false, and_false, and_self, ↓reduceIte, sub_zero]
            rw [← mul_sub, abs_mul]
            have h1 := hb (plaquetteHolonomy4D (Function.update (Function.update ω e' x) e g) p)
            have h2 := hb (plaquetteHolonomy4D (Function.update ω e g) p)
            have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
            calc |cutMidPlaqCoupling L β τ u p| * |_ - _|
                ≤ β * (b + b) := mul_le_mul (hcoup_bd p) h3 (abs_nonneg _) hβ
              _ = 2 * b * β := by ring
          · rw [plaquetteHolonomy4D_update_of_not_mem _ he,
                plaquetteHolonomy4D_update_of_not_mem _ he]
            simp only [he, he', not_false_eq_true, and_self, false_and, ↓reduceIte]
            ring_nf; simp
        · rw [Function.update_comm hne.symm, plaquetteHolonomy4D_update_of_not_mem _ he']
          simp [he']
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold commonPlaq
      exact le_of_eq (mul_comm _ _)
    have hδ : 0 ≤ 2 * b * β * (commonPlaq e e' : ℝ) := by positivity
    have hlo : ∀ g : G,
        Real.exp T_const * Real.exp (-(2 * b * β * (commonPlaq e e' : ℝ))) *
          cutMidSlabBoltzmann4D L s β τ u (Function.update ω e g) ≤
          cutMidSlabBoltzmann4D L s β τ u (Function.update (Function.update ω e' x) e g) := by
      intro g
      have hk := abs_le.mp (hkey g)
      unfold cutMidSlabBoltzmann4D
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hhi : ∀ g : G,
        cutMidSlabBoltzmann4D L s β τ u (Function.update (Function.update ω e' x) e g) ≤
          Real.exp T_const * Real.exp (2 * b * β * (commonPlaq e e' : ℝ)) *
            cutMidSlabBoltzmann4D L s β τ u (Function.update ω e g) := by
      intro g
      have hk := abs_le.mp (hkey g)
      unfold cutMidSlabBoltzmann4D
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have htv := tv_cond_le_of_ratio (μ := probHaar G) hW e ω (Function.update ω e' x)
      (Real.exp_pos T_const) hδ hlo hhi
    unfold oneLinkC
    simp only [hne, ↓reduceIte]
    linarith
  have hα0 : 0 ≤ 1 - γ₀ := by linarith
  have hα1 : 1 - γ₀ ≤ 1 := by linarith
  have hrow : ∀ e : Link4D N, ∑ e' : Link4D N, oneLinkC b β e e' ≤ 1 - γ₀ :=
    fun e ↦ (rowsum_oneLinkC_le hN2 hb0 hβ e).trans hwin
  have hcs3 := heatBathDirichlet_ge_of_interdep (probHaar G) hW
    (oneLinkC b β) (oneLinkC_nonneg hb0 hβ) hinter hα0 hα1 hrow hh
  have hcancel : 1 - (1 - γ₀) = γ₀ := by ring
  rwa [hcancel] at hcs3


end
end Part2Scope

section Part3Scope
open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GradedBridgeReduction4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientDatumLabelGuard4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.TorusH2ExactClassification4D
open Aperanton.UnboundedCold
noncomputable section

/-! ### Row CSH4a: Linear Maxwell `O(1/L^2)` & `Circle` sheet `Δ_e = 0` vs simple Lie `φ = 1` -/

/-- Additive lattice gauge transformation `(χ • A)(x, μ) = A(x, μ) + χ(x + e_μ) - χ(x)` on
    real-valued linear Maxwell configurations `Link4D N → ℝ` (Foil `F2`). -/
def linearGaugeAdd {N : Fin 4 → ℕ} (χ : Site4D N → ℝ) (A : Link4D N → ℝ) :
    Link4D N → ℝ :=
  fun e ↦ A e + (χ (shiftSite4D e.1 e.2) - χ e.1)

/-- Linear `(0, 1)`-plaquette curl `A(x, 0) + A(x + e_0, 1) - A(x + e_1, 0) - A(x, 1)`. -/
def linearPlaqCurl01 {N : Fin 4 → ℕ} (A : Link4D N → ℝ) (x : Site4D N) : ℝ :=
  A (x, 0) + A (shiftSite4D x 0, 1) - A (shiftSite4D x 1, 0) - A (x, 1)

/-- `2L`-periodic transverse cosine profile `cos(π * z.val / L)` on `ZMod (boxFull4D L 1)`. -/
def transverseCosWeight (L : ℕ) (z : ZMod (boxFull4D L 1)) : ℝ :=
  Real.cos (Real.pi * (z.val : ℝ) / (L : ℝ))

/-- Normalized transverse Fourier `(0, 1)`-plaquette mode on `Link4D (boxFull4D L) → ℝ`. -/
def transverseFourierMode (L : ℕ) [NeZero L] (A : Link4D (boxFull4D L) → ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ *
    ∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * linearPlaqCurl01 A x

/-- Exact single-link difference slope of `transverseFourierMode L` at link `e`. -/
def linearMaxwellLinkCoeff (L : ℕ) (e : Link4D (boxFull4D L)) : ℝ :=
  if e.2 = 0 then
    ((L : ℝ) ^ 2)⁻¹ *
      (transverseCosWeight L (e.1 1) - transverseCosWeight L (e.1 1 - 1))
  else 0

/-- Transverse step potential witnessing `transverseFourierMode L = 1`. -/
def transverseTestPotential (L : ℕ) (e : Link4D (boxFull4D L)) : ℝ :=
  if e.2 = 0 ∧ 1 ≤ (e.1 1).val ∧ (e.1 1).val ≤ L then -(16 * (L : ℝ))⁻¹ else 0

private def siteShiftEquiv (N : Fin 4 → ℕ) (μ : Fin 4) : Site4D N ≃ Site4D N where
  toFun x := shiftSite4D x μ
  invFun y := Function.update y μ (y μ - 1)
  left_inv x := by
    funext ρ
    unfold shiftSite4D
    by_cases h : ρ = μ
    · subst h; simp
    · simp [h]
  right_inv y := by
    funext ρ
    unfold shiftSite4D
    by_cases h : ρ = μ
    · subst h; simp
    · simp [h]

private lemma abs_transverseCosWeight_diff_le (L : ℕ) [NeZero L] (z : ZMod (boxFull4D L 1)) :
    |transverseCosWeight L z - transverseCosWeight L (z - 1)| ≤ Real.pi / (L : ℝ) := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hb1 : boxFull4D L 1 = 2 * L := rfl
  unfold transverseCosWeight
  by_cases hz : z = 0
  · subst hz
    have hm1_eq : (-1 : ZMod (boxFull4D L 1)) = ((2 * L - 1 : ℕ) : ZMod (boxFull4D L 1)) := by
      have hsum : (((2 * L - 1 : ℕ) : ZMod (boxFull4D L 1))) + 1 = 0 := by
        have h1 : (((2 * L - 1 : ℕ) : ZMod (boxFull4D L 1))) + 1 =
            (((2 * L - 1 + 1 : ℕ) : ZMod (boxFull4D L 1))) := by push_cast; rfl
        rw [h1, show 2 * L - 1 + 1 = boxFull4D L 1 by rw [hb1]; omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum |>.symm
    have hval_m1 : ((0 : ZMod (boxFull4D L 1)) - 1).val = 2 * L - 1 := by
      rw [zero_sub, hm1_eq, ZMod.val_natCast_of_lt (by rw [hb1]; omega)]
    rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, ← Real.cos_two_pi,
        hval_m1]
    have hcast : ((2 * L - 1 : ℕ) : ℝ) = 2 * (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have harg : Real.pi * ((2 * L - 1 : ℕ) : ℝ) / (L : ℝ) =
        2 * Real.pi - Real.pi / (L : ℝ) := by
      rw [hcast, mul_sub, sub_div,
          show Real.pi * (2 * (L : ℝ)) = (2 * Real.pi) * (L : ℝ) by ring,
          mul_div_cancel_right₀ (2 * Real.pi) hLR_pos.ne', mul_one]
    rw [harg]
    calc |Real.cos (2 * Real.pi) - Real.cos (2 * Real.pi - Real.pi / (L : ℝ))|
        ≤ |2 * Real.pi - (2 * Real.pi - Real.pi / (L : ℝ))| :=
          Real.abs_cos_sub_cos_le _ _
      _ = Real.pi / (L : ℝ) := by
          rw [show 2 * Real.pi - (2 * Real.pi - Real.pi / (L : ℝ)) =
                Real.pi / (L : ℝ) by ring,
              abs_of_pos (div_pos Real.pi_pos hLR_pos)]
  · have hz_pos : 1 ≤ z.val := by
      refine Nat.pos_of_ne_zero (fun h ↦ hz ?_)
      rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero]
    have : z.val < 2 * L := ZMod.val_lt z
    have hsub_eq : z - 1 = ((z.val - 1 : ℕ) : ZMod (boxFull4D L 1)) := by
      refine (eq_sub_of_add_eq ?_).symm
      calc (((z.val - 1 : ℕ) : ZMod (boxFull4D L 1))) + 1
          = (((z.val - 1 + 1 : ℕ) : ZMod (boxFull4D L 1))) := by push_cast; rfl
        _ = ((z.val : ℕ) : ZMod (boxFull4D L 1)) := by rw [show z.val - 1 + 1 = z.val by omega]
        _ = z := ZMod.natCast_zmod_val z
    have hval_sub : (z - 1).val = z.val - 1 := by
      rw [hsub_eq, ZMod.val_natCast_of_lt (by change z.val - 1 < 2 * L; omega)]
    rw [hval_sub, Nat.cast_sub hz_pos, Nat.cast_one]
    calc |Real.cos (Real.pi * (z.val : ℝ) / (L : ℝ)) -
            Real.cos (Real.pi * ((z.val : ℝ) - 1) / (L : ℝ))|
        ≤ |Real.pi * (z.val : ℝ) / (L : ℝ) -
            Real.pi * ((z.val : ℝ) - 1) / (L : ℝ)| := Real.abs_cos_sub_cos_le _ _
      _ = Real.pi / (L : ℝ) := by
          have hdiff : Real.pi * (z.val : ℝ) / (L : ℝ) -
              Real.pi * ((z.val : ℝ) - 1) / (L : ℝ) = Real.pi / (L : ℝ) := by
            field_simp [hLR_pos.ne']; ring
          rw [hdiff, abs_of_pos (div_pos Real.pi_pos hLR_pos)]

/-- **CSH4a (`linearMaxwell_fourierMode_dirichlet_le_inv_sq`):**
    On linear Maxwell link configurations `A : Link4D (boxFull4D L) → ℝ` (`[NeZero L]`):
    1. `transverseFourierMode L` is strictly gauge-invariant under `linearGaugeAdd χ`;
    2. `transverseFourierMode L (transverseTestPotential L) = 1` (unit macroscopic scale);
    3. Summation by parts cancels every `μ ≠ 0` link identically and leaves
       `transverseFourierMode L A = ∑ e, linearMaxwellLinkCoeff L e * A e`, so changing a
       single link `e` shifts the mode by `linearMaxwellLinkCoeff L e * (v - A e)`;
    4. Summing the squared single-link slopes gives
       `∑ e, (linearMaxwellLinkCoeff L e)^2 ≤ 16 * π^2 / L^2` (`O(1 / L^2)` photon
       hydrodynamic relaxation, in sharp contrast to `O(1)` non-abelian disorder). -/
theorem linearMaxwell_fourierMode_dirichlet_le_inv_sq (L : ℕ) [NeZero L] :
    (∀ (χ : Site4D (boxFull4D L) → ℝ) (A : Link4D (boxFull4D L) → ℝ),
      transverseFourierMode L (linearGaugeAdd χ A) = transverseFourierMode L A) ∧
    transverseFourierMode L (transverseTestPotential L) = 1 ∧
    (∀ A : Link4D (boxFull4D L) → ℝ,
      transverseFourierMode L A =
        ∑ e : Link4D (boxFull4D L), linearMaxwellLinkCoeff L e * A e) ∧
    (∀ (A : Link4D (boxFull4D L) → ℝ) (e : Link4D (boxFull4D L)) (v : ℝ),
      transverseFourierMode L (Function.update A e v) - transverseFourierMode L A =
        linearMaxwellLinkCoeff L e * (v - A e)) ∧
    ∑ e : Link4D (boxFull4D L), (linearMaxwellLinkCoeff L e) ^ 2 ≤
      16 * Real.pi ^ 2 / (L : ℝ) ^ 2 := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hLR_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hgi : ∀ (χ : Site4D (boxFull4D L) → ℝ) (A : Link4D (boxFull4D L) → ℝ),
      transverseFourierMode L (linearGaugeAdd χ A) = transverseFourierMode L A := by
    intro χ A
    unfold transverseFourierMode
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (transverseCosWeight L (x 1) * ·) ?_
    unfold linearPlaqCurl01 linearGaugeAdd
    have hcomm := shiftSite4D_comm x (by decide : (0 : Fin 4) ≠ 1)
    rw [hcomm]
    ring
  have hsbp : ∀ A : Link4D (boxFull4D L) → ℝ,
      transverseFourierMode L A =
        ∑ e : Link4D (boxFull4D L), linearMaxwellLinkCoeff L e * A e := by
    intro A
    unfold transverseFourierMode
    have hexp :
        (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * linearPlaqCurl01 A x) =
          (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (x, 0)) +
          (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (shiftSite4D x 0, 1)) -
          (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (shiftSite4D x 1, 0)) -
          (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (x, 1)) := by
      simp_rw [linearPlaqCurl01, mul_sub, mul_add]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hS2 :
        (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (shiftSite4D x 0, 1)) =
          ∑ y : Site4D (boxFull4D L), transverseCosWeight L (y 1) * A (y, 1) := by
      rw [← Equiv.sum_comp (siteShiftEquiv (boxFull4D L) 0).symm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : (siteShiftEquiv (boxFull4D L) 0).symm y 1 = y 1 := by
        change Function.update y 0 (y 0 - 1) 1 = y 1
        exact Function.update_of_ne (by decide) _ _
      have h2 : shiftSite4D ((siteShiftEquiv (boxFull4D L) 0).symm y) 0 = y :=
        (siteShiftEquiv (boxFull4D L) 0).apply_symm_apply y
      rw [h1, h2]
    have hS3 :
        (∑ x : Site4D (boxFull4D L), transverseCosWeight L (x 1) * A (shiftSite4D x 1, 0)) =
          ∑ y : Site4D (boxFull4D L),
            transverseCosWeight L (y 1 - 1) * A (y, 0) := by
      rw [← Equiv.sum_comp (siteShiftEquiv (boxFull4D L) 1).symm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : (siteShiftEquiv (boxFull4D L) 1).symm y 1 = y 1 - 1 := by
        change Function.update y 1 (y 1 - 1) 1 = y 1 - 1
        rw [Function.update_self]
      have h2 : shiftSite4D ((siteShiftEquiv (boxFull4D L) 1).symm y) 1 = y :=
        (siteShiftEquiv (boxFull4D L) 1).apply_symm_apply y
      rw [h1, h2]
    have hsub_s : ∀ a b c : ℝ, a + b - c - b = a - c := fun _ _ _ ↦ by ring
    rw [hexp, hS2, hS3, hsub_s, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fin.sum_univ_four]
    unfold linearMaxwellLinkCoeff
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, add_zero]
    ring
  have hupd : ∀ (A : Link4D (boxFull4D L) → ℝ) (e : Link4D (boxFull4D L)) (v : ℝ),
      transverseFourierMode L (Function.update A e v) - transverseFourierMode L A =
        linearMaxwellLinkCoeff L e * (v - A e) := by
    intro A e v
    rw [hsbp, hsbp, ← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · rw [Function.update_self, ← mul_sub]
    · intro e' _ hne; rw [Function.update_of_ne hne, sub_self]
    · intro h; exact absurd (Finset.mem_univ e) h
  have htest : transverseFourierMode L (transverseTestPotential L) = 1 := by
    rw [hsbp, Fintype.sum_prod_type]
    have hmu : ∀ y : Site4D (boxFull4D L),
        (∑ μ : Fin 4, linearMaxwellLinkCoeff L (y, μ) * transverseTestPotential L (y, μ)) =
          if 1 ≤ (y 1).val ∧ (y 1).val ≤ L then
            -((16 * (L : ℝ) ^ 3)⁻¹ *
              (transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1)))
          else 0 := by
      intro y
      rw [Fin.sum_univ_four]
      unfold linearMaxwellLinkCoeff transverseTestPotential
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, true_and, false_and, mul_zero,
        add_zero]
      split_ifs
      · have hinv :
            ((L : ℝ) ^ 2)⁻¹ * -(16 * (L : ℝ))⁻¹ = -((16 * (L : ℝ) ^ 3)⁻¹) := by
          rw [mul_neg, neg_inj, ← mul_inv]
          exact congrArg Inv.inv (by ring)
        calc ((L : ℝ) ^ 2)⁻¹ *
              (transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1)) *
              -(16 * (L : ℝ))⁻¹
            = (((L : ℝ) ^ 2)⁻¹ * -(16 * (L : ℝ))⁻¹) *
              (transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1)) := by ring
          _ = -((16 * (L : ℝ) ^ 3)⁻¹ *
              (transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1))) := by
              rw [hinv, neg_mul]
      · exact mul_zero _
    simp_rw [hmu]
    let splitEquiv : Site4D (boxFull4D L) ≃
        ZMod (boxFull4D L 1) ×
          (ZMod (boxFull4D L 0) × ZMod (boxFull4D L 2) × ZMod (boxFull4D L 3)) :=
      { toFun := fun y ↦ (y 1, (y 0, y 2, y 3))
        invFun := fun p μ ↦ match μ with
          | 0 => p.2.1
          | 1 => p.1
          | 2 => p.2.2.1
          | 3 => p.2.2.2
        left_inv := fun y ↦ by funext μ; fin_cases μ <;> rfl
        right_inv := fun p ↦ by rcases p with ⟨a, b, c, d⟩; rfl }
    have hsymm1 : ∀ (z : ZMod (boxFull4D L 1))
        (q : ZMod (boxFull4D L 0) × ZMod (boxFull4D L 2) × ZMod (boxFull4D L 3)),
        splitEquiv.symm (z, q) 1 = z := fun _ _ ↦ rfl
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hsymm1]
    have hb1 : boxFull4D L 1 = 2 * L := rfl
    have h1d :
        (∑ z : ZMod (boxFull4D L 1),
            if 1 ≤ z.val ∧ z.val ≤ L then
              -((16 * (L : ℝ) ^ 3)⁻¹ *
                (transverseCosWeight L z - transverseCosWeight L (z - 1)))
            else 0) = (8 * (L : ℝ) ^ 3)⁻¹ := by
      let imgf : Fin L → ZMod (boxFull4D L 1) :=
        fun k ↦ ((k.val + 1 : ℕ) : ZMod (boxFull4D L 1))
      have hinj : Function.Injective imgf := by
        intro a b h
        have hva : (imgf a).val = a.val + 1 :=
          ZMod.val_natCast_of_lt (by rw [hb1]; have := a.isLt; omega)
        have hvb : (imgf b).val = b.val + 1 :=
          ZMod.val_natCast_of_lt (by rw [hb1]; have := b.isLt; omega)
        have := congrArg ZMod.val h
        exact Fin.ext (by omega)
      have hfilt :
          (Finset.univ.filter fun z : ZMod (boxFull4D L 1) ↦ 1 ≤ z.val ∧ z.val ≤ L) =
            Finset.univ.map ⟨imgf, hinj⟩ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨⟨z.val - 1, by omega⟩, ?_⟩
          dsimp only [imgf]
          rw [show z.val - 1 + 1 = z.val by omega, ZMod.natCast_zmod_val]
        · rintro ⟨k, rfl⟩
          have hv : (imgf k).val = k.val + 1 :=
            ZMod.val_natCast_of_lt (by rw [hb1]; have := k.isLt; omega)
          rw [hv]
          exact ⟨by omega, by have := k.isLt; omega⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_map]
      have hterm_k : ∀ k : Fin L,
          transverseCosWeight L (imgf k) - transverseCosWeight L (imgf k - 1) =
            Real.cos (Real.pi * (((k.val + 1 : ℕ) : ℝ)) / (L : ℝ)) -
              Real.cos (Real.pi * (k.val : ℝ) / (L : ℝ)) := by
        intro k
        unfold transverseCosWeight
        have hv1 : (imgf k).val = k.val + 1 :=
          ZMod.val_natCast_of_lt (by rw [hb1]; have := k.isLt; omega)
        have hsub : imgf k - 1 = ((k.val : ℕ) : ZMod (boxFull4D L 1)) := by
          dsimp only [imgf]
          push_cast
          ring
        have hv0 : (imgf k - 1).val = k.val := by
          rw [hsub, ZMod.val_natCast_of_lt (by rw [hb1]; have := k.isLt; omega)]
        rw [hv1, hv0]
      simp_rw [Function.Embedding.coeFn_mk, hterm_k, ← neg_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun n : ℕ ↦ Real.cos (Real.pi * (((n + 1 : ℕ) : ℝ)) / (L : ℝ)) -
              Real.cos (Real.pi * (n : ℝ) / (L : ℝ))) L,
          Finset.sum_range_sub (fun n : ℕ ↦ Real.cos (Real.pi * (n : ℝ) / (L : ℝ))) L]
      have htop : Real.pi * (L : ℝ) / (L : ℝ) = Real.pi :=
        mul_div_cancel_right₀ Real.pi hLR_pos.ne'
      rw [htop, Nat.cast_zero, mul_zero, zero_div, Real.cos_pi, Real.cos_zero]
      apply mul_right_cancel₀ (by positivity : (16 * (L : ℝ) ^ 3) ≠ 0)
      calc (-((16 * (L : ℝ) ^ 3)⁻¹) * (-1 - 1)) * (16 * (L : ℝ) ^ 3)
          = 2 * ((16 * (L : ℝ) ^ 3)⁻¹ * (16 * (L : ℝ) ^ 3)) := by ring
        _ = 2 * 1 := by rw [inv_mul_cancel₀ (by positivity)]
        _ = 2 * ((8 * (L : ℝ) ^ 3)⁻¹ * (8 * (L : ℝ) ^ 3)) := by
            rw [inv_mul_cancel₀ (by positivity)]
        _ = (8 * (L : ℝ) ^ 3)⁻¹ * (16 * (L : ℝ) ^ 3) := by ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1d]
    have hcard3 : Fintype.card
        (ZMod (boxFull4D L 0) × ZMod (boxFull4D L 2) × ZMod (boxFull4D L 3)) =
        (2 * L) * ((2 * L) * (2 * L)) := by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
      rfl
    rw [hcard3]
    push_cast
    have hprod :
        (2 * (L : ℝ)) * ((2 * (L : ℝ)) * (2 * (L : ℝ))) = 8 * (L : ℝ) ^ 3 := by
      ring
    rw [hprod, mul_inv_cancel₀ (by positivity)]
  have hdir_le :
      ∑ e : Link4D (boxFull4D L), (linearMaxwellLinkCoeff L e) ^ 2 ≤
        16 * Real.pi ^ 2 / (L : ℝ) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hsite : ∀ y : Site4D (boxFull4D L),
        (∑ μ : Fin 4, (linearMaxwellLinkCoeff L (y, μ)) ^ 2) ≤
          (Real.pi / (L : ℝ) ^ 3) ^ 2 := by
      intro y
      rw [Fin.sum_univ_four]
      unfold linearMaxwellLinkCoeff
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, sq]
      simp only [mul_zero, add_zero]
      have habs : |((L : ℝ) ^ 2)⁻¹ *
          (transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1))| ≤
            Real.pi / (L : ℝ) ^ 3 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hLR_pos 2))]
        calc ((L : ℝ) ^ 2)⁻¹ *
              |transverseCosWeight L (y 1) - transverseCosWeight L (y 1 - 1)|
            ≤ ((L : ℝ) ^ 2)⁻¹ * (Real.pi / (L : ℝ)) :=
              mul_le_mul_of_nonneg_left (abs_transverseCosWeight_diff_le L (y 1))
                (inv_nonneg.mpr (pow_nonneg hLR_pos.le 2))
          _ = Real.pi / (L : ℝ) ^ 3 := by field_simp [hLR_pos.ne']
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      simpa [sq] using hsq
    calc ∑ y : Site4D (boxFull4D L), ∑ μ : Fin 4, (linearMaxwellLinkCoeff L (y, μ)) ^ 2
        ≤ ∑ _y : Site4D (boxFull4D L), (Real.pi / (L : ℝ) ^ 3) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ hsite y
      _ = ((Fintype.card (Site4D (boxFull4D L)) : ℕ) : ℝ) *
            (Real.pi / (L : ℝ) ^ 3) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 16 * Real.pi ^ 2 / (L : ℝ) ^ 2 := by
          have hcard : Fintype.card (Site4D (boxFull4D L)) =
              ((2 * L) * (2 * L)) * (2 * L) * (2 * L) := by
            rw [Fintype.card_pi, Fin.prod_univ_four,
                ZMod.card, ZMod.card, ZMod.card, ZMod.card]
            rfl
          rw [hcard]
          push_cast
          have hden : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hLR_pos.ne'
          rw [div_pow, ← mul_div_assoc]
          rw [div_eq_div_iff (pow_ne_zero 2 hden) (pow_ne_zero 2 hLR_pos.ne')]
          ring
  exact ⟨hgi, htest, hsbp, hupd, hdir_le⟩

/-! ### Row CSH4a (continued): Compact `Circle` (`U(1)`, Foil `F1`) cylinder sheet vs simple Lie -/

/-- Explicit site constructor `(t, y₁, y₂, y₃)` on `Site4D N`. -/
def cylSite {N : Fin 4 → ℕ} (t : ZMod (N 0)) (y₁ : ZMod (N 1))
    (y₂ : ZMod (N 2)) (y₃ : ZMod (N 3)) : Site4D N :=
  fun μ ↦ match μ with
    | 0 => t
    | 1 => y₁
    | 2 => y₂
    | 3 => y₃

/-- Elementary `(0, 1)`-plaquette anchored at `cylSite t y₁ y₂ y₃`. -/
def cylPlaq01 {N : Fin 4 → ℕ} (t : ZMod (N 0)) (y₁ : ZMod (N 1))
    (y₂ : ZMod (N 2)) (y₃ : ZMod (N 3)) : Plaquette4D N :=
  (cylSite t y₁ y₂ y₃, ⟨(0, 1), by decide⟩)

/-- Temporal Polyakov loop `∏_{t : ZMod (N 0)} U((t, y₁, y₂, y₃), 0)` on `Circle`. -/
def polyakovLoop0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → Circle)
    (y₁ : ZMod (N 1)) (y₂ : ZMod (N 2)) (y₃ : ZMod (N 3)) : Circle :=
  ∏ t : ZMod (N 0), U (cylSite t y₁ y₂ y₃, 0)

/-- Gauge-invariant `N 0 × R` `(0, 1)`-plaquette cylinder sheet on `Circle`. -/
def circleCylinderSheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → Circle)
    (y₁ : ZMod (N 1)) (y₂ : ZMod (N 2)) (y₃ : ZMod (N 3)) (R : ℕ) : Circle :=
  ∏ j ∈ Finset.range R, ∏ t : ZMod (N 0),
    plaquetteHolonomy4D U (cylPlaq01 t (y₁ + (j : ZMod (N 1))) y₂ y₃)

/-- **CSH4a (`circle_cylinderSheet_interior_osc_zero`):**
    On compact abelian `Circle` (`U(1)`, Foil `F1`):
    1. `circleCylinderSheet` is gauge-invariant under all `gaugeTransform4D g`;
    2. Multiplicative abelian cancellation telescopes the `N 0 × R` plaquette sheet to the
       boundary Polyakov-loop ratio `polyakovLoop0 U y₁ * (polyakovLoop0 U (y₁ + R))⁻¹`;
    3. Every spatial link (`e.2 ≠ 0`) and every interior temporal link off `{y₁, y₁ + R}`
       has **zero** single-link oscillation (`f(update U e x) = f U`), so
       `Measure.condExp μ W e f = f` identically at **every** positive weight `W` (and in
       particular at every coupling `β`, deconfining compact `U(1)` at weak coupling). -/
theorem circle_cylinderSheet_interior_osc_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (y₁ : ZMod (N 1)) (y₂ : ZMod (N 2)) (y₃ : ZMod (N 3)) (R : ℕ) :
    (∀ (g : Site4D N → Circle) (U : Link4D N → Circle),
      circleCylinderSheet (gaugeTransform4D g U) y₁ y₂ y₃ R =
        circleCylinderSheet U y₁ y₂ y₃ R) ∧
    (∀ U : Link4D N → Circle,
      circleCylinderSheet U y₁ y₂ y₃ R =
        polyakovLoop0 U y₁ y₂ y₃ *
          (polyakovLoop0 U (y₁ + (R : ZMod (N 1))) y₂ y₃)⁻¹) ∧
    (∀ (Φ : Circle → ℝ) (e : Link4D N),
      (e.2 ≠ 0 ∨ ¬ ((e.1 1 = y₁ ∨ e.1 1 = y₁ + (R : ZMod (N 1))) ∧
          e.1 2 = y₂ ∧ e.1 3 = y₃)) →
        (∀ (U : Link4D N → Circle) (x : Circle),
          Φ (circleCylinderSheet (Function.update U e x) y₁ y₂ y₃ R) =
            Φ (circleCylinderSheet U y₁ y₂ y₃ R)) ∧
        ∀ (μ : MeasureTheory.Measure Circle) [IsProbabilityMeasure μ]
          {W : (Link4D N → Circle) → ℝ} {m M : ℝ},
          Measure.Weight W m M →
            Measure.condExp μ W e (fun U ↦ Φ (circleCylinderSheet U y₁ y₂ y₃ R)) =
              fun U ↦ Φ (circleCylinderSheet U y₁ y₂ y₃ R)) := by
  have hgi : ∀ (g : Site4D N → Circle) (U : Link4D N → Circle),
      circleCylinderSheet (gaugeTransform4D g U) y₁ y₂ y₃ R =
        circleCylinderSheet U y₁ y₂ y₃ R := by
    intro g U
    unfold circleCylinderSheet
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
    rw [plaquetteHolonomy4D_gaugeTransform, mul_right_comm, mul_inv_cancel, one_mul]
  have hcol : ∀ (U : Link4D N → Circle) (z₁ : ZMod (N 1)),
      (∏ t : ZMod (N 0), plaquetteHolonomy4D U (cylPlaq01 t z₁ y₂ y₃)) =
        polyakovLoop0 U z₁ y₂ y₃ * (polyakovLoop0 U (z₁ + 1) y₂ y₃)⁻¹ := by
    intro U z₁
    have hsh0 : ∀ t : ZMod (N 0),
        shiftSite4D (cylSite t z₁ y₂ y₃) 0 = cylSite (t + 1) z₁ y₂ y₃ := by
      intro t; funext μ; fin_cases μ <;> simp [cylSite, shiftSite4D]
    have hsh1 : ∀ t : ZMod (N 0),
        shiftSite4D (cylSite t z₁ y₂ y₃) 1 = cylSite t (z₁ + 1) y₂ y₃ := by
      intro t; funext μ; fin_cases μ <;> simp [cylSite, shiftSite4D]
    have hplaq : ∀ t : ZMod (N 0),
        plaquetteHolonomy4D U (cylPlaq01 t z₁ y₂ y₃) =
          (U (cylSite t z₁ y₂ y₃, 0) * (U (cylSite t (z₁ + 1) y₂ y₃, 0))⁻¹) *
            (U (cylSite (t + 1) z₁ y₂ y₃, 1) * (U (cylSite t z₁ y₂ y₃, 1))⁻¹) := by
      intro t
      unfold plaquetteHolonomy4D cylPlaq01
      dsimp only
      rw [hsh0 t, hsh1 t]
      simp [mul_assoc, mul_comm, mul_left_comm]
    simp_rw [hplaq]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    have hshift_t :
        (∏ t : ZMod (N 0), U (cylSite (t + 1) z₁ y₂ y₃, 1)) =
           ∏ t : ZMod (N 0), U (cylSite t z₁ y₂ y₃, 1) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod (N 0)))
        (fun t ↦ U (cylSite t z₁ y₂ y₃, 1))
    rw [hshift_t, mul_inv_cancel, mul_one]
    rfl
  have htele_gen : ∀ (n : ℕ) (U : Link4D N → Circle),
      circleCylinderSheet U y₁ y₂ y₃ n =
        polyakovLoop0 U y₁ y₂ y₃ *
          (polyakovLoop0 U (y₁ + (n : ZMod (N 1))) y₂ y₃)⁻¹ := by
    intro n U
    induction n with
    | zero =>
      unfold circleCylinderSheet
      simp
    | succ r ih =>
      unfold circleCylinderSheet at ih ⊢
      rw [Finset.prod_range_succ, ih, hcol U (y₁ + (r : ZMod (N 1)))]
      have hcast : y₁ + ((r + 1 : ℕ) : ZMod (N 1)) = y₁ + (r : ZMod (N 1)) + 1 := by
        push_cast; ring
      rw [hcast]
      set a := polyakovLoop0 U y₁ y₂ y₃
      set b := polyakovLoop0 U (y₁ + (r : ZMod (N 1))) y₂ y₃
      set c := polyakovLoop0 U (y₁ + (r : ZMod (N 1)) + 1) y₂ y₃
      calc (a * b⁻¹) * (b * c⁻¹) = a * (b⁻¹ * b) * c⁻¹ := by
            simp [mul_assoc]
        _ = a * c⁻¹ := by rw [inv_mul_cancel, mul_one]
  have htele : ∀ U : Link4D N → Circle,
      circleCylinderSheet U y₁ y₂ y₃ R =
        polyakovLoop0 U y₁ y₂ y₃ *
          (polyakovLoop0 U (y₁ + (R : ZMod (N 1))) y₂ y₃)⁻¹ := htele_gen R
  refine ⟨hgi, htele, ?_⟩
  intro Φ e he
  have hpoly_inv : ∀ (z₁ : ZMod (N 1)),
      (e.2 ≠ 0 ∨ ¬ (e.1 1 = z₁ ∧ e.1 2 = y₂ ∧ e.1 3 = y₃)) →
        ∀ (U : Link4D N → Circle) (x : Circle),
          polyakovLoop0 (Function.update U e x) z₁ y₂ y₃ =
            polyakovLoop0 U z₁ y₂ y₃ := by
    intro z₁ hz U x
    unfold polyakovLoop0
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hne : (cylSite t z₁ y₂ y₃, (0 : Fin 4)) ≠ e := by
      intro heq
      have hsite := congrArg Prod.fst heq
      have hdir := congrArg Prod.snd heq
      rcases hz with h2 | hnot
      · exact h2 hdir.symm
      · apply hnot
        refine ⟨?_, ?_, ?_⟩
        · exact (congrFun hsite 1).symm
        · exact (congrFun hsite 2).symm
        · exact (congrFun hsite 3).symm
    exact Function.update_of_ne hne x U
  have hupd_inv : ∀ (U : Link4D N → Circle) (x : Circle),
      Φ (circleCylinderSheet (Function.update U e x) y₁ y₂ y₃ R) =
        Φ (circleCylinderSheet U y₁ y₂ y₃ R) := by
    intro U x
    congr 1
    rw [htele, htele]
    have hz0 : e.2 ≠ 0 ∨ ¬ (e.1 1 = y₁ ∧ e.1 2 = y₂ ∧ e.1 3 = y₃) := by
      rcases he with h2 | hnot
      · exact Or.inl h2
      · exact Or.inr fun ⟨h1, h2, h3⟩ ↦ hnot ⟨Or.inl h1, h2, h3⟩
    have hzR : e.2 ≠ 0 ∨
        ¬ (e.1 1 = y₁ + (R : ZMod (N 1)) ∧ e.1 2 = y₂ ∧ e.1 3 = y₃) := by
      rcases he with h2 | hnot
      · exact Or.inl h2
      · exact Or.inr fun ⟨h1, h2, h3⟩ ↦ hnot ⟨Or.inr h1, h2, h3⟩
    rw [hpoly_inv y₁ hz0 U x, hpoly_inv (y₁ + (R : ZMod (N 1))) hzR U x]
  refine ⟨hupd_inv, fun μ _ {W} {m M} hW ↦ funext fun U ↦ ?_⟩
  unfold Measure.condExp
  have hpt : (fun x ↦ Measure.cond μ W e U x *
      Φ (circleCylinderSheet (Function.update U e x) y₁ y₂ y₃ R)) =
        fun x ↦ Measure.cond μ W e U x * Φ (circleCylinderSheet U y₁ y₂ y₃ R) := by
    funext x; rw [hupd_inv U x]
  rw [hpt, MeasureTheory.integral_mul_const, Measure.cond_integral (μ := μ) hW e U, one_mul]

/-- **CSH4a (`simpleLie_continuous_circleHom_eq_one`):**
    On EVERY compact connected simple Lie group `(G, L)`:
    1. `0 < killingRatio L` (non-abelian Killing curvature);
    2. Every continuous homomorphism `φ : G →* Circle` is identically `1` (`φ = 1`),
       excluding all abelian `U(1)` characters that telescope interior plaquette sheets. -/
theorem simpleLie_continuous_circleHom_eq_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (φ : G →* Circle) (hcont : Continuous φ) :
    0 < killingRatio L ∧ φ = 1 := by
  refine ⟨killingRatio_pos L, ?_⟩
  have hclosed : IsClosed (φ.ker : Set G) := by
    change IsClosed (φ ⁻¹' {(1 : Circle)})
    exact isClosed_singleton.preimage hcont
  rcases L.hClosedNormal_dichotomy φ.ker φ.normal_ker hclosed with htop | hsub
  · exact MonoidHom.ext fun g ↦ MonoidHom.mem_ker.mp (by rw [htop]; trivial)
  · exfalso
    classical
    apply L.carrier.not_mul_comm
    intro g₀ x
    let κ : G → G := fun y ↦ g₀ * y * g₀⁻¹ * y⁻¹
    have hκ_cont : Continuous κ :=
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv)
    have hκ_center : ∀ y : G, κ y ∈ Subgroup.center G := by
      intro y
      apply hsub
      rw [MonoidHom.mem_ker]
      dsimp only [κ]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          mul_right_comm (φ g₀) (φ y) (φ g₀)⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
    let F_cen : Finset G := L.hCenter_finite.toFinset
    have hκ_mem_F : ∀ y : G, κ y ∈ F_cen :=
      fun y ↦ L.hCenter_finite.mem_toFinset.mpr (hκ_center y)
    let U_open : Set G := (κ ⁻¹' ((F_cen.erase 1 : Finset G) : Set G))ᶜ
    let V_open : Set G := (κ ⁻¹' {(1 : G)})ᶜ
    have hU_open : IsOpen U_open :=
      isOpen_compl_iff.mpr (((F_cen.erase 1).finite_toSet.isClosed).preimage hκ_cont)
    have hV_open : IsOpen V_open :=
      isOpen_compl_iff.mpr (isClosed_singleton.preimage hκ_cont)
    have : ConnectedSpace G := L.connected
    have hpre : IsPreconnected (Set.univ : Set G) := isPreconnected_univ
    have hκ1 : κ 1 = 1 := by dsimp only [κ]; group
    have h1_mem_U : (1 : G) ∈ Set.univ ∩ U_open := by
      refine ⟨Set.mem_univ _, ?_⟩
      change κ 1 ∉ ((F_cen.erase 1 : Finset G) : Set G)
      rw [hκ1]
      simp
    have hκx : κ x = 1 := by
      by_contra hne
      have hx_mem_V : x ∈ Set.univ ∩ V_open := ⟨Set.mem_univ _, hne⟩
      have hcov : (Set.univ : Set G) ⊆ U_open ∪ V_open := by
        intro y _
        by_cases hy : κ y = 1
        · left
          change κ y ∉ ((F_cen.erase 1 : Finset G) : Set G)
          rw [hy]
          simp
        · right
          exact hy
      obtain ⟨z, _, hzU, hzV⟩ :=
        hpre U_open V_open hU_open hV_open hcov ⟨1, h1_mem_U⟩ ⟨x, hx_mem_V⟩
      have hz_mem : κ z ∈ F_cen.erase 1 := Finset.mem_erase.mpr ⟨hzV, hκ_mem_F z⟩
      exact hzU hz_mem
    dsimp only [κ] at hκx
    calc g₀ * x = (g₀ * x * g₀⁻¹ * x⁻¹) * (x * g₀) := by group
      _ = 1 * (x * g₀) := by rw [hκx]
      _ = x * g₀ := one_mul _

/-! ### Row CSH4b: `SO(3)` label guard & chiral `Spin(4k)` cocycles vs `[SimplyConnectedSpace G]` -/

/-- **CSH4b (`so3_and_chiral_cocycle_vs_simplyConnected_faithful`):**
    Two-sided separation between the quotient / chiral falsifiers and the simply connected
    faithful target:
    1. **`SO(3)` relabelled quotient (`QuotientDatumLabelGuard4D`):** `so3Relabelled` has
       `pi1Order = 1` while `so3IsCompactConnectedSimpleLieGroup` has `pi1Order = 2`, yet
       both induce identical `swapDefect4D` at every `(β, M)`;
    2. **Chiral `Spin(4k)` (`2 ≤ k`):** no subspace-irreducible unitary representation of
       `Spin4kGroup k` is injective (`spin4k_no_faithful_irred_rep`), whereas the reducible
       Dirac spinor representation `spin4kDiracFaithfulCarrier k hk` is faithful;
    3. **Periodic torus `ℤ_2` cocycles vs open-slab `u = 0` cut:** `TorusH2 N_box (ZMod 2)`
       carries `64` distinct flat cocycle classes (`torus4D_H2_card_zmod_two`), whereas the
       open box `BoxH2 N_box (ZMod 2)` is `Subsingleton` (`box_H2_subsingleton`);
    4. **Simply connected faithful ground (`[SimplyConnectedSpace G]` + `F`):** every closed
       loop in `G` is null-homotopic, `0 < killingRatio L`, `F.wilsonPlaq g = d ↔ g = 1`
       globally on `G`, and `dobrushinCarrierClass` is `ColdAt` side `13728`. -/
theorem so3_and_chiral_cocycle_vs_simplyConnected_faithful
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {k : ℕ} (hk : 2 ≤ k)
    (N_box : Fin 4 → ℕ) [∀ μ, NeZero (N_box μ)] :
    (so3Relabelled.quotientDatum.pi1Order = 1 ∧
      so3IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 2 ∧
      ∀ (β : ℝ) (M : ℕ),
        swapDefect4D (SONGroup 3) so3Relabelled.carrier.wilsonPlaq β M =
          swapDefect4D (SONGroup 3)
            so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β M) ∧
    ((∀ {d_irr : ℕ} (R : ContUnitaryRep (Spin4kGroup k) d_irr),
        IsSubspaceIrreducible R → ¬ Function.Injective R.ρ) ∧
      Nonempty (FaithfulGaugeCarrier (Spin4kGroup k) (2 ^ (2 * k)))) ∧
    (Nat.card (TorusH2 N_box (ZMod 2)) = 64 ∧
      Subsingleton (BoxH2 N_box (ZMod 2))) ∧
    ((∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
      0 < killingRatio L ∧
      (∀ g : G, F.wilsonPlaq g = (d : ℝ) ↔ g = 1) ∧
      ColdAt G (dobrushinCarrierClass G (continuous_charPlaq G F.rep) d) 13728) := by
  have hgsc := simplyConnected_lie_and_dobrushin_ground G L F
  exact ⟨⟨so3Relabelled_pi1Order, so3_library_pi1Order, so3Relabelled_swapDefect4D⟩,
    ⟨fun R hirr ↦ spin4k_no_faithful_irred_rep k hk R hirr,
      ⟨spin4kDiracFaithfulCarrier k hk⟩⟩,
    ⟨torus4D_H2_card_zmod_two N_box, box_H2_subsingleton N_box (ZMod 2)⟩,
    ⟨hgsc.1, hgsc.2.1, hgsc.2.2.2.2.2.2.1, hgsc.2.2.2.2.2.2.2⟩⟩

/-! ### Row CSH5: UV-exit `blockAlong` + `CSH1`–`CSH2` weld into Form B & `UnboundedCold` -/

/-- **CSH5 (`faithfulFormB_of_uvExit_cutMidSlab_heatBath_gap`):**
    Welds `GradedBridgeReduction4D.theoryDefect_blockAlong` (`GB8`),
    `GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule_subseq_asymptotics`,
    and `CSH1`–`CSH2` (`swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap`):
    if at one coarse side `M₀ ≥ 6` each UV rung `m` blocks (`(as m).length = m`) to a coarse
    defect dominated by `swapDefect4D G F.wilsonPlaq (β_exit m) M₀` whose `cutMidSlabBoltzmann4D`
    gauge-invariant heat-bath gap satisfies the sublinear `CSH2` threshold at `(β_exit m, M₀)`,
    then every rung of `faithfulTwoLoopBetaSchedule F β_cross δβ` is cold (`≤ 1 / 80` on
    `dyadicConfBase M₀ m`) and `UnboundedCold (swapDefect4D G F.wilsonPlaq)` holds. -/
theorem faithfulFormB_of_uvExit_cutMidSlab_heatBath_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 6 ≤ M₀)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (as : ℕ → List ℝ) (has_len : ∀ m : ℕ, (as m).length = m)
    (β_exit γ_exit : ℕ → ℝ)
    (hβ_exit_nn : ∀ m : ℕ, 0 ≤ β_exit m)
    (hγ_exit_nn : ∀ m : ℕ, 0 ≤ γ_exit m)
    (hblock_le : ∀ m : ℕ,
      theoryDefect G
        (blockAlong G (continuous_charPlaq G F.rep) (as m)
          (wilsonTheory G (continuous_charPlaq G F.rep)
            (faithfulTwoLoopBetaSchedule F β_cross δβ m))) M₀ ≤
        swapDefect4D G F.wilsonPlaq (β_exit m) M₀)
    (hlen_exit : ∀ m : ℕ,
      16000 * Real.log (Real.exp 1 + (d : ℝ) * β_exit m * (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_exit : ∀ m : ℕ,
      30000 * Real.log (Real.exp 1 + (d : ℝ) * β_exit m * (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤
        γ_exit m)
    (hpoinc_half : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ_exit m * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f)
    (hpoinc_full : ∀ (m : ℕ), ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
          γ_exit m * gibbsVar (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f ≤
            heatBathDirichlet (probHaar G)
              (cutMidSlabBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq (β_exit m) τ u) f) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < killingRatio L ∧
    (∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  have hgsc := simplyConnected_lie_and_dobrushin_ground G L F
  have hM₀_pos : 0 < M₀ := by omega
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F
    (hℓ := zero_lt_one) hM₀_pos hβc hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F β_cross δβ m :=
    hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F β_cross δβ) atTop atTop :=
    hasymp.2.2.1
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs_conj : ∀ h x : G, F.wilsonPlaq (h * x * h⁻¹) = F.wilsonPlaq x :=
    fun h x ↦ charPlaq_conj G F.rep h x
  have hs_bd : ∀ g : G, |F.wilsonPlaq g| ≤ (d : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim G F.rep g
  have hcold_rung : ∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
    intro m
    have hcsh2 : swapDefect4D G F.wilsonPlaq (β_exit m) M₀ ≤ 1 / 80 :=
      swapDefect4D_le_bar_of_cutMidSlab_heatBath_gap hM₀ hs_cont hs_conj hs_bd
        (hβ_exit_nn m) (hγ_exit_nn m) (hlen_exit m) (hgap_exit m)
        (hpoinc_half m) (hpoinc_full m)
    have : NeZero (2 ^ (as m).length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have hside_eq : 2 ^ (as m).length * M₀ = dyadicConfBase M₀ m := by
      rw [has_len m]; rfl
    have hw_eq := theoryDefect_wilsonTheory G hs_cont (hsched_pos m).le
      (2 ^ (as m).length * M₀)
    have hb_eq := theoryDefect_blockAlong G hs_cont (as m)
      (wilsonTheory G hs_cont (faithfulTwoLoopBetaSchedule F β_cross δβ m)) M₀
    change swapDefect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F β_cross δβ m)
      (dyadicConfBase M₀ m) ≤ 1 / 80
    rw [← hside_eq, ← hw_eq, ← hb_eq]
    exact (hblock_le m).trans hcsh2
  refine ⟨hgsc.1, hgsc.2.1, hcold_rung, fun B ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hsched_top.eventually_ge_atTop B).exists
  exact ⟨faithfulTwoLoopBetaSchedule F β_cross δβ m, hm, dyadicConfBase M₀ m,
    dyadicConfBase_pos hM₀_pos m, hcold_rung m⟩


end
end Part3Scope

end Aperanton.CutSlabHeatBathCrossover4D
