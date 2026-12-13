/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D
import Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

/-!
# Far-End Single-Link Orthogonality, Gauge-Invariant Free-Variance Proxy Transfer on
  `ymExpect4D SU2Group`, and All-Radius Tent `ℓ²` Brascamp–Lieb Dipole MGF Bounds
  (`Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D`, `FVBL1`–`FVBL3`)

Staked strictly prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §18
(`2026-12-07 00:28 EST`, `HEAD = ff6f4b44fb`), answering Sections 6 and 8 of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` and
`STDLIB/build/aperanton/exothen2/unify/agy/desk/DIPOLE_VARIANCE_STAKE.md`.

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: Fubini/Haar single-site gauge invariance, Radon–Nikodym `withDensity` lifting of Herbst
and MGF bounds, discrete 4D box `ℓ²` counting, and 1D Hubbard–Stratonovich integration. Zero proof
holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*` imports, and
zero scratch imports.

## What this file proves

1. **`FVBL1` (`gaugeTransform4D_farEndGauge_nonincident`, `weighted_link_orthog_of_farEnd_blind`,
   `ymExpect4D_nonincident_links_cov_zero`):**
   - Compiles the single-link orthogonality lemma noted as argued in `HANDOFF_TO_f0b73852.md` §8
     (line 163) and `DIPOLE_VARIANCE_STAKE.md`: for every compact group `G`, every 4D torus `N`,
     and every link `e` whose endpoints differ (`shiftSite4D e.1 e.2 ≠ e.1`), under any continuous
     `gaugeTransform4D`-invariant weight `w`, any continuous `φ : G → ℝ` and any continuous
     observable `Ψ : (Link4D N → G) → ℝ` invariant under `farEndGauge e` (in particular, any `Ψ`
     reading only links neither starting nor ending at `shiftSite4D e.1 e.2`) satisfy
     `∫ U, w U * (φ (U e) * Ψ U) ∂(linkHaar4D G N) =
       (∫ U, w U * Ψ U ∂(linkHaar4D G N)) * ∫ g, φ g ∂(probHaar G)`,
     which vanishes whenever `∫ g, φ g ∂(probHaar G) = 0`;
   - Deduces at every coupling `β : ℝ` that `ymExpect4D G s β N (fun U ↦ φ (U e₁) * ψ (U e₂)) = 0`
     whenever `∫ φ d(probHaar G) = 0`, `shiftSite4D e₁.1 e₁.2 ≠ e₁.1`, and `e₂` does not touch
     `shiftSite4D e₁.1 e₁.2`.
2. **`FVBL2` (`ymExpect4D_su2_smallField_freeVarianceProxy_of_mgf`,
   `ymExpect4D_su2_smallField_freeVarianceProxy_of_herbst`):**
   - Implements the §6 generalization repair of `SCWB3b` (`Root 834`): restricts to
     `gaugeTransform4D`-invariant continuous observables `X` (respecting `Root 836`'s single-link
     Haar floor) and replaces `L_lip ^ 2 / κ` by a **free variance proxy `σ_sq`**, proving with
     **prefactor `1`** and zero large-field tail hypothesis across all `t : ℝ`:
     `ymExpect4D SU2Group s₀ β N (G_sf.indicator fun U ↦ exp(t * X U)) ≤
       exp((1 / 2) * σ_sq * t ^ 2)`
     both from an extended-measure MGF bound (valid for all `σ_sq : ℝ`, including degenerate
     `σ_sq = 0` at `X = 0` and degenerate `β = 0`) and from an extended-measure Herbst tilt
     inequality with constant `(1 / 2) * σ_sq * s ^ 2` (`0 < σ_sq`, strictly containing `SCWB3b`
     as `σ_sq = L_lip ^ 2 / κ_lsi`).
3. **`FVBL3` (`tentProfile_l2_le_inv_pow4`, `curl_inv_pow6_lt_tent_inv_pow4_above_radius`,
   `ymExpect4D_su2_tentL2_brascampLieb_linear_and_quad_mgf_le`):**
   - Proves unconditionally for all `1 ≤ R` that any 4D tent profile `W_tent : SiteZ4 → ℝ` with
     `|W_tent x| ≤ C_W / (R : ℝ) ^ 4` satisfies
     `∑ x ∈ boxZ4 R, (W_tent x) ^ 2 ≤ (81 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4` and
     `∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2 ≤ (2401 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4`
     (matching the 4D free-field dipole variance order `O(R⁻⁴)` across **all** radii `R ≥ 1`),
     whereas `((R : ℝ)⁻¹) ^ 6 < (1 / 364) * ((R : ℝ)⁻¹) ^ 4` for every `20 ≤ R`;
   - Welds `FVBL2` + `tentProfile_l2_le_inv_pow4` + `SGDC2` (`Root 830`) so any gauge-invariant
     dipole `X` meeting the covariant Brascamp–Lieb variance proxy
     `σ_sq ≤ (∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2) / κ_BL` (`0 < κ_BL_min ≤ κ_BL`) obeys both
     the linear sub-Gaussian collar MGF bound with `c_dip = 2401 * C_W ^ 2 / κ_BL_min` at **every**
     radius `1 ≤ R` and the quadratic Hubbard–Stratonovich MGF bound `≤ 2`.

## What this file does not prove

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- Proving the covariant Brascamp–Lieb variance bound `σ_sq ≤ ‖W_tent‖₂² / (c * β)` unconditionally
  for non-abelian `SU2Group` dipoles on `su2ConvexWilsonBoltzmann4D` (controlling the `O(β * θ)`
  plaquette-angle curvature-connection cross-term noted in `HANDOFF_TO_f0b73852.md` §6) remains
  open; `FVBL2` and `FVBL3` are conditional on the extended-measure MGF or Herbst proxy.
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: `FVBL1` is exact and binds `ymExpect4D`: a
function of one link with Haar mean zero is uncorrelated, at every coupling, with every
continuous function that the gauge change at that link's far endpoint leaves alone (for
example a function of a link that does not touch that endpoint). `FVBL2` and `FVBL3` are
CONDITIONAL: the moment bound of a gauge-invariant dipole on `ymExpect4D` under a moment or
Herbst premise for the convex weight with a free variance proxy. The premise is proved for no
coupling; the bound `σ² ≤ ‖W‖² / (c β)` that would supply it is open.
-/

set_option autoImplicit false

namespace Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D
open Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

noncomputable section

/-!
## Section 1 (`FVBL1`): Far-End Single-Link Factorization & Pairwise Non-Incident Orthogonality
-/

/-- **`FVBL1a` (`gaugeTransform4D_farEndGauge_nonincident`):**
    The single-site gauge change `farEndGauge e h` (supported at `shiftSite4D e.1 e.2`) leaves
    unchanged every link `e'` that neither starts nor ends at `shiftSite4D e.1 e.2`. -/
lemma gaugeTransform4D_farEndGauge_nonincident {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (e : Link4D N) (h : G) (U : Link4D N → G) {e' : Link4D N}
    (h_start : e'.1 ≠ shiftSite4D e.1 e.2)
    (h_end : shiftSite4D e'.1 e'.2 ≠ shiftSite4D e.1 e.2) :
    gaugeTransform4D (farEndGauge e h) U e' = U e' := by
  have h1 : farEndGauge e h e'.1 = 1 := by
    unfold farEndGauge
    rw [Function.update_of_ne h_start]
  have h2 : farEndGauge e h (shiftSite4D e'.1 e'.2) = 1 := by
    unfold farEndGauge
    rw [Function.update_of_ne h_end]
  unfold gaugeTransform4D
  rw [h1, h2, inv_one, one_mul, mul_one]

/-- **`FVBL1b` (`weighted_link_orthog_of_farEnd_blind`):**
    Under any continuous `gaugeTransform4D`-invariant weight `w`, if `e` has distinct endpoints
    (`shiftSite4D e.1 e.2 ≠ e.1`), `φ : G → ℝ` is continuous, and continuous `Ψ` is invariant
    under `gaugeTransform4D (farEndGauge e h)` for all `h : G`, then `φ (U e)` and `Ψ U` factorize
    against `probHaar G`, and their weighted correlation vanishes when `∫ φ d(probHaar G) = 0`. -/
theorem weighted_link_orthog_of_farEnd_blind
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {w : (Link4D N → G) → ℝ} (hw_c : Continuous w)
    (hw : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    {φ : G → ℝ} (hφ : Continuous φ)
    {Ψ : (Link4D N → G) → ℝ} (hΨ_c : Continuous Ψ)
    (hΨ_inv : ∀ (h : G) (U : Link4D N → G),
      Ψ (gaugeTransform4D (farEndGauge e h) U) = Ψ U) :
    ∫ U, w U * (φ (U e) * Ψ U) ∂(linkHaar4D G N) =
      (∫ U, w U * Ψ U ∂(linkHaar4D G N)) * ∫ g, φ g ∂(probHaar G) ∧
    (∫ g, φ g ∂(probHaar G) = 0 →
      ∫ U, w U * (φ (U e) * Ψ U) ∂(linkHaar4D G N) = 0) := by
  have hconst : ∀ h : G,
      ∫ U, (w U * Ψ U) * φ (U e * h) ∂(linkHaar4D G N) =
        ∫ U, (w U * Ψ U) * φ (U e) ∂(linkHaar4D G N) := fun h ↦ by
    set me := (gaugeHomeomorph4D G (N := N) (farEndGauge e h)).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
      measurePreserving_gaugeTransform4D G (N := N) (farEndGauge e h)
    conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    change (w U * Ψ U) * φ (U e * h) =
      (w (gaugeTransform4D (farEndGauge e h) U) *
        Ψ (gaugeTransform4D (farEndGauge e h) U)) *
        φ (gaugeTransform4D (farEndGauge e h) U e)
    rw [hw (farEndGauge e h) U, hΨ_inv h U, gaugeTransform4D_farEndGauge_link hne h U]
  have h1 : ∫ U, (w U * Ψ U) * φ (U e) ∂(linkHaar4D G N) =
      ∫ h, (∫ U, (w U * Ψ U) * φ (U e * h) ∂(linkHaar4D G N)) ∂(probHaar G) := by
    have hfun : (fun h : G ↦ ∫ U, (w U * Ψ U) * φ (U e * h) ∂(linkHaar4D G N)) =
        fun _ ↦ ∫ U, (w U * Ψ U) * φ (U e) ∂(linkHaar4D G N) := funext hconst
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hcont : Continuous
      (Function.uncurry fun (h : G) (U : Link4D N → G) ↦ (w U * Ψ U) * φ (U e * h)) := by
    change Continuous fun p : G × (Link4D N → G) ↦ (w p.2 * Ψ p.2) * φ (p.2 e * p.1)
    exact ((hw_c.mul hΨ_c).comp continuous_snd).mul
      (hφ.comp (((continuous_apply e).comp continuous_snd).mul continuous_fst))
  have hint : Integrable
      (Function.uncurry fun (h : G) (U : Link4D N → G) ↦ (w U * Ψ U) * φ (U e * h))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfact : ∫ U, w U * (φ (U e) * Ψ U) ∂(linkHaar4D G N) =
      (∫ U, w U * Ψ U ∂(linkHaar4D G N)) * ∫ g, φ g ∂(probHaar G) := by
    have hrew : (fun U : Link4D N → G ↦ w U * (φ (U e) * Ψ U)) =
        fun U ↦ (w U * Ψ U) * φ (U e) := funext fun _ ↦ by ring
    rw [hrew, h1, integral_integral_swap hint]
    have h2 : ∀ U : Link4D N → G,
        ∫ h, (w U * Ψ U) * φ (U e * h) ∂(probHaar G) =
          (w U * Ψ U) * ∫ g, φ g ∂(probHaar G) := fun U ↦ by
      rw [integral_const_mul]
      congr 1
      exact integral_mul_left_eq_self (fun g ↦ φ g) (U e)
    rw [funext h2, integral_mul_const]
  exact ⟨hfact, fun h0 ↦ by rw [hfact, h0, mul_zero]⟩

/-- **`FVBL1c` (`ymExpect4D_nonincident_links_cov_zero`):**
    At every coupling `β : ℝ` on `linkHaar4D G N`, if `e₁` has distinct endpoints and `e₂` does
    not touch the far endpoint `shiftSite4D e₁.1 e₁.2` of `e₁`, then any continuous `φ : G → ℝ`
    with `∫ φ d(probHaar G) = 0` and any continuous `ψ : G → ℝ` have exact zero correlation:
    `ymExpect4D G s β N (fun U ↦ φ (U e₁) * ψ (U e₂)) = 0`. -/
theorem ymExpect4D_nonincident_links_cov_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e₁ e₂ : Link4D N} (hne₁ : shiftSite4D e₁.1 e₁.2 ≠ e₁.1)
    (h_start : e₂.1 ≠ shiftSite4D e₁.1 e₁.2)
    (h_end : shiftSite4D e₂.1 e₂.2 ≠ shiftSite4D e₁.1 e₁.2)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (β : ℝ)
    {φ ψ : G → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hmean : ∫ g, φ g ∂(probHaar G) = 0) :
    ymExpect4D G s β N (fun U ↦ φ (U e₁) * ψ (U e₂)) = 0 := by
  unfold ymExpect4D
  have hnum := (weighted_link_orthog_of_farEnd_blind G hne₁
    (continuous_wilsonBoltzmann4D G hs β)
    (fun g U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U)
    hφ (Ψ := fun U ↦ ψ (U e₂)) (hψ.comp (continuous_apply e₂))
    (fun h U ↦ by
      rw [gaugeTransform4D_farEndGauge_nonincident e₁ h U h_start h_end])).2 hmean
  dsimp only
  rw [hnum, zero_div]


/-!
## Section 2 (`FVBL2`): Gauge-Invariant Free-Variance Proxy `σ_sq` Transfer on `ymExpect4D SU2Group`
-/

/-- **`FVBL2a` (`ymExpect4D_su2_smallField_freeVarianceProxy_of_mgf`):**
    Zero-tail small-field transfer from `su2ConvexWilsonBoltzmann4D r₀ β` directly onto
    `ymExpect4D SU2Group` with an arbitrary real **free variance proxy `σ_sq`** (including
    degenerate `σ_sq = 0` at `X = 0` and degenerate `β = 0`), restricted explicitly to
    `gaugeTransform4D`-invariant continuous observables `X`. -/
theorem ymExpect4D_su2_smallField_freeVarianceProxy_of_mgf
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ β σ_sq : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β)
    {G_sf : Set (Link4D N → SU2Group)} (hG_sf : MeasurableSet G_sf)
    (hsf : ∀ U ∈ G_sf, ∀ p : Plaquette4D N,
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀))
    {X : (Link4D N → SU2Group) → ℝ} (hX_c : Continuous X)
    (hX_gauge : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      X (gaugeTransform4D g U) = X U)
    (hmgf_ext : ∀ t : ℝ,
      (∫ U, su2ConvexWilsonBoltzmann4D r₀ β U * Real.exp (t * X U)
          ∂(linkHaar4D SU2Group N)) /
        su2ConvexWilsonPartition4D r₀ β N ≤
      Real.exp ((1 / 2) * σ_sq * t ^ 2))
    (t : ℝ) :
    X (gaugeTransform4D (fun _ ↦ 1) (fun _ ↦ 1)) = X (fun _ ↦ 1) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
      Real.exp ((1 / 2) * σ_sq * t ^ 2) := by
  set s₀ := charPlaq SU2Group su2FundRep
  set μ := linkHaar4D SU2Group N
  set w_t := wilsonBoltzmann4D (N := N) s₀ β
  set w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
  set Z_e := su2ConvexWilsonPartition4D r₀ β N
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hwt_c : Continuous w_t := continuous_wilsonBoltzmann4D SU2Group hs₀ β
  have hwe_c : Continuous w_e := continuous_su2ConvexWilsonBoltzmann4D r₀ β
  obtain ⟨_, _, hwe_pos, _, _, ⟨hZe_pos, hZe_le_Zt⟩, hsf_eq⟩ :=
    su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq (N := N) hr₀ hhi hβ
  obtain ⟨B_X, hB_X⟩ := isCompact_univ.exists_bound_of_continuousOn hX_c.continuousOn
  have hX_abs : ∀ U, |X U| ≤ B_X := fun U ↦ by
    have h := hB_X U (Set.mem_univ U); rwa [Real.norm_eq_abs] at h
  have hexp_c : Continuous (fun U ↦ Real.exp (t * X U)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_c)
  have hint_R : Integrable (fun U ↦ w_e U * Real.exp (t * X U)) μ :=
    integrable_continuous_linkHaar4D SU2Group (hwe_c.mul hexp_c)
  have hint_cap : Integrable (fun U ↦ w_t U * Real.exp (|t| * max B_X 0)) μ :=
    integrable_continuous_linkHaar4D SU2Group (hwt_c.mul continuous_const)
  have hint_L : Integrable
      (fun U ↦ w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U) μ := by
    refine hint_cap.mono'
      (hwt_c.aestronglyMeasurable.mul
        (hexp_c.measurable.indicator hG_sf).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s₀ β U)]
    by_cases hU : U ∈ G_sf
    · rw [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (wilsonBoltzmann4D_pos s₀ β U).le
      exact (le_abs_self _).trans ((abs_mul t (X U)).trans_le
        (mul_le_mul_of_nonneg_left ((hX_abs U).trans (le_max_left B_X 0)) (abs_nonneg t)))
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg (wilsonBoltzmann4D_pos s₀ β U).le (Real.exp_pos _).le
  have hnum_le :
      (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) ≤
      ∫ U, w_e U * Real.exp (t * X U) ∂μ := by
    refine integral_mono hint_L hint_R fun U ↦ ?_
    by_cases hU : U ∈ G_sf
    · rw [Set.indicator_of_mem hU]
      dsimp only [w_t, w_e, s₀]
      rw [← hsf_eq U (hsf U hU)]
    · rw [Set.indicator_of_notMem hU, mul_zero]
      exact mul_nonneg (hwe_pos U).le (Real.exp_pos _).le
  have hnum_nn :
      0 ≤ ∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ :=
    integral_nonneg fun U ↦ by
      change 0 ≤ w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U
      by_cases hU : U ∈ G_sf
      · rw [Set.indicator_of_mem hU]
        exact mul_nonneg (wilsonBoltzmann4D_pos s₀ β U).le (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hU, mul_zero]
  refine ⟨hX_gauge (fun _ ↦ 1) (fun _ ↦ 1), ?_⟩
  unfold ymExpect4D
  calc (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) /
          wilsonPartition4D SU2Group s₀ β N
      ≤ (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) / Z_e :=
        div_le_div_of_nonneg_left hnum_nn hZe_pos hZe_le_Zt
    _ ≤ (∫ U, w_e U * Real.exp (t * X U) ∂μ) / Z_e :=
        div_le_div_of_nonneg_right hnum_le hZe_pos.le
    _ ≤ Real.exp ((1 / 2) * σ_sq * t ^ 2) := hmgf_ext t

/-- **`FVBL2b` (`ymExpect4D_su2_smallField_freeVarianceProxy_of_herbst`):**
    Generalization repair of `SCWB3b` (`HANDOFF_TO_f0b73852.md` §6): takes a **free variance
    proxy `0 < σ_sq`** in the Herbst tilt entropy-energy inequality of `su2ConvexWilsonBoltzmann4D`
    for a `gaugeTransform4D`-invariant observable `X` (strictly containing `SCWB3b` via
    `σ_sq = L_lip ^ 2 / κ_lsi`), with side condition `σ_sq ≤ c_dip * ((R : ℝ)⁻¹) ^ 4`. -/
theorem ymExpect4D_su2_smallField_freeVarianceProxy_of_herbst
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ β σ_sq c_dip : ℝ} {R : ℕ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β)
    (hσ : 0 < σ_sq) (hσ_le : σ_sq ≤ c_dip * ((R : ℝ)⁻¹) ^ 4)
    {G_sf : Set (Link4D N → SU2Group)} (hG_sf : MeasurableSet G_sf)
    (hsf : ∀ U ∈ G_sf, ∀ p : Plaquette4D N,
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀))
    {X : (Link4D N → SU2Group) → ℝ} (hX_c : Continuous X)
    (hX_gauge : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      X (gaugeTransform4D g U) = X U)
    (hmean_ext : ∫ U, su2ConvexWilsonBoltzmann4D r₀ β U * X U ∂(linkHaar4D SU2Group N) = 0)
    (hlsi_proxy : ∀ s : ℝ,
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      s * ((∫ U, w_e U * (X U * Real.exp (s * X U)) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * σ_sq) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e))
    (t : ℝ) :
    X (gaugeTransform4D (fun _ ↦ 1) (fun _ ↦ 1)) = X (fun _ ↦ 1) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
      Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := by
  have h1 := ymExpect4D_su2_smallField_herbst_lsi_mgf_le (N := N)
    (κ_lsi := 1) (L_lip := Real.sqrt σ_sq) hr₀ hhi hβ one_pos hG_sf hsf hX_c hmean_ext
    (fun s ↦ by
      have hsq : Real.sqrt σ_sq ^ 2 / (1 : ℝ) = σ_sq := by
        rw [div_one, Real.sq_sqrt hσ.le]
      rw [hsq]
      exact hlsi_proxy s) t
  have hsq : Real.sqrt σ_sq ^ 2 / (1 : ℝ) = σ_sq := by
    rw [div_one, Real.sq_sqrt hσ.le]
  rw [hsq] at h1
  refine ⟨hX_gauge (fun _ ↦ 1) (fun _ ↦ 1), h1.trans (Real.exp_le_exp.mpr ?_)⟩
  have hhalf : (1 / 2 : ℝ) * σ_sq ≤ (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by linarith
  exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg t)


/-!
## Section 3 (`FVBL3`): All-Radius Tent `ℓ²` Norm Bound & Covariant Brascamp–Lieb Dipole Weld
-/

private lemma fvbl_card_boxZ4_eq (K : ℕ) :
    (boxZ4 K).card = (2 * K + 1) ^ 4 := by
  unfold boxZ4
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- **`FVBL3a` (`tentProfile_l2_le_inv_pow4`):**
    For every `1 ≤ R` and every 4D tent profile `W_tent : SiteZ4 → ℝ` bounded pointwise by
    `|W_tent x| ≤ C_W / (R : ℝ) ^ 4`, its discrete `ℓ²` square norm satisfies
    `∑_{x ∈ boxZ4 R} (W_tent x)^2 ≤ (81 * C_W^2) * R⁻⁴` and
    `∑_{x ∈ boxZ4 (2*R+1)} (W_tent x)^2 ≤ (2401 * C_W^2) * R⁻⁴`, matching the 4D free-field
    dipole variance order `O(R⁻⁴)` at **all** radii `1 ≤ R`. -/
theorem tentProfile_l2_le_inv_pow4
    {R : ℕ} (hR : 1 ≤ R) (W_tent : SiteZ4 → ℝ) {C_W : ℝ}
    (hW : ∀ x ∈ boxZ4 (2 * R + 1), |W_tent x| ≤ C_W / (R : ℝ) ^ 4) :
    (∑ x ∈ boxZ4 R, (W_tent x) ^ 2 ≤ (81 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4) ∧
    (∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2 ≤ (2401 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hsub : boxZ4 R ⊆ boxZ4 (2 * R + 1) := by
    intro x hx
    unfold boxZ4 at hx ⊢
    rw [Fintype.mem_piFinset] at hx ⊢
    intro μ
    have hμ := hx μ
    rw [Finset.mem_Icc] at hμ ⊢
    omega
  have hpt : ∀ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2 ≤ C_W ^ 2 / (R : ℝ) ^ 8 := fun x hx ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg (W_tent x)) (hW x hx) 2
    rw [sq_abs] at h1
    have h2 : (C_W / (R : ℝ) ^ 4) ^ 2 = C_W ^ 2 / (R : ℝ) ^ 8 := by
      field_simp [hR_pos.ne']
    rwa [h2] at h1
  refine ⟨?_, ?_⟩
  · have hs1 := Finset.sum_le_sum fun x (hx : x ∈ boxZ4 R) ↦ hpt x (hsub hx)
    rw [Finset.sum_const, fvbl_card_boxZ4_eq R, nsmul_eq_mul] at hs1
    have hc1 : ((2 * R + 1 : ℕ) : ℝ) ^ 4 ≤ 81 * (R : ℝ) ^ 4 := by
      have h3 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by push_cast; linarith
      calc ((2 * R + 1 : ℕ) : ℝ) ^ 4
          ≤ (3 * (R : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
        _ = 81 * (R : ℝ) ^ 4 := by ring
    calc ∑ x ∈ boxZ4 R, (W_tent x) ^ 2
        ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * (C_W ^ 2 / (R : ℝ) ^ 8) := by
          simpa [Nat.cast_pow] using hs1
      _ ≤ (81 * (R : ℝ) ^ 4) * (C_W ^ 2 / (R : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = (81 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4 := by
          rw [inv_pow]; field_simp [hR_pos.ne']
  · have hs2 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, fvbl_card_boxZ4_eq (2 * R + 1), nsmul_eq_mul] at hs2
    have hc2 : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 ≤ 2401 * (R : ℝ) ^ 4 := by
      have h7 : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ≤ 7 * (R : ℝ) := by push_cast; linarith
      calc ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4
          ≤ (7 * (R : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h7 4
        _ = 2401 * (R : ℝ) ^ 4 := by ring
    calc ∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2
        ≤ ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 * (C_W ^ 2 / (R : ℝ) ^ 8) := by
          simpa [Nat.cast_pow] using hs2
      _ ≤ (2401 * (R : ℝ) ^ 4) * (C_W ^ 2 / (R : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = (2401 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4 := by
          rw [inv_pow]; field_simp [hR_pos.ne']

/-- **`FVBL3b` (`curl_inv_pow6_lt_tent_inv_pow4_above_radius` — Free-Field Radius Foil):**
    Algebraic witness for `DIPOLE_VARIANCE_STAKE.md`: for every `20 ≤ R` (`400 > 364`), the curl
    `O(R⁻⁶)` proxy strictly undercuts `(1 / 364) * R⁻⁴`:
    `((R : ℝ)⁻¹) ^ 6 < (1 / 364) * ((R : ℝ)⁻¹) ^ 4`. -/
theorem curl_inv_pow6_lt_tent_inv_pow4_above_radius {R : ℕ} (hR : 20 ≤ R) :
    ((R : ℝ)⁻¹) ^ 6 < (1 / 364 : ℝ) * ((R : ℝ)⁻¹) ^ 4 := by
  have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hsq : (400 : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  have hinv_sq : ((R : ℝ)⁻¹) ^ 2 < 1 / 364 := by
    rw [inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hR_pos 2)]
    linarith
  have hp4_pos : 0 < ((R : ℝ)⁻¹) ^ 4 := pow_pos (inv_pos.mpr hR_pos) 4
  calc ((R : ℝ)⁻¹) ^ 6
      = ((R : ℝ)⁻¹) ^ 2 * ((R : ℝ)⁻¹) ^ 4 := by ring
    _ < (1 / 364 : ℝ) * ((R : ℝ)⁻¹) ^ 4 := mul_lt_mul_of_pos_right hinv_sq hp4_pos

/-- **`FVBL3c` (`ymExpect4D_su2_tentL2_brascampLieb_linear_and_quad_mgf_le`):**
    Covariant Brascamp–Lieb tent-`ℓ²` dipole transfer on `ymExpect4D SU2Group`: whenever a
    `gaugeTransform4D`-invariant continuous dipole `X` satisfies the extended-measure MGF bound
    with free variance proxy `σ_sq ≤ (∑_{x ∈ boxZ4 (2*R+1)} (W_tent x)^2) / κ_BL`
    (`0 < κ_BL_min ≤ κ_BL`, `|W_tent x| ≤ C_W / R^4`, `0 < C_W`), then at **every** radius
    `1 ≤ R`, `ymExpect4D SU2Group` satisfies with `c_dip = 2401 * C_W ^ 2 / κ_BL_min`:
    1. Linear sub-Gaussian MGF `≤ exp(((c_dip * R⁻⁴) / 2) * t ^ 2)` across all `t : ℝ`;
    2. Quadratic Hubbard–Stratonovich MGF
       `ymExpect4D ... (G_sf.indicator fun U ↦ exp((4 * c_dip * R⁻⁴)⁻¹ * X U ^ 2)) ≤ 2`. -/
theorem ymExpect4D_su2_tentL2_brascampLieb_linear_and_quad_mgf_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ β σ_sq κ_BL_min κ_BL C_W : ℝ} {R : ℕ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β)
    (hκ_min : 0 < κ_BL_min) (hκ : κ_BL_min ≤ κ_BL) (hCW : 0 < C_W) (hR : 1 ≤ R)
    (W_tent : SiteZ4 → ℝ)
    (hW : ∀ x ∈ boxZ4 (2 * R + 1), |W_tent x| ≤ C_W / (R : ℝ) ^ 4)
    {G_sf : Set (Link4D N → SU2Group)} (hG_sf : MeasurableSet G_sf)
    (hsf : ∀ U ∈ G_sf, ∀ p : Plaquette4D N,
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀))
    {X : (Link4D N → SU2Group) → ℝ} (hX_c : Continuous X)
    (hX_gauge : ∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      X (gaugeTransform4D g U) = X U)
    (hσ_bl : σ_sq ≤ (∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2) / κ_BL)
    (hmgf_ext : ∀ t : ℝ,
      (∫ U, su2ConvexWilsonBoltzmann4D r₀ β U * Real.exp (t * X U)
          ∂(linkHaar4D SU2Group N)) /
        su2ConvexWilsonPartition4D r₀ β N ≤
      Real.exp ((1 / 2) * σ_sq * t ^ 2)) :
    let c_dip := 2401 * C_W ^ 2 / κ_BL_min
    0 < c_dip ∧
    (∀ t : ℝ,
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
        Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2)) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (G_sf.indicator fun U ↦ Real.exp ((4 * (c_dip * ((R : ℝ)⁻¹) ^ 4))⁻¹ * (X U) ^ 2)) ≤ 2 := by
  intro c_dip
  have hκ_pos : 0 < κ_BL := lt_of_lt_of_le hκ_min hκ
  have hcdip_pos : 0 < c_dip := div_pos (by positivity) hκ_min
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hσ_target_pos : 0 < c_dip * ((R : ℝ)⁻¹) ^ 4 :=
    mul_pos hcdip_pos (pow_pos (inv_pos.mpr hR_pos) 4)
  have hl2 := (tentProfile_l2_le_inv_pow4 hR W_tent hW).2
  have hσ_le : σ_sq ≤ c_dip * ((R : ℝ)⁻¹) ^ 4 := by
    have hsum_nn : 0 ≤ ∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ sq_nonneg (W_tent x)
    calc σ_sq
        ≤ (∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2) / κ_BL := hσ_bl
      _ ≤ (∑ x ∈ boxZ4 (2 * R + 1), (W_tent x) ^ 2) / κ_BL_min :=
          div_le_div_of_nonneg_left hsum_nn hκ_min hκ
      _ ≤ ((2401 * C_W ^ 2) * ((R : ℝ)⁻¹) ^ 4) / κ_BL_min :=
          div_le_div_of_nonneg_right hl2 hκ_min.le
      _ = c_dip * ((R : ℝ)⁻¹) ^ 4 := by dsimp only [c_dip]; ring
  have hlin : ∀ t : ℝ,
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
        Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := fun t ↦ by
    have h1 := (ymExpect4D_su2_smallField_freeVarianceProxy_of_mgf hr₀ hhi hβ
      hG_sf hsf hX_c hX_gauge hmgf_ext t).2
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hhalf : (1 / 2 : ℝ) * σ_sq ≤ (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg t)
  have : IsProbabilityMeasure (linkHaar4D SU2Group N) := by
    unfold linkHaar4D; infer_instance
  have hs₀ : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  have hquad := probGibbsExpect_exp_sq_le_two_of_linear_subGaussian
    (μ := linkHaar4D SU2Group N)
    (w := wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β)
    (continuous_wilsonBoltzmann4D SU2Group hs₀ β)
    (fun U ↦ wilsonBoltzmann4D_pos (charPlaq SU2Group su2FundRep) β U)
    hG_sf hX_c hσ_target_pos
    (fun t ↦ by
      change ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤ _
      exact hlin t)
  exact ⟨hcdip_pos, hlin, hquad⟩

end

end Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
