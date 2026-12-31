/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D
import Aperanton.UVCurvedPyramidAndBoxCumulant4D
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Log-Spacing `(7 / 11)` Weyl Equivalence Weld, Sub-Gaussian-to-Sub-Exponential `Contact - Variance`
Composite Moment Engine, and Intrinsic Orbit-Space Covariant Laplacian `M_FP = D_U^* D_U`
(`Aperanton.UVSubExpCompositeAndOrbitLaplacian4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, rows
`USOL1`–`USOL4`.

`W = 0` on classical exponential MGF-to-factorial moment inequalities, covariant lattice exterior
differentiation and formal adjoints in the Frobenius inner product, Pythagorean horizontal-vertical
quotient projection, and quaternion twist-eater commutators. Zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero direct `Mathlib.*` imports.

## What this file holds

* **`USOL1` (`twoLoopSpacing_abs_log_sandwich_and_rpow_equiv`,
  `weyl_seven_elevenths_log_spacing_bound_and_hrot_weld`):**
  Establishes for every `0 < ℓ_conf`, `M₀ : ℕ` (`[NeZero M₀]`), and `0 < α` the eventual two-sided
  logarithmic spacing sandwich
  `((Real.log 2) / 2) * (m + 1) ≤ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ≤ 2 * (m + 1)` and
  asymptotic equivalence between `(m + 1) ^ (-α)` and `(1 + |Real.log a_m|) ^ (-α)`, bounds
  `USCW2`'s `7 / 11` harmonic Weyl product eventually by
  `(2 / Real.log 2) ^ (7 / 11) * (1 + |Real.log a_m|) ^ (-(7 / 11)) → 0`, and discharges
  `Layer2ScalarUVContract`'s `hrot` from any `O((1 + |Real.log a_m|) ^ (-α))` (`0 < α`) bound on
  `‖latticeSchwinger - o4HaarIsoSchwinger‖`.
* **`USOL2` (`subgauss_quad_centered_subexp_moment_le`,
  `goodEvent_quad_mgf_implies_single_pyr_moment_and_hoffB`):**
  Proves on any probability space `(Ω, μ)` that any measurable `Q ≥ 0` with quadratic exponential
  MGF `∫ ω, exp(α * Q ω) ∂μ ≤ M` (`0 < α`, `1 ≤ M`) satisfies exact `Contact - Variance` zero mean
  `∫ ω, (Q ω - ∫ ω', Q ω' ∂μ) ∂μ = 0`, raw linear-`k!` moment bound
  `∫ ω, |Q ω| ^ k ∂μ ≤ M * α⁻¹ ^ k * k!`, and centered linear-`k!` moment bound
  `∫ ω, |Q ω - ∫ ω', Q ω' ∂μ| ^ k ∂μ ≤ 2 * M * (2 / α) ^ k * k!` (`1 ≤ k`, linear `k!` rather than
  `(2k)!`), and welds good-event pyramid conditional MGF + complement tail bounds directly into
  `UCPC3` (`faithful_hoffB_of_single_pyr_subexp_moment`) to discharge linear-`k!` and `(k!)²`
  quarter-box `hoffB`.
* **`USOL3` (`adjCovTransport`, `adjCovDiff4D`, `adjCovDiv4D`, `orbitCovLap4D`,
  `orbitCovLap4D_selfAdjoint_and_nonneg`, `orbitCovLap4D_eq_zero_iff_covConst_and_plaqComm`,
  `orbitHorizontalProj_contact_minus_variance`):**
  Constructs the intrinsic orbit-space covariant forward difference `D_U`, formal adjoint `D_U^*`,
  and Faddeev–Popov / covariant Laplacian `M_FP(U) = D_U^* D_U` for any `ContUnitaryRep G d` on
  `Site4D N`; proves exact `frobInner` adjointness, symmetry, and universal non-negativity
  `∑ x, frobInner (ξ x) (orbitCovLap4D R U ξ x) = ∑ e, (frobNorm (adjCovDiff4D R U ξ e)) ^ 2 ≥ 0`
  (zero Gribov negative modes for every link configuration `U`); characterizes
  `orbitCovLap4D R U ξ = 0 ↔ adjCovDiff4D R U ξ = 0` with site-norm constancy and exact
  plaquette-holonomy commutation `[R.ρ (plaquetteHolonomy4D U p), ξ p.1] = 0`; and proves exact
  quotient horizontal `Contact - Variance` Pythagoras whenever
  `orbitCovLap4D R U ζ = adjCovDiv4D R U δA`.
* **`USOL4` (`su2Gen1`, `su2Gen2`, `su2Gen3`, `su2TwistEaterCfg`,
  `su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils`):**
  Two-sided `SU2Group` orbit-Laplacian controls on `cube4 L` (`[NeZero L]`): every abelian `U(1)`
  configuration commuting with `su2Gen3` (`i σ_3`) admits the non-zero constant zero mode
  `fun _ ↦ su2Gen3`, whereas the non-abelian `'t Hooft` quaternion twist eater `su2TwistEaterCfg L`
  has central plaquette holonomies (`1` or `su2NegOne`) everywhere yet strictly trivial `𝔰𝔲(2)`
  kernel (`ξ = 0`).

## What this file does not prove

* Unconditional curved 2-loop Haar–Wilson Weyl remainder evaluation, unconditional bare-Wilson
  `hpyr_mom`, `(UNB)`, and the four-dimensional continuum Yang–Mills mass gap are not proved here.
-/

set_option autoImplicit false

namespace Aperanton.UVSubExpCompositeAndOrbitLaplacian4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.CarrierSmallBallRate4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UVOctaveScales4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-!
## Section 1 (`USOL1`): Two-Sided Log-Spacing Equivalence & `(7 / 11)` Weyl `hrot` Weld
-/

section LogSpacingWeylEquiv

private lemma log_two_pos_and_lt_one : 0 < Real.log 2 ∧ Real.log 2 < 1 := by
  refine ⟨Real.log_pos (by norm_num), ?_⟩
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  linarith [Real.exp_one_gt_d9]

private lemma rpow_neg_anti_usol {x y α : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hα : 0 < α) :
    y ^ (-α) ≤ x ^ (-α) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow hx.le hxy hα.le)

/-- **USOL1a (`twoLoopSpacing_abs_log_sandwich_and_rpow_equiv`):**
    For every `0 < ℓ_conf`, `M₀ : ℕ` (`[NeZero M₀]`), and `0 < α`:
    1. Eventually in `m : ℕ`,
       `((Real.log 2) / 2) * ((m + 1 : ℕ) : ℝ) ≤ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ≤
         2 * ((m + 1 : ℕ) : ℝ)`;
    2. Eventually in `m : ℕ`,
       `2 ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α) ≤
         (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) ≤
           ((Real.log 2) / 2) ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α)`
       and `Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) α ≤
         (2 / Real.log 2) ^ α * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α)`;
    3. `Tendsto (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α)) atTop (𝓝 0)`. -/
theorem twoLoopSpacing_abs_log_sandwich_and_rpow_equiv
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {α : ℝ} (hα : 0 < α) :
    (∀ᶠ m : ℕ in atTop,
      ((Real.log 2) / 2) * ((m + 1 : ℕ) : ℝ) ≤
        1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ∧
      1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ≤
        2 * ((m + 1 : ℕ) : ℝ)) ∧
    (∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α) ≤
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) ∧
      (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) ≤
        ((Real.log 2) / 2) ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α) ∧
      Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) α ≤
        (2 / Real.log 2) ^ α * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α)) ∧
    Tendsto
      (fun m : ℕ ↦ (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
      atTop (𝓝 0) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hM₀_r : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  obtain ⟨hlog2_pos, hlog2_lt1⟩ := log_two_pos_and_lt_one
  set a₀ : ℝ := ℓ_conf / (M₀ : ℝ)
  have ha₀_pos : 0 < a₀ := div_pos hℓ hM₀_r
  set L₀ : ℝ := Real.log a₀
  have hlog_eq : ∀ m : ℕ,
      Real.log (twoLoopSpacing ℓ_conf M₀ m) = L₀ - (m : ℝ) * Real.log 2 := fun m ↦ by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
    have hsp : twoLoopSpacing ℓ_conf M₀ m = a₀ / (2 : ℝ) ^ m := by
      unfold twoLoopSpacing dyadicConfBase
      dsimp [a₀]
      push_cast
      field_simp [hM₀_r.ne', h2m.ne']
    rw [hsp, Real.log_div ha₀_pos.ne' h2m.ne', Real.log_pow]
  set N_cut : ℕ := Nat.ceil (max (|L₀|) ((2 * |L₀| + Real.log 2) / Real.log 2))
  have hsand : ∀ᶠ m : ℕ in atTop,
      ((Real.log 2) / 2) * ((m + 1 : ℕ) : ℝ) ≤
        1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ∧
      1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| ≤
        2 * ((m + 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop N_cut] with m hm
    have hm_r : (N_cut : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_ge1 : |L₀| ≤ (m : ℝ) :=
      (le_max_left _ _).trans ((Nat.le_ceil _).trans hm_r)
    have hm_ge2 : (2 * |L₀| + Real.log 2) / Real.log 2 ≤ (m : ℝ) :=
      (le_max_right _ _).trans ((Nat.le_ceil _).trans hm_r)
    have hm_mul : 2 * |L₀| + Real.log 2 ≤ (m : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hm_ge2
    rw [hlog_eq m]
    have habs_hi : |L₀ - (m : ℝ) * Real.log 2| ≤ |L₀| + (m : ℝ) * Real.log 2 := by
      calc |L₀ - (m : ℝ) * Real.log 2|
          ≤ |L₀| + |(m : ℝ) * Real.log 2| := abs_sub _ _
        _ = |L₀| + (m : ℝ) * Real.log 2 := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hlog2_pos.le)]
    have habs_lo : (m : ℝ) * Real.log 2 - |L₀| ≤ |L₀ - (m : ℝ) * Real.log 2| := by
      have htri := abs_sub_abs_le_abs_sub ((m : ℝ) * Real.log 2) L₀
      rw [abs_sub_comm, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hlog2_pos.le)] at htri
      exact htri
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm1_cast]
    have h_m_log_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) hlog2_lt1.le
    refine ⟨by linarith, by linarith⟩
  have hrpow_eqv : ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α) ≤
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) ∧
      (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) ≤
        ((Real.log 2) / 2) ^ (-α) * (((m + 1 : ℕ) : ℝ)) ^ (-α) ∧
      Real.rpow (1 / ((m + 1 : ℕ) : ℝ)) α ≤
        (2 / Real.log 2) ^ α * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) := by
    filter_upwards [hsand] with m ⟨hlo, hhi⟩
    set m1 : ℝ := ((m + 1 : ℕ) : ℝ)
    have hm1_pos : 0 < m1 := by dsimp [m1]; positivity
    have hlo_pos : 0 < ((Real.log 2) / 2) * m1 := mul_pos (half_pos hlog2_pos) hm1_pos
    have hmid_pos : 0 < 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)| :=
      lt_of_lt_of_le hlo_pos hlo
    have hb1 := rpow_neg_anti_usol hmid_pos hhi hα
    rw [Real.mul_rpow zero_le_two hm1_pos.le] at hb1
    have hb2 := rpow_neg_anti_usol hlo_pos hlo hα
    rw [Real.mul_rpow (half_pos hlog2_pos).le hm1_pos.le] at hb2
    have hinv_eq : Real.rpow (1 / m1) α = m1 ^ (-α) := by
      change (1 / m1) ^ α = m1 ^ (-α)
      rw [one_div, Real.inv_rpow hm1_pos.le, Real.rpow_neg hm1_pos.le]
    have h2_le_div : (2 : ℝ) ≤ 2 / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      linarith
    have hpow_2_le : (2 : ℝ) ^ α ≤ (2 / Real.log 2) ^ α :=
      Real.rpow_le_rpow zero_le_two h2_le_div hα.le
    have hm1_bound : m1 ^ (-α) ≤ (2 : ℝ) ^ α *
        (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) := by
      have hm := mul_le_mul_of_nonneg_left hb1 (Real.rpow_pos_of_pos zero_lt_two α).le
      have hcan : (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * m1 ^ (-α)) = m1 ^ (-α) := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
      rwa [hcan] at hm
    have hb3 : Real.rpow (1 / m1) α ≤
        (2 / Real.log 2) ^ α * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α) := by
      rw [hinv_eq]
      exact hm1_bound.trans (mul_le_mul_of_nonneg_right hpow_2_le
        (Real.rpow_nonneg hmid_pos.le (-α)))
    exact ⟨hb1, hb2, hb3⟩
  refine ⟨hsand, hrpow_eqv, ?_⟩
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have ha_nhds : Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero
      (Eventually.of_forall ha_pos)
  have hlog_bot : Tendsto (fun m : ℕ ↦ Real.log (twoLoopSpacing ℓ_conf M₀ m)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha_nhds
  have habs_top : Tendsto (fun m : ℕ ↦ |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_abs_atBot_atTop.comp hlog_bot
  have hone_top :
      Tendsto (fun m : ℕ ↦ 1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 habs_top
  exact (tendsto_rpow_neg_atTop hα).comp hone_top

/-- **USOL1b (`weyl_seven_elevenths_log_spacing_bound_and_hrot_weld`):**
    1. Bounds `USCW2`'s 4D spin-2 Weyl contraction product
       `∏ s ∈ Finset.range m, weylStepFactor (7 / 11) 1 s` eventually by
       `(2 / Real.log 2) ^ (7 / 11 : ℝ) *
         (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-(7 / 11 : ℝ))`;
    2. Discharges `Layer2ScalarUVContract`'s `hrot` (`rot01Orthogonal (3 / 5) (4 / 5) _`) from any
       logarithmic decay `‖latticeSchwinger ... - o4HaarIsoSchwinger ...‖ ≤
         C_F * (1 + |Real.log a_m|) ^ (-α)` (`0 < α`) with zero `O(a_m²)` assumption. -/
theorem weyl_seven_elevenths_log_spacing_bound_and_hrot_weld
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] :
    (∀ᶠ m : ℕ in atTop,
      (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s) ≤
        (2 / Real.log 2) ^ (7 / 11 : ℝ) *
          (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-(7 / 11 : ℝ))) ∧
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
       [CompactSpace G] [T2Space G] [SecondCountableTopology G]
       [MeasurableSpace G] [BorelSpace G]
       {d : ℕ} (F : FaithfulGaugeCarrier G d) (β_sc : ℕ → ℝ) (K : ℕ → ℕ),
      (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
        ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₀ m
          let φ_m := faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
          ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1
            - o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
                F_s.1‖ ≤ C_F * (1 + |Real.log a_m|) ^ (-α)) →
      ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
        Tendsto (fun m : ℕ ↦
          latticeSchwinger F.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k
              (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
            latticeSchwinger F.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
          atTop (𝓝 0)) := by
  refine ⟨?_, fun F β_sc K hiso_log k F_s ↦ ?_⟩
  · have h711 : (0 : ℝ) < (7 / 11 : ℝ) := by norm_num
    have heqv := (twoLoopSpacing_abs_log_sandwich_and_rpow_equiv hℓ (M₀ := M₀) h711).2.1
    filter_upwards [heqv] with m hm
    exact (weyl_seven_elevenths_contraction_tendsto_zero.1 m).2.trans hm.2.2
  · set R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    rcases k with _ | k₁
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
        (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
        (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ F_s 0).2.2.2.1.symm
    · rcases k₁ with _ | k₂
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F
          (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc
          (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀)) m R₃₅ 0 F_s).2.2.2.2.2.2.2.symm
      · have hk2 : 2 ≤ k₂ + 2 := Nat.le_add_left 2 k₂
        have hconv : ∀ G_s : OffDiagSchwartzSubmodule (k₂ + 2),
            Tendsto (fun m : ℕ ↦
              let a_m := twoLoopSpacing ℓ_conf M₀ m
              let φ_m := faithfulRescaledCubeField F
                (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
              ‖latticeSchwinger F.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) G_s.1 -
                o4HaarIsoSchwinger F.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m (k₂ + 2) G_s.1‖)
              atTop (𝓝 0) := fun G_s ↦ by
          obtain ⟨C_F, α, hα, hev⟩ := hiso_log hk2 G_s
          have hlog0 := (twoLoopSpacing_abs_log_sandwich_and_rpow_equiv hℓ (M₀ := M₀) hα).2.2
          have hmul0 : Tendsto
              (fun m : ℕ ↦ C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ m)|) ^ (-α))
              atTop (𝓝 0) := by
            simpa only [mul_zero] using hlog0.const_mul C_F
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hmul0
        have hsum_zero : Tendsto (fun m : ℕ ↦
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let φ_m := faithfulRescaledCubeField F
              (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
                (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1 -
              o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
                (k₂ + 2) (offDiagO4N (k₂ + 2) R₃₅ F_s).1‖ +
            ‖latticeSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
                (k₂ + 2) F_s.1 -
              o4HaarIsoSchwinger F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m
                (k₂ + 2) F_s.1‖) atTop (𝓝 0) := by
          simpa only [add_zero] using (hconv (offDiagO4N (k₂ + 2) R₃₅ F_s)).add (hconv F_s)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_zero)
        exact (o4HaarIsoSchwinger_invariant_and_defect_le F.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F
            (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₀ K m))) (k₂ + 2) R₃₅ F_s.1).2

end LogSpacingWeylEquiv


/-!
## Section 2 (`USOL2`): Sub-Gaussian-to-Sub-Exponential `Contact - Variance` Composite Moment Engine
-/

section SubExpCompositeMoments

/-- **USOL2a (`subgauss_quad_centered_subexp_moment_le`):**
    Let `(Ω, μ)` be any probability space and `Q : Ω → ℝ` be measurable with `0 ≤ Q ω` and
    sub-Gaussian quadratic exponential MGF `∫ ω, Real.exp (α * Q ω) ∂μ ≤ M` (`0 < α`, `1 ≤ M`).
    Then:
    1. **Exact `Contact - Variance` zero mean:** `∫ ω, (Q ω - ∫ ω', Q ω' ∂μ) ∂μ = 0`;
    2. **Raw linear-`k!` moment bound:** `∫ ω, |Q ω| ^ k ∂μ ≤ M * α⁻¹ ^ k * (k.factorial : ℝ)` for
       every `k : ℕ`;
    3. **Centered linear-`k!` moment bound:** for every `1 ≤ k`,
       `∫ ω, |Q ω - ∫ ω', Q ω' ∂μ| ^ k ∂μ ≤ 2 * M * α⁻¹ ^ k * (k.factorial : ℝ)` and
       `∫ ω, |Q ω - ∫ ω', Q ω' ∂μ| ^ k ∂μ ≤ 2 * M * (2 / α) ^ k * (k.factorial : ℝ)`. -/
theorem subgauss_quad_centered_subexp_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} (hQ_meas : Measurable Q) (hQ_nn : ∀ ω : Ω, 0 ≤ Q ω)
    {α M : ℝ} (hα : 0 < α) (hM : 1 ≤ M)
    (hint_exp : Integrable (fun ω : Ω ↦ Real.exp (α * Q ω)) μ)
    (hmgf : (∫ ω : Ω, Real.exp (α * Q ω) ∂μ) ≤ M) :
    (∫ ω : Ω, (Q ω - ∫ ω' : Ω, Q ω' ∂μ) ∂μ) = 0 ∧
    (∀ k : ℕ, (∫ ω : Ω, |Q ω| ^ k ∂μ) ≤ M * α⁻¹ ^ k * (k.factorial : ℝ)) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (∫ ω : Ω, |Q ω - ∫ ω' : Ω, Q ω' ∂μ| ^ k ∂μ) ≤ 2 * M * α⁻¹ ^ k * (k.factorial : ℝ) ∧
      (∫ ω : Ω, |Q ω - ∫ ω' : Ω, Q ω' ∂μ| ^ k ∂μ) ≤ 2 * M * (2 / α) ^ k * (k.factorial : ℝ)) := by
  have hM_nn : 0 ≤ M := zero_le_one.trans hM
  have hpt_pow : ∀ (k : ℕ) (ω : Ω),
      |Q ω| ^ k ≤ ((k.factorial : ℝ) * α⁻¹ ^ k) * Real.exp (α * Q ω) := fun k ω ↦ by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hex := Real.pow_div_factorial_le_exp (α * Q ω) (mul_nonneg hα.le (hQ_nn ω)) k
    rw [div_le_iff₀ hfac_pos, mul_pow] at hex
    rw [abs_of_nonneg (hQ_nn ω)]
    have hαk_pos : 0 < α ^ k := pow_pos hα k
    have hm := mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hαk_pos.le)
    have hcan : (α ^ k)⁻¹ * (α ^ k * (Q ω) ^ k) = (Q ω) ^ k := by
      rw [← mul_assoc, inv_mul_cancel₀ hαk_pos.ne', one_mul]
    rw [hcan, ← inv_pow] at hm
    calc (Q ω) ^ k ≤ α⁻¹ ^ k * (Real.exp (α * Q ω) * (k.factorial : ℝ)) := hm
      _ = ((k.factorial : ℝ) * α⁻¹ ^ k) * Real.exp (α * Q ω) := by ring
  have hint_pow : ∀ k : ℕ, Integrable (fun ω : Ω ↦ |Q ω| ^ k) μ := fun k ↦ by
    refine Integrable.mono' (hint_exp.const_mul ((k.factorial : ℝ) * α⁻¹ ^ k))
      (hQ_meas.abs.pow_const k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
    exact hpt_pow k ω
  have hraw : ∀ k : ℕ, (∫ ω : Ω, |Q ω| ^ k ∂μ) ≤ M * α⁻¹ ^ k * (k.factorial : ℝ) := fun k ↦ by
    have hmono := integral_mono (hint_pow k)
      (hint_exp.const_mul ((k.factorial : ℝ) * α⁻¹ ^ k)) (hpt_pow k)
    rw [integral_const_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left hmgf
      (mul_nonneg (Nat.cast_nonneg k.factorial) (pow_nonneg (inv_nonneg.mpr hα.le) k))
    linarith
  have hQ_int : Integrable Q μ := by
    have h1 := hint_pow 1
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [pow_one, abs_of_nonneg (hQ_nn ω)]
  set m_Q : ℝ := ∫ ω' : Ω, Q ω' ∂μ
  have hmQ_nn : 0 ≤ m_Q := integral_nonneg hQ_nn
  have hzero_mean : (∫ ω : Ω, (Q ω - m_Q) ∂μ) = 0 := by
    rw [integral_sub hQ_int (integrable_const m_Q), integral_const, probReal_univ, one_smul]
    exact sub_self m_Q
  -- Jensen `exp(α * m_Q) ≤ ∫ exp(α * Q) ∂μ ≤ M` via `1 + (u - μ_u) ≤ exp(u - μ_u)`:
  have hexp_mQ : Real.exp (α * m_Q) ≤ M := by
    have hpt_j : ∀ ω : Ω,
        1 + α * (Q ω - m_Q) ≤ Real.exp (-(α * m_Q)) * Real.exp (α * Q ω) := fun ω ↦ by
      have h1 := Real.add_one_le_exp (α * Q ω - α * m_Q)
      have heq_e : Real.exp (α * Q ω - α * m_Q) = Real.exp (-(α * m_Q)) * Real.exp (α * Q ω) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    have hsub_int : Integrable (fun ω : Ω ↦ α * (Q ω - m_Q)) μ :=
      (hQ_int.sub (integrable_const m_Q)).const_mul α
    have hint_lhs : Integrable (fun ω : Ω ↦ 1 + α * (Q ω - m_Q)) μ :=
      (integrable_const 1).add hsub_int
    have hmono := integral_mono hint_lhs (hint_exp.const_mul (Real.exp (-(α * m_Q)))) hpt_j
    rw [integral_add (integrable_const 1) hsub_int,
      integral_const, probReal_univ, one_smul, integral_const_mul, hzero_mean, mul_zero, add_zero,
      integral_const_mul] at hmono
    have hm := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (α * m_Q)).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact hm.trans hmgf
  have hmQ_pow : ∀ k : ℕ, m_Q ^ k ≤ M * α⁻¹ ^ k * (k.factorial : ℝ) := fun k ↦ by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hex := (Real.pow_div_factorial_le_exp (α * m_Q) (mul_nonneg hα.le hmQ_nn) k).trans hexp_mQ
    rw [div_le_iff₀ hfac_pos, mul_pow] at hex
    have hαk_pos : 0 < α ^ k := pow_pos hα k
    have hm := mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hαk_pos.le)
    have hcan : (α ^ k)⁻¹ * (α ^ k * m_Q ^ k) = m_Q ^ k := by
      rw [← mul_assoc, inv_mul_cancel₀ hαk_pos.ne', one_mul]
    rw [hcan, ← inv_pow] at hm
    linarith
  refine ⟨hzero_mean, hraw, fun {k} _hk ↦ ?_⟩
  have hpt_sub : ∀ ω : Ω, |Q ω - m_Q| ^ k ≤ |Q ω| ^ k + m_Q ^ k := fun ω ↦ by
    have hqw := hQ_nn ω
    by_cases hge : m_Q ≤ Q ω
    · have habs : |Q ω - m_Q| ≤ |Q ω| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg hqw]
        linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
        (le_add_of_nonneg_right (pow_nonneg hmQ_nn k))
    · push Not at hge
      have habs : |Q ω - m_Q| ≤ m_Q := by
        rw [abs_of_neg (sub_neg.mpr hge)]
        linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) habs k).trans
        (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) k))
  have hint_rhs : Integrable (fun ω : Ω ↦ |Q ω| ^ k + m_Q ^ k) μ :=
    (hint_pow k).add (integrable_const (m_Q ^ k))
  have hint_sub : Integrable (fun ω : Ω ↦ |Q ω - m_Q| ^ k) μ := by
    refine Integrable.mono' hint_rhs
      ((hQ_meas.sub measurable_const).abs.pow_const k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
    exact hpt_sub ω
  have hmono_sub := integral_mono hint_sub hint_rhs hpt_sub
  rw [integral_add (hint_pow k) (integrable_const (m_Q ^ k)), integral_const, probReal_univ,
    one_smul] at hmono_sub
  have hb_sharp : (∫ ω : Ω, |Q ω - m_Q| ^ k ∂μ) ≤ 2 * M * α⁻¹ ^ k * (k.factorial : ℝ) := by
    linarith [hraw k, hmQ_pow k]
  refine ⟨hb_sharp, hb_sharp.trans ?_⟩
  have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  have h2div : (2 / α) ^ k = (2 : ℝ) ^ k * α⁻¹ ^ k := by
    rw [div_eq_mul_inv, mul_pow]
  rw [h2div]
  have hfac_nn : 0 ≤ 2 * M * α⁻¹ ^ k * (k.factorial : ℝ) := by
    have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ α⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hα.le) k
    positivity
  calc 2 * M * α⁻¹ ^ k * (k.factorial : ℝ)
      = 1 * (2 * M * α⁻¹ ^ k * (k.factorial : ℝ)) := (one_mul _).symm
    _ ≤ (2 : ℝ) ^ k * (2 * M * α⁻¹ ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h1_le_2k hfac_nn
    _ = 2 * M * ((2 : ℝ) ^ k * α⁻¹ ^ k) * (k.factorial : ℝ) := by ring

private lemma abs_faithfulRescaledCubeField_le_two_mul
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : ℝ} (hZ_pos_val : 0 < Z) (β : ℝ)
    (y : Site4D N) (U : Link4D N → G_sc) :
    |faithfulRescaledCubeField F_sc Z β N y U| ≤ 2 * Z := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim F_sc.rep]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have habs_s : ∀ g : G_sc, |F_sc.wilsonPlaq g| ≤ F_sc.wilsonPlaq 1 := fun g ↦ by
    change |charPlaq G_sc F_sc.rep g| ≤ charPlaq G_sc F_sc.rep 1
    rw [charPlaq_one_dim F_sc.rep]
    exact abs_charPlaq_le_dim G_sc F_sc.rep g
  have hp_le := abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos y U
  have hm_le : |fieldMean F_sc.wilsonPlaq β N (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
    rw [← mean_site (G := G_sc) β
      (fun z v W ↦ plaqCubeCellField_shift F_sc.wilsonPlaq z v W) y]
    have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β N
    have hB_cont := continuous_wilsonBoltzmann4D G_sc (N := N) hs_cont β
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq y W ∂(linkHaar4D G_sc N)|
        ≤ ∫ W, ‖wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq y W‖ ∂(linkHaar4D G_sc N) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W ∂(linkHaar4D G_sc N) := by
          refine integral_mono
            ((hB_cont.mul
              (continuous_plaqCubeCellField hs_cont y)).norm.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun W ↦ ?_
          have hw_pos : 0 < wilsonBoltzmann4D F_sc.wilsonPlaq β W := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
          exact (mul_le_mul_of_nonneg_left
            (abs_plaqCubeCellField_le F_sc.wilsonPlaq habs_s hs1_pos y W) hw_pos.le).trans_eq
            (mul_one _)
  unfold faithfulRescaledCubeField ClaySpecLatticeVariance4D.aff
  rw [abs_mul, abs_of_pos hZ_pos_val]
  have hsub : |plaqCubeCellField F_sc.wilsonPlaq y U -
      fieldMean F_sc.wilsonPlaq β N (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 2 := by
    calc _ ≤ |plaqCubeCellField F_sc.wilsonPlaq y U| +
          |fieldMean F_sc.wilsonPlaq β N (plaqCubeCellField F_sc.wilsonPlaq)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hp_le hm_le
      _ = 2 := by ring
  nlinarith

private lemma jointTrajExpect_pow_le_of_goodEvent_exp_mgf
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs_cont : Continuous s)
    (aStep : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {X : JointTrajCfg G_sc Nc r → ℝ} (hX_cont : Continuous X)
    (hX_nn : ∀ p, 0 ≤ X p) {B : ℝ} (hB_nn : 0 ≤ B) (hX_bdd : ∀ p, X p ≤ B)
    {E : Set (JointTrajCfg G_sc Nc r)} (hE_meas : MeasurableSet E)
    {α M_mgf p_bad : ℝ} (hα : 0 < α)
    (hmgf : jointTrajExpect G_sc s aStep β Nc r
      (E.indicator fun p ↦ Real.exp (α * X p)) ≤ M_mgf)
    (htail : jointTrajExpect G_sc s aStep β Nc r
      (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad) :
    jointTrajExpect G_sc s aStep β Nc r (fun p ↦ (X p) ^ k) ≤
      ((k.factorial : ℝ) * α⁻¹ ^ k) * M_mgf + B ^ k * p_bad := by
  have hW_cont := continuous_joint_iterTrajBoltzmann G_sc hs_cont aStep β Nc r
  have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β (scaleBox4D r Nc)
  let μ_J := jointTrajHaar4D G_sc Nc r
  let W_J : JointTrajCfg G_sc Nc r → ℝ :=
    fun p ↦ iterTrajBoltzmann G_sc s aStep β Nc r p.1 p.2
  have hW_nn : ∀ p, 0 ≤ W_J p := fun p ↦
    (iterTrajBoltzmann_pos G_sc hs_cont aStep β Nc r p.1 p.2).le
  have hf_int : Integrable (fun p ↦ W_J p * (X p) ^ k) μ_J :=
    (hW_cont.mul (hX_cont.pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp_int : Integrable (fun p ↦ W_J p * Real.exp (α * X p)) μ_J :=
    (hW_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul hX_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp_ind_int : Integrable (fun p ↦ W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p)
      μ_J := by
    have heq : (fun p ↦ W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p) =
        E.indicator (fun p ↦ W_J p * Real.exp (α * X p)) := by
      funext p; by_cases hp : p ∈ E <;> simp [hp]
    rw [heq]
    exact hexp_int.indicator hE_meas
  have hind_W_int : Integrable (fun p ↦ W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p) μ_J := by
    have heq : (fun p ↦ W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p) = Eᶜ.indicator W_J := by
      funext p; by_cases hp : p ∈ E <;> simp [hp]
    rw [heq]
    exact (hW_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hE_meas.compl
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpt_split : ∀ p : JointTrajCfg G_sc Nc r,
      W_J p * (X p) ^ k ≤
        ((k.factorial : ℝ) * α⁻¹ ^ k) *
          (W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p) +
        B ^ k * (W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p) := fun p ↦ by
    by_cases hp : p ∈ E
    · have hnc : p ∉ Eᶜ := fun hc ↦ hc hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hnc, mul_zero, mul_zero, add_zero]
      have hex := Real.pow_div_factorial_le_exp (α * X p) (mul_nonneg hα.le (hX_nn p)) k
      rw [div_le_iff₀ hfac_pos, mul_pow] at hex
      have hαk_pos : 0 < α ^ k := pow_pos hα k
      have hm := mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hαk_pos.le)
      have hcan : (α ^ k)⁻¹ * (α ^ k * (X p) ^ k) = (X p) ^ k := by
        rw [← mul_assoc, inv_mul_cancel₀ hαk_pos.ne', one_mul]
      rw [hcan, ← inv_pow] at hm
      have hw := mul_le_mul_of_nonneg_left hm (hW_nn p)
      linarith [show W_J p * (α⁻¹ ^ k * (Real.exp (α * X p) * (k.factorial : ℝ))) =
          ((k.factorial : ℝ) * α⁻¹ ^ k) * (W_J p * Real.exp (α * X p)) by ring]
    · have hc : p ∈ Eᶜ := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hc, mul_zero, mul_zero, zero_add,
        mul_one]
      have hpow_le : (X p) ^ k ≤ B ^ k := pow_le_pow_left₀ (hX_nn p) (hX_bdd p) k
      exact (mul_le_mul_of_nonneg_left hpow_le (hW_nn p)).trans_eq (mul_comm _ _)
  unfold jointTrajExpect
  rw [div_le_iff₀ hZ_pos]
  have hgood_mul_int : Integrable
      (fun p ↦ ((k.factorial : ℝ) * α⁻¹ ^ k) *
        (W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p)) μ_J :=
    hexp_ind_int.const_mul ((k.factorial : ℝ) * α⁻¹ ^ k)
  have hbad_mul_int : Integrable
      (fun p ↦ B ^ k * (W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p)) μ_J :=
    hind_W_int.const_mul (B ^ k)
  have hrhs_split_int : Integrable
      (fun p ↦ ((k.factorial : ℝ) * α⁻¹ ^ k) *
          (W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p) +
        B ^ k * (W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p)) μ_J :=
    hgood_mul_int.add hbad_mul_int
  have hmono := integral_mono hf_int hrhs_split_int hpt_split
  rw [integral_add hgood_mul_int hbad_mul_int, integral_const_mul, integral_const_mul] at hmono
  have hgood_le : (∫ p, W_J p * E.indicator (fun q ↦ Real.exp (α * X q)) p ∂μ_J) ≤
      M_mgf * wilsonPartition4D G_sc s β (scaleBox4D r Nc) :=
    (div_le_iff₀ hZ_pos).mp hmgf
  have hbad_le : (∫ p, W_J p * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) p ∂μ_J) ≤
      p_bad * wilsonPartition4D G_sc s β (scaleBox4D r Nc) :=
    (div_le_iff₀ hZ_pos).mp htail
  have hm1 := mul_le_mul_of_nonneg_left hgood_le
    (mul_nonneg hfac_pos.le (pow_nonneg (inv_nonneg.mpr hα.le) k))
  have hm2 := mul_le_mul_of_nonneg_left hbad_le (pow_nonneg hB_nn k)
  rw [add_mul, mul_assoc, mul_assoc]
  linarith

private lemma pyr_mgf_plus_tail_algebra_le
    {c_R C_q M_mgf a_m a_s Z_m : ℝ} (hcR : 0 < c_R) (hCq : 0 < C_q) (hM_mgf : 1 ≤ M_mgf)
    (ham : 0 < a_m) (has : 0 < a_s) (hZm : Z_m = c_R⁻¹ * a_m⁻¹ ^ 4)
    {k : ℕ} (hk2 : 2 ≤ k) :
    ((k.factorial : ℝ) * (C_q⁻¹ * a_s ^ 4)⁻¹ ^ k) * M_mgf +
        (2 * Z_m) ^ k * (c_R * C_q / 2 * (a_m / a_s) ^ 4) ^ k ≤
      (((M_mgf + 1) * C_q) * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) := by
  rw [hZm]
  have hα_inv : (C_q⁻¹ * a_s ^ 4)⁻¹ = C_q * a_s⁻¹ ^ 4 := by
    rw [mul_inv, inv_inv, ← inv_pow]
  have h2Z_cancel : (2 * (c_R⁻¹ * a_m⁻¹ ^ 4)) * (c_R * C_q / 2 * (a_m / a_s) ^ 4) =
      C_q * a_s⁻¹ ^ 4 := by
    rw [div_pow, inv_pow, inv_pow]
    field_simp [hcR.ne', ham.ne', has.ne']
  have hbad_prod : (2 * (c_R⁻¹ * a_m⁻¹ ^ 4)) ^ k * (c_R * C_q / 2 * (a_m / a_s) ^ 4) ^ k =
      (C_q * a_s⁻¹ ^ 4) ^ k := by
    rw [← mul_pow, h2Z_cancel]
  have h1_le_fac : (1 : ℝ) ≤ (k.factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hbase_nn : 0 ≤ (C_q * a_s⁻¹ ^ 4) ^ k := by positivity
  have hterm1 : ((k.factorial : ℝ) * (C_q⁻¹ * a_s ^ 4)⁻¹ ^ k) * M_mgf =
      M_mgf * (C_q * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) := by
    rw [hα_inv]; ring
  have hterm2 : (2 * (c_R⁻¹ * a_m⁻¹ ^ 4)) ^ k * (c_R * C_q / 2 * (a_m / a_s) ^ 4) ^ k ≤
      1 * (C_q * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) := by
    rw [hbad_prod, one_mul]
    have hmul_f := mul_le_mul_of_nonneg_left h1_le_fac hbase_nn
    rwa [mul_one] at hmul_f
  have hM1_pow : (M_mgf + 1) ≤ (M_mgf + 1) ^ k := by
    have hge1 : 1 ≤ M_mgf + 1 := by linarith
    have hk1 : 1 ≤ k := by omega
    simpa only [pow_one] using pow_le_pow_right₀ hge1 hk1
  have hsum_coef : (M_mgf + 1) * (C_q * a_s⁻¹ ^ 4) ^ k ≤
      (((M_mgf + 1) * C_q) * a_s⁻¹ ^ 4) ^ k := by
    refine (mul_le_mul_of_nonneg_right hM1_pow hbase_nn).trans_eq ?_
    rw [← mul_pow, ← mul_assoc]
  have hrhs_le := mul_le_mul_of_nonneg_right hsum_coef hfac_pos.le
  have hsum_eq :
      M_mgf * (C_q * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) +
        1 * (C_q * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) =
      (M_mgf + 1) * (C_q * a_s⁻¹ ^ 4) ^ k * (k.factorial : ℝ) := by
    ring
  linarith

private lemma goodEvent_single_pyr_moment_le
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_q M_mgf : ℝ} (hℓ : 0 < ℓ_conf) (hCq : 0 < C_q) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (β_sc : ℕ → ℝ) (K : ℕ → ℕ) {R₀ : ℕ} (aSeq : ℕ → ℕ → ℝ)
    {s k m : ℕ} (hk2 : 2 ≤ k)
    (G_y : Set (JointTrajCfg G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))
    (y : Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))))
    (hG_meas : MeasurableSet G_y)
    (hmgf_y : jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
        (cube4 (uvCoarseSide M₁ K s m)) (m - s)
        (G_y.indicator fun p ↦ Real.exp ((C_q⁻¹ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4) *
          |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) (uvCoarseSide M₁ K s m) (m - s)
            R₀ (coarseProjSite (m - s) y)
            (fun U ↦ faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) y U) p.1 p.2|)) ≤ M_mgf)
    (htail_y : jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
        (cube4 (uvCoarseSide M₁ K s m)) (m - s)
        (G_yᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (F_sc.c_R * C_q / 2 *
          (twoLoopSpacing ℓ_conf M₁ m / twoLoopSpacing ℓ_conf M₁ s) ^ 4) ^ k) :
    let M_c := uvCoarseSide M₁ K s m
    let Nc := cube4 M_c
    let r := m - s
    let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    let φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D r Nc)
    (∫ V : Link4D Nc → G_sc,
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
          iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V
            (fun ω ↦ |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀
              (coarseProjSite r y) (fun U ↦ φ_f y U) V ω| ^ k)
        ∂(linkHaar4D G_sc Nc)) /
      wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) ≤
    (((M_mgf + 1) * C_q) * ((twoLoopSpacing ℓ_conf M₁ s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ) := by
  intro M_c Nc r Z_m φ_f
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have ha_pos := (twoLoopSpacing_properties hℓ hM₁_pos).1
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hαs_pos : 0 < C_q⁻¹ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4 :=
    mul_pos (inv_pos.mpr hCq) (pow_pos (ha_pos s) 4)
  have hZm_eq : Z_m = F_sc.c_R⁻¹ * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4 := rfl
  have hZm_pos : 0 < Z_m := by
    rw [hZm_eq]
    exact mul_pos (inv_pos.mpr hcR) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
  have hφ_cont : Continuous (fun U : Link4D (scaleBox4D r Nc) → G_sc ↦ φ_f y U) :=
    ClaySpecLatticeVariance4D.cont_aff Z_m _
      (fun z ↦ continuous_plaqCubeCellField hs_cont z) y
  have hφ_bdd : ∀ U : Link4D (scaleBox4D r Nc) → G_sc, |φ_f y U| ≤ 2 * Z_m :=
    abs_faithfulRescaledCubeField_le_two_mul F_sc hZm_pos (β_sc m) y
  let X : JointTrajCfg G_sc Nc r → ℝ := fun p ↦
    |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀ (coarseProjSite r y)
      (fun U ↦ φ_f y U) p.1 p.2|
  have hX_cont : Continuous X :=
    (continuous_joint_pyrCondExpect G_sc hs_cont (aSeq m) (β_sc m) M_c r R₀
      (coarseProjSite r y) hφ_cont).abs
  have hX_bdd : ∀ p : JointTrajCfg G_sc Nc r, X p ≤ 2 * Z_m := fun p ↦
    abs_pyrCondExpect_le G_sc hs_cont (aSeq m) (β_sc m) M_c r R₀ (coarseProjSite r y) hφ_cont
      hφ_bdd p.1 p.2
  have hjoint_eq : (∫ V : Link4D Nc → G_sc,
        iterStapledBoltzmann4D G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V *
          iterTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r V (fun ω ↦ (X (V, ω)) ^ k)
        ∂(linkHaar4D G_sc Nc)) /
      wilsonPartition4D G_sc F_sc.wilsonPlaq (β_sc m) (scaleBox4D r Nc) =
      jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r (fun p ↦ (X p) ^ k) :=
    ((jointTrajExpect_fubini_laws G_sc hs_cont (aSeq m) (β_sc m) Nc r).1 (hX_cont.pow k)).symm
  have hcore := jointTrajExpect_pow_le_of_goodEvent_exp_mgf hs_cont (aSeq m) (β_sc m) Nc r k
    hX_cont (fun _ ↦ abs_nonneg _) (mul_nonneg zero_le_two hZm_pos.le)
    hX_bdd hG_meas hαs_pos hmgf_y htail_y
  have halg := pyr_mgf_plus_tail_algebra_le hcR hCq hM_mgf (ha_pos m) (ha_pos s) hZm_eq hk2
  exact (hjoint_eq.trans_le hcore).trans halg

/-- **USOL2b (`goodEvent_quad_mgf_implies_single_pyr_moment_and_hoffB`):**
    Welds conditional exponential MGF control of `pyrCondExpect` on measurable good events
    `G_pyr m s y ⊆ JointTrajCfg G_sc Nc (m - s)` (`jointTrajExpect` MGF `≤ M_mgf` at inverse scale
    `α_s := C_q⁻¹ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4`, plus `G_pyrᶜ` tail
    `≤ (C_q * ((2 * d_sc + 1 : ℕ) : ℝ)⁻¹ * (a_m / a_s) ^ 4) ^ k`) directly into `UCPC3`
    (`faithful_hoffB_of_single_pyr_subexp_moment`), discharging both linear-`k!` and `(k!)²`
    quarter-box `hoffB` across all `k : ℕ` and `δ > 0`. -/
theorem goodEvent_quad_mgf_implies_single_pyr_moment_and_hoffB
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_q M_mgf : ℝ} (hℓ : 0 < ℓ_conf) (hCq : 0 < C_q) (hM_mgf : 1 ≤ M_mgf)
    {M₁ : ℕ} [NeZero M₁] (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {R₀ : ℕ} (hR₀ : 1 ≤ R₀) (aSeq : ℕ → ℕ → ℝ)
    (G_pyr : ∀ (m s : ℕ),
      Site4D (scaleBox4D (m - s) (cube4 (uvCoarseSide M₁ K s m))) →
      Set (JointTrajCfg G_sc (cube4 (uvCoarseSide M₁ K s m)) (m - s)))
    (hpyr_mgf : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      let M_c := uvCoarseSide M₁ K s m
      let Nc := cube4 M_c
      let r := m - s
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let φ_f := faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D r Nc)
      let α_s := C_q⁻¹ * (twoLoopSpacing ℓ_conf M₁ s) ^ 4
      ∀ y : Site4D (scaleBox4D r Nc),
        MeasurableSet (G_pyr m s y) ∧
        jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r
          ((G_pyr m s y).indicator fun p ↦
            Real.exp (α_s * |pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) M_c r R₀
              (coarseProjSite r y) (fun U ↦ φ_f y U) p.1 p.2|)) ≤ M_mgf ∧
        jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc r
          ((G_pyr m s y)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (F_sc.c_R * C_q / 2 *
            (twoLoopSpacing ℓ_conf M₁ m / twoLoopSpacing ℓ_conf M₁ s) ^ 4) ^ k) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * (k.factorial : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ∧
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤
            C₀ ^ k * ((k.factorial : ℝ)) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hC_pyr_pos : 0 < (M_mgf + 1) * C_q := mul_pos (by linarith) hCq
  refine faithful_hoffB_of_single_pyr_subexp_moment F_sc hℓ β_sc K hK_top hR₀ hC_pyr_pos aSeq
    fun s k hk2 ↦ ?_
  exact (hpyr_mgf s k hk2).mono fun m hm y ↦
    goodEvent_single_pyr_moment_le F_sc hℓ hCq hM_mgf β_sc K aSeq hk2
      (G_pyr m s y) y (hm y).1 (hm y).2.1 (hm y).2.2

end SubExpCompositeMoments


/-!
## Section 3 (`USOL3`): Intrinsic Orbit-Space Covariant Laplacian `M_FP = D_U^* D_U` & Quotient
`Contact - Variance` Pythagoras
-/

section OrbitCovariantLaplacian

/-- Adjoint unitary conjugation `Ad(R.ρ g) X = R.ρ g * X * (R.ρ g)ᴴ` on `M_d(ℂ)`. -/
def adjCovTransport {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  R.ρ g * X * (R.ρ g)ᴴ

/-- Backward unit lattice shift `x - e_μ` on `Site4D N`. -/
private def backSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ - 1)

/-- Covariant forward difference `(D_U ξ)(x, μ) = Ad(U(x, μ)) ξ(x + e_μ) - ξ(x)`. -/
def adjCovDiff4D {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) (e : Link4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  adjCovTransport R (U e) (ξ (shiftSite4D e.1 e.2)) - ξ e.1

/-- Formal Frobenius adjoint `(D_U^* η)(x) = ∑_μ (Ad(U(x - e_μ, μ)⁻¹) η(x - e_μ, μ) - η(x, μ))`. -/
def adjCovDiv4D {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (η : Link4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ μ : Fin 4,
    (adjCovTransport R (U (backSite4D x μ, μ))⁻¹ (η (backSite4D x μ, μ)) - η (x, μ))

/-- Intrinsic orbit-space covariant / Faddeev–Popov Laplacian `M_FP(U) = D_U^* D_U`. -/
def orbitCovLap4D {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) (x : Site4D N) :
    Matrix (Fin d) (Fin d) ℂ :=
  adjCovDiv4D R U (adjCovDiff4D R U ξ) x

private lemma rep_inv_eq_conjTranspose {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    R.ρ g⁻¹ = (R.ρ g)ᴴ := by
  have hmul : R.ρ g * R.ρ g⁻¹ = 1 := by
    rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
  calc R.ρ g⁻¹ = ((R.ρ g)ᴴ * R.ρ g) * R.ρ g⁻¹ := by
        rw [R.ρ_conjTranspose_mul, Matrix.one_mul]
    _ = (R.ρ g)ᴴ * (R.ρ g * R.ρ g⁻¹) := Matrix.mul_assoc _ _ _
    _ = (R.ρ g)ᴴ := by rw [hmul, Matrix.mul_one]

private lemma adjCovTransport_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (X : Matrix (Fin d) (Fin d) ℂ) :
    adjCovTransport R 1 X = X := by
  unfold adjCovTransport
  rw [R.ρ_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

private lemma adjCovTransport_mul {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g h : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    adjCovTransport R (g * h) X = adjCovTransport R g (adjCovTransport R h X) := by
  unfold adjCovTransport
  rw [R.ρ_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma frobNorm_adjCovTransport {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (adjCovTransport R g X) = frobNorm X := by
  unfold adjCovTransport
  let ug : Matrix.unitaryGroup (Fin d) ℂ := ⟨R.ρ g, unitaryGroup_mem_of_rep R g⟩
  let ugi : Matrix.unitaryGroup (Fin d) ℂ := ⟨R.ρ g⁻¹, unitaryGroup_mem_of_rep R g⁻¹⟩
  rw [← rep_inv_eq_conjTranspose R g]
  change frobNorm ((ug : Matrix (Fin d) (Fin d) ℂ) * X * (ugi : Matrix (Fin d) (Fin d) ℂ)) =
    frobNorm X
  rw [frobNorm_unitary_mul_right, frobNorm_unitary_mul_left]

private lemma frobInner_adjCovTransport {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    frobInner (adjCovTransport R g X) Y = frobInner X (adjCovTransport R g⁻¹ Y) := by
  unfold frobInner adjCovTransport
  rw [rep_inv_eq_conjTranspose R g, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : Matrix.trace (R.ρ g * (Xᴴ * (R.ρ g)ᴴ) * Y) =
      Matrix.trace (Xᴴ * ((R.ρ g)ᴴ * Y * R.ρ g)) := by
    calc Matrix.trace (R.ρ g * (Xᴴ * (R.ρ g)ᴴ) * Y)
        = Matrix.trace (R.ρ g * (Xᴴ * (R.ρ g)ᴴ * Y)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Xᴴ * (R.ρ g)ᴴ * Y) * R.ρ g) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Xᴴ * ((R.ρ g)ᴴ * Y * R.ρ g)) := by simp only [Matrix.mul_assoc]
  rw [htr]

private def shiftSiteEquiv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4) :
    Site4D N ≃ Site4D N where
  toFun x := shiftSite4D x μ
  invFun y := backSite4D y μ
  left_inv x := by
    unfold shiftSite4D backSite4D
    simp
  right_inv y := by
    unfold shiftSite4D backSite4D
    simp

/-- **USOL3a (`orbitCovLap4D_selfAdjoint_and_nonneg`):**
    1. Exact `frobInner` adjointness:
       `∑ e : Link4D N, frobInner (adjCovDiff4D R U ξ e) (η e) =
         ∑ x : Site4D N, frobInner (ξ x) (adjCovDiv4D R U η x)`;
    2. Exact symmetry of `orbitCovLap4D R U`;
    3. **Universal non-negativity (Zero Gribov negative modes):**
       `∑ x : Site4D N, frobInner (ξ x) (orbitCovLap4D R U ξ x) =
         ∑ e : Link4D N, (frobNorm (adjCovDiff4D R U ξ e)) ^ 2 ≥ 0`
       for every link configuration `U : Link4D N → G`. -/
theorem orbitCovLap4D_selfAdjoint_and_nonneg
    {N : Fin 4 → ℕ} [∀ μ : Fin 4, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G) :
    (∀ (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ)
       (η : Link4D N → Matrix (Fin d) (Fin d) ℂ),
      (∑ e : Link4D N, frobInner (adjCovDiff4D R U ξ e) (η e)) =
        ∑ x : Site4D N, frobInner (ξ x) (adjCovDiv4D R U η x)) ∧
    (∀ (ξ ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ),
      (∑ x : Site4D N, frobInner (ξ x) (orbitCovLap4D R U ζ x)) =
        ∑ x : Site4D N, frobInner (orbitCovLap4D R U ξ x) (ζ x)) ∧
    (∀ ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ,
      (∑ x : Site4D N, frobInner (ξ x) (orbitCovLap4D R U ξ x)) =
        ∑ e : Link4D N, (frobNorm (adjCovDiff4D R U ξ e)) ^ 2 ∧
      0 ≤ ∑ x : Site4D N, frobInner (ξ x) (orbitCovLap4D R U ξ x)) := by
  have hadj : ∀ (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ)
      (η : Link4D N → Matrix (Fin d) (Fin d) ℂ),
      (∑ e : Link4D N, frobInner (adjCovDiff4D R U ξ e) (η e)) =
        ∑ x : Site4D N, frobInner (ξ x) (adjCovDiv4D R U η x) := fun ξ η ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hdir : ∀ μ : Fin 4,
        (∑ x : Site4D N, frobInner (adjCovDiff4D R U ξ (x, μ)) (η (x, μ))) =
          ∑ x : Site4D N,
            frobInner (ξ x)
              (adjCovTransport R (U (backSite4D x μ, μ))⁻¹ (η (backSite4D x μ, μ)) -
                η (x, μ)) := fun μ ↦ by
      simp_rw [adjCovDiff4D, frobInner_sub_left, Finset.sum_sub_distrib,
        frobInner_adjCovTransport]
      have hreidx :
          (∑ x : Site4D N,
              frobInner (ξ (shiftSite4D x μ)) (adjCovTransport R (U (x, μ))⁻¹ (η (x, μ)))) =
            ∑ y : Site4D N,
              frobInner (ξ y)
                (adjCovTransport R (U (backSite4D y μ, μ))⁻¹ (η (backSite4D y μ, μ))) := by
        rw [← Equiv.sum_comp (shiftSiteEquiv (N := N) μ).symm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hs : shiftSite4D ((shiftSiteEquiv (N := N) μ).symm y) μ = y :=
          (shiftSiteEquiv (N := N) μ).apply_symm_apply y
        change frobInner (ξ (shiftSite4D ((shiftSiteEquiv (N := N) μ).symm y) μ))
            (adjCovTransport R (U (backSite4D y μ, μ))⁻¹ (η (backSite4D y μ, μ))) = _
        rw [hs]
      rw [hreidx, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ (frobInner_sub_right _ _ _).symm
    simp_rw [hdir]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold adjCovDiv4D
    simpa only [one_smul, one_mul] using
      (frobInner_sum_right Finset.univ (ξ x) (fun _ : Fin 4 ↦ (1 : ℝ)) _).symm
  refine ⟨hadj, fun ξ ζ ↦ ?_, fun ξ ↦ ?_⟩
  · unfold orbitCovLap4D
    rw [← hadj ξ (adjCovDiff4D R U ζ)]
    have h2 := hadj ζ (adjCovDiff4D R U ξ)
    have hsym_e : (∑ e : Link4D N, frobInner (adjCovDiff4D R U ξ e) (adjCovDiff4D R U ζ e)) =
        ∑ e : Link4D N, frobInner (adjCovDiff4D R U ζ e) (adjCovDiff4D R U ξ e) :=
      Finset.sum_congr rfl fun e _ ↦ frobInner_symm _ _
    rw [hsym_e, h2]
    exact Finset.sum_congr rfl fun x _ ↦ frobInner_symm _ _
  · unfold orbitCovLap4D
    have hsq : (∑ x : Site4D N, frobInner (ξ x) (adjCovDiv4D R U (adjCovDiff4D R U ξ) x)) =
        ∑ e : Link4D N, (frobNorm (adjCovDiff4D R U ξ e)) ^ 2 := by
      rw [← hadj ξ (adjCovDiff4D R U ξ)]
      exact Finset.sum_congr rfl fun e _ ↦ frobInner_self_eq_frobNorm_sq _
    refine ⟨hsq, ?_⟩
    rw [hsq]
    exact Finset.sum_nonneg fun e _ ↦ sq_nonneg _

/-- **USOL3b (`orbitCovLap4D_eq_zero_iff_covConst_and_plaqComm`):**
    Exact kernel characterization of `orbitCovLap4D R U`:
    1. `orbitCovLap4D R U ξ = 0 ↔ adjCovDiff4D R U ξ = 0`;
    2. Whenever `orbitCovLap4D R U ξ = 0`:
       - Every link satisfies `adjCovTransport R (U (x, μ)) (ξ (shiftSite4D x μ)) = ξ x` and
         `frobNorm (ξ (shiftSite4D x μ)) = frobNorm (ξ x)`;
       - Every plaquette `p : Plaquette4D N` satisfies exact holonomy commutation
         `R.ρ (plaquetteHolonomy4D U p) * ξ p.1 = ξ p.1 * R.ρ (plaquetteHolonomy4D U p)`. -/
theorem orbitCovLap4D_eq_zero_iff_covConst_and_plaqComm
    {N : Fin 4 → ℕ} [∀ μ : Fin 4, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (ξ : Site4D N → Matrix (Fin d) (Fin d) ℂ) :
    (orbitCovLap4D R U ξ = 0 ↔ adjCovDiff4D R U ξ = 0) ∧
    (orbitCovLap4D R U ξ = 0 →
      (∀ (x : Site4D N) (μ : Fin 4),
        adjCovTransport R (U (x, μ)) (ξ (shiftSite4D x μ)) = ξ x ∧
        frobNorm (ξ (shiftSite4D x μ)) = frobNorm (ξ x)) ∧
      (∀ p : Plaquette4D N,
        R.ρ (plaquetteHolonomy4D U p) * ξ p.1 = ξ p.1 * R.ρ (plaquetteHolonomy4D U p))) := by
  have hiff : orbitCovLap4D R U ξ = 0 ↔ adjCovDiff4D R U ξ = 0 := by
    constructor
    · intro h0
      have hsq := ((orbitCovLap4D_selfAdjoint_and_nonneg R U).2.2 ξ).1
      have hlhs : (∑ x : Site4D N, frobInner (ξ x) (orbitCovLap4D R U ξ x)) = 0 := by
        rw [h0]
        simp [frobInner_zero_right]
      rw [hlhs] at hsq
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ sq_nonneg _)).mp hsq.symm
      funext e
      have he0 : frobNorm (adjCovDiff4D R U ξ e) = 0 :=
        sq_eq_zero_iff.mp (hall e (Finset.mem_univ e))
      exact frobNorm_eq_zero.mp he0
    · intro hd0
      unfold orbitCovLap4D
      rw [hd0]
      funext x
      unfold adjCovDiv4D adjCovTransport
      simp
  refine ⟨hiff, fun hlap ↦ ?_⟩
  have hd0 := hiff.mp hlap
  have hcov : ∀ (x : Site4D N) (μ : Fin 4),
      adjCovTransport R (U (x, μ)) (ξ (shiftSite4D x μ)) = ξ x := fun x μ ↦ by
    have he := congrFun hd0 (x, μ)
    unfold adjCovDiff4D at he
    exact sub_eq_zero.mp he
  have hcov_inv : ∀ (x : Site4D N) (μ : Fin 4),
      adjCovTransport R (U (x, μ))⁻¹ (ξ x) = ξ (shiftSite4D x μ) := fun x μ ↦ by
    rw [← hcov x μ, ← adjCovTransport_mul, inv_mul_cancel, adjCovTransport_one]
  refine ⟨fun x μ ↦ ⟨hcov x μ, ?_⟩, fun p ↦ ?_⟩
  · rw [← hcov x μ, frobNorm_adjCovTransport]
  · set x := p.1
    set μ := p.2.1.1
    set ν := p.2.1.2
    have hne : μ ≠ ν := ne_of_lt p.2.2
    have hplaq_tr : adjCovTransport R (plaquetteHolonomy4D U p) (ξ x) = ξ x := by
      unfold plaquetteHolonomy4D
      dsimp only [x, μ, ν]
      rw [adjCovTransport_mul, adjCovTransport_mul, adjCovTransport_mul,
        hcov_inv x ν, hcov_inv (shiftSite4D x ν) μ,
        shiftSite4D_comm x hne.symm, hcov (shiftSite4D x μ) ν, hcov x μ]
    unfold adjCovTransport at hplaq_tr
    set P := plaquetteHolonomy4D U p
    calc R.ρ P * ξ x
        = R.ρ P * ξ x * ((R.ρ P)ᴴ * R.ρ P) := by
          rw [R.ρ_conjTranspose_mul, Matrix.mul_one]
      _ = (R.ρ P * ξ x * (R.ρ P)ᴴ) * R.ρ P := by simp only [Matrix.mul_assoc]
      _ = ξ x * R.ρ P := by rw [hplaq_tr]

/-- **USOL3c (`orbitHorizontalProj_contact_minus_variance`):**
    Exact quotient horizontal projection (`Test G1` `Contact - Variance` identity):
    whenever `orbitCovLap4D R U ζ = adjCovDiv4D R U δA` and
    `δA_horiz := fun e ↦ δA e - adjCovDiff4D R U ζ e`,
    1. `adjCovDiv4D R U δA_horiz = 0` and
       `∀ η, ∑ e, frobInner (δA_horiz e) (adjCovDiff4D R U η e) = 0`;
    2. `∑ e : Link4D N, (frobNorm (δA_horiz e)) ^ 2 =
         ∑ e : Link4D N, (frobNorm (δA e)) ^ 2 -
           ∑ x : Site4D N, frobInner (adjCovDiv4D R U δA x) (ζ x)`. -/
theorem orbitHorizontalProj_contact_minus_variance
    {N : Fin 4 → ℕ} [∀ μ : Fin 4, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (U : Link4D N → G)
    (δA : Link4D N → Matrix (Fin d) (Fin d) ℂ)
    (ζ : Site4D N → Matrix (Fin d) (Fin d) ℂ)
    (hsol : orbitCovLap4D R U ζ = adjCovDiv4D R U δA) :
    let δA_horiz : Link4D N → Matrix (Fin d) (Fin d) ℂ :=
      fun e ↦ δA e - adjCovDiff4D R U ζ e
    adjCovDiv4D R U δA_horiz = 0 ∧
    (∀ η : Site4D N → Matrix (Fin d) (Fin d) ℂ,
      (∑ e : Link4D N, frobInner (δA_horiz e) (adjCovDiff4D R U η e)) = 0) ∧
    (∑ e : Link4D N, (frobNorm (δA_horiz e)) ^ 2) =
      (∑ e : Link4D N, (frobNorm (δA e)) ^ 2) -
        ∑ x : Site4D N, frobInner (adjCovDiv4D R U δA x) (ζ x) := by
  intro δA_horiz
  obtain ⟨hadj, -, hnn⟩ := orbitCovLap4D_selfAdjoint_and_nonneg R U
  have hdiv_sub : adjCovDiv4D R U δA_horiz = 0 := by
    funext x
    unfold adjCovDiv4D
    dsimp only [δA_horiz]
    have hlin : ∀ (g : G) (A B : Matrix (Fin d) (Fin d) ℂ),
        adjCovTransport R g (A - B) = adjCovTransport R g A - adjCovTransport R g B :=
      fun g A B ↦ by unfold adjCovTransport; rw [Matrix.mul_sub, Matrix.sub_mul]
    have hpt : ∀ μ : Fin 4,
        adjCovTransport R (U (backSite4D x μ, μ))⁻¹
            (δA (backSite4D x μ, μ) - adjCovDiff4D R U ζ (backSite4D x μ, μ)) -
          (δA (x, μ) - adjCovDiff4D R U ζ (x, μ)) =
        (adjCovTransport R (U (backSite4D x μ, μ))⁻¹ (δA (backSite4D x μ, μ)) -
            δA (x, μ)) -
          (adjCovTransport R (U (backSite4D x μ, μ))⁻¹
              (adjCovDiff4D R U ζ (backSite4D x μ, μ)) -
            adjCovDiff4D R U ζ (x, μ)) := fun μ ↦ by
      rw [hlin]; abel
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib]
    have hx_eq := congrFun hsol x
    unfold orbitCovLap4D adjCovDiv4D at hx_eq
    rw [hx_eq, sub_self]
    rfl
  have horth : ∀ η : Site4D N → Matrix (Fin d) (Fin d) ℂ,
      (∑ e : Link4D N, frobInner (δA_horiz e) (adjCovDiff4D R U η e)) = 0 := fun η ↦ by
    have hsym : (∑ e : Link4D N, frobInner (δA_horiz e) (adjCovDiff4D R U η e)) =
        ∑ e : Link4D N, frobInner (adjCovDiff4D R U η e) (δA_horiz e) :=
      Finset.sum_congr rfl fun e _ ↦ frobInner_symm _ _
    rw [hsym, hadj η δA_horiz, hdiv_sub]
    simp [frobInner_zero_right]
  refine ⟨hdiv_sub, horth, ?_⟩
  have hpyth_sum : (∑ e : Link4D N, (frobNorm (δA e)) ^ 2) =
      (∑ e : Link4D N, (frobNorm (δA_horiz e)) ^ 2) +
        2 * (∑ e : Link4D N, frobInner (δA_horiz e) (adjCovDiff4D R U ζ e)) +
        ∑ e : Link4D N, (frobNorm (adjCovDiff4D R U ζ e)) ^ 2 := by
    have hpt : ∀ e : Link4D N, (frobNorm (δA e)) ^ 2 =
        (frobNorm (δA_horiz e)) ^ 2 +
          2 * frobInner (δA_horiz e) (adjCovDiff4D R U ζ e) +
          (frobNorm (adjCovDiff4D R U ζ e)) ^ 2 := fun e ↦ by
      have hdecomp : δA e = δA_horiz e + adjCovDiff4D R U ζ e := by
        dsimp [δA_horiz]; abel
      rw [← frobInner_self_eq_frobNorm_sq, ← frobInner_self_eq_frobNorm_sq,
        ← frobInner_self_eq_frobNorm_sq]
      conv_lhs => rw [hdecomp]
      rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
        frobInner_symm (adjCovDiff4D R U ζ e) (δA_horiz e)]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth ζ, mul_zero, add_zero] at hpyth_sum
  have hvert : (∑ e : Link4D N, (frobNorm (adjCovDiff4D R U ζ e)) ^ 2) =
      ∑ x : Site4D N, frobInner (adjCovDiv4D R U δA x) (ζ x) := by
    rw [← (hnn ζ).1, hsol]
    exact Finset.sum_congr rfl fun x _ ↦ frobInner_symm _ _
  linarith

end OrbitCovariantLaplacian


/-!
## Section 4 (`USOL4`): Two-Sided `SU2Group` Abelian Zero Mode vs Twist-Eater Trivial Kernel Foils
-/

section SU2OrbitLaplacianFoils

/-- Skew-Hermitian traceless `𝔰𝔲(2)` basis element `i σ_1`. -/
def su2Gen1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), Complex.I; Complex.I, 0]

/-- Skew-Hermitian traceless `𝔰𝔲(2)` basis element `-i σ_2 = [[0, -1], [1, 0]]`. -/
def su2Gen2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -1; 1, 0]

/-- Skew-Hermitian traceless `𝔰𝔲(2)` Cartan basis element `i σ_3 = diag(i, -i)`. -/
def su2Gen3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, (0 : ℂ); 0, -Complex.I]

/-- Non-abelian `'t Hooft` quaternion twist-eater connection on `cube4 L`: carries
    `LatticeGaugeModel4D.su2DiagI` across the `x 0 = 0` hyperplane in direction `0`, `su2Swap`
    across the `x 1 = 0` hyperplane in direction `1`, and `1` elsewhere. -/
def su2TwistEaterCfg (L : ℕ) : Link4D (cube4 L) → SU2Group :=
  fun e ↦
    if e.2 = 0 then (if e.1 0 = 0 then LatticeGaugeModel4D.su2DiagI else 1)
    else if e.2 = 1 then (if e.1 1 = 0 then su2Swap else 1)
    else 1

private lemma su2DiagI_mul_su2Swap_comm :
    LatticeGaugeModel4D.su2DiagI * su2Swap * LatticeGaugeModel4D.su2DiagI⁻¹ * su2Swap⁻¹ =
      su2NegOne := by
  have h1 : (LatticeGaugeModel4D.su2DiagI * su2Swap *
      LatticeGaugeModel4D.su2DiagI⁻¹ * su2Swap⁻¹).1.1 = su2NegOne.1.1 := by
    change LatticeGaugeModel4D.su2DiagI.1.1 * su2Swap.1.1 *
        (su2FundRep.ρ LatticeGaugeModel4D.su2DiagI⁻¹) *
        (su2FundRep.ρ su2Swap⁻¹) = su2NegOne.1.1
    rw [rep_inv_eq_conjTranspose su2FundRep LatticeGaugeModel4D.su2DiagI,
      rep_inv_eq_conjTranspose su2FundRep su2Swap]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LatticeGaugeModel4D.su2DiagI, su2Swap, su2FundRep, su2NegOne,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  exact Subtype.ext (Subtype.ext h1)

/-- **USOL4 (`su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils`):**
    Two-sided `SU2Group` orbit-Laplacian controls on `cube4 L` (`[NeZero L]`):
    1. **`K3` Abelian `U(1)` Zero Mode:** `su2Gen1`, `su2Gen2`, `su2Gen3` are non-zero traceless
       skew-Hermitian `2 × 2` matrices, and for **every** abelian link configuration
       `U : Link4D (cube4 L) → SU2Group` commuting with `su2Gen3` (`∀ e, ρ(U e) * su2Gen3 =
       su2Gen3 * ρ(U e)`), the non-zero constant section `fun _ ↦ su2Gen3` satisfies
       `orbitCovLap4D su2FundRep U (fun _ ↦ su2Gen3) = 0`;
    2. **`G2-EAT` Non-Abelian Twist-Eater Trivial Kernel:** Every plaquette holonomy of
       `su2TwistEaterCfg L` is central (`1` or `su2NegOne`), yet **every** traceless section
       `ξ : Site4D (cube4 L) → Matrix (Fin 2) (Fin 2) ℂ` (`Matrix.trace (ξ 0) = 0`) satisfying
       `orbitCovLap4D su2FundRep (su2TwistEaterCfg L) ξ = 0` vanishes identically (`ξ = 0`). -/
theorem su2_abelian_zero_mode_vs_twistEater_trivial_kernel_foils
    (L : ℕ) [NeZero L] :
    ((su2Gen1)ᴴ = -su2Gen1 ∧ Matrix.trace su2Gen1 = 0 ∧
      (su2Gen2)ᴴ = -su2Gen2 ∧ Matrix.trace su2Gen2 = 0 ∧
      (su2Gen3)ᴴ = -su2Gen3 ∧ Matrix.trace su2Gen3 = 0 ∧ 0 < frobNorm su2Gen3) ∧
    (∀ U : Link4D (cube4 L) → SU2Group,
      (∀ e : Link4D (cube4 L),
        su2FundRep.ρ (U e) * su2Gen3 = su2Gen3 * su2FundRep.ρ (U e)) →
      orbitCovLap4D su2FundRep U (fun _ ↦ su2Gen3) = 0) ∧
    (∀ p : Plaquette4D (cube4 L),
      plaquetteHolonomy4D (su2TwistEaterCfg L) p = 1 ∨
      plaquetteHolonomy4D (su2TwistEaterCfg L) p = su2NegOne) ∧
    (∀ ξ : Site4D (cube4 L) → Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace (ξ 0) = 0 →
      orbitCovLap4D su2FundRep (su2TwistEaterCfg L) ξ = 0 →
      ξ = 0) := by
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have _ : ∀ μ : Fin 4, NeZero (cube4 L μ) := fun _ ↦ inferInstance
  have hgens : (su2Gen1)ᴴ = -su2Gen1 ∧ Matrix.trace su2Gen1 = 0 ∧
      (su2Gen2)ᴴ = -su2Gen2 ∧ Matrix.trace su2Gen2 = 0 ∧
      (su2Gen3)ᴴ = -su2Gen3 ∧ Matrix.trace su2Gen3 = 0 ∧ 0 < frobNorm su2Gen3 := by
    have hs1 : (su2Gen1)ᴴ = -su2Gen1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Gen1]
    have ht1 : Matrix.trace su2Gen1 = 0 := by simp [su2Gen1, Matrix.trace_fin_two]
    have hs2 : (su2Gen2)ᴴ = -su2Gen2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Gen2]
    have ht2 : Matrix.trace su2Gen2 = 0 := by simp [su2Gen2, Matrix.trace_fin_two]
    have hs3 : (su2Gen3)ᴴ = -su2Gen3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [su2Gen3]
    have ht3 : Matrix.trace su2Gen3 = 0 := by simp [su2Gen3, Matrix.trace_fin_two]
    have hne3 : su2Gen3 ≠ 0 := by
      intro h0
      have h00 := congrFun (congrFun h0 0) 0
      simp [su2Gen3, Complex.I_ne_zero] at h00
    exact ⟨hs1, ht1, hs2, ht2, hs3, ht3, frobNorm_pos_iff.mpr hne3⟩
  have hab_zero : ∀ U : Link4D (cube4 L) → SU2Group,
      (∀ e : Link4D (cube4 L),
        su2FundRep.ρ (U e) * su2Gen3 = su2Gen3 * su2FundRep.ρ (U e)) →
      orbitCovLap4D su2FundRep U (fun _ ↦ su2Gen3) = 0 := fun U hcomm ↦ by
    refine (orbitCovLap4D_eq_zero_iff_covConst_and_plaqComm su2FundRep U (fun _ ↦ su2Gen3)).1.mpr ?_
    funext e
    unfold adjCovDiff4D adjCovTransport
    rw [hcomm e, Matrix.mul_assoc, su2FundRep.ρ_unitary (U e), Matrix.mul_one, sub_self]
    rfl
  have hplaq_cent : ∀ p : Plaquette4D (cube4 L),
      plaquetteHolonomy4D (su2TwistEaterCfg L) p = 1 ∨
      plaquetteHolonomy4D (su2TwistEaterCfg L) p = su2NegOne := fun p ↦ by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
    have hne : μ ≠ ν := ne_of_lt hlt
    have hshift_indep : ∀ (z : Site4D (cube4 L)) (α β : Fin 4), α ≠ β →
        su2TwistEaterCfg L (shiftSite4D z β, α) = su2TwistEaterCfg L (z, α) := fun z α β hαβ ↦ by
      unfold su2TwistEaterCfg shiftSite4D
      by_cases h0 : α = 0
      · subst h0
        have hb : (0 : Fin 4) ≠ β := hαβ
        simp [Function.update_of_ne hb]
      · by_cases h1 : α = 1
        · subst h1
          have hb : (1 : Fin 4) ≠ β := hαβ
          simp [h0, Function.update_of_ne hb]
        · simp [h0, h1]
    unfold plaquetteHolonomy4D
    dsimp only
    rw [hshift_indep x ν μ hne.symm, hshift_indep x μ ν hne]
    -- Now the plaquette holonomy is the group commutator `[U(x, μ), U(x, ν)]`:
    fin_cases μ <;> fin_cases ν
    all_goals try exact absurd hlt (by decide)
    · -- μ = 0, ν = 1
      change su2TwistEaterCfg L (x, 0) * su2TwistEaterCfg L (x, 1) *
          (su2TwistEaterCfg L (x, 0))⁻¹ * (su2TwistEaterCfg L (x, 1))⁻¹ = 1 ∨
        su2TwistEaterCfg L (x, 0) * su2TwistEaterCfg L (x, 1) *
          (su2TwistEaterCfg L (x, 0))⁻¹ * (su2TwistEaterCfg L (x, 1))⁻¹ = su2NegOne
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
      · have hu0 : su2TwistEaterCfg L (x, 0) = LatticeGaugeModel4D.su2DiagI := by
          simp [su2TwistEaterCfg, hx0]
        have hu1 : su2TwistEaterCfg L (x, 1) = su2Swap := by
          simp [su2TwistEaterCfg, hx1]
        rw [hu0, hu1]
        exact Or.inr su2DiagI_mul_su2Swap_comm
      · left; simp [su2TwistEaterCfg, hx0, hx1]
      · left; simp [su2TwistEaterCfg, hx0, hx1]
      · left; simp [su2TwistEaterCfg, hx0, hx1]
    · simp [su2TwistEaterCfg]
    · simp [su2TwistEaterCfg]
    · simp [su2TwistEaterCfg]
    · simp [su2TwistEaterCfg]
    · simp [su2TwistEaterCfg]
  refine ⟨hgens, hab_zero, hplaq_cent, fun ξ htr hlap ↦ ?_⟩
  obtain ⟨hcov, -⟩ :=
    (orbitCovLap4D_eq_zero_iff_covConst_and_plaqComm su2FundRep (su2TwistEaterCfg L) ξ).2 hlap
  let loopSite (μ : Fin 4) (k : ℕ) : Site4D (cube4 L) :=
    Function.update (0 : Site4D (cube4 L)) μ ((k : ℕ) : ZMod (cube4 L μ))
  have hloop_shift : ∀ (μ : Fin 4) (k : ℕ),
      shiftSite4D (loopSite μ k) μ = loopSite μ (k + 1) := fun μ k ↦ by
    funext α
    unfold shiftSite4D loopSite
    by_cases hα : α = μ
    · subst hα
      rw [Function.update_self, Function.update_self, Function.update_self]
      push_cast; rfl
    · rw [Function.update_of_ne hα, Function.update_of_ne hα, Function.update_of_ne hα]
  have hloop_tail : ∀ (μ : Fin 4), (μ = 0 ∨ μ = 1) →
      ∀ j : ℕ, j ≤ L - 1 → ξ (loopSite μ (L - j)) = ξ 0 := by
    intro μ hμ j
    induction j with
    | zero =>
      intro _
      have hL0 : loopSite μ L = 0 := by
        funext α
        unfold loopSite
        by_cases hα : α = μ
        · subst hα
          rw [Function.update_self]
          exact CharP.cast_eq_zero (ZMod (cube4 L α)) (cube4 L α)
        · rw [Function.update_of_ne hα]
      rw [Nat.sub_zero, hL0]
    | succ j ih =>
      intro hj
      set k := L - (j + 1)
      have hk1 : 1 ≤ k := by omega
      have hk_lt : k < L := by omega
      have hk_succ : k + 1 = L - j := by omega
      have hk_ne0 : ((k : ℕ) : ZMod (cube4 L μ)) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        have hlt_c : k < cube4 L μ := hk_lt
        rw [ZMod.val_natCast_of_lt hlt_c, ZMod.val_zero] at hv
        omega
      have hcfg1 : su2TwistEaterCfg L (loopSite μ k, μ) = 1 := by
        rcases hμ with rfl | rfl
        · unfold su2TwistEaterCfg loopSite
          simp only [↓reduceIte, Function.update_self]
          simp [hk_ne0]
        · unfold su2TwistEaterCfg loopSite
          have h10 : (1 : Fin 4) ≠ 0 := by decide
          simp only [h10, ↓reduceIte, Function.update_self]
          simp [hk_ne0]
      have hstep := (hcov (loopSite μ k) μ).1
      rw [hcfg1, adjCovTransport_one, hloop_shift, hk_succ] at hstep
      exact hstep.symm.trans (ih (by omega))
  have h1_sub : L - (L - 1) = 1 := by omega
  -- Polyakov loop along `μ = 0` gives `adjCovTransport su2FundRep su2DiagI (ξ 0) = ξ 0`:
  have htr_diag : adjCovTransport su2FundRep LatticeGaugeModel4D.su2DiagI (ξ 0) = ξ 0 := by
    have h0 := (hcov (loopSite 0 0) 0).1
    have hl0 : loopSite 0 0 = 0 := by
      funext α; unfold loopSite
      by_cases hα : α = 0
      · subst hα; rw [Function.update_self]; simp
      · rw [Function.update_of_ne hα]
    have hcfg0 : su2TwistEaterCfg L (0, 0) = LatticeGaugeModel4D.su2DiagI := by
      unfold su2TwistEaterCfg; simp
    have h1 := hloop_tail 0 (Or.inl rfl) (L - 1) le_rfl
    rw [h1_sub] at h1
    rw [hloop_shift, zero_add, h1, hl0, hcfg0] at h0
    exact h0
  -- Polyakov loop along `μ = 1` gives `adjCovTransport su2FundRep su2Swap (ξ 0) = ξ 0`:
  have htr_swap : adjCovTransport su2FundRep su2Swap (ξ 0) = ξ 0 := by
    have h0 := (hcov (loopSite 1 0) 1).1
    have hl0 : loopSite 1 0 = 0 := by
      funext α; unfold loopSite
      by_cases hα : α = 1
      · subst hα; rw [Function.update_self]; simp
      · rw [Function.update_of_ne hα]
    have hcfg1 : su2TwistEaterCfg L (0, 1) = su2Swap := by
      unfold su2TwistEaterCfg; simp [show (1 : Fin 4) ≠ 0 by decide]
    have h1 := hloop_tail 1 (Or.inr rfl) (L - 1) le_rfl
    rw [h1_sub] at h1
    rw [hloop_shift, zero_add, h1, hl0, hcfg1] at h0
    exact h0
  have hcomm_diag :
      su2FundRep.ρ LatticeGaugeModel4D.su2DiagI * ξ 0 =
        ξ 0 * su2FundRep.ρ LatticeGaugeModel4D.su2DiagI := by
    unfold adjCovTransport at htr_diag
    calc su2FundRep.ρ LatticeGaugeModel4D.su2DiagI * ξ 0
        = su2FundRep.ρ LatticeGaugeModel4D.su2DiagI * ξ 0 *
            ((su2FundRep.ρ LatticeGaugeModel4D.su2DiagI)ᴴ *
              su2FundRep.ρ LatticeGaugeModel4D.su2DiagI) := by
          rw [su2FundRep.ρ_conjTranspose_mul, Matrix.mul_one]
      _ = (su2FundRep.ρ LatticeGaugeModel4D.su2DiagI * ξ 0 *
            (su2FundRep.ρ LatticeGaugeModel4D.su2DiagI)ᴴ) *
            su2FundRep.ρ LatticeGaugeModel4D.su2DiagI := by simp only [Matrix.mul_assoc]
      _ = ξ 0 * su2FundRep.ρ LatticeGaugeModel4D.su2DiagI := by rw [htr_diag]
  have hcomm_swap : su2FundRep.ρ su2Swap * ξ 0 = ξ 0 * su2FundRep.ρ su2Swap := by
    unfold adjCovTransport at htr_swap
    calc su2FundRep.ρ su2Swap * ξ 0
        = su2FundRep.ρ su2Swap * ξ 0 *
            ((su2FundRep.ρ su2Swap)ᴴ * su2FundRep.ρ su2Swap) := by
          rw [su2FundRep.ρ_conjTranspose_mul, Matrix.mul_one]
      _ = (su2FundRep.ρ su2Swap * ξ 0 * (su2FundRep.ρ su2Swap)ᴴ) *
            su2FundRep.ρ su2Swap := by simp only [Matrix.mul_assoc]
      _ = ξ 0 * su2FundRep.ρ su2Swap := by rw [htr_swap]
  -- Deduce `ξ 0 = 0`:
  have hξ0 : ξ 0 = 0 := by
    have hd01 : Complex.I * ξ 0 0 1 = -(ξ 0 0 1 * Complex.I) := by
      simpa [su2FundRep, LatticeGaugeModel4D.su2DiagI, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun hcomm_diag 0) 1
    have hx01 : ξ 0 0 1 = 0 := by
      have h2 : (2 : ℂ) * (Complex.I * ξ 0 0 1) = 0 := by linear_combination hd01
      rcases mul_eq_zero.mp h2 with h20 | hI0
      · norm_num at h20
      · exact (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
    have hd10 : -(Complex.I * ξ 0 1 0) = ξ 0 1 0 * Complex.I := by
      simpa [su2FundRep, LatticeGaugeModel4D.su2DiagI, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun hcomm_diag 1) 0
    have hx10 : ξ 0 1 0 = 0 := by
      have h2 : (2 : ℂ) * (Complex.I * ξ 0 1 0) = 0 := by linear_combination -hd10
      rcases mul_eq_zero.mp h2 with h20 | hI0
      · norm_num at h20
      · exact (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero
    have hs01 : ξ 0 1 1 = ξ 0 0 0 := by
      simpa [su2FundRep, su2Swap, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun hcomm_swap 0) 1
    rw [Matrix.trace_fin_two] at htr
    have hx00 : ξ 0 0 0 = 0 := by
      have h2 : (2 : ℂ) * ξ 0 0 0 = 0 := by linear_combination htr - hs01
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hx11 : ξ 0 1 1 = 0 := by linear_combination htr - hx00
    ext i j
    fin_cases i <;> fin_cases j
    · exact hx00
    · exact hx01
    · exact hx10
    · exact hx11
  -- Propagate `frobNorm (ξ x) = frobNorm (ξ 0) = 0` across all of `cube4 L`:
  have hwalk : ∀ (z : Site4D (cube4 L)) (μ : Fin 4) (n : ℕ),
      frobNorm (ξ (Function.update z μ (z μ + ((n : ℕ) : ZMod (cube4 L μ))))) =
        frobNorm (ξ z) := by
    intro z μ n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Function.update_eq_self]
    | succ n ih =>
      have hstep : Function.update z μ (z μ + ((n + 1 : ℕ) : ZMod (cube4 L μ))) =
          shiftSite4D (Function.update z μ (z μ + ((n : ℕ) : ZMod (cube4 L μ)))) μ := by
        funext α
        unfold shiftSite4D
        by_cases hα : α = μ
        · subst hα
          rw [Function.update_self, Function.update_self, Function.update_self]
          push_cast; ring
        · rw [Function.update_of_ne hα, Function.update_of_ne hα, Function.update_of_ne hα]
      rw [hstep, (hcov _ μ).2, ih]
  have hwalk0 : ∀ (z : Site4D (cube4 L)) (μ : Fin 4) (v : ZMod (cube4 L μ)),
      z μ = 0 → frobNorm (ξ (Function.update z μ v)) = frobNorm (ξ z) := by
    intro z μ v hz
    have hv : z μ + ((v.val : ℕ) : ZMod (cube4 L μ)) = v := by
      rw [hz, zero_add, ZMod.natCast_zmod_val]
    rw [← hv]
    exact hwalk z μ v.val
  funext x
  set z₀ : Site4D (cube4 L) := 0
  set z₁ : Site4D (cube4 L) := Function.update z₀ 0 (x 0)
  set z₂ : Site4D (cube4 L) := Function.update z₁ 1 (x 1)
  set z₃ : Site4D (cube4 L) := Function.update z₂ 2 (x 2)
  set z₄ : Site4D (cube4 L) := Function.update z₃ 3 (x 3)
  have hz4_eq : z₄ = x := by
    ext α
    fin_cases α <;> simp [z₄, z₃, z₂, z₁, z₀]
  have hn1 : frobNorm (ξ z₁) = frobNorm (ξ z₀) := hwalk0 z₀ 0 (x 0) rfl
  have hn2 : frobNorm (ξ z₂) = frobNorm (ξ z₁) :=
    hwalk0 z₁ 1 (x 1) (by simp [z₁, z₀])
  have hn3 : frobNorm (ξ z₃) = frobNorm (ξ z₂) :=
    hwalk0 z₂ 2 (x 2) (by simp [z₂, z₁, z₀])
  have hn4 : frobNorm (ξ z₄) = frobNorm (ξ z₃) :=
    hwalk0 z₃ 3 (x 3) (by simp [z₃, z₂, z₁, z₀])
  have hnorm0 : frobNorm (ξ x) = 0 := by
    rw [← hz4_eq, hn4, hn3, hn2, hn1]
    dsimp [z₀]
    rw [hξ0, frobNorm_zero]
  exact frobNorm_eq_zero.mp hnorm0

end SU2OrbitLaplacianFoils

end

end Aperanton.UVSubExpCompositeAndOrbitLaplacian4D
