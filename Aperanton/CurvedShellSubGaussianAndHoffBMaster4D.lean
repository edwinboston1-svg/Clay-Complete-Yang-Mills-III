/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
import Aperanton.RescaledOffDiagShellBound4D

/-!
# Curved Single-Shell `(1/18) I` Fibre Floor, Herbst Log-Sobolev Sub-Gaussian MGF, `GD2`
`β_std ≥ 164` Tail, and UV-Capped `DGSD` Multiscale `hoffB` Master Closure
(`Aperanton.CurvedShellSubGaussianAndHoffBMaster4D`, `CSHM1`–`CSHM5`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 53 (`CSHM1`–`CSHM5`, pre-code stake `723d436c48`).

`W = 0` on square-completion Schur duality, Herbst differential calculus, exponential bounds, and
UV-capped shell monotonicity.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## What this file holds (`7` public declarations)

1. **`CSHM1` (`cshmDualMatrix`, `allM0_curved_singleBlock_fibre_coercivity`,
   `allM0_curved_fibre_one_eighteenth_floor`):**
   Combines `WFSA1`'s all-`M₀ ≥ 1` (`m_cov = 1`, `96`-plaquette) `ℤ⁴`-covering dual-witness Schur
   floor (`γ_win = 1 / 9`) with small-field curved plaquette attenuation (`ε_sf ≤ 1 / 4`) and
   paramagnetic curvature perturbation (`δ_curv ≤ 1 / 36`) to prove the global curved fibre
   coercivity floor `(1 / 18) * ∑_{b, i} (c_fib b i)² ≤ ∑_b Q_curv b` for ALL `M₀ ≥ 1`.
2. **`CSHM2` (`herbst_lsi_subgaussian_mgf_le`):**
   Zero-PDE singularity-free differential proof of Herbst's theorem on any probability space
   `(Ω_f, μ_f)` across ALL `t : ℝ`: `∫ x, exp(t * X x) ∂μ_f ≤ exp((1 / 2) * (L_lip² / κ_lsi) * t²)`.
3. **`CSHM3` (`gd2_block96_complement_tail_at_164`):**
   Proves via `Real.exp_one_gt_d9` that for every `β_std ≥ 164` at `ε_sf = 1 / 12`,
   `(1 - 1 / 12) * (1 / 9) - 1 / 36 > 1 / 18` and
   `96 * (16 * exp(-(3 / 4) * β_std * (1 / 12))) < 1 / 16`.
4. **`CSHM4` (`multiscale_tower_subgaussian_mgf_of_dgsd_sum`):**
   Inductive `J`-shell conditional tower sub-Gaussian MGF theorem absorbing bounded curved
   remainders `|rem| ≤ C_rem * R⁻⁴` and summing shell variances via `DGSD2` (`∑_{j < J} σ_j² ≤
   C_dgsd * R⁻⁴`).
5. **`CSHM5` (`curved_uvCapped_hoffB_twoLoopSchedule_master`):**
   Master UV-capped `hoffB` closure along `twoLoopSpacing ℓ_conf M₀` from `hsplit_uv` on
   `(0, r_UV]`.

## Candor (`Law 51`)

* `CSHM1`–`CSHM4` are proved unconditionally from their typed quadratic-witness, Log-Sobolev, and
  shell-variance hypotheses, and `CSHM5` reduces two-loop `hoffB` to `hsplit_uv` on `(0, r_UV]`
  without discharging the curved non-abelian Bakry–Émery curvature hypothesis on `linkHaar4D`
  unconditionally from `wilsonAction4D` inside this file.
* `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`.
  The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecEuclideanModel4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ActionVarianceFloor4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.OffDiagGapMesh
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GaugeInvCompositeOpRG4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.RescaledOffDiagShellBound4D

noncomputable section

/-! ## Section 1 (`CSHM1`): All-`M₀ ≥ 1` Curved Single-Block `(1 / 18) I` Fibre Floor -/

/-- Single-block `F₀ × F₀` symmetric dual-plaquette Schur witness matrix
    `S_Y = Y^T D₀ + D₀^T Y - Y^T Y`. -/
def cshmDualMatrix {P F₀ : Type*} [Fintype P] (D₀ Y : P → F₀ → ℝ) (i j : F₀) : ℝ :=
  ∑ p : P, (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j)

/-- **`CSHM1a` (`allM0_curved_singleBlock_fibre_coercivity`):**
    Transfers the `m_cov = 1` single-block `ℤ⁴`-covering Schur witness `Y` (`D_nbr r ^T Y = 0`,
    `γ_win ∑_i (c₀ i)² ≤ c₀^T S_Y c₀`) to any curved small-field block quadratic form `Q_curv`
    satisfying `(1 - ε_sf) * ∑_p (curl b p)² - δ_curv * ∑_i (c_fib b i)² ≤ Q_curv b` (`ε_sf ≤ 1`),
    holding for **every** finite torus `B` (`M₀ ≥ 1`, including `M₀ = 1` self-wrap!). -/
theorem allM0_curved_singleBlock_fibre_coercivity
    {B Nbr P F₀ : Type*} [Fintype B] [Fintype Nbr] [Fintype P] [Fintype F₀]
    (D₀ Y : P → F₀ → ℝ) (D_nbr : Nbr → P → F₀ → ℝ)
    (nbr : B → Nbr → B) (curl : B → P → ℝ) (c_fib : B → F₀ → ℝ)
    (Q_curv : B → ℝ) {γ_win ε_sf δ_curv : ℝ} (hε_le1 : ε_sf ≤ 1)
    (hcurl : ∀ (b : B) (p : P),
      curl b p =
        ∑ i : F₀, D₀ p i * c_fib b i +
          ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j)
    (horth : ∀ (r : Nbr) (j i : F₀), ∑ p : P, D_nbr r p j * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      γ_win * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * cshmDualMatrix D₀ Y i j * c₀ j)
    (hcurv : ∀ b : B,
      (1 - ε_sf) * (∑ p : P, (curl b p) ^ 2) -
        δ_curv * (∑ i : F₀, (c_fib b i) ^ 2) ≤ Q_curv b) :
    (γ_win * (1 - ε_sf) - δ_curv) * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤
      ∑ b : B, Q_curv b := by
  have h1m_nn : 0 ≤ 1 - ε_sf := sub_nonneg.mpr hε_le1
  have hflat : ∀ b : B,
      γ_win * ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ p : P, (curl b p) ^ 2 := fun b ↦ by
    let A : P → ℝ := fun p ↦ ∑ i : F₀, D₀ p i * c_fib b i
    let E : P → ℝ := fun p ↦ ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j
    let Q : P → ℝ := fun p ↦ ∑ i : F₀, Y p i * c_fib b i
    have hcross : ∑ p : P, E p * Q p = 0 := by
      calc ∑ p : P, E p * Q p
          = ∑ p : P, ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun p _ ↦ by
                dsimp only [E, Q]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [Finset.sum_mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ r : Nbr, ∑ p : P, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i := Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ p : P, ∑ i : F₀,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀, ∑ p : P,
              c_fib (nbr b r) j * (D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Nbr, ∑ j : F₀, ∑ i : F₀,
              c_fib (nbr b r) j * (∑ p : P, D_nbr r p j * Y p i) * c_fib b i :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦
              Finset.sum_eq_zero fun i _ ↦ by rw [horth r j i]; ring
    have hquad :
        (∑ i : F₀, ∑ j : F₀, c_fib b i * cshmDualMatrix D₀ Y i j * c_fib b j) =
          ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
      calc ∑ i : F₀, ∑ j : F₀, c_fib b i * cshmDualMatrix D₀ Y i j * c_fib b j
          = ∑ i : F₀, ∑ j : F₀, ∑ p : P,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                unfold cshmDualMatrix; rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ i : F₀, ∑ p : P, ∑ j : F₀,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p : P, ∑ i : F₀, ∑ j : F₀,
              c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j :=
              Finset.sum_comm
        _ = ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hpt : ∀ i j : F₀,
                  c_fib b i * (Y p i * D₀ p j + D₀ p i * Y p j - Y p i * Y p j) * c_fib b j =
                    (Y p i * c_fib b i) * (D₀ p j * c_fib b j) +
                      (D₀ p i * c_fib b i) * (Y p j * c_fib b j) -
                      (Y p i * c_fib b i) * (Y p j * c_fib b j) := fun _ _ ↦ by ring
              simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
              dsimp only [A, Q]; ring
    have hsq :
        (∑ p : P, (curl b p) ^ 2) - ∑ p : P, (2 * A p * Q p - (Q p) ^ 2) =
          ∑ p : P, (A p + E p - Q p) ^ 2 := by
      have hpt : ∀ p : P,
          (curl b p) ^ 2 - (2 * A p * Q p - (Q p) ^ 2) =
            (A p + E p - Q p) ^ 2 + 2 * (E p * Q p) := fun p ↦ by
        rw [hcurl b p]; dsimp only [A, E]; ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ ↦ hpt p,
        Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    have hnn : 0 ≤ ∑ p : P, (A p + E p - Q p) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpsd_b := hpsd (c_fib b)
    rw [hquad] at hpsd_b
    linarith
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hm := mul_le_mul_of_nonneg_left (hflat b) h1m_nn
  have hc := hcurv b
  linarith

/-- **`CSHM1b` (`allM0_curved_fibre_one_eighteenth_floor`):**
    At `WFSA1`'s exact `γ_win = 1 / 9` rational Schur floor, small-field cosine attenuation
    `ε_sf ≤ 1 / 4` and curvature remainder `δ_curv ≤ 1 / 36` yield the global curved fibre floor
    `(1 / 18) * ∑_{b, i} (c_fib b i)² ≤ ∑_b Q_curv b` for ALL `M₀ ≥ 1`! -/
theorem allM0_curved_fibre_one_eighteenth_floor
    {B Nbr P F₀ : Type*} [Fintype B] [Fintype Nbr] [Fintype P] [Fintype F₀]
    (D₀ Y : P → F₀ → ℝ) (D_nbr : Nbr → P → F₀ → ℝ)
    (nbr : B → Nbr → B) (curl : B → P → ℝ) (c_fib : B → F₀ → ℝ)
    (Q_curv : B → ℝ) {ε_sf δ_curv : ℝ}
    (hε : ε_sf ≤ 1 / 4) (hδ : δ_curv ≤ 1 / 36)
    (hcurl : ∀ (b : B) (p : P),
      curl b p =
        ∑ i : F₀, D₀ p i * c_fib b i +
          ∑ r : Nbr, ∑ j : F₀, D_nbr r p j * c_fib (nbr b r) j)
    (horth : ∀ (r : Nbr) (j i : F₀), ∑ p : P, D_nbr r p j * Y p i = 0)
    (hpsd : ∀ c₀ : F₀ → ℝ,
      (1 / 9 : ℝ) * ∑ i : F₀, (c₀ i) ^ 2 ≤
        ∑ i : F₀, ∑ j : F₀, c₀ i * cshmDualMatrix D₀ Y i j * c₀ j)
    (hcurv : ∀ b : B,
      (1 - ε_sf) * (∑ p : P, (curl b p) ^ 2) -
        δ_curv * (∑ i : F₀, (c_fib b i) ^ 2) ≤ Q_curv b) :
    (1 / 18 : ℝ) * ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 ≤ ∑ b : B, Q_curv b := by
  have hε1 : ε_sf ≤ 1 := by linarith
  have h1 := allM0_curved_singleBlock_fibre_coercivity D₀ Y D_nbr nbr curl c_fib Q_curv hε1
    hcurl horth hpsd hcurv
  have hcoef : (1 / 18 : ℝ) ≤ (1 / 9 : ℝ) * (1 - ε_sf) - δ_curv := by linarith
  have hsum_nn : 0 ≤ ∑ b : B, ∑ i : F₀, (c_fib b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hcoef hsum_nn).trans h1

/-! ## Section 2 (`CSHM2`): Herbst Log-Sobolev / Brascamp–Lieb Sub-Gaussian MGF Engine -/

private lemma hasDerivAt_mgf_bounded
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (s₀ : ℝ) :
    0 < ∫ x, Real.exp (s₀ * X x) ∂μ_f ∧
    HasDerivAt (fun s : ℝ ↦ ∫ x, Real.exp (s * X x) ∂μ_f)
      (∫ x, X x * Real.exp (s₀ * X x) ∂μ_f) s₀ := by
  obtain ⟨x₀, -⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ := μ_f) (s := Set.univ)
    (by rw [measure_univ]; exact one_ne_zero)
  have hBX_nn : 0 ≤ B_X := (abs_nonneg (X x₀)).trans (hX_b x₀)
  have hint : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * X x)) μ_f := fun s ↦ by
    refine (integrable_const (Real.exp (|s| * B_X))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul s))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    exact (le_abs_self _).trans
      ((abs_mul s (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s)))
  have hpos : 0 < ∫ x, Real.exp (s₀ * X x) ∂μ_f := by
    have hlo : ∀ x : Ω_f, Real.exp (-(|s₀| * B_X)) ≤ Real.exp (s₀ * X x) := fun x ↦ by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(s₀ * X x) ≤ |s₀ * X x| := neg_le_abs _
      have h2 : |s₀ * X x| ≤ |s₀| * B_X :=
        (abs_mul s₀ (X x)).trans_le (mul_le_mul_of_nonneg_left (hX_b x) (abs_nonneg s₀))
      linarith
    have hm := integral_mono (integrable_const _) (hint s₀) hlo
    rw [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  refine ⟨hpos, ?_⟩
  set C_dom : ℝ := B_X * Real.exp ((|s₀| + 1) * B_X)
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 s₀, AEStronglyMeasurable (fun x ↦ Real.exp (s * X x)) μ_f :=
    Eventually.of_forall fun s ↦ (hint s).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun x ↦ X x * Real.exp (s₀ * X x)) μ_f :=
    hX_m.mul (hint s₀).aestronglyMeasurable
  have h_bound : ∀ᵐ x : Ω_f ∂μ_f, ∀ s ∈ Metric.ball s₀ 1,
      ‖X x * Real.exp (s * X x)‖ ≤ C_dom := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |s₀| + 1 := by linarith [abs_sub_abs_le_abs_sub s s₀]
    have harg : s * X x ≤ (|s₀| + 1) * B_X :=
      (le_abs_self _).trans ((abs_mul s (X x)).trans_le
        (mul_le_mul hs_abs (hX_b x) (abs_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hX_b x) (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le hBX_nn
  have h_diff : ∀ᵐ x : Ω_f ∂μ_f, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun r : ℝ ↦ Real.exp (r * X x)) (X x * Real.exp (s * X x)) s := by
    refine Eventually.of_forall fun x s _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ r * X x) (X x) s :=
      ((hasDerivAt_id s).mul_const (X x)).congr_deriv (one_mul _)
    exact hlin.exp.congr_deriv (mul_comm _ _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ_f) (F := fun (s : ℝ) (x : Ω_f) ↦ Real.exp (s * X x))
    (F' := fun (s : ℝ) (x : Ω_f) ↦ X x * Real.exp (s * X x))
    (x₀ := s₀) (bound := fun _ ↦ C_dom)
    (Metric.ball_mem_nhds s₀ one_pos)
    hF_meas (hint s₀) hF'_meas h_bound (integrable_const C_dom) h_diff).2

private lemma herbst_pos_ray
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi_pos : ∀ s : ℝ, 0 < s →
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (ht : 0 < t) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2) := by
  let Λ : ℝ → ℝ := fun s ↦ ∫ x, Real.exp (s * X x) ∂μ_f
  let Λ' : ℝ → ℝ := fun s ↦ ∫ x, X x * Real.exp (s * X x) ∂μ_f
  have hΛ := fun s ↦ hasDerivAt_mgf_bounded μ_f hX_m hX_b s
  have hΛ0 : Λ 0 = 1 := by
    dsimp only [Λ]; simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul]
  have hΛ'0 : Λ' 0 = 0 := by
    dsimp only [Λ']; simp only [zero_mul, Real.exp_zero, mul_one]; exact hmean
  let G : ℝ → ℝ := fun s ↦ Real.log (Λ s) - c * s ^ 2
  let G' : ℝ → ℝ := fun s ↦ Λ' s / Λ s - 2 * c * s
  have hdG : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦ by
    have hlog : HasDerivAt (fun r ↦ Real.log (Λ r)) (Λ' s / Λ s) s :=
      ((hΛ s).2).log ((hΛ s).1).ne'
    have hquad : HasDerivAt (fun r : ℝ ↦ c * r ^ 2) (2 * c * s) s := by
      have h1 := ((hasDerivAt_id s).pow 2).const_mul c
      exact h1.congr_deriv (by dsimp only [id]; ring)
    exact hlog.sub hquad
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [hΛ0, Real.log_one]; ring
  have hG'0 : G' 0 = 0 := by dsimp only [G']; rw [hΛ'0, hΛ0]; ring
  let Q : ℝ → ℝ := fun s ↦ G s / s
  have hdQ : ∀ s : ℝ, 0 < s → HasDerivAt Q ((G' s * s - G s) / s ^ 2) s := fun s hs ↦ by
    have h1 := (hdG s).div (hasDerivAt_id s) hs.ne'
    exact h1.congr_deriv (by dsimp only [id]; ring)
  have hQ_anti : AntitoneOn Q (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs ↦ ((hdQ s hs).continuousAt).continuousWithinAt
    · exact fun s hs ↦
        ((hdQ s (by rwa [interior_Ioi] at hs)).differentiableAt).differentiableWithinAt
    · intro s hs
      rw [interior_Ioi, Set.mem_Ioi] at hs
      rw [(hdQ s hs).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg s)
      have hΛ_pos : 0 < Λ s := (hΛ s).1
      have hlsi_s := hlsi_pos s hs
      change s * Λ' s - Λ s * Real.log (Λ s) ≤ c * s ^ 2 * Λ s at hlsi_s
      have hmul : (G' s * s - G s) * Λ s =
          (s * Λ' s - Λ s * Real.log (Λ s)) - c * s ^ 2 * Λ s := by
        dsimp only [G', G]
        field_simp [hΛ_pos.ne']
        ring
      have hnp : (G' s * s - G s) * Λ s ≤ 0 := by linarith
      nlinarith
  have hsl : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hdG 0).tendsto_slope_zero_right
    rw [hG'0] at h1
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_)
    simp only [zero_add, hG0, sub_zero, smul_eq_mul]
    dsimp only [Q]
    ring
  have hQt_le : ∀ᶠ s : ℝ in 𝓝[>] 0, Q t ≤ Q s := by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact hQ_anti hs.1 ht hs.2
  have hQt_np : Q t ≤ 0 := ge_of_tendsto hsl hQt_le
  have hGt_np : G t ≤ 0 := by
    dsimp only [Q] at hQt_np
    have hm := mul_nonpos_of_nonpos_of_nonneg hQt_np ht.le
    rwa [div_mul_cancel₀ _ ht.ne'] at hm
  have hlog_le : Real.log (Λ t) ≤ c * t ^ 2 := by dsimp only [G] at hGt_np; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log ((hΛ t).1)] at hexp

/-- **`CSHM2` (`herbst_lsi_subgaussian_mgf_le`):**
    **Herbst's Log-Sobolev / Brascamp–Lieb Sub-Gaussian Theorem (Zero PDEs, All `t : ℝ`):**
    On any probability space `(Ω_f, μ_f)`, if a bounded zero-mean observable `X` (`|X x| ≤ B_X`,
    `∫ X ∂μ_f = 0`) satisfies the Log-Sobolev entropy inequality at curvature `κ_lsi > 0` across
    exponential tilts `g² = exp(s * X)` (`s : ℝ`), then for **every** `t : ℝ`:
    `∫ x, exp(t * X x) ∂μ_f ≤ exp((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2)`.
    In particular, at curved fibre floor `κ_lsi = (1 / 18) * β_eff` (`CSHM1b`), `condFib` is
    sub-Gaussian with variance proxy `σ_fib² = 18 * L_lip² / β_eff`! -/
theorem herbst_lsi_subgaussian_mgf_le
    {Ω_f : Type*} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f) [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X κ_lsi L_lip : ℝ} (hκ : 0 < κ_lsi)
    (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f))
    (t : ℝ) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := by
  have _ := hκ
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · -- Negative ray `t < 0`: apply `herbst_pos_ray` to `-X` at `-t > 0`!
    have hmean_neg : ∫ x, (-X x) ∂μ_f = 0 := by rw [integral_neg, hmean, neg_zero]
    have hlsi_neg : ∀ s : ℝ, 0 < s →
        s * (∫ x, (-X x) * Real.exp (s * (-X x)) ∂μ_f) -
          (∫ x, Real.exp (s * (-X x)) ∂μ_f) * Real.log (∫ x, Real.exp (s * (-X x)) ∂μ_f) ≤
        ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 *
          (∫ x, Real.exp (s * (-X x)) ∂μ_f) := fun s _ ↦ by
      have hs := hlsi (-s)
      have he1 : (fun x ↦ Real.exp ((-s) * X x)) = fun x ↦ Real.exp (s * (-X x)) := by
        funext x; ring_nf
      have he2 : (-s) * (∫ x, X x * Real.exp ((-s) * X x) ∂μ_f) =
          s * (∫ x, (-X x) * Real.exp (s * (-X x)) ∂μ_f) := by
        have hpt : (fun x ↦ (-X x) * Real.exp (s * (-X x))) =
            fun x ↦ -(X x * Real.exp ((-s) * X x)) := by funext x; ring_nf
        rw [hpt, integral_neg]; ring
      have he3 : (-s) ^ 2 = s ^ 2 := by ring
      rwa [he2, he1, he3] at hs
    have h1 := herbst_pos_ray μ_f (X := fun x ↦ -X x) hX_m.neg
      (fun x ↦ by simp only [abs_neg]; exact hX_b x)
      hmean_neg hlsi_neg (neg_pos.mpr hneg)
    have heq1 : (fun x ↦ Real.exp ((-t) * (-X x))) = fun x ↦ Real.exp (t * X x) := by
      funext x; ring_nf
    have heq2 : (-t) ^ 2 = t ^ 2 := by ring
    rwa [heq1, heq2] at h1
  · simp [probReal_univ]
  · exact herbst_pos_ray μ_f hX_m hX_b hmean (fun s _ ↦ hlsi s) hpos

/-! ## Section 3 (`CSHM3`): `GD2` `β_std ≥ 164` `96`-Plaquette Small-Field Complement Tail -/

/-- **`CSHM3` (`gd2_block96_complement_tail_at_164`):**
    At small-field threshold `ε_sf = 1 / 12` (where `(1 - ε_sf) * (1 / 9) = 11 / 108 > 1 / 18`,
    leaving positive curvature headroom `5 / 108 > 1 / 36` for `CSHM1b`), EVERY `β_std ≥ 164`
    makes the `96`-plaquette `GD2` (`θ = 3 / 4`, MGF ceiling `16`) large-field union bound strictly
    sub-percolating (`< 1 / 16`):
    `96 * (16 * Real.exp (-(3 / 4) * β_std * (1 / 12))) < 1 / 16`! -/
theorem gd2_block96_complement_tail_at_164
    {β_std : ℝ} (hβ : 164 ≤ β_std) :
    (1 - (1 / 12 : ℝ)) * (1 / 9 : ℝ) - (1 / 36 : ℝ) > 1 / 18 ∧
    96 * (16 * Real.exp (-(3 / 4 : ℝ) * β_std * (1 / 12 : ℝ))) < 1 / 16 := by
  refine ⟨by norm_num, ?_⟩
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow41 : (24576 : ℝ) ^ 4 < (Real.exp 1) ^ 41 := by
    have hnum : (24576 : ℝ) ^ 4 < (2718 / 1000 : ℝ) ^ 41 := by norm_num
    exact hnum.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num))
  have hexp41 : (Real.exp 1) ^ 41 = (Real.exp (41 / 4 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num
  rw [hexp41] at hpow41
  have h24576_lt : (24576 : ℝ) < Real.exp (41 / 4 : ℝ) := by
    by_contra hge
    push Not at hge
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hge 4
    linarith
  have hexp_ge : Real.exp (41 / 4 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * β_std * (1 / 12 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlt : (24576 : ℝ) < Real.exp ((3 / 4 : ℝ) * β_std * (1 / 12 : ℝ)) :=
    h24576_lt.trans_le hexp_ge
  have hneg : -(3 / 4 : ℝ) * β_std * (1 / 12 : ℝ) = -((3 / 4 : ℝ) * β_std * (1 / 12 : ℝ)) := by
    ring
  rw [hneg, Real.exp_neg]
  have hpos : 0 < Real.exp ((3 / 4 : ℝ) * β_std * (1 / 12 : ℝ)) := Real.exp_pos _
  have hinv : (Real.exp ((3 / 4 : ℝ) * β_std * (1 / 12 : ℝ)))⁻¹ < (24576 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hlt
  linarith

/-! ## Section 4 (`CSHM4`): Multiscale `J`-Shell Tower MGF with `DGSD` `R⁻⁴` Variance Sum -/

private lemma exp_rem_le_half_add_sq {r B : ℝ} (hr : |r| ≤ B) (t : ℝ) :
    Real.exp (t * r) ≤ Real.exp (1 / 2) * Real.exp ((1 / 2) * B ^ 2 * t ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : t * r ≤ |t| * B :=
    (le_abs_self _).trans ((abs_mul t r).trans_le (mul_le_mul_of_nonneg_left hr (abs_nonneg t)))
  have hsq : 0 ≤ (1 - |t| * B) ^ 2 := sq_nonneg _
  have hexp : (1 - |t| * B) ^ 2 = 1 - 2 * (|t| * B) + B ^ 2 * |t| ^ 2 := by ring
  rw [sq_abs] at hexp
  linarith

/-- **`CSHM4` (`multiscale_tower_subgaussian_mgf_of_dgsd_sum`):**
    Iterates single-shell conditional sub-Gaussian bounds across `J` pure-UV dyadic shells: if
    each shell `j < J` contributes `0 ≤ condShell j ω ≤ exp((1/2) * (σ j)² * t²)`, the bounded
    anharmonic remainder satisfies `|rem ω| ≤ C_rem * R⁻⁴`, and the `DGSD2` stopping-domain
    harmonic-extension variance sum obeys `∑ j ∈ range J, (σ j)² ≤ C_dgsd * R⁻⁴`, then on any
    good event `G_good` (`μ` a probability measure):
    `∫ ω, G_good.indicator (exp(t * rem ω) * ∏_{j < J} condShell j ω) ∂μ ≤
      exp(1 / 2) * exp((1 / 2) * (C_dgsd * R⁻⁴ + (C_rem * R⁻⁴)²) * t²)`! -/
theorem multiscale_tower_subgaussian_mgf_of_dgsd_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G_good : Set Ω) (hG : MeasurableSet G_good)
    {J : ℕ} (condShell : ℕ → Ω → ℝ) (rem : Ω → ℝ)
    (hrem_m : AEStronglyMeasurable rem μ)
    (hsh_m : ∀ j ∈ Finset.range J, AEStronglyMeasurable (condShell j) μ)
    (hsh_nn : ∀ j ∈ Finset.range J, ∀ ω ∈ G_good, 0 ≤ condShell j ω)
    (σ : ℕ → ℝ) {R C_dgsd C_rem t : ℝ}
    (hsh_bd : ∀ j ∈ Finset.range J, ∀ ω ∈ G_good,
      condShell j ω ≤ Real.exp ((1 / 2) * (σ j) ^ 2 * t ^ 2))
    (hrem_bd : ∀ ω ∈ G_good, |rem ω| ≤ C_rem * R⁻¹ ^ 4)
    (hdgsd_sum : ∑ j ∈ Finset.range J, (σ j) ^ 2 ≤ C_dgsd * R⁻¹ ^ 4) :
    ∫ ω, G_good.indicator
        (fun ω ↦ Real.exp (t * rem ω) * ∏ j ∈ Finset.range J, condShell j ω) ω ∂μ ≤
      Real.exp (1 / 2) *
        Real.exp ((1 / 2) * (C_dgsd * R⁻¹ ^ 4 + (C_rem * R⁻¹ ^ 4) ^ 2) * t ^ 2) := by
  set B_rem : ℝ := C_rem * R⁻¹ ^ 4
  set M_top : ℝ := Real.exp (1 / 2) *
    Real.exp ((1 / 2) * (C_dgsd * R⁻¹ ^ 4 + B_rem ^ 2) * t ^ 2)
  have hprod_m : AEStronglyMeasurable (fun ω ↦ ∏ j ∈ Finset.range J, condShell j ω) μ := by
    clear hsh_nn hsh_bd hdgsd_sum
    induction J with
    | zero =>
        simp only [Finset.range_zero, Finset.prod_empty]
        exact aestronglyMeasurable_const
    | succ k ih =>
        have hk := ih (fun j hj ↦ hsh_m j (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
        have htop := hsh_m k (Finset.mem_range.mpr (Nat.lt_succ_self k))
        exact (hk.mul htop).congr (Eventually.of_forall fun ω ↦
          (Finset.prod_range_succ (fun j ↦ condShell j ω) k).symm)
  have hpt : ∀ ω : Ω,
      G_good.indicator
        (fun ω ↦ Real.exp (t * rem ω) * ∏ j ∈ Finset.range J, condShell j ω) ω ≤ M_top := by
    intro ω
    by_cases hω : ω ∈ G_good
    · simp only [Set.indicator_of_mem hω]
      have hr := exp_rem_le_half_add_sq (hrem_bd ω hω) t
      have hp : (∏ j ∈ Finset.range J, condShell j ω) ≤
          Real.exp ((1 / 2) * (∑ j ∈ Finset.range J, (σ j) ^ 2) * t ^ 2) := by
        have h1 : (∏ j ∈ Finset.range J, condShell j ω) ≤
            ∏ j ∈ Finset.range J, Real.exp ((1 / 2) * (σ j) ^ 2 * t ^ 2) :=
          Finset.prod_le_prod₀ (fun j hj ↦ hsh_nn j hj ω hω) (fun j hj ↦ hsh_bd j hj ω hω)
        rw [← Real.exp_sum] at h1
        refine h1.trans_eq ?_
        congr 1; rw [Finset.mul_sum, Finset.sum_mul]
      have hd : Real.exp ((1 / 2) * (∑ j ∈ Finset.range J, (σ j) ^ 2) * t ^ 2) ≤
          Real.exp ((1 / 2) * (C_dgsd * R⁻¹ ^ 4) * t ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ t ^ 2 := sq_nonneg t
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdgsd_sum (by norm_num)) hnn
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range J, condShell j ω :=
        Finset.prod_nonneg fun j hj ↦ hsh_nn j hj ω hω
      calc Real.exp (t * rem ω) * (∏ j ∈ Finset.range J, condShell j ω)
          ≤ (Real.exp (1 / 2) * Real.exp ((1 / 2) * B_rem ^ 2 * t ^ 2)) *
              Real.exp ((1 / 2) * (C_dgsd * R⁻¹ ^ 4) * t ^ 2) :=
            mul_le_mul hr (hp.trans hd) hprod_nn (by positivity)
        _ = M_top := by
            dsimp only [M_top]
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
    · simp only [Set.indicator_of_notMem hω]; dsimp only [M_top]; positivity
  have hnn : ∀ ω : Ω, 0 ≤ G_good.indicator
      (fun ω ↦ Real.exp (t * rem ω) * ∏ j ∈ Finset.range J, condShell j ω) ω := fun ω ↦ by
    by_cases hω : ω ∈ G_good
    · simp only [Set.indicator_of_mem hω]
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j hj ↦ hsh_nn j hj ω hω)
    · simp [Set.indicator_of_notMem hω]
  have hm_ind : AEStronglyMeasurable (G_good.indicator
      (fun ω ↦ Real.exp (t * rem ω) * ∏ j ∈ Finset.range J, condShell j ω)) μ :=
    ((Real.continuous_exp.comp_aestronglyMeasurable (hrem_m.const_mul t)).mul
      hprod_m).indicator hG
  have hint_ind : Integrable (G_good.indicator
      (fun ω ↦ Real.exp (t * rem ω) * ∏ j ∈ Finset.range J, condShell j ω)) μ := by
    refine (integrable_const M_top).mono' hm_ind (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    exact hpt ω
  have hm := integral_mono hint_ind (integrable_const M_top) hpt
  rwa [integral_const, probReal_univ, one_smul] at hm

/-! ## Section 5 (`CSHM5`): Master UV-Capped `hoffB` Closure Along `twoLoopSpacing` -/

private lemma min_uv_inv_pow_le_shell
    {r_UV δ : ℝ} (hr : 0 < r_UV) (hδ : 0 < δ) (k : ℕ) :
    (min δ r_UV)⁻¹ ^ (4 * k) ≤
      (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hmax1 : (1 : ℝ) ≤ max 1 r_UV⁻¹ := le_max_left 1 r_UV⁻¹
  have hpow_max : (1 : ℝ) ≤ (max 1 r_UV⁻¹) ^ (4 * k) := one_le_pow₀ hmax1
  have hz_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
  rcases le_total δ (min 1 r_UV) with hsmall | hlarge
  · have hmin_eq : min δ r_UV = δ := min_eq_left (hsmall.trans (min_le_right 1 r_UV))
    have hδ_le1 : δ ≤ 1 := hsmall.trans (min_le_left 1 r_UV)
    have hinv_ge1 : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ_le1
    rw [hmin_eq]
    have hpow_le : δ⁻¹ ^ (4 * k) ≤ δ ^ (-(4 * (k : ℤ) + 3)) := by
      have h1 : δ⁻¹ ^ (4 * k) ≤ δ⁻¹ ^ (4 * k + 3) :=
        pow_le_pow_right₀ hinv_ge1 (Nat.le_add_right (4 * k) 3)
      have hexp : (-(4 * (k : ℤ) + 3)) = -(((4 * k + 3 : ℕ) : ℤ)) := by push_cast; ring
      have h2 : δ⁻¹ ^ (4 * k + 3) = δ ^ (-(4 * (k : ℤ) + 3)) := by
        rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow]
      rwa [h2] at h1
    have hmul : 1 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ≤
        (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
      mul_le_mul_of_nonneg_right hpow_max (by linarith)
    linarith
  · have hmin_ge : min 1 r_UV ≤ min δ r_UV := le_min hlarge (min_le_right 1 r_UV)
    have hmin_pos : 0 < min 1 r_UV := lt_min zero_lt_one hr
    have hinv_le : (min δ r_UV)⁻¹ ≤ max 1 r_UV⁻¹ := by
      refine (inv_anti₀ hmin_pos hmin_ge).trans ?_
      rcases le_total (1 : ℝ) r_UV with h1r | hr1
      · rw [min_eq_left h1r, inv_one]; exact le_max_left _ _
      · rw [min_eq_right hr1]; exact le_max_right _ _
    have hpow : (min δ r_UV)⁻¹ ^ (4 * k) ≤ (max 1 r_UV⁻¹) ^ (4 * k) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hmin_pos.le.trans hmin_ge)) hinv_le (4 * k)
    have h1_le : (1 : ℝ) ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by linarith
    calc (min δ r_UV)⁻¹ ^ (4 * k)
        ≤ (max 1 r_UV⁻¹) ^ (4 * k) * 1 := by linarith
      _ ≤ (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)

/-- **`CSHM5` (`curved_uvCapped_hoffB_twoLoopSchedule_master`):**
    Complete UV-capped `hoffB` discharge along `twoLoopSpacing ℓ_conf M₀`:
    restricting `hsplit_uv` to `0 < δ_uv ≤ r_UV` (`r_UV = (ℓ_conf / M₀) / 2 ^ k_UV` inside the
    `β_eff ≥ 164` UV cone, where every collar depth `⌊δ_uv / (32 * a_m)⌋ ≤ 2 ^ (m - k_UV)` takes
    `J ≤ m - k_UV` pure-UV steps) discharges the full all-`k`, all-`δ > 0` `(k!)²` `hoffB` bound! -/
theorem curved_uvCapped_hoffB_twoLoopSchedule_master
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C₀ : ℝ} (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C₀)
    {M₀ : ℕ} [NeZero M₀] (k_UV : ℕ)
    {k_ir : ℕ → ℕ} (hk_ir : Tendsto k_ir atTop atTop)
    (β_lat : ℕ → ℝ)
    (hsplit_uv :
      let r_UV := (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ k_UV
      ∀ (k : ℕ), 2 ≤ k → ∀ {δ_uv : ℝ}, 0 < δ_uv → δ_uv ≤ r_UV →
        ∃ C_span : ℝ,
          ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₀ k_ir m)),
            (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (twoLoopTorusSide M₀ k_ir m)),
              SiteNear4D (cube4 (twoLoopTorusSide M₀ k_ir m)) 1 (σ i) z →
              ¬ SiteNear4D (cube4 (twoLoopTorusSide M₀ k_ir m)) 1 (σ j) z) →
            (∀ i j : Fin k, i ≠ j →
              δ_uv / 3 ≤ twoLoopSpacing ℓ_conf M₀ m *
                (torusInfDist (twoLoopTorusSide M₀ k_ir m) (σ i) (σ j) : ℝ)) →
            |ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
                (fun U ↦ ∏ i : Fin k,
                  centred L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
                    (plaqCubeCellField L.carrier.wilsonPlaq) (σ i) U)| ≤
              (killingRatio L) ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
                (twoLoopSpacing ℓ_conf M₀ m) ^ (4 * k) * δ_uv ^ (-(4 * (k : ℤ))) +
                C_span * Real.exp (-(kappaBanachUV * δ_uv / twoLoopSpacing ℓ_conf M₀ m))) :
    let r_UV := (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ k_UV
    let C_UV := C₀ * (max 1 r_UV⁻¹) ^ 4
    (∀ {m : ℕ}, k_UV ≤ m → ∀ {δ_uv : ℝ}, 0 ≤ δ_uv → δ_uv ≤ r_UV →
      Nat.floor (δ_uv / (32 * twoLoopSpacing ℓ_conf M₀ m)) ≤ 2 ^ (m - k_UV)) ∧
    1 ≤ 2 * C_UV ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k
          ((twoLoopTorusSide M₀ k_ir m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))) k y| ≤
          (2 * C_UV) ^ k * (Nat.factorial k : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro r_UV C_UV
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha₀ : 0 < ℓ_conf / (M₀ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₀)
  have hr_pos : 0 < r_UV := div_pos ha₀ (pow_pos zero_lt_two k_UV)
  have ha_eq : ∀ m : ℕ,
      twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ m := by
    intro m; unfold twoLoopSpacing dyadicConfBase; push_cast; ring
  have hdepth : ∀ {m : ℕ}, k_UV ≤ m → ∀ {δ_uv : ℝ}, 0 ≤ δ_uv → δ_uv ≤ r_UV →
      Nat.floor (δ_uv / (32 * twoLoopSpacing ℓ_conf M₀ m)) ≤ 2 ^ (m - k_UV) := by
    intro m hkm δ_uv _ hle
    have ha_m : 0 < twoLoopSpacing ℓ_conf M₀ m := by
      rw [ha_eq m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
    have h32 : 0 < 32 * twoLoopSpacing ℓ_conf M₀ m := by positivity
    have hpow_split : (2 : ℝ) ^ m = (2 : ℝ) ^ k_UV * (2 : ℝ) ^ (m - k_UV) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    have hq_eq : r_UV / (32 * twoLoopSpacing ℓ_conf M₀ m) =
        ((2 : ℝ) ^ (m - k_UV)) / 32 := by
      dsimp only [r_UV]; rw [ha_eq m, hpow_split]
      have ha0_ne : ℓ_conf / (M₀ : ℝ) ≠ 0 := ha₀.ne'
      have h2k_ne : (2 : ℝ) ^ k_UV ≠ 0 := (pow_pos zero_lt_two k_UV).ne'
      have h2d_ne : (2 : ℝ) ^ (m - k_UV) ≠ 0 := (pow_pos zero_lt_two _).ne'
      field_simp [ha0_ne, h2k_ne, h2d_ne]
    have hdiv_le : δ_uv / (32 * twoLoopSpacing ℓ_conf M₀ m) ≤ (2 ^ (m - k_UV) : ℕ) := by
      have h1 := div_le_div_of_nonneg_right hle h32.le
      rw [hq_eq] at h1
      have hcast : ((2 ^ (m - k_UV) : ℕ) : ℝ) = (2 : ℝ) ^ (m - k_UV) := by push_cast; rfl
      rw [hcast]
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - k_UV) := pow_nonneg zero_le_two _
      linarith
    exact Nat.floor_le_of_le hdiv_le
  have hmax1 : (1 : ℝ) ≤ max 1 r_UV⁻¹ := le_max_left 1 r_UV⁻¹
  have hCUV_ge1 : 1 ≤ C_UV := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hmax1)
  refine ⟨hdepth, by linarith, fun k {δ} hδ ↦ ?_⟩
  have hsh_ge1 : 1 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    have hnn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
    linarith
  rcases k with _ | k₁
  · refine Eventually.of_forall fun m y _ _ ↦ ?_
    rw [(siteCorr_rescaledCubeField_zero_and_one L.carrier _ _ _ _ y (fun _ ↦ 0)).1, abs_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul]
    exact hsh_ge1
  · rcases k₁ with _ | k₂
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      rw [(siteCorr_rescaledCubeField_zero_and_one L.carrier _ _ _ _ (fun _ ↦ 0) y).2, abs_zero]
      positivity
    · set r := k₂ + 2
      have hr2 : 2 ≤ r := by omega
      set δ_uv : ℝ := min δ r_UV
      have hδ_uv : 0 < δ_uv := lt_min hδ hr_pos
      set a_lat := twoLoopSpacing ℓ_conf M₀
      set N_lat := twoLoopTorusSide M₀ k_ir
      have ha_pos : ∀ m : ℕ, 0 < a_lat m := (twoLoopSpacing_properties hℓ hM₀).1
      have ha_zero : Tendsto a_lat atTop (𝓝 0) :=
        (twoLoopSpacing_properties hℓ hM₀).2.2.2
      have hr_zero : Tendsto (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
        have hm := (tendsto_const_nhds (x := ((1 : ℕ) : ℝ))).mul ha_zero
        rwa [mul_zero] at hm
      have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hk_ir).2
      have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
        N_lat (fun _ ↦ 1) a_lat ha_pos ha_zero hr_zero hIR r hδ_uv
      obtain ⟨C_span, hev_sp⟩ := hsplit_uv r hr2 hδ_uv (min_le_right δ r_UV)
      have hcrush := (spanning_polymer_crushes_canonicalCubeScale (killingRatio L) ha₀
        Aperanton.PerturbativeUVDriftCone4D.kappaBanachUV_gt_13_20.2 hδ_uv ha_eq r).const_mul C_span
      rw [mul_zero] at hcrush
      set B_tgt : ℝ := C_UV ^ r * (Nat.factorial r : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (r : ℤ) + 3)))
      have hB_pos : 0 < B_tgt := by
        dsimp only [B_tgt]
        have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
        positivity
      have hev_tail := hcrush.eventually (eventually_le_nhds hB_pos)
      filter_upwards [hev_disj, hev_sp, hev_tail] with m hm_disj hm_sp hm_tail y hy_sh hy_bl
      have hy_uv : y ∈ offDiagShell4D r δ_uv :=
        offDiagShell4D_anti r hδ_uv.le (min_le_left δ r_UV) hy_sh
      have hpull : siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) a_lat m)
              (β_lat m) (cube4 (N_lat m))) r y =
          (canonicalCubeScale (killingRatio L) a_lat m) ^ r *
            ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin r,
                centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField L.carrier.wilsonPlaq)
                  (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i)) U) := by
        unfold siteCorr siteCorrSites rescaledCubeField
        have hpt : ∀ U : Link4D (cube4 (N_lat m)) → G,
            (∏ i : Fin r, aff (canonicalCubeScale (killingRatio L) a_lat m)
              (fieldMean L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                (plaqCubeCellField L.carrier.wilsonPlaq))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i)) U) =
              (canonicalCubeScale (killingRatio L) a_lat m) ^ r *
                (∏ i : Fin r, centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField L.carrier.wilsonPlaq)
                  (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i)) U) := by
          intro U
          have h1 : ∀ i : Fin r,
              aff (canonicalCubeScale (killingRatio L) a_lat m)
                (fieldMean L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField L.carrier.wilsonPlaq))
                (plaqCubeCellField L.carrier.wilsonPlaq)
                (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i)) U =
              canonicalCubeScale (killingRatio L) a_lat m *
                centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField L.carrier.wilsonPlaq)
                  (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i)) U := fun _ ↦ rfl
          simp_rw [h1]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp_rw [hpt]
        exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G L.carrier.wilsonPlaq
          (β_lat m) (cube4 (N_lat m)) _ _
      rw [hpull, abs_mul]
      have hcR : 0 < killingRatio L := killingRatio_pos L
      have hZ_pos : 0 < (canonicalCubeScale (killingRatio L) a_lat m) ^ r :=
        pow_pos ((canonicalCubeScale_pos_and_scaling_algebra hcR ha_pos).1 m) r
      have hcore := hm_sp (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i))
        (hm_disj y hy_uv hy_bl).2.1 (hm_disj y hy_uv hy_bl).2.2
      have hmult_id : (canonicalCubeScale (killingRatio L) a_lat m) ^ r *
          ((killingRatio L) ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
            (a_lat m) ^ (4 * r) * δ_uv ^ (-(4 * (r : ℤ)))) =
          C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ_uv⁻¹ ^ (4 * r) := by
        have hid := canonicalCubeScale_pow_mul_multipole_eq (c_R := killingRatio L) ha_pos r m
        have hexp : (-(4 * (r : ℤ))) = -(((4 * r : ℕ) : ℤ)) := by push_cast; ring
        have hz : δ_uv ^ (-(4 * (r : ℤ))) = δ_uv⁻¹ ^ (4 * r) := by
          rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow]
        calc (canonicalCubeScale (killingRatio L) a_lat m) ^ r *
              ((killingRatio L) ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ_uv ^ (-(4 * (r : ℤ))))
            = ((canonicalCubeScale (killingRatio L) a_lat m) ^ r * (a_lat m) ^ (4 * r)) *
                (killingRatio L) ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                δ_uv⁻¹ ^ (4 * r) := by rw [hz]; ring
          _ = ((killingRatio L)⁻¹ ^ r * (killingRatio L) ^ r) * C₀ ^ r *
                (Nat.factorial r : ℝ) ^ 2 * δ_uv⁻¹ ^ (4 * r) := by rw [hid]
          _ = C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ_uv⁻¹ ^ (4 * r) := by
                rw [← mul_pow, inv_mul_cancel₀ hcR.ne', one_pow, one_mul]
      have huv_dom := min_uv_inv_pow_le_shell hr_pos hδ r
      have hloc_le : C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ_uv⁻¹ ^ (4 * r) ≤ B_tgt := by
        have hC_eq : C₀ ^ r * (max 1 r_UV⁻¹) ^ (4 * r) = C_UV ^ r := by
          dsimp only [C_UV]; rw [mul_pow, ← pow_mul]
        calc C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ_uv⁻¹ ^ (4 * r)
            ≤ C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                ((max 1 r_UV⁻¹) ^ (4 * r) * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) :=
              mul_le_mul_of_nonneg_left huv_dom (by positivity)
          _ = (C₀ ^ r * (max 1 r_UV⁻¹) ^ (4 * r)) * (Nat.factorial r : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by ring
          _ = B_tgt := by rw [hC_eq]
      have h2pow : (2 : ℝ) * C_UV ^ r ≤ (2 * C_UV) ^ r := by
        rw [mul_pow (2 : ℝ) C_UV r]
        have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two (by omega)
        exact mul_le_mul_of_nonneg_right h2r (pow_nonneg (zero_le_one.trans hCUV_ge1) r)
      calc |(canonicalCubeScale (killingRatio L) a_lat m) ^ r| *
            |ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin r,
                centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField L.carrier.wilsonPlaq) _ U)|
          ≤ |(canonicalCubeScale (killingRatio L) a_lat m) ^ r| *
              ((killingRatio L) ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ_uv ^ (-(4 * (r : ℤ))) +
                C_span * Real.exp (-(kappaBanachUV * δ_uv / a_lat m))) :=
            mul_le_mul_of_nonneg_left hcore (abs_nonneg _)
        _ = (canonicalCubeScale (killingRatio L) a_lat m) ^ r *
              ((killingRatio L) ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ_uv ^ (-(4 * (r : ℤ)))) +
            C_span * (|(canonicalCubeScale (killingRatio L) a_lat m) ^ r| *
              Real.exp (-(kappaBanachUV * δ_uv / a_lat m))) := by
            rw [abs_of_pos hZ_pos]; ring
        _ ≤ B_tgt + B_tgt := by rw [hmult_id]; exact add_le_add hloc_le hm_tail
        _ = (2 * C_UV ^ r) * ((Nat.factorial r : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (r : ℤ) + 3)))) := by dsimp only [B_tgt]; ring
        _ ≤ (2 * C_UV) ^ r * (Nat.factorial r : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
            have hnn : 0 ≤ (Nat.factorial r : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right h2pow hnn]

end

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
