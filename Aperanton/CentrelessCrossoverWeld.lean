/-
  Aperanton/CentrelessCrossoverWeld.lean — ΔΙΑΠΕΡΑΣΙΣ (`diaperasis`), Pillar III:
    Zero-Sorry Lean 4 Mechanization of:
      1. Machine-Checked Charter Falsifier Rejections (`falsifier_F2_gaussian_rejected`,
         `falsifier_F1_abelian_rejected`);
      2. Grand Synthesis Continuum Wightman Weld (`CentrelessCrossoverHypotheses`,
         `grand_synthesis_centreless_continuum_gap`), uniting `ΑΝΑΣΥΣΤΑΣΙΣ`
         (`CompactHaarPeterWeyl`, `OSWightmanHilbert`) + `ΔΙΑΒΑΘΜΟΣ`
         (`HolomorphicRungContraction`) + Pillars I & II (`CentrelessAdjointFrustration`,
         `MeasureWeightedWindow`);
      3. Constructive Infinite-Dimensional Centreless Above-Bar Witness
         (`centrelessS3_center_eq_bot`, `repS3Std`, `repS3Std_irreducible`,
         `infinite_dim_centreless_crossover_witness`) on the centreless compact non-abelian
         group `S_3 = Equiv.Perm (Fin 3)` (`Z(S_3) = ⊥`) starting strictly above `1 / 80`
         at `A_base = 9 / 680` and descending in `r_* = 3` doublings into Remedy `R_2`.

  Serves: `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`,
          `STDLIB/scripts/diaperasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CentrelessAdjointFrustration
import Aperanton.MeasureWeightedWindow
import Aperanton.HolomorphicRungContraction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

/-!
# Centreless Crossover Grand Synthesis Weld and Machine-Checked Falsifier Rejections

Mechanizes Pillar III of `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Matrix ComplexConjugate
open scoped ENNReal RealInnerProductSpace

namespace Aperanton

noncomputable section

/-! ## Section 1. Machine-Checked Charter Falsifier Rejections (`F1` & `F2`) -/

/-- **Charter Falsifier `F2` Rejection (`falsifier_F2_gaussian_rejected`):**
    No 4D massless algebraic correlator obeying `C(R) ≥ c_0 / R^2` (`c_0 > 0`) for
    `R ≥ R_0` (`R_0 ≥ 1`) can satisfy `|C(R)| ≤ K exp(-Δ R)` (`Δ > 0`). -/
theorem falsifier_F2_gaussian_rejected (C : ℝ → ℝ) {c0 R0 : ℝ}
    (hc0 : 0 < c0) (hR0 : 1 ≤ R0)
    (halg : ∀ R : ℝ, R0 ≤ R → c0 / (R ^ 2) ≤ C R) :
    ¬ ∃ (Δ K : ℝ), 0 < Δ ∧ 0 ≤ K ∧
      ∀ R : ℝ, R0 ≤ R → |C R| ≤ K * Real.exp (-Δ * R) := by
  rintro ⟨Δ, K, hΔ, hK, hbd⟩
  obtain ⟨R, hR, hlt⟩ :=
    free_gaussian_algebraic_refuses_mass_gap C hc0 hR0 halg Δ K hΔ hK
  have hle_abs : C R ≤ |C R| := le_abs_self (C R)
  have hexp_bd : |C R| ≤ K * Real.exp (-Δ * R) := hbd R hR
  linarith

/-- **Charter Falsifier `F1` Rejection (`falsifier_F1_abelian_rejected`):**
    No compact commutative gauge group `A` (`U(1)`, `ℤ_n`, tori `T^k`) can pass the non-abelian
    commutator frustration admission guard `3 / 4 ≤ ∫_A ∫_A commFrust R x y`. -/
theorem falsifier_F1_abelian_rejected {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep A d) :
    ¬ ((3 : ℝ) / 4 ≤ ∫ y : A,
      (∫ x : A, commFrust R x y ∂(probHaar A)) ∂(probHaar A)) := by
  have hzero := (abelian_commutator_frustration_zero hd R).2
  rw [hzero]
  norm_num

/-! ## Section 2. Grand Synthesis Continuum Wightman Weld (`CentrelessCrossoverHypotheses`) -/

/-- Explicit hypothesis bundle uniting:
    - **Pillar I:** Centre-blind continuous irreducible unitary rep `R_adj` (`d_rep ≥ 2`,
      `Z(G) ≤ ker R_adj`, admitting centreless `SO(3), PSU(N), G_2, F_4, E_8`);
    - **Pillar II:** Measure-weighted frustrated coarse-window contraction (`|Cov_tot| < V_var`)
      and above-bar quadratic basin (`A_dbl 0 < 1 / 68`, reaching `≤ 4913 / 640000` at
      rung `r_star` on side `2^{r_star} M_base`);
    - **Pillar III:** Two-Doubling Remedy `R_2` + holomorphic source-Cauchy Wightman weld
      on `M_UV = 2^{r_star} M_base / 4`. -/
structure CentrelessCrossoverHypotheses
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base) where
  /-- Centre-blind irreducible unitary representation (`d_rep ≥ 2`, `Z(G) ≤ ker R_adj`). -/
  d_rep : ℕ
  hd_ge2 : 2 ≤ d_rep
  R_adj : ContUnitaryRep G d_rep
  hR_irr : R_adj.IsSchurIrreducible
  hR_centre_triv : R_adj.IsCentreTrivial
  /-- Measure-weighted frustrated coarse-window datum & fiber spaces (`W4`). -/
  H_dat : Type
  U_fib : Type
  [measH : MeasurableSpace H_dat]
  [measU : MeasurableSpace U_fib]
  ν_dat : Measure H_dat
  [probNu : IsProbabilityMeasure ν_dat]
  μ_fib : Measure U_fib
  t_kern : H_dat → U_fib → ℝ
  f_obs : U_fib → ℝ
  g_obs : U_fib → ℝ
  B_align : Set H_dat
  V_var : ℝ
  ε_align : ℝ
  ρ_frust : ℝ
  θ_dat : ℝ
  hB_meas : MeasurableSet B_align
  hV_pos : 0 < V_var
  hε0 : 0 ≤ ε_align
  hε1 : ε_align ≤ 1
  hρ0 : 0 ≤ ρ_frust
  hρ1 : ρ_frust ≤ 1
  hθ_gap : θ_dat < (1 - ε_align) * (1 - ρ_frust)
  hfg_prod :
    Integrable (fun η ↦ fibExp μ_fib t_kern (fun u ↦ f_obs u * g_obs u) η) ν_dat
  hfg_dat :
    Integrable (fun η ↦ fibExp μ_fib t_kern f_obs η * fibExp μ_fib t_kern g_obs η) ν_dat
  hmass_align : (ν_dat B_align).toReal ≤ ε_align
  hcov_align : ∀ η ∈ B_align, |fibCov μ_fib t_kern f_obs g_obs η| ≤ V_var
  hcov_frust : ∀ η ∈ B_alignᶜ, |fibCov μ_fib t_kern f_obs g_obs η| ≤ ρ_frust * V_var
  hcov_dat : |datCov ν_dat (fibExp μ_fib t_kern f_obs) (fibExp μ_fib t_kern g_obs)| ≤
    θ_dat * V_var
  /-- Quadratic trajectory from `A_dbl 0 < 1 / 68` into Remedy `R_2` (`≤ 4913 / 640000`). -/
  A_dbl : ℕ → ℝ
  r_star : ℕ
  hA_dbl_nn : ∀ r : ℕ, 0 ≤ A_dbl r
  hA_base_lt68 : A_dbl 0 < (1 : ℝ) / 68
  hA_dbl_step : ∀ r : ℕ, A_dbl (r + 1) ≤ 68 * (A_dbl r) ^ 2
  hr_star_R2 : A_dbl r_star ≤ (4913 : ℝ) / 640000
  /-- Two-Doubling Remedy `R_2` holomorphic continuum data on `M_UV = 2^{r_star} M_base / 4`. -/
  H_holo : RemedyR2HolomorphicHypotheses a_UV ha
    ((2 : ℝ) ^ r_star * M_base / 4)
    (div_pos (mul_pos (pow_pos zero_lt_two r_star) hM_base) (by norm_num))

attribute [instance] CentrelessCrossoverHypotheses.measH
  CentrelessCrossoverHypotheses.measU
  CentrelessCrossoverHypotheses.probNu

/-- **Grand Synthesis Centreless Continuum Wightman Weld
    (`grand_synthesis_centreless_continuum_gap`):**
    Composes `ΑΝΑΣΥΣΤΑΣΙΣ` + `ΔΙΑΒΑΘΜΟΣ` + `ΔΙΑΠΕΡΑΣΙΣ` end-to-end:
    1. Centre-blindness (`∀ z ∈ Z(G), centralTwistDefect = 0`) paired with non-abelian
       double-Haar commutator frustration `1 - 1 / d^2 ≥ 3 / 4`;
    2. Strict measure-weighted coarse-window covariance contraction `|Cov_tot| < V_var`;
    3. Super-exponential quadratic basin entry `A_dbl r_* ≤ 4913 / 640000` into Remedy `R_2`;
    4. Uniform continuum gap `Δ = 13 / (80 * 2^{r_*} * M_base * a_UV) > 0`, subsequence-free
       convergence of all `n`-point source derivatives, infinite-dimensional `OSHilbert`,
       prefactor-free `osSemigroup` contraction, `1D` vacuum uniqueness, open-RHP Wightman tube
       holomorphy, and Källén–Lehmann / Wick exclusion. -/
theorem grand_synthesis_centreless_continuum_gap
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base)
    (C : CentrelessCrossoverHypotheses G a_UV ha M_base hM_base) :
    let Δ : ℝ := (13 : ℝ) / (80 * (2 : ℝ) ^ C.r_star * M_base * a_UV)
    (∀ z ∈ Subgroup.center G, ∀ g : G, centralTwistDefect C.R_adj z g = 0) ∧
    ((3 : ℝ) / 4 ≤
      ∫ y : G, (∫ x : G, commFrust C.R_adj x y ∂(probHaar G)) ∂(probHaar G)) ∧
    |totCov C.ν_dat C.μ_fib C.t_kern C.f_obs C.g_obs| < C.V_var ∧
    C.A_dbl C.r_star ≤ (4913 : ℝ) / 640000 ∧
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha C.H_holo.β)
      C.H_holo.Δlat Δ ∧
    (∀ n : ℕ, ∃ L_n : ℂ,
      Tendsto (fun m : ℕ ↦ iteratedDeriv n (C.H_holo.Φ_src m) 0) atTop (𝓝 L_n)) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert C.H_holo.D,
      ⟪osVacuum C.H_holo.D, ψ⟫ = 0 →
      ‖osSemigroup C.H_holo.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup C.H_holo.D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) ∧
    (∀ ψ : OSHilbert C.H_holo.D,
      (∀ {t : ℝ}, 0 < t → osSemigroup C.H_holo.D t ψ = ψ) ↔
        ψ = ⟪osVacuum C.H_holo.D, ψ⟫ • osVacuum C.H_holo.D) ∧
    ¬ FiniteDimensional ℝ (OSHilbert C.H_holo.D) ∧
    DifferentiableOn ℂ (wightmanTwoPoint C.H_holo.specWeight C.H_holo.specEnergy)
      {z : ℂ | 0 < z.re} ∧
    (¬ ∃ (M_tot r0 : ℝ), 0 < r0 ∧ 0 ≤ M_tot ∧
      ∀ r : ℝ, 0 < r → r < r0 → C.H_holo.G_uv r ≤ M_tot / (4 * Real.pi ^ 2 * r ^ 2)) ∧
    (¬ ∃ (C0 r0 : ℝ) (D0 : ℤ) (P0 : ℕ), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        C.H_holo.G_uv r = C0 * r ^ (-D0) * (Real.log (1 / r)) ^ P0) := by
  intro Δ
  have hd_pos : 0 < C.d_rep := lt_of_lt_of_le (by decide : 0 < 2) C.hd_ge2
  have htw : ∀ z ∈ Subgroup.center G, ∀ g : G, centralTwistDefect C.R_adj z g = 0 :=
    fun z hz g ↦ central_twist_vanishes_of_centre_trivial C.R_adj C.hR_centre_triv hz g
  have hfrust :=
    (haar_commutator_frustration_universal hd_pos C.R_adj C.hR_irr).2.1 C.hd_ge2
  have hmw :=
    (measure_weighted_frustrated_contraction C.ν_dat C.μ_fib C.t_kern C.f_obs C.g_obs C.B_align
      C.hB_meas C.hV_pos.le C.hε0 C.hε1 C.hρ0 C.hρ1 C.hfg_prod C.hfg_dat
      C.hmass_align C.hcov_align C.hcov_frust C.hcov_dat).2 C.hV_pos C.hθ_gap
  set M_UV : ℝ := (2 : ℝ) ^ C.r_star * M_base / 4
  have hM_UV : 0 < M_UV :=
    div_pos (mul_pos (pow_pos zero_lt_two C.r_star) hM_base) (by norm_num)
  have hweld := continuum_wightman_weld_remedy_R2 a_UV ha M_UV hM_UV C.H_holo
  have hΔ_eq : (13 : ℝ) / (320 * M_UV * a_UV) = Δ := by
    dsimp only [M_UV, Δ]
    ring
  rw [hΔ_eq] at hweld
  exact ⟨htw, hfrust, hmw, C.hr_star_R2, hweld.1, hweld.2.1, hweld.2.2.1, hweld.2.2.2.1,
    hweld.2.2.2.2.1, hweld.2.2.2.2.2.1, hweld.2.2.2.2.2.2.1, hweld.2.2.2.2.2.2.2.1,
    hweld.2.2.2.2.2.2.2.2⟩

/-! ## Section 3. Constructive Infinite-Dimensional Witness (`S_3`, `A_base = 9 / 680`) -/

/-- Dedicated compact topological group wrapper around `Equiv.Perm (Fin 3)` (`|S_3| = 6`) equipped
    with the discrete topology and Borel σ-algebra. -/
abbrev CentrelessS3 : Type := Equiv.Perm (Fin 3)

section CentrelessS3Witness

local instance instTopCentrelessS3 : TopologicalSpace CentrelessS3 := ⊥
local instance instDiscreteCentrelessS3 : DiscreteTopology CentrelessS3 := ⟨rfl⟩

local instance instTopGroupCentrelessS3 : IsTopologicalGroup CentrelessS3 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

local instance instCompactCentrelessS3 : CompactSpace CentrelessS3 := Finite.compactSpace
local instance instMeasCentrelessS3 : MeasurableSpace CentrelessS3 := borel CentrelessS3
local instance instBorelCentrelessS3 : BorelSpace CentrelessS3 := ⟨rfl⟩

/-- **Centrelessness of `S_3` (`centrelessS3_center_eq_bot`):**
    `Subgroup.center (Equiv.Perm (Fin 3)) = ⊥`, so every central-twist observable vanishes. -/
theorem centrelessS3_center_eq_bot : Subgroup.center CentrelessS3 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  have hcomm : ∀ g : Equiv.Perm (Fin 3), g * z = z * g := Subgroup.mem_center_iff.mp hz
  revert z hcomm
  decide

/-- Orthonormal real row frame `V : Matrix (Fin 2) (Fin 3) ℝ` spanning `(1, 1, 1)⊥` in `ℝ^3`:
    row `0` is `(1, -1, 0) / √2`, row `1` is `(1, 1, -2) / √6`. -/
def s3FrameVR : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    if i.val = 0 then
      if k.val = 0 then 1 / Real.sqrt 2
      else if k.val = 1 then -(1 / Real.sqrt 2)
      else 0
    else
      if k.val = 0 then 1 / Real.sqrt 6
      else if k.val = 1 then 1 / Real.sqrt 6
      else -(2 / Real.sqrt 6)

/-- Real 3D permutation matrix of `g ∈ S_3`. -/
def s3PermMatR (g : CentrelessS3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if g b = a then 1 else 0

private lemma s3FrameVR_row_sum (i : Fin 2) : ∑ k : Fin 3, s3FrameVR i k = 0 := by
  fin_cases i <;>
    simp only [s3FrameVR, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
  · norm_num
  · norm_num; ring

private lemma s3FrameVR_mul_transpose : s3FrameVR * (s3FrameVR)ᵀ = 1 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsq6_pow : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h6ne : (Real.sqrt 6 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      s3FrameVR, Matrix.of_apply, Matrix.one_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.ext_iff]
  · norm_num; field_simp [h2ne]; nlinarith [hsq2, hsq2_pow]
  · norm_num
  · norm_num
  · norm_num; field_simp [h6ne]; nlinarith [hsq6, hsq6_pow]

private lemma s3FrameVR_transpose_mul_apply (a b : Fin 3) :
    ((s3FrameVR)ᵀ * s3FrameVR) a b = (if a = b then (1 : ℝ) else 0) - (1 : ℝ) / 3 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsq6_pow : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h6ne : (Real.sqrt 6 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.ext_iff] <;>
    norm_num <;>
    (field_simp [h2ne, h6ne]; nlinarith [hsq2, hsq2_pow, hsq6, hsq6_pow])

private lemma s3FrameVR_mul_perm_apply (g : CentrelessS3) (i : Fin 2) (k : Fin 3) :
    (s3FrameVR * s3PermMatR g) i k = s3FrameVR i (g k) := by
  simp [s3PermMatR, Matrix.mul_apply]

private lemma s3FrameVR_perm_proj (g : CentrelessS3) :
    s3FrameVR * s3PermMatR g * ((s3FrameVR)ᵀ * s3FrameVR) = s3FrameVR * s3PermMatR g := by
  ext i b
  rw [Matrix.mul_apply, s3FrameVR_mul_perm_apply]
  simp_rw [s3FrameVR_mul_perm_apply, s3FrameVR_transpose_mul_apply, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum_zero : ∑ x : Fin 3, s3FrameVR i (g x) = 0 := by
    rw [Equiv.sum_comp g (fun k ↦ s3FrameVR i k)]
    exact s3FrameVR_row_sum i
  have hdelta : (∑ x : Fin 3, s3FrameVR i (g x) * (if x = b then (1 : ℝ) else 0)) =
      s3FrameVR i (g b) := by
    simp
  rw [hdelta, hsum_zero, zero_mul, sub_zero]

private lemma s3PermMatR_one : s3PermMatR 1 = 1 := by
  ext a b
  simp [s3PermMatR, Matrix.one_apply, eq_comm]

private lemma s3PermMatR_mul (g h : CentrelessS3) :
    s3PermMatR (g * h) = s3PermMatR g * s3PermMatR h := by
  ext a c
  simp [s3PermMatR, Matrix.mul_apply]
  rfl

private lemma s3PermMatR_transpose (g : CentrelessS3) :
    (s3PermMatR g)ᵀ = s3PermMatR g⁻¹ := by
  ext a b
  simp only [Matrix.transpose_apply, s3PermMatR, Matrix.of_apply]
  have hiff : (g a = b) ↔ (g⁻¹ b = a) := by revert g a b; decide
  by_cases h : g a = b
  · have h' : g⁻¹ b = a := hiff.mp h
    simp only [h, h', ↓reduceIte]
  · have h' : g⁻¹ b ≠ a := mt hiff.mpr h
    simp only [h, h', ↓reduceIte]

/-- Real 2D orthogonal standard representation matrix `g ↦ V P_g Vᵀ` of `CentrelessS3`. -/
def repS3MatR (g : CentrelessS3) : Matrix (Fin 2) (Fin 2) ℝ :=
  s3FrameVR * s3PermMatR g * (s3FrameVR)ᵀ

private lemma repS3MatR_one : repS3MatR 1 = 1 := by
  unfold repS3MatR
  rw [s3PermMatR_one, Matrix.mul_one, s3FrameVR_mul_transpose]

private lemma repS3MatR_mul (g h : CentrelessS3) :
    repS3MatR (g * h) = repS3MatR g * repS3MatR h := by
  unfold repS3MatR
  have hassoc : (s3FrameVR * s3PermMatR g * (s3FrameVR)ᵀ) *
      (s3FrameVR * s3PermMatR h * (s3FrameVR)ᵀ) =
      (s3FrameVR * s3PermMatR g * ((s3FrameVR)ᵀ * s3FrameVR)) *
        s3PermMatR h * (s3FrameVR)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, s3FrameVR_perm_proj g, s3PermMatR_mul]
  simp only [Matrix.mul_assoc]

private lemma repS3MatR_mul_transpose (g : CentrelessS3) :
    repS3MatR g * (repS3MatR g)ᵀ = 1 := by
  have htr : (repS3MatR g)ᵀ = repS3MatR g⁻¹ := by
    unfold repS3MatR
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      s3PermMatR_transpose, Matrix.mul_assoc]
  rw [htr, ← repS3MatR_mul, mul_inv_cancel, repS3MatR_one]

/-- Entrywise cast of a `2 × 2` real matrix to `ℂ`. -/
def realMat2ToComplex (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ (A i j : ℂ)

private lemma realMat2ToComplex_one :
    realMat2ToComplex (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realMat2ToComplex, Matrix.one_apply]

private lemma realMat2ToComplex_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realMat2ToComplex (A * B) = realMat2ToComplex A * realMat2ToComplex B := by
  ext i j
  simp [realMat2ToComplex, Matrix.mul_apply, Fin.sum_univ_two]

private lemma realMat2ToComplex_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (realMat2ToComplex A)ᴴ = realMat2ToComplex Aᵀ := by
  ext i j
  simp [realMat2ToComplex, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Complex.star_def]

/-- Faithful 2D continuous unitary standard representation of `CentrelessS3` (`S_3 → U(2)`). -/
def repS3Std : ContUnitaryRep CentrelessS3 2 where
  ρ g := realMat2ToComplex (repS3MatR g)
  ρ_one := by
    rw [repS3MatR_one, realMat2ToComplex_one]
  ρ_mul g h := by
    rw [repS3MatR_mul, realMat2ToComplex_mul]
  ρ_unitary g := by
    rw [realMat2ToComplex_conjTranspose, ← realMat2ToComplex_mul,
      repS3MatR_mul_transpose, realMat2ToComplex_one]
  ρ_cont _ _ := continuous_of_discreteTopology

/-- **Schur Irreducibility of `repS3Std` (`repS3Std_irreducible`):**
    Commuting with `swap 0 1` (`diag(-1, 1)`) forces `M` to be diagonal, and commuting with
    `swap 1 2` (non-zero `(0, 1)` entry `3 / (√2 √6)`) forces `M 0 0 = M 1 1`. -/
theorem repS3Std_irreducible : repS3Std.IsSchurIrreducible := by
  intro M hcomm
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsq6_pow : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h6ne : (Real.sqrt 6 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let s01 : CentrelessS3 := Equiv.swap 0 1
  have hs01_0 : s01 0 = 1 := Equiv.swap_apply_left 0 1
  have hs01_1 : s01 1 = 0 := Equiv.swap_apply_right 0 1
  have hs01_2 : s01 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
  have hr_00 : repS3MatR s01 0 0 = -1 := by
    unfold repS3MatR
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [s3FrameVR_mul_perm_apply, Matrix.transpose_apply, hs01_0, hs01_1, hs01_2]
    simp only [s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; field_simp [h2ne]; nlinarith [hsq2, hsq2_pow]
  have hr_01 : repS3MatR s01 0 1 = 0 := by
    unfold repS3MatR
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [s3FrameVR_mul_perm_apply, Matrix.transpose_apply, hs01_0, hs01_1, hs01_2]
    simp only [s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hr_10 : repS3MatR s01 1 0 = 0 := by
    unfold repS3MatR
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [s3FrameVR_mul_perm_apply, Matrix.transpose_apply, hs01_0, hs01_1, hs01_2]
    simp only [s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hr_11 : repS3MatR s01 1 1 = 1 := by
    unfold repS3MatR
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [s3FrameVR_mul_perm_apply, Matrix.transpose_apply, hs01_0, hs01_1, hs01_2]
    simp only [s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num; field_simp [h6ne]; nlinarith [hsq6, hsq6_pow]
  have hs01_00 : repS3Std.ρ s01 0 0 = -1 := by
    change (repS3MatR s01 0 0 : ℂ) = -1; rw [hr_00]; norm_num
  have hs01_01 : repS3Std.ρ s01 0 1 = 0 := by
    change (repS3MatR s01 0 1 : ℂ) = 0; rw [hr_01]; norm_num
  have hs01_10 : repS3Std.ρ s01 1 0 = 0 := by
    change (repS3MatR s01 1 0 : ℂ) = 0; rw [hr_10]; norm_num
  have hs01_11 : repS3Std.ρ s01 1 1 = 1 := by
    change (repS3MatR s01 1 1 : ℂ) = 1; rw [hr_11]; norm_num
  have hM01 : M 0 1 = 0 := by
    have h := congrFun (congrFun (hcomm s01) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hs01_00, hs01_01, hs01_11] at h
    linear_combination -h / 2
  have hM10 : M 1 0 = 0 := by
    have h := congrFun (congrFun (hcomm s01) 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hs01_00, hs01_10, hs01_11] at h
    linear_combination h / 2
  let s12 : CentrelessS3 := Equiv.swap 1 2
  have hs12_0 : s12 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
  have hs12_1 : s12 1 = 2 := Equiv.swap_apply_left 1 2
  have hs12_2 : s12 2 = 1 := Equiv.swap_apply_right 1 2
  have hr12_pos : 0 < repS3MatR s12 0 1 := by
    unfold repS3MatR
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [s3FrameVR_mul_perm_apply, Matrix.transpose_apply, hs12_0, hs12_1, hs12_2]
    simp only [s3FrameVR, Matrix.of_apply, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, one_div, div_eq_mul_inv]
    norm_num
    have h2pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have h6pos : (0 : ℝ) < (Real.sqrt 6)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have hprod : (0 : ℝ) < (Real.sqrt 2)⁻¹ * (Real.sqrt 6)⁻¹ := mul_pos h2pos h6pos
    linarith [hprod]
  have hs12_01_ne : repS3Std.ρ s12 0 1 ≠ 0 := by
    change (repS3MatR s12 0 1 : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr hr12_pos.ne'
  have hMdiag : M 0 0 = M 1 1 := by
    have h := congrFun (congrFun (hcomm s12) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hM01, hM10, mul_zero, zero_mul,
      add_zero, zero_add] at h
    have hsub : (M 0 0 - M 1 1) * repS3Std.ρ s12 0 1 = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hsub with h0 | hbad
    · linear_combination h0
    · exact absurd hbad hs12_01_ne
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [hM01]
  · simp [hM10]
  · simp [hMdiag]

/-- **Constructive Centreless Above-Bar Infinite-Dimensional Witness
    (`infinite_dim_centreless_crossover_witness`):**
    Instantiates `CentrelessCrossoverHypotheses` unconditionally with:
    - Centreless compact non-abelian group `CentrelessS3` (`Subgroup.center = ⊥`, faithful 2D
      unitary irrep `repS3Std` with double-Haar commutator frustration `3 / 4`);
    - Measure-weighted frustrated window on `Bool × (Bool × Bool)` where aligned sector `true`
      has correlation `1` yet total measure-weighted covariance contracts to `1 / 4 < 1`;
    - Above-bar base defect `A_base = 9 / 680 > 1 / 80` descending in `r_* = 3` quadratic
      doublings to `43046721 / 6800000000 ≤ 4913 / 640000`, welding into
      `infinite_dim_remedy_R2_holo_witness` with continuum gap
      `Δ = 13 / (640 * M_base * a_UV) > 0` on infinite-dimensional `OSHilbert`. -/
theorem infinite_dim_centreless_crossover_witness
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base) :
    ∃ C : CentrelessCrossoverHypotheses CentrelessS3 a_UV ha M_base hM_base,
      Subgroup.center CentrelessS3 = ⊥ ∧
      ((1 : ℝ) / 80 < C.A_dbl 0) ∧
      C.r_star = 3 ∧
      ((3 : ℝ) / 1600 < ∑ j ∈ Finset.range 2, C.H_holo.ε j) ∧
      ¬ FiniteDimensional ℝ (OSHilbert C.H_holo.D) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert C.H_holo.D,
        ⟪osVacuum C.H_holo.D, ψ⟫ = 0 →
        ‖osSemigroup C.H_holo.D t ψ‖ ≤
          Real.exp (-(((13 : ℝ) / (640 * M_base * a_UV))) * t) * ‖ψ‖) := by
  set ν0 : Measure Bool :=
    ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac false +
      ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac true
  have hν0_univ : ν0 Set.univ = 1 := by
    simp only [ν0, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  letI hprob_ν0 : IsProbabilityMeasure ν0 := ⟨hν0_univ⟩
  set μ0 : Measure (Bool × Bool) := Measure.count
  have hμ0_real : ∀ p : Bool × Bool, μ0.real {p} = 1 := fun p ↦ by
    change (Measure.count {p}).toReal = 1
    rw [Measure.count_singleton, ENNReal.toReal_one]
  set t0 : Bool → (Bool × Bool) → ℝ := fun η p ↦
    if η then (if p.1 = p.2 then (1 / 2 : ℝ) else 0) else (1 / 4 : ℝ)
  set f0 : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else -1
  set g0 : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
  have hfib_f : ∀ η : Bool, fibExp μ0 t0 f0 η = 0 := by
    intro η
    unfold fibExp
    rw [integral_fintype]
    · simp_rw [hμ0_real, one_smul]
      cases η <;>
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, t0, f0,
          ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] <;>
        norm_num
    · change Integrable _ Measure.count
      exact Integrable.of_finite
  have hfib_fg_false : fibCov μ0 t0 f0 g0 false = 0 := by
    unfold fibCov
    rw [hfib_f false, zero_mul, sub_zero]
    unfold fibExp
    rw [integral_fintype]
    · simp_rw [hμ0_real, one_smul]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, t0, f0, g0,
        ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      norm_num
    · change Integrable _ Measure.count
      exact Integrable.of_finite
  have hfib_fg_true : fibCov μ0 t0 f0 g0 true = 1 := by
    unfold fibCov
    rw [hfib_f true, zero_mul, sub_zero]
    unfold fibExp
    rw [integral_fintype]
    · simp_rw [hμ0_real, one_smul]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, t0, f0, g0,
        ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      norm_num
    · change Integrable _ Measure.count
      exact Integrable.of_finite
  have hdat_zero : datCov ν0 (fibExp μ0 t0 f0) (fibExp μ0 t0 g0) = 0 := by
    unfold datCov
    simp_rw [hfib_f]
    simp
  have hν0_true : (ν0 ({true} : Set Bool)).toReal ≤ (1 : ℝ) / 4 := by
    have hval : ν0 ({true} : Set Bool) = ENNReal.ofReal (1 / 4 : ℝ) := by
      simp [ν0, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    rw [hval, ENNReal.toReal_ofReal (by norm_num)]
  set A_q : ℕ → ℝ := fun r ↦ ((1 : ℝ) / 68) * ((9 : ℝ) / 10) ^ (2 ^ r)
  have hAq_nn : ∀ r : ℕ, 0 ≤ A_q r := fun r ↦ by dsimp only [A_q]; positivity
  have hAq_step : ∀ r : ℕ, A_q (r + 1) ≤ 68 * (A_q r) ^ 2 := by
    intro r
    dsimp only [A_q]
    have heq : ((1 : ℝ) / 68) * ((9 : ℝ) / 10) ^ (2 ^ (r + 1)) =
        68 * (((1 : ℝ) / 68) * ((9 : ℝ) / 10) ^ (2 ^ r)) ^ 2 := by
      rw [pow_succ, pow_mul]
      ring
    exact heq.le
  have hAq_3 : A_q 3 ≤ (4913 : ℝ) / 640000 := by
    dsimp only [A_q]
    norm_num
  have hM_UV_pos : 0 < (2 : ℝ) ^ (3 : ℕ) * M_base / 4 :=
    div_pos (mul_pos (pow_pos zero_lt_two 3) hM_base) (by norm_num)
  obtain ⟨H_w, hexceed_R1, _, _, _⟩ :=
    infinite_dim_remedy_R2_holo_witness a_UV ha ((2 : ℝ) ^ (3 : ℕ) * M_base / 4) hM_UV_pos
  let C0 : CentrelessCrossoverHypotheses CentrelessS3 a_UV ha M_base hM_base :=
    { d_rep := 2
      hd_ge2 := le_rfl
      R_adj := repS3Std
      hR_irr := repS3Std_irreducible
      hR_centre_triv := centreless_rep_isCentreTrivial repS3Std centrelessS3_center_eq_bot
      H_dat := Bool
      U_fib := Bool × Bool
      ν_dat := ν0
      μ_fib := μ0
      t_kern := t0
      f_obs := f0
      g_obs := g0
      B_align := {true}
      V_var := 1
      ε_align := (1 : ℝ) / 4
      ρ_frust := 0
      θ_dat := 0
      hB_meas := MeasurableSet.singleton true
      hV_pos := zero_lt_one
      hε0 := by norm_num
      hε1 := by norm_num
      hρ0 := le_rfl
      hρ1 := zero_le_one
      hθ_gap := by norm_num
      hfg_prod := Integrable.of_finite
      hfg_dat := Integrable.of_finite
      hmass_align := hν0_true
      hcov_align := fun η hη ↦ by
        rw [Set.mem_singleton_iff.mp hη, hfib_fg_true]
        norm_num
      hcov_frust := fun η hη ↦ by
        have hfalse : η = false := by
          cases η
          · rfl
          · exact absurd (Set.mem_singleton true) hη
        rw [hfalse, hfib_fg_false]
        norm_num
      hcov_dat := by
        rw [hdat_zero]
        norm_num
      A_dbl := A_q
      r_star := 3
      hA_dbl_nn := hAq_nn
      hA_base_lt68 := by dsimp only [A_q]; norm_num
      hA_dbl_step := hAq_step
      hr_star_R2 := hAq_3
      H_holo := H_w }
  have hgrand := grand_synthesis_centreless_continuum_gap CentrelessS3 a_UV ha M_base hM_base C0
  have habove80 : (1 : ℝ) / 80 < C0.A_dbl 0 := by
    change (1 : ℝ) / 80 < A_q 0
    dsimp only [A_q]
    norm_num
  have hgap640 : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert C0.H_holo.D,
      ⟪osVacuum C0.H_holo.D, ψ⟫ = 0 →
      ‖osSemigroup C0.H_holo.D t ψ‖ ≤
        Real.exp (-(((13 : ℝ) / (640 * M_base * a_UV))) * t) * ‖ψ‖ := by
    intro t ht ψ hψ
    have hb := (hgrand.2.2.2.2.2.2.2.1 ht ψ hψ).1
    have h640 : (80 : ℝ) * (2 : ℝ) ^ C0.r_star * M_base * a_UV = 640 * M_base * a_UV := by
      change (80 : ℝ) * (2 : ℝ) ^ (3 : ℕ) * M_base * a_UV = 640 * M_base * a_UV
      ring
    rwa [h640] at hb
  exact ⟨C0, centrelessS3_center_eq_bot, habove80, rfl, hexceed_R1,
    hgrand.2.2.2.2.2.2.2.2.2.1, hgap640⟩

end CentrelessS3Witness

#print axioms falsifier_F2_gaussian_rejected
#print axioms falsifier_F1_abelian_rejected
#print axioms grand_synthesis_centreless_continuum_gap
#print axioms centrelessS3_center_eq_bot
#print axioms repS3Std_irreducible
#print axioms infinite_dim_centreless_crossover_witness

end

end Aperanton
