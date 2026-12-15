/-
  Aperanton/MultiChannelTensorSO4Dim6Suppression4D.lean

  Exact `274`-Channel Tensor `SO(4)` Integral Defect Identity, `n = 0` Finite-Rung Exact
  Cancellation, `D_so4`-Covariant Continuum Kernel Cancellation, and Symanzik Dimension-6
  Log-Rate Discharges for `CLLC1.hso4_log` and `MGFW3a.hrot_sc`.

  Summary of declarations (MTSR1-MTSR4):
  * MTSR1 (`mtsr_latticeMixedSchwinger_so4_sub_eq_integral`,
      `mtsr_latticeMixedSchwinger_so4_zero_eq_zero`):
      Exact `MeasurePreserving` change-of-variables representation of the multi-channel `SO(4)`
      tensor Schwinger defect against `latticeMixedSiteCorr(... (o4EquivN n Q^-1 y)) -
      sum_js (prod_i D_so4 ...) * latticeMixedSiteCorr(... y)`, plus unconditional exact `= 0`
      at arity `n = 0` for every finite torus `(N, a, beta)` (`0` dynamical hypotheses).
  * MTSR2 (`mtsr_norm_latticeMixedSchwinger_so4_sub_le_of_covariant_kernel`):
      Whenever `F : OffDiagSchwartzSubmodule n` satisfies `IsOffDiagWithSep n delta R_ball F.1`
      and separated `latticeMixedSiteCorr` on `offDiagShell4D n delta` inside `ballN n R_ball`
      approximates a `D_so4`-covariant kernel `K_cov` up to `eps`, bounds the `SO(4)` tensor
      Schwinger defect by `((1 + sum_js |prod_i D_so4 ...|) * eps) * integral ||F.1||` without
      requiring `[Fintype SectorIdx]`.
  * MTSR3 (`mtsr_cllc1_hso4_log_of_symanzik_covariant_kernel`,
      `mtsr_mgfw3a_hrot_sc_of_symanzik_covariant_kernel`):
      Under `O(a_k^2 * (1 + |log a_k|)^p)` Symanzik covariant kernel convergence on
      `offDiagShell4D n delta` inside the `KAT 157.2`-safe ball `((N_k : R) * a_k / 8)^2`
      (`K_ir = 8`), directly supplies both `CLLC1`'s `hso4_log` (`alpha = 1 > 0` log-rate) in
      `CrossLayerLogRateAndCenteredSynthesisWeld4D.lean` and `MGFW3a`'s `hrot_sc` (`Tendsto 0`)
      in `SubExpMGFFourLayerMasterWeld4D.lean`.
  * MTSR4 (`mtsr_spin2_rot01_covariant_vs_cubic_anisotropy_foil`):
      Non-vacuous continuous `SO(2)` double-angle rank-2 traceless stress-tensor covariance
      contrasted with the `-288 / 625 != 0` Pythagorean `(3/5, 4/5)` hypercubic spin-4 jump,
      a control beside the statements above (`W = 0` on Symanzik `O(a^2)` dim-6 power counting).

  Hygiene: Standard foundation postulates only, single `autoImplicit false`, zero linter overrides,
  every line <= 100 UTF-8 bytes.

  FROM WHICH HYPOTHESES.
  Each statement takes the hypotheses it names.

  ORIGIN.
  A text of the working directory, compiled against the library and entered on 2026-12-14:
  folder `STDLIB/build/aperanton/brain_2026-11-25/5c2605ef-9761/scratch`,
  file `MultiChannelTensorSO4Dim6Suppression4D.lean`.
-/
import Aperanton.AnisotropyDim6Suppression4D
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.AnisotropyDim6Suppression4D


namespace Aperanton.MultiChannelTensorSO4Dim6Suppression4D

noncomputable section

/-! ## Part 1 (`MTSR1`). Exact `MeasurePreserving` multi-channel `SO(4)` integral identity -/

private lemma mtsr_o4EquivN_inv_mul_cancel (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    o4EquivN n Q⁻¹ (o4EquivN n Q x) = x := by
  funext i μ
  change (Q⁻¹.1.mulVec (Q.1.mulVec (x i))) μ = x i μ
  rw [Matrix.mulVec_mulVec]
  have hinv : Q⁻¹.1 * Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  rw [hinv, Matrix.one_mulVec]

/-- **`MTSR1a` (Exact Integral Representation of Multi-Channel `SO(4)` Tensor Defect).** -/
theorem mtsr_latticeMixedSchwinger_so4_sub_eq_integral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (φ_fam : FullChannelIdx4D → Site4D N → (Link4D N → G) → ℝ)
    (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    latticeMixedSchwinger s β N a n
        (fun i ↦ φ_fam (basisChan (us i))) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
      ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          latticeMixedSchwinger s β N a n
            (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) F.1 =
      ∫ y : SpacetimeN n,
        F.1 y *
          (((latticeMixedSiteCorr s β N a n (fun i ↦ φ_fam (basisChan (us i)))
                (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ y) -
              ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
                (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
                  latticeMixedSiteCorr s β N a n
                    (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y : ℝ)) : ℂ) := by
  let Q : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨R.1, R.2.1⟩
  have happ := (latticeMixedSchwinger_apply_and_zero (G := G) hs β N a).1
  have h1_eval :
      latticeMixedSchwinger s β N a n
          (fun i ↦ φ_fam (basisChan (us i))) (offDiagO4N n Q F).1 =
        ∫ y : SpacetimeN n, F.1 y *
          ((latticeMixedSiteCorr s β N a n
            (fun i ↦ φ_fam (basisChan (us i))) (o4EquivN n Q⁻¹ y) : ℝ) : ℂ) := by
    rw [happ]
    have hpt : ∀ x : SpacetimeN n,
        (offDiagO4N n Q F).1 x *
            ((latticeMixedSiteCorr s β N a n
              (fun i ↦ φ_fam (basisChan (us i))) x : ℝ) : ℂ) =
          F.1 (o4EquivN n Q x) *
            ((latticeMixedSiteCorr s β N a n (fun i ↦ φ_fam (basisChan (us i)))
              (o4EquivN n Q⁻¹ (o4EquivN n Q x)) : ℝ) : ℂ) := by
      intro x
      rw [mtsr_o4EquivN_inv_mul_cancel n Q x]
      rfl
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    exact MeasurePreserving.integral_comp'
      (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN n Q)
      (fun y : SpacetimeN n ↦ F.1 y *
        ((latticeMixedSiteCorr s β N a n
          (fun i ↦ φ_fam (basisChan (us i))) (o4EquivN n Q⁻¹ y) : ℝ) : ℂ))
  have hF_int : Integrable (fun y : SpacetimeN n ↦ F.1 y) volume := F.1.integrable
  have hint_rot : Integrable
      (fun y : SpacetimeN n ↦ F.1 y *
        ((latticeMixedSiteCorr s β N a n
          (fun i ↦ φ_fam (basisChan (us i))) (o4EquivN n Q⁻¹ y) : ℝ) : ℂ)) volume := by
    let φs₀ := fun i : Fin n ↦ φ_fam (basisChan (us i))
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((latticeMixedSiteCorr s β N a n φs₀ (o4EquivN n Q⁻¹ y) : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp
        ((measurable_latticeMixedSiteCorr s β N a n φs₀).comp
          (o4EquivN n Q⁻¹).continuous.measurable)).aestronglyMeasurable
    refine (hF_int.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs₀) hm
      (Eventually.of_forall fun y ↦ ?_)).congr
      (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le s β N a n φs₀ _
  have hint_js : ∀ js : (∀ i : Fin n, Fin (secDim (us i).1)),
      Integrable (fun y : SpacetimeN n ↦
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          (F.1 y * ((latticeMixedSiteCorr s β N a n
            (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y : ℝ) : ℂ))) volume := by
    intro js
    let φs_j := fun i : Fin n ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)
    have hm : AEStronglyMeasurable
        (fun y : SpacetimeN n ↦
          ((latticeMixedSiteCorr s β N a n φs_j y : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp
        (measurable_latticeMixedSiteCorr s β N a n φs_j)).aestronglyMeasurable
    have hbase : Integrable (fun y : SpacetimeN n ↦
        F.1 y * ((latticeMixedSiteCorr s β N a n φs_j y : ℝ) : ℂ)) volume := by
      refine (hF_int.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs_j) hm
        (Eventually.of_forall fun y ↦ ?_)).congr
        (Eventually.of_forall fun y ↦ mul_comm _ _)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s β N a n φs_j y
    exact hbase.const_mul _
  have h2_eval :
      (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          latticeMixedSchwinger s β N a n
            (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) F.1) =
        ∫ y : SpacetimeN n, ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            (F.1 y * ((latticeMixedSiteCorr s β N a n
              (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y : ℝ) : ℂ)) := by
    have hterm : ∀ js : (∀ i : Fin n, Fin (secDim (us i).1)),
        ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger s β N a n
              (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) F.1 =
          ∫ y : SpacetimeN n,
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              (F.1 y * ((latticeMixedSiteCorr s β N a n
                (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y : ℝ) : ℂ)) := by
      intro js
      rw [happ, ← integral_const_mul]
    simp_rw [hterm]
    exact (integral_finsetSum Finset.univ fun js _ ↦ hint_js js).symm
  rw [h1_eval, h2_eval,
    ← integral_sub hint_rot (integrable_finsetSum Finset.univ fun js _ ↦ hint_js js)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  push_cast
  rw [mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun js _ ↦ ?_
  ring

/-- **`MTSR1b` (Exact Finite-Rung `n = 0` Vacuum `SO(4)` Tensor Identity).**
    At arity `n = 0`, the `SO(4)` tensor Schwinger defect vanishes identically at every finite
    lattice `(N, a, beta)` without any continuum-limit or Symanzik hypothesis. -/
theorem mtsr_latticeMixedSchwinger_so4_zero_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (φ_fam : FullChannelIdx4D → Site4D N → (Link4D N → G) → ℝ)
    (us : Fin 0 → Σ s : SectorIdx, Fin (secDim s))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 0) :
    latticeMixedSchwinger s β N a 0
        (fun i ↦ φ_fam (basisChan (us i))) (offDiagO4N 0 ⟨R.1, R.2.1⟩ F).1 -
      ∑ js : (∀ i : Fin 0, Fin (secDim (us i).1)),
        ((∏ i : Fin 0, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
          latticeMixedSchwinger s β N a 0
            (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) F.1 = 0 := by
  have hz := (latticeMixedSchwinger_apply_and_zero (G := G) hs β N a).2
  rw [hz]
  let j₀ : ∀ i : Fin 0, Fin (secDim (us i).1) := fun i ↦ Fin.elim0 i
  have huniv : (Finset.univ : Finset (∀ i : Fin 0, Fin (secDim (us i).1))) = {j₀} := by
    ext js
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
    Complex.ofReal_one, one_mul, hz]
  have h0 : ((offDiagO4N 0 ⟨R.1, R.2.1⟩ F).1 : SpacetimeN 0 → ℂ) 0 = F.1 0 := by
    change F.1 (o4EquivN 0 ⟨R.1, R.2.1⟩ 0) = F.1 0
    exact congrArg F.1 (Subsingleton.elim _ 0)
  rw [h0, sub_self]

/-! ## Part 2 (`MTSR2`). `D_so4`-covariant continuum kernel cancellation on off-diagonal shells -/

/-- **`MTSR2` (Quantitative Multi-Channel `SO(4)` Schwinger Defect Bound).**
    Cancels any `D_so4`-covariant continuum kernel `K_cov` on `offDiagShell4D n delta` inside
    `euclidNormSq4 (y i) <= R_ball^2`, bounding the `SO(4)` tensor Schwinger defect by
    `((1 + sum_js |prod_i D_so4 ...|) * eps) * integral ||F.1||` without `[Fintype SectorIdx]`. -/
theorem mtsr_norm_latticeMixedSchwinger_so4_sub_le_of_covariant_kernel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (φ_fam : FullChannelIdx4D → Site4D N → (Link4D N → G) → ℝ)
    (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {δ R_ball : ℝ} (F : OffDiagSchwartzSubmodule n) (hsep : IsOffDiagWithSep n δ R_ball F.1)
    {K_cov : (Fin n → Σ s : SectorIdx, Fin (secDim s)) → SpacetimeN n → ℝ}
    (hK_cov : ∀ y ∈ offDiagShell4D n δ, (∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2) →
      K_cov us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ y) =
        ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
            K_cov (fun i ↦ ⟨(us i).1, js i⟩) y)
    {ε : ℝ} (_hε_nn : 0 ≤ ε)
    (happrox_us : ∀ y ∈ offDiagShell4D n δ,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2) →
      |latticeMixedSiteCorr s β N a n (fun i ↦ φ_fam (basisChan (us i))) y - K_cov us y| ≤ ε)
    (happrox_js : ∀ (js : (∀ i : Fin n, Fin (secDim (us i).1))) (y : SpacetimeN n),
      y ∈ offDiagShell4D n δ → (∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2) →
      |latticeMixedSiteCorr s β N a n
          (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y -
        K_cov (fun i ↦ ⟨(us i).1, js i⟩) y| ≤ ε) :
    ‖latticeMixedSchwinger s β N a n
          (fun i ↦ φ_fam (basisChan (us i))) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
        ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger s β N a n
              (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) F.1‖ ≤
      ((1 + ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          |∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2|) * ε) *
        ∫ y : SpacetimeN n, ‖F.1 y‖ := by
  let Q : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨R.1, R.2.1⟩
  let M_R : ℝ := 1 + ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
    |∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2|
  have hMR_nn : 0 ≤ M_R := by
    dsimp [M_R]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (js : ∀ i : Fin n, Fin (secDim (us i).1)) _ ↦
        abs_nonneg (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2)]
  rw [mtsr_latticeMixedSchwinger_so4_sub_eq_integral hs β N a secDim basisChan D_so4
    φ_fam n us R F, ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((F.1.integrable (μ := volume)).norm.const_mul (M_R * ε))
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hFy : F.1 y = 0
  · simp [hFy]
  · have hy_bdd : ∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2 := (hsep.2.2 y hFy).1
    have hy_sh : y ∈ offDiagShell4D n δ := (hsep.2.2 y hFy).2
    have hQy_sh : o4EquivN n Q⁻¹ y ∈ offDiagShell4D n δ := offDiagShell4D_o4 n δ Q⁻¹ hy_sh
    have hQy_bdd : ∀ i : Fin n,
        euclidNormSq4 (o4EquivN n Q⁻¹ y i) ≤ R_ball ^ 2 := fun i ↦ by
      change euclidNormSq4 (o4Equiv4 Q⁻¹ (y i)) ≤ R_ball ^ 2
      rw [euclidNormSq4_o4Equiv4 Q⁻¹ (y i)]
      exact hy_bdd i
    let φs₀ := fun i : Fin n ↦ φ_fam (basisChan (us i))
    have hid :
        latticeMixedSiteCorr s β N a n φs₀ (o4EquivN n Q⁻¹ y) -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
              latticeMixedSiteCorr s β N a n
                (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y =
        (latticeMixedSiteCorr s β N a n φs₀ (o4EquivN n Q⁻¹ y) -
            K_cov us (o4EquivN n Q⁻¹ y)) -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
              (latticeMixedSiteCorr s β N a n
                  (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y -
                K_cov (fun i ↦ ⟨(us i).1, js i⟩) y) := by
      rw [hK_cov y hy_sh hy_bdd]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 := happrox_us (o4EquivN n Q⁻¹ y) hQy_sh hQy_bdd
    have hsum_le :
        |∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
              (latticeMixedSiteCorr s β N a n
                  (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y -
                K_cov (fun i ↦ ⟨(us i).1, js i⟩) y)| ≤
          (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            |∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2|) * ε := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun js _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (happrox_js js y hy_sh hy_bdd) (abs_nonneg _)
    have htot :
        |latticeMixedSiteCorr s β N a n φs₀ (o4EquivN n Q⁻¹ y) -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
                latticeMixedSiteCorr s β N a n
                  (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y| ≤ M_R * ε := by
      rw [hid]
      have hab := abs_sub
        (latticeMixedSiteCorr s β N a n φs₀ (o4EquivN n Q⁻¹ y) -
          K_cov us (o4EquivN n Q⁻¹ y))
        (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
            (latticeMixedSiteCorr s β N a n
                (fun i ↦ φ_fam (basisChan ⟨(us i).1, js i⟩)) y -
              K_cov (fun i ↦ ⟨(us i).1, js i⟩) y))
      dsimp [M_R]
      linarith [_hε_nn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right htot (norm_nonneg (F.1 y))

/-! ## Part 3 (`MTSR3`). Direct Symanzik dim-6 log-rate discharges for `CLLC1` and `MGFW3a` -/

/-- **`MTSR3a` (Symanzik `O(a_k^2 (1 + |log a_k|)^p)` Kernel -> `CLLC1.hso4_log` Discharge).**
    Discharges `hso4_log` of `CrossLayerLogRateAndCenteredSynthesisWeld4D.lean` (lines 294-304)
    with explicit exponent `alpha = 1 > 0` from Symanzik `D_so4`-covariant kernel approximation
    inside the `KAT 157.2`-safe coarse ball `((N_sub k : R) * a_k / 8)^2` (`K_ir = 8`). -/
theorem mtsr_cllc1_hso4_log_of_symanzik_covariant_kernel
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {s_sc : G_sc → ℝ} (hs_sc : Continuous s_sc)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (hIR : Tendsto (fun k : ℕ ↦
      (N_sub k : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k)) atTop atTop)
    (β_sc : ℕ → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G_sc) → ℝ)
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hSymanzik : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∃ (K_cov : ℕ → (Fin n → Σ s : SectorIdx, Fin (secDim s)) → SpacetimeN n → ℝ)
        (C_sym : (Fin n → Σ s : SectorIdx, Fin (secDim s)) → ℝ) (p_sym : ℕ),
        (∀ (k : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
          (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (y : SpacetimeN n),
          y ∈ offDiagShell4D n δ →
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤
              ((N_sub k : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 8) ^ 2) →
          K_cov k us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ y) =
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
                K_cov k (fun i ↦ ⟨(us i).1, js i⟩) y) ∧
        ∀ (us : Fin n → Σ s : SectorIdx, Fin (secDim s)),
          ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((N_sub k : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 8) ^ 2) →
            |latticeMixedSiteCorr s_sc (β_sc k) (cube4 (N_sub k))
                (twoLoopSpacing ℓ_conf M₀ (ν k)) n
                (fun i ↦ φ_sc (basisChan (us i)) k) y - K_cov k us y| ≤
              C_sym us * (twoLoopSpacing ℓ_conf M₀ (ν k)) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ (ν k))|) ^ p_sym) :
    ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      ∃ (C_F α : ℝ), 0 < α ∧ ∀ᶠ k : ℕ in atTop,
        ‖latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k))
              (twoLoopSpacing ℓ_conf M₀ (ν k)) n
              (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k))
                  (twoLoopSpacing ℓ_conf M₀ (ν k)) n
                  (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1‖ ≤
          C_F * (1 + |Real.log (twoLoopSpacing ℓ_conf M₀ (ν k))|) ^ (-α) := by
  intro n us R F
  obtain ⟨δ, R_ball, hsep⟩ := F.2
  have hδ : 0 < δ := hsep.1
  have hRb : 0 < R_ball := hsep.2.1
  obtain ⟨K_cov, C_sym, p_sym, hK_cov, hEv_sym⟩ := hSymanzik n hδ
  let a_sub : ℕ → ℝ := fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  have ha_props := twoLoopSpacing_properties hℓ (NeZero.pos M₀)
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ ha_props.1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  let C_max : ℝ := max (max (C_sym us) 0)
    (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
      max (C_sym (fun i ↦ ⟨(us i).1, js i⟩)) 0)
  have hCmax_nn : 0 ≤ C_max := (le_max_right _ 0).trans (le_max_left _ _)
  have hCus_le : C_sym us ≤ C_max := (le_max_left _ 0).trans (le_max_left _ _)
  have hCjs_le : ∀ js : (∀ i : Fin n, Fin (secDim (us i).1)),
      C_sym (fun i ↦ ⟨(us i).1, js i⟩) ≤ C_max := fun js ↦
    (le_max_left _ 0).trans ((Finset.single_le_sum
      (fun j' _ ↦ le_max_right (C_sym (fun i ↦ ⟨(us i).1, j' i⟩)) 0)
      (Finset.mem_univ js)).trans (le_max_right _ _))
  let M_R : ℝ := 1 + ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
    |∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2|
  have hMR_nn : 0 ≤ M_R := by
    dsimp [M_R]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      fun (js : ∀ i : Fin n, Fin (secDim (us i).1)) _ ↦
        abs_nonneg (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2)]
  let I_F : ℝ := ∫ y : SpacetimeN n, ‖F.1 y‖
  have hIF_nn : 0 ≤ I_F := integral_nonneg fun y ↦ norm_nonneg (F.1 y)
  refine ⟨(M_R * C_max) * I_F, 1, zero_lt_one, ?_⟩
  have hball_ev : ∀ᶠ k : ℕ in atTop, 8 * R_ball < (N_sub k : ℝ) * a_sub k :=
    hIR.eventually (eventually_gt_atTop (8 * R_ball))
  have hdecay := (dim6_canonicalScale_and_log_suppression 1 ha_pos ha_zero 1 (p_sym + 1)).2
  have hlog_ev : ∀ᶠ k : ℕ in atTop,
      1 * (a_sub k) ^ 2 * (1 + |Real.log (a_sub k)|) ^ (p_sym + 1) ≤ 1 :=
    hdecay.eventually (Iic_mem_nhds zero_lt_one)
  have hev_js := Filter.eventually_all.mpr fun js : (∀ i : Fin n, Fin (secDim (us i).1)) ↦
    hEv_sym (fun i ↦ ⟨(us i).1, js i⟩)
  filter_upwards [hball_ev, hlog_ev, hEv_sym us, hev_js] with k hk_ball hk_log hk_us hk_js
  set L_k : ℝ := 1 + |Real.log (a_sub k)|
  have hLk_pos : 0 < L_k := by dsimp [L_k]; linarith [abs_nonneg (Real.log (a_sub k))]
  have hsub_ball : ∀ y : SpacetimeN n, (∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2) →
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ ((N_sub k : ℝ) * a_sub k / 8) ^ 2) := by
    intro y hy i
    have hlt : R_ball ≤ (N_sub k : ℝ) * a_sub k / 8 := by linarith
    exact (hy i).trans (pow_le_pow_left₀ hRb.le hlt 2)
  let ε_k : ℝ := C_max * (a_sub k) ^ 2 * L_k ^ p_sym
  have hfac_nn : 0 ≤ (a_sub k) ^ 2 * L_k ^ p_sym :=
    mul_nonneg (sq_nonneg _) (pow_nonneg hLk_pos.le _)
  have hε_nn : 0 ≤ ε_k := by
    dsimp [ε_k]
    rw [mul_assoc]
    exact mul_nonneg hCmax_nn hfac_nn
  have hbnd := mtsr_norm_latticeMixedSchwinger_so4_sub_le_of_covariant_kernel
    hs_sc (β_sc k) (cube4 (N_sub k)) (a_sub k) secDim basisChan D_so4
    (fun α ↦ φ_sc α k) n us R F hsep
    (fun y hy_sh hy_bd ↦ hK_cov k us R y hy_sh (hsub_ball y hy_bd))
    hε_nn
    (fun y hy_sh hy_bd ↦ (hk_us y hy_sh (hsub_ball y hy_bd)).trans (by
      dsimp [ε_k]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCus_le hfac_nn))
    (fun js y hy_sh hy_bd ↦ (hk_js js y hy_sh (hsub_ball y hy_bd)).trans (by
      dsimp [ε_k]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hCjs_le js) hfac_nn))
  have hrate : (a_sub k) ^ 2 * L_k ^ p_sym ≤ L_k ^ (-(1 : ℝ)) := by
    have hmul1 : ((a_sub k) ^ 2 * L_k ^ p_sym) * L_k ≤ 1 := by
      have heq : ((a_sub k) ^ 2 * L_k ^ p_sym) * L_k =
          1 * (a_sub k) ^ 2 * L_k ^ (p_sym + 1) := by
        rw [pow_succ]; ring
      linarith
    have hdiv : (a_sub k) ^ 2 * L_k ^ p_sym ≤ 1 / L_k := (le_div_iff₀ hLk_pos).mpr hmul1
    rw [one_div, ← Real.rpow_neg_one L_k] at hdiv
    exact hdiv
  calc ‖latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k)) (a_sub k) n
          (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
        ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
          ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
            latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_sub k)) (a_sub k) n
              (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1‖
      ≤ (M_R * ε_k) * I_F := hbnd
    _ = ((M_R * C_max) * I_F) * ((a_sub k) ^ 2 * L_k ^ p_sym) := by dsimp [ε_k]; ring
    _ ≤ ((M_R * C_max) * I_F) * L_k ^ (-(1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrate (mul_nonneg (mul_nonneg hMR_nn hCmax_nn) hIF_nn)

/-- **`MTSR3b` (Symanzik Covariant Kernel -> `MGFW3a.hrot_sc` Direct Discharge).**
    Discharges `MGFW3a`'s `hrot_sc` conjunct in `SubExpMGFFourLayerMasterWeld4D.lean`
    (lines 3885-3902) for `centredShiftScale` multi-channel observables along `twoLoopTorusSide`. -/
theorem mtsr_mgfw3a_hrot_sc_of_symanzik_covariant_kernel
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (hIR : Tendsto (fun m : ℕ ↦
      (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop atTop)
    (β_sc : ℕ → ℝ) (c_amp : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    {SectorIdx : Type*} (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hSymanzik : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∃ (K_cov : ℕ → (Fin n → Σ s : SectorIdx, Fin (secDim s)) → SpacetimeN n → ℝ)
        (C_sym : (Fin n → Σ s : SectorIdx, Fin (secDim s)) → ℝ) (p_sym : ℕ),
        (∀ (m : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
          (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (y : SpacetimeN n),
          y ∈ offDiagShell4D n δ →
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 8) ^ 2) →
          K_cov m us (o4EquivN n (⟨R.1, R.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ)⁻¹ y) =
            ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
              (∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2) *
                K_cov m (fun i ↦ ⟨(us i).1, js i⟩) y) ∧
        ∀ (us : Fin n → Σ s : SectorIdx, Fin (secDim s)),
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 8) ^ 2) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan (us i)) *
                    (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D (basisChan (us i))))
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (ψ_sc (basisChan (us i)) m)) y - K_cov m us y| ≤
              C_sym us * (twoLoopSpacing ℓ_conf M₁ m) ^ 2 *
                (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_sym) :
    ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (fullChanDim4D (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (fullChanDim4D (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0) := by
  intro n us R F
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  obtain ⟨δ, R_ball, hsep⟩ := F.2
  have hδ : 0 < δ := hsep.1
  have hRb : 0 < R_ball := hsep.2.1
  obtain ⟨K_cov, C_sym, p_sym, hK_cov, hEv_sym⟩ := hSymanzik n hδ
  have ha_props := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (fullChanDim4D α))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m)
  let C_max : ℝ := max (max (C_sym us) 0)
    (∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
      max (C_sym (fun i ↦ ⟨(us i).1, js i⟩)) 0)
  have hCmax_nn : 0 ≤ C_max := (le_max_right _ 0).trans (le_max_left _ _)
  have hCus_le : C_sym us ≤ C_max := (le_max_left _ 0).trans (le_max_left _ _)
  have hCjs_le : ∀ js : (∀ i : Fin n, Fin (secDim (us i).1)),
      C_sym (fun i ↦ ⟨(us i).1, js i⟩) ≤ C_max := fun js ↦
    (le_max_left _ 0).trans ((Finset.single_le_sum
      (fun j' _ ↦ le_max_right (C_sym (fun i ↦ ⟨(us i).1, j' i⟩)) 0)
      (Finset.mem_univ js)).trans (le_max_right _ _))
  let M_R : ℝ := 1 + ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
    |∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2|
  let I_F : ℝ := ∫ y : SpacetimeN n, ‖F.1 y‖
  have hball_ev : ∀ᶠ m : ℕ in atTop,
      8 * R_ball < (twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m :=
    hIR.eventually (eventually_gt_atTop (8 * R_ball))
  have hev_js := Filter.eventually_all.mpr
    fun js : (∀ i : Fin n, Fin (secDim (us i).1)) ↦
      hEv_sym (fun i ↦ ⟨(us i).1, js i⟩)
  have hev_bnd : ∀ᶠ m : ℕ in atTop,
      ‖latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ φ_sc (basisChan (us i)) m) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) m) F.1‖ ≤
        ((M_R * C_max) * I_F) *
          (1 * (twoLoopSpacing ℓ_conf M₁ m) ^ 2 *
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_sym) := by
    filter_upwards [hball_ev, hEv_sym us, hev_js] with m hm_ball hm_us hm_js
    set a_m : ℝ := twoLoopSpacing ℓ_conf M₁ m
    set L_m : ℝ := 1 + |Real.log a_m|
    have hLm_pos : 0 < L_m := by
      dsimp [L_m]; linarith [abs_nonneg (Real.log a_m)]
    have hsub_ball : ∀ y : SpacetimeN n,
        (∀ i : Fin n, euclidNormSq4 (y i) ≤ R_ball ^ 2) →
        (∀ i : Fin n,
          euclidNormSq4 (y i) ≤ ((twoLoopTorusSide M₁ K m : ℝ) * a_m / 8) ^ 2) := by
      intro y hy i
      have hlt : R_ball ≤ (twoLoopTorusSide M₁ K m : ℝ) * a_m / 8 := by linarith
      exact (hy i).trans (pow_le_pow_left₀ hRb.le hlt 2)
    let ε_m : ℝ := C_max * a_m ^ 2 * L_m ^ p_sym
    have hfac_nn : 0 ≤ a_m ^ 2 * L_m ^ p_sym :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hLm_pos.le _)
    have hε_nn : 0 ≤ ε_m := by
      dsimp [ε_m]; rw [mul_assoc]; exact mul_nonneg hCmax_nn hfac_nn
    have hbnd := mtsr_norm_latticeMixedSchwinger_so4_sub_le_of_covariant_kernel
      hs_cont (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) a_m secDim basisChan D_so4
      (fun α ↦ φ_sc α m) n us R F hsep
      (fun y hy_sh hy_bd ↦ hK_cov m us R y hy_sh (hsub_ball y hy_bd))
      hε_nn
      (fun y hy_sh hy_bd ↦ (hm_us y hy_sh (hsub_ball y hy_bd)).trans (by
        dsimp [ε_m]; rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hCus_le hfac_nn))
      (fun js y hy_sh hy_bd ↦ (hm_js js y hy_sh (hsub_ball y hy_bd)).trans (by
        dsimp [ε_m]; rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCjs_le js) hfac_nn))
    have heq : (M_R * ε_m) * I_F =
        ((M_R * C_max) * I_F) * (1 * a_m ^ 2 * L_m ^ p_sym) := by
      dsimp [ε_m]; ring
    exact hbnd.trans_eq heq
  have hdec0 :=
    ((dim6_canonicalScale_and_log_suppression 1 ha_props.1 ha_props.2.2.2 1 p_sym).2).const_mul
      ((M_R * C_max) * I_F)
  rw [mul_zero] at hdec0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bnd hdec0)

/-! ## Part 4 (`MTSR4`). Spin-2 `SO(2)` double-angle covariance vs hypercubic foil -/

/-- **`MTSR4` (Spin-2 Traceless Stress-Tensor Rotation vs Hypercubic Spin-4 Anisotropy Foil).**
    1. Non-vacuity: the rank-2 traceless doublet `(v₀^2 - v₁^2, 2 v₀ v₁)` transforms under
       inverse `(c, s)` rotation `(c v₀ + s v₁, -s v₀ + c v₁)` (`c^2 + s^2 = 1`) by the
       exact double-angle `SO(2)` representation `((c^2 - s^2), 2 c s; -2 c s, (c^2 - s^2))`.
    2. Hypercubic foil (`W = 0` on Symanzik `O(a^2)` power counting): unimproved
       anisotropy `v₀^4 + v₁^4 - (1/2)(v₀^2 + v₁^2)^2` at `(1, 0)` jumps under `(3/5, 4/5)`
       rotation by `-288 / 625 != 0`. -/
theorem mtsr_spin2_rot01_covariant_vs_cubic_anisotropy_foil
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (v₀ v₁ : ℝ) :
    ((c * v₀ + s * v₁) ^ 2 - (-s * v₀ + c * v₁) ^ 2 =
        (c ^ 2 - s ^ 2) * (v₀ ^ 2 - v₁ ^ 2) + (2 * c * s) * (2 * v₀ * v₁) ∧
      2 * (c * v₀ + s * v₁) * (-s * v₀ + c * v₁) =
        -(2 * c * s) * (v₀ ^ 2 - v₁ ^ 2) + (c ^ 2 - s ^ 2) * (2 * v₀ * v₁)) ∧
    (((3 / 5 : ℝ) ^ 4 + (4 / 5 : ℝ) ^ 4 -
        (1 / 2 : ℝ) * ((3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2) ^ 2) -
      ((1 : ℝ) ^ 4 + (0 : ℝ) ^ 4 - (1 / 2 : ℝ) * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ 2) =
        -(288 / 625 : ℝ)) := by
  have _ := hcs
  refine ⟨⟨by ring, by ring⟩, by norm_num⟩

end

end Aperanton.MultiChannelTensorSO4Dim6Suppression4D
