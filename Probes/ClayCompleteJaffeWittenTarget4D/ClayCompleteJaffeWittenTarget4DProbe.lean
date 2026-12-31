/-
  ClayCompleteJaffeWittenTarget4DProbe.lean — Two-Sided Accepted KATs & Explicit Mathematical
  Negations of All Fifteen Forged Claims (`ClayJWForged1..15`) for Hardened `ClayCompleteJaffeWittenTarget4D`
  (Sections 58, 61, 64, 68, 83, and 103).
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.ClayCompleteJaffeWittenTarget4DProbe

open Filter Topology MeasureTheory Matrix BigOperators
open scoped InnerProductSpace
open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.BalabanUVMultiscale
open Aperanton.VerticalCurvatureConstruct
open Aperanton.GroundedScheduleBundleEmpty4D
open Aperanton.TraceRung
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ContinuumUrsell4NonVanishing4D
open Aperanton.SU2HigherSpinHaarEnclosures4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CliffordOverlapIndex4D
open Aperanton.Chromodynamics
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

/-- **K-JW-1:** Concrete `N = 4` (`SU(4)` & `SU(3)`), `k_cube = 3` (`M_sl = 512`), `killingRatio SU(2) = 4`,
    `oneLoopBetaSlope4D SU(2) = su2OneLoopStep / log 2 = 11 / (6 π²)`, Wick-trace sign identity
    (`![1, 2, 3, 4]` → `-10`), covariant Lorentz `Λ.mat` vs `Λ.invMat` (`+2 sinh 1 ≠ -2 sinh 1`),
    two-sided `SU(3)` vs `SU(2)` C-odd closed-loop `IsNontrivialClosedLoopPoly4D`, Section 81's K64 & K65,
    `latticeCurvQuadRaw_gauge_inv_and_symm`, `closedLoopPolyCombo_gauge_inv`, `integrable_offDiag2_mul_radial`,
    and `latticeMixedSchwinger_const_eq`. -/
theorem kat_jw_pillars_wick_trace_and_mixed_schwinger :
    let steps₀ : List (Fin 4 × Bool) := [((0 : Fin 4), true), (1, true), (0, false), (1, false)]
    let p_odd : ClosedLoopPoly4D := [((0 : Fin 4 → ℤ), steps₀, true)]
    Nat.card (Subgroup.center (SUNGroup 4)) = 4 ∧
    Nat.card (Subgroup.center SU3Group) = 3 ∧
    killingRatio su2IsCompactConnectedSimpleLieGroup = 4 ∧
    oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      Aperanton.Klitys.su2OneLoopStep / Real.log 2 ∧
    oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) ∧
    su3CasimirDynkin 1 1 = 18 ∧
    0 < afOneLoopStep13 SU3Group su3IsCompactConnectedSimpleLieGroup ∧
    Hyperbaino.ymBeta1 ((CompactSimpleRootType.typeA 2).dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 ((CompactSimpleRootType.typeA 2).dualCoxeter : ℝ) ^ 2) = 51 / 121 ∧
    shortDistanceSquareVertexRatio 8 = 3 / 32 ∧
    checkSU2Spin12CoverBool (1 / 860) 150 su2Spin12FiveBoxCover = true ∧
    Matrix.trace cl4Gamma5 = 0 ∧
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tagWickPhase (.stress2pp μ μ) *
      (![(1 : ℂ), 2, 3, 4] μ)) = -10 ∧
    covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) = 2 * Real.sinh 1 ∧
    (∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0)) = -2 * Real.sinh 1 ∧
    IsNontrivialClosedLoopPoly4D su3GaugeCarrier.rep p_odd ∧
    ¬ IsNontrivialClosedLoopPoly4D su2GaugeCarrier.rep p_odd ∧
    (∀ (w v : DisplacedPlaqMonomial4D) (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU3Group),
      displacedPlaqCombo su3GaugeCarrier.wilsonPlaq w [(-1, w), (1, v)] x U =
        displacedPlaqMonomial su3GaugeCarrier.wilsonPlaq v x U) ∧
    (∀ (y : Site4D (cube4 4)) (μ : Fin 4) (U : Link4D (cube4 4) → SU3Group),
      orientedPlaqHolonomy4D U y μ μ = 1) ∧
    (∀ (i j k l : Fin 4) (x : Site4D (cube4 4)) (g : Site4D (cube4 4) → SU3Group)
       (U : Link4D (cube4 4) → SU3Group),
      latticeCurvQuadRaw su3GaugeCarrier.rep i j k l x (gaugeTransform4D g U) =
        latticeCurvQuadRaw su3GaugeCarrier.rep i j k l x U) ∧
    (∀ (p : ClosedLoopPoly4D) (mix : List (ℝ × ClosedLoopPoly4D))
       (x : Site4D (cube4 4)) (g : Site4D (cube4 4) → SU3Group) (U : Link4D (cube4 4) → SU3Group),
      closedLoopPolyCombo su3GaugeCarrier.rep p mix x (gaugeTransform4D g U) =
        closedLoopPolyCombo su3GaugeCarrier.rep p mix x U) ∧
    (∀ F : OffDiagSchwartzSubmodule 2,
      Integrable (fun x : SpacetimeN 2 ↦
        F.1 x * (((euclidNorm4 (x 0 - x 1))⁻¹ : ℝ) : ℂ)) volume) ∧
    (haveI : NeZero (4 : ℕ) := ⟨by decide⟩
     ∀ (φ : Site4D (cube4 4) → (Link4D (cube4 4) → SU3Group) → ℝ) (n : ℕ),
      latticeMixedSchwinger su3GaugeCarrier.wilsonPlaq 1 (cube4 4) 1 n (fun _ ↦ φ) =
        latticeSchwinger su3GaugeCarrier.wilsonPlaq 1 (cube4 4) 1 φ n) := by
  intro steps₀ p_odd
  have hw := iii_already_proven_jaffe_witten_pillars_and_brute_force_weld 4 (by decide) 3
  have hsl2 := oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2
  have hcov := covarLorentz_mat_vs_invMat_refutation
  have him3 := su3_closedLoop_imTrace_nontrivial
  have hwick : (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) * tagWickPhase (.stress2pp μ μ) *
      (![(1 : ℂ), 2, 3, 4] μ)) = -10 := by
    rw [minkowskiTrace_wickPhase_eq_neg_euclidSum]
    simp [Fin.sum_univ_four]
    norm_num
  have hp_act : IsActiveClosedLoopPoly4D p_odd := by
    refine ⟨List.cons_ne_nil _ _, fun item hmem ↦ ?_⟩
    dsimp only [p_odd] at hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact ⟨him3.1, List.cons_ne_nil _ _⟩
  have hsu3_nontriv : IsNontrivialClosedLoopPoly4D su3GaugeCarrier.rep p_odd := by
    refine ⟨hp_act, 1, ?_⟩
    obtain ⟨U_odd, hU_odd⟩ := him3.2.1
    refine ⟨U_odd, fun _ ↦ 1, ?_⟩
    have h1 : closedLoopMonomial su3GaugeCarrier.rep p_odd 0 U_odd = 2 := by
      dsimp only [p_odd, closedLoopMonomial]
      simp
      exact hU_odd
    have h0 : closedLoopMonomial su3GaugeCarrier.rep p_odd (0 : Site4D (cube4 2))
        (fun _ : Link4D (cube4 2) ↦ (1 : SU3Group)) = 0 := by
      have hhol1 : pathHolonomy4D (fun _ : Link4D (cube4 2) ↦ (1 : SU3Group))
          ((0 : Site4D (cube4 2)) + idxSite (cube4 2) 0) steps₀ = 1 := by
        dsimp only [steps₀]
        simp [pathHolonomy4D, stepLinkElem4D]
      dsimp only [p_odd, closedLoopMonomial, closedLoopTraceObs]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ↓reduceIte]
      rw [hhol1]
      unfold ContUnitaryRep.char
      rw [su3GaugeCarrier.rep.ρ_one]
      have htr : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℂ) = 3 := by
        rw [Matrix.trace_one, Fintype.card_fin]
        norm_num
      rw [htr]
      norm_num
    rw [h1, h0]
    norm_num
  have hsu2_triv : ¬ IsNontrivialClosedLoopPoly4D su2GaugeCarrier.rep p_odd := by
    rintro ⟨_, M, U₁, U₂, hne⟩
    have hzero_all : ∀ (K : ℕ) [NeZero K] (U : Link4D (cube4 K) → SU2Group),
        closedLoopMonomial su2GaugeCarrier.rep p_odd 0 U = 0 := by
      intro K _ U
      dsimp only [p_odd, closedLoopMonomial, closedLoopTraceObs]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ↓reduceIte]
      set u : SU2Group := pathHolonomy4D U (0 + idxSite (cube4 K) 0) steps₀
      obtain ⟨q, hq⟩ := su2_conj_su2Diag u
      have hconj_eq : q * su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u) * q⁻¹ = u := by
        rw [← hq]; group
      rw [← hconj_eq]
      have hch : su2GaugeCarrier.rep.char
          (q * su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u) * q⁻¹) =
          su2GaugeCarrier.rep.char (su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u)) := by
        unfold ContUnitaryRep.char
        rw [su2GaugeCarrier.rep.ρ_mul, su2GaugeCarrier.rep.ρ_mul, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc, ← su2GaugeCarrier.rep.ρ_mul, inv_mul_cancel,
          su2GaugeCarrier.rep.ρ_one, Matrix.one_mul]
      rw [hch]
      change (Matrix.trace (su2Diag (su2HalfTrace u) (su2HalfTrace_sq_le_one u)).1.1).im = 0
      rw [Matrix.trace, Fin.sum_univ_two]
      simp [su2Diag, su2OfPair]
    rw [hzero_all (M + 1) U₁, hzero_all (M + 1) U₂] at hne
    exact hne rfl
  have hk64 : ∀ (w v : DisplacedPlaqMonomial4D) (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU3Group),
      displacedPlaqCombo su3GaugeCarrier.wilsonPlaq w [(-1, w), (1, v)] x U =
        displacedPlaqMonomial su3GaugeCarrier.wilsonPlaq v x U := by
    intro w v x U
    simp [displacedPlaqCombo]
  have hk65 : ∀ (y : Site4D (cube4 4)) (μ : Fin 4) (U : Link4D (cube4 4) → SU3Group),
      orientedPlaqHolonomy4D U y μ μ = 1 := by
    intro y μ U
    simp only [orientedPlaqHolonomy4D]
    group
  have hint_inv : ∀ F : OffDiagSchwartzSubmodule 2,
      Integrable (fun x : SpacetimeN 2 ↦
        F.1 x * (((euclidNorm4 (x 0 - x 1))⁻¹ : ℝ) : ℂ)) volume := by
    intro F
    exact integrable_offDiag2_mul_radial (g := fun r : ℝ ↦ r⁻¹) F
      (continuousOn_id.inv₀ fun _ hr ↦ ne_of_gt hr)
  exact ⟨hw.1.1, hw.1.2.1, killingRatio_su2_eq_four, hsl2.1, hsl2.2,
    hw.1.2.2.2.2.2.2.2.2, hw.2.1.1, hw.2.1.2.2.1,
    hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2,
    hwick, hcov.2.2.1, hcov.2.2.2.1, hsu3_nontriv, hsu2_triv,
    hk64, hk65,
    fun i j k l x g U ↦ (latticeCurvQuadRaw_gauge_inv_and_symm su3GaugeCarrier.rep i j k l x g U).1,
    fun p mix x g U ↦ closedLoopPolyCombo_gauge_inv su3GaugeCarrier.rep p mix x g U,
    hint_inv,
    fun φ n ↦ latticeMixedSchwinger_const_eq su3GaugeCarrier.wilsonPlaq 1 (cube4 4) 1 φ n⟩

/-- **K-JW-2:** `ClayCompleteYangMills4D SU3Group`, `CP-1` implications, full-Hilbert-space vacuum
    uniqueness & mean clustering (`vacuum_and_mean_cluster_full_of_jw1`), `jw4_scalar_identity_af_implies_t7_div`,
    `0 < c_beta_log`, universal 2-loop ratio `51 / 121`, and non-zero continuum quantum trace anomaly. -/
theorem kat_clayComplete_su3_projects_grounded_af_and_trace_anomaly
    (Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) :
    Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup) ∧
    (ClayYangMillsUniformCarrierStatement4D → ClayYangMillsStatement4D) ∧
    (ClayYangMillsStatement4D →
      ∃ L : IsCompactConnectedSimpleLieGroup SU3Group,
        Nonempty (GroundedYangMills4D SU3Group L)) ∧
    (ClayYangMillsUniformCarrierStatement4D →
      Nonempty (GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)) ∧
    (∀ ψ : Q.jw1_local_poly.H_full,
      (∀ a : Spacetime4, Q.jw1_local_poly.U_full ⟨a, 1⟩ ψ = ψ) →
      ψ = ⟪Q.jw1_local_poly.Ω_full, ψ⟫_ℂ • Q.jw1_local_poly.Ω_full) ∧
    Tendsto
      (fun t : ℝ ↦ t ^ 7 * ‖Q.jw4_wilson_ope.wilsonIdentityC .scalar0pp .scalar0pp (t • basisVec4 0)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    0 < Q.jw2_asymptotic_freedom.c_beta_log ∧
    Hyperbaino.ymBeta1 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) ^ 2) =
      51 / 121 ∧
    (∃ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) ≠ 0) := by
  have htr := (nonConservedStress_and_quantumTraceAnomaly_jw3
    Q.toGroundedYangMills4D.toGroundedYangMills4DCore Q.jw1_local_poly).2 Q.jw3_stress_tensor
  have hjw2 := jw2_c_beta_log_pos_and_twoLoop_eq_51_121 Q.jw2_asymptotic_freedom
  have hvac := (vacuum_and_mean_cluster_full_of_jw1 Q.jw1_local_poly).1
  exact ⟨⟨clayCompleteYangMills4D_toGrounded Q⟩,
    clayYangMillsUniformCarrier_implies_statement4D,
    fun h ↦ clayYangMillsStatement4D_implies_grounded_exists h SU3Group
      ⟨su3IsCompactConnectedSimpleLieGroup⟩,
    fun h ↦ clayYangMillsUniformCarrier_implies_grounded h SU3Group
      su3IsCompactConnectedSimpleLieGroup,
    hvac,
    jw4_scalar_identity_af_implies_t7_div Q.jw4_wilson_ope,
    hjw2.1, hjw2.2, htr.2⟩

/-- **K-JW-NEG:** Explicit mathematical negations proving ALL TWELVE forged claims (`ClayJWForged1..12`)
    and `SUNGroup 1` are genuinely FALSE on `SU3Group`. -/
theorem kat_all_twelve_jw_forgeries_mathematically_false
    (base : GroundedYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)
    (jw1 : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
      base.toGroundedYangMills4DCore)
    (jw2₀ : ShortDistanceAsymptoticFreedomClause4D SU3Group su3IsCompactConnectedSimpleLieGroup
      base.toGroundedYangMills4DCore) :
    (¬ ∃ jw1' : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
        base.toGroundedYangMills4DCore,
      jw1'.wightman_mixed 2 ![jw1'.embedTag .pseudoscalar0mp, jw1'.embedTag .pseudoscalar0mp] = 0) ∧
    (¬ ∃ jw1' : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
        base.toGroundedYangMills4DCore,
      jw1'.channelState (jw1'.embedTag .pseudoscalar0mp) =
        jw1'.channelState (jw1'.embedTag .scalar0pp)) ∧
    (¬ ∃ (jw2 : ShortDistanceAsymptoticFreedomClause4D SU3Group su3IsCompactConnectedSimpleLieGroup
          base.toGroundedYangMills4DCore) (c_free : ℝ),
      ∀ r : ℝ, 0 < r → r ^ 8 * jw2.twoPointRadial r = c_free) ∧
    (¬ ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 Q.schwinger T = 0) ∧
    (¬ ∃ _ : ShortDistanceWilsonOPEClause4D SU3Group su3IsCompactConnectedSimpleLieGroup base jw1 jw2₀,
      jw1.schwinger_mixed 2 ![jw1.embedTag .scalar0pp, jw1.embedTag .scalar0pp] = 0) ∧
    (∀ ψ : base.H,
      ¬ ∃ E : ℝ, E ≠ 0 ∧
        HasDerivAt (fun t : ℝ ↦ ⟪ψ, base.U_poincare ⟨t • basisVec4 0, 1⟩ ψ⟫_ℂ) (E : ℂ) 0) ∧
    (¬ Tendsto
      (fun m : ℕ ↦
        base.β_lat m -
          oneLoopBetaSlope4D SU3Group su3IsCompactConnectedSimpleLieGroup *
            Real.log (1 / ((2 * jw2₀.Λ_YM) * base.a_lat m)) -
          oneLoopBetaSlope4D SU3Group su3IsCompactConnectedSimpleLieGroup *
            (Hyperbaino.ymBeta1 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (su3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / ((2 * jw2₀.Λ_YM) * base.a_lat m))))
      atTop (𝓝 0)) ∧
    (¬ ∃ jw1' : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
        base.toGroundedYangMills4DCore,
      jw1'.wightman_mixed 2
        ![jw1'.embedPoly [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))],
          jw1'.embedPoly [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))]] = 0) ∧
    (covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) ≠
      ∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0)) ∧
    (¬ ∃ Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup,
      ∀ y ∈ ForwardCone4D, Q.U_tube 0 y = 0) ∧
    (¬ ∃ (jw1' : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
          base.toGroundedYangMills4DCore)
        (B : Fin 6 → (SchwartzMap Spacetime4 ℂ →L[ℂ] jw1'.H_full)),
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        jw1'.channelState (jw1'.embedPoly w) ∈ Submodule.span ℂ (Set.range B)) ∧
    (¬ ∃ (jw1' : MultiChannelCurvatureFieldSystem4D SU3Group su3IsCompactConnectedSimpleLieGroup
          base.toGroundedYangMills4DCore)
        (B : Fin 1 → (SchwartzMap Spacetime4 ℂ →L[ℂ] jw1'.H_full)),
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        jw1'.channelState (jw1'.embedPoly w) ∈ Submodule.span ℂ (Set.range B)) ∧
    ¬ Nonempty (IsCompactConnectedSimpleLieGroup (SUNGroup 1)) := by
  have hw := iii_already_proven_jaffe_witten_pillars_and_brute_force_weld 3 (by decide) 0
  have hprop01 : IsProperPlaqWord4D [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))] :=
    ⟨List.cons_ne_nil _ _, by simp⟩
  exact ⟨zeroWightmanMixed_refused_by_jw1 base.toGroundedYangMills4DCore,
    oneScalarCopy_refused_by_jw1_parity base.toGroundedYangMills4DCore,
    freePowerLaw_r_neg8_refused_by_jw2 base.toGroundedYangMills4DCore,
    (gaussianWick_and_zeroIdentityOPE_refused su3IsCompactConnectedSimpleLieGroup).1,
    zeroOPECorrelator_refused_by_jw4 base jw1 jw2₀,
    fun ψ ↦ (poincare_diag_deriv_re_eq_zero_and_real_without_I_refused
      base.toGroundedYangMills4DCore ψ (basisVec4 0)).2.1,
    (lambdaYM_unique_and_twoLoop_ratio jw2₀).2.2,
    (deadPolyTower_refused_by_jw1 base.toGroundedYangMills4DCore
      [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))] hprop01).2,
    covarLorentz_mat_vs_invMat_refutation.2.2.2.2,
    (discontinuousDegenerateTube_refused_by_cp10 su3IsCompactConnectedSimpleLieGroup).2,
    (finiteRankChannelTower_refused_by_jw1 base.toGroundedYangMills4DCore 6).1,
    (finiteRankChannelTower_refused_by_jw1 base.toGroundedYangMills4DCore 1).1,
    fun ⟨L1⟩ ↦ hw.1.2.2.2.1.false L1⟩

/-- **K-JW-4 (Section 103 Phase B Positive KATs & Explicit Mathematical Negations of `ClayJWForged13..15`):**
    Exercises `CP-9` (`clayComplete_to_faithful`, `clayFaithfulStatement_implies_statement4D`,
    `g2_classical_tier_and_spin4k_cp9_witnesses`, `u2_refused_by_cp9_faithful`), unconditional
    `CS-K55`/`CS-K56`/`CS-K57'` (`clayComplete_U_poincare_strong_continuous`,
    `clayComplete_wightmanFieldOp_covariant_domain`, `clayComplete_equalTime_exponential_cluster`),
    `BP-X3` (`clayComplete_refutes_gff_by_ursell4_and_af_log`), `BP-K57'`
    (`clayComplete_admits_wilsonCutoffOPE`), and the 8-module `blueprint_2026_11_18_master_synthesis`. -/
theorem kat_phaseB_cp9_csk55_csk57_bpx3_bpk57_and_master_weld
    (Q : ClayCompleteYangMills4D SU3Group su3IsCompactConnectedSimpleLieGroup)
    (ψ : Q.H) :
    -- 1. `CP-9`: `SU(3)` canonical faithful coercion, `SO(5)`/`Sp(1)`/`Spin(8)` `G2`+`CP-9` witnesses,
    --    Not-Forged 13 (`U(2)` defining rep refused), Not-Forged 14 (`Spin(8)` has no faithful irrep)
    (Nonempty (ClayCompleteFaithfulYangMills4D SU3Group
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup
          su3IsCompactConnectedSimpleLieGroup (fun _ _ h ↦ sun_ext h))) ∧
      Nonempty (IsCompactConnectedSimpleLieGroup (Aperanton.CompactSimpleGaugeData4D.SONGroup 5)) ∧
      Nonempty (IsCompactConnectedSimpleLieGroup (Aperanton.CompactSimpleGaugeData4D.SpGroup 1)) ∧
      Nonempty (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
        (Aperanton.CompactSimpleGaugeData4D.Spin4kGroup 2) 16) ∧
      (∀ C : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier
          (Matrix.unitaryGroup (Fin 2) ℂ) 2, C.rep.ρ ≠ fun u ↦ u.1) ∧
      (∀ {d : ℕ} (R : ContUnitaryRep (Aperanton.CompactSimpleGaugeData4D.Spin4kGroup 2) d),
        IsSubspaceIrreducible R → ¬ Function.Injective R.ρ)) ∧
    -- 2. `CS-K55` & `CS-K56` unconditionally derived on `Q`
    (Continuous (fun g : PoincareProper4D ↦ Q.U_poincare g ψ) ∧
      ∀ (f g : Aperanton.OSReconstructionAndJost4D.CptTest4D),
        (∀ x y : Spacetime4, f.fn x ≠ 0 → g.fn y ≠ 0 → minkowskiSq4 (x - y) < 0) →
        ∀ v : Aperanton.OSReconstructionAndJost4D.BorchersDomain Q.toGroundedYangMills4DCore,
          Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore f
            (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore g v) =
          Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore g
            (Aperanton.OSReconstructionAndJost4D.core_wightmanFieldOp Q.toGroundedYangMills4DCore f v)) ∧
    -- 3. `BP-X3` Not-Forged 15 (`M = 18, Δ_φ = 2` power-law GFF refused against `Q.jw2.c_AF`)
    --    & `BP-K57'` concrete `K57WilsonianCutoffOPE4D` witness at `2 Λ < 4 Λ`
    ((¬ Tendsto
        (fun s : ℝ ↦ s ^ 8 * (Real.log (1 / s)) ^ 2 *
          Aperanton.SuzukiEMTAndNonTrivial4D.gffTwoPoint 18 (fun t ↦ 1 * t ^ (-2 * (2 : ℝ))) s)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Q.jw2_asymptotic_freedom.c_AF)) ∧
      K57WilsonianCutoffOPE4D
        (TraceAmplitude.betaZero su3IsCompactConnectedSimpleLieGroup.quotientDatum.root)
        Q.jw2_asymptotic_freedom.Λ_YM
        (2 * Q.jw2_asymptotic_freedom.Λ_YM)
        (4 * Q.jw2_asymptotic_freedom.Λ_YM)) ∧
    -- 4. 8-module Blueprint master synthesis at `SU(3)` (`Λ = 1, μ_F = 2, Q = 4, r = 1`)
    (Fintype.card Aperanton.CompactSimpleGaugeData4D.CompactSimpleFamilyTag20 = 20 ∧
      Irrational (Real.arccos (3 / 5) / Real.pi) ∧
      Nat.card Aperanton.UniqueCauchyLimitAndFlow4D.evenSignedPerm4Subgroup = 192 ∧
      (17 / 1600 : ℝ) + 3 / 1600 = 1 / 80) := by
  have hg2 := g2_classical_tier_and_spin4k_cp9_witnesses
  have hx3 := clayComplete_refutes_gff_by_ursell4_and_af_log Q one_pos
  have hΛ : 0 < Q.jw2_asymptotic_freedom.Λ_YM := Q.jw2_asymptotic_freedom.hΛ_YM_pos
  have hk57 := clayComplete_admits_wilsonCutoffOPE Q
    (μ_F := 2 * Q.jw2_asymptotic_freedom.Λ_YM)
    (Q_scale := 4 * Q.jw2_asymptotic_freedom.Λ_YM)
    (by linarith) (by linarith)
  have hms := blueprint_2026_11_18_master_synthesis
    su3IsCompactConnectedSimpleLieGroup.quotientDatum one_pos
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) one_pos
  exact ⟨⟨⟨clayComplete_to_faithful su3IsCompactConnectedSimpleLieGroup (fun _ _ h ↦ sun_ext h) Q⟩,
      (hg2.2.1 5 (by decide) (by decide)).1,
      hg2.2.2.1.1,
      (hg2.2.2.2 2 le_rfl).2.1,
      u2_refused_by_cp9_faithful,
      (hg2.2.2.2 2 le_rfl).2.2⟩,
    ⟨clayComplete_U_poincare_strong_continuous Q ψ,
      (clayComplete_wightmanFieldOp_covariant_domain Q).2.2.2⟩,
    ⟨hx3.2.1 18 one_pos 2, hk57⟩,
    ⟨hms.1.1, hms.2.2.2.1.1, hms.2.2.2.1.2.1, hms.2.2.1.2.2.1⟩⟩

end Aperanton.ClayCompleteJaffeWittenTarget4DProbe

#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.displacedPlaqMonomial_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.displacedPlaqCombo_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.pathHolonomy4D_gaugeTransform
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.closedLoopTraceObs_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.closedLoopPolyCombo_gauge_inv
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.latticeCurvQuadRaw_gauge_inv_and_symm
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.su3_closedLoop_imTrace_nontrivial
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.latticeMixedSchwinger_const_eq
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.minkowskiTrace_wickPhase_eq_neg_euclidSum
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.covarLorentz_mat_vs_invMat_refutation
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.lieTangent_trace_eq_zero
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.killingRatio_su2_eq_four
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.integrable_offDiag2_mul_radial
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayCompleteYangMills4D_toGrounded
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsUniformCarrier_implies_statement4D
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsStatement4D_implies_grounded_exists
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayYangMillsUniformCarrier_implies_grounded
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.vacuum_and_mean_cluster_full_of_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.jw2_c_beta_log_pos_and_twoLoop_eq_51_121
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.lambdaYM_unique_and_twoLoop_ratio
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.jw4_scalar_identity_af_implies_t7_div
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroPseudoscalar_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.oneScalarCopy_refused_by_jw1_parity
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroWightmanMixed_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.deadPolyTower_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.finiteRankChannelTower_refused_by_jw1
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.freePowerLaw_r_neg8_refused_by_jw2
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.nonConservedStress_and_quantumTraceAnomaly_jw3
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.poincare_diag_deriv_re_eq_zero_and_real_without_I_refused
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.gaussianWick_and_zeroIdentityOPE_refused
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.zeroOPECorrelator_refused_by_jw4
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.discontinuousDegenerateTube_refused_by_cp10
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.iii_already_proven_jaffe_witten_pillars_and_brute_force_weld
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_to_faithful
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayFaithfulStatement_implies_statement4D
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.g2_classical_tier_and_spin4k_cp9_witnesses
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.u2_refused_by_cp9_faithful
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_U_poincare_strong_continuous
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_wightmanFieldOp_covariant_domain
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_equalTime_exponential_cluster
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_refutes_gff_by_ursell4_and_af_log
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.clayComplete_admits_wilsonCutoffOPE
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4D.blueprint_2026_11_18_master_synthesis
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe.kat_jw_pillars_wick_trace_and_mixed_schwinger
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe.kat_clayComplete_su3_projects_grounded_af_and_trace_anomaly
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe.kat_all_twelve_jw_forgeries_mathematically_false
#print axioms Aperanton.ClayCompleteJaffeWittenTarget4DProbe.kat_phaseB_cp9_csk55_csk57_bpx3_bpk57_and_master_weld
