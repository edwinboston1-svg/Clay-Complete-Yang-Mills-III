/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D
import Aperanton.PathHomotopyUniversalCover4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

/-!
# Positive Verification Probe `K1`–`K6` for `Aperanton.UVPlanarSquareCumulantWeld4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §8.1.
-/

set_option autoImplicit false

namespace Aperanton.UVPlanarSquareCumulantWeld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.PathHomotopyUniversalCover4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SmallFieldBrascampLiebFibre4D Aperanton.DressedBlockedTheory4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVPlanarSquareCumulantWeld4D

/-- `K1`: `SU2Group` OS reflection-positivity skewness-to-`ursellCumulant4` inequality (`UPSW1a`),
    skewness dominance floor (`UPSW1b`), and subsequential compactness upgrade (`UPSW1c`) on
    `ymExpect4D` for `rescaledCubeField` on `cube4 (2 * n)`. -/
theorem k1_su2_os_refl_skewness_and_compactness
    {n : ℕ} (hn : 1 ≤ n) (Z β : ℝ) {a : ℝ} (ha : 0 < a)
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (1 : ℝ) * a ≤ t₀) (hhigh : R + (1 : ℝ) * a < (n : ℝ) * a) :
    letI : NeZero (2 * n) := ⟨by omega⟩
    let L := su2IsCompactConnectedSimpleLieGroup
    let φ := rescaledCubeField L.carrier Z β (cube4 (2 * n))
    let T_refl := osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁
    let S_lat := latS L.carrier.wilsonPlaq β (cube4 (2 * n)) a φ
    let c₀₂ := (S_lat 2 (T_refl.subProd (quadEmb2 0 2 (by decide)))).re
    let c₁₃ := (S_lat 2 (T_refl.subProd (quadEmb2 1 3 (by decide)))).re
    let c₀₃ := (S_lat 2 (T_refl.subProd (quadEmb2 0 3 (by decide)))).re
    let s₃ := (S_lat 3 (T_refl.subProd quadEmb012)).re
    0 ≤ c₀₂ ∧
    c₀₃ ^ 2 ≤ c₀₂ * c₁₃ ∧
    s₃ ^ 2 ≤ c₀₂ * ((ursellCumulant4 S_lat T_refl).re + c₀₂ * c₁₃ + c₀₃ ^ 2) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  let L := su2IsCompactConnectedSimpleLieGroup
  have hs := L.carrier.continuous_wilsonPlaq
  have hcont_c : ∀ x : Site4D (cube4 (2 * n)),
      Continuous (plaqCubeCellField L.carrier.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_c : ∀ (x v : Site4D (cube4 (2 * n))) (U : Link4D (cube4 (2 * n)) → SU2Group),
      plaqCubeCellField L.carrier.wilsonPlaq (x + v) (shiftConfig v U) =
        plaqCubeCellField L.carrier.wilsonPlaq x U :=
    fun x v U ↦ plaqCubeCellField_shift _ x v U
  have hzero : ∀ x : Site4D (cube4 (2 * n)),
      ymExpect4D SU2Group L.carrier.wilsonPlaq β (cube4 (2 * n))
        (rescaledCubeField L.carrier Z β (cube4 (2 * n)) x) = 0 := by
    intro x
    have hcov_r := cov_aff Z
      (fieldMean L.carrier.wilsonPlaq β (cube4 (2 * n)) (plaqCubeCellField L.carrier.wilsonPlaq))
      hcov_c
    have heq : rescaledCubeField L.carrier Z β (cube4 (2 * n)) x =
        fun U ↦ rescaledCubeField L.carrier Z β (cube4 (2 * n)) 0 (shiftConfig (-x) U) := by
      funext U
      have h := hcov_r x (-x) U
      rw [add_neg_cancel] at h
      exact h.symm
    rw [heq, ymExpect4D_shiftConfig L.carrier.wilsonPlaq β (-x)]
    change fieldMean L.carrier.wilsonPlaq β (cube4 (2 * n))
      (rescaledCubeField L.carrier Z β (cube4 (2 * n))) = 0
    unfold rescaledCubeField
    rw [fieldMean_aff hs β _ _ hcont_c, sub_self, mul_zero]
  have hloc : ∀ (x : Site4D (cube4 (2 * n))) (U V : Link4D (cube4 (2 * n)) → SU2Group),
      (∀ e : Link4D (cube4 (2 * n)), SiteNear4D (cube4 (2 * n)) 1 x e.1 → U e = V e) →
      rescaledCubeField L.carrier Z β (cube4 (2 * n)) x U =
        rescaledCubeField L.carrier Z β (cube4 (2 * n)) x V := by
    intro x U V h
    unfold rescaledCubeField aff
    rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V h]
  have hcell : ∀ (x : Site4D (cube4 (2 * n))) (U : Link4D (cube4 (2 * n)) → SU2Group),
      rescaledCubeField L.carrier Z β (cube4 (2 * n)) (cellRefl0 x) U =
        rescaledCubeField L.carrier Z β (cube4 (2 * n)) x (reflLinkConfig0 U) :=
    readsCell_aff _ _ fun y W ↦
      plaqCubeCellField_cellRefl0 L.carrier.wilsonPlaq L.carrier.wilsonPlaq_conj
        L.carrier.wilsonPlaq_inv y W
  have hm := os_refl_skewness_sq_le_ursellCumulant4 (N := cube4 (2 * n)) rfl
    hs L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv β ha
    (fun x ↦ cont_aff _ _ hcont_c x) hzero 1 hloc hcell
    x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁
    (by simpa using hlow) (by simpa using hhigh)
  exact ⟨hm.1, hm.2.2.1, hm.2.2.2⟩

private lemma quadFormMat_two_smul_one_fin4 (v : Fin 4 → ℝ) :
    quadFormMat ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v =
      2 * ∑ i : Fin 4, (v i) ^ 2 := by
  unfold quadFormMat
  simp only [Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num
  ring

/-- `K2`: Exact rational evaluation (`= 1`) of the 4-dimensional Lebesgue Gaussian connected
    4-point quadratic cumulant (`UPSW2`, `multidim_gauss_quad_four_conn_eq`) on `Q = 2 • I₄` for
    the 4-cycle linear forms `ℓ = ![![1,1,0,0], ![0,1,1,0], ![0,0,1,1], ![1,0,0,1]]`
    (`g_{01} = g_{12} = g_{23} = g_{03} = 1/2`, `g_{02} = g_{13} = 0`, `16 * (1/2)^4 = 1`),
    plus `SU2Group` (`simpleLieDim = 3`) `3 ≤ simpleLieDim`. -/
theorem k2_exact_four_cycle_gauss_cumulant_eq_one_and_su2_pos :
    let Q : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • 1
    let ℓ : Fin 4 → Fin 4 → ℝ :=
      ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1]]
    let Z := multidimGaussZ Q
    let E4 := (∫ v : Fin 4 → ℝ, (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    let E2 := fun r s : Fin 4 ↦ (∫ v : Fin 4 → ℝ,
      gaussCentredSq Q (ℓ r) v * gaussCentredSq Q (ℓ s) v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    E4 - E2 0 1 * E2 2 3 - E2 0 2 * E2 1 3 - E2 0 3 * E2 1 2 = 1 ∧
    3 ≤ simpleLieDim su2IsCompactConnectedSimpleLieGroup := by
  intro Q ℓ Z E4 E2
  have hQ : Q.IsHermitian := by
    ext i j
    simp [Q, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  have hcoerc : ∀ v : Fin 4 → ℝ, 2 * (∑ i : Fin 4, (v i) ^ 2) ≤ quadFormMat Q v := fun v ↦
    (quadFormMat_two_smul_one_fin4 v).ge
  have hQ_inv : Q⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have hmul : Q * ((1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      ext i j; simp [Q, Matrix.mul_apply, Matrix.one_apply]
    have hdet : IsUnit Q.det := by
      have hd : Q.det = 16 := by
        dsimp [Q]; rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
      exact isUnit_iff_ne_zero.mpr (by linarith)
    calc Q⁻¹ = Q⁻¹ * (Q * ((1 / 2 : ℝ) • 1)) := by rw [hmul, Matrix.mul_one]
      _ = (Q⁻¹ * Q) * ((1 / 2 : ℝ) • 1) := by simp only [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
  have hu := multidim_gauss_quad_four_conn_eq Q hQ two_pos hcoerc ℓ
  refine ⟨?_, three_le_finrank_lieTangent su2IsCompactConnectedSimpleLieGroup⟩
  rw [hu]
  simp only [hQ_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_four, ℓ]
  norm_num

/-- `K3`: `SU2Group` and `UnivCover` instantiations of `iterCoarseCumulant4_smul` and
    `faithful_uv_jacobian_prod_enclosure` (`UPSW3`). -/
theorem k3_su2_iterCoarseCumulant4_smul_and_jacobian
    {M : ℕ} [NeZero M] (aSeq : ℕ → ℝ) (β₀ ζ : ℝ) (r : ℕ)
    (Φ : Fin 4 → (Link4D (cube4 M) → SU2Group) → ℝ)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (UnivCover su2IsCompactConnectedSimpleLieGroup) d_sc)
    {β_sc : ℝ} (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    (hs₁_large : 1024 * (1 : ℝ) ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε : ℕ → ℝ)
    (hε : ∀ j < r,
      |ε j| ≤ 1 / (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc (s₁ + j)) ^ 2) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    iterCoarseCumulant4 SU2Group s aSeq β₀ (cube4 M) r (fun i V ↦ ζ * Φ i V) =
      ζ ^ 4 * iterCoarseCumulant4 SU2Group s aSeq β₀ (cube4 M) r Φ ∧
    |(∏ j ∈ Finset.range r, (1 + ε j)) ^ 4 - 1| ≤ 1 / 16 := by
  have hsmul := iterCoarseCumulant4_smul SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq aSeq β₀ ζ (cube4 M) r Φ
  have hjac := faithful_uv_jacobian_prod_enclosure
    (univCoverIsCompactConnectedSimpleLieGroup su2IsCompactConnectedSimpleLieGroup)
    F_sc hβ_sc hδ_sc_lo zero_le_one hs₁_pos hs₁_large r ε hε
  exact ⟨hsmul, hjac.2.2⟩

/-- `K4`: Universal-cover `UnivCover` turnkey synthesis (`UPSW4d`) with parametric amplitude ratio
    `0 < ρ`, Hasenfratz shift `Δβ_1loop : ℝ`, and short-distance profile `f_af_sc : ℝ → ℝ`,
    producing `0 < transmutedLambdaYM`, the Hasenfratz `Λ_YM` relation, and
    `Nonempty (GroundedYangMills4D G L)`. -/
theorem k4_turnkey_grounded_and_unpacked_cover_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (UnivCover L) d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ρ : ℝ} (hρ : 0 < ρ)
    (Δβ_1loop : ℝ) (f_af_sc : ℝ → ℝ)
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hβ_shift : 2 * faithfulOneLoopSlope F_sc ≤ β_sc - Δβ_1loop)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_faithful : ∀ m : ℕ,
      swapDefect4D (UnivCover L) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (huv_sc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (C₀_sc : ℝ) (_ : 1 ≤ C₀_sc)
        (s₀ : ℕ) (c_uv : ℝ) (_ : 0 < c_uv)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let β_m := β_sc_seq m
            let φ_m := faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              β_m (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_sc_seq (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (hsite_diff_ge2 : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
      let δβ := fun m : ℕ ↦ δβ_sc m / killingCouplingRatio F_sc L
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      Real.exp (-(Δβ_1loop / faithfulOneLoopSlope F_sc)) *
        transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    Nonempty (GroundedYangMills4D G L) := by
  have hw := unpacked_continuum_and_grounded_of_faithfulFormB_cover
    (univCoverIsCompactConnectedSimpleLieGroup L) F_sc L hℓ hρ Δβ_1loop f_af_sc
    hβ_sc hβ_shift hδ_sc_lo hδ_sc_zero hcold_faithful huv_sc hsite_diff_ge2
  exact ⟨hw.1, hw.2.1, hw.2.2.2.2.2.2.1⟩

/-- `K5`: `SU2Group` zero-observable instantiation of
    `sign_symmetric_skewness_and_wick_ursell4_zero_control` (`UPSW5`) on `ymExpect4D`. -/
theorem k5_su2_sign_symmetric_and_wick_zero_control
    {M : ℕ} [NeZero M] (β a : ℝ) (F₃ : OffDiagSchwartzSubmodule 3)
    (T : SeparatedTestQuadruple4D) :
    let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    let φ₀ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ := fun _ _ ↦ 0
    latS s β (cube4 M) a φ₀ 3 F₃ = 0 ∧
    ursellCumulant4 (latS s β (cube4 M) a φ₀) T = 0 := by
  let s := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
  let φ₀ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ := fun _ _ ↦ 0
  have hs := su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
  have hc := sign_symmetric_skewness_and_wick_ursell4_zero_control (G := SU2Group) hs β a (cube4 M)
    (φ := φ₀) (fun _ ↦ continuous_const)
  have hsym : ∀ (m : ℕ) (σ : Fin m → Site4D (cube4 M)),
      ymExpect4D SU2Group s β (cube4 M) (fun U ↦ ∏ i : Fin m, (-φ₀ (σ i) U)) =
        ymExpect4D SU2Group s β (cube4 M) (fun U ↦ ∏ i : Fin m, φ₀ (σ i) U) := by
    intro m σ; simp [φ₀]
  have hzero := (hc.1 hsym).1
  have hwick : ∀ σ : Fin 4 → Site4D (cube4 M),
      ymExpect4D SU2Group s β (cube4 M) (fun U ↦ ∏ i : Fin 4, φ₀ (σ i) U) =
        ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 0) U * φ₀ (σ 1) U) *
          ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 2) U * φ₀ (σ 3) U) +
        ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 0) U * φ₀ (σ 2) U) *
          ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 1) U * φ₀ (σ 3) U) +
        ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 0) U * φ₀ (σ 3) U) *
          ymExpect4D SU2Group s β (cube4 M) (fun U ↦ φ₀ (σ 1) U * φ₀ (σ 2) U) := by
    intro σ
    have h4 : (fun _ : Link4D (cube4 M) → SU2Group ↦ (0 : ℝ) ^ 4) = fun _ ↦ 0 := by norm_num
    have h2 : (fun _ : Link4D (cube4 M) → SU2Group ↦ (0 : ℝ) * 0) = fun _ ↦ 0 := by norm_num
    have hz0 : ymExpect4D SU2Group s β (cube4 M) (fun _ ↦ (0 : ℝ)) = 0 := hzero 0
    simp only [φ₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h4, h2, hz0]
    ring
  exact ⟨(hc.1 hsym).2 F₃, hc.2 hzero (fun _ _ _ ↦ rfl) hwick T⟩

/-- `K6`: `rfl` identity of exported constants with their home definitions (`UD1`–`UD2`). -/
theorem k6_home_exports_rfl
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β ℓ_conf : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (M₀ s₀ s₁ m : ℕ) (K : ℕ → ℕ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    UVPlanarSquareCumulantWeld4D.faithfulRescaledCubeField F Z β N =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeField F Z β N ∧
    UVPlanarSquareCumulantWeld4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
      FaithfulRescaledCubeField4D.faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m ∧
    UVPlanarSquareCumulantWeld4D.killingCouplingRatio F L =
      UVOctaveScales4D.killingCouplingRatio F L ∧
    UVPlanarSquareCumulantWeld4D.uvOctaveScale ℓ_conf s₀ =
      UVOctaveScales4D.uvOctaveScale ℓ_conf s₀ ∧
    UVPlanarSquareCumulantWeld4D.uvCoarseSide M₀ K s₁ m =
      UVOctaveScales4D.uvCoarseSide M₀ K s₁ m ∧
    UVPlanarSquareCumulantWeld4D.multidimGaussZ Q =
      DressedBlockedTheory4D.multidimGaussZ Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Aperanton.UVPlanarSquareCumulantWeld4DProbe
