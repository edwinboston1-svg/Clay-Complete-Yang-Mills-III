import Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

set_option autoImplicit false

namespace Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DProbe2

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `δ₀ ≤ 0` for `0 < δ₀`).
theorem unbent_forged1
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R → 4 * R + 4 ≤ M →
      ∀ z : Site4D (cube4 M),
        ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 M)
            ((roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  @roughSpanGoodEvent_hlf_span_of_tendsto_atTop SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    su2FaithfulCarrierRSGT δ₀ hδ₀ β_sc hβ_top

-- The unbent copy of `Forged2` (the control asks a coupling that tends to 1).
theorem unbent_forged2
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ z : Site4D (cube4 M),
        ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) (cube4 M)
            ((cubeSpanGoodEvent4D su2FaithfulCarrierRSGT.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  @cubeSpanGoodEvent4D_hlf_discharge_of_tendsto_atTop SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    su2FaithfulCarrierRSGT δ₀ hδ₀ β_sc hβ_top

-- The unbent copy of `Forged3` (the control asks `R = 0` for `1 ≤ R`).
theorem unbent_forged3
    (s : SU2Group → ℝ) (δ₀ : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (z : Site4D (cube4 M)) :
    (roughSpanGoodEvent s δ₀ M z R)ᶜ ⊆ (cubeSpanGoodEvent4D s δ₀ M z R)ᶜ :=
  @roughSpanGoodEvent_compl_subset_cubeSpanGoodEvent4D_compl SU2Group inferInstance
    s δ₀ M R inferInstance hR z

-- The statement of `Forged3` HOLDS: the row's binder is `_hR`, and its proof never uses it.
-- This is the proof of `RSGT1d`, copied from the module with that binder left out; it gives
-- the inclusion at every `R`, the radius 0 of the control among them. So the third control
-- bends a hypothesis that carries nothing.
theorem forged3_statement_holds
    {G : Type*} [Group G] (s : G → ℝ) (δ₀ : ℝ) {M R : ℕ} [NeZero M]
    (z : Site4D (cube4 M)) :
    (roughSpanGoodEvent s δ₀ M z R)ᶜ ⊆ (cubeSpanGoodEvent4D s δ₀ M z R)ᶜ := by
  classical
  intro U hU
  have hnot : ¬ (∀ x ∈ roughOuterReach s δ₀ M z R U, R < torusInfDist M z x) := hU
  push Not at hnot
  obtain ⟨x₀, hx₀_reach, hx₀_le⟩ := hnot
  obtain ⟨b, hb_2R, hb_mem, hrel₀⟩ := (Finset.mem_filter.mp hx₀_reach).2
  have hb_rough : isRoughCube4D s δ₀ b U := (Finset.mem_filter.mp hb_mem).2
  let stepRel : Site4D (cube4 M) → Site4D (cube4 M) → Prop := fun u v ↦
    (R ≤ torusInfDist M z u ∧ torusInfDist M z u ≤ 2 * R) ∧
    (R ≤ torusInfDist M z v ∧ torusInfDist M z v ≤ 2 * R) ∧
    isRoughCube4D s δ₀ u U ∧ isRoughCube4D s δ₀ v U ∧ torusInfDist M u v ≤ 1
  have hrel : Relation.ReflTransGen stepRel b x₀ :=
    @Relation.ReflTransGen.mono _ _ stepRel
      (fun u v huv ↦ by
        have hu_r : isRoughCube4D s δ₀ u U := (Finset.mem_filter.mp huv.2.2.1).2
        have hv_r : isRoughCube4D s δ₀ v U := (Finset.mem_filter.mp huv.2.2.2.1).2
        exact ⟨huv.1, huv.2.1, hu_r, hv_r, huv.2.2.2.2⟩) b x₀ hrel₀
  have hchain : ∀ {x : Site4D (cube4 M)}, Relation.ReflTransGen stepRel b x →
      ∃ γ : List (Site4D (cube4 M)), ∃ hne : γ ≠ [],
        IsLInfPath4D M γ ∧
        (∀ y ∈ γ, isRoughCube4D s δ₀ y U ∧
          R ≤ torusInfDist M z y ∧ torusInfDist M z y ≤ 2 * R) ∧
        γ.head hne = x ∧ γ.getLast hne = b := by
    intro x hx
    induction hx with
    | refl =>
      refine ⟨[b], List.cons_ne_nil b [], ?_, ?_, rfl, rfl⟩
      · intro i hi; simp at hi
      · intro y hy
        rw [List.mem_singleton.mp hy]
        exact ⟨hb_rough, by omega, by omega⟩
    | @tail c w _ hcw ih =>
      obtain ⟨γ_c, hne_c, hpath_c, hmem_c, hhd_c, hlast_c⟩ := ih
      refine ⟨w :: γ_c, List.cons_ne_nil w γ_c, ?_, ?_, rfl, ?_⟩
      · intro i hi
        rcases i with _ | j
        · have h0 : (w :: γ_c)[0]'(Nat.lt_of_succ_lt hi) = w := rfl
          have hlen_c : 0 < γ_c.length := List.length_pos_iff.mpr hne_c
          have h1 : (w :: γ_c)[1]'hi = c := by
            change γ_c[0]'hlen_c = c
            rw [← List.head_eq_getElem_zero hne_c, hhd_c]
          rw [h0, h1, torusInfDist_symm]
          exact hcw.2.2.2.2
        · exact hpath_c j (by simpa using hi)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_c
        · exact ⟨hcw.2.2.2.1, hcw.2.1.1, hcw.2.1.2⟩
        · exact hmem_c y hy_c
      · rw [List.getLast_cons hne_c, hlast_c]
  obtain ⟨γ, hne, hpath, hmem, hhd, hlast⟩ := hchain hrel
  have hx₀_ge : R ≤ torusInfDist M z x₀ := by
    have hx₀_in : x₀ ∈ γ := by rw [← hhd]; exact List.head_mem hne
    exact (hmem x₀ hx₀_in).2.1
  rw [Set.mem_compl_iff, cubeSpanGoodEvent4D, Set.mem_ofPred, not_not]
  refine ⟨γ, hne, hpath, hmem, ?_, ?_⟩
  · rw [hhd]; exact le_antisymm hx₀_le hx₀_ge
  · rw [hlast]; exact hb_2R

-- The unbent copy of `Forged4` (the control asks the threshold with a power at most 95).
theorem unbent_forged4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R →
      ∀ (z : Site4D (cube4 M)) {β δ₀ : ℝ}, 1 ≤ β →
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
          Real.exp (-(β * (δ₀ * (d : ℝ)))) ≤
            ((200 * Real.exp kappaBanachUV)⁻¹) ^ 96 →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            ((cubeSpanGoodEvent4D F.wilsonPlaq δ₀ M z R)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (192 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
            Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ := cubeSpanGoodEvent4D_compl_expect_le_evenBox F
  refine ⟨C_rate, hC_pos, fun {M n R} _ hM hR1 z {β δ₀} hβ hthresh ↦ ?_⟩
  exact hbound hM hR1 z hβ hthresh

-- The unbent copy of `Forged5` and of `Forged6`: `RSGT3d`, the row of the module that ends at
-- the two bounds of `hoffB`, kept whole at the kernel's SU(2) carrier, its one hypothesis
-- `hmgf_shell` as the row asks it (the radii up to `δ_uv / 16`; the power `R ^ 4`).
theorem unbent_forged5_6
    {ℓ_conf C_mgf M_mgf δ₀ δ_uv : ℝ}
    (hℓ : 0 < ℓ_conf) (hC_mgf : 1 ≤ C_mgf) (hM_mgf : 1 ≤ M_mgf)
    (hδ₀ : 0 < δ₀) (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hmgf_shell : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (roughSpanGoodEvent su2FaithfulCarrierRSGT.wilsonPlaq δ₀
          (twoLoopTorusSide M₁ K m) 0 R)
          (fun U ↦ Real.exp (((su2FaithfulCarrierRSGT.c_R * C_mgf)⁻¹ * (R : ℝ) ^ 4) *
            |stopCondCentred SU2Group su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m) δ₀
              (twoLoopTorusSide M₁ K m) 0 R
              (plaqCubeCellField su2FaithfulCarrierRSGT.wilsonPlaq) U|))) ≤ M_mgf) :
    ∃ C₀_F : ℝ, 1 ≤ C₀_F ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField su2FaithfulCarrierRSGT
            (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr su2FaithfulCarrierRSGT.wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField su2FaithfulCarrierRSGT
            (canonicalCubeScale su2FaithfulCarrierRSGT.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C₀_F ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :=
  faithful_hoffB_hlfFree_of_stoppingDom_subexp_mgf su2FaithfulCarrierRSGT
    hℓ hC_mgf hM_mgf hδ₀ huv_pos huv_le1 hK_top hβ_top hmgf_shell

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms forged3_statement_holds
#print axioms unbent_forged4
#print axioms unbent_forged5_6

end Aperanton.RoughSpanGoodEventAll20FamiliesTailAndSDSMHoffB4DProbe2
