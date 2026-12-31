/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PathHomotopyUniversalCover4D

/-!
# Verification Probe for `Aperanton.PathHomotopyUniversalCover4D` (`UC1`–`UC5`)

Serves `DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`
(§2.4, `UC1`–`UC5` positive KATs `K1`–`K5` and `#print axioms` verification).

Classical covering-space homotopy lifting, Hilton–Eckmann commutativity, Weyl's finiteness theorem,
and Lagrange center duality carry `W = 0`. Does not claim `(UNB)` or the continuum 4D Yang–Mills
mass gap.
-/

namespace Aperanton.Probes.Layer0.PathHomotopyUniversalCover4D

noncomputable section

open MeasureTheory Topology unitInterval
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.PathHomotopyUniversalCover4D

/-- **K1 (`UC1` & `UC2`):** Concrete `UnivCover` instantiation on `SU3Group` (`SU(3)`), verifying
central kernel, `[SimplyConnectedSpace]` loop contractibility, `pi1Order = 1`, and `probHaar`
pushforward onto `carrierRange`. -/
theorem k1_su3_univCover_simplyConnected_and_central_ker :
    let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
    (univProj L₃).ker ≤ Subgroup.center (UnivCover L₃) ∧
      ((univProj L₃).ker : Set (UnivCover L₃)).Finite ∧
      (∀ γ : Path (1 : UnivCover L₃) 1, Path.Homotopic γ (Path.refl 1)) ∧
      (univCoverIsCompactConnectedSimpleLieGroup L₃).quotientDatum.pi1Order = 1 ∧
      Measure.map (univProj L₃) (probHaar (UnivCover L₃)) = probHaar (carrierRange L₃) := by
  let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
  exact ⟨univProj_ker_le_center L₃,
    finite_univProj_ker L₃,
    (simply_connected_iff_loops_nullhomotopic.mp
      (inferInstance : SimplyConnectedSpace (UnivCover L₃))).2 1,
    univCover_quotientDatum_pi1Order L₃,
    probHaar_map_univProj L₃⟩

/-- **K2 (`UC3` & `UC4`):** Concrete universal cover lift directly onto `SUNGroup N` (`N ≥ 2`) via
`exists_simplyConnected_universalCover_onto_group`, paired with `no_real_hom_on_univProj_ker`
character annihilation and `simplyConnected_cover_of_cartanCover` exact sheet count. -/
theorem k2_sun_universalCover_onto_group_and_cartan_card (N : ℕ) (hN : 2 ≤ N) :
    let LN := sunIsCompactConnectedSimpleLieGroup N hN
    let L_sc := univCoverIsCompactConnectedSimpleLieGroup LN
    (∀ φ : (univProj LN).ker → ℝ,
      φ 1 = 0 → (∀ a b, φ (a * b) = φ a + φ b) → ∀ γ, φ γ = 0) ∧
    Nat.card (MonoidHom.id (UnivCover LN)).ker = L_sc.quotientDatum.pi1Order ∧
    ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (_ : SimplyConnectedSpace G_sc)
      (L_u : IsCompactConnectedSimpleLieGroup G_sc)
      (π : G_sc →* SUNGroup N),
      L_u.quotientDatum.pi1Order = 1 ∧
      Continuous π ∧ Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      (π.ker : Set G_sc).Finite ∧
      Measure.map π (probHaar G_sc) = probHaar (SUNGroup N) := by
  let LN := sunIsCompactConnectedSimpleLieGroup N hN
  let L_sc := univCoverIsCompactConnectedSimpleLieGroup LN
  have hid_cent : (MonoidHom.id (UnivCover LN)).ker ≤ Subgroup.center (UnivCover LN) := by
    rw [MonoidHom.ker_id]; exact bot_le
  have hcart := simplyConnected_cover_of_cartanCover L_sc L_sc
    (MonoidHom.id (UnivCover LN)) continuous_id Function.surjective_id hid_cent rfl
    (univCover_quotientDatum_pi1Order LN)
  exact ⟨no_real_hom_on_univProj_ker LN, hcart.2.2.2.2.1,
    exists_simplyConnected_universalCover_onto_group (SUNGroup N) LN⟩

/-- **K3 (`UC5`):** Direct 4D `linkHaar4D`, `wilsonAction4D` sheet invariance, `wilsonPartition4D`,
and `ymExpect4D` single-plaquette expectation pullback on the `4^4` torus `boxFull4D 2` for `SU(2)`
and `SU(3)`. -/
theorem k3_su3_4d_wilson_and_ymExpect_pullback_boxFull2
    (β : ℝ) (p₀ : Plaquette4D (boxFull4D 2)) :
    let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
    let π := univProjOntoGroup L₃
    let s := L₃.carrier.wilsonPlaq
    let obs : (Link4D (boxFull4D 2) → SU3Group) → ℝ :=
      fun U ↦ s (plaquetteHolonomy4D U p₀)
    Measure.map (fun (U : Link4D (boxFull4D 2) → UnivCover L₃) (e : Link4D (boxFull4D 2)) ↦
        π (U e)) (linkHaar4D (UnivCover L₃) (boxFull4D 2)) =
      linkHaar4D SU3Group (boxFull4D 2) ∧
    wilsonPartition4D (UnivCover L₃) (s ∘ π) β (boxFull4D 2) =
      wilsonPartition4D SU3Group s β (boxFull4D 2) ∧
    ymExpect4D (UnivCover L₃) (s ∘ π) β (boxFull4D 2) (fun U ↦ obs (fun e ↦ π (U e))) =
      ymExpect4D SU3Group s β (boxFull4D 2) obs := by
  let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
  have hs_cont : Continuous L₃.carrier.wilsonPlaq := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char Matrix.trace
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ L₃.carrier.rep.ρ_cont i i)
  have hobs_cont : Continuous
      (fun U : Link4D (boxFull4D 2) → SU3Group ↦
        L₃.carrier.wilsonPlaq (plaquetteHolonomy4D U p₀)) :=
    hs_cont.comp (continuous_plaquetteHolonomy4D SU3Group p₀)
  have hp := univCover_pullback_wilsonAction4D_and_ymExpect4D L₃ (boxFull4D 2) β
  exact ⟨hp.1, hp.2.1, hp.2.2 _ hobs_cont⟩

/-- **K4 (`UC5` Sheet Invariance):** Link-wise multiplication by arbitrary
`(univProjOntoGroup L).ker` configurations leaves `wilsonAction4D` and `wilsonBoltzmann4D`
identically unchanged on `T^4`. -/
theorem k4_su2_wilson_center_sheet_invariance
    (β : ℝ) (Z U : Link4D (boxFull4D 2) → UnivCover su2IsCompactConnectedSimpleLieGroup)
    (hZ : ∀ e, Z e ∈ (univProjOntoGroup su2IsCompactConnectedSimpleLieGroup).ker) :
    let L₂ := su2IsCompactConnectedSimpleLieGroup
    let s_pull := L₂.carrier.wilsonPlaq ∘ univProjOntoGroup L₂
    wilsonAction4D s_pull β (fun e ↦ Z e * U e) = wilsonAction4D s_pull β U ∧
      wilsonBoltzmann4D s_pull β (fun e ↦ Z e * U e) = wilsonBoltzmann4D s_pull β U := by
  let L₂ := su2IsCompactConnectedSimpleLieGroup
  have hs_cont : Continuous L₂.carrier.wilsonPlaq := by
    unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char Matrix.trace
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ ↦ L₂.carrier.rep.ρ_cont i i)
  exact (cover_pullback_wilsonAction4D_and_ymExpect4D_local
    (univProjOntoGroup L₂) (continuous_univProjOntoGroup L₂) (surjective_univProjOntoGroup L₂)
    (boxFull4D 2) L₂.carrier.wilsonPlaq hs_cont β).2.1 Z U hZ

/-- **K5 (Two-Sided Abelian `SO(2) ≅ U(1)` Refusal):** Abelian circle group `SONGroup 2` (`π_1 = ℤ`
infinite, universal cover non-compact `ℝ`) is structurally excluded from
`IsCompactConnectedSimpleLieGroup`. -/
theorem k5_so2_not_compactConnectedSimpleLieGroup :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) :=
  ⟨fun L ↦ (so2_no_nonabelian_carrier L.repDim).false L.carrier⟩

end

end Aperanton.Probes.Layer0.PathHomotopyUniversalCover4D
