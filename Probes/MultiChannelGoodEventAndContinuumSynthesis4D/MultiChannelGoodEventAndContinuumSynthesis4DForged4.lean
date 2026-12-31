/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D`

Bends the rate-free `SO(4)` cover defect limit `Tendsto (...) atTop (𝓝 0)` in
`buildMCTensorSO4System_from_cover_so4_defect` (`MCGS3b`) on `SU2Group` to
`hrot_bad : Tendsto (...) atTop (𝓝 1)`. A non-vanishing continuum `SO(4)` rotational defect leaves
hypercubic anisotropy uncancelled; Lean must refuse `hrot_bad` with a single type mismatch and zero
metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged4

open Filter Topology Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

noncomputable def forged4_nonzero_so4_defect_limit_in_mcgs3b
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G φ_sc : FullChannelIdx4D → ∀ _k : ℕ, Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hScalar_eq : ∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n)
    (hReal_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0)
    (hPerm_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F)
    (C_chan : FullChannelIdx4D → ℝ)
    (hC_chan_ge_one : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α)
    (p_chan : FullChannelIdx4D → ℕ)
    (hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (β_G k) (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_G k) (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_sc k) (cube4 4) (a_lat k) n (fun i ↦ φ_sc (αs i) k) F.1)
        atTop (𝓝 0))
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_schwinger : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs F =
        ∑ u ∈ (toBasis (αs k)).support,
          ((toBasis (αs k) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k (basisChan u)) F)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_bad : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_sc k) (cube4 4) (a_lat k) n
            (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (β_sc k) (cube4 4) (a_lat k) n
                (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 1)) :
    MCTensorSO4System S S_mix θ_sign :=
  buildMCTensorSO4System_from_cover_so4_defect
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    (fun _ ↦ 4) a_lat β_G β_sc φ_G φ_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hScalar_eq hReal_mix hPerm_mix C_chan hC_chan_ge_one p_chan hShell_growth
    hLat_mix hmixed_diff SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim
    hBasis_scalar secPseudo idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress
    hBasis_stress secCurv equivCurv hBasis_curv toBasis hToBasis_basis hToBasis_theta
    hToBasis_schwinger D_so4 hD_one hD_mul hD_cont hD_scalar hD_pseudo hD_rot01_theta
    hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar hM_pseudo hM_stress hM_curv hM_embedSO4
    hrot_bad

end Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged4
