/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GlobalAllArityTubePolyBound4D

set_option autoImplicit false

namespace Aperanton.GlobalAllArityTubePolyBound4DProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.GlobalAllArityTubePolyBound4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.LorentzForwardTube4D
open Aperanton.Peristrophe
open Aperanton.LatticeGaugeModel4D
open Aperanton.MellinGap (WordSystem ConeDecay eucl)

theorem gatp_probe_K1 :
    ∀ (β r o : ℕ), ∃ (C_tube : ℝ) (d_c d_g : ℕ), 0 ≤ C_tube ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Gen ι : Type*} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
        {V : (Fin 3 → ℝ) → K →L[ℂ] K} {τ : (Fin 3 → ℝ) → ι → ι} {e : ι}
        (S : WordSystem K Gen ι) (_H : S.TubeHyp ord nu c β V τ e),
        ConeDecay S.T V →
        ∀ {g W : ℝ}, 0 < g → g ≤ 1 → 1 ≤ W →
        ∀ (a : Fin (r + 1) → ι) (ζ : Fin r → ℂ) (w : Fin r → Fin 3 → ℂ),
          ∑ j, ord (a j) = o →
          (∀ j : Fin r, ‖ζ j‖ ≤ W ∧ eucl (fun k ↦ (w j k).im) + g ≤ (ζ j).re) →
          ‖S.cwTube τ r a ζ w‖ ≤
            C_tube * c ^ d_c * W ^ d_g * (g⁻¹) ^ d_g * ∏ j, nu (a j) :=
  fun β r o ↦ norm_cwTube_global_poly_le β r o

theorem gatp_probe_K2
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) :
    HasTubePolyBound m (mcSystemTubeKernel sys hTimeRefl m αs) :=
  mcSystemTubeKernel_hasGlobalTubePolyBound sys hTimeRefl m αs

theorem gatp_probe_K3 :
    let T_exp : (Fin 1 → Fin 4 → ℂ) → ℂ := fun ζ ↦ Complex.exp (-Complex.I * ζ 0 0)
    DifferentiableOn ℂ T_exp (ForwardTubeSet 1) ∧
      HasBoundedImTubePolyBound 1 T_exp ∧
      ¬ HasTubePolyBound 1 T_exp :=
  exp_neg_I_boundedIm_refutes_global_tubePolyBound

theorem gatp_probe_K4
    {M : ℕ} [∀ μ : Fin 4, NeZero (cube4 M μ)] (hM : 2 ≤ M) (p₀ : Plaquette4D (cube4 M)) :
    let T_su2 : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ := fun m _ ↦
      ((ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 M)
        (fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) ^ (m + 1)) : ℝ) : ℂ)
    (∀ m : ℕ, DifferentiableOn ℂ (T_su2 m) (ForwardTubeSet m)) ∧
      (∀ m : ℕ, HasTubePolyBound m (T_su2 m)) ∧
      (∀ ζ : Fin 0 → Fin 4 → ℂ, T_su2 0 ζ = 0) ∧
      (∀ ζ : Fin 1 → Fin 4 → ℂ, T_su2 1 ζ = 1) ∧
      (∀ ζ : Fin 3 → Fin 4 → ℂ, T_su2 3 ζ = 2) :=
  su2_haar_ultralocal_global_tubePolyBound hM p₀

end Aperanton.GlobalAllArityTubePolyBound4DProbe
