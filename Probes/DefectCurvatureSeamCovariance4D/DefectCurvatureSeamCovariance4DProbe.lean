/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DefectCurvatureSeamCovariance4D

/-!
# Probe of `DefectCurvatureSeamCovariance4D`

Instantiates `CSC1`–`CSC4` on `SU2Group` (`su2IsCompactConnectedSimpleLieGroup`), verifies the
unconditional `τ = 0` cut-opened vanishing theorem on `SU(2)`, and proves the concrete constant
plaquette KAT `siteActionCov = 0` on `ymExpect4D`.
-/

set_option autoImplicit false

namespace Aperanton.DefectCurvatureSeamCovariance4DProbe

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.DressedDobrushinColdBase4D
open Aperanton.DefectCurvatureSeamCovariance4D

local notation "s_su2" => su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
local notation "Asu2" => swapDefect4D SU2Group s_su2

/-- P1: `CSC2` local covariance shift identity at `SU(2)`. -/
theorem p1_su2_localCovShift (β : ℝ) (L : ℕ) :
    su2Curvature β L = 16 * (L : ℝ) ^ 4 * localCovShift SU2Group s_su2 β L :=
  defectCurvature_eq_localCovShift su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    β L

/-- P2: `CSC2` paired bulk-minus-antipodal and half-cylinder sub-box decompositions at `SU(2)`. -/
theorem p2_su2_paired_and_subbox (β : ℝ) (L : ℕ) [NeZero L] :
    su2Curvature β L =
      16 * (L : ℝ) ^ 4 *
        ((∑ z : Site4D (boxHalf4D L),
            (siteActionCov SU2Group s_su2 β (boxHalf4D L) 0 z -
              siteActionCov SU2Group s_su2 β (boxFull4D L) 0 (embedSite0 L z))) -
          ∑ z : Site4D (boxHalf4D L),
            siteActionCov SU2Group s_su2 β (boxFull4D L) 0 (embedSite1 L z)) ∧
    su2Curvature β L =
      2 * (actionVariance (G := SU2Group) s_su2 β (boxHalf4D L) -
            ymCov4D SU2Group s_su2 β (boxFull4D L) (halfBlockSum0 L s_su2)
              (halfBlockSum0 L s_su2)) -
        2 * ymCov4D SU2Group s_su2 β (boxFull4D L) (halfBlockSum0 L s_su2)
          (halfBlockSum1 L s_su2) :=
  ⟨defectCurvature_eq_pairedBulk_sub_antipodal
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β L,
    defectCurvature_eq_subboxVar_sub_crossCov
      su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq β L⟩

/-- P3: `CSC3` unconditional cut-opened zero-curvature identity at `SU(2)` for ALL `β ∈ ℝ`. -/
theorem p3_su2_cutOpened_zero (L : ℕ) [NeZero L] (β : ℝ) :
    2 * cutOpenedActionVariance SU2Group L s_su2 β (boxHalf4D L) -
      cutOpenedActionVariance SU2Group L s_su2 β (boxFull4D L) = 0 :=
  cutOpened_defectCurvature_eq_zero SU2Group L
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    (abs_charPlaq_le_dim SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) β

/-- P4: Concrete KAT on `ymExpect4D`: for a constant plaquette weight `fun _ ↦ c`, every
    `siteActionCov` vanishes identically on `SU2Group`. -/
theorem p4_const_plaquette_kat (c β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x y : Site4D N) :
    siteActionCov SU2Group (fun _ : SU2Group ↦ c) β N x y = 0 := by
  have hsite : ∀ (z : Site4D N) (U : Link4D N → SU2Group),
      sitePlaqSum (fun _ : SU2Group ↦ c) z U = 6 * c := by
    intro z U
    unfold sitePlaqSum
    rw [Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    rw [hcard, nsmul_eq_mul]
    norm_num
  have hsite_fn : ∀ z : Site4D N,
      sitePlaqSum (fun _ : SU2Group ↦ c) z = fun _ ↦ 6 * c :=
    fun z ↦ funext (hsite z)
  have hc1 := Aperanton.Peristrophe.ymExpect4D_const (G := SU2Group) (N := N)
    (continuous_const : Continuous fun _ : SU2Group ↦ c) β ((6 * c) * (6 * c))
  have hc2 := Aperanton.Peristrophe.ymExpect4D_const (G := SU2Group) (N := N)
    (continuous_const : Continuous fun _ : SU2Group ↦ c) β (6 * c)
  unfold siteActionCov
  simp_rw [hsite, hsite_fn]
  rw [hc1, hc2]
  ring

/-- P6: `CSC5` `16 L^4`-free vacuum cancellation and spectral Feynman-Hellman slope bound at
    `SU(2)`. -/
theorem p6_su2_spectral_feynman_hellman {β : ℝ} (hβ : 0 < β) {L : ℕ} (hL : 0 < L)
    {ι : Type*} [Fintype ι] {m : ι → ℝ → ℝ} {m' : ι → ℝ}
    (hm : ∀ i : ι, HasDerivAt (m i) (m' i) β)
    (hspec : ∀ᶠ b in nhds β, Asu2 b L = excitedSpectralDefect L m b)
    (hm_pos : ∀ i : ι, 0 < m i β)
    (htrace : (∑ j : ι, Real.exp (-(L : ℝ) * m j β)) ≤ 1 / 2)
    {γ : ℝ} (hγ : 0 ≤ γ) (hbeta : ∀ i : ι, -m' i ≤ γ * m i β) :
    su2Slope β L ≤
      2 * γ * ∑ i : ι, Real.exp (-(L : ℝ) * m i β) *
        Real.log (1 / Real.exp (-(L : ℝ) * m i β)) :=
  defectSlope_le_of_log_gap_beta
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq hβ hL hm hspec hm_pos
    htrace hγ hbeta

/-- P5: `CSC4` `(UNB)` reduction at `SU(2)` from the local covariance shift ratio. -/
theorem p5_su2_unboundedCold {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hc₀ : 2 / (75 * c) < lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup M)
    (hshift : ∀ (k : ℕ) (β : ℝ),
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * M) ≤ β →
      Asu2 β (2 ^ k * M) ≤ 1 / 75 →
      ∀ b ∈ Icc (β - 2 / (75 * c * ((k : ℝ) + 1))) β,
        localCovShift SU2Group s_su2 b (2 ^ k * M) ≤
          (75 * c * ((k : ℝ) + 1)) ^ 2 / (32 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) *
            Asu2 β (2 ^ k * M)) :
    UnboundedCold Asu2 :=
  unboundedCold_of_localCovShift_ratio SU2Group su2IsCompactConnectedSimpleLieGroup hM hc hc₀
    hshift

end Aperanton.DefectCurvatureSeamCovariance4DProbe
