/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
import Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-!
# Test-Free Off-Diagonal `O(4)` Kernel Regularity, Moving-Octave `iterCoarseSiteCorr` Equivalence,
# and Schedule-General `hUrsell4_lb` Reduction for `CoverSpanningCutSetLayer2AHyp`
# (`Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D`)

Reduces Conjuncts 2 (`hmid_tendsto`), 3 (`hcoarse_af`), and 4 (`hUrsell4_lb`) of
`CoverSpanningCutSetLayer2AHyp` (`J0` in
`Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`) by discharging their
non-dynamical analytical, Fourier-dispersion, Schwartz-regularity, quantifier-order, and
schedule-specialization sub-obligations:

* **`RAUR1` (`latMomComp`, `latLapSymbol4D`,
  `lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff`):**
  Proves exact fourth-order `O(4)` isotropy of the 4D hypercubic Laplacian symbol
  `latLapSymbol4D a p = ∑ μ, (2 * sin(a * p_μ / 2) / a)²`:
  `0 ≤ |p|² - latLapSymbol4D a p ≤ (a² / 12) * |p|⁴` for all `a > 0, p`, and uniformly
  across all nonzero `p` in the Brillouin zone `∀ μ, |a * p μ| ≤ π`,
  `(4 / π²) * |p|² ≤ latLapSymbol4D a p` and
  `0 ≤ 1 / latLapSymbol4D a p - 1 / |p|² ≤ (π² / 48) * a²`.
* **`RAUR2` (`offDiagOpenShell4D`, `isOffDiagWithSep_pos_and_zero_trivial`,
  `schwartzO4N_mul_o4Kernel_contDiff2_and_fderiv2_le`, `TestFreeOffDiagMidpointHyp`,
  `hmid_tendsto_of_testFree_shellC2_kernel`,
  `testFree_shellC2_kernel_implies_o4Haar_and_hrot`,
  `invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell`):**
  Eliminates the test function `F_s : OffDiagSchwartzSubmodule k`, the rotation
  `Q : Matrix.orthogonalGroup (Fin 4) ℝ`, global `ContDiff ℝ 2`, and the rotated second
  Fréchet-derivative norm bound from `hmid_tendsto` (`Wall 2A.2`), reducing Conjunct 2 of
  `CoverSpanningCutSetLayer2AHyp` (and `o4HaarIsoSchwinger` / `hrot` via `UCSB1`) to `F_s`-free
  discrete midpoint convergence against an `O(4)`-invariant kernel `K_iso m` that is `C²` on
  `offDiagOpenShell4D k (δ / 2)`.
* **`RAUR3` (`iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves`,
  `hcoarse_af_iff_bare_hLat_af`, `MovingOctaveCoarseAFHyp`,
  `hcoarse_af_of_moving_octave`, `moving_octave_subgrid_af_implies_hcoarse_af`):**
  Proves unconditional `ymExpect4D` pushforward equality `iterCoarseSiteCorr = siteCorr` across
  all coarse octaves `s₁ ≤ m` and stapled profiles `aSeq`, deduces exact logical equivalence
  between the outer-`(aSeq, s₁)` `hcoarse_af` conjunct of `CoverSpanningCutSetLayer2AHyp` and
  bare `hLat_af`, and proves that an `r`-dependent moving-octave coarse bound `s₁(r)` with
  `twoLoopSpacing ℓ_conf M₁ s₁(r) ≤ 2^{-q_uv} * r` (`QUAF3`) implies `hcoarse_af`.
* **`RAUR4` (`FaithfulUVBoxCumulant4Hyp`, `faithful_cover_hUrsell4_lb_of_uv_pointwise_box`,
  `coverSpanningCutSetLayer2AHyp_of_reduced_walls`,
  `coverSpanningCutSetLayer2AHyp_of_coldPairs_and_reduced_walls`):**
  Proves schedule-general `hUrsell4_lb` directly on `(G_sc, L_sc, F_sc)` for arbitrary
  `β_sc : ℕ → ℝ` without an auxiliary quotient group, and assembles
  `CoverSpanningCutSetLayer2AHyp` (`J0`) and `CoverSubExpMGFLayer2AHyp` (`J1`) from the reduced
  hypotheses.
* **`RAUR5` (`su2_ymExpect4D_finiteRung_invariance_and_foils`):**
  Unconditional `ymExpect4D` finite-rung `SignedPerm4`, `k = 0, 1`, and `iterCoarseSiteCorr`
  identities on `SUNGroup 2`, exact `SU(2)` constants `cAFCube 2 4 3 = 9 / 7744` and
  `cAFCubeUrsell4Const 2 4 3 = 81 / 239878144`, plus two-sided foils (`SignedPerm4` taxicab
  kernel breaking `(3/5, 4/5)` rotation and `δ = r` coincidence refuting `4 * δ ≤ r` removal).

## Classical Attribution (`W = 0`)

Trigonometric Brillouin-zone Green-function bounds, Leibniz differentiation on compactly
supported off-diagonal shells, Fubini pushforward identities on product Haar measures, and
1-loop `SU(N)` asymptotic-freedom constants carry `W = 0`. Zero proof holes, zero custom axioms,
zero kernel-bypass evaluators.

## What this file does not prove

* `hmid_tendsto_of_testFree_shellC2_kernel` and `testFree_shellC2_kernel_implies_o4Haar_and_hrot`
  take `TestFreeOffDiagMidpointHyp` (and `hoff_shell` in the latter) as explicit hypotheses; they
  do not prove `TestFreeOffDiagMidpointHyp` unconditionally from `ymExpect4D`.
* `hcoarse_af_of_moving_octave` and `moving_octave_subgrid_af_implies_hcoarse_af` take
  `MovingOctaveCoarseAFHyp` (or subgrid coarse AF at `a_{s₁(r)} ≤ 2^{-q_uv} * r`) as an explicit
  hypothesis; they do not prove `MovingOctaveCoarseAFHyp` or bare `hLat_af` unconditionally.
* `faithful_cover_hUrsell4_lb_of_uv_pointwise_box` takes `FaithfulUVBoxCumulant4Hyp` (pointwise
  four-site connected cumulant approximation to `ymFreeUrsell4` on `uvPlanarSquareQuadruple4D`)
  as an explicit hypothesis; it does not prove `hUrsell4_lb` unconditionally.
* `coverSpanningCutSetLayer2AHyp_of_reduced_walls` and
  `coverSpanningCutSetLayer2AHyp_of_coldPairs_and_reduced_walls` additionally take the
  spanning-cut-set MGF hypothesis (`hmgf`, or `ColdPairSpanningCutSetMGFHyp` plus eventual coldness
  `hcold`) as explicit hypotheses; `(UNB)` is not proved, `hoffB` is not proved, `hseq` and `hmgf`
  are not proved, and the four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D

noncomputable section

/-! ## Section 1 (`RAUR1`): Lattice Fourier Dispersion `O(4)` Isotropy & Brillouin Green Bound -/

/-- Lattice forward-difference momentum component `d_μ(p) = 2 * sin(a * p_μ / 2) / a`. -/
def latMomComp (a p_μ : ℝ) : ℝ :=
  2 * Real.sin (a * p_μ / 2) / a

/-- 4D hypercubic Laplacian symbol `∑_{μ=0}^3 (2 * sin(a * p_μ / 2) / a)²`. -/
def latLapSymbol4D (a : ℝ) (p : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, (latMomComp a (p μ)) ^ 2

private lemma cos_taylor_quartic_upper (t : ℝ) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 by
    by_cases ht : 0 ≤ t
    · exact hnonneg t ht
    · have hnt : 0 ≤ -t := by linarith
      have h := hnonneg (-t) hnt
      rw [Real.cos_neg] at h
      linarith [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring]
  intro u hu
  have h1 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ x - Real.sin x := by
    have hmono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (fun x _ ↦ ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).hasDerivWithinAt)
        (fun x _ ↦ by linarith [Real.cos_le_one x])
    intro x hx
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only at h0
    linarith [Real.sin_zero]
  have h2 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun z : ℝ ↦ Real.cos z - (1 - z ^ 2 / 2)) (x - Real.sin x) x := by
      intro x
      have hd_p : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / 2) (-x) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by push_cast; ring)
      exact ((Real.hasDerivAt_cos x).sub hd_p).congr_deriv (by ring)
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.cos z - (1 - z ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (Real.continuous_cos.sub (continuous_const.sub
          ((continuous_pow 2).div_const 2))).continuousOn
        (fun x _ ↦ (hderiv x).hasDerivWithinAt)
        (fun x hx ↦ h1 x (interior_subset hx))
    intro x hx
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only at h0
    linarith [Real.cos_zero]
  have h3 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ Real.sin x - (x - x ^ 3 / 6) := by
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun z : ℝ ↦ Real.sin z - (z - z ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x := by
      intro x
      have hd_p : HasDerivAt (fun z : ℝ ↦ z - z ^ 3 / 6) (1 - x ^ 2 / 2) x :=
        ((hasDerivAt_id x).sub
          ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by push_cast; ring)
      exact (Real.hasDerivAt_sin x).sub hd_p
    have hmono : MonotoneOn (fun z : ℝ ↦ Real.sin z - (z - z ^ 3 / 6)) (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (Real.continuous_sin.sub (continuous_id.sub
          ((continuous_pow 3).div_const 6))).continuousOn
        (fun x _ ↦ (hderiv x).hasDerivWithinAt)
        (fun x hx ↦ h2 x (interior_subset hx))
    intro x hx
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only at h0
    linarith [Real.sin_zero]
  have hderiv4 : ∀ x : ℝ,
      HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
        (Real.sin x - (x - x ^ 3 / 6)) x := by
    intro x
    have hd_p : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2 / 2 + z ^ 4 / 24)
        (-(x - x ^ 3 / 6)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by push_cast; ring)
    exact (hd_p.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono4 : MonotoneOn
      (fun z : ℝ ↦ (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      (fun x _ ↦ (hderiv4 x).hasDerivWithinAt)
      (fun x hx ↦ h3 x (interior_subset hx))
  have h0 := hmono4 (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only at h0
  linarith [Real.cos_zero]

/-- **`RAUR1` (`lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff`):**
    Exact `O(4)` isotropy and Brillouin-zone Green-function sandwich for `latLapSymbol4D`:
    1. One-dimensional dispersion: `0 ≤ t² - 4 * sin(t / 2)² ≤ t⁴ / 12` for all `t ∈ ℝ`;
    2. 4D Laplacian symbol (`a > 0`):
       `0 ≤ euclidNormSq4 p - latLapSymbol4D a p ≤ (a² / 12) * (euclidNormSq4 p)²`;
    3. Brillouin-zone Green-symbol error (`∀ μ, |a * p μ| ≤ π`, `0 < euclidNormSq4 p`):
       `(4 / π²) * euclidNormSq4 p ≤ latLapSymbol4D a p` and
       `0 ≤ 1 / latLapSymbol4D a p - 1 / euclidNormSq4 p ≤ (π² / 48) * a²`. -/
theorem lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff :
    (∀ t : ℝ,
      0 ≤ t ^ 2 - 4 * (Real.sin (t / 2)) ^ 2 ∧
      t ^ 2 - 4 * (Real.sin (t / 2)) ^ 2 ≤ t ^ 4 / 12) ∧
    (∀ {a : ℝ}, 0 < a → ∀ p : Spacetime4,
      0 ≤ euclidNormSq4 p - latLapSymbol4D a p ∧
      euclidNormSq4 p - latLapSymbol4D a p ≤ (a ^ 2 / 12) * (euclidNormSq4 p) ^ 2) ∧
    (∀ {a : ℝ}, 0 < a → ∀ {p : Spacetime4},
      (∀ μ : Fin 4, |a * p μ| ≤ Real.pi) → 0 < euclidNormSq4 p →
      (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ latLapSymbol4D a p ∧
      0 ≤ 1 / latLapSymbol4D a p - 1 / euclidNormSq4 p ∧
      1 / latLapSymbol4D a p - 1 / euclidNormSq4 p ≤ (Real.pi ^ 2 / 48) * a ^ 2) := by
  have h1d : ∀ t : ℝ,
      0 ≤ t ^ 2 - 4 * (Real.sin (t / 2)) ^ 2 ∧
      t ^ 2 - 4 * (Real.sin (t / 2)) ^ 2 ≤ t ^ 4 / 12 := by
    intro t
    have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hcos_id : 4 * (Real.sin (t / 2)) ^ 2 = 2 * (1 - Real.cos t) := by
      have hc2 : Real.cos t = Real.cos (2 * (t / 2)) := by congr 1; ring
      rw [hc2, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    refine ⟨by linarith, ?_⟩
    have hct := cos_taylor_quartic_upper t
    linarith
  have h4d : ∀ {a : ℝ}, 0 < a → ∀ p : Spacetime4,
      0 ≤ euclidNormSq4 p - latLapSymbol4D a p ∧
      euclidNormSq4 p - latLapSymbol4D a p ≤ (a ^ 2 / 12) * (euclidNormSq4 p) ^ 2 := by
    intro a ha p
    have ha_ne : a ≠ 0 := ha.ne'
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
    have hcomp : ∀ μ : Fin 4,
        0 ≤ (p μ) ^ 2 - (latMomComp a (p μ)) ^ 2 ∧
        (p μ) ^ 2 - (latMomComp a (p μ)) ^ 2 ≤ (a ^ 2 / 12) * (p μ) ^ 4 := by
      intro μ
      obtain ⟨hlo, hhi⟩ := h1d (a * p μ)
      have hid : (p μ) ^ 2 - (latMomComp a (p μ)) ^ 2 =
          ((a * p μ) ^ 2 - 4 * (Real.sin (a * p μ / 2)) ^ 2) / a ^ 2 := by
        unfold latMomComp
        field_simp [ha_ne]
        ring
      rw [hid]
      refine ⟨div_nonneg hlo ha2_pos.le, ?_⟩
      calc ((a * p μ) ^ 2 - 4 * (Real.sin (a * p μ / 2)) ^ 2) / a ^ 2
          ≤ ((a * p μ) ^ 4 / 12) / a ^ 2 := div_le_div_of_nonneg_right hhi ha2_pos.le
        _ = (a ^ 2 / 12) * (p μ) ^ 4 := by field_simp [ha_ne]
    have hdiff_sum : euclidNormSq4 p - latLapSymbol4D a p =
        ∑ μ : Fin 4, ((p μ) ^ 2 - (latMomComp a (p μ)) ^ 2) := by
      unfold euclidNormSq4 latLapSymbol4D
      rw [Finset.sum_sub_distrib]
    rw [hdiff_sum]
    refine ⟨Finset.sum_nonneg fun μ _ ↦ (hcomp μ).1, ?_⟩
    calc ∑ μ : Fin 4, ((p μ) ^ 2 - (latMomComp a (p μ)) ^ 2)
        ≤ ∑ μ : Fin 4, (a ^ 2 / 12) * (p μ) ^ 4 :=
          Finset.sum_le_sum fun μ _ ↦ (hcomp μ).2
      _ = (a ^ 2 / 12) * ∑ μ : Fin 4, (p μ) ^ 4 := (Finset.mul_sum _ _ _).symm
      _ ≤ (a ^ 2 / 12) * (euclidNormSq4 p) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold euclidNormSq4
          simp only [Fin.sum_univ_four]
          nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  refine ⟨h1d, h4d, fun {a} ha {p} hbrill hp_pos ↦ ?_⟩
  have ha_ne : a ≠ 0 := ha.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hjordan : ∀ μ : Fin 4,
      (4 / Real.pi ^ 2) * (p μ) ^ 2 ≤ (latMomComp a (p μ)) ^ 2 := by
    intro μ
    set θ := |a * p μ| / 2
    have hθ0 : 0 ≤ θ := by positivity
    have hθ_pi2 : θ ≤ Real.pi / 2 := by
      dsimp only [θ]
      linarith [hbrill μ]
    have hsin_θ : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθ_pi2
    have hsin_sq_eq : (Real.sin θ) ^ 2 = (Real.sin (a * p μ / 2)) ^ 2 := by
      dsimp only [θ]
      by_cases hnn : 0 ≤ a * p μ
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg (not_le.mp hnn)]
        have hrew : -(a * p μ) / 2 = -(a * p μ / 2) := by ring
        rw [hrew, Real.sin_neg]
        ring
    have hsq_θ : (2 / Real.pi * θ) ^ 2 ≤ (Real.sin (a * p μ / 2)) ^ 2 := by
      rw [← hsin_sq_eq]
      exact pow_le_pow_left₀ (by positivity) hsin_θ 2
    have hlhs_θ : (2 / Real.pi * θ) ^ 2 = a ^ 2 / Real.pi ^ 2 * (p μ) ^ 2 := by
      dsimp only [θ]
      have habs_sq : |a * p μ| ^ 2 = a ^ 2 * (p μ) ^ 2 := by
        rw [sq_abs]
        ring
      calc (2 / Real.pi * (|a * p μ| / 2)) ^ 2
          = |a * p μ| ^ 2 / Real.pi ^ 2 := by field_simp [hpi_pos.ne']
        _ = a ^ 2 / Real.pi ^ 2 * (p μ) ^ 2 := by rw [habs_sq]; ring
    rw [hlhs_θ] at hsq_θ
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq_θ (by norm_num : (0 : ℝ) ≤ 4)) (sq_pos_of_pos ha).le
    unfold latMomComp
    calc (4 / Real.pi ^ 2) * (p μ) ^ 2
        = 4 * (a ^ 2 / Real.pi ^ 2 * (p μ) ^ 2) / a ^ 2 := by
            field_simp [ha_ne, hpi_pos.ne']
      _ ≤ 4 * (Real.sin (a * p μ / 2)) ^ 2 / a ^ 2 := hmul
      _ = (2 * Real.sin (a * p μ / 2) / a) ^ 2 := by field_simp [ha_ne]; ring
  have hlap_lb : (4 / Real.pi ^ 2) * euclidNormSq4 p ≤ latLapSymbol4D a p := by
    unfold euclidNormSq4 latLapSymbol4D
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun μ _ ↦ hjordan μ
  have hlap_pos : 0 < latLapSymbol4D a p :=
    lt_of_lt_of_le (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hpi_pos)) hp_pos) hlap_lb
  obtain ⟨hdiff_nn, hdiff_hi⟩ := h4d ha p
  have hgreen_eq : 1 / latLapSymbol4D a p - 1 / euclidNormSq4 p =
      (euclidNormSq4 p - latLapSymbol4D a p) / (latLapSymbol4D a p * euclidNormSq4 p) := by
    field_simp [hlap_pos.ne', hp_pos.ne']
  rw [hgreen_eq]
  refine ⟨hlap_lb, div_nonneg hdiff_nn (mul_pos hlap_pos hp_pos).le, ?_⟩
  have hden_lb : (4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2 ≤
      latLapSymbol4D a p * euclidNormSq4 p := by
    have hm := mul_le_mul_of_nonneg_right hlap_lb hp_pos.le
    convert hm using 1
    ring
  calc (euclidNormSq4 p - latLapSymbol4D a p) / (latLapSymbol4D a p * euclidNormSq4 p)
      ≤ ((a ^ 2 / 12) * (euclidNormSq4 p) ^ 2) /
          ((4 / Real.pi ^ 2) * (euclidNormSq4 p) ^ 2) :=
        div_le_div₀ (by positivity) hdiff_hi
          (mul_pos (div_pos (by norm_num) (sq_pos_of_pos hpi_pos)) (sq_pos_of_pos hp_pos))
          hden_lb
    _ = (Real.pi ^ 2 / 48) * a ^ 2 := by
        field_simp [hpi_pos.ne', hp_pos.ne']
        ring

/-! ## Section 2 (`RAUR2`): Test-Free Off-Diagonal `C²` Kernel Reduction of `hmid_tendsto` -/

/-- Open off-diagonal shell `{x : SpacetimeN n | ∀ i ≠ j, δ² < euclidNormSq4 (x i - x j)}`. -/
def offDiagOpenShell4D (n : ℕ) (δ : ℝ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∀ i j : Fin n, i ≠ j → δ ^ 2 < euclidNormSq4 (x i - x j)}

theorem isOpen_offDiagOpenShell4D (n : ℕ) (δ : ℝ) : IsOpen (offDiagOpenShell4D n δ) := by
  have heq : offDiagOpenShell4D n δ =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
        {x : SpacetimeN n | δ ^ 2 < euclidNormSq4 (x i - x j)} := by
    ext x
    simp [offDiagOpenShell4D]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt continuous_const
    (continuous_euclidNormSq4.comp ((continuous_apply i).sub (continuous_apply j)))

theorem offDiagShell4D_subset_offDiagOpenShell4D_half (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    offDiagShell4D n δ ⊆ offDiagOpenShell4D n (δ / 2) := by
  intro x hx i j hij
  have hlt : (δ / 2) ^ 2 < δ ^ 2 := by nlinarith
  exact lt_of_lt_of_le hlt (hx i j hij)

/-- **`RAUR2a` (`isOffDiagWithSep_pos_and_zero_trivial`):**
    Confirms the `F_s = 0` binder audit of `IsOffDiagWithSep`:
    1. `IsOffDiagWithSep k δ R_s F` unconditionally forces `0 < δ ∧ 0 < R_s` even at `F = 0`;
    2. At `F_s = 0`, for ANY function `K : SpacetimeN k → ℝ` and ANY `Q : O(4)`, the product
       `x ↦ schwartzO4N k Q⁻¹ (0 : OffDiagSchwartzSubmodule k).1 x * (K x : ℂ)` vanishes,
       hence is `ContDiff ℝ 2` with vanishing second Fréchet derivative (`C_reg = 0`). -/
theorem isOffDiagWithSep_pos_and_zero_trivial (k : ℕ) {δ R_s : ℝ}
    {F : SchwartzMap (SpacetimeN k) ℂ} (hsep : IsOffDiagWithSep k δ R_s F)
    (K : SpacetimeN k → ℝ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    0 < δ ∧ 0 < R_s ∧
    ContDiff ℝ (2 : ℕ)
      (fun x : SpacetimeN k ↦
        schwartzO4N k Q⁻¹ (0 : OffDiagSchwartzSubmodule k).1 x * ((K x : ℝ) : ℂ)) ∧
    ∀ x : SpacetimeN k,
      ‖fderiv ℝ (fderiv ℝ
        (fun z : SpacetimeN k ↦
          schwartzO4N k Q⁻¹ (0 : OffDiagSchwartzSubmodule k).1 z *
            ((K z : ℝ) : ℂ))) x‖ = 0 := by
  have hzero_fn :
      (fun z : SpacetimeN k ↦
        schwartzO4N k Q⁻¹ (0 : OffDiagSchwartzSubmodule k).1 z * ((K z : ℝ) : ℂ)) =
      fun _ ↦ (0 : ℂ) := by
    funext z
    change (schwartzO4N k Q⁻¹ (0 : SchwartzMap (SpacetimeN k) ℂ)) z * ((K z : ℝ) : ℂ) = 0
    rw [map_zero]
    simp
  refine ⟨hsep.1, hsep.2.1, ?_, fun x ↦ ?_⟩
  · rw [hzero_fn]
    exact contDiff_const
  · rw [hzero_fn]
    have hf1 : fderiv ℝ (fun _ : SpacetimeN k ↦ (0 : ℂ)) =
        fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℂ) := by
      funext w
      exact fderiv_const_apply (0 : ℂ)
    rw [hf1, fderiv_const_apply, norm_zero]

private lemma o4LinearCLM_norm_le_two_raur (k : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ L_Q : SpacetimeN k →L[ℝ] SpacetimeN k,
      (∀ x : SpacetimeN k, L_Q x = o4EquivN k Q x) ∧ ‖L_Q‖ ≤ 2 := by
  let L_lin : SpacetimeN k →ₗ[ℝ] SpacetimeN k :=
    { toFun := o4EquivN k Q
      map_add' := fun x y ↦ by
        funext i μ
        change (Q.1.mulVec (x i + y i)) μ = (Q.1.mulVec (x i)) μ + (Q.1.mulVec (y i)) μ
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        funext i μ
        change (Q.1.mulVec (c • x i)) μ = c * (Q.1.mulVec (x i)) μ
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hbound : ∀ x : SpacetimeN k, ‖L_lin x‖ ≤ 2 * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro i
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg x))]
    intro μ
    rw [Real.norm_eq_abs]
    have hxi_sq : ∀ ν : Fin 4, (x i ν) ^ 2 ≤ ‖x‖ ^ 2 := fun ν ↦ by
      have h1 : |x i ν| ≤ ‖x‖ := by
        have ha : ‖x i ν‖ ≤ ‖x i‖ := norm_le_pi_norm (x i) ν
        have hb : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at ha
        exact ha.trans hb
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hns : euclidNormSq4 (o4EquivN k Q x i) ≤ (2 * ‖x‖) ^ 2 := by
      change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ (2 * ‖x‖) ^ 2
      rw [euclidNormSq4_o4Equiv4, euclidNormSq4_eq]
      nlinarith [hxi_sq 0, hxi_sq 1, hxi_sq 2, hxi_sq 3]
    have hμ_sq : (o4EquivN k Q x i μ) ^ 2 ≤ (2 * ‖x‖) ^ 2 :=
      (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (o4EquivN k Q x i ν))
        (Finset.mem_univ μ)).trans hns
    exact abs_le.mpr (abs_le_of_sq_le_sq' hμ_sq (mul_nonneg zero_le_two (norm_nonneg x)))
  exact ⟨L_lin.mkContinuous 2 hbound, fun _ ↦ rfl,
    LinearMap.mkContinuous_norm_le L_lin zero_le_two hbound⟩

/-- **`RAUR2b` (`schwartzO4N_mul_o4Kernel_contDiff2_and_fderiv2_le`):**
    **Test-Function & `O(4)` Decoupling Lemma for `hmid_tendsto`:**
    Given any `F_s : OffDiagSchwartzSubmodule k` satisfying `IsOffDiagWithSep k δ R_s F_s.1`,
    there exists a constant `C_F ≥ 0` depending **only** on `(F_s, δ, R_s)` such that for EVERY
    `O(4)`-invariant kernel `K : SpacetimeN k → ℝ` that is `ContDiffAt ℝ 2` on
    `offDiagOpenShell4D k (δ / 2)` and satisfies
    `|K y|, ‖fderiv ℝ K y‖, ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ B_K` (`0 ≤ B_K`) on
    `{y ∈ offDiagShell4D k δ | ∀ i, euclidNormSq4 (y i) ≤ R_s ^ 2}`, and for EVERY
    `Q : Matrix.orthogonalGroup (Fin 4) ℝ`:
    1. `x ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K x : ℝ) : ℂ)` is globally `ContDiff ℝ 2`;
    2. `‖fderiv ℝ (fderiv ℝ (fun z ↦ schwartzO4N k Q⁻¹ F_s.1 z * (K z : ℂ))) x‖ ≤
        C_F * B_K`. -/
theorem schwartzO4N_mul_o4Kernel_contDiff2_and_fderiv2_le {k : ℕ} {δ R_s : ℝ}
    (F_s : OffDiagSchwartzSubmodule k) (hsep : IsOffDiagWithSep k δ R_s F_s.1) :
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      ∀ (K : SpacetimeN k → ℝ) {B_K : ℝ}, 0 ≤ B_K →
        (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K (o4EquivN k Q x) = K x) →
        (∀ y ∈ offDiagOpenShell4D k (δ / 2), ContDiffAt ℝ (2 : ℕ) K y) →
        (∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R_s ^ 2) →
          |K y| ≤ B_K ∧ ‖fderiv ℝ K y‖ ≤ B_K ∧
            ‖fderiv ℝ (fderiv ℝ K) y‖ ≤ B_K) →
        ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K x : ℝ) : ℂ)) ∧
          ∀ x : SpacetimeN k,
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K z : ℝ) : ℂ))) x‖ ≤
              C_F * B_K := by
  have hδ_pos : 0 < δ := hsep.1
  have hRs_pos : 0 < R_s := hsep.2.1
  set F_fn : SpacetimeN k → ℂ := fun x ↦ F_s.1 x
  have hF_cd2 : ContDiff ℝ (2 : ℕ) F_fn :=
    F_s.1.smooth'.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF_d1_cd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ F_fn) :=
    hF_cd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  have hφ_cont : Continuous (fun x : SpacetimeN k ↦
      max ‖F_fn x‖ (max ‖fderiv ℝ F_fn x‖ ‖fderiv ℝ (fderiv ℝ F_fn) x‖)) :=
    hF_cd2.continuous.norm.max
      ((hF_cd2.continuous_fderiv two_ne_zero).norm.max
        (hF_d1_cd1.continuous_fderiv one_ne_zero).norm)
  obtain ⟨M_F₀, hMF₀⟩ :=
    (isCompact_closedBall (0 : SpacetimeN k) (R_s + 1)).exists_bound_of_continuousOn
      hφ_cont.continuousOn
  set M_F : ℝ := max M_F₀ 0
  have hMF_nn : 0 ≤ M_F := le_max_right M_F₀ 0
  let S_supp : Set (SpacetimeN k) :=
    offDiagShell4D k δ ∩ {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2}
  have hS_closed : IsClosed S_supp := by
    refine (isClosed_offDiagShell4D k δ).inter ?_
    have heq : {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2} =
        ⋂ i : Fin k, {x : SpacetimeN k | euclidNormSq4 (x i) ≤ R_s ^ 2} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_euclidNormSq4.comp (continuous_apply i)) continuous_const
  have hS_ball : ∀ y ∈ S_supp, y ∈ Metric.closedBall (0 : SpacetimeN k) (R_s + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle_R : ‖y‖ ≤ R_s := by
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro i
      rw [pi_norm_le_iff_of_nonneg hRs_pos.le]
      intro μ
      rw [Real.norm_eq_abs]
      have hμ : (y i μ) ^ 2 ≤ R_s ^ 2 :=
        (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (y i ν)) (Finset.mem_univ μ)).trans (hy.2 i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hRs_pos.le)
    linarith
  have hF_on_S : ∀ y ∈ S_supp,
      ‖F_fn y‖ ≤ M_F ∧ ‖fderiv ℝ F_fn y‖ ≤ M_F ∧
        ‖fderiv ℝ (fderiv ℝ F_fn) y‖ ≤ M_F := by
    intro y hy
    have hb := hMF₀ y (hS_ball y hy)
    have hnn : 0 ≤
        max ‖F_fn y‖ (max ‖fderiv ℝ F_fn y‖ ‖fderiv ℝ (fderiv ℝ F_fn) y‖) :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    rw [Real.norm_of_nonneg hnn] at hb
    have hm :
        max ‖F_fn y‖ (max ‖fderiv ℝ F_fn y‖
          ‖fderiv ℝ (fderiv ℝ F_fn) y‖) ≤ M_F :=
      hb.trans (le_max_left M_F₀ 0)
    exact ⟨(le_max_left _ _).trans hm,
      (le_max_left _ _).trans ((le_max_right _ _).trans hm),
      (le_max_right _ _).trans ((le_max_right _ _).trans hm)⟩
  have hF_zero_out : ∀ z : SpacetimeN k, z ∉ S_supp → F_fn z = 0 := by
    intro z hz
    by_contra hne
    have hs := hsep.2.2 z hne
    exact hz ⟨hs.2, hs.1⟩
  refine ⟨16 * M_F, by positivity, fun K {B_K} hBK_nn hK_inv hK_cd2 hK_bd Q ↦ ?_⟩
  let P : SpacetimeN k → ℂ := fun z ↦ K z • F_fn z
  have hP_eq_mul : ∀ z : SpacetimeN k, P z = F_fn z * ((K z : ℝ) : ℂ) := fun z ↦ by
    dsimp only [P]
    rw [Complex.real_smul, mul_comm]
  set U := offDiagOpenShell4D k (δ / 2)
  have hU_open : IsOpen U := isOpen_offDiagOpenShell4D k (δ / 2)
  have hS_sub_U : S_supp ⊆ U :=
    fun z hz ↦ offDiagShell4D_subset_offDiagOpenShell4D_half k hδ_pos hz.1
  have hP_cd2 : ContDiff ℝ (2 : ℕ) P := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · exact (hK_cd2 y hyU).smul hF_cd2.contDiffAt
    · have hyS : y ∉ S_supp := fun hS ↦ hyU (hS_sub_U hS)
      have hev : P =ᶠ[𝓝 y] (fun _ ↦ (0 : ℂ)) := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hyS] with z hz
        dsimp only [P]
        rw [hF_zero_out z hz, smul_zero]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  have hP_d1_cd1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ P) :=
    hP_cd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))
  have hP_d2_bd : ∀ y : SpacetimeN k, ‖fderiv ℝ (fderiv ℝ P) y‖ ≤ 4 * M_F * B_K := by
    intro y
    by_cases hyS : y ∈ S_supp
    · have hyU : y ∈ U := hS_sub_U hyS
      obtain ⟨hF0_le, hF1_le, hF2_le⟩ := hF_on_S y hyS
      obtain ⟨hK0_le, hK1_le, hK2_le⟩ := hK_bd y hyS.1 hyS.2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      let ev_v : (SpacetimeN k →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
      let ev_vR : (SpacetimeN k →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hdPv_lhs : HasFDerivAt (fun z ↦ ev_v (fderiv ℝ P z))
          (ev_v.comp (fderiv ℝ (fderiv ℝ P) y)) y :=
        ev_v.hasFDerivAt.comp y (hP_d1_cd1.differentiable one_ne_zero y).hasFDerivAt
      have hev_dPv : (fun z ↦ ev_v (fderiv ℝ P z)) =ᶠ[𝓝 y]
          (fun z ↦ K z • ev_v (fderiv ℝ F_fn z) + ev_vR (fderiv ℝ K z) • F_fn z) := by
        filter_upwards [hU_open.mem_nhds hyU] with z hzU
        have hKz : HasFDerivAt K (fderiv ℝ K z) z :=
          ((hK_cd2 z hzU).differentiableAt two_ne_zero).hasFDerivAt
        have hFz : HasFDerivAt F_fn (fderiv ℝ F_fn z) z :=
          (hF_cd2.differentiable two_ne_zero z).hasFDerivAt
        have hPz : fderiv ℝ P z =
            K z • fderiv ℝ F_fn z + (fderiv ℝ K z).smulRight (F_fn z) :=
          (hKz.smul hFz).fderiv
        change (fderiv ℝ P z) v = _
        rw [hPz]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
          ev_v, ev_vR, ContinuousLinearMap.apply_apply]
      have hK_d1_diff : DifferentiableAt ℝ (fderiv ℝ K) y :=
        ((hK_cd2 y hyU).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).differentiableAt one_ne_zero
      have hKy : HasFDerivAt K (fderiv ℝ K y) y :=
        ((hK_cd2 y hyU).differentiableAt two_ne_zero).hasFDerivAt
      have hFy : HasFDerivAt F_fn (fderiv ℝ F_fn y) y :=
        (hF_cd2.differentiable two_ne_zero y).hasFDerivAt
      have hFvy : HasFDerivAt (fun z ↦ ev_v (fderiv ℝ F_fn z))
          (ev_v.comp (fderiv ℝ (fderiv ℝ F_fn) y)) y :=
        ev_v.hasFDerivAt.comp y (hF_d1_cd1.differentiable one_ne_zero y).hasFDerivAt
      have hKvy : HasFDerivAt (fun z ↦ ev_vR (fderiv ℝ K z))
          (ev_vR.comp (fderiv ℝ (fderiv ℝ K) y)) y :=
        ev_vR.hasFDerivAt.comp y hK_d1_diff.hasFDerivAt
      have hdPv_rhs := (hKy.smul hFvy).add (hKvy.smul hFy)
      have hdPv_eq := hdPv_lhs.unique (hdPv_rhs.congr_of_eventuallyEq hev_dPv)
      have happ_u := congrArg (fun L : SpacetimeN k →L[ℝ] ℂ ↦ L u) hdPv_eq
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ev_v, ev_vR,
        ContinuousLinearMap.apply_apply] at happ_u
      change ‖fderiv ℝ (fderiv ℝ P) y u v‖ ≤ 4 * M_F * B_K * ‖u‖ * ‖v‖
      rw [happ_u]
      have t1 :
          ‖K y • fderiv ℝ (fderiv ℝ F_fn) y u v‖ ≤ M_F * B_K * ‖u‖ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hd2 : ‖fderiv ℝ (fderiv ℝ F_fn) y u v‖ ≤ M_F * ‖u‖ * ‖v‖ := by
          calc ‖fderiv ℝ (fderiv ℝ F_fn) y u v‖
              ≤ ‖fderiv ℝ (fderiv ℝ F_fn) y u‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ v
            _ ≤ (‖fderiv ℝ (fderiv ℝ F_fn) y‖ * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v)
            _ ≤ (M_F * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hF2_le (norm_nonneg u)) (norm_nonneg v)
            _ = M_F * ‖u‖ * ‖v‖ := by ring
        calc |K y| * ‖fderiv ℝ (fderiv ℝ F_fn) y u v‖
            ≤ B_K * (M_F * ‖u‖ * ‖v‖) :=
              mul_le_mul hK0_le hd2 (norm_nonneg _) hBK_nn
          _ = M_F * B_K * ‖u‖ * ‖v‖ := by ring
      have t2 :
          ‖(fderiv ℝ K y u) • (fderiv ℝ F_fn y v)‖ ≤ M_F * B_K * ‖u‖ * ‖v‖ := by
        rw [norm_smul]
        have ha : ‖fderiv ℝ K y u‖ ≤ B_K * ‖u‖ :=
          (ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg u))
        have hb : ‖fderiv ℝ F_fn y v‖ ≤ M_F * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hF1_le (norm_nonneg v))
        calc ‖fderiv ℝ K y u‖ * ‖fderiv ℝ F_fn y v‖
            ≤ (B_K * ‖u‖) * (M_F * ‖v‖) :=
              mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hBK_nn (norm_nonneg u))
          _ = M_F * B_K * ‖u‖ * ‖v‖ := by ring
      have t3 :
          ‖(fderiv ℝ K y v) • (fderiv ℝ F_fn y u)‖ ≤ M_F * B_K * ‖u‖ * ‖v‖ := by
        rw [norm_smul]
        have ha : ‖fderiv ℝ K y v‖ ≤ B_K * ‖v‖ :=
          (ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hK1_le (norm_nonneg v))
        have hb : ‖fderiv ℝ F_fn y u‖ ≤ M_F * ‖u‖ :=
          (ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right hF1_le (norm_nonneg u))
        calc ‖fderiv ℝ K y v‖ * ‖fderiv ℝ F_fn y u‖
            ≤ (B_K * ‖v‖) * (M_F * ‖u‖) :=
              mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hBK_nn (norm_nonneg v))
          _ = M_F * B_K * ‖u‖ * ‖v‖ := by ring
      have t4 :
          ‖(fderiv ℝ (fderiv ℝ K) y u v) • F_fn y‖ ≤ M_F * B_K * ‖u‖ * ‖v‖ := by
        rw [norm_smul]
        have hd2 : ‖fderiv ℝ (fderiv ℝ K) y u v‖ ≤ B_K * ‖u‖ * ‖v‖ := by
          calc ‖fderiv ℝ (fderiv ℝ K) y u v‖
              ≤ ‖fderiv ℝ (fderiv ℝ K) y u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
            _ ≤ (‖fderiv ℝ (fderiv ℝ K) y‖ * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg v)
            _ ≤ (B_K * ‖u‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hK2_le (norm_nonneg u)) (norm_nonneg v)
            _ = B_K * ‖u‖ * ‖v‖ := by ring
        calc ‖fderiv ℝ (fderiv ℝ K) y u v‖ * ‖F_fn y‖
            ≤ (B_K * ‖u‖ * ‖v‖) * M_F :=
              mul_le_mul hd2 hF0_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg hBK_nn (norm_nonneg u)) (norm_nonneg v))
          _ = M_F * B_K * ‖u‖ * ‖v‖ := by ring
      have n1 := norm_add_le
        (K y • fderiv ℝ (fderiv ℝ F_fn) y u v + (fderiv ℝ K y u) • (fderiv ℝ F_fn y v))
        ((fderiv ℝ K y v) • (fderiv ℝ F_fn y u) +
          (fderiv ℝ (fderiv ℝ K) y u v) • F_fn y)
      have n2 := norm_add_le
        (K y • fderiv ℝ (fderiv ℝ F_fn) y u v) ((fderiv ℝ K y u) • (fderiv ℝ F_fn y v))
      have n3 := norm_add_le
        ((fderiv ℝ K y v) • (fderiv ℝ F_fn y u))
        ((fderiv ℝ (fderiv ℝ K) y u v) • F_fn y)
      linarith
    · have hf1_zero : fderiv ℝ P =ᶠ[𝓝 y] (fun _ ↦ (0 : SpacetimeN k →L[ℝ] ℂ)) := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hyS] with w hw
        have hw_z : P =ᶠ[𝓝 w] (fun _ ↦ (0 : ℂ)) := by
          filter_upwards [hS_closed.isOpen_compl.mem_nhds hw] with z hz
          dsimp only [P]
          rw [hF_zero_out z hz, smul_zero]
        rw [hw_z.fderiv_eq, fderiv_const_apply]
      rw [hf1_zero.fderiv_eq, fderiv_const_apply, norm_zero]
      positivity
  obtain ⟨L_Q, hLQ_apply, hLQ_norm⟩ := o4LinearCLM_norm_le_two_raur k Q⁻¹
  set H_Q : SpacetimeN k → ℂ :=
    fun z ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K z : ℝ) : ℂ)
  have hHQ_eq : H_Q = P ∘ L_Q := by
    funext z
    dsimp only [H_Q, Function.comp_apply]
    rw [hLQ_apply z, hP_eq_mul (o4EquivN k Q⁻¹ z), hK_inv Q⁻¹ z]
    rfl
  have hHQ_cd2 : ContDiff ℝ (2 : ℕ) H_Q := by
    rw [hHQ_eq]
    exact hP_cd2.comp L_Q.contDiff
  refine ⟨hHQ_cd2, fun x ↦ ?_⟩
  let postL_lin : (SpacetimeN k →L[ℝ] ℂ) →ₗ[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    { toFun := fun T ↦ T.comp L_Q
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ L_Q
      map_smul' := fun c T ↦ ContinuousLinearMap.smul_comp c T L_Q }
  have hpost_bdd : ∀ T : SpacetimeN k →L[ℝ] ℂ, ‖postL_lin T‖ ≤ 2 * ‖T‖ :=
    fun T ↦ (ContinuousLinearMap.opNorm_comp_le T L_Q).trans
      (by nlinarith [norm_nonneg T, hLQ_norm])
  let postL : (SpacetimeN k →L[ℝ] ℂ) →L[ℝ] (SpacetimeN k →L[ℝ] ℂ) :=
    postL_lin.mkContinuous 2 hpost_bdd
  have hf1 : fderiv ℝ H_Q = postL ∘ (fderiv ℝ P ∘ L_Q) := by
    funext z
    rw [hHQ_eq]
    exact ((hP_cd2.differentiable two_ne_zero (L_Q z)).hasFDerivAt.comp z
      L_Q.hasFDerivAt).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ H_Q) x =
      postL.comp ((fderiv ℝ (fderiv ℝ P) (L_Q x)).comp L_Q) := by
    rw [hf1]
    have hd_in := (hP_d1_cd1.differentiable one_ne_zero (L_Q x)).hasFDerivAt.comp x
      L_Q.hasFDerivAt
    exact (postL.hasFDerivAt.comp x hd_in).fderiv
  change ‖fderiv ℝ (fderiv ℝ H_Q) x‖ ≤ 16 * M_F * B_K
  rw [hf2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖postL (fderiv ℝ (fderiv ℝ P) (L_Q x) (L_Q v))‖ ≤ 16 * M_F * B_K * ‖v‖
  calc ‖postL (fderiv ℝ (fderiv ℝ P) (L_Q x) (L_Q v))‖
      ≤ 2 * ‖fderiv ℝ (fderiv ℝ P) (L_Q x) (L_Q v)‖ := hpost_bdd _
    _ ≤ 2 * (‖fderiv ℝ (fderiv ℝ P) (L_Q x)‖ * ‖L_Q v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_two
    _ ≤ 2 * ((4 * M_F * B_K) * (2 * ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact mul_le_mul (hP_d2_bd (L_Q x))
          ((L_Q.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLQ_norm (norm_nonneg v)))
          (norm_nonneg _) (by positivity)
    _ = 16 * M_F * B_K * ‖v‖ := by ring

/-- **Test-Function-Free Off-Diagonal Midpoint Kernel Hypothesis (`TestFreeOffDiagMidpointHyp`):**
    Removes `F_s : OffDiagSchwartzSubmodule k`, `IsOffDiagWithSep`, `schwartzO4N k Q⁻¹`, and
    global `ContDiff ℝ 2` from `hmid_tendsto` (`Wall 2A.2`), asking only for an `O(4)`-invariant
    kernel `K_iso m` that is `C²` on `offDiagOpenShell4D k (δ / 2)` with compact-shell bounds
    `≤ C_K * (1 + |log a_m|)^{p_k}` and discrete `siteCorrSites` error `ε_mid m → 0`. -/
def TestFreeOffDiagMidpointHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
    ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_K : ℝ) (p_k : ℕ),
      (∀ m : ℕ, 0 ≤ ε_mid m) ∧
      Tendsto ε_mid atTop (𝓝 0) ∧
      0 ≤ C_K ∧
      (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
        K_iso m (o4EquivN k Q x) = K_iso m x) ∧
      (∀ (m : ℕ) (y : SpacetimeN k),
        y ∈ offDiagOpenShell4D k (δ / 2) → ContDiffAt ℝ (2 : ℕ) (K_iso m) y) ∧
      ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let N_m := twoLoopTorusSide M₁ K m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
        (∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R_s ^ 2) →
          |K_iso m y| ≤ C_K * (1 + |Real.log a_m|) ^ p_k ∧
          ‖fderiv ℝ (K_iso m) y‖ ≤ C_K * (1 + |Real.log a_m|) ^ p_k ∧
          ‖fderiv ℝ (fderiv ℝ (K_iso m)) y‖ ≤ C_K * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ n : Fin k → Fin 4 → ℤ,
          gridMidpointN a_m k n ∈ offDiagShell4D k δ →
          (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
          |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
              (fun i ↦ idxSite (cube4 N_m) (n i)) -
            K_iso m (gridMidpointN a_m k n)| ≤ ε_mid m)

/-- **`RAUR2c` (`hmid_tendsto_of_testFree_shellC2_kernel`):**
    `TestFreeOffDiagMidpointHyp` directly discharges the full `hmid_tendsto` conjunct of
    `CoverSpanningCutSetLayer2AHyp` (`J0`). -/
theorem hmid_tendsto_of_testFree_shellC2_kernel
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hmid_free : TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤ ε_mid m) := by
  intro k hk δ R_s F_s hsep
  obtain ⟨C_F, hCF_nn, hleib⟩ := schwartzO4N_mul_o4Kernel_contDiff2_and_fderiv2_le F_s hsep
  obtain ⟨K_iso, ε_mid, C_K, p_k, hε_nn, hε_zero, hCK_nn, hK_inv, hK_cd2, hev⟩ :=
    hmid_free hk hsep.1 hsep.2.1
  refine ⟨K_iso, ε_mid, C_F * C_K, p_k, hε_nn, hε_zero, mul_nonneg hCF_nn hCK_nn, hK_inv,
    fun m Q ↦ ?_, ?_⟩
  · let S_supp : Set (SpacetimeN k) :=
      offDiagShell4D k δ ∩ {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2}
    have hS_closed : IsClosed S_supp := by
      refine (isClosed_offDiagShell4D k δ).inter ?_
      have heq : {x : SpacetimeN k | ∀ i : Fin k, euclidNormSq4 (x i) ≤ R_s ^ 2} =
          ⋂ i : Fin k, {x : SpacetimeN k | euclidNormSq4 (x i) ≤ R_s ^ 2} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun i ↦
        isClosed_le (continuous_euclidNormSq4.comp (continuous_apply i)) continuous_const
    rw [contDiff_iff_contDiffAt]
    intro x
    have hF_Q : ContDiff ℝ (2 : ℕ) (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z) :=
      (schwartzO4N k Q⁻¹ F_s.1).smooth'.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    by_cases hxU : x ∈ offDiagOpenShell4D k (δ / 2)
    · have hK_c :
          ContDiffAt ℝ (2 : ℕ) (fun z : SpacetimeN k ↦ ((K_iso m z : ℝ) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x (hK_cd2 m x hxU)
      exact hF_Q.contDiffAt.mul hK_c
    · have hxS : x ∉ S_supp :=
        fun hS ↦ hxU (offDiagShell4D_subset_offDiagOpenShell4D_half k hsep.1 hS.1)
      have hev0 : (fun z : SpacetimeN k ↦
          schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ)) =ᶠ[𝓝 x]
          (fun _ ↦ (0 : ℂ)) := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hxS] with z hz
        have hFz : schwartzO4N k Q⁻¹ F_s.1 z = 0 := by
          by_contra hne
          have hs := hsep.2.2 (o4EquivN k Q⁻¹ z) hne
          refine hz ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
          · have hsub : o4EquivN k Q⁻¹ z i - o4EquivN k Q⁻¹ z j =
                o4Equiv4 Q⁻¹ (z i - z j) := by
              funext μ
              change (Q⁻¹.1.mulVec (z i)) μ - (Q⁻¹.1.mulVec (z j)) μ =
                (Q⁻¹.1.mulVec (z i - z j)) μ
              rw [Matrix.mulVec_sub, Pi.sub_apply]
            have hij_s := hs.2 i j hij
            rwa [hsub, euclidNormSq4_o4Equiv4] at hij_s
          · rw [← euclidNormSq4_o4Equiv4 Q⁻¹ (z i)]
            exact hs.1 i
        rw [hFz, zero_mul]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev0
  · filter_upwards [hev] with m ⟨hK_bd_m, hmid_m⟩
    refine ⟨fun Q x ↦ ?_, hmid_m⟩
    set B_m := C_K * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k
    have hBm_nn : 0 ≤ B_m := by dsimp only [B_m]; positivity
    have hd2 := (hleib (K_iso m) hBm_nn (hK_inv m) (hK_cd2 m) hK_bd_m Q).2 x
    calc ‖fderiv ℝ (fderiv ℝ
            (fun z : SpacetimeN k ↦
              schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖
        ≤ C_F * B_m := hd2
      _ = (C_F * C_K) * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k := by
          dsimp only [B_m]; ring

/-- **`RAUR2d` (`testFree_shellC2_kernel_implies_o4Haar_and_hrot`):**
    Welds `RAUR2c` with `UCSB1` (`midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot`):
    under `hoff_shell` and `Tendsto K atTop atTop`, `TestFreeOffDiagMidpointHyp` yields both
    `o4HaarIsoSchwinger` convergence (`k ≥ 2`) and Pythagorean `(3/5, 4/5)` `hrot` for all `k`. -/
theorem testFree_shellC2_kernel_implies_o4Haar_and_hrot
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k x| ≤ B_shell)
    (hmid_free : TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ_m := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (cube4 (twoLoopTorusSide M₁ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_m k F_s.1‖)
        atTop (𝓝 0)) ∧
    (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
        atTop (𝓝 0)) :=
  midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot F_sc hℓ β_sc K hK_top hoff_shell
    (hmid_tendsto_of_testFree_shellC2_kernel F_sc hmid_free)

/-- **`RAUR2e` (`invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell`):**
    Concrete model check: the two-point `|x₀ - x₁|⁻⁸` continuum curvature kernel
    `x : SpacetimeN 2 ↦ c_AF / (euclidNormSq4 (x 0 - x 1)) ^ 4` is `O(4)`-invariant on all of
    `SpacetimeN 2` and `ContDiffAt ℝ 2` at every point of `offDiagOpenShell4D 2 η` (`0 < η`). -/
theorem invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell
    (c_AF : ℝ) {η : ℝ} (hη : 0 < η) :
    let K_model : SpacetimeN 2 → ℝ := fun x ↦ c_AF / (euclidNormSq4 (x 0 - x 1)) ^ 4
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN 2),
      K_model (o4EquivN 2 Q x) = K_model x) ∧
    (∀ y ∈ offDiagOpenShell4D 2 η, ContDiffAt ℝ (2 : ℕ) K_model y) := by
  intro K_model
  refine ⟨fun Q x ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only [K_model]
    have hsub : o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1 = o4Equiv4 Q (x 0 - x 1) := by
      funext μ
      change (Q.1.mulVec (x 0)) μ - (Q.1.mulVec (x 1)) μ = (Q.1.mulVec (x 0 - x 1)) μ
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub, euclidNormSq4_o4Equiv4]
  · have hns_cd :
        ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN 2 ↦ (euclidNormSq4 (x 0 - x 1)) ^ 4) := by
      refine ContDiff.pow ?_ 4
      change ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN 2 ↦ ∑ μ : Fin 4, (x 0 μ - x 1 μ) ^ 2)
      refine ContDiff.sum fun μ _ ↦ ?_
      have hc0 : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN 2 ↦ x 0 μ) :=
        contDiff_pi.mp (contDiff_pi.mp contDiff_id (0 : Fin 2)) μ
      have hc1 : ContDiff ℝ (2 : ℕ) (fun x : SpacetimeN 2 ↦ x 1 μ) :=
        contDiff_pi.mp (contDiff_pi.mp contDiff_id (1 : Fin 2)) μ
      exact (hc0.sub hc1).pow 2
    have hy01 : η ^ 2 < euclidNormSq4 (y 0 - y 1) := hy 0 1 (by decide)
    have hne : (euclidNormSq4 (y 0 - y 1)) ^ 4 ≠ 0 :=
      (pow_pos (lt_trans (sq_pos_of_pos hη) hy01) 4).ne'
    exact contDiffAt_const.div hns_cd.contDiffAt hne

/-! ## Section 3 (`RAUR3`): `iterCoarseSiteCorr = siteCorr` & Moving-Octave `hcoarse_af` -/

/-- **`RAUR3a` (`iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves`):**
    **Unconditional `ymExpect4D` Pushforward Invariance:**
    For every `s₁ ≤ m`, every profile `aSeq : ℕ → ℝ`, every `β : ℝ`, and every `k : ℕ`,
    `iterCoarseSiteCorr` on `scaleBox4D (m - s₁) (cube4 (uvCoarseSide M₁ K s₁ m))`
    equals fine `siteCorr` on `cube4 (twoLoopTorusSide M₁ K m)` identically! -/
theorem iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf β : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    {s₁ m : ℕ} (hsm : s₁ ≤ m) (aSeq : ℕ → ℝ) (k : ℕ) (x : SpacetimeN k) :
    let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    let φ_coarse := faithfulRescaledCubeField F_sc Z_m β (scaleBox4D (m - s₁) Nc_m)
    let φ_fine := faithfulRescaledCubeField F_sc Z_m β (cube4 (twoLoopTorusSide M₁ K m))
    iterCoarseSiteCorr G_sc F_sc.wilsonPlaq aSeq β Nc_m (m - s₁) a_m φ_coarse k x =
      siteCorr F_sc.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_fine k x := by
  intro Nc_m a_m Z_m φ_coarse φ_fine
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hbox_eq : scaleBox4D (m - s₁) Nc_m = cube4 (twoLoopTorusSide M₁ K m) := by
    funext μ
    rw [scaleBox4D_apply]
    change 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₁))) = 2 * (2 ^ K m * (2 ^ m * M₁))
    have hexp : 2 ^ (m - s₁) * 2 ^ s₁ = 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hsm]
    calc 2 ^ (m - s₁) * (2 * (2 ^ K m * (2 ^ s₁ * M₁)))
        = 2 * (2 ^ K m * ((2 ^ (m - s₁) * 2 ^ s₁) * M₁)) := by ring
      _ = 2 * (2 ^ K m * (2 ^ m * M₁)) := by rw [hexp]
  have hφ_cont : ∀ z : Site4D (scaleBox4D (m - s₁) Nc_m), Continuous (φ_coarse z) :=
    fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
  have hpush := (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont aSeq
    β Nc_m (m - s₁) a_m φ_coarse hφ_cont k 0).1 x
  have hsite_eq : siteCorr F_sc.wilsonPlaq β (scaleBox4D (m - s₁) Nc_m) a_m φ_coarse k x =
      siteCorr F_sc.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m)) a_m φ_fine k x := by
    let P : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], ℝ :=
      fun N' _ ↦ siteCorr F_sc.wilsonPlaq β N' a_m
        (faithfulRescaledCubeField F_sc Z_m β N') k x
    have hP_eq :
        ∀ (N₁ N₂ : Fin 4 → ℕ) (h1 : ∀ μ, NeZero (N₁ μ))
          (h2 : ∀ μ, NeZero (N₂ μ)), N₁ = N₂ → @P N₁ h1 = @P N₂ h2 := by
      rintro N₁ _ h1 h2 rfl
      rw [Subsingleton.elim h1 h2]
    exact hP_eq _ _ _ _ hbox_eq
  rw [← hpush, hsite_eq]

/-- **`RAUR3b` (`hcoarse_af_iff_bare_hLat_af`):**
    Exact quantifier-order equivalence for Wall 2A.3: the outer-`(aSeq, s₁)` `hcoarse_af`
    conjunct of `CoverSpanningCutSetLayer2AHyp` holds **if and only if** bare `hLat_af` holds on
    `siteCorr` (with reverse witness `aSeq = 0, s₁ = 0`). -/
theorem hcoarse_af_iff_bare_hLat_af
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    (∃ (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ),
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
              (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
            faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                (euclidNorm4 (x 0 - x 1))| ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  constructor
  · rintro ⟨aSeq, s₁, hcoarse⟩ ε hε
    obtain ⟨r₀, hr₀, hr⟩ := hcoarse ε hε
    refine ⟨r₀, hr₀, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    filter_upwards [eventually_ge_atTop s₁, hr r hr_pos hr_le hδ h4δ] with m hsm hm x hx0 hx1
    have hpush := iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves F_sc ℓ_conf (β_sc m) M₁ K
      hsm (aSeq m) 2 x
    rw [← hpush]
    exact hm hsm x hx0 hx1
  · intro hbare
    refine ⟨fun _ _ ↦ 0, 0, fun ε hε ↦ ?_⟩
    obtain ⟨r₀, hr₀, hr⟩ := hbare ε hε
    refine ⟨r₀, hr₀, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    filter_upwards [hr r hr_pos hr_le hδ h4δ] with m hm hsm x hx0 hx1
    have hpush := iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves F_sc ℓ_conf (β_sc m) M₁ K
      hsm (fun _ ↦ 0) 2 x
    dsimp only at hpush ⊢
    rw [hpush]
    exact hm x hx0 hx1

/-- **Moving-Octave Coarse Asymptotic-Freedom Hypothesis (`MovingOctaveCoarseAFHyp`):**
    Allows both the coarse termination octave `s₁_r : ℕ` and the stapled RG profile
    `aSeq_r : ℕ → ℕ → ℝ` to depend on `(ε, r)`. -/
def MovingOctaveCoarseAFHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (r : ℝ), 0 < r → r ≤ r₀ →
    ∃ (aSeq_r : ℕ → ℕ → ℝ) (s₁_r : ℕ),
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁_r ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁_r m)
        let φ_coarse := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (scaleBox4D (m - s₁_r) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq_r m) (β_sc m) Nc_m (m - s₁_r)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε

/-- **`RAUR3c` (`hcoarse_af_of_moving_octave`):**
    Any `r`-dependent moving-octave coarse AF bound (`MovingOctaveCoarseAFHyp`) discharges the
    outer-`(aSeq, s₁)` `hcoarse_af` conjunct of `CoverSpanningCutSetLayer2AHyp` (`J0`). -/
theorem hcoarse_af_of_moving_octave
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hmov : MovingOctaveCoarseAFHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    ∃ (aSeq : ℕ → ℕ → ℝ) (s₁ : ℕ),
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
          let φ_coarse : Site4D (scaleBox4D (m - s₁) Nc_m) →
              (Link4D (scaleBox4D (m - s₁) Nc_m) → G_sc) → ℝ :=
            faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
              (scaleBox4D (m - s₁) Nc_m)
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
                (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
              twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
                (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  rw [hcoarse_af_iff_bare_hLat_af L_sc F_sc ℓ_conf M₁ K β_sc]
  intro ε hε
  obtain ⟨r₀, hr₀, hr_mov⟩ := hmov ε hε
  refine ⟨r₀, hr₀, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  obtain ⟨aSeq_r, s₁_r, hs₁_ev⟩ := hr_mov r hr_pos hr_le
  filter_upwards [eventually_ge_atTop s₁_r, hs₁_ev hδ h4δ] with m hsm hm x hx0 hx1
  have hpush := iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves F_sc ℓ_conf (β_sc m) M₁ K
    hsm (aSeq_r m) 2 x
  rw [← hpush]
  exact hm hsm x hx0 hx1

/-- **`RAUR3d` (`moving_octave_subgrid_af_implies_hcoarse_af`):**
    Welds `QUAF3` (`exists_moving_octave_spacing_and_log_sandwich`) into `RAUR3c`: if for every
    `ε > 0` there exist `(q_uv, r_max, aSeq)` such that `iterCoarseSiteCorr` matches
    `twoPointRadialAF` whenever `q_uv + 2 ≤ s₁` resolves `r` with subgrid spacing
    `twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / 2 ^ q_uv` and logarithmic sandwich
    `log(ℓ_conf / r) + q_uv * log 2 ≤ s₁ * log 2 ≤ log(ℓ_conf / r) + (q_uv + 1) * log 2`,
    then `MovingOctaveCoarseAFHyp` holds! -/
theorem moving_octave_subgrid_af_implies_hcoarse_af
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hsubgrid : ∀ ε : ℝ, 0 < ε →
      ∃ (q_uv : ℕ) (r_max : ℝ) (aSeq : ℕ → ℕ → ℝ),
      0 < r_max ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_max →
      ∀ (s₁ : ℕ), q_uv + 2 ≤ s₁ →
        twoLoopSpacing ℓ_conf M₁ s₁ ≤ r / (2 : ℝ) ^ q_uv →
        Real.log (ℓ_conf / r) + (q_uv : ℝ) * Real.log 2 ≤ (s₁ : ℝ) * Real.log 2 →
        (s₁ : ℝ) * Real.log 2 ≤ Real.log (ℓ_conf / r) + ((q_uv : ℝ) + 1) * Real.log 2 →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : s₁ ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
        let φ_coarse := faithfulRescaledCubeField F_sc
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
          (scaleBox4D (m - s₁) Nc_m)
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m) Nc_m (m - s₁)
              (twoLoopSpacing ℓ_conf M₁ m) φ_coarse 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) :
    MovingOctaveCoarseAFHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  intro ε hε
  obtain ⟨q_uv, r_max, aSeq, hr_max, hbd⟩ := hsubgrid ε hε
  refine ⟨min r_max (ℓ_conf / 2), lt_min hr_max (half_pos hℓ), fun r hr_pos hr_le ↦ ?_⟩
  obtain ⟨s₁, hs1_ge, ha_hi, hlog_lo, hlog_hi⟩ := exists_moving_octave_spacing_and_log_sandwich
    hℓ M₁ q_uv hr_pos (hr_le.trans (min_le_right _ _))
  exact ⟨aSeq, s₁, fun {δ} hδ h4δ ↦
    hbd r hr_pos (hr_le.trans (min_le_left _ _)) s₁ hs1_ge ha_hi hlog_lo hlog_hi hδ h4δ⟩

/-! ## Section 4 (`RAUR4`): Schedule-General `hUrsell4_lb` & `CoverSpanningCutSetLayer2AHyp` -/

/-- **Schedule-General Faithful-Cover UV Cumulant Hypothesis (`FaithfulUVBoxCumulant4Hyp`):**
    Requires four-site connected cumulant approximation within `1/4` of
    `ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m)^4` (`0 < g_floor ≤ |g_eff m|`) across
    `supp(uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀)` directly on `(G_sc, L_sc, F_sc)` along an
    arbitrary schedule `β_sc : ℕ → ℝ` (no auxiliary quotient group `G` required). -/
def FaithfulUVBoxCumulant4Hyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (s₀ : ℕ) (g_floor : ℝ) (g_eff : ℕ → ℝ),
    0 < g_floor ∧
    ∀ᶠ m : ℕ in atTop,
      let N_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |Z_m ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 N_m) (cellIdx a_m 4 x i)) -
          ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)

/-- **`RAUR4a` (`faithful_cover_hUrsell4_lb_of_uv_pointwise_box`):**
    Specializes `hUrsell4_lb_of_uv_pointwise_box` directly to `(G_sc, L_sc, F_sc)` along ANY
    schedule `β_sc : ℕ → ℝ` (covering `faithfulTwoLoopBetaSchedule` in `J2` / `IC-C4` and
    `dyadicLastColdSchedule` in `U1` / `U2`), delivering the exact 4th conjunct of
    `CoverSpanningCutSetLayer2AHyp` (`J0`). -/
theorem faithful_cover_hUrsell4_lb_of_uv_pointwise_box
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hbox : FaithfulUVBoxCumulant4Hyp L_sc F_sc hℓ M₁ K β_sc) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
      0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  obtain ⟨s₀, g_floor, g_eff, hg_floor, hev⟩ := hbox
  have hs_sc : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hmain := hUrsell4_lb_of_uv_pointwise_box L_sc hs_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) hℓ s₀ hg_floor g_eff hev
  exact ⟨uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀, _, hmain.1, hmain.2.2⟩

/-- **`RAUR4b` (`coverSpanningCutSetLayer2AHyp_of_reduced_walls`):**
    Assembles the exact `CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc` (`J0`) from
    Conjunct 1 (`hmgf`) plus the three shortened Wall 2A.2–2A.4 hypotheses
    (`TestFreeOffDiagMidpointHyp`, `MovingOctaveCoarseAFHyp`, `FaithfulUVBoxCumulant4Hyp`). -/
theorem coverSpanningCutSetLayer2AHyp_of_reduced_walls
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    {C_ann₀ M_mgf δ_uv ε₀ : ℝ}
    (hC₀ : 1 ≤ C_ann₀) (hM_mgf : 1 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_mgf)
    (hmid_free : TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmov_af : MovingOctaveCoarseAFHyp L_sc F_sc ℓ_conf M₁ K β_sc)
    (hbox_urs : FaithfulUVBoxCumulant4Hyp L_sc F_sc hℓ M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  have hmid := hmid_tendsto_of_testFree_shellC2_kernel F_sc hmid_free
  obtain ⟨aSeq, s₁, hcoarse⟩ :=
    hcoarse_af_of_moving_octave L_sc F_sc ℓ_conf M₁ K β_sc hmov_af
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
    faithful_cover_hUrsell4_lb_of_uv_pointwise_box L_sc F_sc hℓ M₁ K β_sc hbox_urs
  exact ⟨C_ann₀, M_mgf, δ_uv, ε₀, aSeq, s₁, T₀, δ4,
    hC₀, hM_mgf, huv_pos, huv_le1, hε₀, hδ4, hmgf, hmid, hcoarse, hUrs⟩

/-- **`RAUR4c` (`coverSpanningCutSetLayer2AHyp_of_coldPairs_and_reduced_walls`):**
    Combines `spanningCutSet_hmgf_of_coldPairs` (`H4`, Conjunct 1) with `RAUR4b` (Conjuncts
    2–4) and `J1`: when `ColdPairSpanningCutSetMGFHyp` holds alongside eventual coldness `hcold`
    and `Tendsto β_sc atTop atTop`, both `CoverSpanningCutSetLayer2AHyp` (`J0`) and
    `CoverSubExpMGFLayer2AHyp` (`J1`) hold! -/
theorem coverSpanningCutSetLayer2AHyp_of_coldPairs_and_reduced_walls
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf η C_ann₀ M_mgf ε₀ : ℝ}
    (hℓ : 0 < ℓ_conf) (hη : 0 < η) (hC₀ : 1 ≤ C_ann₀)
    (hM_mgf : 1 ≤ M_mgf) (hε₀ : 0 < ε₀)
    (hpairs : ColdPairSpanningCutSetMGFHyp F_sc η C_ann₀ M_mgf ε₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hβ_top : Tendsto β_sc atTop atTop)
    (hcold : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hmid_free : TestFreeOffDiagMidpointHyp F_sc ℓ_conf M₁ K β_sc)
    (hmov_af : MovingOctaveCoarseAFHyp L_sc F_sc ℓ_conf M₁ K β_sc)
    (hbox_urs : FaithfulUVBoxCumulant4Hyp L_sc F_sc hℓ M₁ K β_sc) :
    CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc ∧
    CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  let δ_uv : ℝ := min 1 (16 * η * ℓ_conf)
  have huv_pos : 0 < δ_uv := lt_min one_pos (by positivity)
  have huv_le1 : δ_uv ≤ 1 := min_le_left _ _
  have huv_η : δ_uv ≤ 16 * η * ℓ_conf := min_le_right _ _
  have hmgf := spanningCutSet_hmgf_of_coldPairs F_sc hℓ huv_η hpairs K β_sc hcold
  have hJ0 := coverSpanningCutSetLayer2AHyp_of_reduced_walls L_sc F_sc hℓ
    hC₀ hM_mgf huv_pos huv_le1 hε₀ hmgf hmid_free hmov_af hbox_urs
  exact ⟨hJ0, coverSubExpMGFLayer2AHyp_of_spanningCutSet L_sc F_sc hβ_top hJ0⟩

/-! ## Section 5 (`RAUR5`): Unconditional `SU(2)` `ymExpect4D` Anchors & Two-Sided Foils -/

/-- Two-point taxicab kernel `exp(-∑_μ |x_0 μ - x_1 μ|)`: invariant under all `384` elements of
    `SignedPerm4` yet NOT `O(4)`-invariant! -/
def taxicabTwoPointKernel4D (x : SpacetimeN 2) : ℝ :=
  Real.exp (-(∑ μ : Fin 4, |x 0 μ - x 1 μ|))

private lemma faithful_siteCorrSites_zero_and_one_local
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β : ℝ) (N : ℕ) [NeZero N] :
    let φ := faithfulRescaledCubeField F Z β (cube4 N)
    siteCorrSites F.wilsonPlaq β (cube4 N) φ 0 Fin.elim0 = 1 ∧
    ∀ z : Site4D (cube4 N), siteCorrSites F.wilsonPlaq β (cube4 N) φ 1 (fun _ ↦ z) = 0 := by
  intro φ
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  refine ⟨?_, fun z ↦ ?_⟩
  · unfold siteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β (cube4 N) 1
  · unfold siteCorrSites
    have hprod : (fun U : Link4D (cube4 N) → G ↦ ∏ _i : Fin 1, φ z U) = φ z := by
      funext U
      exact Fin.prod_univ_one _
    rw [hprod]
    have hcont_cube : ∀ y : Site4D (cube4 N), Continuous (plaqCubeCellField F.wilsonPlaq y) :=
      fun y ↦ continuous_plaqCubeCellField hs_cont y
    have hcov_φ : ∀ (y v : Site4D (cube4 N)) (U : Link4D (cube4 N) → G),
        φ (y + v) (shiftConfig v U) = φ y U :=
      cov_aff _ _ (fun y v U ↦ plaqCubeCellField_shift F.wilsonPlaq y v U)
    have hmean0 : fieldMean F.wilsonPlaq β (cube4 N) φ = 0 := by
      dsimp only [φ]
      unfold faithfulRescaledCubeField
      rw [fieldMean_aff hs_cont β _ _ hcont_cube, sub_self, mul_zero]
    have heq : φ z = fun U ↦ φ 0 (shiftConfig (-z) U) := by
      funext U
      have h := hcov_φ z (-z) U
      rw [add_neg_cancel] at h
      exact h.symm
    rw [heq, Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) F.wilsonPlaq β (-z) (φ 0)]
    exact hmean0

/-- **`RAUR5` (`su2_ymExpect4D_finiteRung_invariance_and_foils`):**
    Zero-open-hypothesis anchors on `SUNGroup 2` (`ymExpect4D`, `cAFCube`, `cAFCubeUrsell4Const`)
    paired with sharp foils for Walls 2A.2 and 2A.3:
    1. Exact `ymExpect4D` `384`-element `SignedPerm4` invariance, `k = 0` (`= 1`), `k = 1`
       (`= 0`), and `iterCoarseSiteCorr = siteCorr` at every `s₁ ≤ m` and `β : ℝ`;
    2. Exact `SU(2)` constants `cAFCube 2 4 3 = 9 / 7744` and
       `cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 = (1 / 4) * (cAFCube 2 4 3) ^ 2`;
    3. `SignedPerm4` vs `O(4)` foil: `taxicabTwoPointKernel4D` is invariant under every
       `SignedPerm4.toOrthogonal g` (`g : SignedPerm4`) yet fails Pythagorean `(3/5, 4/5)`
       invariance (`7 / 5 ≠ 1`);
    4. Off-diagonal `4 * δ ≤ r` foil: at `δ = r` (`r > 0`), `![![r, 0, 0, 0], ![r, 0, 0, 0]]`
       satisfies both `δ`-ball constraints with `euclidNorm4 (x 0 - x 1) = 0` and
       `twoPointRadialAF (cAFCube 2 4 3) (euclidNorm4 (x 0 - x 1)) = 0`. -/
theorem su2_ymExpect4D_finiteRung_invariance_and_foils
    (β : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) {s₁ m : ℕ} (hsm : s₁ ≤ m)
    (aSeq : ℕ → ℝ) (g : SignedPerm4) (x₂ : SpacetimeN 2) :
    let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
    let N_m := twoLoopTorusSide M₁ K m
    let Z_m := canonicalCubeScale F₂.c_R (twoLoopSpacing 1 M₁) m
    let φ_m := faithfulRescaledCubeField F₂ Z_m β (cube4 N_m)
    let Nc_m := cube4 (uvCoarseSide M₁ K s₁ m)
    let φ_c := faithfulRescaledCubeField F₂ Z_m β (scaleBox4D (m - s₁) Nc_m)
    siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 0 Fin.elim0 = 1 ∧
    (∀ z : Site4D (cube4 N_m),
      siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 1 (fun _ ↦ z) = 0) ∧
    (∀ xs : Fin 2 → Site4D (cube4 N_m),
      siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 2 (fun i ↦ actCellIso g (xs i)) =
        siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 2 xs) ∧
    iterCoarseSiteCorr (SUNGroup 2) F₂.wilsonPlaq aSeq β Nc_m (m - s₁)
        (twoLoopSpacing 1 M₁ m) φ_c 2 x₂ =
      siteCorr F₂.wilsonPlaq β (cube4 N_m) (twoLoopSpacing 1 M₁ m) φ_m 2 x₂ ∧
    cAFCube 2 4 3 = 9 / 7744 ∧
    cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 ∧
    cAFCubeUrsell4Const 2 4 3 = (1 / 4 : ℝ) * (cAFCube 2 4 3) ^ 2 ∧
    taxicabTwoPointKernel4D (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) =
      taxicabTwoPointKernel4D x₂ ∧
    taxicabTwoPointKernel4D
        (o4EquivN 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
          ![0, ![1, 0, 0, 0]]) ≠
      taxicabTwoPointKernel4D ![0, ![1, 0, 0, 0]] ∧
    (∀ {r : ℝ}, 0 < r →
      let x_coin : SpacetimeN 2 := ![![r, 0, 0, 0], ![r, 0, 0, 0]]
      euclidNormSq4 (x_coin 0) ≤ r ^ 2 ∧
      euclidNormSq4 (x_coin 1 - ![r, 0, 0, 0]) ≤ r ^ 2 ∧
      euclidNorm4 (x_coin 0 - x_coin 1) = 0 ∧
      twoPointRadialAF (cAFCube 2 4 3) (euclidNorm4 (x_coin 0 - x_coin 1)) = 0) := by
  intro F₂ N_m Z_m φ_m Nc_m φ_c
  obtain ⟨hk0, hk1⟩ := faithful_siteCorrSites_zero_and_one_local F₂ Z_m β N_m
  have hsp : ∀ xs : Fin 2 → Site4D (cube4 N_m),
      siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 2 (fun i ↦ actCellIso g (xs i)) =
        siteCorrSites F₂.wilsonPlaq β (cube4 N_m) φ_m 2 xs := by
    intro xs
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 (by decide)
    exact (rescaled_and_faithful_signedPerm4_expect_and_dyadic_schwinger_eq
      L₂.carrier F₂ M₁ (twoLoopTorusSide M₁ K) (fun _ ↦ β)
      (canonicalCubeScale F₂.c_R (twoLoopSpacing 1 M₁)) m 2 g xs 0 0).2.2.1
  have hpush := iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves F₂ 1 β M₁ K hsm aSeq 2 x₂
  have hc2 : cAFCube 2 4 3 = 9 / 7744 := by unfold cAFCube; norm_num
  have hc4 : cAFCubeUrsell4Const 2 4 3 = 81 / 239878144 := by
    unfold cAFCubeUrsell4Const; norm_num
  have hcrel : cAFCubeUrsell4Const 2 4 3 = (1 / 4 : ℝ) * (cAFCube 2 4 3) ^ 2 := by
    rw [hc2, hc4]; norm_num
  have htax_sp : taxicabTwoPointKernel4D (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) =
      taxicabTwoPointKernel4D x₂ := by
    unfold taxicabTwoPointKernel4D
    congr 2
    set d := x₂ 0 - x₂ 1
    have hcoord : ∀ μ : Fin 4,
        |(o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) 0 μ -
            (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) 1 μ| =
          |d (g.perm μ)| := by
      intro μ
      have hsub : (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) 0 μ -
          (o4EquivN 2 (SignedPerm4.toOrthogonal g) x₂) 1 μ =
          (g.toMatrix.mulVec d) μ := by
        change ((SignedPerm4.toOrthogonal g).1.mulVec (x₂ 0)) μ -
            ((SignedPerm4.toOrthogonal g).1.mulVec (x₂ 1)) μ = _
        rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
        rfl
      rw [hsub, SignedPerm4.toMatrix_mulVec]
      change |(if g.neg μ then (-1 : ℝ) else 1) * d (g.perm μ)| = |d (g.perm μ)|
      cases g.neg μ <;> simp
    simp_rw [hcoord]
    exact Equiv.sum_comp g.perm (fun μ ↦ |d μ|)
  have htax_break : taxicabTwoPointKernel4D
        (o4EquivN 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
          ![0, ![1, 0, 0, 0]]) ≠
      taxicabTwoPointKernel4D ![0, ![1, 0, 0, 0]] := by
    unfold taxicabTwoPointKernel4D
    intro heq
    have hinj := Real.exp_injective heq
    simp only [Fin.sum_univ_four] at hinj
    let Q_p := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    let x_ax : SpacetimeN 2 := ![0, ![1, 0, 0, 0]]
    have h0 : ∀ μ : Fin 4, o4EquivN 2 Q_p x_ax 0 μ = 0 := by
      intro μ
      change (Q_p.1.mulVec 0) μ = 0
      rw [Matrix.mulVec_zero, Pi.zero_apply]
    have h10 : o4EquivN 2 Q_p x_ax 1 0 = 3 / 5 := by
      change (Q_p.1.mulVec ![1, 0, 0, 0]) 0 = 3 / 5
      simp [Q_p, rot01Orthogonal, rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h11 : o4EquivN 2 Q_p x_ax 1 1 = 4 / 5 := by
      change (Q_p.1.mulVec ![1, 0, 0, 0]) 1 = 4 / 5
      simp [Q_p, rot01Orthogonal, rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h12 : o4EquivN 2 Q_p x_ax 1 2 = 0 := by
      change (Q_p.1.mulVec ![1, 0, 0, 0]) 2 = 0
      simp [Q_p, rot01Orthogonal, rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have h13 : o4EquivN 2 Q_p x_ax 1 3 = 0 := by
      change (Q_p.1.mulVec ![1, 0, 0, 0]) 3 = 0
      simp [Q_p, rot01Orthogonal, rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    change -(|o4EquivN 2 Q_p x_ax 0 0 - o4EquivN 2 Q_p x_ax 1 0| +
        |o4EquivN 2 Q_p x_ax 0 1 - o4EquivN 2 Q_p x_ax 1 1| +
        |o4EquivN 2 Q_p x_ax 0 2 - o4EquivN 2 Q_p x_ax 1 2| +
        |o4EquivN 2 Q_p x_ax 0 3 - o4EquivN 2 Q_p x_ax 1 3|) =
      -(|x_ax 0 0 - x_ax 1 0| + |x_ax 0 1 - x_ax 1 1| +
        |x_ax 0 2 - x_ax 1 2| + |x_ax 0 3 - x_ax 1 3|) at hinj
    rw [h0 0, h0 1, h0 2, h0 3, h10, h11, h12, h13] at hinj
    norm_num [x_ax] at hinj
  refine ⟨hk0, hk1, hsp, hpush, hc2, hc4, hcrel, htax_sp, htax_break, fun {r} _hr ↦ ?_⟩
  intro x_coin
  have hdiff : x_coin 0 - x_coin 1 = 0 := sub_self _
  have hn0 : euclidNormSq4 (x_coin 0) ≤ r ^ 2 := by
    unfold euclidNormSq4
    simp [x_coin, Fin.sum_univ_four]
  have hn1 : euclidNormSq4 (x_coin 1 - ![r, 0, 0, 0]) ≤ r ^ 2 := by
    have hs : x_coin 1 - ![r, 0, 0, 0] = 0 := sub_self _
    rw [hs, euclidNormSq4_zero]
    positivity
  have he0 : euclidNorm4 (x_coin 0 - x_coin 1) = 0 := by
    rw [hdiff]
    unfold euclidNorm4
    rw [euclidNormSq4_zero, Real.sqrt_zero]
  refine ⟨hn0, hn1, he0, ?_⟩
  rw [he0]
  unfold twoPointRadialAF
  norm_num

end

end Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
