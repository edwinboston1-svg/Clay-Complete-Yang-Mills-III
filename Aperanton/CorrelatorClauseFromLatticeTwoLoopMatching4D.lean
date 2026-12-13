import Aperanton.CorrelatorAsymptoticFreedomTarget4D
import Aperanton.UVShortDistanceAFAndAnnulus4D

/-!
# Clause JW-2 on the correlators, from the lattice two-point functions, on any schedule

Proposal P2 of `s4/PROPOSALS_2026-12-03.md`, the first module of its second stage (staked there in
section 13.12 before this text).

The library's builder of the asymptotic-freedom clause of a continuum limit
(`shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`) takes arbitrary sequences of sides,
spacings and couplings.  The one place where it asks a relation between the coupling and the
spacing is its hypothesis `hTwoLoop`, which fills the two lattice fields of the clause.  The
correlator-typed clause has no such field.  This module builds it from the lattice site two-point
functions alone.

## Rows

* `CLM1` `radial_weighted_model_tendsto_of_lattice_siteCorr`: a weighted matching of the lattice
  site two-point functions with ANY model continuous on `(0, ∞)`, for ANY weight non-negative on
  `(0, ∞)`, passes to the radial two-point function of the limit.
* `CLM2` `corrTwoLoopAsymptotic_of_weighted_twoLoop_match`: a matching of a radial function with
  the two-loop model, weighted by `r ^ 8` times the cube of the two-loop logarithm, gives the
  two-loop law of the correlator coupling at the scale of the model.
* `CLM3` `exists_continuous_cut_twoLoopModel`: the two-loop model cut at a radius is continuous
  on `(0, ∞)` and equals the two-loop model near `0`; the class of models of `CLM4` is not empty.
* `CLM4` `correlatorAFClause_of_offDiag_lattice_twoLoopMatch`: the clause
  `CorrelatorAsymptoticFreedomClause4D` of the limit core, from the arguments of the library's
  builder without `hTwoLoop`.
* `CLM5` `lattice_twoLoop_match_scale_unique`: two two-loop matchings of one sequence of lattices
  have one scale.

## Hypotheses taken, by name

`CLM4` takes `hLat_af` (the leading matching of the lattice two-point functions, as the routes
carry it) and `hLat_af2` (their two-loop matching, at the scale `Λ_YM`).  Both are statements on
the lattice two-point functions along the sequence; no row asks anything of the pair
(coupling, spacing).
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.L1Translates Aperanton.OffDiagL1
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.AnisotropyDim6Suppression4D Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RungSchwingerLimit
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

noncomputable section

/-! ## Section 1. The matching, and its passage to the limit (`CLM1`) -/

/-- **The lattice site two-point functions match the model `mdl` with the weight `wt`.**  The
    shape of the library's hypothesis `hLat_af`: for every `ε` there is a radius `r₀`; at every
    distance `0 < r ≤ r₀` and every `δ` with `4 δ ≤ r`, eventually along the sequence, the site
    two-point function is within `ε / wt r` of the model on the `δ`-neighbourhood of the pair
    `(0, r e₀)`. -/
def LatticeTwoPointMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (wt mdl : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
    ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      wt r *
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
          mdl (euclidNorm4 (x 0 - x 1))| ≤ ε

/-- **`CLM1`.**  A weighted matching of the lattice site two-point functions with a model
    continuous on `(0, ∞)`, for a weight non-negative on `(0, ∞)`, passes to the radial two-point
    function of the limit.  The proof is the library's passage for the leading law; it uses of the
    model only its continuity and of the weight only its sign. -/
theorem radial_weighted_model_tendsto_of_lattice_siteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (mdl wt : ℝ → ℝ) (hmdl_cont : ContinuousOn mdl (Set.Ioi 0))
    (hwt : ∀ r : ℝ, 0 < r → 0 ≤ wt r)
    (hLat : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat wt mdl) :
    Tendsto (fun r : ℝ ↦ wt r * (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal r - mdl r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    set rad := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hr₀_af⟩ := hLat (ε / 2) (half_pos hε)
    refine ⟨min r₀ (1 / 2), lt_min hr₀_pos (by norm_num), fun {r} hr_oi hr_dist ↦ ?_⟩
    replace hr_oi : 0 < r := hr_oi
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_oi] at hr_dist
    have hr_le : r ≤ r₀ := hr_dist.le.trans (min_le_left _ _)
    let x_r : SpacetimeN 2 := ![0, ![r, 0, 0, 0]]
    have hnorm_xr : euclidNorm4 (x_r 0 - x_r 1) = r := by
      unfold euclidNorm4; rw [euclidNormSq4_eq]
      have hsq : ((x_r 0 - x_r 1) 0) ^ 2 + ((x_r 0 - x_r 1) 1) ^ 2 + ((x_r 0 - x_r 1) 2) ^ 2 +
          ((x_r 0 - x_r 1) 3) ^ 2 = r ^ 2 := by
        simp [x_r]
      rw [hsq, Real.sqrt_sq hr_oi.le]
    have hx_r_sep : ∀ i j : Fin 2, i ≠ j → r ^ 2 ≤ euclidNormSq4 (x_r i - x_r j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [euclidNormSq4_eq]; simp [x_r]
      · rw [euclidNormSq4_eq]; simp [x_r]
      · exact (hij rfl).elim
    let W_r : ℝ := 1 + wt r
    have hW_r_pos : 0 < W_r := by dsimp [W_r]; linarith [hwt r hr_oi]
    let D_rad : ℝ → ℝ := fun s ↦ rad s - mdl s
    have hD_cont_on : ContinuousOn D_rad (Set.Ioi 0) :=
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal).sub hmdl_cont
    have hnorm_cont : Continuous (fun x : SpacetimeN 2 ↦ euclidNorm4 (x 0 - x 1)) := by
      unfold euclidNorm4
      exact Real.continuous_sqrt.comp (continuous_euclidNormSq4.comp
        ((continuous_apply 0).sub (continuous_apply 1)))
    have hcomp_cont_at : ContinuousAt (fun x : SpacetimeN 2 ↦ D_rad (euclidNorm4 (x 0 - x 1)))
        x_r := by
      have hd_at : ContinuousAt D_rad (euclidNorm4 (x_r 0 - x_r 1)) :=
        hD_cont_on.continuousAt (Ioi_mem_nhds (by rwa [hnorm_xr]))
      exact ContinuousAt.comp (g := D_rad) (f := fun x : SpacetimeN 2 ↦ euclidNorm4 (x 0 - x 1))
        (x := x_r) hd_at hnorm_cont.continuousAt
    obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp hcomp_cont_at
      ((ε / 4) / W_r) (div_pos (by positivity) hW_r_pos)
    obtain ⟨k, hk⟩ := exists_pow_half_le (lt_min (by positivity : 0 < r / 8) (half_pos hr_b))
    let δ_k : ℝ := (1 / 2 : ℝ) ^ k
    have hδ_k_pos : 0 < δ_k := pow_half_pos k
    have h4δ_r : 4 * δ_k ≤ r := by linarith [hk.trans (min_le_left _ _)]
    have hδ_lt_rb : δ_k < r_b := by linarith [hk.trans (min_le_right _ _), hr_b]
    let gk := trS x_r (prodBump δ_k hδ_k_pos 2)
    have hmem_gk : gk ∈ OffDiagSchwartzSubmodule 2 :=
      (mem_shellS.mp (mem_shellS_of_near hr_oi hδ_k_pos h4δ_r hx_r_sep
        (fun x hx i ↦ near_of_trS_prodBump_ne_zero hδ_k_pos hx i))).1
    let G_k : OffDiagSchwartzSubmodule 2 := ⟨gk, hmem_gk⟩
    have hgk_int1 : ∫ x : SpacetimeN 2, gk x = 1 :=
      (integral_sub_right_eq_self (fun x ↦ prodBump δ_k hδ_k_pos 2 x) x_r).trans
        (integral_prodBump _ _ 2)
    have hgk_norm1 : ∫ x : SpacetimeN 2, ‖gk x‖ = 1 :=
      (integral_sub_right_eq_self (fun x ↦ ‖prodBump δ_k hδ_k_pos 2 x‖) x_r).trans
        (integral_norm_prodBump _ _ 2)
    have hint_rad := integrable_offDiag2_mul_radial G_k
      (continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal)
    have hint_mod := integrable_offDiag2_mul_radial G_k hmdl_cont
    let fac_r : ℝ := wt r
    have hfac_nn : 0 ≤ fac_r := hwt r hr_oi
    have hlat_tend : Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        fac_r * ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 gk -
          ∫ x : SpacetimeN 2, gk x * (mdl (euclidNorm4 (x 0 - x 1)) : ℂ)‖)
        atTop (𝓝 (fac_r * ‖(∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
          ∫ x : SpacetimeN 2,
            gk x * (mdl (euclidNorm4 (x 0 - x 1)) : ℂ)‖)) := by
      have hconv_rad : Tendsto (fun m : ℕ ↦
          have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) (φ_lat m) 2 gk)
          atTop (𝓝 (∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ))) := by
        rw [← schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal G_k]
        exact hLattice_origin 2 G_k
      exact ((hconv_rad.sub tendsto_const_nhds).norm).const_mul fac_r
    have hev_af : ∀ᶠ m : ℕ in atTop,
        (have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        fac_r * ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 gk -
          ∫ x : SpacetimeN 2, gk x * (mdl (euclidNorm4 (x 0 - x 1)) : ℂ)‖) ≤
          ε / 2 := by
      filter_upwards [hr₀_af r hr_oi hr_le hδ_k_pos h4δ_r] with m hm
      have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
      dsimp only
      rw [latticeSchwinger_apply_siteCorr]
      have hint_sc : Integrable (fun x : SpacetimeN 2 ↦ gk x *
          ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 x : ℝ) : ℂ)) volume := by
        have heq_sc : siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (φ_lat m) 2 = latticeMixedSiteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (a_lat m) 2 (fun _ ↦ φ_lat m) := rfl
        rw [heq_sc]
        exact (gk.integrable (μ := volume)).mul_of_top_left
          (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq
            (β_lat m) (cube4 (N_lat m)) (a_lat m) 2 (fun _ ↦ φ_lat m))
      rw [← integral_sub hint_sc hint_mod]
      by_cases hfac0 : fac_r = 0
      · rw [hfac0, zero_mul]; positivity
      · have hfac_pos : 0 < fac_r := lt_of_le_of_ne hfac_nn (Ne.symm hfac0)
        have hpt_m : ∀ x : SpacetimeN 2,
            ‖gk x * ((siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (φ_lat m) 2 x : ℝ) : ℂ) -
              gk x * (mdl (euclidNorm4 (x 0 - x 1)) : ℂ)‖ ≤
              ‖gk x‖ * ((ε / 2) / fac_r) := by
          intro x
          by_cases hgx : gk x = 0
          · simp [hgx]
          · have hn0 := near_of_trS_prodBump_ne_zero hδ_k_pos hgx 0
            have hn1 := near_of_trS_prodBump_ne_zero hδ_k_pos hgx 1
            have hx0_sq : euclidNormSq4 (x 0) ≤ δ_k ^ 2 :=
              le_of_lt (by simpa [x_r] using hn0)
            have hx1_sq : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ_k ^ 2 :=
              le_of_lt (by simpa [x_r] using hn1)
            have hbd_m := hm x hx0_sq hx1_sq
            have hdiv : |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (φ_lat m) 2 x - mdl (euclidNorm4 (x 0 - x 1))| ≤
                (ε / 2) / fac_r :=
              (le_div_iff₀' hfac_pos).mpr hbd_m
            rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
        have hle_i := norm_integral_le_of_norm_le
          ((gk.integrable (μ := volume)).norm.mul_const ((ε / 2) / fac_r))
          (Eventually.of_forall hpt_m)
        rw [integral_mul_const, hgk_norm1, one_mul] at hle_i
        calc fac_r * ‖∫ x : SpacetimeN 2, (gk x * _ - gk x * _)‖
            ≤ fac_r * ((ε / 2) / fac_r) := mul_le_mul_of_nonneg_left hle_i hfac_nn
          _ = ε / 2 := mul_div_cancel₀ (ε / 2) hfac_pos.ne'
    have hlim_le : fac_r * ‖∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)‖ ≤
        ε / 2 := by
      have hsub_eq : (∫ x : SpacetimeN 2, gk x * (rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
          (∫ x : SpacetimeN 2,
            gk x * (mdl (euclidNorm4 (x 0 - x 1)) : ℂ)) =
          ∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ) := by
        rw [← integral_sub hint_rad hint_mod]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [D_rad]; push_cast; ring
      rw [← hsub_eq]
      exact le_of_tendsto hlat_tend hev_af
    have hint_D : Integrable (fun x : SpacetimeN 2 ↦ gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ))
        volume := by
      refine (hint_rad.sub hint_mod).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, D_rad, rad, G_k, Complex.ofReal_sub]
      ring
    have hint_Dc : Integrable (fun x : SpacetimeN 2 ↦ gk x * (D_rad r : ℂ)) volume :=
      (gk.integrable (μ := volume)).mul_const (D_rad r : ℂ)
    have hc_D : ∫ x : SpacetimeN 2, gk x * (D_rad r : ℂ) = (D_rad r : ℂ) := by
      rw [integral_mul_const, hgk_int1, one_mul]
    have hosc_le : ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
        (D_rad r : ℂ)‖ ≤ (ε / 4) / W_r := by
      rw [← hc_D, ← integral_sub hint_D hint_Dc]
      have hpt_osc : ∀ x : SpacetimeN 2,
          ‖gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ) - gk x * (D_rad r : ℂ)‖ ≤
            ‖gk x‖ * ((ε / 4) / W_r) := by
        intro x
        by_cases hx : ‖x - x_r‖ ≤ δ_k
        · have hd : dist x x_r < r_b := by rw [dist_eq_norm]; linarith
          have hlt := hball hd
          rw [Real.dist_eq, hnorm_xr] at hlt
          rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · have hgk0 : gk x = 0 := prodBump_eq_zero_of_lt_norm hδ_k_pos (not_le.mp hx)
          simp only [hgk0, zero_mul, sub_self, norm_zero, le_refl]
      have hle_o := norm_integral_le_of_norm_le
        ((gk.integrable (μ := volume)).norm.mul_const ((ε / 4) / W_r))
        (Eventually.of_forall hpt_osc)
      rwa [integral_mul_const, hgk_norm1, one_mul] at hle_o
    have hfac_osc : fac_r * ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
        (D_rad r : ℂ)‖ ≤ ε / 4 := by
      have hfac_le_W : fac_r ≤ W_r := by dsimp [W_r]; linarith
      calc fac_r * ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) -
              (D_rad r : ℂ)‖
          ≤ W_r * ((ε / 4) / W_r) :=
            mul_le_mul hfac_le_W hosc_le (norm_nonneg _) hW_r_pos.le
        _ = ε / 4 := mul_div_cancel₀ (ε / 4) hW_r_pos.ne'
    rw [Real.dist_eq, sub_zero]
    have htri : |D_rad r| ≤
        ‖∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)‖ +
        ‖(∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) - (D_rad r : ℂ)‖ := by
      have hn : |D_rad r| = ‖(D_rad r : ℂ)‖ := (Complex.norm_real (D_rad r)).symm
      rw [hn]
      simpa [sub_sub_cancel] using
        norm_sub_le (∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ))
          ((∫ x : SpacetimeN 2, gk x * (D_rad (euclidNorm4 (x 0 - x 1)) : ℂ)) - (D_rad r : ℂ))
    have hmul_tri := mul_le_mul_of_nonneg_left htri hfac_nn
    rw [mul_add] at hmul_tri
    rw [abs_mul, abs_of_nonneg hfac_nn]
    linarith

/-! ## Section 2. The two-loop matching gives the two-loop law (`CLM2`) -/

/-- The logarithm of the two-loop law at the scale `Λ`. -/
def twoLoopLog (κ Λ r : ℝ) : ℝ :=
  Real.log (1 / (Λ * r)) + κ * Real.log (Real.log (1 / (Λ * r)))

/-- The weight of the two-loop matching: `r ^ 8` times the cube of the two-loop logarithm. -/
def twoLoopMatchWeight (κ Λ r : ℝ) : ℝ := r ^ 8 * |twoLoopLog κ Λ r| ^ 3

theorem twoLoopMatchWeight_nonneg (κ Λ r : ℝ) : 0 ≤ twoLoopMatchWeight κ Λ r := by
  unfold twoLoopMatchWeight
  positivity

section TwoLoopLaw

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`CLM2`.**  If a radial function matches the two-loop model at the scale `Λ` with the weight
    `r ^ 8 |ℓ(r)| ^ 3`, `ℓ` the two-loop logarithm, it has the two-loop law of the correlator
    coupling at the scale `Λ`. -/
theorem corrTwoLoopAsymptotic_of_weighted_twoLoop_match
    {c_AF Λ : ℝ} (hc : 0 < c_AF) (hΛ : 0 < Λ) {tp : ℝ → ℝ}
    (hmatch : Tendsto (fun r : ℝ ↦ twoLoopMatchWeight (twoLoopRatio4D G L) Λ r *
        (tp r - twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    CorrTwoLoopAsymptotic4D G L c_AF Λ tp := by
  have hc₁ : 0 < oneLoopBetaSlope4D G L := oneLoopBetaSlope4D_pos G L
  have hκ : twoLoopRatio4D G L = 51 / 121 := twoLoopRatio4D_eq G L
  have habs0 : Tendsto (fun r : ℝ ↦ |twoLoopMatchWeight (twoLoopRatio4D G L) Λ r *
        (tp r - twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r)|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h := hmatch.abs
    rwa [abs_zero] at h
  have hbound : Tendsto (fun r : ℝ ↦ 2 * oneLoopBetaSlope4D G L / c_AF *
      |twoLoopMatchWeight (twoLoopRatio4D G L) Λ r *
        (tp r - twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r)|)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h := habs0.const_mul (2 * oneLoopBetaSlope4D G L / c_AF)
    rwa [mul_zero] at h
  have hsmall : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |twoLoopMatchWeight (twoLoopRatio4D G L) Λ r *
        (tp r - twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r)| < c_AF / 2 :=
    habs0.eventually (gt_mem_nhds (half_pos hc))
  unfold CorrTwoLoopAsymptotic4D
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_log_inv_scale_nhdsGT hΛ).eventually_gt_atTop 1, hsmall] with r hr hx hg
  have hr0 : (0 : ℝ) < r := hr
  replace hx : 1 < Real.log (1 / (Λ * r)) := hx
  rw [Real.norm_eq_abs]
  have hlogx : 0 < Real.log (Real.log (1 / (Λ * r))) := Real.log_pos hx
  have hr8 : 0 < r ^ 8 := pow_pos hr0 8
  -- the two-loop logarithm at r
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℝ, ℓ = twoLoopLog (twoLoopRatio4D G L) Λ r := ⟨_, rfl⟩
  have hℓ_eq : ℓ = Real.log (1 / (Λ * r)) + 51 / 121 * Real.log (Real.log (1 / (Λ * r))) := by
    rw [hℓ_def]
    unfold twoLoopLog
    rw [hκ]
  have hℓ1 : 1 < ℓ := by
    rw [hℓ_eq]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 51 / 121) hlogx]
  have hℓ0 : 0 < ℓ := by linarith
  have hW : twoLoopMatchWeight (twoLoopRatio4D G L) Λ r = r ^ 8 * ℓ ^ 3 := by
    unfold twoLoopMatchWeight
    rw [← hℓ_def, abs_of_pos hℓ0]
  have hM : twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r = c_AF / (r ^ 8 * ℓ ^ 2) := by
    rw [hℓ_def]
    rfl
  rw [hW, hM] at hg ⊢
  -- the value of the function at r
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = tp r := ⟨_, rfl⟩
  rw [← ht_def] at hg ⊢
  have hden : r ^ 8 * ℓ ^ 2 ≠ 0 := mul_ne_zero hr8.ne' (pow_ne_zero 2 hℓ0.ne')
  have hmod : r ^ 8 * ℓ ^ 3 * (c_AF / (r ^ 8 * ℓ ^ 2)) = c_AF * ℓ := by
    rw [mul_div_assoc', div_eq_iff hden]
    ring
  have hgval : r ^ 8 * ℓ ^ 3 * (t - c_AF / (r ^ 8 * ℓ ^ 2)) = r ^ 8 * ℓ ^ 3 * t - c_AF * ℓ := by
    rw [mul_sub, hmod]
  rw [hgval] at hg ⊢
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = r ^ 8 * ℓ ^ 3 * t - c_AF * ℓ := ⟨_, rfl⟩
  rw [← hg_def] at hg ⊢
  -- the relative defect eta
  have hcℓ : 0 < c_AF * ℓ := mul_pos hc hℓ0
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = g / (c_AF * ℓ) := ⟨_, rfl⟩
  have hη_abs : |η| = |g| / (c_AF * ℓ) := by rw [hη_def, abs_div, abs_of_pos hcℓ]
  have hη_half : |η| ≤ 1 / 2 := by
    rw [hη_abs, div_le_iff₀ hcℓ]
    nlinarith [mul_pos hc (sub_pos.mpr hℓ1)]
  have h1η : (1 + η) * c_AF = r ^ 8 * ℓ ^ 2 * t := by
    have h1 : η * (c_AF * ℓ) = g := by rw [hη_def, div_mul_cancel₀ g hcℓ.ne']
    have h2 : (1 + η) * c_AF * ℓ = (r ^ 8 * ℓ ^ 2 * t) * ℓ := by
      have h3 : (1 + η) * c_AF * ℓ = c_AF * ℓ + η * (c_AF * ℓ) := by ring
      rw [h3, h1, hg_def]
      ring
    exact mul_right_cancel₀ hℓ0.ne' h2
  have hη_lo : 1 / 2 ≤ 1 + η := by linarith [(abs_le.mp hη_half).1]
  have hrt : 0 < r ^ 8 * t := by
    have hpos : 0 < (r ^ 8 * t) * ℓ ^ 2 := by
      have h4 : (r ^ 8 * t) * ℓ ^ 2 = (1 + η) * c_AF := by rw [h1η]; ring
      rw [h4]
      exact mul_pos (by linarith) hc
    exact (mul_pos_iff_of_pos_right (pow_pos hℓ0 2)).mp hpos
  have hquot : c_AF / (r ^ 8 * t) = ℓ ^ 2 / (1 + η) := by
    rw [div_eq_div_iff hrt.ne' (by linarith : (1 : ℝ) + η ≠ 0)]
    have h5 : c_AF * (1 + η) = (1 + η) * c_AF := by ring
    rw [h5, h1η]
    ring
  -- the square root
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt (1 + η) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 1 + η := by rw [hs_def]; exact Real.sq_sqrt (by linarith)
  have hs_half : 1 / 2 ≤ s := by
    rw [hs_def]
    refine (Real.le_sqrt' (by norm_num)).mpr ?_
    rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
    linarith
  have hs0 : 0 < s := by linarith
  have hsqrt : Real.sqrt (c_AF / (r ^ 8 * t)) = ℓ / s := by
    rw [hquot, Real.sqrt_div (sq_nonneg ℓ), Real.sqrt_sq hℓ0.le, hs_def]
  have hexpr : corrBeta4D G L c_AF tp r - oneLoopBetaSlope4D G L * Real.log (1 / (Λ * r)) -
      oneLoopBetaSlope4D G L * twoLoopRatio4D G L * Real.log (Real.log (1 / (Λ * r))) =
      oneLoopBetaSlope4D G L * ℓ * (1 / s - 1) := by
    unfold corrBeta4D
    rw [← ht_def, hsqrt, hκ, hℓ_eq]
    ring
  rw [hexpr]
  -- the bound of 1 / s - 1 by twice the defect
  have hone : (1 / s - 1) * s = 1 - s := by
    rw [sub_mul, one_div, inv_mul_cancel₀ hs0.ne', one_mul]
  have hkey : (1 / s - 1) * (s * (1 + s)) = -η := by
    have h6 : (1 / s - 1) * (s * (1 + s)) = ((1 / s - 1) * s) * (1 + s) := by ring
    rw [h6, hone]
    linear_combination -hs2
  have hss : 1 / 2 ≤ s * (1 + s) := by nlinarith
  have hss_pos : 0 < s * (1 + s) := by linarith
  have habs_eq : |1 / s - 1| * (s * (1 + s)) = |η| := by
    have h7 : |1 / s - 1| * (s * (1 + s)) = |(1 / s - 1) * (s * (1 + s))| := by
      rw [abs_mul, abs_of_pos hss_pos]
    rw [h7, hkey, abs_neg]
  have hbd : |1 / s - 1| ≤ 2 * |η| := by
    nlinarith [mul_nonneg (abs_nonneg (1 / s - 1)) (sub_nonneg.mpr hss)]
  have hℓη : ℓ * |η| = |g| / c_AF := by
    rw [hη_abs, mul_div_assoc', div_eq_div_iff hcℓ.ne' hc.ne']
    ring
  calc |oneLoopBetaSlope4D G L * ℓ * (1 / s - 1)|
      = oneLoopBetaSlope4D G L * ℓ * |1 / s - 1| := by
        rw [abs_mul, abs_of_pos (mul_pos hc₁ hℓ0)]
    _ ≤ oneLoopBetaSlope4D G L * ℓ * (2 * |η|) :=
        mul_le_mul_of_nonneg_left hbd (mul_pos hc₁ hℓ0).le
    _ = 2 * oneLoopBetaSlope4D G L / c_AF * |g| := by
        have h8 : oneLoopBetaSlope4D G L * ℓ * (2 * |η|) =
            2 * oneLoopBetaSlope4D G L * (ℓ * |η|) := by ring
        rw [h8, hℓη]
        ring

end TwoLoopLaw

/-! ## Section 3. The class of models is not empty (`CLM3`) -/

/-- The two-loop model cut at the radius `r₁`: its value at `min r r₁`. -/
def twoLoopModelCut (c_AF κ Λ r₁ r : ℝ) : ℝ := twoLoopModelRadial c_AF κ Λ (min r r₁)

/-- The cut model equals the two-loop model near `0`. -/
theorem twoLoopModelCut_eventuallyEq (c_AF κ Λ : ℝ) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      twoLoopModelCut c_AF κ Λ r₁ r = twoLoopModelRadial c_AF κ Λ r := by
  have h : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < r₁ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr₁)
  filter_upwards [h] with r hr
  unfold twoLoopModelCut
  rw [min_eq_left hr.le]

/-- Below the radius `e⁻¹ / Λ` the logarithm `log (1 / (Λ r))` is at least `1`. -/
theorem one_le_log_inv_scale_min {Λ : ℝ} (hΛ : 0 < Λ) {r : ℝ} (hr : 0 < r) :
    1 ≤ Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))) := by
  have hs_pos : 0 < min r (Real.exp (-1) / Λ) := lt_min hr (div_pos (Real.exp_pos _) hΛ)
  have hprod_pos : 0 < Λ * min r (Real.exp (-1) / Λ) := mul_pos hΛ hs_pos
  have hs_le : Λ * min r (Real.exp (-1) / Λ) ≤ Real.exp (-1) := by
    calc Λ * min r (Real.exp (-1) / Λ) ≤ Λ * (Real.exp (-1) / Λ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ.le
      _ = Real.exp (-1) := mul_div_cancel₀ _ hΛ.ne'
  rw [one_div, Real.log_inv, le_neg]
  calc Real.log (Λ * min r (Real.exp (-1) / Λ)) ≤ Real.log (Real.exp (-1)) :=
        Real.log_le_log hprod_pos hs_le
    _ = -1 := Real.log_exp (-1)

/-- The two-loop model cut at the radius `e⁻¹ / Λ` is continuous on `(0, ∞)`. -/
theorem continuousOn_twoLoopModelCut (c_AF : ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 < Λ) :
    ContinuousOn (twoLoopModelCut c_AF κ Λ (Real.exp (-1) / Λ)) (Set.Ioi 0) := by
  have hs_c : Continuous fun r : ℝ ↦ min r (Real.exp (-1) / Λ) :=
    continuous_id.min continuous_const
  have hs_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < min r (Real.exp (-1) / Λ) := fun r hr ↦
    lt_min hr (div_pos (Real.exp_pos _) hΛ)
  have hu_c : ContinuousOn (fun r : ℝ ↦ Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))))
      (Set.Ioi 0) := by
    refine ContinuousOn.log ?_ fun r hr ↦ (one_div_pos.mpr (mul_pos hΛ (hs_pos r hr))).ne'
    exact continuousOn_const.div (continuous_const.mul hs_c).continuousOn
      fun r hr ↦ (mul_pos hΛ (hs_pos r hr)).ne'
  have hlu_c : ContinuousOn
      (fun r : ℝ ↦ Real.log (Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))))) (Set.Ioi 0) :=
    hu_c.log fun r hr ↦ (lt_of_lt_of_le one_pos (one_le_log_inv_scale_min hΛ hr)).ne'
  have hℓ_c : ContinuousOn (fun r : ℝ ↦ Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))) +
      κ * Real.log (Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))))) (Set.Ioi 0) :=
    hu_c.add (continuousOn_const.mul hlu_c)
  change ContinuousOn (fun r : ℝ ↦ c_AF / ((min r (Real.exp (-1) / Λ)) ^ 8 *
    (Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))) +
      κ * Real.log (Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))))) ^ 2)) (Set.Ioi 0)
  refine continuousOn_const.div (((hs_c.pow 8).continuousOn).mul (hℓ_c.pow 2)) fun r hr ↦ ?_
  have hu1 := one_le_log_inv_scale_min hΛ (Set.mem_Ioi.mp hr)
  have hlog_nn := Real.log_nonneg hu1
  have hℓ_pos : 0 < Real.log (1 / (Λ * min r (Real.exp (-1) / Λ))) +
      κ * Real.log (Real.log (1 / (Λ * min r (Real.exp (-1) / Λ)))) := by
    linarith [mul_nonneg hκ hlog_nn]
  exact mul_ne_zero (pow_ne_zero 8 (hs_pos r hr).ne') (pow_ne_zero 2 hℓ_pos.ne')

/-- **`CLM3`.**  There is a model continuous on `(0, ∞)` that equals the two-loop model at the
    scale `Λ` near `0`. -/
theorem exists_continuous_cut_twoLoopModel (c_AF : ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : 0 < Λ) :
    ∃ mdl : ℝ → ℝ, ContinuousOn mdl (Set.Ioi 0) ∧
      ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), mdl r = twoLoopModelRadial c_AF κ Λ r :=
  ⟨twoLoopModelCut c_AF κ Λ (Real.exp (-1) / Λ), continuousOn_twoLoopModelCut c_AF hκ hΛ,
    twoLoopModelCut_eventuallyEq c_AF κ Λ (div_pos (Real.exp_pos _) hΛ)⟩

/-! ## Section 4. The clause of the limit, on any schedule (`CLM4`), and its scale (`CLM5`) -/

/-- **`CLM4`.**  The correlator-typed clause JW-2 of the limit core, from the arguments of the
    library's builder without `hTwoLoop`: the leading matching `hLat_af` and the two-loop matching
    `hLat_af2` of the lattice site two-point functions.  No relation between `β_lat` and `a_lat`
    is asked. -/
def correlatorAFClause_of_offDiag_lattice_twoLoopMatch
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (mdl₂ : ℝ → ℝ) (hmdl₂_cont : ContinuousOn mdl₂ (Set.Ioi 0))
    (hmdl₂_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r)
    (hLat_af2 : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂) :
    CorrelatorAsymptoticFreedomClause4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal
        hEuclid hgap) where
  Λ_YM := Λ_YM
  hΛ_YM_pos := hΛ_pos
  c_AF := c_AF
  hc_AF_pos := hc_AF
  vac1 := 0
  hSchwinger1_const := fun f ↦ hSchw1_zero f
  twoPointRadial := twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
  hTwoPointRadial_cont := continuousOn_twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal
  hTwoPoint_conn_schwinger_rep := fun F ↦ by
    rw [zero_pow two_ne_zero, zero_mul, sub_zero]
    exact schwinger2_eq_integral_twoPointRadial hC₀ hlaws ho4 hreal F
  hShortDistance_af_limit := by
    have hmod := cAFCube_and_twoPointRadialAF_laws (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup one_pos hc_AF
    have hdiff := radial_weighted_model_tendsto_of_lattice_siteCorr L N_lat hN_pos a_lat β_lat
      φ_lat S hLattice_origin hC₀ hlaws ho4 hreal (twoPointRadialAF c_AF)
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2) hmod.2.2.2.2.2.2.2.2.2.2.1
      (fun r _ ↦ by positivity) hLat_af
    have hsum := hdiff.add hmod.2.2.2.2.2.2.2.2.2.2.2
    rw [zero_add] at hsum
    exact hsum.congr fun r ↦ by ring
  hCorrBeta_twoLoop_asymptotic := by
    have hdiff := radial_weighted_model_tendsto_of_lattice_siteCorr L N_lat hN_pos a_lat β_lat
      φ_lat S hLattice_origin hC₀ hlaws ho4 hreal mdl₂
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) hmdl₂_cont
      (fun r _ ↦ twoLoopMatchWeight_nonneg _ _ r) hLat_af2
    refine corrTwoLoopAsymptotic_of_weighted_twoLoop_match G L hc_AF hΛ_pos (hdiff.congr' ?_)
    filter_upwards [hmdl₂_eq] with r hr
    rw [hr]

/-- **`CLM5`.**  Two two-loop matchings of the lattice site two-point functions of one sequence of
    lattices, at the scales `Λ` and `Λ'`, have `Λ' = Λ`: the scale is read from the lattices. -/
theorem lattice_twoLoop_match_scale_unique
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        have : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {c_AF Λ Λ' : ℝ} (hc_AF : 0 < c_AF) (hΛ : 0 < Λ) (hΛ' : 0 < Λ')
    (mdl mdl' : ℝ → ℝ) (hmdl_cont : ContinuousOn mdl (Set.Ioi 0))
    (hmdl'_cont : ContinuousOn mdl' (Set.Ioi 0))
    (hmdl_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ r)
    (hmdl'_eq : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl' r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ' r)
    (h : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ) mdl)
    (h' : LatticeTwoPointMatch L N_lat hN_pos a_lat β_lat φ_lat
      (twoLoopMatchWeight (twoLoopRatio4D G L) Λ') mdl') :
    Λ' = Λ := by
  have h1 := radial_weighted_model_tendsto_of_lattice_siteCorr L N_lat hN_pos a_lat β_lat
    φ_lat S hLattice_origin hC₀ hlaws ho4 hreal mdl
    (twoLoopMatchWeight (twoLoopRatio4D G L) Λ) hmdl_cont
    (fun r _ ↦ twoLoopMatchWeight_nonneg _ _ r) h
  have h2 := radial_weighted_model_tendsto_of_lattice_siteCorr L N_lat hN_pos a_lat β_lat
    φ_lat S hLattice_origin hC₀ hlaws ho4 hreal mdl'
    (twoLoopMatchWeight (twoLoopRatio4D G L) Λ') hmdl'_cont
    (fun r _ ↦ twoLoopMatchWeight_nonneg _ _ r) h'
  have hc1 : CorrTwoLoopAsymptotic4D G L c_AF Λ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) := by
    refine corrTwoLoopAsymptotic_of_weighted_twoLoop_match G L hc_AF hΛ (h1.congr' ?_)
    filter_upwards [hmdl_eq] with r hr
    rw [hr]
  have hc2 : CorrTwoLoopAsymptotic4D G L c_AF Λ' (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) := by
    refine corrTwoLoopAsymptotic_of_weighted_twoLoop_match G L hc_AF hΛ' (h2.congr' ?_)
    filter_upwards [hmdl'_eq] with r hr
    rw [hr]
  exact corrTwoLoop_scale_unique G L hΛ hΛ' hc1 hc2

end

end Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
