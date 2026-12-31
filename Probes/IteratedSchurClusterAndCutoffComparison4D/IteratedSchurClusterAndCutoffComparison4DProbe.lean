/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-!
# Known answers `K1`–`K4` for `Aperanton.IteratedSchurClusterAndCutoffComparison4D`

Staked on `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 39.2 (`623efd154f`), before this file was written:

1. `K1` (`k1_faithful_cellCustom_and_twoLoop_dichotomy`): `SUNGroup 3` cell-custom Mayer sum
   conservation and `Nc`-uniform Peierls bound, `SUNGroup 2` (`δ = 4`) / `SUNGroup 3` (`δ = 6`)
   `16^s` two-loop union-bound divergence, and `dyadic_wrapping_remainder_superexp_decay`.
2. `K2` (`k2_hermitianInvSqrt_chebyshev_and_whiteNoise_kp`): `hermitianInvSqrt` inverse-square
   identity, Demko–Moss–Smith Chebyshev off-diagonal decay, `nonTreeHessMat_invSqrt_sharp_decay`
   at `aBlockUV`, `whiteNoise_trunc_expect_mul_disjoint`, and `kp_localRange_pinned_banach_le`.
3. `K3` (`k3_generalAmplitudeTube_wilson_guard_and_splr4_routing`):
   `generalAmplitudeTube_defect_close_to_dressed`,
   `generalAmplitudeFaithfulBall_two_sided_wilson_guard`, and
   `multistep_reblock_routing_to_coupledL1` at `sharpReblockPatchRadius = 417`.
4. `K4` (`k4_lipschitz_twoDepth_comparison_and_finerDepth_cold`):
   `dressedSwapDefect4D_lipschitz_in_params`, `twoDepth_matched_exit_swapDefect_diff_le`, and
   `finerDepth_cold_and_cubic_of_refDepth_cold` on `SUNGroup 3`.
-/

set_option autoImplicit false

namespace Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D

open Filter Set MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D

/-- `K1`: `SUNGroup 3` cell-custom Mayer Peierls suppression, `SUNGroup 2` / `SUNGroup 3`
    two-loop `16^s` union-bound divergence, and `2^s` wrapping super-exponential decay. -/
theorem k1_faithful_cellCustom_and_twoLoop_dichotomy
    (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)]
    {M₀ : ℕ} {κ δ_max β_cross : ℝ}
    (hδ : 0 ≤ δ_max) (hκM : 8 * Real.log 2 ≤ κ * (M₀ : ℝ))
    (hβc : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 3 (by decide)) ≤ β_cross)
    (s : ℕ) :
    let F₂ := sunFaithfulGaugeCarrier 2 (by decide)
    let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
    (∃ C_rate : ℝ, 0 < C_rate ∧
      (∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
          (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (δ a : ℝ)
          {w : (Link4D Nf → SUNGroup 3) → ℝ}, Continuous w →
          ∀ V : Link4D Nc → SUNGroup 3,
            (∑ Λ : Finset (Site4D Nc),
                cellCustomPolymerWeight (SUNGroup 3) F₃.wilsonPlaq δ a hNf w Λ V) =
              stepStapledWeight (SUNGroup 3) (Nf := Nf) (Nc := Nc) F₃.wilsonPlaq a w V) ∧
      (∀ {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
          (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ}, 1 ≤ β →
          ∀ (δ : ℝ) (x : Site4D Nc),
            wilsonProb4D (SUNGroup 3) F₃.wilsonPlaq β Nf
                {U | cellCustomSmallFieldInd F₃.wilsonPlaq δ hNf x U = 0} ≤
              96 * C_rate * β ^ (8 * Module.finrank ℝ F₃.lieAlg) * Real.exp (-(β * δ)))) ∧
    faithfulOneLoopSlope F₂ * 4 < 4 ∧
    faithfulOneLoopSlope F₃ * 6 < 4 ∧
    Tendsto (fun k : ℕ ↦
      (Fintype.card (Site4D (dyadicTorusSeq N₀ k)) : ℝ) *
        Real.exp (-(faithfulTwoLoopBetaSchedule F₃ β_cross (fun _ ↦ 0) k * 6)))
      atTop atTop ∧
    (Fintype.card (Site4D (dyadicTorusSeq N₀ s)) : ℝ) * δ_max *
        Real.exp (-κ * ((2 ^ s * M₀ : ℕ) : ℝ)) ≤
      (Fintype.card (Site4D N₀) : ℝ) * δ_max *
        Real.exp (-κ * (M₀ : ℝ) / 2 - 2 * (s : ℝ)) := by
  intro F₂ F₃
  obtain ⟨C_rate, hC_pos, hmayer, hpeierls, _⟩ :=
    faithful_cellCustom_mayer_partition_and_peierls_le (SUNGroup 3) F₃
  obtain ⟨hdiv, hsl2, hsl3⟩ := twoLoop_global_union_diverges_of_slope_mul_lt_four
  exact ⟨⟨C_rate, hC_pos, hmayer, hpeierls⟩, hsl2, hsl3,
    hdiv F₃ N₀ hβc (by norm_num) hsl3,
    dyadic_wrapping_remainder_superexp_decay N₀ hδ hκM s⟩

/-- `K2`: `hermitianInvSqrt` spectral inverse-square identity, Demko–Moss–Smith Chebyshev decay,
    `nonTreeHessMat_invSqrt_sharp_decay` at `aBlockUV`, `Measure.pi` white-noise factorization,
    and `Nc`-uniform local-range Kotecký–Preiss Banach bound. -/
theorem k2_hermitianInvSqrt_chebyshev_and_whiteNoise_kp
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hSymm : H.IsSymm)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hle : c_lo ≤ c_hi)
    (hco : ∀ v : I → ℝ, c_lo * (∑ p : I, (v p) ^ 2) ≤ quadFormMat H v)
    (hub : ∀ v : I → ℝ, quadFormMat H v ≤ c_hi * (∑ p : I, (v p) ^ 2))
    (dNat : I → I → ℕ) (hd_self : ∀ p : I, dNat p p = 0)
    (hd_tri : ∀ p q r : I, dNat p r ≤ dNat p q + dNat q r)
    (hrange : ∀ p q : I, 1 < dNat p q → H p q = 0)
    (i₀ j₀ : I)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {β : ℝ} (hβ : 0 < β)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ_E : Measure E) [IsProbabilityMeasure μ_E]
    (G_mat : Matrix (Site4D Nc × CellNonTreeIdx) (Site4D Nc × CellNonTreeIdx) ℝ)
    (R_cut L_int : ℕ)
    {f : Site4D Nc → (Site4D Nc × CellNonTreeIdx → E) → ℝ}
    (hf_loc : ∀ (x : Site4D Nc) (φ₁ φ₂ : Site4D Nc × CellNonTreeIdx → E),
      (∀ p : Site4D Nc × CellNonTreeIdx, torusPairDist4D x p.1 ≤ 1 → φ₁ p = φ₂ p) →
        f x φ₁ = f x φ₂)
    (hf_meas : ∀ x : Site4D Nc,
      Measurable (fun ζ : Site4D Nc × CellNonTreeIdx → E ↦
        f x (truncWhiteNoiseMap G_mat R_cut ζ)))
    {M α κ ε_cell : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hκ : 0 ≤ κ) (hε : 0 ≤ ε_cell)
    (hf_bdd : ∀ (x : Site4D Nc) (ζ : Site4D Nc × CellNonTreeIdx → E),
      |f x (truncWhiteNoiseMap G_mat R_cut ζ)| ≤ M)
    {A B : Finset (Site4D Nc)}
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 2 * R_cut + 3 ≤ torusPairDist4D x y)
    (Φ : Finset (Site4D Nc) → ℂ)
    (hpin : ∀ y : Site4D Nc,
      (∑ γ ∈ Finset.univ.filter (fun γ : Finset (Site4D Nc) ↦ y ∈ γ),
        ‖Φ γ‖ * Real.exp (α * (γ.card : ℝ) + κ * (torusSpan4D Nc γ : ℝ))) ≤ ε_cell)
    (hsmall : ((2 * L_int + 2 : ℕ) : ℝ) ^ 4 * ε_cell ≤ α) (k : ℕ) :
    hermitianInvSqrt H hSymm * hermitianInvSqrt H hSymm = H⁻¹ ∧
    |(hermitianInvSqrt H hSymm) i₀ j₀| ≤
      (1 / Real.sqrt c_lo) * Real.exp (-demkoMossSmithRate c_lo c_hi * (dNat i₀ j₀ : ℝ)) ∧
    (1 / 150 : ℝ) ≤ 2 * sharpNonTreeCTRate aBlockUV ∧
    (∫ ζ, (∏ z ∈ A ∪ B, f z (truncWhiteNoiseMap G_mat R_cut ζ))
        ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) =
      (∫ ζ, (∏ x ∈ A, f x (truncWhiteNoiseMap G_mat R_cut ζ))
          ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) *
        (∫ ζ, (∏ y ∈ B, f y (truncWhiteNoiseMap G_mat R_cut ζ))
          ∂(Measure.pi fun _ : Site4D Nc × CellNonTreeIdx ↦ μ_E)) ∧
    polymerBanachNorm κ (torusSpan4D Nc)
        (fun γ ↦ if (0 : Site4D Nc) ∈ γ then
          (1 / (γ.card : ℝ)) * kpMajorant (localRangePolymerSystem Nc L_int α hα.le) Φ k γ
        else 0) ≤ ε_cell := by
  have haUV : 0 < aBlockUV := by unfold aBlockUV; norm_num
  exact ⟨(hermitianInvSqrt_symm_and_sq_eq_inv H hSymm hc_lo hco).2.1,
    hermitianInvSqrt_chebyshev_exp_decay H hSymm hc_lo hle hco hub dNat hd_self hd_tri hrange
      i₀ j₀,
    (nonTreeHessMat_invSqrt_sharp_decay (Nc := Nc) haUV hβ).2.2.2,
    (whiteNoise_trunc_expect_mul_disjoint μ_E G_mat R_cut hf_loc hf_meas hM hf_bdd hsep).1,
    (kp_localRange_pinned_banach_le L_int hα hκ hε Φ hpin hsmall).2 k⟩

/-- `K3`: General-`B_Φ` coupled `L¹` defect closeness, two-sided hot-Wilson guard, and `m`-step
    `SPLR4` routing at `sharpReblockPatchRadius = 417`. -/
theorem k3_generalAmplitudeTube_wilson_guard_and_splr4_routing
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M₀ : ℕ} [NeZero M₀]
    {N₀ Nf : Fin 4 → ℕ} [∀ μ, NeZero (N₀ μ)] [∀ μ, NeZero (Nf μ)]
    {β_lo β_hi C_rect B_Φ η_wrap η_l1 δ_max : ℝ}
    (hβ_lo0 : 0 ≤ β_lo) (hC_rect : 0 ≤ C_rect) (hB_Φ : 0 ≤ B_Φ)
    (hwrap_nn : 0 ≤ η_wrap) (hl1_nn : 0 ≤ η_l1) (hl1_le : η_l1 ≤ 1 / 4)
    (T : CoupledL1SchurTheory G sharpReblockPatchRadius M₀)
    (htube : InGeneralAmplitudeCoupledTube G sharpReblockPatchRadius
      β_lo β_hi C_rect B_Φ η_wrap η_l1 T)
    (hN₀ : ∀ μ : Fin 4, 3 * sharpReblockPatchRadius + 1 ≤ N₀ μ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * N₀ μ)
    (m L_wrap : ℕ) (hδ : 0 ≤ δ_max)
    (K_step : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq N₀ s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ : Finset (Site4D (dyadicTorusSeq N₀ s)),
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq N₀ s)) (ΔK s) ≤ δ_max)
    (W : Finset (Site4D Nf) → (Link4D N₀ → G) → ℝ)
    (K_fine : Finset (Site4D Nf) → ℝ)
    (hWK : ∀ (γ : Finset (Site4D Nf)) (V : Link4D N₀ → G), |W γ V| ≤ |K_fine γ|)
    (hloc : ∀ (γ : Finset (Site4D Nf)) (V₁ V₂ : Link4D N₀ → G),
      (coarsePolymerProj hNf γ).Nonempty →
      torusSpan4D N₀ (coarsePolymerProj hNf γ) ≤ sharpReblockPatchRadius →
      patchAt4D sharpReblockPatchRadius V₁
          (anchorSite4D sharpReblockPatchRadius (coarsePolymerProj hNf γ)) =
        patchAt4D sharpReblockPatchRadius V₂
          (anchorSite4D sharpReblockPatchRadius (coarsePolymerProj hNf γ)) →
      W γ V₁ = W γ V₂)
    (hshift : ∀ (v : Site4D N₀) (γ : Finset (Site4D Nf)) (V : Link4D N₀ → G),
      W (equivShiftFinePolymer hNf v γ) V = W γ (fun e ↦ V (e.1 + v, e.2))) :
    |GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ -
        dressedSwapDefect4D G T.s_plaq T.β_eff T.c_rect M₀
          (localPatchAction4D T.Φ_loc) (localPatchAction4D T.Φ_loc)| ≤
      4 * η_wrap + 8 * η_l1 ∧
    (∃ β_hot : ℝ, ∀ β : ℝ, β_hot < β → 0 ≤ β →
      GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β ∉
        GeneralAmplitudeFaithfulBall G F sharpReblockPatchRadius
          β_lo β_hi C_rect B_Φ η_wrap η_l1 M₀) ∧
    |∑ Γ_c ∈ Finset.univ.filter (fun Γ : Finset (Site4D N₀) ↦ L_wrap ≤ torusSpan4D N₀ Γ),
        K_step 0 Γ_c| ≤
      2 * δ_max * Real.exp (-(sharpNonTreeCTRate aBlockUV / 2) * (L_wrap : ℝ)) := by
  have hroute := multistep_reblock_routing_to_coupledL1
    (r₀ := sharpReblockPatchRadius) hN₀ hNf m hδ K_step ΔK hK_top hstep_pt hΔ_bd
    W K_fine hWK hloc hshift
  exact ⟨(generalAmplitudeTube_defect_close_to_dressed G hwrap_nn hl1_nn hl1_le T htube).1,
    (generalAmplitudeFaithfulBall_two_sided_wilson_guard G F sharpReblockPatchRadius
      hβ_lo0 hC_rect hB_Φ hwrap_nn hl1_nn hl1_le M₀).2,
    hroute.2.2.2.2.2 L_wrap⟩

/-- `K4`: Coarse-only Lipschitz bound, relative two-depth cutoff comparison (`§49.1`), and
    reference-depth coldness + `cubicDefect ≤ 1 / 120` transfer on `SUNGroup 3`. -/
theorem k4_lipschitz_twoDepth_comparison_and_finerDepth_cold
    {r₀ M₀ N K : ℕ} [NeZero M₀]
    {β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N : ℝ}
    {β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K δ_Φ : ℝ}
    (hwrap_N : 0 ≤ η_wrap_N) (hl1_N : 0 ≤ η_l1_N) (hl1_N_le : η_l1_N ≤ 1 / 4)
    (hwrap_K : 0 ≤ η_wrap_K) (hl1_K : 0 ≤ η_l1_K) (hl1_K_le : η_l1_K ≤ 1 / 4)
    (T_N T_K : CoupledL1SchurTheory (SUNGroup 3) r₀ M₀)
    (hN_len : T_N.sharpnesses.length = N)
    (hK_len : T_K.sharpnesses.length = K)
    (hs_N : T_N.s_plaq = (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq)
    (hs_K : T_K.s_plaq = (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq)
    (htube_N : InGeneralAmplitudeCoupledTube (SUNGroup 3) r₀
      β_lo_N β_hi_N C_rect_N B_Φ_N η_wrap_N η_l1_N T_N)
    (htube_K : InGeneralAmplitudeCoupledTube (SUNGroup 3) r₀
      β_lo_K β_hi_K C_rect_K B_Φ_K η_wrap_K η_l1_K T_K)
    (hδΦ : ∀ p : PatchLinkIdx r₀ → SUNGroup 3, |T_N.Φ_loc p - T_K.Φ_loc p| ≤ δ_Φ)
    (href_cold : swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq T_K.β_bare (2 ^ K * M₀) ≤ 1 / 160)
    (hbudget :
      (4 * η_wrap_N + 8 * η_l1_N) + (4 * η_wrap_K + 8 * η_l1_K) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (3 : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (3 : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) ≤ 1 / 160) :
    let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
    |dressedSwapDefect4D (SUNGroup 3) F₃.wilsonPlaq T_N.β_eff T_N.c_rect M₀
          (localPatchAction4D T_N.Φ_loc) (localPatchAction4D T_N.Φ_loc) -
        dressedSwapDefect4D (SUNGroup 3) F₃.wilsonPlaq T_K.β_eff T_K.c_rect M₀
          (localPatchAction4D T_K.Φ_loc) (localPatchAction4D T_K.Φ_loc)| ≤
      32 * (M₀ : ℝ) ^ 4 *
        (6 * (3 : ℝ) * |T_N.β_eff - T_K.β_eff| +
          12 * (3 : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) ∧
    |swapDefect4D (SUNGroup 3) F₃.wilsonPlaq T_N.β_bare (2 ^ N * M₀) -
        swapDefect4D (SUNGroup 3) F₃.wilsonPlaq T_K.β_bare (2 ^ K * M₀)| ≤
      (4 * η_wrap_N + 8 * η_l1_N) + (4 * η_wrap_K + 8 * η_l1_K) +
        32 * (M₀ : ℝ) ^ 4 *
          (6 * (3 : ℝ) * |T_N.β_eff - T_K.β_eff| +
            12 * (3 : ℝ) * |T_N.c_rect - T_K.c_rect| + δ_Φ) ∧
    swapDefect4D (SUNGroup 3) F₃.wilsonPlaq T_N.β_bare (2 ^ N * M₀) ≤ 1 / 80 ∧
    cubicDefect (SUNGroup 3) F₃.rep T_N.β_bare (8 * (2 ^ N * M₀)) ≤ 1 / 120 := by
  intro F₃
  have hlip := dressedSwapDefect4D_lipschitz_in_params (SUNGroup 3)
    F₃.continuous_wilsonPlaq (abs_charPlaq_le_dim (SUNGroup 3) F₃.rep)
    T_N.β_eff T_N.c_rect T_K.β_eff T_K.c_rect T_N.hΦ_cont T_K.hΦ_cont hδΦ M₀
  have hdiff := twoDepth_matched_exit_swapDefect_diff_le (SUNGroup 3) F₃
    hwrap_N hl1_N hl1_N_le hwrap_K hl1_K hl1_K_le T_N T_K hN_len hK_len hs_N hs_K
    htube_N htube_K hδΦ
  have hcold := finerDepth_cold_and_cubic_of_refDepth_cold (SUNGroup 3) F₃
    hwrap_N hl1_N hl1_N_le hwrap_K hl1_K hl1_K_le T_N T_K hN_len hK_len hs_N hs_K
    htube_N htube_K hδΦ href_cold hbudget
  exact ⟨hlip, hdiff, hcold.2.1, hcold.2.2⟩

end Aperanton.Probes.IteratedSchurClusterAndCutoffComparison4D
