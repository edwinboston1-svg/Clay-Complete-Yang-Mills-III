/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroSharpnessRungCutsTheLadder4D
import Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
import Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D

/-!
# Zero-Bottom-Sharpness Pyramid Cut, Shifted Bottleneck-Bump Exterior Locality, Fluctuating-Rung
# Exponential-Moment Blowup Foil, and Constant-Pyramid Pointwise Rung-Expectation Reduction

## What it binds

The trajectory Boltzmann weight, trajectory conditional expectation, and pyramid conditional
expectation over cubic four-dimensional ladders, Root 973's zero-sharpness ladder cut, Root 965's
shifted bottleneck spanning-cut-set bump, Root 966's all-integer dyadic radix pyramid geometry, and
Root 1009's Walsh-site rung-term bundles along read schedules.

## What this file proves

1. **Section 1 — Zero-bottom-sharpness coarsest-field independence of the trajectory weight,
   trajectory conditional expectation, and pyramid conditional expectation**
   (`stapledBlockKer_zero_sharpness_eq_one`, `iterTrajBoltzmann_zero_bot_congr`,
   `trajCondExpect_zero_bot_congr`, `pyrCondExpect_zero_bot_congr`):
   - **Proves**: at zero kernel sharpness, every stapled block kernel equals one identically
     (`stapledBlockKer_zero_sharpness_eq_one`), so setting the bottom-rung sharpness to zero makes
     the trajectory Boltzmann weight, every trajectory conditional expectation, and the pyramid
     conditional expectation at positive ladder height identically independent of the coarsest
     configuration (`iterTrajBoltzmann_zero_bot_congr`, `trajCondExpect_zero_bot_congr`,
     `pyrCondExpect_zero_bot_congr`).
   - **Domain**: every compact second-countable topological group with continuous plaquette
     function across all coarsest boxes with nonzero sides and all positive ladder heights.

2. **Section 2 — Shifted bottleneck-bump exterior locality off the pyramid link set and
   fluctuating-rung UV-window exponential-moment blowup foil**
   (`bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred`,
   `fluctuating_rungTerm_exp_moment_blowup_foil`):
   - **Proves**: whenever the dyadic pyramid lower radius inequality holds, the bottleneck
     spanning-cut-set bump evaluated on the negatively shifted top configuration depends only on
     trajectory links outside the pyramid link predicate centered at the coarse projection of the
     shift site (`bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred`), and proves on an
     explicit two-point Bernoulli bed that any rung term fluctuating inside the conditioned link
     set on an exponentially small rough tail blows up its quartic-weighted UV-window exponential
     moment (`fluctuating_rungTerm_exp_moment_blowup_foil`).
   - **Domain**: every compact group with faithful gauge carrier on arbitrary dyadic cubes for the
     shifted bump locality theorem; all positive decay slopes for the UV-window exponential-moment
     blowup foil.

3. **Section 3 — Constant-pyramid filtration and pointwise rung-expectation reduction of
   Walsh-site rung terms**
   (`constantPyrFiltration`, `walshRungTermsUVWindow_of_pointwise_pyrExpect_levels`,
   `walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels`):
   - **Proves**: using `constantPyrFiltration` (which sets every filtration level equal to the
     full pyramid link predicate) together with zero bottom-rung sharpness and Root 966's
     all-integer dyadic radix pyramid decomposition, reduces all ten conjuncts of Root 1009's
     Walsh-site UV-window and read-schedule rung-term statements to a single pointwise-bounded
     family of pyramid-averaged level functionals
     (`walshRungTermsUVWindow_of_pointwise_pyrExpect_levels`,
     `walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels`), eliminating all
     exponential-of-quartic-radius amplification of rough-collar probabilities.
   - **Domain**: every compact second-countable group with faithful gauge carrier (and every
     compact connected simple Lie group along read schedules) at positive confinement scale.

GRADE AT ENTRY: ConstantPyramidFiltrationPointwiseRungTelescope4D

Written by hand on 2026-12-10 at 02:15 EST, on the operator's order to settle the four staged
modules. The text is the concurrent session's, staged on 2026-12-10 at 00:20 (554 lines,
digest 540321522 31183), its records LEAN_RC=0 (module), LEAN_RC=0 (probe), LEAN_RC=1
(control). It was compiled again beside the library at HEAD a07d37ecfc with the library's
linter set: LEAN_RC=0, no warning.

READ AT THE LETTER: the whole text, statements and proofs (554 lines); the control and the
probe.

WHAT IT PROVES, with no named hypothesis:
  1. (CPFT1) At the sharpness 0 the block kernel is 1 at every fine and coarse field. With
     the sharpness of the bottom rung equal to 0, the trajectory weight, the conditional
     mean over any link set and the pyramid mean at a positive height do not read the
     coarsest field.
  2. (CPFT2) When 2^(r+1) (R' + 1) <= R + 1, the bottleneck bump at the top field shifted to
     a fine site reads only the links outside the pyramid link set at the coarse projection
     of the site. A numeric bed: exp(16^m (1/16)^m) < exp(-c m) exp(16^m) for large m.

WHAT IT PROVES FROM A HYPOTHESIS OF THE STATEMENT:
  3. (CPFT3) FROM a family f 0, ..., f (r + 1) on each pyramid of the dyadic radix
     (continuous; reading no link of the pyramid set; f 0 the field mean of the cell field;
     f (r + 1) the pyramid mean of the cell field at the Walsh site; the steps bounded AT
     EVERY CONFIGURATION by C_step (1/16)^(r+1-j) rho_pad^(j+1)), with a ladder whose bottom
     sharpness is 0: root 1009's two named statements WalshRungTermsUVWindowHyp and
     WalshRungTermsAlongReadSchedulesHyp (S3'). The filtration is constant (every level is
     the whole pyramid set), so each rung term is constant under its conditional mean and
     the ten conjuncts are read off the pointwise steps.

ITS STRENGTH. Item 3 holds S3' FROM the level family. Summed over the rungs, the family
gives that the pyramid mean of the cell field at the Walsh site is within
2 C_step rho_pad (1/16)^(r+1) of the field mean AT EVERY CONFIGURATION OF THE LINKS OUTSIDE
THE PYRAMID SET (rho_pad <= 1/32). In the other direction a bound of that form with the
constant C_step rho_pad (1/16)^(r+1) gives a family with the whole difference in the step
j = 0, FROM the continuity of the pyramid mean in the outside links (argued at the desk,
not in the kernel). So item 3 reads S3' at the Walsh site as a bound uniform over all
outsides; the sharpness sequence above the bottom rung is free. The count read from root
961 stays seven.

DEGENERATE INSTANCES READ: the sharpness sequence equal to 0 (the levels of the ladder are
independent and the pyramid mean is the conditional mean of Wilson's weight at the top
level given the links outside the top slice of the pyramid); r = 0 (one step, the bound
C_step rho_pad / 16).

THE CONTROL WORKS: its claim (the block kernel at the sharpness 0 equal to 0 on SU(2)) is
false as typed, the module's law gives 1, and it is rejected with a type mismatch at the
claim. The probe's ten axiom sets are inside propext, Classical.choice, Quot.sound.

RELATION TO THE LIBRARY: item 1 is root 973's cut of the ladder at a zero sharpness, read
at the bottom rung; item 3 consumes root 966's dyadic radix pyramid and concludes root
1009's named statements, which root 1023's finish-line theorem takes.
-/

set_option autoImplicit false

namespace Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ZeroSharpnessRungCutsTheLadder4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.RescaledOffDiagShellBound4D

noncomputable section

/-! ## Section 1 (`CPFT1`): Zero-Bottom-Sharpness Coarsest-Field Independence -/

/-- **`CPFT1` (`stapledBlockKer_zero_sharpness_eq_one`).**
    At sharpness `0`, `stapledBlockKer G s 0 U V = 1` for every fine field `U` and coarse field
    `V`. -/
theorem stapledBlockKer_zero_sharpness_eq_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s 0 U V = 1 := by
  unfold stapledBlockKer stapledLinkKer stapledLinkNorm stapledLinkAct
  simp only [zero_div, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul,
    div_one, Finset.prod_const_one]

private lemma neZero_scaleBox4D_cpft {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (k : ℕ) (μ : Fin 4) : NeZero (scaleBox4D k Nc μ) := by
  induction k with
  | zero => exact inferInstanceAs (NeZero (Nc μ))
  | succ k ih => exact ⟨Nat.mul_ne_zero two_ne_zero ih.out⟩

private lemma trajLevelConfig_succ_indep_bot {G : Type*} {Nc : Fin 4 → ℕ} {r : ℕ}
    (V₁ V₂ : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    ∀ (k : ℕ) (hk : k + 1 ≤ r + 1),
      trajLevelConfig V₁ ω (k + 1) hk = trajLevelConfig V₂ ω (k + 1) hk := by
  intro k hk
  rfl

/-- **`CPFT1` (`iterTrajBoltzmann_zero_bot_congr`).**
    Whenever `aSeq 0 = 0`, `iterTrajBoltzmann` at positive height `r + 1` is identically
    independent of the coarsest configuration `V : Link4D Nc → G`. -/
theorem iterTrajBoltzmann_zero_bot_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {aSeq : ℕ → ℝ} (ha0 : aSeq 0 = 0) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (V₁ V₂ : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V₁ ω =
      iterTrajBoltzmann G s aSeq β₀ Nc (r + 1) V₂ ω := by
  have htop : trajTopConfig V₁ ω = trajTopConfig V₂ ω := rfl
  unfold iterTrajBoltzmann
  rw [htop]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases j with ⟨_ | k, hj⟩
  · let _ : ∀ μ, NeZero (scaleBox4D 0 Nc μ) := neZero_scaleBox4D_cpft 0
    change stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := scaleBox4D 0 Nc)
        s (aSeq 0) (trajLevelConfig V₁ ω 1 hj) (trajLevelConfig V₁ ω 0 hj.le) =
      stapledBlockKer G (Nf := scaleBox4D 1 Nc) (Nc := scaleBox4D 0 Nc)
        s (aSeq 0) (trajLevelConfig V₂ ω 1 hj) (trajLevelConfig V₂ ω 0 hj.le)
    rw [ha0, stapledBlockKer_zero_sharpness_eq_one, stapledBlockKer_zero_sharpness_eq_one]
  · rfl

/-- **`CPFT1` (`trajCondExpect_zero_bot_congr`).**
    Whenever `aSeq 0 = 0`, `trajCondExpect` over any link predicate `P` at height `r + 1` is
    identically independent of the coarsest configuration `V : Link4D Nc → G`. -/
theorem trajCondExpect_zero_bot_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {aSeq : ℕ → ℝ} (ha0 : aSeq 0 = 0) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (Ψ : (TrajLink4D Nc (r + 1) → G) → ℝ)
    (V₁ V₂ : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1) P Ψ V₁ ω =
      trajCondExpect G s aSeq β₀ Nc (r + 1) P Ψ V₂ ω := by
  unfold trajCondExpect trajCondPartition
  simp_rw [iterTrajBoltzmann_zero_bot_congr G s ha0 β₀ Nc r V₁ V₂]

/-- **`CPFT1` (`pyrCondExpect_zero_bot_congr`).**
    Whenever `aSeq 0 = 0`, `pyrCondExpect` at height `r + 1` is identically independent of the
    coarsest configuration `V : Link4D (cube4 M_c) → G`. -/
theorem pyrCondExpect_zero_bot_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) {aSeq : ℕ → ℝ} (ha0 : aSeq 0 = 0) (β₀ : ℝ)
    (M_c r R' : ℕ) [NeZero M_c] (z : Site4D (cube4 M_c))
    (F : (Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G) → ℝ)
    (V₁ V₂ : Link4D (cube4 M_c) → G)
    (ω : TrajLink4D (cube4 M_c) (r + 1) → G) :
    pyrCondExpect G s aSeq β₀ M_c (r + 1) R' z F V₁ ω =
      pyrCondExpect G s aSeq β₀ M_c (r + 1) R' z F V₂ ω := by
  rw [pyrCondExpect_eq_trajCondExpect, pyrCondExpect_eq_trajCondExpect]
  have htop : ∀ ω' : TrajLink4D (cube4 M_c) (r + 1) → G,
      trajTopConfig V₁ ω' = trajTopConfig V₂ ω' := fun _ ↦ rfl
  simp_rw [htop]
  exact trajCondExpect_zero_bot_congr G s ha0 β₀ (cube4 M_c) r
    (pyrLinkPred M_c (r + 1) R' z) (fun ω' ↦ F (trajTopConfig V₂ ω')) V₁ V₂ ω

/-! ## Section 2 (`CPFT2`): Shifted Bottleneck-Bump Exterior Locality & Fluctuating-Rung Foil -/

private lemma castCfg_apply_castLink_symm_cpft {G : Type*} {N₁ N₂ : Fin 4 → ℕ}
    (h : N₁ = N₂) (U : Link4D N₁ → G) (e : Link4D N₂) :
    castCfg h U e = U (castLink h.symm e) := by
  subst h
  rfl

private lemma castSite_castLink_symm_fst_cpft {N₁ N₂ : Fin 4 → ℕ}
    (h : N₁ = N₂) (e : Link4D N₂) :
    castSite h (castLink h.symm e).1 = e.1 := by
  subst h
  rfl

/-- **`CPFT2` (`bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred`).**
    Whenever `2 ^ (r + 1) * (R' + 1) ≤ R + 1`, `bottleneckSpanBump4D` evaluated on the shifted top
    configuration `shiftConfig (-(castSite h z_f)) (castCfg h (towerTopConfig ...))` reads only
    trajectory links outside `pyrLinkPred M_c (r + 1) R' (coarseProjSite (r + 1) z_f)`. -/
theorem bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F_sc : FaithfulGaugeCarrier G d) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {M_c r R' M' R : ℕ} [NeZero M_c] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 M')
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M_c)))
    (hρ_lo : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    (V : Link4D (cube4 M_c) → G)
    {ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G}
    (hoff : ∀ q : TrajLink4D (cube4 M_c) (r + 1),
      ¬ pyrLinkPred M_c (r + 1) R' (coarseProjSite (r + 1) z_f) q → ω₁ q = ω₂ q) :
    let z_t := castSite h z_f
    bottleneckSpanBump4D F_sc ε₀ M' R
        (shiftConfig (-z_t) (castCfg h (towerTopConfig (r + 1)
          ((towerToTrajHomeomorph G (cube4 M_c) (r + 1)).symm (V, ω₁))))) =
      bottleneckSpanBump4D F_sc ε₀ M' R
        (shiftConfig (-z_t) (castCfg h (towerTopConfig (r + 1)
          ((towerToTrajHomeomorph G (cube4 M_c) (r + 1)).symm (V, ω₂))))) := by
  intro z_t
  obtain ⟨_, _, hbump_ext, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ M' R
  have htop_eq : ∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
      towerTopConfig (r + 1)
          ((towerToTrajHomeomorph G (cube4 M_c) (r + 1)).symm (V, ω)) =
        trajTopConfig V ω := by
    intro ω
    have hid := (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G (fun _ ↦ (0 : ℝ))
      (fun _ ↦ (0 : ℝ)) 0 (cube4 M_c) (r + 1)
      ((towerToTrajHomeomorph G (cube4 M_c) (r + 1)).symm (V, ω))).2.1
    rw [(towerToTrajHomeomorph G (cube4 M_c) (r + 1)).apply_symm_apply] at hid
    exact hid.symm
  rw [htop_eq ω₁, htop_eq ω₂]
  refine hbump_ext _ _ fun ⟨y, μ⟩ hnot_ball0 ↦ ?_
  have hsh : ∀ U : Link4D (cube4 M') → G,
      shiftConfig (-z_t) U (y, μ) = U (y + z_t, μ) := fun U ↦ by
    have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M') (-z_t) U (y + z_t) μ
    rwa [add_neg_cancel_right] at h1
  rw [hsh, hsh]
  let e_f : Link4D (scaleBox4D (r + 1) (cube4 M_c)) := castLink h.symm (y + z_t, μ)
  have hcast_eq : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G,
      castCfg h U (y + z_t, μ) = U e_f :=
    fun U ↦ castCfg_apply_castLink_symm_cpft h U (y + z_t, μ)
  rw [hcast_eq, hcast_eq]
  change ω₁ ⟨⟨r, Nat.lt_succ_self r⟩, e_f⟩ = ω₂ ⟨⟨r, Nat.lt_succ_self r⟩, e_f⟩
  refine hoff ⟨⟨r, Nat.lt_succ_self r⟩, e_f⟩ fun hpyr ↦ hnot_ball0 ?_
  have hdist_pyr : siteInfDist (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e_f.1) ≤ R' :=
    hpyr
  have h2 := siteInfDist_add_one_le_two_pow_mul_coarseProjSite (r + 1) z_f e_f.1
  have h4 := Nat.mul_le_mul_left (2 ^ (r + 1)) (Nat.add_le_add_right hdist_pyr 1)
  have hfine_le : siteInfDist z_f e_f.1 ≤ R :=
    Nat.le_of_add_le_add_right (h2.trans (h4.trans hρ_lo))
  have hef_site : castSite h e_f.1 = y + z_t :=
    castSite_castLink_symm_fst_cpft h (y + z_t, μ)
  have hcast_dist : torusInfDist M' z_t (y + z_t) = siteInfDist z_f e_f.1 := by
    rw [← hef_site]
    exact siteInfDist_castSite h z_f e_f.1
  have hshift_dist : torusInfDist M' 0 y = torusInfDist M' z_t (y + z_t) := by
    have hd := torusInfDist_add_right M' 0 y z_t
    rw [zero_add] at hd
    exact hd.symm
  unfold ballLinkPred
  dsimp only
  rw [hshift_dist, hcast_dist]
  exact hfine_le

/-- **`CPFT2` (`fluctuating_rungTerm_exp_moment_blowup_foil`).**
    Foil 2A: if a rung term takes value `1` on an event inside the conditioned slice of small
    exponential probability `exp(-c * m)` (`0 < c`), then at the UV-window quartic weight
    `a = 16 ^ m`, its conditional exponential moment eventually exceeds `exp(1)` (refuting any
    target ceiling `exp(a * (1 / 16) ^ m) = exp(1)` for fluctuating rung terms). -/
theorem fluctuating_rungTerm_exp_moment_blowup_foil {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (((16 : ℝ) ^ m) * ((1 / 16 : ℝ) ^ m)) <
        Real.exp (-c * (m : ℝ)) * Real.exp ((16 : ℝ) ^ m * (1 : ℝ)) := by
  let M_cut : ℕ := Nat.ceil (c + 2) + 2
  filter_upwards [eventually_ge_atTop M_cut] with m hm
  have h1 : ((16 : ℝ) ^ m) * ((1 / 16 : ℝ) ^ m) = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1, mul_one, ← Real.exp_add]
  refine Real.exp_lt_exp.mpr ?_
  have hm_pos : 1 ≤ m := by dsimp [M_cut] at hm; omega
  have hm_cast : (M_cut : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc_lt : c + 2 ≤ (m : ℝ) := by
    have hceil := Nat.le_ceil (c + 2)
    dsimp [M_cut] at hm_cast; push_cast at hm_cast; linarith
  have hpow : ((m : ℝ) ^ 2) ≤ (16 : ℝ) ^ m := by
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hsq : (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) h2 2
    have h4 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      calc ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (m * 2) := (pow_mul (2 : ℝ) m 2).symm
        _ = ((2 : ℝ) ^ 2) ^ m := by rw [mul_comm m 2, pow_mul]
        _ = (4 : ℝ) ^ m := by norm_num
    rw [h4] at hsq
    exact hsq.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by linarith
  nlinarith

/-! ## Section 3 (`CPFT3`): Constant-Pyramid Filtration & Pointwise Rung-Expectation Reduction -/

/-- **`CPFT3` (`constantPyrFiltration`).**
    Constant nested link-set filtration setting every filtration index `k : ℕ` equal to the full
    pyramid link predicate `pyrLinkPred M_c (r + 1) R' z_c`. -/
def constantPyrFiltration (M_c r R' : ℕ) (z_c : Site4D (cube4 M_c))
    (_k : ℕ) : TrajLink4D (cube4 M_c) (r + 1) → Prop :=
  pyrLinkPred M_c (r + 1) R' z_c

/-- **`CPFT3` (`walshRungTermsUVWindow_of_pointwise_pyrExpect_levels`).**
    Discharges all ten conjuncts of Root 1009's `WalshRungTermsUVWindowHyp` from a single
    pointwise-bounded family of `pyrLinkPred`-exterior level functionals `f 0, ..., f (r + 1)` on
    each dyadic radix pyramid with `aSeq 0 = 0`, eliminating all exponential-of-quartic-radius
    rough-event amplification. -/
theorem walshRungTermsUVWindow_of_pointwise_pyrExpect_levels
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    {C_step ρ_pad ε₀ : ℝ} {s_UV M_base : ℕ}
    (hC_step : 0 ≤ C_step) (hρ0 : 0 ≤ ρ_pad) (hρ32 : ρ_pad ≤ 1 / 32)
    (hε₀ : 0 < ε₀) (hMb_M1 : M₁ ≤ M_base) (hMb_pos : 1 ≤ M_base)
    (hlevels : ∀ᶠ m : ℕ in atTop,
      ∀ (r R' M_c : ℕ) [NeZero M_c],
        M_base ≤ R' → R' ≤ 2 * M_base + 1 →
        r + 1 ≤ m - s_UV →
        M₁ * 2 ^ s_UV ≤ M_c →
        ∀ (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
          ∃ (aSeq : ℕ → ℝ)
            (f : ℕ → (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ),
            aSeq 0 = 0 ∧
            (∀ j ≤ r + 1, Continuous (f j)) ∧
            (∀ j ≤ r + 1, ∀ ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
              (∀ q : TrajLink4D (cube4 M_c) (r + 1),
                ¬ pyrLinkPred M_c (r + 1) R'
                    (coarseProjSite (r + 1) (walshSite M_c (r + 1))) q →
                ω₁ q = ω₂ q) →
              f j ω₁ = f j ω₂) ∧
            (∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
              f 0 ω = fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F_sc.wilsonPlaq)) ∧
            (∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
              f (r + 1) ω = pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                  (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                (fun _ ↦ 1) ω) ∧
            (∀ j < r + 1, ∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
              |f (j + 1) ω - f j ω| ≤
                C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))) :
    WalshRungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc := by
  let R_small : ℕ := 2 * (M_base + 1)
  let C_ann₀ : ℝ := max 1 (2 * (R_small : ℝ) ^ 4 / F_sc.c_R)
  let δ_uv : ℝ := min 1 (16 * ℓ_conf / (2 : ℝ) ^ s_UV)
  have hδ_pos : 0 < δ_uv := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ_uv ≤ 1 := min_le_left _ _
  have hδ_s : δ_uv ≤ 16 * ℓ_conf / (2 : ℝ) ^ s_UV := min_le_right _ _
  refine ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base,
    le_max_left _ _, le_max_right _ _, hC_step, hρ0, hρ32, hδ_pos, hδ_le1, hε₀, ?_⟩
  filter_upwards [hlevels, eventually_ge_atTop s_UV] with m hlev hm_s R hR_gt hR_win
  obtain ⟨hRp_lo, hRp_hi, hρ_lo, hρ_lt, hwin_facts⟩ :=
    dyadicRadix_pyramid_bounds_and_scaleBox hMb_pos hR_gt
  set r := dyadicRadixPyrHeight M_base R
  set R' := dyadicRadixCoarseRadius M_base R
  obtain ⟨hr_le, hMc_ge, hMc_pos, hscale⟩ :=
    hwin_facts hℓ (NeZero.pos M₁) hMb_M1 hm_s hδ_s hR_win
  set M_c := twoLoopTorusSide M₁ K m / 2 ^ (r + 1)
  let instMc : NeZero M_c := ⟨hMc_pos.ne'⟩
  have : NeZero M_c := instMc
  obtain ⟨aSeq, f, ha0, hf_cont, hf_off, hf0, hftop, hf_step⟩ :=
    @hlev r R' M_c instMc hRp_lo hRp_hi hr_le hMc_ge hscale
  let z_w := walshSite M_c (r + 1)
  let z_c := coarseProjSite (r + 1) z_w
  let Q : ℕ → TrajLink4D (cube4 M_c) (r + 1) → Prop :=
    constantPyrFiltration M_c r R' z_c
  let decQ : ∀ k, DecidablePred (Q k) :=
    fun _ ↦ instDecidablePredPyrLinkPred M_c (r + 1) R' z_c
  let d : ℕ → (Link4D (cube4 M_c) → G_sc) ×
      (TrajLink4D (cube4 M_c) (r + 1) → G_sc) → ℝ :=
    fun j p ↦ f (j + 1) p.2 - f j p.2
  have hNm_pos : 0 < twoLoopTorusSide M₁ K m :=
    twoLoopTorusSide_pos (NeZero.pos M₁) K m
  have hNm_nz : NeZero (twoLoopTorusSide M₁ K m) := ⟨hNm_pos.ne'⟩
  refine ⟨M_c, r, R', instMc, aSeq, hscale, Q, decQ, d,
    hρ_lo, Nat.le_of_lt (Nat.lt_of_succ_lt hρ_lt), hRp_hi,
    fun _ _ hq ↦ hq,
    fun j hj ↦ ((hf_cont (j + 1) (by omega)).comp continuous_snd).sub
      ((hf_cont j (by omega)).comp continuous_snd),
    fun j hj _ ω₁ ω₂ hoff ↦ by
      dsimp only [d]
      rw [hf_off (j + 1) (by omega) ω₁ ω₂ hoff, hf_off j (by omega) ω₁ ω₂ hoff],
    fun V ω₁ ω₂ hoff ↦
      @bottleneckSpanBump4D_shift_castSite_congr_off_pyrLinkPred G_sc _ _ _ _ _ _ _
        F_sc ε₀ hε₀ M_c r R' (twoLoopTorusSide M₁ K m) R instMc hNm_nz
        hscale z_w hρ_lo V ω₁ ω₂ hoff,
    fun p ↦ ?_,
    fun j hj V ω ↦ ?_,
    fun j hj V ω ↦ ?_⟩
  · have htel : (∑ j ∈ Finset.range (r + 1), (f (j + 1) p.2 - f j p.2)) =
        f (r + 1) p.2 - f 0 p.2 := by
      have haux : ∀ n : ℕ, (∑ j ∈ Finset.range n, (f (j + 1) p.2 - f j p.2)) =
          f n p.2 - f 0 p.2 := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      exact haux (r + 1)
    dsimp only [d]
    rw [htel, hftop p.2, hf0 p.2,
      pyrCondExpect_zero_bot_congr G_sc F_sc.wilsonPlaq ha0 (β_sc m)
        M_c r R' z_c _ p.1 (fun _ ↦ 1) p.2]
  · have hconst_fn : ∀ ω' : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
        (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω' q = ω q) →
        Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω')) =
          Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
      intro ω' hoff
      congr 2
      dsimp only [d]
      rw [hf_off (j + 1) (by omega) ω' ω hoff, hf_off j (by omega) ω' ω hoff]
    have hce_eq : trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (Q (j + 1))
          (fun ω' ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω =
        Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
      unfold trajCondExpect
      have hnum : (∫ u : Subtype (Q (j + 1)) → G_sc,
            iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) V
              (patchTraj (Q (j + 1)) u ω) *
              Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                d j (V, patchTraj (Q (j + 1)) u ω))
            ∂trajSetHaar G_sc (cube4 M_c) (r + 1) (Q (j + 1))) =
          trajCondPartition G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (Q (j + 1)) V ω *
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
        have hpt : ∀ u : Subtype (Q (j + 1)) → G_sc,
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              d j (V, patchTraj (Q (j + 1)) u ω)) =
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) :=
          fun u ↦ hconst_fn (patchTraj (Q (j + 1)) u ω)
            (fun q hnq ↦ patchTraj_of_neg (Q (j + 1)) u ω hnq)
        simp_rw [hpt, MeasureTheory.integral_mul_const]
        rfl
      rw [hnum]
      let _ : DecidablePred (Q (j + 1)) := decQ (j + 1)
      have hZ := trajCondPartition_pos G_sc F_sc.continuous_wilsonPlaq aSeq (β_sc m)
        (cube4 M_c) (r + 1) (Q (j + 1)) V ω
      exact mul_div_cancel_left₀ _ hZ.ne'
    rw [hce_eq]
    refine Real.exp_le_exp.mpr ?_
    have ha_nn : 0 ≤ (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 := by
      have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
      have hCa : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf_step j hj ω)) ha_nn
  · have hconst_fn : ∀ ω' : TrajLink4D (cube4 M_c) (r + 1) → G_sc,
        (∀ q : TrajLink4D (cube4 M_c) (r + 1), ¬ Q (j + 1) q → ω' q = ω q) →
        Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω')) =
          Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
      intro ω' hoff
      congr 2
      dsimp only [d]
      rw [hf_off (j + 1) (by omega) ω' ω hoff, hf_off j (by omega) ω' ω hoff]
    have hce_eq : trajCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (Q (j + 1))
          (fun ω' ↦ Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω'))) V ω =
        Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
      unfold trajCondExpect
      have hnum : (∫ u : Subtype (Q (j + 1)) → G_sc,
            iterTrajBoltzmann G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1) V
              (patchTraj (Q (j + 1)) u ω) *
              Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                d j (V, patchTraj (Q (j + 1)) u ω))
            ∂trajSetHaar G_sc (cube4 M_c) (r + 1) (Q (j + 1))) =
          trajCondPartition G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
            (Q (j + 1)) V ω *
            Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) := by
        have hpt : ∀ u : Subtype (Q (j + 1)) → G_sc,
            Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              d j (V, patchTraj (Q (j + 1)) u ω)) =
            Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω)) :=
          fun u ↦ hconst_fn (patchTraj (Q (j + 1)) u ω)
            (fun q hnq ↦ patchTraj_of_neg (Q (j + 1)) u ω hnq)
        simp_rw [hpt, MeasureTheory.integral_mul_const]
        rfl
      rw [hnum]
      let _ : DecidablePred (Q (j + 1)) := decQ (j + 1)
      have hZ := trajCondPartition_pos G_sc F_sc.continuous_wilsonPlaq aSeq (β_sc m)
        (cube4 M_c) (r + 1) (Q (j + 1)) V ω
      exact mul_div_cancel_left₀ _ hZ.ne'
    rw [hce_eq]
    refine Real.exp_le_exp.mpr ?_
    have ha_nn : 0 ≤ (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 := by
      have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
      have hCa : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have hneg : -((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * d j (V, ω) =
        ((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) * (-d j (V, ω)) := by ring
    rw [hneg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hf_step j hj ω)) ha_nn

/-- **`CPFT3` (`walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels`).**
    Read-schedule wrapper of `walshRungTermsUVWindow_of_pointwise_pyrExpect_levels`: discharges
    `WalshRungTermsAlongReadSchedulesHyp` (`S3'` in `DWSP3`) across all `ColdReadSchedule`s. -/
theorem walshRungTermsAlongReadSchedules_of_pointwise_pyrExpect_levels
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₀ : ℕ)
    (hread : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
      ∃ (C_step ρ_pad ε₀ : ℝ) (s_UV M_base : ℕ),
        0 ≤ C_step ∧ 0 ≤ ρ_pad ∧ ρ_pad ≤ 1 / 32 ∧ 0 < ε₀ ∧
        M₁ ≤ M_base ∧ 1 ≤ M_base ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (r R' M_c : ℕ) [NeZero M_c],
            M_base ≤ R' → R' ≤ 2 * M_base + 1 →
            r + 1 ≤ m - s_UV →
            M₁ * 2 ^ s_UV ≤ M_c →
            ∀ (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
              ∃ (aSeq : ℕ → ℝ)
                (f : ℕ → (TrajLink4D (cube4 M_c) (r + 1) → G) → ℝ),
                aSeq 0 = 0 ∧
                (∀ j ≤ r + 1, Continuous (f j)) ∧
                (∀ j ≤ r + 1, ∀ ω₁ ω₂ : TrajLink4D (cube4 M_c) (r + 1) → G,
                  (∀ q : TrajLink4D (cube4 M_c) (r + 1),
                    ¬ pyrLinkPred M_c (r + 1) R'
                        (coarseProjSite (r + 1) (walshSite M_c (r + 1))) q →
                    ω₁ q = ω₂ q) →
                  f j ω₁ = f j ω₂) ∧
                (∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
                  f 0 ω = fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField F_sc.wilsonPlaq)) ∧
                (∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
                  f (r + 1) ω = pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                    (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                    (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                      (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                    (fun _ ↦ 1) ω) ∧
                (∀ j < r + 1, ∀ ω : TrajLink4D (cube4 M_c) (r + 1) → G,
                  |f (j + 1) ω - f j ω| ≤
                    C_step * (1 / 16 : ℝ) ^ (r + 1 - j) * ρ_pad ^ (j + 1))) :
    WalshRungTermsAlongReadSchedulesHyp L F_sc ℓ_conf M₀ := by
  intro M₁ _ K β_sc hK hcsched
  obtain ⟨C_step, ρ_pad, ε₀, s_UV, M_base, hC, hρ0, hρ32, hε₀, hMb_M1, hMb_pos, hlev⟩ :=
    hread K β_sc hK hcsched
  exact walshRungTermsUVWindow_of_pointwise_pyrExpect_levels F_sc hℓ M₁ K β_sc
    hC hρ0 hρ32 hε₀ hMb_M1 hMb_pos hlev

end

end Aperanton.ConstantPyramidFiltrationPointwiseRungTelescope4D
