/-
  Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
  The Jensen step of root 890 for ANY set of the ladder's links whose members of the finest
  level lie in the set that the conditional mean is taken over; and its form at the non-tree
  links of a region of blocks of the finest level, where the conditional mean over the set is
  the region's tree-gauge mean of root 898.
-/
import Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

/-!
# The exterior mean onto any set of the ladder's links

Root 890 bounds a weighted exponential moment of a conditional mean under Wilson's measure by
the ladder's weighted exponential moment of the conditional mean over the PYRAMID. The argument
uses one supporting line of the exponential and one identity of the ladder: the mean of
(exterior weight × pickup) is the mean of (exterior weight × conditional mean over the set).
Root 893 proved that identity for every set of the ladder's links. This module states the step
for every set, and reads it at the gauge-adapted set of the finest level.

WHAT THE MODULE PROVES.

* `JAS0` (`continuous_trajCondExpect_joint`). The conditional mean over a set of the ladder's
  links of a jointly continuous function is continuous jointly in the coarsest field and the
  trajectory.
* `JAS1` (`iterTowerExpect4D_mul_trajCondExpect_eq`). THE LADDER'S LAW OF A SET: for a
  continuous `G_ext` that reads no link of `P` and a jointly continuous `Φ`, the ladder's
  expectation of `G_ext · Φ` is its expectation of `G_ext · trajCondExpect P Φ`.
* `JAS2` (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect`),
  `JAS3` (`ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_trajCondExpect`).
  THE STEP FOR ANY SET: if the members of `P` in the finest level lie in `P_top`, and `b` is
  the conditional mean of `ψ` given the links off `P_top` under Wilson's measure on the finest
  box, then for a continuous weight `χ ≥ 0` that reads no link of `P_top` and every real `a`,
  `c`:

      E_Wilson[χ · exp(a (b - c))] ≤ E_ladder[χ(top) · exp(a (trajCondExpect P ψ - c))],

  and the form with `a |b - c|` on the left and the sum of the two signs on the right.
* `JAS4` (`ladderFinestSet`, `ladderFinestSet_level`, `finestLinkSet_ladderFinestSet`,
  `stepSetCondExpect_congr_set`, `trajCondExpect_ladderFinestSet_eq_stepSetCondExpect`,
  `trajCondExpect_regNonTree_eq_regTreeGaugeCondExpect`). A set of links of the finest level
  as a set of the ladder's links; the conditional mean over it is the one-rung mean of root
  894; at the non-tree links of a region of blocks it is the region's tree-gauge mean of root
  898 at the level below and the exterior data of the finest configuration.
* `JAS5` (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_regTreeGauge`). THE STEP
  AT THE NON-TREE LINKS OF A REGION: the right side of `JAS2` with
  `regTreeGaugeCondExpect ψ (level below) (regOutProj (finest configuration))`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` and coupling `β₀`, every coarsest box with nonzero sides, every number
`r + 1 ≥ 1` of block steps, every decidable set of the ladder's links whose finest members lie
in `P_top`, every real `a` and `c`; in `JAS4` and `JAS5` every region of blocks of the level
below the finest, a class function `s`, and a pickup invariant under the gauge turns inside
the blocks.
-/

set_option autoImplicit false

namespace Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

noncomputable section

/-! ## Section 0 (`JAS0`). Joint continuity -/

/-- **`JAS0` (`continuous_trajCondExpect_joint`).** The conditional mean over a set of the
    ladder's links of a jointly continuous function is continuous jointly in the coarsest field
    and the trajectory. -/
theorem continuous_trajCondExpect_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (q.1, ω')) q.1 q.2) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  let f_B : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ :=
    fun q ↦ iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2
  let patchFn : ((Link4D Nc → G) × (TrajLink4D Nc r → G)) × (Subtype P → G) →
      (Link4D Nc → G) × (TrajLink4D Nc r → G) :=
    fun p ↦ (p.1.1, patchTraj P p.2 p.1.2)
  have hpatch_c : Continuous patchFn :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchTraj_pair G P).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB_p : Continuous (f_B ∘ patchFn) :=
    (continuous_iterTrajBoltzmann_joint G hs aSeq β₀ Nc r).comp hpatch_c
  have hF_p : Continuous (Φ ∘ patchFn) := hΦ.comp hpatch_c
  have hden_s := continuous_parametric_integral_of_continuous
    (μ := trajSetHaar G Nc r P)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)))
    hB_p isCompact_univ
  simp only [Measure.restrict_univ] at hden_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := trajSetHaar G Nc r P)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)) * Φ (patchFn (q, u_in)))
    (hB_p.mul hF_p) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hden_s fun q ↦
    (trajCondPartition_pos G hs aSeq β₀ Nc r P q.1 q.2).ne'

/-! ## Section 1 (`JAS1`). The ladder's law of a set -/

/-- **`JAS1` (`iterTowerExpect4D_mul_trajCondExpect_eq`).** THE LADDER'S LAW OF A SET OF ITS
    LINKS: for a continuous `G_ext` that reads no link of `P` and a jointly continuous `Φ`, the
    ladder's expectation of `G_ext · Φ` is its expectation of `G_ext` times the conditional
    mean of `Φ` over `P`. -/
theorem iterTowerExpect4D_mul_trajCondExpect_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {G_ext : (TrajLink4D Nc r → G) → ℝ}
    {Φ : (Link4D Nc → G) × (TrajLink4D Nc r → G) → ℝ}
    (hG_c : Continuous G_ext) (hΦ : Continuous Φ)
    (hG_ext : ∀ ω₁ ω₂ : TrajLink4D Nc r → G,
      (∀ q : TrajLink4D Nc r, ¬ P q → ω₁ q = ω₂ q) → G_ext ω₁ = G_ext ω₂) :
    iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr).2 *
          Φ (towerToTrajHomeomorph G Nc r tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr).2 *
          trajCondExpect G s aSeq β₀ Nc r P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc r tr).1, ω'))
            (towerToTrajHomeomorph G Nc r tr).1
            (towerToTrajHomeomorph G Nc r tr).2) := by
  have hcoarse :=
    (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β₀).1
  have hΨ₁c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      G_ext q.2 * Φ q) := (hG_c.comp continuous_snd).mul hΦ
  have hΨ₂c : Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      G_ext q.2 * trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (q.1, ω')) q.1 q.2) :=
    (hG_c.comp continuous_snd).mul (continuous_trajCondExpect_joint G hs aSeq β₀ Nc r P hΦ)
  have h1 : iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr).2 *
          Φ (towerToTrajHomeomorph G Nc r tr)) =
      (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ G_ext ω * Φ (V, ω))
        ∂(linkHaar4D G Nc)) / wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    hcoarse Nc r hΨ₁c
  have h2 : iterTowerExpect4D G s aSeq β₀ Nc r
        (fun tr ↦ G_ext (towerToTrajHomeomorph G Nc r tr).2 *
          trajCondExpect G s aSeq β₀ Nc r P
            (fun ω' ↦ Φ ((towerToTrajHomeomorph G Nc r tr).1, ω'))
            (towerToTrajHomeomorph G Nc r tr).1
            (towerToTrajHomeomorph G Nc r tr).2) =
      (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterTrajExpect G s aSeq β₀ Nc r V
            (fun ω ↦ G_ext ω * trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V ω)
        ∂(linkHaar4D G Nc)) / wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    hcoarse Nc r hΨ₂c
  have hfun : (fun V : Link4D Nc → G ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
        iterTrajExpect G s aSeq β₀ Nc r V (fun ω ↦ G_ext ω * Φ (V, ω))) =
      fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
        iterTrajExpect G s aSeq β₀ Nc r V
          (fun ω ↦ G_ext ω *
            trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Φ (V, ω')) V ω) := by
    funext V
    rw [iterTrajExpect_mul_trajCondExpect_eq G hs aSeq β₀ Nc r P V
      (Ψ := fun ω ↦ Φ (V, ω)) hG_c
      (hΦ.comp (continuous_const.prodMk continuous_id)) hG_ext]
  rw [h1, h2, hfun]

/-! ## Section 2 (`JAS2`). The step for any set -/

/-- **`JAS2`
    (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect`).** THE STEP
    FOR ANY SET OF THE LADDER'S LINKS: UNDER WILSON'S MEASURE ON THE LADDER'S FINEST BOX, THE
    WEIGHTED EXPONENTIAL MOMENT OF A CONDITIONAL MEAN GIVEN THE OUTSIDE OF A SET `P_top` OF
    FINEST LINKS IS AT MOST THE LADDER'S WEIGHTED EXPONENTIAL MOMENT OF THE CONDITIONAL MEAN
    OVER `P`, WHEN THE MEMBERS OF `P` IN THE FINEST LEVEL LIE IN `P_top`. -/
theorem ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc), finestLinkSet P e → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) := by
  -- the conditional mean over the set, as a function on the ladder
  obtain ⟨D, hD⟩ : ∃ D : ScaleTower4D G Nc (r + 1) → ℝ, D = fun tr ↦
      trajCondExpect G s aSeq β₀ Nc (r + 1) P
        (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
        (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 := ⟨_, rfl⟩
  have hD_apply : ∀ tr : ScaleTower4D G Nc (r + 1), D tr =
      trajCondExpect G s aSeq β₀ Nc (r + 1) P
        (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
        (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 := fun tr ↦ by rw [hD]
  have hDc : Continuous D := by
    rw [hD]
    exact (continuous_trajCondExpect_joint G hs aSeq β₀ Nc (r + 1) P
      (Φ := fun q ↦ ψ (trajTopConfig q.1 q.2))
      (hψ.comp (continuous_trajTopConfig_joint G Nc (r + 1)))).comp
      (towerToTrajHomeomorph G Nc (r + 1)).continuous
  have hgoal : (fun tr : ScaleTower4D G Nc (r + 1) ↦ χ (towerTopConfig (r + 1) tr) *
        Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
          (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
          (towerToTrajHomeomorph G Nc (r + 1) tr).1
          (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) =
      fun tr ↦ χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c)) := by
    funext tr
    rw [hD_apply tr]
  rw [hgoal]
  -- the exterior weight
  obtain ⟨Gx, hGx⟩ : ∃ Gx : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ,
      Gx = fun U ↦ χ U * Real.exp (a * (b U - c)) := ⟨_, rfl⟩
  have hGx_apply : ∀ U, Gx U = χ U * Real.exp (a * (b U - c)) := fun U ↦ by rw [hGx]
  have hGxc : Continuous Gx := by
    rw [hGx]
    exact hχ.mul (Real.continuous_exp.comp (continuous_const.mul (hb.sub continuous_const)))
  have hGx_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → Gx U₁ = Gx U₂ := by
    intro U₁ U₂ h
    rw [hGx_apply U₁, hGx_apply U₂, hχ_ext U₁ U₂ h, hb_ext U₁ U₂ h]
  have htopc : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      towerTopConfig (r + 1) tr) := continuous_towerTopConfig (r + 1)
  -- the finest configuration of the trajectory
  have htop : ∀ tr : ScaleTower4D G Nc (r + 1),
      trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 = towerTopConfig (r + 1) tr :=
    fun tr ↦
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc (r + 1) tr).2.1
  have htop' : ∀ tr : ScaleTower4D G Nc (r + 1),
      trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
        (towerToTrajHomeomorph G Nc (r + 1) tr).2 = towerTopConfig (r + 1) tr :=
    fun tr ↦
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc (r + 1) tr).2.1
  have hGextc : Continuous (fun ω : TrajLink4D Nc (r + 1) → G ↦
      Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω)) :=
    hGxc.comp (continuous_trajTopConfig G (fun _ : Link4D Nc ↦ (1 : G)))
  have hGext_ext : ∀ ω₁ ω₂ : TrajLink4D Nc (r + 1) → G,
      (∀ q : TrajLink4D Nc (r + 1), ¬ P q → ω₁ q = ω₂ q) →
      Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω₁) =
        Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω₂) := by
    intro ω₁ ω₂ h
    refine hGx_ext _ _ fun e he ↦ ?_
    exact h ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ fun hq ↦ he (hgeo e hq)
  -- the ladder's law of the set, for the exterior weight
  have hT2 : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) := by
    have hJ : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2)) =
        iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            trajCondExpect G s aSeq β₀ Nc (r + 1) P
              (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
              (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) :=
      iterTowerExpect4D_mul_trajCondExpect_eq G hs aSeq β₀ Nc (r + 1) P
        (G_ext := fun ω ↦ Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G)) ω))
        (Φ := fun q ↦ ψ (trajTopConfig q.1 q.2))
        hGextc (hψ.comp (continuous_trajTopConfig_joint G Nc (r + 1))) hGext_ext
    have hL : (fun tr : ScaleTower4D G Nc (r + 1) ↦
          Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2)) =
        fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr) := by
      funext tr
      rw [htop tr, htop' tr]
    have hR : (fun tr : ScaleTower4D G Nc (r + 1) ↦
          Gx (trajTopConfig (fun _ : Link4D Nc ↦ (1 : G))
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) *
            trajCondExpect G s aSeq β₀ Nc (r + 1) P
              (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
              (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2) =
        fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr := by
      funext tr
      rw [htop tr, ← hD_apply tr]
    rw [hL, hR] at hJ
    exact hJ
  -- continuity of the pieces
  have hH₁c : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      Gx U * (1 - a * b U)) := hGxc.mul (continuous_const.sub (continuous_const.mul hb))
  have hGψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      Gx U * ψ U) := hGxc.mul hψ
  have hGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      Gx U * b U) := hGxc.mul hb
  have haGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      a * (Gx U * b U)) := continuous_const.mul hGbc
  have hA : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr))) :=
    hH₁c.comp htopc
  have hBc : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * D tr) := (hGxc.comp htopc).mul hDc
  have hF₁c : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
        a * (Gx (towerTopConfig (r + 1) tr) * D tr)) :=
    hA.add (continuous_const.mul hBc)
  have hF₂c : Continuous (fun tr : ScaleTower4D G Nc (r + 1) ↦
      χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c))) :=
    (hχ.comp htopc).mul
      (Real.continuous_exp.comp (continuous_const.mul (hDc.sub continuous_const)))
  -- the convexity of the exponential, at every point of the ladder
  have hpt : ∀ tr : ScaleTower4D G Nc (r + 1),
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr) ≤
        χ (towerTopConfig (r + 1) tr) * Real.exp (a * (D tr - c)) := by
    intro tr
    obtain ⟨pt, hpt⟩ : ∃ pt : ℝ, pt = D tr := ⟨_, rfl⟩
    obtain ⟨bt, hbt⟩ : ∃ bt : ℝ, bt = b (towerTopConfig (r + 1) tr) := ⟨_, rfl⟩
    obtain ⟨χt, hχt⟩ : ∃ χt : ℝ, χt = χ (towerTopConfig (r + 1) tr) := ⟨_, rfl⟩
    have hχt0 : 0 ≤ χt := by
      rw [hχt]
      exact hχ0 _
    rw [← hpt, hGx_apply (towerTopConfig (r + 1) tr), ← hbt, ← hχt]
    have h1 := Real.add_one_le_exp (a * (pt - bt))
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hχt0 (Real.exp_pos (a * (bt - c))).le)
    have e : χt * Real.exp (a * (bt - c)) * Real.exp (a * (pt - bt)) =
        χt * Real.exp (a * (pt - c)) := by
      rw [mul_assoc, ← Real.exp_add]
      have harg : a * (bt - c) + a * (pt - bt) = a * (pt - c) := by ring
      rw [harg]
    rw [e] at h2
    have e' : χt * Real.exp (a * (bt - c)) * (1 - a * bt) +
          a * (χt * Real.exp (a * (bt - c)) * pt) =
        χt * Real.exp (a * (bt - c)) * (a * (pt - bt) + 1) := by ring
    rw [e']
    exact h2
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ Nc (r + 1) hF₁c hF₂c hpt
  -- the left side is Wilson's expectation of the exterior weight
  have hsplit : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr)) =
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr))) +
        a * iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) :=
    iterTowerExpect4D_add_const_mul G hs aSeq β₀ Nc (r + 1) hA hBc a
  have e1 : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          (1 - a * b (towerTopConfig (r + 1) tr))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * (1 - a * b U)) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc (r + 1) hH₁c
  have e2 : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * ψ U) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc (r + 1) hGψc
  have e3 : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * ψ U) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * b U) :=
    hlaw Gx hGxc hGx_ext
  have hB_eq : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * D tr) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * b U) :=
    hT2.symm.trans (e2.trans e3)
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * (1 - a * b U)) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ a * (Gx U * b U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) Nc)
      hH₁c haGbc
  have hcm : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ a * (Gx U * b U)) =
      a * ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ Gx U * b U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β₀
      (scaleBox4D (r + 1) Nc) a (fun U ↦ Gx U * b U)
  have hfun : (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
        Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      fun U ↦ χ U * Real.exp (a * (b U - c)) := by
    funext U
    rw [hGx_apply U]
    ring
  have hE : iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) * D tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) := by
    rw [hsplit, e1, hB_eq, ← hcm, ← hadd, hfun]
  exact (le_of_eq hE.symm).trans hmono

/-! ## Section 3 (`JAS3`). The form with the absolute value -/

/-- **`JAS3`
    (`ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_trajCondExpect`).** For
    every real `a`, the weighted exponential moment of `a |b - c|` under Wilson's measure is at
    most the sum of the ladder's weighted exponential moments of `a (D - c)` and of
    `-a (D - c)`, `D` the conditional mean over the set. -/
theorem ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_trajCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc), finestLinkSet P e → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * |b U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (-a * (trajCondExpect G s aSeq β₀ Nc (r + 1) P
            (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
            (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) := by
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦ b U - c) :=
    hb.sub continuous_const
  have hLc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * |b U - c|)) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc.abs))
  have hPc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hNc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (-a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hSc : Continuous (fun U : Link4D (scaleBox4D (r + 1) Nc) → G ↦
      χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) := hPc.add hNc
  have hpt : ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G,
      χ U * Real.exp (a * |b U - c|) ≤
        χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c)) := by
    intro U
    rcases le_total 0 (b U - c) with hsgn | hsgn
    · rw [abs_of_nonneg hsgn]
      have h0 := mul_nonneg (hχ0 U) (Real.exp_pos (-a * (b U - c))).le
      linarith
    · rw [abs_of_nonpos hsgn]
      have e : a * -(b U - c) = -a * (b U - c) := by ring
      rw [e]
      have h0 := mul_nonneg (hχ0 U) (Real.exp_pos (a * (b U - c))).le
      linarith
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β₀
    (scaleBox4D (r + 1) Nc) hLc hSc hpt
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
          (fun U ↦ χ U * Real.exp (a * (b U - c))) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
          (fun U ↦ χ U * Real.exp (-a * (b U - c))) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) Nc)
      hPc hNc
  rw [hadd] at hmono
  have hP := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect G hs
    aSeq β₀ Nc r P P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw a c
  have hN := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect G hs
    aSeq β₀ Nc r P P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw (-a) c
  exact hmono.trans (add_le_add hP hN)

/-! ## Section 4 (`JAS4`). A set of the finest level as a set of the ladder's links -/

/-- A set `S` of links of the finest level, as a set of the ladder's links. -/
def ladderFinestSet {Nc : Fin 4 → ℕ} (r : ℕ) (S : Link4D (scaleBox4D (r + 1) Nc) → Prop) :
    TrajLink4D Nc (r + 1) → Prop :=
  fun p ↦ ∃ e : Link4D (scaleBox4D (r + 1) Nc), S e ∧ p = ⟨Fin.last r, e⟩

instance instDecidablePredLadderFinestSet {Nc : Fin 4 → ℕ} (r : ℕ)
    (S : Link4D (scaleBox4D (r + 1) Nc) → Prop) : DecidablePred (ladderFinestSet r S) :=
  Classical.decPred _

/-- **`JAS4` (`ladderFinestSet_level`).** The members of `ladderFinestSet r S` are links of the
    finest level. -/
theorem ladderFinestSet_level {Nc : Fin 4 → ℕ} (r : ℕ)
    (S : Link4D (scaleBox4D (r + 1) Nc) → Prop) (p : TrajLink4D Nc (r + 1))
    (hp : ladderFinestSet r S p) : p.1.1 = r := by
  obtain ⟨e, _, rfl⟩ := hp
  rfl

/-- **`JAS4` (`finestLinkSet_ladderFinestSet`).** The finest links of `ladderFinestSet r S` are
    the links of `S`. -/
theorem finestLinkSet_ladderFinestSet {Nc : Fin 4 → ℕ} (r : ℕ)
    (S : Link4D (scaleBox4D (r + 1) Nc) → Prop) (e : Link4D (scaleBox4D (r + 1) Nc)) :
    finestLinkSet (ladderFinestSet r S) e ↔ S e := by
  constructor
  · rintro ⟨e', hS, heq⟩
    have he : e = e' := eq_of_heq (Sigma.mk.inj heq).2
    rw [he]
    exact hS
  · intro hS
    exact ⟨e, hS, rfl⟩

/-- **`JAS4` (`stepSetCondExpect_congr_set`).** Two sets of fine links with the same members
    have the same one-rung conditional mean, whatever the way membership is decided. -/
theorem stepSetCondExpect_congr_set
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (S S' : Link4D Nf → Prop)
    [i₁ : DecidablePred S] [i₂ : DecidablePred S'] (h : ∀ e : Link4D Nf, S e ↔ S' e)
    (F : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S' F Vc U := by
  have hS : S = S' := funext fun e ↦ propext (h e)
  subst hS
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

/-- **`JAS4` (`trajCondExpect_ladderFinestSet_eq_stepSetCondExpect`).** The conditional mean
    over a set of links of the finest level is the one-rung mean over the set, at the level
    below and the finest configuration of the trajectory. -/
theorem trajCondExpect_ladderFinestSet_eq_stepSetCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (S : Link4D (scaleBox4D (r + 1) Nc) → Prop) [DecidablePred S]
    (F : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1) (ladderFinestSet r S)
        (fun ω' ↦ F (trajTopConfig V ω')) V ω =
      stepSetCondExpect G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) β₀ S F
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) := by
  rw [trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ Nc r
    (ladderFinestSet r S) (ladderFinestSet_level r S) F V ω]
  exact stepSetCondExpect_congr_set G s (aSeq r) β₀ _ S
    (finestLinkSet_ladderFinestSet r S) F _ _

/-- The finest box of a ladder is the doubled box of the level below. -/
theorem ladderDouble (r : ℕ) (Nc : Fin 4 → ℕ) :
    ∀ μ : Fin 4, scaleBox4D (r + 1) Nc μ = 2 * scaleBox4D r Nc μ :=
  fun _ ↦ rfl

/-- **`JAS4` (`trajCondExpect_regNonTree_eq_regTreeGaugeCondExpect`).** THE CONDITIONAL MEAN
    OVER THE NON-TREE LINKS OF A REGION OF BLOCKS OF THE FINEST LEVEL IS THE REGION'S MEAN IN
    THE TREE GAUGE, AT THE LEVEL BELOW AND THE EXTERIOR DATA OF THE FINEST CONFIGURATION. -/
theorem trajCondExpect_regNonTree_eq_regTreeGaugeCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Λ : Finset (Site4D (scaleBox4D r Nc)))
    {F : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hF_inv : ∀ (g : Site4D (scaleBox4D (r + 1) Nc) → G),
      coarseGaugeOf (Nc := scaleBox4D r Nc) g = 1 →
      ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G, F (gaugeTransform4D g U) = F U)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1)
        (ladderFinestSet r (regNonTreeLinkSet (ladderDouble r Nc) Λ))
        (fun ω' ↦ F (trajTopConfig V ω')) V ω =
      regTreeGaugeCondExpect G (ladderDouble r Nc) Λ s (aSeq r) β₀ F
        (trajLevelConfig V ω r (Nat.le_succ r))
        (regOutProj (ladderDouble r Nc) Λ (trajTopConfig V ω)) := by
  rw [trajCondExpect_ladderFinestSet_eq_stepSetCondExpect G hs aSeq β₀ Nc r
    (regNonTreeLinkSet (ladderDouble r Nc) Λ) F V ω]
  exact stepSetCondExpect_regNonTree_eq_treeGauge G (ladderDouble r Nc) Λ hs hs_conj
    (aSeq r) β₀ hF_inv _ _

/-! ## Section 5 (`JAS5`). The step at the non-tree links of a region -/

/-- **`JAS5` (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_regTreeGauge`).**
    THE STEP AT THE NON-TREE LINKS OF A REGION OF BLOCKS OF THE FINEST LEVEL: THE WEIGHTED
    EXPONENTIAL MOMENT OF A CONDITIONAL MEAN GIVEN THE OUTSIDE OF `P_top` IS AT MOST THE
    LADDER'S WEIGHTED EXPONENTIAL MOMENT OF THE REGION'S TREE-GAUGE MEAN, WHEN THE NON-TREE
    LINKS OF THE REGION LIE IN `P_top`. -/
theorem ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_regTreeGauge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Λ : Finset (Site4D (scaleBox4D r Nc)))
    (P_top : Link4D (scaleBox4D (r + 1) Nc) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) Nc),
      regNonTreeLinkSet (ladderDouble r Nc) Λ e → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ}
    (hψ : Continuous ψ)
    (hψ_inv : ∀ (g : Site4D (scaleBox4D (r + 1) Nc) → G),
      coarseGaugeOf (Nc := scaleBox4D r Nc) g = 1 →
      ∀ U : Link4D (scaleBox4D (r + 1) Nc) → G, ψ (gaugeTransform4D g U) = ψ U)
    (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) Nc) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) Nc)
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ Nc (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (regTreeGaugeCondExpect G (ladderDouble r Nc) Λ s (aSeq r) β₀ ψ
            (trajLevelConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
              (towerToTrajHomeomorph G Nc (r + 1) tr).2 r (Nat.le_succ r))
            (regOutProj (ladderDouble r Nc) Λ (towerTopConfig (r + 1) tr)) - c))) := by
  have hstep := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_trajCondExpect
    G hs aSeq β₀ Nc r (ladderFinestSet r (regNonTreeLinkSet (ladderDouble r Nc) Λ)) P_top
    (fun e he ↦ hgeo e ((finestLinkSet_ladderFinestSet r _ e).1 he))
    hψ hb hχ hχ0 hb_ext hχ_ext hlaw a c
  have hfun : (fun tr : ScaleTower4D G Nc (r + 1) ↦ χ (towerTopConfig (r + 1) tr) *
        Real.exp (a * (trajCondExpect G s aSeq β₀ Nc (r + 1)
          (ladderFinestSet r (regNonTreeLinkSet (ladderDouble r Nc) Λ))
          (fun ω' ↦ ψ (trajTopConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1 ω'))
          (towerToTrajHomeomorph G Nc (r + 1) tr).1
          (towerToTrajHomeomorph G Nc (r + 1) tr).2 - c))) =
      fun tr ↦ χ (towerTopConfig (r + 1) tr) *
        Real.exp (a * (regTreeGaugeCondExpect G (ladderDouble r Nc) Λ s (aSeq r) β₀ ψ
          (trajLevelConfig (towerToTrajHomeomorph G Nc (r + 1) tr).1
            (towerToTrajHomeomorph G Nc (r + 1) tr).2 r (Nat.le_succ r))
          (regOutProj (ladderDouble r Nc) Λ (towerTopConfig (r + 1) tr)) - c)) := by
    funext tr
    rw [trajCondExpect_regNonTree_eq_regTreeGaugeCondExpect G hs hs_conj aSeq β₀ Nc r Λ
      hψ_inv (towerToTrajHomeomorph G Nc (r + 1) tr).1
      (towerToTrajHomeomorph G Nc (r + 1) tr).2,
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc (r + 1) tr).2.1]
  rw [hfun] at hstep
  exact hstep

end

end Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
