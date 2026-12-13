/-
  Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
  The tie of a conditional mean given the outside of a set of finest links to the ladder of
  block steps: under Wilson's measure on the ladder's finest box, the weighted exponential
  moment of such a conditional mean is at most the ladder's weighted exponential moment of the
  conditional mean over the pyramid, whenever the pyramid's finest links lie in the set.
-/
import Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

/-!
# Jensen's inequality from an exterior conditional mean onto the ladder's pyramid

The ladder of block steps over a coarsest box `cube4 M` with `r + 1` steps
(`iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)`) has the finest box
`scaleBox4D (r + 1) (cube4 M)`, on which its finest configuration has Wilson's law
(`iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D`). The pyramid of
`UVCurvedFibreAndCoarseCumulant4D` over the coarse ball of radius `R'` around `z` holds the
links of ALL levels whose coarse projection lies within `R'` of `z`; `pyrCondExpect` is the
conditional mean of a function of the finest configuration over the pyramid, given the coarsest
field and every link outside the pyramid.

WHAT THE MODULE PROVES.

* `EMJ0` (`continuous_iterTrajBoltzmann_joint`, `continuous_trajTopConfig_joint`,
  `continuous_pyrCondExpect_joint`). The weight of a trajectory, its finest configuration and
  the pyramid's conditional mean are continuous jointly in the coarsest field and the
  trajectory.
* `EMJ1` (`continuous_iterTowerBoltzmann4D`, `iterTowerBoltzmann4D_pos`,
  `integrable_iterTowerBoltzmann4D_mul`, `iterTowerExpect4D_mono`,
  `iterTowerExpect4D_add_const_mul`, `iterTowerExpect4D_topConfig_eq_ymExpect4D`). The ladder's
  expectation is monotone and linear on continuous functions, and on a continuous function of
  the finest configuration it is Wilson's expectation.
* `EMJ2` (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`). THE
  STEP. Let `P_top` be a set of finest links that contains every finest link whose coarse
  projection lies within `R'` of `z`. Let `ψ`, `b`, `χ` be continuous functions of the finest
  configuration, `χ ≥ 0`, with `b` and `χ` reading only the links outside `P_top`, and let `b`
  satisfy the law of a conditional mean of `ψ` given the outside of `P_top`: for every
  continuous `G_ext` that reads only the links outside `P_top`,
  `E[G_ext ψ] = E[G_ext b]` (Wilson's expectation on the finest box). Then for all real
  `a`, `c`:

      E_Wilson[χ exp (a (b - c))] ≤ E_ladder[χ(top) exp (a (pyrCondExpect ψ - c))].

  (`exp (a (p - c)) ≥ exp (a (b - c)) (1 + a (p - b))`; the weight `χ exp (a (b - c))` reads
  the outside of `P_top`, hence the outside of the pyramid, so the ladder's law of the pyramid
  and the law of `b` make the linear term vanish.)
* `EMJ3` (`ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`).
  For every real `a`: `E_Wilson[χ exp (a |b - c|)]` is at most the sum of the ladder's means of
  `χ(top) exp (a (pyrCondExpect ψ - c))` and `χ(top) exp (-a (pyrCondExpect ψ - c))`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every continuous `s`,
every sequence `aSeq` of kernel strengths and every coupling `β₀`; every coarsest box `cube4 M`,
every number `r + 1 ≥ 1` of block steps, every coarse radius `R'` and centre `z`; `b` any
continuous function with the two stated properties (the conditional expectation over the links
of `P_top` is one).
-/

set_option autoImplicit false

namespace Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-! ## Section 0 (`EMJ0`). Joint continuity on the trajectory side -/

/-- **`EMJ0` (`continuous_iterTrajBoltzmann_joint`).** The weight of a trajectory is continuous
    jointly in the coarsest field and the trajectory. -/
theorem continuous_iterTrajBoltzmann_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2) := by
  let homeo := towerToTrajHomeomorph G Nc r
  have hcomp : (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
        iterTrajBoltzmann G s aSeq β₀ Nc r q.1 q.2) =
      iterTowerBoltzmann4D G s aSeq β₀ Nc r ∘ homeo.symm := by
    funext q
    dsimp only [Function.comp_apply]
    have hid := (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ Nc r
      (homeo.symm q)).2.2
    rw [homeo.apply_symm_apply] at hid
    exact hid.symm
  rw [hcomp]
  exact ((continuous_iterTowerKerProd G hs aSeq Nc r).mul
    ((continuous_wilsonBoltzmann4D G hs β₀).comp
      (continuous_towerTopConfig r))).comp homeo.continuous_invFun

/-- **`EMJ0` (`continuous_trajTopConfig_joint`).** The finest configuration of a trajectory is
    continuous jointly in the coarsest field and the trajectory. -/
theorem continuous_trajTopConfig_joint
    (G : Type*) [TopologicalSpace G] (Nc : Fin 4 → ℕ) :
    ∀ r : ℕ, Continuous (fun q : (Link4D Nc → G) × (TrajLink4D Nc r → G) ↦
      trajTopConfig q.1 q.2)
  | 0 => continuous_fst
  | j + 1 =>
      continuous_pi fun e ↦
        (continuous_apply (⟨⟨j, Nat.lt_succ_self j⟩, e⟩ : TrajLink4D Nc (j + 1))).comp
          continuous_snd

/-- **`EMJ0` (`continuous_pyrCondExpect_joint`).** The pyramid's conditional mean is continuous
    jointly in the coarsest field and the trajectory. -/
theorem continuous_pyrCondExpect_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (M r R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    {F : (Link4D (scaleBox4D r (cube4 M)) → G) → ℝ} (hF_c : Continuous F) :
    Continuous (fun q : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) ↦
      pyrCondExpect G s aSeq β₀ M r R z F q.1 q.2) := by
  have : IsProbabilityMeasure (pyrLinkHaar G M r R z) := by
    unfold pyrLinkHaar; infer_instance
  let f_B : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ iterTrajBoltzmann G s aSeq β₀ (cube4 M) r q.1 q.2
  let f_F : (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) → ℝ :=
    fun q ↦ F (trajTopConfig q.1 q.2)
  let patchFn : ((Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G)) ×
        (Subtype (pyrLinkPred M r R z) → G) →
      (Link4D (cube4 M) → G) × (TrajLink4D (cube4 M) r → G) :=
    fun p ↦ (p.1.1, patchPyrTraj M r R z p.2 p.1.2)
  have hpatch_c : Continuous patchFn :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_patchPyrTraj_pair G M r R z).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hB_p : Continuous (f_B ∘ patchFn) :=
    (continuous_iterTrajBoltzmann_joint G hs aSeq β₀ (cube4 M) r).comp hpatch_c
  have hF_p : Continuous (f_F ∘ patchFn) :=
    (hF_c.comp (continuous_trajTopConfig_joint G (cube4 M) r)).comp hpatch_c
  have hden_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)))
    hB_p isCompact_univ
  simp only [Measure.restrict_univ] at hden_s
  have hnum_s := continuous_parametric_integral_of_continuous
    (μ := pyrLinkHaar G M r R z)
    (f := fun q u_in ↦ f_B (patchFn (q, u_in)) * f_F (patchFn (q, u_in)))
    (hB_p.mul hF_p) isCompact_univ
  simp only [Measure.restrict_univ] at hnum_s
  exact hnum_s.div hden_s fun q ↦
    (pyrCondPartition_pos G hs aSeq β₀ M r R z q.1 q.2).ne'

/-! ## Section 1 (`EMJ1`). Rules of the ladder's expectation on continuous functions -/

/-- **`EMJ1` (`continuous_iterTowerBoltzmann4D`).** The ladder's weight is continuous. -/
theorem continuous_iterTowerBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (iterTowerBoltzmann4D G s aSeq β₀ Nc r) :=
  (continuous_iterTowerKerProd G hs aSeq Nc r).mul
    ((continuous_wilsonBoltzmann4D G hs β₀).comp (continuous_towerTopConfig r))

/-- **`EMJ1` (`iterTowerBoltzmann4D_pos`).** The ladder's weight is positive. -/
theorem iterTowerBoltzmann4D_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (tr : ScaleTower4D G Nc r) :
    0 < iterTowerBoltzmann4D G s aSeq β₀ Nc r tr :=
  mul_pos (iterTowerKerProd_pos G hs aSeq Nc r tr) (wilsonBoltzmann4D_pos s β₀ _)

/-- **`EMJ1` (`integrable_iterTowerBoltzmann4D_mul`).** The ladder's weight times a continuous
    function is integrable. -/
theorem integrable_iterTowerBoltzmann4D_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : ScaleTower4D G Nc r → ℝ} (hF : Continuous F) :
    Integrable (fun tr ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F tr)
      (towerHaar4D G Nc r) :=
  ((continuous_iterTowerBoltzmann4D G hs aSeq β₀ Nc r).mul hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **`EMJ1` (`iterTowerExpect4D_mono`).** The ladder's expectation is monotone on continuous
    functions. -/
theorem iterTowerExpect4D_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F₁ F₂ : ScaleTower4D G Nc r → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (hle : ∀ tr, F₁ tr ≤ F₂ tr) :
    iterTowerExpect4D G s aSeq β₀ Nc r F₁ ≤ iterTowerExpect4D G s aSeq β₀ Nc r F₂ := by
  unfold iterTowerExpect4D
  rw [iterTowerBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)).le
  exact integral_mono (integrable_iterTowerBoltzmann4D_mul G hs aSeq β₀ Nc r h₁)
    (integrable_iterTowerBoltzmann4D_mul G hs aSeq β₀ Nc r h₂)
    (fun tr ↦ mul_le_mul_of_nonneg_left (hle tr)
      (iterTowerBoltzmann4D_pos G hs aSeq β₀ Nc r tr).le)

/-- **`EMJ1` (`iterTowerExpect4D_add_const_mul`).** The ladder's expectation of
    `F₁ + c F₂`, for continuous `F₁`, `F₂`. -/
theorem iterTowerExpect4D_add_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F₁ F₂ : ScaleTower4D G Nc r → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂) (c : ℝ) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ F₁ tr + c * F₂ tr) =
      iterTowerExpect4D G s aSeq β₀ Nc r F₁ + c * iterTowerExpect4D G s aSeq β₀ Nc r F₂ := by
  have hi₁ := integrable_iterTowerBoltzmann4D_mul G hs aSeq β₀ Nc r h₁
  have hi₂ := integrable_iterTowerBoltzmann4D_mul G hs aSeq β₀ Nc r h₂
  have hfun : (fun tr : ScaleTower4D G Nc r ↦
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * (F₁ tr + c * F₂ tr)) =
      fun tr ↦ iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F₁ tr +
        c * (iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F₂ tr) := by
    funext tr
    ring
  change (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * (F₁ tr + c * F₂ tr)
          ∂(towerHaar4D G Nc r)) /
      (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r)) =
    (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F₁ tr ∂(towerHaar4D G Nc r)) /
      (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r)) +
    c * ((∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr * F₂ tr ∂(towerHaar4D G Nc r)) /
      (∫ tr : ScaleTower4D G Nc r,
        iterTowerBoltzmann4D G s aSeq β₀ Nc r tr ∂(towerHaar4D G Nc r)))
  rw [hfun, integral_add hi₁ (hi₂.const_mul c), integral_const_mul, add_div, mul_div_assoc]

/-- **`EMJ1` (`iterTowerExpect4D_topConfig_eq_ymExpect4D`).** On a continuous function of the
    finest configuration the ladder's expectation is Wilson's. -/
theorem iterTowerExpect4D_topConfig_eq_ymExpect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    iterTowerExpect4D G s aSeq β₀ Nc r (fun tr ↦ F (towerTopConfig r tr)) =
      ymExpect4D G s β₀ (scaleBox4D r Nc) F := by
  have h := iterTowerExpect4D_indicator_topConfig_eq_ymExpect4D G hs aSeq β₀ Nc r
    MeasurableSet.univ hF
  simp only [Set.indicator_univ] at h
  exact h

/-! ## Section 2 (`EMJ2`). The step -/

/-- **`EMJ2`
    (`ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`).** THE STEP:
    UNDER WILSON'S MEASURE ON THE LADDER'S FINEST BOX, THE WEIGHTED EXPONENTIAL MOMENT OF A
    CONDITIONAL MEAN GIVEN THE OUTSIDE OF A SET OF FINEST LINKS IS AT MOST THE LADDER'S
    WEIGHTED EXPONENTIAL MOMENT OF THE CONDITIONAL MEAN OVER THE PYRAMID, WHEN THE PYRAMID'S
    FINEST LINKS LIE IN THE SET. -/
theorem ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (P_top : Link4D (scaleBox4D (r + 1) (cube4 M)) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M z (coarseProjSite (r + 1) e.1) ≤ R' → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ χ U * Real.exp (a * (b U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  -- the exterior weight
  obtain ⟨Gx, hGx⟩ : ∃ Gx : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ,
      Gx = fun U ↦ χ U * Real.exp (a * (b U - c)) := ⟨_, rfl⟩
  have hGx_apply : ∀ U, Gx U = χ U * Real.exp (a * (b U - c)) := fun U ↦ by rw [hGx]
  have hGxc : Continuous Gx := by
    rw [hGx]
    exact hχ.mul (Real.continuous_exp.comp (continuous_const.mul (hb.sub continuous_const)))
  have hGx_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → Gx U₁ = Gx U₂ := by
    intro U₁ U₂ h
    rw [hGx_apply U₁, hGx_apply U₂, hχ_ext U₁ U₂ h, hb_ext U₁ U₂ h]
  -- continuity on the ladder
  have htopc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      towerTopConfig (r + 1) tr) := continuous_towerTopConfig (r + 1)
  have hpc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (continuous_pyrCondExpect_joint G hs aSeq β₀ M (r + 1) R' z hψ).comp
      ((continuous_towerBotConfig (r + 1)).prodMk
        (continuous_snd.comp (towerToTrajHomeomorph G (cube4 M) (r + 1)).continuous))
  -- the finest configuration of the trajectory
  have htop : ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
        (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 = towerTopConfig (r + 1) tr :=
    fun tr ↦
      (towerToTrajHomeomorph_bot_top_and_boltzmann_eq G s aSeq β₀ (cube4 M) (r + 1) tr).2.1
  have hGextc : Continuous (fun ω : TrajLink4D (cube4 M) (r + 1) → G ↦
      Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω)) :=
    hGxc.comp (continuous_trajTopConfig G (fun _ : Link4D (cube4 M) ↦ (1 : G)))
  have hGext_ext : ∀ ω₁ ω₂ : TrajLink4D (cube4 M) (r + 1) → G,
      (∀ q : TrajLink4D (cube4 M) (r + 1), ¬ pyrLinkPred M (r + 1) R' z q → ω₁ q = ω₂ q) →
      Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω₁) =
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω₂) := by
    intro ω₁ ω₂ h
    refine hGx_ext _ _ fun e he ↦ ?_
    exact h ⟨⟨r, Nat.lt_succ_self r⟩, e⟩ fun hq ↦ he (hgeo e hq)
  -- the ladder's law of the pyramid, for the exterior weight
  have hT2 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (1 : ℝ) *
          Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
          ψ (towerTopConfig (r + 1) tr)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (1 : ℝ) *
          Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (iterTowerExpect4D_eq_coarse_iterTrajExpect_and_pyrCondExpect G hs aSeq β₀).2 z
      (H_coarse := fun _ ↦ (1 : ℝ))
      (G_ext := fun ω ↦ Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G)) ω))
      (F := ψ) continuous_const hGextc hψ hGext_ext
  have hL : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦ (1 : ℝ) *
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
        ψ (towerTopConfig (r + 1) tr)) =
      fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr) := by
    funext tr
    rw [htop tr, one_mul]
  have hR : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦ (1 : ℝ) *
        Gx (trajTopConfig (fun _ : Link4D (cube4 M) ↦ (1 : G))
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) =
      fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 := by
    funext tr
    rw [htop tr, one_mul]
  rw [hL, hR] at hT2
  -- continuity of the pieces
  have hH₁c : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      Gx U * (1 - a * b U)) := hGxc.mul (continuous_const.sub (continuous_const.mul hb))
  have hGψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      Gx U * ψ U) := hGxc.mul hψ
  have hGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      Gx U * b U) := hGxc.mul hb
  have haGbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      a * (Gx U * b U)) := continuous_const.mul hGbc
  have hA : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr))) :=
    hH₁c.comp htopc
  have hBc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) *
        pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    (hGxc.comp htopc).mul hpc
  have hF₁c : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
        a * (Gx (towerTopConfig (r + 1) tr) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) :=
    hA.add (continuous_const.mul hBc)
  have hF₂c : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      χ (towerTopConfig (r + 1) tr) *
        Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
          (towerBotConfig (r + 1) tr)
          (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) :=
    (hχ.comp htopc).mul
      (Real.continuous_exp.comp (continuous_const.mul (hpc.sub continuous_const)))
  -- the convexity of the exponential, at every point of the ladder
  have hpt : ∀ tr : ScaleTower4D G (cube4 M) (r + 1),
      Gx (towerTopConfig (r + 1) tr) * (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) ≤
        χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c)) := by
    intro tr
    obtain ⟨pt, hpt⟩ : ∃ pt : ℝ, pt = pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
        (towerBotConfig (r + 1) tr) (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 :=
      ⟨_, rfl⟩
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
  have hmono := iterTowerExpect4D_mono G hs aSeq β₀ (cube4 M) (r + 1) hF₁c hF₂c hpt
  -- the left side is Wilson's expectation of the exterior weight
  have hsplit : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) =
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr))) +
        a * iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
          (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) :=
    iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) (r + 1) hA hBc a
  have e1 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          (1 - a * b (towerTopConfig (r + 1) tr))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * (1 - a * b U)) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1) hH₁c
  have e2 : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) * ψ (towerTopConfig (r + 1) tr)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * ψ U) :=
    iterTowerExpect4D_topConfig_eq_ymExpect4D G hs aSeq β₀ (cube4 M) (r + 1) hGψc
  have e3 : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * ψ U) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    hlaw Gx hGxc hGx_ext
  have hB_eq : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
          pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    hT2.symm.trans (e2.trans e3)
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * (1 - a * b U)) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ a * (Gx U * b U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) (cube4 M))
      hH₁c haGbc
  have hcm : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ a * (Gx U * b U)) =
      a * ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ Gx U * b U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β₀
      (scaleBox4D (r + 1) (cube4 M)) a (fun U ↦ Gx U * b U)
  have hfun : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
        Gx U * (1 - a * b U) + a * (Gx U * b U)) =
      fun U ↦ χ U * Real.exp (a * (b U - c)) := by
    funext U
    rw [hGx_apply U]
    ring
  have hE : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ Gx (towerTopConfig (r + 1) tr) *
            (1 - a * b (towerTopConfig (r + 1) tr)) +
          a * (Gx (towerTopConfig (r + 1) tr) *
            pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ (towerBotConfig (r + 1) tr)
              (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2)) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ χ U * Real.exp (a * (b U - c))) := by
    rw [hsplit, e1, hB_eq, ← hcm, ← hadd, hfun]
  exact (le_of_eq hE.symm).trans hmono

/-! ## Section 3 (`EMJ3`). The form with the absolute value -/

/-- **`EMJ3`
    (`ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_pyrCondExpect`).** For
    every real `a`, the weighted exponential moment of `a |b - c|` under Wilson's measure is at
    most the sum of the ladder's weighted exponential moments of `a (pyrCondExpect ψ - c)` and of
    `-a (pyrCondExpect ψ - c)`. -/
theorem ymExpect4D_weight_mul_exp_abs_exteriorMean_le_iterTowerExpect4D_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' : ℕ} [NeZero M]
    (z : Site4D (cube4 M))
    (P_top : Link4D (scaleBox4D (r + 1) (cube4 M)) → Prop)
    (hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M z (coarseProjSite (r + 1) e.1) ≤ R' → P_top e)
    {ψ b χ : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ}
    (hψ : Continuous ψ) (hb : Continuous b) (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hb_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → b U₁ = b U₂)
    (hχ_ext : ∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      (∀ e, ¬ P_top e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ P_top e → U₁ e = U₂ e) → G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * ψ U) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M)) (fun U ↦ G_ext U * b U))
    (a c : ℝ) :
    ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ χ U * Real.exp (a * |b U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (towerTopConfig (r + 1) tr) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' z ψ
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦ b U - c) :=
    hb.sub continuous_const
  have hLc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ U * Real.exp (a * |b U - c|)) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc.abs))
  have hPc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ U * Real.exp (a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hNc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ U * Real.exp (-a * (b U - c))) :=
    hχ.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hSc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) := hPc.add hNc
  have hpt : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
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
    (scaleBox4D (r + 1) (cube4 M)) hLc hSc hpt
  have hadd : ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
        (fun U ↦ χ U * Real.exp (a * (b U - c)) + χ U * Real.exp (-a * (b U - c))) =
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ χ U * Real.exp (a * (b U - c))) +
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ χ U * Real.exp (-a * (b U - c))) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (scaleBox4D (r + 1) (cube4 M))
      hPc hNc
  rw [hadd] at hmono
  have hP := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ z P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw a c
  have hN := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ z P_top hgeo hψ hb hχ hχ0 hb_ext hχ_ext hlaw (-a) c
  exact hmono.trans (add_le_add hP hN)

end

end Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
