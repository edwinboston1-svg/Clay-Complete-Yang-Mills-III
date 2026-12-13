/-
  Aperanton.RegionalFourPointBufferStep4D
  The buffer step of the four-point ratio inequality in the tree gauge, for bounded measurable
  functions: from the four-point inequality over a region at the exterior data whose buffer
  part is in the support of a cutoff, the four-point inequality over the region and its
  buffer at every two exterior data.
-/
import Aperanton.RegionalFourPointInnerSideStep4D

/-!
# The buffer step of the four-point ratio inequality

Root 897's ratio form holds at exteriors that are CLEAN near the region (small collar
plaquettes, aligned active coarse links). Roots 902 and 904 ask the four-point inequality at
EVERY two exteriors. The passage is a BUFFER: a second region `Λ_buf` around the first, and a
cutoff `κ ≥ 0` of the buffer's values supported where they are clean. The functions in the
integrand are bounded and measurable (the chart indicator of the region is one of them), so the
union Fubini of root 904 is restated here for an integrable integrand.

WHAT THE MODULE PROVES.

* `BUF0` (`integral_patchNonTree_union_eq_of_integrable`). Fubini for the non-tree bonds of a
  union of two disjoint regions, for an integrand whose pullback to the product is integrable.
* `BUF1` (`integrable_regTreeGauge_prod_of_measurable`,
  `regTreeGaugeIntegral_union_eq_of_measurable`). For a bounded measurable `h`: the pullback of
  `kernel · Wilson · h` to the product of the two sets of bonds is integrable; the regional
  integral over the union is the integral, over the buffer's bonds, of the regional integral
  over the first region at the glued data, and that inner integral is integrable in the
  buffer's values.
* `BUF2` (`regTreeGaugeIntegral_fourPoint_buffer`). THE BUFFER STEP: for bounded measurable
  `f`, `g`, `κh` with `κh = κ(buffer values) ≥ 0`, if the four-point inequality of `(f, g)`
  over `Λ_B` holds at every two exterior data whose buffer parts have `κ > 0`, then the
  four-point inequality of `(f · κh, g · κh)` over `Λ_B ∪ Λ_buf` holds at EVERY two exterior
  data, with the same constant. With `κ = 1` it is the enlargement of a four-point inequality
  from a region to a larger one, for bounded measurable functions.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every doubled 4D torus
`Nf = 2 Nc`, every pair of disjoint regions of blocks, every continuous `s`, every `a`, `β`,
coarse field, bounded measurable `f`, `g`, `κh`, real `C`.
-/

set_option autoImplicit false

namespace Aperanton.RegionalFourPointBufferStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalFourPointInnerSideStep4D

noncomputable section

/-! ## Section 0 (`BUF0`). Fubini for an integrable integrand -/

/-- **`BUF0` (`integral_patchNonTree_union_eq_of_integrable`).** FUBINI FOR THE NON-TREE BONDS
    OF A UNION OF TWO DISJOINT REGIONS, FOR AN INTEGRAND WHOSE PULLBACK TO THE PRODUCT IS
    INTEGRABLE. -/
theorem integral_patchNonTree_union_eq_of_integrable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    (g : (NonTreeLink4D Nc Nf → G) → ℝ)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G)
    (hint : Integrable (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)))
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i))) :
    (∫ W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
        g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i))) =
      ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, ∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
        g (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m) ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_m) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  let idx := regUnionIdxEquiv hNf Λ_m Λ_i hdisj
  let Θ : ((NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G)) ≃ᵐ
      (NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx)
  have hΘ : MeasurePreserving Θ
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i))
      (nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i)) := by
    unfold nonTreeInHaar4D
    exact (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ probHaar G) idx).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ probHaar G))
  have hΘm : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (x : NonTreeIn4D Nc Nf hNf Λ_m),
      Θ (W_m, W_i) ⟨x.1, Finset.mem_union_left _ x.2⟩ = W_m x := by
    intro W_m W_i x
    change Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx
      ((Equiv.sumPiEquivProdPi
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm (W_m, W_i))
      (idx (Sum.inl x)) = W_m x
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hΘi : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (x : NonTreeIn4D Nc Nf hNf Λ_i),
      Θ (W_m, W_i) ⟨x.1, Finset.mem_union_right _ x.2⟩ = W_i x := by
    intro W_m W_i x
    change Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx
      ((Equiv.sumPiEquivProdPi
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm (W_m, W_i))
      (idx (Sum.inr x)) = W_i x
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hpatch : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G),
      patchNonTree hNf (Λ_m ∪ Λ_i) (Θ (W_m, W_i)) W_o =
        patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o) :=
    fun W_m W_i ↦ patchNonTree_union_eq hNf Λ_m Λ_i W_m W_i W_o (Θ (W_m, W_i))
      (hΘm W_m W_i) (hΘi W_m W_i)
  calc (∫ W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
        g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i)))
      = ∫ p : (NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
          g (patchNonTree hNf (Λ_m ∪ Λ_i) (Θ p) W_o)
          ∂((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
        (hΘ.integral_comp' (fun W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G ↦
          g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o))).symm
    _ = ∫ p : (NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
          g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))
          ∂((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        change g (patchNonTree hNf (Λ_m ∪ Λ_i) (Θ (p.1, p.2)) W_o) =
          g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))
        rw [hpatch p.1 p.2]
    _ = ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, ∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
          g (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m) ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) :=
        MeasureTheory.integral_prod_symm _ hint

/-! ## Section 1 (`BUF1`). The regional integral of a bounded measurable function -/

/-- **`BUF1` (`integrable_regTreeGauge_prod_of_measurable`).** For a bounded measurable `h`, the
    pullback of `kernel · Wilson · h` to the product of the bonds of the two regions is
    integrable. -/
theorem integrable_regTreeGauge_prod_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    Integrable (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) *
        h (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))))
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_m) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  have hglue : Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ regGlueOut hNf Λ_m Λ_i p.2 W_o) :=
    (continuous_regGlueOut_pair G hNf Λ_m Λ_i).comp
      (continuous_snd.prodMk continuous_const)
  have hfield : Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) :=
    (continuous_extendTreeOne_field G).comp
      ((continuous_patchNonTree_pair G hNf Λ_m).comp (continuous_fst.prodMk hglue))
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U') :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hwp : Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)))) :=
    hw.comp hfield
  have hdom : Integrable (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)))) * Bh)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (hwp.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) Vc *
        wilsonBoltzmann4D s β
          (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) *
        h (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)))) :=
    hwp.measurable.mul (hh_m.comp hfield.measurable)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  have hwpos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) Vc *
      wilsonBoltzmann4D s β
        (extendTreeOne (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))) :=
    mul_pos (stapledBlockKer_pos G hs a _ Vc) (wilsonBoltzmann4D_pos s β _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hwpos]
  exact mul_le_mul_of_nonneg_left (hh_b _) hwpos.le

/-- **`BUF1` (`regTreeGaugeIntegral_union_eq_of_measurable`).** For a bounded measurable `h`:
    the regional integral over a union of two disjoint regions is the integral, over the bonds
    of the second, of the regional integral over the first at the glued exterior data; and the
    inner integral is integrable in the second region's values. -/
theorem regTreeGaugeIntegral_union_eq_of_measurable
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h : (Link4D Nf → G) → ℝ} (hh_m : Measurable h) {Bh : ℝ} (hh_b : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    Integrable (fun W_i : NonTreeIn4D Nc Nf hNf Λ_i → G ↦
        regTreeGaugeIntegral G hNf Λ_m s a β h Vc (regGlueOut hNf Λ_m Λ_i W_i W_o))
      (nonTreeInHaar4D G Nc Nf hNf Λ_i) ∧
    regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β h Vc W_o =
      ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G,
        regTreeGaugeIntegral G hNf Λ_m s a β h Vc (regGlueOut hNf Λ_m Λ_i W_i W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_m) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  have hint := integrable_regTreeGauge_prod_of_measurable G hNf Λ_m Λ_i hs a β hh_m hh_b Vc W_o
  refine ⟨hint.integral_prod_right, ?_⟩
  exact integral_patchNonTree_union_eq_of_integrable G hNf Λ_m Λ_i hdisj
    (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) Vc *
        wilsonBoltzmann4D s β (extendTreeOne W) * h (extendTreeOne W))
    W_o hint

/-! ## Section 2 (`BUF2`). The buffer step -/

/-- **`BUF2` (`regTreeGaugeIntegral_fourPoint_buffer`).** THE BUFFER STEP: IF THE FOUR-POINT
    INEQUALITY OF `(f, g)` OVER `Λ_B` HOLDS AT EVERY TWO EXTERIOR DATA WHOSE BUFFER PARTS ARE IN
    THE SUPPORT OF THE CUTOFF, THEN THE FOUR-POINT INEQUALITY OF `(f · κh, g · κh)` OVER
    `Λ_B ∪ Λ_buf` HOLDS AT EVERY TWO EXTERIOR DATA, WITH THE SAME CONSTANT. -/
theorem regTreeGaugeIntegral_fourPoint_buffer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_B Λ_buf : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_B Λ_buf)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {f g κh : (Link4D Nf → G) → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g) (hκ_m : Measurable κh)
    {Bf Bg Bκ : ℝ} (hf_b : ∀ U, |f U| ≤ Bf) (hg_b : ∀ U, |g U| ≤ Bg)
    (hκ_b : ∀ U, |κh U| ≤ Bκ)
    (κ : (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ)
    (hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ κ b)
    (hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ_B → G) (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (W : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      κh (extendTreeOne (patchNonTree hNf Λ_B W_B (regGlueOut hNf Λ_B Λ_buf b W))) = κ b)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G), 0 < κ b → 0 < κ b' →
      ∀ (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b W) *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b' W') ≤
        C * (regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf b' W') *
          regTreeGaugeIntegral G hNf Λ_B s a β g Vc (regGlueOut hNf Λ_B Λ_buf b W)))
    (W W' : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) :
    regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * κh U) Vc W *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * κh U) Vc W' ≤
      C * (regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * κh U) Vc W' *
        regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * κh U) Vc W) := by
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_buf) := by
    unfold nonTreeInHaar4D; infer_instance
  have hfκ_m : Measurable (fun U : Link4D Nf → G ↦ f U * κh U) := hf_m.mul hκ_m
  have hgκ_m : Measurable (fun U : Link4D Nf → G ↦ g U * κh U) := hg_m.mul hκ_m
  have hfκ_b : ∀ U : Link4D Nf → G, |f U * κh U| ≤ |Bf| * |Bκ| := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hf_b U).trans (le_abs_self Bf)) ((hκ_b U).trans (le_abs_self Bκ))
      (abs_nonneg _) (abs_nonneg _)
  have hgκ_b : ∀ U : Link4D Nf → G, |g U * κh U| ≤ |Bg| * |Bκ| := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hg_b U).trans (le_abs_self Bg)) ((hκ_b U).trans (le_abs_self Bκ))
      (abs_nonneg _) (abs_nonneg _)
  -- the inner integrals, as functions of the buffer's values
  obtain ⟨φ, hφ⟩ : ∃ φ : (NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ, φ = fun V b ↦
      regTreeGaugeIntegral G hNf Λ_B s a β (fun U ↦ f U * κh U) Vc
        (regGlueOut hNf Λ_B Λ_buf b V) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : (NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_buf → G) → ℝ, γ = fun V b ↦
      regTreeGaugeIntegral G hNf Λ_B s a β (fun U ↦ g U * κh U) Vc
        (regGlueOut hNf Λ_B Λ_buf b V) := ⟨_, rfl⟩
  have hφi : ∀ V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      Integrable (φ V) (nonTreeInHaar4D G Nc Nf hNf Λ_buf) := fun V ↦ by
    rw [hφ]
    exact (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_B Λ_buf hdisj hs a β
      hfκ_m hfκ_b Vc V).1
  have hγi : ∀ V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      Integrable (γ V) (nonTreeInHaar4D G Nc Nf hNf Λ_buf) := fun V ↦ by
    rw [hγ]
    exact (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_B Λ_buf hdisj hs a β
      hgκ_m hgκ_b Vc V).1
  have hTf : ∀ V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ f U * κh U) Vc V =
        ∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, φ V b
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf) := fun V ↦ by
    rw [hφ]
    exact (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_B Λ_buf hdisj hs a β
      hfκ_m hfκ_b Vc V).2
  have hTg : ∀ V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ_B ∪ Λ_buf) s a β (fun U ↦ g U * κh U) Vc V =
        ∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, γ V b
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf) := fun V ↦ by
    rw [hγ]
    exact (regTreeGaugeIntegral_union_eq_of_measurable G hNf Λ_B Λ_buf hdisj hs a β
      hgκ_m hgκ_b Vc V).2
  -- the inner integral of `h · κh` is `κ(b)` times the inner integral of `h`
  have hpull : ∀ (h : (Link4D Nf → G) → ℝ) (V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      regTreeGaugeIntegral G hNf Λ_B s a β (fun U ↦ h U * κh U) Vc
          (regGlueOut hNf Λ_B Λ_buf b V) =
        κ b * regTreeGaugeIntegral G hNf Λ_B s a β h Vc (regGlueOut hNf Λ_B Λ_buf b V) := by
    intro h V b
    unfold regTreeGaugeIntegral
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_B ↦ ?_)
    change _ * _ * (h _ * κh (extendTreeOne (patchNonTree hNf Λ_B W_B
      (regGlueOut hNf Λ_B Λ_buf b V)))) = κ b * (_ * _ * h _)
    rw [hκ_eq W_B b V]
    ring
  have hφ_eq : ∀ (V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      φ V b = κ b * regTreeGaugeIntegral G hNf Λ_B s a β f Vc
        (regGlueOut hNf Λ_B Λ_buf b V) := fun V b ↦ by
    rw [hφ]
    exact hpull f V b
  have hγ_eq : ∀ (V : NonTreeOut4D Nc Nf hNf (Λ_B ∪ Λ_buf) → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      γ V b = κ b * regTreeGaugeIntegral G hNf Λ_B s a β g Vc
        (regGlueOut hNf Λ_B Λ_buf b V) := fun V b ↦ by
    rw [hγ]
    exact hpull g V b
  -- the pointwise inequality
  have hpt : ∀ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
      φ W z.1 * γ W' z.2 ≤ C * (γ W z.1 * φ W' z.2) := fun z ↦ by
    rw [hφ_eq W z.1, hγ_eq W' z.2, hγ_eq W z.1, hφ_eq W' z.2]
    rcases (hκ0 z.1).eq_or_lt with h1 | h1
    · rw [← h1]
      simp
    · rcases (hκ0 z.2).eq_or_lt with h2 | h2
      · rw [← h2]
        simp
      · have h := hfour z.1 z.2 h1 h2 W W'
        have hk : 0 ≤ κ z.1 * κ z.2 := mul_nonneg h1.le h2.le
        have h' := mul_le_mul_of_nonneg_left h hk
        calc κ z.1 * regTreeGaugeIntegral G hNf Λ_B s a β f Vc
                (regGlueOut hNf Λ_B Λ_buf z.1 W) *
              (κ z.2 * regTreeGaugeIntegral G hNf Λ_B s a β g Vc
                (regGlueOut hNf Λ_B Λ_buf z.2 W'))
            = κ z.1 * κ z.2 *
                (regTreeGaugeIntegral G hNf Λ_B s a β f Vc (regGlueOut hNf Λ_B Λ_buf z.1 W) *
                  regTreeGaugeIntegral G hNf Λ_B s a β g Vc
                    (regGlueOut hNf Λ_B Λ_buf z.2 W')) := by ring
          _ ≤ κ z.1 * κ z.2 *
                (C * (regTreeGaugeIntegral G hNf Λ_B s a β f Vc
                    (regGlueOut hNf Λ_B Λ_buf z.2 W') *
                  regTreeGaugeIntegral G hNf Λ_B s a β g Vc
                    (regGlueOut hNf Λ_B Λ_buf z.1 W))) := h'
          _ = C * (κ z.1 * regTreeGaugeIntegral G hNf Λ_B s a β g Vc
                  (regGlueOut hNf Λ_B Λ_buf z.1 W) *
                (κ z.2 * regTreeGaugeIntegral G hNf Λ_B s a β f Vc
                  (regGlueOut hNf Λ_B Λ_buf z.2 W'))) := by ring
  have hL : (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, φ W b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) *
      (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, γ W' b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
        φ W z.1 * γ W' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) :=
    (MeasureTheory.integral_prod_mul (φ W) (γ W')).symm
  have hR : (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, φ W' b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) *
      (∫ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, γ W b
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_buf)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) × (NonTreeIn4D Nc Nf hNf Λ_buf → G),
        γ W z.1 * φ W' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) := by
    rw [mul_comm]
    exact (MeasureTheory.integral_prod_mul (γ W) (φ W')).symm
  have hintL : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_buf → G) ↦ φ W z.1 * γ W' z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) :=
    (hφi W).mul_prod (hγi W')
  have hintR : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_buf → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_buf → G) ↦ γ W z.1 * φ W' z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_buf).prod (nonTreeInHaar4D G Nc Nf hNf Λ_buf)) :=
    (hγi W).mul_prod (hφi W')
  rw [hTf W, hTg W', hTf W', hTg W, hL, hR, ← integral_const_mul]
  exact integral_mono hintL (hintR.const_mul C) hpt

end

end Aperanton.RegionalFourPointBufferStep4D
