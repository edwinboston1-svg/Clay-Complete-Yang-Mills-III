/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.SmallFieldBrascampLiebFibre4D
import Aperanton.UVMultiscalePolymerDescent4D

/-!
# Curved compact-group Schur saddle pullback, dispersion-cancelling wire normalizer,
and one-step `SchurUVTargetBall` bridge (`Aperanton.CurvedSchurSaddlePushforward4D`)

Serves `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 34,
rows `CSSP1` to `CSSP5`. `IntraBlockFibreWeld4D` (header line 16) noted that no theorem in the
library compared the curved compact-group `nonTreeHaar4D` integral of a blocked lattice weight
against a multi-component Lie-algebra Gaussian with Hessian `nonTreeHessMat`, while
`BlockedWeightSchurExtraction4D` (`BWS1`–`BWS5`) proved the Euclidean/abelian Schur pushforward,
compact-group variational action `S_cl_step`, Mobius cluster decomposition, and `SchurUVTargetBall`
without pulling `stepSmallFieldWeight` back to `49 |Nc|` Lie-algebra coordinates or cancelling the
`192`-path internal dispersion inside `stapledLinkNorm`.

## What this file holds

* **`CSSP1` (Measurable intra-block-gauge-invariant indicator `nonTreeHaar4D` reduction):**
  Upgrades `CovariantStapledBlockGauge4D.integral_linkHaar4D_eq_nonTree_integral` from globally
  continuous integrands to `S.indicator F` for any `MeasurableSet S` and continuous `F` invariant
  under intra-block gauge rotations (`coarseGaugeOf g = 1`), yielding exact unit-Jacobian `49 |Nc|`
  `nonTreeHaar4D` integral representations of both `stepSmallFieldWeight` and
  `cellPolymerBlockWeight`.
* **`CSSP2` (Joint `49 |Nc|` Lie-algebra saddle pullback & doubled-cover `haarChartConst`
  cancellation):** Proves by Fubini induction over `Fin n` and `Fintype.equivFin` that on any
  doubled 4D torus `Nf = 2 * Nc`, the `nonTreeHaar4D (carrierRange L) Nc Nf` integral of any
  continuous observable `F` over `{W | ∀ w, (W₀ w)⁻¹ * W w ∈ expBall H hCl r}` (`0 < r ≤
  haarChartRadius H hCl`) equals `haarChartConst H hCl ^ (49 * ∏ μ, Nc μ)` times the
  `49 |Nc|`-fold Euclidean Lie-algebra Lebesgue integral over `{ξ | ∀ w, ‖ξ w‖ ≤ r}` weighted by
  `∏ w, haarExpJacobian (chartToLie H hCl (ξ w))`, paired with exact doubled-cover cancellation
  `(haarChartConst H hCl ^ (49 * ∏ μ, boxHalf4D M₀ μ)) ^ 2 =`
  `haarChartConst H hCl ^ (49 * ∏ μ, boxFull4D M₀ μ)`.
* **`CSSP3` (Dispersion-cancelling `stapledLinkKer` reciprocal identity & two-sided wire Laplace
  bounds):** Proves the exact reciprocal ratio identity
  `(stapledLinkKer G s a U ℓ v₀)⁻¹ =`
  `∫ v, (stapledLinkKer G s a U ℓ v / stapledLinkKer G s a U ℓ v₀) ∂(probHaar G)`
  and the `stapledBlockKer` wire-reference factorization, then specializes at
  `U = expLinkCarrierRange L 1 X hX` (`‖X e‖_F ≤ δ_X`) and `v₀ = linStapledWireExp L X hX ℓ` via
  `CovariantStapledHessianWeld4D.stapledLinkKer_bch_quadratic_wire_weld` (`CSHW1d`), cancelling
  both `stapledLinkNorm` and the `192`-path internal dispersion identically to yield explicit
  `X`-independent two-sided Gaussian Laplace bounds on `(stapledLinkKer ... v₀)⁻¹`.
* **`CSSP4` (`d`-component Gaussian Schur pushforward & curved compact-group `nonTreeHaar4D`
  sandwich):** Proves by `Fin d` Fubini product the `d`-component `schurCoarseMat` Gaussian
  pushforward, two-sided `SmallCube` truncated Gaussian ratio bounds, and `d`-fold doubled-cover
  Gaussian log-ratio bound; then welds `CSSP2`, `CSSP3`, unitary plaquette Taylor bounds,
  `curved_haar_smallBall_quadratic_well`, and `nonTreeCellEquiv` around `W₀ = 1` on
  `(carrierRange L, matrixPlaq L)` into explicit two-sided upper and lower curved compact-group
  `nonTreeHaar4D` integral bounds comparing the small-ball `stapledBlockKer * wilsonBoltzmann4D`
  integral against the `lieDimSubgroup`-component `schurCoarseMat` Gaussian weight.
* **`CSSP5` (Canonical one-step `SchurUVTargetBall` constructor with `L¹` large-field bounds):**
  Constructs the canonical free-remainder-free Mobius + `coarseSmallFieldCutoff` packaging of
  one-step blocked bare Wilson `blockAlong G hs [β_bare * a₀] (wilsonTheory G hs β_bare)` (`0 < a₀
  ≤ 8`, coupled `S_cl_step s a₀ (S_cl_zero s)`) and places it inside `SchurUVTargetBall G L
  β_target M₀` **GIVEN** the named coarse patch, polymer Banach-norm, small-field wrapping, and `L¹`
  `linkHaar4D` large-field integral hypotheses.

## What this file does not prove

* **Conditional hypotheses in `CSSP5` and no `m`-step curved iteration:** `CSSP1`–`CSSP4` are
  unconditional theorems on `(G, L)`, `nonTreeHaar4D`, and `stapledBlockKer`, whereas
  `schurDressedTube_oneStep_of_curved_decomp` (`CSSP5`) takes the quantitative coarse patch,
  polymer Banach-norm, small-field wrapping (`≤ 1 / 2560`, `≤ 1 / 1280`), and `L¹` large-field
  (`≤ 1 / 5120`, `≤ 1 / 2560`) bounds on the `coarseSmallFieldCutoff`-split one-step weight as
  explicit hypotheses rather than discharging them from `CSSP4`, and does not iterate curved
  polymer-dressed block steps across `m` dyadic scales.
* **`CSSP4` expands around the flat vacuum `W₀ = 1` rather than an arbitrary coarse background:**
  `curved_nonTree_schur_integral_two_sided_sandwich` bounds the curved `nonTreeHaar4D` integral for
  coarse links `V ℓ = expEucl H hCl (B ℓ)` in a small ball `‖B ℓ‖ ≤ r_c` around `1 ∈ H` and fine
  non-tree links `W w ∈ expBall H hCl r_f` around `1 ∈ H`; it does not expand around a general
  curved variational saddle `U₀(V)` at arbitrary `V : Link4D Nc → G`.
* **Non-coldness of `SchurUVTargetBall` and `β ~ O(1)` crossover gap:** As noted in Sections 29.4
  and 30.5 of the Dressed-Chain page, `SchurUVTargetBall G L β_target M₀` is NOT `ColdAt` side `M₀`
  (it admits weak-coupling `betaUVFloor G L ≤ β ≤ β_target` Wilson theories and leaves `(S_cl_h,
  S_cl_f)` uncoupled with signed `|∫ E_lf|` bounds in `InSchurDressedUVTube`, whereas `CSSP5`
  supplies coupled `S_cl_step` and `L¹` `∫ |E_lf|` hypotheses). Moreover, on `SU(2)` single-link
  Bakry–Emery curvature (`HopfLiouvilleBianchi4D.ricci_be_antipode_sign_flip_and_peak_pos`) flips
  sign at the antipode for `r > 2` (`β > 1 / 6` in kernel units), whole-lattice `Ric + Hess` is
  negative above `β = 1 / 16` on the staggered configuration, and `β < 1 / 30` is where the mixed
  derivative bound holds. Nothing here crosses `β ~ O(1)` to `DressedDobrushinColdBase4D`.
* **`(UNB)` is not proved. The four-dimensional continuum gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.CurvedSchurSaddlePushforward4D

noncomputable section

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BlockedWeightSchurExtraction4D

local instance instNeZeroTwoMulCSSP (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1 (`CSSP1`): Measurable Intra-Block-Gauge-Invariant Indicator `nonTreeHaar4D`
Reduction -/

private lemma plaquetteHolonomy4D_gaugeTransform_cssp {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (g : Site4D N → G) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (gaugeTransform4D g U) p =
      g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by
  have hcomm : shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 =
      shiftSite4D (shiftSite4D p.1 p.2.1.2) p.2.1.1 := by
    funext ρ; unfold shiftSite4D
    have hne : p.2.1.1 ≠ p.2.1.2 := ne_of_lt p.2.2
    by_cases h1 : ρ = p.2.1.1
    · subst h1
      rw [Function.update_of_ne hne, Function.update_self,
        Function.update_self, Function.update_of_ne hne]
    · by_cases h2 : ρ = p.2.1.2
      · subst h2
        rw [Function.update_self, Function.update_of_ne (Ne.symm hne),
          Function.update_of_ne (Ne.symm hne), Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h1, Function.update_of_ne h2]
  unfold plaquetteHolonomy4D gaugeTransform4D
  dsimp only
  rw [hcomm]
  group

private lemma continuous_extendTreeOne_cssp (G : Type*) [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]; exact continuous_const
  · simp only [he]; exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)

private lemma measurePreserving_nonTree_bilateral_cssp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (g : Site4D Nf → G) :
    MeasurePreserving
      (fun W : NonTreeLink4D Nc Nf → G ↦
        fun w : NonTreeLink4D Nc Nf ↦ g w.1.1 * W w * (g (shiftSite4D w.1.1 w.1.2))⁻¹)
      (nonTreeHaar4D G Nc Nf) (nonTreeHaar4D G Nc Nf) := by
  let φ : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
    fun W w ↦ g w.1.1 * W w * (g (shiftSite4D w.1.1 w.1.2))⁻¹
  have hcont : Continuous φ :=
    continuous_pi fun w ↦ ((continuous_const.mul (continuous_apply w)).mul continuous_const)
  have hmeas : Measurable φ := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold nonTreeHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : φ ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun w : NonTreeLink4D Nc Nf ↦
        (fun u : G ↦ g w.1.1 * u * (g (shiftSite4D w.1.1 w.1.2))⁻¹) ⁻¹' (s w)) := by
    ext W; simp [φ]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hmp_w := measurePreserving_bilateral_mul G (g w.1.1) (g (shiftSite4D w.1.1 w.1.2))⁻¹
  exact hmp_w.measure_preimage (hs w).nullMeasurableSet

private lemma smallFieldSet4D_gauge_iff_cssp {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (g : Site4D N → G) (U : Link4D N → G) :
    gaugeTransform4D g U ∈ smallFieldSet4D s N ↔ U ∈ smallFieldSet4D s N := by
  dsimp only [smallFieldSet4D]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h p
    rwa [plaquetteHolonomy4D_gaugeTransform_cssp g U p, hs_conj] at hp
  · rw [plaquetteHolonomy4D_gaugeTransform_cssp g U p, hs_conj]
    exact h p

private lemma cellSmallFieldSet4D_gauge_iff_cssp {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (x : Site4D Nc) (g : Site4D Nf → G) (U : Link4D Nf → G) :
    gaugeTransform4D g U ∈ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x ↔
      U ∈ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x := by
  dsimp only [cellSmallFieldSet4D]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have h1 := h p hp
    rwa [plaquetteHolonomy4D_gaugeTransform_cssp g U p, hs_conj] at h1
  · rw [plaquetteHolonomy4D_gaugeTransform_cssp g U p, hs_conj]
    exact h p hp

/-- **CSSP1a (`indicator_linkHaar4D_eq_nonTree_integral`):**
    Upgrades `CovariantStapledBlockGauge4D.integral_linkHaar4D_eq_nonTree_integral` from globally
    continuous integrands to `S.indicator F` for any `MeasurableSet S` and continuous `F` invariant
    under intra-block gauge transformations (`coarseGaugeOf g = 1`): the `64 |Nc|`-bond `linkHaar4D`
    integral equals the `49 |Nc|`-bond `nonTreeHaar4D` integral at `extendTreeOne W` with unit
    Jacobian. -/
theorem indicator_linkHaar4D_eq_nonTree_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {S : Set (Link4D Nf → G)} (hS : MeasurableSet S)
    (hS_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, gaugeTransform4D g U ∈ S ↔ U ∈ S)
    {F : (Link4D Nf → G) → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F (gaugeTransform4D g U) = F U) :
    (∫ U : Link4D Nf → G, S.indicator F U ∂(linkHaar4D G Nf)) =
      ∫ W : NonTreeLink4D Nc Nf → G,
        S.indicator F (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf) := by
  let P : Link4D Nf → Prop := fun e ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
  let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ G) P
  let μ_tr : Measure (Subtype P → G) :=
    @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
  have : IsProbabilityMeasure μ_tr :=
    @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _
      (fun _ ↦ probHaar G) _
  have hmp : MeasurePreserving me (linkHaar4D G Nf)
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    unfold linkHaar4D nonTreeHaar4D
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4D Nf ↦ probHaar G) P
  have hsymm_eq : ∀ p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G),
      me.symm p = mergeTreeNonTree p.1 p.2 := by
    rintro ⟨U_tr, W⟩
    funext e
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
    · simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
        mergeTreeNonTree, P, he]
  have hmp_symm : MeasurePreserving me.symm
      (μ_tr.prod (nonTreeHaar4D G Nc Nf)) (linkHaar4D G Nf) := hmp.symm
  rw [← hmp_symm.map_eq, me.symm.measurableEmbedding.integral_map]
  have hmerge_cont : Continuous fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
      mergeTreeNonTree p.1 p.2 := by
    refine continuous_pi fun e ↦ ?_
    unfold mergeTreeNonTree
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : TreeLink4D Nc Nf)).comp continuous_fst
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp continuous_snd
  have hInt_prod : Integrable (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
      S.indicator F (me.symm p)) (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
    have hc : Continuous fun p ↦ F (me.symm p) := by
      simp_rw [hsymm_eq]
      exact hF_cont.comp hmerge_cont
    have hind_eq : (fun p ↦ S.indicator F (me.symm p)) =
        (me.symm ⁻¹' S).indicator (fun p ↦ F (me.symm p)) := by
      funext p
      by_cases hp : me.symm p ∈ S <;> simp [hp]
    rw [hind_eq]
    exact (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hS.preimage me.symm.measurable)
  rw [MeasureTheory.integral_prod _ hInt_prod]
  set I₀ : ℝ := ∫ W : NonTreeLink4D Nc Nf → G,
    S.indicator F (extendTreeOne W) ∂(nonTreeHaar4D G Nc Nf)
  have hslice_const : ∀ U_tr : TreeLink4D Nc Nf → G,
      (∫ W : NonTreeLink4D Nc Nf → G,
        S.indicator F (me.symm (U_tr, W)) ∂(nonTreeHaar4D G Nc Nf)) = I₀ := by
    intro U_tr
    simp_rw [hsymm_eq]
    set g₀ : Site4D Nf → G :=
      intraBlockTreeGauge hNf (mergeTreeNonTree U_tr (fun _ ↦ 1))
    have hg₀_coarse : coarseGaugeOf (Nc := Nc) g₀ = 1 :=
      coarseGaugeOf_intraBlockTreeGauge hNf _
    let bilat : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
      fun W w ↦ g₀ w.1.1 * W w * (g₀ (shiftSite4D w.1.1 w.1.2))⁻¹
    have hpt_W : ∀ W : NonTreeLink4D Nc Nf → G,
        S.indicator F (mergeTreeNonTree U_tr W) = S.indicator F (extendTreeOne (bilat W)) := by
      intro W
      have hg_eq : intraBlockTreeGauge hNf (mergeTreeNonTree U_tr W) = g₀ :=
        intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by
          simp [mergeTreeNonTree, he]
      have hgt_eq : gaugeTransform4D g₀ (mergeTreeNonTree U_tr W) = extendTreeOne (bilat W) := by
        funext e
        by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
          have hfix := intraBlockTreeGauge_fixes_tree hNf (mergeTreeNonTree U_tr W) t
          rw [hg_eq] at hfix
          rw [hfix]
          simp [extendTreeOne, he]
        · simp [extendTreeOne, he, bilat, gaugeTransform4D, mergeTreeNonTree]
      rw [← hgt_eq]
      by_cases hmem : mergeTreeNonTree U_tr W ∈ S
      · have hmem' : gaugeTransform4D g₀ (mergeTreeNonTree U_tr W) ∈ S :=
          (hS_inv g₀ hg₀_coarse _).mpr hmem
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem',
          hF_inv g₀ hg₀_coarse (mergeTreeNonTree U_tr W)]
      · have hmem' : gaugeTransform4D g₀ (mergeTreeNonTree U_tr W) ∉ S :=
          mt (hS_inv g₀ hg₀_coarse _).mp hmem
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    simp_rw [hpt_W]
    have hmp_b := measurePreserving_nonTree_bilateral_cssp G (Nc := Nc) (Nf := Nf) g₀
    have hc_ext : Continuous fun W : NonTreeLink4D Nc Nf → G ↦ F (extendTreeOne W) :=
      hF_cont.comp (continuous_extendTreeOne_cssp G)
    have hsm : AEStronglyMeasurable
        (fun W : NonTreeLink4D Nc Nf → G ↦ S.indicator F (extendTreeOne W))
        (Measure.map bilat (nonTreeHaar4D G Nc Nf)) := by
      rw [hmp_b.map_eq]
      have hind_ext : (fun W : NonTreeLink4D Nc Nf → G ↦ S.indicator F (extendTreeOne W)) =
          (extendTreeOne ⁻¹' S).indicator (fun W ↦ F (extendTreeOne W)) := by
        funext W
        by_cases hW : extendTreeOne W ∈ S <;> simp [hW]
      rw [hind_ext]
      exact hc_ext.aestronglyMeasurable.indicator
        (hS.preimage (continuous_extendTreeOne_cssp G).measurable)
    have hmap := integral_map hmp_b.measurable.aemeasurable hsm
    rw [hmp_b.map_eq] at hmap
    exact hmap.symm
  simp_rw [hslice_const]
  simp [integral_const]

/-- **CSSP1b (`stepSmallFieldWeight_eq_nonTree_integral`):**
    Exact `49 |Nc|`-bond `nonTreeHaar4D` unit-Jacobian integral representation of
    `stepSmallFieldWeight G s a w V` for every continuous intra-block-gauge-invariant fine weight
    `w : (Link4D Nf → G) → ℝ`. -/
theorem stepSmallFieldWeight_eq_nonTree_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) {w : (Link4D Nf → G) → ℝ} (hw : Continuous w)
    (hw_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, w (gaugeTransform4D g U) = w U)
    (V : Link4D Nc → G) :
    stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V =
      ∫ W : NonTreeLink4D Nc Nf → G,
        (smallFieldSet4D s Nf).indicator
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U)
          (extendTreeOne W)
        ∂(nonTreeHaar4D G Nc Nf) := by
  unfold stepSmallFieldWeight
  exact indicator_linkHaar4D_eq_nonTree_integral G hNf
    (isOpen_smallFieldSet4D hs).measurableSet
    (fun g _ U ↦ smallFieldSet4D_gauge_iff_cssp hs_conj g U)
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul hw)
    (fun g hgc U ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hgc U V, hw_inv g hgc U])

private lemma isOpen_cellSmallFieldSet4D_cssp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (x : Site4D Nc) :
    IsOpen (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x) := by
  have hplaq_cont : ∀ p : Plaquette4D Nf,
      Continuous fun U : Link4D Nf → G ↦ plaquetteHolonomy4D U p := fun p ↦ by
    let y := p.1; let μ := p.2.1.1; let ν := p.2.1.2
    exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
  have heq : cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x =
      ⋂ p ∈ cellPlaqFinset (Nf := Nf) x, {U | s 1 - s (plaquetteHolonomy4D U p) < 1} := by
    ext U; simp [cellSmallFieldSet4D]
  rw [heq]
  exact isOpen_biInter_finset fun p _ ↦
    isOpen_lt (continuous_const.sub (hs.comp (hplaq_cont p))) continuous_const

/-- **CSSP1c (`cellPolymerBlockWeight_eq_nonTree_integral`):**
    Exact `49 |Nc|`-bond `nonTreeHaar4D` unit-Jacobian integral representation of every coarse-cell
    Mayer inclusion-exclusion block weight `cellPolymerBlockWeight G s a w Γ V`. -/
theorem cellPolymerBlockWeight_eq_nonTree_integral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) {w : (Link4D Nf → G) → ℝ} (hw : Continuous w)
    (hw_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, w (gaugeTransform4D g U) = w U)
    (Γ : Finset (Site4D Nc)) (V : Link4D Nc → G) :
    cellPolymerBlockWeight G (Nf := Nf) (Nc := Nc) s a w Γ V =
      ∫ W : NonTreeLink4D Nc Nf → G,
        ((∏ x ∈ Γᶜ,
            (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne W)) *
          (∏ x ∈ Γ,
            (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ))
              (extendTreeOne W))) *
          (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) V *
            w (extendTreeOne W))
        ∂(nonTreeHaar4D G Nc Nf) := by
  let Ev : Set (Link4D Nf → G) :=
    (⋂ x ∈ Γᶜ, cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x) ∩
      (⋂ x ∈ Γ, (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ)
  let F : (Link4D Nf → G) → ℝ :=
    fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U
  have hEv_meas : MeasurableSet Ev :=
    (Finset.measurableSet_biInter _ fun x _ ↦
      (isOpen_cellSmallFieldSet4D_cssp hs x).measurableSet).inter
      (Finset.measurableSet_biInter _ fun x _ ↦
        (isOpen_cellSmallFieldSet4D_cssp hs x).measurableSet.compl)
  have hprod_eq : ∀ U : Link4D Nf → G,
      ((∏ x ∈ Γᶜ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) *
        (∏ x ∈ Γ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) *
        F U = Ev.indicator F U := fun U ↦ by
    by_cases hU : U ∈ Ev
    · have hU1 := hU.1; have hU2 := hU.2
      rw [Set.mem_iInter₂] at hU1 hU2
      have hp1 : (∏ x ∈ Γᶜ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x).indicator (fun _ ↦ (1 : ℝ)) U) = 1 :=
        Finset.prod_eq_one fun x hx ↦ Set.indicator_of_mem (hU1 x hx) _
      have hp2 : (∏ x ∈ Γ,
          (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U) = 1 :=
        Finset.prod_eq_one fun x hx ↦ Set.indicator_of_mem (hU2 x hx) _
      rw [hp1, hp2, one_mul, one_mul, Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU]
      by_cases h1 : ∀ x ∈ Γᶜ, U ∈ cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x
      · have h2 : ¬ ∀ x ∈ Γ, U ∈ (cellSmallFieldSet4D (Nc := Nc) (Nf := Nf) s x)ᶜ :=
          fun hall2 ↦ hU ⟨Set.mem_iInter₂.mpr h1, Set.mem_iInter₂.mpr hall2⟩
        push Not at h2
        obtain ⟨x₀, hx₀, hx₀_not⟩ := h2
        rw [Finset.prod_eq_zero hx₀ (Set.indicator_of_notMem hx₀_not _), mul_zero, zero_mul]
      · push Not at h1
        obtain ⟨x₀, hx₀, hx₀_not⟩ := h1
        rw [Finset.prod_eq_zero hx₀ (Set.indicator_of_notMem hx₀_not _), zero_mul, zero_mul]
  have hF_cont : Continuous F :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul hw
  unfold cellPolymerBlockWeight
  refine (integral_congr_ae (Eventually.of_forall fun U ↦ hprod_eq U)).trans ?_
  refine (indicator_linkHaar4D_eq_nonTree_integral G hNf hEv_meas
    (fun g _ U ↦ by
      simp only [Ev, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ (cellSmallFieldSet4D_gauge_iff_cssp hs_conj x g U).mp
        (h1 x hx), fun x hx ↦ mt (cellSmallFieldSet4D_gauge_iff_cssp hs_conj x g U).mpr (h2 x hx)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ (cellSmallFieldSet4D_gauge_iff_cssp hs_conj x g U).mpr
        (h1 x hx), fun x hx ↦ mt (cellSmallFieldSet4D_gauge_iff_cssp hs_conj x g U).mp (h2 x hx)⟩⟩)
    hF_cont
    (fun g hgc U ↦ by
      dsimp only [F]
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hgc U V,
        hw_inv g hgc U])).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun W ↦ (hprod_eq (extendTreeOne W)).symm)

/-! ## Section 2 (`CSSP2`): Joint `49 |Nc|` Lie-Algebra Saddle Pullback & Doubled-Cover
`haarChartConst` Cancellation -/

private lemma restrict_pi_univ_pi_cssp {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {S : ∀ i, Set (α i)} (_hS : ∀ i, MeasurableSet (S i)) :
    (Measure.pi μ).restrict (Set.univ.pi S) = Measure.pi (fun i ↦ (μ i).restrict (S i)) := by
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht)]
  have hinter : (Set.univ.pi t) ∩ (Set.univ.pi S) = Set.univ.pi (fun i ↦ t i ∩ S i) := by
    ext x; simp [forall_and]
  rw [hinter, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (ht i)).symm

private lemma setIntegral_ball_eq_closedBall_eucl_cssp {m : ℕ} {r : ℝ} (hr0 : 0 < r)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r, g x ∂volume) =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r, g x ∂volume := by
  apply setIntegral_congr_set
  change ∀ᵐ x ∂volume,
    (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r) = (x ∈ Metric.closedBall 0 r)
  rw [ae_iff]
  have hsymm : symmDiff (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) r := by
    ext x
    simp only [Set.mem_symmDiff, Metric.mem_ball, Metric.mem_closedBall, Metric.mem_sphere,
      dist_zero_right]
    exact ⟨by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd h1.le h2
        · exact le_antisymm h1 (not_lt.mp h2),
      fun heq ↦ Or.inr ⟨heq.le, by linarith⟩⟩
  have hcompl : {x : EuclideanSpace ℝ (Fin m) |
      ¬ ((x ∈ Metric.ball 0 r) = (x ∈ Metric.closedBall 0 r))} =
      symmDiff (Metric.ball 0 r) (Metric.closedBall 0 r) := by
    ext x
    change ¬ ((x ∈ Metric.ball 0 r) = (x ∈ Metric.closedBall 0 r)) ↔
      x ∈ symmDiff (Metric.ball 0 r) (Metric.closedBall 0 r)
    simp only [Set.mem_symmDiff, eq_iff_iff]
    tauto
  rw [hcompl, hsymm]
  exact MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume 0 hr0.ne'

private lemma single_coord_saddle_pullback_cssp
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hCl)
    (w₀ : H) {f : H → ℝ} (hf : Continuous f) :
    (∫ u in {u : H | w₀⁻¹ * u ∈ expBall H hCl r}, f u ∂(probHaar H)) =
      haarChartConst H hCl *
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) r,
          f (w₀ * expEucl H hCl x) * haarExpJacobian (chartToLie H hCl x) ∂volume := by
  have hmeas_ball : MeasurableSet (expBall H hCl r) := measurableSet_expBall H hCl hr
  have hmp : MeasurePreserving (fun g : H ↦ w₀ * g * 1) (probHaar H) (probHaar H) :=
    measurePreserving_bilateral_mul H w₀ 1
  have hset : {u : H | w₀⁻¹ * u ∈ expBall H hCl r} =
      (fun g : H ↦ w₀ * g * 1) '' expBall H hCl r := by
    ext u
    change w₀⁻¹ * u ∈ expBall H hCl r ↔ u ∈ (fun g : H ↦ w₀ * g * 1) '' expBall H hCl r
    simp only [Set.mem_image, mul_one]
    exact ⟨fun hu ↦ ⟨w₀⁻¹ * u, hu, mul_inv_cancel_left w₀ u⟩,
      by rintro ⟨g, hg, rfl⟩; rwa [inv_mul_cancel_left]⟩
  have hemb : MeasurableEmbedding (fun g : H ↦ w₀ * g * 1) :=
    (Homeomorph.mulRight (1 : H)).measurableEmbedding.comp
      (Homeomorph.mulLeft w₀).measurableEmbedding
  have hlhs : (∫ u in {u : H | w₀⁻¹ * u ∈ expBall H hCl r}, f u ∂(probHaar H)) =
      ∫ g in expBall H hCl r, f (w₀ * g) ∂(probHaar H) := by
    conv_lhs =>
      rw [hset, ← hmp.map_eq, hemb.setIntegral_map,
        Set.preimage_image_eq _ (fun a b hab ↦ by simpa using hab)]
    exact setIntegral_congr_fun hmeas_ball fun g _ ↦ by rw [mul_one]
  have hjac := probHaar_expBall_eq_integral_jacobian H hCl
    (f := fun g : H ↦ f (w₀ * g)) (hf.comp (continuous_const.mul continuous_id)) hr0 hr
  rw [hlhs, hjac, setIntegral_lieLebesgue_lieBall H hCl r,
    setIntegral_ball_eq_closedBall_eucl_cssp hr0]
  rfl

private lemma fin_pi_saddle_pullback_cssp
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hCl) :
    ∀ (n : ℕ) (W₀ : Fin n → H) {F : (Fin n → H) → ℝ}, Continuous F →
      (∫ W : Fin n → H, F W
          ∂(Measure.pi fun i : Fin n ↦
            (probHaar H).restrict {u : H | (W₀ i)⁻¹ * u ∈ expBall H hCl r})) =
        haarChartConst H hCl ^ n *
          ∫ ξ : Fin n → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)),
            F (fun i ↦ W₀ i * expEucl H hCl (ξ i)) *
              (∏ i : Fin n, jacEucl H hCl (ξ i))
            ∂(Measure.pi fun _ : Fin n ↦
              volume.restrict
                (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) r))
  | 0, W₀, F, _ => by
      let μA : Fin 0 → Measure H :=
        fun i ↦ (probHaar H).restrict {u : H | (W₀ i)⁻¹ * u ∈ expBall H hCl r}
      let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
      let μB : Fin 0 → Measure E :=
        fun _ ↦ volume.restrict (Metric.closedBall (0 : E) r)
      have huniqA : ∀ W : Fin 0 → H, W = (fun i ↦ Fin.elim0 i) :=
        fun W ↦ funext fun i ↦ Fin.elim0 i
      have hFA : (fun W : Fin 0 → H ↦ F W) = fun _ ↦ F (fun i ↦ Fin.elim0 i) :=
        funext fun W ↦ congrArg F (huniqA W)
      have hFB : (fun ξ : Fin 0 → E ↦ F (fun i ↦ W₀ i * expEucl H hCl (ξ i)) *
          ∏ i : Fin 0, jacEucl H hCl (ξ i)) = fun _ ↦ F (fun i ↦ Fin.elim0 i) := by
        funext ξ
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        exact congrArg F (funext fun i ↦ Fin.elim0 i)
      have hmA : (Measure.pi μA) Set.univ = 1 := by rw [Measure.pi_univ]; simp
      have hmB : (Measure.pi μB) Set.univ = 1 := by rw [Measure.pi_univ]; simp
      rw [hFA, hFB, pow_zero, one_mul, integral_const, integral_const, Measure.real_def,
        Measure.real_def, hmA, hmB, ENNReal.toReal_one, one_smul]
  | n + 1, W₀, F, hF => by
      let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
      let SA : Fin (n + 1) → Set H := fun i ↦ {u : H | (W₀ i)⁻¹ * u ∈ expBall H hCl r}
      let SB : Set E := Metric.closedBall (0 : E) r
      let μA : Fin (n + 1) → Measure H := fun i ↦ (probHaar H).restrict (SA i)
      let μB0 : Measure E := volume.restrict SB
      let μB : Fin (n + 1) → Measure E := fun _ ↦ μB0
      have : ∀ i : Fin (n + 1), IsFiniteMeasure (μA i) := fun _ ↦ inferInstance
      have : IsFiniteMeasure μB0 := ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact measure_closedBall_lt_top⟩
      have : ∀ i : Fin (n + 1), IsFiniteMeasure (μB i) := fun _ ↦ inferInstance
      have : ∀ j : Fin n, IsFiniteMeasure (μB (Fin.succ j)) := fun _ ↦ inferInstance
      let eA := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ H) 0
      let eB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
      have hmpA := MeasureTheory.measurePreserving_piFinSuccAbove μA 0
      have hmpB := MeasureTheory.measurePreserving_piFinSuccAbove μB 0
      have heA_symm : ∀ p : H × (Fin n → H), eA.symm p = @Fin.cons n (fun _ ↦ H) p.1 p.2 := by
        rintro ⟨u₀, W'⟩; funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      have heB_symm : ∀ q : E × (Fin n → E), eB.symm q = @Fin.cons n (fun _ ↦ E) q.1 q.2 := by
        rintro ⟨x₀, ξ'⟩; funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      have hconsA_cont :
          Continuous (fun p : H × (Fin n → H) ↦ @Fin.cons n (fun _ ↦ H) p.1 p.2) := by
        refine continuous_pi fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hconsB_cont :
          Continuous (fun q : E × (Fin n → E) ↦ @Fin.cons n (fun _ ↦ E) q.1 q.2) := by
        refine continuous_pi fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      have hIntA : Integrable (fun p : H × (Fin n → H) ↦ F (eA.symm p))
          ((μA 0).prod (Measure.pi fun j : Fin n ↦ μA (Fin.succAbove 0 j))) := by
        have hc : Continuous (fun p : H × (Fin n → H) ↦ F (eA.symm p)) := by
          simp_rw [heA_symm]; exact hF.comp hconsA_cont
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← hmpA.symm.map_eq, eA.symm.measurableEmbedding.integral_map,
        MeasureTheory.integral_prod _ hIntA]
      simp only [Fin.succAbove_zero]
      simp_rw [heA_symm]
      have hinner : ∀ u₀ : H,
          (∫ W' : Fin n → H, F (Fin.cons u₀ W')
            ∂(Measure.pi fun j : Fin n ↦ μA j.succ)) =
          haarChartConst H hCl ^ n *
            ∫ ξ' : Fin n → E,
              F (Fin.cons u₀ (fun j ↦ W₀ j.succ * expEucl H hCl (ξ' j))) *
                (∏ j : Fin n, jacEucl H hCl (ξ' j))
              ∂(Measure.pi fun _ : Fin n ↦ μB0) := fun u₀ ↦
        fin_pi_saddle_pullback_cssp H hCl hr0 hr n (fun j ↦ W₀ j.succ)
          (hF.comp (hconsA_cont.comp (continuous_const.prodMk continuous_id)))
      simp_rw [hinner, MeasureTheory.integral_const_mul]
      -- Swap `∫ u₀ ∂(μA 0)` and `∫ ξ' ∂(Measure.pi (fun _ : Fin n ↦ μB0))`:
      obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
      have hJ_abs : ∀ x : E, |jacEucl H hCl x| ≤ 1 := fun x ↦ by
        have hsq : |jacEucl H hCl x| ^ 2 ≤ 1 := by
          rw [sq_abs]; exact haarExpJacobian_sq_le_one (chartToLie H hCl x)
        nlinarith [abs_nonneg (jacEucl H hCl x)]
      let G_joint : H × (Fin n → E) → ℝ :=
        fun p ↦ F (Fin.cons p.1 (fun j ↦ W₀ j.succ * expEucl H hCl (p.2 j))) *
          ∏ j : Fin n, jacEucl H hCl (p.2 j)
      have hGj_cont : Continuous G_joint := by
        refine (hF.comp (hconsA_cont.comp (continuous_fst.prodMk ?_))).mul
          (continuous_finsetProd _ fun j _ ↦
            (continuous_jacEucl H hCl).comp ((continuous_apply j).comp continuous_snd))
        exact continuous_pi fun j ↦
          continuous_const.mul
            ((continuous_expEucl H hCl).comp ((continuous_apply j).comp continuous_snd))
      have hGj_bdd : ∀ p : H × (Fin n → E), ‖G_joint p‖ ≤ Mf := fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |F (Fin.cons p.1 (fun j ↦ W₀ j.succ * expEucl H hCl (p.2 j)))| ≤ Mf := by
          simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
        have h2 : |∏ j : Fin n, jacEucl H hCl (p.2 j)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hJ_abs (p.2 j))
        exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
      have hGj_int : Integrable G_joint
          ((μA 0).prod (Measure.pi fun _ : Fin n ↦ μB0)) :=
        (integrable_const Mf).mono' hGj_cont.aestronglyMeasurable (Eventually.of_forall hGj_bdd)
      change haarChartConst H hCl ^ n *
          (∫ u₀ : H, (∫ ξ' : Fin n → E, G_joint (u₀, ξ')
            ∂(Measure.pi fun _ : Fin n ↦ μB0)) ∂(μA 0)) = _
      rw [MeasureTheory.integral_integral_swap hGj_int]
      have h1d : ∀ ξ' : Fin n → E,
          (∫ u₀ : H, G_joint (u₀, ξ') ∂(μA 0)) =
            haarChartConst H hCl *
              ∫ x₀ : E, F (Fin.cons (W₀ 0 * expEucl H hCl x₀)
                  (fun j ↦ W₀ j.succ * expEucl H hCl (ξ' j))) *
                (jacEucl H hCl x₀ * ∏ j : Fin n, jacEucl H hCl (ξ' j)) ∂μB0 := by
        intro ξ'
        let f_ξ : H → ℝ := fun u₀ ↦
          F (Fin.cons u₀ (fun j ↦ W₀ j.succ * expEucl H hCl (ξ' j))) *
            ∏ j : Fin n, jacEucl H hCl (ξ' j)
        have hf_cont : Continuous f_ξ :=
          (hF.comp (hconsA_cont.comp (continuous_id.prodMk continuous_const))).mul continuous_const
        have hpull := single_coord_saddle_pullback_cssp H hCl hr0 hr (W₀ 0) hf_cont
        change (∫ u₀ in SA 0, f_ξ u₀ ∂(probHaar H)) = _
        rw [hpull]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
        dsimp only [f_ξ, jacEucl]
        ring
      simp_rw [h1d, MeasureTheory.integral_const_mul, ← mul_assoc]
      have hpow : haarChartConst H hCl ^ n * haarChartConst H hCl =
          haarChartConst H hCl ^ (n + 1) := (pow_succ _ _).symm
      rw [hpow]
      congr 1
      -- Recombine `μB0` and `Measure.pi (fun _ : Fin n ↦ μB0)` via `hmpB.symm`:
      let G_B : (Fin (n + 1) → E) → ℝ :=
        fun ξ ↦ F (fun i ↦ W₀ i * expEucl H hCl (ξ i)) * ∏ i : Fin (n + 1), jacEucl H hCl (ξ i)
      have hGB_cont : Continuous G_B :=
        (hF.comp (continuous_pi fun i ↦
          continuous_const.mul ((continuous_expEucl H hCl).comp (continuous_apply i)))).mul
          (continuous_finsetProd _ fun i _ ↦
            (continuous_jacEucl H hCl).comp (continuous_apply i))
      have hGB_bdd : ∀ ξ : Fin (n + 1) → E, ‖G_B ξ‖ ≤ Mf := fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |F (fun i ↦ W₀ i * expEucl H hCl (ξ i))| ≤ Mf := by
          simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
        have h2 : |∏ i : Fin (n + 1), jacEucl H hCl (ξ i)| ≤ 1 := by
          rw [Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hJ_abs (ξ i))
        exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
      have hGB_prod_int : Integrable (fun q : E × (Fin n → E) ↦ G_B (eB.symm q))
          (μB0.prod (Measure.pi fun _ : Fin n ↦ μB0)) :=
        (integrable_const Mf).mono'
          (by simp_rw [heB_symm]; exact (hGB_cont.comp hconsB_cont).aestronglyMeasurable)
          (Eventually.of_forall fun q ↦ hGB_bdd (eB.symm q))
      symm
      rw [← hmpB.symm.map_eq, eB.symm.measurableEmbedding.integral_map,
        MeasureTheory.integral_prod_symm _ hGB_prod_int]
      refine integral_congr_ae (Eventually.of_forall fun ξ' ↦
        integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_))
      dsimp only
      rw [heB_symm]
      dsimp only [G_B]
      have hfn : (fun i : Fin (n + 1) ↦ W₀ i * expEucl H hCl (@Fin.cons n (fun _ ↦ E) x₀ ξ' i)) =
          Fin.cons (W₀ 0 * expEucl H hCl x₀) (fun j ↦ W₀ j.succ * expEucl H hCl (ξ' j)) := by
        funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfn, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

/-- Subgroup-level `49 |Nc|`-dimensional Lie-algebra saddle-chart pullback for any closed unitary
    matrix subgroup `H` (`CompactSpace H`, including `carrierRange L` and `faithfulRange F`): on any
    doubled 4D torus `Nf = 2 * Nc` and `0 < r ≤ haarChartRadius H hCl`, the `nonTreeHaar4D` integral
    over `{W | ∀ w, (W₀ w)⁻¹ * W w ∈ expBall H hCl r}` pulls back to `{ξ | ∀ w, ‖ξ w‖ ≤ r}` with
    prefactor `haarChartConst H hCl ^ (49 * ∏ μ, Nc μ)` and Jacobian product
    `∏ w, haarExpJacobian (chartToLie H hCl (ξ w))`. -/
theorem nonTreeHaar4D_subgroup_saddle_expBall_integral_eq
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hCl)
    (W₀ : NonTreeLink4D Nc Nf → H)
    {F : (NonTreeLink4D Nc Nf → H) → ℝ} (hF : Continuous F) :
    (∫ W in {W : NonTreeLink4D Nc Nf → H |
          ∀ w : NonTreeLink4D Nc Nf, (W₀ w)⁻¹ * W w ∈ expBall H hCl r},
        F W ∂(nonTreeHaar4D H Nc Nf)) =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
        ∫ ξ in {ξ : NonTreeLink4D Nc Nf →
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) |
            ∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r},
          F (fun w ↦ W₀ w * expEucl H hCl (ξ w)) *
            (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)))
          ∂volume := by
  let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
  let I := NonTreeLink4D Nc Nf
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  have hn_eq : n = 49 * ∏ μ : Fin 4, Nc μ := (card_tree_and_nonTree_links hNf).2
  let SA : I → Set H := fun w ↦ {u : H | (W₀ w)⁻¹ * u ∈ expBall H hCl r}
  let SB : I → Set E := fun _ ↦ Metric.closedBall (0 : E) r
  have hSA_meas : ∀ w : I, MeasurableSet (SA w) := fun w ↦ by
    have hcont : Continuous (fun u : H ↦ (W₀ w)⁻¹ * u) := continuous_const.mul continuous_id
    exact (measurableSet_expBall H hCl hr).preimage hcont.measurable
  have hSB_meas : ∀ _ : I, MeasurableSet (Metric.closedBall (0 : E) r) :=
    fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have hsetA : {W : I → H | ∀ w : I, (W₀ w)⁻¹ * W w ∈ expBall H hCl r} = Set.univ.pi SA := by
    ext W; simp [SA]
  have hsetB : {ξ : I → E | ∀ w : I, ‖ξ w‖ ≤ r} = Set.univ.pi SB := by
    ext ξ; simp [SB, Metric.mem_closedBall, dist_zero_right]
  rw [hsetA, hsetB]
  unfold nonTreeHaar4D
  change (∫ W, F W ∂((Measure.pi fun _ : I ↦ probHaar H).restrict (Set.univ.pi SA))) =
    haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
      ∫ ξ, F (fun w ↦ W₀ w * expEucl H hCl (ξ w)) *
          (∏ w : I, haarExpJacobian (chartToLie H hCl (ξ w)))
        ∂((Measure.pi fun _ : I ↦ (volume : Measure E)).restrict (Set.univ.pi SB))
  rw [restrict_pi_univ_pi_cssp (fun _ : I ↦ probHaar H) hSA_meas,
    restrict_pi_univ_pi_cssp (fun _ : I ↦ (volume : Measure E)) hSB_meas, ← hn_eq]
  let μA_I : I → Measure H := fun w ↦ (probHaar H).restrict (SA w)
  let μA_F : Fin n → Measure H := fun k ↦ μA_I (e.symm k)
  let μB_0 : Measure E := volume.restrict (Metric.closedBall (0 : E) r)
  have : ∀ w : I, IsFiniteMeasure (μA_I w) := fun _ ↦ inferInstance
  have : ∀ k : Fin n, IsFiniteMeasure (μA_F k) := fun _ ↦ inferInstance
  have : IsFiniteMeasure μB_0 := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top⟩
  let meA := MeasurableEquiv.piCongrLeft (fun _ : I ↦ H) e.symm
  let meB := MeasurableEquiv.piCongrLeft (fun _ : I ↦ E) e.symm
  have hmpA : MeasurePreserving meA (Measure.pi μA_F) (Measure.pi μA_I) :=
    MeasureTheory.measurePreserving_piCongrLeft μA_I e.symm
  have hmpB : MeasurePreserving meB
      (Measure.pi fun _ : Fin n ↦ μB_0) (Measure.pi fun _ : I ↦ μB_0) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : I ↦ μB_0) e.symm
  have hmeA_apply : ∀ W' : Fin n → H, meA W' = fun w : I ↦ W' (e w) := by
    intro W'; funext w
    change Equiv.piCongrLeft (fun _ : I ↦ H) e.symm W' w = W' (e w)
    simp [Equiv.piCongrLeft]
  have hmeB_apply : ∀ ξ' : Fin n → E, meB ξ' = fun w : I ↦ ξ' (e w) := by
    intro ξ'; funext w
    change Equiv.piCongrLeft (fun _ : I ↦ E) e.symm ξ' w = ξ' (e w)
    simp [Equiv.piCongrLeft]
  have hmeA_cont : Continuous (fun W' : Fin n → H ↦ (fun w : I ↦ W' (e w))) :=
    continuous_pi fun w ↦ continuous_apply (e w)
  rw [← hmpA.map_eq, meA.measurableEmbedding.integral_map,
    ← hmpB.map_eq, meB.measurableEmbedding.integral_map]
  simp_rw [hmeA_apply, hmeB_apply]
  have hfin := fin_pi_saddle_pullback_cssp H hCl hr0 hr n (fun k ↦ W₀ (e.symm k))
    (F := fun W' : Fin n → H ↦ F (fun w ↦ W' (e w))) (hF.comp hmeA_cont)
  have hlhs_eq : (∫ W' : Fin n → H, F (fun w ↦ W' (e w))
        ∂(Measure.pi fun k : Fin n ↦
          (probHaar H).restrict {u : H | (W₀ (e.symm k))⁻¹ * u ∈ expBall H hCl r})) =
      ∫ W' : Fin n → H, F (fun w ↦ W' (e w)) ∂(Measure.pi μA_F) := rfl
  rw [← hlhs_eq, hfin]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
  dsimp only
  have harg : (fun w : I ↦ (fun k : Fin n ↦ W₀ (e.symm k) * expEucl H hCl (ξ' k)) (e w)) =
      fun w : I ↦ W₀ w * expEucl H hCl (ξ' (e w)) := by
    funext w; simp
  have hprod : (∏ k : Fin n, jacEucl H hCl (ξ' k)) =
      ∏ w : I, haarExpJacobian (chartToLie H hCl (ξ' (e w))) := by
    rw [← Equiv.prod_comp e (fun k ↦ jacEucl H hCl (ξ' k))]
    rfl
  rw [harg, hprod]

/-- **CSSP2a (`nonTreeHaar4D_saddle_expBall_integral_eq`):**
    Joint `49 |Nc|`-dimensional Lie-algebra saddle-chart pullback: for every `(G, L)`, doubled 4D
    torus `Nf = 2 * Nc`, `0 < r ≤ haarChartRadius H hCl`, background non-tree configuration `W₀`,
    and continuous observable `F`, the `nonTreeHaar4D` integral over `{W | ∀ w, (W₀ w)⁻¹ * W w ∈
    expBall H hCl r}` equals `haarChartConst H hCl ^ (49 * ∏ μ, Nc μ)` times the Euclidean
    Lie-algebra Lebesgue integral over `{ξ | ∀ w, ‖ξ w‖ ≤ r}` weighted by
    `∏ w, haarExpJacobian (chartToLie H hCl (ξ w))`. -/
theorem nonTreeHaar4D_saddle_expBall_integral_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W₀ : NonTreeLink4D Nc Nf → carrierRange L)
    {F : (NonTreeLink4D Nc Nf → carrierRange L) → ℝ} (hF : Continuous F) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    (∫ W in {W : NonTreeLink4D Nc Nf → H |
          ∀ w : NonTreeLink4D Nc Nf, (W₀ w)⁻¹ * W w ∈ expBall H hCl r},
        F W ∂(nonTreeHaar4D H Nc Nf)) =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
        ∫ ξ in {ξ : NonTreeLink4D Nc Nf →
              EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) |
            ∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r},
          F (fun w ↦ W₀ w * expEucl H hCl (ξ w)) *
            (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)))
          ∂volume :=
  nonTreeHaar4D_subgroup_saddle_expBall_integral_eq
    (carrierRange L) (isClosed_carrierRange L) hNf hr0 hr W₀ hF

/-- **CSSP2b (`haarChartConst_nonTree_doubled_cover_sq_eq`):**
    Exact doubled-cover `haarChartConst` cancellation across the `49 |Nc|` non-tree bonds:
    squaring the half-box chart constant power reproduces the full-box chart constant power
    identically (`2 * ∏ μ, boxHalf4D M₀ μ = ∏ μ, boxFull4D M₀ μ`). -/
theorem haarChartConst_nonTree_doubled_cover_sq_eq
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    (M₀ : ℕ) :
    (haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxHalf4D M₀ μ)) ^ 2 =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, boxFull4D M₀ μ) := by
  rw [← pow_mul]
  congr 1
  simp [Fin.prod_univ_four, boxHalf4D, boxFull4D]
  ring

/-! ## Section 3 (`CSSP3`): Dispersion-Cancelling `stapledLinkKer` Reciprocal Identity &
Two-Sided Wire Laplace Bounds -/

/-- **CSSP3a (`stapledLinkKer_reciprocal_integral_eq`):**
    For any compact group `G`, fine configuration `U`, coarse link `ℓ`, and reference link
    `v₀ : G`, the reciprocal of `stapledLinkKer G s a U ℓ v₀` equals the `probHaar G` integral of
    the kernel ratio `stapledLinkKer G s a U ℓ (v₀ * w) / stapledLinkKer G s a U ℓ v₀` (and
    equivalently `stapledLinkKer G s a U ℓ v / stapledLinkKer G s a U ℓ v₀`), in which
    `stapledLinkNorm` cancels out identically. -/
theorem stapledLinkKer_reciprocal_integral_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    (stapledLinkKer G s a U ℓ v₀)⁻¹ =
      (∫ w : G, (stapledLinkKer G s a U ℓ (v₀ * w) / stapledLinkKer G s a U ℓ v₀)
        ∂(probHaar G)) ∧
    (stapledLinkKer G s a U ℓ v₀)⁻¹ =
      ∫ v : G, (stapledLinkKer G s a U ℓ v / stapledLinkKer G s a U ℓ v₀)
        ∂(probHaar G) := by
  have hpos : 0 < stapledLinkKer G s a U ℓ v₀ := stapledLinkKer_pos G hs a U ℓ v₀
  have hdir : (stapledLinkKer G s a U ℓ v₀)⁻¹ =
      ∫ v : G, (stapledLinkKer G s a U ℓ v / stapledLinkKer G s a U ℓ v₀) ∂(probHaar G) := by
    rw [integral_div, integral_stapledLinkKer G hs a U ℓ, one_div]
  refine ⟨?_, hdir⟩
  rw [hdir]
  have hmp : MeasurePreserving (fun w : G ↦ v₀ * w * 1) (probHaar G) (probHaar G) :=
    measurePreserving_bilateral_mul G v₀ 1
  have hemb : MeasurableEmbedding (fun w : G ↦ v₀ * w * 1) :=
    (Homeomorph.mulRight (1 : G)).measurableEmbedding.comp
      (Homeomorph.mulLeft v₀).measurableEmbedding
  conv_lhs => rw [← hmp.map_eq, hemb.integral_map]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)

/-- **CSSP3b (`stapledBlockKer_wire_ratio_decomp`):**
    Wire-reference factorization of `stapledBlockKer G s a U V` around any reference coarse link
    configuration `V₀ : Link4D Nc → G`: `stapledBlockKer` splits into `∏ ℓ, stapledLinkKer ...
    (V₀ ℓ)` times the ratio product `∏ ℓ, (stapledLinkKer ... (V ℓ) / stapledLinkKer ... (V₀ ℓ))`,
    with `(∏ ℓ, stapledLinkKer ... (V₀ ℓ))⁻¹` given by the product of single-link `probHaar G`
    ratio integrals. -/
theorem stapledBlockKer_wire_ratio_decomp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (U : Link4D Nf → G) (V V₀ : Link4D Nc → G) :
    stapledBlockKer G s a U V =
      (∏ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (V₀ ℓ)) *
        (∏ ℓ : Link4D Nc,
          (stapledLinkKer G s a U ℓ (V ℓ) / stapledLinkKer G s a U ℓ (V₀ ℓ))) ∧
    (∏ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (V₀ ℓ))⁻¹ =
      ∏ ℓ : Link4D Nc,
        ∫ w : G, (stapledLinkKer G s a U ℓ (V₀ ℓ * w) / stapledLinkKer G s a U ℓ (V₀ ℓ))
          ∂(probHaar G) := by
  refine ⟨?_, ?_⟩
  · unfold stapledBlockKer
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦
      (mul_div_cancel₀ _ (stapledLinkKer_pos G hs a U ℓ (V₀ ℓ)).ne').symm
  · rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦
      (stapledLinkKer_reciprocal_integral_eq G hs a U ℓ (V₀ ℓ)).1

private lemma linStapledAvg_mem_lieTangent_cssp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (ℓ : Link4D Nc) :
    linStapledAvg X ℓ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := by
  let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  refine 𝔤.smul_mem _ (𝔤.sum_mem fun η _ ↦ 𝔤.sum_mem fun σ _ ↦ ?_)
  unfold linStapledPath linFwdTrans linLongTwoStep linCondStep
  have hc : ∀ (z : Site4D Nf) (ν : Fin 4) (b : Bool),
      (bif b then X (z, ν) else 0) ∈ 𝔤 := fun z ν b ↦ by
    cases b
    · exact 𝔤.zero_mem
    · exact hX (z, ν)
  exact 𝔤.sub_mem
    (𝔤.add_mem
      (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))
      (𝔤.add_mem (hX _) (hX _)))
    (𝔤.add_mem (𝔤.add_mem (𝔤.add_mem (hc _ _ _) (hc _ _ _)) (hc _ _ _)) (hc _ _ _))

private lemma frobNorm_linStapledAvg_le_ten_cssp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀) (ℓ : Link4D Nc) :
    frobNorm (linStapledAvg X ℓ) ≤ 10 * M₀ := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  unfold linStapledAvg
  rw [frobNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 192)]
  have hs : frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      linStapledPath X ℓ η σ) ≤ 192 * (10 * M₀) := by
    calc frobNorm (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), linStapledPath X ℓ η σ)
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            frobNorm (linStapledPath X ℓ η σ) :=
          (frobNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ frobNorm_sum_le _ _)
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (10 * M₀) :=
          Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦
            (stapledPathHolonomy_bch_linear_approx L hX hM₀ hM₀_le hX_bdd ℓ η σ).2.2
      _ = 192 * (10 * M₀) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  linarith

/-- Reference coarse link `exp(linStapledAvg X ℓ) ∈ carrierRange L` at which the `192`-path
    internal dispersion of `stapledLinkAct` cancels identically in ratio against any `v`. -/
def linStapledWireExp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf Nc : Fin 4 → ℕ}
    (X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    (ℓ : Link4D Nc) : carrierRange L :=
  expLie (carrierRange L) (isClosed_carrierRange L)
    ⟨linStapledAvg X ℓ, linStapledAvg_mem_lieTangent_cssp L hX ℓ⟩

/-- Exact `X`-independent `m`-dimensional isotropic Gaussian hypercube integral
    `∫_{z ∈ [-r, r]^m} exp(-(a / 2) * ∑ i, (z i)^2) dz`. -/
def gaussCubeZ (m : ℕ) (a r : ℝ) : ℝ :=
  ∫ z in SmallCube (Fin m) r, Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2)

private lemma sqrt_pow_cssp {a : ℝ} (ha : 0 ≤ a) :
    ∀ m : ℕ, Real.sqrt (a ^ m) = (Real.sqrt a) ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg ha m), sqrt_pow_cssp ha m, pow_succ]

private lemma smallCube_eq_univ_pi_icc_cssp (I : Type*) (r : ℝ) :
    SmallCube I r = Set.univ.pi (fun _ : I ↦ Set.Icc (-r) r) := by
  ext z
  constructor
  · intro hz i _; exact abs_le.mp (hz i)
  · intro hz i; exact abs_le.mpr (hz i trivial)

/-- Positivity and two-sided isotropic Gaussian bounds on `gaussCubeZ m a r`. -/
theorem gaussCubeZ_pos_and_bounds (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < gaussCubeZ m a r ∧
    (1 - 2 * (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * a * r ^ 2)) *
        (Real.sqrt (2 * Real.pi / a)) ^ m ≤
      gaussCubeZ m a r ∧
    gaussCubeZ m a r ≤ (Real.sqrt (2 * Real.pi / a)) ^ m := by
  let Q : Matrix (Fin m) (Fin m) ℝ := a • 1
  have hQh : Q.IsHermitian := by
    change (a • (1 : Matrix (Fin m) (Fin m) ℝ))ᴴ = a • 1
    simp
  have hquad : ∀ z : Fin m → ℝ, quadFormMat Q z = a * ∑ i : Fin m, (z i) ^ 2 := by
    intro z
    unfold quadFormMat Q
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcoerc : ∀ z : Fin m → ℝ, a * (∑ i : Fin m, (z i) ^ 2) ≤ quadFormMat Q z :=
    fun z ↦ (hquad z).symm.le
  obtain ⟨hdet_pos, hint_Q, hZ_det⟩ := gaussian_multidim_integral_eq_det Q hQh ha hcoerc
  have hdet_eq : Q.det = a ^ m := by
    dsimp [Q]; rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hZ_eq : multidimGaussZ Q = (Real.sqrt (2 * Real.pi / a)) ^ m := by
    rw [hZ_det, Fintype.card_fin, hdet_eq, sqrt_pow_cssp ha.le m, ← div_pow,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  obtain ⟨hrat_lo, hrat_hi⟩ := gaussian_multidim_smallCube_ratio_ge Q hQh ha hr hcoerc
  have hcube_eq : SmallCube (Fin m) r = Set.univ.pi (fun _ : Fin m ↦ Set.Icc (-r) r) :=
    smallCube_eq_univ_pi_icc_cssp (Fin m) r
  have hmeas_c : MeasurableSet (SmallCube (Fin m) r) := by
    rw [hcube_eq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hgc_eq : gaussCubeZ m a r =
      ∫ z in SmallCube (Fin m) r, Real.exp (-(1 / 2 : ℝ) * quadFormMat Q z) := by
    unfold gaussCubeZ
    exact setIntegral_congr_fun hmeas_c fun z _ ↦ by rw [hquad z]; congr 1; ring
  have hlo : (1 - 2 * (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * a * r ^ 2)) *
      (Real.sqrt (2 * Real.pi / a)) ^ m ≤ gaussCubeZ m a r := by
    rw [hgc_eq]
    simpa [Fintype.card_fin, hZ_eq] using hrat_lo
  have hhi : gaussCubeZ m a r ≤ (Real.sqrt (2 * Real.pi / a)) ^ m := by
    rw [hgc_eq, ← hZ_eq]
    exact hrat_hi
  have hvol_pos : 0 < ((volume : Measure (Fin m → ℝ)) (SmallCube (Fin m) r)).toReal := by
    rw [hcube_eq]
    change 0 < ((Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r) r)).toReal
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_pos fun _ _ ↦ ?_
    rw [Real.volume_Icc]
    exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((volume : Measure (Fin m → ℝ)).restrict (SmallCube (Fin m) r)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hcube_eq]
    change ((Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r) r)) < ⊤
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let c_min : ℝ := Real.exp (-(a / 2) * ((m : ℝ) * r ^ 2))
  have hc_pos : 0 < c_min := Real.exp_pos _
  have hpt_ge : ∀ z ∈ SmallCube (Fin m) r,
      c_min ≤ Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2) := fun z hz ↦ by
    apply Real.exp_le_exp.mpr
    have hsum_le : (∑ i : Fin m, (z i) ^ 2) ≤ (m : ℝ) * r ^ 2 := by
      calc (∑ i : Fin m, (z i) ^ 2)
          ≤ ∑ _i : Fin m, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi := hz i
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (m : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith
  have hint_on : IntegrableOn
      (fun z : Fin m → ℝ ↦ Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2))
      (SmallCube (Fin m) r) volume := by
    have hfn : (fun z : Fin m → ℝ ↦ Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2)) =
        fun z ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q z) := by
      funext z; rw [hquad z]; congr 1; ring
    rw [hfn]
    exact hint_Q.integrableOn
  have hge_const := setIntegral_mono_on (integrable_const c_min) hint_on hmeas_c hpt_ge
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hge_const
  exact ⟨lt_of_lt_of_le (mul_pos hvol_pos hc_pos) hge_const, hlo, hhi⟩

private lemma exists_frobNorm_lower_outside_expBall_cssp
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))) [CompactSpace H]
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius H hCl) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : H, v ∉ expBall H hCl r →
      ρ ≤ frobNorm ((v.1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by
  let K : Set H := (expBall H hCl r)ᶜ
  have hK_compact : IsCompact K := (isOpen_expBall H hCl hr).isClosed_compl.isCompact
  by_cases hne : K.Nonempty
  · have hcont : Continuous (fun v : H ↦ frobNorm ((v.1 : Matrix (Fin d) (Fin d) ℂ) - 1)) :=
      continuous_frobNorm.comp
        ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const)
    obtain ⟨v₀, hv₀_K, hmin⟩ := hK_compact.exists_isMinOn hne hcont.continuousOn
    have hv₀_ne1 : v₀ ≠ 1 := by
      intro h1
      subst h1
      apply hv₀_K
      refine ⟨0, ?_, expLie_zero H hCl⟩
      change frobNorm (0 : Matrix (Fin d) (Fin d) ℂ) < r
      rwa [frobNorm_zero]
    have hρ_pos : 0 < frobNorm ((v₀.1 : Matrix (Fin d) (Fin d) ℂ) - 1) := by
      by_contra hle
      have hz : frobNorm ((v₀.1 : Matrix (Fin d) (Fin d) ℂ) - 1) = 0 :=
        le_antisymm (not_lt.mp hle) (frobNorm_nonneg _)
      have hsub0 : (v₀.1 : Matrix (Fin d) (Fin d) ℂ) - 1 = 0 :=
        frobNorm_eq_zero.mp hz
      apply hv₀_ne1
      apply Subtype.ext; apply Subtype.ext
      exact sub_eq_zero.mp hsub0
    exact ⟨frobNorm ((v₀.1 : Matrix (Fin d) (Fin d) ℂ) - 1), hρ_pos,
      fun v hv ↦ hmin hv⟩
  · refine ⟨1, one_pos, fun v hv ↦ absurd ⟨v, hv⟩ hne⟩

/-- **CSSP3c (`stapledLinkKer_wire_inv_two_sided_bounds`):**
    Dispersion-cancelling two-sided Laplace bounds on `(stapledLinkKer H (matrixPlaq L) a U ℓ
    (linStapledWireExp L X hX ℓ))⁻¹`: there exist group-level radii `(r_w, δ_X, ρ)` depending ONLY
    on `(G, L)` such that for every lattice geometry `(Nf, Nc)`, every sharpness `a > 0`, every
    Lie-algebra configuration `X` with `‖X e‖_F ≤ δ_X`, and every coarse link `ℓ`, the reciprocal
    wire kernel is sandwiched between explicit positive `X`-independent Gaussian expressions
    (`gaussCubeZ` lower bound + `(sqrt(2 π / a))^m` upper bound + `exp(-(3 / 32) a ρ^2)` outside
    `expBall`). -/
theorem stapledLinkKer_wire_inv_two_sided_bounds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := lieDimSubgroup H hCl
    ∃ (r_w δ_X ρ : ℝ),
      0 < r_w ∧ r_w ≤ haarChartRadius H hCl ∧ r_w ≤ 1 / 8 ∧
      0 < δ_X ∧ 10 * δ_X ≤ r_w / 2 ∧ 0 < ρ ∧
      ∀ {Nf Nc : Fin 4 → ℕ} {a : ℝ}, 0 < a →
        ∀ {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
          (hX : ∀ e, X e ∈ lieTangent H hCl),
          (∀ e, frobNorm (X e) ≤ δ_X) →
          ∀ (ℓ : Link4D Nc),
            let U := expLinkCarrierRange L 1 X hX
            let v₀ := linStapledWireExp L X hX ℓ
            let r_cube := r_w / (2 * Real.sqrt ((m : ℝ) + 1))
            let Z_lo := haarChartConst H hCl *
              Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * a * r_w ^ 3)) *
              gaussCubeZ m a r_cube
            let Z_hi := haarChartConst H hCl *
              Real.exp (6000 * a * r_w ^ 3) *
              (Real.sqrt (2 * Real.pi / a)) ^ m +
              Real.exp (-(3 / 32 : ℝ) * a * ρ ^ 2)
            0 < Z_lo ∧ 0 < Z_hi ∧
            (1 - 2 * (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * a * r_cube ^ 2)) *
                (Real.sqrt (2 * Real.pi / a)) ^ m ≤ gaussCubeZ m a r_cube ∧
            Z_lo ≤ (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)⁻¹ ∧
            (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)⁻¹ ≤ Z_hi := by
  intro H hCl m
  obtain ⟨r_J, hrJ_pos, hrJ_chart, hrJ_well⟩ := curved_haar_smallBall_quadratic_well L
  let r_w : ℝ := min r_J (1 / 8)
  have hrw_pos : 0 < r_w := lt_min hrJ_pos (by norm_num)
  have hrw_chart : r_w ≤ haarChartRadius H hCl := (min_le_left _ _).trans hrJ_chart
  have hrw_eighth : r_w ≤ 1 / 8 := min_le_right _ _
  have hrw_J : r_w ≤ r_J := min_le_left _ _
  obtain ⟨ρ, hρ_pos, hρ_out⟩ := exists_frobNorm_lower_outside_expBall_cssp H hCl hrw_pos hrw_chart
  let δ_X : ℝ := min (r_w / 20) (ρ / 160)
  have hδ_pos : 0 < δ_X := lt_min (by positivity) (by positivity)
  have hδ_rw : 10 * δ_X ≤ r_w / 2 := by
    have h1 : δ_X ≤ r_w / 20 := min_le_left _ _
    linarith
  have hδ_ρ : 160 * δ_X ≤ ρ := by
    have h1 : δ_X ≤ ρ / 160 := min_le_right _ _
    linarith
  refine ⟨r_w, δ_X, ρ, hrw_pos, hrw_chart, hrw_eighth, hδ_pos, hδ_rw, hρ_pos,
    fun {Nf Nc a} ha {X} hX hX_bdd ℓ ↦ ?_⟩
  intro U v₀ r_cube Z_lo Z_hi
  have hs_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hrc_pos : 0 < r_cube := div_pos hrw_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity)))
  obtain ⟨hgc_pos, hgc_lo, _⟩ := gaussCubeZ_pos_and_bounds m ha hrc_pos
  have hcH_pos : 0 < haarChartConst H hCl := haarChartConst_pos H hCl
  have hZlo_pos : 0 < Z_lo := mul_pos (mul_pos hcH_pos (Real.exp_pos _)) hgc_pos
  have hZhi_pos : 0 < Z_hi := add_pos
    (mul_pos (mul_pos hcH_pos (Real.exp_pos _))
      (pow_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) ha)) m))
    (Real.exp_pos _)
  -- Rewrite `(stapledLinkKer ... v₀)⁻¹` via `CSSP3a`:
  have hrec := (stapledLinkKer_reciprocal_integral_eq H hs_cont a U ℓ v₀).2
  let g_rat : H → ℝ := fun v ↦
    stapledLinkKer H (matrixPlaq L) a U ℓ v / stapledLinkKer H (matrixPlaq L) a U ℓ v₀
  have hg_cont : Continuous g_rat := by
    have hact_cont : Continuous (fun v : H ↦ stapledLinkAct (matrixPlaq L) a U ℓ v) := by
      simp_rw [stapledLinkAct_def]
      exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
        continuous_finsetSum _ fun σ _ ↦
          hs_cont.comp (continuous_const.mul continuous_id))
    unfold g_rat stapledLinkKer
    exact ((Real.continuous_exp.comp hact_cont).div_const _).div_const _
  have hg_pos : ∀ v : H, 0 < g_rat v := fun v ↦
    div_pos (stapledLinkKer_pos H hs_cont a U ℓ v) (stapledLinkKer_pos H hs_cont a U ℓ v₀)
  have hg_int : Integrable g_rat (probHaar H) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmeas_eb : MeasurableSet (expBall H hCl r_w) := measurableSet_expBall H hCl hrw_chart
  -- Coordinates of the wire average `y₀ : EuclideanSpace ℝ (Fin m)`:
  let Y₀_sub : lieTangent H hCl := ⟨linStapledAvg X ℓ, linStapledAvg_mem_lieTangent_cssp L hX ℓ⟩
  let y₀ : EuclideanSpace ℝ (Fin m) := (chartToLie H hCl).symm Y₀_sub
  have hy₀_chart : (chartToLie H hCl y₀).1 = linStapledAvg X ℓ := by
    change ((chartToLie H hCl ((chartToLie H hCl).symm Y₀_sub)).1) = _
    rw [(chartToLie H hCl).apply_symm_apply]
  have hδ_eighth : δ_X ≤ 1 / 8 := by linarith
  have hY₀_norm : frobNorm (linStapledAvg X ℓ) ≤ 10 * δ_X :=
    frobNorm_linStapledAvg_le_ten_cssp L hX hδ_pos.le hδ_eighth hX_bdd ℓ
  have hy₀_norm : ‖y₀‖ ≤ r_w / 2 := by
    have hn := frobNorm_chartToLie H hCl y₀
    rw [hy₀_chart] at hn
    linarith
  have hX_rw : ∀ e, frobNorm (X e) ≤ r_w := fun e ↦ (hX_bdd e).trans (by linarith)
  have hY₀_rw : frobNorm (linStapledAvg X ℓ) ≤ r_w := hY₀_norm.trans (by linarith)
  -- Pull back `∫_{v ∈ expBall r_w} g_rat v ∂(probHaar H)` to `Metric.ball 0 r_w`:
  have hpull_eb : (∫ v in expBall H hCl r_w, g_rat v ∂(probHaar H)) =
      haarChartConst H hCl *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w,
          g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y) ∂volume := by
    rw [probHaar_expBall_eq_integral_jacobian H hCl hg_cont hrw_pos hrw_chart,
      setIntegral_lieLebesgue_lieBall H hCl r_w]
    rfl
  -- Pointwise two-sided BCH weld on `Metric.ball 0 r_w`:
  have hpt_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w,
      Real.exp (-(a / 2) * ‖y - y₀‖ ^ 2 - 6000 * a * r_w ^ 3) ≤ g_rat (expEucl H hCl y) ∧
      g_rat (expEucl H hCl y) ≤ Real.exp (-(a / 2) * ‖y - y₀‖ ^ 2 + 6000 * a * r_w ^ 3) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_rw : frobNorm (chartToLie H hCl y).1 ≤ r_w := by
      rw [frobNorm_chartToLie]; exact hy.le
    have hbch := stapledLinkKer_bch_quadratic_wire_weld L a hX
      (chartToLie H hCl y).2 Y₀_sub.2 hrw_pos.le hrw_eighth hX_rw hy_rw hY₀_rw ℓ
    have hdiff_norm : frobNorm ((chartToLie H hCl y).1 - linStapledAvg X ℓ) = ‖y - y₀‖ := by
      rw [← hy₀_chart]
      have hsub : (chartToLie H hCl y).1 - (chartToLie H hCl y₀).1 =
          (chartToLie H hCl (y - y₀)).1 := by rw [map_sub]; rfl
      rw [hsub, frobNorm_chartToLie]
    change |Real.log (g_rat (expEucl H hCl y)) -
        ((a / 2) * (frobNorm (Y₀_sub.1 - linStapledAvg X ℓ) ^ 2 -
          frobNorm ((chartToLie H hCl y).1 - linStapledAvg X ℓ) ^ 2))| ≤
      6000 * |a| * r_w ^ 3 at hbch
    have hY₀_val : Y₀_sub.1 = linStapledAvg X ℓ := rfl
    rw [hY₀_val, sub_self, frobNorm_zero, zero_pow two_ne_zero, zero_sub, mul_neg, hdiff_norm,
      abs_of_pos ha] at hbch
    have hrat_pos : 0 < g_rat (expEucl H hCl y) := hg_pos _
    have hq_eq : -(a / 2 * ‖y - y₀‖ ^ 2) = -(a / 2) * ‖y - y₀‖ ^ 2 := by ring
    rw [hq_eq] at hbch
    have hlog := abs_le.mp hbch
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_log hrat_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hlog.1])
    · rw [← Real.exp_log hrat_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hlog.2])
  -- 1. Lower bound `Z_lo ≤ (stapledLinkKer ... v₀)⁻¹`:
  have hlo_main : Z_lo ≤ (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)⁻¹ := by
    have hsub_eb : (∫ v in expBall H hCl r_w, g_rat v ∂(probHaar H)) ≤
        ∫ v : H, g_rat v ∂(probHaar H) :=
      setIntegral_le_integral hg_int (Eventually.of_forall fun v ↦ (hg_pos v).le)
    rw [hrec]
    refine le_trans ?_ hsub_eb
    rw [hpull_eb]
    dsimp only [Z_lo]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcH_pos.le
    -- Inscribed shifted cube `y = y₀ + WithLp.toLp 2 z`, `z ∈ SmallCube (Fin m) r_cube`:
    let emb : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) := fun z ↦ WithLp.toLp 2 z + y₀
    have hmp_emb : MeasurePreserving emb volume volume :=
      (MeasureTheory.measurePreserving_add_right volume y₀).comp
        (PiLp.volume_preserving_toLp (Fin m))
    have hemb_m : MeasurableEmbedding emb :=
      ((Homeomorph.addRight y₀).measurableEmbedding).comp
        (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.measurableEmbedding
    have hcube_meas : MeasurableSet (SmallCube (Fin m) r_cube) := by
      rw [smallCube_eq_univ_pi_icc_cssp (Fin m) r_cube]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have himg_sub : emb '' SmallCube (Fin m) r_cube ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hz_norm_lt : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))‖ < r_w / 2 := by
        have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))‖ ^ 2 < (r_w / 2) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hsum : (∑ i : Fin m, (z i) ^ 2) ≤ (m : ℝ) * r_cube ^ 2 := by
            calc (∑ i : Fin m, (z i) ^ 2)
                ≤ ∑ _i : Fin m, r_cube ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
              _ = (m : ℝ) * r_cube ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          have hrc_sq : r_cube ^ 2 = (r_w / 2) ^ 2 / ((m : ℝ) + 1) := by
            dsimp [r_cube]
            rw [div_mul_eq_div_div, div_pow, Real.sq_sqrt (by positivity)]
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hlt1 : (m : ℝ) * r_cube ^ 2 < (r_w / 2) ^ 2 := by
            rw [hrc_sq, mul_div_assoc', div_lt_iff₀ hm1]
            have hrw2_pos : 0 < (r_w / 2) ^ 2 := by positivity
            linarith only [hrw2_pos]
          exact lt_of_le_of_lt hsum hlt1
        exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m)) + y₀‖
          ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))‖ + ‖y₀‖ := norm_add_le _ _
        _ < r_w / 2 + r_w / 2 := add_lt_add_of_lt_of_le hz_norm_lt hy₀_norm
        _ = r_w := by ring
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_ball_lt_top⟩
    have hint_ball : IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin m) ↦
          g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y))
        (Metric.ball 0 r_w) volume := by
      obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
      refine (integrable_const Mg).mono'
        (((hg_cont.comp (continuous_expEucl H hCl)).mul
          (continuous_jacEucl H hCl)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |g_rat (expEucl H hCl y)| ≤ Mg := by
        simpa [Real.norm_eq_abs] using hMg _ (Set.mem_univ _)
      have h2 : |haarExpJacobian (chartToLie H hCl y)| ≤ 1 := by
        have hsq : |haarExpJacobian (chartToLie H hCl y)| ^ 2 ≤ 1 ^ 2 := by
          rw [sq_abs, one_pow]; exact haarExpJacobian_sq_le_one _
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
    have hmono_dom : (∫ y in emb '' SmallCube (Fin m) r_cube,
          g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y) ∂volume) ≤
        ∫ y in Metric.ball 0 r_w,
          g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y) ∂volume := by
      refine setIntegral_mono_set hint_ball
        ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
          (Eventually.of_forall fun y hy ↦ ?_))
        himg_sub.eventuallyLE
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy_10 : frobNorm (chartToLie H hCl y).1 ≤ 1 / 10 := by
        rw [frobNorm_chartToLie]
        linarith only [hy, hrw_chart, haarChartRadius_le_tenth H hCl]
      exact mul_nonneg (hg_pos _).le (haarExpJacobian_pos hy_10).le
    refine le_trans ?_ hmono_dom
    have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ by
      have h1 : (WithLp.toLp 2 z₁ : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 z₂ :=
        add_right_cancel h
      exact (WithLp.toLp_injective 2) h1
    rw [← hmp_emb.map_eq, hemb_m.setIntegral_map, Set.preimage_image_eq _ hemb_inj]
    unfold gaussCubeZ
    rw [← MeasureTheory.integral_const_mul]
    have : IsFiniteMeasure ((volume : Measure (Fin m → ℝ)).restrict (SmallCube (Fin m) r_cube)) :=
      ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          smallCube_eq_univ_pi_icc_cssp (Fin m) r_cube]
        change ((Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ))
          (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-r_cube) r_cube)) < ⊤
        rw [Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine setIntegral_mono_on
      (by
        refine (integrable_const
          (Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * a * r_w ^ 3)))).mono' ?_
          (Eventually.of_forall fun z ↦ ?_)
        · exact (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
              (continuous_apply i).pow 2)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr
              (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (z i)])))
      (by
        have hcomp_cont : Continuous (fun z : Fin m → ℝ ↦
            g_rat (expEucl H hCl (emb z)) * haarExpJacobian (chartToLie H hCl (emb z))) :=
          ((hg_cont.comp (continuous_expEucl H hCl)).mul (continuous_jacEucl H hCl)).comp
            (((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous).add continuous_const)
        obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
        refine (integrable_const Mg).mono' hcomp_cont.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |g_rat (expEucl H hCl (emb z))| ≤ Mg := by
          simpa [Real.norm_eq_abs] using hMg _ (Set.mem_univ _)
        have h2 : |haarExpJacobian (chartToLie H hCl (emb z))| ≤ 1 := by
          have hsq : |haarExpJacobian (chartToLie H hCl (emb z))| ^ 2 ≤ 1 ^ 2 := by
            rw [sq_abs, one_pow]; exact haarExpJacobian_sq_le_one _
          exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
        exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1)
      hcube_meas fun z hz ↦ ?_
    have hemb_ball : emb z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w :=
      himg_sub ⟨z, hz, rfl⟩
    have hg_lb := (hpt_ball (emb z) hemb_ball).1
    have hy_norm : frobNorm (chartToLie H hCl (emb z)).1 ≤ r_w := by
      rw [frobNorm_chartToLie]
      rw [Metric.mem_ball, dist_zero_right] at hemb_ball
      exact hemb_ball.le
    have hJ_lb := (hrJ_well (chartToLie H hCl (emb z)) (hy_norm.trans hrw_J)).2.2.1
    have hJ_rw : Real.exp (-(killingRatio L / 16) * r_w ^ 2) ≤
        haarExpJacobian (chartToLie H hCl (emb z)) := by
      refine le_trans ?_ hJ_lb
      apply Real.exp_le_exp.mpr
      have hcK := killingRatio_pos L
      have hsq : frobNorm (chartToLie H hCl (emb z)).1 ^ 2 ≤ r_w ^ 2 :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hy_norm 2
      nlinarith only [hcK, hsq]
    have hsub_eq : ‖emb z - y₀‖ ^ 2 = ∑ i : Fin m, (z i) ^ 2 := by
      dsimp [emb]
      rw [add_sub_cancel_right, EuclideanSpace.real_norm_sq_eq]
    rw [hsub_eq] at hg_lb
    calc Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * a * r_w ^ 3)) *
          Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2)
        = Real.exp (-(a / 2) * ∑ i : Fin m, (z i) ^ 2 - 6000 * a * r_w ^ 3) *
            Real.exp (-(killingRatio L / 16) * r_w ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ g_rat (expEucl H hCl (emb z)) * haarExpJacobian (chartToLie H hCl (emb z)) :=
          mul_le_mul hg_lb hJ_rw (Real.exp_pos _).le (hg_pos _).le
  -- 2. Upper bound `(stapledLinkKer ... v₀)⁻¹ ≤ Z_hi`:
  have hhi_main : (stapledLinkKer H (matrixPlaq L) a U ℓ v₀)⁻¹ ≤ Z_hi := by
    rw [hrec]
    have hsplit : (∫ v : H, g_rat v ∂(probHaar H)) =
        (∫ v in expBall H hCl r_w, g_rat v ∂(probHaar H)) +
          ∫ v in (expBall H hCl r_w)ᶜ, g_rat v ∂(probHaar H) := by
      rw [← integral_add_compl hmeas_eb hg_int]
    rw [hsplit]
    dsimp only [Z_hi]
    refine add_le_add ?_ ?_
    · -- Inside `expBall H hCl r_w`:
      rw [hpull_eb, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcH_pos.le
      -- Gaussian on `EuclideanSpace ℝ (Fin m)` via `PiLp.volume_preserving_toLp`:
      let g_gauss : EuclideanSpace ℝ (Fin m) → ℝ :=
        fun y ↦ Real.exp (6000 * a * r_w ^ 3) * Real.exp (-(a / 2) * ‖y - y₀‖ ^ 2)
      have hmp_lp : MeasurePreserving
          (fun z : Fin m → ℝ ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))) volume volume :=
        PiLp.volume_preserving_toLp (Fin m)
      have hemb_lp : MeasurableEmbedding
          (fun z : Fin m → ℝ ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))) :=
        (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.measurableEmbedding
      let Q : Matrix (Fin m) (Fin m) ℝ := a • 1
      have hQh : Q.IsHermitian := by
        change (a • (1 : Matrix (Fin m) (Fin m) ℝ))ᴴ = a • 1; simp
      have hquad : ∀ z : Fin m → ℝ, quadFormMat Q z = a * ∑ i : Fin m, (z i) ^ 2 := by
        intro z; unfold quadFormMat Q
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      obtain ⟨_, hint_Q, hZ_det⟩ := gaussian_multidim_integral_eq_det Q hQh ha
        (fun z ↦ (hquad z).symm.le)
      have hdet_eq : Q.det = a ^ m := by
        dsimp [Q]; rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      have hZ_eq : multidimGaussZ Q = (Real.sqrt (2 * Real.pi / a)) ^ m := by
        rw [hZ_det, Fintype.card_fin, hdet_eq, sqrt_pow_cssp ha.le m, ← div_pow,
          Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hint_gg : Integrable g_gauss volume := by
        rw [← hmp_lp.map_eq, hemb_lp.integrable_map_iff]
        have hfn : g_gauss ∘ (fun z : Fin m → ℝ ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin m))) =
            fun z ↦ Real.exp (6000 * a * r_w ^ 3) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (z - y₀.ofLp)) := by
          funext z; dsimp [g_gauss]
          congr 1; rw [hquad (z - y₀.ofLp), EuclideanSpace.real_norm_sq_eq]; congr 1
          simp only [WithLp.ofLp_sub]; ring
        rw [hfn]
        exact (hint_Q.comp_sub_right y₀.ofLp).const_mul _
      have hfull_gg : (∫ y : EuclideanSpace ℝ (Fin m), g_gauss y ∂volume) =
          Real.exp (6000 * a * r_w ^ 3) * (Real.sqrt (2 * Real.pi / a)) ^ m := by
        rw [← hmp_lp.map_eq, hemb_lp.integral_map]
        have hfn : (fun z : Fin m → ℝ ↦ g_gauss (WithLp.toLp 2 z)) =
            fun z ↦ Real.exp (6000 * a * r_w ^ 3) *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (z - y₀.ofLp)) := by
          funext z; dsimp [g_gauss]
          congr 1; rw [hquad (z - y₀.ofLp), EuclideanSpace.real_norm_sq_eq]; congr 1
          simp only [WithLp.ofLp_sub]; ring
        rw [hfn, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self
            (fun w : Fin m → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q w)) y₀.ofLp,
          ← hZ_eq]
        rfl
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            exact measure_ball_lt_top⟩
      have hint_lhs : IntegrableOn
          (fun y : EuclideanSpace ℝ (Fin m) ↦
            g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y))
          (Metric.ball 0 r_w) volume := by
        obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
        refine (integrable_const Mg).mono'
          (((hg_cont.comp (continuous_expEucl H hCl)).mul
            (continuous_jacEucl H hCl)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |g_rat (expEucl H hCl y)| ≤ Mg := by
          simpa [Real.norm_eq_abs] using hMg _ (Set.mem_univ _)
        have h2 : |haarExpJacobian (chartToLie H hCl y)| ≤ 1 := by
          have hsq : |haarExpJacobian (chartToLie H hCl y)| ^ 2 ≤ 1 ^ 2 := by
            rw [sq_abs, one_pow]; exact haarExpJacobian_sq_le_one _
          exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
        exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
      have hmono1 : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) r_w,
            g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y) ∂volume) ≤
          ∫ y in Metric.ball 0 r_w, g_gauss y ∂volume := by
        refine setIntegral_mono_on hint_lhs hint_gg.integrableOn Metric.isOpen_ball.measurableSet
          fun y hy ↦ ?_
        have hub := (hpt_ball y hy).2
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hy_10 : frobNorm (chartToLie H hCl y).1 ≤ 1 / 10 := by
          rw [frobNorm_chartToLie]
          linarith only [hy, hrw_chart, haarChartRadius_le_tenth H hCl]
        have hJ1 := (haarExpJacobian_le_one hy_10).2
        have hrew : Real.exp (-(a / 2) * ‖y - y₀‖ ^ 2 + 6000 * a * r_w ^ 3) = g_gauss y := by
          dsimp [g_gauss]; rw [← Real.exp_add]; congr 1; ring
        calc g_rat (expEucl H hCl y) * haarExpJacobian (chartToLie H hCl y)
            ≤ g_rat (expEucl H hCl y) * 1 := mul_le_mul_of_nonneg_left hJ1 (hg_pos _).le
          _ = g_rat (expEucl H hCl y) := mul_one _
          _ ≤ g_gauss y := hub.trans_eq hrew
      exact hmono1.trans ((setIntegral_le_integral hint_gg
        (Eventually.of_forall fun y ↦ by dsimp [g_gauss]; positivity)).trans_eq hfull_gg)
    · -- Outside `expBall H hCl r_w`: `g_rat v ≤ exp(-(3 / 32) * a * ρ ^ 2)`!
      have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
      have hpt_out : ∀ v ∈ (expBall H hCl r_w)ᶜ,
          g_rat v ≤ Real.exp (-(3 / 32 : ℝ) * a * ρ ^ 2) := by
        intro v hv
        have hv_norm : ρ ≤ frobNorm (v.1.1 - 1) := hρ_out v hv
        have hnorm_pos := stapledLinkNorm_pos H hs_cont a U ℓ
        have hrat_eq : g_rat v = Real.exp (stapledLinkAct (matrixPlaq L) a U ℓ v -
            stapledLinkAct (matrixPlaq L) a U ℓ v₀) := by
          dsimp [g_rat]; unfold stapledLinkKer
          rw [div_div_div_cancel_right₀ hnorm_pos.ne', ← Real.exp_sub]
        rw [hrat_eq]
        apply Real.exp_le_exp.mpr
        rw [stapledLinkAct_def, stapledLinkAct_def, ← mul_sub, ← Finset.sum_sub_distrib]
        have hv₀_sub1 : frobNorm (v₀.1.1 - 1) ≤ 20 * δ_X := by
          have hv₀_exp : v₀.1.1 = NormedSpace.exp (linStapledAvg X ℓ) := rfl
          rw [hv₀_exp]
          have h := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 1) (linStapledAvg X ℓ)
          have hf1 : ((Nat.factorial 1 : ℝ)⁻¹) = 1 := by norm_num [Nat.factorial]
          have hp1 : expTaylorPoly 1 (linStapledAvg X ℓ) = 1 := by
            unfold expTaylorPoly; simp
          rw [hf1, hp1, one_mul, pow_one] at h
          have hexp2 : Real.exp (frobNorm (linStapledAvg X ℓ)) ≤ 2 := by
            have hn_le : frobNorm (linStapledAvg X ℓ) ≤ 1 / 16 := by
              linarith only [hY₀_norm, hδ_rw, hrw_eighth]
            have hexp_16 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
              have hb := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (by decide : 0 < 2)
              have h1 := (abs_le.mp hb).2
              simp [Finset.sum_range_succ, Nat.factorial] at h1
              linarith only [h1]
            exact (Real.exp_le_exp.mpr hn_le).trans hexp_16
          calc frobNorm (NormedSpace.exp (linStapledAvg X ℓ) - 1)
              ≤ frobNorm (linStapledAvg X ℓ) * Real.exp (frobNorm (linStapledAvg X ℓ)) := h
            _ ≤ (10 * δ_X) * 2 := mul_le_mul hY₀_norm hexp2 (Real.exp_pos _).le (by positivity)
            _ = 20 * δ_X := by ring
        have hterm_le : ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
              matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀) ≤ -(3 / 32 : ℝ) * ρ ^ 2 := by
          intro η _ σ
          set W : H := stapledPathHolonomy U ℓ η σ
          have hW_sub1 : frobNorm (W.1.1 - 1) ≤ 20 * δ_X :=
            (stapledPathHolonomy_bch_linear_approx L hX hδ_pos.le hδ_eighth hX_bdd ℓ η σ).2.1
          have hud : ∀ u : H, (L.repDim : ℝ) - matrixPlaq L (W⁻¹ * u) =
              (1 / 2 : ℝ) * frobNorm (u.1.1 - W.1.1) ^ 2 :=
            fun u ↦ by
              have h1 : (L.repDim : ℝ) - matrixPlaq L (W⁻¹ * u) = unitaryDefect ((W⁻¹ * u).1) := rfl
              rw [h1, unitaryDefect_eq_half_frobNorm_sub_sq, frobNorm_sub_rev,
                ← frobNorm_unitary_mul_left W.1 _]
              have hmul : W.1.1 * ((W⁻¹ * u).1.1 - 1) = u.1.1 - W.1.1 := by
                have hw : W.1.1 * (W⁻¹ * u).1.1 = u.1.1 := by
                  change (W * (W⁻¹ * u)).1.1 = u.1.1; rw [mul_inv_cancel_left]
                rw [Matrix.mul_sub, Matrix.mul_one, hw]
              rw [hmul]
          have hrew_diff : matrixPlaq L (W⁻¹ * v) - matrixPlaq L (W⁻¹ * v₀) =
              ((L.repDim : ℝ) - matrixPlaq L (W⁻¹ * v₀)) -
                ((L.repDim : ℝ) - matrixPlaq L (W⁻¹ * v)) := by ring
          rw [hrew_diff, hud v₀, hud v]
          have hv_W : ρ / 2 ≤ frobNorm (v.1.1 - W.1.1) := by
            have htri := frobNorm_add_le (v.1.1 - W.1.1) (W.1.1 - 1)
            have hsum_eq : (v.1.1 - W.1.1) + (W.1.1 - 1) = v.1.1 - 1 := by abel
            rw [hsum_eq] at htri
            linarith only [htri, hv_norm, hW_sub1, hδ_ρ, hρ_pos]
          have hv₀_W : frobNorm (v₀.1.1 - W.1.1) ≤ ρ / 4 := by
            have htri := frobNorm_sub_le (v₀.1.1 - 1) (W.1.1 - 1)
            have hsub_eq : (v₀.1.1 - 1) - (W.1.1 - 1) = v₀.1.1 - W.1.1 := by abel
            rw [hsub_eq] at htri
            linarith only [htri, hv₀_sub1, hW_sub1, hδ_ρ]
          have hsq_v : (ρ / 2) ^ 2 ≤ frobNorm (v.1.1 - W.1.1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hv_W 2
          have hsq_v₀ : frobNorm (v₀.1.1 - W.1.1) ^ 2 ≤ (ρ / 4) ^ 2 :=
            pow_le_pow_left₀ (frobNorm_nonneg _) hv₀_W 2
          linarith only [hsq_v, hsq_v₀]
        have hsum_le : (∑ η ∈ faceOffsets4D ℓ.2,
            (∑ σ : Equiv.Perm (Fin 4), matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
              ∑ σ : Equiv.Perm (Fin 4), matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀))) ≤
            192 * (-(3 / 32 : ℝ) * ρ ^ 2) := by
          calc (∑ η ∈ faceOffsets4D ℓ.2,
                (∑ σ : Equiv.Perm (Fin 4), matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
                  ∑ σ : Equiv.Perm (Fin 4), matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)))
              = ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
                  (matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
                    matrixPlaq L ((stapledPathHolonomy U ℓ η σ)⁻¹ * v₀)) :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
            _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
                  (-(3 / 32 : ℝ) * ρ ^ 2) :=
                Finset.sum_le_sum fun η hη ↦ Finset.sum_le_sum fun σ _ ↦ hterm_le η hη σ
            _ = 192 * (-(3 / 32 : ℝ) * ρ ^ 2) := by
                simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
                  nsmul_eq_mul]
                ring
        have hmul := mul_le_mul_of_nonneg_left hsum_le
          (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 192))
        linarith only [hmul]
      have hmono_out := setIntegral_mono_on hg_int.integrableOn
        (integrable_const (Real.exp (-(3 / 32 : ℝ) * a * ρ ^ 2))) hmeas_eb.compl hpt_out
      rw [setIntegral_const, smul_eq_mul] at hmono_out
      have hm_le1 : (probHaar H).real (expBall H hCl r_w)ᶜ ≤ 1 := by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      exact hmono_out.trans (mul_le_of_le_one_left (Real.exp_pos _).le hm_le1)
  exact ⟨hZlo_pos, hZhi_pos, hgc_lo, hlo_main, hhi_main⟩

/-! ## Section 4 (`CSSP4`): `d`-Component Gaussian Schur Pushforward & Curved Compact-Group
`nonTreeHaar4D` Sandwich -/

/-- **CSSP4a (`multicomp_schurCoarseMat_gaussian_pushforward`):**
    Exact `d`-component multi-Lie-direction Gaussian Schur integral pushforward by `Fin d` Fubini
    product of `BlockedWeightSchurExtraction4D.schurCoarseMat_gaussian_integral_pushforward`,
    paired with two-sided `d`-component `SmallCube` truncated Gaussian ratio bounds around the
    componentwise saddle `(fun c i ↦ schurSaddle Nc a (fun ℓ ↦ B ℓ c) i)`. -/
theorem multicomp_schurCoarseMat_gaussian_pushforward
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (d : ℕ)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (B : Link4D Nc → Fin d → ℝ) :
    0 < (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d ∧
    (∫ Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ),
        Real.exp (-(β / 2) *
          ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c))) =
      (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c)) ∧
    (∀ {r_c r_shift r_f : ℝ}, 0 ≤ r_c → 0 < r_shift →
      (∀ (ℓ : Link4D Nc) (c : Fin d), |B ℓ c| ≤ r_c) →
      schurSaddleSupConst a * r_c + r_shift ≤ r_f →
      (max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2))) ^ d *
        ((multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c))) ≤
        (∫ Φ in {Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ) |
            ∀ (c : Fin d) (i : Site4D Nc × CellNonTreeIdx), |Φ c i| ≤ r_f},
          Real.exp (-(β / 2) *
            ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c))) ∧
      (∫ Φ in {Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ) |
            ∀ (c : Fin d) (i : Site4D Nc × CellNonTreeIdx), |Φ c i| ≤ r_f},
          Real.exp (-(β / 2) *
            ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c))) ≤
        (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c))) := by
  have h1d := fun c : Fin d ↦
    schurCoarseMat_gaussian_integral_pushforward (Nc := Nc) ha hβ (fun ℓ ↦ B ℓ c)
  obtain ⟨hZ_pos, _, _⟩ := schurCoarseMat_gaussian_integral_pushforward (Nc := Nc) ha hβ
    (fun _ ↦ 0)
  have hZd_pos : 0 < (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d := pow_pos hZ_pos d
  have hprod_exp : ∀ Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ),
      Real.exp (-(β / 2) * ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c)) =
        ∏ c : Fin d, Real.exp (-(β / 2) * jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c)) :=
    fun Φ ↦ by rw [Finset.mul_sum, ← Real.exp_sum]
  have hfull : (∫ Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ),
        Real.exp (-(β / 2) *
          ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c))) =
      (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c)) := by
    simp_rw [hprod_exp]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (c : Fin d) (φ : Site4D Nc × CellNonTreeIdx → ℝ) ↦
        Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ (fun ℓ ↦ B ℓ c)))]
    simp_rw [fun c ↦ (h1d c).2.1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  refine ⟨hZd_pos, hfull, fun {r_c r_shift r_f} hrc hr_sh hB hr_f ↦ ?_⟩
  let S : Set (Site4D Nc × CellNonTreeIdx → ℝ) := SmallCube (Site4D Nc × CellNonTreeIdx) r_f
  have hS_meas : MeasurableSet S := by
    dsimp only [S]
    rw [smallCube_eq_univ_pi_icc_cssp (Site4D Nc × CellNonTreeIdx) r_f]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let P_set : Set (Fin d → (Site4D Nc × CellNonTreeIdx → ℝ)) :=
    {Φ | ∀ (c : Fin d) (i : Site4D Nc × CellNonTreeIdx), |Φ c i| ≤ r_f}
  have hP_eq : P_set = Set.univ.pi (fun _ : Fin d ↦ S) := by
    ext Φ; simp [P_set, S, SmallCube]
  have hP_meas : MeasurableSet P_set := by
    rw [hP_eq]; exact MeasurableSet.univ_pi fun _ ↦ hS_meas
  let g_c : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ) → ℝ :=
    fun c φ ↦ Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ (fun ℓ ↦ B ℓ c))
  have hind_prod : ∀ Φ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ),
      P_set.indicator (fun Ψ ↦ ∏ c : Fin d, g_c c (Ψ c)) Φ =
        ∏ c : Fin d, S.indicator (g_c c) (Φ c) := fun Φ ↦ by
    by_cases hΦ : Φ ∈ P_set
    · rw [Set.indicator_of_mem hΦ]
      have hmem : ∀ c : Fin d, Φ c ∈ S := fun c i ↦ hΦ c i
      exact (Finset.prod_congr rfl fun c _ ↦ Set.indicator_of_mem (hmem c) _).symm
    · rw [Set.indicator_of_notMem hΦ]
      have hnot : ¬ ∀ c : Fin d, Φ c ∈ S := fun hall ↦ hΦ (fun c' i' ↦ hall c' i')
      push Not at hnot
      obtain ⟨c₀, hc₀⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ c₀) (Set.indicator_of_notMem hc₀ _)).symm
  have hcube_prod : (∫ Φ in P_set,
        Real.exp (-(β / 2) * ∑ c : Fin d, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ B ℓ c))) =
      ∏ c : Fin d, ∫ φ in S, g_c c φ := by
    simp_rw [hprod_exp]
    rw [← MeasureTheory.integral_indicator hP_meas]
    refine (integral_congr_ae (Eventually.of_forall fun Φ ↦ hind_prod Φ)).trans ?_
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun c φ ↦ S.indicator (g_c c) φ)]
    exact Finset.prod_congr rfl fun c _ ↦ MeasureTheory.integral_indicator hS_meas
  change _ ≤ (∫ Φ in P_set, _) ∧ (∫ Φ in P_set, _) ≤ _
  rw [hcube_prod]
  let α_lo : ℝ := max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
    Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2))
  let E_c : Fin d → ℝ := fun c ↦
    multidimGaussZ (β • nonTreeHessMat Nc a) *
      Real.exp (-(β / 2) * quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c))
  have hprod_Ec : (∏ c : Fin d, E_c c) =
      (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
        Real.exp (-(β / 2) * ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c)) := by
    dsimp [E_c]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  have hprod_lo : (∏ c : Fin d, α_lo * E_c c) =
      α_lo ^ d * ((multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d *
        Real.exp (-(β / 2) * ∑ c : Fin d, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ B ℓ c))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_Ec]
  have hc_bds : ∀ c : Fin d,
      α_lo * E_c c ≤ (∫ φ in S, g_c c φ) ∧ (∫ φ in S, g_c c φ) ≤ E_c c := fun c ↦ by
    obtain ⟨hlo_c, hhi_c⟩ := (h1d c).2.2 hrc hr_sh (fun ℓ ↦ hB ℓ c) hr_f
    have hnn_int : 0 ≤ ∫ φ in S, g_c c φ :=
      setIntegral_nonneg hS_meas fun _ _ ↦ (Real.exp_pos _).le
    have hEc_nn : 0 ≤ E_c c := mul_nonneg hZ_pos.le (Real.exp_pos _).le
    refine ⟨?_, by dsimp only [S, g_c, E_c]; exact hhi_c⟩
    dsimp only [α_lo]
    rw [max_mul_of_nonneg _ _ hEc_nn, zero_mul]
    dsimp only [S, g_c, E_c] at hnn_int ⊢
    exact max_le hnn_int hlo_c
  refine ⟨?_, ?_⟩
  · rw [← hprod_lo]
    exact Finset.prod_le_prod₀
      (fun c _ ↦ mul_nonneg (le_max_left 0 _) (mul_nonneg hZ_pos.le (Real.exp_pos _).le))
      (fun c _ ↦ (hc_bds c).1)
  · rw [← hprod_Ec]
    exact Finset.prod_le_prod₀
      (fun c _ ↦ setIntegral_nonneg hS_meas fun _ _ ↦ (Real.exp_pos _).le)
      (fun c _ ↦ (hc_bds c).2)

/-- **CSSP4b (`multicomp_doubled_cover_gaussZ_log_ratio_le`):**
    Quantitative doubled-cover log-ratio bound for the `d`-component intra-block Gaussian
    partition prefactors `(multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) a)) ^ d` and
    `(multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a)) ^ d` at mass `m = 0`. -/
theorem multicomp_doubled_cover_gaussZ_log_ratio_le
    {L_c : ℕ} [NeZero L_c] (hLc : 3 ≤ L_c) (d : ℕ)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    0 < (multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) a)) ^ d ∧
    0 < (multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a)) ^ d ∧
    |2 * Real.log ((multidimGaussZ (β • nonTreeHessMat (boxHalf4D L_c) a)) ^ d) -
        Real.log ((multidimGaussZ (β • nonTreeHessMat (boxFull4D L_c) a)) ^ d)| ≤
      784 * (d : ℝ) * (L_c : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ L_c /
        (1 - nonTreeContractionFactor a) := by
  have h := concrete_nonTreeHess_bochner_swap_le (L_c := L_c) hLc d ha hβ le_rfl
  have hpow : ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)],
      nonTreeBochnerGaussZ Nc d a β 0 = (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ d := by
    intro Nc _
    unfold nonTreeBochnerGaussZ multidimGaussZ
    simp only [zero_smul, add_zero]
    have hrew : (fun ξ : Fin d → (Site4D Nc × CellNonTreeIdx → ℝ) ↦
          Real.exp (-(1 / 2 : ℝ) * ∑ c : Fin d, quadFormMat (β • nonTreeHessMat Nc a) (ξ c))) =
        fun ξ ↦ ∏ c : Fin d,
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (β • nonTreeHessMat Nc a) (ξ c)) := by
      funext ξ; rw [Finset.mul_sum, ← Real.exp_sum]
    rw [hrew]
    simpa [Fintype.card_fin] using
      MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin d)
        (fun v : Site4D Nc × CellNonTreeIdx → ℝ ↦
          Real.exp (-(1 / 2 : ℝ) * quadFormMat (β • nonTreeHessMat Nc a) v))
  rwa [hpow (boxHalf4D L_c), hpow (boxFull4D L_c)] at h

private lemma shiftSite4D_blockSite4D_cell_cssp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) (shiftCellSite x ξ ν) (shiftCellParity ξ ν) := by
  funext ρ
  by_cases hρ : ρ = ν
  · subst hρ
    cases hξ : ξ ρ
    · simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, blockSite4D, dblSite4D,
        fineOffset, boolStep]
    · have hL : ∀ (y : Site4D Nc) (η : Fin 4 → Bool),
          blockSite4D (Nf := Nf) y η ρ =
            ((2 * (y ρ).val + boolStep (η ρ) : ℕ) : ZMod (Nf ρ)) :=
        fun y η ↦ by simp [blockSite4D, dblSite4D, fineOffset, Nat.cast_add]
      simp only [shiftCellSite, shiftCellParity, hξ, Bool.cond_true, Bool.not_true,
        shiftSite4D, Function.update_self]
      rw [hL, hL]
      simp only [Function.update_self, hξ, boolStep, Bool.cond_true, Bool.cond_false]
      let s : ℕ := (x ρ).val + 1
      have hval_add : (x ρ + 1).val = s % Nc ρ := by
        rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
        · have hx10 : (x ρ + 1).val = 0 := by have := ZMod.val_lt (x ρ + 1); omega
          rw [hx10, h1, Nat.mod_one]
        · have hgt1 : 1 < Nc ρ := by
            have := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ)); omega
          have : Fact (1 < Nc ρ) := ⟨hgt1⟩
          rw [ZMod.val_add, ZMod.val_one]
      rw [hval_add]
      have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
      have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (x ρ).val + 2 := by
        rw [hNf ρ]
        have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
            2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
        rw [h2, hdiv]; dsimp [s]; ring
      have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
      push_cast at hcast ⊢
      rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
      linear_combination -hcast
  · cases hξ : ξ ν <;>
      simp [shiftCellSite, shiftCellParity, hξ, shiftSite4D, hρ, blockSite4D, dblSite4D,
        fineOffset]

private lemma extendTreeZero_blockSite4D_eq_cellVal_cssp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm) (blockSite4D (Nf := Nf) x ξ, ρ) =
      cellVal φ x ξ ρ := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · have hnot : (blockSite4D (Nf := Nf) x ξ, ρ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
      intro hm
      have ht := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mp hm
      exact Bool.false_ne_true (h.symm.trans ht)
    simp only [h, ↓reduceDIte]
    unfold extendTreeZero
    simp only [hnot, not_false_eq_true, ↓reduceDIte]
    change φ ((nonTreeCellEquiv hNf).symm (nonTreeCellEquiv hNf (x, ⟨(ξ, ρ), h⟩))) = _
    rw [Equiv.symm_apply_apply]
  · have ht : isCellTreeLink (ξ, ρ) = true := Bool.eq_true_of_not_eq_false h
    have hmem := (blockSite4D_mem_treeLinkFinset_iff hNf x ξ ρ).mpr ht
    simp [ht, extendTreeZero_mem_tree _ hmem]

private lemma linPlaqCurl_eq_cellPlaqCurl_cssp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    linPlaqCurl (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
        (blockSite4D (Nf := Nf) x ξ, pq) =
      cellPlaqCurl φ x ξ pq.1.1 pq.1.2 := by
  unfold linPlaqCurl cellPlaqCurl
  dsimp only
  rw [shiftSite4D_blockSite4D_cell_cssp hNf x ξ pq.1.1,
    shiftSite4D_blockSite4D_cell_cssp hNf x ξ pq.1.2,
    extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ,
    extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ]

private lemma condStepSite_blockSite4D_cell_false_cssp {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) {ζ : Fin 4 → Bool} {ν : Fin 4} (hζ : ζ ν = false) (b : Bool) :
    condStepSite (blockSite4D (Nf := Nf) x ζ) ν b =
      blockSite4D (Nf := Nf) x (Function.update ζ ν b) := by
  cases b
  · simp only [condStepSite, Bool.cond_false]
    have hu : Function.update ζ ν false = ζ := by
      funext ρ; by_cases h : ρ = ν <;> simp [h, hζ]
    rw [hu]
  · simp only [condStepSite, Bool.cond_true]
    rw [shiftSite4D_blockSite4D_cell_cssp hNf x ζ ν]
    simp [shiftCellSite, shiftCellParity, hζ]

private lemma linFwdTrans_eq_cellFwdTrans_cssp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
        (dblSite4D (Nf := Nf) x) η σ =
      cellFwdTrans φ x η σ := by
  have hne10 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne21 : σ 2 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have hne20 : σ 2 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have hf1 : fwdMask1 η σ (σ 1) = false := by simp [fwdMask1, hne10]
  have hf2 : fwdMask2 η σ (σ 2) = false := by simp [fwdMask2, fwdMask1, hne21, hne20]
  have hy0 : dblSite4D (Nf := Nf) x = blockSite4D (Nf := Nf) x (fun _ ↦ false) :=
    (blockSite4D_zeroParity x).symm
  have hy1 : condStepSite (dblSite4D (Nf := Nf) x) (σ 0) (η (σ 0)) =
      blockSite4D (Nf := Nf) x (fwdMask1 η σ) := by
    rw [hy0]; exact condStepSite_blockSite4D_cell_false_cssp hNf x rfl (η (σ 0))
  have hy2 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask1 η σ)) (σ 1) (η (σ 1)) =
      blockSite4D (Nf := Nf) x (fwdMask2 η σ) :=
    condStepSite_blockSite4D_cell_false_cssp hNf x hf1 (η (σ 1))
  have hy3 : condStepSite (blockSite4D (Nf := Nf) x (fwdMask2 η σ)) (σ 2) (η (σ 2)) =
      blockSite4D (Nf := Nf) x (fwdMask3 η σ) :=
    condStepSite_blockSite4D_cell_false_cssp hNf x hf2 (η (σ 2))
  unfold linFwdTrans cellFwdTrans
  dsimp only
  rw [hy1, hy2, hy3, hy0]
  have hc : ∀ (ζ : Fin 4 → Bool) (ν : Fin 4) (b : Bool),
      linCondStep (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm))
          (blockSite4D (Nf := Nf) x ζ) ν b =
        (bif b then cellVal φ x ζ ν else 0) :=
    fun ζ ν b ↦ by cases b <;> simp [linCondStep, extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ]
  rw [hc, hc, hc, hc]

private lemma linStapledAvg_eq_cellStapledAvg_cssp
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) (ℓ : Link4D Nc) :
    linStapledAvg (extendTreeZero (φ ∘ (nonTreeCellEquiv hNf).symm)) ℓ =
      cellStapledAvg φ ℓ := by
  unfold linStapledAvg cellStapledAvg
  rw [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  have hηf : η ℓ.2 = false := (Finset.mem_filter.mp hη).2
  unfold linStapledPath cellStapledPath linLongTwoStep
  rw [linFwdTrans_eq_cellFwdTrans_cssp hNf φ ℓ.1 η σ,
    linFwdTrans_eq_cellFwdTrans_cssp hNf φ (shiftSite4D ℓ.1 ℓ.2) η σ,
    shiftSite4D_blockSite4D_cell_cssp hNf ℓ.1 η ℓ.2]
  simp only [shiftCellSite, shiftCellParity, hηf, Bool.cond_false, Bool.not_false,
    extendTreeZero_blockSite4D_eq_cellVal_cssp hNf φ]

private lemma single_plaq_flat_bch_quad_cssp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nf : Fin 4 → ℕ}
    {X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hX_bdd : ∀ e, frobNorm (X e) ≤ M₀)
    (p : Plaquette4D Nf) :
    |(L.repDim : ℝ) -
        matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L 1 X hX) p) -
        (1 / 2 : ℝ) * frobNorm (linPlaqCurl X p) ^ 2| ≤ 40 * M₀ ^ 3 := by
  have hexp_lin : ∀ e : Link4D Nf,
      frobNorm (NormedSpace.exp (X e) - 1 - X e) ≤ M₀ ^ 2 ∧
      frobNorm (NormedSpace.exp (X e) - 1) ≤ 2 * M₀ := fun e ↦ by
    have h2 := exp_sub_taylorPoly_frobNorm_le (by decide : 1 ≤ 2) (X e)
    have hf2 : ((Nat.factorial 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by norm_num [Nat.factorial]
    rw [hf2, expTaylorPoly_two, ← sub_sub] at h2
    have hexp_le2 : Real.exp (frobNorm (X e)) ≤ 2 := by
      have hn : frobNorm (X e) ≤ 1 / 8 := (hX_bdd e).trans hM₀_le
      calc Real.exp (frobNorm (X e))
          ≤ Real.exp (1 / 8 : ℝ) := Real.exp_le_exp.mpr hn
        _ ≤ 1 + (1 / 8 : ℝ) + (1 / 8 : ℝ) ^ 2 := by
            have hb := Real.exp_bound (x := (1 / 8 : ℝ)) (by norm_num) (by decide : 0 < 2)
            have h1 := (abs_le.mp hb).2
            simp [Finset.sum_range_succ, Nat.factorial] at h1
            linarith
        _ ≤ 2 := by norm_num
    have hsq : frobNorm (X e) ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (frobNorm_nonneg _) (hX_bdd e) 2
    have he1 : frobNorm (NormedSpace.exp (X e) - 1 - X e) ≤ M₀ ^ 2 := by
      calc frobNorm (NormedSpace.exp (X e) - 1 - X e)
          ≤ (1 / 2 : ℝ) * frobNorm (X e) ^ 2 * Real.exp (frobNorm (X e)) := h2
        _ ≤ (1 / 2 : ℝ) * M₀ ^ 2 * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hexp_le2
              (Real.exp_pos _).le (by positivity)
        _ = M₀ ^ 2 := by ring
    have he2 : frobNorm (NormedSpace.exp (X e) - 1) ≤ 2 * M₀ := by
      have hsplit : NormedSpace.exp (X e) - 1 =
          (NormedSpace.exp (X e) - 1 - X e) + X e := by abel
      rw [hsplit]
      have htri := frobNorm_add_le (NormedSpace.exp (X e) - 1 - X e) (X e)
      nlinarith [hX_bdd e]
    exact ⟨he1, he2⟩
  let U := expLinkCarrierRange L 1 X hX
  have hU_val : ∀ e : Link4D Nf, (U e).1.1 = NormedSpace.exp (X e) := fun e ↦ by
    change NormedSpace.exp ((1 : ℝ) • X e) = _; rw [one_smul]
  have htwo_step : ∀ e₁ e₂ : Link4D Nf,
      frobNorm ((U e₁).1.1 * (U e₂).1.1 - 1 - (X e₁ + X e₂)) ≤ 4 * M₀ ^ 2 := fun e₁ e₂ ↦ by
    have hid : (U e₁).1.1 * (U e₂).1.1 - 1 - (X e₁ + X e₂) =
        ((U e₁).1.1 - 1 - X e₁) + (U e₁).1.1 * ((U e₂).1.1 - 1 - X e₂) +
          ((U e₁).1.1 - 1) * X e₂ := by noncomm_ring
    rw [hid]
    have hiso := frobNorm_unitary_mul_left (U e₁).1 ((U e₂).1.1 - 1 - X e₂)
    have hmul : frobNorm (((U e₁).1.1 - 1) * X e₂) ≤ 2 * M₀ ^ 2 := by
      calc frobNorm (((U e₁).1.1 - 1) * X e₂)
          ≤ frobNorm ((U e₁).1.1 - 1) * frobNorm (X e₂) := frobNorm_mul_le _ _
        _ ≤ (2 * M₀) * M₀ :=
            mul_le_mul (by rw [hU_val]; exact (hexp_lin e₁).2) (hX_bdd e₂) (frobNorm_nonneg _)
              (by positivity)
        _ = 2 * M₀ ^ 2 := by ring
    have ht1 := frobNorm_add_le
      (((U e₁).1.1 - 1 - X e₁) + (U e₁).1.1 * ((U e₂).1.1 - 1 - X e₂))
      (((U e₁).1.1 - 1) * X e₂)
    have ht2 := frobNorm_add_le ((U e₁).1.1 - 1 - X e₁)
      ((U e₁).1.1 * ((U e₂).1.1 - 1 - X e₂))
    have he1 : frobNorm ((U e₁).1.1 - 1 - X e₁) ≤ M₀ ^ 2 := by
      rw [hU_val]; exact (hexp_lin e₁).1
    have he2 : frobNorm ((U e₁).1.1 * ((U e₂).1.1 - 1 - X e₂)) ≤ M₀ ^ 2 := by
      rw [hiso, hU_val]; exact (hexp_lin e₂).1
    linarith only [ht1, ht2, he1, he2, hmul]
  rcases p with ⟨y, pq⟩
  rw [plaquetteHolonomy4D_defect_eq_half_twoStep_diff_sq L U y pq]
  set e₁ : Link4D Nf := (y, pq.1.1)
  set e₂ : Link4D Nf := (shiftSite4D y pq.1.1, pq.1.2)
  set e₃ : Link4D Nf := (shiftSite4D y pq.1.2, pq.1.1)
  set e₄ : Link4D Nf := (y, pq.1.2)
  set C := linPlaqCurl X (y, pq)
  set R := ((U e₁).1.1 * (U e₂).1.1 - 1 - (X e₁ + X e₂)) -
    ((U e₄).1.1 * (U e₃).1.1 - 1 - (X e₄ + X e₃))
  have hD_eq : ((U e₁).1.1 * (U e₂).1.1) - ((U e₄).1.1 * (U e₃).1.1) = C + R := by
    dsimp only [C, R, e₁, e₂, e₃, e₄]; unfold linPlaqCurl; noncomm_ring
  have hR_le : frobNorm R ≤ 8 * M₀ ^ 2 := by
    dsimp [R]
    linarith only [frobNorm_sub_le ((U e₁).1.1 * (U e₂).1.1 - 1 - (X e₁ + X e₂))
      ((U e₄).1.1 * (U e₃).1.1 - 1 - (X e₄ + X e₃)), htwo_step e₁ e₂, htwo_step e₄ e₃]
  have hC_le : frobNorm C ≤ 4 * M₀ := by
    dsimp [C]; unfold linPlaqCurl
    have s1 := frobNorm_sub_le (X e₁ + X e₂ - X e₃) (X e₄)
    have s2 := frobNorm_sub_le (X e₁ + X e₂) (X e₃)
    have s3 := frobNorm_add_le (X e₁) (X e₂)
    linarith only [s1, s2, s3, hX_bdd e₁, hX_bdd e₂, hX_bdd e₃, hX_bdd e₄]
  rw [hD_eq, ← frobInner_self_eq_frobNorm_sq (C + R), frobInner_add_left,
    frobInner_add_right, frobInner_add_right, frobInner_symm R C,
    frobInner_self_eq_frobNorm_sq C, frobInner_self_eq_frobNorm_sq R]
  have hrew : (1 / 2 : ℝ) * (frobNorm C ^ 2 + frobInner C R + (frobInner C R + frobNorm R ^ 2)) -
      (1 / 2 : ℝ) * frobNorm C ^ 2 =
    frobInner C R + (1 / 2 : ℝ) * frobNorm R ^ 2 := by ring
  rw [hrew]
  have hcs : |frobInner C R| ≤ 32 * M₀ ^ 3 := by
    calc |frobInner C R|
        ≤ frobNorm C * frobNorm R := abs_frobInner_le_frobNorm_mul C R
      _ ≤ (4 * M₀) * (8 * M₀ ^ 2) :=
          mul_le_mul hC_le hR_le (frobNorm_nonneg _) (by positivity)
      _ = 32 * M₀ ^ 3 := by ring
  have hR2 : frobNorm R ^ 2 ≤ 64 * M₀ ^ 4 := by
    calc frobNorm R ^ 2 ≤ (8 * M₀ ^ 2) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg _) hR_le 2
      _ = 64 * M₀ ^ 4 := by ring
  have hm4 : M₀ ^ 4 ≤ (1 / 8 : ℝ) * M₀ ^ 3 := by
    calc M₀ ^ 4 = M₀ * M₀ ^ 3 := by ring
      _ ≤ (1 / 8 : ℝ) * M₀ ^ 3 := mul_le_mul_of_nonneg_right hM₀_le (by positivity)
  have hr_half : |(1 / 2 : ℝ) * frobNorm R ^ 2| ≤ 4 * M₀ ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    linarith only [hR2, hm4]
  have hm3_nn : 0 ≤ M₀ ^ 3 := pow_nonneg hM₀ 3
  exact (abs_add_le (frobInner C R) ((1 / 2 : ℝ) * frobNorm R ^ 2)).trans
    (by linarith only [hcs, hr_half, hm3_nn])

private def flipArrowMeasEquiv (I : Type*) [Fintype I] (m : ℕ) :
    (I → Fin m → ℝ) ≃ᵐ (Fin m → I → ℝ) :=
  (Homeomorph.mk
    { toFun := fun f c i ↦ f i c
      invFun := fun g i c ↦ g c i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (continuous_pi fun c ↦ continuous_pi fun i ↦ (continuous_apply c).comp (continuous_apply i))
    (continuous_pi fun i ↦ continuous_pi fun c ↦
      (continuous_apply i).comp (continuous_apply c))).toMeasurableEquiv

private lemma measurePreserving_flipArrow_cssp (I : Type*) [Fintype I] :
    ∀ m : ℕ, MeasurePreserving (flipArrowMeasEquiv I m) volume volume
  | 0 => by
      let e1 : (I → Fin 0 → ℝ) ≃ᵐ Unit := MeasurableEquiv.ofUniqueOfUnique (I → Fin 0 → ℝ) Unit
      let e2 : (Fin 0 → I → ℝ) ≃ᵐ Unit := MeasurableEquiv.ofUniqueOfUnique (Fin 0 → I → ℝ) Unit
      have hm1 : MeasurePreserving e1 volume (Measure.dirac ()) := by
        refine ⟨e1.measurable, ?_⟩
        have huniv1 : (volume : Measure (I → Fin 0 → ℝ)) Set.univ = 1 := by
          change (Measure.pi fun _ : I ↦ (volume : Measure (Fin 0 → ℝ))) Set.univ = 1
          rw [Measure.pi_univ]
          refine Finset.prod_eq_one fun _ _ ↦ ?_
          change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
          rw [Measure.pi_univ]; simp
        ext s hs
        rw [Measure.map_apply e1.measurable hs, Measure.dirac_apply' () hs]
        by_cases hmem : () ∈ s
        · have hpre : e1 ⁻¹' s = Set.univ := Set.eq_univ_of_forall fun _ ↦ hmem
          rw [hpre, huniv1, Set.indicator_of_mem hmem, Pi.one_apply]
        · have hpre : e1 ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ hmem h
          simp [hpre, hmem]
      have hm2 : MeasurePreserving e2 volume (Measure.dirac ()) :=
        MeasureTheory.volume_preserving_pi_empty (fun _ : Fin 0 ↦ I → ℝ)
      have hcomp : flipArrowMeasEquiv I 0 = e1.trans e2.symm := by
        ext f i; exact Fin.elim0 i
      rw [hcomp]
      exact hm2.symm.comp hm1
  | m + 1 => by
      let s1 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hms1 : MeasurePreserving s1 volume volume :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
      let p1 : (I → Fin (m + 1) → ℝ) ≃ᵐ (I → ℝ × (Fin m → ℝ)) :=
        MeasurableEquiv.arrowCongr' (Equiv.refl I) s1
      have hmp1 : MeasurePreserving p1 volume volume :=
        MeasureTheory.volume_preserving_arrowCongr' (Equiv.refl I) s1 hms1
      let p2 : (I → ℝ × (Fin m → ℝ)) ≃ᵐ (I → ℝ) × (I → Fin m → ℝ) :=
        MeasurableEquiv.arrowProdEquivProdArrow ℝ (Fin m → ℝ) I
      have hmp2 : MeasurePreserving p2 volume volume :=
        MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin m → ℝ) I
      let p3 : (I → ℝ) × (I → Fin m → ℝ) ≃ᵐ (I → ℝ) × (Fin m → I → ℝ) :=
        (MeasurableEquiv.refl (I → ℝ)).prodCongr (flipArrowMeasEquiv I m)
      have hmp3 : MeasurePreserving p3 volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_flipArrow_cssp I m)
      let s2 : (Fin (m + 1) → I → ℝ) ≃ᵐ (I → ℝ) × (Fin m → I → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ I → ℝ) 0
      have hms2 : MeasurePreserving s2 volume volume :=
        MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ (volume : Measure (I → ℝ))) 0
      have hfn : (flipArrowMeasEquiv I (m + 1) : (I → Fin (m + 1) → ℝ) → (Fin (m + 1) → I → ℝ)) =
          s2.symm ∘ p3 ∘ p2 ∘ p1 := by
        funext f c i
        exact Fin.cases rfl (fun _ ↦ rfl) c
      change MeasurePreserving
        (flipArrowMeasEquiv I (m + 1) : (I → Fin (m + 1) → ℝ) → (Fin (m + 1) → I → ℝ))
        volume volume
      rw [hfn]
      exact hms2.symm.comp (hmp3.comp (hmp2.comp hmp1))

private lemma frobNorm_chartToLie_linear_comb_sq_cssp
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    (x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) :
    frobNorm (chartToLie H hCl x).1 ^ 2 =
      ∑ c : Fin (lieDimSubgroup H hCl), (x.ofLp c) ^ 2 := by
  rw [frobNorm_chartToLie, EuclideanSpace.real_norm_sq_eq]

private lemma joint_frob_sum_eq_multicomp_quad_cssp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a : ℝ)
    (ξ : NonTreeLink4D Nc Nf →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))))
    (B : Link4D Nc →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)))) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := lieDimSubgroup H hCl
    let X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      extendTreeZero (fun w ↦ (chartToLie H hCl (ξ w)).1)
    let Φ : Fin m → (Site4D Nc × CellNonTreeIdx → ℝ) :=
      fun c i ↦ (ξ (nonTreeCellEquiv hNf i)).ofLp c
    (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) +
        a * (∑ ℓ : Link4D Nc, frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2) =
      ∑ c : Fin m, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ (B ℓ).ofLp c) := by
  intro H hCl m X Φ
  let E := EuclideanSpace ℝ (Fin m)
  let ψ : E →ₗ[ℝ] Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (lieTangent H hCl).subtype.comp (chartToLie H hCl).toLinearMap
  have hψ_sq : ∀ v : E, frobNorm (ψ v) ^ 2 = ∑ c : Fin m, (v.ofLp c) ^ 2 :=
    fun v ↦ frobNorm_chartToLie_linear_comb_sq_cssp H hCl v
  let ξ_ext : Link4D Nf → E := extendTreeZero ξ
  have hX_ψ : ∀ e : Link4D Nf, X e = ψ (ξ_ext e) := fun e ↦ by
    dsimp [X, ξ_ext]; unfold extendTreeZero
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp [he, map_zero]
    · simp [he, ψ]
  have hcoord_ext : ∀ (c : Fin m) (e : Link4D Nf),
      (ξ_ext e).ofLp c = extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm) e := fun c e ↦ by
    dsimp [ξ_ext, Φ]; unfold extendTreeZero
    by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp [he]
    · simp [he]
  -- 1. Plaquette curl sum:
  have hplaq_sum : (∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) =
      ∑ c : Fin m, ∑ x : Site4D Nc, ∑ ζ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (Φ c) x ζ pq.1.1 pq.1.2) ^ 2 := by
    have hpt : ∀ p : Plaquette4D Nf,
        frobNorm (linPlaqCurl X p) ^ 2 =
          ∑ c : Fin m,
            (linPlaqCurl (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm)) p) ^ 2 := by
      intro ⟨y, pq⟩
      let v : E := ξ_ext (y, pq.1.1) + ξ_ext (shiftSite4D y pq.1.1, pq.1.2) -
        ξ_ext (shiftSite4D y pq.1.2, pq.1.1) - ξ_ext (y, pq.1.2)
      have hv : linPlaqCurl X (y, pq) = ψ v := by
        unfold linPlaqCurl; dsimp only
        rw [hX_ψ, hX_ψ, hX_ψ, hX_ψ, ← map_add, ← map_sub, ← map_sub]
      rw [hv, hψ_sq v]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hvc : v.ofLp c =
          linPlaqCurl (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm)) (y, pq) := by
        dsimp [v]; unfold linPlaqCurl; dsimp only
        change (ξ_ext (y, pq.1.1)).ofLp c + (ξ_ext (shiftSite4D y pq.1.1, pq.1.2)).ofLp c -
            (ξ_ext (shiftSite4D y pq.1.2, pq.1.1)).ofLp c - (ξ_ext (y, pq.1.2)).ofLp c = _
        rw [hcoord_ext, hcoord_ext, hcoord_ext, hcoord_ext]
      rw [hvc]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (blockSiteEquiv hNf), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ζ _ ↦
      Finset.sum_congr rfl fun pq _ ↦ by
        change (linPlaqCurl (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm))
          (blockSite4D (Nf := Nf) x ζ, pq)) ^ 2 = _
        rw [linPlaqCurl_eq_cellPlaqCurl_cssp hNf (Φ c) x ζ pq]
  -- 2. Stapled average sum:
  have hstap_sum : (∑ ℓ : Link4D Nc,
        frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2) =
      ∑ c : Fin m, ∑ ℓ : Link4D Nc, ((B ℓ).ofLp c - cellStapledAvg (Φ c) ℓ) ^ 2 := by
    have hpt : ∀ ℓ : Link4D Nc,
        frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2 =
          ∑ c : Fin m, ((B ℓ).ofLp c - cellStapledAvg (Φ c) ℓ) ^ 2 := fun ℓ ↦ by
      let condE : Site4D Nf → Fin 4 → Bool → E := fun z ν b ↦ bif b then ξ_ext (z, ν) else 0
      let fwdE : Site4D Nf → (Fin 4 → Bool) → Equiv.Perm (Fin 4) → E := fun z η σ ↦
        condE z (σ 0) (η (σ 0)) +
          condE (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)) +
          condE (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1))) (σ 2) (η (σ 2)) +
          condE (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
            (σ 2) (η (σ 2))) (σ 3) (η (σ 3))
      let pathE : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → E := fun η σ ↦
        fwdE (dblSite4D ℓ.1) η σ +
          (ξ_ext (blockSite4D ℓ.1 η, ℓ.2) +
            ξ_ext (shiftSite4D (blockSite4D ℓ.1 η) ℓ.2, ℓ.2)) -
          fwdE (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ
      let avgE : E := (1 / 192 : ℝ) • ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), pathE η σ
      have hcond_ψ : ∀ z ν b, linCondStep X z ν b = ψ (condE z ν b) := fun z ν b ↦ by
        cases b <;> simp [linCondStep, condE, hX_ψ, map_zero]
      have hfwd_ψ : ∀ z η σ, linFwdTrans X z η σ = ψ (fwdE z η σ) := fun z η σ ↦ by
        unfold linFwdTrans; dsimp [fwdE]
        rw [hcond_ψ, hcond_ψ, hcond_ψ, hcond_ψ, map_add, map_add, map_add]
      have hpath_ψ : ∀ η σ, linStapledPath X ℓ η σ = ψ (pathE η σ) := fun η σ ↦ by
        unfold linStapledPath linLongTwoStep; dsimp only [pathE]
        rw [hfwd_ψ, hfwd_ψ, hX_ψ, hX_ψ, ← map_add, ← map_add, ← map_sub]
      have havg_ψ : linStapledAvg X ℓ = ψ avgE := by
        unfold linStapledAvg; dsimp [avgE]
        rw [map_smul, map_sum]
        congr 1; exact Finset.sum_congr rfl fun η _ ↦ by
          rw [map_sum]; exact Finset.sum_congr rfl fun σ _ ↦ hpath_ψ η σ
      have hdiff_ψ : (chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ = ψ (B ℓ - avgE) := by
        rw [havg_ψ, map_sub]; rfl
      rw [hdiff_ψ, hψ_sq (B ℓ - avgE)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcond_c : ∀ z ν b, (condE z ν b).ofLp c =
          linCondStep (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm)) z ν b :=
        fun z ν b ↦ by cases b <;> simp [condE, linCondStep, hcoord_ext]
      have hfwd_c : ∀ z η σ, (fwdE z η σ).ofLp c =
          linFwdTrans (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm)) z η σ :=
        fun z η σ ↦ by
          dsimp [fwdE]; unfold linFwdTrans; dsimp only
          change (condE _ _ _).ofLp c + (condE _ _ _).ofLp c +
              (condE _ _ _).ofLp c + (condE _ _ _).ofLp c = _
          rw [hcond_c, hcond_c, hcond_c, hcond_c]
      have hpath_c : ∀ η σ, (pathE η σ).ofLp c =
          linStapledPath (extendTreeZero ((Φ c) ∘ (nonTreeCellEquiv hNf).symm)) ℓ η σ :=
        fun η σ ↦ by
          dsimp [pathE]; unfold linStapledPath linLongTwoStep
          change (fwdE _ _ _).ofLp c + ((ξ_ext _).ofLp c + (ξ_ext _).ofLp c) -
              (fwdE _ _ _).ofLp c = _
          rw [hfwd_c, hfwd_c, hcoord_ext, hcoord_ext]
      have havg_c : avgE.ofLp c = cellStapledAvg (Φ c) ℓ := by
        rw [← linStapledAvg_eq_cellStapledAvg_cssp hNf (Φ c) ℓ]
        dsimp [avgE]; unfold linStapledAvg
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ hpath_c η σ
      change ((B ℓ).ofLp c - avgE.ofLp c) ^ 2 = _
      rw [havg_c]
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hplaq_sum, hstap_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

/-- **CSSP4c (`curved_nonTree_schur_integral_two_sided_sandwich`):**
    Two-sided curved compact-group `nonTreeHaar4D` integral sandwich answering
    `IntraBlockFibreWeld4D` header line 16: for every `(G, L)` there exist positive group-level
    radii `(r_max, r_w, ρ)` depending ONLY on `(G, L)` such that on every doubled 4D torus
    `Nf = 2 * Nc`, for every `a > 0`, `β > 0`, fine small-ball radius `0 < r_f ≤ r_max`, and coarse
    Lie-algebra configuration `B` (`‖B ℓ‖ ≤ r_c ≤ r_f`), the curved compact-group `nonTreeHaar4D`
    integral of `stapledBlockKer * wilsonBoltzmann4D` over `{W | ∀ w, W w ∈ expBall H hCl r_f}` is
    sandwiched above and below by explicit prefactors times the `lieDimSubgroup`-component
    `schurCoarseMat` Gaussian weight `(multidimGaussZ (β • nonTreeHessMat Nc a)) ^ m *`
    `exp(-(β / 2) * ∑ c, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ (B ℓ).ofLp c))`. -/
theorem curved_nonTree_schur_integral_two_sided_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    let m := lieDimSubgroup H hCl
    ∃ (r_max r_w ρ : ℝ),
      0 < r_max ∧ r_max ≤ haarChartRadius H hCl ∧ r_max ≤ 1 / 80 ∧
      0 < r_w ∧ 0 < ρ ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a β r_f r_c r_shift : ℝ},
        0 < a → 0 < β →
        0 < r_f → r_f ≤ r_max →
        0 ≤ r_c → r_c ≤ r_f →
        0 < r_shift →
        schurSaddleSupConst a * r_c + r_shift ≤ r_f / Real.sqrt ((m : ℝ) + 1) →
        ∀ (B : Link4D Nc → EuclideanSpace ℝ (Fin m)),
          (∀ ℓ : Link4D Nc, ‖B ℓ‖ ≤ r_c) →
          let V : Link4D Nc → H := fun ℓ ↦ expEucl H hCl (B ℓ)
          let r_cube := r_w / (2 * Real.sqrt ((m : ℝ) + 1))
          let Z_lo := haarChartConst H hCl *
            Real.exp (-((killingRatio L / 16) * r_w ^ 2 + 6000 * (β * a) * r_w ^ 3)) *
            gaussCubeZ m (β * a) r_cube
          let Z_hi := haarChartConst H hCl *
            Real.exp (6000 * (β * a) * r_w ^ 3) *
            (Real.sqrt (2 * Real.pi / (β * a))) ^ m +
            Real.exp (-(3 / 32 : ℝ) * (β * a) * ρ ^ 2)
          let E_cubic : ℝ :=
            (40 * β * (Fintype.card (Plaquette4D Nf) : ℝ) +
              6000000 * (β * a) * (Fintype.card (Link4D Nc) : ℝ)) * r_f ^ 3
          let E_jac : ℝ :=
            (killingRatio L / 16) * ((49 * ∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * r_f ^ 2
          let α_trunc : ℝ :=
            (max 0 (1 - 98 * (Fintype.card (Site4D Nc) : ℝ) *
              Real.exp (-(1 / 2 : ℝ) * (β * nonTreeCoercivityConst a) * r_shift ^ 2))) ^ m
          let W_schur : ℝ :=
            (multidimGaussZ (β • nonTreeHessMat Nc a)) ^ m *
              Real.exp (-(β / 2) *
                ∑ c : Fin m, quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ (B ℓ).ofLp c))
          let I_curv : ℝ :=
            ∫ W in {W : NonTreeLink4D Nc Nf → H | ∀ w, W w ∈ expBall H hCl r_f},
              stapledBlockKer H (matrixPlaq L) (β * a) (extendTreeOne W) V *
                wilsonBoltzmann4D (matrixPlaq L) β (extendTreeOne W)
              ∂(nonTreeHaar4D H Nc Nf)
          haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
              Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
                E_cubic - E_jac) *
              (Z_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * α_trunc * W_schur ≤
            I_curv ∧
          I_curv ≤
            haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
              Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) + E_cubic) *
              (Z_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * W_schur := by
  intro H hCl m
  obtain ⟨r_J, hrJ_pos, hrJ_chart, hrJ_well⟩ := curved_haar_smallBall_quadratic_well L
  obtain ⟨r_w, δ_X, ρ, hrw_pos, _, _, hδ_pos, _, hρ_pos, hwire_bds⟩ :=
    stapledLinkKer_wire_inv_two_sided_bounds L
  let r_max : ℝ := min (min r_J δ_X) (1 / 80)
  have hrm_pos : 0 < r_max := lt_min (lt_min hrJ_pos hδ_pos) (by norm_num)
  have hrm_J : r_max ≤ r_J := (min_le_left _ _).trans (min_le_left _ _)
  have hrm_δ : r_max ≤ δ_X := (min_le_left _ _).trans (min_le_right _ _)
  have hrm_80 : r_max ≤ 1 / 80 := min_le_right _ _
  have hrm_chart : r_max ≤ haarChartRadius H hCl := hrm_J.trans hrJ_chart
  refine ⟨r_max, r_w, ρ, hrm_pos, hrm_chart, hrm_80, hrw_pos, hρ_pos,
    fun {Nc Nf} _ _ hNf {a β r_f r_c r_shift} ha hβ hrf_pos hrf_le hrc_nn hrc_rf
      hr_sh hr_sad B hB_norm ↦ ?_⟩
  intro V r_cube Z_lo Z_hi E_cubic E_jac α_trunc W_schur I_curv
  have hs_cont : Continuous (matrixPlaq L) := continuous_matrixPlaq L
  have hβa_pos : 0 < β * a := mul_pos hβ ha
  have hrf_chart : r_f ≤ haarChartRadius H hCl := hrf_le.trans hrm_chart
  have hrf_δ : r_f ≤ δ_X := hrf_le.trans hrm_δ
  have hrf_J : r_f ≤ r_J := hrf_le.trans hrm_J
  have hrf_80 : r_f ≤ 1 / 80 := hrf_le.trans hrm_80
  have h10rf_8 : 10 * r_f ≤ 1 / 8 := by linarith
  have hrf_8 : r_f ≤ 1 / 8 := by linarith
  -- Step 1: Pull `I_curv` back to `NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)` via `CSSP2a`!
  let F_nt : (NonTreeLink4D Nc Nf → H) → ℝ := fun W ↦
    stapledBlockKer H (matrixPlaq L) (β * a) (extendTreeOne W) V *
      wilsonBoltzmann4D (matrixPlaq L) β (extendTreeOne W)
  have hF_nt_cont : Continuous F_nt :=
    ((continuous_stapledBlockKer_left H (Nf := Nf) (Nc := Nc) hs_cont (β * a) V).mul
      (continuous_wilsonBoltzmann4D H hs_cont β)).comp (continuous_extendTreeOne_cssp H)
  have hset_W1 : {W : NonTreeLink4D Nc Nf → H | ∀ w, W w ∈ expBall H hCl r_f} =
      {W : NonTreeLink4D Nc Nf → H | ∀ w, ((fun _ ↦ (1 : H)) w)⁻¹ * W w ∈ expBall H hCl r_f} := by
    ext W; simp
  have hI_pull : I_curv =
      haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
        ∫ ξ in {ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m) | ∀ w, ‖ξ w‖ ≤ r_f},
          F_nt (fun w ↦ expEucl H hCl (ξ w)) *
            (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)))
          ∂volume := by
    dsimp [I_curv]
    rw [hset_W1,
      nonTreeHaar4D_subgroup_saddle_expBall_integral_eq H hCl hNf hrf_pos hrf_chart (fun _ ↦ 1)
        hF_nt_cont]
    simp_rw [one_mul]
    rfl
  -- Step 2: Pointwise two-sided bounds on `{ξ | ∀ w, ‖ξ w‖ ≤ r_f}`!
  let S_ball : Set (NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)) :=
    {ξ | ∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r_f}
  have hSb_eq : S_ball =
      Set.univ.pi (fun _ : NonTreeLink4D Nc Nf ↦
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r_f) := by
    ext ξ; simp [S_ball, Metric.mem_closedBall, dist_zero_right]
  have hSb_meas : MeasurableSet S_ball := by
    rw [hSb_eq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure
      ((volume : Measure (NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m))).restrict S_ball) := ⟨by
    change ((Measure.pi fun _ : NonTreeLink4D Nc Nf ↦
      (volume : Measure (EuclideanSpace ℝ (Fin m)))).restrict S_ball) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hSb_eq, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ measure_closedBall_lt_top⟩
  let J_quad : (NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)) → ℝ := fun ξ ↦
    ∑ c : Fin m,
      jointIntraBlockQuad Nc a (fun i ↦ (ξ (nonTreeCellEquiv hNf i)).ofLp c)
        (fun ℓ ↦ (B ℓ).ofLp c)
  -- Obtain `0 < Z_lo` and `0 < Z_hi` from `hwire_bds` at `X = 0`:
  have h0_mem : ∀ _e : Link4D Nf, (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ∈
      lieTangent H hCl := fun _ ↦ (lieTangent H hCl).zero_mem
  have h0_bdd : ∀ _e : Link4D Nf,
      frobNorm (0 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) ≤ δ_X :=
    fun _ ↦ by rw [frobNorm_zero]; exact hδ_pos.le
  obtain ⟨hZlo_pos, hZhi_pos, _, _, _⟩ :=
    hwire_bds (Nf := Nf) (Nc := Nc) hβa_pos h0_mem h0_bdd ((0 : Site4D Nc), 0)
  let C_lo : ℝ :=
    Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) - E_cubic - E_jac) *
      (Z_hi⁻¹) ^ (Fintype.card (Link4D Nc))
  let C_hi : ℝ :=
    Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) + E_cubic) *
      (Z_lo⁻¹) ^ (Fintype.card (Link4D Nc))
  have hpt_ξ : ∀ ξ ∈ S_ball,
      C_lo * Real.exp (-(β / 2) * J_quad ξ) ≤
        F_nt (fun w ↦ expEucl H hCl (ξ w)) *
          (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) ∧
      F_nt (fun w ↦ expEucl H hCl (ξ w)) *
          (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) ≤
        C_hi * Real.exp (-(β / 2) * J_quad ξ) := by
    intro ξ hξ
    let X : Link4D Nf → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
      extendTreeZero (fun w ↦ (chartToLie H hCl (ξ w)).1)
    have hX : ∀ e : Link4D Nf, X e ∈ lieTangent H hCl := fun e ↦ by
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · dsimp only [X]; rw [extendTreeZero_mem_tree _ he]; exact (lieTangent H hCl).zero_mem
      · dsimp [X]; unfold extendTreeZero
        simp only [he, not_false_eq_true, ↓reduceDIte]
        exact (chartToLie H hCl (ξ ⟨e, he⟩)).2
    have hX_rf : ∀ e : Link4D Nf, frobNorm (X e) ≤ r_f := fun e ↦ by
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · dsimp only [X]; rw [extendTreeZero_mem_tree _ he, frobNorm_zero]; exact hrf_pos.le
      · dsimp [X]; unfold extendTreeZero
        simp only [he, not_false_eq_true, ↓reduceDIte, frobNorm_chartToLie]
        exact hξ ⟨e, he⟩
    have hX_δ : ∀ e : Link4D Nf, frobNorm (X e) ≤ δ_X := fun e ↦ (hX_rf e).trans hrf_δ
    have hU_eq : extendTreeOne (fun w ↦ expEucl H hCl (ξ w)) = expLinkCarrierRange L 1 X hX := by
      funext e
      apply Subtype.ext; apply Subtype.ext
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · have h1 : extendTreeOne (fun w ↦ expEucl H hCl (ξ w)) e = 1 := by simp [extendTreeOne, he]
        have h2 : X e = 0 := by dsimp [X]; simp [extendTreeZero, he]
        rw [h1]
        change (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = NormedSpace.exp ((1 : ℝ) • X e)
        rw [h2, smul_zero, NormedSpace.exp_zero]
      · have h1 : extendTreeOne (fun w ↦ expEucl H hCl (ξ w)) e = expEucl H hCl (ξ ⟨e, he⟩) := by
          simp [extendTreeOne, he]
        have h2 : X e = (chartToLie H hCl (ξ ⟨e, he⟩)).1 := by dsimp [X]; simp [extendTreeZero, he]
        rw [h1]
        change NormedSpace.exp (chartToLie H hCl (ξ ⟨e, he⟩)).1 = NormedSpace.exp ((1 : ℝ) • X e)
        rw [one_smul, h2]
    let V₀ : Link4D Nc → H := fun ℓ ↦ linStapledWireExp L X hX ℓ
    -- Factorization of `stapledBlockKer`:
    have hker_decomp := (stapledBlockKer_wire_ratio_decomp H hs_cont (β * a)
      (expLinkCarrierRange L 1 X hX) V V₀).1
    -- Two-sided bounds on `∏ ℓ, stapledLinkKer ... (V₀ ℓ)`:
    have hprod_v0 : (Z_hi⁻¹) ^ (Fintype.card (Link4D Nc)) ≤
          (∏ ℓ : Link4D Nc,
            stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)) ∧
        (∏ ℓ : Link4D Nc,
            stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)) ≤
          (Z_lo⁻¹) ^ (Fintype.card (Link4D Nc)) := by
      have hlink : ∀ ℓ : Link4D Nc,
          Z_hi⁻¹ ≤ stapledLinkKer H (matrixPlaq L) (β * a)
              (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ) ∧
          stapledLinkKer H (matrixPlaq L) (β * a)
              (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ) ≤ Z_lo⁻¹ := fun ℓ ↦ by
        obtain ⟨_, _, _, hlo_ℓ, hhi_ℓ⟩ := hwire_bds hβa_pos hX hX_δ ℓ
        have hk_pos := stapledLinkKer_pos H hs_cont (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)
        refine ⟨?_, ?_⟩
        · have h1 := inv_anti₀ (inv_pos.mpr hk_pos) hhi_ℓ
          rwa [inv_inv] at h1
        · have h1 := inv_anti₀ hZlo_pos hlo_ℓ
          rwa [inv_inv] at h1
      refine ⟨?_, ?_⟩
      · calc (Z_hi⁻¹) ^ (Fintype.card (Link4D Nc))
            = ∏ _ℓ : Link4D Nc, Z_hi⁻¹ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ ∏ ℓ : Link4D Nc, stapledLinkKer H (matrixPlaq L) (β * a)
                (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr hZhi_pos.le) (fun ℓ _ ↦ (hlink ℓ).1)
      · calc (∏ ℓ : Link4D Nc, stapledLinkKer H (matrixPlaq L) (β * a)
                (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))
            ≤ ∏ _ℓ : Link4D Nc, Z_lo⁻¹ :=
              Finset.prod_le_prod₀
                (fun ℓ _ ↦ (stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V₀ ℓ)).le)
                (fun ℓ _ ↦ (hlink ℓ).2)
          _ = (Z_lo⁻¹) ^ (Fintype.card (Link4D Nc)) := by rw [Finset.prod_const, Finset.card_univ]
    -- Two-sided bounds on `(∏ ℓ, ratio) * wilsonBoltzmann4D`:
    have hX_10 : ∀ e, frobNorm (X e) ≤ 10 * r_f := fun e ↦ (hX_rf e).trans (by linarith)
    have hratio_log : ∀ ℓ : Link4D Nc,
        |Real.log (stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
              stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)) -
            (-(β * a / 2) *
              frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2)| ≤
          6000000 * (β * a) * r_f ^ 3 := fun ℓ ↦ by
      have hB_10 : frobNorm (chartToLie H hCl (B ℓ)).1 ≤ 10 * r_f := by
        rw [frobNorm_chartToLie]
        exact (hB_norm ℓ).trans (hrc_rf.trans (by linarith))
      have havg_10 : frobNorm (linStapledAvg X ℓ) ≤ 10 * r_f :=
        frobNorm_linStapledAvg_le_ten_cssp L hX hrf_pos.le hrf_8 hX_rf ℓ
      have hb := stapledLinkKer_bch_quadratic_wire_weld L (β * a) hX
        (chartToLie H hCl (B ℓ)).2 (linStapledAvg_mem_lieTangent_cssp L hX ℓ)
        (by positivity) h10rf_8 hX_10 hB_10 havg_10 ℓ
      dsimp only at hb
      rw [sub_self, frobNorm_zero, zero_pow two_ne_zero, zero_sub, abs_of_pos hβa_pos] at hb
      have hring1 : (β * a / 2) * (-frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2) =
          -(β * a / 2) * frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2 := by ring
      have hring2 : 6000 * (β * a) * (10 * r_f) ^ 3 = 6000000 * (β * a) * r_f ^ 3 := by ring
      rwa [hring1, hring2] at hb
    have hplaq_sum : |wilsonAction4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX) -
        (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
          (β / 2) * ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2)| ≤
        40 * β * (Fintype.card (Plaquette4D Nf) : ℝ) * r_f ^ 3 := by
      have hw_rew : wilsonAction4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX) -
          (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
            (β / 2) * ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) =
          -β * ∑ p : Plaquette4D Nf,
            ((L.repDim : ℝ) -
              matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L 1 X hX) p) -
              (1 / 2 : ℝ) * frobNorm (linPlaqCurl X p) ^ 2) := by
        unfold wilsonAction4D
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      rw [hw_rew, abs_mul, abs_neg, abs_of_pos hβ]
      have hsum_p : |∑ p : Plaquette4D Nf,
            ((L.repDim : ℝ) -
              matrixPlaq L (plaquetteHolonomy4D (expLinkCarrierRange L 1 X hX) p) -
              (1 / 2 : ℝ) * frobNorm (linPlaqCurl X p) ^ 2)| ≤
          (Fintype.card (Plaquette4D Nf) : ℝ) * (40 * r_f ^ 3) := by
        calc |∑ p : Plaquette4D Nf, _|
            ≤ ∑ p : Plaquette4D Nf, |_ - _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Plaquette4D Nf, (40 * r_f ^ 3) :=
              Finset.sum_le_sum fun p _ ↦
                single_plaq_flat_bch_quad_cssp L hX hrf_pos.le hrf_8 hX_rf p
          _ = (Fintype.card (Plaquette4D Nf) : ℝ) * (40 * r_f ^ 3) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc β * |∑ p : Plaquette4D Nf, _|
          ≤ β * ((Fintype.card (Plaquette4D Nf) : ℝ) * (40 * r_f ^ 3)) :=
            mul_le_mul_of_nonneg_left hsum_p hβ.le
        _ = 40 * β * (Fintype.card (Plaquette4D Nf) : ℝ) * r_f ^ 3 := by ring
    -- Combine `(∏ ℓ, ratio) * wilsonBoltzmann4D`:
    have hrat_prod_pos : 0 < ∏ ℓ : Link4D Nc,
        (stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
          stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)) :=
      Finset.prod_pos fun ℓ _ ↦
        div_pos (stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V ℓ))
          (stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V₀ ℓ))
    have hlog_comb : |Real.log ((∏ ℓ : Link4D Nc,
            (stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
              stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))) *
            wilsonBoltzmann4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX)) -
          (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
            (β / 2) * J_quad ξ)| ≤ E_cubic := by
      unfold wilsonBoltzmann4D
      rw [Real.log_mul hrat_prod_pos.ne' (Real.exp_pos _).ne',
        Real.log_prod fun ℓ _ ↦ (div_pos (stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V ℓ))
          (stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V₀ ℓ))).ne',
        Real.log_exp]
      have hJ_eq := joint_frob_sum_eq_multicomp_quad_cssp L hNf a ξ B
      dsimp only [J_quad] at hJ_eq ⊢
      rw [← hJ_eq]
      have hsum_rat : |(∑ ℓ : Link4D Nc,
            Real.log (stapledLinkKer H (matrixPlaq L) (β * a)
                (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
              stapledLinkKer H (matrixPlaq L) (β * a)
                (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))) -
          (-(β * a / 2) * ∑ ℓ : Link4D Nc,
            frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2)| ≤
          6000000 * (β * a) * (Fintype.card (Link4D Nc) : ℝ) * r_f ^ 3 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc |∑ ℓ : Link4D Nc, _|
            ≤ ∑ ℓ : Link4D Nc, |_ - _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ℓ : Link4D Nc, (6000000 * (β * a) * r_f ^ 3) :=
              Finset.sum_le_sum fun ℓ _ ↦ hratio_log ℓ
          _ = 6000000 * (β * a) * (Fintype.card (Link4D Nc) : ℝ) * r_f ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      let log_rat : Link4D Nc → ℝ := fun ℓ ↦
        Real.log (stapledLinkKer H (matrixPlaq L) (β * a)
            (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
          stapledLinkKer H (matrixPlaq L) (β * a)
            (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))
      have hsplit_diff :
          ((∑ ℓ : Link4D Nc, log_rat ℓ) +
              wilsonAction4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX)) -
            (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
              (β / 2) * ((∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2) +
                a * ∑ ℓ : Link4D Nc,
                  frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2)) =
          ((∑ ℓ : Link4D Nc, log_rat ℓ) -
            (-(β * a / 2) * ∑ ℓ : Link4D Nc,
              frobNorm ((chartToLie H hCl (B ℓ)).1 - linStapledAvg X ℓ) ^ 2)) +
          (wilsonAction4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX) -
            (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) -
              (β / 2) * ∑ p : Plaquette4D Nf, frobNorm (linPlaqCurl X p) ^ 2)) := by ring
      change |((∑ ℓ : Link4D Nc, log_rat ℓ) +
          wilsonAction4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX)) - _| ≤ E_cubic
      rw [hsplit_diff]
      refine (abs_add_le _ _).trans ?_
      dsimp [E_cubic]
      linarith only [hsum_rat, hplaq_sum]
    -- Two-sided Jacobian product bounds on `S_ball`:
    have hjac_prod : Real.exp (-E_jac) ≤
          (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) ∧
        (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))) ≤ 1 := by
      have hw_bds : ∀ w : NonTreeLink4D Nc Nf,
          Real.exp (-(killingRatio L / 16) * r_f ^ 2) ≤
            haarExpJacobian (chartToLie H hCl (ξ w)) ∧
          0 < haarExpJacobian (chartToLie H hCl (ξ w)) ∧
          haarExpJacobian (chartToLie H hCl (ξ w)) ≤ 1 := fun w ↦ by
        have hnorm : frobNorm (chartToLie H hCl (ξ w)).1 ≤ r_f := by
          rw [frobNorm_chartToLie]; exact hξ w
        have h10 : frobNorm (chartToLie H hCl (ξ w)).1 ≤ 1 / 10 := by linarith only [hnorm, hrf_80]
        have hlb := (hrJ_well (chartToLie H hCl (ξ w)) (hnorm.trans hrf_J)).2.2.1
        have hsq : frobNorm (chartToLie H hCl (ξ w)).1 ^ 2 ≤ r_f ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) hnorm 2
        have hcK := killingRatio_pos L
        exact ⟨le_trans (Real.exp_le_exp.mpr (by nlinarith only [hcK, hsq])) hlb,
          haarExpJacobian_pos h10, (haarExpJacobian_le_one h10).2⟩
      refine ⟨?_, Finset.prod_le_one₀ (fun w _ ↦ (hw_bds w).2.1.le) (fun w _ ↦ (hw_bds w).2.2)⟩
      have hcard := (card_tree_and_nonTree_links hNf).2
      calc Real.exp (-E_jac)
          = ∏ _w : NonTreeLink4D Nc Nf, Real.exp (-(killingRatio L / 16) * r_f ^ 2) := by
            rw [Finset.prod_const, Finset.card_univ, hcard, ← Real.exp_nsmul, nsmul_eq_mul]
            dsimp [E_jac]; congr 1; ring
        _ ≤ ∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun w _ ↦ (hw_bds w).1)
    -- Assemble pointwise lower and upper inequalities:
    dsimp [F_nt]
    rw [hU_eq]
    have hF_eq : stapledBlockKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) V *
          wilsonBoltzmann4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX) =
        (∏ ℓ : Link4D Nc,
            stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ)) *
          ((∏ ℓ : Link4D Nc,
              (stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
                stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))) *
            wilsonBoltzmann4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX)) := by
      rw [hker_decomp, mul_assoc]
    rw [hF_eq]
    set M_core := (∏ ℓ : Link4D Nc,
        (stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V ℓ) /
          stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ))) *
      wilsonBoltzmann4D (matrixPlaq L) β (expLinkCarrierRange L 1 X hX)
    have hMc_pos : 0 < M_core := mul_pos hrat_prod_pos (Real.exp_pos _)
    have hMc_lo : Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) - E_cubic -
          (β / 2) * J_quad ξ) ≤ M_core := by
      rw [← Real.exp_log hMc_pos]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hlog_comb).1])
    have hMc_hi : M_core ≤ Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) +
          E_cubic - (β / 2) * J_quad ξ) := by
      rw [← Real.exp_log hMc_pos]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hlog_comb).2])
    have hP0_pos : 0 < ∏ ℓ : Link4D Nc,
        stapledLinkKer H (matrixPlaq L) (β * a) (expLinkCarrierRange L 1 X hX) ℓ (V₀ ℓ) :=
      Finset.prod_pos fun ℓ _ ↦ stapledLinkKer_pos H hs_cont (β * a) _ ℓ (V₀ ℓ)
    have hJ_nn : 0 ≤ ∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w)) :=
      (Real.exp_pos _).le.trans hjac_prod.1
    refine ⟨?_, ?_⟩
    · have hexp_rew : C_lo * Real.exp (-(β / 2) * J_quad ξ) =
          ((Z_hi⁻¹) ^ (Fintype.card (Link4D Nc)) *
            Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) - E_cubic -
              (β / 2) * J_quad ξ)) * Real.exp (-E_jac) := by
        dsimp [C_lo]
        rw [mul_comm _ ((Z_hi⁻¹) ^ _), mul_assoc, ← Real.exp_add,
          mul_assoc ((Z_hi⁻¹) ^ _), ← Real.exp_add]
        congr 2; ring
      rw [hexp_rew]
      exact mul_le_mul (mul_le_mul hprod_v0.1 hMc_lo (Real.exp_pos _).le hP0_pos.le)
        hjac_prod.1 (Real.exp_pos _).le (mul_pos hP0_pos hMc_pos).le
    · have hexp_rew : C_hi * Real.exp (-(β / 2) * J_quad ξ) =
          ((Z_lo⁻¹) ^ (Fintype.card (Link4D Nc)) *
            Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) + E_cubic -
              (β / 2) * J_quad ξ)) * 1 := by
        dsimp [C_hi]
        rw [mul_one, mul_comm _ ((Z_lo⁻¹) ^ _), mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hexp_rew]
      exact mul_le_mul (mul_le_mul hprod_v0.2 hMc_hi hMc_pos.le (by positivity))
        hjac_prod.2 hJ_nn (by positivity)
  -- Step 3: Change variables from `NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)` to
  -- `Fin m → (Site4D Nc × CellNonTreeIdx → ℝ)` via `MeasurePreserving`!
  let I_cell := Site4D Nc × CellNonTreeIdx
  let me_eucl : EuclideanSpace ℝ (Fin m) ≃ᵐ (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.toMeasurableEquiv
  have hmp_eucl : MeasurePreserving me_eucl volume volume :=
    PiLp.volume_preserving_ofLp (Fin m)
  let me_step1 : (NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)) ≃ᵐ (I_cell → (Fin m → ℝ)) :=
    MeasurableEquiv.arrowCongr' (nonTreeCellEquiv hNf).symm me_eucl
  have hmp_step1 : MeasurePreserving me_step1 volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (nonTreeCellEquiv hNf).symm me_eucl hmp_eucl
  let me_tot : (NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m)) ≃ᵐ (Fin m → I_cell → ℝ) :=
    me_step1.trans (flipArrowMeasEquiv I_cell m)
  have hmp_tot : MeasurePreserving me_tot volume volume :=
    (measurePreserving_flipArrow_cssp I_cell m).comp hmp_step1
  have hme_apply : ∀ ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m),
      me_tot ξ = fun c i ↦ (ξ (nonTreeCellEquiv hNf i)).ofLp c := by
    intro ξ; funext c i
    change flipArrowMeasEquiv I_cell m (me_step1 ξ) c i = _
    change me_step1 ξ i c = _
    simp [me_step1, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr, me_eucl]
  obtain ⟨_, hgauss_full, hgauss_cube⟩ :=
    multicomp_schurCoarseMat_gaussian_pushforward (Nc := Nc) m ha hβ
      (fun ℓ c ↦ (B ℓ).ofLp c)
  have hB_coord : ∀ (ℓ : Link4D Nc) (c : Fin m), |(B ℓ).ofLp c| ≤ r_c := fun ℓ c ↦ by
    have h1 : |(B ℓ).ofLp c| ≤ ‖B ℓ‖ := by
      have hsq : |(B ℓ).ofLp c| ^ 2 ≤ ‖B ℓ‖ ^ 2 := by
        rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact h1.trans (hB_norm ℓ)
  -- Integrability of the Gaussian in `ξ`:
  have hint_gauss_Φ : Integrable (fun Φ : Fin m → I_cell → ℝ ↦
      Real.exp (-(β / 2) *
        ∑ c : Fin m, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ (B ℓ).ofLp c))) volume := by
    have hprod_eq : (fun Φ : Fin m → I_cell → ℝ ↦
          Real.exp (-(β / 2) *
            ∑ c : Fin m, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ (B ℓ).ofLp c))) =
        fun Φ ↦ ∏ c : Fin m,
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ (B ℓ).ofLp c)) := by
      funext Φ; rw [Finset.mul_sum, ← Real.exp_sum]
    rw [hprod_eq]
    refine Integrable.fintype_prod
      (f := fun (c : Fin m) (φ : I_cell → ℝ) ↦
        Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ (fun ℓ ↦ (B ℓ).ofLp c)))
      (μ := fun _ ↦ volume) fun c ↦ ?_
    obtain ⟨_, hsq, _, _⟩ := jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha
    let Q := β • nonTreeHessMat Nc a
    have hQh : Q.IsHermitian := by
      change (β • nonTreeHessMat Nc a)ᴴ = β • nonTreeHessMat Nc a
      rw [Matrix.conjTranspose_smul, (nonTreeHessMat_isHermitian Nc a).eq, star_trivial]
    have hco : ∀ ψ : I_cell → ℝ,
        (β * nonTreeCoercivityConst a) * (∑ i, (ψ i) ^ 2) ≤ quadFormMat Q ψ := fun ψ ↦ by
      have hsm : quadFormMat Q ψ = β * quadFormMat (nonTreeHessMat Nc a) ψ := by
        unfold quadFormMat Q; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (nonTreeHessMat_spectral_bounds ha ψ).1 hβ.le
    obtain ⟨_, hint_Q, _⟩ := gaussian_multidim_integral_eq_det Q hQh
      (mul_pos hβ (nonTreeCoercivityConst_pos ha)) hco
    have hpt_c : (fun φ : I_cell → ℝ ↦
          Real.exp (-(β / 2) * jointIntraBlockQuad Nc a φ (fun ℓ ↦ (B ℓ).ofLp c))) =
        fun φ ↦ Real.exp (-(1 / 2 : ℝ) *
            quadFormMat Q (φ - schurSaddle Nc a (fun ℓ ↦ (B ℓ).ofLp c))) *
          Real.exp (-(β / 2) *
            quadFormMat (schurCoarseMat Nc a) (fun ℓ ↦ (B ℓ).ofLp c)) := by
      funext φ; rw [hsq φ, mul_add, Real.exp_add]; congr 1; congr 1
      unfold quadFormMat Q; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt_c]
    exact (hint_Q.comp_sub_right _).mul_const _
  let g_Φ : (Fin m → I_cell → ℝ) → ℝ := fun Φ ↦
    Real.exp (-(β / 2) *
      ∑ c : Fin m, jointIntraBlockQuad Nc a (Φ c) (fun ℓ ↦ (B ℓ).ofLp c))
  have hcomp : (fun ξ ↦ Real.exp (-(β / 2) * J_quad ξ)) = g_Φ ∘ me_tot := by
    funext ξ; simp [J_quad, g_Φ, hme_apply]
  have hint_gauss_ξ : Integrable (fun ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-(β / 2) * J_quad ξ)) volume := by
    rw [hcomp, ← me_tot.measurableEmbedding.integrable_map_iff, hmp_tot.map_eq]
    exact hint_gauss_Φ
  have hgauss_ξ_full : (∫ ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m),
      Real.exp (-(β / 2) * J_quad ξ) ∂volume) = W_schur := by
    have hpt : ∀ ξ, Real.exp (-(β / 2) * J_quad ξ) = g_Φ (me_tot ξ) := congrFun hcomp
    simp_rw [hpt]
    exact (hmp_tot.integral_comp' g_Φ).trans hgauss_full
  -- Integrability of curved integrand on `S_ball`:
  have hint_curv_Sb : IntegrableOn
      (fun ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin m) ↦
        F_nt (fun w ↦ expEucl H hCl (ξ w)) *
          (∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))))
      S_ball volume := by
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hF_nt_cont.continuousOn
    refine (integrable_const Mf).mono'
      (((hF_nt_cont.comp (continuous_pi fun w ↦
        (continuous_expEucl H hCl).comp (continuous_apply w))).mul
        (continuous_finsetProd _ fun w _ ↦
          (continuous_jacEucl H hCl).comp (continuous_apply w))).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |F_nt (fun w ↦ expEucl H hCl (ξ w))| ≤ Mf := by
      simpa [Real.norm_eq_abs] using hMf _ (Set.mem_univ _)
    have h2 : |∏ w : NonTreeLink4D Nc Nf, haarExpJacobian (chartToLie H hCl (ξ w))| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun w _ ↦ ?_
      have hsq : |haarExpJacobian (chartToLie H hCl (ξ w))| ^ 2 ≤ 1 ^ 2 := by
        rw [sq_abs, one_pow]; exact haarExpJacobian_sq_le_one _
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
  have hcH_pow_nn : 0 ≤ haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  rw [hI_pull]
  refine ⟨?_, ?_⟩
  · -- Lower bound via inscribed cube `{Φ | ∀ c i, |Φ c i| ≤ r_f / sqrt(m + 1)}`:
    let r_in : ℝ := r_f / Real.sqrt ((m : ℝ) + 1)
    let P_in : Set (Fin m → I_cell → ℝ) := {Φ | ∀ (c : Fin m) (i : I_cell), |Φ c i| ≤ r_in}
    have hPin_sub : me_tot.symm '' P_in ⊆ S_ball := by
      rintro _ ⟨Φ, hΦ, rfl⟩ w
      let i := (nonTreeCellEquiv hNf).symm w
      have hw_eq : nonTreeCellEquiv hNf i = w := (nonTreeCellEquiv hNf).apply_symm_apply w
      have hcoord : ∀ c : Fin m, ((me_tot.symm Φ) w).ofLp c = Φ c i := fun c ↦ by
        have h1 := congrFun (congrFun (hme_apply (me_tot.symm Φ)) c) i
        rw [me_tot.apply_symm_apply, hw_eq] at h1
        exact h1.symm
      have hsq : ‖(me_tot.symm Φ) w‖ ^ 2 ≤ r_f ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc (∑ c : Fin m, (((me_tot.symm Φ) w).ofLp c) ^ 2)
            = ∑ c : Fin m, (Φ c i) ^ 2 := Finset.sum_congr rfl fun c _ ↦ by rw [hcoord c]
          _ ≤ ∑ _c : Fin m, r_in ^ 2 := Finset.sum_le_sum fun c _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΦ c i) 2
          _ = (m : ℝ) * r_in ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ r_f ^ 2 := by
              have hrin_sq : r_in ^ 2 = r_f ^ 2 / ((m : ℝ) + 1) := by
                dsimp [r_in]; rw [div_pow, Real.sq_sqrt (by positivity)]
              rw [hrin_sq, mul_div_assoc', div_le_iff₀ (by positivity)]
              linarith only [sq_nonneg r_f]
      exact (sq_le_sq₀ (norm_nonneg _) hrf_pos.le).mp hsq
    have hlo_int1 : C_lo * (∫ ξ in S_ball, Real.exp (-(β / 2) * J_quad ξ) ∂volume) ≤
        ∫ ξ in S_ball, F_nt (fun w ↦ expEucl H hCl (ξ w)) *
          (∏ w, haarExpJacobian (chartToLie H hCl (ξ w))) ∂volume := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on (hint_gauss_ξ.integrableOn.const_mul C_lo) hint_curv_Sb hSb_meas
        fun ξ hξ ↦ (hpt_ξ ξ hξ).1
    have hlo_int2 : α_trunc * W_schur ≤
        ∫ ξ in S_ball, Real.exp (-(β / 2) * J_quad ξ) ∂volume := by
      have hsub := setIntegral_mono_set hint_gauss_ξ.integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hPin_sub.eventuallyLE
      refine le_trans ?_ hsub
      change α_trunc * W_schur ≤
        ∫ ξ in me_tot.symm '' P_in, Real.exp (-(β / 2) * J_quad ξ) ∂volume
      rw [hmp_tot.symm.setIntegral_image_emb me_tot.symm.measurableEmbedding
        (fun ξ ↦ Real.exp (-(β / 2) * J_quad ξ)) P_in]
      have hPin_meas : MeasurableSet P_in := by
        have heq : P_in = Set.univ.pi (fun _ : Fin m ↦
            Set.univ.pi (fun _ : I_cell ↦ Set.Icc (-r_in) r_in)) := by
          ext Φ
          constructor
          · intro hΦ c _ i _; exact abs_le.mp (hΦ c i)
          · intro hΦ c i; exact abs_le.mpr (hΦ c trivial i trivial)
        rw [heq]
        exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      have hcongr : (∫ Φ in P_in, Real.exp (-(β / 2) * J_quad (me_tot.symm Φ)) ∂volume) =
          ∫ Φ in P_in, g_Φ Φ ∂volume := by
        refine setIntegral_congr_fun hPin_meas fun Φ _ ↦ ?_
        rw [congrFun hcomp (me_tot.symm Φ)]
        exact congrArg g_Φ (me_tot.apply_symm_apply Φ)
      rw [hcongr]
      exact (hgauss_cube hrc_nn hr_sh hB_coord hr_sad).1
    have hClo_nn : 0 ≤ C_lo := by dsimp [C_lo]; positivity
    have hmul1 := mul_le_mul_of_nonneg_left hlo_int2 hClo_nn
    have hmul2 := mul_le_mul_of_nonneg_left (hmul1.trans hlo_int1) hcH_pow_nn
    calc haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
          Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) - E_cubic - E_jac) *
          (Z_hi⁻¹) ^ (Fintype.card (Link4D Nc)) * α_trunc * W_schur
        = haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) * (C_lo * (α_trunc * W_schur)) := by
          dsimp [C_lo]; ring
      _ ≤ _ := hmul2
  · -- Upper bound:
    have hhi_int1 : (∫ ξ in S_ball, F_nt (fun w ↦ expEucl H hCl (ξ w)) *
          (∏ w, haarExpJacobian (chartToLie H hCl (ξ w))) ∂volume) ≤
        C_hi * W_schur := by
      have h1 : (∫ ξ in S_ball, F_nt (fun w ↦ expEucl H hCl (ξ w)) *
            (∏ w, haarExpJacobian (chartToLie H hCl (ξ w))) ∂volume) ≤
          C_hi * ∫ ξ in S_ball, Real.exp (-(β / 2) * J_quad ξ) ∂volume := by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_mono_on hint_curv_Sb (hint_gauss_ξ.integrableOn.const_mul C_hi) hSb_meas
          fun ξ hξ ↦ (hpt_ξ ξ hξ).2
      have h2 : (∫ ξ in S_ball, Real.exp (-(β / 2) * J_quad ξ) ∂volume) ≤ W_schur := by
        rw [← hgauss_ξ_full]
        exact setIntegral_le_integral hint_gauss_ξ
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      have hChi_nn : 0 ≤ C_hi := by dsimp [C_hi]; positivity
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hChi_nn)
    calc haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) * _
        ≤ haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) * (C_hi * W_schur) :=
          mul_le_mul_of_nonneg_left hhi_int1 hcH_pow_nn
      _ = haarChartConst H hCl ^ (49 * ∏ μ : Fin 4, Nc μ) *
            Real.exp (β * (Fintype.card (Plaquette4D Nf) : ℝ) * (L.repDim : ℝ) + E_cubic) *
            (Z_lo⁻¹) ^ (Fintype.card (Link4D Nc)) * W_schur := by
          dsimp [C_hi]; ring

/-! ## Section 5 (`CSSP5`): Canonical One-Step `SchurUVTargetBall` Constructor with `L¹`
Large-Field Bounds -/

/-- Canonical one-step relative dressed fluctuation weight on coarse grid `Nc` (from fine grid
    `Nf`), dividing `stepSmallFieldWeight` by `exp(-β_orth * S_cl_step s a₀ (S_cl_zero s) V +
    c_rect * symanzikRectAction4D s V)` so Mobius cluster extraction yields zero free remainder. -/
def oneStepFluctWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (β_bare a₀ β_orth c_rect : ℝ) (V : Link4D Nc → G) : ℝ :=
  stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V /
    Real.exp (-β_orth * S_cl_step (Nc := Nc) s a₀ (S_cl_zero (N := Nf) s) V +
      c_rect * symanzikRectAction4D s V)

/-- Supremum norm `sup_{V : Link4D N → G} |f V|` on compact configuration space `Link4D N → G`. -/
def supAbsOnLinks {N : Fin 4 → ℕ} {G : Type*} (f : (Link4D N → G) → ℝ) : ℝ :=
  sSup (Set.range fun V : Link4D N → G ↦ |f V|)

private lemma continuous_indicator_blockWeight_cssp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {S : Set (Link4D Nf → G)} (hS : MeasurableSet S)
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) :
    Continuous fun V : Link4D Nc → G ↦
      ∫ U : Link4D Nf → G,
        S.indicator (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * w U') U
        ∂(linkHaar4D G Nf) := by
  let F : (Link4D Nc → G) → (Link4D Nf → G) → ℝ :=
    fun V U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U
  have hF_uncurry : Continuous (Function.uncurry F) :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul (hw.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set ((Link4D Nc → G) × (Link4D Nf → G)))).exists_bound_of_continuousOn
    hF_uncurry.continuousOn
  refine continuous_of_dominated (bound := fun _ ↦ M)
    (fun V ↦
      (hF_uncurry.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator hS)
    (fun V ↦ Filter.Eventually.of_forall fun U ↦ ?_)
    (integrable_const M)
    (Filter.Eventually.of_forall fun U ↦ ?_)
  · by_cases hU : U ∈ S
    · simp only [Set.indicator_of_mem hU]
      exact hM (V, U) (Set.mem_univ _)
    · simp only [Set.indicator_of_notMem hU, norm_zero]
      exact (norm_nonneg (F V U)).trans (hM (V, U) (Set.mem_univ _))
  · by_cases hU : U ∈ S
    · simp only [Set.indicator_of_mem hU]
      exact hF_uncurry.comp (continuous_id.prodMk continuous_const)
    · simp only [Set.indicator_of_notMem hU]
      exact continuous_const

private lemma stepSmallLarge_pos_and_cont_cssp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (hw_pos : ∀ U, 0 < w U) :
    Continuous (stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w) ∧
    Continuous (stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w) ∧
    (∀ V, 0 < stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) ∧
    (∀ V, (∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf)) =
      stepSmallFieldWeight G (Nf := Nf) (Nc := Nc) s a w V +
        stepLargeFieldWeight G (Nf := Nf) (Nc := Nc) s a w V) := by
  let S := smallFieldSet4D s Nf
  have hS_open : IsOpen S := isOpen_smallFieldSet4D hs
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  refine ⟨continuous_indicator_blockWeight_cssp G hS_meas hs a hw,
    continuous_indicator_blockWeight_cssp G hS_meas.compl hs a hw,
    fun V ↦ ?_, fun V ↦ ?_⟩
  · let f : (Link4D Nf → G) → ℝ := fun U ↦ stapledBlockKer G s a U V * w U
    have hf_cont : Continuous f := (continuous_stapledBlockKer_left G hs a V).mul hw
    have hf_int : Integrable f (linkHaar4D G Nf) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    have hf₀_pos : 0 < f u₀ := mul_pos (stapledBlockKer_pos G hs a u₀ V) (hw_pos u₀)
    have : (linkHaar4D G Nf).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
    have hm_pos : 0 < ((linkHaar4D G Nf) S).toReal :=
      ENNReal.toReal_pos
        (hS_open.measure_ne_zero (linkHaar4D G Nf) ⟨fun _ ↦ 1, one_mem_smallFieldSet4D s Nf⟩)
        (measure_ne_top (linkHaar4D G Nf) S)
    have hge := setIntegral_mono_on (integrable_const (f u₀)) hf_int.integrableOn hS_meas
      fun U _ ↦ hu₀ (Set.mem_univ U)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hge
    unfold stepSmallFieldWeight
    rw [MeasureTheory.integral_indicator hS_meas]
    exact lt_of_lt_of_le (mul_pos hm_pos hf₀_pos) hge
  · let f : (Link4D Nf → G) → ℝ := fun U ↦ stapledBlockKer G s a U V * w U
    have hf_int : Integrable f (linkHaar4D G Nf) :=
      ((continuous_stapledBlockKer_left G hs a V).mul hw).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold stepSmallFieldWeight stepLargeFieldWeight
    change (∫ U, f U ∂(linkHaar4D G Nf)) =
      (∫ U, S.indicator f U ∂(linkHaar4D G Nf)) + (∫ U, Sᶜ.indicator f U ∂(linkHaar4D G Nf))
    rw [← integral_add (hf_int.indicator hS_meas) (hf_int.indicator hS_meas.compl)]
    exact integral_congr_ae (Eventually.of_forall fun U ↦
      congr_fun (Set.indicator_self_add_compl S f).symm U)

private lemma symanzikRectAction4D_shift_inv_cssp {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (v : Site4D N) (V : Link4D N → G) :
    symanzikRectAction4D s (shiftLinkConfig v V) = symanzikRectAction4D s V := by
  have hsh_add : ∀ (x : Site4D N) (μ : Fin 4), shiftSite4D (x + v) μ = shiftSite4D x μ + v := by
    intro x μ; funext ρ; by_cases h : ρ = μ
    · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
      exact add_right_comm _ _ _
    · simp [shiftSite4D, h]
  have hrect_sh : ∀ (x : Site4D N) (μ ν : Fin 4),
      rect1x2Holonomy4D (shiftLinkConfig v V) x μ ν = rect1x2Holonomy4D V (x + v) μ ν := by
    intro x μ ν
    unfold rect1x2Holonomy4D shiftLinkConfig
    dsimp only
    rw [hsh_add x μ, hsh_add (shiftSite4D x μ) μ, hsh_add x ν, hsh_add (shiftSite4D x ν) μ]
  unfold symanzikRectAction4D
  rw [← Equiv.sum_comp (Equiv.addRight v)
    (fun y : Site4D N ↦ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D V y μ ν))]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hrect_sh]; rfl

private lemma continuous_mobius_family_cssp {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G]
    {W : (Link4D N → G) → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ V, 0 < W V)
    (L_wrap : ℕ) :
    (∀ Γ : Finset (Site4D N), Continuous (mobiusClusterActivity W Γ)) ∧
    Continuous (extractedPatchPotential W) ∧
    (∀ γ : Finset (Site4D N), Continuous (pinnedMobiusActivity W L_wrap γ)) ∧
    Continuous (extractedWrapRemainder W L_wrap) := by
  have hpin_cont : ∀ S : Finset (Site4D N), Continuous (pinLinksToSites (G := G) S) := fun S ↦ by
    refine continuous_pi fun ℓ ↦ ?_
    unfold pinLinksToSites
    by_cases h : ℓ.1 ∈ S
    · simp only [h, ↓reduceIte]; exact continuous_apply ℓ
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hmob : ∀ Γ : Finset (Site4D N), Continuous (mobiusClusterActivity W Γ) := fun Γ ↦ by
    unfold mobiusClusterActivity
    refine continuous_finsetSum _ fun S _ ↦ continuous_const.mul ?_
    exact Real.continuousOn_log.comp_continuous
      ((hW_cont.comp (hpin_cont S)).div_const _)
      (fun V ↦ (div_pos (hW_pos _) (hW_pos _)).ne')
  have hext_cont : Continuous (extendPatchConfig4D (Nc := N) (r₀ := 2) (G := G)) := by
    refine continuous_pi fun e ↦ ?_
    unfold extendPatchConfig4D
    by_cases h : ∃ i : PatchLinkIdx 2, (offsetSite4D (0 : Site4D N) i.1, i.2) = e
    · simp only [h, ↓reduceDIte]; exact continuous_apply (Classical.choose h)
    · simp only [h, ↓reduceDIte]; exact continuous_const
  refine ⟨hmob, ?_, fun γ ↦ ?_, ?_⟩
  · unfold extractedPatchPotential
    exact continuous_finsetSum _ fun s _ ↦ (hmob _).comp hext_cont
  · unfold pinnedMobiusActivity
    by_cases hc : (0 : Site4D N) ∈ γ ∧ 3 ≤ torusSpan4D N γ ∧ torusSpan4D N γ < L_wrap
    · simp only [hc, and_self, ↓reduceIte]; exact continuous_const.mul (hmob γ)
    · simp only [hc, ↓reduceIte]; exact continuous_const
  · unfold extractedWrapRemainder
    exact continuous_finsetSum _ fun Γ _ ↦ hmob Γ

private lemma supAbsOnLinks_props_cssp {N : Fin 4 → ℕ}
    {G : Type*} [One G] [TopologicalSpace G] [CompactSpace G]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) :
    0 ≤ supAbsOnLinks f ∧
    (∀ V : Link4D N → G, |f V| ≤ supAbsOnLinks f) ∧
    ((∀ V : Link4D N → G, f V = 0) → supAbsOnLinks f = 0) := by
  have hbdd : BddAbove (Set.range fun V : Link4D N → G ↦ |f V|) :=
    (isCompact_range (continuous_abs.comp hf)).bddAbove
  refine ⟨(abs_nonneg (f fun _ ↦ 1)).trans (le_csSup hbdd ⟨fun _ ↦ 1, rfl⟩),
    fun V ↦ le_csSup hbdd ⟨V, rfl⟩, fun hz ↦ ?_⟩
  unfold supAbsOnLinks
  have hrng : (Set.range fun V : Link4D N → G ↦ |f V|) = {0} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨V, rfl⟩; simp [hz V], fun hy ↦ ⟨fun _ ↦ 1, by simp [hz, hy]⟩⟩
  rw [hrng, csSup_singleton]

/-- **CSSP5 (`schurDressedTube_oneStep_of_curved_decomp`):**
    Canonical one-step free-remainder-free constructor placing
    `GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq [β_bare * a₀]
    (wilsonTheory G L.carrier.continuous_wilsonPlaq β_bare)` inside
    `SchurUVTargetBall G L β_target M₀` (`7 ≤ M₀`, `0 < a₀ ≤ 8`), with coupled variational action
    `S_cl_step s a₀ (S_cl_zero s)`, Mobius-extracted `Φ_loc` and `pinnedMobiusActivity`,
    `coarseSmallFieldCutoff`-routed wrapping remainders, and `L¹` (`∫ |E_lf|`) `linkHaar4D`
    large-field integral hypotheses. -/
theorem schurDressedTube_oneStep_of_curved_decomp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] [NeZero (2 * M₀)] (hM₀ : 7 ≤ M₀)
    {β_bare a₀ β_orth β_target c_rect δ₀ : ℝ}
    (hβ_bare : 0 < β_bare) (ha₀_pos : 0 < a₀) (ha₀_le : a₀ ≤ 8)
    (hβ_lo : betaUVFloor G L ≤ β_orth) (hβ_hi : β_orth ≤ β_target)
    (hcrect : |c_rect| ≤ 4 * cRectGenUV G L / β_orth)
    (hδ₀ : 0 < δ₀) :
    let s := L.carrier.wilsonPlaq
    let hs := L.carrier.continuous_wilsonPlaq
    let W_fluct_h := oneStepFluctWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
      s β_bare a₀ β_orth c_rect
    let W_fluct_f := oneStepFluctWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
      s β_bare a₀ β_orth c_rect
    let Φ_loc := extractedPatchPotential W_fluct_f
    let W_pin_h := pinnedMobiusActivity W_fluct_h M₀
    let W_pin_f := pinnedMobiusActivity W_fluct_f M₀
    let K_poly_h : Finset (Site4D (boxHalf4D M₀)) → ℝ := fun γ ↦ supAbsOnLinks (W_pin_h γ)
    let K_poly_f : Finset (Site4D (boxFull4D M₀)) → ℝ := fun γ ↦ supAbsOnLinks (W_pin_f γ)
    let R_raw_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
      (localPatchAction4D (extractedPatchPotential W_fluct_h) U - localPatchAction4D Φ_loc U) +
        extractedWrapRemainder W_fluct_h M₀ U
    let R_raw_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
      Real.log (W_fluct_f (fun _ ↦ 1) / (W_fluct_h (fun _ ↦ 1)) ^ 2) +
        extractedWrapRemainder W_fluct_f M₀ V
    let R_cut_h : (Link4D (boxHalf4D M₀) → G) → ℝ :=
      fun U ↦ coarseSmallFieldCutoff s δ₀ U * R_raw_h U
    let R_cut_f : (Link4D (boxFull4D M₀) → G) → ℝ :=
      fun V ↦ coarseSmallFieldCutoff s δ₀ V * R_raw_f V
    let S_cl_h := S_cl_step (Nc := boxHalf4D M₀) s a₀ (S_cl_zero (N := boxHalf4D (2 * M₀)) s)
    let S_cl_f := S_cl_step (Nc := boxFull4D M₀) s a₀ (S_cl_zero (N := boxFull4D (2 * M₀)) s)
    let base_h := dressedBoltzmann4D s 0 c_rect
      (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
        pinnedLongPolymerAction4D W_pin_h U')
    let base_f := dressedBoltzmann4D s 0 c_rect
      (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
        pinnedLongPolymerAction4D W_pin_f V')
    let z_half := W_fluct_h (fun _ ↦ 1)
    let E_lf_tot_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U ↦
      (stepSmallFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U -
        z_half * base_h U * Real.exp (R_cut_h U)) +
      stepLargeFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
        s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U
    let E_lf_tot_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V ↦
      (stepSmallFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V -
        z_half ^ 2 * base_f V * Real.exp (R_cut_f V)) +
      stepLargeFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
        s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V
    (∀ p : PatchLinkIdx 2 → G,
      |Φ_loc p| ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) →
    Aperanton.Measure.OscBound Φ_loc
      (fun _ ↦ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L))) →
    polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀)) K_poly_f ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)) →
    polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀)) K_poly_h ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * β_orth)) →
    (∀ U : Link4D (boxHalf4D M₀) → G,
      (∀ p : Plaquette4D (boxHalf4D M₀), s 1 - s (plaquetteHolonomy4D U p) < 2 * δ₀) →
      |R_raw_h U| ≤ 1 / 2560) →
    (∀ V : Link4D (boxFull4D M₀) → G,
      (∀ p : Plaquette4D (boxFull4D M₀), s 1 - s (plaquetteHolonomy4D V p) < 2 * δ₀) →
      |R_raw_f V| ≤ 1 / 1280) →
    (∫ U, |E_lf_tot_h U| ∂(linkHaar4D G (boxHalf4D M₀))) ≤
      (1 / 5120 : ℝ) * (z_half * dressedPartition4D G s 0 c_rect (boxHalf4D M₀)
        (fun U' ↦ -β_orth * S_cl_h U' + localPatchAction4D Φ_loc U' +
          pinnedLongPolymerAction4D W_pin_h U' + R_cut_h U')) →
    (∫ V, |E_lf_tot_f V| ∂(linkHaar4D G (boxFull4D M₀))) ≤
      (1 / 2560 : ℝ) * (z_half ^ 2 * dressedPartition4D G s 0 c_rect (boxFull4D M₀)
        (fun V' ↦ -β_orth * S_cl_f V' + localPatchAction4D Φ_loc V' +
          pinnedLongPolymerAction4D W_pin_f V' + R_cut_f V')) →
    GradedBridgeReduction4D.blockAlong G hs [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G hs β_bare) ∈
      SchurUVTargetBall G L β_target M₀ := by
  intro s hs W_fluct_h W_fluct_f Φ_loc W_pin_h W_pin_f K_poly_h K_poly_f
    R_raw_h R_raw_f R_cut_h R_cut_f S_cl_h S_cl_f base_h base_f z_half
    E_lf_tot_h E_lf_tot_f
    hΦ_bd hΦ_osc hpoly_f hpoly_h hRh_sm hRf_sm hElf_h_l1 hElf_f_l1
  have hNf_h : ∀ μ : Fin 4, boxHalf4D (2 * M₀) μ = 2 * boxHalf4D M₀ μ := by
    intro μ; fin_cases μ <;> simp [boxHalf4D]
  have hNf_f : ∀ μ : Fin 4, boxFull4D (2 * M₀) μ = 2 * boxFull4D M₀ μ := by
    intro μ; fin_cases μ <;> simp [boxFull4D]
  have h7_h : ∀ μ : Fin 4, 7 ≤ boxHalf4D M₀ μ := by
    intro μ; fin_cases μ <;> (simp [boxHalf4D]; omega)
  have h7_f : ∀ μ : Fin 4, 7 ≤ boxFull4D M₀ μ := by
    intro μ; fin_cases μ <;> (simp [boxFull4D]; omega)
  have hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u := L.carrier.wilsonPlaq_conj
  have hs1_eq : s 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
  have hs1_nn : 0 ≤ s 1 := by rw [hs1_eq]; exact Nat.cast_nonneg _
  have hs_abs : ∀ g : G, |s g| ≤ s 1 := fun g ↦ by
    rw [hs1_eq]; exact abs_charPlaq_le_dim G L.carrier.rep g
  have hs_max : ∀ g : G, s g ≤ s 1 := fun g ↦ (le_abs_self _).trans (hs_abs g)
  have hs_min : ∀ g : G, -s 1 ≤ s g := fun g ↦ (abs_le.mp (hs_abs g)).1
  -- Properties of `S_cl_zero` on `2 * M₀` grids:
  have hS0_props : ∀ (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)],
      Continuous (S_cl_zero (N := Nf) s) ∧
      (∀ U : Link4D Nf → G, 0 ≤ S_cl_zero s U) ∧
      S_cl_zero (N := Nf) s (fun _ ↦ 1) = 0 ∧
      (∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
        S_cl_zero s (gaugeTransform4D g U) = S_cl_zero s U) ∧
      (∀ (z : Site4D Nf) (U : Link4D Nf → G),
        S_cl_zero s (shiftLinkConfig z U) = S_cl_zero s U) := by
    intro Nf _
    have hpc : ∀ p : Plaquette4D Nf, Continuous fun U : Link4D Nf → G ↦ plaquetteHolonomy4D U p :=
      fun p ↦ by
        let y := p.1; let μ := p.2.1.1; let ν := p.2.1.2
        exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
          (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv
    refine ⟨?_, fun U ↦ Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (hs_max _), ?_,
      fun g U ↦ ?_, fun z U ↦ ?_⟩
    · unfold S_cl_zero wilsonDeficit4D
      exact continuous_finsetSum _ fun p _ ↦ continuous_const.sub (hs.comp (hpc p))
    · unfold S_cl_zero wilsonDeficit4D
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D Nf ↦ (1 : G)) p = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, sub_self]
    · unfold S_cl_zero wilsonDeficit4D
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform_cssp, hs_conj]
    · unfold S_cl_zero wilsonDeficit4D
      have hsh_add : ∀ (y : Site4D Nf) (μ : Fin 4),
          shiftSite4D (y + z) μ = shiftSite4D y μ + z := by
        intro y μ; funext ρ; by_cases h : ρ = μ
        · subst h; unfold shiftSite4D; simp only [Pi.add_apply, Function.update_self]
          exact add_right_comm _ _ _
        · simp [shiftSite4D, h]
      have hp_sh : ∀ (y : Site4D Nf) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
          plaquetteHolonomy4D (shiftLinkConfig z U) (y, pq) =
            plaquetteHolonomy4D U (y + z, pq) := by
        intro y pq
        unfold plaquetteHolonomy4D shiftLinkConfig; dsimp only
        rw [hsh_add y pq.1.1, hsh_add y pq.1.2]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Equiv.sum_comp (Equiv.addRight z)
          (fun y : Site4D Nf ↦ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (s 1 - s (plaquetteHolonomy4D U (y, pq))))]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [hp_sh y pq]; rfl
  obtain ⟨hS0h_cont, hS0h_nn, hS0h_vac, hS0h_gauge, hS0h_shift⟩ :=
    hS0_props (boxHalf4D (2 * M₀))
  obtain ⟨hS0f_cont, hS0f_nn, hS0f_vac, hS0f_gauge, hS0f_shift⟩ :=
    hS0_props (boxFull4D (2 * M₀))
  -- Apply `BWS2a` (`S_cl_step_attained_cont_gauge_shift_and_bounds`) on half and full boxes:
  obtain ⟨_, hScl_h_cont, hScl_h_nn, hScl_h_vac, _, hScl_h_shift, hScl_h_wire, hScl_h_osc0⟩ :=
    S_cl_step_attained_cont_gauge_shift_and_bounds hNf_h hs hs_conj hs_max hs_min ha₀_pos.le
      hS0h_cont hS0h_nn hS0h_vac hS0h_gauge hS0h_shift
  obtain ⟨_, hScl_f_cont, hScl_f_nn, hScl_f_vac, _, hScl_f_shift, hScl_f_wire, hScl_f_osc0⟩ :=
    S_cl_step_attained_cont_gauge_shift_and_bounds hNf_f hs hs_conj hs_max hs_min ha₀_pos.le
      hS0f_cont hS0f_nn hS0f_vac hS0f_gauge hS0f_shift
  -- Wire ceiling `≤ 64 * |s 1| * |Site4D N|` and `OscBound ≤ 16 * |s 1|` (`a₀ ≤ 8`):
  have hceil_from_wire : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {S_cl : (Link4D N → G) → ℝ}
      (_ : ∀ V : Link4D N → G, S_cl V ≤ a₀ * ∑ ℓ : Link4D N, (s 1 - s (V ℓ)))
      (V : Link4D N → G),
      S_cl V ≤ 64 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by
    intro N _ S_cl hwire V
    have hcard_link : (Fintype.card (Link4D N) : ℝ) = 4 * (Fintype.card (Site4D N) : ℝ) := by
      have hc : Fintype.card (Link4D N) = Fintype.card (Site4D N) * 4 := by
        rw [Fintype.card_prod, Fintype.card_fin]
      rw [hc, Nat.cast_mul]; push_cast; ring
    have hsum_le : (∑ ℓ : Link4D N, (s 1 - s (V ℓ))) ≤
        8 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by
      calc (∑ ℓ : Link4D N, (s 1 - s (V ℓ)))
          ≤ ∑ _ℓ : Link4D N, (2 * |s 1|) := Finset.sum_le_sum fun ℓ _ ↦ by
            linarith [hs1_nn, abs_of_nonneg hs1_nn, hs_min (V ℓ)]
        _ = (Fintype.card (Link4D N) : ℝ) * (2 * |s 1|) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 8 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by rw [hcard_link]; ring
    calc S_cl V
        ≤ a₀ * (8 * |s 1| * (Fintype.card (Site4D N) : ℝ)) :=
          (hwire V).trans (mul_le_mul_of_nonneg_left hsum_le ha₀_pos.le)
      _ ≤ 8 * (8 * |s 1| * (Fintype.card (Site4D N) : ℝ)) :=
          mul_le_mul_of_nonneg_right ha₀_le (by positivity)
      _ = 64 * |s 1| * (Fintype.card (Site4D N) : ℝ) := by ring
  have hosc_16 : ∀ {N : Fin 4 → ℕ} {S_cl : (Link4D N → G) → ℝ},
      Aperanton.Measure.OscBound S_cl (fun _ ↦ 2 * a₀ * s 1) →
      Aperanton.Measure.OscBound S_cl (fun _ ↦ 16 * |s 1|) := by
    intro N S_cl hosc i x g g'
    refine (hosc i x g g').trans ?_
    rw [abs_of_nonneg hs1_nn]
    nlinarith
  -- Properties of `stepSmallFieldWeight`, `stepLargeFieldWeight`, and `oneStepFluctWeight`:
  have hw_h_cont : Continuous (wilsonBoltzmann4D (N := boxHalf4D (2 * M₀)) s β_bare) :=
    continuous_wilsonBoltzmann4D G hs β_bare
  have hw_f_cont : Continuous (wilsonBoltzmann4D (N := boxFull4D (2 * M₀)) s β_bare) :=
    continuous_wilsonBoltzmann4D G hs β_bare
  obtain ⟨hWsf_h_cont, hElf_h_fine_cont, hWsf_h_pos, hsplit_h⟩ :=
    stepSmallLarge_pos_and_cont_cssp G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
      hs (β_bare * a₀) hw_h_cont (fun _ ↦ Real.exp_pos _)
  obtain ⟨hWsf_f_cont, hElf_f_fine_cont, hWsf_f_pos, hsplit_f⟩ :=
    stepSmallLarge_pos_and_cont_cssp G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
      hs (β_bare * a₀) hw_f_cont (fun _ ↦ Real.exp_pos _)
  have hrect_cont : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Continuous (symanzikRectAction4D (N := N) s) := by
    intro N _
    unfold symanzikRectAction4D rect1x2Holonomy4D
    refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
      continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
    let x_μ := shiftSite4D x μ; let x_2μ := shiftSite4D x_μ μ
    let x_ν := shiftSite4D x ν; let x_νμ := shiftSite4D x_ν μ
    exact ((((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
      (continuous_apply (x_2μ, ν))).mul
      (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
      (continuous_apply (x, ν)).inv)
  have hWfl_h_cont : Continuous W_fluct_h := by
    dsimp [W_fluct_h]; unfold oneStepFluctWeight
    exact hWsf_h_cont.div
      (Real.continuous_exp.comp
        ((continuous_const.mul hScl_h_cont).add (continuous_const.mul (hrect_cont _))))
      (fun _ ↦ (Real.exp_pos _).ne')
  have hWfl_f_cont : Continuous W_fluct_f := by
    dsimp [W_fluct_f]; unfold oneStepFluctWeight
    exact hWsf_f_cont.div
      (Real.continuous_exp.comp
        ((continuous_const.mul hScl_f_cont).add (continuous_const.mul (hrect_cont _))))
      (fun _ ↦ (Real.exp_pos _).ne')
  have hWfl_h_pos : ∀ U, 0 < W_fluct_h U :=
    fun U ↦ div_pos (hWsf_h_pos U) (Real.exp_pos _)
  have hWfl_f_pos : ∀ V, 0 < W_fluct_f V :=
    fun V ↦ div_pos (hWsf_f_pos V) (Real.exp_pos _)
  have hWfl_h_shift : ∀ (v : Site4D (boxHalf4D M₀)) (U : Link4D (boxHalf4D M₀) → G),
      W_fluct_h (shiftLinkConfig v U) = W_fluct_h U := by
    intro v U
    dsimp [W_fluct_h]; unfold oneStepFluctWeight
    rw [stepSmallFieldWeight_shift_inv G hNf_h s (β_bare * a₀)
        (fun z U' ↦ Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig s β_bare z U') v U,
      hScl_h_shift v U, symanzikRectAction4D_shift_inv_cssp s v U]
  have hWfl_f_shift : ∀ (v : Site4D (boxFull4D M₀)) (V : Link4D (boxFull4D M₀) → G),
      W_fluct_f (shiftLinkConfig v V) = W_fluct_f V := by
    intro v V
    dsimp [W_fluct_f]; unfold oneStepFluctWeight
    rw [stepSmallFieldWeight_shift_inv G hNf_f s (β_bare * a₀)
        (fun z V' ↦ Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig s β_bare z V') v V,
      hScl_f_shift v V, symanzikRectAction4D_shift_inv_cssp s v V]
  -- Continuity of Mobius-extracted potentials and activities:
  obtain ⟨_, hΦh_cont, hWpin_h_cont, hWrap_h_cont⟩ :=
    continuous_mobius_family_cssp hWfl_h_cont hWfl_h_pos M₀
  obtain ⟨_, hΦf_cont, hWpin_f_cont, hWrap_f_cont⟩ :=
    continuous_mobius_family_cssp hWfl_f_cont hWfl_f_pos M₀
  have hlocPatch_cont : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {Φ : (PatchLinkIdx 2 → G) → ℝ}, Continuous Φ → Continuous (localPatchAction4D (N := N) Φ) :=
    fun hΦ ↦ by
      unfold localPatchAction4D patchAt4D
      exact continuous_finsetSum _ fun x _ ↦
        hΦ.comp (continuous_pi fun p ↦ continuous_apply (offsetSite4D x p.1, p.2))
  have hRraw_h_cont : Continuous R_raw_h :=
    ((hlocPatch_cont hΦh_cont).sub (hlocPatch_cont hΦf_cont)).add hWrap_h_cont
  have hRraw_f_cont : Continuous R_raw_f := continuous_const.add hWrap_f_cont
  have hbase_h_cont : Continuous base_h := by
    dsimp [base_h]; unfold dressedBoltzmann4D symanzikPolymerTilt
    exact (continuous_wilsonBoltzmann4D G hs 0).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (hrect_cont _)).add
          (((continuous_const.mul hScl_h_cont).add (hlocPatch_cont hΦf_cont)).add
            (continuous_pinnedLongPolymerAction4D hWpin_h_cont))))
  have hbase_f_cont : Continuous base_f := by
    dsimp [base_f]; unfold dressedBoltzmann4D symanzikPolymerTilt
    exact (continuous_wilsonBoltzmann4D G hs 0).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (hrect_cont _)).add
          (((continuous_const.mul hScl_f_cont).add (hlocPatch_cont hΦf_cont)).add
            (continuous_pinnedLongPolymerAction4D hWpin_f_cont))))
  -- Exact Mobius decomposition identities (`BWS3c`) on `boxHalf4D M₀` and `boxFull4D M₀`:
  have h3M₀ : 3 ≤ M₀ := by omega
  have hcore_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      stepSmallFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U =
        z_half * base_h U * Real.exp (R_raw_h U) := by
    intro U
    have hdec := extractedDecomposition_exact h7_h h3M₀ W_fluct_h (hWfl_h_pos _).ne'
      hWfl_h_shift U
    have hrew_rhs : localPatchAction4D (extractedPatchPotential W_fluct_h) U +
          pinnedLongPolymerAction4D W_pin_h U + extractedWrapRemainder W_fluct_h M₀ U =
        localPatchAction4D Φ_loc U + pinnedLongPolymerAction4D W_pin_h U + R_raw_h U := by
      dsimp [R_raw_h]; ring
    rw [hrew_rhs] at hdec
    have hexp_eq := congrArg Real.exp hdec
    rw [Real.exp_log (div_pos (hWfl_h_pos U) (hWfl_h_pos _))] at hexp_eq
    have hW_eq : W_fluct_h U = z_half *
        Real.exp (localPatchAction4D Φ_loc U + pinnedLongPolymerAction4D W_pin_h U +
          R_raw_h U) := by
      have hm := congrArg (fun t ↦ z_half * t) hexp_eq
      rwa [mul_div_cancel₀ _ (hWfl_h_pos _).ne'] at hm
    have hsf_eq : stepSmallFieldWeight G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) U =
        W_fluct_h U * Real.exp (-β_orth * S_cl_h U + c_rect * symanzikRectAction4D s U) := by
      dsimp [W_fluct_h, S_cl_h]; unfold oneStepFluctWeight
      exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
    rw [hsf_eq, hW_eq]
    dsimp [base_h]; unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    rw [zero_mul, Real.exp_zero, one_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hcore_f : ∀ V : Link4D (boxFull4D M₀) → G,
      stepSmallFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V =
        z_half ^ 2 * base_f V * Real.exp (R_raw_f V) := by
    intro V
    have hdec := extractedDecomposition_exact h7_f h3M₀ W_fluct_f (hWfl_f_pos _).ne'
      hWfl_f_shift V
    have hexp_eq := congrArg Real.exp hdec
    rw [Real.exp_log (div_pos (hWfl_f_pos V) (hWfl_f_pos _))] at hexp_eq
    have hW_eq : W_fluct_f V = W_fluct_f (fun _ ↦ 1) *
        Real.exp (localPatchAction4D Φ_loc V + pinnedLongPolymerAction4D W_pin_f V +
          extractedWrapRemainder W_fluct_f M₀ V) := by
      have hm := congrArg (fun t ↦ W_fluct_f (fun _ ↦ 1) * t) hexp_eq
      rwa [mul_div_cancel₀ _ (hWfl_f_pos _).ne'] at hm
    have hz_rat : W_fluct_f (fun _ ↦ 1) =
        z_half ^ 2 * Real.exp (Real.log (W_fluct_f (fun _ ↦ 1) / z_half ^ 2)) := by
      rw [Real.exp_log (div_pos (hWfl_f_pos _) (pow_pos (hWfl_h_pos _) 2)),
        mul_div_cancel₀ _ (pow_pos (hWfl_h_pos _) 2).ne']
    have hsf_eq : stepSmallFieldWeight G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
          s (β_bare * a₀) (wilsonBoltzmann4D s β_bare) V =
        W_fluct_f V * Real.exp (-β_orth * S_cl_f V + c_rect * symanzikRectAction4D s V) := by
      dsimp [W_fluct_f, S_cl_f]; unfold oneStepFluctWeight
      exact (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
    rw [hsf_eq, hW_eq, hz_rat]
    dsimp [base_f, R_raw_f, z_half]
    unfold dressedBoltzmann4D wilsonBoltzmann4D wilsonAction4D symanzikPolymerTilt
    rw [zero_mul, Real.exp_zero, one_mul, mul_assoc, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  -- Apply `BWS4c` (`coarseCutoff_additive_decomposition`) on `boxHalf4D` and `boxFull4D`:
  obtain ⟨_, _, _, _, hRcut_h_cont, hEtot_h_cont, hRcut_h_bd, hadd_h, _⟩ :=
    coarseCutoff_additive_decomposition hs hδ₀ z_half (1 / 2560)
      hbase_h_cont hWsf_h_cont hRraw_h_cont hElf_h_fine_cont hRh_sm (fun U _ ↦ hcore_h U)
  obtain ⟨_, _, _, _, hRcut_f_cont, hEtot_f_cont, hRcut_f_bd, hadd_f, _⟩ :=
    coarseCutoff_additive_decomposition hs hδ₀ (z_half ^ 2) (1 / 1280)
      hbase_f_cont hWsf_f_cont hRraw_f_cont hElf_f_fine_cont hRf_sm (fun V _ ↦ hcore_f V)
  -- Side positivity of `blockAlong G hs [β_bare * a₀] (wilsonTheory G hs β_bare)`:
  have hside_pos_one : ∀ (M : ℕ) [NeZero M],
      (∀ U, 0 < (GradedBridgeReduction4D.blockAlong G hs [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G hs β_bare) M).half U) ∧
      (∀ V, 0 < (GradedBridgeReduction4D.blockAlong G hs [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G hs β_bare) M).full V) := by
    intro M _
    have hpos_int : ∀ (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
        (V : Link4D Nc → G),
        0 < ∫ U : Link4D Nf → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s (β_bare * a₀) U V *
            wilsonBoltzmann4D s β_bare U ∂(linkHaar4D G Nf) := by
      intro Nf Nc _ _ V
      let f : (Link4D Nf → G) → ℝ := fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s (β_bare * a₀) U V * wilsonBoltzmann4D s β_bare U
      have hf_c : Continuous f :=
        (continuous_stapledBlockKer_left G hs (β_bare * a₀) V).mul
          (continuous_wilsonBoltzmann4D G hs β_bare)
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
      calc (0 : ℝ) < f u₀ :=
            mul_pos (stapledBlockKer_pos G hs (β_bare * a₀) u₀ V) (Real.exp_pos _)
        _ = ∫ _ : Link4D Nf → G, f u₀ ∂(linkHaar4D G Nf) := by simp
        _ ≤ ∫ U : Link4D Nf → G, f U ∂(linkHaar4D G Nf) :=
            integral_mono (integrable_const _)
              (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun U ↦ hu₀ (Set.mem_univ U)
    exact ⟨fun U ↦ hpos_int (boxHalf4D (2 * M)) (boxHalf4D M) U,
      fun V ↦ hpos_int (boxFull4D (2 * M)) (boxFull4D M) V⟩
  -- Construct `T₁ : SchurDressedUVTheory G M₀`:
  let T₁ : SchurDressedUVTheory G M₀ :=
    { sideTheory := GradedBridgeReduction4D.blockAlong G hs [β_bare * a₀]
        (GradedBridgeReduction4D.wilsonTheory G hs β_bare)
      β_orth := β_orth
      c_rect := c_rect
      S_cl_h := S_cl_h
      S_cl_f := S_cl_f
      Φ_loc := Φ_loc
      W_pin_h := W_pin_h
      W_pin_f := W_pin_f
      K_poly_h := K_poly_h
      K_poly := K_poly_f
      hScl_h_cont := hScl_h_cont
      hScl_f_cont := hScl_f_cont
      hScl_h_nonneg := hScl_h_nn
      hScl_f_nonneg := hScl_f_nn
      hScl_h_vac := hScl_h_vac
      hScl_f_vac := hScl_f_vac
      hΦ_cont := hΦf_cont
      hW_h_cont := hWpin_h_cont
      hW_f_cont := hWpin_f_cont
      hW_h_long := fun γ hlt U ↦ by
        dsimp [W_pin_h]; unfold pinnedMobiusActivity
        have hn : ¬ (3 ≤ torusSpan4D (boxHalf4D M₀) γ) := by omega
        simp [hn]
      hW_f_long := fun γ hlt V ↦ by
        dsimp [W_pin_f]; unfold pinnedMobiusActivity
        have hn : ¬ (3 ≤ torusSpan4D (boxFull4D M₀) γ) := by omega
        simp [hn]
      hW_h_pinned := fun γ hnot U ↦ by
        dsimp [W_pin_h]; unfold pinnedMobiusActivity; simp [hnot]
      hW_f_pinned := fun γ hnot V ↦ by
        dsimp [W_pin_f]; unfold pinnedMobiusActivity; simp [hnot]
      hK_h_nonneg := fun γ ↦ (supAbsOnLinks_props_cssp (hWpin_h_cont γ)).1
      hK_h_pinned := fun γ hnot ↦
        (supAbsOnLinks_props_cssp (hWpin_h_cont γ)).2.2 fun U ↦ by
          unfold pinnedMobiusActivity; simp [hnot]
      hW_h_le_K := fun γ U ↦ (supAbsOnLinks_props_cssp (hWpin_h_cont γ)).2.1 U
      hK_nonneg := fun γ ↦ (supAbsOnLinks_props_cssp (hWpin_f_cont γ)).1
      hK_pinned := fun γ hnot ↦
        (supAbsOnLinks_props_cssp (hWpin_f_cont γ)).2.2 fun V ↦ by
          unfold pinnedMobiusActivity; simp [hnot]
      hW_f_le_K := fun γ V ↦ (supAbsOnLinks_props_cssp (hWpin_f_cont γ)).2.1 V
      s_plaq := s
      hs_cont := hs
      β_bare := β_bare
      hβ_bare := hβ_bare.le
      sharpnesses := [β_bare * a₀]
      hsharp_pos := by
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha; exact mul_pos hβ_bare ha₀_pos
      hpush := rfl
      hside_pos := hside_pos_one
      z_half := z_half
      hz_half_pos := hWfl_h_pos _
      R_wrap_h := R_cut_h
      R_wrap_f := R_cut_f
      E_lf_h := E_lf_tot_h
      E_lf_f := E_lf_tot_f
      hR_h_cont := hRcut_h_cont
      hR_f_cont := hRcut_f_cont
      hE_h_cont := hEtot_h_cont
      hE_f_cont := hEtot_f_cont
      hdensity_half := fun U ↦ by
        change (∫ U', stapledBlockKer G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
            s (β_bare * a₀) U' U * wilsonBoltzmann4D s β_bare U'
            ∂(linkHaar4D G (boxHalf4D (2 * M₀)))) = _
        rw [hsplit_h U, hadd_h U]
        congr 1
        dsimp only [base_h]
        unfold dressedBoltzmann4D symanzikPolymerTilt
        dsimp only [R_cut_h, s]
        rw [mul_assoc, mul_assoc (wilsonBoltzmann4D _ 0 U), ← Real.exp_add]
        congr 3; ring
      hdensity_full := fun V ↦ by
        change (∫ U', stapledBlockKer G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
            s (β_bare * a₀) U' V * wilsonBoltzmann4D s β_bare U'
            ∂(linkHaar4D G (boxFull4D (2 * M₀)))) = _
        rw [hsplit_f V, hadd_f V]
        congr 1
        dsimp only [base_f]
        unfold dressedBoltzmann4D symanzikPolymerTilt
        dsimp only [R_cut_f, s]
        rw [mul_assoc, mul_assoc (wilsonBoltzmann4D _ 0 V), ← Real.exp_add]
        congr 3; ring }
  obtain ⟨_, _, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hexp_β : Real.exp (-(cLfUV * β_orth)) ≤ Real.exp (-(cLfUV * betaUVFloor G L)) := by
    apply Real.exp_le_exp.mpr
    unfold cLfUV; linarith only [hβ_lo]
  have hpoly_f_fl : polymerBanachNorm kappaBanachUV (torusSpan4D (boxFull4D M₀)) K_poly_f ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    hpoly_f.trans (mul_le_mul_of_nonneg_left hexp_β (by positivity))
  have hpoly_h_fl : polymerBanachNorm kappaBanachUV (torusSpan4D (boxHalf4D M₀)) K_poly_h ≤
      2 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    hpoly_h.trans (mul_le_mul_of_nonneg_left hexp_β (by positivity))
  refine ⟨T₁, rfl, rfl,
    { hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      htube_f := ⟨hβ_lo, hcrect, hpoly_f_fl⟩
      htube_h := ⟨hβ_lo, hcrect, hpoly_h_fl⟩
      hΦ_bd := hΦ_bd
      hΦ_osc := hΦ_osc
      hScl_h_ceil := hceil_from_wire hScl_h_wire
      hScl_f_ceil := hceil_from_wire hScl_f_wire
      hScl_h_osc := hosc_16 hScl_h_osc0
      hScl_f_osc := hosc_16 hScl_f_osc0
      hRw_h_bd := hRcut_h_bd
      hRw_f_bd := hRcut_f_bd
      hElf_h_bd := (MeasureTheory.abs_integral_le_integral_abs (f := E_lf_tot_h)).trans hElf_h_l1
      hElf_f_bd := (MeasureTheory.abs_integral_le_integral_abs (f := E_lf_tot_f)).trans
        hElf_f_l1 }⟩

end

end Aperanton.CurvedSchurSaddlePushforward4D

