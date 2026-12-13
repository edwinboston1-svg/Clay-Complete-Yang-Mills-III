/-
  Aperanton/SU2PinnedCharacterPositivityAndCasimirStiffness4D.lean -- NON-NEGATIVE PETER-WEYL
  CHARACTER WEIGHTS OF THE 4D PINNED HOLONOMY PARTITION FUNCTION, EXACT FINITE-CHORD BOUND, AND
  UNCONDITIONAL ZERO-REMAINDER SU(2) CASIMIR STIFFNESS BOUND ON `linkHaar4D` / `ymExpect4D`
  (SPCP1 TO SPCP4).

  Staked in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` before first compile (2026-12-06).

  (UNB) IS NOT PROVED.  (A) IS NOT PROVED.  `hoffB` IS NOT PROVED.
  This module proves an unconditional lattice theorem on `ymExpect4D` / `pinnedHolonomyZ4D`
  closing the `50.3(b) -> 50.3(d) -> 52.2` bridge; it bounds `su2PinnedStiffness4D` at no coupling
  above the strong window and moves no line of the Plan of Record meter (M1..M4).

  WHY.  `PinnedBoundaryHolonomyReflectionPositivity4D` (`PBHR2a`, `PBHR3b`) proved that
  `pinnedHolonomyZ4D` is positive-definite on `G`, and bounded `1 - Z_pin(-1)/Z_pin(1)` by the
  path integral `int_0^pi |su2PinnedMeanCurrent4D t| dt` across all twist angles `t in [0, pi]`.
  Separately, `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D` (`PVS2`) proved the sharp `SU(2)`
  inequality `1 - centerTwistCharRatio p <= 2 * casimirStiffness p` on abstract finite probability
  vectors `p : Fin M -> R`, without connecting `p` to `pinnedHolonomyZ4D` or `ymExpect4D`.

  WHAT THIS MODULE PROVES (`W = 0`: Fubini + OS site reflection positivity, Weyl class formula,
  Fejer approximate identity, and elementary Chebyshev/sine bounds):
    SPCP1 `pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D`, `pinnedCharWeight_nonneg`,
          `su2PinnedSpinWeight_nonneg`, `su2_truncSpinDist_stiffness_sharp`:
          For EVERY compact group `G` and EVERY `R : ContUnitaryRep G d`, the Haar inner product of
          `pinnedHolonomyZ4D` with `Re(R.char)` is non-negative (via Fubini + site reflection
          positivity on `ymExpect4D`).  On `SU2Group`, every spin-`m/2` weight `w_m >= 0`, feeding
          `PVS2` on every positive finite truncation.
    SPCP2 `su2PinnedHolonomyZ_axis_indep`, `su2_pinned_chord_bound`:
          `pinnedHolonomyZ4D ... (su2AxisGroup hunit t)` is independent of the unit axis
          `(n1, n2, n3) in S^2`, and for EVERY `h in (0, 1/2]`:
          `(1 - cos h) * (1 - Z_pin(su2NegOne) / Z_pin(1)) <=
            2 * (1 - Z_pin(su2AxisGroup hunit h) / Z_pin(1))` with ZERO remainder.
    SPCP3 `su2PinnedStiffness4D`, `hasDerivAt_su2PinnedMeanCurrent_zero`,
          `su2_pinned_casimir_stiffness_bound_50_3_d`:
          Differentiating `su2PinnedMeanCurrent4D` at `t = 0` identifies `su2PinnedStiffness4D`
          as the untwisted (`t = 0`) contact-minus-variance stiffness, and passing `h -> 0+` in
          `SPCP2` proves WITH ZERO UNPROVED HYPOTHESES:
          `1 - Z_pin(su2NegOne) / Z_pin(1) <= 2 * su2PinnedStiffness4D beta beta_pin N hunit`.
    SPCP4 `su2_ymExpect4D_pinned_twist_le_two_stiffness`:
          Direct `ymExpect4D` ratio formulation on `linkHaar4D SU2Group N`, eliminating the
          `[0, pi]` twisted-measure integral of `PBHR3b` in favour of `t = 0` alone.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.PeterWeylCompletenessSU2

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

noncomputable section

/-! ## Part 1 (`SPCP1`): `ymExpect4D` Bridge & Non-Negative Character Weights on Compact `G` -/

private lemma spcp_cont_slice {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) (x : X) :
    Continuous (F x) :=
  hF.comp (continuous_const.prodMk continuous_id)

private lemma spcp_cont_slice_right {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) (y : Y) :
    Continuous (fun x ↦ F x y) :=
  hF.comp (continuous_id.prodMk continuous_const)

private lemma continuous_posHalfPinWeight_local
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β_pin : ℝ) (g : G) :
    Continuous (posHalfPinWeight (N := N) s β_pin g) := by
  unfold posHalfPinWeight
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun x _ ↦ hs.comp (continuous_const.mul (continuous_apply (x, 1)))

private lemma continuous_posHalfPinWeight_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β_pin : ℝ) :
    Continuous (fun p : G × (Link4D N → G) ↦ posHalfPinWeight s β_pin p.1 p.2) := by
  unfold posHalfPinWeight
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun x _ ↦ hs.comp ?_
  exact continuous_fst.inv.mul ((continuous_apply (x, 1)).comp continuous_snd)

private lemma continuous_reflLinkConfig0_local
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    Continuous (reflLinkConfig0 (N := N) (G := G)) := by
  refine continuous_pi fun e ↦ ?_
  unfold reflLinkConfig0
  split_ifs
  · exact (continuous_apply (reflLinkPerm0 e)).inv
  · exact continuous_apply (reflLinkPerm0 e)

section GeneralCompactGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **SPCP1a (`pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D`).**
    `pinnedHolonomyZ4D` is `wilsonPartition4D` times the `ymExpect4D` expectation of the
    reflected-and-positive-half pin weight product. -/
theorem pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β β_pin : ℝ) (g : G) :
    pinnedHolonomyZ4D G s β β_pin N g =
      wilsonPartition4D G s β N *
        ymExpect4D G s β N (fun U ↦
          posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin 1 U) := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  unfold ymExpect4D pinnedHolonomyZ4D twoPinPartition4D
  rw [mul_div_cancel₀ _ hZ.ne']

omit [T2Space G] in
private lemma continuous_integral_linkHaar4D_param
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (F : X → (Link4D N → G) → ℝ) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : X ↦ ∫ U : Link4D N → G, F x U ∂(linkHaar4D G N)) :=
  continuous_integral_compact (linkHaar4D G N) F hF

omit [T2Space G] in
private lemma swap_linkHaar_probHaar_inner
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : G → G → (Link4D N → G) → ℝ)
    (hK : Continuous (fun p : G × G × (Link4D N → G) ↦ K p.1 p.2.1 p.2.2)) :
    (∫ U : Link4D N → G,
        (∫ h : G, (∫ g : G, K h g U ∂(probHaar G)) ∂(probHaar G))
        ∂(linkHaar4D G N)) =
      ∫ h : G, (∫ g : G, (∫ U : Link4D N → G, K h g U ∂(linkHaar4D G N))
        ∂(probHaar G)) ∂(probHaar G) := by
  have : IsProbabilityMeasure (probHaar G) := inferInstance
  have : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  set μUH := (linkHaar4D G N).prod (probHaar G)
  set μ3 := μUH.prod (probHaar G)
  have : IsProbabilityMeasure μUH := inferInstance
  have : IsProbabilityMeasure μ3 := inferInstance
  have hid : Continuous
      (id : (((Link4D N → G) × G) × G) → (((Link4D N → G) × G) × G)) := continuous_id
  have hK_perm : Continuous (fun q : ((Link4D N → G) × G) × G ↦ K q.1.2 q.2 q.1.1) :=
    hK.comp (hid.fst.snd.prodMk (hid.snd.prodMk hid.fst.fst))
  obtain ⟨B3, hB3⟩ := isCompact_univ.exists_bound_of_continuousOn hK_perm.continuousOn
  have hK_int3 : Integrable (fun q : ((Link4D N → G) × G) × G ↦ K q.1.2 q.2 q.1.1) μ3 :=
    Integrable.of_bound hK_perm.aestronglyMeasurable B3
      (Eventually.of_forall fun q ↦ hB3 q (Set.mem_univ q))
  have hint_Uh : Integrable
      (Function.uncurry fun (U : Link4D N → G) (h : G) ↦ ∫ g : G, K h g U ∂(probHaar G))
      μUH := hK_int3.integral_prod_left
  rw [MeasureTheory.integral_integral_swap hint_Uh]
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  have hid2 : Continuous (id : ((Link4D N → G) × G) → ((Link4D N → G) × G)) := continuous_id
  have hc2 : Continuous (Function.uncurry fun (U : Link4D N → G) (g : G) ↦ K h g U) :=
    hK.comp (continuous_const.prodMk (hid2.snd.prodMk hid2.fst))
  obtain ⟨B2, hB2⟩ := isCompact_univ.exists_bound_of_continuousOn hc2.continuousOn
  have hint_Ug : Integrable (Function.uncurry fun (U : Link4D N → G) (g : G) ↦ K h g U)
      ((linkHaar4D G N).prod (probHaar G)) :=
    Integrable.of_bound hc2.aestronglyMeasurable B2
      (Eventually.of_forall fun p ↦ hB2 p (Set.mem_univ p))
  exact MeasureTheory.integral_integral_swap hint_Ug

omit [T2Space G] in
private lemma continuous_pinnedHolonomyZ4D_local
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β β_pin : ℝ) :
    Continuous (pinnedHolonomyZ4D G s β β_pin N) :=
  continuous_integral_linkHaar4D_param G
    (fun g U ↦ wilsonBoltzmann4D s β U *
      (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin 1 U))
    (((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul
      (((continuous_posHalfPinWeight_joint G hs β_pin).comp
        (continuous_fst.prodMk ((continuous_reflLinkConfig0_local G).comp continuous_snd))).mul
        ((continuous_posHalfPinWeight_local hs β_pin 1).comp continuous_snd)))

private lemma double_haar_twoPinPartition_nonneg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β β_pin : ℝ) {φ : G → ℝ} (hφ : Continuous φ) :
    0 ≤ ∫ h : G, (∫ g : G,
      twoPinPartition4D G s β β_pin N g h * (φ h * φ g) ∂(probHaar G)) ∂(probHaar G) := by
  have hn : 0 < n := by omega
  have : Fact (1 < N 0) := ⟨by omega⟩
  have : IsProbabilityMeasure (probHaar G) := inferInstance
  have : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  let Φ : (Link4D N → G) → ℝ := fun U ↦
    ∫ g : G, posHalfPinWeight s β_pin g U * φ g ∂(probHaar G)
  have hΦ_joint : Continuous (Function.uncurry fun (U : Link4D N → G) (g : G) ↦
      posHalfPinWeight s β_pin g U * φ g) :=
    ((continuous_posHalfPinWeight_joint G hs β_pin).comp
      (continuous_snd.prodMk continuous_fst)).mul (hφ.comp continuous_snd)
  have hΦ_cont : Continuous Φ :=
    continuous_integral_compact (probHaar G)
      (fun U g ↦ posHalfPinWeight s β_pin g U * φ g) hΦ_joint
  have hΦ_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Φ U = Φ V := by
    intro U V hUV
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have heq : posHalfPinWeight s β_pin g U = posHalfPinWeight s β_pin g V := by
      unfold posHalfPinWeight
      congr 2
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x 0 = 1 := ((Finset.mem_filter.mp hx).2).1
      have hnot : ¬ isNegHalfLink n ((x, 1) : Link4D N) := by
        unfold isNegHalfLink
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, hx0, ZMod.val_one]
        omega
      rw [hUV (x, 1) hnot]
    rw [heq]
  have hRP := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hΦ_cont hΦ_supp
  have hZ := wilsonPartition4D_pos G hs β N
  have hint_nn : 0 ≤ ∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (Φ (reflLinkConfig0 U) * Φ U) ∂(linkHaar4D G N) := by
    have h := mul_nonneg hRP hZ.le
    unfold ymExpect4D at h
    rwa [div_mul_cancel₀ _ hZ.ne'] at h
  have hrefl := continuous_reflLinkConfig0_local G (N := N)
  -- Fubini step 1: pull `h` out, then `g` out.
  let K3 : G → G → (Link4D N → G) → ℝ := fun h g U ↦
    wilsonBoltzmann4D s β U *
      (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin h U) *
      (φ h * φ g)
  have hK3_cont : Continuous (fun p : G × G × (Link4D N → G) ↦ K3 p.1 p.2.1 p.2.2) := by
    have cW : Continuous (fun p : G × G × (Link4D N → G) ↦ wilsonBoltzmann4D s β p.2.2) :=
      (continuous_wilsonBoltzmann4D G hs β).comp (continuous_snd.comp continuous_snd)
    have cP1 : Continuous (fun p : G × G × (Link4D N → G) ↦
        posHalfPinWeight s β_pin p.2.1 (reflLinkConfig0 p.2.2)) :=
      (continuous_posHalfPinWeight_joint G hs β_pin).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (hrefl.comp (continuous_snd.comp continuous_snd)))
    have cP2 : Continuous (fun p : G × G × (Link4D N → G) ↦
        posHalfPinWeight s β_pin p.1 p.2.2) :=
      (continuous_posHalfPinWeight_joint G hs β_pin).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have cPhi : Continuous (fun p : G × G × (Link4D N → G) ↦ φ p.1 * φ p.2.1) :=
      (hφ.comp continuous_fst).mul (hφ.comp (continuous_fst.comp continuous_snd))
    exact (cW.mul (cP1.mul cP2)).mul cPhi
  have hpt_U : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (Φ (reflLinkConfig0 U) * Φ U) =
        ∫ h : G, (∫ g : G, K3 h g U ∂(probHaar G)) ∂(probHaar G) := by
    intro U
    dsimp only [Φ, K3]
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
    have hswap : (∫ g : G, wilsonBoltzmann4D s β U *
          ((posHalfPinWeight s β_pin g (reflLinkConfig0 U) * φ g) *
            ∫ h : G, posHalfPinWeight s β_pin h U * φ h ∂(probHaar G)) ∂(probHaar G)) =
        ∫ g : G, (∫ h : G, wilsonBoltzmann4D s β U *
          (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin h U) *
          (φ h * φ g) ∂(probHaar G)) ∂(probHaar G) := by
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      dsimp only
      have hpull : wilsonBoltzmann4D s β U *
            ((posHalfPinWeight s β_pin g (reflLinkConfig0 U) * φ g) *
              ∫ h : G, posHalfPinWeight s β_pin h U * φ h ∂(probHaar G)) =
          (wilsonBoltzmann4D s β U *
            (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * φ g)) *
            ∫ h : G, posHalfPinWeight s β_pin h U * φ h ∂(probHaar G) := by ring
      rw [hpull, ← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun h ↦ by ring)
    rw [hswap]
    have hint_gh : Integrable (Function.uncurry fun g h : G ↦
        wilsonBoltzmann4D s β U *
          (posHalfPinWeight s β_pin g (reflLinkConfig0 U) * posHalfPinWeight s β_pin h U) *
          (φ h * φ g)) ((probHaar G).prod (probHaar G)) := by
      have hc : Continuous (Function.uncurry fun g h : G ↦ K3 h g U) :=
        hK3_cont.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact MeasureTheory.integral_integral_swap hint_gh
  simp_rw [hpt_U] at hint_nn
  rw [swap_linkHaar_probHaar_inner G K3 hK3_cont] at hint_nn
  have hinner_eq : ∀ h g : G,
      (∫ U : Link4D N → G, K3 h g U ∂(linkHaar4D G N)) =
        twoPinPartition4D G s β β_pin N g h * (φ h * φ g) := fun h g ↦ by
    dsimp only [K3]
    rw [MeasureTheory.integral_mul_const]
    rfl
  simp_rw [hinner_eq] at hint_nn
  exact hint_nn

/-- **SPCP1b (`pinnedCharWeight_nonneg` — Reading Log `50.3(b) -> 50.3(d)`).**
    For ANY compact topological group `G`, any 4D torus `N` with `N 0 = 2 * n` (`2 ≤ n`) and
    `2 ≤ N 1`, and ANY continuous unitary representation `R : ContUnitaryRep G d`,
    the Haar inner product of `pinnedHolonomyZ4D` with `(R.char g).re` is non-negative. -/
theorem pinnedCharWeight_nonneg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β β_pin : ℝ) {d : ℕ} (R : ContUnitaryRep G d) :
    0 ≤ ∫ g : G, pinnedHolonomyZ4D G s β β_pin N g * (R.char g).re ∂(probHaar G) := by
  have : IsProbabilityMeasure (probHaar G) := inferInstance
  have hZ_cont : Continuous (pinnedHolonomyZ4D G s β β_pin N) :=
    continuous_pinnedHolonomyZ4D_local G hs β β_pin
  let F : G → ℝ := fun u ↦ pinnedHolonomyZ4D G s β β_pin N u * (R.char u).re
  have hF_cont : Continuous F :=
    hZ_cont.mul (Complex.continuous_re.comp R.continuous_char)
  have hshift : ∀ h : G, (∫ g : G, F (h⁻¹ * g) ∂(probHaar G)) = ∫ u : G, F u ∂(probHaar G) := by
    intro h
    have hmap := probHaar_mul_left G h⁻¹
    have hsm : AEStronglyMeasurable F (Measure.map (fun g : G ↦ h⁻¹ * g) (probHaar G)) := by
      rw [hmap]
      exact hF_cont.aestronglyMeasurable
    have hm := MeasureTheory.integral_map (measurable_const_mul h⁻¹).aemeasurable hsm
    rw [hmap] at hm
    exact hm.symm
  have hdouble : (∫ u : G, F u ∂(probHaar G)) =
      ∫ h : G, (∫ g : G, F (h⁻¹ * g) ∂(probHaar G)) ∂(probHaar G) := by
    simp_rw [hshift]
    simp
  rw [hdouble]
  have htr_re : ∀ h g : G, (R.char (h⁻¹ * g)).re =
      ∑ a : Fin d, ∑ b : Fin d,
        ((R.ρ h b a).re * (R.ρ g b a).re + (R.ρ h b a).im * (R.ρ g b a).im) := by
    intro h g
    unfold ContUnitaryRep.char
    rw [R.ρ_mul, R.ρ_inv]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  have hF_expand : ∀ h g : G, F (h⁻¹ * g) =
      ∑ a : Fin d, ∑ b : Fin d,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)) := by
    intro h g
    dsimp only [F]
    rw [← twoPinPartition4D_eq_pinnedHolonomyZ4D_mul_inv G hN1 hs hs_conj β β_pin g h,
      htr_re h g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hF_expand]
  have hZ2_cont : Continuous (Function.uncurry (twoPinPartition4D G s β β_pin N)) := by
    refine continuous_integral_compact (linkHaar4D G N)
      (fun (p : G × G) (U : Link4D N → G) ↦ wilsonBoltzmann4D s β U *
        (posHalfPinWeight s β_pin p.1 (reflLinkConfig0 U) * posHalfPinWeight s β_pin p.2 U)) ?_
    exact ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd).mul
      (((continuous_posHalfPinWeight_joint G hs β_pin).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_reflLinkConfig0_local G).comp continuous_snd))).mul
        ((continuous_posHalfPinWeight_joint G hs β_pin).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hterm_int_g : ∀ (h : G) (a b : Fin d),
      Integrable (fun g : G ↦
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
        (probHaar G) := by
    intro h a b
    have hc1 : Continuous (fun g : G ↦ twoPinPartition4D G s β β_pin N g h) :=
      hZ2_cont.comp (continuous_id.prodMk continuous_const)
    have hc : Continuous (fun g : G ↦
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)) :=
      (hc1.mul (continuous_const.mul (Complex.continuous_re.comp (R.ρ_cont b a)))).add
        (hc1.mul (continuous_const.mul (Complex.continuous_im.comp (R.ρ_cont b a))))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_g : ∀ h : G,
      (∫ g : G, (∑ a : Fin d, ∑ b : Fin d,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)))
        ∂(probHaar G)) =
      ∑ a : Fin d, ∑ b : Fin d, ∫ g : G,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
        ∂(probHaar G) := by
    intro h
    rw [integral_finsetSum Finset.univ (fun a _ ↦
      integrable_finsetSum Finset.univ (fun b _ ↦ hterm_int_g h a b))]
    exact Finset.sum_congr rfl fun a _ ↦
      integral_finsetSum Finset.univ (fun b _ ↦ hterm_int_g h a b)
  simp_rw [hsum_g]
  have hterm_int_h : ∀ a b : Fin d,
      Integrable (fun h : G ↦ ∫ g : G,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
        ∂(probHaar G)) (probHaar G) := by
    intro a b
    have hc : Continuous (fun h : G ↦ ∫ g : G,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
        ∂(probHaar G)) := by
      refine continuous_integral_compact (probHaar G)
        (fun h g ↦ twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)) ?_
      have hcZ : Continuous (fun p : G × G ↦ twoPinPartition4D G s β β_pin N p.2 p.1) :=
        hZ2_cont.comp (continuous_snd.prodMk continuous_fst)
      exact (hcZ.mul (((Complex.continuous_re.comp (R.ρ_cont b a)).comp continuous_fst).mul
          ((Complex.continuous_re.comp (R.ρ_cont b a)).comp continuous_snd))).add
        (hcZ.mul (((Complex.continuous_im.comp (R.ρ_cont b a)).comp continuous_fst).mul
          ((Complex.continuous_im.comp (R.ρ_cont b a)).comp continuous_snd)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ (fun a _ ↦
    integrable_finsetSum Finset.univ (fun b _ ↦ hterm_int_h a b))]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun b _ ↦ hterm_int_h a b)]
  refine Finset.sum_nonneg fun b _ ↦ ?_
  have hsplit : (∫ h : G, (∫ g : G,
        (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
        ∂(probHaar G)) ∂(probHaar G)) =
      (∫ h : G, (∫ g : G, twoPinPartition4D G s β β_pin N g h *
        ((R.ρ h b a).re * (R.ρ g b a).re) ∂(probHaar G)) ∂(probHaar G)) +
      (∫ h : G, (∫ g : G, twoPinPartition4D G s β β_pin N g h *
        ((R.ρ h b a).im * (R.ρ g b a).im) ∂(probHaar G)) ∂(probHaar G)) := by
    have hi_re : ∀ h : G, Integrable (fun g : G ↦
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re)) (probHaar G) :=
      fun h ↦ ((hZ2_cont.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul (Complex.continuous_re.comp (R.ρ_cont b a))))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_im : ∀ h : G, Integrable (fun g : G ↦
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)) (probHaar G) :=
      fun h ↦ ((hZ2_cont.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul (Complex.continuous_im.comp (R.ρ_cont b a))))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_add : ∀ h : G,
        (∫ g : G, (twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) +
          twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im))
          ∂(probHaar G)) =
        (∫ g : G, twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re)
          ∂(probHaar G)) +
        (∫ g : G, twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im)
          ∂(probHaar G)) :=
      fun h ↦ MeasureTheory.integral_add (hi_re h) (hi_im h)
    simp_rw [hpt_add]
    have hH_re : Integrable (fun h : G ↦ ∫ g : G,
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).re * (R.ρ g b a).re) ∂(probHaar G))
        (probHaar G) := by
      refine (continuous_integral_compact (probHaar G) _ ?_).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      exact (hZ2_cont.comp (continuous_snd.prodMk continuous_fst)).mul
        (((Complex.continuous_re.comp (R.ρ_cont b a)).comp continuous_fst).mul
          ((Complex.continuous_re.comp (R.ρ_cont b a)).comp continuous_snd))
    have hH_im : Integrable (fun h : G ↦ ∫ g : G,
        twoPinPartition4D G s β β_pin N g h * ((R.ρ h b a).im * (R.ρ g b a).im) ∂(probHaar G))
        (probHaar G) := by
      refine (continuous_integral_compact (probHaar G) _ ?_).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      exact (hZ2_cont.comp (continuous_snd.prodMk continuous_fst)).mul
        (((Complex.continuous_im.comp (R.ρ_cont b a)).comp continuous_fst).mul
          ((Complex.continuous_im.comp (R.ρ_cont b a)).comp continuous_snd))
    exact MeasureTheory.integral_add hH_re hH_im
  rw [hsplit]
  exact add_nonneg
    (double_haar_twoPinPartition_nonneg G hN0 h2n hs hs_conj hs_inv β β_pin
      (Complex.continuous_re.comp (R.ρ_cont b a)))
    (double_haar_twoPinPartition_nonneg G hN0 h2n hs hs_conj hs_inv β β_pin
      (Complex.continuous_im.comp (R.ρ_cont b a)))

end GeneralCompactGroup

/-! ## Part 2: Kernel `SU2Group` Spin Representations, Weyl Formula & `PVS2` Truncation Bridge -/

/-- Spin-`m/2` irreducible unitary representation transported onto the kernel's `SU2Group`. -/
def su2KernelSpinRep (m : ℕ) : ContUnitaryRep SU2Group (m + 1) where
  ρ g := (Aperanton.PeterWeylSU2.su2SpinRep m).ρ ⟨g.1, g.2⟩
  ρ_one := (Aperanton.PeterWeylSU2.su2SpinRep m).ρ_one
  ρ_mul g h := (Aperanton.PeterWeylSU2.su2SpinRep m).ρ_mul ⟨g.1, g.2⟩ ⟨h.1, h.2⟩
  ρ_unitary g := (Aperanton.PeterWeylSU2.su2SpinRep m).ρ_unitary ⟨g.1, g.2⟩
  ρ_cont i j := ((Aperanton.PeterWeylSU2.su2SpinRep m).ρ_cont i j).comp
    (Continuous.subtype_mk continuous_subtype_val _)

lemma su2KernelSpinRep_char_re_eq_chebyshev (m : ℕ) (g : SU2Group) :
    ((su2KernelSpinRep m).char g).re =
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (charPlaq SU2Group su2FundRep g) := by
  let g' : Aperanton.PeterWeylSU2.SU2Group := ⟨g.1, g.2⟩
  have h1 : (su2KernelSpinRep m).char g = (Aperanton.PeterWeylSU2.su2SpinRep m).char g' := rfl
  have h2 : charPlaq SU2Group su2FundRep g = (Aperanton.PeterWeylSU2.su2Mat g').trace.re := rfl
  obtain ⟨_, _, htr, _⟩ := Aperanton.PeterWeylSU2.su2_exists_conj_diag g'
  rw [h1, h2, htr, Complex.ofReal_re, Aperanton.PeterWeylSU2.su2SpinRep_char_eq_chebyshev m g',
    Complex.ofReal_re]

/-- `SU(2)` Peter-Weyl spin-`m/2` character weight of `pinnedHolonomyZ4D`. -/
def su2PinnedSpinWeight (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (m : ℕ) : ℝ :=
  ∫ g : SU2Group,
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g *
      ((su2KernelSpinRep m).char g).re ∂(probHaar SU2Group)

/-- **SPCP1c (`su2PinnedSpinWeight_nonneg`).**
    Every `SU(2)` spin-`m/2` character weight of `pinnedHolonomyZ4D` is non-negative (`w_m ≥ 0`). -/
theorem su2PinnedSpinWeight_nonneg
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) (m : ℕ) :
    0 ≤ su2PinnedSpinWeight β β_pin N m :=
  pinnedCharWeight_nonneg SU2Group hN0 h2n hN1
    (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep)
    β β_pin (su2KernelSpinRep m)

/-- **SPCP1d (`su2_truncSpinDist_stiffness_sharp` — Bridge to `PVS2`).**
    On any finite truncation `M_max` with positive total dimension-weighted character mass
    `0 < ∑ m : Fin M_max, ((m.1 + 1 : ℕ) : ℝ) * su2PinnedSpinWeight β β_pin N m.1`, the
    normalized `SU(2)` spin distribution `p` satisfies `0 ≤ p m`, `∑ m, p m = 1`, and `PVS2`'s
    sharp Casimir stiffness bound `1 - centerTwistCharRatio p ≤ 2 * casimirStiffness p -
    (16 / 3) * posIntWeight p ≤ 2 * casimirStiffness p`. -/
theorem su2_truncSpinDist_stiffness_sharp
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {M_max : ℕ}
    (hpos : 0 < ∑ m : Fin M_max, ((m.1 + 1 : ℕ) : ℝ) * su2PinnedSpinWeight β β_pin N m.1) :
    let Z_M := ∑ m : Fin M_max, ((m.1 + 1 : ℕ) : ℝ) * su2PinnedSpinWeight β β_pin N m.1
    let p : Fin M_max → ℝ := fun m ↦
      (((m.1 + 1 : ℕ) : ℝ) * su2PinnedSpinWeight β β_pin N m.1) / Z_M
    (∀ m : Fin M_max, 0 ≤ p m) ∧
    (∑ m : Fin M_max, p m = 1) ∧
    1 - centerTwistCharRatio p = 2 * halfIntWeight p ∧
    1 - centerTwistCharRatio p ≤ 2 * casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p ∧
    2 * casimirStiffness p - (16 / 3 : ℝ) * posIntWeight p ≤ 2 * casimirStiffness p := by
  intro Z_M p
  have hp_nn : ∀ m : Fin M_max, 0 ≤ p m := fun m ↦
    div_nonneg (mul_nonneg (by positivity)
      (su2PinnedSpinWeight_nonneg hN0 h2n hN1 β β_pin m.1)) hpos.le
  have hp_sum : ∑ m : Fin M_max, p m = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hpos.ne'
  have hpvs := su2_spin_stiffness_sharp_52_2_and_so3_foil.1 p hp_nn hp_sum
  exact ⟨hp_nn, hp_sum, hpvs.1, hpvs.2.2.1, hpvs.2.2.2⟩

/-! ## Part 3: Elementary Taylor, Sine-Chord & Fejér Approximate-Identity Lemmas -/

section TrigAndFejer

private lemma sin_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x ∧
    1 - Real.cos x ≤ x ^ 2 / 2 ∧
    x - x ^ 3 / 6 ≤ Real.sin x ∧
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g₀ : ℝ → ℝ := fun u ↦ u - Real.sin u
  have hc0 : Continuous g₀ := continuous_id.sub Real.continuous_sin
  have hd0 : ∀ t : ℝ, HasDerivAt g₀ (1 - Real.cos t) t :=
    fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
  have hm0 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hc0.continuousOn
    (fun t _ ↦ (hd0 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ by rw [(hd0 t).deriv]; linarith [Real.cos_le_one t])
  have hall1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht ↦ by
    have h := hm0 (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g₀] at h
    rw [Real.sin_zero] at h
    linarith
  let g₁ : ℝ → ℝ := fun u ↦ Real.cos u - (1 - u ^ 2 / 2)
  have hc1 : Continuous g₁ :=
    Real.continuous_cos.sub (continuous_const.sub ((continuous_id.pow 2).div_const 2))
  have hd1 : ∀ t : ℝ, HasDerivAt g₁ (t - Real.sin t) t := fun t ↦ by
    have h := (Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2))
    exact h.congr_deriv (by dsimp only [id]; ring)
  have hm1 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hc1.continuousOn
    (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd1 t).deriv]; linarith [hall1 t (interior_subset ht)])
  have hall2 : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 := fun t ht ↦ by
    have h := hm1 (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g₁] at h
    rw [Real.cos_zero] at h
    linarith
  let g₂ : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 3 / 6)
  have hc2 : Continuous g₂ :=
    Real.continuous_sin.sub (continuous_id.sub ((continuous_id.pow 3).div_const 6))
  have hd2 : ∀ t : ℝ, HasDerivAt g₂ (Real.cos t - (1 - t ^ 2 / 2)) t := fun t ↦ by
    have h := (Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6))
    exact h.congr_deriv (by dsimp only [id]; ring)
  have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hc2.continuousOn
    (fun t _ ↦ (hd2 t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd2 t).deriv]; linarith [hall2 t (interior_subset ht)])
  have hall3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦ by
    have h := hm2 (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g₂] at h
    rw [Real.sin_zero] at h
    linarith
  let g₃ : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u
  have hc3 : Continuous g₃ :=
    ((continuous_const.sub ((continuous_id.pow 2).div_const 2)).add
      ((continuous_id.pow 4).div_const 24)).sub Real.continuous_cos
  have hd3 : ∀ t : ℝ, HasDerivAt g₃ (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 4).div_const 24)).sub (Real.hasDerivAt_cos t)
    exact h.congr_deriv (by dsimp only [id]; ring)
  have hm3 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hc3.continuousOn
    (fun t _ ↦ (hd3 t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd3 t).deriv]; linarith [hall3 t (interior_subset ht)])
  have hall4 : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t := fun t ht ↦ by
    have h := hm3 (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g₃] at h
    rw [Real.cos_zero] at h
    linarith
  let g₄ : ℝ → ℝ := fun u ↦ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u
  have hc4 : Continuous g₄ :=
    ((continuous_id.sub ((continuous_id.pow 3).div_const 6)).add
      ((continuous_id.pow 5).div_const 120)).sub Real.continuous_sin
  have hd4 : ∀ t : ℝ, HasDerivAt g₄ ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦ by
    have h := (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 6)).add
      (((hasDerivAt_id t).pow 5).div_const 120)).sub (Real.hasDerivAt_sin t)
    exact h.congr_deriv (by dsimp only [id]; ring)
  have hm4 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hc4.continuousOn
    (fun t _ ↦ (hd4 t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd4 t).deriv]; linarith [hall4 t (interior_subset ht)])
  have h5 : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
    have h := hm4 (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only [g₄] at h
    rw [Real.sin_zero] at h
    linarith
  exact ⟨hall1 x hx, hall2 x hx, hall3 x hx, hall4 x hx, h5⟩

private lemma abs_sin_nat_mul_le {h : ℝ} (hh0 : 0 ≤ h) (hhpi : h ≤ Real.pi) (k : ℕ) :
    |Real.sin ((k : ℝ) * h)| ≤ (k : ℝ) * Real.sin h := by
  have hsin_nn : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh0 hhpi
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : (((k + 1 : ℕ) : ℝ) * h) = (k : ℝ) * h + h := by push_cast; ring
    rw [hadd, Real.sin_add]
    calc |Real.sin ((k : ℝ) * h) * Real.cos h + Real.cos ((k : ℝ) * h) * Real.sin h|
        ≤ |Real.sin ((k : ℝ) * h) * Real.cos h| + |Real.cos ((k : ℝ) * h) * Real.sin h| :=
          abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * h)| * |Real.cos h| + |Real.cos ((k : ℝ) * h)| * Real.sin h := by
          rw [abs_mul, abs_mul, abs_of_nonneg hsin_nn]
      _ ≤ ((k : ℝ) * Real.sin h) * 1 + 1 * Real.sin h := by
          have hc1 : |Real.cos h| ≤ 1 := Real.abs_cos_le_one h
          have hc2 : |Real.cos ((k : ℝ) * h)| ≤ 1 := Real.abs_cos_le_one _
          exact add_le_add
            (mul_le_mul ih hc1 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg k) hsin_nn))
            (mul_le_mul_of_nonneg_right hc2 hsin_nn)
      _ = ((k + 1 : ℕ) : ℝ) * Real.sin h := by push_cast; ring

/-- Key uniform chord inequality across ALL `SU(2)` spins `m ∈ ℕ` and `h ∈ (0, 1/2]`:
    `(1 - cos h) * (m + 1) * (1 - (-1)^m) * sin h ≤ 2 * ((m + 1) * sin h - sin((m + 1) * h))`. -/
private lemma su2_mode_chord_ineq (m : ℕ) {h : ℝ} (hh0 : 0 < h) (hh_half : h ≤ 1 / 2) :
    (1 - Real.cos h) * ((m + 1 : ℕ) : ℝ) * (if Odd m then (2 : ℝ) else 0) * Real.sin h ≤
      2 * (((m + 1 : ℕ) : ℝ) * Real.sin h - Real.sin (((m + 1 : ℕ) : ℝ) * h)) := by
  have hpi : h ≤ Real.pi := by linarith [Real.pi_gt_three]
  by_cases hodd : Odd m
  · simp only [hodd, ↓reduceIte]
    obtain ⟨j, hj⟩ := hodd
    rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
    · have hm1 : m = 1 := by omega
      subst hm1
      have h2 : (((1 + 1 : ℕ) : ℝ) * h) = 2 * h := by norm_num
      rw [h2, Real.sin_two_mul]
      push_cast
      exact le_of_eq (by ring)
    · -- Odd `m > 1` means `m ≥ 3`, so `k = m + 1 ≥ 4`.
      set k : ℕ := m + 1
      have hk4 : 4 ≤ k := by omega
      suffices hkey : Real.sin ((k : ℝ) * h) ≤ (k : ℝ) * Real.sin h * Real.cos h by
        linarith
      have h2sin_cos : (k : ℝ) * Real.sin h * Real.cos h = ((k : ℝ) / 2) * Real.sin (2 * h) := by
        rw [Real.sin_two_mul]
        ring
      rw [h2sin_cos]
      have h2h_lo := (sin_taylor_bounds (by linarith : 0 ≤ 2 * h)).2.2.1
      have hrhs_lo : (k : ℝ) * h * (1 - (2 / 3 : ℝ) * h ^ 2) ≤
          ((k : ℝ) / 2) * Real.sin (2 * h) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
        have hstep := mul_le_mul_of_nonneg_left h2h_lo hk0
        linarith [show ((k : ℝ) / 2) * (2 * h - (2 * h) ^ 3 / 6) =
          (k : ℝ) * h * (1 - (2 / 3 : ℝ) * h ^ 2) by ring]
      by_cases hkh2 : 2 < (k : ℝ) * h
      · have hfac : (5 / 6 : ℝ) ≤ 1 - (2 / 3 : ℝ) * h ^ 2 := by nlinarith
        have hgt1 : (1 : ℝ) < (k : ℝ) * h * (1 - (2 / 3 : ℝ) * h ^ 2) := by
          have hkh_pos : 0 < (k : ℝ) * h := by linarith
          nlinarith
        exact (Real.sin_le_one _).trans (hgt1.le.trans hrhs_lo)
      · have hkh2' : (k : ℝ) * h ≤ 2 := le_of_not_gt hkh2
        set θ : ℝ := (k : ℝ) * h
        have hθ0 : 0 ≤ θ := mul_nonneg (Nat.cast_nonneg k) hh0.le
        have hsin_hi := (sin_taylor_bounds hθ0).2.2.2.2
        have hθ5 : θ ^ 5 / 120 ≤ θ ^ 3 / 30 := by
          have hθ2 : θ ^ 2 ≤ 4 := by nlinarith [hkh2']
          have hθ3 : 0 ≤ θ ^ 3 := pow_nonneg hθ0 3
          have heq : θ ^ 5 = θ ^ 3 * θ ^ 2 := by ring
          rw [heq]
          nlinarith
        have hθ_hi : Real.sin θ ≤ θ * (1 - (2 / 15 : ℝ) * θ ^ 2) := by linarith
        have hk4R : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        have hθ_ge : 4 * h ≤ θ := mul_le_mul_of_nonneg_right hk4R hh0.le
        have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
        have hθ2_ge : 16 * h ^ 2 ≤ θ ^ 2 := by nlinarith
        have hcmp : θ * (1 - (2 / 15 : ℝ) * θ ^ 2) ≤
            (k : ℝ) * h * (1 - (2 / 3 : ℝ) * h ^ 2) := by
          change θ * (1 - (2 / 15 : ℝ) * θ ^ 2) ≤ θ * (1 - (2 / 3 : ℝ) * h ^ 2)
          exact mul_le_mul_of_nonneg_left (by linarith) hθ0
        exact hθ_hi.trans (hcmp.trans hrhs_lo)
  · simp only [hodd, ↓reduceIte, mul_zero, zero_mul]
    have habs := abs_sin_nat_mul_le hh0.le hpi (m + 1)
    linarith [le_abs_self (Real.sin (((m + 1 : ℕ) : ℝ) * h))]

/-- Unnormalized Fejér sum `M + 2 * ∑_{n ∈ Ico 1 M} (M - n) * cos(n * u)`. -/
private def fejerRaw (M : ℕ) (u : ℝ) : ℝ :=
  (M : ℝ) + 2 * ∑ n ∈ Finset.Ico 1 M, ((M - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * u)

/-- Normalized Fejér kernel `K_M(u) = fejerRaw M u / (2 * π * M)` on `[-π, π]`. -/
private def fejerKer (M : ℕ) (u : ℝ) : ℝ :=
  fejerRaw M u / (2 * Real.pi * (M : ℝ))

private lemma fejerRaw_eq_sum_sq : ∀ (M : ℕ) (u : ℝ),
    fejerRaw M u =
      (∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * u)) ^ 2 +
        (∑ j ∈ Finset.range M, Real.sin ((j : ℝ) * u)) ^ 2
  | 0, u => by simp [fejerRaw]
  | M + 1, u => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := fejerRaw_eq_sum_sq M u
    set C_M := ∑ j ∈ Finset.range M, Real.cos ((j : ℝ) * u)
    set S_M := ∑ j ∈ Finset.range M, Real.sin ((j : ℝ) * u)
    have hsq : (C_M + Real.cos ((M : ℝ) * u)) ^ 2 + (S_M + Real.sin ((M : ℝ) * u)) ^ 2 =
        (C_M ^ 2 + S_M ^ 2) + 1 +
          2 * (C_M * Real.cos ((M : ℝ) * u) + S_M * Real.sin ((M : ℝ) * u)) := by
      linear_combination Real.cos_sq_add_sin_sq ((M : ℝ) * u)
    rw [hsq, ← ih]
    have hcross : C_M * Real.cos ((M : ℝ) * u) + S_M * Real.sin ((M : ℝ) * u) =
        ∑ j ∈ Finset.range M, Real.cos (((M - j : ℕ) : ℝ) * u) := by
      dsimp only [C_M, S_M]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ≤ M := Nat.le_of_lt (Finset.mem_range.mp hj)
      have hsub : (((M - j : ℕ) : ℝ) * u) = (M : ℝ) * u - (j : ℝ) * u := by
        rw [Nat.cast_sub hjM]; ring
      rw [hsub, Real.cos_sub]
      ring
    -- Reindex `j ∈ range M` via `n = M - j ∈ Ico 1 (M + 1)`.
    have hbij : (∑ j ∈ Finset.range M, Real.cos (((M - j : ℕ) : ℝ) * u)) =
        ∑ n ∈ Finset.Ico 1 (M + 1), Real.cos ((n : ℝ) * u) := by
      refine Finset.sum_bij (fun j _ ↦ M - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjlt := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega
      · intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
        exact ⟨M - n, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hcross, hbij]
    unfold fejerRaw
    by_cases hM0 : M = 0
    · subst hM0
      simp
    · have hsplit : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : M ∉ Finset.Ico 1 M := by simp
      rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
      have hM_sub : M + 1 - M = 1 := by omega
      rw [hM_sub]
      have hsum_add : (∑ x ∈ Finset.Ico 1 M, (((M + 1 - x : ℕ) : ℝ) * Real.cos ((x : ℝ) * u))) =
          (∑ x ∈ Finset.Ico 1 M, (((M - x : ℕ) : ℝ) * Real.cos ((x : ℝ) * u))) +
            ∑ x ∈ Finset.Ico 1 M, Real.cos ((x : ℝ) * u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxlt := (Finset.mem_Ico.mp hx).2
        have hsub1 : ((M + 1 - x : ℕ) : ℝ) = ((M - x : ℕ) : ℝ) + 1 := by
          have h : M + 1 - x = (M - x) + 1 := by omega
          rw [h, Nat.cast_add, Nat.cast_one]
        rw [hsub1]
        ring
      rw [hsum_add]
      push_cast
      ring

private lemma mul_one_sub_cos_fejerRaw : ∀ (M : ℕ) (u : ℝ),
    (1 - Real.cos u) * fejerRaw M u = 1 - Real.cos ((M : ℝ) * u)
  | 0, u => by simp [fejerRaw]
  | M + 1, u => by
    -- Telescoping trigonometric identity via `C_M = ∑ cos(j u)`, `S_M = ∑ sin(j u)`:
    -- `(1 - cos u) C_M + sin u S_M = 1 - cos(Mu)` and `(1 - cos u) S_M - sin u C_M = -sin(Mu)`:
    have hlin : ∀ K : ℕ,
        ((1 - Real.cos u) * (∑ j ∈ Finset.range K, Real.cos ((j : ℝ) * u)) +
            Real.sin u * (∑ j ∈ Finset.range K, Real.sin ((j : ℝ) * u)) =
          1 - Real.cos ((K : ℝ) * u)) ∧
        ((1 - Real.cos u) * (∑ j ∈ Finset.range K, Real.sin ((j : ℝ) * u)) -
            Real.sin u * (∑ j ∈ Finset.range K, Real.cos ((j : ℝ) * u)) =
          -Real.sin ((K : ℝ) * u)) := by
      intro K
      induction K with
      | zero => simp
      | succ K ihK =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hadd_c : Real.cos (((K + 1 : ℕ) : ℝ) * u) =
            Real.cos ((K : ℝ) * u) * Real.cos u - Real.sin ((K : ℝ) * u) * Real.sin u := by
          have h : (((K + 1 : ℕ) : ℝ) * u) = (K : ℝ) * u + u := by push_cast; ring
          rw [h, Real.cos_add]
        have hadd_s : Real.sin (((K + 1 : ℕ) : ℝ) * u) =
            Real.sin ((K : ℝ) * u) * Real.cos u + Real.cos ((K : ℝ) * u) * Real.sin u := by
          have h : (((K + 1 : ℕ) : ℝ) * u) = (K : ℝ) * u + u := by push_cast; ring
          rw [h, Real.sin_add]
        rw [hadd_c, hadd_s]
        constructor
        · linear_combination ihK.1
        · linear_combination ihK.2
    obtain ⟨h1, h2⟩ := hlin (M + 1)
    rw [fejerRaw_eq_sum_sq (M + 1) u]
    set C := ∑ j ∈ Finset.range (M + 1), Real.cos ((j : ℝ) * u)
    set S := ∑ j ∈ Finset.range (M + 1), Real.sin ((j : ℝ) * u)
    have hsq_id : ((1 - Real.cos u) * C + Real.sin u * S) ^ 2 +
        ((1 - Real.cos u) * S - Real.sin u * C) ^ 2 =
        ((1 - Real.cos u) ^ 2 + Real.sin u ^ 2) * (C ^ 2 + S ^ 2) := by ring
    have hlhs : ((1 - Real.cos u) ^ 2 + Real.sin u ^ 2) = 2 * (1 - Real.cos u) := by
      linear_combination Real.cos_sq_add_sin_sq u
    have hrhs : (1 - Real.cos (((M + 1 : ℕ) : ℝ) * u)) ^ 2 +
        (-Real.sin (((M + 1 : ℕ) : ℝ) * u)) ^ 2 =
        2 * (1 - Real.cos (((M + 1 : ℕ) : ℝ) * u)) := by
      linear_combination Real.cos_sq_add_sin_sq (((M + 1 : ℕ) : ℝ) * u)
    rw [h1, h2, hlhs] at hsq_id
    linarith [hsq_id, hrhs]

private lemma fejerKer_nonneg {M : ℕ} (hM : 1 ≤ M) (u : ℝ) : 0 ≤ fejerKer M u := by
  unfold fejerKer
  rw [fejerRaw_eq_sum_sq]
  have hden : 0 < 2 * Real.pi * (M : ℝ) := by
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    positivity
  exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hden.le

private lemma fejerKer_periodic (M : ℕ) : Function.Periodic (fejerKer M) (2 * Real.pi) := by
  intro u
  unfold fejerKer fejerRaw
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have h : (n : ℝ) * (u + 2 * Real.pi) = (n : ℝ) * u + n * (2 * Real.pi) := by ring
  rw [h]
  exact Real.cos_add_nat_mul_two_pi ((n : ℝ) * u) n

private lemma integral_cos_nat_mul_symm {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * u) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ))
      (Real.cos ((n : ℝ) * u)) u := fun u ↦ by
    have h1 := ((hasDerivAt_id u).const_mul (n : ℝ)).sin.div_const (n : ℝ)
    exact h1.congr_deriv (by dsimp only [id]; field_simp [hnR])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hs1 : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
  have hs2 : Real.sin ((n : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, hs1, neg_zero]
  rw [hs1, hs2, zero_div, sub_self]

private lemma integral_fejerKer {M : ℕ} (hM : 1 ≤ M) :
    ∫ u in (-Real.pi)..Real.pi, fejerKer M u = 1 := by
  unfold fejerKer fejerRaw
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hden_ne : 2 * Real.pi * (M : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_div]
  have hi_term : ∀ n ∈ Finset.Ico 1 M,
      IntervalIntegrable (fun u : ℝ ↦ ((M - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * u))
        volume (-Real.pi) Real.pi := fun n _ ↦
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable _ _
  have hi_sum : IntervalIntegrable
      (fun u : ℝ ↦ ∑ n ∈ Finset.Ico 1 M, ((M - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * u))
      volume (-Real.pi) Real.pi :=
    (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      |>.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hi_sum.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hi_term]
  have hsum0 : (∑ n ∈ Finset.Ico 1 M,
      ∫ u in (-Real.pi)..Real.pi, ((M - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * u)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_symm (Finset.mem_Ico.mp hn).1, mul_zero]
  rw [hsum0, mul_zero, add_zero, smul_eq_mul]
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub]
  field_simp [hden_ne]

/-- Pointwise Fejér approximate identity on `[-π, π]` for any continuous `g : ℝ → ℝ`. -/
private lemma tendsto_fejer_conv {g : ℝ → ℝ} (hg : Continuous g) (x₀ : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) u * g (x₀ - u))
      atTop (𝓝 (g x₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hshift_cont : Continuous (fun u : ℝ ↦ g (x₀ - u)) :=
    hg.comp (continuous_const.sub continuous_id)
  have hcont_at : ContinuousAt (fun u : ℝ ↦ g (x₀ - u)) 0 :=
    hshift_cont.continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) hε2
  set δ : ℝ := min δ₀ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos Real.pi_pos)
  have hδ_lt_pi : δ < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  -- Bound `|g(x₀ - u) - g x₀| ≤ B` on `[-π, π]`.
  have hdiff_g_cont : Continuous (fun u : ℝ ↦ g (x₀ - u) - g x₀) :=
    hshift_cont.sub continuous_const
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hdiff_g_cont.continuousOn
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  -- On `[δ, π]` and `[-π, -δ]`, `1 - cos u ≥ 1 - cos δ > 0`.
  have hcos_gap : 0 < 1 - Real.cos δ := by
    have hlt : Real.cos δ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
    rw [Real.cos_zero] at hlt
    linarith
  have htail_ker : ∀ (M : ℕ) {u : ℝ}, δ ≤ |u| → |u| ≤ Real.pi →
      fejerKer (M + 1) u ≤ 1 / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) := by
    intro M u hu_lo hu_hi
    have hcos_le : Real.cos u ≤ Real.cos δ := by
      rw [← Real.cos_abs u]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt_pi.le⟩
        ⟨hδ_pos.le.trans hu_lo, hu_hi⟩ hu_lo
    have h1_sub : 1 - Real.cos δ ≤ 1 - Real.cos u := by linarith
    have hraw_id := mul_one_sub_cos_fejerRaw (M + 1) u
    have hraw_le2 : (1 - Real.cos u) * fejerRaw (M + 1) u ≤ 2 := by
      rw [hraw_id]
      linarith [Real.neg_one_le_cos (((M + 1 : ℕ) : ℝ) * u)]
    have hraw_nn : 0 ≤ fejerRaw (M + 1) u := by
      rw [fejerRaw_eq_sum_sq]; positivity
    have hraw_bd : fejerRaw (M + 1) u ≤ 2 / (1 - Real.cos δ) := by
      rw [le_div_iff₀ hcos_gap]
      calc fejerRaw (M + 1) u * (1 - Real.cos δ)
          ≤ fejerRaw (M + 1) u * (1 - Real.cos u) :=
            mul_le_mul_of_nonneg_left h1_sub hraw_nn
        _ = (1 - Real.cos u) * fejerRaw (M + 1) u := mul_comm _ _
        _ ≤ 2 := hraw_le2
    unfold fejerKer
    have hden_pos : 0 < 2 * Real.pi * ((M + 1 : ℕ) : ℝ) := by positivity
    calc fejerRaw (M + 1) u / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))
        ≤ (2 / (1 - Real.cos δ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hraw_bd hden_pos.le
      _ = 1 / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) := by
          field_simp [Real.pi_pos.ne', hcos_gap.ne']
  -- Choose `N₀` so `2 * B / ((N₀ + 1) * (1 - cos δ)) < ε / 2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 * B) / (ε * (1 - Real.cos δ)))
  refine ⟨N₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq]
  have h1_int := integral_fejerKer (Nat.succ_pos M)
  have hcontK : Continuous (fejerKer (M + 1)) := by
    unfold fejerKer fejerRaw
    exact (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun n _ ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))))
      |>.div_const _
  have hcont_diff : Continuous (fun u : ℝ ↦ fejerKer (M + 1) u * (g (x₀ - u) - g x₀)) :=
    hcontK.mul ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have hdiff_eq : (∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) u * g (x₀ - u)) - g x₀ =
      ∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) u * (g (x₀ - u) - g x₀) := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ fejerKer (M + 1) u * g (x₀ - u))
        volume (-Real.pi) Real.pi :=
      (hcontK.mul (hg.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ fejerKer (M + 1) u * g x₀)
        volume (-Real.pi) Real.pi :=
      (hcontK.mul continuous_const).intervalIntegrable _ _
    have hconst : ∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) u * g x₀ = g x₀ := by
      rw [intervalIntegral.integral_mul_const, h1_int, one_mul]
    conv_lhs => rw [← hconst]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ ↦ (mul_sub _ _ _).symm
  rw [hdiff_eq]
  -- Bound `|∫_{-π}^π| ≤ ∫_{-π}^π |...|` using pointwise two-piece majorant.
  have hpt_maj : ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
      |fejerKer (M + 1) u * (g (x₀ - u) - g x₀)| ≤
        fejerKer (M + 1) u * (ε / 2) +
          B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) := by
    intro u hu
    rw [abs_mul, abs_of_nonneg (fejerKer_nonneg (Nat.succ_pos M) u)]
    have hmaj_nn2 : 0 ≤ B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) :=
      div_nonneg hB_nn (by positivity)
    by_cases huδ : |u| < δ
    · have hlt_δ₀ : dist u 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le huδ (min_le_left _ _)
      have hg_small : |g (x₀ - u) - g x₀| < ε / 2 := by
        have := hδ₀ hlt_δ₀
        rwa [Real.dist_eq, sub_zero] at this
      have h1 := mul_le_mul_of_nonneg_left hg_small.le (fejerKer_nonneg (Nat.succ_pos M) u)
      linarith
    · have huδ' : δ ≤ |u| := le_of_not_gt huδ
      have hmaj_nn1 : 0 ≤ fejerKer (M + 1) u * (ε / 2) :=
        mul_nonneg (fejerKer_nonneg (Nat.succ_pos M) u) hε2.le
      have hu_abs_pi : |u| ≤ Real.pi := abs_le.mpr hu
      have hB_u : |g (x₀ - u) - g x₀| ≤ B := by
        simpa [Real.norm_eq_abs] using hB u hu
      have hk_u := htail_ker M huδ' hu_abs_pi
      have hprod : fejerKer (M + 1) u * |g (x₀ - u) - g x₀| ≤
          (1 / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ))) * B :=
        mul_le_mul hk_u hB_u (abs_nonneg _) (by positivity)
      have heqB : (1 / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ))) * B =
          B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) := one_div_mul_eq_div _ _
      linarith
  have hi_maj1 : IntervalIntegrable (fun u : ℝ ↦ fejerKer (M + 1) u * (ε / 2))
      volume (-Real.pi) Real.pi :=
    (hcontK.mul continuous_const).intervalIntegrable _ _
  have hi_maj2 : IntervalIntegrable
      (fun _ : ℝ ↦ B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)))
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have habs_le : |∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) u * (g (x₀ - u) - g x₀)| ≤
      ∫ u in (-Real.pi)..Real.pi,
        (fejerKer (M + 1) u * (ε / 2) +
          B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont_diff.abs.intervalIntegrable _ _) (hi_maj1.add hi_maj2) hpt_maj
  rw [intervalIntegral.integral_add hi_maj1 hi_maj2,
    intervalIntegral.integral_mul_const, h1_int, one_mul,
    intervalIntegral.integral_const, smul_eq_mul] at habs_le
  have hsub_pi : (Real.pi - -Real.pi) *
      (B / (Real.pi * ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ))) =
      (2 * B) / (((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) := by
    have h2 : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2]
    field_simp [Real.pi_pos.ne', hcos_gap.ne']
  rw [hsub_pi] at habs_le
  have htail_lt : (2 * B) / (((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ)) < ε / 2 := by
    have hM1 : ((N₀ : ℝ)) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < M + 1)
    have hgt : (4 * B) / (ε * (1 - Real.cos δ)) < ((M + 1 : ℕ) : ℝ) := hN₀.trans hM1
    have hden1 : 0 < ε * (1 - Real.cos δ) := mul_pos hε hcos_gap
    have hden2 : 0 < ((M + 1 : ℕ) : ℝ) * (1 - Real.cos δ) := by positivity
    rw [div_lt_iff₀ hden1] at hgt
    rw [div_lt_iff₀ hden2]
    linarith
  linarith

end TrigAndFejer

/-! ## Part 4 (`SPCP2`–`SPCP4`): Isotropy, Finite-Chord Bound & Unconditional Casimir Stiffness -/

private lemma su2ZUnit : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num

private lemma charPlaq_su2AxisGroup {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    (t : ℝ) :
    charPlaq SU2Group su2FundRep (su2AxisGroup hunit t) = 2 * Real.cos t := by
  unfold charPlaq ContUnitaryRep.char
  change (Matrix.trace (su2AxisExp n₁ n₂ n₃ t)).re = 2 * Real.cos t
  have h00 : su2AxisExp n₁ n₂ n₃ t 0 0 =
      (Real.cos t : ℂ) + (Complex.I * (Real.sin t : ℂ)) * (n₃ : ℂ) := by
    unfold su2AxisExp
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    dsimp [su2PauliDot]
    ring
  have h11 : su2AxisExp n₁ n₂ n₃ t 1 1 =
      (Real.cos t : ℂ) + (Complex.I * (Real.sin t : ℂ)) * -(n₃ : ℂ) := by
    unfold su2AxisExp
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
    dsimp [su2PauliDot]
    ring
  have htr_c : su2AxisExp n₁ n₂ n₃ t 0 0 + su2AxisExp n₁ n₂ n₃ t 1 1 =
      ((2 * Real.cos t : ℝ) : ℂ) := by
    rw [h00, h11]
    push_cast
    ring
  rw [Matrix.trace, Fin.sum_univ_two]
  dsimp only [Matrix.diag_apply]
  rw [htr_c, Complex.ofReal_re]

private lemma su2PinnedHolonomyZ_eq_zAxis_arccos
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (_hN1 : 2 ≤ N 1) (β β_pin : ℝ) (g : SU2Group) :
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
        (su2AxisGroup su2ZUnit (Real.arccos (charPlaq SU2Group su2FundRep g / 2))) := by
  let g' : Aperanton.PeterWeylSU2.SU2Group := ⟨g.1, g.2⟩
  obtain ⟨_, _, htr, v, hv⟩ := Aperanton.PeterWeylSU2.su2_exists_conj_diag g'
  have hchar : charPlaq SU2Group su2FundRep g / 2 = (Aperanton.PeterWeylSU2.su2Mat g' 0 0).re := by
    have hc : charPlaq SU2Group su2FundRep g = (Aperanton.PeterWeylSU2.su2Mat g').trace.re := rfl
    rw [hc, htr, Complex.ofReal_re]
    ring
  rw [hchar]
  set θ := Real.arccos (Aperanton.PeterWeylSU2.su2Mat g' 0 0).re
  let v₀ : SU2Group := ⟨v.1, v.2⟩
  have hconj_eq : v₀⁻¹ * g * v₀ = su2AxisGroup su2ZUnit θ := by
    rw [su2_ext_iff]
    have hv_mat : ((v₀⁻¹ * g * v₀).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ) := by
      rw [← hv]
      rfl
    rw [hv_mat]
    change Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ) = su2AxisExp 0 0 1 θ
    have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ext i j
    fin_cases i <;> fin_cases j
    · change (Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ)) 0 0 =
        su2AxisExp 0 0 1 θ 0 0
      unfold su2AxisExp
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      dsimp [Aperanton.PeterWeylSU2.su2Diag, Aperanton.PeterWeylSU2.mkSU2,
        Aperanton.PeterWeylSU2.su2Mat, su2PauliDot]
      rw [hexp_θ]
      ring
    · change (Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ)) 0 1 =
        su2AxisExp 0 0 1 θ 0 1
      unfold su2AxisExp
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (by decide)]
      dsimp [Aperanton.PeterWeylSU2.su2Diag, Aperanton.PeterWeylSU2.mkSU2,
        Aperanton.PeterWeylSU2.su2Mat, su2PauliDot]
      ring
    · change (Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ)) 1 0 =
        su2AxisExp 0 0 1 θ 1 0
      unfold su2AxisExp
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply_ne (by decide)]
      dsimp [Aperanton.PeterWeylSU2.su2Diag, Aperanton.PeterWeylSU2.mkSU2,
        Aperanton.PeterWeylSU2.su2Mat, su2PauliDot]
      simp only [map_zero, neg_zero]
      ring
    · change (Aperanton.PeterWeylSU2.su2Mat (Aperanton.PeterWeylSU2.su2Diag θ)) 1 1 =
        su2AxisExp 0 0 1 θ 1 1
      unfold su2AxisExp
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      dsimp [Aperanton.PeterWeylSU2.su2Diag, Aperanton.PeterWeylSU2.mkSU2,
        Aperanton.PeterWeylSU2.su2Mat, su2PauliDot]
      rw [hexp_θ, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
  have hcl := pinnedHolonomyZ4D_conj SU2Group (N := N)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep) β β_pin v₀⁻¹ g
  rw [inv_inv] at hcl
  rw [← hconj_eq, hcl]

/-- **SPCP2a (`su2PinnedHolonomyZ_axis_indep`).**
    Rotational isotropy: `pinnedHolonomyZ4D ... (su2AxisGroup hunit t)` is independent of the
    choice of unit colour axis `(n₁, n₂, n₃) ∈ S²`. -/
theorem su2PinnedHolonomyZ_axis_indep
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ m₁ m₂ m₃ : ℝ} (hu : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    (hm : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 = 1) (t : ℝ) :
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hu t) =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hm t) := by
  rw [su2PinnedHolonomyZ_eq_zAxis_arccos hN1 β β_pin (su2AxisGroup hu t),
    su2PinnedHolonomyZ_eq_zAxis_arccos hN1 β β_pin (su2AxisGroup hm t),
    charPlaq_su2AxisGroup hu t, charPlaq_su2AxisGroup hm t]

private lemma su2PinnedSpinWeight_eq_weyl
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) (m : ℕ) :
    su2PinnedSpinWeight β β_pin N m =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
          (su2AxisGroup hunit θ) * Real.sin θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
  unfold su2PinnedSpinWeight
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  have haxis_cont : Continuous (su2AxisGroup su2ZUnit) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold su2AxisExp
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const |>.add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  have hZ_cont : Continuous
      (pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N) :=
    continuous_pinnedHolonomyZ4D_local SU2Group hs β β_pin
  let Φ : ℝ → ℝ := fun x ↦
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
      (su2AxisGroup su2ZUnit (Real.arccos (x / 2))) *
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x
  have hΦ_cont : Continuous Φ :=
    (hZ_cont.comp (haxis_cont.comp (Real.continuous_arccos.comp
      (continuous_id.div_const 2)))).mul (Polynomial.Chebyshev.S ℝ (m : ℤ)).continuous
  have hpt : ∀ g : SU2Group,
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g *
        ((su2KernelSpinRep m).char g).re =
        Φ (charPlaq SU2Group su2FundRep g) := by
    intro g
    rw [su2PinnedHolonomyZ_eq_zAxis_arccos hN1 β β_pin g,
      su2KernelSpinRep_char_re_eq_chebyshev m g]
  simp_rw [hpt]
  have hweyl := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl Φ hΦ_cont
  rw [hweyl]
  refine congrArg ((2 / Real.pi) * ·) ?_
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  dsimp only [Φ]
  have hdiv2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
  rw [hdiv2, Real.arccos_cos hθ.1 hθ.2,
    ← su2PinnedHolonomyZ_axis_indep hN1 β β_pin hunit su2ZUnit θ]
  have hcheb : (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ =
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
    rw [Polynomial.Chebyshev.S_two_mul_real_cos]
    congr 1; push_cast; ring
  calc pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit θ) *
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ ^ 2
      = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit θ) *
          Real.sin θ * ((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ) := by
        ring
    _ = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit θ) *
          Real.sin θ * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by rw [hcheb]

/-- Reproduces `C¹` differentiability of `t ↦ Z_pin(su2AxisGroup hunit t)` locally. -/
private lemma hasDerivAt_su2PinnedZ_local
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    (∀ t₀ : ℝ, HasDerivAt
      (fun t ↦ pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
        (su2AxisGroup hunit t))
      (-(∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
            (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t₀)
                (reflLinkConfig0 U) *
              posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
            su2PinCurrentObs β_pin n₁ n₂ n₃ t₀ U ∂(linkHaar4D SU2Group N))) t₀) ∧
    Continuous
      (fun t ↦ ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
              (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
          su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)) := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group N) := linkHaar4D_isProbabilityMeasure SU2Group N
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  have hrefl := continuous_reflLinkConfig0_local SU2Group (N := N)
  have haxis_cont : Continuous (su2AxisGroup hunit) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold su2AxisExp
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const |>.add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  let W_int : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)
  let J_int : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    W_int t U * su2PinCurrentObs β_pin n₁ n₂ n₃ t U
  have hW_uncurry : Continuous (Function.uncurry W_int) :=
    ((continuous_wilsonBoltzmann4D SU2Group hs β).comp continuous_snd).mul
      (((continuous_posHalfPinWeight_joint SU2Group hs β_pin).comp
        ((haxis_cont.comp continuous_fst).prodMk (hrefl.comp continuous_snd))).mul
        ((continuous_posHalfPinWeight_local hs β_pin 1).comp continuous_snd))
  have hcur_uncurry : Continuous (Function.uncurry (su2PinCurrentObs (N := N) β_pin n₁ n₂ n₃)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ ?_)
    have hu_cont : Continuous (fun p : ℝ × (Link4D N → SU2Group) ↦
        (reflLinkConfig0 p.2) (x, 1)) :=
      (continuous_apply (x, 1)).comp (hrefl.comp continuous_snd)
    have htr_cont : Continuous (fun u : SU2Group ↦
        (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))
    exact ((Real.continuous_sin.comp continuous_fst).mul (hs.comp hu_cont)).add
      ((Real.continuous_cos.comp continuous_fst).mul (htr_cont.comp hu_cont))
  have hJ_uncurry : Continuous (Function.uncurry J_int) := hW_uncurry.mul hcur_uncurry
  refine ⟨fun t₀ ↦ ?_, ?_⟩
  · obtain ⟨B_der, hB_der⟩ :=
      ((isCompact_closedBall t₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
        hJ_uncurry.neg.continuousOn
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := W_int) (F' := fun τ U ↦ -J_int τ U)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Eventually.of_forall fun t ↦ (spcp_cont_slice hW_uncurry t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D SU2Group (spcp_cont_slice hW_uncurry t₀))
      (spcp_cont_slice (F := fun τ U ↦ -J_int τ U) hJ_uncurry.neg t₀).aestronglyMeasurable
      (Eventually.of_forall fun U t ht ↦
        hB_der (t, U) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D SU2Group (continuous_const (y := B_der)))
      (Eventually.of_forall fun U t _ht ↦ ?_)).2
    · rw [← integral_neg]; exact hd
    · dsimp only [W_int, J_int]
      have hinv_mul : ∀ τ : ℝ, ∀ u : SU2Group,
          charPlaq SU2Group su2FundRep ((su2AxisGroup hunit τ)⁻¹ * u) =
            Real.cos τ * charPlaq SU2Group su2FundRep u -
              Real.sin τ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re := by
        intro τ u
        rw [(su2AxisGroup_endpoints_and_inv hunit τ).2.2]
        unfold charPlaq ContUnitaryRep.char
        change (Matrix.trace (su2AxisExp n₁ n₂ n₃ (-τ) * u.1.1)).re =
          Real.cos τ * (Matrix.trace u.1.1).re -
            Real.sin τ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re
        have hlin : su2AxisExp n₁ n₂ n₃ (-τ) * u.1.1 =
            (Real.cos τ : ℂ) • u.1.1 -
              (Real.sin τ : ℂ) • ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1) := by
          unfold su2AxisExp
          rw [Real.cos_neg, Real.sin_neg]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_neg] <;> ring
        have hsmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
          fun r z ↦ by simp [smul_eq_mul]
        rw [hlin, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
          Complex.sub_re, hsmul, hsmul]
      have hexp_eq : ∀ τ : ℝ,
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit τ)
              (reflLinkConfig0 U) =
            Real.exp (β_pin * ∑ x ∈ pinSliceSites N,
              (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
                Real.sin τ * (Matrix.trace
                  ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                    ((reflLinkConfig0 U) (x, 1)).1.1)).re)) := fun τ ↦ by
        unfold posHalfPinWeight
        congr 2
        exact Finset.sum_congr rfl fun x _ ↦ hinv_mul τ ((reflLinkConfig0 U) (x, 1))
      have hsum_d : HasDerivAt
          (fun τ : ℝ ↦ ∑ x ∈ pinSliceSites N,
            (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.sin τ * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re))
          (∑ x ∈ pinSliceSites N,
            (-Real.sin t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.cos t * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re)) t :=
        HasDerivAt.fun_sum fun x (_ : x ∈ pinSliceSites N) ↦
          ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
      have hinner : HasDerivAt
          (fun τ : ℝ ↦ β_pin * ∑ x ∈ pinSliceSites N,
            (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
              Real.sin τ * (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                  ((reflLinkConfig0 U) (x, 1)).1.1)).re))
          (-su2PinCurrentObs β_pin n₁ n₂ n₃ t U) t := by
        refine (hsum_d.const_mul β_pin).congr_deriv ?_
        unfold su2PinCurrentObs
        rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      have hexp_d := hinner.exp
      rw [← hexp_eq t] at hexp_d
      have hexp_der := hexp_d.congr_of_eventuallyEq (Eventually.of_forall hexp_eq)
      exact ((hexp_der.mul_const _).const_mul _).congr_deriv (by ring)
  · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    obtain ⟨M_der, hM_der⟩ :=
      ((isCompact_closedBall t₀ 1).prod isCompact_univ).exists_bound_of_continuousOn
        hJ_uncurry.continuousOn
    exact continuousAt_of_dominated (bound := fun _ ↦ M_der)
      (Eventually.of_forall fun τ ↦ (spcp_cont_slice hJ_uncurry τ).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ one_pos) fun τ hτ ↦
        Eventually.of_forall fun U ↦
          hM_der (τ, U) ⟨Metric.ball_subset_closedBall hτ, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D SU2Group (continuous_const (y := M_der)))
      (Eventually.of_forall fun U ↦ (spcp_cont_slice_right hJ_uncurry U).continuousAt)

/-- **SPCP2b (`su2_pinned_chord_bound`).**
    Unconditional zero-remainder finite-angle chord bound on `linkHaar4D SU2Group N`:
    for EVERY `h ∈ (0, 1/2]` and EVERY unit axis `(n₁, n₂, n₃) ∈ S²`,
    `(1 - cos h) * (1 - Z_pin(su2NegOne) / Z_pin(1)) ≤
      2 * (1 - Z_pin(su2AxisGroup hunit h) / Z_pin(1))`. -/
theorem su2_pinned_chord_bound
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    {h : ℝ} (hh0 : 0 < h) (hh_half : h ≤ 1 / 2) :
    (1 - Real.cos h) *
        (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
          pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1) ≤
      2 * (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N
          (su2AxisGroup hunit h) /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1) := by
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨hz_deriv, hJ_cont⟩ := hasDerivAt_su2PinnedZ_local (N := N) β β_pin hunit
  let z : ℝ → ℝ := fun t ↦
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit t)
  let z' : ℝ → ℝ := fun t ↦ -(∫ U : Link4D N → SU2Group,
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
      su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N))
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hz'_cont : Continuous z' := hJ_cont.neg
  have hz_even : ∀ t : ℝ, z (-t) = z t := fun t ↦ by
    dsimp only [z]
    rw [← (su2AxisGroup_endpoints_and_inv hunit t).2.2]
    exact pinnedHolonomyZ4D_inv SU2Group hN1 hs
      (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β β_pin _
  have hz_per : Function.Periodic z (2 * Real.pi) := fun t ↦ by
    dsimp only [z]
    have hper_ax : su2AxisGroup hunit (t + 2 * Real.pi) = su2AxisGroup hunit t := by
      rw [su2_ext_iff]
      exact (su2AxisTwist_at_pi_eq_neg_one_and_periodic hunit).2.2.2.1 t
    rw [hper_ax]
  let f : ℝ → ℝ := fun t ↦ z t * Real.sin t
  let f₁ : ℝ → ℝ := fun t ↦ z' t * Real.sin t + z t * Real.cos t
  have hf_cont : Continuous f := hz_cont.mul Real.continuous_sin
  have hf₁_cont : Continuous f₁ :=
    (hz'_cont.mul Real.continuous_sin).add (hz_cont.mul Real.continuous_cos)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f₁ t) t := fun t ↦
    (hz_deriv t).mul (Real.hasDerivAt_sin t)
  have hf_odd : ∀ t : ℝ, f (-t) = -f t := fun t ↦ by
    dsimp only [f]; rw [hz_even t, Real.sin_neg, mul_neg]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by
    dsimp only [f]; rw [hz_per t, Real.sin_add_two_pi]
  have hz'_per : Function.Periodic z' (2 * Real.pi) := fun t ↦ by
    have hd0 := (hz_deriv (t + 2 * Real.pi)).comp t
      ((hasDerivAt_id t).add_const (2 * Real.pi))
    have hd1 : HasDerivAt (fun x ↦ z (x + 2 * Real.pi)) (z' (t + 2 * Real.pi)) t :=
      hd0.congr_deriv (by dsimp only [z', id]; ring)
    have heq : (fun x ↦ z (x + 2 * Real.pi)) = z := funext hz_per
    rw [heq] at hd1
    exact hd1.unique (hz_deriv t)
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun t ↦ by
    dsimp only [f₁]; rw [hz'_per t, hz_per t, Real.sin_add_two_pi, Real.cos_add_two_pi]
  -- Fourier integrals of `f` and `f₁` over `[-π, π]`.
  have hint_f_zero : ∫ u in (-Real.pi)..Real.pi, f u = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hcomp
    have hodd_int : (∫ u in (-Real.pi)..Real.pi, f (-u)) = -∫ u in (-Real.pi)..Real.pi, f u := by
      simp_rw [hf_odd]
      exact intervalIntegral.integral_neg
    linarith
  have hint_f_cos : ∀ k : ℕ, ∫ u in (-Real.pi)..Real.pi, f u * Real.cos ((k : ℝ) * u) = 0 := by
    intro k
    let g_odd : ℝ → ℝ := fun u ↦ f u * Real.cos ((k : ℝ) * u)
    have hcomp := intervalIntegral.integral_comp_neg g_odd (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hcomp
    have hodd_g : ∀ u : ℝ, g_odd (-u) = -g_odd u := fun u ↦ by
      dsimp only [g_odd]; rw [hf_odd u, mul_neg, Real.cos_neg, neg_mul]
    have hodd_int : (∫ u in (-Real.pi)..Real.pi, g_odd (-u)) =
        -∫ u in (-Real.pi)..Real.pi, g_odd u := by
      simp_rw [hodd_g]
      exact intervalIntegral.integral_neg
    linarith
  have hint_f_sin : ∀ m : ℕ,
      ∫ u in (-Real.pi)..Real.pi, f u * Real.sin (((m + 1 : ℕ) : ℝ) * u) =
        Real.pi * su2PinnedSpinWeight β β_pin N m := by
    intro m
    let g_ev : ℝ → ℝ := fun u ↦ f u * Real.sin (((m + 1 : ℕ) : ℝ) * u)
    have hg_cont : Continuous g_ev :=
      hf_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)).symm
    have hleft : ∫ u in (-Real.pi)..(0 : ℝ), g_ev u = ∫ u in (0 : ℝ)..Real.pi, g_ev u := by
      have hcomp := intervalIntegral.integral_comp_neg g_ev (a := -Real.pi) (b := 0)
      rw [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp only [g_ev]
      rw [hf_odd u, mul_neg, Real.sin_neg, neg_mul_neg]
    rw [hsplit, hleft, su2PinnedSpinWeight_eq_weyl hN1 β β_pin hunit m]
    dsimp only [g_ev, f, z]
    field_simp [Real.pi_pos.ne']
    ring
  have hint_f₁_zero : ∫ u in (-Real.pi)..Real.pi, f₁ u = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hf_deriv u)
      (hf₁_cont.intervalIntegrable _ _)]
    dsimp only [f]
    rw [Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  have hint_f₁_cos : ∀ m : ℕ,
      ∫ u in (-Real.pi)..Real.pi, f₁ u * Real.cos (((m + 1 : ℕ) : ℝ) * u) =
        Real.pi * ((m + 1 : ℕ) : ℝ) * su2PinnedSpinWeight β β_pin N m := by
    intro m
    set kR : ℝ := ((m + 1 : ℕ) : ℝ)
    have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ f x * Real.cos (kR * x))
        (f₁ u * Real.cos (kR * u) - kR * (f u * Real.sin (kR * u))) u := fun u ↦ by
      have hc : HasDerivAt (fun x : ℝ ↦ Real.cos (kR * x)) (-Real.sin (kR * u) * kR) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul kR).cos
      exact ((hf_deriv u).mul hc).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -Real.pi) (b := Real.pi) (fun u _ ↦ hd u)
      (((hf₁_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (hf_cont.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
        |>.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    have hbnd : f Real.pi * Real.cos (kR * Real.pi) -
        f (-Real.pi) * Real.cos (kR * (-Real.pi)) = 0 := by
      dsimp only [f]
      rw [Real.sin_pi, Real.sin_neg, Real.sin_pi]
      ring
    have hi_f₁c : IntervalIntegrable (fun u : ℝ ↦ f₁ u * Real.cos (kR * u))
        volume (-Real.pi) Real.pi :=
      (hf₁_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        |>.intervalIntegrable _ _
    have hi_kfs : IntervalIntegrable (fun u : ℝ ↦ kR * (f u * Real.sin (kR * u)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
        |>.intervalIntegrable _ _
    rw [hbnd, intervalIntegral.integral_sub hi_f₁c hi_kfs,
      intervalIntegral.integral_const_mul] at hftc
    have hsin_m := hint_f_sin m
    dsimp only [kR] at hftc ⊢
    rw [hsin_m] at hftc
    linarith
  have hz'_odd : ∀ t : ℝ, z' (-t) = -z' t := fun t ↦ by
    have hd1 : HasDerivAt (fun x ↦ z (-x)) (-z' (-t)) t :=
      ((hz_deriv (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by dsimp only [z', id]; ring)
    have heq : (fun x ↦ z (-x)) = z := funext hz_even
    rw [heq] at hd1
    have := hd1.unique (hz_deriv t)
    linarith
  have hf₁_even : ∀ t : ℝ, f₁ (-t) = f₁ t := fun t ↦ by
    dsimp only [f₁]
    rw [hz'_odd t, Real.sin_neg, hz_even t, Real.cos_neg]
    ring
  have hint_f₁_sin : ∀ k : ℕ, ∫ u in (-Real.pi)..Real.pi, f₁ u * Real.sin ((k : ℝ) * u) = 0 := by
    intro k
    let g_odd : ℝ → ℝ := fun u ↦ f₁ u * Real.sin ((k : ℝ) * u)
    have hcomp := intervalIntegral.integral_comp_neg g_odd (a := -Real.pi) (b := Real.pi)
    rw [neg_neg] at hcomp
    have hodd_g : ∀ u : ℝ, g_odd (-u) = -g_odd u := fun u ↦ by
      dsimp only [g_odd]; rw [hf₁_even u, mul_neg, Real.sin_neg, mul_neg]
    have hodd_int : (∫ u in (-Real.pi)..Real.pi, g_odd (-u)) =
        -∫ u in (-Real.pi)..Real.pi, g_odd u := by
      simp_rw [hodd_g]
      exact intervalIntegral.integral_neg
    linarith
  -- Periodic shift identity for Fejér convolution.
  have hconv_shift : ∀ (M : ℕ) {g : ℝ → ℝ}
      (hper : Function.Periodic g (2 * Real.pi)) (x₀ : ℝ),
      (∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * g (x₀ - v)) =
        ∫ u in (-Real.pi)..Real.pi, fejerKer (M + 1) (x₀ - u) * g u := by
    intro M g hper x₀
    let ψ : ℝ → ℝ := fun u ↦ fejerKer (M + 1) (x₀ - u) * g u
    have hsub_id : ∀ v : ℝ, ψ (x₀ - v) = fejerKer (M + 1) v * g (x₀ - v) := fun v ↦ by
      dsimp only [ψ]; rw [sub_sub_cancel]
    simp_rw [← hsub_id]
    rw [intervalIntegral.integral_comp_sub_left ψ x₀]
    have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun u ↦ by
      dsimp only [ψ]
      have h1 : x₀ - (u + 2 * Real.pi) = (x₀ - u) - 2 * Real.pi := by ring
      rw [h1, (fejerKer_periodic (M + 1)).sub_eq, hper u]
    have h1 := hψ_per.intervalIntegral_add_eq (x₀ - Real.pi) (-Real.pi)
    have ha1 : x₀ - Real.pi + 2 * Real.pi = x₀ - -Real.pi := by ring
    have ha2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rwa [ha1, ha2] at h1
  -- Reindexing helper `n ∈ Ico 1 (M + 1) ↔ m = n - 1 ∈ range M`.
  have hbij_ico : ∀ (M : ℕ) (g_n : ℕ → ℝ),
      (∑ n ∈ Finset.Ico 1 (M + 1), g_n n) = ∑ m ∈ Finset.range M, g_n (m + 1) :=
    fun M g_n ↦ by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        exact Finset.mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn₁
        obtain ⟨h2, _⟩ := Finset.mem_Ico.mp hn₂
        omega
      · intro m hm
        have hlt := Finset.mem_range.mp hm
        exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
        exact congrArg g_n (by omega)
  -- Evaluate the three Fejér convolutions explicitly as finite sums over `m ∈ range M`.
  have hconv_f_h : ∀ M : ℕ,
      (∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f (h - v)) =
        ∑ m ∈ Finset.range M,
          (((M - m : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * su2PinnedSpinWeight β β_pin N m *
            Real.sin (((m + 1 : ℕ) : ℝ) * h) := by
    intro M
    rw [hconv_shift M hf_per h]
    unfold fejerKer fejerRaw
    have hint_expand : (fun u : ℝ ↦
        (((M + 1 : ℕ) : ℝ) + 2 * ∑ n ∈ Finset.Ico 1 (M + 1),
          (((M + 1 - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * (h - u)))) /
          (2 * Real.pi * ((M + 1 : ℕ) : ℝ)) * f u) =
        fun u ↦ (((M + 1 : ℕ) : ℝ) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) * f u +
          ∑ n ∈ Finset.Ico 1 (M + 1),
            ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
              (Real.cos ((n : ℝ) * h) * (f u * Real.cos ((n : ℝ) * u)) +
                Real.sin ((n : ℝ) * h) * (f u * Real.sin ((n : ℝ) * u))) := by
      funext u
      have hcos_sub : ∀ n : ℕ, Real.cos ((n : ℝ) * (h - u)) =
          Real.cos ((n : ℝ) * h) * Real.cos ((n : ℝ) * u) +
            Real.sin ((n : ℝ) * h) * Real.sin ((n : ℝ) * u) := fun n ↦ by
        rw [mul_sub, Real.cos_sub]
      simp_rw [hcos_sub]
      rw [add_div, add_mul]
      congr 1
      rw [mul_div_assoc, Finset.sum_div, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [intervalIntegral.integral_congr fun u _ ↦ congrFun hint_expand u]
    have hi_first : IntervalIntegrable
        (fun u : ℝ ↦ (((M + 1 : ℕ) : ℝ) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) * f u)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul hf_cont).intervalIntegrable _ _
    have hi_term : ∀ n ∈ Finset.Ico 1 (M + 1), IntervalIntegrable
        (fun u : ℝ ↦ ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
          (Real.cos ((n : ℝ) * h) * (f u * Real.cos ((n : ℝ) * u)) +
            Real.sin ((n : ℝ) * h) * (f u * Real.sin ((n : ℝ) * u))))
        volume (-Real.pi) Real.pi := fun n _ ↦
      (continuous_const.mul
        ((continuous_const.mul (hf_cont.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul (hf_cont.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
        |>.intervalIntegrable _ _
    have hi_second : IntervalIntegrable
        (fun u : ℝ ↦ ∑ n ∈ Finset.Ico 1 (M + 1),
          ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
            (Real.cos ((n : ℝ) * h) * (f u * Real.cos ((n : ℝ) * u)) +
              Real.sin ((n : ℝ) * h) * (f u * Real.sin ((n : ℝ) * u))))
        volume (-Real.pi) Real.pi :=
      (continuous_finsetSum _ fun n _ ↦
        continuous_const.mul
          ((continuous_const.mul (hf_cont.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (hf_cont.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
        |>.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi_first hi_second,
      intervalIntegral.integral_const_mul, hint_f_zero, mul_zero, zero_add,
      intervalIntegral.integral_finsetSum hi_term, hbij_ico M]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hi_c : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * h) *
          (f u * Real.cos (((m + 1 : ℕ) : ℝ) * u))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hi_s : IntervalIntegrable
        (fun u : ℝ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * h) *
          (f u * Real.sin (((m + 1 : ℕ) : ℝ) * u))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi_c hi_s,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_f_cos (m + 1), hint_f_sin m, mul_zero, zero_add, Nat.add_sub_add_right]
    field_simp [Real.pi_pos.ne']
  have hconv_f₁ : ∀ (M : ℕ) (x₀ : ℝ), Real.sin x₀ = 0 →
      (∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f₁ (x₀ - v)) =
        ∑ m ∈ Finset.range M,
          (((M - m : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) *
            su2PinnedSpinWeight β β_pin N m * Real.cos (((m + 1 : ℕ) : ℝ) * x₀) := by
    intro M x₀ _hx₀_sin
    rw [hconv_shift M hf₁_per x₀]
    unfold fejerKer fejerRaw
    have hint_expand : (fun u : ℝ ↦
        (((M + 1 : ℕ) : ℝ) + 2 * ∑ n ∈ Finset.Ico 1 (M + 1),
          (((M + 1 - n : ℕ) : ℝ) * Real.cos ((n : ℝ) * (x₀ - u)))) /
          (2 * Real.pi * ((M + 1 : ℕ) : ℝ)) * f₁ u) =
        fun u ↦ (((M + 1 : ℕ) : ℝ) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) * f₁ u +
          ∑ n ∈ Finset.Ico 1 (M + 1),
            ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
              (Real.cos ((n : ℝ) * x₀) * (f₁ u * Real.cos ((n : ℝ) * u)) +
                Real.sin ((n : ℝ) * x₀) * (f₁ u * Real.sin ((n : ℝ) * u))) := by
      funext u
      have hcos_sub : ∀ n : ℕ, Real.cos ((n : ℝ) * (x₀ - u)) =
          Real.cos ((n : ℝ) * x₀) * Real.cos ((n : ℝ) * u) +
            Real.sin ((n : ℝ) * x₀) * Real.sin ((n : ℝ) * u) := fun n ↦ by
        rw [mul_sub, Real.cos_sub]
      simp_rw [hcos_sub]
      rw [add_div, add_mul]
      congr 1
      rw [mul_div_assoc, Finset.sum_div, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [intervalIntegral.integral_congr fun u _ ↦ congrFun hint_expand u]
    have hi_first : IntervalIntegrable
        (fun u : ℝ ↦ (((M + 1 : ℕ) : ℝ) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) * f₁ u)
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul hf₁_cont).intervalIntegrable _ _
    have hi_term : ∀ n ∈ Finset.Ico 1 (M + 1), IntervalIntegrable
        (fun u : ℝ ↦ ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
          (Real.cos ((n : ℝ) * x₀) * (f₁ u * Real.cos ((n : ℝ) * u)) +
            Real.sin ((n : ℝ) * x₀) * (f₁ u * Real.sin ((n : ℝ) * u))))
        volume (-Real.pi) Real.pi := fun n _ ↦
      (continuous_const.mul
        ((continuous_const.mul (hf₁_cont.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
        (continuous_const.mul (hf₁_cont.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
        |>.intervalIntegrable _ _
    have hi_second : IntervalIntegrable
        (fun u : ℝ ↦ ∑ n ∈ Finset.Ico 1 (M + 1),
          ((2 * ((M + 1 - n : ℕ) : ℝ)) / (2 * Real.pi * ((M + 1 : ℕ) : ℝ))) *
            (Real.cos ((n : ℝ) * x₀) * (f₁ u * Real.cos ((n : ℝ) * u)) +
              Real.sin ((n : ℝ) * x₀) * (f₁ u * Real.sin ((n : ℝ) * u))))
        volume (-Real.pi) Real.pi :=
      (continuous_finsetSum _ fun n _ ↦
        continuous_const.mul
          ((continuous_const.mul (hf₁_cont.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
          (continuous_const.mul (hf₁_cont.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))))
        |>.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi_first hi_second,
      intervalIntegral.integral_const_mul, hint_f₁_zero, mul_zero, zero_add,
      intervalIntegral.integral_finsetSum hi_term, hbij_ico M]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hi_c : IntervalIntegrable
        (fun u : ℝ ↦ Real.cos (((m + 1 : ℕ) : ℝ) * x₀) *
          (f₁ u * Real.cos (((m + 1 : ℕ) : ℝ) * u))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf₁_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hi_s : IntervalIntegrable
        (fun u : ℝ ↦ Real.sin (((m + 1 : ℕ) : ℝ) * x₀) *
          (f₁ u * Real.sin (((m + 1 : ℕ) : ℝ) * u))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hf₁_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi_c hi_s,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_f₁_cos m, hint_f₁_sin (m + 1), mul_zero, add_zero, Nat.add_sub_add_right]
    field_simp [Real.pi_pos.ne']
  -- Term-by-term inequality at finite `M`:
  have hM_ineq : ∀ M : ℕ,
      (1 - Real.cos h) * Real.sin h *
          ((∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f₁ (0 - v)) +
            (∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f₁ (Real.pi - v))) ≤
        2 * ((∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f₁ (0 - v)) * Real.sin h -
          (∫ v in (-Real.pi)..Real.pi, fejerKer (M + 1) v * f (h - v))) := by
    intro M
    rw [hconv_f₁ M 0 Real.sin_zero, hconv_f₁ M Real.pi Real.sin_pi, hconv_f_h M]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hwm_nn : 0 ≤ (((M - m : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * su2PinnedSpinWeight β β_pin N m :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
        (su2PinnedSpinWeight_nonneg hN0 h2n hN1 β β_pin m)
    have hcos0 : Real.cos (((m + 1 : ℕ) : ℝ) * 0) = 1 := by rw [mul_zero, Real.cos_zero]
    have hcos_pi : 1 + Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi) =
        if Odd m then (2 : ℝ) else 0 := by
      rw [Real.cos_nat_mul_pi (m + 1)]
      by_cases hodd : Odd m
      · simp only [hodd, ↓reduceIte]
        obtain ⟨k, hk⟩ := hodd
        have hev : Even (m + 1) := ⟨k + 1, by omega⟩
        rw [hev.neg_one_pow]
        norm_num
      · simp only [hodd, ↓reduceIte]
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
        have hodd1 : Odd (m + 1) := ⟨k, by omega⟩
        rw [hodd1.neg_one_pow]
        norm_num
    set α := (((M - m : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * su2PinnedSpinWeight β β_pin N m
    have h1 : (1 - Real.cos h) * Real.sin h *
        (α * ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * 0) +
          α * ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi)) =
        α * ((1 - Real.cos h) * ((m + 1 : ℕ) : ℝ) *
          (if Odd m then (2 : ℝ) else 0) * Real.sin h) := by
      rw [hcos0, ← mul_add, hcos_pi]; ring
    have h2 : 2 * (α * ((m + 1 : ℕ) : ℝ) * Real.cos (((m + 1 : ℕ) : ℝ) * 0) * Real.sin h -
        α * Real.sin (((m + 1 : ℕ) : ℝ) * h)) =
        α * (2 * (((m + 1 : ℕ) : ℝ) * Real.sin h - Real.sin (((m + 1 : ℕ) : ℝ) * h))) := by
      rw [hcos0]; ring
    have hpt1 : (((M - m : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) *
        su2PinnedSpinWeight β β_pin N m = α * ((m + 1 : ℕ) : ℝ) := by dsimp only [α]; ring
    rw [hpt1, h1, h2]
    exact mul_le_mul_of_nonneg_left (su2_mode_chord_ineq m hh0 hh_half) hwm_nn
  -- Pass `M → ∞` via `tendsto_fejer_conv`.
  have ht0 := tendsto_fejer_conv hf₁_cont 0
  have htpi := tendsto_fejer_conv hf₁_cont Real.pi
  have hth := tendsto_fejer_conv hf_cont h
  have hlim := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (ht0.add htpi))
    (tendsto_const_nhds.mul ((ht0.mul tendsto_const_nhds).sub hth))
    (Eventually.of_forall hM_ineq)
  have hf₁0 : f₁ 0 = z 0 := by dsimp only [f₁]; rw [Real.sin_zero, Real.cos_zero]; ring
  have hf₁pi : f₁ Real.pi = -z Real.pi := by
    dsimp only [f₁]; rw [Real.sin_pi, Real.cos_pi]; ring
  have hfh : f h = z h * Real.sin h := rfl
  rw [hf₁0, hf₁pi, hfh] at hlim
  have hsin_pos : 0 < Real.sin h :=
    Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith [Real.pi_gt_three])
  have hz_ineq : (1 - Real.cos h) * (z 0 - z Real.pi) ≤ 2 * (z 0 - z h) := by
    have hmul : ((1 - Real.cos h) * (z 0 - z Real.pi)) * Real.sin h ≤
        (2 * (z 0 - z h)) * Real.sin h := by linarith
    exact le_of_mul_le_mul_right hmul hsin_pos
  have hz0_eq : z 0 = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 := by
    dsimp only [z]; rw [(su2AxisGroup_endpoints_and_inv hunit 0).1]
  have hzpi_eq : z Real.pi =
      pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne := by
    dsimp only [z]; rw [(su2AxisGroup_endpoints_and_inv hunit Real.pi).2.1]
  have hz0_pos : 0 < z 0 := pinnedHolonomyZ4D_pos SU2Group hs β β_pin _
  have hdiv := div_le_div_of_nonneg_right hz_ineq hz0_pos.le
  rw [mul_div_assoc, mul_div_assoc, sub_div, sub_div, div_self hz0_pos.ne',
    hz0_eq, hzpi_eq] at hdiv
  exact hdiv

/-- Exact `t = 0` infinitesimal `SU(2)` pinned holonomy stiffness `κ_pin(0) = -Z_pin''(0)/Z_pin(0)`
    (contact term minus zero-twist boundary-current second moment, `50.10(1)`). -/
def su2PinnedStiffness4D (β β_pin : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {n₁ n₂ n₃ : ℝ} (_hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) : ℝ :=
  (∫ U : Link4D N → SU2Group,
      wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
        (β_pin * (∑ x ∈ pinSliceSites N,
            charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1))) -
          (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2)
      ∂(linkHaar4D SU2Group N)) /
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1

/-- **SPCP3a (`hasDerivAt_su2PinnedMeanCurrent_zero`).**
    At `t = 0`, `su2PinnedMeanCurrent4D ... 0 = 0` and its derivative with respect to `t` is
    `su2PinnedStiffness4D`. -/
theorem hasDerivAt_su2PinnedMeanCurrent_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    su2PinnedMeanCurrent4D β β_pin N hunit 0 = 0 ∧
    HasDerivAt (su2PinnedMeanCurrent4D β β_pin N hunit)
      (su2PinnedStiffness4D β β_pin N hunit) 0 := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group N) := linkHaar4D_isProbabilityMeasure SU2Group N
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨hz_deriv, _⟩ := hasDerivAt_su2PinnedZ_local (N := N) β β_pin hunit
  let z : ℝ → ℝ := fun t ↦
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit t)
  let J : ℝ → ℝ := fun t ↦ ∫ U : Link4D N → SU2Group,
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
      su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)
  have hz_even : ∀ t : ℝ, z (-t) = z t := fun t ↦ by
    dsimp only [z]
    rw [← (su2AxisGroup_endpoints_and_inv hunit t).2.2]
    exact pinnedHolonomyZ4D_inv SU2Group hN1 hs
      (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep) β β_pin _
  have hJ0 : J 0 = 0 := by
    have hd1 : HasDerivAt (fun x ↦ z (-x)) (J 0) 0 := by
      have h := (hz_deriv (-(0 : ℝ))).comp 0 (hasDerivAt_id (0 : ℝ)).neg
      rw [neg_zero] at h
      exact h.congr_deriv (by dsimp only [J]; ring)
    have heq : (fun x ↦ z (-x)) = z := funext hz_even
    rw [heq] at hd1
    have := hd1.unique (hz_deriv 0)
    linarith
  have hz0_eq : z 0 = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 := by
    dsimp only [z]; rw [(su2AxisGroup_endpoints_and_inv hunit 0).1]
  have hz0_pos : 0 < z 0 := pinnedHolonomyZ4D_pos SU2Group hs β β_pin _
  have hcur0 : su2PinnedMeanCurrent4D β β_pin N hunit 0 = 0 := by
    change J 0 / z 0 = 0
    rw [hJ0, zero_div]
  -- Differentiate `J` at `t = 0` under `linkHaar4D SU2Group N`.
  have hrefl := continuous_reflLinkConfig0_local SU2Group (N := N)
  have haxis_cont : Continuous (su2AxisGroup hunit) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold su2AxisExp
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const |>.add
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
        continuous_const)
  let W_int : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)
  let C_der : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    β_pin * ∑ x ∈ pinSliceSites N,
      (Real.cos t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
        Real.sin t * (Matrix.trace
          ((Complex.I • su2PauliDot n₁ n₂ n₃) * ((reflLinkConfig0 U) (x, 1)).1.1)).re)
  let K_der : ℝ → (Link4D N → SU2Group) → ℝ := fun t U ↦
    W_int t U * (C_der t U - (su2PinCurrentObs β_pin n₁ n₂ n₃ t U) ^ 2)
  have hW_uncurry : Continuous (Function.uncurry W_int) :=
    ((continuous_wilsonBoltzmann4D SU2Group hs β).comp continuous_snd).mul
      (((continuous_posHalfPinWeight_joint SU2Group hs β_pin).comp
        ((haxis_cont.comp continuous_fst).prodMk (hrefl.comp continuous_snd))).mul
        ((continuous_posHalfPinWeight_local hs β_pin 1).comp continuous_snd))
  have hcur_uncurry : Continuous (Function.uncurry (su2PinCurrentObs (N := N) β_pin n₁ n₂ n₃)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ ?_)
    have hu_cont : Continuous (fun p : ℝ × (Link4D N → SU2Group) ↦
        (reflLinkConfig0 p.2) (x, 1)) :=
      (continuous_apply (x, 1)).comp (hrefl.comp continuous_snd)
    have htr_cont : Continuous (fun u : SU2Group ↦
        (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))
    exact ((Real.continuous_sin.comp continuous_fst).mul (hs.comp hu_cont)).add
      ((Real.continuous_cos.comp continuous_fst).mul (htr_cont.comp hu_cont))
  have hC_uncurry : Continuous (Function.uncurry C_der) := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ ↦ ?_)
    have hu_cont : Continuous (fun p : ℝ × (Link4D N → SU2Group) ↦
        (reflLinkConfig0 p.2) (x, 1)) :=
      (continuous_apply (x, 1)).comp (hrefl.comp continuous_snd)
    have htr_cont : Continuous (fun u : SU2Group ↦
        (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace
        (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))
    exact ((Real.continuous_cos.comp continuous_fst).mul (hs.comp hu_cont)).sub
      ((Real.continuous_sin.comp continuous_fst).mul (htr_cont.comp hu_cont))
  have hK_uncurry : Continuous (Function.uncurry K_der) :=
    hW_uncurry.mul (hC_uncurry.sub (hcur_uncurry.pow 2))
  obtain ⟨B_K, hB_K⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
      hK_uncurry.continuousOn
  have hWC_uncurry : Continuous
      (Function.uncurry fun t U ↦ W_int t U * su2PinCurrentObs β_pin n₁ n₂ n₃ t U) :=
    hW_uncurry.mul hcur_uncurry
  have hJ_deriv0 : HasDerivAt J (∫ U : Link4D N → SU2Group, K_der 0 U ∂(linkHaar4D SU2Group N)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t U ↦ W_int t U * su2PinCurrentObs β_pin n₁ n₂ n₃ t U) (F' := K_der)
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun t ↦ (spcp_cont_slice hWC_uncurry t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D SU2Group (spcp_cont_slice hWC_uncurry 0))
      (spcp_cont_slice hK_uncurry 0).aestronglyMeasurable
      (Eventually.of_forall fun U t ht ↦
        hB_K (t, U) ⟨Metric.ball_subset_closedBall ht, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D SU2Group (continuous_const (y := B_K)))
      (Eventually.of_forall fun U t _ht ↦ by
        have hinv_mul : ∀ τ : ℝ, ∀ u : SU2Group,
            charPlaq SU2Group su2FundRep ((su2AxisGroup hunit τ)⁻¹ * u) =
              Real.cos τ * charPlaq SU2Group su2FundRep u -
                Real.sin τ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re := by
          intro τ u
          rw [(su2AxisGroup_endpoints_and_inv hunit τ).2.2]
          unfold charPlaq ContUnitaryRep.char
          change (Matrix.trace (su2AxisExp n₁ n₂ n₃ (-τ) * u.1.1)).re =
            Real.cos τ * (Matrix.trace u.1.1).re -
              Real.sin τ * (Matrix.trace ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1)).re
          have hlin : su2AxisExp n₁ n₂ n₃ (-τ) * u.1.1 =
              (Real.cos τ : ℂ) • u.1.1 -
                (Real.sin τ : ℂ) • ((Complex.I • su2PauliDot n₁ n₂ n₃) * u.1.1) := by
            unfold su2AxisExp
            rw [Real.cos_neg, Real.sin_neg]
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_neg] <;> ring
          have hsmul : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
            fun r z ↦ by simp [smul_eq_mul]
          rw [hlin, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
            Complex.sub_re, hsmul, hsmul]
        have hexp_eq : ∀ τ : ℝ,
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit τ)
                (reflLinkConfig0 U) = Real.exp (C_der τ U) := fun τ ↦ by
          unfold posHalfPinWeight
          dsimp only [C_der]
          congr 2
          exact Finset.sum_congr rfl fun x _ ↦ hinv_mul τ ((reflLinkConfig0 U) (x, 1))
        have hC_d : HasDerivAt (fun τ ↦ C_der τ U) (-su2PinCurrentObs β_pin n₁ n₂ n₃ t U) t := by
          dsimp only [C_der]
          have hd_sum : HasDerivAt
              (fun τ : ℝ ↦ ∑ x ∈ pinSliceSites N,
                (Real.cos τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
                  Real.sin τ * (Matrix.trace
                    ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                      ((reflLinkConfig0 U) (x, 1)).1.1)).re))
              (∑ x ∈ pinSliceSites N,
                (-Real.sin t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
                  Real.cos t * (Matrix.trace
                    ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                      ((reflLinkConfig0 U) (x, 1)).1.1)).re)) t :=
            HasDerivAt.fun_sum fun x (_ : x ∈ pinSliceSites N) ↦
              ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
          refine (hd_sum.const_mul β_pin).congr_deriv ?_
          unfold su2PinCurrentObs
          rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        have hcur_d : HasDerivAt (fun τ ↦ su2PinCurrentObs β_pin n₁ n₂ n₃ τ U) (C_der t U) t := by
          unfold su2PinCurrentObs
          have hd_sum : HasDerivAt
              (fun τ : ℝ ↦ ∑ x ∈ pinSliceSites N,
                (Real.sin τ * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) +
                  Real.cos τ * (Matrix.trace
                    ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                      ((reflLinkConfig0 U) (x, 1)).1.1)).re))
              (∑ x ∈ pinSliceSites N,
                (Real.cos t * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
                  Real.sin t * (Matrix.trace
                    ((Complex.I • su2PauliDot n₁ n₂ n₃) *
                      ((reflLinkConfig0 U) (x, 1)).1.1)).re)) t :=
            HasDerivAt.fun_sum fun x (_ : x ∈ pinSliceSites N) ↦ by
              let c₁ := charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1))
              let c₂ := (Matrix.trace
                ((Complex.I • su2PauliDot n₁ n₂ n₃) * ((reflLinkConfig0 U) (x, 1)).1.1)).re
              have h1 := ((Real.hasDerivAt_sin t).mul_const c₁).add
                ((Real.hasDerivAt_cos t).mul_const c₂)
              exact h1.congr_deriv (by dsimp only [c₁, c₂]; ring)
          exact hd_sum.const_mul β_pin
        have hexp_d := hC_d.exp
        rw [← hexp_eq t] at hexp_d
        have hexp_der := hexp_d.congr_of_eventuallyEq (Eventually.of_forall hexp_eq)
        have hW_d : HasDerivAt (fun τ ↦ W_int τ U)
            (W_int t U * (-su2PinCurrentObs β_pin n₁ n₂ n₃ t U)) t :=
          ((hexp_der.mul_const _).const_mul _).congr_deriv (by dsimp only [W_int]; ring)
        exact (hW_d.mul hcur_d).congr_deriv (by dsimp only [K_der]; ring))).2
  refine ⟨hcur0, ?_⟩
  -- Quotient rule `(J / z)'(0) = (J'(0) * z(0) - J(0) * z'(0)) / z(0)^2 = J'(0) / z(0)`!
  have hquot : HasDerivAt (fun t ↦ J t / z t)
      (((∫ U : Link4D N → SU2Group, K_der 0 U ∂(linkHaar4D SU2Group N)) * z 0 -
        J 0 * (-J 0)) / z 0 ^ 2) 0 :=
    hJ_deriv0.div (hz_deriv 0) hz0_pos.ne'
  have hK0_eq : (∫ U : Link4D N → SU2Group, K_der 0 U ∂(linkHaar4D SU2Group N)) / z 0 =
      su2PinnedStiffness4D β β_pin N hunit := by
    rw [hz0_eq]
    unfold su2PinnedStiffness4D
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [K_der, W_int, C_der]
    rw [(su2AxisGroup_endpoints_and_inv hunit 0).1, Real.cos_zero, Real.sin_zero]
    have hsum_eq : (∑ x ∈ pinSliceSites N,
        (1 * charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) -
          0 * (Matrix.trace
            ((Complex.I • su2PauliDot n₁ n₂ n₃) * ((reflLinkConfig0 U) (x, 1)).1.1)).re)) =
        ∑ x ∈ pinSliceSites N, charPlaq SU2Group su2FundRep ((reflLinkConfig0 U) (x, 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
  refine hquot.congr_deriv ?_
  rw [hJ0, zero_mul, sub_zero, ← hK0_eq]
  field_simp [hz0_pos.ne']

/-- **SPCP3b (`su2_pinned_casimir_stiffness_bound_50_3_d` — Reading Log `50.3(d)` & `52.2`).**
    **Unconditional Zero-Remainder `SU(2)` Casimir Stiffness Bound:** on any 4D torus `N` with
    `N 0 = 2 * n` (`2 ≤ n`), `2 ≤ N 1`, and any unit colour axis `(n₁, n₂, n₃) ∈ S²`, **with zero
    unproved hypotheses on the measure**:
    `1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      2 * su2PinnedStiffness4D β β_pin N hunit`. -/
theorem su2_pinned_casimir_stiffness_bound_50_3_d
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 ≤
      2 * su2PinnedStiffness4D β β_pin N hunit := by
  have hs : Continuous (charPlaq SU2Group su2FundRep) := continuous_charPlaq SU2Group su2FundRep
  obtain ⟨hz_deriv, hJ_cont⟩ := hasDerivAt_su2PinnedZ_local (N := N) β β_pin hunit
  obtain ⟨hcur0, hcur_deriv0⟩ := hasDerivAt_su2PinnedMeanCurrent_zero hN1 β β_pin hunit
  let z : ℝ → ℝ := fun t ↦
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N (su2AxisGroup hunit t)
  let J : ℝ → ℝ := fun t ↦ ∫ U : Link4D N → SU2Group,
    wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
      (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin (su2AxisGroup hunit t)
          (reflLinkConfig0 U) *
        posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U) *
      su2PinCurrentObs β_pin n₁ n₂ n₃ t U ∂(linkHaar4D SU2Group N)
  have hz0_eq : z 0 = pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 := by
    dsimp only [z]; rw [(su2AxisGroup_endpoints_and_inv hunit 0).1]
  have hz_pos : ∀ t : ℝ, 0 < z t := fun t ↦ pinnedHolonomyZ4D_pos SU2Group hs β β_pin _
  have hz_le_z0 : ∀ t : ℝ, z t ≤ z 0 := fun t ↦ by
    rw [hz0_eq]
    exact (abs_le.mp (abs_pinnedHolonomyZ4D_le_one_50_3_c SU2Group hN0 h2n hN1 hs
      (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
      β β_pin (su2AxisGroup hunit t))).2
  -- Along `h → 0+`, `(1 - z h / z 0) / (1 - cos h) → su2PinnedStiffness4D`.
  -- Let `g_norm(t) := 1 - z t / z 0`; `g_norm'(t) = J t / z 0 = (z t / z 0) * cur(t)`.
  set κ := su2PinnedStiffness4D β β_pin N hunit
  set Δ_pi := 1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
    pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1
  -- Show `(1 - z h / z 0) / (h ^ 2 / 2) → κ` as `h → 0+` via `J / z 0`'s derivative at `0`!
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hJn_deriv0 : HasDerivAt (fun t ↦ J t / z 0) κ 0 := by
    have hprod : (fun t : ℝ ↦ J t / z 0) =
        fun t ↦ (z t / z 0) * su2PinnedMeanCurrent4D β β_pin N hunit t := by
      funext t
      unfold su2PinnedMeanCurrent4D
      change J t / z 0 = (z t / z 0) * (J t / z t)
      have hzt_ne := (hz_pos t).ne'
      have hz0_ne := (hz_pos 0).ne'
      field_simp [hzt_ne, hz0_ne]
    rw [hprod]
    have hd := ((hz_deriv 0).div_const (z 0)).mul hcur_deriv0
    refine hd.congr_deriv ?_
    rw [hcur0, mul_zero, zero_add, div_self (hz_pos 0).ne', one_mul]
  have hJn0 : J 0 / z 0 = 0 := by
    have : J 0 / z 0 = (z 0 / z 0) * su2PinnedMeanCurrent4D β β_pin N hunit 0 := by
      unfold su2PinnedMeanCurrent4D
      change J 0 / z 0 = (z 0 / z 0) * (J 0 / z 0)
      rw [div_self (hz_pos 0).ne', one_mul]
    rw [this, hcur0, mul_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by linarith
  -- By `HasDerivAt (fun t ↦ J t / z 0) κ 0` and `J 0 / z 0 = 0`, for small `u > 0`,
  -- `J u / z 0 ≤ (κ + ε / 4) * u`.
  have hslope := hJn_deriv0.tendsto_slope_zero_right
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ, hδ_pos, hδ⟩ := hslope (ε / 4) hε4
  -- Also `h` small enough that `(1 - h^2 / 12)⁻¹` perturbation is tiny:
  have hlim_rat : Tendsto
      (fun h : ℝ ↦ (2 * (κ + ε / 4)) / (1 - h ^ 2 / 12))
      (𝓝 0) (𝓝 (2 * (κ + ε / 4))) := by
    have hc : ContinuousAt (fun h : ℝ ↦ (2 * (κ + ε / 4)) / (1 - h ^ 2 / 12)) 0 :=
      continuousAt_const.div
        (continuousAt_const.sub ((continuousAt_id.pow 2).div_const 12))
        (by norm_num)
    have hval : (2 * (κ + ε / 4)) / (1 - (0 : ℝ) ^ 2 / 12) = 2 * (κ + ε / 4) := by ring
    simpa [hval] using hc.tendsto
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhds_nhds.mp hlim_rat (ε / 2) (half_pos hε)
  set h₀ : ℝ := min (min (δ / 2) (δ₂ / 2)) (1 / 2)
  have hh₀_pos : 0 < h₀ := lt_min (lt_min (half_pos hδ_pos) (half_pos hδ₂_pos)) (by norm_num)
  have hh₀_half : h₀ ≤ 1 / 2 := min_le_right _ _
  have hh₀_lt_δ : h₀ < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
    (half_lt_self hδ_pos)
  have hh₀_lt_δ₂ : h₀ < δ₂ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (half_lt_self hδ₂_pos)
  have hchord : (1 - Real.cos h₀) * Δ_pi ≤ 2 * (1 - z h₀ / z 0) := by
    have hc := su2_pinned_chord_bound hN0 h2n hN1 β β_pin hunit hh₀_pos hh₀_half
    conv at hc => rhs; rw [← hz0_eq]
    exact hc
  -- Bound `1 - z h₀ / z 0 = ∫_0^{h₀} (J u / z 0) du ≤ (1/2) * (κ + ε/4) * h₀^2`.
  have hg_ftc : 1 - z h₀ / z 0 = ∫ u in (0 : ℝ)..h₀, J u / z 0 := by
    have hd : ∀ u : ℝ, HasDerivAt (fun t ↦ 1 - z t / z 0) (J u / z 0) u := fun u ↦
      ((hasDerivAt_const u (1 : ℝ)).sub ((hz_deriv u).div_const (z 0))).congr_deriv
        (by dsimp only [J]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
      ((hJ_cont.div_const (z 0)).intervalIntegrable 0 h₀)
    rw [div_self (hz_pos 0).ne', sub_self, sub_zero] at hftc
    exact hftc.symm
  have hJn_le : ∀ u ∈ Set.Icc (0 : ℝ) h₀, J u / z 0 ≤ (κ + ε / 4) * u := by
    intro u ⟨hu0, huh₀⟩
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · rw [hJn0, mul_zero]
    · have hu_δ : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
        exact lt_of_le_of_lt huh₀ hh₀_lt_δ
      have hsl := hδ hu_pos hu_δ
      rw [Real.dist_eq, zero_add, hJn0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hsl
      have hle : J u / z 0 / u < κ + ε / 4 := by linarith [(abs_lt.mp hsl).2]
      exact ((div_lt_iff₀ hu_pos).mp hle).le
  have hint_le : 1 - z h₀ / z 0 ≤ (1 / 2 : ℝ) * (κ + ε / 4) * h₀ ^ 2 := by
    rw [hg_ftc]
    have hi_Jn : IntervalIntegrable (fun u : ℝ ↦ J u / z 0) volume 0 h₀ :=
      (hJ_cont.div_const (z 0)).intervalIntegrable (μ := volume) 0 h₀
    have hi_lin : IntervalIntegrable (fun u : ℝ ↦ (κ + ε / 4) * u) volume 0 h₀ :=
      (continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 h₀
    have hmono := intervalIntegral.integral_mono_on hh₀_pos.le hi_Jn hi_lin hJn_le
    have hlin_int : ∫ u in (0 : ℝ)..h₀, (κ + ε / 4) * u = (1 / 2 : ℝ) * (κ + ε / 4) * h₀ ^ 2 := by
      have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (κ + ε / 4) * x ^ 2)
          ((κ + ε / 4) * u) u := fun u ↦
        (((hasDerivAt_id u).pow 2).const_mul ((1 / 2 : ℝ) * (κ + ε / 4))).congr_deriv
          (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h₀)
        (fun u _ ↦ hd u) hi_lin]
      ring
    linarith
  have hcos_lo := (sin_taylor_bounds hh₀_pos.le).2.2.2.1
  have hΔ_nn : 0 ≤ Δ_pi := by
    dsimp only [Δ_pi]
    rw [← hz0_eq]
    have hpi_eq : pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne =
        z Real.pi := by
      dsimp only [z]; rw [(su2AxisGroup_endpoints_and_inv hunit Real.pi).2.1]
    rw [hpi_eq]
    have := (div_le_one (hz_pos 0)).mpr (hz_le_z0 Real.pi)
    linarith
  have hstep1 : (h₀ ^ 2 / 2 * (1 - h₀ ^ 2 / 12)) * Δ_pi ≤
      2 * ((1 / 2 : ℝ) * (κ + ε / 4) * h₀ ^ 2) := by
    calc (h₀ ^ 2 / 2 * (1 - h₀ ^ 2 / 12)) * Δ_pi
        = (h₀ ^ 2 / 2 - h₀ ^ 4 / 24) * Δ_pi := by ring
      _ ≤ (1 - Real.cos h₀) * Δ_pi := mul_le_mul_of_nonneg_right hcos_lo hΔ_nn
      _ ≤ 2 * (1 - z h₀ / z 0) := hchord
      _ ≤ 2 * ((1 / 2 : ℝ) * (κ + ε / 4) * h₀ ^ 2) := by linarith
  have h12_pos : 0 < 1 - h₀ ^ 2 / 12 := by nlinarith [hh₀_half]
  have hh0_sq_pos : 0 < h₀ ^ 2 := sq_pos_of_pos hh₀_pos
  have hΔ_le_rat : Δ_pi ≤ (2 * (κ + ε / 4)) / (1 - h₀ ^ 2 / 12) := by
    rw [le_div_iff₀ h12_pos]
    nlinarith
  have hrat_close : |(2 * (κ + ε / 4)) / (1 - h₀ ^ 2 / 12) - 2 * (κ + ε / 4)| < ε / 2 := by
    have hd2 : dist h₀ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]; exact hh₀_lt_δ₂
    have := hδ₂ hd2
    rwa [Real.dist_eq] at this
  linarith [(abs_lt.mp hrat_close).2]

/-- **SPCP4 (`su2_ymExpect4D_pinned_twist_le_two_stiffness`).**
    Direct `ymExpect4D` formulation on `linkHaar4D SU2Group N`:
    1. Unconditionally, `1 - ymExpect4D ... (pin su2NegOne) / ymExpect4D ... (pin 1) ≤
       2 * su2PinnedStiffness4D β β_pin N hunit`;
    2. Whenever `ymExpect4D`-backed contact-minus-variance stiffness is bounded by `κ₀`
       (expressed directly via `ymExpect4D`), the `ymExpect4D` center-twist deficit is at most
       `2 * κ₀`. -/
theorem su2_ymExpect4D_pinned_twist_le_two_stiffness
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    let s₀ := charPlaq SU2Group su2FundRep
    let pinObs (g : SU2Group) : (Link4D N → SU2Group) → ℝ := fun U ↦
      posHalfPinWeight s₀ β_pin g (reflLinkConfig0 U) * posHalfPinWeight s₀ β_pin 1 U
    (1 - ymExpect4D SU2Group s₀ β N (pinObs su2NegOne) /
          ymExpect4D SU2Group s₀ β N (pinObs 1) ≤
        2 * su2PinnedStiffness4D β β_pin N hunit) ∧
    (∀ {κ₀ : ℝ},
      ymExpect4D SU2Group s₀ β N (fun U ↦
          pinObs 1 U *
            (β_pin * (∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1))) -
              (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2)) ≤
        κ₀ * ymExpect4D SU2Group s₀ β N (pinObs 1) →
      1 - ymExpect4D SU2Group s₀ β N (pinObs su2NegOne) /
          ymExpect4D SU2Group s₀ β N (pinObs 1) ≤ 2 * κ₀) := by
  intro s₀ pinObs
  have hs : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hZ_pos : 0 < wilsonPartition4D SU2Group s₀ β N := wilsonPartition4D_pos SU2Group hs β N
  have hpin1_pos : 0 < pinnedHolonomyZ4D SU2Group s₀ β β_pin N 1 :=
    pinnedHolonomyZ4D_pos SU2Group hs β β_pin 1
  have hid_neg := pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D
    SU2Group (N := N) hs β β_pin su2NegOne
  have hid_one := pinnedHolonomyZ4D_eq_wilsonPartition_mul_ymExpect4D
    SU2Group (N := N) hs β β_pin 1
  have hrat_eq : ymExpect4D SU2Group s₀ β N (pinObs su2NegOne) /
      ymExpect4D SU2Group s₀ β N (pinObs 1) =
      pinnedHolonomyZ4D SU2Group s₀ β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group s₀ β β_pin N 1 := by
    dsimp only [pinObs, s₀] at *
    rw [hid_neg, hid_one, mul_div_mul_left _ _ hZ_pos.ne']
  have hmain := su2_pinned_casimir_stiffness_bound_50_3_d hN0 h2n hN1 β β_pin hunit
  rw [← hrat_eq] at hmain
  refine ⟨hmain, fun {κ₀} hκ ↦ hmain.trans ?_⟩
  have hexp1_pos : 0 < ymExpect4D SU2Group s₀ β N (pinObs 1) := by
    have h := hid_one
    dsimp only [pinObs, s₀] at *
    nlinarith
  have hstiff_eq : su2PinnedStiffness4D β β_pin N hunit =
      ymExpect4D SU2Group s₀ β N (fun U ↦
        pinObs 1 U *
          (β_pin * (∑ x ∈ pinSliceSites N, s₀ ((reflLinkConfig0 U) (x, 1))) -
            (su2PinCurrentObs β_pin n₁ n₂ n₃ 0 U) ^ 2)) /
        ymExpect4D SU2Group s₀ β N (pinObs 1) := by
    unfold su2PinnedStiffness4D ymExpect4D
    dsimp only [pinObs, s₀] at *
    rw [hid_one]
    unfold ymExpect4D
    field_simp [hZ_pos.ne', hpin1_pos.ne']
  have hle : su2PinnedStiffness4D β β_pin N hunit ≤ κ₀ := by
    rw [hstiff_eq, div_le_iff₀ hexp1_pos]
    exact hκ
  linarith

end

end Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
