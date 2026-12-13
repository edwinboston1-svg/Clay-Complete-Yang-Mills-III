/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
import Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

/-!
# The moment hypothesis of the spanning-cut-set event: free at small radii, asked at cold pairs,
  and the chart identity of the single-shell route as a named statement
  (`Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 5
(commit `898c5e3643`), rows `H1` to `H5`. They are the items `H-a`, `H-b` and `H-c` of the claim
map's second plan of 2026-11-26.

## What this file proves

- `H1` (`spanningCutSet_mgf_small_radii`): for a faithful carrier, every coupling, every torus
  side and every radius `R` with `2 * R ^ 4 ≤ c_R * C_ann₀ * log M_mgf`: the moment bound of
  `hmgf` holds with no hypothesis on Wilson's measure. The centred annulus mean is at most `2`
  in absolute value, so the integrand is at most `exp (2 * R ^ 4 / (c_R * C_ann₀)) ≤ M_mgf`.
- `H2` (`spanningCutSet_hmgf_of_large_radii`): the `hmgf` conjunct of
  `CoverSpanningCutSetLayer2AHyp` follows from its restriction to the radii with
  `c_R * C_ann₀ * log M_mgf < 2 * R ^ 4`.
- `H3` (`ColdPairSpanningCutSetMGFHyp`, a definition): the moment bound asked at every cold
  pair: every `M₁`, `K`, `m` and coupling `β` at which the box of side `dyadicConfBase M₁ m` is
  cold at `1 / 80`, on the torus `twoLoopTorusSide M₁ K m`, at every radius
  `1 ≤ R ≤ η * dyadicConfBase M₁ m`. No schedule of couplings appears in it.
- `H4` (`spanningCutSet_hmgf_of_coldPairs`): `H3` gives the `hmgf` conjunct along every schedule
  whose boxes at the dyadic sides are eventually cold, for `0 < ℓ_conf` and
  `δ_uv ≤ 16 * η * ℓ_conf`.
- `H5` (`CubeChartMGFIdentityHyp`, a definition; `cubeChartMGFIdentityHyp_empty`;
  `sun_single_shell_mgf_of_cubeChartIdentity`): on `SUNGroup N` and `cube4 M`, the statement
  that the moment generating function of `F` on a set `K_sf` under Wilson's measure IS the
  probability of `K_sf` times the cube Boltzmann expectation; it holds for the empty set; with
  it, a tail bound and a zero mean, the single-shell bound of
  `zero_extension_cube_mgf_discharges_single_shell_hoffB` follows.

## What this file does not prove

`H3` and `H5`'s first declaration are definitions of hypotheses. Nothing here or in the imports
concludes `ColdPairSpanningCutSetMGFHyp` for any carrier, or `CubeChartMGFIdentityHyp` for any
nonempty small-field set: the first is `hmgf` at the radii above a fixed number of lattice
spacings and up to a fixed fraction of a cold side, which is the open moment bound; the second
is the change of variables from the links to a chart together with the conditional law on the
small-field set. `H1` and `H2` remove the small radii from `hmgf` and nothing else.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D

noncomputable section

/-! ## Section 1 (`H1`, `H2`). The small radii are free -/

/-- A function with values in `[0, M]` has Wilson expectation at most `M`; no continuity or
    measurability of the function is used. -/
private lemma ymExpect4D_le_of_nonneg_of_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} {M : ℝ} (hf0 : ∀ U, 0 ≤ f U) (hfM : ∀ U, f U ≤ M) :
    ymExpect4D G s β N f ≤ M := by
  have hwB := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hwB_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G N) :=
    hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hmono : ∫ U, wilsonBoltzmann4D s β U * f U ∂(linkHaar4D G N) ≤
      ∫ U, wilsonBoltzmann4D s β U * M ∂(linkHaar4D G N) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hf0 U))
      (hwB_int.mul_const M)
      (Eventually.of_forall fun U ↦
        mul_le_mul_of_nonneg_left (hfM U) (wilsonBoltzmann4D_pos s β U).le)
  rw [integral_mul_const] at hmono
  unfold ymExpect4D
  have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
  change _ ≤ (wilsonPartition4D G s β N * M) / wilsonPartition4D G s β N at hdiv
  rw [mul_div_cancel_left₀ M hZ_pos.ne'] at hdiv
  exact hdiv

/-- **`H1` (`spanningCutSet_mgf_small_radii`).** At a radius `R` with
    `2 * R ^ 4 ≤ c_R * C_ann₀ * log M_mgf` the moment bound of `hmgf` holds at every coupling
    and on every torus, with no hypothesis on Wilson's measure. -/
theorem spanningCutSet_mgf_small_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hC₀ : 0 < C_ann₀) (hM : 0 < M_mgf)
    (β : ℝ) (N : ℕ) [NeZero N] (R : ℕ)
    (hR : 2 * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * Real.log M_mgf) :
    ymExpect4D G F.wilsonPlaq β (cube4 N)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ N R)
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β N R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    change 0 < charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G F.rep u| ≤ charPlaq G F.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G F.rep u
  have hX2 : ∀ U : Link4D (cube4 N) → G,
      |annulusCondCentred G F.wilsonPlaq β N R (plaqCubeCellField F.wilsonPlaq) 0 U| ≤ 2 :=
    fun U ↦ (abs_annulusCondCentred_le_collar_osc_and_two G hs_cont β N R 0 0
      (plaqCubeCellField F.wilsonPlaq) (fun z ↦ continuous_plaqCubeCellField hs_cont z)
      (fun x v W ↦ plaqCubeCellField_shift F.wilsonPlaq x v W) U).2.2.2 habs hs1_pos
  have hc : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  have ha_nn : 0 ≤ (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
    mul_nonneg (inv_nonneg.mpr hc.le) (by positivity)
  have h2a : (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * 2 ≤ Real.log M_mgf :=
    calc (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * 2
        = (F.c_R * C_ann₀)⁻¹ * (2 * (R : ℝ) ^ 4) := by ring
      _ ≤ (F.c_R * C_ann₀)⁻¹ * (F.c_R * C_ann₀ * Real.log M_mgf) :=
          mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hc.le)
      _ = Real.log M_mgf := inv_mul_cancel_left₀ hc.ne' _
  have hpt : ∀ U : Link4D (cube4 N) → G,
      Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G F.wilsonPlaq β N R (plaqCubeCellField F.wilsonPlaq) 0 U|) ≤
        M_mgf := fun U ↦ by
    have h1 : ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
        |annulusCondCentred G F.wilsonPlaq β N R (plaqCubeCellField F.wilsonPlaq) 0 U| ≤
        (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * 2 :=
      mul_le_mul_of_nonneg_left (hX2 U) ha_nn
    calc Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β N R (plaqCubeCellField F.wilsonPlaq) 0 U|)
        ≤ Real.exp (Real.log M_mgf) := Real.exp_le_exp.mpr (h1.trans h2a)
      _ = M_mgf := Real.exp_log hM
  refine ymExpect4D_le_of_nonneg_of_le G hs_cont β (cube4 N)
    (fun U ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U) (fun U ↦ ?_)
  by_cases hU : U ∈ spanningCutSetGoodEvent4D F ε₀ N R
  · rw [Set.indicator_of_mem hU]
    exact hpt U
  · rw [Set.indicator_of_notMem hU]
    exact hM.le

/-- **`H2` (`spanningCutSet_hmgf_of_large_radii`).** The `hmgf` conjunct of
    `CoverSpanningCutSetLayer2AHyp` follows from its restriction to the radii with
    `c_R * C_ann₀ * log M_mgf < 2 * R ^ 4`. -/
theorem spanningCutSet_hmgf_of_large_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {C_ann₀ M_mgf ε₀ δ_uv ℓ_conf : ℝ}
    (hC₀ : 0 < C_ann₀) (hM : 0 < M_mgf)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * Real.log M_mgf < 2 * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  filter_upwards [hlarge] with m hm R hR1 hRa
  rcases le_or_gt (2 * (R : ℝ) ^ 4) (F.c_R * C_ann₀ * Real.log M_mgf) with hsmall | hbig
  · exact spanningCutSet_mgf_small_radii F ε₀ hC₀ hM (β_sc m) (twoLoopTorusSide M₁ K m) R hsmall
  · exact hm R hR1 hbig hRa

/-! ## Section 2 (`H3`, `H4`). The moment bound asked at cold pairs -/

/-- **`H3` (`ColdPairSpanningCutSetMGFHyp`).** The moment bound of the spanning-cut-set event
    asked at every cold pair: wherever the box of side `dyadicConfBase M₁ m` is cold at `1 / 80`
    at a coupling `β`, on the torus `twoLoopTorusSide M₁ K m` and at every radius
    `1 ≤ R ≤ η * dyadicConfBase M₁ m`. No schedule of couplings appears. -/
def ColdPairSpanningCutSetMGFHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (η C_ann₀ M_mgf ε₀ : ℝ) : Prop :=
  ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) (β : ℝ),
    swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
    ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
      ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf

/-- **`H4` (`spanningCutSet_hmgf_of_coldPairs`).** The cold-pair form gives the `hmgf` conjunct
    of `CoverSpanningCutSetLayer2AHyp` along every schedule whose boxes at the dyadic sides are
    eventually cold: `R * (ℓ_conf / N) ≤ δ_uv / 16 ≤ η * ℓ_conf` gives `R ≤ η * N`. -/
theorem spanningCutSet_hmgf_of_coldPairs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {η C_ann₀ M_mgf ε₀ δ_uv ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) (hδ : δ_uv ≤ 16 * η * ℓ_conf)
    (hpairs : ColdPairSpanningCutSetMGFHyp F η C_ann₀ M_mgf ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hcold : ∀ᶠ m : ℕ in atTop,
      swapDefect4D G F.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  filter_upwards [hcold] with m hm R hR1 hRa
  refine hpairs M₁ K m (β_sc m) hm R hR1 ?_
  have hNnat : 0 < dyadicConfBase M₁ m :=
    Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hN : (0 : ℝ) < (dyadicConfBase M₁ m : ℝ) := Nat.cast_pos.mpr hNnat
  unfold twoLoopSpacing at hRa
  have h1 : (R : ℝ) * ℓ_conf / (dyadicConfBase M₁ m : ℝ) ≤ δ_uv / 16 := by
    rwa [mul_div_assoc]
  have h2 : (R : ℝ) * ℓ_conf ≤ δ_uv / 16 * (dyadicConfBase M₁ m : ℝ) := (div_le_iff₀ hN).mp h1
  have h3 : δ_uv / 16 ≤ η * ℓ_conf := by linarith
  have h4 : (R : ℝ) * ℓ_conf ≤ η * (dyadicConfBase M₁ m : ℝ) * ℓ_conf :=
    calc (R : ℝ) * ℓ_conf ≤ δ_uv / 16 * (dyadicConfBase M₁ m : ℝ) := h2
      _ ≤ η * ℓ_conf * (dyadicConfBase M₁ m : ℝ) := mul_le_mul_of_nonneg_right h3 hN.le
      _ = η * (dyadicConfBase M₁ m : ℝ) * ℓ_conf := by ring
  exact le_of_mul_le_mul_right h4 hℓ

/-! ## Section 3 (`H5`). The chart identity of the single-shell route -/

/-- **`H5` (`CubeChartMGFIdentityHyp`).** On `SUNGroup N` and `cube4 M`: for every `t`, the
    Wilson expectation of `exp (t * (F - μ_K))` restricted to the set `K_sf` is the Wilson
    probability of `K_sf` times the cube Boltzmann expectation of `exp (t * (f - μ_K))`, where
    `μ_K` is the cube Boltzmann expectation of `f`. This is the third hypothesis of the lattice
    conjunct of `zero_extension_cube_mgf_discharges_single_shell_hoffB`. -/
def CubeChartMGFIdentityHyp (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
    (D : ℕ) (r_sf : ℝ) (W f : (Fin D → ℝ) → ℝ)
    (K_sf : Set (Link4D (cube4 M) → SUNGroup N))
    (F : (Link4D (cube4 M) → SUNGroup N) → ℝ) : Prop :=
  ∀ t : ℝ,
    ymExpect4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β
        (cube4 M)
        (K_sf.indicator (fun U ↦ Real.exp (t * (F U -
          cubeBoltzmannExpect D (-r_sf) r_sf W f)))) =
      wilsonProb4D (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β
          (cube4 M) K_sf *
        cubeBoltzmannExpect D (-r_sf) r_sf W
          (fun x ↦ Real.exp (t * (f x - cubeBoltzmannExpect D (-r_sf) r_sf W f)))

/-- **`H5`, the trivial instance (`cubeChartMGFIdentityHyp_empty`).** For the empty set both
    sides are `0`. -/
theorem cubeChartMGFIdentityHyp_empty (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
    (D : ℕ) (r_sf : ℝ) (W f : (Fin D → ℝ) → ℝ)
    (F : (Link4D (cube4 M) → SUNGroup N) → ℝ) :
    CubeChartMGFIdentityHyp N hN M β D r_sf W f ∅ F := by
  intro t
  unfold ymExpect4D wilsonProb4D
  simp

/-- **`H5`, the single-shell bound from the chart identity
    (`sun_single_shell_mgf_of_cubeChartIdentity`).** The lattice conjunct of
    `zero_extension_cube_mgf_discharges_single_shell_hoffB` with its third hypothesis named:
    the chart identity, a tail bound on the complement of `K_sf` and a zero mean on `K_sf` give
    the bound on the moment generating function of `F` under Wilson's measure. -/
theorem sun_single_shell_mgf_of_cubeChartIdentity
    (D : ℕ) {r_sf κ L_lip : ℝ} (hr_sf : 0 < r_sf) (hκ : 0 < κ)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
    (K_sf : Set (Link4D (cube4 M) → SUNGroup N)) (hK_meas : MeasurableSet K_sf)
    {F : (Link4D (cube4 M) → SUNGroup N) → ℝ} (hF_cont : Continuous F)
    {B_F ε_lf : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
    (hμK_bd : |cubeBoltzmannExpect D (-r_sf) r_sf W f| ≤ B_F)
    (hlf : wilsonProb4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M) K_sfᶜ ≤ ε_lf)
    (hmean : ymExpect4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
      (K_sf.indicator (fun U ↦ F U - cubeBoltzmannExpect D (-r_sf) r_sf W f)) = 0)
    (hchart : CubeChartMGFIdentityHyp N hN M β D r_sf W f K_sf F) (t : ℝ) :
    ymExpect4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (t * (F U -
          ymExpect4D (SUNGroup N)
            (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M) F))) ≤
      Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) +
        ε_lf * Real.exp (2 * B_F * |t|) :=
  (zero_extension_cube_mgf_discharges_single_shell_hoffB.{0, 0} D hr_sf hκ hW_cont hf_cont
    hW_sc hf_lip).2.2 N hN M β K_sf hK_meas hF_cont hBF_nn hF_bd hμK_bd
    (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq hlf hmean hchart t

end

end Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D
