/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
import Aperanton.ConditionalVarianceShellDecomposition4D

/-!
# Sharp `M / 2` Antipodal Ball Coverage and `(m ≤ K m)`-Free / Collar-Decay-Free `hmgf` & `hoffB`
  (`Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D`)

Upgrades `ShellRiccatiPotentialAndExtensiveCollarTail4D` (`W2A4`) and
`ColdWindowMacroscopicTailElimination4D` (`CWMT4`) by removing **both**:
1. the growth constraint `∀ᶠ m in atTop, m ≤ K m` (which fails for slow `Tendsto K atTop atTop`
   such as `K m = Nat.sqrt m`, whereas `SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`
   `J2` and `SCHF3c` quantify universally over **every** `Tendsto K atTop atTop`), and
2. the uniform `sup_U` spherical-collar hypothesis `ColdCollarCondExpectDecayHyp`.

Two structural identities drive the upgrade:
- **Sharp antipodal half-torus ball coverage (`HTEC1`):** on `cube4 M`, for every `x, y : ZMod M`,
  `torusCoordDist M x y ≤ M / 2` (attained at the antipode `(M / 2 : ZMod M)` for `2 ≤ M`),
  sharpening `ConditionalVarianceShellDecomposition4D.torusInfDist_le_side` (`≤ M`) by a factor of
  `2`. Hence for `M / 2 ≤ r`, every link of `cube4 M` lies inside `ballLinkPred M r z`, so
  `ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ` identically for all `W` and
  `ballCondExpect ... r 0 (plaqCubeCellField s 0) U - fieldMean s β (cube4 M) (plaqCubeCellField s)
  = 0` identically (`0` `ColdCollarCondExpectDecayHyp`).
- **Universal `M_m / 16` band fit + terminal `R_top → M_m / 2` increment (`HTEC2`–`HTEC4`):**
  setting `torusSixteenthCutoff M₁ K m := twoLoopTorusSide M₁ K m / 16` satisfies
  `8 * torusSixteenthCutoff M₁ K m + 8 ≤ twoLoopTorusSide M₁ K m` eventually for **every**
  `Tendsto K atTop atTop` (`3 ≤ K m ⇒ 16 ≤ twoLoopTorusSide M₁ K m`), discharging `M_bad ≤ 1` via
  `EB3` with zero `m ≤ K m` constraint, while rewriting `κ_{R_top} U - fieldMean ψ` at
  `R_top ∈ [M_m / 16, M_m / 8)` as the single `W`-free increment
  `ballIncrement R_top (M_m / 2) 0 (ψ 0) U` (`M_m / 2 ≤ 8 * R_top`).

## What this file proves

- `HTEC1` (`torusCoordDist_le_half_side`, `torusCoordDist_antipode_eq_half_side`,
  `torusInfDist_le_half_side`, `ballCondExpect_eq_ymExpect4D_of_half_side_le`,
  `ballCondExpect_plaqCube_sub_fieldMean_eq_zero_of_half_side_le`): sharp `M / 2` torus distance
  bound, antipodal equality witness, and identical vanishing of `κ_r - fieldMean` for `M / 2 ≤ r`.
- `HTEC2` (`torusSixteenthCutoff`, `torusSixteenthCutoff_eight_fit_of_tendsto_atTop`,
  `torusSixteenthCutoff_badTail_eventually_le_one`): universal `8 * R_cut + 8 ≤ M_m` fit and
  unconditional `M_bad ≤ 1` for **every** `Tendsto K atTop atTop` and `Tendsto β_sc atTop atTop`.
- `HTEC3` (`dyadicTop_in_sixteenth_to_eighth`,
  `ymExpect4D_indicator_riccati_to_half_torus_zero_rem`): `M_m / 16 ≤ R_top < M_m / 8` bracket
  (`M_m / 2 ≤ 8 * R_top`) and exact rewrite of the `RP2` top factor into
  `ymExpect4D (exp (t * ballIncrement R_top (M_m / 2) 0 (ψ 0) + V R_top))` with zero `W` leftover.
- `HTEC4` (`spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp`): complete `(m ≤ K m)`-free,
  `ColdCollarCondExpectDecayHyp`-free, `M_bad`-free, `M_ir`-free reduction (`12 ≤ M_mgf`) of
  `CoverSpanningCutSetLayer2AHyp`'s `hmgf`, `hann_uv`, and linear-`k!` & `(k!) ^ 2` `hoffB`
  (`SCHF3c`) for **every** `Tendsto K atTop atTop` and **every** `Tendsto β_sc atTop atTop`.

## What this file does not prove

- Neither the single-shell Riccati MGF step on `evenCollarBandGoodEvent4D` for
  `R ≤ r < twoLoopTorusSide M₁ K m / 16` above `(β / (1 + log β)) ^ (1 / 4)` nor the single
  terminal `ymExpect4D` increment bound `≤ 2` across `R_top → M_m / 2` is proved unconditionally
  here; both remain explicit hypotheses of `HTEC4`.
- `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.ConditionalVarianceShellDecomposition4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

/-! ## Section 1 (`HTEC1`). Sharp `M / 2` antipodal torus coverage and exact mean closure -/

/-- **`HTEC1a` (`torusCoordDist_le_half_side`).** On `ZMod M`, the periodic coordinate distance
    `torusCoordDist M x y` never exceeds `M / 2`. -/
theorem torusCoordDist_le_half_side {M : ℕ} [NeZero M] (x y : ZMod M) :
    torusCoordDist M x y ≤ M / 2 := by
  unfold torusCoordDist
  set u : ZMod M := x - y
  have hyx : y - x = -u := by dsimp [u]; ring
  rw [hyx]
  by_cases hu : u = 0
  · rw [hu, neg_zero, min_self, ZMod.val_zero]
    exact Nat.zero_le _
  · have hupos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu (by
      rw [← ZMod.natCast_zmod_val u, h, Nat.cast_zero])
    have hlt : u.val < M := ZMod.val_lt u
    have hneg : (-u).val = M - u.val := by
      rw [ZMod.neg_val' u, Nat.mod_eq_of_lt (by omega)]
    rw [hneg]
    omega

/-- **`HTEC1b` (`torusCoordDist_antipode_eq_half_side`).** Sharpness witness for `HTEC1a`: for
    every `2 ≤ M`, the antipodal residue `((M / 2 : ℕ) : ZMod M)` lies at distance `M / 2` from `0`
    (refuting any bound `M / 2 - 1`). -/
theorem torusCoordDist_antipode_eq_half_side {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    torusCoordDist M 0 ((M / 2 : ℕ) : ZMod M) = M / 2 := by
  unfold torusCoordDist
  rw [zero_sub, sub_zero]
  set a : ZMod M := ((M / 2 : ℕ) : ZMod M)
  have hlt : M / 2 < M := Nat.div_lt_self (by omega) (by decide)
  have hval : a.val = M / 2 := ZMod.val_natCast_of_lt hlt
  have hneg : (-a).val = M - M / 2 := by
    have hapos : 0 < a.val := by omega
    rw [ZMod.neg_val' a, hval, Nat.mod_eq_of_lt (by omega)]
  rw [hval, hneg]
  omega

/-- **`HTEC1c` (`torusInfDist_le_half_side`).** Sharpens `torusInfDist_le_side` (`≤ M`) on
    `cube4 M` by a factor of `2`: `torusInfDist M z x ≤ M / 2` for all sites `z, x`. -/
theorem torusInfDist_le_half_side {M : ℕ} [NeZero M] (z x : Site4D (cube4 M)) :
    torusInfDist M z x ≤ M / 2 := by
  unfold torusInfDist
  exact Finset.sup_le fun μ _ ↦ torusCoordDist_le_half_side (z μ) (x μ)

/-- **`HTEC1d` (`ballCondExpect_eq_ymExpect4D_of_half_side_le`).** Whenever `M / 2 ≤ r`, the ball
    of radius `r` around `z` contains every link of `cube4 M`, so `ballCondExpect G s β M r z Φ W`
    equals `ymExpect4D G s β (cube4 M) Φ` identically at every configuration `W`. -/
theorem ballCondExpect_eq_ymExpect4D_of_half_side_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr : M / 2 ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_cover G hs β z
    (fun e ↦ (torusInfDist_le_half_side z e.1).trans hr) hΦ W

/-- **`HTEC1e` (`ballCondExpect_plaqCube_sub_fieldMean_eq_zero_of_half_side_le`).** Exact mean
    closure without `ColdCollarCondExpectDecayHyp`: for every `M / 2 ≤ r` and every `U`,
    `ballCondExpect G s β M r 0 (plaqCubeCellField s 0) U - fieldMean s β (cube4 M)
    (plaqCubeCellField s) = 0`. -/
theorem ballCondExpect_plaqCube_sub_fieldMean_eq_zero_of_half_side_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr : M / 2 ≤ r)
    (U : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r 0 (plaqCubeCellField s 0) U -
      fieldMean s β (cube4 M) (plaqCubeCellField s) = 0 := by
  have hψ0 : Continuous (plaqCubeCellField s (0 : Site4D (cube4 M))) :=
    continuous_plaqCubeCellField hs 0
  rw [ballCondExpect_eq_ymExpect4D_of_half_side_le G hs β hr 0 hψ0 U]
  exact sub_self _

/-! ## Section 2 (`HTEC2`). Universal `M_m / 16` cutoff fit and `M_bad ≤ 1` for all `K → ∞` -/

/-- Universal exterior-band cutoff `twoLoopTorusSide M₁ K m / 16`, fitting inside `cube4 M_m`
    for **every** `Tendsto K atTop atTop` without requiring `m ≤ K m`. -/
def torusSixteenthCutoff (M₁ : ℕ) (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  twoLoopTorusSide M₁ K m / 16

/-- **`HTEC2a` (`torusSixteenthCutoff_eight_fit_of_tendsto_atTop`).** For **every** `K : ℕ → ℕ`
    with `Tendsto K atTop atTop` (including slow schedules `K m = Nat.sqrt m` where `m ≤ K m`
    fails), eventually `8 * torusSixteenthCutoff M₁ K m + 8 ≤ twoLoopTorusSide M₁ K m` and
    `16 ≤ twoLoopTorusSide M₁ K m`. -/
theorem torusSixteenthCutoff_eight_fit_of_tendsto_atTop
    (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
      16 ≤ twoLoopTorusSide M₁ K m ∧
      8 * torusSixteenthCutoff M₁ K m + 8 ≤ twoLoopTorusSide M₁ K m := by
  filter_upwards [hK_top.eventually_ge_atTop 3] with m hm3
  have hM1_pos : 1 ≤ M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hbase_pos : 1 ≤ dyadicConfBase M₁ m := by
    unfold dyadicConfBase
    exact Nat.mul_pos h2m_pos hM1_pos
  have h2K_ge8 : 8 ≤ 2 ^ K m := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ K m := Nat.pow_le_pow_right (by decide) hm3
  have hside_ge16 : 16 ≤ twoLoopTorusSide M₁ K m := by
    unfold twoLoopTorusSide
    nlinarith
  unfold torusSixteenthCutoff
  exact ⟨hside_ge16, by omega⟩

/-- **`HTEC2b` (`torusSixteenthCutoff_badTail_eventually_le_one`).** Unconditional `SCHF1c`
    discharge of `M_bad ≤ 1` out to `torusSixteenthCutoff M₁ K m` for **every**
    `Tendsto K atTop atTop` and **every** `Tendsto β_sc atTop atTop` (`0` `m ≤ K m` constraint). -/
theorem torusSixteenthCutoff_badTail_eventually_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_band : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (torusSixteenthCutoff M₁ K m)),
          evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 :=
  evenCollarBand_dyadic_badTail_eventually_le_one F hC_sh hδ hβ_top
    (torusSixteenthCutoff M₁ K)
    ((torusSixteenthCutoff_eight_fit_of_tendsto_atTop M₁ hK_top).mono fun _ h ↦ h.2)

/-! ## Section 3 (`HTEC3`). Terminal `R_top ∈ [M / 16, M / 8)` bracket & zero-remainder cascade -/

/-- Dyadic cascade top radius `2 ^ dyadicStepsTo R hR (M / 16) * R`. -/
abbrev dyadicTopSixteenth (M R : ℕ) (hR : 1 ≤ R) : ℕ :=
  2 ^ dyadicStepsTo R hR (M / 16) * R

/-- **`HTEC3a` (`dyadicTop_in_sixteenth_to_eighth`).** Whenever `1 ≤ R < M / 16`, the dyadic
    cascade top `dyadicTopSixteenth M R hR` satisfies
    `M / 16 ≤ R_top`, `R_top < 2 * (M / 16)`, `R_top ≤ M / 2`, and `M / 2 ≤ 12 * R_top`. -/
theorem dyadicTop_in_sixteenth_to_eighth
    {M R : ℕ} (hR : 1 ≤ R) (hR_lt : R < M / 16) :
    M / 16 ≤ dyadicTopSixteenth M R hR ∧
    dyadicTopSixteenth M R hR < 2 * (M / 16) ∧
    dyadicTopSixteenth M R hR ≤ M / 2 ∧
    M / 2 ≤ 12 * dyadicTopSixteenth M R hR := by
  dsimp only [dyadicTopSixteenth]
  set K_st : ℕ := dyadicStepsTo R hR (M / 16)
  have hge : M / 16 ≤ 2 ^ K_st * R := cutoff_le_two_pow_dyadicStepsTo hR (M / 16)
  have hK_pos : 1 ≤ K_st := by
    by_contra h0
    have hK0 : K_st = 0 := by omega
    rw [hK0, pow_zero, one_mul] at hge
    omega
  have hprev : 2 ^ (K_st - 1) * R < M / 16 :=
    two_pow_lt_cutoff_of_lt_dyadicStepsTo hR (j := K_st - 1) (R_cut := M / 16) (by omega)
  have hsplit : 2 ^ K_st * R = 2 * (2 ^ (K_st - 1) * R) := by
    rw [← Nat.mul_assoc, ← pow_succ', show K_st - 1 + 1 = K_st by omega]
  have hlt2 : 2 ^ K_st * R < 2 * (M / 16) := by rw [hsplit]; omega
  refine ⟨hge, hlt2, by omega, by omega⟩

/-- **`HTEC3b` (`ymExpect4D_indicator_riccati_to_half_torus_zero_rem`).** Exact rewrite of the
    `RP2` cascade at `R_cut = M / 16` (`1 ≤ R < M / 16`): because `ballCondExpect (M / 2) 0 (ψ 0)
    U = fieldMean ψ` identically (`HTEC1e`), the terminal residual `κ_{R_top} U - fieldMean ψ`
    equals the single `W`-free increment `ballIncrement R_top (M / 2) 0 (ψ 0) U` (`R_top ≤ M / 2`).
-/
theorem ymExpect4D_indicator_riccati_to_half_torus_zero_rem
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (hR : 1 ≤ R) (_hR_lt : R < M / 16) (C_sh t : ℝ)
    (V : ℕ → (Link4D (cube4 M) → G) → ℝ)
    (hV_cont : ∀ r : ℕ, R ≤ r → Continuous (V r))
    (hV_init : ∀ U : Link4D (cube4 M) → G, V R U = 0)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M / 16 → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hshell : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) 0
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) 0
          (plaqCubeCellField s 0) U + V r U)) W ≤
          Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 + V (2 * r) W)) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR (M / 16)), E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s))))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * ballIncrement G s β M (dyadicTopSixteenth M R hR) (M / 2) 0
            (plaqCubeCellField s 0) U + V (dyadicTopSixteenth M R hR) U)) := by
  dsimp only [dyadicTopSixteenth]
  have hψ0 : Continuous (plaqCubeCellField s (0 : Site4D (cube4 M))) :=
    continuous_plaqCubeCellField hs 0
  set K_st : ℕ := dyadicStepsTo R hR (M / 16)
  set R_top : ℕ := 2 ^ K_st * R
  have hrp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs β (R_cut := M / 16) hR 0 hψ0
    (fieldMean s β (cube4 M) (plaqCubeCellField s)) C_sh t V hV_cont hV_init E_sh hE_meas hE_ext
    hshell
  dsimp only at hrp
  have hid : (fun U : Link4D (cube4 M) → G ↦
        Real.exp (t * (ballCondExpect G s β M R_top 0 (plaqCubeCellField s 0) U -
          fieldMean s β (cube4 M) (plaqCubeCellField s)) + V R_top U)) =
      fun U ↦ Real.exp (t * ballIncrement G s β M R_top (M / 2) 0
        (plaqCubeCellField s 0) U + V R_top U) := by
    funext U
    unfold ballIncrement
    have hhalf := ballCondExpect_plaqCube_sub_fieldMean_eq_zero_of_half_side_le
      G hs β (r := M / 2) le_rfl U
    have hmean_eq : ballCondExpect G s β M (M / 2) 0 (plaqCubeCellField s 0) U =
        fieldMean s β (cube4 M) (plaqCubeCellField s) := sub_eq_zero.mp hhalf
    rw [hmean_eq]
  rwa [hid] at hrp

/-! ## Section 4 (`HTEC4`). `(m ≤ K m)`-free and collar-decay-free `hmgf` & `hoffB` synthesis -/

private lemma uvRadius_lt_sixteenth_eventually
    {ℓ_conf δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 ≤ δ_uv)
    (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      R < torusSixteenthCutoff M₁ K m := by
  let η : ℝ := δ_uv / (16 * ℓ_conf)
  have hη_nn : 0 ≤ η := div_nonneg hδ (by positivity)
  let k_req : ℕ := Nat.ceil η + 4
  filter_upwards [hK_top.eventually_ge_atTop k_req] with m hmK R hRa
  let N_m : ℕ := dyadicConfBase M₁ m
  have hN_pos_nat : 0 < N_m :=
    Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hN_pos : (0 : ℝ) < (N_m : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hR_le_ηN : (R : ℝ) ≤ η * (N_m : ℝ) := by
    unfold twoLoopSpacing at hRa
    have h1 : (R : ℝ) * ℓ_conf / (N_m : ℝ) ≤ δ_uv / 16 := by rwa [mul_div_assoc]
    have h2 : (R : ℝ) * ℓ_conf ≤ (δ_uv / 16) * (N_m : ℝ) := (div_le_iff₀ hN_pos).mp h1
    have h3 : (R : ℝ) * ℓ_conf ≤ (η * (N_m : ℝ)) * ℓ_conf := by
      dsimp [η]
      calc (R : ℝ) * ℓ_conf ≤ (δ_uv / 16) * (N_m : ℝ) := h2
        _ = (δ_uv / (16 * ℓ_conf) * (N_m : ℝ)) * ℓ_conf := by field_simp
    exact le_of_mul_le_mul_right h3 hℓ
  have hpow_ge : 8 * (Nat.ceil η + 1) ≤ 2 ^ K m := by
    have hk_ge4 : 4 ≤ K m := le_trans (by dsimp [k_req]; omega) hmK
    have hc_le : Nat.ceil η + 4 ≤ K m := hmK
    have h1 : ∀ n : ℕ, 8 * (n + 1) ≤ 2 ^ (n + 4) := fun n ↦ by
      induction n with
      | zero => decide
      | succ j ih =>
        rw [show j + 1 + 4 = (j + 4) + 1 by omega, pow_succ]
        have hpos : 16 ≤ 2 ^ (j + 4) := by
          rw [pow_add]
          have h24 : 2 ^ 4 = 16 := by decide
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          omega
        omega
    exact (h1 (Nat.ceil η)).trans (Nat.pow_le_pow_right (by decide) hc_le)
  have hcut_ge : (Nat.ceil η + 1) * N_m ≤ torusSixteenthCutoff M₁ K m := by
    unfold torusSixteenthCutoff twoLoopTorusSide
    have hmul : 16 * ((Nat.ceil η + 1) * N_m) ≤ 2 * (2 ^ K m * N_m) := by
      calc 16 * ((Nat.ceil η + 1) * N_m)
          = 2 * ((8 * (Nat.ceil η + 1)) * N_m) := by ring
        _ ≤ 2 * (2 ^ K m * N_m) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N_m hpow_ge)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by linarith [hmul])
  have hlt_real : (R : ℝ) < (torusSixteenthCutoff M₁ K m : ℝ) := by
    have hceil_lt : η < ((Nat.ceil η + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil η]
    calc (R : ℝ) ≤ η * (N_m : ℝ) := hR_le_ηN
      _ < ((Nat.ceil η + 1 : ℕ) : ℝ) * (N_m : ℝ) := mul_lt_mul_of_pos_right hceil_lt hN_pos
      _ = (((Nat.ceil η + 1) * N_m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (torusSixteenthCutoff M₁ K m : ℝ) := Nat.cast_le.mpr hcut_ge
  exact_mod_cast hlt_real

/-- Linear-`k!` and `(k!)^2` `hoffB` prefactor `2 * (24^4 * (M_mgf * C_ann₀)) * (1 + δ_uv^(-7))`. -/
abbrev halfTorusHoffBConst (M_mgf C_ann₀ δ_uv : ℝ) : ℝ :=
  2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))

/-- **`HTEC4` (`spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp`).**
    Complete `(m ≤ K m)`-free, `ColdCollarCondExpectDecayHyp`-free, `M_bad`-free, and `M_ir`-free
    reduction (`12 ≤ M_mgf` only) of `CoverSpanningCutSetLayer2AHyp`'s `hmgf`, `hann_uv`, and both
    linear-`k!` and `(k!) ^ 2` `hoffB` (`SCHF3c`) for **every** `Tendsto K atTop atTop` and
    **every** `Tendsto β_sc atTop atTop` (`0` `ColdAt` premise). -/
theorem spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
                ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W)) ∧
            (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
              ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
                  (twoLoopTorusSide M₁ K m / 2) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U +
                  V (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) U)) ≤ 2)) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (1 ≤ halfTorusHoffBConst M_mgf C_ann₀ δ_uv ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                (halfTorusHoffBConst M_mgf C_ann₀ δ_uv) ^ k *
                  (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ := spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band {M₁} _ {K} hK_top {β_sc} hβ_top hriccati ↦ ?_⟩
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hM1 : 1 ≤ M_mgf := by linarith
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hfit := torusSixteenthCutoff_eight_fit_of_tendsto_atTop M₁ hK_top
  have htail := torusSixteenthCutoff_badTail_eventually_le_one (M₁ := M₁) F hcR hδ_band hK_top
    hβ_top
  have huv_lt := uvRadius_lt_sixteenth_eventually hℓ huv_pos.le M₁ hK_top
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hriccati, htail, hfit, huv_lt] with m hm htm hfit_m huv_m R hR1 hbig hRa
    let M_m : ℕ := twoLoopTorusSide M₁ K m
    let R_cut : ℕ := torusSixteenthCutoff M₁ K m
    let K_st : ℕ := dyadicStepsTo R hR1 R_cut
    let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    obtain ⟨V, hV_cont, hV0, hshell, htop_step⟩ := hm R hR1 hbig hRa
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hR_lt : R < M_m / 16 := huv_m R hRa
    have hψ : ∀ z : Site4D (cube4 M_m), Continuous (plaqCubeCellField F.wilsonPlaq z) :=
      fun z ↦ continuous_plaqCubeCellField hs z
    let E_sh : ℕ → Set (Link4D (cube4 M_m) → G) :=
      fun r ↦ evenCollarBandGoodEvent4D F δ_band M_m r
    have hE_meas : ∀ r : ℕ, R ≤ r → r < M_m / 16 → MeasurableSet (E_sh r) :=
      fun r _ _ ↦ (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1
    have hE_ext : ∀ r : ℕ, R ≤ r → r < M_m / 16 → ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m (2 * r) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r) := fun r hr1 hr2 ↦ by
      have hf2 := hfit_m.2
      change 8 * (M_m / 16) + 8 ≤ M_m at hf2
      exact (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.2.1
        (hR1.trans hr1) (by omega)
    let E_all : Set (Link4D (cube4 M_m) → G) := ⋂ j ∈ Finset.range K_st, E_sh (2 ^ j * R)
    have hE_all_meas : MeasurableSet E_all :=
      MeasurableSet.biInter (Finset.countable_toSet _) fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj
        have hge : R ≤ 2 ^ j * R := by
          have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          calc R = 1 * R := (one_mul R).symm
            _ ≤ 2 ^ j * R := Nat.mul_le_mul_right R h2j
        exact hE_meas _ hge (two_pow_lt_cutoff_of_lt_dyadicStepsTo hR1 hj')
    let c_mean : ℝ := fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)
    let X : (Link4D (cube4 M_m) → G) → ℝ :=
      fun U ↦ ballCondExpect G F.wilsonPlaq (β_sc m) M_m R 0 (plaqCubeCellField F.wilsonPlaq 0) U -
        c_mean
    have hX_cont : Continuous X :=
      (continuous_ballCondExpect G hs (β_sc m) M_m R 0 (hψ 0)).2.sub continuous_const
    have hexp_abs : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * |X U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont.abs)
    have hexp_pos_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp (a * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have hexp_neg_X : Continuous (fun U : Link4D (cube4 M_m) → G ↦ Real.exp ((-a) * X U)) :=
      Real.continuous_exp.comp (continuous_const.mul hX_cont)
    have ht_pos : ∀ r : ℕ, R ≤ r → |a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_of_nonneg ha]
      exact haC.trans (pow_le_pow_left₀ (Nat.cast_nonneg R) (Nat.cast_le.mpr hr) 4)
    have ht_neg : ∀ r : ℕ, R ≤ r → |-a| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 := fun r hr ↦ by
      rw [abs_neg]; exact ht_pos r hr
    have hpos_rp := ymExpect4D_indicator_riccati_to_half_torus_zero_rem G hs (β_sc m) hR1 hR_lt
      (F.c_R * C_ann₀) a V hV_cont hV0 E_sh hE_meas hE_ext
      (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_pos r hr1) W hW)
    have hneg_rp := ymExpect4D_indicator_riccati_to_half_torus_zero_rem G hs (β_sc m) hR1 hR_lt
      (F.c_R * C_ann₀) (-a) V hV_cont hV0 E_sh hE_meas hE_ext
      (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_neg r hr1) W hW)
    have hR4_pos : (0 : ℝ) < (R : ℝ) ^ 4 := pow_pos (by exact_mod_cast hR1) 4
    have hprod_le1 : ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2 ≤ 1 := by
      have hdiv : ((F.c_R * C_ann₀) * a) / (R : ℝ) ^ 4 ≤ 1 :=
        (div_le_one hR4_pos).mpr (by linarith [haC])
      have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
      rw [one_pow] at hsq
      refine (le_of_eq ?_).trans hsq
      rw [div_pow, div_pow, mul_pow]; ring
    have hexp_128 :
        Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) *
          ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) ≤ Real.exp (128 / 255 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      calc (256 / 255 : ℝ) * (1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2
          = (128 / 255 : ℝ) * (((F.c_R * C_ann₀) / (R : ℝ) ^ 4) ^ 2 * a ^ 2) := by ring
        _ ≤ (128 / 255 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
        _ = 128 / 255 := mul_one _
    have hneg_sq : (-a) ^ 2 = a ^ 2 := by ring
    rw [hneg_sq] at hneg_rp
    have hpos_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hpos_rp.trans (mul_le_mul hexp_128 (htop_step (ht_pos R le_rfl))
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    have hneg_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp ((-a) * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hneg_rp.trans (mul_le_mul hexp_128 (htop_step (ht_neg R le_rfl))
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    have hind_good : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * |X U|))) ≤ 8 := by
      have hpt_sum : ∀ U ∈ E_all,
          Real.exp (a * |X U|) ≤ Real.exp (a * X U) + Real.exp ((-a) * X U) := fun U _ ↦ by
        rcases le_or_gt 0 (X U) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-a) * X U)]
        · rw [abs_of_neg h0, show a * (-X U) = (-a) * X U by ring]
          linarith [Real.exp_pos (a * X U)]
      have hexp_sum_cont : Continuous (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) :=
        hexp_pos_X.add hexp_neg_X
      have hmono := ymExpect4D_indicator_mono G hs (β_sc m) (cube4 M_m) hE_all_meas hE_all_meas
        (Set.Subset.refl E_all) hexp_abs hexp_sum_cont
        (fun _ _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hpt_sum
      have hind_add : E_all.indicator (fun U ↦ Real.exp (a * X U) + Real.exp ((-a) * X U)) =
          fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
            E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U := by
        funext U; by_cases hU : U ∈ E_all <;> simp [hU]
      have hsum_int : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
            (fun U ↦ E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp (a * X V'))) +
            ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
              (E_all.indicator (fun V' ↦ Real.exp ((-a) * X V'))) := by
        have hw1 := (integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_pos_X).indicator hE_all_meas
        have hw2 := (integrable_boltzmann_mul G hs (β_sc m)
          (cube4 M_m) hexp_neg_X).indicator hE_all_meas
        unfold ymExpect4D
        rw [← add_div]
        congr 1
        have hpt : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              (E_all.indicator (fun V' ↦ Real.exp (a * X V')) U +
                E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U)) =
            fun U ↦ E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) U +
              E_all.indicator (fun V' ↦
                wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) U := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU, mul_add]
        have h1 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp (a * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp (a * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        have h2 : (fun U : Link4D (cube4 M_m) → G ↦ wilsonBoltzmann4D F.wilsonPlaq (β_sc m) U *
              E_all.indicator (fun V' ↦ Real.exp ((-a) * X V')) U) =
            E_all.indicator (fun V' ↦
              wilsonBoltzmann4D F.wilsonPlaq (β_sc m) V' * Real.exp ((-a) * X V')) := by
          funext U; by_cases hU : U ∈ E_all <;> simp [hU]
        rw [hpt, h1, h2]
        exact integral_add hw1 hw2
      rw [hind_add, hsum_int] at hmono
      linarith [two_mul_exp_128_div_255_le_four]
    have htot_ball : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (fun U ↦ Real.exp (a * |X U|)) ≤ 9 := by
      rw [ymExpect4D_eq_indicator_add_compl G hs (β_sc m) (cube4 M_m) hE_all_meas hexp_abs]
      linarith [htm R hR1]
    have hann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R (plaqCubeCellField F.wilsonPlaq) 0 U) :=
      continuous_annulusCondCentred G hs (β_sc m) hψ 0
    have hE_ann_cont : Continuous (fun U : Link4D (cube4 M_m) → G ↦
        Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
      Real.continuous_exp.comp (continuous_const.mul hann_cont.abs)
    let S_sp := spanningCutSetGoodEvent4D F ε₀ M_m R
    have hind_span : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (S_sp.indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq (β_sc m) M_m R
            (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
      have hZ := wilsonPartition4D_pos G hs (β_sc m) (cube4 M_m)
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right (integral_mono_of_nonneg
        (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
          (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
        (integrable_boltzmann_mul G hs (β_sc m) (cube4 M_m) hE_ann_cont)
        (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
          (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
          (wilsonBoltzmann4D_pos _ _ U).le)) hZ.le
    have hMJ3 := ymExpect4D_exp_abs_annulusCondCentred_le G hs (β_sc m) hR1
      (ψ := plaqCubeCellField F.wilsonPlaq) 0 (hψ 0) ha
    exact ((hind_span.trans hMJ3).trans htot_ball).trans (by linarith)
  have hmgf := hC3 F hplaq hC₀_pos hM12 K β_sc (hβ_top.eventually_ge_atTop 1) hlarge
  have hoff :=
    faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
      F hℓ hC₀ hM1 huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hmgf, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2⟩

end

end Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
