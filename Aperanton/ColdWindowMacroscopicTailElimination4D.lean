/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
import Aperanton.RegionConditionalExpectation4D
import Aperanton.ColdCubeWindowCluster4D
import Aperanton.LayerReflInstances4D

/-!
# Logarithmically deeper mesoscopic cutoff `R_cut` and elimination of `M_ir` (`CWMT1`–`CWMT4`)
  (`Aperanton.ColdWindowMacroscopicTailElimination4D`)

`ShellRiccatiPotentialAndExtensiveCollarTail4D` (`W2A4`) discharged `M_bad ≤ 1` unconditionally via
`SCHF1c` (`EB3`) and reduced `hmgf` and `SCHF3c` `hoffB` to:
1. local single-shell Riccati steps on `evenCollarBandGoodEvent4D`, and
2. the macroscopic outer remainder `M_ir` at `R_cut m = dyadicConfBase M₁ m`.

On `twoLoopTorusSide M₁ K m = 2 * (2 ^ K m * dyadicConfBase M₁ m)` under `∀ᶠ m in atTop, m ≤ K m`,
the torus-to-confinement ratio `2 * 2 ^ K m ≥ 2 * 2 ^ m` grows exponentially faster than any linear
multiple `C_step * m + C_base`:
- Setting `mesoConfCutoff C_step C_base M₁ m := (C_step * m + C_base) * dyadicConfBase M₁ m`
  preserves `8 * mesoConfCutoff C_step C_base M₁ m + 8 ≤ twoLoopTorusSide M₁ K m` eventually in `m`
  for every `(C_step, C_base)`, so `EB3` still discharges `M_bad ≤ 1` all the way out to
  `mesoConfCutoff` (`CWMT1`).
- At `18 ≤ C_step` (`16 * (17 / 20) ^ 18 ≤ 12 / 13 < 1`, corresponding to
  `18 > 4 * log 2 / log (20 / 17) ≈ 17.06`), `(C_step * m + C_base)` correlation lengths of
  `17 / 20` decay crush `(R : ℝ) ^ 4 = O(16 ^ m)` down to `o(1)` (`≤ 1 / 4` eventually),
  discharging `M_ir ≤ 2` (`4 * 2 + 1 = 9 ≤ 12 ≤ M_mgf`) without raising `M_mgf` above `12`
  (`CWMT3`, `CWMT4`), while extending Riccati steps from `N_conf` to `mesoConfCutoff` adds at most
  `(256 / 255) * C_pot * η ^ 8 / β`.

## What this file proves

- `CWMT1` (`sixteen_mul_seventeen_twentieths_pow_eighteen_le`,
  `tendsto_sixteen_pow_mul_coldRate_eighteen`, `mesoConfCutoff_eight_fit_eventually`,
  `mesoConfCutoff_badTail_eventually_le_one`): `16 * (17 / 20) ^ 18 ≤ 12 / 13 < 1`, decay to `0` of
  `16 ^ m * ((17 / 20) ^ (18 * m + C_base) + (17 / 20) ^ (2 ^ m))`, eventual torus margin
  `8 * mesoConfCutoff C_step C_base M₁ m + 8 ≤ twoLoopTorusSide M₁ K m` under `m ≤ K m`, and
  unconditional `M_bad ≤ 1` out to `mesoConfCutoff`.
- `CWMT2` (`ballCondExpect_eq_regionCondExpect`, `ballCondExpect_gaugeTransform4D`,
  `ballCondExpect_plaqCubeCellField_gauge_inv`, `coldWindow_regionCondExpect_reflPair_cluster`):
  exact definitional identity `ballCondExpect = regionCondExpect (ballLinkPred ...)`, 4D gauge
  invariance of `ballCondExpect r z (plaqCubeCellField s z)`, and reflected-pair `(17 / 20)` window
  cluster decay of `regionCondExpect` under `swapDefect4D ≤ 1 / 80` via `ColdCubeWindowCluster4D`.
- `CWMT3` (`real_exp_half_le_two`, `riccati_mesoShell_step_sum_le`, `ColdCollarCondExpectDecayHyp`,
  `mesoConfCutoff_ir_mgf_eventually_le_two`): `exp (1 / 2) ≤ 2`, `(256 / 255) * C_pot * η ^ 8 / β`
  bound on the dyadic Riccati step sum above `N_conf`, and eventual `M_ir ≤ 2` discharge at
  `mesoConfCutoff C_step C_base M₁ m` (`18 ≤ C_step`) from `ColdCollarCondExpectDecayHyp` and
  `V R_top ≤ 1 / 4`.
- `CWMT4` (`spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only`): complete `M_bad`-free and
  `M_ir`-free reduction (`12 ≤ M_mgf` only) of `hmgf`, `hann_uv`, and linear-`k!` & `(k!) ^ 2`
  `hoffB` to local single-shell Riccati steps on `evenCollarBandGoodEvent4D` for
  `r < mesoConfCutoff 18 18 M₁ m` above coupling.

## What this file does not prove

- Bulk transfer-matrix spectral gap (`ColdCubeWindowCluster4D`, reflected-pair `L^2` decay in
  `CWMT2`) does not by itself prove uniform `sup_U` spherical-collar decay; the latter is isolated
  explicitly as `ColdCollarCondExpectDecayHyp`.
- Per `§9AU` (`5425a96616`), `evenCollarBandGoodEvent4D` (`EB1`) reads only links at
  `torusInfDist ≥ 2 * r + 3`, while `ballCondExpect (2 * r) 0 (g ∘ ballIncrement r (2 * r) 0 (ψ 0))`
  depends only on links at `torusInfDist ≤ 2 * r + 2` (`CL2`); hence at `V = 0` conditioning on
  `evenCollarBandGoodEvent4D` is equivalent to conditioning at every exterior `W`, and in `CWMT4`
  all genuine restriction rests on the Riccati potential `V` (where the pointwise top-scale ceiling
  `∀ U, V R_top U ≤ 1 / 4` is stronger than an integrated `ymExpect4D (exp (2 * V_top)) ≤ 2` bound;
  both the active `torusInfDist ≤ 2 * r + 2` collar-event route and the integrated Cole–Hopf Riccati
  chain route are developed in `SingleShellGoodEventSubGammaRiccati4D`).
- The local single-shell Riccati MGF step above `(β / (1 + log β)) ^ (1 / 4)` is not proved here
  and remains an explicit hypothesis of `CWMT4`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. No cold box is
proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4D

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ContinuumRungBridge4D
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
open Aperanton.RegionConditionalExpectation4D
open Aperanton.SlabTwoSliceReduction4D
open Aperanton.ColdCubeWindowCluster4D
open Aperanton.LayerReflInstances4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

/-! ## Section 1 (`CWMT1`). Logarithmically deeper mesoscopic cutoff and `M_bad ≤ 1` -/

/-- Mesoscopic cutoff `(C_step * m + C_base) * dyadicConfBase M₁ m`, growing by `C_step * m +
    C_base` confinement correlation lengths while staying exponentially smaller than
    `twoLoopTorusSide M₁ K m = 2 * 2 ^ K m * dyadicConfBase M₁ m` when `m ≤ K m`. -/
def mesoConfCutoff (C_step C_base M₁ m : ℕ) : ℕ :=
  (C_step * m + C_base) * dyadicConfBase M₁ m

/-- **`CWMT1`, rational rate pin (`sixteen_mul_seventeen_twentieths_pow_eighteen_le`).**
    Eighteen confinement lengths of `17 / 20` decay strictly beat the `16 ^ m` quartic UV radius
    factor (`18 > 4 * log 2 / log (20 / 17)`): `16 * (17 / 20) ^ 18 ≤ 12 / 13 < 1`. -/
theorem sixteen_mul_seventeen_twentieths_pow_eighteen_le :
    (16 : ℝ) * (17 / 20 : ℝ) ^ 18 ≤ 12 / 13 ∧ (12 / 13 : ℝ) < 1 := by
  constructor <;> norm_num

private lemma four_mul_le_two_pow {m : ℕ} (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  induction k with
  | zero => decide
  | succ k' ih =>
    have h16 : 16 ≤ 2 ^ (k' + 4) := by
      have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
      rw [pow_add]
      have h24 : 2 ^ 4 = 16 := by decide
      rw [h24]; omega
    rw [show k' + 1 + 4 = (k' + 4) + 1 by omega, pow_succ]
    omega

private lemma sq_le_two_pow_of_four {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  clear hm
  induction k with
  | zero => decide
  | succ k' ih =>
    have h4 := four_mul_le_two_pow (m := k' + 4) (by omega)
    rw [show k' + 1 + 4 = (k' + 4) + 1 by omega, pow_succ]
    calc (k' + 4 + 1) * (k' + 4 + 1)
        = (k' + 4) * (k' + 4) + (2 * (k' + 4) + 1) := by ring
      _ ≤ 2 ^ (k' + 4) + 2 ^ (k' + 4) := Nat.add_le_add ih (by omega)
      _ = 2 ^ (k' + 4) * 2 := by omega

private lemma eighteen_mul_le_two_pow {m : ℕ} (hm : 8 ≤ m) : 18 * m ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  induction k with
  | zero => decide
  | succ k' ih =>
    have h256 : 256 ≤ 2 ^ (k' + 8) := by
      have h1 : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by decide)
      rw [pow_add]
      have h28 : 2 ^ 8 = 256 := by decide
      rw [h28]; omega
    rw [show k' + 1 + 8 = (k' + 8) + 1 by omega, pow_succ]
    omega

/-- **`CWMT1`, asymptotic rate squeeze (`tendsto_sixteen_pow_mul_coldRate_eighteen`).**
    Both `(16 : ℝ) ^ m * (17 / 20) ^ (18 * m + C_base)` and `(16 : ℝ) ^ m * (17 / 20) ^ (2 ^ m)`
    converge to `0` as `m → ∞`. -/
theorem tendsto_sixteen_pow_mul_coldRate_eighteen (C_base : ℕ) :
    Tendsto (fun m : ℕ ↦
      (16 : ℝ) ^ m * ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m)))
      atTop (𝓝 0) := by
  have h12_0 : Tendsto (fun m : ℕ ↦ (2 : ℝ) * (12 / 13 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 12 / 13)
        (by norm_num : (12 / 13 : ℝ) < 1)).const_mul 2
  refine squeeze_zero' ?_ ?_ h12_0
  · exact Eventually.of_forall fun m ↦ by positivity
  · filter_upwards [eventually_ge_atTop 8] with m hm
    have hp1 : (17 / 20 : ℝ) ^ (18 * m + C_base) ≤ (17 / 20 : ℝ) ^ (18 * m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp2 : (17 / 20 : ℝ) ^ (2 ^ m) ≤ (17 / 20 : ℝ) ^ (18 * m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (eighteen_mul_le_two_pow hm)
    have hprod : (16 : ℝ) ^ m * (17 / 20 : ℝ) ^ (18 * m) ≤ (12 / 13 : ℝ) ^ m := by
      have heq : (16 : ℝ) ^ m * (17 / 20 : ℝ) ^ (18 * m) =
          ((16 : ℝ) * (17 / 20 : ℝ) ^ 18) ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm 18 m]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity)
        sixteen_mul_seventeen_twentieths_pow_eighteen_le.1 m
    have hadd : (17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m) ≤
        2 * (17 / 20 : ℝ) ^ (18 * m) := by linarith
    calc (16 : ℝ) ^ m * ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m))
        ≤ (16 : ℝ) ^ m * (2 * (17 / 20 : ℝ) ^ (18 * m)) :=
          mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = 2 * ((16 : ℝ) ^ m * (17 / 20 : ℝ) ^ (18 * m)) := by ring
      _ ≤ 2 * (12 / 13 : ℝ) ^ m := mul_le_mul_of_nonneg_left hprod (by norm_num)

/-- **`CWMT1`, torus margin (`mesoConfCutoff_eight_fit_eventually`).**
    Whenever `m ≤ K m` eventually, `8 * mesoConfCutoff C_step C_base M₁ m + 8 ≤
    twoLoopTorusSide M₁ K m` holds eventually for every `(C_step, C_base : ℕ)`. -/
theorem mesoConfCutoff_eight_fit_eventually
    (C_step C_base M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}
    (hK : ∀ᶠ m : ℕ in atTop, m ≤ K m) :
    ∀ᶠ m : ℕ in atTop, 8 * mesoConfCutoff C_step C_base M₁ m + 8 ≤ twoLoopTorusSide M₁ K m := by
  let M₀ : ℕ := max 4 (4 * C_step + 4 * C_base + 4)
  filter_upwards [hK, eventually_ge_atTop M₀] with m hmK hm0
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm0
  have hm_lin : 4 * C_step + 4 * C_base + 4 ≤ m := le_trans (le_max_right _ _) hm0
  have hsq : m * m ≤ 2 ^ m := sq_le_two_pow_of_four hm4
  have h2K : 2 ^ m ≤ 2 ^ K m := Nat.pow_le_pow_right (by decide) hmK
  have hN_ge1 : 1 ≤ dyadicConfBase M₁ m :=
    Nat.mul_pos (pow_pos two_pos m) (Nat.pos_of_ne_zero (NeZero.ne M₁))
  have hlin_sq : 8 * (C_step * m + C_base) + 8 ≤ 2 * (m * m) := by nlinarith
  have hlin_2K : 8 * (C_step * m + C_base) + 8 ≤ 2 * 2 ^ K m :=
    hlin_sq.trans (Nat.mul_le_mul_left 2 (hsq.trans h2K))
  unfold mesoConfCutoff twoLoopTorusSide
  nlinarith

/-- **`CWMT1`, unconditional `M_bad ≤ 1` out to `mesoConfCutoff`
    (`mesoConfCutoff_badTail_eventually_le_one`).**
    Composing `mesoConfCutoff_eight_fit_eventually` with `EB3`
    (`evenCollarBand_dyadic_badTail_eventually_le_one`) discharges `M_bad ≤ 1` for all `1 ≤ R`
    along any `Tendsto β_sc atTop atTop` when `m ≤ K m` eventually. -/
theorem mesoConfCutoff_badTail_eventually_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {C_sh δ_band : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_band)
    (C_step C_base : ℕ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : ∀ᶠ m : ℕ in atTop, m ≤ K m)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (mesoConfCutoff C_step C_base M₁ m)),
          evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F.wilsonPlaq)|))) ≤ 1 :=
  evenCollarBand_dyadic_badTail_eventually_le_one F hC_sh hδ hβ_top
    (mesoConfCutoff C_step C_base M₁) (mesoConfCutoff_eight_fit_eventually C_step C_base M₁ hK)

/-! ## Section 2 (`CWMT2`). Gauge invariance of `ballCondExpect` and `CW` window cluster decay -/

/-- **`CWMT2`, first part (`ballCondExpect_eq_regionCondExpect`).**
    `ballCondExpect` on `cube4 M` is definitionally `regionCondExpect` for `ballLinkPred M r z`. -/
theorem ballCondExpect_eq_regionCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ) (z : Site4D (cube4 M))
    (Φ : (Link4D (cube4 M) → G) → ℝ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W =
      regionCondExpect G s β (ballLinkPred M r z) Φ W := rfl

/-- **`CWMT2`, second part (`ballCondExpect_gaugeTransform4D`).**
    Gauge covariance of `ballCondExpect` for any class function `s` (`RC7`). -/
theorem ballCondExpect_gaugeTransform4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ) (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (γ : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ (gaugeTransform4D γ W) =
      ballCondExpect G s β M r z (fun U ↦ Φ (gaugeTransform4D γ U)) W :=
  regionCondExpect_gaugeTransform4D G hs hs_conj β (ballLinkPred M r z) hΦ γ W

/-- **`CWMT2`, third part (`ballCondExpect_plaqCubeCellField_gauge_inv`).**
    For any continuous class function `s`, `ballCondExpect G s β M r z (plaqCubeCellField s x)` is
    4D lattice gauge-invariant (`RC7` + `RI1`). -/
theorem ballCondExpect_plaqCubeCellField_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_class : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ) (z x : Site4D (cube4 M))
    (γ : Site4D (cube4 M) → G) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z (plaqCubeCellField s x) (gaugeTransform4D γ W) =
      ballCondExpect G s β M r z (plaqCubeCellField s x) W := by
  rw [ballCondExpect_gaugeTransform4D G hs hs_class β r z (continuous_plaqCubeCellField hs x) γ W]
  have hgi : (fun U : Link4D (cube4 M) → G ↦ plaqCubeCellField s x (gaugeTransform4D γ U)) =
      plaqCubeCellField s x := funext fun U ↦ plaqCubeCellField_gauge_inv_of_conj hs_class x γ U
  rw [hgi]

/-- **`CWMT2`, fourth part (`coldWindow_regionCondExpect_reflPair_cluster`).**
    Direct composition of `RegionConditionalExpectation4D` (`RC2`, `RC3`, `RC6`, `RC7`) with
    `ColdCubeWindowCluster4D.coldCube_window_variance_cluster` (`CW`): under one cold box
    `swapDefect4D G (charPlaq G R_rep) β N₀ ≤ 1 / 80`, the conditional expectation over any region
    `P` whose 1-plaquette closure lies in `slabClosed (k₀' + 1) w` satisfies the `(17 / 20)`
    reflected-pair cluster inequality on `cons4 (2 * M) (fun _ ↦ 2 * M)` (`M = 2 ^ k * N₀`). -/
theorem coldWindow_regionCondExpect_reflPair_cluster
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R_rep : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R_rep) β N₀ ≤ 1 / 80)
    (k M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} (hw : 1 ≤ w) {C : ℝ}
    (P : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → Prop) [DecidablePred P]
    (hPQ : ∀ p : Plaquette4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      plaqReads P p → plaqInside (slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w) p)
    {Φ : (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ}
    (hΦ : Continuous Φ)
    (hΦ_gauge : ∀ (γ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      Φ (gaugeTransform4D γ U) = Φ U)
    (hΦ_slab : ∀ U₁ U₂ : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w e → U₁ e = U₂ e) → Φ U₁ = Φ U₂)
    (hC : ∀ U, |Φ U| ≤ C) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    let F_cond := regionCondExpect G (charPlaq G R_rep) β P Φ
    |ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (fun U ↦ F_cond (reflLinkConfig0 U) * F_cond (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) F_cond ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (fun U ↦ F_cond (reflLinkConfig0 U) * F_cond U) -
            ymExpect4D G (charPlaq G R_rep) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              F_cond ^ 2) 0 +
        12 * C ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have hs : Continuous (charPlaq G R_rep) := continuous_charPlaq G R_rep
  let F_cond := regionCondExpect G (charPlaq G R_rep) β P Φ
  have hFc : Continuous F_cond := (continuous_regionCondExpect G hs β P hΦ).2
  have hFg : ∀ (γ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      F_cond (gaugeTransform4D γ U) = F_cond U := fun γ U ↦ by
    dsimp only [F_cond]
    rw [regionCondExpect_gaugeTransform4D G hs (charPlaq_conj G R_rep) β P hΦ γ U]
    have hgi : (fun V ↦ Φ (gaugeTransform4D γ V)) = Φ := funext fun V ↦ hΦ_gauge γ V
    rw [hgi]
  have hFl : ∀ U₁ U₂ : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G,
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w e → U₁ e = U₂ e) →
      F_cond U₁ = F_cond U₂ := fun U₁ U₂ hU ↦
    regionCondExpect_congr_closure G (charPlaq G R_rep) β P hPQ hΦ_slab fun e hQ _ ↦ hU e hQ
  have hFb : ∀ U, |F_cond U| ≤ C := fun U ↦ abs_regionCondExpect_le G hs β P hΦ hC U
  exact coldCube_window_variance_cluster G R_rep hβ hN₀ hcold k M hM hw hFc hFg hFl hFb j g' hL hg'

/-! ## Section 3 (`CWMT3`). Mesoscopic Riccati tail extension and `M_ir ≤ 2` discharge -/

private lemma geom_sum_256_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 256 : ℝ) ^ j ≤ 256 / 255 := by
  have hid : (∑ j ∈ Finset.range m, (1 / 256 : ℝ) ^ j) * (1 - 1 / 256) =
      1 - (1 / 256 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hpow : 0 ≤ (1 / 256 : ℝ) ^ m := by positivity
  linarith

/-- **`CWMT3`, arithmetic pin (`real_exp_half_le_two`).**
    `Real.exp (1 / 2) ≤ 2` (`4 * 2 + 1 = 9 ≤ 12`). -/
theorem real_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h hexp_pos.le
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  linarith

/-- **`CWMT3`, Riccati extension sum (`riccati_mesoShell_step_sum_le`).**
    For `1 ≤ R`, `(R : ℝ) ≤ η * N_conf`, `1 ≤ N_conf`, `0 ≤ C_pot`, and `0 < β`, extending the
    dyadic Riccati shell sum across any number `K_st` of shells above `N_conf`
    (`N_conf ≤ 2 ^ j * R`) adds at most `(256 / 255) * C_pot * η ^ 8 / β` (`= O(η ^ 8 / β)`). -/
theorem riccati_mesoShell_step_sum_le
    {R N_conf : ℕ} (_hR : 1 ≤ R) (hN : 1 ≤ N_conf)
    {η C_pot β : ℝ} (_hη : 0 ≤ η) (hRη : (R : ℝ) ≤ η * (N_conf : ℝ))
    (hC : 0 ≤ C_pot) (hβ : 0 < β) (K_st : ℕ) :
    ∑ j ∈ (Finset.range K_st).filter (fun j ↦ N_conf ≤ 2 ^ j * R),
        C_pot * (R : ℝ) ^ 8 / (β * ((2 ^ j * R : ℕ) : ℝ) ^ 8) ≤
      (256 / 255 : ℝ) * C_pot * η ^ 8 / β := by
  let S := (Finset.range K_st).filter (fun j ↦ N_conf ≤ 2 ^ j * R)
  by_cases hS : S.Nonempty
  · let j₀ := S.min' hS
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
    have hj₀_ge : N_conf ≤ 2 ^ j₀ * R := (Finset.mem_filter.mp hj₀_mem).2
    have hN_pos : (0 : ℝ) < (N_conf : ℝ) := by exact_mod_cast hN
    have hN8_pos : (0 : ℝ) < (N_conf : ℝ) ^ 8 := pow_pos hN_pos 8
    have hR8 : (R : ℝ) ^ 8 ≤ η ^ 8 * (N_conf : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRη 8
      rwa [mul_pow] at h1
    have hterm : ∀ j ∈ S,
        C_pot * (R : ℝ) ^ 8 / (β * ((2 ^ j * R : ℕ) : ℝ) ^ 8) ≤
          (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ (j - j₀) := by
      intro j hj
      have hj_ge : j₀ ≤ j := Finset.min'_le S j hj
      have hsplit : 2 ^ j * R = 2 ^ (j - j₀) * (2 ^ j₀ * R) := by
        rw [← Nat.mul_assoc, ← pow_add, show (j - j₀) + j₀ = j by omega]
      have hden_nat : 2 ^ (j - j₀) * N_conf ≤ 2 ^ j * R := by
        rw [hsplit]
        exact Nat.mul_le_mul_left (2 ^ (j - j₀)) hj₀_ge
      have hden_real : ((2 ^ (j - j₀) : ℝ) * (N_conf : ℝ)) ^ 8 ≤ ((2 ^ j * R : ℕ) : ℝ) ^ 8 := by
        have hcast : (2 ^ (j - j₀) : ℝ) * (N_conf : ℝ) ≤ ((2 ^ j * R : ℕ) : ℝ) := by
          exact_mod_cast hden_nat
        exact pow_le_pow_left₀ (by positivity) hcast 8
      have h256 : ((2 ^ (j - j₀) : ℝ) * (N_conf : ℝ)) ^ 8 =
          (256 : ℝ) ^ (j - j₀) * (N_conf : ℝ) ^ 8 := by
        rw [mul_pow, ← pow_mul]
        have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
        rw [show (j - j₀) * 8 = 8 * (j - j₀) by ring, pow_mul, h28]
      rw [h256] at hden_real
      have hden_pos : 0 < β * ((256 : ℝ) ^ (j - j₀) * (N_conf : ℝ) ^ 8) := by positivity
      calc C_pot * (R : ℝ) ^ 8 / (β * ((2 ^ j * R : ℕ) : ℝ) ^ 8)
          ≤ C_pot * (η ^ 8 * (N_conf : ℝ) ^ 8) /
              (β * ((256 : ℝ) ^ (j - j₀) * (N_conf : ℝ) ^ 8)) := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR8 hC) hden_pos
              (mul_le_mul_of_nonneg_left hden_real hβ.le)
        _ = (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ (j - j₀) := by
            rw [one_div_pow]
            field_simp
    have hsum1 := Finset.sum_le_sum hterm
    have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ - j₀ = j₂ - j₀ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₀ ≤ j₁ := Finset.min'_le S j₁ hj₁
      have h2 : j₀ ≤ j₂ := Finset.min'_le S j₂ hj₂
      omega
    have himg_sub : S.image (fun j ↦ j - j₀) ⊆ Finset.range K_st := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
      have hj_lt : j < K_st := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by omega)
    have himg_eq : ∑ j ∈ S, (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ (j - j₀) =
        ∑ d ∈ S.image (fun j ↦ j - j₀), (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ d :=
      (Finset.sum_image (f := fun d : ℕ ↦ (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ d) hinj).symm
    have hsub_le : ∑ d ∈ S.image (fun j ↦ j - j₀), (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ d ≤
        ∑ d ∈ Finset.range K_st, (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    calc ∑ j ∈ S, C_pot * (R : ℝ) ^ 8 / (β * ((2 ^ j * R : ℕ) : ℝ) ^ 8)
        ≤ ∑ d ∈ Finset.range K_st, (C_pot * η ^ 8 / β) * (1 / 256 : ℝ) ^ d :=
          hsum1.trans (himg_eq.trans_le hsub_le)
      _ = (C_pot * η ^ 8 / β) * ∑ d ∈ Finset.range K_st, (1 / 256 : ℝ) ^ d := by
          rw [← Finset.mul_sum]
      _ ≤ (C_pot * η ^ 8 / β) * (256 / 255 : ℝ) :=
          mul_le_mul_of_nonneg_left (geom_sum_256_le K_st) (by positivity)
      _ = (256 / 255 : ℝ) * C_pot * η ^ 8 / β := by ring
  · change ∑ j ∈ S, C_pot * (R : ℝ) ^ 8 / (β * ((2 ^ j * R : ℕ) : ℝ) ^ 8) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-- **Cold-collar conditional expectation decay hypothesis (`ColdCollarCondExpectDecayHyp`).**
    Along `(M₁, K, β_sc)`, at radii `r < twoLoopTorusSide M₁ K m / 4` well inside the quarter-torus,
    `ballCondExpect r 0 (plaqCubeCellField F.wilsonPlaq 0)` relaxes toward `fieldMean` at the
    `17 / 20` cold-box rate `(17 / 20) ^ (r / dyadicConfBase M₁ m) + (17 / 20) ^ (2 ^ K m)`. -/
def ColdCollarCondExpectDecayHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (C_cl : ℝ) : Prop :=
  0 ≤ C_cl ∧
  ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, r < twoLoopTorusSide M₁ K m / 4 →
    ∀ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      |ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
          (plaqCubeCellField F.wilsonPlaq 0) U -
        fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F.wilsonPlaq)| ≤
      C_cl * ((17 / 20 : ℝ) ^ ((r : ℝ) / (dyadicConfBase M₁ m : ℝ)) +
        (17 / 20 : ℝ) ^ (2 ^ K m))

private lemma ymExpect4D_le_const_loc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} {B : ℝ} (hf0 : ∀ U, 0 ≤ f U) (hfB : ∀ U, f U ≤ B) :
    ymExpect4D G s β N f ≤ B := by
  have hwB := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hwB_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G N) :=
    hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hmono : ∫ U, wilsonBoltzmann4D s β U * f U ∂(linkHaar4D G N) ≤
      ∫ U, wilsonBoltzmann4D s β U * B ∂(linkHaar4D G N) :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hf0 U))
      (hwB_int.mul_const B)
      (Eventually.of_forall fun U ↦
        mul_le_mul_of_nonneg_left (hfB U) (wilsonBoltzmann4D_pos s β U).le)
  rw [integral_mul_const] at hmono
  unfold ymExpect4D
  have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
  change _ ≤ (wilsonPartition4D G s β N * B) / wilsonPartition4D G s β N at hdiv
  rwa [mul_div_cancel_left₀ B hZ_pos.ne'] at hdiv

/-- **`CWMT3`, macroscopic `M_ir ≤ 2` discharge (`mesoConfCutoff_ir_mgf_eventually_le_two`).**
    For `18 ≤ C_step` and any `C_base : ℕ`, under `m ≤ K m` eventually and
    `ColdCollarCondExpectDecayHyp`, at
    `R_top = 2 ^ dyadicStepsTo R hR1 (mesoConfCutoff C_step C_base M₁ m) * R` every UV-window
    radius `(R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16`, every `|t| * C_sh ≤ R ^ 4`, and every
    potential with `V R_top U ≤ 1 / 4` satisfies `ymExpect4D (exp (t * (κ_{R_top} - μ) + V R_top))
    ≤ 2` eventually in `m`. -/
theorem mesoConfCutoff_ir_mgf_eventually_le_two
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_sh δ_uv C_cl : ℝ} (hℓ : 0 < ℓ_conf) (hC_sh : 0 < C_sh) (hδ_nn : 0 ≤ δ_uv)
    {C_step : ℕ} (hstep : 18 ≤ C_step) (C_base : ℕ)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : ∀ᶠ m : ℕ in atTop, m ≤ K m)
    {β_sc : ℕ → ℝ} (hdecay : ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ (V_top : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ U, V_top U ≤ 1 / 4) →
        ∀ {t : ℝ}, |t| * C_sh ≤ (R : ℝ) ^ 4 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ Real.exp (t * (ballCondExpect G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (2 ^ dyadicStepsTo R hR1 (mesoConfCutoff C_step C_base M₁ m) * R) 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F.wilsonPlaq)) + V_top U)) ≤ 2 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  obtain ⟨hCcl_nn, hdec_ev⟩ := hdecay
  let η : ℝ := δ_uv / (16 * ℓ_conf)
  have hη_nn : 0 ≤ η := div_nonneg hδ_nn (by positivity)
  let K_amp : ℝ := C_sh⁻¹ * (η * (M₁ : ℝ)) ^ 4 * C_cl
  have hzero : Tendsto (fun m : ℕ ↦
      K_amp * ((16 : ℝ) ^ m *
        ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_sixteen_pow_mul_coldRate_eighteen C_base).const_mul K_amp
  let m_η : ℕ := Nat.ceil η + 1
  filter_upwards [hK, mesoConfCutoff_eight_fit_eventually C_step C_base M₁ hK, hdec_ev,
    hzero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop m_η] with m hmK hfit hdec_m hquarter hm_ceil R hR1 hRa V_top hV_le
  intro t ht
  let M_m : ℕ := twoLoopTorusSide M₁ K m
  let N_m : ℕ := dyadicConfBase M₁ m
  let R_cut : ℕ := mesoConfCutoff C_step C_base M₁ m
  let K_st : ℕ := dyadicStepsTo R hR1 R_cut
  let R_top : ℕ := 2 ^ K_st * R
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
  have hR_lt_cut : R < R_cut := by
    have hη_lt : η < ((C_step * m + C_base : ℕ) : ℝ) := by
      have hceil : η < ((Nat.ceil η + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil η]
      have hm_nat : Nat.ceil η + 1 ≤ C_step * m + C_base := by
        have h1 : m_η ≤ m := hm_ceil
        have h2 : m ≤ C_step * m := Nat.le_mul_of_pos_left m (by omega)
        dsimp [m_η] at h1
        omega
      exact hceil.trans_le (Nat.cast_le.mpr hm_nat)
    have hlt_real : (R : ℝ) < (R_cut : ℝ) := by
      calc (R : ℝ) ≤ η * (N_m : ℝ) := hR_le_ηN
        _ < ((C_step * m + C_base : ℕ) : ℝ) * (N_m : ℝ) :=
            mul_lt_mul_of_pos_right hη_lt hN_pos
        _ = (R_cut : ℝ) := by dsimp [R_cut, mesoConfCutoff, N_m]; push_cast; ring
    exact_mod_cast hlt_real
  have hKst_pos : 1 ≤ K_st := by
    by_contra h0
    have hK0 : K_st = 0 := by omega
    have hge := cutoff_le_two_pow_dyadicStepsTo hR1 R_cut
    change R_cut ≤ 2 ^ K_st * R at hge
    rw [hK0, pow_zero, one_mul] at hge
    omega
  have hRtop_lt_2cut : R_top < 2 * R_cut := by
    have hprev := two_pow_lt_cutoff_of_lt_dyadicStepsTo hR1
      (j := K_st - 1) (R_cut := R_cut) (by omega)
    have hsplit : R_top = 2 * (2 ^ (K_st - 1) * R) := by
      dsimp [R_top]
      rw [← Nat.mul_assoc, ← pow_succ', show K_st - 1 + 1 = K_st by omega]
    rw [hsplit]
    omega
  have hRtop_lt_quarter : R_top < M_m / 4 := by
    change 8 * R_cut + 8 ≤ M_m at hfit
    omega
  have hRtop_ge_cut : R_cut ≤ R_top := cutoff_le_two_pow_dyadicStepsTo hR1 R_cut
  have hexp_ge : ((18 * m + C_base : ℕ) : ℝ) ≤ (R_top : ℝ) / (N_m : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have hstep_ge : (18 * m + C_base) * N_m ≤ R_top := by
      calc (18 * m + C_base) * N_m
          ≤ (C_step * m + C_base) * N_m :=
            Nat.mul_le_mul_right N_m (Nat.add_le_add_right (Nat.mul_le_mul_right m hstep) C_base)
        _ = R_cut := rfl
        _ ≤ R_top := hRtop_ge_cut
    exact_mod_cast hstep_ge
  have hrpow_le : (17 / 20 : ℝ) ^ ((R_top : ℝ) / (N_m : ℝ)) ≤
      (17 / 20 : ℝ) ^ (18 * m + C_base) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 17 / 20)
      (by norm_num : (17 / 20 : ℝ) ≤ 1) hexp_ge
    rwa [Real.rpow_natCast] at h1
  have h2K_le : (17 / 20 : ℝ) ^ (2 ^ K m) ≤ (17 / 20 : ℝ) ^ (2 ^ m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by decide) hmK)
  have ht_le : |t| ≤ C_sh⁻¹ * (η * (M₁ : ℝ)) ^ 4 * (16 : ℝ) ^ m := by
    have ht1 : |t| ≤ C_sh⁻¹ * (R : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hC_sh.le)
      rwa [← mul_assoc, mul_comm C_sh⁻¹ (|t|), mul_assoc, inv_mul_cancel₀ hC_sh.ne',
        mul_one] at hmul
    have hR4 : (R : ℝ) ^ 4 ≤ (η * (M₁ : ℝ)) ^ 4 * (16 : ℝ) ^ m := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_ηN 4
      have hN_eq : (N_m : ℝ) = (2 : ℝ) ^ m * (M₁ : ℝ) := by
        dsimp [N_m, dyadicConfBase]; push_cast; ring
      rw [hN_eq] at hpow
      refine hpow.trans_eq ?_
      have h16 : ((2 : ℝ) ^ m) ^ 4 = (16 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 4, pow_mul]; norm_num
      rw [mul_pow, mul_pow, h16]; ring
    calc |t| ≤ C_sh⁻¹ * (R : ℝ) ^ 4 := ht1
      _ ≤ C_sh⁻¹ * ((η * (M₁ : ℝ)) ^ 4 * (16 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hR4 (inv_nonneg.mpr hC_sh.le)
      _ = C_sh⁻¹ * (η * (M₁ : ℝ)) ^ 4 * (16 : ℝ) ^ m := by ring
  refine ymExpect4D_le_const_loc G hs (β_sc m) (cube4 M_m)
    (fun _ ↦ (Real.exp_pos _).le) fun U ↦ ?_
  have hcol := hdec_m R_top hRtop_lt_quarter U
  have hprod_le : |t * (ballCondExpect G F.wilsonPlaq (β_sc m) M_m R_top 0
        (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq))| ≤
      1 / 4 := by
    rw [abs_mul]
    have hsum_le : C_cl * ((17 / 20 : ℝ) ^ ((R_top : ℝ) / (N_m : ℝ)) +
          (17 / 20 : ℝ) ^ (2 ^ K m)) ≤
        C_cl * ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m)) :=
      mul_le_mul_of_nonneg_left (add_le_add hrpow_le h2K_le) hCcl_nn
    calc |t| * |ballCondExpect G F.wilsonPlaq (β_sc m) M_m R_top 0
            (plaqCubeCellField F.wilsonPlaq 0) U -
          fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)|
        ≤ (C_sh⁻¹ * (η * (M₁ : ℝ)) ^ 4 * (16 : ℝ) ^ m) *
            (C_cl * ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m))) :=
          mul_le_mul ht_le (hcol.trans hsum_le) (abs_nonneg _) (by positivity)
      _ = K_amp * ((16 : ℝ) ^ m *
            ((17 / 20 : ℝ) ^ (18 * m + C_base) + (17 / 20 : ℝ) ^ (2 ^ m))) := by
          dsimp [K_amp]; ring
      _ ≤ 1 / 4 := hquarter
  have hlin_le : t * (ballCondExpect G F.wilsonPlaq (β_sc m) M_m R_top 0
        (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)) +
      V_top U ≤ 1 / 2 := by
    have h1 := le_abs_self (t * (ballCondExpect G F.wilsonPlaq (β_sc m) M_m R_top 0
      (plaqCubeCellField F.wilsonPlaq 0) U -
      fieldMean F.wilsonPlaq (β_sc m) (cube4 M_m) (plaqCubeCellField F.wilsonPlaq)))
    linarith [hV_le U]
  exact (Real.exp_le_exp.mpr hlin_le).trans real_exp_half_le_two

/-! ## Section 4 (`CWMT4`). Complete `M_bad`-free and `M_ir`-free reduction (`12 ≤ M_mgf` only) -/

/-- **`CWMT4` (`spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only`).**
    Complete elimination of BOTH `M_bad` (`≤ 1` via `CWMT1`) AND `M_ir` (`≤ 2` via `CWMT3`, giving
    `4 * 2 + 1 = 9 ≤ 12 ≤ M_mgf`): under `m ≤ K m` eventually, `Tendsto β_sc atTop atTop`, and
    `ColdCollarCondExpectDecayHyp`, `hmgf`, `hann_uv`, and both linear-`k!` and `(k!) ^ 2` `hoffB`
    (`SCHF3c`) follow SOLELY from the local single-shell Riccati step on
    `evenCollarBandGoodEvent4D` for `r < mesoConfCutoff 18 18 M₁ m` above coupling. -/
theorem spanningCutSet_hmgf_and_hoffB_of_mesoBandRiccatiShells_only
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_cl : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, (∀ᶠ m : ℕ in atTop, m ≤ K m) →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ U, V (2 ^ dyadicStepsTo R hR1 (mesoConfCutoff 18 18 M₁ m) * R) U ≤ 1 / 4) ∧
            (∀ r : ℕ, R ≤ r → r < mesoConfCutoff 18 18 M₁ m →
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
                ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W))) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) ∧
        (let C_lin := 2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ));
          1 ≤ C_lin ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
          (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              |siteCorr F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F
                  (canonicalCubeScale F.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
                C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) := by
  obtain ⟨A_G, hAG, hC3⟩ :=
    spanningCutSet_hmgf_of_radii_above_coupling L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_cl}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band {M₁} _ {K} hK_ev {β_sc} hβ_top hdecay hriccati ↦ ?_⟩
  have hK_top : Tendsto K atTop atTop :=
    tendsto_atTop_mono' atTop hK_ev tendsto_id
  have hC₀_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  have hM1 : 1 ≤ M_mgf := by linarith
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcR : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀_pos
  have hfit := mesoConfCutoff_eight_fit_eventually 18 18 M₁ hK_ev
  have htail := mesoConfCutoff_badTail_eventually_le_one F hcR hδ_band 18 18
    (M₁ := M₁) hK_ev hβ_top
  have hMir2 := mesoConfCutoff_ir_mgf_eventually_le_two F hℓ hcR huv_pos.le
    (le_refl 18) 18 hK_ev hdecay
  have hlarge : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ, 1 ≤ R →
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
    filter_upwards [hriccati, htail, hMir2, hfit] with m hm htm hirm hfit_m R hR1 hbig hRa
    let M_m : ℕ := twoLoopTorusSide M₁ K m
    let R_cut : ℕ := mesoConfCutoff 18 18 M₁ m
    let K_st : ℕ := dyadicStepsTo R hR1 R_cut
    let a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    obtain ⟨V, hV_cont, hV0, hVtop, hshell⟩ := hm R hR1 hbig hRa
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hcR.le) (by positivity)
    have haC : a * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 := by
      dsimp [a]; rw [mul_right_comm, inv_mul_cancel₀ hcR.ne', one_mul]
    have hψ : ∀ z : Site4D (cube4 M_m), Continuous (plaqCubeCellField F.wilsonPlaq z) :=
      fun z ↦ continuous_plaqCubeCellField hs z
    let E_sh : ℕ → Set (Link4D (cube4 M_m) → G) :=
      fun r ↦ evenCollarBandGoodEvent4D F δ_band M_m r
    have hE_meas : ∀ r : ℕ, R ≤ r → r < R_cut → MeasurableSet (E_sh r) :=
      fun r _ _ ↦ (evenCollarBandGoodEvent4D_open_exterior_and_constField_excl F δ_band).2.1
    have hE_ext : ∀ r : ℕ, R ≤ r → r < R_cut → ∀ U₁ U₂ : Link4D (cube4 M_m) → G,
        (∀ e : Link4D (cube4 M_m), ¬ ballLinkPred M_m (2 * r) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r) := fun r hr1 hr2 ↦ by
      change 8 * R_cut + 8 ≤ M_m at hfit_m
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
    have hpos_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 (hψ 0) c_mean (F.c_R * C_ann₀) a V hV_cont hV0 E_sh hE_meas hE_ext
      (fun r hr1 hr2 W hW ↦ hshell r hr1 hr2 (ht_pos r hr1) W hW)
    have hneg_rp := ymExpect4D_indicator_dyadic_riccati_mgf_to_cutoff G hs (β_sc m)
      (R_cut := R_cut) hR1 0 (hψ 0) c_mean (F.c_R * C_ann₀) (-a) V hV_cont hV0 E_sh hE_meas hE_ext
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
    dsimp only at hpos_rp hneg_rp
    rw [hneg_sq] at hneg_rp
    have hpos_ir := hirm R hR1 hRa (V (2 ^ K_st * R)) hVtop (ht_pos R le_rfl)
    have hneg_ir := hirm R hR1 hRa (V (2 ^ K_st * R)) hVtop (ht_neg R le_rfl)
    have hpos_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp (a * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hpos_rp.trans (mul_le_mul hexp_128 hpos_ir
        (ymExpect4D_nonneg G hs (β_sc m) (cube4 M_m) fun _ ↦ (Real.exp_pos _).le)
        (Real.exp_pos _).le)
    have hneg_top : ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 M_m)
        (E_all.indicator (fun U ↦ Real.exp ((-a) * X U))) ≤ Real.exp (128 / 255 : ℝ) * 2 :=
      hneg_rp.trans (mul_le_mul hexp_128 hneg_ir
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

end Aperanton.ColdWindowMacroscopicTailElimination4D
