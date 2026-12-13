/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D
import Aperanton.PlaquetteSliceCumulant4D

/-!
# Under a gauge-invariant weight the law of one link is Haar measure; the floor of a Herbst
  constant for a single-link observable
  (`Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D`, `SLH1`–`SLH4`)

Staked before the first compile in
`STDLIB/build/aperanton/exothen2/unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`, section 12
(commit `8b12053cdf`).

`(UNB)` is not proved. `(A)` is not proved. Nothing here proves either.

## Why

`SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D` (row `SCWB3`) gives a moment bound on
`ymExpect4D` under a Herbst premise `hlsi_ext` whose constant is `L_lip ^ 2 / κ` with
`κ = kappaPureUVBE … a β`, a number that grows with the coupling. This file tests the SHAPE of
that premise on the simplest observables, the functions of ONE link.

## What this file proves

1. **`SLH1`.** For every compact group, every box and every link `e` whose two endpoints differ:
   - `weighted_link_right_translate`: for a gauge-invariant function `w` of the configuration,
     `∫ w U * φ (U e * h) = ∫ w U * φ (U e)` for every `φ` and every `h` (one gauge change at the
     far endpoint of the link; no regularity is asked);
   - `weighted_link_marginal_eq_haar`: for continuous `w` and `φ`,
     `∫ w U * φ (U e) = (∫ w U) * ∫ φ` with the last integral over `probHaar G`;
   - `ymExpect4D_link_eq_haar`: for a continuous class function `s` and every coupling,
     `ymExpect4D G s β N (fun U ↦ φ (U e)) = ∫ φ` over `probHaar G`.
2. **`SLH2`** (`sq_integral_le_of_mgf_le`). For a continuous `F` on the group and a real `σ2`: if
   `∫ exp (t * F) ≤ exp (σ2 * t ^ 2 / 2)` over `probHaar G` for every `t`, then `∫ F ^ 2 ≤ σ2`.
3. **`SLH3`** (`herbst_constant_ge_haar_sq_of_single_link`,
   `su2ConvexWilson_herbst_premise_single_link_floor`,
   `su2ConvexWilson_herbst_premise_false_of_small_constant`). If the Herbst premise of `SCWB3`
   holds for the observable `fun U ↦ F (U e)` of a continuous `F` with Haar mean zero, with the
   constant `L_lip ^ 2 / κ`, then `∫ F ^ 2 ≤ L_lip ^ 2 / κ` over Haar measure. With
   `κ = kappaPureUVBE … a β`: once `L_lip ^ 2 < κ * ∫ F ^ 2` the premise is false.
4. **`SLH4`** (`su2ConvexWilson_herbst_premise_false_for_trace_of_one_link`). The instance
   `F = charPlaq SU2Group su2FundRep` (Haar mean `0`, Haar second moment `1`): the premise for
   the trace of one link is false as soon as `L_lip ^ 2 < kappaPureUVBE … a β`.

## What this file does not prove

- It says nothing of a gauge-invariant observable such as the dipole of a tent. For those the
  evidence is a reading of the free field
  (`STDLIB/build/aperanton/exothen2/unify/agy/desk/DIPOLE_VARIANCE_STAKE.md`).
- It does not touch the theorems of `SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D`: they are
  true conditional statements. What is shown is that their premise is not a property of the
  whole lattice measure in the coordinates of the links: along a gauge orbit the measure is
  Haar measure at every coupling.
- A link whose two endpoints coincide (a direction of side `1`) is left out on purpose: there
  the gauge change conjugates the link and its law is not Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

/-! ## `SLH0`: the far endpoint of a link, and the gauge function supported on it -/

/-- In `ZMod n` with `2 ≤ n`, `1 ≠ 0`. -/
lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one]; exact h
  have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h1
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hd
  omega

/-- On a direction of side at least `2` the two endpoints of a link differ. -/
lemma shiftSite4D_ne_self {N : Fin 4 → ℕ} (x : Site4D N) {μ : Fin 4} (hN : 2 ≤ N μ) :
    shiftSite4D x μ ≠ x := by
  intro h
  have h1 : shiftSite4D x μ μ = x μ := congrFun h μ
  unfold shiftSite4D at h1
  rw [Function.update_self] at h1
  exact zmod_one_ne_zero hN (by linear_combination h1)

/-- The gauge function equal to `h⁻¹` at the far endpoint of the link `e` and to `1` at every
    other site. -/
def farEndGauge {G : Type*} [Group G] {N : Fin 4 → ℕ} (e : Link4D N) (h : G) :
    Site4D N → G :=
  Function.update (fun _ ↦ (1 : G)) (shiftSite4D e.1 e.2) h⁻¹

/-- The gauge change by `farEndGauge e h` multiplies the link `e` on the right by `h`, when the
    two endpoints of `e` differ. -/
lemma gaugeTransform4D_farEndGauge_link {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1) (h : G) (U : Link4D N → G) :
    gaugeTransform4D (farEndGauge e h) U e = U e * h := by
  have h1 : farEndGauge e h e.1 = 1 := by
    unfold farEndGauge
    rw [Function.update_of_ne (Ne.symm hne)]
  have h2 : farEndGauge e h (shiftSite4D e.1 e.2) = h⁻¹ := by
    unfold farEndGauge
    rw [Function.update_self]
  unfold gaugeTransform4D
  rw [h1, h2, inv_inv, one_mul]

section GeneralGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## `SLH1`: the law of one link under a gauge-invariant weight -/

omit [T2Space G] in
/-- **`SLH1a` (`weighted_link_right_translate`).** Under a gauge-invariant weight the law of a
    link whose endpoints differ does not change under a right multiplication. -/
theorem weighted_link_right_translate {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {w : (Link4D N → G) → ℝ}
    (hw : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    (φ : G → ℝ) (h : G) :
    ∫ U, w U * φ (U e * h) ∂(linkHaar4D G N) = ∫ U, w U * φ (U e) ∂(linkHaar4D G N) := by
  set me := (gaugeHomeomorph4D G (N := N) (farEndGauge e h)).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) (farEndGauge e h)
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  change w U * φ (U e * h) =
    w (gaugeTransform4D (farEndGauge e h) U) * φ (gaugeTransform4D (farEndGauge e h) U e)
  rw [hw (farEndGauge e h) U, gaugeTransform4D_farEndGauge_link hne h U]

/-- **`SLH1b` (`weighted_link_marginal_eq_haar`).** Under a continuous gauge-invariant weight the
    law of a link whose endpoints differ is Haar measure. -/
theorem weighted_link_marginal_eq_haar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {w : (Link4D N → G) → ℝ} (hw_c : Continuous w)
    (hw : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    {φ : G → ℝ} (hφ : Continuous φ) :
    ∫ U, w U * φ (U e) ∂(linkHaar4D G N) =
      (∫ U, w U ∂(linkHaar4D G N)) * ∫ g, φ g ∂(probHaar G) := by
  have hconst : ∀ h : G,
      ∫ U, w U * φ (U e * h) ∂(linkHaar4D G N) = ∫ U, w U * φ (U e) ∂(linkHaar4D G N) :=
    fun h ↦ weighted_link_right_translate G hne hw φ h
  have h1 : ∫ U, w U * φ (U e) ∂(linkHaar4D G N) =
      ∫ h, (∫ U, w U * φ (U e * h) ∂(linkHaar4D G N)) ∂(probHaar G) := by
    have hfun : (fun h : G ↦ ∫ U, w U * φ (U e * h) ∂(linkHaar4D G N)) =
        fun _ ↦ ∫ U, w U * φ (U e) ∂(linkHaar4D G N) := funext hconst
    rw [hfun, integral_const, probReal_univ, one_smul]
  have hcont : Continuous
      (Function.uncurry fun (h : G) (U : Link4D N → G) ↦ w U * φ (U e * h)) := by
    change Continuous fun p : G × (Link4D N → G) ↦ w p.2 * φ (p.2 e * p.1)
    exact (hw_c.comp continuous_snd).mul
      (hφ.comp (((continuous_apply e).comp continuous_snd).mul continuous_fst))
  have hint : Integrable
      (Function.uncurry fun (h : G) (U : Link4D N → G) ↦ w U * φ (U e * h))
      ((probHaar G).prod (linkHaar4D G N)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h1, integral_integral_swap hint]
  have h2 : ∀ U : Link4D N → G,
      ∫ h, w U * φ (U e * h) ∂(probHaar G) = w U * ∫ g, φ g ∂(probHaar G) := fun U ↦ by
    rw [integral_const_mul]
    congr 1
    exact integral_mul_left_eq_self (fun g ↦ φ g) (U e)
  have hfun2 : (fun U : Link4D N → G ↦ ∫ h, w U * φ (U e * h) ∂(probHaar G)) =
      fun U ↦ w U * ∫ g, φ g ∂(probHaar G) := funext h2
  rw [hfun2, integral_mul_const]

/-- **`SLH1c` (`ymExpect4D_link_eq_haar`).** At every coupling the expectation of a continuous
    function of one link whose endpoints differ is its Haar integral. -/
theorem ymExpect4D_link_eq_haar {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ k u : G, s (k * u * k⁻¹) = s u) (β : ℝ)
    {φ : G → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β N (fun U ↦ φ (U e)) = ∫ g, φ g ∂(probHaar G) := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  unfold ymExpect4D
  rw [weighted_link_marginal_eq_haar G hne (continuous_wilsonBoltzmann4D G hs β)
    (fun g U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β g U) hφ]
  change wilsonPartition4D G s β N * (∫ g, φ g ∂(probHaar G)) / wilsonPartition4D G s β N = _
  exact mul_div_cancel_left₀ _ hZ.ne'

/-! ## `SLH2`: a moment bound for every parameter gives the second moment -/

/-- For every real `y`: `2 + y ^ 2 ≤ exp y + exp (-y)`. -/
lemma two_add_sq_le_exp_add_exp_neg (y : ℝ) : 2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
  have hc : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
    have h := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring, Real.cosh_sq (y / 2)] at h
    linarith
  have hs : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rcases le_total 0 (y / 2) with h0 | h0
    · exact pow_le_pow_left₀ h0 (Real.self_le_sinh_iff.mpr h0) 2
    · have h1 : Real.sinh (y / 2) ≤ y / 2 := Real.sinh_le_self_iff.mpr h0
      have h2 := pow_le_pow_left₀ (neg_nonneg.mpr h0) (neg_le_neg h1) 2
      rwa [neg_sq, neg_sq] at h2
  have he := Real.cosh_eq y
  linarith

omit [T2Space G] [SecondCountableTopology G] in
/-- **`SLH2` (`sq_integral_le_of_mgf_le`).** A moment bound with the proxy `σ2` at every
    parameter bounds the second moment by `σ2`. -/
theorem sq_integral_le_of_mgf_le {F : G → ℝ} (hF : Continuous F) {σ2 : ℝ}
    (hmgf : ∀ t : ℝ,
      ∫ g, Real.exp (t * F g) ∂(probHaar G) ≤ Real.exp (σ2 * t ^ 2 / 2)) :
    ∫ g, (F g) ^ 2 ∂(probHaar G) ≤ σ2 := by
  have hint : ∀ {f : G → ℝ}, Continuous f → Integrable f (probHaar G) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc3 : Continuous fun g ↦ (F g) ^ 2 := hF.pow 2
  have h_all : ∀ t : ℝ, 0 < t →
      ∫ g, (F g) ^ 2 ∂(probHaar G) ≤ σ2 * Real.exp (σ2 * t ^ 2 / 2) := fun t ht ↦ by
    have hc1 : Continuous fun g ↦ Real.exp (t * F g) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    have hc2 : Continuous fun g ↦ Real.exp (-t * F g) :=
      Real.continuous_exp.comp (continuous_const.mul hF)
    have hlow : ∫ g, (2 + t ^ 2 * (F g) ^ 2) ∂(probHaar G) ≤
        ∫ g, (Real.exp (t * F g) + Real.exp (-t * F g)) ∂(probHaar G) := by
      refine integral_mono (hint (continuous_const.add (continuous_const.mul hc3)))
        (hint (hc1.add hc2)) fun g ↦ ?_
      have h := two_add_sq_le_exp_add_exp_neg (t * F g)
      have e1 : (t * F g) ^ 2 = t ^ 2 * (F g) ^ 2 := by ring
      have e2 : -(t * F g) = -t * F g := by ring
      rw [e1, e2] at h
      exact h
    have hL : ∫ g, (2 + t ^ 2 * (F g) ^ 2) ∂(probHaar G) =
        2 + t ^ 2 * ∫ g, (F g) ^ 2 ∂(probHaar G) := by
      have hi1 : Integrable (fun _ : G ↦ (2 : ℝ)) (probHaar G) := hint continuous_const
      have hi2 : Integrable (fun g : G ↦ t ^ 2 * (F g) ^ 2) (probHaar G) :=
        hint (continuous_const.mul hc3)
      rw [integral_add hi1 hi2, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hR : ∫ g, (Real.exp (t * F g) + Real.exp (-t * F g)) ∂(probHaar G) ≤
        2 * Real.exp (σ2 * t ^ 2 / 2) := by
      rw [integral_add (hint hc1) (hint hc2)]
      have h1 := hmgf t
      have h2 := hmgf (-t)
      have e : σ2 * (-t) ^ 2 / 2 = σ2 * t ^ 2 / 2 := by ring
      rw [e] at h2
      linarith
    have h3 : 2 + t ^ 2 * ∫ g, (F g) ^ 2 ∂(probHaar G) ≤ 2 * Real.exp (σ2 * t ^ 2 / 2) := by
      rw [← hL]
      exact hlow.trans hR
    have hexp : Real.exp (σ2 * t ^ 2 / 2) - 1 ≤
        (σ2 * t ^ 2 / 2) * Real.exp (σ2 * t ^ 2 / 2) := by
      have h := Real.add_one_le_exp (-(σ2 * t ^ 2 / 2))
      have hpos := Real.exp_pos (σ2 * t ^ 2 / 2)
      have hmul : Real.exp (σ2 * t ^ 2 / 2) * Real.exp (-(σ2 * t ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hm := mul_le_mul_of_nonneg_left h hpos.le
      rw [hmul] at hm
      linarith
    have ht2 : 0 < t ^ 2 := by positivity
    have hfin : t ^ 2 * ∫ g, (F g) ^ 2 ∂(probHaar G) ≤
        t ^ 2 * (σ2 * Real.exp (σ2 * t ^ 2 / 2)) := by
      linarith
    exact le_of_mul_le_mul_left hfin ht2
  have hg : Continuous fun t : ℝ ↦ σ2 * Real.exp (σ2 * t ^ 2 / 2) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const 2))
  have hlim : Tendsto (fun t : ℝ ↦ σ2 * Real.exp (σ2 * t ^ 2 / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (σ2 * Real.exp (σ2 * (0 : ℝ) ^ 2 / 2))) :=
    (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have hge := ge_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ h_all t ht)
  have h0 : σ2 * Real.exp (σ2 * (0 : ℝ) ^ 2 / 2) = σ2 := by
    rw [show σ2 * (0 : ℝ) ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  rw [h0] at hge
  exact hge

/-! ## `SLH3`: the Herbst premise for a single-link observable -/

/-- **`SLH3a` (`herbst_constant_ge_haar_sq_of_single_link`).** Under a continuous positive
    gauge-invariant weight, a Herbst inequality with the constant `L_lip ^ 2 / κ_lsi` for a
    function of one link (endpoints different, Haar mean zero) forces
    `∫ F ^ 2 ≤ L_lip ^ 2 / κ_lsi` over Haar measure. -/
theorem herbst_constant_ge_haar_sq_of_single_link {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {w : (Link4D N → G) → ℝ} (hw_c : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw : ∀ (g : Site4D N → G) (U : Link4D N → G), w (gaugeTransform4D g U) = w U)
    {F : G → ℝ} (hF : Continuous F) (hmean : ∫ g, F g ∂(probHaar G) = 0)
    {κ_lsi L_lip : ℝ} (hκ : 0 < κ_lsi)
    (hlsi : ∀ s : ℝ,
      s * ((∫ U, w U * (F (U e) * Real.exp (s * F (U e))) ∂(linkHaar4D G N)) /
          (∫ U, w U ∂(linkHaar4D G N))) -
        ((∫ U, w U * Real.exp (s * F (U e)) ∂(linkHaar4D G N)) /
          (∫ U, w U ∂(linkHaar4D G N))) *
          Real.log ((∫ U, w U * Real.exp (s * F (U e)) ∂(linkHaar4D G N)) /
            (∫ U, w U ∂(linkHaar4D G N))) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 *
        ((∫ U, w U * Real.exp (s * F (U e)) ∂(linkHaar4D G N)) /
          (∫ U, w U ∂(linkHaar4D G N)))) :
    ∫ g, (F g) ^ 2 ∂(probHaar G) ≤ L_lip ^ 2 / κ_lsi := by
  have hZ : 0 < ∫ U, w U ∂(linkHaar4D G N) :=
    Aperanton.FineFibreGaussianShift4D.integral_linkHaar4D_pos hw_c hw_pos
  have hred : ∀ ψ : G → ℝ, Continuous ψ →
      (∫ U, w U * ψ (U e) ∂(linkHaar4D G N)) / (∫ U, w U ∂(linkHaar4D G N)) =
        ∫ g, ψ g ∂(probHaar G) := fun ψ hψ ↦ by
    rw [weighted_link_marginal_eq_haar G hne hw_c hw hψ]
    exact mul_div_cancel_left₀ _ hZ.ne'
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hF_abs : ∀ g, |F g| ≤ B := fun g ↦ by
    have h := hB g (Set.mem_univ g)
    rwa [Real.norm_eq_abs] at h
  have hmgf : ∀ t : ℝ, ∫ g, Real.exp (t * F g) ∂(probHaar G) ≤
      Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := fun t ↦
    herbst_lsi_subgaussian_mgf_le (probHaar G) hF.aestronglyMeasurable hκ hF_abs hmean
      (fun s ↦ by
        have h := hlsi s
        have e1 : (∫ U, w U * (F (U e) * Real.exp (s * F (U e))) ∂(linkHaar4D G N)) /
            (∫ U, w U ∂(linkHaar4D G N)) = ∫ g, F g * Real.exp (s * F g) ∂(probHaar G) :=
          hred (fun g ↦ F g * Real.exp (s * F g))
            (hF.mul (Real.continuous_exp.comp (continuous_const.mul hF)))
        have e2 : (∫ U, w U * Real.exp (s * F (U e)) ∂(linkHaar4D G N)) /
            (∫ U, w U ∂(linkHaar4D G N)) = ∫ g, Real.exp (s * F g) ∂(probHaar G) :=
          hred (fun g ↦ Real.exp (s * F g))
            (Real.continuous_exp.comp (continuous_const.mul hF))
        rw [e1, e2] at h
        exact h) t
  refine sq_integral_le_of_mgf_le G hF fun t ↦ ?_
  have h := hmgf t
  have e : (1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2 = L_lip ^ 2 / κ_lsi * t ^ 2 / 2 := by ring
  rw [e] at h
  exact h

end GeneralGroup

/-! ## `SLH3b`, `SLH3c`, `SLH4`: the premise of `SCWB3`, word for word, on one link -/

/-- **`SLH3b` (`su2ConvexWilson_herbst_premise_single_link_floor`).** The Herbst premise of
    `SCWB3` for a function of one link forces its constant to be at least the function's Haar
    second moment. -/
theorem su2ConvexWilson_herbst_premise_single_link_floor
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ β κ_lsi L_lip : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β) (hκ : 0 < κ_lsi)
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {F : SU2Group → ℝ} (hF : Continuous F) (hmean : ∫ g, F g ∂(probHaar SU2Group) = 0)
    (hlsi_ext : ∀ s : ℝ,
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      s * ((∫ U, w_e U * (F (U e) * Real.exp (s * F (U e))) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e)) :
    ∫ g, (F g) ^ 2 ∂(probHaar SU2Group) ≤ L_lip ^ 2 / κ_lsi := by
  obtain ⟨_, _, hwe_pos, hwe_gauge, _, _, _⟩ :=
    su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq (N := N) hr₀ hhi hβ
  exact herbst_constant_ge_haar_sq_of_single_link SU2Group hne
    (continuous_su2ConvexWilsonBoltzmann4D r₀ β) hwe_pos hwe_gauge hF hmean hκ
    (fun s ↦ hlsi_ext s)

/-- **`SLH3c` (`su2ConvexWilson_herbst_premise_false_of_small_constant`).** With the constant
    `kappaPureUVBE … a β` of `SCWB3`: once `L_lip ^ 2` is below that constant times the Haar
    second moment of `F`, the premise for the observable `fun U ↦ F (U e)` is false. -/
theorem su2ConvexWilson_herbst_premise_false_of_small_constant
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ a β L_lip : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (ha : 0 < a) (hβ : 0 ≤ β)
    {e : Link4D N} (hne : shiftSite4D e.1 e.2 ≠ e.1)
    {F : SU2Group → ℝ} (hF : Continuous F) (hmean : ∫ g, F g ∂(probHaar SU2Group) = 0)
    (hsmall : L_lip ^ 2 <
      kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β *
        ∫ g, (F g) ^ 2 ∂(probHaar SU2Group)) :
    ¬ (∀ s : ℝ,
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      let κ := kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β
      s * ((∫ U, w_e U * (F (U e) * Real.exp (s * F (U e))) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ)) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e)) := by
  intro hprem
  have hκ : 0 < kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β :=
    (kappaPureUVBE_pos_and_mono su2IsCompactConnectedSimpleLieGroup ha hβ le_rfl).1
  have hfloor := su2ConvexWilson_herbst_premise_single_link_floor (N := N) hr₀ hhi hβ hκ hne
    hF hmean (fun s ↦ hprem s)
  rw [le_div_iff₀ hκ] at hfloor
  linarith [mul_comm (kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β)
    (∫ g, (F g) ^ 2 ∂(probHaar SU2Group))]

/-- **`SLH4` (`su2ConvexWilson_herbst_premise_false_for_trace_of_one_link`).** For the trace of
    one link (Haar mean `0`, Haar second moment `1`) the premise of `SCWB3` is false as soon as
    `L_lip ^ 2 < kappaPureUVBE … a β`; that constant is at least `β` times
    `sharpNonTreeCoercivityConst a`, so no `L_lip` that does not grow with the coupling
    serves. -/
theorem su2ConvexWilson_herbst_premise_false_for_trace_of_one_link
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ a β L_lip : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (ha : 0 < a) (hβ : 0 ≤ β)
    {e : Link4D N} (hN : 2 ≤ N e.2)
    (hsmall : L_lip ^ 2 < kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β) :
    ¬ (∀ s : ℝ,
      let F := charPlaq SU2Group su2FundRep
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      let κ := kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β
      s * ((∫ U, w_e U * (F (U e) * Real.exp (s * F (U e))) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ)) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * F (U e)) ∂(linkHaar4D SU2Group N)) / Z_e)) := by
  have hne : shiftSite4D e.1 e.2 ≠ e.1 := shiftSite4D_ne_self e.1 hN
  have hsq : ∫ g, (charPlaq SU2Group su2FundRep g) ^ 2 ∂(probHaar SU2Group) = 1 :=
    su2_haar_char_moment_two
  refine su2ConvexWilson_herbst_premise_false_of_small_constant (N := N) hr₀ hhi ha hβ hne
    (continuous_charPlaq SU2Group su2FundRep) su2_haar_char ?_
  rw [hsq, mul_one]
  exact hsmall

end

end Aperanton.SingleLinkLawIsHaarAndHerbstConstantFloor4D
