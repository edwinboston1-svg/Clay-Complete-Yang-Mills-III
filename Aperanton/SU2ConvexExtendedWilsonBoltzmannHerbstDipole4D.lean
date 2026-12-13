/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
import Aperanton.WeitzenbockLatticeGreenTent4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Convex-Extended 4D `SU(2)` Wilson Measure on `linkHaar4D`, Zero-Tail Small-Field Herbst LSI
  Transfer, and Pure-UV Tent-Annulus Dipole MGF Bound on `ymExpect4D`
  (`Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D`, `SCWB1`–`SCWB4`)

Staked prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §16
(`2026-12-06 23:11 EST`, `HEAD = 99459efe4f`, `HEAD`-only imports).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: trigonometric convexity, Mean Value Theorem monotonicity, Radon–Nikodym `withDensity`
lifting of Herbst's Log-Sobolev MGF bound, Bakry–Émery Ricci-enhanced curvature floors, and
discrete tent-annulus curl `ℓ²` counting. Zero proof holes, zero custom postulates, zero
kernel-bypass evaluators, zero direct `Mathlib.*` imports, and `HEAD`-only imports.

## What this file proves

1. **`SCWB1` (`convexCosExt_even`, `one_sub_cos_le_convexCosExt`,
   `convexCosExt_gt_pi_div_two_fails_foil`):**
   - Proves `convexCosExt r₀ (-t) = convexCosExt r₀ t` and proves unconditionally for every
     `0 ≤ r₀ ≤ π / 2` and every `t : ℝ` that
     `0 ≤ 1 - cos t ∧ 1 - cos t ≤ convexCosExt r₀ t`;
   - Two-sided foil: at `r₀ = 2 * π / 3 > π / 2`, `convexCosExt (2 * π / 3) (4 * π) < 0 =
     1 - cos(4 * π)`.
2. **`SCWB2` (`su2PlaqAngle4D`, `su2ConvexWilsonBoltzmann4D`, `su2ConvexWilsonPartition4D`,
   `su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq`):**
   - Defines directly on `Link4D N → SU2Group` (`s₀ = charPlaq SU2Group su2FundRep`):
     `su2PlaqAngle4D U p = arccos ((1 / 2) * s₀ (plaquetteHolonomy4D U p))` and
     `su2ConvexWilsonBoltzmann4D r₀ β U = exp (β * ∑_p (2 - 2 * convexCosExt r₀ (θ_p U)))`;
   - Tests degenerate `β = 0` (`su2ConvexWilsonBoltzmann4D r₀ 0 U = 1`) and `r₀ = 0` at flat
     `U = 1`, and proves for all `0 ≤ r₀ ≤ π / 2` and `0 ≤ β`:
     (a) continuity and strict positivity `0 < su2ConvexWilsonBoltzmann4D r₀ β U`;
     (b) exact `gaugeTransform4D` invariance;
     (c) global pointwise majorization `su2ConvexWilsonBoltzmann4D r₀ β U ≤
         wilsonBoltzmann4D s₀ β U` everywhere on `Link4D N → SU2Group` (giving
         `su2ConvexWilsonPartition4D r₀ β N ≤ wilsonPartition4D SU2Group s₀ β N` with
         prefactor `1` and zero large-field tail hypothesis `hlf_ext`);
     (d) exact small-field equality `su2ConvexWilsonBoltzmann4D r₀ β U =
         wilsonBoltzmann4D s₀ β U` whenever `∀ p, 2 - s₀ (plaquetteHolonomy4D U p) ≤
         2 * (1 - cos r₀)`.
3. **`SCWB3` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`,
   `ymExpect4D_su2_smallField_herbst_lsi_mgf_le`,
   `ymExpect4D_su2_tentAnnulus_curl_dipole_mgf_le`):**
   - Proves directly on `ymExpect4D SU2Group s₀ β N` (`linkHaar4D SU2Group N`) that on any
     measurable small-field event `G_sf` where `∀ p, 2 - s₀ (U_p) ≤ 2 * (1 - cos r₀)`, any
     continuous centered observable `X` obeying Herbst's entropy-energy inequality under
     `su2ConvexWilsonBoltzmann4D r₀ β` with `kappaPureUVBE su2IsCompactConnectedSimpleLieGroup`
     and tent-annulus curl gradient `|bwdDiffZ4| ≤ C_dW / R ^ 5` satisfies for all `t : ℝ`:
     `ymExpect4D SU2Group s₀ β N (G_sf.indicator fun U ↦ exp(t * X U)) ≤
       exp(((c_dip * R⁻⁴) / 2) * t ^ 2)`.

## What this file does not prove (`Law 51`)

- `(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.
- Discharging the multi-plaquette Log-Sobolev premise `hlsi_ext` of `su2ConvexWilsonBoltzmann4D`
  on `linkHaar4D SU2Group N` without an auxiliary conditional hypothesis remains open.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: `SCWB1` is on real numbers. `SCWB2` is on the
links of the lattice: a second weight on `Link4D N → SU2Group`, below `wilsonBoltzmann4D`
everywhere and equal to it on the small-field set. `SCWB3` binds `ymExpect4D` and is conditional:
the logarithmic Sobolev inequality of the second weight (`hlsi_ext`) is a hypothesis, proved for
no coupling and no box, and the bound holds only under it.
-/

set_option autoImplicit false

namespace Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D
open Aperanton.WeitzenbockLatticeGreenTent4D

noncomputable section

/-! ## Section 1 (`SCWB1`): Global Majorization `1 - cos t ≤ convexCosExt r₀ t` & Foil -/

private lemma scwb_le_of_hasDerivAt_nonneg
    {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) :
    g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (Set.Ioo_subset_Icc_self ht)))
    have hc_nn : 0 ≤ g' c := hnn c (Set.Ioo_subset_Icc_self hc_mem)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc_eq
    nlinarith

private lemma scwb_clampedAngle_neg {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ) :
    clampedAngle r₀ (-t) = -clampedAngle r₀ t := by
  rcases lt_trichotomy t (-r₀) with hlt | rfl | hgt
  · have h1 : clampedAngle r₀ t = -r₀ := by
      unfold clampedAngle
      rw [min_eq_left (by linarith), max_eq_left hlt.le]
    have h2 : clampedAngle r₀ (-t) = r₀ := by
      unfold clampedAngle
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [h1, h2, neg_neg]
  · unfold clampedAngle
    rw [neg_neg, min_self, max_eq_right (by linarith),
      min_eq_left (by linarith), max_self, neg_neg]
  · rcases le_or_gt t r₀ with hle | hhi
    · have h1 : clampedAngle r₀ t = t := by
        unfold clampedAngle
        rw [min_eq_left hle, max_eq_right hgt.le]
      have h2 : clampedAngle r₀ (-t) = -t := by
        unfold clampedAngle
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [h1, h2]
    · have h1 : clampedAngle r₀ t = r₀ := by
        unfold clampedAngle
        rw [min_eq_right hhi.le, max_eq_right (by linarith)]
      have h2 : clampedAngle r₀ (-t) = -r₀ := by
        unfold clampedAngle
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [h1, h2]

/-- Even symmetry `convexCosExt r₀ (-t) = convexCosExt r₀ t` for `0 ≤ r₀`. -/
theorem convexCosExt_even {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (t : ℝ) :
    convexCosExt r₀ (-t) = convexCosExt r₀ t := by
  unfold convexCosExt
  rw [scwb_clampedAngle_neg hr₀ t, Real.cos_neg, Real.sin_neg]
  ring

/-- **`SCWB1a` (`one_sub_cos_le_convexCosExt`):**
    For every `0 ≤ r₀ ≤ π / 2` and every `t : ℝ`,
    `0 ≤ 1 - Real.cos t` and `1 - Real.cos t ≤ convexCosExt r₀ t`. -/
theorem one_sub_cos_le_convexCosExt {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2)
    (t : ℝ) :
    0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ convexCosExt r₀ t := by
  have hnn : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  refine ⟨hnn, ?_⟩
  have hev_cos : 1 - Real.cos t = 1 - Real.cos |t| := by rw [Real.cos_abs]
  have hev_ext : convexCosExt r₀ t = convexCosExt r₀ |t| := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, convexCosExt_even hr₀ t]
  rw [hev_cos, hev_ext]
  set u : ℝ := |t|
  have hu_nn : 0 ≤ u := abs_nonneg t
  rcases le_or_gt u r₀ with hsf | htail
  · have heq :=
      (convexCosExt_eq_one_sub_cos_of_abs_le hr₀ (by rwa [abs_of_nonneg hu_nn])).2.2
    linarith
  · have hcl_ge : ∀ x : ℝ, r₀ ≤ x →
        convexCosExt r₀ x =
          (1 - Real.cos r₀) + Real.sin r₀ * (x - r₀) +
            (1 / 2 : ℝ) * Real.cos r₀ * (x - r₀) ^ 2 := fun x hx ↦ by
      unfold convexCosExt clampedAngle
      rw [min_eq_right hx, max_eq_right (by linarith)]
    have hcos_r0_nn : 0 ≤ Real.cos r₀ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
    have hsin_r0_nn : 0 ≤ Real.sin r₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hr₀ (by linarith [Real.pi_pos])
    let Q : ℝ → ℝ := fun x ↦
      ((1 - Real.cos r₀) + Real.sin r₀ * (x - r₀) +
        (1 / 2 : ℝ) * Real.cos r₀ * (x - r₀) ^ 2) - (1 - Real.cos x)
    let Q' : ℝ → ℝ := fun x ↦ Real.sin r₀ + Real.cos r₀ * (x - r₀) - Real.sin x
    let Q'' : ℝ → ℝ := fun x ↦ Real.cos r₀ - Real.cos x
    have hdQ' : ∀ x : ℝ, HasDerivAt Q' (Q'' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun z ↦ Real.sin r₀ + Real.cos r₀ * (z - r₀))
          (Real.cos r₀) x := by
        have hlin := (((hasDerivAt_id x).sub_const r₀).const_mul (Real.cos r₀)).congr_deriv
          (by ring)
        exact ((hasDerivAt_const x (Real.sin r₀)).add hlin).congr_deriv (by ring)
      exact h1.sub (Real.hasDerivAt_sin x)
    have hdQ : ∀ x : ℝ, HasDerivAt Q (Q' x) x := fun x ↦ by
      have hlin : HasDerivAt (fun z ↦ Real.sin r₀ * (z - r₀)) (Real.sin r₀) x :=
        (((hasDerivAt_id x).sub_const r₀).const_mul (Real.sin r₀)).congr_deriv (by ring)
      have hquad : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.cos r₀ * (z - r₀) ^ 2)
          (Real.cos r₀ * (x - r₀)) x :=
        ((((hasDerivAt_id x).sub_const r₀).pow 2).const_mul
          ((1 / 2 : ℝ) * Real.cos r₀)).congr_deriv (by dsimp only [id]; ring)
      have h1mc : HasDerivAt (fun z ↦ 1 - Real.cos z) (Real.sin x) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
      exact ((((hasDerivAt_const x (1 - Real.cos r₀)).add hlin).add hquad).sub
        h1mc).congr_deriv (by dsimp only [Q']; ring)
    have hQ_on_Icc : ∀ x : ℝ, r₀ ≤ x → x ≤ Real.pi → 0 ≤ Q x :=
        fun x hrx hxpi ↦ by
      have hQ'0 : Q' r₀ = 0 := by dsimp only [Q']; ring
      have hQ0 : Q r₀ = 0 := by dsimp only [Q]; ring
      have hQ'_nn : ∀ y ∈ Set.Icc r₀ x, 0 ≤ Q' y := fun y hy ↦ by
        have h1 := scwb_le_of_hasDerivAt_nonneg hy.1 (fun z _ ↦ hdQ' z) fun z hz ↦ by
          dsimp only [Q'']
          have hcos_anti := Real.strictAntiOn_cos.antitoneOn
            ⟨hr₀, by linarith [Real.pi_pos]⟩
            ⟨le_trans hr₀ hz.1, le_trans hz.2 (le_trans hy.2 hxpi)⟩ hz.1
          linarith
        linarith [hQ'0]
      have h2 := scwb_le_of_hasDerivAt_nonneg hrx (fun z _ ↦ hdQ z) hQ'_nn
      linarith [hQ0]
    rcases le_or_gt u Real.pi with hupi | hgt_pi
    · have hQu := hQ_on_Icc u htail.le hupi
      rw [hcl_ge u htail.le]
      dsimp only [Q] at hQu
      linarith
    · have hr0_le_pi : r₀ ≤ Real.pi := by linarith [Real.pi_pos]
      have hQpi := hQ_on_Icc Real.pi hr0_le_pi le_rfl
      dsimp only [Q] at hQpi
      rw [Real.cos_pi] at hQpi
      have hpi_ge2 : 2 ≤ convexCosExt r₀ Real.pi := by
        rw [hcl_ge Real.pi hr0_le_pi]; linarith
      have hmono_u : convexCosExt r₀ Real.pi ≤ convexCosExt r₀ u := by
        rw [hcl_ge Real.pi hr0_le_pi, hcl_ge u htail.le]
        have hd1 : 0 ≤ Real.pi - r₀ := by linarith
        have hd2 : Real.pi - r₀ ≤ u - r₀ := by linarith
        have hlin_le : Real.sin r₀ * (Real.pi - r₀) ≤ Real.sin r₀ * (u - r₀) :=
          mul_le_mul_of_nonneg_left hd2 hsin_r0_nn
        have hsq_le : (Real.pi - r₀) ^ 2 ≤ (u - r₀) ^ 2 := pow_le_pow_left₀ hd1 hd2 2
        have hquad_le : (1 / 2 : ℝ) * Real.cos r₀ * (Real.pi - r₀) ^ 2 ≤
            (1 / 2 : ℝ) * Real.cos r₀ * (u - r₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith
      have h1mc_le2 : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
      linarith

/-- **`SCWB1b` (`convexCosExt_gt_pi_div_two_fails_foil`):**
    Two-sided foil beyond `π / 2`: at `r₀ = 2 * π / 3`,
    `convexCosExt (2 * π / 3) (4 * π) < 0 = 1 - Real.cos (4 * π)`. -/
theorem convexCosExt_gt_pi_div_two_fails_foil :
    1 - Real.cos (4 * Real.pi) = 0 ∧
    convexCosExt (2 * Real.pi / 3) (4 * Real.pi) < 1 - Real.cos (4 * Real.pi) := by
  have hcos4pi : Real.cos (4 * Real.pi) = 1 := by
    have h : 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_nat_mul_two_pi]
  have h1mc : 1 - Real.cos (4 * Real.pi) = 0 := by linarith
  refine ⟨h1mc, ?_⟩
  rw [h1mc]
  unfold convexCosExt clampedAngle
  have hpi : 3 < Real.pi := Real.pi_gt_three
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hcos23]
  have hsin_le1 : Real.sin (2 * Real.pi / 3) ≤ 1 := Real.sin_le_one _
  have hd_eq : 4 * Real.pi - 2 * Real.pi / 3 = 10 * Real.pi / 3 := by ring
  rw [hd_eq]
  have hd_gt10 : (10 : ℝ) < 10 * Real.pi / 3 := by linarith
  have hsin_mul : Real.sin (2 * Real.pi / 3) * (10 * Real.pi / 3) ≤ 10 * Real.pi / 3 := by
    nlinarith
  nlinarith

/-! ## Section 2 (`SCWB2`): Convex-Extended 4D `SU(2)` Wilson Boltzmann Weight on `linkHaar4D` -/

/-- Plaquette class angle `θ_p(U) = arccos((1 / 2) * charPlaq SU2Group su2FundRep U_p) ∈ [0, π]`
    on a 4D `SU(2)` lattice link configuration. -/
def su2PlaqAngle4D {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (p : Plaquette4D N) : ℝ :=
  Real.arccos ((1 / 2 : ℝ) * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))

/-- Convex-extended 4D `SU(2)` Wilson action replacing `2 cos θ_p = 2 - 2 (1 - cos θ_p)` by
    `2 - 2 * convexCosExt r₀ θ_p`. -/
def su2ConvexWilsonAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ β : ℝ)
    (U : Link4D N → SU2Group) : ℝ :=
  β * ∑ p : Plaquette4D N, (2 - 2 * convexCosExt r₀ (su2PlaqAngle4D U p))

/-- Convex-extended 4D `SU(2)` Wilson Boltzmann weight on `Link4D N → SU2Group`. -/
def su2ConvexWilsonBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ β : ℝ)
    (U : Link4D N → SU2Group) : ℝ :=
  Real.exp (su2ConvexWilsonAction4D r₀ β U)

/-- Convex-extended 4D `SU(2)` partition function on `linkHaar4D SU2Group N`. -/
def su2ConvexWilsonPartition4D (r₀ β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → SU2Group, su2ConvexWilsonBoltzmann4D r₀ β U ∂(linkHaar4D SU2Group N)

private lemma su2_half_charPlaq_mem_Icc (g : SU2Group) :
    -1 ≤ (1 / 2 : ℝ) * charPlaq SU2Group su2FundRep g ∧
      (1 / 2 : ℝ) * charPlaq SU2Group su2FundRep g ≤ 1 := by
  have habs := abs_charPlaq_le_dim SU2Group su2FundRep g
  have hd : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hd] at habs
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

private lemma continuous_convexCosExt (r₀ : ℝ) : Continuous (convexCosExt r₀) := by
  have hcl : Continuous (clampedAngle r₀) :=
    continuous_const.max (continuous_id.min continuous_const)
  unfold convexCosExt
  exact ((continuous_const.sub (Real.continuous_cos.comp hcl)).add
    ((Real.continuous_sin.comp hcl).mul (continuous_id.sub hcl))).add
    (continuous_const.mul ((continuous_id.sub hcl).pow 2))

lemma continuous_su2ConvexWilsonBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (r₀ β : ℝ) :
    Continuous (su2ConvexWilsonBoltzmann4D (N := N) r₀ β) := by
  have hs₀ : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  have hang : ∀ p : Plaquette4D N, Continuous (fun U : Link4D N → SU2Group ↦
      su2PlaqAngle4D U p) := fun p ↦
    Real.continuous_arccos.comp
      (continuous_const.mul (hs₀.comp (continuous_plaquetteHolonomy4D SU2Group p)))
  unfold su2ConvexWilsonBoltzmann4D su2ConvexWilsonAction4D
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.sub (continuous_const.mul ((continuous_convexCosExt r₀).comp (hang p)))

/-- **`SCWB2` (`su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq`):**
    For every 4D box `N`, `0 ≤ r₀ ≤ π / 2`, and `0 ≤ β`:
    1. Degenerate `β = 0` check: `su2ConvexWilsonBoltzmann4D r₀ 0 U = 1`, and at flat `U = 1`
       `su2ConvexWilsonBoltzmann4D r₀ β 1 = wilsonBoltzmann4D s₀ β 1`;
    2. Strict positivity `0 < su2ConvexWilsonBoltzmann4D r₀ β U` and `gaugeTransform4D`
       invariance;
    3. Global pointwise majorization `su2ConvexWilsonBoltzmann4D r₀ β U ≤
       wilsonBoltzmann4D s₀ β U` everywhere on `Link4D N → SU2Group`, and
       `0 < su2ConvexWilsonPartition4D r₀ β N ≤ wilsonPartition4D SU2Group s₀ β N`;
    4. Exact small-field agreement `su2ConvexWilsonBoltzmann4D r₀ β U =
       wilsonBoltzmann4D s₀ β U` whenever `∀ p, 2 - s₀ (U_p) ≤ 2 * (1 - cos r₀)`. -/
theorem su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ β : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β) :
    let s₀ := charPlaq SU2Group su2FundRep
    (∀ U : Link4D N → SU2Group, su2ConvexWilsonBoltzmann4D r₀ 0 U = 1) ∧
    su2ConvexWilsonBoltzmann4D r₀ β (1 : Link4D N → SU2Group) =
      wilsonBoltzmann4D s₀ β (1 : Link4D N → SU2Group) ∧
    (∀ U : Link4D N → SU2Group, 0 < su2ConvexWilsonBoltzmann4D r₀ β U) ∧
    (∀ (g : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      su2ConvexWilsonBoltzmann4D r₀ β (gaugeTransform4D g U) =
        su2ConvexWilsonBoltzmann4D r₀ β U) ∧
    (∀ U : Link4D N → SU2Group,
      su2ConvexWilsonBoltzmann4D r₀ β U ≤ wilsonBoltzmann4D s₀ β U) ∧
    (0 < su2ConvexWilsonPartition4D r₀ β N ∧
      su2ConvexWilsonPartition4D r₀ β N ≤ wilsonPartition4D SU2Group s₀ β N) ∧
    (∀ U : Link4D N → SU2Group,
      (∀ p : Plaquette4D N,
        2 - s₀ (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀)) →
      su2ConvexWilsonBoltzmann4D r₀ β U = wilsonBoltzmann4D s₀ β U) := by
  intro s₀
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hcos_ang : ∀ (U : Link4D N → SU2Group) (p : Plaquette4D N),
      2 - 2 * (1 - Real.cos (su2PlaqAngle4D U p)) = s₀ (plaquetteHolonomy4D U p) := by
    intro U p
    obtain ⟨hlo, hhi_c⟩ := su2_half_charPlaq_mem_Icc (plaquetteHolonomy4D U p)
    unfold su2PlaqAngle4D
    rw [Real.cos_arccos hlo hhi_c]
    dsimp only [s₀]
    ring
  have hmaj_pt : ∀ U : Link4D N → SU2Group,
      su2ConvexWilsonBoltzmann4D r₀ β U ≤ wilsonBoltzmann4D s₀ β U := fun U ↦ by
    unfold su2ConvexWilsonBoltzmann4D wilsonBoltzmann4D su2ConvexWilsonAction4D wilsonAction4D
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 := (one_sub_cos_le_convexCosExt hr₀ hhi (su2PlaqAngle4D U p)).2
    have h2 := hcos_ang U p
    linarith
  have hsf_pt : ∀ U : Link4D N → SU2Group,
      (∀ p : Plaquette4D N,
        2 - s₀ (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀)) →
      su2ConvexWilsonBoltzmann4D r₀ β U = wilsonBoltzmann4D s₀ β U := fun U hsf ↦ by
    unfold su2ConvexWilsonBoltzmann4D wilsonBoltzmann4D su2ConvexWilsonAction4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) (Finset.sum_congr rfl fun p _ ↦ ?_))
    have hp := hsf p
    have hcos_ge : Real.cos r₀ ≤ Real.cos (su2PlaqAngle4D U p) := by
      have h2 := hcos_ang U p
      linarith
    have hang_nn : 0 ≤ su2PlaqAngle4D U p := Real.arccos_nonneg _
    have hang_pi : su2PlaqAngle4D U p ≤ Real.pi := Real.arccos_le_pi _
    have hang_le : su2PlaqAngle4D U p ≤ r₀ := by
      by_contra hgt
      push Not at hgt
      have hlt_cos := Real.strictAntiOn_cos
        ⟨hr₀, by linarith [Real.pi_pos]⟩ ⟨hang_nn, hang_pi⟩ hgt
      linarith
    have habs : |su2PlaqAngle4D U p| ≤ r₀ := by
      rw [abs_of_nonneg hang_nn]; exact hang_le
    rw [(convexCosExt_eq_one_sub_cos_of_abs_le hr₀ habs).2.2, hcos_ang U p]
  refine ⟨?_, ?_, fun _ ↦ Real.exp_pos _, ?_, hmaj_pt, ⟨?_, ?_⟩, hsf_pt⟩
  · intro U
    simp [su2ConvexWilsonBoltzmann4D, su2ConvexWilsonAction4D]
  · apply hsf_pt
    intro p
    have hp1 : plaquetteHolonomy4D (1 : Link4D N → SU2Group) p = 1 := by
      simp [plaquetteHolonomy4D]
    have hs1 : s₀ 1 = 2 := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2
      rw [Matrix.trace_fin_two]
      norm_num
    rw [hp1, hs1]
    linarith [Real.cos_le_one r₀]
  · intro g U
    unfold su2ConvexWilsonBoltzmann4D su2ConvexWilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) (Finset.sum_congr rfl fun p _ ↦ ?_))
    have hang_eq : su2PlaqAngle4D (gaugeTransform4D g U) p = su2PlaqAngle4D U p := by
      unfold su2PlaqAngle4D
      rw [plaquetteHolonomy4D_gaugeTransform, charPlaq_conj]
    rw [hang_eq]
  · unfold su2ConvexWilsonPartition4D su2ConvexWilsonBoltzmann4D
    exact integral_exp_pos
      (integrable_continuous_linkHaar4D SU2Group
        (continuous_su2ConvexWilsonBoltzmann4D r₀ β))
  · unfold su2ConvexWilsonPartition4D wilsonPartition4D
    exact integral_mono
      (integrable_continuous_linkHaar4D SU2Group (continuous_su2ConvexWilsonBoltzmann4D r₀ β))
      (integrable_continuous_linkHaar4D SU2Group (continuous_wilsonBoltzmann4D SU2Group hs₀ β))
      hmaj_pt

/-! ## Section 3 (`SCWB3`): Direct `ymExpect4D SU2Group` Small-Field Herbst Dipole MGF Bound -/

private lemma scwb_card_boxZ4_eq (K : ℕ) :
    (boxZ4 K).card = (2 * K + 1) ^ 4 := by
  unfold boxZ4
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- **`SCWB3a` (`tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4`):**
    Explicit `O(R⁻⁶)` and `O(R⁻⁴)` (`1 ≤ R`) link-norm bound on `boxZ4 (2 * R + 1)` for
    the curl-to-link representation `WLGT3c`. -/
theorem tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4
    {R : ℕ} (hR : 1 ≤ R) (W : SiteZ4 → ℝ) (μ ν : Fin 4) {C_dW : ℝ} (_hC : 0 ≤ C_dW)
    (hgrad : ∀ x ∈ boxZ4 (2 * R + 1),
      |bwdDiffZ4 μ W x| ≤ C_dW / (R : ℝ) ^ 5 ∧
      |bwdDiffZ4 ν W x| ≤ C_dW / (R : ℝ) ^ 5) :
    (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6) ∧
    (∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hterm : ∀ x ∈ boxZ4 (2 * R + 1),
      (-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2 ≤
        2 * C_dW ^ 2 / (R : ℝ) ^ 10 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := hgrad x hx
    have hs1 : (-(bwdDiffZ4 μ W x)) ^ 2 ≤ (C_dW / (R : ℝ) ^ 5) ^ 2 := by
      rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : (bwdDiffZ4 ν W x) ^ 2 ≤ (C_dW / (R : ℝ) ^ 5) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have heq : 2 * (C_dW / (R : ℝ) ^ 5) ^ 2 = 2 * C_dW ^ 2 / (R : ℝ) ^ 10 := by
      field_simp [hR_pos.ne']
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, scwb_card_boxZ4_eq (2 * R + 1), nsmul_eq_mul] at hsum_le
  have hcard_le : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 ≤ 2401 * (R : ℝ) ^ 4 := by
    have h7 : ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ≤ 7 * (R : ℝ) := by push_cast; linarith
    calc ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4
        ≤ (7 * (R : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h7 4
      _ = 2401 * (R : ℝ) ^ 4 := by ring
  have hp6 : ∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2) ≤
      (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6 := by
    calc ∑ x ∈ boxZ4 (2 * R + 1), ((-(bwdDiffZ4 μ W x)) ^ 2 + (bwdDiffZ4 ν W x) ^ 2)
        ≤ ((2 * (2 * R + 1) + 1 : ℕ) : ℝ) ^ 4 * (2 * C_dW ^ 2 / (R : ℝ) ^ 10) := by
            simpa [Nat.cast_pow] using hsum_le
      _ ≤ (2401 * (R : ℝ) ^ 4) * (2 * C_dW ^ 2 / (R : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 6 := by
          rw [inv_pow]; field_simp [hR_pos.ne']; ring
  have hinv_le1 : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hp4_ge_p6 : ((R : ℝ)⁻¹) ^ 6 ≤ ((R : ℝ)⁻¹) ^ 4 := by
    have hsq_le1 : ((R : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr hR_pos, hinv_le1]
    calc ((R : ℝ)⁻¹) ^ 6 = ((R : ℝ)⁻¹) ^ 4 * ((R : ℝ)⁻¹) ^ 2 := by ring
      _ ≤ ((R : ℝ)⁻¹) ^ 4 * 1 := mul_le_mul_of_nonneg_left hsq_le1 (by positivity)
      _ = ((R : ℝ)⁻¹) ^ 4 := mul_one _
  exact ⟨hp6, hp6.trans (mul_le_mul_of_nonneg_left hp4_ge_p6 (by positivity))⟩

/-- **`SCWB3b` (`ymExpect4D_su2_smallField_herbst_lsi_mgf_le` — Zero-Tail Small-Field Herbst
    Transfer Directly onto `ymExpect4D SU2Group`):**
    On `linkHaar4D SU2Group N`, for `0 ≤ r₀ ≤ π / 2`, `0 ≤ β`, any measurable event
    `G_sf` where `∀ p, 2 - s₀ (U_p) ≤ 2 * (1 - cos r₀)`, and continuous `X` centered under
    `su2ConvexWilsonBoltzmann4D r₀ β` and satisfying Herbst's entropy-energy inequality with
    constant `L_lip ^ 2 / κ_lsi`, `ymExpect4D SU2Group s₀ β N` obeys with **prefactor `1`**:
    `ymExpect4D SU2Group s₀ β N (G_sf.indicator fun U ↦ exp(t * X U)) ≤
      exp((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2)`. -/
theorem ymExpect4D_su2_smallField_herbst_lsi_mgf_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ β κ_lsi L_lip : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2) (hβ : 0 ≤ β) (hκ : 0 < κ_lsi)
    {G_sf : Set (Link4D N → SU2Group)} (hG_sf : MeasurableSet G_sf)
    (hsf : ∀ U ∈ G_sf, ∀ p : Plaquette4D N,
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀))
    {X : (Link4D N → SU2Group) → ℝ} (hX_c : Continuous X)
    (hmean_ext : ∫ U, su2ConvexWilsonBoltzmann4D r₀ β U * X U ∂(linkHaar4D SU2Group N) = 0)
    (hlsi_ext : ∀ s : ℝ,
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      s * ((∫ U, w_e U * (X U * Real.exp (s * X U)) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ_lsi)) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e))
    (t : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
      Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := by
  set s₀ := charPlaq SU2Group su2FundRep
  set μ := linkHaar4D SU2Group N
  set w_t := wilsonBoltzmann4D (N := N) s₀ β
  set w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
  set Z_e := su2ConvexWilsonPartition4D r₀ β N
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hwt_c : Continuous w_t := continuous_wilsonBoltzmann4D SU2Group hs₀ β
  have hwe_c : Continuous w_e := continuous_su2ConvexWilsonBoltzmann4D r₀ β
  obtain ⟨_, _, hwe_pos, _, hmaj, ⟨hZe_pos, hZe_le_Zt⟩, hsf_eq⟩ :=
    su2ConvexWilsonBoltzmann4D_pos_gaugeInv_le_and_smallField_eq (N := N) hr₀ hhi hβ
  let ρ : (Link4D N → SU2Group) → ENNReal := fun U ↦ ENNReal.ofReal (w_e U / Z_e)
  set ν_ext : Measure (Link4D N → SU2Group) := μ.withDensity ρ
  have hρ_meas : Measurable ρ := (hwe_c.measurable.div_const Z_e).ennreal_ofReal
  have hwe_int : Integrable (fun U ↦ w_e U / Z_e) μ :=
    (integrable_continuous_linkHaar4D SU2Group hwe_c).div_const Z_e
  have hρ_univ : ∫⁻ U, ρ U ∂μ = 1 := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hwe_int
      (Eventually.of_forall fun U ↦ div_nonneg (hwe_pos U).le hZe_pos.le),
      MeasureTheory.integral_div]
    change ENNReal.ofReal (Z_e / Z_e) = 1
    rw [div_self hZe_pos.ne', ENNReal.ofReal_one]
  have hprob_ν : IsProbabilityMeasure ν_ext := ⟨by
    dsimp only [ν_ext]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hρ_univ⟩
  have hint_ν_eq : ∀ f : (Link4D N → SU2Group) → ℝ,
      (∫ U, f U ∂ν_ext) = (∫ U, w_e U * f U ∂μ) / Z_e := fun f ↦ by
    dsimp only [ν_ext]
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : (fun U ↦ (ρ U).toReal • f U) = fun U ↦ (w_e U * f U) / Z_e :=
      funext fun U ↦ by
        dsimp only [ρ]
        rw [ENNReal.toReal_ofReal (div_nonneg (hwe_pos U).le hZe_pos.le)]
        ring
    rw [hpt, MeasureTheory.integral_div]
  obtain ⟨B_X, hB_X⟩ := isCompact_univ.exists_bound_of_continuousOn hX_c.continuousOn
  have hX_abs : ∀ U, |X U| ≤ B_X := fun U ↦ by
    have h := hB_X U (Set.mem_univ U); rwa [Real.norm_eq_abs] at h
  have hmean_ν : ∫ U, X U ∂ν_ext = 0 := by rw [hint_ν_eq X, hmean_ext, zero_div]
  have hherbst_ν : ∫ U, Real.exp (t * X U) ∂ν_ext ≤
      Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) :=
    herbst_lsi_subgaussian_mgf_le ν_ext hX_c.aestronglyMeasurable hκ hX_abs hmean_ν
      (fun s ↦ by
        rw [hint_ν_eq (fun U ↦ X U * Real.exp (s * X U)),
          hint_ν_eq (fun U ↦ Real.exp (s * X U))]
        exact hlsi_ext s) t
  have hexp_c : Continuous (fun U ↦ Real.exp (t * X U)) :=
    Real.continuous_exp.comp (continuous_const.mul hX_c)
  have hint_R : Integrable (fun U ↦ w_e U * Real.exp (t * X U)) μ :=
    integrable_continuous_linkHaar4D SU2Group (hwe_c.mul hexp_c)
  have hint_cap : Integrable (fun U ↦ w_t U * Real.exp (|t| * max B_X 0)) μ :=
    integrable_continuous_linkHaar4D SU2Group (hwt_c.mul continuous_const)
  have hint_L : Integrable
      (fun U ↦ w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U) μ := by
    refine hint_cap.mono'
      (hwt_c.aestronglyMeasurable.mul
        (hexp_c.measurable.indicator hG_sf).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s₀ β U)]
    by_cases hU : U ∈ G_sf
    · rw [Set.indicator_of_mem hU, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (wilsonBoltzmann4D_pos s₀ β U).le
      exact (le_abs_self _).trans ((abs_mul t (X U)).trans_le
        (mul_le_mul_of_nonneg_left ((hX_abs U).trans (le_max_left B_X 0)) (abs_nonneg t)))
    · rw [Set.indicator_of_notMem hU, abs_zero, mul_zero]
      exact mul_nonneg (wilsonBoltzmann4D_pos s₀ β U).le (Real.exp_pos _).le
  have hnum_le :
      (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) ≤
      ∫ U, w_e U * Real.exp (t * X U) ∂μ := by
    refine integral_mono hint_L hint_R fun U ↦ ?_
    by_cases hU : U ∈ G_sf
    · rw [Set.indicator_of_mem hU]
      dsimp only [w_t, w_e, s₀]
      rw [← hsf_eq U (hsf U hU)]
    · rw [Set.indicator_of_notMem hU, mul_zero]
      exact mul_nonneg (hwe_pos U).le (Real.exp_pos _).le
  have hnum_nn :
      0 ≤ ∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ :=
    integral_nonneg fun U ↦ by
      change 0 ≤ w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U
      by_cases hU : U ∈ G_sf
      · rw [Set.indicator_of_mem hU]
        exact mul_nonneg (wilsonBoltzmann4D_pos s₀ β U).le (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hU, mul_zero]
  unfold ymExpect4D
  calc (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) /
          wilsonPartition4D SU2Group s₀ β N
      ≤ (∫ U, w_t U * G_sf.indicator (fun U' ↦ Real.exp (t * X U')) U ∂μ) / Z_e :=
        div_le_div_of_nonneg_left hnum_nn hZe_pos hZe_le_Zt
    _ ≤ (∫ U, w_e U * Real.exp (t * X U) ∂μ) / Z_e :=
        div_le_div_of_nonneg_right hnum_le hZe_pos.le
    _ = ∫ U, Real.exp (t * X U) ∂ν_ext := (hint_ν_eq _).symm
    _ ≤ Real.exp ((1 / 2) * (L_lip ^ 2 / κ_lsi) * t ^ 2) := hherbst_ν

/-- **`SCWB3c` (`ymExpect4D_su2_tentAnnulus_curl_dipole_mgf_le`):**
    Welds `SCWB3b` + `PUCF1a` (`kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β ≥
    kappaPureUVBE ... β_min > 0` for all `0 ≤ β_min ≤ β`, including `β_min = 0`!) + `SCWB3a`
    directly onto `ymExpect4D SU2Group` to give the uniform `O(R⁻⁴)` sub-Gaussian dipole collar
    bound across all `0 ≤ β_min ≤ β` and `1 ≤ R`. -/
theorem ymExpect4D_su2_tentAnnulus_curl_dipole_mgf_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {r₀ a β_min β C_dW L_lip : ℝ}
    (hr₀ : 0 ≤ r₀) (hhi : r₀ ≤ Real.pi / 2)
    (ha : 0 < a) (hβ_min : 0 ≤ β_min) (hβ : β_min ≤ β) (hC : 0 < C_dW)
    {R : ℕ} (hR : 1 ≤ R)
    (W_tent : SiteZ4 → ℝ) (μ_ax ν_ax : Fin 4)
    (hgrad : ∀ x ∈ boxZ4 (2 * R + 1),
      |bwdDiffZ4 μ_ax W_tent x| ≤ C_dW / (R : ℝ) ^ 5 ∧
      |bwdDiffZ4 ν_ax W_tent x| ≤ C_dW / (R : ℝ) ^ 5)
    {G_sf : Set (Link4D N → SU2Group)} (hG_sf : MeasurableSet G_sf)
    (hsf : ∀ U ∈ G_sf, ∀ p : Plaquette4D N,
      2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ≤ 2 * (1 - Real.cos r₀))
    {X : (Link4D N → SU2Group) → ℝ} (hX_c : Continuous X)
    (hmean_ext : ∫ U, su2ConvexWilsonBoltzmann4D r₀ β U * X U ∂(linkHaar4D SU2Group N) = 0)
    (hL_sq : L_lip ^ 2 ≤ ∑ x ∈ boxZ4 (2 * R + 1),
      ((-(bwdDiffZ4 μ_ax W_tent x)) ^ 2 + (bwdDiffZ4 ν_ax W_tent x) ^ 2))
    (hlsi_ext : ∀ s : ℝ,
      let w_e := su2ConvexWilsonBoltzmann4D (N := N) r₀ β
      let Z_e := su2ConvexWilsonPartition4D r₀ β N
      let κ := kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β
      s * ((∫ U, w_e U * (X U * Real.exp (s * X U)) ∂(linkHaar4D SU2Group N)) / Z_e) -
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) *
          Real.log ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e) ≤
      ((1 / 2 : ℝ) * (L_lip ^ 2 / κ)) * s ^ 2 *
        ((∫ U, w_e U * Real.exp (s * X U) ∂(linkHaar4D SU2Group N)) / Z_e)) :
    let c_dip := 4802 * C_dW ^ 2 / kappaPureUVBE su2IsCompactConnectedSimpleLieGroup a β_min
    0 < c_dip ∧
    ∀ t : ℝ,
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (G_sf.indicator fun U ↦ Real.exp (t * X U)) ≤
        Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := by
  intro c_dip
  set L_su2 := su2IsCompactConnectedSimpleLieGroup
  obtain ⟨hκ_pos, _, hκ_mono⟩ := kappaPureUVBE_pos_and_mono L_su2 ha hβ_min hβ
  have hκ_min_pos : 0 < kappaPureUVBE L_su2 a β_min :=
    (kappaPureUVBE_pos_and_mono L_su2 ha hβ_min le_rfl).1
  have hcdip_pos : 0 < c_dip := div_pos (by positivity) hκ_min_pos
  have hl2 := (tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4 hR W_tent μ_ax ν_ax hC.le hgrad).2
  have hL_le4 : L_lip ^ 2 ≤ (4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4 := hL_sq.trans hl2
  refine ⟨hcdip_pos, fun t ↦ ?_⟩
  have h1 := ymExpect4D_su2_smallField_herbst_lsi_mgf_le hr₀ hhi (hβ_min.trans hβ) hκ_pos
    hG_sf hsf hX_c hmean_ext hlsi_ext t
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hq1 : L_lip ^ 2 / kappaPureUVBE L_su2 a β ≤
      ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L_su2 a β :=
    div_le_div_of_nonneg_right hL_le4 hκ_pos.le
  have hq2 : ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L_su2 a β ≤
      ((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) / kappaPureUVBE L_su2 a β_min :=
    div_le_div_of_nonneg_left (by positivity) hκ_min_pos hκ_mono
  have hq_eq : (1 / 2 : ℝ) * (((4802 * C_dW ^ 2) * ((R : ℝ)⁻¹) ^ 4) /
      kappaPureUVBE L_su2 a β_min) = (c_dip * ((R : ℝ)⁻¹) ^ 4) / 2 := by
    dsimp only [c_dip, L_su2]; field_simp [hκ_min_pos.ne']
  exact mul_le_mul_of_nonneg_right (by linarith [hq1, hq2, hq_eq]) (sq_nonneg t)

end

end Aperanton.SU2ConvexExtendedWilsonBoltzmannHerbstDipole4D
