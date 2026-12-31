/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-!
# Positive probe for `Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D`

Every public theorem of the module restated in full and applied: `PUCF1a`, `PUCF1b`, `PUCF2a`,
`PUCF2b`, `PUCF3`, `PUCF4`. The text is the probe written beside the module on 2026-11-25, with
the import by the library name and one more `open` line.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Probe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.ClayYangMillsDefs Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-- `PUCF1a` positive probe: `127x`-sharpened curved non-tree Bakry-Emery quadratic coercivity
    across all 87 compact connected simple Lie group families `(G, L)`. -/
theorem probe_pucf1a
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    let H := carrierRange L
    let hCl := isClosed_carrierRange L
    ∃ r : ℝ, 0 < r ∧ r ≤ haarChartRadius H hCl ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ {a β_UV β : ℝ}, 0 < a → 0 ≤ β_UV → β_UV ≤ β →
          0 < kappaPureUVBE L a β ∧
          killingRatio L / 48 ≤ kappaPureUVBE L a β ∧
          kappaPureUVBE L a β_UV ≤ kappaPureUVBE L a β ∧
          ∀ (ξ : NonTreeLink4D Nc Nf → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))),
            (∀ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ≤ r) →
            kappaPureUVBE L a β * (∑ w : NonTreeLink4D Nc Nf, ‖ξ w‖ ^ 2) ≤
              β * ((∑ p : Plaquette4D Nf,
                    ‖linPlaqCurl (extendTreeZero ξ) p‖ ^ 2) +
                  a * (∑ ℓ : Link4D Nc,
                    ‖linStapledAvg (extendTreeZero ξ) ℓ‖ ^ 2)) -
                Real.log (∏ w : NonTreeLink4D Nc Nf,
                  haarExpJacobian (chartToLie H hCl (ξ w))) :=
  sharp_nonTree_curved_haar_bakryEmery_coercive L

/-- `PUCF1b` positive probe: genuine 4D `SU2Group` `Link4D (cube4 M)` antipodal negative-curvature
    foil (`Hess = -12 * β < 0`), proving small-field localization is strictly necessary. -/
theorem probe_pucf1b {M : ℕ} [NeZero M] (hM : 2 ≤ M) {β : ℝ} (hβ : 0 < β) :
    (∀ θ : ℝ,
      wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ) =
        β * (12 * (M : ℝ) ^ 4 - 12 - 12 * Real.cos θ)) ∧
    HasDerivAt
      (deriv (fun θ : ℝ ↦
        -wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ)))
      (-12 * β) 0 ∧
    -12 * β < 0 :=
  su2_antipode_plaq_neg_curvature_foil hM hβ

/-- `PUCF2a` positive probe: symmetric-interval Anderson 1D & product-cube truncated-Gaussian
    sub-Gaussian MGF bound with dimension-free prefactor `1`. -/
theorem probe_pucf2a {ι : Type*} [Fintype ι] {r₀ κ : ℝ} (hr₀ : 0 < r₀) (hκ : 0 < κ)
    (g : ι → ℝ) :
    (∏ i : ι, ∫ x in (-r₀)..r₀, Real.exp (g i * x - (κ / 2) * x ^ 2)) ≤
      Real.exp ((∑ i : ι, (g i) ^ 2) / (2 * κ)) *
        (∏ _i : ι, ∫ x in (-r₀)..r₀, Real.exp (-(κ / 2) * x ^ 2)) :=
  truncated_cube_anderson_subgaussian_mgf hr₀ hκ g

/-- `PUCF2b` positive probe: asymmetric interval `[0, 1]` strictly violates sub-Gaussian
    prefactor `1` at `g = 1 / 2, κ = 1`. -/
theorem probe_pucf2b :
    Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * (∫ x in (0 : ℝ)..1, Real.exp (-(x ^ 2 / 2))) <
      ∫ x in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * x - x ^ 2 / 2) :=
  asymmetric_interval_violates_subgaussian_mgf

/-- `PUCF3` positive probe: pure-UV (`∀ β ≥ β_UV`, zero cold-box hypothesis) curved non-tree
    joint Weibull multi-channel product moment bound across all simple Lie groups `(G, L)`. -/
theorem probe_pucf3
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E_good : Set Ω) (hE : MeasurableSet E_good)
    {k R : ℕ} (L_pow : Fin k → ℕ) (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    {a β_UV β M_mgf : ℝ} (ha : 0 < a) (hβ_UV : 0 ≤ β_UV) (hβ : β_UV ≤ β) (hM : 0 ≤ M_mgf)
    (X Y : Fin k → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hY_nn : ∀ i ω, ω ∈ E_good → 0 ≤ Y i ω)
    (hmaj : ∀ i ω, ω ∈ E_good →
      |X i ω| ≤
        (c i / kappaPureUVBE L a β ^ (L_pow i)) * ((R : ℝ)⁻¹) ^ (4 * L_pow i) *
          (Y i ω) ^ (L_pow i))
    (hexp_int : Integrable
      (fun ω ↦ E_good.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω) μ)
    (hexp_le :
      ∫ ω, E_good.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω ∂μ ≤ M_mgf ^ k) :
    ∫ ω, E_good.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω ∂μ ≤
      (∏ i : Fin k,
        ((c i / kappaPureUVBE L a β_UV ^ (L_pow i)) * M_mgf *
          (L_pow i : ℝ) ^ (L_pow i)) * ((R : ℝ)⁻¹) ^ (4 * L_pow i)) *
        (Nat.factorial k : ℝ) ^ 2 :=
  pureUV_curvedNonTree_weibull_joint_moment_le L μ E_good hE L_pow c hc ha hβ_UV hβ hM
    X Y hX hY_nn hmaj hexp_int hexp_le

/-- `PUCF4` positive probe: two-sided pure-UV `96`-plaquette `GD2` Kotecky-Preiss threshold
    (`β ≥ 204` strictly `< 1/(80e)`, while `β = 200` strictly `> 1/(80e)`). -/
theorem probe_pucf4 :
    (1 / (80 * Real.exp 1) < 96 * 16 * Real.exp (-(200 : ℝ) / 16)) ∧
    (∀ β : ℝ, 204 ≤ β → 96 * 16 * Real.exp (-β / 16) < 1 / (80 * Real.exp 1)) :=
  pureUV_gd2_peierls_kpThreshold_204

end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Probe
