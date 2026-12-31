import Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

set_option autoImplicit false

namespace Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DProbe2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ExteriorBandChessboardCutoff4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ReverseMartingaleShellMGF4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks the mean 1 for the mean 0) and of `Forged2`
-- (the control asks `θ * |t| ≤ 2` for `θ * |t| < 1`): `SGHB1` kept whole.
theorem unbent_forged1_2 {Ω_f : Type} [MeasurableSpace Ω_f] (μ_f : Measure Ω_f)
    [IsProbabilityMeasure μ_f]
    {X : Ω_f → ℝ} (hX_m : AEStronglyMeasurable X μ_f)
    {B_X c θ : ℝ} (hX_b : ∀ x, |X x| ≤ B_X) (hmean : ∫ x, X x ∂μ_f = 0)
    (hlsi : ∀ s : ℝ,
      s * (∫ x, X x * Real.exp (s * X x) ∂μ_f) -
        (∫ x, Real.exp (s * X x) ∂μ_f) * Real.log (∫ x, Real.exp (s * X x) ∂μ_f) ≤
      c * s ^ 2 * (∫ x, Real.exp (s * X x) ∂μ_f) +
        θ * |s| * (s * ∫ x, X x * Real.exp (s * X x) ∂μ_f))
    {t : ℝ} (hθt : θ * |t| < 1) :
    ∫ x, Real.exp (t * X x) ∂μ_f ≤ Real.exp (c * t ^ 2 / (1 - θ * |t|)) :=
  herbst_lsi_subgamma_bernstein_mgf_le (Ω_f := Ω_f) μ_f (X := X) hX_m
    (B_X := B_X) (c := c) (θ := θ) hX_b hmean hlsi (t := t) hθt

-- The unbent copy of `Forged3` (the control asks `M / 4 ≤ r` for `M / 2 ≤ r`).
theorem unbent_forged3 {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M]
    (hr : M / 2 ≤ r) (z : Site4D (cube4 M))
    {Φ : (Link4D (cube4 M) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → SU2Group) :
    ballCondExpect SU2Group s β M r z Φ W = ymExpect4D SU2Group s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_div_two_le SU2Group (s := s) hs β (M := M) (r := r) hr z
    (Φ := Φ) hΦ W

-- The unbent copy of `Forged4` (the control asks `0 ≤ M_mgf` for `5 ≤ M_mgf`), of `Forged5`
-- (the control asks the outer variance bound `≤ 1` for `≤ 3 / 5`) and of `Forged6` (the control
-- asks the shell bounds only for `k < R`): `SGHB4b`, the row of the module that ends at the
-- form of `hmgf` on the spanning-cut-set event, kept whole at the kernel's SU(2) for every
-- faithful carrier.
theorem unbent_forged4_5_6 {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d)
    {ε_sf η₀ C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hε : 0 < ε_sf) (hη : 0 < η₀) (hC₀ : 0 < C_ann₀) (hM5 : 5 ≤ M_mgf) :
    ∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) {β : ℝ},
      β_star ≤ β →
      swapDefect4D SU2Group F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ {R n_cut : ℕ}, 1 ≤ R →
      4 * (2 * R + n_cut + 1) ≤ twoLoopTorusSide M₁ K m →
      ∀ (c_sh θ_sh : ℕ → ℝ),
      (∀ k < R + n_cut, 0 ≤ c_sh k) →
      (∀ k < R + n_cut,
        θ_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ≤ 1 / 2) →
      (∑ k ∈ Finset.range (R + n_cut),
          2 * c_sh k * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k) ^ 2 ≤
        Real.log (5 / 4)) →
      (∀ k < R + n_cut, ∀ (w : ℝ),
        |w| = (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 * annShellWeight R k →
        ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group,
          superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
            ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
              (fun U ↦ Real.exp (w *
                (ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U -
                  ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) (R + k + 1) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U))) W ≤
            superBandCutoff F ε_sf η₀ (twoLoopTorusSide M₁ K m) R k W *
              Real.exp (c_sh k * w ^ 2 / (1 - θ_sh k * |w|))) →
      ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) ^ 2 / 2 *
        Real.exp (2 * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)) *
        ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ (ballCondExpect SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m)
            (R + (R + n_cut)) 0 (plaqCubeCellField F.wilsonPlaq 0) U -
              ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F.wilsonPlaq 0)) ^ 2) ≤ 3 / 5 →
      ymExpect4D SU2Group F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred SU2Group F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  coldPair_mgf_above_beta_star_of_subgamma (G := SU2Group) (d := d) F
    (ε_sf := ε_sf) (η₀ := η₀) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) ε₀ hε hη hC₀ hM5

#print axioms unbent_forged1_2
#print axioms unbent_forged3
#print axioms unbent_forged4_5_6

end Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4DProbe2
