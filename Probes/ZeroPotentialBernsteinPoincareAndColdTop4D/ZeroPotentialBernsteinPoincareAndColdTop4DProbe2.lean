import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DProbe2

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.ContinuumRungBridge4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `|t| * 1 ≤ 10 * 1 ^ 4` for `|t| * 1 ≤ 1 ^ 4`).
theorem unbent_forged1
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {Φ : (Link4D (cube4 16) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (hΦ_bdd : ∀ U, |Φ U| ≤ (1 : ℝ))
    (h2_le : 2 ≤ 16 / 2)
    (hhalf_nn : (0 : ℝ) ≤ 1 / 2)
    (hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * 1 / ((1 : ℕ) : ℝ) ^ 4)
    {t : ℝ} (ht : |t| * (1 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 4)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ymExpect4D SU2Group s β (cube4 16)
        (fun V ↦ |ballIncrement SU2Group s β 16 2 8 0 Φ V| ^ k) ≤
          ((k.factorial : ℝ) / 2) * ((1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k - 2)) :
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp (t * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 5 / 4 ∧
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp (t * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 2 :=
  @ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β 16 1 2 inferInstance le_rfl h2_le 0 Φ hΦ 1 zero_le_one hΦ_bdd
    1 (1 / 2) (1 / 2) t one_pos hhalf_nn hhalf_nn
    hhalf_le hhalf_le ht hmom

-- The unbent copy of `Forged2` (the control has no limit of `K` and hands `K 0 = 3` in its
-- place).
theorem unbent_forged2
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      (R : ℝ) * twoLoopSpacing 1 16 m ≤ (1 : ℝ) / 16 →
      (1000 : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide 16 K m) R hR1 : ℝ) ^ 4 ≤
        (1 / 2 : ℝ) * 1 / (R : ℝ) ^ 4 :=
  @macro_top_scale_eventually_le_half_uv_scale 1 1 1 one_pos zero_le_one one_pos
    1000 16 inferInstance K hK_top

-- The unbent copy of `Forged3` (the control asks `0 ≤ K m` for `3 ≤ K m`).
theorem unbent_forged3
    (K : ℕ → ℕ) (m R : ℕ) (hR1 : 1 ≤ R) (hK3 : 3 ≤ K m)
    (hRa : (R : ℝ) * twoLoopSpacing 1 4 m ≤ (1 : ℝ) / 16) :
    ((R : ℝ) / (dyadicTopSixteenth (twoLoopTorusSide 4 K m) R hR1 : ℝ)) ^ 4 ≤
      ((1 : ℝ) / (2 * 1)) ^ 4 * (1 / 16 : ℝ) ^ (K m) :=
  @uvRadius_div_dyadicTopSixteenth_pow4_le 1 1 one_pos zero_le_one 4 inferInstance
    K m R hR1 hK3 hRa

-- The unbent copy of `Forged4` (the control asks `10 ≤ 10 * 1 / 1 ^ 4` for `10 ≤ 1 / 1 ^ 4`;
-- it fixes the amplitude 10, so the row's own cap is the false `10 ≤ 1` here and this copy
-- is a statement with a hypothesis that no number meets).
theorem unbent_forged4
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {Φ : (Link4D (cube4 16) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (h2_le : 2 ≤ 16 / 2)
    (h10_nn : (0 : ℝ) ≤ 10)
    (h10_le : (10 : ℝ) ≤ 1 / ((1 : ℕ) : ℝ) ^ 4)
    (hbdd : ∀ V : Link4D (cube4 16) → SU2Group,
      |ballIncrement SU2Group s β 16 2 8 0 Φ V| ≤ (10 : ℝ))
    (ht : |(1 : ℝ)| * (1 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 4) :
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp ((1 : ℝ) * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 2 :=
  @terminal_ballIncrement_exp_le_two_of_bdd SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β 16 1 2 inferInstance le_rfl h2_le 0 Φ hΦ
    1 10 1 one_pos h10_nn h10_le
    hbdd ht

-- The unbent copy of `Forged5` and of `Forged6`: `ZPBP3`, the row of the module that ends at
-- the two bounds of `hoffB`, kept whole at the kernel's SU(2) (`SU2Group`,
-- `su2IsCompactConnectedSimpleLieGroup`), for every faithful carrier with its plaquette
-- function.
theorem unbent_forged5_6 :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d),
        F.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band C_macro : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band → 0 ≤ C_macro →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
            ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
            ∀ k : ℕ, 2 ≤ k →
              ballCondExpect SU2Group F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                (2 * r) 0
                (fun V ↦ |ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  r (2 * r) 0 (plaqCubeCellField F.wilsonPlaq 0) V| ^ k) W ≤
                ((k.factorial : ℝ) / 2) *
                  (((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2) *
                  ((1 / 2 : ℝ) * (F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ (k - 2)) ∧
          (∀ k : ℕ, 2 ≤ k →
            ymExpect4D SU2Group F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun V ↦ |ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1)
                (twoLoopTorusSide M₁ K m / 2) 0
                (plaqCubeCellField F.wilsonPlaq 0) V| ^ k) ≤
              ((k.factorial : ℝ) / 2) *
                ((C_macro / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ^ 4) ^ 2) *
                (C_macro / (dyadicTopSixteenth (twoLoopTorusSide M₁ K m) R hR1 : ℝ) ^ 4) ^
                  (k - 2))) →
        (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ymExpect4D SU2Group F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred SU2Group F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R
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
                  (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))) :=
  zeroPotential_bernstein_shells_and_macro_top_discharges_hoffB
    su2IsCompactConnectedSimpleLieGroup

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DProbe2
