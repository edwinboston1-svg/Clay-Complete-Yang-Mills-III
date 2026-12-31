import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

set_option autoImplicit false

namespace Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DProbe2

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
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks the top bound `≤ 3` for `≤ 2`): the first
-- conclusion of `HTEC4` (the bound of the form of `hmgf`) for every group, with the row's
-- hypothesis asked at every `A_G`, as the control asks it.
theorem unbent_forged1 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ}
    (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C_ann₀) (hM12 : 12 ≤ M_mgf)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀) (hδ_band : 0 < δ_band)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hriccati : ∀ A_G : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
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
              V (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) U)) ≤ 2)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  let ⟨A_G, _, hmain⟩ := spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp L
  (hmain F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hK_top hβ_top (hriccati A_G)).1

-- The unbent copy of `Forged2` (the control asks `M / 2 - 1 ≤ r` for `M / 2 ≤ r`).
theorem unbent_forged2 (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r : ℕ} [NeZero M] (hr : M / 2 ≤ r)
    (z : Site4D (cube4 M)) {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    (W : Link4D (cube4 M) → G) :
    ballCondExpect G s β M r z Φ W = ymExpect4D G s β (cube4 M) Φ :=
  ballCondExpect_eq_ymExpect4D_of_half_side_le G hs β hr z hΦ W

-- The unbent copy of `Forged3` (the control asks `∀ m, K m ≤ 2` for `Tendsto K atTop atTop`).
theorem unbent_forged3 (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
      16 ≤ twoLoopTorusSide M₁ K m ∧
      8 * torusSixteenthCutoff M₁ K m + 8 ≤ twoLoopTorusSide M₁ K m :=
  torusSixteenthCutoff_eight_fit_of_tendsto_atTop M₁ hK_top

-- The unbent copy of `Forged4` (the control asks `M / 16 ≤ R` for `R < M / 16`).
theorem unbent_forged4 {M R : ℕ} (hR : 1 ≤ R) (hR_lt : R < M / 16) :
    M / 16 ≤ 2 ^ dyadicStepsTo R hR (M / 16) * R ∧
    2 ^ dyadicStepsTo R hR (M / 16) * R < 2 * (M / 16) ∧
    2 ^ dyadicStepsTo R hR (M / 16) * R ≤ M / 2 ∧
    M / 2 ≤ 12 * (2 ^ dyadicStepsTo R hR (M / 16) * R) :=
  dyadicTop_in_sixteenth_to_eighth hR hR_lt

-- The unbent copy of `Forged5` and of `Forged6`: `HTEC4`, the row of the module that ends at
-- the two bounds of `hoffB`, kept whole at the kernel's SU(2) (`SU2Group`,
-- `su2IsCompactConnectedSimpleLieGroup`), for every faithful carrier with its plaquette
-- function.
theorem unbent_forged5_6 :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier SU2Group d),
        F.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq →
      ∀ {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band : ℝ},
        0 < ℓ_conf → 1 ≤ C_ann₀ → 12 ≤ M_mgf →
        0 < δ_uv → δ_uv ≤ 1 → 0 < ε₀ → 0 < δ_band →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        (∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
          F.c_R * C_ann₀ * (su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) * β_sc m <
            4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
          (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          ∃ V : ℕ → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group) → ℝ,
            (∀ r : ℕ, R ≤ r → Continuous (V r)) ∧
            (∀ U, V R U = 0) ∧
            (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
              ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
              ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
                ballCondExpect SU2Group F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                  (2 * r) 0
                  (fun U ↦ Real.exp (t * ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                    (twoLoopTorusSide M₁ K m) r (2 * r) 0
                    (plaqCubeCellField F.wilsonPlaq 0) U + V r U)) W ≤
                  Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                    V (2 * r) W)) ∧
            (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
              ymExpect4D SU2Group F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ Real.exp (t * ballIncrement SU2Group F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
                  (twoLoopTorusSide M₁ K m / 2) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U +
                  V (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) U)) ≤ 2)) →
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
  spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp su2IsCompactConnectedSimpleLieGroup

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6

end Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DProbe2
