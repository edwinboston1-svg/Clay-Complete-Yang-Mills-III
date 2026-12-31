import Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-!
# Probe of `FarGeometryOneLemmaHmgfHoffB4D`: known answers

Each example has a definite content; a changed definition or theorem of the module makes it fail.
-/

set_option autoImplicit false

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
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D

/-- K1: with NO potential (`θ₁ = θ₂ = 0`, `κ₁ = κ₂ = 0`) the row `APS3` is the plain shell clause:
    a bound `exp B` of the moment generating function of the increment gives the same bound. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (z : Site4D (cube4 M)) {ψ : (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous ψ)
    (c B t : ℝ) (W : Link4D (cube4 M) → G)
    (hS : ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z ψ U)) W ≤ Real.exp B) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z ψ U +
          (0 * (ballCondExpect G s β M r z ψ U - c) + 0))) W ≤
      Real.exp (B + (0 * (ballCondExpect G s β M (2 * r) z ψ W - c) + 0)) :=
  shell_clause_of_stateDependent_increment_bound G hs β r z hψ c B t 0 0 0 0 W
    (by simpa using hS)

/-- K2: the bound of one increment with NO potential, with the top step, meets the lemma. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf C_ann₀ δ_uv δ_band A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h0 : ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
        ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
        ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
          ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
              (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m) r (2 * r) 0
                (plaqCubeCellField F.wilsonPlaq 0) U)) W ≤
            Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2)) ∧
      (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
        ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m)
              (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
              (twoLoopTorusSide M₁ K m / 2) 0
              (plaqCubeCellField F.wilsonPlaq 0) U)) ≤ 2)) :
    FarGeometryIncrementHyp L F ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc := by
  unfold FarGeometryIncrementHyp
  filter_upwards [h0] with m hm R hR1 hbig hRa
  obtain ⟨hsh, htop⟩ := hm R hR1 hbig hRa
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, rfl, rfl, fun r hr1 hr2 {t} ht W hW ↦ ?_, fun {t} ht ↦ ?_⟩
  · have h := hsh r hr1 hr2 ht W hW
    simpa using h
  · have h := htop ht
    simpa using h

/-- K3: the lemma is the statement written in the module, word for word. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf C_ann₀ δ_uv δ_band A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    FarGeometryIncrementHyp L F ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc ↔
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      F.c_R * C_ann₀ * (L.repDim : ℝ) * β_sc m <
        4 * A_G * (1 + Real.log (β_sc m)) * (R : ℝ) ^ 4 →
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ θ κ : ℕ → ℝ, θ R = 0 ∧ κ R = 0 ∧
        (∀ r : ℕ, R ≤ r → r < torusSixteenthCutoff M₁ K m →
          ∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (r : ℝ) ^ 4 →
          ∀ W ∈ evenCollarBandGoodEvent4D F δ_band (twoLoopTorusSide M₁ K m) r,
            ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                (fun U ↦ Real.exp ((t + θ r) * ballIncrement G F.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) r (2 * r) 0
                  (plaqCubeCellField F.wilsonPlaq 0) U)) W ≤
              Real.exp ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
                (θ (2 * r) - θ r) *
                  (ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) (2 * r) 0
                      (plaqCubeCellField F.wilsonPlaq 0) W -
                    fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F.wilsonPlaq)) +
                (κ (2 * r) - κ r))) ∧
        (∀ {t : ℝ}, |t| * (F.c_R * C_ann₀) ≤ (R : ℝ) ^ 4 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ Real.exp (t * ballIncrement G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)
                (twoLoopTorusSide M₁ K m / 2) 0
                (plaqCubeCellField F.wilsonPlaq 0) U +
              (θ (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) *
                  (ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
                      (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R) 0
                      (plaqCubeCellField F.wilsonPlaq 0) U -
                    fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                      (plaqCubeCellField F.wilsonPlaq)) +
                κ (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)))) ≤ 2) :=
  Iff.rfl

/-- K4: at the unit parameters (`ℓ_conf = C_ann₀ = δ_uv = ε₀ = δ_band = 1`, `M_mgf = 12`) the
    lemma gives the conjunct `hmgf` of the Layer-2A bundle with the bound `12`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
      ∀ {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}, Tendsto K atTop atTop →
      ∀ {β_sc : ℕ → ℝ}, Tendsto β_sc atTop atTop →
        FarGeometryIncrementHyp L F 1 1 1 1 A_G M₁ K β_sc →
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          1 ≤ R → (R : ℝ) * twoLoopSpacing 1 M₁ m ≤ 1 / 16 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (Set.indicator (spanningCutSetGoodEvent4D F 1 (twoLoopTorusSide M₁ K m) R)
              (fun U ↦ Real.exp (((F.c_R * 1)⁻¹ * (R : ℝ) ^ 4) *
                |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                  (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ 12 :=
  (hmgf_and_hoffB_of_farGeometry_increment L).imp fun _ h ↦
    ⟨h.1, fun {_} F hplaq {M₁} _ {_} hK {_} hβ hOL ↦
      (h.2 F hplaq (ℓ_conf := 1) (C_ann₀ := 1) (M_mgf := 12) (δ_uv := 1) (ε₀ := 1)
        (δ_band := 1) one_pos le_rfl le_rfl one_pos le_rfl one_pos one_pos
        (M₁ := M₁) hK hβ hOL).1⟩
