import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-!
# `hmgf` and `hoffB` from one lemma: the far-geometry bound of one increment

Proposal P4 of `s4/PROPOSALS_2026-12-03.md` (staked there in section 13.4 before this text).

The lemma (Row 59 of the rows file): the conditional mean of the plaquette-cube field at the
origin, given the configuration outside a ball, feels the geometry at the distance `r` by at most
a constant over `r ^ 4`.  In the form the library's weld reads, it is a bound of the conditional
moment generating function of ONE increment between the radii `r` and `2 r`, in which the exterior
enters through the single number `ballCondExpect (2 r) ψ W − mean` (the affine potential of Row
56, `θ r * (ballCondExpect r ψ − mean) + κ r`).

## Rows

* `OL0` `ballCondExpect_congr_fibre`, `patchBallLinks_eq_of_not_ball`,
  `shell_clause_of_stateDependent_increment_bound`, `riccati_mgf_of_affine_potential`: the rows
  `APS1` to `APS4` of the compiled probe text of 2026-12-03, as library rows.
* `OL1` `FarGeometryIncrementHyp`: the one lemma as a named statement, on the two-loop tori of
  the Layer-2A bundle, at the radii above the coupling threshold and inside the ultraviolet
  window, with its top step.
* `OL2` `hmgf_and_hoffB_of_farGeometry_increment`: the lemma gives the conjunct `hmgf` of
  `CoverSpanningCutSetLayer2AHyp` and both forms of `hoffB` (the factorial and the squared
  factorial), for every `K → ∞` and every schedule `β_sc → ∞`.

## Hypotheses taken, by name

`OL2` takes `hOL : FarGeometryIncrementHyp …`, the one analytic input of the row; its other
arguments are the parameters of the Layer-2A bundle (`K → ∞`, `β_sc → ∞`, positive constants).
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.FarGeometryOneLemmaHmgfHoffB4D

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

noncomputable section

/-- **`APS1`.** The conditional expectation over a ball reads its integrand on the
    fibre over the exterior configuration only. -/
theorem ballCondExpect_congr_fibre
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M ρ : ℕ} [NeZero M] (z : Site4D (cube4 M))
    {F₁ F₂ : (Link4D (cube4 M) → G) → ℝ} (W : Link4D (cube4 M) → G)
    (h : ∀ u_in : Subtype (ballLinkPred M ρ z) → G,
      F₁ (patchBallLinks M ρ z u_in W) = F₂ (patchBallLinks M ρ z u_in W)) :
    ballCondExpect G s β M ρ z F₁ W = ballCondExpect G s β M ρ z F₂ W := by
  unfold ballCondExpect
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
  dsimp only
  rw [h u_in]

/-- **`APS2`.** A patched configuration is the exterior configuration outside the ball. -/
theorem patchBallLinks_eq_of_not_ball {G : Type*} {M ρ : ℕ} (z : Site4D (cube4 M))
    (u_in : Subtype (ballLinkPred M ρ z) → G) (W : Link4D (cube4 M) → G)
    {e : Link4D (cube4 M)} (he : ¬ ballLinkPred M ρ z e) :
    patchBallLinks M ρ z u_in W e = W e := by
  unfold patchBallLinks
  simp only [he, ↓reduceDIte]

/-- **`APS3`.** With the potential `θ * (ballCondExpect r ψ - c) + κ`, the shell clause of the
    Riccati welds at the radii `r`, `2 r` FOLLOWS FROM a bound of the conditional moment
    generating function of the one increment at the shifted parameter `t + θ₁`, with the
    exterior entering through `ballCondExpect (2 r) ψ W - c` alone. -/
theorem shell_clause_of_stateDependent_increment_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] (r : ℕ)
    (z : Site4D (cube4 M)) {ψ : (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous ψ)
    (c B t θ₁ θ₂ κ₁ κ₂ : ℝ) (W : Link4D (cube4 M) → G)
    (hS : ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp ((t + θ₁) * ballIncrement G s β M r (2 * r) z ψ U)) W ≤
      Real.exp (B + (θ₂ - θ₁) * (ballCondExpect G s β M (2 * r) z ψ W - c) + (κ₂ - κ₁))) :
    ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z ψ U +
          (θ₁ * (ballCondExpect G s β M r z ψ U - c) + κ₁))) W ≤
      Real.exp (B + (θ₂ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₂)) := by
  have hinc_c : Continuous (ballIncrement G s β M r (2 * r) z ψ) :=
    continuous_ballIncrement G hs β r (2 * r) z hψ
  have hh_c : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp ((t + θ₁) * ballIncrement G s β M r (2 * r) z ψ U)) :=
    Real.continuous_exp.comp (continuous_const.mul hinc_c)
  have hfib : ballCondExpect G s β M (2 * r) z
        (fun U ↦ Real.exp (t * ballIncrement G s β M r (2 * r) z ψ U +
          (θ₁ * (ballCondExpect G s β M r z ψ U - c) + κ₁))) W =
      ballCondExpect G s β M (2 * r) z
        (fun U ↦ 0 + Real.exp (θ₁ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₁) *
          Real.exp ((t + θ₁) * ballIncrement G s β M r (2 * r) z ψ U)) W := by
    refine ballCondExpect_congr_fibre G s β z W fun u_in ↦ ?_
    have hext : ballCondExpect G s β M (2 * r) z ψ (patchBallLinks M (2 * r) z u_in W) =
        ballCondExpect G s β M (2 * r) z ψ W :=
      ballCondExpect_congr_exterior G s β z ψ fun e he ↦
        patchBallLinks_eq_of_not_ball z u_in W he
    have hsplit : ballCondExpect G s β M r z ψ (patchBallLinks M (2 * r) z u_in W) =
        ballCondExpect G s β M (2 * r) z ψ W +
          ballIncrement G s β M r (2 * r) z ψ (patchBallLinks M (2 * r) z u_in W) := by
      unfold ballIncrement
      rw [hext]
      ring
    rw [zero_add, ← Real.exp_add, hsplit]
    congr 1
    ring
  have haff := ballCondExpect_affine G hs β (r := 2 * r) z hh_c 0
    (Real.exp (θ₁ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₁)) W
  rw [hfib, haff, zero_add]
  calc Real.exp (θ₁ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₁) *
        ballCondExpect G s β M (2 * r) z
          (fun U ↦ Real.exp ((t + θ₁) * ballIncrement G s β M r (2 * r) z ψ U)) W
      ≤ Real.exp (θ₁ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₁) *
          Real.exp (B + (θ₂ - θ₁) * (ballCondExpect G s β M (2 * r) z ψ W - c) + (κ₂ - κ₁)) :=
        mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
    _ = Real.exp (B + (θ₂ * (ballCondExpect G s β M (2 * r) z ψ W - c) + κ₂)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **`APS4`.** The half-torus Riccati weld `HTEC3b` with the affine potential and NO existential:
    GIVEN the one-increment bounds `hS` at the radii from `R` to a sixteenth of the side on the
    shell events, the moment generating function of the centred conditional expectation at
    the radius `R` on the events is at most the sub-Gaussian factor times the moment of the
    top increment tilted by the top value of the potential. -/
theorem riccati_mgf_of_affine_potential
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hR_lt : R < M / 16) (C_sh t : ℝ)
    (θ κ : ℕ → ℝ) (hθR : θ R = 0) (hκR : κ R = 0)
    (E_sh : ℕ → Set (Link4D (cube4 M) → G))
    (hE_meas : ∀ r : ℕ, R ≤ r → r < M / 16 → MeasurableSet (E_sh r))
    (hE_ext : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e → U₁ e = U₂ e) →
        (U₁ ∈ E_sh r ↔ U₂ ∈ E_sh r))
    (hS : ∀ r : ℕ, R ≤ r → r < M / 16 → ∀ W ∈ E_sh r,
      ballCondExpect G s β M (2 * r) 0
          (fun U ↦ Real.exp ((t + θ r) * ballIncrement G s β M r (2 * r) 0
            (plaqCubeCellField s 0) U)) W ≤
        Real.exp ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2 +
          (θ (2 * r) - θ r) *
            (ballCondExpect G s β M (2 * r) 0 (plaqCubeCellField s 0) W -
              fieldMean s β (cube4 M) (plaqCubeCellField s)) +
          (κ (2 * r) - κ r))) :
    ymExpect4D G s β (cube4 M)
        ((⋂ j ∈ Finset.range (dyadicStepsTo R hR (M / 16)), E_sh (2 ^ j * R)).indicator
          (fun U ↦ Real.exp (t * (ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
            fieldMean s β (cube4 M) (plaqCubeCellField s))))) ≤
      Real.exp ((256 / 255 : ℝ) * (1 / 2 : ℝ) * (C_sh / (R : ℝ) ^ 4) ^ 2 * t ^ 2) *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ Real.exp (t * ballIncrement G s β M (dyadicTopSixteenth M R hR) (M / 2) 0
              (plaqCubeCellField s 0) U +
            (θ (dyadicTopSixteenth M R hR) *
                (ballCondExpect G s β M (dyadicTopSixteenth M R hR) 0
                    (plaqCubeCellField s 0) U -
                  fieldMean s β (cube4 M) (plaqCubeCellField s)) +
              κ (dyadicTopSixteenth M R hR)))) := by
  have hψ0 : Continuous (plaqCubeCellField s (0 : Site4D (cube4 M))) :=
    continuous_plaqCubeCellField hs 0
  have hV_cont : ∀ r : ℕ, R ≤ r → Continuous (fun U : Link4D (cube4 M) → G ↦
      θ r * (ballCondExpect G s β M r 0 (plaqCubeCellField s 0) U -
        fieldMean s β (cube4 M) (plaqCubeCellField s)) + κ r) := fun r _ ↦
    (continuous_const.mul ((continuous_ballCondExpect G hs β M r 0 hψ0).2.sub
      continuous_const)).add continuous_const
  have hV_init : ∀ U : Link4D (cube4 M) → G,
      θ R * (ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
        fieldMean s β (cube4 M) (plaqCubeCellField s)) + κ R = 0 := fun U ↦ by
    rw [hθR, hκR, zero_mul, add_zero]
  exact ymExpect4D_indicator_riccati_to_half_torus_zero_rem G hs β hR hR_lt C_sh t
    (fun r U ↦ θ r * (ballCondExpect G s β M r 0 (plaqCubeCellField s 0) U -
      fieldMean s β (cube4 M) (plaqCubeCellField s)) + κ r)
    hV_cont hV_init E_sh hE_meas hE_ext
    (fun r hr1 hr2 W hW ↦
      shell_clause_of_stateDependent_increment_bound G hs β r 0 hψ0
        (fieldMean s β (cube4 M) (plaqCubeCellField s))
        ((1 / 2 : ℝ) * (C_sh / (r : ℝ) ^ 4) ^ 2 * t ^ 2) t (θ r) (θ (2 * r)) (κ r)
        (κ (2 * r)) W (hS r hr1 hr2 W hW))


/-- **`OL1` (`FarGeometryIncrementHyp`), the one lemma as a named statement.**  Eventually along
    the schedule, at every radius `R` above the coupling threshold and inside the ultraviolet
    window, there are numbers `θ r`, `κ r` (zero at `R`) such that on the even collar band events
    the conditional moment generating function of the increment between the radii `r` and `2 r`,
    at the parameter `t + θ r`, is at most the sub-Gaussian factor of the size
    `(c_R C_ann₀) / r ^ 4` times the exponential of an affine function of
    `ballCondExpect (2 r) ψ W − mean`; and the top step is at most `2`. -/
def FarGeometryIncrementHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf C_ann₀ δ_uv δ_band A_G : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) :
    Prop :=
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
              κ (2 ^ dyadicStepsTo R hR1 (torusSixteenthCutoff M₁ K m) * R)))) ≤ 2)

/-- **`OL2` (`hmgf_and_hoffB_of_farGeometry_increment`).**  The one lemma gives the conjunct `hmgf`
    of the Layer-2A bundle and both forms of `hoffB`, for every `K → ∞` and every schedule
    `β_sc → ∞`. -/
theorem hmgf_and_hoffB_of_farGeometry_increment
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
        FarGeometryIncrementHyp L F ℓ_conf C_ann₀ δ_uv δ_band A_G M₁ K β_sc →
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
  obtain ⟨A_G, hAG, h4⟩ := spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp L
  refine ⟨A_G, hAG, fun {d} F hplaq {ℓ_conf C_ann₀ M_mgf δ_uv ε₀ δ_band}
    hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band {M₁} _ {K} hK_top {β_sc} hβ_top hOL ↦ ?_⟩
  refine h4 F hplaq hℓ hC₀ hM12 huv_pos huv_le1 hε₀ hδ_band hK_top hβ_top ?_
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  filter_upwards [hOL] with m hm R hR1 hbig hRa
  obtain ⟨θ, κ, hθR, hκR, hshell, htop⟩ := hm R hR1 hbig hRa
  have hψ0 : Continuous (plaqCubeCellField F.wilsonPlaq
      (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := continuous_plaqCubeCellField hs 0
  refine ⟨fun r U ↦ θ r *
      (ballCondExpect G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) r 0
          (plaqCubeCellField F.wilsonPlaq 0) U -
        fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F.wilsonPlaq)) + κ r,
    fun r _ ↦ (continuous_const.mul
      ((continuous_ballCondExpect G hs (β_sc m) (twoLoopTorusSide M₁ K m) r 0 hψ0).2.sub
        continuous_const)).add continuous_const,
    fun U ↦ by beta_reduce; rw [hθR, hκR, zero_mul, add_zero],
    fun r hr1 hr2 {t} ht W hW ↦
      shell_clause_of_stateDependent_increment_bound G hs (β_sc m) r 0 hψ0
        (fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (plaqCubeCellField F.wilsonPlaq))
        ((1 / 2 : ℝ) * ((F.c_R * C_ann₀) / (r : ℝ) ^ 4) ^ 2 * t ^ 2) t (θ r) (θ (2 * r)) (κ r)
        (κ (2 * r)) W (hshell r hr1 hr2 ht W hW),
    fun {t} ht ↦ htop ht⟩

end

end Aperanton.FarGeometryOneLemmaHmgfHoffB4D
