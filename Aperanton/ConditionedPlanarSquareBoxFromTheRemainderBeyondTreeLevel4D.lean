/-
  Aperanton.ConditionedPlanarSquareBoxFromTheRemainderBeyondTreeLevel4D
  The fourth statement in its typed form follows from the tree value of the conditioned
  four-point cumulant with a remainder of relative order the square of the coupling, the coupling
  held in a window.
-/
import Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The conditioned planar-square box from the remainder beyond tree level

`SpanningCutSetCondPlanarSquareBoxHyp` asks the conditioned four-point cumulant of the cell field
to be within one eighth of its tree value `U₄(x) g⁴`, in units of `U₄` at the square, with the
effective coupling `g` bounded below. Here that clause is derived from two inputs: a window
`g_lo ≤ g m ≤ g_hi` of the coupling, and a remainder beyond tree level of the size `C g⁶` on the
support, with `C g_hi² ≤ U₄(square) / 8`.

* `abs_le_eighth_of_remainder`: the scalar step.
* `spanningCutSetCondPlanarSquareBoxHyp_of_treeLevel_remainder`: the typed clause.
-/

namespace Aperanton.ConditionedPlanarSquareBoxFromTheRemainderBeyondTreeLevel4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVPlanarSquareCumulantWeld4D Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D

noncomputable section

/-- **The scalar step.** A remainder `C g⁶` with `0 < g ≤ g_hi`, `0 ≤ C` and `C g_hi² ≤ u / 8` is
at most `(1/8)(u g⁴)`. -/
theorem abs_le_eighth_of_remainder {X C g g_hi u : ℝ} (hC0 : 0 ≤ C) (hg0 : 0 < g)
    (hg : g ≤ g_hi) (hC : C * g_hi ^ 2 ≤ (1 / 8 : ℝ) * u) (hX : |X| ≤ C * g ^ 6) :
    |X| ≤ (1 / 8 : ℝ) * (u * g ^ 4) := by
  have h2 : g ^ 2 ≤ g_hi ^ 2 := pow_le_pow_left₀ hg0.le hg 2
  have h4 : 0 ≤ g ^ 4 := by positivity
  calc |X| ≤ C * g ^ 6 := hX
    _ = (C * g ^ 2) * g ^ 4 := by ring
    _ ≤ (C * g_hi ^ 2) * g ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) h4
    _ ≤ ((1 / 8 : ℝ) * u) * g ^ 4 := mul_le_mul_of_nonneg_right hC h4
    _ = (1 / 8 : ℝ) * (u * g ^ 4) := by ring

/-- **THE FOURTH STATEMENT FROM THE REMAINDER BEYOND TREE LEVEL.** If, from some rung on, the
coupling `g m` lies in a window `[g_lo, g_hi]` with `0 < g_lo`, and on the support of the planar
square quadruple the conditioned four-point cumulant of the cell field is within `C (g m)⁶` of
its tree value `U₄(x) (g m)⁴`, with `C g_hi² ≤ U₄(square) / 8`, then the typed clause holds with
the effective coupling `g` and the floor `g_lo`. -/
theorem spanningCutSetCondPlanarSquareBoxHyp_of_treeLevel_remainder
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (s₀ : ℕ) {ε₀ g_lo g_hi C : ℝ} (g : ℕ → ℝ)
    (hε₀ : 0 < ε₀) (hlo : 0 < g_lo) (hC0 : 0 ≤ C)
    (hwin : ∀ᶠ m : ℕ in atTop, g_lo ≤ g m ∧ g m ≤ g_hi)
    (hC : C * g_hi ^ 2 ≤ (1 / 8 : ℝ) *
      ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)))
    (hrem : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 4,
      (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
      |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m ^ 4 *
          condSiteCumulant4Good4D G_sc F_sc.wilsonPlaq (β_sc m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
              (dyadicConfBase M₁ m))
            (plaqCubeCellField F_sc.wilsonPlaq)
            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)) -
        ymFreeUrsell4 (simpleLieDim L_sc) x * (g m) ^ 4| ≤ C * (g m) ^ 6) :
    SpanningCutSetCondPlanarSquareBoxHyp L_sc F_sc hℓ M₁ K β_sc := by
  refine ⟨s₀, ε₀, g_lo, g, hε₀, hlo, ?_⟩
  filter_upwards [hwin, hrem] with m hw hr
  intro N_m a_m Z_m E_m
  have hg0 : 0 < g m := lt_of_lt_of_le hlo hw.1
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [abs_of_pos hg0]
    exact hw.1
  · exact abs_le_eighth_of_remainder hC0 hg0 hw.2 hC (hr x hx)

end

end Aperanton.ConditionedPlanarSquareBoxFromTheRemainderBeyondTreeLevel4D
