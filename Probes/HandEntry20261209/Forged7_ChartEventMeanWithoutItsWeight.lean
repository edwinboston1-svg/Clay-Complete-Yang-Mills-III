import Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.IntegratedSliceStiffnessOnAModeIsAtLeastTheSchurValue4D

/- FORGED CONTROL. A false claim that must be rejected: the box mean of the observable under the
   chart density claimed equal to its mean under `condFluctExpect` on the chart event, WITHOUT
   the division by the weight of the chart event.
   ARGUED at the chart law (`condFluctExpect_and_ymExpect4D_chartEvent_eq_boxProbExpect`): for the
   observable equal to 1 (continuous, unchanged by every gauge move, Lipschitz with the constant
   0) the box mean is 1 and the right side is the weight of the chart event under the fibre law,
   which the chart law places in `(0, 1]` and which is below 1 when the complement of the chart
   event has positive weight (a small chart box around the background). By the module's law
   the box mean is the quotient of the two conditional means. The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeLink4D Nc Nf → G) (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        (∀ p : Plaquette4D Nf,
          frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L W_bg) p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ (ℓ : Link4D Nc) (η : Fin 4 → Bool), η ∈ faceOffsets4D ℓ.2 →
          ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L W_bg) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        ∀ {F_H : (Link4D Nf → carrierRange L) → ℝ} {Λ : ℝ},
          Continuous F_H →
          (∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
            ∀ U : Link4D Nf → G,
              F_H (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
                F_H (fun e ↦ carrierOnto L (U e))) →
          0 ≤ Λ →
          (∀ x y : Fin (blockFibreDim L Nc Nf) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
            |F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x) -
                F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) y)| ≤
              Λ * Real.sqrt (∑ i : Fin (blockFibreDim L Nc Nf), (x i - y i) ^ 2)) →
          boxProbExpect (blockFibreDim L Nc Nf) (-r_sf) r_sf
              (stapledChartNegLogDensity L Nc Nf (a_ker * β) β W_bg V)
              (fun x ↦ F_H (blockFibreGroupField L Nc Nf (nonTreeBgToGroupField L W_bg) x)) =
            condFluctExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              ((nonTreeChartEvent4D L hNf W_bg r_sf).indicator
                fun U ↦ F_H (fun e ↦ carrierOnto L (U e))) V := by
  obtain ⟨r_0, hr0, hmain⟩ := condFluctExpect_toron_chartEvent_variance_le L
  refine ⟨r_0, hr0, ?_⟩
  intro Nc Nf _ _ hNf a_ker β r_sf r_plaq r_align W_bg V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    F_H Λ hF hinv hΛ hlip
  obtain ⟨htrue, _, _⟩ := hmain hNf W_bg V h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hF hinv hΛ hlip
  exact htrue
