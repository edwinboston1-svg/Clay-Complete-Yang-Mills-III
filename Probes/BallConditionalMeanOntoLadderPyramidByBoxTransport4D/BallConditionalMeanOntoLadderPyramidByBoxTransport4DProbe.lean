import Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

/- PROBE 1 (the known answer of `BCT0`). On the circle of `2 * 1` points the bound is attained
   at `u = 1`, `v = 0`: the distance is `1`, both halves are `0`, and `2 * 0 + 1 = 1`. -/
example :
    torusCoordDist (2 * 1) (1 : ZMod (2 * 1)) 0 =
      2 * torusCoordDist 1 ((((1 : ZMod (2 * 1)).val / 2 : ℕ) : ZMod 1))
        ((((0 : ZMod (2 * 1)).val / 2 : ℕ) : ZMod 1)) + 1 := by
  decide

/- PROBE 2 (the same instance refutes the bound without the `+ 1`). -/
example :
    ¬ (torusCoordDist (2 * 1) (1 : ZMod (2 * 1)) 0 ≤
      2 * torusCoordDist 1 ((((1 : ZMod (2 * 1)).val / 2 : ℕ) : ZMod 1))
        ((((0 : ZMod (2 * 1)).val / 2 : ℕ) : ZMod 1))) := by
  decide

/- PROBE 3 (the domain of the tie holds a box). The finest box of one block step over the cube
   of side `1` is the cube of side `2`. -/
theorem probe_box : scaleBox4D (0 + 1) (cube4 1) = cube4 2 :=
  (scaleBox4D_cube4_eq (0 + 1) 1).trans (by norm_num)

/- PROBE 4 (the transport along `rfl` is the identity). -/
example {G : Type*} {N : Fin 4 → ℕ} (U : Link4D N → G) : castCfg rfl U = U := rfl

/- PROBE 5 (the tie at the smallest instance is Jensen's inequality for the pyramid's mean).
   One block step over the cube of side `1`, the pyramid of coarse radius `0`, the ball of fine
   radius `1` on the cube of side `2`, the weight `1`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {ψ' : (Link4D (cube4 2) → G) → ℝ} (hψ' : Continuous ψ') (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 2)
        (fun U ↦ (1 : ℝ) * Real.exp (a * |ballCondExpect G s β₀ 2 1 0 ψ' U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 1) (0 + 1)
        (fun tr ↦ (1 : ℝ) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ 1 (0 + 1) 0 0
            (fun U ↦ ψ' (castCfg probe_box U)) (towerBotConfig (0 + 1) tr)
            (towerToTrajHomeomorph G (cube4 1) (0 + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 1) (0 + 1)
        (fun tr ↦ (1 : ℝ) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ 1 (0 + 1) 0 0
            (fun U ↦ ψ' (castCfg probe_box U)) (towerBotConfig (0 + 1) tr)
            (towerToTrajHomeomorph G (cube4 1) (0 + 1) tr).2 - c))) :=
  ymExpect4D_weight_mul_exp_abs_ballCondExpect_origin_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ (M := 1) (r := 0) (R' := 0) (M' := 2) (ρ := 1) probe_box (by norm_num) hψ'
    (χ' := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) a c

#print axioms ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
#print axioms ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid
#print axioms probe_box
