import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/- FORGED CONTROL. A false claim that must be rejected: the first bound of the kernel's action
   under a right move claimed with the distance of the coarse turn left out. At the moving
   field `S = 1` every `pathTurnDist` is 0 and the claim would say that the action of a coarse
   link does not read a right factor of its link value, which it does at any sharpness other
   than 0 (argued at the definition `stapledLinkAct_def`). By the module's law the distance
   `‖ρ(w) − 1‖` of the turn is added to `pathTurnDist`. The statement that holds is taken from
   the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} (a : ℝ) (S U : Link4D Nf → G) (ℓ : Link4D Nc) (v w : G) :
    |stapledLinkAct (charPlaq G R) a (configRightMul S U) ℓ (v * w) -
        stapledLinkAct (charPlaq G R) a U ℓ v| ≤
      (|a| / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * pathTurnDist R S ℓ η σ := by
  have htrue := stapledLinkAct_rightMove_sub_abs_le R a S U ℓ v w
  exact htrue
