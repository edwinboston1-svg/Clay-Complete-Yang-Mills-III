import Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D

/- PROBE. Known answers of the co-moving move of the exit links.
   (1) The move by the unit coarse field keeps every exit link: it multiplies by `1`.
   (2) For a coarse field with central values the stapled path of a coarse link `ℓ` at the
       moved field is the path times `W ℓ`: the conjugate `F (W ℓ) F⁻¹` of the module's law is
       `W ℓ`.
   (3) In a commutative group the kernel at the moved fine field and the coarse field `V W` is
       the kernel at the two fields, for every function `s`. The instance is taken here.
   (4) One coarse link and a central `g`: the coarse field is `V` with that link multiplied by
       `g`. The instance is taken here.
   (5) At the unit coarse field the response is exact: the instance of the module's ratio law.
   (6) In a commutative group the second difference of the integrated slice along a coarse
       field is at most the fibre mean of the second difference of Wilson's action under the
       move. -/

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2) :
    exitMove hNf (fun _ ↦ (1 : G)) U (exitLink (Nf := Nf) ℓ η) =
      U (exitLink (Nf := Nf) ℓ η) := by
  rw [exitMove_exitLink hNf (fun _ ↦ (1 : G)) U ℓ hη]
  exact mul_one _

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {W : Link4D Nc → G}
    (hW : ∀ (ℓ : Link4D Nc) (x : G), x * W ℓ = W ℓ * x) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) {η : Fin 4 → Bool} (hη : η ∈ faceOffsets4D ℓ.2)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (exitMove hNf W U) ℓ η σ = stapledPathHolonomy U ℓ η σ * W ℓ := by
  rw [stapledPathHolonomy_exitMove hNf W U ℓ hη σ,
    hW ℓ (fwdTransPath U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) η σ),
    mul_inv_cancel_right]

example {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    (W : Link4D Nc → G) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (exitMove hNf W U) (V * W) = stapledBlockKer G s a U V :=
  stapledBlockKer_exitMove_comoving_of_comm G hNf s a W U V

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hcl : ∀ x y : G, s (x * y) = s (y * x)) (a : ℝ) (ℓ₀ : Link4D Nc) {g : G}
    (hg : ∀ x : G, x * g = g * x) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    stapledBlockKer G s a (exitMove hNf (Function.update (fun _ ↦ (1 : G)) ℓ₀ g) U)
        (Function.update V ℓ₀ (V ℓ₀ * g)) =
      stapledBlockKer G s a U V :=
  stapledBlockKer_exitMove_comoving_single G hNf hcl a ℓ₀ hg U V

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (hcl : ∀ x y : G, s (x * y) = s (y * x)) (a β : ℝ)
    (V : Link4D Nc → G) :
    ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
          (V * fun _ ↦ (1 : G))) /
        ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ Real.exp (wilsonAction4D s β (exitMove hNf (fun _ ↦ (1 : G)) U) -
          wilsonAction4D s β U)) :=
  ymExpect4D_stapledBlockKer_comoved_ratio_of_central G hNf hs hcl a β
    (W := fun _ ↦ (1 : G)) (fun _ x ↦ (mul_one x).trans (one_mul x).symm) V

example {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (W V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ 2 * wilsonAction4D s β U - wilsonAction4D s β (exitMove hNf W U) -
          wilsonAction4D s β (exitMove hNf W⁻¹ U)) :=
  stapled_integratedSlice_secondDifference_le_wilson_of_comm G hNf hs a β W V
