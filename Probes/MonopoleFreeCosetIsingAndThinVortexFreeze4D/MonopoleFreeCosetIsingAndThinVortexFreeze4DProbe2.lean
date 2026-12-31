import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DProbe2

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list with the hypothesis as the module's row has it, and the same
-- call. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (which omits `hmatch`) and of `Forged5` (which asks the sign
-- field to be a coboundary alone).
theorem unbent_forged1_5 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2)
    (hmatch : ∀ p : Plaquette4D N, realNegBit (K p) = ζ p + isingD1 γ p) :
    isingGaugePartition4D K ζ = isingGaugePartition4D (fun p ↦ |K p|) 0 :=
  isingGaugePartition4D_thick_vortex_match K ζ γ hmatch

-- The unbent copy of `Forged2` (which omits `hodd`) and of `Forged6` (which asks an even sum).
theorem unbent_forged2_6 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) (ζ : Plaquette4D N → ZMod 2)
    (hodd : (∑ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩)) = 1) :
    ∀ σ : Link4D N → ZMod 2, ∃ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) +
        isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) ≠ 0 :=
  exists_frustrated_plaquette_on_twoTorus x₂ x₃ ζ hodd

-- The unbent copy of `Forged3` (which omits `hH`).
theorem unbent_forged3 {E : Type*} [Fintype E] [DecidableEq E]
    (H : (E → ZMod 2) → ℝ) (hH : IsWalshNonneg H) :
    IsWalshNonneg (fun σ ↦ Real.exp (H σ)) :=
  @gks_first_walshNonneg_exp E inferInstance inferInstance H hH

-- The unbent copy of `Forged4` (which omits `hJ`).
theorem unbent_forged4 {E ι : Type*} [Fintype E] [DecidableEq E]
    (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) (hJ : ∀ i ∈ S, 0 ≤ J i) :
    ∀ B C : E → ZMod 2,
      0 ≤ (∑ σ : E → ZMod 2, Real.exp (walshHamiltonian S J A σ)) *
            (∑ σ : E → ZMod 2,
              walshChar B σ * walshChar C σ * Real.exp (walshHamiltonian S J A σ)) -
          (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (walshHamiltonian S J A σ)) *
            (∑ σ : E → ZMod 2, walshChar C σ * Real.exp (walshHamiltonian S J A σ)) :=
  @gks_second_ginibre_cov_nonneg E ι inferInstance inferInstance S J A hJ

-- `MFCI1c` and `MFCI1d`, the two statements of the module on Wilson's twisted weight at SU(2),
-- kept whole on every box: no hypothesis.
theorem k_mfci1c_mfci1d {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (ζ : Plaquette4D N → ZMod 2) :
    (∀ U : Link4D N → SU2Group,
      (∑ σ : Link4D N → ZMod 2,
        twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ)
          (su2ZMod2LinkAct σ U)) =
        isingGaugePartition4D
          (fun p ↦ β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ) ∧
    (∫ U : Link4D N → SU2Group,
      isingGaugePartition4D
        (fun p ↦ β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ
        ∂(linkHaar4D SU2Group N)) =
      (Fintype.card (Link4D N → ZMod 2) : ℝ) *
        twPartition SU2Group (charPlaq SU2Group su2FundRep) β N (su2ZMod2Twist ζ) :=
  ⟨fun U ↦ su2_cosetSum_eq_isingGaugePartition4D β ζ U,
    integral_isingGaugePartition4D_eq_card_mul_twPartition β ζ⟩

-- The module's rows `MFCI1c` and `MFCI2c` compose (no statement of the module holds the
-- composition): at a configuration `U` whose sign field is a class `ω_sec` plus a coboundary,
-- the sum of the twisted weight over the central translates of `U` is the partition function
-- of the `Z_2` gauge theory at the couplings `|β s(U_p)|` with the twist `ζ + ω_sec`.
theorem k_join_mfci1c_mfci2c {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (ζ ω_sec : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2)
    (U : Link4D N → SU2Group)
    (hmono : ∀ p : Plaquette4D N,
      realNegBit (β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) =
        ω_sec p + isingD1 γ p) :
    (∑ σ : Link4D N → ZMod 2,
      twBoltzmann (charPlaq SU2Group su2FundRep) β (su2ZMod2Twist ζ) (su2ZMod2LinkAct σ U)) =
      isingGaugePartition4D
        (fun p ↦ |β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)|) (ζ + ω_sec) := by
  rw [su2_cosetSum_eq_isingGaugePartition4D β ζ U]
  exact isingGaugePartition4D_monopoleFree_sector_shift
    (fun p ↦ β * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) ζ ω_sec γ hmono

#print axioms unbent_forged1_5
#print axioms unbent_forged2_6
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms k_mfci1c_mfci1d
#print axioms k_join_mfci1c_mfci2c

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4DProbe2
