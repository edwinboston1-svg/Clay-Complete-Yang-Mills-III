import Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

set_option autoImplicit false

open MeasureTheory Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PerfectCoverDecimation4D
open Aperanton.PerfectDecimationKeptWireAndChessboardFTC4D

namespace Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D

theorem pdkc1_probe_wires (μ : Fin 4) :
    (Finset.univ.filter fun s : Fin 16 ↦
      siteBit s μ = 0 ∧ inL1 (s, μ) = false ∧ inL1 (flip s μ, μ) = false).card = 6 ∧
    (Finset.univ.filter fun s : Fin 16 ↦
      siteBit s μ = 0 ∧ inL1 (s, μ) = true ∧ inL1 (flip s μ, μ) = true).card = 2 :=
  ⟨keptStraightWire_card_eq_six μ, coverStraightWire_card_eq_two μ⟩

theorem pdkc2_probe_su2_linkHaar4D (β : ℝ) :
    ∫ V, coarseKeptBoltzmann
        (fun (_ : KeptLink (boxFull4D 1) → SU2Group) (_ : Link4D (boxFull4D 1) → SU2Group) ↦
          (1 : ℝ))
        (charPlaq SU2Group su2FundRep) β V
        ∂(linkHaar4D SU2Group (boxFull4D 1)) =
      ∫ u₀, decimatedWeight (charPlaq SU2Group su2FundRep) β u₀
        ∂(Measure.pi fun _ : KeptLink (boxFull4D 1) ↦ probHaar SU2Group) :=
  integral_coarseKeptBoltzmann_eq_decimated (continuous_charPlaq SU2Group su2FundRep) β
    continuous_const (fun _ ↦ by rw [integral_const, probReal_univ, one_smul])

theorem pdkc3_probe_gd_chernoff :
    let θ := 1 - 2 / (4 : ℝ)
    0 < θ ∧ θ < 1 ∧
    (1 - θ)⁻¹ ^ 2 * Real.exp (-(θ * (4 : ℝ))) = ((4 : ℝ) / 2) ^ 2 * Real.exp (2 - 4) :=
  gd_single_plaq_mgf_chernoff_eq (by norm_num : (2 : ℝ) < 4)

theorem pdkc4_probe_antipodal_bcStar :
    fundAdjPlaqSecondDeriv (37 / 25) (9 / 10) Real.pi = 23 / 25 ∧
    fundAdjPlaqSecondDeriv 1 0 Real.pi < 0 :=
  ⟨antipodal_plaq_curvature_dichotomy_bcStar_so3.2.2.2.1,
   antipodal_plaq_curvature_dichotomy_bcStar_so3.2.2.1 zero_lt_one le_rfl⟩

end Aperanton.Probes.PerfectDecimationKeptWireAndChessboardFTC4D
