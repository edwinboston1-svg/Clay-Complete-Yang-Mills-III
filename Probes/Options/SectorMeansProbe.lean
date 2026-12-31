/-
  SectorMeansProbe.lean -- known answer K63 for the sectors of an expectation (module
  ColdBoxSectorMeans4D; the Clay spec page's section 79, staked `4f6de8758b`).

    K63 (a) the family with one member (the trivial group of twists): the weight function of its
            one sector is `1` at every configuration, so SM3 reads `E[F] = E[1 · F]`.
        (b) SU(2) with its eight twists, at `β = 1` on the full box of side `1`: the mean of the
            weight function of the trivial sector is positive, and the eight means sum to `1`.
  Expected: accepted; every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.ColdBoxSectorMeans4D

open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ClayYangMillsDefs
open Aperanton.ColdBoxSectorMeans4D

namespace Aperanton.Probes.SectorMeans

/-- K63 (a). -/
theorem k63_one_member {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    sectorRatio G s β (fun _ : Unit ↦ (1 : Fin 4 → G)) (0 : AddChar Unit ℂ) U = 1 := by
  have h := sum_sectorRatio G (A := Unit) s β (τ := fun _ : Unit ↦ (1 : Fin 4 → G)) rfl U
  have hone : ∀ ψ : AddChar Unit ℂ, ψ = 0 := by
    intro ψ
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    rw [ha, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  have hsub : (Finset.univ : Finset (AddChar Unit ℂ)) = {0} := by
    ext ψ
    simp [hone ψ]
  rw [hsub, Finset.sum_singleton] at h
  exact h

/-- K63 (b). -/
theorem k63_su2 :
    0 < ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 1 (boxFull4D 1)
        (sectorRatio SU2Group (charPlaq SU2Group su2FundRep) 1 su2Twist
          (0 : AddChar SU2Twists ℂ)) ∧
      ∑ ψ : AddChar SU2Twists ℂ,
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 1 (boxFull4D 1)
          (sectorRatio SU2Group (charPlaq SU2Group su2FundRep) 1 su2Twist ψ) = 1 := by
  refine ⟨su2_ymExpect4D_sectorRatio_zero_pos 1 (boxFull4D 1), ?_⟩
  have hs := continuous_charPlaq SU2Group su2FundRep
  have h1 := ymExpect4D_eq_sum_sectorRatio_mul SU2Group (N := boxFull4D 1) (A := SU2Twists) hs 1
    su2Twist_zero (F := fun _ ↦ (1 : ℝ)) continuous_const
  rw [ymExpect4D_one SU2Group hs 1 (boxFull4D 1)] at h1
  simp only [mul_one] at h1
  exact h1.symm

end Aperanton.Probes.SectorMeans

#print axioms Aperanton.Probes.SectorMeans.k63_one_member
#print axioms Aperanton.Probes.SectorMeans.k63_su2
