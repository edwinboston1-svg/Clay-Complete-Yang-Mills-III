import Aperanton.FourierFreeBalabanFibreGapAndCert4D

set_option autoImplicit false

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FourierFreeBalabanFibreGapAndCert4D

namespace Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D

/-- **Forged1 (lattice-measure control on `linkHaar4D SU2Group (cube4 2)`):**
    Weakens `0 < m_cov` to `0 ≤ m_cov` in `allTorus_fibre_coercivity_of_patch_bound`.
    Must be rejected by the Lean typechecker. -/
theorem forged1_zero_mcov_su2_linkHaar4D
    (emb : Plaquette4D (cube4 2) → Fin 1 → Plaquette4D (cube4 2))
    {m_cov : ℕ} (hm_weak : 0 ≤ m_cov)
    (hcov : ∀ q : Plaquette4D (cube4 2),
      (Finset.univ.filter (fun bp : Plaquette4D (cube4 2) × Fin 1 ↦ emb bp.1 bp.2 = q)).card ≤
        m_cov)
    (c_fib : (Link4D (cube4 2) → SU2Group) → Plaquette4D (cube4 2) → Fin 1 → ℝ)
    (γ_win : ℝ)
    (hpatch : ∀ (U : Link4D (cube4 2) → SU2Group) (b : Plaquette4D (cube4 2)),
      γ_win * ∑ i : Fin 1, (c_fib U b i) ^ 2 ≤
        ∑ p : Fin 1, (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (emb b p))) ^ 2)
    (hi1 : Integrable (fun U : Link4D (cube4 2) → SU2Group ↦
      (γ_win / (m_cov : ℝ)) * ∑ b : Plaquette4D (cube4 2), ∑ i : Fin 1, (c_fib U b i) ^ 2)
      (linkHaar4D SU2Group (cube4 2)))
    (hi2 : Integrable (fun U : Link4D (cube4 2) → SU2Group ↦
      ∑ q : Plaquette4D (cube4 2), (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)) ^ 2)
      (linkHaar4D SU2Group (cube4 2))) :
    ∫ U : Link4D (cube4 2) → SU2Group,
      (γ_win / (m_cov : ℝ)) * ∑ b : Plaquette4D (cube4 2), ∑ i : Fin 1, (c_fib U b i) ^ 2
      ∂(linkHaar4D SU2Group (cube4 2)) ≤
    ∫ U : Link4D (cube4 2) → SU2Group,
      ∑ q : Plaquette4D (cube4 2), (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)) ^ 2
      ∂(linkHaar4D SU2Group (cube4 2)) :=
  integral_mono hi1 hi2 fun U ↦
    allTorus_fibre_coercivity_of_patch_bound emb hm_weak hcov
      (fun q ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U q)) (c_fib U) γ_win (hpatch U)

end Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D
