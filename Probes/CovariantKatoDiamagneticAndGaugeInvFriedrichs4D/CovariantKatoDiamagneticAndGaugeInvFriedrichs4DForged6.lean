import Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

set_option autoImplicit false

namespace Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged6

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4D

-- Forged 6 (written 2026-12-02): ONE open HYPOTHESIS of the slab doubling step `MO-GI3c` is
-- bent and handed to the module's own row. The row asks the mixing bound of the two conditional
-- expectations with a cosine `ε < 1`; here it is asked with the cosine `1`, the bound that
-- costs nothing (a covariance is at most the root of the product of the two variances). Every
-- other clause is as the row asks it. The unbent copy is `k_mogi3c_su2` of the second positive
-- text.
theorem forged_slab_doubling_with_the_mixing_bound_at_cosine_one
    {N : Fin 4 → ℕ} [∀ ρ, NeZero (N ρ)]
    {W : (Link4D N → SU2Group) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {K : ℕ} (hK : 1 ≤ K) (A A' : Fin K → Finset (Link4D N))
    {Γ_sub ε C_collar δ_mix : ℝ} (hΓ : 0 < Γ_sub) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hC : 0 ≤ C_collar)
    {f : (Link4D N → SU2Group) → ℝ} {Kf : ℝ} (hf : Measure.Obs f Kf)
    (R_comm : Fin K → ℝ)
    (hpoinc₁ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (f ω - condExpSub (probHaar SU2Group) W (A j) f ω) ^ 2) ≤
        ∑ s ∈ A j, Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (gibbsFluctProj (probHaar SU2Group) W s f ω) ^ 2))
    (hpoinc₂ : ∀ j : Fin K,
      Γ_sub * Measure.gibbs (probHaar SU2Group) W (fun ω ↦
          (condExpSub (probHaar SU2Group) W (A j) f ω -
            condExpSub (probHaar SU2Group) W (A' j)
              (condExpSub (probHaar SU2Group) W (A j) f) ω) ^ 2) ≤
        (∑ s ∈ Finset.univ \ A j, Measure.gibbs (probHaar SU2Group) W
          (fun ω ↦ (gibbsFluctProj (probHaar SU2Group) W s f ω) ^ 2)) + R_comm j)
    (hmix_bent : ∀ j : Fin K,
      |gibbsCov (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A j) f)
        (condExpSub (probHaar SU2Group) W (A' j)
          (condExpSub (probHaar SU2Group) W (A j) f))| ≤
      1 * Real.sqrt (gibbsVar (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A j) f) *
        gibbsVar (probHaar SU2Group) W (condExpSub (probHaar SU2Group) W (A' j)
          (condExpSub (probHaar SU2Group) W (A j) f))))
    (hcollar_avg : (∑ j : Fin K, R_comm j) ≤
      C_collar * heatBathDirichlet (probHaar SU2Group) W f +
        (K : ℝ) * δ_mix * gibbsVar (probHaar SU2Group) W f) :
    (((1 - ε ^ 2) * Γ_sub - δ_mix) / (1 + C_collar / (K : ℝ))) *
        gibbsVar (probHaar SU2Group) W f ≤
      heatBathDirichlet (probHaar SU2Group) W f :=
  kSlab_averaged_poincare_doubling_step (probHaar SU2Group) hW hK A A' hΓ hε0 hε1 hC hf R_comm
    hpoinc₁ hpoinc₂ hmix_bent hcollar_avg

end Aperanton.CovariantKatoDiamagneticAndGaugeInvFriedrichs4DForged6
