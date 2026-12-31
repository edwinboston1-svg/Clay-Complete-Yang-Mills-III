import Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

set_option autoImplicit false

open MeasureTheory Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

namespace Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D

theorem tcgb1_probe_bernoulli :
    1 - (1 / 2 : ℝ) ^ 4 ≤ ((4 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) :=
  one_sub_pow_le_nat_mul_one_sub (by norm_num) (by norm_num) 4

theorem tcgb2_probe_su2_linkHaar4D (p₀ : Plaquette4D (boxFull4D 1)) :
    let E : (Link4D (boxFull4D 1) → SU2Group) → ℝ :=
      fun U ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)
    let A := ∫ U, (1 : ℝ) * (E U + Real.log 1) ∂(linkHaar4D SU2Group (boxFull4D 1))
    Real.exp (-A) ≤ ∫ U, Real.exp (-E U) ∂(linkHaar4D SU2Group (boxFull4D 1)) := by
  have hE : Continuous (fun U : Link4D (boxFull4D 1) → SU2Group ↦
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) :=
    (continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy4D SU2Group p₀)
  have hF_int : Integrable (fun U : Link4D (boxFull4D 1) → SU2Group ↦
      (1 : ℝ) * (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀) + Real.log 1))
      (linkHaar4D SU2Group (boxFull4D 1)) :=
    (continuous_const.mul (hE.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZ_int : Integrable (fun U : Link4D (boxFull4D 1) → SU2Group ↦
      Real.exp (-charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)))
      (linkHaar4D SU2Group (boxFull4D 1)) :=
    (Real.continuous_exp.comp hE.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact gibbs_bogoliubov_partition_lower_bound (linkHaar4D SU2Group (boxFull4D 1))
    (fun _ ↦ zero_lt_one) (integrable_const 1)
    (by rw [integral_const, probReal_univ, one_smul]) hF_int hZ_int

theorem tcgb3_probe_six_beta_cancel {β u z_6β : ℝ}
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : 0 < z_6β) :
    ((1 : ℕ) : ℝ) * ((6 * β) * u - Real.log z_6β) +
        β * ∑ _p ∈ (Finset.univ : Finset (Fin 1)), (1 - u ^ 4) ≤
      ((1 : ℕ) : ℝ) * (6 * β - Real.log z_6β) :=
  (cotree_vmf_six_beta_exact_cancellation (Finset.univ : Finset (Fin 1)) (fun _ ↦ 4) 1
    (by decide) hβ hu0 hu1 hz).1

theorem tcgb4_probe_antitone_mean :
    -Real.log (Real.exp (-1)) ≤ 1 ∧ (1 : ℝ) ≤ (1 : ℝ) / 1 :=
  antitone_expect_le_neg_log_partition_div (f := fun x ↦ x) (S_mean := fun _ ↦ 1)
    zero_lt_one rfl (by rw [Real.log_exp, neg_neg])
    (fun x _ ↦ hasDerivAt_id x) continuousOn_const (fun _ _ ↦ le_rfl) le_rfl

end Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D
