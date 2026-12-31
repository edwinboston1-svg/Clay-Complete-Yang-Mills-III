import Aperanton.FourierFreeBalabanFibreGapAndCert4D

set_option autoImplicit false

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FourierFreeBalabanFibreGapAndCert4D

namespace Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D

theorem ffbf1_probe_rat_ldl (x : Fin 2 → ℝ) :
    (((1 / 2 : ℚ) : ℝ) / (56 : ℝ)) * ∑ i : Fin 2, (56 : ℝ) * (x i) ^ 2 ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        x i * ((if i = j then (1 / 2 : ℚ) else 0 : ℚ) : ℝ) * x j :=
  quadForm_weighted_lower_of_rat_ldl
    (fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℚ) else 0)
    (fun _ _ ↦ 0) (fun _ ↦ 0) (1 / 2 : ℚ)
    (by norm_num) (fun _ ↦ le_rfl)
    (fun _ _ ↦ by simp only [mul_zero, Finset.sum_const_zero, add_zero])
    (fun _ ↦ (56 : ℝ)) (by norm_num) (fun _ ↦ le_rfl) x

theorem ffbf2_probe_schur_dual
    (D₀ Y : Fin 2 → Fin 2 → ℝ) (D_ext : Fin 2 → Fin 2 → ℝ) (γ_win : ℝ)
    (horth : ∀ (e : Fin 2) (i : Fin 2), ∑ p : Fin 2, D_ext p e * Y p i = 0)
    (hpsd : ∀ c₀ : Fin 2 → ℝ,
      γ_win * ∑ i : Fin 2, (c₀ i) ^ 2 ≤
        ∑ i : Fin 2, ∑ j : Fin 2, c₀ i * schurDualMatrix D₀ Y i j * c₀ j)
    (c₀ c_ext : Fin 2 → ℝ) :
    γ_win * ∑ i : Fin 2, (c₀ i) ^ 2 ≤
      ∑ p : Fin 2, (∑ i : Fin 2, D₀ p i * c₀ i + ∑ e : Fin 2, D_ext p e * c_ext e) ^ 2 :=
  openPatch_dual_witness_schur_lower_bound D₀ Y D_ext γ_win horth hpsd c₀ c_ext

theorem ffbf3_probe_su2_linkHaar4D_torus (p₀ : Plaquette4D (cube4 2)) :
    ∫ U : Link4D (cube4 2) → SU2Group,
      ((1 : ℝ) / ((1 : ℕ) : ℝ)) *
        ∑ _b : Fin 1, ∑ _i : Fin 1,
          (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) ^ 2
      ∂(linkHaar4D SU2Group (cube4 2)) ≤
    ∫ U : Link4D (cube4 2) → SU2Group,
      ∑ _q : Fin 1,
        (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) ^ 2
      ∂(linkHaar4D SU2Group (cube4 2)) := by
  have hcont_p : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
      (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) ^ 2) :=
    ((continuous_charPlaq SU2Group su2FundRep).comp
      (continuous_plaquetteHolonomy4D SU2Group p₀)).pow 2
  have hcont_rhs : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
      ∑ _q : Fin 1, (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) ^ 2) :=
    continuous_finsetSum _ fun _ _ ↦ hcont_p
  have hcont_lhs : Continuous (fun U : Link4D (cube4 2) → SU2Group ↦
      ((1 : ℝ) / ((1 : ℕ) : ℝ)) *
        ∑ _b : Fin 1, ∑ _i : Fin 1,
          (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun _ _ ↦ hcont_p)
  refine integral_mono
    (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun U ↦ ?_
  refine allTorus_fibre_coercivity_of_patch_bound
    (B := Fin 1) (P := Fin 1) (F₀ := Fin 1) (QTorus := Fin 1)
    (fun b _ ↦ b) (m_cov := 1) Nat.zero_lt_one ?_
    (fun _ ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀))
    (fun _ _ ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p₀)) 1 ?_
  · intro q
    have hq : q = 0 := Subsingleton.elim q 0
    subst hq
    decide
  · intro _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, le_refl]

theorem ffbf4_probe_twoChannel
    {β β' φ φ' : ℝ} (hβ'_pos : 0 < β') (hβ'_le : β' ≤ β)
    (hφ_le : φ ≤ kpTubeCeiling (1 / 2) 1 1 1 β)
    (hφ'_step : φ' ≤ (1 / 2 : ℝ) * φ + 1 / β ^ 2 + 1 * Real.exp (-(1 * β))) :
    φ' ≤ kpTubeCeiling (1 / 2) 1 1 1 β' :=
  kpTubeCeiling_step_invariant (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hβ'_pos hβ'_le hφ_le hφ'_step

end Aperanton.Probes.FourierFreeBalabanFibreGapAndCert4D
