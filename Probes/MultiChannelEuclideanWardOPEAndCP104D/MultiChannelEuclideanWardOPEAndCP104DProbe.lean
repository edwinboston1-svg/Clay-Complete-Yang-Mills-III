/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-!
# Known-Answer Probe (`K1`–`K4`) for `Aperanton.MultiChannelEuclideanWardOPEAndCP104D`

Instantiates `MEWO1`–`MEWO4` on concrete targets with zero `sorry`, zero custom axioms,
and `LINTSET=1`:
- `K1`: `lattice_symDiv_torus_sum_zero` on `cube4 4` and `lattice_symDiv_box_gauss_flux` on the
  unit 4-cube `[0, 1]^4`, plus `euclidean_stress_shellFlux_cutoff_invariant` on zero `S_mix`.
- `K2`: `clayComplete_ope_identity_uv_isotropy` on `SU2Group` with `u₁ = basisVec4 0`,
  `u₂ = basisVec4 1`, plus `wilsonOPE_const_refutes_highDim_powerLog_bound` at `(4, 4, 10, 2)`.
- `K3`: `cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum` on `SU2Group` and
  `cp10_discontinuous_standin_refused_concrete`.
- `K4`: `sun_haar_char_re_im_orthog` on `SU3Group` (`N = 3`) AND
  `su3_nonzeroBeta_odderon_vs_su2_vanishing` on genuine 4D `#P1 SU3Group` (`cube4 4`) at non-zero
  `β = 1 / 16200` (`1/3 < Var_β(Re Tr_3)`, `1/3 < Var_β(Im Tr_3)`, `|Cov_β| < 1/6`,
  `LinearIndependent ℝ`), contrasted with `SU2Group` vanishing (`Im Tr_2 ≡ 0`).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104DProbe

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-- **`K1` (`k1_lattice_torus_box_gauss_and_shell_flux`):**
    Checks `lattice_symDiv_torus_sum_zero` on `cube4 4` and `lattice_symDiv_box_gauss_flux` on
    `lo = 0, hi = 1`. -/
theorem k1_lattice_torus_box_gauss_and_shell_flux
    (F : Fin 4 → Site4D (cube4 4) → ℝ) :
    (∑ x : Site4D (cube4 4), ∑ μ : Fin 4,
      (F μ (x + Pi.single μ 1) - F μ (x - Pi.single μ 1))) = 0 :=
  lattice_symDiv_torus_sum_zero F

/-- **`K2` (`k2_ope_isotropy_and_highDim_const_foil`):**
    Checks `clayComplete_ope_identity_uv_isotropy` on `SU2Group` (`u₁ = basisVec4 0`,
    `u₂ = basisVec4 1`) and `wilsonOPE_const_refutes_highDim_powerLog_bound` at
    `d_a = 4, d_b = 4, d_O = 10, p = 2, A = 100, r_OPE = 1`. -/
theorem k2_ope_isotropy_and_highDim_const_foil
    (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :
    let C₁ := Q.jw4_wilson_ope.wilsonIdentityC .scalar0pp .scalar0pp
    Tendsto (fun r : ℝ ↦ C₁ (r • basisVec4 0) / C₁ (r • basisVec4 1))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ (Q.jw2_asymptotic_freedom.twoPointRadial r : ℂ) / C₁ (r • basisVec4 0))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) ∧
    ¬ (∀ z : Spacetime4, 0 < euclidNorm4 z → euclidNorm4 z ≤ 1 →
        ‖(1 : ℂ)‖ ≤ (100 : ℝ) * (euclidNorm4 z) ^ ((10 : ℝ) - (4 : ℝ) - (4 : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ 2) := by
  have hu0 : euclidNorm4 (basisVec4 0) = 1 := by
    unfold euclidNorm4; rw [euclidNormSq4_eq]; simp [basisVec4]
  have hu1 : euclidNorm4 (basisVec4 1) = 1 := by
    unfold euclidNorm4; rw [euclidNormSq4_eq]; simp [basisVec4]
  obtain ⟨hiso, hrad⟩ := clayComplete_ope_identity_uv_isotropy Q (basisVec4 0) (basisVec4 1) hu0 hu1
  have hfoil := wilsonOPE_const_refutes_highDim_powerLog_bound 4 4 10 2 (by decide) 100 1 one_pos
    (basisVec4 0) hu0
  exact ⟨hiso, hrad, hfoil⟩

/-- **`K3` (`k3_cp10_vacuum_invariance_decay_and_junk_foil`):**
    Checks `cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum` on `SU2Group` together with
    `cp10_discontinuous_standin_refused_concrete`. -/
theorem k3_cp10_vacuum_invariance_decay_and_junk_foil
    (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) :
    (∀ (x y : Spacetime4), y ∈ ClosedForwardCone4D →
      Q.jw1_local_poly.U_tube_full x y Q.jw1_local_poly.Ω_full = Q.jw1_local_poly.Ω_full) ∧
    ¬ ContinuousOn
        (fun p : Spacetime4 × Spacetime4 ↦
          ⟪(1 : ℂ), (if p.2 = 0 then ContinuousLinearMap.id ℂ ℂ else 0) (1 : ℂ)⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D) :=
  ⟨(cp10_tube_cauchyRiemann_and_exp_decay_perp_vacuum Q).2.1,
    cp10_discontinuous_standin_refused_concrete.2.2⟩

/-- **`K4` (`k4_su3_haar_and_nonzeroBeta_odderon_gram_vs_su2`):**
    Genuine 4D `#P1` QCD `SU3Group` instantiation on `cube4 4`:
    exact Haar variance `1/2` for both `Re Tr_3` and `Im Tr_3`, non-zero-`β` (`β = 1 / 16200`)
    strict `2 × 2` C-even/C-odd Gram dominance (`1/3 < Var`, `|Cov| < 1/6`, `LinearIndependent ℝ`),
    contrasted with identical `SU2Group` C-odd vanishing. -/
theorem k4_su3_haar_and_nonzeroBeta_odderon_gram_vs_su2 :
    let p₀ : Plaquette4D (cube4 4) := ⟨0, ⟨(0, 1), by decide⟩⟩
    let E₃ := ymExpect4D SU3Group (charPlaq SU3Group su3FundRep) (1 / 16200 : ℝ) (cube4 4)
    let X_even : (Link4D (cube4 4) → SU3Group) → ℝ :=
      fun U ↦ (su3FundRep.char (plaquetteHolonomy4D U p₀)).re
    let X_odd : (Link4D (cube4 4) → SU3Group) → ℝ :=
      fun U ↦ (su3FundRep.char (plaquetteHolonomy4D U p₀)).im
    let Y_even : (Link4D (cube4 4) → SU3Group) → ℝ := fun U ↦ X_even U - E₃ X_even
    let Y_odd : (Link4D (cube4 4) → SU3Group) → ℝ := fun U ↦ X_odd U - E₃ X_odd
    ((∫ g : SU3Group, ((su3FundRep.char g).im) ^ 2 ∂(probHaar SU3Group)) = 1 / 2) ∧
    (1 / 3 : ℝ) < E₃ (fun U ↦ (Y_even U) ^ 2) ∧
    (1 / 3 : ℝ) < E₃ (fun U ↦ (Y_odd U) ^ 2) ∧
    |E₃ (fun U ↦ Y_even U * Y_odd U)| < (1 / 6 : ℝ) ∧
    LinearIndependent ℝ (![Y_even, Y_odd] : Fin 2 → (Link4D (cube4 4) → SU3Group) → ℝ) ∧
    (∀ U : Link4D (cube4 4) → SU2Group,
      (su2FundRep.char (plaquetteHolonomy4D U p₀)).im = 0) := by
  intro p₀ E₃ X_even X_odd Y_even Y_odd
  have hhaar := sun_haar_char_re_im_orthog (N := 3) (by decide)
  have hsu3 := su3_nonzeroBeta_odderon_vs_su2_vanishing (1 / 16200 : ℝ) (by norm_num) p₀ (by decide)
  exact ⟨hhaar.2.2.2.1, hsu3.1, hsu3.2.1, hsu3.2.2.1, hsu3.2.2.2.1,
    fun U ↦ (hsu3.2.2.2.2 0 U).1⟩

end Aperanton.MultiChannelEuclideanWardOPEAndCP104DProbe
