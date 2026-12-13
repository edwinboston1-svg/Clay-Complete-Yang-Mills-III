/-
  Aperanton/ConnectedFourPointNonGaussian.lean -- ΔΙΟΡΘΩΣΙΣ (`diorthosis` / `ymlg_`), Module 2:
    Exact Gaussian Wick Vanishing of `connectedFourPointWick` & `connectedCumulantCoincident`,
    Binomial Shift Invariance of the Fourth Connected Cumulant (`X ↦ X + c`),
    Closed-Form Strict Negativity of the 2D `SU(2)` Cylinder Heat-Kernel Connected 4-Point
    Function `su2CylinderConnected4Pt κ d1 d2 d3 < 0` (`KA1` Coincident Value `-1`, `KA2`),
    and Continuum `NotGeneralizedFree` Transfer from `ConnectedCumulant4 < 0`.

  Serves: `DOCS/III-DIORTHOSIS-THE-CONTINUUM-WIGHTMAN-RESTORATION-PREREGISTRATION.md`,
          `STDLIB/scripts/diorthosis_gate.sh`.
  Honest Scope Boundary (Law 51):
    Classical mathematics (Wick's theorem, fourth cumulant algebra, 2D `SU(2)` heat-kernel
    Casimir eigenvalues `0, 3/4, 2`) carries `W = 0`. `connected_cumulant4_neg_of_tendsto`
    takes the uniform lattice cumulant ceiling `U4_lat m ≤ -c4` (`0 < c4`) and
    `Tendsto U4_lat atTop (nhds (ConnectedCumulant4 𝔇 a))` as explicit hypotheses.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.LatticeGaugeModel4D

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.ConnectedFourPoint

open Filter Topology

/-- Connected 4-point Schwinger cumulant subtracting the three Gaussian Wick contractions:
    `S_4^c(1,2,3,4) = S_4(1,2,3,4) - (S_2(1,2) S_2(3,4) + S_2(1,3) S_2(2,4) + S_2(1,4) S_2(2,3))`. -/
def connectedFourPointWick (S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 : ℝ) : ℝ :=
  S4 - (S2_12 * S2_34 + S2_13 * S2_24 + S2_14 * S2_23)

/-- General (non-centered) coincident fourth cumulant in raw moments `m_k = ⟨X^k⟩`:
    `κ_4 = m_4 - 4 m_3 m_1 - 3 m_2^2 + 12 m_2 m_1^2 - 6 m_1^4`. -/
def connectedCumulantCoincident (m1 m2 m3 m4 : ℝ) : ℝ :=
  m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4

/-- Exact 2D `SU(2)` cylinder heat-kernel full 4-point Wilson character correlator across
    area separations `(d1, d2, d3)` with quadratic Casimir rates `C_2(1/2) = 3/4` (factor `3/2`
    on two fundamental lines) and `C_2(1) = 2` (rate `2 * 2 = 4` in the spin-1 channel). -/
noncomputable def su2Cylinder4PtFull (κ d1 d2 d3 : ℝ) : ℝ :=
  Real.exp (-((3 / 2 : ℝ) * κ * (d1 + d3))) * (1 + Real.exp (-(4 * κ * d2)))

/-- Gaussian Wick sum of the three 2-point pairings for the 2D `SU(2)` cylinder character
    correlator across ordered separations `(d1, d2, d3)`:
    `S_2(1,2) S_2(3,4) + S_2(1,3) S_2(2,4) + S_2(1,4) S_2(2,3)`. -/
noncomputable def su2Cylinder4PtGaussian (κ d1 d2 d3 : ℝ) : ℝ :=
  Real.exp (-((3 / 2 : ℝ) * κ * (d1 + d3))) * (1 + 2 * Real.exp (-(3 * κ * d2)))

/-- Connected 4-point Wilson character correlator on the 2D `SU(2)` cylinder (`W4` Theorem B(f)). -/
noncomputable def su2CylinderConnected4Pt (κ d1 d2 d3 : ℝ) : ℝ :=
  su2Cylinder4PtFull κ d1 d2 d3 - su2Cylinder4PtGaussian κ d1 d2 d3

/-- Exact Wick vanishing: every Gaussian 4-point factorization has zero `connectedFourPointWick`,
    and every centered Gaussian moment profile `m_1 = 0, m_4 = 3 m_2^2` has zero fourth cumulant. -/
theorem gaussian_wick_connected_four_point_zero
    (S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 m2 m3 : ℝ) :
    connectedFourPointWick
        (S2_12 * S2_34 + S2_13 * S2_24 + S2_14 * S2_23)
        S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 = 0 ∧
      connectedCumulantCoincident 0 m2 m3 (3 * m2 ^ 2) = 0 := by
  unfold connectedFourPointWick connectedCumulantCoincident
  constructor <;> ring

/-- Exact translation invariance (`P6`): shifting a random variable `X ↦ X + c` transforms raw
    moments binomially and leaves `connectedCumulantCoincident` identically unchanged. -/
theorem connectedCumulantCoincident_shift_invariant (m1 m2 m3 m4 c : ℝ) :
    connectedCumulantCoincident
        (m1 + c)
        (m2 + 2 * c * m1 + c ^ 2)
        (m3 + 3 * c * m2 + 3 * c ^ 2 * m1 + c ^ 3)
        (m4 + 4 * c * m3 + 6 * c ^ 2 * m2 + 4 * c ^ 3 * m1 + c ^ 4) =
      connectedCumulantCoincident m1 m2 m3 m4 := by
  unfold connectedCumulantCoincident
  ring

/-- Exact closed form, coincident Haar character value `-1` (`KA1`), and strict negativity (`KA2`)
    of `su2CylinderConnected4Pt κ d1 d2 d3` for all `0 ≤ κ`, `0 ≤ d2`, and `d1, d3 ∈ ℝ`. -/
theorem su2_cylinder_connected_4pt_strictly_negative :
    (∀ κ d1 d2 d3 : ℝ,
      su2CylinderConnected4Pt κ d1 d2 d3 =
        Real.exp (-((3 / 2 : ℝ) * κ * (d1 + d3))) *
          (Real.exp (-(4 * κ * d2)) - 2 * Real.exp (-(3 * κ * d2)))) ∧
    (∀ κ : ℝ,
      su2CylinderConnected4Pt κ 0 0 0 = -1 ∧
        connectedCumulantCoincident 0 1 0 2 = -1) ∧
    (∀ {κ d2 : ℝ}, 0 ≤ κ → 0 ≤ d2 → ∀ d1 d3 : ℝ,
      su2CylinderConnected4Pt κ d1 d2 d3 < 0) := by
  have hform : ∀ κ d1 d2 d3 : ℝ,
      su2CylinderConnected4Pt κ d1 d2 d3 =
        Real.exp (-((3 / 2 : ℝ) * κ * (d1 + d3))) *
          (Real.exp (-(4 * κ * d2)) - 2 * Real.exp (-(3 * κ * d2))) := by
    intro κ d1 d2 d3
    unfold su2CylinderConnected4Pt su2Cylinder4PtFull su2Cylinder4PtGaussian
    ring
  refine ⟨hform, ?_, ?_⟩
  · intro κ
    constructor
    · rw [hform]
      simp
      norm_num
    · unfold connectedCumulantCoincident
      norm_num
  · intro κ d2 hκ hd2 d1 d3
    rw [hform]
    have harg : -(4 * κ * d2) ≤ -(3 * κ * d2) := by nlinarith
    have hexp_le : Real.exp (-(4 * κ * d2)) ≤ Real.exp (-(3 * κ * d2)) :=
      Real.exp_le_exp.mpr harg
    have hexp3_pos : 0 < Real.exp (-(3 * κ * d2)) := Real.exp_pos _
    have hdiff_neg : Real.exp (-(4 * κ * d2)) - 2 * Real.exp (-(3 * κ * d2)) < 0 := by
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hdiff_neg

/-- An `SU(2)` Haar character moment profile `(⟨a⟩ = 0, ⟨a^2⟩ = 1, ⟨a^4⟩ = 2)` on a continuum
    `EuclideanDatum` has `ConnectedCumulant4 𝔇 a = -1 < 0` and proves `𝔇.NotGeneralizedFree`. -/
theorem su2_character_moment_profile_not_generalized_free
    (𝔇 : Aperanton.EuclideanDatum) (a : 𝔇.Obs) (ha : a ∈ 𝔇.fields)
    (hm1 : 𝔇.ev a = 0) (hm2 : 𝔇.ev (a ^ 2) = 1) (hm4 : 𝔇.ev (a ^ 4) = 2) :
    Aperanton.LatticeGaugeModel4D.ConnectedCumulant4 𝔇 a = -1 ∧
      Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant 𝔇 ∧
      𝔇.NotGeneralizedFree := by
  have hcum : Aperanton.LatticeGaugeModel4D.ConnectedCumulant4 𝔇 a = -1 := by
    unfold Aperanton.LatticeGaugeModel4D.ConnectedCumulant4
    rw [hm1, map_zero, sub_zero, hm4, hm2]
    norm_num
  have hneg : Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant 𝔇 :=
    ⟨a, ha, by linarith⟩
  exact ⟨hcum, hneg,
    Aperanton.LatticeGaugeModel4D.notGeneralizedFree_of_hasNegativeConnectedFourCumulant hneg⟩

/-- Continuum limit preservation of strict fourth-cumulant negativity: if lattice fourth cumulants
    satisfy `U4_lat m ≤ -c4` (`0 < c4`) eventually and converge to `ConnectedCumulant4 𝔇 a` for
    `a ∈ 𝔇.fields`, then `ConnectedCumulant4 𝔇 a ≤ -c4 < 0` and `𝔇.NotGeneralizedFree`. -/
theorem connected_cumulant4_neg_of_tendsto
    {𝔇 : Aperanton.EuclideanDatum} {a : 𝔇.Obs} {U4_lat : ℕ → ℝ} {c4 : ℝ} {M0 : ℕ}
    (ha : a ∈ 𝔇.fields) (hc4 : 0 < c4)
    (hlat_neg : ∀ m : ℕ, M0 ≤ m → U4_lat m ≤ -c4)
    (hlim : Filter.Tendsto U4_lat Filter.atTop
      (nhds (Aperanton.LatticeGaugeModel4D.ConnectedCumulant4 𝔇 a))) :
    Aperanton.LatticeGaugeModel4D.ConnectedCumulant4 𝔇 a ≤ -c4 ∧
      Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant 𝔇 ∧
      𝔇.NotGeneralizedFree := by
  have hev : ∀ᶠ m : ℕ in Filter.atTop, U4_lat m ≤ -c4 :=
    Filter.eventually_atTop.mpr ⟨M0, hlat_neg⟩
  have hle : Aperanton.LatticeGaugeModel4D.ConnectedCumulant4 𝔇 a ≤ -c4 :=
    le_of_tendsto hlim hev
  have hneg : Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant 𝔇 :=
    ⟨a, ha, by linarith⟩
  exact ⟨hle, hneg,
    Aperanton.LatticeGaugeModel4D.notGeneralizedFree_of_hasNegativeConnectedFourCumulant hneg⟩

/-- Constructive Gaussian vs. non-Gaussian datum dichotomy welded to `LatticeGaugeModel4D`:
    `ultralocalGaussianDatum` is refused (`¬ HasNegativeConnectedFourCumulant`), whereas
    `nonGaussianTwoStateDatum` satisfies `HasNegativeConnectedFourCumulant` and `NotGeneralizedFree`. -/
theorem gaussian_vs_non_gaussian_datum_dichotomy :
    (¬ Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant
        Aperanton.LatticeGaugeModel4D.ultralocalGaussianDatum) ∧
      Aperanton.LatticeGaugeModel4D.HasNegativeConnectedFourCumulant
        Aperanton.LatticeGaugeModel4D.nonGaussianTwoStateDatum ∧
      Aperanton.LatticeGaugeModel4D.nonGaussianTwoStateDatum.NotGeneralizedFree :=
  ⟨Aperanton.LatticeGaugeModel4D.ultralocalGaussianDatum_not_hasNegativeConnectedFourCumulant,
    Aperanton.LatticeGaugeModel4D.nonGaussianTwoStateDatum_hasNegativeConnectedFourCumulant,
    Aperanton.LatticeGaugeModel4D.notGeneralizedFree_of_hasNegativeConnectedFourCumulant
      Aperanton.LatticeGaugeModel4D.nonGaussianTwoStateDatum_hasNegativeConnectedFourCumulant⟩

#print axioms gaussian_wick_connected_four_point_zero
#print axioms connectedCumulantCoincident_shift_invariant
#print axioms su2_cylinder_connected_4pt_strictly_negative
#print axioms su2_character_moment_profile_not_generalized_free
#print axioms connected_cumulant4_neg_of_tendsto
#print axioms gaussian_vs_non_gaussian_datum_dichotomy

end Aperanton.ConnectedFourPoint
