import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
  SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4DProbe2.lean (written 2026-12-02).

  A second positive text for `SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`. Three of the
  four controls of the landing bend the CONCLUSION of a row (the whole term is refused); the
  second bends a hypothesis. This text holds the unbent copies of all four (the same statements
  and the same explicit calls, with the row's own conclusion and hypothesis), and the (UNB) part
  of `ratio_bar45_descent_to_sixteen_cold80` kept whole at `SU(3)`: the unbent copy of the two
  controls written with this text (`Forged5` bends the bar of the base window `hbase700`,
  `Forged6` bends the ceiling of the cumulative step error `hcum_131`).

  Nothing here proves (UNB): the row takes the single-step contract, the cold base window and
  the bound on the cumulative step error as given.
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Probe2

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-- The unbent copy of `Forged1` and `Forged2`: both parts of the direct weld, the error at most
`131 / 6300`, the cold box at sixteen times the side. -/
theorem unbent_forged1_forged2
    (r₀ M₀ : ℕ) (β b_stop m : ℝ)
    (hbase : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (13 ^ r₀ * M₀) ≤
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ + m)
    (hm : m ≤ 131 / 6300) :
    swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (16 * (13 ^ r₀ * M₀)) ≤ 1 / 80 :=
  (@direct_bar45_to_sixteen_cold80_of_base700_and_error
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su3IsCompactConnectedSimpleLieGroup.repDim
    su3IsCompactConnectedSimpleLieGroup.carrier
    13 r₀ M₀ β b_stop m hbase hdesc hm).2

/-- The unbent copy of `Forged3`: the variance constant of the row, `(∑ c ^ 2) / 4`. -/
theorem unbent_forged3
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)]
    (s : Link3D M → SU3Group → ℝ) (hs : ∀ ℓ, Continuous (s ℓ))
    (c : Link3D M → ℝ) (hc_nn : ∀ ℓ, 0 ≤ c ℓ)
    (hosc : ∀ ℓ (u v : SU3Group), |s ℓ u - s ℓ v| ≤ c ℓ) (η : ℝ) :
    Real.log (∫ U : Link3D M → SU3Group,
        Real.exp (η * ((∑ ℓ : Link3D M, s ℓ (U ℓ)) -
          ∫ W : Link3D M → SU3Group, (∑ ℓ : Link3D M, s ℓ (W ℓ))
            ∂sliceHaar3D SU3Group M))
        ∂sliceHaar3D SU3Group M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / 4) / 2 :=
  (@sliceHaar3D_additive_link_subgaussian_mgf
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    M instM s hs c hc_nn hosc η).2

/-- The unbent copy of `Forged4`: the martingale row with its denominator `(1 - α_Dob) ^ 2`. -/
theorem unbent_forged4
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)]
    (q S : (Link3D M → SU3Group) → ℝ)
    (hq_cont : Continuous q) (hq_nn : ∀ U, 0 ≤ q U)
    (hq_mass : ∫ U, q U ∂sliceHaar3D SU3Group M = 1)
    (hS_cont : Continuous S)
    (α_Dob : ℝ) (hα_nn : 0 ≤ α_Dob) (hα_lt1 : α_Dob < 1)
    (R : Link3D M → Link3D M → ℝ) (hR_nn : ∀ i j, 0 ≤ R i j)
    (hrow : ∀ i : Link3D M, (∑ j : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (hcol : ∀ j : Link3D M, (∑ i : Link3D M, R i j) ≤ 1 / (1 - α_Dob))
    (c : Link3D M → ℝ) (hc_nn : ∀ ℓ : Link3D M, 0 ≤ c ℓ)
    (e : Link3D M ≃ Fin (Fintype.card (Link3D M)))
    (Δ : ℕ → (Link3D M → SU3Group) → ℝ) (d : ℕ → ℝ) (hd_nn : ∀ k, 0 ≤ d k)
    (htel : ∀ U : Link3D M → SU3Group,
      S U - (∫ W, S W * q W ∂sliceHaar3D SU3Group M) =
        ∑ k ∈ Finset.range (Fintype.card (Link3D M)), Δ k U)
    (hd_dob : ∀ k (hk : k < Fintype.card (Link3D M)),
      d k ≤ ∑ ℓ : Link3D M, R (e.symm ⟨k, hk⟩) ℓ * c ℓ)
    (hpeel : ∀ (η : ℝ) (k : ℕ), k < Fintype.card (Link3D M) →
      (∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) *
          Real.exp (η * Δ k U) * q U ∂sliceHaar3D SU3Group M) ≤
        Real.exp (η ^ 2 * (d k) ^ 2 / 8) *
          ∫ U, (∏ j ∈ Finset.range k, Real.exp (η * Δ j U)) * q U ∂sliceHaar3D SU3Group M)
    (η : ℝ) :
    Real.log (∫ U, Real.exp (η * (S U - ∫ W, S W * q W ∂sliceHaar3D SU3Group M)) * q U
        ∂sliceHaar3D SU3Group M) ≤
      η ^ 2 * ((∑ ℓ : Link3D M, (c ℓ) ^ 2) / (4 * (1 - α_Dob) ^ 2)) / 2 :=
  @martingale_dobrushin_slice_subgaussian_mgf_le
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    M instM q S hq_cont hq_nn hq_mass hS_cont
    α_Dob hα_nn hα_lt1 R hR_nn hrow hcol c hc_nn e Δ d hd_nn htel hd_dob hpeel η

/-- The unbent copy of `Forged5` and `Forged6`: the (UNB) part of the ratio descent at `SU(3)`,
with the base window under `1 / 700` and the cumulative step error at most `131 / 6300`. -/
theorem unbent_forged5_forged6
    {b : ℕ} {β_floor β_UV : ℝ}
    (S : SingleStepRatioBar45Contract su3IsCompactConnectedSimpleLieGroup.carrier
      b β_floor β_UV)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hbase700 : ∀ b_stop ∈ Set.Icc β_floor β_UV,
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ ≤ 1 / 700)
    (hcum_131 : ∀ (β : ℝ), β_floor ≤ β → ∀ (r₀ : ℕ),
      (∀ k < r₀, β_UV < iterRatioCoupling S β k) →
      (∑ k ∈ Finset.range r₀, S.stepErr (iterRatioCoupling S β k)) ≤ 131 / 6300) :
    UnboundedCold (swapDefect4D SU3Group
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  (@ratio_bar45_descent_to_sixteen_cold80
    SU3Group inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su3IsCompactConnectedSimpleLieGroup.repDim
    su3IsCompactConnectedSimpleLieGroup.carrier
    b β_floor β_UV S M₀ hM₀ hbase700 hcum_131).2

#print axioms unbent_forged1_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_forged6

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Probe2
