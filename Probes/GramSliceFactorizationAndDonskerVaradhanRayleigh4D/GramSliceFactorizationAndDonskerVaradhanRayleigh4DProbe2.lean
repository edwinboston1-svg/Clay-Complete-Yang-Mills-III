import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4DProbe2

open Filter Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.Klitys
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control drops `+ gramModeDegMean ... / β` from the
-- conclusion of the second part of `GSFD1c`).
theorem unbent_forged1
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)] (K : ℕ) (β : ℝ) (hβ : 0 < β)
    (i : SliceMode M 3 K) (hi : 0 < gramEig SU3Group M su3FundRep β K i) :
    gramFactoredRayleigh SU3Group M su3FundRep β K i /
      gramEig SU3Group M su3FundRep β K i =
        gramModeSpatialMean SU3Group M su3FundRep β K i +
          gramModeDegMean SU3Group M su3FundRep β K i / β := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : SecondCountableTopology SU3Group := inferInstance
  let i6 : MeasurableSpace SU3Group := inferInstance
  let i7 : BorelSpace SU3Group := inferInstance
  exact (@gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg
    SU3Group i1 i2 i3 i4 i5 i6 i7 M instM 3 K su3FundRep β hβ).2.1 hi

-- The unbent copy of `Forged2` (the control drops `densityKL` from the conclusion of the third
-- part of `GSFD2a`).
theorem unbent_forged2
    (p q Φ : SU3Group → ℝ) (hp : Continuous p) (hp_nn : ∀ g, 0 ≤ p g)
    (hp_int : ∫ g, p g ∂(probHaar SU3Group) = 1)
    (hq : Continuous q) (hq_pos : ∀ g, 0 < q g)
    (hq_int : ∫ g, q g ∂(probHaar SU3Group) = 1)
    (hΦ : Continuous Φ) (η : ℝ) :
    η * (∫ g, Φ g * p g ∂(probHaar SU3Group)) ≤
      densityKL (probHaar SU3Group) p q +
        Real.log (∫ g, Real.exp (η * Φ g) * q g ∂(probHaar SU3Group)) := by
  let i1 : TopologicalSpace SU3Group := inferInstance
  let i2 : CompactSpace SU3Group := inferInstance
  let i3 : MeasurableSpace SU3Group := inferInstance
  let i4 : OpensMeasurableSpace SU3Group := inferInstance
  let i5 : IsFiniteMeasure (probHaar SU3Group) := inferInstance
  exact (@gibbs_nonneg_and_donsker_varadhan_density SU3Group i1 i2 i3 i4
    (probHaar SU3Group) i5 p q Φ hp hp_nn hp_int hq hq_pos hq_int hΦ η).2.2

-- The unbent copy of `Forged3` (the control drops the factor `2` under the square root in the
-- conclusion of the first part of `GSFD2c`).
theorem unbent_forged3
    (p₁ p₀ q S : SU3Group → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hp₁ : Continuous p₁) (hp₁_nn : ∀ g, 0 ≤ p₁ g)
    (hp₁_int : ∫ g, p₁ g ∂(probHaar SU3Group) = 1)
    (hp₀ : Continuous p₀) (hp₀_nn : ∀ g, 0 ≤ p₀ g)
    (hp₀_int : ∫ g, p₀ g ∂(probHaar SU3Group) = 1)
    (hq : Continuous q) (hq_pos : ∀ g, 0 < q g)
    (hq_int : ∫ g, q g ∂(probHaar SU3Group) = 1)
    (hS : Continuous S)
    (hsubg : ∀ η : ℝ,
      Real.log (∫ g, Real.exp (η * (S g - ∫ z, S z * q z ∂(probHaar SU3Group))) *
        q g ∂(probHaar SU3Group)) ≤ σ ^ 2 * η ^ 2 / 2) :
    |(∫ g, S g * p₁ g ∂(probHaar SU3Group)) - (∫ g, S g * q g ∂(probHaar SU3Group))| ≤
      σ * Real.sqrt (2 * densityKL (probHaar SU3Group) p₁ q) := by
  let i1 : TopologicalSpace SU3Group := inferInstance
  let i2 : CompactSpace SU3Group := inferInstance
  let i3 : MeasurableSpace SU3Group := inferInstance
  let i4 : OpensMeasurableSpace SU3Group := inferInstance
  let i5 : IsFiniteMeasure (probHaar SU3Group) := inferInstance
  exact (@subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound SU3Group i1 i2 i3 i4
    (probHaar SU3Group) i5 p₁ p₀ q S σ hσ hp₁ hp₁_nn hp₁_int hp₀ hp₀_nn hp₀_int
    hq hq_pos hq_int hS hsubg).1

-- The unbent copy of `Forged4` (the control asks the rates with `C β * 2 ^ k` for
-- `C β * (k + 1)` in the hypothesis of `GSFD3d`, the row that ends at (UNB)).
theorem unbent_forged4
    (M : ℕ) (hM : 0 < M) (C : ℝ → ℝ) (hC_cont : Continuous C)
    (hrates : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf SU3Group su3IsCompactConnectedSimpleLieGroup (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates SU3Group (slice4 (2 ^ k * M))
            su3IsCompactConnectedSimpleLieGroup.carrier.rep b K (2 ^ k * M) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 ^ k * M) (slice4 (2 ^ k * M)) +
            γ_up * polyAxis0Defect SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.rep
              b K (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) ≤
            C β * ((k : ℝ) + 1)) :
    UnboundedCold
      (swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : T2Space SU3Group := inferInstance
  let i6 : SecondCountableTopology SU3Group := inferInstance
  let i7 : MeasurableSpace SU3Group := inferInstance
  let i8 : BorelSpace SU3Group := inferInstance
  exact @unboundedCold_of_summed_factored_rayleigh_linear_slopes
    SU3Group i1 i2 i3 i4 i5 i6 i7 i8 su3IsCompactConnectedSimpleLieGroup M hM C hC_cont hrates

-- The unbent copy of `Forged5` and of `Forged6`: `GSFD3d` at SU(2), kept whole, the hypothesis
-- as the row asks it (the sublevel `1 / 75`; the interval `Icc β (β + δ)`).
theorem unbent_forged5_6
    {M : ℕ} (hM : 0 < M) {C : ℝ → ℝ} (hC_cont : Continuous C)
    (hrates : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2))
        (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq
        β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates (SUNGroup 2) (slice4 (2 ^ k * M))
            (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
            b K (2 ^ k * M) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
              b K (2 ^ k * M) (slice4 (2 ^ k * M)) +
            γ_up * polyAxis0Defect (SUNGroup 2)
              (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.rep
              b K (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) ≤
            C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)).carrier.wilsonPlaq) :=
  unboundedCold_of_summed_factored_rayleigh_linear_slopes (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (Nat.le_refl 2)) hM hC_cont hrates

-- `GSFD3c` at the kernel's SU(2) objects, kept whole: the slope of the swap defect at the side
-- `2 * N` from the summed rates of the truncations on an interval to the right of `β`.
theorem k_gsfd3c_su2
    {β δ S : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
      ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
        GramSummedFactoredRates SU2Group (slice4 N) su2FundRep b K N γ_dn γ_up ∧
        2 * γ_dn * polyAxis0Defect SU2Group su2FundRep b K N (slice4 N) +
          γ_up * polyAxis0Defect SU2Group su2FundRep b K (2 * N) (slice4 N) ≤ S) :
    defectSlope (charPlaq SU2Group su2FundRep) β (2 * N) ≤ S :=
  defectSlope_le_of_eventually_summed_factored_rates SU2Group su2FundRep hβ hδ N hev

-- `GSFD1a` (parts 3 and 4) and `GSFD3a` (parts 1 and 3) at the kernel's SU(2) objects: no
-- hypothesis beyond `0 < β`.
theorem k_gsfd1a_gsfd3a_su2
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) {β : ℝ} (hβ : 0 < β) :
    (gramFactoredDeriv SU2Group M su2FundRep β K).IsHermitian ∧
    (∀ Γ Δ : SliceMode M 2 K,
      HasDerivAt (fun b ↦ gramSlice SU2Group M su2FundRep b (K := K) Γ Δ)
        (gramFactoredDeriv SU2Group M su2FundRep β K Γ Δ) β) ∧
    (∀ i : SliceMode M 2 K,
      0 ≤ gramModeDegMean SU2Group M su2FundRep β K i ∧
      gramModeDegMean SU2Group M su2FundRep β K i ≤ (K * Fintype.card (Link3D M) : ℕ)) ∧
    (∀ (n : ℕ) [DecidableEq (SliceMode M 2 K)],
      (∑ i : SliceMode M 2 K,
        (gramEig SU2Group M su2FundRep β K i) ^ n * gramModeDegMean SU2Group M su2FundRep β K i) =
      (Matrix.diagonal (fun Γ : SliceMode M 2 K ↦ (sliceModeDeg Γ : ℝ)) *
        (gramSlice SU2Group M su2FundRep β (K := K)) ^ n).trace) := by
  have h1 := avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored
    SU2Group M su2FundRep (K := K) hβ
  have h3 := gramModeDegMean_bounds_and_exact_trace_sum SU2Group M su2FundRep hβ K
  exact ⟨h1.2.2.1, h1.2.2.2, h3.1, h3.2.2.1⟩

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6
#print axioms k_gsfd3c_su2
#print axioms k_gsfd1a_gsfd3a_su2

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4DProbe2
