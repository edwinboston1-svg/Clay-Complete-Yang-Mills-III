/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SliceTransferDeriv4D
import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Gram-Slice Factorization, Donsker–Varadhan Variational Bound, and Summed `CWCS1b` Bridge
(`Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`, `GSFD1`–`GSFD4`)

Addresses `§9BI.3`–`§9BI.5` and `#70` / `#74` on the single-point Rayleigh slope ratios
`μ_i / λ_i` of the finite-rank transfer matrix `gramSlice G M R β (K := K)` at `0 < β`:

1. **`GSFD1` (`avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored`,
   `gramModeDensity_prob_and_orthogonality`,
   `gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg`):**
   Factors `avgSliceFeat G R β Γ V` into `halfSpat3D G R β K V * (√β)^(sliceModeDeg Γ) *
   avgUnitSliceLink G R Γ V`, where `avgUnitSliceLink` is completely `β`-independent. This yields a
   singularity-free `0 < β` derivative `gramFactoredDeriv = gramSpatialDeriv + gramDegAntiComm` and,
   for every eigenmode `i` with `0 < gramEig G M R β K i`, a unit-mass gauge-invariant spatial
   probability density `gramModeDensity` (`|f_i|^2 * spatWeight3D`) satisfying:
   `gramFactoredRayleigh i / gramEig i = gramModeSpatialMean i + gramModeDegMean i / β`
   with **zero `1 / λ_i` blowup**, and with excited degree `gramModeDegMean i ≥ 0` dropping out of
   `μ_{i₀} / λ_{i₀} - μ_i / λ_i ≤ (gramModeSpatialMean i₀ - gramModeSpatialMean i) +
   gramModeDegMean i₀ / β`.
2. **`GSFD2` (`gibbs_nonneg_and_donsker_varadhan_density`,
   `gramModeSpatialMean_diff_le_donsker_varadhan`,
   `subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound`):**
   Proves exact continuous-density Gibbs non-negativity (`0 ≤ densityKL μ p q`) and
   Donsker–Varadhan duality (`η * ∫ Φ p dμ ≤ densityKL μ p q + log ∫ exp(η * Φ) q dμ`, `W = 0`),
   instantiates it on `gramModeDensity` against the 3D spatial Gibbs state `spatGibbsDensity`
   (cancelling `spatWeight3D` inside `log(ρ_i / q) = log(Z_{3D} * |f_i|^2)`), and optimizes over
   `η` under explicit spatial sub-Gaussian variance `σ^2` (`|∫ S p dμ - ∫ S q dμ| ≤
   σ * √(2 * densityKL μ p q)`).
3. **`GSFD3` (`gramModeDegMean_bounds_and_exact_trace_sum`,
   `polyAxis0Defect_deriv_le_of_summed_factored_rates`,
   `defectSlope_le_of_eventually_summed_factored_rates`,
   `unboundedCold_of_summed_factored_rayleigh_linear_slopes`):**
   Proves `0 ≤ gramModeDegMean i ≤ K * |Link3D M|`, the eigenbasis-free trace identity
   `∑_i (gramEig i)^n * gramModeDegMean i = (diagonal sliceModeDeg * T^n).trace`, unconditional
   `§9BI.5` soft volume bounds, the summed eigenbasis-free (`§9BI.3`) Rényi-`1/2` derivative bound
   on `polyAxis0Defect`, exact `K → ∞` difference-quotient transfer to `SwapDefectSlope4D`'s
   `defectSlope` (zero derivative-limit interchange), and the `§9BI.4` weld into `CWCS1b`
   (`unboundedCold_of_continuous_linear_slopes`).
4. **`GSFD4` (`su2_su3_gramFactorization_and_donsker_varadhan_checks`,
   `twoPoint_donsker_varadhan_sharpness_and_bhanotCreutz_coexistence_foil`):**
   Unconditional `SU(2)` and `SU(3)` checks at `0 < β`, 2-point tilted-Gibbs variational sharpness,
   and the compiled Bhanot–Creutz / `SU(N ≥ 5)` first-order coexistence wing foil (`#74`, `q =
   1 / 150`: `2 log(1 + q) - log(1 + q^2) < 1 / 75` strictly inside the `1 / 75` sublevel while
   `(S_1 - S_0) / log(1 / q) = (Δe / log 150) * L * M^3` scales with volume unless single-phase
   spatial log-MGF concentration holds).

## Attribution & Freshness (`W = 0` on classical tools)

Gibbs' inequality (`log u ≤ u - 1`), Donsker–Varadhan variational duality, Legendre
`η`-optimization, and one-variable mean-value / right-slope calculus are classical (`W = 0`).
Real-matrix `TD1`–`TD3` are imported from `Aperanton.SliceTransferDeriv4D` and `CWCS1b` from
`Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D`.

## What this file does not prove

* On a Bhanot–Creutz or `SU(N ≥ 5)` first-order coexistence wing (`#74`), macroscopic phase
  coexistence gives `σ_sp^2 = Ω(M^6)` and `(S_1 - S_0) / log(λ_0 / λ_1) = Ω(L * M^3)` inside the
  `1 / 75` sublevel (and even on a single-phase product measure, global `σ_sp * √(2 D_KL)` carries
  `O(M^{3/2})` unless eigenstate localization is used, `#75`); hence spatial log-MGF variance
  `σ_sp^2` and summed factored Rayleigh rates remain explicit hypotheses in `GSFD2`–`GSFD3` and are
  not proved unconditionally for Wilson's measure above strong coupling.
* `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved. The
  four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.SliceTransferDeriv4D
open Aperanton.Klitys
open Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.SUNCompactSimpleLieGroup4D

noncomputable section

/-! ## Section 1 (`GSFD1`): Exact Gram-Slice Coupling Factorization & Zero-`1/λ_i` Rayleigh Split -/

/-- Total temporal character expansion degree `∑_e (Γ e).deg` of a spatial slice mode `Γ`. -/
def sliceModeDeg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (Γ : SliceMode M d K) : ℕ :=
  ∑ e : Link3D M, (Γ e).deg.1

/-- `β`-independent `1 / √(n!)`-normalized link-character product of a spatial slice mode `Γ`. -/
def unitSliceLinkProd (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  ∏ e : Link3D M,
    ((Real.sqrt (((Γ e).deg.1.factorial : ℝ)))⁻¹ *
      ∏ r : Fin (Γ e).deg.1, baseModeFn G R ((Γ e).modes r) (V e))

/-- `β`-independent gauge-projected spatial link-character core on `Site3D M → G`. -/
def avgUnitSliceLink (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  ∫ g : Site3D M → G, unitSliceLinkProd G R Γ (gauge3D g V) ∂(siteHaar3D G M)

/-- Coupling derivative `∂_β wPoly(β, K, g)` of the truncated single-plaquette polymer weight. -/
def wPolyDerivGSFD (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) : ℝ :=
  ∑ n ∈ Finset.range (K + 1),
    ((n : ℝ) * (β * shiftedChar G R g) ^ (n - 1) * shiftedChar G R g) / (n.factorial : ℝ)

/-- Logarithmic coupling derivative `(∂_β wPoly) / wPoly` of a single spatial plaquette weight. -/
def wPolyScore (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) : ℝ :=
  wPolyDerivGSFD G R β K g / wPoly G R β K g

/-- Gauge-invariant truncated spatial slice score `S_{sp, K}(β, V) = ∂_β log spatWeight3D`. -/
def spatSliceScore (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  ∑ p : Plaquette3D M, wPolyScore G R β K (plaquetteHolonomy3D V p)

/-- Spatial multiplication part of `∂_β gramSlice`: `∫ S_{sp, K} avg_Γ avg_Δ dV`. -/
def gramSpatialDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D M → G,
    spatSliceScore G R β K V * avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V
      ∂(sliceHaar3D G M)

/-- Temporal degree anti-commutator `((deg Γ + deg Δ) / (2 * β)) * T_{Γ, Δ}`. -/
def gramDegAntiComm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦
    ((((sliceModeDeg Γ + sliceModeDeg Δ : ℕ) : ℝ)) / (2 * β)) *
      gramSlice G M R β (K := K) Γ Δ

/-- Exact two-piece coupling derivative `gramSpatialDeriv + gramDegAntiComm` of `gramSlice`. -/
def gramFactoredDeriv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  gramSpatialDeriv G M R β K + gramDegAntiComm G M R β K

private def hermUnitary {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) : Matrix I I ℝ :=
  hA.eigenvectorUnitary.1

private lemma hermUnitary_frame {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    (hermUnitary hA)ᵀ * hermUnitary hA = 1 ∧
    hermUnitary hA * (hermUnitary hA)ᵀ = 1 ∧
    A = hermUnitary hA * Matrix.diagonal hA.eigenvalues * (hermUnitary hA)ᵀ := by
  have hspecH : A = hermUnitary hA * Matrix.diagonal hA.eigenvalues * (hermUnitary hA)ᴴ := by
    simpa [hermUnitary, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp] using hA.spectral_theorem
  have hUUH : (hermUnitary hA)ᴴ * hermUnitary hA = 1 :=
    (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1
  have hUUH' : hermUnitary hA * (hermUnitary hA)ᴴ = 1 :=
    (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2
  have hT : (hermUnitary hA)ᴴ = (hermUnitary hA)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  rw [hT] at hspecH hUUH hUUH'
  exact ⟨hUUH, hUUH', hspecH⟩

/-- Classical orthonormal eigenvector `ψ_i(Γ)` of `gramSlice G M R β (K := K)`, aligned with
    `SwapDefectTraceRung4D.gramEig`. -/
def gramEigVec (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) : SliceMode M d K → ℝ :=
  fun Γ ↦ (@hermUnitary (SliceMode M d K) inferInstance (Classical.decEq _)
    (gramSlice G M R β (K := K)) (gramSlice_isHermitian G M R β (K := K))) Γ i

private lemma hermUnitary_eq_gramEigVec (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} [inst : DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) (β : ℝ) (Γ i : SliceMode M d K) :
    hermUnitary (gramSlice_isHermitian G M R β (K := K)) Γ i =
      gramEigVec G M R β K i Γ := by
  have h : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst h
  rfl

private lemma eigenvalues_eq_gramEig_gsfd (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} [inst : DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice_isHermitian G M R β (K := K)).eigenvalues = gramEig G M R β K := by
  have h : inst = Classical.decEq _ := Subsingleton.elim _ _
  subst h
  rfl

/-- Normalized spatial wave-function `f_i(V)` in `L^2(spatWeight3D dμ_slice)` for `λ_i > 0`. -/
def gramModeWaveFn (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  (Real.sqrt (gramEig G M R β K i))⁻¹ *
    ∑ Γ : SliceMode M d K,
      gramEigVec G M R β K i Γ * (Real.sqrt β) ^ (sliceModeDeg Γ) *
        avgUnitSliceLink G R Γ V

/-- Spatial probability density `ρ_i(V) = |f_i(V)|^2 * spatWeight3D(β, K, V)` on `sliceHaar3D`. -/
def gramModeDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  (gramModeWaveFn G M R β K i V) ^ 2 * spatWeight3D G R β K V

/-- Expected temporal mode degree `⟨sliceModeDeg⟩_i = ∑_Γ deg(Γ) |ψ_i(Γ)|^2` in eigenmode `i`. -/
def gramModeDegMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) : ℝ :=
  ∑ Γ : SliceMode M d K, (sliceModeDeg Γ : ℝ) * (gramEigVec G M R β K i Γ) ^ 2

/-- Spatial score expectation `∫ S_{sp, K}(β, V) ρ_i(V) dV` in eigenmode `i`. -/
def gramModeSpatialMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) : ℝ :=
  ∫ V : Link3D M → G,
    spatSliceScore G R β K V * gramModeDensity G M R β K i V ∂(sliceHaar3D G M)

/-- Single-point diagonal Rayleigh expectation `⟨ψ_i | gramFactoredDeriv | ψ_i⟩` at `(β, K)`. -/
def gramFactoredRayleigh (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i : SliceMode M d K) : ℝ :=
  ∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
    gramEigVec G M R β K i Γ * gramFactoredDeriv G M R β K Γ Δ *
      gramEigVec G M R β K i Δ

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), ih, pow_succ]

private lemma prod_pow_eq_pow_sum {ι : Type*} (s : Finset ι) (a : ℝ) (f : ι → ℕ) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hjt ih =>
    rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih, pow_add]

private lemma continuous_unitSliceLinkProd (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (unitSliceLinkProd G R Γ) := by
  unfold unitSliceLinkProd
  refine continuous_finsetProd _ fun e _ ↦ continuous_const.mul ?_
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_baseModeFn G R ((Γ e).modes r)).comp (continuous_apply e)

private lemma continuous_avgUnitSliceLink (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (avgUnitSliceLink G R Γ) := by
  have hcomp : Continuous (fun p : (Link3D M → G) × (Site3D M → G) ↦
      unitSliceLinkProd G R Γ (gauge3D p.2 p.1)) :=
    (continuous_unitSliceLinkProd G R Γ).comp
      ((continuous_gauge3D_pair G (M := M)).comp (continuous_snd.prodMk continuous_fst))
  have hint := continuous_integral_compact (siteHaar3D G M)
    (fun V g ↦ unitSliceLinkProd G R Γ (gauge3D g V)) hcomp
  unfold avgUnitSliceLink
  exact hint

private lemma avgUnitSliceLink_gauge3D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K)
    (h : Site3D M → G) (V : Link3D M → G) :
    avgUnitSliceLink G R Γ (gauge3D h V) = avgUnitSliceLink G R Γ V := by
  unfold avgUnitSliceLink
  simp_rw [← gauge3D_mul]
  let me : (Site3D M → G) ≃ᵐ (Site3D M → G) := (Homeomorph.mulRight h).toMeasurableEquiv
  have hmp : MeasurePreserving me (siteHaar3D G M) (siteHaar3D G M) :=
    measurePreserving_siteHaar3D_mul_right G h
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

private lemma avgSliceFeat_eq_factored (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (Γ : SliceMode M d K) (V : Link3D M → G) :
    avgSliceFeat G R β Γ V =
      halfSpat3D G R β K V * (Real.sqrt β) ^ (sliceModeDeg Γ) *
        avgUnitSliceLink G R Γ V := by
  have hlink : ∀ W : Link3D M → G,
      (∏ e : Link3D M, polyModeFn G R β (Γ e) (W e)) =
        (Real.sqrt β) ^ (sliceModeDeg Γ) * unitSliceLinkProd G R Γ W := fun W ↦ by
    have hpt : ∀ e : Link3D M,
        polyModeFn G R β (Γ e) (W e) =
          (Real.sqrt β) ^ ((Γ e).deg.1) *
            ((Real.sqrt (((Γ e).deg.1.factorial : ℝ)))⁻¹ *
              ∏ r : Fin (Γ e).deg.1, baseModeFn G R ((Γ e).modes r) (W e)) := fun e ↦ by
      unfold polyModeFn
      rw [Real.sqrt_div (pow_nonneg hβ _), sqrt_pow_of_nonneg hβ, div_eq_mul_inv]
      ring
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum]
    rfl
  unfold avgSliceFeat avgUnitSliceLink
  have hcongr : ∀ g : Site3D M → G,
      rawSliceFeat G R β Γ (gauge3D g V) =
        (halfSpat3D G R β K V * (Real.sqrt β) ^ (sliceModeDeg Γ)) *
          unitSliceLinkProd G R Γ (gauge3D g V) := fun g ↦ by
    unfold rawSliceFeat
    rw [halfSpat3D_gauge3D G R β K g V, hlink (gauge3D g V)]
    ring
  simp_rw [hcongr]
  rw [MeasureTheory.integral_const_mul]

private lemma wPolyScore_bounds_and_conj (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (u h : G) :
    0 ≤ wPolyScore G R β K u ∧
    wPolyScore G R β K u ≤ shiftedChar G R u ∧
    shiftedChar G R u ≤ 2 * (d : ℝ) + 1 ∧
    wPolyScore G R β K (h * u * h⁻¹) = wPolyScore G R β K u := by
  have hch_abs := abs_charPlaq_le_dim G R u
  have hsh_lo : 1 ≤ shiftedChar G R u := by
    unfold shiftedChar
    linarith [(abs_le.mp hch_abs).1]
  have hsh_hi : shiftedChar G R u ≤ 2 * (d : ℝ) + 1 := by
    unfold shiftedChar
    linarith [(abs_le.mp hch_abs).2]
  have hw_lo : 1 ≤ wPoly G R β K u := (wPoly_bounds G R hβ K u).1
  have hw_pos : 0 < wPoly G R β K u := lt_of_lt_of_le zero_lt_one hw_lo
  have hder_nn : 0 ≤ wPolyDerivGSFD G R β K u := by
    unfold wPolyDerivGSFD
    refine Finset.sum_nonneg fun n _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg hβ (le_trans zero_le_one hsh_lo)) _)) (le_trans zero_le_one hsh_lo)
  have hder_le : wPolyDerivGSFD G R β K u ≤ shiftedChar G R u * wPoly G R β K u := by
    cases K with
    | zero =>
      have hz : wPolyDerivGSFD G R β 0 u = 0 := by
        unfold wPolyDerivGSFD
        simp
      rw [hz]
      exact mul_nonneg (le_trans zero_le_one hsh_lo) hw_pos.le
    | succ m =>
      have hsplit : wPolyDerivGSFD G R β (m + 1) u =
          shiftedChar G R u * wPoly G R β m u := by
        unfold wPolyDerivGSFD wPoly
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_div, add_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [Nat.add_sub_cancel, hfac]
        field_simp [hn_ne, hf_ne]
      have hmono : wPoly G R β m u ≤ wPoly G R β (m + 1) u := by
        unfold wPoly
        conv_rhs => rw [Finset.sum_range_succ]
        have hterm : 0 ≤ (β * shiftedChar G R u) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
          div_nonneg (pow_nonneg (mul_nonneg hβ (le_trans zero_le_one hsh_lo)) _)
            (Nat.cast_nonneg _)
        linarith
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hmono (le_trans zero_le_one hsh_lo)
  have hconj_sh : shiftedChar G R (h * u * h⁻¹) = shiftedChar G R u := by
    unfold shiftedChar
    rw [charPlaq_conj G R h u]
  have hconj_der : wPolyDerivGSFD G R β K (h * u * h⁻¹) = wPolyDerivGSFD G R β K u := by
    unfold wPolyDerivGSFD
    simp_rw [hconj_sh]
  refine ⟨div_nonneg hder_nn hw_pos.le, ?_, hsh_hi, ?_⟩
  · rw [wPolyScore, div_le_iff₀ hw_pos]
    exact hder_le
  · unfold wPolyScore
    rw [hconj_der, wPoly_conj G R β K h u]

private lemma continuous_spatSliceScore (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) :
    Continuous (spatSliceScore G R β K : (Link3D M → G) → ℝ) := by
  unfold spatSliceScore wPolyScore
  refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
  have hhol : Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  have hnum : Continuous (fun V : Link3D M → G ↦
      wPolyDerivGSFD G R β K (plaquetteHolonomy3D V p)) := by
    unfold wPolyDerivGSFD shiftedChar
    refine continuous_finsetSum _ fun n _ ↦ ?_
    have hc : Continuous (fun V : Link3D M → G ↦
        (d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy3D V p)) :=
      (continuous_const.add (continuous_charPlaq G R)).comp hhol
    exact (((continuous_const.mul ((continuous_const.mul hc).pow (n - 1))).mul hc).div_const _)
  have hden : Continuous (fun V : Link3D M → G ↦
      wPoly G R β K (plaquetteHolonomy3D V p)) := (continuous_wPoly G R β K).comp hhol
  exact hnum.div hden fun V ↦
    (lt_of_lt_of_le zero_lt_one (wPoly_bounds G R hβ K _).1).ne'

private lemma hasDerivAt_wPolyGSFD (G : Type*) [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) :
    HasDerivAt (fun b ↦ wPoly G R b K g) (wPolyDerivGSFD G R β K g) β := by
  unfold wPoly wPolyDerivGSFD
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hd := (((hasDerivAt_id β).mul_const (shiftedChar G R g)).pow n).div_const (n.factorial : ℝ)
  simpa only [id_eq, one_mul, Pi.pow_apply] using hd

private lemma hasDerivAt_sqrt_pow (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ ↦ (Real.sqrt b) ^ m)
      (((m : ℝ) / (2 * β)) * (Real.sqrt β) ^ m) β := by
  cases m with
  | zero =>
    have heq : (fun b : ℝ ↦ (Real.sqrt b) ^ 0) = fun _ ↦ 1 := by
      funext b
      simp
    rw [heq]
    simpa using hasDerivAt_const β (1 : ℝ)
  | succ k =>
    have hs := (hasDerivAt_id β).sqrt hβ.ne'
    have hp := hs.pow (k + 1)
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
    have hsr_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hval : ((k + 1 : ℕ) : ℝ) * (Real.sqrt β) ^ (k + 1 - 1) * (1 / (2 * Real.sqrt β)) =
        ((((k + 1 : ℕ) : ℝ)) / (2 * β)) * (Real.sqrt β) ^ (k + 1) := by
      rw [Nat.add_sub_cancel, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * (Real.sqrt β) ^ k * (1 / (2 * Real.sqrt β))
          = (((k + 1 : ℕ) : ℝ) * (Real.sqrt β) ^ k * Real.sqrt β) /
              (2 * (Real.sqrt β * Real.sqrt β)) := by
            field_simp [hsr_ne]
        _ = ((((k + 1 : ℕ) : ℝ)) / (2 * β)) * ((Real.sqrt β) ^ k * Real.sqrt β) := by
            rw [hsq]
            ring
    dsimp only [id_eq] at hp
    rwa [hval] at hp

private lemma hasDerivAt_integral_global_compact {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F F' : ℝ → Y → ℝ) (β : ℝ)
    (hF_cont : Continuous (fun p : ℝ × Y ↦ F p.1 p.2))
    (hF'_cont : Continuous (fun p : ℝ × Y ↦ F' p.1 p.2))
    (hF_deriv : ∀ (b : ℝ) (y : Y), HasDerivAt (fun t ↦ F t y) (F' b y) b) :
    HasDerivAt (fun b ↦ ∫ y : Y, F b y ∂μ) (∫ y : Y, F' β y ∂μ) β := by
  have hK : IsCompact (Metric.closedBall β 1 ×ˢ (Set.univ : Set Y)) :=
    (isCompact_closedBall β 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hFy : ∀ b : ℝ, Continuous (F b) := fun b ↦
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have hF'y : Continuous (F' β) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := β) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b ↦ (hFy b).aestronglyMeasurable)
    ((hFy β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'y.aestronglyMeasurable
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (hb : b ∈ Metric.ball β 1) ↦
      hC (b, y) ⟨Metric.ball_subset_closedBall hb, Set.mem_univ y⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (_ : b ∈ Metric.ball β 1) ↦
      hF_deriv b y)).2

private lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (b : ℝ)
    (hf : ∀ q ∈ s, HasDerivAt (f q) (f' q) b) :
    HasDerivAt (fun t ↦ ∏ q ∈ s, f q t)
      (∑ q ∈ s, f' q * ∏ r ∈ s.erase q, f r b) b := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const b (1 : ℝ)
  | @insert a t hat ih =>
    have hprod : (fun x ↦ ∏ q ∈ insert a t, f q x) =
        fun x ↦ f a x * ∏ q ∈ t, f q x := by
      funext x
      exact Finset.prod_insert hat
    rw [hprod, Finset.sum_insert hat, Finset.erase_insert hat]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    have hm := (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hval : f' a * (∏ q ∈ t, f q b) +
        f a b * (∑ q ∈ t, f' q * ∏ r ∈ t.erase q, f r b) =
        f' a * (∏ r ∈ t, f r b) +
          ∑ x ∈ t, f' x * ∏ r ∈ (insert a t).erase x, f r b := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ≠ x := fun h ↦ hat (h ▸ hx)
      have hna : a ∉ t.erase x := fun ha ↦ hat (Finset.mem_erase.mp ha).2
      rw [Finset.erase_insert_of_ne hax, Finset.prod_insert hna]
      ring
    rwa [hval] at hm

private def spatWeight3DPolyDeriv (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (b : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  ∑ p : Plaquette3D M,
    wPolyDerivGSFD G R b K (plaquetteHolonomy3D V p) *
      ∏ q ∈ @Finset.erase _ (Classical.decEq _) Finset.univ p,
        wPoly G R b K (plaquetteHolonomy3D V q)

private lemma spatWeight3DPolyDeriv_eq_score_mul (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb : 0 ≤ b) (K : ℕ) (V : Link3D M → G) :
    spatWeight3DPolyDeriv G R b K V = spatSliceScore G R b K V * spatWeight3D G R b K V := by
  let hdec : DecidableEq (Plaquette3D M) := Classical.decEq _
  unfold spatWeight3DPolyDeriv spatSliceScore
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hw_pos : 0 < wPoly G R b K (plaquetteHolonomy3D V p) :=
    lt_of_lt_of_le zero_lt_one (wPoly_bounds G R hb K _).1
  unfold spatWeight3D wPolyScore
  have hsplit := @Finset.mul_prod_erase (Plaquette3D M) ℝ _ hdec Finset.univ
    (fun q ↦ wPoly G R b K (plaquetteHolonomy3D V q)) p (Finset.mem_univ p)
  rw [← hsplit, ← mul_assoc, div_mul_cancel₀ _ hw_pos.ne']

/-- **`GSFD1a` (`avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored`).**
    1. Exact coupling-homogeneity factorization of `avgSliceFeat` (`0 ≤ β`),
    2. Non-negativity, `(2d + 1) * |Plaquette3D M|` ceiling, and gauge invariance of
       `spatSliceScore`, and
    3. Unconditional Hermitian two-piece `HasDerivAt` of `gramSlice G M R b (K := K)` at every
       `0 < β` (`gramFactoredDeriv = gramSpatialDeriv + gramDegAntiComm`). -/
theorem avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    (∀ (Γ : SliceMode M d K) (V : Link3D M → G),
      avgSliceFeat G R β Γ V =
        halfSpat3D G R β K V * (Real.sqrt β) ^ (sliceModeDeg Γ) *
          avgUnitSliceLink G R Γ V) ∧
    (∀ (V : Link3D M → G) (g : Site3D M → G),
      0 ≤ spatSliceScore G R β K V ∧
      spatSliceScore G R β K V ≤
        (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) ∧
      spatSliceScore G R β K (gauge3D g V) = spatSliceScore G R β K V) ∧
    (gramFactoredDeriv G M R β K).IsHermitian ∧
    (∀ Γ Δ : SliceMode M d K,
      HasDerivAt (fun b ↦ gramSlice G M R b (K := K) Γ Δ)
        (gramFactoredDeriv G M R β K Γ Δ) β) := by
  have hscore_props : ∀ (V : Link3D M → G) (g : Site3D M → G),
      0 ≤ spatSliceScore G R β K V ∧
      spatSliceScore G R β K V ≤
        (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) ∧
      spatSliceScore G R β K (gauge3D g V) = spatSliceScore G R β K V := by
    intro V g
    refine ⟨Finset.sum_nonneg fun p _ ↦
        (wPolyScore_bounds_and_conj G R hβ.le K (plaquetteHolonomy3D V p) 1).1, ?_, ?_⟩
    · calc spatSliceScore G R β K V
          ≤ ∑ _p : Plaquette3D M, (2 * (d : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hbnd := wPolyScore_bounds_and_conj G R hβ.le K (plaquetteHolonomy3D V p) 1
            exact hbnd.2.1.trans hbnd.2.2.1
        _ = (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    · unfold spatSliceScore
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy3D_gauge3D g V p]
      exact (wPolyScore_bounds_and_conj G R hβ.le K (plaquetteHolonomy3D V p) (g p.1)).2.2.2
  have hherm : (gramFactoredDeriv G M R β K).IsHermitian := by
    ext Γ Δ
    simp only [Matrix.conjTranspose_apply, star_trivial, gramFactoredDeriv, Matrix.add_apply,
      gramSpatialDeriv, gramDegAntiComm]
    have h1 : (∫ V : Link3D M → G,
        spatSliceScore G R β K V * avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V
          ∂(sliceHaar3D G M)) =
        ∫ V : Link3D M → G,
          spatSliceScore G R β K V * avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V
            ∂(sliceHaar3D G M) :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
    have h2 : gramSlice G M R β (K := K) Δ Γ = gramSlice G M R β (K := K) Γ Δ := by
      have hH := gramSlice_isHermitian G M R β (K := K)
      have happly := congrFun (congrFun hH Γ) Δ
      simpa [Matrix.conjTranspose_apply] using happly
    rw [h1, h2, Nat.add_comm (sliceModeDeg Δ) (sliceModeDeg Γ)]
  refine ⟨fun Γ V ↦ avgSliceFeat_eq_factored G R hβ.le Γ V, hscore_props, hherm, fun Γ Δ ↦ ?_⟩
  set m : ℕ := sliceModeDeg Γ + sliceModeDeg Δ
  set H : (Link3D M → G) → ℝ := fun V ↦ avgUnitSliceLink G R Γ V * avgUnitSliceLink G R Δ V
  have hH_cont : Continuous H :=
    (continuous_avgUnitSliceLink G R Γ).mul (continuous_avgUnitSliceLink G R Δ)
  have hhol_cont : ∀ q : Plaquette3D M,
      Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V q) := fun q ↦
    (((continuous_apply (q.1, q.2.1.1)).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
      (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
      (continuous_apply (q.1, q.2.1.2)).inv
  have hw_pair : Continuous (fun p : ℝ × G ↦ wPoly G R p.1 K p.2) := by
    unfold wPoly shiftedChar
    refine continuous_finsetSum _ fun n _ ↦ ?_
    exact (((continuous_fst.mul
      ((continuous_const.add (continuous_charPlaq G R)).comp continuous_snd)).pow n).div_const _)
  have hwD_pair : Continuous (fun p : ℝ × G ↦ wPolyDerivGSFD G R p.1 K p.2) := by
    unfold wPolyDerivGSFD shiftedChar
    refine continuous_finsetSum _ fun n _ ↦ ?_
    have hc : Continuous (fun p : ℝ × G ↦ (d : ℝ) + 1 + charPlaq G R p.2) :=
      (continuous_const.add (continuous_charPlaq G R)).comp continuous_snd
    exact (((continuous_const.mul ((continuous_fst.mul hc).pow (n - 1))).mul hc).div_const _)
  let P := ℝ × (Link3D M → G)
  have hsp_cont : Continuous (fun p : P ↦ spatWeight3D G R p.1 K p.2) :=
    continuous_finsetProd _ fun q _ ↦
      hw_pair.comp (continuous_fst.prodMk ((hhol_cont q).comp continuous_snd))
  have hspD_cont : Continuous (fun p : P ↦ spatWeight3DPolyDeriv G R p.1 K p.2) := by
    unfold spatWeight3DPolyDeriv
    refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
    refine (hwD_pair.comp (continuous_fst.prodMk ((hhol_cont q).comp continuous_snd))).mul ?_
    exact continuous_finsetProd _ fun r _ ↦
      hw_pair.comp (continuous_fst.prodMk ((hhol_cont r).comp continuous_snd))
  have hF_cont : Continuous (fun p : P ↦ spatWeight3D G R p.1 K p.2 * H p.2) :=
    hsp_cont.mul (hH_cont.comp continuous_snd)
  have hF'_cont : Continuous (fun p : P ↦ spatWeight3DPolyDeriv G R p.1 K p.2 * H p.2) :=
    hspD_cont.mul (hH_cont.comp continuous_snd)
  have hsp_deriv : ∀ (b : ℝ) (V : Link3D M → G),
      HasDerivAt (fun t ↦ spatWeight3D G R t K V) (spatWeight3DPolyDeriv G R b K V) b :=
    fun b V ↦ @hasDerivAt_finset_prod_real (Plaquette3D M) (Classical.decEq _) Finset.univ
      (fun q t ↦ wPoly G R t K (plaquetteHolonomy3D V q))
      (fun q ↦ wPolyDerivGSFD G R b K (plaquetteHolonomy3D V q)) b
      (fun q _ ↦ hasDerivAt_wPolyGSFD G R b K (plaquetteHolonomy3D V q))
  have hint_deriv : HasDerivAt
      (fun b ↦ ∫ V : Link3D M → G, spatWeight3D G R b K V * H V ∂(sliceHaar3D G M))
      (∫ V : Link3D M → G, spatWeight3DPolyDeriv G R β K V * H V ∂(sliceHaar3D G M)) β :=
    hasDerivAt_integral_global_compact (sliceHaar3D G M)
      (fun b V ↦ spatWeight3D G R b K V * H V)
      (fun b V ↦ spatWeight3DPolyDeriv G R b K V * H V)
      β hF_cont hF'_cont (fun b V ↦ (hsp_deriv b V).mul_const (H V))
  have hprod_deriv := (hasDerivAt_sqrt_pow m hβ).mul hint_deriv
  have hgram_eq : ∀ {b : ℝ}, 0 ≤ b →
      gramSlice G M R b (K := K) Γ Δ =
        (Real.sqrt b) ^ m *
          ∫ V : Link3D M → G, spatWeight3D G R b K V * H V ∂(sliceHaar3D G M) := by
    intro b hb0
    unfold gramSlice
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [avgSliceFeat_eq_factored G R hb0 Γ V, avgSliceFeat_eq_factored G R hb0 Δ V]
    have hsq := halfSpat3D_sq G R hb0 K V
    have hpow : (Real.sqrt b) ^ (sliceModeDeg Γ) * (Real.sqrt b) ^ (sliceModeDeg Δ) =
        (Real.sqrt b) ^ m := (pow_add (Real.sqrt b) (sliceModeDeg Γ) (sliceModeDeg Δ)).symm
    dsimp [H]
    calc (halfSpat3D G R b K V * (Real.sqrt b) ^ sliceModeDeg Γ * avgUnitSliceLink G R Γ V) *
          (halfSpat3D G R b K V * (Real.sqrt b) ^ sliceModeDeg Δ * avgUnitSliceLink G R Δ V)
        = (Real.sqrt b ^ sliceModeDeg Γ * Real.sqrt b ^ sliceModeDeg Δ) *
            ((halfSpat3D G R b K V * halfSpat3D G R b K V) *
              (avgUnitSliceLink G R Γ V * avgUnitSliceLink G R Δ V)) := by ring
      _ = (Real.sqrt b) ^ m *
            (spatWeight3D G R b K V * (avgUnitSliceLink G R Γ V * avgUnitSliceLink G R Δ V)) := by
          rw [hpow, hsq]
  have hval_eq :
      (((m : ℝ) / (2 * β)) * (Real.sqrt β) ^ m) *
          (∫ V : Link3D M → G, spatWeight3D G R β K V * H V ∂(sliceHaar3D G M)) +
        (Real.sqrt β) ^ m *
          (∫ V : Link3D M → G, spatWeight3DPolyDeriv G R β K V * H V ∂(sliceHaar3D G M)) =
      gramFactoredDeriv G M R β K Γ Δ := by
    have hdeg_part :
        (((m : ℝ) / (2 * β)) * (Real.sqrt β) ^ m) *
            (∫ V : Link3D M → G, spatWeight3D G R β K V * H V ∂(sliceHaar3D G M)) =
          gramDegAntiComm G M R β K Γ Δ := by
      unfold gramDegAntiComm
      rw [hgram_eq hβ.le]
      dsimp [m]
      ring
    have hsp_part :
        (Real.sqrt β) ^ m *
            (∫ V : Link3D M → G, spatWeight3DPolyDeriv G R β K V * H V ∂(sliceHaar3D G M)) =
          gramSpatialDeriv G M R β K Γ Δ := by
      unfold gramSpatialDeriv
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
      dsimp only
      rw [spatWeight3DPolyDeriv_eq_score_mul G R hβ.le K V,
        avgSliceFeat_eq_factored G R hβ.le Γ V, avgSliceFeat_eq_factored G R hβ.le Δ V]
      have hsq := halfSpat3D_sq G R hβ.le K V
      have hpow : (Real.sqrt β) ^ (sliceModeDeg Γ) * (Real.sqrt β) ^ (sliceModeDeg Δ) =
          (Real.sqrt β) ^ m := (pow_add (Real.sqrt β) (sliceModeDeg Γ) (sliceModeDeg Δ)).symm
      dsimp [H]
      calc (Real.sqrt β) ^ m *
            (spatSliceScore G R β K V * spatWeight3D G R β K V *
              (avgUnitSliceLink G R Γ V * avgUnitSliceLink G R Δ V))
          = spatSliceScore G R β K V *
              ((Real.sqrt β ^ sliceModeDeg Γ * Real.sqrt β ^ sliceModeDeg Δ) *
                (halfSpat3D G R β K V * halfSpat3D G R β K V) *
                (avgUnitSliceLink G R Γ V * avgUnitSliceLink G R Δ V)) := by
              rw [hpow, hsq]
              ring
        _ = spatSliceScore G R β K V *
              (halfSpat3D G R β K V * (Real.sqrt β) ^ sliceModeDeg Γ *
                avgUnitSliceLink G R Γ V) *
              (halfSpat3D G R β K V * (Real.sqrt β) ^ sliceModeDeg Δ *
                avgUnitSliceLink G R Δ V) := by ring
    rw [hdeg_part, hsp_part, add_comm]
    rfl
  have hev : (fun b ↦ gramSlice G M R b (K := K) Γ Δ) =ᶠ[𝓝 β]
      ((fun b ↦ (Real.sqrt b) ^ m) *
        fun b ↦ ∫ V : Link3D M → G, spatWeight3D G R b K V * H V ∂(sliceHaar3D G M)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    dsimp only [Pi.mul_apply]
    exact hgram_eq hb.le
  rw [hval_eq] at hprod_deriv
  exact hprod_deriv.congr_of_eventuallyEq hev

private lemma gramEigVec_quad_eq_diag (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i j : SliceMode M d K) :
    (i = j →
      (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramSlice G M R β (K := K) Γ Δ *
          gramEigVec G M R β K j Δ) = gramEig G M R β K i) ∧
    (i ≠ j →
      (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramSlice G M R β (K := K) Γ Δ *
          gramEigVec G M R β K j Δ) = 0) := by
  classical
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  obtain ⟨hUU, -, hspec⟩ := hermUnitary_frame hT
  rw [eigenvalues_eq_gramEig_gsfd G M R β] at hspec
  have hdiag : (hermUnitary hT)ᵀ * T * hermUnitary hT =
      Matrix.diagonal (gramEig G M R β K) := by
    calc (hermUnitary hT)ᵀ * T * hermUnitary hT
        = (hermUnitary hT)ᵀ *
            (hermUnitary hT * Matrix.diagonal (gramEig G M R β K) * (hermUnitary hT)ᵀ) *
            hermUnitary hT :=
          congrArg (fun A ↦ (hermUnitary hT)ᵀ * A * hermUnitary hT) hspec
      _ = ((hermUnitary hT)ᵀ * hermUnitary hT) *
            Matrix.diagonal (gramEig G M R β K) *
            ((hermUnitary hT)ᵀ * hermUnitary hT) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (gramEig G M R β K) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hsum_eq : (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
      gramEigVec G M R β K i Γ * T Γ Δ * gramEigVec G M R β K j Δ) =
      ((hermUnitary hT)ᵀ * T * hermUnitary hT) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      hermUnitary_eq_gramEigVec G M R β]
    rw [Finset.sum_comm]
  rw [hsum_eq, hdiag]
  exact ⟨fun h ↦ by subst h; simp, fun h ↦ Matrix.diagonal_apply_ne _ h⟩

private lemma gramModeWaveFn_mul_halfSpat (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (i : SliceMode M d K) (V : Link3D M → G) :
    gramModeWaveFn G M R β K i V * halfSpat3D G R β K V =
      (Real.sqrt (gramEig G M R β K i))⁻¹ *
        ∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V := by
  unfold gramModeWaveFn
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [avgSliceFeat_eq_factored G R hβ Γ V]
  ring

private lemma gramModeDensity_eq_avg_sq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    {i : SliceMode M d K} (hi : 0 < gramEig G M R β K i) (V : Link3D M → G) :
    gramModeDensity G M R β K i V =
      (gramEig G M R β K i)⁻¹ *
        (∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) ^ 2 := by
  have h1 := gramModeWaveFn_mul_halfSpat G M R hβ K i V
  have hsq : (gramModeWaveFn G M R β K i V * halfSpat3D G R β K V) ^ 2 =
      gramModeDensity G M R β K i V := by
    unfold gramModeDensity
    rw [mul_pow, sq (halfSpat3D G R β K V), halfSpat3D_sq G R hβ K V]
  rw [← hsq, h1, mul_pow, inv_pow, Real.sq_sqrt hi.le]

/-- **`GSFD1b` (`gramModeDensity_prob_and_orthogonality`).**
    For `0 ≤ β` and any mode `i` with `0 < gramEig G M R β K i`, `gramModeDensity G M R β K i` is
    non-negative, gauge-invariant, continuous, integrates to `1` over `sliceHaar3D G M` (so
    `gramModeWaveFn` has unit `L^2(spatWeight3D)` norm), and is `L^2(spatWeight3D)`-orthogonal to
    every distinct mode `j ≠ i` with `0 < gramEig G M R β K j`. -/
theorem gramModeDensity_prob_and_orthogonality
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {i : SliceMode M d K} (hi : 0 < gramEig G M R β K i) :
    (∀ V : Link3D M → G, 0 ≤ gramModeDensity G M R β K i V) ∧
    (∀ (g : Site3D M → G) (V : Link3D M → G),
      gramModeDensity G M R β K i (gauge3D g V) = gramModeDensity G M R β K i V) ∧
    Continuous (gramModeDensity G M R β K i) ∧
    (∫ V : Link3D M → G, gramModeDensity G M R β K i V ∂(sliceHaar3D G M)) = 1 ∧
    (∀ {j : SliceMode M d K}, 0 < gramEig G M R β K j → i ≠ j →
      (∫ V : Link3D M → G,
        gramModeWaveFn G M R β K i V * gramModeWaveFn G M R β K j V *
          spatWeight3D G R β K V ∂(sliceHaar3D G M)) = 0) := by
  have hnn : ∀ V : Link3D M → G, 0 ≤ gramModeDensity G M R β K i V := fun V ↦ by
    rw [gramModeDensity_eq_avg_sq G M R hβ K hi V]
    exact mul_nonneg (inv_nonneg.mpr hi.le) (sq_nonneg _)
  have hgauge : ∀ (g : Site3D M → G) (V : Link3D M → G),
      gramModeDensity G M R β K i (gauge3D g V) = gramModeDensity G M R β K i V := fun g V ↦ by
    rw [gramModeDensity_eq_avg_sq G M R hβ K hi (gauge3D g V),
      gramModeDensity_eq_avg_sq G M R hβ K hi V]
    congr 2
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [avgSliceFeat_gauge3D G R β Γ g V]
  have hcont : Continuous (gramModeDensity G M R β K i) := by
    have heq : gramModeDensity G M R β K i = fun V ↦
        (gramEig G M R β K i)⁻¹ *
          (∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) ^ 2 :=
      funext (gramModeDensity_eq_avg_sq G M R hβ K hi)
    rw [heq]
    exact continuous_const.mul
      ((continuous_finsetSum Finset.univ fun Γ _ ↦
        continuous_const.mul (continuous_avgSliceFeat G R β Γ)).pow 2)
  have hpair_eq : ∀ a b : SliceMode M d K,
      (∫ V : Link3D M → G,
        (∑ Γ : SliceMode M d K, gramEigVec G M R β K a Γ * avgSliceFeat G R β Γ V) *
          (∑ Δ : SliceMode M d K, gramEigVec G M R β K b Δ * avgSliceFeat G R β Δ V)
            ∂(sliceHaar3D G M)) =
      ∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K a Γ * gramSlice G M R β (K := K) Γ Δ *
          gramEigVec G M R β K b Δ := by
    intro a b
    have hint_fn : ∀ Γ Δ : SliceMode M d K,
        Integrable (fun V : Link3D M → G ↦
          gramEigVec G M R β K a Γ *
            (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) *
              gramEigVec G M R β K b Δ) (sliceHaar3D G M) := fun Γ Δ ↦
      ((continuous_const.mul ((continuous_avgSliceFeat G R β Γ).mul
        (continuous_avgSliceFeat G R β Δ))).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hstep1 : ∀ Γ : SliceMode M d K,
        (∑ Δ : SliceMode M d K,
          gramEigVec G M R β K a Γ * gramSlice G M R β (K := K) Γ Δ *
            gramEigVec G M R β K b Δ) =
        ∫ V : Link3D M → G,
          (∑ Δ : SliceMode M d K,
            gramEigVec G M R β K a Γ *
              (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) *
                gramEigVec G M R β K b Δ) ∂(sliceHaar3D G M) := by
      intro Γ
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)]
      refine Finset.sum_congr rfl fun Δ _ ↦ ?_
      unfold gramSlice
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hstep1]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Δ _ ↦ by ring
  have hmass : (∫ V : Link3D M → G, gramModeDensity G M R β K i V ∂(sliceHaar3D G M)) = 1 := by
    have hcongr : ∀ V : Link3D M → G,
        gramModeDensity G M R β K i V =
          (gramEig G M R β K i)⁻¹ *
            ((∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) *
              (∑ Δ : SliceMode M d K, gramEigVec G M R β K i Δ * avgSliceFeat G R β Δ V)) := by
      intro V
      rw [gramModeDensity_eq_avg_sq G M R hβ K hi V, sq]
    simp_rw [hcongr]
    rw [MeasureTheory.integral_const_mul, hpair_eq i i,
      (gramEigVec_quad_eq_diag G M R β K i i).1 rfl, inv_mul_cancel₀ hi.ne']
  refine ⟨hnn, hgauge, hcont, hmass, fun {j} _ hij ↦ ?_⟩
  have hcongr2 : ∀ V : Link3D M → G,
      gramModeWaveFn G M R β K i V * gramModeWaveFn G M R β K j V * spatWeight3D G R β K V =
        ((Real.sqrt (gramEig G M R β K i))⁻¹ * (Real.sqrt (gramEig G M R β K j))⁻¹) *
          ((∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) *
            (∑ Δ : SliceMode M d K, gramEigVec G M R β K j Δ * avgSliceFeat G R β Δ V)) := by
    intro V
    have hwi := gramModeWaveFn_mul_halfSpat G M R hβ K i V
    have hwj := gramModeWaveFn_mul_halfSpat G M R hβ K j V
    have hsq := halfSpat3D_sq G R hβ K V
    calc gramModeWaveFn G M R β K i V * gramModeWaveFn G M R β K j V * spatWeight3D G R β K V
        = (gramModeWaveFn G M R β K i V * halfSpat3D G R β K V) *
            (gramModeWaveFn G M R β K j V * halfSpat3D G R β K V) := by
          rw [← hsq]
          ring
      _ = ((Real.sqrt (gramEig G M R β K i))⁻¹ * (Real.sqrt (gramEig G M R β K j))⁻¹) *
            ((∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) *
              (∑ Δ : SliceMode M d K, gramEigVec G M R β K j Δ * avgSliceFeat G R β Δ V)) := by
          rw [hwi, hwj]
          ring
  simp_rw [hcongr2]
  rw [MeasureTheory.integral_const_mul, hpair_eq i j,
    (gramEigVec_quad_eq_diag G M R β K i j).2 hij, mul_zero]

private lemma gramEigVec_norm_sq_eq_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i : SliceMode M d K) :
    ∑ Γ : SliceMode M d K, (gramEigVec G M R β K i Γ) ^ 2 = 1 := by
  classical
  set hT := gramSlice_isHermitian G M R β (K := K)
  obtain ⟨hUU, -, -⟩ := hermUnitary_frame hT
  have hii := congrFun (congrFun hUU i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    hermUnitary_eq_gramEigVec G M R β] at hii
  simpa only [sq] using hii

private lemma gramSlice_mul_eigVec (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i Γ : SliceMode M d K) :
    (∑ Δ : SliceMode M d K,
      gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ) =
      gramEig G M R β K i * gramEigVec G M R β K i Γ := by
  classical
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  obtain ⟨hUU, -, hspec⟩ := hermUnitary_frame hT
  rw [eigenvalues_eq_gramEig_gsfd G M R β] at hspec
  have hTU : T * hermUnitary hT =
      hermUnitary hT * Matrix.diagonal (gramEig G M R β K) := by
    calc T * hermUnitary hT
        = (hermUnitary hT * Matrix.diagonal (gramEig G M R β K) * (hermUnitary hT)ᵀ) *
            hermUnitary hT := congrArg (· * hermUnitary hT) hspec
      _ = hermUnitary hT * Matrix.diagonal (gramEig G M R β K) *
            ((hermUnitary hT)ᵀ * hermUnitary hT) := by
          simp only [Matrix.mul_assoc]
      _ = hermUnitary hT * Matrix.diagonal (gramEig G M R β K) := by
          rw [hUU, Matrix.mul_one]
  have hentry := congrFun (congrFun hTU Γ) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal, hermUnitary_eq_gramEigVec G M R β] at hentry
  have hlhs_rw : (∑ Δ : SliceMode M d K, T Γ Δ * hermUnitary hT Δ i) =
      ∑ Δ : SliceMode M d K, T Γ Δ * gramEigVec G M R β K i Δ :=
    Finset.sum_congr rfl fun Δ _ ↦ by rw [hermUnitary_eq_gramEigVec G M R β]
  rw [hlhs_rw] at hentry
  rw [hentry]
  exact mul_comm _ _

/-- **`GSFD1c` (`gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg`).**
    Exact Gram-factorization Rayleigh identity at `0 < β` with **zero `1 / λ_i` blowup**:
    1. On EVERY eigenmode `i` (including kernel modes `λ_i = 0`), the degree anti-commutator
       expectation equals `(gramEig i / β) * gramModeDegMean i`, and `gramFactoredRayleigh i = 0`
       whenever `gramEig i = 0`.
    2. Whenever `0 < gramEig i`, dividing by `gramEig i` cancels `gramEig i` identically:
       `gramFactoredRayleigh i / gramEig i = gramModeSpatialMean i + gramModeDegMean i / β`.
    3. For any two positive modes `i, i₀`, the excited degree `gramModeDegMean i ≥ 0` drops out of
       the upper-slope difference `μ_{i₀}/λ_{i₀} - μ_i/λ_i ≤ (gramModeSpatialMean i₀ -
       gramModeSpatialMean i) + gramModeDegMean i₀ / β`. -/
theorem gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) :
    (∀ i : SliceMode M d K,
      (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramDegAntiComm G M R β K Γ Δ *
          gramEigVec G M R β K i Δ) =
        (gramEig G M R β K i / β) * gramModeDegMean G M R β K i) ∧
    (∀ {i : SliceMode M d K}, 0 < gramEig G M R β K i →
      gramFactoredRayleigh G M R β K i / gramEig G M R β K i =
        gramModeSpatialMean G M R β K i + gramModeDegMean G M R β K i / β) ∧
    (∀ {i i₀ : SliceMode M d K},
      0 < gramEig G M R β K i → 0 < gramEig G M R β K i₀ →
      gramFactoredRayleigh G M R β K i / gramEig G M R β K i -
        gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ =
          (gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β ∧
      gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ -
        gramFactoredRayleigh G M R β K i / gramEig G M R β K i ≤
          (gramModeSpatialMean G M R β K i₀ - gramModeSpatialMean G M R β K i) +
            gramModeDegMean G M R β K i₀ / β) := by
  have hsymm : ∀ Γ Δ : SliceMode M d K,
      gramSlice G M R β (K := K) Δ Γ = gramSlice G M R β (K := K) Γ Δ := fun Γ Δ ↦ by
    have hH := gramSlice_isHermitian G M R β (K := K)
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH Γ) Δ
  have hdeg_id : ∀ i : SliceMode M d K,
      (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramDegAntiComm G M R β K Γ Δ *
          gramEigVec G M R β K i Δ) =
        (gramEig G M R β K i / β) * gramModeDegMean G M R β K i := by
    intro i
    have hsplit : ∀ Γ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramDegAntiComm G M R β K Γ Δ *
            gramEigVec G M R β K i Δ =
          ((sliceModeDeg Γ : ℝ) / (2 * β)) * gramEigVec G M R β K i Γ *
            (gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ) +
          ((sliceModeDeg Δ : ℝ) / (2 * β)) * gramEigVec G M R β K i Δ *
            (gramSlice G M R β (K := K) Δ Γ * gramEigVec G M R β K i Γ) := by
      intro Γ Δ
      unfold gramDegAntiComm
      rw [hsymm Δ Γ]
      push_cast
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hleft :
        (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
          ((sliceModeDeg Γ : ℝ) / (2 * β)) * gramEigVec G M R β K i Γ *
            (gramSlice G M R β (K := K) Γ Δ * gramEigVec G M R β K i Δ)) =
        (gramEig G M R β K i / (2 * β)) * gramModeDegMean G M R β K i := by
      unfold gramModeDegMean
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [← Finset.mul_sum, gramSlice_mul_eigVec G M R β K i Γ]
      ring
    have hright :
        (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
          ((sliceModeDeg Δ : ℝ) / (2 * β)) * gramEigVec G M R β K i Δ *
            (gramSlice G M R β (K := K) Δ Γ * gramEigVec G M R β K i Γ)) =
        (gramEig G M R β K i / (2 * β)) * gramModeDegMean G M R β K i := by
      rw [Finset.sum_comm]
      exact hleft
    rw [hleft, hright]
    ring
  have hsp_id : ∀ {i : SliceMode M d K}, 0 < gramEig G M R β K i →
      (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        gramEigVec G M R β K i Γ * gramSpatialDeriv G M R β K Γ Δ *
          gramEigVec G M R β K i Δ) =
        gramEig G M R β K i * gramModeSpatialMean G M R β K i := by
    intro i hi
    have hsc_cont := continuous_spatSliceScore G M R hβ.le K
    have hint_fn : ∀ Γ Δ : SliceMode M d K,
        Integrable (fun V : Link3D M → G ↦
          gramEigVec G M R β K i Γ *
            (spatSliceScore G R β K V * avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) *
              gramEigVec G M R β K i Δ) (sliceHaar3D G M) := fun Γ Δ ↦
      ((continuous_const.mul ((hsc_cont.mul (continuous_avgSliceFeat G R β Γ)).mul
        (continuous_avgSliceFeat G R β Δ))).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hstep1 : ∀ Γ : SliceMode M d K,
        (∑ Δ : SliceMode M d K,
          gramEigVec G M R β K i Γ * gramSpatialDeriv G M R β K Γ Δ *
            gramEigVec G M R β K i Δ) =
        ∫ V : Link3D M → G,
          (∑ Δ : SliceMode M d K,
            gramEigVec G M R β K i Γ *
              (spatSliceScore G R β K V * avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) *
                gramEigVec G M R β K i Δ) ∂(sliceHaar3D G M) := by
      intro Γ
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)]
      refine Finset.sum_congr rfl fun Δ _ ↦ ?_
      unfold gramSpatialDeriv
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hstep1]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ))]
    unfold gramModeSpatialMean
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [gramModeDensity_eq_avg_sq G M R hβ.le K hi V]
    have hsum_sq :
        (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
          gramEigVec G M R β K i Γ *
            (spatSliceScore G R β K V * avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) *
              gramEigVec G M R β K i Δ) =
        spatSliceScore G R β K V *
          (∑ Γ : SliceMode M d K, gramEigVec G M R β K i Γ * avgSliceFeat G R β Γ V) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Δ _ ↦ by ring
    rw [hsum_sq]
    field_simp [hi.ne']
  have hdiv_id : ∀ {i : SliceMode M d K}, 0 < gramEig G M R β K i →
      gramFactoredRayleigh G M R β K i / gramEig G M R β K i =
        gramModeSpatialMean G M R β K i + gramModeDegMean G M R β K i / β := by
    intro i hi
    have htot : gramFactoredRayleigh G M R β K i =
        gramEig G M R β K i * gramModeSpatialMean G M R β K i +
          (gramEig G M R β K i / β) * gramModeDegMean G M R β K i := by
      unfold gramFactoredRayleigh gramFactoredDeriv
      simp only [Matrix.add_apply]
      have hdist : ∀ Γ : SliceMode M d K,
          (∑ Δ : SliceMode M d K,
            gramEigVec G M R β K i Γ *
              (gramSpatialDeriv G M R β K Γ Δ + gramDegAntiComm G M R β K Γ Δ) *
                gramEigVec G M R β K i Δ) =
          (∑ Δ : SliceMode M d K,
            gramEigVec G M R β K i Γ * gramSpatialDeriv G M R β K Γ Δ *
              gramEigVec G M R β K i Δ) +
          (∑ Δ : SliceMode M d K,
            gramEigVec G M R β K i Γ * gramDegAntiComm G M R β K Γ Δ *
              gramEigVec G M R β K i Δ) := fun Γ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun Δ _ ↦ by ring
      simp_rw [hdist, Finset.sum_add_distrib]
      rw [hsp_id hi, hdeg_id i]
    rw [htot]
    field_simp [hi.ne', hβ.ne']
  refine ⟨hdeg_id, hdiv_id, fun {i i₀} hi hi₀ ↦ ?_⟩
  have h1 := hdiv_id hi
  have h0 := hdiv_id hi₀
  have hdeg_nn : 0 ≤ gramModeDegMean G M R β K i / β :=
    div_nonneg (Finset.sum_nonneg fun Γ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hβ.le
  refine ⟨by rw [h1, h0]; ring, ?_⟩
  rw [h0, h1]
  linarith

/-! ## Section 2 (`GSFD2`): Gibbs Non-Negativity, Donsker–Varadhan, and Sub-Gaussian `√(2 D_KL)` -/

/-- Continuous-density KL divergence `∫ p(ω) log(p(ω) / q(ω)) dμ(ω)` (`0 * log 0 = 0`). -/
def densityKL {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) : ℝ :=
  ∫ ω : Ω, p ω * Real.log (p ω / q ω) ∂μ

/-- 3D truncated spatial Gibbs partition function `Z_{3D}(β, K) = ∫ spatWeight3D dμ_slice ≥ 1`. -/
def spatGibbsZ (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) : ℝ :=
  ∫ V : Link3D M → G, spatWeight3D G R β K V ∂(sliceHaar3D G M)

/-- Normalized 3D spatial Gibbs density `spatWeight3D / Z_{3D}` on `sliceHaar3D G M`. -/
def spatGibbsDensity (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  spatWeight3D G R β K V / spatGibbsZ G M R β K

/-- KL divergence `D_KL(dP_i ‖ dμ_{3D, β, K})` of eigenmode density `gramModeDensity` against
    `spatGibbsDensity`. -/
def gramModeSpatialKL (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (i : SliceMode M d K) : ℝ :=
  densityKL (sliceHaar3D G M) (gramModeDensity G M R β K i) (spatGibbsDensity G M R β K)

private lemma continuousOn_mul_log_nonneg :
    ContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Ici 0) := by
  intro x hx
  rcases lt_or_eq_of_le (Set.mem_Ici.mp hx) with hpos | rfl
  · exact (continuousAt_id.mul (Real.continuousAt_log hpos.ne')).continuousWithinAt
  · rw [ContinuousWithinAt, zero_mul]
    have hbound : ∀ᶠ y : ℝ in 𝓝[Set.Ici 0] 0, ‖y * Real.log y‖ ≤ 2 * Real.sqrt y := by
      have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
        Icc_mem_nhdsGE zero_lt_one
      filter_upwards [hmem] with y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp
      · have hsr_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
        have hinv_pos : 0 < 1 / Real.sqrt y := one_div_pos.mpr hsr_pos
        have hle1 : Real.log (1 / Real.sqrt y) ≤ 1 / Real.sqrt y :=
          (Real.log_le_sub_one_of_pos hinv_pos).trans (by linarith)
        have hlog_eq : Real.log y = -(2 * Real.log (1 / Real.sqrt y)) := by
          have hsq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy.1
          have hly : Real.log y = 2 * Real.log (Real.sqrt y) := by
            conv_lhs => rw [← hsq]
            rw [Real.log_pow]
            push_cast
            ring
          rw [one_div, Real.log_inv, hly]
          ring
        have hlog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hy.1 hy.2
        have hprod_nonpos : y * Real.log y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hy.1 hlog_nonpos
        rw [Real.norm_eq_abs, abs_of_nonpos hprod_nonpos]
        calc -(y * Real.log y) = 2 * y * Real.log (1 / Real.sqrt y) := by
              rw [hlog_eq]
              ring
          _ ≤ 2 * y * (1 / Real.sqrt y) :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = 2 * Real.sqrt y := by
              calc 2 * y * (1 / Real.sqrt y)
                  = 2 * (Real.sqrt y * Real.sqrt y) * (Real.sqrt y)⁻¹ := by
                    rw [Real.mul_self_sqrt hy.1, one_div]
                _ = 2 * Real.sqrt y := by
                    rw [mul_assoc 2, mul_assoc (Real.sqrt y), mul_inv_cancel₀ hsr_pos.ne',
                      mul_one]
    have htend : Tendsto (fun y : ℝ ↦ 2 * Real.sqrt y) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun y : ℝ ↦ 2 * Real.sqrt y) :=
        continuous_const.mul Real.continuous_sqrt
      have hc0 : Tendsto (fun y : ℝ ↦ 2 * Real.sqrt y) (𝓝[Set.Ici 0] 0) (𝓝 (2 * Real.sqrt 0)) :=
        hc.continuousWithinAt
      have hz0 : (2 : ℝ) * Real.sqrt 0 = 0 := by simp
      rwa [hz0] at hc0
    exact squeeze_zero_norm' hbound htend

private lemma continuous_densityKL_integrand {Ω : Type*} [TopologicalSpace Ω]
    {p q : Ω → ℝ} (hp : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hq : Continuous q) (hq_pos : ∀ ω, 0 < q ω) :
    Continuous (fun ω : Ω ↦ p ω * Real.log (p ω / q ω)) := by
  have heq : (fun ω : Ω ↦ p ω * Real.log (p ω / q ω)) =
      fun ω : Ω ↦ p ω * Real.log (p ω) - p ω * Real.log (q ω) := by
    funext ω
    rcases eq_or_lt_of_le (hp_nn ω) with hz | hpos
    · simp [← hz]
    · rw [Real.log_div hpos.ne' (hq_pos ω).ne']
      ring
  rw [heq]
  have h1 : Continuous (fun ω : Ω ↦ p ω * Real.log (p ω)) :=
    continuousOn_mul_log_nonneg.comp_continuous hp fun ω ↦ hp_nn ω
  have h2 : Continuous (fun ω : Ω ↦ p ω * Real.log (q ω)) :=
    hp.mul (Real.continuousOn_log.comp_continuous hq fun ω ↦ (hq_pos ω).ne')
  exact h1.sub h2

/-- **`GSFD2a` (`gibbs_nonneg_and_donsker_varadhan_density`).**
    Exact continuous-density Gibbs non-negativity (`W = 0`) and Donsker–Varadhan variational
    duality (`W = 0`) on any compact finite-measure space `(Ω, μ)`: for continuous densities `p, q`
    with `p ≥ 0`, `∫ p dμ = 1`, `q > 0`, `∫ q dμ = 1`, continuous `Φ : Ω → ℝ`, and ANY `η ∈ ℝ`:
    1. `0 ≤ densityKL μ p q`,
    2. `0 < ∫ ω, exp(η * Φ ω) * q ω ∂μ`, and
    3. `η * ∫ ω, Φ ω * p ω ∂μ ≤ densityKL μ p q + log (∫ ω, exp(η * Φ ω) * q ω ∂μ)`. -/
theorem gibbs_nonneg_and_donsker_varadhan_density {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {p q Φ : Ω → ℝ} (hp : Continuous p) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_int : ∫ ω, p ω ∂μ = 1)
    (hq : Continuous q) (hq_pos : ∀ ω, 0 < q ω) (hq_int : ∫ ω, q ω ∂μ = 1)
    (hΦ : Continuous Φ) (η : ℝ) :
    0 ≤ densityKL μ p q ∧
    0 < (∫ ω, Real.exp (η * Φ ω) * q ω ∂μ) ∧
    η * (∫ ω, Φ ω * p ω ∂μ) ≤
      densityKL μ p q + Real.log (∫ ω, Real.exp (η * Φ ω) * q ω ∂μ) := by
  have hd_core : ∀ (ψ : Ω → ℝ), Continuous ψ → (s : ℝ) →
      0 < (∫ ω, Real.exp (s * ψ ω) * q ω ∂μ) ∧
      s * (∫ ω, ψ ω * p ω ∂μ) ≤
        densityKL μ p q + Real.log (∫ ω, Real.exp (s * ψ ω) * q ω ∂μ) := by
    intro ψ hψ s
    have hK_univ : IsCompact (Set.univ : Set Ω) := isCompact_univ
    have hexp_cont : Continuous (fun ω : Ω ↦ Real.exp (s * ψ ω)) :=
      Real.continuous_exp.comp (continuous_const.mul hψ)
    obtain ⟨m, hm_mem, hm_le⟩ :=
      hK_univ.exists_isMinOn ⟨Classical.choice (show Nonempty Ω from by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have hz : ∫ ω, q ω ∂μ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
        linarith), Set.mem_univ _⟩ hexp_cont.continuousOn
    have hm_pos : 0 < Real.exp (s * ψ m) := Real.exp_pos _
    have hlow : ∀ ω : Ω, Real.exp (s * ψ m) * q ω ≤ Real.exp (s * ψ ω) * q ω := fun ω ↦
      mul_le_mul_of_nonneg_right (hm_le (Set.mem_univ ω)) (hq_pos ω).le
    have hint_q : Integrable q μ :=
      hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_expq : Integrable (fun ω ↦ Real.exp (s * ψ ω) * q ω) μ :=
      (hexp_cont.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hZ_ge := integral_mono (hint_q.const_mul (Real.exp (s * ψ m))) hint_expq hlow
    rw [MeasureTheory.integral_const_mul, hq_int, mul_one] at hZ_ge
    set Z : ℝ := ∫ ω, Real.exp (s * ψ ω) * q ω ∂μ
    have hZ_pos : 0 < Z := lt_of_lt_of_le hm_pos hZ_ge
    set q_s : Ω → ℝ := fun ω ↦ Real.exp (s * ψ ω) * q ω / Z
    have hqs_pos : ∀ ω : Ω, 0 < q_s ω := fun ω ↦
      div_pos (mul_pos (Real.exp_pos _) (hq_pos ω)) hZ_pos
    have hpt : ∀ ω : Ω,
        s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω) - p ω * Real.log Z ≤
          q_s ω - p ω := by
      intro ω
      rcases eq_or_lt_of_le (hp_nn ω) with hz | hpos
      · rw [← hz]
        simp only [mul_zero, zero_mul, sub_zero]
        exact (hqs_pos ω).le
      · have hu_pos : 0 < q_s ω / p ω := div_pos (hqs_pos ω) hpos
        have hlog := Real.log_le_sub_one_of_pos hu_pos
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hrhs : p ω * (q_s ω / p ω - 1) = q_s ω - p ω := by
          field_simp [hpos.ne']
        have hlhs : p ω * Real.log (q_s ω / p ω) =
            s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω) - p ω * Real.log Z := by
          have hq_ne : q ω ≠ 0 := (hq_pos ω).ne'
          have hexp_ne : Real.exp (s * ψ ω) ≠ 0 := (Real.exp_pos _).ne'
          dsimp [q_s]
          rw [Real.log_div (div_ne_zero (mul_ne_zero hexp_ne hq_ne) hZ_pos.ne') hpos.ne',
            Real.log_div (mul_ne_zero hexp_ne hq_ne) hZ_pos.ne',
            Real.log_mul hexp_ne hq_ne, Real.log_exp, Real.log_div hpos.ne' hq_ne]
          ring
        rwa [hlhs, hrhs] at hmul
    have hint_p : Integrable p μ :=
      hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_ψp : Integrable (fun ω ↦ ψ ω * p ω) μ :=
      (hψ.mul hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_kl : Integrable (fun ω ↦ p ω * Real.log (p ω / q ω)) μ :=
      (continuous_densityKL_integrand hp hp_nn hq hq_pos).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_qs : Integrable q_s μ := hint_expq.div_const Z
    have hint_diff1 : Integrable
        (fun ω ↦ s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω)) μ :=
      (hint_ψp.const_mul s).sub hint_kl
    have hint_lhs : Integrable
        (fun ω ↦ s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω) - p ω * Real.log Z) μ :=
      hint_diff1.sub (hint_p.mul_const (Real.log Z))
    have hint_rhs : Integrable (fun ω ↦ q_s ω - p ω) μ := hint_qs.sub hint_p
    have hint_ineq :
        (∫ ω, (s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω) - p ω * Real.log Z) ∂μ) ≤
          ∫ ω, (q_s ω - p ω) ∂μ :=
      integral_mono hint_lhs hint_rhs hpt
    have hrhs_int : (∫ ω, (q_s ω - p ω) ∂μ) = 0 := by
      rw [MeasureTheory.integral_sub hint_qs hint_p]
      have hqs_int : (∫ ω, q_s ω ∂μ) = 1 := by
        dsimp [q_s]
        rw [integral_div, div_self hZ_pos.ne']
      rw [hqs_int, hp_int, sub_self]
    have hlhs_int :
        (∫ ω, (s * (ψ ω * p ω) - p ω * Real.log (p ω / q ω) - p ω * Real.log Z) ∂μ) =
          s * (∫ ω, ψ ω * p ω ∂μ) - densityKL μ p q - Real.log Z := by
      have hs1 := MeasureTheory.integral_sub hint_diff1 (hint_p.mul_const (Real.log Z))
      have hs2 := MeasureTheory.integral_sub (hint_ψp.const_mul s) hint_kl
      rw [hs1, hs2, integral_const_mul, integral_mul_const, hp_int, one_mul]
      rfl
    rw [hrhs_int, hlhs_int] at hint_ineq
    exact ⟨hZ_pos, by linarith⟩
  have h0 := (hd_core Φ hΦ 0).2
  simp only [zero_mul, Real.exp_zero, one_mul, hq_int, Real.log_one, add_zero] at h0
  exact ⟨h0, (hd_core Φ hΦ η).1, (hd_core Φ hΦ η).2⟩

/-- **`GSFD2b` (`gramModeSpatialMean_diff_le_donsker_varadhan`).**
    Applies `GSFD2a` directly to `gramModeDensity` against the 3D spatial Gibbs state
    `spatGibbsDensity` at `0 ≤ β`:
    1. `1 ≤ spatGibbsZ G M R β K`, `0 ≤ gramModeSpatialKL G M R β K i`, and `spatWeight3D` cancels
       inside the KL ratio: `gramModeDensity / spatGibbsDensity = spatGibbsZ * (gramModeWaveFn)^2`.
    2. For every `η ∈ ℝ` and positive modes `i, i₀`,
       `η * (gramModeSpatialMean i - gramModeSpatialMean i₀) ≤ gramModeSpatialKL i +
       log ∫ exp(η * (spatSliceScore - gramModeSpatialMean i₀)) * spatGibbsDensity dV`. -/
theorem gramModeSpatialMean_diff_le_donsker_varadhan
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {i i₀ : SliceMode M d K} (hi : 0 < gramEig G M R β K i)
    (_hi₀ : 0 < gramEig G M R β K i₀) (η : ℝ) :
    1 ≤ spatGibbsZ G M R β K ∧
    0 ≤ gramModeSpatialKL G M R β K i ∧
    (∀ V : Link3D M → G,
      gramModeDensity G M R β K i V / spatGibbsDensity G M R β K V =
        spatGibbsZ G M R β K * (gramModeWaveFn G M R β K i V) ^ 2) ∧
    η * (gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) ≤
      gramModeSpatialKL G M R β K i +
        Real.log (∫ V : Link3D M → G,
          Real.exp (η * (spatSliceScore G R β K V - gramModeSpatialMean G M R β K i₀)) *
            spatGibbsDensity G M R β K V ∂(sliceHaar3D G M)) := by
  have hsp_ge1 : ∀ V : Link3D M → G, 1 ≤ spatWeight3D G R β K V := fun V ↦ by
    calc (1 : ℝ) = ∏ _p : Plaquette3D M, (1 : ℝ) := by simp
      _ ≤ ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p) :=
        prod_le_prod_real Finset.univ (fun _ ↦ 1)
          (fun p ↦ wPoly G R β K (plaquetteHolonomy3D V p))
          (fun _ _ ↦ zero_le_one)
          (fun p _ ↦ (wPoly_bounds G R hβ K (plaquetteHolonomy3D V p)).1)
  have hsp_cont : Continuous (spatWeight3D G R β K : (Link3D M → G) → ℝ) := by
    have hsq : (spatWeight3D G R β K : (Link3D M → G) → ℝ) =
        fun V : Link3D M → G ↦ (halfSpat3D G R β K V) ^ 2 := by
      funext V
      rw [sq, halfSpat3D_sq G R hβ K V]
    rw [hsq]
    exact (continuous_halfSpat3D G R β K (M := M)).pow 2
  have hZ_ge1 : 1 ≤ spatGibbsZ G M R β K := by
    have hint_sp : Integrable (spatWeight3D G R β K : (Link3D M → G) → ℝ) (sliceHaar3D G M) :=
      hsp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono (integrable_const (1 : ℝ)) hint_sp hsp_ge1
    simpa [spatGibbsZ, integral_const] using hm
  have hZ_pos : 0 < spatGibbsZ G M R β K := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hq_cont : Continuous (spatGibbsDensity G M R β K) := hsp_cont.div_const _
  have hq_pos : ∀ V : Link3D M → G, 0 < spatGibbsDensity G M R β K V := fun V ↦
    div_pos (lt_of_lt_of_le zero_lt_one (hsp_ge1 V)) hZ_pos
  have hq_int : (∫ V : Link3D M → G, spatGibbsDensity G M R β K V ∂(sliceHaar3D G M)) = 1 := by
    unfold spatGibbsDensity
    rw [integral_div, ← spatGibbsZ, div_self hZ_pos.ne']
  obtain ⟨hp_nn, -, hp_cont, hp_int, -⟩ := gramModeDensity_prob_and_orthogonality G M R hβ hi
  have hsc_cont := continuous_spatSliceScore G M R hβ K
  set c₀ : ℝ := gramModeSpatialMean G M R β K i₀
  have hΦ_cont : Continuous (fun V : Link3D M → G ↦ spatSliceScore G R β K V - c₀) :=
    hsc_cont.sub continuous_const
  have hdv := gibbs_nonneg_and_donsker_varadhan_density (sliceHaar3D G M)
    hp_cont hp_nn hp_int hq_cont hq_pos hq_int hΦ_cont η
  have hmean_sub :
      (∫ V : Link3D M → G,
        (spatSliceScore G R β K V - c₀) * gramModeDensity G M R β K i V ∂(sliceHaar3D G M)) =
        gramModeSpatialMean G M R β K i - c₀ := by
    have hdist : ∀ V : Link3D M → G,
        (spatSliceScore G R β K V - c₀) * gramModeDensity G M R β K i V =
          spatSliceScore G R β K V * gramModeDensity G M R β K i V -
            c₀ * gramModeDensity G M R β K i V := fun V ↦ by ring
    simp_rw [hdist]
    have hint1 : Integrable
        (fun V ↦ spatSliceScore G R β K V * gramModeDensity G M R β K i V) (sliceHaar3D G M) :=
      (hsc_cont.mul hp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (gramModeDensity G M R β K i) (sliceHaar3D G M) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hint1 (hint2.const_mul c₀), integral_const_mul, hp_int, mul_one]
    rfl
  rw [hmean_sub] at hdv
  have hcancel : ∀ V : Link3D M → G,
      gramModeDensity G M R β K i V / spatGibbsDensity G M R β K V =
        spatGibbsZ G M R β K * (gramModeWaveFn G M R β K i V) ^ 2 := fun V ↦ by
    unfold gramModeDensity spatGibbsDensity
    have hsp_ne : spatWeight3D G R β K V ≠ 0 := (lt_of_lt_of_le zero_lt_one (hsp_ge1 V)).ne'
    field_simp [hsp_ne, hZ_pos.ne']
  exact ⟨hZ_ge1, hdv.1, hcancel, hdv.2.2⟩

/-- **`GSFD2c` (`subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound`).**
    Legendre `η`-optimization of `GSFD2a` (`W = 0`) under an explicit centered `q`-sub-Gaussian
    variance parameter `σ^2` (`0 ≤ σ`, keeping spatial susceptibility explicit per `#74`):
    1. `|∫ S p dμ - ∫ S q dμ| ≤ σ * √(2 * densityKL μ p q)`,
    2. `|∫ S p₁ dμ - ∫ S p₀ dμ| ≤ σ * (√(2 * densityKL μ p₁ q) + √(2 * densityKL μ p₀ q))`,
    3. Young spectral-gap bound (`0 < α`): `σ * √(2 * D) ≤ σ^2 / (2 * α) + α * D`. -/
theorem subgaussian_donsker_varadhan_sqrt_kl_and_gap_bound {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {p₁ p₀ q S : Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hp₁ : Continuous p₁) (hp₁_nn : ∀ ω, 0 ≤ p₁ ω) (hp₁_int : ∫ ω, p₁ ω ∂μ = 1)
    (hp₀ : Continuous p₀) (hp₀_nn : ∀ ω, 0 ≤ p₀ ω) (hp₀_int : ∫ ω, p₀ ω ∂μ = 1)
    (hq : Continuous q) (hq_pos : ∀ ω, 0 < q ω) (hq_int : ∫ ω, q ω ∂μ = 1)
    (hS : Continuous S)
    (hsubg : ∀ η : ℝ,
      Real.log (∫ ω, Real.exp (η * (S ω - ∫ z, S z * q z ∂μ)) * q ω ∂μ) ≤
        σ ^ 2 * η ^ 2 / 2) :
    |(∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * q ω ∂μ)| ≤
      σ * Real.sqrt (2 * densityKL μ p₁ q) ∧
    |(∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * p₀ ω ∂μ)| ≤
      σ * (Real.sqrt (2 * densityKL μ p₁ q) + Real.sqrt (2 * densityKL μ p₀ q)) ∧
    (∀ {D α : ℝ}, 0 ≤ D → 0 < α →
      σ * Real.sqrt (2 * D) ≤ σ ^ 2 / (2 * α) + α * D) := by
  have hone : ∀ {p : Ω → ℝ}, Continuous p → (∀ ω, 0 ≤ p ω) → (∫ ω, p ω ∂μ = 1) →
      |(∫ ω, S ω * p ω ∂μ) - (∫ ω, S ω * q ω ∂μ)| ≤
        σ * Real.sqrt (2 * densityKL μ p q) := by
    intro p hp hp_nn hp_int
    set m_q : ℝ := ∫ z, S z * q z ∂μ
    set Δ : ℝ := (∫ ω, S ω * p ω ∂μ) - m_q
    set D : ℝ := densityKL μ p q
    have hΦ_cont : Continuous (fun ω : Ω ↦ S ω - m_q) := hS.sub continuous_const
    have hint_Sp : Integrable (fun ω ↦ S ω * p ω) μ :=
      (hS.mul hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_p : Integrable p μ :=
      hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsub_int : (∫ ω, (S ω - m_q) * p ω ∂μ) = Δ := by
      have hd : ∀ ω : Ω, (S ω - m_q) * p ω = S ω * p ω - m_q * p ω := fun ω ↦ by ring
      simp_rw [hd]
      rw [integral_sub hint_Sp (hint_p.const_mul m_q), integral_const_mul, hp_int, mul_one]
    have hD_nn : 0 ≤ D :=
      (gibbs_nonneg_and_donsker_varadhan_density μ hp hp_nn hp_int hq hq_pos hq_int hΦ_cont 0).1
    have hquad : ∀ t : ℝ, 0 ≤ t → t * |Δ| ≤ D + σ ^ 2 * t ^ 2 / 2 := by
      intro t ht
      rcases le_or_gt 0 Δ with hΔ | hΔ
      · rw [abs_of_nonneg hΔ]
        have hdv := (gibbs_nonneg_and_donsker_varadhan_density μ hp hp_nn hp_int
          hq hq_pos hq_int hΦ_cont t).2.2
        rw [hsub_int] at hdv
        linarith [hsubg t]
      · rw [abs_of_neg hΔ]
        have hdv := (gibbs_nonneg_and_donsker_varadhan_density μ hp hp_nn hp_int
          hq hq_pos hq_int hΦ_cont (-t)).2.2
        rw [hsub_int] at hdv
        have hsg := hsubg (-t)
        have hsq_neg : (-t) ^ 2 = t ^ 2 := by ring
        rw [hsq_neg] at hsg
        linarith
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [zero_mul]
      by_contra hgt
      push Not at hgt
      have hbad := hquad ((D + 1) / |Δ|) (div_nonneg (by linarith) hgt.le)
      rw [div_mul_cancel₀ _ hgt.ne'] at hbad
      norm_num at hbad
    · rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
      · rw [← hD0, mul_zero, Real.sqrt_zero, mul_zero]
        by_contra hgt
        push Not at hgt
        have hbad := hquad (|Δ| / σ ^ 2) (div_nonneg hgt.le (sq_nonneg σ))
        rw [← hD0, zero_add] at hbad
        have hsimpl : σ ^ 2 * (|Δ| / σ ^ 2) ^ 2 / 2 = (|Δ| ^ 2 / σ ^ 2) / 2 := by
          field_simp [hσ_pos.ne']
        have hlhs_s : (|Δ| / σ ^ 2) * |Δ| = |Δ| ^ 2 / σ ^ 2 := by ring
        rw [hsimpl, hlhs_s] at hbad
        have hpos_q : 0 < |Δ| ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hgt) (sq_pos_of_pos hσ_pos)
        linarith
      · set t₀ : ℝ := Real.sqrt (2 * D) / σ
        have hsr_pos : 0 < Real.sqrt (2 * D) := Real.sqrt_pos.mpr (by positivity)
        have ht₀_pos : 0 < t₀ := div_pos hsr_pos hσ_pos
        have hbad := hquad t₀ ht₀_pos.le
        have hsq_t₀ : σ ^ 2 * t₀ ^ 2 / 2 = D := by
          dsimp [t₀]
          rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * D)]
          field_simp [hσ_pos.ne']
        rw [hsq_t₀] at hbad
        have hpos_f : 0 ≤ σ / Real.sqrt (2 * D) := div_nonneg hσ_pos.le hsr_pos.le
        have hm := mul_le_mul_of_nonneg_left hbad hpos_f
        have hl : (σ / Real.sqrt (2 * D)) * (t₀ * |Δ|) = |Δ| := by
          dsimp [t₀]
          field_simp [hσ_pos.ne', hsr_pos.ne']
        have hr : (σ / Real.sqrt (2 * D)) * (D + D) = σ * Real.sqrt (2 * D) := by
          have hsq2 : Real.sqrt (2 * D) * Real.sqrt (2 * D) = 2 * D :=
            Real.mul_self_sqrt (by positivity)
          field_simp [hsr_pos.ne']
          linarith
        rwa [hl, hr] at hm
  have hb1 := hone hp₁ hp₁_nn hp₁_int
  have hb0 := hone hp₀ hp₀_nn hp₀_int
  refine ⟨hb1, ?_, fun {D α} hD hα ↦ ?_⟩
  · have htri : |(∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * p₀ ω ∂μ)| ≤
        |(∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * q ω ∂μ)| +
          |(∫ ω, S ω * p₀ ω ∂μ) - (∫ ω, S ω * q ω ∂μ)| := by
      have heq : (∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * p₀ ω ∂μ) =
          ((∫ ω, S ω * p₁ ω ∂μ) - (∫ ω, S ω * q ω ∂μ)) -
            ((∫ ω, S ω * p₀ ω ∂μ) - (∫ ω, S ω * q ω ∂μ)) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith [htri, hb1, hb0]
  · have hsq_nn : 0 ≤ (σ / Real.sqrt (2 * α) - Real.sqrt α * Real.sqrt D) ^ 2 := sq_nonneg _
    have h2α_pos : 0 < 2 * α := by positivity
    have hsr2α : (Real.sqrt (2 * α)) ^ 2 = 2 * α := Real.sq_sqrt h2α_pos.le
    have hsrα : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
    have hsrD : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
    have hprod : (σ / Real.sqrt (2 * α)) * (Real.sqrt α * Real.sqrt D) =
        (σ * Real.sqrt (2 * D)) / 2 := by
      have hsr2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α := Real.sqrt_mul zero_le_two α
      have hsr2D : Real.sqrt (2 * D) = Real.sqrt 2 * Real.sqrt D := Real.sqrt_mul zero_le_two D
      have h2_eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      rw [hsr2, hsr2D, eq_div_iff (two_ne_zero' ℝ)]
      have hlhs2 : (σ / (Real.sqrt 2 * Real.sqrt α)) * (Real.sqrt α * Real.sqrt D) *
          (Real.sqrt 2 * Real.sqrt 2) = σ * (Real.sqrt 2 * Real.sqrt D) := by
        field_simp [hα_ne, h2_ne]
      rwa [h2_eq] at hlhs2
    have hexp : (σ / Real.sqrt (2 * α) - Real.sqrt α * Real.sqrt D) ^ 2 =
        σ ^ 2 / (2 * α) + α * D - σ * Real.sqrt (2 * D) := by
      calc (σ / Real.sqrt (2 * α) - Real.sqrt α * Real.sqrt D) ^ 2
          = (σ / Real.sqrt (2 * α)) ^ 2 + (Real.sqrt α) ^ 2 * (Real.sqrt D) ^ 2 -
              2 * ((σ / Real.sqrt (2 * α)) * (Real.sqrt α * Real.sqrt D)) := by ring
        _ = σ ^ 2 / (2 * α) + α * D - σ * Real.sqrt (2 * D) := by
            rw [div_pow, hsr2α, hsrα, hsrD, hprod]
            ring
    linarith

/-! ## Section 3 (`GSFD3`): Degree Trace Identity, Summed `§9BI.3` Rényi-`1/2`, & `CWCS1b` Weld -/

/-- Positive excited modes `{i ≠ i₀ | 0 < gramEig i}` of `gramSlice` relative to `i₀`. -/
def gramPosExcited (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (i₀ : SliceMode M d K) : Finset (SliceMode M d K) :=
  (@Finset.erase _ (Classical.decEq _) Finset.univ i₀).filter
    fun i ↦ 0 < gramEig G M R β K i

/-- Summed eigenbasis-free (`§9BI.3`) factored Rayleigh rate predicate at `(β, K)` with explicit
    rates `(γ_dn, γ_up)` expressed directly in `gramModeSpatialMean` + `gramModeDegMean / β`. -/
def GramSummedFactoredRates (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K L : ℕ) (γ_dn γ_up : ℝ) : Prop :=
  ∃ i₀ : SliceMode M d K,
    gramEig G M R β K i₀ = gramTopEig G M R β K ∧
    (∑ i ∈ gramPosExcited G M R β K i₀,
      (gramEig G M R β K i / gramTopEig G M R β K) ^ (2 * L) *
        ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
          (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β) ≤
      γ_dn * ∑ i ∈ gramPosExcited G M R β K i₀,
        (gramEig G M R β K i / gramTopEig G M R β K) ^ (2 * L) *
          Real.log (gramTopEig G M R β K / gramEig G M R β K i)) ∧
    (∑ i ∈ gramPosExcited G M R β K i₀,
      (gramEig G M R β K i / gramTopEig G M R β K) ^ (4 * L) *
        ((gramModeSpatialMean G M R β K i₀ - gramModeSpatialMean G M R β K i) +
          (gramModeDegMean G M R β K i₀ - gramModeDegMean G M R β K i) / β) ≤
      γ_up * ∑ i ∈ gramPosExcited G M R β K i₀,
        (gramEig G M R β K i / gramTopEig G M R β K) ^ (4 * L) *
          Real.log (gramTopEig G M R β K / gramEig G M R β K i))

/-- **`GSFD3a` (`gramModeDegMean_bounds_and_exact_trace_sum`).**
    1. Unconditional degree bounds: `0 ≤ gramModeDegMean i ≤ K * |Link3D M|` and `= 0` at `K = 0`.
    2. Exact eigenbasis-free trace identity: for every `n : ℕ`,
       `∑_i (gramEig i)^n * gramModeDegMean i = (diagonal sliceModeDeg * gramSlice^n).trace`.
    3. Unconditional `§9BI.5` soft volume bounds on `gramFactoredRayleigh i / gramEig i`
       differences at every `0 < β`. -/
theorem gramModeDegMean_bounds_and_exact_trace_sum
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (K : ℕ) :
    (∀ i : SliceMode M d K,
      0 ≤ gramModeDegMean G M R β K i ∧
      gramModeDegMean G M R β K i ≤ (K * Fintype.card (Link3D M) : ℕ)) ∧
    (∀ i : SliceMode M d 0, gramModeDegMean G M R β 0 i = 0) ∧
    (∀ (n : ℕ) [DecidableEq (SliceMode M d K)],
      (∑ i : SliceMode M d K,
        (gramEig G M R β K i) ^ n * gramModeDegMean G M R β K i) =
      (Matrix.diagonal (fun Γ : SliceMode M d K ↦ (sliceModeDeg Γ : ℝ)) *
        (gramSlice G M R β (K := K)) ^ n).trace) ∧
    (∀ {i i₀ : SliceMode M d K},
      0 < gramEig G M R β K i → 0 < gramEig G M R β K i₀ →
      gramFactoredRayleigh G M R β K i / gramEig G M R β K i -
        gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ ≤
          (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) +
            ((K * Fintype.card (Link3D M) : ℕ) : ℝ) / β ∧
      gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ -
        gramFactoredRayleigh G M R β K i / gramEig G M R β K i ≤
          (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) +
            gramModeDegMean G M R β K i₀ / β) := by
  have hdeg_le_mode : ∀ {K' : ℕ} (Γ : SliceMode M d K'),
      sliceModeDeg Γ ≤ K' * Fintype.card (Link3D M) := by
    intro K' Γ
    calc sliceModeDeg Γ = ∑ e : Link3D M, (Γ e).deg.1 := rfl
      _ ≤ ∑ _e : Link3D M, K' := Finset.sum_le_sum fun e _ ↦ Nat.lt_succ_iff.mp (Γ e).deg.2
      _ = K' * Fintype.card (Link3D M) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hdeg_bnds : ∀ i : SliceMode M d K,
      0 ≤ gramModeDegMean G M R β K i ∧
      gramModeDegMean G M R β K i ≤ (K * Fintype.card (Link3D M) : ℕ) := by
    intro i
    refine ⟨Finset.sum_nonneg fun Γ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_⟩
    calc gramModeDegMean G M R β K i
        ≤ ∑ Γ : SliceMode M d K,
            ((K * Fintype.card (Link3D M) : ℕ) : ℝ) * (gramEigVec G M R β K i Γ) ^ 2 := by
          refine Finset.sum_le_sum fun Γ _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hdeg_le_mode Γ) (sq_nonneg _)
      _ = ((K * Fintype.card (Link3D M) : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, gramEigVec_norm_sq_eq_one G M R β K i, mul_one]
  have hk0 : ∀ i : SliceMode M d 0, gramModeDegMean G M R β 0 i = 0 := by
    intro i
    unfold gramModeDegMean
    refine Finset.sum_eq_zero fun Γ _ ↦ ?_
    have hz : sliceModeDeg Γ = 0 := by
      have hle := hdeg_le_mode Γ
      omega
    simp [hz]
  have htrace : ∀ (n : ℕ) [DecidableEq (SliceMode M d K)],
      (∑ i : SliceMode M d K,
        (gramEig G M R β K i) ^ n * gramModeDegMean G M R β K i) =
      (Matrix.diagonal (fun Γ : SliceMode M d K ↦ (sliceModeDeg Γ : ℝ)) *
        (gramSlice G M R β (K := K)) ^ n).trace := by
    intro n _
    set T := gramSlice G M R β (K := K)
    set hT := gramSlice_isHermitian G M R β (K := K)
    obtain ⟨hU_left, hU_right, hspec⟩ := hermUnitary_frame hT
    rw [eigenvalues_eq_gramEig_gsfd G M R β] at hspec
    set Dmat : Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
      Matrix.diagonal (fun Γ : SliceMode M d K ↦ (sliceModeDeg Γ : ℝ))
    have htd := SliceTransferDeriv4D.trace_mul_conj_diag_pow (hermUnitary hT) Dmat
      (gramEig G M R β K) hU_left hU_right n
    rw [← hspec] at htd
    rw [htd]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    unfold gramModeDegMean
    dsimp only [Dmat]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, hermUnitary_eq_gramEigVec G M R β]
    ring
  refine ⟨hdeg_bnds, hk0, htrace, fun {i i₀} hi hi₀ ↦ ?_⟩
  have hsp_bnds : ∀ {j : SliceMode M d K}, 0 < gramEig G M R β K j →
      0 ≤ gramModeSpatialMean G M R β K j ∧
      gramModeSpatialMean G M R β K j ≤
        (2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ) := by
    intro j hj
    obtain ⟨hp_nn, -, hp_cont, hp_int, -⟩ :=
      gramModeDensity_prob_and_orthogonality G M R hβ.le hj
    have hsc_props :=
      (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.1
    have hsc_cont := continuous_spatSliceScore G M R hβ.le K
    have hint1 : Integrable
        (fun V ↦ spatSliceScore G R β K V * gramModeDensity G M R β K j V) (sliceHaar3D G M) :=
      (hsc_cont.mul hp_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (gramModeDensity G M R β K j) (sliceHaar3D G M) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨integral_nonneg fun V ↦ mul_nonneg (hsc_props V 1).1 (hp_nn V), ?_⟩
    have hm := integral_mono hint1
      (hint2.const_mul ((2 * (d : ℝ) + 1) * (Fintype.card (Plaquette3D M) : ℝ)))
      fun V ↦ mul_le_mul_of_nonneg_right (hsc_props V 1).2.1 (hp_nn V)
    rw [integral_const_mul, hp_int, mul_one] at hm
    exact hm
  have h1c := (gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg G M R (K := K) hβ).2.2 hi hi₀
  obtain ⟨hsp_i0, hsp_i1⟩ := hsp_bnds hi
  obtain ⟨hsp_00, hsp_01⟩ := hsp_bnds hi₀
  obtain ⟨hdeg_i0, hdeg_i1⟩ := hdeg_bnds i
  obtain ⟨hdeg_00, _⟩ := hdeg_bnds i₀
  have hdeg_div : (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β ≤
      ((K * Fintype.card (Link3D M) : ℕ) : ℝ) / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  refine ⟨?_, ?_⟩
  · rw [h1c.1]
    linarith
  · refine h1c.2.trans ?_
    linarith

private lemma renyiHalf_kl_sum_le {I : Type*} (E : Finset I) (t : I → ℝ)
    (ht_pos : ∀ i ∈ E, 0 < t i) :
    (∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2)) ≤
      (1 + ∑ i ∈ E, (t i) ^ 2) *
        (2 * Real.log (1 + ∑ i ∈ E, t i) - Real.log (1 + ∑ i ∈ E, (t i) ^ 2)) := by
  set S₁ : ℝ := ∑ i ∈ E, t i
  set S₂ : ℝ := ∑ i ∈ E, (t i) ^ 2
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i hi ↦ (ht_pos i hi).le
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1S₁ : 0 < 1 + S₁ := by linarith
  have h1S₂ : 0 < 1 + S₂ := by linarith
  set r : ℝ := (1 + S₂) / (1 + S₁)
  have hr_pos : 0 < r := div_pos h1S₂ h1S₁
  have hterm : ∀ i ∈ E,
      (t i) ^ 2 * Real.log (r / t i) ≤ r * t i - (t i) ^ 2 := by
    intro i hi
    have hti := ht_pos i hi
    have hti2 : 0 < (t i) ^ 2 := sq_pos_of_pos hti
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hti)
    have hmul := mul_le_mul_of_nonneg_left hlog hti2.le
    have hrhs : (t i) ^ 2 * (r / t i - 1) = r * t i - (t i) ^ 2 := by
      field_simp [hti.ne']
    rwa [hrhs] at hmul
  have hsum_e := Finset.sum_le_sum hterm
  have hrhs_e : (∑ i ∈ E, (r * t i - (t i) ^ 2)) = r * S₁ - S₂ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrhs_e] at hsum_e
  have hlhs_e : (∑ i ∈ E, (t i) ^ 2 * Real.log (r / t i)) =
      S₂ * Real.log r + (1 / 2) * ∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) := by
    have hpt : ∀ i ∈ E,
        (t i) ^ 2 * Real.log (r / t i) =
          (t i) ^ 2 * Real.log r + (1 / 2) * ((t i) ^ 2 * Real.log (1 / (t i) ^ 2)) := by
      intro i hi
      have hti := ht_pos i hi
      have h1d : Real.log (1 / (t i) ^ 2) = -(2 * Real.log (t i)) := by
        rw [one_div, Real.log_inv, Real.log_pow]
        push_cast
        ring
      rw [Real.log_div hr_pos.ne' hti.ne', h1d]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hlhs_e] at hsum_e
  have h0_exact : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have htot2 := add_le_add h0_exact hsum_e
  have hzero2 : (r - 1) + (r * S₁ - S₂) = 0 := by
    dsimp [r]
    field_simp [h1S₁.ne']
    ring
  have hlog_r_pos : Real.log r = Real.log (1 + S₂) - Real.log (1 + S₁) := by
    dsimp [r]
    exact Real.log_div h1S₂.ne' h1S₁.ne'
  rw [hzero2, hlog_r_pos] at htot2
  have hle_strict : (∑ i ∈ E, (t i) ^ 2 * Real.log (1 / (t i) ^ 2)) ≤
      (1 + S₂) * (2 * Real.log (1 + S₁) - 2 * Real.log (1 + S₂)) := by linarith
  have hlog2_nn : 0 ≤ Real.log (1 + S₂) := Real.log_nonneg (by linarith)
  refine hle_strict.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) h1S₂.le

private lemma polyPartition4D_eq_gramSlice_trace_pow_gsfd {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ} (R : ContUnitaryRep G d)
    {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) [NeZero n] [hdec : DecidableEq (SliceMode M d K)] :
    polyPartition4D G R b K (cons4 n M) = ((gramSlice G M R b (K := K)) ^ n).trace := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact polyPartition4D_eq_trace_pow G R hb0 m M

/-- **`GSFD3b` (`polyAxis0Defect_deriv_le_of_summed_factored_rates`).**
    Summed eigenbasis-free (`§9BI.3`) Rényi-`1/2` derivative bound on `polyAxis0Defect G R b K
    (2 * L) M` (`0 < β`, `1 ≤ L`) directly from `GramSummedFactoredRates` (`GSFD1` spatial +
    degree split): proves `polyAxis0Defect` is differentiable at `β` with derivative bounded by
    `2 * γ_dn * polyAxis0Defect G R β K L M + γ_up * polyAxis0Defect G R β K (2 * L) M`. -/
theorem polyAxis0Defect_deriv_le_of_summed_factored_rates
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {γ_dn γ_up : ℝ} (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hrates : GramSummedFactoredRates G M R β K L γ_dn γ_up) :
    ∃ d_val : ℝ,
      HasDerivAt (fun b ↦ polyAxis0Defect G R b K (2 * L) M) d_val β ∧
      d_val ≤ 2 * γ_dn * polyAxis0Defect G R β K L M +
        γ_up * polyAxis0Defect G R β K (2 * L) M := by
  classical
  have hL_pos : 0 < L := NeZero.pos L
  have h2L_pos : 0 < 2 * L := NeZero.pos (2 * L)
  have h4L_pos : 0 < 2 * (2 * L) := by omega
  have : NeZero (2 * (2 * L)) := ⟨h4L_pos.ne'⟩
  set T : ℝ → Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
    fun b ↦ gramSlice G M R b (K := K)
  set T' : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := gramFactoredDeriv G M R β K
  have hentry := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M R (K := K) hβ).2.2.2
  have htr2_pos : 0 < ((T β) ^ (2 * L)).trace := by
    rw [← polyPartition4D_eq_gramSlice_trace_pow_gsfd R hβ.le (2 * L)]
    exact lt_of_lt_of_le zero_lt_one (one_le_polyPartition4D G R hβ.le (cons4 (2 * L) M))
  have htr4_pos : 0 < ((T β) ^ (2 * (2 * L))).trace := by
    rw [← polyPartition4D_eq_gramSlice_trace_pow_gsfd R hβ.le (2 * (2 * L))]
    exact lt_of_lt_of_le zero_lt_one (one_le_polyPartition4D G R hβ.le (cons4 (2 * (2 * L)) M))
  have hd_td := SliceTransferDeriv4D.hasDerivAt_defect hentry (2 * L)
    htr2_pos.ne' htr4_pos.ne'
  have hev : (fun b ↦ polyAxis0Defect G R b K (2 * L) M) =ᶠ[𝓝 β]
      fun b ↦ 2 * Real.log (((T b) ^ (2 * L)).trace) -
        Real.log (((T b) ^ (2 * (2 * L))).trace) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    unfold polyAxis0Defect
    rw [polyPartition4D_eq_gramSlice_trace_pow_gsfd R hb.le (2 * L),
      polyPartition4D_eq_gramSlice_trace_pow_gsfd R hb.le (2 * (2 * L))]
  set d_val : ℝ :=
    2 * ((2 * L : ℕ) : ℝ) *
      ((T' * (T β) ^ (2 * L - 1)).trace / ((T β) ^ (2 * L)).trace -
        (T' * (T β) ^ (2 * (2 * L) - 1)).trace / ((T β) ^ (2 * (2 * L))).trace)
  refine ⟨d_val, hd_td.congr_of_eventuallyEq hev, ?_⟩
  obtain ⟨i₀, hi₀_top, hdn_sum, hup_sum⟩ := hrates
  have herase_eq : Finset.univ.erase i₀ =
      @Finset.erase _ (Classical.decEq _) Finset.univ i₀ := by
    ext x
    simp [Finset.mem_erase]
  have htop_pos : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ.le M K
  have hi₀_pos : 0 < gramEig G M R β K i₀ := by rwa [hi₀_top]
  set hT := gramSlice_isHermitian G M R β (K := K)
  obtain ⟨hU_left, hU_right, hspec⟩ := hermUnitary_frame hT
  rw [eigenvalues_eq_gramEig_gsfd G M R β] at hspec
  have hray_eq : ∀ i : SliceMode M d K,
      ((hermUnitary hT)ᵀ * T' * hermUnitary hT) i i = gramFactoredRayleigh G M R β K i := by
    intro i
    unfold gramFactoredRayleigh
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      hermUnitary_eq_gramEigVec G M R β]
    rw [Finset.sum_comm]
  have hnum_pow : ∀ (m : ℕ), 2 ≤ m →
      (T' * (T β) ^ (m - 1)).trace =
        (gramEig G M R β K i₀) ^ m *
          (gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ +
            ∑ i ∈ gramPosExcited G M R β K i₀,
              (gramEig G M R β K i / gramEig G M R β K i₀) ^ m *
                (gramFactoredRayleigh G M R β K i / gramEig G M R β K i)) := by
    intro m hm2
    have htr := SliceTransferDeriv4D.trace_mul_conj_diag_pow (hermUnitary hT) T'
      (gramEig G M R β K) hU_left hU_right (m - 1)
    rw [← hspec] at htr
    rw [htr]
    simp_rw [hray_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h1_i0 : (gramEig G M R β K i₀) ^ (m - 1) * gramFactoredRayleigh G M R β K i₀ =
        (gramEig G M R β K i₀) ^ m *
          (gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀) := by
      have hp : (gramEig G M R β K i₀) ^ m =
          (gramEig G M R β K i₀) ^ (m - 1) * gramEig G M R β K i₀ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp, mul_assoc, mul_div_cancel₀ _ hi₀_pos.ne']
    have hfilt : (∑ i ∈ Finset.univ.erase i₀,
        (gramEig G M R β K i) ^ (m - 1) * gramFactoredRayleigh G M R β K i) =
        ∑ i ∈ gramPosExcited G M R β K i₀,
          (gramEig G M R β K i) ^ (m - 1) * gramFactoredRayleigh G M R β K i := by
      rw [herase_eq]
      unfold gramPosExcited
      refine (Finset.sum_filter_of_ne fun i _ hne0 ↦ ?_).symm
      rcases eq_or_lt_of_le (gramEig_nonneg G M R β K i) with hz | hpos
      · exfalso
        exact hne0 (by rw [← hz, zero_pow (by omega : m - 1 ≠ 0), zero_mul])
      · exact hpos
    rw [h1_i0, hfilt, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_pos : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hi).2
    have hp_i : (gramEig G M R β K i) ^ m =
        (gramEig G M R β K i) ^ (m - 1) * gramEig G M R β K i := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hi₀_pos.ne'), hp_i, mul_assoc,
      mul_div_cancel₀ _ hi_pos.ne']
  have hden_pow : ∀ (m : ℕ), 1 ≤ m →
      ((T β) ^ m).trace =
        (gramEig G M R β K i₀) ^ m *
          (1 + ∑ i ∈ gramPosExcited G M R β K i₀,
            (gramEig G M R β K i / gramEig G M R β K i₀) ^ m) := by
    intro m hm1
    have htr := SliceTransferDeriv4D.trace_conj_diag_pow (hermUnitary hT)
      (gramEig G M R β K) hU_left hU_right m
    rw [← hspec] at htr
    rw [htr]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hfilt : (∑ i ∈ Finset.univ.erase i₀, (gramEig G M R β K i) ^ m) =
        ∑ i ∈ gramPosExcited G M R β K i₀, (gramEig G M R β K i) ^ m := by
      rw [herase_eq]
      unfold gramPosExcited
      refine (Finset.sum_filter_of_ne fun i _ hne0 ↦ ?_).symm
      rcases eq_or_lt_of_le (gramEig_nonneg G M R β K i) with hz | hpos
      · exfalso
        exact hne0 (by rw [← hz, zero_pow (by omega : m ≠ 0)])
      · exact hpos
    rw [hfilt, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hi₀_pos.ne')]
  set E := gramPosExcited G M R β K i₀
  set q : SliceMode M d K → ℝ := fun i ↦ gramEig G M R β K i / gramTopEig G M R β K
  have hq_eq : ∀ i, gramEig G M R β K i / gramEig G M R β K i₀ = q i := fun i ↦ by
    dsimp [q]
    rw [hi₀_top]
  set S_L : ℝ := ∑ i ∈ E, (q i) ^ L
  set S_2L : ℝ := ∑ i ∈ E, (q i) ^ (2 * L)
  set S_4L : ℝ := ∑ i ∈ E, (q i) ^ (4 * L)
  have hq_pos : ∀ i ∈ E, 0 < q i := fun i hi ↦
    div_pos (Finset.mem_filter.mp hi).2 htop_pos
  have hS2_nn : 0 ≤ S_2L := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq_pos i hi).le _
  have hS4_nn : 0 ≤ S_4L := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq_pos i hi).le _
  have h1S2 : 0 < 1 + S_2L := by linarith
  have h1S4 : 0 < 1 + S_4L := by linarith
  have hquot : ∀ (m : ℕ), 2 ≤ m →
      (T' * (T β) ^ (m - 1)).trace / ((T β) ^ m).trace =
        gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀ +
          (∑ i ∈ E, (q i) ^ m *
            (gramFactoredRayleigh G M R β K i / gramEig G M R β K i -
              gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀)) /
            (1 + ∑ i ∈ E, (q i) ^ m) := by
    intro m hm2
    rw [hnum_pow m hm2, hden_pow m (by omega)]
    simp_rw [hq_eq]
    have hpow_ne : (gramEig G M R β K i₀) ^ m ≠ 0 := pow_ne_zero m hi₀_pos.ne'
    have h1_pos : 0 < 1 + ∑ i ∈ E, (q i) ^ m := by
      have hnn_m : 0 ≤ ∑ i ∈ E, (q i) ^ m :=
        Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq_pos i hi).le m
      linarith
    rw [mul_div_mul_left _ _ hpow_ne]
    set s₀ := gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀
    have hsub_sum : (∑ i ∈ E, (q i) ^ m *
          (gramFactoredRayleigh G M R β K i / gramEig G M R β K i - s₀)) =
        (∑ i ∈ E, (q i) ^ m * (gramFactoredRayleigh G M R β K i / gramEig G M R β K i)) -
          s₀ * ∑ i ∈ E, (q i) ^ m := by
      have hd : ∀ i ∈ E, (q i) ^ m *
          (gramFactoredRayleigh G M R β K i / gramEig G M R β K i - s₀) =
          (q i) ^ m * (gramFactoredRayleigh G M R β K i / gramEig G M R β K i) -
            s₀ * (q i) ^ m := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub_sum, div_eq_iff h1_pos.ne', add_mul, div_mul_cancel₀ _ h1_pos.ne']
    ring
  have h22_eq : 2 * (2 * L) = 4 * L := by ring
  have hd_cancel : d_val =
      (4 * (L : ℝ) / (1 + S_2L)) *
        (∑ i ∈ E, (q i) ^ (2 * L) *
          ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) -
      (4 * (L : ℝ) / (1 + S_4L)) *
        (∑ i ∈ E, (q i) ^ (4 * L) *
          ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) := by
    dsimp [d_val]
    rw [hquot (2 * L) (by omega), hquot (2 * (2 * L)) (by omega)]
    simp_rw [h22_eq]
    have h1c_rw : ∀ (m : ℕ),
        (∑ i ∈ E, (q i) ^ m *
          (gramFactoredRayleigh G M R β K i / gramEig G M R β K i -
            gramFactoredRayleigh G M R β K i₀ / gramEig G M R β K i₀)) =
        ∑ i ∈ E, (q i) ^ m *
          ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β) := fun m ↦ by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_pos : 0 < gramEig G M R β K i := (Finset.mem_filter.mp hi).2
      rw [((gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg G M R (K := K) hβ).2.2
        hi_pos hi₀_pos).1]
    rw [h1c_rw (2 * L), h1c_rw (4 * L)]
    dsimp [S_2L, S_4L]
    push_cast
    ring
  have hpoly_eq : ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)],
      polyAxis0Defect G R β K m M =
        2 * Real.log (1 + ∑ i ∈ E, (q i) ^ m) - Real.log (1 + ∑ i ∈ E, (q i) ^ (2 * m)) := by
    intro m _ _
    unfold polyAxis0Defect
    rw [polyPartition4D_eq_gramSlice_trace_pow_gsfd R hβ.le m,
      polyPartition4D_eq_gramSlice_trace_pow_gsfd R hβ.le (2 * m),
      hden_pow m (NeZero.pos m), hden_pow (2 * m) (NeZero.pos (2 * m))]
    simp_rw [hq_eq]
    have hp1 : 0 < (gramEig G M R β K i₀) ^ m := pow_pos hi₀_pos m
    have hp2 : 0 < (gramEig G M R β K i₀) ^ (2 * m) := pow_pos hi₀_pos (2 * m)
    have hs1 : 0 < 1 + ∑ i ∈ E, (q i) ^ m := by
      linarith [Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq_pos i hi).le m]
    have hs2 : 0 < 1 + ∑ i ∈ E, (q i) ^ (2 * m) := by
      linarith [Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq_pos i hi).le (2 * m)]
    rw [Real.log_mul hp1.ne' hs1.ne', Real.log_mul hp2.ne' hs2.ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog_scale : ∀ (m : ℕ), 1 ≤ m → ∀ i ∈ E,
      Real.log (gramTopEig G M R β K / gramEig G M R β K i) =
        Real.log (1 / ((q i) ^ m) ^ 2) / (2 * (m : ℝ)) := by
    intro m _ i hi
    have hqi := hq_pos i hi
    have hinv_q : gramTopEig G M R β K / gramEig G M R β K i = (q i)⁻¹ := by
      dsimp [q]
      rw [inv_div]
    rw [hinv_q, Real.log_inv, one_div, Real.log_inv, Real.log_pow, Real.log_pow]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    push_cast
    rw [eq_div_iff hm_ne]
    ring
  have hdn_part :
      (4 * (L : ℝ) / (1 + S_2L)) *
        (∑ i ∈ E, (q i) ^ (2 * L) *
          ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) ≤
      2 * γ_dn * polyAxis0Defect G R β K L M := by
    have hkl := renyiHalf_kl_sum_le E (fun i ↦ (q i) ^ L)
      (fun i hi ↦ pow_pos (hq_pos i hi) L)
    have hsq_eq : (∑ i ∈ E, ((q i) ^ L) ^ 2) = S_2L :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq_eq] at hkl
    have hrw1 : γ_dn * ∑ i ∈ E, (q i) ^ (2 * L) *
        Real.log (gramTopEig G M R β K / gramEig G M R β K i) =
        (γ_dn / (2 * (L : ℝ))) *
          ∑ i ∈ E, ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2) := by
      have hc : (∑ i ∈ E, (q i) ^ (2 * L) *
          Real.log (gramTopEig G M R β K / gramEig G M R β K i)) =
          ∑ i ∈ E, (((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2)) *
            (1 / (2 * (L : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hlog_scale L hL_pos i hi]
        have hp : (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := by ring
        rw [hp]
        ring
      rw [hc, ← Finset.sum_mul]
      ring
    have hs1 := (hdn_sum.trans_eq hrw1).trans
      (mul_le_mul_of_nonneg_left hkl (div_nonneg hγ_dn (by positivity)))
    have hfac1_nn : 0 ≤ 4 * (L : ℝ) / (1 + S_2L) := div_nonneg (by positivity) h1S2.le
    have hm1 := mul_le_mul_of_nonneg_left hs1 hfac1_nn
    rw [hpoly_eq L]
    dsimp [E, q, S_L, S_2L] at hm1 ⊢
    have h2L_ne : (2 * (L : ℝ)) ≠ 0 := by positivity
    have h1_ne : 1 + ∑ i ∈ E, (q i) ^ (2 * L) ≠ 0 := h1S2.ne'
    dsimp [E, q] at h1_ne
    refine hm1.trans_eq ?_
    rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero h1_ne h2L_ne)]
    ring
  have hup_part :
      -(4 * (L : ℝ) / (1 + S_4L)) *
        (∑ i ∈ E, (q i) ^ (4 * L) *
          ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
            (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) ≤
      γ_up * polyAxis0Defect G R β K (2 * L) M := by
    have hflip :
        -(4 * (L : ℝ) / (1 + S_4L)) *
          (∑ i ∈ E, (q i) ^ (4 * L) *
            ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
              (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) =
        (4 * (L : ℝ) / (1 + S_4L)) *
          (∑ i ∈ E, (q i) ^ (4 * L) *
            ((gramModeSpatialMean G M R β K i₀ - gramModeSpatialMean G M R β K i) +
              (gramModeDegMean G M R β K i₀ - gramModeDegMean G M R β K i) / β)) := by
      have hn : ∀ i ∈ E,
          (q i) ^ (4 * L) *
            ((gramModeSpatialMean G M R β K i₀ - gramModeSpatialMean G M R β K i) +
              (gramModeDegMean G M R β K i₀ - gramModeDegMean G M R β K i) / β) =
          -((q i) ^ (4 * L) *
            ((gramModeSpatialMean G M R β K i - gramModeSpatialMean G M R β K i₀) +
              (gramModeDegMean G M R β K i - gramModeDegMean G M R β K i₀) / β)) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hn, Finset.sum_neg_distrib]
      ring
    rw [hflip]
    have hkl2 := renyiHalf_kl_sum_le E (fun i ↦ (q i) ^ (2 * L))
      (fun i hi ↦ pow_pos (hq_pos i hi) (2 * L))
    have hsq2 : (∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2) = S_4L :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq2] at hkl2
    have hrw2 : γ_up * ∑ i ∈ E, (q i) ^ (4 * L) *
        Real.log (gramTopEig G M R β K / gramEig G M R β K i) =
        (γ_up / (4 * (L : ℝ))) *
          ∑ i ∈ E, ((q i) ^ (2 * L)) ^ 2 * Real.log (1 / ((q i) ^ (2 * L)) ^ 2) := by
      have hc : (∑ i ∈ E, (q i) ^ (4 * L) *
          Real.log (gramTopEig G M R β K / gramEig G M R β K i)) =
          ∑ i ∈ E, (((q i) ^ (2 * L)) ^ 2 * Real.log (1 / ((q i) ^ (2 * L)) ^ 2)) *
            (1 / (4 * (L : ℝ))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hlog_scale (2 * L) h2L_pos i hi]
        have hp : (q i) ^ (4 * L) = ((q i) ^ (2 * L)) ^ 2 := by ring
        have hcast : (2 * ((2 * L : ℕ) : ℝ)) = 4 * (L : ℝ) := by push_cast; ring
        rw [hp, hcast]
        ring
      rw [hc, ← Finset.sum_mul]
      ring
    have hs2 := (hup_sum.trans_eq hrw2).trans
      (mul_le_mul_of_nonneg_left hkl2 (div_nonneg hγ_up (by positivity)))
    have hfac2_nn : 0 ≤ 4 * (L : ℝ) / (1 + S_4L) := div_nonneg (by positivity) h1S4.le
    have hm2 := mul_le_mul_of_nonneg_left hs2 hfac2_nn
    rw [hpoly_eq (2 * L), h22_eq]
    dsimp [E, q, S_2L, S_4L] at hm2 ⊢
    have h4L_ne : (4 * (L : ℝ)) ≠ 0 := by positivity
    have h1_ne : 1 + ∑ i ∈ E, (q i) ^ (4 * L) ≠ 0 := h1S4.ne'
    dsimp [E, q] at h1_ne
    refine hm2.trans_eq ?_
    rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero h1_ne h4L_ne)]
    ring
  rw [hd_cancel]
  linarith [hdn_part, hup_part]

private lemma deriv_le_of_right_diff_quotient {f : ℝ → ℝ} {f' β δ S : ℝ}
    (hf : HasDerivAt f f' β) (hδ : 0 < δ)
    (hinc : ∀ b ∈ Ioo β (β + δ), f b - f β ≤ S * (b - β)) :
    f' ≤ S := by
  set g : ℝ → ℝ := fun x ↦ S * (x - β) - (f x - f β)
  have hg : HasDerivAt g (S - f') β := by
    have h1 : HasDerivAt (fun x ↦ S * (x - β)) (S * (1 - 0)) β :=
      ((hasDerivAt_id β).sub (hasDerivAt_const β β)).const_mul S
    have h1s : S * (1 - 0) = S := by ring
    rw [h1s] at h1
    have h2 : HasDerivAt (fun x ↦ f x - f β) (f' - 0) β :=
      hf.sub (hasDerivAt_const β (f β))
    have h2s : f' - 0 = f' := by ring
    rw [h2s] at h2
    exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE β)
  have hnn : 0 ≤ S - f' := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : β < β + δ)] with x hx
    rw [slope_def_field]
    have hg0 : g β = 0 := by simp [g]
    have hgx : 0 ≤ g x := by
      dsimp [g]
      linarith [hinc x hx]
    rw [hg0, sub_zero]
    exact div_nonneg hgx (sub_nonneg.mpr hx.1.le)
  linarith

/-- **`GSFD3c` (`defectSlope_le_of_eventually_summed_factored_rates`).**
    Answers `§9BI.4` by transferring finite-`K` summed factored Rayleigh bounds on `Icc β (β + δ)`
    (`δ > 0`) to `SwapDefectSlope4D.defectSlope (charPlaq G R) β (2 * N) ≤ S` via right difference
    quotients and `tendsto_polyAxis0Defect`, with **zero derivative-limit interchange**. -/
theorem defectSlope_le_of_eventually_summed_factored_rates
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {β δ S : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (N : ℕ) [NeZero N] [inst2N : NeZero (2 * N)]
    (hev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
      ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
        GramSummedFactoredRates G (slice4 N) R b K N γ_dn γ_up ∧
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) +
          γ_up * polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ S) :
    defectSlope (charPlaq G R) β (2 * N) ≤ S := by
  have hinst : inst2N = ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩ := Subsingleton.elim _ _
  subst hinst
  have hd_swap := hasDerivAt_swapDefect4D (G := G)
    (continuous_charPlaq G R) hβ (NeZero.pos (2 * N))
  refine deriv_le_of_right_diff_quotient hd_swap hδ fun b₁ hb₁ ↦ ?_
  have hK_inc : ∀ᶠ K : ℕ in atTop,
      polyAxis0Defect G R b₁ K (2 * N) (slice4 N) -
        polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ S * (b₁ - β) := by
    filter_upwards [hev] with K hK
    set fK : ℝ → ℝ := fun x ↦ polyAxis0Defect G R x K (2 * N) (slice4 N)
    have hsub_Icc : Icc β b₁ ⊆ Icc β (β + δ) :=
      fun x hx ↦ ⟨hx.1, hx.2.trans hb₁.2.le⟩
    have hderiv_all : ∀ x ∈ Icc β b₁, ∃ d_x : ℝ, HasDerivAt fK d_x x ∧ d_x ≤ S := by
      intro x hx
      obtain ⟨γ_dn, γ_up, hγ_dn, hγ_up, hr, hleS⟩ := hK x (hsub_Icc hx)
      obtain ⟨d_x, hdx, hdle⟩ := polyAxis0Defect_deriv_le_of_summed_factored_rates
        G (slice4 N) R (lt_of_lt_of_le hβ hx.1) K N hγ_dn hγ_up hr
      exact ⟨d_x, hdx, hdle.trans hleS⟩
    set fK' : ℝ → ℝ := fun x ↦
      if hx : x ∈ Icc β b₁ then Classical.choose (hderiv_all x hx) else 0
    have hfK_cont : ContinuousOn fK (Icc β b₁) := fun x hx ↦
      (Classical.choose_spec (hderiv_all x hx)).1.continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope fK fK' hb₁.1 hfK_cont
      (fun x hx ↦ by
        have hx_cc : x ∈ Icc β b₁ := ⟨hx.1.le, hx.2.le⟩
        have heq : fK' x = Classical.choose (hderiv_all x hx_cc) := by
          dsimp only [fK']
          split_ifs
          rfl
        rw [heq]
        exact (Classical.choose_spec (hderiv_all x hx_cc)).1)
    have hξ_cc : ξ ∈ Icc β b₁ := ⟨hξ.1.le, hξ.2.le⟩
    have hf'le : fK' ξ ≤ S := by
      have heq : fK' ξ = Classical.choose (hderiv_all ξ hξ_cc) := by
        dsimp only [fK']
        split_ifs
        rfl
      rw [heq]
      exact (Classical.choose_spec (hderiv_all ξ hξ_cc)).2
    have hpos : 0 < b₁ - β := sub_pos.mpr hb₁.1
    have hmul := mul_le_mul_of_nonneg_right hf'le hpos.le
    rwa [hξe, div_mul_cancel₀ _ hpos.ne'] at hmul
  have ht1 := tendsto_polyAxis0Defect G R (lt_of_lt_of_le hβ hb₁.1.le).le (2 * N) (slice4 N)
  have ht0 := tendsto_polyAxis0Defect G R hβ.le (2 * N) (slice4 N)
  have hlim := le_of_tendsto (ht1.sub ht0) hK_inc
  have hdbl1 := (kernel_box_facts G R (lt_of_lt_of_le hβ hb₁.1.le).le N).1
  have hdbl0 := (kernel_box_facts G R hβ.le N).1
  rwa [← hdbl1, ← hdbl0] at hlim

/-- **`GSFD3d` (`unboundedCold_of_summed_factored_rayleigh_linear_slopes`).**
    Exact `§9BI.4` weld of `GSFD3c` with `CWCS1b` (`unboundedCold_of_continuous_linear_slopes`):
    if for some continuous `C : ℝ → ℝ`, at every dyadic step `k` and `β ≥ lastColdOf (2^k * (2*M))`
    on the `1 / 75` sublevel, finite-`K` summed factored Rayleigh rates bound the defect derivative
    on `[β, β + δ]` by `C β * (k + 1)` eventually in `K`, then `UnboundedCold` holds! -/
theorem unboundedCold_of_summed_factored_rayleigh_linear_slopes
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {C : ℝ → ℝ} (hC_cont : Continuous C)
    (hrates_sublevel : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf G L₀ (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ b ∈ Icc β (β + δ),
        ∃ γ_dn γ_up : ℝ, 0 ≤ γ_dn ∧ 0 ≤ γ_up ∧
          GramSummedFactoredRates G (slice4 (2 ^ k * M)) L₀.carrier.rep b K (2 ^ k * M) γ_dn γ_up ∧
          2 * γ_dn * polyAxis0Defect G L₀.carrier.rep b K (2 ^ k * M) (slice4 (2 ^ k * M)) +
            γ_up * polyAxis0Defect G L₀.carrier.rep b K (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) ≤
            C β * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  refine unboundedCold_of_continuous_linear_slopes G L₀ (Nat.mul_pos two_pos hM) hC_cont ?_
  intro k β hlast h75
  have hNk_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h2Nk_pos : 0 < 2 ^ k * (2 * M) := Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
  have hβ_pos : 0 < β := lt_of_lt_of_le (lastColdOf_pos G L₀ h2Nk_pos) hlast
  let inst1 : NeZero (2 ^ k * M) := ⟨hNk_pos.ne'⟩
  let inst2 : NeZero (2 * (2 ^ k * M)) := ⟨(Nat.mul_pos two_pos hNk_pos).ne'⟩
  obtain ⟨δ, hδ, hev⟩ := @hrates_sublevel k inst1 inst2 β hlast h75
  have heq_side : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
  have hplaq : L₀.carrier.wilsonPlaq = charPlaq G L₀.carrier.rep := rfl
  rw [heq_side, hplaq]
  exact @defectSlope_le_of_eventually_summed_factored_rates G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    L₀.repDim L₀.carrier.rep β δ (C β * ((k : ℝ) + 1)) hβ_pos hδ (2 ^ k * M) inst1 inst2 hev

/-! ## Section 4 (`GSFD4`): Concrete `SU(2)`/`SU(3)` Checks & Bhanot–Creutz Coexistence Foil -/

/-- **`GSFD4a` (`su2_su3_gramFactorization_and_donsker_varadhan_checks`).**
    Unconditional concrete checks on `SU2Group` (`su2FundRep`) and `SU3Group` (`su3FundRep`) at
    every `0 < β`, `M`, and `K`: unit mass of `gramModeDensity`, exact `GSFD1c` zero-`1/λ_i`
    Rayleigh decomposition, `0 ≤ gramModeSpatialKL`, and `K = 0` vanishing of
    `gramFactoredRayleigh`. -/
theorem su2_su3_gramFactorization_and_donsker_varadhan_checks
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) {β : ℝ} (hβ : 0 < β) :
    (∃ i₂ : SliceMode M 2 K,
      gramEig SU2Group M su2FundRep β K i₂ = gramTopEig SU2Group M su2FundRep β K ∧
      (∫ V : Link3D M → SU2Group,
        gramModeDensity SU2Group M su2FundRep β K i₂ V ∂(sliceHaar3D SU2Group M)) = 1 ∧
      gramFactoredRayleigh SU2Group M su2FundRep β K i₂ /
        gramEig SU2Group M su2FundRep β K i₂ =
          gramModeSpatialMean SU2Group M su2FundRep β K i₂ +
            gramModeDegMean SU2Group M su2FundRep β K i₂ / β ∧
      0 ≤ gramModeSpatialKL SU2Group M su2FundRep β K i₂) ∧
    (∃ i₃ : SliceMode M 3 K,
      gramEig SU3Group M su3FundRep β K i₃ = gramTopEig SU3Group M su3FundRep β K ∧
      (∫ V : Link3D M → SU3Group,
        gramModeDensity SU3Group M su3FundRep β K i₃ V ∂(sliceHaar3D SU3Group M)) = 1 ∧
      gramFactoredRayleigh SU3Group M su3FundRep β K i₃ /
        gramEig SU3Group M su3FundRep β K i₃ =
          gramModeSpatialMean SU3Group M su3FundRep β K i₃ +
            gramModeDegMean SU3Group M su3FundRep β K i₃ / β ∧
      0 ≤ gramModeSpatialKL SU3Group M su3FundRep β K i₃) ∧
    (∀ i₀ : SliceMode M 3 0, gramFactoredRayleigh SU3Group M su3FundRep β 0 i₀ = 0) := by
  obtain ⟨i₂, hi₂⟩ := exists_gramEig_eq_top SU2Group M su2FundRep β K
  have hi₂_pos : 0 < gramEig SU2Group M su2FundRep β K i₂ := by
    rw [hi₂]
    exact gramTopEig_pos SU2Group su2FundRep hβ.le M K
  obtain ⟨i₃, hi₃⟩ := exists_gramEig_eq_top SU3Group M su3FundRep β K
  have hi₃_pos : 0 < gramEig SU3Group M su3FundRep β K i₃ := by
    rw [hi₃]
    exact gramTopEig_pos SU3Group su3FundRep hβ.le M K
  have hp₂ := gramModeDensity_prob_and_orthogonality SU2Group M su2FundRep hβ.le hi₂_pos
  have hp₃ := gramModeDensity_prob_and_orthogonality SU3Group M su3FundRep hβ.le hi₃_pos
  have hr₂ := (gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg
    SU2Group M su2FundRep (K := K) hβ).2.1 hi₂_pos
  have hr₃ := (gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg
    SU3Group M su3FundRep (K := K) hβ).2.1 hi₃_pos
  have hkl₂ := (gramModeSpatialMean_diff_le_donsker_varadhan
    SU2Group M su2FundRep hβ.le hi₂_pos hi₂_pos 0).2.1
  have hkl₃ := (gramModeSpatialMean_diff_le_donsker_varadhan
    SU3Group M su3FundRep hβ.le hi₃_pos hi₃_pos 0).2.1
  refine ⟨⟨i₂, hi₂, hp₂.2.2.2.1, hr₂, hkl₂⟩, ⟨i₃, hi₃, hp₃.2.2.2.1, hr₃, hkl₃⟩, fun i₀ ↦ ?_⟩
  have hsc0 : ∀ V : Link3D M → SU3Group, spatSliceScore SU3Group su3FundRep β 0 V = 0 := by
    intro V
    unfold spatSliceScore wPolyScore wPolyDerivGSFD
    simp
  have hsp0 : ∀ Γ Δ : SliceMode M 3 0, gramSpatialDeriv SU3Group M su3FundRep β 0 Γ Δ = 0 := by
    intro Γ Δ
    unfold gramSpatialDeriv
    simp [hsc0]
  have hdeg0_mode : ∀ Γ : SliceMode M 3 0, sliceModeDeg Γ = 0 := by
    intro Γ
    unfold sliceModeDeg
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hlt := (Γ e).deg.2
    omega
  have hdeg0 : ∀ Γ Δ : SliceMode M 3 0, gramDegAntiComm SU3Group M su3FundRep β 0 Γ Δ = 0 := by
    intro Γ Δ
    unfold gramDegAntiComm
    simp [hdeg0_mode]
  unfold gramFactoredRayleigh gramFactoredDeriv
  simp [hsp0, hdeg0]

/-- Tilted Gibbs density `exp(η * Φ ω) / ∫ exp(η * Φ z) dμ(z)` with respect to `μ`. -/
def tiltedGibbsDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Φ : Ω → ℝ) (η : ℝ) (ω : Ω) : ℝ :=
  Real.exp (η * Φ ω) / (∫ z, Real.exp (η * Φ z) ∂μ)

/-- **`GSFD4b` (`twoPoint_donsker_varadhan_sharpness_and_bhanotCreutz_coexistence_foil`).**
    1. **Donsker–Varadhan Variational Sharpness:** On any compact probability space `(Ω, μ)`,
      evaluating `densityKL` on `tiltedGibbsDensity μ Φ η` against `q ≡ 1` attains **exact
      equality** in `GSFD2a`!
    2. **Bhanot–Creutz / `SU(N ≥ 5)` First-Order Coexistence Wing Foil (`#74`, `q = 1 / 150`):**
      At eigenvalue ratio `q = 1 / 150` (`λ_1 / λ_0 = (1 / 150)^(1 / L)`), the defect
      `2 * log(1 + q) - log(1 + q^2)` lies **strictly below `1 / 75`**, while a bulk plaquette
      density jump `Δe > 0` across spatial volume `M^3` gives spatial-to-spectral-gap ratio
      `((e₀ + Δe) * M^3 - e₀ * M^3) / (log 150 / L) = (Δe / log 150) * (L * M^3)`, scaling as
      `L * M^3` (`L^4` at `M = L`) unless single-phase spatial concentration holds! -/
theorem twoPoint_donsker_varadhan_sharpness_and_bhanotCreutz_coexistence_foil
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Φ : Ω → ℝ} (hΦ : Continuous Φ) (η : ℝ)
    {e₀ Δe : ℝ} (hΔe : 0 < Δe) {L M_sp : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M_sp) :
    (0 < (∫ ω, Real.exp (η * Φ ω) ∂μ) ∧
      η * (∫ ω, Φ ω * tiltedGibbsDensity μ Φ η ω ∂μ) =
        densityKL μ (tiltedGibbsDensity μ Φ η) (fun _ ↦ 1) +
          Real.log (∫ ω, Real.exp (η * Φ ω) ∂μ)) ∧
    (2 * Real.log (1 + (1 / 150 : ℝ)) - Real.log (1 + (1 / 150 : ℝ) ^ 2) < 1 / 75 ∧
      (((e₀ + Δe) * ((M_sp : ℝ) ^ 3) - e₀ * ((M_sp : ℝ) ^ 3)) /
          (Real.log 150 / (L : ℝ)) =
        (Δe / Real.log 150) * ((L : ℝ) * (M_sp : ℝ) ^ 3) ∧
      0 < (Δe / Real.log 150) * ((L : ℝ) * (M_sp : ℝ) ^ 3))) := by
  have hdv0 := gibbs_nonneg_and_donsker_varadhan_density μ
    continuous_const (fun _ ↦ zero_le_one) (by simp)
    continuous_const (fun _ ↦ zero_lt_one) (by simp) hΦ η
  have hZ_eq : (∫ ω, Real.exp (η * Φ ω) * (1 : ℝ) ∂μ) = ∫ ω, Real.exp (η * Φ ω) ∂μ := by
    simp only [mul_one]
  set Z_η : ℝ := ∫ ω, Real.exp (η * Φ ω) ∂μ
  have hZ_pos : 0 < Z_η := by
    have h0 := hdv0.2.1
    rwa [hZ_eq] at h0
  set p_η : Ω → ℝ := tiltedGibbsDensity μ Φ η
  have hp_int : (∫ ω, p_η ω ∂μ) = 1 := by
    dsimp [p_η, tiltedGibbsDensity, Z_η]
    rw [integral_div, div_self hZ_pos.ne']
  have hkl_eq : densityKL μ p_η (fun _ ↦ 1) =
      η * (∫ ω, Φ ω * p_η ω ∂μ) - Real.log Z_η := by
    unfold densityKL
    have hpt : ∀ ω : Ω,
        p_η ω * Real.log (p_η ω / 1) = η * (Φ ω * p_η ω) - p_η ω * Real.log Z_η := by
      intro ω
      rw [div_one]
      dsimp [p_η, tiltedGibbsDensity, Z_η]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    simp_rw [hpt]
    have hexp_cont : Continuous p_η := by
      dsimp [p_η, tiltedGibbsDensity]
      exact (Real.continuous_exp.comp (continuous_const.mul hΦ)).div_const _
    have hint1 : Integrable (fun ω ↦ η * (Φ ω * p_η ω)) μ :=
      ((hΦ.mul hexp_cont).const_mul η).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω ↦ p_η ω * Real.log Z_η) μ :=
      (hexp_cont.mul_const (Real.log Z_η)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hint1 hint2, integral_const_mul, integral_mul_const, hp_int, one_mul]
  have hsub75 : 2 * Real.log (1 + (1 / 150 : ℝ)) - Real.log (1 + (1 / 150 : ℝ) ^ 2) < 1 / 75 := by
    have h1 : (0 : ℝ) < 1 + (1 / 150 : ℝ) := by norm_num
    have h2 : (0 : ℝ) < 1 + (1 / 150 : ℝ) ^ 2 := by norm_num
    have hrw : 2 * Real.log (1 + (1 / 150 : ℝ)) - Real.log (1 + (1 / 150 : ℝ) ^ 2) =
        Real.log ((1 + (1 / 150 : ℝ)) ^ 2 / (1 + (1 / 150 : ℝ) ^ 2)) := by
      rw [Real.log_div (pow_pos h1 2).ne' h2.ne', Real.log_pow]
      push_cast
      ring
    have hq_pos : (0 : ℝ) < (1 + (1 / 150 : ℝ)) ^ 2 / (1 + (1 / 150 : ℝ) ^ 2) := by norm_num
    have hle := Real.log_le_sub_one_of_pos hq_pos
    rw [hrw]
    linarith [show (1 + (1 / 150 : ℝ)) ^ 2 / (1 + (1 / 150 : ℝ) ^ 2) - 1 < 1 / 75 by norm_num]
  have hlog150 : 0 < Real.log 150 := Real.log_pos (by norm_num)
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMR : (0 : ℝ) < (M_sp : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio :
      ((e₀ + Δe) * ((M_sp : ℝ) ^ 3) - e₀ * ((M_sp : ℝ) ^ 3)) /
          (Real.log 150 / (L : ℝ)) =
        (Δe / Real.log 150) * ((L : ℝ) * (M_sp : ℝ) ^ 3) := by
    field_simp [hlog150.ne', hLR.ne']
    ring
  exact ⟨⟨hZ_pos, by linarith [hkl_eq]⟩, ⟨hsub75, hratio, by positivity⟩⟩

end

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D
