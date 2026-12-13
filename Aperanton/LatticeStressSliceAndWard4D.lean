/-
  Aperanton/LatticeStressSliceAndWard4D.lean — Wave 2 [4B] Unconditional Lattice Stress-Tensor
  Slice-Hamiltonian, Torus-Sum, Divergence Ward, and Single-Link Haar Schwinger–Dyson Identities
  for `plaqStressTensorField` on Any 4D Periodic Torus `N`.

  Serves:
    - `DOCS/III-LATTICE-STRESS-SLICE-AND-WARD-IDENTITY-4D-PREREGISTRATION.md`
      (staked strictly before code at commit `6d63ae5a7c`, Wave 2 `[4B]`).
    - Yang–Mills Record §5.3 `(xiv)` / §8.2 `(xiv)` / §8.14 (line 314):
      shortens the finite-lattice stress-tensor row unconditionally on the lattice with ZERO
      open hypotheses (strict Clay Spec §105 compliance).

  What is proved UNCONDITIONALLY in the Lean 4.35.0 kernel (ZERO open hypotheses):
    SW1 (`timeSliceSitesN`, `layerElectricPlaquettes`, `layerElectricSum`, `sliceMagneticSum`,
         `symLayerAction4D`, `plaqStress00_eq_half_electric_sub_magnetic`,
         `sum_timeSlice_plaqStress00`, `sum_timeSlice_plaqCubeCellField`,
         `hasDerivAt_symLayerAction4D_aniso_eq_stress00_slice`,
         `hasDerivAt_exp_symLayerAction4D_aniso`,
         `sum_symLayerAction4D_eq_anisoWilsonAction4D`,
         `sum_symLayerAction4D_diag_eq_wilsonAction4D`):
      - Pointwise electric–magnetic split `T_{00} = (1/2) ((P_{01}+P_{02}+P_{03}) - (P_{12}+P_{13}+P_{23}))`.
      - Exact time-slice sum `∑_{x ∈ Σ_t} T_{00}(x, U) = (E_layer(t) - (B_slice(t) + B_slice(t+1))/2)/(2 s(1))`
        and isotropic companion `∑_{x ∈ Σ_t} φ_cube(x, U) = (E_layer(t) + (B_slice(t) + B_slice(t+1))/2)/(6 s(1))`.
      - Exact anisotropic derivative of the symmetric Wilson slice transfer weight
        `exp(symLayerAction4D s (β + ξ) (β - ξ) t U)` at `ξ = 0`.
    SW2 (`electricPlaqSum`, `magneticPlaqSum`, `anisoWilsonAction4D`, `anisoWilsonPartition4D`,
         `anisoWilsonExpect4D`, `sum_torus_plaqStress00`, `sum_torus_plaqStressDiag`,
         `hasDerivAt_log_anisoWilsonPartition4D_stress00`,
         `hasDerivAt_anisoWilsonExpect4D_cov_stress00`,
         `hasDerivAt_anisoWilsonExpect4D_cube4_stress00`):
      - Exact torus sums of `T_{00}` and every diagonal `T_{μμ}` in terms of `planeSum` and `plaqSum`.
      - Exact anisotropic partition-function log-derivative and expectation covariance response at `ξ = 0`
        (via dominated differentiation on compact `Link4D N → G`), simplifying on `cube4 L` via
        `ymExpect4D_diag_stress_eq_zero`.
    SW3 (`shiftSite4DBack`, `latFwdDiffStress`, `latSymDiffStress`, `latFwdDivStress`, `latSymDivStress`,
         `sum_latFwdDiffStress_eq_zero`, `sum_latFwdDivStress_eq_zero`,
         `sum_latSymDiffStress_eq_zero`, `sum_latSymDivStress_eq_zero`,
         `ymExpect4D_latFwdDiffStress_mul`, `ymExpect4D_latFwdDivStress_mul`,
         `ymExpect4D_latSymDivStress_mul`, `ymExpect4D_latDivStress_mul_shiftInv_eq_zero`):
      - Exact telescoping conservation `∑_x = 0` of forward & symmetric lattice stress divergences.
      - Exact correlation-shift (translation Ward) identities inside `ymExpect4D` for every continuous
        observable `O`, and exact vanishing against translation-invariant observables.
    SW4 (`linkStaplePlaquettes`, `card_linkStaplePlaquettes`,
         `plaquetteHolonomy4D_linkMul_of_not_mem_staple`, `linkMulDeltaAction`,
         `wilsonBoltzmann4D_linkMul_eq`, `ymExpect4D_linkMul_schwingerDyson`,
         `ymExpect4D_linkMul_schwingerDyson_infinitesimal`):
      - Exact 6-plaquette staple count (`2 ≤ N μ`), cancellation of all non-staple plaquettes under
        `ColdSetStructure4D.linkMul`, finite-step and infinitesimal single-link Haar left-invariance
        Schwinger–Dyson identities for `ymExpect4D`.
    SW5 (`su2AnisoWitnessConfig_eq_linkMul`, `kat_su2Aniso_slice_torus_staple_and_div`):
      - Concrete `SU(2)` non-vacuity KATs for every `L ≥ 2`: `∑_{x ∈ Σ_0} T_{00} = -6 ≠ 0`,
        `∑_{x ∈ Σ_t} T_{00} = 0` (`t ≠ 0`), `∑_x T_{00} = -6 ≠ 0`,
        `∑_{x ∈ Σ_0} φ_cube = L³ - 2`, `linkMulDeltaAction = -24 β`, and pointwise
        `latFwdDiffStress 0 0 0 = 3 / 4 ≠ 0` while `∑_x latFwdDiffStress = 0`.

  Law 51 Candor: All theorems here are unconditional finite-lattice identities on periodic 4D tori.
  This module does NOT prove continuum-limit existence for `plaqStressTensorField`, continuum
  energy-momentum conservation, the quantum trace anomaly, `(UNB)`, `hoffB`, `hrot`, `hUrsell4_lb`,
  or the 4D continuum Yang–Mills mass gap.
  Zero `sorry`, zero custom postulates, zero `native_decide`.
-/
import Aperanton.GaugeCurvatureDualAndStress4D
import Aperanton.CubeFieldStaticResponse4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.ColdSetStructure4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Set Topology MeasureTheory Finset

namespace Aperanton.LatticeStressSliceAndWard4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe Aperanton.WilsonTimeSymmetries4D Aperanton.ClaySpecFieldChecks4D
open Aperanton.ContinuumO4Restoration4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.Klitys Aperanton.CubeFieldStaticResponse4D
open Aperanton.Psychrotes

noncomputable section

set_option quotPrecheck false in
local notation "Pl4" => { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

private abbrev pl01 : Pl4 := ⟨(0, 1), by decide⟩
private abbrev pl02 : Pl4 := ⟨(0, 2), by decide⟩
private abbrev pl03 : Pl4 := ⟨(0, 3), by decide⟩
private abbrev pl12 : Pl4 := ⟨(1, 2), by decide⟩
private abbrev pl13 : Pl4 := ⟨(1, 3), by decide⟩
private abbrev pl23 : Pl4 := ⟨(2, 3), by decide⟩

private def electricPlanes : Finset Pl4 :=
  Finset.univ.filter fun pq : Pl4 ↦ pq.1.1 = 0

private def magneticPlanes : Finset Pl4 :=
  Finset.univ.filter fun pq : Pl4 ↦ pq.1.1 ≠ 0

private lemma electricPlanes_eq : electricPlanes = {pl01, pl02, pl03} := by
  decide

private lemma magneticPlanes_eq : magneticPlanes = {pl12, pl13, pl23} := by
  decide

private lemma card_electricPlanes : electricPlanes.card = 3 := by
  decide

private lemma sum_electricPlanes (f : Pl4 → ℝ) :
    ∑ pq ∈ electricPlanes, f pq = f pl01 + f pl02 + f pl03 := by
  rw [electricPlanes_eq]
  have h12 : pl01 ∉ ({pl02, pl03} : Finset Pl4) := by decide
  have h23 : pl02 ∉ ({pl03} : Finset Pl4) := by decide
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  ring

private lemma sum_magneticPlanes (f : Pl4 → ℝ) :
    ∑ pq ∈ magneticPlanes, f pq = f pl12 + f pl13 + f pl23 := by
  rw [magneticPlanes_eq]
  have h12 : pl12 ∉ ({pl13, pl23} : Finset Pl4) := by decide
  have h23 : pl13 ∉ ({pl23} : Finset Pl4) := by decide
  rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  ring

private lemma sum_pl4_eq_six (f : Pl4 → ℝ) :
    ∑ pq : Pl4, f pq = f pl01 + f pl02 + f pl03 + f pl12 + f pl13 + f pl23 := by
  have hunion : (Finset.univ : Finset Pl4) = electricPlanes ∪ magneticPlanes := by decide
  have hdisj : Disjoint electricPlanes magneticPlanes := by decide
  rw [hunion, Finset.sum_union hdisj, sum_electricPlanes, sum_magneticPlanes]
  ring

/-! ## Section 1 (SW1): Pointwise Electric–Magnetic Splitting & Exact Time-Slice Hamiltonian Identity -/

section SliceAndTorus

variable {G : Type*} [Group G]

/-- Time-slice site set `{x : Site4D N | x 0 = t}` on any periodic 4D torus `N`. -/
def timeSliceSitesN (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) :
    Finset (Site4D N) :=
  Finset.univ.filter fun x : Site4D N ↦ x 0 = t

@[simp] lemma mem_timeSliceSitesN {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {t : ZMod (N 0)} {x : Site4D N} :
    x ∈ timeSliceSitesN N t ↔ x 0 = t := by
  simp [timeSliceSitesN]

/-- On `cube4 L`, `timeSliceSitesN` agrees identically with `GaugeCurvatureDualAndStress4D.timeSliceSites`. -/
theorem timeSliceSitesN_cube4_eq {L : ℕ} [NeZero L] (t : ZMod L) :
    timeSliceSitesN (cube4 L) t = timeSliceSites L t := by
  ext x
  unfold timeSliceSitesN timeSliceSites
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Temporal (electric) plaquettes in transfer layer `[t, t + 1]`: based at time `t`, plane `(0, i)`. -/
def layerElectricPlaquettes (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) :
    Finset (Plaquette4D N) :=
  Finset.univ.filter fun p : Plaquette4D N ↦ p.1 0 = t ∧ p.2.1.1 = 0

/-- Exact cardinality of `layerElectricPlaquettes N t`: `3 * (N 1 * N 2 * N 3)`. -/
theorem card_layerElectricPlaquettes (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) :
    (layerElectricPlaquettes N t).card = 3 * (N 1 * N 2 * N 3) := by
  have hprod : layerElectricPlaquettes N t = timeSliceSitesN N t ×ˢ electricPlanes := by
    ext p
    simp [layerElectricPlaquettes, timeSliceSitesN, electricPlanes]
  have hsites : (timeSliceSitesN N t).card = N 1 * N 2 * N 3 := by
    unfold timeSliceSitesN
    rw [← Fintype.card_subtype, Fintype.card_congr (PlaquetteSliceCumulant4D.sliceSiteEquiv t),
      Fintype.card_pi, Fin.prod_univ_three]
    simp only [ZMod.card]
    rfl
  rw [hprod, Finset.card_product, hsites, card_electricPlanes]
  ring

/-- Temporal (electric) plaquette sum of transfer layer `[t, t + 1]`. -/
def layerElectricSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (t : ZMod (N 0)) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ layerElectricPlaquettes N t, s (plaquetteHolonomy4D U p)

/-- Spatial (magnetic) plaquette sum on time slice `t`, over `PlaquetteSliceCumulant4D.slicePlaquettes N t`. -/
def sliceMagneticSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (t : ZMod (N 0)) (U : Link4D N → G) : ℝ :=
  ∑ p ∈ PlaquetteSliceCumulant4D.slicePlaquettes N t, s (plaquetteHolonomy4D U p)

/-- Osterwalder–Seiler symmetric transfer-layer Wilson action exponent between time slices `t` and `t + 1`:
    `S_sym(β_t, β_s; t, U) = β_t * E_layer(t, U) + (β_s / 2) * (B_slice(t, U) + B_slice(t + 1, U))`. -/
def symLayerAction4D (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β_t β_s : ℝ) (t : ZMod (N 0)) (U : Link4D N → G) : ℝ :=
  β_t * layerElectricSum s t U + (β_s / 2) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)

/-- Total temporal (electric) plaquette sum over the 4D periodic torus `N`. -/
def electricPlaqSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) : ℝ :=
  planeSum s pl01 U + planeSum s pl02 U + planeSum s pl03 U

/-- Total spatial (magnetic) plaquette sum over the 4D periodic torus `N`. -/
def magneticPlaqSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) : ℝ :=
  planeSum s pl12 U + planeSum s pl13 U + planeSum s pl23 U

/-- Anisotropic 4D Wilson lattice action `β_t * E_tot(U) + β_s * B_tot(U)`. -/
def anisoWilsonAction4D (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β_t β_s : ℝ) (U : Link4D N → G) : ℝ :=
  β_t * electricPlaqSum s U + β_s * magneticPlaqSum s U

private lemma layerElectricSum_eq_three {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (t : ZMod (N 0)) (U : Link4D N → G) :
    layerElectricSum s t U =
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl01))) +
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl02))) +
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl03))) := by
  have hprod : layerElectricPlaquettes N t = timeSliceSitesN N t ×ˢ electricPlanes := by
    ext p
    simp [layerElectricPlaquettes, timeSliceSitesN, electricPlanes]
  unfold layerElectricSum
  rw [hprod, Finset.sum_product]
  simp_rw [sum_electricPlanes]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

private lemma sliceMagneticSum_eq_three {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (t : ZMod (N 0)) (U : Link4D N → G) :
    sliceMagneticSum s t U =
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl12))) +
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl13))) +
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, pl23))) := by
  have hprod : PlaquetteSliceCumulant4D.slicePlaquettes N t = timeSliceSitesN N t ×ˢ magneticPlanes := by
    ext p
    simp [PlaquetteSliceCumulant4D.slicePlaquettes, timeSliceSitesN, magneticPlanes]
  unfold sliceMagneticSum
  rw [hprod, Finset.sum_product]
  simp_rw [sum_magneticPlanes]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

private lemma sum_timeSliceSitesN_eq_univ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (f : Site4D N → ℝ) :
    ∑ t : ZMod (N 0), ∑ x ∈ timeSliceSitesN N t, f x = ∑ x : Site4D N, f x := by
  simpa [timeSliceSitesN] using
    (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Site4D N)))
      (t := (Finset.univ : Finset (ZMod (N 0)))) (g := fun x : Site4D N ↦ x 0)
      (fun _ _ ↦ Finset.mem_univ _) f)

/-- `electricPlaqSum + magneticPlaqSum = plaqSum`. -/
theorem electricPlaqSum_add_magneticPlaqSum (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    electricPlaqSum s U + magneticPlaqSum s U = plaqSum s U := by
  unfold plaqSum electricPlaqSum magneticPlaqSum planeSum
  rw [Fintype.sum_prod_type, Finset.sum_comm, sum_pl4_eq_six]
  ring

/-- Summing `layerElectricSum s t U` over all time slices `t` equals `electricPlaqSum s U`. -/
theorem sum_layerElectricSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    ∑ t : ZMod (N 0), layerElectricSum s t U = electricPlaqSum s U := by
  simp_rw [layerElectricSum_eq_three]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_timeSliceSitesN_eq_univ, sum_timeSliceSitesN_eq_univ, sum_timeSliceSitesN_eq_univ]
  rfl

/-- Summing `sliceMagneticSum s t U` over all time slices `t` equals `magneticPlaqSum s U`. -/
theorem sum_sliceMagneticSum (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    ∑ t : ZMod (N 0), sliceMagneticSum s t U = magneticPlaqSum s U := by
  simp_rw [sliceMagneticSum_eq_three]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_timeSliceSitesN_eq_univ, sum_timeSliceSitesN_eq_univ, sum_timeSliceSitesN_eq_univ]
  rfl

/-- Summing `symLayerAction4D` over all time slices equals `anisoWilsonAction4D`. -/
theorem sum_symLayerAction4D_eq_anisoWilsonAction4D (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β_t β_s : ℝ) (U : Link4D N → G) :
    ∑ t : ZMod (N 0), symLayerAction4D s β_t β_s t U = anisoWilsonAction4D s β_t β_s U := by
  unfold symLayerAction4D anisoWilsonAction4D
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_layerElectricSum, sum_sliceMagneticSum]
  have hsh : ∑ t : ZMod (N 0), sliceMagneticSum s (t + 1) U =
      ∑ t : ZMod (N 0), sliceMagneticSum s t U :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 0))) (fun t ↦ sliceMagneticSum s t U)
  rw [hsh, sum_sliceMagneticSum]
  ring

/-- At isotropic couplings `β_t = β_s = β`, summing `symLayerAction4D` over all time slices reproduces `wilsonAction4D`. -/
theorem sum_symLayerAction4D_diag_eq_wilsonAction4D (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (U : Link4D N → G) :
    ∑ t : ZMod (N 0), symLayerAction4D s β β t U = wilsonAction4D s β U := by
  rw [sum_symLayerAction4D_eq_anisoWilsonAction4D]
  unfold anisoWilsonAction4D wilsonAction4D
  have hsum := electricPlaqSum_add_magneticPlaqSum s U
  unfold plaqSum at hsum
  rw [← hsum]
  ring

section StressSliceSums

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **SW1a (Pointwise Electric–Magnetic Splitting of `T_{00}`):**
    On every 4D torus `N`, every site `x`, and every configuration `U`,
    `plaqStressTensorField s 0 0 x U = (1/2) * ((P_{01} + P_{02} + P_{03}) - (P_{12} + P_{13} + P_{23}))`. -/
theorem plaqStress00_eq_half_electric_sub_magnetic (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s 0 0 x U =
      (1 / 2 : ℝ) *
        ((cubePlanePlaqAvg s x U 0 1 + cubePlanePlaqAvg s x U 0 2 + cubePlanePlaqAvg s x U 0 3) -
         (cubePlanePlaqAvg s x U 1 2 + cubePlanePlaqAvg s x U 1 3 + cubePlanePlaqAvg s x U 2 3)) := by
  have hsym := cubePlanePlaqAvg_symm s hs_inv x U
  unfold plaqStressTensorField
  simp only [↓reduceIte, Fin.sum_univ_four, cubePlanePlaqAvg_diag,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
  ring

private lemma cubeShiftSite_eq_add_vec {N : Fin 4 → ℕ} (x : Site4D N) (η : Fin 4 → Bool) :
    cubeShiftSite x η = x + (fun μ : Fin 4 ↦ if η μ then (1 : ZMod (N μ)) else 0) := rfl

private lemma sum_timeSlice_shift {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (t : ZMod (N 0)) (v : Site4D N) (f : Site4D N → ℝ) :
    ∑ x ∈ timeSliceSitesN N t, f (x + v) = ∑ y ∈ timeSliceSitesN N (t + v 0), f y := by
  refine Finset.sum_nbij' (fun x ↦ x + v) (fun y ↦ y - v) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rw [mem_timeSliceSitesN] at hx ⊢
    simp [hx]
  · intro y hy
    rw [mem_timeSliceSitesN] at hy ⊢
    simp [hy]
  · intro x _
    simp
  · intro y _
    simp

private lemma sum_timeSlice_cubePlanePlaqAvg_electric (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) (U : Link4D N → G)
    {b : Fin 4} (h0b : 0 < b) :
    ∑ x ∈ timeSliceSitesN N t, cubePlanePlaqAvg s x U 0 b =
      (∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, ⟨(0, b), h0b⟩))) / s 1 := by
  simp_rw [cubePlanePlaqAvg_eq_four_faces s hs_conj _ U h0b]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hface : ∀ f : { η : Fin 4 → Bool // η 0 = false ∧ η b = false },
      ∑ x ∈ timeSliceSitesN N t,
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(0, b), h0b⟩)) =
      ∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, ⟨(0, b), h0b⟩)) := by
    intro f
    let v : Site4D N := fun μ ↦ if f.1 μ then 1 else 0
    have hv0 : v 0 = 0 := by simp [v, f.2.1]
    have hrew : ∀ x : Site4D N, cubeShiftSite x f.1 = x + v := fun x ↦ cubeShiftSite_eq_add_vec x f.1
    simp_rw [hrew]
    rw [sum_timeSlice_shift t v (fun y ↦ s (plaquetteHolonomy4D U (y, ⟨(0, b), h0b⟩))), hv0, add_zero]
  have hcard : Fintype.card { η : Fin 4 → Bool // η 0 = false ∧ η b = false } = 4 := by
    fin_cases b <;> first | exact (lt_irrefl 0 h0b).elim | decide
  simp_rw [hface, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)

private lemma sum_timeSlice_cubePlanePlaqAvg_magnetic (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) (U : Link4D N → G)
    {a b : Fin 4} (ha : a ≠ 0) (hab : a < b) :
    ∑ x ∈ timeSliceSitesN N t, cubePlanePlaqAvg s x U a b =
      ((∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩))) +
       (∑ x ∈ timeSliceSitesN N (t + 1), s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩)))) /
        (2 * s 1) := by
  simp_rw [cubePlanePlaqAvg_eq_four_faces s hs_conj _ U hab]
  rw [← Finset.sum_div, Finset.sum_comm]
  set S0 : ℝ := ∑ x ∈ timeSliceSitesN N t, s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩))
  set S1 : ℝ := ∑ x ∈ timeSliceSitesN N (t + 1), s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩))
  have hface : ∀ f : { η : Fin 4 → Bool // η a = false ∧ η b = false },
      ∑ x ∈ timeSliceSitesN N t,
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(a, b), hab⟩)) =
      if f.1 0 then S1 else S0 := by
    intro f
    let v : Site4D N := fun μ ↦ if f.1 μ then 1 else 0
    have hrew : ∀ x : Site4D N, cubeShiftSite x f.1 = x + v := fun x ↦ cubeShiftSite_eq_add_vec x f.1
    simp_rw [hrew]
    rw [sum_timeSlice_shift t v (fun y ↦ s (plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩)))]
    cases h0 : f.1 0
    · have hv0 : v 0 = 0 := by simp [v, h0]
      simp [hv0, S0]
    · have hv0 : v 0 = 1 := by simp [v, h0]
      simp [hv0, S1]
  simp_rw [hface]
  let F := { η : Fin 4 → Bool // η a = false ∧ η b = false }
  have hcard_t : (Finset.univ.filter fun f : F ↦ f.1 0 = true).card = 2 := by
    fin_cases a <;> fin_cases b <;> first | exact (ha rfl).elim | exact absurd hab (by decide) | decide
  have hcard_f : (Finset.univ.filter fun f : F ↦ f.1 0 = false).card = 2 := by
    fin_cases a <;> fin_cases b <;> first | exact (ha rfl).elim | exact absurd hab (by decide) | decide
  have hsplit : (∑ f : F, if f.1 0 then S1 else S0) = 2 * (S0 + S1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset F))
      (p := fun f : F ↦ f.1 0 = true)]
    have h1 : (∑ f ∈ Finset.univ.filter (fun f : F ↦ f.1 0 = true), if f.1 0 then S1 else S0) =
        2 * S1 := by
      have hc : ∀ f ∈ Finset.univ.filter (fun f : F ↦ f.1 0 = true),
          (if f.1 0 then S1 else S0) = S1 := by
        intro f hf
        rw [Finset.mem_filter] at hf
        simp [hf.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_t, nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : (∑ f ∈ Finset.univ.filter (fun f : F ↦ ¬ f.1 0 = true), if f.1 0 then S1 else S0) =
        2 * S0 := by
      have hf_eq : Finset.univ.filter (fun f : F ↦ ¬ f.1 0 = true) =
          Finset.univ.filter (fun f : F ↦ f.1 0 = false) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hf_eq]
      have hc : ∀ f ∈ Finset.univ.filter (fun f : F ↦ f.1 0 = false),
          (if f.1 0 then S1 else S0) = S0 := by
        intro f hf
        rw [Finset.mem_filter] at hf
        simp [hf.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_f, nsmul_eq_mul, Nat.cast_ofNat]
    rw [h1, h2]
    ring
  rw [hsplit]
  have h4 : (4 : ℝ) * s 1 = 2 * (2 * s 1) := by ring
  rw [h4]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- **SW1b (EXACT TIME-SLICE HAMILTONIAN IDENTITY FOR `plaqStressTensorField` — YM Record §8.14):**
    On EVERY periodic 4D torus `N`, for every class function `s`, every time slice `t`, and every
    gauge configuration `U`:
    `∑_{x ∈ Σ_t} T_{00}(x, U) = (E_layer(t, U) - (1/2) * (B_slice(t, U) + B_slice(t + 1, U))) / (2 * s 1)`. -/
theorem sum_timeSlice_plaqStress00 (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) (U : Link4D N → G) :
    ∑ x ∈ timeSliceSitesN N t, plaqStressTensorField s 0 0 x U =
      (layerElectricSum s t U -
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)) / (2 * s 1) := by
  simp_rw [plaqStress00_eq_half_electric_sub_magnetic s hs_inv]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 1),
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 2),
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 3),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (1 : Fin 4) < 2),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (1 : Fin 4) < 3),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (2 : Fin 4) < 3),
    layerElectricSum_eq_three, sliceMagneticSum_eq_three, sliceMagneticSum_eq_three]
  ring

/-- **SW1c (Exact Isotropic Companion on a Time Slice):**
    `∑_{x ∈ Σ_t} plaqCubeCellField s x U = (E_layer(t, U) + (1/2) * (B_slice(t, U) + B_slice(t + 1, U))) / (6 * s 1)`. -/
theorem sum_timeSlice_plaqCubeCellField (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0)) (U : Link4D N → G) :
    ∑ x ∈ timeSliceSitesN N t, plaqCubeCellField s x U =
      (layerElectricSum s t U +
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)) / (6 * s 1) := by
  have hpt : ∀ x : Site4D N,
      plaqCubeCellField s x U =
        (1 / 6 : ℝ) *
          ((cubePlanePlaqAvg s x U 0 1 + cubePlanePlaqAvg s x U 0 2 + cubePlanePlaqAvg s x U 0 3) +
           (cubePlanePlaqAvg s x U 1 2 + cubePlanePlaqAvg s x U 1 3 + cubePlanePlaqAvg s x U 2 3)) := by
    intro x
    have h12 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv x U
    have hsym := cubePlanePlaqAvg_symm s hs_inv x U
    simp only [Fin.sum_univ_four, cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2] at h12
    linarith
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 1),
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 2),
    sum_timeSlice_cubePlanePlaqAvg_electric s hs_conj t U (by decide : (0 : Fin 4) < 3),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (1 : Fin 4) < 2),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (1 : Fin 4) < 3),
    sum_timeSlice_cubePlanePlaqAvg_magnetic s hs_conj t U (by decide) (by decide : (2 : Fin 4) < 3),
    layerElectricSum_eq_three, sliceMagneticSum_eq_three, sliceMagneticSum_eq_three]
  ring

/-- **SW1d (Exact Anisotropic Derivative of the Symmetric Slice Transfer Action):**
    Differentiating `symLayerAction4D s (β + ξ) (β - ξ) t U` in the anisotropy parameter `ξ` at `ξ = 0`
    recovers `2 * s 1 * ∑_{x ∈ Σ_t} T_{00}(x, U)` identically. -/
theorem hasDerivAt_symLayerAction4D_aniso_eq_stress00_slice (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (t : ZMod (N 0)) (U : Link4D N → G) :
    HasDerivAt (fun ξ : ℝ ↦ symLayerAction4D s (β + ξ) (β - ξ) t U)
      (2 * s 1 * ∑ x ∈ timeSliceSitesN N t, plaqStressTensorField s 0 0 x U) 0 := by
  have hlin : (fun ξ : ℝ ↦ symLayerAction4D s (β + ξ) (β - ξ) t U) =
      fun ξ : ℝ ↦ symLayerAction4D s β β t U +
        ξ * (layerElectricSum s t U -
          (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)) := by
    funext ξ
    unfold symLayerAction4D
    ring
  rw [hlin, sum_timeSlice_plaqStress00 s hs_conj hs_inv t U]
  have hslope : 2 * s 1 *
      ((layerElectricSum s t U -
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)) / (2 * s 1)) =
      layerElectricSum s t U -
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U) := by
    field_simp [hs1]
  rw [hslope]
  have hd : HasDerivAt (fun ξ : ℝ ↦ symLayerAction4D s β β t U +
      ξ * (layerElectricSum s t U -
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U)))
      (0 + 1 * (layerElectricSum s t U -
        (1 / 2 : ℝ) * (sliceMagneticSum s t U + sliceMagneticSum s (t + 1) U))) 0 :=
    (hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _)
  simpa only [zero_add, one_mul] using hd

/-- **SW1e (Exact Anisotropic Derivative of the Symmetric Wilson Slice Transfer Boltzmann Weight):**
    At `ξ = 0`, `d/dξ exp(symLayerAction4D s (β + ξ) (β - ξ) t U) = 2 s(1) (∑_{x ∈ Σ_t} T_{00}(x, U)) exp(S_sym(β, β; t, U))`. -/
theorem hasDerivAt_exp_symLayerAction4D_aniso (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (t : ZMod (N 0)) (U : Link4D N → G) :
    HasDerivAt (fun ξ : ℝ ↦ Real.exp (symLayerAction4D s (β + ξ) (β - ξ) t U))
      (2 * s 1 * (∑ x ∈ timeSliceSitesN N t, plaqStressTensorField s 0 0 x U) *
        Real.exp (symLayerAction4D s β β t U)) 0 := by
  have h := (hasDerivAt_symLayerAction4D_aniso_eq_stress00_slice s hs_conj hs_inv hs1 β t U).exp
  have h0 : symLayerAction4D s (β + 0) (β - 0) t U = symLayerAction4D s β β t U := by
    simp [symLayerAction4D]
  rw [h0, mul_comm] at h
  exact h

/-! ## Section 2 (SW2): Exact Torus Sums vs. `planeSum`/`plaqSum` & Anisotropic Partition-Function Response -/

private lemma sum_torus_cubePlanePlaqAvg (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) {a b : Fin 4} (hab : a < b) :
    ∑ x : Site4D N, cubePlanePlaqAvg s x U a b =
      planeSum s ⟨(a, b), hab⟩ U / s 1 := by
  simp_rw [cubePlanePlaqAvg_eq_four_faces s hs_conj _ U hab]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hface : ∀ f : { η : Fin 4 → Bool // η a = false ∧ η b = false },
      ∑ x : Site4D N, s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(a, b), hab⟩)) =
        planeSum s ⟨(a, b), hab⟩ U := by
    intro f
    let v : Site4D N := fun μ ↦ if f.1 μ then 1 else 0
    have hrew : ∀ x : Site4D N, cubeShiftSite x f.1 = (Equiv.addRight v) x := fun x ↦
      cubeShiftSite_eq_add_vec x f.1
    simp_rw [hrew]
    exact Equiv.sum_comp (Equiv.addRight v)
      (fun w : Site4D N ↦ s (plaquetteHolonomy4D U (w, ⟨(a, b), hab⟩)))
  have hcard : Fintype.card { η : Fin 4 → Bool // η a = false ∧ η b = false } = 4 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  simp_rw [hface, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)

/-- **SW2a (Exact Torus Sum of `T_{00}` vs. Electric & Magnetic Plane Sums):**
    `∑_{x : Site4D N} T_{00}(x, U) = (electricPlaqSum s U - magneticPlaqSum s U) / (2 * s 1)`. -/
theorem sum_torus_plaqStress00 (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    ∑ x : Site4D N, plaqStressTensorField s 0 0 x U =
      (electricPlaqSum s U - magneticPlaqSum s U) / (2 * s 1) := by
  rw [← sum_timeSliceSitesN_eq_univ]
  simp_rw [sum_timeSlice_plaqStress00 s hs_conj hs_inv]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_layerElectricSum, sum_sliceMagneticSum]
  have hsh : ∑ t : ZMod (N 0), sliceMagneticSum s (t + 1) U =
      ∑ t : ZMod (N 0), sliceMagneticSum s t U :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 0))) (fun t ↦ sliceMagneticSum s t U)
  rw [hsh, sum_sliceMagneticSum]
  ring

/-- **SW2b (Exact Torus Sum of Every Diagonal Component `T_{μμ}` vs. `planeSum` and `plaqSum`):**
    For every axis `μ : Fin 4`,
    `∑_x T_{μμ}(x, U) = ((∑_{pq ∋ μ} planeSum s pq U) - (1/2) * plaqSum s U) / s 1`. -/
theorem sum_torus_plaqStressDiag (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (μ : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, plaqStressTensorField s μ μ x U =
      ((∑ pq ∈ Finset.univ.filter (fun pq : Pl4 ↦ pq.1.1 = μ ∨ pq.1.2 = μ), planeSum s pq U) -
        (1 / 2 : ℝ) * plaqSum s U) / s 1 := by
  have h01 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (0 : Fin 4) < 1)
  have h02 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (0 : Fin 4) < 2)
  have h03 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (0 : Fin 4) < 3)
  have h12 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (1 : Fin 4) < 2)
  have h13 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (1 : Fin 4) < 3)
  have h23 := sum_torus_cubePlanePlaqAvg s hs_conj U (by decide : (2 : Fin 4) < 3)
  have hplaq : plaqSum s U = planeSum s pl01 U + planeSum s pl02 U + planeSum s pl03 U +
      planeSum s pl12 U + planeSum s pl13 U + planeSum s pl23 U := by
    rw [← electricPlaqSum_add_magneticPlaqSum s U]
    unfold electricPlaqSum magneticPlaqSum
    ring
  have hsym : ∀ x : Site4D N, ∀ a b : Fin 4,
      cubePlanePlaqAvg s x U a b = cubePlanePlaqAvg s x U b a :=
    fun x a b ↦ cubePlanePlaqAvg_symm s hs_inv x U a b
  have hfilt0 : Finset.univ.filter (fun pq : Pl4 ↦ pq.1.1 = 0 ∨ pq.1.2 = 0) =
      {pl01, pl02, pl03} := by decide
  have hfilt1 : Finset.univ.filter (fun pq : Pl4 ↦ pq.1.1 = 1 ∨ pq.1.2 = 1) =
      {pl01, pl12, pl13} := by decide
  have hfilt2 : Finset.univ.filter (fun pq : Pl4 ↦ pq.1.1 = 2 ∨ pq.1.2 = 2) =
      {pl02, pl12, pl23} := by decide
  have hfilt3 : Finset.univ.filter (fun pq : Pl4 ↦ pq.1.1 = 3 ∨ pq.1.2 = 3) =
      {pl03, pl13, pl23} := by decide
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  rcases hμ with rfl | rfl | rfl | rfl
  · have hpt : ∀ x : Site4D N, plaqStressTensorField s 0 0 x U =
        (1 / 2 : ℝ) * ((cubePlanePlaqAvg s x U 0 1 + cubePlanePlaqAvg s x U 0 2 +
          cubePlanePlaqAvg s x U 0 3) - (cubePlanePlaqAvg s x U 1 2 +
          cubePlanePlaqAvg s x U 1 3 + cubePlanePlaqAvg s x U 2 3)) :=
      fun x ↦ plaqStress00_eq_half_electric_sub_magnetic s hs_inv x U
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h01, h02, h03, h12, h13, h23, hfilt0, hplaq]
    have ha : pl01 ∉ ({pl02, pl03} : Finset Pl4) := by decide
    have hb : pl02 ∉ ({pl03} : Finset Pl4) := by decide
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((planeSum s pl01 U / s 1 + planeSum s pl02 U / s 1 +
        planeSum s pl03 U / s 1) - (planeSum s pl12 U / s 1 + planeSum s pl13 U / s 1 +
        planeSum s pl23 U / s 1)) = _
    ring
  · have hpt : ∀ x : Site4D N, plaqStressTensorField s 1 1 x U =
        (1 / 2 : ℝ) * ((cubePlanePlaqAvg s x U 0 1 + cubePlanePlaqAvg s x U 1 2 +
          cubePlanePlaqAvg s x U 1 3) - (cubePlanePlaqAvg s x U 0 2 +
          cubePlanePlaqAvg s x U 0 3 + cubePlanePlaqAvg s x U 2 3)) := by
      intro x
      unfold plaqStressTensorField
      simp only [↓reduceIte, Fin.sum_univ_four, cubePlanePlaqAvg_diag,
        hsym x 1 0, hsym x 2 0, hsym x 3 0, hsym x 2 1, hsym x 3 1, hsym x 3 2]
      ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h01, h02, h03, h12, h13, h23, hfilt1, hplaq]
    have ha : pl01 ∉ ({pl12, pl13} : Finset Pl4) := by decide
    have hb : pl12 ∉ ({pl13} : Finset Pl4) := by decide
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((planeSum s pl01 U / s 1 + planeSum s pl12 U / s 1 +
        planeSum s pl13 U / s 1) - (planeSum s pl02 U / s 1 + planeSum s pl03 U / s 1 +
        planeSum s pl23 U / s 1)) = _
    ring
  · have hpt : ∀ x : Site4D N, plaqStressTensorField s 2 2 x U =
        (1 / 2 : ℝ) * ((cubePlanePlaqAvg s x U 0 2 + cubePlanePlaqAvg s x U 1 2 +
          cubePlanePlaqAvg s x U 2 3) - (cubePlanePlaqAvg s x U 0 1 +
          cubePlanePlaqAvg s x U 0 3 + cubePlanePlaqAvg s x U 1 3)) := by
      intro x
      unfold plaqStressTensorField
      simp only [↓reduceIte, Fin.sum_univ_four, cubePlanePlaqAvg_diag,
        hsym x 1 0, hsym x 2 0, hsym x 3 0, hsym x 2 1, hsym x 3 1, hsym x 3 2]
      ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h01, h02, h03, h12, h13, h23, hfilt2, hplaq]
    have ha : pl02 ∉ ({pl12, pl23} : Finset Pl4) := by decide
    have hb : pl12 ∉ ({pl23} : Finset Pl4) := by decide
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((planeSum s pl02 U / s 1 + planeSum s pl12 U / s 1 +
        planeSum s pl23 U / s 1) - (planeSum s pl01 U / s 1 + planeSum s pl03 U / s 1 +
        planeSum s pl13 U / s 1)) = _
    ring
  · have hpt : ∀ x : Site4D N, plaqStressTensorField s 3 3 x U =
        (1 / 2 : ℝ) * ((cubePlanePlaqAvg s x U 0 3 + cubePlanePlaqAvg s x U 1 3 +
          cubePlanePlaqAvg s x U 2 3) - (cubePlanePlaqAvg s x U 0 1 +
          cubePlanePlaqAvg s x U 0 2 + cubePlanePlaqAvg s x U 1 2)) := by
      intro x
      unfold plaqStressTensorField
      simp only [↓reduceIte, Fin.sum_univ_four, cubePlanePlaqAvg_diag,
        hsym x 1 0, hsym x 2 0, hsym x 3 0, hsym x 2 1, hsym x 3 1, hsym x 3 2]
      ring
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, h01, h02, h03, h12, h13, h23, hfilt3, hplaq]
    have ha : pl03 ∉ ({pl13, pl23} : Finset Pl4) := by decide
    have hb : pl13 ∉ ({pl23} : Finset Pl4) := by decide
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
    change (1 / 2 : ℝ) * ((planeSum s pl03 U / s 1 + planeSum s pl13 U / s 1 +
        planeSum s pl23 U / s 1) - (planeSum s pl01 U / s 1 + planeSum s pl02 U / s 1 +
        planeSum s pl12 U / s 1)) = _
    ring

end StressSliceSums

end SliceAndTorus

section AnisoExpect

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Anisotropic 4D Wilson partition function `Z(β_t, β_s) = ∫ exp(β_t E_tot + β_s B_tot) dμ_Haar`. -/
def anisoWilsonPartition4D (s : G → ℝ) (β_t β_s : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, Real.exp (anisoWilsonAction4D s β_t β_s U) ∂(linkHaar4D G N)

/-- Anisotropic 4D Wilson normalized expectation `⟨O⟩_{β_t, β_s}`. -/
def anisoWilsonExpect4D (s : G → ℝ) (β_t β_s : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (O : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, Real.exp (anisoWilsonAction4D s β_t β_s U) * O U ∂(linkHaar4D G N)) /
    anisoWilsonPartition4D G s β_t β_s N

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma anisoWilsonAction4D_diag (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (U : Link4D N → G) :
    anisoWilsonAction4D s β β U = wilsonAction4D s β U := by
  unfold anisoWilsonAction4D wilsonAction4D
  have h := electricPlaqSum_add_magneticPlaqSum s U
  unfold plaqSum at h
  rw [← h]
  ring

omit [T2Space G] [SecondCountableTopology G] in
private lemma anisoWilsonPartition4D_diag (s : G → ℝ) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    anisoWilsonPartition4D G s β β N = wilsonPartition4D G s β N := by
  unfold anisoWilsonPartition4D wilsonPartition4D wilsonBoltzmann4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [anisoWilsonAction4D_diag G]

private lemma continuous_electricPlaqSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (fun U : Link4D N → G ↦ electricPlaqSum s U) :=
  ((continuous_planeSum hs pl01).add (continuous_planeSum hs pl02)).add (continuous_planeSum hs pl03)

private lemma continuous_magneticPlaqSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (fun U : Link4D N → G ↦ magneticPlaqSum s U) :=
  ((continuous_planeSum hs pl12).add (continuous_planeSum hs pl13)).add (continuous_planeSum hs pl23)

private lemma continuous_anisoWilsonAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β_t β_s : ℝ) :
    Continuous (fun U : Link4D N → G ↦ anisoWilsonAction4D s β_t β_s U) :=
  (continuous_const.mul (continuous_electricPlaqSum G hs)).add
    (continuous_const.mul (continuous_magneticPlaqSum G hs))

private lemma exists_abs_bound_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {f : X → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨|f x₀|, abs_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩

private lemma hasDerivAt_aniso_boltzmann_mul_integral {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    HasDerivAt
      (fun ξ : ℝ ↦ ∫ U : Link4D N → G,
        Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) * O U ∂(linkHaar4D G N))
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * ((electricPlaqSum s U - magneticPlaqSum s U) * O U)
          ∂(linkHaar4D G N)) 0 := by
  obtain ⟨CE, hCE0, hCE⟩ := exists_abs_bound_of_compact (continuous_electricPlaqSum G (N := N) hs)
  obtain ⟨CB, hCB0, hCB⟩ := exists_abs_bound_of_compact (continuous_magneticPlaqSum G (N := N) hs)
  obtain ⟨CO, _hCO0, hCO⟩ := exists_abs_bound_of_compact hO
  set Amax : ℝ := (|β| + 1) * (CE + CB)
  set K : ℝ := Real.exp Amax * (CE + CB) * CO
  have hF_meas : ∀ ξ : ℝ, AEStronglyMeasurable
      (fun U : Link4D N → G ↦ Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) * O U)
      (linkHaar4D G N) := fun ξ ↦
    ((Real.continuous_exp.comp (continuous_anisoWilsonAction4D G hs (β + ξ) (β - ξ))).mul hO).aestronglyMeasurable
  have hF0_int : Integrable
      (fun U : Link4D N → G ↦ Real.exp (anisoWilsonAction4D s (β + 0) (β - 0) U) * O U)
      (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      ((Real.continuous_exp.comp (continuous_anisoWilsonAction4D G hs (β + 0) (β - 0))).mul hO)
  have hF'_meas : AEStronglyMeasurable
      (fun U : Link4D N → G ↦
        Real.exp (anisoWilsonAction4D s (β + 0) (β - 0) U) *
          (electricPlaqSum s U - magneticPlaqSum s U) * O U)
      (linkHaar4D G N) :=
    (((Real.continuous_exp.comp (continuous_anisoWilsonAction4D G hs (β + 0) (β - 0))).mul
      ((continuous_electricPlaqSum G hs).sub (continuous_magneticPlaqSum G hs))).mul hO).aestronglyMeasurable
  have hbound : ∀ (U : Link4D N → G) (ξ : ℝ), ξ ∈ Metric.ball (0 : ℝ) 1 →
      ‖Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) *
          (electricPlaqSum s U - magneticPlaqSum s U) * O U‖ ≤ K := by
    intro U ξ hξ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hξ
    have hbp : |β + ξ| ≤ |β| + 1 := (abs_add_le β ξ).trans (by linarith)
    have hbm : |β - ξ| ≤ |β| + 1 := by
      rw [sub_eq_add_neg]
      exact (abs_add_le β (-ξ)).trans (by rw [abs_neg]; linarith)
    have hact_le : anisoWilsonAction4D s (β + ξ) (β - ξ) U ≤ Amax := by
      unfold anisoWilsonAction4D
      have h1 : (β + ξ) * electricPlaqSum s U ≤ (|β| + 1) * CE :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hbp (hCE U) (abs_nonneg _) (by positivity))
      have h2 : (β - ξ) * magneticPlaqSum s U ≤ (|β| + 1) * CB :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hbm (hCB U) (abs_nonneg _) (by positivity))
      dsimp only [Amax]
      linarith
    have hdiff_le : |electricPlaqSum s U - magneticPlaqSum s U| ≤ CE + CB := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hCE U) (hCB U))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) ≤ Real.exp Amax :=
      Real.exp_le_exp.mpr hact_le
    have h12 : Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) *
        |electricPlaqSum s U - magneticPlaqSum s U| ≤ Real.exp Amax * (CE + CB) :=
      mul_le_mul hexp_le hdiff_le (abs_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul h12 (hCO U) (abs_nonneg _) (by positivity)
  have hpt_deriv : ∀ (U : Link4D N → G) (ξ : ℝ),
      HasDerivAt (fun τ : ℝ ↦ Real.exp (anisoWilsonAction4D s (β + τ) (β - τ) U) * O U)
        (Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) *
          (electricPlaqSum s U - magneticPlaqSum s U) * O U) ξ := by
    intro U ξ
    have hlin : HasDerivAt (fun τ : ℝ ↦ anisoWilsonAction4D s (β + τ) (β - τ) U)
        (electricPlaqSum s U - magneticPlaqSum s U) ξ := by
      have heq : (fun τ : ℝ ↦ anisoWilsonAction4D s (β + τ) (β - τ) U) =
          fun τ : ℝ ↦ wilsonAction4D s β U + τ * (electricPlaqSum s U - magneticPlaqSum s U) := by
        funext τ
        rw [← anisoWilsonAction4D_diag G s β U]
        unfold anisoWilsonAction4D
        ring
      rw [heq]
      have hd := (hasDerivAt_const ξ (wilsonAction4D s β U)).fun_add
        ((hasDerivAt_id' ξ).mul_const (electricPlaqSum s U - magneticPlaqSum s U))
      simpa only [zero_add, one_mul] using hd
    exact (hlin.exp).mul_const (O U)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (ξ : ℝ) (U : Link4D N → G) ↦ Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) * O U)
    (F' := fun (ξ : ℝ) (U : Link4D N → G) ↦
      Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) *
        (electricPlaqSum s U - magneticPlaqSum s U) * O U)
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun _ ↦ K)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF_meas)
    hF0_int
    hF'_meas
    (Filter.Eventually.of_forall hbound)
    (integrable_const K)
    (Filter.Eventually.of_forall fun U ξ _ ↦ hpt_deriv U ξ)).2
  have heq_rhs : (∫ U : Link4D N → G,
      Real.exp (anisoWilsonAction4D s (β + 0) (β - 0) U) *
        (electricPlaqSum s U - magneticPlaqSum s U) * O U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * ((electricPlaqSum s U - magneticPlaqSum s U) * O U)
          ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [add_zero, sub_zero, anisoWilsonAction4D_diag G]
    unfold wilsonBoltzmann4D
    ring
  rw [heq_rhs] at hmain
  exact hmain

/-- **SW2c (Exact Anisotropic Log-Partition Derivative Equals `2 s(1) ⟨∑_x T_{00}(x)⟩`):**
    On EVERY periodic 4D torus `N` (including anisotropic finite-temperature tori `N 0 ≠ N 1`),
    `d/dξ|_{ξ=0} log Z(β + ξ, β - ξ) = 2 * s 1 * ymExpect4D G s β N (fun U ↦ ∑_x T_{00}(x, U))`. -/
theorem hasDerivAt_log_anisoWilsonPartition4D_stress00 {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    HasDerivAt (fun ξ : ℝ ↦ Real.log (anisoWilsonPartition4D G s (β + ξ) (β - ξ) N))
      (2 * s 1 * ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U)) 0 := by
  have hZ := hasDerivAt_aniso_boltzmann_mul_integral G (N := N) hs β (O := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [mul_one] at hZ
  have hZ_eq : (fun ξ : ℝ ↦ ∫ U : Link4D N → G,
      Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) ∂(linkHaar4D G N)) =
      fun ξ : ℝ ↦ anisoWilsonPartition4D G s (β + ξ) (β - ξ) N := rfl
  rw [hZ_eq] at hZ
  have hZ0_pos : 0 < anisoWilsonPartition4D G s (β + 0) (β - 0) N := by
    rw [add_zero, sub_zero, anisoWilsonPartition4D_diag]
    exact wilsonPartition4D_pos G hs β N
  have hlog := hZ.log hZ0_pos.ne'
  have hderiv_eq : (∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (electricPlaqSum s U - magneticPlaqSum s U) ∂(linkHaar4D G N)) /
      anisoWilsonPartition4D G s (β + 0) (β - 0) N =
      2 * s 1 * ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) := by
    rw [add_zero, sub_zero, anisoWilsonPartition4D_diag]
    have hsum_eq : (fun U : Link4D N → G ↦ electricPlaqSum s U - magneticPlaqSum s U) =
        fun U ↦ (2 * s 1) * ∑ x : Site4D N, plaqStressTensorField s 0 0 x U := by
      funext U
      rw [sum_torus_plaqStress00 s hs_conj hs_inv U]
      field_simp [hs1]
    change ymExpect4D G s β N (fun U ↦ electricPlaqSum s U - magneticPlaqSum s U) = _
    rw [hsum_eq, ymExpect4D_const_mul]
  rw [hderiv_eq] at hlog
  exact hlog

/-- **SW2d (Exact Anisotropic Expectation Response Equals `2 s(1) Cov(∑_x T_{00}(x), O)`):**
    For every continuous observable `O`, differentiating `⟨O⟩_{β+ξ, β-ξ}` at `ξ = 0` yields
    `2 * s 1 * Cov_{β,N}(∑_x T_{00}(x), O)`. -/
theorem hasDerivAt_anisoWilsonExpect4D_cov_stress00 {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hs1 : s 1 ≠ 0) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    HasDerivAt (fun ξ : ℝ ↦ anisoWilsonExpect4D G s (β + ξ) (β - ξ) N O)
      (2 * s 1 *
        (ymExpect4D G s β N (fun U ↦ (∑ x : Site4D N, plaqStressTensorField s 0 0 x U) * O U) -
         ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) *
           ymExpect4D G s β N O)) 0 := by
  have hnum := hasDerivAt_aniso_boltzmann_mul_integral G (N := N) hs β hO
  have hden := hasDerivAt_aniso_boltzmann_mul_integral G (N := N) hs β (O := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [mul_one] at hden
  have hZ0_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hden0 : (∫ U : Link4D N → G,
      Real.exp (anisoWilsonAction4D s (β + 0) (β - 0) U) ∂(linkHaar4D G N)) =
      wilsonPartition4D G s β N := by
    rw [add_zero, sub_zero]
    exact anisoWilsonPartition4D_diag G s β N
  have hnum0 : (∫ U : Link4D N → G,
      Real.exp (anisoWilsonAction4D s (β + 0) (β - 0) U) * O U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * O U ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [add_zero, sub_zero, anisoWilsonAction4D_diag G]
    rfl
  have hq := hnum.fun_div hden (by rw [hden0]; exact hZ0_pos.ne')
  have hq_eq : (fun ξ : ℝ ↦
      (∫ U : Link4D N → G, Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) * O U ∂(linkHaar4D G N)) /
      (∫ U : Link4D N → G, Real.exp (anisoWilsonAction4D s (β + ξ) (β - ξ) U) ∂(linkHaar4D G N))) =
      fun ξ : ℝ ↦ anisoWilsonExpect4D G s (β + ξ) (β - ξ) N O := rfl
  rw [hq_eq, hden0, hnum0] at hq
  have hT_eq : ∀ U : Link4D N → G,
      electricPlaqSum s U - magneticPlaqSum s U =
        (2 * s 1) * ∑ x : Site4D N, plaqStressTensorField s 0 0 x U := fun U ↦ by
    rw [sum_torus_plaqStress00 s hs_conj hs_inv U]
    field_simp [hs1]
  have hrew_num : (∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * ((electricPlaqSum s U - magneticPlaqSum s U) * O U) ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N =
      2 * s 1 * ymExpect4D G s β N
        (fun U ↦ (∑ x : Site4D N, plaqStressTensorField s 0 0 x U) * O U) := by
    change ymExpect4D G s β N (fun U ↦ (electricPlaqSum s U - magneticPlaqSum s U) * O U) = _
    have hfun : (fun U : Link4D N → G ↦ (electricPlaqSum s U - magneticPlaqSum s U) * O U) =
        fun U ↦ (2 * s 1) * ((∑ x : Site4D N, plaqStressTensorField s 0 0 x U) * O U) := by
      funext U
      rw [hT_eq U, mul_assoc]
    rw [hfun, ymExpect4D_const_mul]
  have hrew_den : (∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (electricPlaqSum s U - magneticPlaqSum s U) ∂(linkHaar4D G N)) /
      wilsonPartition4D G s β N =
      2 * s 1 * ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) := by
    change ymExpect4D G s β N (fun U ↦ electricPlaqSum s U - magneticPlaqSum s U) = _
    have hfun : (fun U : Link4D N → G ↦ electricPlaqSum s U - magneticPlaqSum s U) =
        fun U ↦ (2 * s 1) * ∑ x : Site4D N, plaqStressTensorField s 0 0 x U := by
      funext U
      exact hT_eq U
    rw [hfun, ymExpect4D_const_mul]
  have hZne : wilsonPartition4D G s β N ≠ 0 := hZ0_pos.ne'
  have halg : ((∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U * ((electricPlaqSum s U - magneticPlaqSum s U) * O U)
          ∂(linkHaar4D G N)) * wilsonPartition4D G s β N -
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * O U ∂(linkHaar4D G N)) *
        (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * (electricPlaqSum s U - magneticPlaqSum s U)
          ∂(linkHaar4D G N))) / (wilsonPartition4D G s β N) ^ 2 =
      2 * s 1 *
        (ymExpect4D G s β N (fun U ↦ (∑ x : Site4D N, plaqStressTensorField s 0 0 x U) * O U) -
         ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) *
           ymExpect4D G s β N O) := by
    have hdiv_split : ∀ a b c Z : ℝ, Z ≠ 0 →
        (a * Z - b * c) / Z ^ 2 = a / Z - (c / Z) * (b / Z) := by
      intro a b c Z hZ
      field_simp [hZ]
    rw [hdiv_split _ _ _ _ hZne, hrew_num, hrew_den]
    change 2 * s 1 * ymExpect4D G s β N
        (fun U ↦ (∑ x : Site4D N, plaqStressTensorField s 0 0 x U) * O U) -
      2 * s 1 * ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N, plaqStressTensorField s 0 0 x U) *
        ymExpect4D G s β N O = _
    ring
  rw [halg] at hq
  exact hq

/-- **SW2e (Isotropic Cube Simplification via `ymExpect4D_diag_stress_eq_zero`):**
    On an isotropic cubic torus `cube4 L`, `⟨∑_x T_{00}(x)⟩ = 0`, so the anisotropic log-partition
    derivative vanishes at `ξ = 0` and the expectation derivative reduces cleanly to
    `2 * C.wilsonPlaq 1 * ⟨(∑_x T_{00}(x)) * O⟩`. -/
theorem hasDerivAt_anisoWilsonExpect4D_cube4_stress00 {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    {O : (Link4D (cube4 L) → G) → ℝ} (hO : Continuous O) :
    HasDerivAt (fun ξ : ℝ ↦ Real.log (anisoWilsonPartition4D G C.wilsonPlaq (β + ξ) (β - ξ) (cube4 L))) 0 0 ∧
    HasDerivAt (fun ξ : ℝ ↦ anisoWilsonExpect4D G C.wilsonPlaq (β + ξ) (β - ξ) (cube4 L) O)
      (2 * C.wilsonPlaq 1 * ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ (∑ x : Site4D (cube4 L), plaqStressTensorField C.wilsonPlaq 0 0 x U) * O U)) 0 := by
  have hs1 : C.wilsonPlaq 1 ≠ 0 := by
    have h1 : C.wilsonPlaq 1 = (d : ℝ) := wilsonPlaq_one C
    have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast C.two_le_dim
    linarith
  have hmean : ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ ∑ x : Site4D (cube4 L), plaqStressTensorField C.wilsonPlaq 0 0 x U) = 0 := by
    rw [Aperanton.Peristrophe.ymExpect4D_sum C.continuous_wilsonPlaq β
      Finset.univ (fun x U ↦ plaqStressTensorField C.wilsonPlaq 0 0 x U)
      (fun x _ ↦ continuous_plaqStressTensorField C.continuous_wilsonPlaq 0 0 x)]
    exact Finset.sum_eq_zero fun x _ ↦ ymExpect4D_diag_stress_eq_zero C β L x 0
  have h1 := hasDerivAt_log_anisoWilsonPartition4D_stress00 G C.continuous_wilsonPlaq
    C.wilsonPlaq_conj C.wilsonPlaq_inv hs1 β (cube4 L)
  have h2 := hasDerivAt_anisoWilsonExpect4D_cov_stress00 G C.continuous_wilsonPlaq
    C.wilsonPlaq_conj C.wilsonPlaq_inv hs1 β (cube4 L) hO
  rw [hmean, mul_zero] at h1
  rw [hmean, zero_mul, sub_zero] at h2
  exact ⟨h1, h2⟩

end AnisoExpect

/-! ## Section 3 (SW3): Lattice Stress-Tensor Divergence Conservation & Correlation-Shift Ward Identities -/

section LatticeDivergenceWard

variable {G : Type*} [Group G]

/-- Backward one-step lattice shift `x - e_ν` on `Site4D N`. -/
def shiftSite4DBack {N : Fin 4 → ℕ} (x : Site4D N) (ν : Fin 4) : Site4D N :=
  x - Pi.single ν 1

/-- Single-direction forward lattice difference `T_{μν}(x + e_ν, U) - T_{μν}(x, U)`. -/
def latFwdDiffStress (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  plaqStressTensorField s μ ν (shiftSite4D x ν) U - plaqStressTensorField s μ ν x U

/-- Single-direction symmetric lattice difference `(1/2) (T_{μν}(x + e_ν, U) - T_{μν}(x - e_ν, U))`. -/
def latSymDiffStress (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (1 / 2 : ℝ) *
    (plaqStressTensorField s μ ν (shiftSite4D x ν) U -
      plaqStressTensorField s μ ν (shiftSite4DBack x ν) U)

/-- Forward lattice 4-divergence `∑_ν (T_{μν}(x + e_ν, U) - T_{μν}(x, U))`. -/
def latFwdDivStress (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ ν : Fin 4, latFwdDiffStress s μ ν x U

/-- Symmetric lattice 4-divergence `(1/2) ∑_ν (T_{μν}(x + e_ν, U) - T_{μν}(x - e_ν, U))`. -/
def latSymDivStress (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  ∑ ν : Fin 4, latSymDiffStress s μ ν x U

/-- **SW3a:** Exact vanishing of the torus sum of `latFwdDiffStress` for every `N`, `μ`, `ν`, `U`. -/
theorem sum_latFwdDiffStress_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ ν : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latFwdDiffStress s μ ν x U = 0 := by
  unfold latFwdDiffStress
  rw [Finset.sum_sub_distrib]
  have hsh : ∑ x : Site4D N, plaqStressTensorField s μ ν (shiftSite4D x ν) U =
      ∑ x : Site4D N, plaqStressTensorField s μ ν x U := by
    simp_rw [shiftSite4D_eq_add_single]
    refine Finset.sum_nbij' (fun x ↦ x + Pi.single ν 1) (fun y ↦ y - Pi.single ν 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ add_sub_cancel_right x _) (fun y _ ↦ sub_add_cancel y _) (fun _ _ ↦ rfl)
  rw [hsh, sub_self]

/-- **SW3b:** Exact vanishing of the torus sum of `latFwdDivStress` for every `N`, `μ`, `U`. -/
theorem sum_latFwdDivStress_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latFwdDivStress s μ x U = 0 := by
  unfold latFwdDivStress
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ν _ ↦ sum_latFwdDiffStress_eq_zero s μ ν U

/-- **SW3c:** Exact vanishing of the torus sum of `latSymDiffStress` for every `N`, `μ`, `ν`, `U`. -/
theorem sum_latSymDiffStress_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ ν : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latSymDiffStress s μ ν x U = 0 := by
  unfold latSymDiffStress shiftSite4DBack
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hfwd : ∑ x : Site4D N, plaqStressTensorField s μ ν (shiftSite4D x ν) U =
      ∑ x : Site4D N, plaqStressTensorField s μ ν x U := by
    simp_rw [shiftSite4D_eq_add_single]
    refine Finset.sum_nbij' (fun x ↦ x + Pi.single ν 1) (fun y ↦ y - Pi.single ν 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ add_sub_cancel_right x _) (fun y _ ↦ sub_add_cancel y _) (fun _ _ ↦ rfl)
  have hbwd : ∑ x : Site4D N, plaqStressTensorField s μ ν (x - Pi.single ν 1) U =
      ∑ x : Site4D N, plaqStressTensorField s μ ν x U := by
    refine Finset.sum_nbij' (fun x ↦ x - Pi.single ν 1) (fun y ↦ y + Pi.single ν 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ sub_add_cancel x _) (fun y _ ↦ add_sub_cancel_right y _) (fun _ _ ↦ rfl)
  rw [hfwd, hbwd, sub_self, mul_zero]

/-- **SW3d:** Exact vanishing of the torus sum of `latSymDivStress` for every `N`, `μ`, `U`. -/
theorem sum_latSymDivStress_eq_zero (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ : Fin 4) (U : Link4D N → G) :
    ∑ x : Site4D N, latSymDivStress s μ x U = 0 := by
  unfold latSymDivStress
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ν _ ↦ sum_latSymDiffStress_eq_zero s μ ν U

end LatticeDivergenceWard

section LatticeWardExpect

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
private lemma continuous_shiftConfig {N : Fin 4 → ℕ} (v : Site4D N) :
    Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have hfun : (fun U : Link4D N → G ↦ shiftConfig (G := G) v U e) =
      fun U ↦ U (e.1 - v, e.2) := by
    funext U
    rcases e with ⟨x, μ⟩
    have hx : x = (x - v) + v := (sub_add_cancel x v).symm
    conv_lhs => rw [hx]
    exact shiftConfig_apply v U (x - v) μ
  rw [hfun]
  exact continuous_apply _

/-- **SW3e (EXACT CORRELATION SHIFT / TRANSLATION WARD IDENTITY — YM Record §8.14):**
    For every continuous observable `O`, every coupling `β`, every site `x`, and every `μ ν : Fin 4`:
    `E[(T_{μν}(x + e_ν) - T_{μν}(x)) · O(U)] = E[T_{μν}(x) · (O(shiftConfig (Pi.single ν 1) U) - O(U))]`,
    where `(shiftConfig (Pi.single ν 1) U)(y, α) = U(y - e_ν, α)` is the `-e_ν` passive shift. -/
theorem ymExpect4D_latFwdDiffStress_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ ν : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    ymExpect4D G s β N (fun U ↦ latFwdDiffStress s μ ν x U * O U) =
      ymExpect4D G s β N (fun U ↦
        plaqStressTensorField s μ ν x U * (O (shiftConfig (Pi.single ν 1) U) - O U)) := by
  have hT1 : Continuous (fun U : Link4D N → G ↦ plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U) :=
    (continuous_plaqStressTensorField hs μ ν _).mul hO
  have hT0 : Continuous (fun U : Link4D N → G ↦ plaqStressTensorField s μ ν x U * O U) :=
    (continuous_plaqStressTensorField hs μ ν x).mul hO
  have hOsh : Continuous (fun U : Link4D N → G ↦
      plaqStressTensorField s μ ν x U * O (shiftConfig (Pi.single ν 1) U)) :=
    (continuous_plaqStressTensorField hs μ ν x).mul (hO.comp (continuous_shiftConfig G _))
  have hlhs_eq : (fun U : Link4D N → G ↦ latFwdDiffStress s μ ν x U * O U) =
      fun U ↦ plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U -
        plaqStressTensorField s μ ν x U * O U := by
    funext U
    unfold latFwdDiffStress
    ring
  have hrhs_eq : (fun U : Link4D N → G ↦
      plaqStressTensorField s μ ν x U * (O (shiftConfig (Pi.single ν 1) U) - O U)) =
      fun U ↦ plaqStressTensorField s μ ν x U * O (shiftConfig (Pi.single ν 1) U) -
        plaqStressTensorField s μ ν x U * O U := by
    funext U
    ring
  rw [hlhs_eq, hrhs_eq,
    Aperanton.Peristrophe.ymExpect4D_sub hs β hT1 hT0,
    Aperanton.Peristrophe.ymExpect4D_sub hs β hOsh hT0]
  congr 1
  rw [← ymExpect4D_shiftConfig (G := G) s β (Pi.single ν 1)
    (fun U ↦ plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U)]
  congr 1
  funext U
  rw [shiftSite4D_eq_add_single, plaqStressTensorField_shift]

/-- **SW3f (Forward 4-Divergence Correlation Shift Ward Identity):**
    `E[latFwdDivStress(s, μ, x, U) · O(U)] = ∑_ν E[T_{μν}(x, U) · (O(shift_{e_ν} U) - O(U))]`. -/
theorem ymExpect4D_latFwdDivStress_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    ymExpect4D G s β N (fun U ↦ latFwdDivStress s μ x U * O U) =
      ∑ ν : Fin 4, ymExpect4D G s β N (fun U ↦
        plaqStressTensorField s μ ν x U * (O (shiftConfig (Pi.single ν 1) U) - O U)) := by
  have heq : (fun U : Link4D N → G ↦ latFwdDivStress s μ x U * O U) =
      fun U ↦ ∑ ν : Fin 4, latFwdDiffStress s μ ν x U * O U := by
    funext U
    unfold latFwdDivStress
    rw [Finset.sum_mul]
  rw [heq, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
    (fun ν U ↦ latFwdDiffStress s μ ν x U * O U)
    (fun ν _ ↦ ((continuous_plaqStressTensorField hs μ ν _).sub
      (continuous_plaqStressTensorField hs μ ν x)).mul hO)]
  exact Finset.sum_congr rfl fun ν _ ↦ ymExpect4D_latFwdDiffStress_mul G hs β μ ν x hO

/-- **SW3g (Symmetric 4-Divergence Correlation Shift Ward Identity):**
    `E[latSymDivStress(s, μ, x, U) · O(U)] = (1/2) ∑_ν E[T_{μν}(x, U) · (O(shift_{e_ν} U) - O(shift_{-e_ν} U))]`. -/
theorem ymExpect4D_latSymDivStress_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O) :
    ymExpect4D G s β N (fun U ↦ latSymDivStress s μ x U * O U) =
      (1 / 2 : ℝ) * ∑ ν : Fin 4, ymExpect4D G s β N (fun U ↦
        plaqStressTensorField s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) := by
  have hsingle : ∀ ν : Fin 4,
      ymExpect4D G s β N (fun U ↦ latSymDiffStress s μ ν x U * O U) =
        (1 / 2 : ℝ) * ymExpect4D G s β N (fun U ↦
          plaqStressTensorField s μ ν x U *
            (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) := by
    intro ν
    have hT1 : Continuous (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U) :=
      (continuous_plaqStressTensorField hs μ ν _).mul hO
    have hT2 : Continuous (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν (shiftSite4DBack x ν) U * O U) :=
      (continuous_plaqStressTensorField hs μ ν _).mul hO
    have hO1 : Continuous (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν x U * O (shiftConfig (Pi.single ν 1) U)) :=
      (continuous_plaqStressTensorField hs μ ν x).mul (hO.comp (continuous_shiftConfig G _))
    have hO2 : Continuous (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν x U * O (shiftConfig (-Pi.single ν 1) U)) :=
      (continuous_plaqStressTensorField hs μ ν x).mul (hO.comp (continuous_shiftConfig G _))
    have hlhs : (fun U : Link4D N → G ↦ latSymDiffStress s μ ν x U * O U) =
        fun U ↦ (1 / 2 : ℝ) * (plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U -
          plaqStressTensorField s μ ν (shiftSite4DBack x ν) U * O U) := by
      funext U; unfold latSymDiffStress; ring
    have hrhs : (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) =
        fun U ↦ plaqStressTensorField s μ ν x U * O (shiftConfig (Pi.single ν 1) U) -
          plaqStressTensorField s μ ν x U * O (shiftConfig (-Pi.single ν 1) U) := by
      funext U; ring
    rw [hlhs, ymExpect4D_const_mul, hrhs,
      Aperanton.Peristrophe.ymExpect4D_sub hs β hT1 hT2,
      Aperanton.Peristrophe.ymExpect4D_sub hs β hO1 hO2]
    congr 1
    have h1 : ymExpect4D G s β N (fun U ↦ plaqStressTensorField s μ ν (shiftSite4D x ν) U * O U) =
        ymExpect4D G s β N (fun U ↦ plaqStressTensorField s μ ν x U * O (shiftConfig (Pi.single ν 1) U)) := by
      rw [← ymExpect4D_shiftConfig (G := G) s β (Pi.single ν 1)]
      congr 1; funext U
      rw [shiftSite4D_eq_add_single, plaqStressTensorField_shift]
    have h2 : ymExpect4D G s β N (fun U ↦ plaqStressTensorField s μ ν (shiftSite4DBack x ν) U * O U) =
        ymExpect4D G s β N (fun U ↦ plaqStressTensorField s μ ν x U * O (shiftConfig (-Pi.single ν 1) U)) := by
      rw [← ymExpect4D_shiftConfig (G := G) s β (-Pi.single ν 1)]
      congr 1; funext U
      have hback : shiftSite4DBack x ν = x + (-Pi.single ν 1) := sub_eq_add_neg x _
      rw [hback, plaqStressTensorField_shift]
    rw [h1, h2]
  have heq : (fun U : Link4D N → G ↦ latSymDivStress s μ x U * O U) =
      fun U ↦ ∑ ν : Fin 4, latSymDiffStress s μ ν x U * O U := by
    funext U; unfold latSymDivStress; rw [Finset.sum_mul]
  rw [heq, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
    (fun ν U ↦ latSymDiffStress s μ ν x U * O U)
    (fun ν _ ↦ (continuous_const.mul ((continuous_plaqStressTensorField hs μ ν _).sub
      (continuous_plaqStressTensorField hs μ ν _))).mul hO),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ hsingle ν

/-- **SW3h:** Both forward and symmetric lattice stress divergences have vanishing correlation with
    any translation-invariant continuous observable `O`. -/
theorem ymExpect4D_latDivStress_mul_shiftInv_eq_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (μ : Fin 4) (x : Site4D N)
    {O : (Link4D N → G) → ℝ} (hO : Continuous O)
    (hO_inv : ∀ (v : Site4D N) (U : Link4D N → G), O (shiftConfig v U) = O U) :
    ymExpect4D G s β N (fun U ↦ latFwdDivStress s μ x U * O U) = 0 ∧
    ymExpect4D G s β N (fun U ↦ latSymDivStress s μ x U * O U) = 0 := by
  have hzero : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (0 : ℝ)) = 0 := by
    simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0
  constructor
  · rw [ymExpect4D_latFwdDivStress_mul G hs β μ x hO]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have h0 : (fun U : Link4D N → G ↦
        plaqStressTensorField s μ ν x U * (O (shiftConfig (Pi.single ν 1) U) - O U)) =
        fun _ ↦ (0 : ℝ) := by
      funext U; rw [hO_inv, sub_self, mul_zero]
    rw [h0, hzero]
  · rw [ymExpect4D_latSymDivStress_mul G hs β μ x hO]
    have hsum0 : ∑ ν : Fin 4, ymExpect4D G s β N (fun U ↦
        plaqStressTensorField s μ ν x U *
          (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) = 0 := by
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have h0 : (fun U : Link4D N → G ↦
          plaqStressTensorField s μ ν x U *
            (O (shiftConfig (Pi.single ν 1) U) - O (shiftConfig (-Pi.single ν 1) U))) =
          fun _ ↦ (0 : ℝ) := by
        funext U; rw [hO_inv, hO_inv, sub_self, mul_zero]
      rw [h0, hzero]
    rw [hsum0, mul_zero]

end LatticeWardExpect

/-! ## Section 4 (SW4): Single-Link Haar Left-Invariance Schwinger–Dyson Identity for `ymExpect4D` -/

section SchwingerDyson

/-- The exact finset of 4D plaquettes whose 4-link boundary contains link `e₀`. -/
def linkStaplePlaquettes (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (e₀ : Link4D N) :
    Finset (Plaquette4D N) :=
  Finset.univ.filter fun p : Plaquette4D N ↦
    (p.1, p.2.1.1) = e₀ ∨
    (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e₀ ∨
    (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e₀ ∨
    (p.1, p.2.1.2) = e₀

private def staplePlaqOf {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (ν : { ν : Fin 4 // ν ≠ e₀.2 }) (neg : Bool) : Plaquette4D N :=
  let base : Site4D N := if neg then e₀.1 - Pi.single ν.1 1 else e₀.1
  if h : e₀.2 < ν.1 then (base, ⟨(e₀.2, ν.1), h⟩)
  else (base, ⟨(ν.1, e₀.2), lt_of_le_of_ne (not_lt.mp h) ν.2⟩)

/-- **SW4a (Exact 4D Staple Count = 6):**
    Whenever every torus side satisfies `2 ≤ N μ`, every link `e₀` belongs to exactly `6` plaquettes
    (3 orthogonal directions × 2 orientations). -/
theorem card_linkStaplePlaquettes {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) :
    (linkStaplePlaquettes N e₀).card = 6 := by
  have h1ne0 : ∀ μ : Fin 4, (1 : ZMod (N μ)) ≠ 0 := fun μ ↦ by
    have : Fact (1 < N μ) := ⟨by have := hN μ; omega⟩
    exact one_ne_zero
  have hsub_ne : ∀ (x : Site4D N) (ν : Fin 4), x - Pi.single ν 1 ≠ x := by
    intro x ν h
    have hν := congrFun h ν
    simp only [Pi.sub_apply, Pi.single_eq_same] at hν
    have h0 : (1 : ZMod (N ν)) = 0 := by
      have h2 : (x ν - 1) - x ν = x ν - x ν := congrArg (· - x ν) hν
      have h3 : -(1 : ZMod (N ν)) = 0 := by simpa using h2
      exact neg_eq_zero.mp h3
    exact h1ne0 ν h0
  have hmem : ∀ (ν : { ν : Fin 4 // ν ≠ e₀.2 }) (neg : Bool),
      staplePlaqOf e₀ ν neg ∈ linkStaplePlaquettes N e₀ := by
    intro ν neg
    unfold linkStaplePlaquettes
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases e₀ with ⟨x₀, μ₀⟩
    cases neg with
    | false =>
      dsimp only [staplePlaqOf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt
      · left; rfl
      · right; right; right; rfl
    | true =>
      dsimp only [staplePlaqOf]
      simp only [↓reduceIte]
      split_ifs with hlt
      · right; right; left
        refine Prod.ext ?_ rfl
        change shiftSite4D (x₀ - Pi.single ν.1 1) ν.1 = x₀
        rw [shiftSite4D_eq_add_single, sub_add_cancel]
      · right; left
        refine Prod.ext ?_ rfl
        change shiftSite4D (x₀ - Pi.single ν.1 1) ν.1 = x₀
        rw [shiftSite4D_eq_add_single, sub_add_cancel]
  have hinj : ∀ a b : { ν : Fin 4 // ν ≠ e₀.2 } × Bool,
      staplePlaqOf e₀ a.1 a.2 = staplePlaqOf e₀ b.1 b.2 → a = b := by
    rintro ⟨⟨ν₁, hν₁⟩, neg₁⟩ ⟨⟨ν₂, hν₂⟩, neg₂⟩ heq
    have hplane : (staplePlaqOf e₀ ⟨ν₁, hν₁⟩ neg₁).2.1 = (staplePlaqOf e₀ ⟨ν₂, hν₂⟩ neg₂).2.1 :=
      congrArg (fun p ↦ p.2.1) heq
    have hνeq : ν₁ = ν₂ := by
      dsimp only [staplePlaqOf] at hplane
      by_cases h1 : e₀.2 < ν₁ <;> by_cases h2 : e₀.2 < ν₂ <;>
        simp only [h1, h2, ↓reduceDIte] at hplane
      · exact (Prod.ext_iff.mp hplane).2
      · exact (hν₂ (Prod.ext_iff.mp hplane).1.symm).elim
      · exact (hν₁ (Prod.ext_iff.mp hplane).1).elim
      · exact (Prod.ext_iff.mp hplane).1
    subst hνeq
    have hbase : (staplePlaqOf e₀ ⟨ν₁, hν₁⟩ neg₁).1 = (staplePlaqOf e₀ ⟨ν₁, hν₁⟩ neg₂).1 :=
      congrArg Prod.fst heq
    have hnegeq : neg₁ = neg₂ := by
      dsimp only [staplePlaqOf] at hbase
      by_cases h1 : e₀.2 < ν₁ <;> simp only [h1, ↓reduceDIte] at hbase <;>
        cases neg₁ <;> cases neg₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbase <;>
        first | rfl | exact (hsub_ne e₀.1 ν₁ hbase).elim | exact (hsub_ne e₀.1 ν₁ hbase.symm).elim
    subst hnegeq
    rfl
  have hsurj : ∀ p ∈ linkStaplePlaquettes N e₀,
      ∃ a : { ν : Fin 4 // ν ≠ e₀.2 } × Bool, staplePlaqOf e₀ a.1 a.2 = p := by
    intro p hp
    unfold linkStaplePlaquettes at hp
    rw [Finset.mem_filter] at hp
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    rcases e₀ with ⟨x₀, μ₀⟩
    rcases hp.2 with h1 | h2 | h3 | h4
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h1
      subst hx; subst ha
      refine ⟨(⟨b, (ne_of_lt hab).symm⟩, false), ?_⟩
      dsimp only [staplePlaqOf]
      simp [hab]
    · obtain ⟨hx, hb⟩ := Prod.ext_iff.mp h2
      change shiftSite4D x a = x₀ at hx
      subst hb
      have hne : a ≠ b := ne_of_lt hab
      refine ⟨(⟨a, hne⟩, true), ?_⟩
      dsimp only [staplePlaqOf]
      have hnot : ¬ b < a := not_lt.mpr hab.le
      simp only [hnot, ↓reduceDIte, ↓reduceIte]
      refine Prod.ext ?_ rfl
      change x₀ - Pi.single a 1 = x
      rw [← hx, shiftSite4D_eq_add_single, add_sub_cancel_right]
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h3
      change shiftSite4D x b = x₀ at hx
      subst ha
      refine ⟨(⟨b, (ne_of_lt hab).symm⟩, true), ?_⟩
      dsimp only [staplePlaqOf]
      simp only [hab, ↓reduceDIte, ↓reduceIte]
      refine Prod.ext ?_ rfl
      change x₀ - Pi.single b 1 = x
      rw [← hx, shiftSite4D_eq_add_single, add_sub_cancel_right]
    · obtain ⟨hx, hb⟩ := Prod.ext_iff.mp h4
      subst hx; subst hb
      have hne : a ≠ b := ne_of_lt hab
      refine ⟨(⟨a, hne⟩, false), ?_⟩
      dsimp only [staplePlaqOf]
      have hnot : ¬ b < a := not_lt.mpr hab.le
      simp [hnot]
  have hcard_eq : Fintype.card ({ ν : Fin 4 // ν ≠ e₀.2 } × Bool) =
      (linkStaplePlaquettes N e₀).card := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun a _ ↦ staplePlaqOf e₀ a.1 a.2)
      (fun a _ ↦ hmem a.1 a.2) (fun a _ b _ h ↦ hinj a b h)
      (fun b hb ↦ let ⟨a, ha⟩ := hsurj b hb; ⟨a, Finset.mem_univ a, ha⟩)
  rw [← hcard_eq, Fintype.card_prod, Fintype.card_bool]
  have h3 : ∀ μ₀ : Fin 4, Fintype.card { ν : Fin 4 // ν ≠ μ₀ } = 3 := by decide
  rw [h3 e₀.2]

/-- **SW4b (Exact Non-Staple Plaquette Cancellation):**
    Left-multiplying link `e₀` via `ColdSetStructure4D.linkMul` leaves every plaquette outside
    `linkStaplePlaquettes N e₀` identically unchanged. -/
theorem plaquetteHolonomy4D_linkMul_of_not_mem_staple {G : Type*} [Group G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (g : G) (U : Link4D N → G)
    {p : Plaquette4D N} (hp : p ∉ linkStaplePlaquettes N e₀) :
    plaquetteHolonomy4D (linkMul e₀ g U) p = plaquetteHolonomy4D U p := by
  unfold linkStaplePlaquettes at hp
  rw [Finset.mem_filter] at hp
  have hnot : ¬ ((p.1, p.2.1.1) = e₀ ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e₀ ∨
      (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e₀ ∨ (p.1, p.2.1.2) = e₀) :=
    fun h ↦ hp ⟨Finset.mem_univ _, h⟩
  have h1 : (p.1, p.2.1.1) ≠ e₀ := fun h ↦ hnot (Or.inl h)
  have h2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inl h))
  have h3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inr (Or.inl h)))
  have h4 : (p.1, p.2.1.2) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))
  unfold plaquetteHolonomy4D linkMul
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- Exact staple action change `Δ S_{β, e₀, g}(U)` supported solely on `linkStaplePlaquettes N e₀`. -/
def linkMulDeltaAction {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e₀ : Link4D N) (g : G) (U : Link4D N → G) : ℝ :=
  β * ∑ p ∈ linkStaplePlaquettes N e₀,
    (s (plaquetteHolonomy4D (linkMul e₀ g U) p) - s (plaquetteHolonomy4D U p))

/-- **SW4c (Exact Single-Link Boltzmann Factor Identity):**
    `wilsonBoltzmann4D s β (linkMul e₀ g U) = wilsonBoltzmann4D s β U * exp(linkMulDeltaAction s β e₀ g U)`. -/
theorem wilsonBoltzmann4D_linkMul_eq {G : Type*} [Group G] (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (e₀ : Link4D N) (g : G) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (linkMul e₀ g U) =
      wilsonBoltzmann4D s β U * Real.exp (linkMulDeltaAction s β e₀ g U) := by
  unfold wilsonBoltzmann4D
  rw [← Real.exp_add]
  congr 1
  have hdiff : wilsonAction4D s β (linkMul e₀ g U) - wilsonAction4D s β U =
      linkMulDeltaAction s β e₀ g U := by
    unfold wilsonAction4D linkMulDeltaAction
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    rw [plaquetteHolonomy4D_linkMul_of_not_mem_staple e₀ g U hp, sub_self]
  linarith

section HaarSD

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_linkMul {N : Fin 4 → ℕ} (e₀ : Link4D N) (g : G) :
    Continuous (linkMul e₀ g) := by
  refine continuous_pi fun e ↦ ?_
  unfold linkMul
  split_ifs
  · exact continuous_const.mul (continuous_apply e)
  · exact continuous_apply e

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_linkMulDeltaAction {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N) (g : G) :
    Continuous (fun U : Link4D N → G ↦ linkMulDeltaAction s β e₀ g U) := by
  unfold linkMulDeltaAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
  exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp (continuous_linkMul G e₀ g))).sub
    (hs.comp (continuous_plaquetteHolonomy4D G p))

/-- **SW4d (EXACT SINGLE-LINK HAAR LEFT-INVARIANCE SCHWINGER–DYSON IDENTITY — YM Record §8.14):**
    For every continuous class function `s`, coupling `β`, link `e₀`, group element `g : G`, and
    continuous observable `F`:
    1. `E[F(linkMul e₀ g U) * exp(Δ S_{β, e₀, g}(U))] = E[F(U)]`,
    2. `E[F(linkMul e₀ g U) * (exp(Δ S_{β, e₀, g}(U)) - 1) + (F(linkMul e₀ g U) - F(U))] = 0`,
    3. `E[exp(Δ S_{β, e₀, g}(U))] = 1`. -/
theorem ymExpect4D_linkMul_schwingerDyson {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N) (g : G)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β N (fun U ↦ F (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s β e₀ g U)) =
      ymExpect4D G s β N F ∧
    ymExpect4D G s β N (fun U ↦
      F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
        (F (linkMul e₀ g U) - F U)) = 0 ∧
    ymExpect4D G s β N (fun U ↦ Real.exp (linkMulDeltaAction s β e₀ g U)) = 1 := by
  have hbase : ∀ (H : (Link4D N → G) → ℝ), Continuous H →
      ymExpect4D G s β N (fun U ↦ H (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s β e₀ g U)) =
        ymExpect4D G s β N H := by
    intro H hH
    unfold ymExpect4D
    congr 1
    have hmp : MeasurePreserving (linkMul e₀ g) (linkHaar4D G N) (linkHaar4D G N) :=
      measurePreserving_linkMul (G := G) (N := N) e₀ g
    have hcont : Continuous (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * H U) :=
      (continuous_wilsonBoltzmann4D G hs β).mul hH
    have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
      (f := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * H U)
      (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    conv_rhs => rw [hmap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [wilsonBoltzmann4D_linkMul_eq s β e₀ g U]
    ring
  have h1 := hbase F hF
  have h3 : ymExpect4D G s β N (fun U ↦ Real.exp (linkMulDeltaAction s β e₀ g U)) = 1 := by
    have h := hbase (fun _ ↦ (1 : ℝ)) continuous_const
    simp only [one_mul] at h
    rw [h, ymExpect4D_one G hs β N]
  have h2 : ymExpect4D G s β N (fun U ↦
      F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
        (F (linkMul e₀ g U) - F U)) = 0 := by
    have heq : (fun U : Link4D N → G ↦
        F (linkMul e₀ g U) * (Real.exp (linkMulDeltaAction s β e₀ g U) - 1) +
          (F (linkMul e₀ g U) - F U)) =
        fun U ↦ F (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s β e₀ g U) - F U := by
      funext U; ring
    have hFexp : Continuous (fun U : Link4D N → G ↦
        F (linkMul e₀ g U) * Real.exp (linkMulDeltaAction s β e₀ g U)) :=
      (hF.comp (continuous_linkMul G e₀ g)).mul
        (Real.continuous_exp.comp (continuous_linkMulDeltaAction G hs β e₀ g))
    rw [heq, Aperanton.Peristrophe.ymExpect4D_sub hs β hFexp hF, h1, sub_self]
  exact ⟨h1, h2, h3⟩

/-- **SW4e (Exact Infinitesimal / Migdal–Makeenko Single-Link Schwinger–Dyson Identity):**
    For any smooth 1-parameter curve `γ : ℝ → G` (`γ 0 = 1`) along which `F(linkMul e₀ (γ t) U)` and
    each staple plaquette `s(U_p^{(e₀, γ t)})` are locally differentiable with uniform derivative bounds
    on `Metric.ball 0 δ`:
    `ymExpect4D G s β N (fun U ↦ dF U + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0`. -/
theorem ymExpect4D_linkMul_schwingerDyson_infinitesimal {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (e₀ : Link4D N)
    (γ : ℝ → G) (hγ0 : γ 0 = 1)
    {F dF : (Link4D N → G) → ℝ} (hF : Continuous F) (hdF : Continuous dF)
    (ds_p : Plaquette4D N → (Link4D N → G) → ℝ)
    (hds_cont : ∀ p ∈ linkStaplePlaquettes N e₀, Continuous (ds_p p))
    {δ KF Ks : ℝ} (hδ : 0 < δ)
    (hF_deriv : ∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ →
      ∃ dFt : ℝ, HasDerivAt (fun τ ↦ F (linkMul e₀ (γ τ) U)) dFt t ∧ |dFt| ≤ KF ∧
        (t = 0 → dFt = dF U))
    (hs_deriv : ∀ (U : Link4D N → G) (p : Plaquette4D N), p ∈ linkStaplePlaquettes N e₀ →
      ∀ t ∈ Metric.ball 0 δ,
      ∃ dst : ℝ, HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p)) dst t ∧
        |dst| ≤ Ks ∧ (t = 0 → dst = ds_p p U))
    (hγ_cont : ∀ t : ℝ, Continuous (fun U : Link4D N → G ↦
      wilsonBoltzmann4D s β U * (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U)))) :
    ymExpect4D G s β N (fun U ↦
      dF U + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) = 0 := by
  have hlink1 : ∀ U : Link4D N → G, linkMul e₀ (1 : G) U = U := fun U ↦ by
    funext e; unfold linkMul; split_ifs <;> simp
  have hdelta0 : ∀ U : Link4D N → G, linkMulDeltaAction s β e₀ (γ 0) U = 0 := fun U ↦ by
    unfold linkMulDeltaAction
    rw [hγ0, hlink1]
    simp
  have hconst_int : ∀ t : ℝ,
      (∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U)) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N) := by
    intro t
    have hsd := (ymExpect4D_linkMul_schwingerDyson G (N := N) hs β e₀ (γ t) hF).1
    unfold ymExpect4D at hsd
    have hZpos := wilsonPartition4D_pos G hs β N
    exact (div_left_inj' hZpos.ne').mp hsd
  have hderiv_zero : HasDerivAt (fun t : ℝ ↦
      ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U)) ∂(linkHaar4D G N))
      0 0 := by
    have heq : (fun t : ℝ ↦ ∫ U : Link4D N → G,
        wilsonBoltzmann4D s β U *
          (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U)) ∂(linkHaar4D G N)) =
        fun _ ↦ ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N) :=
      funext hconst_int
    rw [heq]
    exact hasDerivAt_const 0 _
  -- Build uniform derivative bound on `Metric.ball 0 δ` via compactness of `G` and `Link4D N → G`
  obtain ⟨Bs, _hBs0, hBs⟩ := exists_abs_bound_of_compact hs
  obtain ⟨BF, hBF0, hBF⟩ := exists_abs_bound_of_compact hF
  obtain ⟨BW, hBW0, hBW⟩ := exists_abs_bound_of_compact (continuous_wilsonBoltzmann4D G (N := N) hs β)
  set S_card : ℝ := ((linkStaplePlaquettes N e₀).card : ℝ)
  set Dmax : ℝ := |β| * S_card * (2 * Bs)
  set K_bound : ℝ := BW * Real.exp Dmax * (max KF 0 + BF * (|β| * S_card * max Ks 0))
  -- Choose derivative function `G'(t, U)` from `hF_deriv` and `hs_deriv`
  classical
  let dF_at (U : Link4D N → G) (t : ℝ) : ℝ :=
    if h : t ∈ Metric.ball 0 δ then (hF_deriv U t h).choose else 0
  let ds_at (U : Link4D N → G) (p : Plaquette4D N) (t : ℝ) : ℝ :=
    if h : p ∈ linkStaplePlaquettes N e₀ ∧ t ∈ Metric.ball 0 δ then
      (hs_deriv U p h.1 t h.2).choose
    else 0
  let G' (t : ℝ) (U : Link4D N → G) : ℝ :=
    wilsonBoltzmann4D s β U *
      (Real.exp (linkMulDeltaAction s β e₀ (γ t) U) *
        (dF_at U t + F (linkMul e₀ (γ t) U) * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t)))
  have hG'_at_0 : ∀ U : Link4D N → G, G' 0 U =
      wilsonBoltzmann4D s β U *
        (dF U + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) := by
    intro U
    have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have hdF0 : dF_at U 0 = dF U := by
      dsimp only [dF_at]
      rw [dite_eq_left h0mem]
      exact (hF_deriv U 0 h0mem).choose_spec.2.2 rfl
    have hds0 : ∀ p ∈ linkStaplePlaquettes N e₀, ds_at U p 0 = ds_p p U := by
      intro p hp
      dsimp only [ds_at]
      rw [dite_eq_left ⟨hp, h0mem⟩]
      exact (hs_deriv U p hp 0 h0mem).choose_spec.2.2 rfl
    dsimp only [G']
    rw [hdelta0 U, Real.exp_zero, one_mul, hγ0, hlink1 U, hdF0]
    congr 4
    exact Finset.sum_congr rfl hds0
  have hG'_meas0 : AEStronglyMeasurable (G' 0) (linkHaar4D G N) := by
    have heq : G' 0 = fun U : Link4D N → G ↦
        wilsonBoltzmann4D s β U *
          (dF U + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) :=
      funext hG'_at_0
    rw [heq]
    exact ((continuous_wilsonBoltzmann4D G hs β).mul
      (hdF.add (hF.mul (continuous_const.mul (continuous_finsetSum _ fun p hp ↦ hds_cont p hp))))).aestronglyMeasurable
  have hG'_bound : ∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ → ‖G' t U‖ ≤ K_bound := by
    intro U t ht
    have hdel_le : linkMulDeltaAction s β e₀ (γ t) U ≤ Dmax := by
      unfold linkMulDeltaAction
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hsum_le : |∑ p ∈ linkStaplePlaquettes N e₀,
          (s (plaquetteHolonomy4D (linkMul e₀ (γ t) U) p) - s (plaquetteHolonomy4D U p))| ≤
          S_card * (2 * Bs) := by
        calc |∑ p ∈ linkStaplePlaquettes N e₀,
              (s (plaquetteHolonomy4D (linkMul e₀ (γ t) U) p) - s (plaquetteHolonomy4D U p))|
            ≤ ∑ p ∈ linkStaplePlaquettes N e₀,
                |s (plaquetteHolonomy4D (linkMul e₀ (γ t) U) p) - s (plaquetteHolonomy4D U p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, (2 * Bs) := Finset.sum_le_sum fun p _ ↦ by
              have hb1 := hBs (plaquetteHolonomy4D (linkMul e₀ (γ t) U) p)
              have hb2 := hBs (plaquetteHolonomy4D U p)
              rw [sub_eq_add_neg]
              exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
          _ = S_card * (2 * Bs) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
      dsimp only [Dmax]
      linarith
    have hdF_le : |dF_at U t| ≤ max KF 0 := by
      dsimp only [dF_at]
      simp only [ht, ↓reduceDIte]
      exact ((hF_deriv U t ht).choose_spec.2.1).trans (le_max_left _ _)
    have hds_sum_le : |∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t| ≤ S_card * max Ks 0 := by
      calc |∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t|
          ≤ ∑ p ∈ linkStaplePlaquettes N e₀, |ds_at U p t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, max Ks 0 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            dsimp only [ds_at]
            simp only [hp, ht, and_self, ↓reduceDIte]
            exact ((hs_deriv U p hp t ht).choose_spec.2.1).trans (le_max_left _ _)
        _ = S_card * max Ks 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hinner : |dF_at U t + F (linkMul e₀ (γ t) U) *
        (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t)| ≤
        max KF 0 + BF * (|β| * S_card * max Ks 0) := by
      refine (abs_add_le _ _).trans (add_le_add hdF_le ?_)
      rw [abs_mul, abs_mul]
      have h1 : |β| * |∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t| ≤ |β| * (S_card * max Ks 0) :=
        mul_le_mul_of_nonneg_left hds_sum_le (abs_nonneg β)
      have h2 := mul_le_mul (hBF (linkMul e₀ (γ t) U)) h1 (by positivity) hBF0
      linarith
    dsimp only [G']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |wilsonBoltzmann4D s β U| * Real.exp (linkMulDeltaAction s β e₀ (γ t) U) ≤
        BW * Real.exp Dmax :=
      mul_le_mul (hBW U) (Real.exp_le_exp.mpr hdel_le) (Real.exp_pos _).le hBW0
    have h2 := mul_le_mul h1 hinner (abs_nonneg _) (by positivity)
    dsimp only [K_bound]
    linarith
  have hG'_deriv : ∀ (U : Link4D N → G) (t : ℝ), t ∈ Metric.ball 0 δ →
      HasDerivAt (fun τ : ℝ ↦ wilsonBoltzmann4D s β U *
        (F (linkMul e₀ (γ τ) U) * Real.exp (linkMulDeltaAction s β e₀ (γ τ) U)))
        (G' t U) t := by
    intro U t ht
    have hFd : HasDerivAt (fun τ ↦ F (linkMul e₀ (γ τ) U)) (dF_at U t) t := by
      dsimp only [dF_at]
      simp only [ht, ↓reduceDIte]
      exact (hF_deriv U t ht).choose_spec.1
    have hdel_d : HasDerivAt (fun τ ↦ linkMulDeltaAction s β e₀ (γ τ) U)
        (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t) t := by
      unfold linkMulDeltaAction
      refine HasDerivAt.const_mul β ?_
      have hterm : ∀ p ∈ linkStaplePlaquettes N e₀,
          HasDerivAt (fun τ ↦ s (plaquetteHolonomy4D (linkMul e₀ (γ τ) U) p) -
            s (plaquetteHolonomy4D U p)) (ds_at U p t) t := by
        intro p hp
        dsimp only [ds_at]
        simp only [hp, ht, and_self, ↓reduceDIte]
        exact ((hs_deriv U p hp t ht).choose_spec.1).sub_const _
      exact HasDerivAt.fun_sum hterm
    have hprod := hFd.fun_mul hdel_d.exp
    have hfull := hprod.const_mul (wilsonBoltzmann4D s β U)
    have hring : wilsonBoltzmann4D s β U *
        (dF_at U t * Real.exp (linkMulDeltaAction s β e₀ (γ t) U) +
          F (linkMul e₀ (γ t) U) *
            (Real.exp (linkMulDeltaAction s β e₀ (γ t) U) *
              (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_at U p t))) = G' t U := by
      dsimp only [G']; ring
    rw [hring] at hfull
    exact hfull
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (t : ℝ) (U : Link4D N → G) ↦
      wilsonBoltzmann4D s β U *
        (F (linkMul e₀ (γ t) U) * Real.exp (linkMulDeltaAction s β e₀ (γ t) U)))
    (F' := G')
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) δ) (bound := fun _ ↦ K_bound)
    (Metric.ball_mem_nhds 0 hδ)
    (Filter.Eventually.of_forall fun t ↦ (hγ_cont t).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G (hγ_cont 0))
    hG'_meas0
    (Filter.Eventually.of_forall hG'_bound)
    (integrable_const K_bound)
    (Filter.Eventually.of_forall hG'_deriv)).2
  have hint_zero : (∫ U : Link4D N → G, G' 0 U ∂(linkHaar4D G N)) = 0 :=
    hleib.unique hderiv_zero
  unfold ymExpect4D
  have heq : (∫ U : Link4D N → G,
      wilsonBoltzmann4D s β U *
        (dF U + F U * (β * ∑ p ∈ linkStaplePlaquettes N e₀, ds_p p U)) ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G, G' 0 U ∂(linkHaar4D G N) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hG'_at_0 U).symm)
  rw [heq, hint_zero, zero_div]

end HaarSD

end SchwingerDyson

/-! ## Section 5 (SW5): Concrete `SU(2)` Known Answers & Non-Vacuity Controls (`2 ≤ L`) -/

section SU2Controls

private lemma su2_wilsonPlaq_one_val : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
  simpa using wilsonPlaq_one su2GaugeCarrier

private lemma su2_wilsonPlaq_negOne_val :
    su2GaugeCarrier.wilsonPlaq Aperanton.ClayYangMillsDefs.su2NegOne = -2 := by
  change (Matrix.trace Aperanton.ClayYangMillsDefs.su2NegOne.1.1).re = -2
  rw [Aperanton.ClayYangMillsDefs.su2NegOne_val]
  simp [Matrix.trace]

private lemma zmod_one_ne_zero_of_ge_two {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact one_ne_zero

/-- **SW5a:** `GaugeCurvatureDualAndStress4D.su2AnisoWitnessConfig` is identically the single-link
    flip `ColdSetStructure4D.linkMul (0, 0) su2NegOne (fun _ ↦ 1)`. -/
theorem su2AnisoWitnessConfig_eq_linkMul (L : ℕ) :
    su2AnisoWitnessConfig (L := L) =
      linkMul (0, 0) Aperanton.ClayYangMillsDefs.su2NegOne (fun _ : Link4D (cube4 L) ↦ (1 : SU2Group)) := by
  funext e
  unfold su2AnisoWitnessConfig linkMul
  have hiff : ((∀ μ : Fin 4, (e.1 μ : ZMod L) = 0) ∧ e.2 = 0) ↔ e = (0, 0) := by
    rcases e with ⟨x, μ⟩
    constructor
    · rintro ⟨hx, rfl⟩
      refine Prod.ext ?_ rfl
      funext α
      exact hx α
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      exact ⟨fun _ ↦ rfl, rfl⟩
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

/-- **SW5b (Concrete `SU(2)` Non-Vacuity Witnesses for Every `L ≥ 2`):**
    On `su2AnisoWitnessConfig` (`cube4 L`, `2 ≤ L`), proving ALL 6 quantitative non-vacuity checks:
    1. Time-slice `t = 0` sum of `T_{00}` equals `-6 ≠ 0`,
    2. Every other time slice `t ≠ 0` has `∑_{x ∈ Σ_t} T_{00} = 0`,
    3. Full torus sum of `T_{00}` equals `-6 ≠ 0`,
    4. Time-slice `t = 0` sum of `plaqCubeCellField` equals `L³ - 2` (contrasting isotropic `+6` vs `-6` at `L = 2`),
    5. Single-link staple action change `linkMulDeltaAction = -24 * β`,
    6. Pointwise forward difference `latFwdDiffStress 0 0 0 = 3 / 4 ≠ 0` while `∑_x latFwdDiffStress = 0`. -/
theorem kat_su2Aniso_slice_torus_staple_and_div (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    (∑ x ∈ timeSliceSitesN (cube4 L) 0,
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0 x (su2AnisoWitnessConfig (L := L)) = -6) ∧
    (∀ t : ZMod L, t ≠ 0 →
      ∑ x ∈ timeSliceSitesN (cube4 L) t,
        plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0 x (su2AnisoWitnessConfig (L := L)) = 0) ∧
    (∑ x : Site4D (cube4 L),
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0 x (su2AnisoWitnessConfig (L := L)) = -6) ∧
    (∑ x ∈ timeSliceSitesN (cube4 L) 0,
      plaqCubeCellField su2GaugeCarrier.wilsonPlaq x (su2AnisoWitnessConfig (L := L)) =
        (L : ℝ) ^ 3 - 2) ∧
    (linkMulDeltaAction su2GaugeCarrier.wilsonPlaq β (0, 0)
      Aperanton.ClayYangMillsDefs.su2NegOne (fun _ : Link4D (cube4 L) ↦ (1 : SU2Group)) = -24 * β) ∧
    (latFwdDiffStress su2GaugeCarrier.wilsonPlaq 0 0 (0 : Site4D (cube4 L))
      (su2AnisoWitnessConfig (L := L)) = 3 / 4) := by
  set Ua : Link4D (cube4 L) → SU2Group := su2AnisoWitnessConfig (L := L)
  set s : SU2Group → ℝ := su2GaugeCarrier.wilsonPlaq
  set e0 : Link4D (cube4 L) := (0, 0)
  have hs_one : s 1 = 2 := su2_wilsonPlaq_one_val
  have hs_neg : s Aperanton.ClayYangMillsDefs.su2NegOne = -2 := su2_wilsonPlaq_negOne_val
  have hs_inv : ∀ u : SU2Group, s u⁻¹ = s u := su2GaugeCarrier.wilsonPlaq_inv
  have hs_conj : ∀ g u : SU2Group, s (g * u * g⁻¹) = s u := su2GaugeCarrier.wilsonPlaq_conj
  have hUa_eq : Ua = linkMul e0 Aperanton.ClayYangMillsDefs.su2NegOne (fun _ ↦ 1) :=
    su2AnisoWitnessConfig_eq_linkMul L
  have h1ne0 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero_of_ge_two hL
  have hNge2 : ∀ μ : Fin 4, 2 ≤ cube4 L μ := fun _ ↦ hL
  have hcard6 : (linkStaplePlaquettes (cube4 L) e0).card = 6 :=
    card_linkStaplePlaquettes hNge2 e0
  -- Every staple plaquette of `e0 = (0, 0)` lies in `layerElectricPlaquettes (cube4 L) 0`
  -- and has `s (plaquetteHolonomy4D Ua p) = -2`.
  have hstaple_sub_elec0 : linkStaplePlaquettes (cube4 L) e0 ⊆ layerElectricPlaquettes (cube4 L) 0 := by
    intro p hp
    unfold linkStaplePlaquettes at hp
    rw [Finset.mem_filter] at hp
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    unfold layerElectricPlaquettes
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hp.2 with h1 | h2 | h3 | h4
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h1
      exact ⟨by rw [hx]; rfl, ha⟩
    · obtain ⟨_, hb⟩ := Prod.ext_iff.mp h2
      change b = 0 at hb
      subst hb
      exact absurd hab (Fin.not_lt_zero a)
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h3
      have hb0 : b ≠ 0 := by
        change a = 0 at ha
        subst ha
        exact (ne_of_lt hab).symm
      have hx0 : x 0 = 0 := by
        have h := congrFun hx 0
        simp only [shiftSite4D, Function.update_of_ne hb0.symm] at h
        exact h
      exact ⟨hx0, ha⟩
    · obtain ⟨_, hb⟩ := Prod.ext_iff.mp h4
      change b = 0 at hb
      subst hb
      exact absurd hab (Fin.not_lt_zero a)
  have hstaple_val : ∀ p ∈ linkStaplePlaquettes (cube4 L) e0,
      s (plaquetteHolonomy4D Ua p) = -2 := by
    intro p hp
    unfold linkStaplePlaquettes at hp
    rw [Finset.mem_filter] at hp
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    rcases hp.2 with h1 | h2 | h3 | h4
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h1
      have ha0 : a = 0 := ha
      subst ha0
      have hx0 : x = 0 := hx
      subst hx0
      have hb0 : b ≠ 0 := (ne_of_lt hab).symm
      have hne_sh : shiftSite4D (0 : Site4D (cube4 L)) b ≠ 0 := by
        intro h
        have hval := congrFun h b
        simp only [shiftSite4D, Function.update_self, Pi.zero_apply, zero_add] at hval
        exact h1ne0 hval
      rw [hUa_eq]
      unfold plaquetteHolonomy4D linkMul
      have h2' : ((shiftSite4D (0 : Site4D (cube4 L)) 0, b) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hb0 (Prod.ext_iff.mp h).2
      have h3' : ((shiftSite4D (0 : Site4D (cube4 L)) b, 0) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hne_sh (Prod.ext_iff.mp h).1
      have h4' : (((0 : Site4D (cube4 L)), b) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hb0 (Prod.ext_iff.mp h).2
      simp only [e0, h2', h3', h4', ↓reduceIte, mul_one, inv_one, hs_neg]
    · obtain ⟨_, hb⟩ := Prod.ext_iff.mp h2
      change b = 0 at hb
      subst hb
      exact absurd hab (Fin.not_lt_zero a)
    · obtain ⟨hx, ha⟩ := Prod.ext_iff.mp h3
      have ha0 : a = 0 := ha
      subst ha0
      have hb0 : b ≠ 0 := (ne_of_lt hab).symm
      have hx_ne0 : x ≠ 0 := by
        intro h
        subst h
        have hval := congrFun hx b
        simp only [shiftSite4D, Function.update_self, Pi.zero_apply, zero_add] at hval
        exact h1ne0 hval
      rw [hUa_eq]
      unfold plaquetteHolonomy4D linkMul
      have h1' : ((x, (0 : Fin 4)) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hx_ne0 (Prod.ext_iff.mp h).1
      have h2' : ((shiftSite4D x 0, b) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hb0 (Prod.ext_iff.mp h).2
      have h3' : ((shiftSite4D x b, (0 : Fin 4)) : Link4D (cube4 L)) = e0 :=
        Prod.ext hx rfl
      have h4' : ((x, b) : Link4D (cube4 L)) ≠ e0 :=
        fun h ↦ hb0 (Prod.ext_iff.mp h).2
      simp only [h1', h2', h3', h4', ↓reduceIte, one_mul, mul_one, inv_one]
      rw [hs_inv, hs_neg]
    · obtain ⟨_, hb⟩ := Prod.ext_iff.mp h4
      change b = 0 at hb
      subst hb
      exact absurd hab (Fin.not_lt_zero a)
  have hnon_staple_val : ∀ p : Plaquette4D (cube4 L),
      p ∉ linkStaplePlaquettes (cube4 L) e0 → s (plaquetteHolonomy4D Ua p) = 2 := by
    intro p hp
    rw [hUa_eq, plaquetteHolonomy4D_linkMul_of_not_mem_staple e0 _ _ hp]
    unfold plaquetteHolonomy4D
    simp only [mul_one, inv_one, hs_one]
  -- 5. Exact staple action change = -24 * β
  have hdelta : linkMulDeltaAction s β e0 Aperanton.ClayYangMillsDefs.su2NegOne
      (fun _ : Link4D (cube4 L) ↦ (1 : SU2Group)) = -24 * β := by
    unfold linkMulDeltaAction
    have hterm : ∀ p ∈ linkStaplePlaquettes (cube4 L) e0,
        s (plaquetteHolonomy4D (linkMul e0 Aperanton.ClayYangMillsDefs.su2NegOne (fun _ ↦ 1)) p) -
          s (plaquetteHolonomy4D (fun _ : Link4D (cube4 L) ↦ (1 : SU2Group)) p) = -4 := by
      intro p hp
      have h1 : s (plaquetteHolonomy4D (linkMul e0 Aperanton.ClayYangMillsDefs.su2NegOne (fun _ ↦ 1)) p) = -2 := by
        rw [← hUa_eq]; exact hstaple_val p hp
      have h2 : s (plaquetteHolonomy4D (fun _ : Link4D (cube4 L) ↦ (1 : SU2Group)) p) = 2 := by
        unfold plaquetteHolonomy4D; simp only [mul_one, inv_one, hs_one]
      rw [h1, h2]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard6, nsmul_eq_mul]
    ring
  -- Electric and magnetic slice sums on `Ua`
  have helec0 : layerElectricSum s 0 Ua = 6 * (L : ℝ) ^ 3 - 24 := by
    unfold layerElectricSum
    have hsplit : ∀ p ∈ layerElectricPlaquettes (cube4 L) 0,
        s (plaquetteHolonomy4D Ua p) =
          (2 : ℝ) + if p ∈ linkStaplePlaquettes (cube4 L) e0 then (-4 : ℝ) else 0 := by
      intro p _
      by_cases hp : p ∈ linkStaplePlaquettes (cube4 L) e0
      · simp only [hp, ↓reduceIte, hstaple_val p hp]; norm_num
      · simp only [hp, ↓reduceIte, hnon_staple_val p hp, add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
      card_layerElectricPlaquettes (cube4 L) 0, nsmul_eq_mul]
    have hite : (∑ p ∈ layerElectricPlaquettes (cube4 L) 0,
        if p ∈ linkStaplePlaquettes (cube4 L) e0 then (-4 : ℝ) else 0) = -24 := by
      rw [← Finset.sum_filter]
      have hfeq : (layerElectricPlaquettes (cube4 L) 0).filter
          (fun p ↦ p ∈ linkStaplePlaquettes (cube4 L) e0) = linkStaplePlaquettes (cube4 L) e0 := by
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp ↦ hstaple_sub_elec0 hp
      rw [hfeq, Finset.sum_const, hcard6, nsmul_eq_mul]
      norm_num
    rw [hite]
    change ((3 * (L * L * L) : ℕ) : ℝ) * 2 + -24 = _
    push_cast
    ring
  have helec_ne0 : ∀ t : ZMod (cube4 L 0), t ≠ 0 → layerElectricSum s t Ua = 6 * (L : ℝ) ^ 3 := by
    intro t ht
    unfold layerElectricSum
    have hall : ∀ p ∈ layerElectricPlaquettes (cube4 L) t, s (plaquetteHolonomy4D Ua p) = 2 := by
      intro p hp
      refine hnon_staple_val p fun hst ↦ ?_
      have hp0 := hstaple_sub_elec0 hst
      unfold layerElectricPlaquettes at hp hp0
      rw [Finset.mem_filter] at hp hp0
      exact ht (hp.2.1.symm.trans hp0.2.1)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, card_layerElectricPlaquettes (cube4 L) t,
      nsmul_eq_mul]
    change ((3 * (L * L * L) : ℕ) : ℝ) * 2 = _
    push_cast
    ring
  have hmag : ∀ t : ZMod (cube4 L 0), sliceMagneticSum s t Ua = 6 * (L : ℝ) ^ 3 := by
    intro t
    unfold sliceMagneticSum
    have hall : ∀ p ∈ PlaquetteSliceCumulant4D.slicePlaquettes (cube4 L) t, s (plaquetteHolonomy4D Ua p) = 2 := by
      intro p hp
      refine hnon_staple_val p fun hst ↦ ?_
      have hp0 := hstaple_sub_elec0 hst
      unfold PlaquetteSliceCumulant4D.slicePlaquettes at hp
      unfold layerElectricPlaquettes at hp0
      rw [Finset.mem_filter] at hp hp0
      exact hp.2.2 hp0.2.2
    rw [Finset.sum_congr rfl hall, Finset.sum_const,
      PlaquetteSliceCumulant4D.card_slicePlaquettes (N := cube4 L) t, nsmul_eq_mul]
    change ((3 * (L * L * L) : ℕ) : ℝ) * 2 = _
    push_cast
    ring
  -- 1. Slice `t = 0` sum of `T_{00}`
  have hslice0 : ∑ x ∈ timeSliceSitesN (cube4 L) 0,
      plaqStressTensorField s 0 0 x Ua = -6 := by
    rw [sum_timeSlice_plaqStress00 s hs_conj hs_inv, helec0, hmag, hmag, hs_one]
    ring
  -- 2. Slice `t ≠ 0` sum of `T_{00}`
  have hslice_ne0 : ∀ t : ZMod (cube4 L 0), t ≠ 0 →
      ∑ x ∈ timeSliceSitesN (cube4 L) t, plaqStressTensorField s 0 0 x Ua = 0 := by
    intro t ht
    rw [sum_timeSlice_plaqStress00 s hs_conj hs_inv t Ua, helec_ne0 t ht, hmag, hmag, hs_one]
    ring
  -- 3. Torus sum of `T_{00}`
  have htorus : ∑ x : Site4D (cube4 L), plaqStressTensorField s 0 0 x Ua = -6 := by
    rw [← sum_timeSliceSitesN_eq_univ (N := cube4 L)]
    rw [Finset.sum_eq_single (0 : ZMod (cube4 L 0))
      (fun t _ ht ↦ hslice_ne0 t ht) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    exact hslice0
  -- 4. Slice `t = 0` sum of `plaqCubeCellField`
  have hcube0 : ∑ x ∈ timeSliceSitesN (cube4 L) 0, plaqCubeCellField s x Ua = (L : ℝ) ^ 3 - 2 := by
    rw [sum_timeSlice_plaqCubeCellField s hs_conj hs_inv, helec0, hmag, hmag, hs_one]
    ring
  -- 6. Local forward difference at `x = 0, ν = 0` equals `3 / 4 ≠ 0`
  have hdiv0 : latFwdDiffStress s 0 0 (0 : Site4D (cube4 L)) Ua = 3 / 4 := by
    unfold latFwdDiffStress
    have hT0 : plaqStressTensorField s 0 0 (0 : Site4D (cube4 L)) Ua = -3 / 4 :=
      (plaqStressTensorField_su2AnisoWitnessConfig L hL).1
    have hT1 : plaqStressTensorField s 0 0 (shiftSite4D (0 : Site4D (cube4 L)) 0) Ua = 0 := by
      have havg_eq : ∀ {a b : Fin 4} (hab : a < b),
          cubePlanePlaqAvg s (shiftSite4D (0 : Site4D (cube4 L)) 0) Ua a b = 1 := by
        intro a b hab
        rw [cubePlanePlaqAvg_eq_four_faces s hs_conj _ Ua hab]
        have hhol : ∀ f : { η : Fin 4 → Bool // η a = false ∧ η b = false },
            s (plaquetteHolonomy4D Ua
              (cubeShiftSite (shiftSite4D (0 : Site4D (cube4 L)) 0) f.1, ⟨(a, b), hab⟩)) = 2 := by
          intro f
          refine hnon_staple_val _ fun hst ↦ ?_
          have hp0 := hstaple_sub_elec0 hst
          unfold layerElectricPlaquettes at hp0
          rw [Finset.mem_filter] at hp0
          have ha0 : a = 0 := hp0.2.2
          have hf0 : f.1 0 = false := by rw [← ha0]; exact f.2.1
          have ht0 : cubeShiftSite (shiftSite4D (0 : Site4D (cube4 L)) 0) f.1 0 = 0 := hp0.2.1
          simp only [cubeShiftSite, shiftSite4D, Function.update_self, Pi.zero_apply,
            hf0, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at ht0
          exact h1ne0 ht0
        have hcard : Fintype.card { η : Fin 4 → Bool // η a = false ∧ η b = false } = 4 := by
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
        simp_rw [hhol, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hs_one]
        norm_num
      rw [plaqStress00_eq_half_electric_sub_magnetic s hs_inv,
        havg_eq (by decide : (0 : Fin 4) < 1), havg_eq (by decide : (0 : Fin 4) < 2),
        havg_eq (by decide : (0 : Fin 4) < 3), havg_eq (by decide : (1 : Fin 4) < 2),
        havg_eq (by decide : (1 : Fin 4) < 3), havg_eq (by decide : (2 : Fin 4) < 3)]
      norm_num
    rw [hT1, hT0]
    norm_num
  exact ⟨hslice0, hslice_ne0, htorus, hcube0, hdelta, hdiv0⟩

end SU2Controls

/-! ## Part 6. Hypercubic parity elimination of odd-dimension operators (`O_{2k+1} = 0`, `O_5 = 0`)
and exact symmetric-difference quadratic cancellation (`O(a)` artifact elimination) -/

section HypercubicParity

/-- **Check 10 (`O_{2k+1} = 0`).** Any hypercubic-inversion-invariant scalar operator `O : V → ℝ`
on a real module `V` that is homogeneous of odd degree `2 * k + 1` vanishes identically (`O v = 0`),
eliminating all odd-dimension continuum Symanzik operators. -/
theorem hypercubic_parity_odd_vanishes {V : Type*} [AddCommGroup V] [Module ℝ V]
    (O : V → ℝ) (k : ℕ)
    (hinv : ∀ v : V, O (-v) = O v)
    (hhom : ∀ (t : ℝ) (v : V), O (t • v) = t ^ (2 * k + 1) * O v) (v : V) :
    O v = 0 := by
  have h1 : O ((-1 : ℝ) • v) = (-1 : ℝ) ^ (2 * k + 1) * O v := hhom (-1) v
  rw [neg_one_smul, hinv v, pow_add, pow_mul] at h1
  norm_num at h1
  linarith

/-- **Check 10 (`O_5 = 0` specialization).** Every hypercubic-inversion-invariant homogeneous
dimension-5 scalar operator on 4D field modes vanishes identically. -/
theorem hypercubic_O5_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (O₅ : V → ℝ)
    (hinv : ∀ v : V, O₅ (-v) = O₅ v)
    (hhom5 : ∀ (t : ℝ) (v : V), O₅ (t • v) = t ^ 5 * O₅ v) (v : V) :
    O₅ v = 0 :=
  hypercubic_parity_odd_vanishes O₅ 2 hinv (by simpa using hhom5) v

/-- **Symmetric lattice stress difference eliminates `O(a)` Taylor artifacts.** For every quadratic
polynomial `P(u) = c₀ + c₁ * (u - x) + c₂ * (u - x)^2` (`a ≠ 0`), the centered symmetric difference
`(P(x + a) - P(x - a)) / (2 * a)` equals the exact derivative `c₁` with zero `O(a)` remainder
(whereas the forward difference `(P(x + a) - P(x)) / a - c₁ = c₂ * a` carries an `O(a)` term). -/
theorem symDiff_quadratic_exact_and_fwdDiff_linear_defect (c₀ c₁ c₂ x a : ℝ) (ha : a ≠ 0) :
    let P : ℝ → ℝ := fun u ↦ c₀ + c₁ * (u - x) + c₂ * (u - x) ^ 2
    (P (x + a) - P (x - a)) / (2 * a) = c₁ ∧
      (P (x + a) - P x) / a - c₁ = c₂ * a := by
  dsimp only
  constructor <;> { field_simp [ha]; ring }

end HypercubicParity

end

end Aperanton.LatticeStressSliceAndWard4D

#print axioms Aperanton.LatticeStressSliceAndWard4D.hypercubic_parity_odd_vanishes
#print axioms Aperanton.LatticeStressSliceAndWard4D.hypercubic_O5_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.symDiff_quadratic_exact_and_fwdDiff_linear_defect

#print axioms Aperanton.LatticeStressSliceAndWard4D.timeSliceSitesN_cube4_eq
#print axioms Aperanton.LatticeStressSliceAndWard4D.card_layerElectricPlaquettes
#print axioms Aperanton.LatticeStressSliceAndWard4D.electricPlaqSum_add_magneticPlaqSum
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_layerElectricSum
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_sliceMagneticSum
#print axioms Aperanton.LatticeStressSliceAndWard4D.plaqStress00_eq_half_electric_sub_magnetic
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_timeSlice_plaqStress00
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_timeSlice_plaqCubeCellField
#print axioms Aperanton.LatticeStressSliceAndWard4D.hasDerivAt_symLayerAction4D_aniso_eq_stress00_slice
#print axioms Aperanton.LatticeStressSliceAndWard4D.hasDerivAt_exp_symLayerAction4D_aniso
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_symLayerAction4D_eq_anisoWilsonAction4D
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_symLayerAction4D_diag_eq_wilsonAction4D
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_torus_plaqStress00
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_torus_plaqStressDiag
#print axioms Aperanton.LatticeStressSliceAndWard4D.hasDerivAt_log_anisoWilsonPartition4D_stress00
#print axioms Aperanton.LatticeStressSliceAndWard4D.hasDerivAt_anisoWilsonExpect4D_cov_stress00
#print axioms Aperanton.LatticeStressSliceAndWard4D.hasDerivAt_anisoWilsonExpect4D_cube4_stress00
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_latFwdDiffStress_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_latFwdDivStress_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_latSymDiffStress_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.sum_latSymDivStress_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_latFwdDiffStress_mul
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_latFwdDivStress_mul
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_latSymDivStress_mul
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_latDivStress_mul_shiftInv_eq_zero
#print axioms Aperanton.LatticeStressSliceAndWard4D.card_linkStaplePlaquettes
#print axioms Aperanton.LatticeStressSliceAndWard4D.plaquetteHolonomy4D_linkMul_of_not_mem_staple
#print axioms Aperanton.LatticeStressSliceAndWard4D.wilsonBoltzmann4D_linkMul_eq
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_linkMul_schwingerDyson
#print axioms Aperanton.LatticeStressSliceAndWard4D.ymExpect4D_linkMul_schwingerDyson_infinitesimal
#print axioms Aperanton.LatticeStressSliceAndWard4D.su2AnisoWitnessConfig_eq_linkMul
#print axioms Aperanton.LatticeStressSliceAndWard4D.kat_su2Aniso_slice_torus_staple_and_div
