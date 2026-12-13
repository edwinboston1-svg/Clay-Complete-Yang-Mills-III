/-
  Uniform Directional Toron Symmetry versus Non-Abelian Centre Rigidity, Finite-Metric Matrix
  Inverse Exponential Decay, and Small-Field Swap-Defect Wrapping Cancellation in Four Dimensions
  (`Aperanton.ToronRigidityAndGraphCombesThomas4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY PHOTONS CARRY FOUR CONTINUOUS TORON ZERO MODES ON A FOUR-TORUS WHILE
  GLUONS LOCK DIRECTIONAL SHIFTS TO THE FINITE CENTRE, AND HOW BANDED COERCIVITY CANCELS BULK VOLUME
  =====================================================================================================

  Why does four-dimensional compact `U(1)` lattice electromagnetism (`G = Circle`) admit continuous
  global directional phase rotations on every four-torus, whereas non-abelian Yang–Mills gauge fields
  with a compact connected simple gauge group `G` (`SU(N)`, `Sp(r)`, `Spin(n)`, `G_2`, `F_4`, `E_6`,
  `E_7`, `E_8`) lock global directional shifts down to the finite discrete group `Z(G)^4`?

  1. CONTINUOUS `(S^1)^4` GLOBAL TORON INVARIANCE AND ALL-CHARGE POLYAKOV CANCELLATION (`TRG1`):
     Multiplying every lattice bond `e = (x, μ)` in direction `μ ∈ Fin 4` on the left by a spatially
     uniform group element `z μ ∈ G`:
       `globalToronShift4D z U (x, μ) = z μ * U (x, μ)`
     defines a measure-preserving homeomorphism of `(Link4D N → G, linkHaar4D G N)` for every compact
     group `G` (`measurePreserving_globalToronShift4D`). Whenever every `z μ` belongs to the group
     centre `Subgroup.center G`, the factors `z μ` and `(z μ)⁻¹` on opposite sides of every square
     plaquette `p = (x, μ, ν)` commute past the transverse links and cancel identically, preserving
     `plaquetteHolonomy4D`, `wilsonBoltzmann4D s β`, and every expectation `ymExpect4D G s β N` while
     multiplying the winding Polyakov holonomy `polyakovLoop4D U x μ` around axis `μ` by `(z μ)^(N μ)`
     (`center_toron_wilson_and_ymExpect4D_inv`).
     When `G` is commutative (`[CommGroup G]`), *every* directional tuple `z : Fin 4 → G` is central
     (`commGroup_toron_wilson_and_ymExpect4D_inv`). On `G = Circle` (four-dimensional `U(1)` lattice
     electromagnetism), divisibility of `Circle` supplies for *every* positive integer electric charge
     `k ≥ 1` and *every* torus circumference `N μ ≥ 1` a uniform phase `ζ = exp(i π / (k N μ))` with
     `(ζ^(N μ))^k = -1`, forcing `ymExpect4D Circle s β N (fun U ↦ Re((polyakovLoop4D U x μ)^k)) = 0`
     across all couplings `β : ℝ` (`circle_polyakovLoop4D_ymExpect4D_eq_zero`) — including even charges
     `k = 2, 3, ...` that are neutral under finite `Z_N` centres!

  2. EXACT TWO-SIDED NON-ABELIAN CENTRE RIGIDITY ON THE GLOBAL WILSON ACTION (`TRG2`):
     For any group `G` carrying a faithful unitary representation `F : FaithfulGaugeCarrier G d` on any
     four-dimensional periodic grid `N` (`[∀ α, NeZero (N α)]`) at any nonzero coupling `β ≠ 0`,
     `globalToronShift4D z` preserves the global action `wilsonAction4D F.wilsonPlaq β` (equivalently,
     `wilsonBoltzmann4D F.wilsonPlaq β`) across all link configurations **if and only if**
     `z μ ∈ Subgroup.center G` for every direction `μ : Fin 4`
     (`faithfulCarrier_wilsonAction4D_toron_inv_iff_center`). Evaluating on a spatially uniform flat
     connection `U (x, α) = c α` (`∀ q, plaquetteHolonomy4D U q = 1`) concentrates the entire global
     action drop onto the single commutator `[z μ, g]`. Consequently, on every compact connected simple
     Lie group `(G, L)` at `β > 0`, simplicity of `G ⧸ Subgroup.center G` yields a globally flat vacuum
     configuration `U` whose Boltzmann weight strictly drops under a uniform directional shift
     (`simpleLie_exists_wilsonBoltzmann4D_toron_drop`), collapsing `(S^1)^4` to finite `Z(G)^4`!

  3. FINITE-METRIC BANDED MATRIX INVERSE EXPONENTIAL DECAY (`TRG3`):
     On any finite index type `I` (such as `Site4D N`, `Link4D N`, or intra-block fluctuation fibres)
     equipped with a symmetric pseudometric `distFn` and a coercive real matrix `A`
     (`δ * ∑ (v i)² ≤ quadFormMat A v`, `0 < δ`) of interaction range `R ≥ 0` and off-diagonal
     row/column `ℓ¹` ceiling `K`, exponential conjugation by `exp(γ * (distFn i y - distFn j y))`
     retains coercivity `≥ δ / 2` whenever `(exp(γ * R) - 1) * K ≤ δ / 2`, proving `IsUnit A.det` and
     `|(A⁻¹) x y| ≤ (2 / δ) * exp(-γ * distFn x y)` (`matrix_inv_exp_decay_of_coercive_banded`).

  4. SMALL-FIELD DECOUPLED-TO-COUPLED INTERPOLATION FOR `swapDefect4D` (`TRG4`):
     Interpolating on `t ∈ [0, 1]` from factorized cell integrals `(z₀^(8 L_c^4), z₀^(16 L_c^4))` (whose
     baseline volume log-difference `2 * log(z₀^(8 L_c^4)) - log(z₀^(16 L_c^4))` vanishes identically!)
     to positive small-field integrals `(Z_h 1, Z_f 1)` satisfying
     `wilsonPartition4D G s β (boxHalf4D L_c) ≤ exp(δ_lf) * Z_h 1` and
     `Z_f 1 ≤ wilsonPartition4D G s β (boxFull4D L_c)` bounds the full lattice swap defect by
     `swapDefect4D G s β L_c ≤ 2 * δ_lf + 16 * L_c^4 * ε_wrap`
     (`swapDefect4D_le_of_smallField_decoupled_interpolation`), where the wrapping term
     `16 * L^4 * C₀ * exp(-γ * L)` tends to `0` as `L → +∞` for every `γ > 0`
     (`quartic_mul_exp_neg_tendsto_zero`).
-/
import Aperanton.EventuallyUnboundedColdSimplyConnected4D
import Aperanton.BalabanMultiscaleDescent4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.ToronRigidityAndGraphCombesThomas4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.EventuallyUnboundedColdSimplyConnected4D
open Aperanton.BalabanMultiscaleDescent4D

noncomputable section

/-!
## Step 1: Uniform Directional Toron Shifts, Central Invariance, and `U(1)` All-Charge Polyakov Cancellation (`TRG1`)

Multiplying every link `(x, μ)` on the left by `z μ` preserves `linkHaar4D G N`. Whenever every `z μ`
is central, `plaquetteHolonomy4D`, `wilsonBoltzmann4D`, and `ymExpect4D` are invariant while the winding
Polyakov loop around axis `μ` picks up `(z μ)^(N μ)`. On `Circle`, every `z` is central and every
positive integer charge `k ≥ 1` has vanishing Polyakov expectation at all `β` and `N`.
-/

section GlobalToronAndPolyakov

/-- Uniform directional link shift multiplying each bond `(x, μ)` on the left by `z μ ∈ G`. -/
def globalToronShift4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (z : Fin 4 → G) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ z e.2 * U e

@[simp]
theorem globalToronShift4D_apply {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (z : Fin 4 → G) (U : Link4D N → G) (e : Link4D N) :
    globalToronShift4D z U e = z e.2 * U e := rfl

@[simp]
theorem globalToronShift4D_one {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) :
    globalToronShift4D (1 : Fin 4 → G) U = U := by
  ext e
  simp [globalToronShift4D]

theorem globalToronShift4D_mul {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (z₁ z₂ : Fin 4 → G) (U : Link4D N → G) :
    globalToronShift4D z₁ (globalToronShift4D z₂ U) = globalToronShift4D (z₁ * z₂) U := by
  ext e
  simp [globalToronShift4D, mul_assoc]

/-- Homeomorphism of `Link4D N → G` induced by `globalToronShift4D z`. -/
def globalToronHomeomorph4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (z : Fin 4 → G) : (Link4D N → G) ≃ₜ (Link4D N → G) where
  toFun := globalToronShift4D z
  invFun := globalToronShift4D z⁻¹
  left_inv U := by
    rw [globalToronShift4D_mul, inv_mul_cancel, globalToronShift4D_one]
  right_inv U := by
    rw [globalToronShift4D_mul, mul_inv_cancel, globalToronShift4D_one]
  continuous_toFun := continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
  continuous_invFun := continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

/-- Iterated forward lattice translation `x + m e_μ` along axis `μ` on `Site4D N`. -/
def shiftSiteIter4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : ℕ → Site4D N
  | 0 => x
  | m + 1 => shiftSite4D (shiftSiteIter4D x μ m) μ

/-- Ordered product of `m` consecutive forward links along axis `μ` starting at `x : Site4D N`. -/
def polyakovChain4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) : ℕ → G
  | 0 => 1
  | m + 1 => polyakovChain4D U x μ m * U (shiftSiteIter4D x μ m, μ)

/-- Winding Polyakov holonomy `∏_{m=0}^{N μ - 1} U(x + m e_μ, μ)` around axis `μ` of `Site4D N`. -/
def polyakovLoop4D {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (μ : Fin 4) : G :=
  polyakovChain4D U x μ (N μ)

private lemma polyakovChain4D_globalToronShift4D_of_center
    {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {z : Fin 4 → G} {μ : Fin 4} (hzμ : z μ ∈ Subgroup.center G)
    (U : Link4D N → G) (x : Site4D N) :
    ∀ m : ℕ, polyakovChain4D (globalToronShift4D z U) x μ m = (z μ) ^ m * polyakovChain4D U x μ m
  | 0 => by simp [polyakovChain4D]
  | m + 1 => by
    simp only [polyakovChain4D, globalToronShift4D_apply,
      polyakovChain4D_globalToronShift4D_of_center hzμ U x m, pow_succ]
    have hc := Subgroup.mem_center_iff.mp hzμ (polyakovChain4D U x μ m)
    calc (z μ) ^ m * polyakovChain4D U x μ m * (z μ * U (shiftSiteIter4D x μ m, μ))
        = (z μ) ^ m * (polyakovChain4D U x μ m * z μ) * U (shiftSiteIter4D x μ m, μ) := by group
      _ = (z μ) ^ m * (z μ * polyakovChain4D U x μ m) * U (shiftSiteIter4D x μ m, μ) := by rw [← hc]
      _ = (z μ) ^ m * z μ * (polyakovChain4D U x μ m * U (shiftSiteIter4D x μ m, μ)) := by group

/-- **TRG1a (`measurePreserving_globalToronShift4D`):**
    `globalToronShift4D z` preserves the normalized 4D product Haar measure `linkHaar4D G N` for every
    compact topological group `G` and directional tuple `z : Fin 4 → G`. -/
theorem measurePreserving_globalToronShift4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)] (z : Fin 4 → G) :
    MeasurePreserving (globalToronShift4D z) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (globalToronShift4D z : (Link4D N → G) → (Link4D N → G)) :=
    (globalToronHomeomorph4D G (N := N) z).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (globalToronShift4D z) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ (fun u : G ↦ z e.2 * u) ⁻¹' (s e)) := by
    ext U
    simp [globalToronShift4D]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e : MeasurePreserving (fun u : G ↦ z e.2 * u) (probHaar G) (probHaar G) :=
    ⟨measurable_const_mul (z e.2), probHaar_mul_left G (z e.2)⟩
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

private lemma plaquetteHolonomy4D_globalToronShift4D_of_center_aux
    {G : Type*} [Group G] {N : Fin 4 → ℕ}
    {z : Fin 4 → G} (hz : ∀ μ : Fin 4, z μ ∈ Subgroup.center G)
    (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (globalToronShift4D z U) p = plaquetteHolonomy4D U p := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, _⟩⟩
  unfold plaquetteHolonomy4D globalToronShift4D
  dsimp only
  have hcμ := Subgroup.mem_center_iff.mp (hz μ)
  have hcν := Subgroup.mem_center_iff.mp (hz ν)
  have hcμ_inv := Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (hz μ))
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
  calc z μ * U (x, μ) * (z ν * U (shiftSite4D x μ, ν)) *
          ((U (shiftSite4D x ν, μ))⁻¹ * (z μ)⁻¹) * ((U (x, ν))⁻¹ * (z ν)⁻¹)
      = (U (x, μ) * z μ) * (z ν * U (shiftSite4D x μ, ν)) *
          ((z μ)⁻¹ * (U (shiftSite4D x ν, μ))⁻¹) * ((U (x, ν))⁻¹ * (z ν)⁻¹) := by
          rw [hcμ (U (x, μ)), hcμ_inv (U (shiftSite4D x ν, μ))⁻¹]
    _ = U (x, μ) * (z ν * (z μ * U (shiftSite4D x μ, ν))) *
          ((z μ)⁻¹ * (U (shiftSite4D x ν, μ))⁻¹) * ((U (x, ν))⁻¹ * (z ν)⁻¹) := by
          have hcomm_z : z μ * z ν = z ν * z μ := (hcμ (z ν)).symm
          simp only [mul_assoc]
          rw [← mul_assoc (z μ) (z ν), hcomm_z, mul_assoc (z ν)]
    _ = U (x, μ) * (z ν * (U (shiftSite4D x μ, ν) * z μ)) *
          ((z μ)⁻¹ * (U (shiftSite4D x ν, μ))⁻¹) * ((U (x, ν))⁻¹ * (z ν)⁻¹) := by
          rw [hcμ (U (shiftSite4D x μ, ν))]
    _ = U (x, μ) * (z ν * (U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹)) *
          ((U (x, ν))⁻¹ * (z ν)⁻¹) := by
          group
    _ = U (x, μ) * ((U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹) * z ν) *
          ((U (x, ν))⁻¹ * (z ν)⁻¹) := by
          rw [← hcν (U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹)]
    _ = U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ *
          (z ν * (U (x, ν))⁻¹ * (z ν)⁻¹) := by
          group
    _ = U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
          rw [← hcν (U (x, ν))⁻¹, mul_inv_cancel_right]

/-- **TRG1b (`center_toron_wilson_and_ymExpect4D_inv`):**
    Whenever `z μ ∈ Subgroup.center G` for every direction `μ : Fin 4`, `globalToronShift4D z` leaves
    every plaquette holonomy, every Wilson Boltzmann weight, and every lattice expectation `ymExpect4D`
    unchanged while multiplying `polyakovLoop4D U x μ` by `(z μ) ^ (N μ)`. -/
theorem center_toron_wilson_and_ymExpect4D_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)]
    {z : Fin 4 → G} (hz : ∀ μ : Fin 4, z μ ∈ Subgroup.center G)
    (s : G → ℝ) (β : ℝ) (F : (Link4D N → G) → ℝ) :
    (∀ (U : Link4D N → G) (p : Plaquette4D N),
      plaquetteHolonomy4D (globalToronShift4D z U) p = plaquetteHolonomy4D U p) ∧
    (∀ U : Link4D N → G,
      wilsonBoltzmann4D s β (globalToronShift4D z U) = wilsonBoltzmann4D s β U) ∧
    (∀ (U : Link4D N → G) (x : Site4D N) (μ : Fin 4),
      polyakovLoop4D (globalToronShift4D z U) x μ = (z μ) ^ (N μ) * polyakovLoop4D U x μ) ∧
    ymExpect4D G s β N (fun U ↦ F (globalToronShift4D z U)) = ymExpect4D G s β N F := by
  have hplaq : ∀ (U : Link4D N → G) (p : Plaquette4D N),
      plaquetteHolonomy4D (globalToronShift4D z U) p = plaquetteHolonomy4D U p :=
    plaquetteHolonomy4D_globalToronShift4D_of_center_aux hz
  have hboltz : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β (globalToronShift4D z U) = wilsonBoltzmann4D s β U := fun U ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ congrArg s (hplaq U p)
  have hpoly : ∀ (U : Link4D N → G) (x : Site4D N) (μ : Fin 4),
      polyakovLoop4D (globalToronShift4D z U) x μ = (z μ) ^ (N μ) * polyakovLoop4D U x μ :=
    fun U x μ ↦ polyakovChain4D_globalToronShift4D_of_center (hz μ) U x (N μ)
  refine ⟨hplaq, hboltz, hpoly, ?_⟩
  unfold ymExpect4D
  congr 1
  set me := (globalToronHomeomorph4D G (N := N) z).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_globalToronShift4D G N z
  conv_rhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β U * F (globalToronShift4D z U) =
    wilsonBoltzmann4D s β (globalToronShift4D z U) * F (globalToronShift4D z U)
  rw [hboltz U]

/-- **TRG1c (`commGroup_toron_wilson_and_ymExpect4D_inv`):**
    On any compact commutative topological group `G` (in particular `G = Circle` for four-dimensional
    `U(1)` lattice electromagnetism), *every* directional tuple `z : Fin 4 → G` preserves all plaquette
    holonomies, `wilsonBoltzmann4D`, and `ymExpect4D` while multiplying `polyakovLoop4D U x μ` by
    `(z μ) ^ (N μ)`. -/
theorem commGroup_toron_wilson_and_ymExpect4D_inv
    (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)]
    (z : Fin 4 → G) (s : G → ℝ) (β : ℝ) (F : (Link4D N → G) → ℝ) :
    (∀ (U : Link4D N → G) (p : Plaquette4D N),
      plaquetteHolonomy4D (globalToronShift4D z U) p = plaquetteHolonomy4D U p) ∧
    (∀ U : Link4D N → G,
      wilsonBoltzmann4D s β (globalToronShift4D z U) = wilsonBoltzmann4D s β U) ∧
    (∀ (U : Link4D N → G) (x : Site4D N) (μ : Fin 4),
      polyakovLoop4D (globalToronShift4D z U) x μ = (z μ) ^ (N μ) * polyakovLoop4D U x μ) ∧
    ymExpect4D G s β N (fun U ↦ F (globalToronShift4D z U)) = ymExpect4D G s β N F :=
  center_toron_wilson_and_ymExpect4D_inv G N
    (fun μ ↦ Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g (z μ)) s β F

/-- **TRG1d (`circle_polyakovLoop4D_ymExpect4D_eq_zero`):**
    In four-dimensional `U(1)` lattice gauge theory (`G = Circle`), continuous `(S^1)^4` toron
    invariance forces the expectation of the real part of `(polyakovLoop4D U x μ) ^ k` to vanish
    identically for **every** positive integer charge `k ≥ 1`, **every** periodic grid `N`, **every**
    plaquette weight `s`, and **every** coupling `β : ℝ`! -/
theorem circle_polyakovLoop4D_ymExpect4D_eq_zero
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)]
    (s : Circle → ℝ) (β : ℝ) (x : Site4D N) (μ : Fin 4)
    {k : ℕ} (hk : 0 < k) :
    ymExpect4D Circle s β N
      (fun U ↦ (((polyakovLoop4D U x μ) ^ k : Circle) : ℂ).re) = 0 := by
  let m : ℕ := k * N μ
  have hm_ne : m ≠ 0 := Nat.mul_ne_zero hk.ne' (NeZero.ne (N μ))
  let θ : ℝ := Real.pi / (m : ℝ)
  let ζ : Circle := ⟨Complex.exp (↑θ * Complex.I),
    Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact Complex.norm_exp_ofReal_mul_I θ)⟩
  have hcoe_pow : ∀ n : ℕ, ((ζ ^ n : Circle) : ℂ) = (ζ : ℂ) ^ n := fun n ↦ by
    induction n with
    | zero => exact Circle.coe_one
    | succ n ih => rw [pow_succ, pow_succ, Circle.coe_mul, ih]
  have hζ_pow : ζ ^ (k * N μ) = (-1 : Circle) := by
    apply Subtype.ext
    rw [hcoe_pow (k * N μ), Circle.coe_neg, Circle.coe_one]
    change (Complex.exp (↑θ * Complex.I)) ^ m = -1
    rw [← Complex.exp_nat_mul]
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have harg : (m : ℂ) * (↑θ * Complex.I) = ↑Real.pi * Complex.I := by
      dsimp [θ]
      push_cast
      field_simp [hm_c]
    rw [harg, Complex.exp_pi_mul_I]
  let z : Fin 4 → Circle := fun α ↦ if α = μ then ζ else 1
  let F : (Link4D N → Circle) → ℝ :=
    fun U ↦ (((polyakovLoop4D U x μ) ^ k : Circle) : ℂ).re
  obtain ⟨_, _, hpoly, hexp⟩ := commGroup_toron_wilson_and_ymExpect4D_inv Circle N z s β F
  have hF_neg : (fun U ↦ F (globalToronShift4D z U)) = fun U ↦ -F U := by
    ext U
    dsimp only [F]
    rw [hpoly U x μ]
    have hzμ : z μ = ζ := by simp [z]
    rw [hzμ, mul_pow, ← pow_mul, mul_comm (N μ) k, hζ_pow, neg_one_mul, Circle.coe_neg,
      Complex.neg_re]
  rw [hF_neg] at hexp
  have hexp_neg : ymExpect4D Circle s β N (fun U ↦ -F U) = -ymExpect4D Circle s β N F := by
    unfold ymExpect4D
    have hfun : (fun U : Link4D N → Circle ↦ wilsonBoltzmann4D s β U * -F U) =
        fun U ↦ -(wilsonBoltzmann4D s β U * F U) := by
      ext U; ring
    rw [hfun, integral_neg, neg_div]
  linarith

end GlobalToronAndPolyakov

/-!
## Step 2: Exact Two-Sided Non-Abelian Centre Rigidity on the Global Wilson Action (`TRG2`)

For any faithful unitary carrier `F : FaithfulGaugeCarrier G d` at nonzero coupling `β ≠ 0`, global
invariance of `wilsonAction4D F.wilsonPlaq β` (or `wilsonBoltzmann4D F.wilsonPlaq β`) under
`globalToronShift4D z` holds **if and only if** `∀ μ : Fin 4, z μ ∈ Subgroup.center G`. On every compact
connected simple Lie group `(G, L)` at `β > 0`, a uniform directional shift strictly lowers the global
Boltzmann weight of a flat vacuum configuration.
-/

section NonAbelianCentreRigidity

private lemma faithful_wilsonPlaq_eq_dim_iff
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq g = (d : ℝ) ↔ g = 1 := by
  constructor
  · intro hchar
    have hplaq : F.wilsonPlaq g = charPlaq G F.rep g := rfl
    rw [hplaq] at hchar
    have hdef := two_deficit_eq F.rep 1 g
    rw [inv_one, one_mul, hchar, sub_self, mul_zero] at hdef
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hdef.symm
    have hρ1 : F.rep.ρ g = 1 := by
      ext i j
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Complex.normSq_nonneg _).mp (houter i (Finset.mem_univ i))
      rw [← F.rep.ρ_one]
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j)))
    exact F.faithful (hρ1.trans F.rep.ρ_one.symm)
  · rintro rfl
    exact charPlaq_one_dim F.rep

private lemma plaquetteHolonomy4D_constAxis_eq_one
    {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (ν : Fin 4) (w : G) (q : Plaquette4D N) :
    plaquetteHolonomy4D (fun e : Link4D N ↦ if e.2 = ν then w else 1) q = 1 := by
  rcases q with ⟨y, ⟨⟨α, γ⟩, hαγ⟩⟩
  have hne : α ≠ γ := ne_of_lt hαγ
  unfold plaquetteHolonomy4D
  dsimp only
  by_cases hα : α = ν
  · have hγ : γ ≠ ν := fun h ↦ hne (hα.trans h.symm)
    simp only [hα, hγ, ↓reduceIte]
    group
  · by_cases hγ : γ = ν
    · simp only [hα, hγ, ↓reduceIte]
      group
    · simp only [hα, hγ, ↓reduceIte]
      group

private lemma plaquetteHolonomy4D_eq_one_of_wilsonAction4D_eq_flat
    {G : Type*} [Group G] [TopologicalSpace G]
    {N : Fin 4 → ℕ} [∀ α, NeZero (N α)]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {β : ℝ} (hβ : β ≠ 0)
    {U V : Link4D N → G} (hflat : ∀ q : Plaquette4D N, plaquetteHolonomy4D U q = 1)
    (hact : wilsonAction4D F.wilsonPlaq β V = wilsonAction4D F.wilsonPlaq β U)
    (p : Plaquette4D N) :
    plaquetteHolonomy4D V p = 1 := by
  unfold wilsonAction4D at hact
  have hsum_eq := mul_left_cancel₀ hβ hact
  have hrhs : (∑ q : Plaquette4D N, F.wilsonPlaq (plaquetteHolonomy4D U q)) =
      ∑ _q : Plaquette4D N, (d : ℝ) :=
    Finset.sum_congr rfl fun q _ ↦ by
      rw [hflat q]
      exact (faithful_wilsonPlaq_eq_dim_iff F 1).mpr rfl
  rw [hrhs] at hsum_eq
  have hdiff0 : (∑ q : Plaquette4D N,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V q))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hnn : ∀ q ∈ (Finset.univ : Finset (Plaquette4D N)),
      0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V q) := fun q _ ↦
    sub_nonneg.mpr ((le_abs_self _).trans (abs_charPlaq_le_dim G F.rep _))
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 p (Finset.mem_univ p)
  exact (faithful_wilsonPlaq_eq_dim_iff F _).mp (sub_eq_zero.mp hp0).symm

/-- **TRG2a (`faithfulCarrier_wilsonAction4D_toron_inv_iff_center`):**
    On any four-dimensional periodic grid `N` (`[∀ α, NeZero (N α)]`) with any faithful unitary gauge
    carrier `F : FaithfulGaugeCarrier G d` at nonzero coupling `β ≠ 0`, `globalToronShift4D z` preserves
    `wilsonAction4D F.wilsonPlaq β` (and equivalently `wilsonBoltzmann4D F.wilsonPlaq β`) across all link
    configurations **if and only if** `∀ μ : Fin 4, z μ ∈ Subgroup.center G`! -/
theorem faithfulCarrier_wilsonAction4D_toron_inv_iff_center
    {G : Type*} [Group G] [TopologicalSpace G]
    {N : Fin 4 → ℕ} [∀ α, NeZero (N α)]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β : ℝ} (hβ : β ≠ 0) (z : Fin 4 → G) :
    ((∀ U : Link4D N → G,
        wilsonAction4D F.wilsonPlaq β (globalToronShift4D z U) =
          wilsonAction4D F.wilsonPlaq β U) ↔
      (∀ μ : Fin 4, z μ ∈ Subgroup.center G)) ∧
    ((∀ U : Link4D N → G,
        wilsonBoltzmann4D F.wilsonPlaq β (globalToronShift4D z U) =
          wilsonBoltzmann4D F.wilsonPlaq β U) ↔
      (∀ μ : Fin 4, z μ ∈ Subgroup.center G)) := by
  have hact_iff :
      (∀ U : Link4D N → G,
        wilsonAction4D F.wilsonPlaq β (globalToronShift4D z U) =
          wilsonAction4D F.wilsonPlaq β U) ↔
      (∀ μ : Fin 4, z μ ∈ Subgroup.center G) := by
    constructor
    · intro hinv μ
      rw [Subgroup.mem_center_iff]
      intro g
      by_cases hμ0 : μ = 0
      · subst hμ0
        let U : Link4D N → G := fun e ↦ if e.2 = 1 then (z 1)⁻¹ * g else 1
        let p₀ : Plaquette4D N := ((0 : Site4D N), ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩)
        have hflat : ∀ q : Plaquette4D N, plaquetteHolonomy4D U q = 1 :=
          plaquetteHolonomy4D_constAxis_eq_one 1 ((z 1)⁻¹ * g)
        have hp1 := plaquetteHolonomy4D_eq_one_of_wilsonAction4D_eq_flat F hβ hflat (hinv U) p₀
        have hpZ : plaquetteHolonomy4D (globalToronShift4D z U) p₀ =
            z 0 * g * (z 0)⁻¹ * g⁻¹ := by
          unfold plaquetteHolonomy4D globalToronShift4D
          have h01 : ((0 : Fin 4) = 1) = False := by decide
          simp only [U, p₀, h01, ↓reduceIte]
          group
        rw [hpZ] at hp1
        calc g * z 0 = 1 * (g * z 0) := (one_mul _).symm
          _ = (z 0 * g * (z 0)⁻¹ * g⁻¹) * (g * z 0) := by rw [hp1]
          _ = z 0 * g := by group
      · have h0lt : (0 : Fin 4) < μ := Nat.pos_of_ne_zero fun hv ↦ hμ0 (Fin.ext hv)
        let U : Link4D N → G := fun e ↦ if e.2 = 0 then (z 0)⁻¹ * g else 1
        let p₀ : Plaquette4D N := ((0 : Site4D N), ⟨((0 : Fin 4), μ), h0lt⟩)
        have hflat : ∀ q : Plaquette4D N, plaquetteHolonomy4D U q = 1 :=
          plaquetteHolonomy4D_constAxis_eq_one 0 ((z 0)⁻¹ * g)
        have hp1 := plaquetteHolonomy4D_eq_one_of_wilsonAction4D_eq_flat F hβ hflat (hinv U) p₀
        have hpZ : plaquetteHolonomy4D (globalToronShift4D z U) p₀ =
            g * z μ * g⁻¹ * (z μ)⁻¹ := by
          unfold plaquetteHolonomy4D globalToronShift4D
          simp only [U, p₀, hμ0, ↓reduceIte]
          group
        rw [hpZ] at hp1
        calc g * z μ = (g * z μ * g⁻¹ * (z μ)⁻¹) * (z μ * g) := by group
          _ = z μ * g := by rw [hp1, one_mul]
    · intro hz U
      unfold wilsonAction4D
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦
        congrArg F.wilsonPlaq (plaquetteHolonomy4D_globalToronShift4D_of_center_aux hz U p)
  refine ⟨hact_iff, ?_⟩
  rw [← hact_iff]
  constructor
  · intro hboltz U
    exact Real.exp_injective (hboltz U)
  · intro hact U
    unfold wilsonBoltzmann4D
    rw [hact U]

/-- **TRG2b (`simpleLie_exists_wilsonBoltzmann4D_toron_drop`):**
    For every compact connected simple Lie group `(G, L)`, faithful unitary carrier
    `F : FaithfulGaugeCarrier G d`, four-dimensional periodic grid `N` (`[∀ α, NeZero (N α)]`), and
    positive coupling `0 < β`, there exists a globally flat gauge configuration `U`
    (`∀ q, plaquetteHolonomy4D U q = 1`) and a uniform directional shift `z : Fin 4 → G` that strictly
    lowers both `wilsonAction4D F.wilsonPlaq β` and `wilsonBoltzmann4D F.wilsonPlaq β`! -/
theorem simpleLie_exists_wilsonBoltzmann4D_toron_drop
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β : ℝ} (hβ : 0 < β) :
    0 < killingRatio L ∧
    ∃ (z : Fin 4 → G) (U : Link4D N → G),
      (∀ q : Plaquette4D N, plaquetteHolonomy4D U q = 1) ∧
      wilsonAction4D F.wilsonPlaq β (globalToronShift4D z U) <
        wilsonAction4D F.wilsonPlaq β U ∧
      wilsonBoltzmann4D F.wilsonPlaq β (globalToronShift4D z U) <
        wilsonBoltzmann4D F.wilsonPlaq β U := by
  have hex_pair : ∃ g₀ h : G, g₀ * h ≠ h * g₀ := by
    by_contra hall
    apply F.not_mul_comm
    intro g h
    by_contra hne
    exact hall ⟨g, h, hne⟩
  obtain ⟨g₀, h, hne_comm⟩ := hex_pair
  let z : Fin 4 → G := fun _ ↦ g₀
  let U : Link4D N → G := fun e ↦ if e.2 = 1 then g₀⁻¹ * h else 1
  let p₀ : Plaquette4D N := ((0 : Site4D N), ⟨((0 : Fin 4), (1 : Fin 4)), by decide⟩)
  have hflat : ∀ q : Plaquette4D N, plaquetteHolonomy4D U q = 1 :=
    plaquetteHolonomy4D_constAxis_eq_one 1 (g₀⁻¹ * h)
  have hpZ : plaquetteHolonomy4D (globalToronShift4D z U) p₀ = g₀ * h * g₀⁻¹ * h⁻¹ := by
    unfold plaquetteHolonomy4D globalToronShift4D
    have h01 : ((0 : Fin 4) = 1) = False := by decide
    simp only [U, z, p₀, h01, ↓reduceIte]
    group
  have hcomm_ne_one : g₀ * h * g₀⁻¹ * h⁻¹ ≠ 1 := by
    intro hc1
    apply hne_comm
    calc g₀ * h = (g₀ * h * g₀⁻¹ * h⁻¹) * (h * g₀) := by group
      _ = h * g₀ := by rw [hc1, one_mul]
  have hle_all : ∀ q ∈ (Finset.univ : Finset (Plaquette4D N)),
      F.wilsonPlaq (plaquetteHolonomy4D (globalToronShift4D z U) q) ≤
        F.wilsonPlaq (plaquetteHolonomy4D U q) := fun q _ ↦ by
    rw [hflat q, (faithful_wilsonPlaq_eq_dim_iff F 1).mpr rfl]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep _)
  have hlt_p0 : F.wilsonPlaq (plaquetteHolonomy4D (globalToronShift4D z U) p₀) <
      F.wilsonPlaq (plaquetteHolonomy4D U p₀) := by
    rw [hflat p₀, (faithful_wilsonPlaq_eq_dim_iff F 1).mpr rfl]
    refine lt_of_le_of_ne ((le_abs_self _).trans (abs_charPlaq_le_dim G F.rep _)) ?_
    rw [hpZ]
    exact fun heq ↦ hcomm_ne_one ((faithful_wilsonPlaq_eq_dim_iff F _).mp heq)
  have hsum_lt : (∑ q : Plaquette4D N,
      F.wilsonPlaq (plaquetteHolonomy4D (globalToronShift4D z U) q)) <
      ∑ q : Plaquette4D N, F.wilsonPlaq (plaquetteHolonomy4D U q) :=
    Finset.sum_lt_sum hle_all ⟨p₀, Finset.mem_univ p₀, hlt_p0⟩
  have hact_lt : wilsonAction4D F.wilsonPlaq β (globalToronShift4D z U) <
      wilsonAction4D F.wilsonPlaq β U :=
    mul_lt_mul_of_pos_left hsum_lt hβ
  exact ⟨killingRatio_pos L, z, U, hflat, hact_lt, Real.exp_lt_exp.mpr hact_lt⟩

end NonAbelianCentreRigidity

/-!
## Step 3: Finite-Metric Banded Matrix Inverse Exponential Decay (`TRG3`)

Generalizing 1D nearest-neighbor resolvent bounds to any finite index type `I` (`Site4D N`, `Link4D N`,
or intra-block fluctuation coordinates) with any symmetric pseudometric `distFn : I → I → ℝ`, coercivity
gap `δ > 0`, interaction range `R ≥ 0`, and off-diagonal row/column `ℓ¹` ceiling `K`.
-/

section FiniteMetricMatrixDecay

private def expMetricBoost {I : Type*} (γ : ℝ) (distFn : I → I → ℝ) (y : I)
    (A : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ Real.exp (γ * (distFn i y - distFn j y)) * A i j

private lemma expMetricBoost_apply {I : Type*} (γ : ℝ) (distFn : I → I → ℝ) (y : I)
    (A : Matrix I I ℝ) (i j : I) :
    expMetricBoost γ distFn y A i j = Real.exp (γ * (distFn i y - distFn j y)) * A i j := rfl

private lemma expMetricBoost_one {I : Type*} [DecidableEq I] (γ : ℝ) (distFn : I → I → ℝ) (y : I) :
    expMetricBoost γ distFn y (1 : Matrix I I ℝ) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [expMetricBoost]
  · simp [expMetricBoost, h]

private lemma expMetricBoost_mul {I : Type*} [Fintype I] (γ : ℝ) (distFn : I → I → ℝ) (y : I)
    (A B : Matrix I I ℝ) :
    expMetricBoost γ distFn y A * expMetricBoost γ distFn y B = expMetricBoost γ distFn y (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, expMetricBoost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : Real.exp (γ * (distFn i y - distFn j y)) * Real.exp (γ * (distFn j y - distFn k y)) =
      Real.exp (γ * (distFn i y - distFn k y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (γ * (distFn i y - distFn j y)) * A i j *
          (Real.exp (γ * (distFn j y - distFn k y)) * B j k)
      = (Real.exp (γ * (distFn i y - distFn j y)) *
          Real.exp (γ * (distFn j y - distFn k y))) * (A i j * B j k) := by ring
    _ = Real.exp (γ * (distFn i y - distFn k y)) * (A i j * B j k) := by rw [hexp]

private lemma isUnit_det_of_coercive_fintype {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : ∀ v : I → ℝ, δ * (∑ i : I, (v i) ^ 2) ≤ quadFormMat A v) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hq0 : quadFormMat A v = 0 := by
    unfold quadFormMat
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul : (∑ j : I, v i * A i j * v j) = v i * (A *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hv_zero, Pi.zero_apply, mul_zero]
  have hsum_le : δ * (∑ i : I, (v i) ^ 2) ≤ 0 := by
    have h := hcoerc v; linarith
  have hsum_nn : 0 ≤ ∑ i : I, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum_eq : ∑ i : I, (v i) ^ 2 = 0 := by nlinarith
  have hv0 : v = 0 := by
    funext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (v k))).mp hsum_eq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hv_ne hv0

private lemma abs_one_sub_exp_le_of_abs_le {t B : ℝ} (hB : 0 ≤ B) (ht : |t| ≤ B) :
    |1 - Real.exp t| ≤ Real.exp B - 1 := by
  rw [abs_le] at ht ⊢
  have h1 : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht.2
  have h3 : Real.exp (-B) ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
  have hprod : 0 ≤ (Real.exp B - 1) * (1 - Real.exp (-B)) :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hB))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hexp_mul : Real.exp B * Real.exp (-B) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexpand : (Real.exp B - 1) * (1 - Real.exp (-B)) =
      (Real.exp B - 1) - (1 - Real.exp (-B)) := by
    calc (Real.exp B - 1) * (1 - Real.exp (-B))
        = Real.exp B - Real.exp B * Real.exp (-B) - 1 + Real.exp (-B) := by ring
      _ = Real.exp B - 1 - 1 + Real.exp (-B) := by rw [hexp_mul]
      _ = (Real.exp B - 1) - (1 - Real.exp (-B)) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **TRG3 (`matrix_inv_exp_decay_of_coercive_banded`):**
    For any finite index type `I`, symmetric pseudometric `distFn : I → I → ℝ`, and real matrix
    `A : Matrix I I ℝ` with coercivity gap `δ > 0`, interaction range `R ≥ 0`, and off-diagonal `ℓ¹`
    row/column ceiling `K`: whenever `γ ≥ 0` satisfies `(Real.exp (γ * R) - 1) * K ≤ δ / 2`, `A` is
    invertible (`IsUnit A.det`) and `|A⁻¹ x y| ≤ (2 / δ) * Real.exp (-γ * distFn x y)` for all `x, y`! -/
theorem matrix_inv_exp_decay_of_coercive_banded
    {I : Type*} [Fintype I] [DecidableEq I]
    (distFn : I → I → ℝ)
    (hd_self : ∀ i : I, distFn i i = 0)
    (hd_symm : ∀ i j : I, distFn i j = distFn j i)
    (hd_tri : ∀ i j k : I, distFn i k ≤ distFn i j + distFn j k)
    (A : Matrix I I ℝ) {δ R K γ : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    (hcoerc : ∀ v : I → ℝ, δ * (∑ i : I, (v i) ^ 2) ≤ quadFormMat A v)
    (hrange : ∀ i j : I, R < distFn i j → A i j = 0)
    (hrow : ∀ i : I, (∑ j : I, if i = j then (0 : ℝ) else |A i j|) ≤ K)
    (hcol : ∀ j : I, (∑ i : I, if i = j then (0 : ℝ) else |A i j|) ≤ K)
    (hγ_small : (Real.exp (γ * R) - 1) * K ≤ δ / 2) :
    IsUnit A.det ∧
    ∀ x y : I, |A⁻¹ x y| ≤ (2 / δ) * Real.exp (-γ * distFn x y) := by
  have hunit : IsUnit A.det := isUnit_det_of_coercive_fintype A hδ hcoerc
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  refine ⟨hunit, fun x y ↦ ?_⟩
  have hboost_coerc : ∀ v : I → ℝ,
      (δ / 2) * (∑ i : I, (v i) ^ 2) ≤ quadFormMat (expMetricBoost γ distFn y A) v := fun v ↦ by
    set E : ℝ := Real.exp (γ * R) - 1
    have hγR : 0 ≤ γ * R := mul_nonneg hγ hR
    have hE_nn : 0 ≤ E := sub_nonneg.mpr (Real.one_le_exp hγR)
    have hdiff : quadFormMat A v - quadFormMat (expMetricBoost γ distFn y A) v =
        ∑ i : I, ∑ j : I,
          v i * ((1 - Real.exp (γ * (distFn i y - distFn j y))) * A i j) * v j := by
      unfold quadFormMat
      simp_rw [expMetricBoost_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm : ∀ i j : I,
        v i * ((1 - Real.exp (γ * (distFn i y - distFn j y))) * A i j) * v j ≤
          (E / 2) * (if i = j then 0 else |A i j|) * (v i) ^ 2 +
          (E / 2) * (if i = j then 0 else |A i j|) * (v j) ^ 2 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        by_cases hleR : distFn i j ≤ R
        · have hlip : |distFn i y - distFn j y| ≤ R := by
            rw [abs_le]
            have ht1 := hd_tri i j y
            have ht2 := hd_tri j i y
            rw [hd_symm j i] at ht2
            exact ⟨by linarith, by linarith⟩
          have habs_t : |γ * (distFn i y - distFn j y)| ≤ γ * R := by
            rw [abs_mul, abs_of_nonneg hγ]
            exact mul_le_mul_of_nonneg_left hlip hγ
          have hexp_le : |1 - Real.exp (γ * (distFn i y - distFn j y))| ≤ E :=
            abs_one_sub_exp_le_of_abs_le hγR habs_t
          have hamgm : |v i * v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          calc v i * ((1 - Real.exp (γ * (distFn i y - distFn j y))) * A i j) * v j
              ≤ |v i * ((1 - Real.exp (γ * (distFn i y - distFn j y))) * A i j) * v j| := le_abs_self _
            _ = |1 - Real.exp (γ * (distFn i y - distFn j y))| * |A i j| * |v i * v j| := by
                rw [← abs_mul, ← abs_mul]; congr 1; ring
            _ ≤ E * |A i j| * (((v i) ^ 2 + (v j) ^ 2) / 2) := by
                have h1 := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg (A i j))
                exact mul_le_mul h1 hamgm (abs_nonneg _) (mul_nonneg hE_nn (abs_nonneg _))
            _ = (E / 2) * |A i j| * (v i) ^ 2 + (E / 2) * |A i j| * (v j) ^ 2 := by ring
        · have hA0 : A i j = 0 := hrange i j (lt_of_not_ge hleR)
          simp [hA0]
    have hsum_le : quadFormMat A v - quadFormMat (expMetricBoost γ distFn y A) v ≤
        E * K * (∑ i : I, (v i) ^ 2) := by
      rw [hdiff]
      have h1 : (∑ i : I, ∑ j : I,
          v i * ((1 - Real.exp (γ * (distFn i y - distFn j y))) * A i j) * v j) ≤
          (∑ i : I, ∑ j : I, (E / 2) * (if i = j then 0 else |A i j|) * (v i) ^ 2) +
          (∑ i : I, ∑ j : I, (E / 2) * (if i = j then 0 else |A i j|) * (v j) ^ 2) := by
        calc _ ≤ ∑ i : I, ∑ j : I,
                ((E / 2) * (if i = j then 0 else |A i j|) * (v i) ^ 2 +
                 (E / 2) * (if i = j then 0 else |A i j|) * (v j) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
          _ = _ := by simp_rw [Finset.sum_add_distrib]
      have hr : (∑ i : I, ∑ j : I, (E / 2) * (if i = j then 0 else |A i j|) * (v i) ^ 2) ≤
          (E / 2) * K * (∑ i : I, (v i) ^ 2) := by
        calc (∑ i : I, ∑ j : I, (E / 2) * (if i = j then 0 else |A i j|) * (v i) ^ 2)
            = ∑ i : I, (E / 2) * (v i) ^ 2 * (∑ j : I, if i = j then (0 : ℝ) else |A i j|) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ i : I, (E / 2) * (v i) ^ 2 * K :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hrow i) (mul_nonneg (by linarith) (sq_nonneg _))
          _ = (E / 2) * K * (∑ i : I, (v i) ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hc : (∑ i : I, ∑ j : I, (E / 2) * (if i = j then 0 else |A i j|) * (v j) ^ 2) ≤
          (E / 2) * K * (∑ j : I, (v j) ^ 2) := by
        rw [Finset.sum_comm]
        calc (∑ j : I, ∑ i : I, (E / 2) * (if i = j then 0 else |A i j|) * (v j) ^ 2)
            = ∑ j : I, (E / 2) * (v j) ^ 2 * (∑ i : I, if i = j then (0 : ℝ) else |A i j|) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∑ j : I, (E / 2) * (v j) ^ 2 * K :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hcol j) (mul_nonneg (by linarith) (sq_nonneg _))
          _ = (E / 2) * K * (∑ j : I, (v j) ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hsum_nn : 0 ≤ ∑ i : I, (v i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hEK_le : E * K * (∑ i : I, (v i) ^ 2) ≤ (δ / 2) * (∑ i : I, (v i) ^ 2) :=
      mul_le_mul_of_nonneg_right hγ_small hsum_nn
    linarith [hcoerc v]
  have hmul_b : expMetricBoost γ distFn y A * expMetricBoost γ distFn y A⁻¹ = 1 := by
    rw [expMetricBoost_mul, hmul, expMetricBoost_one]
  let v : I → ℝ := fun i ↦ expMetricBoost γ distFn y A⁻¹ i y
  have hmv : expMetricBoost γ distFn y A *ᵥ v = fun i ↦ if i = y then 1 else 0 := by
    ext i
    have hcol_eq : (expMetricBoost γ distFn y A * expMetricBoost γ distFn y A⁻¹) i y =
        (1 : Matrix I I ℝ) i y := congrFun (congrFun hmul_b i) y
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, v, Matrix.one_apply] using hcol_eq
  have hq_eq : quadFormMat (expMetricBoost γ distFn y A) v = v y := by
    unfold quadFormMat
    have hr : ∀ i : I, (∑ j : I, v i * expMetricBoost γ distFn y A i j * v j) =
        v i * (expMetricBoost γ distFn y A *ᵥ v) i := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hr, hmv]
    rw [Finset.sum_eq_single y]
    · simp
    · intro i _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ y) hmem
  have hco := hboost_coerc v
  rw [hq_eq] at hco
  have hvy_sq : (v y) ^ 2 ≤ ∑ i : I, (v i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ y)
  have hvy_bound : v y ≤ 2 / δ := by
    by_contra hgt
    have h2 : 2 / δ < v y := lt_of_not_ge hgt
    have h1 : (δ / 2) * (v y) ^ 2 ≤ v y :=
      le_trans (mul_le_mul_of_nonneg_left hvy_sq (by linarith)) hco
    have h3 : 0 < v y := lt_trans (div_pos two_pos hδ) h2
    have h4 : 1 < (δ / 2) * v y := by
      have hm := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < δ / 2 by linarith)
      have hcancel : (δ / 2) * (2 / δ) = 1 := by field_simp [hδ.ne']
      linarith
    nlinarith
  have hvx_sq : (v x) ^ 2 ≤ (2 / δ) ^ 2 := by
    have h1 : (v x) ^ 2 ≤ ∑ i : I, (v i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ x)
    have h2 : (δ / 2) * (v x) ^ 2 ≤ 2 / δ :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by linarith)) (hco.trans hvy_bound)
    have h3 : (v x) ^ 2 ≤ (2 / δ) * (2 / δ) := by
      have hm := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / δ by positivity)
      have hcancel : (2 / δ) * ((δ / 2) * (v x) ^ 2) = (v x) ^ 2 := by field_simp [hδ.ne']
      linarith
    simpa [sq] using h3
  have hvx_abs : |v x| ≤ 2 / δ := by
    have hsq : |v x| ^ 2 ≤ (2 / δ) ^ 2 := by simpa [sq_abs] using hvx_sq
    nlinarith [abs_nonneg (v x), div_pos two_pos hδ]
  have hvx_eq : |v x| = Real.exp (γ * distFn x y) * |A⁻¹ x y| := by
    dsimp [v]
    rw [expMetricBoost_apply, hd_self y, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hvx_eq] at hvx_abs
  have hm := mul_le_mul_of_nonneg_right hvx_abs (Real.exp_pos (-γ * distFn x y)).le
  have hexp_cancel : Real.exp (γ * distFn x y) * Real.exp (-γ * distFn x y) = 1 := by
    rw [← Real.exp_add]
    have hz0 : γ * distFn x y + -γ * distFn x y = 0 := by ring
    rw [hz0, Real.exp_zero]
  have hcancel : Real.exp (γ * distFn x y) * |A⁻¹ x y| * Real.exp (-γ * distFn x y) = |A⁻¹ x y| := by
    calc Real.exp (γ * distFn x y) * |A⁻¹ x y| * Real.exp (-γ * distFn x y)
        = (Real.exp (γ * distFn x y) * Real.exp (-γ * distFn x y)) * |A⁻¹ x y| := by ring
      _ = 1 * |A⁻¹ x y| := by rw [hexp_cancel]
      _ = |A⁻¹ x y| := one_mul _
  linarith

end FiniteMetricMatrixDecay

/-!
## Step 4: Small-Field Decoupled-to-Coupled Interpolation for `swapDefect4D` and Wrapping Decay (`TRG4`)

Interpolating on `t ∈ [0, 1]` from factorized cell values `(z₀^(8 L_c^4), z₀^(16 L_c^4))` cancels the
baseline bulk volume identically (`2 * 8 L_c^4 - 16 L_c^4 = 0`) and bounds `swapDefect4D G s β L_c` by
`2 * δ_lf + 16 * L_c^4 * ε_wrap`.
-/

section DecoupledSwapDefectInterpolation

/-- **TRG4a (`swapDefect4D_le_of_smallField_decoupled_interpolation`):**
    Let `Z_h, Z_f : ℝ → ℝ` interpolate on `t ∈ [0, 1]` from factorized cell values
    `Z_h 0 = z₀ ^ (8 * L_c ^ 4)` and `Z_f 0 = z₀ ^ (16 * L_c ^ 4)` with logarithmic derivatives
    `8 * L_c^4 * μ_h t` and `16 * L_c^4 * μ_f t` satisfying `μ_h t - μ_f t ≤ ε_wrap`. Whenever
    `0 < Z_h 1`, `0 < Z_f 1`, `wilsonPartition4D G s β (boxHalf4D L_c) ≤ exp(δ_lf) * Z_h 1`, and
    `Z_f 1 ≤ wilsonPartition4D G s β (boxFull4D L_c)` (`0 ≤ β`, `0 < L_c`),
      `2 * Real.log (Z_h 1) - Real.log (Z_f 1) ≤ 16 * (L_c : ℝ) ^ 4 * ε_wrap`
    and
      `swapDefect4D G s β L_c ≤ 2 * δ_lf + 16 * (L_c : ℝ) ^ 4 * ε_wrap`! -/
theorem swapDefect4D_le_of_smallField_decoupled_interpolation
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) {L_c : ℕ} (hLc : 0 < L_c)
    {z₀ ε_wrap δ_lf : ℝ}
    (Z_h Z_f μ_h μ_f : ℝ → ℝ)
    (hZh0 : Z_h 0 = z₀ ^ (8 * L_c ^ 4))
    (hZf0 : Z_f 0 = z₀ ^ (16 * L_c ^ 4))
    (hd_h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ Real.log (Z_h r)) (8 * (L_c : ℝ) ^ 4 * μ_h t) t)
    (hd_f : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ Real.log (Z_f r)) (16 * (L_c : ℝ) ^ 4 * μ_f t) t)
    (hwrap : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ_h t - μ_f t ≤ ε_wrap)
    (hZh1_pos : 0 < Z_h 1)
    (hZf1_pos : 0 < Z_f 1)
    (hZh_lf :
      letI : NeZero L_c := ⟨hLc.ne'⟩
      wilsonPartition4D G s β (boxHalf4D L_c) ≤ Real.exp δ_lf * Z_h 1)
    (hZf_sf :
      letI : NeZero L_c := ⟨hLc.ne'⟩
      Z_f 1 ≤ wilsonPartition4D G s β (boxFull4D L_c)) :
    (2 * Real.log (Z_h 1) - Real.log (Z_f 1) ≤ 16 * (L_c : ℝ) ^ 4 * ε_wrap) ∧
    swapDefect4D G s β L_c ≤ 2 * δ_lf + 16 * (L_c : ℝ) ^ 4 * ε_wrap := by
  let g : ℝ → ℝ := fun t ↦
    (2 * Real.log (Z_h t) - Real.log (Z_f t)) - (16 * (L_c : ℝ) ^ 4 * ε_wrap) * t
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hZh0, hZf0, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (16 * (L_c : ℝ) ^ 4 * ((μ_h t - μ_f t) - ε_wrap)) t := fun t ht ↦ by
    have h1 := ((hd_h t ht).const_mul 2).sub (hd_f t ht)
    have h2 := (hasDerivAt_id t).const_mul (16 * (L_c : ℝ) ^ 4 * ε_wrap)
    exact (h1.sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hdg t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (hwrap t (interior_subset ht)))
  have hle : g 1 ≤ g 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hg0] at hle
  have hsf_bound : 2 * Real.log (Z_h 1) - Real.log (Z_f 1) ≤ 16 * (L_c : ℝ) ^ 4 * ε_wrap := by
    dsimp [g] at hle
    linarith
  refine ⟨hsf_bound, ?_⟩
  letI : NeZero L_c := ⟨hLc.ne'⟩
  have hZhalf_pos : 0 < wilsonPartition4D G s β (boxHalf4D L_c) :=
    wilsonPartition4D_pos G hs β (boxHalf4D L_c)
  have hlog_half : Real.log (wilsonPartition4D G s β (boxHalf4D L_c)) ≤
      δ_lf + Real.log (Z_h 1) := by
    calc Real.log (wilsonPartition4D G s β (boxHalf4D L_c))
        ≤ Real.log (Real.exp δ_lf * Z_h 1) := Real.log_le_log hZhalf_pos hZh_lf
      _ = δ_lf + Real.log (Z_h 1) := by
          rw [Real.log_mul (Real.exp_pos δ_lf).ne' hZh1_pos.ne', Real.log_exp]
  have hlog_full : Real.log (Z_f 1) ≤
      Real.log (wilsonPartition4D G s β (boxFull4D L_c)) :=
    Real.log_le_log hZf1_pos hZf_sf
  rw [swapDefect4D_of_nonneg G s hβ hLc]
  linarith

/-- **TRG4b (`quartic_mul_exp_neg_tendsto_zero`):**
    For every `C₀ : ℝ` and decay rate `γ > 0`, the four-dimensional volume-multiplied wrapping bound
    `16 * (L : ℝ) ^ 4 * C₀ * Real.exp (-γ * (L : ℝ))` converges to `0` as `L → +∞`. -/
theorem quartic_mul_exp_neg_tendsto_zero (C₀ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun L : ℕ ↦ 16 * (L : ℝ) ^ 4 * C₀ * Real.exp (-γ * (L : ℝ))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop).atTop_mul_const hγ)
  have hγ4_ne : γ ^ 4 ≠ 0 := pow_ne_zero 4 hγ.ne'
  have h2 := h1.const_mul (16 * C₀ / γ ^ 4)
  rw [mul_zero] at h2
  refine h2.congr fun L ↦ ?_
  dsimp only [Function.comp_apply]
  have hpow : ((L : ℝ) * γ) ^ 4 = (L : ℝ) ^ 4 * γ ^ 4 := mul_pow (L : ℝ) γ 4
  have hexp : -((L : ℝ) * γ) = -γ * (L : ℝ) := by ring
  rw [hpow, hexp]
  field_simp [hγ4_ne]

end DecoupledSwapDefectInterpolation

end

end Aperanton.ToronRigidityAndGraphCombesThomas4D

#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.globalToronShift4D_apply
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.globalToronShift4D_one
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.globalToronShift4D_mul
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.measurePreserving_globalToronShift4D
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.center_toron_wilson_and_ymExpect4D_inv
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.commGroup_toron_wilson_and_ymExpect4D_inv
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.circle_polyakovLoop4D_ymExpect4D_eq_zero
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.faithfulCarrier_wilsonAction4D_toron_inv_iff_center
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.simpleLie_exists_wilsonBoltzmann4D_toron_drop
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.matrix_inv_exp_decay_of_coercive_banded
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.swapDefect4D_le_of_smallField_decoupled_interpolation
#print axioms Aperanton.ToronRigidityAndGraphCombesThomas4D.quartic_mul_exp_neg_tendsto_zero
