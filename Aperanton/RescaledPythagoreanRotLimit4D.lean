/-
  Hyperoctahedral Lattice Symmetry, Exact Low-Arity Rotational Vanishing, Pythagorean `(3/5, 4/5)`
  Asymptotic Limit, and Continuum `O(4)` / `SO(4)` Rotational Restoration in Four Dimensions
  (`Aperanton.RescaledPythagoreanRotLimit4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW A FOUR-DIMENSIONAL CUBIC GRID RECOVERS RELATIVISTIC SPACETIME SYMMETRY
  =====================================================================================================

  In relativistic quantum physics, empty four-dimensional Euclidean spacetime has no preferred compass
  directions: rotating a physical experiment by any continuous four-dimensional orthogonal matrix
  `Q ∈ O(4)` (or proper rotation `R ∈ SO(4)`, corresponding after analytic continuation in time to
  spatial rotations and relativistic Lorentz boosts) leaves all physical correlation amplitudes
  unchanged.

  When quantum gauge fields are regularized on a hypercubic spacetime grid `cube4 N` of spacing `a > 0`,
  continuous rotational symmetry is explicitly broken at the microscopic level because links run only
  along four orthogonal crystal axes `e₀, e₁, e₂, e₃`. What survives on the finite grid, and how does
  full continuous `O(4)` and `SO(4)` symmetry re-emerge in the continuum limit `a → 0⁺`?

  1. EXACT `384`-ELEMENT HYPEROCTAHEDRAL (`SignedPerm4`) SYMMETRY AT EVERY FINITE RUNG:
     Although a hypercubic lattice is not invariant under arbitrary continuous angles, it maps onto
     itself under all `24` permutations of the four coordinate axes (`S₄`) and all `2⁴ = 16` sign
     reflections (`(±1)⁴`), forming the `384`-element hyperoctahedral group `B_4 = SignedPerm4`.
     Because `plaqCubeCellField` averages Wilson plaquette holonomies symmetrically over all `24`
     boundary faces of the unit four-cube `[x, x + 1]⁴`, both `plaqCubeCellField` and its centered
     wave-function-rescaled counterparts (`rescaledCubeField` for `CompactNonAbelianGaugeCarrier` and
     `faithfulRescaledCubeField` for any `FaithfulGaugeCarrier`) transform covariantly under every
     `g ∈ SignedPerm4`. Section 1 proves that at every finite lattice rung `m`, every `k`-point
     Haar-Wilson correlation and every `k`-point `latticeSchwinger` distribution is invariant under
     all `384` hyperoctahedral transformations.

  2. EXACT ZERO PYTHAGOREAN `(3/5, 4/5)` DEFECT AT ARITIES `k = 0` AND `k = 1` WITHOUT ANY LIMIT:
     At correlation orders `k = 0` and `k = 1`, continuous `O(4)` invariance — and in particular
     invariance under the rational Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5)` — already
     holds **identically at every finite lattice spacing `a`** with zero continuum limit required:
     - At `k = 0` (the vacuum normalization sector), the empty product of fields has unit expectation
       `siteCorr = 1`, and every orthogonal transformation `Q ∈ O(4)` has `|det Q| = 1`, preserving
       Lebesgue integration (`∫ (F ∘ Q) = ∫ F`).
     - At `k = 1` (the single-observable tadpole sector), subtracting the exact Haar-Wilson vacuum
       expectation `fieldMean` centers the rescaled hypercube observable at every torus site, so
       `siteCorr = 0` and `latticeSchwinger = 0` identically before and after rotation.

  3. SYMANZIK DIMENSION-6 SUPPRESSION OF GENUINE MULTI-POINT (`k ≥ 2`) ANISOTROPY AND FULL `O(4)` / `SO(4)`:
     For separated multi-point correlators (`k ≥ 2`), discrete Baker-Campbell-Hausdorff expansion of
     plaquette holonomies (`PlaquetteBCHSymanzikExpansion4D`) produces the `O(4)`-scalar continuum
     curvature action at `O(a⁴)`, annihilates odd-parity `O(a⁵)` terms inside `ymExpect4D` by
     `SignedPerm4` reflection symmetry, and confines lattice rotational breaking to spin-4 harmonics
     `quarticHarmonic4` at bare order `O(a⁶)`. Dressed by canonical dimension-4 wave-function scaling
     `canonicalCubeScale c_R a_lat m = c_R⁻¹ a_m⁻⁴`, the leading anisotropic remainder scales as
     `a_m⁶ · a_m⁻⁴ = a_m²` (or `a_m² (1 + |log a_m|)^p → 0` with logarithmic anomalous dimensions,
     `AnisotropyDim6Suppression4D`). Given separated `O(4)`-invariant kernel approximations of order
     `O(a_m² (1 + |log a_m|)^{p_k})` for `k ≥ 2` (`happrox_ge2`) together with `a_lat → 0` and
     `N_lat * a_lat → ∞`, combining them with exact `k = 0, 1` vanishing establishes `RS3b`'s `hrot`
     across **all** `k ∈ ℕ`. Along any convergent subsequence `ν` satisfying off-diagonal shell `L¹`
     bounds (`hconv`, `hL1`), single-rotation rigidity (`ContinuumO4Restoration4D` and
     `OneRotationDistribution4D`) upgrades finite-rung `SignedPerm4` symmetry plus vanishing defect at
     the single irrational-angle Pythagorean rotation `(3/5, 4/5)` (`Irrational (arccos(3/5) / π)`) to
     full `O(4)` and `SO(4)` rotational invariance.

  4. TWO-SIDED TAXICAB ANISOTROPY CONTROLS (`3/5 + 4/5 = 7/5 ≠ 1`):
     Section 4 proves that `384`-element `SignedPerm4` invariance alone does **not** imply continuum
     rotational invariance: an unimproved `O(a⁰)` taxicab two-point kernel `exp(-‖x₀ - x₁‖₁)` is
     invariant under all `384` elements of `SignedPerm4` yet strictly fails Pythagorean `(3/5, 4/5)`
     rotational invariance (`3/5 + 4/5 = 7/5 ≠ 1`), demonstrating that `O(a²)` Symanzik irrelevance of
     dimension-6 lattice anisotropy is indispensable.
-/
import Aperanton.PlaquetteBCHSymanzikExpansion4D
import Aperanton.AnisotropyDim6Suppression4D
import Aperanton.OneRotationDistribution4D
import Aperanton.InfiniteVolumeCoherent4D
import Aperanton.UniqueCauchyLimitAndFlow4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.FaithfulRescaledCubeField4D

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
set_option maxSynthPendingDepth 3

namespace Aperanton.RescaledPythagoreanRotLimit4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.LatticeGroup4D
open Aperanton.Hurwitz24CellSphericalDesign
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.OneRotationDistribution4D
open Aperanton.InfiniteVolumeCoherent4D
open Aperanton.TwoLoopRescaledSchedule4D
open SignedPerm4

noncomputable section

/-!
## Section 1: Exact `384`-Element `SignedPerm4` Hyperoctahedral Invariance at Every Finite Rung

On an isotropic periodic four-torus `cube4 N`, the `24`-face hypercube cell observable
`plaqCubeCellField` transforms covariantly under all `384` elements `g : SignedPerm4` of the
four-dimensional hyperoctahedral group (`cellActSite g` / `actCellIso g` paired with `actConfIso G g`).
Subtracting the Haar-Wilson mean `fieldMean` and rescaling by `Z` preserves this full `384`-element
symmetry both for `rescaledCubeField` (on any `CompactNonAbelianGaugeCarrier`) and for
`faithfulRescaledCubeField` (on any `FaithfulGaugeCarrier`, including reducible faithful spinor
representations such as `Spin(4k)` Dirac `S_+ ⊕ S_-`), leaving every finite-rung `k`-point expectation
and `k`-point `latticeSchwinger` distribution invariant.
-/

section HyperoctahedralFiniteRungInvariance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

private lemma faithful_wilsonPlaq_continuous {d : ℕ} (F_car : FaithfulGaugeCarrier G d) :
    Continuous F_car.wilsonPlaq :=
  continuous_charPlaq G F_car.rep

private lemma faithful_wilsonPlaq_conj {d : ℕ} (F_car : FaithfulGaugeCarrier G d) (h u : G) :
    F_car.wilsonPlaq (h * u * h⁻¹) = F_car.wilsonPlaq u :=
  charPlaq_conj G F_car.rep h u

private lemma faithful_wilsonPlaq_inv {d : ℕ} (F_car : FaithfulGaugeCarrier G d) (u : G) :
    F_car.wilsonPlaq u⁻¹ = F_car.wilsonPlaq u :=
  charPlaq_inv G F_car.rep u

private lemma aff_actCellIso_invariant {L : ℕ} (g : SignedPerm4) (c d₀ : ℝ)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actCellIso g x) (actConfIso G g U) = φ x U)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    aff c d₀ φ (actCellIso g x) (actConfIso G g U) = aff c d₀ φ x U := by
  unfold aff
  rw [hφ]

private lemma siteCorrSites_actCellIso_eq {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actCellIso g x) (actConfIso G g U) = φ x U)
    {k : ℕ} (xs : Fin k → Site4D (cube4 L)) :
    siteCorrSites s β (cube4 L) φ k (fun i ↦ actCellIso g (xs i)) =
      siteCorrSites s β (cube4 L) φ k xs := by
  haveI : ∀ μ : Fin 4, NeZero (cube4 L μ) := fun _ ↦ inferInstance
  calc siteCorrSites s β (cube4 L) φ k (fun i ↦ actCellIso g (xs i))
      = ymExpect4D G s β (cube4 L) (fun U ↦ ∏ i : Fin k, φ (actCellIso g (xs i)) U) := rfl
    _ = ymExpect4D G s β (cube4 L)
          (fun U ↦ ∏ i : Fin k, φ (actCellIso g (xs i)) (actConfIso G g U)) :=
        (ymExpect4D_actConfIso G g hs_conj hs_inv β
          (fun U : Link4D (cube4 L) → G ↦ ∏ i : Fin k, φ (actCellIso g (xs i)) U)).symm
    _ = ymExpect4D G s β (cube4 L) (fun U ↦ ∏ i : Fin k, φ (xs i) U) := by
        congr 1
        funext U
        exact Finset.prod_congr rfl fun i _ ↦ hφ (xs i) U
    _ = siteCorrSites s β (cube4 L) φ k xs := rfl

/-- Structural symmetry, locality, centering, and variance scaling laws for `faithfulRescaledCubeField`
    on any `FaithfulGaugeCarrier G d` (matching `carrier_cube_rescaled_laws_and_variance`). -/
theorem faithfulRescaledCubeField_laws
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d) (Z β a : ℝ) (L : ℕ) [NeZero L] :
    (∀ (x : Site4D (cube4 L)) (g_loc : Site4D (cube4 L) → G) (U : Link4D (cube4 L) → G),
      faithfulRescaledCubeField F_car Z β (cube4 L) x (gaugeTransform4D g_loc U) =
        faithfulRescaledCubeField F_car Z β (cube4 L) x U) ∧
    (∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      faithfulRescaledCubeField F_car Z β (cube4 L) (x + v) (shiftConfig v U) =
        faithfulRescaledCubeField F_car Z β (cube4 L) x U) ∧
    (∀ (x : Site4D (cube4 L)) (U V : Link4D (cube4 L) → G),
      (∀ e : Link4D (cube4 L), SiteNear4D (cube4 L) 1 x e.1 → U e = V e) →
      faithfulRescaledCubeField F_car Z β (cube4 L) x U =
        faithfulRescaledCubeField F_car Z β (cube4 L) x V) ∧
    (∀ x : Site4D (cube4 L), Continuous (faithfulRescaledCubeField F_car Z β (cube4 L) x)) ∧
    (∀ (g : SignedPerm4) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      faithfulRescaledCubeField F_car Z β (cube4 L) (actCellIso g x) (actConfIso G g U) =
        faithfulRescaledCubeField F_car Z β (cube4 L) x U) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger F_car.wilsonPlaq β (cube4 L) a
          (faithfulRescaledCubeField F_car Z β (cube4 L)) n
          (schwartzO4N n (toOrthogonal (ofPerm σ)) F) =
        latticeSchwinger F_car.wilsonPlaq β (cube4 L) a
          (faithfulRescaledCubeField F_car Z β (cube4 L)) n F) := by
  have hs := faithful_wilsonPlaq_continuous F_car
  have hconj := faithful_wilsonPlaq_conj F_car
  have hinv := faithful_wilsonPlaq_inv F_car
  have hcont_cube : ∀ x : Site4D (cube4 L), Continuous (plaqCubeCellField F_car.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_cube : ∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      plaqCubeCellField F_car.wilsonPlaq (x + v) (shiftConfig v U) =
        plaqCubeCellField F_car.wilsonPlaq x U :=
    fun x v U ↦ plaqCubeCellField_shift F_car.wilsonPlaq x v U
  have hperm_res : ∀ (σ : Equiv.Perm (Fin 4)) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      faithfulRescaledCubeField F_car Z β (cube4 L)
          (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) =
        faithfulRescaledCubeField F_car Z β (cube4 L) x U :=
    fun σ x U ↦ aff_ofPerm_invariant σ _ _ (plaqCubeCellField F_car.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_ofPerm σ F_car.wilsonPlaq hinv z W) x U
  refine ⟨?_, fun x v U ↦ cov_aff _ _ hcov_cube x v U, ?_,
    fun x ↦ cont_aff _ _ hcont_cube x,
    fun g x U ↦ aff_actCellIso_invariant g _ _ (plaqCubeCellField F_car.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_actConfIso g F_car.wilsonPlaq hconj hinv z W) x U,
    fun σ n F ↦ latticeSchwinger_ofPerm_eq σ hconj hinv β a
      (faithfulRescaledCubeField F_car Z β (cube4 L)) (hperm_res σ) n F⟩
  · intro x g_loc U
    unfold faithfulRescaledCubeField aff plaqCubeCellField
    simp only [plaquetteHolonomy4D_gaugeTransform, hconj]
  · intro x U V hnear
    unfold faithfulRescaledCubeField aff
    rw [plaqCubeCellField_local F_car.wilsonPlaq x U V hnear]

/-- **Exact `384`-Element `SignedPerm4` Finite-Rung Expectation & Dyadic `latticeSchwinger` Invariance
    (`rescaled_and_faithful_signedPerm4_expect_and_dyadic_schwinger_eq`):**
    At every finite rung `m : ℕ`, for every `g : SignedPerm4`, every `C : CompactNonAbelianGaugeCarrier G d`,
    every `F_car : FaithfulGaugeCarrier G d'`, every torus schedule `N_lat` (`[∀ m, NeZero (N_lat m)]`),
    every coupling/scale pair `(β_lat, Z_lat)`, and dyadic spacing `twoLoopSpacing 1 M₀ m` (`[NeZero M₀]`):
    1. `k`-point finite-lattice Wilson expectations (`siteCorrSites` / `ymExpect4D`) of `plaqCubeCellField`,
       `rescaledCubeField C`, and `faithfulRescaledCubeField F_car` are identically invariant under
       `actCellIso g`;
    2. `k`-point `latticeSchwinger` distributions (on all `SchwartzMap (SpacetimeN k) ℂ` and on
       `OffDiagSchwartzSubmodule k`) are identically invariant under `SignedPerm4.toOrthogonal g`! -/
theorem rescaled_and_faithful_signedPerm4_expect_and_dyadic_schwinger_eq
    {d d' : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (F_car : FaithfulGaugeCarrier G d')
    (M₀ : ℕ) [NeZero M₀]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat Z_lat : ℕ → ℝ) (m k : ℕ) (g : SignedPerm4)
    (xs : Fin k → Site4D (cube4 (N_lat m)))
    (F : SchwartzMap (SpacetimeN k) ℂ) (F_off : OffDiagSchwartzSubmodule k) :
    let a_m := twoLoopSpacing 1 M₀ m
    (ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (fun U ↦ ∏ i : Fin k, plaqCubeCellField C.wilsonPlaq (actCellIso g (xs i)) U) =
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (fun U ↦ ∏ i : Fin k, plaqCubeCellField C.wilsonPlaq (xs i) U)) ∧
    (siteCorrSites C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
        (fun i ↦ actCellIso g (xs i)) =
      siteCorrSites C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k xs) ∧
    (siteCorrSites F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
        (fun i ↦ actCellIso g (xs i)) =
      siteCorrSites F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k xs) ∧
    (latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (plaqCubeCellField C.wilsonPlaq) k (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (plaqCubeCellField C.wilsonPlaq) k F) ∧
    (latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
        (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F) ∧
    (latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
        (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) a_m
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F) ∧
    (rescaledCubeFam C N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k
        (offDiagO4N k (toOrthogonal g) F_off) =
      rescaledCubeFam C N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k F_off) ∧
    (faithfulRescaledCubeFam F_car N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k
        (offDiagO4N k (toOrthogonal g) F_off) =
      faithfulRescaledCubeFam F_car N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k F_off) := by
  intro a_m
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha_m : 0 < a_m := (twoLoopSpacing_properties one_pos hM₀).1 m
  have hf_conj := faithful_wilsonPlaq_conj F_car
  have hf_inv := faithful_wilsonPlaq_inv F_car
  have h1 := ymExpect4D_plaqCubeCellField_prod_actConfIso C.wilsonPlaq
    C.wilsonPlaq_conj C.wilsonPlaq_inv (β_lat m) (N_lat m) g xs
  have h2 := siteCorrSites_actCellIso_eq g C.wilsonPlaq_conj C.wilsonPlaq_inv (β_lat m)
    (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (fun x U ↦ aff_actCellIso_invariant g _ _ (plaqCubeCellField C.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_actConfIso g C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv z W) x U) xs
  have h3 := siteCorrSites_actCellIso_eq g hf_conj hf_inv (β_lat m)
    (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (fun x U ↦ (faithfulRescaledCubeField_laws F_car (Z_lat m) (β_lat m) a_m (N_lat m)).2.2.2.2.1 g x U) xs
  have h4 := plaqCubeCellField_latticeSchwinger_signedPerm_eq (L := N_lat m) g
    C.wilsonPlaq_conj C.wilsonPlaq_inv (β_lat m) ha_m k F
  have h5 := latticeSchwinger_signedPerm_eq g C.wilsonPlaq_conj C.wilsonPlaq_inv (β_lat m) ha_m
    (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (aff_signedPerm_invariant g _ _ (plaqCubeCellField C.wilsonPlaq)
      (plaqCubeCellField_signedPerm_iso g C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv)) k F
  have h6 := latticeSchwinger_signedPerm_eq g hf_conj hf_inv (β_lat m) ha_m
    (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (aff_signedPerm_invariant g _ _ (plaqCubeCellField F_car.wilsonPlaq)
      (plaqCubeCellField_signedPerm_iso g F_car.wilsonPlaq hf_conj hf_inv)) k F
  have h7 : rescaledCubeFam C N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k
      (offDiagO4N k (toOrthogonal g) F_off) =
      rescaledCubeFam C N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k F_off := by
    unfold rescaledCubeFam
    rw [latS_apply, latS_apply]
    exact latticeSchwinger_signedPerm_eq g C.wilsonPlaq_conj C.wilsonPlaq_inv (β_lat m) ha_m
      (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (aff_signedPerm_invariant g _ _ (plaqCubeCellField C.wilsonPlaq)
        (plaqCubeCellField_signedPerm_iso g C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv)) k F_off.1
  have h8 : faithfulRescaledCubeFam F_car N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k
      (offDiagO4N k (toOrthogonal g) F_off) =
      faithfulRescaledCubeFam F_car N_lat (twoLoopSpacing 1 M₀) β_lat Z_lat m k F_off := by
    unfold faithfulRescaledCubeFam
    rw [latS_apply, latS_apply]
    exact latticeSchwinger_signedPerm_eq g hf_conj hf_inv (β_lat m) ha_m
      (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m)))
      (aff_signedPerm_invariant g _ _ (plaqCubeCellField F_car.wilsonPlaq)
        (plaqCubeCellField_signedPerm_iso g F_car.wilsonPlaq hf_conj hf_inv)) k F_off.1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- General positive-spacing (`0 < a`) `384`-element `SignedPerm4` invariance of `latticeSchwinger`
    across `plaqCubeCellField`, `rescaledCubeField`, and `faithfulRescaledCubeField`. -/
theorem rescaled_and_faithful_latticeSchwinger_signedPerm_eq
    {d d' : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (F_car : FaithfulGaugeCarrier G d')
    {L : ℕ} [NeZero L] (g : SignedPerm4) (Z β : ℝ) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (F : SchwartzMap (SpacetimeN k) ℂ) :
    (latticeSchwinger C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq) k
        (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq) k F) ∧
    (latticeSchwinger C.wilsonPlaq β (cube4 L) a (rescaledCubeField C Z β (cube4 L)) k
        (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger C.wilsonPlaq β (cube4 L) a (rescaledCubeField C Z β (cube4 L)) k F) ∧
    (latticeSchwinger F_car.wilsonPlaq β (cube4 L) a (faithfulRescaledCubeField F_car Z β (cube4 L)) k
        (schwartzO4N k (toOrthogonal g) F) =
      latticeSchwinger F_car.wilsonPlaq β (cube4 L) a (faithfulRescaledCubeField F_car Z β (cube4 L)) k F) :=
  ⟨plaqCubeCellField_latticeSchwinger_signedPerm_eq g C.wilsonPlaq_conj C.wilsonPlaq_inv β ha k F,
    latticeSchwinger_signedPerm_eq g C.wilsonPlaq_conj C.wilsonPlaq_inv β ha
      (rescaledCubeField C Z β (cube4 L))
      (aff_signedPerm_invariant g _ _ (plaqCubeCellField C.wilsonPlaq)
        (plaqCubeCellField_signedPerm_iso g C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv)) k F,
    latticeSchwinger_signedPerm_eq g (faithful_wilsonPlaq_conj F_car) (faithful_wilsonPlaq_inv F_car) β ha
      (faithfulRescaledCubeField F_car Z β (cube4 L))
      (aff_signedPerm_invariant g _ _ (plaqCubeCellField F_car.wilsonPlaq)
        (plaqCubeCellField_signedPerm_iso g F_car.wilsonPlaq
          (faithful_wilsonPlaq_conj F_car) (faithful_wilsonPlaq_inv F_car))) k F⟩

end HyperoctahedralFiniteRungInvariance

/-!
## Section 2: Exact `k = 0` and `k = 1` Pythagorean `(3/5, 4/5)` & Full `O(4)` Vanishing

At every finite rung `m` (for any spacing `a_lat m`, any coupling `β_lat m`, any scale `Z_lat m`,
and any torus side `N_lat m`), no continuum limit is needed at arities `k = 0` and `k = 1`:
1. At `k = 0`, `siteCorr ... 0 x = 1` everywhere on `SpacetimeN 0`, and Lebesgue invariance under
   every orthogonal matrix `Q ∈ O(4)` (`|det Q| = 1`, `measurePreserving_o4EquivN 0 Q`) gives
   `∫ (F ∘ Q) = ∫ F`, so `latticeSchwinger ... 0 (schwartzO4N 0 Q F) - latticeSchwinger ... 0 F = 0`.
2. At `k = 1`, exact centering (`fieldMean` subtraction) gives `siteCorr ... 1 x = 0` everywhere on
   `SpacetimeN 1`, so `latticeSchwinger ... 1 G = 0` identically for every `G : SchwartzMap (SpacetimeN 1) ℂ`
   and `latticeSchwinger ... 1 (schwartzO4N 1 Q F) - latticeSchwinger ... 1 F = 0`.
-/

section LowArityExactRotationalVanishing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma latticeSchwinger_zero_o4_sub_eq_zero
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN 0) ℂ) :
    (∀ x : SpacetimeN 0, siteCorr s β N a φ 0 x = 1) ∧
    (∫ x : SpacetimeN 0, F (o4EquivN 0 Q x)) = (∫ x : SpacetimeN 0, F x) ∧
    latticeSchwinger s β N a φ 0 (schwartzO4N 0 Q F) - latticeSchwinger s β N a φ 0 F = 0 := by
  have hcorr1 : ∀ x : SpacetimeN 0, siteCorr s β N a φ 0 x = 1 := fun _x ↦ by
    unfold siteCorr siteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  have hint_eq : (∫ x : SpacetimeN 0, F (o4EquivN 0 Q x)) = ∫ x : SpacetimeN 0, F x :=
    MeasurePreserving.integral_comp'
      (f := (o4EquivN 0 Q).toHomeomorph.toMeasurableEquiv)
      (measurePreserving_o4EquivN 0 Q) (fun y : SpacetimeN 0 ↦ F y)
  have hval : ∀ G₀ : SchwartzMap (SpacetimeN 0) ℂ,
      latticeSchwinger s β N a φ 0 G₀ = ∫ x : SpacetimeN 0, G₀ x := fun G₀ ↦ by
    rw [latticeSchwinger_apply_siteCorr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hcorr1 x]
    simp
  refine ⟨hcorr1, hint_eq, ?_⟩
  rw [hval (schwartzO4N 0 Q F), hval F]
  exact sub_eq_zero.mpr hint_eq

private lemma centred_aff_plaqCube_one_zero
    {s : G → ℝ} (hs : Continuous s) (Z β a : ℝ) (L : ℕ) [NeZero L]
    (F : SchwartzMap (SpacetimeN 1) ℂ) :
    let φ := aff Z (fieldMean s β (cube4 L) (plaqCubeCellField s)) (plaqCubeCellField s)
    (∀ y : Site4D (cube4 L), ymExpect4D G s β (cube4 L) (φ y) = 0) ∧
    (∀ x : SpacetimeN 1, siteCorr s β (cube4 L) a φ 1 x = 0) ∧
    latticeSchwinger s β (cube4 L) a φ 1 F = 0 := by
  intro φ
  have hcont_cube : ∀ y : Site4D (cube4 L), Continuous (plaqCubeCellField s y) :=
    fun y ↦ continuous_plaqCubeCellField hs y
  have hcov_cube : ∀ (y v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      plaqCubeCellField s (y + v) (shiftConfig v U) = plaqCubeCellField s y U :=
    fun y v U ↦ plaqCubeCellField_shift s y v U
  have hcov_φ : ∀ (y v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (y + v) (shiftConfig v U) = φ y U :=
    cov_aff _ _ hcov_cube
  have hmean0 : fieldMean s β (cube4 L) φ = 0 := by
    dsimp [φ]
    rw [fieldMean_aff hs β _ _ hcont_cube, sub_self, mul_zero]
  have hexp0 : ∀ y : Site4D (cube4 L), ymExpect4D G s β (cube4 L) (φ y) = 0 := fun y ↦ by
    have heq : φ y = fun U ↦ φ 0 (shiftConfig (-y) U) := by
      funext U
      have h := hcov_φ y (-y) U
      rw [add_neg_cancel] at h
      exact h.symm
    rw [heq, Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) s β (-y) (φ 0)]
    exact hmean0
  have hcorr0 : ∀ x : SpacetimeN 1, siteCorr s β (cube4 L) a φ 1 x = 0 := fun x ↦ by
    unfold siteCorr siteCorrSites
    have hprod : (fun U : Link4D (cube4 L) → G ↦
        ∏ i : Fin 1, φ (idxSite (cube4 L) (cellIdx a 1 x i)) U) =
        φ (idxSite (cube4 L) (cellIdx a 1 x 0)) := by
      funext U
      rw [Fin.prod_univ_one]
    rw [hprod]
    exact hexp0 _
  have hschw0 : latticeSchwinger s β (cube4 L) a φ 1 F = 0 := by
    rw [latticeSchwinger_apply_siteCorr]
    simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]
  exact ⟨hexp0, hcorr0, hschw0⟩

/-- **Exact Finite-Rung `k = 0` and `k = 1` Pythagorean `(3/5, 4/5)` Vanishing on `rescaledCubeField`
    (`rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero`):**
    At every finite rung `m` (with zero continuum limit required and zero positivity hypotheses),
    for any `C : CompactNonAbelianGaugeCarrier G d`, any `Q : Matrix.orthogonalGroup (Fin 4) ℝ`,
    any `F₀ : OffDiagSchwartzSubmodule 0`, and any `F₁ : OffDiagSchwartzSubmodule 1`:
    1. `siteCorr ... 0 = 1`, `∫ (F₀ ∘ Q) = ∫ F₀`, and both `Q`-rotation and Pythagorean `(3/5, 4/5)`
       defects of `latticeSchwinger ... 0` equal `0` identically;
    2. `siteCorr ... 1 = 0`, `latticeSchwinger ... 1 = 0`, and both `Q`-rotation and Pythagorean
       `(3/5, 4/5)` defects of `latticeSchwinger ... 1` equal `0` identically. -/
theorem rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F₀ : OffDiagSchwartzSubmodule 0) (F₁ : OffDiagSchwartzSubmodule 1) :
    let φ_m := rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))
    let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    (∀ x : SpacetimeN 0, siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 x = 1) ∧
    ((∫ x : SpacetimeN 0, F₀.1 (o4EquivN 0 Q x)) = ∫ x : SpacetimeN 0, F₀.1 x) ∧
    latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0
        (schwartzO4N 0 Q F₀.1) -
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 F₀.1 = 0 ∧
    latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0
        (schwartzO4N 0 R₃₅ F₀.1) -
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 F₀.1 = 0 ∧
    (∀ x : SpacetimeN 1, siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 x = 0) ∧
    latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 ∧
    latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
        (schwartzO4N 1 Q F₁.1) -
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 ∧
    latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
        (schwartzO4N 1 R₃₅ F₁.1) -
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 := by
  intro φ_m R₃₅
  have hzQ := latticeSchwinger_zero_o4_sub_eq_zero C.continuous_wilsonPlaq
    (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m Q F₀.1
  have hz35 := latticeSchwinger_zero_o4_sub_eq_zero C.continuous_wilsonPlaq
    (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m R₃₅ F₀.1
  have ho_id := centred_aff_plaqCube_one_zero C.continuous_wilsonPlaq
    (Z_lat m) (β_lat m) (a_lat m) (N_lat m) F₁.1
  have ho_1 : latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 :=
    ho_id.2.2
  have ho_Q : latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
      (schwartzO4N 1 Q F₁.1) = 0 :=
    (centred_aff_plaqCube_one_zero C.continuous_wilsonPlaq
      (Z_lat m) (β_lat m) (a_lat m) (N_lat m) (schwartzO4N 1 Q F₁.1)).2.2
  have ho_35 : latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
      (schwartzO4N 1 R₃₅ F₁.1) = 0 :=
    (centred_aff_plaqCube_one_zero C.continuous_wilsonPlaq
      (Z_lat m) (β_lat m) (a_lat m) (N_lat m) (schwartzO4N 1 R₃₅ F₁.1)).2.2
  refine ⟨hzQ.1, hzQ.2.1, hzQ.2.2, hz35.2.2, ho_id.2.1, ho_1, ?_, ?_⟩
  · rw [ho_Q, ho_1, sub_self]
  · rw [ho_35, ho_1, sub_self]

/-- **Exact Finite-Rung `k = 0` and `k = 1` Pythagorean `(3/5, 4/5)` Vanishing on `FaithfulGaugeCarrier`
    (`faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero`):**
    Companion finite-rung `k = 0, 1` exact rotational vanishing theorem for any
    `F_car : FaithfulGaugeCarrier G d` (covering reducible faithful spinor representations). -/
theorem faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat Z_lat : ℕ → ℝ) (m : ℕ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F₀ : OffDiagSchwartzSubmodule 0) (F₁ : OffDiagSchwartzSubmodule 1) :
    let φ_m := faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))
    let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    (∀ x : SpacetimeN 0, siteCorr F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 x = 1) ∧
    ((∫ x : SpacetimeN 0, F₀.1 (o4EquivN 0 Q x)) = ∫ x : SpacetimeN 0, F₀.1 x) ∧
    latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0
        (schwartzO4N 0 Q F₀.1) -
      latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 F₀.1 = 0 ∧
    latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0
        (schwartzO4N 0 R₃₅ F₀.1) -
      latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 0 F₀.1 = 0 ∧
    (∀ x : SpacetimeN 1, siteCorr F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 x = 0) ∧
    latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 ∧
    latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
        (schwartzO4N 1 Q F₁.1) -
      latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 ∧
    latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
        (schwartzO4N 1 R₃₅ F₁.1) -
      latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 := by
  intro φ_m R₃₅
  have hs := faithful_wilsonPlaq_continuous F_car
  have hzQ := latticeSchwinger_zero_o4_sub_eq_zero hs
    (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m Q F₀.1
  have hz35 := latticeSchwinger_zero_o4_sub_eq_zero hs
    (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m R₃₅ F₀.1
  have ho_id := centred_aff_plaqCube_one_zero hs
    (Z_lat m) (β_lat m) (a_lat m) (N_lat m) F₁.1
  have ho_1 : latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1 F₁.1 = 0 :=
    ho_id.2.2
  have ho_Q : latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
      (schwartzO4N 1 Q F₁.1) = 0 :=
    (centred_aff_plaqCube_one_zero hs
      (Z_lat m) (β_lat m) (a_lat m) (N_lat m) (schwartzO4N 1 Q F₁.1)).2.2
  have ho_35 : latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) φ_m 1
      (schwartzO4N 1 R₃₅ F₁.1) = 0 :=
    (centred_aff_plaqCube_one_zero hs
      (Z_lat m) (β_lat m) (a_lat m) (N_lat m) (schwartzO4N 1 R₃₅ F₁.1)).2.2
  refine ⟨hzQ.1, hzQ.2.1, hzQ.2.2, hz35.2.2, ho_id.2.1, ho_1, ?_, ?_⟩
  · rw [ho_Q, ho_1, sub_self]
  · rw [ho_35, ho_1, sub_self]

end LowArityExactRotationalVanishing

/-!
## Section 3: Full `RS3b` `hrot` Pythagorean `(3/5, 4/5)` Limit & Continuum `O(4)` / `SO(4)` Weld

Combining Sections 1 and 2 with `PlaquetteBCHSymanzikExpansion4D`, `AnisotropyDim6Suppression4D`,
`ContinuumO4Restoration4D`, `OneRotationDistribution4D`, and `UniqueCauchyLimitAndFlow4D`:
1. `symanzik_bch_dim6_canonicalScale_weld` unites sixth-order BCH hypercube action expansion,
   `SignedPerm4` odd-parity `O(a⁵)` cancellation in `ymExpect4D`, canonical `a⁶ · a⁻⁴ = a²` scaling
   with `a² (1 + |log a|)^p → 0`, spin-4 `(3/5, 4/5)` evaluation `-288 / 625`, and irrationality of
   `arccos(3 / 5) / π`;
2. Because `k = 0` and `k = 1` vanish identically at every finite rung, assuming `0 < a_lat m`,
   `a_lat → 0`, `N_lat * a_lat → ∞`, and separated `O(4)`-kernel `O(a_m² (1 + |log a_m|)^{p_k})`
   approximation `happrox_ge2` **only** for `2 ≤ k` suffices to establish `RS3b`'s `hrot` across all
   `k : ℕ` (both for `rescaledCubeField` and for `faithfulRescaledCubeField`);
3. Along any convergent subsequence `ν` satisfying `hconv` and shell `L¹` bounds `hL1`, finite-rung
   `SignedPerm4` symmetry + vanishing Pythagorean `(3/5, 4/5)` defect upgrades any continuum
   `OffDiagSchwartzSubmodule` limit `S` (and any global `TemperedDistribution` obeying `hsgn` and
   `hrot35`) to full `O(4)` and `SO(4)` rotational invariance.
-/

section PythagoreanLimitAndContinuumO4SO4Weld

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma canonicalScale_and_log_suppression_local
    (c_R : ℝ)
    {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (C : ℝ) (p : ℕ) :
    (∀ m : ℕ, (a_lat m) ^ 6 * canonicalCubeScale c_R a_lat m = c_R⁻¹ * (a_lat m) ^ 2) ∧
      Tendsto (fun m : ℕ ↦ C * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p) atTop (𝓝 0) := by
  have hscale : ∀ m : ℕ, (a_lat m) ^ 6 * canonicalCubeScale c_R a_lat m = c_R⁻¹ * (a_lat m) ^ 2 := by
    intro m
    unfold canonicalCubeScale
    have hne : a_lat m ≠ 0 := (ha_pos m).ne'
    field_simp [hne]
  refine ⟨hscale, ?_⟩
  have hcore : Tendsto (fun m : ℕ ↦ (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p) atTop (𝓝 0) := by
    have hev1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 := ha_zero.eventually (eventually_le_nhds one_pos)
    let K_p : ℝ := ((p + 1 : ℕ) : ℝ) ^ (p + 1)
    have hup : Tendsto (fun m : ℕ ↦ K_p * a_lat m) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul K_p
    refine squeeze_zero' (Eventually.of_forall fun m ↦ by positivity) ?_ hup
    filter_upwards [hev1] with m hm1
    set a := a_lat m
    have ha : 0 < a := ha_pos m
    have hinv_ge1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr hm1
    have hL_nn : 0 ≤ Real.log (a⁻¹) := Real.log_nonneg hinv_ge1
    have habs_log : |Real.log a| = Real.log (a⁻¹) := by
      rw [abs_of_nonpos (Real.log_nonpos ha.le hm1), ← Real.log_inv]
    rw [habs_log]
    set L_log : ℝ := Real.log (a⁻¹)
    have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    have hp1_ge1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    set z : ℝ := L_log / ((p + 1 : ℕ) : ℝ)
    have hz_nn : 0 ≤ z := div_nonneg hL_nn hp1_pos.le
    have hlin : 1 + L_log ≤ ((p + 1 : ℕ) : ℝ) * (1 + z) := by
      dsimp [z]
      have hmul : ((p + 1 : ℕ) : ℝ) * (1 + L_log / ((p + 1 : ℕ) : ℝ)) = ((p + 1 : ℕ) : ℝ) + L_log := by
        field_simp [hp1_pos.ne']
      rw [hmul]
      linarith [hp1_ge1]
    have hpow_le : (1 + L_log) ^ p ≤ K_p * (1 + z) ^ (p + 1) := by
      calc (1 + L_log) ^ p
          ≤ (1 + L_log) ^ (p + 1) := pow_le_pow_right₀ (by linarith [hL_nn]) (Nat.le_succ p)
        _ ≤ (((p + 1 : ℕ) : ℝ) * (1 + z)) ^ (p + 1) :=
            pow_le_pow_left₀ (by linarith [hL_nn]) hlin (p + 1)
        _ = K_p * (1 + z) ^ (p + 1) := by rw [mul_pow]
    have hexp_bound : (1 + z) ^ (p + 1) ≤ a⁻¹ := by
      have h1z : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      calc (1 + z) ^ (p + 1)
          ≤ (Real.exp z) ^ (p + 1) := pow_le_pow_left₀ (by linarith [hz_nn]) h1z (p + 1)
        _ = Real.exp (((p + 1 : ℕ) : ℝ) * z) := (Real.exp_nat_mul z (p + 1)).symm
        _ = Real.exp L_log := by
            congr 1
            dsimp [z]
            field_simp [hp1_pos.ne']
        _ = a⁻¹ := Real.exp_log (inv_pos.mpr ha)
    calc a ^ 2 * (1 + L_log) ^ p
        ≤ a ^ 2 * (K_p * (1 + z) ^ (p + 1)) := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg a)
      _ ≤ a ^ 2 * (K_p * a⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_bound (by positivity)) (sq_nonneg a)
      _ = K_p * a := by field_simp [ha.ne']
  have hC := hcore.const_mul C
  simpa [mul_assoc] using hC

/-- **Unified BCH `O(a⁶)` Curvature, `O(a⁵)` Parity Cancellation, and Canonical `O(a²)` Suppression Weld
    (`symanzik_bch_dim6_canonicalScale_weld`):**
    Under bounded tangent-algebra gauge generators (`hA`, `hM₀`, `hA_bdd`, `haM`), continuous Symanzik
    observable decomposition `F_full = F_even + a⁵ F_odd + R₆` with `SignedPerm4`-odd `F_odd` and
    `|R₆| ≤ M₆ a⁶` (`hdecomp`, `hodd`, `hR₆`), and positive vanishing lattice spacing (`ha_pos`,
    `ha_zero`) at arbitrary scale parameter `c_R : ℝ`, composes `plaqCubeCellField_const_o4Scalar_bch_o6_bound`,
    `ymExpect4D_symanzik_odd_vanishes_and_o6_bound`, `canonicalCubeScale` `a⁶ · a⁻⁴ = c_R⁻¹ a²` log-suppression,
    `quarticHarmonic4_rot01Matrix_and_pythagorean35_eval`, and `irrational_arccos_three_fifths_div_pi`. -/
theorem symanzik_bch_dim6_canonicalScale_weld
    (L : IsCompactConnectedSimpleLieGroup G)
    (c_R : ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (β_lat : ℕ → ℝ) (m : ℕ) (g : SignedPerm4)
    {A : Fin 4 → Matrix (Fin L.repDim) (Fin L.repDim) ℂ}
    (hA : ∀ μ, A μ ∈ lieTangent (carrierRange L) (isClosed_carrierRange L))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hA_bdd : ∀ μ, frobNorm (A μ) ≤ M₀)
    (haM : |a_lat m| * M₀ ≤ 1)
    (x : Site4D (cube4 (N_lat m)))
    (M₆ C : ℝ) (p : ℕ)
    {F_full F_even F_odd R₆ : (Link4D (cube4 (N_lat m)) → carrierRange L) → ℝ}
    (hF_full : Continuous F_full) (hF_even : Continuous F_even) (hF_odd : Continuous F_odd)
    (hdecomp : ∀ W : Link4D (cube4 (N_lat m)) → carrierRange L,
      F_full W = F_even W + (a_lat m) ^ 5 * F_odd W + R₆ W)
    (hodd : ∀ W : Link4D (cube4 (N_lat m)) → carrierRange L,
      F_odd (actConfIso (carrierRange L) g W) = -F_odd W)
    (hR₆ : ∀ W : Link4D (cube4 (N_lat m)) → carrierRange L, |R₆ W| ≤ M₆ * (a_lat m) ^ 6) :
    let hX : ∀ e : Link4D (cube4 (N_lat m)),
        A e.2 ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) := fun e ↦ hA e.2
    (|(1 - plaqCubeCellField (matrixPlaq L) x (expLinkCarrierRange L (a_lat m) (fun e ↦ A e.2) hX)) -
        ((a_lat m) ^ 4 / (12 * (L.repDim : ℝ))) *
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            frobNorm (lieBrack (A pq.1.1) (A pq.1.2)) ^ 2| ≤
      (26 / (L.repDim : ℝ)) * M₀ ^ 6 * (a_lat m) ^ 6) ∧
    (ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (fun U ↦ F_odd (fun e ↦ carrierOnto L (U e))) = 0 ∧
      |ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (fun U ↦ F_full (fun e ↦ carrierOnto L (U e))) -
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (fun U ↦ F_even (fun e ↦ carrierOnto L (U e)))| ≤
        M₆ * (a_lat m) ^ 6) ∧
    ((a_lat m) ^ 6 * canonicalCubeScale c_R a_lat m = c_R⁻¹ * (a_lat m) ^ 2 ∧
      Tendsto (fun r : ℕ ↦ C * (a_lat r) ^ 2 * (1 + |Real.log (a_lat r)|) ^ p) atTop (𝓝 0)) ∧
    (quarticHarmonic4 ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) -
        quarticHarmonic4 (axisVec4 0) = -(288 / 625 : ℝ) ∧
      Irrational (Real.arccos (3 / 5) / Real.pi)) := by
  intro hX
  have hbch := (plaqCubeCellField_const_o4Scalar_bch_o6_bound L (a_lat m) hA hM₀ hA_bdd x haM).2
  have hsym := ymExpect4D_symanzik_odd_vanishes_and_o6_bound L (β_lat m) (a_lat m) M₆ (N_lat m) g
    hF_full hF_even hF_odd hdecomp hodd hR₆
  have hdim6 := canonicalScale_and_log_suppression_local c_R ha_pos ha_zero C p
  exact ⟨hbch, ⟨hsym.2.1, hsym.2.2⟩, ⟨hdim6.1 m, hdim6.2⟩,
    ⟨quarticHarmonic4_rot01Matrix_and_pythagorean35_eval.2.1,
      Aperanton.UniqueCauchyLimitAndFlow4D.irrational_arccos_three_fifths_div_pi⟩⟩

/-- **Full All-Order `RS3b` `hrot` Limit on `rescaledCubeField` from `2 ≤ k` Kernel Approximation
    (`rescaled_hrot_of_ge2_o4Kernel_log_bound`):**
    Given `0 < a_lat m`, `a_lat → 0`, `N_lat * a_lat → ∞`, and separated `2 ≤ k` `O(4)`-kernel
    approximation `happrox_ge2` of order `O(a_m² (1 + |log a_m|)^{p_k})`, discharges `k = 0` and
    `k = 1` identically at every finite rung `m` via
    `rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero` and `2 ≤ k` via
    `AnisotropyDim6Suppression4D` (`dim6_canonicalScale_and_log_suppression` +
    `norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq`). -/
theorem rescaled_hrot_of_ge2_o4Kernel_log_bound
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (happrox_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y - K_iso m y| ≤
            C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k) :
    ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0) := by
  intro k F
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero C N_lat a_lat β_lat Z_lat m 1
      F (0 : OffDiagSchwartzSubmodule 1)).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero C N_lat a_lat β_lat Z_lat m 1
        (0 : OffDiagSchwartzSubmodule 0) F).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := by omega
      obtain ⟨δ, R, hsep⟩ := F.2
      have hδ : 0 < δ := hsep.1
      have hR : 0 < R := hsep.2.1
      obtain ⟨K_iso, C_k, p_k, _hCk_nn, hK_o4, hev_app⟩ := happrox_ge2 hk2 hδ
      have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
        hIR.eventually (eventually_gt_atTop (4 * R))
      set I_F : ℝ := ∫ y : SpacetimeN (k₂ + 2), ‖F.1 y‖
      have hdecay :=
        (canonicalScale_and_log_suppression_local 1 ha_pos ha_zero (2 * C_k * I_F) p_k).2
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [hev_app, hball_ev] with m hm_app hm_ball
      set C_eff : ℝ := C_k * (1 + |Real.log (a_lat m)|) ^ p_k
      have hsub_ball : ∀ y : SpacetimeN (k₂ + 2),
          (∀ i : Fin (k₂ + 2), euclidNormSq4 (y i) ≤ R ^ 2) →
          (∀ i : Fin (k₂ + 2), euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) := by
        intro y hy i
        have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
        exact (hy i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
      have hbnd := norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq
        C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) F hsep
        (hK_o4 m) C_eff
        (fun y hy_sh hy_bd ↦ by
          have h := hm_app y hy_sh (hsub_ball y hy_bd)
          calc |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) y -
                K_iso m y|
              ≤ C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := h
            _ = C_eff * (a_lat m) ^ 2 := by dsimp [C_eff]; ring)
      calc ‖latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2)
              (schwartzO4N (k₂ + 2) (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
            latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) F.1‖
          ≤ (2 * C_eff * (a_lat m) ^ 2) * I_F := hbnd
        _ = 2 * C_k * I_F * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := by
            dsimp [C_eff]; ring

/-- **Full All-Order `hrot` Limit on `FaithfulGaugeCarrier` from `2 ≤ k` Kernel Approximation
    (`faithful_hrot_of_ge2_o4Kernel_log_bound`):**
    Given `0 < a_lat m`, `a_lat → 0`, `N_lat * a_lat → ∞`, and separated `2 ≤ k` `O(4)`-kernel
    approximation `happrox_ge2` of order `O(a_m² (1 + |log a_m|)^{p_k})`, establishes the all-order
    Pythagorean `(3/5, 4/5)` limit for `faithfulRescaledCubeField`. -/
theorem faithful_hrot_of_ge2_o4Kernel_log_bound
    {d : ℕ} (F_car : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (happrox_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y - K_iso m y| ≤
            C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k) :
    ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0) := by
  intro k F
  rcases k with _ | k₁
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_car N_lat a_lat β_lat Z_lat m 1
      F (0 : OffDiagSchwartzSubmodule 1)).2.2.2.1.symm
  · rcases k₁ with _ | k₂
    · refine tendsto_const_nhds.congr fun m ↦ ?_
      exact (faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero F_car N_lat a_lat β_lat Z_lat m 1
        (0 : OffDiagSchwartzSubmodule 0) F).2.2.2.2.2.2.2.symm
    · have hk2 : 2 ≤ k₂ + 2 := by omega
      obtain ⟨δ, R, hsep⟩ := F.2
      have hδ : 0 < δ := hsep.1
      have hR : 0 < R := hsep.2.1
      obtain ⟨K_iso, C_k, p_k, _hCk_nn, hK_o4, hev_app⟩ := happrox_ge2 hk2 hδ
      have hball_ev : ∀ᶠ m : ℕ in atTop, 4 * R < (N_lat m : ℝ) * a_lat m :=
        hIR.eventually (eventually_gt_atTop (4 * R))
      set I_F : ℝ := ∫ y : SpacetimeN (k₂ + 2), ‖F.1 y‖
      have hdecay :=
        (canonicalScale_and_log_suppression_local 1 ha_pos ha_zero (2 * C_k * I_F) p_k).2
      refine squeeze_zero_norm' ?_ hdecay
      filter_upwards [hev_app, hball_ev] with m hm_app hm_ball
      set C_eff : ℝ := C_k * (1 + |Real.log (a_lat m)|) ^ p_k
      have hsub_ball : ∀ y : SpacetimeN (k₂ + 2),
          (∀ i : Fin (k₂ + 2), euclidNormSq4 (y i) ≤ R ^ 2) →
          (∀ i : Fin (k₂ + 2), euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) := by
        intro y hy i
        have hR_lt : R ≤ (N_lat m : ℝ) * a_lat m / 4 := by linarith
        exact (hy i).trans (pow_le_pow_left₀ hR.le hR_lt 2)
      have hbnd := norm_latticeSchwinger_rot01_sub_le_of_o4Kernel_sq
        F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) F hsep
        (hK_o4 m) C_eff
        (fun y hy_sh hy_bd ↦ by
          have h := hm_app y hy_sh (hsub_ball y hy_bd)
          calc |siteCorr F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) y -
                K_iso m y|
              ≤ C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := h
            _ = C_eff * (a_lat m) ^ 2 := by dsimp [C_eff]; ring)
      calc ‖latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2)
              (schwartzO4N (k₂ + 2) (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
            latticeSchwinger F_car.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (faithfulRescaledCubeField F_car (Z_lat m) (β_lat m) (cube4 (N_lat m))) (k₂ + 2) F.1‖
          ≤ (2 * C_eff * (a_lat m) ^ 2) * I_F := hbnd
        _ = 2 * C_k * I_F * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k := by
            dsimp [C_eff]; ring

/-- **Global `TemperedDistribution` Upgrade from `SignedPerm4` + Pythagorean `(3/5, 4/5)` to Full
    `O(4)` and `SO(4)` Invariance (`tempered_o4_and_so4_of_signedPerm4_and_rot01`):**
    Composes `OneRotationDistribution4D.temperedDistribution_o4_of_perm_and_rot01` to upgrade
    `SignedPerm4` invariance plus invariance under `rot01Orthogonal (3/5) (4/5)` to all of `O(4)`
    and `SO(4) = Matrix.specialOrthogonalGroup (Fin 4) ℝ`. -/
theorem tempered_o4_and_so4_of_signedPerm4_and_rot01 {n : ℕ}
    (T : TemperedDistribution (SpacetimeN n) ℂ)
    (hsgn : ∀ (g : SignedPerm4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n (toOrthogonal g) F) = T F)
    (hrot35 : ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      T (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = T F) :
    (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n Q F) = T F) ∧
    (∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n ⟨R.1, R.2.1⟩ F) = T F) := by
  have ho4 := temperedDistribution_o4_of_perm_and_rot01 T (fun σ F ↦ hsgn (ofPerm σ) F) hrot35
  exact ⟨ho4, fun R F ↦ ho4 ⟨R.1, R.2.1⟩ F⟩

/-- **Continuum `OffDiagSchwartzSubmodule` Upgrade from `SignedPerm4` + Pythagorean `(3/5, 4/5)`
    to Full `O(4)` and `SO(4)` (`continuum_o4_and_so4_of_signedPerm4_and_asymptotic_rot01`):**
    Along any subsequence `ν` where `latticeSchwinger` converges to `S` on `OffDiagSchwartzSubmodule`
    with shell `L¹` bounds, `(cellActSite g, actConfIso G g)` covariance + vanishing `(3/5, 4/5)`
    defect along `ν` upgrades `S` to full `SignedPerm4`, `O(4)`, and `SO(4)` invariance. -/
theorem continuum_o4_and_so4_of_signedPerm4_and_asymptotic_rot01
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_sgn : ∀ (m : ℕ) (g : SignedPerm4)
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellActSite g (isoCompat (N_lat m) g) x) (actConfIso G g U) = φ_lat m x U)
    (ν : ℕ → ℕ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)))
    (hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hrot35_lim : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n F.1)
        atTop (𝓝 0)) :
    (∀ (n : ℕ) (g : SignedPerm4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n (toOrthogonal g) F) = S n F) ∧
    (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F) ∧
    (∀ (n : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n ⟨R.1, R.2.1⟩ F) = S n F) := by
  have hsgn_S : ∀ (n : ℕ) (g : SignedPerm4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n (toOrthogonal g) F) = S n F := by
    intro n g F
    refine tendsto_nhds_unique (hconv n (offDiagO4N n (toOrthogonal g) F))
      ((hconv n F).congr fun k ↦ ?_)
    exact (latticeSchwinger_signedPerm_eq g hs_conj hs_inv (β_lat (ν k)) (ha_pos (ν k))
      (φ_lat (ν k)) (hφ_sgn (ν k) g) n F.1).symm
  have hrot_S : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = S n F := by
    intro n F
    have hdiff := (hconv n (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F)).sub
      (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (hrot35_lim n F))
  have ho4 := continuum_o4_of_perm_and_rot01 S hL1 (fun n σ F ↦ hsgn_S n (ofPerm σ) F) hrot_S
  exact ⟨hsgn_S, ho4, fun n R F ↦ ho4 n ⟨R.1, R.2.1⟩ F⟩

/-- **Master Wall-3 Closing Weld (`rescaled_hrot_and_continuum_o4_so4_restoration`):**
    For any compact connected simple Lie group `(G, L)` along `(N_lat, a_lat, β_lat, Z_lat)` with
    `2 ≤ k` separated `O(4)`-kernel `O(a_m² (1 + |log a_m|)^{p_k})` bounds:
    1. Full `RS3b` `hrot` Pythagorean `(3/5, 4/5)` rotational convergence holds for all `k : ℕ`;
    2. Along every convergent subsequence `ν` (`StrictMono ν`) whose limit `S` satisfies shell `L¹`
       bounds, `S` is invariant under all `384` `SignedPerm4` transformations, all `Q ∈ O(4)`, and
       all proper relativistic Euclidean rotations `R ∈ SO(4)`. -/
theorem rescaled_hrot_and_continuum_o4_so4_restoration
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat Z_lat : ℕ → ℝ)
    (happrox_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (C_k : ℝ) (p_k : ℕ),
        0 ≤ C_k ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
          K_iso m (o4EquivN k Q y) = K_iso m y) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          (∀ i : Fin k, euclidNormSq4 (y i) ≤ ((N_lat m : ℝ) * a_lat m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k y - K_iso m y| ≤
            C_k * (a_lat m) ^ 2 * (1 + |Real.log (a_lat m)|) ^ p_k) :
    (∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m))) k F.1)
        atTop (𝓝 0)) ∧
    (∀ {ν : ℕ → ℕ}, StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k))
            (cube4 (N_lat (ν k))) (a_lat (ν k))
            (rescaledCubeField L.carrier (Z_lat (ν k)) (β_lat (ν k)) (cube4 (N_lat (ν k)))) n F.1)
            atTop (𝓝 (S n F))) →
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖) →
        (∀ (n : ℕ) (g : SignedPerm4) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n (toOrthogonal g) F) = S n F) ∧
        (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n Q F) = S n F) ∧
        (∀ (n : ℕ) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagO4N n ⟨R.1, R.2.1⟩ F) = S n F)) := by
  have hrot := rescaled_hrot_of_ge2_o4Kernel_log_bound L.carrier N_lat a_lat ha_pos ha_zero hIR
    β_lat Z_lat happrox_ge2
  refine ⟨hrot, fun {ν} hν S hconv hL1 ↦ ?_⟩
  exact continuum_o4_and_so4_of_signedPerm4_and_asymptotic_rot01
    N_lat a_lat ha_pos β_lat L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m ↦ rescaledCubeField L.carrier (Z_lat m) (β_lat m) (cube4 (N_lat m)))
    (fun m g x U ↦ aff_signedPerm_invariant g _ _ (plaqCubeCellField L.carrier.wilsonPlaq)
      (plaqCubeCellField_signedPerm_iso g L.carrier.wilsonPlaq
        L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv) x U)
    ν S hconv hL1 (fun n F ↦ (hrot n F).comp hν.tendsto_atTop)

end PythagoreanLimitAndContinuumO4SO4Weld

/-!
## Section 4: Two-Sided Taxicab Anisotropy Controls (`3/5 + 4/5 = 7/5 ≠ 1`)

To confirm that `O(a²)` Symanzik suppression of dimension-6 anisotropy is genuinely indispensable,
we examine an unimproved `O(a⁰)` taxicab correlation kernel `exp(-‖x₀ - x₁‖₁)`. Although it obeys
exact invariance under **all `384` elements** of `SignedPerm4` (both as a global `TemperedDistribution`
`taxicabGlobalDist2` and as an off-diagonal functional `taxicabOffDiagTwoPoint`), rotating the unit
axis vector `axisVec4 0 = (1, 0, 0, 0)` by the Pythagorean `(3/5, 4/5)` rotation changes its `ℓ¹`
taxicab length from `1` to `3/5 + 4/5 = 7/5 ≠ 1`, breaking `(3/5, 4/5)`, `SO(4)`, and `O(4)`
rotational symmetry.
-/

section TaxicabAnisotropyControls

private lemma taxicabOffDiagTwoPoint_signedPerm4_eq (g : SignedPerm4)
    (F : OffDiagSchwartzSubmodule 2) :
    taxicabOffDiagTwoPoint (offDiagO4N 2 (toOrthogonal g) F) = taxicabOffDiagTwoPoint F := by
  change taxicabTwoPoint (offDiagO4N 2 (toOrthogonal g) F) = taxicabTwoPoint F
  unfold taxicabTwoPoint
  let Q := toOrthogonal g
  have hpoint : ∀ x : SpacetimeN 2,
      (offDiagO4N 2 Q F).1 x *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) =
        F.1 (o4EquivN 2 Q x) *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab
            (o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1)) : ℝ) : ℂ) := by
    intro x
    have hsub : o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1 = Q.1.mulVec (x 0 - x 1) := by
      change Q.1.mulVec (x 0) - Q.1.mulVec (x 1) = Q.1.mulVec (x 0 - x 1)
      exact (Matrix.mulVec_sub Q.1 (x 0) (x 1)).symm
    rw [hsub, taxicab_toOrthogonal_eq g (x 0 - x 1)]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN 2 Q).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN 2 Q)
    (fun y : SpacetimeN 2 ↦
      F.1 y * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (y 0 - y 1)) : ℝ) : ℂ))

/-- **Two-Sided `O(a⁰)` Taxicab Anisotropy Control
    (`taxicab_signedPerm4_invariant_yet_fails_pythagorean_and_o4`):**
    1. On `axisVec4 0 = (1, 0, 0, 0)`, the `ℓ¹` taxicab length equals `1`, whereas under
       `rot01Matrix (3 / 5) (4 / 5)` it jumps to `3 / 5 + 4 / 5 = 7 / 5 ≠ 1`;
    2. `rot01Orthogonal (3 / 5) (4 / 5) _ ∉ Set.range SignedPerm4.toOrthogonal`;
    3. Both `taxicabGlobalDist2` and `taxicabOffDiagTwoPoint` are invariant under all `384` elements
       `g : SignedPerm4`;
    4. Both `taxicabGlobalDist2` and `taxicabOffDiagTwoPoint` strictly fail invariance under
       `rot01Orthogonal (3 / 5) (4 / 5) _`, fail `SO(4)` invariance, and fail `O(4)` invariance. -/
theorem taxicab_signedPerm4_invariant_yet_fails_pythagorean_and_o4 :
    Aperanton.OneRotationRadial.taxicab (axisVec4 0) = 1 ∧
    Aperanton.OneRotationRadial.taxicab ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) = 7 / 5 ∧
    Aperanton.OneRotationRadial.taxicab ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) ≠
      Aperanton.OneRotationRadial.taxicab (axisVec4 0) ∧
    rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∉ Set.range SignedPerm4.toOrthogonal ∧
    (∀ (g : SignedPerm4) (F : SchwartzMap (SpacetimeN 2) ℂ),
      taxicabGlobalDist2 (schwartzO4N 2 (toOrthogonal g) F) = taxicabGlobalDist2 F) ∧
    (∃ F : SchwartzMap (SpacetimeN 2) ℂ,
      taxicabGlobalDist2 (schwartzO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
        taxicabGlobalDist2 F) ∧
    (∀ (g : SignedPerm4) (F : OffDiagSchwartzSubmodule 2),
      taxicabOffDiagTwoPoint (offDiagO4N 2 (toOrthogonal g) F) = taxicabOffDiagTwoPoint F) ∧
    (∃ F : OffDiagSchwartzSubmodule 2,
      taxicabOffDiagTwoPoint (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
        taxicabOffDiagTwoPoint F) ∧
    (¬ ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      taxicabOffDiagTwoPoint (offDiagO4N 2 ⟨R.1, R.2.1⟩ F) = taxicabOffDiagTwoPoint F) ∧
    (¬ ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      taxicabOffDiagTwoPoint (offDiagO4N 2 Q F) = taxicabOffDiagTwoPoint F) := by
  have htax0 : Aperanton.OneRotationRadial.taxicab (axisVec4 0) = 1 := by
    unfold Aperanton.OneRotationRadial.taxicab
    rw [Fin.sum_univ_four]
    simp [axisVec4]
  have htax35 : Aperanton.OneRotationRadial.taxicab
      ((rot01Matrix (3 / 5) (4 / 5)).mulVec (axisVec4 0)) = 7 / 5 := by
    unfold Aperanton.OneRotationRadial.taxicab
    rw [Fin.sum_univ_four]
    simp [rot01Matrix, axisVec4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num
  have hnot_so4 : ¬ ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      taxicabOffDiagTwoPoint (offDiagO4N 2 ⟨R.1, R.2.1⟩ F) = taxicabOffDiagTwoPoint F := by
    intro hall
    obtain ⟨F, hne⟩ := taxicabOffDiagTwoPoint_not_o4.2
    let R₃₅ := Aperanton.UniqueCauchyLimitAndFlow4D.rot345SO4
    have heq_orth : (⟨R₃₅.1, R₃₅.2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
        rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) := Subtype.ext rfl
    have hF := hall R₃₅ F
    rw [heq_orth] at hF
    exact hne hF
  exact ⟨htax0, htax35, by linarith, signedPerm4_range_closed_ne_top.2.2,
    taxicabGlobalDist2_signedPerm_and_not_o4.1, taxicabGlobalDist2_signedPerm_and_not_o4.2.1,
    taxicabOffDiagTwoPoint_signedPerm4_eq, taxicabOffDiagTwoPoint_not_o4.2,
    hnot_so4, taxicabOffDiagTwoPoint_not_o4.1⟩

end TaxicabAnisotropyControls

end

end Aperanton.RescaledPythagoreanRotLimit4D

#print axioms Aperanton.RescaledPythagoreanRotLimit4D.faithfulRescaledCubeField_laws
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.rescaled_and_faithful_signedPerm4_expect_and_dyadic_schwinger_eq
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.rescaled_and_faithful_latticeSchwinger_signedPerm_eq
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.rescaledCubeField_zero_and_one_pythagorean_rot_eq_zero
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.faithfulRescaledCubeField_zero_and_one_pythagorean_rot_eq_zero
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.symanzik_bch_dim6_canonicalScale_weld
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.rescaled_hrot_of_ge2_o4Kernel_log_bound
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.faithful_hrot_of_ge2_o4Kernel_log_bound
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.tempered_o4_and_so4_of_signedPerm4_and_rot01
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.continuum_o4_and_so4_of_signedPerm4_and_asymptotic_rot01
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.rescaled_hrot_and_continuum_o4_so4_restoration
#print axioms Aperanton.RescaledPythagoreanRotLimit4D.taxicab_signedPerm4_invariant_yet_fails_pythagorean_and_o4
