/-
  Multi-Channel Curvature Reconstruction, Conserved Stress-Energy Tensor, Forward-Tube Holomorphy,
  and Short-Distance Product Expansion in Four Dimensions
  (`Aperanton.MultiChannelWightmanAndEMT4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW EUCLIDEAN CURVATURE CORRELATIONS BECOME RELATIVISTIC GLUEBALLS,
  CONSERVED SPACETIME MOMENTUM, AND SHORT-DISTANCE ASYMPTOTIC FREEDOM
  =====================================================================================================

  In earlier chapters of four-dimensional gauge physics, a subatomic force field on a periodic
  grid `cube4 N` assigns a group element `U(x, μ) ∈ G` of a compact non-abelian symmetry group `G`
  to every directed bond `(x, μ)` of four-dimensional Euclidean space. Summing over all field
  configurations with the Haar volume and the Boltzmann weight `exp(β * ∑_p s(U_p))` defines a
  statistical ensemble at grid spacing `a > 0` and bare stiffness `β > 0`.

  Yet a physical relativistic particle theory in real Minkowski spacetime `(t, x_1, x_2, x_3)`
  requires much more than a single scalar correlation limit:

  1. A RICH SPECTRUM OF SPIN, PARITY, AND LOOP EXCITATIONS (`MC1` & `MC3`):
     Because non-abelian force carriers interact with themselves even in empty space, they bind into
     color-neutral composite states ("glueballs") carrying distinct rotational spins, parities, and
     charge-conjugation quantum numbers:
     - The scalar `0^{++}` density (`plaqCubeCellField`), even under reflections, measuring total
       squared field strength `E^2 + B^2`;
     - The pseudoscalar `0^{-+}` density (`plaqDualPseudoscalarField`), odd under reflections,
       measuring the topological alignment `E · B` between electric and magnetic components;
     - The symmetric rank-2 `2^{++}` stress-energy density (`plaqStressTensorFieldCov μ ν`), measuring
       directional energy density, momentum flux, and shear stress;
     - The full 21-component quadratic curvature tensor (`latticeCurvQuadRaw`), which decomposes into
       `0^{++} ⊕ 0^{-+} ⊕ 2^{++}` together with a 10-dimensional Weyl-like Hodge-odd sector;
     - Arbitrarily high-dimension displaced plaquette words (`DisplacedPlaqMonomial4D`) and real or
       imaginary traces around closed lattice paths (`ClosedLoopPoly4D`), plus an auxiliary closed-loop
       sector (`embedAuxLoopPoly4D`) accommodating reducible faithful representations such as the
       Dirac spinor `S_+ ⊕ S_-` of `Spin(4k)` where no single irreducible representation is faithful.

     Section 1 constructs the countable four-summand index `FullChannelIdx4D`, assigns classical
     engineering dimensions and Euclidean-to-Minkowski Wick phases, and proves gauge invariance,
     shift covariance, finite-radius locality, continuity, zero-point normalization, and the exact
     Euclidean diagonal trace identity across the entire multi-channel lattice tower.

  2. ANALYTIC CONTINUATION ACROSS THE FORWARD TUBE (`MC2`, `CP-10`):
     Passing from Euclidean imaginary time `τ = i t` back to real relativistic time `t` relies on the
     positivity of energy: when four-momenta `q = (E, p⃗)` lie in the closed forward light cone
     `E ≥ |p⃗| ≥ 0`, the complexified translation factor `exp(i q · x - q · y)` decays exponentially
     whenever the imaginary spacetime vector `y` lies in `ForwardCone4D` (`y_0 > |y⃗|`). Section 2
     proves that every core continuum theory reconstructed via `groundedCore_of_offDiagLimit` — and
     every full multi-channel Hilbert extension intertwining isometrically into an Osterwalder–Schrader
     Hilbert space — satisfies weak continuity up to the real boundary `y = 0` on
     `Set.univ ×ˢ ClosedForwardCone4D` and coordinatewise complex differentiability throughout the
     open forward cone `ForwardCone4D`, ruling out discontinuous stand-in semigroups.

  3. MULTI-CHANNEL BOUNDARY DISTRIBUTIONS AND COVARIANT LORENTZ TENSORS (`MC3`, `JW-1`):
     Section 3 takes tempered distributional boundary values `boundedImBoundaryWightman` of holomorphic
     multi-channel forward-tube kernels as `ε → 0⁺`, deriving translation invariance automatically
     and packaging proper orthochronous Lorentz transformations (`Λ.mat`), Borchers state inner
     products, `[1/2, 1]` unit Schwartz-seminorm normalization, and arbitrarily high-rank linear
     independence into `MultiChannelCurvatureFieldSystem4D`.

  4. CONSERVED STRESS-ENERGY DENSITY, QUANTUM TRACE ANOMALY, AND FOUR-MOMENTUM (`MC4`, `JW-3`):
     Classically, four-dimensional pure gauge theory has no built-in length scale, reflected on the
     grid by the pointwise tracelessness `∑_μ T_{μμ}^{\text{lat}}(x, U) = 0`. Quantum fluctuations
     introduce a dynamical scale `Λ_YM` ("dimensional transmutation"), mixing the diagonal stress
     components with the scalar action density. Under Wick rotation (`minkowskiTrace_wickPhase_eq_neg_euclidSum`),
     the Minkowski trace `η^{μν} T_{μν}` becomes proportional to the scalar `0^{++}` state with a
     non-zero anomaly coefficient. Simultaneously, Section 4 builds explicit smooth compactly supported
     temporal and spatial plateau cutoffs (`canonicalTimeCutoff`, `canonicalSpatialCutoffSeq`) via
     `Real.smoothTransition` so spatial integrals of `T_{0ν}` recover the translation generator `P_ν`.

  5. TWO-LOOP ASYMPTOTIC FREEDOM AND SHORT-DISTANCE PRODUCT EXPANSION (`MC5`–`MC6`, `JW-2` & `JW-4`):
     At short distances `r → 0⁺`, non-abelian anti-screening weakens the effective coupling as
     `1 / ln(1 / (Λ_YM r))`. Section 5 proves that the parameter-free two-loop bare-coupling law
     implies one-loop logarithmic scaling automatically, establishes vanishing one-point expectation
     `vac1 = 0` for centered rescaled observables, and constructs the all-order short-distance product
     expansion (remainder exponent a datum `remExp`; `K - 5` until 2026-11-28) whose scalar
     identity coefficient equals the
     connected radial two-point kernel `twoPointRadial(|z|)` and matches `c_AF` at short distances.
     Section 6 welds all five clauses into `Nonempty (ClayCompleteYangMills4D G L)` and its faithful
     companion `Nonempty (ClayCompleteFaithfulYangMills4D G F)`.

  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.LatticeStressSliceAndWard4D
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.GroundedContinuumSynthesis4D
import Aperanton.LatticeStressFieldWithTheSignOfItsDiagonalComponentsChanged4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.MultiChannelWightmanAndEMT4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LatticeStressFieldDiagonalSignChanged4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OSRealTime Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D Aperanton.OffDiagOSWightmanWeld4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Step 1 (`MC1`): Countable Four-Summand Curvature Index, Engineering Dimensions, Wick Phases, and Lattice Laws

To accommodate every local gauge-invariant curvature observable required by relativistic glueball
spectroscopy — together with an auxiliary closed-loop sector for reducible faithful representations
such as the chiral spinor sum `S_+ ⊕ S_-` of `Spin(4k)` — we form the disjoint sum
`FullChannelIdx4D = CurvatureChannelTag4D ⊕ DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D`.
-/

section LatticeCurvatureTower

/-- Canonical four-summand channel index type in `Type`:
    1. `Sum.inl t`: primary dimension-4 curvature tags (`0^{++}`, `0^{-+}`, `2^{++}`, `curvQuad`),
    2. `Sum.inr (Sum.inl w)`: displaced oriented-plaquette monomials,
    3. `Sum.inr (Sum.inr (Sum.inl p))`: closed-loop polynomials in `L.carrier.rep`,
    4. `Sum.inr (Sum.inr (Sum.inr p))`: auxiliary closed-loop polynomials in `R_aux` (`CP-9`). -/
abbrev FullChannelIdx4D : Type :=
  CurvatureChannelTag4D ⊕ DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D

/-- Equivalence enumerating all `1 + 1 + 16 + 256 = 274` primary curvature tags. -/
def curvatureChannelTagEquiv :
    CurvatureChannelTag4D ≃
      Unit ⊕ Unit ⊕ (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4 × Fin 4) where
  toFun
    | .scalar0pp => Sum.inl ()
    | .pseudoscalar0mp => Sum.inr (Sum.inl ())
    | .stress2pp μ ν => Sum.inr (Sum.inr (Sum.inl (μ, ν)))
    | .curvQuad i j k l => Sum.inr (Sum.inr (Sum.inr (i, j, k, l)))
  invFun
    | Sum.inl () => .scalar0pp
    | Sum.inr (Sum.inl ()) => .pseudoscalar0mp
    | Sum.inr (Sum.inr (Sum.inl (μ, ν))) => .stress2pp μ ν
    | Sum.inr (Sum.inr (Sum.inr (i, j, k, l))) => .curvQuad i j k l
  left_inv t := by cases t <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨⟩ | ⟨μ, ν⟩ | ⟨i, j, k, l⟩ <;> rfl

/-- Finite enumeration instance on `CurvatureChannelTag4D`. -/
instance instFintypeCurvatureChannelTag4D : Fintype CurvatureChannelTag4D :=
  Fintype.ofEquiv _ curvatureChannelTagEquiv.symm

/-- Exact cardinality `274 = 1 + 1 + 16 + 256` of `CurvatureChannelTag4D`. -/
theorem card_curvatureChannelTag4D : Fintype.card CurvatureChannelTag4D = 274 := by
  rw [Fintype.card_congr curvatureChannelTagEquiv]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]

/-- Countability of the full four-summand channel index `FullChannelIdx4D`, enabling diagonal
    subsequence extraction across all multi-point tuples `(n, αs : Fin n → FullChannelIdx4D)`. -/
instance instCountableFullChannelIdx4D : Countable FullChannelIdx4D := inferInstance

/-- Disjoint embedding of `CurvatureChannelTag4D` into `FullChannelIdx4D`. -/
def embedTag4D : CurvatureChannelTag4D ↪ FullChannelIdx4D :=
  Function.Embedding.inl

/-- Disjoint embedding of `DisplacedPlaqMonomial4D` into `FullChannelIdx4D`. -/
def embedPoly4D : DisplacedPlaqMonomial4D ↪ FullChannelIdx4D :=
  Function.Embedding.inl.trans Function.Embedding.inr

/-- Disjoint embedding of carrier `ClosedLoopPoly4D` into `FullChannelIdx4D`. -/
def embedLoopPoly4D : ClosedLoopPoly4D ↪ FullChannelIdx4D :=
  Function.Embedding.inl.trans (Function.Embedding.inr.trans Function.Embedding.inr)

/-- Disjoint embedding of auxiliary faithful `ClosedLoopPoly4D` into `FullChannelIdx4D`. -/
def embedAuxLoopPoly4D : ClosedLoopPoly4D ↪ FullChannelIdx4D :=
  Function.Embedding.inr.trans (Function.Embedding.inr.trans Function.Embedding.inr)

/-- Pairwise disjointness of `embedTag4D`, `embedPoly4D`, `embedLoopPoly4D`, and `embedAuxLoopPoly4D`. -/
theorem embed4D_pairwise_disjoint :
    (∀ (t : CurvatureChannelTag4D) (w : DisplacedPlaqMonomial4D),
      embedTag4D t ≠ embedPoly4D w) ∧
    (∀ (t : CurvatureChannelTag4D) (p : ClosedLoopPoly4D),
      embedTag4D t ≠ embedLoopPoly4D p) ∧
    (∀ (w : DisplacedPlaqMonomial4D) (p : ClosedLoopPoly4D),
      embedPoly4D w ≠ embedLoopPoly4D p) ∧
    (∀ (p q : ClosedLoopPoly4D),
      embedLoopPoly4D p ≠ embedAuxLoopPoly4D q) := by
  refine ⟨fun _ _ h ↦ Sum.inl_ne_inr h, fun _ _ h ↦ Sum.inl_ne_inr h,
    fun _ _ h ↦ Sum.inl_ne_inr (Sum.inr.inj h),
    fun _ _ h ↦ Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h))⟩

/-- Classical engineering dimension grading on `FullChannelIdx4D`:
    equals `4` on every primary curvature tag, and `4 * max 1 length` on displaced-plaquette
    and closed-loop monomials. -/
def fullChanDim4D : FullChannelIdx4D → ℕ
  | Sum.inl _ => 4
  | Sum.inr (Sum.inl w) => 4 * max 1 w.length
  | Sum.inr (Sum.inr (Sum.inl p)) => 4 * max 1 p.length
  | Sum.inr (Sum.inr (Sum.inr p)) => 4 * max 1 p.length

@[simp]
theorem fullChanDim4D_tag (t : CurvatureChannelTag4D) :
    fullChanDim4D (embedTag4D t) = 4 := rfl

theorem fullChanDim4D_poly_ge_length (w : DisplacedPlaqMonomial4D) :
    w.length ≤ fullChanDim4D (embedPoly4D w) ∧ 4 ≤ fullChanDim4D (embedPoly4D w) := by
  change w.length ≤ 4 * max 1 w.length ∧ 4 ≤ 4 * max 1 w.length
  have h1 : 1 ≤ max 1 w.length := le_max_left 1 w.length
  have h2 : w.length ≤ max 1 w.length := le_max_right 1 w.length
  omega

theorem fullChanDim4D_loop_ge_length (p : ClosedLoopPoly4D) :
    p.length ≤ fullChanDim4D (embedLoopPoly4D p) ∧ 4 ≤ fullChanDim4D (embedLoopPoly4D p) := by
  change p.length ≤ 4 * max 1 p.length ∧ 4 ≤ 4 * max 1 p.length
  have h1 : 1 ≤ max 1 p.length := le_max_left 1 p.length
  have h2 : p.length ≤ max 1 p.length := le_max_right 1 p.length
  omega

/-- Euclidean-to-Minkowski Wick phase across `FullChannelIdx4D`, parameterized by unit-modulus
    phases `w_inr` on higher-dimension displaced-plaquette and closed-loop channels (allowing
    `-Complex.I` on Euclidean time-reflection-odd electric `Im Tr` loops as well as `1` on
    reflection-even channels). -/
def fullWickPhase4D
    (w_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ) :
    FullChannelIdx4D → ℂ
  | Sum.inl t => tagWickPhase t
  | Sum.inr s => w_inr s

@[simp]
theorem fullWickPhase4D_tag
    (w_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (t : CurvatureChannelTag4D) :
    fullWickPhase4D w_inr (embedTag4D t) = tagWickPhase t := rfl

/-- Every Wick phase in `fullWickPhase4D w_inr` has unit modulus and is therefore non-zero
    whenever `∀ s, ‖w_inr s‖ = 1`. -/
theorem fullWickPhase4D_norm_one_and_ne_zero
    {w_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ}
    (hw : ∀ s, ‖w_inr s‖ = 1) (α : FullChannelIdx4D) :
    ‖fullWickPhase4D w_inr α‖ = 1 ∧ fullWickPhase4D w_inr α ≠ 0 := by
  have hnorm : ‖fullWickPhase4D w_inr α‖ = 1 := by
    rcases α with t | s
    · have hfac : ∀ b : Fin 4, ‖(if b = 0 then -Complex.I else (1 : ℂ))‖ = 1 := fun b ↦ by
        split_ifs <;> simp
      cases t with
      | scalar0pp => simp [fullWickPhase4D, tagWickPhase]
      | pseudoscalar0mp => simp [fullWickPhase4D, tagWickPhase]
      | stress2pp μ ν =>
          simp only [fullWickPhase4D, tagWickPhase, norm_mul, hfac, mul_one]
      | curvQuad i j k l =>
          simp only [fullWickPhase4D, tagWickPhase, norm_mul, hfac, mul_one]
    · exact hw s
  exact ⟨hnorm, fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm⟩

/-- Maximum `ℓ¹` displacement plus `1` read by a displaced-plaquette word `w`. -/
def plaqWordRadius (w : DisplacedPlaqMonomial4D) : ℕ :=
  (w.map fun it ↦ (∑ μ : Fin 4, (it.1 μ).natAbs) + 1).foldr max 1

/-- Maximum `ℓ¹` displacement plus walk length read by a closed-loop polynomial `p`. -/
def loopPolyRadius (p : ClosedLoopPoly4D) : ℕ :=
  (p.map fun it ↦ (∑ μ : Fin 4, (it.1 μ).natAbs) + it.2.1.length + 1).foldr max 1

/-- Intrinsic lattice locality radius `r_fixed(α)` of each channel before combining with `core.r_loc`. -/
def fixedChannelRadius : FullChannelIdx4D → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl w) => plaqWordRadius w
  | Sum.inr (Sum.inr (Sum.inl p)) => loopPolyRadius p
  | Sum.inr (Sum.inr (Sum.inr p)) => loopPolyRadius p

/-- Wavefunction renormalization and finite mixing parameters for the multi-channel lattice tower.
    Requires mixing partners to stay within an `m`-independent finite bound `r_mix α` (allowing
    reflection-symmetrized partners shifted by one lattice unit) so `(r_chan α m : ℝ) * a_lat m → 0`. -/
structure CurvatureRenormTower4D where
  r_mix : FullChannelIdx4D → ℕ
  Z_0mp : ℕ → ℝ
  hZ_0mp_pos : ∀ m : ℕ, 0 < Z_0mp m
  Z_2pp_diag : ℕ → ℝ
  hZ_2pp_diag_pos : ∀ m : ℕ, 0 < Z_2pp_diag m
  Z_2pp_off : ℕ → ℝ
  hZ_2pp_off_pos : ∀ m : ℕ, 0 < Z_2pp_off m
  Z_trace_mix : ℕ → ℝ
  c_trace_sub : ℕ → ℝ
  Z_curvQuad : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  hZ_curvQuad_pos : ∀ (i j k l : Fin 4) (m : ℕ), 0 < Z_curvQuad i j k l m
  curvQuadMix : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  c_curvQuad_trace : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  c_curvQuad_sub : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ
  Z_poly : DisplacedPlaqMonomial4D → ℕ → ℝ
  hZ_poly_pos : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ), 0 < Z_poly w m
  polyMix : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)
  hPolyMix_len : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (p : ℝ × DisplacedPlaqMonomial4D),
    p ∈ polyMix w m → p.2.length ≤ w.length
  hPolyMix_rad : ∀ (w : DisplacedPlaqMonomial4D) (m : ℕ) (p : ℝ × DisplacedPlaqMonomial4D),
    p ∈ polyMix w m → plaqWordRadius p.2 ≤ r_mix (embedPoly4D w)
  c_poly : DisplacedPlaqMonomial4D → ℕ → ℝ
  Z_loopPoly : ClosedLoopPoly4D → ℕ → ℝ
  hZ_loopPoly_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_loopPoly p m
  loopPolyMix : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  hLoopPolyMix_rad : ∀ (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D),
    q ∈ loopPolyMix p m → loopPolyRadius q.2 ≤ r_mix (embedLoopPoly4D p)
  c_loopPoly : ClosedLoopPoly4D → ℕ → ℝ
  Z_auxLoop : ClosedLoopPoly4D → ℕ → ℝ
  hZ_auxLoop_pos : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < Z_auxLoop p m
  auxLoopMix : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  hAuxLoopMix_rad : ∀ (p : ClosedLoopPoly4D) (m : ℕ) (q : ℝ × ClosedLoopPoly4D),
    q ∈ auxLoopMix p m → loopPolyRadius q.2 ≤ r_mix (embedAuxLoopPoly4D p)
  c_auxLoop : ClosedLoopPoly4D → ℕ → ℝ

/-- Local gauge-invariant lattice observable `latticeChannelObs4D` for every `α : FullChannelIdx4D`
    and rung `m : ℕ`. -/
def latticeChannelObs4D
    {G : Type*} [Group G] [TopologicalSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D) :
    FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ
  | Sum.inl .scalar0pp, m, x, U => φ_0pp m x U
  | Sum.inl .pseudoscalar0mp, m, x, U =>
      P.Z_0mp m * plaqDualPseudoscalarField C.wilsonPlaq x U
  | Sum.inl (.stress2pp μ ν), m, x, U =>
      (if μ = ν then P.Z_2pp_diag m else P.Z_2pp_off m) *
        plaqStressTensorFieldCov C.wilsonPlaq μ ν x U +
      (if μ = ν then (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U - P.c_trace_sub m) else 0)
  | Sum.inl (.curvQuad i j k l), m, x, U =>
      P.Z_curvQuad i j k l m * latticeCurvQuadRaw C.rep i j k l x U +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        P.curvQuadMix i j k l m a b c d' * latticeCurvQuadRaw C.rep a b c d' x U) +
      P.c_curvQuad_trace i j k l m * φ_0pp m x U - P.c_curvQuad_sub i j k l m
  | Sum.inr (Sum.inl w), m, x, U =>
      P.Z_poly w m * (displacedPlaqCombo C.wilsonPlaq w (P.polyMix w m) x U - P.c_poly w m)
  | Sum.inr (Sum.inr (Sum.inl p)), m, x, U =>
      P.Z_loopPoly p m * (closedLoopPolyCombo C.rep p (P.loopPolyMix p m) x U - P.c_loopPoly p m)
  | Sum.inr (Sum.inr (Sum.inr p)), m, x, U =>
      P.Z_auxLoop p m * (closedLoopPolyCombo R_aux p (P.auxLoopMix p m) x U - P.c_auxLoop p m)

/-- Combined locality radius `max (r_0pp m) (max (fixedChannelRadius α) (r_mix α))` for `latticeChannelObs4D`. -/
def channelLocalityRadius4D (r_0pp : ℕ → ℕ) (r_mix : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) : ℕ :=
  max (r_0pp m) (max (fixedChannelRadius α) (r_mix α))

theorem channelLocalityRadius4D_tendsto_zero
    {r_0pp : ℕ → ℕ} {r_mix : FullChannelIdx4D → ℕ} {a_lat : ℕ → ℝ}
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hr_0pp : Tendsto (fun m : ℕ ↦ (r_0pp m : ℝ) * a_lat m) atTop (𝓝 0))
    (α : FullChannelIdx4D) :
    Tendsto (fun m : ℕ ↦ (channelLocalityRadius4D r_0pp r_mix α m : ℝ) * a_lat m) atTop (𝓝 0) := by
  let R_α : ℕ := max (fixedChannelRadius α) (r_mix α)
  have hfix : Tendsto (fun m : ℕ ↦ (R_α : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero.const_mul (R_α : ℝ)
  have hsum := hr_0pp.add hfix
  rw [add_zero] at hsum
  refine squeeze_zero (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (ha_pos m).le) (fun m ↦ ?_) hsum
  have hmax : (channelLocalityRadius4D r_0pp r_mix α m : ℝ) ≤
      (r_0pp m : ℝ) + (R_α : ℝ) := by
    unfold channelLocalityRadius4D
    change ((max (r_0pp m) R_α : ℕ) : ℝ) ≤ (r_0pp m : ℝ) + (R_α : ℝ)
    rw [Nat.cast_max]
    rcases le_total (r_0pp m : ℝ) (R_α : ℝ) with hle | hle
    · rw [max_eq_right hle]; linarith [Nat.cast_nonneg (α := ℝ) (r_0pp m)]
    · rw [max_eq_left hle]; linarith [Nat.cast_nonneg (α := ℝ) R_α]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hmax (ha_pos m).le

/-- Exact Euclidean diagonal trace identity on the lattice:
    because `∑_μ plaqStressTensorFieldCov s μ μ x U = 0` pointwise, when `c_trace_sub m = 0`
    summing `latticeChannelObs4D` over the four diagonal `2^{++}` components reproduces
    `Z_trace_mix m * φ_0pp m x U` identically at every finite grid spacing. -/
theorem lattice_stress_trace_eq_scalar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D) (m : ℕ) (hc0 : P.c_trace_sub m = 0)
    (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G) :
    (∑ μ : Fin 4, latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ μ)) m x U) =
      P.Z_trace_mix m * φ_0pp m x U := by
  have hdiag : ∀ μ : Fin 4,
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ μ)) m x U =
        P.Z_2pp_diag m * plaqStressTensorFieldCov C.wilsonPlaq μ μ x U +
          (1 / 4 : ℝ) * (P.Z_trace_mix m * φ_0pp m x U) := fun μ ↦ by
    simp [latticeChannelObs4D, embedTag4D, hc0]
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_diag_plaqStressTensorFieldCov_eq_zero C.wilsonPlaq x U, mul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma gaugeTransform_fun_eq {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) :
    (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
  funext e
  simp only [gaugeTransform4D, shiftSite4D_eq_add_single]

private lemma shiftSite4D_add_right {N : Fin 4 → ℕ} (y v : Site4D N) (μ : Fin 4) :
    shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
  rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]

private lemma orientedPlaqHolonomy4D_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (μ ν : Fin 4) (U : Link4D N → G) :
    orientedPlaqHolonomy4D (shiftConfig v U) (y + v) μ ν = orientedPlaqHolonomy4D U y μ ν := by
  unfold orientedPlaqHolonomy4D
  rw [shiftSite4D_add_right y v μ, shiftSite4D_add_right y v ν,
    shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]

private lemma stepSite4D_add_right {N : Fin 4 → ℕ} (y v : Site4D N) (st : Fin 4 × Bool) :
    stepSite4D (y + v) st = stepSite4D y st + v := by
  unfold stepSite4D
  split_ifs
  · exact add_right_comm y v _
  · abel

private lemma stepLinkElem4D_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (st : Fin 4 × Bool) (U : Link4D N → G) :
    stepLinkElem4D (shiftConfig v U) (y + v) st = stepLinkElem4D U y st := by
  unfold stepLinkElem4D
  split_ifs
  · exact shiftConfig_apply v U y st.1
  · have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by abel
    rw [hsub, shiftConfig_apply]

private lemma pathHolonomy4D_shift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (steps : List (Fin 4 × Bool)) (U : Link4D N → G) :
    pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
  induction steps generalizing y with
  | nil => rfl
  | cons st rest ih =>
      simp only [pathHolonomy4D]
      rw [stepLinkElem4D_shift y v st U, stepSite4D_add_right y v st, ih (stepSite4D y st)]

private lemma siteNear4D_refl {N : Fin 4 → ℕ} (r : ℕ) (x : Site4D N) :
    SiteNear4D N r x x :=
  ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩

private lemma siteNear4D_mono {N : Fin 4 → ℕ} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {x y : Site4D N} (h : SiteNear4D N r₁ x y) : SiteNear4D N r₂ x y := by
  rcases h with ⟨k, hk, hy⟩
  refine ⟨k, fun μ ↦ (hk μ).trans (by exact_mod_cast hle), hy⟩

private lemma siteNear4D_add_idxSite {N : Fin 4 → ℕ} (x : Site4D N) (δ : Fin 4 → ℤ) :
    SiteNear4D N (∑ μ : Fin 4, (δ μ).natAbs) x (x + idxSite N δ) := by
  refine ⟨δ, fun μ ↦ ?_, fun μ ↦ rfl⟩
  have h1 : |δ μ| = ((δ μ).natAbs : ℤ) := Int.abs_eq_natAbs (δ μ)
  rw [h1]
  exact_mod_cast Finset.single_le_sum (f := fun ν : Fin 4 ↦ (δ ν).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)

private lemma siteNear4D_add_single {N : Fin 4 → ℕ} {r : ℕ} {x y : Site4D N}
    (hy : SiteNear4D N r x y) (ν : Fin 4) :
    SiteNear4D N (r + 1) x (y + Pi.single ν 1) ∧
    SiteNear4D N (r + 1) x (y - Pi.single ν 1) := by
  rcases hy with ⟨k, hk, hy_eq⟩
  refine ⟨⟨fun μ ↦ k μ + if μ = ν then 1 else 0, fun μ ↦ ?_, fun μ ↦ ?_⟩,
    ⟨fun μ ↦ k μ - if μ = ν then 1 else 0, fun μ ↦ ?_, fun μ ↦ ?_⟩⟩
  · have h1 := abs_add_le (k μ) (if μ = ν then (1 : ℤ) else 0)
    have h2 : |if μ = ν then (1 : ℤ) else 0| ≤ 1 := by split_ifs <;> norm_num
    push_cast; linarith [hk μ]
  · rw [Pi.add_apply, hy_eq μ]
    by_cases hμ : μ = ν
    · subst hμ; simp [add_assoc]
    · simp [hμ]
  · have h1 := abs_sub (k μ) (if μ = ν then (1 : ℤ) else 0)
    have h2 : |if μ = ν then (1 : ℤ) else 0| ≤ 1 := by split_ifs <;> norm_num
    push_cast; linarith [hk μ]
  · rw [Pi.sub_apply, hy_eq μ]
    by_cases hμ : μ = ν
    · subst hμ; simp [sub_eq_add_neg, add_assoc]
    · simp [hμ]

private lemma orientedPlaqHolonomy4D_local_near {N : Fin 4 → ℕ} {G : Type*} [Group G]
    {r R : ℕ} (hr : r + 1 ≤ R) {x y : Site4D N} (hy : SiteNear4D N r x y)
    (μ ν : Fin 4) {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, SiteNear4D N R x e.1 → U e = V e) :
    orientedPlaqHolonomy4D U y μ ν = orientedPlaqHolonomy4D V y μ ν := by
  have hyR : SiteNear4D N R x y := siteNear4D_mono (by omega) hy
  have hμ : SiteNear4D N R x (shiftSite4D y μ) := by
    rw [shiftSite4D_eq_add_single]
    exact siteNear4D_mono hr (siteNear4D_add_single hy μ).1
  have hν : SiteNear4D N R x (shiftSite4D y ν) := by
    rw [shiftSite4D_eq_add_single]
    exact siteNear4D_mono hr (siteNear4D_add_single hy ν).1
  unfold orientedPlaqHolonomy4D
  rw [hUV (y, μ) hyR, hUV (shiftSite4D y μ, ν) hμ, hUV (shiftSite4D y ν, μ) hν, hUV (y, ν) hyR]

private lemma pathHolonomy4D_local_near {N : Fin 4 → ℕ} {G : Type*} [Group G]
    {R : ℕ} {x : Site4D N} {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, SiteNear4D N R x e.1 → U e = V e) :
    ∀ (steps : List (Fin 4 × Bool)) {r : ℕ} {y : Site4D N},
      SiteNear4D N r x y → r + steps.length + 1 ≤ R →
      pathHolonomy4D U y steps = pathHolonomy4D V y steps
  | [], _, _, _, _ => rfl
  | st :: rest, r, y, hy, hlen => by
      simp only [pathHolonomy4D]
      have hstep_elem : stepLinkElem4D U y st = stepLinkElem4D V y st := by
        have hr_le : r ≤ R := by simp only [List.length_cons] at hlen; omega
        have hr1_le : r + 1 ≤ R := by simp only [List.length_cons] at hlen; omega
        unfold stepLinkElem4D
        split_ifs
        · exact hUV (y, st.1) (siteNear4D_mono hr_le hy)
        · have hprev := siteNear4D_mono hr1_le (siteNear4D_add_single hy st.1).2
          rw [hUV (y - Pi.single st.1 1, st.1) hprev]
      have hy_next : SiteNear4D N (r + 1) x (stepSite4D y st) := by
        unfold stepSite4D
        split_ifs
        · exact (siteNear4D_add_single hy st.1).1
        · exact (siteNear4D_add_single hy st.1).2
      have hlen' : (r + 1) + rest.length + 1 ≤ R := by
        simp only [List.length_cons] at hlen; omega
      rw [hstep_elem, pathHolonomy4D_local_near hUV rest hy_next hlen']

private lemma foldr_max_ge_of_mem {α : Type*} (f : α → ℕ) (init : ℕ) :
    ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).foldr max init
  | [], _, h => nomatch h
  | b :: bs, a, h => by
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact (foldr_max_ge_of_mem f init hmem).trans (le_max_right _ _)

private lemma foldr_max_ge_init (l : List ℕ) (init : ℕ) :
    init ≤ l.foldr max init := by
  induction l with
  | nil => exact le_rfl
  | cons a rest ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

private lemma continuous_orientedPlaqHolonomy4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (y : Site4D N) (μ ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ orientedPlaqHolonomy4D U y μ ν) := by
  unfold orientedPlaqHolonomy4D
  exact (((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
    (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv

private lemma continuous_pathHolonomy4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (steps : List (Fin 4 × Bool)) :
    ∀ y : Site4D N, Continuous (fun U : Link4D N → G ↦ pathHolonomy4D U y steps) := by
  induction steps with
  | nil => intro _; exact continuous_const
  | cons st rest ih =>
      intro y
      simp only [pathHolonomy4D]
      have hst : Continuous (fun U : Link4D N → G ↦ stepLinkElem4D U y st) := by
        unfold stepLinkElem4D
        split_ifs
        · exact continuous_apply (y, st.1)
        · exact (continuous_apply (y - Pi.single st.1 1, st.1)).inv
      exact hst.mul (ih (stepSite4D y st))

private lemma continuous_rep_char
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d) :
    Continuous R.char := by
  unfold ContUnitaryRep.char Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ ↦ R.ρ_cont i i

private lemma continuous_list_prod {X : Type*} [TopologicalSpace X] :
    ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, Continuous f) → Continuous (fun x : X ↦ (fs.map fun f ↦ f x).prod)
  | [], _ => continuous_const
  | f :: rest, h => by
      simp only [List.map_cons, List.prod_cons]
      exact (h f List.mem_cons_self).mul
        (continuous_list_prod rest fun g hg ↦ h g (List.mem_cons_of_mem _ hg))

private lemma continuous_list_sum {X : Type*} [TopologicalSpace X] :
    ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, Continuous f) → Continuous (fun x : X ↦ (fs.map fun f ↦ f x).sum)
  | [], _ => continuous_const
  | f :: rest, h => by
      simp only [List.map_cons, List.sum_cons]
      exact (h f List.mem_cons_self).add
        (continuous_list_sum rest fun g hg ↦ h g (List.mem_cons_of_mem _ hg))

private lemma continuous_latticeCurvQuadRaw
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d' : ℕ} (R' : ContUnitaryRep G d') {N : Fin 4 → ℕ}
    (i j k l : Fin 4) (x : Site4D N) :
    Continuous (latticeCurvQuadRaw R' i j k l x) := by
  unfold latticeCurvQuadRaw
  have hmat : ∀ μ ν : Fin 4,
      Continuous (fun U : Link4D N → G ↦ R'.ρ (orientedPlaqHolonomy4D U x μ ν)) :=
    fun μ ν ↦ continuous_matrix fun a b ↦
      (R'.ρ_cont a b).comp (continuous_orientedPlaqHolonomy4D x μ ν)
  have hprod := ((hmat i j).sub (hmat j i)).mul ((hmat k l).sub (hmat l k))
  have htr : Continuous (fun M : Matrix (Fin d') (Fin d') ℂ ↦ (M.trace).re) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun a _ ↦ continuous_apply_apply a a)
  exact (htr.comp hprod).neg

private lemma continuous_curvQuad_mix_sum
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d' : ℕ} (R' : ContUnitaryRep G d') {N : Fin 4 → ℕ}
    (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d₀ : Fin 4,
        w a b c d₀ * latticeCurvQuadRaw R' a b c d₀ x U) :=
  continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    continuous_finsetSum _ fun c _ ↦ continuous_finsetSum _ fun d₀ _ ↦
      continuous_const.mul (continuous_latticeCurvQuadRaw R' a b c d₀ x)

private lemma local_curvQuad_mix_sum
    {G : Type*} [Group G] [TopologicalSpace G] {d' : ℕ} (R' : ContUnitaryRep G d') {N : Fin 4 → ℕ}
    (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Site4D N) {R_rad : ℕ} (h1 : 1 ≤ R_rad)
    {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, SiteNear4D N R_rad x e.1 → U e = V e) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d₀ : Fin 4,
      w a b c d₀ * latticeCurvQuadRaw R' a b c d₀ x U) =
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d₀ : Fin 4,
      w a b c d₀ * latticeCurvQuadRaw R' a b c d₀ x V) := by
  have h0 := siteNear4D_refl 0 x
  have hloc : ∀ a b c d₀ : Fin 4,
      latticeCurvQuadRaw R' a b c d₀ x U = latticeCurvQuadRaw R' a b c d₀ x V := fun a b c d₀ ↦ by
    unfold latticeCurvQuadRaw
    rw [orientedPlaqHolonomy4D_local_near (by omega) h0 a b hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 b a hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 c d₀ hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 d₀ c hUV]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d₀ _ ↦ ?_
  rw [hloc a b c d₀]

/-- **Complete Finite-Lattice Law Package (`latticeChannelObs4D_laws`, `MC1`):**
    Certifies gauge invariance, shift covariance, `channelLocalityRadius4D`-locality, and
    continuity in the link configuration across every summand of `FullChannelIdx4D`. -/
theorem latticeChannelObs4D_laws
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_0pp : ℕ → ℕ)
    (h0_gauge : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_0pp m x U)
    (h0_shift : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_0pp m (x + v) (shiftConfig v U) = φ_0pp m x U)
    (h0_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_0pp m) x e.1 → U e = V e) →
      φ_0pp m x U = φ_0pp m x V)
    (h0_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x))
    (P : CurvatureRenormTower4D)
    (α : FullChannelIdx4D) (m : ℕ) :
    (∀ (x : Site4D (cube4 (N_lat m))) (g : Site4D (cube4 (N_lat m)) → G)
        (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m x
        (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x U) ∧
    (∀ (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m (x + v) (shiftConfig v U) =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x U) ∧
    (∀ (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (channelLocalityRadius4D r_0pp P.r_mix α m) x e.1 → U e = V e) →
      latticeChannelObs4D C R_aux N_lat φ_0pp P α m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P α m x V) ∧
    (∀ x : Site4D (cube4 (N_lat m)),
      Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P α m x)) := by
  have hcurv_shift : ∀ {d' : ℕ} (R' : ContUnitaryRep G d') (i j k l : Fin 4)
      (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      latticeCurvQuadRaw R' i j k l (x + v) (shiftConfig v U) = latticeCurvQuadRaw R' i j k l x U := by
    intro d' R' i j k l x v U
    unfold latticeCurvQuadRaw
    simp only [orientedPlaqHolonomy4D_shift]
  have hcurv_local : ∀ {d' : ℕ} (R' : ContUnitaryRep G d') (i j k l : Fin 4)
      (x : Site4D (cube4 (N_lat m))) {R_rad : ℕ} (h1 : 1 ≤ R_rad)
      {U V : Link4D (cube4 (N_lat m)) → G}
      (hUV : ∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) R_rad x e.1 → U e = V e),
      latticeCurvQuadRaw R' i j k l x U = latticeCurvQuadRaw R' i j k l x V := by
    intro d' R' i j k l x R_rad h1 U V hUV
    have h0 := siteNear4D_refl 0 x
    unfold latticeCurvQuadRaw
    rw [orientedPlaqHolonomy4D_local_near (by omega) h0 i j hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 j i hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 k l hUV,
      orientedPlaqHolonomy4D_local_near (by omega) h0 l k hUV]
  have hmon_poly_local : ∀ (w₀ : DisplacedPlaqMonomial4D) {R_rad : ℕ}
      (hw : plaqWordRadius w₀ ≤ R_rad) (x : Site4D (cube4 (N_lat m)))
      {U V : Link4D (cube4 (N_lat m)) → G}
      (hUV : ∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) R_rad x e.1 → U e = V e),
      displacedPlaqMonomial C.wilsonPlaq w₀ x U = displacedPlaqMonomial C.wilsonPlaq w₀ x V := by
    intro w₀ R_rad hw x U V hUV
    unfold displacedPlaqMonomial
    congr 1
    refine List.map_congr_left fun it hit ↦ ?_
    have hit_le : (∑ μ : Fin 4, (it.1 μ).natAbs) + 1 ≤ R_rad :=
      (foldr_max_ge_of_mem (fun z : (Fin 4 → ℤ) × Fin 4 × Fin 4 ↦ (∑ μ : Fin 4, (z.1 μ).natAbs) + 1) 1 hit).trans hw
    rw [orientedPlaqHolonomy4D_local_near hit_le (siteNear4D_add_idxSite x it.1) it.2.1 it.2.2 hUV]
  have hmon_loop_local : ∀ {d' : ℕ} (R' : ContUnitaryRep G d') (p₀ : ClosedLoopPoly4D) {R_rad : ℕ}
      (hp : loopPolyRadius p₀ ≤ R_rad) (x : Site4D (cube4 (N_lat m)))
      {U V : Link4D (cube4 (N_lat m)) → G}
      (hUV : ∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) R_rad x e.1 → U e = V e),
      closedLoopMonomial R' p₀ x U = closedLoopMonomial R' p₀ x V := by
    intro d' R' p₀ R_rad hp x U V hUV
    unfold closedLoopMonomial
    congr 1
    refine List.map_congr_left fun it hit ↦ ?_
    have hit_le : (∑ μ : Fin 4, (it.1 μ).natAbs) + it.2.1.length + 1 ≤ R_rad :=
      (foldr_max_ge_of_mem (fun z : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦
        (∑ μ : Fin 4, (z.1 μ).natAbs) + z.2.1.length + 1) 1 hit).trans hp
    have hpath := pathHolonomy4D_local_near hUV it.2.1 (siteNear4D_add_idxSite x it.1) hit_le
    unfold closedLoopTraceObs
    rw [hpath]
  have hmon_loop_shift : ∀ {d' : ℕ} (R' : ContUnitaryRep G d') (p₀ : ClosedLoopPoly4D)
      (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      closedLoopMonomial R' p₀ (x + v) (shiftConfig v U) = closedLoopMonomial R' p₀ x U := by
    intro d' R' p₀ x v U
    unfold closedLoopMonomial
    congr 1
    refine List.map_congr_left fun it _ ↦ ?_
    have hpath : pathHolonomy4D (shiftConfig v U) (x + v + idxSite _ it.1) it.2.1 =
        pathHolonomy4D U (x + idxSite _ it.1) it.2.1 := by
      rw [add_right_comm x v (idxSite _ it.1), pathHolonomy4D_shift]
    unfold closedLoopTraceObs
    rw [hpath]
  have hmon_loop_cont : ∀ {d' : ℕ} (R' : ContUnitaryRep G d') (p₀ : ClosedLoopPoly4D)
      (x : Site4D (cube4 (N_lat m))),
      Continuous (closedLoopMonomial R' p₀ x) := by
    intro d' R' p₀ x
    unfold closedLoopMonomial
    have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
          (p₀.map fun it ↦ closedLoopTraceObs R' it.1 it.2.1 it.2.2 x U).prod) =
        fun U ↦ ((p₀.map fun it ↦ fun U' ↦ closedLoopTraceObs R' it.1 it.2.1 it.2.2 x U').map fun f ↦ f U).prod := by
      funext U; rw [List.map_map]; rfl
    rw [heq]
    refine continuous_list_prod _ fun f hf ↦ ?_
    rcases List.mem_map.mp hf with ⟨it, _, rfl⟩
    unfold closedLoopTraceObs
    by_cases hd : netLoopDisp4D it.2.1 = 0
    · simp only [hd, ↓reduceIte]
      have hc := (continuous_rep_char R').comp (continuous_pathHolonomy4D it.2.1 (x + idxSite _ it.1))
      cases it.2.2
      · exact Complex.continuous_re.comp hc
      · exact Complex.continuous_im.comp hc
    · simp only [hd, ↓reduceIte]; exact continuous_const
  rcases α with t | w | p | p
  · cases t with
    | scalar0pp =>
        refine ⟨h0_gauge m, h0_shift m, fun x U V hUV ↦ h0_local m x U V fun e he ↦
          hUV e (siteNear4D_mono (le_max_left _ _) he), h0_cont m⟩
    | pseudoscalar0mp =>
        have h1 : 1 ≤ channelLocalityRadius4D r_0pp P.r_mix (Sum.inl .pseudoscalar0mp) m :=
          (le_max_left 1 _).trans (le_max_right _ _)
        refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
        · simp only [latticeChannelObs4D, plaqDualPseudoscalarField_gauge_inv C x g U]
        · simp only [latticeChannelObs4D, plaqDualPseudoscalarField_shift C.wilsonPlaq x v U]
        · simp only [latticeChannelObs4D]
          rw [plaqDualPseudoscalarField_local C.wilsonPlaq x U V fun e he ↦
            hUV e (siteNear4D_mono h1 he)]
        · exact continuous_const.mul (continuous_plaqDualPseudoscalarField C.continuous_wilsonPlaq x)
    | stress2pp μ ν =>
        have h1 : 1 ≤ channelLocalityRadius4D r_0pp P.r_mix (Sum.inl (.stress2pp μ ν)) m :=
          (le_max_left 1 _).trans (le_max_right _ _)
        refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
        · simp only [latticeChannelObs4D, plaqStressTensorFieldCov_gauge_inv C μ ν x g U, h0_gauge m x g U]
        · simp only [latticeChannelObs4D, plaqStressTensorFieldCov_shift C.wilsonPlaq μ ν x v U, h0_shift m x v U]
        · simp only [latticeChannelObs4D]
          rw [plaqStressTensorFieldCov_local C.wilsonPlaq μ ν x U V fun e he ↦
              hUV e (siteNear4D_mono h1 he),
            h0_local m x U V fun e he ↦ hUV e (siteNear4D_mono (le_max_left _ _) he)]
        · refine (continuous_const.mul (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν x)).add ?_
          split_ifs
          · exact continuous_const.mul ((continuous_const.mul (h0_cont m x)).sub continuous_const)
          · exact continuous_const
    | curvQuad i j k l =>
        have h1 : 1 ≤ channelLocalityRadius4D r_0pp P.r_mix (Sum.inl (.curvQuad i j k l)) m :=
          (le_max_left 1 _).trans (le_max_right _ _)
        refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
        · simp only [latticeChannelObs4D]
          rw [h0_gauge m x g U, gaugeTransform_fun_eq g U]
          simp only [(latticeCurvQuadRaw_gauge_inv_and_symm C.rep _ _ _ _ x g U).1]
        · simp only [latticeChannelObs4D, hcurv_shift, h0_shift m x v U]
        · simp only [latticeChannelObs4D]
          rw [hcurv_local C.rep i j k l x h1 hUV,
            local_curvQuad_mix_sum C.rep (P.curvQuadMix i j k l m) x h1 hUV,
            h0_local m x U V fun e he ↦ hUV e (siteNear4D_mono (le_max_left _ _) he)]
        · exact (((continuous_const.mul (continuous_latticeCurvQuadRaw C.rep i j k l x)).add
            (continuous_curvQuad_mix_sum C.rep (P.curvQuadMix i j k l m) x)).add
            (continuous_const.mul (h0_cont m x))).sub continuous_const
  · refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
    · simp only [latticeChannelObs4D, gaugeTransform_fun_eq g U,
        displacedPlaqCombo_gauge_inv C.wilsonPlaq C.wilsonPlaq_conj w (P.polyMix w m) x g U]
    · have hmon_sh : ∀ w₀ : DisplacedPlaqMonomial4D,
          displacedPlaqMonomial C.wilsonPlaq w₀ (x + v) (shiftConfig v U) =
            displacedPlaqMonomial C.wilsonPlaq w₀ x U := fun w₀ ↦ by
        unfold displacedPlaqMonomial
        congr 1
        refine List.map_congr_left fun it _ ↦ ?_
        rw [add_right_comm x v (idxSite _ it.1), orientedPlaqHolonomy4D_shift]
      simp only [latticeChannelObs4D, displacedPlaqCombo, hmon_sh]
    · simp only [latticeChannelObs4D, displacedPlaqCombo]
      have hw_le : plaqWordRadius w ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inl w)) m :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmix_le : P.r_mix (embedPoly4D w) ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inl w)) m :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [hmon_poly_local w hw_le x hUV]
      congr 4
      refine List.map_congr_left fun q hq ↦ ?_
      rw [hmon_poly_local q.2 ((P.hPolyMix_rad w m q hq).trans hmix_le) x hUV]
    · have hmon_c : ∀ w₀ : DisplacedPlaqMonomial4D,
          Continuous (displacedPlaqMonomial C.wilsonPlaq w₀ x) := fun w₀ ↦ by
        unfold displacedPlaqMonomial
        have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
              (w₀.map fun it ↦ C.wilsonPlaq (orientedPlaqHolonomy4D U (x + idxSite _ it.1) it.2.1 it.2.2)).prod) =
            fun U ↦ ((w₀.map fun it ↦ fun U' ↦
              C.wilsonPlaq (orientedPlaqHolonomy4D U' (x + idxSite _ it.1) it.2.1 it.2.2)).map fun f ↦ f U).prod := by
          funext U; rw [List.map_map]; rfl
        rw [heq]
        refine continuous_list_prod _ fun f hf ↦ ?_
        rcases List.mem_map.mp hf with ⟨it, _, rfl⟩
        exact C.continuous_wilsonPlaq.comp (continuous_orientedPlaqHolonomy4D _ _ _)
      have hcombo : Continuous (displacedPlaqCombo C.wilsonPlaq w (P.polyMix w m) x) := by
        unfold displacedPlaqCombo
        refine (hmon_c w).add ?_
        have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
              ((P.polyMix w m).map fun q ↦ q.1 * displacedPlaqMonomial C.wilsonPlaq q.2 x U).sum) =
            fun U ↦ (((P.polyMix w m).map fun q ↦ fun U' ↦
              q.1 * displacedPlaqMonomial C.wilsonPlaq q.2 x U').map fun f ↦ f U).sum := by
          funext U; rw [List.map_map]; rfl
        rw [heq]
        refine continuous_list_sum _ fun f hf ↦ ?_
        rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
        exact continuous_const.mul (hmon_c q.2)
      exact continuous_const.mul (hcombo.sub continuous_const)
  · refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
    · simp only [latticeChannelObs4D, gaugeTransform_fun_eq g U,
        closedLoopPolyCombo_gauge_inv C.rep p (P.loopPolyMix p m) x g U]
    · simp only [latticeChannelObs4D, closedLoopPolyCombo, hmon_loop_shift]
    · simp only [latticeChannelObs4D, closedLoopPolyCombo]
      have hp_le : loopPolyRadius p ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inr (Sum.inl p))) m :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmix_le : P.r_mix (embedLoopPoly4D p) ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inr (Sum.inl p))) m :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [hmon_loop_local C.rep p hp_le x hUV]
      congr 4
      refine List.map_congr_left fun q hq ↦ ?_
      rw [hmon_loop_local C.rep q.2 ((P.hLoopPolyMix_rad p m q hq).trans hmix_le) x hUV]
    · have hcomboL : Continuous (closedLoopPolyCombo C.rep p (P.loopPolyMix p m) x) := by
        unfold closedLoopPolyCombo
        refine (hmon_loop_cont C.rep p x).add ?_
        have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
              ((P.loopPolyMix p m).map fun q ↦ q.1 * closedLoopMonomial C.rep q.2 x U).sum) =
            fun U ↦ (((P.loopPolyMix p m).map fun q ↦ fun U' ↦
              q.1 * closedLoopMonomial C.rep q.2 x U').map fun f ↦ f U).sum := by
          funext U; rw [List.map_map]; rfl
        rw [heq]
        refine continuous_list_sum _ fun f hf ↦ ?_
        rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
        exact continuous_const.mul (hmon_loop_cont C.rep q.2 x)
      exact continuous_const.mul (hcomboL.sub continuous_const)
  · refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V hUV ↦ ?_, fun x ↦ ?_⟩
    · simp only [latticeChannelObs4D, gaugeTransform_fun_eq g U,
        closedLoopPolyCombo_gauge_inv R_aux p (P.auxLoopMix p m) x g U]
    · simp only [latticeChannelObs4D, closedLoopPolyCombo, hmon_loop_shift]
    · simp only [latticeChannelObs4D, closedLoopPolyCombo]
      have hp_le : loopPolyRadius p ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inr (Sum.inr p))) m :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmix_le : P.r_mix (embedAuxLoopPoly4D p) ≤
          channelLocalityRadius4D r_0pp P.r_mix (Sum.inr (Sum.inr (Sum.inr p))) m :=
        (le_max_right _ _).trans (le_max_right _ _)
      rw [hmon_loop_local R_aux p hp_le x hUV]
      congr 4
      refine List.map_congr_left fun q hq ↦ ?_
      rw [hmon_loop_local R_aux q.2 ((P.hAuxLoopMix_rad p m q hq).trans hmix_le) x hUV]
    · have hcomboA : Continuous (closedLoopPolyCombo R_aux p (P.auxLoopMix p m) x) := by
        unfold closedLoopPolyCombo
        refine (hmon_loop_cont R_aux p x).add ?_
        have heq : (fun U : Link4D (cube4 (N_lat m)) → G ↦
              ((P.auxLoopMix p m).map fun q ↦ q.1 * closedLoopMonomial R_aux q.2 x U).sum) =
            fun U ↦ (((P.auxLoopMix p m).map fun q ↦ fun U' ↦
              q.1 * closedLoopMonomial R_aux q.2 x U').map fun f ↦ f U).sum := by
          funext U; rw [List.map_map]; rfl
        rw [heq]
        refine continuous_list_sum _ fun f hf ↦ ?_
        rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
        exact continuous_const.mul (hmon_loop_cont R_aux q.2 x)
      exact continuous_const.mul (hcomboA.sub continuous_const)

/-- Integral evaluation and `n = 0` vacuum normalization `latticeMixedSchwinger ... 0 φs F = F 0`
    for `latticeMixedSchwinger`. -/
theorem latticeMixedSchwinger_apply_and_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) :
    (∀ (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger s β N a n φs F =
        ∫ x : SpacetimeN n, F x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) ∧
    (∀ (φs : Fin 0 → Site4D N → (Link4D N → G) → ℝ)
        (F : SchwartzMap (SpacetimeN 0) ℂ),
      latticeMixedSchwinger s β N a 0 φs F = F 0) := by
  have happ : ∀ (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeMixedSchwinger s β N a n φs F =
        ∫ x : SpacetimeN n, F x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ) := by
    intro n φs F
    unfold latticeMixedSchwinger
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_latticeMixedSiteCorr s β N a n φs)] with x hx
    rw [hx, smul_eq_mul]
  refine ⟨happ, fun φs F ↦ ?_⟩
  rw [happ 0 φs F]
  have hcorr1 : ∀ x : SpacetimeN 0, latticeMixedSiteCorr s β N a 0 φs x = 1 := fun x ↦ by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  simp_rw [hcorr1, Complex.ofReal_one, mul_one]
  have hconst : (fun x : SpacetimeN 0 ↦ F x) = fun _ ↦ F 0 :=
    funext fun x ↦ congrArg F (Subsingleton.elim x 0)
  rw [hconst, integral_const]
  have hvol1 : (volume : Measure (SpacetimeN 0)).real Set.univ = 1 := by
    unfold Measure.real
    have hu : (volume : Measure (SpacetimeN 0)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure (Fin 4 → ℝ))) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [hu, ENNReal.toReal_one]
  rw [hvol1, one_smul]

end LatticeCurvatureTower

/-!
## Step 2 (`MC2`): Forward-Tube Weak Continuity and Open-Cone Holomorphy (`CP-10`)

Whenever a relativistic core `GroundedYangMills4DCore G L` is reconstructed via
`groundedCore_of_offDiagLimit` from an `O(4)`-invariant Euclidean Schwinger limit `S`, its complexified
spacetime translation semigroup `core.U_tube` intertwines via the linear isometry
`wightmanGNS_isometry_to_OSHilbertC` with `osTubeOp` on `OSHilbertC (osDataOfOffDiag ...)`.
Pulling back `osTubeOp_weak_continuous` and `osTubeOp_holomorphic` across this isometry establishes
`CP-10` (`ForwardTubeHolomorphyClause4D`) with zero additional hypotheses on `S`.
-/

section ForwardTubeHolomorphyCP10

/-- Weak closed-cone continuity and coordinatewise open-cone `ℂ`-differentiability transferred across
    any linear isometry `J : K →ₗᵢ[ℂ] OSHilbertC (osDataOfOffDiag hS)` intertwining `T_op` with `osTubeOp`. -/
theorem tube_cont_and_holo_of_osIsometry
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T_op : Spacetime4 → Spacetime4 → (K →L[ℂ] K))
    (J : K →ₗᵢ[ℂ] OSHilbertC (osDataOfOffDiag hS))
    (hIntertwine : ∀ (x y : Spacetime4) (ψ : K), J (T_op x y ψ) = osTubeOp hS x y (J ψ)) :
    (∀ φ ψ : K,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, T_op p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D)) ∧
    (∀ (φ ψ : K) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, T_op (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀)) := by
  have hinn : ∀ (φ ψ : K) (x y : Spacetime4),
      ⟪φ, T_op x y ψ⟫_ℂ = ⟪J φ, osTubeOp hS x y (J ψ)⟫_ℂ := fun φ ψ x y ↦ by
    rw [← J.inner_map_map φ (T_op x y ψ), hIntertwine x y ψ]
  refine ⟨fun φ ψ ↦ ?_, fun φ ψ z₀ μ₀ hz₀ ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let packMap : ↥(Set.univ ×ˢ ClosedForwardCone4D) →
        Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} :=
      fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
    have hpack_cont : Continuous packMap :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
    have hos := (osTubeOp_weak_continuous hS ho4 (J φ) (J ψ)).comp hpack_cont
    refine hos.congr fun p ↦ ?_
    exact (hinn φ ψ p.1.1 p.1.2).symm
  · have hos := osTubeOp_holomorphic hS ho4 (J φ) (J ψ) z₀ hz₀ μ₀
    refine hos.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    exact hinn φ ψ (reVec4 (Function.update z₀ μ₀ w)) (imVec4 (Function.update z₀ μ₀ w))

/-- **Core `CP-10` Theorem (`groundedCore_cp10_cont_and_holo`):**
    Every `core` assembled by `groundedCore_of_offDiagLimit` satisfies weak continuity on
    `Set.univ ×ˢ ClosedForwardCone4D` and coordinatewise open-cone `ℂ`-differentiability on
    `ForwardCone4D`. -/
theorem groundedCore_cp10_cont_and_holo
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ) :
    let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
      hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
      r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
    (∀ φ ψ : core.H,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, core.U_tube p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D)) ∧
    (∀ (φ ψ : core.H) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, core.U_tube (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀)) :=
  tube_cont_and_holo_of_osIsometry (hlaws.osHyp hC₀) ho4
    (wightmanTubeOp hC₀ hlaws ho4 hreal)
    (wightmanGNS_isometry_to_OSHilbertC hC₀ hlaws ho4 hreal)
    (wightmanGNS_isometry_intertwines_tubeOp hC₀ hlaws ho4 hreal)

/-- **Full `CP-10` Constructor (`forwardTubeHolomorphy_of_groundedCore_and_fullTube`):**
    Combines `groundedCore_cp10_cont_and_holo` with weak closed-cone continuity and open-cone
    holomorphy of `jw1.U_tube_full` to inhabit `ForwardTubeHolomorphyClause4D G L core jw1`. -/
theorem forwardTubeHolomorphy_of_groundedCore_and_fullTube
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap))
    (hFull_cont : ∀ φ ψ : jw1.H_full,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, jw1.U_tube_full p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D))
    (hFull_holo : ∀ (φ ψ : jw1.H_full) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, jw1.U_tube_full (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀)) :
    ForwardTubeHolomorphyClause4D G L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap)
      jw1 where
  hCoreTube_cont := (groundedCore_cp10_cont_and_holo N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap).1
  hCoreTube_holo := (groundedCore_cp10_cont_and_holo N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap).2
  hFullTube_cont := hFull_cont
  hFullTube_holo := hFull_holo

end ForwardTubeHolomorphyCP10

/-!
## Step 3 (`MC3`): Multi-Channel Forward-Tube Boundary Distributions and `JW-1` Assembly

Given holomorphic multi-channel forward-tube kernels `tubeFn_mixed m αs` satisfying polynomial
inverse-cone-gap growth `HasTubePolyBound m`, `tubeBoundaryWightman` constructs tempered Minkowski
distributions along the canonical time-axis cone direction `timeAxisEta = ![1, 0, 0, 0]`, deriving
cone-direction independence (`hTube_mixed_wightman_boundary`) and spacetime translation invariance
(`hWightman_mixed_shift`) directly from `OSWightmanBoundaryAndLocality4D`.
-/

section MultiChannelSystemJW1

/-- Coordinatewise `DifferentiableAt` on `ForwardTubeSet m` derived from `DifferentiableOn ℂ`. -/
theorem tubeFn_coord_differentiableAt_of_differentiableOn
    {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ)
    (hζ₀ : ∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ T (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀) := by
  have hT_at : DifferentiableAt ℂ T
      (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀))) := by
    rw [show Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ by simp]
    exact hT_holo.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds hζ₀)
  have hmap : Differentiable ℂ
      (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) := by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      by_cases hμ : μ = μ₀
      · subst hμ
        have heq : (fun z : ℂ ↦ Function.update ζ₀ j (Function.update (ζ₀ j) μ z) j μ) = id :=
          funext fun z ↦ by simp
        rw [heq]; exact differentiable_id
      · have heq : (fun z : ℂ ↦ Function.update ζ₀ j (Function.update (ζ₀ j) μ₀ z) j μ) =
            fun _ ↦ ζ₀ j μ := funext fun z ↦ by simp [hμ]
        rw [heq]; exact differentiable_const _
    · have heq : (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z) j μ) =
          fun _ ↦ ζ₀ j μ := funext fun z ↦ by simp [hj]
      rw [heq]; exact differentiable_const _
  exact DifferentiableAt.comp (ζ₀ j₀ μ₀) hT_at (hmap (ζ₀ j₀ μ₀))

/-- Multi-channel boundary tempered distributions constructed uniformly from holomorphic
    forward-tube kernels via `boundedImBoundaryWightman` (`HasBoundedImTubePolyBound`). -/
def boundaryDistOfTubeMixed
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs)) :
    ∀ n : ℕ, (Fin n → FullChannelIdx4D) → TemperedDistribution (SpacetimeN n) ℂ
  | 0, _ => lebesgueTD 0
  | m + 1, αs =>
      boundedImBoundaryWightman (tubeFn_mixed m αs) (hHolo m αs) (hPoly m αs)
        timeAxisEta timeAxisEta_mem_forwardCone4D

theorem boundaryDistOfTubeMixed_zero_and_shift
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs)) :
    (∀ (αs : Fin 0 → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN 0) ℂ),
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 0 αs F = F 0) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) (η : Spacetime4),
      η ∈ ForwardCone4D →
      ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
        Tendsto
          (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
            F x * tubeFn_mixed m αs (minkowskiTubeDiff m η ε x))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (m + 1) αs F))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n αs (schwartzShiftN n a F) =
        boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly n αs F) := by
  have hbdry : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) (η : Spacetime4),
      η ∈ ForwardCone4D →
      ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
        Tendsto
          (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1),
            F x * tubeFn_mixed m αs (minkowskiTubeDiff m η ε x))
          (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly (m + 1) αs F)) := by
    intro m αs η hη F
    let T := tubeFn_mixed m αs
    let hTh := hHolo m αs
    let hTp := hPoly m αs
    change Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F) _
      (𝓝 (boundedImBoundaryWightman T hTh hTp timeAxisEta timeAxisEta_mem_forwardCone4D F))
    rw [← boundedImBoundaryWightman_indep_eta T hTh hTp timeAxisEta η
      timeAxisEta_mem_forwardCone4D hη]
    exact tendsto_boundedIm_boundary T hTh hTp η hη F
  refine ⟨fun _ F ↦ lebesgue_zero_apply F, hbdry, ?_⟩
  intro n αs a F
  cases n with
  | zero =>
      exact lebesgue_shift_invariant 0 a F
  | succ m =>
      have hL := hbdry m αs timeAxisEta timeAxisEta_mem_forwardCone4D
        (schwartzShiftN (m + 1) a F)
      have hR := hbdry m αs timeAxisEta timeAxisEta_mem_forwardCone4D F
      have heq : ∀ ε : ℝ,
          (∫ x : SpacetimeN (m + 1),
            (schwartzShiftN (m + 1) a F) x *
              tubeFn_mixed m αs (minkowskiTubeDiff m timeAxisEta ε x)) =
          ∫ x : SpacetimeN (m + 1),
            F x * tubeFn_mixed m αs (minkowskiTubeDiff m timeAxisEta ε x) := by
        intro ε
        let aN : SpacetimeN (m + 1) := fun _ ↦ a
        have hc := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
          (fun y : SpacetimeN (m + 1) ↦
            (schwartzShiftN (m + 1) a F) y *
              tubeFn_mixed m αs (minkowskiTubeDiff m timeAxisEta ε y)) aN
        rw [← hc]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hF : (schwartzShiftN (m + 1) a F) (x + aN) = F x := by
          change F ((x + aN) - aN) = F x
          rw [add_sub_cancel_right]
        have hdiff : minkowskiTubeDiff m timeAxisEta ε (x + aN) =
            minkowskiTubeDiff m timeAxisEta ε x := by
          ext j μ
          dsimp [minkowskiTubeDiff, aN]
          push_cast
          ring
        rw [hF, hdiff]
      simp_rw [heq] at hL
      exact tendsto_nhds_unique hL hR

/-- Continuum data for assembling `MultiChannelCurvatureFieldSystem4D G L core` (`JW-1`) on top of
    `FullChannelIdx4D` and `CurvatureRenormTower4D`, automatically deriving all lattice laws,
    zero-point normalizations, forward-tube coordinate holomorphy, boundary limits, and Minkowski
    translation invariance. -/
structure MultiChannelContinuumInput4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux) where
  renorm : CurvatureRenormTower4D
  wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ
  hWickPhase_inr_norm : ∀ s, ‖wickPhase_inr s‖ = 1
  H_full : SeparableComplexHilbert
  Ω_full : H_full
  hΩ_full_norm : ‖Ω_full‖ = 1
  iotaCore : core.H →ₗᵢ[ℂ] H_full
  hΩ_full_eq : iotaCore core.Ω = Ω_full
  U_full : PoincareProper4D → (H_full →L[ℂ] H_full)
  hU_full_one : U_full 1 = ContinuousLinearMap.id ℂ H_full
  hU_full_mul : ∀ g₁ g₂ : PoincareProper4D, U_full (g₁ * g₂) = (U_full g₁).comp (U_full g₂)
  hU_full_vacuum : ∀ g : PoincareProper4D, U_full g Ω_full = Ω_full
  hU_full_unitary : ∀ (g : PoincareProper4D) (φ ψ : H_full),
    ⟪U_full g φ, U_full g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
  hU_full_trans_cont : ∀ ψ : H_full, Continuous (fun a : Spacetime4 ↦ U_full ⟨a, 1⟩ ψ)
  hU_full_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
    U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ)
  Δ_full : ℝ
  hΔ_full_pos : 0 < Δ_full
  hΔ_full_le_core : Δ_full ≤ core.Δ
  hFourier_spec_all_full : ∀ (φ ψ : H_full) (f : SchwartzMap Spacetime4 ℂ),
    (∀ p ∈ VacuumOrMassShell4D Δ_full, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_full ⟨x, 1⟩ ψ⟫_ℂ) = 0
  hFourier_spec_perp_full : ∀ (φ ψ : H_full) (f : SchwartzMap Spacetime4 ℂ),
    ⟪Ω_full, ψ⟫_ℂ = 0 →
    (∀ p ∈ PositiveMassShell4D Δ_full, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_full ⟨x, 1⟩ ψ⟫_ℂ) = 0
  U_tube_full : Spacetime4 → Spacetime4 → (H_full →L[ℂ] H_full)
  hTube_full_real : ∀ x : Spacetime4, U_tube_full x 0 = U_full ⟨x, 1⟩
  hTube_full_semigroup : ∀ (x₁ y₁ x₂ y₂ : Spacetime4),
    y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube_full (x₁ + x₂) (y₁ + y₂) = (U_tube_full x₁ y₁).comp (U_tube_full x₂ y₂)
  hTube_full_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4),
    y ∈ ClosedForwardCone4D →
    (U_full ⟨0, Λ⟩).comp ((U_tube_full x y).comp (U_full ⟨0, Λ⁻¹⟩)) =
      U_tube_full (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y)
  hTube_full_massGap : ∀ (ψ : H_full) (x y : Spacetime4),
    ⟪Ω_full, ψ⟫_ℂ = 0 → y ∈ ClosedForwardCone4D →
    ‖U_tube_full x y ψ‖ ≤ Real.exp (-Δ_full * properTime4D y) * ‖ψ‖
  hTube_full_iota : ∀ (x y : Spacetime4) (ψ : core.H),
    U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ)
  schwinger_mixed : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  hSchwinger_scalar_eq : ∀ n : ℕ,
    schwinger_mixed n (fun _ ↦ embedTag4D .scalar0pp) = core.schwinger n
  hSchwinger_mixed_shift : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
    (F : OffDiagSchwartzSubmodule n),
    schwinger_mixed n αs (offDiagShiftN n a F) = schwinger_mixed n αs F
  hLattice_origin_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
    Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (core.N_lat m) := ⟨(core.hN_pos m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq (core.β_lat m)
          (cube4 (core.N_lat m)) (core.a_lat m) n
          (fun i ↦ latticeChannelObs4D L.carrier R_aux core.N_lat core.φ_lat renorm (αs i) m) F.1)
      atTop (𝓝 (schwinger_mixed n αs F))
  tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ
  hTube_mixed_holo_on : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
    DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m)
  hTube_mixed_poly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
    HasBoundedImTubePolyBound m (tubeFn_mixed m αs)
  hTube_scalar_eq : ∀ m : ℕ,
    tubeFn_mixed m (fun _ ↦ embedTag4D .scalar0pp) = core.tubeFn m
  hTube_mixed_schwinger_bridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
    (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * schwinger_mixed (m + 1) αs F =
      ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x)
  hLocality_mixed : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
    (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
        (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩)
        (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n αs F
  hPseudoscalar_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN n) ℂ),
    boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
        (fun _ ↦ embedTag4D .pseudoscalar0mp) (schwartzLorentzN n Λ F) =
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly n
        (fun _ ↦ embedTag4D .pseudoscalar0mp) F
  hStress1_lorentz : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
    (∀ i : Fin n, γs i = embedTag4D .scalar0pp ∨ γs i = embedTag4D .pseudoscalar0mp) →
    ∀ (μ ν : Fin 4) (Λ : ProperOrthochronousLorentz4)
      (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
    boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (n + 1)
        (Fin.cons (embedTag4D (.stress2pp μ ν)) γs) (schwartzLorentzN (n + 1) Λ F) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ.mat α μ : ℂ) * (Λ.mat β ν : ℂ) *
          boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (n + 1)
            (Fin.cons (embedTag4D (.stress2pp α β)) γs) F
  hCurvQuad1_lorentz : ∀ (n : ℕ) (γs : Fin n → FullChannelIdx4D),
    (∀ r : Fin n, γs r = embedTag4D .scalar0pp ∨ γs r = embedTag4D .pseudoscalar0mp) →
    ∀ (i j k l : Fin 4) (Λ : ProperOrthochronousLorentz4)
      (F : SchwartzMap (SpacetimeN (n + 1)) ℂ),
    boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (n + 1)
        (Fin.cons (embedTag4D (.curvQuad i j k l)) γs) (schwartzLorentzN (n + 1) Λ F) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
        (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
          boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (n + 1)
            (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F
  channelState : FullChannelIdx4D → (SchwartzMap Spacetime4 ℂ →L[ℂ] H_full)
  hState_scalar0pp : ∀ (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    channelState (embedTag4D .scalar0pp) f =
      iotaCore (core.wightmanState 1 (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)))
  hState_chan_trans : ∀ (α : FullChannelIdx4D) (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ),
    U_full ⟨a, 1⟩ (channelState α f) = channelState α (SchwartzMap.compSubConstCLM ℂ a f)
  hState_chan_vacuum_inner : ∀ (α : FullChannelIdx4D) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪Ω_full, channelState α f⟫_ℂ =
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly 1 ![α]
        (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf))
  hState_chan_inner : ∀ (α β : FullChannelIdx4D) (R : ℝ) (hR : 0 < R)
    (f g : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪channelState α f, channelState β g⟫_ℂ =
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly 2 ![α, β]
        (schwartzProdOfCpt 2 R
          (starRevAppend (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ g)) hR
          (starRevAppend_bdd (fun _ : Fin 1 ↦ hf) (fun _ : Fin 1 ↦ hg)))
  mixedState : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → (SchwartzMap (SpacetimeN n) ℂ →L[ℂ] H_full)
  hMixedState_zero : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN 0) ℂ),
    mixedState 0 αs F = F 0 • Ω_full
  hMixedState_scalar : ∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
    mixedState n (fun _ ↦ embedTag4D .scalar0pp) F = iotaCore (core.wightmanState n F)
  hMixedState_one : ∀ (α : FullChannelIdx4D) (R : ℝ) (hR : 0 < R)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    mixedState 1 ![α] (schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf)) = channelState α f
  hMixedState_dense :
    Dense (Submodule.span ℂ (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D), Set.range (mixedState n αs)) :
      Set H_full)
  hMixedState_trans : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
    (F : SchwartzMap (SpacetimeN n) ℂ),
    U_full ⟨a, 1⟩ (mixedState n αs F) = mixedState n αs (schwartzShiftN n a F)
  hMixedState_inner : ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
    (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ)
    (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪mixedState r αs (schwartzProdOfCpt r R f hR hf),
      mixedState s βs (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      boundaryDistOfTubeMixed tubeFn_mixed hTube_mixed_holo_on hTube_mixed_poly (r + s)
        (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  hCurvQuad_antisymm_left : ∀ i j k l : Fin 4,
    channelState (embedTag4D (.curvQuad j i k l)) = -channelState (embedTag4D (.curvQuad i j k l))
  hCurvQuad_antisymm_right : ∀ i j k l : Fin 4,
    channelState (embedTag4D (.curvQuad i j l k)) = -channelState (embedTag4D (.curvQuad i j k l))
  hCurvQuad_pair_symm : ∀ i j k l : Fin 4,
    channelState (embedTag4D (.curvQuad k l i j)) = channelState (embedTag4D (.curvQuad i j k l))
  hExcited_curvQuad_weyl :
    ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_full, channelState (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
      ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
        channelState (embedTag4D (.curvQuad i j k l)) f ≠
          c₀ • channelState (embedTag4D .scalar0pp) f +
            c₁ • channelState (embedTag4D .pseudoscalar0mp) f +
            ∑ μ : Fin 4, ∑ ν : Fin 4, c₂ μ ν • channelState (embedTag4D (.stress2pp μ ν)) f
  hParity_orthog : ∀ f g : SchwartzMap Spacetime4 ℂ,
    ⟪channelState (embedTag4D .scalar0pp) f, channelState (embedTag4D .pseudoscalar0mp) g⟫_ℂ = 0
  hExcited_scalar0pp : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag4D .scalar0pp) f⟫_ℂ = 0 ∧
    channelState (embedTag4D .scalar0pp) f ≠ 0
  hExcited_pseudoscalar0mp : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
    channelState (embedTag4D .pseudoscalar0mp) f ≠ 0
  hExcited_stress01 : ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
    (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
    ⟪Ω_full, channelState (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
    channelState (embedTag4D (.stress2pp 0 1)) f ≠ 0
  hPoly_excited : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
    ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      ⟪Ω_full, channelState (embedPoly4D w) f⟫_ℂ = 0 ∧
      channelState (embedPoly4D w) f ≠ 0
  q_norm : ℕ
  hLoopPoly_norm_upper : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
    ∀ f : SchwartzMap Spacetime4 ℂ,
      (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
        q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
      ‖channelState (embedLoopPoly4D p) f -
        ⟪Ω_full, channelState (embedLoopPoly4D p) f⟫_ℂ • Ω_full‖ ≤ 1
  hLoopPoly_norm_lower : ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
    ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
      (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
        q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
      ⟪Ω_full, channelState (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
      (1 / 2 : ℝ) ≤ ‖channelState (embedLoopPoly4D p) f‖
  hDim_filtration_unbounded : ∀ D : ℕ,
    ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
      (f : Fin D → SchwartzMap Spacetime4 ℂ),
      (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
      (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
      (∀ i : Fin D, D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
      (∀ i : Fin D, ⟪Ω_full, channelState (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedPoly4D (w i))) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedLoopPoly4D (p i))) ∧
      LinearIndependent ℂ (fun i : Fin D ↦ channelState (embedPoly4D (w i)) (f i))

/-- **Turnkey `JW-1` Constructor (`buildMultiChannelFieldSystem4D`):**
    Derives `hSchwinger_mixed_zero` from `latticeMixedSchwinger_apply_and_zero`, `hWightman_scalar_eq`
    by uniqueness of forward-tube boundary values (`wightman_unique_of_tube_boundary`), and all
    lattice gauge, shift, locality, and continuity laws from `latticeChannelObs4D_laws`. -/
def buildMultiChannelFieldSystem4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {d_aux : ℕ} {R_aux : ContUnitaryRep G d_aux}
    (I : MultiChannelContinuumInput4D L core R_aux) :
    MultiChannelCurvatureFieldSystem4D G L core :=
  letI : ∀ m : ℕ, NeZero (core.N_lat m) := fun m ↦ ⟨(core.hN_pos m).ne'⟩
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift
    I.tubeFn_mixed I.hTube_mixed_holo_on I.hTube_mixed_poly
  have hS0 : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0),
      I.schwinger_mixed 0 αs F = F.1 0 := fun αs F ↦ by
    have hlat0 : ∀ m : ℕ,
        latticeMixedSchwinger L.carrier.wilsonPlaq (core.β_lat m)
          (cube4 (core.N_lat m)) (core.a_lat m) 0
          (fun i ↦ latticeChannelObs4D L.carrier R_aux core.N_lat core.φ_lat I.renorm (αs i) m) F.1 =
        F.1 0 := fun m ↦
      (latticeMixedSchwinger_apply_and_zero L.carrier.continuous_wilsonPlaq
        (core.β_lat m) (cube4 (core.N_lat m)) (core.a_lat m)).2 _ F.1
    exact tendsto_nhds_unique (I.hLattice_origin_mixed 0 αs F)
      (tendsto_const_nhds.congr fun m ↦ (hlat0 m).symm)
  have hW_scal : ∀ n : ℕ,
      boundaryDistOfTubeMixed I.tubeFn_mixed I.hTube_mixed_holo_on I.hTube_mixed_poly n
        (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero =>
        exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
        have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
          timeAxisEta_mem_forwardCone4D F
        rw [I.hTube_scalar_eq m] at h1
        have h2 := core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F
        exact tendsto_nhds_unique h1 h2
  { H_full := I.H_full
    Ω_full := I.Ω_full
    hΩ_full_norm := I.hΩ_full_norm
    iotaCore := I.iotaCore
    hΩ_full_eq := I.hΩ_full_eq
    U_full := I.U_full
    hU_full_one := I.hU_full_one
    hU_full_mul := I.hU_full_mul
    hU_full_vacuum := I.hU_full_vacuum
    hU_full_unitary := I.hU_full_unitary
    hU_full_trans_cont := I.hU_full_trans_cont
    hU_full_iota := I.hU_full_iota
    Δ_full := I.Δ_full
    hΔ_full_pos := I.hΔ_full_pos
    hΔ_full_le_core := I.hΔ_full_le_core
    hFourier_spec_all_full := I.hFourier_spec_all_full
    hFourier_spec_perp_full := I.hFourier_spec_perp_full
    U_tube_full := I.U_tube_full
    hTube_full_real := I.hTube_full_real
    hTube_full_semigroup := I.hTube_full_semigroup
    hTube_full_lorentz := I.hTube_full_lorentz
    hTube_full_massGap := I.hTube_full_massGap
    hTube_full_iota := I.hTube_full_iota
    ChannelIdx := FullChannelIdx4D
    embedTag := embedTag4D
    embedPoly := embedPoly4D
    embedLoopPoly := embedLoopPoly4D
    hTag_disjoint_poly := embed4D_pairwise_disjoint.1
    hTag_disjoint_loopPoly := embed4D_pairwise_disjoint.2.1
    hPoly_disjoint_loopPoly := embed4D_pairwise_disjoint.2.2.1
    chanDim := fullChanDim4D
    hChanDim_tag := fullChanDim4D_tag
    Z_0mp := I.renorm.Z_0mp
    hZ_0mp_pos := I.renorm.hZ_0mp_pos
    Z_2pp_diag := I.renorm.Z_2pp_diag
    hZ_2pp_diag_pos := I.renorm.hZ_2pp_diag_pos
    Z_2pp_off := I.renorm.Z_2pp_off
    hZ_2pp_off_pos := I.renorm.hZ_2pp_off_pos
    Z_trace_mix := I.renorm.Z_trace_mix
    c_trace_sub := I.renorm.c_trace_sub
    Z_curvQuad := I.renorm.Z_curvQuad
    hZ_curvQuad_pos := I.renorm.hZ_curvQuad_pos
    curvQuadMix := I.renorm.curvQuadMix
    c_curvQuad_trace := I.renorm.c_curvQuad_trace
    c_curvQuad_sub := I.renorm.c_curvQuad_sub
    Z_poly := I.renorm.Z_poly
    hZ_poly_pos := I.renorm.hZ_poly_pos
    polyMix := I.renorm.polyMix
    hPolyMix_len := I.renorm.hPolyMix_len
    c_poly := I.renorm.c_poly
    Z_loopPoly := I.renorm.Z_loopPoly
    hZ_loopPoly_pos := I.renorm.hZ_loopPoly_pos
    loopPolyMix := I.renorm.loopPolyMix
    c_loopPoly := I.renorm.c_loopPoly
    φ_chan := latticeChannelObs4D L.carrier R_aux core.N_lat core.φ_lat I.renorm
    r_chan := channelLocalityRadius4D core.r_loc I.renorm.r_mix
    hr_chan_tendsto_zero := channelLocalityRadius4D_tendsto_zero
      core.ha_pos core.ha_tendsto_zero core.hr_loc_tendsto_zero
    hφ_chan_gauge_inv := fun α m ↦
      (latticeChannelObs4D_laws L.carrier R_aux core.N_lat core.φ_lat core.r_loc
        core.hφ_gauge_inv core.hφ_shift_cov core.hφ_local core.hφ_cont I.renorm α m).1
    hφ_chan_shift_cov := fun α m ↦
      (latticeChannelObs4D_laws L.carrier R_aux core.N_lat core.φ_lat core.r_loc
        core.hφ_gauge_inv core.hφ_shift_cov core.hφ_local core.hφ_cont I.renorm α m).2.1
    hφ_chan_local := fun α m ↦
      (latticeChannelObs4D_laws L.carrier R_aux core.N_lat core.φ_lat core.r_loc
        core.hφ_gauge_inv core.hφ_shift_cov core.hφ_local core.hφ_cont I.renorm α m).2.2.1
    hφ_chan_cont := fun α m ↦
      (latticeChannelObs4D_laws L.carrier R_aux core.N_lat core.φ_lat core.r_loc
        core.hφ_gauge_inv core.hφ_shift_cov core.hφ_local core.hφ_cont I.renorm α m).2.2.2
    hPin_scalar0pp := fun _ ↦ rfl
    hPin_pseudoscalar0mp := fun _ _ _ ↦ rfl
    hPin_stress2pp := fun _ _ _ _ _ ↦ rfl
    hPin_curvQuad := fun _ _ _ _ _ _ _ ↦ rfl
    hPin_poly := fun _ _ _ _ ↦ rfl
    hPin_loopPoly := fun _ _ _ _ ↦ rfl
    schwinger_mixed := I.schwinger_mixed
    hSchwinger_mixed_zero := hS0
    hSchwinger_scalar_eq := I.hSchwinger_scalar_eq
    hSchwinger_mixed_shift := I.hSchwinger_mixed_shift
    hLattice_origin_mixed := I.hLattice_origin_mixed
    channelWickPhase := fullWickPhase4D I.wickPhase_inr
    hWickPhase_tag := fullWickPhase4D_tag I.wickPhase_inr
    hWickPhase_ne_zero := fun α ↦
      (fullWickPhase4D_norm_one_and_ne_zero I.hWickPhase_inr_norm α).2
    wightman_mixed := boundaryDistOfTubeMixed I.tubeFn_mixed I.hTube_mixed_holo_on I.hTube_mixed_poly
    hWightman_mixed_zero := hbdry.1
    hWightman_scalar_eq := hW_scal
    tubeFn_mixed := I.tubeFn_mixed
    hTube_mixed_holo := fun m αs j₀ μ₀ ζ₀ hζ₀ ↦
      tubeFn_coord_differentiableAt_of_differentiableOn (I.hTube_mixed_holo_on m αs) j₀ μ₀ ζ₀ hζ₀
    hTube_mixed_schwinger_bridge := I.hTube_mixed_schwinger_bridge
    hTube_mixed_wightman_boundary := hbdry.2.1
    hWightman_mixed_shift := hbdry.2.2
    hWightman_mixed_locality := I.hLocality_mixed
    hWightman_pseudoscalar_lorentz := I.hPseudoscalar_lorentz
    hWightman_stress1_lorentz := I.hStress1_lorentz
    hWightman_curvQuad1_lorentz := I.hCurvQuad1_lorentz
    channelState := I.channelState
    hState_scalar0pp := I.hState_scalar0pp
    hState_chan_trans := I.hState_chan_trans
    hState_chan_vacuum_inner := I.hState_chan_vacuum_inner
    hState_chan_inner := I.hState_chan_inner
    mixedState := I.mixedState
    hMixedState_zero := I.hMixedState_zero
    hMixedState_scalar := I.hMixedState_scalar
    hMixedState_one := I.hMixedState_one
    hMixedState_dense := I.hMixedState_dense
    hMixedState_trans := I.hMixedState_trans
    hMixedState_inner := I.hMixedState_inner
    hCurvQuad_antisymm_left := I.hCurvQuad_antisymm_left
    hCurvQuad_antisymm_right := I.hCurvQuad_antisymm_right
    hCurvQuad_pair_symm := I.hCurvQuad_pair_symm
    hExcited_curvQuad_weyl := I.hExcited_curvQuad_weyl
    hParity_orthog := I.hParity_orthog
    hExcited_scalar0pp := I.hExcited_scalar0pp
    hExcited_pseudoscalar0mp := I.hExcited_pseudoscalar0mp
    hExcited_stress01 := I.hExcited_stress01
    hPoly_excited := I.hPoly_excited
    q_norm := I.q_norm
    hLoopPoly_norm_upper := I.hLoopPoly_norm_upper
    hLoopPoly_norm_lower := I.hLoopPoly_norm_lower
    hDim_filtration_unbounded := I.hDim_filtration_unbounded }

end MultiChannelSystemJW1

/-!
## Step 4 (`MC4`): Smooth Temporal and Spatial Plateau Cutoffs and Conserved Stress-Energy Tensor (`JW-3`)

To recover total relativistic four-momentum `P_ν` from the local energy-momentum density `T_{0ν}(x)`
without sharp boundary discontinuities, we construct:
1. `canonicalTimeCutoff : ℝ → ℝ` from `Real.smoothTransition (1 - t ^ 2)` normalized to unit
   integral and supported inside `[-1, 1]`;
2. `canonicalSpatialCutoffSeq : ℕ → SchwartzMap Spacetime4 ℂ`, equal identically to
   `canonicalTimeCutoff (x 0)` across the spatial ball `x_1^2 + x_2^2 + x_3^2 ≤ (R_idx + 1)^2` and
   smoothly vanishing outside `x_1^2 + x_2^2 + x_3^2 ≥ (R_idx + 2)^2`.
-/

section ConservedStressTensorJW3

/-- Unnormalized smooth temporal bump `Real.smoothTransition (1 - t ^ 2)` supported in `[-1, 1]`. -/
def rawTimeBump (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - t ^ 2)

private lemma rawTimeBump_supp {t : ℝ} (h : rawTimeBump t ≠ 0) : |t| ≤ 1 := by
  by_contra hgt
  have hgt' : 1 < |t| := lt_of_not_ge hgt
  have hsq : 1 < t ^ 2 := by
    have h1 : 1 ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ hgt' zero_le_one (by decide)
    rwa [one_pow, sq_abs] at h1
  apply h
  unfold rawTimeBump
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma rawTimeBump_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) rawTimeBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma rawTimeBump_hasCompactSupport : HasCompactSupport rawTimeBump := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  exact abs_le.mp (rawTimeBump_supp ht)

private lemma rawTimeBump_integral_pos : 0 < ∫ t : ℝ, rawTimeBump t := by
  have hcont : Continuous rawTimeBump := rawTimeBump_contDiff.continuous
  have hint : Integrable rawTimeBump volume :=
    hcont.integrable_of_hasCompactSupport rawTimeBump_hasCompactSupport
  have hnn : ∀ t : ℝ, 0 ≤ rawTimeBump t := fun t ↦ Real.smoothTransition.nonneg _
  have h0_pos : 0 < rawTimeBump 0 := by
    unfold rawTimeBump
    rw [zero_pow (by decide), sub_zero, Real.smoothTransition.one_of_one_le le_rfl]
    exact one_pos
  exact integral_pos_of_integrable_nonneg_nonzero hcont hint hnn h0_pos.ne'

/-- Unit-integral smooth temporal cutoff supported in `[-1, 1]`. -/
def canonicalTimeCutoff (t : ℝ) : ℝ :=
  (∫ s : ℝ, rawTimeBump s)⁻¹ * rawTimeBump t

theorem canonicalTimeCutoff_int_one_and_supp :
    (∫ t : ℝ, canonicalTimeCutoff t) = 1 ∧
    ∀ t : ℝ, canonicalTimeCutoff t ≠ 0 → |t| ≤ 1 := by
  have hpos := rawTimeBump_integral_pos
  refine ⟨?_, fun t hne ↦ rawTimeBump_supp (right_ne_zero_of_mul hne)⟩
  unfold canonicalTimeCutoff
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Raw four-dimensional spacetime plateau function at spatial radius index `R_idx`. -/
def spatialPlateauRaw (R_idx : ℕ) (x : Spacetime4) : ℂ :=
  ((canonicalTimeCutoff (x 0) *
      Real.smoothTransition
        (((R_idx : ℝ) + 2) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) : ℝ) : ℂ)

private lemma spatialPlateauRaw_hasCompactSupport (R_idx : ℕ) :
    HasCompactSupport (spatialPlateauRaw R_idx) := by
  let B : ℝ := (R_idx : ℝ) + 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Spacetime4) B) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hprod_ne : canonicalTimeCutoff (x 0) *
      Real.smoothTransition (((R_idx : ℝ) + 2) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) ≠ 0 :=
    fun h0 ↦ hx (by simp [spatialPlateauRaw, h0])
  have ht_le : |x 0| ≤ 1 :=
    canonicalTimeCutoff_int_one_and_supp.2 (x 0) (left_ne_zero_of_mul hprod_ne)
  have hsp_ne : Real.smoothTransition
      (((R_idx : ℝ) + 2) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) ≠ 0 :=
    right_ne_zero_of_mul hprod_ne
  have hsp_lt : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 < ((R_idx : ℝ) + 2) ^ 2 := by
    by_contra hge
    exact hsp_ne (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp hge]))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB]
  intro μ
  rw [Real.norm_eq_abs]
  fin_cases μ
  · dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) R_idx]
  · have h1 : |x 1| ^ 2 < ((R_idx : ℝ) + 2) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have h2 : |x 1| < (R_idx : ℝ) + 2 := abs_lt_of_sq_lt_sq' h1 (by positivity) |>.2
    dsimp [B]; linarith
  · have h1 : |x 2| ^ 2 < ((R_idx : ℝ) + 2) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    have h2 : |x 2| < (R_idx : ℝ) + 2 := abs_lt_of_sq_lt_sq' h1 (by positivity) |>.2
    dsimp [B]; linarith
  · have h1 : |x 3| ^ 2 < ((R_idx : ℝ) + 2) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : |x 3| < (R_idx : ℝ) + 2 := abs_lt_of_sq_lt_sq' h1 (by positivity) |>.2
    dsimp [B]; linarith

private lemma spatialPlateauRaw_contDiff (R_idx : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (spatialPlateauRaw R_idx) := by
  have hp : ∀ μ : Fin 4, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦ x μ) := fun μ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff
  have htc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦ canonicalTimeCutoff (x 0)) :=
    (contDiff_const.mul rawTimeBump_contDiff).comp (hp 0)
  have hsp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦
      Real.smoothTransition (((R_idx : ℝ) + 2) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 3).pow 2)))
  exact Complex.ofRealCLM.contDiff.comp (htc.mul hsp)

/-- Smooth Schwartz spatial-cutoff plateau sequence `canonicalSpatialCutoffSeq`. -/
def canonicalSpatialCutoffSeq (R_idx : ℕ) : SchwartzMap Spacetime4 ℂ :=
  (spatialPlateauRaw_hasCompactSupport R_idx).toSchwartzMap (spatialPlateauRaw_contDiff R_idx)

theorem canonicalSpatialCutoffSeq_plateau (R_idx : ℕ) (x : Spacetime4)
    (hball : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 ≤ ((R_idx : ℝ) + 1) ^ 2) :
    canonicalSpatialCutoffSeq R_idx x = (canonicalTimeCutoff (x 0) : ℂ) := by
  change spatialPlateauRaw R_idx x = (canonicalTimeCutoff (x 0) : ℂ)
  unfold spatialPlateauRaw
  have h1 : 1 ≤ ((R_idx : ℝ) + 2) ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) := by
    have hnn : 0 ≤ (R_idx : ℝ) := Nat.cast_nonneg R_idx
    nlinarith
  rw [Real.smoothTransition.one_of_one_le h1, mul_one]

/-- Continuum Ward and matrix-element inputs for assembling `ConservedContinuumStressTensorClause4D`
    (`JW-3`), with `timeCutoff` and `spatialCutoffSeq` supplied concretely by
    `canonicalTimeCutoff` and `canonicalSpatialCutoffSeq`. -/
structure StressWardContinuumInput4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (core : GroundedYangMills4DCore G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L core) where
  stressMatrixElem : jw1.H_full → jw1.H_full → Fin 4 → Fin 4 → TemperedDistribution Spacetime4 ℂ
  hStress_vacuum_state : ∀ (ψ : jw1.H_full) (μ ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    stressMatrixElem ψ jw1.Ω_full μ ν f =
      ⟪ψ, jw1.channelState (jw1.embedTag (.stress2pp μ ν)) f⟫_ℂ
  hStress_borchers_matrix_elem :
    ∀ (r s : ℕ) (αs : Fin r → jw1.ChannelIdx) (βs : Fin s → jw1.ChannelIdx)
      (R : ℝ) (hR : 0 < R)
      (f : Fin r → SchwartzMap Spacetime4 ℂ)
      (h : SchwartzMap Spacetime4 ℂ)
      (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hh : ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (μ ν : Fin 4),
      stressMatrixElem
        (jw1.mixedState r αs (schwartzProdOfCpt r R f hR hf))
        (jw1.mixedState s βs (schwartzProdOfCpt s R g hR hg))
        μ ν h =
      jw1.wightman_mixed (r + (s + 1))
        (Fin.append (fun k : Fin r ↦ αs (Fin.rev k))
          (Fin.cons (jw1.embedTag (.stress2pp μ ν)) βs))
        (schwartzProdOfCpt (r + (s + 1)) R (starRevAppend f (Fin.cons h g)) hR
          (starRevAppend_bdd hf (fun k ↦ by
            refine Fin.cases ?_ ?_ k
            · simpa using hh
            · intro j; simpa using hg j)))
  hStress_symm_state : ∀ (μ ν : Fin 4),
    jw1.channelState (jw1.embedTag (.stress2pp μ ν)) =
      jw1.channelState (jw1.embedTag (.stress2pp ν μ))
  hStress_symm_elem : ∀ (φ ψ : jw1.H_full) (μ ν : Fin 4),
    stressMatrixElem φ ψ μ ν = stressMatrixElem φ ψ ν μ
  hStress_conserved_state : ∀ (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    HasDerivAt
      (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
      0 0
  hStress_conserved_elem : ∀ (φ ψ : jw1.H_full) (ν : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
    HasDerivAt
      (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) *
        stressMatrixElem φ ψ μ ν (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f))
      0 0
  c_trace_anom : ℝ
  hc_trace_anom_ne_zero : c_trace_anom ≠ 0
  hQuantum_trace_anomaly : ∀ f : SchwartzMap Spacetime4 ℂ,
    (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
      jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
      (c_trace_anom : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f
  hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
    jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0
  hPoincare_momentum_gen : ∀ (r : ℕ) (αs : Fin r → jw1.ChannelIdx)
    (F : SchwartzMap (SpacetimeN r) ℂ) (φ : jw1.H_full) (ν : Fin 4),
    let ψ := jw1.mixedState r αs F
    ∃ p_val : ℂ,
      HasDerivAt (fun t : ℝ ↦ ⟪φ, jw1.U_full ⟨t • basisVec4 ν, 1⟩ ψ⟫_ℂ)
        (Complex.I * p_val) 0 ∧
      Tendsto (fun R_idx : ℕ ↦ stressMatrixElem φ ψ 0 ν (canonicalSpatialCutoffSeq R_idx))
        atTop (𝓝 p_val)

/-- **Turnkey `JW-3` Constructor (`buildConservedStressTensor4D`):**
    Welds `StressWardContinuumInput4D` with the smooth unit-integral temporal cutoff
    `canonicalTimeCutoff` and plateau sequence `canonicalSpatialCutoffSeq`. -/
def buildConservedStressTensor4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L core}
    (W : StressWardContinuumInput4D L core jw1) :
    ConservedContinuumStressTensorClause4D G L core jw1 where
  stressMatrixElem := W.stressMatrixElem
  hStress_vacuum_state := W.hStress_vacuum_state
  hStress_borchers_matrix_elem := W.hStress_borchers_matrix_elem
  hStress_symm_state := W.hStress_symm_state
  hStress_symm_elem := W.hStress_symm_elem
  hStress_conserved_state := W.hStress_conserved_state
  hStress_conserved_elem := W.hStress_conserved_elem
  c_trace_anom := W.c_trace_anom
  hc_trace_anom_ne_zero := W.hc_trace_anom_ne_zero
  hQuantum_trace_anomaly := W.hQuantum_trace_anomaly
  hStress00_nonzero := W.hStress00_nonzero
  timeCutoff := canonicalTimeCutoff
  hTimeCutoff_int_one := canonicalTimeCutoff_int_one_and_supp.1
  hTimeCutoff_supp := canonicalTimeCutoff_int_one_and_supp.2
  spatialCutoffSeq := canonicalSpatialCutoffSeq
  hSpatialCutoff_plateau := canonicalSpatialCutoffSeq_plateau
  hPoincare_momentum_gen := W.hPoincare_momentum_gen

end ConservedStressTensorJW3

/-!
## Step 5 (`MC5`): Two-Loop Asymptotic Freedom (`JW-2`) and Short-Distance Product Expansion (`JW-4`)

1. **Two-loop implies one-loop scaling:** Whenever `a_lat m → 0⁺` and `β_lat m` satisfies the
   two-loop asymptotic relation `β_lat m - c₁ log(1/(Λ_YM a_lat m)) - c₁ r₂ log(log(1/(Λ_YM a_lat m))) → 0`,
   dividing by `log(1 / a_lat m) → +∞` derives `β_lat m / log(1 / a_lat m) → c₁` directly.
2. **Centered one-point vanishing (`vac1 = 0`):** Every centered observable `aff Z (fieldMean s β N φ) φ`
   has identical zero one-point lattice Schwinger pairing at every rung, pinning `vac1 = 0`.
3. **Non-perturbative scalar identity kernel (`JW-4`):** Setting `wilsonIdentityC .scalar0pp .scalar0pp z`
   equal to `(jw2.twoPointRadial (euclidNorm4 z) : ℂ)` derives both short-distance non-vanishing on
   `0 < euclidNorm4 z ≤ r_OPE` and the directional `r^8 (log(1/r))^2 → jw2.c_AF` asymptotic-freedom
   limit directly from `jw2.hShortDistance_af_limit`.
-/

section AsymptoticFreedomAndProductExpansion

/-- Asymptotic log-log difference vanishing implies leading logarithmic ratio convergence
    `b_m / log(1 / a_m) → c₁`. -/
theorem tendsto_div_log_of_sub_log_log_tendsto_zero
    {a_lat β_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    {Λ_YM c₁ r₂ : ℝ} (hΛ_pos : 0 < Λ_YM)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m - c₁ * Real.log (1 / (Λ_YM * a_lat m)) -
          c₁ * r₂ * Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ β_lat m / Real.log (1 / a_lat m)) atTop (𝓝 c₁) := by
  have ha_gt : Tendsto a_lat atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha_zero, Eventually.of_forall ha_pos⟩
  have hinv_a : Tendsto (fun m : ℕ ↦ 1 / a_lat m) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp ha_gt).congr fun m ↦ by simp [one_div]
  have hlog_a : Tendsto (fun m : ℕ ↦ Real.log (1 / a_lat m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_a
  have hprod_gt : Tendsto (fun m : ℕ ↦ Λ_YM * a_lat m) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ha_zero.const_mul Λ_YM,
       Eventually.of_forall fun m ↦ mul_pos hΛ_pos (ha_pos m)⟩
  have hL_top : Tendsto (fun m : ℕ ↦ Real.log (1 / (Λ_YM * a_lat m))) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hprod_gt)).congr fun m ↦ by
      simp [one_div]
  have hinv_loga : Tendsto (fun m : ℕ ↦ (Real.log (1 / a_lat m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_a
  have hrem_div : Tendsto
      (fun m : ℕ ↦
        (β_lat m - c₁ * Real.log (1 / (Λ_YM * a_lat m)) -
          c₁ * r₂ * Real.log (Real.log (1 / (Λ_YM * a_lat m)))) / Real.log (1 / a_lat m))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hTwoLoop.mul hinv_loga
  have hratio_L : Tendsto
      (fun m : ℕ ↦ Real.log (1 / (Λ_YM * a_lat m)) / Real.log (1 / a_lat m))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun m : ℕ ↦ 1 - Real.log Λ_YM * (Real.log (1 / a_lat m))⁻¹)
        atTop (𝓝 (1 - Real.log Λ_YM * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_loga)
    rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hlog_a.eventually_gt_atTop 0] with m hm
    have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
    have hL_eq : Real.log (1 / (Λ_YM * a_lat m)) = Real.log (1 / a_lat m) - Real.log Λ_YM := by
      rw [one_div, mul_inv, Real.log_mul (inv_ne_zero hΛ_pos.ne') (inv_ne_zero ha_ne),
        Real.log_inv, one_div, Real.log_inv]
      ring
    rw [hL_eq]
    field_simp [hm.ne']
  have hll_div_L : Tendsto
      (fun m : ℕ ↦ Real.log (Real.log (1 / (Λ_YM * a_lat m))) / Real.log (1 / (Λ_YM * a_lat m)))
      atTop (𝓝 0) := by
    have hlog_o : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      have h := isLittleO_log_rpow_atTop one_pos |>.tendsto_div_nhds_zero
      exact h.congr' (by filter_upwards [eventually_gt_atTop 0] with u hu; rw [Real.rpow_one])
    exact hlog_o.comp hL_top
  have hll_div_loga : Tendsto
      (fun m : ℕ ↦ Real.log (Real.log (1 / (Λ_YM * a_lat m))) / Real.log (1 / a_lat m))
      atTop (𝓝 0) := by
    have hprod := hll_div_L.mul hratio_L
    rw [ zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 0, hlog_a.eventually_gt_atTop 0] with m hL1 hLa
    field_simp [hL1.ne', hLa.ne']
  have hcomb := (hrem_div.add (hratio_L.const_mul c₁)).add (hll_div_loga.const_mul (c₁ * r₂))
  rw [mul_one, zero_add, mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hlog_a.eventually_gt_atTop 0] with m hLa
  field_simp [hLa.ne']
  ring

/-- Centered `rescaledCubeField` has identically zero 1-point lattice Schwinger distribution on ALL
    `F : SchwartzMap (SpacetimeN 1) ℂ` at every rung, yielding `core.schwinger 1 f = 0` (`vac1 = 0`). -/
theorem rescaledCubeField_latticeSchwinger_one_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β a : ℝ) (M : ℕ) [NeZero M] (F : SchwartzMap (SpacetimeN 1) ℂ) :
    latticeSchwinger C.wilsonPlaq β (cube4 M) a
      (rescaledCubeField C Z β (cube4 M)) 1 F = 0 := by
  rw [latticeSchwinger_apply_siteCorr]
  have hcorr0 : ∀ x : SpacetimeN 1,
      siteCorr C.wilsonPlaq β (cube4 M) a (rescaledCubeField C Z β (cube4 M)) 1 x = 0 := by
    intro x
    have hcov_cube : ∀ (y v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        plaqCubeCellField C.wilsonPlaq (y + v) (shiftConfig v U) =
          plaqCubeCellField C.wilsonPlaq y U :=
      fun y v U ↦ plaqCubeCellField_shift C.wilsonPlaq y v U
    have hcov_res : ∀ (y v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
        rescaledCubeField C Z β (cube4 M) (y + v) (shiftConfig v U) =
          rescaledCubeField C Z β (cube4 M) y U :=
      cov_aff _ _ hcov_cube
    have hcont_cube : ∀ y : Site4D (cube4 M), Continuous (plaqCubeCellField C.wilsonPlaq y) :=
      fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y
    let site0 : Site4D (cube4 M) := idxSite (cube4 M) (cellIdx a 1 x 0)
    have hmean0 : fieldMean C.wilsonPlaq β (cube4 M) (rescaledCubeField C Z β (cube4 M)) = 0 := by
      unfold rescaledCubeField
      rw [fieldMean_aff C.continuous_wilsonPlaq β _ _ hcont_cube, sub_self, mul_zero]
    unfold siteCorr siteCorrSites
    have hprod : (fun U : Link4D (cube4 M) → G ↦
        ∏ i : Fin 1, rescaledCubeField C Z β (cube4 M) (idxSite (cube4 M) (cellIdx a 1 x i)) U) =
        fun U ↦ rescaledCubeField C Z β (cube4 M) site0 U := by
      funext U; rw [Fin.prod_univ_one]
    rw [hprod]
    have hsh : ymExpect4D G C.wilsonPlaq β (cube4 M) (rescaledCubeField C Z β (cube4 M) site0) =
        fieldMean C.wilsonPlaq β (cube4 M) (rescaledCubeField C Z β (cube4 M)) := by
      unfold fieldMean
      have heq : rescaledCubeField C Z β (cube4 M) site0 =
          fun U ↦ rescaledCubeField C Z β (cube4 M) 0 (shiftConfig (-site0) U) := by
        funext U
        have h := hcov_res site0 (-site0) U
        rw [add_neg_cancel] at h
        exact h.symm
      rw [heq]
      exact Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) C.wilsonPlaq β (-site0) _
    rw [hsh, hmean0]
  simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]

/-- **Turnkey `JW-2` Constructor (`buildAsymptoticFreedomClause4D`):**
    Derives one-loop logarithmic scaling automatically from `hBeta_twoLoop_asymptotic` via
    `beta_log_scaling_of_twoLoop_asymptotic`. -/
def buildAsymptoticFreedomClause4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * core.a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * core.a_lat m))))
      atTop (𝓝 0))
    (vac1 : ℂ)
    (hSchwinger1 : ∀ f : OffDiagSchwartzSubmodule 1,
      core.schwinger 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x))
    (twoPointRadial : ℝ → ℝ)
    (hRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0))
    (hRadial_rep : ∀ F : OffDiagSchwartzSubmodule 2,
      core.schwinger 2 F - vac1 ^ 2 * (∫ x : SpacetimeN 2, F.1 x) =
        ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ))
    (hAF_lim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF)) :
    ShortDistanceAsymptoticFreedomClause4D G L core where
  Λ_YM := Λ_YM
  hΛ_YM_pos := hΛ_pos
  c_AF := c_AF
  hc_AF_pos := hc_AF_pos
  hBeta_log_scaling :=
    tendsto_div_log_of_sub_log_log_tendsto_zero core.ha_pos core.ha_tendsto_zero hΛ_pos hTwoLoop
  hBeta_twoLoop_asymptotic := hTwoLoop
  vac1 := vac1
  hSchwinger1_const := hSchwinger1
  twoPointRadial := twoPointRadial
  hTwoPointRadial_cont := hRadial_cont
  hTwoPoint_conn_schwinger_rep := hRadial_rep
  hShortDistance_af_limit := hAF_lim

private lemma euclidNorm4_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (u : Spacetime4) :
    euclidNorm4 (r • u) = r * euclidNorm4 u := by
  unfold euclidNorm4
  have hsq : euclidNormSq4 (r • u) = r ^ 2 * euclidNormSq4 u := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

/-- The exponent of the remainder of the short-distance expansion after `K` subtracted terms,
    with the two conditions that clause `JW-4` of the target asks of its field `M_rem`: at
    least `-5` at `K = 0`, and tending to infinity. Added 2026-11-28 (the stake page, 9N and
    9P): before, the route fixed the exponent to `K - 5`. -/
structure OPERemainderExponent4D where
  M : ℕ → ℝ
  hzero_ge : -5 ≤ M 0
  hatTop : Tendsto M atTop atTop

/-- The linear exponent `K - 5`, the one the route fixed until 2026-11-28. -/
def linearOPERemainderExponent4D : OPERemainderExponent4D where
  M := fun K : ℕ ↦ (K : ℝ) - 5
  hzero_ge := by norm_num
  hatTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Short-distance product-expansion input (`MC5`, `JW-4`), with the remainder exponent the
    datum `remExp` (`M_rem K := remExp.M K`) and the scalar `0^{++} × 0^{++}` identity
    coefficient is
    pinned to `(jw2.twoPointRadial (euclidNorm4 z) : ℂ)` so `hIdentity_scalar_ne_zero` and
    `hIdentity_scalar_af_limit` follow automatically from `jw2.hShortDistance_af_limit`. -/
structure ShortDistanceProductInput4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (base : GroundedYangMills4D G L)
    (jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore)
    (jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore) where
  remExp : OPERemainderExponent4D
  r_base : ℝ
  hr_base_pos : 0 < r_base
  opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → jw1.ChannelIdx
  offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ
  wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → Spacetime4 → ℂ
  logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℕ
  ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K : ℕ) → Fin K → ℝ
  hWilsonC_power_log_bound :
    ∀ (a b : CurvatureChannelTag4D) (K : ℕ) (k : Fin K) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a b K k z‖ ≤
        ampBound a b K k *
          (euclidNorm4 z) ^
            ((jw1.chanDim (opeBasis a b K k) : ℝ) -
              (jw1.chanDim (jw1.embedTag a) : ℝ) -
              (jw1.chanDim (jw1.embedTag b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K k)
  remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
    (Fin n → jw1.ChannelIdx) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ
  hOPE_remainder :
    ∀ (a b : CurvatureChannelTag4D) (K n : ℕ) (γs : Fin n → jw1.ChannelIdx)
      (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
      (f_left f_right : SchwartzMap Spacetime4 ℂ)
      (g : Fin n → SchwartzMap Spacetime4 ℂ)
      (F_ab : OffDiagSchwartzSubmodule (n + 2))
      (F_spec : OffDiagSchwartzSubmodule n)
      (F_center : OffDiagSchwartzSubmodule (n + 1)),
      0 < δ_spec →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (remExp.M K)) + 9) →
      (∀ u : Spacetime4, f_left u ≠ 0 →
        euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ v : Spacetime4, f_right v ≠ 0 →
        euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
      (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
      (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
        g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
      (∀ x : SpacetimeN (n + 2),
        F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
      (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
      (∀ y : SpacetimeN (n + 1),
        F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
      let cid : Spacetime4 → ℂ :=
        if a = .scalar0pp ∧ b = .scalar0pp then
          fun w ↦ (jw2.twoPointRadial (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a b
      ‖jw1.schwinger_mixed (n + 2) (Fin.cons (jw1.embedTag a) (Fin.cons (jw1.embedTag b) γs)) F_ab -
        (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed n γs F_spec +
          ∑ k : Fin K, wilsonC a b K k z * (∫ v : Spacetime4, f_right v) *
            jw1.schwinger_mixed (n + 1) (Fin.cons (opeBasis a b K k) γs) F_center)‖ ≤
        remConst a b K n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (remExp.M K)

/-- **Turnkey `JW-4` Constructor (`buildWilsonOPEClause4D`):**
    Shrinks `r_base` automatically to a radius `r_OPE > 0` inside which `jw2.twoPointRadial > 0`
    by `jw2.hShortDistance_af_limit`, proving `hIdentity_scalar_ne_zero` and
    `hIdentity_scalar_af_limit` without extra hypotheses. -/
def buildWilsonOPEClause4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {base : GroundedYangMills4D G L}
    {jw1 : MultiChannelCurvatureFieldSystem4D G L base.toGroundedYangMills4DCore}
    {jw2 : ShortDistanceAsymptoticFreedomClause4D G L base.toGroundedYangMills4DCore}
    (O : ShortDistanceProductInput4D L base jw1 jw2) :
    ShortDistanceWilsonOPEClause4D G L base jw1 jw2 :=
  have hev_pos : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < r ^ 8 * (Real.log (1 / r)) ^ 2 * jw2.twoPointRadial r :=
    jw2.hShortDistance_af_limit.eventually (Ioi_mem_nhds jw2.hc_AF_pos)
  have hex_r0 : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → jw2.twoPointRadial r ≠ 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
    refine ⟨δ / 2, half_pos hδ, fun r hr0 hr_le hrad0 ↦ ?_⟩
    have hmem : r ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith, hr0⟩
    have hgt : 0 < r ^ 8 * (Real.log (1 / r)) ^ 2 * jw2.twoPointRadial r := hball hmem
    rw [hrad0, mul_zero] at hgt
    exact lt_irrefl 0 hgt
  let r₀ := Classical.choose hex_r0
  have hr₀_spec := Classical.choose_spec hex_r0
  let r_OPE : ℝ := min O.r_base r₀
  have hr_OPE_pos : 0 < r_OPE := lt_min O.hr_base_pos hr₀_spec.1
  let cid : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ :=
    fun a b ↦
      if a = .scalar0pp ∧ b = .scalar0pp then
        fun w ↦ (jw2.twoPointRadial (euclidNorm4 w) : ℂ)
      else O.offScalarIdentityC a b
  { r_OPE := r_OPE
    hr_OPE_pos := hr_OPE_pos
    M_rem := O.remExp.M
    hM_rem_zero_ge := O.remExp.hzero_ge
    hM_rem_atTop := O.remExp.hatTop
    opeBasis := O.opeBasis
    wilsonIdentityC := cid
    wilsonC := O.wilsonC
    logPower := O.logPower
    ampBound := O.ampBound
    hWilsonC_power_log_bound := fun a b K k z hz_pos hz_le ↦
      O.hWilsonC_power_log_bound a b K k z hz_pos (hz_le.trans (min_le_left _ _))
    remConst := O.remConst
    hOPE_asymptotic_remainder := fun a b K n γs x₀ z δ_spec ρ f_left f_right g
        F_ab F_spec F_center hδ hz_pos hz_le hρ0 h4ρ hρ_pow hfl hfr hgspec hgsep hFab hFspec hFctr ↦
      O.hOPE_remainder a b K n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
        hδ hz_pos (hz_le.trans (min_le_min_right _ (min_le_left _ _)))
        hρ0 h4ρ hρ_pow hfl hfr hgspec hgsep hFab hFspec hFctr
    hIdentity_scalar_ne_zero := fun z hz_pos hz_le ↦ by
      dsimp [cid]
      exact Complex.ofReal_ne_zero.mpr
        (hr₀_spec.2 (euclidNorm4 z) hz_pos (hz_le.trans (min_le_right _ _)))
    hIdentity_scalar_af_limit := fun u hu1 ↦ by
      have hreal_lim : Tendsto
          (fun r : ℝ ↦ ((r ^ 8 * (Real.log (1 / r)) ^ 2 * jw2.twoPointRadial r : ℝ) : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jw2.c_AF : ℂ)) :=
        (Complex.continuous_ofReal.tendsto jw2.c_AF).comp jw2.hShortDistance_af_limit
      refine hreal_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 < r := hr
      dsimp [cid]
      rw [euclidNorm4_smul_nonneg hr0.le u, hu1, mul_one, Complex.ofReal_mul] }

end AsymptoticFreedomAndProductExpansion

/-!
## Step 6 (`MC6`): Synthesis Constructors for `Nonempty (ClayCompleteYangMills4D G L)` and `CP-9`

When a continuum limit is assembled through `groundedCore_of_offDiagLimit` together with
`MultiChannelContinuumInput4D`, `StressWardContinuumInput4D`, and `ShortDistanceProductInput4D`:
1. `nonempty_clayComplete_of_groundedOffDiag` constructs `Nonempty (ClayCompleteYangMills4D G L)`;
2. Choosing `R_aux := F.rep` for any `F : FaithfulGaugeCarrier G d` (including reducible carriers
   such as the Dirac representation `S_+ ⊕ S_-` of `Spin(4k)`) pins `faithfulLoopChan` directly to
   `embedAuxLoopPoly4D`, inhabiting `Nonempty (ClayCompleteFaithfulYangMills4D G F)`.
-/

section CompleteAndFaithfulSynthesis

/-- **Master `ClayCompleteYangMills4D` Assembly Theorem (`nonempty_clayComplete_of_groundedOffDiag`, `MC6a`):**
    Welds `groundedCore_of_offDiagLimit`, `onePoint_laplace_schwartz_excited`, `buildMultiChannelFieldSystem4D`,
    `buildAsymptoticFreedomClause4D`, `buildConservedStressTensor4D`, `buildWilsonOPEClause4D`, and
    `forwardTubeHolomorphy_of_groundedCore_and_fullTube` into `Nonempty (ClayCompleteYangMills4D G L)`. -/
theorem nonempty_clayComplete_of_groundedOffDiag
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
        atTop (𝓝 (S n F)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {d_aux : ℕ} (R_aux : ContUnitaryRep G d_aux)
    (I_mc : MultiChannelContinuumInput4D L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap)
      R_aux)
    (hFull_cont : ∀ φ ψ : I_mc.H_full,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, I_mc.U_tube_full p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D))
    (hFull_holo : ∀ (φ ψ : I_mc.H_full) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, I_mc.U_tube_full (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0))
    (vac1 : ℂ)
    (hSchwinger1 : ∀ f : OffDiagSchwartzSubmodule 1,
      S 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x))
    (twoPointRadial : ℝ → ℝ)
    (hRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0))
    (hRadial_rep : ∀ F : OffDiagSchwartzSubmodule 2,
      S 2 F - vac1 ^ 2 * (∫ x : SpacetimeN 2, F.1 x) =
        ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ))
    (hAF_lim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF))
    (W_stress : StressWardContinuumInput4D L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap)
      (buildMultiChannelFieldSystem4D I_mc))
    (O_ope : ShortDistanceProductInput4D L
      { groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
          hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
          r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap with
        hPos_variance := hEuclid.2.2.2.2.2.2.2
        hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuclid.2.2.2.2.2.2.2
        hUrsell4_ne_zero := hUrs }
      (buildMultiChannelFieldSystem4D I_mc)
      (buildAsymptoticFreedomClause4D hΛ_pos hc_AF_pos hTwoLoop vac1 hSchwinger1
        twoPointRadial hRadial_cont hRadial_rep hAF_lim)) :
    Nonempty (ClayCompleteYangMills4D G L) := by
  let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let jw2 := buildAsymptoticFreedomClause4D (core := core) hΛ_pos hc_AF_pos hTwoLoop
    vac1 hSchwinger1 twoPointRadial hRadial_cont hRadial_rep hAF_lim
  let jw3 := buildConservedStressTensor4D W_stress
  let jw4 := buildWilsonOPEClause4D O_ope
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_lat hN_pos a_lat ha_pos
    ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
    hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin
    hC₀ hlaws ho4 hreal hEuclid hgap jw1 hFull_cont hFull_holo
  exact ⟨{ toGroundedYangMills4D := base
           jw1_local_poly := jw1
           jw2_asymptotic_freedom := jw2
           jw3_stress_tensor := jw3
           jw4_wilson_ope := jw4
           cp10_tube_holo := cp10 }⟩

/-- **Master `CP-9` Faithful Companion Assembly Theorem (`nonempty_clayCompleteFaithful_of_groundedOffDiag`, `MC6b`):**
    By instantiating the fourth summand `embedAuxLoopPoly4D` of `FullChannelIdx4D` with `F.rep`,
    constructs `Nonempty (ClayCompleteFaithfulYangMills4D G F)` for EVERY `F : FaithfulGaugeCarrier G d`
    — including reducible faithful carriers such as `Spin(4k)` Dirac `S_+ ⊕ S_-` where `L.carrier.rep`
    itself has a non-trivial central kernel. -/
theorem nonempty_clayCompleteFaithful_of_groundedOffDiag
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d_F)
    (hLieDim : Module.finrank ℝ F.lieAlg =
      Module.finrank ℝ
        (Aperanton.SimpleLieMatrixReduction4D.lieTangent
          (Aperanton.SimpleLieMatrixReduction4D.carrierRange L)
          (Aperanton.SimpleLieMatrixReduction4D.isClosed_carrierRange L)))
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m)
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_tendsto_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR_tendsto_atTop : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hβ_tendsto_atTop : Tendsto β_lat atTop atTop)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_gauge_inv : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (g : Site4D (cube4 (N_lat m)) → G) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U)
    (hφ_shift_cov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (r_loc : ℕ → ℕ)
    (hr_loc_tendsto_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hφ_local : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)), SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hφ_cont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLattice_origin : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F_s.1)
        atTop (𝓝 (S n F_s)))
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    (I_mc : MultiChannelContinuumInput4D L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap)
      F.rep)
    (hFull_cont : ∀ φ ψ : I_mc.H_full,
      ContinuousOn (fun p : Spacetime4 × Spacetime4 ↦ ⟪φ, I_mc.U_tube_full p.1 p.2 ψ⟫_ℂ)
        (Set.univ ×ˢ ClosedForwardCone4D))
    (hFull_holo : ∀ (φ ψ : I_mc.H_full) (z₀ : Fin 4 → ℂ) (μ₀ : Fin 4),
      imVec4 z₀ ∈ ForwardCone4D →
      DifferentiableAt ℂ
        (fun w : ℂ ↦
          let z := Function.update z₀ μ₀ w
          ⟪φ, I_mc.U_tube_full (fun ν ↦ (z ν).re) (imVec4 z) ψ⟫_ℂ)
        (z₀ μ₀))
    {Λ_YM c_AF : ℝ} (hΛ_pos : 0 < Λ_YM) (hc_AF_pos : 0 < c_AF)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * a_lat m))))
      atTop (𝓝 0))
    (vac1 : ℂ)
    (hSchwinger1 : ∀ f : OffDiagSchwartzSubmodule 1,
      S 1 f = vac1 * (∫ x : SpacetimeN 1, f.1 x))
    (twoPointRadial : ℝ → ℝ)
    (hRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0))
    (hRadial_rep : ∀ F_s : OffDiagSchwartzSubmodule 2,
      S 2 F_s - vac1 ^ 2 * (∫ x : SpacetimeN 2, F_s.1 x) =
        ∫ x : SpacetimeN 2, F_s.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ))
    (hAF_lim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 c_AF))
    (W_stress : StressWardContinuumInput4D L
      (groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
        hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
        r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap)
      (buildMultiChannelFieldSystem4D I_mc))
    (O_ope : ShortDistanceProductInput4D L
      { groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
          hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
          r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap with
        hPos_variance := hEuclid.2.2.2.2.2.2.2
        hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuclid.2.2.2.2.2.2.2
        hUrsell4_ne_zero := hUrs }
      (buildMultiChannelFieldSystem4D I_mc)
      (buildAsymptoticFreedomClause4D hΛ_pos hc_AF_pos hTwoLoop vac1 hSchwinger1
        twoPointRadial hRadial_cont hRadial_rep hAF_lim)) :
    Nonempty (ClayCompleteFaithfulYangMills4D G F) := by
  let core := groundedCore_of_offDiagLimit N_lat hN_pos a_lat ha_pos ha_tendsto_zero
    hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv hφ_shift_cov
    r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let jw2 := buildAsymptoticFreedomClause4D (core := core) hΛ_pos hc_AF_pos hTwoLoop
    vac1 hSchwinger1 twoPointRadial hRadial_cont hRadial_rep hAF_lim
  let jw3 := buildConservedStressTensor4D W_stress
  let jw4 := buildWilsonOPEClause4D O_ope
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_lat hN_pos a_lat ha_pos
    ha_tendsto_zero hIR_tendsto_atTop β_lat hβ_pos hβ_tendsto_atTop φ_lat hφ_gauge_inv
    hφ_shift_cov r_loc hr_loc_tendsto_zero hφ_local hφ_cont S hLattice_origin
    hC₀ hlaws ho4 hreal hEuclid hgap jw1 hFull_cont hFull_holo
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := jw1
      jw2_asymptotic_freedom := jw2
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := cp10 }
  exact ⟨{ L := L
           clay := Q
           hLieDim_eq := hLieDim
           faithfulLoopChan := embedAuxLoopPoly4D
           Z_faithfulLoop := I_mc.renorm.Z_auxLoop
           hZ_faithfulLoop_pos := I_mc.renorm.hZ_auxLoop_pos
           faithfulLoopMix := I_mc.renorm.auxLoopMix
           c_faithfulLoop := I_mc.renorm.c_auxLoop
           hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩

end CompleteAndFaithfulSynthesis

end

end Aperanton.MultiChannelWightmanAndEMT4D

#print axioms Aperanton.MultiChannelWightmanAndEMT4D.card_curvatureChannelTag4D
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.embed4D_pairwise_disjoint
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.fullWickPhase4D_norm_one_and_ne_zero
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.channelLocalityRadius4D_tendsto_zero
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.lattice_stress_trace_eq_scalar
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.latticeChannelObs4D_laws
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.latticeMixedSchwinger_apply_and_zero
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.tube_cont_and_holo_of_osIsometry
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.groundedCore_cp10_cont_and_holo
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed_zero_and_shift
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.buildMultiChannelFieldSystem4D
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.canonicalTimeCutoff_int_one_and_supp
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.canonicalSpatialCutoffSeq_plateau
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.tendsto_div_log_of_sub_log_log_tendsto_zero
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.rescaledCubeField_latticeSchwinger_one_eq_zero
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.buildWilsonOPEClause4D
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.nonempty_clayComplete_of_groundedOffDiag
#print axioms Aperanton.MultiChannelWightmanAndEMT4D.nonempty_clayCompleteFaithful_of_groundedOffDiag
