/-
  Planar-Square Connected Lattice Fourth Cumulant and Non-Gaussian Interaction Transfer in Four Dimensions
  (`Aperanton.LatticePlanarSquareCumulant4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: FREE WAVES VERSUS GENUINE QUANTUM SCATTERING ON A FOUR-DIMENSIONAL GRID
  =====================================================================================================

  What distinguishes a world of non-interacting waves from a world with real forces and particle
  scattering?

  Imagine dropping pebbles into a calm pond, or sending weak light waves through empty space in classic
  electromagnetism. Two wave packets pass right through one another without deflecting: the total field
  is a linear superposition of independent modes, and in quantum mechanics the probability weights of
  independent modes are bell-shaped Gaussian distributions.

  1. WICK PAIRINGS AND WHY TWO-BODY CORRELATIONS ALONE CANNOT DETECT INTERACTION:
     In a free ("Gaussian") quantum field theory, suppose a zero-average local observable `X` is measured
     at four distinct points `x_0, x_1, x_2, x_3` of four-dimensional Euclidean spacetime. Even when
     particles never scatter off one another, the four-point average `E[X(x_0) X(x_1) X(x_2) X(x_3)]` is
     NOT zero! A single free quantum can propagate independently from `x_0` to `x_1` while a second,
     completely unrelated quantum propagates from `x_2` to `x_3` — or `(x_0, x_2)` with `(x_1, x_3)`, or
     `(x_0, x_3)` with `(x_1, x_2)`. Summing those three independent two-body propagation channels gives
     Wick's Gaussian pairing law:
       `E_free[X_0 X_1 X_2 X_3] = E[X_0 X_1] E[X_2 X_3] + E[X_0 X_2] E[X_1 X_3] + E[X_0 X_3] E[X_1 X_2]`.

     To isolate genuine four-body connectedness — a single connected quantum history linking all four
     spacetime regions rather than two separate pairs — statistical mechanics and quantum field theory
     subtract every disconnected partition of `{0, 1, 2, 3}` via the 15-term Möbius Ursell cumulant
     `U_4` (`ursellPoly4` / `ursellCumulant4`):
       `U_4 = S_4(0,1,2,3)`
            `- [S_2(0,1) S_2(2,3) + S_2(0,2) S_2(1,3) + S_2(0,3) S_2(1,2)]`
            `- [S_1(0) S_3(1,2,3) + S_1(1) S_3(0,2,3) + S_1(2) S_3(0,1,3) + S_1(3) S_3(0,1,2)]`
            `+ 2 [six (1, 1, 2) products] - 6 S_1(0) S_1(1) S_1(2) S_1(3)`.
     Whenever a centered observable obeys scalar Gaussian Wick factorization, `U_4` vanishes identically.
     Conversely, a strictly non-zero `U_4` certifies that the continuum quantum field theory is genuinely
     non-Gaussian (`hUrsell4_ne_zero` in `GroundedYangMills4D`, ruling out generalized free fields).

  2. VACUUM TADPOLE CANCELLATION ON THE CENTERED 24-FACE HYPERCUBE LATTICE FIELD:
     On a four-dimensional periodic spacetime grid `cube4 N` with bond variables `U : Link4D (cube4 N) → G`
     weighted by the Haar-Wilson Boltzmann measure (`ymExpect4D G C.wilsonPlaq β (cube4 N)`), local gauge
     relabelling forbids measuring a single bond or non-closed Lie-algebra component directly. Instead,
     local curvature energy is probed by the gauge-invariant 24-face hypercube boundary average
     `plaqCubeCellField C.wilsonPlaq`.

     Because empty quantum space ("the vacuum") teems with zero-point curvature fluctuations, the raw
     hypercube average has a non-zero background expectation `κ = E_β[plaqCubeCellField]`. Subtracting
     that exact torus-translation-invariant vacuum mean and multiplying by a deterministic wave-function
     scale `Z_lat m` defines `rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m))`. Section 1 proves
     that at every lattice site `x`, its Wilson expectation is identically zero, which forces all four
     one-point lattice Schwinger evaluations `S_1` to vanish identically. Consequently, all eleven terms
     of `ursellPoly4` containing a singleton block (`1+3`, `1+1+2`, and `1+1+1+1` vacuum tadpoles) drop
     out on the nose, reducing `ursellCumulant4 (rescaledCubeFam ...)` to the pure connected combination
     `S_4(0,1,2,3) - S_2(0,1) S_2(2,3) - S_2(0,2) S_2(1,3) - S_2(0,3) S_2(1,2)` with `(Z_lat m)^4`
     factored cleanly in front.

  3. SINGLE-LOOP GLUON BOX CONTRACTIONS AND THE POSITIVE `3 / (4 dim 𝔤)` PLANAR-SQUARE SIGNAL:
     Section 2 expresses this lattice Ursell cumulant as a single four-point spacetime integral over
     `(ℝ^4)^4` of the test quadruple against the pointwise four-site connected Wilson cumulant
     `connSiteCumulant4`. Why is this connected cumulant strictly positive at short physical distances
     for the quadratic curvature density `:‖F‖^2:` of a non-abelian gauge group `G` (`dim 𝔤 ≥ 3`)?

     At short distances `r_0` much smaller than the confinement length, asymptotic freedom makes the
     effective gluon coupling small, and the centered hypercube observable behaves at leading order as a
     quadratic composite density built from `d_L = dim 𝔤 ≥ 3` color components of the spin-1 field
     strength `F^a_{μν}`. When four quadratic vertices `:F^2:(x_0), :F^2:(x_1), :F^2:(x_2), :F^2:(x_3)`
     are contracted by Wick's rule:
     - Every disconnected `(2, 2)` pairing — where `x_0` contracts only with `x_1` in one closed color
       loop while `x_2` contracts only with `x_3` in a second closed color loop — is subtracted away
       identically by `- S_2 S_2` (`ursellPoly4_sum_indep_components`).
     - What survives is the connected single-loop box diagram in which a single gluon color line runs
       through all four vertices in a closed 4-cycle! Placing the four points at the corners of a planar
       square `squareConfig4D r_0` of side `r_0 > 0`, all three reflection-holonomy 4-cycles around the
       square evaluate to the `4 × 4` identity matrix (`Tr(Λ^2 I_4) = 6`), and all `48 = 16 + 32`
       single-loop contractions (`16` perimeter + `32` diagonal-crossed cycles in
       `planar_square_48_wick_budget_reconciles_ymFreeUrsell4`) interfere constructively to produce a
       strictly positive universal ratio `U_4 / S_2^2 = 3 / (4 d_L) > 0` (Section 3).

  4. SMEARING ON SMOOTH PLANAR-SQUARE BUMPS AND RUNG-UNIFORM LOWER BOUNDS:
     Section 4 constructs an explicit smooth, nonnegative, compactly supported separated test quadruple
     `planarSquareTestQuadruple4D r_0` (and its variable-radius refinement `planarSquareBumpQuadruple4D`)
     localized in small balls around the four corners of `squareConfig4D r_0`, proves strict positivity
     of its four-fold integral product, and proves the quantitative lattice window transfer theorems
     `ursellCumulant4_rescaledCubeFam_lower_bound_of_site_window` and
     `ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window`: whenever the rescaled four-site
     connected Wilson cumulant is bounded below by `c_box > 0` (in particular, within `1/2` of the
     leading planar-square box amplitude) across the support of the test bumps, the smeared lattice
     `ursellCumulant4` satisfies `‖ursellCumulant4 (rescaledCubeFam ...) T_0‖ ≥ δ_4 > 0`, ready to feed
     the continuum reconstruction bridge `groundedYangMills4D_of_rescaledSchedule`.
-/
import Aperanton.PlanarSquareUrsellAndX3Exclusion4D
import Aperanton.RescaledScheduleGroundedBridge4D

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

namespace Aperanton.LatticePlanarSquareCumulant4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D

noncomputable section

/-!
## Section 1: Exact Zero Wilson Expectation and Four-Point Cumulant Reduction on `rescaledCubeFam`

In a general quantum field theory with a non-vanishing vacuum expectation `S_1 ≠ 0`, the fourth Ursell
cumulant `ursellPoly4` contains fifteen partition terms: one connected `(4)` term, three `(2, 2)` pair
products, four `(1, 3)` vacuum-tadpole products, six `(1, 1, 2)` products, and one `(1, 1, 1, 1)`
product. On the lattice, subtracting the exact Haar-Wilson expectation `fieldMean` inside
`rescaledCubeField` centers the hypercube observable at every torus site simultaneously. Consequently,
every one-point lattice Schwinger functional vanishes identically, collapsing `ursellCumulant4` to the
four-point expectation minus the three disconnected two-point pairings with `(Z_lat m)^4` factored out.
-/

section CenteredCumulantReduction

/-- Canonical one-slot embedding `Fin 1 ↪ Fin 4` selecting vertex `a` of a four-point test tuple. -/
def quadEmb1 (a : Fin 4) : Fin 1 ↪ Fin 4 :=
  ⟨fun _ ↦ a, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Canonical two-slot embedding `Fin 2 ↪ Fin 4` selecting distinct vertices `(a, b)` (`a ≠ b`). -/
def quadEmb2 (a b : Fin 4) (hab : a ≠ b) : Fin 2 ↪ Fin 4 :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl⟩

/-- **Zero-Mean Schwinger Reduction of `ursellCumulant4` (`ursellCumulant4_eq_of_one_eq_zero`):**
    Whenever an off-diagonal Schwinger family `S` has vanishing one-point functional (`∀ F, S 1 F = 0`),
    all `(1, 3)`, `(1, 1, 2)`, and `(1, 1, 1, 1)` vacuum-tadpole partitions in `ursellPoly4` vanish,
    leaving `S_4(0,1,2,3) - S_2(0,1) S_2(2,3) - S_2(0,2) S_2(1,3) - S_2(0,3) S_2(1,2)`. -/
theorem ursellCumulant4_eq_of_one_eq_zero
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS1 : ∀ F : OffDiagSchwartzSubmodule 1, S 1 F = 0)
    (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 S T =
      S 4 (T.subProd (Function.Embedding.refl (Fin 4))) -
        S 2 (T.subProd (quadEmb2 0 1 (by decide))) * S 2 (T.subProd (quadEmb2 2 3 (by decide))) -
        S 2 (T.subProd (quadEmb2 0 2 (by decide))) * S 2 (T.subProd (quadEmb2 1 3 (by decide))) -
        S 2 (T.subProd (quadEmb2 0 3 (by decide))) * S 2 (T.subProd (quadEmb2 1 2 (by decide))) := by
  unfold ursellCumulant4 ursellPoly4
  simp only [hS1, zero_mul, mul_zero, add_zero, sub_zero]
  rw [sub_sub, sub_sub, ← add_assoc]
  have h_add : ∀ {a₁ a₂ b₁ b₂ : ℂ}, a₁ = a₂ → b₁ = b₂ → a₁ + b₁ = a₂ + b₂ :=
    fun h₁ h₂ ↦ by rw [h₁, h₂]
  have h_mul : ∀ {a₁ a₂ b₁ b₂ : ℂ}, a₁ = a₂ → b₁ = b₂ → a₁ * b₁ = a₂ * b₂ :=
    fun h₁ h₂ ↦ by rw [h₁, h₂]
  refine congrArg (S 4 (T.subProd (Function.Embedding.refl (Fin 4))) - ·) ?_
  refine h_add (h_add ?_ ?_) ?_
  · refine h_mul ?_ ?_ <;>
      exact congrArg (S 2 ∘ T.subProd) (Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl)
  · refine h_mul ?_ ?_ <;>
      exact congrArg (S 2 ∘ T.subProd) (Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl)
  · refine h_mul ?_ ?_ <;>
      exact congrArg (S 2 ∘ T.subProd) (Function.Embedding.ext fun i ↦ by fin_cases i <;> rfl)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Subtracting `fieldMean s β N φ` gives exact zero Haar-Wilson expectation at every torus site `x`
    for any continuous shift-covariant site observable `φ`. -/
theorem ymExpect4D_centred_eq_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x : Site4D N, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (x : Site4D N) :
    ymExpect4D G s β N (centred s β N φ x) = 0 := by
  unfold centred
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hcont x) continuous_const,
    mean_site β hcov x, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, sub_self]

/-- Pointwise factorization `rescaledCubeField = Z * centred(plaqCubeCellField)`. -/
theorem rescaledCubeField_eq_mul_centred {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x : Site4D N) (U : Link4D N → G) :
    rescaledCubeField C Z β N x U =
      Z * centred C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq) x U :=
  rfl

/-- **Exact Zero Wilson Expectation of `rescaledCubeField` (`ymExpect4D_rescaledCubeField_eq_zero`):**
    At every coupling `β`, every scale `Z`, every torus `N`, and every site `x : Site4D N`,
    `ymExpect4D G C.wilsonPlaq β N (rescaledCubeField C Z β N x) = 0`. -/
theorem ymExpect4D_rescaledCubeField_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N) :
    ymExpect4D G C.wilsonPlaq β N (rescaledCubeField C Z β N x) = 0 := by
  have hfun : rescaledCubeField C Z β N x =
      fun U ↦ Z * centred C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq) x U := rfl
  rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq β N Z _,
    ymExpect4D_centred_eq_zero C.continuous_wilsonPlaq β N
      (fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
      (fun y v U ↦ plaqCubeCellField_shift C.wilsonPlaq y v U) x,
    mul_zero]

/-- Degree-`n` homogeneity `c^n` of `siteCorrSites` under constant rescaling `ψ ↦ c * ψ`. -/
theorem siteCorrSites_smul (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (c : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (σ : Fin n → Site4D N) :
    siteCorrSites s β N (fun y U ↦ c * ψ y U) n σ = c ^ n * siteCorrSites s β N ψ n σ := by
  unfold siteCorrSites
  rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (c ^ n)]
  congr 1
  funext U
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Degree-`n` homogeneity `c^n` of the cell-piecewise correlator `siteCorr` under `ψ ↦ c * ψ`. -/
theorem siteCorr_smul (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a c : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (x : SpacetimeN n) :
    siteCorr s β N a (fun y U ↦ c * ψ y U) n x = c ^ n * siteCorr s β N a ψ n x := by
  unfold siteCorr
  exact siteCorrSites_smul s β N c ψ n _

/-- Degree-`n` homogeneity `(c : ℂ)^n` of `latticeSchwinger` at every order `n` under `ψ ↦ c * ψ`. -/
theorem latticeSchwinger_smul (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a c : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a (fun y U ↦ c * ψ y U) n F =
      (c : ℂ) ^ n * latticeSchwinger s β N a ψ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [siteCorr_smul]
  push_cast
  ring

/-- Degree-`n` scale pullout on `rescaledCubeFam` separating `(Z_lat m : ℂ)^n` from the unit-scale
    centered hypercube Schwinger functional. -/
theorem rescaledCubeFam_eq_pow_mul_centred {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    rescaledCubeFam C N_lat a_lat β_lat Z_lat m n F =
      (Z_lat m : ℂ) ^ n *
        latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField C.wilsonPlaq))
          n F := by
  unfold rescaledCubeFam
  rw [latS_apply, latS_apply]
  exact latticeSchwinger_smul C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m)
    (centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField C.wilsonPlaq)) n F.1

/-- One-point vanishing for the unrescaled centered hypercube field `centred ... plaqCubeCellField`. -/
theorem latS_centred_plaqCube_one_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : OffDiagSchwartzSubmodule 1) :
    latS C.wilsonPlaq β N a (centred C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq)) 1 F = 0 := by
  rw [latS_apply,
    latticeSchwinger_one_apply C.wilsonPlaq β N a _
      (fun x v U ↦ by unfold centred; rw [plaqCubeCellField_shift]) F.1,
    ymExpect4D_centred_eq_zero C.continuous_wilsonPlaq β N
      (fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
      (fun y v U ↦ plaqCubeCellField_shift C.wilsonPlaq y v U) 0,
    Complex.ofReal_zero, mul_zero]

/-- **Identical Vanishing of One-Point Lattice Schwinger Functionals (`rescaledCubeFam_one_eq_zero`):**
    Because `rescaledCubeField` has exact zero Wilson expectation at the origin and is shift-covariant,
    `rescaledCubeFam C N_lat a_lat β_lat Z_lat m 1 F = 0` for every `F : OffDiagSchwartzSubmodule 1`. -/
theorem rescaledCubeFam_one_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (F : OffDiagSchwartzSubmodule 1) :
    rescaledCubeFam C N_lat a_lat β_lat Z_lat m 1 F = 0 := by
  rw [rescaledCubeFam_eq_pow_mul_centred, latS_centred_plaqCube_one_eq_zero, mul_zero]

/-- **Exact Centered Four-Point Lattice Cumulant Identity (`ursellCumulant4_rescaledCubeFam_eq_four_sub_pairs`):**
    For any `T : SeparatedTestQuadruple4D` and any schedule `(N_lat, a_lat, β_lat, Z_lat)` at rung `m`:
    1. Every site expectation of `rescaledCubeField` vanishes, and all four one-point Schwinger terms
       `rescaledCubeFam ... m 1 (T.subProd ι)` (`ι : Fin 1 ↪ Fin 4`, in particular `quadEmb1 i`) equal `0`;
    2. `ursellCumulant4 (rescaledCubeFam C N_lat a_lat β_lat Z_lat m) T` reduces on the 4D Haar-Wilson
       measure to `S_4(0,1,2,3) - S_2(0,1) S_2(2,3) - S_2(0,2) S_2(1,3) - S_2(0,3) S_2(1,2)`;
    3. The deterministic wave-function factor `(Z_lat m : ℂ)^4` pulls out cleanly from all four terms. -/
theorem ursellCumulant4_rescaledCubeFam_eq_four_sub_pairs
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D) :
    let S_m := rescaledCubeFam C N_lat a_lat β_lat Z_lat m
    let S_c := latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField C.wilsonPlaq))
    (∀ x : Site4D (cube4 (N_lat m)),
      ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (rescaledCubeField C (Z_lat m) (β_lat m) (cube4 (N_lat m)) x) = 0) ∧
    (∀ ι : Fin 1 ↪ Fin 4, S_m 1 (T.subProd ι) = 0) ∧
    (∀ i : Fin 4, S_m 1 (T.subProd (quadEmb1 i)) = 0) ∧
    ursellCumulant4 S_m T =
      S_m 4 (T.subProd (Function.Embedding.refl (Fin 4))) -
        S_m 2 (T.subProd (quadEmb2 0 1 (by decide))) * S_m 2 (T.subProd (quadEmb2 2 3 (by decide))) -
        S_m 2 (T.subProd (quadEmb2 0 2 (by decide))) * S_m 2 (T.subProd (quadEmb2 1 3 (by decide))) -
        S_m 2 (T.subProd (quadEmb2 0 3 (by decide))) * S_m 2 (T.subProd (quadEmb2 1 2 (by decide))) ∧
    ursellCumulant4 S_m T = (Z_lat m : ℂ) ^ 4 * ursellCumulant4 S_c T := by
  intro S_m S_c
  have h1_m : ∀ F : OffDiagSchwartzSubmodule 1, S_m 1 F = 0 :=
    rescaledCubeFam_one_eq_zero C N_lat a_lat β_lat Z_lat m
  have h1_c : ∀ F : OffDiagSchwartzSubmodule 1, S_c 1 F = 0 :=
    latS_centred_plaqCube_one_eq_zero C (β_lat m) (a_lat m) (cube4 (N_lat m))
  have hred_m := ursellCumulant4_eq_of_one_eq_zero S_m h1_m T
  have hred_c := ursellCumulant4_eq_of_one_eq_zero S_c h1_c T
  refine ⟨fun x ↦ ymExpect4D_rescaledCubeField_eq_zero C (Z_lat m) (β_lat m) (cube4 (N_lat m)) x,
    fun ι ↦ h1_m (T.subProd ι),
    fun i ↦ h1_m (T.subProd (quadEmb1 i)),
    hred_m, ?_⟩
  rw [hred_m, hred_c]
  simp only [S_m, S_c, rescaledCubeFam_eq_pow_mul_centred]
  ring

end CenteredCumulantReduction

/-!
## Section 2: Pointwise Four-Site Connected Wilson Cumulant `connSiteCumulant4` and Exact Integration

Each two-point Schwinger term `S_2(i, j)` in the reduced cumulant is an integral over `(ℝ^4)^2`, so a
product `S_2(i, j) * S_2(k, l)` on Complementary pairs `{i, j} ⊔ {k, l} = {0, 1, 2, 3}` is a product of
two `(ℝ^4)^2` integrals. By Fubini's theorem (`integral_prod_mul`) composed with coordinate re-indexing
on `(ℝ^4)^4` (`SpacetimeN 4`), all three disconnected products fold into the *same* `(ℝ^4)^4` integral
as `S_4(0, 1, 2, 3)`!

At each spacetime configuration `x : SpacetimeN 4`, the integrand factors into the four-point test
weight `(∏ i, f_i(x_i))` times `(Z_lat m)^4` times the microscopic four-site connected Wilson cumulant
`connSiteCumulant4` evaluated at the four lattice cells `⌊x_i / a_m⌋ mod N_m`.
-/

section SiteCumulantAndIntegral

/-- **Four-Site Connected Haar-Wilson Cumulant (`connSiteCumulant4`):**
    Pointwise connected four-site correlation of the centered observable `centred s β N φ` on `Site4D N`:
    `E_β[∏_{i=0}^3 φ_c(σ_i)] - E_β[φ_c(σ_0) φ_c(σ_1)] E_β[φ_c(σ_2) φ_c(σ_3)]`
    `- E_β[φ_c(σ_0) φ_c(σ_2)] E_β[φ_c(σ_1) φ_c(σ_3)] - E_β[φ_c(σ_0) φ_c(σ_3)] E_β[φ_c(σ_1) φ_c(σ_2)]`. -/
def connSiteCumulant4
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) -
    ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) -
    ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) -
    ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U)

section LatticeProperties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Torus translation invariance of `connSiteCumulant4` for any shift-covariant site observable `φ`. -/
theorem connSiteCumulant4_shift (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (σ : Fin 4 → Site4D N) (v : Site4D N) :
    connSiteCumulant4 G s β N φ (fun i ↦ σ i + v) = connSiteCumulant4 G s β N φ σ := by
  have hc : ∀ (y : Site4D N) (U : Link4D N → G),
      centred s β N φ (y + v) (shiftConfig v U) = centred s β N φ y U := fun y U ↦ by
    unfold centred
    rw [hcov]
  have h4 : ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i + v) U) =
      ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) := by
    rw [← ymExpect4D_shiftConfig (G := G) s β v
      (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i + v) U)]
    congr 1
    funext U
    exact Finset.prod_congr rfl fun i _ ↦ hc (σ i) U
  have h2 : ∀ i j : Fin 4,
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ i + v) U * centred s β N φ (σ j + v) U) =
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ i) U * centred s β N φ (σ j) U) := by
    intro i j
    rw [← ymExpect4D_shiftConfig (G := G) s β v
      (fun U ↦ centred s β N φ (σ i + v) U * centred s β N φ (σ j + v) U)]
    congr 1
    funext U
    rw [hc (σ i) U, hc (σ j) U]
  unfold connSiteCumulant4
  rw [h4, h2 0 1, h2 2 3, h2 0 2, h2 1 3, h2 0 3, h2 1 2]

/-- Affine shift invariance and `Z^4` homogeneity of `connSiteCumulant4` under `φ ↦ aff Z κ' φ`. -/
theorem connSiteCumulant4_aff {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z κ' : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x : Site4D N, Continuous (φ x))
    (σ : Fin 4 → Site4D N) :
    connSiteCumulant4 G s β N (aff Z κ' φ) σ = Z ^ 4 * connSiteCumulant4 G s β N φ σ := by
  have hc := centred_aff (G := G) (N := N) hs β Z κ' hcont
  unfold connSiteCumulant4
  rw [hc]
  have h4 : ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, (Z * centred s β N φ (σ i) U)) =
      Z ^ 4 * ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) := by
    have hprod : (fun U : Link4D N → G ↦ ∏ i : Fin 4, (Z * centred s β N φ (σ i) U)) =
        fun U ↦ Z ^ 4 * ∏ i : Fin 4, centred s β N φ (σ i) U := by
      funext U
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (Z ^ 4)]
  have h2 : ∀ i j : Fin 4,
      ymExpect4D G s β N (fun U ↦ (Z * centred s β N φ (σ i) U) * (Z * centred s β N φ (σ j) U)) =
        Z ^ 2 * ymExpect4D G s β N (fun U ↦ centred s β N φ (σ i) U * centred s β N φ (σ j) U) := by
    intro i j
    have hmul : (fun U : Link4D N → G ↦
        (Z * centred s β N φ (σ i) U) * (Z * centred s β N φ (σ j) U)) =
        fun U ↦ Z ^ 2 * (centred s β N φ (σ i) U * centred s β N φ (σ j) U) := by
      funext U
      ring
    rw [hmul, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (Z ^ 2)]
  rw [h4, h2 0 1, h2 2 3, h2 0 2, h2 1 3, h2 0 3, h2 1 2]
  ring

private lemma integral_permEquivN_four (perm : Equiv.Perm (Fin 4)) (g : SpacetimeN 4 → ℂ) :
    (∫ x : SpacetimeN 4, g (permEquivN 4 perm x)) = ∫ x : SpacetimeN 4, g x := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Spacetime4) perm.symm)
      (volume : Measure (SpacetimeN 4)) volume :=
    measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ (volume : Measure Spacetime4)) perm.symm
  have hfun : ∀ x : SpacetimeN 4,
      MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Spacetime4) perm.symm x =
        permEquivN 4 perm x := by
    intro x
    funext k
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4) perm.symm x (perm k)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have h := MeasurePreserving.integral_comp' hmp g
  simpa only [hfun] using h

private lemma siteCorrSites_two_eq (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ψ : Site4D N → (Link4D N → G) → ℝ) (a b : Site4D N) :
    siteCorrSites s β N ψ 2 ![a, b] =
      ymExpect4D G s β N (fun U ↦ ψ a U * ψ b U) := by
  unfold siteCorrSites
  congr 1
  funext U
  rw [Fin.prod_univ_two]
  rfl

/-- Fubini factorization rewriting the product of two disjoint two-point `latticeSchwinger`
    evaluations on `T` as a single four-point integral over `SpacetimeN 4`. -/
theorem latticeSchwinger_subProd_pair_mul
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (ψ : Site4D N → (Link4D N → G) → ℝ)
    (T : SeparatedTestQuadruple4D)
    (ι₁ ι₂ : Fin 2 ↪ Fin 4) (hdisj : ∀ i j : Fin 2, ι₁ i ≠ ι₂ j) :
    latticeSchwinger s β N a ψ 2 (T.subProd ι₁).1 *
        latticeSchwinger s β N a ψ 2 (T.subProd ι₂).1 =
      ∫ x : SpacetimeN 4,
        (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
          (((ymExpect4D G s β N
              (fun U ↦ ψ (idxSite N (cellIdx a 4 x (ι₁ 0))) U *
                ψ (idxSite N (cellIdx a 4 x (ι₁ 1))) U) *
            ymExpect4D G s β N
              (fun U ↦ ψ (idxSite N (cellIdx a 4 x (ι₂ 0))) U *
                ψ (idxSite N (cellIdx a 4 x (ι₂ 1))) U)) : ℝ) : ℂ) := by
  let f4 : Fin 4 → Fin 4 := ![ι₁ 0, ι₁ 1, ι₂ 0, ι₂ 1]
  have hinj : Function.Injective f4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f4] at hij
    · rfl
    · exact absurd (ι₁.injective hij) (by decide)
    · exact (hdisj 0 0 hij).elim
    · exact (hdisj 0 1 hij).elim
    · exact absurd (ι₁.injective hij) (by decide)
    · rfl
    · exact (hdisj 1 0 hij).elim
    · exact (hdisj 1 1 hij).elim
    · exact (hdisj 0 0 hij.symm).elim
    · exact (hdisj 1 0 hij.symm).elim
    · rfl
    · exact absurd (ι₂.injective hij) (by decide)
    · exact (hdisj 0 1 hij.symm).elim
    · exact (hdisj 1 1 hij.symm).elim
    · exact absurd (ι₂.injective hij) (by decide)
    · rfl
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hπ0 : π 0 = ι₁ 0 := rfl
  have hπ1 : π 1 = ι₁ 1 := rfl
  have hπ2 : π 2 = ι₂ 0 := rfl
  have hπ3 : π 3 = ι₂ 1 := rfl
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr,
      ← MeasureTheory.integral_prod_mul]
  let eSum : SpacetimeN 2 × SpacetimeN 2 ≃ᵐ (Fin 2 ⊕ Fin 2 → Spacetime4) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ Spacetime4)).symm
  let eFin : (Fin 2 ⊕ Fin 2 → Spacetime4) ≃ᵐ SpacetimeN 4 :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 4 ↦ Spacetime4) (finSumFinEquiv (m := 2) (n := 2))
  let split4 : SpacetimeN 2 × SpacetimeN 2 ≃ᵐ SpacetimeN 4 := eSum.trans eFin
  have hmp_split : MeasurePreserving split4 (volume.prod volume) volume := by
    have h1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 ↦ Spacetime4)
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin 4 ↦ Spacetime4)
      (finSumFinEquiv (m := 2) (n := 2))
    exact h2.comp h1
  have hsplit_val : ∀ p : SpacetimeN 2 × SpacetimeN 2,
      split4 p 0 = p.1 0 ∧ split4 p 1 = p.1 1 ∧ split4 p 2 = p.2 0 ∧ split4 p 3 = p.2 1 := by
    intro p
    exact ⟨Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4)
        (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inl 0),
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4)
        (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inl 1),
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4)
        (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inr 0),
      Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 ↦ Spacetime4)
        (finSumFinEquiv (m := 2) (n := 2)) (eSum p) (Sum.inr 1)⟩
  rw [← integral_permEquivN_four π⁻¹, ← hmp_split.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  obtain ⟨s0, s1, s2, s3⟩ := hsplit_val p
  have hT1 : (T.subProd ι₁).1 p.1 = T.f (ι₁ 0) (p.1 0) * T.f (ι₁ 1) (p.1 1) := by
    dsimp [SeparatedTestQuadruple4D.subProd]
    exact Fin.prod_univ_two _
  have hT2 : (T.subProd ι₂).1 p.2 = T.f (ι₂ 0) (p.2 0) * T.f (ι₂ 1) (p.2 1) := by
    dsimp [SeparatedTestQuadruple4D.subProd]
    exact Fin.prod_univ_two _
  have hπ_inv : ∀ u : Fin 4, (π⁻¹ : Equiv.Perm (Fin 4)) (π u) = u :=
    fun u ↦ Equiv.Perm.inv_def π ▸ π.symm_apply_apply u
  let x : SpacetimeN 4 := permEquivN 4 π⁻¹ (split4 p)
  have hx0 : x (ι₁ 0) = p.1 0 := by
    change split4 p (π⁻¹ (ι₁ 0)) = p.1 0
    rw [← hπ0, hπ_inv, s0]
  have hx1 : x (ι₁ 1) = p.1 1 := by
    change split4 p (π⁻¹ (ι₁ 1)) = p.1 1
    rw [← hπ1, hπ_inv, s1]
  have hx2 : x (ι₂ 0) = p.2 0 := by
    change split4 p (π⁻¹ (ι₂ 0)) = p.2 0
    rw [← hπ2, hπ_inv, s2]
  have hx3 : x (ι₂ 1) = p.2 1 := by
    change split4 p (π⁻¹ (ι₂ 1)) = p.2 1
    rw [← hπ3, hπ_inv, s3]
  have hprod_π : (T.subProd (Function.Embedding.refl (Fin 4))).1 x =
      T.f (ι₁ 0) (p.1 0) * T.f (ι₁ 1) (p.1 1) * T.f (ι₂ 0) (p.2 0) * T.f (ι₂ 1) (p.2 1) := by
    change (∏ k : Fin 4, T.f k (x k)) = _
    rw [← Equiv.prod_comp π (fun k : Fin 4 ↦ T.f k (x k)), Fin.prod_univ_four]
    simp only [hπ0, hπ1, hπ2, hπ3, hx0, hx1, hx2, hx3]
  have hc1 : siteCorr s β N a ψ 2 p.1 =
      ymExpect4D G s β N (fun U ↦
        ψ (idxSite N (cellIdx a 4 x (ι₁ 0))) U * ψ (idxSite N (cellIdx a 4 x (ι₁ 1))) U) := by
    unfold siteCorr siteCorrSites
    congr 1
    funext U
    rw [Fin.prod_univ_two]
    dsimp only
    have c0 : cellIdx a 2 p.1 0 = cellIdx a 4 x (ι₁ 0) := by
      funext μ; simp [cellIdx, hx0]
    have c1 : cellIdx a 2 p.1 1 = cellIdx a 4 x (ι₁ 1) := by
      funext μ; simp [cellIdx, hx1]
    rw [c0, c1]
  have hc2 : siteCorr s β N a ψ 2 p.2 =
      ymExpect4D G s β N (fun U ↦
        ψ (idxSite N (cellIdx a 4 x (ι₂ 0))) U * ψ (idxSite N (cellIdx a 4 x (ι₂ 1))) U) := by
    unfold siteCorr siteCorrSites
    congr 1
    funext U
    rw [Fin.prod_univ_two]
    dsimp only
    have c0 : cellIdx a 2 p.2 0 = cellIdx a 4 x (ι₂ 0) := by
      funext μ; simp [cellIdx, hx2]
    have c1 : cellIdx a 2 p.2 1 = cellIdx a 4 x (ι₂ 1) := by
      funext μ; simp [cellIdx, hx3]
    rw [c0, c1]
  dsimp only [Function.comp_apply]
  change ((T.subProd ι₁).1 p.1 * ((siteCorr s β N a ψ 2 p.1 : ℝ) : ℂ)) *
      ((T.subProd ι₂).1 p.2 * ((siteCorr s β N a ψ 2 p.2 : ℝ) : ℂ)) =
    (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
      (((ymExpect4D G s β N
          (fun U ↦ ψ (idxSite N (cellIdx a 4 x (ι₁ 0))) U *
            ψ (idxSite N (cellIdx a 4 x (ι₁ 1))) U) *
        ymExpect4D G s β N
          (fun U ↦ ψ (idxSite N (cellIdx a 4 x (ι₂ 0))) U *
            ψ (idxSite N (cellIdx a 4 x (ι₂ 1))) U)) : ℝ) : ℂ)
  rw [hT1, hT2, hprod_π, hc1, hc2]
  push_cast
  ring

private lemma integrable_schwartz4_mul_bounded (F : SchwartzMap (SpacetimeN 4) ℂ)
    (K : SpacetimeN 4 → ℝ) (hK_meas : Measurable K)
    {B : ℝ} (hK_bdd : ∀ x : SpacetimeN 4, |K x| ≤ B) :
    Integrable (fun x : SpacetimeN 4 ↦ F x * ((K x : ℝ) : ℂ)) volume := by
  have hFint : Integrable (fun x : SpacetimeN 4 ↦ F x) volume := F.integrable
  have hCmeas : AEStronglyMeasurable (fun x : SpacetimeN 4 ↦ ((K x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp hK_meas).aestronglyMeasurable
  have hKF : Integrable (fun x : SpacetimeN 4 ↦ ((K x : ℝ) : ℂ) * F x) volume :=
    hFint.bdd_mul (c := B) hCmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hK_bdd x)
  refine hKF.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  exact mul_comm _ _

private lemma measurable_and_bdd_pairCell (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ) (i j : Fin 4) :
    Measurable (fun x : SpacetimeN 4 ↦
      ymExpect4D G s β N (fun U ↦
        ψ (idxSite N (cellIdx a 4 x i)) U * ψ (idxSite N (cellIdx a 4 x j)) U)) ∧
    ∀ x : SpacetimeN 4,
      |ymExpect4D G s β N (fun U ↦
        ψ (idxSite N (cellIdx a 4 x i)) U * ψ (idxSite N (cellIdx a 4 x j)) U)| ≤
        siteCorrBound s β N ψ 2 := by
  have hstep : Measurable (fun k : Fin 4 → Fin 4 → ℤ ↦
      ymExpect4D G s β N (fun U ↦
        ψ (idxSite N (k i)) U * ψ (idxSite N (k j)) U)) := measurable_of_countable _
  refine ⟨hstep.comp (measurable_cellIdx a 4), fun x ↦ ?_⟩
  rw [← siteCorrSites_two_eq]
  unfold siteCorrBound
  exact Finset.single_le_sum
    (f := fun τ : Fin 2 → Site4D N ↦ |siteCorrSites s β N ψ 2 τ|)
    (fun τ _ ↦ abs_nonneg _)
    (Finset.mem_univ ![idxSite N (cellIdx a 4 x i), idxSite N (cellIdx a 4 x j)])

/-- Measurability and uniform global bound of `connSiteCumulant4` read on lattice cells of side `a`. -/
lemma measurable_and_bdd_connSiteCumulant4_cell
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) :
    Measurable (fun x : SpacetimeN 4 ↦
      connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i))) ∧
    ∃ B : ℝ, ∀ x : SpacetimeN 4,
      |connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i))| ≤ B := by
  let ψ := centred s β N φ
  have hm4 : Measurable (siteCorr s β N a ψ 4) := measurable_siteCorr s β N a ψ 4
  obtain ⟨m01, b01⟩ := measurable_and_bdd_pairCell s β N a ψ 0 1
  obtain ⟨m23, b23⟩ := measurable_and_bdd_pairCell s β N a ψ 2 3
  obtain ⟨m02, b02⟩ := measurable_and_bdd_pairCell s β N a ψ 0 2
  obtain ⟨m13, b13⟩ := measurable_and_bdd_pairCell s β N a ψ 1 3
  obtain ⟨m03, b03⟩ := measurable_and_bdd_pairCell s β N a ψ 0 3
  obtain ⟨m12, b12⟩ := measurable_and_bdd_pairCell s β N a ψ 1 2
  have hfun : (fun x : SpacetimeN 4 ↦
      connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i))) =
      fun x ↦ siteCorr s β N a ψ 4 x -
        ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 1)) U) *
          ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 2)) U * ψ (idxSite N (cellIdx a 4 x 3)) U) -
        ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 2)) U) *
          ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 3)) U) -
        ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 3)) U) *
          ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 2)) U) :=
    rfl
  refine ⟨by rw [hfun]; exact (((hm4.sub (m01.mul m23)).sub (m02.mul m13)).sub (m03.mul m12)),
    siteCorrBound s β N ψ 4 + 3 * (siteCorrBound s β N ψ 2) ^ 2, fun x ↦ ?_⟩
  rw [congrFun hfun x]
  have hb4 := abs_siteCorr_le s β N a ψ 4 x
  have hB2_nn : 0 ≤ siteCorrBound s β N ψ 2 := le_trans (abs_nonneg _) (b01 x)
  have hp1 : |ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 1)) U) *
      ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 2)) U * ψ (idxSite N (cellIdx a 4 x 3)) U)| ≤
      (siteCorrBound s β N ψ 2) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (b01 x) (b23 x) (abs_nonneg _) hB2_nn
  have hp2 : |ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 2)) U) *
      ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 3)) U)| ≤
      (siteCorrBound s β N ψ 2) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (b02 x) (b13 x) (abs_nonneg _) hB2_nn
  have hp3 : |ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 3)) U) *
      ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 2)) U)| ≤
      (siteCorrBound s β N ψ 2) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (b03 x) (b12 x) (abs_nonneg _) hB2_nn
  calc |siteCorr s β N a ψ 4 x - _ - _ - _|
      ≤ |siteCorr s β N a ψ 4 x - _ - _| + _ := abs_sub _ _
    _ ≤ |siteCorr s β N a ψ 4 x - _| + _ + _ := add_le_add (abs_sub _ _) le_rfl
    _ ≤ |siteCorr s β N a ψ 4 x| + _ + _ + _ := add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ siteCorrBound s β N ψ 4 + (siteCorrBound s β N ψ 2) ^ 2 +
          (siteCorrBound s β N ψ 2) ^ 2 + (siteCorrBound s β N ψ 2) ^ 2 := by
        linarith [hb4, hp1, hp2, hp3]
    _ = siteCorrBound s β N ψ 4 + 3 * (siteCorrBound s β N ψ 2) ^ 2 := by ring

/-- Parametric four-site integral identity for the centered affine rescaling `aff Z (fieldMean s β N φ) φ`
    of ANY continuous shift-covariant site observable `φ`. -/
theorem ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a Z : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ x : Site4D N, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T =
      (Z : ℂ) ^ 4 *
        ∫ x : SpacetimeN 4,
          (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
            (connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i)) : ℂ) := by
  let ψ := centred s β N φ
  let F₄ := (T.subProd (Function.Embedding.refl (Fin 4))).1
  have haff_eq : aff Z (fieldMean s β N φ) φ = fun y U ↦ Z * ψ y U := rfl
  have h1_c : ∀ F : OffDiagSchwartzSubmodule 1, latS s β N a ψ 1 F = 0 := fun F ↦ by
    rw [latS_apply,
      latticeSchwinger_one_apply s β N a ψ
        (fun x v U ↦ by unfold ψ centred; rw [hcov]) F.1,
      ymExpect4D_centred_eq_zero hs β N hcont hcov 0,
      Complex.ofReal_zero, mul_zero]
  have h1_z : ∀ F : OffDiagSchwartzSubmodule 1,
      latS s β N a (aff Z (fieldMean s β N φ) φ) 1 F = 0 := fun F ↦ by
    rw [haff_eq, latS_apply, latticeSchwinger_smul, ← latS_apply, h1_c F, mul_zero]
  have hpull : ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T =
      (Z : ℂ) ^ 4 * ursellCumulant4 (latS s β N a ψ) T := by
    rw [ursellCumulant4_eq_of_one_eq_zero _ h1_z T,
        ursellCumulant4_eq_of_one_eq_zero _ h1_c T]
    simp only [haff_eq, latS_apply, latticeSchwinger_smul]
    ring
  rw [hpull]
  congr 1
  rw [ursellCumulant4_eq_of_one_eq_zero (latS s β N a ψ) h1_c T]
  simp only [latS_apply]
  have hp01 := latticeSchwinger_subProd_pair_mul s β N a ψ T
    (quadEmb2 0 1 (by decide)) (quadEmb2 2 3 (by decide)) (by decide)
  have hp02 := latticeSchwinger_subProd_pair_mul s β N a ψ T
    (quadEmb2 0 2 (by decide)) (quadEmb2 1 3 (by decide)) (by decide)
  have hp03 := latticeSchwinger_subProd_pair_mul s β N a ψ T
    (quadEmb2 0 3 (by decide)) (quadEmb2 1 2 (by decide)) (by decide)
  have hq : (quadEmb2 0 1 (by decide)) 0 = 0 ∧ (quadEmb2 0 1 (by decide)) 1 = 1 ∧
      (quadEmb2 2 3 (by decide)) 0 = 2 ∧ (quadEmb2 2 3 (by decide)) 1 = 3 ∧
      (quadEmb2 0 2 (by decide)) 0 = 0 ∧ (quadEmb2 0 2 (by decide)) 1 = 2 ∧
      (quadEmb2 1 3 (by decide)) 0 = 1 ∧ (quadEmb2 1 3 (by decide)) 1 = 3 ∧
      (quadEmb2 0 3 (by decide)) 0 = 0 ∧ (quadEmb2 0 3 (by decide)) 1 = 3 ∧
      (quadEmb2 1 2 (by decide)) 0 = 1 ∧ (quadEmb2 1 2 (by decide)) 1 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2] at hp01 hp02 hp03
  rw [hp01, hp02, hp03, latticeSchwinger_apply_siteCorr s β N a ψ 4 F₄]
  obtain ⟨m01, b01⟩ := measurable_and_bdd_pairCell s β N a ψ 0 1
  obtain ⟨m23, b23⟩ := measurable_and_bdd_pairCell s β N a ψ 2 3
  obtain ⟨m02, b02⟩ := measurable_and_bdd_pairCell s β N a ψ 0 2
  obtain ⟨m13, b13⟩ := measurable_and_bdd_pairCell s β N a ψ 1 3
  obtain ⟨m03, b03⟩ := measurable_and_bdd_pairCell s β N a ψ 0 3
  obtain ⟨m12, b12⟩ := measurable_and_bdd_pairCell s β N a ψ 1 2
  have hB2_nn : 0 ≤ siteCorrBound s β N ψ 2 :=
    le_trans (abs_nonneg _) (b01 (0 : SpacetimeN 4))
  let g4 : SpacetimeN 4 → ℂ := fun x ↦ F₄ x * ((siteCorr s β N a ψ 4 x : ℝ) : ℂ)
  let gp1 : SpacetimeN 4 → ℂ := fun x ↦ F₄ x *
    (((ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 1)) U) *
       ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 2)) U * ψ (idxSite N (cellIdx a 4 x 3)) U)) : ℝ) : ℂ)
  let gp2 : SpacetimeN 4 → ℂ := fun x ↦ F₄ x *
    (((ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 2)) U) *
       ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 3)) U)) : ℝ) : ℂ)
  let gp3 : SpacetimeN 4 → ℂ := fun x ↦ F₄ x *
    (((ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 0)) U * ψ (idxSite N (cellIdx a 4 x 3)) U) *
       ymExpect4D G s β N (fun U ↦ ψ (idxSite N (cellIdx a 4 x 1)) U * ψ (idxSite N (cellIdx a 4 x 2)) U)) : ℝ) : ℂ)
  have i4 : Integrable g4 volume :=
    integrable_schwartz4_mul_bounded F₄ _ (measurable_siteCorr s β N a ψ 4)
      (abs_siteCorr_le s β N a ψ 4)
  have ip1 : Integrable gp1 volume :=
    integrable_schwartz4_mul_bounded F₄ _ (m01.mul m23)
      (B := (siteCorrBound s β N ψ 2) ^ 2) fun x ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (b01 x) (b23 x) (abs_nonneg _) hB2_nn
  have ip2 : Integrable gp2 volume :=
    integrable_schwartz4_mul_bounded F₄ _ (m02.mul m13)
      (B := (siteCorrBound s β N ψ 2) ^ 2) fun x ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (b02 x) (b13 x) (abs_nonneg _) hB2_nn
  have ip3 : Integrable gp3 volume :=
    integrable_schwartz4_mul_bounded F₄ _ (m03.mul m12)
      (B := (siteCorrBound s β N ψ 2) ^ 2) fun x ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (b03 x) (b12 x) (abs_nonneg _) hB2_nn
  have i41 : Integrable (fun x ↦ g4 x - gp1 x) volume := i4.sub ip1
  have i412 : Integrable (fun x ↦ (g4 x - gp1 x) - gp2 x) volume := i41.sub ip2
  change (∫ x : SpacetimeN 4, g4 x) - (∫ x : SpacetimeN 4, gp1 x) -
      (∫ x : SpacetimeN 4, gp2 x) - (∫ x : SpacetimeN 4, gp3 x) = _
  rw [← integral_sub i4 ip1, ← integral_sub i41 ip2, ← integral_sub i412 ip3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [g4, gp1, gp2, gp3, F₄, ψ]
  unfold connSiteCumulant4 siteCorr siteCorrSites
  dsimp only
  push_cast
  ring

/-- **Exact Four-Site Integral Formula (`ursellCumulant4_rescaledCubeFam_eq_integral_connSiteCumulant4`):**
    For every `T : SeparatedTestQuadruple4D`, `ursellCumulant4 (rescaledCubeFam C N_lat a_lat β_lat Z_lat m) T`
    equals `(Z_lat m : ℂ)^4` times the `(ℝ^4)^4` integral of `(T.subProd (.refl (Fin 4))).1` against
    the four-site connected Wilson cumulant `connSiteCumulant4` of `plaqCubeCellField C.wilsonPlaq`. -/
theorem ursellCumulant4_rescaledCubeFam_eq_integral_connSiteCumulant4
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 (rescaledCubeFam C N_lat a_lat β_lat Z_lat m) T =
      (Z_lat m : ℂ) ^ 4 *
        ∫ x : SpacetimeN 4,
          (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
            (connSiteCumulant4 G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField C.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ) :=
  ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 C.continuous_wilsonPlaq
    (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField C.wilsonPlaq)
    (fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
    (fun y v U ↦ plaqCubeCellField_shift C.wilsonPlaq y v U) T

end LatticeProperties

end SiteCumulantAndIntegral

/-!
## Section 3: Scalar Gaussian Site Control Versus Non-Abelian `48`-Wick Planar-Square Signal

To verify that `connSiteCumulant4` and `ursellCumulant4` genuinely separate free scalar Gaussian
statistics from non-abelian gauge dynamics:
1. If four centered lattice variables factorize by scalar Gaussian Wick pairing (`E[X_0 X_1 X_2 X_3] =
   E[X_0 X_1] E[X_2 X_3] + E[X_0 X_2] E[X_1 X_3] + E[X_0 X_3] E[X_1 X_2]`), `connSiteCumulant4 = 0`
   pointwise and `ursellCumulant4 (rescaledCubeFam ...) = 0` identically.
2. By contrast, for the quadratic curvature density `:‖F‖^2:` summed over `d_L = lieDimOf G L ≥ 3`
   gluon color generators of any compact connected simple Lie group `(G, L)`, all disconnected `2 + 2`
   color-pair contractions cancel out of `ursellPoly4`, while the `48 = 16 + 32` connected single-loop
   Wick contractions around `squareConfig4D r` yield a strictly positive signal
   `shortDistanceSquareVertexRatio (lieDimOf G L) * S_2^2 > 0`.
-/

section GaussianControlAndPlanarWickSignal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Site-Level Scalar Gaussian Control (`connSiteCumulant4_eq_zero_of_wick`):**
    If the centered variables `X_i = centred s β N φ (σ i)` obey scalar Gaussian Wick pairing under
    `ymExpect4D G s β N`, then `connSiteCumulant4 G s β N φ σ = 0`. -/
theorem connSiteCumulant4_eq_zero_of_wick
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N)
    (hwick : ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N φ (σ i) U) =
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 1) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 2) U * centred s β N φ (σ 3) U) +
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 2) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 3) U) +
      ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 0) U * centred s β N φ (σ 3) U) *
        ymExpect4D G s β N (fun U ↦ centred s β N φ (σ 1) U * centred s β N φ (σ 2) U)) :
    connSiteCumulant4 G s β N φ σ = 0 := by
  unfold connSiteCumulant4
  rw [hwick]
  ring

/-- **Smeared Lattice Scalar Gaussian Control (`ursellCumulant4_rescaledCubeFam_eq_zero_of_site_wick`):**
    Whenever the centered hypercube cell variables on the support of `T` factorize by scalar Gaussian
    Wick pairing, `ursellCumulant4 (rescaledCubeFam C N_lat a_lat β_lat Z_lat m) T = 0`. -/
theorem ursellCumulant4_rescaledCubeFam_eq_zero_of_site_wick
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T : SeparatedTestQuadruple4D)
    (hwick : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T.f i (x i) ≠ 0) →
      let s := C.wilsonPlaq
      let β := β_lat m
      let N := cube4 (N_lat m)
      let σ : Fin 4 → Site4D N := fun i ↦ idxSite N (cellIdx (a_lat m) 4 x i)
      ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, centred s β N (plaqCubeCellField s) (σ i) U) =
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 1) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 2) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) +
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 2) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 1) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) +
        ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 0) U *
            centred s β N (plaqCubeCellField s) (σ 3) U) *
          ymExpect4D G s β N (fun U ↦ centred s β N (plaqCubeCellField s) (σ 1) U *
            centred s β N (plaqCubeCellField s) (σ 2) U)) :
    ursellCumulant4 (rescaledCubeFam C N_lat a_lat β_lat Z_lat m) T = 0 := by
  rw [ursellCumulant4_rescaledCubeFam_eq_integral_connSiteCumulant4]
  suffices hint0 : (∫ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
        (connSiteCumulant4 G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField C.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ)) = 0 by
    rw [hint0, mul_zero]
  have hzero : ∀ x : SpacetimeN 4,
      (T.subProd (Function.Embedding.refl (Fin 4))).1 x *
        (connSiteCumulant4 G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField C.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) : ℂ) = 0 := by
    intro x
    by_cases hall : ∀ i : Fin 4, T.f i (x i) ≠ 0
    · rw [connSiteCumulant4_eq_zero_of_wick _ _ _ _ _ (hwick x hall), Complex.ofReal_zero, mul_zero]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hprod0 : (T.subProd (Function.Embedding.refl (Fin 4))).1 x = 0 := by
        change (∏ k : Fin 4, T.f k (x k)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod0, zero_mul]
  simp [hzero]

/-- **Non-Abelian `d_L ≥ 3` Composite `48`-Wick Planar-Square Signal Versus Scalar Gaussian Vanishing
    (`composite_gluon_48_wick_vs_scalar_gaussian_control`):**
    For every compact connected simple Lie group `(G, L)`, side length `r > 0`, and nonzero effective
    coupling `g_eff ≠ 0`:
    1. `3 ≤ lieDimOf G L` (`d_L ≥ 3` non-abelian color generators);
    2. Across `d_L` independent Gaussian color modes, all `2 + 2` disconnected pairings cancel out of
       `ursellPoly4` (`gff_multiComponent_wickSquare_ursell4`);
    3. Around the planar square `squareConfig4D r`, the `48 = 16 + 32` connected gluon loop contractions
       reconcile with `ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r) > 0` and leave the strictly
       positive signal `shortDistanceSquareVertexRatio (lieDimOf G L) * (g_eff^2 * S_2)^2 > 0`. -/
theorem composite_gluon_48_wick_vs_scalar_gaussian_control
    (L : IsCompactConnectedSimpleLieGroup G)
    {r : ℝ} (hr : 0 < r) {g_eff : ℝ} (hg : g_eff ≠ 0) :
    let d_L := lieDimOf G L
    let x_sq := squareConfig4D r
    3 ≤ d_L ∧
    (∀ g01 g02 g03 g12 g13 g23 : ℂ,
      ursellPoly4 0 0 0 0
        ((d_L : ℂ) * rawWickSq2 0 0 g01) ((d_L : ℂ) * rawWickSq2 0 0 g02)
        ((d_L : ℂ) * rawWickSq2 0 0 g03) ((d_L : ℂ) * rawWickSq2 0 0 g12)
        ((d_L : ℂ) * rawWickSq2 0 0 g13) ((d_L : ℂ) * rawWickSq2 0 0 g23)
        ((d_L : ℂ) * rawWickSq3 0 0 0 g01 g12 g02) ((d_L : ℂ) * rawWickSq3 0 0 0 g01 g13 g03)
        ((d_L : ℂ) * rawWickSq3 0 0 0 g02 g23 g03) ((d_L : ℂ) * rawWickSq3 0 0 0 g12 g23 g13)
        ((d_L : ℂ) * rawWickSq4 0 0 0 0 g01 g02 g03 g12 g13 g23 +
          (d_L : ℂ) * ((d_L : ℂ) - 1) *
            (rawWickSq2 0 0 g01 * rawWickSq2 0 0 g23 +
             rawWickSq2 0 0 g02 * rawWickSq2 0 0 g13 +
             rawWickSq2 0 0 g03 * rawWickSq2 0 0 g12)) =
      16 * (d_L : ℂ) * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)) ∧
    wickSquareAdjCount + wickSquareCrossCount = 48 ∧
    ((wickSquare48TotalBudget : ℝ) * (d_L : ℝ)) / (16 * Real.pi ^ 8 * r ^ 16) =
      ymFreeUrsell4 d_L x_sq ∧
    g_eff ^ 4 * ymFreeUrsell4 d_L x_sq =
      shortDistanceSquareVertexRatio d_L *
        (g_eff ^ 2 * ymFreeTwoPoint d_L (x_sq 0 - x_sq 1)) ^ 2 ∧
    0 < g_eff ^ 4 * ymFreeUrsell4 d_L x_sq := by
  intro d_L x_sq
  have hd3 : 3 ≤ d_L := three_le_finrank_lieTangent L
  have hd_pos : 0 < d_L := by omega
  have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr
  have hrat := (ym_square_holonomies_and_ratio hd_pos hr hg).2.2
  have hns01 : TraceAmplitude.normSq (x_sq 0 - x_sq 1) = r ^ 2 :=
    (squareConfig4D_normSq r).1
  have hS2 : ymFreeTwoPoint d_L (x_sq 0 - x_sq 1) =
      48 * (d_L : ℝ) / (Real.pi ^ 4 * r ^ 8) := by
    rw [ymFreeTwoPoint_eq d_L (by rw [hns01]; exact pow_ne_zero 2 hr.ne'), hns01]
    ring
  have hS2_pos : 0 < ymFreeTwoPoint d_L (x_sq 0 - x_sq 1) := by
    rw [hS2]
    have hdR : (0 : ℝ) < (d_L : ℝ) := Nat.cast_pos.mpr hd_pos
    positivity
  have hden_ne : (g_eff ^ 2 * ymFreeTwoPoint d_L (x_sq 0 - x_sq 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hg) hS2_pos.ne')
  have hU4_eq : g_eff ^ 4 * ymFreeUrsell4 d_L x_sq =
      shortDistanceSquareVertexRatio d_L *
        (g_eff ^ 2 * ymFreeTwoPoint d_L (x_sq 0 - x_sq 1)) ^ 2 :=
    (div_eq_iff hden_ne).mp hrat
  have hpos_sig : 0 < g_eff ^ 4 * ymFreeUrsell4 d_L x_sq := by
    rw [hU4_eq]
    have hrat_pos : 0 < shortDistanceSquareVertexRatio d_L := hpu1.2.2.2.2.2.2.2
    have hsq_pos : 0 < (g_eff ^ 2 * ymFreeTwoPoint d_L (x_sq 0 - x_sq 1)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero 2 hg) hS2_pos.ne')
    exact mul_pos hrat_pos hsq_pos
  exact ⟨hd3,
    fun g01 g02 g03 g12 g13 g23 ↦
      gff_multiComponent_wickSquare_ursell4 (d_L : ℂ) g01 g02 g03 g12 g13 g23,
    hpu1.1, hpu1.2.2.2.2.2.1, hU4_eq, hpos_sig⟩

end GaussianControlAndPlanarWickSignal

/-!
## Section 4: Smooth Planar-Square Test Quadruples and Quantitative Lattice Window Transfer

To pass from a pointwise short-distance lower bound on the four-site Wilson cumulant to a lower bound
on the smeared continuum-ready functional `‖ursellCumulant4 (rescaledCubeFam ...) T₀‖ ≥ δ₄ > 0`, we:
1. Define the real four-point integral product `quadIntegralProd T = ∏_{i=0}^3 Re (∫ f_i)` and prove
   that for real-valued test functions it equals `∫_{(ℝ^4)^4} (T.subProd (.refl (Fin 4))).1`;
2. Construct `planarSquareBumpQuadruple4D r₀ ρ` (for any bump radius `0 < ρ ≤ r₀ / 8`) and its
   canonical specialization `planarSquareTestQuadruple4D r₀` (`ρ = r₀ / 8`), built from smooth
   compactly supported `cubeBump4D` wave packets around the four corners of `squareConfig4D r₀`,
   proving pairwise separation `δ = r₀ / 2`, outer ball bound `R = 3 * r₀`, real nonnegativity,
   and `0 < quadIntegralProd`;
3. Prove `ursellCumulant4_rescaledCubeFam_lower_bound_of_site_window` and
   `ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window`, transferring any positive
   cell-support lower bound `c_box > 0` (or `1/2`-relative planar-square box approximation) directly
   into `δ₄ ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖`.
-/

section PlanarSquareTestAndWindowTransfer

/-- Product `∏_{i=0}^3 Re (∫_{ℝ^4} f_i(v) d⁴v)` of the four one-point integrals of `T`. -/
def quadIntegralProd (T : SeparatedTestQuadruple4D) : ℝ :=
  ∏ i : Fin 4, (∫ v : Spacetime4, T.f i v).re

/-- For any `T : SeparatedTestQuadruple4D` with real-valued test functions (`Im f_i = 0`), the
    `(ℝ^4)^4` integral of `T.subProd (.refl (Fin 4))` equals `((quadIntegralProd T : ℝ) : ℂ)`. -/
theorem integral_subProd_refl_eq_quadIntegralProd (T : SeparatedTestQuadruple4D)
    (hf_im : ∀ (i : Fin 4) (v : Spacetime4), (T.f i v).im = 0) :
    (∫ x : SpacetimeN 4, (T.subProd (Function.Embedding.refl (Fin 4))).1 x) =
      ((quadIntegralProd T : ℝ) : ℂ) := by
  have hprod : (∫ x : SpacetimeN 4, (T.subProd (Function.Embedding.refl (Fin 4))).1 x) =
      ∏ i : Fin 4, ∫ v : Spacetime4, T.f i v := by
    have h := integral_fintype_prod_volume_eq_prod (ι := Fin 4) (E := fun _ ↦ Spacetime4)
      (𝕜 := ℂ) (fun k : Fin 4 ↦ (T.f k : Spacetime4 → ℂ))
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact schwartzProdOfCpt_apply 4 T.R (fun k ↦ T.f k) T.hR (fun k v hv ↦ T.hf_bdd k v hv) x
  rw [hprod]
  unfold quadIntegralProd
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfi_eq : (fun v : Spacetime4 ↦ T.f i v) = fun v ↦ (((T.f i v).re : ℝ) : ℂ) :=
    funext fun v ↦ Complex.ext rfl (hf_im i v)
  have hint_re : Integrable (fun v : Spacetime4 ↦ (T.f i v).re) volume :=
    Complex.reCLM.integrable_comp ((T.f i).integrable (μ := volume))
  have h1 : (∫ v : Spacetime4, T.f i v) = ((∫ v : Spacetime4, (T.f i v).re : ℝ) : ℂ) := by
    conv_lhs => rw [hfi_eq]
    exact Complex.ofRealCLM.integral_comp_comm hint_re
  rw [h1, Complex.ofReal_re]

private lemma squareConfig4D_coord_abs_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (k μ : Fin 4) :
    |squareConfig4D r₀ k μ| ≤ r₀ := by
  fin_cases k <;> fin_cases μ <;> simp [squareConfig4D, hr₀, abs_of_nonneg hr₀]

private lemma squareConfig4D_sep_coord {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {i j : Fin 4} (hij : i ≠ j) :
    ∃ μ : Fin 4, |squareConfig4D r₀ i μ - squareConfig4D r₀ j μ| = r₀ := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨1, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact (hij rfl).elim
  · exact ⟨1, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨1, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact (hij rfl).elim
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨1, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact ⟨0, by simp [squareConfig4D, abs_of_nonneg hr₀]⟩
  · exact (hij rfl).elim

/-- **Variable-Radius Planar-Square Smooth Test Quadruple (`planarSquareBumpQuadruple4D`):**
    Four smooth `cubeBump4D ρ` wave packets (`0 < ρ ≤ r₀ / 8`) centered at the corners of
    `squareConfig4D r₀` (`r₀ > 0`), with pairwise separation `δ = r₀ / 2` and ball bound `R = 3 * r₀`. -/
def planarSquareBumpQuadruple4D (r₀ ρ : ℝ) (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hρ_le : ρ ≤ r₀ / 8) : SeparatedTestQuadruple4D where
  δ := r₀ / 2
  R := 3 * r₀
  hδ := half_pos hr₀
  hR := by positivity
  f := fun k ↦ cubeBump4D ρ hρ (squareConfig4D r₀ k)
  hf_bdd := by
    intro k v hv
    have hc : ∀ μ : Fin 4, |v μ - squareConfig4D r₀ k μ| < ρ :=
      cubeBump4DRaw_coord_lt_of_ne_zero hρ hv
    have hv_coord : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (9 * r₀ / 8) ^ 2 := fun μ ↦ by
      have h1 := (hc μ).le
      have h2 := squareConfig4D_coord_abs_le hr₀.le k μ
      have habs : |v μ| ≤ 9 * r₀ / 8 := by
        calc |v μ| = |(v μ - squareConfig4D r₀ k μ) + squareConfig4D r₀ k μ| := by ring_nf
          _ ≤ |v μ - squareConfig4D r₀ k μ| + |squareConfig4D r₀ k μ| := abs_add_le _ _
          _ ≤ r₀ / 8 + r₀ := add_le_add (h1.trans hρ_le) h2
          _ = 9 * r₀ / 8 := by ring
      exact sq_le_sq.mpr (by rwa [abs_of_pos (by positivity : 0 < 9 * r₀ / 8)])
    rw [euclidNormSq4_eq]
    have s0 := hv_coord 0
    have s1 := hv_coord 1
    have s2 := hv_coord 2
    have s3 := hv_coord 3
    nlinarith
  hf_sep := by
    intro i j hij u v hu hv
    obtain ⟨μ, hμ_eq⟩ := squareConfig4D_sep_coord hr₀.le hij
    have hu_μ : |u μ - squareConfig4D r₀ i μ| < ρ :=
      cubeBump4DRaw_coord_lt_of_ne_zero hρ hu μ
    have hv_μ : |v μ - squareConfig4D r₀ j μ| < ρ :=
      cubeBump4DRaw_coord_lt_of_ne_zero hρ hv μ
    have hgap : r₀ / 2 ≤ |u μ - v μ| := by
      have htri : |squareConfig4D r₀ i μ - squareConfig4D r₀ j μ| ≤
          |u μ - v μ| + |u μ - squareConfig4D r₀ i μ| + |v μ - squareConfig4D r₀ j μ| := by
        calc |squareConfig4D r₀ i μ - squareConfig4D r₀ j μ|
            = |(u μ - v μ) - (u μ - squareConfig4D r₀ i μ) + (v μ - squareConfig4D r₀ j μ)| := by
              ring_nf
          _ ≤ |(u μ - v μ) - (u μ - squareConfig4D r₀ i μ)| + |v μ - squareConfig4D r₀ j μ| :=
              abs_add_le _ _
          _ ≤ |u μ - v μ| + |u μ - squareConfig4D r₀ i μ| + |v μ - squareConfig4D r₀ j μ| :=
              add_le_add (abs_sub _ _) le_rfl
      linarith
    have hsq_μ : (r₀ / 2) ^ 2 ≤ (u μ - v μ) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos (half_pos hr₀)])
    have hle_sum : (u μ - v μ) ^ 2 ≤ euclidNormSq4 (u - v) :=
      Finset.single_le_sum (fun ν _ ↦ sq_nonneg (u ν - v ν)) (Finset.mem_univ μ)
    exact hsq_μ.trans hle_sum

/-- **Canonical Planar-Square Smooth Test Quadruple (`planarSquareTestQuadruple4D`):**
    Concrete `SeparatedTestQuadruple4D` supported in sup-balls of radius `r₀ / 8` around the four
    vertices of `squareConfig4D r₀` (`r₀ > 0`), with pairwise separation `r₀ / 2` and strictly
    positive integral product. -/
def planarSquareTestQuadruple4D (r₀ : ℝ) (hr₀ : 0 < r₀) : SeparatedTestQuadruple4D :=
  planarSquareBumpQuadruple4D r₀ (r₀ / 8) hr₀ (by positivity) le_rfl

/-- Real nonnegativity, corner-ball localization (`|v_μ - c_{i,μ}| < ρ`, `euclidNormSq4 (v - c_i) ≤ 4 ρ^2`),
    and strict integral positivity (`0 < quadIntegralProd`) of `planarSquareBumpQuadruple4D`. -/
theorem planarSquareBumpQuadruple4D_props {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (hρ_le : ρ ≤ r₀ / 8) :
    let T₀ := planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le
    T₀.δ = r₀ / 2 ∧
    T₀.R = 3 * r₀ ∧
    (∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0) ∧
    (∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re) ∧
    (∀ (i : Fin 4) (v : Spacetime4), T₀.f i v ≠ 0 →
      (∀ μ : Fin 4, |v μ - squareConfig4D r₀ i μ| < ρ) ∧
      euclidNormSq4 (v - squareConfig4D r₀ i) ≤ 4 * ρ ^ 2) ∧
    (∀ i : Fin 4, 0 < (∫ v : Spacetime4, T₀.f i v).re) ∧
    0 < quadIntegralProd T₀ := by
  intro T₀
  have him : ∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0 :=
    fun i v ↦ cubeBump4D_im_eq_zero ρ hρ (squareConfig4D r₀ i) v
  have hnn : ∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re :=
    fun i v ↦ cubeBump4D_re_nonneg ρ hρ (squareConfig4D r₀ i) v
  have hloc : ∀ (i : Fin 4) (v : Spacetime4), T₀.f i v ≠ 0 →
      (∀ μ : Fin 4, |v μ - squareConfig4D r₀ i μ| < ρ) ∧
      euclidNormSq4 (v - squareConfig4D r₀ i) ≤ 4 * ρ ^ 2 := by
    intro i v hv
    have hc : ∀ μ : Fin 4, |v μ - squareConfig4D r₀ i μ| < ρ :=
      cubeBump4DRaw_coord_lt_of_ne_zero hρ hv
    refine ⟨hc, ?_⟩
    rw [euclidNormSq4_eq]
    simp only [Pi.sub_apply]
    have s0 : (v 0 - squareConfig4D r₀ i 0) ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hρ]; exact (hc 0).le)
    have s1 : (v 1 - squareConfig4D r₀ i 1) ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hρ]; exact (hc 1).le)
    have s2 : (v 2 - squareConfig4D r₀ i 2) ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hρ]; exact (hc 2).le)
    have s3 : (v 3 - squareConfig4D r₀ i 3) ^ 2 ≤ ρ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hρ]; exact (hc 3).le)
    linarith
  have hint_pos : ∀ i : Fin 4, 0 < (∫ v : Spacetime4, T₀.f i v).re := by
    intro i
    have hre_comm := (Complex.reCLM.integral_comp_comm ((T₀.f i).integrable (μ := volume))).symm
    dsimp only [Complex.reCLM_apply] at hre_comm
    rw [hre_comm]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
      (x := squareConfig4D r₀ i)
      (Complex.continuous_re.comp (T₀.f i).continuous)
      (Complex.reCLM.integrable_comp ((T₀.f i).integrable (μ := volume)))
      (fun v ↦ hnn i v)
      (cubeBump4D_re_center_pos ρ hρ (squareConfig4D r₀ i)).ne'
  refine ⟨rfl, rfl, him, hnn, hloc, hint_pos, ?_⟩
  unfold quadIntegralProd
  exact Finset.prod_pos fun i _ ↦ hint_pos i

/-- Specialization of `planarSquareBumpQuadruple4D_props` to `planarSquareTestQuadruple4D r₀ hr₀`. -/
theorem planarSquareTestQuadruple4D_props {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let T₀ := planarSquareTestQuadruple4D r₀ hr₀
    T₀.δ = r₀ / 2 ∧
    T₀.R = 3 * r₀ ∧
    (∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0) ∧
    (∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re) ∧
    (∀ (i : Fin 4) (v : Spacetime4), T₀.f i v ≠ 0 →
      (∀ μ : Fin 4, |v μ - squareConfig4D r₀ i μ| < r₀ / 8) ∧
      euclidNormSq4 (v - squareConfig4D r₀ i) ≤ r₀ ^ 2 / 16) ∧
    (∀ i : Fin 4, 0 < (∫ v : Spacetime4, T₀.f i v).re) ∧
    0 < quadIntegralProd T₀ := by
  intro T₀
  have hp := planarSquareBumpQuadruple4D_props hr₀ (by positivity : 0 < r₀ / 8) le_rfl
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun i v hv ↦ ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  obtain ⟨hc, hsq⟩ := hp.2.2.2.2.1 i v hv
  exact ⟨hc, hsq.trans_eq (by ring)⟩

section WindowTransfer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Parametric quantitative lattice window transfer for `latS s β N a (aff Z (fieldMean s β N φ) φ)`
    with any continuous Wilson plaquette character `s : G → ℝ` (including both `L.carrier.wilsonPlaq`
    and `F.wilsonPlaq` for any `F : FaithfulGaugeCarrier G d`) and any continuous shift-covariant
    site observable `φ`. -/
theorem ursellCumulant4_latS_centred_aff_lower_bound_of_site_window
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a Z : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ x : Site4D N, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (T₀ : SeparatedTestQuadruple4D)
    (hf_im : ∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0)
    (hf_nn : ∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re)
    (hI_pos : 0 < quadIntegralProd T₀)
    {c_box : ℝ} (hc_box : 0 < c_box)
    (hwin : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
      c_box ≤ Z ^ 4 *
        connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i))) :
    0 < c_box * quadIntegralProd T₀ ∧
    c_box * quadIntegralProd T₀ ≤
      (ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T₀).re ∧
    c_box * quadIntegralProd T₀ ≤
      ‖ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T₀‖ := by
  let F₄ := (T₀.subProd (Function.Embedding.refl (Fin 4))).1
  let W : SpacetimeN 4 → ℝ := fun x ↦ ∏ i : Fin 4, (T₀.f i (x i)).re
  let K : SpacetimeN 4 → ℝ := fun x ↦
    Z ^ 4 * connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i))
  have hF₄_eq : ∀ x : SpacetimeN 4, F₄ x = ((W x : ℝ) : ℂ) := by
    intro x
    change (∏ i : Fin 4, T₀.f i (x i)) = (((∏ i : Fin 4, (T₀.f i (x i)).re) : ℝ) : ℂ)
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Complex.ext rfl (hf_im i (x i))
  have hW_nn : ∀ x : SpacetimeN 4, 0 ≤ W x :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i (x i)
  have hW_int : Integrable W volume := by
    refine (Complex.reCLM.integrable_comp (F₄.integrable (μ := volume))).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change (F₄ x).re = W x
    rw [hF₄_eq x, Complex.ofReal_re]
  have hW_int_val : (∫ x : SpacetimeN 4, W x) = quadIntegralProd T₀ := by
    have hc := integral_subProd_refl_eq_quadIntegralProd T₀ hf_im
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    have hcomm := (Complex.reCLM.integral_comp_comm (F₄.integrable (μ := volume))).symm
    dsimp only [Complex.reCLM_apply] at hcomm
    change (∫ x : SpacetimeN 4, W x) = (∫ x : SpacetimeN 4, F₄ x).re
    rw [hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hF₄_eq x, Complex.ofReal_re]
  obtain ⟨hm_c, B_c, hb_c⟩ := measurable_and_bdd_connSiteCumulant4_cell s β N a φ
  have hK_meas : Measurable K := measurable_const.mul hm_c
  have hWK_int : Integrable (fun x : SpacetimeN 4 ↦ W x * K x) volume := by
    have hc_int := integrable_schwartz4_mul_bounded F₄ K hK_meas
      (B := |Z ^ 4| * B_c) (fun x ↦ by
        dsimp [K]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb_c x) (abs_nonneg _))
    refine (Complex.reCLM.integrable_comp hc_int).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (F₄ x * ((K x : ℝ) : ℂ)).re = W x * K x
    rw [hF₄_eq x, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hurs_eq : ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T₀ =
      ((∫ x : SpacetimeN 4, W x * K x : ℝ) : ℂ) := by
    rw [ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs β N a Z φ hcont hcov T₀,
      ← integral_const_mul]
    have hpt : (fun x : SpacetimeN 4 ↦
        (Z : ℂ) ^ 4 * (F₄ x *
          (connSiteCumulant4 G s β N φ (fun i ↦ idxSite N (cellIdx a 4 x i)) : ℂ))) =
        fun x ↦ ((W x * K x : ℝ) : ℂ) := by
      funext x
      rw [hF₄_eq x]
      dsimp only [K]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrFun hpt x)]
    exact Complex.ofRealCLM.integral_comp_comm hWK_int
  have hpt_ge : ∀ x : SpacetimeN 4, c_box * W x ≤ W x * K x := by
    intro x
    by_cases hWx : W x = 0
    · rw [hWx, mul_zero, zero_mul]
    · have hall : ∀ i : Fin 4, T₀.f i (x i) ≠ 0 := by
        intro i hi
        apply hWx
        dsimp [W]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Complex.zero_re])
      rw [mul_comm c_box]
      exact mul_le_mul_of_nonneg_left (hwin x hall) (hW_nn x)
  have hint_ge : c_box * quadIntegralProd T₀ ≤ ∫ x : SpacetimeN 4, W x * K x := by
    rw [← hW_int_val, ← integral_const_mul]
    exact integral_mono (hW_int.const_mul c_box) hWK_int hpt_ge
  have hre_ge : c_box * quadIntegralProd T₀ ≤
      (ursellCumulant4 (latS s β N a (aff Z (fieldMean s β N φ) φ)) T₀).re := by
    rw [hurs_eq, Complex.ofReal_re]
    exact hint_ge
  exact ⟨mul_pos hc_box hI_pos, hre_ge,
    hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))⟩

/-- **Quantitative Lattice Window Transfer Theorem (`ursellCumulant4_rescaledCubeFam_lower_bound_of_site_window`):**
    Let `T₀ : SeparatedTestQuadruple4D` have real nonnegative test functions (`Im f_i = 0`, `Re f_i ≥ 0`)
    and strictly positive integral product `0 < quadIntegralProd T₀`. Whenever the rescaled four-site
    connected Wilson cumulant satisfies `(Z_lat m)^4 * connSiteCumulant4 ... ≥ c_box` (`0 < c_box`) on
    the support of `T₀`, the smeared lattice fourth Ursell cumulant satisfies:
    1. `0 < c_box * quadIntegralProd T₀`,
    2. `c_box * quadIntegralProd T₀ ≤ (ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀).re`,
    3. `c_box * quadIntegralProd T₀ ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖`. -/
theorem ursellCumulant4_rescaledCubeFam_lower_bound_of_site_window
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    (m : ℕ) (T₀ : SeparatedTestQuadruple4D)
    (hf_im : ∀ (i : Fin 4) (v : Spacetime4), (T₀.f i v).im = 0)
    (hf_nn : ∀ (i : Fin 4) (v : Spacetime4), 0 ≤ (T₀.f i v).re)
    (hI_pos : 0 < quadIntegralProd T₀)
    {c_box : ℝ} (hc_box : 0 < c_box)
    (hwin : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
      c_box ≤ (Z_lat m) ^ 4 *
        connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField L.carrier.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i))) :
    0 < c_box * quadIntegralProd T₀ ∧
    c_box * quadIntegralProd T₀ ≤
      (ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀).re ∧
    c_box * quadIntegralProd T₀ ≤
      ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖ :=
  ursellCumulant4_latS_centred_aff_lower_bound_of_site_window L.carrier.continuous_wilsonPlaq
    (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField L.carrier.wilsonPlaq)
    (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y)
    (fun y v U ↦ plaqCubeCellField_shift L.carrier.wilsonPlaq y v U)
    T₀ hf_im hf_nn hI_pos hc_box hwin

/-- Parametric planar-square box window transfer for any continuous Wilson plaquette character
    `s : G → ℝ` (applicable both to `L.carrier.wilsonPlaq` and to `F.wilsonPlaq` for any
    `F : FaithfulGaugeCarrier G d`). -/
theorem ursellCumulant4_latS_plaqCube_lower_bound_of_planar_ope_window
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hρ_le : ρ ≤ r₀ / 8)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G s (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField s)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (Z_lat m) (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s))) T₀‖ := by
  intro T₀ δ4
  have hprops := planarSquareBumpQuadruple4D_props hr₀ hρ hρ_le
  have hI_pos : 0 < quadIntegralProd T₀ := hprops.2.2.2.2.2.2
  have hd_pos : 0 < lieDimOf G L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hpu1 := planar_square_48_wick_budget_reconciles_ymFreeUrsell4 hd_pos hr₀
  have hU4_pos : 0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) := by
    rw [← hpu1.2.2.2.2.2.1]
    have hdR : (0 : ℝ) < (lieDimOf G L : ℝ) := Nat.cast_pos.mpr hd_pos
    have hbud : (0 : ℝ) < (wickSquare48TotalBudget : ℝ) := by
      rw [hpu1.2.2.2.1]
      norm_num
    positivity
  let c_box : ℝ := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * g_floor ^ 4
  have hc_pos : 0 < c_box := by
    dsimp [c_box]
    positivity
  have hδ4_eq : δ4 = c_box * quadIntegralProd T₀ := rfl
  refine ⟨by rw [hδ4_eq]; exact mul_pos hc_pos hI_pos, ?_⟩
  filter_upwards [h_ope] with m ⟨hg_m, hwin_m⟩
  have hg4_ge : g_floor ^ 4 ≤ (g_eff m) ^ 4 := by
    have h1 : g_floor ^ 4 ≤ |g_eff m| ^ 4 := pow_le_pow_left₀ hg_floor.le hg_m 4
    have h2 : |g_eff m| ^ 4 = (g_eff m) ^ 4 := by
      calc |g_eff m| ^ 4 = (|g_eff m| ^ 2) ^ 2 := by ring
        _ = ((g_eff m) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (g_eff m) ^ 4 := by ring
    rwa [h2] at h1
  have hsite : ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
      c_box ≤ (Z_lat m) ^ 4 *
        connSiteCumulant4 G s (β_lat m) (cube4 (N_lat m))
          (plaqCubeCellField s)
          (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) := by
    intro x hx
    have habs := (abs_le.mp (hwin_m x hx)).1
    have hhalf_ge : c_box ≤ (1 / 2 : ℝ) *
        (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
      dsimp [c_box]
      nlinarith
    linarith
  exact (ursellCumulant4_latS_centred_aff_lower_bound_of_site_window hs
    (β_lat m) (cube4 (N_lat m)) (a_lat m) (Z_lat m) (plaqCubeCellField s)
    (fun y ↦ continuous_plaqCubeCellField hs y)
    (fun y v U ↦ plaqCubeCellField_shift s y v U)
    T₀ hprops.2.2.1 hprops.2.2.2.1 hI_pos hc_pos hsite).2.2

/-- **Planar-Square Perturbative Box Window Transfer (`ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window`):**
    For any compact connected simple Lie group `(G, L)`, planar-square scale `r₀ > 0`, bump radius
    `0 < ρ ≤ r₀ / 8`, and coupling floor `0 < g_floor`: whenever eventually in `m`, `g_floor ≤ |g_eff m|`
    and on the support of `T₀ = planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le` the rescaled four-site
    Wilson cumulant lies within `1/2` of the leading 48-Wick box amplitude
    `ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m)^4`, there holds `0 < δ₄` and
    `∀ᶠ m in atTop, δ₄ ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖`
    directly in the `hUrsell4_lb` format of `groundedYangMills4D_of_rescaledSchedule`. -/
theorem ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hρ_le : ρ ≤ r₀ / 8)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := planarSquareBumpQuadruple4D r₀ ρ hr₀ hρ hρ_le
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖ :=
  ursellCumulant4_latS_plaqCube_lower_bound_of_planar_ope_window L L.carrier.continuous_wilsonPlaq
    N_lat a_lat β_lat Z_lat hr₀ hρ hρ_le hg_floor g_eff h_ope

/-- Direct specialization of `ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window` to
    the canonical test quadruple `planarSquareTestQuadruple4D r₀ hr₀`. -/
theorem ursellCumulant4_rescaledCubeFam_lower_bound_planarSquareTestQuadruple4D
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat Z_lat : ℕ → ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (h_ope : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (planarSquareTestQuadruple4D r₀ hr₀).f i (x i) ≠ 0) →
        |(Z_lat m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := planarSquareTestQuadruple4D r₀ hr₀
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat m) T₀‖ :=
  ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window L N_lat a_lat β_lat Z_lat
    hr₀ (by positivity : 0 < r₀ / 8) le_rfl hg_floor g_eff h_ope

end WindowTransfer

end PlanarSquareTestAndWindowTransfer

end

end Aperanton.LatticePlanarSquareCumulant4D

#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_eq_of_one_eq_zero
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ymExpect4D_rescaledCubeField_eq_zero
#print axioms Aperanton.LatticePlanarSquareCumulant4D.rescaledCubeFam_one_eq_zero
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_eq_four_sub_pairs
#print axioms Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4_shift
#print axioms Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4_aff
#print axioms Aperanton.LatticePlanarSquareCumulant4D.latticeSchwinger_subProd_pair_mul
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_eq_integral_connSiteCumulant4
#print axioms Aperanton.LatticePlanarSquareCumulant4D.connSiteCumulant4_eq_zero_of_wick
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_eq_zero_of_site_wick
#print axioms Aperanton.LatticePlanarSquareCumulant4D.composite_gluon_48_wick_vs_scalar_gaussian_control
#print axioms Aperanton.LatticePlanarSquareCumulant4D.planarSquareBumpQuadruple4D_props
#print axioms Aperanton.LatticePlanarSquareCumulant4D.planarSquareTestQuadruple4D_props
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_latS_centred_aff_lower_bound_of_site_window
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_lower_bound_of_site_window
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_latS_plaqCube_lower_bound_of_planar_ope_window
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_lower_bound_of_planar_ope_window
#print axioms Aperanton.LatticePlanarSquareCumulant4D.ursellCumulant4_rescaledCubeFam_lower_bound_planarSquareTestQuadruple4D
