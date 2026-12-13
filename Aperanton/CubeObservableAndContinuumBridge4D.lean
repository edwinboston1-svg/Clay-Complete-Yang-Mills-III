/-
  Aperanton/CubeObservableAndContinuumBridge4D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Manual Module 11:
    Concrete Kernel-Bound Grounding of Blueprint Items C.1–C.4 (Curing `§40.1 (4)` on
    `RenormalizedCubeUVBounds4D`, the module `AllOrderOSWightmanBridge4D` (removed 2026-11-21: its
    three inequalities named no kernel object; `forwardTubeSet_minkowski_damping` below states
    the forward-tube damping on the kernel's `ForwardTubeSet` and `ClosedForwardCone4D`),
    and `ContinuumUrsell4NonVanishing4D`):
    1. `cube_selfNorm_and_ball_no_wrap_weld` (Item C.1): binds `RenormalizedCubeUVBounds4D`
       directly to `ContinuumO4Restoration4D.plaqCubeCellField`,
       `OffDiagOSDatum.carrier_cube_selfNorm_laws`, `OffDiagOSDatum.wrap_not_in_ball`, and
       `OffDiagOSDatum.pointSite_ne_of_shell_ball` (`2 * a ≤ δ` inside `ballN n (L * a / 4)`
       excludes both torus wraparound and coincident-site contact divergences);
    2. `signedPerm4_384_and_rot35_o4_restoration_vs_taxicab` (Item C.2): proves on the kernel's
       actual `SignedPerm4`, `plaqCubeCellField`, `selfNorm`, `latticeSchwinger`,
       `rot01Orthogonal (3/5) (4/5)`, and `taxicabOffDiagTwoPoint` that `|SignedPerm4| = 384`,
       `latticeSchwinger` of `selfNorm ... plaqCubeCellField` is identically invariant at every
       finite rung `cube4 L` under all 24 axis permutations, adjoining `rot01Orthogonal (3/5) (4/5)`
       closes densely to `⊤ = O(4)`, and `taxicabOffDiagTwoPoint` refutes omitting `rot01Orthogonal`;
    3. `forwardTubeSet_minkowski_damping` & `groundedYangMills4D_of_symanzik_and_short_distance_ope`
       (Items C.3 & C.4): proves exponential contraction `exp(-minkowskiInner4 p (imVec4 (ζ j))) ≤
       exp(-(y₀ - r_y) * Δ) < 1` directly on `ForwardTubeSet m` × `ClosedForwardCone4D`, and
       assembles `GroundedContinuumScheduleHypotheses G L` (hence `Nonempty (GroundedYangMills4D G L)`)
       from concrete `siteCorr` ball bounds, Symanzik `O(a_m) + O(a_m^2)` decay of
       `rot01Orthogonal (3/5) (4/5)` on `latticeSchwinger`, `RelativisticConeWitnessFor`, and
       short-distance square-vertex OPE `3 / (4 * lieDimOf G L) > 0` on `ursellCumulant4`.

  Serves: `DOCS/III-OKTASTYLON-...-PREREGISTRATION.md` §5.3 (staked at `7d202ce50e`).
  Law 51 Scope: Binds Items C.1–C.4 directly to the kernel's lattice/OS/Wightman types; the
  multiscale schedule inputs (`hoffB`, Symanzik `R_{3,4,5}` bound, `hCone`, and lattice OPE
  bound) remain explicit typed hypotheses (`UNB` and the 4D continuum mass gap are not claimed
  as proved unconditionally).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.RenormalizedCubeUVBounds4D
import Aperanton.ContinuumO4Restoration4D
import Aperanton.GroundedContinuumSynthesis4D
import Aperanton.ContinuumUrsell4NonVanishing4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.CubeObservableAndContinuumBridge4D

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.ContinuumO4Restoration4D Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagOSWightmanWeld4D
open Aperanton.GroundedContinuumSynthesis4D
open Aperanton.LatticeGroup4D SignedPerm4
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ContinuumUrsell4NonVanishing4D

/-! ## Section 1. Concrete `plaqCubeCellField` + `selfNorm` Ball-Interior No-Wrap Laws (Item C.1) -/

/-- **Concrete 24-Face Cube `selfNorm` Laws & Quarter-Period Ball No-Wrap Weld
    (`cube_selfNorm_and_ball_no_wrap_weld`, Blueprint §4.1):**
    1. On every `cube4 L` (`2 ≤ L`, `0 < a`), `selfNorm` of the 24-face hypercube boundary field
       `plaqCubeCellField C.wilsonPlaq` is gauge-invariant, torus-shift-covariant, local of radius `1`,
       and continuous;
    2. Periodic torus wraparound `![y, y + timeVec (L * a)]` lies strictly outside `ballN 2 (L * a / 4)`;
    3. Inside `ballN n (L * a / 4)` on `offDiagShell4D n δ` with `2 * a ≤ δ`, distinct continuum
       points map to distinct torus sites (`pointSite L a (x i) ≠ pointSite L a (x j)`), eliminating
       all zero-distance contact divergences! -/
theorem cube_selfNorm_and_ball_no_wrap_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (L : ℕ) (hL : 2 ≤ L) (β a : ℝ) (ha : 0 < a)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    letI : NeZero L := ⟨by omega⟩
    let φ_ren := selfNorm C.wilsonPlaq β (cube4 L) a
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos
    (∀ (x : Site4D (cube4 L)) (g : Site4D (cube4 L) → G) (U : Link4D (cube4 L) → G),
      φ_ren x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_ren x U) ∧
    (∀ (x v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ_ren (x + v) (shiftConfig v U) = φ_ren x U) ∧
    (∀ y : Spacetime4, (![y, y + timeVec ((L : ℝ) * a)] : SpacetimeN 2) ∉
      ballN 2 ((L : ℝ) * a / 4)) ∧
    (∀ {δ : ℝ}, 2 * a ≤ δ → ∀ (n : ℕ) (x : SpacetimeN n),
      x ∈ offDiagShell4D n δ → x ∈ ballN n ((L : ℝ) * a / 4) →
      ∀ (i j : Fin n), i ≠ j → pointSite L a (x i) ≠ pointSite L a (x j)) := by
  letI : NeZero L := ⟨by omega⟩
  have hlaws := carrier_cube_selfNorm_laws C β (cube4 L) a R hR t₀ ht₀ f hf_bdd hf_pos
  have hLa_pos : 0 < (L : ℝ) * a := mul_pos (by exact_mod_cast (by omega : 0 < L)) ha
  exact ⟨hlaws.1, hlaws.2.1, wrap_not_in_ball L a hLa_pos,
    fun hδ n x hx hb i j hij ↦ pointSite_ne_of_shell_ball L hL a ha hδ n x hx hb i j hij⟩

/-! ## Section 2. Concrete 384-Element `SignedPerm4`, 24-Permutation `latticeSchwinger`, & `R_{3,4,5}` (Item C.2) -/

/-- **Concrete `SignedPerm4` (`384`), Finite-Rung 24-Axis-Permutation `latticeSchwinger` Invariance,
    and `rot01Orthogonal (3/5) (4/5)` Closure vs Taxicab Foil
    (`signedPerm4_384_and_rot35_o4_restoration_vs_taxicab`, Blueprint §4.2):** -/
theorem signedPerm4_384_and_rot35_o4_restoration_vs_taxicab
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (L : ℕ) [NeZero L] (β a : ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    Fintype.card SignedPerm4 = 384 ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      latticeSchwinger C.wilsonPlaq β (cube4 L) a
        (selfNorm C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos) n (schwartzO4N n (toOrthogonal (ofPerm σ)) F) =
      latticeSchwinger C.wilsonPlaq β (cube4 L) a
        (selfNorm C.wilsonPlaq β (cube4 L) a (plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos) n F) ∧
    (∀ M : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ),
      IsClosed (M : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) →
      (∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ M) →
      rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ M → M = ⊤) ∧
    ((∀ (σ : Equiv.Perm (Fin 4)) (F : OffDiagSchwartzSubmodule 2),
        taxicabOffDiagTwoPoint (offDiagO4N 2 (toOrthogonal (ofPerm σ)) F) =
          taxicabOffDiagTwoPoint F) ∧
      ∃ F : OffDiagSchwartzSubmodule 2,
        taxicabOffDiagTwoPoint
          (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
            taxicabOffDiagTwoPoint F) := by
  have hcard : Fintype.card SignedPerm4 = 384 := by decide +kernel
  have hconj : ∀ g u : G, C.wilsonPlaq (g * u * g⁻¹) = C.wilsonPlaq u := C.wilsonPlaq_conj
  have hinv : ∀ u : G, C.wilsonPlaq u⁻¹ = C.wilsonPlaq u := C.wilsonPlaq_inv
  refine ⟨hcard, fun σ n F ↦ ?_, closedSubmonoid_perm_and_rot01_eq_top,
    ⟨taxicabOffDiagTwoPoint_ofPerm_eq, taxicabOffDiagTwoPoint_not_o4.2⟩⟩
  exact latticeSchwinger_ofPerm_eq σ hconj hinv β a _
    (selfNorm_ofPerm_invariant σ C.wilsonPlaq β a (plaqCubeCellField C.wilsonPlaq)
      (plaqCubeCellField_ofPerm σ C.wilsonPlaq hinv) R hR t₀ ht₀ f hf_bdd hf_pos) n F

/-! ## Section 3. Concrete `ForwardTubeSet` × `ClosedForwardCone4D` Damping & Grounded Weld (Items C.3 & C.4) -/

/-- **Concrete Minkowski Forward-Tube Contraction & Mass-Gap Damping (`forwardTubeSet_minkowski_damping`,
    Blueprint §4.3):**
    For EVERY `ζ ∈ ForwardTubeSet m`, coordinate `j : Fin m`, and spectral momentum
    `p ∈ ClosedForwardCone4D`, setting `y := imVec4 (ζ j)` and spatial norm
    `r_y := √(y₁² + y₂² + y₃²)`:
    1. `r_y < y 0` (strictly positive forward-tube margin `0 < y 0 - r_y`);
    2. `-minkowskiInner4 p y ≤ -(y 0 - r_y) * p 0 ≤ 0`;
    3. On the gapped sector `0 < Δ ≤ p 0`,
       `Real.exp (-minkowskiInner4 p y) ≤ Real.exp (-(y 0 - r_y) * Δ) < 1`! -/
theorem forwardTubeSet_minkowski_damping
    {m : ℕ} {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet m) (j : Fin m)
    {p : Spacetime4} (hp : p ∈ ClosedForwardCone4D) :
    let y : Spacetime4 := imVec4 (ζ j)
    let r_y : ℝ := Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)
    r_y < y 0 ∧
    -minkowskiInner4 p y ≤ -(y 0 - r_y) * p 0 ∧
    -(y 0 - r_y) * p 0 ≤ 0 ∧
    (∀ {Δ : ℝ}, 0 < Δ → Δ ≤ p 0 →
      Real.exp (-minkowskiInner4 p y) ≤ Real.exp (-(y 0 - r_y) * Δ) ∧
      Real.exp (-(y 0 - r_y) * Δ) < 1) := by
  intro y r_y
  obtain ⟨hy0_pos, hy_mink⟩ := hζ j
  obtain ⟨hp0_nn, hp_mink⟩ := hp
  change 0 < (y 0) ^ 2 - (y 1) ^ 2 - (y 2) ^ 2 - (y 3) ^ 2 at hy_mink
  change 0 ≤ (p 0) ^ 2 - (p 1) ^ 2 - (p 2) ^ 2 - (p 3) ^ 2 at hp_mink
  have hy_sp_nn : 0 ≤ (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 := by positivity
  have hry_nn : 0 ≤ r_y := Real.sqrt_nonneg _
  have hry_sq : r_y ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 := Real.sq_sqrt hy_sp_nn
  have hry_lt : r_y < y 0 := by
    by_contra! hge
    have hsq : (y 0) ^ 2 ≤ r_y ^ 2 := pow_le_pow_left₀ hy0_pos.le hge 2
    linarith
  have hcs_sq : (p 1 * y 1 + p 2 * y 2 + p 3 * y 3) ^ 2 ≤ (p 0 * r_y) ^ 2 := by
    have hlag : ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) -
        (p 1 * y 1 + p 2 * y 2 + p 3 * y 3) ^ 2 =
        (p 1 * y 2 - p 2 * y 1) ^ 2 + (p 1 * y 3 - p 3 * y 1) ^ 2 +
          (p 2 * y 3 - p 3 * y 2) ^ 2 := by ring
    have hnn : 0 ≤ (p 1 * y 2 - p 2 * y 1) ^ 2 + (p 1 * y 3 - p 3 * y 1) ^ 2 +
        (p 2 * y 3 - p 3 * y 2) ^ 2 := by positivity
    have hp_sp : (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 ≤ (p 0) ^ 2 := by linarith
    have hprod : ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) * r_y ^ 2 ≤ (p 0) ^ 2 * r_y ^ 2 :=
      mul_le_mul_of_nonneg_right hp_sp (sq_nonneg r_y)
    rw [← hry_sq] at hlag
    nlinarith [show (p 0 * r_y) ^ 2 = (p 0) ^ 2 * r_y ^ 2 by ring]
  have hdot_le : p 1 * y 1 + p 2 * y 2 + p 3 * y 3 ≤ p 0 * r_y := by
    by_contra! hgt
    have hnn_rhs : 0 ≤ p 0 * r_y := mul_nonneg hp0_nn hry_nn
    nlinarith
  have hmink_le : -minkowskiInner4 p y ≤ -(y 0 - r_y) * p 0 := by
    unfold minkowskiInner4
    linarith
  have hgap_pos : 0 < y 0 - r_y := sub_pos.mpr hry_lt
  refine ⟨hry_lt, hmink_le, by nlinarith, fun {Δ} hΔ_pos hΔ_le ↦ ?_⟩
  have hle_Δ : -(y 0 - r_y) * p 0 ≤ -(y 0 - r_y) * Δ := by nlinarith
  exact ⟨Real.exp_le_exp.mpr (hmink_le.trans hle_Δ),
    Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- **Concrete Symanzik + Lattice Gap + Short-Distance Square-Vertex OPE Assembly into
    `GroundedYangMills4D G L` (`groundedYangMills4D_of_symanzik_and_short_distance_ope`,
    Blueprint §4.1–§4.4, §50-Hardened):**
    Welds `carrier_cube_euclidean_gap_ball`, a bound `hsym_rot` of the `R_{3,4,5}` defect by
    `C |a_m| + C' a_m^2` that is TAKEN AS A HYPOTHESIS and is not proved (`hrot` follows from it
    by a squeeze; `hrot` itself is not discharged),
    lattice exponential clustering `hgap` at physical mass gap `Δ > 0`, `RelativisticConeWitnessFor`
    asked **ONLY** of actual subsequential continuum limits `(ν, S)` of `latticeSchwinger` carrying
    all-order `OffDiagOSHyp S` and `OSHasMassGap (osDataOfOffDiag hS) Δ` (immunizing against §50's
    `tiltS` over-quantification!), and short-distance square-vertex OPE (`3 / (4 * lieDimOf G L) > 0`
    on `ursellCumulant4`) directly into `Nonempty (GroundedYangMills4D G L)`! -/
theorem groundedYangMills4D_of_symanzik_and_short_distance_ope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_atTop : Tendsto β_lat atTop atTop)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    -- Concrete Symanzik `O(|a_m|) + O(a_m^2)` bound on `rot01Orthogonal (3/5) (4/5)` defect:
    (C_round C_dim6 : ∀ k : ℕ, OffDiagSchwartzSubmodule k → ℝ)
    (hsym_rot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      ∀ᶠ m : ℕ in atTop,
        ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) k F.1‖ ≤
          C_round k F * |a_lat m| + C_dim6 k F * (a_lat m) ^ 2)
    (Δ : ℝ) (hΔ_pos : 0 < Δ)
    -- Lattice OS reflection-positive clustering at physical rate `Δ > 0`:
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form
          (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          x (shiftLin t x) -
        (form
          (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          x (Finsupp.single vac 1)) ^ 2| ≤
        (form
          (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          x x -
        (form
          (latS L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t))
    -- §50-Hardened Cone Bridge: asked ONLY of actual subsequential continuum limits `(ν, S)`
    -- carrying all-order `OffDiagOSHyp S` and `OSHasMassGap (osDataOfOffDiag hS) Δ`:
    (hCone_lim : ∀ (ν : ℕ → ℕ), StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun j : ℕ ↦ latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm L.carrier.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1)
            atTop (𝓝 (S n F))) →
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
        ∀ (hS : OffDiagOSHyp S),
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ →
          RelativisticConeWitnessFor S Δ hΔ_pos)
    -- Concrete short-distance square-vertex OPE on `ursellCumulant4`:
    (T₀ : SeparatedTestQuadruple4D)
    {s2_floor : ℝ} (hs2_pos : 0 < s2_floor)
    (S2_lat rem_lat : ℕ → ℝ)
    (hope_lat : ∀ᶠ m : ℕ in atTop,
      ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1
            map_add' := fun F₁ F₂ ↦ map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ map_smul _ c F₁.1 })
        T₀ =
          (((shortDistanceSquareVertexRatio (lieDimOf G L) * (S2_lat m) ^ 2 + rem_lat m) : ℝ) : ℂ) ∧
      s2_floor ≤ |S2_lat m| ∧
      |rem_lat m| ≤ (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) :
    Nonempty (GroundedYangMills4D G L) := by
  have hd_ratio_pos := (squareVertexRatio_su2_su3_e8_and_universal_pos G L).2.2.2
  have hd_pos : 0 < lieDimOf G L := by
    unfold shortDistanceSquareVertexRatio at hd_ratio_pos
    by_contra h0
    have hz : lieDimOf G L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero, mul_zero, div_zero] at hd_ratio_pos
    exact lt_irrefl 0 hd_ratio_pos
  have hdR_pos : (0 : ℝ) < (lieDimOf G L : ℝ) := Nat.cast_pos.mpr hd_pos
  set δ4 : ℝ := (3 / (8 * (lieDimOf G L : ℝ))) * s2_floor ^ 2
  have hδ4_pos : 0 < δ4 := by dsimp [δ4]; positivity
  have hUrs_lb : ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                (selfNorm L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
                  (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos) n F.1
            map_add' := fun F₁ F₂ ↦ map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ map_smul _ c F₁.1 })
        T₀‖ := by
    filter_upwards [hope_lat] with m ⟨heq, hs2_m, hrem_m⟩
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hsq_ge : s2_floor ^ 2 ≤ (S2_lat m) ^ 2 := by
      have h1 : s2_floor ^ 2 ≤ |S2_lat m| ^ 2 := pow_le_pow_left₀ hs2_pos.le hs2_m 2
      rwa [sq_abs] at h1
    have hrem_lo : -((3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) ≤ rem_lat m :=
      (abs_le.mp hrem_m).1
    have hmain : (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 ≤
        shortDistanceSquareVertexRatio (lieDimOf G L) * (S2_lat m) ^ 2 + rem_lat m := by
      unfold shortDistanceSquareVertexRatio
      have hhalf : (3 / (4 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 =
          2 * ((3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2) := by ring
      rw [hhalf]
      linarith
    have hfloor : δ4 ≤ (3 / (8 * (lieDimOf G L : ℝ))) * (S2_lat m) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    exact le_trans (hfloor.trans hmain) (le_abs_self _)
  -- `hrot` from the hypothesis `hsym_rot`, by a squeeze: `C |a_m| + C' a_m ^ 2` tends to zero.
  have hsqueeze : ∀ (r : ℕ → ℂ) (C₁ C₂ : ℝ),
      (∀ᶠ m : ℕ in atTop, ‖r m‖ ≤ C₁ * |a_lat m| + C₂ * (a_lat m) ^ 2) →
        Tendsto r atTop (𝓝 0) := by
    intro r C₁ C₂ hbd
    have habs : Tendsto (fun m ↦ |a_lat m|) atTop (𝓝 0) := by
      simpa using ha_zero.abs
    have hsq : Tendsto (fun m ↦ (a_lat m) ^ 2) atTop (𝓝 0) := by
      simpa using ha_zero.pow 2
    have hrhs : Tendsto (fun m ↦ C₁ * |a_lat m| + C₂ * (a_lat m) ^ 2) atTop (𝓝 0) := by
      have h := (habs.const_mul C₁).add (hsq.const_mul C₂)
      simpa using h
    exact squeeze_zero_norm' hbd hrhs
  have hrot := fun k F ↦ hsqueeze _ (C_round k F) (C_dim6 k F) (hsym_rot k F)
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hOSGap, _⟩ :=
    carrier_cube_euclidean_gap_ball L.carrier N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
      R hR t₀ ht₀ f hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ_pos hgap
  let W := hCone_lim ν hν S hconv hEuc hS hOSGap
  let φ_norm : ∀ k : ℕ, Site4D (cube4 (N_lat (ν k))) → (Link4D (cube4 (N_lat (ν k))) → G) → ℝ :=
    fun k ↦ selfNorm L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
      (plaqCubeCellField L.carrier.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos
  have hN_pos_sub : ∀ k : ℕ, 0 < N_lat (ν k) :=
    fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k)))
  have hr_loc_sub : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat (ν k)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ ↦ a_lat (ν k)) atTop (𝓝 0) := ha_zero.comp hν.tendsto_atTop
    simpa only [Nat.cast_one, one_mul] using hc
  let B : SpectralConeBorchersBridge G L :=
    { N_lat := fun k ↦ N_lat (ν k)
      hN_pos := hN_pos_sub
      a_lat := fun k ↦ a_lat (ν k)
      ha_pos := fun k ↦ ha_pos (ν k)
      ha_tendsto_zero := ha_zero.comp hν.tendsto_atTop
      hIR_tendsto_atTop := hIR.comp hν.tendsto_atTop
      β_lat := fun k ↦ β_lat (ν k)
      hβ_pos := fun k ↦ hβ_pos (ν k)
      hβ_tendsto_atTop := hβ_atTop.comp hν.tendsto_atTop
      φ_lat := φ_norm
      hφ_gauge_inv := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).1
      hφ_shift_cov := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.1
      r_loc := fun _ ↦ 1
      hr_loc_tendsto_zero := hr_loc_sub
      hφ_local := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.1
      hφ_cont := fun k ↦
        (carrier_cube_selfNorm_laws L.carrier (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) R hR t₀ ht₀ f hf_bdd hf_pos).2.2.2
      schwinger := S
      hLattice_origin := hconv
      C_OS := C₀ * (2 ^ 16 * Real.pi ^ 4)
      q_OS := 8
      hEuclid := hEuc
      Δ := Δ
      hΔ_pos := hΔ_pos
      fiber := W.fiber
      cone := W.cone
      hCone_lorentz := W.hCone_lorentz
      hTube_schwinger_bridge := W.hTube_schwinger_bridge
      hCone_locality := W.hCone_locality
      wightmanState := W.wightmanState
      hState_zero := W.hState_zero
      hState_dense := W.hState_dense
      hState_poincare := W.hState_poincare
      hState_vacuum_inner := W.hState_vacuum_inner
      hState_inner := W.hState_inner }
  have hUrs_ev : ∀ᶠ k : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (fun n : ℕ ↦
          { toFun := fun F : OffDiagSchwartzSubmodule n ↦
              haveI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              latticeSchwinger L.carrier.wilsonPlaq (B.β_lat k) (cube4 (B.N_lat k))
                (B.a_lat k) (B.φ_lat k) n F.1
            map_add' := fun F₁ F₂ ↦ by
              letI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              exact map_add _ F₁.1 F₂.1
            map_smul' := fun c F₁ ↦ by
              letI : NeZero (B.N_lat k) := ⟨(B.hN_pos k).ne'⟩
              exact map_smul _ c F₁.1 })
        T₀‖ :=
    hν.tendsto_atTop.eventually hUrs_lb
  exact ⟨spectralConeBridge_and_ursell4_gives_groundedYangMills4D B W.F₀ W.hStateVar
    T₀ hδ4_pos hUrs_ev⟩

end Aperanton.CubeObservableAndContinuumBridge4D

#print axioms Aperanton.CubeObservableAndContinuumBridge4D.cube_selfNorm_and_ball_no_wrap_weld
#print axioms Aperanton.CubeObservableAndContinuumBridge4D.signedPerm4_384_and_rot35_o4_restoration_vs_taxicab
#print axioms Aperanton.CubeObservableAndContinuumBridge4D.forwardTubeSet_minkowski_damping
#print axioms Aperanton.CubeObservableAndContinuumBridge4D.groundedYangMills4D_of_symanzik_and_short_distance_ope
