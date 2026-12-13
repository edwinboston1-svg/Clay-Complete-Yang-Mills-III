/-
  Off-Diagonal Shell Bounds, Disjoint Torus Locality, Multi-Channel Multipole Cancellation,
  and Forward-Tube Growth Control in Four Dimensions
  (`Aperanton.RescaledOffDiagShellBound4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW SEPARATED QUANTUM MEASUREMENTS STAY FINITE AS THE GRID SHRINKS TO ZERO
  =====================================================================================================

  Suppose we build a four-dimensional spacetime grid of spacing `a_m > 0` inside a periodic box of side
  `M · a_m`, and at every grid site `y` we measure the centered 24-face curvature observable
    `Φ_m(y, U) = Z_m · (plaqCubeCellField(y, U) - E_β[plaqCubeCellField])`,
  rescaled by the canonical fourth-power wave-function factor
    `Z_m = canonicalCubeScale c_R a_lat m = c_R⁻¹ · a_m⁻⁴`.

  When `a_m → 0`, the prefactor `Z_m^k = c_R⁻ᵏ · a_m⁻⁴ᵏ` grows without bound at rate `a_m⁻⁴ᵏ`.
  If we evaluate `k` insertions at the **same** spacetime point (`x_i = x_j`), quantum fluctuations
  pile up inside a single microscopic cell and the correlation genuinely diverges like `|x_i - x_j|⁻⁴ᵏ`
  (as `|x_0 - x_1|⁻⁸` for `k = 2`). That short-distance divergence is physical: uncertainty in relativistic
  quantum mechanics makes concentrating finite curvature into zero volume cost infinite variance.

  Why, then, does `|E_β[Φ_m(x_1) ⋯ Φ_m(x_k)]|` remain uniformly bounded as `a_m → 0` whenever the `k`
  spacetime points lie in an **off-diagonal shell** `offDiagShell4D k δ` (`|x_i - x_j| ≥ δ > 0`) inside
  a macroscopic ball `ballN k R` well inside the periodic box? Five distinct mechanisms interlock:

  1. GEOMETRIC DISJOINTNESS AND ABSENCE OF PERIODIC WRAP-AROUND (`ROB1`, Section 1):
     Each local observable of lattice radius `r_loc` reads only bonds within `r_loc` grid steps in each
     coordinate direction (`SiteNear4D (cube4 M) r_loc`). Once the grid spacing `a` is fine enough that
     `2 * (2 * r_loc + 1) * a ≤ δ` and the box period `M · a` is wide enough that `2 * R + δ ≤ M · a`:
     - No two points in `ballN k R` can approach one another by wrapping around the periodic torus,
       because their integer cell displacements plus `2 * r_loc` remain strictly smaller than `M`;
     - Because Euclidean separation `|x_i - x_j| ≥ δ` forces at least one coordinate difference to be at
       least `δ / 2 ≥ (2 * r_loc + 1) * a`, the integer cells `cellIdx a k x i` and `cellIdx a k x j`
       differ by at least `2 * r_loc + 1` steps along that axis.
     Consequently, all `k` local `SiteNear4D` neighborhoods on `(ℤ/Mℤ)^4` are strictly pairwise disjoint!

  2. EXACT ZERO-POINT NORMALIZATION AND VACUUM-TADPOLE ANNIHILATION (`ROB2`, Section 2):
     At correlation order `k = 0`, the empty product is `1`, so both `siteCorr` and `latticeMixedSiteCorr`
     evaluate identically to `1` at every spacing and coupling. At order `k = 1`, torus translation
     invariance of the Haar-Wilson ensemble guarantees that subtracting `fieldMean` annihilates the
     one-point expectation at every site on `(ℤ/Mℤ)^4`. Thus both `rescaledCubeField` (for any
     `CompactNonAbelianGaugeCarrier`) and `faithfulRescaledCubeField` (for any `FaithfulGaugeCarrier`,
     including reducible chiral spinor sums `S_+ ⊕ S_-` on `Spin(4k)`), as well as any centered
     shift-covariant multi-channel observable, satisfy `k = 0 ↦ 1` and `k = 1 ↦ 0` identically.

  3. QUADRATIC FROBENIUS COERCIVITY, STAPLED PUSHFORWARD SPLIT, AND POLYMER CRUSHING (`ROB3`, Section 3):
     On configurations where a plaquette holonomy deviates from the identity by Frobenius norm `r_lf`,
     the matrix identity `2 * (d - Re Tr ρ(g)) = ‖ρ(g) - I‖_F^2` supplies exact quadratic action cost,
     giving exponential weak-coupling suppression `C_rate · β^(8 d_𝔤) · exp(-β r_lf^2 / 2)` on every
     even-sided 4-torus (`SimpleLieSharpRateAndE8Group4D`). Simultaneously, pushing a `k`-point product
     forward through `stapledBlockKer` (`ymExpect4D_stapled_tower_eq`) splits any expectation into a
     factorized coarse multipole product `∏_i E[Φ_i | V]` plus a connected fluctuation remainder.
     Along any dyadic spacing schedule `a_m = a_0 / 2^m`, Kotecký–Preiss polymers spanning distance `δ`
     pay `exp(-κ δ / a_m)` (`κ = kappaBanachUV > 13 / 20`), crushing `|Z_m|^k` to zero (`m → ∞`).

  4. PARAMETRIC MULTI-CHANNEL AND `RS3b` `hoffB` SHELL TRANSFER + FORWARD-TUBE BRIDGE (`ROB4`, Section 4):
     For any tuple of centered local observables rescaled by `c_i · a_m^(-D_i)` (in particular across
     `FullChannelIdx4D` with `D_i = fullChanDim4D (αs i)`), given a disjoint-cell multipole-plus-polymer
     bound (`hbnd`) in which localized clusters contribute `a_m^(D_i)` per disjoint insertion, `a_m^(-∑ D_i)`
     cancels identically while spanning tails decay to zero. Specializing to `D = 4` (`canonicalCubeScale`)
     transfers any disjoint-cell multipole-plus-polymer estimate (`hsplit`) on `k ≥ 2` to the full `RS3b`
     shell growth law `(2 * C_0)^k * (k!)^2 * (1 + δ^(-(4 * k + 3)))` for all `k : ℕ` across both
     `CompactNonAbelianGaugeCarrier` and `FaithfulGaugeCarrier`, and bridges any `(2 * C_0)` `OffDiagLimitLaws`
     continuum limit directly to holomorphic forward-tube Cauchy bounds via `OffDiagBumpCompare4D`.

  5. TWO-SIDED UNCENTERED AND COINCIDENT-POINT SINGULARITY CONTROLS (`ROB5`, Section 5):
     Omitting vacuum subtraction (`plaqSiteField` without `- fieldMean`) drives `k = 1` correlations to
     `+∞` like `a_m⁻⁴` at weak coupling (`plaqSiteField_deficit_le`), while letting separation `δ → 0⁺`
     drives both `δ⁻⁴` and the continuum free-gluon two-point kernel `48 d_𝔤 / (π⁴ δ⁸)` to `+∞`,
     certifying that both centering and positive off-diagonal separation `0 < δ` are indispensable.
-/
import Aperanton.GaugeInvCompositeOpRG4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.OffDiagBumpCompare4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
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

namespace Aperanton.RescaledOffDiagShellBound4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecCompactness4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap Aperanton.OffDiagGapMesh
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GaugeInvCompositeOpRG4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.LatticeGroup4D

noncomputable section

/-!
## Section 1 (`ROB1`): Disjoint Local Neighborhoods and Zero Periodic Wrap-Around on `offDiagShell4D ∩ ballN`

When `k` Euclidean points `x_0, …, x_{k-1} ∈ ℝ⁴` lie inside `ballN k R` (`|x_i| ≤ R`) and are pairwise
separated by Euclidean distance `≥ δ` (`x ∈ offDiagShell4D k δ`), mapping each `x_i` to its torus cell
`idxSite (cube4 M) (cellIdx a k x i)` preserves disjointness of radius-`r_loc` neighborhoods on `(ℤ/Mℤ)⁴`
as soon as `2 * (2 * (r_loc : ℝ) + 1) * a ≤ δ` and `2 * R + δ ≤ (M : ℝ) * a`. In four Euclidean dimensions,
`∑_{μ=0}^3 (x_i μ - x_j μ)^2 ≥ δ^2` guarantees `max_μ |x_i μ - x_j μ| ≥ δ / 2`, making the threshold
`2 * (2 * r_loc + 1) * a ≤ δ` sharp against the 4D hypercube diagonal `(1, 1, 1, 1) / 2`.
-/

section ShellNeighborhoodDisjointness

private lemma coord_abs_le_of_euclidNormSq4_le
    {v : Spacetime4} {R : ℝ} (hR : 0 ≤ R) (hv : euclidNormSq4 v ≤ R ^ 2) (μ : Fin 4) :
    |v μ| ≤ R := by
  have hsq : (v μ) ^ 2 ≤ R ^ 2 := by
    have h1 : (v μ) ^ 2 ≤ euclidNormSq4 v :=
      Finset.single_le_sum (f := fun ν : Fin 4 ↦ (v ν) ^ 2)
        (fun ν _ ↦ sq_nonneg (v ν)) (Finset.mem_univ μ)
    exact h1.trans hv
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hR] at habs

private lemma abs_floor_sub_floor_lt_div_add_one
    {u v a : ℝ} (ha : 0 < a) :
    |(⌊u / a⌋ : ℝ) - (⌊v / a⌋ : ℝ)| < |u - v| / a + 1 := by
  have hu1 : (⌊u / a⌋ : ℝ) ≤ u / a := Int.floor_le (u / a)
  have hu2 : u / a < (⌊u / a⌋ : ℝ) + 1 := Int.lt_floor_add_one (u / a)
  have hv1 : (⌊v / a⌋ : ℝ) ≤ v / a := Int.floor_le (v / a)
  have hv2 : v / a < (⌊v / a⌋ : ℝ) + 1 := Int.lt_floor_add_one (v / a)
  have hdiff : u / a - v / a = (u - v) / a := (sub_div u v a).symm
  have habs_div : |u / a - v / a| = |u - v| / a := by
    rw [hdiff, abs_div, abs_of_pos ha]
  have hbound := le_abs_self (u / a - v / a)
  have hbound_neg := neg_le_abs (u / a - v / a)
  rw [habs_div] at hbound hbound_neg
  rw [abs_lt]
  constructor <;> linarith

/-- **ROB1a (`siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D`):**
    For every configuration `x ∈ offDiagShell4D k δ ∩ ballN k R` (`0 < a`, `0 ≤ R`), once the grid
    spacing satisfies `2 * (2 * (r_loc : ℝ) + 1) * a ≤ δ` (in particular whenever
    `4 * ((r_loc : ℝ) + 1) * a ≤ δ`) and the periodic box satisfies `2 * R + δ ≤ (M : ℝ) * a`:
    1. **Zero periodic wrap-around:** for all `i, j : Fin k` and `μ : Fin 4`,
       `|cellIdx a k x i μ - cellIdx a k x j μ| + 2 * (r_loc : ℤ) < (M : ℤ)`;
    2. **Integer cell separation:** for all distinct `i ≠ j`, there exists an axis `μ : Fin 4` with
       `2 * (r_loc : ℤ) + 1 ≤ |cellIdx a k x i μ - cellIdx a k x j μ|`;
    3. **Pairwise `SiteNear4D` disjointness on `(ℤ/Mℤ)⁴`:** for all distinct `i ≠ j`, no site
       `z : Site4D (cube4 M)` lies simultaneously in `SiteNear4D (cube4 M) r_loc` around both
       `idxSite (cube4 M) (cellIdx a k x i)` and `idxSite (cube4 M) (cellIdx a k x j)`. -/
theorem siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D
    {k r_loc M : ℕ} {a δ R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R)
    (hsep : 2 * (2 * (r_loc : ℝ) + 1) * a ≤ δ)
    (hbox : 2 * R + δ ≤ (M : ℝ) * a)
    {x : SpacetimeN k} (hx : x ∈ offDiagShell4D k δ ∩ ballN k R) :
    (∀ (i j : Fin k) (μ : Fin 4),
      |cellIdx a k x i μ - cellIdx a k x j μ| + 2 * (r_loc : ℤ) < (M : ℤ)) ∧
    (∀ i j : Fin k, i ≠ j →
      ∃ μ : Fin 4, 2 * (r_loc : ℤ) + 1 ≤ |cellIdx a k x i μ - cellIdx a k x j μ|) ∧
    (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 M),
      SiteNear4D (cube4 M) r_loc (idxSite (cube4 M) (cellIdx a k x i)) z →
      ¬ SiteNear4D (cube4 M) r_loc (idxSite (cube4 M) (cellIdx a k x j)) z) := by
  rcases hx with ⟨hsh, hbl⟩
  have hr_nn : (0 : ℝ) ≤ (r_loc : ℝ) := Nat.cast_nonneg r_loc
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hsep
  have hnowrap : ∀ (i j : Fin k) (μ : Fin 4),
      |cellIdx a k x i μ - cellIdx a k x j μ| + 2 * (r_loc : ℤ) < (M : ℤ) := by
    intro i j μ
    have hxi : |x i μ| ≤ R := coord_abs_le_of_euclidNormSq4_le hR (hbl i) μ
    have hxj : |x j μ| ≤ R := coord_abs_le_of_euclidNormSq4_le hR (hbl j) μ
    have hdiff_R : |x i μ - x j μ| ≤ 2 * R := by
      calc |x i μ - x j μ| ≤ |x i μ| + |x j μ| := abs_sub _ _
        _ ≤ R + R := add_le_add hxi hxj
        _ = 2 * R := by ring
    have hfl := abs_floor_sub_floor_lt_div_add_one (u := x i μ) (v := x j μ) ha
    have hdiv_le : |x i μ - x j μ| / a ≤ (2 * R) / a :=
      div_le_div_of_nonneg_right hdiff_R ha.le
    have hsum_lt_M : (2 * R) / a + 1 + 2 * (r_loc : ℝ) < (M : ℝ) := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hmul_lt : ((2 * R) / a + 1 + 2 * (r_loc : ℝ)) * a < (M : ℝ) * a := by
        have heq_l : ((2 * R) / a + 1 + 2 * (r_loc : ℝ)) * a =
            2 * R + (2 * (r_loc : ℝ) + 1) * a := by
          field_simp [ha_ne]; ring
        rw [heq_l]
        nlinarith
      exact lt_of_mul_lt_mul_right hmul_lt ha.le
    have hreal : ((|cellIdx a k x i μ - cellIdx a k x j μ| + 2 * (r_loc : ℤ) : ℤ) : ℝ) < (M : ℝ) := by
      unfold cellIdx
      push_cast
      linarith
    exact_mod_cast hreal
  have haxis : ∀ i j : Fin k, i ≠ j →
      ∃ μ : Fin 4, 2 * (r_loc : ℤ) + 1 ≤ |cellIdx a k x i μ - cellIdx a k x j μ| := by
    intro i j hij
    by_contra hall
    push Not at hall
    have hcoord_lt : ∀ μ : Fin 4, (x i μ - x j μ) ^ 2 < ((2 * (r_loc : ℝ) + 1) * a) ^ 2 := by
      intro μ
      have hle_z : |cellIdx a k x i μ - cellIdx a k x j μ| ≤ 2 * (r_loc : ℤ) := by
        have hlt := hall μ
        omega
      have hle_r : |(⌊x i μ / a⌋ : ℝ) - (⌊x j μ / a⌋ : ℝ)| ≤ 2 * (r_loc : ℝ) := by
        unfold cellIdx at hle_z
        exact_mod_cast hle_z
      have hu1 : (⌊x i μ / a⌋ : ℝ) ≤ x i μ / a := Int.floor_le _
      have hu2 : x i μ / a < (⌊x i μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hv1 : (⌊x j μ / a⌋ : ℝ) ≤ x j μ / a := Int.floor_le _
      have hv2 : x j μ / a < (⌊x j μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hfl_b := abs_le.mp hle_r
      have hdiv_lt : |x i μ - x j μ| / a < 2 * (r_loc : ℝ) + 1 := by
        have hsub_eq : (x i μ - x j μ) / a = x i μ / a - x j μ / a := sub_div _ _ _
        rw [← abs_of_pos ha, ← abs_div, hsub_eq, abs_lt]
        constructor <;> linarith
      have habs_lt : |x i μ - x j μ| < (2 * (r_loc : ℝ) + 1) * a :=
        (div_lt_iff₀ ha).mp hdiv_lt
      have hb_pos : 0 < (2 * (r_loc : ℝ) + 1) * a := by positivity
      have hb_abs := abs_lt.mp habs_lt
      nlinarith [hb_abs.1, hb_abs.2]
    have hnorm := hsh i j hij
    rw [euclidNormSq4_eq] at hnorm
    simp only [Pi.sub_apply] at hnorm
    have hsum4 : (x i 0 - x j 0) ^ 2 + (x i 1 - x j 1) ^ 2 +
        (x i 2 - x j 2) ^ 2 + (x i 3 - x j 3) ^ 2 <
        (2 * (2 * (r_loc : ℝ) + 1) * a) ^ 2 := by
      linarith [hcoord_lt 0, hcoord_lt 1, hcoord_lt 2, hcoord_lt 3]
    have hsep_sq : (2 * (2 * (r_loc : ℝ) + 1) * a) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsep 2
    linarith
  refine ⟨hnowrap, haxis, fun i j hij z hni hnj ↦ ?_⟩
  rcases hni with ⟨d₁, hd₁_le, hd₁_eq⟩
  rcases hnj with ⟨d₂, hd₂_le, hd₂_eq⟩
  obtain ⟨μ, hμ_sep⟩ := haxis i j hij
  have hz_eq : ((cellIdx a k x i μ + d₁ μ : ℤ) : ZMod M) =
      ((cellIdx a k x j μ + d₂ μ : ℤ) : ZMod M) := by
    have h1 := hd₁_eq μ
    have h2 := hd₂_eq μ
    unfold idxSite cube4 at h1 h2
    push_cast
    exact h1.symm.trans h2
  have hdvd : (M : ℤ) ∣ (cellIdx a k x j μ + d₂ μ) - (cellIdx a k x i μ + d₁ μ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz_eq
  set Δ : ℤ := (cellIdx a k x j μ + d₂ μ) - (cellIdx a k x i μ + d₁ μ)
  have hΔ_eq : Δ = (cellIdx a k x j μ - cellIdx a k x i μ) + (d₂ μ - d₁ μ) := by ring
  have hd_diff : |d₂ μ - d₁ μ| ≤ 2 * (r_loc : ℤ) := by
    calc |d₂ μ - d₁ μ| ≤ |d₂ μ| + |d₁ μ| := abs_sub _ _
      _ ≤ (r_loc : ℤ) + (r_loc : ℤ) := add_le_add (hd₂_le μ) (hd₁_le μ)
      _ = 2 * (r_loc : ℤ) := by ring
  have hΔ_lt : |Δ| < (M : ℤ) := by
    calc |Δ| = |(cellIdx a k x j μ - cellIdx a k x i μ) + (d₂ μ - d₁ μ)| := by rw [hΔ_eq]
      _ ≤ |cellIdx a k x j μ - cellIdx a k x i μ| + |d₂ μ - d₁ μ| := abs_add_le _ _
      _ ≤ |cellIdx a k x i μ - cellIdx a k x j μ| + 2 * (r_loc : ℤ) := by
          rw [abs_sub_comm (cellIdx a k x j μ) (cellIdx a k x i μ)]
          exact add_le_add le_rfl hd_diff
      _ < (M : ℤ) := hnowrap i j μ
  have hΔ_zero : Δ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hΔ_lt
  have heq_cell : cellIdx a k x i μ - cellIdx a k x j μ = d₂ μ - d₁ μ := by omega
  have hle_2r : |cellIdx a k x i μ - cellIdx a k x j μ| ≤ 2 * (r_loc : ℤ) := by
    rw [heq_cell]
    exact hd_diff
  omega

/-- Periodic 1D circle distance on `ZMod M`: shortest step count `min (u - v).val (v - u).val`. -/
def torusCoordDist (M : ℕ) (u v : ZMod M) : ℕ :=
  min (u - v).val (v - u).val

/-- Periodic `ℓ^∞` lattice distance on the four-torus `Site4D (cube4 M) = Fin 4 → ZMod M`. -/
def torusInfDist (M : ℕ) (x y : Site4D (cube4 M)) : ℕ :=
  Finset.univ.sup (fun μ : Fin 4 ↦ torusCoordDist M (x μ) (y μ))

private lemma torusCoordDist_comm (M : ℕ) (u v : ZMod M) :
    torusCoordDist M u v = torusCoordDist M v u :=
  min_comm _ _

private lemma torusCoordDist_natCast_zero_of_pos_lt
    {M : ℕ} [NeZero M] {k : ℕ} (hk0 : 0 < k) (hkM : k < M) :
    torusCoordDist M (k : ZMod M) 0 = min k (M - k) := by
  unfold torusCoordDist
  rw [sub_zero, zero_sub]
  have hv1 : (k : ZMod M).val = k := ZMod.val_natCast_of_lt hkM
  have h0 : ((k + (M - k) : ℕ) : ZMod M) = 0 := by
    rw [Nat.add_sub_of_le hkM.le, ZMod.natCast_self]
  push_cast at h0
  have hneg_eq : (-(k : ZMod M)) = ((M - k : ℕ) : ZMod M) := by
    calc -(k : ZMod M) = -(k : ZMod M) + 0 := (add_zero _).symm
      _ = -(k : ZMod M) + ((k : ZMod M) + ((M - k : ℕ) : ZMod M)) := by rw [← h0]
      _ = ((M - k : ℕ) : ZMod M) := by ring
  have hv2 : (-(k : ZMod M)).val = M - k := by
    rw [hneg_eq]
    exact ZMod.val_natCast_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) hk0)
  rw [hv1, hv2]

private lemma torusCoordDist_intCast_eq_min
    {M : ℕ} [NeZero M] {c₁ c₂ : ℤ}
    (hpos : 0 < |c₁ - c₂|) (hlt : |c₁ - c₂| < (M : ℤ)) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) =
      min (c₁ - c₂).natAbs (M - (c₁ - c₂).natAbs) := by
  set k : ℕ := (c₁ - c₂).natAbs
  have hcast : (k : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hk0 : 0 < k := by exact_mod_cast (hpos.trans_eq hcast.symm)
  have hkM : k < M := by exact_mod_cast (hcast.trans_lt hlt)
  by_cases hge : 0 ≤ c₁ - c₂
  · have hsub : c₁ - c₂ = (k : ℤ) := (abs_of_nonneg hge).symm.trans hcast.symm
    have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₂ : ZMod M) - (c₁ : ZMod M) = -(k : ZMod M) := by
      rw [← neg_sub, hz]
    unfold torusCoordDist
    rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt (M := M) hk0 hkM
    unfold torusCoordDist at hbase
    rwa [sub_zero, zero_sub] at hbase
  · push Not at hge
    have hsub : c₂ - c₁ = (k : ℤ) := by
      rw [hcast, abs_of_neg hge, neg_sub]
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    have hnz : (c₁ : ZMod M) - (c₂ : ZMod M) = -(k : ZMod M) := by
      rw [← neg_sub, hz]
    rw [torusCoordDist_comm]
    unfold torusCoordDist
    rw [hz, hnz]
    have hbase := torusCoordDist_natCast_zero_of_pos_lt (M := M) hk0 hkM
    unfold torusCoordDist at hbase
    rwa [sub_zero, zero_sub] at hbase

private lemma torusInfDist_idxSite_cellIdx_ge_third
    {k M : ℕ} [NeZero M] {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ)
    (h6a : 6 * a ≤ δ) (hbox4 : 4 * δ ≤ (M : ℝ) * a)
    {y : SpacetimeN k} (hy_sh : y ∈ offDiagShell4D k δ)
    (hy_bl : y ∈ ballN k ((M : ℝ) * a / 4))
    {i j : Fin k} (hij : i ≠ j) :
    δ / 3 ≤ a * (torusInfDist M
      (idxSite (cube4 M) (cellIdx a k y i))
      (idxSite (cube4 M) (cellIdx a k y j)) : ℝ) := by
  have hR_nn : 0 ≤ (M : ℝ) * a / 4 := by positivity
  obtain ⟨μ, hμ_sq⟩ : ∃ μ : Fin 4, (δ / 2) ^ 2 ≤ (y i μ - y j μ) ^ 2 := by
    by_contra hall
    push Not at hall
    have hnorm := hy_sh i j hij
    rw [euclidNormSq4_eq] at hnorm
    simp only [Pi.sub_apply] at hnorm
    linarith [hall 0, hall 1, hall 2, hall 3]
  have hμ_abs : δ / 2 ≤ |y i μ - y j μ| := by
    have h1 := sq_le_sq.mp hμ_sq
    rwa [abs_of_pos (half_pos hδ)] at h1
  set c₁ : ℤ := cellIdx a k y i μ
  set c₂ : ℤ := cellIdx a k y j μ
  set ks : ℕ := (c₁ - c₂).natAbs
  have hks_z : (ks : ℤ) = |c₁ - c₂| := Int.natCast_natAbs (c₁ - c₂)
  have hks_r : (ks : ℝ) = |(⌊y i μ / a⌋ : ℝ) - (⌊y j μ / a⌋ : ℝ)| := by
    have hc : ((|c₁ - c₂| : ℤ) : ℝ) = |(⌊y i μ / a⌋ : ℝ) - (⌊y j μ / a⌋ : ℝ)| := by
      dsimp [c₁, c₂]; unfold cellIdx; push_cast; rfl
    rw [← Int.cast_natCast ks, hks_z, hc]
  have hu1 : (⌊y i μ / a⌋ : ℝ) ≤ y i μ / a := Int.floor_le _
  have hu2 : y i μ / a < (⌊y i μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hv1 : (⌊y j μ / a⌋ : ℝ) ≤ y j μ / a := Int.floor_le _
  have hv2 : y j μ / a < (⌊y j μ / a⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_div : |y i μ - y j μ| / a < (ks : ℝ) + 1 := by
    rw [hks_r]
    have habs_div : |y i μ - y j μ| / a = |y i μ / a - y j μ / a| := by
      rw [← sub_div, abs_div, abs_of_pos ha]
    rw [habs_div]
    have hba : (⌊y j μ / a⌋ : ℝ) - (⌊y i μ / a⌋ : ℝ) ≤ |(⌊y i μ / a⌋ : ℝ) - (⌊y j μ / a⌋ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hab : (⌊y i μ / a⌋ : ℝ) - (⌊y j μ / a⌋ : ℝ) ≤ |(⌊y i μ / a⌋ : ℝ) - (⌊y j μ / a⌋ : ℝ)| :=
      le_abs_self _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hmul_lb : |y i μ - y j μ| < a * (ks : ℝ) + a := by
    have hm := (div_lt_iff₀ ha).mp hdiff_div
    linarith
  have hks_lb : δ / 3 ≤ a * (ks : ℝ) := by linarith
  have hks_pos_r : (0 : ℝ) < (ks : ℝ) := by
    by_contra hle
    push Not at hle
    have hnp : a * (ks : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
    linarith
  have hks_pos : 0 < ks := Nat.cast_pos.mp hks_pos_r
  have hpos_abs : 0 < |c₁ - c₂| := by
    rw [← hks_z]
    exact_mod_cast hks_pos
  have hyi_le : |y i μ| ≤ (M : ℝ) * a / 4 := coord_abs_le_of_euclidNormSq4_le hR_nn (hy_bl i) μ
  have hyj_le : |y j μ| ≤ (M : ℝ) * a / 4 := coord_abs_le_of_euclidNormSq4_le hR_nn (hy_bl j) μ
  have hdiff_ub : |y i μ - y j μ| ≤ (M : ℝ) * a / 2 := by
    calc |y i μ - y j μ| ≤ |y i μ| + |y j μ| := abs_sub _ _
      _ ≤ (M : ℝ) * a / 4 + (M : ℝ) * a / 4 := add_le_add hyi_le hyj_le
      _ = (M : ℝ) * a / 2 := by ring
  have hfl_ub := abs_floor_sub_floor_lt_div_add_one (u := y i μ) (v := y j μ) ha
  rw [← hks_r] at hfl_ub
  have hdiv_ub : |y i μ - y j μ| / a ≤ ((M : ℝ) * a / 2) / a :=
    div_le_div_of_nonneg_right hdiff_ub ha.le
  have hmul_ub : a * (ks : ℝ) < (M : ℝ) * a / 2 + a := by
    have h1 : (ks : ℝ) < ((M : ℝ) * a / 2) / a + 1 := lt_of_lt_of_le hfl_ub (by linarith)
    have h2 : (((M : ℝ) * a / 2) / a + 1) * a = (M : ℝ) * a / 2 + a := by
      field_simp [ha.ne']
    have h3 := mul_lt_mul_of_pos_right h1 ha
    linarith
  have hks_lt_M_r : (ks : ℝ) < (M : ℝ) := by
    have hma : (ks : ℝ) * a < (M : ℝ) * a := by linarith
    exact lt_of_mul_lt_mul_right hma ha.le
  have hkM : ks < M := by exact_mod_cast hks_lt_M_r
  have hlt_abs : |c₁ - c₂| < (M : ℤ) := by
    rw [← hks_z]
    exact_mod_cast hkM
  have hwrap_lb : δ / 3 ≤ a * ((M - ks : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkM.le]
    linarith
  have hcd_eq : torusCoordDist M
      (idxSite (cube4 M) (cellIdx a k y i) μ)
      (idxSite (cube4 M) (cellIdx a k y j) μ) = min ks (M - ks) := by
    unfold idxSite cube4
    exact torusCoordDist_intCast_eq_min hpos_abs hlt_abs
  have hmin_lb : δ / 3 ≤ a * ((min ks (M - ks) : ℕ) : ℝ) := by
    rcases min_cases ks (M - ks) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
    · exact hks_lb
    · exact hwrap_lb
  have hsup_ge : min ks (M - ks) ≤ torusInfDist M
      (idxSite (cube4 M) (cellIdx a k y i))
      (idxSite (cube4 M) (cellIdx a k y j)) := by
    rw [← hcd_eq]
    exact Finset.le_sup
      (f := fun ν : Fin 4 ↦ torusCoordDist M
        (idxSite (cube4 M) (cellIdx a k y i) ν)
        (idxSite (cube4 M) (cellIdx a k y j) ν))
      (Finset.mem_univ μ)
  have hsup_ge_r : ((min ks (M - ks) : ℕ) : ℝ) ≤
      (torusInfDist M
        (idxSite (cube4 M) (cellIdx a k y i))
        (idxSite (cube4 M) (cellIdx a k y j)) : ℝ) := by
    exact_mod_cast hsup_ge
  exact hmin_lb.trans (mul_le_mul_of_nonneg_left hsup_ge_r ha.le)

/-- **ROB1b (`eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall`):**
    Along any continuum refinement schedule with `0 < a_lat m`, `(r_loc m : ℝ) * a_lat m → 0`,
    `a_lat m → 0`, and growing physical box `(N_lat m : ℝ) * a_lat m → +∞`, for every correlation
    order `k : ℕ` and positive separation `0 < δ`, eventually for all large `m` every configuration
    `y ∈ offDiagShell4D k δ ∩ ballN k ((N_lat m : ℝ) * a_lat m / 4)` maps to `k` pairwise
    `SiteNear4D (cube4 (N_lat m)) (r_loc m)`-disjoint torus neighborhoods with zero wrap-around AND
    macroscopic physical periodic-torus `ℓ^∞` separation `δ / 3 ≤ a_lat m * torusInfDist`. -/
theorem eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (r_loc : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      (∀ (i j : Fin k) (μ : Fin 4),
        |cellIdx (a_lat m) k y i μ - cellIdx (a_lat m) k y j μ| + 2 * (r_loc m : ℤ) < (N_lat m : ℤ)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m)
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y i)) z →
        ¬ SiteNear4D (cube4 (N_lat m)) (r_loc m)
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y j)) z) ∧
      (∀ i j : Fin k, i ≠ j →
        δ / 3 ≤ a_lat m * (torusInfDist (N_lat m)
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y i))
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y j)) : ℝ)) := by
  have hsep_lim : Tendsto (fun m : ℕ ↦ 4 * ((r_loc m : ℝ) * a_lat m) + 2 * a_lat m) atTop (𝓝 0) := by
    have h1 := (hr_zero.const_mul 4).add (ha_zero.const_mul 2)
    simpa using h1
  have hev_sep : ∀ᶠ m : ℕ in atTop, 2 * (2 * (r_loc m : ℝ) + 1) * a_lat m ≤ δ := by
    filter_upwards [hsep_lim.eventually (eventually_le_nhds hδ)] with m hm
    linarith
  have hev_6a : ∀ᶠ m : ℕ in atTop, 6 * a_lat m ≤ δ := by
    have h6 : Tendsto (fun m : ℕ ↦ 6 * a_lat m) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul 6
    exact h6.eventually (eventually_le_nhds hδ)
  have hev_box : ∀ᶠ m : ℕ in atTop, 4 * δ ≤ (N_lat m : ℝ) * a_lat m :=
    hIR.eventually_ge_atTop (4 * δ)
  filter_upwards [hev_sep, hev_6a, hev_box] with m hm_sep hm_6a hm_box y hy_sh hy_bl
  have hR_nn : 0 ≤ (N_lat m : ℝ) * a_lat m / 4 := by
    have hN_nn : (0 : ℝ) ≤ (N_lat m : ℝ) := Nat.cast_nonneg _
    have ha_nn : 0 ≤ a_lat m := (ha_pos m).le
    positivity
  have hbox_m : 2 * ((N_lat m : ℝ) * a_lat m / 4) + δ ≤ (N_lat m : ℝ) * a_lat m := by
    linarith
  have hmain := siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D
    (ha_pos m) hR_nn hm_sep hbox_m ⟨hy_sh, hy_bl⟩
  exact ⟨hmain.1, hmain.2.2,
    fun i j hij ↦ torusInfDist_idxSite_cellIdx_ge_third (ha_pos m) hδ hm_6a hm_box hy_sh hy_bl hij⟩

end ShellNeighborhoodDisjointness

/-!
## Section 2 (`ROB2`): Centered Faithful Cube Observable and Exact `k = 0`, `k = 1` Moments

In `RescaledScheduleGroundedBridge4D`, `rescaledCubeField` centers and rescales the 24-face hypercube
observable for irreducible `CompactNonAbelianGaugeCarrier` data. For groups such as `Spin(4k)` where no
single irreducible representation is faithful, `CompactSimpleGaugeData4D.FaithfulGaugeCarrier` equips
any faithful unitary representation (such as `S_+ ⊕ S_-`) with its real character `F.wilsonPlaq`.
For `faithfulRescaledCubeField` and `faithfulRescaledCubeFam` (defined in
`Aperanton.FaithfulRescaledCubeField4D` and re-exported below) we establish their full symmetry
and variance-scaling suite, and prove with zero auxiliary `Prop` binders that `k = 0` evaluates to `1`
and `k = 1` evaluates to `0` across `siteCorr` and `latticeMixedSiteCorr`.
-/

section CenteredMomentsAndFaithfulCube

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- General centered rescaled site observable `Z * (ψ x U - fieldMean s β N ψ)`. -/
def centredShiftScale (s : G → ℝ) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ψ : Site4D N → (Link4D N → G) → ℝ) :
    Site4D N → (Link4D N → G) → ℝ :=
  aff Z (fieldMean s β N ψ) ψ

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

/-- Canonical reconciliation: when `L.carrier.rep.ρ` is faithful, `faithfulRescaledCubeField` on
    `FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith` is definitionally identical to `rescaledCubeField L.carrier`. -/
theorem faithfulRescaledCubeField_ofSimpleLieGroup_eq
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) Z β N =
      rescaledCubeField L.carrier Z β N :=
  rfl

private lemma ymExpect4D_centredShiftScale_eq_zero
    {s : G → ℝ} (hs : Continuous s) (Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {ψ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ y : Site4D N, Continuous (ψ y))
    (hcov : ∀ (y v : Site4D N) (U : Link4D N → G), ψ (y + v) (shiftConfig v U) = ψ y U)
    (y : Site4D N) :
    ymExpect4D G s β N (centredShiftScale s Z β N ψ y) = 0 := by
  have hmean_y : ymExpect4D G s β N (ψ y) = fieldMean s β N ψ := by
    unfold fieldMean
    exact Peristrophe.ymExpect4D_site_const (G := G) s β ψ hcov y
  unfold centredShiftScale aff
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N Z _,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hcont y) continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (fieldMean s β N ψ),
    hmean_y, sub_self, mul_zero]

/-- **ROB2a (`siteCorr_rescaledCubeField_zero_and_one` — zero `Prop` binders):**
    For every `CompactNonAbelianGaugeCarrier`, coupling `β`, grid `N`, spacing `a`, scale `Z`,
    and points `x₀ : SpacetimeN 0`, `x₁ : SpacetimeN 1`:
    1. `siteCorr` at `k = 0` equals `1` identically;
    2. `siteCorr` at `k = 1` equals `0` identically. -/
theorem siteCorr_rescaledCubeField_zero_and_one
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (Z β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x₀ : SpacetimeN 0) (x₁ : SpacetimeN 1) :
    siteCorr C.wilsonPlaq β N a (rescaledCubeField C Z β N) 0 x₀ = 1 ∧
    siteCorr C.wilsonPlaq β N a (rescaledCubeField C Z β N) 1 x₁ = 0 := by
  refine ⟨?_, ?_⟩
  · unfold siteCorr siteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq β N 1
  · unfold siteCorr siteCorrSites
    simp only [Fin.prod_univ_one]
    exact ymExpect4D_centredShiftScale_eq_zero C.continuous_wilsonPlaq Z β N
      (fun y ↦ continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
      (fun y v U ↦ plaqCubeCellField_shift C.wilsonPlaq y v U)
      (idxSite N (cellIdx a 1 x₁ 0))

/-- **ROB2b (`siteCorr_faithfulRescaledCubeField_zero_and_one` — zero `Prop` binders):**
    For every `F : FaithfulGaugeCarrier G d`, coupling `β`, grid `N`, spacing `a`, scale `Z`,
    and points `x₀ : SpacetimeN 0`, `x₁ : SpacetimeN 1`:
    1. `siteCorr` at `k = 0` equals `1` identically;
    2. `siteCorr` at `k = 1` equals `0` identically. -/
theorem siteCorr_faithfulRescaledCubeField_zero_and_one
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (Z β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (x₀ : SpacetimeN 0) (x₁ : SpacetimeN 1) :
    siteCorr F.wilsonPlaq β N a (faithfulRescaledCubeField F Z β N) 0 x₀ = 1 ∧
    siteCorr F.wilsonPlaq β N a (faithfulRescaledCubeField F Z β N) 1 x₁ = 0 := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  refine ⟨?_, ?_⟩
  · unfold siteCorr siteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  · unfold siteCorr siteCorrSites
    simp only [Fin.prod_univ_one]
    exact ymExpect4D_centredShiftScale_eq_zero hs Z β N
      (fun y ↦ continuous_plaqCubeCellField hs y)
      (fun y v U ↦ plaqCubeCellField_shift F.wilsonPlaq y v U)
      (idxSite N (cellIdx a 1 x₁ 0))

/-- **ROB2c (`faithful_cube_rescaled_laws_and_variance`):**
    Full symmetry and variance-scaling suite for `faithfulRescaledCubeField` (companion to `RS1a`
    for `FaithfulGaugeCarrier`): gauge invariance, torus shift covariance, radius-1 locality,
    continuity, cell reflection covariance, 24-axis `ofPerm` invariance, vanishing 1-point
    Schwinger pairing on `oneOffDiag`, and `latVar = Z^2 * latVar ... (plaqCubeCellField F.wilsonPlaq)`. -/
theorem faithful_cube_rescaled_laws_and_variance
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z β a : ℝ) (M : ℕ) [NeZero M]
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (∀ (x : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) x
          (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    (∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) (x + v) (shiftConfig v U) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    (∀ (x : Site4D (cube4 M)) (U V : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) 1 x e.1 → U e = V e) →
      faithfulRescaledCubeField F Z β (cube4 M) x U = faithfulRescaledCubeField F Z β (cube4 M) x V) ∧
    (∀ x : Site4D (cube4 M), Continuous (faithfulRescaledCubeField F Z β (cube4 M) x)) ∧
    (∀ (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M) (cellRefl0 x) U =
        faithfulRescaledCubeField F Z β (cube4 M) x (reflLinkConfig0 U)) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      faithfulRescaledCubeField F Z β (cube4 M)
          (actSite (SignedPerm4.ofPerm σ) (isoCompat M (SignedPerm4.ofPerm σ)) x)
          (actConfIso G (SignedPerm4.ofPerm σ) U) =
        faithfulRescaledCubeField F Z β (cube4 M) x U) ∧
    latticeSchwinger F.wilsonPlaq β (cube4 M) a (faithfulRescaledCubeField F Z β (cube4 M)) 1
        (oneOffDiag R hR f hf_bdd).1 = 0 ∧
    latVar F.wilsonPlaq β (cube4 M) a (faithfulRescaledCubeField F Z β (cube4 M))
        R hR t₀ ht₀ f hf_bdd hf_pos =
      Z ^ 2 * latVar F.wilsonPlaq β (cube4 M) a (plaqCubeCellField F.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hconj : ∀ g u : G, F.wilsonPlaq (g * u * g⁻¹) = F.wilsonPlaq u := charPlaq_conj G F.rep
  have hinv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := charPlaq_inv G F.rep
  have hcont_cube : ∀ x : Site4D (cube4 M), Continuous (plaqCubeCellField F.wilsonPlaq x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_cube : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      plaqCubeCellField F.wilsonPlaq (x + v) (shiftConfig v U) = plaqCubeCellField F.wilsonPlaq x U :=
    fun x v U ↦ plaqCubeCellField_shift F.wilsonPlaq x v U
  have hg_inv : ∀ (x : Site4D (cube4 M)) (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
      plaqCubeCellField F.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        plaqCubeCellField F.wilsonPlaq x U := by
    intro x g U
    unfold plaqCubeCellField
    congr 1
    refine Finset.sum_congr rfl fun fc _ ↦ ?_
    have hhol := plaquetteHolonomy4D_gaugeTransform (G := G) (N := cube4 M) g U
      (cubeShiftSite x fc.1.1, fc.1.2)
    have hgt : (fun e : Link4D (cube4 M) ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        gaugeTransform4D g U := by
      funext e
      unfold gaugeTransform4D shiftSite4D
      have hsh_eq : e.1 + Pi.single e.2 1 = Function.update e.1 e.2 (e.1 e.2 + 1) := by
        ext ν
        by_cases hν : ν = e.2
        · subst hν; simp [Function.update_self]
        · simp [Function.update_of_ne hν, Pi.single_eq_of_ne hν]
      rw [hsh_eq]
    rw [hgt, hhol, hconj]
  refine ⟨fun x g U ↦ by unfold faithfulRescaledCubeField aff; rw [hg_inv x g U],
    fun x v U ↦ cov_aff _ _ hcov_cube x v U,
    fun x U V h ↦ by unfold faithfulRescaledCubeField aff; rw [plaqCubeCellField_local F.wilsonPlaq x U V h],
    fun x ↦ cont_aff _ _ hcont_cube x,
    fun x U ↦ readsCell_aff _ _ (fun y W ↦ plaqCubeCellField_cellRefl0 F.wilsonPlaq hconj hinv y W) x U,
    fun σ x U ↦ aff_ofPerm_invariant σ _ _ (plaqCubeCellField F.wilsonPlaq)
      (fun z W ↦ plaqCubeCellField_ofPerm σ F.wilsonPlaq hinv z W) x U,
    ?_, ?_⟩
  · unfold faithfulRescaledCubeField
    rw [latticeSchwinger_one_eq β a (cov_aff _ _ hcov_cube) R hR f hf_bdd,
      fieldMean_aff hs β _ _ hcont_cube, sub_self, mul_zero, Complex.ofReal_zero, mul_zero]
  · unfold faithfulRescaledCubeField
    exact latVar_aff hs β a Z _ hcont_cube hcov_cube R hR t₀ ht₀ f hf_bdd hf_pos

/-- **ROB2d (`latticeMixedSiteCorr_zero_and_one_centred`):**
    Multi-channel exact `k = 0` and `k = 1` evaluations on `latticeMixedSiteCorr`:
    1. At `k = 0`, `latticeMixedSiteCorr s β N a 0 φs₀ x₀ = 1` for every `φs₀`;
    2. At `k = 1`, `latticeMixedSiteCorr s β N a 1 (fun i ↦ centredShiftScale s (Z i) β N (ψ i)) x₁ = 0`
       for every continuous shift-covariant observable `ψ 0`. -/
theorem latticeMixedSiteCorr_zero_and_one_centred
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φs₀ : Fin 0 → Site4D N → (Link4D N → G) → ℝ)
    (Z : Fin 1 → ℝ) (ψ : Fin 1 → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ y : Site4D N, Continuous (ψ 0 y))
    (hcov : ∀ (y v : Site4D N) (U : Link4D N → G), ψ 0 (y + v) (shiftConfig v U) = ψ 0 y U)
    (x₀ : SpacetimeN 0) (x₁ : SpacetimeN 1) :
    latticeMixedSiteCorr s β N a 0 φs₀ x₀ = 1 ∧
    latticeMixedSiteCorr s β N a 1 (fun i ↦ centredShiftScale s (Z i) β N (ψ i)) x₁ = 0 := by
  refine ⟨?_, ?_⟩
  · unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  · unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    simp only [Fin.prod_univ_one]
    exact ymExpect4D_centredShiftScale_eq_zero hs (Z 0) β N hcont hcov
      (idxSite N (cellIdx a 1 x₁ 0))

end CenteredMomentsAndFaithfulCube

/-!
## Section 3 (`ROB3`): Quadratic Frobenius Coercivity, Even-Box Large-Field Tails, and Stapled Covariance Split

Controlling `|Z_lat(m)|^k` on non-abelian Wilson expectations combines three ingredients:
1. Exact Frobenius-deficit coercivity `(d - wilsonPlaq g) = (1 / 2) ‖ρ(g) - 1‖_F^2` for both
   `IsCompactConnectedSimpleLieGroup` and `FaithfulGaugeCarrier`, feeding `simple_lie_plaquette_largeField_evenBox`
   to bound large-field plaquette probabilities on every even-sided 4-torus;
2. Double-exponential decay of Kotecký–Preiss spanning polymers along `twoLoopSpacing`, crushing
   `|(canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)^k|` to `0` at every order `k`;
3. Exact stapled conditional pushforward splitting any `k`-point product into its factorized coarse
   multipole expectation `∏_i condFluctExpect (Φ_i) V` plus its connected intra-block fluctuation remainder.
-/

section LargeFieldPolymerAndStapledSplit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **ROB3a (`wilsonPlaq_quadratic_frob_coercivity` — zero `Prop` binders):**
    Exact quadratic Frobenius-distance identity for both `L : IsCompactConnectedSimpleLieGroup G`
    and `F : FaithfulGaugeCarrier G d`:
    `1 - s(g) / d = (1 / (2 * d)) * frobNorm (ρ(g) - 1)^2` with strictly positive coercivity
    constant `1 / (2 * d) > 0`. -/
theorem wilsonPlaq_quadratic_frob_coercivity
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    0 < 1 / (2 * (L.repDim : ℝ)) ∧
    0 < 1 / (2 * (d : ℝ)) ∧
    (1 : ℝ) - L.carrier.wilsonPlaq g / (L.repDim : ℝ) =
      (1 / (2 * (L.repDim : ℝ))) *
        frobNorm (((carrierOnto L g).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1) ^ 2 ∧
    (1 : ℝ) - F.wilsonPlaq g / (d : ℝ) =
      (1 / (2 * (d : ℝ))) * frobNorm (F.rep.ρ g - 1) ^ 2 := by
  have hdL : (0 : ℝ) < (L.repDim : ℝ) := by
    have := L.hrepDim; positivity
  have hdF : (0 : ℝ) < (d : ℝ) := by
    have := F.two_le_dim; positivity
  have hL := two_wilsonPlaq_deficit_eq_frobNorm_sq L g
  have hF_def : 2 * ((d : ℝ) - F.wilsonPlaq g) = frobNorm (F.rep.ρ g - 1) ^ 2 := by
    have h1 : F.wilsonPlaq g = charPlaq G F.rep g := rfl
    have h2 := two_deficit_eq F.rep (1 : G) g
    rw [inv_one, one_mul, ← h1] at h2
    rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hone : F.rep.ρ (1 : G) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [F.rep.ρ_one]
    rw [Complex.normSq_apply, Matrix.sub_apply, hone, Complex.sub_re, Complex.sub_im]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · have hne : (L.repDim : ℝ) ≠ 0 := hdL.ne'
    field_simp [hne]
    linarith
  · have hne : (d : ℝ) ≠ 0 := hdF.ne'
    field_simp [hne]
    linarith

/-- **ROB3b (`evenBox_largeField_frob_tail_and_polymer_crush`):**
    1. On every `twoLoopTorusSide M₀ k_ir m` (`[NeZero M₀]`), Frobenius plaquette deviations
       `r_lf ≤ frobNorm ((carrierOnto L (plaquetteHolonomy4D U p)).1 - 1)` (`0 ≤ r_lf`) have
       `wilsonProb4D ≤ C_rate * β ^ (8 * simpleLieDim L) * exp (-(β * (r_lf ^ 2 / 2)))` for all `1 ≤ β`;
    2. Along `twoLoopSpacing ℓ_conf M₀` (`0 < ℓ_conf`), `kappaBanachUV` spanning-polymer suppression
       `exp (-(kappaBanachUV * δ / twoLoopSpacing ℓ_conf M₀ m))` crushes
       `|(canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m) ^ k|` to `0` as `m → ∞` for all `k : ℕ`. -/
theorem evenBox_largeField_frob_tail_and_polymer_crush
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (k_ir : ℕ → ℕ)
    {ℓ_conf δ : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ) (c_R : ℝ) (k : ℕ) :
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ (m : ℕ) {β r_lf : ℝ}, 1 ≤ β → 0 ≤ r_lf →
        ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₀ k_ir m)),
          wilsonProb4D G L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₀ k_ir m))
              {U | r_lf ≤ frobNorm (((carrierOnto L (plaquetteHolonomy4D U p)).1 :
                Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)} ≤
            C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * (r_lf ^ 2 / 2)))) ∧
    Tendsto
      (fun m : ℕ ↦
        |(canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m) ^ k| *
          Real.exp (-(kappaBanachUV * δ / twoLoopSpacing ℓ_conf M₀ m)))
      atTop (𝓝 0) := by
  obtain ⟨C_rate, hC_pos, hlf⟩ := simple_lie_plaquette_largeField_evenBox L
  refine ⟨⟨C_rate, hC_pos, fun m {β r_lf} hβ hr_nn p ↦ ?_⟩, ?_⟩
  · have hhalf : ∀ μ : Fin 4,
        cube4 (twoLoopTorusSide M₀ k_ir m) μ = 2 * (2 ^ k_ir m * dyadicConfBase M₀ m) :=
      fun _ ↦ rfl
    have hset_eq : {U : Link4D (cube4 (twoLoopTorusSide M₀ k_ir m)) → G |
        r_lf ≤ frobNorm (((carrierOnto L (plaquetteHolonomy4D U p)).1 :
          Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)} =
        {U | r_lf ^ 2 / 2 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} := by
      ext U
      change (r_lf ≤ _) ↔ (r_lf ^ 2 / 2 ≤ _)
      have hid := two_wilsonPlaq_deficit_eq_frobNorm_sq L (plaquetteHolonomy4D U p)
      have hfn := frobNorm_nonneg (((carrierOnto L (plaquetteHolonomy4D U p)).1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) - 1)
      constructor
      · intro hU
        have hsq := pow_le_pow_left₀ hr_nn hU 2
        linarith
      · intro hU
        by_contra hlt
        push Not at hlt
        nlinarith
    rw [hset_eq]
    exact hlf (fun _ ↦ 2 ^ k_ir m * dyadicConfBase M₀ m) hhalf hβ p (r_lf ^ 2 / 2)
  · have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
    have ha₀ : 0 < ℓ_conf / (M₀ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₀)
    have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ m := by
      intro m
      unfold twoLoopSpacing dyadicConfBase
      push_cast
      ring
    exact spanning_polymer_crushes_canonicalCubeScale c_R ha₀
      kappaBanachUV_gt_13_20.2 hδ ha_eq k

/-- **ROB3c (`ymExpect4D_stapled_prod_split`):**
    Exact `k`-point stapled renormalization decomposition via `ymExpect4D_stapled_tower_eq`:
    for any `k` continuous fine observables `Φ : Fin k → (Link4D Nf → G) → ℝ`, the `k`-point
    expectation `ymExpect4D G s β Nf (fun U ↦ ∏ i, Φ i U)` splits identically into:
    1. The coarse-Boltzmann expectation of the **factorized localized coarse product**
       `∏ i : Fin k, condFluctExpect G s a β (Φ i) V`, PLUS
    2. The coarse-Boltzmann expectation of the **connected intra-block fluctuation remainder**
       `condFluctExpect G s a β (fun U ↦ ∏ i, Φ i U) V - ∏ i, condFluctExpect G s a β (Φ i) V`. -/
theorem ymExpect4D_stapled_prod_split
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {k : ℕ} (Φ : Fin k → (Link4D Nf → G) → ℝ)
    (hΦ : ∀ i : Fin k, Continuous (Φ i)) :
    let Wc := fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
    let Zf := wilsonPartition4D G s β Nf
    let locProd := fun V : Link4D Nc → G ↦
      ∏ i : Fin k, condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (Φ i) V
    let connRem := fun V : Link4D Nc → G ↦
      condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ ∏ i : Fin k, Φ i U) V - locProd V
    ymExpect4D G s β Nf (fun U ↦ ∏ i : Fin k, Φ i U) =
      (∫ V : Link4D Nc → G, Wc V * locProd V ∂(linkHaar4D G Nc)) / Zf +
      (∫ V : Link4D Nc → G, Wc V * connRem V ∂(linkHaar4D G Nc)) / Zf := by
  intro Wc Zf locProd connRem
  have hprod_cont : Continuous (fun U : Link4D Nf → G ↦ ∏ i : Fin k, Φ i U) :=
    continuous_finsetProd _ fun i _ ↦ hΦ i
  have hcond_cont : ∀ F : (Link4D Nf → G) → ℝ, Continuous F →
      Continuous (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) := by
    intro F hF
    unfold condFluctExpect
    have hjoint : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
          wilsonBoltzmann4D s β p.2 * F p.2) :=
      (((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp continuous_swap).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd)).mul
        (hF.comp continuous_snd)
    have hnum : Continuous (fun V : Link4D Nc → G ↦
        ∫ U : Link4D Nf → G,
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U
            ∂(linkHaar4D G Nf)) :=
      continuous_integral_compact (linkHaar4D G Nf) _ hjoint
    have hden : Continuous Wc :=
      Aperanton.PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
        (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β
    exact hnum.div hden fun V ↦ (coarseBoltzmann4D_stapled_pos G hs a β V).ne'
  have hWc_cont : Continuous Wc :=
    Aperanton.PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β
  have hloc_cont : Continuous locProd :=
    continuous_finsetProd _ fun i _ ↦ hcond_cont (Φ i) (hΦ i)
  have htot_cont : Continuous (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β
      (fun U ↦ ∏ i : Fin k, Φ i U)) := hcond_cont _ hprod_cont
  have hI1 : Integrable (fun V : Link4D Nc → G ↦ Wc V * locProd V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (hWc_cont.mul hloc_cont)
  have hI2 : Integrable (fun V : Link4D Nc → G ↦ Wc V * connRem V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (hWc_cont.mul (htot_cont.sub hloc_cont))
  rw [ymExpect4D_stapled_tower_eq G (Nf := Nf) (Nc := Nc) hs a β hprod_cont,
    ← add_div, ← integral_add hI1 hI2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  dsimp only [Wc, locProd, connRem]
  ring

end LargeFieldPolymerAndStapledSplit

/-!
## Section 4 (`ROB4`): Parametric Multi-Channel `latticeMixedSiteCorr` Transfer, `RS3b` `hoffB` Transfer, and Forward-Tube Bridge

We now prove the transfer from a disjoint-cell multipole-plus-spanning-polymer bound (`hbnd`) to the
multi-channel `offDiagShell4D` correlation bound for arbitrary engineering dimensions `D : Fin k → ℕ`
(including `fullChanDim4D` across `FullChannelIdx4D`), specialize to `D = 4` (`canonicalCubeScale`) to
transfer any disjoint-cell `k ≥ 2` multipole-plus-polymer estimate (`hsplit`) to the exact `RS3b` `hoffB`
bound `(2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))` for all `k : ℕ` on both
`rescaledCubeField` and `faithfulRescaledCubeField`, and connect any `(2 * C₀)` `OffDiagLimitLaws` limit
directly to `OffDiagBumpCompare4D`'s holomorphic forward-tube Cauchy approximation `norm_Gn_sub_le`.
-/

section ParametricMultiChannelAndHoffB

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma prod_centredShiftScale_scale_pull
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {k : ℕ} (Z : Fin k → ℝ) (ψ : Fin k → Site4D N → (Link4D N → G) → ℝ)
    (σ : Fin k → Site4D N) :
    ymExpect4D G s β N (fun U ↦ ∏ i : Fin k, centredShiftScale s (Z i) β N (ψ i) (σ i) U) =
      (∏ i : Fin k, Z i) *
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin k, centred s β N (ψ i) (σ i) U) := by
  have hpt : ∀ U : Link4D N → G,
      (∏ i : Fin k, centredShiftScale s (Z i) β N (ψ i) (σ i) U) =
        (∏ i : Fin k, Z i) * (∏ i : Fin k, centred s β N (ψ i) (σ i) U) := by
    intro U
    rw [← Finset.prod_mul_distrib]
    rfl
  simp_rw [hpt]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (∏ i : Fin k, Z i) _

private lemma spanning_polymer_crushes_arbitrary_dim_scale
    {a₀ κ δ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ) (hδ : 0 < δ)
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (C_pref : ℝ) (D_tot : ℕ) :
    Tendsto
      (fun m : ℕ ↦ C_pref * ((a_lat m)⁻¹ ^ D_tot * Real.exp (-(κ * δ / a_lat m))))
      atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun m ↦ κ * δ / a_lat m
  have hu_eq : ∀ m : ℕ, u m = (κ * δ / a₀) * (2 : ℝ) ^ m := by
    intro m
    have ha0_ne : a₀ ≠ 0 := ha₀.ne'
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := (pow_pos zero_lt_two m).ne'
    dsimp only [u]
    rw [ha m]
    field_simp [ha0_ne, h2m_ne]
  have hu_top : Tendsto u atTop atTop :=
    (Tendsto.const_mul_atTop (div_pos (mul_pos hκ hδ) ha₀)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun m ↦ (hu_eq m).symm
  have hbase : Tendsto (fun m : ℕ ↦ (u m) ^ D_tot * Real.exp (-u m)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D_tot).comp hu_top
  have hlim : Tendsto
      (fun m : ℕ ↦ (C_pref * (κ * δ)⁻¹ ^ D_tot) * ((u m) ^ D_tot * Real.exp (-u m)))
      atTop (𝓝 0) := by
    simpa using hbase.const_mul (C_pref * (κ * δ)⁻¹ ^ D_tot)
  refine hlim.congr fun m ↦ ?_
  have ha_pos : 0 < a_lat m := by rw [ha m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
  have ha_ne : a_lat m ≠ 0 := ha_pos.ne'
  have hκδ_ne : κ * δ ≠ 0 := (mul_pos hκ hδ).ne'
  dsimp only [u]
  have h1 : (κ * δ)⁻¹ ^ D_tot * (κ * δ / a_lat m) ^ D_tot = (a_lat m)⁻¹ ^ D_tot := by
    rw [← mul_pow]
    congr 1
    field_simp [ha_ne, hκδ_ne]
  calc C_pref * (κ * δ)⁻¹ ^ D_tot * ((κ * δ / a_lat m) ^ D_tot * Real.exp (-(κ * δ / a_lat m)))
      = C_pref * ((κ * δ)⁻¹ ^ D_tot * (κ * δ / a_lat m) ^ D_tot *
          Real.exp (-(κ * δ / a_lat m))) := by ring
    _ = C_pref * ((a_lat m)⁻¹ ^ D_tot * Real.exp (-(κ * δ / a_lat m))) := by rw [h1]

/-- **ROB4a (`latticeMixedSiteCorr_shell_bound_of_multipole_polymer`):**
    Parametric multi-channel `offDiagShell4D` bound for `k ≥ 2` centered local observables rescaled
    by `c i * (a_lat m)⁻¹ ^ (D i)` along any dyadic schedule `a_lat m = a₀ / 2^m` (`0 < a₀`) with
    growing box `(N_lat m : ℝ) * a_lat m → +∞`:
    Whenever on pairwise `SiteNear4D`-disjoint cells the bare centered `k`-point expectation is
    bounded by the localized multipole factor `(∏ i, C_loc i * (a_lat m / δ)^(D i)) * (k!)^2` plus a
    spanning-polymer tail `C_span * exp(-(κ * δ / a_lat m))` (`0 < κ`), the `a_lat(m)` powers cancel
    identically and the rescaled mixed correlation satisfies for `∀ᶠ m in atTop`:
    `|latticeMixedSiteCorr ... y| ≤ (∏ i, |c i| * C_loc i) * (k!)^2 * δ^(-(∑ i, (D i : ℤ))) + 1`. -/
theorem latticeMixedSiteCorr_shell_bound_of_multipole_polymer
    (s : G → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (r_loc : ℕ → ℕ)
    {a₀ κ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {k : ℕ} (c C_loc : Fin k → ℝ)
    (D : Fin k → ℕ)
    (ψ : ∀ m : ℕ, Fin k → Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (C_span : ℝ)
    (hbnd : ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (N_lat m)),
      (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) (σ i) z →
        ¬ SiteNear4D (cube4 (N_lat m)) (r_loc m) (σ j) z) →
      (∀ i j : Fin k, i ≠ j →
        δ / 3 ≤ a_lat m * (torusInfDist (N_lat m) (σ i) (σ j) : ℝ)) →
      |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U)| ≤
        (∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) * (Nat.factorial k : ℝ) ^ 2 +
          C_span * Real.exp (-(κ * δ / a_lat m))) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) k
          (fun i ↦ centredShiftScale s (c i * (a_lat m)⁻¹ ^ (D i))
            (β_lat m) (cube4 (N_lat m)) (ψ m i)) y| ≤
        (∏ i : Fin k, |c i| * C_loc i) * (Nat.factorial k : ℝ) ^ 2 *
          δ ^ (-(∑ i : Fin k, (D i : ℤ))) + 1 := by
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)
    have hm := (tendsto_const_nhds (x := a₀)).mul hinv
    rw [mul_zero] at hm
    exact hm.congr fun m ↦ by dsimp only [Function.comp]; rw [ha m, div_eq_mul_inv]
  have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    N_lat r_loc a_lat ha_pos ha_zero hr_zero hIR k hδ
  set D_tot : ℕ := ∑ i : Fin k, D i
  set C_p : ℝ := (∏ i : Fin k, |c i|) * C_span
  have hspan_zero := spanning_polymer_crushes_arbitrary_dim_scale ha₀ hκ hδ ha C_p D_tot
  have hev_span : ∀ᶠ m : ℕ in atTop,
      C_p * ((a_lat m)⁻¹ ^ D_tot * Real.exp (-(κ * δ / a_lat m))) ≤ 1 :=
    (hspan_zero.eventually (eventually_le_nhds one_pos))
  filter_upwards [hev_disj, hbnd, hev_span] with m hm_disj hm_bnd hm_sp y hy_sh hy_bl
  have hdisj_y := (hm_disj y hy_sh hy_bl).2.1
  have hsep_y := (hm_disj y hy_sh hy_bl).2.2
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  rw [prod_centredShiftScale_scale_pull s (β_lat m) (cube4 (N_lat m)) _ (ψ m) _, abs_mul]
  have hcore := hm_bnd (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) k y i)) hdisj_y hsep_y
  have ha_m_pos := ha_pos m
  have ha_m_ne : a_lat m ≠ 0 := ha_m_pos.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hscale_abs : |∏ i : Fin k, c i * (a_lat m)⁻¹ ^ (D i)| =
      (∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot := by
    rw [Finset.abs_prod]
    have hfac : ∀ i : Fin k, |c i * (a_lat m)⁻¹ ^ (D i)| = |c i| * (a_lat m)⁻¹ ^ (D i) := by
      intro i
      rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ha_m_pos) _)]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib]
    congr 1
    dsimp [D_tot]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ih]
  have hloc_cancel : ((∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot) *
      ((∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) * (Nat.factorial k : ℝ) ^ 2) =
      (∏ i : Fin k, |c i| * C_loc i) * (Nat.factorial k : ℝ) ^ 2 *
        δ ^ (-(∑ i : Fin k, (D i : ℤ))) := by
    have hcomb : (∏ i : Fin k, |c i|) * ((a_lat m)⁻¹ ^ D_tot *
          ∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) =
        ∏ i : Fin k, |c i| * C_loc i * δ ^ (-(D i : ℤ)) := by
      have hp1 : (a_lat m)⁻¹ ^ D_tot = ∏ i : Fin k, (a_lat m)⁻¹ ^ (D i) := by
        dsimp [D_tot]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, ih]
      rw [hp1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have haD_ne : (a_lat m) ^ (D i) ≠ 0 := pow_ne_zero _ ha_m_ne
      calc |c i| * ((a_lat m)⁻¹ ^ (D i) * (C_loc i * (a_lat m / δ) ^ (D i)))
          = |c i| * C_loc i * (((a_lat m) ^ (D i))⁻¹ * (a_lat m) ^ (D i)) * (δ ^ (D i))⁻¹ := by
              rw [inv_pow, div_pow, div_eq_mul_inv]; ring
        _ = |c i| * C_loc i * δ ^ (-(D i : ℤ)) := by
              rw [inv_mul_cancel₀ haD_ne, mul_one, _root_.zpow_neg, zpow_natCast]
    have hδ_prod : (∏ i : Fin k, |c i| * C_loc i * δ ^ (-(D i : ℤ))) =
        (∏ i : Fin k, |c i| * C_loc i) * δ ^ (-(∑ i : Fin k, (D i : ℤ))) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hzsum : ∀ s : Finset (Fin k),
          (∏ i ∈ s, δ ^ (-(D i : ℤ))) = δ ^ (-(∑ i ∈ s, (D i : ℤ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, neg_add, zpow_add₀ hδ_ne, ih]
      exact hzsum Finset.univ
    calc ((∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot) *
          ((∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) * (Nat.factorial k : ℝ) ^ 2)
        = ((∏ i : Fin k, |c i|) * ((a_lat m)⁻¹ ^ D_tot *
            ∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i))) * (Nat.factorial k : ℝ) ^ 2 := by ring
      _ = (∏ i : Fin k, |c i| * C_loc i * δ ^ (-(D i : ℤ))) * (Nat.factorial k : ℝ) ^ 2 := by
          rw [hcomb]
      _ = (∏ i : Fin k, |c i| * C_loc i) * (Nat.factorial k : ℝ) ^ 2 *
            δ ^ (-(∑ i : Fin k, (D i : ℤ))) := by
          rw [hδ_prod]; ring
  rw [hscale_abs]
  have hsc_nn : 0 ≤ (∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) (pow_nonneg (inv_nonneg.mpr ha_m_pos.le) _)
  calc ((∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot) *
        |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k, centred s (β_lat m) (cube4 (N_lat m)) (ψ m i) _ U)|
      ≤ ((∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot) *
          ((∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) * (Nat.factorial k : ℝ) ^ 2 +
            C_span * Real.exp (-(κ * δ / a_lat m))) :=
        mul_le_mul_of_nonneg_left hcore hsc_nn
    _ = ((∏ i : Fin k, |c i|) * (a_lat m)⁻¹ ^ D_tot) *
          ((∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (D i)) * (Nat.factorial k : ℝ) ^ 2) +
        C_p * ((a_lat m)⁻¹ ^ D_tot * Real.exp (-(κ * δ / a_lat m))) := by
        dsimp [C_p]; ring
    _ ≤ (∏ i : Fin k, |c i| * C_loc i) * (Nat.factorial k : ℝ) ^ 2 *
          δ ^ (-(∑ i : Fin k, (D i : ℤ))) + 1 := by
        rw [hloc_cancel]
        linarith

/-- **ROB4b (`latticeMixedSiteCorr_fullChannelIdx4D_shell_bound`):**
    Direct specialization of `latticeMixedSiteCorr_shell_bound_of_multipole_polymer` to tuples
    `αs : Fin k → FullChannelIdx4D` graded by `fullChanDim4D (αs i)` with locality radius bounded by
    `r_max m` (`(r_max m : ℝ) * a_lat m → 0`), ready for `MultiChannelWightmanAndEMT4D` (`JW-1` / `JW-4`). -/
theorem latticeMixedSiteCorr_fullChannelIdx4D_shell_bound
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (r_max : ℕ → ℕ)
    {a₀ κ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r_max m : ℝ) * a_lat m) atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {k : ℕ} (αs : Fin k → FullChannelIdx4D)
    (c C_loc : Fin k → ℝ)
    (ψ : ∀ m : ℕ, Fin k → Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (C_span : ℝ)
    (hbnd : ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (N_lat m)),
      (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_max m) (σ i) z →
        ¬ SiteNear4D (cube4 (N_lat m)) (r_max m) (σ j) z) →
      (∀ i j : Fin k, i ≠ j →
        δ / 3 ≤ a_lat m * (torusInfDist (N_lat m) (σ i) (σ j) : ℝ)) →
      |ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (fun U ↦ ∏ i : Fin k,
            centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (ψ m i) (σ i) U)| ≤
        (∏ i : Fin k, C_loc i * (a_lat m / δ) ^ (fullChanDim4D (αs i))) *
            (Nat.factorial k : ℝ) ^ 2 +
          C_span * Real.exp (-(κ * δ / a_lat m))) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) k
          (fun i ↦ centredShiftScale C.wilsonPlaq
            (c i * (a_lat m)⁻¹ ^ (fullChanDim4D (αs i)))
            (β_lat m) (cube4 (N_lat m)) (ψ m i)) y| ≤
        (∏ i : Fin k, |c i| * C_loc i) * (Nat.factorial k : ℝ) ^ 2 *
          δ ^ (-(∑ i : Fin k, (fullChanDim4D (αs i) : ℤ))) + 1 :=
  latticeMixedSiteCorr_shell_bound_of_multipole_polymer C.wilsonPlaq
    N_lat r_max ha₀ hκ a_lat β_lat ha hr_zero hIR c C_loc
    (fun i ↦ fullChanDim4D (αs i)) ψ hδ C_span hbnd

private lemma siteCorr_aff_centred_scale_pull
    (s : G → ℝ) (Z β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ψ : Site4D N → (Link4D N → G) → ℝ) (k : ℕ) (y : SpacetimeN k) :
    siteCorr s β N a (aff Z (fieldMean s β N ψ) ψ) k y =
      Z ^ k * ymExpect4D G s β N
        (fun U ↦ ∏ i : Fin k, centred s β N ψ (idxSite N (cellIdx a k y i)) U) := by
  unfold siteCorr siteCorrSites
  have hpt : ∀ U : Link4D N → G,
      (∏ i : Fin k, aff Z (fieldMean s β N ψ) ψ (idxSite N (cellIdx a k y i)) U) =
        Z ^ k * (∏ i : Fin k, centred s β N ψ (idxSite N (cellIdx a k y i)) U) := by
    intro U
    have h1 : ∀ i : Fin k, aff Z (fieldMean s β N ψ) ψ (idxSite N (cellIdx a k y i)) U =
        Z * centred s β N ψ (idxSite N (cellIdx a k y i)) U := fun _ ↦ rfl
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hpt]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (Z ^ k) _

private lemma hoffB_from_disjoint_multipole_polymer_core
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R a₀ κ C₀ : ℝ} (hcR : 0 < c_R) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hC₀ : 1 ≤ C₀)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hsplit : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (N_lat m)),
          (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
            SiteNear4D (cube4 (N_lat m)) 1 (σ i) z →
            ¬ SiteNear4D (cube4 (N_lat m)) 1 (σ j) z) →
          (∀ i j : Fin k, i ≠ j →
            δ / 3 ≤ a_lat m * (torusInfDist (N_lat m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin k,
                centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) (σ i) U)| ≤
            c_R ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) +
              C_span * Real.exp (-(κ * δ / a_lat m))) :
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (canonicalCubeScale c_R a_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s)) k y| ≤
          (2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  intro k δ hδ
  have h2C0_ge1 : 1 ≤ 2 * C₀ := by linarith
  have hsh_ge1 : 1 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
    have hnn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
    linarith
  rcases k with _ | k₁
  · refine Eventually.of_forall fun m y _ _ ↦ ?_
    have hz : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (aff (canonicalCubeScale c_R a_lat m)
          (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
          (plaqCubeCellField s)) 0 y = 1 := by
      unfold siteCorr siteCorrSites
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_lat m) (cube4 (N_lat m)) 1
    rw [hz, abs_one]
    simpa using hsh_ge1
  · rcases k₁ with _ | k₂
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have h1 : siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (aff (canonicalCubeScale c_R a_lat m)
            (fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s))
            (plaqCubeCellField s)) 1 y = 0 := by
        unfold siteCorr siteCorrSites
        simp only [Fin.prod_univ_one]
        exact ymExpect4D_centredShiftScale_eq_zero hs (canonicalCubeScale c_R a_lat m)
          (β_lat m) (cube4 (N_lat m))
          (fun z ↦ continuous_plaqCubeCellField hs z)
          (fun z v U ↦ plaqCubeCellField_shift s z v U) _
      rw [h1, abs_zero]
      positivity
    · set r := k₂ + 2
      have hr2 : 2 ≤ r := by omega
      have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
        rw [ha m]; exact div_pos ha₀ (pow_pos zero_lt_two m)
      have ha_zero : Tendsto a_lat atTop (𝓝 0) := by
        have hinv := tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)
        have hm := (tendsto_const_nhds (x := a₀)).mul hinv
        rw [mul_zero] at hm
        exact hm.congr fun m ↦ by dsimp only [Function.comp]; rw [ha m, div_eq_mul_inv]
      have hr_loc_zero : Tendsto (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
        simpa using ha_zero
      have hev_disj := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
        N_lat (fun _ ↦ 1) a_lat ha_pos ha_zero hr_loc_zero hIR r hδ
      obtain ⟨C_span, hev_split⟩ := hsplit r hr2 hδ
      have hcrush := (spanning_polymer_crushes_canonicalCubeScale c_R ha₀ hκ hδ ha r).const_mul C_span
      rw [mul_zero] at hcrush
      set B_target : ℝ := C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3)))
      have hB_pos : 0 < B_target := by
        dsimp [B_target]
        have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
        positivity
      have hev_tail : ∀ᶠ m : ℕ in atTop,
          C_span * (|(canonicalCubeScale c_R a_lat m) ^ r| * Real.exp (-(κ * δ / a_lat m))) ≤ B_target :=
        hcrush.eventually (eventually_le_nhds hB_pos)
      filter_upwards [hev_disj, hev_split, hev_tail] with m hm_disj hm_sp hm_tail y hy_sh hy_bl
      rw [siteCorr_aff_centred_scale_pull s, abs_mul]
      have hZ_pos : 0 < (canonicalCubeScale c_R a_lat m) ^ r :=
        pow_pos ((canonicalCubeScale_pos_and_scaling_algebra hcR ha_pos).1 m) r
      have hcore := hm_sp (fun i ↦ idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) r y i))
        (hm_disj y hy_sh hy_bl).2.1 (hm_disj y hy_sh hy_bl).2.2
      have hmult_id : (canonicalCubeScale c_R a_lat m) ^ r *
          (c_R ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
            (a_lat m) ^ (4 * r) * δ ^ (-(4 * (r : ℤ)))) =
          C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ ^ (-(4 * (r : ℤ))) := by
        have hid := canonicalCubeScale_pow_mul_multipole_eq (c_R := c_R) ha_pos r m
        have hcR_ne : c_R ≠ 0 := hcR.ne'
        calc (canonicalCubeScale c_R a_lat m) ^ r *
              (c_R ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ ^ (-(4 * (r : ℤ))))
            = ((canonicalCubeScale c_R a_lat m) ^ r * (a_lat m) ^ (4 * r)) * c_R ^ r *
                C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ ^ (-(4 * (r : ℤ))) := by ring
          _ = (c_R⁻¹ ^ r * c_R ^ r) * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                δ ^ (-(4 * (r : ℤ))) := by rw [hid]
          _ = C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ ^ (-(4 * (r : ℤ))) := by
              rw [← mul_pow, inv_mul_cancel₀ hcR_ne, one_pow, one_mul]
      have hsh_le := shell_zpow_le_one_add_tempered_shell r hδ
      have hloc_le : C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ ^ (-(4 * (r : ℤ))) ≤ B_target := by
        dsimp [B_target]
        exact mul_le_mul_of_nonneg_left hsh_le (by positivity)
      have h2pow : (2 : ℝ) * C₀ ^ r ≤ (2 * C₀) ^ r := by
        rw [mul_pow]
        have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ one_le_two (by omega)
        exact mul_le_mul_of_nonneg_right h2r (by positivity)
      calc |(canonicalCubeScale c_R a_lat m) ^ r| *
            |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin r,
                centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s) _ U)|
          ≤ |(canonicalCubeScale c_R a_lat m) ^ r| *
              (c_R ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ ^ (-(4 * (r : ℤ))) +
                C_span * Real.exp (-(κ * δ / a_lat m))) :=
            mul_le_mul_of_nonneg_left hcore (abs_nonneg _)
        _ = (canonicalCubeScale c_R a_lat m) ^ r *
              (c_R ^ r * C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 *
                (a_lat m) ^ (4 * r) * δ ^ (-(4 * (r : ℤ)))) +
            C_span * (|(canonicalCubeScale c_R a_lat m) ^ r| * Real.exp (-(κ * δ / a_lat m))) := by
            rw [abs_of_pos hZ_pos]
            ring
        _ = C₀ ^ r * (Nat.factorial r : ℝ) ^ 2 * δ ^ (-(4 * (r : ℤ))) +
            C_span * (|(canonicalCubeScale c_R a_lat m) ^ r| * Real.exp (-(κ * δ / a_lat m))) := by
            rw [hmult_id]
        _ ≤ B_target + B_target := add_le_add hloc_le hm_tail
        _ = (2 * C₀ ^ r) * ((Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3)))) := by
            dsimp [B_target]; ring
        _ ≤ (2 * C₀) ^ r * (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
            have hnn : 0 ≤ (Nat.factorial r : ℝ) ^ 2 * (1 + δ ^ (-(4 * (r : ℤ) + 3))) := by
              positivity
            nlinarith [mul_le_mul_of_nonneg_right h2pow hnn]

/-- **ROB4c (`rescaled_hoffB_carrier_of_disjoint_multipole_polymer`):**
    Given a disjoint-cell `k ≥ 2` multipole-plus-spanning-polymer bound (`hsplit`), transfers it to the
    exact `RS3b` `hoffB` off-diagonal shell bound with constant `2 * C₀` (`1 ≤ 2 * C₀`) across **all**
    `k : ℕ` (`k = 0` and `k = 1` proved without auxiliary hypotheses, `k ≥ 2` via `ROB1b` + `hsplit`)
    for `rescaledCubeField C (canonicalCubeScale c_R a_lat m)` on any `C : CompactNonAbelianGaugeCarrier G d`. -/
theorem rescaled_hoffB_carrier_of_disjoint_multipole_polymer
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R a₀ κ C₀ : ℝ} (hcR : 0 < c_R) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hC₀ : 1 ≤ C₀)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hsplit : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (N_lat m)),
          (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
            SiteNear4D (cube4 (N_lat m)) 1 (σ i) z →
            ¬ SiteNear4D (cube4 (N_lat m)) 1 (σ j) z) →
          (∀ i j : Fin k, i ≠ j →
            δ / 3 ≤ a_lat m * (torusInfDist (N_lat m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin k,
                centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField C.wilsonPlaq) (σ i) U)| ≤
            c_R ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) +
              C_span * Real.exp (-(κ * δ / a_lat m))) :
    1 ≤ 2 * C₀ ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (rescaledCubeField C (canonicalCubeScale c_R a_lat m) (β_lat m)
            (cube4 (N_lat m))) k y| ≤
          (2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨by linarith, hoffB_from_disjoint_multipole_polymer_core C.continuous_wilsonPlaq
    N_lat hcR ha₀ hκ hC₀ a_lat β_lat ha hIR hsplit⟩

/-- **ROB4d (`rescaled_hoffB_faithful_of_disjoint_multipole_polymer`):**
    Exact `FaithfulGaugeCarrier` companion to `ROB4c`: given `hsplit` on `k ≥ 2` disjoint `SiteNear4D`
    cells at macroscopic `δ`-scale periodic-torus distance, establishes the `RS3b` `hoffB` shell bound
    `(2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))` across all `k : ℕ`
    for `faithfulRescaledCubeField F (canonicalCubeScale c_R a_lat m)`. -/
theorem rescaled_hoffB_faithful_of_disjoint_multipole_polymer
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R a₀ κ C₀ : ℝ} (hcR : 0 < c_R) (ha₀ : 0 < a₀) (hκ : 0 < κ) (hC₀ : 1 ≤ C₀)
    (a_lat β_lat : ℕ → ℝ) (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hsplit : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (N_lat m)),
          (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (N_lat m)),
            SiteNear4D (cube4 (N_lat m)) 1 (σ i) z →
            ¬ SiteNear4D (cube4 (N_lat m)) 1 (σ j) z) →
          (∀ i j : Fin k, i ≠ j →
            δ / 3 ≤ a_lat m * (torusInfDist (N_lat m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (fun U ↦ ∏ i : Fin k,
                centred F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
                  (plaqCubeCellField F.wilsonPlaq) (σ i) U)| ≤
            c_R ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (a_lat m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) +
              C_span * Real.exp (-(κ * δ / a_lat m))) :
    1 ≤ 2 * C₀ ∧
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (faithfulRescaledCubeField F (canonicalCubeScale c_R a_lat m) (β_lat m)
            (cube4 (N_lat m))) k y| ≤
          (2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  ⟨by linarith, hoffB_from_disjoint_multipole_polymer_core (continuous_charPlaq G F.rep)
    N_lat hcR ha₀ hκ hC₀ a_lat β_lat ha hIR hsplit⟩

/-- **ROB4e (`rescaled_hoffB_twoLoopSchedule_of_simplyConnected`):**
    Direct instantiation of `ROB4c` along `twoLoopSpacing ℓ_conf M₀`, `twoLoopTorusSide M₀ k_ir`,
    and `kappaBanachUV` for `(G, L : IsCompactConnectedSimpleLieGroup G)` (`c_R = killingRatio L > 0`),
    transferring `hsplit` to the `RS3b` `hoffB` shell bound across all `k : ℕ`. -/
theorem rescaled_hoffB_twoLoopSchedule_of_simplyConnected
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C₀ : ℝ} (hℓ : 0 < ℓ_conf) (hC₀ : 1 ≤ C₀)
    {M₀ : ℕ} [NeZero M₀]
    {k_ir : ℕ → ℕ} (hk_ir : Tendsto k_ir atTop atTop)
    (β_lat : ℕ → ℝ)
    (hsplit : ∀ (k : ℕ), 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ C_span : ℝ,
        ∀ᶠ m : ℕ in atTop, ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide M₀ k_ir m)),
          (∀ i j : Fin k, i ≠ j → ∀ z : Site4D (cube4 (twoLoopTorusSide M₀ k_ir m)),
            SiteNear4D (cube4 (twoLoopTorusSide M₀ k_ir m)) 1 (σ i) z →
            ¬ SiteNear4D (cube4 (twoLoopTorusSide M₀ k_ir m)) 1 (σ j) z) →
          (∀ i j : Fin k, i ≠ j →
            δ / 3 ≤ twoLoopSpacing ℓ_conf M₀ m *
              (torusInfDist (twoLoopTorusSide M₀ k_ir m) (σ i) (σ j) : ℝ)) →
          |ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
              (fun U ↦ ∏ i : Fin k,
                centred L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
                  (plaqCubeCellField L.carrier.wilsonPlaq) (σ i) U)| ≤
            (killingRatio L) ^ k * C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 *
              (twoLoopSpacing ℓ_conf M₀ m) ^ (4 * k) * δ ^ (-(4 * (k : ℤ))) +
              C_span * Real.exp (-(kappaBanachUV * δ / twoLoopSpacing ℓ_conf M₀ m))) :
    ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ k_ir m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))
          (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ k_ir m))) k y| ≤
          (2 * C₀) ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have ha₀ : 0 < ℓ_conf / (M₀ : ℝ) := div_pos hℓ (Nat.cast_pos.mpr hM₀)
  have ha_eq : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ m = (ℓ_conf / (M₀ : ℝ)) / (2 : ℝ) ^ m := by
    intro m
    unfold twoLoopSpacing dyadicConfBase
    push_cast; ring
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hk_ir).2
  exact (rescaled_hoffB_carrier_of_disjoint_multipole_polymer L.carrier
    (twoLoopTorusSide M₀ k_ir) (SimpleLieKillingCasimir4D.killingRatio_pos L)
    ha₀ kappaBanachUV_gt_13_20.2 hC₀ (twoLoopSpacing ℓ_conf M₀) β_lat ha_eq hIR hsplit).2

/-- **ROB4f (`rescaled_hoffB_to_forwardTube_cauchy`):**
    Welds any `(2 * C₀)` `OffDiagLimitLaws` continuum functional `S` (produced by
    `carrier_rescaled_cube_laws_gap_ball_mesh` from `ROB4c`) directly to `OffDiagBumpCompare4D`:
    every word-bump holomorphic kernel `Gn` is `ℂ`-differentiable across `tubeSet m_word 3`,
    uniformly bounded on tube boxes, and satisfies the local Cauchy rate
    `‖Gn ... n p - Gn ... n' p‖ ≤ C_tube * (rad s₀ n + rad s₀ n')`. -/
theorem rescaled_hoffB_to_forwardTube_cauchy
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hlaws : OffDiagLimitLaws (2 * C₀) S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (m_word : ℕ)
    {p₀ : TP m_word} {g₀ : ℝ} (hg₀ : 0 < g₀)
    (hmarg : ∀ j : Fin m_word, Aperanton.MellinGap.eucl (fun k ↦ (p₀.2 j k).im) + g₀ ≤ (p₀.1 j).re) :
    have h2C₀ : 1 ≤ 2 * C₀ := by linarith
    (∀ n : ℕ, DifferentiableOn ℂ (Gn (hlaws.osHyp h2C₀) hs₀ m_word n)
      (Aperanton.MellinGap.tubeSet m_word 3)) ∧
    (∃ C_tube : ℝ, ∀ n n' : ℕ,
      16 * (rad s₀ n + rad s₀ n') ≤ min 1 (g₀ / 16) →
      4 * (rad s₀ n + rad s₀ n') ≤ s₀ →
      ∀ p ∈ Metric.ball p₀ (min 1 (g₀ / 16) / 2),
        ‖Gn (hlaws.osHyp h2C₀) hs₀ m_word n p - Gn (hlaws.osHyp h2C₀) hs₀ m_word n' p‖ ≤
          C_tube * (rad s₀ n + rad s₀ n')) := by
  have h2C₀ : 1 ≤ 2 * C₀ := by linarith
  exact ⟨fun n ↦ Gn_differentiableOn h2C₀ hlaws ho4 hs₀ m_word n,
    norm_Gn_sub_le h2C₀ hlaws ho4 hreal hs₀ m_word hg₀ hmarg⟩

end ParametricMultiChannelAndHoffB

/-!
## Section 5 (`ROB5`): Two-Sided Uncentered `k = 1` and Coincident `δ → 0⁺` Singularity Controls

Both structural hypotheses of `hoffB` — exact vacuum-mean subtraction (`- fieldMean`) and strictly
positive Euclidean point separation (`0 < δ` in `offDiagShell4D k δ`) — are sharp:
1. If vacuum subtraction is omitted on `plaqSiteField` while rescaling by `canonicalCubeScale`,
   `Peristrophe.plaqSiteField_deficit_le` forces the uncentered `k = 1` `siteCorr` along
   `twoLoopBetaSchedule` and `twoLoopSpacing` to diverge to `+∞` (proven with zero `Prop` binders!);
2. As `δ → 0⁺` along `![δ, 0, 0, 0]`, both `δ ^ (-4 : ℤ)` and the continuum short-distance two-point
   kernel `ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] = 48 d_𝔤 / (π⁴ δ⁸)` diverge to `+∞`,
   refuting any separation-independent uniform bound across `δ ∈ (0, ∞)` (zero `Prop` binders!).
-/

section TwoSidedControls

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **ROB5a (`uncentered_plaqSiteField_twoLoop_diverges_zero_prop` — zero `Prop` binders):**
    If `- fieldMean` centering is omitted from `plaqSiteField L.carrier.wilsonPlaq` while rescaling by
    `canonicalCubeScale 1 (twoLoopSpacing 1 1) m` along `twoLoopBetaSchedule G L (2 * oneLoopBetaSlope4D G L) 0`,
    then `Peristrophe.plaqSiteField_deficit_le` forces the uncentered `k = 1` `siteCorr` to tend to `+∞`
    as `m → ∞` (hence no finite uniform bound `B` exists). -/
theorem uncentered_plaqSiteField_twoLoop_diverges_zero_prop
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (x₁ : SpacetimeN 1) :
    let a_lat := twoLoopSpacing 1 1
    let β_lat := twoLoopBetaSchedule G L (2 * oneLoopBetaSlope4D G L) (fun _ ↦ 0)
    let Z_lat := canonicalCubeScale 1 a_lat
    Tendsto
      (fun m : ℕ ↦
        siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (fun y U ↦ Z_lat m * plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁)
      atTop atTop ∧
    ∀ B : ℝ, ¬ ∀ᶠ m : ℕ in atTop,
      |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (fun y U ↦ Z_lat m * plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁| ≤ B := by
  intro a_lat β_lat Z_lat
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hmax : ∀ g : G, L.carrier.wilsonPlaq g ≤ L.carrier.wilsonPlaq 1 := fun g ↦ by
    rw [wilsonPlaq_one L.carrier]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G L.carrier.rep g)
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le (G := G) hs hmax hs1
    (η := (1 / 2 : ℝ)) (by norm_num)
  have hβ_top : Tendsto β_lat atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L le_rfl
      (fun _ ↦ by linarith [(oneLoopSlope_and_dyadicStep_pos G L).1])).2.2
  have hZ_eq : ∀ m : ℕ, Z_lat m = (2 : ℝ) ^ (4 * m) := by
    intro m
    unfold Z_lat canonicalCubeScale a_lat twoLoopSpacing dyadicConfBase
    push_cast
    rw [mul_one, one_div, inv_inv, inv_one, one_mul, ← pow_mul, mul_comm]
  have hZ_top : Tendsto Z_lat atTop atTop := by
    have h16 : Tendsto (fun m : ℕ ↦ ((16 : ℝ) ^ m)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 16)
    refine h16.congr fun m ↦ ?_
    rw [hZ_eq m, pow_mul]
    norm_num
  have hhalf_Z_top : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * Z_lat m) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hZ_top
  have hev_ge : ∀ᶠ m : ℕ in atTop,
      (1 / 2 : ℝ) * Z_lat m ≤
        siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (fun y U ↦ Z_lat m * plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁ := by
    filter_upwards [hβ_top.eventually_ge_atTop β₀] with m hm
    unfold siteCorr siteCorrSites
    simp only [Fin.prod_univ_one]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G L.carrier.wilsonPlaq
      (β_lat m) (cube4 (N_lat m)) (Z_lat m) _]
    set y₀ := idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) 1 x₁ 0)
    have hdef := hβ₀ (β_lat m) hm (cube4 (N_lat m)) y₀
    have hlin : ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (fun U ↦ 1 - plaqSiteField L.carrier.wilsonPlaq y₀ U) =
        1 - ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
          (plaqSiteField L.carrier.wilsonPlaq y₀) := by
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs (β_lat m) (cube4 (N_lat m))
          continuous_const (continuous_plaqSiteField hs y₀),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs (β_lat m) (cube4 (N_lat m)) 1]
    rw [hlin] at hdef
    have hexp_ge : (1 / 2 : ℝ) ≤ ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (plaqSiteField L.carrier.wilsonPlaq y₀) := by linarith
    have hZ_nn : 0 ≤ Z_lat m := by rw [hZ_eq m]; positivity
    nlinarith
  have hdiv : Tendsto
      (fun m : ℕ ↦
        siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (fun y U ↦ Z_lat m * plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁)
      atTop atTop :=
    tendsto_atTop_mono' atTop hev_ge hhalf_Z_top
  refine ⟨hdiv, fun B hB ↦ ?_⟩
  obtain ⟨m₀, hm₁, hm₂⟩ := (hB.and (hdiv.eventually_ge_atTop (max B 0 + 1))).exists
  have hle_abs := le_abs_self (siteCorr L.carrier.wilsonPlaq (β_lat m₀) (cube4 (N_lat m₀))
    (a_lat m₀) (fun y U ↦ Z_lat m₀ * plaqSiteField L.carrier.wilsonPlaq y U) 1 x₁)
  have hB_le : B ≤ max B 0 := le_max_left B 0
  linarith

/-- **ROB5b (`coincident_twoPoint_shell_diverges_at_zero` — zero `Prop` binders):**
    Coincident short-distance `δ → 0⁺` blow-up witness for every `(G, L : IsCompactConnectedSimpleLieGroup G)`:
    1. For every `δ > 0`, `(![0, ![δ, 0, 0, 0]] : SpacetimeN 2) ∈ offDiagShell4D 2 δ` and
       `ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] = 48 * (lieDimOf G L : ℝ) / (Real.pi ^ 4 * δ ^ 8)`;
    2. Both `δ ^ (-4 : ℤ)` and `ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0]` tend to `+∞` as `δ → 0⁺`,
       and no uniform bound `B : ℝ` holds across `δ ∈ Set.Ioi 0`. -/
theorem coincident_twoPoint_shell_diverges_at_zero
    (L : IsCompactConnectedSimpleLieGroup G) :
    (∀ δ : ℝ, 0 < δ →
      (![0, ![δ, 0, 0, 0]] : SpacetimeN 2) ∈ offDiagShell4D 2 δ ∧
      ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] =
        48 * (lieDimOf G L : ℝ) / (Real.pi ^ 4 * δ ^ 8)) ∧
    Tendsto (fun δ : ℝ ↦ δ ^ (-4 : ℤ)) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun δ : ℝ ↦ ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    (∀ B : ℝ, ¬ ∀ δ : ℝ, 0 < δ → ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] ≤ B) := by
  have hd3 : 3 ≤ lieDimOf G L := three_le_finrank_lieTangent L
  have hd_pos : (0 : ℝ) < (lieDimOf G L : ℝ) := by exact_mod_cast (by omega : 0 < lieDimOf G L)
  have hnorm_δ : ∀ δ : ℝ, TraceAmplitude.normSq (![δ, 0, 0, 0] : Spacetime4) = δ ^ 2 := by
    intro δ
    simp [TraceAmplitude.normSq, Fin.sum_univ_four]
    ring
  have hsh_and_eq : ∀ δ : ℝ, 0 < δ →
      (![0, ![δ, 0, 0, 0]] : SpacetimeN 2) ∈ offDiagShell4D 2 δ ∧
      ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0] =
        48 * (lieDimOf G L : ℝ) / (Real.pi ^ 4 * δ ^ 8) := by
    intro δ hδ
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [euclidNormSq4_eq]
        simp [Fin.sum_univ_four]
      · rw [euclidNormSq4_eq]
        simp [Fin.sum_univ_four]
      · exact (hij rfl).elim
    · have hnz : TraceAmplitude.normSq (![δ, 0, 0, 0] : Spacetime4) ≠ 0 := by
        rw [hnorm_δ δ]; exact pow_ne_zero 2 hδ.ne'
      rw [ymFreeTwoPoint_eq (lieDimOf G L) hnz, hnorm_δ δ]
      ring_nf
  have hinv_top : Tendsto (fun δ : ℝ ↦ δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hm4 : Tendsto (fun δ : ℝ ↦ δ ^ (-4 : ℤ)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hp4 : Tendsto (fun δ : ℝ ↦ (δ⁻¹) ^ 4) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hinv_top
    refine hp4.congr fun δ ↦ ?_
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by decide, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hm8 : Tendsto (fun δ : ℝ ↦ ymFreeTwoPoint (lieDimOf G L) ![δ, 0, 0, 0])
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hp8 : Tendsto (fun δ : ℝ ↦ (48 * (lieDimOf G L : ℝ) / Real.pi ^ 4) * (δ⁻¹) ^ 8)
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp hinv_top)
    refine hp8.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [(hsh_and_eq δ hδ).2, inv_pow]
    ring
  refine ⟨hsh_and_eq, hm4, hm8, fun B hall ↦ ?_⟩
  have hev := (hm8.eventually_gt_atTop B).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  obtain ⟨δ₀, hgt, hδ₀⟩ := hev.exists
  linarith [hall δ₀ hδ₀]

end TwoSidedControls

end

end Aperanton.RescaledOffDiagShellBound4D

#print axioms Aperanton.RescaledOffDiagShellBound4D.siteNear4D_idxSite_cellIdx_disjoint_of_offDiagShell4D
#print axioms Aperanton.RescaledOffDiagShellBound4D.eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
#print axioms Aperanton.RescaledOffDiagShellBound4D.faithfulRescaledCubeField_ofSimpleLieGroup_eq
#print axioms Aperanton.RescaledOffDiagShellBound4D.siteCorr_rescaledCubeField_zero_and_one
#print axioms Aperanton.RescaledOffDiagShellBound4D.siteCorr_faithfulRescaledCubeField_zero_and_one
#print axioms Aperanton.RescaledOffDiagShellBound4D.faithful_cube_rescaled_laws_and_variance
#print axioms Aperanton.RescaledOffDiagShellBound4D.latticeMixedSiteCorr_zero_and_one_centred
#print axioms Aperanton.RescaledOffDiagShellBound4D.wilsonPlaq_quadratic_frob_coercivity
#print axioms Aperanton.RescaledOffDiagShellBound4D.evenBox_largeField_frob_tail_and_polymer_crush
#print axioms Aperanton.RescaledOffDiagShellBound4D.ymExpect4D_stapled_prod_split
#print axioms Aperanton.RescaledOffDiagShellBound4D.latticeMixedSiteCorr_shell_bound_of_multipole_polymer
#print axioms Aperanton.RescaledOffDiagShellBound4D.latticeMixedSiteCorr_fullChannelIdx4D_shell_bound
#print axioms Aperanton.RescaledOffDiagShellBound4D.rescaled_hoffB_carrier_of_disjoint_multipole_polymer
#print axioms Aperanton.RescaledOffDiagShellBound4D.rescaled_hoffB_faithful_of_disjoint_multipole_polymer
#print axioms Aperanton.RescaledOffDiagShellBound4D.rescaled_hoffB_twoLoopSchedule_of_simplyConnected
#print axioms Aperanton.RescaledOffDiagShellBound4D.rescaled_hoffB_to_forwardTube_cauchy
#print axioms Aperanton.RescaledOffDiagShellBound4D.uncentered_plaqSiteField_twoLoop_diverges_zero_prop
#print axioms Aperanton.RescaledOffDiagShellBound4D.coincident_twoPoint_shell_diverges_at_zero
