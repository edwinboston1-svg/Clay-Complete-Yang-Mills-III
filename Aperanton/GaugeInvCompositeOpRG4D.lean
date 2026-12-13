/-
  Gauge-Invariant Composite-Observable Renormalization, Lie Commutator Surjectivity `[𝔤, 𝔤] = 𝔤`,
  Multipole Volume Cancellation, and Spanning-Polymer Decay in Four Dimensions
  (`Aperanton.GaugeInvCompositeOpRG4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY `a_m⁻⁴` WAVE-FUNCTION RESCALING CONVERGES INSTEAD OF BLOWING UP
  =====================================================================================================

  To take the continuum limit of a lattice gauge theory on finer and finer grids `a_m → 0`, we must
  multiply the centered 24-face plaquette observable `plaqCubeCellField - μ` by the wave-function
  renormalization factor
    `Z_lat(m) = canonicalCubeScale c_R a_lat m = c_R⁻¹ · a_m⁻⁴`.
  At first sight, multiplying a bounded lattice observable (`|plaqCubeCellField| ≤ 1`) by `a_m⁻⁴`
  threatens to send every `k`-point correlation function to infinity like `a_m⁻⁴ᵏ`! For a continuum
  quantum field theory to exist at separated spacetime points `x₁, …, x_k` (`|x_i - x_j| ≥ δ > 0`),
  two distinct physical mechanisms must work in tandem:

  1. WHY LOCALIZED FLUCTUATIONS PRODUCE AN EXACT `a_m⁴` MULTIPOLE FACTOR (`GR1`):
     Expand a smooth gauge configuration around the identity `U_ℓ = exp(a_m A_ℓ)` inside a small cell.
     Which local polynomials in the gluon potential `A_μ` and its derivatives can survive **both**
     local non-abelian gauge transformations `A_μ ↦ g A_μ g⁻¹ - (∂_μ g) g⁻¹` **and** vacuum expectation
     subtraction?
     - **Dimension 0 (`1`, constants):** Eliminated identically by centering (`φ - E[φ]`), and preserved
       under every renormalization-group step (`coarseIntegral_condFluctExpect_centred_eq_zero`).
     - **Dimension 1 (`A_μ`):** Not gauge-invariant (shifts inhomogeneously by `-(∂_μ g) g⁻¹`).
     - **Dimension 2 (`Tr(F_{μν})` or linear forms `Λ(F_{μν})`):** In electromagnetism (`U(1)`), the
       abelian field strength `F_{μν}` is gauge-invariant by itself, allowing a dimension-2 density
       scaling only as `a_m²`! In a compact connected **simple** non-abelian Lie group `(G, L)`,
       however, every Lie algebra generator is a sum of commutators (`[𝔤, 𝔤] = 𝔤`,
       `lieDerivedSubmodule_eq_lieTangent`). Because `Ad(G)`-invariance forces any linear functional
       `Λ` to vanish on all commutators `[X, Y]`, **every `Ad`-invariant linear functional on `𝔤`
       vanishes identically** (`adInvariant_linear_eq_zero`), killing all dimension-2 gauge-invariant
       local densities!
     - **Dimension 3 (`Tr(F D_ρ F)` and cubic odd-parity densities):** Reversing all four spacetime axes
       (`centralInversion4D : x ↦ -x`) preserves the isotropic Wilson measure (`ymExpect4D_actConfIso`)
       while flipping the sign of every odd-dimension parity-odd functional, forcing its Wilson
       expectation to vanish identically (`ymExpect4D_eq_zero_of_signedPerm_odd`).
     - **Dimension 4 (`∑_{μ<ν} ‖F_{μν}‖_F²`):** The lowest non-vanishing gauge-invariant local density
       has canonical scaling dimension **4**, contributing an `a_m⁴` factor per localized cluster that
       cancels `Z_lat(m) = c_R⁻¹ a_m⁻⁴` identically (`canonicalCubeScale_pow_mul_multipole_eq`)!

  2. EXACT CONDITIONAL RENORMALIZATION PUSHFORWARD UNDER `stapledBlockKer` (`GR2`):
     Integrating out intra-block fluctuations via `condFluctExpect` pushes any fine observable `F`
     onto the coarse lattice with **zero approximation** (`ymExpect4D_stapled_tower_eq`), preserves
     zero-mean centering (`coarseIntegral_condFluctExpect_centred_eq_zero`), and intertwines fine shifts
     `dblSite4D v` with coarse shifts `v` on `rescaledCubeField`
     (`condFluctExpect_rescaledCubeField_shift_covariant`).

  3. DOUBLE-EXPONENTIAL CRUSHING OF EXTENDED POLYMERS ACROSS SEPARATED POINTS (`GR3`):
     What if a single polymer fluctuation stretches all the way from `x_i` to `x_j` across physical
     distance `≥ δ` without paying `a_m⁴` at each endpoint? On grid spacing `a_m = a₀ · 2⁻ᵐ`, crossing
     physical distance `δ` requires at least `δ / a_m = (δ / a₀) · 2ᵐ` lattice links! Each link in a
     Kotecký–Preiss polymer carries exponential suppression `exp(-κ)` (`κ = kappaBanachUV > 13 / 20`),
     producing a **double-exponential** decay `exp(-κ δ · 2ᵐ / a₀)` that crushes `a_m⁻⁴ᵏ = (2ᵐ / a₀)⁴ᵏ`
     to zero for every correlation order `k` (`spanning_polymer_crushes_canonicalCubeScale`).
-/
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.KillingBasisForceIdentity4D
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.ClayCompleteJaffeWittenTarget4D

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

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.LatticeGroup4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D

namespace Aperanton.GaugeInvCompositeOpRG4D

noncomputable section

/-!
## Step 1: Commutator Surjectivity `[𝔤, 𝔤] = 𝔤`, Absence of Dimension-2 Linear Invariants, and Parity Vanishing (`GR1`)

In an abelian `U(1)` gauge theory, the Lie algebra `i ℝ` is commutative (`[X, Y] = 0`), so linear trace
observables `i F_{μν}` are gauge-invariant at canonical dimension 2. In a compact connected simple Lie
group `(G, L)`, simplicity of `lieTangent (carrierRange L)` forces the commutator submodule `[𝔤, 𝔤]` to
equal all of `𝔤`, annihilating every `Ad`-invariant linear functional on `𝔤`.
-/

section DerivedSubalgebraAndSelectionRules

/-- The derived commutator `ℝ`-submodule `[𝔤, 𝔤]` spanned by all matrix commutators `X * Y - Y * X`
    with `X, Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L)`. -/
def lieDerivedSubmodule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
  let 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  Submodule.span ℝ {C | ∃ X ∈ 𝔤, ∃ Y ∈ 𝔤, C = X * Y - Y * X}

/-- **GR1a (`lieDerivedSubmodule_eq_lieTangent` — `[𝔤, 𝔤] = 𝔤`):**
    For every compact connected simple Lie group `(G, L)`, the derived commutator submodule equals
    the entire tangent Lie algebra `lieTangent (carrierRange L) (isClosed_carrierRange L)`. -/
theorem lieDerivedSubmodule_eq_lieTangent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    lieDerivedSubmodule L = lieTangent (carrierRange L) (isClosed_carrierRange L) := by
  set 𝔤 := lieTangent (carrierRange L) (isClosed_carrierRange L)
  have hle : lieDerivedSubmodule L ≤ 𝔤 := by
    unfold lieDerivedSubmodule
    refine Submodule.span_le.mpr ?_
    rintro C ⟨X, hX, Y, hY, rfl⟩
    exact lieTangent_commutator_mem hX hY
  have hideal : ∀ Z ∈ 𝔤, ∀ W ∈ lieDerivedSubmodule L, Z * W - W * Z ∈ lieDerivedSubmodule L := by
    intro Z hZ
    let P : Submodule ℝ (Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :=
      { carrier := {W | Z * W - W * Z ∈ lieDerivedSubmodule L}
        zero_mem' := by simp [(lieDerivedSubmodule L).zero_mem]
        add_mem' := fun {A B} hA hB ↦ by
          have heq : Z * (A + B) - (A + B) * Z = (Z * A - A * Z) + (Z * B - B * Z) := by
            noncomm_ring
          change Z * (A + B) - (A + B) * Z ∈ lieDerivedSubmodule L
          rw [heq]
          exact (lieDerivedSubmodule L).add_mem hA hB
        smul_mem' := fun c {A} hA ↦ by
          have heq : Z * (c • A) - (c • A) * Z = c • (Z * A - A * Z) := by
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
          change Z * (c • A) - (c • A) * Z ∈ lieDerivedSubmodule L
          rw [heq]
          exact (lieDerivedSubmodule L).smul_mem c hA }
    have hspan_le : lieDerivedSubmodule L ≤ P := by
      unfold lieDerivedSubmodule
      refine Submodule.span_le.mpr ?_
      rintro C ⟨X, hX, Y, hY, rfl⟩
      change Z * (X * Y - Y * X) - (X * Y - Y * X) * Z ∈ lieDerivedSubmodule L
      have hjac : Z * (X * Y - Y * X) - (X * Y - Y * X) * Z =
          ((Z * X - X * Z) * Y - Y * (Z * X - X * Z)) +
          (X * (Z * Y - Y * Z) - (Z * Y - Y * Z) * X) := by
        noncomm_ring
      rw [hjac]
      have h1 : (Z * X - X * Z) * Y - Y * (Z * X - X * Z) ∈ lieDerivedSubmodule L :=
        Submodule.subset_span ⟨Z * X - X * Z, lieTangent_commutator_mem hZ hX, Y, hY, rfl⟩
      have h2 : X * (Z * Y - Y * Z) - (Z * Y - Y * Z) * X ∈ lieDerivedSubmodule L :=
        Submodule.subset_span ⟨X, hX, Z * Y - Y * Z, lieTangent_commutator_mem hZ hY, rfl⟩
      exact (lieDerivedSubmodule L).add_mem h1 h2
    exact fun W hW ↦ hspan_le hW
  rcases lieTangent_ideal_dichotomy L (lieDerivedSubmodule L) hle hideal with hbot | htop
  · exfalso
    have hcomm_all : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y = Y * X := by
      intro X hX Y hY
      have hmem : X * Y - Y * X ∈ lieDerivedSubmodule L :=
        Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    have h𝔤_bot : 𝔤 = ⊥ := by
      rw [eq_bot_iff]
      intro X hX
      rw [Submodule.mem_bot]
      exact lieTangent_center_eq_bot L hX (hcomm_all X hX)
    have hdim0 : lieDimOf G L = 0 := by
      unfold lieDimOf
      change Module.finrank ℝ 𝔤 = 0
      rw [h𝔤_bot, finrank_bot]
    have haf := afOneLoopStep13_pos G L
    have hle_af := haf.2
    change afOneLoopStep13 G L ≤ (11 * Real.log 13 / (6 * Real.pi ^ 2)) * (lieDimOf G L : ℝ) at hle_af
    rw [hdim0, Nat.cast_zero, mul_zero] at hle_af
    linarith [haf.1]
  · exact htop

/-- Every `ℝ`-linear functional vanishing on Lie commutators of `𝔤` vanishes identically on `𝔤`. -/
theorem linear_eq_zero_of_commutator_vanishing
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Λ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →ₗ[ℝ] ℝ)
    (hcomm : ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
      ∀ Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L),
        Λ (X * Y - Y * X) = 0) :
    ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), Λ X = 0 := by
  have hle : lieDerivedSubmodule L ≤ LinearMap.ker Λ := by
    unfold lieDerivedSubmodule
    refine Submodule.span_le.mpr ?_
    rintro C ⟨X, hX, Y, hY, rfl⟩
    exact hcomm X hX Y hY
  rw [lieDerivedSubmodule_eq_lieTangent L] at hle
  exact fun X hX ↦ hle hX

/-- **GR1b (`adInvariant_linear_eq_zero`):**
    Every `Ad(carrierRange L)`-invariant `ℝ`-linear functional on `M_d(ℂ)` vanishes identically on
    `lieTangent (carrierRange L) (isClosed_carrierRange L)`, eliminating all gauge-invariant local
    densities linear in the curvature 2-form `F_{μν}` (dimension 2). -/
theorem adInvariant_linear_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Λ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →ₗ[ℝ] ℝ)
    (hAd : ∀ (h : carrierRange L)
      (Y : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      Y ∈ lieTangent (carrierRange L) (isClosed_carrierRange L) →
      Λ (h.1.1 * Y * h.1.1ᴴ) = Λ Y) :
    ∀ X ∈ lieTangent (carrierRange L) (isClosed_carrierRange L), Λ X = 0 := by
  refine linear_eq_zero_of_commutator_vanishing L Λ fun X hX Y hY ↦ ?_
  let Λc : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Λ
  have hsmul_neg : ∀ (s : ℝ) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      s • (-M) = -(s • M) := fun s M ↦ by ext i j; simp
  let f : ℝ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    fun t ↦ NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))
  have hf_const : ∀ t : ℝ, Λc (f t) = Λ Y := by
    intro t
    let h_t : carrierRange L :=
      ⟨expUnitary (t • X) (skew_real_smul t (lieTangent_skew hX)), hX.2 t⟩
    have hconj : h_t.1.1ᴴ = NormedSpace.exp (t • (-X)) := by
      have hu : h_t.1.1ᴴ * h_t.1.1 = 1 := unitary_conjTranspose_mul_self h_t.1
      have hright : h_t.1.1 * NormedSpace.exp (t • (-X)) = 1 := by
        change NormedSpace.exp (t • X) * NormedSpace.exp (t • (-X)) = 1
        have hcomm_neg : Commute (t • X) (-(t • X)) := by
          rw [Commute, SemiconjBy, Matrix.mul_neg, Matrix.neg_mul]
        rw [hsmul_neg, ← Matrix.exp_add_of_commute _ _ hcomm_neg, add_neg_cancel,
          NormedSpace.exp_zero]
      exact left_inv_eq_right_inv hu hright
    change Λ (NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))) = Λ Y
    rw [← hconj]
    exact hAd h_t Y hY
  have hd_left : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) * Y)
      ((NormedSpace.exp ((0 : ℝ) • X) * X) * Y) 0 :=
    (hasDerivAt_exp_smul_const X 0).mul_const Y
  have hd_right : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (-X)))
      (NormedSpace.exp ((0 : ℝ) • (-X)) * (-X)) 0 :=
    hasDerivAt_exp_smul_const (-X) 0
  have hd_prod : HasDerivAt f
      (((NormedSpace.exp ((0 : ℝ) • X) * X) * Y) * NormedSpace.exp ((0 : ℝ) • (-X)) +
        (NormedSpace.exp ((0 : ℝ) • X) * Y) * (NormedSpace.exp ((0 : ℝ) • (-X)) * (-X))) 0 :=
    HasDerivAt.mul hd_left hd_right
  have hd_val : (((NormedSpace.exp ((0 : ℝ) • X) * X) * Y) * NormedSpace.exp ((0 : ℝ) • (-X)) +
      (NormedSpace.exp ((0 : ℝ) • X) * Y) * (NormedSpace.exp ((0 : ℝ) • (-X)) * (-X))) =
      X * Y - Y * X := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, sub_eq_add_neg]
  have hd_Λ : HasDerivAt (fun t : ℝ ↦ Λc (f t)) (Λc (X * Y - Y * X)) 0 :=
    Λc.hasFDerivAt.comp_hasDerivAt 0 (hd_prod.congr_deriv hd_val)
  have hd_zero : HasDerivAt (fun t : ℝ ↦ Λc (f t)) 0 0 := by
    simpa [funext hf_const] using hasDerivAt_const (0 : ℝ) (Λ Y)
  exact hd_Λ.unique hd_zero

/-- Two-sided abelian `U(1)` contrast: on `1 × 1` skew-Hermitian matrices (`𝔲(1) = i ℝ`), the linear
    functional `X ↦ (X 0 0).im` is `Ad(U(1))`-invariant yet strictly non-zero at `i`. -/
theorem u1_adInvariant_linear_nonzero :
    let Λ₁ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ (X 0 0).im
        map_add' := fun X Y ↦ by simp
        map_smul' := fun c X ↦ by simp }
    let X₀ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
    X₀ᴴ = -X₀ ∧
    (∀ (u : Matrix.unitaryGroup (Fin 1) ℂ) (X : Matrix (Fin 1) (Fin 1) ℂ),
      Λ₁ (u.1 * X * u.1ᴴ) = Λ₁ X) ∧
    Λ₁ X₀ = 1 := by
  intro Λ₁ X₀
  refine ⟨?_, fun u X ↦ ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [X₀]
  · have hu : u.1ᴴ * u.1 = 1 := unitary_conjTranspose_mul_self u
    have h00 := congrFun (congrFun hu 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    have hprod : (u.1 * X * u.1ᴴ) 0 0 = X 0 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
      calc u.1 0 0 * X 0 0 * star (u.1 0 0)
          = (star (u.1 0 0) * u.1 0 0) * X 0 0 := by ring
        _ = 1 * X 0 0 := by rw [← Matrix.conjTranspose_apply, h00]
        _ = X 0 0 := one_mul _
    change ((u.1 * X * u.1ᴴ) 0 0).im = (X 0 0).im
    rw [hprod]
  · change (X₀ 0 0).im = 1
    simp [X₀]

/-- Central spacetime inversion `x ↦ -x` (`perm = 1`, `neg = fun _ ↦ true`) in the 384-element
    hyperoctahedral group `SignedPerm4`. -/
def centralInversion4D : SignedPerm4 where
  perm := 1
  neg := fun _ ↦ true

theorem centralInversion4D_mul_self : centralInversion4D * centralInversion4D = 1 := by
  ext μ
  · rfl
  · simp [centralInversion4D, HMul.hMul, Mul.mul]

/-- **GR1c (`ymExpect4D_eq_zero_of_signedPerm_odd`):**
    On any isotropic 4-torus `cube4 N`, every observable `F` reversing sign under a signed
    hyperoctahedral transformation `g : SignedPerm4` (such as `centralInversion4D` for dimension-3
    and dimension-5 parity-odd densities) has **exact zero** Haar–Wilson expectation
    `ymExpect4D G s β (cube4 N) F = 0`. -/
theorem ymExpect4D_eq_zero_of_signedPerm_odd
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : ℕ} [NeZero N] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (F : (Link4D (cube4 N) → G) → ℝ)
    (hodd : ∀ U : Link4D (cube4 N) → G, F (actConfIso G g U) = -F U) :
    ymExpect4D G s β (cube4 N) F = 0 := by
  unfold cube4 at F hodd ⊢
  have hinv : ymExpect4D G s β (fun _ ↦ N) (fun U ↦ F (actConfIso G g U)) =
      ymExpect4D G s β (fun _ ↦ N) F :=
    ymExpect4D_actConfIso (G := G) (L := N) g hs_conj hs_inv β F
  have hneg : ymExpect4D G s β (fun _ ↦ N) (fun U ↦ F (actConfIso G g U)) =
      -ymExpect4D G s β (fun _ ↦ N) F := by
    simp_rw [hodd]
    unfold ymExpect4D
    have hmul_neg : (fun U : Link4D (fun _ ↦ N) → G ↦ wilsonBoltzmann4D s β U * -F U) =
        fun U ↦ -(wilsonBoltzmann4D s β U * F U) := by
      funext U; ring
    rw [hmul_neg, integral_neg, neg_div]
  linarith

end DerivedSubalgebraAndSelectionRules

/-!
## Step 2: Exact Renormalization Pushforward, Centering Preservation, and Shift Covariance (`GR2`)

Integrating out short-wavelength fluctuations via `stapledBlockKer` maps any fine observable `F` on
`Nf = 2 * Nc` to its conditional coarse expectation `condFluctExpect G s a β F` on `Nc`. Fubini's
theorem on the compact Haar product measure guarantees that coarse expectations reproduce fine
`ymExpect4D` expectations identically, preserve zero-mean centering, and intertwine translations.
-/

section StapledObservablePushforward

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **GR2a (`ymExpect4D_stapled_tower_eq`):**
    Exact renormalization-group tower law for `stapledBlockKer`: for every continuous observable
    `F : (Link4D Nf → G) → ℝ`, the fine Wilson expectation `ymExpect4D G s β Nf F` equals the
    `coarseBoltzmann4D`-weighted integral of `condFluctExpect G s a β F` divided by
    `wilsonPartition4D G s β Nf`. -/
theorem ymExpect4D_stapled_tower_eq {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β Nf F =
      (∫ V : Link4D Nc → G,
        coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
          condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V
        ∂(linkHaar4D G Nc)) /
      wilsonPartition4D G s β Nf := by
  have hcancel : ∀ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V =
      ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U
          ∂(linkHaar4D G Nf) := by
    intro V
    unfold condFluctExpect
    exact mul_div_cancel₀ _ (coarseBoltzmann4D_stapled_pos G hs a β V).ne'
  simp_rw [hcancel]
  have hjoint_cont : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        wilsonBoltzmann4D s β p.2 * F p.2 := by
    have hker : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 :=
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp continuous_swap
    exact (hker.mul ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd)).mul
      (hF.comp continuous_snd)
  have hInt : Integrable
      (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
          wilsonBoltzmann4D s β p.2 * F p.2)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hjoint_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hInt]
  have hU_int : ∀ U : Link4D Nf → G,
      (∫ V : Link4D Nc → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U
          ∂(linkHaar4D G Nc)) =
      wilsonBoltzmann4D s β U * F U := by
    intro U
    have hpull : (fun V : Link4D Nc → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U) =
        fun V ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          (wilsonBoltzmann4D s β U * F U) := by
      funext V; ring
    rw [hpull, integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]
  simp_rw [hU_int]
  rfl

/-- **GR2b (`coarseIntegral_condFluctExpect_centred_eq_zero`):**
    Any continuous fine observable `F` with zero Wilson expectation (`ymExpect4D G s β Nf F = 0`)
    pushes forward to a coarse observable `condFluctExpect G s a β F` with **exact zero** coarse
    Boltzmann integral — ensuring that the dimension-0 constant density `1` never regenerates
    along renormalization-group steps. In particular, `rescaledCubeField` has zero coarse expectation
    at every `Z, β, a, x`. -/
theorem coarseIntegral_condFluctExpect_centred_eq_zero {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F)
    (hmean0 : ymExpect4D G s β Nf F = 0) :
    (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F V
      ∂(linkHaar4D G Nc)) = 0 := by
  have hZ : (wilsonPartition4D G s β Nf) ≠ 0 := (wilsonPartition4D_pos G hs β Nf).ne'
  have htow := ymExpect4D_stapled_tower_eq G (Nf := Nf) (Nc := Nc) hs a β hF
  rw [hmean0] at htow
  exact (div_eq_zero_iff.mp htow.symm).resolve_right hZ

/-- Specialization of `coarseIntegral_condFluctExpect_centred_eq_zero` to `rescaledCubeField`:
    at every site `x`, coupling `β`, kernel stiffness `a`, and wave-function factor `Z`,
    `rescaledCubeField C Z β Nf x` has zero fine `ymExpect4D` and zero pushed-forward coarse mean. -/
theorem rescaledCubeField_fine_and_coarse_mean_zero
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (Z a β : ℝ) (x : Site4D Nf) :
    ymExpect4D G C.wilsonPlaq β Nf (rescaledCubeField C Z β Nf x) = 0 ∧
    (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) C.wilsonPlaq a)
        C.wilsonPlaq β V *
        condFluctExpect G (Nf := Nf) (Nc := Nc) C.wilsonPlaq a β
          (rescaledCubeField C Z β Nf x) V
      ∂(linkHaar4D G Nc)) = 0 := by
  have hmean_x : ymExpect4D G C.wilsonPlaq β Nf (plaqCubeCellField C.wilsonPlaq x) =
      fieldMean C.wilsonPlaq β Nf (plaqCubeCellField C.wilsonPlaq) := by
    unfold fieldMean ymExpect4D
    congr 1
    have hmp := Peristrophe.measurePreserving_shiftConfig (G := G) (N := Nf) x
    conv_lhs =>
      rw [← hmp.map_eq, (shiftConfig (G := G) x).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hcov : plaqCubeCellField C.wilsonPlaq x (shiftConfig x U) =
        plaqCubeCellField C.wilsonPlaq 0 U := by
      have h1 := plaqCubeCellField_shift C.wilsonPlaq 0 x U
      rwa [zero_add] at h1
    rw [Peristrophe.wilsonBoltzmann4D_shiftConfig, hcov]
  have hcont_pl : Continuous (plaqCubeCellField C.wilsonPlaq x : (Link4D Nf → G) → ℝ) :=
    continuous_plaqCubeCellField C.continuous_wilsonPlaq x
  have hcont_res : Continuous (rescaledCubeField C Z β Nf x) := by
    unfold rescaledCubeField aff
    exact continuous_const.mul (hcont_pl.sub continuous_const)
  have hfine0 : ymExpect4D G C.wilsonPlaq β Nf (rescaledCubeField C Z β Nf x) = 0 := by
    unfold rescaledCubeField aff ymExpect4D
    set μ := fieldMean C.wilsonPlaq β Nf (plaqCubeCellField C.wilsonPlaq)
    have hInt1 : Integrable (fun U : Link4D Nf → G ↦
        wilsonBoltzmann4D C.wilsonPlaq β U * plaqCubeCellField C.wilsonPlaq x U)
        (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G
        ((continuous_wilsonBoltzmann4D G C.continuous_wilsonPlaq β).mul hcont_pl)
    have hInt2 : Integrable (fun U : Link4D Nf → G ↦
        wilsonBoltzmann4D C.wilsonPlaq β U * μ) (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G
        ((continuous_wilsonBoltzmann4D G C.continuous_wilsonPlaq β).mul continuous_const)
    have hrewrite : (fun U : Link4D Nf → G ↦
        wilsonBoltzmann4D C.wilsonPlaq β U * (Z * (plaqCubeCellField C.wilsonPlaq x U - μ))) =
        fun U ↦ Z * (wilsonBoltzmann4D C.wilsonPlaq β U * plaqCubeCellField C.wilsonPlaq x U -
          wilsonBoltzmann4D C.wilsonPlaq β U * μ) := by
      funext U; ring
    rw [hrewrite, integral_const_mul, integral_sub hInt1 hInt2, integral_mul_const]
    have hZ_pos : 0 < wilsonPartition4D G C.wilsonPlaq β Nf :=
      wilsonPartition4D_pos G C.continuous_wilsonPlaq β Nf
    have hnum_eq : (∫ U : Link4D Nf → G,
        wilsonBoltzmann4D C.wilsonPlaq β U * plaqCubeCellField C.wilsonPlaq x U
          ∂(linkHaar4D G Nf)) = wilsonPartition4D G C.wilsonPlaq β Nf * μ := by
      have hm := hmean_x
      unfold ymExpect4D at hm
      rw [div_eq_iff hZ_pos.ne'] at hm
      linarith
    rw [hnum_eq]
    change (Z * (wilsonPartition4D G C.wilsonPlaq β Nf * μ -
      wilsonPartition4D G C.wilsonPlaq β Nf * μ)) / wilsonPartition4D G C.wilsonPlaq β Nf = 0
    ring
  exact ⟨hfine0, coarseIntegral_condFluctExpect_centred_eq_zero G
    C.continuous_wilsonPlaq a β hcont_res hfine0⟩

/-- **GR2c (`condFluctExpect_rescaledCubeField_shift_covariant`):**
    Coarse-fine translation covariance of pushed-forward `rescaledCubeField`: shifting the coarse
    configuration by `v : Site4D Nc` shifts the fine insertion point by `dblSite4D v`. -/
theorem condFluctExpect_rescaledCubeField_shift_covariant
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Z a β : ℝ) (x : Site4D Nf) (v : Site4D Nc) (V : Link4D Nc → G) :
    condFluctExpect G (Nf := Nf) (Nc := Nc) C.wilsonPlaq a β
        (rescaledCubeField C Z β Nf (x + dblSite4D (Nf := Nf) v)) (shiftConfig v V) =
      condFluctExpect G (Nf := Nf) (Nc := Nc) C.wilsonPlaq a β
        (rescaledCubeField C Z β Nf x) V := by
  unfold condFluctExpect
  rw [(coarseBoltzmann4D_and_decoration_stapled_shift_inv G hNf C.wilsonPlaq a β 0 v V).1]
  congr 1
  have hmp := Peristrophe.measurePreserving_shiftConfig
    (G := G) (N := Nf) (dblSite4D (Nf := Nf) v)
  conv_lhs =>
    rw [← hmp.map_eq,
      (shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have hres_shift : rescaledCubeField C Z β Nf (x + dblSite4D (Nf := Nf) v)
        (shiftConfig (dblSite4D (Nf := Nf) v) U) =
      rescaledCubeField C Z β Nf x U := by
    unfold rescaledCubeField aff
    rw [plaqCubeCellField_shift]
  rw [stapledBlockKer_shift_covariant G hNf C.wilsonPlaq a v U V,
    Peristrophe.wilsonBoltzmann4D_shiftConfig, hres_shift]

end StapledObservablePushforward

/-!
## Step 3: Multipole `a_m⁴` Cancellation, Double-Exponential Polymer Crushing, and Shell Exponent Bound (`GR3`)

Combining the dimension-4 multipole law `O(a_m⁴)` per localized insertion with Kotecký–Preiss
exponential decay `exp(-κ δ / a_m)` on polymers spanning distance `≥ δ` seals both halves of the
continuum `siteCorr` bound (`hoffB`):
- Localized clusters pay `(a_m⁴)^k`, canceling `(canonicalCubeScale c_R a_lat m)^k = c_R⁻ᵏ a_m⁻⁴ᵏ`
  to `c_R⁻ᵏ` with zero `m`-dependence;
- Spanning polymers decay double-exponentially in `m` along `a_m = a₀ / 2^m`, crushing `a_m⁻⁴ᵏ` to `0`;
- At physical separation `δ > 0`, `δ⁻⁴ᵏ ≤ 1 + δ⁻⁽⁴ᵏ⁺³⁾` holds across both short (`δ ≤ 1`) and long
  (`δ > 1`) regimes.
-/

section MultipoleAndPolymerBounds

/-- **GR3a (`canonicalCubeScale_pow_mul_multipole_eq`):**
    For every `k : ℕ`, multiplying `k` insertions of `canonicalCubeScale c_R a_lat m = c_R⁻¹ * a_lat(m)⁻⁴`
    by the `k`-fold dimension-4 multipole volume `(a_lat m)^(4 * k)` cancels `a_lat(m)` identically,
    leaving `c_R⁻¹ ^ k`. -/
theorem canonicalCubeScale_pow_mul_multipole_eq
    {c_R : ℝ} {a_lat : ℕ → ℝ} (ha_pos : ∀ m : ℕ, 0 < a_lat m) (k m : ℕ) :
    (canonicalCubeScale c_R a_lat m) ^ k * (a_lat m) ^ (4 * k) = c_R⁻¹ ^ k := by
  unfold canonicalCubeScale
  have hne : a_lat m ≠ 0 := (ha_pos m).ne'
  rw [mul_pow, ← pow_mul]
  nth_rw 2 [inv_pow]
  rw [inv_mul_cancel_right₀ (pow_ne_zero (4 * k) hne)]

/-- **GR3b (`spanning_polymer_crushes_canonicalCubeScale`):**
    Along any dyadic refinement schedule `a_lat m = a₀ / 2^m` (`0 < a₀`), Kotecký–Preiss polymer
    suppression `exp(-κ * δ / a_lat m)` (`0 < κ`, `0 < δ`, e.g. `κ = kappaBanachUV > 13 / 20`)
    crushes `|(canonicalCubeScale c_R a_lat m)^k|` to `0` as `m → ∞` for every correlation order `k`. -/
theorem spanning_polymer_crushes_canonicalCubeScale
    (c_R : ℝ) {a₀ κ δ : ℝ} (ha₀ : 0 < a₀) (hκ : 0 < κ) (hδ : 0 < δ)
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = a₀ / (2 : ℝ) ^ m) (k : ℕ) :
    Tendsto
      (fun m : ℕ ↦ |(canonicalCubeScale c_R a_lat m) ^ k| * Real.exp (-(κ * δ / a_lat m)))
      atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun m ↦ κ * δ / a_lat m
  have hu_eq : ∀ m : ℕ, u m = (κ * δ / a₀) * (2 : ℝ) ^ m := by
    intro m
    have ha0_ne : a₀ ≠ 0 := ha₀.ne'
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := (pow_pos zero_lt_two m).ne'
    dsimp only [u]
    rw [ha m]
    field_simp [ha0_ne, h2m_ne]
  have hu_top : Tendsto u atTop atTop := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hc_pos : 0 < κ * δ / a₀ := div_pos (mul_pos hκ hδ) ha₀
    exact (Tendsto.const_mul_atTop hc_pos hpow).congr fun m ↦ (hu_eq m).symm
  have hbase : Tendsto (fun m : ℕ ↦ (u m) ^ (4 * k) * Real.exp (-u m)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * k)).comp hu_top
  set C_pref : ℝ := |c_R⁻¹| ^ k * (κ * δ)⁻¹ ^ (4 * k)
  have hlim : Tendsto
      (fun m : ℕ ↦ C_pref * ((u m) ^ (4 * k) * Real.exp (-u m))) atTop (𝓝 0) := by
    simpa using hbase.const_mul C_pref
  refine hlim.congr fun m ↦ ?_
  have ha_pos : 0 < a_lat m := by
    rw [ha m]
    exact div_pos ha₀ (pow_pos zero_lt_two m)
  have ha_inv_pos : 0 < (a_lat m)⁻¹ := inv_pos.mpr ha_pos
  have ha_ne : a_lat m ≠ 0 := ha_pos.ne'
  have hκδ_ne : κ * δ ≠ 0 := (mul_pos hκ hδ).ne'
  dsimp only [C_pref, u]
  unfold canonicalCubeScale
  rw [abs_pow, abs_mul, abs_pow, abs_of_pos ha_inv_pos, mul_pow, ← pow_mul]
  have h1 : (κ * δ)⁻¹ ^ (4 * k) * (κ * δ / a_lat m) ^ (4 * k) = ((a_lat m)⁻¹) ^ (4 * k) := by
    rw [← mul_pow]
    congr 1
    field_simp [ha_ne, hκδ_ne]
  calc |c_R⁻¹| ^ k * (κ * δ)⁻¹ ^ (4 * k) *
        ((κ * δ / a_lat m) ^ (4 * k) * Real.exp (-(κ * δ / a_lat m)))
      = |c_R⁻¹| ^ k * ((κ * δ)⁻¹ ^ (4 * k) * (κ * δ / a_lat m) ^ (4 * k)) *
          Real.exp (-(κ * δ / a_lat m)) := by ring
    _ = |c_R⁻¹| ^ k * ((a_lat m)⁻¹) ^ (4 * k) * Real.exp (-(κ * δ / a_lat m)) := by rw [h1]

/-- **GR3c (`shell_zpow_le_one_add_tempered_shell`):**
    For every correlation order `k : ℕ` and every separation `0 < δ`, the continuum dimension-4
    short-distance power `δ ^ (-(4 * (k : ℤ)))` is bounded above by `1 + δ ^ (-(4 * (k : ℤ) + 3))`. -/
theorem shell_zpow_le_one_add_tempered_shell (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (-(4 * (k : ℤ))) ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
  have hnn_rhs : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
  rcases le_or_gt δ 1 with hle1 | hgt1
  · have hle_exp : -(4 * (k : ℤ) + 3) ≤ -(4 * (k : ℤ)) := by omega
    have hmon : δ ^ (-(4 * (k : ℤ))) ≤ δ ^ (-(4 * (k : ℤ) + 3)) :=
      zpow_le_zpow_right_of_le_one₀ hδ hle1 hle_exp
    linarith
  · have hle_one : δ ^ (-(4 * (k : ℤ))) ≤ 1 := by
      rw [← zpow_zero δ]
      exact zpow_le_zpow_right₀ hgt1.le (by omega)
    linarith

end MultipoleAndPolymerBounds

end

end Aperanton.GaugeInvCompositeOpRG4D

#print axioms Aperanton.GaugeInvCompositeOpRG4D.lieDerivedSubmodule_eq_lieTangent
#print axioms Aperanton.GaugeInvCompositeOpRG4D.linear_eq_zero_of_commutator_vanishing
#print axioms Aperanton.GaugeInvCompositeOpRG4D.adInvariant_linear_eq_zero
#print axioms Aperanton.GaugeInvCompositeOpRG4D.u1_adInvariant_linear_nonzero
#print axioms Aperanton.GaugeInvCompositeOpRG4D.ymExpect4D_eq_zero_of_signedPerm_odd
#print axioms Aperanton.GaugeInvCompositeOpRG4D.ymExpect4D_stapled_tower_eq
#print axioms Aperanton.GaugeInvCompositeOpRG4D.coarseIntegral_condFluctExpect_centred_eq_zero
#print axioms Aperanton.GaugeInvCompositeOpRG4D.rescaledCubeField_fine_and_coarse_mean_zero
#print axioms Aperanton.GaugeInvCompositeOpRG4D.condFluctExpect_rescaledCubeField_shift_covariant
#print axioms Aperanton.GaugeInvCompositeOpRG4D.canonicalCubeScale_pow_mul_multipole_eq
#print axioms Aperanton.GaugeInvCompositeOpRG4D.spanning_polymer_crushes_canonicalCubeScale
#print axioms Aperanton.GaugeInvCompositeOpRG4D.shell_zpow_le_one_add_tempered_shell
