/-
  Dimensional Transmutation, the Two-Loop Asymptotic Coupling Schedule, and Non-Shrinking
  Confinement Volumes in Four Dimensions
  (`Aperanton.TwoLoopRescaledSchedule4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW PURE NUMBERS GENERATE A PHYSICAL METERSTICK AND GLUEBALL MASS SCALE
  =====================================================================================================

  At first glance, pure four-dimensional Yang–Mills gauge theory contains a paradox. When we write
  down the classical equations of a non-abelian force field (such as the strong nuclear force carried
  by gluons), the action contains no mass parameter and no built-in length scale — only a dimensionless
  stiffness number `β` (inversely proportional to the squared bare coupling `g₀²`). If the quantum
  theory remained scale-invariant like classical electromagnetism, waves of every wavelength would
  behave identically, gluons would remain massless forever, and no massive glueball states could exist.

  Quantum fluctuations resolve this paradox through **dimensional transmutation**:

  1. VACUUM ANTISCREENING AND LOGARITHMIC RUNNING (`TS1` & `TS2`):
     In a quantum vacuum, pairs of virtual gluons continually pop into and out of existence. Because
     gluons carry non-abelian color charge themselves, short-wavelength gluon loops *antiscreen* color
     sources: probing shorter and shorter distances `a` reveals a weaker effective coupling `g²(a) → 0`,
     meaning a larger lattice stiffness `β(a) → +∞` (*asymptotic freedom*). Conversely, as we zoom out
     toward macroscopic distances, the effective coupling grows until color flux tubes bind into a
     characteristic physical confinement length `ℓ_conf > 0`.

     Instead of specifying a mass in the bare Lagrangian, we specify which stiffness `β_lat(m)` is
     assigned to each finer grid spacing `a_lat(m) = (ℓ_conf / M₀) · 2⁻ᵐ` so that macroscopic physics
     stays fixed as the grid spacing shrinks (`m → ∞`). Integrating the universal two-loop Callan–Symanzik
     beta function yields the asymptotic bare-coupling schedule (`twoLoopBetaSchedule`):
       `β_lat(m) = c₁ ln(1 / (Λ_YM · a_lat(m))) + c₁ · (51 / 121) · ln(ln(1 / (Λ_YM · a_lat(m)))) + δβ(m)`,
     where `c₁ = oneLoopBetaSlope4D G L = (11 / (24 π²)) · killingRatio L > 0` is the parameter-free
     one-loop Gross–Wilczek–Politzer slope, `51 / 121` is the universal Caswell–Jones two-loop ratio
     across every compact simple Lie algebra, and `Λ_YM = (M₀ / ℓ_conf) · exp(-β_cross / c₁) > 0` is the
     dynamically transmuted mass scale anchored at the crossover coupling `β_cross`.

  2. DEFEATING THE FEMTO-UNIVERSE TRAP WHILE GROWING INFINITE SPACETIME (`TS3`):
     In lattice gauge theory there are *two* box sizes that play distinct physical roles:
     - **The confinement reference cell `N_b(m) = 2ᵐ · M₀` (`dyadicConfBase`):**
       As the lattice spacing halves (`a_lat(m) = ℓ_conf / (2ᵐ · M₀)`), the number of lattice steps
       across the physical confinement box doubles so that their product remains **strictly constant**:
         `N_b(m) · a_lat(m) = ℓ_conf`.
       If `N_b(m) · a_lat(m)` were allowed to shrink to zero, the box would squeeze into a perturbative
       "femto-universe" where zero-momentum toron modes destroy confinement (`SS5`). Holding
       `N_b(m) · a_lat(m) = ℓ_conf` keeps the physical confinement meterstick fixed at every UV rung.
     - **The thermodynamic spacetime torus `N_lat(m) = 2 · (2^(k(m)) · N_b(m))` (`twoLoopTorusSide`):**
       Surrounding that fixed physical cell with `k(m) → +∞` infrared spatial/temporal doublings sends
       the total physical torus side to infinity:
         `N_lat(m) · a_lat(m) = 2 · 2^(k(m)) · ℓ_conf → +∞`,
       eliminating finite-volume wrap-around artifacts in the continuum limit.

  3. TRACE-ANOMALY WAVE-FUNCTION RENORMALIZATION AND MASS-GAP CONTRACTION (`TS4` & `TS5`):
     The 24-face hypercube plaquette observable `1 - plaqCubeCellField` measures the bare geometric
     action density `(a_lat(m))⁴ · g₀² (F^{can})₀²`. Because the trace of the energy-momentum tensor
     `Θ ∝ b₀ g₀² (F^{can})₀²` is renormalization-group invariant (zero anomalous dimension, `γ₀ = 0`),
     rescaling the centered lattice field by the canonical fourth-power volume factor
       `Z_lat(m) = canonicalCubeScale c_R a_lat m = c_R⁻¹ · (a_lat(m))⁻⁴`
     absorbs the `a_lat(m)⁴` cell volume without introducing spurious `β_lat(m)` divergences (`RS4`).
     Whenever the confinement cell `N_b(m)` is cold (`swapDefect4D ≤ 1 / 80`), choosing `k(m) ≥ K₀(m)`
     drives the finite-volume overlap defect `(17 / 20)^(2^(k(m))) · |Z_lat(m)|^p → 0` for every
     polynomial order `p`, establishing uniform exponential `MeshContraction` at physical mass gap
     `Δ = ln(20 / 17) / ℓ_conf > 0` across `rescaledCubeFam`.
-/
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.ColdSeedSchedule4D
import Aperanton.ColdBoxHighDimFibreAndSlope4D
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
set_option maxHeartbeats 400000

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.OffDiagGapMesh
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.ColdSeedSchedule4D
open Aperanton.ColdBoxHighDimFibreAndSlope4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.UnboundedCold
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.TraceAmplitude

namespace Aperanton.TwoLoopRescaledSchedule4D

noncomputable section

/-!
## Step 1: One-Loop Dyadic Slope and Dimensional Transmutation of `Λ_YM` (`TS1`)

In four spacetime dimensions, halving the lattice spacing (`a ↦ a / 2`) adds one octave of short-distance
gluon modes. Each dyadic octave increases the inverse coupling `β` at one loop by
`oneLoopDyadicStep4D G L = oneLoopBetaSlope4D G L * log 2 = (11 log 2 / (24 π²)) * killingRatio L > 0`.
Anchoring the running coupling at `β_cross` on the physical confinement cell `a₀ = ℓ_conf / M₀` fixes a
unique positive physical mass scale `transmutedLambdaYM G L ℓ_conf M₀ β_cross > 0`.
-/

section TransmutedScale

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- One-loop bare-coupling shift per dyadic halving `a ↦ a / 2`:
    `oneLoopDyadicStep4D G L = oneLoopBetaSlope4D G L * Real.log 2`. -/
def oneLoopDyadicStep4D : ℝ :=
  oneLoopBetaSlope4D G L * Real.log 2

/-- Strict positivity of `oneLoopBetaSlope4D G L` and `oneLoopDyadicStep4D G L`, together with the
    explicit Killing-ratio formula `(11 * Real.log 2 / (24 * Real.pi ^ 2)) * killingRatio L`. -/
theorem oneLoopSlope_and_dyadicStep_pos :
    0 < oneLoopBetaSlope4D G L ∧
    0 < oneLoopDyadicStep4D G L ∧
    oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L ∧
    oneLoopDyadicStep4D G L = (11 * Real.log 2 / (24 * Real.pi ^ 2)) * killingRatio L := by
  have haf : 0 < afOneLoopStep13 G L := (afOneLoopStep13_pos G L).1
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsl : 0 < oneLoopBetaSlope4D G L := div_pos haf hlog13
  have hdya : 0 < oneLoopDyadicStep4D G L := mul_pos hsl hlog2
  have heq1 : oneLoopBetaSlope4D G L = (11 / (24 * Real.pi ^ 2)) * killingRatio L := by
    unfold oneLoopBetaSlope4D afOneLoopStep13
    have h13ne : Real.log 13 ≠ 0 := hlog13.ne'
    field_simp [h13ne, hpi]
  have heq2 : oneLoopDyadicStep4D G L =
      (11 * Real.log 2 / (24 * Real.pi ^ 2)) * killingRatio L := by
    unfold oneLoopDyadicStep4D
    rw [heq1]
    ring
  exact ⟨hsl, hdya, heq1, heq2⟩

/-- Dyadic lattice step count `N_b(m) = 2^m * M₀` spanning one physical confinement cell `ℓ_conf`. -/
def dyadicConfBase (M₀ m : ℕ) : ℕ :=
  2 ^ m * M₀

theorem dyadicConfBase_pos {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    0 < dyadicConfBase M₀ m :=
  Nat.mul_pos (Nat.two_pow_pos m) hM₀

/-- Physical lattice spacing `a_lat(m) = ℓ_conf / (2^m * M₀)` at UV refinement rung `m`. -/
def twoLoopSpacing (ℓ_conf : ℝ) (M₀ m : ℕ) : ℝ :=
  ℓ_conf / (dyadicConfBase M₀ m : ℝ)

/-- Positivity, halving law, continuum decay `a_lat(m) → 0`, and exact constant confinement-box
    identity `N_b(m) * a_lat(m) = ℓ_conf` (defeating the shrinking-box femto-universe regime). -/
theorem twoLoopSpacing_properties {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    (∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ m) ∧
    (∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m = ℓ_conf) ∧
    (∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ (m + 1) = twoLoopSpacing ℓ_conf M₀ m / 2) ∧
    Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝 0) := by
  have hbase_pos : ∀ m : ℕ, (0 : ℝ) < (dyadicConfBase M₀ m : ℝ) :=
    fun m ↦ Nat.cast_pos.mpr (dyadicConfBase_pos hM₀ m)
  have ha_pos : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₀ m :=
    fun m ↦ div_pos hℓ (hbase_pos m)
  have hprod : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m = ℓ_conf := by
    intro m
    unfold twoLoopSpacing
    exact mul_div_cancel₀ ℓ_conf (hbase_pos m).ne'
  have hhalf : ∀ m : ℕ, twoLoopSpacing ℓ_conf M₀ (m + 1) = twoLoopSpacing ℓ_conf M₀ m / 2 := by
    intro m
    unfold twoLoopSpacing dyadicConfBase
    rw [pow_succ']
    push_cast
    ring
  have htop : Tendsto (fun m : ℕ ↦ (dyadicConfBase M₀ m : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    refine tendsto_atTop_mono (fun m ↦ ?_) hpow
    unfold dyadicConfBase
    push_cast
    nlinarith [pow_pos ( zero_lt_two : (0 : ℝ) < 2) m]
  have hzero : Tendsto (twoLoopSpacing ℓ_conf M₀) atTop (𝓝 0) := by
    have hinv := tendsto_const_nhds (x := ℓ_conf).mul (tendsto_inv_atTop_zero.comp htop)
    rw [mul_zero] at hinv
    exact hinv.congr fun m ↦ (div_eq_mul_inv _ _).symm
  exact ⟨ha_pos, hprod, hhalf, hzero⟩

/-- Dynamically transmuted physical Yang–Mills scale parameter
    `Λ_YM = (M₀ / ℓ_conf) * exp(-β_cross / oneLoopBetaSlope4D G L) > 0`,
    converting the dimensionless crossover coupling `β_cross` at coarse cell spacing `ℓ_conf / M₀`
    into an inverse physical length scale. -/
def transmutedLambdaYM (ℓ_conf : ℝ) (M₀ : ℕ) (β_cross : ℝ) : ℝ :=
  ((M₀ : ℝ) / ℓ_conf) * Real.exp (-β_cross / oneLoopBetaSlope4D G L)

theorem transmutedLambdaYM_pos {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (β_cross : ℝ) :
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross := by
  unfold transmutedLambdaYM
  have hM : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  exact mul_pos (div_pos hM hℓ) (Real.exp_pos _)

/-- Exact logarithmic scaling identity:
    `log(1 / (Λ_YM * a_lat(m))) = β_cross / oneLoopBetaSlope4D G L + m * log 2`.
    Every dyadic refinement step `m ↦ m + 1` increments the dimensionless UV logarithm by `log 2`. -/
theorem log_inv_transmutedLambda_mul_spacing {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (β_cross : ℝ) (m : ℕ) :
    Real.log (1 / (transmutedLambdaYM G L ℓ_conf M₀ β_cross * twoLoopSpacing ℓ_conf M₀ m)) =
      β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2 := by
  have hM : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
  have hM_ne : (M₀ : ℝ) ≠ 0 := hM.ne'
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos zero_lt_two m
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := h2m_pos.ne'
  have hprod : transmutedLambdaYM G L ℓ_conf M₀ β_cross * twoLoopSpacing ℓ_conf M₀ m =
      Real.exp (-β_cross / oneLoopBetaSlope4D G L) / (2 : ℝ) ^ m := by
    unfold transmutedLambdaYM twoLoopSpacing dyadicConfBase
    push_cast
    field_simp [hℓ_ne, hM_ne, h2m_ne]
  have hinv : 1 / (Real.exp (-β_cross / oneLoopBetaSlope4D G L) / (2 : ℝ) ^ m) =
      Real.exp (β_cross / oneLoopBetaSlope4D G L) * (2 : ℝ) ^ m := by
    rw [one_div, inv_div, div_eq_mul_inv, neg_div, Real.exp_neg, inv_inv, mul_comm]
  rw [hprod, hinv, Real.log_mul (Real.exp_pos _).ne' h2m_ne, Real.log_exp, Real.log_pow]

end TransmutedScale

/-!
## Step 2: The Two-Loop Asymptotic Coupling Schedule and Universal `51 / 121` Log-Log Law (`TS2`)

At two loops in perturbation theory, gluon self-interactions accelerate the running coupling via the
Caswell–Jones `log(log(1 / (Λ_YM a)))` correction with universal coefficient ratio
`b₁ / (2 b₀²) = 51 / 121` across every compact simple Lie algebra (`SU(N)`, `Spin(N)`, `Sp(r)`, and
`G₂, F₄, E₆, E₇, E₈`). Including an arbitrary convergent scheme-matching remainder `δβ(m) → 0`
accommodates finite multi-loop renormalization shifts along exact block-spin trajectories while
preserving both one-loop and two-loop short-distance asymptotic-freedom laws along every subsequence.
-/

section TwoLoopSchedule

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- Two-loop asymptotic bare Wilson inverse-coupling schedule:
    `β_lat(m) = β_cross + m * (c₁ * log 2) + c₁ * (51 / 121) * log(β_cross / c₁ + m * log 2) + δβ(m)`,
    where `c₁ = oneLoopBetaSlope4D G L` and `δβ : ℕ → ℝ` is the higher-loop convergent UV remainder. -/
def twoLoopBetaSchedule (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) : ℝ :=
  let c₁ := oneLoopBetaSlope4D G L
  β_cross + (m : ℝ) * (c₁ * Real.log 2) +
    c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m

/-- Whenever `2 * oneLoopBetaSlope4D G L ≤ β_cross` and `-oneLoopBetaSlope4D G L ≤ δβ m`, every rung
    of `twoLoopBetaSchedule` is strictly positive (`0 < β_lat m`), its inner UV logarithm exceeds `2`,
    and if `δβ` is bounded below then `β_lat m → +∞`. -/
theorem twoLoopBetaSchedule_pos_and_tendsto_atTop
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) :
    (∀ m : ℕ, 2 ≤ β_cross / oneLoopBetaSlope4D G L + (m : ℝ) * Real.log 2) ∧
    (∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m) ∧
    Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop := by
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg_ge2 : ∀ m : ℕ, 2 ≤ β_cross / c₁ + (m : ℝ) * Real.log 2 := by
    intro m
    have hdiv : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
    linarith
  have hlog_pos : ∀ m : ℕ, 0 < Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
    fun m ↦ Real.log_pos (lt_of_lt_of_le one_lt_two (harg_ge2 m))
  have hpos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m := by
    intro m
    unfold twoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2loop_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) (hlog_pos m)
    have hlo := hδ_lo m
    linarith
  have hlin_top : Tendsto (fun m : ℕ ↦ c₁ + (m : ℝ) * (c₁ * Real.log 2)) atTop atTop := by
    have hm_top : Tendsto (fun m : ℕ ↦ (m : ℝ) * (c₁ * Real.log 2)) atTop atTop :=
      Tendsto.atTop_mul_const (mul_pos hc₁ hlog2) tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.add_atTop hm_top
  have htop : Tendsto (twoLoopBetaSchedule G L β_cross δβ) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) hlin_top
    unfold twoLoopBetaSchedule
    dsimp only
    have h2loop_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      (mul_pos (mul_pos hc₁ (by norm_num)) (hlog_pos m)).le
    linarith [hδ_lo m]
  exact ⟨harg_ge2, hpos, htop⟩

/-- Exact two-loop Caswell–Jones asymptotic identity and one-loop slope limit along **every**
    strictly increasing subsequence `ν : ℕ → ℕ` (such as the Bolzano–Weierstrass subsequence
    extracted by `groundedYangMills4D_of_rescaledSchedule`), matching both bare-coupling fields of
    `ShortDistanceAsymptoticFreedomClause4D` (`JW-2`). -/
theorem twoLoopBetaSchedule_subseq_asymptotics
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (β_cross : ℝ)
    {δβ : ℕ → ℝ} (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {ν : ℕ → ℕ} (hν : StrictMono ν) :
    let Λ := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
    let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
    Tendsto
      (fun k : ℕ ↦
        β_sub k -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ * a_sub k)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ * a_sub k))))
      atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ β_sub k / Real.log (1 / a_sub k))
      atTop (𝓝 (oneLoopBetaSlope4D G L)) := by
  intro Λ a_sub β_sub
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hr₂ : Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
      (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2) = 51 / 121 :=
    twoLoop_exponent_ymBeta L.quotientDatum.root L.quotientDatum.hvalid
  have h2loop_exact : ∀ k : ℕ,
      β_sub k - c₁ * Real.log (1 / (Λ * a_sub k)) -
        c₁ * (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
          (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
          Real.log (Real.log (1 / (Λ * a_sub k))) = δβ (ν k) := by
    intro k
    dsimp only [β_sub, a_sub, Λ]
    rw [log_inv_transmutedLambda_mul_spacing G L hℓ hM₀ β_cross (ν k), hr₂]
    unfold twoLoopBetaSchedule
    dsimp only
    have hmul : c₁ * (β_cross / c₁ + (ν k : ℝ) * Real.log 2) =
        β_cross + (ν k : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ β_cross hc₁_ne, mul_left_comm]
    rw [hmul]
    ring
  have h_asymp : Tendsto
      (fun k : ℕ ↦
        β_sub k - c₁ * Real.log (1 / (Λ * a_sub k)) -
          c₁ * (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
            (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ * a_sub k))))
      atTop (𝓝 0) :=
    (hδ_zero.comp hν.tendsto_atTop).congr fun k ↦ (h2loop_exact k).symm
  refine ⟨h_asymp, ?_⟩
  have hΛ_pos : 0 < Λ := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have ha_sub_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ ha_props.1 (ν k)
  have ha_sub_zero : Tendsto a_sub atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  have hinv_a_top : Tendsto (fun k : ℕ ↦ 1 / a_sub k) atTop atTop := by
    have hgt : Tendsto a_sub atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_sub_zero, Eventually.of_forall ha_sub_pos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hgt).congr fun k ↦ (one_div _).symm
  have hlog_a_top : Tendsto (fun k : ℕ ↦ Real.log (1 / a_sub k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_a_top
  have hL_eq : ∀ k : ℕ,
      Real.log (1 / (Λ * a_sub k)) = -Real.log Λ + Real.log (1 / a_sub k) := by
    intro k
    rw [one_div, mul_inv, Real.log_mul (inv_pos.mpr hΛ_pos).ne' (inv_pos.mpr (ha_sub_pos k)).ne',
      Real.log_inv, one_div]
  have hL_top : Tendsto (fun k : ℕ ↦ Real.log (1 / (Λ * a_sub k))) atTop atTop := by
    have h := tendsto_const_nhds (x := -Real.log Λ).add_atTop hlog_a_top
    exact h.congr fun k ↦ (hL_eq k).symm
  -- Rewrite `β_sub k / log(1 / a_sub k)` using `h2loop_exact`:
  have hratio_L : Tendsto
      (fun k : ℕ ↦ Real.log (1 / (Λ * a_sub k)) / Real.log (1 / a_sub k))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (-Real.log Λ) * (Real.log (1 / a_sub k))⁻¹)
        atTop (𝓝 ((-Real.log Λ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_a_top)
    rw [mul_zero] at h0
    have h1 : Tendsto (fun k : ℕ ↦ (-Real.log Λ) * (Real.log (1 / a_sub k))⁻¹ + 1)
        atTop (𝓝 (0 + 1)) :=
      h0.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hlog_a_top.eventually_gt_atTop 0] with k hk
    rw [hL_eq k, add_div, div_self hk.ne']
    ring
  have hll_div_L : Tendsto
      (fun k : ℕ ↦ Real.log (Real.log (1 / (Λ * a_sub k))) / Real.log (1 / (Λ * a_sub k)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hbase.comp hL_top
  have hll_div_a : Tendsto
      (fun k : ℕ ↦ Real.log (Real.log (1 / (Λ * a_sub k))) / Real.log (1 / a_sub k))
      atTop (𝓝 0) := by
    have hprod := hll_div_L.mul hratio_L
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 0, hlog_a_top.eventually_gt_atTop 0] with k hLk hak
    field_simp [hLk.ne', hak.ne']
  have hδ_div_a : Tendsto (fun k : ℕ ↦ δβ (ν k) / Real.log (1 / a_sub k)) atTop (𝓝 0) := by
    have h := (hδ_zero.comp hν.tendsto_atTop).mul (tendsto_inv_atTop_zero.comp hlog_a_top)
    rw [mul_zero] at h
    exact h.congr fun k ↦ (div_eq_mul_inv _ _).symm
  have hcomb : Tendsto
      (fun k : ℕ ↦
        c₁ * (Real.log (1 / (Λ * a_sub k)) / Real.log (1 / a_sub k)) +
        (c₁ * (51 / 121 : ℝ)) *
          (Real.log (Real.log (1 / (Λ * a_sub k))) / Real.log (1 / a_sub k)) +
        δβ (ν k) / Real.log (1 / a_sub k))
      atTop (𝓝 (c₁ * 1 + (c₁ * (51 / 121 : ℝ)) * 0 + 0)) :=
    ((hratio_L.const_mul c₁).add (hll_div_a.const_mul (c₁ * (51 / 121 : ℝ)))).add hδ_div_a
  have hsimp_lim : c₁ * 1 + (c₁ * (51 / 121 : ℝ)) * 0 + 0 = c₁ := by ring
  rw [hsimp_lim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hlog_a_top.eventually_gt_atTop 0] with k hak
  have hak_ne : Real.log (1 / a_sub k) ≠ 0 := hak.ne'
  have hβ_id : β_sub k =
      c₁ * Real.log (1 / (Λ * a_sub k)) +
        c₁ * (51 / 121 : ℝ) * Real.log (Real.log (1 / (Λ * a_sub k))) + δβ (ν k) := by
    have hex := h2loop_exact k
    rw [hr₂] at hex
    linarith
  rw [hβ_id]
  field_simp [hak_ne]

end TwoLoopSchedule

/-!
## Step 3: Thermodynamic Torus Schedule and Physical Mass-Gap Contraction (`TS3`–`TS5`)

To avoid both finite-volume artifacts and reflection-positivity parity obstructions, the full lattice
torus side is `twoLoopTorusSide M₀ k m = 2 * (2^(k m) * dyadicConfBase M₀ m)`. It is manifestly positive
and even for every `m`, grows to infinite physical size `(N_lat m : ℝ) * a_lat m = 2 * 2^(k m) * ℓ_conf → +∞`
whenever `k m → +∞`, and yields exponential Osterwalder–Schrader `MeshContraction` at rate
`log(20 / 17) / ℓ_conf > 0` whenever the base confinement cell `dyadicConfBase M₀ m` is cold.
-/

section TorusAndMeshContraction

/-- Even thermodynamic torus side `N_lat(m) = 2 * (2^(k m) * (2^m * M₀))` wrapping `k(m)` infrared
    doublings around the physical confinement cell `dyadicConfBase M₀ m`. -/
def twoLoopTorusSide (M₀ : ℕ) (k : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * (2 ^ k m * dyadicConfBase M₀ m)

theorem twoLoopTorusSide_pos {M₀ : ℕ} (hM₀ : 0 < M₀) (k : ℕ → ℕ) (m : ℕ) :
    0 < twoLoopTorusSide M₀ k m :=
  Nat.mul_pos two_pos (Nat.mul_pos (Nat.two_pow_pos (k m)) (dyadicConfBase_pos hM₀ m))

instance instNeZeroTwoLoopTorusSide {M₀ : ℕ} [NeZero M₀] (k : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₀ k m) :=
  ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) k m).ne'⟩

theorem twoLoopTorusSide_even (M₀ : ℕ) (k : ℕ → ℕ) (m : ℕ) :
    Even (twoLoopTorusSide M₀ k m) :=
  ⟨2 ^ k m * dyadicConfBase M₀ m, by unfold twoLoopTorusSide; ring⟩

/-- Exact physical box length `(N_lat m : ℝ) * a_lat m = 2 * 2^(k m) * ℓ_conf`, tending to `+∞`
    whenever `k m → +∞`. -/
theorem twoLoopTorusSide_physical_ir {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    (∀ m : ℕ, (twoLoopTorusSide M₀ k m : ℝ) * twoLoopSpacing ℓ_conf M₀ m =
      2 * (2 : ℝ) ^ k m * ℓ_conf) ∧
    Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₀ k m : ℝ) * twoLoopSpacing ℓ_conf M₀ m)
      atTop atTop := by
  have hprod_base := (twoLoopSpacing_properties hℓ hM₀).2.1
  have hid : ∀ m : ℕ, (twoLoopTorusSide M₀ k m : ℝ) * twoLoopSpacing ℓ_conf M₀ m =
      2 * (2 : ℝ) ^ k m * ℓ_conf := by
    intro m
    unfold twoLoopTorusSide
    push_cast
    calc (2 * ((2 : ℝ) ^ k m * (dyadicConfBase M₀ m : ℝ))) * twoLoopSpacing ℓ_conf M₀ m
        = 2 * (2 : ℝ) ^ k m * ((dyadicConfBase M₀ m : ℝ) * twoLoopSpacing ℓ_conf M₀ m) := by ring
      _ = 2 * (2 : ℝ) ^ k m * ℓ_conf := by rw [hprod_base m]
  have hpow_top : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ k m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hk
  have hir : Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ k m * ℓ_conf) atTop atTop := by
    have h1 := Tendsto.const_mul_atTop two_pos hpow_top
    exact Tendsto.atTop_mul_const hℓ h1
  exact ⟨hid, hir.congr fun m ↦ (hid m).symm⟩

/-- **TS5 (`twoLoopSchedule_meshContraction_of_cold_base`):**
    On the canonical wave-function renormalization schedule
    `Z_lat(m) = canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m = c_R⁻¹ * a_lat(m)⁻⁴`,
    whenever the confinement cells `dyadicConfBase M₀ m` satisfy the cold swap-defect bound
    `swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80`, there exists an
    infrared doubling threshold `K₀ : ℕ → ℕ` such that every `k ≥ K₀` yields `MeshContraction` on
    `rescaledCubeFam` with physical mass gap `Real.log (20 / 17) / ℓ_conf > 0` and mesh `ℓ_conf > 0`. -/
theorem twoLoopSchedule_meshContraction_of_cold_base
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c_R ℓ_conf : ℝ} (hcR : 0 < c_R) (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80) :
    let a_lat := twoLoopSpacing ℓ_conf M₀
    let β_lat := twoLoopBetaSchedule G L β_cross δβ
    let Z_lat := canonicalCubeScale c_R a_lat
    (∀ m : ℕ, 0 < Z_lat m) ∧
    0 < Real.log (20 / 17) / ℓ_conf ∧
    ∃ K₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ k m) →
      Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₀ k m : ℝ) * a_lat m) atTop atTop ∧
      MeshContraction
        (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ k) a_lat β_lat Z_lat)
        (Real.log (20 / 17) / ℓ_conf) ℓ_conf := by
  intro a_lat β_lat Z_lat
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨ha_pos, hbase_prod, _, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₀
  have hZ_pos : ∀ m : ℕ, 0 < Z_lat m :=
    (canonicalCubeScale_pos_and_scaling_algebra hcR ha_pos).1
  have hgap_pos : 0 < Real.log (20 / 17) / ℓ_conf :=
    div_pos (Real.log_pos (by norm_num)) hℓ
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings Z_lat
  refine ⟨hZ_pos, hgap_pos, K₀, fun k hk ↦ ?_⟩
  obtain ⟨hk_top, hdecay⟩ := hK₀ k hk
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hk_top).2
  have hβ_pos := (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1
  have hside : ∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * a_lat m ≤ ℓ_conf :=
    fun m ↦ (hbase_prod m).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ_conf = a_lat m * (q : ℝ) := fun m ↦
    ⟨dyadicConfBase M₀ m, by rw [mul_comm, hbase_prod m]⟩
  exact ⟨hIR,
    rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ k)
      a_lat ha_pos ha_zero hIR β_lat hβ_pos Z_lat k (dyadicConfBase M₀)
      (dyadicConfBase_pos hM₀) (fun _ ↦ rfl) hcold hside hmesh hdecay⟩

/-- Direct bridge from `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` along `lastColdScheduleOf`:
    combines `unboundedCold_iff_tendsto_lastColdScheduleOf` with `simple_rescaled_cube_meshContraction_lastCold`
    to exhibit a strictly positive divergent coupling schedule with `MeshContraction` on `rescaledCubeFam`. -/
theorem rescaled_meshContraction_and_divergent_beta_of_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    {M : ℕ} (hM : 0 < M) {ℓ : ℝ} (hℓ : 0 < ℓ) (c_R : ℝ) :
    let a_lat := fun m : ℕ ↦ ℓ / (rungN M m : ℝ)
    let β_lat := lastColdScheduleOf G L M
    let Z_lat := canonicalCubeScale c_R a_lat
    (∀ m : ℕ, 0 < β_lat m) ∧
    Tendsto β_lat atTop atTop ∧
    ∃ K₀ : ℕ → ℕ, ∀ (k : ℕ → ℕ), (∀ m : ℕ, K₀ m ≤ k m) →
      ∀ (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m)) →
        MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat)
          (Real.log (20 / 17) / ℓ) ℓ := by
  intro a_lat β_lat Z_lat
  have hβ_pos : ∀ m : ℕ, 0 < β_lat m := fun m ↦ lastColdOf_pos G L (rungN_pos hM m)
  have hβ_top : Tendsto β_lat atTop atTop :=
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM).mp hunb
  obtain ⟨K₀, hK₀⟩ := simple_rescaled_cube_meshContraction_lastCold L hM hℓ Z_lat
  exact ⟨hβ_pos, hβ_top, K₀, fun k hk N_lat _ hNlat ↦
    hK₀ k hk N_lat a_lat hNlat (fun _ ↦ rfl)⟩

end TorusAndMeshContraction

end

end Aperanton.TwoLoopRescaledSchedule4D

#print axioms Aperanton.TwoLoopRescaledSchedule4D.oneLoopSlope_and_dyadicStep_pos
#print axioms Aperanton.TwoLoopRescaledSchedule4D.twoLoopSpacing_properties
#print axioms Aperanton.TwoLoopRescaledSchedule4D.transmutedLambdaYM_pos
#print axioms Aperanton.TwoLoopRescaledSchedule4D.log_inv_transmutedLambda_mul_spacing
#print axioms Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule_pos_and_tendsto_atTop
#print axioms Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule_subseq_asymptotics
#print axioms Aperanton.TwoLoopRescaledSchedule4D.twoLoopTorusSide_physical_ir
#print axioms Aperanton.TwoLoopRescaledSchedule4D.twoLoopSchedule_meshContraction_of_cold_base
#print axioms Aperanton.TwoLoopRescaledSchedule4D.rescaled_meshContraction_and_divergent_beta_of_unboundedCold
