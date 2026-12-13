/-
  Iterated Stapled Block Renormalization Descent, Universal Intermediate Window Landing,
  and Multi-Scale Schwinger Pushforward in Four Dimensions
  (`Aperanton.UVMultiscalePolymerDescent4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: ZOOMING OUT ACROSS ARBITRARILY MANY SCALES FROM THE CONTINUUM LIMIT
  =====================================================================================================

  To construct a continuous four-dimensional quantum Yang–Mills world from a lattice of spacing `a > 0`,
  we must let the spacing shrink toward zero (`a_r = 2^{-r} a_0 → 0`) while simultaneously increasing
  the bare lattice stiffness `β_0 → +∞` at the asymptotic-freedom rate so that physical correlation
  lengths remain finite in laboratory units.

  Why doesn't the mathematical control deteriorate as the number of doubling steps `r` grows to `10`,
  `1000`, or `10^{100}`?

  1. EXACT PARTITION-FUNCTION AND EXPECTATION PRESERVATION AT EVERY SCALE (`UVD1` & `UVD2`):
     Defining the dyadic lattice tower `scaleBox4D r Nc` (`= 2^r Nc`) recursively so `scaleBox4D 0 Nc = Nc`
     and `scaleBox4D (r + 1) Nc = 2 · scaleBox4D r Nc`, we iterate the gauge-covariant `192`-path Markov
     transition kernel `stapledBlockKer` (`CovariantStapledBlockGauge4D`) `r` times to define:
     - `iterStapledBoltzmann4D`: the exact coarse Boltzmann weight on `Link4D Nc → G` after integrating
       out all `(2^{4r} - 1)` short-wavelength scales; and
     - `iterCondExpect`: the exact `r`-step conditional expectation of any bare fine-lattice observable
       `F` given the coarse field `V : Link4D Nc → G`.
     Because `stapledBlockKer` integrates to `1` over every coarse bond (`integral_stapledBlockKer`),
     Fubini's theorem guarantees **zero approximation error** in the partition function (`iterStapledBoltzmann4D_partition_eq`)
     and **zero approximation error** in every correlation or Schwinger generating functional
     (`ymExpect4D_eq_iterStapled_expect`) across arbitrarily many steps `r : ℕ`, while preserving exact
     non-abelian `G`-gauge invariance (`iterStapledBoltzmann4D_gauge_inv`, `iterCondExpect_gauge_inv`)
     and `[m, M]` observable bounds (`iterCondExpect_bounds`)!

  2. LANDING EVERY ARBITRARILY COLD BARE COUPLING IN ONE UNIVERSAL WINDOW (`UVD3`):
     Along the renormalized trajectory, each `2×` coarsening step erodes the coupling by
     `Δβ_{1-loop}(L) = (11 ln 2 / (24 π²)) · killingRatio L > 0` up to a two-loop + polymer correction
     `|δ_j| ≤ C_2loop / β_j ≤ (1 / 4) Δβ_{1-loop}(L)` above the analytical ultraviolet threshold
     `betaMidUV G L`. Consequently, starting from *any* arbitrarily large bare coupling `β₀ ≥ betaMidUV G L`,
     there is a finite number of dyadic steps `r` (`uvStepBound`) after which `β_r` lands inside the
     **`β₀`-independent universal intermediate window**
       `[betaMidUV G L - (5 / 4) · oneLoopBetaShift2 G L, betaMidUV G L]`
     (`uvTrajectory_lands_in_universal_window`)!

  3. SUMMABLE MULTI-SCALE SWAP-DEFECT AND TILTED TRANSFER BUDGET (`UVD4`):
     Along the `r` descent steps `β_0 > β_1 > … > β_r`, the couplings grow at least linearly backward
     from `β_mid`: `β_j ≥ β_r + (r - j) · (3 / 4) Δβ_{1-loop}(L)`. Therefore:
     - Peierls/Kotecký–Preiss polymer remainders `C_kp exp(-c_lf β_j)` form a convergent geometric series
       uniformly bounded independent of `r` and `β₀` (`exp_linear_partial_sum_le`);
     - Squared two-loop/Symanzik boundary shifts `C_sym / β_j²` form a convergent `p = 2` series
       uniformly bounded by `C / β_mid` independent of `r` and `β₀` (`inv_sq_linear_partial_sum_le`);
     - Chaining `CovariantStapledBlockGauge4D.swapDefect4D_le_of_stapled_tilted_shift` across all `r`
       doublings transfers any coarse bound at `(β_r, L_c)` plus `∑_{k < r} ε_k` directly to the bare Wilson `swapDefect4D`
       at `(β₀, 2^r L_c)` (`swapDefect4D_le_of_iterStapled_chain`)!
-/
import Aperanton.LieExpHaarJacobian4D
import Aperanton.OneLoopBackgroundDetShift4D
import Aperanton.KoteckyPreissSymanzikDress4D
import Aperanton.GradedBridgeReduction4D
import Aperanton.FineFibreGaussianShift4D
import Aperanton.CompactSimpleGaugeData4D
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.PerturbativeUVDriftCone4D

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

namespace Aperanton.UVMultiscalePolymerDescent4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.CarrierSmallBallRate4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.FineFibreGaussianShift4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D

noncomputable section

/-!
## Step 1: Dyadic Lattice Tower `scaleBox4D` and Exact `r`-Step `stapledBlockKer` Pushforward (`UVD1`)

Defining `scaleBox4D r Nc` recursively (`0 ↦ Nc`, `r + 1 ↦ 2 · scaleBox4D r Nc`) makes the base identity
`scaleBox4D 0 Nc = Nc` and the doubling relation `scaleBox4D (r + 1) Nc μ = 2 * scaleBox4D r Nc μ`
definitional (`rfl`), eliminating dependent transport casts across arbitrarily many RG steps!
-/

section IteratedStapledPushforward

/-- Dyadic lattice tower `2^r Nc` with definitional base `scaleBox4D 0 Nc = Nc` and definitional step
    `scaleBox4D (r + 1) Nc μ = 2 * scaleBox4D r Nc μ`. -/
def scaleBox4D : ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ)
  | 0, Nc => Nc
  | r + 1, Nc => fun μ ↦ 2 * scaleBox4D r Nc μ

@[simp]
theorem scaleBox4D_zero (Nc : Fin 4 → ℕ) : scaleBox4D 0 Nc = Nc := rfl

@[simp]
theorem scaleBox4D_succ (r : ℕ) (Nc : Fin 4 → ℕ) :
    scaleBox4D (r + 1) Nc = fun μ ↦ 2 * scaleBox4D r Nc μ := rfl

theorem scaleBox4D_apply : ∀ (r : ℕ) (Nc : Fin 4 → ℕ) (μ : Fin 4),
    scaleBox4D r Nc μ = 2 ^ r * Nc μ
  | 0, Nc, μ => by simp [scaleBox4D]
  | r + 1, Nc, μ => by
    dsimp only [scaleBox4D]
    rw [scaleBox4D_apply r Nc μ, pow_succ', mul_assoc]

theorem scaleBox4D_boxHalf4D (r L_c : ℕ) :
    scaleBox4D r (boxHalf4D L_c) = boxHalf4D (2 ^ r * L_c) := by
  funext μ
  rw [scaleBox4D_apply]
  fin_cases μ <;> simp [boxHalf4D] <;> ring

theorem scaleBox4D_boxFull4D (r L_c : ℕ) :
    scaleBox4D r (boxFull4D L_c) = boxFull4D (2 ^ r * L_c) := by
  funext μ
  rw [scaleBox4D_apply]
  fin_cases μ <;> simp [boxFull4D] <;> ring

instance instNeZeroScaleBox4D : ∀ (r : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (μ : Fin 4),
    NeZero (scaleBox4D r Nc μ)
  | 0, Nc, hNc, μ => hNc μ
  | r + 1, Nc, hNc, μ => by
    haveI := instNeZeroScaleBox4D r Nc μ
    exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne _)⟩

/-- Single-step Markov pushforward of an arbitrary fine weight `W : (Link4D Nf → G) → ℝ` to the coarse
    lattice `Link4D Nc → G` via `stapledBlockKer G s a`. -/
def stepStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U ∂(linkHaar4D G Nf)

theorem continuous_stepStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) :
    Continuous (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W) := by
  unfold stepStapledWeight
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 * W p.2 :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd)
  exact continuous_integral_compact (linkHaar4D G Nf)
    (fun (V : Link4D Nc → G) (U : Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U)
    hjoint

theorem stepStapledWeight_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U, 0 < W U)
    (V : Link4D Nc → G) :
    0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  unfold stepStapledWeight
  have hcont : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U :=
    (CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul hW_cont
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos_min : 0 < stapledBlockKer G s a u₀ V * W u₀ :=
    mul_pos (stapledBlockKer_pos G hs a u₀ V) (hW_pos u₀)
  have hle : ∀ U : Link4D Nf → G,
      stapledBlockKer G s a u₀ V * W u₀ ≤ stapledBlockKer G s a U V * W U :=
    fun U ↦ hu₀ (Set.mem_univ U)
  have hint := integrable_continuous_linkHaar4D G hcont
  have hint_le := integral_mono (integrable_const _) hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le hpos_min hint_le

theorem integral_stepStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) :
    (∫ V : Link4D Nc → G, stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf) := by
  unfold stepStapledWeight
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 * W p.2 :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd)
  haveI : IsProbabilityMeasure ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) := by infer_instance
  have hint : Integrable (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 * W p.2)
      ((linkHaar4D G Nc).prod (linkHaar4D G Nf)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [integral_mul_const, CovariantStapledBlockGauge4D.integral_stapledBlockKer G hs a U, one_mul]

theorem stepStapledWeight_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) {W : (Link4D Nf → G) → ℝ}
    (hW_inv : ∀ (g_f : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g_f U) = W U)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W (gaugeTransform4D g_c V) =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  unfold stepStapledWeight
  let g : Site4D Nf → G := fineLiftGauge g_c
  have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
  let me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
    measurePreserving_gaugeTransform4D G (N := Nf) g
  conv_lhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change stapledBlockKer G s a (gaugeTransform4D g U) (gaugeTransform4D g_c V) *
      W (gaugeTransform4D g U) = _
  rw [← hgc, stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V, hW_inv g U]

/-- Exact `r`-step iterated Markov pushforward from `Link4D (scaleBox4D r Nc) → G` down to
    `Link4D Nc → G` using stiffness `aSeq k` at scale `k + 1 → k`. -/
def iterStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ), ((Link4D (scaleBox4D r Nc) → G) → ℝ) → ((Link4D Nc → G) → ℝ)
  | 0, W => W
  | r + 1, W =>
    iterStapledWeight G s aSeq Nc r
      (stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc) s (aSeq r) W)

/-- Exact `r`-step coarse Boltzmann weight on `Link4D Nc → G` obtained by integrating out `r` dyadic
    ultraviolet scales starting from `wilsonBoltzmann4D s β₀` on `scaleBox4D r Nc`. -/
def iterStapledBoltzmann4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) : (Link4D Nc → G) → ℝ :=
  iterStapledWeight G s aSeq Nc r (wilsonBoltzmann4D s β₀)

theorem continuous_iterStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous W →
      Continuous (iterStapledWeight G s aSeq Nc r W)
  | 0, _, hW => hW
  | r + 1, _, hW =>
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq r) hW)

theorem iterStapledWeight_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ},
      Continuous W → (∀ U, 0 < W U) → ∀ V : Link4D Nc → G,
        0 < iterStapledWeight G s aSeq Nc r W V
  | 0, _, _, hW_pos, V => hW_pos V
  | r + 1, _, hW_cont, hW_pos, V =>
    iterStapledWeight_pos G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq r) hW_cont)
      (stepStapledWeight_pos G hs (aSeq r) hW_cont hW_pos) V

theorem integral_iterStapledWeight
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous W →
      (∫ V : Link4D Nc → G, iterStapledWeight G s aSeq Nc r W V ∂(linkHaar4D G Nc)) =
        ∫ U : Link4D (scaleBox4D r Nc) → G, W U ∂(linkHaar4D G (scaleBox4D r Nc))
  | 0, _, _ => rfl
  | r + 1, _, hW => by
    unfold iterStapledWeight
    rw [integral_iterStapledWeight G hs aSeq Nc r
      (continuous_stepStapledWeight G hs (aSeq r) hW),
      integral_stepStapledWeight G hs (aSeq r) hW]

theorem iterStapledWeight_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W : (Link4D (scaleBox4D r Nc) → G) → ℝ},
      (∀ (g_f : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
        W (gaugeTransform4D g_f U) = W U) →
      ∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
        iterStapledWeight G s aSeq Nc r W (gaugeTransform4D g_c V) =
          iterStapledWeight G s aSeq Nc r W V
  | 0, _, hW_inv, g_c, V => hW_inv g_c V
  | r + 1, _, hW_inv, g_c, V =>
    iterStapledWeight_gauge_inv G hs hs_conj aSeq Nc r
      (fun g_m V_m ↦ stepStapledWeight_gauge_inv G (fun _ ↦ rfl) hs hs_conj (aSeq r) hW_inv g_m V_m)
      g_c V

/-- **UVD1a (`iterStapledBoltzmann4D_partition_eq` — EXACT `r`-STEP PARTITION PRESERVATION):**
    For **every** step count `r : ℕ`, bare coupling `β₀ : ℝ`, stiffness schedule `aSeq : ℕ → ℝ`, and
    coarse torus `Nc`, integrating `iterStapledBoltzmann4D` over `linkHaar4D G Nc` reproduces the exact
    bare Wilson partition function `wilsonPartition4D G s β₀ (scaleBox4D r Nc)`! -/
theorem iterStapledBoltzmann4D_partition_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    (∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β₀ Nc r V ∂(linkHaar4D G Nc)) =
      wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
  integral_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)

/-- **UVD1b (`iterStapledBoltzmann4D_gauge_inv` — EXACT `r`-STEP GAUGE INVARIANCE):**
    For every `r : ℕ`, `iterStapledBoltzmann4D G s aSeq β₀ Nc r` is strictly positive, continuous, and
    invariant under every coarse gauge transformation `g_c : Site4D Nc → G`. -/
theorem iterStapledBoltzmann4D_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) :
    Continuous (iterStapledBoltzmann4D G s aSeq β₀ Nc r) ∧
    (∀ V : Link4D Nc → G, 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V) ∧
    (∀ (g_c : Site4D Nc → G) (V : Link4D Nc → G),
      iterStapledBoltzmann4D G s aSeq β₀ Nc r (gaugeTransform4D g_c V) =
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V) :=
  ⟨continuous_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀),
    iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
      (fun _ ↦ Real.exp_pos _),
    iterStapledWeight_gauge_inv G hs hs_conj aSeq Nc r
      (fun g_f U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ g_f U)⟩

end IteratedStapledPushforward

/-!
## Step 2: Exact Multi-Scale Schwinger and Correlation Pushforward (`iterCondExpect`, `UVD2`)

Any fine-lattice functional `F : (Link4D (scaleBox4D r Nc) → G) → ℝ` — whether a smeared single-cell
plaquette observable, a 2-point propagator product, a 4-point Ursell product, or the full lattice
Schwinger generating functional `exp(∑_x J_x O_x)` — pushes forward across `r` dyadic renormalization
steps to `iterCondExpect G s aSeq β₀ Nc r F` with **exact** expectation preservation!
-/

section IteratedObservableAndSchwingerPushforward

/-- `r`-step conditional expectation `E[F | V_coarse]` of a bare fine-lattice observable `F` given a
    coarse configuration `V : Link4D Nc → G`. -/
def iterCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  iterStapledWeight G s aSeq Nc r (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) V /
    iterStapledBoltzmann4D G s aSeq β₀ Nc r V

/-- **UVD2a (`ymExpect4D_eq_iterStapled_expect` — EXACT `r`-STEP SCHWINGER / EXPECTATION IDENTITY):**
    For **every** `r : ℕ` and **every** continuous observable `F` on `scaleBox4D r Nc`, the bare Wilson
    expectation `ymExpect4D G s β₀ (scaleBox4D r Nc) F` equals the exact `r`-step coarse expectation of
    `iterCondExpect G s aSeq β₀ Nc r F` weighted by `iterStapledBoltzmann4D`! -/
theorem ymExpect4D_eq_iterStapled_expect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) F =
      (∫ V : Link4D Nc → G,
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterCondExpect G s aSeq β₀ Nc r F V ∂(linkHaar4D G Nc)) /
        (∫ V : Link4D Nc → G,
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V ∂(linkHaar4D G Nc)) := by
  have hB_pos : ∀ V : Link4D Nc → G, 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
    iterStapledWeight_pos G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β₀)
      (fun _ ↦ Real.exp_pos _)
  have hnum_int : (∫ V : Link4D Nc → G,
        iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
          iterCondExpect G s aSeq β₀ Nc r F V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D (scaleBox4D r Nc) → G,
        wilsonBoltzmann4D s β₀ U * F U ∂(linkHaar4D G (scaleBox4D r Nc)) := by
    have hcongr : (∫ V : Link4D Nc → G,
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterCondExpect G s aSeq β₀ Nc r F V ∂(linkHaar4D G Nc)) =
        ∫ V : Link4D Nc → G,
          iterStapledWeight G s aSeq Nc r (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) V
            ∂(linkHaar4D G Nc) :=
      integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by
        unfold iterCondExpect
        exact mul_div_cancel₀ _ (hB_pos V).ne')
    rw [hcongr]
    exact integral_iterStapledWeight G hs aSeq Nc r
      ((continuous_wilsonBoltzmann4D G hs β₀).mul hF)
  rw [hnum_int, iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
  rfl

/-- **UVD2b (`iterCondExpect_gauge_inv` — `r`-STEP OBSERVABLE GAUGE INVARIANCE):**
    Every fine-gauge-invariant observable `F` pushes forward across `r` dyadic renormalization steps
    to a strictly coarse-gauge-invariant observable `iterCondExpect G s aSeq β₀ Nc r F`. -/
theorem iterCondExpect_gauge_inv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hF_inv : ∀ (g_f : Site4D (scaleBox4D r Nc) → G) (U : Link4D (scaleBox4D r Nc) → G),
      F (gaugeTransform4D g_f U) = F U)
    (g_c : Site4D Nc → G) (V : Link4D Nc → G) :
    iterCondExpect G s aSeq β₀ Nc r F (gaugeTransform4D g_c V) =
      iterCondExpect G s aSeq β₀ Nc r F V := by
  unfold iterCondExpect iterStapledBoltzmann4D
  rw [iterStapledWeight_gauge_inv G hs hs_conj aSeq Nc r
      (fun g_f U ↦ by rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ g_f U, hF_inv g_f U])
      g_c V,
    iterStapledWeight_gauge_inv G hs hs_conj aSeq Nc r
      (fun g_f U ↦ wilsonBoltzmann4D_gauge_invariant s hs_conj β₀ g_f U) g_c V]

private lemma stepStapledWeight_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W₁ W₂ : (Link4D Nf → G) → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hle : ∀ U, W₁ U ≤ W₂ U) (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W₁ V ≤
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W₂ V := by
  unfold stepStapledWeight
  have hcK := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
    (Nf := Nf) (Nc := Nc) hs a V
  exact integral_mono
    (integrable_continuous_linkHaar4D G (hcK.mul hW₁))
    (integrable_continuous_linkHaar4D G (hcK.mul hW₂))
    (fun U ↦ mul_le_mul_of_nonneg_left (hle U) (stapledBlockKer_pos G hs a U V).le)

private lemma stepStapledWeight_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a c : ℝ) (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (fun U ↦ c * W U) V =
      c * stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W V := by
  unfold stepStapledWeight
  have hrew : (fun U : Link4D Nf → G ↦ stapledBlockKer G s a U V * (c * W U)) =
      fun U ↦ c * (stapledBlockKer G s a U V * W U) := by
    funext U; ring
  rw [hrew, integral_const_mul]

private lemma iterStapledWeight_mono
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W₁ W₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ},
      Continuous W₁ → Continuous W₂ → (∀ U, W₁ U ≤ W₂ U) →
      ∀ V : Link4D Nc → G,
        iterStapledWeight G s aSeq Nc r W₁ V ≤ iterStapledWeight G s aSeq Nc r W₂ V
  | 0, _, _, _, _, hle, V => hle V
  | r + 1, _, _, hW₁, hW₂, hle, V =>
    iterStapledWeight_mono G hs aSeq Nc r
      (continuous_stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₁)
      (continuous_stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₂)
      (stepStapledWeight_mono G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₁ hW₂ hle) V

private lemma iterStapledWeight_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (c : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) (W : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G),
      iterStapledWeight G s aSeq Nc r (fun U ↦ c * W U) V =
        c * iterStapledWeight G s aSeq Nc r W V
  | 0, _, _ => rfl
  | r + 1, W, V => by
    unfold iterStapledWeight
    have h1 : stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) (fun U ↦ c * W U) =
        fun V' ↦ c * stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) W V' :=
      funext (stepStapledWeight_const_mul G s (aSeq r) c W)
    rw [h1, iterStapledWeight_const_mul G s aSeq c Nc r]

/-- **UVD2c (`iterCondExpect_bounds` — UNIFORM `[m, M]` RANGE PRESERVATION):**
    Whenever a continuous bare observable `F` satisfies `m ≤ F U ≤ M` everywhere on `scaleBox4D r Nc`,
    its `r`-step conditional expectation `iterCondExpect G s aSeq β₀ Nc r F` satisfies `m ≤ … ≤ M`
    everywhere on `Nc`! -/
theorem iterCondExpect_bounds
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F)
    {m M : ℝ} (hlo : ∀ U, m ≤ F U) (hhi : ∀ U, F U ≤ M)
    (V : Link4D Nc → G) :
    m ≤ iterCondExpect G s aSeq β₀ Nc r F V ∧
      iterCondExpect G s aSeq β₀ Nc r F V ≤ M := by
  have hB_cont := continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀
  have hB_pos : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
    iterStapledWeight_pos G hs aSeq Nc r hB_cont (fun _ ↦ Real.exp_pos _) V
  have hlo_W : iterStapledWeight G s aSeq Nc r (fun U ↦ m * wilsonBoltzmann4D s β₀ U) V ≤
      iterStapledWeight G s aSeq Nc r (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) V :=
    iterStapledWeight_mono G hs aSeq Nc r
      (W₁ := fun U ↦ m * wilsonBoltzmann4D s β₀ U)
      (W₂ := fun U ↦ wilsonBoltzmann4D s β₀ U * F U)
      (continuous_const.mul hB_cont) (hB_cont.mul hF)
      (fun U ↦ by
        have hp : 0 ≤ wilsonBoltzmann4D s β₀ U := (Real.exp_pos _).le
        nlinarith [hlo U]) V
  have hhi_W : iterStapledWeight G s aSeq Nc r (fun U ↦ wilsonBoltzmann4D s β₀ U * F U) V ≤
      iterStapledWeight G s aSeq Nc r (fun U ↦ M * wilsonBoltzmann4D s β₀ U) V :=
    iterStapledWeight_mono G hs aSeq Nc r
      (W₁ := fun U ↦ wilsonBoltzmann4D s β₀ U * F U)
      (W₂ := fun U ↦ M * wilsonBoltzmann4D s β₀ U)
      (hB_cont.mul hF) (continuous_const.mul hB_cont)
      (fun U ↦ by
        have hp : 0 ≤ wilsonBoltzmann4D s β₀ U := (Real.exp_pos _).le
        nlinarith [hhi U]) V
  rw [iterStapledWeight_const_mul] at hlo_W hhi_W
  unfold iterCondExpect iterStapledBoltzmann4D
  exact ⟨(le_div_iff₀ hB_pos).mpr hlo_W, (div_le_iff₀ hB_pos).mpr hhi_W⟩

private lemma stepStapledWeight_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W₁ W₂ : (Link4D Nf → G) → ℝ} (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (V : Link4D Nc → G) :
    stepStapledWeight G (Nf := Nf) (Nc := Nc) s a (fun U ↦ W₁ U + W₂ U) V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W₁ V +
        stepStapledWeight G (Nf := Nf) (Nc := Nc) s a W₂ V := by
  unfold stepStapledWeight
  have hcK := CovariantStapledBlockGauge4D.continuous_stapledBlockKer_left G
    (Nf := Nf) (Nc := Nc) hs a V
  have hrew : (fun U : Link4D Nf → G ↦ stapledBlockKer G s a U V * (W₁ U + W₂ U)) =
      fun U ↦ stapledBlockKer G s a U V * W₁ U + stapledBlockKer G s a U V * W₂ U := by
    funext U; ring
  rw [hrew]
  exact integral_add
    (integrable_continuous_linkHaar4D G (hcK.mul hW₁))
    (integrable_continuous_linkHaar4D G (hcK.mul hW₂))

private lemma iterStapledWeight_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    ∀ (r : ℕ) {W₁ W₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ},
      Continuous W₁ → Continuous W₂ → ∀ V : Link4D Nc → G,
        iterStapledWeight G s aSeq Nc r (fun U ↦ W₁ U + W₂ U) V =
          iterStapledWeight G s aSeq Nc r W₁ V + iterStapledWeight G s aSeq Nc r W₂ V
  | 0, _, _, _, _, _ => rfl
  | r + 1, W₁, W₂, hW₁, hW₂, V => by
    unfold iterStapledWeight
    have h1 : stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) (fun U ↦ W₁ U + W₂ U) =
        fun V' ↦ stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) W₁ V' +
        stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
          s (aSeq r) W₂ V' :=
      funext (stepStapledWeight_add G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₁ hW₂)
    rw [h1]
    exact iterStapledWeight_add G hs aSeq Nc r
      (continuous_stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₁)
      (continuous_stepStapledWeight G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        hs (aSeq r) hW₂) V

theorem continuous_iterCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) :
    Continuous (iterCondExpect G s aSeq β₀ Nc r F) := by
  have hB := continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀
  unfold iterCondExpect iterStapledBoltzmann4D
  exact (continuous_iterStapledWeight G hs aSeq Nc r (hB.mul hF)).div
    (continuous_iterStapledWeight G hs aSeq Nc r hB)
    (fun V ↦ (iterStapledWeight_pos G hs aSeq Nc r hB (fun _ ↦ Real.exp_pos _) V).ne')

theorem iterCondExpect_const
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ c : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    iterCondExpect G s aSeq β₀ Nc r (fun _ ↦ c) V = c := by
  have hpos : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
    iterStapledWeight_pos G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
      (fun _ ↦ Real.exp_pos _) V
  unfold iterCondExpect iterStapledBoltzmann4D at hpos ⊢
  have hrew : (fun U : Link4D (scaleBox4D r Nc) → G ↦ wilsonBoltzmann4D s β₀ U * c) =
      fun U ↦ c * wilsonBoltzmann4D s β₀ U := by funext U; ring
  rw [hrew, iterStapledWeight_const_mul, mul_div_cancel_right₀ _ hpos.ne']

theorem iterCondExpect_const_mul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ c : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (F : (Link4D (scaleBox4D r Nc) → G) → ℝ) (V : Link4D Nc → G) :
    iterCondExpect G s aSeq β₀ Nc r (fun U ↦ c * F U) V =
      c * iterCondExpect G s aSeq β₀ Nc r F V := by
  unfold iterCondExpect
  have hrew : (fun U : Link4D (scaleBox4D r Nc) → G ↦ wilsonBoltzmann4D s β₀ U * (c * F U)) =
      fun U ↦ c * (wilsonBoltzmann4D s β₀ U * F U) := by funext U; ring
  rw [hrew, iterStapledWeight_const_mul, mul_div_assoc]

theorem iterCondExpect_add
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (V : Link4D Nc → G) :
    iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U + F₂ U) V =
      iterCondExpect G s aSeq β₀ Nc r F₁ V + iterCondExpect G s aSeq β₀ Nc r F₂ V := by
  have hB := continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀
  unfold iterCondExpect
  have hrew : (fun U : Link4D (scaleBox4D r Nc) → G ↦ wilsonBoltzmann4D s β₀ U * (F₁ U + F₂ U)) =
      fun U ↦ wilsonBoltzmann4D s β₀ U * F₁ U + wilsonBoltzmann4D s β₀ U * F₂ U := by
    funext U; ring
  rw [hrew, iterStapledWeight_add G hs aSeq Nc r
    (W₁ := fun U ↦ wilsonBoltzmann4D s β₀ U * F₁ U)
    (W₂ := fun U ↦ wilsonBoltzmann4D s β₀ U * F₂ U)
    (hB.mul hF₁) (hB.mul hF₂), add_div]

/-- Conditional Jensen inequality `(iterCondExpect … F V)² ≤ iterCondExpect … (F²) V` across `r`
    dyadic renormalization steps. -/
theorem iterCondExpect_sq_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : Continuous F) (V : Link4D Nc → G) :
    (iterCondExpect G s aSeq β₀ Nc r F V) ^ 2 ≤
      iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F U ^ 2) V := by
  let m := iterCondExpect G s aSeq β₀ Nc r F V
  have hB := continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀
  have hB_pos : 0 < iterStapledBoltzmann4D G s aSeq β₀ Nc r V :=
    iterStapledWeight_pos G hs aSeq Nc r hB (fun _ ↦ Real.exp_pos _) V
  have hnn : 0 ≤ iterCondExpect G s aSeq β₀ Nc r (fun U ↦ (F U - m) ^ 2) V := by
    have h0 : iterStapledWeight G s aSeq Nc r (fun _ ↦ (0 : ℝ)) V ≤
        iterStapledWeight G s aSeq Nc r (fun U ↦ wilsonBoltzmann4D s β₀ U * (F U - m) ^ 2) V :=
      iterStapledWeight_mono G hs aSeq Nc r
        (W₁ := fun _ ↦ (0 : ℝ))
        (W₂ := fun U ↦ wilsonBoltzmann4D s β₀ U * (F U - m) ^ 2)
        continuous_const
        (hB.mul ((hF.sub continuous_const).pow 2))
        (fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) V
    have hz : iterStapledWeight G s aSeq Nc r (fun _ ↦ (0 : ℝ)) V = 0 := by
      have hrew : (fun _ : Link4D (scaleBox4D r Nc) → G ↦ (0 : ℝ)) =
          fun U ↦ (0 : ℝ) * wilsonBoltzmann4D s β₀ U := by funext; ring
      rw [hrew, iterStapledWeight_const_mul, zero_mul]
    rw [hz] at h0
    exact div_nonneg h0 hB_pos.le
  have hexp_sq : (fun U : Link4D (scaleBox4D r Nc) → G ↦ (F U - m) ^ 2) =
      fun U ↦ (F U ^ 2 + (-2 * m) * F U) + m ^ 2 := by funext U; ring
  rw [hexp_sq, iterCondExpect_add G hs aSeq β₀ Nc r
      (F₁ := fun U ↦ F U ^ 2 + (-2 * m) * F U) (F₂ := fun _ ↦ m ^ 2)
      ((hF.pow 2).add (continuous_const.mul hF)) continuous_const V,
    iterCondExpect_add G hs aSeq β₀ Nc r
      (F₁ := fun U ↦ F U ^ 2) (F₂ := fun U ↦ (-2 * m) * F U)
      (hF.pow 2) (continuous_const.mul hF) V,
    iterCondExpect_const_mul, iterCondExpect_const G hs] at hnn
  change 0 ≤ iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F U ^ 2) V + (-2 * m) * m + m ^ 2 at hnn
  nlinarith

/-- Normalized coarse expectation on `Link4D Nc → G` weighted by `iterStapledBoltzmann4D`. -/
def iterCoarseExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Φ : (Link4D Nc → G) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → G, iterStapledBoltzmann4D G s aSeq β₀ Nc r V * Φ V ∂(linkHaar4D G Nc)) /
    wilsonPartition4D G s β₀ (scaleBox4D r Nc)

/-- **UVD2d (`ymExpect4D_conn2_eq_iterStapled_total_cov` — EXACT `r`-STEP LAW OF TOTAL COVARIANCE):**
    For any two continuous bare observables `F₁, F₂` on `scaleBox4D r Nc`, the bare connected
    two-point covariance under `ymExpect4D` decomposes **identically** into the coarse expectation of
    the `r`-step conditional fiber covariance plus the coarse connected covariance of `iterCondExpect`! -/
theorem ymExpect4D_conn2_eq_iterStapled_total_cov
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) :
    ymExpect4D G s β₀ (scaleBox4D r Nc) (fun U ↦ F₁ U * F₂ U) -
        ymExpect4D G s β₀ (scaleBox4D r Nc) F₁ * ymExpect4D G s β₀ (scaleBox4D r Nc) F₂ =
      iterCoarseExpect G s aSeq β₀ Nc r
        (fun V ↦ iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U) V -
          iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) +
      (iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) -
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondExpect G s aSeq β₀ Nc r F₁) *
          iterCoarseExpect G s aSeq β₀ Nc r (iterCondExpect G s aSeq β₀ Nc r F₂)) := by
  have heq : ∀ {F : (Link4D (scaleBox4D r Nc) → G) → ℝ}, Continuous F →
      ymExpect4D G s β₀ (scaleBox4D r Nc) F =
        iterCoarseExpect G s aSeq β₀ Nc r (iterCondExpect G s aSeq β₀ Nc r F) := fun hF ↦ by
    rw [ymExpect4D_eq_iterStapled_expect G hs aSeq β₀ Nc r hF,
      iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r]
    rfl
  rw [@heq (fun U ↦ F₁ U * F₂ U) (hF₁.mul hF₂), heq hF₁, heq hF₂]
  have hB_cont : Continuous (iterStapledBoltzmann4D G s aSeq β₀ Nc r) :=
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
  have hc12 := continuous_iterCondExpect G hs aSeq β₀ Nc r (hF₁.mul hF₂)
  have hc1 := continuous_iterCondExpect G hs aSeq β₀ Nc r hF₁
  have hc2 := continuous_iterCondExpect G hs aSeq β₀ Nc r hF₂
  have hsub : iterCoarseExpect G s aSeq β₀ Nc r
        (fun V ↦ iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U) V -
          iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) =
      iterCoarseExpect G s aSeq β₀ Nc r (iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U)) -
        iterCoarseExpect G s aSeq β₀ Nc r
          (fun V ↦ iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) := by
    unfold iterCoarseExpect
    rw [← sub_div]
    congr 1
    have hrew : (fun V : Link4D Nc → G ↦
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            (iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U) V -
              iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V)) =
        fun V ↦ iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            iterCondExpect G s aSeq β₀ Nc r (fun U ↦ F₁ U * F₂ U) V -
          iterStapledBoltzmann4D G s aSeq β₀ Nc r V *
            (iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) := by
      funext V; ring
    rw [hrew]
    exact integral_sub
      (integrable_continuous_linkHaar4D G (hB_cont.mul hc12))
      (integrable_continuous_linkHaar4D G (hB_cont.mul (hc1.mul hc2)))
  rw [hsub]
  ring

/-- **UVD2e (`iterCondExpect_local_shell_cov_diff_le` — LOCALIZED + SPANNING POLYMER SHELL BOUND):**
    Whenever `iterCondExpect G s aSeq β₀ Nc r Fᵢ` (`i = 1, 2`) decomposes into a localized coarse
    functional `Φ_locᵢ` (`|Φ_locᵢ V| ≤ M_loc`) plus a spanning polymer tail `Φ_tailᵢ` (`|Φ_tailᵢ V| ≤ ε_tail`),
    the coarse expectation of `iterCondExpect F₁ · iterCondExpect F₂` differs from the localized
    correlator `iterCoarseExpect … (Φ_loc₁ · Φ_loc₂)` by at most `2 M_loc ε_tail + ε_tail²`! -/
theorem iterCondExpect_local_shell_cov_diff_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F₁ F₂ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {Φ₁ Φ₂ : (Link4D Nc → G) → ℝ} (hΦ₁ : Continuous Φ₁) (hΦ₂ : Continuous Φ₂)
    {M_loc ε_tail : ℝ} (hM : 0 ≤ M_loc) (hε : 0 ≤ ε_tail)
    (hloc₁ : ∀ V, |Φ₁ V| ≤ M_loc) (hloc₂ : ∀ V, |Φ₂ V| ≤ M_loc)
    (htail₁ : ∀ V, |iterCondExpect G s aSeq β₀ Nc r F₁ V - Φ₁ V| ≤ ε_tail)
    (htail₂ : ∀ V, |iterCondExpect G s aSeq β₀ Nc r F₂ V - Φ₂ V| ≤ ε_tail) :
    |iterCoarseExpect G s aSeq β₀ Nc r
        (fun V ↦ iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ₁ V * Φ₂ V)| ≤
      2 * M_loc * ε_tail + ε_tail ^ 2 := by
  let B := iterStapledBoltzmann4D G s aSeq β₀ Nc r
  have hB_cont : Continuous B :=
    continuous_iterStapledWeight G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
  have hB_pos : ∀ V, 0 < B V :=
    iterStapledWeight_pos G hs aSeq Nc r
      (continuous_wilsonBoltzmann4D G (N := scaleBox4D r Nc) hs β₀)
      (fun _ ↦ Real.exp_pos _)
  have hZ_pos : 0 < wilsonPartition4D G s β₀ (scaleBox4D r Nc) :=
    wilsonPartition4D_pos G hs β₀ (scaleBox4D r Nc)
  have hc1 := continuous_iterCondExpect G hs aSeq β₀ Nc r hF₁
  have hc2 := continuous_iterCondExpect G hs aSeq β₀ Nc r hF₂
  let Δ : (Link4D Nc → G) → ℝ := fun V ↦
    iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V - Φ₁ V * Φ₂ V
  have hΔ_cont : Continuous Δ := (hc1.mul hc2).sub (hΦ₁.mul hΦ₂)
  have hΔ_le : ∀ V, |Δ V| ≤ 2 * M_loc * ε_tail + ε_tail ^ 2 := by
    intro V
    let δ₁ := iterCondExpect G s aSeq β₀ Nc r F₁ V - Φ₁ V
    let δ₂ := iterCondExpect G s aSeq β₀ Nc r F₂ V - Φ₂ V
    have hid : Δ V = Φ₁ V * δ₂ + δ₁ * Φ₂ V + δ₁ * δ₂ := by dsimp [Δ, δ₁, δ₂]; ring
    rw [hid]
    have ht1 : |Φ₁ V * δ₂ + δ₁ * Φ₂ V + δ₁ * δ₂| ≤
        |Φ₁ V * δ₂| + |δ₁ * Φ₂ V| + |δ₁ * δ₂| := by
      linarith [abs_add_le (Φ₁ V * δ₂ + δ₁ * Φ₂ V) (δ₁ * δ₂),
        abs_add_le (Φ₁ V * δ₂) (δ₁ * Φ₂ V)]
    rw [abs_mul, abs_mul, abs_mul] at ht1
    have hb1 : |Φ₁ V| * |δ₂| ≤ M_loc * ε_tail :=
      mul_le_mul (hloc₁ V) (htail₂ V) (abs_nonneg _) hM
    have hb2 : |δ₁| * |Φ₂ V| ≤ ε_tail * M_loc :=
      mul_le_mul (htail₁ V) (hloc₂ V) (abs_nonneg _) hε
    have hb3 : |δ₁| * |δ₂| ≤ ε_tail * ε_tail :=
      mul_le_mul (htail₁ V) (htail₂ V) (abs_nonneg _) hε
    linarith
  have hdiff_eq : iterCoarseExpect G s aSeq β₀ Nc r
        (fun V ↦ iterCondExpect G s aSeq β₀ Nc r F₁ V * iterCondExpect G s aSeq β₀ Nc r F₂ V) -
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ Φ₁ V * Φ₂ V) =
      (∫ V : Link4D Nc → G, B V * Δ V ∂(linkHaar4D G Nc)) /
        wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
    unfold iterCoarseExpect
    rw [← sub_div]
    congr 1
    have hrew : (fun V : Link4D Nc → G ↦ B V * Δ V) =
        fun V ↦ B V * (iterCondExpect G s aSeq β₀ Nc r F₁ V *
            iterCondExpect G s aSeq β₀ Nc r F₂ V) - B V * (Φ₁ V * Φ₂ V) := by
      funext V; dsimp [B, Δ]; ring
    rw [hrew]
    exact (integral_sub
      (integrable_continuous_linkHaar4D G (hB_cont.mul (hc1.mul hc2)))
      (integrable_continuous_linkHaar4D G (hB_cont.mul (hΦ₁.mul hΦ₂)))).symm
  rw [hdiff_eq, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  let K : ℝ := 2 * M_loc * ε_tail + ε_tail ^ 2
  calc |∫ V : Link4D Nc → G, B V * Δ V ∂(linkHaar4D G Nc)|
      ≤ ∫ V : Link4D Nc → G, ‖B V * Δ V‖ ∂(linkHaar4D G Nc) :=
        (Real.norm_eq_abs _).symm.trans_le (MeasureTheory.norm_integral_le_integral_norm _)
    _ ≤ ∫ V : Link4D Nc → G, B V * K ∂(linkHaar4D G Nc) := by
        refine integral_mono
          (integrable_continuous_linkHaar4D G (hB_cont.mul hΔ_cont).norm)
          (integrable_continuous_linkHaar4D G (hB_cont.mul continuous_const))
          (fun V ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hB_pos V)]
        exact mul_le_mul_of_nonneg_left (hΔ_le V) (hB_pos V).le
    _ = K * wilsonPartition4D G s β₀ (scaleBox4D r Nc) := by
        rw [integral_mul_const, iterStapledBoltzmann4D_partition_eq G hs aSeq β₀ Nc r, mul_comm]

end IteratedObservableAndSchwingerPushforward

/-!
## Step 3: Universal Intermediate Window Landing from Arbitrary Bare Couplings (`UVD3`)

Under asymptotic freedom with step scale `Δ > 0` (`Δ = oneLoopBetaShift2 G L`) and bounded two-loop
drift `|δ_j| ≤ (1 / 4) Δ` above `β_mid`, every step satisfies
`β_j - (5 / 4) Δ ≤ β_{j+1} ≤ β_j - (3 / 4) Δ` while `β_j > β_mid`. Starting from **any** arbitrarily
large bare coupling `β_0 ≥ β_mid`, we prove that the trajectory hits the universal `β_0`-independent
target window `[β_mid - (5 / 4) Δ, β_mid]` in at most `⌊(β_0 - β_mid) / ((3 / 4) Δ)⌋₊ + 1` steps, with
linear backward coupling growth `β_j ≥ β_r + (r - j) · (3 / 4) Δ` across all `j ≤ r`!
-/

section UniversalWindowLanding

/-- Analytical ceiling on the number of dyadic renormalization steps required to descend from bare
    coupling `β₀` to `β_mid` at net step erosion `(3 / 4) Δ`. -/
def uvStepBound (β_mid Δ β₀ : ℝ) : ℕ :=
  Nat.floor ((β₀ - β_mid) / ((3 / 4 : ℝ) * Δ)) + 1

/-- **UVD3 (`uvTrajectory_lands_in_universal_window` — UNIVERSAL INTERMEDIATE WINDOW LANDING):**
    Let `Δ > 0`, `β_mid : ℝ`, and `βSeq : ℕ → ℝ` be any coupling trajectory with `β_mid ≤ βSeq 0` such
    that whenever `β_mid < βSeq j`, the next coupling satisfies
      `βSeq j - (5 / 4) Δ ≤ βSeq (j + 1) ∧ βSeq (j + 1) ≤ βSeq j - (3 / 4) Δ`.
    Then there exists a stopping step `r ≤ uvStepBound β_mid Δ (βSeq 0)` such that:
    1. `βSeq r ∈ [β_mid - (5 / 4) Δ, β_mid]` (a **universal window independent of `βSeq 0`**), and
    2. for every `j ≤ r`, `βSeq r + ((r - j : ℕ) : ℝ) * ((3 / 4) Δ) ≤ βSeq j` (linear backward growth). -/
theorem uvTrajectory_lands_in_universal_window
    {β_mid Δ : ℝ} (hΔ : 0 < Δ) {βSeq : ℕ → ℝ}
    (h0 : β_mid ≤ βSeq 0)
    (hstep : ∀ j : ℕ, β_mid < βSeq j →
      βSeq j - (5 / 4 : ℝ) * Δ ≤ βSeq (j + 1) ∧ βSeq (j + 1) ≤ βSeq j - (3 / 4 : ℝ) * Δ) :
    ∃ r ≤ uvStepBound β_mid Δ (βSeq 0),
      (β_mid - (5 / 4 : ℝ) * Δ ≤ βSeq r ∧ βSeq r ≤ β_mid) ∧
      (∀ j ≤ r, βSeq r + ((r - j : ℕ) : ℝ) * ((3 / 4 : ℝ) * Δ) ≤ βSeq j) := by
  classical
  let d : ℝ := (3 / 4 : ℝ) * Δ
  have hd_pos : 0 < d := by dsimp [d]; positivity
  let K : ℕ := uvStepBound β_mid Δ (βSeq 0)
  -- First prove `∃ n ≤ K, βSeq n ≤ β_mid`.
  have hex_K : ∃ n : ℕ, n ≤ K ∧ βSeq n ≤ β_mid := by
    by_contra hnone
    push Not at hnone
    have hupper : ∀ n : ℕ, n ≤ K → βSeq n ≤ βSeq 0 - (n : ℝ) * d := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hnK
        have hn_lt : β_mid < βSeq n := hnone n (Nat.le_of_succ_le hnK)
        have hst := (hstep n hn_lt).2
        have ih' := ih (Nat.le_of_succ_le hnK)
        push_cast
        dsimp [d] at ih' ⊢
        linarith
    have hK_le := hupper K le_rfl
    have hK_gt := hnone K le_rfl
    have hfl : (βSeq 0 - β_mid) / d < (K : ℝ) := by
      dsimp [K, uvStepBound, d]
      exact_mod_cast Nat.lt_floor_add_one ((βSeq 0 - β_mid) / ((3 / 4 : ℝ) * Δ))
    have hmul : βSeq 0 - β_mid < (K : ℝ) * d := (div_lt_iff₀ hd_pos).mp hfl
    linarith
  have hex : ∃ n : ℕ, βSeq n ≤ β_mid := by
    rcases hex_K with ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  let r : ℕ := Nat.find hex
  have hr_spec : βSeq r ≤ β_mid := Nat.find_spec hex
  have hr_le_K : r ≤ K := by
    rcases hex_K with ⟨n, hnK, hn⟩
    exact (Nat.find_min' hex hn).trans hnK
  have hr_min : ∀ m < r, β_mid < βSeq m :=
    fun m hm ↦ not_le.mp (Nat.find_min hex hm)
  have hr_lo : β_mid - (5 / 4 : ℝ) * Δ ≤ βSeq r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · rw [hr0] at hr_spec ⊢
      linarith
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
      have hgt : β_mid < βSeq r' := hr_min r' (by omega)
      have hst := (hstep r' hgt).1
      rw [hr']
      linarith
  -- Prove backward linear growth `βSeq r + (r - j) * d ≤ βSeq j` by induction on `k = r - j`.
  have hback : ∀ k ≤ r, βSeq r + (k : ℝ) * d ≤ βSeq (r - k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hk_le : k ≤ r := Nat.le_of_succ_le hk1
      have ih' := ih hk_le
      have hidx_lt : r - (k + 1) < r := by omega
      have hsucc_eq : r - (k + 1) + 1 = r - k := by omega
      have hgt := hr_min (r - (k + 1)) hidx_lt
      have hst := (hstep (r - (k + 1)) hgt).2
      rw [hsucc_eq] at hst
      push_cast
      dsimp [d] at ih' ⊢
      linarith
  refine ⟨r, hr_le_K, ⟨hr_lo, hr_spec⟩, fun j hj ↦ ?_⟩
  have hsub := hback (r - j) (Nat.sub_le r j)
  rwa [Nat.sub_sub_self hj] at hsub

end UniversalWindowLanding

/-!
## Step 4: Multi-Step `swapDefect4D` Transfer Chain and Uniform Defect Summability (`UVD4`)

We chain `CovariantStapledBlockGauge4D.swapDefect4D_le_of_stapled_tilted_shift` across `r` dyadic
doublings `L_c → 2 L_c → … → 2^r L_c` and prove uniform `r`-independent ceilings on both the Peierls
exponential polymer series `∑_{k < r} C exp(-c (b + k d))` and the two-loop/Symanzik inverse-square
series `∑_{k < r} C / (b + k d)²`.
-/

section MultiscaleSwapDefectAndSummability

private instance instNeZeroPowTwoMul (r L_c : ℕ) [NeZero L_c] : NeZero (2 ^ r * L_c) :=
  ⟨Nat.mul_ne_zero (NeZero.ne (2 ^ r)) (NeZero.ne L_c)⟩

/-- **UVD4a (`swapDefect4D_le_of_iterStapled_chain` — `r`-STEP STAPLED `swapDefect4D` TRANSFER):**
    Along any `r`-step dyadic ladder `(βLadder k, 2^k * L_c)` (`k = 0 .. r`) where each doubling step
    `k → k + 1` obeys the `stapledBlockKer` tilted-Gibbs shift bound with error `εSeq k`, the bare
    ultraviolet swap defect at `(βLadder r, 2^r * L_c)` satisfies
      `swapDefect4D G s (βLadder r) (2 ^ r * L_c) ≤ swapDefect4D G s (βLadder 0) L_c + ∑_{k < r} εSeq k`! -/
theorem swapDefect4D_le_of_iterStapled_chain
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (aSeq βLadder εSeq : ℕ → ℝ) (L_c : ℕ) [NeZero L_c] :
    ∀ (r : ℕ),
      (∀ k ≤ r, 0 ≤ βLadder k) →
      (∀ k < r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        2 * tiltedExpect4D G s (βLadder k)
              (polymerRem G
                (stapledBlockKer G (Nf := boxHalf4D (2 * (2 ^ k * L_c))) (Nc := boxHalf4D (2 ^ k * L_c))
                  s (aSeq k)) s (βLadder (k + 1)) (βLadder k)) t
              (polymerRem G
                (stapledBlockKer G (Nf := boxHalf4D (2 * (2 ^ k * L_c))) (Nc := boxHalf4D (2 ^ k * L_c))
                  s (aSeq k)) s (βLadder (k + 1)) (βLadder k)) -
          tiltedExpect4D G s (βLadder k)
              (polymerRem G
                (stapledBlockKer G (Nf := boxFull4D (2 * (2 ^ k * L_c))) (Nc := boxFull4D (2 ^ k * L_c))
                  s (aSeq k)) s (βLadder (k + 1)) (βLadder k)) t
              (polymerRem G
                (stapledBlockKer G (Nf := boxFull4D (2 * (2 ^ k * L_c))) (Nc := boxFull4D (2 ^ k * L_c))
                  s (aSeq k)) s (βLadder (k + 1)) (βLadder k)) ≤ εSeq k) →
      swapDefect4D G s (βLadder r) (2 ^ r * L_c) ≤
        swapDefect4D G s (βLadder 0) L_c + ∑ k ∈ Finset.range r, εSeq k
  | 0, _, _ => by simp
  | r + 1, hβ_nn, hbnd => by
    have ih := swapDefect4D_le_of_iterStapled_chain G hs aSeq βLadder εSeq L_c r
      (fun k hk ↦ hβ_nn k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hbnd k (Nat.lt_succ_of_lt hk))
    have hstep := swapDefect4D_le_of_stapled_tilted_shift G (L_c := 2 ^ r * L_c)
      hs (aSeq r) (hβ_nn (r + 1) le_rfl) (hβ_nn r (Nat.le_succ r))
      (hbnd r (Nat.lt_succ_self r))
    have hmul : 2 ^ (r + 1) * L_c = 2 * (2 ^ r * L_c) := by rw [pow_succ', mul_assoc]
    rw [hmul, Finset.sum_range_succ]
    linarith

private lemma geom_partial_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ r : ℕ, (∑ k ∈ Finset.range r, q ^ k) ≤ 1 / (1 - q)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    have h1 : 0 < 1 - q := sub_pos.mpr hq1
    exact div_nonneg zero_le_one h1.le
  | r + 1 => by
    have h1 : 0 < 1 - q := sub_pos.mpr hq1
    have hprod : (1 - q) * (∑ k ∈ Finset.range (r + 1), q ^ k) = 1 - q ^ (r + 1) := by
      clear geom_partial_sum_le
      induction r with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]
        ring
    have hq_pow_nn : 0 ≤ q ^ (r + 1) := pow_nonneg hq0 _
    rw [le_div_iff₀ h1, mul_comm]
    linarith

/-- **UVD4b (`exp_linear_partial_sum_le` — UNIFORM PEIERLS POLYMER SERIES CEILING):**
    For every `C ≥ 0`, `c > 0`, `d > 0`, `b : ℝ`, and arbitrary step count `r : ℕ`:
      `∑_{k < r} C exp(-c (b + k d)) ≤ (C / (1 - exp(-c d))) · exp(-c b)`
    with an `r`-independent constant! -/
theorem exp_linear_partial_sum_le
    {C c d : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hd : 0 < d) (b : ℝ) (r : ℕ) :
    (∑ k ∈ Finset.range r, C * Real.exp (-(c * (b + (k : ℝ) * d)))) ≤
      (C / (1 - Real.exp (-(c * d)))) * Real.exp (-(c * b)) := by
  let q : ℝ := Real.exp (-(c * d))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hterm : ∀ k : ℕ,
      C * Real.exp (-(c * (b + (k : ℝ) * d))) = (C * Real.exp (-(c * b))) * q ^ k := by
    intro k
    have hexp : -(c * (b + (k : ℝ) * d)) = -(c * b) + (k : ℕ) * (-(c * d)) := by ring
    rw [hexp, Real.exp_add, Real.exp_nat_mul]
    dsimp [q]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc (C * Real.exp (-(c * b))) * (∑ k ∈ Finset.range r, q ^ k)
      ≤ (C * Real.exp (-(c * b))) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_partial_sum_le hq0 hq1 r)
          (mul_nonneg hC (Real.exp_pos _).le)
    _ = (C / (1 - q)) * Real.exp (-(c * b)) := by ring

private lemma inv_sq_shifted_telescoping {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 : ℝ) / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2) ≤
      (1 / d) * (1 / b - 1 / (b + (n : ℝ) * d))
  | 0 => by simp
  | n + 1 => by
    have ih := inv_sq_shifted_telescoping hb hd n
    rw [Finset.sum_range_succ]
    let x : ℝ := b + (n : ℝ) * d
    let y : ℝ := b + ((n + 1 : ℕ) : ℝ) * d
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hy_eq : y = x + d := by dsimp [x, y]; push_cast; ring
    have hy_pos : 0 < y := by linarith
    have hxy_le : x * y ≤ y ^ 2 := by nlinarith
    have hstep_le : 1 / y ^ 2 ≤ (1 / d) * (1 / x - 1 / y) := by
      have htel_id : (1 / d) * (1 / x - 1 / y) = 1 / (x * y) := by
        rw [hy_eq]
        field_simp [hd.ne', hx_pos.ne', (show x + d ≠ 0 by linarith)]
        ring
      rw [htel_id]
      exact one_div_le_one_div_of_le (mul_pos hx_pos hy_pos) hxy_le
    change (∑ k ∈ Finset.range n, (1 : ℝ) / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2) + 1 / y ^ 2 ≤
      (1 / d) * (1 / b - 1 / y)
    have hlin : (1 / d) * (1 / b - 1 / x) + (1 / d) * (1 / x - 1 / y) =
        (1 / d) * (1 / b - 1 / y) := by ring
    linarith

/-- **UVD4c (`inv_sq_linear_partial_sum_le` — UNIFORM INVERSE-SQUARE SERIES CEILING):**
    For every `C ≥ 0`, `b > 0`, `d > 0`, and arbitrary step count `r : ℕ`:
      `∑_{k < r} C / (b + k d)² ≤ C / b² + C / (d · b)`
    proving that `O(1 / β_j²)` two-loop and Symanzik boundary shifts sum to a finite `r`-independent
    ceiling across arbitrarily many ultraviolet scales (in sharp contrast to `O(1 / β_j)`!). -/
theorem inv_sq_linear_partial_sum_le
    {C b d : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hd : 0 < d) :
    ∀ r : ℕ, (∑ k ∈ Finset.range r, C / (b + (k : ℝ) * d) ^ 2) ≤
      C / b ^ 2 + C / (d * b)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have htail : (∑ k ∈ Finset.range n, C / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2) ≤ C / (d * b) := by
      have hrew : (∑ k ∈ Finset.range n, C / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2) =
          C * ∑ k ∈ Finset.range n, (1 : ℝ) / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew]
      have htel := inv_sq_shifted_telescoping hb hd n
      have hpos_end : 0 ≤ 1 / (b + (n : ℝ) * d) := by positivity
      have h1 : (1 / d) * (1 / b - 1 / (b + (n : ℝ) * d)) ≤ 1 / (d * b) := by
        have h2 : 1 / b - 1 / (b + (n : ℝ) * d) ≤ 1 / b := by linarith
        calc (1 / d) * (1 / b - 1 / (b + (n : ℝ) * d))
            ≤ (1 / d) * (1 / b) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 / (d * b) := by ring
      calc C * (∑ k ∈ Finset.range n, (1 : ℝ) / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2)
          ≤ C * (1 / (d * b)) := mul_le_mul_of_nonneg_left (htel.trans h1) hC
        _ = C / (d * b) := by ring
    linarith

end MultiscaleSwapDefectAndSummability

/-!
## Step 5: Concrete Fine-Fibre Small/Large-Field Split and Non-Abelian Tree-Plaquette Confinement (`UVD5`)

Why does fixing the `15 |Nc|` intra-block spanning-tree links to `1 ∈ G` (`extendTreeOne W`) prevent
internal non-tree gluons from wandering freely inside a `2^4` cell whenever all fine plaquettes in that
cell stay near the identity?

1. **Exact Non-Abelian Group Tree-Plaquette Factorization (`UVD5a`):**
   On `U = extendTreeOne W`, every tree bond equals `1 ∈ G`. For any intra-block bond
   `(blockSite4D x ξ, μ)` (`ξ μ = false`) and any higher bit `ν > μ` above which `ξ` vanishes,
   both `ν`-directed side rails of the `(μ, ν)` plaquette at `ξ' = Function.update ξ ν false` belong
   to `treeLinkFinset` and therefore equal `1 ∈ G`. Consequently, in **every** non-abelian group `G`
   (with zero Baker–Campbell–Hausdorff remainder), clearing bit `ν` multiplies the link on the left by
   `(plaquetteHolonomy4D U p)⁻¹`! Iterating across at most three higher bits expresses every intra-block
   bond on `extendTreeOne W` as an exact product `g₃⁻¹ * (g₂⁻¹ * g₁⁻¹)` of at most three inverted cell
   plaquette holonomies, bounding its representation trace deficit by `14 * δ`.

2. **Concrete Small/Large-Field Decomposition of `coarseBoltzmann4D` and `polymerRem` (`UVD5b`):**
   Partitioning the fine configuration space into the open gauge- and translation-invariant regular
   domain `fineSmallFieldEvent s d δ Nf` (`∀ p, d - s(U_p) < δ`) and its large-field complement
   `fineLargeFieldEvent s d δ Nf` splits `coarseBoltzmann4D` into `coarseBoltzmannSmallField +
   coarseBoltzmannLargeField` with `0 < coarseBoltzmannSmallField`, exact `49 |Nc|` `nonTreeHaar4D`
   representation, and exact remainder identity
   `polymerRem = polymerRemSmallField + log(1 + coarseBoltzmannLargeField / coarseBoltzmannSmallField)`,
   while coarse integration reduces `∫_V coarseBoltzmannLargeField` directly to `wilsonProb4D`!
-/

section ConcreteSmallLargeFieldSplit

private lemma shiftSite4D_blockSite4D_intra {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x ξ) ν =
      blockSite4D (Nf := Nf) x (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ, add_assoc]
  · simp [shiftSite4D, blockSite4D, fineOffset, boolStep, h]

private lemma mem_treeLinkFinset_tail_false {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ : Fin 4}
    (htail : ∀ ρ : Fin 4, μ ≤ ρ → ξ ρ = false) :
    (blockSite4D (Nf := Nf) x ξ, μ) ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  let η : Fin 4 → Bool := Function.update ξ μ true
  have hne : η ≠ fun _ ↦ false := by
    intro h0
    have := congrFun h0 μ
    simp [η] at this
  refine Finset.mem_image.mpr ⟨⟨x, ⟨η, hne⟩⟩, Finset.mem_univ _, ?_⟩
  have hax : lastTrueAxis η = μ := by
    fin_cases μ
    · have h1 : η 1 = false := by simp [η, htail 1 (by decide)]
      have h2 : η 2 = false := by simp [η, htail 2 (by decide)]
      have h3 : η 3 = false := by simp [η, htail 3 (by decide)]
      simp [lastTrueAxis, h1, h2, h3]
    · have h2 : η 2 = false := by simp [η, htail 2 (by decide)]
      have h3 : η 3 = false := by simp [η, htail 3 (by decide)]
      have h1 : η 1 = true := by simp [η]
      simp [lastTrueAxis, h1, h2, h3]
    · have h3 : η 3 = false := by simp [η, htail 3 (by decide)]
      have h2 : η 2 = true := by simp [η]
      simp [lastTrueAxis, h2, h3]
    · have h3 : η 3 = true := by simp [η]
      simp [lastTrueAxis, h3]
  have hpar : treeParentParity η = ξ := by
    unfold treeParentParity
    rw [hax]
    funext ρ
    by_cases hρ : ρ = μ
    · subst hρ; simp [η, htail ρ le_rfl]
    · simp [η, hρ]
  simp [intraBlockTreeLink, hax, hpar]

private lemma extendTreeOne_eq_one_of_mem {G : Type*} [One G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (W : NonTreeLink4D Nc Nf → G)
    {e : Link4D Nf} (he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)) :
    extendTreeOne W e = 1 := by
  simp [extendTreeOne, he]

/-- Single bit-clearing step in a general non-abelian group `G`: on `U = extendTreeOne W`, clearing
    bit `ν > μ` (`∀ ρ > ν, ξ ρ = false`) multiplies `U(blockSite4D x ξ', μ)` on the left by `g⁻¹`,
    where `g = 1` when `ξ ν = false` and `g = plaquetteHolonomy4D U (blockSite4D x ξ', ⟨(μ, ν), hμν⟩)`
    when `ξ ν = true`. -/
private lemma intra_clear_bit_group_step {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (W : NonTreeLink4D Nc Nf → G) (x : Site4D Nc) {ξ : Fin 4 → Bool} {μ ν : Fin 4}
    (hξμ : ξ μ = false) (hμν : μ < ν)
    (habove : ∀ ρ : Fin 4, ν < ρ → ξ ρ = false) :
    let ξ' := Function.update ξ ν false
    (ξ' μ = false ∧ ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false) ∧
    ∃ g : G,
      (g = 1 ∨ ∃ (ζ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        g = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      extendTreeOne W (blockSite4D (Nf := Nf) x ξ, μ) =
        g⁻¹ * extendTreeOne W (blockSite4D (Nf := Nf) x ξ', μ) := by
  intro ξ'
  let U := extendTreeOne W
  have hne_μν : μ ≠ ν := ne_of_lt hμν
  have hξ'μ : ξ' μ = false := by simp [ξ', hne_μν, hξμ]
  have htail' : ∀ ρ : Fin 4, ν ≤ ρ → ξ' ρ = false := by
    intro ρ hνρ
    rcases eq_or_lt_of_le hνρ with rfl | hlt
    · simp [ξ']
    · have hne_ρν : ρ ≠ ν := ne_of_gt hlt
      simp [ξ', hne_ρν, habove ρ hlt]
  refine ⟨⟨hξ'μ, htail'⟩, ?_⟩
  by_cases hξν : ξ ν = true
  · let pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := ⟨(μ, ν), hμν⟩
    let p : Plaquette4D Nf := (blockSite4D (Nf := Nf) x ξ', pq)
    have hrail1 : U (blockSite4D (Nf := Nf) x ξ', ν) = 1 :=
      extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x htail')
    have hshift_μ : shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ =
        blockSite4D (Nf := Nf) x (Function.update ξ' μ true) :=
      shiftSite4D_blockSite4D_intra x hξ'μ
    have hrail2 : U (shiftSite4D (blockSite4D (Nf := Nf) x ξ') μ, ν) = 1 := by
      rw [hshift_μ]
      refine extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x fun ρ hνρ ↦ ?_)
      have hρμ : ρ ≠ μ := ne_of_gt (lt_of_lt_of_le hμν hνρ)
      simp [hρμ, htail' ρ hνρ]
    have hshift_ν : shiftSite4D (blockSite4D (Nf := Nf) x ξ') ν =
        blockSite4D (Nf := Nf) x ξ := by
      rw [shiftSite4D_blockSite4D_intra x (by simp [ξ'])]
      congr 1
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν]
      · simp [ξ', h]
    have hplaq : plaquetteHolonomy4D U p =
        U (blockSite4D (Nf := Nf) x ξ', μ) * (U (blockSite4D (Nf := Nf) x ξ, μ))⁻¹ := by
      unfold plaquetteHolonomy4D
      dsimp only [p, pq]
      rw [hrail1, hrail2, hshift_ν]
      group
    refine ⟨plaquetteHolonomy4D U p, Or.inr ⟨ξ', pq, rfl⟩, ?_⟩
    dsimp only [U] at hplaq ⊢
    rw [hplaq]
    group
  · have hξν_f : ξ ν = false := Bool.eq_false_iff.mpr hξν
    have hξ'_eq : ξ' = ξ := by
      funext ρ
      by_cases h : ρ = ν
      · subst h; simp [ξ', hξν_f]
      · simp [ξ', h]
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hξ'_eq, inv_one, one_mul]

/-- **UVD5a (`intraBlock_nonTree_eq_plaq_prod_and_deficit_le` — NON-ABELIAN TREE-PLAQUETTE CONFINEMENT):**
    On `extendTreeOne W` (where all `15 |Nc|` spanning-tree bonds equal `1 ∈ G`), for **every**
    coarse block `x : Site4D Nc`, parity `ξ : Fin 4 → Bool`, and axis `μ : Fin 4` with `ξ μ = false`:
    1. Exact nonlinear group factorization: `extendTreeOne W (blockSite4D x ξ, μ) = g₃⁻¹ * (g₂⁻¹ * g₁⁻¹)`
       where each `g_i` is either `1` or the holonomy of a fine plaquette originating inside block `x`;
    2. Representation trace-deficit confinement: for every unitary representation `R : ContUnitaryRep G d`
       and `δ ≥ 0`, if every plaquette originating in block `x` has deficit `≤ δ`, then
       `(d : ℝ) - charPlaq G R (extendTreeOne W (blockSite4D x ξ, μ)) ≤ 14 * δ`! -/
theorem intraBlock_nonTree_eq_plaq_prod_and_deficit_le
    {G : Type*} [Group G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (W : NonTreeLink4D Nc Nf → G) (x : Site4D Nc)
    {ξ : Fin 4 → Bool} {μ : Fin 4} (hξμ : ξ μ = false) :
    (∃ g₁ g₂ g₃ : G,
      (g₁ = 1 ∨ ∃ ζ pq, g₁ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      (g₂ = 1 ∨ ∃ ζ pq, g₂ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      (g₃ = 1 ∨ ∃ ζ pq, g₃ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      extendTreeOne W (blockSite4D (Nf := Nf) x ξ, μ) = g₃⁻¹ * (g₂⁻¹ * g₁⁻¹)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ →
      (∀ (ζ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (extendTreeOne W)
          (blockSite4D (Nf := Nf) x ζ, pq)) ≤ δ) →
      (d : ℝ) - charPlaq G R (extendTreeOne W (blockSite4D (Nf := Nf) x ξ, μ)) ≤ 14 * δ) := by
  have hex : ∃ g₁ g₂ g₃ : G,
      (g₁ = 1 ∨ ∃ ζ pq, g₁ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      (g₂ = 1 ∨ ∃ ζ pq, g₂ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      (g₃ = 1 ∨ ∃ ζ pq, g₃ = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) ∧
      extendTreeOne W (blockSite4D (Nf := Nf) x ξ, μ) = g₃⁻¹ * (g₂⁻¹ * g₁⁻¹) := by
    rcases (show μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 by fin_cases μ <;> simp) with rfl | rfl | rfl | rfl
    · obtain ⟨⟨h3μ, h3t⟩, g₃, hg₃, heq3⟩ := intra_clear_bit_group_step (Nf := Nf) W x hξμ (ν := 3)
        (by decide) (fun ρ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      obtain ⟨⟨h2μ, h2t⟩, g₂, hg₂, heq2⟩ := intra_clear_bit_group_step (Nf := Nf) W x h3μ (ν := 2)
        (by decide) (fun ρ hρ ↦ h3t ρ (by omega))
      let ξ2 := Function.update ξ3 2 false
      obtain ⟨⟨h1μ, h1t⟩, g₁, hg₁, heq1⟩ := intra_clear_bit_group_step (Nf := Nf) W x h2μ (ν := 1)
        (by decide) (fun ρ hρ ↦ h2t ρ (by omega))
      let ξ1 := Function.update ξ2 1 false
      have h0_one : extendTreeOne W (blockSite4D (Nf := Nf) x ξ1, 0) = 1 := by
        refine extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x fun ρ _ ↦ ?_)
        rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with rfl | rfl | rfl | rfl
        · exact h1μ
        · exact h1t 1 (by decide)
        · exact h1t 2 (by decide)
        · exact h1t 3 (by decide)
      refine ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, ?_⟩
      rw [heq3, heq2, heq1, h0_one, mul_one]
    · obtain ⟨⟨h3μ, h3t⟩, g₃, hg₃, heq3⟩ := intra_clear_bit_group_step (Nf := Nf) W x hξμ (ν := 3)
        (by decide) (fun ρ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      obtain ⟨⟨h2μ, h2t⟩, g₂, hg₂, heq2⟩ := intra_clear_bit_group_step (Nf := Nf) W x h3μ (ν := 2)
        (by decide) (fun ρ hρ ↦ h3t ρ (by omega))
      let ξ2 := Function.update ξ3 2 false
      have h1_one : extendTreeOne W (blockSite4D (Nf := Nf) x ξ2, 1) = 1 := by
        refine extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x fun ρ hρ ↦ ?_)
        rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with rfl | rfl | rfl | rfl
        · exact absurd hρ (by decide)
        · exact h2μ
        · exact h2t 2 (by decide)
        · exact h2t 3 (by decide)
      refine ⟨1, g₂, g₃, Or.inl rfl, hg₂, hg₃, ?_⟩
      rw [heq3, heq2, h1_one]; group
    · obtain ⟨⟨h3μ, h3t⟩, g₃, hg₃, heq3⟩ := intra_clear_bit_group_step (Nf := Nf) W x hξμ (ν := 3)
        (by decide) (fun ρ hρ ↦ by omega)
      let ξ3 := Function.update ξ 3 false
      have h2_one : extendTreeOne W (blockSite4D (Nf := Nf) x ξ3, 2) = 1 := by
        refine extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x fun ρ hρ ↦ ?_)
        rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with rfl | rfl | rfl | rfl
        · exact absurd hρ (by decide)
        · exact absurd hρ (by decide)
        · exact h3μ
        · exact h3t 3 (by decide)
      refine ⟨1, 1, g₃, Or.inl rfl, Or.inl rfl, hg₃, ?_⟩
      rw [heq3, h2_one]; group
    · have h3_one : extendTreeOne W (blockSite4D (Nf := Nf) x ξ, 3) = 1 := by
        refine extendTreeOne_eq_one_of_mem W (mem_treeLinkFinset_tail_false x fun ρ hρ ↦ ?_)
        rcases (show ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 by fin_cases ρ <;> simp) with rfl | rfl | rfl | rfl
        · exact absurd hρ (by decide)
        · exact absurd hρ (by decide)
        · exact absurd hρ (by decide)
        · exact hξμ
      refine ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
      rw [h3_one]; group
  refine ⟨hex, fun {δ} hδ hplaq ↦ ?_⟩
  obtain ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hprod⟩ := hex
  have hfac_le : ∀ {g : G},
      (g = 1 ∨ ∃ ζ pq, g = plaquetteHolonomy4D (extendTreeOne W) (blockSite4D (Nf := Nf) x ζ, pq)) →
      (d : ℝ) - charPlaq G R g⁻¹ ≤ δ := by
    intro g hg
    rw [charPlaq_inv G R g]
    rcases hg with rfl | ⟨ζ, pq, rfl⟩
    · rw [charPlaq_one_dim R, sub_self]
      exact hδ
    · exact hplaq ζ pq
  have hb1 := hfac_le hg₁
  have hb2 := hfac_le hg₂
  have hb3 := hfac_le hg₃
  have hm21 := deficit_mul_le R g₂⁻¹ g₁⁻¹
  have hm321 := deficit_mul_le R g₃⁻¹ (g₂⁻¹ * g₁⁻¹)
  rw [hprod]
  linarith

/-- Open small-field configuration event `{U | ∀ p, d - s(U_p) < δ}` on `Link4D Nf → G`. -/
def fineSmallFieldEvent {G : Type*} [Group G]
    (s : G → ℝ) (d : ℕ) (δ : ℝ) (Nf : Fin 4 → ℕ) : Set (Link4D Nf → G) :=
  {U | ∀ p : Plaquette4D Nf, (d : ℝ) - s (plaquetteHolonomy4D U p) < δ}

/-- Complementary large-field configuration event `(fineSmallFieldEvent s d δ Nf)ᶜ`. -/
def fineLargeFieldEvent {G : Type*} [Group G]
    (s : G → ℝ) (d : ℕ) (δ : ℝ) (Nf : Fin 4 → ℕ) : Set (Link4D Nf → G) :=
  (fineSmallFieldEvent s d δ Nf)ᶜ

theorem isOpen_fineSmallFieldEvent {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (d : ℕ) (δ : ℝ) (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] :
    IsOpen (fineSmallFieldEvent s d δ Nf) := by
  have heq : fineSmallFieldEvent s d δ Nf =
      ⋂ p : Plaquette4D Nf,
        (fun U : Link4D Nf → G ↦ (d : ℝ) - s (plaquetteHolonomy4D U p)) ⁻¹' Set.Iio δ := by
    ext U
    simp [fineSmallFieldEvent]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_Iio.preimage ?_
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  change Continuous fun U : Link4D Nf → G ↦
    (d : ℝ) - s (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹)
  exact continuous_const.sub (hs.comp
    ((((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
      (continuous_apply (shiftSite4D x ν, μ)).inv).mul
     (continuous_apply (x, ν)).inv))

private lemma fineSmallFieldEvent_gauge_iff {G : Type*} [Group G]
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (d : ℕ) (δ : ℝ) {Nf : Fin 4 → ℕ} (g : Site4D Nf → G) (U : Link4D Nf → G) :
    gaugeTransform4D g U ∈ fineSmallFieldEvent s d δ Nf ↔ U ∈ fineSmallFieldEvent s d δ Nf := by
  change (∀ p : Plaquette4D Nf, (d : ℝ) - s (plaquetteHolonomy4D (gaugeTransform4D g U) p) < δ) ↔
    (∀ p : Plaquette4D Nf, (d : ℝ) - s (plaquetteHolonomy4D U p) < δ)
  simp only [plaquetteHolonomy4D_gaugeTransform, hs_conj]

private lemma fineSmallFieldEvent_shift_iff {G : Type*} [Group G] [MeasurableSpace G]
    (s : G → ℝ) (d : ℕ) (δ : ℝ) {Nf : Fin 4 → ℕ} (v : Site4D Nf) (U : Link4D Nf → G) :
    Aperanton.Peristrophe.shiftConfig v U ∈ fineSmallFieldEvent s d δ Nf ↔
      U ∈ fineSmallFieldEvent s d δ Nf := by
  constructor
  · intro h p
    rcases p with ⟨y, pq⟩
    have hp := h (y + v, pq)
    rwa [Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig v U y pq] at hp
  · intro h p
    rcases p with ⟨y, pq⟩
    have hp := h (y - v, pq)
    have hsh : plaquetteHolonomy4D (Aperanton.Peristrophe.shiftConfig v U) (y, pq) =
        plaquetteHolonomy4D U (y - v, pq) := by
      have h1 := Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig v U (y - v) pq
      rwa [sub_add_cancel] at h1
    rwa [hsh]

/-- Concrete small-field part of `coarseBoltzmann4D` under `stapledBlockKer`. -/
def coarseBoltzmannSmallField (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (d : ℕ) (δ a β : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    (fineSmallFieldEvent s d δ Nf).indicator
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U) U
    ∂(linkHaar4D G Nf)

/-- Concrete large-field part of `coarseBoltzmann4D` under `stapledBlockKer`. -/
def coarseBoltzmannLargeField (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (d : ℕ) (δ a β : ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G,
    (fineLargeFieldEvent s d δ Nf).indicator
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U) U
    ∂(linkHaar4D G Nf)

/-- Small-field polymer remainder `log (coarseBoltzmannSmallField / wilsonBoltzmann4D s b)`. -/
def polymerRemSmallField (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (d : ℕ) (δ a β b : ℝ) (V : Link4D Nc → G) : ℝ :=
  Real.log (coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β V /
    wilsonBoltzmann4D s b V)

/-- **UVD5b (`coarseBoltzmann4D_small_large_split_and_polymerRem_eq` — CONCRETE SMALL/LARGE-FIELD SPLIT):**
    For every class function `s` (`hs : Continuous s`, `hs_conj`, `s 1 = d`), doubled torus `Nf = 2 * Nc`,
    threshold `δ > 0`, parameters `a β b : ℝ`, and coarse configuration `V : Link4D Nc → G`:
    1. `0 < coarseBoltzmannSmallField G s d δ a β V` and `0 ≤ coarseBoltzmannLargeField G s d δ a β V`;
    2. `coarseBoltzmann4D = coarseBoltzmannSmallField + coarseBoltzmannLargeField`;
    3. Both parts are coarse-gauge-invariant and coarse-translation-invariant;
    4. `coarseBoltzmannSmallField` equals the `49 |Nc|`-bond `nonTreeHaar4D` integral over
       `{W | extendTreeOne W ∈ fineSmallFieldEvent s d δ Nf}`;
    5. `polymerRem = polymerRemSmallField + log(1 + Z_LF / Z_SF)` with
       `0 ≤ log(1 + Z_LF / Z_SF) ≤ Z_LF / Z_SF`! -/
theorem coarseBoltzmann4D_small_large_split_and_polymerRem_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {d : ℕ} (hs1 : s 1 = (d : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (a β b : ℝ) (V : Link4D Nc → G) :
    let Z_sf := coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β V
    let Z_lf := coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β V
    0 < Z_sf ∧
    0 ≤ Z_lf ∧
    coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V = Z_sf + Z_lf ∧
    (∀ g_c : Site4D Nc → G,
      coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β (gaugeTransform4D g_c V) = Z_sf ∧
      coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β (gaugeTransform4D g_c V) = Z_lf) ∧
    (∀ v : Site4D Nc,
      coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β
        (Aperanton.Peristrophe.shiftConfig v V) = Z_sf ∧
      coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β
        (Aperanton.Peristrophe.shiftConfig v V) = Z_lf) ∧
    Z_sf = (∫ W : NonTreeLink4D Nc Nf → G,
      {W : NonTreeLink4D Nc Nf → G | extendTreeOne W ∈ fineSmallFieldEvent s d δ Nf}.indicator
        (fun W ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) V *
          wilsonBoltzmann4D s β (extendTreeOne W)) W
      ∂(nonTreeHaar4D G Nc Nf)) ∧
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V =
      polymerRemSmallField G (Nf := Nf) (Nc := Nc) s d δ a β b V + Real.log (1 + Z_lf / Z_sf) ∧
    0 ≤ Real.log (1 + Z_lf / Z_sf) ∧
    Real.log (1 + Z_lf / Z_sf) ≤ Z_lf / Z_sf := by
  intro Z_sf Z_lf
  let S := fineSmallFieldEvent s d δ Nf
  have hS_open : IsOpen S := isOpen_fineSmallFieldEvent hs d δ Nf
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hL_meas : MeasurableSet (fineLargeFieldEvent s d δ Nf) := hS_meas.compl
  let w : (Link4D Nf → G) → ℝ := fun U ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U
  have hw_cont : Continuous w :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul
      (continuous_wilsonBoltzmann4D G hs β)
  have hw_int : Integrable w (linkHaar4D G Nf) := integrable_continuous_linkHaar4D G hw_cont
  -- 1. Strict positivity `0 < Z_sf` and nonnegativity `0 ≤ Z_lf`:
  have h1_mem : (1 : Link4D Nf → G) ∈ S := by
    intro p
    have hp1 : plaquetteHolonomy4D (1 : Link4D Nf → G) p = 1 := by
      unfold plaquetteHolonomy4D; simp
    rw [hp1, hs1, sub_self]
    exact hδ
  haveI : (linkHaar4D G Nf).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hm_ne : (linkHaar4D G Nf) S ≠ 0 := hS_open.measure_ne_zero (linkHaar4D G Nf) ⟨1, h1_mem⟩
  have hm_pos : 0 < ((linkHaar4D G Nf) S).toReal :=
    ENNReal.toReal_pos hm_ne (measure_ne_top (linkHaar4D G Nf) S)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  have hw₀_pos : 0 < w u₀ := mul_pos (stapledBlockKer_pos G hs a u₀ V) (Real.exp_pos _)
  have hZsf_pos : 0 < Z_sf := by
    have hind_le : ∀ U : Link4D Nf → G, S.indicator (fun _ ↦ w u₀) U ≤ S.indicator w U := by
      intro U
      by_cases hU : U ∈ S
      · simp only [Set.indicator_of_mem hU]
        exact hu₀ (Set.mem_univ U)
      · simp [Set.indicator_of_notMem hU]
    have hmono := integral_mono ((integrable_const (w u₀)).indicator hS_meas)
      (hw_int.indicator hS_meas) hind_le
    rw [integral_indicator_const (w u₀) hS_meas, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos hm_pos hw₀_pos) hmono
  have hZlf_nn : 0 ≤ Z_lf := by
    refine integral_nonneg fun U ↦ ?_
    by_cases hU : U ∈ fineLargeFieldEvent s d δ Nf
    · rw [Set.indicator_of_mem hU]
      exact (mul_pos (stapledBlockKer_pos G hs a U V) (Real.exp_pos _)).le
    · simp [Set.indicator_of_notMem hU]
  -- 2. Exact sum `coarseBoltzmann4D = Z_sf + Z_lf`:
  have hsum_eq : coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V =
      Z_sf + Z_lf := by
    change (∫ U : Link4D Nf → G, w U ∂(linkHaar4D G Nf)) =
      (∫ U : Link4D Nf → G, S.indicator w U ∂(linkHaar4D G Nf)) +
        (∫ U : Link4D Nf → G, (fineLargeFieldEvent s d δ Nf).indicator w U ∂(linkHaar4D G Nf))
    rw [← integral_add (hw_int.indicator hS_meas) (hw_int.indicator hL_meas)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    exact congr_fun (Set.indicator_self_add_compl S w).symm U
  -- 3. Coarse gauge invariance of `Z_sf` and `Z_lf`:
  have hgauge : ∀ g_c : Site4D Nc → G,
      coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β (gaugeTransform4D g_c V) = Z_sf ∧
      coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β (gaugeTransform4D g_c V) = Z_lf := by
    intro g_c
    let g : Site4D Nf → G := fineLiftGauge g_c
    have hgc : coarseGaugeOf (Nc := Nc) g = g_c := coarseGaugeOf_fineLiftGauge hNf g_c
    let me := (gaugeHomeomorph4D G (N := Nf) g).toMeasurableEquiv
    have hmp : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
      measurePreserving_gaugeTransform4D G (N := Nf) g
    constructor
    · dsimp only [Z_sf, coarseBoltzmannSmallField]
      conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      have hmem_iff := fineSmallFieldEvent_gauge_iff hs_conj d δ g U
      by_cases hU : U ∈ S
      · have hgU : gaugeTransform4D g U ∈ S := hmem_iff.mpr hU
        change S.indicator _ (gaugeTransform4D g U) = S.indicator _ U
        rw [Set.indicator_of_mem hgU, Set.indicator_of_mem hU, ← hgc,
          stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
          wilsonBoltzmann4D_gauge_invariant s hs_conj β g U]
      · have hgU : gaugeTransform4D g U ∉ S := fun h ↦ hU (hmem_iff.mp h)
        change S.indicator _ (gaugeTransform4D g U) = S.indicator _ U
        rw [Set.indicator_of_notMem hgU, Set.indicator_of_notMem hU]
    · dsimp only [Z_lf, coarseBoltzmannLargeField, fineLargeFieldEvent]
      conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      have hmem_iff := fineSmallFieldEvent_gauge_iff hs_conj d δ g U
      by_cases hU : U ∈ Sᶜ
      · have hgU : gaugeTransform4D g U ∈ Sᶜ := fun h ↦ hU (hmem_iff.mp h)
        change Sᶜ.indicator _ (gaugeTransform4D g U) = Sᶜ.indicator _ U
        rw [Set.indicator_of_mem hgU, Set.indicator_of_mem hU, ← hgc,
          stapledBlockKer_gauge_covariant G hNf hs hs_conj a g U V,
          wilsonBoltzmann4D_gauge_invariant s hs_conj β g U]
      · have hU_in : U ∈ S := Set.notMem_compl_iff.mp hU
        have hgU : gaugeTransform4D g U ∉ Sᶜ := Set.notMem_compl_iff.mpr (hmem_iff.mpr hU_in)
        change Sᶜ.indicator _ (gaugeTransform4D g U) = Sᶜ.indicator _ U
        rw [Set.indicator_of_notMem hgU, Set.indicator_of_notMem hU]
  -- 4. Coarse translation invariance of `Z_sf` and `Z_lf`:
  have hshift : ∀ v : Site4D Nc,
      coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) s d δ a β
        (Aperanton.Peristrophe.shiftConfig v V) = Z_sf ∧
      coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β
        (Aperanton.Peristrophe.shiftConfig v V) = Z_lf := by
    intro v
    have hmp := Aperanton.Peristrophe.measurePreserving_shiftConfig
      (G := G) (N := Nf) (dblSite4D (Nf := Nf) v)
    constructor
    · dsimp only [Z_sf, coarseBoltzmannSmallField]
      conv_lhs =>
        rw [← hmp.map_eq,
          (Aperanton.Peristrophe.shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      have hmem_iff := fineSmallFieldEvent_shift_iff s d δ (dblSite4D (Nf := Nf) v) U
      by_cases hU : U ∈ S
      · have hsU : Aperanton.Peristrophe.shiftConfig (dblSite4D (Nf := Nf) v) U ∈ S := hmem_iff.mpr hU
        dsimp only
        rw [Set.indicator_of_mem hsU, Set.indicator_of_mem hU,
          stapledBlockKer_shift_covariant G hNf s a v U V,
          Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig]
      · have hsU : Aperanton.Peristrophe.shiftConfig (dblSite4D (Nf := Nf) v) U ∉ S :=
          fun h ↦ hU (hmem_iff.mp h)
        dsimp only
        rw [Set.indicator_of_notMem hsU, Set.indicator_of_notMem hU]
    · dsimp only [Z_lf, coarseBoltzmannLargeField, fineLargeFieldEvent]
      conv_lhs =>
        rw [← hmp.map_eq,
          (Aperanton.Peristrophe.shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      have hmem_iff := fineSmallFieldEvent_shift_iff s d δ (dblSite4D (Nf := Nf) v) U
      by_cases hU : U ∈ Sᶜ
      · have hsU : Aperanton.Peristrophe.shiftConfig (dblSite4D (Nf := Nf) v) U ∈ Sᶜ :=
          fun h ↦ hU (hmem_iff.mp h)
        dsimp only
        rw [Set.indicator_of_mem hsU, Set.indicator_of_mem hU,
          stapledBlockKer_shift_covariant G hNf s a v U V,
          Aperanton.Peristrophe.wilsonBoltzmann4D_shiftConfig]
      · have hU_in : U ∈ S := Set.notMem_compl_iff.mp hU
        have hsU : Aperanton.Peristrophe.shiftConfig (dblSite4D (Nf := Nf) v) U ∉ Sᶜ :=
          Set.notMem_compl_iff.mpr (hmem_iff.mpr hU_in)
        dsimp only
        rw [Set.indicator_of_notMem hsU, Set.indicator_of_notMem hU]
  -- 5. Exact `49 |Nc|` `nonTreeHaar4D` integral representation of `Z_sf`:
  have hnonTree : Z_sf = (∫ W : NonTreeLink4D Nc Nf → G,
      {W : NonTreeLink4D Nc Nf → G | extendTreeOne W ∈ S}.indicator
        (fun W ↦ w (extendTreeOne W)) W
      ∂(nonTreeHaar4D G Nc Nf)) := by
    dsimp only [Z_sf, coarseBoltzmannSmallField]
    let P : Link4D Nf → Prop := fun e ↦ e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    let me := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ G) P
    let μ_tr : Measure (Subtype P → G) :=
      @Measure.pi (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _ (fun _ ↦ probHaar G)
    haveI : IsProbabilityMeasure μ_tr :=
      @Measure.pi.instIsProbabilityMeasure (Subtype P) (fun _ ↦ G) (Subtype.fintype P) _
        (fun _ ↦ probHaar G) _
    have hmp_prod : MeasurePreserving me.symm (μ_tr.prod (nonTreeHaar4D G Nc Nf)) (linkHaar4D G Nf) :=
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D Nf ↦ probHaar G) P).symm
    have hsymm_eq : ∀ p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G),
        me.symm p = mergeTreeNonTree p.1 p.2 := by
      rintro ⟨U_tr, W⟩; funext e
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf) <;>
        simp [me, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
          mergeTreeNonTree, P, he]
    have hmerge_cont : Continuous fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
        mergeTreeNonTree p.1 p.2 := by
      refine continuous_pi fun e ↦ ?_
      unfold mergeTreeNonTree
      by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he, ↓reduceDIte]
        exact (continuous_apply (⟨e, he⟩ : TreeLink4D Nc Nf)).comp continuous_fst
      · simp only [he, ↓reduceDIte]
        exact (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)).comp continuous_snd
    have hext_cont : Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
      refine continuous_pi fun e ↦ ?_
      unfold extendTreeOne
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    rw [← hmp_prod.map_eq, me.symm.measurableEmbedding.integral_map]
    have hInt_prod : Integrable (fun p : (TreeLink4D Nc Nf → G) × (NonTreeLink4D Nc Nf → G) ↦
        (S.indicator w) (me.symm p)) (μ_tr.prod (nonTreeHaar4D G Nc Nf)) := by
      have hc : Continuous fun p ↦ w (me.symm p) := by
        simp_rw [hsymm_eq]; exact hw_cont.comp hmerge_cont
      have hci : Integrable (fun p ↦ w (me.symm p)) (μ_tr.prod (nonTreeHaar4D G Nc Nf)) :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpre_meas : MeasurableSet (me.symm ⁻¹' S) := hS_meas.preimage me.symm.measurable
      exact (hci.indicator hpre_meas).congr (Filter.Eventually.of_forall fun p ↦ rfl)
    rw [MeasureTheory.integral_prod _ hInt_prod]
    set I₀ : ℝ := ∫ W : NonTreeLink4D Nc Nf → G,
      {W : NonTreeLink4D Nc Nf → G | extendTreeOne W ∈ S}.indicator (fun W ↦ w (extendTreeOne W)) W
      ∂(nonTreeHaar4D G Nc Nf)
    have hslice : ∀ U_tr : TreeLink4D Nc Nf → G,
        (∫ W : NonTreeLink4D Nc Nf → G, (S.indicator w) (me.symm (U_tr, W)) ∂(nonTreeHaar4D G Nc Nf)) =
          I₀ := by
      intro U_tr
      simp_rw [hsymm_eq]
      let g₀ : Site4D Nf → G := intraBlockTreeGauge hNf (mergeTreeNonTree U_tr (fun _ ↦ 1))
      have hg₀_c : coarseGaugeOf (Nc := Nc) g₀ = 1 := coarseGaugeOf_intraBlockTreeGauge hNf _
      let bilat : (NonTreeLink4D Nc Nf → G) → (NonTreeLink4D Nc Nf → G) :=
        fun W e ↦ g₀ e.1.1 * W e * (g₀ (shiftSite4D e.1.1 e.1.2))⁻¹
      have hbilat_mp : MeasurePreserving bilat (nonTreeHaar4D G Nc Nf) (nonTreeHaar4D G Nc Nf) := by
        have hbc : Continuous bilat :=
          continuous_pi fun e ↦ (continuous_const.mul (continuous_apply e)).mul continuous_const
        refine ⟨hbc.measurable, ?_⟩
        unfold nonTreeHaar4D
        symm
        refine Measure.pi_eq fun s_pi hs_pi ↦ ?_
        rw [Measure.map_apply hbc.measurable (MeasurableSet.univ_pi hs_pi)]
        have hpre : bilat ⁻¹' (Set.univ.pi s_pi) =
            Set.univ.pi (fun e : NonTreeLink4D Nc Nf ↦
              (fun u : G ↦ g₀ e.1.1 * u * (g₀ (shiftSite4D e.1.1 e.1.2))⁻¹) ⁻¹' (s_pi e)) := by
          ext W; simp [bilat]
        rw [hpre, Measure.pi_pi]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        exact (measurePreserving_bilateral_mul G (g₀ e.1.1)
          (g₀ (shiftSite4D e.1.1 e.1.2))⁻¹).measure_preimage (hs_pi e).nullMeasurableSet
      have hpt : ∀ W : NonTreeLink4D Nc Nf → G,
          (S.indicator w) (mergeTreeNonTree U_tr W) =
            {W' : NonTreeLink4D Nc Nf → G | extendTreeOne W' ∈ S}.indicator
              (fun W' ↦ w (extendTreeOne W')) (bilat W) := by
        intro W
        have hg_eq : intraBlockTreeGauge hNf (mergeTreeNonTree U_tr W) = g₀ :=
          intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by simp [mergeTreeNonTree, he]
        have hgt_eq : gaugeTransform4D g₀ (mergeTreeNonTree U_tr W) = extendTreeOne (bilat W) := by
          funext e
          by_cases he : e ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
            have hfix := intraBlockTreeGauge_fixes_tree hNf (mergeTreeNonTree U_tr W) t
            rw [hg_eq] at hfix; rw [hfix]; simp [extendTreeOne, he]
          · simp [extendTreeOne, he, bilat, gaugeTransform4D, mergeTreeNonTree]
        have hw_inv : w (gaugeTransform4D g₀ (mergeTreeNonTree U_tr W)) = w (mergeTreeNonTree U_tr W) := by
          dsimp [w]
          rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg₀_c _ V,
            wilsonBoltzmann4D_gauge_invariant s hs_conj β g₀ _]
        have hmem_iff := fineSmallFieldEvent_gauge_iff hs_conj d δ g₀ (mergeTreeNonTree U_tr W)
        rw [hgt_eq] at hw_inv hmem_iff
        by_cases hW : mergeTreeNonTree U_tr W ∈ S
        · have hbW : bilat W ∈ {W' : NonTreeLink4D Nc Nf → G | extendTreeOne W' ∈ S} :=
            hmem_iff.mpr hW
          rw [Set.indicator_of_mem hW, Set.indicator_of_mem hbW, hw_inv]
        · have hbW : bilat W ∉ {W' : NonTreeLink4D Nc Nf → G | extendTreeOne W' ∈ S} :=
            fun h ↦ hW (hmem_iff.mp h)
          rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem hbW]
      simp_rw [hpt]
      have hsm : AEStronglyMeasurable
          ({W' : NonTreeLink4D Nc Nf → G | extendTreeOne W' ∈ S}.indicator
            (fun W' ↦ w (extendTreeOne W')))
          (Measure.map bilat (nonTreeHaar4D G Nc Nf)) := by
        rw [hbilat_mp.map_eq]
        exact (hw_cont.comp hext_cont).aestronglyMeasurable.indicator
          (hS_meas.preimage hext_cont.measurable)
      have hmap := integral_map hbilat_mp.measurable.aemeasurable hsm
      rw [hbilat_mp.map_eq] at hmap
      exact hmap.symm
    simp_rw [hslice]
    simp [integral_const]
  -- 6. Exact `polymerRem` split and `0 ≤ log(1 + Z_lf / Z_sf) ≤ Z_lf / Z_sf`:
  have hratio_nn : 0 ≤ Z_lf / Z_sf := div_nonneg hZlf_nn hZsf_pos.le
  have h1p_pos : 0 < 1 + Z_lf / Z_sf := by linarith
  have hwb_pos : 0 < wilsonBoltzmann4D s b V := Real.exp_pos _
  have hprem_eq : polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V =
      polymerRemSmallField G (Nf := Nf) (Nc := Nc) s d δ a β b V + Real.log (1 + Z_lf / Z_sf) := by
    unfold polymerRem decoration polymerRemSmallField
    rw [hsum_eq]
    have hfac : (Z_sf + Z_lf) / wilsonBoltzmann4D s b V =
        (Z_sf / wilsonBoltzmann4D s b V) * (1 + Z_lf / Z_sf) := by
      field_simp [hwb_pos.ne', hZsf_pos.ne']
    rw [hfac, Real.log_mul (div_pos hZsf_pos hwb_pos).ne' h1p_pos.ne']
  have hlog_nn : 0 ≤ Real.log (1 + Z_lf / Z_sf) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + Z_lf / Z_sf) ≤ Z_lf / Z_sf := by
    have h := Real.log_le_sub_one_of_pos h1p_pos
    linarith
  exact ⟨hZsf_pos, hZlf_nn, hsum_eq, hgauge, hshift, hnonTree, hprem_eq, hlog_nn, hlog_le⟩

/-- **UVD5c (`coarseBoltzmannLargeField_integral_eq_wilsonProb4D`):**
    Integrating `coarseBoltzmannLargeField` over all coarse configurations `V : Link4D Nc → G`
    eliminates `stapledBlockKer` identically (`∫_V K_a(U, V) dV = 1`) and equals
    `wilsonPartition4D G s β Nf * wilsonProb4D G s β Nf (fineLargeFieldEvent s d δ Nf)`! -/
theorem coarseBoltzmannLargeField_integral_eq_wilsonProb4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (d : ℕ) (δ a β : ℝ) :
    (∫ V : Link4D Nc → G,
        coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β V ∂(linkHaar4D G Nc)) =
      wilsonPartition4D G s β Nf * wilsonProb4D G s β Nf (fineLargeFieldEvent s d δ Nf) := by
  let E := fineLargeFieldEvent s d δ Nf
  have hE_meas : MeasurableSet E := (isOpen_fineSmallFieldEvent hs d δ Nf).measurableSet.compl
  let K : (Link4D Nf → G) × (Link4D Nc → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.1 p.2 * wilsonBoltzmann4D s β p.1
  have hK_cont : Continuous K :=
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp continuous_fst)
  have hK_int : Integrable K ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F : (Link4D Nf → G) × (Link4D Nc → G) → ℝ := (E ×ˢ Set.univ).indicator K
  have hF_int : Integrable F ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hK_int.indicator (hE_meas.prod MeasurableSet.univ)
  have hF_apply : ∀ (U : Link4D Nf → G) (V : Link4D Nc → G),
      F (U, V) = E.indicator (fun U' ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' V * wilsonBoltzmann4D s β U') U := by
    intro U V
    by_cases hU : U ∈ E
    · have hp : (U, V) ∈ E ×ˢ (Set.univ : Set (Link4D Nc → G)) := ⟨hU, trivial⟩
      dsimp only [F, K]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hU]
    · have hp : (U, V) ∉ E ×ˢ (Set.univ : Set (Link4D Nc → G)) := fun h ↦ hU h.1
      dsimp only [F]
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hU]
  have hlhs : (∫ V : Link4D Nc → G,
        coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β V ∂(linkHaar4D G Nc)) =
      ∫ U : Link4D Nf → G, (∫ V : Link4D Nc → G, F (U, V) ∂(linkHaar4D G Nc))
        ∂(linkHaar4D G Nf) := by
    have hV : ∀ V : Link4D Nc → G,
        coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) s d δ a β V =
          ∫ U : Link4D Nf → G, F (U, V) ∂(linkHaar4D G Nf) :=
      fun V ↦ integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hF_apply U V).symm)
    simp_rw [hV]
    exact (MeasureTheory.integral_integral_swap (f := fun U V ↦ F (U, V)) hF_int).symm
  rw [hlhs]
  have hinner : ∀ U : Link4D Nf → G,
      (∫ V : Link4D Nc → G, F (U, V) ∂(linkHaar4D G Nc)) =
        E.indicator (wilsonBoltzmann4D s β) U := by
    intro U
    by_cases hU : U ∈ E
    · have hFV : ∀ V : Link4D Nc → G, F (U, V) =
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U :=
        fun V ↦ by rw [hF_apply, Set.indicator_of_mem hU]
      simp_rw [hFV]
      rw [Set.indicator_of_mem hU, integral_mul_const,
        integral_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a U, one_mul]
    · have hFV : ∀ V : Link4D Nc → G, F (U, V) = 0 :=
        fun V ↦ by rw [hF_apply, Set.indicator_of_notMem hU]
      simp_rw [hFV]
      rw [Set.indicator_of_notMem hU, integral_zero]
  simp_rw [hinner]
  have hZ_pos : 0 < wilsonPartition4D G s β Nf := wilsonPartition4D_pos G hs β Nf
  unfold wilsonProb4D
  rw [mul_div_cancel₀ _ hZ_pos.ne']

end ConcreteSmallLargeFieldSplit

section TwoLoopPolymerAndEntranceWeld

/-- Alias `dyadicBox4D := scaleBox4D` for `2^r Nc` dyadic lattice towers. -/
abbrev dyadicBox4D : ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) := scaleBox4D

/-- Analytical dyadic ultraviolet threshold `betaMidUV G L ≥ 100` for `(G, L)` above which the
    two-loop + polymer coupling drift `cTwoLoop (lieDimOf G L) / b` is bounded by at most
    `(1 / 16) * oneLoopBetaShift2 G L ≤ (1 / 4) * oneLoopBetaShift2 G L`. -/
def betaMidUV
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  max (16 * cTwoLoop (lieDimOf G L) / oneLoopBetaShift2 G L) 100

/-- **UVD3b (`betaMidUV_ge_hundred_and_twoLoop_erosion`):**
    For every compact connected simple Lie group `(G, L)`:
    1. `100 ≤ betaMidUV G L` and `0 < betaMidUV G L - (5 / 4) * oneLoopBetaShift2 G L`;
    2. For every coupling `b ≥ betaMidUV G L`, the two-loop drift magnitude satisfies
       `cTwoLoop (lieDimOf G L) / b ≤ (1 / 16) * oneLoopBetaShift2 G L`. -/
theorem betaMidUV_ge_hundred_and_twoLoop_erosion
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    100 ≤ betaMidUV G L ∧
    0 < betaMidUV G L - (5 / 4 : ℝ) * oneLoopBetaShift2 G L ∧
    ∀ {b : ℝ}, betaMidUV G L ≤ b →
      cTwoLoop (lieDimOf G L) / b ≤ (1 / 16 : ℝ) * oneLoopBetaShift2 G L := by
  have hΔ := oneLoopBetaShift2_pos G L
  have h100 : 100 ≤ betaMidUV G L := le_max_right _ _
  have hquot : 16 * cTwoLoop (lieDimOf G L) / oneLoopBetaShift2 G L ≤ betaMidUV G L :=
    le_max_left _ _
  have hmul : 16 * cTwoLoop (lieDimOf G L) ≤ betaMidUV G L * oneLoopBetaShift2 G L :=
    (div_le_iff₀ hΔ.1).mp hquot
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h94 : (9 / 4 : ℝ) ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by nlinarith
    have hexp1 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi2_gt9 : 9 < Real.pi ^ 2 := by nlinarith
  have hcoef_lt1 : 11 * Real.log 2 / (6 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hd_nn : (0 : ℝ) ≤ (lieDimOf G L : ℝ) := Nat.cast_nonneg _
  have hΔ_le_d : oneLoopBetaShift2 G L ≤ (lieDimOf G L : ℝ) :=
    hΔ.2.trans (by nlinarith)
  have hwin_pos : 0 < betaMidUV G L - (5 / 4 : ℝ) * oneLoopBetaShift2 G L := by
    unfold cTwoLoop at hmul
    nlinarith [hΔ.1]
  refine ⟨h100, hwin_pos, fun {b} hb ↦ ?_⟩
  have hb_pos : 0 < b := by linarith
  have hbmul : 16 * cTwoLoop (lieDimOf G L) ≤ b * oneLoopBetaShift2 G L :=
    hmul.trans (mul_le_mul_of_nonneg_right hb hΔ.1.le)
  rw [div_le_iff₀ hb_pos]
  linarith

/-- Concrete dyadic two-loop coupling step above `betaMidUV G L`: shifts downward by
    `oneLoopBetaShift2 G L` plus the analytical two-loop upper envelope `cTwoLoop d / b`. -/
def uvTwoLoopStep
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (b : ℝ) : ℝ :=
  if betaMidUV G L < b then
    b - oneLoopBetaShift2 G L + cTwoLoop (lieDimOf G L) / b
  else b

/-- Concrete iterated two-loop dyadic coupling trajectory starting from bare coupling `β₀`. -/
def uvTwoLoopTrajectory
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | j + 1 => uvTwoLoopStep G L (uvTwoLoopTrajectory G L β₀ j)

/-- **UVD3c (`uvTwoLoopTrajectory_lands_in_betaMidUV_window`):**
    For every compact connected simple Lie group `(G, L)` and every bare stiffness
    `β₀ ≥ betaMidUV G L`, the concrete two-loop trajectory `uvTwoLoopTrajectory G L β₀` lands in
    at most `uvStepBound (betaMidUV G L) (oneLoopBetaShift2 G L) β₀` dyadic steps inside the
    `β₀`-independent intermediate window
    `[betaMidUV G L - (5 / 4) * oneLoopBetaShift2 G L, betaMidUV G L]`, with strictly positive
    backward linear coupling growth across all `j ≤ r`. -/
theorem uvTwoLoopTrajectory_lands_in_betaMidUV_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β₀ : ℝ} (hβ₀ : betaMidUV G L ≤ β₀) :
    ∃ r ≤ uvStepBound (betaMidUV G L) (oneLoopBetaShift2 G L) β₀,
      uvTwoLoopTrajectory G L β₀ r ∈
        Set.Icc (betaMidUV G L - (5 / 4 : ℝ) * oneLoopBetaShift2 G L) (betaMidUV G L) ∧
      (∀ j ≤ r, uvTwoLoopTrajectory G L β₀ r +
          ((r - j : ℕ) : ℝ) * ((3 / 4 : ℝ) * oneLoopBetaShift2 G L) ≤
        uvTwoLoopTrajectory G L β₀ j) := by
  have hΔ_pos := (oneLoopBetaShift2_pos G L).1
  obtain ⟨h100, _, herode⟩ := betaMidUV_ge_hundred_and_twoLoop_erosion G L
  have hstep : ∀ j : ℕ, betaMidUV G L < uvTwoLoopTrajectory G L β₀ j →
      uvTwoLoopTrajectory G L β₀ j - (5 / 4 : ℝ) * oneLoopBetaShift2 G L ≤
        uvTwoLoopTrajectory G L β₀ (j + 1) ∧
      uvTwoLoopTrajectory G L β₀ (j + 1) ≤
        uvTwoLoopTrajectory G L β₀ j - (3 / 4 : ℝ) * oneLoopBetaShift2 G L := by
    intro j hgt
    set b := uvTwoLoopTrajectory G L β₀ j
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < cTwoLoop (lieDimOf G L) / b :=
      div_pos (cTwoLoop_pos (lieDimOf G L)).2 hb_pos
    have hc_le : cTwoLoop (lieDimOf G L) / b ≤ (1 / 16 : ℝ) * oneLoopBetaShift2 G L :=
      herode hgt.le
    change b - (5 / 4 : ℝ) * oneLoopBetaShift2 G L ≤ uvTwoLoopStep G L b ∧
      uvTwoLoopStep G L b ≤ b - (3 / 4 : ℝ) * oneLoopBetaShift2 G L
    unfold uvTwoLoopStep
    simp only [hgt, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩
  exact uvTrajectory_lands_in_universal_window hΔ_pos hβ₀ hstep

/-- **UVD4d (`stapledStepBound_of_shift_covariant_decomp`):**
    Produces `GradedBridgeReduction4D.StapledStepBound` directly from any shift-covariant local
    plus winding decomposition of `polymerRem` under `stapledBlockKer`, deriving coarse lattice
    site-independence automatically from `coarseBoltzmann4D_and_decoration_stapled_shift_inv` and
    `FineFibreGaussianShift4D.tiltedExpect4D_site_independent`. -/
theorem stapledStepBound_of_shift_covariant_decomp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L_c : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (a b β c₀ ε_loc ε_wind : ℝ)
    (r_h : Site4D (boxHalf4D L_c) → (Link4D (boxHalf4D L_c) → G) → ℝ)
    (r_f : Site4D (boxFull4D L_c) → (Link4D (boxFull4D L_c) → G) → ℝ)
    (R_wind_h : (Link4D (boxHalf4D L_c) → G) → ℝ)
    (R_wind_f : (Link4D (boxFull4D L_c) → G) → ℝ)
    (hrh_cont : ∀ x, Continuous (r_h x)) (hrf_cont : ∀ x, Continuous (r_f x))
    (hwh_cont : Continuous R_wind_h) (hwf_cont : Continuous R_wind_f)
    (hRh_decomp : ∀ V,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b V =
        (8 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_h x V) + R_wind_h V)
    (hRf_decomp : ∀ V,
      polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b V =
        (16 * (L_c : ℝ) ^ 4) * c₀ + (∑ x, r_f x V) + R_wind_f V)
    (hrh_cov : ∀ (x v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      r_h (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_h x V)
    (hrf_cov : ∀ (x v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      r_f (x + v) (Aperanton.Peristrophe.shiftConfig v V) = r_f x V)
    (hloc_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      tiltedExpect4D G s b
          (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b) t (r_h 0) -
        tiltedExpect4D G s b
          (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b) t (r_f 0) ≤
        ε_loc)
    (hwind_h : ∀ V, |R_wind_h V| ≤ ε_wind)
    (hwind_f : ∀ V, |R_wind_f V| ≤ ε_wind) :
    Aperanton.GradedBridgeReduction4D.StapledStepBound G s a b β
      (16 * (L_c : ℝ) ^ 4 * ε_loc + 3 * ε_wind) L_c := by
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hNf_h : ∀ μ : Fin 4, boxHalf4D (2 * L_c) μ = 2 * boxHalf4D L_c μ := by
    intro μ; fin_cases μ <;> simp [boxHalf4D, mul_assoc]
  have hNf_f : ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ := by
    intro μ; fin_cases μ <;> simp [boxFull4D, mul_assoc]
  set R_h := polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s a) s β b
  set R_f := polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s a) s β b
  have hRh_inv : ∀ (v : Site4D (boxHalf4D L_c)) (V : Link4D (boxHalf4D L_c) → G),
      R_h (Aperanton.Peristrophe.shiftConfig v V) = R_h V :=
    fun v V ↦ (coarseBoltzmann4D_and_decoration_stapled_shift_inv G hNf_h s a β b v V).2.2
  have hRf_inv : ∀ (v : Site4D (boxFull4D L_c)) (V : Link4D (boxFull4D L_c) → G),
      R_f (Aperanton.Peristrophe.shiftConfig v V) = R_f V :=
    fun v V ↦ (coarseBoltzmann4D_and_decoration_stapled_shift_inv G hNf_f s a β b v V).2.2
  intro t ht
  have hcancel := Aperanton.FineFibreGaussianShift4D.tilted_bulk_sum_cancels_of_shift_invariant
    hs b t c₀
    (CovariantStapledBlockGauge4D.exp_polymerRem_stapled G
      (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs a β b).1
    (CovariantStapledBlockGauge4D.exp_polymerRem_stapled G
      (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs a β b).1
    r_h r_f R_wind_h R_wind_f hrh_cont hrf_cont hwh_cont hwf_cont
    hRh_decomp hRf_decomp hRh_inv hRf_inv hrh_cov hrf_cov
  rw [hcancel]
  have hloc_le : 16 * (L_c : ℝ) ^ 4 *
      (tiltedExpect4D G s b R_h t (r_h 0) - tiltedExpect4D G s b R_f t (r_f 0)) ≤
      16 * (L_c : ℝ) ^ 4 * ε_loc :=
    mul_le_mul_of_nonneg_left (hloc_diff t ht) (by positivity)
  have habs_tilted : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
      {R F : (Link4D N → G) → ℝ} (hR : Continuous R) (hF : Continuous F),
      (∀ V, |F V| ≤ ε_wind) → |tiltedExpect4D G s b R t F| ≤ ε_wind := by
    intro N _ R F hR hF hFb
    have hZ_pos := tiltedPartition4D_pos G hs b hR t
    have hW_cont := PolymerSoftBlockAndCovariantWalsh4D.continuous_tiltedBoltzmann4D G hs b hR t
    unfold tiltedExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * F V ∂(linkHaar4D G N)|
        ≤ ∫ V : Link4D N → G, ‖tiltedBoltzmann4D G s b R t V * F V‖ ∂(linkHaar4D G N) :=
          (Real.norm_eq_abs _).symm.trans_le (MeasureTheory.norm_integral_le_integral_norm _)
      _ ≤ ∫ V : Link4D N → G, tiltedBoltzmann4D G s b R t V * ε_wind ∂(linkHaar4D G N) := by
          refine integral_mono
            (integrable_continuous_linkHaar4D G (hW_cont.mul hF).norm)
            (integrable_continuous_linkHaar4D G (hW_cont.mul continuous_const))
            fun V ↦ ?_
          have htb : 0 < tiltedBoltzmann4D G s b R t V := Real.exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos htb]
          exact mul_le_mul_of_nonneg_left (hFb V) htb.le
      _ = ε_wind * tiltedPartition4D G s b R t := by
          rw [integral_mul_const, mul_comm]; rfl
  have hwh_le := habs_tilted
    (CovariantStapledBlockGauge4D.exp_polymerRem_stapled G
      (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs a β b).1
    hwh_cont hwind_h
  have hwf_le := habs_tilted
    (CovariantStapledBlockGauge4D.exp_polymerRem_stapled G
      (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs a β b).1
    hwf_cont hwind_f
  have h1 : tiltedExpect4D G s b R_h t R_wind_h ≤ ε_wind := (le_abs_self _).trans hwh_le
  have h2 : -ε_wind ≤ tiltedExpect4D G s b R_f t R_wind_f := neg_le_of_abs_le hwf_le
  linarith

/-- **UVD1d (`swapDefect4D_scaleBox_eq_theoryDefect_blockAlong`):**
    Exact zero-loss bridge to `Aperanton.GradedBridgeReduction4D`: across any sharpness list
    `as : List ℝ`, `swapDefect4D` at `(β₀, 2 ^ as.length * L_c)` equals `theoryDefect` of
    `blockAlong G hs as (wilsonTheory G hs β₀)` at `L_c`. -/
theorem swapDefect4D_scaleBox_eq_theoryDefect_blockAlong
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (as : List ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (L_c : ℕ) [NeZero L_c] :
    haveI : NeZero (2 ^ as.length * L_c) :=
      ⟨Nat.mul_ne_zero (pow_ne_zero as.length two_ne_zero) (NeZero.ne L_c)⟩
    swapDefect4D G s β₀ (2 ^ as.length * L_c) =
      Aperanton.GradedBridgeReduction4D.theoryDefect G
        (Aperanton.GradedBridgeReduction4D.blockAlong G hs as
          (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β₀)) L_c := by
  have : NeZero (2 ^ as.length * L_c) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero as.length two_ne_zero) (NeZero.ne L_c)⟩
  rw [Aperanton.GradedBridgeReduction4D.theoryDefect_blockAlong G hs as
      (Aperanton.GradedBridgeReduction4D.wilsonTheory G hs β₀) L_c,
    Aperanton.GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hβ₀ (2 ^ as.length * L_c)]

/-- **UVD5d (`nonTree_expBall_chart_and_mass_eq` — `49 |Nc|` EXPONENTIAL-CHART PULLBACK & BALL MASS):**
    Welding `LieExpHaarJacobian4D.probHaar_expBall_eq_integral_jacobian` with
    `CovariantStapledBlockGauge4D.nonTreeHaar4D` around any background non-tree configuration
    `W₀ : NonTreeLink4D Nc Nf → carrierRange L`:
    1. Updating any non-tree bond `w₀` by `W₀ w₀ * expLie X` pulls `probHaar` on `expBall r` back to
       `lieLebesgue` on `lieBall r` weighted by `haarChartConst * haarExpJacobian X`;
    2. The exact `nonTreeHaar4D` probability mass of the `49 |Nc|`-bond background small-field ball
       `{W | ∀ w, (W₀ w)⁻¹ * W w ∈ expBall r}` equals the `(49 * ∏ μ, Nc μ)`-th power of the
       single-bond `haarExpJacobian` integral! -/
theorem nonTree_expBall_chart_and_mass_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (W₀ : NonTreeLink4D Nc Nf → carrierRange L) :
    (∀ (w₀ : NonTreeLink4D Nc Nf) (W : NonTreeLink4D Nc Nf → carrierRange L)
      {F : (NonTreeLink4D Nc Nf → carrierRange L) → ℝ}, Continuous F →
      (∫ g in expBall (carrierRange L) (isClosed_carrierRange L) r,
          F (Function.update W w₀ (W₀ w₀ * g)) ∂(probHaar (carrierRange L))) =
        haarChartConst (carrierRange L) (isClosed_carrierRange L) *
          ∫ X in lieBall (carrierRange L) (isClosed_carrierRange L) r,
            F (Function.update W w₀
              (W₀ w₀ * expLie (carrierRange L) (isClosed_carrierRange L) X)) *
              haarExpJacobian X
            ∂(lieLebesgue (carrierRange L) (isClosed_carrierRange L))) ∧
    ((nonTreeHaar4D (carrierRange L) Nc Nf)
        {W : NonTreeLink4D Nc Nf → carrierRange L |
          ∀ w : NonTreeLink4D Nc Nf,
            (W₀ w)⁻¹ * W w ∈ expBall (carrierRange L) (isClosed_carrierRange L) r}).toReal =
      (haarChartConst (carrierRange L) (isClosed_carrierRange L) *
        ∫ X in lieBall (carrierRange L) (isClosed_carrierRange L) r,
          haarExpJacobian X
          ∂(lieLebesgue (carrierRange L) (isClosed_carrierRange L))) ^
        (49 * ∏ μ : Fin 4, Nc μ) := by
  let H := carrierRange L
  let hCl := isClosed_carrierRange L
  refine ⟨fun w₀ W {F} hF ↦ ?_, ?_⟩
  · have hupd : Continuous (fun g : H ↦ Function.update W w₀ (W₀ w₀ * g)) := by
      refine continuous_pi fun w ↦ ?_
      by_cases hw : w = w₀
      · subst hw
        simp only [Function.update_self]
        exact continuous_const.mul continuous_id
      · simp only [Function.update_of_ne hw]
        exact continuous_const
    exact probHaar_expBall_eq_integral_jacobian H hCl (hF.comp hupd) hr0 hr
  · have hset : {W : NonTreeLink4D Nc Nf → H | ∀ w, (W₀ w)⁻¹ * W w ∈ expBall H hCl r} =
        Set.univ.pi (fun w : NonTreeLink4D Nc Nf ↦
          (fun u : H ↦ (W₀ w)⁻¹ * u * 1) ⁻¹' expBall H hCl r) := by
      ext W
      simp
    rw [hset]
    unfold nonTreeHaar4D
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have hcard := (card_tree_and_nonTree_links hNf).2
    have hmeas_ball : MeasurableSet (expBall H hCl r) := measurableSet_expBall H hCl hr
    have hfactor : ∀ w : NonTreeLink4D Nc Nf,
        ((probHaar H) ((fun u : H ↦ (W₀ w)⁻¹ * u * 1) ⁻¹' expBall H hCl r)).toReal =
          haarChartConst H hCl *
            ∫ X in lieBall H hCl r, haarExpJacobian X ∂(lieLebesgue H hCl) := by
      intro w
      have hmp := measurePreserving_bilateral_mul H (W₀ w)⁻¹ 1
      rw [hmp.measure_preimage hmeas_ball.nullMeasurableSet]
      have h1 := probHaar_expBall_eq_integral_jacobian H hCl (continuous_const : Continuous fun _ : H ↦ (1 : ℝ)) hr0 hr
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
      simp only [one_mul] at h1
      exact h1
    rw [Finset.prod_congr rfl fun w _ ↦ hfactor w, Finset.prod_const, Finset.card_univ, hcard]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (I : Finset α) (f : α → Finset β) {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) :
    (∑ b ∈ I.biUnion f, g b) ≤ ∑ a ∈ I, ∑ b ∈ f a, g b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
    have hint : 0 ≤ ∑ b ∈ f a ∩ s.biUnion f, g b := Finset.sum_nonneg fun b _ ↦ hg b
    linarith

private lemma wilsonProb4D_union_finset_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)]
    {α : Type*} (I : Finset α) {S : Set (Link4D Nf → G)} (hS : MeasurableSet S)
    {E : α → Set (Link4D Nf → G)} (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hcov : ∀ U ∈ S, ∃ i ∈ I, U ∈ E i) :
    wilsonProb4D G s β Nf S ≤ ∑ i ∈ I, wilsonProb4D G s β Nf (E i) := by
  have hZ_pos : 0 < wilsonPartition4D G s β Nf := wilsonPartition4D_pos G hs β Nf
  have hw_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G Nf) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)
  have hpt : ∀ U : Link4D Nf → G,
      S.indicator (wilsonBoltzmann4D s β) U ≤
        ∑ i ∈ I, (E i).indicator (wilsonBoltzmann4D s β) U := by
    intro U
    have hnn : ∀ i ∈ I, 0 ≤ (E i).indicator (wilsonBoltzmann4D s β) U := by
      intro i _
      by_cases hi : U ∈ E i
      · rw [Set.indicator_of_mem hi]; exact (Real.exp_pos _).le
      · simp [Set.indicator_of_notMem hi]
    by_cases hU : U ∈ S
    · obtain ⟨i₀, hi₀, hUi₀⟩ := hcov U hU
      rw [Set.indicator_of_mem hU]
      have hsingle := Finset.single_le_sum hnn hi₀
      rwa [Set.indicator_of_mem hUi₀] at hsingle
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg hnn
  have hint_sum : Integrable (fun U ↦ ∑ i ∈ I, (E i).indicator (wilsonBoltzmann4D s β) U)
      (linkHaar4D G Nf) :=
    integrable_finsetSum I fun i hi ↦ hw_int.indicator (hE i hi)
  have hmono := integral_mono (hw_int.indicator hS) hint_sum hpt
  rw [integral_finsetSum I fun i hi ↦ hw_int.indicator (hE i hi)] at hmono
  unfold wilsonProb4D
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hmono hZ_pos.le

/-- **UVD5e (`coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le` — PEIERLS POLYMER BOUND):**
    For every compact connected simple Lie group `(G, L)` and threshold `δ > 0`, there exists a
    lattice-independent constant `C_peierls > 0` such that across every sharpness `a : ℝ` and
    coupling `β ≥ 1`:
    1. On every doubled 4D lattice `Nf = 2 * Nc`, the coarse integral of `coarseBoltzmannLargeField`
       is bounded by `(∏ μ, Nc μ) * C_peierls * exp(-(δ / 2) * β) * wilsonPartition4D`;
    2. On `(boxHalf4D L_c, boxFull4D L_c)` (`L_c ≥ 1`), whenever
       `8 * (L_c : ℝ)^4 * C_peierls * exp(-(δ / 2) * β) ≤ 1 / 2`, the full-box large-field tail drops
       out with favorable negative sign and `swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c)` is
       bounded by the small-field coarse log-ratio plus `32 * (L_c : ℝ)^4 * C_peierls * exp(-(δ / 2) * β)`! -/
theorem coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_peierls : ℝ, 0 < C_peierls ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
        (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
        ∀ (a : ℝ) {β : ℝ}, 1 ≤ β →
          (∫ V : Link4D Nc → G,
            coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc)
              L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G Nc)) ≤
            ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_peierls * Real.exp (-(δ / 2) * β) *
              wilsonPartition4D G L.carrier.wilsonPlaq β Nf) ∧
      (∀ (L_c : ℕ) [NeZero L_c] (a : ℝ) {β : ℝ},
        1 ≤ β →
        8 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β) ≤ 1 / 2 →
        haveI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
        let Z_sf_h := ∫ V : Link4D (boxHalf4D L_c) → G,
          coarseBoltzmannSmallField G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxHalf4D L_c))
        let Z_sf_f := ∫ V : Link4D (boxFull4D L_c) → G,
          coarseBoltzmannSmallField G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxFull4D L_c))
        0 < Z_sf_h ∧ 0 < Z_sf_f ∧
        swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) ≤
          (2 * Real.log Z_sf_h - Real.log Z_sf_f) +
            32 * (L_c : ℝ) ^ 4 * C_peierls * Real.exp (-(δ / 2) * β)) := by
  obtain ⟨C_p, hCp_pos, hblk⟩ := KoteckyPreissSymanzikDress4D.block2_largeField_wilsonProb4D_le L hδ
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    fun h u ↦ charPlaq_conj G L.carrier.rep h u
  have hs1 : L.carrier.wilsonPlaq 1 = (L.repDim : ℝ) := charPlaq_one_dim L.carrier.rep
  have hint_bound : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
      (∀ μ : Fin 4, Nf μ = 2 * Nc μ) →
      ∀ (a : ℝ) {β : ℝ}, 1 ≤ β →
        (∫ V : Link4D Nc → G,
          coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc)
            L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G Nc)) ≤
          ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_p * Real.exp (-(δ / 2) * β) *
            wilsonPartition4D G L.carrier.wilsonPlaq β Nf := by
    intro Nc Nf _ _ hNf a β hβ
    rw [coarseBoltzmannLargeField_integral_eq_wilsonProb4D G hs L.repDim δ a β]
    have hZ_pos : 0 < wilsonPartition4D G L.carrier.wilsonPlaq β Nf :=
      wilsonPartition4D_pos G hs β Nf
    let E_p : Plaquette4D Nf → Set (Link4D Nf → G) := fun p ↦
      {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)}
    have hEp_meas : ∀ p : Plaquette4D Nf, MeasurableSet (E_p p) := fun p ↦ by
      let x := p.1
      let μ := p.2.1.1
      let ν := p.2.1.2
      have hc : Continuous fun U : Link4D Nf → G ↦
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) := by
        change Continuous fun U : Link4D Nf → G ↦
          (L.repDim : ℝ) - L.carrier.wilsonPlaq
            (U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹)
        exact continuous_const.sub (hs.comp
          ((((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
            (continuous_apply (shiftSite4D x ν, μ)).inv).mul
           (continuous_apply (x, ν)).inv))
      exact isClosed_Ici.measurableSet.preimage hc.measurable
    have hL_meas : MeasurableSet (fineLargeFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf) :=
      (isOpen_fineSmallFieldEvent hs L.repDim δ Nf).measurableSet.compl
    have hcov : ∀ U ∈ fineLargeFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf,
        ∃ p ∈ (Finset.univ : Finset (Plaquette4D Nf)), U ∈ E_p p := by
      intro U hU
      have hnot : ¬ ∀ p : Plaquette4D Nf,
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p) < δ := hU
      push Not at hnot
      obtain ⟨p, hp⟩ := hnot
      exact ⟨p, Finset.mem_univ p, hp⟩
    have hunion := wilsonProb4D_union_finset_le hs β Nf Finset.univ hL_meas
      (fun p _ ↦ hEp_meas p) hcov
    have hpart_le : (∑ p : Plaquette4D Nf, wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p)) ≤
        ∑ x : Site4D Nc, ∑ p ∈ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x,
          wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p) := by
      have hprob_nn : ∀ p : Plaquette4D Nf, 0 ≤ wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p) := by
        intro p
        unfold wilsonProb4D
        refine div_nonneg (integral_nonneg fun U ↦ ?_) hZ_pos.le
        by_cases hU : U ∈ E_p p
        · rw [Set.indicator_of_mem hU]; exact (Real.exp_pos _).le
        · simp [Set.indicator_of_notMem hU]
      calc (∑ p : Plaquette4D Nf, wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p))
          ≤ ∑ p ∈ (Finset.univ : Finset (Site4D Nc)).biUnion
              (fun x ↦ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x),
              wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p _ ↦ ?_) (fun p _ _ ↦ hprob_nn p)
            rw [Finset.mem_biUnion]
            let q := (blockSiteEquiv hNf).symm p.1
            refine ⟨q.1, Finset.mem_univ q.1, ?_⟩
            unfold KoteckyPreissSymanzikDress4D.cellPlaqFinset
            refine Finset.mem_image.mpr ⟨(q.2, p.2), Finset.mem_univ _, ?_⟩
            have happ : blockSite4D (Nf := Nf) q.1 q.2 = p.1 :=
              (blockSiteEquiv hNf).apply_symm_apply p.1
            exact Prod.ext happ rfl
        _ ≤ ∑ x : Site4D Nc, ∑ p ∈ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x,
              wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p) :=
            sum_biUnion_le_of_nonneg Finset.univ
              (fun x ↦ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x) hprob_nn
    have hsum_cells : (∑ x : Site4D Nc,
          ∑ p ∈ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x,
            wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p)) ≤
        ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_p * Real.exp (-(δ / 2) * β) := by
      calc (∑ x : Site4D Nc, ∑ p ∈ KoteckyPreissSymanzikDress4D.cellPlaqFinset (Nf := Nf) x,
              wilsonProb4D G L.carrier.wilsonPlaq β Nf (E_p p))
          ≤ ∑ _x : Site4D Nc, C_p * Real.exp (-(δ / 2) * β) :=
            Finset.sum_le_sum fun x _ ↦ hblk hNf hβ x
        _ = ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_p * Real.exp (-(δ / 2) * β) := by
            rw [Finset.sum_const, Finset.card_univ, card_site4D Nc, nsmul_eq_mul, mul_assoc]
    have hprob_ub := hunion.trans (hpart_le.trans hsum_cells)
    calc wilsonPartition4D G L.carrier.wilsonPlaq β Nf *
            wilsonProb4D G L.carrier.wilsonPlaq β Nf
              (fineLargeFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf)
        ≤ wilsonPartition4D G L.carrier.wilsonPlaq β Nf *
            (((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_p * Real.exp (-(δ / 2) * β)) :=
          mul_le_mul_of_nonneg_left hprob_ub hZ_pos.le
      _ = ((∏ μ : Fin 4, Nc μ : ℕ) : ℝ) * C_p * Real.exp (-(δ / 2) * β) *
            wilsonPartition4D G L.carrier.wilsonPlaq β Nf := by ring
  refine ⟨C_p, hCp_pos, hint_bound, fun L_c _ a {β} hβ hhalf ↦ ?_⟩
  have : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  intro Z_sf_h Z_sf_f
  have hNf_h : ∀ μ : Fin 4, boxHalf4D (2 * L_c) μ = 2 * boxHalf4D L_c μ := by
    intro μ; fin_cases μ <;> simp [boxHalf4D, mul_assoc]
  have hNf_f : ∀ μ : Fin 4, boxFull4D (2 * L_c) μ = 2 * boxFull4D L_c μ := by
    intro μ; fin_cases μ <;> simp [boxFull4D, mul_assoc]
  have hcont_parts : ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)],
      Integrable (coarseBoltzmannSmallField G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq L.repDim δ a β)
        (linkHaar4D G Nc) ∧
      Integrable (coarseBoltzmannLargeField G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq L.repDim δ a β)
        (linkHaar4D G Nc) := by
    intro Nc Nf _ _
    let K : (Link4D Nf → G) × (Link4D Nc → G) → ℝ := fun p ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a p.1 p.2 *
        wilsonBoltzmann4D L.carrier.wilsonPlaq β p.1
    have hK_int : Integrable K ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
      ((continuous_stapledBlockKer G hs a).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hSm : MeasurableSet (fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf) :=
      (isOpen_fineSmallFieldEvent hs L.repDim δ Nf).measurableSet
    have h1 := (hK_int.indicator (hSm.prod MeasurableSet.univ)).integral_prod_right
    have h2 := (hK_int.indicator (hSm.compl.prod MeasurableSet.univ)).integral_prod_right
    refine ⟨h1.congr (Filter.Eventually.of_forall fun V ↦ ?_),
      h2.congr (Filter.Eventually.of_forall fun V ↦ ?_)⟩
    · refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf
      · have hp : (U, V) ∈ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf ×ˢ Set.univ :=
          ⟨hU, trivial⟩
        simp [K, hp, hU]
      · have hp : (U, V) ∉ fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf ×ˢ Set.univ :=
          fun h ↦ hU h.1
        simp [hp, hU]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ (fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf)ᶜ
      · have hp : (U, V) ∈ (fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf)ᶜ ×ˢ Set.univ :=
          ⟨hU, trivial⟩
        simp [K, fineLargeFieldEvent, hp, hU]
      · have hp : (U, V) ∉ (fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ Nf)ᶜ ×ˢ Set.univ :=
          fun h ↦ hU h.1
        simp [fineLargeFieldEvent, hp, hU]
  set Z_lf_h := ∫ V : Link4D (boxHalf4D L_c) → G,
    coarseBoltzmannLargeField G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c)
      L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxHalf4D L_c))
  set Z_lf_f := ∫ V : Link4D (boxFull4D L_c) → G,
    coarseBoltzmannLargeField G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c)
      L.carrier.wilsonPlaq L.repDim δ a β V ∂(linkHaar4D G (boxFull4D L_c))
  set Z_h := wilsonPartition4D G L.carrier.wilsonPlaq β (boxHalf4D (2 * L_c))
  set Z_f := wilsonPartition4D G L.carrier.wilsonPlaq β (boxFull4D (2 * L_c))
  have hZh_pos : 0 < Z_h := wilsonPartition4D_pos G hs β _
  have hZf_pos : 0 < Z_f := wilsonPartition4D_pos G hs β _
  have hZh_split : Z_h = Z_sf_h + Z_lf_h := by
    dsimp only [Z_h]
    rw [← wilsonPartition4D_stapled_eq G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs a β]
    have hpt : (fun V ↦ coarseBoltzmann4D G
        (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) L.carrier.wilsonPlaq a)
        L.carrier.wilsonPlaq β V) =
      fun V ↦ coarseBoltzmannSmallField G L.carrier.wilsonPlaq L.repDim δ a β V +
        coarseBoltzmannLargeField G L.carrier.wilsonPlaq L.repDim δ a β V :=
      funext fun V ↦ (coarseBoltzmann4D_small_large_split_and_polymerRem_eq G hNf_h hs hs_conj hs1
        hδ a β 0 V).2.2.1
    rw [hpt, integral_add hcont_parts.1 hcont_parts.2]
  have hZf_split : Z_f = Z_sf_f + Z_lf_f := by
    dsimp only [Z_f]
    rw [← wilsonPartition4D_stapled_eq G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs a β]
    have hpt : (fun V ↦ coarseBoltzmann4D G
        (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) L.carrier.wilsonPlaq a)
        L.carrier.wilsonPlaq β V) =
      fun V ↦ coarseBoltzmannSmallField G L.carrier.wilsonPlaq L.repDim δ a β V +
        coarseBoltzmannLargeField G L.carrier.wilsonPlaq L.repDim δ a β V :=
      funext fun V ↦ (coarseBoltzmann4D_small_large_split_and_polymerRem_eq G hNf_f hs hs_conj hs1
        hδ a β 0 V).2.2.1
    rw [hpt, integral_add hcont_parts.1 hcont_parts.2]
  have hZlf_h_nn : 0 ≤ Z_lf_h := integral_nonneg fun V ↦
    (coarseBoltzmann4D_small_large_split_and_polymerRem_eq G hNf_h hs hs_conj hs1 hδ a β 0 V).2.1
  have hZlf_f_nn : 0 ≤ Z_lf_f := integral_nonneg fun V ↦
    (coarseBoltzmann4D_small_large_split_and_polymerRem_eq G hNf_f hs hs_conj hs1 hδ a β 0 V).2.1
  have hvol_h : ((∏ μ : Fin 4, boxHalf4D L_c μ : ℕ) : ℝ) = 8 * (L_c : ℝ) ^ 4 := by
    rw [Fin.prod_univ_four]
    simp [boxHalf4D]
    ring
  have hZlf_h_ub : Z_lf_h ≤ (8 * (L_c : ℝ) ^ 4 * C_p * Real.exp (-(δ / 2) * β)) * Z_h := by
    have hb := hint_bound hNf_h a hβ
    rwa [hvol_h] at hb
  set θ_h : ℝ := Z_lf_h / Z_h
  have hθ_nn : 0 ≤ θ_h := div_nonneg hZlf_h_nn hZh_pos.le
  have hθ_ub : θ_h ≤ 8 * (L_c : ℝ) ^ 4 * C_p * Real.exp (-(δ / 2) * β) :=
    (div_le_iff₀ hZh_pos).mpr hZlf_h_ub
  have hθ_half : θ_h ≤ 1 / 2 := hθ_ub.trans hhalf
  have hZsf_h_eq : Z_sf_h = (1 - θ_h) * Z_h := by
    dsimp [θ_h]
    field_simp [hZh_pos.ne']
    linarith [hZh_split]
  have hZsf_h_pos : 0 < Z_sf_h := by
    rw [hZsf_h_eq]
    exact mul_pos (by linarith) hZh_pos
  -- Positivity of `Z_sf_f`: `coarseBoltzmannSmallField` is strictly positive at `V = 1` and lower
  -- bounded on `Link4D (boxFull4D L_c) → G` by the integral of `S.indicator (fun _ ↦ m₀)`.
  have hZsf_f_pos : 0 < Z_sf_f := by
    let S_f := fineSmallFieldEvent L.carrier.wilsonPlaq L.repDim δ (boxFull4D (2 * L_c))
    have hSf_open := isOpen_fineSmallFieldEvent hs L.repDim δ (boxFull4D (2 * L_c))
    have h1_mem : (1 : Link4D (boxFull4D (2 * L_c)) → G) ∈ S_f := by
      intro p
      have hp1 : plaquetteHolonomy4D (1 : Link4D (boxFull4D (2 * L_c)) → G) p = 1 := by
        unfold plaquetteHolonomy4D; simp
      rw [hp1, hs1, sub_self]; exact hδ
    have : (linkHaar4D G (boxFull4D (2 * L_c))).IsOpenPosMeasure := by
      unfold linkHaar4D; infer_instance
    have hm_pos : 0 < ((linkHaar4D G (boxFull4D (2 * L_c))) S_f).toReal :=
      ENNReal.toReal_pos (hSf_open.measure_ne_zero _ ⟨1, h1_mem⟩) (measure_ne_top _ _)
    let K_f : (Link4D (boxFull4D (2 * L_c)) → G) × (Link4D (boxFull4D L_c) → G) → ℝ := fun p ↦
      stapledBlockKer G L.carrier.wilsonPlaq a p.1 p.2 * wilsonBoltzmann4D L.carrier.wilsonPlaq β p.1
    have hKf_cont : Continuous K_f :=
      (continuous_stapledBlockKer G hs a).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_fst)
    obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hKf_cont.continuousOn
    have hm₀_pos : 0 < K_f p₀ := mul_pos (stapledBlockKer_pos G hs a p₀.1 p₀.2) (Real.exp_pos _)
    have hV_lb : ∀ V : Link4D (boxFull4D L_c) → G,
        ((linkHaar4D G (boxFull4D (2 * L_c))) S_f).toReal * K_f p₀ ≤
          coarseBoltzmannSmallField G (Nf := boxFull4D (2 * L_c))
            L.carrier.wilsonPlaq L.repDim δ a β V := by
      intro V
      have hwV_int : Integrable (fun U ↦ K_f (U, V)) (linkHaar4D G (boxFull4D (2 * L_c))) :=
        integrable_continuous_linkHaar4D G
          ((continuous_stapledBlockKer_left G hs a V).mul (continuous_wilsonBoltzmann4D G hs β))
      have hle : ∀ U, S_f.indicator (fun _ ↦ K_f p₀) U ≤ S_f.indicator (fun U' ↦ K_f (U', V)) U := by
        intro U
        by_cases hU : U ∈ S_f
        · simp only [Set.indicator_of_mem hU]; exact hp₀ (Set.mem_univ (U, V))
        · simp [Set.indicator_of_notMem hU]
      have hmono := integral_mono ((integrable_const (K_f p₀)).indicator hSf_open.measurableSet)
        (hwV_int.indicator hSf_open.measurableSet) hle
      rw [integral_indicator_const (K_f p₀) hSf_open.measurableSet, smul_eq_mul] at hmono
      exact hmono
    have hint_lb := integral_mono (integrable_const _) hcont_parts.1 hV_lb
    simp only [integral_const, probReal_univ, one_smul] at hint_lb
    exact lt_of_lt_of_le (mul_pos hm_pos hm₀_pos) hint_lb
  refine ⟨hZsf_h_pos, hZsf_f_pos, ?_⟩
  have h2Lc_pos : 0 < 2 * L_c := Nat.pos_of_ne_zero (NeZero.ne (2 * L_c))
  have hβ_nn : 0 ≤ β := by linarith
  have hdef_eq : swapDefect4D G L.carrier.wilsonPlaq β (2 * L_c) =
      2 * Real.log Z_h - Real.log Z_f := by
    unfold swapDefect4D
    simp only [h2Lc_pos, ↓reduceDIte, max_eq_left hβ_nn]
    rfl
  have hlog_Zh : Real.log Z_h ≤ Real.log Z_sf_h + 2 * θ_h := by
    have hZh_inv : Z_h = (1 / (1 - θ_h)) * Z_sf_h := by
      rw [hZsf_h_eq]; field_simp [(show 1 - θ_h ≠ 0 by linarith)]
    rw [hZh_inv, Real.log_mul (div_pos one_pos (by linarith)).ne' hZsf_h_pos.ne']
    have hlog_inv := Aperanton.BalabanDefectDescent4D.log_inv_one_sub_le_two_mul hθ_nn hθ_half
    linarith
  have hlog_Zf : Real.log Z_sf_f ≤ Real.log Z_f :=
    Real.log_le_log hZsf_f_pos (by linarith [hZf_split, hZlf_f_nn])
  rw [hdef_eq]
  linarith


end TwoLoopPolymerAndEntranceWeld

end

end Aperanton.UVMultiscalePolymerDescent4D

#print axioms Aperanton.UVMultiscalePolymerDescent4D.iterStapledBoltzmann4D_partition_eq
#print axioms Aperanton.UVMultiscalePolymerDescent4D.iterStapledBoltzmann4D_gauge_inv
#print axioms Aperanton.UVMultiscalePolymerDescent4D.ymExpect4D_eq_iterStapled_expect
#print axioms Aperanton.UVMultiscalePolymerDescent4D.iterCondExpect_gauge_inv
#print axioms Aperanton.UVMultiscalePolymerDescent4D.iterCondExpect_bounds
#print axioms Aperanton.UVMultiscalePolymerDescent4D.ymExpect4D_conn2_eq_iterStapled_total_cov
#print axioms Aperanton.UVMultiscalePolymerDescent4D.iterCondExpect_local_shell_cov_diff_le
#print axioms Aperanton.UVMultiscalePolymerDescent4D.uvTrajectory_lands_in_universal_window
#print axioms Aperanton.UVMultiscalePolymerDescent4D.betaMidUV_ge_hundred_and_twoLoop_erosion
#print axioms Aperanton.UVMultiscalePolymerDescent4D.uvTwoLoopTrajectory_lands_in_betaMidUV_window
#print axioms Aperanton.UVMultiscalePolymerDescent4D.swapDefect4D_le_of_iterStapled_chain
#print axioms Aperanton.UVMultiscalePolymerDescent4D.stapledStepBound_of_shift_covariant_decomp
#print axioms Aperanton.UVMultiscalePolymerDescent4D.swapDefect4D_scaleBox_eq_theoryDefect_blockAlong
#print axioms Aperanton.UVMultiscalePolymerDescent4D.exp_linear_partial_sum_le
#print axioms Aperanton.UVMultiscalePolymerDescent4D.inv_sq_linear_partial_sum_le
#print axioms Aperanton.UVMultiscalePolymerDescent4D.intraBlock_nonTree_eq_plaq_prod_and_deficit_le
#print axioms Aperanton.UVMultiscalePolymerDescent4D.coarseBoltzmann4D_small_large_split_and_polymerRem_eq
#print axioms Aperanton.UVMultiscalePolymerDescent4D.coarseBoltzmannLargeField_integral_eq_wilsonProb4D
#print axioms Aperanton.UVMultiscalePolymerDescent4D.nonTree_expBall_chart_and_mass_eq
#print axioms Aperanton.UVMultiscalePolymerDescent4D.coarseBoltzmannLargeField_peierls_and_smallField_swapDefect_le
