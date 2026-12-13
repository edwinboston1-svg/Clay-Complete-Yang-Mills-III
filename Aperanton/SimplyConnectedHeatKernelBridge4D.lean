/-
  Self-Convolved Haar Heat-Kernel Plaquette Potentials, Two-Sided Vacuum Faithfulness,
  Exact Stapled Coarse-Graining Invariance, and Strong-Coupling Cold Windows in Four Dimensions
  (`Aperanton.SimplyConnectedHeatKernelBridge4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW SMEARED CURVATURE POTENTIALS SEPARATE SIMPLY CONNECTED NON-ABELIAN
  GAUGE FIELDS FROM TOPOLOGICAL FALSE VACUA AND PHASE-TRANSITION FOILS
  =====================================================================================================

  Imagine four-dimensional Euclidean spacetime (three spatial directions and one imaginary-time
  direction) discretized on a periodic hypercubic grid `Site4D N`. Every directed bond `(x, μ)` of
  this grid carries an internal parallel-transport rule `U(x, μ) ∈ G` valued in a compact symmetry
  group `G`. Around each elementary `1 × 1` square ("plaquette") `p`, multiplying the four bond
  elements in cyclic order produces the plaquette holonomy `U_p ∈ G`, which measures the local field
  curvature through that square: `U_p = 1` means flat transport with zero field strength, whereas
  `U_p ≠ 1` means the internal frame twists around `p`.

  In Wilson's microscopic lattice formulation, each plaquette contributes a real conjugation-invariant
  class potential `s(U_p) = Re Tr(ρ(U_p))` inside the Boltzmann weight `exp(β * ∑_p s(U_p))`. As we
  zoom out from short distances (large stiffness `β`, asymptotic freedom) toward the physical
  confinement scale, integrating out short-wavelength gluon ripples smears the single-plaquette
  potential across `G` by Haar convolution and generates higher-representation character harmonics.
  Whether this coarse-graining trajectory connects weak coupling smoothly to strong-coupling disorder
  depends on three structural properties of `(G, ρ)` that fail in distinct physical counterexamples:

  1. NORMALIZED SELF-CONVOLVED HAAR HEAT-KERNEL POTENTIAL (`HK1`):
     Convolving the single-plaquette exponential factor `exp(τ * charPlaq G R h)` with itself over the
     normalized Haar measure `probHaar G` defines the strictly positive, conjugation-invariant,
     inversion-symmetric kernel
       `haarHeatConv G R τ g := ∫ h : G, exp(τ * charPlaq G R h) * exp(τ * charPlaq G R (h⁻¹ * g)) dHaar(h)`
     and its normalized Menotti–Onofri logarithmic plaquette potential
       `menottiOnofriLogPlaq G R τ g := log (haarHeatConv G R τ g / haarHeatConv G R τ 1)`.
     An exact `L²(probHaar G)` square-completion identity (`two_sub_haarHeatConv_eq_integral_sq`),
       `2 * (haarHeatConv G R τ 1 - haarHeatConv G R τ g) = ∫ h, (exp(τ s(h)) - exp(τ s(g⁻¹ h)))² dHaar(h)`,
     establishes `menottiOnofriLogPlaq G R τ 1 = 0`, global non-positivity `menottiOnofriLogPlaq G R τ g ≤ 0`,
     the oscillation bound `|menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * d`, and the exact product
     Boltzmann identity
       `wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β U = ∏_p (haarHeatConv G R τ (U_p) / haarHeatConv G R τ 1)^β`.

  2. TWO-SIDED VACUUM UNIQUENESS VS. CENTER-BLIND FALSE VACUA AND BHANOT–CREUTZ DIPS (`HK2`):
     When can a plaquette holonomy `g ≠ 1` mimic the flat vacuum `1 ∈ G` with zero energy penalty?
     - Because `probHaar G` assigns strictly positive measure to every nonempty open set, the square
       deficit integral vanishes at `τ ≠ 0` if and only if `R.ρ g = 1` (`menottiOnofriLogPlaq_eq_zero_iff_map_one`).
     - Consequently, `1 ∈ G` is the **unique** zero of `menottiOnofriLogPlaq G R τ` on `G` if and only
       if the unitary representation `R.ρ` is injective (`menottiOnofri_unique_vacuum_iff_injective`).
     - On `Spin(4k)` (`k ≥ 2`, center `ℤ_2 × ℤ_2`), the irreducible chiral half-spinor representation
       `S_+` has a nontrivial central kernel element `z ≠ 1` where `menottiOnofriLogPlaq` vanishes
       (`= 0`, creating a degenerate false vacuum), whereas the reducible Dirac representation
       `S_+ ⊕ S_-` (`spin4kDiracFaithfulCarrier`) restores unique vacuum attainment at `1`
       (`spin4k_chiral_false_vacuum_vs_dirac_unique`).
     - Independently, even on simply connected `SU(2)`, adding an excessive bare adjoint plaquette term
       `w_f * (2 cos ψ) + w_a * (4 cos² ψ - 1)` with `4 * w_a > w_f > 0` creates an interior critical
       sphere `cos ψ_c = -w_f / (4 * w_a)` and turns the central antipode `-I` (`ψ = π`) into a strict
       secondary local maximum (`bhanotCreutz_mixed_secondary_max_foil`), whereas the pure fundamental
       character (`w_a = 0`) decreases strictly from `ψ = 0` to `ψ = π` with zero interior critical rings.

  3. EXACT PARTITION AND RATIO PRESERVATION UNDER STAPLED COARSE-GRAINING (`HK3`):
     Pushing any continuous lattice weight `W : (Link4D Nf → G) → ℝ` forward through the normalized
     `192`-path covariant transition density `stapledBlockKer` (`stapledPushforwardWeight`) preserves
     total Haar integrals, coarse gauge invariance, coarse translation invariance, and the half-to-full
     torus partition ratio without Migdal–Kadanoff bond-moving volume errors.

  4. STRONG-COUPLING DOBRUSHIN COLD WINDOWS AND SIMPLY CONNECTED TOPOLOGICAL ANCHORS (`HK4` & `HK5`):
     Generalizing `OneLinkDobrushinColdWindow4D` from `SU(2)` and `E_8`, every compact connected simple
     Lie group `(G, L)` and every faithful carrier `F : FaithfulGaugeCarrier G d` satisfies the cold
     swap-defect bound `swapDefect4D ≤ 1 / 80` across `[0, 1 / (24 * d)]` from side `13728` onward
     (and across `[0, 1 / (48 * d)]` from side `64` onward via `SecondMomentColdBand4D`), while
     `menottiOnofriLogPlaq G R τ` satisfies the cold bound at side `429` whenever `2 * |τ| * d * β ≤ 1 / 24`.
     Finally, `[SimplyConnectedSpace G]` together with `Function.Injective L.carrier.rep.ρ` contracts
     every closed group loop `γ : Path (1 : G) 1` to the constant loop while sealing unique identity
     plaquette attainment and intrinsic `β^(8 * simpleLieDim L) * exp(-(β * δ))` large-field decay.
-/
import Aperanton.CovariantStapledBlockGauge4D
import Aperanton.OneLinkDobrushinColdWindow4D
import Aperanton.SecondMomentColdBand4D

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

namespace Aperanton.SimplyConnectedHeatKernelBridge4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.CarrierSmallBallRate4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.Klitys Aperanton.SwapDefectEnlargement Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.SecondMomentColdBand4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieSharpRateAndE8Group4D

noncomputable section

/-!
## Step 1: Self-Convolved Haar Heat-Kernel Plaquette Weight and Menotti–Onofri Log-Density (`HK1`)

Integrating out short-wavelength fluctuations smears a single-plaquette exponential factor
`exp(τ * charPlaq G R h)` against itself over the uniform group volume `probHaar G`. Completing the
square in `L²(probHaar G)` expresses `2 * (haarHeatConv G R τ 1 - haarHeatConv G R τ g)` as the Haar
integral of `(exp(τ * s(h)) - exp(τ * s(g⁻¹ * h)))² ≥ 0`. Normalizing by the identity value and taking
the logarithm yields a continuous class potential `menottiOnofriLogPlaq G R τ` that vanishes at `1`,
is non-positive everywhere on `G`, obeys `|menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * d`, and reproduces
the product heat-kernel Boltzmann weight inside `wilsonBoltzmann4D`.
-/

section SelfConvolvedHaarHeatKernel

/-- Self-convolved Haar heat-kernel plaquette weight
    `∫ h : G, exp(τ * charPlaq G R h) * exp(τ * charPlaq G R (h⁻¹ * g)) ∂(probHaar G)`. -/
def haarHeatConv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) : ℝ :=
  ∫ h : G, Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g)) ∂(probHaar G)

/-- Normalized Menotti–Onofri logarithmic plaquette potential
    `log (haarHeatConv G R τ g / haarHeatConv G R τ 1)`, normalized to vanish at `g = 1`. -/
def menottiOnofriLogPlaq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) : ℝ :=
  Real.log (haarHeatConv G R τ g / haarHeatConv G R τ 1)

section KernelIdentities

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Strict positivity of `haarHeatConv G R τ g` at every group element `g ∈ G` and scale `τ ∈ ℝ`. -/
theorem haarHeatConv_pos {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) :
    0 < haarHeatConv G R τ g := by
  unfold haarHeatConv
  have hpt : (fun h : G ↦ Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g))) =
      fun h : G ↦ Real.exp (τ * charPlaq G R h + τ * charPlaq G R (h⁻¹ * g)) := by
    funext h
    exact (Real.exp_add _ _).symm
  rw [hpt]
  have hc : Continuous fun h : G ↦
      Real.exp (τ * charPlaq G R h + τ * charPlaq G R (h⁻¹ * g)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_charPlaq G R)).add
        (continuous_const.mul ((continuous_charPlaq G R).comp (continuous_inv.mul continuous_const))))
  exact integral_exp_pos
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [T2Space G] in
/-- Continuity of `g ↦ haarHeatConv G R τ g` on any compact second-countable topological group `G`. -/
theorem continuous_haarHeatConv {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) :
    Continuous (haarHeatConv G R τ) := by
  unfold haarHeatConv
  refine continuous_integral_compact (probHaar G)
    (fun (g : G) (h : G) ↦ Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g))) ?_
  exact (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_charPlaq G R).comp continuous_snd))).mul
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_charPlaq G R).comp
        (continuous_snd.inv.mul continuous_fst))))

omit [T2Space G] [SecondCountableTopology G] in
/-- Gauge conjugation invariance `haarHeatConv G R τ (u * g * u⁻¹) = haarHeatConv G R τ g`. -/
theorem haarHeatConv_conj {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (u g : G) :
    haarHeatConv G R τ (u * g * u⁻¹) = haarHeatConv G R τ g := by
  unfold haarHeatConv
  let F : G → ℝ := fun h ↦
    Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * (u * g * u⁻¹)))
  change (∫ h : G, F h ∂(probHaar G)) = _
  rw [← integral_mul_left_eq_self (μ := probHaar G) F u,
    ← integral_mul_right_eq_self (μ := probHaar G) (fun h : G ↦ F (u * h)) u⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only [F]
  have h1 : u * (h * u⁻¹) = u * h * u⁻¹ := by group
  have h2 : (u * h * u⁻¹)⁻¹ * (u * g * u⁻¹) = u * (h⁻¹ * g) * u⁻¹ := by group
  rw [h1, h2, charPlaq_conj G R u h, charPlaq_conj G R u (h⁻¹ * g)]

omit [T2Space G] [SecondCountableTopology G] in
/-- Orientation-reversal symmetry `haarHeatConv G R τ g⁻¹ = haarHeatConv G R τ g`. -/
theorem haarHeatConv_inv {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) :
    haarHeatConv G R τ g⁻¹ = haarHeatConv G R τ g := by
  unfold haarHeatConv
  let F : G → ℝ := fun h ↦
    Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g⁻¹))
  change (∫ h : G, F h ∂(probHaar G)) = _
  rw [← integral_mul_left_eq_self (μ := probHaar G) F g⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only [F]
  have h1 : g⁻¹ * h = (h⁻¹ * g)⁻¹ := by group
  have h2 : (g⁻¹ * h)⁻¹ * g⁻¹ = h⁻¹ := by group
  rw [h2, h1, charPlaq_inv G R (h⁻¹ * g), charPlaq_inv G R h, mul_comm]

omit [T2Space G] [SecondCountableTopology G] in
/-- **HK1a (`two_sub_haarHeatConv_eq_integral_sq`):**
    Exact `L²(probHaar G)` square-completion identity expressing twice the heat-kernel deficit from the
    identity element `1 ∈ G` as a manifestly non-negative Haar integral. -/
theorem two_sub_haarHeatConv_eq_integral_sq {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) :
    2 * (haarHeatConv G R τ 1 - haarHeatConv G R τ g) =
      ∫ h : G,
        (Real.exp (τ * charPlaq G R h) - Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2
        ∂(probHaar G) := by
  have hc1 : Continuous fun h : G ↦ Real.exp (τ * charPlaq G R h) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))
  have hcg : Continuous fun h : G ↦ Real.exp (τ * charPlaq G R (g⁻¹ * h)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_charPlaq G R).comp (continuous_const.mul continuous_id)))
  have hint_sq1 : Integrable (fun h : G ↦ (Real.exp (τ * charPlaq G R h)) ^ 2) (probHaar G) :=
    (hc1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sqg : Integrable (fun h : G ↦ (Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2) (probHaar G) :=
    (hcg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_prod : Integrable
      (fun h : G ↦ 2 * (Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (g⁻¹ * h))))
      (probHaar G) :=
    (continuous_const.mul (hc1.mul hcg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hid1 : haarHeatConv G R τ 1 =
      ∫ h : G, (Real.exp (τ * charPlaq G R h)) ^ 2 ∂(probHaar G) := by
    unfold haarHeatConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [mul_one, charPlaq_inv G R h, sq]
  have hid_shift :
      (∫ h : G, (Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2 ∂(probHaar G)) =
        haarHeatConv G R τ 1 := by
    rw [hid1]
    exact integral_mul_left_eq_self (μ := probHaar G)
      (fun h : G ↦ (Real.exp (τ * charPlaq G R h)) ^ 2) g⁻¹
  have hid_cross :
      (∫ h : G, Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (g⁻¹ * h)) ∂(probHaar G)) =
        haarHeatConv G R τ g := by
    unfold haarHeatConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    have hinv_eq : g⁻¹ * h = (h⁻¹ * g)⁻¹ := by group
    rw [hinv_eq, charPlaq_inv G R (h⁻¹ * g)]
  have hint_sum : Integrable
      (fun h : G ↦ (Real.exp (τ * charPlaq G R h)) ^ 2 + (Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2)
      (probHaar G) := hint_sq1.add hint_sqg
  have hexp_sq :
      (fun h : G ↦ (Real.exp (τ * charPlaq G R h) - Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2) =
      fun h : G ↦
        ((Real.exp (τ * charPlaq G R h)) ^ 2 + (Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2) -
          2 * (Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (g⁻¹ * h))) := by
    funext h
    ring
  rw [hexp_sq, integral_sub hint_sum hint_prod,
    integral_add hint_sq1 hint_sqg, integral_const_mul, ← hid1, hid_shift, hid_cross]
  ring

omit [T2Space G] [SecondCountableTopology G] in
/-- Global maximum at `1 ∈ G`: `haarHeatConv G R τ g ≤ haarHeatConv G R τ 1` for all `g ∈ G`. -/
theorem haarHeatConv_le_at_one {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) :
    haarHeatConv G R τ g ≤ haarHeatConv G R τ 1 := by
  have hnn : 0 ≤ ∫ h : G,
      (Real.exp (τ * charPlaq G R h) - Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2 ∂(probHaar G) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith [two_sub_haarHeatConv_eq_integral_sq G R τ g]

omit [T2Space G] [SecondCountableTopology G] in
/-- Normalization `menottiOnofriLogPlaq G R τ 1 = 0`. -/
@[simp]
theorem menottiOnofriLogPlaq_one {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) :
    menottiOnofriLogPlaq G R τ 1 = 0 := by
  unfold menottiOnofriLogPlaq
  rw [div_self (haarHeatConv_pos G R τ 1).ne', Real.log_one]

omit [T2Space G] [SecondCountableTopology G] in
/-- At zero smearing parameter `τ = 0`, `haarHeatConv` is `1` and `menottiOnofriLogPlaq` is `0`. -/
@[simp]
theorem menottiOnofriLogPlaq_zero_left {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    haarHeatConv G R 0 g = 1 ∧ menottiOnofriLogPlaq G R 0 g = 0 := by
  have hk : ∀ x : G, haarHeatConv G R 0 x = 1 := fun x ↦ by
    unfold haarHeatConv
    simp [integral_const]
  exact ⟨hk g, by unfold menottiOnofriLogPlaq; rw [hk g, hk 1, div_one, Real.log_one]⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- **HK1b (`menottiOnofriLogPlaq_nonpos_and_bounded`):**
    For every unitary representation `R : ContUnitaryRep G d`, smearing scale `τ ∈ ℝ`, and `g ∈ G`:
    1. `menottiOnofriLogPlaq G R τ g ≤ 0` (the flat holonomy `1` maximizes the potential globally);
    2. `-(2 * |τ| * (d : ℝ)) ≤ menottiOnofriLogPlaq G R τ g`;
    3. `|menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * (d : ℝ)` (uniform boundedness across `G`);
    4. `menottiOnofriLogPlaq` is conjugation-invariant and inversion-symmetric. -/
theorem menottiOnofriLogPlaq_nonpos_and_bounded {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) (g : G) :
    menottiOnofriLogPlaq G R τ g ≤ 0 ∧
    -(2 * |τ| * (d : ℝ)) ≤ menottiOnofriLogPlaq G R τ g ∧
    |menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * (d : ℝ) ∧
    (∀ u : G, menottiOnofriLogPlaq G R τ (u * g * u⁻¹) = menottiOnofriLogPlaq G R τ g) ∧
    menottiOnofriLogPlaq G R τ g⁻¹ = menottiOnofriLogPlaq G R τ g := by
  have hpos1 := haarHeatConv_pos G R τ 1
  have hposg := haarHeatConv_pos G R τ g
  have hdiv_pos : 0 < haarHeatConv G R τ g / haarHeatConv G R τ 1 := div_pos hposg hpos1
  have hle1 : haarHeatConv G R τ g / haarHeatConv G R τ 1 ≤ 1 :=
    (div_le_one hpos1).mpr (haarHeatConv_le_at_one G R τ g)
  have hnonpos : menottiOnofriLogPlaq G R τ g ≤ 0 := by
    unfold menottiOnofriLogPlaq
    exact Real.log_nonpos hdiv_pos.le hle1
  have hpt_lo : ∀ h : G,
      Real.exp (-(2 * |τ| * (d : ℝ))) *
        (Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * 1))) ≤
      Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g)) := by
    intro h
    rw [mul_one, charPlaq_inv G R h]
    have hb1 := abs_charPlaq_le_dim G R h
    have hb2 := abs_charPlaq_le_dim G R (h⁻¹ * g)
    have hdiff_abs : |τ * charPlaq G R (h⁻¹ * g) - τ * charPlaq G R h| ≤ 2 * |τ| * (d : ℝ) := by
      rw [← mul_sub, abs_mul]
      have hsub : |charPlaq G R (h⁻¹ * g) - charPlaq G R h| ≤ 2 * (d : ℝ) := by
        linarith [abs_sub (charPlaq G R (h⁻¹ * g)) (charPlaq G R h)]
      nlinarith [abs_nonneg τ]
    have hlo_arg : τ * charPlaq G R h - 2 * |τ| * (d : ℝ) ≤ τ * charPlaq G R (h⁻¹ * g) := by
      linarith [(abs_le.mp hdiff_abs).1]
    have hexp_le :
        Real.exp (-(2 * |τ| * (d : ℝ)) + τ * charPlaq G R h) ≤
          Real.exp (τ * charPlaq G R (h⁻¹ * g)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at hexp_le
    have hpos_eh : 0 ≤ Real.exp (τ * charPlaq G R h) := (Real.exp_pos _).le
    calc Real.exp (-(2 * |τ| * (d : ℝ))) *
            (Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R h))
        = Real.exp (τ * charPlaq G R h) *
            (Real.exp (-(2 * |τ| * (d : ℝ))) * Real.exp (τ * charPlaq G R h)) := by ring
      _ ≤ Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g)) :=
          mul_le_mul_of_nonneg_left hexp_le hpos_eh
  have hc_id : Continuous fun h : G ↦
      Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_charPlaq G R).comp (continuous_inv.mul continuous_const))))
  have hc_g : Continuous fun h : G ↦
      Real.exp (τ * charPlaq G R h) * Real.exp (τ * charPlaq G R (h⁻¹ * g)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_charPlaq G R).comp (continuous_inv.mul continuous_const))))
  have hint_lo := integral_mono (μ := probHaar G)
    ((hc_id.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    (hc_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hpt_lo
  rw [integral_const_mul] at hint_lo
  change Real.exp (-(2 * |τ| * (d : ℝ))) * haarHeatConv G R τ 1 ≤ haarHeatConv G R τ g at hint_lo
  have hdiv_ge : Real.exp (-(2 * |τ| * (d : ℝ))) ≤ haarHeatConv G R τ g / haarHeatConv G R τ 1 :=
    (le_div_iff₀ hpos1).mpr hint_lo
  have hlo : -(2 * |τ| * (d : ℝ)) ≤ menottiOnofriLogPlaq G R τ g := by
    unfold menottiOnofriLogPlaq
    exact (Real.le_log_iff_exp_le hdiv_pos).mpr hdiv_ge
  have habs : |menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * (d : ℝ) :=
    abs_le.mpr ⟨hlo, le_trans hnonpos (by positivity)⟩
  refine ⟨hnonpos, hlo, habs, fun u ↦ ?_, ?_⟩
  · unfold menottiOnofriLogPlaq
    rw [haarHeatConv_conj G R τ u g]
  · unfold menottiOnofriLogPlaq
    rw [haarHeatConv_inv G R τ g]

omit [T2Space G] in
/-- Continuity of `menottiOnofriLogPlaq G R τ` across `G`. -/
theorem continuous_menottiOnofriLogPlaq {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ) :
    Continuous (menottiOnofriLogPlaq G R τ) := by
  unfold menottiOnofriLogPlaq
  exact Continuous.log
    ((continuous_haarHeatConv G R τ).div continuous_const (fun _ ↦ (haarHeatConv_pos G R τ 1).ne'))
    (fun g ↦ (div_pos (haarHeatConv_pos G R τ g) (haarHeatConv_pos G R τ 1)).ne')

omit [T2Space G] [SecondCountableTopology G] in
/-- **HK1c (`wilsonBoltzmann4D_menottiOnofri_eq_prod_rpow`):**
    Evaluating `wilsonBoltzmann4D` on `menottiOnofriLogPlaq G R τ` equals the exact plaquette
    product `∏_p (haarHeatConv G R τ (U_p) / haarHeatConv G R τ 1) ^ β`, bounded above by `1` for
    all `0 ≤ β` and attaining `1` on every pure-gauge configuration `gaugeTransform4D g 1`. -/
theorem wilsonBoltzmann4D_menottiOnofri_eq_prod_rpow
    {N : Fin 4 → ℕ} [∀ μ : Fin 4, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (τ β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β U =
      (∏ p : Plaquette4D N,
        (haarHeatConv G R τ (plaquetteHolonomy4D U p) / haarHeatConv G R τ 1) ^ β) ∧
    (0 ≤ β → wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β U ≤ 1) ∧
    (∀ g : Site4D N → G,
      wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β
        (gaugeTransform4D g (1 : Link4D N → G)) = 1) := by
  have hprod : wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β U =
      ∏ p : Plaquette4D N,
        (haarHeatConv G R τ (plaquetteHolonomy4D U p) / haarHeatConv G R τ 1) ^ β := by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    unfold plaqSum
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpos : 0 < haarHeatConv G R τ (plaquetteHolonomy4D U p) / haarHeatConv G R τ 1 :=
      div_pos (haarHeatConv_pos G R τ _) (haarHeatConv_pos G R τ 1)
    rw [Real.rpow_def_of_pos hpos]
    unfold menottiOnofriLogPlaq
    ring_nf
  refine ⟨hprod, fun hβ ↦ ?_, fun g ↦ ?_⟩
  · rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    refine Real.exp_le_one_iff.mpr ?_
    unfold plaqSum
    exact mul_nonpos_of_nonneg_of_nonpos hβ
      (Finset.sum_nonpos fun p _ ↦ (menottiOnofriLogPlaq_nonpos_and_bounded G R τ _).1)
  · rw [wilsonBoltzmann4D_gauge_invariant (menottiOnofriLogPlaq G R τ)
      (fun u x ↦ (menottiOnofriLogPlaq_nonpos_and_bounded G R τ x).2.2.2.1 u) β g 1,
      wilsonBoltzmann4D_eq_exp_plaqSum]
    have hplaq1 : ∀ p : Plaquette4D N, plaquetteHolonomy4D (1 : Link4D N → G) p = 1 := fun p ↦ by
      simp [plaquetteHolonomy4D]
    unfold plaqSum
    simp [hplaq1, menottiOnofriLogPlaq_one]

end KernelIdentities

end SelfConvolvedHaarHeatKernel

/-!
## Step 2: Two-Sided Vacuum Uniqueness vs. Center-Blind Quotients and Bhanot–Creutz Dips (`HK2`)

Why does representation faithfulness separate topological false vacua from genuine vacuum uniqueness,
and why does a pure fundamental character avoid the Bhanot–Creutz mixed-action phase transition?
1. Because `probHaar G` is strictly positive on nonempty open sets, the square-deficit integral
   vanishes at `τ ≠ 0` if and only if `charPlaq G R g = d`, which by `two_deficit_eq` holds if and
   only if `R.ρ g = 1` (`menottiOnofriLogPlaq_eq_zero_iff_map_one`).
2. Hence `menottiOnofriLogPlaq G R τ g = 0 ↔ g = 1` holds for all `g ∈ G` if and only if `R.ρ` is
   injective (`menottiOnofri_unique_vacuum_iff_injective`).
3. On simply connected `Spin(4k)` (`k ≥ 2`), the irreducible chiral spinor `S_+` has a nontrivial
   kernel element `z ≠ 1` with `menottiOnofriLogPlaq = 0` (a degenerate false vacuum), whereas the
   Dirac carrier `S_+ ⊕ S_-` (`spin4kDiracFaithfulCarrier`) makes `g = 1` the unique vacuum!
4. On `SU(2)`, mixing fundamental weight `w_f > 0` with adjoint weight `w_a` satisfying `4 * w_a > w_f`
   creates an interior critical angle `ψ_c ∈ (0, π)` and turns `-I` (`ψ = π`) into a strict secondary
   maximum, whereas `w_a = 0` is strictly decreasing across `[0, π]`.
-/

section VacuumUniquenessAndFoils

private lemma continuous_nonneg_eq_zero_of_integral_probHaar_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℝ} (hf : Continuous f) (hf_nn : ∀ h : G, 0 ≤ f h)
    (hint0 : ∫ h : G, f h ∂(probHaar G) = 0) (h₀ : G) :
    f h₀ = 0 := by
  have hf_int : Integrable f (probHaar G) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : f =ᵐ[probHaar G] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hint0
  by_contra hne
  have hpos : 0 < f h₀ := lt_of_le_of_ne (hf_nn h₀) (Ne.symm hne)
  let O : Set G := {h : G | 0 < f h}
  have hO_open : IsOpen O := isOpen_lt continuous_const hf
  have hO_pos : 0 < (probHaar G) O := hO_open.measure_pos (probHaar G) ⟨h₀, hpos⟩
  have hzero_set : (probHaar G) {h : G | f h ≠ 0} = 0 := ae_iff.mp hae
  have hsub : O ⊆ {h : G | f h ≠ 0} := fun h hh ↦ ne_of_gt hh
  exact absurd (le_trans (measure_mono hsub) (le_of_eq hzero_set)) (not_le.mpr hO_pos)

private lemma charPlaq_eq_dim_iff_map_one
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : G) :
    charPlaq G R g = (d : ℝ) ↔ R.ρ g = 1 := by
  constructor
  · intro hchar
    have hdef := two_deficit_eq R 1 g
    rw [inv_one, one_mul, hchar, sub_self, mul_zero] at hdef
    have hsum0 : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (R.ρ g i j - R.ρ 1 i j) = 0 := hdef.symm
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (R.ρ g i j - R.ρ 1 i j)).mp hsum0
    ext i j
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Complex.normSq_nonneg (R.ρ g i k - R.ρ 1 i k)).mp (houter i (Finset.mem_univ i))
    have hij0 := Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j))
    rw [ ← R.ρ_one ]
    exact sub_eq_zero.mp hij0
  · intro hρ1
    unfold charPlaq ContUnitaryRep.char
    rw [hρ1, Matrix.trace_one]
    simp

/-- **HK2a (`menottiOnofriLogPlaq_eq_zero_iff_map_one`):**
    For any compact topological group `G`, continuous unitary representation `R`, and nonzero smearing
    scale `τ ≠ 0`, the Menotti–Onofri plaquette potential vanishes at `g ∈ G` if and only if `g` lies
    in the representation kernel `R.ρ g = 1`. -/
theorem menottiOnofriLogPlaq_eq_zero_iff_map_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {τ : ℝ} (hτ : τ ≠ 0) (g : G) :
    menottiOnofriLogPlaq G R τ g = 0 ↔ R.ρ g = 1 := by
  have hpos1 := haarHeatConv_pos G R τ 1
  have hposg := haarHeatConv_pos G R τ g
  constructor
  · intro hlog0
    unfold menottiOnofriLogPlaq at hlog0
    have hdiv1 : haarHeatConv G R τ g / haarHeatConv G R τ 1 = 1 := by
      have h := congrArg Real.exp hlog0
      rwa [Real.exp_log (div_pos hposg hpos1), Real.exp_zero] at h
    have heq_conv : haarHeatConv G R τ g = haarHeatConv G R τ 1 := (div_eq_one_iff_eq hpos1.ne').mp hdiv1
    have hint0 : ∫ h : G,
        (Real.exp (τ * charPlaq G R h) - Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2 ∂(probHaar G) = 0 := by
      linarith [two_sub_haarHeatConv_eq_integral_sq G R τ g]
    have hc_sq : Continuous fun h : G ↦
        (Real.exp (τ * charPlaq G R h) - Real.exp (τ * charPlaq G R (g⁻¹ * h))) ^ 2 :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))).sub
        (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_charPlaq G R).comp (continuous_const.mul continuous_id))))).pow 2
    have h_at_one := continuous_nonneg_eq_zero_of_integral_probHaar_zero hc_sq
      (fun _ ↦ sq_nonneg _) hint0 1
    have hexp_eq : Real.exp (τ * charPlaq G R 1) = Real.exp (τ * charPlaq G R (g⁻¹ * 1)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp h_at_one)
    rw [mul_one, charPlaq_inv G R g, charPlaq_one_dim] at hexp_eq
    have hmul_eq : τ * (d : ℝ) = τ * charPlaq G R g := Real.exp_injective hexp_eq
    have hchar_eq : charPlaq G R g = (d : ℝ) := (mul_left_cancel₀ hτ hmul_eq).symm
    exact (charPlaq_eq_dim_iff_map_one R g).mp hchar_eq
  · intro hρ1
    have hchar_shift : ∀ h : G, charPlaq G R (h⁻¹ * g) = charPlaq G R h := fun h ↦ by
      have h1 : charPlaq G R (h⁻¹ * g) = charPlaq G R h⁻¹ := by
        unfold charPlaq ContUnitaryRep.char
        rw [R.ρ_mul, hρ1, mul_one]
      rw [h1, charPlaq_inv G R h]
    have hconv_eq : haarHeatConv G R τ g = haarHeatConv G R τ 1 := by
      unfold haarHeatConv
      refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
      dsimp only
      rw [hchar_shift h, mul_one, charPlaq_inv G R h]
    unfold menottiOnofriLogPlaq
    rw [hconv_eq, div_self hpos1.ne', Real.log_one]

/-- **HK2b (`menottiOnofri_unique_vacuum_iff_injective`):**
    Two-sided faithfulness equivalence: at every nonzero smearing scale `τ ≠ 0`, `g = 1` is the unique
    root of `menottiOnofriLogPlaq G R τ g = 0` on `G` if and only if `R.ρ` is injective. -/
theorem menottiOnofri_unique_vacuum_iff_injective
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {τ : ℝ} (hτ : τ ≠ 0) :
    (∀ g : G, menottiOnofriLogPlaq G R τ g = 0 ↔ g = 1) ↔ Function.Injective R.ρ := by
  constructor
  · intro huniq g₁ g₂ hρeq
    have hmap1 : R.ρ (g₁⁻¹ * g₂) = 1 := by
      calc R.ρ (g₁⁻¹ * g₂) = R.ρ g₁⁻¹ * R.ρ g₂ := R.ρ_mul g₁⁻¹ g₂
        _ = R.ρ g₁⁻¹ * R.ρ g₁ := by rw [hρeq]
        _ = R.ρ (g₁⁻¹ * g₁) := (R.ρ_mul g₁⁻¹ g₁).symm
        _ = R.ρ 1 := by rw [inv_mul_cancel]
        _ = 1 := R.ρ_one
    have h0 : menottiOnofriLogPlaq G R τ (g₁⁻¹ * g₂) = 0 :=
      (menottiOnofriLogPlaq_eq_zero_iff_map_one G R hτ (g₁⁻¹ * g₂)).mpr hmap1
    have heq1 : g₁⁻¹ * g₂ = 1 := (huniq (g₁⁻¹ * g₂)).mp h0
    exact inv_mul_eq_one.mp heq1
  · intro hinj g
    rw [menottiOnofriLogPlaq_eq_zero_iff_map_one G R hτ g]
    exact ⟨fun h1 ↦ hinj (h1.trans R.ρ_one.symm), fun hg ↦ by rw [hg, R.ρ_one]⟩

/-- **HK2c (`spin4k_chiral_false_vacuum_vs_dirac_unique`):**
    Concrete two-sided demonstration on `Spin(4k)` (`k ≥ 2`, non-cyclic center `ℤ_2 × ℤ_2`):
    1. On the irreducible chiral half-spinor carrier `(spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep`
       (`S_+`), there exists a nontrivial element `z ≠ 1` in `Spin4kGroup k` with
       `menottiOnofriLogPlaq ... τ z = 0` (a false vacuum invisible to `S_+`);
    2. On the faithful reducible Dirac carrier `(spin4kDiracFaithfulCarrier k hk).rep` (`S_+ ⊕ S_-`),
       `menottiOnofriLogPlaq ... τ g = 0 ↔ g = 1` holds across all `g ∈ Spin4kGroup k`. -/
theorem spin4k_chiral_false_vacuum_vs_dirac_unique
    (k : ℕ) (hk : 2 ≤ k) {τ : ℝ} (hτ : τ ≠ 0) :
    (∃ z : Spin4kGroup k, z ≠ 1 ∧
      menottiOnofriLogPlaq (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep τ z = 0) ∧
    (∀ g : Spin4kGroup k,
      menottiOnofriLogPlaq (Spin4kGroup k)
        (spin4kDiracFaithfulCarrier k hk).rep τ g = 0 ↔ g = 1) := by
  obtain ⟨hnot_inj_plus, _, _, _⟩ := spin4kDiracRep_faithful_not_irred k hk
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    have huniq : ∀ g : Spin4kGroup k,
        menottiOnofriLogPlaq (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep τ g = 0 ↔ g = 1 := by
      intro g
      refine ⟨fun h0 ↦ ?_, fun hg ↦ by subst hg; exact menottiOnofriLogPlaq_one _ _ _⟩
      by_contra hne
      exact hno g hne h0
    have hinj := (menottiOnofri_unique_vacuum_iff_injective (Spin4kGroup k)
      (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep hτ).mp huniq
    exact hnot_inj_plus hinj
  · exact (menottiOnofri_unique_vacuum_iff_injective (Spin4kGroup k)
      (spin4kDiracFaithfulCarrier k hk).rep hτ).mpr (spin4kDiracFaithfulCarrier k hk).faithful

/-- Mixed fundamental-plus-adjoint `SU(2)` class potential `w_f * (2 cos ψ) + w_a * (4 cos² ψ - 1)`
    parameterized by conjugacy angle `ψ ∈ [0, π]` (`Re Tr_2 = 2 cos ψ`, `Tr_3 = 4 cos² ψ - 1`). -/
def su2MixedPlaq (w_f w_a ψ : ℝ) : ℝ :=
  w_f * (2 * Real.cos ψ) + w_a * (4 * Real.cos ψ ^ 2 - 1)

/-- **HK2d (`bhanotCreutz_mixed_secondary_max_foil`):**
    Two-sided separation between the pure fundamental `SU(2)` character and the Bhanot–Creutz mixed
    fundamental-plus-adjoint action on `[0, π]`:
    1. When `0 < w_f` and `w_a = 0`, `su2MixedPlaq w_f 0` is strictly decreasing on `[0, π]` and has
       non-vanishing derivative `-2 * w_f * sin ψ < 0` on the entire open interior `(0, π)`;
    2. When `0 < w_f` and `w_f < 4 * w_a`, there exists an interior critical angle `ψ_c ∈ (π / 2, π)`
       where `HasDerivAt (su2MixedPlaq w_f w_a) 0 ψ_c` and
       `su2MixedPlaq w_f w_a ψ_c + (4 * w_a - w_f) ^ 2 / (4 * w_a) = su2MixedPlaq w_f w_a π`,
       so the central antipode `ψ = π` (`-I ∈ SU(2)`) sits strictly higher than the barrier at `ψ_c`! -/
theorem bhanotCreutz_mixed_secondary_max_foil {w_f w_a : ℝ} (hwf : 0 < w_f) :
    (StrictAntiOn (su2MixedPlaq w_f 0) (Icc 0 Real.pi) ∧
      ∀ ψ ∈ Ioo 0 Real.pi,
        HasDerivAt (su2MixedPlaq w_f 0) (-2 * w_f * Real.sin ψ) ψ ∧
        -2 * w_f * Real.sin ψ < 0) ∧
    (w_f < 4 * w_a →
      ∃ ψ_c ∈ Ioo (Real.pi / 2) Real.pi,
        HasDerivAt (su2MixedPlaq w_f w_a) 0 ψ_c ∧
        su2MixedPlaq w_f w_a Real.pi - su2MixedPlaq w_f w_a ψ_c =
          (4 * w_a - w_f) ^ 2 / (4 * w_a) ∧
        su2MixedPlaq w_f w_a ψ_c < su2MixedPlaq w_f w_a Real.pi) := by
  have hderiv_all : ∀ (a : ℝ) (ψ : ℝ),
      HasDerivAt (su2MixedPlaq w_f a)
        (-2 * Real.sin ψ * (w_f + 4 * a * Real.cos ψ)) ψ := fun a ψ ↦ by
    unfold su2MixedPlaq
    have h1 : HasDerivAt (fun t : ℝ ↦ w_f * (2 * Real.cos t))
        (w_f * (2 * -Real.sin ψ)) ψ :=
      ((Real.hasDerivAt_cos ψ).const_mul 2).const_mul w_f
    have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (2 * Real.cos ψ * -Real.sin ψ) ψ :=
      ((Real.hasDerivAt_cos ψ).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ a * (4 * Real.cos t ^ 2 - 1))
        (a * (4 * (2 * Real.cos ψ * -Real.sin ψ))) ψ :=
      ((hcos2.const_mul 4).sub_const 1).const_mul a
    exact (h1.add h2).congr_deriv (by ring)
  refine ⟨⟨?_, ?_⟩, fun hdom ↦ ?_⟩
  · intro x hx y hy hxy
    unfold su2MixedPlaq
    have hcos : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx hy hxy
    linarith [mul_lt_mul_of_pos_left hcos (by positivity : (0 : ℝ) < 2 * w_f)]
  · intro ψ hψ
    have hd := hderiv_all 0 ψ
    have heq : -2 * Real.sin ψ * (w_f + 4 * 0 * Real.cos ψ) = -2 * w_f * Real.sin ψ := by ring
    rw [heq] at hd
    have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
    exact ⟨hd, by nlinarith⟩
  · have hwa : 0 < w_a := by linarith
    set x_c : ℝ := -w_f / (4 * w_a)
    have hxc_gt : -1 < x_c := by
      dsimp only [x_c]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hxc_lt : x_c < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    set ψ_c : ℝ := Real.arccos x_c
    have hcos_c : Real.cos ψ_c = x_c := Real.cos_arccos hxc_gt.le (by linarith : x_c ≤ 1)
    have hψ_gt : Real.pi / 2 < ψ_c := by
      dsimp only [ψ_c]
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨hxc_gt.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hxc_lt
    have hψ_lt : ψ_c < Real.pi := by
      dsimp only [ψ_c]
      rw [← Real.arccos_neg_one]
      exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ ⟨hxc_gt.le, by linarith⟩ hxc_gt
    have hd_c := hderiv_all w_a ψ_c
    have hzero_d : -2 * Real.sin ψ_c * (w_f + 4 * w_a * Real.cos ψ_c) = 0 := by
      rw [hcos_c]
      dsimp only [x_c]
      have hne : (4 * w_a : ℝ) ≠ 0 := by positivity
      have hlin : w_f + 4 * w_a * (-w_f / (4 * w_a)) = 0 := by
        field_simp [hne]; ring
      rw [hlin, mul_zero]
    rw [hzero_d] at hd_c
    have hdiff :
        su2MixedPlaq w_f w_a Real.pi - su2MixedPlaq w_f w_a ψ_c =
          (4 * w_a - w_f) ^ 2 / (4 * w_a) := by
      unfold su2MixedPlaq
      rw [Real.cos_pi, hcos_c]
      dsimp only [x_c]
      have hne : (4 * w_a : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hpos_diff : 0 < (4 * w_a - w_f) ^ 2 / (4 * w_a) :=
      div_pos (sq_pos_of_pos (by linarith)) (by positivity)
    exact ⟨ψ_c, ⟨hψ_gt, hψ_lt⟩, hd_c, hdiff, by linarith⟩

end VacuumUniquenessAndFoils

/-!
## Step 3: Exact `stapledBlockKer` Weight Pushforward and Partition Preservation (`HK3`)

Generalizing `wilsonPartition4D_stapled_eq` from bare single-plaquette Wilson weights to *any*
continuous fine lattice weight `W : (Link4D Nf → G) → ℝ` (including Symanzik-dressed and
Menotti–Onofri heat-kernel weights), pushing `W` forward through `stapledBlockKer` preserves the
total Haar integral, coarse gauge invariance, and coarse translation invariance with zero error.
-/

section GeneralStapledWeightPushforward

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Coarse Boltzmann weight pushed forward from an arbitrary fine weight `W : (Link4D Nf → G) → ℝ`
    through the normalized `192`-path Markov kernel `stapledBlockKer G s a`. -/
def stapledPushforwardWeight {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a : ℝ) (W : (Link4D Nf → G) → ℝ) (V : Link4D Nc → G) : ℝ :=
  ∫ U : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U ∂(linkHaar4D G Nf)

omit [T2Space G] in
/-- **HK3a (`integral_stapledPushforwardWeight_eq`):**
    For every continuous kernel potential `s` and continuous fine weight `W`, integrating
    `stapledPushforwardWeight G s a W` over the coarse lattice `linkHaar4D G Nc` reproduces the
    fine integral `∫ U, W U ∂(linkHaar4D G Nf)` identically, while preserving continuity, strict
    positivity, coarse gauge invariance, and coarse translation invariance. -/
theorem integral_stapledPushforwardWeight_eq
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a : ℝ) {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) :
    Continuous (stapledPushforwardWeight G (Nf := Nf) (Nc := Nc) s a W) ∧
    (∫ V : Link4D Nc → G,
      stapledPushforwardWeight G (Nf := Nf) (Nc := Nc) s a W V ∂(linkHaar4D G Nc)) =
      (∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf)) ∧
    ((∀ (g : Site4D Nf → G) (U : Link4D Nf → G), W (gaugeTransform4D g U) = W U) →
      ∀ (gc : Site4D Nc → G) (V : Link4D Nc → G),
        stapledPushforwardWeight G s a W (gaugeTransform4D gc V) =
          stapledPushforwardWeight G s a W V) ∧
    ((∀ (v : Site4D Nc) (U : Link4D Nf → G), W (shiftConfig (dblSite4D (Nf := Nf) v) U) = W U) →
      ∀ (v : Site4D Nc) (V : Link4D Nc → G),
        stapledPushforwardWeight G s a W (shiftConfig v V) =
          stapledPushforwardWeight G s a W V) := by
  have hK_cont : Continuous
      (Function.uncurry (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a)) :=
    continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a
  have hjoint : Continuous fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 * W p.2 :=
    (hK_cont.comp (continuous_snd.prodMk continuous_fst)).mul (hW.comp continuous_snd)
  have hcont_push : Continuous (stapledPushforwardWeight G (Nf := Nf) (Nc := Nc) s a W) := by
    unfold stapledPushforwardWeight
    exact continuous_integral_compact (linkHaar4D G Nf)
      (fun (V : Link4D Nc → G) (U : Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U) hjoint
  have hjoint_swap : Continuous (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U) :=
    hK_cont.mul (hW.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * W U)
      ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hjoint_swap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_eq :
      (∫ V : Link4D Nc → G,
        stapledPushforwardWeight G (Nf := Nf) (Nc := Nc) s a W V ∂(linkHaar4D G Nc)) =
      (∫ U : Link4D Nf → G, W U ∂(linkHaar4D G Nf)) := by
    unfold stapledPushforwardWeight
    rw [← MeasureTheory.integral_integral_swap hInt]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change (∫ V : Link4D Nc → G,
      stapledBlockKer G s a U V * W U ∂(linkHaar4D G Nc)) = W U
    rw [MeasureTheory.integral_mul_const, integral_stapledBlockKer G hs a U, one_mul]
  refine ⟨hcont_push, hint_eq, fun hW_gauge gc V ↦ ?_, fun hW_shift v V ↦ ?_⟩
  · unfold stapledPushforwardWeight
    let gf : Site4D Nf → G := fun y ↦
      if hy : ∃ x : Site4D Nc, y = dblSite4D (Nf := Nf) x then gc hy.choose else 1
    have hgf_coarse : coarseGaugeOf (Nc := Nc) gf = gc := by
      funext x
      unfold coarseGaugeOf
      dsimp only [gf]
      have hex : ∃ x' : Site4D Nc, dblSite4D (Nf := Nf) x = dblSite4D (Nf := Nf) x' := ⟨x, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hinj_dbl : hex.choose = x := by
        funext μ
        have heq_μ := congrFun hex.choose_spec μ
        have hlt1 : 2 * (hex.choose μ).val < Nf μ := by
          have := ZMod.val_lt (hex.choose μ); have := hNf μ; omega
        have hlt2 : 2 * (x μ).val < Nf μ := by
          have := ZMod.val_lt (x μ); have := hNf μ; omega
        have hv := congrArg ZMod.val heq_μ
        simp only [dblSite4D, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective _ (by omega)
      rw [hinj_dbl]
    set me := (gaugeHomeomorph4D G (N := Nf) gf).toMeasurableEquiv
    have hmp_g : MeasurePreserving me (linkHaar4D G Nf) (linkHaar4D G Nf) :=
      measurePreserving_gaugeTransform4D G (N := Nf) gf
    conv_lhs =>
      rw [← hmp_g.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (gaugeTransform4D gf U) (gaugeTransform4D gc V) * W (gaugeTransform4D gf U) = _
    have hcov := stapledBlockKer_gauge_covariant G hNf hs hs_conj a gf U V
    rw [hgf_coarse] at hcov
    rw [hcov, hW_gauge gf U]
  · unfold stapledPushforwardWeight
    have hmp_s := Peristrophe.measurePreserving_shiftConfig
      (G := G) (N := Nf) (dblSite4D (Nf := Nf) v)
    conv_lhs =>
      rw [← hmp_s.map_eq,
        (shiftConfig (G := G) (dblSite4D (Nf := Nf) v)).measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    dsimp only
    rw [stapledBlockKer_shift_covariant G hNf s a v U V, hW_shift v U]

omit [T2Space G] in
/-- **HK3b (`wilsonPartition4D_menottiOnofri_stapled_eq`):**
    Pushing the normalized Menotti–Onofri Boltzmann weight `wilsonBoltzmann4D (menottiOnofriLogPlaq G R τ) β`
    forward through `stapledBlockKer` reproduces `wilsonPartition4D` and `swapDefect4D` without error. -/
theorem wilsonPartition4D_menottiOnofri_stapled_eq
    {L_c : ℕ} [NeZero L_c] {d : ℕ} (R : ContUnitaryRep G d) (τ a : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    letI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
    let s_mo := menottiOnofriLogPlaq G R τ
    (∫ V : Link4D (boxHalf4D L_c) → G,
      coarseBoltzmann4D G
        (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s_mo a) s_mo β V
      ∂(linkHaar4D G (boxHalf4D L_c))) =
      wilsonPartition4D G s_mo β (boxHalf4D (2 * L_c)) ∧
    2 * Real.log (∫ V : Link4D (boxHalf4D L_c) → G,
          coarseBoltzmann4D G
            (stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) s_mo a) s_mo β V
          ∂(linkHaar4D G (boxHalf4D L_c))) -
      Real.log (∫ V : Link4D (boxFull4D L_c) → G,
          coarseBoltzmann4D G
            (stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) s_mo a) s_mo β V
          ∂(linkHaar4D G (boxFull4D L_c))) =
      swapDefect4D G s_mo β (2 * L_c) := by
  letI : NeZero (2 * L_c) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩
  have hs_mo : Continuous (menottiOnofriLogPlaq G R τ) := continuous_menottiOnofriLogPlaq G R τ
  exact ⟨wilsonPartition4D_stapled_eq G hs_mo a β,
    swapDefect4D_soft_block_eq G
      (continuous_stapledBlockKer G (Nf := boxHalf4D (2 * L_c)) (Nc := boxHalf4D L_c) hs_mo a)
      (continuous_stapledBlockKer G (Nf := boxFull4D (2 * L_c)) (Nc := boxFull4D L_c) hs_mo a)
      (integral_stapledBlockKer G hs_mo a)
      (integral_stapledBlockKer G hs_mo a) hs_mo hβ⟩

end GeneralStapledWeightPushforward

/-!
## Step 4: Strong-Coupling Dobrushin Cold Windows Across All Simple Groups & Faithful Carriers (`HK4`)

In `OneLinkDobrushinColdWindow4D`, explicit strong-coupling cold windows were specialized only to
`SU(2)` (`β ≤ 1 / 48`) and `E_8` (`β ≤ 1 / 5952`). Because every unitary representation `R` of
dimension `d` satisfies `|charPlaq G R g| ≤ d` and `enlargementLaws_swapDefect4D_char R`, we extend
Dobrushin coldness (`swapDefect4D ≤ 1 / 80`) uniformly to:
1. Every `(G, L : IsCompactConnectedSimpleLieGroup G)` across `[0, 1 / (24 * L.repDim)]` for `13728 ≤ N`
   (and up to any `β₁ < 1 / (18 * L.repDim)` from a finite side `N₁` onward, plus `[0, 1 / (48 * L.repDim)]`
   for `64 ≤ N` via `SecondMomentColdBand4D`);
2. Every `F : FaithfulGaugeCarrier G d` (including `Spin(4k)` Dirac `S_+ ⊕ S_-`) across `[0, 1 / (24 * d)]`
   for `13728 ≤ N`;
3. Every Menotti–Onofri plaquette potential `menottiOnofriLogPlaq G R τ` at side `429` whenever
   `2 * |τ| * d * β ≤ 1 / 24`.
-/

section UniversalDobrushinColdWindows

/-- Canonical one-link Dobrushin cold ceiling `1 / (24 * d)` for a unitary carrier of dimension `d`
    (reproducing `1 / 48` on `SU(2)` at `d = 2` and `1 / 5952` on `E_8` at `d = 248`). -/
def dobrushinColdCeiling (d : ℕ) : ℝ :=
  1 / (24 * (d : ℝ))

theorem dobrushinColdCeiling_pos {d : ℕ} (hd : 0 < d) : 0 < dobrushinColdCeiling d := by
  unfold dobrushinColdCeiling
  positivity

/-- For ANY continuous unitary representation `R : ContUnitaryRep G d` (`1 ≤ d`), every coupling
    `0 ≤ β ≤ dobrushinColdCeiling d` is cold (`swapDefect4D ≤ 1 / 80`) at side `429` and at every
    side `13728 ≤ N` (`13728 = 32 * 429`). -/
theorem charPlaq_dobrushin_cold_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (hd : 1 ≤ d) (R : ContUnitaryRep G d)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_hi : β ≤ dobrushinColdCeiling d) :
    swapDefect4D G (charPlaq G R) β 429 ≤ 1 / 80 ∧
    ∀ {N : ℕ}, 13728 ≤ N → swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdβ : (d : ℝ) * β ≤ 1 / 24 := by
    unfold dobrushinColdCeiling at hβ_hi
    have hmul := mul_le_mul_of_nonneg_left hβ_hi hd_pos.le
    have hsimp : (d : ℝ) * (1 / (24 * (d : ℝ))) = 1 / 24 := by
      field_simp [hd_pos.ne']
    rwa [hsimp] at hmul
  have h429 : swapDefect4D G (charPlaq G R) β 429 ≤ 1 / 80 := by
    have h1 : swapDefect4D G (charPlaq G R) β 429 ≤ oneLinkBound ((d : ℝ) * β) 214 :=
      swapDefect4D_le_oneLink (continuous_charPlaq G R) (abs_charPlaq_le_dim G R) hβ0
        (k := 214) (by norm_num) (by linarith)
    have hm := oneLinkBound_mono (r := (d : ℝ) * β) (r' := 1 / 24)
      (by positivity) hdβ (by norm_num) 214
    exact h1.trans (hm.trans oneLinkBound_le_at_24)
  refine ⟨h429, fun {N} hN ↦ ?_⟩
  have hfar := far_of_laws (interfaceICrit_swapDefect4D_char G R)
    (enlargementLaws_swapDefect4D_char R) β (N := 429) (by norm_num) h429 (M := N) (by omega)
  exact hfar.1.trans h429

/-- **HK4a (`simple_dobrushin_cold_window`):**
    Every compact connected simple Lie group `(G, L)` has `0 < dobrushinColdCeiling L.repDim`,
    satisfies `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80` across `[0, dobrushinColdCeiling L.repDim]`
    for all `13728 ≤ N` (hence `dobrushinColdCeiling L.repDim ≤ lastColdOf G L N`), and across
    `[0, 1 / (48 * L.repDim)]` for all `64 ≤ N`. -/
theorem simple_dobrushin_cold_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < dobrushinColdCeiling L.repDim ∧
    (∀ {β : ℝ}, 0 ≤ β → β ≤ dobrushinColdCeiling L.repDim →
      swapDefect4D G L.carrier.wilsonPlaq β 429 ≤ 1 / 80 ∧
      ∀ {N : ℕ}, 13728 ≤ N → swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∧
    (∀ {N : ℕ}, 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ∧
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / (48 * (L.repDim : ℝ)) →
      ∀ {N : ℕ}, 64 ≤ N → swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) := by
  have hd1 : 1 ≤ L.repDim := le_trans (by decide : 1 ≤ 2) L.hrepDim
  have hpos := dobrushinColdCeiling_pos (by omega : 0 < L.repDim)
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  refine ⟨hpos, fun {β} hβ0 hβ_hi ↦ ?_, fun {N} hN ↦ ?_, fun {β} hβ0 hβ48 {N} hN64 ↦ ?_⟩
  · rw [hplaq]
    exact charPlaq_dobrushin_cold_window G hd1 L.carrier.rep hβ0 hβ_hi
  · refine Aperanton.SimpleLieMatrixReduction4D.le_lastColdOf G L (by omega) ?_
    rw [hplaq]
    exact (charPlaq_dobrushin_cold_window G hd1 L.carrier.rep hpos.le le_rfl).2 hN
  · exact (carrier_uniform_cold_band L.carrier).1 hβ0 hβ48 hN64

/-- **HK4b (`simple_dobrushin_cold_window_lt`):**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)` and every `β₁ < 1 / (18 * L.repDim)`
    (generalizing `su2_cold_window_lt_36` where `18 * 2 = 36`), there exists a side `N₁` above which
    every coupling in `[0, β₁]` satisfies `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80`. -/
theorem simple_dobrushin_cold_window_lt
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β₁ : ℝ} (hβ₁ : β₁ < 1 / (18 * (L.repDim : ℝ))) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 := by
  rcases lt_or_ge β₁ 0 with hneg | hnn
  · exact ⟨0, fun _ _ β hβ0 hβ_le ↦ absurd (lt_of_le_of_lt (le_trans hβ0 hβ_le) hneg) (lt_irrefl _)⟩
  · have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have h18 : 18 * ((L.repDim : ℝ) * β₁) < 1 := by
      have hmul := mul_lt_mul_of_pos_left hβ₁ (by positivity : (0 : ℝ) < 18 * (L.repDim : ℝ))
      have hsimp : 18 * (L.repDim : ℝ) * (1 / (18 * (L.repDim : ℝ))) = 1 := by
        field_simp [hd_pos.ne']
      rwa [hsimp, mul_assoc] at hmul
    obtain ⟨k, hk1, hbd⟩ := exists_oneLinkBound_le (r := (L.repDim : ℝ) * β₁) (by positivity) h18
    refine ⟨32 * (2 * k + 1), fun N hN β hβ0 hβ_le ↦ ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq]
    have hside : swapDefect4D G (charPlaq G L.carrier.rep) β (2 * k + 1) ≤ 1 / 80 := by
      have hdβ_le : (L.repDim : ℝ) * β ≤ (L.repDim : ℝ) * β₁ :=
        mul_le_mul_of_nonneg_left hβ_le hd_pos.le
      have h18_β : 18 * (L.repDim : ℝ) * β < 1 := by linarith
      have h1 := swapDefect4D_le_oneLink (continuous_charPlaq G L.carrier.rep)
        (abs_charPlaq_le_dim G L.carrier.rep) hβ0 hk1 h18_β
      have hm := oneLinkBound_mono (r := (L.repDim : ℝ) * β) (r' := (L.repDim : ℝ) * β₁)
        (by positivity) hdβ_le h18 k
      exact h1.trans (hm.trans hbd)
    have hfar := far_of_laws (interfaceICrit_swapDefect4D_char G L.carrier.rep)
      (enlargementLaws_swapDefect4D_char L.carrier.rep) β (N := 2 * k + 1) (by omega) hside
      (M := N) hN
    exact hfar.1.trans hside

/-- **HK4c (`faithfulCarrier_dobrushin_cold_window`):**
    Every `F : FaithfulGaugeCarrier G d` (including reducible `Spin(4k)` Dirac `S_+ ⊕ S_-`) obeys
    `swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80` across `[0, dobrushinColdCeiling d]` for `13728 ≤ N`. -/
theorem faithfulCarrier_dobrushin_cold_window
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_hi : β ≤ dobrushinColdCeiling d) :
    swapDefect4D G F.wilsonPlaq β 429 ≤ 1 / 80 ∧
    ∀ {N : ℕ}, 13728 ≤ N → swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80 := by
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) F.two_le_dim
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  rw [hplaq]
  exact charPlaq_dobrushin_cold_window G hd1 F.rep hβ0 hβ_hi

/-- **HK4d (`menottiOnofri_dobrushin_cold_at_429`):**
    On the Menotti–Onofri plaquette potential `menottiOnofriLogPlaq G R τ`, every pair `(τ, β)` with
    `0 ≤ β` and `2 * |τ| * (d : ℝ) * β ≤ 1 / 24` satisfies `swapDefect4D ≤ 1 / 80` at side `429`. -/
theorem menottiOnofri_dobrushin_cold_at_429
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (τ : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hprod : 2 * |τ| * (d : ℝ) * β ≤ 1 / 24) :
    swapDefect4D G (menottiOnofriLogPlaq G R τ) β 429 ≤ 1 / 80 := by
  have hbnd : ∀ g : G, |menottiOnofriLogPlaq G R τ g| ≤ 2 * |τ| * (d : ℝ) :=
    fun g ↦ (menottiOnofriLogPlaq_nonpos_and_bounded G R τ g).2.2.1
  have h1 := swapDefect4D_le_oneLink (continuous_menottiOnofriLogPlaq G R τ) hbnd hβ0
    (k := 214) (by norm_num) (by linarith)
  have hm := oneLinkBound_mono (r := 2 * |τ| * (d : ℝ) * β) (r' := 1 / 24)
    (by positivity) hprod (by norm_num) 214
  exact h1.trans (hm.trans oneLinkBound_le_at_24)

end UniversalDobrushinColdWindows

/-!
## Step 5: Simply-Connected Contractibility, Unique Vacuum, and Intrinsic Large-Field Suppression (`HK5`)

Combining topological simple connectivity `[SimplyConnectedSpace G]` with representation injectivity
`(hinj : Function.Injective L.carrier.rep.ρ)` seals all four geometric anchors required by downstream
crossover and continuum modules:
1. Every closed loop `γ : Path (1 : G) 1` in `G` is homotopic to the constant loop `Path.refl 1`
   (`π_1(G, 1)` is trivial in the genuine topology of `G`, excluding `SO(3)` even under forged metadata);
2. Both `L.carrier.wilsonPlaq g = L.repDim ↔ g = 1` and `menottiOnofriLogPlaq G L.carrier.rep τ g = 0 ↔ g = 1`
   (`τ ≠ 0`) hold globally on `G` with zero central-kernel ambiguity;
3. `0 < killingRatio L` and `FaithfulGaugeCarrier.ofSimpleLieGroup L hinj` provide positive non-abelian
   Killing curvature;
4. On every four-dimensional even-side torus, `wilsonProb4D` suppresses single-plaquette deviations
   `δ ≤ L.repDim - L.carrier.wilsonPlaq (U_p)` at the intrinsic Lie-algebra rate
   `C_rate * β ^ (8 * simpleLieDim L) * exp (-(β * δ))`.
-/

section SimplyConnectedAnchors

/-- **HK5 (`simplyConnected_faithful_vacuum_and_largeField`):**
    Complete topological, representation-theoretic, and measure-theoretic anchor package for any
    simply connected compact simple Lie group `(G, L)` with injective defining carrier `hinj`. -/
theorem simplyConnected_faithful_vacuum_and_largeField
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hinj : Function.Injective L.carrier.rep.ρ) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < Aperanton.SimpleLieKillingCasimir4D.killingRatio L ∧
    (∀ g : G, L.carrier.wilsonPlaq g = (L.repDim : ℝ) ↔ g = 1) ∧
    (∀ {τ : ℝ}, τ ≠ 0 → ∀ g : G,
      menottiOnofriLogPlaq G L.carrier.rep τ g = 0 ↔ g = 1) ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G L.carrier.wilsonPlaq β N
            {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * simpleLieDim L) * Real.exp (-(β * δ)) := by
  have hloops : ∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hkill : 0 < Aperanton.SimpleLieKillingCasimir4D.killingRatio L :=
    Aperanton.SimpleLieKillingCasimir4D.killingRatio_pos L
  have hplaq_uniq : ∀ g : G, L.carrier.wilsonPlaq g = (L.repDim : ℝ) ↔ g = 1 := by
    intro g
    have hplaq : L.carrier.wilsonPlaq g = charPlaq G L.carrier.rep g := rfl
    rw [hplaq, charPlaq_eq_dim_iff_map_one L.carrier.rep g]
    exact ⟨fun h1 ↦ hinj (h1.trans L.carrier.rep.ρ_one.symm), fun hg ↦ by rw [hg, L.carrier.rep.ρ_one]⟩
  have hmo_uniq : ∀ {τ : ℝ}, τ ≠ 0 → ∀ g : G,
      menottiOnofriLogPlaq G L.carrier.rep τ g = 0 ↔ g = 1 :=
    fun {_} hτ ↦ (menottiOnofri_unique_vacuum_iff_injective G L.carrier.rep hτ).mpr hinj
  exact ⟨hloops, hkill, hplaq_uniq, hmo_uniq, simple_lie_plaquette_largeField_evenBox L⟩

end SimplyConnectedAnchors

end

end Aperanton.SimplyConnectedHeatKernelBridge4D

#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.haarHeatConv_pos
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.continuous_haarHeatConv
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.haarHeatConv_conj
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.haarHeatConv_inv
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.two_sub_haarHeatConv_eq_integral_sq
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.menottiOnofriLogPlaq_nonpos_and_bounded
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.wilsonBoltzmann4D_menottiOnofri_eq_prod_rpow
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.menottiOnofriLogPlaq_eq_zero_iff_map_one
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.menottiOnofri_unique_vacuum_iff_injective
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.spin4k_chiral_false_vacuum_vs_dirac_unique
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.bhanotCreutz_mixed_secondary_max_foil
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.integral_stapledPushforwardWeight_eq
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.wilsonPartition4D_menottiOnofri_stapled_eq
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.simple_dobrushin_cold_window
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.simple_dobrushin_cold_window_lt
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.faithfulCarrier_dobrushin_cold_window
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.menottiOnofri_dobrushin_cold_at_429
#print axioms Aperanton.SimplyConnectedHeatKernelBridge4D.simplyConnected_faithful_vacuum_and_largeField
