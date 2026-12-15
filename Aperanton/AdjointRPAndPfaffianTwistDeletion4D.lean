import Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.WilsonLatticeGroup4D

set_option linter.style.header false

/-!
# Adjoint Site-RP vs. Link-RP, 64-Sector Pfaffian Deletion, and Twisted-Torus Base (`UNB §54`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 54 (`APTD1`–`APTD4`), strictly before any code in this file was written.

This module establishes four unconditional results spanning Route 2 (smoothed single-plaquette
actions) and Route 4 (`ℝ² × T²_tw` / 64-sector Pfaffian `q = 1` fractional-instanton sectors):

1. **`APTD1`:** Proves unconditionally on `SU2Group` that negative-adjoint single-plaquette weights
   `exp(β_A (|Tr u|² - 1))` (`β_A < 0`) violate positive-definiteness `|f(u)| ≤ f(1)` (witnessed
   at `u = su2DiagI`, fencing negative-`β_A` actions to Site-Plane RP `T² ≥ 0`, contrasted with
   `menottiOnofriLogPlaq` Link-RP + Site-RP). Proves unconditionally for every
   `FaithfulGaugeCarrier G d` and every coercive symmetric class function `s` (`0 < c_lo`,
   `c_lo * (d - F.wilsonPlaq g) ≤ s 1 - s g ≤ c_hi * (d - F.wilsonPlaq g)`) the 4D Site-RP
   even-box chessboard large-field Peierls bound, `k = 0` initial small-field cutoff `L¹` bound,
   and explicit Dobrushin strong-coupling cold window (reusable by pure Wilson, Menotti–Onofri
   heat-kernel, and negative-`β_A` smoothed actions).
2. **`APTD2`:** Defines the 64-sector mod-2 topological Pfaffian `q(n) = n₀ n₅ + n₁ n₄ + n₂ n₃`
   (`36` sectors with `q = 0`, `28` with `q = 1`) and proves unconditionally by pure Site-Plane
   Reflection Positivity (`ymExpect4D_site_reflection_positive`, zero link-RP assumption) that on
   every four-even torus `N μ = 2 * n μ` (`0 < n μ`) and `z₁, z₂ ∈ Subgroup.center G`,
   `0 < Z[z₁, z₂] ≤ Z[z₁, 1] ≤ Z[0]` and `Z[z₁, z₂] ≤ Z[1, z₂] ≤ Z[0]`, forcing single-plane
   twist ratios `→ 1` under `q = 1` fractional-instanton proliferation.
3. **`APTD3`:** Embeds an exact zero-action twist eater `twistEaterSlabConfig4D` on
   `T²_big × T²_tw` (`twistedSlabBox4D L_big L_tw`, instantiated on `SU2Group` with
   `su2DiagI, su2Swap, su2NegOne`), proves the Abelian obstruction (`[CommGroup G]` has no flat
   twist eater and non-trivial `(2, 3)` slice holonomy product `z ≠ 1`), and proves unconditionally
   on `SU2Group` that no `H₀, H₁, H₂, H₃` satisfy `[H₀, H₁] = [H₂, H₃] = su2NegOne` with
   cross-commuting pairs (`su2_no_flat_q1_commutator_quadruple`), showing algebraically why every
   `q = 1` (`Q = 1/2`) sector has no flat classical vacuum (separating `q = 1` from `q = 0` / `Q₈`).
4. **`APTD4`:** Packages a `§60.5(B)`-compliant Route-4 adiabatic `ℝ² × T²_tw → T⁴` transfer
   witness (explicitly pairing spectral-gap floor with trace/multiplicity control `ς(n)`, never
   deriving a cold box from a spectral gap alone) and proves a disjunctive Route-2 / `q = 1` /
   Route-4 weld into `UnboundedCold` (`swapDefect4D` and `cubicDefect`) on
   `[SimplyConnectedSpace G_sc]` (refusing `SONGroup 3`).

`W = 0` on classical Site-RP Cauchy–Schwarz, finite-combinatorial `𝔽₂` Pfaffian counts, `2 × 2`
Pauli anti-commutator centralizer algebra, and Dobrushin interdependence.

## From which hypotheses

Each statement takes the hypotheses it names.  `APTD1a` is a statement on `SU2Group` and a
coupling `β_A < 0`.  `APTD1b` and `APTD1c` take a continuous class function `s` with
`s u⁻¹ = s u` and the two bounds `c_lo * (d - F.wilsonPlaq g) ≤ s 1 - s g ≤
c_hi * (d - F.wilsonPlaq g)` with `0 < c_lo`, `0 < c_hi`, on tori with even sides
`N μ = 2 * n μ` and couplings `1 ≤ β`.  `APTD1d` takes a continuous `s` with `|s g| ≤ b` and
`0 ≤ β ≤ 1 / (24 * b)`: it is the one-link bound of the library at the side 429.  `APTD2a` is
a count on `Fin 6 → ZMod 2`.  `APTD2b` and `APTD2c` take `N 0 = 2 * n 0`, `N 2 = 2 * n 2` with
`0 < n 0`, `0 < n 2`, a continuous class function `s` with `s u⁻¹ = s u`, any real `β` and two
central elements `z₁`, `z₂`; they hold no statement on the size of the ratio of the twisted
partition function `twPartition G s β N (twoPlaneTwist4D z₁ z₂)` to `wilsonPartition4D G s β N`.
`APTD3a` asks `z * (P * Q * P⁻¹ * Q⁻¹) = 1`; `APTD3b` a commutative group and `z ≠ 1`; `APTD3c`
is a statement on four elements of `SU2Group`.  `APTD4a` is a structure: its fields are a
sequence of couplings that tends to infinity, a sequence of sides, and at every `k` the bounds
`2 log Z_half - log Z_full ≤ ς_trace k * exp (-(m_tw k * N_seq k)) ≤ 1 / 80`, so an element of
it holds cold boxes along that sequence.  `APTD4b` concludes `UnboundedCold` of the swap
defect and of the cubic defect FROM ONE OF THREE HYPOTHESES: the bundle of the three-zone
step, the cutoff removal and the exit gap of the text below it; a sequence of even tori with
`swapDefect4D ≤ C_q * (1 - Z[z₁, 1] / Z)` and `C_q * (1 - Z[z₁, z₂] / Z) ≤ 1 / 80`; or an
element of the structure of `APTD4a`.  No statement of this file derives one of the three.

## Origin

A text of the working directory of 2026-11-26, the eighth of a chain of seventeen texts; the
seventh text is among its imports, and no text of the chain has it among its imports.  Folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`AdjointRPAndPfaffianTwistDeletion4D.lean`.  As found it did not compile (52 errors on the
repaired texts below it).  The repairs of 2026-12-14 (the scripts `chain_generic.cjs` to
`chain_generic10.cjs`, `chain_frob.cjs`, `chain8_fix1.cjs` to `chain8_fix5.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): in proof bodies: the facts of
the cutoff factor in the form the sixth text states them, the split of the partition function
as a calc with its two integrable functions, the boundary and half-link facts of a plaquette
stated at its site, the reflected field on a reflected spatial link through the value of the
link permutation, the reflected time coordinate inside conditions by `simp only`, the
commutation of two time twists on a plaquette as a stated equation, a transported residue
that is zero exactly when the residue is (a new private lemma), the image of a plane under
the swap of the axes as a stated equation of pairs, the value of the two-plane twist at a
plaquette from its reduced form, the sixteen cases of two axes and the four entries of a
2 × 2 matrix by substitution (as found by `fin_cases`, which leaves the indices unreduced),
false conditions by their first clause (as found by `decide` on a statement with a free
variable, and by `omega`), the product over a slice split as a stated equation, the trace of
a conjugate, two scalar matrices by `smul_comm`, a witness taken out of its `Nonempty` by a
doubled pattern, and the repairs that recur.  A variable named by the reserved letter of the
lambda is named `lam`.  Statements: the private `plane23HalfWeight` and
`twRatio_mul_of_disjoint` take `[∀ μ, NeZero (N μ)]` (as found the sums over the plaquettes
had no finite type); the holonomy of the twist eater is a private theorem of its own,
`twistEaterSlabConfig4D_holonomy_one_aptd` (as found a local statement over `Type*` inside the
proof of `APTD3a`, which gives the theorem a second universe); every other statement is as
found.  In the header the summary names the setting of the fourth route by its lattice.
-/

set_option autoImplicit false

namespace Aperanton.AdjointRPAndPfaffianTwistDeletion4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SiteReflectionSchwarz4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

open scoped Matrix.Norms.Frobenius

noncomputable section

/-! ## Section 1 (`APTD1`): Negative-`β_A` Positive-Definiteness Foil and General Coercive Class
    Single-Plaquette Site-RP Large-Field / Cutoff / Dobrushin Laws -/

section APTD1

/-- **`APTD1a` (`su2_negAdjoint_fails_posDef_foil`):**
    On `SU2Group`, for every strictly negative adjoint coupling `β_A < 0`, the single-plaquette
    adjoint Boltzmann factor `f(u) = exp(β_A * (|Tr(u)|² - 1))` attains `exp(3 * β_A)` at `1`
    and `exp(-β_A) > exp(3 * β_A)` at `su2DiagI = diag(i, -i)`, violating the necessary
    positive-definiteness condition `∀ u, |f u| ≤ f 1` for 1-step Link-Plane RP (`T ≥ 0`).
    (Contrast with `menottiOnofriLogPlaq` / `haarHeatConv`, which satisfies `haarHeatConv_le_at_one`
    and unconditional Link-RP + Site-RP.) -/
theorem su2_negAdjoint_fails_posDef_foil {β_A : ℝ} (hβA : β_A < 0) :
    let f : SU2Group → ℝ := fun u ↦
      Real.exp (β_A * (Complex.normSq (Matrix.trace (su2FundRep.ρ u)) - 1))
    f 1 = Real.exp (3 * β_A) ∧
    f Aperanton.LatticeGaugeModel4D.su2DiagI = Real.exp (-β_A) ∧
    f 1 < f Aperanton.LatticeGaugeModel4D.su2DiagI ∧
    ¬ (∀ u : SU2Group, |f u| ≤ f 1) := by
  intro f
  have htr1 : Matrix.trace (su2FundRep.ρ (1 : SU2Group)) = (2 : ℂ) := by
    rw [su2FundRep.ρ_one, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htrI : Matrix.trace (su2FundRep.ρ Aperanton.LatticeGaugeModel4D.su2DiagI) = 0 := by
    change Matrix.trace !![Complex.I, (0 : ℂ); 0, -Complex.I] = 0
    simp [Matrix.trace, Fin.sum_univ_two]
  have hf1 : f 1 = Real.exp (3 * β_A) := by
    dsimp [f]; rw [htr1]
    have hns : Complex.normSq (2 : ℂ) = 4 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
    rw [hns]; congr 1; ring
  have hfI : f Aperanton.LatticeGaugeModel4D.su2DiagI = Real.exp (-β_A) := by
    dsimp [f]; rw [htrI, map_zero]; congr 1; ring
  have hlt : f 1 < f Aperanton.LatticeGaugeModel4D.su2DiagI := by
    rw [hf1, hfI]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨hf1, hfI, hlt, fun hall ↦ ?_⟩
  have hI := hall Aperanton.LatticeGaugeModel4D.su2DiagI
  have hpos : 0 < f Aperanton.LatticeGaugeModel4D.su2DiagI := by dsimp [f]; exact Real.exp_pos _
  rw [abs_of_pos hpos] at hI
  linarith

/-- **`APTD1b` (`coerciveClassPlaq_largeField_evenBox`):**
    Unconditional 4D Site-RP chessboard large-field Peierls suppression for **every**
    `FaithfulGaugeCarrier G d` and **every** continuous symmetric class function `s : G → ℝ`
    satisfying two-sided quadratic coercivity against `F.wilsonPlaq`:
    `c_lo * (d - F.wilsonPlaq g) ≤ s 1 - s g ≤ c_hi * (d - F.wilsonPlaq g)` (`0 < c_lo, 0 < c_hi`).
    Uses only 4D Site-Plane RP (`ymExpect4D_exp_plaquette_deficit_le_evenBox`, ZERO link-RP
    needed), hence applies simultaneously to pure Wilson (`c_lo = c_hi = 1`), Menotti–Onofri
    heat-kernel actions, and negative-`β_A` smoothed actions (`-β_F / (2 d) < β_A ≤ 0`). -/
theorem coerciveClassPlaq_largeField_evenBox
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {c_lo c_hi : ℝ} (hcl : 0 < c_lo) (hch : 0 < c_hi)
    (hlo : ∀ g : G, c_lo * ((d : ℝ) - F.wilsonPlaq g) ≤ s 1 - s g)
    (hhi : ∀ g : G, s 1 - s g ≤ c_hi * ((d : ℝ) - F.wilsonPlaq g)) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G s β N
            {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(c_lo * β * δ)) := by
  obtain ⟨C_ball, hC_pos, hball⟩ := faithful_ball_mass_ge F
  set k_dim : ℕ := Module.finrank ℝ F.lieAlg
  refine ⟨C_ball⁻¹ ^ 16 * Real.exp (384 * c_hi), by positivity,
    fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / Real.sqrt β
  have hr0 : 0 < r := div_pos zero_lt_one hsqrt
  have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr hsqrt1
  have hr2 : r ^ 2 = 1 / β := by
    dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hmax : ∀ g : G, s g ≤ s 1 := fun g ↦ by
    have hnn : 0 ≤ (d : ℝ) - F.wilsonPlaq g := by
      have habs := abs_charPlaq_le_dim G F.rep g
      have hle : F.wilsonPlaq g ≤ (d : ℝ) := (le_abs_self _).trans habs
      linarith
    have h1 := hlo g
    have h2 : 0 ≤ c_lo * ((d : ℝ) - F.wilsonPlaq g) := mul_nonneg hcl.le hnn
    linarith
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} := by
    change (d : ℝ) - charPlaq G F.rep 1 < r ^ 2
    rw [charPlaq_one_dim, sub_self]
    exact sq_pos_of_pos hr0
  have hm : ∀ a ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2},
      ∀ b ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2},
      ∀ c ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2},
      ∀ e ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2},
      s 1 - 16 * c_hi * r ^ 2 ≤ s (a * b * c⁻¹ * e⁻¹) := fun a ha b hb c hc e he ↦ by
    have hfl := carrier_plaquette_floor F.rep ha hb hc he
    have hup := hhi (a * b * c⁻¹ * e⁻¹)
    have hdef : (d : ℝ) - F.wilsonPlaq (a * b * c⁻¹ * e⁻¹) ≤ 16 * r ^ 2 := by
      change (d : ℝ) - charPlaq G F.rep (a * b * c⁻¹ * e⁻¹) ≤ 16 * r ^ 2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdef hch.le
    linarith
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN hs hs_conj hs_inv hmax
    hW h1W (m := s 1 - 16 * c_hi * r ^ 2) hm hβ0.le le_rfl p
  have hexp384 : 24 * β * (s 1 - (s 1 - 16 * c_hi * r ^ 2)) = 384 * c_hi := by
    have h1 : 24 * β * (s 1 - (s 1 - 16 * c_hi * r ^ 2)) = (384 * c_hi) * (β * r ^ 2) := by ring
    rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp384] at hPC
  have hv := hball r hr0 hr1
  have hv0 : 0 < C_ball * r ^ k_dim := mul_pos hC_pos (pow_pos hr0 _)
  have hinv : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ≤
      (C_ball * r ^ k_dim)⁻¹ := inv_anti₀ hv0 hv
  have hpow16 : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
      ((C_ball * r ^ k_dim)⁻¹) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hr_pow : ((r ^ k_dim)⁻¹) ^ 16 = β ^ (8 * k_dim) := by
    have hk16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
    rw [← inv_pow, ← pow_mul, hk16, pow_mul, inv_pow, hr2, one_div, inv_inv]
  have halg : ((C_ball * r ^ k_dim)⁻¹) ^ 16 * Real.exp (384 * c_hi) =
      (C_ball⁻¹ ^ 16 * Real.exp (384 * c_hi)) * β ^ (8 * k_dim) := by
    rw [mul_inv, mul_pow, hr_pow]
    ring
  have hmom : ymExpect4D G s β N
      (fun U ↦ Real.exp (β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      (C_ball⁻¹ ^ 16 * Real.exp (384 * c_hi)) * β ^ (8 * k_dim) :=
    hPC.trans ((mul_le_mul_of_nonneg_right hpow16 (Real.exp_pos _).le).trans_eq halg)
  have hch_s := wilsonProb4D_deficit_le_of_expMoment hs β p (θ := β) (δ := c_lo * δ)
    (K := (C_ball⁻¹ ^ 16 * Real.exp (384 * c_hi)) * β ^ (8 * k_dim)) hβ0.le hmom
  have hsub : {U : Link4D N → G | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ⊆
      {U : Link4D N → G | c_lo * δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := fun U hU ↦
    (mul_le_mul_of_nonneg_left hU hcl.le).trans (hlo (plaquetteHolonomy4D U p))
  have hprob_mono : wilsonProb4D G s β N
        {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
      wilsonProb4D G s β N {U | c_lo * δ ≤ s 1 - s (plaquetteHolonomy4D U p)} := by
    unfold wilsonProb4D
    have hZ := wilsonPartition4D_pos G hs β N
    have hE1 : MeasurableSet
        {U : Link4D N → G | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} :=
      (isClosed_le continuous_const
        (continuous_const.sub (F.continuous_wilsonPlaq.comp
          (continuous_plaquetteHolonomy4D G p)))).measurableSet
    have hE2 : MeasurableSet
        {U : Link4D N → G | c_lo * δ ≤ s 1 - s (plaquetteHolonomy4D U p)} :=
      (isClosed_le continuous_const
        (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
    have hw_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)
    refine div_le_div_of_nonneg_right ?_ hZ.le
    exact MeasureTheory.integral_mono (hw_int.indicator hE1) (hw_int.indicator hE2) fun U ↦
      Set.indicator_le_indicator_of_subset hsub (fun _ ↦ (Real.exp_pos _).le) U
  have hexp_eq : -(β * (c_lo * δ)) = -(c_lo * β * δ) := by ring
  rw [hexp_eq] at hch_s
  exact hprob_mono.trans (hch_s.trans (le_of_eq (mul_comm _ _)))

/-- **`APTD1c` (`coerciveClassPlaq_initialCutoff_l1_le`):**
    Unconditional `k = 0` initial small-field cutoff `L¹` bound for any coercive symmetric
    single-plaquette action `wilsonBoltzmann4D s β` against
    `coarseSmallFieldCutoff F.wilsonPlaq δ_0` on every four-even torus `N μ = 2 * n μ`,
    plus the self-consistent `ε_0 / (1 - ε_0)` ratio. -/
theorem coerciveClassPlaq_initialCutoff_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {c_lo c_hi : ℝ} (hcl : 0 < c_lo) (hch : 0 < c_hi)
    (hlo : ∀ g : G, c_lo * ((d : ℝ) - F.wilsonPlaq g) ≤ s 1 - s g)
    (hhi : ∀ g : G, s 1 - s g ≤ c_hi * ((d : ℝ) - F.wilsonPlaq g)) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β δ_0 : ℝ}, 1 ≤ β → 0 < δ_0 →
        let ε_0 : ℝ := 6 * (Fintype.card (Site4D N) : ℝ) * C_rate *
          β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(c_lo * β * δ_0))
        (∫ U : Link4D N → G,
          (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) *
            wilsonBoltzmann4D s β U ∂(linkHaar4D G N) ≤
          ε_0 * wilsonPartition4D G s β N) ∧
        (ε_0 < 1 →
          ∫ U : Link4D N → G,
            (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) *
              wilsonBoltzmann4D s β U ∂(linkHaar4D G N) ≤
            (ε_0 / (1 - ε_0)) *
              ∫ U : Link4D N → G,
                coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U *
                  wilsonBoltzmann4D s β U ∂(linkHaar4D G N)) := by
  obtain ⟨C_rate, hC_pos, hplaq_lf⟩ :=
    coerciveClassPlaq_largeField_evenBox G F hs hs_conj hs_inv hcl hch hlo hhi
  refine ⟨C_rate, hC_pos, fun {N} _ n hN {β δ_0} hβ hδ0 ↦ ?_⟩
  intro ε_0
  have hsF := F.continuous_wilsonPlaq
  have hsF_conj : ∀ h u : G, F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := fun h u ↦ by
    unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
      inv_mul_cancel, F.rep.ρ_one, one_mul]
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  obtain ⟨hχ_cont, _, _, _, _, hχ_union, hfac_props⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := N) hsF hsF_conj hδ0
  let wB : (Link4D N → G) → ℝ := wilsonBoltzmann4D s β
  have hwB_cont : Continuous wB := continuous_wilsonBoltzmann4D G hs β
  have hwB_int : Integrable wB (linkHaar4D G N) := integrable_continuous_linkHaar4D G hwB_cont
  have hwB_nn : ∀ U, 0 ≤ wB U := fun U ↦ (Real.exp_pos _).le
  let E_p : Plaquette4D N → Set (Link4D N → G) :=
    fun p ↦ {U | δ_0 ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hEp_meas : ∀ p : Plaquette4D N, MeasurableSet (E_p p) := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hsF.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hpt : ∀ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U ≤
        ∑ p : Plaquette4D N, (E_p p).indicator wB U := fun U ↦ by
    calc (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
        ≤ (∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_0 p U)) * wB U :=
          mul_le_mul_of_nonneg_right (hχ_union U) (hwB_nn U)
      _ = ∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_0 p U) * wB U :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ p : Plaquette4D N, (E_p p).indicator wB U := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hU : U ∈ E_p p
          · rw [Set.indicator_of_mem hU]
            exact mul_le_of_le_one_left (hwB_nn U) (hfac_props U p).2.1
          · rw [Set.indicator_of_notMem hU]
            have hlt : (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) < δ_0 := lt_of_not_ge hU
            have h1 : 1 - coarsePlaqCutoffFactor F.wilsonPlaq δ_0 p U = 0 :=
              (hfac_props U p).2.2 (by rw [hs1]; exact hlt.le)
            rw [h1, zero_mul]
  have hsum_int : Integrable (fun U ↦ ∑ p : Plaquette4D N, (E_p p).indicator wB U)
      (linkHaar4D G N) :=
    integrable_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)
  have hZ_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hterm : ∀ p : Plaquette4D N,
      ∫ U : Link4D N → G, (E_p p).indicator wB U ∂(linkHaar4D G N) ≤
        C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(c_lo * β * δ_0)) *
          wilsonPartition4D G s β N := fun p ↦ by
    have hp := hplaq_lf n hN hβ p δ_0
    unfold wilsonProb4D at hp
    exact (div_le_iff₀ hZ_pos).mp hp
  have hcard_plaq : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
    have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    change (Fintype.card (Site4D N × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) : ℝ) = _
    rw [Fintype.card_prod, h6]; push_cast; ring
  have hbound : ∫ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U ∂(linkHaar4D G N) ≤
      ε_0 * wilsonPartition4D G s β N := by
    calc ∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
            ∂(linkHaar4D G N)
        ≤ ∫ U, (∑ p : Plaquette4D N, (E_p p).indicator wB U) ∂(linkHaar4D G N) :=
          MeasureTheory.integral_mono
            (integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hwB_cont))
            hsum_int hpt
      _ = ∑ p : Plaquette4D N, ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G N) :=
          integral_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)
      _ ≤ ∑ _p : Plaquette4D N,
            C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(c_lo * β * δ_0)) *
              wilsonPartition4D G s β N :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = (Fintype.card (Plaquette4D N) : ℝ) *
            (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(c_lo * β * δ_0)) *
              wilsonPartition4D G s β N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ε_0 * wilsonPartition4D G s β N := by rw [hcard_plaq]; dsimp [ε_0]; ring
  refine ⟨hbound, fun hε_lt1 ↦ ?_⟩
  have hsplit : wilsonPartition4D G s β N =
      (∫ U, coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U ∂(linkHaar4D G N)) +
      (∫ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U
        ∂(linkHaar4D G N)) := by
    have hi1 : Integrable
        (fun U ↦ coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U) (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G (hχ_cont.mul hwB_cont)
    have hi2 : Integrable
        (fun U ↦ (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U)
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hwB_cont)
    calc wilsonPartition4D G s β N
        = ∫ U, (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U * wB U +
            (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_0 U) * wB U)
            ∂(linkHaar4D G N) := by
          unfold wilsonPartition4D
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
          dsimp only [wB]; ring
      _ = _ := MeasureTheory.integral_add hi1 hi2
  rw [hsplit] at hbound
  have h1m : 0 < 1 - ε_0 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  nlinarith

/-- **`APTD1d` (`coerciveClassPlaq_dobrushin_coldBase`):**
    For every compact group `G`, every continuous plaquette function `s : G → ℝ` bounded by `b > 0`
    (`∀ g, |s g| ≤ b`, covering pure Wilson, Menotti–Onofri heat-kernel, and negative-`β_A`
    smoothed actions without requiring link-RP), every coupling `0 ≤ β ≤ 1 / (24 * b)` satisfies
    `swapDefect4D G s β 429 ≤ 1 / 80`. -/
theorem coerciveClassPlaq_dobrushin_coldBase
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb_pos : 0 < b) (hb : ∀ g : G, |s g| ≤ b)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_hi : β ≤ 1 / (24 * b)) :
    swapDefect4D G s β 429 ≤ 1 / 80 := by
  have hbβ : b * β ≤ 1 / 24 := by
    have hmul := mul_le_mul_of_nonneg_left hβ_hi hb_pos.le
    have hsimp : b * (1 / (24 * b)) = 1 / 24 := by field_simp [hb_pos.ne']
    rwa [hsimp] at hmul
  have h1 : swapDefect4D G s β 429 ≤ oneLinkBound (b * β) 214 :=
    swapDefect4D_le_oneLink hs hb hβ0 (k := 214) (by norm_num) (by linarith)
  have hm := oneLinkBound_mono (r := b * β) (r' := 1 / 24)
    (by positivity) hbβ (by norm_num) 214
  exact h1.trans (hm.trans oneLinkBound_le_at_24)

end APTD1

/-! ## Section 2 (`APTD2`): 64-Sector Mod-2 Pfaffian `q(n)` and Pure Site-RP Two-Plane Deletion -/

section APTD2

/-- The 64-sector mod-2 topological Pfaffian `q(n) = n₀ n₅ + n₁ n₄ + n₂ n₃` on `Fin 6 → ZMod 2`
    (indexing the six 2-planes `0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`, so
    `(0,5)`, `(1,4)`, `(2,3)` are the three complementary orthogonal pairs in 4D). -/
def sectorPfaffian4D (n : Fin 6 → ZMod 2) : ZMod 2 :=
  n 0 * n 5 + n 1 * n 4 + n 2 * n 3

/-- **`APTD2a` (`card_pfaffian_zero_and_one_eq`):**
    Exact 64-sector split (`§57.6(2)–(4)`): among the `64` mod-2 2-form sectors on `T⁴`, exactly
    `36` have integer topological charge (`q(n) = 0`) and exactly `28` have half-integer
    fractional-instanton charge (`q(n) = 1`). -/
theorem card_pfaffian_zero_and_one_eq :
    (Finset.univ.filter (fun n : Fin 6 → ZMod 2 ↦ sectorPfaffian4D n = 0)).card = 36 ∧
    (Finset.univ.filter (fun n : Fin 6 → ZMod 2 ↦ sectorPfaffian4D n = 1)).card = 28 ∧
    Fintype.card (Fin 6 → ZMod 2) = 64 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Auxiliary spatial `(2, 3)`-plane single-sheet `'t Hooft` twist cocycle placing `z₂` on
    plaquettes `(x, (2, 3))` with `x 2 = 0` and `x 3 = 0`. -/
private def plane23Twist {N : Fin 4 → ℕ} {G : Type*} [One G] (z₂ : G) (p : Plaquette4D N) : G :=
  if p.2.1.1 = 2 ∧ p.2.1.2 = 3 ∧ p.1 2 = 0 ∧ p.1 3 = 0 then z₂ else 1

/-- Orthogonal two-plane `'t Hooft` twist cocycle on `Plaquette4D N` placing `z₁` on the `(0, 1)`
    sheet `(x₀ = 0, x₁ = 0)` and `z₂` on the complementary `(2, 3)` sheet `(x₂ = 0, x₃ = 0)`
    (`q = 1` fractional-instanton sector when `z₁ = z₂ = su2NegOne`). -/
def twoPlaneTwist4D {N : Fin 4 → ℕ} {G : Type*} [Group G] (z₁ z₂ : G) (p : Plaquette4D N) : G :=
  timeTwist 0 (Pi.mulSingle 1 z₁) p * plane23Twist z₂ p

private lemma twoPlaneTwist4D_one_right {N : Fin 4 → ℕ} {G : Type*} [Group G] (z₁ : G) :
    twoPlaneTwist4D (N := N) z₁ 1 = timeTwist 0 (Pi.mulSingle 1 z₁) := by
  funext p
  unfold twoPlaneTwist4D plane23Twist
  split_ifs <;> simp

private lemma twoPlaneTwist4D_one_left {N : Fin 4 → ℕ} {G : Type*} [Group G] (z₂ : G) :
    twoPlaneTwist4D (N := N) 1 z₂ = plane23Twist z₂ := by
  funext p
  unfold twoPlaneTwist4D timeTwist
  split_ifs with h
  · have h1 : (Pi.mulSingle (M := fun _ : Fin 4 ↦ G) 1 (1 : G)) p.2.1.2 = 1 := by
      by_cases hb : p.2.1.2 = 1
      · rw [hb, Pi.mulSingle_eq_same]
      · exact Pi.mulSingle_eq_of_ne hb _
    rw [h1, one_mul]
  · rw [one_mul]

/-- Positive-half square-root factorization of the `(2, 3)`-plane twist ratio along axis `0`. -/
private noncomputable def plane23HalfWeight {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (n : ℕ) (z₂ : G) (U : Link4D N → G) : ℝ :=
  Real.exp (β * ∑ p : Plaquette4D N,
    if p.2.1.1 = 2 ∧ p.2.1.2 = 3 ∧ p.1 2 = 0 ∧ p.1 3 = 0 then
      if (p.1 0).val = 0 ∨ (p.1 0).val = n then
        (1 / 2 : ℝ) * (s (z₂ * plaquetteHolonomy4D U p) - s (plaquetteHolonomy4D U p))
      else if (p.1 0).val < n then
        s (z₂ * plaquetteHolonomy4D U p) - s (plaquetteHolonomy4D U p)
      else 0
    else 0)

private lemma continuous_plane23HalfWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (n : ℕ) (z₂ : G) :
    Continuous (plane23HalfWeight (N := N) s β n z₂ : (Link4D N → G) → ℝ) := by
  unfold plane23HalfWeight
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_))
  split_ifs
  · exact continuous_const.mul ((hs.comp (continuous_const.mul
      (continuous_plaquetteHolonomy4D G p))).sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
  · exact (hs.comp (continuous_const.mul
      (continuous_plaquetteHolonomy4D G p))).sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  · exact continuous_const
  · exact continuous_const

private lemma plane23HalfWeight_supp {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (n : ℕ) (z₂ : G) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    plane23HalfWeight s β n z₂ U = plane23HalfWeight s β n z₂ V := by
  unfold plane23HalfWeight
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  split_ifs with h23 hbdy hlt
  · obtain ⟨rfl, rfl, _, _⟩ := h23
    have hle : (x 0).val ≤ n := by
      have hb : (x 0).val = 0 ∨ (x 0).val = n := hbdy
      rcases hb with h0 | hn
      · rw [h0]; exact Nat.zero_le n
      · exact hn.le
    have hnot : ∀ (y : Site4D N) (μ : Fin 4), y 0 = x 0 → μ ≠ 0 → ¬ isNegHalfLink n (y, μ) :=
      fun y μ hy hμ hneg ↦ by
        unfold isNegHalfLink at hneg
        rw [ite_eq_right hμ] at hneg
        have hneg' : n < (y 0).val := hneg
        rw [hy] at hneg'
        exact absurd hneg' (not_lt.mpr hle)
    have h1 := h (x, 2) (hnot x 2 rfl (by decide))
    have h2 := h (shiftSite4D x 2, 3) (hnot _ 3 (by simp [shiftSite4D]) (by decide))
    have h3 := h (shiftSite4D x 3, 2) (hnot _ 2 (by simp [shiftSite4D]) (by decide))
    have h4 := h (x, 3) (hnot x 3 rfl (by decide))
    have hhol : plaquetteHolonomy4D U (x, ⟨(2, 3), hab⟩) =
        plaquetteHolonomy4D V (x, ⟨(2, 3), hab⟩) := by
      simp only [plaquetteHolonomy4D, h1, h2, h3, h4]
    rw [hhol]
  · obtain ⟨rfl, rfl, _, _⟩ := h23
    have hlt' : (x 0).val < n := hlt
    have hnot : ∀ (y : Site4D N) (μ : Fin 4), y 0 = x 0 → μ ≠ 0 → ¬ isNegHalfLink n (y, μ) :=
      fun y μ hy hμ hneg ↦ by
        unfold isNegHalfLink at hneg
        rw [ite_eq_right hμ] at hneg
        have hneg' : n < (y 0).val := hneg
        rw [hy] at hneg'
        exact absurd hneg' (not_lt.mpr hlt'.le)
    have h1 := h (x, 2) (hnot x 2 rfl (by decide))
    have h2 := h (shiftSite4D x 2, 3) (hnot _ 3 (by simp [shiftSite4D]) (by decide))
    have h3 := h (shiftSite4D x 3, 2) (hnot _ 2 (by simp [shiftSite4D]) (by decide))
    have h4 := h (x, 3) (hnot x 3 rfl (by decide))
    have hhol : plaquetteHolonomy4D U (x, ⟨(2, 3), hab⟩) =
        plaquetteHolonomy4D V (x, ⟨(2, 3), hab⟩) := by
      simp only [plaquetteHolonomy4D, h1, h2, h3, h4]
    rw [hhol]
  · rfl
  · rfl

private lemma zmod_neg_val_eq_btzc {M n : ℕ} [NeZero M] (hM : M = 2 * n)
    {t : ZMod M} (ht : 0 < t.val) : (-t).val = 2 * n - t.val := by
  have hlt : t.val < 2 * n := hM ▸ ZMod.val_lt t
  set m : ℕ := 2 * n - t.val
  have hm_lt : m < M := by omega
  have hsum_nat : t.val + m = M := by omega
  have hsum_z : (t.val : ZMod M) + (m : ZMod M) = 0 := by
    have hc : ((t.val + m : ℕ) : ZMod M) = (M : ZMod M) := congrArg Nat.cast hsum_nat
    simpa using hc
  rw [ZMod.natCast_zmod_val] at hsum_z
  have heq : -t = (m : ZMod M) := by
    calc -t = -t + (t + (m : ZMod M)) := by rw [hsum_z, add_zero]
      _ = (m : ZMod M) := by ring
  rw [heq, ZMod.val_natCast_of_lt hm_lt]

private lemma plaquetteHolonomy4D_refl_space23 {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (hab : (2 : Fin 4) < 3) :
    plaquetteHolonomy4D (reflLinkConfig0 U) (reflSite0 x, ⟨(2, 3), hab⟩) =
      plaquetteHolonomy4D U (x, ⟨(2, 3), hab⟩) := by
  have hsh : ∀ (μ : Fin 4), μ ≠ 0 → reflSite0 (shiftSite4D x μ) = shiftSite4D (reflSite0 x) μ :=
    fun μ hμ ↦ by
      ext ν
      by_cases hν0 : ν = 0
      · subst hν0; simp [reflSite0, shiftSite4D, Ne.symm hμ]
      · by_cases hνμ : ν = μ
        · subst hνμ; simp [reflSite0, shiftSite4D, hν0]
        · simp [reflSite0, shiftSite4D, hν0, hνμ]
  have hr : ∀ (y : Site4D N) (μ : Fin 4), μ ≠ 0 →
      reflLinkConfig0 U (reflSite0 y, μ) = U (y, μ) := fun y μ hμ ↦ by
    have hperm : reflLinkPerm0 (reflSite0 y, μ) = (y, μ) := by
      have h1 : reflLinkPerm0 (reflSite0 y, μ) =
          (if μ = 0 then (Function.update (reflSite0 y) 0 (-(reflSite0 y) 0 - 1), 0)
            else (reflSite0 (reflSite0 y), μ)) := rfl
      rw [h1, ite_eq_right hμ, reflSite0_involutive]
    unfold reflLinkConfig0
    rw [ite_eq_right hμ, hperm]
  simp only [plaquetteHolonomy4D]
  rw [← hsh 2 (by decide), ← hsh 3 (by decide),
    hr x 2 (by decide), hr (shiftSite4D x 2) 3 (by decide),
    hr (shiftSite4D x 3) 2 (by decide), hr x 3 (by decide)]

private lemma plane23HalfWeight_mul_refl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    {n : ℕ} (hN0 : N 0 = 2 * n) (s : G → ℝ) (β : ℝ) (z₂ : G) (U : Link4D N → G) :
    plane23HalfWeight s β n z₂ (reflLinkConfig0 U) * plane23HalfWeight s β n z₂ U =
      twRatio s β (plane23Twist z₂) U := by
  unfold plane23HalfWeight twRatio
  rw [← Real.exp_add, ← mul_add]
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) ?_)
  let ePlaq0 : Plaquette4D N ≃ Plaquette4D N :=
    ⟨fun p ↦ (reflSite0 p.1, p.2), fun p ↦ (reflSite0 p.1, p.2),
      fun ⟨x, q⟩ ↦ Prod.ext (reflSite0_involutive x) rfl,
      fun ⟨x, q⟩ ↦ Prod.ext (reflSite0_involutive x) rfl⟩
  rw [← Equiv.sum_comp ePlaq0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hr2 : reflSite0 x 2 = x 2 := by simp [reflSite0]
  have hr3 : reflSite0 x 3 = x 3 := by simp [reflSite0]
  by_cases h23 : a = 2 ∧ b = 3 ∧ x 2 = 0 ∧ x 3 = 0
  · obtain ⟨rfl, rfl, hx2, hx3⟩ := h23
    have hcond_r : (2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ reflSite0 x 2 = 0 ∧ reflSite0 x 3 = 0 :=
      ⟨rfl, rfl, by rw [hr2, hx2], by rw [hr3, hx3]⟩
    have hcond_p : (2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0 := ⟨rfl, rfl, hx2, hx3⟩
    have hhol := plaquetteHolonomy4D_refl_space23 U x hab
    have hr0 : (reflSite0 x) 0 = -(x 0) := by simp [reflSite0]
    have hx_lt : (x 0).val < 2 * n := hN0 ▸ ZMod.val_lt (x 0)
    have hpt_tw : plane23Twist z₂ (x, ⟨(2, 3), hab⟩) = z₂ := by
      unfold plane23Twist; exact ite_eq_left hcond_p
    dsimp only [ePlaq0, Equiv.coe_fn_mk]
    rw [hpt_tw, ite_eq_left hcond_r, ite_eq_left hcond_p, hhol]
    simp only [hr0]
    by_cases h0 : (x 0).val = 0
    · have hx0 : x 0 = 0 := by apply ZMod.val_injective; simpa using h0
      have hneg0 : (-(x 0)).val = 0 := by rw [hx0, neg_zero, ZMod.val_zero]
      rw [ite_eq_left (Or.inl hneg0), ite_eq_left (Or.inl h0)]
      ring
    · have hpos : 0 < (x 0).val := Nat.pos_of_ne_zero h0
      have hnv : (-(x 0)).val = 2 * n - (x 0).val := zmod_neg_val_eq_btzc hN0 hpos
      by_cases hxn : (x 0).val = n
      · have hnv_n : (-(x 0)).val = n := by omega
        rw [ite_eq_left (Or.inr hnv_n), ite_eq_left (Or.inr hxn)]
        ring
      · by_cases hlt : (x 0).val < n
        · have hnot_b1 : ¬ ((x 0).val = 0 ∨ (x 0).val = n) := by omega
          have hnot_b2 : ¬ ((-(x 0)).val = 0 ∨ (-(x 0)).val = n) := by omega
          have hnot_lt2 : ¬ (-(x 0)).val < n := by omega
          rw [ite_eq_right hnot_b2, ite_eq_right hnot_lt2,
            ite_eq_right hnot_b1, ite_eq_left hlt, zero_add]
        · have hgt : n < (x 0).val := by omega
          have hnot_b1 : ¬ ((x 0).val = 0 ∨ (x 0).val = n) := by omega
          have hnot_b2 : ¬ ((-(x 0)).val = 0 ∨ (-(x 0)).val = n) := by omega
          have hlt2 : (-(x 0)).val < n := by omega
          rw [ite_eq_right hnot_b2, ite_eq_left hlt2,
            ite_eq_right hnot_b1, ite_eq_right hlt, add_zero]
  · have hnot_r : ¬ (a = 2 ∧ b = 3 ∧ reflSite0 x 2 = 0 ∧ reflSite0 x 3 = 0) := by
      rw [hr2, hr3]; exact h23
    have hpt_tw : plane23Twist z₂ (x, ⟨(a, b), hab⟩) = 1 := by
      unfold plane23Twist; exact ite_eq_right h23
    dsimp only [ePlaq0, Equiv.coe_fn_mk]
    rw [hpt_tw, one_mul, sub_self, ite_eq_right hnot_r, ite_eq_right h23, add_zero]

private lemma twRatio_mul_of_disjoint {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (ζ₁ ζ₂ : Plaquette4D N → G)
    (hdisj : ∀ p : Plaquette4D N, ζ₁ p = 1 ∨ ζ₂ p = 1) (U : Link4D N → G) :
    twRatio s β ζ₁ U * twRatio s β ζ₂ U = twRatio s β (fun p ↦ ζ₁ p * ζ₂ p) U := by
  unfold twRatio
  rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  dsimp only
  rcases hdisj p with h1 | h2
  · rw [h1, one_mul, one_mul, sub_self, zero_add]
  · rw [h2, mul_one, one_mul, sub_self, add_zero]

/-- Pure Site-Plane RP single-axis deletion: keeping `z₂` fixed on `(2, 3)`, deleting `z₁` on
    `(0, 1)` cannot decrease the partition function (`N 0 = 2 * n₀`, `0 < n₀`). -/
private theorem twPartition_twoPlane_le_drop_first
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n₀ : ℕ} (hN0 : N 0 = 2 * n₀) (hn₀ : 0 < n₀)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G) :
    twPartition G s β N (twoPlaneTwist4D z₁ z₂) ≤
      twPartition G s β N (twoPlaneTwist4D 1 z₂) := by
  let w₁ : Fin 4 → G := Pi.mulSingle 1 z₁
  have hw₁ : ∀ ν : Fin 4, w₁ ν ∈ Subgroup.center G := fun ν ↦ by
    dsimp [w₁]
    by_cases hν : ν = 1
    · rw [hν, Pi.mulSingle_eq_same]; exact hz₁
    · rw [Pi.mulSingle_eq_of_ne hν]; exact one_mem _
  let F₀ : (Link4D N → G) → ℝ := plane23HalfWeight s β n₀ z₂
  let F₁ : (Link4D N → G) → ℝ := fun U ↦ F₀ U * twRatio s β (timeTwist 0 w₁) U
  let H : (Link4D N → G) → ℝ := fun U ↦ F₀ U - F₁ U
  have hF₀_c : Continuous F₀ := continuous_plane23HalfWeight G hs β n₀ z₂
  have hF₁_c : Continuous F₁ := hF₀_c.mul (continuous_twRatio G hs β _)
  have hH_c : Continuous H := hF₀_c.sub hF₁_c
  have hH_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n₀ e → U e = V e) → H U = H V := fun U V h ↦ by
    dsimp [H, F₁, F₀]
    rw [plane23HalfWeight_supp s β n₀ z₂ U V h,
      twRatio_timeTwist_supp hN0 hn₀ s β w₁ U V h]
  have hrp := ymExpect4D_site_reflection_positive G hN0 hn₀ hs hs_conj hs_inv β hH_c hH_supp
  have hZ_pos : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hdisj0 : ∀ (t : ZMod (N 0)) (z : Fin 4 → G) (p : Plaquette4D N),
      timeTwist t z p = 1 ∨ plane23Twist z₂ p = 1 := fun t z p ↦ by
    by_cases hp : p.2.1.1 = 0
    · right; unfold plane23Twist; exact ite_eq_right fun hc ↦ by omega
    · left; exact timeTwist_of_space t z hp
  have hne01 : (0 : ZMod (N 0)) ≠ -1 := by
    intro heq
    have h1 : (1 : ZMod (N 0)) = 0 := by
      have h2 : (0 : ZMod (N 0)) + 1 = -1 + 1 := congrArg (· + (1 : ZMod (N 0))) heq
      rw [zero_add, neg_add_cancel] at h2
      exact h2
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, hN0, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have h00_pt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (F₀ (reflLinkConfig0 U) * F₀ U) =
        twBoltzmann s β (twoPlaneTwist4D 1 z₂) U := fun U ↦ by
    dsimp [F₀]
    rw [plane23HalfWeight_mul_refl hN0 s β z₂ U, twoPlaneTwist4D_one_left,
      ← twBoltzmann_eq_mul_twRatio]
  have h01_pt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (F₀ (reflLinkConfig0 U) * F₁ U) =
        twBoltzmann s β (twoPlaneTwist4D z₁ z₂) U := fun U ↦ by
    dsimp [F₁, F₀]
    rw [← mul_assoc (F₀ (reflLinkConfig0 U)),
      plane23HalfWeight_mul_refl hN0 s β z₂ U, mul_comm (twRatio s β (plane23Twist z₂) U),
      twRatio_mul_of_disjoint s β _ _ (hdisj0 0 w₁) U]
    exact (twBoltzmann_eq_mul_twRatio s β (twoPlaneTwist4D z₁ z₂) U).symm
  have h11_pt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * (F₁ (reflLinkConfig0 U) * F₁ U) =
        twBoltzmann s β (fun p ↦ twoStepTwist w₁ w₁ p * plane23Twist z₂ p) U := fun U ↦ by
    have hrearr : F₁ (reflLinkConfig0 U) * F₁ U =
        (F₀ (reflLinkConfig0 U) * F₀ U) *
          (twRatio s β (timeTwist 0 w₁) (reflLinkConfig0 U) *
            twRatio s β (timeTwist 0 w₁) U) := by dsimp [F₁]; ring
    rw [hrearr, plane23HalfWeight_mul_refl hN0 s β z₂ U,
      twRatio_refl hs_conj hs_inv β hw₁ U]
    have hdisj_ts : ∀ p : Plaquette4D N,
        timeTwist (-1) w₁⁻¹ p = 1 ∨ timeTwist 0 w₁ p = 1 := fun p ↦ by
      by_cases hp : p.1 0 = 0
      · left; exact timeTwist_of_ne _ (by rw [hp]; exact hne01)
      · right; exact timeTwist_of_ne _ hp
    rw [twRatio_mul_of_disjoint s β _ _ hdisj_ts U]
    have hdisj_all : ∀ p : Plaquette4D N,
        plane23Twist z₂ p = 1 ∨ (timeTwist (-1) w₁⁻¹ p * timeTwist 0 w₁ p) = 1 := fun p ↦ by
      by_cases hp : p.2.1.1 = 0
      · left; unfold plane23Twist; exact ite_eq_right fun hc ↦ by omega
      · right; rw [timeTwist_of_space _ _ hp, timeTwist_of_space _ _ hp, mul_one]
    rw [twRatio_mul_of_disjoint s β _ _ hdisj_all U, ← twBoltzmann_eq_mul_twRatio]
    refine congrArg (fun ζ ↦ twBoltzmann s β ζ U) ?_
    funext p
    unfold twoStepTwist
    have hcomm : timeTwist 0 w₁ p * timeTwist (-1) w₁⁻¹ p =
        timeTwist (-1) w₁⁻¹ p * timeTwist 0 w₁ p := by
      rcases hdisj_ts p with ha | hb
      · rw [ha, one_mul, mul_one]
      · rw [hb, mul_one, one_mul]
    rw [hcomm]
    rcases hdisj_all p with h1 | h2
    · rw [h1, one_mul, mul_one]
    · rw [h2, mul_one, one_mul]
  have h11_cob : twPartition G s β N (fun p ↦ twoStepTwist w₁ w₁ p * plane23Twist z₂ p) =
      twPartition G s β N (twoPlaneTwist4D 1 z₂) := by
    rw [twPartition_coboundary G hs β N _ (sliceField w₁) (sliceField_mem_center hw₁)]
    refine congrArg (twPartition G s β N) ?_
    funext p
    rw [plaquetteHolonomy4D_sliceField w₁ hw₁ p, twoPlaneTwist4D_one_left]
    unfold twoStepTwist
    by_cases hp : p.2.1.1 = 0
    · have h23 : plane23Twist z₂ p = 1 := by
        unfold plane23Twist; exact ite_eq_right fun hc ↦ by omega
      rw [h23, mul_one, timeTwist_inv]
      by_cases ht : p.1 0 = 0
      · have hneg : timeTwist (-1) w₁ p = 1 := timeTwist_of_ne _ (by rw [ht]; exact hne01)
        rw [hneg]; group
      · have hzero : timeTwist 0 w₁ p = 1 := timeTwist_of_ne _ ht
        rw [hzero]; group
    · rw [timeTwist_of_space _ _ hp, timeTwist_of_space _ _ hp, timeTwist_of_space _ _ hp]
      group
  have hE00 : ymExpect4D G s β N (fun U ↦ F₀ (reflLinkConfig0 U) * F₀ U) =
      twPartition G s β N (twoPlaneTwist4D 1 z₂) / wilsonPartition4D G s β N := by
    unfold ymExpect4D twPartition
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h00_pt)
  have hE01 : ymExpect4D G s β N (fun U ↦ F₀ (reflLinkConfig0 U) * F₁ U) =
      twPartition G s β N (twoPlaneTwist4D z₁ z₂) / wilsonPartition4D G s β N := by
    unfold ymExpect4D twPartition
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h01_pt)
  have hE10 : ymExpect4D G s β N (fun U ↦ F₁ (reflLinkConfig0 U) * F₀ U) =
      twPartition G s β N (twoPlaneTwist4D z₁ z₂) / wilsonPartition4D G s β N := by
    rw [site_refl_form_symm hs_conj hs_inv β F₀ F₁, hE01]
  have hE11 : ymExpect4D G s β N (fun U ↦ F₁ (reflLinkConfig0 U) * F₁ U) =
      twPartition G s β N (twoPlaneTwist4D 1 z₂) / wilsonPartition4D G s β N := by
    unfold ymExpect4D
    rw [← h11_cob]; unfold twPartition
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h11_pt)
  have hexp_H : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) =
      (2 * twPartition G s β N (twoPlaneTwist4D 1 z₂) -
        2 * twPartition G s β N (twoPlaneTwist4D z₁ z₂)) / wilsonPartition4D G s β N := by
    have hfun : (fun U : Link4D N → G ↦ H (reflLinkConfig0 U) * H U) =
        fun U ↦ 1 * (F₀ (reflLinkConfig0 U) * F₀ U) +
          (-1) * (F₀ (reflLinkConfig0 U) * F₁ U) +
          (-1) * (F₁ (reflLinkConfig0 U) * F₀ U) +
          1 * (F₁ (reflLinkConfig0 U) * F₁ U) := by
      funext U; dsimp [H]; ring
    have hF0θ : Continuous (fun U ↦ F₀ (reflLinkConfig0 U)) :=
      hF₀_c.comp (continuous_reflLinkConfig0 G)
    have hF1θ : Continuous (fun U ↦ F₁ (reflLinkConfig0 U)) :=
      hF₁_c.comp (continuous_reflLinkConfig0 G)
    have hc00 : Continuous (fun U ↦ F₀ (reflLinkConfig0 U) * F₀ U) := hF0θ.mul hF₀_c
    have hc01 : Continuous (fun U ↦ F₀ (reflLinkConfig0 U) * F₁ U) := hF0θ.mul hF₁_c
    have hc10 : Continuous (fun U ↦ F₁ (reflLinkConfig0 U) * F₀ U) := hF1θ.mul hF₀_c
    have hc11 : Continuous (fun U ↦ F₁ (reflLinkConfig0 U) * F₁ U) := hF1θ.mul hF₁_c
    rw [hfun, Aperanton.OneStep4D.expect_lin4 hs β hc00 hc01 hc10 hc11, hE00, hE01, hE10, hE11]
    ring
  rw [hexp_H] at hrp
  have hnum := (div_nonneg_iff.mp hrp).resolve_right (fun hc ↦ not_lt.mpr hc.2 hZ_pos)
  linarith [hnum.1]

private lemma zmodCast_eq_zero_iff_aptd {m n : ℕ} (h : m = n) (z : ZMod m) :
    zmodCast h z = 0 ↔ z = 0 := by
  cases h; rfl

/-- Exact swap `(0 ↔ 2, 1 ↔ 3)` invariance exchanging `twoPlaneTwist4D z₁ z₂` on `N` with
    `twoPlaneTwist4D z₂ z₁` on `N ∘ (swap 0 2 * swap 1 3)`. -/
private theorem twPartition_twoPlane_swap02_13
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (z₁ z₂ : G) :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let N' : Fin 4 → ℕ := fun μ ↦ N (σ μ)
    let _ : ∀ μ, NeZero (N' μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    twPartition G s β N (twoPlaneTwist4D z₁ z₂) =
      twPartition G s β N' (twoPlaneTwist4D z₂ z₁) := by
  intro σ N' _
  have hσ0 : σ 0 = 2 := by decide
  have hσ1 : σ 1 = 3 := by decide
  have hσ2 : σ 2 = 0 := by decide
  have hσ3 : σ 3 = 1 := by decide
  have hσ_invol : ∀ μ : Fin 4, σ (σ μ) = μ := by decide
  have hcompat : ∀ μ : Fin 4, N ((ofPerm σ).perm μ) = N' μ := fun _ ↦ rfl
  set me := actConfEquiv G (ofPerm σ) hcompat
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N') :=
    measurePreserving_actConf G (ofPerm σ) hcompat
  unfold twPartition
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change twBoltzmann s β (twoPlaneTwist4D z₁ z₂) U =
    twBoltzmann s β (twoPlaneTwist4D z₂ z₁) (actConf (ofPerm σ) hcompat U)
  unfold twBoltzmann
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) ?_)
  let ePlaq : Plaquette4D N' ≃ Plaquette4D N :=
    (actSiteEquiv (ofPerm σ) hcompat).symm.prodCongr (permPlane4D σ)
  rw [← Equiv.sum_comp ePlaq.symm
    (fun p : Plaquette4D N' ↦ s (twoPlaneTwist4D z₂ z₁ p *
      plaquetteHolonomy4D (actConf (ofPerm σ) hcompat U) p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩
  obtain ⟨⟨⟨a, b⟩, hab⟩, hperm, hplane⟩ : ∃ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      permPlane4D σ pq = ⟨(α, γ), hαγ⟩ ∧
        ePlaq.symm (x, ⟨(α, γ), hαγ⟩) = (actSite (ofPerm σ) hcompat x, pq) :=
    ⟨(permPlane4D σ).symm ⟨(α, γ), hαγ⟩, (permPlane4D σ).apply_symm_apply _, rfl⟩
  rw [hplane]
  set y : Site4D N' := actSite (ofPerm σ) hcompat x
  have hy_zero : ∀ μ : Fin 4, y μ = 0 ↔ x (σ μ) = 0 := fun μ ↦ by
    dsimp [y]
    rw [actSite_apply]
    simp only [ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true, ofPerm_perm]
    exact zmodCast_eq_zero_iff_aptd _ _
  have hpull_shift : ∀ c : Fin 4,
      actSite (ofPerm σ)⁻¹ (invCompat hcompat) (shiftSite4D y c) =
        shiftSite4D x (σ c) := fun c ↦ by
    have hfw : actSite (ofPerm σ) hcompat (shiftSite4D x (σ c)) = shiftSite4D y c := by
      have hupd := actSite_update_add (ofPerm σ) hcompat x c 1
      rw [zmodCast_one (hcompat c)] at hupd
      simp only [ofPerm_perm, ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true] at hupd
      exact hupd
    rw [← hfw, actSite_inv_left (ofPerm σ) hcompat]
  have hlink : ∀ (z : Site4D N') (c : Fin 4),
      actConf (ofPerm σ) hcompat U (z, c) =
        U (actSite (ofPerm σ)⁻¹ (invCompat hcompat) z, σ c) := fun z c ↦ by
    simp [actConf, pullLink]
  have hxy : actSite (ofPerm σ)⁻¹ (invCompat hcompat) y = x :=
    actSite_inv_left (ofPerm σ) hcompat x
  have htwist_eq : twoPlaneTwist4D z₂ z₁ (y, ⟨(a, b), hab⟩) =
      twoPlaneTwist4D z₁ z₂ (x, ⟨(α, γ), hαγ⟩) := by
    have h_ab_01 : (a = 0 ∧ b = 1) ↔ (α = 2 ∧ γ = 3) := by
      have hlt01 : σ 0 < σ 1 := by rw [hσ0, hσ1]; decide
      constructor
      · rintro ⟨rfl, rfl⟩
        have hp : permPlane4D σ ⟨(0, 1), hab⟩ = ⟨(σ 0, σ 1), hlt01⟩ := by
          simp [permPlane4D, hlt01]
        have heq : (σ 0, σ 1) = (α, γ) := Subtype.ext_iff.mp (hp.symm.trans hperm)
        rw [hσ0, hσ1] at heq
        exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      · rintro ⟨rfl, rfl⟩
        have hp : permPlane4D σ ⟨(0, 1), by decide⟩ = ⟨(2, 3), hαγ⟩ := by
          apply Subtype.ext; simp [permPlane4D, hσ0, hσ1]
        have huniq := (permPlane4D σ).injective (hperm.trans hp.symm)
        have heq := Subtype.ext_iff.mp huniq
        exact ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    have h_ab_23 : (a = 2 ∧ b = 3) ↔ (α = 0 ∧ γ = 1) := by
      have hlt23 : σ 2 < σ 3 := by rw [hσ2, hσ3]; decide
      constructor
      · rintro ⟨rfl, rfl⟩
        have hp : permPlane4D σ ⟨(2, 3), hab⟩ = ⟨(σ 2, σ 3), hlt23⟩ := by
          simp [permPlane4D, hlt23]
        have heq : (σ 2, σ 3) = (α, γ) := Subtype.ext_iff.mp (hp.symm.trans hperm)
        rw [hσ2, hσ3] at heq
        exact ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      · rintro ⟨rfl, rfl⟩
        have hp : permPlane4D σ ⟨(2, 3), by decide⟩ = ⟨(0, 1), hαγ⟩ := by
          apply Subtype.ext; simp [permPlane4D, hσ2, hσ3]
        have huniq := (permPlane4D σ).injective (hperm.trans hp.symm)
        have heq := Subtype.ext_iff.mp huniq
        exact ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    have heval : ∀ {M : Fin 4 → ℕ} (w₁ w₂ : G) (u : Site4D M) (i j : Fin 4) (hij : i < j),
        twoPlaneTwist4D w₁ w₂ (u, ⟨(i, j), hij⟩) =
          if i = 0 ∧ j = 1 ∧ u 0 = 0 ∧ u 1 = 0 then w₁
          else if i = 2 ∧ j = 3 ∧ u 2 = 0 ∧ u 3 = 0 then w₂ else 1 := by
      intro M w₁ w₂ u i j hij
      change (if i = 0 ∧ u 0 = 0 ∧ u j = 0 then
            (Pi.mulSingle (M := fun _ : Fin 4 ↦ G) 1 w₁) j else 1) *
          (if i = 2 ∧ j = 3 ∧ u 2 = 0 ∧ u 3 = 0 then w₂ else 1) = _
      by_cases h01 : i = 0 ∧ j = 1 ∧ u 0 = 0 ∧ u 1 = 0
      · obtain ⟨rfl, rfl, h0, h1⟩ := h01
        have hA : (0 : Fin 4) = 0 ∧ u 0 = 0 ∧ u 1 = 0 := ⟨rfl, h0, h1⟩
        have hB : ¬ ((0 : Fin 4) = 2 ∧ (1 : Fin 4) = 3 ∧ u 2 = 0 ∧ u 3 = 0) :=
          fun hc ↦ absurd hc.1 (by decide)
        have hC : (0 : Fin 4) = 0 ∧ (1 : Fin 4) = 1 ∧ u 0 = 0 ∧ u 1 = 0 := ⟨rfl, rfl, h0, h1⟩
        rw [ite_eq_left hA, ite_eq_right hB, ite_eq_left hC, Pi.mulSingle_eq_same, mul_one]
      · rw [ite_eq_right h01]
        by_cases h23 : i = 2 ∧ j = 3 ∧ u 2 = 0 ∧ u 3 = 0
        · have hA : ¬ (i = 0 ∧ u 0 = 0 ∧ u j = 0) := fun hc ↦ by
            have h20 : (2 : Fin 4) = 0 := h23.1.symm.trans hc.1
            exact absurd h20 (by decide)
          rw [ite_eq_right hA, one_mul]
        · rw [ite_eq_right h23, mul_one]
          by_cases h0j : i = 0 ∧ u 0 = 0 ∧ u j = 0
          · have hj1 : j ≠ 1 := fun h ↦ h01 ⟨h0j.1, h, h0j.2.1, h ▸ h0j.2.2⟩
            rw [ite_eq_left h0j, Pi.mulSingle_eq_of_ne hj1]
          · exact ite_eq_right h0j
    rw [heval, heval]
    have h01_iff : (a = 0 ∧ b = 1 ∧ y 0 = 0 ∧ y 1 = 0) ↔ (α = 2 ∧ γ = 3 ∧ x 2 = 0 ∧ x 3 = 0) := by
      rw [hy_zero 0, hy_zero 1, hσ0, hσ1]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(h_ab_01.mp ⟨h1, h2⟩).1, (h_ab_01.mp ⟨h1, h2⟩).2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(h_ab_01.mpr ⟨h1, h2⟩).1, (h_ab_01.mpr ⟨h1, h2⟩).2, h3, h4⟩⟩
    have h23_iff : (a = 2 ∧ b = 3 ∧ y 2 = 0 ∧ y 3 = 0) ↔ (α = 0 ∧ γ = 1 ∧ x 0 = 0 ∧ x 1 = 0) := by
      rw [hy_zero 2, hy_zero 3, hσ2, hσ3]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(h_ab_23.mp ⟨h1, h2⟩).1, (h_ab_23.mp ⟨h1, h2⟩).2, h3, h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(h_ab_23.mpr ⟨h1, h2⟩).1, (h_ab_23.mpr ⟨h1, h2⟩).2, h3, h4⟩⟩
    by_cases h1 : a = 0 ∧ b = 1 ∧ y 0 = 0 ∧ y 1 = 0
    · have h1' := h01_iff.mp h1
      have h2' : ¬ (α = 0 ∧ γ = 1 ∧ x 0 = 0 ∧ x 1 = 0) := fun hc ↦ by omega
      rw [ite_eq_left h1, ite_eq_right h2', ite_eq_left h1']
    · rw [ite_eq_right h1]
      have h1' : ¬ (α = 2 ∧ γ = 3 ∧ x 2 = 0 ∧ x 3 = 0) := fun hc ↦ h1 (h01_iff.mpr hc)
      by_cases h2 : a = 2 ∧ b = 3 ∧ y 2 = 0 ∧ y 3 = 0
      · rw [ite_eq_left h2, ite_eq_left (h23_iff.mp h2)]
      · have h2' : ¬ (α = 0 ∧ γ = 1 ∧ x 0 = 0 ∧ x 1 = 0) := fun hc ↦ h2 (h23_iff.mpr hc)
        rw [ite_eq_right h2, ite_eq_right h2', ite_eq_right h1']
  rw [htwist_eq]
  by_cases hlt : σ a < σ b
  · have hpq : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ a, σ b), hlt⟩ := by simp [permPlane4D, hlt]
    have heq_pair : (σ a, σ b) = (α, γ) := Subtype.ext_iff.mp (hpq.symm.trans hperm)
    have hα : σ a = α := (Prod.mk.inj heq_pair).1
    have hγ : σ b = γ := (Prod.mk.inj heq_pair).2
    simp only [plaquetteHolonomy4D, hlink, hpull_shift, hxy, hα, hγ]
  · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
      (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
    have hpq : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ b, σ a), hgt⟩ := by simp [permPlane4D, hlt]
    have heq_pair : (σ b, σ a) = (α, γ) := Subtype.ext_iff.mp (hpq.symm.trans hperm)
    have hα : σ b = α := (Prod.mk.inj heq_pair).1
    have hγ : σ a = γ := (Prod.mk.inj heq_pair).2
    -- Note: for `σ = swap 0 2 * swap 1 3`, `σ a > σ b` occurs only on `(0, 3)` and `(1, 2)`,
    -- where `twoPlaneTwist4D = 1`!
    have htw1 : twoPlaneTwist4D z₁ z₂ (x, ⟨(α, γ), hαγ⟩) = 1 := by
      have hnot01 : ¬ (α = 0 ∧ γ = 1) := by
        rintro ⟨rfl, rfl⟩
        have hb0 : b = 2 := by rw [← hσ_invol b, hα, hσ0]
        have ha1 : a = 3 := by rw [← hσ_invol a, hγ, hσ1]
        have hlt' : a < b := hab
        rw [hb0, ha1] at hlt'
        exact absurd hlt' (by decide)
      have hnot23 : ¬ (α = 2 ∧ γ = 3) := by
        rintro ⟨rfl, rfl⟩
        have hb2 : b = 0 := by rw [← hσ_invol b, hα, hσ2]
        have ha3 : a = 1 := by rw [← hσ_invol a, hγ, hσ3]
        have hlt' : a < b := hab
        rw [hb2, ha3] at hlt'
        exact absurd hlt' (by decide)
      unfold twoPlaneTwist4D timeTwist plane23Twist
      have h23 : ¬ (α = 2 ∧ γ = 3 ∧ x 2 = 0 ∧ x 3 = 0) := fun hc ↦ hnot23 ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right h23, mul_one]
      by_cases h0 : α = 0 ∧ x 0 = 0 ∧ x γ = 0
      · have hγ1 : γ ≠ 1 := fun h ↦ hnot01 ⟨h0.1, h⟩
        rw [ite_eq_left h0, Pi.mulSingle_eq_of_ne hγ1]
      · exact ite_eq_right h0
    rw [htw1, one_mul, one_mul]
    simp only [plaquetteHolonomy4D, hlink, hpull_shift, hxy, hα, hγ]
    have hinv_hol : U (x, γ) * U (shiftSite4D x γ, α) *
          (U (shiftSite4D x α, γ))⁻¹ * (U (x, α))⁻¹ =
        (U (x, α) * U (shiftSite4D x α, γ) *
          (U (shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹)⁻¹ := by group
    rw [hinv_hol, hs_inv]

/-- **`APTD2b` (`twPartition_twoPlane_le_singlePlane_and_untwisted`):**
    Pure Site-Plane Reflection Positivity two-plane deletion (`§57.6(2)–(4)`, ZERO link-RP needed!):
    for every compact group `G`, every continuous symmetric class function `s` (`s_conj`, `s_inv`),
    every coupling `β : ℝ`, every four-even torus `N μ = 2 * n μ` (`∀ μ, 0 < n μ`), and every
    pair of central twists `z₁, z₂ ∈ Subgroup.center G`:
    `0 < Z[z₁, z₂] ≤ Z[z₁, 1] ≤ Z[0]` and `Z[z₁, z₂] ≤ Z[1, z₂] ≤ Z[0]`. -/
theorem twPartition_twoPlane_le_singlePlane_and_untwisted
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN0 : N 0 = 2 * n 0) (hn0 : 0 < n 0)
    (hN2 : N 2 = 2 * n 2) (hn2 : 0 < n 2)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) :
    0 < twPartition G s β N (twoPlaneTwist4D z₁ z₂) ∧
    twPartition G s β N (twoPlaneTwist4D z₁ z₂) ≤ twPartition G s β N (twoPlaneTwist4D z₁ 1) ∧
    twPartition G s β N (twoPlaneTwist4D z₁ 1) ≤ wilsonPartition4D G s β N ∧
    twPartition G s β N (twoPlaneTwist4D z₁ z₂) ≤ twPartition G s β N (twoPlaneTwist4D 1 z₂) ∧
    twPartition G s β N (twoPlaneTwist4D 1 z₂) ≤ wilsonPartition4D G s β N := by
  have hpos : 0 < twPartition G s β N (twoPlaneTwist4D z₁ z₂) :=
    twPartition_pos G hs β N _
  have hdrop1 : twPartition G s β N (twoPlaneTwist4D z₁ z₂) ≤
      twPartition G s β N (twoPlaneTwist4D 1 z₂) :=
    twPartition_twoPlane_le_drop_first G hN0 hn0 hs hs_conj hs_inv β hz₁
  have hw₁ : ∀ ν : Fin 4, (Pi.mulSingle (M := fun _ : Fin 4 ↦ G) 1 z₁) ν ∈ Subgroup.center G :=
    fun ν ↦ by
      by_cases hν : ν = 1
      · rw [hν, Pi.mulSingle_eq_same]; exact hz₁
      · rw [Pi.mulSingle_eq_of_ne hν]; exact one_mem _
  have hle_z1 : twPartition G s β N (twoPlaneTwist4D z₁ 1) ≤ wilsonPartition4D G s β N := by
    rw [twoPlaneTwist4D_one_right]
    exact Zt_le G hN0 hn0 hs hs_conj hs_inv β (Pi.mulSingle 1 z₁) hw₁
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let N' : Fin 4 → ℕ := fun μ ↦ N (σ μ)
  let _ : ∀ μ, NeZero (N' μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have hN'0 : N' 0 = 2 * n 2 := by
    change N (σ 0) = 2 * n 2
    have hσ0 : σ 0 = 2 := by decide
    rw [hσ0]; exact hN2
  have hdrop2 : twPartition G s β N (twoPlaneTwist4D z₁ z₂) ≤
      twPartition G s β N (twoPlaneTwist4D z₁ 1) := by
    rw [twPartition_twoPlane_swap02_13 G hs_inv β z₁ z₂,
      twPartition_twoPlane_swap02_13 G hs_inv β z₁ 1]
    exact twPartition_twoPlane_le_drop_first G hN'0 hn2 hs hs_conj hs_inv β hz₂
  have hle_z2 : twPartition G s β N (twoPlaneTwist4D 1 z₂) ≤ wilsonPartition4D G s β N := by
    rw [twPartition_twoPlane_swap02_13 G hs_inv β 1 z₂]
    have hw₂ : ∀ ν : Fin 4,
        (Pi.mulSingle (M := fun _ : Fin 4 ↦ G) 1 z₂) ν ∈ Subgroup.center G := fun ν ↦ by
      by_cases hν : ν = 1
      · rw [hν, Pi.mulSingle_eq_same]; exact hz₂
      · rw [Pi.mulSingle_eq_of_ne hν]; exact one_mem _
    have h1 : twPartition G s β N' (twoPlaneTwist4D z₂ 1) ≤ wilsonPartition4D G s β N' := by
      rw [twoPlaneTwist4D_one_right]
      exact Zt_le G hN'0 hn2 hs hs_conj hs_inv β (Pi.mulSingle 1 z₂) hw₂
    have hZeq : wilsonPartition4D G s β N' = wilsonPartition4D G s β N :=
      wilsonPartition4D_eq_of_signedPerm G (ofPerm σ) (fun _ ↦ rfl) hs_conj hs_inv β
    rwa [hZeq] at h1
  exact ⟨hpos, hdrop2, hle_z1, hdrop1, hle_z2⟩

/-- **`APTD2c` (`q1_proliferation_forces_singlePlane_twistRatio_ge`):**
    Immediate sharp corollary of `APTD2b`: on every four-even torus (`N 0 = 2 n₀, N 2 = 2 n₂`),
    `1 - Z[n_{01}=z₁]/Z[0] ≤ 1 - Z[n_{01}=z₁, n_{23}=z₂]/Z[0]` — proving unconditionally that
    `q = 1` fractional-instanton proliferation (`Z[z₁, z₂]/Z[0] → 1`) forces single-plane twist
    ratios `Z[n_{01}=z₁]/Z[0] → 1` (and identifies `twPartition ... (twoPlaneTwist4D z₁ 1)` with
    `Zt ... (Pi.mulSingle 1 z₁) = AntiphonaMasseySatake.ymTwistedSheetZ4D ... 0 1 0 0 z₁`). -/
theorem q1_proliferation_forces_singlePlane_twistRatio_ge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN0 : N 0 = 2 * n 0) (hn0 : 0 < n 0)
    (hN2 : N 2 = 2 * n 2) (hn2 : 0 < n 2)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) :
    twPartition G s β N (twoPlaneTwist4D z₁ 1) =
      AntiphonaMasseySatake.ymTwistedSheetZ4D G N s β 0 1 0 0 z₁ ∧
    0 ≤ 1 - twPartition G s β N (twoPlaneTwist4D z₁ 1) / wilsonPartition4D G s β N ∧
    1 - twPartition G s β N (twoPlaneTwist4D z₁ 1) / wilsonPartition4D G s β N ≤
      1 - twPartition G s β N (twoPlaneTwist4D z₁ z₂) / wilsonPartition4D G s β N := by
  have hZ := wilsonPartition4D_pos G hs β N
  obtain ⟨_, hdrop2, hle1, _, _⟩ :=
    twPartition_twoPlane_le_singlePlane_and_untwisted G n hN0 hn0 hN2 hn2 hs hs_conj hs_inv β
      hz₁ hz₂
  have hsheet : twPartition G s β N (twoPlaneTwist4D z₁ 1) =
      AntiphonaMasseySatake.ymTwistedSheetZ4D G N s β 0 1 0 0 z₁ := by
    rw [twoPlaneTwist4D_one_right]
    exact Zt_mulSingle_eq_sheet G s β N 1 (by decide) z₁
  have hdiv1 : twPartition G s β N (twoPlaneTwist4D z₁ 1) / wilsonPartition4D G s β N ≤ 1 :=
    (div_le_one hZ).mpr hle1
  have hdiv2 : twPartition G s β N (twoPlaneTwist4D z₁ z₂) / wilsonPartition4D G s β N ≤
      twPartition G s β N (twoPlaneTwist4D z₁ 1) / wilsonPartition4D G s β N :=
    div_le_div_of_nonneg_right hdrop2 hZ.le
  exact ⟨hsheet, by linarith, by linarith⟩

end APTD2

/-! ## Section 3 (`APTD3`): `ℝ² × T²_tw` Flat Twist-Eater Embedding, Abelian Obstruction,
    and Unconditional `SU(2)` `q = 1` No-Flat-Vacuum Theorem -/

section APTD3

/-- The 4D slab lattice `T²_big × T²_tw` with sides `(L_big, L_big, L_tw, L_tw)`. -/
def twistedSlabBox4D (L_big L_tw : ℕ) : Fin 4 → ℕ :=
  ![L_big, L_big, L_tw, L_tw]

instance instNeZeroTwistedSlabBox4D (L_big L_tw : ℕ) [NeZero L_big] [NeZero L_tw] (μ : Fin 4) :
    NeZero (twistedSlabBox4D L_big L_tw μ) := by
  fin_cases μ <;> dsimp [twistedSlabBox4D] <;> infer_instance

/-- Explicit 4D link configuration on `T²_big × T²_tw` placing `P` along the cut `x₂ = 0` in
    direction `2`, `Q` along the cut `x₃ = 0` in direction `3`, and `1` everywhere else. -/
def twistEaterSlabConfig4D {L_big L_tw : ℕ} {G : Type*} [Group G] (P Q : G) :
    Link4D (twistedSlabBox4D L_big L_tw) → G := fun e ↦
  if e.2 = 2 ∧ e.1 2 = 0 then P
  else if e.2 = 3 ∧ e.1 3 = 0 then Q
  else 1

private theorem twistEaterSlabConfig4D_holonomy_one_aptd
    {L_big L_tw : ℕ} [NeZero L_big] [NeZero L_tw]
    {G : Type*} [Group G] {P Q z : G} (hPQ : z * (P * Q * P⁻¹ * Q⁻¹) = 1)
    (p : Plaquette4D (twistedSlabBox4D L_big L_tw)) :
    AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z
      (twistEaterSlabConfig4D (L_big := L_big) (L_tw := L_tw) P Q) p = 1 := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have heval_link : ∀ (y : Site4D (twistedSlabBox4D L_big L_tw)) (μ : Fin 4),
      twistEaterSlabConfig4D (L_big := L_big) (L_tw := L_tw) P Q (y, μ) =
        if μ = 2 ∧ y 2 = 0 then P else if μ = 3 ∧ y 3 = 0 then Q else 1 := fun _ _ ↦ rfl
  have hshift_ne : ∀ (y : Site4D (twistedSlabBox4D L_big L_tw)) (μ ν : Fin 4),
      ν ≠ μ → shiftSite4D y μ ν = y ν := fun y μ ν hne ↦ by
    simp [shiftSite4D, hne]
  unfold AntiphonaMasseySatake.twistedPlaqHolonomy4D plaquetteHolonomy4D
  dsimp only
  have h4 : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
  rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl
  · exact absurd hab (by decide)
  · -- (0, 1)
    have hnot : ¬ ((0 : Fin 4) = 2 ∧ (1 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
      fun hc ↦ absurd hc.1 (by decide)
    rw [ite_eq_right hnot]
    simp [twistEaterSlabConfig4D]
  · -- (0, 2)
    have hnot : ¬ ((0 : Fin 4) = 2 ∧ (2 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
      fun hc ↦ absurd hc.1 (by decide)
    rw [ite_eq_right hnot, heval_link, heval_link, heval_link, heval_link,
      hshift_ne x 0 2 (by decide), hshift_ne x 0 3 (by decide)]
    by_cases hx2 : x 2 = 0 <;> simp [hx2]
  · -- (0, 3)
    have hnot : ¬ ((0 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
      fun hc ↦ absurd hc.1 (by decide)
    rw [ite_eq_right hnot, heval_link, heval_link, heval_link, heval_link,
      hshift_ne x 0 2 (by decide), hshift_ne x 0 3 (by decide)]
    by_cases hx3 : x 3 = 0 <;> simp [hx3]
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · -- (1, 2)
    have hnot : ¬ ((1 : Fin 4) = 2 ∧ (2 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
      fun hc ↦ absurd hc.1 (by decide)
    rw [ite_eq_right hnot, heval_link, heval_link, heval_link, heval_link,
      hshift_ne x 1 2 (by decide), hshift_ne x 1 3 (by decide)]
    by_cases hx2 : x 2 = 0 <;> simp [hx2]
  · -- (1, 3)
    have hnot : ¬ ((1 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
      fun hc ↦ absurd hc.1 (by decide)
    rw [ite_eq_right hnot, heval_link, heval_link, heval_link, heval_link,
      hshift_ne x 1 2 (by decide), hshift_ne x 1 3 (by decide)]
    by_cases hx3 : x 3 = 0 <;> simp [hx3]
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · -- (2, 3)
    rw [heval_link, heval_link, heval_link, heval_link,
      hshift_ne x 2 3 (by decide), hshift_ne x 3 2 (by decide)]
    by_cases hx2 : x 2 = 0 <;> by_cases hx3 : x 3 = 0
    · have hcond : (2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0 := ⟨rfl, rfl, hx2, hx3⟩
      rw [ite_eq_left hcond]
      simpa [hx2, hx3] using hPQ
    · have hnot : ¬ ((2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
        fun hc ↦ hx3 hc.2.2.2
      rw [ite_eq_right hnot]
      simp [hx2, hx3]
    · have hnot : ¬ ((2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
        fun hc ↦ hx2 hc.2.2.1
      rw [ite_eq_right hnot]
      simp [hx2, hx3]
    · have hnot : ¬ ((2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ x 2 = 0 ∧ x 3 = 0) :=
        fun hc ↦ hx2 hc.2.2.1
      rw [ite_eq_right hnot]
      simp [hx2, hx3]
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)

/-- **`APTD3a` (`twistEaterSlabConfig4D_exact_zero_deficit`):**
    1. On `twistedSlabBox4D L_big L_tw`, whenever `z * (P * Q * P⁻¹ * Q⁻¹) = 1`, **every**
       plaquette `p` of `twistEaterSlabConfig4D P Q` under the `(2, 3)` `'t Hooft` twist `z` has
       exact holonomy `1` (zero classical plaquette deficit across all 6 planes for every `s`);
    2. Unconditional `SU2Group` instantiation with `P = su2DiagI`, `Q = su2Swap`,
       `z = su2NegOne`. -/
theorem twistEaterSlabConfig4D_exact_zero_deficit
    {L_big L_tw : ℕ} [NeZero L_big] [NeZero L_tw] :
    (∀ {G : Type*} [Group G] {P Q z : G},
      z * (P * Q * P⁻¹ * Q⁻¹) = 1 →
      ∀ p : Plaquette4D (twistedSlabBox4D L_big L_tw),
        AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z
          (twistEaterSlabConfig4D (L_big := L_big) (L_tw := L_tw) P Q) p = 1) ∧
    (∀ p : Plaquette4D (twistedSlabBox4D L_big L_tw),
      AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 su2NegOne
        (twistEaterSlabConfig4D (L_big := L_big) (L_tw := L_tw)
          Aperanton.LatticeGaugeModel4D.su2DiagI Aperanton.LatticeGaugeModel4D.su2Swap) p = 1) := by
  have hsu2 : su2NegOne *
      (Aperanton.LatticeGaugeModel4D.su2DiagI * Aperanton.LatticeGaugeModel4D.su2Swap *
        Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ *
        Aperanton.LatticeGaugeModel4D.su2Swap⁻¹) = 1 := by
    have hcomm : Aperanton.LatticeGaugeModel4D.su2DiagI * Aperanton.LatticeGaugeModel4D.su2Swap *
        Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ * Aperanton.LatticeGaugeModel4D.su2Swap⁻¹ =
        su2NegOne := by
      have hmul : Aperanton.LatticeGaugeModel4D.su2DiagI * Aperanton.LatticeGaugeModel4D.su2Swap =
          su2NegOne * (Aperanton.LatticeGaugeModel4D.su2Swap *
            Aperanton.LatticeGaugeModel4D.su2DiagI) := by
        rw [su2_ext_iff]
        change (!![Complex.I, (0 : ℂ); 0, -Complex.I] * !![(0 : ℂ), -1; 1, 0]) =
          su2NegOne.1.1 * (!![(0 : ℂ), -1; 1, 0] * !![Complex.I, (0 : ℂ); 0, -Complex.I])
        rw [su2NegOne_val]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      calc Aperanton.LatticeGaugeModel4D.su2DiagI * Aperanton.LatticeGaugeModel4D.su2Swap *
              Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ * Aperanton.LatticeGaugeModel4D.su2Swap⁻¹
          = (su2NegOne * (Aperanton.LatticeGaugeModel4D.su2Swap *
              Aperanton.LatticeGaugeModel4D.su2DiagI)) *
              Aperanton.LatticeGaugeModel4D.su2DiagI⁻¹ *
              Aperanton.LatticeGaugeModel4D.su2Swap⁻¹ := by rw [hmul]
        _ = su2NegOne := by group
    rw [hcomm]
    exact su2NegOne_mul_self
  exact ⟨fun hPQ p ↦ twistEaterSlabConfig4D_holonomy_one_aptd hPQ p,
    fun p ↦ twistEaterSlabConfig4D_holonomy_one_aptd hsu2 p⟩

/-- **`APTD3b` (`abelian_no_flat_twistEater_and_slice_holonomy`):**
    Abelian obstruction (separating non-Abelian `SU(N)` from `4D U(1)` and `ℤ₂`):
    for every `[CommGroup G]` and non-trivial `z ≠ 1`:
    1. No pair `P, Q : G` satisfies `z * (P * Q * P⁻¹ * Q⁻¹) = 1`;
    2. On every 4D torus `N` and every link configuration `U : Link4D N → G`, the product of all
       `(2, 3)` twisted plaquette holonomies across any `(x₀, x₁)` slice equals `z` (`≠ 1`), so
       no configuration `U` can make all twisted plaquettes equal `1`. -/
theorem abelian_no_flat_twistEater_and_slice_holonomy
    {G : Type*} [CommGroup G] {z : G} (hz : z ≠ 1)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x₀ : ZMod (N 0)) (x₁ : ZMod (N 1)) :
    (¬ ∃ P Q : G, z * (P * Q * P⁻¹ * Q⁻¹) = 1) ∧
    (∀ U : Link4D N → G,
      (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U
          ((fun μ : Fin 4 ↦ match μ with
            | ⟨0, _⟩ => x₀
            | ⟨1, _⟩ => x₁
            | ⟨2, _⟩ => x₂
            | ⟨3, _⟩ => x₃), ⟨(2, 3), by decide⟩)) = z) ∧
    (¬ ∃ U : Link4D N → G, ∀ p : Plaquette4D N,
      AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U p = 1) := by
  have hno_pq : ¬ ∃ P Q : G, z * (P * Q * P⁻¹ * Q⁻¹) = 1 := by
    rintro ⟨P, Q, hPQ⟩
    have h1 : P * Q * P⁻¹ * Q⁻¹ = 1 := by
      rw [mul_comm P Q, mul_inv_cancel_right, mul_inv_cancel]
    rw [h1, mul_one] at hPQ
    exact hz hPQ
  let mkSite : ZMod (N 2) → ZMod (N 3) → Site4D N := fun x₂ x₃ μ ↦ match μ with
    | ⟨0, _⟩ => x₀
    | ⟨1, _⟩ => x₁
    | ⟨2, _⟩ => x₂
    | ⟨3, _⟩ => x₃
  have hsh2 : ∀ x₂ x₃, shiftSite4D (mkSite x₂ x₃) 2 = mkSite (x₂ + 1) x₃ := fun x₂ x₃ ↦ by
    ext μ; fin_cases μ <;> simp [mkSite, shiftSite4D]
  have hsh3 : ∀ x₂ x₃, shiftSite4D (mkSite x₂ x₃) 3 = mkSite x₂ (x₃ + 1) := fun x₂ x₃ ↦ by
    ext μ; fin_cases μ <;> simp [mkSite, shiftSite4D]
  have hprod : ∀ U : Link4D N → G,
      (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U
          (mkSite x₂ x₃, ⟨(2, 3), by decide⟩)) = z := fun U ↦ by
    have hpt : ∀ x₂ x₃,
        AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U
          (mkSite x₂ x₃, ⟨(2, 3), by decide⟩) =
        (if x₂ = 0 ∧ x₃ = 0 then z else 1) *
          ((U (mkSite x₂ x₃, 2) * (U (mkSite x₂ (x₃ + 1), 2))⁻¹) *
            (U (mkSite (x₂ + 1) x₃, 3) * (U (mkSite x₂ x₃, 3))⁻¹)) := fun x₂ x₃ ↦ by
      unfold AntiphonaMasseySatake.twistedPlaqHolonomy4D plaquetteHolonomy4D
      dsimp only
      rw [hsh2, hsh3]
      have hc : ((2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3 ∧ mkSite x₂ x₃ 2 = 0 ∧ mkSite x₂ x₃ 3 = 0) ↔
          (x₂ = 0 ∧ x₃ = 0) := by simp [mkSite]
      by_cases h00 : x₂ = 0 ∧ x₃ = 0
      · rw [ite_eq_left (hc.mpr h00), ite_eq_left h00]; ac_rfl
      · rw [ite_eq_right (fun h ↦ h00 (hc.mp h)), ite_eq_right h00, one_mul]; ac_rfl
    have htw_prod : (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        if x₂ = 0 ∧ x₃ = 0 then z else 1) = z := by
      have hinner : ∀ x₂ : ZMod (N 2),
          (∏ x₃ : ZMod (N 3), if x₂ = 0 ∧ x₃ = 0 then z else 1) = if x₂ = 0 then z else 1 :=
        fun x₂ ↦ by
          by_cases hx2 : x₂ = 0
          · subst hx2; simp
          · simp [hx2]
      simp_rw [hinner]; simp
    have h2_tel : (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        U (mkSite x₂ x₃, 2) * (U (mkSite x₂ (x₃ + 1), 2))⁻¹) = 1 := by
      refine Finset.prod_eq_one fun x₂ _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have hsh : (∏ x₃ : ZMod (N 3), U (mkSite x₂ (x₃ + 1), 2)) =
          ∏ x₃ : ZMod (N 3), U (mkSite x₂ x₃, 2) :=
        Equiv.prod_comp (Equiv.addRight (1 : ZMod (N 3))) (fun x₃ ↦ U (mkSite x₂ x₃, 2))
      rw [hsh, mul_inv_cancel]
    have h3_tel : (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        U (mkSite (x₂ + 1) x₃, 3) * (U (mkSite x₂ x₃, 3))⁻¹) = 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun x₃ _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have hsh : (∏ x₂ : ZMod (N 2), U (mkSite (x₂ + 1) x₃, 3)) =
          ∏ x₂ : ZMod (N 2), U (mkSite x₂ x₃, 3) :=
        Equiv.prod_comp (Equiv.addRight (1 : ZMod (N 2))) (fun x₂ ↦ U (mkSite x₂ x₃, 3))
      rw [hsh, mul_inv_cancel]
    have hsplit : (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
        AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U
          (mkSite x₂ x₃, ⟨(2, 3), by decide⟩)) =
        (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3), if x₂ = 0 ∧ x₃ = 0 then z else 1) *
          ((∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
              U (mkSite x₂ x₃, 2) * (U (mkSite x₂ (x₃ + 1), 2))⁻¹) *
            (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
              U (mkSite (x₂ + 1) x₃, 3) * (U (mkSite x₂ x₃, 3))⁻¹)) := by
      simp_rw [hpt, Finset.prod_mul_distrib]
    rw [hsplit, htw_prod, h2_tel, h3_tel, mul_one, mul_one]
  refine ⟨hno_pq, hprod, ?_⟩
  rintro ⟨U, hU⟩
  have h1 : (∏ x₂ : ZMod (N 2), ∏ x₃ : ZMod (N 3),
      AntiphonaMasseySatake.twistedPlaqHolonomy4D 2 3 0 0 z U
        (mkSite x₂ x₃, ⟨(2, 3), by decide⟩)) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ hU _
  exact hz ((hprod U).symm.trans h1)

private lemma mat2_anticomm_of_traceless (A Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : Matrix.trace A = 0) (hY : Matrix.trace Y = 0) :
    A * Y + Y * A = Matrix.trace (A * Y) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hA11 : A 1 1 = -A 0 0 := by
    have : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
    linear_combination this
  have hY11 : Y 1 1 = -Y 0 0 := by
    have : Y 0 0 + Y 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hY
    linear_combination this
  have h2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  ext i j
  rcases h2 i with rfl | rfl <;> rcases h2 j with rfl | rfl <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_two, smul_eq_mul, hA11, hY11,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one] <;> ring

/-- **`APTD3c` (`su2_no_flat_q1_commutator_quadruple`):**
    Unconditional algebraic `q = 1` no-flat-vacuum theorem on `SU2Group`:
    there do NOT exist four holonomies `H₀, H₁, H₂, H₃ : SU2Group` satisfying
    `[H₀, H₁] = su2NegOne`, `[H₂, H₃] = su2NegOne`, and `[H_i, H_j] = 1` for `i ∈ {0, 1}`,
    `j ∈ {2, 3}` (because the centralizer of an anti-commuting pair `{H₀, H₁}` in `SU(2)` is
    purely scalar `{±1}`, which is Abelian). Establishes algebraically why every `q = 1`
    (`Q = 1/2`) sector has strictly positive minimum action — separating `q = 1` sectors from
    `q = 0` twist eaters (which `Q₈` mimics). -/
theorem su2_no_flat_q1_commutator_quadruple (H₀ H₁ H₂ H₃ : SU2Group)
    (h01 : H₀ * H₁ * H₀⁻¹ * H₁⁻¹ = su2NegOne)
    (h23 : H₂ * H₃ * H₂⁻¹ * H₃⁻¹ = su2NegOne)
    (hc02 : H₀ * H₂ = H₂ * H₀) (hc12 : H₁ * H₂ = H₂ * H₁)
    (hc03 : H₀ * H₃ = H₃ * H₀) (hc13 : H₁ * H₃ = H₃ * H₁) : False := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := H₀.1.1
  set B : Matrix (Fin 2) (Fin 2) ℂ := H₁.1.1
  have hAB : A * B = -(B * A) := by
    have hm : H₀ * H₁ = su2NegOne * (H₁ * H₀) := by
      calc H₀ * H₁ = (H₀ * H₁ * H₀⁻¹ * H₁⁻¹) * (H₁ * H₀) := by group
        _ = su2NegOne * (H₁ * H₀) := by rw [h01]
    have hmat := congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) hm
    change A * B = su2NegOne.1.1 * (B * A) at hmat
    rw [su2NegOne_val] at hmat
    simpa using hmat
  have hA_inv : A * (H₀⁻¹).1.1 = 1 ∧ (H₀⁻¹).1.1 * A = 1 := by
    constructor
    · exact congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel H₀)
    · exact congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel H₀)
  have hB_inv : B * (H₁⁻¹).1.1 = 1 ∧ (H₁⁻¹).1.1 * B = 1 := by
    constructor
    · exact congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel H₁)
    · exact congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel H₁)
  have htrA : Matrix.trace A = 0 := by
    have hconj : B * A * (H₁⁻¹).1.1 = -A := by
      calc B * A * (H₁⁻¹).1.1 = (-(A * B)) * (H₁⁻¹).1.1 := by rw [hAB, neg_neg]
        _ = -(A * (B * (H₁⁻¹).1.1)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -A := by rw [hB_inv.1, Matrix.mul_one]
    have htr1 : Matrix.trace (B * A * (H₁⁻¹).1.1) = Matrix.trace A := by
      rw [Matrix.trace_mul_cycle, hB_inv.2, Matrix.one_mul]
    have htr2 : Matrix.trace (B * A * (H₁⁻¹).1.1) = -Matrix.trace A := by
      rw [hconj, Matrix.trace_neg]
    have h2 : (2 : ℂ) * Matrix.trace A = 0 := by linear_combination htr1.symm.trans htr2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hscalar : ∀ X : SU2Group, H₀ * X = X * H₀ → H₁ * X = X * H₁ →
      ∃ lam : ℂ, (X.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro X h0X h1X
    set M : Matrix (Fin 2) (Fin 2) ℂ := X.1.1
    have hAM : A * M = M * A :=
      congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) h0X
    have hBM : B * M = M * B :=
      congrArg (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) h1X
    set lam : ℂ := Matrix.trace M / 2
    set Y : Matrix (Fin 2) (Fin 2) ℂ := M - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have htrY : Matrix.trace Y = 0 := by
      dsimp [Y, lam]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      ring
    have hAY : A * Y = Y * A := by
      dsimp [Y]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hAM]
    have hBY : B * Y = Y * B := by
      dsimp [Y]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hBM]
    have hac := mat2_anticomm_of_traceless A Y htrA htrY
    rw [← hAY] at hac
    set c₁ : ℂ := Matrix.trace (A * Y) / 2
    have hAY_sc : A * Y = c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      have hij := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ ↦ Q i j) hac
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      dsimp [c₁]
      linear_combination hij / 2
    have hflip : c₁ • B = -(c₁ • B) := by
      calc c₁ • B = B * (c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = B * (A * Y) := by rw [← hAY_sc]
        _ = (B * A) * Y := by rw [Matrix.mul_assoc]
        _ = (-(A * B)) * Y := by rw [hAB, neg_neg]
        _ = -(A * (B * Y)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(A * (Y * B)) := by rw [hBY]
        _ = -((A * Y) * B) := by rw [Matrix.mul_assoc]
        _ = -((c₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * B) := by rw [hAY_sc]
        _ = -(c₁ • B) := by rw [Matrix.smul_mul, Matrix.one_mul]
    have h2cB : (2 * c₁) • B = 0 := by
      ext i j
      have hij := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ ↦ Q i j) hflip
      simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
      linear_combination hij
    have hc1_zero : c₁ = 0 := by
      have h10 : ((2 * c₁) • B) * (H₁⁻¹).1.1 = 0 := by rw [h2cB, Matrix.zero_mul]
      rw [Matrix.smul_mul, hB_inv.1] at h10
      have h00 := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ ↦ Q 0 0) h10
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul,
        mul_one] at h00
      exact (mul_eq_zero.mp h00).resolve_left (by norm_num)
    have hY_zero : Y = 0 := by
      have hAY0 : A * Y = 0 := by rw [hAY_sc, hc1_zero, zero_smul]
      calc Y = 1 * Y := (Matrix.one_mul Y).symm
        _ = ((H₀⁻¹).1.1 * A) * Y := by rw [hA_inv.2]
        _ = (H₀⁻¹).1.1 * (A * Y) := Matrix.mul_assoc _ _ _
        _ = 0 := by rw [hAY0, Matrix.mul_zero]
    refine ⟨lam, ?_⟩
    exact sub_eq_zero.mp hY_zero
  obtain ⟨lam₂, hlam₂⟩ := hscalar H₂ hc02 hc12
  obtain ⟨lam₃, hlam₃⟩ := hscalar H₃ hc03 hc13
  have hcomm23 : H₂ * H₃ = H₃ * H₂ := by
    rw [su2_ext_iff]
    change (H₂.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * H₃.1.1 = H₃.1.1 * H₂.1.1
    rw [hlam₂, hlam₃]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    exact smul_comm lam₃ lam₂ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have htriv : H₂ * H₃ * H₂⁻¹ * H₃⁻¹ = 1 := by
    rw [hcomm23]; group
  exact su2_one_ne_negOne (htriv.symm.trans h23)

end APTD3

/-! ## Section 4 (`APTD4`): `§60.5(B)`-Compliant Route-4 Adiabatic Witness and Disjunctive
    Route-2 / `q = 1` / Route-4 Weld into `UnboundedCold` -/

section APTD4

/-- **`APTD4a` (`Route4AdiabaticTwistedGapWitness`):**
    DAG-pure (`0` occurrences of `ColdAt`/`swapDefect4D`/`theoryDefect`/`cubicDefect`),
    `§60.5(B)`-compliant Route-4 adiabatic `ℝ² × T²_tw → T⁴` transfer witness:
    explicitly pairs a positive spectral-gap floor `m_tw k > 0` WITH a higher-temperature
    trace/multiplicity bound `ς_trace k ≥ 0` (never deriving a cold box from a spectral gap alone!)
    such that `2 log Z_half(β_k, N_k) - log Z_full(β_k, N_k) ≤ ς_trace k * exp(-m_tw k * N_k)`
    `≤ 1 / 80` along an unbounded sequence `β_seq k → +∞`. -/
structure Route4AdiabaticTwistedGapWitness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) where
  β_seq : ℕ → ℝ
  N_seq : ℕ → ℕ
  m_tw : ℕ → ℝ
  ς_trace : ℕ → ℝ
  hβ_pos : ∀ k : ℕ, 0 < β_seq k
  hβ_top : Tendsto β_seq atTop atTop
  hN_pos : ∀ k : ℕ, 0 < N_seq k
  hm_pos : ∀ k : ℕ, 0 < m_tw k
  hς_nn : ∀ k : ℕ, 0 ≤ ς_trace k
  hgap_trace_cold : ∀ k : ℕ, ς_trace k * Real.exp (-(m_tw k * (N_seq k : ℝ))) ≤ 1 / 80
  hlogZ_le : ∀ k : ℕ,
    letI : NeZero (N_seq k) := ⟨(hN_pos k).ne'⟩
    2 * Real.log (wilsonPartition4D G F.wilsonPlaq (β_seq k) (boxHalf4D (N_seq k))) -
      Real.log (wilsonPartition4D G F.wilsonPlaq (β_seq k) (boxFull4D (N_seq k))) ≤
      ς_trace k * Real.exp (-(m_tw k * (N_seq k : ℝ)))

/-- **`APTD4b` (`disjunctive_route2_route4_q1_unboundedCold_weld`):**
    Clean multi-route disjunctive crossover entry weld on `[SimplyConnectedSpace G_sc]` and
    `F_sc : FaithfulGaugeCarrier G_sc d_sc` (refusing `SONGroup 3`):
    EITHER
    - **Branch 1 (Route 2 / `BTZC4`):** Balaban three-zone cutoff tower step + single-exit cutoff
      removal + exit Poincaré gap `γ₀ > 0`; OR
    - **Branch 2 (`§57.6` `q = 1` Fractional-Instanton Proliferation Bridge):** an unbounded
      sequence `(β_k, M_k)` with even `M_k = 2 * n_k` (`0 < n_k`) and central `z₁, z₂ ∈ Z(G_sc)`
      whose two-plane `q = 1` twist ratio `1 - Z[z₁, z₂]/Z[0]` controls the isotropic defect via
      `APTD2c` (`q1_proliferation_forces_singlePlane_twistRatio_ge`); OR
    - **Branch 3 (Route 4 `ℝ² × T²_tw` Adiabatic Continuity, `§60.5(B)`-paired):**
      `Nonempty (Route4AdiabaticTwistedGapWitness G_sc F_sc)`
    discharges `UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq)` and
    `UnboundedCold (cubicDefect G_sc F_sc.rep)`. -/
theorem disjunctive_route2_route4_q1_unboundedCold_weld
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hroute :
      (∃ (B_Φ C_rect κ B_banach m_gap γ₀ : ℝ)
         (ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ),
        0 < κ ∧ 0 ≤ B_banach ∧ 0 < m_gap ∧ 0 < γ₀ ∧ 0 < B_Φ ∧ 0 < C_rect ∧
        0 ≤ ρ_r ∧ ρ_r < 1 ∧ 0 ≤ C_r1 ∧ 0 ≤ ρ_p ∧ ρ_p < 1 ∧ 0 ≤ C_p1 ∧ 0 ≤ C_p2 ∧
        0 < α_0 ∧ 0 ≤ A_2 ∧ 0 ≤ A_0 ∧ 0 < c_lf ∧ 0 ≤ C_kp ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ → 4 ≤ (κ / 2) * (M₀ : ℝ) →
          ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
            (W : CutoffBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect
              η_w η_l1 M₀ (K + 1)),
            β_uv_min < W.β_eff →
            Nonempty (ThreeZoneSmallFieldStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top C_rect
              η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)) ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {B_poly β_lo β_hi η_w η_l1 : ℝ}
            (T : CutoffBanachPolymerExitTheory G_sc d_sc F_sc B_Φ B_poly M₀),
            InCutoffBanachPolymerTube G_sc F_sc B_Φ B_poly β_lo β_hi C_rect η_w η_l1 T →
            (let B_h := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun U' ↦ localPatchAction4D T.Φ_loc U' +
                ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
            ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F_sc.wilsonPlaq T.δ_cut U) *
              B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀)) ≤
              (1 / 10240 : ℝ) * ∫ U, B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀))) ∧
            (let B_f := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun V' ↦ localPatchAction4D T.Φ_loc V' +
                ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
            ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F_sc.wilsonPlaq T.δ_cut V) *
              B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
              (2 * (1 / 10240 : ℝ)) * ∫ V, B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)))) ∧
        (∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
          ∃ β_sc₀ : ℝ, β_min ≤ β_sc₀ ∧
            ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
              ∀ {β_eff c_rect : ℝ},
                faithfulTwoLoopTargetCenter F_sc β_sc₀ -
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤ β_eff →
                β_eff ≤
                  faithfulTwoLoopTargetCenter F_sc β_sc₀ +
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
                |c_rect| ≤ C_rect →
                ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
                  Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f) ∧
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f))) ∨
      (∃ (β_seq : ℕ → ℝ) (n_seq : ℕ → ℕ) (z₁ z₂ : G_sc) (C_q : ℝ)
         (hn_pos : ∀ k, 0 < n_seq k),
        Tendsto β_seq atTop atTop ∧
        z₁ ∈ Subgroup.center G_sc ∧ z₂ ∈ Subgroup.center G_sc ∧
        0 ≤ C_q ∧
        (∀ k : ℕ,
          let M := 2 * n_seq k
          letI : NeZero M := ⟨by have := hn_pos k; omega⟩
          let N : Fin 4 → ℕ := fun _ ↦ M
          letI : ∀ μ, NeZero (N μ) := fun _ ↦ inferInstanceAs (NeZero M)
          C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ z₂) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N) ≤ 1 / 80 ∧
          swapDefect4D G_sc F_sc.wilsonPlaq (β_seq k) M ≤
            C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ 1) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N))) ∨
      Nonempty (Route4AdiabaticTwistedGapWitness G_sc F_sc)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hso3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    rcases hroute with hR2 | hQ1 | ⟨⟨W4⟩⟩
    · rcases hR2 with ⟨B_Φ, C_rect, κ, B_banach, m_gap, γ₀,
        ρ_r, C_r1, ρ_p, C_p1, C_p2, C_rem, α_0, A_2, A_0, c_lf, C_kp, β_uv_min,
        hκ, hBb, hmg, hγ0, hBΦ, hCr, hρr0, hρr1, hCr1, hρp0, hρp1, hCp1, hCp2,
        hα, hA2, hA0, hclf, hCkp, hstep, hrem, hpoinc⟩
      have h := faithful_threeZone_formB_and_momentumCold_weld G_sc F_sc
        hκ hBb hmg hγ0 hBΦ hCr hρr0 hρr1 hCr1 hρp0 hρp1 hCp1 hCp2 hα hA2 hA0 hclf hCkp
        hstep hrem hpoinc
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩
      exact hs
    · rcases hQ1 with ⟨β_seq, n_seq, z₁, z₂, C_q, hn_pos, hβ_top, hz₁, hz₂, hCq, hq1⟩
      intro B_min
      obtain ⟨k, hk⟩ := (hβ_top.eventually_ge_atTop B_min).exists
      have hnk := hn_pos k
      set M : ℕ := 2 * n_seq k
      have hM_pos : 0 < M := by dsimp [M]; omega
      have : NeZero M := ⟨hM_pos.ne'⟩
      let N : Fin 4 → ℕ := fun _ ↦ M
      have : ∀ μ, NeZero (N μ) := fun _ ↦ inferInstanceAs (NeZero M)
      have hsF_conj : ∀ g u : G_sc, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
        fun g u ↦ charPlaq_conj G_sc F_sc.rep g u
      have hsF_inv : ∀ u : G_sc, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
        fun u ↦ charPlaq_inv G_sc F_sc.rep u
      have hdel := (q1_proliferation_forces_singlePlane_twistRatio_ge G_sc (N := N)
        (fun _ ↦ n_seq k) rfl hnk rfl hnk F_sc.continuous_wilsonPlaq hsF_conj hsF_inv
        (β_seq k) hz₁ hz₂).2.2
      obtain ⟨hq1_bd, hswap_le⟩ := hq1 k
      have hcold : swapDefect4D G_sc F_sc.wilsonPlaq (β_seq k) M ≤ 1 / 80 :=
        hswap_le.trans ((mul_le_mul_of_nonneg_left hdel hCq).trans hq1_bd)
      exact ⟨β_seq k, hk, M, hM_pos, hcold⟩
    · intro B_min
      obtain ⟨k, hk⟩ := (W4.hβ_top.eventually_ge_atTop B_min).exists
      have hNk := W4.hN_pos k
      have hβk := W4.hβ_pos k
      have hswap_eq : swapDefect4D G_sc F_sc.wilsonPlaq (W4.β_seq k) (W4.N_seq k) =
          letI : NeZero (W4.N_seq k) := ⟨hNk.ne'⟩
          2 * Real.log (wilsonPartition4D G_sc F_sc.wilsonPlaq (W4.β_seq k)
              (boxHalf4D (W4.N_seq k))) -
            Real.log (wilsonPartition4D G_sc F_sc.wilsonPlaq (W4.β_seq k)
              (boxFull4D (W4.N_seq k))) := by
        unfold swapDefect4D
        rw [dite_eq_left hNk, max_eq_left hβk.le]
      have hcold : swapDefect4D G_sc F_sc.wilsonPlaq (W4.β_seq k) (W4.N_seq k) ≤ 1 / 80 := by
        rw [hswap_eq]
        exact (W4.hlogZ_le k).trans (W4.hgap_trace_cold k)
      exact ⟨W4.β_seq k, hk, W4.N_seq k, hNk, hcold⟩
  exact ⟨hso3, hunb_swap, (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap⟩

end APTD4

end

end Aperanton.AdjointRPAndPfaffianTwistDeletion4D
