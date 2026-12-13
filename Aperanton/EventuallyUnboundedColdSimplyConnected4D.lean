/-
  High-Coupling Coldness, the Periodic-Torus Centre-Twist Obstruction versus Simply Connected
  Contractibility, the Strong-Coupling Anchor of the Graded Blocking Chain, and Rescaled Cube Mesh
  Contraction Across All Simply Connected Compact Simple Gauge Groups
  (`Aperanton.EventuallyUnboundedColdSimplyConnected4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY SIMPLE CONNECTIVITY CLOSES THE TOPOLOGICAL FLUX DOOR, AND HOW A COLD
  BOX TURNS INTO EXPONENTIAL CLUSTERING OF THE RESCALED CONTINUUM SCHEDULE
  =====================================================================================================

  The gluon field of quantum chromodynamics is described on a computer, or in a rigorous construction,
  by a lattice: a four-dimensional periodic grid `T^4 = (S^1)^4` whose links carry elements of a compact
  gauge group `G` (for example `SU(2)` or `SU(3)`). Each little square of the grid, a plaquette, measures
  how much the field curls; the Wilson weight `exp(β · Re tr ρ(U_p))` rewards plaquettes close to the
  identity, and the stiffness `β` grows without bound as the lattice spacing shrinks towards the
  continuum. At short distances the gluons are weakly coupled (asymptotic freedom); at long distances
  they bind into massive glueballs. The bridge between the two regimes is measured in this library by
  the reflection swap defect `swapDefect4D G s β N`: twice the logarithm of the partition function of
  the half box `(N, 2N, 2N, 2N)` minus the logarithm of the partition function of the full box `(2N)^4`.
  A box is called cold when this defect is at most `1 / 80`; once a box of physical size at most `ℓ` is
  cold, `k` dyadic doublings contract connected temporal correlators at the physical rate
  `log(20 / 17) / ℓ > 0` (`MeshContraction`), which is the lattice form of a positive mass gap.

  This module collects four exact facts about that picture for compact connected simple Lie groups with
  a faithful unitary carrier, with special attention to the role of simple connectivity
  (`π_1(G) = 1`, as for `SU(N)`, `Sp(r)`, `Spin(n)`, `G_2`, `F_4`, `E_6`, `E_7`, `E_8`).

  1. HIGH-COUPLING COLDNESS AND THE ENLARGEMENT TAIL (`UNB-SC1`):
     `EventuallyUnboundedCold A` asks that, above some stiffness floor, arbitrarily large couplings
     carry a cold box. Taking the maximum with the floor shows it is equivalent to `UnboundedCold A`
     for every defect profile `A`. The enlargement laws of the swap defect then push a cold box at side
     `N` to the much smaller defect `1 / 700` at every side from `32 * N` onward, for every faithful
     carrier `F : FaithfulGaugeCarrier G d` (the reducible Dirac carrier `S_+ ⊕ S_-` of `Spin(4k)`
     included, since no irreducibility is used).

  2. THE PERIODIC-TORUS `log 8 > 1 / 80` CENTRE-TWIST OBSTRUCTION (`UNB-SC2`):
     On a periodic four-torus the three spatial non-contractible cycles can each carry a centre twist.
     For `SU(2)` (centre `{±I}`) there are `2^3 = 8` twist characters (`Fintype.card SU2Twists = 8`), and
     the flux entropy is pinned between `0` and `3 log 2 = log 8 > 1 / 80`. Whenever two distinct twist
     sectors each keep weight at least `1 / 50` (as in a flat equal-weight `1 / 8` twist ensemble, the
     behaviour of a centreless quotient such as `SO(3) = SU(2) / {±I}`), the inequality
     `1 - 1 / 50 < 79 / 80 ≤ exp(-1 / 80)` forces `1 / 80 < swapDefect4D`: such a box can never be cold.
     Conversely, when centre-vortex disorder makes every nontrivial sector impure
     (`secPurity ≤ pbar < 1`), coldness of the weighted sectors collapses back into coldness of the full
     torus.

  3. THE SIMPLY CONNECTED STRONG-COUPLING ANCHOR OF THE GRADED BLOCKING CHAIN (`UNB-SC3`):
     `GradedBridgeReduction4D` organizes coarse-graining as a chain of classes of theories, each class
     carried into the next by the exact, defect-preserving stapled blocking. Its base is a class that is
     cold at one fixed side. For every simply connected `(G, L)` and faithful carrier `F`, the theorem
     `simplyConnected_faithful_dobrushinClass_coldAt_13728` shows, with no further hypothesis, that every
     closed loop `γ : Path (1 : G) 1` contracts to `Path.refl 1`, the Killing curvature ratio is strictly
     positive (`0 < killingRatio L`, the non-abelian curvature that the circle group lacks), `g = 1` is
     the unique maximum of the plaquette function (`F.wilsonPlaq g = d ↔ g = 1`, so no central element
     can masquerade as a second vacuum), and the whole strong-coupling Wilson class
     `[0, dobrushinColdCeiling d]` is `ColdAt` side `13728`.

  4. DETERMINISTICALLY RESCALED CUBE `MeshContraction` ACROSS ALL FAITHFUL CARRIERS (`UNB-SC4`):
     Extending `RescaledScheduleGroundedBridge4D` from irreducible carriers to every
     `F : FaithfulGaugeCarrier G d` (`faithfulRescaledCubeFam`), a cold box at every rung gives
     `MeshContraction` at physical rate `log(20 / 17) / ℓ` with no irreducibility and no variance
     denominator, and `EventuallyUnboundedCold` produces an explicit continuum schedule
     (`β_lat m ≥ m + 1`, `Tendsto β_lat atTop atTop`, `Even (N_lat m)`, `a_lat m → 0`,
     `N_lat m * a_lat m → +∞`) carrying that `MeshContraction`.
-/
import Aperanton.TwoScaleCrossoverTraceRung4D
import Aperanton.GradedBridgeReduction4D
import Aperanton.RescaledScheduleGroundedBridge4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ColdBoxOptionEvaluation4D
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

namespace Aperanton.EventuallyUnboundedColdSimplyConnected4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe Aperanton.CarrierSmallBallRate4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.LatticeGroup4D Aperanton.OffDiagWrap
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.TwoScaleCrossoverTraceRung4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement Aperanton.W9Walk
open Aperanton.TraceRung
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.LatticeChainForm4D Aperanton.CubeFieldWindow4D
open Aperanton.CubeMeshContraction4D Aperanton.ColdScheduleGap4D

noncomputable section

/-!
## Step 1: `EventuallyUnboundedCold`, Equivalence with `UnboundedCold`, and `1 / 700` Tail (`UNB-SC1`)

In the ultraviolet continuum limit `β → +∞`, weak-coupling clustering asks that above some threshold
`β_floor`, every arbitrarily large stiffness ceiling `B ≥ β_floor` has `β ≥ B` and a positive box
side `N > 0` with `swapDefect4D ≤ 1 / 80`. Taking `max B β_floor` identifies `EventuallyUnboundedCold`
with `UnboundedCold`, and spatial-temporal enlargement (`32 * N`) upgrades `1 / 80` to `1 / 700` for
every `F : FaithfulGaugeCarrier G d` without requiring representation irreducibility.
-/

section EventuallyUnboundedColdFoundations

/-- Asymptotic weak-coupling coldness: above some stiffness floor `β_floor`, arbitrarily large
    couplings `β ≥ B` possess a positive torus side `N > 0` with defect `A β N ≤ 1 / 80`. -/
def EventuallyUnboundedCold (A : ℝ → ℕ → ℝ) : Prop :=
  ∃ β_floor : ℝ, ∀ B : ℝ, β_floor ≤ B → ∃ β : ℝ, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80

/-- **UNB-SC1a (`eventuallyUnboundedCold_iff_unboundedCold`):**
    Exact equivalence `EventuallyUnboundedCold A ↔ UnboundedCold A` for every defect profile `A`. -/
theorem eventuallyUnboundedCold_iff_unboundedCold (A : ℝ → ℕ → ℝ) :
    EventuallyUnboundedCold A ↔ UnboundedCold A := by
  constructor
  · rintro ⟨β_floor, hfl⟩ B
    obtain ⟨β, hβ_max, N, hN, hcold⟩ := hfl (max B β_floor) (le_max_right B β_floor)
    exact ⟨β, (le_max_left B β_floor).trans hβ_max, N, hN, hcold⟩
  · intro hunb
    exact ⟨0, fun B _ ↦ hunb B⟩

/-- **UNB-SC1b (`faithfulCarrier_cold_from_some_side_on_of_eventuallyUnboundedCold`):**
    Generalizes `UnboundedCold.cold_from_some_side_on_of_unbounded` from irreducible carriers to
    **every** `F : FaithfulGaugeCarrier G d` (including reducible `Spin(4k)` Dirac `S_+ ⊕ S_-`):
    `EventuallyUnboundedCold` implies that at arbitrarily large couplings `β ≥ B`, every side from
    `32 * N` onward satisfies `swapDefect4D G F.wilsonPlaq β M ≤ 1 / 700`. -/
theorem faithfulCarrier_cold_from_some_side_on_of_eventuallyUnboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hevc : EventuallyUnboundedCold (swapDefect4D G F.wilsonPlaq)) :
    ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      swapDefect4D G F.wilsonPlaq β M ≤ 1 / 700 := by
  have hunb := (eventuallyUnboundedCold_iff_unboundedCold _).mp hevc
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  intro B
  obtain ⟨β, hβ, N, hN, hcold⟩ := hunb B
  refine ⟨β, hβ, 32 * N, fun M hM ↦ ?_⟩
  rw [hplaq] at hcold ⊢
  exact (far_of_laws (interfaceICrit_swapDefect4D_char G F.rep)
    (enlargementLaws_swapDefect4D_char F.rep) β hN hcold hM).2

/-- Companion `1 / 700` tail for `(G, L : IsCompactConnectedSimpleLieGroup G)`. -/
theorem simple_cold_from_some_side_on_of_eventuallyUnboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hevc : EventuallyUnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      swapDefect4D G L.carrier.wilsonPlaq β M ≤ 1 / 700 :=
  cold_from_some_side_on_of_unbounded L.carrier
    ((eventuallyUnboundedCold_iff_unboundedCold _).mp hevc)

end EventuallyUnboundedColdFoundations

/-!
## Step 2: Periodic Torus `3 * log 2 = log 8 > 1 / 80` Obstruction vs. Impure-Flux Recovery (`UNB-SC2`)

On a periodic four-torus `(S^1)^4`, spatial center twists of `SU(2)` form an `8`-element group
`SU2Twists` (`|Hom(ℤ^3, ℤ_2)| = 8`), with Rényi-2 flux entropy ceiling `3 * log 2 = log 8 > 1 / 80`.
Whenever two distinct spatial twist characters retain weight `κ ≥ 1 / 50` (as occurs on center-blind
quotient tori or deconfined `1 / 8` flat-twist ensembles), `1 - 1 / 50 = 49 / 50 < 79 / 80 ≤ exp(-1/80)`
forces `1 / 80 < swapDefect4D` at every box side `L ≥ 1`. Conversely, when center-vortex disorder makes
every nontrivial twist sector impure (`secPurity ≤ pbar < 1`), weighted coldness collapses back to
full torus coldness `swapDefect4D ≤ 1 / 80`.
-/

section PeriodicTorusObstructionVsCover

/-- **UNB-SC2 (`periodic_torus_su2Twists_card_and_log8_obstruction`):**
    1. `Fintype.card SU2Twists = 8`, `3 * Real.log 2 = Real.log 8`, and `(1 / 80 : ℝ) < Real.log 8`;
    2. `0 ≤ fluxEntropy ≤ Real.log 8` across all `0 ≤ β` and `L ≥ 1`;
    3. Any periodic torus coupling `0 ≤ β` where two distinct `SU2Twists` characters carry weight
       `≥ 1 / 50` (in particular equal weight `1 / 8`) is strictly hot (`1 / 80 < swapDefect4D`);
    4. Conversely, under impure nontrivial flux (`secPurity ≤ pbar < 1`) and `WeightedCold` at `ε`
       with `-log((1 - θ)(1 - θ - ε)) ≤ 1 / 80`, the full torus is cold (`swapDefect4D ≤ 1 / 80`). -/
theorem periodic_torus_su2Twists_card_and_log8_obstruction {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    (Fintype.card SU2Twists = 8 ∧
      3 * Real.log 2 = Real.log 8 ∧
      (1 / 80 : ℝ) < Real.log 8) ∧
    (0 ≤ fluxEntropy (secH SU2Group su2FundRep β L su2Twist) ∧
      fluxEntropy (secH SU2Group su2FundRep β L su2Twist) ≤ Real.log 8) ∧
    (∀ ψ₁ ψ₂ : AddChar SU2Twists ℂ, ψ₁ ≠ ψ₂ →
      (1 / 50 : ℝ) ≤ SectorPurity.weight (secH SU2Group su2FundRep β L su2Twist) ψ₁ →
      (1 / 50 : ℝ) ≤ SectorPurity.weight (secH SU2Group su2FundRep β L su2Twist) ψ₂ →
      (1 / 80 : ℝ) < swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L) ∧
    (∀ {ε pbar : ℝ},
      WeightedCold (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ε →
      pbar < 1 →
      (∀ ψ : AddChar SU2Twists ℂ, ψ ≠ 0 →
        secPurity (secH SU2Group su2FundRep β L su2Twist)
          (secF SU2Group su2FundRep β L su2Twist) ψ ≤ pbar) →
      ε / (1 - pbar) ≤ 1 →
      0 < (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε) →
      -Real.log ((1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) ≤ 1 / 80 →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ 1 / 80) := by
  have hlog8_eq : 3 * Real.log 2 = Real.log 8 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  refine ⟨⟨card_su2Twists, hlog8_eq,
      Aperanton.FiniteGroupColdControl4D.log_eight_and_log_ninetyTwo_gt_cold_bar.1⟩,
    su2_fluxEntropy_mem hβ L,
    fun ψ₁ ψ₂ hne hw1 hw2 ↦ ?_,
    fun {ε pbar} hW hp himp hθ hpos hbar ↦
      (swapDefect4D_le_of_weightedCold_of_impure SU2Group su2FundRep hβ L su2SignTwists
        hW hp himp hθ hpos).trans hbar⟩
  have h50_lt : (1 : ℝ) - 1 / 50 < Real.exp (-(1 / 80 : ℝ)) := by
    have h0 := Real.add_one_le_exp (-(1 / 80 : ℝ))
    linarith
  have hnot_cold := not_fullCold_of_two_weighted
    (fun ψ ↦ secH_nonneg SU2Group su2FundRep hβ L su2SignTwists ψ)
    (fun ψ ↦ secF_nonneg SU2Group su2FundRep hβ L su2SignTwists ψ)
    (fun ψ ↦ secF_le_sq SU2Group su2FundRep hβ L su2SignTwists ψ)
    (sum_secH_pos SU2Group su2FundRep β L su2SignTwists.hτ0)
    (sum_secF_pos SU2Group su2FundRep β L su2SignTwists.hτ0)
    hne hw1 hw2 h50_lt
  rw [fullCold_iff_swapDefect4D_le SU2Group su2FundRep hβ L su2SignTwists.hτ0 (1 / 80)] at hnot_cold
  exact not_le.mp hnot_cold

end PeriodicTorusObstructionVsCover

/-!
## Step 3: The Simply Connected Strong-Coupling Anchor of the Graded Blocking Chain (`UNB-SC3`)

The graded blocking chain of `GradedBridgeReduction4D` starts from a class of theories that is cold at
one fixed side. Here that base is the strong-coupling Dobrushin Wilson class `[0, dobrushinColdCeiling d]`,
packaged as a `Set (SideTheory G)`. For every simply connected `(G, L)` and faithful carrier `F`, every loop
in `G` contracts, the Killing curvature ratio is strictly positive, `g = 1` is the unique plaquette maximum,
and the whole class is `ColdAt` side `13728`.
-/

section SimplyConnectedDobrushinAnchor

/-- Continuity of `F.wilsonPlaq` across `G` for any `F : FaithfulGaugeCarrier G d`. -/
theorem _root_.Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.continuous_wilsonPlaq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) : Continuous F.wilsonPlaq :=
  continuous_charPlaq G F.rep

/-- Strong-coupling Dobrushin class of Wilson theories across `[0, dobrushinColdCeiling d]`. -/
def dobrushinWilsonClass (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (d : ℕ) : Set (SideTheory G) :=
  {T | ∃ β : ℝ, 0 ≤ β ∧ β ≤ dobrushinColdCeiling d ∧ T = wilsonTheory G hs β}

private lemma faithfulCarrier_wilsonPlaq_eq_dim_iff_one
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (g : G) :
    F.wilsonPlaq g = (d : ℝ) ↔ g = 1 := by
  constructor
  · intro hchar
    have hplaq : F.wilsonPlaq g = charPlaq G F.rep g := rfl
    rw [hplaq] at hchar
    have hdef := two_deficit_eq F.rep 1 g
    rw [inv_one, one_mul, hchar, sub_self, mul_zero] at hdef
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hdef.symm
    have hρ1 : F.rep.ρ g = 1 := by
      ext i j
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Complex.normSq_nonneg _).mp (houter i (Finset.mem_univ i))
      rw [← F.rep.ρ_one]
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j)))
    exact F.faithful (hρ1.trans F.rep.ρ_one.symm)
  · rintro rfl
    exact charPlaq_one_dim F.rep

/-- **UNB-SC3a (`simplyConnected_faithful_dobrushinClass_coldAt_13728`):**
    Structural ground across simply connected compact simple Lie groups `(G, L)` equipped with any
    faithful unitary carrier `F : FaithfulGaugeCarrier G d` (covering both cyclic-centre families
    and `Spin(4k)` via `spin4kDiracFaithfulCarrier`):
    1. Every closed loop `γ : Path (1 : G) 1` is homotopic to `Path.refl 1`;
    2. `0 < killingRatio L` (strictly positive non-abelian Killing curvature);
    3. `F.wilsonPlaq g = d ↔ g = 1` globally on `G` (unique plaquette maximum at `1`);
    4. `ColdAt G (dobrushinWilsonClass G F.continuous_wilsonPlaq d) 13728` holds in `GradedBridgeReduction4D`. -/
theorem simplyConnected_faithful_dobrushinClass_coldAt_13728
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < killingRatio L ∧
    (∀ g : G, F.wilsonPlaq g = (d : ℝ) ↔ g = 1) ∧
    ColdAt G (dobrushinWilsonClass G F.continuous_wilsonPlaq d) 13728 := by
  refine ⟨fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1),
    killingRatio_pos L,
    fun g ↦ faithfulCarrier_wilsonPlaq_eq_dim_iff_one F g,
    ?_⟩
  rintro T ⟨β, hβ0, hβ_hi, rfl⟩
  rw [theoryDefect_wilsonTheory G F.continuous_wilsonPlaq hβ0 13728]
  exact (faithfulCarrier_dobrushin_cold_window G F hβ0 hβ_hi).2 le_rfl

end SimplyConnectedDobrushinAnchor

/-!
## Step 4: Deterministically Rescaled Cube `MeshContraction` Across Faithful Gauge Carriers (`UNB-SC4`)

`faithfulRescaledCubeField` and `faithfulRescaledCubeFam` are defined in
`Aperanton.FaithfulRescaledCubeField4D` directly on `F : FaithfulGaugeCarrier G d`
(requiring zero `subspace_irred` assumption and zero `latVar` denominator) and are re-exported
below under this module's namespace. We prove `MeshContraction`
at physical rate `log(20 / 17) / ℓ`, and extract from `EventuallyUnboundedCold` an explicit continuum
schedule (`β_lat m ≥ m + 1`, `Tendsto β_lat atTop atTop`, `Even (N_lat m)`, `a_lat m → 0`,
`N_lat m * a_lat m → +∞`) obeying `MeshContraction` for both `FaithfulGaugeCarrier` and
`IsCompactConnectedSimpleLieGroup`.
-/

section FaithfulRescaledMeshContraction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)

/-- **UNB-SC4a (`faithfulCarrier_rescaled_cube_meshContraction_of_cold`):**
    `MeshContraction` for `faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat` at physical rate
    `Real.log (20 / 17) / ℓ` and mesh `δ`, requiring ONLY `swapDefect4D G F.wilsonPlaq (β_lat m) (N₀ m)
    ≤ 1 / 80` and `(17 / 20)^(2^(k m)) * |Z_lat m|^p → 0` — with **zero `subspace_irred`** and
    **zero `latVar`** hypotheses! -/
theorem faithfulCarrier_rescaled_cube_meshContraction_of_cold
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (Z_lat : ℕ → ℝ)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G F.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * |Z_lat m| ^ p) atTop (𝓝 0)) :
    MeshContraction (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat)
      (Real.log (20 / 17) / ℓ) δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have hs1_eq : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by rw [hs1_eq]; exact hd_pos
  have habs_s : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    rw [hs1_eq]
    exact abs_charPlaq_le_dim G F.rep u
  intro x n
  obtain ⟨R₁, t₁, hR₁, ht₁, hbd⟩ := exists_chain_bounds x
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ P ∈ x.support, |x P| * ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ∑ P ∈ x.support, P.r := ⟨_, rfl⟩
  refine ⟨fun m ↦ 12 * (B * (1 + |Z_lat m|) ^ n₁) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k m), ?_, ?_⟩
  · have h := (tendsto_one_add_pow_mul hdecay (2 * n₁) 0).const_mul (12 * B ^ 2)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have e1 := pow_mul' (1 + |Z_lat m|) 2 n₁
    rw [pow_zero, mul_one, e1]
    ring
  · have hE1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ t₁ := ha_zero.eventually (eventually_le_nhds ht₁)
    have hE2 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 := ha_zero.eventually (eventually_le_nhds one_pos)
    have hE3 : ∀ᶠ m : ℕ in atTop,
        2 * (2 * R₁ + 4 + (n : ℝ) * δ) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    filter_upwards [hE1, hE2, hE3] with m h1 h2 h3
    obtain ⟨q, hq⟩ := hmesh m
    have ha := ha_pos m
    let M : ℕ := 2 ^ k m * N₀ m
    have hM_pos : 0 < M := Nat.mul_pos (Nat.two_pow_pos (k m)) (hN₀ m)
    haveI : NeZero M := ⟨hM_pos.ne'⟩
    have hT : (n : ℝ) * δ = a_lat m * ((n * q : ℕ) : ℝ) := by
      rw [hq]; push_cast; ring
    let κ : ℝ := fieldMean F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
      (plaqCubeCellField F.wilsonPlaq)
    have hS : faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
        latS F.wilsonPlaq (β_lat m) (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (a_lat m)
          (aff (Z_lat m) κ (plaqCubeCellField F.wilsonPlaq)) := by
      have h0 : faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat m =
          latS F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (aff (Z_lat m) κ (plaqCubeCellField F.wilsonPlaq)) := rfl
      have h1_side := latS_congr_sides F.wilsonPlaq (β_lat m) (congrArg cube4 (hNlat m))
        (a_lat m) (Z_lat m) κ
      have h2_side := latS_congr_sides F.wilsonPlaq (β_lat m) (cube4_eq_cons4 (2 * M))
        (a_lat m) (Z_lat m) κ
      exact h0.trans (h1_side.trans h2_side)
    have hroom : 2 * R₁ + 4 * a_lat m + ((n * q : ℕ) : ℝ) * a_lat m ≤ (M : ℝ) * a_lat m := by
      have hNc : (N_lat m : ℝ) = 2 * (M : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (hNlat m)
      rw [hNc, hT] at h3
      nlinarith [h3, h2, ha]
    obtain ⟨hD0, hmain⟩ := cons_rung_contraction F.rep (hβ m) (hN₀ m) (hcold m) (k m)
      M rfl ha (Z_lat m) κ x hR₁ hbd (n * q) h1 hroom
    have hκabs : |κ| ≤ 1 := by
      unfold κ fieldMean
      exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G F.continuous_wilsonPlaq
        (β_lat m) (cube4 (N_lat m))
        (continuous_plaqCubeCellField F.continuous_wilsonPlaq 0)
        (fun U ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos 0 U)
    have hcabs : |Z_lat m| ≤ 1 + |Z_lat m| := by linarith
    have hK := winConst_le d (abs_nonneg (Z_lat m)) hcabs hκabs x
    rw [← hB, ← hn₁] at hK
    have hrate := rate_le_exp (hN₀ m) ha (hℓ m) (n * q)
    rw [hS, hT]
    exact rung_to_mesh hD0 hmain hrate (winConst_nonneg d (Z_lat m) κ x) hK (by positivity)

/-- **UNB-SC4b (`eventuallyUnboundedCold_exists_faithful_rescaled_meshContraction`):**
    From `EventuallyUnboundedCold (swapDefect4D G F.wilsonPlaq)`, extracts an explicit continuum
    schedule `(N_lat, a_lat, β_lat)` for ANY `F : FaithfulGaugeCarrier G d` and deterministic `Z_lat`
    satisfying `β_lat m ≥ m + 1` (`Tendsto β_lat atTop atTop`), `Even (N_lat m)`, `a_lat m → 0`,
    `N_lat m * a_lat m → +∞`, and `MeshContraction (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat)
    (Real.log (20 / 17) / ℓ) ℓ`! -/
theorem eventuallyUnboundedCold_exists_faithful_rescaled_meshContraction
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hevc : EventuallyUnboundedCold (swapDefect4D G F.wilsonPlaq))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (Z_lat : ℕ → ℝ) :
    ∃ (N_lat : ℕ → ℕ) (hN_pos : ∀ m, 0 < N_lat m) (a_lat β_lat : ℕ → ℝ),
      letI : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
      (∀ m : ℕ, Even (N_lat m)) ∧
      (∀ m : ℕ, 0 < a_lat m) ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, (m : ℝ) + 1 ≤ β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      MeshContraction (faithfulRescaledCubeFam F N_lat a_lat β_lat Z_lat)
        (Real.log (20 / 17) / ℓ) ℓ := by
  have hunb := (eventuallyUnboundedCold_iff_unboundedCold _).mp hevc
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  -- At each rung `m`, choose `β_m ≥ m + 1` and a cold box `N₀_m ≥ m + 1` via `far_of_laws`.
  have hex_rung : ∀ m : ℕ, ∃ (β : ℝ) (N₀ : ℕ),
      (m : ℝ) + 1 ≤ β ∧ m + 1 ≤ N₀ ∧ swapDefect4D G F.wilsonPlaq β N₀ ≤ 1 / 80 := by
    intro m
    obtain ⟨β, hβm, N, hN, hcold⟩ := hunb ((m : ℝ) + 1)
    let N₀ : ℕ := max (32 * N) (m + 1)
    have h32 : 32 * N ≤ N₀ := le_max_left _ _
    have hm1 : m + 1 ≤ N₀ := le_max_right _ _
    have hcold0 : swapDefect4D G F.wilsonPlaq β N₀ ≤ 1 / 80 := by
      rw [hplaq] at hcold ⊢
      exact (far_of_laws (interfaceICrit_swapDefect4D_char G F.rep)
        (enlargementLaws_swapDefect4D_char F.rep) β hN hcold h32).1.trans hcold
    exact ⟨β, N₀, hβm, hm1, hcold0⟩
  choose β_lat N₀ hβ_ge hN₀_ge hcold using hex_rung
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings Z_lat
  obtain ⟨hk_top, hdecay⟩ := hK₀ K₀ (fun _ ↦ le_rfl)
  let N_lat : ℕ → ℕ := fun m ↦ 2 * (2 ^ K₀ m * N₀ m)
  let a_lat : ℕ → ℝ := fun m ↦ ℓ / (N₀ m : ℝ)
  have hN₀_pos : ∀ m : ℕ, 0 < N₀ m := fun m ↦ lt_of_lt_of_le (Nat.succ_pos m) (hN₀_ge m)
  have hN_pos : ∀ m : ℕ, 0 < N_lat m :=
    fun m ↦ Nat.mul_pos two_pos (Nat.mul_pos (Nat.two_pow_pos (K₀ m)) (hN₀_pos m))
  haveI : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
  have hN₀_top : Tendsto N₀ atTop atTop :=
    tendsto_atTop_mono (fun m ↦ le_trans (Nat.le_succ m) (hN₀_ge m)) tendsto_id
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ boxSpacing_pos hℓ (hN₀_pos m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := boxSpacing_tendsto ℓ hN₀_top
  have hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop :=
    boxIR hℓ hN₀_pos hk_top (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hβ_pos : ∀ m : ℕ, 0 < β_lat m := fun m ↦ lt_of_lt_of_le (by positivity) (hβ_ge m)
  have hβ_top : Tendsto β_lat atTop atTop :=
    tendsto_atTop_mono hβ_ge
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hside : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ :=
    fun m ↦ (boxSide_mul ℓ (hN₀_pos m)).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ = a_lat m * (q : ℝ) :=
    fun m ↦ ⟨N₀ m, boxMesh ℓ (hN₀_pos m)⟩
  have hN_even : ∀ m : ℕ, Even (N_lat m) :=
    fun m ↦ ⟨2 ^ K₀ m * N₀ m, by dsimp [N_lat]; ring⟩
  refine ⟨N_lat, hN_pos, a_lat, β_lat, hN_even, ha_pos, ha_zero, hIR, hβ_ge, hβ_top, ?_⟩
  exact faithfulCarrier_rescaled_cube_meshContraction_of_cold F N_lat a_lat ha_pos ha_zero hIR
    β_lat hβ_pos Z_lat K₀ N₀ hN₀_pos (fun _ ↦ rfl) hcold hside hmesh hdecay

/-- **UNB-SC4c (`eventuallyUnboundedCold_exists_simple_rescaled_meshContraction`):**
    Companion continuum schedule extraction for `rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat`
    on any `(G, L : IsCompactConnectedSimpleLieGroup G)`. -/
theorem eventuallyUnboundedCold_exists_simple_rescaled_meshContraction
    (L : IsCompactConnectedSimpleLieGroup G)
    (hevc : EventuallyUnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (Z_lat : ℕ → ℝ) :
    ∃ (N_lat : ℕ → ℕ) (hN_pos : ∀ m, 0 < N_lat m) (a_lat β_lat : ℕ → ℝ),
      letI : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
      (∀ m : ℕ, Even (N_lat m)) ∧
      (∀ m : ℕ, 0 < a_lat m) ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, (m : ℝ) + 1 ≤ β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      MeshContraction (rescaledCubeFam L.carrier N_lat a_lat β_lat Z_lat)
        (Real.log (20 / 17) / ℓ) ℓ := by
  have hunb := (eventuallyUnboundedCold_iff_unboundedCold _).mp hevc
  have hex_rung : ∀ m : ℕ, ∃ (β : ℝ) (N₀ : ℕ),
      (m : ℝ) + 1 ≤ β ∧ m + 1 ≤ N₀ ∧ swapDefect4D G L.carrier.wilsonPlaq β N₀ ≤ 1 / 80 := by
    intro m
    obtain ⟨β, hβm, N, hN, hcold⟩ := hunb ((m : ℝ) + 1)
    let N₀ : ℕ := max (32 * N) (m + 1)
    have h32 : 32 * N ≤ N₀ := le_max_left _ _
    have hm1 : m + 1 ≤ N₀ := le_max_right _ _
    have hcold0 : swapDefect4D G L.carrier.wilsonPlaq β N₀ ≤ 1 / 80 :=
      (carrier_far L.carrier β hN hcold h32).1.trans hcold
    exact ⟨β, N₀, hβm, hm1, hcold0⟩
  choose β_lat N₀ hβ_ge hN₀_ge hcold using hex_rung
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings Z_lat
  obtain ⟨hk_top, hdecay⟩ := hK₀ K₀ (fun _ ↦ le_rfl)
  let N_lat : ℕ → ℕ := fun m ↦ 2 * (2 ^ K₀ m * N₀ m)
  let a_lat : ℕ → ℝ := fun m ↦ ℓ / (N₀ m : ℝ)
  have hN₀_pos : ∀ m : ℕ, 0 < N₀ m := fun m ↦ lt_of_lt_of_le (Nat.succ_pos m) (hN₀_ge m)
  have hN_pos : ∀ m : ℕ, 0 < N_lat m :=
    fun m ↦ Nat.mul_pos two_pos (Nat.mul_pos (Nat.two_pow_pos (K₀ m)) (hN₀_pos m))
  haveI : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos m).ne'⟩
  have hN₀_top : Tendsto N₀ atTop atTop :=
    tendsto_atTop_mono (fun m ↦ le_trans (Nat.le_succ m) (hN₀_ge m)) tendsto_id
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ boxSpacing_pos hℓ (hN₀_pos m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := boxSpacing_tendsto ℓ hN₀_top
  have hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop :=
    boxIR hℓ hN₀_pos hk_top (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hβ_pos : ∀ m : ℕ, 0 < β_lat m := fun m ↦ lt_of_lt_of_le (by positivity) (hβ_ge m)
  have hβ_top : Tendsto β_lat atTop atTop :=
    tendsto_atTop_mono hβ_ge
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hside : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ :=
    fun m ↦ (boxSide_mul ℓ (hN₀_pos m)).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ = a_lat m * (q : ℝ) :=
    fun m ↦ ⟨N₀ m, boxMesh ℓ (hN₀_pos m)⟩
  have hN_even : ∀ m : ℕ, Even (N_lat m) :=
    fun m ↦ ⟨2 ^ K₀ m * N₀ m, by dsimp [N_lat]; ring⟩
  refine ⟨N_lat, hN_pos, a_lat, β_lat, hN_even, ha_pos, ha_zero, hIR, hβ_ge, hβ_top, ?_⟩
  exact rescaled_cube_meshContraction_of_cold L.carrier N_lat a_lat ha_pos ha_zero hIR
    β_lat hβ_pos Z_lat K₀ N₀ hN₀_pos (fun _ ↦ rfl) hcold hside hmesh hdecay

end FaithfulRescaledMeshContraction

end

end Aperanton.EventuallyUnboundedColdSimplyConnected4D

#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.eventuallyUnboundedCold_iff_unboundedCold
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.faithfulCarrier_cold_from_some_side_on_of_eventuallyUnboundedCold
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.simple_cold_from_some_side_on_of_eventuallyUnboundedCold
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.periodic_torus_su2Twists_card_and_log8_obstruction
#print axioms Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.continuous_wilsonPlaq
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.simplyConnected_faithful_dobrushinClass_coldAt_13728
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.faithfulCarrier_rescaled_cube_meshContraction_of_cold
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.eventuallyUnboundedCold_exists_faithful_rescaled_meshContraction
#print axioms Aperanton.EventuallyUnboundedColdSimplyConnected4D.eventuallyUnboundedCold_exists_simple_rescaled_meshContraction
