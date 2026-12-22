import Aperanton.PositiveTimeMillennium4D
import Aperanton.TwoWallsToClayMillenniumAtTheWilsonComparison4D
import Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
import Aperanton.LatticeSchwingerO4

/-!
# The positive-time cold route and the Wilson law

Transport the cold chain, including its actual summable error and all
couplings, to the positive-time formulation. Define its lattice input
on a connected faithful carrier using the Wilson integral for the real
and imaginary parts of the full product. On real fields this is the
existing lattice Schwinger distribution. All lattice sizes on a cold
chain are positive. The declaration of the lattice input also takes
the index zero, where we explicitly use the period-one extension.

The two-loop trace test and the separated-patch criterion each supply
the first hypothesis of the positive-time assembly. Its correlator
witness is kept separate throughout.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D
  (faithfulOneLoopSlope_pos comparison_double_le_sixtyeight)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (lowTrace wall1_of_low)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.SeparatedPatchComparisonOnTheActualHalfAndFullWilsonBoxes4D
  (criterion low_of_criterion)
open Aperanton.Peristrophe (cube4 idxSite cellIdx ymExpect4D_const)
open Aperanton.PositiveTimeMillennium4D
  (LocalGaugeField4D OffDiagSchwartzSubmodule SpacetimeN LinkConfig Torus4D)

namespace Aperanton.ThePositiveTimeCriterionAtTheActualWilsonComparison4D

set_option synthInstance.maxSize 512

section Chain

variable {A : ℝ → ℕ → ℝ} {c : ℝ}

def toPositive (x : TwoWallsToClayMillennium4D.SummableTwoLoopColdChain A c) :
    PositiveTimeMillennium4D.SummableTwoLoopColdChain A c where
  M := x.M
  hM := x.hM
  y := x.y
  err := x.err
  herr_nn := x.herr_nn
  herr_sum := x.herr_sum
  hy_ge := x.hy_ge
  hcold := x.hcold
  hstep := x.hstep
  hy_top := x.hy_top

def ofPositive (x : PositiveTimeMillennium4D.SummableTwoLoopColdChain A c) :
    TwoWallsToClayMillennium4D.SummableTwoLoopColdChain A c where
  M := x.M
  hM := x.hM
  y := x.y
  err := x.err
  herr_nn := x.herr_nn
  herr_sum := x.herr_sum
  hy_ge := x.hy_ge
  hcold := x.hcold
  hstep := x.hstep
  hy_top := x.hy_top

def sameChain : TwoWallsToClayMillennium4D.SummableTwoLoopColdChain A c ≃
    PositiveTimeMillennium4D.SummableTwoLoopColdChain A c where
  toFun := toPositive
  invFun := ofPositive
  left_inv _ := rfl
  right_inv _ := rfl

theorem wall1_equivalent (hc : 0 < c) :
    TwoWallsToClayMillennium4D.Wall1ColdRoute4D A c ↔
      PositiveTimeMillennium4D.Wall1ColdRoute4D A c := by
  constructor
  · intro h
    obtain ⟨x⟩ := TwoWallsToClayMillennium4D.coldChain_of_wall1 hc h
    exact .from_summable_cold_chain ⟨toPositive x⟩
  intro h
  obtain ⟨x⟩ := PositiveTimeMillennium4D.coldChain_of_wall1 hc h
  exact .from_summable_cold_chain ⟨ofPositive x⟩

theorem every_volume_positive (x : PositiveTimeMillennium4D.SummableTwoLoopColdChain A c)
    (i k : ℕ) : 0 < 2 ^ k * (2 ^ i * x.M) := by
  have hx : 0 < x.M := x.hM
  positivity

end Chain

section Fields

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

def expectation (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L]
    (f : LinkConfig G L → ℂ) :=
  Complex.mk (ymExpect4D G s β (cube4 L) (fun U ↦ (f U).re))
    (ymExpect4D G s β (cube4 L) (fun U ↦ (f U).im))

theorem expectation_const {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ)
    [NeZero L] (c : ℂ) : expectation s β L (fun _ ↦ c) = c := by
  rw [expectation,ymExpect4D_const hs,ymExpect4D_const hs]

theorem expectation_real {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ)
    [NeZero L] (f : LinkConfig G L → ℝ) :
    expectation s β L (fun U ↦ (f U : ℂ)) =
      (ymExpect4D G s β (cube4 L) f : ℂ) := by
  simp only [expectation,Complex.ofReal_re,Complex.ofReal_im,ymExpect4D_const hs]
  rfl

def corr (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ) {r : ℕ}
    (φ : LocalGaugeField4D G L r) (n : ℕ) (x : SpacetimeN n) :=
  expectation s β L (fun U ↦ ∏ i : Fin n, φ.val (idxSite (cube4 L) (cellIdx a n x i)) U)

theorem wilson_product_integrable {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] {r : ℕ} (φ : LocalGaugeField4D G L r) (n : ℕ) (σ : Fin n → Torus4D L) :
    let f : LinkConfig G L → ℂ := fun U ↦ ∏ i : Fin n, φ.val (σ i) U
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * (f U).re) (linkHaar4D G (cube4 L)) ∧
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * (f U).im) (linkHaar4D G (cube4 L)) := by
  intro f
  have hf : Continuous f := continuous_finsetProd _ fun i _ ↦ φ.hcont (σ i)
  exact ⟨Peristrophe.integrable_wB_mul hs β (Complex.continuous_re.comp hf),
    Peristrophe.integrable_wB_mul hs β (Complex.continuous_im.comp hf)⟩

omit [T2Space G] [SecondCountableTopology G] in
theorem schwinger_integrable (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ)
    {r : ℕ} (φ : LocalGaugeField4D G L r) (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    Integrable (fun x ↦ H.1 x * corr s β L a φ n x) := by
  let v (σ : Fin n → Torus4D L) := expectation s β L
    (fun U ↦ ∏ i : Fin n, φ.val (σ i) U)
  have hm : Measurable (fun k : Fin n → Fin 4 → ℤ ↦ v (fun i ↦ idxSite (cube4 L) (k i))) :=
    measurable_of_countable _
  have h : Measurable (corr s β L a φ n) := hm.comp (Peristrophe.measurable_cellIdx a n)
  refine (H.1.integrable (μ := volume)).mul_bdd (c := ∑ σ, ‖v σ‖) h.aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  let σ : Fin n → Torus4D L := fun i ↦ idxSite (cube4 L) (cellIdx a n x i)
  exact Finset.single_le_sum (f := fun u ↦ ‖v u‖) (fun u _ ↦ norm_nonneg _) (Finset.mem_univ σ)

theorem corr_const {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ)
    {r : ℕ} (φ : LocalGaugeField4D G L r) {c : ℂ} (h : ∀ x U, φ.val x U = c)
    (n : ℕ) (x : SpacetimeN n) : corr s β L a φ n x = c ^ n := by
  let σ : Fin n → Torus4D L := fun i ↦ idxSite (cube4 L) (cellIdx a n x i)
  change expectation s β L (fun U ↦ ∏ i : Fin n, φ.val (σ i) U) = _
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,expectation_const hs]

/-- The zero size is absent from every positive-time chain. For that formal
index evaluate on links extended periodically from a single lattice cell. -/
def periodOne (s : G → ℝ) (β : ℝ) {r : ℕ} (φ : LocalGaugeField4D G 0 r) (n : ℕ) :=
  expectation s β 1 (fun U ↦ (φ.val 0 (fun e ↦ U (0,e.2))) ^ n)

def schwinger (s : G → ℝ) (β : ℝ) (L : ℕ) (a : ℝ) {r : ℕ}
    (φ : LocalGaugeField4D G L r) (n : ℕ) (H : OffDiagSchwartzSubmodule n) : ℂ :=
  if h : L = 0 then periodOne s β (h ▸ φ) n * ∫ x, H.1 x else
    let _ : NeZero L := ⟨h⟩
    ∫ x, H.1 x * corr s β L a φ n x

omit [T2Space G] [SecondCountableTopology G] in
theorem positive_size (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ)
    {r : ℕ} (φ : LocalGaugeField4D G L r) (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    schwinger s β L a φ n H = ∫ x, H.1 x * corr s β L a φ n x := by
  simp only [schwinger,NeZero.ne L,↓reduceDIte]

theorem schwinger_const {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) (a : ℝ)
    {r : ℕ} (φ : LocalGaugeField4D G L r) (c : ℂ) (h : ∀ x U, φ.val x U = c)
    (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    schwinger s β L a φ n H = c ^ n * ∫ x, H.1 x := by
  by_cases hL : L = 0
  · subst L
    simp only [schwinger,↓reduceDIte,periodOne,h,expectation_const hs]
  let _ : NeZero L := ⟨hL⟩
  rw [positive_size]
  simp_rw [corr_const hs β L a φ h]
  rw [integral_mul_const,mul_comm]

theorem agrees_on_real_fields {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (L : ℕ) [NeZero L] (a : ℝ) {r : ℕ} (φ : LocalGaugeField4D G L r)
    (f : Torus4D L → LinkConfig G L → ℝ) (hf : ∀ x U, φ.val x U = (f x U : ℂ))
    (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    schwinger s β L a φ n H = Peristrophe.latticeSchwinger s β (cube4 L) a f n H.1 := by
  refine (positive_size s β L a φ n H).trans (Eq.trans ?_
    (Peristrophe.latticeSchwinger_apply_siteCorr s β (cube4 L) a f n H.1).symm)
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  let σ : Fin n → Torus4D L := fun i ↦ idxSite (cube4 L) (cellIdx a n x i)
  refine congrArg (H.1 x * ·) ?_
  change expectation s β L (fun U ↦ ∏ i : Fin n, φ.val (σ i) U) = _
  simp only [hf,← Complex.ofReal_prod,expectation_real hs]
  rfl

end Fields

section Wilson

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

private theorem noncomm {G : Type} [Group G] (h : ¬ ∀ g k : G, g * k = k * g) :
    ∃ g k : G, g * k ≠ k * g := by
  by_contra! hn
  exact h hn

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem infinite_of_connected (F : FaithfulGaugeCarrier G d) (hc : ConnectedSpace G) :
    Infinite G := by
  let _ := hc
  by_contra h
  let _ : Finite G := not_infinite_iff_finite.mp h
  have hs : Subsingleton G := subsingleton_of_preconnected_totallyDisconnected
  exact F.not_mul_comm (fun _ _ ↦ hs.elim _ _)

def wilson (F : FaithfulGaugeCarrier G d) (hc : ConnectedSpace G) :
    PositiveTimeMillennium4D.CompactSimpleGaugeData4D G where
  dimG := Module.finrank ℝ F.lieAlg
  hdimG := F.hLie_dim
  c_R := F.c_R
  hc_R := F.hc_R_pos
  hnonabelian := noncomm F.not_mul_comm
  hinfinite := infinite_of_connected F hc
  wilsonPlaq := F.wilsonPlaq
  hwilsonPlaq_cont := continuous_charPlaq G F.rep
  hwilsonPlaq_conj := fun g h ↦ charPlaq_conj G F.rep h g
  swapDefect := swapDefect4D G F.wilsonPlaq
  hswap_nn := fun β N ↦ (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N
  hswap_double68 := comparison_double_le_sixtyeight F
  latticeSchwinger := fun β L a {_} φ n H ↦ schwinger F.wilsonPlaq β L a φ n H
  hlattice_const := fun β L a {_} φ c h n H ↦
    schwinger_const (continuous_charPlaq G F.rep) β L a φ c h n H

variable (F : FaithfulGaugeCarrier G d) (hc : ConnectedSpace G)

theorem actual_comparison :
    (wilson F hc).swapDefect = swapDefect4D G F.wilsonPlaq := rfl

theorem actual_slope :
    PositiveTimeMillennium4D.oneLoopSlope (wilson F hc).c_R = faithfulOneLoopSlope F := rfl

theorem actual_schwinger (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ) {r : ℕ}
    (φ : LocalGaugeField4D G L r) (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    (wilson F hc).latticeSchwinger β L a φ n H =
      ∫ x, H.1 x * corr F.wilsonPlaq β L a φ n x :=
  positive_size F.wilsonPlaq β L a φ n H

theorem actual_real_schwinger (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ) {r : ℕ}
    (φ : LocalGaugeField4D G L r) (f : Torus4D L → LinkConfig G L → ℝ)
    (hf : ∀ x U, φ.val x U = (f x U : ℂ)) (n : ℕ) (H : OffDiagSchwartzSubmodule n) :
    (wilson F hc).latticeSchwinger β L a φ n H =
      Peristrophe.latticeSchwinger F.wilsonPlaq β (cube4 L) a f n H.1 :=
  agrees_on_real_fields (continuous_charPlaq G F.rep) β L a φ f hf n H

theorem wall1_iff_sequence :
    PositiveTimeMillennium4D.Wall1ColdRoute4D (wilson F hc).swapDefect
      (PositiveTimeMillennium4D.oneLoopSlope (wilson F hc).c_R) ↔
      ∃ M, ColdSequenceWithSummableTwoLoopSteps F M := by
  rw [actual_comparison,actual_slope,← wall1_equivalent (faithfulOneLoopSlope_pos F)]
  exact TwoWallsToClayMillenniumAtTheWilsonComparison4D.wall1_iff_exists_coldSequence F

end Wilson

section SU2

abbrev concrete :=
  wilson su2F ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.connected

theorem positive_wall1_of_low (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94) :
    PositiveTimeMillennium4D.Wall1ColdRoute4D concrete.swapDefect
      (PositiveTimeMillennium4D.oneLoopSlope concrete.c_R) :=
  (wall1_equivalent (faithfulOneLoopSlope_pos su2F)).mp (wall1_of_low M h)

theorem positive_wall1_of_cover (M : ℕ) [NeZero M] (h : criterion M) :
    PositiveTimeMillennium4D.Wall1ColdRoute4D concrete.swapDefect
      (PositiveTimeMillennium4D.oneLoopSlope concrete.c_R) :=
  positive_wall1_of_low M (low_of_criterion M h)

theorem from_low_and_correlators (M : ℕ) [NeZero M]
    (h : ∀ᶠ j in atTop, ∃ t ∈ band j, lowTrace M j t ≤ 1 + 1 / 94)
    (w : PositiveTimeMillennium4D.Wall2GroundedCorrelatorControl4D SU2Group concrete) :
    ∃ (ℓ : ℝ) (T : PositiveTimeMillennium4D.ClayMillenniumYangMills4D SU2Group concrete),
      0 < ℓ ∧ 0 < T.Δ ∧ Real.log (20 / 17) / ℓ ≤ T.Δ ∧
        T.Δ ≤ Real.log (T.B_exc / T.ε_exc) / T.t₀ := by
  obtain ⟨ℓ,T,_,hℓ,hd,hl,hu,_⟩ :=
    PositiveTimeMillennium4D.two_walls_imply_clay_millennium_yang_mills_4D
      SU2Group concrete (positive_wall1_of_low M h) w
  exact ⟨ℓ,T,hℓ,hd,hl,hu⟩

end SU2

end Aperanton.ThePositiveTimeCriterionAtTheActualWilsonComparison4D
