/-
  Probes/UNB/DressedDobrushinColdBase4D/Probe.lean
  Positive verification probe (`K1`–`K6`) for `Aperanton.DressedDobrushinColdBase4D`
  (`DOCS/III-LATTICE-DRESSED-DOBRUSHIN-COLD-BASE-4D-PREREGISTRATION.md` §3.1).
-/
import Aperanton.DressedDobrushinColdBase4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.Probes.UNB.DressedDobrushinColdBase4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D

/-- **K1:** Two-sided `1 × 2` rectangle incidence check (`18` at `cube4 3` vs `15` and boundary `5`
    at `cube4 2`). -/
theorem k1_two_sided_rect_incidence
    (e3 : Link4D (cube4 3)) (e2 : Link4D (cube4 2)) (r2 : Rect1x2_4D (cube4 2)) :
    (Finset.univ.filter (fun r : Rect1x2_4D (cube4 3) ↦ e3 ∈ rectBoundary r)).card = 18 ∧
    (Finset.univ.filter (fun r : Rect1x2_4D (cube4 2) ↦ e2 ∈ rectBoundary r)).card = 15 ∧
    (rectBoundary r2).card = 5 :=
  ⟨card_filter_rectBoundary_eq_18 (fun _ ↦ le_rfl) e3,
   card_filter_rectBoundary_eq_15_cube4_two e2,
   card_rectBoundary_eq_five_cube4_two r2⟩

/-- **K2:** Pure strong-coupling Wilson theory belongs to `DressedTiltColdClass G d 2 512` for all
    `|β| ≤ 1 / (72 * d)`. -/
theorem k2_wilsonTheory_mem_dressedTiltColdClass
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {β : ℝ}
    (hβ : (d : ℝ) * |β| ≤ 1 / 72) :
    GradedBridgeReduction4D.wilsonTheory G (continuous_charPlaq G F.rep) β ∈
      DressedTiltColdClass G d 2 512 :=
  wilsonTheory_mem_dressedTiltColdClass 2 512 (continuous_charPlaq G F.rep)
    (fun g ↦ abs_charPlaq_le_dim G F.rep g) (by linarith)

/-- **K3:** Lüscher–Weisz negative-rectangle witness `(β = 1/144, c_rect = -1/720)` on `SU2Group`
    is cold (`dressedSwapDefect4D ≤ 1 / 80`) at **every** `L ≥ 512` (`L`-independent radius,
    even or odd `L`!). -/
theorem k3_su2_negative_rect_cold_all_L_ge_512
    (L : ℕ) [NeZero L] (hL : 512 ≤ L) :
    dressedSwapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (1 / 144) (-1 / 720) L
      (fun _ ↦ 1 / 640) (fun _ ↦ -1 / 320) ≤ 1 / 80 :=
  su2_dressed_cold_at_512 hL (by norm_num) (by norm_num)
    continuous_const continuous_const
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- **K4:** Reducible chiral Dirac spinor carrier `spin4kDiracFaithfulCarrier 2` (`Spin(8)`,
    `d = 16`)
    is cold at `L = 512` (`513` odd also admitted!). -/
theorem k4_spin8_dirac_cold_at_512_and_513 :
    dressedSwapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
      (1 / 1152) (-1 / 5760) 512 (fun _ ↦ 0) (fun _ ↦ 0) ≤ 1 / 80 ∧
    dressedSwapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
      (1 / 1152) (-1 / 5760) 513 (fun _ ↦ 0) (fun _ ↦ 0) ≤ 1 / 80 :=
  ⟨spin4k_dirac_dressed_cold_at_512 2 le_rfl (by decide) (by norm_num) (by norm_num)
    continuous_const continuous_const (fun _ ↦ by norm_num) (fun _ ↦ by norm_num),
   spin4k_dirac_dressed_cold_at_512 2 le_rfl (by decide) (by norm_num) (by norm_num)
    continuous_const continuous_const (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)⟩

/-- **K5:** `E_8` (`d = 248`) Schur `L²` coldness at `L = 512` reaches `β = 1 / 2976`,
    `c_rect = -1 / 8928`
    (`> 10 ×` wider than supremum tilt `1 / 89280` on `c_rect`!). -/
theorem k5_e8_schur_cold_at_512 :
    dressedSwapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq
      (1 / 2976) (-1 / 8928) 512 (fun _ ↦ 0) (fun _ ↦ 0) ≤ 1 / 80 :=
  e8_schur_dressed_cold_at_512 (by decide) (by norm_num) (by norm_num)
    continuous_const continuous_const (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- **K6:** Direct base-step compatibility with `GradedBridgeReduction4D.coldAt_of_classChain`. -/
theorem k6_classChain_base_weld
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ) (d : ℕ)
    (𝒜 : ℕ → Set (GradedBridgeReduction4D.SideTheory G))
    (h0 : 𝒜 0 = DressedSchurColdClass G d 2 512)
    (J : ℕ)
    (hstep : ∀ m < J, ∀ T ∈ 𝒜 (m + 1), GradedBridgeReduction4D.blockTheory G hs (a m) T ∈ 𝒜 m) :
    let _ : NeZero (2 ^ J * 512) := ⟨by positivity⟩
    GradedBridgeReduction4D.ColdAt G (𝒜 J) (2 ^ J * 512) := by
  have hcold0 : GradedBridgeReduction4D.ColdAt G (𝒜 0) 512 := by
    rw [h0]
    exact coldAt_dressedSchurColdClass le_rfl (by decide) le_rfl
  exact GradedBridgeReduction4D.coldAt_of_classChain G hs a 𝒜 hcold0 J hstep



end Aperanton.Probes.UNB.DressedDobrushinColdBase4D
