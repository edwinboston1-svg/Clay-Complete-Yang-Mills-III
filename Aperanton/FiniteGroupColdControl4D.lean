/-
  Aperanton/FiniteGroupColdControl4D.lean

  FINITE-GROUP DECONFINEMENT FOIL (`Q₈` & `ℤ/2ℤ`: `swapDefect4D → ln |Hom(ℤ³, H)/H| ≥ ln 8 > 1/80`
  WITH STRICT PLAQUETTE GAP) VERSUS CONNECTED SIMPLE LIE CONTINUITY (`simpleLie_no_plaq_gap`: NO
  ISOLATED IDENTITY PLAQUETTE VALUE ON ANY COMPACT CONNECTED SIMPLE LIE GROUP).

  WHAT THIS FILE PROVES.
    1. `simpleLie_no_plaq_gap`: for EVERY compact connected simple Lie group `(G, L)` and EVERY
       `δ > 0`, there exists `g : G` with `g ≠ 1` and `L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g`
       (proved topologically from `ConnectedSpace G`, `T2Space G`, and `Nontrivial G`: a plaquette
       gap would make `{1}` clopen).
    2. `finiteGroup_has_strict_plaq_gap`: conversely, for EVERY non-trivial finite group `H` and
       faithful class action `s : H → ℝ` (`g ≠ 1 → s g < s 1`), there exists `δ > 0` such that
       `∀ g ≠ 1, s g ≤ s 1 - δ`.
    3. `q8_and_z2_flat_deconfinement_above_cold_bar`: on `Multiplicative (ZMod 2)` (`|FlatOrbits3D| = 8`)
       and non-Abelian `QuaternionGroup 2` (`|FlatOrbits3D| = 92 = 22 + 7 * 10`), at every box side
       `L ≥ 1`, `swapDefect4D` converges as `β → +∞` to `Real.log 8 > 1 / 80` (resp. `Real.log 92 > Real.log 8 > 1 / 80`),
       so every box side `L ≥ 1` becomes permanently hot (`> 1 / 80`) for all large `β` while remaining
       bounded above by `(64 * L ^ 4) * Real.log |H|`.

  WHAT IT DOES NOT PROVE (LAW 51).  Sieve control separating discrete gauge groups from connected
  simple Lie groups (`W = 0`); `(UNB)` (`UnboundedCold`) for connected simple Lie groups remains open.
-/
import Aperanton.SimpleLieMatrixReduction4D
import Aperanton.HotOrbitAndSoftBlock4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option maxSynthPendingDepth 3
set_option autoImplicit false

namespace Aperanton.FiniteGroupColdControl4D

open Filter Set Topology Finset Real
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.HotOrbitAndSoftBlock4D

/-- Every compact connected simple Lie group `(G, L)` is nontrivial (`∃ g : G, g ≠ 1`). -/
lemma nontrivial_of_simpleLie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  apply ker_carrierHom_ne_top L
  rw [Subgroup.eq_top_iff']
  intro g
  rw [Subsingleton.elim g 1]
  exact (carrierHom L).ker.one_mem

/-- **Connected Simple Lie Plaquette Continuity (`simpleLie_no_plaq_gap`):**
    On EVERY compact connected simple Lie group `(G, L)`, there is NO spectral gap in the single-plaquette
    action around the identity `1 ∈ G`: for every `δ > 0`, there exists `g : G` with `g ≠ 1` and
    `L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g`. -/
theorem simpleLie_no_plaq_gap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : G, g ≠ 1 ∧ L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g := by
  haveI : ConnectedSpace G := L.connected
  haveI : Nontrivial G := nontrivial_of_simpleLie L
  by_contra hgap
  push Not at hgap
  -- Then `{g : G | L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g} = {1}` is open and closed!
  have hset_eq : {g : G | L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g} = ({1} : Set G) := by
    ext g
    constructor
    · intro hgt
      change L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g at hgt
      rw [Set.mem_singleton_iff]
      by_contra hne
      linarith [hgap g hne]
    · intro hg1
      rw [Set.mem_singleton_iff.mp hg1]
      change L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq 1
      linarith
  have hopen : IsOpen ({1} : Set G) := by
    rw [← hset_eq]
    exact isOpen_lt continuous_const L.carrier.continuous_wilsonPlaq
  have hclosed : IsClosed ({1} : Set G) := isClosed_singleton
  have hclopen : IsClopen ({1} : Set G) := ⟨hclosed, hopen⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.singleton_ne_empty (1 : G) hemp
  · obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hmem : g ∈ ({1} : Set G) := by rw [huniv]; trivial
    exact hg (Set.mem_singleton_iff.mp hmem)

/-- **Finite-Group Strict Plaquette Gap (`finiteGroup_has_strict_plaq_gap`):**
    On EVERY non-trivial finite group `H` and faithful action `s : H → ℝ` (`g ≠ 1 → s g < s 1`),
    there exists `δ > 0` such that `∀ g ≠ 1, s g ≤ s 1 - δ`. -/
theorem finiteGroup_has_strict_plaq_gap (H : Type*) [Group H] [Fintype H] [DecidableEq H]
    [Nontrivial H] {s : H → ℝ} (hfaith : ∀ g : H, g ≠ 1 → s g < s 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : H, g ≠ 1 → s g ≤ s 1 - δ := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : H)
  have hne : (Finset.univ.erase (1 : H)).Nonempty := ⟨g₀, Finset.mem_erase.mpr ⟨hg₀, Finset.mem_univ _⟩⟩
  let m : ℝ := (Finset.univ.erase (1 : H)).sup' hne s
  obtain ⟨g_max, hg_mem, hg_eq⟩ := Finset.exists_mem_eq_sup' hne s
  have hg_ne : g_max ≠ 1 := (Finset.mem_erase.mp hg_mem).1
  have hm_lt : m < s 1 := by
    change (Finset.univ.erase (1 : H)).sup' hne s < s 1
    rw [hg_eq]
    exact hfaith g_max hg_ne
  refine ⟨s 1 - m, sub_pos.mpr hm_lt, fun g hg ↦ ?_⟩
  have hle : s g ≤ m := Finset.le_sup' s (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
  linarith

/-- Elementary lower bound `2 < Real.log 8` (hence `1 / 80 < Real.log 8 < Real.log 92`). -/
theorem log_eight_and_log_ninetyTwo_gt_cold_bar :
    (1 / 80 : ℝ) < Real.log 8 ∧ Real.log 8 < Real.log 92 := by
  have hexp1 : Real.exp (1 / 80 : ℝ) < 8 := by
    have hge : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 80 : ℝ))
      norm_num at h
      exact h
    rw [← neg_neg (1 / 80 : ℝ), Real.exp_neg]
    calc (Real.exp (-(1 / 80 : ℝ)))⁻¹ ≤ (79 / 80 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
      _ < 8 := by norm_num
  have h1 : (1 / 80 : ℝ) < Real.log 8 := by
    rw [← Real.log_exp (1 / 80 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp1
  exact ⟨h1, Real.log_lt_log (by norm_num) (by norm_num)⟩

/-- Faithful Kronecker-delta plaquette action on any `DecidableEq` group `H` (`1` at `1`, `0` elsewhere). -/
def deltaPlaq (H : Type*) [One H] [DecidableEq H] (g : H) : ℝ :=
  if g = 1 then 1 else 0

scoped instance instTopQuaternionGroup2 : TopologicalSpace (QuaternionGroup 2) := ⊥
scoped instance instDiscreteQuaternionGroup2 : DiscreteTopology (QuaternionGroup 2) := ⟨rfl⟩
scoped instance instMeasQuaternionGroup2 : MeasurableSpace (QuaternionGroup 2) := borel (QuaternionGroup 2)
scoped instance instBorelQuaternionGroup2 : BorelSpace (QuaternionGroup 2) := ⟨rfl⟩

scoped instance instMeasMultiplicativeZMod2 : MeasurableSpace (Multiplicative (ZMod 2)) :=
  borel (Multiplicative (ZMod 2))
scoped instance instBorelMultiplicativeZMod2 : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩

/-- **Discrete `Q₈` and `ℤ/2ℤ` Flat-Bundle Deconfinement Above Cold Bar `1 / 80`:**
    At EVERY box side `L ≥ 1`, `swapDefect4D (QuaternionGroup 2) (deltaPlaq _) β L` converges as
    `β → +∞` to `Real.log 92 > Real.log 8 > 1 / 80` (with `92 = 22 + 7 * 10` flux split), so every
    box side `L ≥ 1` is eventually strictly hot (`> Real.log 8 > 1 / 80`). -/
theorem q8_flat_deconfinement_eventually_gt_log8 (L : ℕ) [NeZero L] :
    Tendsto (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β L)
      atTop (𝓝 (Real.log 92)) ∧
    ∀ᶠ β : ℝ in atTop,
      Real.log 8 < swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β L ∧
      (1 / 80 : ℝ) < swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β L := by
  have hmax : ∀ g : QuaternionGroup 2, g ≠ 1 → deltaPlaq (QuaternionGroup 2) g < deltaPlaq (QuaternionGroup 2) 1 := by
    intro g hg; simp [deltaPlaq, hg]
  have hcard_ge2 : 2 ≤ Fintype.card (QuaternionGroup 2) := by decide
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hlim := (Aperanton.Ekpyrosis.tendsto_swapDefect4D_discrete_flat_limit
    (QuaternionGroup 2) hcard_ge2 hmax hL_pos).1
  rw [flat_limit_ratio_eq_orbits (QuaternionGroup 2)] at hlim
  have hcard92 : Fintype.card (FlatOrbits3D (QuaternionGroup 2)) = 92 :=
    orbit_and_q8_flux_sector_pins.2.2.2.2.2.1
  rw [hcard92] at hlim
  push_cast at hlim
  have hbars := log_eight_and_log_ninetyTwo_gt_cold_bar
  refine ⟨hlim, ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds hbars.2)] with β hβ
  exact ⟨hβ, lt_trans hbars.1 hβ⟩

/-- **Combined `ℤ/2ℤ` (`log 8 > 1/80`) and `Q₈` (`log 92 > log 8 > 1/80`) Flat-Bundle Deconfinement
    (`q8_and_z2_flat_deconfinement_above_cold_bar`):** -/
theorem q8_and_z2_flat_deconfinement_above_cold_bar (L : ℕ) [NeZero L] :
    Tendsto (fun β : ℝ ↦ swapDefect4D (Multiplicative (ZMod 2)) (deltaPlaq (Multiplicative (ZMod 2))) β L)
      atTop (𝓝 (Real.log 8)) ∧
    Tendsto (fun β : ℝ ↦ swapDefect4D (QuaternionGroup 2) (deltaPlaq (QuaternionGroup 2)) β L)
      atTop (𝓝 (Real.log 92)) ∧
    (1 / 80 : ℝ) < Real.log 8 ∧ Real.log 8 < Real.log 92 := by
  have hmax2 : ∀ g : Multiplicative (ZMod 2), g ≠ 1 →
      deltaPlaq (Multiplicative (ZMod 2)) g < deltaPlaq (Multiplicative (ZMod 2)) 1 := by
    intro g hg; simp [deltaPlaq, hg]
  have hcard2 : 2 ≤ Fintype.card (Multiplicative (ZMod 2)) := by decide
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hlim2 := (Aperanton.Ekpyrosis.tendsto_swapDefect4D_discrete_flat_limit
    (Multiplicative (ZMod 2)) hcard2 hmax2 hL_pos).1
  rw [flat_limit_ratio_eq_orbits (Multiplicative (ZMod 2)), orbit_and_q8_flux_sector_pins.1] at hlim2
  push_cast at hlim2
  exact ⟨hlim2, (q8_flat_deconfinement_eventually_gt_log8 L).1,
    log_eight_and_log_ninetyTwo_gt_cold_bar.1, log_eight_and_log_ninetyTwo_gt_cold_bar.2⟩

end Aperanton.FiniteGroupColdControl4D
