/-
  Aperanton.ColdBoxesAlongTheOutsideCouplingsAreColdBoxesAtUnboundedCouplings4D
  The premise of the bridge, cold boxes along the couplings of the outside statement, gives the
  library's cold boxes at unbounded couplings for SU(2).
-/
import Aperanton.ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option autoImplicit false

/-!
# Cold boxes along the outside couplings are cold boxes at unbounded couplings

## What it binds
`ColdAlong`, `OutsideLimitData` and the statement on asymptotic freedom in the library's units
(root 1270); `UnboundedCold` (cold boxes at unbounded couplings); the swap defect of SU(2) on the
carrier of `su2IsCompactConnectedSimpleLieGroup`.

## What it proves
* `AN1` (`outside_couplings_tendsto_atTop`): FROM the clauses of the outside statement for one
  sequence of cutoffs, with `2 ≤ L`: the library's couplings `(g (K j))⁻² / 2` tend to infinity.
* `AN2` (`unboundedCold_of_coldAlong`): FROM the same clauses and `ColdAlong L M g₀ K ℓ`: cold
  boxes of SU(2) at unbounded couplings.
* `AN3` (`unboundedCold_of_outside_statement`): FROM the outside statement of the continuum limit
  of SU(2) and cold boxes of bounded physical side along the couplings of every one of its
  sequences of cutoffs: `UnboundedCold (swapDefect4D SU2Group …)`.

* `AN4` (`coldAlong_of_coldTorus`), `AN5` (`coldTorus_of_coldAlong`), `AN6`
  (`exists_coldAlong_iff_exists_coldTorus`): THE PREMISE ON THE TORI OF THE OUTSIDE STATEMENT.
  `ColdTorus L M g₀ K m₀`: the box whose side is the number of sites `2 L ^ (m₀ + K j)` of the
  torus of physical side `2 L ^ m₀` of the outside statement is cold at the coupling of the
  cutoff `K j`, from some `j` on.  It gives `ColdAlong` at `ℓ = 2 L ^ m₀`; `ColdAlong` at `ℓ`
  gives it at every `m₀` with `32 ℓ ≤ 2 L ^ m₀` (a cold side makes every side from `32` times
  it on cold, root 1265's use of `carrier_far`); for `2 ≤ L` the two premises are equivalent.
* `AN7` (`coldAlong_premise_of_coldTorus_premise`): the premise of the joint statements in
  the form on the tori gives the premise in the form `ColdAlong`.

* `AN8` (`exists_cold_subsequence`), `AN9` (`outsideLimitData_subseq`): THE ANCHOR NEED ONLY
  RECUR.  `FrequentlyColdTorus L M g₀ K m₀`: the torus of physical side `2 L ^ m₀` is cold at
  infinitely many of the cutoffs `K j`.  It gives a subsequence of the cutoffs along which the
  torus is cold at every index; and the clauses of the outside statement for one limit `S` pass
  to every subsequence of its cutoffs, with the same `S`.
* `AN10` (`defect_le_of_coldTorus`): THE DEFECTS VANISH AT LARGE PHYSICAL SIZE.  FROM a cold
  torus of physical side `2 L ^ m₀` and `32 ≤ L ^ r`: the torus of physical side
  `2 L ^ (m₀ + r)` has `40 ·` defect `≤ (1 / 2) ^ (L ^ r / 64)` along the cutoffs.

* `AN11` (`frequentlyColdTorus_of_coldScale`), `AN12`
  (`exists_frequentlyColdTorus_of_coldScale`): THE ANCHOR FROM TWO STATEMENTS WITH ONE SCALE
  FUNCTION.  `ColdScale Φ β₀`: at every coupling `β ≥ β₀` some box of side at most `Φ β` is
  cold.  `TunedWithin Φ L M g₀ K C`: at infinitely many cutoffs `Φ` at the coupling of the cutoff
  is at most `C · L ^ (K j)` sites.  FROM both: the torus of physical side `2 L ^ m₀` is cold at
  infinitely many cutoffs for every `m₀` with `32 C ≤ 2 L ^ m₀`.  The module derives neither
  statement.

## Its use
Root 1264 (`sandwichRoute_of_unboundedCold`) takes cold boxes at unbounded couplings as the
anchor of its Route B at every threshold.  By `AN3` the one premise of the bridge on the gap,
`ColdAlong`, with the outside statement, gives that anchor.

## From which hypotheses
`AN3` has the two hypotheses of root 1270's `OG12`.  The module derives neither.
-/

namespace Aperanton.OutsideAnchor

open Filter Topology
open YangMills YangMills.Wilson
open Aperanton.OutsideGap Aperanton.UnboundedCold
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SwapDefectEnlargement Aperanton.OneColdBoxClusteringRate4D

noncomputable section

/-- **`AN1`.** Along the cutoffs of the outside statement the library's coupling tends to
infinity. -/
theorem outside_couplings_tendsto_atTop (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+)
    (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family)
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) (hL : 2 ≤ (L : ℕ)) :
    Tendsto (fun j => ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2)
      atTop atTop := by
  have hAF := asymptoticFreedom_in_kernel_units L M g₀ K m v S hD
  have hD' := hD
  obtain ⟨hK, -⟩ := hD'
  have hL1 : (1 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast hL
  have hc : 0 < Real.log ((L : ℕ) : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos hL1) (Real.log_pos (by norm_num))
  have hKnat : StrictMono fun j => ((K j : ℕ)) := fun a b hab => by exact_mod_cast hK hab
  have hKtop : Tendsto (fun j => (((K j : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hKnat.tendsto_atTop
  have hx : Tendsto (fun j => (((K j : ℕ) : ℝ)) * (Real.log ((L : ℕ) : ℝ) / Real.log 2))
      atTop atTop := hKtop.atTop_mul_const hc
  have hprod := Filter.Tendsto.pos_mul_atTop Aperanton.Klitys.su2OneLoopStep_pos hAF hx
  refine hprod.congr fun j => ?_
  have hKj : (0 : ℝ) < ((K j : ℕ) : ℝ) := by exact_mod_cast (K j).pos
  have hxj : (((K j : ℕ) : ℝ)) * (Real.log ((L : ℕ) : ℝ) / Real.log 2) ≠ 0 :=
    (mul_pos hKj hc).ne'
  exact div_mul_cancel₀ _ hxj

/-- **`AN2`.** Cold boxes along the couplings of one sequence of cutoffs of the outside statement
are cold boxes at unbounded couplings. -/
theorem unboundedCold_of_coldAlong (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+)
    (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family)
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) (hL : 2 ≤ (L : ℕ)) {ℓ : ℝ}
    (hcold : ColdAlong L M g₀ K ℓ) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  intro B
  have h1 := (outside_couplings_tendsto_atTop L M g₀ K m v S hD hL).eventually_ge_atTop B
  have h2 : ∀ᶠ j in atTop, ∃ N₀ : ℕ, 0 < N₀ ∧ (N₀ : ℝ) ≤ ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N₀ ≤ 1 / 80 := hcold
  obtain ⟨j, hj, N₀, hN₀, -, hc⟩ := (h1.and h2).exists
  exact ⟨_, hj, N₀, hN₀, hc⟩

/-- **`AN3`. THE PREMISE OF THE BRIDGE GIVES THE ANCHOR OF THE LIBRARY.**  FROM the outside
statement of the continuum limit of SU(2) and cold boxes of bounded physical side along the
couplings of every one of its sequences of cutoffs: cold boxes of SU(2) at unbounded
couplings. -/
theorem unboundedCold_of_outside_statement (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  obtain ⟨L₀, h⟩ := outsideLimitData_of_continuumLimitFor hOut
  have hLpos : 0 < 2 * L₀ + 3 := by omega
  have hodd : Odd (((⟨2 * L₀ + 3, hLpos⟩ : ℕ+) : ℕ)) := by
    refine ⟨L₀ + 1, ?_⟩
    change 2 * L₀ + 3 = 2 * (L₀ + 1) + 1
    ring
  have hge : L₀ ≤ ((⟨2 * L₀ + 3, hLpos⟩ : ℕ+) : ℕ) := by
    change L₀ ≤ 2 * L₀ + 3
    omega
  have h2 : 2 ≤ ((⟨2 * L₀ + 3, hLpos⟩ : ℕ+) : ℕ) := by
    change 2 ≤ 2 * L₀ + 3
    omega
  obtain ⟨M, δ, -, hδ, hmain⟩ := h ⟨2 * L₀ + 3, hLpos⟩ hodd hge
  obtain ⟨K, m, v, S, hD⟩ := hmain (δ / 2) ⟨by positivity, by linarith⟩
  have hD' := hD
  obtain ⟨hK, -, -, hIs, -⟩ := hD'
  obtain ⟨ℓ, -, hc⟩ := hCold _ M (δ / 2) K hK hIs
  exact unboundedCold_of_coldAlong _ M (δ / 2) K m v S hD h2 hc

/-! ## The premise on the tori of the outside statement -/

/-- **The premise on a torus of the outside statement.**  The box whose side is the number of
sites of the torus of physical side `2 L ^ m₀` of the outside statement at the cutoff `K j` is
cold at the coupling of that cutoff, from some `j` on. -/
def ColdTorus (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+) (m₀ : ℕ) : Prop :=
  ∀ᶠ j in atTop, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
    (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) (siteCount L m₀ (K j)) ≤ 1 / 80

theorem siteCount_cast (L : ℕ+) (m₀ k : ℕ) :
    ((siteCount L m₀ k : ℕ) : ℝ) = physicalSide L m₀ * ((L : ℕ) : ℝ) ^ k := by
  unfold siteCount physicalSide
  push_cast
  rw [pow_add]
  ring

/-- **`AN4`.** A cold torus of the outside statement gives cold boxes of bounded physical side. -/
theorem coldAlong_of_coldTorus {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+} {m₀ : ℕ}
    (h : ColdTorus L M g₀ K m₀) : ColdAlong L M g₀ K (physicalSide L m₀) := by
  refine h.mono fun j hj => ⟨siteCount L m₀ (K j), ?_, ?_, hj⟩
  · exact Nat.pos_of_ne_zero (NeZero.ne _)
  · rw [siteCount_cast]

/-- **`AN5`.** Cold boxes of physical side at most `ℓ` make the torus of every physical side
`2 L ^ m₀ ≥ 32 ℓ` cold. -/
theorem coldTorus_of_coldAlong {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+} {ℓ : ℝ}
    (h : ColdAlong L M g₀ K ℓ) {m₀ : ℕ} (hm : 32 * ℓ ≤ physicalSide L m₀) :
    ColdTorus L M g₀ K m₀ := by
  have h' : ∀ᶠ j in atTop, ∃ N₀ : ℕ, 0 < N₀ ∧ (N₀ : ℝ) ≤ ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N₀ ≤ 1 / 80 := h
  refine h'.mono fun j hj => ?_
  obtain ⟨N₀, hN₀, hle, hc⟩ := hj
  have hpow : (0 : ℝ) ≤ ((L : ℕ) : ℝ) ^ ((K j : ℕ)) := by positivity
  have hM : 32 * N₀ ≤ siteCount L m₀ (K j) := by
    have h1 : ((32 * N₀ : ℕ) : ℝ) ≤ ((siteCount L m₀ (K j) : ℕ) : ℝ) := by
      rw [siteCount_cast]
      push_cast
      calc (32 : ℝ) * N₀ ≤ 32 * (ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ))) := by linarith
        _ = (32 * ℓ) * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) := by ring
        _ ≤ physicalSide L m₀ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) :=
            mul_le_mul_of_nonneg_right hm hpow
    exact_mod_cast h1
  exact (carrier_far su2GaugeCarrier _ hN₀ hc hM).2.trans (by norm_num)

/-- **`AN6`. THE TWO FORMS OF THE PREMISE ARE EQUIVALENT.**  For `2 ≤ L`: cold boxes of bounded
physical side along the couplings, for some bound, if and only if the torus of some physical side
of the outside statement is cold along the couplings. -/
theorem exists_coldAlong_iff_exists_coldTorus {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+}
    (hL : 2 ≤ (L : ℕ)) :
    (∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) ↔ ∃ m₀ : ℕ, ColdTorus L M g₀ K m₀ := by
  have hL1 : (1 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast hL
  constructor
  · rintro ⟨ℓ, -, h⟩
    obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (16 * ℓ) hL1
    refine ⟨m₀, coldTorus_of_coldAlong h ?_⟩
    unfold physicalSide
    linarith
  · rintro ⟨m₀, h⟩
    refine ⟨physicalSide L m₀, ?_, coldAlong_of_coldTorus h⟩
    unfold physicalSide
    positivity

/-- **`AN7`.** The premise of the joint statements in the form on the tori of the outside
statement gives the premise in the form `ColdAlong`. -/
theorem coldAlong_premise_of_coldTorus_premise
    (hT : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ m₀ : ℕ, ColdTorus L M g₀ K m₀) :
    ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ := by
  intro L M g₀ K hK hIs
  obtain ⟨m₀, h⟩ := hT L M g₀ K hK hIs
  refine ⟨physicalSide L m₀, ?_, coldAlong_of_coldTorus h⟩
  unfold physicalSide
  positivity

/-! ## The anchor at infinitely many cutoffs, and the defects at large physical size -/

/-- **The premise at infinitely many cutoffs.**  The box whose side is the number of sites of the
torus of physical side `2 L ^ m₀` of the outside statement at the cutoff `K j` is cold at the
coupling of that cutoff, for infinitely many `j`. -/
def FrequentlyColdTorus (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+) (m₀ : ℕ) : Prop :=
  ∃ᶠ j in atTop, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
    (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) (siteCount L m₀ (K j)) ≤ 1 / 80

/-- **`AN8`.** A torus that is cold at infinitely many cutoffs is cold at every index of a
subsequence of the cutoffs. -/
theorem exists_cold_subsequence {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+} {m₀ : ℕ}
    (h : FrequentlyColdTorus L M g₀ K m₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ColdTorus L M g₀ (fun i => K (φ i)) m₀ := by
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop h
  exact ⟨φ, hφ, Filter.Eventually.of_forall hP⟩

/-- **`AN9`.** The clauses of the outside statement for one limit pass to every subsequence of
its cutoffs, with the same limit. -/
theorem outsideLimitData_subseq {G : GaugeModel} {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+}
    {v : ℕ → ℕ → ℕ+} {S : WilsonOS.Family} (hD : OutsideLimitData G L M g₀ K m v S)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OutsideLimitData G L M g₀ (fun i => K (φ i)) (fun i => m (φ i)) (fun i => v (φ i)) S := by
  obtain ⟨hK, hm, hv, hIs, hAF, hconv, hrest⟩ := hD
  refine ⟨fun a b hab => hK (hφ hab), hm.comp hφ.tendsto_atTop, fun i => hv (φ i),
    fun i => hIs (φ i), hAF.comp hφ.tendsto_atTop, ?_, hrest⟩
  intro n f hf
  obtain ⟨z, hz1, hz2, hz3⟩ := hconv n f hf
  exact ⟨fun i => z (φ i), fun i => hz1 (φ i), hz2.comp hφ.tendsto_atTop,
    hz3.comp hφ.tendsto_atTop⟩

/-- **`AN10`. THE DEFECTS VANISH AT LARGE PHYSICAL SIZE.**  FROM a cold torus of physical side
`2 L ^ m₀`: the torus of physical side `2 L ^ (m₀ + r)`, with `32 ≤ L ^ r`, has a defect of at
most `(1 / 2) ^ (L ^ r / 64) / 40` along the cutoffs. -/
theorem defect_le_of_coldTorus {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+} {m₀ : ℕ}
    (h : ColdTorus L M g₀ K m₀) {r : ℕ} (hr : 32 ≤ (L : ℕ) ^ r) :
    ∀ᶠ j in atTop, 40 * swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2)
        (siteCount L (m₀ + r) (K j)) ≤ (1 / 2 : ℝ) ^ ((((L : ℕ) ^ r : ℕ) : ℝ) / 64) := by
  refine h.mono fun j hj => ?_
  have hN₀ : 0 < siteCount L m₀ (K j) := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN : siteCount L (m₀ + r) (K j) = (L : ℕ) ^ r * siteCount L m₀ (K j) := by
    unfold siteCount
    ring
  have hfar : 32 * siteCount L m₀ (K j) ≤ siteCount L (m₀ + r) (K j) := by
    rw [hN]
    exact Nat.mul_le_mul_right _ hr
  have h1 := forty_mul_swapDefect4D_le_half_rpow su2GaugeCarrier
    (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) hN₀ hj hfar
  have hne : ((siteCount L m₀ (K j) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  have hexp : ((siteCount L (m₀ + r) (K j) : ℕ) : ℝ) /
      (64 * ((siteCount L m₀ (K j) : ℕ) : ℝ)) = (((L : ℕ) ^ r : ℕ) : ℝ) / 64 := by
    rw [hN]
    push_cast
    field_simp
  rwa [hexp] at h1

/-! ## The anchor from a cold scale and a comparison of the tuned couplings with it -/

/-- **The cold scale.**  At every coupling `β ≥ β₀` some box of side at most `Φ β` is cold. -/
def ColdScale (Φ : ℝ → ℝ) (β₀ : ℝ) : Prop :=
  ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Φ β ∧
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80

/-- **The tuned couplings within the cold scale.**  At infinitely many cutoffs the bound `Φ` of
the cold scale, at the coupling of the cutoff, is at most `C · L ^ (K j)` sites: at most `C` in
the units of the outside statement. -/
def TunedWithin (Φ : ℝ → ℝ) (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+) (C : ℝ) : Prop :=
  ∃ᶠ j in atTop, Φ (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) ≤
    C * ((L : ℕ) : ℝ) ^ ((K j : ℕ))

/-- **`AN11`. THE ANCHOR FROM THE TWO STATEMENTS.**  FROM a cold scale `Φ` above `β₀`, the
tuned couplings within it at infinitely many cutoffs, and the couplings above `β₀` from some
cutoff on: the torus of every physical side `2 L ^ m₀ ≥ 32 C` is cold at infinitely many
cutoffs. -/
theorem frequentlyColdTorus_of_coldScale {L M : ℕ+} {g₀ : ℝ} {K : ℕ → ℕ+} {Φ : ℝ → ℝ}
    {β₀ C : ℝ} (hscale : ColdScale Φ β₀) (htuned : TunedWithin Φ L M g₀ K C)
    (hlarge : ∀ᶠ j in atTop,
      β₀ ≤ ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2)
    {m₀ : ℕ} (hm : 32 * C ≤ physicalSide L m₀) : FrequentlyColdTorus L M g₀ K m₀ := by
  refine (htuned.and_eventually hlarge).mono fun j hj => ?_
  obtain ⟨hle, hge⟩ := hj
  obtain ⟨N, hN, hNle, hcold⟩ := hscale _ hge
  have hpow : (0 : ℝ) ≤ ((L : ℕ) : ℝ) ^ ((K j : ℕ)) := by positivity
  have hM : 32 * N ≤ siteCount L m₀ (K j) := by
    have h1 : ((32 * N : ℕ) : ℝ) ≤ ((siteCount L m₀ (K j) : ℕ) : ℝ) := by
      rw [siteCount_cast]
      push_cast
      calc (32 : ℝ) * N ≤ 32 * (C * ((L : ℕ) : ℝ) ^ ((K j : ℕ))) := by
            linarith [hNle.trans hle]
        _ = (32 * C) * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) := by ring
        _ ≤ physicalSide L m₀ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) :=
            mul_le_mul_of_nonneg_right hm hpow
    exact_mod_cast h1
  exact (carrier_far su2GaugeCarrier _ hN hcold hM).2.trans (by norm_num)

/-- **`AN12`.**  With `2 ≤ L` and the clauses of the outside statement for one limit, the two
statements give the anchor at some physical side. -/
theorem exists_frequentlyColdTorus_of_coldScale {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+}
    {v : ℕ → ℕ → ℕ+} {S : WilsonOS.Family}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) (hL : 2 ≤ (L : ℕ))
    {Φ : ℝ → ℝ} {β₀ C : ℝ} (hscale : ColdScale Φ β₀) (htuned : TunedWithin Φ L M g₀ K C) :
    ∃ m₀ : ℕ, FrequentlyColdTorus L M g₀ K m₀ := by
  have hL1 : (1 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast hL
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (16 * C) hL1
  have hlarge :=
    (outside_couplings_tendsto_atTop L M g₀ K m v S hD hL).eventually_ge_atTop β₀
  refine ⟨m₀, frequentlyColdTorus_of_coldScale hscale htuned hlarge ?_⟩
  unfold physicalSide
  linarith

end

end Aperanton.OutsideAnchor
