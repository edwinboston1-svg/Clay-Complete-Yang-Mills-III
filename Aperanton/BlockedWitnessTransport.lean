/-
  Aperanton/BlockedWitnessTransport.lean -- THE BLOCKED FIELD OF THE BRIDGE DOES NOT DEPEND ON THE
  GAUGE GROUP.

  The crown weld takes a bundle `NonAbelian4DCrossoverAndBlockedBridge G C`.  Its continuity field
  is a theorem for every group and its hot field is a theorem on SU(2) (`SU2HotWitness`).  This
  module measures the field `blockedOfOrbit`.

  What is proved.
   1. `interfaceIState_congr`: I-STATE reads the defect function only through its values at the
      rungs, `A (β m) (rungN M m)`.
   2. `blockedWitness_transport`: THE BLOCKED WITNESS IS BLIND TO THE GAUGE GROUP.  A witness for a
      carrier `(G, C)` along a coupling sequence `β` is a witness for any other carrier `(G', C')`,
      of any other group, along any sequence `β'` with the same defects at the rungs.  On
      bar-hitting orbits those defects are all `1/80` (`orbit_defects_agree`), so any two orbits
      of one base side qualify: the carrier enters the witness through one constant.
   3. `bridge_transport`: the bridge of one group and one bar-hitting orbit of another give the
      bridge of the other.  The blocked half is carried over unchanged.
   4. `su2_cold_iff_orbit`: on SU(2) a cold schedule with a rate exists iff a bar-hitting orbit
      with a rate exists, at the same base side.
   5. `su2_bridge_iff`: on SU(2) the bundle is inhabited iff there are a base, a spacing, ONE
      bar-hitting orbit and ONE blocked witness along it.

  What follows, and what does not.  The bundle is the conjunction of a statement about the SU(2)
  lattice theory (an orbit with a rate) and a statement in which no gauge group occurs.  So the
  blocked field cannot be where Yang-Mills enters the crown's conclusion, and a reading of the
  bundle as "two inputs of the SU(2) problem" is a count of its unfilled fields, not a reduction
  of the problem.  Nothing here says whether the group-free statement holds, and no datum
  inhabiting it is constructed here.  Two theorems of lane A6 bound what can inhabit it:
  `Peristrophe.interfaceIState_time_period_forces_zero_connected` (an expectation with a time
  period, as every expectation on a torus has, meets the cluster bound of I-STATE at a cold rung
  only with zero reflected variance of that observable) and
  `Peristrophe.blockedWitness_rung_schwinger_slot_invariant` (a witness whose lattice Schwinger
  family is read off site fields on the rung tori has point-independent Schwinger functions).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SU2HotWitness

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace Aperanton.BlockedWitnessTransport

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D

/-- I-STATE reads the defect function only through its values at the rungs. -/
theorem interfaceIState_congr {A A' : ℝ → ℕ → ℝ} {a_UV : ℝ} {β β' : ℕ → ℝ} {M : ℕ}
    (h : ∀ m : ℕ, A (β m) (rungN M m) = A' (β' m) (rungN M m))
    {𝔇 : EuclideanDatum} {evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ} {Ksup : 𝔇.Obs → ℕ → ℝ}
    (I : InterfaceIState A a_UV β M 𝔇 evLat Ksup) :
    InterfaceIState A' a_UV β' M 𝔇 evLat Ksup :=
  ⟨fun x hx m R hc ↦ by
    have hc' : A (β m) (rungN M m) ≤ 1 / 80 := by rw [h m]; exact hc
    have hcl := I.hcluster x hx m R hc'
    rw [h m] at hcl
    exact hcl⟩

/-- The same on a time-axis datum. -/
theorem interfaceStateT_congr {A A' : ℝ → ℕ → ℝ} {a_UV : ℝ} {β β' : ℕ → ℝ} {M : ℕ}
    (h : ∀ m : ℕ, A (β m) (rungN M m) = A' (β' m) (rungN M m))
    {𝔗 : Aperanton.W4Bridge.TimeAxisDatum} {evLat : ℕ → 𝔗.Obs →ₗ[ℝ] ℝ}
    {Ksup : 𝔗.Obs → ℕ → ℝ}
    (I : Aperanton.W4Bridge.InterfaceStateT A a_UV β M 𝔗 evLat Ksup) :
    Aperanton.W4Bridge.InterfaceStateT A' a_UV β' M 𝔗 evLat Ksup :=
  ⟨fun x hx m R hc ↦ by
    have hc' : A (β m) (rungN M m) ≤ 1 / 80 := by rw [h m]; exact hc
    have hcl := I.hcluster x hx m R hc'
    rw [h m] at hcl
    exact hcl⟩

/-- A representation scheme transports along equal defects at the rungs. -/
def representationScheme_congr {A A' : ℝ → ℕ → ℝ} {a_UV : ℝ} {β β' : ℕ → ℝ} {M : ℕ}
    (h : ∀ m : ℕ, A (β m) (rungN M m) = A' (β' m) (rungN M m))
    (S : RepresentationScheme A a_UV β M) : RepresentationScheme A' a_UV β' M where
  l := S.l
  hl_neBot := S.hl_neBot
  hl_atTop := S.hl_atTop
  datum := S.datum
  evLat := S.evLat
  Ksup := S.Ksup
  state := interfaceStateT_congr h S.state
  e1Along := S.e1Along

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
  [MeasurableSpace G'] [BorelSpace G'] {d' : ℕ}

/-- **THE BLOCKED WITNESS IS BLIND TO THE GAUGE GROUP.**  The carrier enters the witness only
    through the defects at the rungs: a witness for `(G, C)` along `β` is a witness for `(G', C')`
    along `β'` whenever the two defects agree at every rung. -/
noncomputable def blockedWitness_transport
    (C : CompactNonAbelianGaugeCarrier G d) (C' : CompactNonAbelianGaugeCarrier G' d')
    {M_UV : ℕ} {a_UV : ℝ} {β β' : ℕ → ℝ}
    (h : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN (2 * M_UV) m) =
      swapDefect4D G' C'.wilsonPlaq (β' m) (rungN (2 * M_UV) m))
    (W : BlockedContinuumLimitWitness G C M_UV a_UV β) :
    BlockedContinuumLimitWitness G' C' M_UV a_UV β' where
  datum := W.datum
  evLat := W.evLat
  Ksup := W.Ksup
  I_STATE := interfaceIState_congr h W.I_STATE
  I_E1 := W.I_E1
  hPosVar := W.hPosVar
  repScheme := representationScheme_congr h W.repScheme
  a_field := W.a_field
  ha_field := W.ha_field
  U4_lat := W.U4_lat
  M0 := W.M0
  c4 := W.c4
  hc4 := W.hc4
  hU4_ceil := W.hU4_ceil
  hU4_lim := W.hU4_lim
  smearObs := W.smearObs
  hSmear_pos := W.hSmear_pos
  hSmear_refl := W.hSmear_refl
  hSmear_rot := W.hSmear_rot
  schwingerLat := W.schwingerLat
  schwinger := W.schwinger
  hSchwinger_zero := W.hSchwinger_zero
  hSchwinger_lat_one := W.hSchwinger_lat_one
  hSchwinger_one := W.hSchwinger_one
  hSchwinger_shift := W.hSchwinger_shift
  hSchwinger_perm := W.hSchwinger_perm
  C_rot := W.C_rot
  hSchwinger_lim := W.hSchwinger_lim
  hSchwinger_rot := W.hSchwinger_rot
  wightman := W.wightman
  hWightman_zero := W.hWightman_zero
  hWightman_one := W.hWightman_one
  hWightman_shift := W.hWightman_shift
  hWightman_lorentz := W.hWightman_lorentz
  hWightman_locality := W.hWightman_locality

/-- Along two bar-hitting orbits of one base side the defects agree at every rung: both are
    `1/80`. -/
theorem orbit_defects_agree {A A' : ℝ → ℕ → ℝ}
    (D : Aperanton.W4Bridge.DirectRung0Weld A) (D' : Aperanton.W4Bridge.DirectRung0Weld A')
    {M : ℕ} (hD : D.M = M) (hD' : D'.M = M) :
    ∀ m : ℕ, A (D.β m) (rungN M m) = A' (D'.β m) (rungN M m) := by
  intro m
  have h1 := D.hbar m
  have h2 := D'.hbar m
  rw [hD] at h1
  rw [hD'] at h2
  rw [h1, h2]

/-- A bar-hitting orbit is a cold schedule whose couplings tend to infinity, at the same base side. -/
def coldOfOrbit {A : ℝ → ℕ → ℝ} (D : Aperanton.W4Bridge.DirectRung0Weld A) : ColdUnbounded A where
  M := D.M
  hM := D.hM
  β_cold := D.β
  hβ_tendsto := D.hβ_tendsto
  hcold := fun m ↦ (D.hbar m).le

/-- **THE BRIDGE OF ONE GROUP AND ONE ORBIT OF ANOTHER GIVE THE BRIDGE OF THE OTHER.**  The
    blocked half of the bundle is carried over unchanged. -/
theorem bridge_transport
    (C : CompactNonAbelianGaugeCarrier G d) (C' : CompactNonAbelianGaugeCarrier G' d')
    (B : NonAbelian4DCrossoverAndBlockedBridge G C)
    (D' : Aperanton.W4Bridge.DirectRung0Weld (swapDefect4D G' C'.wilsonPlaq))
    (hD' : D'.M = 2 * B.M_UV) :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G' C') := by
  obtain ⟨D, hDM, -⟩ :=
    (interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit B.coldUnb B.hDefect_cont
      B.hHot_above).1
  have hD : D.M = 2 * B.M_UV := hDM.trans B.hcoldM
  exact ⟨{
    M_UV := B.M_UV
    hM_UV := B.hM_UV
    a_UV := B.a_UV
    ha_UV := B.ha_UV
    coldUnb := coldOfOrbit D'
    hcoldM := hD'
    hDefect_cont := fun N _ ↦
      Aperanton.Ekpyrosis.continuous_swapDefect4D G' C'.continuous_wilsonPlaq N
    hHot_above := fun m ↦ ⟨D'.β m, le_rfl, (D'.hbar m).ge⟩
    blockedOfOrbit := fun E hE ↦
      blockedWitness_transport C C' (orbit_defects_agree D E hD hE) (B.blockedOfOrbit D hD) }⟩

end Transport

/-! ### On SU(2) -/

local notation "Asu2" =>
  swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq

/-- On SU(2): a cold schedule whose couplings tend to infinity exists iff a bar-hitting orbit whose
    couplings tend to infinity exists, at the same base side.  (Continuity and the hot witness are
    theorems.) -/
theorem su2_cold_iff_orbit (M : ℕ) :
    (∃ c : ColdUnbounded Asu2, c.M = M) ↔
      (∃ D : Aperanton.W4Bridge.DirectRung0Weld Asu2, D.M = M) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨D, hDM, -⟩ :=
      (interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit c
        (fun N _ ↦ Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq N)
        (Aperanton.SU2HotWitness.su2_hot_above_every_sequence c.M c.hM c.β_cold)).1
    exact ⟨D, hDM.trans hc⟩
  · rintro ⟨D, hD⟩
    exact ⟨coldOfOrbit D, hD⟩

/-- On SU(2): the bridge bundle is inhabited iff there are a base, a spacing, ONE bar-hitting
    orbit of that base and ONE blocked witness along it. -/
theorem su2_bridge_iff :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier) ↔
    ∃ (M_UV : ℕ) (a_UV : ℝ), 0 < M_UV ∧ 0 < a_UV ∧
      ∃ D : Aperanton.W4Bridge.DirectRung0Weld Asu2, D.M = 2 * M_UV ∧
        Nonempty (BlockedContinuumLimitWitness SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier M_UV a_UV D.β) := by
  constructor
  · rintro ⟨B⟩
    obtain ⟨D, hDM, -⟩ :=
      (interfaceRungsOrbit2_of_coldUnbounded_and_hot_limit B.coldUnb B.hDefect_cont
        B.hHot_above).1
    have hD : D.M = 2 * B.M_UV := hDM.trans B.hcoldM
    exact ⟨B.M_UV, B.a_UV, B.hM_UV, B.ha_UV, D, hD, ⟨B.blockedOfOrbit D hD⟩⟩
  · rintro ⟨M_UV, a_UV, hM, ha, D, hD, ⟨W⟩⟩
    exact ⟨{
      M_UV := M_UV
      hM_UV := hM
      a_UV := a_UV
      ha_UV := ha
      coldUnb := coldOfOrbit D
      hcoldM := hD
      hDefect_cont := fun N _ ↦
        Aperanton.Ekpyrosis.continuous_swapDefect4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq N
      hHot_above := Aperanton.SU2HotWitness.su2_hot_above_every_sequence
        (coldOfOrbit D).M (coldOfOrbit D).hM (coldOfOrbit D).β_cold
      blockedOfOrbit := fun E hE ↦
        blockedWitness_transport su2IsCompactConnectedSimpleLieGroup.carrier
          su2IsCompactConnectedSimpleLieGroup.carrier (orbit_defects_agree D E hD hE) W }⟩

end Aperanton.BlockedWitnessTransport

#print axioms Aperanton.BlockedWitnessTransport.interfaceIState_congr
#print axioms Aperanton.BlockedWitnessTransport.blockedWitness_transport
#print axioms Aperanton.BlockedWitnessTransport.bridge_transport
#print axioms Aperanton.BlockedWitnessTransport.su2_cold_iff_orbit
#print axioms Aperanton.BlockedWitnessTransport.su2_bridge_iff
