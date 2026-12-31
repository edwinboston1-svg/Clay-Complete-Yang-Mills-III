import Aperanton.MultiChannelGlaserBoostAndOPE4D

set_option linter.style.header false
set_option linter.style.setOption false

/-!
# A Control of `MCTensorSO4System`: a Degenerate System over any Scalar Family that Carries One
  (`Aperanton.MCTensorSO4DegenerateSystemControl4D`, `DSC1`–`DSC4`)

The page: `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C and 9D (staked before this module; 2026-11-28).

Given ANY system `sys : MCTensorSO4System S S_mix θ_sign` with its time-reflection law, this file
builds a second system over the SAME scalar family `S` and the same signs:

* its mixed family `degMix S` is `S n` on the all-scalar channel tuple and `0` on every other
  tuple;
* its sectors are the four dedicated tag sectors of `sys` and no other, so a channel that is not a
  curvature tag has the empty basis decomposition.

- `DSC1` (`boundaryDist_eq_zero_of_toBasis_eq_zero`, `channelState_eq_zero_of_toBasis_eq_zero`):
  in any system, a channel `α` with `sys.toBasis α = 0` has boundary distributions that vanish on
  every tuple holding `α`, and the zero reconstructed state at every test function.
- `DSC2` (`degMix`, `degSys`, `degMix_timeRefl`): the degenerate system and its time-reflection
  law.
- `DSC3` (`degSys_polyChannelState_eq_zero`): in the degenerate system the state of every
  displaced-plaquette channel is zero at every test function.
- `DSC4` (`no_universal_poly_witness`): given one system over `S` with its time-reflection law,
  the statement "for every proper plaquette word some state of its channel is orthogonal to the
  vacuum and not zero", asked of EVERY system over `S`, gives `False`.

WHAT THIS IS FOR. Until 2026-11-28 the excited-channel hypotheses of `MCGS4a`, `MCTA4b`, `MCTW4`
and `MGFW2c`, and the block of the bundle `Layer3BSubExpMGFWardOPEHyp`, were asked of every system
over the limit. `DSC4` refutes that form. They are now asked only of a mixed family that is a
limit of the lattice channel functionals (`IsQuotientMixedLatticeLimitAlong`).

## What this file does not prove

Nothing about Wilson's measure, and nothing about a limit of the lattice: `degMix S` is not shown
to be a limit of lattice functionals, and it is not shown not to be one. No hypothesis of any
route to `ClayCompleteYangMills4D` is proved or refuted here; what is refuted is a FORM of
hypothesis (one asked of every system). The statements hold for every scalar family that carries
a system and bind neither `ymExpect4D` nor `swapDefect4D`: this module is a control of the
soundness of a statement, not a step on an open statement. `(UNB)` is not proved. `hoffB` is not
proved. `hseq` and `hmgf` are not proved. The four-dimensional continuum Yang-Mills mass gap is
not proved.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Aperanton
open Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.OffDiagOSDatum
open Aperanton.LatticeGaugeModel4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

namespace Aperanton.MCTensorSO4DegenerateSystemControl4D

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {θ_sign : FullChannelIdx4D → ℝ}

/-! ## Part 1. A channel with an empty basis decomposition has the zero state -/

/-- **`DSC1`.** A slot whose channel has an empty basis decomposition kills the boundary
    distribution. -/
theorem boundaryDist_eq_zero_of_toBasis_eq_zero
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α : FullChannelIdx4D) (hα : sys.toBasis α = 0)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) (hk : αs k = α)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl) n αs F = 0 := by
  have h := boundaryDist_slot_basis_eq sys (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl) n αs k F
  have hsupp : (sys.toBasis (αs k)).support = ∅ := by
    rw [hk, hα, Finsupp.support_zero]
  rw [h, hsupp, Finset.sum_empty]

/-- **`DSC1`.** The reconstructed state of a channel with an empty basis decomposition is zero. -/
theorem channelState_eq_zero_of_toBasis_eq_zero
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α : FullChannelIdx4D) (hα : sys.toBasis α = 0) (f : SchwartzMap Spacetime4 ℂ) :
    mcGNSChannelState
      (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
      (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) α f = 0 := by
  have h0 : Fin.append (fun k : Fin 1 ↦ ![α] (Fin.rev k)) ![α]
      (Fin.castAdd 1 (0 : Fin 1)) = α := by
    rw [Fin.append_left]
    rfl
  have hin := mcGNSState_inner_general
    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) 1 1 ![α] ![α]
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f)
  rw [boundaryDist_eq_zero_of_toBasis_eq_zero sys hTimeRefl α hα (1 + 1) _
    (Fin.castAdd 1 (0 : Fin 1)) h0] at hin
  exact inner_self_eq_zero.mp hin

/-! ## Part 2. The degenerate family and the four tag sectors -/

/-- The scalar channel. -/
abbrev scCh : FullChannelIdx4D := embedTag4D .scalar0pp

open Classical in
/-- The degenerate mixed family over `S`: `S n` on the all-scalar tuple, `0` elsewhere. -/
noncomputable def degMix (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  fun n αs ↦ if ∀ i, αs i = scCh then S n else 0

lemma degMix_pos {n : ℕ} {αs : Fin n → FullChannelIdx4D} (h : ∀ i, αs i = scCh) :
    degMix S n αs = S n := by
  unfold degMix
  exact ite_eq_left h

lemma degMix_neg {n : ℕ} {αs : Fin n → FullChannelIdx4D} (h : ¬ ∀ i, αs i = scCh) :
    degMix S n αs = 0 := by
  unfold degMix
  exact ite_eq_right h

/-- On an all-scalar tuple the degenerate family is the given family. -/
lemma degMix_eq_mix (sys : MCTensorSO4System S S_mix θ_sign) {n : ℕ}
    {αs : Fin n → FullChannelIdx4D} (h : ∀ i, αs i = scCh) :
    degMix S n αs = S_mix n αs := by
  have hαs : αs = fun _ ↦ scCh := funext h
  rw [degMix_pos h, hαs]
  exact (sys.hScalar_eq n).symm

/-- The sign of the scalar channel is `1`. -/
lemma theta_scCh (sys : MCTensorSO4System S S_mix θ_sign) : θ_sign scCh = 1 :=
  sys.hθ_tag .scalar0pp

/-- The four dedicated sectors. -/
inductive Sec4 : Type
  | sc | ps | st | cq

/-- The sector of the given system that a dedicated sector names. -/
def secOf (sys : MCTensorSO4System S S_mix θ_sign) : Sec4 → sys.SectorIdx
  | .sc => sys.secScalar
  | .ps => sys.secPseudo
  | .st => sys.secStress
  | .cq => sys.secCurv

lemma sigma_scalar (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secScalar) (i : Fin (sys.secDim s)) :
    (⟨s, i⟩ : Σ s : sys.SectorIdx, Fin (sys.secDim s)) = ⟨sys.secScalar, sys.idxScalar⟩ := by
  subst h
  rw [sys.hSecScalar_dim i]

lemma sigma_pseudo (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secPseudo) (i : Fin (sys.secDim s)) :
    (⟨s, i⟩ : Σ s : sys.SectorIdx, Fin (sys.secDim s)) = ⟨sys.secPseudo, sys.idxPseudo⟩ := by
  subst h
  rw [sys.hSecPseudo_dim i]

lemma basis_of_scalar (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secScalar) (i : Fin (sys.secDim s)) :
    sys.basisChan ⟨s, i⟩ = embedTag4D .scalar0pp := by
  rw [sigma_scalar sys h i, sys.hBasis_scalar]

lemma basis_of_pseudo (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secPseudo) (i : Fin (sys.secDim s)) :
    sys.basisChan ⟨s, i⟩ = embedTag4D .pseudoscalar0mp := by
  rw [sigma_pseudo sys h i, sys.hBasis_pseudo]

lemma basis_of_stress (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secStress) (i : Fin (sys.secDim s)) :
    ∃ p : Fin 4 × Fin 4, sys.basisChan ⟨s, i⟩ = embedTag4D (.stress2pp p.1 p.2) := by
  subst h
  exact ⟨sys.equivStress.symm i, by rw [← sys.hBasis_stress, Equiv.apply_symm_apply]⟩

lemma basis_of_curv (sys : MCTensorSO4System S S_mix θ_sign) {s : sys.SectorIdx}
    (h : s = sys.secCurv) (i : Fin (sys.secDim s)) :
    ∃ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      sys.basisChan ⟨s, i⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  subst h
  exact ⟨sys.equivCurv.symm i, by rw [← sys.hBasis_curv, Equiv.apply_symm_apply]⟩

/-- Every basis channel of a dedicated sector is a curvature tag. -/
lemma basis_isTag (sys : MCTensorSO4System S S_mix θ_sign) (s : Sec4)
    (i : Fin (sys.secDim (secOf sys s))) :
    ∃ t : CurvatureChannelTag4D, sys.basisChan ⟨secOf sys s, i⟩ = embedTag4D t := by
  cases s with
  | sc => exact ⟨_, basis_of_scalar sys rfl i⟩
  | ps => exact ⟨_, basis_of_pseudo sys rfl i⟩
  | st => obtain ⟨p, hp⟩ := basis_of_stress sys rfl i; exact ⟨_, hp⟩
  | cq => obtain ⟨p, hp⟩ := basis_of_curv sys rfl i; exact ⟨_, hp⟩

/-- The kind of a curvature tag. -/
def tagKind : CurvatureChannelTag4D → Sec4
  | .scalar0pp => .sc
  | .pseudoscalar0mp => .ps
  | .stress2pp _ _ => .st
  | .curvQuad _ _ _ _ => .cq

/-- The basis channels of a dedicated sector are tags of that sector's kind. -/
lemma basis_tagKind (sys : MCTensorSO4System S S_mix θ_sign) (s : Sec4)
    (i : Fin (sys.secDim (secOf sys s))) :
    ∃ t : CurvatureChannelTag4D,
      sys.basisChan ⟨secOf sys s, i⟩ = embedTag4D t ∧ tagKind t = s := by
  cases s with
  | sc => exact ⟨_, basis_of_scalar sys rfl i, rfl⟩
  | ps => exact ⟨_, basis_of_pseudo sys rfl i, rfl⟩
  | st => obtain ⟨p, hp⟩ := basis_of_stress sys rfl i; exact ⟨_, hp, rfl⟩
  | cq => obtain ⟨p, hp⟩ := basis_of_curv sys rfl i; exact ⟨_, hp, rfl⟩

/-- The basis embedding cut down to the four dedicated sectors. -/
def basisChan4 (sys : MCTensorSO4System S S_mix θ_sign) :
    (Σ s : Sec4, Fin (sys.secDim (secOf sys s))) ↪ FullChannelIdx4D where
  toFun x := sys.basisChan ⟨secOf sys x.1, x.2⟩
  inj' := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h
    change sys.basisChan ⟨secOf sys s, i⟩ = sys.basisChan ⟨secOf sys t, j⟩ at h
    obtain ⟨a, ha, hka⟩ := basis_tagKind sys s i
    obtain ⟨b, hb, hkb⟩ := basis_tagKind sys t j
    have hab : a = b := embedTag4D.injective (ha.symm.trans (h.trans hb))
    have hst : s = t := by rw [← hka, ← hkb, hab]
    subst hst
    have h1 := sys.basisChan.injective h
    have h2 := (Sigma.mk.inj_iff.mp h1).2
    rw [eq_of_heq h2]

lemma basisChan4_apply (sys : MCTensorSO4System S S_mix θ_sign)
    (x : Σ s : Sec4, Fin (sys.secDim (secOf sys s))) :
    basisChan4 sys x = sys.basisChan ⟨secOf sys x.1, x.2⟩ := rfl

lemma basisChan4_scalar (sys : MCTensorSO4System S S_mix θ_sign) :
    basisChan4 sys ⟨Sec4.sc, sys.idxScalar⟩ = scCh := sys.hBasis_scalar

/-- A cut-down basis channel that is the scalar channel is the scalar basis element. -/
lemma eq_scalar_of_basisChan4 (sys : MCTensorSO4System S S_mix θ_sign)
    (u : Σ s : Sec4, Fin (sys.secDim (secOf sys s))) (h : basisChan4 sys u = scCh) :
    u = ⟨Sec4.sc, sys.idxScalar⟩ :=
  (basisChan4 sys).injective (h.trans (basisChan4_scalar sys).symm)

open Classical in
/-- The basis decomposition of the cut-down system: a basis channel is itself, every other
    channel decomposes into nothing. -/
noncomputable def toBasis4 (sys : MCTensorSO4System S S_mix θ_sign) (α : FullChannelIdx4D) :
    (Σ s : Sec4, Fin (sys.secDim (secOf sys s))) →₀ ℝ :=
  if h : ∃ u, basisChan4 sys u = α then Finsupp.single h.choose 1 else 0

lemma toBasis4_of_mem (sys : MCTensorSO4System S S_mix θ_sign) {α : FullChannelIdx4D}
    (h : ∃ u, basisChan4 sys u = α) :
    ∃ u, basisChan4 sys u = α ∧ toBasis4 sys α = Finsupp.single u 1 := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold toBasis4
  split
  · rfl
  · rename_i hn
    exact absurd h hn

lemma toBasis4_of_not_mem (sys : MCTensorSO4System S S_mix θ_sign) {α : FullChannelIdx4D}
    (h : ¬ ∃ u, basisChan4 sys u = α) : toBasis4 sys α = 0 := by
  unfold toBasis4
  split
  · rename_i hy
    exact absurd hy h
  · rfl

/-- A displaced-plaquette channel decomposes into nothing in the cut-down system. -/
lemma toBasis4_poly (sys : MCTensorSO4System S S_mix θ_sign) (w : DisplacedPlaqMonomial4D) :
    toBasis4 sys (embedPoly4D w) = 0 := by
  refine toBasis4_of_not_mem sys ?_
  rintro ⟨⟨s, i⟩, hu⟩
  obtain ⟨t, ht⟩ := basis_isTag sys s i
  rw [basisChan4_apply] at hu
  exact embed4D_pairwise_disjoint.1 t w (ht.symm.trans hu)

/-! ## Part 3. The degenerate system -/

section Build

variable (sys : MCTensorSO4System S S_mix θ_sign)

lemma mcPairChan_allScalar {P Q : MCPChain FullChannelIdx4D}
    (hP : ∀ i, P.2.1 i = scCh) (hQ : ∀ i, Q.2.1 i = scCh) :
    ∀ j, mcPairChan P Q j = scCh := by
  intro j
  unfold mcPairChan
  refine Fin.addCases
    (motive := fun j ↦ Fin.append (fun i : Fin P.1 ↦ P.2.1 (Fin.rev i)) Q.2.1 j = scCh)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [Fin.append_left]
    exact hP _
  · rw [Fin.append_right]
    exact hQ _

lemma mcPairChan_not_allScalar_left {P Q : MCPChain FullChannelIdx4D}
    (hP : ¬ ∀ i, P.2.1 i = scCh) : ¬ ∀ j, mcPairChan P Q j = scCh := by
  intro h
  apply hP
  intro i
  have h1 := h (Fin.castAdd Q.1 (Fin.rev i))
  unfold mcPairChan at h1
  rw [Fin.append_left, Fin.rev_rev] at h1
  exact h1

lemma mcPairChan_not_allScalar_right {P Q : MCPChain FullChannelIdx4D}
    (hQ : ¬ ∀ i, Q.2.1 i = scCh) : ¬ ∀ j, mcPairChan P Q j = scCh := by
  intro h
  apply hQ
  intro i
  have h1 := h (Fin.natAdd P.1 i)
  unfold mcPairChan at h1
  rw [Fin.append_right] at h1
  exact h1

include sys

open Classical in
/-- The reflected pairing of the degenerate family is the pairing of the given family on
    all-scalar chains and `0` on every other pair. -/
lemma mcPairVal_degMix (P Q : MCPChain FullChannelIdx4D) :
    mcPairVal (degMix S) θ_sign P Q =
      if (∀ i, P.2.1 i = scCh) ∧ (∀ i, Q.2.1 i = scCh) then
        mcPairVal S_mix θ_sign P Q else 0 := by
  unfold mcPairVal
  split
  · rename_i h
    rw [degMix_eq_mix sys (mcPairChan_allScalar h.1 h.2)]
  · rename_i h
    have hne : ¬ ∀ j, mcPairChan P Q j = scCh := by
      by_cases hP : ∀ i, P.2.1 i = scCh
      · exact mcPairChan_not_allScalar_right (fun hQ ↦ h ⟨hP, hQ⟩)
      · exact mcPairChan_not_allScalar_left hP
    rw [degMix_neg hne, LinearMap.zero_apply, mul_zero]

/-- Reflection positivity of the degenerate family, from that of the given family. -/
lemma degMix_pos_form {M : ℕ} (C : Fin M → MCPChain FullChannelIdx4D) (c : Fin M → ℂ) :
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (c p) * c q * mcPairVal (degMix S) θ_sign (C p) (C q)).re := by
  classical
  have h := sys.hmc_os.2.2.2.2 C (fun p ↦ if ∀ i, (C p).2.1 i = scCh then c p else 0)
  refine le_of_le_of_eq h (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [mcPairVal_degMix sys]
  by_cases hp : ∀ i, (C p).2.1 i = scCh
  · by_cases hq : ∀ i, (C q).2.1 i = scCh
    · simp only [hp, hq, implies_true, and_self, ite_true]
    · simp only [hp, hq, implies_true, and_false, ite_true, ite_false, mul_zero, zero_mul]
  · simp only [hp, false_and, ite_false, star_zero, mul_zero, zero_mul]

/-- The five Euclidean laws of the degenerate family. -/
lemma degMix_os : MCOffDiagOSHyp (degMix S) θ_sign := by
  refine ⟨sys.hmc_os.1, ?_, ?_, ?_, fun C c ↦ degMix_pos_form sys C c⟩
  · intro αs F
    rw [degMix_eq_mix sys (fun i ↦ i.elim0)]
    exact sys.hmc_os.2.1 αs F
  · intro n αs a F
    by_cases h : ∀ i, αs i = scCh
    · rw [degMix_eq_mix sys h]
      exact sys.hmc_os.2.2.1 n αs a F
    · rw [degMix_neg h]
      simp
  · intro n αs δ hδ
    by_cases h : ∀ i, αs i = scCh
    · rw [degMix_eq_mix sys h]
      exact sys.hmc_os.2.2.2.1 n αs hδ
    · refine ⟨0, le_rfl, fun F _ ↦ ?_⟩
      rw [degMix_neg h]
      simp

/-- The time-reflection law of the degenerate family, from that of the given family. -/
lemma degMix_timeRefl
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      degMix S n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * degMix S n αs F := by
  intro n αs F
  by_cases h : ∀ i, αs i = scCh
  · rw [degMix_eq_mix sys h]
    exact hTimeRefl n αs F
  · rw [degMix_neg h]
    simp

lemma degMix_real (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n)
    (hF : ∀ x : SpacetimeN n, (F.1 x).im = 0) : (degMix S n αs F).im = 0 := by
  by_cases h : ∀ i, αs i = scCh
  · rw [degMix_eq_mix sys h]
    exact sys.hReal_mix n αs F hF
  · rw [degMix_neg h]
    simp

lemma degMix_perm (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
    (F : OffDiagSchwartzSubmodule n) :
    degMix S n (αs ∘ σ.symm) (offDiagPermN n σ F) = degMix S n αs F := by
  by_cases h : ∀ i, αs i = scCh
  · rw [degMix_eq_mix sys (αs := αs ∘ σ.symm) (fun i ↦ h (σ.symm i)), degMix_eq_mix sys h]
    exact sys.hPerm_mix n αs σ F
  · have h' : ¬ ∀ i, (αs ∘ σ.symm) i = scCh := fun h' ↦ h fun i ↦ by
      have h2 := h' (σ i)
      simpa using h2
    rw [degMix_neg h', degMix_neg h]
    simp

lemma degMix_shell (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ} (hδ : 0 < δ)
    (F : OffDiagSchwartzSubmodule n)
    (hF : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) :
    ‖degMix S n αs F‖ ≤
      (∏ i : Fin n, sys.C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(∑ i : Fin n, (sys.p_chan (αs i) : ℤ)))) *
        ∫ x : SpacetimeN n, ‖F.1 x‖ := by
  by_cases h : ∀ i, αs i = scCh
  · rw [degMix_eq_mix sys h]
    exact sys.hShell_growth n αs hδ F hF
  · rw [degMix_neg h, LinearMap.zero_apply, norm_zero]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) ?_)
      (integral_nonneg fun x ↦ norm_nonneg _)
    · exact Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (sys.hC_chan_ge_one _)
    · exact add_nonneg zero_le_one (zpow_nonneg hδ.le _)

lemma toBasis4_basis (u : Σ s : Sec4, Fin (sys.secDim (secOf sys s))) :
    toBasis4 sys (basisChan4 sys u) = Finsupp.single u 1 := by
  obtain ⟨u', hu', htb⟩ := toBasis4_of_mem sys ⟨u, rfl⟩
  rw [htb, (basisChan4 sys).injective hu']

lemma toBasis4_theta (α : FullChannelIdx4D) (u : Σ s : Sec4, Fin (sys.secDim (secOf sys s)))
    (hmem : u ∈ (toBasis4 sys α).support) : θ_sign (basisChan4 sys u) = θ_sign α := by
  by_cases h : ∃ u, basisChan4 sys u = α
  · obtain ⟨u', hu', htb⟩ := toBasis4_of_mem sys h
    rw [htb, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hmem
    rw [hmem, hu']
  · rw [toBasis4_of_not_mem sys h, Finsupp.support_zero] at hmem
    exact absurd hmem (Finset.notMem_empty _)

lemma degMix_toBasis (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n)
    (F : OffDiagSchwartzSubmodule n) :
    degMix S n αs F =
      ∑ u ∈ (toBasis4 sys (αs k)).support,
        ((toBasis4 sys (αs k) u : ℝ) : ℂ) *
          degMix S n (Function.update αs k (basisChan4 sys u)) F := by
  by_cases h : ∃ u, basisChan4 sys u = αs k
  · obtain ⟨u, hu, htb⟩ := toBasis4_of_mem sys h
    rw [htb, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, hu, Function.update_eq_self]
    simp
  · rw [toBasis4_of_not_mem sys h, Finsupp.support_zero, Finset.sum_empty]
    have hne : ¬ ∀ i, αs i = scCh := fun hall ↦
      h ⟨⟨Sec4.sc, sys.idxScalar⟩, (basisChan4_scalar sys).trans (hall k).symm⟩
    rw [degMix_neg hne]
    rfl

lemma degMix_so4 (n : ℕ) (us : Fin n → Σ s : Sec4, Fin (sys.secDim (secOf sys s)))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    degMix S n (fun k ↦ basisChan4 sys (us k)) (offDiagO4N n ⟨R.1, R.2.1⟩ F) =
      ∑ js : (∀ k : Fin n, Fin (sys.secDim (secOf sys (us k).1))),
        ((∏ k : Fin n, sys.D_so4 (secOf sys (us k).1) R (js k) (us k).2 : ℝ) : ℂ) *
          degMix S n (fun k ↦ basisChan4 sys ⟨(us k).1, js k⟩) F := by
  by_cases h : ∀ k, basisChan4 sys (us k) = scCh
  · have hus : us = fun _ ↦ ⟨Sec4.sc, sys.idxScalar⟩ :=
      funext fun k ↦ eq_scalar_of_basisChan4 sys (us k) (h k)
    subst hus
    have hjs : ∀ (js : ∀ _ : Fin n, Fin (sys.secDim (secOf sys Sec4.sc))) (k : Fin n),
        basisChan4 sys ⟨Sec4.sc, js k⟩ = scCh := fun js k ↦ by
      rw [sys.hSecScalar_dim (js k)]
      exact basisChan4_scalar sys
    rw [degMix_eq_mix sys h]
    refine (sys.hSchwinger_so4_basis n (fun _ ↦ ⟨sys.secScalar, sys.idxScalar⟩) R F).trans
      (Finset.sum_congr rfl fun js _ ↦ ?_)
    rw [degMix_eq_mix sys (hjs js)]
    rfl
  · rw [degMix_neg h, LinearMap.zero_apply]
    symm
    refine Finset.sum_eq_zero fun js _ ↦ ?_
    have hne : ¬ ∀ k, basisChan4 sys ⟨(us k).1, js k⟩ = scCh := by
      intro hall
      apply h
      intro k
      have h1 := eq_scalar_of_basisChan4 sys _ (hall k)
      have h2 : (us k).1 = Sec4.sc := congrArg Sigma.fst h1
      rw [basisChan4_apply]
      exact basis_of_scalar sys (s := secOf sys (us k).1) (by rw [h2]; rfl) (us k).2
    rw [degMix_neg hne, LinearMap.zero_apply, mul_zero]

/-- **The degenerate system** over the same scalar family `S`. -/
noncomputable def degSys : MCTensorSO4System S (degMix S) θ_sign where
  hmc_os := degMix_os sys
  hθ_tag := sys.hθ_tag
  hθ_dichot := sys.hθ_dichot
  hScalar_eq := fun _ ↦ degMix_pos (fun _ ↦ rfl)
  hReal_mix := degMix_real sys
  hPerm_mix := degMix_perm sys
  C_chan := sys.C_chan
  hC_chan_ge_one := sys.hC_chan_ge_one
  p_chan := sys.p_chan
  hShell_growth := fun n αs _ hδ F hF ↦ degMix_shell sys n αs hδ F hF
  SectorIdx := Sec4
  secDim := fun s ↦ sys.secDim (secOf sys s)
  basisChan := basisChan4 sys
  secScalar := Sec4.sc
  idxScalar := sys.idxScalar
  hSecScalar_dim := sys.hSecScalar_dim
  hBasis_scalar := sys.hBasis_scalar
  secPseudo := Sec4.ps
  idxPseudo := sys.idxPseudo
  hSecPseudo_dim := sys.hSecPseudo_dim
  hBasis_pseudo := sys.hBasis_pseudo
  secStress := Sec4.st
  equivStress := sys.equivStress
  hBasis_stress := sys.hBasis_stress
  secCurv := Sec4.cq
  equivCurv := sys.equivCurv
  hBasis_curv := sys.hBasis_curv
  toBasis := toBasis4 sys
  hToBasis_basis := toBasis4_basis sys
  hToBasis_theta := toBasis4_theta sys
  hToBasis_schwinger := degMix_toBasis sys
  D_so4 := fun s ↦ sys.D_so4 (secOf sys s)
  hD_one := fun s ↦ sys.hD_one (secOf sys s)
  hD_mul := fun s ↦ sys.hD_mul (secOf sys s)
  hD_cont := fun s ↦ sys.hD_cont (secOf sys s)
  hD_scalar := sys.hD_scalar
  hD_pseudo := sys.hD_pseudo
  hD_rot01_theta := fun s ↦ sys.hD_rot01_theta (secOf sys s)
  hD_so3_theta := fun s ↦ sys.hD_so3_theta (secOf sys s)
  M_cso4 := fun s ↦ sys.M_cso4 (secOf sys s)
  hM_holo_rot01 := fun s ↦ sys.hM_holo_rot01 (secOf sys s)
  hM_scalar := sys.hM_scalar
  hM_pseudo := sys.hM_pseudo
  hM_stress := sys.hM_stress
  hM_curv := sys.hM_curv
  hM_embedSO4 := fun s ↦ sys.hM_embedSO4 (secOf sys s)
  hSchwinger_so4_basis := degMix_so4 sys

end Build

/-! ## Part 4. The states of the displaced-plaquette channels of the degenerate system -/

/-- **`DSC3` (`degSys_polyChannelState_eq_zero`).** In the degenerate system the reconstructed
    state of every displaced-plaquette channel is the zero vector, at every test function. -/
theorem degSys_polyChannelState_eq_zero
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (w : DisplacedPlaqMonomial4D) (f : SchwartzMap Spacetime4 ℂ) :
    mcGNSChannelState
      (boundaryDistOfTubeMixed
        (mcSystemTubeKernel (degSys sys) (degMix_timeRefl sys hTimeRefl))
        (mcSystemTubeKernel_differentiableOn (degSys sys) (degMix_timeRefl sys hTimeRefl))
        (mcSystemTubeKernel_hasBoundedImTubePolyBound (degSys sys)
          (degMix_timeRefl sys hTimeRefl)))
      (mcSystemBoundaryDist_borchersPosDef (degSys sys) (degMix_timeRefl sys hTimeRefl))
      (embedPoly4D w) f = 0 :=
  channelState_eq_zero_of_toBasis_eq_zero (degSys sys) (degMix_timeRefl sys hTimeRefl)
    (embedPoly4D w) (toBasis4_poly sys w) f

/-! ## Part 5. The refutation of the form asked of every system -/

/-- **`DSC4` (`no_universal_poly_witness`).** No statement asked of every system over `S` can
    make a displaced-plaquette channel state nonzero, as soon as one system over `S` exists. The
    hypothesis `hall` is the second clause of the excited-channel block as it stood before
    2026-11-28 (`hSpec_witnesses` of `MGFW2c`), word for word. -/
theorem no_universal_poly_witness
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hall : ∀ (S_mix' : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (sys' : MCTensorSO4System S S_mix' θ_sign)
      (hTimeRefl' : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix' n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix' n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys' hTimeRefl')
        (mcSystemTubeKernel_differentiableOn sys' hTimeRefl')
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys' hTimeRefl')
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys' hTimeRefl'
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) : False := by
  have hw : IsProperPlaqWord4D [((fun _ ↦ 0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))] := by
    refine ⟨by simp, ?_⟩
    intro item hitem
    rw [List.mem_singleton] at hitem
    subst hitem
    decide
  obtain ⟨R, _, f, _, _, hne⟩ :=
    hall (degMix S) (degSys sys) (degMix_timeRefl sys hTimeRefl) _ hw
  exact hne (degSys_polyChannelState_eq_zero sys hTimeRefl _ f)

end Aperanton.MCTensorSO4DegenerateSystemControl4D
