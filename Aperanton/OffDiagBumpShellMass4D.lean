/-
  Aperanton/OffDiagBumpShellMass4D.lean -- THE SHELL CARRIES MASS ON A3'S HYPOTHESES: THE VECTOR
  OF A RADIAL BUMP IN A3'S LIMIT IS IN THE SECTOR, ORTHOGONAL TO THE VACUUM, OF NORM 1, AND ITS
  MEASURE GIVES THE MASS 1 TO THE POSITIVE MASS SHELL.  THE LIVE SIDE: THE WAVE'S BUMP GIVES THE
  SHELL THE MASS 0.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 46
  (staked alone, `c9445be98d`, before any line of this file), rows V1, V2, V3.

  `μ_v = momentumMeasure hL v`.  `u = Cx.ofReal (bumpVec hS ε c)` is the vector of the radial bump
  of radius `ε` at `c`, `0 < ε < c₀`.

  What is proved.
   V1  `bump_perp_unit`: if the one-point function of the family vanishes at the bump and at its
       reflection and the real part of its reflected two-point function at the bump is `1`, then
       `⟪Ω, u⟫ = 0` and `‖u‖² = 1`.  Its step: `bumpGen_eq_onePoint`, the generator of the bump is
       the one-point generator of the bump whatever the bounds (a generator is its functions).
   V2  `momentumMeasure_real_of_compl_null`: a set whose complement gets no mass of `μ_v` carries
       the mass `‖v‖²` (no measurability asked).  `offDiag_bumpShellMass`: for a family invariant
       under `O(4)` at the order 2 with the gap `Δ` and the three numbers of V1, the record
       `BumpShellMass hS Δ ε c` (in the sector, orthogonal to the vacuum, norm `1`, no mass off
       `PositiveMassShell4D Δ`, mass `1` on it).
       `carrier_cube_bumpShell_ball`: on A3's hypotheses read at a radial bump (A3's block and one
       line, `f = radialBump ε hε c`), on A3's subsequence, the limit has `BumpSectorSpectrum` and
       `BumpShellMass` at A3's `Δ`.
   V3  `wave_bump_shell_null`, `wave_bump_shell_real`: for the wave at `κ = 1` the measure of its
       radial bump gives the mass `0` to `PositiveMassShell4D Δ` at every real `Δ`.
       `wave_bump_mass_pos`: its total mass is positive when `ε ≤ 1`.

  NOT proved: that A3's hypotheses hold for a lattice (`hoffB`, `hrot`, the contraction inequality
  and the positive variance stay hypotheses; if they never hold together, V1 and V2 say nothing);
  anything about a test function that is not a radial bump; that the sector is the whole space;
  the target's fields, which quantify over every vector.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpSectorControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment

noncomputable section

/-! ## V2, the measure: a set whose complement is null carries the whole mass -/

section Mass

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

/-- **A SET WHOSE COMPLEMENT GETS NO MASS CARRIES THE WHOLE MASS `‖v‖²`.**  Nothing is asked of
the set: the whole space is the union of the set and its complement. -/
theorem momentumMeasure_real_of_compl_null (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D)
    {A : Set Spacetime4} (h : momentumMeasure hL v Aᶜ = 0) :
    (momentumMeasure hL v).real A = ‖v‖ ^ 2 := by
  have hle : momentumMeasure hL v Set.univ ≤ momentumMeasure hL v A := by
    calc momentumMeasure hL v Set.univ = momentumMeasure hL v (A ∪ Aᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ momentumMeasure hL v A + momentumMeasure hL v Aᶜ := measure_union_le _ _
      _ = momentumMeasure hL v A := by rw [h, add_zero]
  have heq : momentumMeasure hL v A = momentumMeasure hL v Set.univ :=
    le_antisymm (measure_mono (Set.subset_univ A)) hle
  rw [← momentumMeasure_real_univ hL v, measureReal_def, measureReal_def, heq]

end Mass

/-! ## V1. The generator of the bump is the one-point generator of the bump -/

/-- **A GENERATOR IS ITS FUNCTIONS AND NOT ITS BOUNDS**: the generator of the radial bump is the
one-point generator of the bump with any ball and any lower time that hold it. -/
lemma bumpGen_eq_onePoint {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hf_im : ∀ v : Spacetime4, (radialBump ε hε c v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → t₀ ≤ v 0) :
    bumpGen ε c = onePoint R hR t₀ ht₀ (radialBump ε hε c) hf_im hf_bdd hf_pos :=
  (bumpGen_of hε c hc).trans rfl

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- The pairing of the vacuum with the vector of a bump is a kernel. -/
lemma inner_vac_bumpVec (ε : ℝ) (c : Spacetime4) :
    inner ℝ (osVacuum (osDataOfOffDiag hS)) (bumpVec hS ε c) = kern S vac (bumpGen ε c) := by
  show inner ℝ (osEmbed (osDataOfOffDiag hS) (Finsupp.single vac 1))
    (osEmbed (osDataOfOffDiag hS) (Finsupp.single (bumpGen ε c) 1)) = _
  rw [osEmbed_inner]
  show form S (Finsupp.single vac 1) (Finsupp.single (bumpGen ε c) 1) = _
  rw [form_single]
  ring

/-- The square of the norm of the vector of a bump is a kernel. -/
lemma norm_sq_bumpVec (ε : ℝ) (c : Spacetime4) :
    ‖bumpVec hS ε c‖ ^ 2 = kern S (bumpGen ε c) (bumpGen ε c) := by
  rw [← real_inner_self_eq_norm_sq, inner_bumpVec]

/-- **V1, THE NUMBERS.**  If the one-point function vanishes at the bump and at its reflection and
the real part of the reflected two-point function at the bump is `1`, the vector of the bump is
orthogonal to the vacuum and of norm `1`. -/
theorem bump_perp_unit {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hf_im : ∀ v : Spacetime4, (radialBump ε hε c v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → t₀ ≤ v 0)
    (h1 : S 1 (oneOffDiag R hR (radialBump ε hε c) hf_bdd) = 0)
    (h1' : S 1 (oneOffDiag R hR (reflFn (radialBump ε hε c)) (reflFn_bdd hf_bdd)) = 0)
    (hv : (S 2 (reflPairOffDiag R hR t₀ ht₀ (radialBump ε hε c) hf_bdd hf_pos)).re = 1) :
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) (Cx.ofReal (bumpVec hS ε c)) = 0 ∧
      ‖Cx.ofReal (bumpVec hS ε c)‖ ^ 2 = 1 := by
  have hgen := bumpGen_eq_onePoint hε c hc R hR t₀ ht₀ hf_im hf_bdd hf_pos
  have hk0 : kern S vac (bumpGen ε c) = 0 := by
    rw [hgen]
    unfold kern
    rw [pairVal_vac_onePoint R hR t₀ ht₀ (radialBump ε hε c) hf_im hf_bdd hf_pos S,
      pairVal_onePoint_vac R hR t₀ ht₀ (radialBump ε hε c) hf_im hf_bdd hf_pos S, h1, h1']
    simp
  have hkk : kern S (bumpGen ε c) (bumpGen ε c) = 1 := by
    rw [hgen]
    unfold kern
    rw [pairVal_onePoint_self R hR t₀ ht₀ (radialBump ε hε c) hf_im hf_bdd hf_pos S, hv]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold osVacuumC
    rw [Cx.inner_ofReal, inner_vac_bumpVec, hk0, Complex.ofReal_zero]
  · rw [Cx.norm_ofReal, norm_sq_bumpVec, hkk]

/-! ## V2. The record -/

/-- **THE SHELL CARRIES THE MASS OF THE BUMP**: the vector of the radial bump of radius `ε` at `c`
is in the sector, orthogonal to the vacuum, of norm `1`; its measure gives no mass to the
complement of `PositiveMassShell4D Δ` and the mass `1` to `PositiveMassShell4D Δ`. -/
structure BumpShellMass (Δ ε : ℝ) (c : Spacetime4) : Prop where
  mem : Cx.ofReal (bumpVec hS ε c) ∈ bumpSector hS
  perp : inner ℂ (osVacuumC (osDataOfOffDiag hS)) (Cx.ofReal (bumpVec hS ε c)) = 0
  norm : ‖Cx.ofReal (bumpVec hS ε c)‖ ^ 2 = 1
  null : momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.ofReal (bumpVec hS ε c))
    (PositiveMassShell4D Δ)ᶜ = 0
  mass : (momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.ofReal (bumpVec hS ε c))).real
    (PositiveMassShell4D Δ) = 1

/-- **V1 AND V2 FOR A FAMILY.**  A family with the four properties, invariant under `O(4)` at the
order 2, with the gap `Δ`, whose one-point function vanishes at a radial bump and at its
reflection and whose reflected two-point function at the bump has real part `1`: the record. -/
theorem offDiag_bumpShellMass (hinv : O4Inv2 S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hf_im : ∀ v : Spacetime4, (radialBump ε hε c v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → t₀ ≤ v 0)
    (h1 : S 1 (oneOffDiag R hR (radialBump ε hε c) hf_bdd) = 0)
    (h1' : S 1 (oneOffDiag R hR (reflFn (radialBump ε hε c)) (reflFn_bdd hf_bdd)) = 0)
    (hv : (S 2 (reflPairOffDiag R hR t₀ ht₀ (radialBump ε hε c) hf_bdd hf_pos)).re = 1) :
    BumpShellMass hS Δ ε c := by
  obtain ⟨hperp, hnorm⟩ :=
    bump_perp_unit hS hε c hc R hR t₀ ht₀ hf_im hf_bdd hf_pos h1 h1' hv
  have hmem := bumpVec_mem_bumpSector hS hε c hc
  have hnull := bumpSector_shell hS hinv hgap _ hmem hperp
  refine ⟨hmem, hperp, hnorm, hnull, ?_⟩
  rw [momentumMeasure_real_of_compl_null (offDiag_spaceTimeLaws hS) _ hnull, hnorm]

end Family

/-! ## V1 and V2 on A3's hypotheses -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **V1 AND V2: THE SHELL CARRIES THE MASS 1 OF THE BUMP IN A3'S LIMIT.**  The hypotheses are
A3's, read at a test function that is a radial bump (one line more than A3's block:
`f = radialBump ε hε c`).  On A3's one subsequence the datum of the limit has
`BumpSectorSpectrum` at A3's `Δ`, and the vector of that bump is in the sector, orthogonal to the
vacuum, of norm `1`, with the mass `1` of its measure on `PositiveMassShell4D Δ`.  None of the
hypotheses on the lattice is proved; if they never hold together the theorem says nothing. -/
theorem carrier_cube_bumpShell_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hfb : f = radialBump ε hε c)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          BumpSectorSpectrum hS Δ ∧ BumpShellMass hS Δ ε c := by
  subst hfb
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ψ, hperp, hne⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀
      (radialBump ε hε c) hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  obtain ⟨h1, h1', hv⟩ := selfNorm_limit_mean_variance R hR t₀ ht₀ (radialBump ε hε c) hf_bdd
    hf_pos N_lat a_lat β_lat C.continuous_wilsonPlaq
    (fun _ ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
    (fun m y ↦
      Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
    (fun m y v U ↦
      Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift C.wilsonPlaq y v U)
    hV ν S hconv
  have hinv : O4Inv2 S := o4Inv2_of_o4 hEuc.2.2.2.2.1
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, offDiag_bumpSectorSpectrum hS hinv hgapD,
    offDiag_bumpShellMass hS hinv hgapD hε c hc R hR t₀ ht₀ hf_im hf_bdd hf_pos h1 h1' hv⟩

end Lattice

/-! ## V3. The live side: the wave's bump gives the shell the mass 0 -/

section WaveShell

/-- A momentum `(0, σ, 0, 0)` has energy `0`: it is in no positive mass shell. -/
lemma waveMom_not_mem_shell (σ Δ : ℝ) : waveMom σ ∉ PositiveMassShell4D Δ := by
  intro h
  have h0 : 0 < waveMom σ 0 := h.1
  rw [waveMom_zero] at h0
  exact lt_irrefl 0 h0

/-- **V3: THE WAVE'S BUMP GIVES NO MASS TO THE POSITIVE MASS SHELL, AT EVERY `Δ`.** -/
theorem wave_bump_shell_null {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (Δ : ℝ) :
    momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) (bumpC (wave_osHyp 1) ε t₁)
      (PositiveMassShell4D Δ) = 0 := by
  rw [wave_bump_momentumMeasure hε ht₁, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_of_notMem (waveMom_not_mem_shell 1 Δ),
    Set.indicator_of_notMem (waveMom_not_mem_shell (-1) Δ), add_zero, smul_zero]

/-- **V3, AS A REAL NUMBER**: the mass of the shell is `0`. -/
theorem wave_bump_shell_real {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (Δ : ℝ) :
    (momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1)) (bumpC (wave_osHyp 1) ε t₁)).real
      (PositiveMassShell4D Δ) = 0 := by
  rw [measureReal_def, wave_bump_shell_null hε ht₁ Δ]
  simp

/-- **V3: THE TOTAL MASS OF THE WAVE'S BUMP IS POSITIVE** (`ε ≤ 1`). -/
theorem wave_bump_mass_pos {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (hε1 : ε ≤ 1) :
    0 < (momentumMeasure (offDiag_spaceTimeLaws (wave_osHyp 1))
      (bumpC (wave_osHyp 1) ε t₁)).real Set.univ := by
  rw [momentumMeasure_real_univ]
  exact wave_bump_norm_pos hε ht₁ hε1

end WaveShell

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_real_of_compl_null
#print axioms Aperanton.OffDiagOSDatum.bump_perp_unit
#print axioms Aperanton.OffDiagOSDatum.offDiag_bumpShellMass
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_bumpShell_ball
#print axioms Aperanton.OffDiagOSDatum.wave_bump_shell_null
#print axioms Aperanton.OffDiagOSDatum.wave_bump_shell_real
#print axioms Aperanton.OffDiagOSDatum.wave_bump_mass_pos
