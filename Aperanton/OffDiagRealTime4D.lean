/-
  Aperanton/OffDiagRealTime4D.lean -- THE REAL TIME OF THE DATUM OF THE OFF-DIAGONAL FAMILY: A
  UNITARY GROUP FOR EVERY FAMILY WITH THE FOUR PROPERTIES, THE GAP IN COMPLEX TIME, AND BOTH SIDES
  OF THE INSTRUMENT.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 37
  (stake `5ae47446c2`, alone, before this file).

  The pieces are lane A7's real time of every `OSData` (`OSRealTimeReconstruction`,
  `OSRealTimeEigenvectors`, `OSRealTimeClustering`), which asks ONE hypothesis `hcont` (the
  two-point functions continuous at the time zero), the datum of section 29
  (`OffDiagOSDatum4D`), lane B3's `L¹` continuity of the translation of a Schwartz function
  (`RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub`), A3 (`OffDiagCompactnessBall4D`) and
  the two controls (`OffDiagCoinControl4D`, `OffDiagTelegraphControl4D`).

  What is proved.
   T1  `pairVal_shift_right_tendsto`: for a family with the four properties and generators `P`,
       `Q`, the value on the reflected product of `P` with the shifted `Q` tends to the value on
       the reflected product of `P` with `Q` as the shift tends to `0⁺`.  The reflected product of
       `P` with the shifted `Q` is a translate of one Schwartz function inside one shell, where
       the third property is an `L¹` bound.
   T2  `offDiag_hcont`: the hypothesis `hcont` for the datum, from the four properties alone.
   T3  `OSRealTimeLaws`, `osRealTimeLaws_of_hcont`, `offDiag_realTimeLaws`: the real time of the
       datum is a strongly continuous unitary group that fixes the vacuum, the boundary value of
       a semigroup holomorphic on `Re z > 0`.  No gap is asked.
   T4  `osEvolve_gap_of_hasMassGap`, `offDiag_evolve_gap`: with the gap `Δ` the holomorphic
       semigroup contracts the complex orthogonal complement of the vacuum at the rate `Δ·Re z`.
   T5  `carrier_cube_realTime_ball`: on the hypotheses of A3 and nothing more, the one
       subsequence of A3 carries T3 and T4 at A3's rate.  The statement has no continuity
       hypothesis.
   N   `os_realTime_eq_one_of_semigroup_fixed`, `coin_realTime_eq_one`: the fair sign has the
       identity at every real time.
   Y   `os_contraction_eq_polar`, `os_semigroup_perp_of_contraction_eq`, `tele_semigroup_perp`,
       `tele_realTime_phase`, `tele_realTime_moves`: for the flipping sign the complement of the
       vacuum is one eigenspace of the energy `Δ`; the real time turns it by `e^{-iΔt}`; at
       `t = π/Δ` a vector outside the line of the vacuum is carried to its negative.

  Where this sits.  It is the restriction to the time axis of six fields of the core
  (`hU_unitary`, `hU_vacuum`, `hU_trans_cont`, `hTube_real`, `hTube_semigroup`, `hTube_massGap`),
  on the limit's own space.  It is no field of `GroundedYangMills4D` and it feeds no field of
  `SpectralConeBorchersBridge`, whose Hilbert space is its own `fiberHilbert`.

  NOT proved: the generator as an operator; the translations of the space; any rotation; a boost;
  the joint spectrum of the energy and the momenta; separability of the space; the Wightman
  distributions, the tube in the space variables, locality.  The three hypotheses of A3 on the
  lattice are not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagTelegraphControl4D
import Aperanton.OSRealTimeClustering
import Aperanton.RungSchwingerLimit

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime

noncomputable section

/-! ## T1. The value on the reflected product is continuous in the shift of the second generator -/

/-- The translation of the slots of `Q` by the time `0` is no translation. -/
lemma slotVec_zero (P Q : PChain) : slotVec P Q 0 = 0 := by
  funext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · rw [slotVec_left]
    rfl
  · rw [slotVec_right, timeVec_zero]
    rfl

/-- The time vector is continuous in the time. -/
lemma continuous_timeVec : Continuous fun s : ℝ ↦ timeVec s := by
  refine continuous_pi fun μ ↦ ?_
  by_cases hμ : μ = 0
  · have h : (fun s : ℝ ↦ timeVec s μ) = fun s ↦ s := by
      funext s
      simp [timeVec, hμ]
    rw [h]
    exact continuous_id
  · have h : (fun s : ℝ ↦ timeVec s μ) = fun _ ↦ (0 : ℝ) := by
      funext s
      simp [timeVec, hμ]
    rw [h]
    exact continuous_const

/-- The translation of the slots of `Q` is continuous in the time. -/
lemma continuous_slotVec (P Q : PChain) : Continuous fun s : ℝ ↦ slotVec P Q s := by
  refine continuous_pi fun l ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · have h : (fun s : ℝ ↦ slotVec P Q s (Fin.castAdd Q.r i)) = fun _ ↦ (0 : Spacetime4) :=
      funext fun s ↦ slotVec_left P Q s i
    rw [h]
    exact continuous_const
  · have h : (fun s : ℝ ↦ slotVec P Q s (Fin.natAdd P.r j)) = fun s ↦ timeVec s :=
      funext fun s ↦ slotVec_right P Q s j
    rw [h]
    exact continuous_timeVec

/-- **T1: THE VALUE ON THE REFLECTED PRODUCT IS CONTINUOUS IN THE SHIFT OF THE SECOND GENERATOR, AT
THE TIME ZERO.**  The reflected product of `P` with the shifted `Q` is the reflected product of
`P` with `Q` translated in the slots of `Q`; both lie in one shell, on which the third property is
an `L¹` bound; the translation of a Schwartz function is continuous in `L¹`. -/
theorem pairVal_shift_right_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (P Q : PChain) :
    Tendsto (fun ε : ℝ ↦ pairVal S P (shiftT ε Q)) (𝓝[>] (0 : ℝ)) (𝓝 (pairVal S P Q)) := by
  obtain ⟨B, hB0, hB⟩ := hS.l1 (P.r + Q.r) (osPairSep_pos P.toChain Q.toChain)
  have hL1 := Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub (P.r + Q.r)
    (timeOrderedOSPairOffDiag P.toChain Q.toChain).1
  have hslot : Tendsto (fun ε : ℝ ↦ slotVec P Q ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (continuous_slotVec P Q).tendsto 0
    rw [slotVec_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hmod : Tendsto (fun ε : ℝ ↦ B * ∫ x : SpacetimeN (P.r + Q.r),
      ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - slotVec P Q ε) -
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hL1.comp hslot).const_mul B
    rw [mul_zero] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun ε ↦ norm_nonneg _) ?_ hmod
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 ≤ ε := le_of_lt (Set.mem_Ioi.mp hε)
  show ‖pairVal S P (shiftT ε Q) - pairVal S P Q‖ ≤ B * ∫ x : SpacetimeN (P.r + Q.r),
      ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - slotVec P Q ε) -
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖
  rw [shiftT_of_nonneg hε0]
  have hsub : pairVal S P (Q.shift ε hε0) - pairVal S P Q =
      S (P.r + Q.r)
        ((timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))) := by
    rw [map_sub]
    rfl
  rw [hsub]
  have hval : ∀ x : SpacetimeN (P.r + Q.r),
      ((timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))).1 x =
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - slotVec P Q ε) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x := by
    intro x
    show (timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain).1 x -
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x = _
    rw [pair_shift_right_apply P Q hε0 x]
  have hshell : ∀ x : SpacetimeN (P.r + Q.r),
      ((timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))).1 x ≠ 0 →
        x ∈ offDiagShell4D (P.r + Q.r) (osPairSep P.toChain Q.toChain) := by
    intro x hx
    by_cases h1 : (timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain).1 x = 0
    · have h2 : (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x ≠ 0 := by
        intro h0
        apply hx
        show (timeOrderedOSPairOffDiag P.toChain (Q.shift ε hε0).toChain).1 x -
            (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x = 0
        rw [h1, h0, sub_zero]
      have h3 : (timeOrderedOSPairOffDiag P.toChain (Q.shift 0 le_rfl).toChain).1 x ≠ 0 := by
        rw [pair_shift_right_apply P Q le_rfl x, slotVec_zero, sub_zero]
        exact h2
      exact pair_shift_right_shell P Q le_rfl x h3
    · exact pair_shift_right_shell P Q hε0 x h1
  refine (hB _ hshell).trans (le_of_eq ?_)
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg norm (hval x))

/-! ## T2. The hypothesis `hcont` of lane A7, from the four properties -/

/-- The symmetrised kernel is continuous in the shift of the second generator, at the time zero. -/
theorem kern_shift_right_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (P Q : PChain) :
    Tendsto (fun ε : ℝ ↦ kern S P (shiftT ε Q)) (𝓝[>] (0 : ℝ)) (𝓝 (kern S P Q)) := by
  have h1 := pairVal_shift_right_tendsto hS P Q
  have h2 : Tendsto (fun ε : ℝ ↦ pairVal S (shiftT ε Q) P) (𝓝[>] (0 : ℝ))
      (𝓝 (pairVal S Q P)) := by
    refine (pairVal_shift_right_tendsto hS Q P).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 ≤ ε := le_of_lt (Set.mem_Ioi.mp hε)
    show pairVal S Q (shiftT ε P) = pairVal S (shiftT ε Q) P
    rw [shiftT_of_nonneg hε0, shiftT_of_nonneg hε0]
    exact (pairVal_shift hS hε0 Q P).symm
  unfold kern
  exact (((Complex.continuous_re.tendsto _).comp h1).add
    ((Complex.continuous_re.tendsto _).comp h2)).div_const 2

/-- **T2: THE TWO-POINT FUNCTIONS OF THE DATUM ARE CONTINUOUS AT THE TIME ZERO**, for every family
with the four properties: the hypothesis `hcont` of lane A7's `osRealTime_unitary`. -/
theorem offDiag_hcont {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (x : PChain →₀ ℝ) :
    Tendsto (fun ε : ℝ ↦ form S x (shiftLin ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (form S x x)) := by
  have hL : ∀ ε : ℝ, form S x (shiftLin ε x) =
      ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * kern S P (shiftT ε Q) := fun ε ↦ by
    rw [shiftLin_apply, form_mapDomain_right]
  refine Tendsto.congr (fun ε ↦ (hL ε).symm) ?_
  rw [form_apply]
  refine tendsto_finsetSum _ fun P _ ↦ tendsto_finsetSum _ fun Q _ ↦ ?_
  exact (kern_shift_right_tendsto hS P Q).const_mul (x P * x Q)

/-! ## T3 and T4. The real time of every datum with `hcont`, and of the off-diagonal datum -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **THE LAWS OF THE REAL TIME OF A DATUM**: a strongly continuous unitary group that fixes the
vacuum and is the boundary value of a semigroup holomorphic on the open right half plane. -/
structure OSRealTimeLaws (D : OSData E) : Prop where
  zero : osRealTime D 0 = 1
  add : ∀ s t : ℝ, osRealTime D (s + t) = osRealTime D s * osRealTime D t
  unitary : ∀ t : ℝ, star (osRealTime D t) * osRealTime D t = 1 ∧
    osRealTime D t * star (osRealTime D t) = 1
  vacuum : ∀ t : ℝ, osRealTime D t (osVacuumC D) = osVacuumC D
  cont : ∀ x : OSHilbertC D, Continuous fun t : ℝ ↦ osRealTime D t x
  bdry : ∀ t : ℝ, osEvolve D ⟨0, t⟩ = osRealTime D t
  holo : DifferentiableOn ℂ (osEvolve D) {z : ℂ | 0 < z.re}

/-- Lane A7's statements on the real time of a datum, as one record. -/
theorem osRealTimeLaws_of_hcont (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x))) :
    OSRealTimeLaws D where
  zero := osRealTime_zero D hcont
  add := osRealTime_add D
  unitary := osRealTime_unitary D hcont
  vacuum := osRealTime_vacuum D
  cont := continuous_osRealTime_apply D
  bdry := osEvolve_imag D
  holo := differentiableOn_osEvolve D

/-- **T4, FOR EVERY DATUM**: with the gap `Δ` the holomorphic semigroup contracts the complex
orthogonal complement of the vacuum at the rate `Δ · Re z`. -/
theorem osEvolve_gap_of_hasMassGap (D : OSData E) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap D Δ) {x : OSHilbertC D}
    (hx : inner ℂ (osVacuumC D) x = 0) {z : ℂ} (hz : 0 < z.re) :
    ‖osEvolve D z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ :=
  norm_osEvolve_apply_le_of_gap D (fun {t} ht ψ hψ ↦ (hgap.2.1 ht ψ hψ).1) hx hz

/-! ### The two general statements behind the controls -/

/-- **N, FOR EVERY DATUM**: if the semigroup fixes every vector at every time, the real time is
the identity. -/
theorem os_realTime_eq_one_of_semigroup_fixed (D : OSData E)
    (hfix : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert D, osSemigroup D t ψ = ψ) (t : ℝ) :
    osRealTime D t = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hv : ∀ s : ℝ, 0 < s → hpow (osGen D) (s : ℂ) x = x := by
    intro s hs
    rw [hpow_osGen_ofReal D hs]
    ext
    · exact hfix hs.le x.re
    · exact hfix hs.le x.im
  have h := evo_apply_eq_of_fixed (osGen_nonneg D) (osGen_norm_le D) hv (z := ⟨0, t⟩) le_rfl
  have e : evo (osGen D) ⟨0, t⟩ = osRealTime D t := osEvolve_imag D t
  rw [e] at h
  exact h

/-- **THE POLARISATION OF THE CONTRACTION FORM WITH EQUALITY.**  Both sides are quadratic forms of
symmetric bilinear forms, so an identity at every `x` is an identity at every pair. -/
theorem os_contraction_eq_polar (D : OSData E) {t c : ℝ} (ht : 0 ≤ t)
    (heq : ∀ x : E, D.S x (D.shift t x) - (D.S x D.u0) ^ 2 = c * (D.S x x - (D.S x D.u0) ^ 2))
    (x y : E) :
    D.S x (D.shift t y) - D.S x D.u0 * D.S y D.u0 =
      c * (D.S x y - D.S x D.u0 * D.S y D.u0) := by
  have hxy := heq (x + y)
  have hx := heq x
  have hy := heq y
  have hsym : D.S y (D.shift t x) = D.S x (D.shift t y) := by
    rw [D.S_symm y (D.shift t x), D.shift_symm ht x y]
  have hsym2 : D.S y x = D.S x y := D.S_symm y x
  simp only [map_add, LinearMap.add_apply] at hxy
  linear_combination (hxy - hx - hy) / 2 - (1 / 2) * hsym + (c / 2) * hsym2

/-- The residual of the eigen-equation on the orthogonal complement of the vacuum. -/
def osResidual (D : OSData E) (t c : ℝ) : OSHilbert D →L[ℝ] OSHilbert D :=
  (osSemigroup D t - c • ContinuousLinearMap.id ℝ (OSHilbert D)).comp (osPerpL D)

lemma osResidual_apply (D : OSData E) (t c : ℝ) (φ : OSHilbert D) :
    osResidual D t c φ = osSemigroup D t (osPerp D φ) - c • osPerp D φ := rfl

/-- The residual of an embedded vector is orthogonal to every embedded vector. -/
theorem os_residual_embed_inner (D : OSData E) {t c : ℝ} (ht : 0 ≤ t)
    (heq : ∀ x : E, D.S x (D.shift t x) - (D.S x D.u0) ^ 2 = c * (D.S x x - (D.S x D.u0) ^ 2))
    (x y : E) : inner ℝ (osEmbed D x) (osResidual D t c (osEmbed D y)) = 0 := by
  have hp := os_contraction_eq_polar D ht heq x y
  rw [osResidual_apply, osPerp_embed, osSemigroup_embed D ht, inner_sub_right,
    real_inner_smul_right, osEmbed_inner, osEmbed_inner]
  simp only [map_sub, map_smul, smul_eq_mul, D.shift_u0 ht]
  linear_combination hp

/-- **Y, FOR EVERY DATUM**: if the contraction form holds with EQUALITY at the time `t` with the
factor `c`, the semigroup at `t` is the multiplication by `c` on the orthogonal complement of the
vacuum. -/
theorem os_semigroup_perp_of_contraction_eq (D : OSData E) {t c : ℝ} (ht : 0 ≤ t)
    (heq : ∀ x : E, D.S x (D.shift t x) - (D.S x D.u0) ^ 2 = c * (D.S x x - (D.S x D.u0) ^ 2))
    (ψ : OSHilbert D) (hψ : inner ℝ (osVacuum D) ψ = 0) :
    osSemigroup D t ψ = c • ψ := by
  have hA : ∀ y : E, osResidual D t c (osEmbed D y) = 0 := by
    intro y
    have hall : ∀ φ : OSHilbert D, inner ℝ φ (osResidual D t c (osEmbed D y)) = 0 := by
      intro φ
      induction φ using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      | ih q =>
        refine Quotient.inductionOn' q fun x ↦ ?_
        change inner ℝ (osEmbed D x) (osResidual D t c (osEmbed D y)) = 0
        exact os_residual_embed_inner D ht heq x y
    exact inner_self_eq_zero.mp (hall (osResidual D t c (osEmbed D y)))
  have hB : ∀ φ : OSHilbert D, osResidual D t c φ = 0 := by
    intro φ
    induction φ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (osResidual D t c).continuous continuous_const
    | ih q =>
      refine Quotient.inductionOn' q fun y ↦ ?_
      change osResidual D t c (osEmbed D y) = 0
      exact hA y
  have h := hB ψ
  rw [osResidual_apply] at h
  have hp : osPerp D ψ = ψ := by
    unfold osPerp
    rw [hψ, zero_smul, sub_zero]
  rw [hp] at h
  exact sub_eq_zero.mp h

end General

/-- **T3: THE REAL TIME OF THE DATUM OF A FAMILY WITH THE FOUR PROPERTIES IS A STRONGLY CONTINUOUS
UNITARY GROUP THAT FIXES THE VACUUM**, the boundary value of a holomorphic semigroup.  No gap is
asked and no continuity is assumed. -/
theorem offDiag_realTimeLaws {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) : OSRealTimeLaws (osDataOfOffDiag hS) :=
  osRealTimeLaws_of_hcont (osDataOfOffDiag hS) (offDiag_hcont hS)

/-- **T4: THE GAP OF THE DATUM IN COMPLEX TIME.** -/
theorem offDiag_evolve_gap {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    {x : OSHilbertC (osDataOfOffDiag hS)}
    (hx : inner ℂ (osVacuumC (osDataOfOffDiag hS)) x = 0) {z : ℂ} (hz : 0 < z.re) :
    ‖osEvolve (osDataOfOffDiag hS) z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ :=
  osEvolve_gap_of_hasMassGap (osDataOfOffDiag hS) hgap hx hz

/-! ## The two controls -/

/-- **N: THE FAIR SIGN HAS THE IDENTITY AT EVERY REAL TIME.**  It holds the four properties, the
record `EuclideanFields`, a vector outside the line of the vacuum and a fourth cumulant that is not
zero (section 34), and its Hamiltonian is zero. -/
theorem coin_realTime_eq_one (t : ℝ) : osRealTime (osDataOfOffDiag coin_osHyp) t = 1 :=
  os_realTime_eq_one_of_semigroup_fixed (osDataOfOffDiag coin_osHyp)
    (fun {s} hs ψ ↦ coin_semigroup_eq_self hs ψ) t

/-- **Y: FOR THE FLIPPING SIGN THE COMPLEMENT OF THE VACUUM IS ONE EIGENSPACE OF THE ENERGY `Δ`.** -/
theorem tele_semigroup_perp (Δ : ℝ) (hΔ : 0 ≤ Δ) {t : ℝ} (ht : 0 ≤ t)
    (ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) :
    osSemigroup (osDataOfOffDiag (tele_osHyp Δ hΔ)) t ψ = Real.exp (-Δ * t) • ψ :=
  os_semigroup_perp_of_contraction_eq (osDataOfOffDiag (tele_osHyp Δ hΔ)) ht
    (fun x ↦ tele_contraction_eq Δ hΔ x ht) ψ hψ

/-- **Y: THE REAL TIME OF THE FLIPPING SIGN TURNS THE COMPLEMENT OF THE VACUUM BY THE PHASE
`e^{-iΔt}`.** -/
theorem tele_realTime_phase (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hψ : inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ))) ψ = 0) (t : ℝ) :
    osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ)) t (Cx.ofReal ψ) =
      Complex.exp (-(Δ : ℂ) * ((t : ℂ) * Complex.I)) • Cx.ofReal ψ :=
  osRealTime_eigen (osDataOfOffDiag (tele_osHyp Δ hΔ))
    (fun s hs ↦ tele_semigroup_perp Δ hΔ hs.le ψ hψ) t

/-- **Y: THE GROUP MOVES.**  At the time `π/Δ` a vector outside the line of the vacuum is carried
to its negative. -/
theorem tele_realTime_moves (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ ψ : OSHilbert (osDataOfOffDiag (tele_osHyp Δ hΔ.le)),
      inner ℝ (osVacuum (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) ψ = 0 ∧ ψ ≠ 0 ∧
      osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (Real.pi / Δ) (Cx.ofReal ψ) =
        -Cx.ofReal ψ ∧
      osRealTime (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) (Real.pi / Δ) (Cx.ofReal ψ) ≠
        Cx.ofReal ψ := by
  obtain ⟨ψ, hperp, hne⟩ := tele_excited Δ hΔ.le
  have hph := tele_realTime_phase Δ hΔ.le ψ hperp (Real.pi / Δ)
  have hexp : Complex.exp (-(Δ : ℂ) * (((Real.pi / Δ : ℝ) : ℂ) * Complex.I)) = -1 := by
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    have h0 : (Δ : ℂ) * ((Real.pi : ℂ) / (Δ : ℂ)) = (Real.pi : ℂ) := by
      field_simp
    have h1 : -(Δ : ℂ) * (((Real.pi / Δ : ℝ) : ℂ) * Complex.I) =
        -((Real.pi : ℂ) * Complex.I) := by
      calc -(Δ : ℂ) * (((Real.pi / Δ : ℝ) : ℂ) * Complex.I)
          = -((Δ : ℂ) * ((Real.pi : ℂ) / (Δ : ℂ))) * Complex.I := by
            push_cast
            ring
        _ = -((Real.pi : ℂ) * Complex.I) := by
            rw [h0]
            ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, neg_one_smul] at hph
  refine ⟨ψ, hperp, hne, hph, ?_⟩
  rw [hph]
  intro h
  have h2 : (2 : ℂ) • Cx.ofReal ψ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  have hv : Cx.ofReal ψ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  apply hne
  have hn := Cx.norm_ofReal ψ
  rw [hv, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/-! ## T5. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **T5 (page section 37): THE REAL TIME OF A3'S LIMIT.**  On the hypotheses of A3 and nothing
more, the one subsequence of A3 carries, beside A3's conclusions, the laws of the real time of the
datum and the contraction of the holomorphic semigroup on the complex orthogonal complement of the
vacuum at A3's rate `Δ`.  The statement has no continuity hypothesis.  None of the three hypotheses
on the lattice is proved. -/
theorem carrier_cube_realTime_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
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
          (∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) ∧
          OSRealTimeLaws (osDataOfOffDiag hS) ∧
          ∀ x : OSHilbertC (osDataOfOffDiag hS),
            inner ℂ (osVacuumC (osDataOfOffDiag hS)) x = 0 → ∀ z : ℂ, 0 < z.re →
              ‖osEvolve (osDataOfOffDiag hS) z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ, offDiag_realTimeLaws hS,
    fun x hx z hz ↦ offDiag_evolve_gap hS hgapD hx hz⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.pairVal_shift_right_tendsto
#print axioms Aperanton.OffDiagOSDatum.kern_shift_right_tendsto
#print axioms Aperanton.OffDiagOSDatum.offDiag_hcont
#print axioms Aperanton.OffDiagOSDatum.osRealTimeLaws_of_hcont
#print axioms Aperanton.OffDiagOSDatum.osEvolve_gap_of_hasMassGap
#print axioms Aperanton.OffDiagOSDatum.os_realTime_eq_one_of_semigroup_fixed
#print axioms Aperanton.OffDiagOSDatum.os_contraction_eq_polar
#print axioms Aperanton.OffDiagOSDatum.os_residual_embed_inner
#print axioms Aperanton.OffDiagOSDatum.os_semigroup_perp_of_contraction_eq
#print axioms Aperanton.OffDiagOSDatum.offDiag_realTimeLaws
#print axioms Aperanton.OffDiagOSDatum.offDiag_evolve_gap
#print axioms Aperanton.OffDiagOSDatum.coin_realTime_eq_one
#print axioms Aperanton.OffDiagOSDatum.tele_semigroup_perp
#print axioms Aperanton.OffDiagOSDatum.tele_realTime_phase
#print axioms Aperanton.OffDiagOSDatum.tele_realTime_moves
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_realTime_ball
