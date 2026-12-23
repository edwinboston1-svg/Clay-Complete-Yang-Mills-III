/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D

/-!
# `O(4)` invariance of the many-point functions of a multi-channel family, from its words of bumps

WHAT IT BINDS. The multi-channel system of words of the library, `mcWordSys hmc w μ`
(`MultiChannelGlaserBoostAndOPE4D`): its vectors `mcWickVec`, its letters `MCLetterM ι μ`, the
letter of a bump `bumpLetterM s₀ ε`, the translations of the letters `mcTauM`, the family on a
Schwartz function `mcSvSingle (mcWickFunctional w n αs)`, the products of bumps `prodBump ε n`
and their translates `trS u`; the vector of a word at complex gaps `W.cw r a ζ` of the Mellin
modules; and the hypothesis `hE` of
`O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D`.

WHAT IT PROVES.
* `MCStanding hmc w C_chan p_chan V`: the standing hypotheses of `mcWordSys_tubeHyp` (the
  symmetry under the permutations of the points, the reflection of the time, reality, the Wick
  phases, the growth on the shells, and the translations `V` in space with their four laws).
  `mcWordSys_tubeHyp_of_standing`: under them the system has its tube hypotheses. NO CONE
  HYPOTHESIS (`ConeDecay`) IS USED ANYWHERE IN THIS MODULE: the gaps alone are made complex.
* `inner_vac_bumpWord_eq`: the pairing of the vacuum with the vector of the word of one bump in
  each of its `m + 1` places, at the gaps and the space differences of a configuration `u` whose
  time gaps are above `2 s₀`, is the family on the product of the bumps centred at `u`.
* `norm_cw_le_boxBound`: the vector of a word at complex gaps whose real parts are at least `g`
  and whose norms are at most `Z` is bounded by `boxBound`, one constant for all letters with
  bounded orders and sizes.
* `window_limits_of_bump_words`: THE SUPPLY OF `hE`. Let `S` be the function of the points of the
  family of the channels `αs`: at every configuration ordered in time the family on the products
  of bumps centred at it converges, as the radius goes to zero, to the product of the Wick phases
  times `S`. Then at every configuration `u` ordered in time, for every `T` there is `M` such
  that for every `|v| ≤ T` there are functions `F n` differentiable on the window `|Im z| < ρ`,
  `|Re z| < T` and bounded there by `M` with
  `F n s → S (scaleCoord 0 (exp s) (scaleCoord 1 (exp v) u))` at every real `|s| < T`. The
  functions are the words of bumps of `mcWordSys hmc w (s₀ / 2)` at the gaps
  `exp z (gap of u) - 2 s₀`, with `s₀ = exp (-T) cos ρ (least gap of u) / 4`.
* `o4_invariant_of_bump_words`: `Sf β (o4EquivN (m + 1) Q x) = Sf β x` FOR EVERY TUPLE OF
  CHANNELS `β`, EVERY `Q` OF `O(4)` AND EVERY CONFIGURATION `x` OF DISTINCT POINTS, for functions
  `Sf β` of the points that are continuous on the configurations of distinct points, invariant
  under the permutations of the axes, covariant under the permutations of the points with their
  channels, limits of the family on the products of bumps at the configurations ordered in time,
  and invariant under the one turn at the configurations under `r₁`.

THE FIELD IT WORKS TOWARDS. The midpoint conjunct of `CoverSpanningCutSetLayer2AHyp`
(`TestFreeOffDiagMidpointHyp`): the invariance of its kernels under `O(4)`, from the semigroup of
one direction of a family with the laws of a limit.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

namespace Aperanton.O4InvarianceOfTheManyPointFunctionsOfAMultiChannelFamilyFromItsWordsOfBumps4D

open Filter Set Topology MeasureTheory Metric Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate Real
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagWrap Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.MellinGap (WordSystem IsContrSemi IsSymm ConeDecay orthant tubeSet eucl eucl_nonneg
  isOpen_tubeSet tube_box trl trl_cons differentiableOn_integral_findim eq_of_eq_ofReal_pos
  halfN contK)
open Aperanton.OffDiagL1 (L1N clsCLM clsCLM_injective norm_clsCLM shellS mem_shellS shellS_le)
open Aperanton.L1Translates (trS trCls continuous_trCls integrable_smul_trCls
  integral_smul_trCls_comm)
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.LatticeGroup4D (SignedPerm4)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
  (scalePt scaleCoord rotPlane scalePt_self scalePt_of_ne)
open Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D
  (cos_le_cos_of_abs_le)
open Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D
  (window o4_invariant_of_limits_in_one_direction)

noncomputable section

/-! ## The bound of a word on a box of gaps -/

section Box

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen Let : Type*}

/-- The bound of the vector of a word at complex gaps whose real parts are at least `g` and
    whose norms are at most `Z`: `N` bounds the sum of the orders of the letters, `V` the
    product of their sizes. -/
def boxBound (cG : ℝ) (β r N : ℕ) (g Z V : ℝ) : ℝ :=
  (∏ _j : Fin r, Real.exp Z) *
    ((∑ n ∈ Finset.range (N + 1), |contK cG β r n|) * V *
      ∏ _j : Fin r, (g⁻¹ * (Z / g) ^ (β * N * r + 2)))

/-- The vector of a word at complex gaps of a box is bounded by `boxBound`. -/
theorem norm_cw_le_boxBound (W : WordSystem K Gen Let) (hL : W.Laws) (hA : W.AdjInner)
    (hsym : IsSymm W.T) {ord : Let → ℕ} {nu : Let → ℝ} {cG : ℝ} {β : ℕ}
    (hG : W.Growth ord nu cG β) (r : ℕ) (a : Fin (r + 1) → Let) {g Z V : ℝ} (hg : 0 < g)
    {N : ℕ} (hN : ∑ i, ord (a i) ≤ N) (hV : ∏ i, nu (a i) ≤ V) {ζ : Fin r → ℂ}
    (hζ : ∀ j, g ≤ (ζ j).re ∧ ‖ζ j‖ ≤ Z) :
    ‖W.cw r a ζ‖ ≤ boxBound cG β r N g Z V := by
  have hmem : ζ ∈ halfN r := fun j ↦ lt_of_lt_of_le hg (hζ j).1
  have h0 := W.norm_cw_le hL hA hsym hG r a hmem
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ i, ord (a i) := ⟨_, rfl⟩
  rw [← hn] at h0 hN
  have hnu0 : 0 ≤ ∏ i, nu (a i) := Finset.prod_nonneg fun i _ ↦ hG.nu_nonneg (a i)
  have hV0 : 0 ≤ V := hnu0.trans hV
  have hC0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), |contK cG β r k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hC : contK cG β r n ≤ ∑ k ∈ Finset.range (N + 1), |contK cG β r k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k ↦ |contK cG β r k|)
      (fun k _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
  have hE : ∏ j, Real.exp (ζ j).re ≤ ∏ _j : Fin r, Real.exp Z := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    exact Real.exp_le_exp.mpr
      (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hζ j).2)
  have hE0 : 0 ≤ ∏ j, Real.exp (ζ j).re := Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
  have hPj : ∀ j : Fin r, ‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * n * r + 2) ≤
      g⁻¹ * (Z / g) ^ (β * N * r + 2) := by
    intro j
    have hre : 0 < (ζ j).re := lt_of_lt_of_le hg (hζ j).1
    have hrn : (ζ j).re ≤ ‖ζ j‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hnpos : 0 < ‖ζ j‖ := lt_of_lt_of_le hre hrn
    have hinv : ‖ζ j‖⁻¹ ≤ g⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hg ((hζ j).1.trans hrn)
    have h1 : 1 ≤ ‖ζ j‖ / (ζ j).re := (one_le_div hre).mpr hrn
    have h2 : ‖ζ j‖ / (ζ j).re ≤ Z / g :=
      div_le_div₀ (hnpos.le.trans (hζ j).2) (hζ j).2 hg (hζ j).1
    have hexp : β * n * r + 2 ≤ β * N * r + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hN) le_rfl) 2
    have hpow : (‖ζ j‖ / (ζ j).re) ^ (β * n * r + 2) ≤ (Z / g) ^ (β * N * r + 2) :=
      (pow_le_pow_left₀ (zero_le_one.trans h1) h2 _).trans
        (pow_le_pow_right₀ (h1.trans h2) hexp)
    exact mul_le_mul hinv hpow (pow_nonneg (zero_le_one.trans h1) _) (inv_nonneg.mpr hg.le)
  have hPnn : ∀ j : Fin r, 0 ≤ ‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * n * r + 2) :=
    fun j ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (pow_nonneg (div_nonneg (norm_nonneg _) (hmem j).le) _)
  have hP : ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * n * r + 2)) ≤
      ∏ _j : Fin r, (g⁻¹ * (Z / g) ^ (β * N * r + 2)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ hPnn j) fun j _ ↦ hPj j
  have hP0 : 0 ≤ ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * n * r + 2)) :=
    Finset.prod_nonneg fun j _ ↦ hPnn j
  have hmid := (mul_le_mul_of_nonneg_right hC hnu0).trans (mul_le_mul_of_nonneg_left hV hC0)
  have hXY := (mul_le_mul_of_nonneg_right hmid hP0).trans
    (mul_le_mul_of_nonneg_left hP (mul_nonneg hC0 hV0))
  have hY0 := mul_nonneg (mul_nonneg hC0 hV0) (hP0.trans hP)
  unfold boxBound
  exact h0.trans ((mul_le_mul_of_nonneg_left hXY hE0).trans (mul_le_mul_of_nonneg_right hE hY0))

end Box

/-! ## The standing hypotheses and the laws of the system of words -/

variable {ι : Type*}
  {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
  {θ_sign : ι → ℝ} (hmc : MCOffDiagOSHyp S_mix θ_sign) {w : ι → ℂ} {C_chan : ι → ℝ}
  {p_chan : ι → ℕ}

/-- The standing hypotheses on a multi-channel family, its Wick phases and its translations in
    space: those of `mcWordSys_tubeHyp`. No cone hypothesis is among them. -/
structure MCStanding (hmc : MCOffDiagOSHyp S_mix θ_sign) (w : ι → ℂ) (C_chan : ι → ℝ)
    (p_chan : ι → ℕ)
    (V : (Fin 3 → ℝ) → OSHilbertC (mcOSData hmc) →L[ℂ] OSHilbertC (mcOSData hmc)) : Prop where
  perm : ∀ (n : ℕ) (αs : Fin n → ι) (σ : Equiv.Perm (Fin n))
    (F : OffDiagSchwartzSubmodule n),
    S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F
  timeRefl : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
    S_mix n αs (offDiagO4N n thetaMat4D F) =
      ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F
  real : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
    (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0
  w_norm : ∀ α : ι, ‖w α‖ = 1
  w_dual : ∀ α : ι, star (w α) * (θ_sign α : ℂ) = w α
  C_ge1 : ∀ α : ι, 1 ≤ C_chan α
  shell : ∀ (n : ℕ) (αs : Fin n → ι) (δ : ℝ), 0 < δ →
    ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S_mix n αs F‖ ≤
        (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
          ∫ x : SpacetimeN n, ‖F.1 x‖
  V_comm : ∀ t : ℝ, 0 < t → ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)),
    osSemigroupC (mcOSData hmc) t (V y v) = V y (osSemigroupC (mcOSData hmc) t v)
  V_wick : ∀ (y : Fin 3 → ℝ) (Q : MCPChain ι),
    V y (mcWickVec hmc w Q) = mcWickVec hmc w (mcStransChain y Q)
  V_cont : ∀ v : OSHilbertC (mcOSData hmc), Continuous (fun y : Fin 3 → ℝ ↦ V y v)
  V_norm : ∀ (y : Fin 3 → ℝ) (v : OSHilbertC (mcOSData hmc)), ‖V y v‖ ≤ ‖v‖

variable {V : (Fin 3 → ℝ) → OSHilbertC (mcOSData hmc) →L[ℂ] OSHilbertC (mcOSData hmc)}

/-- **The laws of the multi-channel system of words** under the standing hypotheses: the tube
    hypotheses of `mcWordSys_tubeHyp`, with its laws, its adjoint, the symmetry of its semigroup,
    its growth and the density of the span of its vectors. -/
theorem mcWordSys_tubeHyp_of_standing (hst : MCStanding hmc w C_chan p_chan V) {μ : ℝ}
    (hμ : 0 < μ) :
    (mcWordSys hmc w μ).TubeHyp List.length
      (fun l ↦ mcNuL C_chan p_chan μ (mcLettersOf l)) 2 2 V mcTauM [] :=
  mcWordSys_tubeHyp hmc hst.perm hst.timeRefl hst.real w hst.w_norm hst.w_dual hst.C_ge1
    (fun n αs {δ} hδ F hF ↦ hst.shell n αs δ hδ F hF) V
    (fun {t} ht y v ↦ hst.V_comm t ht y v) hst.V_wick hst.V_cont hst.V_norm hμ

/-! ## The word of one bump at the gaps of a configuration -/

/-- **The word of bumps at a configuration.** The pairing of the vacuum with the vector of the
    word of one bump in each of its `m + 1` places, at the gaps and the space differences of a
    configuration `u` whose time gaps are above `2 s₀`, is the family on the product of the
    bumps centred at `u`. -/
theorem inner_vac_bumpWord_eq (hst : MCStanding hmc w C_chan p_chan V) {s₀ ε : ℝ} (hε : 0 < ε)
    (hεs : 2 * ε ≤ s₀) (m : ℕ) (αs : Fin (m + 1) → ι) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin m, 0 < gapT s₀ u j) :
    inner ℂ (mcWickVec hmc w (mcVac ι))
        (mcWickVec hmc w ((mcWordSys hmc w (s₀ / 2)).wg m
          (trl mcTauM m (fun j ↦ [(αs j, bumpLetterM s₀ ε hε hεs)]) (gapY u)) (gapT s₀ u))) =
      mcSvSingle (mcWickFunctional (S_mix := S_mix) w (m + 1) αs)
        (trS u (prodBump ε hε (m + 1))) := by
  have hs₀ : 0 < s₀ := by linarith
  let Λ := bumpLetterM s₀ ε hε hεs
  obtain ⟨hn, hchan, heval⟩ := mcWordOne_props hmc w Λ m αs (gapT s₀ u) (gapY u) hu
  let G₀ := trS (wordCentres s₀ u) (prodBump ε hε (m + 1))
  have hsep_wc : ∀ i j : Fin (m + 1), i ≠ j →
      (2 * s₀) ^ 2 ≤ euclidNormSq4 (wordCentres s₀ u i - wordCentres s₀ u j) := by
    have hgap_u : ∀ j : Fin m, 2 * s₀ ≤ gapD u j := fun j ↦ by
      have hj : 0 < gapD u j - 2 * s₀ := hu j
      linarith
    intro i j hij
    have hd : wordCentres s₀ u i - wordCentres s₀ u j = u i - u j := by
      rw [centre_eq s₀ u i, centre_eq s₀ u j]
      abel
    rw [hd]
    exact sep_of_gapD u (by linarith) hgap_u i j hij
  have hG₀_mem : G₀ ∈ OffDiagSchwartzSubmodule (m + 1) := by
    have h4 : 4 * ε ≤ 2 * s₀ := by linarith
    exact (mem_shellS.mp (mem_shellS_of_near (by linarith : 0 < 2 * s₀) hε h4 hsep_wc
      (fun x hx k ↦ near_of_trS_prodBump_ne_zero hε hx k))).1
  have hG₀_prod : ∀ x : SpacetimeN (m + 1),
      G₀ x = ∏ j : Fin ((mcWordSys hmc w (s₀ / 2)).wg m
        (trl mcTauM m (fun j ↦ [(αs j, Λ)]) (gapY u)) (gapT s₀ u)).1,
          ((mcWordSys hmc w (s₀ / 2)).wg m
            (trl mcTauM m (fun j ↦ [(αs j, Λ)]) (gapY u)) (gapT s₀ u)).2.2.1 j (seqOf x j) := by
    intro x
    have h1 := heval (seqOf x)
    change (∏ k : Fin (m + 1), nbump ε hε (x k - wordCentres s₀ u k)) =
      evalP (mcToPChain _) (seqOf x)
    rw [h1, ← Fin.prod_univ_eq_prod_range _ (m + 1)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [seqOf_val]
    change nbump ε hε (x k - (wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + timeVec s₀)) =
      nbump ε hε (x k - wpos (2 * s₀) m (gapT s₀ u) (gapY u) k - timeVec s₀)
    rw [sub_add_eq_sub_sub]
  have hinn := inner_mcWickVec_vac_eq hmc hst.perm hst.timeRefl hst.real w _ hn
    ⟨G₀, hG₀_mem⟩ hG₀_prod
  have hchan_fn : (fun k : Fin (m + 1) ↦
      ((mcWordSys hmc w (s₀ / 2)).wg m
        (trl mcTauM m (fun j ↦ [(αs j, Λ)]) (gapY u)) (gapT s₀ u)).2.1 (Fin.cast hn.symm k)) =
      αs := funext hchan
  have hw_prod_eq : (∏ j : Fin ((mcWordSys hmc w (s₀ / 2)).wg m
        (trl mcTauM m (fun j ↦ [(αs j, Λ)]) (gapY u)) (gapT s₀ u)).1,
        w (((mcWordSys hmc w (s₀ / 2)).wg m
          (trl mcTauM m (fun j ↦ [(αs j, Λ)]) (gapY u)) (gapT s₀ u)).2.1 j)) =
      ∏ k : Fin (m + 1), w (αs k) := by
    rw [← Fin.prod_congr' _ hn.symm]
    exact Finset.prod_congr rfl fun k _ ↦ congrArg w (hchan k)
  rw [hchan_fn, hw_prod_eq] at hinn
  have htr_eq : trS u (prodBump ε hε (m + 1)) =
      trS (fun _ : Fin (m + 1) ↦ u 0 - timeVec s₀) G₀ := by
    ext x
    change prodBump ε hε (m + 1) (x - u) =
      prodBump ε hε (m + 1) (x - (fun _ ↦ u 0 - timeVec s₀) - wordCentres s₀ u)
    congr 1
    funext k
    change x k - u k = x k - (u 0 - timeVec s₀) - wordCentres s₀ u k
    rw [centre_eq s₀ u k]
    abel
  have hsh : ∀ (a : Spacetime4) (F : OffDiagSchwartzSubmodule (m + 1)),
      mcWickFunctional (S_mix := S_mix) w (m + 1) αs (offDiagShiftN (m + 1) a F) =
        mcWickFunctional (S_mix := S_mix) w (m + 1) αs F := fun a F ↦ by
    simp [mcWickFunctional, hmc.2.2.1]
  rw [htr_eq, mcSvSingle_shift hsh, mcSvSingle_of_mem hG₀_mem]
  exact hinn

/-! ## The gaps of a scaled configuration -/

/-- A family of positive numbers on `Fin m` has a positive floor. -/
theorem exists_pos_le_of_pos {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ d j := by
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
    exact ⟨d j₀, hd j₀, fun j ↦ hj₀ j (Finset.mem_univ j)⟩
  · exact ⟨1, one_pos, fun j ↦ absurd ⟨j⟩ hm⟩

/-- The time differences of a configuration scaled along the axes `0` and `1`. -/
theorem gapD_scale (m : ℕ) (u : SpacetimeN (m + 1)) (a b : ℝ) (j : Fin m) :
    gapD (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b u)) j = a * gapD u j := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  change scalePt (0 : Fin 4) a (scalePt (1 : Fin 4) b (u j.succ)) 0 -
    scalePt (0 : Fin 4) a (scalePt (1 : Fin 4) b (u j.castSucc)) 0 =
      a * (u j.succ 0 - u j.castSucc 0)
  rw [scalePt_self, scalePt_self, scalePt_of_ne h01, scalePt_of_ne h01]
  ring

/-- The time gaps above `2 s₀` of a configuration scaled along the axes `0` and `1`. -/
theorem gapT_scale (m : ℕ) (u : SpacetimeN (m + 1)) (s₀ a b : ℝ) (j : Fin m) :
    gapT s₀ (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b u)) j =
      a * gapD u j - 2 * s₀ := by
  have h := gapD_scale m u a b j
  change gapD (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b u)) j - 2 * s₀ = _
  rw [h]

/-- The space differences do not see the scaling of the axis `0`. -/
theorem gapY_scale (m : ℕ) (u : SpacetimeN (m + 1)) (a b : ℝ) :
    gapY (scaleCoord (0 : Fin 4) a (scaleCoord (1 : Fin 4) b u)) =
      gapY (scaleCoord (1 : Fin 4) b u) := by
  funext j i
  change scalePt (0 : Fin 4) a (scalePt (1 : Fin 4) b (u j.succ)) i.succ -
      scalePt (0 : Fin 4) a (scalePt (1 : Fin 4) b (u j.castSucc)) i.succ =
    scalePt (1 : Fin 4) b (u j.succ) i.succ - scalePt (1 : Fin 4) b (u j.castSucc) i.succ
  rw [scalePt_of_ne (Fin.succ_ne_zero i), scalePt_of_ne (Fin.succ_ne_zero i)]

/-- The size of the list of one bump letter. -/
theorem mcNuL_bump (C_chan : ι → ℝ) (p_chan : ι → ℕ) (α : ι) {s₀ ε : ℝ} (hε : 0 < ε)
    (hεs : 2 * ε ≤ s₀) :
    mcNuL C_chan p_chan (s₀ / 2)
        (mcLettersOf [((α, bumpLetterM s₀ ε hε hεs) : MCLetterM ι (s₀ / 2))]) =
      4 * C_chan α * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ p_chan α := by
  have h1 : l1n (bumpLetterM s₀ ε hε hεs).1.g = 1 := l1n_bumpLetterM s₀ ε hε hεs
  change (List.map (fun p : ι × Letter ↦
      4 * C_chan p.1 * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ (p_chan p.1) * l1n p.2.g)
    (List.map (fun p : MCLetterM ι (s₀ / 2) ↦ (p.1, p.2.1))
      [(α, bumpLetterM s₀ ε hε hεs)])).prod = _
  rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  change 4 * C_chan α * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ p_chan α *
    l1n (bumpLetterM s₀ ε hε hεs).1.g = _
  rw [h1, mul_one]

/-! ## The supply of `hE` -/

/-- **The supply of `hE` from the words of bumps.** Let `S` be the function of the points of the
    family of the channels `αs`: at every configuration ordered in time the family on the
    products of bumps centred at it converges, as the radius goes to zero, to the product of
    the Wick phases times `S`. Then at every configuration `u` ordered in time, on every window,
    the scaling of the axis `0` of `S` is the limit at the real points of the words of bumps of
    the system at the gaps `exp z (gap of u) - 2 s₀`, differentiable and bounded by one constant
    on the window, the constant uniform in the scale of the axis `1`. -/
theorem window_limits_of_bump_words (hst : MCStanding hmc w C_chan p_chan V) {m : ℕ}
    (αs : Fin (m + 1) → ι)
    {S : SpacetimeN (m + 1) → ℝ}
    (hlim : ∀ u : SpacetimeN (m + 1), (∀ j : Fin m, 0 < gapD u j) → ∀ (ε : ℕ → ℝ)
      (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        Tendsto (fun n ↦ mcSvSingle (mcWickFunctional (S_mix := S_mix) w (m + 1) αs)
          (trS u (prodBump (ε n) (hε n) (m + 1)))) atTop
          (𝓝 ((∏ k, w (αs k)) * ((S u : ℝ) : ℂ))))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin m, 0 < gapD u j) (T : ℝ) :
    ∃ M : ℝ, ∀ v : ℝ, |v| ≤ T → ∃ F : ℕ → ℂ → ℂ,
      (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧ (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧
        ∀ s : ℝ, |s| < T → Tendsto (fun n ↦ F n s) atTop
          (𝓝 ((S (scaleCoord (0 : Fin 4) (Real.exp s)
            (scaleCoord (1 : Fin 4) (Real.exp v) u)) : ℝ) : ℂ)) := by
  -- the floor and the ceiling of the time differences
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_pos hu
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ j : Fin m, gapD u j ≤ D :=
    ⟨∑ j, gapD u j, fun j ↦ Finset.single_le_sum (f := fun j ↦ gapD u j)
      (fun i _ ↦ (hu i).le) (Finset.mem_univ j)⟩
  have hcosρ : 0 < Real.cos ρ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hρ⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (-T) * Real.cos ρ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (Real.exp_pos _) hcosρ
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = κ * δ / 4 := ⟨_, rfl⟩
  have hs₀ : 0 < s₀ := by
    rw [hs₀def]
    positivity
  have h4s : κ * δ = 4 * s₀ := by
    rw [hs₀def]
    ring
  have h2s : (0 : ℝ) < 2 * s₀ := mul_pos two_pos hs₀
  have hTH := mcWordSys_tubeHyp_of_standing hmc hst (half_pos hs₀)
  have hL := hTH.laws
  have hA := hTH.adj
  have hsym : IsSymm (mcWordSys hmc w (s₀ / 2)).T := hTH.symm
  have hG := hTH.growth
  have hDn := hTH.dense
  -- the phase
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ∏ k, w (αs k) := ⟨_, rfl⟩
  rw [← hc] at hlim
  have hcn : ‖c‖ = 1 := by
    rw [hc, norm_prod]
    exact Finset.prod_eq_one fun k _ ↦ hst.w_norm (αs k)
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hcn
    exact zero_ne_one hcn
  -- the orders and the sizes of the letters
  have hNn : ∀ (n : ℕ) (Y : Fin m → Fin 3 → ℝ),
      ∑ i, (trl mcTauM m (fun j ↦ [((αs j, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n)
        (two_rad_le s₀ n)) : MCLetterM ι (s₀ / 2))]) Y i).length ≤ m + 1 := by
    intro n Y
    rw [MellinGap.sum_ord_trl (ord := List.length) hTH.ord_tau m _ Y]
    simp
  have hVn : ∀ (n : ℕ) (Y : Fin m → Fin 3 → ℝ),
      ∏ i, mcNuL C_chan p_chan (s₀ / 2) (mcLettersOf (trl mcTauM m
        (fun j ↦ [((αs j, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n)
          (two_rad_le s₀ n)) : MCLetterM ι (s₀ / 2))]) Y i)) ≤
        ∏ j, 4 * C_chan (αs j) * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ p_chan (αs j) := by
    intro n Y
    refine (MellinGap.prod_nu_trl_le
      (nu := fun l : List (MCLetterM ι (s₀ / 2)) ↦ mcNuL C_chan p_chan (s₀ / 2) (mcLettersOf l))
      hG.nu_nonneg hTH.nu_tau m _ Y).trans ?_
    exact le_of_eq (Finset.prod_congr rfl fun j _ ↦
      mcNuL_bump C_chan p_chan (αs j) (rad_pos hs₀ n) (two_rad_le s₀ n))
  refine ⟨‖mcWickVec hmc w (mcVac ι)‖ * boxBound 2 2 m (m + 1) (2 * s₀)
    (Real.exp T * D + 2 * s₀)
      (∏ j, 4 * C_chan (αs j) * ((min 1 (2 * (s₀ / 2)))⁻¹) ^ p_chan (αs j)), fun v _ ↦ ?_⟩
  -- the complex gaps
  have hζd : Differentiable ℂ fun z : ℂ ↦ fun j : Fin m ↦
      Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ) := by
    rw [differentiable_pi]
    intro j
    exact (Complex.differentiable_exp.mul_const _).sub_const _
  have hζre : ∀ (z : ℂ) (j : Fin m),
      (Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ)).re =
        Real.exp z.re * Real.cos z.im * gapD u j - 2 * s₀ := by
    intro z j
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_re, Complex.ofReal_re]
  have hζbox : ∀ z ∈ window ρ T, ∀ j : Fin m,
      2 * s₀ ≤ (Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ)).re ∧
        ‖Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ)‖ ≤ Real.exp T * D + 2 * s₀ := by
    intro z hz j
    obtain ⟨hzi, hzr⟩ : |z.im| < ρ ∧ |z.re| < T := hz
    have hx := abs_lt.mp hzr
    have hcle : Real.cos ρ ≤ Real.cos z.im :=
      cos_le_cos_of_abs_le hzi.le (by linarith [Real.pi_pos])
    constructor
    · rw [hζre]
      have h1 : κ ≤ Real.exp z.re * Real.cos z.im := by
        rw [hκ]
        exact mul_le_mul (Real.exp_le_exp.mpr hx.1.le) hcle hcosρ.le (Real.exp_pos _).le
      have h2 : κ * δ ≤ Real.exp z.re * Real.cos z.im * gapD u j :=
        mul_le_mul h1 (hδle j) hδ.le (hκ0.le.trans h1)
      linarith
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (hu j), abs_of_pos h2s]
      have h1 : Real.exp z.re * gapD u j ≤ Real.exp T * D :=
        mul_le_mul (Real.exp_le_exp.mpr hx.2.le) (hD j) (hu j).le (Real.exp_pos _).le
      linarith
  have hmaps : ∀ z ∈ window ρ T, (fun j : Fin m ↦
      Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ)) ∈ halfN m :=
    fun z hz j ↦ lt_of_lt_of_le h2s (hζbox z hz j).1
  refine ⟨fun n z ↦ c⁻¹ * inner ℂ (mcWickVec hmc w (mcVac ι))
    ((mcWordSys hmc w (s₀ / 2)).cw m (trl mcTauM m
      (fun j ↦ [((αs j, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)) :
        MCLetterM ι (s₀ / 2))]) (gapY (scaleCoord (1 : Fin 4) (Real.exp v) u)))
      (fun j : Fin m ↦ Complex.exp z * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ))),
    fun n ↦ ?_, fun n z hz ↦ ?_, fun s hs ↦ ?_⟩
  · have h1 := ((mcWordSys hmc w (s₀ / 2)).differentiableOn_cw hL hA hsym hG m
      (trl mcTauM m (fun j ↦ [((αs j, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n)
        (two_rad_le s₀ n)) : MCLetterM ι (s₀ / 2))])
        (gapY (scaleCoord (1 : Fin 4) (Real.exp v) u)))).comp hζd.differentiableOn hmaps
    exact ((innerSL ℂ (mcWickVec hmc w (mcVac ι))).differentiable.comp_differentiableOn
      h1).const_mul _
  · have h1 := norm_cw_le_boxBound (mcWordSys hmc w (s₀ / 2)) hL hA hsym hG m _ h2s
      (hNn n (gapY (scaleCoord (1 : Fin 4) (Real.exp v) u)))
      (hVn n (gapY (scaleCoord (1 : Fin 4) (Real.exp v) u))) (hζbox z hz)
    rw [norm_mul, norm_inv, hcn, inv_one, one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  · -- the real points
    have hx := abs_lt.mp hs
    have hκs : κ ≤ Real.exp s := by
      rw [hκ]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one ρ)).trans
        (Real.exp_le_exp.mpr hx.1.le)
    have hgT : gapT s₀ (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp v) u)) =
        fun j ↦ Real.exp s * gapD u j - 2 * s₀ :=
      funext fun j ↦ gapT_scale m u s₀ _ _ j
    have htpos : ∀ j : Fin m, 0 < gapT s₀ (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp v) u)) j := by
      intro j
      rw [gapT_scale]
      have h2 : κ * δ ≤ Real.exp s * gapD u j :=
        mul_le_mul hκs (hδle j) hδ.le (Real.exp_pos s).le
      linarith
    have hgdpos : ∀ j : Fin m, 0 < gapD (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp v) u)) j := by
      intro j
      rw [gapD_scale]
      exact mul_pos (Real.exp_pos s) (hu j)
    have hζs : (fun j : Fin m ↦ Complex.exp (s : ℂ) * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ)) =
        fun j ↦ ((gapT s₀ (scaleCoord (0 : Fin 4) (Real.exp s)
          (scaleCoord (1 : Fin 4) (Real.exp v) u)) j : ℝ) : ℂ) := by
      funext j
      rw [gapT_scale]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp]
    have hval : ∀ n : ℕ, c⁻¹ * inner ℂ (mcWickVec hmc w (mcVac ι))
        ((mcWordSys hmc w (s₀ / 2)).cw m (trl mcTauM m
          (fun j ↦ [((αs j, bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)) :
            MCLetterM ι (s₀ / 2))]) (gapY (scaleCoord (1 : Fin 4) (Real.exp v) u)))
          (fun j : Fin m ↦ Complex.exp (s : ℂ) * (gapD u j : ℂ) - ((2 * s₀ : ℝ) : ℂ))) =
        c⁻¹ * mcSvSingle (mcWickFunctional (S_mix := S_mix) w (m + 1) αs)
          (trS (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp v) u))
            (prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1))) := by
      intro n
      rw [hζs, (mcWordSys hmc w (s₀ / 2)).cw_ofReal hL hA hsym hG hDn m _ htpos]
      have h1 := inner_vac_bumpWord_eq hmc hst (rad_pos hs₀ n) (two_rad_le s₀ n) m αs
        (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp v) u)) htpos
      rw [gapY_scale] at h1
      exact congrArg (fun q ↦ c⁻¹ * q) h1
    have hrad : Tendsto (rad s₀) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (rad_pos hs₀ n).le) (rad_le_pow s₀)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h2 := (hlim _ hgdpos (rad s₀) (rad_pos hs₀) hrad).const_mul c⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h2
    exact h2.congr fun n ↦ (hval n).symm

/-! ## `O(4)` invariance of the functions of the points of the family -/

/-- A configuration whose times are pairwise distinct is ordered in time by a permutation of
    its points. -/
theorem exists_perm_gapD_pos {m : ℕ} (x : SpacetimeN (m + 1))
    (hx : Function.Injective fun i : Fin (m + 1) ↦ x i 0) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), ∀ j : Fin m, 0 < gapD (x ∘ σ) j := by
  refine ⟨Tuple.sort fun i : Fin (m + 1) ↦ x i 0, fun j ↦ ?_⟩
  have hmono : Monotone ((fun i : Fin (m + 1) ↦ x i 0) ∘
      Tuple.sort fun i : Fin (m + 1) ↦ x i 0) := Tuple.monotone_sort _
  have hsm : StrictMono ((fun i : Fin (m + 1) ↦ x i 0) ∘
      Tuple.sort fun i : Fin (m + 1) ↦ x i 0) :=
    hmono.strictMono_of_injective (hx.comp (Tuple.sort _).injective)
  have h := hsm (Fin.castSucc_lt_succ (i := j))
  change 0 < x (Tuple.sort (fun i : Fin (m + 1) ↦ x i 0) j.succ) 0 -
    x (Tuple.sort (fun i : Fin (m + 1) ↦ x i 0) j.castSucc) 0
  exact sub_pos.mpr h

/-- **`O(4)` invariance of the functions of the points of a multi-channel family, from its words
    of bumps.** Functions `Sf β` of `m + 1` points, one for each tuple of channels, that are
    continuous on the configurations of distinct points (`hC`), invariant under the
    permutations of the axes (`hperm`), covariant under the permutations of the points with
    their channels (`hcov`), limits of the family on the products of bumps at the
    configurations ordered in time (`hlim`), and invariant under the one turn at the
    configurations under `r₁` (`hR`), are invariant under `O(4)` at every configuration of
    distinct points. -/
theorem o4_invariant_of_bump_words (hst : MCStanding hmc w C_chan p_chan V) {m : ℕ}
    {Sf : (Fin (m + 1) → ι) → SpacetimeN (m + 1) → ℝ} {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁)
    (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ∀ β : Fin (m + 1) → ι,
      ContinuousOn (Sf β) {x : SpacetimeN (m + 1) | Function.Injective x})
    (hperm : ∀ (β : Fin (m + 1) → ι) (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN (m + 1)),
      Function.Injective x →
        Sf β (o4EquivN (m + 1) (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = Sf β x)
    (hcov : ∀ (β : Fin (m + 1) → ι) (σ : Equiv.Perm (Fin (m + 1))) (x : SpacetimeN (m + 1)),
      Sf (β ∘ σ) (x ∘ σ) = Sf β x)
    (hlim : ∀ (β : Fin (m + 1) → ι) (u : SpacetimeN (m + 1)), (∀ j : Fin m, 0 < gapD u j) →
      ∀ (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n), Tendsto ε atTop (𝓝 0) →
        Tendsto (fun n ↦ mcSvSingle (mcWickFunctional (S_mix := S_mix) w (m + 1) β)
          (trS u (prodBump (ε n) (hε n) (m + 1)))) atTop
          (𝓝 ((∏ k, w (β k)) * ((Sf β u : ℝ) : ℂ))))
    (hR : ∀ (β : Fin (m + 1) → ι) (x : SpacetimeN (m + 1)), Function.Injective x →
      (∀ i j, |x i j| < r₁) → Sf β (rotPlane (0 : Fin 4) 1 θ x) = Sf β x)
    (β : Fin (m + 1) → ι) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN (m + 1)}
    (hx : Function.Injective x) : Sf β (o4EquivN (m + 1) Q x) = Sf β x := by
  refine o4_invariant_of_limits_in_one_direction hr₁ hρ0 hcos hsin (hC β) (hperm β) ?_ (hR β)
    Q hx
  intro y hy0 T
  obtain ⟨σ, hσ⟩ := exists_perm_gapD_pos y hy0
  obtain ⟨M, hM⟩ := window_limits_of_bump_words hmc hst (β ∘ σ) (S := Sf (β ∘ σ))
    (hlim (β ∘ σ)) hρ0 hρ (y ∘ σ) hσ T
  refine ⟨M, fun v hv ↦ ?_⟩
  obtain ⟨F, hFd, hFb, hFl⟩ := hM v hv
  refine ⟨F, hFd, hFb, fun s hs ↦ ?_⟩
  have h1 := hFl s hs
  have h2 : Sf (β ∘ σ) (scaleCoord (0 : Fin 4) (Real.exp s)
      (scaleCoord (1 : Fin 4) (Real.exp v) (y ∘ σ))) =
      Sf β (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp v) y)) :=
    hcov β σ (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp v) y))
  rwa [h2] at h1

end

end Aperanton.O4InvarianceOfTheManyPointFunctionsOfAMultiChannelFamilyFromItsWordsOfBumps4D
