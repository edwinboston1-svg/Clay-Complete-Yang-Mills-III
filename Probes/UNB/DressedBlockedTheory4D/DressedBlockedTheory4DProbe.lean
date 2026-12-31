/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DressedBlockedTheory4D

/-!
# Probe of `Aperanton.DressedBlockedTheory4D`

Known answers `K1` to `K6` of the page
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, section 16.4,
`K7` of its section 18.5 and `K8` of its section 22.3.

`K3` and `K4` are the label witness. Wilson's theory at ANY bare coupling is written as a
`DressedUVTheory` whose label `β_orth` is ANY number above the floor: no rectangle term, no patch
term, no long polymer, no large-field part, and the difference of the two couplings in `z_half`
and in the two remainders. That record is in the tube, and its defect is the library's swap defect
at the bare coupling. So membership in the tube bounds no defect.
-/

set_option autoImplicit false

namespace Aperanton.DressedBlockedTheory4DProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.OneLoopBackgroundDetShift4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D Aperanton.DressedBlockedTheory4D
open Aperanton.CovariantStapledBlockGauge4D (NonTreeLink4D)

/-- The module's own instance of this fact is local to it. -/
local instance instNeZeroTwoMulProbe (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **K1.** The record of Wilson's theory has the library's swap defect. -/
theorem k1_bareWilson_defect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L_cur : ℕ) [NeZero L_cur] (M : ℕ) [NeZero M] :
    dressedTheoryDefect4D G (bareWilsonDressedUV G hs hβ L_cur) M = swapDefect4D G s β M :=
  dressedTheoryDefect4D_bareWilson G hs hβ L_cur M

/-- **K2.** The defect of the blocked theory at side `M` is the defect before blocking at side
    `2 * M`: an identity with no hypothesis beyond the data. -/
theorem k2_block_identity
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (T : DressedUVTheory G (2 * L_c)) (M : ℕ) [NeZero M] :
    dressedTheoryDefect4D G (blockTheory G L T) M = dressedTheoryDefect4D G T (2 * M) :=
  dressedTheoryDefect_blockTheory_eq G L T M

/-- Wilson's weight at the coupling `β_bare` is `exp k` times the dressed weight at the coupling
    `β_orth` with no rectangle term, no patch term, no long polymer, and the remainder
    `wilsonAction4D s (β_bare - β_orth) - k`. -/
private theorem density {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β_bare β_orth k : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β_bare U =
      Real.exp k * dressedBoltzmann4D s (β_orth - 8 * 0) 0
        (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx 2 → G ↦ β_orth * 0 + 0) U' +
          pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) U' +
          (wilsonAction4D s (β_bare - β_orth) U' - k)) U + 0 := by
  unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D pinnedLongPolymerAction4D
    wilsonBoltzmann4D wilsonAction4D
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, Finset.sum_const_zero,
    ← Real.exp_add]
  congr 1
  ring

/-- The same with the constant written as a square, the form of the full box. -/
private theorem density_sq {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β_bare β_orth a : ℝ) (V : Link4D N → G) :
    wilsonBoltzmann4D s β_bare V =
      Real.exp a ^ 2 * dressedBoltzmann4D s (β_orth - 8 * 0) 0
        (fun V' ↦ localPatchAction4D (fun _ : PatchLinkIdx 2 → G ↦ β_orth * 0 + 0) V' +
          pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) V' +
          (wilsonAction4D s (β_bare - β_orth) V' - (a + a))) V + 0 := by
  rw [sq, ← Real.exp_add]
  exact density s β_bare β_orth (a + a) V

/-- The Wilson action is continuous in the configuration. -/
private theorem continuous_wilsonAction4D' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (δ : ℝ) :
    Continuous (wilsonAction4D (N := N) s δ) :=
  continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))

/-- The polymer norm of the zero activity is zero. -/
private theorem polymerBanachNorm_zero {ι : Type*} [Fintype ι] (κ : ℝ) (size : ι → ℕ) :
    polymerBanachNorm κ size (fun _ ↦ (0 : ℝ)) = 0 := by
  unfold polymerBanachNorm
  simp

/-- The Wilson action of the vacuum configuration on the half box of side `M`. -/
private noncomputable def vacAct {G : Type*} [Group G] (s : G → ℝ) (δ : ℝ) (M : ℕ) [NeZero M] :
    ℝ :=
  wilsonAction4D (N := boxHalf4D M) s δ (fun _ ↦ (1 : G))

/-- Wilson's theory at the coupling `β_bare`, as a dressed record with the label `β_orth`. -/
private noncomputable def wilsonAsDressed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β_bare : ℝ} (hβ : 0 ≤ β_bare) (β_orth : ℝ)
    (M : ℕ) [NeZero M] : DressedUVTheory G M where
  sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β_bare
  β_orth := β_orth
  c_rect := 0
  Φ_cl := fun _ ↦ 0
  Φ_loc := fun _ ↦ 0
  W_pin_h := fun _ _ ↦ 0
  W_pin_f := fun _ _ ↦ 0
  K_poly_h := fun _ ↦ 0
  K_poly := fun _ ↦ 0
  hΦ_cl_cont := continuous_const
  hΦ_cl_vac := rfl
  hΦ_cont := continuous_const
  hW_h_cont := fun _ ↦ continuous_const
  hW_f_cont := fun _ ↦ continuous_const
  hW_h_long := fun _ _ _ ↦ rfl
  hW_f_long := fun _ _ _ ↦ rfl
  hW_h_pinned := fun _ _ _ ↦ rfl
  hW_f_pinned := fun _ _ _ ↦ rfl
  hK_h_nonneg := fun _ ↦ le_rfl
  hK_h_pinned := fun _ _ ↦ rfl
  hW_h_le_K := fun _ _ ↦ by simp
  hK_nonneg := fun _ ↦ le_rfl
  hK_pinned := fun _ _ ↦ rfl
  hW_f_le_K := fun _ _ ↦ by simp
  s_plaq := s
  hs_cont := hs
  β_bare := β_bare
  hβ_bare := hβ
  sharpnesses := []
  hsharp_pos := by intro _ h; cases h
  hpush := rfl
  hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
  z_half := Real.exp (vacAct s (β_bare - β_orth) M)
  hz_half_pos := Real.exp_pos _
  R_wrap_h := fun U ↦ wilsonAction4D s (β_bare - β_orth) U - vacAct s (β_bare - β_orth) M
  R_wrap_f := fun V ↦ wilsonAction4D s (β_bare - β_orth) V -
    (vacAct s (β_bare - β_orth) M + vacAct s (β_bare - β_orth) M)
  E_lf_h := fun _ ↦ 0
  E_lf_f := fun _ ↦ 0
  hR_h_cont := (continuous_wilsonAction4D' hs _).sub continuous_const
  hR_f_cont := (continuous_wilsonAction4D' hs _).sub continuous_const
  hE_h_cont := continuous_const
  hE_f_cont := continuous_const
  hE_h_nonneg := fun _ ↦ le_rfl
  hE_f_nonneg := fun _ ↦ le_rfl
  hR_h_vac := by
    change wilsonAction4D s (β_bare - β_orth) (fun _ ↦ (1 : G)) -
      vacAct s (β_bare - β_orth) M = 0
    unfold vacAct
    exact sub_self _
  hdensity_half := fun U ↦ by
    change wilsonBoltzmann4D s β_bare U = _
    exact density s β_bare β_orth (vacAct s (β_bare - β_orth) M) U
  hdensity_full := fun V ↦ by
    change wilsonBoltzmann4D s β_bare V = _
    exact density_sq s β_bare β_orth (vacAct s (β_bare - β_orth) M) V

/-- A record whose label `β_orth` is above the floor and whose rectangle coefficient, polymer
    bounds and patch potential are zero is in the tube. The tube reads these five fields of the
    record and no other. -/
private theorem inDressedUVTube_of_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    (T : DressedUVTheory G M) (hβ : betaUVFloor G L ≤ T.β_orth)
    (hc : T.c_rect = 0) (hK : T.K_poly = fun _ ↦ 0) (hKh : T.K_poly_h = fun _ ↦ 0)
    (hΦ : T.Φ_loc = fun _ ↦ 0) :
    InDressedUVTube G L T := by
  obtain ⟨_, hfloor_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < T.β_orth := lt_of_lt_of_le hfloor_pos hβ
  have hΔ_nn : 0 ≤ cRectGenUV G L := by
    unfold cRectGenUV
    exact (oneLoopBetaShift2_pos G L).1.le
  have hrect : |(0 : ℝ)| ≤ 4 * cRectGenUV G L / T.β_orth := by
    rw [abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hΔ_nn) hβ_pos.le
  have h2 : (0 : ℝ) ≤ 2 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  have h4 : (0 : ℝ) ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  have h8 : (0 : ℝ) ≤ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  unfold InDressedUVTube
  rw [hc, hK, hKh, hΦ]
  refine ⟨⟨hβ, hrect, ?_⟩, ⟨hβ, hrect, ?_⟩, ?_, ?_⟩
  · exact (polymerBanachNorm_zero _ _).le.trans h2
  · exact (polymerBanachNorm_zero _ _).le.trans h2
  · intro p
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact h4
  · intro s ω g g'
    change |(0 : ℝ) - 0| ≤ _
    rw [sub_self, abs_zero]
    exact h8

/-- **K3, THE LABEL WITNESS.** For a bare coupling `β_bare ≥ 0` and ANY label `β_orth` above the
    floor there is a record of Wilson's theory at `β_bare` that carries the label `β_orth` and is
    in the tube. One theory carries every label above the floor. -/
theorem k3_label_witness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G → ℝ} (hs : Continuous s) {β_bare : ℝ} (hβ : 0 ≤ β_bare)
    {β_orth : ℝ} (hfloor : betaUVFloor G L ≤ β_orth) (M : ℕ) [NeZero M] :
    ∃ T : DressedUVTheory G M,
      T.sideTheory = GradedBridgeReduction4D.wilsonTheory G hs β_bare ∧
      T.β_orth = β_orth ∧ InDressedUVTube G L T :=
  ⟨wilsonAsDressed hs hβ β_orth M, rfl, rfl,
    inDressedUVTube_of_zero L _ hfloor rfl rfl rfl rfl⟩

/-- **K4.** The defect of that member of the tube is the library's swap defect at the bare
    coupling, at every side: the label `β_orth` does not enter it. -/
theorem k4_defect_of_the_witness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G → ℝ} (hs : Continuous s) {β_bare : ℝ} (hβ : 0 ≤ β_bare)
    {β_orth : ℝ} (hfloor : betaUVFloor G L ≤ β_orth) (M : ℕ) [NeZero M] :
    ∃ T : DressedUVTheory G M,
      T.β_orth = β_orth ∧ InDressedUVTube G L T ∧
      ∀ (M' : ℕ) [NeZero M'], dressedTheoryDefect4D G T M' = swapDefect4D G s β_bare M' :=
  ⟨wilsonAsDressed hs hβ β_orth M, rfl,
    inDressedUVTube_of_zero L _ hfloor rfl rfl rfl rfl,
    fun M' _ ↦ GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hβ M'⟩

/-- **K5.** The step theorem at its two hypotheses: the tube of the blocked record and the fall
    of the label. -/
theorem k5_step_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {L_c : ℕ} [NeZero L_c] (hLc : 4 ≤ L_c)
    (T : DressedUVTheory G (2 * L_c)) (htube : InDressedUVTube G L T)
    (hβ_step : betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth) :
    InDressedUVTube G L (blockTheory G L T) ∧ (blockTheory G L T).β_orth < T.β_orth :=
  ⟨(blockTheory_step_dressedTube G L hLc T htube hβ_step).1,
    (blockTheory_step_dressedTube G L hLc T htube hβ_step).2.1⟩

/-- **K6.** The floor is at least four, and the decay rate is positive for positive arguments. -/
theorem k6_floor_and_rate
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {c₀ K₀ R : ℝ} (hc₀ : 0 < c₀) (hK₀ : 0 < K₀) (hR : 0 < R) :
    4 ≤ betaUVFloor G L ∧ 0 < ctRate c₀ K₀ R :=
  ⟨(betaUVFloor_ge_four_and_pos G L).1, ctRate_pos hc₀ hK₀ hR⟩

/-- **K7.** The bridge at its hypotheses: pointwise bounds on the long polymers and on the
    remainders, and bounds on the integrals of the two large-field parts against the lattice
    measure, give a dressed defect whose total remainders are at most `1 / 640` and
    `2 * (1 / 640)`. -/
theorem k7_bridge_at_its_hypotheses
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L_c r₀ : ℕ} [NeZero L_c]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {K_long_h R_wrap_h E_lf_h : (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_long_f R_wrap_f E_lf_f : (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKl_h : Continuous K_long_h) (hRw_h : Continuous R_wrap_h)
    (hKl_f : Continuous K_long_f) (hRw_f : Continuous R_wrap_f)
    {z_half ε_long ε_w ε_lf : ℝ} (hz : 0 < z_half)
    (hε_lf0 : 0 ≤ ε_lf) (hε_lf_cap : ε_lf ≤ 1 / 4)
    (hbud : ε_long + ε_w + 2 * ε_lf ≤ 1 / 640)
    (hKl_h_bd : ∀ U, |K_long_h U| ≤ ε_long)
    (hKl_f_bd : ∀ V, |K_long_f V| ≤ 2 * ε_long)
    (hRw_h_bd : ∀ U, |R_wrap_h U| ≤ ε_w)
    (hRw_f_bd : ∀ V, |R_wrap_f V| ≤ 2 * ε_w)
    (P : GradedBridgeReduction4D.BoxPair G L_c)
    (hP_half : ∀ U, P.half U =
      z_half * dressedBoltzmann4D s β c_rect
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U') U + E_lf_h U)
    (hP_full : ∀ V, P.full V =
      z_half ^ 2 * dressedBoltzmann4D s β c_rect
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V') V + E_lf_f V)
    (hElf_h_bd : |∫ U, E_lf_h U ∂(linkHaar4D G (boxHalf4D L_c))| ≤
      ε_lf * (z_half * dressedPartition4D G s β c_rect (boxHalf4D L_c)
        (fun U' ↦ localPatchAction4D Φ U' + K_long_h U' + R_wrap_h U')))
    (hElf_f_bd : |∫ V, E_lf_f V ∂(linkHaar4D G (boxFull4D L_c))| ≤
      (2 * ε_lf) * (z_half ^ 2 * dressedPartition4D G s β c_rect (boxFull4D L_c)
        (fun V' ↦ localPatchAction4D Φ V' + K_long_f V' + R_wrap_f V'))) :
    ∃ (K_h : (Link4D (boxHalf4D L_c) → G) → ℝ) (K_f : (Link4D (boxFull4D L_c) → G) → ℝ),
      (∀ U, |K_h U| ≤ 1 / 640) ∧ (∀ V, |K_f V| ≤ 2 * (1 / 640)) ∧
      GradedBridgeReduction4D.pairDefect G P =
        dressedSwapDefect4D G s β c_rect L_c
          (fun U ↦ localPatchAction4D Φ U + K_h U)
          (fun V ↦ localPatchAction4D Φ V + K_f V) := by
  obtain ⟨K_h, K_f, _, _, hh, hf, heq⟩ :=
    additive_lf_dressedSwapDefect4D_bridge G hs β c_rect hΦ hKl_h hRw_h hKl_f hRw_f hz
      hε_lf0 hε_lf_cap hbud hKl_h_bd hKl_f_bd hRw_h_bd hRw_f_bd P hP_half hP_full
      hElf_h_bd hElf_f_bd
  exact ⟨K_h, K_f, hh, hf, heq⟩

/-- **K8.** `B1`: the flat Hessian of this text is block-diagonal in the Lie index, and each block
    is `β_orth` times the cell Hessian of the first text carried to the non-tree links by
    `nonTreeCellEquiv`. The two matrices are one matrix. -/
theorem k8_flat_hessian_is_the_cell_hessian
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (d_lie : ℕ) (β_orth a_blk : ℝ)
    (w₁ w₂ : NonTreeLink4D Nc Nf) (α α' : Fin d_lie) :
    nonTreeFlatHessian4D d_lie β_orth a_blk (w₁, α) (w₂, α') =
      if α = α' then
        β_orth * nonTreeHessMat Nc a_blk ((nonTreeCellEquiv hNf).symm w₁)
          ((nonTreeCellEquiv hNf).symm w₂)
      else 0 :=
  nonTreeFlatHessian4D_eq_nonTreeHessMat hNf d_lie β_orth a_blk w₁ w₂ α α'

end Aperanton.DressedBlockedTheory4DProbe
