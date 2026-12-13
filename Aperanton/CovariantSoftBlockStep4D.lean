/-
  CovariantSoftBlockStep4D: the soft block step with an explicit kernel, as far as it is exact
  (the slope page's sections 127 and 128; the plan of 2026-11-20 06:4x, Front 1A, pursued on
  the operator's word and adjusted; seat iii-5e, 2026-11-20).

  For a compact group `G` and a continuous `s`:

  * SB1 `softLinkKer`, `integral_softLinkKer`: the link kernel
    `exp (a · s (W⁻¹ · V)) / ∫ exp (a · s)` is continuous, positive, and integrates to `1` in
    `V` at every `W`.
  * SB2 `softBlockKer`, `integral_softBlockKer`: for every continuous block map `B`, the product
    of the link kernels over the coarse links is a continuous nonnegative Markov kernel.
  * SB3 `pathBlockConf`: the path block map (the coarse link `(x, μ)` reads
    `U (2x, μ) · U (2x + μ̂, μ)`) is continuous.
  * SB4 `swapDefect4D_softBlock_eq`, `ymExpect4D_decoration`, `swapDefect4D_decoration_eq`: the
    exact step.  The swap defect of the fine side is the defect of the explicit coarse weights;
    the Wilson mean, at any coupling `b`, of the decoration of ANY continuous Markov kernel is
    `Z_fine (β) / Z_coarse (b)`: it does not depend on the kernel; and the fine defect is the
    coarse Wilson defect at `b` plus the defect of the decoration.
  * SB5 `swapDefect4D_le_of_decoration_means`, `swapDefect4D_le_iff_decoration_means`: a sandwich
    of the MEANS of the decoration with one constant gives the transfer inequality, AND IS
    EQUIVALENT TO IT.
  * SB6 `swapDefect4D_softBlock_transfer`: the kernel's soft block transfer (HB3 of
    `HotOrbitAndSoftBlock4D`) at the explicit kernels; its hypotheses are the pointwise
    sandwiches on two regular sets with the two tails.
  * SB7 `ymExpect4D_decoration_le_of_pointwise`, `le_ymExpect4D_decoration_of_pointwise`,
    `swapDefect4D_le_of_pointwise`: a pointwise sandwich of the coarse weight on every coarse
    configuration implies the sandwich of the means, hence the transfer.

  WHAT IT IS NOT.  A block step.  SB4 and SB5 say that at the level of the means a block kernel
  carries nothing: the sandwich of the means is the transfer inequality itself, whatever the
  kernel, and by SB7 the pointwise sandwich asks more than that for the same conclusion.  The
  content of a step is below that level, in the local structure of the coarse weight; none of
  it is here, and the one-loop shift is not extracted.  Every row holds for every compact
  group, the circle included.  `(UNB)` is not proved.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.HotOrbitAndSoftBlock4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.HotOrbitAndSoftBlock4D

namespace Aperanton.CovariantSoftBlockStep4D

noncomputable section

/-! ## 1. SB1: the link kernel -/

section LinkKernel

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The normalisation of the link kernel: `∫ exp (a · s)`. -/
def softLinkNorm (s : G → ℝ) (a : ℝ) : ℝ :=
  ∫ g : G, Real.exp (a * s g) ∂(probHaar G)

theorem softLinkNorm_pos {s : G → ℝ} (hs : Continuous s) (a : ℝ) : 0 < softLinkNorm G s a := by
  unfold softLinkNorm
  have hc : Continuous fun g : G ↦ Real.exp (a * s g) :=
    Real.continuous_exp.comp (continuous_const.mul hs)
  exact integral_exp_pos
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The link kernel: `exp (a · s (W⁻¹ · V))` over its normalisation. -/
def softLinkKer (s : G → ℝ) (a : ℝ) (V W : G) : ℝ :=
  Real.exp (a * s (W⁻¹ * V)) / softLinkNorm G s a

theorem softLinkKer_pos {s : G → ℝ} (hs : Continuous s) (a : ℝ) (V W : G) :
    0 < softLinkKer G s a V W :=
  div_pos (Real.exp_pos _) (softLinkNorm_pos G hs a)

theorem continuous_softLinkKer {s : G → ℝ} (hs : Continuous s) (a : ℝ) :
    Continuous fun p : G × G ↦ softLinkKer G s a p.1 p.2 := by
  unfold softLinkKer
  exact (Real.continuous_exp.comp
    (continuous_const.mul (hs.comp (continuous_snd.inv.mul continuous_fst)))).div_const _

/-- **SB1.**  The link kernel integrates to `1` in its first variable, at every second one. -/
theorem integral_softLinkKer {s : G → ℝ} (hs : Continuous s) (a : ℝ) (W : G) :
    ∫ V : G, softLinkKer G s a V W ∂(probHaar G) = 1 := by
  unfold softLinkKer
  rw [integral_div]
  have h := integral_mul_left_eq_self (μ := probHaar G) (fun g : G ↦ Real.exp (a * s g)) W⁻¹
  rw [h]
  exact div_self (softLinkNorm_pos G hs a).ne'

/-! ## 2. SB2: the product kernel of a block map -/

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]

/-- The soft block kernel of a block map: the product of the link kernels over the coarse
links. -/
def softBlockKer (s : G → ℝ) (a : ℝ) (B : (Link4D Nf → G) → (Link4D Nc → G))
    (U : Link4D Nf → G) (V : Link4D Nc → G) : ℝ :=
  ∏ ℓ : Link4D Nc, softLinkKer G s a (V ℓ) (B U ℓ)

theorem softBlockKer_nonneg {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (B : (Link4D Nf → G) → (Link4D Nc → G)) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    0 ≤ softBlockKer G s a B U V :=
  Finset.prod_nonneg fun ℓ _ ↦ (softLinkKer_pos G hs a (V ℓ) (B U ℓ)).le

theorem continuous_softBlockKer {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {B : (Link4D Nf → G) → (Link4D Nc → G)} (hB : Continuous B) :
    Continuous (Function.uncurry (softBlockKer G s a B)) := by
  change Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦
    ∏ ℓ : Link4D Nc, softLinkKer G s a (p.2 ℓ) (B p.1 ℓ)
  refine continuous_finsetProd _ fun ℓ _ ↦ ?_
  have h1 : Continuous fun p : (Link4D Nf → G) × (Link4D Nc → G) ↦ (p.2 ℓ, B p.1 ℓ) :=
    ((continuous_apply ℓ).comp continuous_snd).prodMk
      ((continuous_apply ℓ).comp (hB.comp continuous_fst))
  exact (continuous_softLinkKer G hs a).comp h1

/-- **SB2.**  The soft block kernel of every block map is a Markov kernel. -/
theorem integral_softBlockKer {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (B : (Link4D Nf → G) → (Link4D Nc → G)) (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, softBlockKer G s a B U V ∂(linkHaar4D G Nc) = 1 := by
  unfold softBlockKer linkHaar4D
  rw [integral_fintype_prod_eq_prod
    (fun (ℓ : Link4D Nc) (v : G) ↦ softLinkKer G s a v (B U ℓ))]
  exact Finset.prod_eq_one fun ℓ _ ↦ integral_softLinkKer G hs a (B U ℓ)

end LinkKernel

/-! ## 3. SB3: the path block map -/

section PathBlock

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The site of the fine box with every coordinate doubled. -/
def dblSite4D {Nc Nf : Fin 4 → ℕ} (x : Site4D Nc) : Site4D Nf :=
  fun μ ↦ ((2 * ZMod.val (x μ) : ℕ) : ZMod (Nf μ))

/-- The path block map: the coarse link `(x, μ)` reads the product of the two fine links of
the direction `μ` that leave the doubled site. -/
def pathBlockConf {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → G) : Link4D Nc → G :=
  fun ℓ ↦ U (dblSite4D ℓ.1, ℓ.2) * U (shiftSite4D (dblSite4D ℓ.1) ℓ.2, ℓ.2)

/-- **SB3.**  The path block map is continuous. -/
theorem continuous_pathBlockConf {Nf Nc : Fin 4 → ℕ} :
    Continuous (pathBlockConf G (Nf := Nf) (Nc := Nc)) :=
  continuous_pi fun _ ↦ (continuous_apply _).mul (continuous_apply _)

end PathBlock

/-! ## 4. SB4: the exact step -/

section Step

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **SB4, first half.**  At `β ≥ 0`, with the soft block kernels of two continuous block maps
on the half and full boxes, the swap defect of the fine side is the defect of the coarse
weights. -/
theorem swapDefect4D_softBlock_eq {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ)
    {B_h : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G)}
    {B_f : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G)}
    (hBh : Continuous B_h) (hBf : Continuous B_f) {β : ℝ} (hβ : 0 ≤ β) :
    2 * Real.log (∫ V, coarseBoltzmann4D G (softBlockKer G s a B_h) s β V
        ∂(linkHaar4D G (boxHalf4D L_c))) -
      Real.log (∫ V, coarseBoltzmann4D G (softBlockKer G s a B_f) s β V
        ∂(linkHaar4D G (boxFull4D L_c))) =
      swapDefect4D G s β L_f :=
  swapDefect4D_soft_block_eq G (continuous_softBlockKer G hs a hBh)
    (continuous_softBlockKer G hs a hBf) (integral_softBlockKer G hs a B_h)
    (integral_softBlockKer G hs a B_f) hs hβ

/-- The decoration of a block kernel: the coarse weight over the Wilson weight at the coupling
`b`. -/
def decoration {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (s : G → ℝ) (β b : ℝ)
    (V : Link4D Nc → G) : ℝ :=
  coarseBoltzmann4D G K s β V / wilsonBoltzmann4D s b V

omit [T2Space G] [SecondCountableTopology G] in
/-- The Wilson weight at `b` times the decoration is the coarse weight. -/
theorem wilson_mul_decoration {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ) (s : G → ℝ) (β b : ℝ)
    (V : Link4D Nc → G) :
    wilsonBoltzmann4D s b V * decoration G K s β b V = coarseBoltzmann4D G K s β V := by
  unfold decoration
  have hpos : 0 < wilsonBoltzmann4D s b V := Real.exp_pos _
  field_simp

omit [T2Space G] in
/-- **SB4, the mean of the decoration does not depend on the kernel.**  For every continuous
Markov kernel, the Wilson mean at the coupling `b` of its decoration is the partition function
of the fine box at `β` over the partition function of the coarse box at `b`. -/
theorem ymExpect4D_decoration {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K))
    (hK_norm : ∀ U : Link4D Nf → G, ∫ V : Link4D Nc → G, K U V ∂(linkHaar4D G Nc) = 1)
    {s : G → ℝ} (hs : Continuous s) (β b : ℝ) :
    ymExpect4D G s b Nc (decoration G K s β b) =
      wilsonPartition4D G s β Nf / wilsonPartition4D G s b Nc := by
  unfold ymExpect4D
  congr 1
  rw [← wilsonPartition4D_soft_block_eq G hK_cont hK_norm hs β]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦
    wilson_mul_decoration G K s β b V)

/-- **SB4, second half.**  The swap defect of the fine side at `β` is the swap defect of the
coarse side at any coupling `b ≥ 0` plus the defect of the decoration. -/
theorem swapDefect4D_decoration_eq {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) :
    swapDefect4D G s β L_f = swapDefect4D G s b L_c +
      (2 * Real.log (ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b)) -
        Real.log (ymExpect4D G s b (boxFull4D L_c) (decoration G K_full s β b))) := by
  rw [ymExpect4D_decoration G hKh_cont hKh_norm hs β b,
    ymExpect4D_decoration G hKf_cont hKf_norm hs β b]
  have hZfh := wilsonPartition4D_pos G hs β (boxHalf4D L_f)
  have hZff := wilsonPartition4D_pos G hs β (boxFull4D L_f)
  have hZch := wilsonPartition4D_pos G hs b (boxHalf4D L_c)
  have hZcf := wilsonPartition4D_pos G hs b (boxFull4D L_c)
  rw [Real.log_div hZfh.ne' hZch.ne', Real.log_div hZff.ne' hZcf.ne']
  have hLf : 0 < L_f := Nat.pos_of_ne_zero (NeZero.ne L_f)
  have hLc : 0 < L_c := Nat.pos_of_ne_zero (NeZero.ne L_c)
  unfold swapDefect4D
  simp only [hLf, hLc, ↓reduceDIte, max_eq_left hβ, max_eq_left hb]
  ring

/-! ## 5. SB5: the sandwich of the means is the transfer inequality itself -/

/-- **SB5.**  A sandwich of the means of the decoration, with one positive constant `Z₀` (the
half box below `Z₀ e^{ε_h}`, the full box above `Z₀² e^{-ε_f}`), gives the transfer
inequality. -/
theorem swapDefect4D_le_of_decoration_means {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s) {β b Z₀ ε_h ε_f : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hZ₀ : 0 < Z₀)
    (hhalf : ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b) ≤
      Z₀ * Real.exp ε_h)
    (hfull : Z₀ ^ 2 * Real.exp (-ε_f) ≤
      ymExpect4D G s b (boxFull4D L_c) (decoration G K_full s β b)) :
    swapDefect4D G s β L_f ≤ swapDefect4D G s b L_c + 2 * ε_h + ε_f := by
  rw [swapDefect4D_decoration_eq G hKh_cont hKf_cont hKh_norm hKf_norm hs hβ hb]
  have hmh : 0 < ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b) := by
    rw [ymExpect4D_decoration G hKh_cont hKh_norm hs β b]
    exact div_pos (wilsonPartition4D_pos G hs β _) (wilsonPartition4D_pos G hs b _)
  have h1 : Real.log (ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b)) ≤
      Real.log Z₀ + ε_h := by
    have h := Real.log_le_log hmh hhalf
    rwa [Real.log_mul hZ₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have h2 : 2 * Real.log Z₀ - ε_f ≤
      Real.log (ymExpect4D G s b (boxFull4D L_c) (decoration G K_full s β b)) := by
    have hpos : 0 < Z₀ ^ 2 * Real.exp (-ε_f) := mul_pos (pow_pos hZ₀ 2) (Real.exp_pos _)
    have h := Real.log_le_log hpos hfull
    rwa [Real.log_mul (pow_pos hZ₀ 2).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Nat.cast_ofNat, ← sub_eq_add_neg] at h
  linarith

/-- **SB5, THE CONVERSE: THE SANDWICH OF THE MEANS IS THE TRANSFER INEQUALITY ITSELF.**  The
transfer inequality holds exactly when the means of the decoration admit the sandwich with one
positive constant.  At the level of the means a block kernel carries nothing. -/
theorem swapDefect4D_le_iff_decoration_means {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s) {β b ε_h ε_f : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) :
    swapDefect4D G s β L_f ≤ swapDefect4D G s b L_c + 2 * ε_h + ε_f ↔
      ∃ Z₀ : ℝ, 0 < Z₀ ∧
        ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b) ≤ Z₀ * Real.exp ε_h ∧
        Z₀ ^ 2 * Real.exp (-ε_f) ≤
          ymExpect4D G s b (boxFull4D L_c) (decoration G K_full s β b) := by
  constructor
  · intro hD
    rw [swapDefect4D_decoration_eq G hKh_cont hKf_cont hKh_norm hKf_norm hs hβ hb] at hD
    set mh := ymExpect4D G s b (boxHalf4D L_c) (decoration G K_half s β b) with hmh_def
    set mf := ymExpect4D G s b (boxFull4D L_c) (decoration G K_full s β b) with hmf_def
    have hmh : 0 < mh := by
      rw [hmh_def, ymExpect4D_decoration G hKh_cont hKh_norm hs β b]
      exact div_pos (wilsonPartition4D_pos G hs β _) (wilsonPartition4D_pos G hs b _)
    have hmf : 0 < mf := by
      rw [hmf_def, ymExpect4D_decoration G hKf_cont hKf_norm hs β b]
      exact div_pos (wilsonPartition4D_pos G hs β _) (wilsonPartition4D_pos G hs b _)
    refine ⟨mh * Real.exp (-ε_h), mul_pos hmh (Real.exp_pos _), ?_, ?_⟩
    · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · have hlog : Real.log ((mh * Real.exp (-ε_h)) ^ 2 * Real.exp (-ε_f)) ≤ Real.log mf := by
        rw [Real.log_mul (pow_pos (mul_pos hmh (Real.exp_pos _)) 2).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_pow, Nat.cast_ofNat,
          Real.log_mul hmh.ne' (Real.exp_pos _).ne', Real.log_exp]
        linarith
      exact (Real.log_le_log_iff
        (mul_pos (pow_pos (mul_pos hmh (Real.exp_pos _)) 2) (Real.exp_pos _)) hmf).mp hlog
  · rintro ⟨Z₀, hZ₀, hhalf, hfull⟩
    exact swapDefect4D_le_of_decoration_means G hKh_cont hKf_cont hKh_norm hKf_norm hs hβ hb
      hZ₀ hhalf hfull

/-! ## 6. SB6: the kernel's pointwise transfer at the explicit kernels -/

/-- **SB6.**  The soft block transfer of `HotOrbitAndSoftBlock4D` (HB3) at the soft block
kernels of two continuous block maps.  Its hypotheses are HB3's: the pointwise sandwiches of
the coarse weights on two regular sets, with the two tails. -/
theorem swapDefect4D_softBlock_transfer {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c] {s : G → ℝ}
    (hs : Continuous s) (a : ℝ)
    {B_h : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G)}
    {B_f : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G)}
    (hBh : Continuous B_h) (hBf : Continuous B_f)
    {β b_eff Z₀ ε_h ε_f θ_h δ : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b_eff) (hZ₀ : 0 < Z₀)
    (hθ_nn : 0 ≤ θ_h) (hθ_half : θ_h ≤ 1 / 2)
    (hδ_nn : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    {Ω_half : Set (Link4D (boxHalf4D L_c) → G)} (hΩh : MeasurableSet Ω_half)
    {Ω_full : Set (Link4D (boxFull4D L_c) → G)} (hΩf : MeasurableSet Ω_full)
    (hhalf_up : ∀ V ∈ Ω_half,
      coarseBoltzmann4D G (softBlockKer G s a B_h) s β V ≤
        Z₀ * Real.exp ε_h * wilsonBoltzmann4D s b_eff V)
    (hhalf_tail :
      (∫ V in Ω_halfᶜ, coarseBoltzmann4D G (softBlockKer G s a B_h) s β V
        ∂(linkHaar4D G (boxHalf4D L_c))) ≤
        θ_h * wilsonPartition4D G s β (boxHalf4D L_f))
    (hfull_lo : ∀ V ∈ Ω_full,
      Z₀ ^ 2 * Real.exp (-ε_f) * wilsonBoltzmann4D s b_eff V ≤
        coarseBoltzmann4D G (softBlockKer G s a B_f) s β V)
    (hfull_reg :
      (1 - δ) * wilsonPartition4D G s b_eff (boxFull4D L_c) ≤
        ∫ V in Ω_full, wilsonBoltzmann4D s b_eff V ∂(linkHaar4D G (boxFull4D L_c))) :
    swapDefect4D G s β L_f ≤
      swapDefect4D G s b_eff L_c + 2 * ε_h + ε_f + 4 * θ_h + 2 * δ :=
  swapDefect4D_soft_block_transfer G (continuous_softBlockKer G hs a hBh)
    (continuous_softBlockKer G hs a hBf) (softBlockKer_nonneg G hs a B_h)
    (softBlockKer_nonneg G hs a B_f) (integral_softBlockKer G hs a B_h)
    (integral_softBlockKer G hs a B_f) hs hβ hb hZ₀ hθ_nn hθ_half hδ_nn hδ_half hΩh hΩf
    hhalf_up hhalf_tail hfull_lo hfull_reg

/-! ## 7. SB7: the pointwise sandwich implies the sandwich of the means -/

omit [T2Space G] in
/-- The coarse weight of a continuous kernel is continuous. -/
theorem continuous_coarseBoltzmann4D {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (coarseBoltzmann4D G K s β) := by
  unfold coarseBoltzmann4D
  exact continuous_integral_compact (linkHaar4D G Nf)
    (fun V U ↦ K U V * wilsonBoltzmann4D s β U)
    ((hK_cont.comp (Continuous.prodMk continuous_snd continuous_fst)).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd))

/-- **SB7, upper.**  A pointwise bound of the coarse weight by `c` times the Wilson weight at
`b` bounds the mean of the decoration by `c`. -/
theorem ymExpect4D_decoration_le_of_pointwise {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) {s : G → ℝ} (hs : Continuous s) {β b c : ℝ}
    (hpt : ∀ V, coarseBoltzmann4D G K s β V ≤ c * wilsonBoltzmann4D s b V) :
    ymExpect4D G s b Nc (decoration G K s β b) ≤ c := by
  unfold ymExpect4D
  rw [div_le_iff₀ (wilsonPartition4D_pos G hs b Nc)]
  have hC := integrable_continuous_linkHaar4D G (continuous_coarseBoltzmann4D G hK_cont hs β)
  have hW := integrable_continuous_linkHaar4D G
    (continuous_wilsonBoltzmann4D G (N := Nc) hs b)
  calc ∫ V, wilsonBoltzmann4D s b V * decoration G K s β b V ∂(linkHaar4D G Nc)
      = ∫ V, coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) :=
        integral_congr_ae (Filter.Eventually.of_forall fun V ↦
          wilson_mul_decoration G K s β b V)
    _ ≤ ∫ V, c * wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc) :=
        integral_mono hC (hW.const_mul c) hpt
    _ = c * wilsonPartition4D G s b Nc := by rw [integral_const_mul, wilsonPartition4D]

/-- **SB7, lower.**  A pointwise bound of the coarse weight from below by `c` times the Wilson
weight at `b` bounds the mean of the decoration from below by `c`. -/
theorem le_ymExpect4D_decoration_of_pointwise {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) {s : G → ℝ} (hs : Continuous s) {β b c : ℝ}
    (hpt : ∀ V, c * wilsonBoltzmann4D s b V ≤ coarseBoltzmann4D G K s β V) :
    c ≤ ymExpect4D G s b Nc (decoration G K s β b) := by
  unfold ymExpect4D
  rw [le_div_iff₀ (wilsonPartition4D_pos G hs b Nc)]
  have hC := integrable_continuous_linkHaar4D G (continuous_coarseBoltzmann4D G hK_cont hs β)
  have hW := integrable_continuous_linkHaar4D G
    (continuous_wilsonBoltzmann4D G (N := Nc) hs b)
  calc c * wilsonPartition4D G s b Nc
      = ∫ V, c * wilsonBoltzmann4D s b V ∂(linkHaar4D G Nc) := by
        rw [integral_const_mul, wilsonPartition4D]
    _ ≤ ∫ V, coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) :=
        integral_mono (hW.const_mul c) hC hpt
    _ = ∫ V, wilsonBoltzmann4D s b V * decoration G K s β b V ∂(linkHaar4D G Nc) :=
        (integral_congr_ae (Filter.Eventually.of_forall fun V ↦
          wilson_mul_decoration G K s β b V)).symm

/-- **SB7.**  The pointwise sandwich of the coarse weights on every coarse configuration gives
the transfer inequality, through the means: the soft block transfer at empty tails. -/
theorem swapDefect4D_le_of_pointwise {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    {K_half : (Link4D (boxHalf4D L_f) → G) → (Link4D (boxHalf4D L_c) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L_f) → G) → (Link4D (boxFull4D L_c) → G) → ℝ}
    (hKh_cont : Continuous (Function.uncurry K_half))
    (hKf_cont : Continuous (Function.uncurry K_full))
    (hKh_norm : ∀ U, ∫ V, K_half U V ∂(linkHaar4D G (boxHalf4D L_c)) = 1)
    (hKf_norm : ∀ U, ∫ V, K_full U V ∂(linkHaar4D G (boxFull4D L_c)) = 1)
    {s : G → ℝ} (hs : Continuous s) {β b Z₀ ε_h ε_f : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hZ₀ : 0 < Z₀)
    (hhalf_up : ∀ V, coarseBoltzmann4D G K_half s β V ≤
      Z₀ * Real.exp ε_h * wilsonBoltzmann4D s b V)
    (hfull_lo : ∀ V, Z₀ ^ 2 * Real.exp (-ε_f) * wilsonBoltzmann4D s b V ≤
      coarseBoltzmann4D G K_full s β V) :
    swapDefect4D G s β L_f ≤ swapDefect4D G s b L_c + 2 * ε_h + ε_f :=
  swapDefect4D_le_of_decoration_means G hKh_cont hKf_cont hKh_norm hKf_norm hs hβ hb hZ₀
    (ymExpect4D_decoration_le_of_pointwise G hKh_cont hs hhalf_up)
    (le_ymExpect4D_decoration_of_pointwise G hKf_cont hs hfull_lo)

end Step

end

end Aperanton.CovariantSoftBlockStep4D

#print axioms Aperanton.CovariantSoftBlockStep4D.integral_softLinkKer
#print axioms Aperanton.CovariantSoftBlockStep4D.integral_softBlockKer
#print axioms Aperanton.CovariantSoftBlockStep4D.continuous_pathBlockConf
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_softBlock_eq
#print axioms Aperanton.CovariantSoftBlockStep4D.ymExpect4D_decoration
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_decoration_eq
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_le_of_decoration_means
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_le_iff_decoration_means
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_softBlock_transfer
#print axioms Aperanton.CovariantSoftBlockStep4D.swapDefect4D_le_of_pointwise
