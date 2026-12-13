/-
  Aperanton/BondMoveAllAxes4D.lean -- ΜΕΤΑΚΙΝΗΣΙΣ, Addendum I (lane A16, 2026-11-15): the step of
  `BondMoveDecimation4D` on every axis, and the four steps in a row: the box of side `2 N` against
  the box of side `N`, as an exact inequality between two partition functions, for the Haar
  measure of every compact group.

  `stepAx k w` replaces the weight of the three planes that contain the axis `k` by its
  convolution square and the weight of the other three by its pointwise square; `stepAll` is
  `stepAx 3 ∘ stepAx 2 ∘ stepAx 1 ∘ stepAx 0`. For a plane-dependent weight `w` of continuous
  nonnegative inversion-symmetric class functions (`GoodWeight`):

      planePartition4D G w M' ≤ planePartition4D G (stepAx G k w) M      (`planePartition4D_axis_step`,
                                                                          `M'` = `M` with the side `k` doubled)
      planePartition4D G w (fun μ ↦ 2 * N μ) ≤ planePartition4D G (stepAll G w) N
                                                                         (`planePartition4D_double_all`)

  with no constant. The axis `k` is reached from the axis `0` by the transposition of the two
  axes (`planePartition4D_perm_axes`: the axis permutations for plane-dependent weights, after
  the kernel's `wilsonPartition4D_perm_axes`).

  The Wilson form of the four steps (`wilsonPartition4D_double_all_wilson`): for every compact
  group, every continuous unitary representation of dimension `d` and every `β ≥ 0`,

      Z(β; 2 N) ≤ exp (15 d β · 6 Π N) · Z(β; N),

  the SAME coupling at both sides, the same statement for every group.

  What the module does NOT hold. The inequalities bound partition functions from above. For the
  swap defect at the side `2 L` they give `swapDefect4D_two_mul_le`, in which the full box stays
  at the fine side: it is not a comparison of two defects and not a rung. The rate of the cold
  field is not proved here. The continuum gap is not proved.

  Technique: textbook (W = 0). No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.BondMoveDecimation4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.BondMoveAllAxes4D

open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D

noncomputable section

/-- The axis `k` lies in the plane `p`. -/
def axisIn (k : Fin 4) (p : Plane4) : Prop := p.1.1 = k ∨ p.1.2 = k

instance (k : Fin 4) (p : Plane4) : Decidable (axisIn k p) := by
  unfold axisIn
  infer_instance

/-- Under the transposition of the axes `0` and `k`, the planes that contain the axis `k` are the
images of the planes that contain the axis `0`. -/
lemma axisIn_permPlane_swap : ∀ (k : Fin 4) (p : Plane4),
    axisIn k (permPlane4D (Equiv.swap 0 k) p) ↔ p.1.1 = 0 := by
  decide

section Perm

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution square of an inversion-symmetric class function is inversion-symmetric. -/
lemma hconv_inv {f : G → ℝ} (hc : ∀ a u : G, f (a * u * a⁻¹) = f u)
    (hi : ∀ u : G, f u⁻¹ = f u) (x : G) :
    hconv G f f x⁻¹ = hconv G f f x := by
  unfold hconv
  calc ∫ y : G, f (x⁻¹ * y⁻¹) * f y ∂(probHaar G)
      = ∫ y : G, (fun v ↦ f (x⁻¹ * v⁻¹) * f v) y⁻¹ ∂(probHaar G) :=
        (integral_inv_eq_self (fun v ↦ f (x⁻¹ * v⁻¹) * f v) (probHaar G)).symm
    _ = ∫ y : G, f (x * y⁻¹) * f y ∂(probHaar G) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have e1 : x⁻¹ * y⁻¹⁻¹ = (y⁻¹ * x)⁻¹ := by group
        have e2 : x * y⁻¹ = x * (y⁻¹ * x) * x⁻¹ := by group
        rw [e1, hi (y⁻¹ * x), hi y, e2, hc]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Axis permutations for plane-dependent weights.** For inversion-symmetric weights, permuting
the sides and the planes together leaves the partition function unchanged. -/
theorem planePartition4D_perm_axes {w : Plane4 → G → ℝ} (hinv : ∀ p (u : G), w p u⁻¹ = w p u)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4)) :
    letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    planePartition4D G (fun pl ↦ w (permPlane4D σ pl)) (N ∘ σ) = planePartition4D G w N := by
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  set me := permLinkConfig G (N := N) σ
  have hmp : MeasurePreserving me (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D me permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  have hact_eq : ∀ U : Link4D (N ∘ σ) → G,
      planeBoltzmann4D G w (me U) =
        planeBoltzmann4D G (fun pl ↦ w (permPlane4D σ pl)) U := by
    intro U
    unfold planeBoltzmann4D
    set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
      (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
    rw [← Equiv.prod_comp ePlaq (fun p : Plaquette4D N ↦
      w p.2 (plaquetteHolonomy4D (me U) p))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    set y : Site4D N := (permSitePull (N := N) σ).symm x
    have hyx : permSitePull σ y = x := (permSitePull (N := N) σ).apply_symm_apply x
    by_cases hlt : σ a < σ b
    · have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ a, σ b), hlt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      have hpl : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ a, σ b), hlt⟩ := by
        simp [permPlane4D, hlt]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U y b,
        permSitePull_shift σ y a, permSitePull_shift σ y b, hyx, hpl]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ b, σ a), hgt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      have hpl : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ b, σ a), hgt⟩ := by
        simp [permPlane4D, hlt]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U y a,
        permSitePull_shift σ y b, permSitePull_shift σ y a, hyx, hpl]
      have hinv_hol : U (x, b) * U (shiftSite4D x b, a) *
            (U (shiftSite4D x a, b))⁻¹ * (U (x, a))⁻¹ =
          (U (x, a) * U (shiftSite4D x a, b) *
            (U (shiftSite4D x b, a))⁻¹ * (U (x, b))⁻¹)⁻¹ := by
        group
      rw [hinv_hol, hinv]
  unfold planePartition4D
  rw [← hmp.integral_comp' (planeBoltzmann4D G w)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hact_eq U).symm)

end Perm

/-! ## Part 3. The step on any axis, and the four steps in a row -/

section Steps

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step on the axis `k`.** On the three planes that contain the axis `k` the weight is
replaced by its convolution square, on the other three by its pointwise square. -/
def stepAx (k : Fin 4) (w : Plane4 → G → ℝ) : Plane4 → G → ℝ := fun p ↦
  if axisIn k p then hconv G (w p) (w p) else fun g ↦ (w p g) ^ 2

/-- The hypotheses on a plane-dependent weight that the steps use and keep: on every plane the
weight is a continuous, nonnegative, inversion-symmetric class function. -/
structure GoodWeight (w : Plane4 → G → ℝ) : Prop where
  cont : ∀ p, Continuous (w p)
  nonneg : ∀ p g, 0 ≤ w p g
  conj : ∀ p (a u : G), w p (a * u * a⁻¹) = w p u
  inv : ∀ p (u : G), w p u⁻¹ = w p u

omit [T2Space G] in
/-- The step on any axis keeps the hypotheses. -/
lemma GoodWeight.stepAx {w : Plane4 → G → ℝ} (hw : GoodWeight G w) (k : Fin 4) :
    GoodWeight G (stepAx G k w) where
  cont p := by
    unfold BondMoveAllAxes4D.stepAx
    split_ifs
    · exact continuous_hconv G (hw.cont p) (hw.cont p)
    · exact (hw.cont p).pow 2
  nonneg p g := by
    unfold BondMoveAllAxes4D.stepAx
    split_ifs
    · exact hconv_nonneg G (hw.nonneg p) (hw.nonneg p) g
    · exact sq_nonneg _
  conj p a u := by
    unfold BondMoveAllAxes4D.stepAx
    split_ifs
    · exact hconv_conj G (hw.conj p) (hw.conj p) a u
    · simp only [hw.conj p a u]
  inv p u := by
    unfold BondMoveAllAxes4D.stepAx
    split_ifs
    · exact hconv_inv G (hw.conj p) (hw.inv p) u
    · simp only [hw.inv p u]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A permutation of the planes keeps the hypotheses. -/
lemma GoodWeight.perm {w : Plane4 → G → ℝ} (hw : GoodWeight G w) (σ : Equiv.Perm (Fin 4)) :
    GoodWeight G (fun pl ↦ w (permPlane4D σ pl)) :=
  ⟨fun _ ↦ hw.cont _, fun _ g ↦ hw.nonneg _ g, fun _ a u ↦ hw.conj _ a u, fun _ u ↦ hw.inv _ u⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- Through the transposition of the axes `0` and `k`, the step on the axis `k` is the step on
the axis `0`. -/
lemma stepAx_perm_swap (k : Fin 4) (w : Plane4 → G → ℝ) :
    (fun pl ↦ stepAx G k w (permPlane4D (Equiv.swap 0 k) pl)) =
      step0 G (fun pl ↦ w (permPlane4D (Equiv.swap 0 k) pl)) := by
  funext pl
  unfold stepAx step0
  by_cases h : pl.1.1 = 0
  · have h' : axisIn k (permPlane4D (Equiv.swap 0 k) pl) := (axisIn_permPlane_swap k pl).mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ axisIn k (permPlane4D (Equiv.swap 0 k) pl) := fun h'' ↦
      h ((axisIn_permPlane_swap k pl).mp h'')
    simp only [h', h, ↓reduceIte]

/-- **THE STEP ON ANY AXIS, EXACT.** If the sides `M'` are the sides `M` with the side of the
axis `k` doubled, then `Z[w; M'] ≤ Z[stepAx k w; M]`. No constant. -/
theorem planePartition4D_axis_step (k : Fin 4) {w : Plane4 → G → ℝ} (hw : GoodWeight G w)
    (M M' : Fin 4 → ℕ) [hM : ∀ μ, NeZero (M μ)] [hM' : ∀ μ, NeZero (M' μ)]
    (hk : M' k = 2 * M k) (hne : ∀ μ, μ ≠ k → M' μ = M μ) :
    planePartition4D G w M' ≤ planePartition4D G (stepAx G k w) M := by
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k with hσ
  have i1 : ∀ μ, NeZero ((M' ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (M' (σ μ)))
  have i2 : ∀ μ, NeZero ((M ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (M (σ μ)))
  have i3 : ∀ a : Fin 3, NeZero (Fin.tail (M ∘ σ) a) := fun a ↦
    inferInstanceAs (NeZero (M (σ a.succ)))
  have h1 : planePartition4D G (fun pl ↦ w (permPlane4D σ pl)) (M' ∘ σ) =
      planePartition4D G w M' :=
    planePartition4D_perm_axes G hw.inv M' σ
  have h2 : planePartition4D G (fun pl ↦ stepAx G k w (permPlane4D σ pl)) (M ∘ σ) =
      planePartition4D G (stepAx G k w) M :=
    planePartition4D_perm_axes G (hw.stepAx G k).inv M σ
  have e1 : M' ∘ σ = cons4 (2 * M k) (Fin.tail (M ∘ σ)) := by
    funext μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · show M' (σ 0) = 2 * M k
      rw [hσ, Equiv.swap_apply_left]
      exact hk
    · show M' (σ a.succ) = M (σ a.succ)
      refine hne _ fun h ↦ ?_
      have h0 : σ a.succ = σ 0 := by rw [h, hσ, Equiv.swap_apply_left]
      exact Fin.succ_ne_zero a (σ.injective h0)
  have e2 : M ∘ σ = cons4 (M k) (Fin.tail (M ∘ σ)) := by
    funext μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · show M (σ 0) = M k
      rw [hσ, Equiv.swap_apply_left]
    · rfl
  rw [← h1, ← h2, stepAx_perm_swap G k w, planePartition4D_congr_sides G _ e1,
    planePartition4D_congr_sides G _ e2]
  exact planePartition4D_axis0_step G (M k) (hw.perm G σ).cont
    (fun a g ↦ (hw.perm G σ).nonneg _ g) (fun a g u ↦ (hw.perm G σ).conj _ g u)

/-- The sides with the first `j` axes at `N` and the other axes doubled. -/
def halved (N : Fin 4 → ℕ) (j : ℕ) : Fin 4 → ℕ := fun μ ↦ if μ.val < j then N μ else 2 * N μ

instance instNeZeroHalved (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (j : ℕ) (μ : Fin 4) :
    NeZero (halved N j μ) := by
  unfold halved
  split_ifs <;> infer_instance

lemma halved_zero (N : Fin 4 → ℕ) : halved N 0 = fun μ ↦ 2 * N μ := by
  funext μ
  simp [halved]

lemma halved_four (N : Fin 4 → ℕ) : halved N 4 = N := by
  funext μ
  simp [halved, μ.isLt]

lemma halved_step_self (N : Fin 4 → ℕ) (k : Fin 4) (j : ℕ) (hj : k.val = j) :
    halved N j k = 2 * halved N (j + 1) k := by
  simp [halved, hj]

lemma halved_step_ne (N : Fin 4 → ℕ) (k : Fin 4) (j : ℕ) (hj : k.val = j) (μ : Fin 4)
    (h : μ ≠ k) : halved N j μ = halved N (j + 1) μ := by
  have hv : μ.val ≠ j := fun h' ↦ h (Fin.ext (h'.trans hj.symm))
  unfold halved
  by_cases h1 : μ.val < j
  · have h2 : μ.val < j + 1 := by omega
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ μ.val < j + 1 := by omega
    simp only [h1, h2, ↓reduceIte]

/-- The four steps in a row, on the axes `0, 1, 2, 3` in this order. Every plane contains two of
the four axes, so its weight is convolved with itself twice and squared twice, in the order of
the axes. -/
def stepAll (w : Plane4 → G → ℝ) : Plane4 → G → ℝ :=
  stepAx G 3 (stepAx G 2 (stepAx G 1 (stepAx G 0 w)))

omit [T2Space G] in
lemma GoodWeight.stepAll {w : Plane4 → G → ℝ} (hw : GoodWeight G w) :
    GoodWeight G (stepAll G w) :=
  (((hw.stepAx G 0).stepAx G 1).stepAx G 2).stepAx G 3

/-- **THE BOX OF SIDE `2 N` AGAINST THE BOX OF SIDE `N`, EXACT.** For every plane-dependent
weight of continuous nonnegative inversion-symmetric class functions and all sides `N`:
`Z[w; 2 N] ≤ Z[stepAll w; N]`. No constant. -/
theorem planePartition4D_double_all {w : Plane4 → G → ℝ} (hw : GoodWeight G w)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    planePartition4D G w (fun μ ↦ 2 * N μ) ≤ planePartition4D G (stepAll G w) N := by
  have h0 := planePartition4D_axis_step G 0 hw (halved N 1) (halved N 0)
    (halved_step_self N 0 0 rfl) (fun μ h ↦ halved_step_ne N 0 0 rfl μ h)
  have h1 := planePartition4D_axis_step G 1 (hw.stepAx G 0) (halved N 2) (halved N 1)
    (halved_step_self N 1 1 rfl) (fun μ h ↦ halved_step_ne N 1 1 rfl μ h)
  have h2 := planePartition4D_axis_step G 2 ((hw.stepAx G 0).stepAx G 1) (halved N 3)
    (halved N 2) (halved_step_self N 2 2 rfl) (fun μ h ↦ halved_step_ne N 2 2 rfl μ h)
  have h3 := planePartition4D_axis_step G 3 (((hw.stepAx G 0).stepAx G 1).stepAx G 2)
    (halved N 4) (halved N 3) (halved_step_self N 3 3 rfl)
    (fun μ h ↦ halved_step_ne N 3 3 rfl μ h)
  rw [planePartition4D_congr_sides G w (halved_zero N).symm,
    planePartition4D_congr_sides G (stepAll G w) (halved_four N).symm]
  exact h0.trans (h1.trans (h2.trans h3))

/-- **THE WILSON PARTITION FUNCTION OF THE TREE AT THE SIDE `2 N` AGAINST THE SIDE `N`.** For every
compact group, every continuous inversion-symmetric class function `s` and every real `β`. -/
theorem wilsonPartition4D_double_all {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hsi : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s β (fun μ ↦ 2 * N μ) ≤
      planePartition4D G (stepAll G (fun _ g ↦ Real.exp (β * s g))) N := by
  rw [wilsonPartition4D_eq_planePartition4D]
  have hG : GoodWeight G (fun (_ : Plane4) (g : G) ↦ Real.exp (β * s g)) :=
    ⟨fun _ ↦ Real.continuous_exp.comp (continuous_const.mul hs),
      fun _ _ ↦ (Real.exp_pos _).le, fun _ g u ↦ by simp only [hsc],
      fun _ u ↦ by simp only [hsi]⟩
  exact planePartition4D_double_all G hG N

lemma boxHalf4D_two_mul (L : ℕ) : boxHalf4D (2 * L) = fun μ ↦ 2 * boxHalf4D L μ := by
  funext μ
  fin_cases μ <;> rfl

lemma boxFull4D_two_mul (L : ℕ) : boxFull4D (2 * L) = fun μ ↦ 2 * boxFull4D L μ := by
  funext μ
  fin_cases μ <;> rfl

/-- The two boxes of the swap defect at the side `2 L` against the same boxes at the side `L`. -/
theorem wilsonPartition4D_boxes_double {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hsi : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (L : ℕ) [NeZero L] :
    wilsonPartition4D G s β (boxHalf4D (2 * L)) ≤
        planePartition4D G (stepAll G (fun _ g ↦ Real.exp (β * s g))) (boxHalf4D L) ∧
      wilsonPartition4D G s β (boxFull4D (2 * L)) ≤
        planePartition4D G (stepAll G (fun _ g ↦ Real.exp (β * s g))) (boxFull4D L) := by
  constructor
  · rw [wilsonPartition4D_congr_sides G (boxHalf4D_two_mul L)]
    exact wilsonPartition4D_double_all G hs hsc hsi β (boxHalf4D L)
  · rw [wilsonPartition4D_congr_sides G (boxFull4D_two_mul L)]
    exact wilsonPartition4D_double_all G hs hsc hsi β (boxFull4D L)

/-- **WHAT THE STEPS GIVE FOR THE SWAP DEFECT AT THE SIDE `2 L`: NOT A COMPARISON OF DEFECTS.**
The defect at the side `2 L` is at most twice the logarithm of the coarse partition function of
the half box of side `L` minus the logarithm of the FINE partition function of the full box of
side `2 L`. The full box stays at the fine side: the steps bound it from above only. This is
not a rung. -/
theorem swapDefect4D_two_mul_le {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) (hsi : ∀ u : G, s u⁻¹ = s u) {β : ℝ}
    (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    swapDefect4D G s β (2 * L) ≤
      2 * Real.log (planePartition4D G (stepAll G (fun _ g ↦ Real.exp (β * s g)))
          (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D (2 * L))) := by
  have : NeZero L := ⟨hL.ne'⟩
  have h2L : 0 < 2 * L := by omega
  rw [swapDefect4D_of_nonneg G s hβ h2L]
  have hpos : 0 < wilsonPartition4D G s β (boxHalf4D (2 * L)) := wilsonPartition4D_pos G hs β _
  have hle := (wilsonPartition4D_boxes_double G hs hsc hsi β L).1
  have hlog := Real.log_le_log hpos hle
  linarith

end Steps

#print axioms planePartition4D_perm_axes
#print axioms planePartition4D_axis_step
#print axioms planePartition4D_double_all
#print axioms wilsonPartition4D_double_all
#print axioms wilsonPartition4D_boxes_double
#print axioms swapDefect4D_two_mul_le

/-! ## Part 4. The Wilson form of the four steps: the same coupling at both sides, for every group -/

section WilsonAll

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The convolution square of a nonnegative function below `exp (c + a χ)` is below
`exp (2 c + 3 d a / 2 + (a / 2) χ)`, for every compact group. -/
lemma hconv_le_of_wilson_bound {d : ℕ} (R : ContUnitaryRep G d) {v : G → ℝ} (hv : Continuous v)
    (hv0 : ∀ g, 0 ≤ v g) {a c : ℝ} (ha : 0 ≤ a)
    (hb : ∀ g, v g ≤ Real.exp (c + a * charPlaq G R g)) (x : G) :
    hconv G v v x ≤ Real.exp (2 * c + 3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x) := by
  unfold hconv
  have hpt : ∀ y : G, v (x * y⁻¹) * v y ≤
      Real.exp (2 * c + 3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x) := by
    intro y
    calc v (x * y⁻¹) * v y
        ≤ Real.exp (c + a * charPlaq G R (x * y⁻¹)) * Real.exp (c + a * charPlaq G R y) :=
          mul_le_mul (hb _) (hb _) (hv0 _) (Real.exp_pos _).le
      _ = Real.exp (2 * c + a * (charPlaq G R (x * y⁻¹) + charPlaq G R y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (2 * c + 3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_le_mul_of_nonneg_left (charPlaq_mul_inv_add_le G R x y) ha]
  have hcont : Continuous (fun y : G ↦ v (x * y⁻¹) * v y) :=
    (hv.comp (continuous_const.mul continuous_inv)).mul hv
  have h := integral_mono (continuous_integrable_probHaar hcont)
    (integrable_const (μ := probHaar G)
      (Real.exp (2 * c + 3 * (d : ℝ) * a / 2 + a / 2 * charPlaq G R x))) hpt
  simpa using h

/-- The coupling of a plane after the step on the axis `k`. -/
def aStep (k : Fin 4) (a : Plane4 → ℝ) : Plane4 → ℝ := fun p ↦
  if axisIn k p then a p / 2 else 2 * a p

/-- The constant of a plane after the step on the axis `k`. -/
def cStep (d : ℕ) (k : Fin 4) (a c : Plane4 → ℝ) : Plane4 → ℝ := fun p ↦
  if axisIn k p then 2 * c p + 3 * (d : ℝ) * a p / 2 else 2 * c p

lemma aStep_nonneg {a : Plane4 → ℝ} (ha : ∀ p, 0 ≤ a p) (k : Fin 4) : ∀ p, 0 ≤ aStep k a p := by
  intro p
  unfold aStep
  split_ifs
  · exact div_nonneg (ha p) (by norm_num)
  · exact mul_nonneg (by norm_num) (ha p)

omit [T2Space G] in
/-- One step carries a bound `w_p ≤ exp (c_p + a_p χ)` to the bound with the stepped coupling
and constant. -/
lemma wilsonBound_stepAx {d : ℕ} (R : ContUnitaryRep G d) {w : Plane4 → G → ℝ}
    (hw : GoodWeight G w) {a c : Plane4 → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hb : ∀ p g, w p g ≤ Real.exp (c p + a p * charPlaq G R g)) (k : Fin 4) :
    ∀ p g, stepAx G k w p g ≤
      Real.exp (cStep d k a c p + aStep k a p * charPlaq G R g) := by
  intro p g
  unfold stepAx aStep cStep
  split_ifs with h
  · exact hconv_le_of_wilson_bound G R (hw.cont p) (hw.nonneg p) (ha p) (hb p) g
  · show (w p g) ^ 2 ≤ Real.exp (2 * c p + 2 * a p * charPlaq G R g)
    calc (w p g) ^ 2 ≤ (Real.exp (c p + a p * charPlaq G R g)) ^ 2 :=
          pow_le_pow_left₀ (hw.nonneg p g) (hb p g) 2
      _ = Real.exp (2 * c p + 2 * a p * charPlaq G R g) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring

/-- After the four steps every plane has the coupling it started with and the constant
`15 d β`: every plane contains two of the four axes. -/
lemma four_steps_params (d : ℕ) (β : ℝ) (p : Plane4) :
    aStep 3 (aStep 2 (aStep 1 (aStep 0 fun _ ↦ β))) p = β ∧
      cStep d 3 (aStep 2 (aStep 1 (aStep 0 fun _ ↦ β)))
        (cStep d 2 (aStep 1 (aStep 0 fun _ ↦ β))
          (cStep d 1 (aStep 0 fun _ ↦ β) (cStep d 0 (fun _ ↦ β) (fun _ ↦ 0)))) p =
        15 * (d : ℝ) * β := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd hab (by decide)
      | (constructor <;> simp [aStep, cStep, axisIn] <;> ring)

omit [T2Space G] [SecondCountableTopology G] in
/-- The partition function of the weight `exp (C + β s)` on every plane. -/
lemma planePartition4D_const_add (s : G → ℝ) (C β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    planePartition4D G (fun _ g ↦ Real.exp (C + β * s g)) N =
      Real.exp (C * (6 * ∏ μ : Fin 4, (N μ : ℝ))) * wilsonPartition4D G s β N := by
  unfold planePartition4D wilsonPartition4D
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show planeBoltzmann4D G (fun _ g ↦ Real.exp (C + β * s g)) U =
    Real.exp (C * (6 * ∏ μ : Fin 4, (N μ : ℝ))) * wilsonBoltzmann4D s β U
  rw [wilsonBoltzmann4D_eq_planeBoltzmann4D]
  unfold planeBoltzmann4D
  simp only [Real.exp_add]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_plaquette4D]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **THE WILSON FORM OF THE FOUR STEPS: THE SAME COUPLING AT BOTH SIDES, FOR EVERY COMPACT
GROUP.** For every compact group, every continuous unitary representation of dimension `d`,
every `β ≥ 0` and all sides `N`:
`Z(β; 2 N) ≤ exp (15 d β · 6 Π N) · Z(β; N)`. The coupling is not shifted, and the statement does
not depend on the group. -/
theorem wilsonPartition4D_double_all_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G (charPlaq G R) β (fun μ ↦ 2 * N μ) ≤
      Real.exp (15 * (d : ℝ) * β * (6 * ∏ μ : Fin 4, (N μ : ℝ))) *
        wilsonPartition4D G (charPlaq G R) β N := by
  have hG : GoodWeight G (fun (_ : Plane4) (g : G) ↦ Real.exp (β * charPlaq G R g)) :=
    ⟨fun _ ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R)),
      fun _ _ ↦ (Real.exp_pos _).le, fun _ g u ↦ by simp only [charPlaq_conj],
      fun _ u ↦ by simp only [charPlaq_inv]⟩
  refine (wilsonPartition4D_double_all G (continuous_charPlaq G R) (charPlaq_conj G R)
    (charPlaq_inv G R) β N).trans ?_
  have h1 := wilsonBound_stepAx G R hG (a := fun _ ↦ β) (c := fun _ ↦ 0) (fun _ ↦ hβ)
    (fun p g ↦ by simp) 0
  have h2 := wilsonBound_stepAx G R (hG.stepAx G 0) (aStep_nonneg (fun _ ↦ hβ) 0) h1 1
  have h3 := wilsonBound_stepAx G R ((hG.stepAx G 0).stepAx G 1)
    (aStep_nonneg (aStep_nonneg (fun _ ↦ hβ) 0) 1) h2 2
  have h4 := wilsonBound_stepAx G R (((hG.stepAx G 0).stepAx G 1).stepAx G 2)
    (aStep_nonneg (aStep_nonneg (aStep_nonneg (fun _ ↦ hβ) 0) 1) 2) h3 3
  have hbound : ∀ p g, stepAll G (fun _ g ↦ Real.exp (β * charPlaq G R g)) p g ≤
      Real.exp (15 * (d : ℝ) * β + β * charPlaq G R g) := by
    intro p g
    have h := h4 p g
    have hp := four_steps_params d β p
    rw [hp.1, hp.2] at h
    exact h
  have hmono := planePartition4D_mono G (hG.stepAll G).cont
    (w' := fun _ g ↦ Real.exp (15 * (d : ℝ) * β + β * charPlaq G R g))
    (fun _ ↦ Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul (continuous_charPlaq G R))))
    (hG.stepAll G).nonneg hbound N
  refine hmono.trans (le_of_eq ?_)
  exact planePartition4D_const_add G (charPlaq G R) (15 * (d : ℝ) * β) β N

end WilsonAll

#print axioms wilsonPartition4D_double_all_wilson

end

end Aperanton.BondMoveAllAxes4D
