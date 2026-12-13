/-
  Aperanton/CentreFluxSwapSplit4D.lean -- THE CENTRE-FLUX SPLIT OF THE SWAP DEFECT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  sections 29 and 29.1 (staked before this module, commits 1990ad7bc1 and 595c45b6cc).

  For every compact group `G`, every continuous class function `s` with `s u⁻¹ = s u`, every
  coupling and every periodic lattice `Site4D N`:

  Part 1.  Two scalar lemmas (the names of the operator's plan of 2026-11-17):
    `swapDefect_eq_neutral_add_flux`, `excited_sum_pinched_below_threshold`; and
    `log_split_of_pos`, `flux_bracket_le`.
  Part 2.  Central elements: `plaquetteHolonomy4D_central_mul`, the holonomy of the product of a
    central link field and a configuration is the product of the holonomies.
  Part 3.  The twist of a time step, `timeTwist t z` (the plaquettes `(x, (0, ν))` with `x 0 = t`,
    `x ν = 0` carry `z ν`), the link field of a slice `sliceField z`, and
    `plaquetteHolonomy4D_sliceField`: its holonomy is `timeTwist (-1) z * (timeTwist 0 z)⁻¹`.
  Part 4.  THE SIGHTED CONTROL.  `torusFlux ν ζ`, the product of a plaquette field with values in
    a commutative group over one closed two-torus of the directions `0`, `ν`:
    `torusFlux_coboundary` (it is `1` on the holonomy of every link field) and
    `torusFlux_timeTwist` (it is `z ν` on the twist); `timeTwist_ne_coboundary`: with `z ν ≠ 1`
    the twist is the holonomy of no central link field.
  Part 5.  The site reflection on one plaquette, as identities in the group
    (`plaquetteHolonomy4D_refl_time`, `plaquetteHolonomy4D_refl_space`).
  Part 6.  The twisted weight `twBoltzmann`, its ratio `twRatio`, the reflection of the ratio
    (`twRatio_refl`: the twist `z` of the step `0 → 1` becomes `z⁻¹` on the step `-1 → 0`), and
    `boltzmann_mul_ratio_mul_ratio_refl`.
  Part 7.  The twisted partition function `twPartition`, `twPartition_coboundary`, `Zt`, and
    `Zt_posDef`: ON A TORUS WITH AN EVEN TIME SIDE THE FUNCTION `z ↦ Zt z` ON CENTRAL TWISTS IS
    POSITIVE DEFINITE, by the reflection positivity of the kernel.
  Part 8.  The sectors of a finite commutative group of twists: `sector`, `sum_sector`,
    `sector_zero_pos`, `sector_nonneg`, `sector_eq_zero_of_blind`.
  Part 9.  `swapDefect4D_eq_neutral_add_flux` (the exact identity, no sign hypothesis),
    `flux_bracket_le_of_ratio_le` (the bound `2 (card A - 1) ρ`), and the case where the plaquette
    function does not see the twists (`swapDefect4D_eq_neutral_of_blind`).
  Part 10. The count on the quaternion group: `q8Count_one` (`736` quadruples `(a₁, a₂, a₃, g)`
    with the `aᵢ` commuting in pairs and `g` fixing them), `q8Count_twisted` (`96` at each of the
    seven nontrivial twists of the centre), `q8_sector_arithmetic` (`22`, `10`, `92`).

  What is NOT in this module.  The sign of a sector on a torus with an odd time side; any bound of
  a ratio `sector ψ / sector 0`; the rung of Theorem W; `(UNB)`.  The four-dimensional continuum
  gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.CentreFluxSwapSplit4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D

noncomputable section

/-! ## Part 1. The scalar lemmas -/

/-- The logarithmic split with the weakest hypotheses: only the positivity of the four factors. -/
theorem log_split_of_pos (Z0L Z02L F_L F_2L : ℝ) (hZ0L : 0 < Z0L) (hZ02L : 0 < Z02L)
    (hFL : 0 < 1 + F_L) (hF2L : 0 < 1 + F_2L) :
    2 * Real.log (Z0L * (1 + F_L)) - Real.log (Z02L * (1 + F_2L)) =
      (2 * Real.log Z0L - Real.log Z02L) +
        (2 * Real.log (1 + F_L) - Real.log (1 + F_2L)) := by
  rw [Real.log_mul hZ0L.ne' hFL.ne', Real.log_mul hZ02L.ne' hF2L.ne']
  ring

/-- Exact algebraic split of the swap defect into the defect of the neutral sector and the defect
of the ratios of the other sectors (the statement of the operator's plan). -/
theorem swapDefect_eq_neutral_add_flux
    (Z0L Z02L F_L F_2L : ℝ) (hZ0L : 0 < Z0L) (hZ02L : 0 < Z02L)
    (hFL : 0 ≤ F_L) (hF2L : 0 ≤ F_2L) :
    let Z_L := Z0L * (1 + F_L)
    let Z_2L := Z02L * (1 + F_2L)
    2 * Real.log Z_L - Real.log Z_2L =
      (2 * Real.log Z0L - Real.log Z02L) +
        (2 * Real.log (1 + F_L) - Real.log (1 + F_2L)) := by
  intro Z_L Z_2L
  exact log_split_of_pos Z0L Z02L F_L F_2L hZ0L hZ02L (by linarith) (by linarith)

/-- If the excited sum is at most one and the two-level defect is at most `1/80`, the excited sum
is at most `exp (1/80) - 1` (the statement of the operator's plan). -/
theorem excited_sum_pinched_below_threshold (S1 : ℝ) (hpos : 0 ≤ S1) (hle1 : S1 ≤ 1)
    (hswap : Real.log ((1 + S1) ^ 2 / (1 + S1 ^ 2)) ≤ 1 / 80) :
    S1 ≤ Real.exp (1 / 80) - 1 := by
  have hden : 0 < 1 + S1 ^ 2 := by positivity
  have hquot : 1 + S1 ≤ (1 + S1) ^ 2 / (1 + S1 ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hle1),
      mul_nonneg (mul_nonneg hpos (sub_nonneg.mpr hle1)) hpos]
  have hlog : Real.log (1 + S1) ≤ 1 / 80 :=
    le_trans (Real.log_le_log (by linarith) hquot) hswap
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by linarith)] at hexp
  linarith

/-- The bracket of the ratios is at most twice the sum of the ratios of the half box, as soon as
the sum of the ratios of the full box is non-negative. -/
theorem flux_bracket_le (F_L F_2L : ℝ) (hFL : 0 < 1 + F_L) (hF2L : 0 ≤ F_2L) :
    2 * Real.log (1 + F_L) - Real.log (1 + F_2L) ≤ 2 * F_L := by
  have h1 : Real.log (1 + F_L) ≤ F_L := by
    have := Real.log_le_sub_one_of_pos hFL
    linarith
  have h2 : 0 ≤ Real.log (1 + F_2L) := Real.log_nonneg (by linarith)
  linarith

/-! ## Part 2. Central elements -/

section Central

variable {G : Type*} [Group G]

lemma central_comm {c : G} (hc : c ∈ Subgroup.center G) (g : G) : c * g = g * c :=
  (Subgroup.mem_center_iff.mp hc g).symm

lemma central_mul_mul {b : G} (hb : b ∈ Subgroup.center G) (a x y : G) :
    a * x * (b * y) = a * b * (x * y) := by
  calc a * x * (b * y) = a * (x * b) * y := by group
    _ = a * (b * x) * y := by rw [central_comm hb x]
    _ = a * b * (x * y) := by group

lemma central_mul_inv {c : G} (hc : c ∈ Subgroup.center G) (z : G) :
    (c * z)⁻¹ = c⁻¹ * z⁻¹ := by
  rw [mul_inv_rev]
  exact (central_comm (inv_mem hc) z⁻¹).symm

lemma central_holonomy_identity {a b c d : G} (hb : b ∈ Subgroup.center G)
    (hc : c ∈ Subgroup.center G) (hd : d ∈ Subgroup.center G) (x y z w : G) :
    a * x * (b * y) * (c * z)⁻¹ * (d * w)⁻¹ =
      a * b * c⁻¹ * d⁻¹ * (x * y * z⁻¹ * w⁻¹) := by
  rw [central_mul_inv hc z, central_mul_inv hd w, central_mul_mul hb a x y,
    central_mul_mul (inv_mem hc) (a * b) (x * y) z⁻¹,
    central_mul_mul (inv_mem hd) (a * b * c⁻¹) (x * y * z⁻¹) w⁻¹]

/-- **THE COBOUNDARY LAW**: the holonomy of the product of a central link field and a
configuration is the product of the two holonomies. -/
lemma plaquetteHolonomy4D_central_mul {N : Fin 4 → ℕ} (m U : Link4D N → G)
    (hm : ∀ e, m e ∈ Subgroup.center G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (m * U) p = plaquetteHolonomy4D m p * plaquetteHolonomy4D U p := by
  simp only [plaquetteHolonomy4D, Pi.mul_apply]
  exact central_holonomy_identity (hm _) (hm _) (hm _) _ _ _ _

end Central

/-! ## Part 3. The twist of a time step and the link field of a slice -/

section Twists

variable {N : Fin 4 → ℕ}

/-- The twist of the time step leaving the slice `t`: the plaquettes `(x, (0, ν))` with `x 0 = t`
and `x ν = 0` carry `z ν`; every other plaquette carries `1`.  The entry `z 0` is not used. -/
def timeTwist {C : Type*} [One C] (t : ZMod (N 0)) (z : Fin 4 → C) (p : Plaquette4D N) : C :=
  if p.2.1.1 = 0 ∧ p.1 0 = t ∧ p.1 p.2.1.2 = 0 then z p.2.1.2 else 1

lemma timeTwist_apply {C : Type*} [One C] (t : ZMod (N 0)) (z : Fin 4 → C) (x : Site4D N)
    (a b : Fin 4) (hab : a < b) :
    timeTwist t z ((x, ⟨(a, b), hab⟩) : Plaquette4D N) =
      if a = 0 ∧ x 0 = t ∧ x b = 0 then z b else 1 := rfl

lemma timeTwist_of_ne {C : Type*} [One C] {t : ZMod (N 0)} (z : Fin 4 → C)
    {p : Plaquette4D N} (h : p.1 0 ≠ t) : timeTwist t z p = 1 := by
  unfold timeTwist
  exact ite_eq_right fun hc ↦ h hc.2.1

lemma timeTwist_of_space {C : Type*} [One C] (t : ZMod (N 0)) (z : Fin 4 → C)
    {p : Plaquette4D N} (h : p.2.1.1 ≠ 0) : timeTwist t z p = 1 := by
  unfold timeTwist
  exact ite_eq_right fun hc ↦ h hc.1

/-- The link field on the links of space of the slice `0`: the link `(x, ν)` with `ν ≠ 0`,
`x 0 = 0` and `x ν = 0` carries `z ν`; every other link carries `1`. -/
def sliceField {C : Type*} [One C] (z : Fin 4 → C) (e : Link4D N) : C :=
  if e.2 ≠ 0 ∧ e.1 0 = 0 ∧ e.1 e.2 = 0 then z e.2 else 1

lemma sliceField_apply {C : Type*} [One C] (z : Fin 4 → C) (x : Site4D N) (ν : Fin 4) :
    sliceField z ((x, ν) : Link4D N) = if ν ≠ 0 ∧ x 0 = 0 ∧ x ν = 0 then z ν else 1 := rfl

variable {G : Type*} [Group G]

lemma timeTwist_one (t : ZMod (N 0)) (p : Plaquette4D N) :
    timeTwist t (1 : Fin 4 → G) p = 1 := by
  unfold timeTwist
  split_ifs <;> rfl

lemma timeTwist_mul (t : ZMod (N 0)) (z w : Fin 4 → G) (p : Plaquette4D N) :
    timeTwist t (z * w) p = timeTwist t z p * timeTwist t w p := by
  unfold timeTwist
  split_ifs <;> simp

lemma timeTwist_inv (t : ZMod (N 0)) (z : Fin 4 → G) (p : Plaquette4D N) :
    timeTwist t z⁻¹ p = (timeTwist t z p)⁻¹ := by
  unfold timeTwist
  split_ifs <;> simp

lemma timeTwist_mem_center (t : ZMod (N 0)) {z : Fin 4 → G}
    (hz : ∀ ν, z ν ∈ Subgroup.center G) (p : Plaquette4D N) :
    timeTwist t z p ∈ Subgroup.center G := by
  unfold timeTwist
  split_ifs
  · exact hz _
  · exact one_mem _

lemma sliceField_mem_center {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G)
    (e : Link4D N) : sliceField z e ∈ Subgroup.center G := by
  unfold sliceField
  split_ifs
  · exact hz _
  · exact one_mem _

/-- **THE HOLONOMY OF THE SLICE FIELD**: `z` on the step `-1 → 0`, `z⁻¹` on the step `0 → 1`,
and `1` on the plaquettes of space. -/
lemma plaquetteHolonomy4D_sliceField (z : Fin 4 → G) (hz : ∀ ν, z ν ∈ Subgroup.center G)
    (p : Plaquette4D N) :
    plaquetteHolonomy4D (sliceField z) p = timeTwist (-1) z p * (timeTwist 0 z p)⁻¹ := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    have h1 : sliceField z ((x, 0) : Link4D N) = 1 := by
      rw [sliceField_apply]
      exact ite_eq_right fun hc ↦ hc.1 rfl
    have h3 : sliceField z ((shiftSite4D x b, 0) : Link4D N) = 1 := by
      rw [sliceField_apply]
      exact ite_eq_right fun hc ↦ hc.1 rfl
    have e0 : (shiftSite4D x 0) 0 = x 0 + 1 := by simp [shiftSite4D]
    have eb : (shiftSite4D x 0) b = x b := by simp [shiftSite4D, hb0]
    have h2 : sliceField z ((shiftSite4D x 0, b) : Link4D N) =
        timeTwist (-1) z ((x, ⟨(0, b), hab⟩) : Plaquette4D N) := by
      rw [sliceField_apply, timeTwist_apply, e0, eb]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨_, h, h'⟩
        exact ⟨rfl, eq_neg_of_add_eq_zero_left h, h'⟩
      · rintro ⟨_, h, h'⟩
        exact ⟨hb0, by rw [h]; exact neg_add_cancel 1, h'⟩
    have h4 : sliceField z ((x, b) : Link4D N) =
        timeTwist 0 z ((x, ⟨(0, b), hab⟩) : Plaquette4D N) := by
      rw [sliceField_apply, timeTwist_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨_, h, h'⟩
        exact ⟨rfl, h, h'⟩
      · rintro ⟨_, h, h'⟩
        exact ⟨hb0, h, h'⟩
    simp only [plaquetteHolonomy4D, h1, h2, h3, h4]
    group
  · have hb0 : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
    have hab' : a ≠ b := ne_of_lt hab
    have ea0 : (shiftSite4D x a) 0 = x 0 := by simp [shiftSite4D, Ne.symm ha]
    have eab : (shiftSite4D x a) b = x b := by simp [shiftSite4D, hab'.symm]
    have eb0 : (shiftSite4D x b) 0 = x 0 := by simp [shiftSite4D, Ne.symm hb0]
    have eba : (shiftSite4D x b) a = x a := by simp [shiftSite4D, hab']
    have h2 : sliceField z ((shiftSite4D x a, b) : Link4D N) =
        sliceField z ((x, b) : Link4D N) := by
      rw [sliceField_apply, sliceField_apply, ea0, eab]
    have h3 : sliceField z ((shiftSite4D x b, a) : Link4D N) =
        sliceField z ((x, a) : Link4D N) := by
      rw [sliceField_apply, sliceField_apply, eb0, eba]
    have hA : sliceField z ((x, a) : Link4D N) ∈ Subgroup.center G :=
      sliceField_mem_center hz _
    have t1 : timeTwist (-1) z ((x, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 :=
      timeTwist_of_space _ _ ha
    have t2 : timeTwist 0 z ((x, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 :=
      timeTwist_of_space _ _ ha
    simp only [plaquetteHolonomy4D, h2, h3, t1, t2]
    rw [central_comm hA (sliceField z ((x, b) : Link4D N))]
    group

end Twists

/-! ## Part 4. The sighted control: the flux through one closed two-torus -/

section TorusFlux

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sites of the two-torus of the directions `0` and `ν` through the origin. -/
def onTorus (ν : Fin 4) (x : Site4D N) : Prop := ∀ μ : Fin 4, μ ≠ 0 → μ ≠ ν → x μ = 0

omit [∀ μ, NeZero (N μ)] in
lemma onTorus_shift (ν κ : Fin 4) (hκ : κ = 0 ∨ κ = ν) (x : Site4D N) :
    onTorus ν (shiftSite4D x κ) ↔ onTorus ν x := by
  unfold onTorus
  refine forall_congr' fun μ ↦ forall_congr' fun h0 ↦ forall_congr' fun hν ↦ ?_
  have hne : μ ≠ κ := by
    rcases hκ with h | h
    · rw [h]; exact h0
    · rw [h]; exact hν
  simp only [shiftSite4D, Function.update_of_ne hne]

omit [∀ μ, NeZero (N μ)] in
/-- The unit shift of the sites in the direction `μ`, as a permutation. -/
def shiftEquiv (μ : Fin 4) : Site4D N ≃ Site4D N where
  toFun x := shiftSite4D x μ
  invFun x := Function.update x μ (x μ - 1)
  left_inv x := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [shiftSite4D]
    · simp [shiftSite4D, h]
  right_inv x := by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [shiftSite4D]
    · simp [shiftSite4D, h]

variable {C : Type*} [CommGroup C]

open Classical in
/-- The flux of a plaquette field with values in a commutative group through the closed
two-torus of the directions `0` and `ν` at the origin of the two other directions. -/
def torusFlux (ν : Fin 4) (hν : (0 : Fin 4) < ν) (ζ : Plaquette4D N → C) : C :=
  ∏ x : Site4D N, if onTorus ν x then ζ (x, ⟨(0, ν), hν⟩) else 1

open Classical in
/-- **THE FLUX OF A COBOUNDARY IS ONE.** -/
theorem torusFlux_coboundary (ν : Fin 4) (hν : (0 : Fin 4) < ν) (m : Link4D N → C) :
    torusFlux ν hν (fun p ↦ plaquetteHolonomy4D m p) = 1 := by
  have hterm : ∀ x : Site4D N,
      (if onTorus ν x then plaquetteHolonomy4D m ((x, ⟨(0, ν), hν⟩) : Plaquette4D N) else 1) =
        (if onTorus ν x then m (x, 0) else 1) *
          (if onTorus ν (shiftSite4D x 0) then m (shiftSite4D x 0, ν) else 1) *
          (if onTorus ν (shiftSite4D x ν) then m (shiftSite4D x ν, 0) else 1)⁻¹ *
          (if onTorus ν x then m (x, ν) else 1)⁻¹ := by
    intro x
    by_cases hx : onTorus ν x
    · have h0 : onTorus ν (shiftSite4D x 0) := (onTorus_shift ν 0 (Or.inl rfl) x).mpr hx
      have h1 : onTorus ν (shiftSite4D x ν) := (onTorus_shift ν ν (Or.inr rfl) x).mpr hx
      simp only [hx, h0, h1, ↓reduceIte]
      rfl
    · have h0 : ¬ onTorus ν (shiftSite4D x 0) :=
        fun h ↦ hx ((onTorus_shift ν 0 (Or.inl rfl) x).mp h)
      have h1 : ¬ onTorus ν (shiftSite4D x ν) :=
        fun h ↦ hx ((onTorus_shift ν ν (Or.inr rfl) x).mp h)
      simp only [hx, h0, h1, ↓reduceIte]
      simp
  have e0 : ∏ x : Site4D N,
        (if onTorus ν (shiftSite4D x 0) then m (shiftSite4D x 0, ν) else 1) =
      ∏ x : Site4D N, (if onTorus ν x then m (x, ν) else 1) :=
    Fintype.prod_equiv (shiftEquiv 0) _ _ (fun x ↦ rfl)
  have e1 : ∏ x : Site4D N,
        (if onTorus ν (shiftSite4D x ν) then m (shiftSite4D x ν, 0) else 1) =
      ∏ x : Site4D N, (if onTorus ν x then m (x, 0) else 1) :=
    Fintype.prod_equiv (shiftEquiv ν) _ _ (fun x ↦ rfl)
  unfold torusFlux
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [e0, e1, mul_inv_cancel_comm, mul_inv_cancel]

open Classical in
/-- **THE FLUX OF THE TWIST IS THE TWIST.** -/
theorem torusFlux_timeTwist (ν : Fin 4) (hν : (0 : Fin 4) < ν) (z : Fin 4 → C) :
    torusFlux ν hν (timeTwist (N := N) 0 z) = z ν := by
  unfold torusFlux
  rw [Finset.prod_eq_single (0 : Site4D N)]
  · have h1 : onTorus ν (0 : Site4D N) := fun μ _ _ ↦ rfl
    rw [ite_eq_left h1, timeTwist_apply]
    exact ite_eq_left ⟨rfl, rfl, rfl⟩
  · intro x _ hx
    by_cases hT : onTorus ν x
    · rw [ite_eq_left hT, timeTwist_apply]
      refine ite_eq_right fun hc ↦ hx ?_
      funext μ
      by_cases hμ0 : μ = 0
      · subst hμ0
        exact hc.2.1
      · by_cases hμν : μ = ν
        · subst hμν
          exact hc.2.2
        · exact hT μ hμ0 hμν
    · rw [ite_eq_right hT]
  · intro h
    exact absurd (Finset.mem_univ _) h

end TorusFlux

/-- **THE TWIST IS NOT A CENTRAL COBOUNDARY**: with `z ν ≠ 1` at a direction `ν ≠ 0`, the twist of
the time step is the holonomy of no central link field. -/
theorem timeTwist_ne_coboundary {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {z : Fin 4 → G} (hz : ∀ μ, z μ ∈ Subgroup.center G) {ν : Fin 4} (hν : (0 : Fin 4) < ν)
    (hzν : z ν ≠ 1) (m : Link4D N → G) (hm : ∀ e, m e ∈ Subgroup.center G) :
    (timeTwist 0 z : Plaquette4D N → G) ≠ fun p ↦ plaquetteHolonomy4D m p := by
  intro h
  let _ : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun a b ↦ Subtype.ext (central_comm a.2 b.1) }
  let m' : Link4D N → Subgroup.center G := fun e ↦ ⟨m e, hm e⟩
  let z' : Fin 4 → Subgroup.center G := fun μ ↦ ⟨z μ, hz μ⟩
  have h3 : (timeTwist 0 z' : Plaquette4D N → Subgroup.center G) =
      fun p ↦ plaquetteHolonomy4D m' p := by
    funext p
    apply Subtype.ext
    have hp := congrFun h p
    have c1 : ((timeTwist 0 z' p : Subgroup.center G) : G) = timeTwist 0 z p := by
      unfold timeTwist
      split_ifs <;> rfl
    have c2 : ((plaquetteHolonomy4D m' p : Subgroup.center G) : G) =
        plaquetteHolonomy4D m p := by
      simp [plaquetteHolonomy4D, m']
    rw [c1, c2]
    exact hp
  have h1 := torusFlux_coboundary (N := N) ν hν m'
  have h2 := torusFlux_timeTwist (N := N) ν hν z'
  rw [h3, h1] at h2
  apply hzν
  have h4 := congrArg Subtype.val h2
  simpa [z'] using h4.symm

/-! ## Part 5. The site reflection on one plaquette -/

section Reflection

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The holonomy of a plaquette with a time side under the site reflection: the conjugate of the
inverse (the step inside `ClaySpecCellReflection4D.s_plaquetteHolonomy4D_reflPlaq0`, stated in the
group). -/
lemma plaquetteHolonomy4D_refl_time (U : Link4D N → G) (y : Site4D N) (b : Fin 4)
    (hab : (0 : Fin 4) < b) :
    plaquetteHolonomy4D (reflLinkConfig0 U)
        (reflPlaq0 ((y, ⟨(0, b), hab⟩) : Plaquette4D N)) =
      (U (y, 0))⁻¹ * (plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩))⁻¹ * (U (y, 0))⁻¹⁻¹ := by
  have hb0 : b ≠ 0 := (ne_of_lt hab).symm
  set x : Site4D N := Function.update y 0 (-y 0 - 1)
  have hperm : reflPlaq0 ((y, ⟨(0, b), hab⟩) : Plaquette4D N) = (x, ⟨(0, b), hab⟩) := by
    simp only [reflPlaq0_apply, ↓reduceIte]; rfl
  rw [hperm]
  have hyx : Function.update x 0 (-x 0 - 1) = y := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [x, Function.update_self]; ring
    · simp [x, hν]
  have hs1 : reflSite0 (shiftSite4D x 0) = y := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, x, Function.update_self]
      ring
    · simp [reflSite0, shiftSite4D, x, hν]
  have hs2 : Function.update (shiftSite4D x b) 0 (-(shiftSite4D x b 0) - 1) =
      shiftSite4D y b := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, Function.update_of_ne hb0.symm, Function.update_self, x]
      ring
    · by_cases hνb : ν = b
      · subst hνb
        simp [shiftSite4D, hb0, x]
      · simp [shiftSite4D, hν, hνb, x]
  have hs3 : reflSite0 x = shiftSite4D y 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, x, Function.update_self]
      ring
    · simp [reflSite0, shiftSite4D, x, hν]
  unfold plaquetteHolonomy4D reflLinkConfig0
  simp only [reflLinkPerm0_apply, hb0, ↓reduceIte, hyx, hs1, hs2, hs3]
  group

/-- The holonomy of a plaquette of space is carried unchanged by the site reflection. -/
lemma plaquetteHolonomy4D_refl_space (U : Link4D N → G) (y : Site4D N) (a b : Fin 4)
    (hab : a < b) (ha : a ≠ 0) :
    plaquetteHolonomy4D (reflLinkConfig0 U)
        (reflPlaq0 ((y, ⟨(a, b), hab⟩) : Plaquette4D N)) =
      plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩) := by
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
  set x : Site4D N := reflSite0 y
  have hperm : reflPlaq0 ((y, ⟨(a, b), hab⟩) : Plaquette4D N) = (x, ⟨(a, b), hab⟩) := by
    simp only [reflPlaq0_apply, ha, ↓reduceIte]; rfl
  rw [hperm]
  have hsa : reflSite0 (shiftSite4D x a) = shiftSite4D y a := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp [reflSite0, shiftSite4D, Ne.symm ha, x]
    · by_cases hνa : ν = a
      · subst hνa; simp [reflSite0, shiftSite4D, hν, x]
      · simp [reflSite0, shiftSite4D, hν, hνa, x]
  have hsb : reflSite0 (shiftSite4D x b) = shiftSite4D y b := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp [reflSite0, shiftSite4D, hb0.symm, x]
    · by_cases hνb : ν = b
      · subst hνb; simp [reflSite0, shiftSite4D, hν, x]
      · simp [reflSite0, shiftSite4D, hν, hνb, x]
  unfold plaquetteHolonomy4D reflLinkConfig0
  simp only [reflLinkPerm0_apply, ha, hb0, ↓reduceIte, hsa, hsb, x, reflSite0_involutive]

/-- A class function with `s u⁻¹ = s u` at the product of a central element and the reflected
holonomy of a plaquette with a time side: the central element is inverted. -/
lemma s_central_refl_time {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (U : Link4D N → G) (y : Site4D N) (b : Fin 4)
    (hab : (0 : Fin 4) < b) {w : G} (hw : w ∈ Subgroup.center G) :
    s (w * plaquetteHolonomy4D (reflLinkConfig0 U)
        (reflPlaq0 ((y, ⟨(0, b), hab⟩) : Plaquette4D N))) =
      s (w⁻¹ * plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩)) := by
  rw [plaquetteHolonomy4D_refl_time U y b hab]
  generalize U (y, 0) = g
  generalize plaquetteHolonomy4D U (y, ⟨(0, b), hab⟩) = h
  have e1 : w * (g⁻¹ * h⁻¹ * g⁻¹⁻¹) = g⁻¹ * (w * h⁻¹) * g⁻¹⁻¹ := by
    calc w * (g⁻¹ * h⁻¹ * g⁻¹⁻¹) = (w * g⁻¹) * h⁻¹ * g⁻¹⁻¹ := by group
      _ = (g⁻¹ * w) * h⁻¹ * g⁻¹⁻¹ := by rw [central_comm hw g⁻¹]
      _ = g⁻¹ * (w * h⁻¹) * g⁻¹⁻¹ := by group
  rw [e1, hs_conj g⁻¹ (w * h⁻¹), ← hs_inv (w * h⁻¹), central_mul_inv hw h⁻¹, inv_inv]

/-- A function at the product of any element and the reflected holonomy of a plaquette of
space. -/
lemma s_refl_space (s : G → ℝ) (U : Link4D N → G) (y : Site4D N) (a b : Fin 4)
    (hab : a < b) (ha : a ≠ 0) (w : G) :
    s (w * plaquetteHolonomy4D (reflLinkConfig0 U)
        (reflPlaq0 ((y, ⟨(a, b), hab⟩) : Plaquette4D N))) =
      s (w * plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩)) := by
  rw [plaquetteHolonomy4D_refl_space U y a b hab ha]

/-- The plaquette identity of the site reflection, from the two identities above. -/
lemma s_plaquetteHolonomy4D_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (U : Link4D N → G) (q : Plaquette4D N) :
    s (plaquetteHolonomy4D (reflLinkConfig0 U) (reflPlaq0 q)) =
      s (plaquetteHolonomy4D U q) := by
  rcases q with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    have h := s_central_refl_time hs_conj hs_inv U y b hab (one_mem (Subgroup.center G))
    rw [one_mul, inv_one, one_mul] at h
    exact h
  · have h := s_refl_space s U y a b hab ha 1
    rw [one_mul, one_mul] at h
    exact h

/-- The twist of the step `0 → 1` read on the reflected plaquette is the twist of the step
`-1 → 0` read on the plaquette. -/
lemma timeTwist_reflPlaq0 {C : Type*} [One C] (z : Fin 4 → C) (q : Plaquette4D N) :
    timeTwist 0 z (reflPlaq0 q) = timeTwist (-1) z q := by
  rcases q with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    have hperm : reflPlaq0 ((y, ⟨(0, b), hab⟩) : Plaquette4D N) =
        (Function.update y 0 (-y 0 - 1), ⟨(0, b), hab⟩) := by
      rw [reflPlaq0_apply]
      exact ite_eq_left rfl
    have e0 : (Function.update y 0 (-y 0 - 1)) 0 = -y 0 - 1 := Function.update_self ..
    have eb : (Function.update y 0 (-y 0 - 1)) b = y b := Function.update_of_ne hb0 _ _
    rw [hperm, timeTwist_apply, timeTwist_apply, e0, eb]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      have h4 : -y 0 = 1 := sub_eq_zero.mp h2
      exact neg_eq_iff_eq_neg.mp h4
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [h2]
      simp
  · have hperm : reflPlaq0 ((y, ⟨(a, b), hab⟩) : Plaquette4D N) =
        (reflSite0 y, ⟨(a, b), hab⟩) := by
      rw [reflPlaq0_apply]
      exact ite_eq_right ha
    rw [hperm, timeTwist_of_space 0 z (p := (reflSite0 y, ⟨(a, b), hab⟩)) ha,
      timeTwist_of_space (-1) z (p := (y, ⟨(a, b), hab⟩)) ha]

end Reflection

/-! ## Part 6. The twisted weight, its ratio, and the reflection of the ratio -/

section TwistedWeights

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The Boltzmann weight twisted by a plaquette field `ζ`. -/
def twBoltzmann (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  Real.exp (β * ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p))

/-- The ratio of the twisted weight to the weight. -/
def twRatio (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  Real.exp (β * ∑ p : Plaquette4D N,
    (s (ζ p * plaquetteHolonomy4D U p) - s (plaquetteHolonomy4D U p)))

/-- The plaquette field twisted on two consecutive time steps: `zi` on the step `0 → 1` and
`zj⁻¹` on the step `-1 → 0`. -/
def twoStepTwist (zi zj : Fin 4 → G) (p : Plaquette4D N) : G :=
  timeTwist 0 zi p * timeTwist (-1) zj⁻¹ p

/-- The observable of the positive half: a real combination of ratios of twisted weights. -/
def halfObs {ι : Type*} [Fintype ι] (s : G → ℝ) (β : ℝ) (z : ι → Fin 4 → G) (c : ι → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ i, c i * twRatio s β (timeTwist 0 (z i)) U

lemma twBoltzmann_one (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    twBoltzmann s β (1 : Plaquette4D N → G) U = wilsonBoltzmann4D s β U := by
  simp only [twBoltzmann, wilsonBoltzmann4D, wilsonAction4D, Pi.one_apply, one_mul]

lemma twBoltzmann_pos (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    0 < twBoltzmann s β ζ U := Real.exp_pos _

/-- The twisted weight at the product of a central link field and a configuration. -/
lemma twBoltzmann_central_mul (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G)
    (m U : Link4D N → G) (hm : ∀ e, m e ∈ Subgroup.center G) :
    twBoltzmann s β ζ (m * U) =
      twBoltzmann s β (fun p ↦ ζ p * plaquetteHolonomy4D m p) U := by
  simp only [twBoltzmann, plaquetteHolonomy4D_central_mul m U hm, mul_assoc]

/-- The twisted term of the reflected configuration on the reflected plaquette. -/
lemma s_timeTwist_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) {z : Fin 4 → G} (hz : ∀ ν, z ν ∈ Subgroup.center G)
    (U : Link4D N → G) (q : Plaquette4D N) :
    s (timeTwist 0 z (reflPlaq0 q) * plaquetteHolonomy4D (reflLinkConfig0 U) (reflPlaq0 q)) =
      s (timeTwist (-1) z⁻¹ q * plaquetteHolonomy4D U q) := by
  rw [timeTwist_reflPlaq0, timeTwist_inv]
  rcases q with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
  by_cases ha : a = 0
  · subst ha
    exact s_central_refl_time hs_conj hs_inv U y b hab (timeTwist_mem_center (-1) hz _)
  · have h1 : timeTwist (-1) z ((y, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 :=
      timeTwist_of_space _ _ ha
    rw [h1, inv_one]
    exact s_refl_space s U y a b hab ha 1

/-- **THE REFLECTION OF THE RATIO**: the twist `z` of the step `0 → 1`, read on the reflected
configuration, is the twist `z⁻¹` of the step `-1 → 0`. -/
lemma twRatio_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {z : Fin 4 → G}
    (hz : ∀ ν, z ν ∈ Subgroup.center G) (U : Link4D N → G) :
    twRatio s β (timeTwist 0 z) (reflLinkConfig0 U) = twRatio s β (timeTwist (-1) z⁻¹) U := by
  have hsum : ∑ p : Plaquette4D N,
        (s (timeTwist 0 z p * plaquetteHolonomy4D (reflLinkConfig0 U) p) -
          s (plaquetteHolonomy4D (reflLinkConfig0 U) p)) =
      ∑ q : Plaquette4D N,
        (s (timeTwist (-1) z⁻¹ q * plaquetteHolonomy4D U q) -
          s (plaquetteHolonomy4D U q)) := by
    rw [← Equiv.sum_comp (reflPlaq0 (N := N))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [s_timeTwist_refl hs_conj hs_inv hz U q, s_plaquetteHolonomy4D_refl hs_conj hs_inv U q]
  unfold twRatio
  rw [hsum]

/-- **THE PRODUCT OF THE WEIGHT, A RATIO AND A REFLECTED RATIO** is the weight twisted on two
consecutive time steps (the two steps are distinct as soon as `0 ≠ -1` on the time circle). -/
lemma boltzmann_mul_ratio_mul_ratio_refl {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (hne : (0 : ZMod (N 0)) ≠ -1) (zi zj : Fin 4 → G)
    (hzj : ∀ ν, zj ν ∈ Subgroup.center G) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U *
        (twRatio s β (timeTwist 0 zj) (reflLinkConfig0 U) * twRatio s β (timeTwist 0 zi) U) =
      twBoltzmann s β (twoStepTwist zi zj) U := by
  rw [twRatio_refl hs_conj hs_inv β hzj U]
  unfold wilsonBoltzmann4D wilsonAction4D twRatio twBoltzmann
  rw [← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_)
  by_cases hp : p.1 0 = 0
  · have h1 : timeTwist (-1) zj⁻¹ p = 1 := timeTwist_of_ne _ (by rw [hp]; exact hne)
    simp only [twoStepTwist, h1, one_mul, mul_one]
    ring
  · have h1 : timeTwist 0 zi p = 1 := timeTwist_of_ne _ hp
    simp only [twoStepTwist, h1, one_mul]
    ring

/-- The four links of a plaquette of the time step `0 → 1` are not links of the negative half. -/
lemma not_negHalf_of_time_step {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) (x : Site4D N)
    (hx0 : x 0 = 0) (b : Fin 4) (hb0 : b ≠ 0) :
    ¬ isNegHalfLink n ((x, 0) : Link4D N) ∧
      ¬ isNegHalfLink n ((shiftSite4D x 0, b) : Link4D N) ∧
      ¬ isNegHalfLink n ((shiftSite4D x b, 0) : Link4D N) ∧
      ¬ isNegHalfLink n ((x, b) : Link4D N) := by
  have h0 : (x 0).val = 0 := by rw [hx0]; exact ZMod.val_zero
  have h1 : ((shiftSite4D x 0) 0).val = 1 := by
    have e : (shiftSite4D x 0) 0 = 1 := by simp [shiftSite4D, hx0]
    rw [e, ZMod.val_one_eq_one_mod, hN0]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : (shiftSite4D x b) 0 = x 0 := by simp [shiftSite4D, Ne.symm hb0]
  refine ⟨fun hneg ↦ ?_, fun hneg ↦ ?_, fun hneg ↦ ?_, fun hneg ↦ ?_⟩
  · unfold isNegHalfLink at hneg
    rw [ite_eq_left rfl, h0] at hneg
    omega
  · unfold isNegHalfLink at hneg
    rw [ite_eq_right hb0, h1] at hneg
    omega
  · unfold isNegHalfLink at hneg
    rw [ite_eq_left rfl] at hneg
    have h : n ≤ ((shiftSite4D x b) 0).val := hneg
    rw [hb, h0] at h
    omega
  · unfold isNegHalfLink at hneg
    rw [ite_eq_right hb0, h0] at hneg
    omega

/-- The ratio of the twist of the step `0 → 1` does not read the links of the negative half. -/
lemma twRatio_timeTwist_supp {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) (s : G → ℝ) (β : ℝ)
    (z : Fin 4 → G) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    twRatio s β (timeTwist 0 z) U = twRatio s β (timeTwist 0 z) V := by
  unfold twRatio
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  by_cases hc : a = 0 ∧ x 0 = 0 ∧ x b = 0
  · obtain ⟨rfl, hx0, _⟩ := hc
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    obtain ⟨h1, h2, h3, h4⟩ := not_negHalf_of_time_step hN0 hn x hx0 b hb0
    have hhol : plaquetteHolonomy4D U ((x, ⟨(0, b), hab⟩) : Plaquette4D N) =
        plaquetteHolonomy4D V (x, ⟨(0, b), hab⟩) := by
      simp only [plaquetteHolonomy4D, h _ h1, h _ h2, h _ h3, h _ h4]
    rw [hhol]
  · have h1 : timeTwist 0 z ((x, ⟨(a, b), hab⟩) : Plaquette4D N) = 1 := by
      rw [timeTwist_apply]
      exact ite_eq_right hc
    rw [h1, one_mul, one_mul, sub_self, sub_self]

lemma halfObs_supp {ι : Type*} [Fintype ι] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (s : G → ℝ) (β : ℝ) (z : ι → Fin 4 → G) (c : ι → ℝ) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    halfObs s β z c U = halfObs s β z c V := by
  unfold halfObs
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twRatio_timeTwist_supp hN0 hn s β (z i) U V h]

/-- The weight times the observable of the positive half and its reflection, as a double sum of
weights twisted on two time steps. -/
lemma boltzmann_mul_halfObs_refl {ι : Type*} [Fintype ι] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (hne : (0 : ZMod (N 0)) ≠ -1) (z : ι → Fin 4 → G)
    (hz : ∀ i ν, z i ν ∈ Subgroup.center G) (c : ι → ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U * (halfObs s β z c (reflLinkConfig0 U) * halfObs s β z c U) =
      ∑ i, ∑ j, c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U := by
  unfold halfObs
  rw [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← boltzmann_mul_ratio_mul_ratio_refl hs_conj hs_inv β hne (z i) (z j) (hz j) U]
  ring

end TwistedWeights

/-! ## Part 7. The twisted partition function and its positive definiteness -/

section Partition

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma continuous_twBoltzmann {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (ζ : Plaquette4D N → G) :
    Continuous (twBoltzmann s β ζ : (Link4D N → G) → ℝ) := by
  unfold twBoltzmann
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

lemma continuous_twRatio {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (ζ : Plaquette4D N → G) :
    Continuous (twRatio s β ζ : (Link4D N → G) → ℝ) := by
  unfold twRatio
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun p _ ↦
    (hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))).sub
      (hs.comp (continuous_plaquetteHolonomy4D G p))

lemma continuous_halfObs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ι : Type*} [Fintype ι]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (z : ι → Fin 4 → G) (c : ι → ℝ) :
    Continuous (halfObs s β z c : (Link4D N → G) → ℝ) := by
  unfold halfObs
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_twRatio G hs β _)

/-- The partition function twisted by a plaquette field `ζ`. -/
def twPartition (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) : ℝ :=
  ∫ U : Link4D N → G, twBoltzmann s β ζ U ∂(linkHaar4D G N)

omit [T2Space G] [SecondCountableTopology G] in
/-- **K-CF1**: at the trivial twist the twisted partition function is the partition function. -/
theorem twPartition_one (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    twPartition G s β N (1 : Plaquette4D N → G) = wilsonPartition4D G s β N := by
  unfold twPartition wilsonPartition4D
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ twBoltzmann_one s β U)

theorem twPartition_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) : 0 < twPartition G s β N ζ := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_twBoltzmann G (N := N) hs β ζ).continuousOn
  have hle : ∀ U : Link4D N → G, twBoltzmann s β ζ u₀ ≤ twBoltzmann s β ζ U :=
    fun U ↦ hu₀ (Set.mem_univ U)
  have hint : Integrable (twBoltzmann s β ζ) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_twBoltzmann G (N := N) hs β ζ)
  have hint_const : Integrable (fun _ : Link4D N → G ↦ twBoltzmann s β ζ u₀)
      (linkHaar4D G N) := integrable_const _
  have hint_le := integral_mono hint_const hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le (twBoltzmann_pos s β ζ u₀) hint_le

omit [T2Space G] [SecondCountableTopology G] in
/-- Left multiplication by a link field preserves the product Haar measure. -/
lemma measurePreserving_link_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (m : Link4D N → G) :
    MeasurePreserving (fun U : Link4D N → G ↦ m * U) (linkHaar4D G N) (linkHaar4D G N) := by
  have hf : ∀ e : Link4D N, MeasurePreserving (fun u : G ↦ m e * u) (probHaar G) (probHaar G) :=
    fun e ↦ ⟨measurable_const_mul (m e), probHaar_mul_left G (m e)⟩
  exact MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
    (fun _ : Link4D N ↦ probHaar G) hf

/-- **THE COBOUNDARY LAW OF THE TWISTED PARTITION FUNCTION**: a twist and its product with the
holonomy of a central link field have the same partition function. -/
theorem twPartition_coboundary {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) (m : Link4D N → G)
    (hm : ∀ e, m e ∈ Subgroup.center G) :
    twPartition G s β N ζ =
      twPartition G s β N (fun p ↦ ζ p * plaquetteHolonomy4D m p) := by
  have hmp := measurePreserving_link_mul G (N := N) m
  have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
    (f := fun U : Link4D N → G ↦ twBoltzmann s β ζ U)
    (by rw [hmp.map_eq]; exact (continuous_twBoltzmann G hs β ζ).aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  simp_rw [twBoltzmann_central_mul s β ζ m _ hm] at hmap
  exact hmap

/-- The partition function twisted on the time step leaving the slice `0`. -/
def Zt (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) : ℝ :=
  twPartition G s β N (timeTwist 0 z)

omit [T2Space G] [SecondCountableTopology G] in
theorem Zt_one (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Zt G s β N 1 = wilsonPartition4D G s β N := by
  have h : (timeTwist 0 (1 : Fin 4 → G) : Plaquette4D N → G) = 1 := by
    funext p
    exact timeTwist_one 0 p
  unfold Zt
  rw [h, twPartition_one]

theorem Zt_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) : 0 < Zt G s β N z :=
  twPartition_pos G hs β N _

omit [T2Space G] [SecondCountableTopology G] in
/-- **CF6, no flux where the twist is not seen**: if the plaquette function does not see the
entries of `z`, the twisted partition function is the partition function. -/
theorem Zt_eq_of_blind (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) (hblind : ∀ ν u, s (z ν * u) = s u) :
    Zt G s β N z = wilsonPartition4D G s β N := by
  unfold Zt twPartition wilsonPartition4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show twBoltzmann s β (timeTwist 0 z) U = wilsonBoltzmann4D s β U
  unfold twBoltzmann wilsonBoltzmann4D wilsonAction4D
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  unfold timeTwist
  split_ifs
  · exact hblind _ _
  · rw [one_mul]

/-- The twist on two consecutive time steps has the partition function of the twist of one. -/
lemma twPartition_twoStep {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (zi zj : Fin 4 → G) (hzj : ∀ ν, zj ν ∈ Subgroup.center G) :
    twPartition G s β N (twoStepTwist zi zj) = Zt G s β N (zi * zj⁻¹) := by
  have hm : ∀ e : Link4D N, sliceField zj e ∈ Subgroup.center G :=
    fun e ↦ sliceField_mem_center hzj e
  rw [twPartition_coboundary G hs β N (twoStepTwist zi zj) (sliceField zj) hm]
  unfold Zt
  refine congrArg (twPartition G s β N) ?_
  funext p
  show timeTwist 0 zi p * timeTwist (-1) zj⁻¹ p * plaquetteHolonomy4D (sliceField zj) p =
    timeTwist 0 (zi * zj⁻¹) p
  rw [plaquetteHolonomy4D_sliceField zj hzj p, timeTwist_mul, timeTwist_inv, timeTwist_inv]
  group

/-- **CF3, THE TWISTED PARTITION FUNCTION IS POSITIVE DEFINITE.**  On a torus with an even time
side, for a continuous class function with `s u⁻¹ = s u`, a finite family of central twists and
real coefficients: `0 ≤ ∑ i, ∑ j, c i * c j * Zt (z i * (z j)⁻¹)`. -/
theorem Zt_posDef {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {ι : Type*} [Fintype ι] (z : ι → Fin 4 → G)
    (hz : ∀ i ν, z i ν ∈ Subgroup.center G) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Zt G s β N (z i * (z j)⁻¹) := by
  have hne : (0 : ZMod (N 0)) ≠ -1 := by
    have h1lt : 1 < N 0 := by omega
    have : Fact (1 < N 0) := ⟨h1lt⟩
    intro h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  have hRP := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β
    (continuous_halfObs G hs β z c) (halfObs_supp hN0 hn s β z c)
  have hZ := wilsonPartition4D_pos G hs β N
  have hint : 0 ≤ ∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
      (halfObs s β z c (reflLinkConfig0 U) * halfObs s β z c U) ∂(linkHaar4D G N) := by
    have h := mul_nonneg hRP hZ.le
    unfold ymExpect4D at h
    rw [div_mul_cancel₀ _ hZ.ne'] at h
    exact h
  have hc1 : ∀ i j, Continuous (fun U : Link4D N → G ↦
      c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U) :=
    fun i j ↦ continuous_const.mul (continuous_twBoltzmann G hs β _)
  have hc2 : ∀ i, Continuous (fun U : Link4D N → G ↦
      ∑ j, c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U) :=
    fun i ↦ continuous_finsetSum _ fun j _ ↦ hc1 i j
  have hsum : ∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
        (halfObs s β z c (reflLinkConfig0 U) * halfObs s β z c U) ∂(linkHaar4D G N) =
      ∑ i, ∑ j, c i * c j * Zt G s β N (z i * (z j)⁻¹) := by
    calc ∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
          (halfObs s β z c (reflLinkConfig0 U) * halfObs s β z c U) ∂(linkHaar4D G N)
        = ∫ U : Link4D N → G,
            ∑ i, ∑ j, c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U
              ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall
            (boltzmann_mul_halfObs_refl hs_conj hs_inv β hne z hz c))
      _ = ∑ i, ∫ U : Link4D N → G,
            ∑ j, c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U
              ∂(linkHaar4D G N) :=
          integral_finsetSum _ fun i _ ↦ integrable_continuous_linkHaar4D G (hc2 i)
      _ = ∑ i, ∑ j, ∫ U : Link4D N → G,
            c i * c j * twBoltzmann s β (twoStepTwist (z i) (z j)) U ∂(linkHaar4D G N) :=
          Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum _ fun j _ ↦ integrable_continuous_linkHaar4D G (hc1 i j)
      _ = ∑ i, ∑ j, c i * c j * twPartition G s β N (twoStepTwist (z i) (z j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            integral_const_mul _ _
      _ = ∑ i, ∑ j, c i * c j * Zt G s β N (z i * (z j)⁻¹) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [twPartition_twoStep G hs β N (z i) (z j) (hz j)]
  rw [hsum] at hint
  exact hint

end Partition

/-! ## Part 8. The sectors of a finite commutative group of twists -/

section Sectors

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The sector of the character `ψ` of a finite commutative group `A` of twists `τ`. -/
def sector (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re * Zt G s β N (τ a)

omit [T2Space G] [SecondCountableTopology G] in
/-- **CF4, the sectors sum to the partition function.** -/
theorem sum_sector (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    ∑ ψ : AddChar A ℂ, sector G s β N τ ψ = wilsonPartition4D G s β N := by
  classical
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hre : ∀ a : A,
      ∑ ψ : AddChar A ℂ, (ψ a).re = if a = 0 then (Fintype.card A : ℝ) else 0 := by
    intro a
    have h := congrArg Complex.re (AddChar.sum_apply_eq_ite a)
    rw [Complex.re_sum] at h
    rw [h]
    split_ifs <;> simp
  unfold sector
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, hre, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [hτ0, Zt_one, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- The sector of the trivial character is positive. -/
theorem sector_zero_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) : 0 < sector G s β N τ 0 := by
  unfold sector
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  refine Finset.sum_pos (fun a _ ↦ ?_) Finset.univ_nonempty
  rw [AddChar.zero_apply, Complex.one_re, one_mul]
  exact Zt_pos G hs β N (τ a)

/-- **CF4, on a torus with an even time side every sector is non-negative.** -/
theorem sector_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (τ : A → Fin 4 → G)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    (ψ : AddChar A ℂ) : 0 ≤ sector G s β N τ ψ := by
  have hsub : ∀ a b : A, τ a * (τ b)⁻¹ = τ (a - b) := by
    intro a b
    have h := hτadd (a - b) b
    rw [sub_add_cancel] at h
    rw [h, mul_inv_cancel_right]
  have hre : ∀ a b : A,
      (ψ (a - b)).re = (ψ a).re * (ψ b).re + (ψ a).im * (ψ b).im := by
    intro a b
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have P1 := Zt_posDef G hN0 hn hs hs_conj hs_inv β τ hτc (fun a ↦ (ψ a).re)
  have P2 := Zt_posDef G hN0 hn hs hs_conj hs_inv β τ hτc (fun a ↦ (ψ a).im)
  have hsum : ∑ a : A, ∑ b : A, (ψ (a - b)).re * Zt G s β N (τ (a - b)) =
      (∑ a : A, ∑ b : A, (ψ a).re * (ψ b).re * Zt G s β N (τ a * (τ b)⁻¹)) +
        ∑ a : A, ∑ b : A, (ψ a).im * (ψ b).im * Zt G s β N (τ a * (τ b)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hre a b, hsub a b]
    ring
  have hshift : ∑ a : A, ∑ b : A, (ψ (a - b)).re * Zt G s β N (τ (a - b)) =
      (Fintype.card A : ℝ) * ∑ c : A, (ψ c).re * Zt G s β N (τ c) := by
    rw [Finset.sum_comm]
    have hb : ∀ b : A, ∑ a : A, (ψ (a - b)).re * Zt G s β N (τ (a - b)) =
        ∑ c : A, (ψ c).re * Zt G s β N (τ c) :=
      fun b ↦ Fintype.sum_equiv (Equiv.subRight b) _ _ (fun a ↦ rfl)
    simp only [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ (Fintype.card A : ℝ) * ∑ c : A, (ψ c).re * Zt G s β N (τ c) := by
    rw [← hshift, hsum]
    exact add_nonneg P1 P2
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h0 : 0 ≤ ∑ c : A, (ψ c).re * Zt G s β N (τ c) :=
    (mul_nonneg_iff_of_pos_left hcard).mp hnn
  unfold sector
  exact mul_nonneg (inv_nonneg.mpr hcard.le) h0

omit [T2Space G] [SecondCountableTopology G] in
/-- **CF6**: if the plaquette function does not see the twists, every sector but the one of the
trivial character vanishes. -/
theorem sector_eq_zero_of_blind (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (hblind : ∀ a ν u, s (τ a ν * u) = s u) {ψ : AddChar A ℂ}
    (hψ : ψ ≠ 0) : sector G s β N τ ψ = 0 := by
  classical
  have hZ : ∀ a, Zt G s β N (τ a) = wilsonPartition4D G s β N :=
    fun a ↦ Zt_eq_of_blind G s β N (τ a) (hblind a)
  have h := congrArg Complex.re (AddChar.sum_eq_ite ψ)
  rw [Complex.re_sum, ite_eq_right hψ, Complex.zero_re] at h
  unfold sector
  simp only [hZ, ← Finset.sum_mul]
  rw [h, zero_mul, mul_zero]

open Classical in
/-- The sum of the ratios of the sectors of the nontrivial characters to the sector of the
trivial character. -/
def fluxSum (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) : ℝ :=
  ∑ ψ ∈ (Finset.univ : Finset (AddChar A ℂ)).erase 0,
    sector G s β N τ ψ / sector G s β N τ 0

open Classical in
/-- The partition function is the sector of the trivial character times one plus the sum of the
ratios. -/
theorem wilsonPartition4D_eq_sector_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    wilsonPartition4D G s β N = sector G s β N τ 0 * (1 + fluxSum G s β N τ) := by
  have h0 := sector_zero_pos G hs β N τ
  have hsplit : sector G s β N τ 0 +
      ∑ ψ ∈ (Finset.univ : Finset (AddChar A ℂ)).erase 0, sector G s β N τ ψ =
        wilsonPartition4D G s β N := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact sum_sector G s β N τ hτ0
  unfold fluxSum
  rw [← Finset.sum_div, mul_add, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ h0.ne']
  exact hsplit.symm

theorem one_add_fluxSum_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    0 < 1 + fluxSum G s β N τ := by
  have hZ := wilsonPartition4D_pos G hs β N
  rw [wilsonPartition4D_eq_sector_mul G hs β N τ hτ0] at hZ
  exact (mul_pos_iff_of_pos_left (sector_zero_pos G hs β N τ)).mp hZ

open Classical in
omit [T2Space G] [SecondCountableTopology G] in
theorem fluxSum_eq_zero_of_blind (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (hblind : ∀ a ν u, s (τ a ν * u) = s u) :
    fluxSum G s β N τ = 0 := by
  unfold fluxSum
  refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
  rw [sector_eq_zero_of_blind G s β N τ hblind (Finset.ne_of_mem_erase hψ), zero_div]

/-! ## Part 9. The swap defect -/

/-- **CF5, THE EXACT IDENTITY**: the swap defect is the defect of the sector of the trivial
character plus the bracket of the sums of the ratios of the other sectors.  No hypothesis on the
signs of the other sectors. -/
theorem swapDefect4D_eq_neutral_add_flux {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    swapDefect4D G s β L =
      (2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
          Real.log (sector G s β (boxFull4D L) τ 0)) +
        (2 * Real.log (1 + fluxSum G s β (boxHalf4D L) τ) -
          Real.log (1 + fluxSum G s β (boxFull4D L) τ)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h : swapDefect4D G s β L =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) :=
    swapDefect4D_of_nonneg G s hβ hL
  rw [h, wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0,
    wilsonPartition4D_eq_sector_mul G hs β (boxFull4D L) τ hτ0]
  exact log_split_of_pos _ _ _ _ (sector_zero_pos G hs β _ τ) (sector_zero_pos G hs β _ τ)
    (one_add_fluxSum_pos G hs β _ τ hτ0) (one_add_fluxSum_pos G hs β _ τ hτ0)

open Classical in
/-- **CF5, THE BOUND**: if every ratio of the half box is at most `ρ`, the bracket of the ratios
is at most `2 (card A - 1) ρ`.  The sectors of the full box are non-negative because its time side
`2 L` is even. -/
theorem flux_bracket_le_of_ratio_le {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) {ρ : ℝ}
    (hρ : ∀ ψ : AddChar A ℂ, ψ ≠ 0 →
      sector G s β (boxHalf4D L) τ ψ / sector G s β (boxHalf4D L) τ 0 ≤ ρ) :
    2 * Real.log (1 + fluxSum G s β (boxHalf4D L) τ) -
        Real.log (1 + fluxSum G s β (boxFull4D L) τ) ≤
      2 * ((Fintype.card A : ℝ) - 1) * ρ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN0 : boxFull4D L 0 = 2 * L := by simp [boxFull4D]
  have hfull : 0 ≤ fluxSum G s β (boxFull4D L) τ := by
    unfold fluxSum
    refine Finset.sum_nonneg fun ψ _ ↦ div_nonneg ?_ (sector_zero_pos G hs β _ τ).le
    exact sector_nonneg G hN0 hL hs hs_conj hs_inv β τ hτadd hτc ψ
  have hhalf : fluxSum G s β (boxHalf4D L) τ ≤ ((Fintype.card A : ℝ) - 1) * ρ := by
    have h1 := Finset.sum_le_card_nsmul ((Finset.univ : Finset (AddChar A ℂ)).erase 0)
      (fun ψ ↦ sector G s β (boxHalf4D L) τ ψ / sector G s β (boxHalf4D L) τ 0) ρ
      (fun ψ hψ ↦ hρ ψ (Finset.ne_of_mem_erase hψ))
    have hcard : ((Finset.univ : Finset (AddChar A ℂ)).erase 0).card = Fintype.card A - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq]
    rw [hcard, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
    unfold fluxSum
    exact h1
  have hpos := one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have hb := flux_bracket_le _ _ hpos hfull
  linarith

/-- **CF6**: where the plaquette function does not see the twists, the swap defect is the defect
of the sector of the trivial character alone. -/
theorem swapDefect4D_eq_neutral_of_blind {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hblind : ∀ a ν u, s (τ a ν * u) = s u) :
    swapDefect4D G s β L =
      2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
        Real.log (sector G s β (boxFull4D L) τ 0) := by
  rw [swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0,
    fluxSum_eq_zero_of_blind G s β (boxHalf4D L) τ hblind,
    fluxSum_eq_zero_of_blind G s β (boxFull4D L) τ hblind]
  simp

end Sectors

/-! ## Part 10. The count on the quaternion group -/

section Q8

/-- The number of `(a₁, a₂, a₃, g)` in `Q₈⁴` with the `aᵢ` commuting in pairs and
`g aᵢ g⁻¹ = zᵢ aᵢ`.  A nested sum, as `NonAbelian4DRefuter.countQuotQuad`. -/
def q8Count (z₁ z₂ z₃ : QuaternionGroup 2) : ℕ :=
  ∑ a₁ : QuaternionGroup 2, ∑ a₂ : QuaternionGroup 2, ∑ a₃ : QuaternionGroup 2,
    ∑ g : QuaternionGroup 2,
      if a₁ * a₂ = a₂ * a₁ ∧ a₁ * a₃ = a₃ * a₁ ∧ a₂ * a₃ = a₃ * a₂ ∧
          g * a₁ * g⁻¹ = z₁ * a₁ ∧ g * a₂ * g⁻¹ = z₂ * a₂ ∧ g * a₃ * g⁻¹ = z₃ * a₃
      then 1 else 0

/-- The twist of the centre of `Q₈`: `QuaternionGroup.a 2` is its element `-1`. -/
def q8Sign (e : Bool) : QuaternionGroup 2 := if e then QuaternionGroup.a 2 else 1

/-- The twist of the centre is central. -/
theorem q8Sign_central :
    ∀ (e : Bool) (g : QuaternionGroup 2), q8Sign e * g = g * q8Sign e := by
  decide

set_option maxRecDepth 100000 in
/-- **CF7, the untwisted count**: `736` (the count of `NonAbelian4DRefuter`, by another road). -/
theorem q8Count_one : q8Count 1 1 1 = 736 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **CF7, the seven twisted counts**: `96` at every nontrivial twist of the centre. -/
theorem q8Count_twisted : ∀ e₁ e₂ e₃ : Bool, (e₁ || e₂ || e₃) = true →
    q8Count (q8Sign e₁) (q8Sign e₂) (q8Sign e₃) = 96 := by decide +kernel

/-- **K-CF3**: the sectors of the count: `22` at the trivial character, `10` at each of the seven
others, `92` in all, and `92` orbits by Burnside's lemma. -/
theorem q8_sector_arithmetic :
    (736 + 7 * 96) / 64 = 22 ∧ (736 - 96) / 64 = 10 ∧ 22 + 7 * 10 = 92 ∧ 736 / 8 = 92 := by
  decide

end Q8

end

end Aperanton.CentreFluxSwapSplit4D

#print axioms Aperanton.CentreFluxSwapSplit4D.swapDefect_eq_neutral_add_flux
#print axioms Aperanton.CentreFluxSwapSplit4D.excited_sum_pinched_below_threshold
#print axioms Aperanton.CentreFluxSwapSplit4D.plaquetteHolonomy4D_central_mul
#print axioms Aperanton.CentreFluxSwapSplit4D.plaquetteHolonomy4D_sliceField
#print axioms Aperanton.CentreFluxSwapSplit4D.torusFlux_coboundary
#print axioms Aperanton.CentreFluxSwapSplit4D.torusFlux_timeTwist
#print axioms Aperanton.CentreFluxSwapSplit4D.timeTwist_ne_coboundary
#print axioms Aperanton.CentreFluxSwapSplit4D.twRatio_refl
#print axioms Aperanton.CentreFluxSwapSplit4D.twPartition_one
#print axioms Aperanton.CentreFluxSwapSplit4D.twPartition_coboundary
#print axioms Aperanton.CentreFluxSwapSplit4D.Zt_posDef
#print axioms Aperanton.CentreFluxSwapSplit4D.sum_sector
#print axioms Aperanton.CentreFluxSwapSplit4D.sector_nonneg
#print axioms Aperanton.CentreFluxSwapSplit4D.sector_eq_zero_of_blind
#print axioms Aperanton.CentreFluxSwapSplit4D.swapDefect4D_eq_neutral_add_flux
#print axioms Aperanton.CentreFluxSwapSplit4D.flux_bracket_le_of_ratio_le
#print axioms Aperanton.CentreFluxSwapSplit4D.swapDefect4D_eq_neutral_of_blind
#print axioms Aperanton.CentreFluxSwapSplit4D.q8Count_one
#print axioms Aperanton.CentreFluxSwapSplit4D.q8Count_twisted
