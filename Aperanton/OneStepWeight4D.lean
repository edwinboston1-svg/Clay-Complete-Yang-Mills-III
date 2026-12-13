/-
  Aperanton/OneStepWeight4D.lean -- THE WEIGHT: `e^{β s} = a₀ (1 + ρ)` WITH `∫ ρ = 0`, THE EXACT
  EXPANSION OF WILSON'S WEIGHT OVER THE PLAQUETTES OF THE CHOSEN SLABS, AND THE BOUNDS.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md
  (staked before this module, commit 41482cbadb), item 2 of its route; part of prediction S4.

  Part 1.  `a0 s β = ∫ e^{β s}`, `rho s β = e^{β s}/a₀ - 1`.
    `one_le_a0` (from `x + 1 ≤ e^x` and `∫ s = 0`), `isCentralSym_rho`, `integral_rho`,
    `abs_rho_le : |ρ| ≤ 3 M β`, `abs_rho_sub_le : |ρ - β s| ≤ 3 M² β²` for `0 ≤ β`, `β M ≤ 1`.
  Part 2.  `Tset n` (the times `0`, `1` and `n - 1 … 2n - 1`), `tlO O` (the plaquettes with a
    time side in the slabs of `O`), `restE` (the weight of all the other plaquettes).
    `wilsonBoltzmann4D_eq_expansion`: `e^{β S} = a₀^K · restE · ∏_{Q ∈ tlO (Tset n)} (1 + ρ(U_Q))`.
    `NO A O`, `IA A X`, `I0 A X`; `NO_eq_sum`: `NO A O = ∑_{X ⊆ tlO O} IA A X`;
    `integral_boltzmann_mul`: `∫ e^{β S} A = a₀^K · NO A (Tset n)`.
  Part 3.  Bounds.  `abs_wX_le`, `abs_restE_sub_one_le`, `abs_IA_le`, `abs_I0_le`,
    `abs_IA_sub_I0_le`, `abs_prod_sub_prod_le`.

  What is NOT in this module.  No cancellation, no law.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCut4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D

noncomputable section

/-! ## Part 1. The polymer function -/

section Polymer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- `a₀(β) = ∫ e^{β s}`. -/
def a0 (s : G → ℝ) (β : ℝ) : ℝ := ∫ g : G, Real.exp (β * s g) ∂(probHaar G)

/-- `ρ_β = e^{β s} / a₀(β) - 1`. -/
def rho (s : G → ℝ) (β : ℝ) (g : G) : ℝ := Real.exp (β * s g) / a0 s β - 1

lemma continuous_exp_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (fun g : G ↦ Real.exp (β * s g)) :=
  Real.continuous_exp.comp (continuous_const.mul hs)

lemma one_le_a0 {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    (β : ℝ) : 1 ≤ a0 s β := by
  have i1 : Integrable (fun g : G ↦ β * s g) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hs)
  have h1 : ∫ g : G, (β * s g + 1) ∂(probHaar G) ≤ ∫ g : G, Real.exp (β * s g) ∂(probHaar G) :=
    integral_mono (i1.add (integrable_const 1))
      (continuous_integrable_probHaar (continuous_exp_mul hs β))
      (fun g ↦ Real.add_one_le_exp _)
  have h2 : ∫ g : G, (β * s g + 1) ∂(probHaar G) = 1 := by
    rw [integral_add i1 (integrable_const 1), integral_const_mul, hs0, mul_zero, zero_add,
      integral_const, probReal_univ, one_smul]
  unfold a0
  linarith

lemma a0_pos {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) :
    0 < a0 s β := lt_of_lt_of_le one_pos (one_le_a0 hs hs0 β)

lemma isCentralSym_rho {s : G → ℝ} (hs : IsCentralSym s) (β : ℝ) : IsCentralSym (rho s β) := by
  refine ⟨?_, fun g u ↦ ?_, fun u ↦ ?_⟩
  · show Continuous (fun g : G ↦ Real.exp (β * s g) / a0 s β - 1)
    exact ((continuous_exp_mul hs.cont β).div_const _).sub continuous_const
  · show Real.exp (β * s (g * u * g⁻¹)) / a0 s β - 1 = Real.exp (β * s u) / a0 s β - 1
    rw [hs.conj]
  · show Real.exp (β * s u⁻¹) / a0 s β - 1 = Real.exp (β * s u) / a0 s β - 1
    rw [hs.inv]

lemma integral_rho {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    (β : ℝ) : ∫ g : G, rho s β g ∂(probHaar G) = 0 := by
  have ha : a0 s β ≠ 0 := (a0_pos hs hs0 β).ne'
  have i1 : Integrable (fun g : G ↦ Real.exp (β * s g) / a0 s β) (probHaar G) :=
    (continuous_integrable_probHaar (continuous_exp_mul hs β)).div_const _
  show ∫ g : G, (Real.exp (β * s g) / a0 s β - 1) ∂(probHaar G) = 0
  rw [integral_sub i1 (integrable_const 1), integral_div, integral_const, probReal_univ, one_smul]
  show a0 s β / a0 s β - 1 = 0
  rw [div_self ha, sub_self]

lemma exp_eq_a0_mul {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    (β : ℝ) (g : G) : Real.exp (β * s g) = a0 s β * (1 + rho s β g) := by
  have ha : a0 s β ≠ 0 := (a0_pos hs hs0 β).ne'
  unfold rho
  field_simp
  ring

lemma abs_mul_le_of_bound {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β)
    (g : G) : |β * s g| ≤ β * M := by
  rw [abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (hM g) hβ0

lemma abs_exp_mul_sub_one_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1) (g : G) : |Real.exp (β * s g) - 1| ≤ 2 * (β * M) := by
  have hx := abs_mul_le_of_bound hM hβ0 g
  have h := Real.abs_exp_sub_one_le (hx.trans hβM)
  linarith

lemma abs_exp_mul_sub_one_sub_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1) (g : G) :
    |Real.exp (β * s g) - 1 - β * s g| ≤ (β * M) ^ 2 := by
  have hx := abs_mul_le_of_bound hM hβ0 g
  have h := Real.abs_exp_sub_one_sub_id_le (hx.trans hβM)
  have h2 : (β * s g) ^ 2 ≤ (β * M) ^ 2 := by
    rw [← sq_abs (β * s g)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith

lemma abs_a0_sub_one_le {s : G → ℝ} (hs : Continuous s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1) : |a0 s β - 1| ≤ (β * M) ^ 2 := by
  have i1 := continuous_integrable_probHaar (G := G) (continuous_exp_mul hs β)
  have i2 : Integrable (fun g : G ↦ β * s g) (probHaar G) :=
    continuous_integrable_probHaar (continuous_const.mul hs)
  have e : a0 s β - 1 = ∫ g : G, (Real.exp (β * s g) - 1 - β * s g) ∂(probHaar G) := by
    have h1 : ∫ g : G, (Real.exp (β * s g) - 1 - β * s g) ∂(probHaar G) =
        (∫ g : G, (Real.exp (β * s g) - 1) ∂(probHaar G)) - ∫ g : G, β * s g ∂(probHaar G) :=
      integral_sub (i1.sub (integrable_const 1)) i2
    have h2 : ∫ g : G, (Real.exp (β * s g) - 1) ∂(probHaar G) =
        (∫ g : G, Real.exp (β * s g) ∂(probHaar G)) - ∫ _g : G, (1 : ℝ) ∂(probHaar G) :=
      integral_sub i1 (integrable_const 1)
    rw [h1, h2, integral_const_mul, hs0, mul_zero, sub_zero, integral_const, probReal_univ,
      one_smul]
    rfl
  rw [e]
  have h := norm_integral_le_of_norm_le_const (μ := probHaar G)
    (f := fun g : G ↦ Real.exp (β * s g) - 1 - β * s g) (C := (β * M) ^ 2)
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs]
      exact abs_exp_mul_sub_one_sub_le hM hβ0 hβM g)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- `|ρ| ≤ 3 M β` for `0 ≤ β`, `β M ≤ 1`. -/
lemma abs_rho_le {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1) (g : G) :
    |rho s β g| ≤ 3 * M * β := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have ha := one_le_a0 hs hs0 β
  have hapos : 0 < a0 s β := lt_of_lt_of_le one_pos ha
  have h1 := abs_exp_mul_sub_one_le hM hβ0 hβM g
  have h2 := abs_a0_sub_one_le hs hs0 hM hβ0 hβM
  have hbm : 0 ≤ β * M := mul_nonneg hβ0 hM0
  have hsq : (β * M) ^ 2 ≤ β * M := by nlinarith
  have e : rho s β g = (Real.exp (β * s g) - a0 s β) / a0 s β := by
    unfold rho
    field_simp
  have hnum : |Real.exp (β * s g) - a0 s β| ≤ 3 * M * β := by
    have e2 : Real.exp (β * s g) - a0 s β = (Real.exp (β * s g) - 1) - (a0 s β - 1) := by ring
    rw [e2]
    calc |(Real.exp (β * s g) - 1) - (a0 s β - 1)|
        ≤ |Real.exp (β * s g) - 1| + |a0 s β - 1| := abs_sub _ _
      _ ≤ 2 * (β * M) + β * M := by linarith
      _ = 3 * M * β := by ring
  rw [e, abs_div, abs_of_pos hapos]
  calc |Real.exp (β * s g) - a0 s β| / a0 s β
      ≤ |Real.exp (β * s g) - a0 s β| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos ha
    _ ≤ 3 * M * β := by rw [div_one]; exact hnum

/-- `|ρ - β s| ≤ 3 M² β²` for `0 ≤ β`, `β M ≤ 1`. -/
lemma abs_rho_sub_le {s : G → ℝ} (hs : Continuous s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0)
    {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β) (hβM : β * M ≤ 1) (g : G) :
    |rho s β g - β * s g| ≤ 3 * M ^ 2 * β ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have ha := one_le_a0 hs hs0 β
  have hapos : 0 < a0 s β := lt_of_lt_of_le one_pos ha
  have hx := abs_mul_le_of_bound hM hβ0 g
  have h1 := abs_exp_mul_sub_one_sub_le hM hβ0 hβM g
  have h2 := abs_a0_sub_one_le hs hs0 hM hβ0 hβM
  have hbm : 0 ≤ β * M := mul_nonneg hβ0 hM0
  have e : rho s β g - β * s g =
      ((Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1) - β * s g * (a0 s β - 1)) / a0 s β := by
    unfold rho
    field_simp
    ring
  have h3 : |β * s g * (a0 s β - 1)| ≤ (β * M) ^ 2 := by
    rw [abs_mul]
    calc |β * s g| * |a0 s β - 1| ≤ 1 * (β * M) ^ 2 :=
          mul_le_mul (hx.trans hβM) h2 (abs_nonneg _) zero_le_one
      _ = (β * M) ^ 2 := one_mul _
  have hnum : |(Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1) - β * s g * (a0 s β - 1)| ≤
      3 * M ^ 2 * β ^ 2 := by
    calc |(Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1) - β * s g * (a0 s β - 1)|
        ≤ |(Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1)| + |β * s g * (a0 s β - 1)| :=
          abs_sub _ _
      _ ≤ (|Real.exp (β * s g) - 1 - β * s g| + |a0 s β - 1|) + |β * s g * (a0 s β - 1)| := by
          have := abs_sub (Real.exp (β * s g) - 1 - β * s g) (a0 s β - 1)
          linarith
      _ ≤ (β * M) ^ 2 + (β * M) ^ 2 + (β * M) ^ 2 := by linarith
      _ = 3 * M ^ 2 * β ^ 2 := by ring
  rw [e, abs_div, abs_of_pos hapos]
  calc |(Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1) - β * s g * (a0 s β - 1)| / a0 s β
      ≤ |(Real.exp (β * s g) - 1 - β * s g) - (a0 s β - 1) - β * s g * (a0 s β - 1)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos ha
    _ ≤ 3 * M ^ 2 * β ^ 2 := by rw [div_one]; exact hnum

end Polymer

/-! ## Part 2. The expansion of the weight -/

section Weight

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The times of the slabs that are expanded: `0`, `1` and `n - 1 … 2n - 1`. -/
def Tset (n : ℕ) : Finset ℕ := ({0, 1} : Finset ℕ) ∪ Finset.Icc (n - 1) (2 * n - 1)

/-- The plaquettes with a time side in the slabs whose times are in `O`. -/
def tlO (O : Finset ℕ) : Finset (Plaquette4D N) :=
  Finset.univ.filter (fun Q : Plaquette4D N ↦ Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ O)

/-- The weight of all the plaquettes that are not expanded. -/
def restE (s : G → ℝ) (β : ℝ) (n : ℕ) (U : Link4D N → G) : ℝ :=
  ∏ Q ∈ Finset.univ.filter (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)),
    Real.exp (β * s (plaquetteHolonomy4D U Q))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_restE {s : G → ℝ} (hs : Continuous s) (β : ℝ) (n : ℕ) :
    Continuous (restE (N := N) s β n) := by
  show Continuous (fun U : Link4D N → G ↦
    ∏ Q ∈ Finset.univ.filter (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)),
      Real.exp (β * s (plaquetteHolonomy4D U Q)))
  exact continuous_finsetProd _ fun Q _ ↦ Real.continuous_exp.comp
    (continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G Q)))

/-- **THE EXPANSION OF WILSON'S WEIGHT.** -/
theorem wilsonBoltzmann4D_eq_expansion {s : G → ℝ} (hs : Continuous s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) (n : ℕ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β U = a0 s β ^ (tlO (N := N) (Tset n)).card *
      (restE s β n U * ∏ Q ∈ tlO (Tset n), (1 + rho s β (plaquetteHolonomy4D U Q))) := by
  have h1 : ∏ Q ∈ Finset.univ.filter
        (fun Q : Plaquette4D N ↦ Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n),
        Real.exp (β * s (plaquetteHolonomy4D U Q)) =
      a0 s β ^ (tlO (N := N) (Tset n)).card *
        ∏ Q ∈ tlO (Tset n), (1 + rho s β (plaquetteHolonomy4D U Q)) := by
    unfold tlO
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Q _ ↦ exp_eq_a0_mul hs hs0 β _
  have h2 : wilsonBoltzmann4D s β U =
      ∏ Q : Plaquette4D N, Real.exp (β * s (plaquetteHolonomy4D U Q)) := by
    unfold wilsonBoltzmann4D wilsonAction4D
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun Q : Plaquette4D N ↦ Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n), h1]
  unfold restE
  ring

/-- The unnormalised integral of `A` with the slabs of `O` switched on. -/
def NO (s : G → ℝ) (β : ℝ) (n : ℕ) (A : (Link4D N → G) → ℝ) (O : Finset ℕ) : ℝ :=
  ∫ U : Link4D N → G,
    A U * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q))
      ∂(linkHaar4D G N)

/-- The term of the set `X` of plaquettes. -/
def IA (s : G → ℝ) (β : ℝ) (n : ℕ) (A : (Link4D N → G) → ℝ) (X : Finset (Plaquette4D N)) : ℝ :=
  ∫ U : Link4D N → G, A U * restE s β n U * wX (rho s β) X U ∂(linkHaar4D G N)

/-- The term of the set `X` with the rest of the weight replaced by `1`. -/
def I0 (s : G → ℝ) (β : ℝ) (A : (Link4D N → G) → ℝ) (X : Finset (Plaquette4D N)) : ℝ :=
  ∫ U : Link4D N → G, A U * wX (rho s β) X U ∂(linkHaar4D G N)

/-- `NO A O = ∑_{X ⊆ tlO O} IA A X`. -/
theorem NO_eq_sum {s : G → ℝ} (hs : IsCentralSym s) (β : ℝ) (n : ℕ)
    {A : (Link4D N → G) → ℝ} (hA : Continuous A) (O : Finset ℕ) :
    NO s β n A O = ∑ X ∈ (tlO (N := N) O).powerset, IA s β n A X := by
  unfold NO IA
  have hρ := (isCentralSym_rho hs β).cont
  have hterm : ∀ X : Finset (Plaquette4D N), Integrable
      (fun U : Link4D N → G ↦ A U * restE s β n U * wX (rho s β) X U) (linkHaar4D G N) :=
    fun X ↦ integrable_continuous_linkHaar4D G
      ((hA.mul (continuous_restE hs.cont β n)).mul (continuous_wX hρ X))
  rw [← integral_finsetSum _ fun X _ ↦ hterm X]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show A U * restE s β n U * ∏ Q ∈ tlO O, (1 + rho s β (plaquetteHolonomy4D U Q)) =
    ∑ X ∈ (tlO (N := N) O).powerset, A U * restE s β n U * wX (rho s β) X U
  rw [Finset.prod_one_add, Finset.mul_sum]
  rfl

/-- `∫ e^{β S} A = a₀^K · NO A (Tset n)`. -/
theorem integral_boltzmann_mul {s : G → ℝ} (hs : Continuous s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (β : ℝ) (n : ℕ) (A : (Link4D N → G) → ℝ) :
    ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * A U ∂(linkHaar4D G N) =
      a0 s β ^ (tlO (N := N) (Tset n)).card * NO s β n A (Tset n) := by
  unfold NO
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β U * A U = a0 s β ^ (tlO (N := N) (Tset n)).card *
    (A U * restE s β n U * ∏ Q ∈ tlO (Tset n), (1 + rho s β (plaquetteHolonomy4D U Q)))
  rw [wilsonBoltzmann4D_eq_expansion hs hs0 β n U]
  ring

end Weight

/-! ## Part 3. Bounds -/

section Bounds

/-- The difference of two products whose factors are close. -/
lemma abs_prod_sub_prod_le {ι : Type*} (X : Finset ι) (a b : ι → ℝ) {B δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (ha : ∀ i ∈ X, |a i| ≤ B) (hb : ∀ i ∈ X, |b i| ≤ B)
    (hab : ∀ i ∈ X, |a i - b i| ≤ δ) :
    |∏ i ∈ X, a i - ∏ i ∈ X, b i| ≤ X.card * δ * B ^ (X.card - 1) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert i X hi ih =>
    have ha' : ∀ j ∈ X, |a j| ≤ B := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb' : ∀ j ∈ X, |b j| ≤ B := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hab' : ∀ j ∈ X, |a j - b j| ≤ δ := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have IH := ih ha' hb' hab'
    have hai := ha i (Finset.mem_insert_self i X)
    have habi := hab i (Finset.mem_insert_self i X)
    have hpb : |∏ j ∈ X, b j| ≤ B ^ X.card := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ X, |b j| ≤ ∏ _j ∈ X, B :=
            Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) hb'
        _ = B ^ X.card := Finset.prod_const B
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have e : a i * ∏ j ∈ X, a j - b i * ∏ j ∈ X, b j =
        a i * (∏ j ∈ X, a j - ∏ j ∈ X, b j) + (a i - b i) * ∏ j ∈ X, b j := by ring
    rw [e]
    have h1 : |a i * (∏ j ∈ X, a j - ∏ j ∈ X, b j)| ≤ B * (X.card * δ * B ^ (X.card - 1)) := by
      rw [abs_mul]
      exact mul_le_mul hai IH (abs_nonneg _) hB
    have h2 : |(a i - b i) * ∏ j ∈ X, b j| ≤ δ * B ^ X.card := by
      rw [abs_mul]
      exact mul_le_mul habi hpb (abs_nonneg _) hδ
    have h3 : B * (X.card * δ * B ^ (X.card - 1)) ≤ X.card * δ * B ^ X.card := by
      rcases Nat.eq_zero_or_pos X.card with h0 | hpos
      · rw [h0]
        simp
      · have e2 : B ^ X.card = B * B ^ (X.card - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [e2]
        exact le_of_eq (by ring)
    calc |a i * (∏ j ∈ X, a j - ∏ j ∈ X, b j) + (a i - b i) * ∏ j ∈ X, b j|
        ≤ |a i * (∏ j ∈ X, a j - ∏ j ∈ X, b j)| + |(a i - b i) * ∏ j ∈ X, b j| := abs_add_le _ _
      _ ≤ X.card * δ * B ^ X.card + δ * B ^ X.card := by linarith
      _ = ((X.card + 1 : ℕ) : ℝ) * δ * B ^ (X.card + 1 - 1) := by
          rw [Nat.add_sub_cancel]
          push_cast
          ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma abs_wX_le {ρ : G → ℝ} {c : ℝ} (hc : ∀ g : G, |ρ g| ≤ c) (X : Finset (Plaquette4D N))
    (U : Link4D N → G) : |wX ρ X U| ≤ c ^ X.card := by
  unfold wX
  rw [Finset.abs_prod]
  calc ∏ Q ∈ X, |ρ (plaquetteHolonomy4D U Q)| ≤ ∏ _Q ∈ X, c :=
        Finset.prod_le_prod₀ (fun Q _ ↦ abs_nonneg _) fun Q _ ↦ hc _
    _ = c ^ X.card := Finset.prod_const c

/-- `|restE - 1| ≤ 2 β K M` when `β K M ≤ 1`, `K` the number of plaquettes. -/
lemma abs_restE_sub_one_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ)
    (U : Link4D N → G) :
    |restE s β n U - 1| ≤ 2 * (β * (Fintype.card (Plaquette4D N) * M)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  unfold restE
  rw [← Real.exp_sum]
  have hsum : |∑ Q ∈ Finset.univ.filter
        (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)),
        β * s (plaquetteHolonomy4D U Q)| ≤ β * (Fintype.card (Plaquette4D N) * M) := by
    calc |∑ Q ∈ Finset.univ.filter
          (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)),
          β * s (plaquetteHolonomy4D U Q)|
        ≤ ∑ Q ∈ Finset.univ.filter
          (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)),
          |β * s (plaquetteHolonomy4D U Q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _Q ∈ Finset.univ.filter
          (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n)), β * M :=
          Finset.sum_le_sum fun Q _ ↦ abs_mul_le_of_bound hM hβ0 _
      _ = ((Finset.univ.filter
          (fun Q : Plaquette4D N ↦ ¬ (Q.2.1.1 = 0 ∧ (Q.1 0).val ∈ Tset n))).card : ℝ) *
            (β * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (Plaquette4D N) : ℝ) * (β * M) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hβ0 hM0)
          exact_mod_cast Finset.card_le_univ _
      _ = β * (Fintype.card (Plaquette4D N) * M) := by ring
  have h := Real.abs_exp_sub_one_le (hsum.trans hβK)
  linarith

lemma abs_restE_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ)
    (U : Link4D N → G) : |restE s β n U| ≤ 3 := by
  have h := abs_restE_sub_one_le hM hβ0 hβK n U
  have h2 : |restE s β n U| ≤ |restE s β n U - 1| + 1 := by
    have := abs_add_le (restE s β n U - 1) 1
    rw [sub_add_cancel, abs_one] at this
    exact this
  linarith

/-- `|IA A X| ≤ M_A · 3 · c^{|X|}`. -/
lemma abs_IA_le {s : G → ℝ} {M : ℝ} (hM : ∀ g : G, |s g| ≤ M) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ g : G, |rho s β g| ≤ c) {A : (Link4D N → G) → ℝ} {MA : ℝ}
    (hMA : ∀ U : Link4D N → G, |A U| ≤ MA) (X : Finset (Plaquette4D N)) :
    |IA s β n A X| ≤ MA * 3 * c ^ X.card := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 1)
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA (fun _ ↦ 1))
  unfold IA
  have h := norm_integral_le_of_norm_le_const (μ := linkHaar4D G N)
    (f := fun U : Link4D N → G ↦ A U * restE s β n U * wX (rho s β) X U)
    (C := MA * 3 * c ^ X.card)
    (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hMA U) (abs_restE_le hM hβ0 hβK n U) (abs_nonneg _) hMA0)
        (abs_wX_le hc X U) (abs_nonneg _) (mul_nonneg hMA0 (by norm_num)))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- `|I0 A X| ≤ M_A · c^{|X|}`. -/
lemma abs_I0_le {s : G → ℝ} {β : ℝ} {c : ℝ} (hc : ∀ g : G, |rho s β g| ≤ c)
    {A : (Link4D N → G) → ℝ} {MA : ℝ} (hMA : ∀ U : Link4D N → G, |A U| ≤ MA)
    (X : Finset (Plaquette4D N)) : |I0 s β A X| ≤ MA * c ^ X.card := by
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA (fun _ ↦ 1))
  unfold I0
  have h := norm_integral_le_of_norm_le_const (μ := linkHaar4D G N)
    (f := fun U : Link4D N → G ↦ A U * wX (rho s β) X U) (C := MA * c ^ X.card)
    (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hMA U) (abs_wX_le hc X U) (abs_nonneg _) hMA0)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- `|IA A X - I0 A X| ≤ M_A · (2 β K M) · c^{|X|}`. -/
lemma abs_IA_sub_I0_le {s : G → ℝ} (hs : IsCentralSym s) {M : ℝ} (hM : ∀ g : G, |s g| ≤ M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβK : β * (Fintype.card (Plaquette4D N) * M) ≤ 1) (n : ℕ) {c : ℝ}
    (hc : ∀ g : G, |rho s β g| ≤ c) {A : (Link4D N → G) → ℝ} (hA : Continuous A) {MA : ℝ}
    (hMA : ∀ U : Link4D N → G, |A U| ≤ MA) (X : Finset (Plaquette4D N)) :
    |IA s β n A X - I0 s β A X| ≤
      MA * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ X.card := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hMA0 : 0 ≤ MA := (abs_nonneg _).trans (hMA (fun _ ↦ 1))
  have hρ := (isCentralSym_rho hs β).cont
  have i1 : Integrable (fun U : Link4D N → G ↦ A U * restE s β n U * wX (rho s β) X U)
      (linkHaar4D G N) := integrable_continuous_linkHaar4D G
    ((hA.mul (continuous_restE hs.cont β n)).mul (continuous_wX hρ X))
  have i2 : Integrable (fun U : Link4D N → G ↦ A U * wX (rho s β) X U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hA.mul (continuous_wX hρ X))
  unfold IA I0
  rw [← integral_sub i1 i2]
  have h := norm_integral_le_of_norm_le_const (μ := linkHaar4D G N)
    (f := fun U : Link4D N → G ↦
      A U * restE s β n U * wX (rho s β) X U - A U * wX (rho s β) X U)
    (C := MA * (2 * (β * (Fintype.card (Plaquette4D N) * M))) * c ^ X.card)
    (Filter.Eventually.of_forall fun U ↦ by
      have e : A U * restE s β n U * wX (rho s β) X U - A U * wX (rho s β) X U =
          A U * (restE s β n U - 1) * wX (rho s β) X U := by ring
      rw [Real.norm_eq_abs, e, abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul (hMA U) (abs_restE_sub_one_le hM hβ0 hβK n U) (abs_nonneg _) hMA0)
        (abs_wX_le hc X U) (abs_nonneg _)
        (mul_nonneg hMA0 (by positivity)))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

end Bounds

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.abs_rho_le
#print axioms Aperanton.OneStep4D.abs_rho_sub_le
#print axioms Aperanton.OneStep4D.wilsonBoltzmann4D_eq_expansion
#print axioms Aperanton.OneStep4D.NO_eq_sum
#print axioms Aperanton.OneStep4D.integral_boltzmann_mul
#print axioms Aperanton.OneStep4D.abs_prod_sub_prod_le
#print axioms Aperanton.OneStep4D.abs_IA_sub_I0_le
