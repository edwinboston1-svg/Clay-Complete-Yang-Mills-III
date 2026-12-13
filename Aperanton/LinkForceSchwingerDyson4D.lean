/-
  LinkForceSchwingerDyson4D: the first bounds from the kernel's Schwinger-Dyson identity (the
  slope page's section 109; seat iii-5e, 2026-11-20).

  For SU(2) with the plaquette function `charPlaq SU2Group su2FundRep` of `(UNB)`, on every box
  with every side at least two, at every link `e₀`, with `stapleSum e₀ U` the sum of the
  plaquette function over the six plaquettes of `e₀` and `linkForce e₀ U` minus the staple sum
  at the configuration whose link `e₀` is multiplied by the quarter turn `su2DiagRot (π / 2)`:

  * SF0 `plaquetteHolonomy4D_linkMul_shape` (every group): the holonomy of a plaquette of `e₀`
    at `linkMul e₀ g U` is `P * g * Q` or `P * g⁻¹ * Q`, with `P * Q` the holonomy at `U`.
  * SF1 `su2_plaq_rotation`, `su2_plaq_sq_add_quarter_sq_le`: the rotation law of one link.
  * SF2 `su2_force_identity`: `β * E[linkForce ^ 2] = E[stapleSum]`, at every real `β`.
  * SF3 `su2_stapleDeficit_ge`: `12 / (24 β + 1) ≤ E[Σ_p (2 - s (U_p))]` over the six
    plaquettes of the link, at every `β ≥ 0`.
  * SF4 `su2_linkForce_sq_le`: `E[linkForce ^ 2] ≤ 12 / β`, at every `β > 0`.
  * SF5 `su2_mean_plaquette_le`: `E[plaqSum] ≤ (2 - 2 / (24 β + 1)) * P`, at every `β ≥ 0`.

  WHAT IT IS NOT.  The circle has the same identity with another constant: no row is a step to
  `(UNB)`.  The slope of the swap defect is a difference of two mean deficits, each of the
  order of the volume over `β`; bounds of this kind on each do not see the cancellation to the
  order one.  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LatticeStressSliceAndWard4D
import Aperanton.PlaquetteLargeFieldRate4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteLargeFieldRate4D

namespace Aperanton.LinkForceSchwingerDyson4D

noncomputable section

/-! ## 1. One link: composition, continuity, and SF0 (every group) -/

/-- Multiplying one link twice is multiplying it by the product. -/
theorem linkMul_linkMul {G : Type*} [Group G] {N : Fin 4 → ℕ} (e₀ : Link4D N) (g h : G)
    (U : Link4D N → G) : linkMul e₀ g (linkMul e₀ h U) = linkMul e₀ (g * h) U := by
  funext e
  by_cases he : e = e₀
  · simp only [linkMul, he, ↓reduceIte, mul_assoc]
  · simp only [linkMul, he, ↓reduceIte]

/-- The multiplication of one link is continuous in the configuration. -/
theorem continuous_linkMul_config {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} (e₀ : Link4D N) (g : G) :
    Continuous (linkMul e₀ g : (Link4D N → G) → Link4D N → G) := by
  refine continuous_pi fun e ↦ ?_
  unfold linkMul
  split_ifs
  · exact continuous_const.mul (continuous_apply e)
  · exact continuous_apply e

/-- The change of the action under the multiplication of one link is continuous. -/
theorem continuous_linkMulDeltaAction_config {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (e₀ : Link4D N) (g : G) :
    Continuous (fun U : Link4D N → G ↦ linkMulDeltaAction s β e₀ g U) := by
  unfold linkMulDeltaAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
  exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
    (continuous_linkMul_config e₀ g))).sub (hs.comp (continuous_plaquetteHolonomy4D G p))

section Shape

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **SF0, THE SHAPE OF ONE LINK IN A PLAQUETTE.**  On a box with every side at least two, the
holonomy of a plaquette of the link `e₀` at the configuration whose link `e₀` is multiplied on
the left by `g` is `P * g * Q` or `P * g⁻¹ * Q`, with `P * Q` the holonomy at `U`. -/
theorem plaquetteHolonomy4D_linkMul_shape (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → G) {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e₀) :
    (∃ P Q : G, P * Q = plaquetteHolonomy4D U p ∧
        ∀ g : G, plaquetteHolonomy4D (linkMul e₀ g U) p = P * g * Q) ∨
      (∃ P Q : G, P * Q = plaquetteHolonomy4D U p ∧
        ∀ g : G, plaquetteHolonomy4D (linkMul e₀ g U) p = P * g⁻¹ * Q) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hμν
  have hxμ : shiftSite4D x μ ≠ x := shiftSite4D_ne_self x μ (by have := hN μ; omega)
  have hxν : shiftSite4D x ν ≠ x := shiftSite4D_ne_self x ν (by have := hN ν; omega)
  unfold linkStaplePlaquettes at hp
  have hp' : ((x, μ) : Link4D N) = e₀ ∨ ((shiftSite4D x μ, ν) : Link4D N) = e₀ ∨
      ((shiftSite4D x ν, μ) : Link4D N) = e₀ ∨ ((x, ν) : Link4D N) = e₀ :=
    (Finset.mem_filter.mp hp).2
  rcases hp' with h | h | h | h
  · subst h
    refine Or.inl ⟨1, plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩), one_mul _, fun g ↦ ?_⟩
    rw [one_mul]
    exact plaquetteHolonomy4D_linkMul U g x μ ν hμν hxν
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    have h4 : ((x, ν) : Link4D N) ≠ (shiftSite4D x μ, ν) :=
      fun h ↦ hxμ (Prod.ext_iff.mp h).1.symm
    refine Or.inl ⟨U (x, μ),
      U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹, ?_, fun g ↦ ?_⟩
    · simp only [plaquetteHolonomy4D]
      group
    · simp only [plaquetteHolonomy4D, linkMul, h1, h3, h4, ↓reduceIte]
      group
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hxν (Prod.ext_iff.mp h).1.symm
    have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    have h4 : ((x, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2.symm
    refine Or.inr ⟨U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹,
      (U (x, ν))⁻¹, rfl, fun g ↦ ?_⟩
    simp only [plaquetteHolonomy4D, linkMul, h1, h2, h4, ↓reduceIte]
    group
  · subst h
    have h1 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
    have h2 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, ν) :=
      fun h ↦ hxμ (Prod.ext_iff.mp h).1
    have h3 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, ν) :=
      fun h ↦ hne (Prod.ext_iff.mp h).2
    refine Or.inr ⟨plaquetteHolonomy4D U (x, ⟨(μ, ν), hμν⟩), 1, mul_one _, fun g ↦ ?_⟩
    simp only [plaquetteHolonomy4D, linkMul, h1, h2, h3, ↓reduceIte]
    group

end Shape

/-! ## 2. The plaquette function of SU(2) under a rotation of the diagonal subgroup -/

/-- The plaquette function of SU(2) is at most `2` in absolute value. -/
theorem su2_abs_charPlaq_le_two (g : SU2Group) : |charPlaq SU2Group su2FundRep g| ≤ 2 := by
  rw [su2_charPlaq_eq_two_cos, abs_le]
  constructor
  · linarith [Real.neg_one_le_cos (su2Angle g)]
  · linarith [Real.cos_le_one (su2Angle g)]

/-- The plaquette function of SU(2) is a class function: `s (a b) = s (b a)`. -/
theorem su2_charPlaq_comm (a b : SU2Group) :
    charPlaq SU2Group su2FundRep (a * b) = charPlaq SU2Group su2FundRep (b * a) := by
  have h := charPlaq_conj SU2Group su2FundRep a (b * a)
  have he : a * (b * a) * a⁻¹ = a * b := by group
  rw [he] at h
  exact h

/-- The plaquette function of SU(2) is cyclic: `s (P g Q) = s (g (Q P))`. -/
theorem su2_charPlaq_cyclic (P g Q : SU2Group) :
    charPlaq SU2Group su2FundRep (P * g * Q) = charPlaq SU2Group su2FundRep (g * (Q * P)) := by
  have h := su2_charPlaq_comm P (g * Q)
  have he1 : P * (g * Q) = P * g * Q := by group
  have he2 : g * Q * P = g * (Q * P) := by group
  rw [he1, he2] at h
  exact h

/-- The first entry of a rotation of the diagonal subgroup times `W`. -/
theorem su2DiagRot_mul_entry (θ : ℝ) (W : SU2Group) :
    (su2DiagRot θ * W).1.1 0 0 = (⟨Real.cos θ, Real.sin θ⟩ : ℂ) * W.1.1 0 0 := by
  have h00 : (su2DiagRot θ).1.1 0 0 = (⟨Real.cos θ, Real.sin θ⟩ : ℂ) := by
    rfl
  have h01 : (su2DiagRot θ).1.1 0 1 = 0 := by
    rfl
  rw [su2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, zero_mul, add_zero]

/-- The real part of the first entry of a rotation of the diagonal subgroup times `W`. -/
theorem su2DiagRot_mul_entry_re (θ : ℝ) (W : SU2Group) :
    ((su2DiagRot θ * W).1.1 0 0).re =
      Real.cos θ * (W.1.1 0 0).re - Real.sin θ * (W.1.1 0 0).im := by
  have h := congrArg Complex.re (su2DiagRot_mul_entry θ W)
  rw [Complex.mul_re] at h
  exact h

/-- The plaquette function at a left rotation: `s (D θ W) = cos θ s (W) - 2 sin θ Im W₀₀`. -/
theorem su2_charPlaq_diagRot_mul (θ : ℝ) (W : SU2Group) :
    charPlaq SU2Group su2FundRep (su2DiagRot θ * W) =
      Real.cos θ * charPlaq SU2Group su2FundRep W - 2 * Real.sin θ * (W.1.1 0 0).im := by
  rw [Aperanton.SU2HotWitness.charPlaq_eq (su2DiagRot θ * W),
    Aperanton.SU2HotWitness.charPlaq_eq W, su2DiagRot_mul_entry_re]
  ring

/-- The plaquette function at the inverse rotation. -/
theorem su2_charPlaq_diagRot_inv_mul (θ : ℝ) (W : SU2Group) :
    charPlaq SU2Group su2FundRep ((su2DiagRot θ)⁻¹ * W) =
      Real.cos θ * charPlaq SU2Group su2FundRep W + 2 * Real.sin θ * (W.1.1 0 0).im := by
  rw [su2DiagRot_inv, su2_charPlaq_diagRot_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- The rotation law of a word `P g Q`. -/
theorem su2_charPlaq_rot (P Q : SU2Group) (θ : ℝ) :
    charPlaq SU2Group su2FundRep (P * su2DiagRot θ * Q) =
      Real.cos θ * charPlaq SU2Group su2FundRep (P * Q) +
        Real.sin θ * charPlaq SU2Group su2FundRep (P * su2DiagRot (Real.pi / 2) * Q) := by
  rw [su2_charPlaq_cyclic P (su2DiagRot θ) Q, su2_charPlaq_cyclic P (su2DiagRot (Real.pi / 2)) Q,
    su2_charPlaq_diagRot_mul θ (Q * P), su2_charPlaq_diagRot_mul (Real.pi / 2) (Q * P),
    Real.cos_pi_div_two, Real.sin_pi_div_two, su2_charPlaq_comm P Q]
  ring

/-- The rotation law of a word `P g⁻¹ Q`. -/
theorem su2_charPlaq_rot_inv (P Q : SU2Group) (θ : ℝ) :
    charPlaq SU2Group su2FundRep (P * (su2DiagRot θ)⁻¹ * Q) =
      Real.cos θ * charPlaq SU2Group su2FundRep (P * Q) +
        Real.sin θ * charPlaq SU2Group su2FundRep (P * (su2DiagRot (Real.pi / 2))⁻¹ * Q) := by
  rw [su2_charPlaq_cyclic P (su2DiagRot θ)⁻¹ Q,
    su2_charPlaq_cyclic P (su2DiagRot (Real.pi / 2))⁻¹ Q,
    su2_charPlaq_diagRot_inv_mul θ (Q * P), su2_charPlaq_diagRot_inv_mul (Real.pi / 2) (Q * P),
    Real.cos_pi_div_two, Real.sin_pi_div_two, su2_charPlaq_comm P Q]
  ring

/-- The first entry of an element of SU(2) has squared modulus at most `1`. -/
theorem su2_entry_normSq_le_one (W : SU2Group) :
    (W.1.1 0 0).re * (W.1.1 0 0).re + (W.1.1 0 0).im * (W.1.1 0 0).im ≤ 1 := by
  have hck : Complex.normSq (W.1.1 0 0) + Complex.normSq (W.1.1 1 0) = 1 :=
    (su2_cayley_klein W).2.2
  have h0 := Complex.normSq_nonneg (W.1.1 1 0)
  rw [Complex.normSq_apply (W.1.1 0 0)] at hck
  linarith

/-- The squares of the plaquette function at a word and at its quarter turn sum to at most
`4`. -/
theorem su2_charPlaq_sq_add_quarter_sq_le (P Q : SU2Group) :
    charPlaq SU2Group su2FundRep (P * Q) ^ 2 +
      charPlaq SU2Group su2FundRep (P * su2DiagRot (Real.pi / 2) * Q) ^ 2 ≤ 4 := by
  have hn := su2_entry_normSq_le_one (Q * P)
  rw [su2_charPlaq_cyclic P (su2DiagRot (Real.pi / 2)) Q,
    su2_charPlaq_diagRot_mul (Real.pi / 2) (Q * P), Real.cos_pi_div_two, Real.sin_pi_div_two,
    su2_charPlaq_comm P Q, Aperanton.SU2HotWitness.charPlaq_eq (Q * P)]
  nlinarith

/-- The same for the inverse quarter turn. -/
theorem su2_charPlaq_sq_add_quarter_inv_sq_le (P Q : SU2Group) :
    charPlaq SU2Group su2FundRep (P * Q) ^ 2 +
      charPlaq SU2Group su2FundRep (P * (su2DiagRot (Real.pi / 2))⁻¹ * Q) ^ 2 ≤ 4 := by
  have hn := su2_entry_normSq_le_one (Q * P)
  rw [su2_charPlaq_cyclic P (su2DiagRot (Real.pi / 2))⁻¹ Q,
    su2_charPlaq_diagRot_inv_mul (Real.pi / 2) (Q * P), Real.cos_pi_div_two,
    Real.sin_pi_div_two, su2_charPlaq_comm P Q, Aperanton.SU2HotWitness.charPlaq_eq (Q * P)]
  nlinarith

/-- A combination `cos t a - sin t b` is at most `|a| + |b|` in absolute value. -/
theorem abs_trig_comb_le (t a b : ℝ) : |Real.cos t * a + -Real.sin t * b| ≤ |a| + |b| := by
  have h1 : |Real.cos t * a| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg a) (Real.abs_cos_le_one t)
  have h2 : |Real.sin t * b| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg b) (Real.abs_sin_le_one t)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## 3. SF1: the rotation law of one link, and the staple sum and the force -/

section Force

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **SF1, THE ROTATION LAW.**  For a plaquette `p` of the link `e₀`: the plaquette function at
the link rotated by `su2DiagRot θ` is `cos θ` times its value plus `sin θ` times its value at
the quarter turn. -/
theorem su2_plaq_rotation (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e₀)
    (θ : ℝ) :
    charPlaq SU2Group su2FundRep (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot θ) U) p) =
      Real.cos θ * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) +
        Real.sin θ * charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) := by
  rcases plaquetteHolonomy4D_linkMul_shape hN e₀ U hp with ⟨P, Q, hPQ, hg⟩ | ⟨P, Q, hPQ, hg⟩
  · rw [hg (su2DiagRot θ), hg (su2DiagRot (Real.pi / 2)), ← hPQ]
    exact su2_charPlaq_rot P Q θ
  · rw [hg (su2DiagRot θ), hg (su2DiagRot (Real.pi / 2)), ← hPQ]
    exact su2_charPlaq_rot_inv P Q θ

/-- **SF1, second half.**  The squares of the plaquette function at `U` and at the quarter turn
of the link sum to at most `4`. -/
theorem su2_plaq_sq_add_quarter_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e₀) :
    charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) ^ 2 +
      charPlaq SU2Group su2FundRep
        (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) ^ 2 ≤ 4 := by
  rcases plaquetteHolonomy4D_linkMul_shape hN e₀ U hp with ⟨P, Q, hPQ, hg⟩ | ⟨P, Q, hPQ, hg⟩
  · rw [hg (su2DiagRot (Real.pi / 2)), ← hPQ]
    exact su2_charPlaq_sq_add_quarter_sq_le P Q
  · rw [hg (su2DiagRot (Real.pi / 2)), ← hPQ]
    exact su2_charPlaq_sq_add_quarter_inv_sq_le P Q

/-- The sum of the plaquette function over the six plaquettes of the link `e₀`. -/
def stapleSum (e₀ : Link4D N) (U : Link4D N → SU2Group) : ℝ :=
  ∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)

/-- The force on the link `e₀` along the diagonal direction: minus the staple sum at the
quarter turn of the link. -/
def linkForce (e₀ : Link4D N) (U : Link4D N → SU2Group) : ℝ :=
  -stapleSum e₀ (linkMul e₀ (su2DiagRot (Real.pi / 2)) U)

/-- The staple sum is continuous. -/
theorem continuous_stapleSum (e₀ : Link4D N) :
    Continuous (stapleSum e₀ : (Link4D N → SU2Group) → ℝ) := by
  have h : Continuous (fun U : Link4D N → SU2Group ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
      charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) :=
    continuous_finsetSum _ fun p _ ↦
      (continuous_charPlaq SU2Group su2FundRep).comp (continuous_plaquetteHolonomy4D SU2Group p)
  exact h

/-- The force is continuous. -/
theorem continuous_linkForce (e₀ : Link4D N) :
    Continuous (linkForce e₀ : (Link4D N → SU2Group) → ℝ) := by
  have h : Continuous (fun U : Link4D N → SU2Group ↦
      -stapleSum e₀ (linkMul e₀ (su2DiagRot (Real.pi / 2)) U)) :=
    ((continuous_stapleSum e₀).comp (continuous_linkMul_config e₀ _)).neg
  exact h

/-- The staple sum of a rotated link. -/
theorem stapleSum_rot (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (U : Link4D N → SU2Group)
    (θ : ℝ) :
    stapleSum e₀ (linkMul e₀ (su2DiagRot θ) U) =
      Real.cos θ * stapleSum e₀ U - Real.sin θ * linkForce e₀ U := by
  unfold linkForce stapleSum
  rw [Finset.sum_congr rfl (fun p hp ↦ su2_plaq_rotation hN e₀ U hp θ), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The force of a rotated link. -/
theorem linkForce_rot (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (U : Link4D N → SU2Group)
    (θ : ℝ) :
    linkForce e₀ (linkMul e₀ (su2DiagRot θ) U) =
      Real.sin θ * stapleSum e₀ U + Real.cos θ * linkForce e₀ U := by
  have h := stapleSum_rot hN e₀ U (Real.pi / 2 + θ)
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  have hc : linkMul e₀ (su2DiagRot (Real.pi / 2)) (linkMul e₀ (su2DiagRot θ) U) =
      linkMul e₀ (su2DiagRot (Real.pi / 2 + θ)) U := by
    rw [linkMul_linkMul, su2DiagRot_mul]
  have hlink : linkForce e₀ (linkMul e₀ (su2DiagRot θ) U) =
      -stapleSum e₀ (linkMul e₀ (su2DiagRot (Real.pi / 2 + θ)) U) := by
    rw [← hc]
    rfl
  rw [hlink, h]
  ring

/-- The staple sum is at most `12` in absolute value. -/
theorem abs_stapleSum_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) : |stapleSum e₀ U| ≤ 12 := by
  unfold stapleSum
  calc |∑ p ∈ linkStaplePlaquettes N e₀,
        charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)|
      ≤ ∑ p ∈ linkStaplePlaquettes N e₀,
        |charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ linkStaplePlaquettes N e₀, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ su2_abs_charPlaq_le_two _
    _ = 12 := by
        rw [Finset.sum_const, card_linkStaplePlaquettes hN e₀, nsmul_eq_mul]
        norm_num

/-- The force is at most `12` in absolute value. -/
theorem abs_linkForce_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) : |linkForce e₀ U| ≤ 12 := by
  unfold linkForce
  rw [abs_neg]
  exact abs_stapleSum_le hN e₀ _

/-- The sum of the six deficits is `12` minus the staple sum. -/
theorem stapleDeficit_eq (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) :
    ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) =
      12 - stapleSum e₀ U := by
  unfold stapleSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_linkStaplePlaquettes hN e₀, nsmul_eq_mul]
  norm_num

/-- The square of the force is at most `24` times the sum of the six deficits. -/
theorem linkForce_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (U : Link4D N → SU2Group) :
    linkForce e₀ U ^ 2 ≤ 24 * ∑ p ∈ linkStaplePlaquettes N e₀,
      (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := linkStaplePlaquettes N e₀)
    (f := fun p ↦ charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p))
  rw [card_linkStaplePlaquettes hN e₀] at hcs
  have hcs' : (∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p)) ^ 2 ≤
        6 * ∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) ^ 2 := by
    exact_mod_cast hcs
  have hterm : ∀ p ∈ linkStaplePlaquettes N e₀,
      charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) ^ 2 ≤
        4 * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
    intro p hp
    have h1 := su2_plaq_sq_add_quarter_sq_le hN e₀ U hp
    nlinarith [sq_nonneg (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p) - 2)]
  have hsum : ∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) ^ 2 ≤
        4 * ∑ p ∈ linkStaplePlaquettes N e₀,
          (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hJ : linkForce e₀ U ^ 2 = (∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p)) ^ 2 := by
    unfold linkForce stapleSum
    rw [neg_sq]
  rw [hJ]
  linarith

/-! ## 4. SF2: the force identity -/

/-- **SF2, THE FORCE IDENTITY.**  For SU(2) with its plaquette function, on every box with
every side at least two, at every link and every real `β`:
`β * E[linkForce ^ 2] = E[stapleSum]`. -/
theorem su2_force_identity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ) :
    β * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ linkForce e₀ U ^ 2) =
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e₀) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hFd : ∀ (U : Link4D N → SU2Group) (t : ℝ), t ∈ Metric.ball (0 : ℝ) 1 →
      ∃ dFt : ℝ, HasDerivAt (fun τ ↦ linkForce e₀ (linkMul e₀ (su2DiagRot τ) U)) dFt t ∧
        |dFt| ≤ 24 ∧ (t = 0 → dFt = stapleSum e₀ U) := by
    intro U t _
    refine ⟨Real.cos t * stapleSum e₀ U + -Real.sin t * linkForce e₀ U, ?_, ?_, ?_⟩
    · have hd : HasDerivAt
          (fun τ : ℝ ↦ Real.sin τ * stapleSum e₀ U + Real.cos τ * linkForce e₀ U)
          (Real.cos t * stapleSum e₀ U + -Real.sin t * linkForce e₀ U) t :=
        ((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _)
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ linkForce_rot hN e₀ U τ)
    · have h := abs_trig_comb_le t (stapleSum e₀ U) (linkForce e₀ U)
      have h1 := abs_stapleSum_le hN e₀ U
      have h2 := abs_linkForce_le hN e₀ U
      linarith
    · intro h0
      rw [h0, Real.cos_zero, Real.sin_zero]
      ring
  have hsd : ∀ (U : Link4D N → SU2Group) (p : Plaquette4D N),
      p ∈ linkStaplePlaquettes N e₀ → ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ∃ dst : ℝ, HasDerivAt (fun τ ↦ charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot τ) U) p)) dst t ∧
        |dst| ≤ 4 ∧ (t = 0 → dst = charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p)) := by
    intro U p hp t _
    refine ⟨Real.cos t * charPlaq SU2Group su2FundRep
        (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) +
      -Real.sin t * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p), ?_, ?_, ?_⟩
    · have hd : HasDerivAt
          (fun τ : ℝ ↦ Real.sin τ * charPlaq SU2Group su2FundRep
              (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) +
            Real.cos τ * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))
          (Real.cos t * charPlaq SU2Group su2FundRep
              (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) +
            -Real.sin t * charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) t :=
        ((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _)
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
        (su2_plaq_rotation hN e₀ U hp τ).trans (add_comm _ _))
    · have h := abs_trig_comb_le t
        (charPlaq SU2Group su2FundRep
          (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p))
        (charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))
      have h1 := su2_abs_charPlaq_le_two
        (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p)
      have h2 := su2_abs_charPlaq_le_two (plaquetteHolonomy4D U p)
      linarith
    · intro h0
      rw [h0, Real.cos_zero, Real.sin_zero]
      ring
  have hSD := ymExpect4D_linkMul_schwingerDyson_infinitesimal SU2Group (N := N) hs β e₀
    su2DiagRot su2DiagRot_zero (continuous_linkForce e₀) (continuous_stapleSum e₀)
    (fun p U ↦ charPlaq SU2Group su2FundRep
      (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p))
    (fun p _ ↦ hs.comp ((continuous_plaquetteHolonomy4D SU2Group p).comp
      (continuous_linkMul_config e₀ _)))
    one_pos hFd hsd
    (fun t ↦ (continuous_wilsonBoltzmann4D SU2Group hs β).mul
      (((continuous_linkForce e₀).comp (continuous_linkMul_config e₀ (su2DiagRot t))).mul
        (Real.continuous_exp.comp
          (continuous_linkMulDeltaAction_config hs β e₀ (su2DiagRot t)))))
  have hfun : (fun U : Link4D N → SU2Group ↦ stapleSum e₀ U + linkForce e₀ U *
      (β * ∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
        (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p))) =
      fun U ↦ stapleSum e₀ U - β * linkForce e₀ U ^ 2 := by
    funext U
    have hq : ∑ p ∈ linkStaplePlaquettes N e₀, charPlaq SU2Group su2FundRep
        (plaquetteHolonomy4D (linkMul e₀ (su2DiagRot (Real.pi / 2)) U) p) =
          -linkForce e₀ U := by
      unfold linkForce stapleSum
      rw [neg_neg]
    rw [hq]
    ring
  have hSD' : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ stapleSum e₀ U - β * linkForce e₀ U ^ 2) = 0 := by
    rw [← hfun]
    exact hSD
  have h1 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ stapleSum e₀ U - β * linkForce e₀ U ^ 2) =
        ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e₀) -
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
            (fun U ↦ β * linkForce e₀ U ^ 2) :=
    ymExpect4D_sub SU2Group hs β N (continuous_stapleSum e₀)
      (continuous_const.mul ((continuous_linkForce e₀).pow 2))
  have h2 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ β * linkForce e₀ U ^ 2) =
        β * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ linkForce e₀ U ^ 2) :=
    ymExpect4D_const_mul SU2Group (charPlaq SU2Group su2FundRep) β N β
      (fun U ↦ linkForce e₀ U ^ 2)
  rw [h1, h2] at hSD'
  linarith

/-! ## 5. SF3 and SF4: equipartition from below, and the size of the force -/

/-- From the force identity to equipartition: on a box with every side at least two, at
`β ≥ 0`, the identity `β * E[linkForce ^ 2] = E[stapleSum]` gives
`12 / (24 β + 1) ≤ E[Σ_p (2 - s (U_p))]` over the six plaquettes of the link. -/
theorem stapleDeficit_ge_of_forceIdentity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    {β : ℝ} (hβ : 0 ≤ β)
    (hid : β * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ linkForce e₀ U ^ 2) =
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e₀)) :
    12 / (24 * β + 1) ≤ ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hDfun : (fun U : Link4D N → SU2Group ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
      (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) =
        fun U ↦ 12 - stapleSum e₀ U := funext fun U ↦ stapleDeficit_eq hN e₀ U
  have hDcont : Continuous (fun U : Link4D N → SU2Group ↦ 12 - stapleSum e₀ U) :=
    continuous_const.sub (continuous_stapleSum e₀)
  have hED : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ 12 - stapleSum e₀ U) =
        12 - ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e₀) := by
    have h := ymExpect4D_sub SU2Group hs β N (F := fun _ ↦ (12 : ℝ)) (F' := stapleSum e₀)
      continuous_const (continuous_stapleSum e₀)
    rw [ymExpect4D_const SU2Group hs β N 12] at h
    exact h
  have hJ : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ linkForce e₀ U ^ 2) ≤
        24 * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (fun U ↦ 12 - stapleSum e₀ U) := by
    have hmono := ymExpect4D_mono SU2Group hs β N
      (F := fun U ↦ linkForce e₀ U ^ 2) (F' := fun U ↦ 24 * (12 - stapleSum e₀ U))
      ((continuous_linkForce e₀).pow 2) (continuous_const.mul hDcont)
      (fun U ↦ by
        have h := linkForce_sq_le hN e₀ U
        rw [stapleDeficit_eq hN e₀ U] at h
        exact h)
    rw [ymExpect4D_const_mul SU2Group (charPlaq SU2Group su2FundRep) β N 24
      (fun U ↦ 12 - stapleSum e₀ U)] at hmono
    exact hmono
  rw [hDfun, hED]
  rw [hED] at hJ
  have hpos : (0 : ℝ) < 24 * β + 1 := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hJ hβ]

/-- **SF3, EQUIPARTITION FROM BELOW.**  For SU(2) with its plaquette function, on every box
with every side at least two, at every link and every `β ≥ 0`: the mean of the sum of the six
deficits of the link is at least `12 / (24 β + 1)`. -/
theorem su2_stapleDeficit_ge (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {β : ℝ}
    (hβ : 0 ≤ β) :
    12 / (24 * β + 1) ≤ ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
  stapleDeficit_ge_of_forceIdentity hN e₀ hβ (su2_force_identity hN e₀ β)

/-- **SF4, THE FORCE IS OF THE ORDER `β ^ (-1/2)`.**  At every `β > 0` and every link:
`E[linkForce ^ 2] ≤ 12 / β`. -/
theorem su2_linkForce_sq_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) {β : ℝ}
    (hβ : 0 < β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦ linkForce e₀ U ^ 2) ≤
      12 / β := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hid := su2_force_identity hN e₀ β
  have hS : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e₀) ≤ 12 := by
    have h := ymExpect4D_mono SU2Group hs β N (F := stapleSum e₀) (F' := fun _ ↦ (12 : ℝ))
      (continuous_stapleSum e₀) continuous_const
      (fun U ↦ (le_abs_self _).trans (abs_stapleSum_le hN e₀ U))
    rw [ymExpect4D_const SU2Group hs β N 12] at h
    exact h
  rw [le_div_iff₀ hβ]
  nlinarith

end Force

/-! ## 6. SF5: every plaquette has four links, and the mean plaquette from above -/

/-- The four links of a plaquette. -/
def plaqBoundary {N : Fin 4 → ℕ} (p : Plaquette4D N) : Finset (Link4D N) :=
  {(p.1, p.2.1.1), (shiftSite4D p.1 p.2.1.1, p.2.1.2), (shiftSite4D p.1 p.2.1.2, p.2.1.1),
    (p.1, p.2.1.2)}

/-- On a box with every side at least two a plaquette has four distinct links: a constant
summed over them is four times the constant. -/
theorem sum_plaqBoundary {N : Fin 4 → ℕ} (hN : ∀ μ : Fin 4, 2 ≤ N μ) (p : Plaquette4D N)
    (c : ℝ) : ∑ _e ∈ plaqBoundary p, c = 4 * c := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne : μ ≠ ν := ne_of_lt hμν
  have hxμ : shiftSite4D x μ ≠ x := shiftSite4D_ne_self x μ (by have := hN μ; omega)
  have hxν : shiftSite4D x ν ≠ x := shiftSite4D_ne_self x ν (by have := hN ν; omega)
  have h12 : ((x, μ) : Link4D N) ≠ (shiftSite4D x μ, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have h13 : ((x, μ) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
    fun h ↦ hxν (Prod.ext_iff.mp h).1.symm
  have h14 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have h23 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (shiftSite4D x ν, μ) :=
    fun h ↦ hne (Prod.ext_iff.mp h).2.symm
  have h24 : ((shiftSite4D x μ, ν) : Link4D N) ≠ (x, ν) := fun h ↦ hxμ (Prod.ext_iff.mp h).1
  have h34 : ((shiftSite4D x ν, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne (Prod.ext_iff.mp h).2
  have hn3 : ((shiftSite4D x ν, μ) : Link4D N) ∉ ({(x, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_singleton]
    exact h34
  have hn2 : ((shiftSite4D x μ, ν) : Link4D N) ∉
      ({(shiftSite4D x ν, μ), (x, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨h23, h24⟩
  have hn1 : ((x, μ) : Link4D N) ∉
      ({(shiftSite4D x μ, ν), (shiftSite4D x ν, μ), (x, ν)} : Finset (Link4D N)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨h12, not_or.mpr ⟨h13, h14⟩⟩
  have hB : plaqBoundary (N := N) (x, ⟨(μ, ν), hμν⟩) =
      ({(x, μ), (shiftSite4D x μ, ν), (shiftSite4D x ν, μ), (x, ν)} : Finset (Link4D N)) :=
    rfl
  rw [hB, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
    Finset.sum_singleton]
  ring

section MeanPlaquette

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- A plaquette is a plaquette of the link `e₀` exactly when `e₀` is one of its four links. -/
theorem mem_linkStaplePlaquettes_iff (e₀ : Link4D N) (p : Plaquette4D N) :
    p ∈ linkStaplePlaquettes N e₀ ↔ e₀ ∈ plaqBoundary p := by
  unfold linkStaplePlaquettes plaqBoundary
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  · rintro (h | h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))

/-- Summing over the links the sum over the plaquettes of each link counts every plaquette four
times. -/
theorem sum_staple_eq_four_mul (hN : ∀ μ : Fin 4, 2 ≤ N μ) (f : Plaquette4D N → ℝ) :
    ∑ e₀ : Link4D N, ∑ p ∈ linkStaplePlaquettes N e₀, f p = 4 * ∑ p : Plaquette4D N, f p := by
  have hswap : ∑ e₀ : Link4D N, ∑ p ∈ linkStaplePlaquettes N e₀, f p =
      ∑ p : Plaquette4D N, ∑ _e ∈ plaqBoundary p, f p :=
    Finset.sum_comm' fun e₀ p ↦
      ⟨fun h ↦ ⟨(mem_linkStaplePlaquettes_iff e₀ p).mp h.2, Finset.mem_univ _⟩,
        fun h ↦ ⟨Finset.mem_univ _, (mem_linkStaplePlaquettes_iff e₀ p).mpr h.1⟩⟩
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ sum_plaqBoundary hN p (f p)

/-- **SF5, THE MEAN PLAQUETTE FROM ABOVE.**  For SU(2) with its plaquette function, on every
box with every side at least two and at every `β ≥ 0`: the mean action is at most
`(2 - 2 / (24 β + 1))` times the number of plaquettes. -/
theorem su2_mean_plaquette_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) {β : ℝ} (hβ : 0 ≤ β) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (plaqSum (charPlaq SU2Group su2FundRep)) ≤
      (2 - 2 / (24 * β + 1)) * (Fintype.card (Plaquette4D N) : ℝ) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hsum : (Fintype.card (Link4D N) : ℝ) * (12 / (24 * β + 1)) ≤
      ∑ e₀ : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
          (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Link4D N)))
      (fun e₀ _ ↦ su2_stapleDeficit_ge hN e₀ hβ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hsumE : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ ∑ e₀ : Link4D N, ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) =
      ∑ e₀ : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
          (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (e₀ : Link4D N) (U : Link4D N → SU2Group) ↦ ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))
      (fun e₀ _ ↦ continuous_finsetSum _ fun p _ ↦
        continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D SU2Group p)))
  have hpt : (fun U : Link4D N → SU2Group ↦ ∑ e₀ : Link4D N,
      ∑ p ∈ linkStaplePlaquettes N e₀,
        (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))) =
      fun U ↦ 8 * (Fintype.card (Plaquette4D N) : ℝ) -
        4 * plaqSum (charPlaq SU2Group su2FundRep) U := by
    funext U
    rw [sum_staple_eq_four_mul hN
      (fun p ↦ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold plaqSum
    ring
  have hE : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ 8 * (Fintype.card (Plaquette4D N) : ℝ) -
        4 * plaqSum (charPlaq SU2Group su2FundRep) U) =
      8 * (Fintype.card (Plaquette4D N) : ℝ) -
        4 * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
          (plaqSum (charPlaq SU2Group su2FundRep)) := by
    have h := ymExpect4D_sub SU2Group hs β N
      (F := fun _ ↦ 8 * (Fintype.card (Plaquette4D N) : ℝ))
      (F' := fun U ↦ 4 * plaqSum (charPlaq SU2Group su2FundRep) U)
      continuous_const (continuous_const.mul (continuous_plaqSum hs))
    rw [ymExpect4D_const SU2Group hs β N (8 * (Fintype.card (Plaquette4D N) : ℝ)),
      ymExpect4D_const_mul SU2Group (charPlaq SU2Group su2FundRep) β N 4
        (plaqSum (charPlaq SU2Group su2FundRep))] at h
    exact h
  rw [← hsumE, hpt, hE] at hsum
  have hL : (Fintype.card (Link4D N) : ℝ) = 4 * ((∏ μ : Fin 4, N μ : ℕ) : ℝ) := by
    rw [card_link4D N, Nat.cast_mul, Nat.cast_ofNat]
  have hP : (Fintype.card (Plaquette4D N) : ℝ) = 6 * ((∏ μ : Fin 4, N μ : ℕ) : ℝ) := by
    rw [card_plaquette4D N, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / (24 * β + 1) := ⟨_, rfl⟩
  have h12 : (12 : ℝ) / (24 * β + 1) = 12 * c := by rw [hc]; ring
  have h2 : (2 : ℝ) / (24 * β + 1) = 2 * c := by rw [hc]; ring
  rw [h12, hL, hP] at hsum
  rw [h2, hP]
  nlinarith

end MeanPlaquette

end

end Aperanton.LinkForceSchwingerDyson4D

#print axioms Aperanton.LinkForceSchwingerDyson4D.plaquetteHolonomy4D_linkMul_shape
#print axioms Aperanton.LinkForceSchwingerDyson4D.su2_plaq_rotation
#print axioms Aperanton.LinkForceSchwingerDyson4D.su2_force_identity
#print axioms Aperanton.LinkForceSchwingerDyson4D.su2_stapleDeficit_ge
#print axioms Aperanton.LinkForceSchwingerDyson4D.su2_linkForce_sq_le
#print axioms Aperanton.LinkForceSchwingerDyson4D.su2_mean_plaquette_le
