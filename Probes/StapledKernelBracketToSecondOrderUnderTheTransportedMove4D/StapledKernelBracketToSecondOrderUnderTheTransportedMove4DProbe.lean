import Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

/- PROBE. Known answers of the kernel's bracket to the second order.
   (1) The chord at the centre: the instance at `ε = 1`, `x = 0` is taken.
   (2) The chord at the end point `x = ε` (where it is attained): the instance is taken.
   (3) Two weighted integrals with zero exponents on SU(2): the instance is taken (the bound
       is attained, `ε₁ = ε₂ = 0`).
   (4) In a commutative group every commutator is the unit: the sum of the two changes of the
       action is zero.
   (5) In a commutative group the kernel's bracket is at most zero (root 1004: the kernel is
       unchanged there). -/

example : Real.exp 0 ≤ Real.cosh 1 + Real.sinh 1 / 1 * 0 :=
  exp_le_cosh_add_sinh_div_mul zero_le_one (by simp)

example {ε : ℝ} (hε : 0 < ε) : Real.exp ε ≤ Real.cosh ε + Real.sinh ε / ε * ε :=
  exp_le_cosh_add_sinh_div_mul hε.le (abs_of_pos hε).le

example :=
  integral_mul_exp_pair_le SU2Group (w := fun _ ↦ (1 : ℝ)) (dp := fun _ ↦ (0 : ℝ))
    (dm := fun _ ↦ (0 : ℝ)) continuous_const (fun _ ↦ one_pos) continuous_const
    continuous_const (ε₁ := 0) (ε₂ := 0) (le_refl (0 : ℝ)) (fun _ ↦ by simp)
    (fun _ ↦ by simp)

theorem probe_comm_act {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v : G) :
    stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) = stapledLinkAct s a U ℓ v := by
  have hc : ∀ w g : G, w * g * w⁻¹ * g⁻¹ = 1 := fun w g ↦ by
    rw [mul_comm w g, mul_inv_cancel_right, mul_inv_cancel]
  rw [stapledLinkAct_transMove hNf (fun x y ↦ congrArg s (mul_comm x y)) a σ₀ W U ℓ v,
    stapledLinkAct_def]
  simp only [hc, mul_one]

example {G : Type*} [CommGroup G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) :
    |(stapledLinkAct s a (transMove hNf σ₀ W U) ℓ (v * W ℓ) - stapledLinkAct s a U ℓ v) +
      (stapledLinkAct s a (transMove hNf σ₀ W⁻¹ U) ℓ (v * (W ℓ)⁻¹) -
        stapledLinkAct s a U ℓ v)| ≤
      (a / 192) * ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (0 : ℝ) :=
  stapledLinkAct_transMove_pair_abs_le hNf (fun x y ↦ congrArg s (mul_comm x y)) ha
    (d₂ := fun _ _ ↦ (0 : ℝ))
    (fun h w g ↦ by
      have e3 : s h + s h - 2 * s h = 0 := by ring
      simp [e3])
    σ₀ W U ℓ v

example {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (σ₀ : Equiv.Perm (Fin 4)) (W V : Link4D Nc → G) (U : Link4D Nf → G) :
    2 * Real.log (stapledBlockKer G s a U V) -
        Real.log (stapledBlockKer G s a (transMove hNf σ₀ W U) (V * W)) -
        Real.log (stapledBlockKer G s a (transMove hNf σ₀ W⁻¹ U) (V * W⁻¹)) ≤
      ∑ _ℓ : Link4D Nc, (2 * (0 : ℝ) + (0 : ℝ) ^ 2) :=
  stapledBlockKer_bracket_le G hNf hs a σ₀ W U V (ε₁ := fun _ ↦ (0 : ℝ))
    (ε₂ := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_refl _)
    (fun ℓ v ↦ by simp [probe_comm_act hNf s a σ₀ W U ℓ v])
    (fun ℓ v ↦ by
      have h := probe_comm_act hNf s a σ₀ W⁻¹ U ℓ v
      simp only [Pi.inv_apply] at h
      simp [probe_comm_act hNf s a σ₀ W U ℓ v, h])
