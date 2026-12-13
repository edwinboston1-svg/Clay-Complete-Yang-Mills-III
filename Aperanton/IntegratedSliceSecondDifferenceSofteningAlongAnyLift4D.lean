/-
  Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
  The softening of the integrated slice in the form of a second difference, along any lift and
  with no derivative. For three potentials of the fine configuration and two moves that
  preserve the Haar measure of the links, the second difference of the free energies is at
  most the fibre mean, at the middle potential, of the second difference of the potentials
  along the moves (Cauchy-Schwarz and Jensen). Under Wilson's measure, and for the stapled
  kernel at three coarse fields with the fine configuration held.
-/
import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

set_option linter.style.header false

/-!
# The second difference of the integrated slice along any lift

## What it binds

The product Haar measure `linkHaar4D` of the fine links, the free energy `haarFreeEnergy` and
the fibre mean `haarFibreMean` of a potential (root 995), Wilson's expectation `ymExpect4D`,
the fibre mean `softFibreMean`, and the stapled kernel `stapledBlockKer` of a block step.

## What the module proves

* `SDS0` (`haarFreeEnergy_secondDifference_le_of_lift`). THE SECOND DIFFERENCE ALONG A LIFT: for
  continuous potentials `Φ₊`, `Φ₋`, `Φ` and continuous moves `T₊`, `T₋` that preserve the Haar
  measure of the links,
  `F(Φ₊) + F(Φ₋) − 2 F(Φ) ≤ E_Φ[Φ₊ ∘ T₊ + Φ₋ ∘ T₋ − 2 Φ]`, `F` the free energy and `E_Φ` the
  fibre mean under `exp (−Φ)`.
* `SDS1` (`neg_log_ymExpect4D_eq_haarFreeEnergy`,
  `neg_log_ymExpect4D_secondDifference_le_of_lift`). THE SAME UNDER WILSON'S MEASURE: for
  positive weights `κ₊`, `κ₋`, `κ`, the second difference of `−log (ymExpect4D κ)` is at most
  the fibre mean under `κ` of the second difference of `−log (wilsonBoltzmann4D · κ)` along
  the moves.
* `SDS2` (`stapled_integratedSlice_secondDifference_le_kernel`). THE STAPLED KERNEL AT THREE
  COARSE FIELDS, THE FINE CONFIGURATION HELD: the second difference of the free energy of the
  integrated slice between the coarse fields `V₊`, `V₋` and `V` is at most the fibre mean at
  `V` of `2 log ker(·, V) − log ker(·, V₊) − log ker(·, V₋)`.

## How it meets the other roots

Roots 978 and 979 hold the second variation of the integrated slice in one coarse link,
`−(a mean + a² var) ≤ a entrySum (X X)`; root 995 holds `d/dt E[J] = E[J₂] − Var(J) ≤ E[J₂]`
along a lift FROM the derivative data. Here no derivative is taken: the three fields are at
any distance, the moves are any two moves that preserve the Haar measure, and the statement
holds at every coupling. Part (d1) of the rung tool (Task B1 of the plan of the seven
statements) reads the stiffness of the integrated slice from above: this is its upper side on
the lattice's own measure, with the fibre mean of the second difference of the exponent
along a lift in the place of a curvature. The count read from root 961 stays seven.

## Its strength

Inequalities from Cauchy-Schwarz and Jensen. The right side is a fibre mean and is not
bounded here: no statement of the module computes the second difference of Wilson's action
or of the stapled kernel along a lift. There is no lower side: the lower side asks the
convexity of a chart (roots 848, 996).

## The domain of the theorems

Every compact second countable Hausdorff group with its Haar measure, every box with nonzero
sides, every continuous moves that preserve the Haar measure of the links; `SDS1` at every
coupling and every continuous positive weights; `SDS2` for every continuous plaquette
function, every sharpness, every coarse fields.
-/

set_option autoImplicit false

namespace Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

noncomputable section

/-! ## Section 0 (`SDS0`). The second difference along a lift, under the Haar measure -/

/-- **`SDS0` (`haarFreeEnergy_secondDifference_le_of_lift`).** THE SECOND DIFFERENCE ALONG A
    LIFT: the second difference of the free energies of three potentials is at most the fibre
    mean, under the middle potential, of the second difference of the potentials along two
    moves that preserve the Haar measure of the links. -/
theorem haarFreeEnergy_secondDifference_le_of_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Tp Tm : (Link4D N → G) → (Link4D N → G)}
    (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G N) (linkHaar4D G N))
    (hTm : MeasurePreserving Tm (linkHaar4D G N) (linkHaar4D G N))
    {Φp Φm Φ : (Link4D N → G) → ℝ} (hΦp : Continuous Φp) (hΦm : Continuous Φm)
    (hΦ : Continuous Φ) :
    haarFreeEnergy Φp + haarFreeEnergy Φm - 2 * haarFreeEnergy Φ ≤
      haarFibreMean Φ (fun U ↦ Φp (Tp U) + Φm (Tm U) - 2 * Φ U) := by
  have hψp : Continuous fun U : Link4D N → G ↦ Φp (Tp U) := hΦp.comp hTpc
  have hψm : Continuous fun U : Link4D N → G ↦ Φm (Tm U) := hΦm.comp hTmc
  have hcA : Continuous fun U : Link4D N → G ↦ Real.exp (-Φp (Tp U)) :=
    Real.continuous_exp.comp hψp.neg
  have hcB : Continuous fun U : Link4D N → G ↦ Real.exp (-Φm (Tm U)) :=
    Real.continuous_exp.comp hψm.neg
  have hcZ : Continuous fun U : Link4D N → G ↦ Real.exp (-Φ U) :=
    Real.continuous_exp.comp hΦ.neg
  have hcI : Continuous fun U : Link4D N → G ↦ Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) :=
    Real.continuous_exp.comp ((hψp.add hψm).neg.div_const 2)
  have hcD : Continuous fun U : Link4D N → G ↦ Φp (Tp U) + Φm (Tm U) - 2 * Φ U :=
    (hψp.add hψm).sub (continuous_const.mul hΦ)
  have hcZD : Continuous fun U : Link4D N → G ↦
      Real.exp (-Φ U) * (Φp (Tp U) + Φm (Tm U) - 2 * Φ U) := hcZ.mul hcD
  have iA := integrable_continuous_linkHaar4D G hcA
  have iB := integrable_continuous_linkHaar4D G hcB
  have iZ := integrable_continuous_linkHaar4D G hcZ
  have iI := integrable_continuous_linkHaar4D G hcI
  have iZD := integrable_continuous_linkHaar4D G hcZD
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = ∫ U : Link4D N → G, Real.exp (-Φp (Tp U)) ∂(linkHaar4D G N) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = ∫ U : Link4D N → G, Real.exp (-Φm (Tm U)) ∂(linkHaar4D G N) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = ∫ U : Link4D N → G, Real.exp (-Φ U) ∂(linkHaar4D G N) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ U : Link4D N → G,
      Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) ∂(linkHaar4D G N) := ⟨_, rfl⟩
  obtain ⟨ND, hND⟩ : ∃ ND : ℝ, ND = ∫ U : Link4D N → G,
      Real.exp (-Φ U) * (Φp (Tp U) + Φm (Tm U) - 2 * Φ U) ∂(linkHaar4D G N) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = haarFibreMean Φ (fun U ↦ Φp (Tp U) + Φm (Tm U) - 2 * Φ U) := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hA]
    exact integral_linkHaar4D_pos hcA (fun U ↦ Real.exp_pos _)
  have hBpos : 0 < B := by
    rw [hB]
    exact integral_linkHaar4D_pos hcB (fun U ↦ Real.exp_pos _)
  have hZpos : 0 < Z := by
    rw [hZ]
    exact integral_linkHaar4D_pos hcZ (fun U ↦ Real.exp_pos _)
  have hAne : A ≠ 0 := hApos.ne'
  have hZne : Z ≠ 0 := hZpos.ne'
  have hmND : m * Z = ND := by
    have hm' : m = ND / Z := by
      rw [hm, hND, hZ]
      rfl
    rw [hm']
    field_simp
  -- Cauchy-Schwarz
  have hCS : I ^ 2 ≤ A * B := by
    have hpt : ∀ (t : ℝ) (U : Link4D N → G),
        2 * t * Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) ≤
          t ^ 2 * Real.exp (-Φp (Tp U)) + Real.exp (-Φm (Tm U)) := by
      intro t U
      have ea : Real.exp (-Φp (Tp U)) = Real.exp (-Φp (Tp U) / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have eb : Real.exp (-Φm (Tm U)) = Real.exp (-Φm (Tm U) / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have eab : Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) =
          Real.exp (-Φp (Tp U) / 2) * Real.exp (-Φm (Tm U) / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [ea, eb, eab]
      nlinarith [sq_nonneg (t * Real.exp (-Φp (Tp U) / 2) - Real.exp (-Φm (Tm U) / 2))]
    have hint : ∀ t : ℝ, 2 * t * I ≤ t ^ 2 * A + B := by
      intro t
      have ig : Integrable (fun U : Link4D N → G ↦
          t ^ 2 * Real.exp (-Φp (Tp U)) + Real.exp (-Φm (Tm U))) (linkHaar4D G N) :=
        (iA.const_mul (t ^ 2)).add iB
      have h := integral_mono (iI.const_mul (2 * t)) ig (fun U ↦ hpt t U)
      have eL : (∫ U : Link4D N → G,
          2 * t * Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) ∂(linkHaar4D G N)) = 2 * t * I := by
        rw [integral_const_mul, ← hI]
      have eR : (∫ U : Link4D N → G,
          (t ^ 2 * Real.exp (-Φp (Tp U)) + Real.exp (-Φm (Tm U))) ∂(linkHaar4D G N)) =
          t ^ 2 * A + B := by
        rw [integral_add (iA.const_mul (t ^ 2)) iB, integral_const_mul, ← hA, ← hB]
      rw [eL, eR] at h
      exact h
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = I / A := ⟨_, rfl⟩
    have hqA : q * A = I := by
      rw [hq]
      field_simp
    have h := hint q
    rw [← hqA] at h
    rw [← hqA]
    have h4 : q ^ 2 * A ≤ B := by linarith
    calc (q * A) ^ 2 = q ^ 2 * A * A := by ring
      _ ≤ B * A := mul_le_mul_of_nonneg_right h4 hApos.le
      _ = A * B := mul_comm _ _
  -- Jensen
  have hJ : Z * Real.exp (-m / 2) ≤ I := by
    have hpt : ∀ U : Link4D N → G,
        Real.exp (-m / 2) * (1 + m / 2) * Real.exp (-Φ U) +
            -(Real.exp (-m / 2) / 2) *
              (Real.exp (-Φ U) * (Φp (Tp U) + Φm (Tm U) - 2 * Φ U)) ≤
          Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) := by
      intro U
      have h1 := Real.add_one_le_exp (-((Φp (Tp U) + Φm (Tm U) - 2 * Φ U) - m) / 2)
      have e : Real.exp (-(Φp (Tp U) + Φm (Tm U)) / 2) =
          Real.exp (-m / 2) * (Real.exp (-Φ U) *
            Real.exp (-((Φp (Tp U) + Φm (Tm U) - 2 * Φ U) - m) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have h2 : Real.exp (-m / 2) * (Real.exp (-Φ U) *
            (-((Φp (Tp U) + Φm (Tm U) - 2 * Φ U) - m) / 2 + 1)) ≤
          Real.exp (-m / 2) * (Real.exp (-Φ U) *
            Real.exp (-((Φp (Tp U) + Φm (Tm U) - 2 * Φ U) - m) / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
      rw [e]
      refine le_of_eq_of_le ?_ h2
      ring
    have ig : Integrable (fun U : Link4D N → G ↦
        Real.exp (-m / 2) * (1 + m / 2) * Real.exp (-Φ U) +
          -(Real.exp (-m / 2) / 2) *
            (Real.exp (-Φ U) * (Φp (Tp U) + Φm (Tm U) - 2 * Φ U))) (linkHaar4D G N) :=
      (iZ.const_mul (Real.exp (-m / 2) * (1 + m / 2))).add
        (iZD.const_mul (-(Real.exp (-m / 2) / 2)))
    have h := integral_mono ig iI (fun U ↦ hpt U)
    have eL : (∫ U : Link4D N → G,
        (Real.exp (-m / 2) * (1 + m / 2) * Real.exp (-Φ U) +
          -(Real.exp (-m / 2) / 2) *
            (Real.exp (-Φ U) * (Φp (Tp U) + Φm (Tm U) - 2 * Φ U))) ∂(linkHaar4D G N)) =
        Real.exp (-m / 2) * (1 + m / 2) * Z + -(Real.exp (-m / 2) / 2) * ND := by
      rw [integral_add (iZ.const_mul (Real.exp (-m / 2) * (1 + m / 2)))
        (iZD.const_mul (-(Real.exp (-m / 2) / 2))), integral_const_mul, integral_const_mul,
        ← hZ, ← hND]
    rw [eL, ← hI, ← hmND] at h
    refine le_of_eq_of_le ?_ h
    ring
  -- the two together
  have hZexp : 0 ≤ Z * Real.exp (-m / 2) := (mul_pos hZpos (Real.exp_pos _)).le
  have hsq : (Z * Real.exp (-m / 2)) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ hZexp hJ 2
  have hexp2 : (Z * Real.exp (-m / 2)) ^ 2 = Z * Z * Real.exp (-m) := by
    have e : Real.exp (-m / 2) ^ 2 = Real.exp (-m) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, e]
    ring
  have hfin : Z * Z * Real.exp (-m) ≤ A * B := by
    rw [← hexp2]
    exact hsq.trans hCS
  have hlog := Real.log_le_log (mul_pos (mul_pos hZpos hZpos) (Real.exp_pos _)) hfin
  rw [Real.log_mul (mul_pos hZpos hZpos).ne' (Real.exp_pos _).ne',
    Real.log_mul hZpos.ne' hZpos.ne', Real.log_exp, Real.log_mul hApos.ne' hBpos.ne'] at hlog
  have eA : haarFreeEnergy Φp = -Real.log A := by
    rw [hA, ← haarFreeEnergy_comp_of_measurePreserving hTp hΦp]
    rfl
  have eB : haarFreeEnergy Φm = -Real.log B := by
    rw [hB, ← haarFreeEnergy_comp_of_measurePreserving hTm hΦm]
    rfl
  have eZ : haarFreeEnergy Φ = -Real.log Z := by
    rw [hZ]
    rfl
  rw [eA, eB, eZ, ← hm]
  linarith

/-! ## Section 1 (`SDS1`). The same under Wilson's measure -/

/-- **`SDS1` (`neg_log_ymExpect4D_eq_haarFreeEnergy`).** `−log` of Wilson's mean of a positive
    weight `κ` is the free energy of the potential `−log (wilsonBoltzmann4D · κ)` plus the
    logarithm of the partition function. -/
theorem neg_log_ymExpect4D_eq_haarFreeEnergy
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) :
    -Real.log (ymExpect4D G s β N κ) =
      haarFreeEnergy (fun U ↦ -Real.log (wilsonBoltzmann4D s β U * κ U)) +
        Real.log (wilsonPartition4D G s β N) := by
  have hZ : 0 < wilsonPartition4D G s β N := wilsonPartition4D_pos G hs β N
  have hY : 0 < ∫ U : Link4D N → G, wilsonBoltzmann4D s β U * κ U ∂(linkHaar4D G N) :=
    integral_linkHaar4D_pos ((continuous_wilsonBoltzmann4D G hs β).mul hκ)
      (fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))
  have hexp : ∀ U : Link4D N → G,
      Real.exp (-(-Real.log (wilsonBoltzmann4D s β U * κ U))) =
        wilsonBoltzmann4D s β U * κ U := fun U ↦ by
    rw [neg_neg, Real.exp_log (mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U))]
  unfold ymExpect4D haarFreeEnergy
  simp only [hexp]
  rw [Real.log_div hY.ne' hZ.ne']
  ring

/-- **`SDS1` (`neg_log_ymExpect4D_secondDifference_le_of_lift`).** THE SECOND DIFFERENCE ALONG
    A LIFT UNDER WILSON'S MEASURE: for positive weights `κp`, `κm`, `κ` and two moves that
    preserve the Haar measure of the links, the second difference of `−log (ymExpect4D κ)` is
    at most the fibre mean under `κ` of the second difference of
    `−log (wilsonBoltzmann4D · κ)` along the moves. -/
theorem neg_log_ymExpect4D_secondDifference_le_of_lift
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κp κm κ : (Link4D N → G) → ℝ} (hκp : Continuous κp) (hκm : Continuous κm)
    (hκ : Continuous κ) (hκppos : ∀ U, 0 < κp U) (hκmpos : ∀ U, 0 < κm U)
    (hκpos : ∀ U, 0 < κ U)
    {Tp Tm : (Link4D N → G) → (Link4D N → G)} (hTpc : Continuous Tp) (hTmc : Continuous Tm)
    (hTp : MeasurePreserving Tp (linkHaar4D G N) (linkHaar4D G N))
    (hTm : MeasurePreserving Tm (linkHaar4D G N) (linkHaar4D G N)) :
    -Real.log (ymExpect4D G s β N κp) + -Real.log (ymExpect4D G s β N κm) -
        2 * -Real.log (ymExpect4D G s β N κ) ≤
      softFibreMean G s β κ (fun U ↦
        -Real.log (wilsonBoltzmann4D s β (Tp U) * κp (Tp U)) +
          -Real.log (wilsonBoltzmann4D s β (Tm U) * κm (Tm U)) -
            2 * -Real.log (wilsonBoltzmann4D s β U * κ U)) := by
  have hcΦ : ∀ {κ' : (Link4D N → G) → ℝ}, Continuous κ' → (∀ U, 0 < κ' U) →
      Continuous fun U : Link4D N → G ↦ -Real.log (wilsonBoltzmann4D s β U * κ' U) :=
    fun {κ'} hc hp ↦ (((continuous_wilsonBoltzmann4D G hs β).mul hc).log
      (fun U ↦ (mul_pos (wilsonBoltzmann4D_pos s β U) (hp U)).ne')).neg
  have h := haarFreeEnergy_secondDifference_le_of_lift hTpc hTmc hTp hTm
    (hcΦ hκp hκppos) (hcΦ hκm hκmpos) (hcΦ hκ hκpos)
  rw [softFibreMean_eq_haarFibreMean hs β hκ hκpos,
    neg_log_ymExpect4D_eq_haarFreeEnergy hs β hκp hκppos,
    neg_log_ymExpect4D_eq_haarFreeEnergy hs β hκm hκmpos,
    neg_log_ymExpect4D_eq_haarFreeEnergy hs β hκ hκpos]
  refine le_of_eq_of_le ?_ h
  ring

/-! ## Section 2 (`SDS2`). The stapled kernel at three coarse fields -/

/-- **`SDS2` (`stapled_integratedSlice_secondDifference_le_kernel`).** THE STAPLED KERNEL AT
    THREE COARSE FIELDS, THE FINE CONFIGURATION HELD: the second difference of the free energy
    of the integrated slice between the coarse fields `Vp`, `Vm` and `V` is at most the fibre
    mean at `V` of `2 log ker(·, V) − log ker(·, Vp) − log ker(·, Vm)`. -/
theorem stapled_integratedSlice_secondDifference_le_kernel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (Vp Vm V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vp)) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vm)) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ 2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vp) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vm)) := by
  have hc : ∀ W : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U W :=
    fun W ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a W
  have hp : ∀ (W : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U W :=
    fun W U ↦ stapledBlockKer_pos G hs a U W
  have h := neg_log_ymExpect4D_secondDifference_le_of_lift hs β (hc Vp) (hc Vm) (hc V)
    (hp Vp) (hp Vm) (hp V) (Tp := id) (Tm := id) continuous_id continuous_id
    (MeasurePreserving.id _) (MeasurePreserving.id _)
  have efun : (fun U : Link4D Nf → G ↦
        -Real.log (wilsonBoltzmann4D s β (id U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (id U) Vp) +
          -Real.log (wilsonBoltzmann4D s β (id U) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (id U) Vm) -
            2 * -Real.log (wilsonBoltzmann4D s β U *
              stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) =
      fun U ↦ 2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vp) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vm) := by
    funext U
    have hw := (wilsonBoltzmann4D_pos s β U).ne'
    change -Real.log (wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vp) +
        -Real.log (wilsonBoltzmann4D s β U *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vm) -
          2 * -Real.log (wilsonBoltzmann4D s β U *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) =
      2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vp) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U Vm)
    rw [Real.log_mul hw (hp Vp U).ne', Real.log_mul hw (hp Vm U).ne',
      Real.log_mul hw (hp V U).ne']
    ring
  exact h.trans_eq (congrArg
    (softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) efun)

end

end Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
