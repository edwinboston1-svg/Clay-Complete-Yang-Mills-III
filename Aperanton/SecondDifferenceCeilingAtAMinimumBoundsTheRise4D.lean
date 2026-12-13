/-
  Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
  A ceiling of the second differences of a function along the powers of one element, with a
  minimum at the start, bounds its rise: `F (v wⁿ) − F v ≤ c n (n + 1) / 2`. Along a
  one-parameter family with the ceiling `κ h²` at small steps the rise is at most `κ t² / 2`
  at every `t`. On the lattice: the integrated slice of one block step with the stapled
  kernel has a global minimiser; with the fine field held its second difference along any turn
  field is at most the kernel's contact term, at every coupling; so it rises from its minimum
  by at most the contact term times `t² / 2`, and Wilson's mean of the kernel, the density of
  the block field, is at least `exp` of minus that near its mode. The same in ONE coarse link
  at every state of the other links, with no hypothesis and FROM any ceiling of the second
  differences in that link.
-/
import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
import Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

set_option linter.style.header false

/-!
# A ceiling of the second differences at a minimum bounds the rise

## What it binds

Wilson's expectation `ymExpect4D`, the stapled block kernel `stapledBlockKer` with its link
kernel, link action `stapledLinkAct` and normaliser `stapledLinkNorm`, the fibre mean
`softFibreMean`, the coarse weight `coarseBoltzmann4D`, the character `charPlaq` of a
continuous unitary representation and the Frobenius norm `frobNorm`. It reads the second
difference of the integrated slice with the fine field held (`SDS2`,
`stapled_integratedSlice_secondDifference_le_kernel`), root 978's bound of a fibre mean
(`ISC1`) and root 1017's laws of unitary words (`UW2`, `UW3`).

## What it proves

* `SDC1` (`chain_rise_le`). A SEQUENCE: if `x 1 − x 0 ≤ c` and every second difference
  `x (k + 2) + x k − 2 x (k + 1)` is at most `c`, then `x n − x 0 ≤ c n (n + 1) / 2`.
* `SDC2` (`pow_rise_le`). ANY GROUP: if the second difference of `F` along `w`, `w⁻¹` is at
  most `c` at the bases `v wᵏ` and `F v ≤ F (v w⁻¹)`, then
  `F (v wⁿ) − F v ≤ c n (n + 1) / 2`.
* `SDC3` (`oneParam_rise_le`). A ONE-PARAMETER FAMILY: for `γ (s + h) = γ s γ h`, if the
  second difference of `F` along `γ h`, `(γ h)⁻¹` is at most `κ h²` at every base for
  `|h| ≤ h₀`, and `F v ≤ F (v (γ h)⁻¹)` for `|h| ≤ h₀`, then `F (v γ t) − F v ≤ κ t² / 2` at
  every `t`. No derivative, no continuity, no period: the ceiling is asked at small steps and
  the minimum near the start.
* `SDC4` (`abs_stapledLinkAct_pair_right_le`,
  `stapled_integratedSlice_secondDifference_le_contact`). THE CONTACT CEILING AS A SECOND
  DIFFERENCE. With the fine field held, the second difference of the stapled link action along
  the right factors `w`, `w⁻¹` is at most `|a| ‖1‖ ‖ρ(w) − 1‖²`; the second difference of the
  integrated slice along any turn field `W` at any coarse field is at most
  `|a| ‖1‖ Σ_ℓ ‖ρ(W ℓ) − 1‖²`, at every coupling.
* `SDC5` (`exists_isMin_stapled_integratedSlice`). The integrated slice, a continuous function
  of the coarse field on a compact space, has a global minimiser.
* `SDC6` (`exists_isMin_stapled_integratedSlice_pow_rise_le_of_ceiling`). FROM a ceiling `K W`
  of the second differences of the integrated slice at every coarse field: at a global
  minimiser `V₀` the rise along the powers of any turn field is at most `K W n (n + 1) / 2`.
* `SDC7` (`exists_isMin_stapled_integratedSlice_pow_rise_le_contact`,
  `exists_isMin_stapled_integratedSlice_oneParam_rise_le_contact`). With no hypothesis: the
  rise from a global minimiser is at most `|a| ‖1‖ Σ_ℓ ‖ρ(W ℓ) − 1‖² n (n + 1) / 2` along the
  powers of `W`, and at most `|a| ‖1‖ (Σ_ℓ x_ℓ²) t² / 2` along every one-parameter family of
  turn fields with `‖ρ(γ h ℓ) − 1‖ ≤ |h| x_ℓ`.
* `SDC8` (`integral_ymExpect4D_stapledBlockKer`, `stapled_integratedSlice_isMin_nonpos`).
  Wilson's mean of the stapled kernel, as a function of the coarse field, is continuous,
  positive and integrates to `1`: it is the density of the law of the block field against
  the Haar measure of the coarse links. So the integrated slice at a global minimiser is at
  most `0`.
* `SDC9` (`exists_isMin_stapled_integratedSlice_oneParam_density_ge_contact`). THE DENSITY OF
  THE BLOCK FIELD NEAR ITS MODE, with no hypothesis: there is a coarse field `V₀` at which,
  along every such family, the density at `V₀ γ t` is at least
  `exp (−|a| ‖1‖ (Σ_ℓ x_ℓ²) t² / 2)`, at every coupling.
* `SDC10` (`exists_isMin_stapled_integratedSlice_link`,
  `stapled_integratedSlice_link_secondDifference_le_contact`,
  `exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_of_ceiling`,
  `exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_contact`). ONE LINK, AT EVERY
  STATE OF THE OTHERS. With the other coarse links held at any `V`, the integrated slice as a
  function of one link has a minimiser `g₀`; FROM a ceiling `κ₀ h²` of its second differences
  in that link the rise at `g₀ γ t` is at most `κ₀ t² / 2`; with no hypothesis the ceiling is
  the contact term `|a| ‖1‖ ‖ρ(w) − 1‖²` and the rise is at most `|a| ‖1‖ x² t² / 2`.

## How it meets the other roots

The operator's second paste of 2026-12-10 names, on its second route to S2, a one-sided
Taylor bound on a closed geodesic of length `L`: a ceiling `κ` of the stiffness bounds the
oscillation by `κ L² / 8`. `SDC3` is that statement with less asked: at `t = L / 2` it gives
`κ L² / 8` from a minimum near the start and the ceiling at small steps. `SDC2` has the shape
of the library's second differences, which are taken along a turn field `W` and `W⁻¹` at any
base (roots 1004 to 1028), so `SDC6` turns any such ceiling into a rise from the minimum
without a root of a group element. `SDC4` is root 978's contact bound (a derivative in one
link on a simple group) as a second difference of the whole coarse field in every group with
a unitary carrier. `SDC10` is the form the operator's third paste of 2026-12-10 asks: the
rise from the minimiser of ONE link at every state of the other links, which is the diagonal
datum of a Dobrushin comparison of the coarse fields. Where it sits on the second route to
S2: the ladder keeps the partition function at every depth
(`iterStapledBoltzmann4D_partition_eq`), so the swap defect is the defect of the two coarse
weights; a ceiling of the stiffness at that depth gives, through `SDC10`, the oscillation in
one link; what the comparison of the two boxes reads beside it is the mixed second difference
of the effective potential in two links, summed over the second link (the row sum). The
oscillation in one link does not hold that sum: the equal mixture of two product laws with
densities `1 + η f` and `1 − η f` has oscillation at most `log ((1 + η) / (1 − η))` in every
link at every state of the others, and the correlation `η² (∫ f²)²` of `f` at two links at
every distance. The count read from root 961 stays seven.

## Its strength

`SDC1` to `SDC3` are statements on sequences and groups with their hypotheses named. `SDC4`,
`SDC5`, `SDC7`, `SDC8`, `SDC9` and the contact statements of `SDC10` take no hypothesis beyond
the minimiser they name. `SDC6` and the ceiling statement of `SDC10` are FROM a ceiling of the
second differences. The constant of `SDC7`, `SDC9` and `SDC10` with no hypothesis is the
kernel's contact term, of the order of the sharpness: it does not read the softening of the
fine modes, which a ceiling of the kind of part (d1) of the rung tool feeds through `SDC6`
and `SDC10`.

## The domain of the theorems

`SDC1`: every real sequence. `SDC2`, `SDC3`: every group and every real function on it.
`SDC4`, `SDC7`, `SDC9`, the contact statements of `SDC10`: every compact second countable
Hausdorff group, every continuous unitary representation, every pair of boxes with nonzero
sides, every sharpness, every coupling, every coarse field, every coarse link and every turn
field. `SDC5`, `SDC6`, `SDC8`, the minimiser and the ceiling statement of `SDC10`: the same
with any continuous plaquette function.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

noncomputable section

/-! ## Section 1 (`SDC1`). A sequence -/

/-- **`SDC1` (`chain_rise_le`).** A SEQUENCE WITH A CEILING OF ITS SECOND DIFFERENCES: if the
    first step is at most `c` and every second difference is at most `c`, the rise over `n`
    steps is at most `c n (n + 1) / 2`. -/
theorem chain_rise_le {x : ℕ → ℝ} {c : ℝ} (h0 : x 1 - x 0 ≤ c)
    (hstep : ∀ k : ℕ, x (k + 1 + 1) + x k - 2 * x (k + 1) ≤ c) (n : ℕ) :
    x n - x 0 ≤ c * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have hd : ∀ k : ℕ, x (k + 1) - x k ≤ ((k : ℝ) + 1) * c := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := hstep k
      push_cast
      linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hd n
    push_cast
    linarith

/-! ## Section 2 (`SDC2`, `SDC3`). A group -/

/-- **`SDC2` (`pow_rise_le`).** THE RISE ALONG THE POWERS OF ONE ELEMENT: if the second
    difference of `F` along `w`, `w⁻¹` is at most `c` at the bases `v wᵏ`, and `v` is no
    higher than `v w⁻¹`, then `F (v wⁿ) − F v ≤ c n (n + 1) / 2`. -/
theorem pow_rise_le {G : Type*} [Group G] {F : G → ℝ} {v w : G} {c : ℝ}
    (hceil : ∀ k : ℕ, F (v * w ^ k * w) + F (v * w ^ k * w⁻¹) - 2 * F (v * w ^ k) ≤ c)
    (hmin : F v ≤ F (v * w⁻¹)) (n : ℕ) :
    F (v * w ^ n) - F v ≤ c * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  have e1 : ∀ k : ℕ, v * w ^ (k + 1) * w = v * w ^ (k + 1 + 1) := fun k ↦ by
    rw [pow_succ w (k + 1), mul_assoc]
  have e2 : ∀ k : ℕ, v * w ^ (k + 1) * w⁻¹ = v * w ^ k := fun k ↦ by
    rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ k, x k = F (v * w ^ k) := ⟨_, fun _ ↦ rfl⟩
  have h0 : x 1 - x 0 ≤ c := by
    have h := hceil 0
    rw [pow_zero, mul_one] at h
    rw [hx 1, hx 0, pow_one, pow_zero, mul_one]
    linarith
  have hs : ∀ k : ℕ, x (k + 1 + 1) + x k - 2 * x (k + 1) ≤ c := by
    intro k
    have h := hceil (k + 1)
    rw [e1 k, e2 k] at h
    rw [hx (k + 1 + 1), hx k, hx (k + 1)]
    exact h
  have h := chain_rise_le h0 hs n
  rwa [hx n, hx 0, pow_zero, mul_one] at h

/-- **`SDC3` (`oneParam_rise_le`).** THE RISE ALONG A ONE-PARAMETER FAMILY: for
    `γ (s + h) = γ s γ h`, if the second difference of `F` along `γ h`, `(γ h)⁻¹` is at most
    `κ h²` at every base for `|h| ≤ h₀`, and `v` is no higher than `v (γ h)⁻¹` for
    `|h| ≤ h₀`, then `F (v γ t) − F v ≤ κ t² / 2` at every `t`. -/
theorem oneParam_rise_le {G : Type*} [Group G] {F : G → ℝ} {v : G} {γ : ℝ → G}
    (hγ : ∀ s h : ℝ, γ (s + h) = γ s * γ h) {κ h₀ : ℝ} (hh₀ : 0 < h₀)
    (hceil : ∀ (x : G) (h : ℝ), |h| ≤ h₀ →
      F (x * γ h) + F (x * (γ h)⁻¹) - 2 * F x ≤ κ * h ^ 2)
    (hmin : ∀ h : ℝ, |h| ≤ h₀ → F v ≤ F (v * (γ h)⁻¹)) (t : ℝ) :
    F (v * γ t) - F v ≤ κ * t ^ 2 / 2 := by
  have hγ0 : γ 0 = 1 := by
    have h := hγ 0 0
    rw [add_zero] at h
    have h2 := congrArg (fun g ↦ (γ 0)⁻¹ * g) h
    simpa using h2.symm
  have hpow : ∀ (s : ℝ) (k : ℕ), γ s ^ k = γ ((k : ℝ) * s) := by
    intro s k
    induction k with
    | zero => simp [hγ0]
    | succ k ih =>
      rw [pow_succ, ih, ← hγ]
      congr 1
      push_cast
      ring
  have key : ∀ m : ℕ, |t| ≤ h₀ * ((m : ℝ) + 1) →
      F (v * γ t) - F v ≤ κ * t ^ 2 / 2 + κ * t ^ 2 / 2 * (1 / ((m : ℝ) + 1)) := by
    intro m hm
    have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn' : (m : ℝ) + 1 ≠ 0 := hn.ne'
    have habs : |t / ((m : ℝ) + 1)| ≤ h₀ := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      exact hm
    have h := pow_rise_le (F := F) (v := v) (w := γ (t / ((m : ℝ) + 1)))
      (c := κ * (t / ((m : ℝ) + 1)) ^ 2)
      (fun k ↦ hceil (v * γ (t / ((m : ℝ) + 1)) ^ k) _ habs) (hmin _ habs) (m + 1)
    rw [hpow] at h
    have e : ((m + 1 : ℕ) : ℝ) * (t / ((m : ℝ) + 1)) = t := by
      push_cast
      rw [mul_comm]
      exact div_mul_cancel₀ t hn'
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    push_cast
    field_simp
  obtain ⟨M, hM⟩ := exists_nat_gt (|t| / h₀)
  have hev : ∀ᶠ m : ℕ in atTop,
      F (v * γ t) - F v ≤ κ * t ^ 2 / 2 + κ * t ^ 2 / 2 * (1 / ((m : ℝ) + 1)) := by
    refine Filter.eventually_atTop.2 ⟨M, fun m hm ↦ key m ?_⟩
    rw [div_lt_iff₀ hh₀] at hM
    have h2 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h3 := mul_le_mul_of_nonneg_left h2 hh₀.le
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ κ * t ^ 2 / 2 + κ * t ^ 2 / 2 * (1 / ((m : ℝ) + 1)))
      atTop (𝓝 (κ * t ^ 2 / 2)) := by
    have hc : Tendsto (fun _ : ℕ ↦ κ * t ^ 2 / 2) atTop (𝓝 (κ * t ^ 2 / 2)) :=
      tendsto_const_nhds
    have hz : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := hc.add (hc.mul hz)
    simpa using h
  exact ge_of_tendsto hlim hev

/-! ## Section 3 (`SDC4`). The contact ceiling as a second difference -/

/-- **`SDC4` (`abs_stapledLinkAct_pair_right_le`).** THE LINK ACTION UNDER RIGHT FACTORS, THE
    FINE FIELD HELD: the second difference of the stapled link action along `w`, `w⁻¹` is at
    most `|a| ‖1‖ ‖ρ(w) − 1‖²`. -/
theorem abs_stapledLinkAct_pair_right_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc)
    (v w : G) :
    |2 * stapledLinkAct (charPlaq G R) a U ℓ v - stapledLinkAct (charPlaq G R) a U ℓ (v * w) -
        stapledLinkAct (charPlaq G R) a U ℓ (v * w⁻¹)| ≤
      |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ w - 1) ^ 2) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ,
      B₀ = frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ w - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ℝ, ∀ η σ, T η σ =
      2 * charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) -
        charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v * w)) -
        charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v * w⁻¹)) := ⟨_, fun _ _ ↦ rfl⟩
  have hterm : ∀ η σ, |T η σ| ≤ B₀ := by
    intro η σ
    have h1 := abs_charPlaq_pair_sub_le_frobNorm R
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * v * w) ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)
      ((stapledPathHolonomy U ℓ η σ)⁻¹ * v * w⁻¹)
    have h2 := frobNorm_rho_mul_right_pair_le R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) w
    have h3 := mul_le_mul_of_nonneg_left h2
      (frobNorm_nonneg (1 : Matrix (Fin d) (Fin d) ℂ))
    have e : T η σ = -(charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v * w) +
        charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v * w⁻¹) -
        2 * charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)) := by
      rw [hT, mul_assoc, mul_assoc]
      ring
    rw [e, abs_neg, hB₀]
    exact h1.trans h3
  have hsum : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), T η σ| ≤ 192 * B₀ := by
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), T η σ|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, |∑ σ : Equiv.Perm (Fin 4), T η σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), |T η σ| :=
          Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), B₀ :=
          Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hterm η σ
      _ = 192 * B₀ := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          ring
  have hid : 2 * stapledLinkAct (charPlaq G R) a U ℓ v -
        stapledLinkAct (charPlaq G R) a U ℓ (v * w) -
        stapledLinkAct (charPlaq G R) a U ℓ (v * w⁻¹) =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), T η σ := by
    rw [stapledLinkAct_def, stapledLinkAct_def, stapledLinkAct_def]
    simp only [hT, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hid, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192), ← hB₀]
  calc |a| / 192 * |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4), T η σ|
      ≤ |a| / 192 * (192 * B₀) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg a) (by norm_num))
    _ = |a| * B₀ := by ring

/-- **`SDC4` (`stapled_integratedSlice_secondDifference_le_contact`).** THE CONTACT CEILING AS
    A SECOND DIFFERENCE: for the character of a continuous unitary representation, at every
    sharpness, every coupling, every coarse field `V` and every turn field `W`, the second
    difference of the integrated slice between `V W`, `V W⁻¹` and `V` is at most
    `|a| ‖1‖ Σ_ℓ ‖ρ(W ℓ) − 1‖²`. -/
theorem stapled_integratedSlice_secondDifference_le_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (V W : Link4D Nc → G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)) ≤
      |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
        ∑ ℓ : Link4D Nc, frobNorm (R.ρ (W ℓ) - 1) ^ 2) := by
  have hs := continuous_charPlaq G R
  have hc : ∀ V' : Link4D Nc → G,
      Continuous fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V' :=
    fun V' ↦ continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V'
  have hp : ∀ (V' : Link4D Nc → G) (U : Link4D Nf → G),
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V' :=
    fun V' U ↦ stapledBlockKer_pos G hs a U V'
  have hlog : ∀ (V' : Link4D Nc → G) (U : Link4D Nf → G),
      Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V') =
        ∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V' ℓ) -
          Real.log (stapledLinkNorm G (charPlaq G R) a U ℓ)) := by
    intro V' U
    unfold stapledBlockKer
    rw [Real.log_prod (fun ℓ _ ↦ (stapledLinkKer_pos G hs a U ℓ (V' ℓ)).ne')]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos G hs a U ℓ).ne', Real.log_exp]
  have hbr : ∀ U : Link4D Nf → G,
      |2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W)) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹))| ≤
        |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
          ∑ ℓ : Link4D Nc, frobNorm (R.ρ (W ℓ) - 1) ^ 2) := by
    intro U
    rw [hlog V U, hlog (V * W) U, hlog (V * W⁻¹) U]
    have e : 2 * ∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ (V ℓ) -
            Real.log (stapledLinkNorm G (charPlaq G R) a U ℓ)) -
          ∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ ((V * W) ℓ) -
            Real.log (stapledLinkNorm G (charPlaq G R) a U ℓ)) -
          ∑ ℓ : Link4D Nc, (stapledLinkAct (charPlaq G R) a U ℓ ((V * W⁻¹) ℓ) -
            Real.log (stapledLinkNorm G (charPlaq G R) a U ℓ)) =
        ∑ ℓ : Link4D Nc, (2 * stapledLinkAct (charPlaq G R) a U ℓ (V ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * W ℓ) -
          stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (W ℓ)⁻¹)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      ring
    rw [e]
    calc |∑ ℓ : Link4D Nc, (2 * stapledLinkAct (charPlaq G R) a U ℓ (V ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * W ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (W ℓ)⁻¹))|
        ≤ ∑ ℓ : Link4D Nc, |2 * stapledLinkAct (charPlaq G R) a U ℓ (V ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * W ℓ) -
            stapledLinkAct (charPlaq G R) a U ℓ (V ℓ * (W ℓ)⁻¹)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ : Link4D Nc, |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
            frobNorm (R.ρ (W ℓ) - 1) ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ abs_stapledLinkAct_pair_right_le R a U ℓ (V ℓ) (W ℓ)
      _ = |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
            ∑ ℓ : Link4D Nc, frobNorm (R.ρ (W ℓ) - 1) ^ 2) := by
          simp only [Finset.mul_sum]
  have hFc : Continuous fun U : Link4D Nf → G ↦
      2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W)) -
        Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U (V * W⁻¹)) :=
    ((continuous_const.mul ((hc V).log fun U ↦ (hp V U).ne')).sub
      ((hc (V * W)).log fun U ↦ (hp (V * W) U).ne')).sub
      ((hc (V * W⁻¹)).log fun U ↦ (hp (V * W⁻¹) U).ne')
  have h := stapled_integratedSlice_secondDifference_le_kernel (Nf := Nf) hs a β
    (V * W) (V * W⁻¹) V
  exact h.trans ((le_abs_self _).trans (abs_softFibreMean_le hs β (hc V) (hp V) hFc hbr))

/-! ## Section 4 (`SDC5` to `SDC7`). The minimiser, and the rise from it -/

/-- Wilson's mean of the stapled kernel is positive at every coarse field. -/
theorem ymExpect4D_stapledBlockKer_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) :
    0 < ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) :=
  ymExpect4D_pos_of_pos hs β
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V)
    (fun U ↦ stapledBlockKer_pos G hs a U V)

/-- Wilson's mean of the stapled kernel is a continuous function of the coarse field. -/
theorem continuous_ymExpect4D_stapledBlockKer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) :
    Continuous fun V : Link4D Nc → G ↦ ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) := by
  have hZ : wilsonPartition4D G s β Nf ≠ 0 := (wilsonPartition4D_pos G hs β Nf).ne'
  have h1 := (Aperanton.CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β).div_const
      (wilsonPartition4D G s β Nf)
  refine h1.congr fun V ↦ ?_
  rw [coarseBoltzmann4D_eq_partition_mul hs β
    (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) V]
  exact mul_div_cancel_left₀ _ hZ

/-- Wilson's mean of the stapled kernel integrates to `1` over the coarse fields: it is the
    density of the law of the block field against the Haar measure of the coarse links. -/
theorem integral_ymExpect4D_stapledBlockKer
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) :
    ∫ V : Link4D Nc → G, ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) ∂(linkHaar4D G Nc) = 1 := by
  have hZ : wilsonPartition4D G s β Nf ≠ 0 := (wilsonPartition4D_pos G hs β Nf).ne'
  have h := Aperanton.HotOrbitAndSoftBlock4D.wilsonPartition4D_soft_block_eq G
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a)
    (fun U ↦ integral_stapledBlockKer G hs a U) hs β
  have hfun : (fun V : Link4D Nc → G ↦ ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) =
      fun V ↦ Aperanton.HotOrbitAndSoftBlock4D.coarseBoltzmann4D G
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V / wilsonPartition4D G s β Nf := by
    funext V
    rw [coarseBoltzmann4D_eq_partition_mul hs β
      (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) V]
    exact (mul_div_cancel_left₀ _ hZ).symm
  rw [hfun, integral_div, h, div_self hZ]

/-- **`SDC5` (`exists_isMin_stapled_integratedSlice`).** A GLOBAL MINIMISER: the integrated
    slice of one block step with the stapled kernel is a continuous function of the coarse
    field on a compact space, so it has a minimiser. -/
theorem exists_isMin_stapled_integratedSlice
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) :
    ∃ V₀ : Link4D Nc → G, ∀ V : Link4D Nc → G,
      -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀)) ≤
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) := by
  have hF : Continuous fun V : Link4D Nc → G ↦ -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) :=
    ((continuous_ymExpect4D_stapledBlockKer G (Nc := Nc) (Nf := Nf) hs a β).log fun V ↦
      (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β V).ne').neg
  obtain ⟨V₀, -, hV₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  exact ⟨V₀, fun V ↦ isMinOn_iff.mp hV₀ V (Set.mem_univ V)⟩

/-- **`SDC6` (`exists_isMin_stapled_integratedSlice_pow_rise_le_of_ceiling`).** THE RISE FROM
    THE MINIMUM, FROM A CEILING: if the second difference of the integrated slice along every
    turn field `W` at every coarse field is at most `K W`, then at a global minimiser `V₀` the
    rise along the powers of `W` is at most `K W n (n + 1) / 2`. -/
theorem exists_isMin_stapled_integratedSlice_pow_rise_le_of_ceiling
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) {K : (Link4D Nc → G) → ℝ}
    (hK : ∀ V W : Link4D Nc → G,
      -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W))) +
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V * W⁻¹))) -
          2 * -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤ K W) :
    ∃ V₀ : Link4D Nc → G,
      (∀ V : Link4D Nc → G,
        -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀)) ≤
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))) ∧
      ∀ (W : Link4D Nc → G) (n : ℕ),
        -Real.log (ymExpect4D G s β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (V₀ * W ^ n))) -
            -Real.log (ymExpect4D G s β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀)) ≤
          K W * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  obtain ⟨V₀, hV₀⟩ := exists_isMin_stapled_integratedSlice G (Nc := Nc) (Nf := Nf) hs a β
  refine ⟨V₀, hV₀, fun W n ↦ ?_⟩
  exact pow_rise_le
    (F := fun V : Link4D Nc → G ↦ -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)))
    (v := V₀) (w := W) (c := K W)
    (fun k ↦ hK (V₀ * W ^ k) W) (hV₀ (V₀ * W⁻¹)) n

/-- **`SDC7` (`exists_isMin_stapled_integratedSlice_pow_rise_le_contact`).** THE RISE FROM THE
    MINIMUM ALONG THE POWERS OF A TURN FIELD, WITH NO HYPOTHESIS: at every coupling the
    integrated slice has a global minimiser `V₀` with
    `F (V₀ Wⁿ) − F V₀ ≤ |a| ‖1‖ Σ_ℓ ‖ρ(W ℓ) − 1‖² n (n + 1) / 2`. -/
theorem exists_isMin_stapled_integratedSlice_pow_rise_le_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) :
    ∃ V₀ : Link4D Nc → G,
      (∀ V : Link4D Nc → G,
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V₀)) ≤
          -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V))) ∧
      ∀ (W : Link4D Nc → G) (n : ℕ),
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
                (V₀ * W ^ n))) -
            -Real.log (ymExpect4D G (charPlaq G R) β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V₀)) ≤
          |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
            ∑ ℓ : Link4D Nc, frobNorm (R.ρ (W ℓ) - 1) ^ 2) *
              ((n : ℝ) * ((n : ℝ) + 1) / 2) :=
  exists_isMin_stapled_integratedSlice_pow_rise_le_of_ceiling G (continuous_charPlaq G R) a β
    (K := fun W ↦ |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
      ∑ ℓ : Link4D Nc, frobNorm (R.ρ (W ℓ) - 1) ^ 2))
    (fun V W ↦ stapled_integratedSlice_secondDifference_le_contact G R a β V W)

/-- **`SDC7` (`exists_isMin_stapled_integratedSlice_oneParam_rise_le_contact`).** THE RISE FROM
    THE MINIMUM ALONG A ONE-PARAMETER FAMILY OF TURN FIELDS, WITH NO HYPOTHESIS: at every
    coupling the integrated slice has a global minimiser `V₀` such that, for every family
    `γ (s + h) = γ s γ h` of turn fields with `‖ρ(γ h ℓ) − 1‖ ≤ |h| x_ℓ`,
    `F (V₀ γ t) − F V₀ ≤ |a| ‖1‖ (Σ_ℓ x_ℓ²) t² / 2` at every `t`. -/
theorem exists_isMin_stapled_integratedSlice_oneParam_rise_le_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) :
    ∃ V₀ : Link4D Nc → G,
      (∀ V : Link4D Nc → G,
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V₀)) ≤
          -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V))) ∧
      ∀ (γ : ℝ → Link4D Nc → G) (x : Link4D Nc → ℝ),
        (∀ p h : ℝ, γ (p + h) = γ p * γ h) →
        (∀ (h : ℝ) (ℓ : Link4D Nc), frobNorm (R.ρ (γ h ℓ) - 1) ≤ |h| * x ℓ) →
        ∀ t : ℝ,
          -Real.log (ymExpect4D G (charPlaq G R) β Nf
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
                  (V₀ * γ t))) -
              -Real.log (ymExpect4D G (charPlaq G R) β Nf
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V₀)) ≤
            |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * ∑ ℓ : Link4D Nc, x ℓ ^ 2) *
              t ^ 2 / 2 := by
  obtain ⟨V₀, hV₀⟩ := exists_isMin_stapled_integratedSlice G (Nc := Nc) (Nf := Nf)
    (continuous_charPlaq G R) a β
  refine ⟨V₀, hV₀, fun γ x hγ hx t ↦ ?_⟩
  refine oneParam_rise_le
    (F := fun V : Link4D Nc → G ↦ -Real.log (ymExpect4D G (charPlaq G R) β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U V)))
    (v := V₀) hγ
    (κ := |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * ∑ ℓ : Link4D Nc, x ℓ ^ 2))
    (h₀ := 1) one_pos ?_ (fun h _ ↦ hV₀ (V₀ * (γ h)⁻¹)) t
  intro V h _
  have h1 := stapled_integratedSlice_secondDifference_le_contact G R (Nf := Nf) a β V (γ h)
  refine h1.trans ?_
  have h2 : ∑ ℓ : Link4D Nc, frobNorm (R.ρ (γ h ℓ) - 1) ^ 2 ≤
      ∑ ℓ : Link4D Nc, x ℓ ^ 2 * h ^ 2 :=
    Finset.sum_le_sum fun ℓ _ ↦ by
      have h3 := pow_le_pow_left₀ (frobNorm_nonneg (R.ρ (γ h ℓ) - 1)) (hx h ℓ) 2
      rwa [mul_pow, sq_abs, mul_comm (h ^ 2) (x ℓ ^ 2)] at h3
  rw [← Finset.sum_mul] at h2
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (frobNorm_nonneg (1 : Matrix (Fin d) (Fin d) ℂ)))
    (abs_nonneg a)
  refine h4.trans (le_of_eq ?_)
  ring

/-! ## Section 5 (`SDC8`, `SDC9`). The density of the block field near its mode -/

/-- **`SDC8` (`stapled_integratedSlice_isMin_nonpos`).** THE MINIMUM IS AT MOST ZERO: Wilson's
    mean of the stapled kernel integrates to `1` over the coarse fields, so its largest value
    is at least `1`, and the integrated slice at a global minimiser is at most `0`. -/
theorem stapled_integratedSlice_isMin_nonpos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) {V₀ : Link4D Nc → G}
    (hV₀ : ∀ V : Link4D Nc → G,
      -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀)) ≤
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V))) :
    -Real.log (ymExpect4D G s β Nf
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀)) ≤ 0 := by
  have hpos := ymExpect4D_stapledBlockKer_pos G (Nc := Nc) (Nf := Nf) hs a β
  have hle : ∀ V : Link4D Nc → G,
      ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) ≤
        ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀) := by
    intro V
    have h := hV₀ V
    exact (Real.log_le_log_iff (hpos V) (hpos V₀)).mp (by linarith)
  have hint := integrable_continuous_linkHaar4D G
    (continuous_ymExpect4D_stapledBlockKer G (Nc := Nc) (Nf := Nf) hs a β)
  have h := integral_mono hint (integrable_const
    (ymExpect4D G s β Nf (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀))) hle
  rw [integral_ymExpect4D_stapledBlockKer G hs a β, integral_const, probReal_univ,
    one_smul] at h
  have h1 := Real.log_nonneg h
  linarith

/-- **`SDC9` (`exists_isMin_stapled_integratedSlice_oneParam_density_ge_contact`).** THE
    DENSITY OF THE BLOCK FIELD NEAR ITS MODE, WITH NO HYPOTHESIS: at every coupling there is a
    coarse field `V₀` such that, for every family `γ (p + h) = γ p γ h` of turn fields with
    `‖ρ(γ h ℓ) − 1‖ ≤ |h| x_ℓ`, Wilson's mean of the stapled kernel at `V₀ γ t` is at least
    `exp (−|a| ‖1‖ (Σ_ℓ x_ℓ²) t² / 2)` at every `t`. -/
theorem exists_isMin_stapled_integratedSlice_oneParam_density_ge_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) :
    ∃ V₀ : Link4D Nc → G,
      ∀ (γ : ℝ → Link4D Nc → G) (x : Link4D Nc → ℝ),
        (∀ p h : ℝ, γ (p + h) = γ p * γ h) →
        (∀ (h : ℝ) (ℓ : Link4D Nc), frobNorm (R.ρ (γ h ℓ) - 1) ≤ |h| * x ℓ) →
        ∀ t : ℝ,
          Real.exp (-(|a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) *
              ∑ ℓ : Link4D Nc, x ℓ ^ 2) * t ^ 2 / 2)) ≤
            ymExpect4D G (charPlaq G R) β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
                (V₀ * γ t)) := by
  obtain ⟨V₀, hmin, hrise⟩ :=
    exists_isMin_stapled_integratedSlice_oneParam_rise_le_contact G R (Nc := Nc) (Nf := Nf) a β
  refine ⟨V₀, fun γ x hγ hx t ↦ ?_⟩
  have h0 := stapled_integratedSlice_isMin_nonpos G (continuous_charPlaq G R) a β hmin
  have h1 := hrise γ x hγ hx t
  refine (Real.le_log_iff_exp_le
    (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) (continuous_charPlaq G R) a β (V₀ * γ t))).mp ?_
  linarith

/-! ## Section 6 (`SDC10`). One link, at every state of the others -/

/-- **`SDC10` (`exists_isMin_stapled_integratedSlice_link`).** A MINIMISER IN ONE LINK: at
    every coarse field and every coarse link, the integrated slice as a function of the value
    of that link, the other links held, has a minimiser. -/
theorem exists_isMin_stapled_integratedSlice_link
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) (ℓ₀ : Link4D Nc) :
    ∃ g₀ : G, ∀ g : G,
      -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (Function.update V ℓ₀ g₀))) ≤
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
            (Function.update V ℓ₀ g))) := by
  have hupd : Continuous fun g : G ↦ Function.update V ℓ₀ g :=
    continuous_const.update ℓ₀ continuous_id
  have hcomp : Continuous fun g : G ↦ ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ₀ g)) :=
    (continuous_ymExpect4D_stapledBlockKer G (Nc := Nc) (Nf := Nf) hs a β).comp hupd
  have hF : Continuous fun g : G ↦ -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ₀ g))) :=
    (hcomp.log fun g ↦
      (ymExpect4D_stapledBlockKer_pos G (Nf := Nf) hs a β (Function.update V ℓ₀ g)).ne').neg
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  exact ⟨g₀, fun g ↦ isMinOn_iff.mp hg₀ g (Set.mem_univ g)⟩

/-- **`SDC10` (`stapled_integratedSlice_link_secondDifference_le_contact`).** THE CONTACT
    CEILING IN ONE LINK: with the other coarse links held, the second difference of the
    integrated slice between the values `g w`, `g w⁻¹` and `g` of one link is at most
    `|a| ‖1‖ ‖ρ(w) − 1‖²`, at every coupling. -/
theorem stapled_integratedSlice_link_secondDifference_le_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (V : Link4D Nc → G) (ℓ₀ : Link4D Nc) (g w : G) :
    -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
            (Function.update V ℓ₀ (g * w)))) +
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
            (Function.update V ℓ₀ (g * w⁻¹)))) -
        2 * -Real.log (ymExpect4D G (charPlaq G R) β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
            (Function.update V ℓ₀ g))) ≤
      |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * frobNorm (R.ρ w - 1) ^ 2) := by
  have e1 : ∀ u : G,
      Function.update V ℓ₀ g * Pi.mulSingle ℓ₀ u = Function.update V ℓ₀ (g * u) := by
    intro u
    funext ℓ
    by_cases h : ℓ = ℓ₀
    · rw [h, Pi.mul_apply, Function.update_self, Function.update_self, Pi.mulSingle_eq_same]
    · rw [Pi.mul_apply, Function.update_of_ne h, Function.update_of_ne h,
        Pi.mulSingle_eq_of_ne h, mul_one]
  have e2 : (Pi.mulSingle ℓ₀ w : Link4D Nc → G)⁻¹ = Pi.mulSingle ℓ₀ w⁻¹ := by
    funext ℓ
    by_cases h : ℓ = ℓ₀
    · rw [h, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.inv_apply, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, inv_one]
  have e3 : ∑ ℓ : Link4D Nc,
        frobNorm (R.ρ ((Pi.mulSingle ℓ₀ w : Link4D Nc → G) ℓ) - 1) ^ 2 =
      frobNorm (R.ρ w - 1) ^ 2 := by
    rw [Finset.sum_eq_single ℓ₀]
    · rw [Pi.mulSingle_eq_same]
    · intro b _ hb
      simp [Pi.mulSingle_eq_of_ne hb, R.ρ_one, frobNorm_zero]
    · intro h
      exact absurd (Finset.mem_univ ℓ₀) h
  have h := stapled_integratedSlice_secondDifference_le_contact G R (Nf := Nf) a β
    (Function.update V ℓ₀ g) (Pi.mulSingle ℓ₀ w)
  rw [e2, e1 w, e1 w⁻¹, e3] at h
  exact h

/-- **`SDC10` (`exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_of_ceiling`).** ONE
    LINK, FROM A CEILING: if, the other coarse links held at `V`, the second difference of the
    integrated slice in the link `ℓ₀` along `γ h`, `(γ h)⁻¹` is at most `κ₀ h²` at every value
    of the link for `|h| ≤ h₀`, then from a minimiser `g₀` of that link the rise along `γ` is
    at most `κ₀ t² / 2` at every `t`. -/
theorem exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_of_ceiling
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) (ℓ₀ : Link4D Nc)
    {γ : ℝ → G} (hγ : ∀ p h : ℝ, γ (p + h) = γ p * γ h) {κ₀ h₀ : ℝ} (hh₀ : 0 < h₀)
    (hceil : ∀ (g : G) (h : ℝ), |h| ≤ h₀ →
      -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ₀ (g * γ h)))) +
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ₀ (g * (γ h)⁻¹)))) -
          2 * -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ₀ g))) ≤ κ₀ * h ^ 2) :
    ∃ g₀ : G,
      (∀ g : G,
        -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ₀ g₀))) ≤
          -Real.log (ymExpect4D G s β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
              (Function.update V ℓ₀ g)))) ∧
      ∀ t : ℝ,
        -Real.log (ymExpect4D G s β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
                (Function.update V ℓ₀ (g₀ * γ t)))) -
            -Real.log (ymExpect4D G s β Nf
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U
                (Function.update V ℓ₀ g₀))) ≤ κ₀ * t ^ 2 / 2 := by
  obtain ⟨g₀, hg₀⟩ := exists_isMin_stapled_integratedSlice_link G (Nf := Nf) hs a β V ℓ₀
  refine ⟨g₀, hg₀, fun t ↦ ?_⟩
  exact oneParam_rise_le
    (F := fun g : G ↦ -Real.log (ymExpect4D G s β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ₀ g))))
    (v := g₀) hγ hh₀ hceil (fun h _ ↦ hg₀ (g₀ * (γ h)⁻¹)) t

/-- **`SDC10` (`exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_contact`).** ONE
    LINK, WITH NO HYPOTHESIS: at every coupling, every coarse field `V` and every coarse link
    `ℓ₀` there is a value `g₀` of the link, a minimiser with the other links held, such that
    for every one-parameter family `γ` of the group with `‖ρ(γ h) − 1‖ ≤ |h| x` the rise at
    `g₀ γ t` is at most `|a| ‖1‖ x² t² / 2`. -/
theorem exists_isMin_stapled_integratedSlice_link_oneParam_rise_le_contact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (a β : ℝ) (V : Link4D Nc → G) (ℓ₀ : Link4D Nc) :
    ∃ g₀ : G,
      (∀ g : G,
        -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
              (Function.update V ℓ₀ g₀))) ≤
          -Real.log (ymExpect4D G (charPlaq G R) β Nf
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
              (Function.update V ℓ₀ g)))) ∧
      ∀ (γ : ℝ → G) (x : ℝ), (∀ p h : ℝ, γ (p + h) = γ p * γ h) →
        (∀ h : ℝ, frobNorm (R.ρ (γ h) - 1) ≤ |h| * x) →
        ∀ t : ℝ,
          -Real.log (ymExpect4D G (charPlaq G R) β Nf
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
                  (Function.update V ℓ₀ (g₀ * γ t)))) -
              -Real.log (ymExpect4D G (charPlaq G R) β Nf
                (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
                  (Function.update V ℓ₀ g₀))) ≤
            |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * x ^ 2) * t ^ 2 / 2 := by
  obtain ⟨g₀, hg₀⟩ := exists_isMin_stapled_integratedSlice_link G (Nf := Nf)
    (continuous_charPlaq G R) a β V ℓ₀
  refine ⟨g₀, hg₀, fun γ x hγ hx t ↦ ?_⟩
  refine oneParam_rise_le
    (F := fun g : G ↦ -Real.log (ymExpect4D G (charPlaq G R) β Nf
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) (charPlaq G R) a U
        (Function.update V ℓ₀ g))))
    (v := g₀) hγ (κ := |a| * (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) * x ^ 2)) (h₀ := 1)
    one_pos ?_ (fun h _ ↦ hg₀ (g₀ * (γ h)⁻¹)) t
  intro g h _
  have h1 := stapled_integratedSlice_link_secondDifference_le_contact G R (Nf := Nf) a β
    V ℓ₀ g (γ h)
  refine h1.trans ?_
  have h3 := pow_le_pow_left₀ (frobNorm_nonneg (R.ρ (γ h) - 1)) (hx h) 2
  rw [mul_pow, sq_abs] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 (frobNorm_nonneg (1 : Matrix (Fin d) (Fin d) ℂ)))
    (abs_nonneg a)
  refine h4.trans (le_of_eq ?_)
  ring

end

end Aperanton.SecondDifferenceCeilingAtAMinimumBoundsTheRise4D
