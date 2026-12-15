/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# Six groups of statements on shells, polymers, slabs, traces, twists and correlations

Momentum shells in four and five dimensions; polymer sums free of zeros; the cancellation of the
meeting pairs of paths in the determinant of two slabs; the traces of the powers of a positive
symmetric matrix; the action of a twisted plane; the bound on a gap from a correlation that
survives.

Every statement of this module is proved from Mathlib alone. Namespace
`Aperanton.RemainingPillarsProved4D`.

**1. Momentum shells** (`radialShellIntegral`, `radialShellIntegral_4D`,
`radialShellIntegral_ge_five`, `fiveD_shells_summable_and_tsum`, `u1_quartic_shift_telescopes`,
`fourD_oneLoop_shift_exact`). The shell integral `∫ k in Λ / b .. Λ` of `k⁻¹` (`D = 4`) or
`k ^ (D - 5)` (`D ≠ 4`). In `D = 4` it is `log b` for every `Λ > 0`, `b > 1`. For `D ≥ 5` it is
`Λ ^ (D - 4) (1 - b ^ (-(D - 4))) / (D - 4)`. In `D = 5` the shells of `Λ₀ / b ^ n` sum to
`Λ₀`. The series `(1 / 4) (1 - b ^ (-4)) b ^ (-4 k)` sums to `1 / 4`. With the shell
`(1 / (8 π ^ 2)) log b` of four dimensions:
`(-4 c_R + c_R / 3) · shell = -(11 / (24 π ^ 2)) c_R log b`.

**2. Polymer sums** (`IsCompatSet`, `polymerZ`, `closedNbr`, `polymerZ_empty`,
`polymerZ_deletion_contraction`, `polymerZ_sdiff_norm_le`,
`dobrushin_cluster_expansion_zero_free`, `kotecky_preiss_exponential_bounds`). For a symmetric
reflexive incompatibility relation, complex activities `z` and
`Ξ(Λ) = ∑ I ⊆ Λ compatible, ∏ γ ∈ I, z γ`: `Ξ(∅) = 1`;
`Ξ(Λ) = Ξ(Λ \ {γ}) + z γ · Ξ(Λ \ N[γ])` for `γ ∈ Λ`. If `0 ≤ p γ < 1` and
`‖z γ‖ ≤ p γ ∏ γ' ∈ N(γ) \ {γ}, (1 - p γ')` on `Λ₀`, then for every `Λ ⊆ Λ₀`: `Ξ(Λ) ≠ 0`,
`‖Ξ(Λ \ {γ})‖ ≤ (1 - p γ)⁻¹ ‖Ξ(Λ)‖`, `‖Ξ(Λ)‖ ≤ (1 + p γ) ‖Ξ(Λ \ {γ})‖` and
`∏ γ ∈ Λ, (1 - p γ) ≤ ‖Ξ(Λ)‖ ≤ ∏ γ ∈ Λ, (1 + p γ)`. If `a γ > 0` and
`‖z γ‖ ≤ (1 - e ^ (-a γ)) e ^ (-∑ γ' ∈ N(γ) \ {γ}, a γ')` on `Λ₀`, then for every `Λ ⊆ Λ₀`:
`Ξ(Λ) ≠ 0` and `e ^ (-∑ γ ∈ Λ, a γ) ≤ ‖Ξ(Λ)‖ ≤ e ^ (∑ γ ∈ Λ, a γ)`.

**3. The determinant of two slabs** (`pathVtx`, `pathVtx_zero`, `pathVtx_interior`,
`pathVtx_last`, `pathWeight`, `slabWeight`, `Coalesces`, `firstMeet`, `firstMeet_eq`,
`firstMeet_le`, `tailSwap`, `tailSwap_coalesces_iff`, `firstMeet_tailSwap`,
`tailSwap_of_coalesces`, `tailSwap_of_not_coalesces`, `tailSwap_involutive`,
`pathVtx_tailSwap_fst_low`, `pathVtx_tailSwap_snd_low`, `pathVtx_tailSwap_fst_high`,
`pathVtx_tailSwap_snd_high`, `pathWeight_tailSwap`, `nonCoalWeight`,
`slab_det_eq_nonCoal_diff`, `slab_det_le_of_nonCoal_share`). On a finite set `X` with a
one-step kernel `K`, the slab weight
`w x z` of `m + 1` steps is the sum over the `m` interior points of the product of the steps.
Exchanging the tails of two paths after their first common interior point is an involution of
the pairs that meet, and it carries the weight of the pair `(x → z, u → v)` to the weight of the
pair `(x → v, u → z)`. Hence `w x z · w u v - w x v · w u z` is the weight of the pairs
`(x → z, u → v)` that never meet minus the weight of the pairs `(x → v, u → z)` that never meet.
For `K ≥ 0`: if the pairs that never meet weigh at most `η` times the product of the two slab
weights, then `|w x z · w u v - w x v · w u z| ≤ η (w x z · w u v + w x v · w u z)`.

**4. The traces of the powers of a symmetric matrix** (`transpose_pow_of_symm`,
`matrix_pow_pos_of_pos`, `history_C1_log_convex`, `history_C2_even_defect_nonneg`,
`history_C3_to_C7_multi_equilibrium`). For a real
symmetric `M` on a finite set: every power of `M` is symmetric;
`tr (M ^ (a + b)) ^ 2 ≤ tr (M ^ (2 a)) · tr (M ^ (2 b))`;
`((M ^ (2 s)) x y) ^ 2 ≤ (M ^ (2 s)) x x · (M ^ (2 s)) y y` and
`tr (M ^ (4 s)) ≤ tr (M ^ (2 s)) ^ 2`. If every entry of `M` is positive and the set is not
empty, every entry of every power `M ^ (n + 1)` is positive, and, with `Z n = tr (M ^ n)`,
there are a real `L` and a real `d ≥ 1` such that `p n = Z n e ^ (-n L)` and
`D n = 2 log Z n - log Z (2 n)` have: `p (2 (m + 1))` falls with `m`, is at least `d` and tends
to `d`; `log p t = ∑ j < k, D (2 ^ j t) / 2 ^ (j + 1) + log p (2 ^ k t) / 2 ^ k` for
`t = 2 (m + 1)` and every `k`; `p (2 t) - d ≤ (p t - d) ^ 2`; and
`D t = log d + 2 log (1 + (p t - d) / d) - log (1 + (p (2 t) - d) / d)`. Here `e ^ L` is the
largest absolute value of an eigenvalue of `M` and `d` is the number of eigenvalues of that
absolute value.

**5. Twisted planes** (`one_sub_cos_ge_two_div_pi_sq`, `u1_timeTwist_plane_action_ge`,
`u1_timeTwist_4D_cubic_action_ge_two`, `su2J1`, `su2J2`, `su2J1_unitary_and_det`,
`su2J2_unitary_and_det`, `su2J1_su2J2_commutator`, `su2TwistEater`, `su2TwistedPlaq`,
`su2_twistEater_zero_action`). For `|φ| ≤ π`: `(2 / π ^ 2) φ ^ 2 ≤ 1 - cos φ`. Angles `ψ p` on
the `N₀ × N₁` squares of a plane with `|ψ p| ≤ π` and sum `π` modulo `2 π` have
`∑ (1 - cos ψ p) ≥ 2 / (N₀ N₁)`; on the `N ^ 2` parallel planes of a box of side `N` the sum
over all of them is at least `2`. The matrices `J₁ = [[0, i], [i, 0]]`, `J₂ = [[0, 1], [-1, 0]]`
are unitary of determinant one with `J₁ J₂ J₁ᴴ J₂ᴴ = -1`; the field equal to `J₁` on the steps
of direction `0` leaving the layer `x₀ = 0`, to `J₂` on the steps of direction `1` leaving the
layer `x₁ = 0`, and to `1` elsewhere has every twisted square equal to `1` on a box with
`N₀, N₁ ≥ 2`, and the sum of `1 - (1 / 2) Re tr` over its squares is `0`.

**6. A gap from a correlation that survives, and the fourth cumulant of a Gaussian**
(`os_gap_upper_bound_of_surviving_correlation`, `abs_pow_mul_exp_neg_sq_le`,
`integrable_pow_mul_exp_neg_sq`, `tendsto_pow_mul_exp_neg_sq_zero`,
`centered_gaussian_ursell4_eq_zero`). In a real inner product space: if
`ε ≤ ⟨ψ, Pψ⟩ ≤ e ^ (-Δ t) ‖ψ‖ ^ 2` with `ε, t > 0` and `‖ψ‖ ^ 2 ≤ B`, then `ψ ≠ 0`, `B > 0` and
`Δ ≤ log (B / ε) / t`. For `a > 0`, with `Z₀ = ∫ e ^ (-a x ^ 2)`: `Z₀ > 0`, the second moment
of the normalised density is `1 / (2 a)`, the fourth is `3 / (4 a ^ 2)`, and the fourth minus
three times the square of the second is `0`.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.induction false
set_option linter.unusedDecidableInType false


namespace Aperanton.RemainingPillarsProved4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ## Pillar 1 (`RP1`). Exact `D`-dimensional momentum-shell integral & kill switches -/

section MomentumShellAndKillSwitches

/-- Radial `D`-dimensional momentum-shell integral `∫_{Λ/b}^{Λ} k^{D - 5} dk` (`D ≥ 4`). -/
def radialShellIntegral (D : ℕ) (Λ b : ℝ) : ℝ := ∫ k in (Λ / b)..Λ, if D = 4 then k⁻¹ else k ^ (D - 5)

/-- **4D Marginal Scale Invariance (`radialShellIntegral_4D`).** In `D = 4`, the momentum-shell integral `∫_{Λ/b}^{Λ} k⁻¹ dk = log b` is strictly independent of the UV cutoff `Λ > 0`. -/
theorem radialShellIntegral_4D {Λ b : ℝ} (hΛ : 0 < Λ) (hb : 1 < b) : radialShellIntegral 4 Λ b = Real.log b := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlo : 0 < Λ / b := div_pos hΛ hb0
  have hle : Λ / b ≤ Λ := (div_le_iff₀ hb0).mpr (by nlinarith)
  have hderiv : ∀ x ∈ Set.uIcc (Λ / b) Λ, HasDerivAt Real.log x⁻¹ x
  intro x hx
  rw [Set.uIcc_of_le hle] at hx
  exact Real.hasDerivAt_log (lt_of_lt_of_le hlo hx.1).ne'
  have hint : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (Λ / b) Λ
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hle]
  exact continuousOn_inv₀.mono fun x hx ↦ (lt_of_lt_of_le hlo hx.1).ne'
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold radialShellIntegral
  simp only [↓reduceIte]
  rw [hval, Real.log_div hΛ.ne' hb0.ne']
  ring

/-- **Higher-Dimensional Shell Formula (`radialShellIntegral_ge_five`).** For every `D ≥ 5`, `∫_{Λ/b}^{Λ} k^{D - 5} dk = Λ^{D - 4} * (1 - b^{-(D - 4)}) / (D - 4)`, which scales strictly as a positive power of the cutoff `Λ`. -/
theorem radialShellIntegral_ge_five {D : ℕ} (hD : 5 ≤ D) {Λ b : ℝ} (hb : 1 < b) : radialShellIntegral D Λ b = Λ ^ (D - 4) * (1 - (b⁻¹) ^ (D - 4)) / ((D - 4 : ℕ) : ℝ) := by
  have hne4 : D ≠ 4
  omega
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set m : ℕ := D - 5
  have hm1 : m + 1 = D - 4
  omega
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let F : ℝ → ℝ := fun k ↦ k ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  have hderiv : ∀ x ∈ Set.uIcc (Λ / b) Λ, HasDerivAt F (x ^ m) x
  intro x _
  have h1 : HasDerivAt (fun k : ℝ ↦ k ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x
  simpa [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) x
  refine (h1.div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
  field_simp [hm1_pos.ne']
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ m) volume (Λ / b) Λ := (continuous_pow m).intervalIntegrable _ _
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold radialShellIntegral
  simp only [hne4, ↓reduceIte]
  change ∫ k in (Λ / b)..Λ, k ^ m = _
  rw [hval, ← hm1]
  dsimp [F]
  rw [div_pow, div_eq_mul_inv (Λ ^ (m + 1)) (b ^ (m + 1)), ← inv_pow]
  field_simp [hm1_pos.ne']

/-- **5D Kill Switch (`fiveD_shells_summable_and_tsum`).** In `D = 5`, summing the radial momentum-shell integrals over ALL IR blocking scales `Λ_n = Λ₀ / bⁿ` (`n = 0, 1, 2, ...`) converges to the finite constant `Λ₀`—the 1-loop anti-screening shift shuts off geometrically in the IR instead of growing as `n * log b`. -/
theorem fiveD_shells_summable_and_tsum {Λ₀ b : ℝ} (_hΛ₀ : 0 < Λ₀) (hb : 1 < b) : HasSum (fun n : ℕ ↦ radialShellIntegral 5 (Λ₀ / b ^ n) b) Λ₀ := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hbinv_nn : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
  have hbinv_lt : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hterm : ∀ n : ℕ, radialShellIntegral 5 (Λ₀ / b ^ n) b = (Λ₀ * (1 - b⁻¹)) * (b⁻¹) ^ n
  intro n
  rw [radialShellIntegral_ge_five (by norm_num : 5 ≤ 5) hb]
  norm_num
  rw [div_eq_mul_inv]
  ring
  simp_rw [hterm]
  have hgeo := (hasSum_geometric_of_lt_one hbinv_nn hbinv_lt).mul_left (Λ₀ * (1 - b⁻¹))
  have hval : Λ₀ * (1 - b⁻¹) * (1 - b⁻¹)⁻¹ = Λ₀
  have hne : 1 - b⁻¹ ≠ 0
  linarith
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rwa [hval] at hgeo

/-- **4D `U(1)` Kill Switch (`u1_quartic_shift_telescopes`).** In 4D compact `U(1)`, the dimension-8 quartic shift at RG step `k` is `(1/4)(1 - b⁻⁴) b⁻⁴ᵏ`, whose sum over ALL scales `k = 0, 1, 2, ...` telescopes to `1/4`. -/
theorem u1_quartic_shift_telescopes {b : ℝ} (hb : 1 < b) : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 - (b⁻¹) ^ 4) * ((b⁻¹) ^ 4) ^ k) (1 / 4 : ℝ) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hr_nn : 0 ≤ (b⁻¹) ^ 4 := pow_nonneg (inv_nonneg.mpr hb0.le) 4
  have hr_lt : (b⁻¹) ^ 4 < 1 := pow_lt_one₀ (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb) (by norm_num)
  have hgeo := (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left ((1 / 4 : ℝ) * (1 - (b⁻¹) ^ 4))
  have hval : (1 / 4 : ℝ) * (1 - (b⁻¹) ^ 4) * (1 - (b⁻¹) ^ 4)⁻¹ = 1 / 4
  have hne : 1 - (b⁻¹) ^ 4 ≠ 0
  linarith
  rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rwa [hval] at hgeo

/-- **Exact 4D 1-Loop Shift from the 4D Shell Integral (`fourD_oneLoop_shift_exact`).** Combining the exact 4D spherical factor `Vol(S³)/(2π)⁴ = 1/(8π²)` with `radialShellIntegral 4`, spin-1 paramagnetic anti-screening (`-4 c_R`) and 2 net adjoint orbital scalars (`+c_R/3`) produce `-(11 / (24 π²)) c_R log b` for every `Λ > 0`, `b > 1`. -/
theorem fourD_oneLoop_shift_exact {c_R Λ b : ℝ} (hΛ : 0 < Λ) (hb : 1 < b) : let shell4D : ℝ := (1 / (8 * Real.pi ^ 2)) * radialShellIntegral 4 Λ b; (-(4 : ℝ) * c_R + (1 / 3 : ℝ) * c_R) * shell4D = -(11 / (24 * Real.pi ^ 2)) * c_R * Real.log b := by
  intro shell4D
  dsimp [shell4D]
  rw [radialShellIntegral_4D hΛ hb]
  ring
end MomentumShellAndKillSwitches

/-! ## Pillar 2 (`RP2`). Complex Kotecký–Preiss / Dobrushin cluster expansion -/

section ClusterExpansion
variable {Γ : Type*} [DecidableEq Γ]

/-- A finite set of polymers `I` is mutually compatible (independent) if no two distinct polymers in `I` are incompatible. -/
def IsCompatSet (incompat : Γ → Γ → Prop) [DecidableRel incompat] (I : Finset Γ) : Prop := ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ incompat x y
instance instDecidablePredIsCompatSet (incompat : Γ → Γ → Prop) [DecidableRel incompat] : DecidablePred (IsCompatSet incompat) := by
  intro I
  unfold IsCompatSet
  infer_instance

/-- Complex polymer partition function `Ξ(Λ) = ∑_{I ⊆ Λ compat} ∏_{γ ∈ I} z(γ)`. -/
def polymerZ (incompat : Γ → Γ → Prop) [DecidableRel incompat] (z : Γ → ℂ) (Λ : Finset Γ) : ℂ := ∑ I ∈ Λ.powerset.filter (IsCompatSet incompat), ∏ γ ∈ I, z γ

/-- Closed incompatibility neighborhood of `γ` inside `Λ`. -/
def closedNbr (incompat : Γ → Γ → Prop) [DecidableRel incompat] (γ : Γ) (Λ : Finset Γ) : Finset Γ := Λ.filter (fun γ' ↦ incompat γ γ')

/-- Exact empty-set partition function `Ξ(∅) = 1`. -/
theorem polymerZ_empty (incompat : Γ → Γ → Prop) [DecidableRel incompat] (z : Γ → ℂ) : polymerZ incompat z ∅ = 1 := by
  unfold polymerZ
  have h : (∅ : Finset Γ).powerset.filter (IsCompatSet incompat) = {∅}
  ext I
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  subst h
  intro x hx
  exact absurd hx (Finset.notMem_empty x)
  rw [h, Finset.sum_singleton, Finset.prod_empty]

/-- **Exact Deletion-Contraction Identity (`polymerZ_deletion_contraction`).** For any symmetric reflexive incompatibility relation and any `γ ∈ Λ`, `Ξ(Λ) = Ξ(Λ \ {γ}) + z(γ) * Ξ(Λ \ N[γ])`. -/
theorem polymerZ_deletion_contraction (incompat : Γ → Γ → Prop) [DecidableRel incompat] (hsym : ∀ x y, incompat x y → incompat y x) (hrefl : ∀ x, incompat x x) (z : Γ → ℂ) {Λ : Finset Γ} {γ : Γ} (hγ : γ ∈ Λ) : polymerZ incompat z Λ = polymerZ incompat z (Λ.erase γ) + z γ * polymerZ incompat z (Λ \ closedNbr incompat γ Λ) := by
  let S := Λ.powerset.filter (IsCompatSet incompat)
  let S₀ := (Λ.erase γ).powerset.filter (IsCompatSet incompat)
  let T := (Λ \ closedNbr incompat γ Λ).powerset.filter (IsCompatSet incompat)
  let S₁ := T.image (insert γ)
  have hS_union : S = S₀ ∪ S₁
  ext I
  simp only [S, S₀, S₁, T, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  rintro ⟨hI_sub, hI_c⟩
  by_cases hγI : γ ∈ I
  right
  refine ⟨I.erase γ, ⟨?_, ?_⟩, Finset.insert_erase hγI⟩
  intro y hy
  have hyI : y ∈ I := Finset.mem_of_mem_erase hy
  have hne : y ≠ γ := Finset.ne_of_mem_erase hy
  rw [Finset.mem_sdiff, closedNbr, Finset.mem_filter]
  refine ⟨hI_sub hyI, fun hc ↦ hI_c γ hγI y hyI hne.symm hc.2⟩
  intro x hx y hy hxy
  exact hI_c x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  left
  refine ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hγI (heq ▸ hy), hI_sub hy⟩, hI_c⟩
  rintro (⟨hsub, hc⟩ | ⟨J, ⟨hJsub, hJc⟩, rfl⟩)
  exact ⟨hsub.trans (Finset.erase_subset γ Λ), hc⟩
  refine ⟨Finset.insert_subset_iff.mpr ⟨hγ, hJsub.trans Finset.sdiff_subset⟩, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxJ <;> rcases Finset.mem_insert.mp hy with rfl | hyJ
  exact absurd rfl hxy
  have h := Finset.mem_sdiff.mp (hJsub hyJ)
  intro hc
  exact h.2 (Finset.mem_filter.mpr ⟨h.1, hc⟩)
  have h := Finset.mem_sdiff.mp (hJsub hxJ)
  intro hc
  exact h.2 (Finset.mem_filter.mpr ⟨h.1, hsym x y hc⟩)
  exact hJc x hxJ y hyJ hxy
  have hdisj : Disjoint S₀ S₁
  rw [Finset.disjoint_left]
  intro I hI0 hI1
  simp only [S₀, Finset.mem_filter, Finset.mem_powerset] at hI0
  simp only [S₁, Finset.mem_image] at hI1
  rcases hI1 with ⟨J, _, rfl⟩
  exact (Finset.mem_erase.mp (hI0.1 (Finset.mem_insert_self γ J))).1 rfl
  have hγ_not_mem : ∀ J ∈ T, γ ∉ J
  intro J hJ hγJ
  simp only [T, Finset.mem_filter, Finset.mem_powerset] at hJ
  have h := Finset.mem_sdiff.mp (hJ.1 hγJ)
  exact h.2 (Finset.mem_filter.mpr ⟨hγ, hrefl γ⟩)
  have hinj : Set.InjOn (insert γ) (T : Set (Finset Γ))
  intro J₁ hJ₁ J₂ hJ₂ heq
  have h1 := congrArg (fun K ↦ K.erase γ) heq
  rwa [Finset.erase_insert (hγ_not_mem J₁ hJ₁), Finset.erase_insert (hγ_not_mem J₂ hJ₂)] at h1
  unfold polymerZ
  change ∑ I ∈ S, ∏ x ∈ I, z x = (∑ I ∈ S₀, ∏ x ∈ I, z x) + z γ * ∑ J ∈ T, ∏ x ∈ J, z x
  rw [hS_union, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Finset.prod_insert (hγ_not_mem J hJ)]

/-- Helper: telescoping ratio bound when deleting a subset `D ⊆ A`. -/
lemma polymerZ_sdiff_norm_le (incompat : Γ → Γ → Prop) [DecidableRel incompat] (z : Γ → ℂ) (p : Γ → ℝ) (hp1 : ∀ γ, p γ < 1) {A : Finset Γ} (hstep : ∀ B ⊆ A, ∀ x ∈ B, ‖polymerZ incompat z (B.erase x)‖ ≤ (1 - p x)⁻¹ * ‖polymerZ incompat z B‖) {D : Finset Γ} (hDA : D ⊆ A) : ‖polymerZ incompat z (A \ D)‖ ≤ (∏ x ∈ D, (1 - p x)⁻¹) * ‖polymerZ incompat z A‖ := by
  induction' D using Finset.induction_on with x D' hxD' ih
  simp
  have hD'A : D' ⊆ A := (Finset.subset_insert x D').trans hDA
  have hxA : x ∈ A := hDA (Finset.mem_insert_self x D')
  have hxAD' : x ∈ A \ D' := Finset.mem_sdiff.mpr ⟨hxA, hxD'⟩
  have h1 := hstep (A \ D') Finset.sdiff_subset x hxAD'
  have h2 := ih hD'A
  have hpos : 0 ≤ (1 - p x)⁻¹ := inv_nonneg.mpr (by linarith [hp1 x])
  have heq : A \ insert x D' = (A \ D').erase x
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  tauto
  rw [heq, Finset.prod_insert hxD', mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hpos)

/-- **Pillar 2a (`dobrushin_cluster_expansion_zero_free`).** Under the Dobrushin / Fernández–Procacci complex activity condition `‖z γ‖ ≤ p γ * ∏_{γ' ∈ N(γ)} (1 - p γ')` (`0 ≤ p γ < 1`) on `Λ₀`: for EVERY subset `Λ ⊆ Λ₀`, `polymerZ incompat z Λ ≠ 0`, and `∏_{γ ∈ Λ} (1 - p γ) ≤ ‖polymerZ incompat z Λ‖ ≤ ∏_{γ ∈ Λ} (1 + p γ)`. -/
theorem dobrushin_cluster_expansion_zero_free (incompat : Γ → Γ → Prop) [DecidableRel incompat] (hsym : ∀ x y, incompat x y → incompat y x) (hrefl : ∀ x, incompat x x) (z : Γ → ℂ) (p : Γ → ℝ) (Λ₀ : Finset Γ) (hp0 : ∀ γ, 0 ≤ p γ) (hp1 : ∀ γ, p γ < 1) (hcond : ∀ γ ∈ Λ₀, ‖z γ‖ ≤ p γ * ∏ γ' ∈ (Λ₀.erase γ).filter (fun γ' ↦ incompat γ γ'), (1 - p γ')) : ∀ Λ ⊆ Λ₀, polymerZ incompat z Λ ≠ 0 ∧ (∀ γ ∈ Λ, ‖polymerZ incompat z (Λ.erase γ)‖ ≤ (1 - p γ)⁻¹ * ‖polymerZ incompat z Λ‖ ∧ ‖polymerZ incompat z Λ‖ ≤ (1 + p γ) * ‖polymerZ incompat z (Λ.erase γ)‖) ∧ (∏ γ ∈ Λ, (1 - p γ) ≤ ‖polymerZ incompat z Λ‖ ∧ ‖polymerZ incompat z Λ‖ ≤ ∏ γ ∈ Λ, (1 + p γ)) := by
  have hmain : ∀ n : ℕ, ∀ Λ ⊆ Λ₀, Λ.card = n → polymerZ incompat z Λ ≠ 0 ∧ ∀ γ ∈ Λ, ‖polymerZ incompat z (Λ.erase γ)‖ ≤ (1 - p γ)⁻¹ * ‖polymerZ incompat z Λ‖ ∧ ‖polymerZ incompat z Λ‖ ≤ (1 + p γ) * ‖polymerZ incompat z (Λ.erase γ)‖
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro Λ hΛΛ₀ hcard
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  refine ⟨by rw [polymerZ_empty]; exact one_ne_zero, fun γ hγ ↦ absurd hγ (Finset.notMem_empty _)⟩
  have hstep_all : ∀ γ ∈ Λ, ‖polymerZ incompat z (Λ.erase γ)‖ ≤ (1 - p γ)⁻¹ * ‖polymerZ incompat z Λ‖ ∧ ‖polymerZ incompat z Λ‖ ≤ (1 + p γ) * ‖polymerZ incompat z (Λ.erase γ)‖ ∧ polymerZ incompat z Λ ≠ 0
  intro γ hγ
  have herase_card : (Λ.erase γ).card < n
  rw [← hcard]
  exact Finset.card_erase_lt_of_mem hγ
  have hIH_erase : ∀ B ⊆ Λ.erase γ, ∀ x ∈ B, ‖polymerZ incompat z (B.erase x)‖ ≤ (1 - p x)⁻¹ * ‖polymerZ incompat z B‖
  intro B hB x hx
  have hBcard : B.card < n := lt_of_le_of_lt (Finset.card_le_card hB) herase_card
  exact ((ih B.card hBcard B (hB.trans ((Finset.erase_subset γ Λ).trans hΛΛ₀)) rfl).2 x hx).1
  let D : Finset Γ := (Λ.erase γ).filter (fun γ' ↦ incompat γ γ')
  let D₀ : Finset Γ := (Λ₀.erase γ).filter (fun γ' ↦ incompat γ γ')
  have hD_sub_erase : D ⊆ Λ.erase γ := Finset.filter_subset _ _
  have hD_sub_D₀ : D ⊆ D₀
  intro y hy
  simp only [D, D₀, Finset.mem_filter, Finset.mem_erase] at hy ⊢
  exact ⟨⟨hy.1.1, hΛΛ₀ hy.1.2⟩, hy.2⟩
  have hsdiff_eq : Λ \ closedNbr incompat γ Λ = (Λ.erase γ) \ D
  ext y
  simp only [Finset.mem_sdiff, closedNbr, D, Finset.mem_filter, Finset.mem_erase]
  by_cases hy : y = γ
  subst hy
  simp [hrefl]
  tauto
  have hratio := polymerZ_sdiff_norm_le incompat z p hp1 hIH_erase hD_sub_erase
  rw [← hsdiff_eq] at hratio
  have hprod_le : (∏ x ∈ D, (1 - p x)⁻¹) ≤ ∏ x ∈ D₀, (1 - p x)⁻¹
  refine Finset.prod_le_prod_of_subset_of_one_le₀ hD_sub_D₀ (fun x _ ↦ inv_nonneg.mpr (by linarith [hp1 x])) fun x _ _ ↦ ?_
  have h1 : 0 < 1 - p x
  linarith [hp1 x]
  have h2 : 1 - p x ≤ 1
  linarith [hp0 x]
  exact one_le_inv₀ h1 |>.mpr h2
  have hprod_cancel : (∏ x ∈ D₀, (1 - p x)) * (∏ x ∈ D₀, (1 - p x)⁻¹) = 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  have h1 : 1 - p x ≠ 0
  linarith [hp1 x]
  exact mul_inv_cancel₀ h1
  have hz_bound : ‖z γ‖ * ‖polymerZ incompat z (Λ \ closedNbr incompat γ Λ)‖ ≤ p γ * ‖polymerZ incompat z (Λ.erase γ)‖
  have h1 : ‖z γ‖ * (∏ x ∈ D, (1 - p x)⁻¹) ≤ p γ
  refine (calc ‖z γ‖ * (∏ x ∈ D, (1 - p x)⁻¹) ≤ (p γ * ∏ x ∈ D₀, (1 - p x)) * (∏ x ∈ D₀, (1 - p x)⁻¹) := mul_le_mul (hcond γ (hΛΛ₀ hγ)) hprod_le (Finset.prod_nonneg fun x _ ↦ inv_nonneg.mpr (by linarith [hp1 x])) (mul_nonneg (hp0 γ) (Finset.prod_nonneg fun x _ ↦ by linarith [hp1 x]))
      _ = p γ * ((∏ x ∈ D₀, (1 - p x)) * (∏ x ∈ D₀, (1 - p x)⁻¹)) := ?_
      _ = p γ := ?_)
  ring
  rw [hprod_cancel, mul_one]
  refine (calc ‖z γ‖ * ‖polymerZ incompat z (Λ \ closedNbr incompat γ Λ)‖ ≤ ‖z γ‖ * ((∏ x ∈ D, (1 - p x)⁻¹) * ‖polymerZ incompat z (Λ.erase γ)‖) := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ = (‖z γ‖ * ∏ x ∈ D, (1 - p x)⁻¹) * ‖polymerZ incompat z (Λ.erase γ)‖ := ?_
      _ ≤ p γ * ‖polymerZ incompat z (Λ.erase γ)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  ring
  have hdc := polymerZ_deletion_contraction incompat hsym hrefl z hγ
  have hlow : (1 - p γ) * ‖polymerZ incompat z (Λ.erase γ)‖ ≤ ‖polymerZ incompat z Λ‖
  have hrev := norm_sub_norm_le (polymerZ incompat z (Λ.erase γ)) (-(z γ * polymerZ incompat z (Λ \ closedNbr incompat γ Λ)))
  rw [sub_neg_eq_add, ← hdc, norm_neg, norm_mul] at hrev
  linarith
  have hhi : ‖polymerZ incompat z Λ‖ ≤ (1 + p γ) * ‖polymerZ incompat z (Λ.erase γ)‖
  rw [hdc]
  have htri := norm_add_le (polymerZ incompat z (Λ.erase γ)) (z γ * polymerZ incompat z (Λ \ closedNbr incompat γ Λ))
  rw [norm_mul] at htri
  linarith
  have herase_ne : polymerZ incompat z (Λ.erase γ) ≠ 0 := (ih (Λ.erase γ).card herase_card (Λ.erase γ) ((Finset.erase_subset γ Λ).trans hΛΛ₀) rfl).1
  have hpos_p : 0 < 1 - p γ
  linarith [hp1 γ]
  have hΛ_pos : 0 < ‖polymerZ incompat z Λ‖ := lt_of_lt_of_le (mul_pos hpos_p (norm_pos_iff.mpr herase_ne)) hlow
  have hrat_inv : ‖polymerZ incompat z (Λ.erase γ)‖ ≤ (1 - p γ)⁻¹ * ‖polymerZ incompat z Λ‖
  rw [inv_mul_eq_div, le_div_iff₀ hpos_p]
  linarith
  exact ⟨hrat_inv, hhi, norm_pos_iff.mp hΛ_pos⟩
  exact ⟨(hstep_all γ₀ hγ₀).2.2, fun γ hγ ↦ ⟨(hstep_all γ hγ).1, (hstep_all γ hγ).2.1⟩⟩
  intro Λ hΛΛ₀
  obtain ⟨hne, hratios⟩ := hmain Λ.card Λ hΛΛ₀ rfl
  refine ⟨hne, hratios, ?_⟩
  induction' Λ using Finset.induction_on with γ Λ' hγΛ' ih
  simp [polymerZ_empty]
  have hΛ'Λ₀ : Λ' ⊆ Λ₀ := (Finset.subset_insert γ Λ').trans hΛΛ₀
  obtain ⟨hne', hrat'⟩ := hmain Λ'.card Λ' hΛ'Λ₀ rfl
  obtain ⟨hlo', hhi'⟩ := ih hΛ'Λ₀ hne' hrat'
  have hγ_mem : γ ∈ insert γ Λ' := Finset.mem_insert_self γ Λ'
  obtain ⟨hr1, hr2⟩ := hratios γ hγ_mem
  rw [Finset.erase_insert hγΛ'] at hr1 hr2
  have hpos_p : 0 < 1 - p γ
  linarith [hp1 γ]
  have hlow_step : (1 - p γ) * ‖polymerZ incompat z Λ'‖ ≤ ‖polymerZ incompat z (insert γ Λ')‖
  rw [inv_mul_eq_div, le_div_iff₀ hpos_p] at hr1
  linarith
  constructor
  rw [Finset.prod_insert hγΛ']
  exact (mul_le_mul_of_nonneg_left hlo' hpos_p.le).trans hlow_step
  rw [Finset.prod_insert hγΛ']
  exact hr2.trans (mul_le_mul_of_nonneg_left hhi' (by linarith [hp0 γ]))

/-- **Pillar 2b (`kotecky_preiss_exponential_bounds`).** Exponential Kotecký–Preiss corollary: if `a : Γ → ℝ` satisfies `0 < a γ` and `‖z γ‖ ≤ (1 - exp (-a γ)) * exp (-∑_{γ' ∈ N(γ)} a γ')` on `Λ₀`, then `polymerZ ≠ 0` and `exp (-∑_{γ ∈ Λ} a γ) ≤ ‖polymerZ z Λ‖ ≤ exp (∑_{γ ∈ Λ} a γ)` for every `Λ ⊆ Λ₀`. -/
theorem kotecky_preiss_exponential_bounds (incompat : Γ → Γ → Prop) [DecidableRel incompat] (hsym : ∀ x y, incompat x y → incompat y x) (hrefl : ∀ x, incompat x x) (z : Γ → ℂ) (a : Γ → ℝ) (Λ₀ : Finset Γ) (ha : ∀ γ, 0 < a γ) (hKP : ∀ γ ∈ Λ₀, ‖z γ‖ ≤ (1 - Real.exp (-(a γ))) * Real.exp (-(∑ γ' ∈ (Λ₀.erase γ).filter (fun γ' ↦ incompat γ γ'), a γ'))) : ∀ Λ ⊆ Λ₀, polymerZ incompat z Λ ≠ 0 ∧ Real.exp (-(∑ γ ∈ Λ, a γ)) ≤ ‖polymerZ incompat z Λ‖ ∧ ‖polymerZ incompat z Λ‖ ≤ Real.exp (∑ γ ∈ Λ, a γ) := by
  let p : Γ → ℝ := fun γ ↦ 1 - Real.exp (-(a γ))
  have hp0 : ∀ γ, 0 ≤ p γ
  intro γ
  dsimp [p]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha γ).le)]
  have hp1 : ∀ γ, p γ < 1
  intro γ
  dsimp [p]
  linarith [Real.exp_pos (-(a γ))]
  have h1mp : ∀ γ, 1 - p γ = Real.exp (-(a γ))
  intro γ
  dsimp [p]
  ring
  have hcond : ∀ γ ∈ Λ₀, ‖z γ‖ ≤ p γ * ∏ γ' ∈ (Λ₀.erase γ).filter (fun γ' ↦ incompat γ γ'), (1 - p γ')
  intro γ hγ
  simp_rw [h1mp]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact hKP γ hγ
  intro Λ hΛ
  obtain ⟨hne, _, hlo, hhi⟩ := dobrushin_cluster_expansion_zero_free incompat hsym hrefl z p Λ₀ hp0 hp1 hcond Λ hΛ
  refine ⟨hne, ?_, ?_⟩
  simp_rw [h1mp] at hlo
  rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hlo
  have h1p : ∀ γ : Γ, 1 + p γ ≤ Real.exp (a γ)
  intro γ
  have hp_le_a : p γ ≤ a γ
  dsimp [p]
  linarith [Real.add_one_le_exp (-(a γ))]
  have h2 := Real.add_one_le_exp (a γ)
  linarith
  have hprod : ∏ γ ∈ Λ, (1 + p γ) ≤ ∏ γ ∈ Λ, Real.exp (a γ) := Finset.prod_le_prod₀ (fun γ _ ↦ by linarith [hp0 γ]) (fun γ _ ↦ h1p γ)
  rw [← Real.exp_sum] at hprod
  exact hhi.trans hprod
end ClusterExpansion

/-! ## Pillar 3 (`RP3`). Exact stopping-time replica-coalescence bijection on a slab -/

section ReplicaCoalescenceBijection
variable {X : Type*}

/-- Vertex `i ∈ Fin (m + 2)` of an `(m + 1)`-step path with endpoints `(x, z)` and interior slices `γ : Fin m → X`. -/
def pathVtx {m : ℕ} (x z : X) (γ : Fin m → X) (i : Fin (m + 2)) : X := if h0 : i.val = 0 then x else if hm : i.val ≤ m then γ ⟨i.val - 1, by omega⟩ else z
lemma pathVtx_zero {m : ℕ} (x z : X) (γ : Fin m → X) : pathVtx x z γ 0 = x := by
  simp [pathVtx]
lemma pathVtx_interior {m : ℕ} (x z : X) (γ : Fin m → X) (i : Fin m) : pathVtx x z γ ⟨i.val + 1, by omega⟩ = γ i := by
  unfold pathVtx
  have h2 : i.val + 1 ≤ m
  omega
  simp [h2]
lemma pathVtx_last {m : ℕ} (x z : X) (γ : Fin m → X) : pathVtx x z γ ⟨m + 1, by omega⟩ = z := by
  unfold pathVtx
  have h2 : ¬ (m + 1 ≤ m)
  omega
  simp [h2]

/-- Weight of a single `(m + 1)`-step path `γ` from `x` to `z` under 1-step kernel `K`. -/
def pathWeight {m : ℕ} (K : X → X → ℝ) (x z : X) (γ : Fin m → X) : ℝ := ∏ t : Fin (m + 1), K (pathVtx x z γ t.castSucc) (pathVtx x z γ t.succ)

/-- `(m + 1)`-step slab transfer weight `w(x, z) = ∑_γ pathWeight K x z γ`. -/
def slabWeight [Fintype X] (K : X → X → ℝ) (m : ℕ) (x z : X) : ℝ := ∑ γ : Fin m → X, pathWeight K x z γ

/-- Two interior paths coalesce if they meet at least once on an interior slice `i : Fin m`. -/
def Coalesces {m : ℕ} (p : (Fin m → X) × (Fin m → X)) : Prop := ∃ i : Fin m, p.1 i = p.2 i
instance instDecidablePredCoalesces [DecidableEq X] {m : ℕ} : DecidablePred (@Coalesces X m) := by
  intro p
  unfold Coalesces
  infer_instance

/-- First meeting slice `t₀ = min {i : Fin m | γ₁ i = γ₂ i}` on the coalescence event. -/
def firstMeet [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) : Fin m := (Finset.univ.filter (fun i : Fin m ↦ p.1 i = p.2 i)).min' (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
lemma firstMeet_eq [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) : p.1 (firstMeet p h) = p.2 (firstMeet p h) := by
  have hm := Finset.min'_mem (Finset.univ.filter (fun i : Fin m ↦ p.1 i = p.2 i)) (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.mp hm).2
lemma firstMeet_le [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) {i : Fin m} (hi : p.1 i = p.2 i) : firstMeet p h ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Stopping-time tail swap after the first meeting slice `t₀`. -/
def tailSwap [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) : (Fin m → X) × (Fin m → X) := if h : Coalesces p then let t0 := firstMeet p h; (fun i ↦ if i ≤ t0 then p.1 i else p.2 i, fun i ↦ if i ≤ t0 then p.2 i else p.1 i) else p
lemma tailSwap_coalesces_iff [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) : Coalesces (tailSwap p) ↔ Coalesces p := by
  by_cases h : Coalesces p
  simp only [h, iff_true]
  refine ⟨firstMeet p h, ?_⟩
  simp [tailSwap, h, firstMeet_eq p h]
  simp [tailSwap, h]
lemma firstMeet_tailSwap [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) : firstMeet (tailSwap p) ((tailSwap_coalesces_iff p).mpr h) = firstMeet p h := by
  apply le_antisymm
  refine firstMeet_le (tailSwap p) ((tailSwap_coalesces_iff p).mpr h) ?_
  simp [tailSwap, h, firstMeet_eq p h]
  set q := tailSwap p
  set hq := (tailSwap_coalesces_iff p).mpr h
  set t1 := firstMeet q hq
  have hq_eq : q.1 t1 = q.2 t1 := firstMeet_eq q hq
  by_cases hle : t1 ≤ firstMeet p h
  have hp_eq : p.1 t1 = p.2 t1
  simpa [q, tailSwap, h, hle] using hq_eq
  exact firstMeet_le p h hp_eq
  exact le_of_not_ge hle
lemma tailSwap_of_coalesces [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X))
    (h : Coalesces p) :
    tailSwap p = (fun i ↦ if i ≤ firstMeet p h then p.1 i else p.2 i,
      fun i ↦ if i ≤ firstMeet p h then p.2 i else p.1 i) := by
  unfold tailSwap
  rw [dite_eq_left h]
lemma tailSwap_of_not_coalesces [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X))
    (h : ¬ Coalesces p) : tailSwap p = p := by
  unfold tailSwap
  rw [dite_eq_right h]

lemma tailSwap_involutive [DecidableEq X] {m : ℕ} (p : (Fin m → X) × (Fin m → X)) : tailSwap (tailSwap p) = p := by
  by_cases h : Coalesces p
  · have hq : Coalesces (tailSwap p) := (tailSwap_coalesces_iff p).mpr h
    have ht : firstMeet (tailSwap p) hq = firstMeet p h := firstMeet_tailSwap p h
    rw [tailSwap_of_coalesces (tailSwap p) hq, ht, tailSwap_of_coalesces p h]
    apply Prod.ext <;> funext i <;> by_cases hi : i ≤ firstMeet p h <;> simp [hi]
  · rw [tailSwap_of_not_coalesces p h, tailSwap_of_not_coalesces p h]

/-- Up to the step after the first common point, the first path of the exchanged pair is the
    first path of the pair. -/
lemma pathVtx_tailSwap_fst_low [DecidableEq X] {m : ℕ} (x z v : X)
    (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) (j : Fin (m + 2))
    (hj : j.val ≤ (firstMeet p h).val + 1) :
    pathVtx x v (tailSwap p).1 j = pathVtx x z p.1 j := by
  have ht0 := (firstMeet p h).isLt
  unfold pathVtx
  by_cases h0 : j.val = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  · have hm : j.val ≤ m := by omega
    have hlt : j.val - 1 < m := by omega
    have hle : (⟨j.val - 1, hlt⟩ : Fin m) ≤ firstMeet p h := by
      rw [Fin.le_def]
      change j.val - 1 ≤ (firstMeet p h).val
      omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hm, dite_eq_left hm, tailSwap_of_coalesces p h]
    dsimp only
    rw [ite_eq_left hle]

/-- Up to the step after the first common point, the second path of the exchanged pair is the
    second path of the pair. -/
lemma pathVtx_tailSwap_snd_low [DecidableEq X] {m : ℕ} (u z v : X)
    (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) (j : Fin (m + 2))
    (hj : j.val ≤ (firstMeet p h).val + 1) :
    pathVtx u z (tailSwap p).2 j = pathVtx u v p.2 j := by
  have ht0 := (firstMeet p h).isLt
  unfold pathVtx
  by_cases h0 : j.val = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  · have hm : j.val ≤ m := by omega
    have hlt : j.val - 1 < m := by omega
    have hle : (⟨j.val - 1, hlt⟩ : Fin m) ≤ firstMeet p h := by
      rw [Fin.le_def]
      change j.val - 1 ≤ (firstMeet p h).val
      omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hm, dite_eq_left hm, tailSwap_of_coalesces p h]
    dsimp only
    rw [ite_eq_left hle]

/-- From the first common point on, the first path of the exchanged pair is the second path of
    the pair. -/
lemma pathVtx_tailSwap_fst_high [DecidableEq X] {m : ℕ} (x u v : X)
    (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) (j : Fin (m + 2))
    (hj : (firstMeet p h).val + 1 ≤ j.val) :
    pathVtx x v (tailSwap p).1 j = pathVtx u v p.2 j := by
  have hmeet := firstMeet_eq p h
  unfold pathVtx
  have h0 : ¬ j.val = 0 := by omega
  rw [dite_eq_right h0, dite_eq_right h0]
  by_cases hm : j.val ≤ m
  · have hlt : j.val - 1 < m := by omega
    rw [dite_eq_left hm, dite_eq_left hm, tailSwap_of_coalesces p h]
    dsimp only
    by_cases heq : j.val = (firstMeet p h).val + 1
    · have hfin : (⟨j.val - 1, hlt⟩ : Fin m) = firstMeet p h := by
        apply Fin.ext
        change j.val - 1 = (firstMeet p h).val
        omega
      rw [hfin, ite_eq_left le_rfl]
      exact hmeet
    · have hgt : ¬ ((⟨j.val - 1, hlt⟩ : Fin m) ≤ firstMeet p h) := by
        rw [Fin.le_def]
        change ¬ (j.val - 1 ≤ (firstMeet p h).val)
        omega
      rw [ite_eq_right hgt]
  · rw [dite_eq_right hm, dite_eq_right hm]

/-- From the first common point on, the second path of the exchanged pair is the first path of
    the pair. -/
lemma pathVtx_tailSwap_snd_high [DecidableEq X] {m : ℕ} (x u z : X)
    (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) (j : Fin (m + 2))
    (hj : (firstMeet p h).val + 1 ≤ j.val) :
    pathVtx u z (tailSwap p).2 j = pathVtx x z p.1 j := by
  have hmeet := firstMeet_eq p h
  unfold pathVtx
  have h0 : ¬ j.val = 0 := by omega
  rw [dite_eq_right h0, dite_eq_right h0]
  by_cases hm : j.val ≤ m
  · have hlt : j.val - 1 < m := by omega
    rw [dite_eq_left hm, dite_eq_left hm, tailSwap_of_coalesces p h]
    dsimp only
    by_cases heq : j.val = (firstMeet p h).val + 1
    · have hfin : (⟨j.val - 1, hlt⟩ : Fin m) = firstMeet p h := by
        apply Fin.ext
        change j.val - 1 = (firstMeet p h).val
        omega
      rw [hfin, ite_eq_left le_rfl]
      exact hmeet.symm
    · have hgt : ¬ ((⟨j.val - 1, hlt⟩ : Fin m) ≤ firstMeet p h) := by
        rw [Fin.le_def]
        change ¬ (j.val - 1 ≤ (firstMeet p h).val)
        omega
      rw [ite_eq_right hgt]
  · rw [dite_eq_right hm, dite_eq_right hm]

/-- **Exact Factor-by-Factor Weight Preservation Under Stopping-Time Swap (`pathWeight_tailSwap`).** -/
theorem pathWeight_tailSwap [DecidableEq X] {m : ℕ} (K : X → X → ℝ) (x z u v : X) (p : (Fin m → X) × (Fin m → X)) (h : Coalesces p) : pathWeight K x v (tailSwap p).1 * pathWeight K u z (tailSwap p).2 = pathWeight K x z p.1 * pathWeight K u v p.2 := by
  unfold pathWeight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hc : (t.castSucc).val = t.val := rfl
  have hs : (t.succ).val = t.val + 1 := rfl
  by_cases ht : t.val ≤ (firstMeet p h).val
  · rw [pathVtx_tailSwap_fst_low x z v p h t.castSucc (by omega),
      pathVtx_tailSwap_fst_low x z v p h t.succ (by omega),
      pathVtx_tailSwap_snd_low u z v p h t.castSucc (by omega),
      pathVtx_tailSwap_snd_low u z v p h t.succ (by omega)]
  · rw [pathVtx_tailSwap_fst_high x u v p h t.castSucc (by omega),
      pathVtx_tailSwap_fst_high x u v p h t.succ (by omega),
      pathVtx_tailSwap_snd_high x u z p h t.castSucc (by omega),
      pathVtx_tailSwap_snd_high x u z p h t.succ (by omega)]
    exact mul_comm _ _

/-- Non-coalescing pair weight `W_{¬coal}(x, z; u, v)` over paths that never meet on `Fin m`. -/
def nonCoalWeight [Fintype X] [DecidableEq X] (K : X → X → ℝ) (m : ℕ) (x z u v : X) : ℝ := ∑ p ∈ (Finset.univ : Finset ((Fin m → X) × (Fin m → X))).filter (fun p ↦ ¬ Coalesces p), pathWeight K x z p.1 * pathWeight K u v p.2

/-- **Pillar 3 (`slab_det_eq_nonCoal_diff` & `slab_det_le_of_nonCoal_share`).** All coalescing path pairs cancel identically in the `2 × 2` slab determinant, so a non-coalescence share bound `W_{¬coal} ≤ η * w(x,z) * w(u,v)` immediately yields the exact input hypothesis `|w(x,z) w(u,v) - w(x,v) w(u,z)| ≤ η (w(x,z) w(u,v) + w(x,v) w(u,z))` of `HardPartsProved4D.cold_of_replica_coalescence`. -/
theorem slab_det_eq_nonCoal_diff [Fintype X] [DecidableEq X] (K : X → X → ℝ) (m : ℕ) (x z u v : X) : slabWeight K m x z * slabWeight K m u v - slabWeight K m x v * slabWeight K m u z = nonCoalWeight K m x z u v - nonCoalWeight K m x v u z := by
  have hprod : ∀ a b c d : X, slabWeight K m a b * slabWeight K m c d = (∑ p ∈ (Finset.univ : Finset ((Fin m → X) × (Fin m → X))).filter Coalesces, pathWeight K a b p.1 * pathWeight K c d p.2) + nonCoalWeight K m a b c d
  intro a b c d
  unfold slabWeight nonCoalWeight
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ Coalesces]
  have hcancel : (∑ p ∈ (Finset.univ : Finset ((Fin m → X) × (Fin m → X))).filter Coalesces, pathWeight K x z p.1 * pathWeight K u v p.2) = ∑ p ∈ (Finset.univ : Finset ((Fin m → X) × (Fin m → X))).filter Coalesces, pathWeight K x v p.1 * pathWeight K u z p.2
  refine Finset.sum_bij (fun p _ ↦ tailSwap p) ?_ ?_ ?_ ?_
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨Finset.mem_univ _, (tailSwap_coalesces_iff p).mpr hp.2⟩
  intro p₁ _ p₂ _ heq
  have h := congrArg tailSwap heq
  rwa [tailSwap_involutive, tailSwap_involutive] at h
  intro q hq
  rw [Finset.mem_filter] at hq
  exact ⟨tailSwap q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tailSwap_coalesces_iff q).mpr hq.2⟩, tailSwap_involutive q⟩
  intro p hp
  exact (pathWeight_tailSwap K x z u v p (Finset.mem_filter.mp hp).2).symm
  rw [hprod x z u v, hprod x v u z, hcancel]
  ring
theorem slab_det_le_of_nonCoal_share [Fintype X] [DecidableEq X] {K : X → X → ℝ} (hK : ∀ a b, 0 ≤ K a b) (m : ℕ) {η : ℝ} (hshare : ∀ a b c d : X, nonCoalWeight K m a b c d ≤ η * (slabWeight K m a b * slabWeight K m c d)) (x z u v : X) : |slabWeight K m x z * slabWeight K m u v - slabWeight K m x v * slabWeight K m u z| ≤ η * (slabWeight K m x z * slabWeight K m u v + slabWeight K m x v * slabWeight K m u z) := by
  have hpw_nn : ∀ (a b : X) (γ : Fin m → X), 0 ≤ pathWeight K a b γ := fun a b γ ↦ Finset.prod_nonneg fun t _ ↦ hK _ _
  have hnc_nn : ∀ a b c d, 0 ≤ nonCoalWeight K m a b c d := fun a b c d ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hpw_nn a b p.1) (hpw_nn c d p.2)
  rw [slab_det_eq_nonCoal_diff]
  have h1 : |nonCoalWeight K m x z u v - nonCoalWeight K m x v u z| ≤ nonCoalWeight K m x z u v + nonCoalWeight K m x v u z
  rw [abs_le]
  constructor <;> linarith [hnc_nn x z u v, hnc_nn x v u z]
  linarith [hshare x z u v, hshare x v u z]
end ReplicaCoalescenceBijection

/-! ## Pillar 4 (`RP4`). History-only proof `C1`–`C7` of `H1Data` and multi-equilibrium `log d` law -/

section HistoryOnlyH1Data
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
omit [Nonempty X] in
lemma transpose_pow_of_symm {M : Matrix X X ℝ} (hM : Mᵀ = M) (n : ℕ) : (M ^ n)ᵀ = M ^ n := by
  induction' n with n ih
  simp
  rw [pow_succ, Matrix.transpose_mul, hM, ih, ← pow_succ', pow_succ]
lemma matrix_pow_pos_of_pos {M : Matrix X X ℝ} (hpos : ∀ x y, 0 < M x y) : ∀ n : ℕ, ∀ x y : X, 0 < (M ^ (n + 1)) x y := by
  intro n
  induction' n with n ih
  intro x y
  simpa using hpos x y
  intro x y
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_pos (fun z _ ↦ mul_pos (ih x z) (hpos z y)) Finset.univ_nonempty

omit [Nonempty X] in
/-- **C1 (`history_C1_log_convex`).** Cut in two places: `Z(a + b)² ≤ Z(2a) Z(2b)`. -/
theorem history_C1_log_convex {M : Matrix X X ℝ} (hM : Mᵀ = M) (a b : ℕ) : ((M ^ (a + b)).trace) ^ 2 ≤ (M ^ (2 * a)).trace * (M ^ (2 * b)).trace := by
  have hL : (M ^ (a + b)).trace = ∑ p : X × X, (M ^ a) p.1 p.2 * (M ^ b) p.2 p.1
  rw [pow_add, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact (Fintype.sum_prod_type (fun p : X × X ↦ (M ^ a) p.1 p.2 * (M ^ b) p.2 p.1)).symm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X × X)) (fun p ↦ (M ^ a) p.1 p.2) (fun p ↦ (M ^ b) p.2 p.1)
  have hRa : ∑ p : X × X, ((M ^ a) p.1 p.2) ^ 2 = (M ^ (2 * a)).trace
  rw [Fintype.sum_prod_type, two_mul, pow_add, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hsym : (M ^ a) z x = (M ^ a) x z
  have h := congrFun (congrFun (transpose_pow_of_symm hM a) x) z
  simpa using h
  rw [hsym, sq]
  have hRb : ∑ p : X × X, ((M ^ b) p.2 p.1) ^ 2 = (M ^ (2 * b)).trace
  rw [Fintype.sum_prod_type, two_mul, pow_add, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hsym : (M ^ b) x z = (M ^ b) z x
  have h := congrFun (congrFun (transpose_pow_of_symm hM b) z) x
  simpa using h
  rw [hsym, sq]
  rw [hRa, hRb] at hCS
  rw [hL]
  exact hCS

omit [Nonempty X] in
/-- **C2 (`history_C2_even_defect_nonneg`).** For every even step count `t = 2s`, `(M^t)_{xy}² ≤ (M^t)_{xx} (M^t)_{yy}` and `Z(2t) ≤ Z(t)²`. -/
theorem history_C2_even_defect_nonneg {M : Matrix X X ℝ} (hM : Mᵀ = M) (s : ℕ) : (∀ x y : X, ((M ^ (2 * s)) x y) ^ 2 ≤ (M ^ (2 * s)) x x * (M ^ (2 * s)) y y) ∧ (M ^ (2 * (2 * s))).trace ≤ ((M ^ (2 * s)).trace) ^ 2 := by
  have hpt : ∀ x y : X, ((M ^ (2 * s)) x y) ^ 2 ≤ (M ^ (2 * s)) x x * (M ^ (2 * s)) y y
  intro x y
  have hsym : ∀ a b : X, (M ^ s) a b = (M ^ s) b a
  intro a b
  have h := congrFun (congrFun (transpose_pow_of_symm hM s) b) a
  simpa using h
  have hxy : (M ^ (2 * s)) x y = ∑ z : X, (M ^ s) x z * (M ^ s) y z
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hsym z y]
  have hxx : (M ^ (2 * s)) x x = ∑ z : X, ((M ^ s) x z) ^ 2
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hsym z x, sq]
  have hyy : (M ^ (2 * s)) y y = ∑ z : X, ((M ^ s) y z) ^ 2
  rw [two_mul, pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hsym z y, sq]
  rw [hxy, hxx, hyy]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z ↦ (M ^ s) x z) (fun z ↦ (M ^ s) y z)
  refine ⟨hpt, ?_⟩
  have h2t : (M ^ (2 * (2 * s))).trace = ∑ x : X, ∑ y : X, ((M ^ (2 * s)) x y) ^ 2
  rw [two_mul (2 * s), pow_add, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have h := congrFun (congrFun (transpose_pow_of_symm hM (2 * s)) x) y
  simp only [Matrix.transpose_apply] at h
  rw [h, sq]
  rw [h2t]
  refine (calc ∑ x : X, ∑ y : X, ((M ^ (2 * s)) x y) ^ 2 ≤ ∑ x : X, ∑ y : X, (M ^ (2 * s)) x x * (M ^ (2 * s)) y y := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
      _ = ((M ^ (2 * s)).trace) ^ 2 := ?_)
  rw [sq, Matrix.trace, Finset.sum_mul]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- A real symmetric matrix is `U diag(lam) Uᵀ` with `U` orthogonal. -/
private lemma real_symm_spectral_decomp_rp {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (hM : M.IsSymm) : ∃ (U : Matrix I I ℝ) (lam : I → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal lam * Uᵀ := by
  have hH : M.IsHermitian := hM
  let U : Matrix I I ℝ := (hH.eigenvectorUnitary : Matrix I I ℝ)
  have hUtU : Uᵀ * U = 1
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ
  have h := hH.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  exact ⟨U, hH.eigenvalues, hUtU, hUUt, hspec⟩

/-- The trace of the `n`-th power of `U diag(lam) Uᵀ`, `U` orthogonal, is `∑ lam i ^ n`. -/
private lemma trace_pow_of_spectral_rp {I : Type*} [Fintype I] [DecidableEq I]
    {U M : Matrix I I ℝ} {lam : I → ℝ} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hdiag : M = U * Matrix.diagonal lam * Uᵀ) (n : ℕ) :
    (M ^ n).trace = ∑ i, lam i ^ n := by
  have hpow : ∀ n : ℕ, M ^ n = U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ := by
    intro n
    induction n with
    | zero =>
      have h1 : (fun i : I ↦ lam i ^ 0) = fun _ ↦ (1 : ℝ) := by
        funext i
        exact pow_zero _
      rw [pow_zero, h1, Matrix.diagonal_one, Matrix.mul_one, hUUt]
    | succ n ih =>
      rw [pow_succ, ih]
      calc U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ * M
          = U * Matrix.diagonal (fun i ↦ lam i ^ n) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ) := by
            rw [← hdiag]
        _ = U * (Matrix.diagonal (fun i ↦ lam i ^ n) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ lam i ^ (n + 1)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- For numbers `q i` of `[0, 1]`, one of them `1`, with `d` the number of those equal to `1`:
    `∑ q i ^ (m + 1)` falls with `m`, stays at or above `d ≥ 1`, tends to `d`, and its excess
    over `d` at `2 m + 2` is at most the square of its excess at `m + 1`. -/
private lemma sum_pow_unit_interval_rp {I : Type*} [Fintype I] (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hex : ∃ i, q i = 1) :
    ∃ d : ℝ, 1 ≤ d ∧ Antitone (fun m : ℕ ↦ ∑ i, q i ^ (m + 1)) ∧
      (∀ m : ℕ, d ≤ ∑ i, q i ^ (m + 1)) ∧
      Tendsto (fun m : ℕ ↦ ∑ i, q i ^ (m + 1)) atTop (nhds d) ∧
      ∀ m : ℕ, (∑ i, q i ^ (2 * m + 1 + 1)) - d ≤ ((∑ i, q i ^ (m + 1)) - d) ^ 2 := by
  classical
  have hsplit : ∀ n : ℕ, ∑ i, q i ^ (n + 1) =
      ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (n + 1) := by
    intro n
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ q i = 1)
      (fun i ↦ q i ^ (n + 1))]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2, one_pow, Nat.cast_one]
  have hlt : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i < 1 := fun i hi ↦
    lt_of_le_of_ne (hq1 i) (Finset.mem_filter.mp hi).2
  have hE_nn : ∀ n : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (n + 1) :=
    fun n ↦ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hq0 i) _
  have hd1 : (1 : ℝ) ≤ ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ) := by
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < (Finset.univ.filter (fun i ↦ q i = 1)).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    exact_mod_cast hpos
  refine ⟨((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ), hd1, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.sum_le_sum fun i _ ↦
      pow_le_pow_of_le_one (hq0 i) (hq1 i) (Nat.succ_le_succ hmn)
  · intro m
    rw [hsplit m]
    linarith [hE_nn m]
  · have hE : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1), q i ^ (m + 1))
        atTop (nhds 0) := by
      have h := tendsto_finsetSum (Finset.univ.filter (fun i ↦ ¬ q i = 1))
        (fun i hi ↦ (tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 i) (hlt i hi)).comp
          (tendsto_add_atTop_nat 1))
      rw [Finset.sum_const_zero] at h
      exact h
    have h2 := (tendsto_const_nhds
      (x := ((Finset.univ.filter (fun i ↦ q i = 1)).card : ℝ))).add hE
    rw [add_zero] at h2
    exact h2.congr fun m ↦ (hsplit m).symm
  · intro m
    rw [hsplit (2 * m + 1), hsplit m, add_sub_cancel_left, add_sub_cancel_left]
    have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ q i = 1),
        q i ^ (2 * m + 1 + 1) = q i ^ (m + 1) * q i ^ (m + 1) := fun i _ ↦ by
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl h1, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j ↦ q j ^ (m + 1)) (fun j _ ↦ pow_nonneg (hq0 j) _) hi)
      (pow_nonneg (hq0 i) _)

/-- For every `g : ℕ → ℝ`: `g t = ∑ j < k, (2 g (2 ^ j t) - g (2 · 2 ^ j t)) / 2 ^ (j + 1) +
    g (2 ^ k t) / 2 ^ k`. -/
private lemma dyadic_telescope_rp (g : ℕ → ℝ) (t k : ℕ) :
    g t = (∑ j ∈ Finset.range k,
        (2 * g (2 ^ j * t) - g (2 * (2 ^ j * t))) / (2 : ℝ) ^ (j + 1)) +
      g (2 ^ k * t) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
    rw [h2]
    have hstep : (2 * g (2 ^ k * t) - g (2 * (2 ^ k * t))) / (2 : ℝ) ^ (k + 1) +
        g (2 * (2 ^ k * t)) / (2 : ℝ) ^ (k + 1) = g (2 ^ k * t) / (2 : ℝ) ^ k := by
      rw [pow_succ, ← add_div, sub_add_cancel, mul_comm ((2 : ℝ) ^ k) 2,
        mul_div_mul_left _ _ two_ne_zero]
    linarith [ih, hstep]

/-- **`RP4` (`history_C3_to_C7_multi_equilibrium`).** For a symmetric matrix `M` with positive entries on a finite set, with `Z n = Tr (M ^ n)`: there are a real `L` and a real `d ≥ 1` such that, with `p n = Z n e ^ (-n L)` and `D n = 2 log Z n - log Z (2 n)`: `p (2 (m + 1))` falls with `m`, is at least `d`, and tends to `d`; for `t = 2 (m + 1)` and every `k`, `log p t = ∑ j < k, D (2 ^ j t) / 2 ^ (j + 1) + log p (2 ^ k t) / 2 ^ k`; and for `t = 2 (m + 1)`, `p (2 t) - d ≤ (p t - d) ^ 2` and `D t = log d + 2 log (1 + (p t - d) / d) - log (1 + (p (2 t) - d) / d)`. -/
theorem history_C3_to_C7_multi_equilibrium {M : Matrix X X ℝ} (hM : Mᵀ = M) (hpos : ∀ x y : X, 0 < M x y) : ∃ (L d : ℝ), 1 ≤ d ∧ let Z : ℕ → ℝ := fun n ↦ (M ^ n).trace; let p : ℕ → ℝ := fun n ↦ Z n * Real.exp (-(n : ℝ) * L); let D : ℕ → ℝ := fun n ↦ 2 * Real.log (Z n) - Real.log (Z (2 * n)); (Antitone (fun m : ℕ ↦ p (2 * (m + 1)))) ∧ (∀ m : ℕ, d ≤ p (2 * (m + 1))) ∧ Tendsto (fun m : ℕ ↦ p (2 * (m + 1))) atTop (nhds d) ∧ (∀ (m k : ℕ), let t := 2 * (m + 1); Real.log (p t) = (∑ j ∈ Finset.range k, D (2 ^ j * t) / (2 : ℝ) ^ (j + 1)) + Real.log (p (2 ^ k * t)) / (2 : ℝ) ^ k) ∧ (∀ m : ℕ, let t := 2 * (m + 1); p (2 * t) - d ≤ (p t - d) ^ 2 ∧ D t = Real.log d + 2 * Real.log (1 + (p t - d) / d) - Real.log (1 + (p (2 * t) - d) / d)) := by
  obtain ⟨U, lam, hUtU, hUUt, hdiag⟩ := real_symm_spectral_decomp_rp (M := M) hM
  have hZ : ∀ n : ℕ, (M ^ n).trace = ∑ i, lam i ^ n :=
    trace_pow_of_spectral_rp hUtU hUUt hdiag
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : X ↦ |lam i|)
  have hi₀' : Finset.univ.sup' Finset.univ_nonempty (fun i : X ↦ |lam i|) = |lam i₀| := hi₀
  have hle : ∀ i, |lam i| ≤ |lam i₀| := fun i ↦ by
    rw [← hi₀']
    exact Finset.le_sup' (fun i : X ↦ |lam i|) (Finset.mem_univ i)
  have hρ_pos : 0 < |lam i₀| := by
    by_contra hcon
    have hρ0 : |lam i₀| ≤ 0 := not_lt.mp hcon
    have hlam0 : ∀ i, lam i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((hle i).trans hρ0) (abs_nonneg _))
    have htr : (M ^ 1).trace = 0 := by
      rw [hZ 1]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hlam0 i, pow_one]
    rw [pow_one] at htr
    have hpos' : 0 < M.trace := by
      unfold Matrix.trace
      exact Finset.sum_pos (fun x _ ↦ hpos x x) Finset.univ_nonempty
    linarith
  generalize hρ : |lam i₀| = ρ at hle hρ_pos
  have hq0 : ∀ i, 0 ≤ (lam i / ρ) ^ 2 := fun i ↦ sq_nonneg _
  have hq1 : ∀ i, (lam i / ρ) ^ 2 ≤ 1 := by
    intro i
    rw [div_pow, div_le_one (pow_pos hρ_pos 2), ← sq_abs (lam i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hex : ∃ i, (lam i / ρ) ^ 2 = 1 := by
    refine ⟨i₀, ?_⟩
    rw [div_pow, ← sq_abs (lam i₀), hρ, div_self (pow_ne_zero 2 hρ_pos.ne')]
  obtain ⟨d, hd1, hanti, hdle, htend, hsq⟩ :=
    sum_pow_unit_interval_rp (fun i ↦ (lam i / ρ) ^ 2) hq0 hq1 hex
  have hd0 : 0 < d := lt_of_lt_of_le one_pos hd1
  refine ⟨Real.log ρ, d, hd1, ?_⟩
  intro Z p D
  have hpn : ∀ n : ℕ, p n = ∑ i, (lam i / ρ) ^ n := by
    intro n
    change (M ^ n).trace * Real.exp (-(n : ℝ) * Real.log ρ) = _
    rw [hZ n, neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hρ_pos n),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, div_eq_mul_inv]
  have hpe : ∀ m : ℕ, p (2 * (m + 1)) = ∑ i, ((lam i / ρ) ^ 2) ^ (m + 1) := by
    intro m
    rw [hpn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_mul]
  have hfun : (fun m : ℕ ↦ p (2 * (m + 1))) = fun m : ℕ ↦ ∑ i, ((lam i / ρ) ^ 2) ^ (m + 1) :=
    funext hpe
  have hp_even_pos : ∀ m : ℕ, 0 < p (2 * (m + 1)) := fun m ↦ by
    rw [hpe m]
    linarith [hdle m]
  have heven : ∀ j m : ℕ, ∃ m' : ℕ, 2 ^ j * (2 * (m + 1)) = 2 * (m' + 1) := by
    intro j m
    have hK : 0 < 2 ^ j * (m + 1) := Nat.mul_pos (pow_pos (by norm_num) j) (Nat.succ_pos m)
    refine ⟨2 ^ j * (m + 1) - 1, ?_⟩
    have h1 : 2 ^ j * (2 * (m + 1)) = 2 * (2 ^ j * (m + 1)) := by ring
    rw [h1]
    omega
  have hp_pow_pos : ∀ j m : ℕ, 0 < p (2 ^ j * (2 * (m + 1))) := by
    intro j m
    obtain ⟨m', hm'⟩ := heven j m
    rw [hm']
    exact hp_even_pos m'
  have hlogZ : ∀ n : ℕ, 0 < p n → Real.log (Z n) = Real.log (p n) + (n : ℝ) * Real.log ρ := by
    intro n hp
    have hZp : Z n = p n * Real.exp ((n : ℝ) * Real.log ρ) := by
      change (M ^ n).trace = (M ^ n).trace * Real.exp (-(n : ℝ) * Real.log ρ) *
        Real.exp ((n : ℝ) * Real.log ρ)
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hZp, Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hDeq : ∀ n : ℕ, 0 < p n → 0 < p (2 * n) →
      D n = 2 * Real.log (p n) - Real.log (p (2 * n)) := by
    intro n hp hp2
    change 2 * Real.log (Z n) - Real.log (Z (2 * n)) = _
    rw [hlogZ n hp, hlogZ (2 * n) hp2]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact hanti
  · intro m
    rw [hpe m]
    exact hdle m
  · rw [hfun]
    exact htend
  · intro m k
    change Real.log (p (2 * (m + 1))) =
      (∑ j ∈ Finset.range k, D (2 ^ j * (2 * (m + 1))) / (2 : ℝ) ^ (j + 1)) +
        Real.log (p (2 ^ k * (2 * (m + 1)))) / (2 : ℝ) ^ k
    have hT := dyadic_telescope_rp (fun n ↦ Real.log (p n)) (2 * (m + 1)) k
    refine hT.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : 2 * (2 ^ j * (2 * (m + 1))) = 2 ^ (j + 1) * (2 * (m + 1)) := by ring
    have hp2 : 0 < p (2 * (2 ^ j * (2 * (m + 1)))) := by
      rw [h2]
      exact hp_pow_pos (j + 1) m
    rw [hDeq _ (hp_pow_pos j m) hp2]
  · intro m
    change p (2 * (2 * (m + 1))) - d ≤ (p (2 * (m + 1)) - d) ^ 2 ∧
      D (2 * (m + 1)) = Real.log d + 2 * Real.log (1 + (p (2 * (m + 1)) - d) / d) -
        Real.log (1 + (p (2 * (2 * (m + 1))) - d) / d)
    have hidx : 2 * (2 * (m + 1)) = 2 * (2 * m + 1 + 1) := by ring
    have h2t : p (2 * (2 * (m + 1))) = ∑ i, ((lam i / ρ) ^ 2) ^ (2 * m + 1 + 1) := by
      rw [hidx, hpe]
    have hpt : 0 < p (2 * (m + 1)) := hp_even_pos m
    have hp2t : 0 < p (2 * (2 * (m + 1))) := by
      rw [hidx]
      exact hp_even_pos (2 * m + 1)
    refine ⟨?_, ?_⟩
    · rw [h2t, hpe m]
      exact hsq m
    · rw [hDeq _ hpt hp2t]
      have e1 : 1 + (p (2 * (m + 1)) - d) / d = p (2 * (m + 1)) / d := by
        rw [sub_div, div_self hd0.ne']
        ring
      have e2 : 1 + (p (2 * (2 * (m + 1))) - d) / d = p (2 * (2 * (m + 1))) / d := by
        rw [sub_div, div_self hd0.ne']
        ring
      rw [e1, e2, Real.log_div hpt.ne' hd0.ne', Real.log_div hp2t.ne' hd0.ne']
      ring

end HistoryOnlyH1Data

/-! ## Pillar 5 (`RP5`). Exact twist-eater separation: `U(1)` barrier vs. `SU(2)` zero action -/

section TwistEaterSeparation

/-- Elementary trigonometric lower bound `1 - cos φ ≥ (2 / π²) φ²` on `[-π, π]`. -/
theorem one_sub_cos_ge_two_div_pi_sq {φ : ℝ} (hφ : |φ| ≤ Real.pi) : (2 / Real.pi ^ 2) * φ ^ 2 ≤ 1 - Real.cos φ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hφ
  linarith

/-- **Pillar 5a (`u1_timeTwist_plane_action_ge`).** On any `(N₀ × N₁)` periodic 2-torus with `timeTwist` (`∑ ψ_p = π + 2πk`, `|ψ_p| ≤ π`), the `U(1)` Wilson action satisfies `∑_p (1 - cos ψ_p) ≥ 2 / (N₀ N₁)`. -/
theorem u1_timeTwist_plane_action_ge {N₀ N₁ : ℕ} [NeZero N₀] [NeZero N₁] (ψ : ZMod N₀ × ZMod N₁ → ℝ) (hbound : ∀ p, |ψ p| ≤ Real.pi) (htwist : ∃ k : ℤ, ∑ p : ZMod N₀ × ZMod N₁, ψ p = Real.pi + 2 * Real.pi * (k : ℝ)) : (2 : ℝ) / ((N₀ : ℝ) * (N₁ : ℝ)) ≤ ∑ p : ZMod N₀ × ZMod N₁, (1 - Real.cos (ψ p)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN₀ : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₀)
  have hN₁ : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos N₁)
  rcases htwist with ⟨k, hk⟩
  have hsum_ge_pi : Real.pi ≤ ∑ p : ZMod N₀ × ZMod N₁, |ψ p|
  have h1 : |∑ p : ZMod N₀ × ZMod N₁, ψ p| ≤ ∑ p : ZMod N₀ × ZMod N₁, |ψ p| := Finset.abs_sum_le_sum_abs _ _
  rw [hk] at h1
  have h2 : Real.pi ≤ |Real.pi + 2 * Real.pi * (k : ℝ)|
  have hfac : Real.pi + 2 * Real.pi * (k : ℝ) = Real.pi * (2 * (k : ℝ) + 1)
  ring
  rw [hfac, abs_mul, abs_of_pos hpi]
  have hodd : (1 : ℝ) ≤ |2 * (k : ℝ) + 1|
  have hk_int : (1 : ℤ) ≤ |2 * k + 1|
  have hne : 2 * k + 1 ≠ 0
  omega
  exact Int.one_le_abs hne
  exact_mod_cast hk_int
  nlinarith
  exact h2.trans h1
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N₀ × ZMod N₁)) (fun _ ↦ (1 : ℝ)) (fun p ↦ |ψ p|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one, sq_abs] at hCS
  have hsq_ge : Real.pi ^ 2 ≤ ((N₀ : ℝ) * (N₁ : ℝ)) * ∑ p : ZMod N₀ × ZMod N₁, (ψ p) ^ 2
  have h1 := pow_le_pow_left₀ hpi.le hsum_ge_pi 2
  have hcast : ((N₀ * N₁ : ℕ) : ℝ) = (N₀ : ℝ) * (N₁ : ℝ) := Nat.cast_mul N₀ N₁
  rw [hcast] at hCS
  linarith
  have hsum_cos : (2 / Real.pi ^ 2) * ∑ p : ZMod N₀ × ZMod N₁, (ψ p) ^ 2 ≤ ∑ p : ZMod N₀ × ZMod N₁, (1 - Real.cos (ψ p))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ one_sub_cos_ge_two_div_pi_sq (hbound p)
  have hdiv : Real.pi ^ 2 / ((N₀ : ℝ) * (N₁ : ℝ)) ≤ ∑ p : ZMod N₀ × ZMod N₁, (ψ p) ^ 2 := (div_le_iff₀ (mul_pos hN₀ hN₁)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 / Real.pi ^ 2)
  have hsimp : (2 / Real.pi ^ 2) * (Real.pi ^ 2 / ((N₀ : ℝ) * (N₁ : ℝ))) = 2 / ((N₀ : ℝ) * (N₁ : ℝ))
  field_simp [hpi.ne', hN₀.ne', hN₁.ne']
  linarith

/-- **Pillar 5b (`u1_timeTwist_4D_cubic_action_ge_two`).** Summing over all `N₂ * N₃` spatial planes gives `S_tw^{U(1)} ≥ 2 (N₂ N₃) / (N₀ N₁)`, and on any cubic box `N⁴`, `S_tw^{U(1)} ≥ 2` uniformly in `N`. -/
theorem u1_timeTwist_4D_cubic_action_ge_two {N : ℕ} [NeZero N] (ψ : ZMod N × ZMod N → ZMod N × ZMod N → ℝ) (hbound : ∀ s p, |ψ s p| ≤ Real.pi) (htwist : ∀ s, ∃ k : ℤ, ∑ p : ZMod N × ZMod N, ψ s p = Real.pi + 2 * Real.pi * (k : ℝ)) : (2 : ℝ) ≤ ∑ s : ZMod N × ZMod N, ∑ p : ZMod N × ZMod N, (1 - Real.cos (ψ s p)) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (calc (2 : ℝ) = ((N * N : ℕ) : ℝ) * (2 / ((N : ℝ) * (N : ℝ))) := ?_
      _ = ∑ _s : ZMod N × ZMod N, (2 : ℝ) / ((N : ℝ) * (N : ℝ)) := ?_
      _ ≤ ∑ s : ZMod N × ZMod N, ∑ p : ZMod N × ZMod N, (1 - Real.cos (ψ s p)) := Finset.sum_le_sum fun s _ ↦ u1_timeTwist_plane_action_ge (ψ s) (hbound s) (htwist s))
  push_cast
  field_simp [hN.ne']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]

/-- Explicit `SU(2)` Pauli generators `J₁ = i σ₁` and `J₂ = i σ₂`. -/
def su2J1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
def su2J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
lemma su2J1_unitary_and_det : su2J1ᴴ * su2J1 = 1 ∧ su2J1.det = 1 := by
  constructor
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2J1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  simp [su2J1, Matrix.det_fin_two]
lemma su2J2_unitary_and_det : su2J2ᴴ * su2J2 = 1 ∧ su2J2.det = 1 := by
  constructor
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  simp [su2J2, Matrix.det_fin_two]

/-- **Exact Non-Abelian Commutator (`su2J1_su2J2_commutator`).** `(iσ₁)(iσ₂)(iσ₁)ᴴ(iσ₂)ᴴ = -I₂`. -/
theorem su2J1_su2J2_commutator : su2J1 * su2J2 * su2J1ᴴ * su2J2ᴴ = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [su2J1, su2J2, Matrix.conjTranspose_apply]

/-- Explicit 4D `SU(2)` twist-eater configuration `W` on `Site4D_N = ∀ μ : Fin 4, ZMod (N μ)`. -/
def su2TwistEater {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : ∀ μ : Fin 4, ZMod (N μ)) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := if μ = 0 then (if x 0 = 0 then su2J1 else 1) else if μ = 1 then (if x 1 = 0 then su2J2 else 1) else 1

/-- Twisted `SU(2)` plaquette holonomy `z_p * W_p` under `timeTwist` at `(μ = 0, ν = 1, x₀ = 0, x₁ = 0)`. -/
def su2TwistedPlaq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (W : (∀ μ : Fin 4, ZMod (N μ)) → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (x : ∀ μ : Fin 4, ZMod (N μ)) (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := let step : (∀ α, ZMod (N α)) → Fin 4 → (∀ α, ZMod (N α)) := fun y α ↦ Function.update y α (y α + 1); let hol := W x μ * W (step x μ) ν * (W (step x ν) μ)ᴴ * (W x ν)ᴴ; if μ = 0 ∧ ν = 1 ∧ x 0 = 0 ∧ x 1 = 0 then -hol else hol

/-- **Pillar 5c (`su2_twistEater_zero_action`).** On any 4D periodic torus with `2 ≤ N 0` and `2 ≤ N 1`, the explicit `SU(2)` twist-eater `W` satisfies `z_p * W_p = 1` on EVERY plaquette `(x, μ < ν)`, so its twisted Wilson action is identically `0` (in sharp contrast to `U(1)`'s uniform barrier `≥ 2` on `N⁴`). -/
theorem su2_twistEater_zero_action {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (_hN0 : 2 ≤ N 0) (_hN1 : 2 ≤ N 1) : (∀ (x : ∀ μ : Fin 4, ZMod (N μ)) (μ ν : Fin 4), μ < ν → su2TwistedPlaq su2TwistEater x μ ν = 1) ∧ (∑ x : ∀ μ : Fin 4, ZMod (N μ), ∑ μ : Fin 4, ∑ ν ∈ Finset.Ioi μ, (1 - (1 / 2 : ℝ) * (su2TwistedPlaq su2TwistEater x μ ν).trace.re)) = 0 := by
  have hJ1H : su2J1 * su2J1ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2J1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hJ2H : su2J2 * su2J2ᴴ = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hall : ∀ (x : ∀ μ : Fin 4, ZMod (N μ)) (μ ν : Fin 4), μ < ν → su2TwistedPlaq su2TwistEater x μ ν = 1
  intro x μ ν hμν
  unfold su2TwistedPlaq su2TwistEater
  fin_cases μ <;> fin_cases ν
  all_goals try exact absurd hμν (by decide)
  by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0
  simp [hx0, hx1, su2J1_su2J2_commutator]
  simp [hx0, hx1, hJ1H]
  simp [hx0, hx1, hJ2H]
  simp [hx0, hx1]
  by_cases hx0 : x 0 = 0 <;> simp [hx0, hJ1H]
  by_cases hx0 : x 0 = 0 <;> simp [hx0, hJ1H]
  by_cases hx1 : x 1 = 0 <;> simp [hx1, hJ2H]
  by_cases hx1 : x 1 = 0 <;> simp [hx1, hJ2H]
  simp
  refine ⟨hall, ?_⟩
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν hν ↦ ?_
  rw [hall x μ ν (Finset.mem_Ioi.mp hν)]
  simp [Matrix.trace_one]
end TwistEaterSeparation

/-! ## Pillar 6 (`RP6`). OS mass-gap sandwich & centered-Gaussian 4th-cumulant vanishing -/

section OSGapAndNonGaussianity

/-- **Pillar 6a (`os_gap_upper_bound_of_surviving_correlation`).** In any real inner-product space with contraction semigroup `P_t` obeying the mass-gap decay `⟨ψ, P_t ψ⟩ ≤ e^{-Δ t} ‖ψ‖²` on `ψ ⊥ Ω`: any surviving positive-time correlation `0 < ε ≤ ⟨ψ, P_t ψ⟩` with `‖ψ‖² ≤ B` certifies `ψ ≠ 0` and bounds `Δ ≤ log(B / ε) / t`. -/
theorem os_gap_upper_bound_of_surviving_correlation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Δ t B ε : ℝ} (ht : 0 < t) (hε : 0 < ε) {ψ Pψ : H} (hdecay : inner ℝ ψ Pψ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) (hB : ‖ψ‖ ^ 2 ≤ B) (hsurv : ε ≤ inner ℝ ψ Pψ) : ψ ≠ 0 ∧ 0 < B ∧ Δ ≤ Real.log (B / ε) / t := by
  have hψ_ne : ψ ≠ 0
  intro h0
  rw [h0, inner_zero_left] at hsurv
  linarith
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ_ne)
  have hB_pos : 0 < B := lt_of_lt_of_le hnorm_pos hB
  have h1 : ε ≤ Real.exp (-Δ * t) * B := hsurv.trans (hdecay.trans (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le))
  have h2 : Real.exp (Δ * t) ≤ B / ε
  rw [le_div_iff₀ hε]
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (Δ * t)).le
  rw [← mul_assoc, ← Real.exp_add, show Δ * t + -Δ * t = 0 by ring, Real.exp_zero, one_mul] at hmul
  linarith
  have h3 : Δ * t ≤ Real.log (B / ε)
  have h := Real.log_le_log (Real.exp_pos (Δ * t)) h2
  rwa [Real.log_exp] at h
  exact ⟨hψ_ne, hB_pos, (le_div_iff₀ ht).mpr h3⟩

/-- Elementary decay bound `|x^k exp(-a x²)| ≤ C / (1 + x²)` for all `a > 0`, `k : ℕ`, `x : ℝ`. -/
lemma abs_pow_mul_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x ^ k * Real.exp (-a * x ^ 2)| ≤ C / (1 + x ^ 2) := by
  set C : ℝ := 2 * (1 + ((k + 1).factorial : ℝ) / a ^ (k + 1))
  have hC_pos : 0 < C
  have : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity
  refine ⟨C, hC_pos, fun x ↦ ?_⟩
  have h1x : 0 < 1 + x ^ 2
  positivity
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), le_div_iff₀ h1x]
  have hpoly : |x| ^ k * (1 + x ^ 2) ≤ 2 * (1 + (x ^ 2) ^ (k + 1))
  by_cases hx : |x| ≤ 1
  have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  have h2 : x ^ 2 ≤ 1
  rw [← sq_abs]
  nlinarith [abs_nonneg x]
  have h3 : 0 ≤ (x ^ 2) ^ (k + 1) := pow_nonneg (sq_nonneg x) _
  nlinarith
  push Not at hx
  have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
  have h2 : 1 + x ^ 2 ≤ 2 * x ^ 2
  rw [← sq_abs]
  nlinarith
  have h3 : |x| ^ (2 * k) * (2 * x ^ 2) = 2 * (x ^ 2) ^ (k + 1)
  rw [pow_mul, sq_abs, pow_succ]
  ring
  have h4 := mul_le_mul h1 h2 (by positivity) (pow_nonneg (abs_nonneg x) _)
  linarith
  have hexp_ge1 : 1 ≤ Real.exp (a * x ^ 2) := Real.one_le_exp (by positivity)
  have hexp_ge_pow : (a * x ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (a * x ^ 2) := Real.pow_div_factorial_le_exp (a * x ^ 2) (by positivity) (k + 1)
  have hexp_bound : (1 + (x ^ 2) ^ (k + 1)) * Real.exp (-a * x ^ 2) ≤ 1 + ((k + 1).factorial : ℝ) / a ^ (k + 1)
  have hinv : Real.exp (-a * x ^ 2) = (Real.exp (a * x ^ 2))⁻¹
  rw [← Real.exp_neg, neg_mul]
  rw [hinv, add_mul]
  have hA : 1 * (Real.exp (a * x ^ 2))⁻¹ ≤ 1
  rw [one_mul]
  exact inv_le_one_of_one_le₀ hexp_ge1
  have hB : (x ^ 2) ^ (k + 1) * (Real.exp (a * x ^ 2))⁻¹ ≤ ((k + 1).factorial : ℝ) / a ^ (k + 1)
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ha_pow : 0 < a ^ (k + 1) := pow_pos ha (k + 1)
  have h1 : a ^ (k + 1) * (x ^ 2) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (a * x ^ 2)
  rw [← mul_pow, mul_comm ((k + 1).factorial : ℝ)]
  exact (div_le_iff₀ hfac_pos).mp hexp_ge_pow
  rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha_pow]
  linarith
  linarith
  refine (calc |x| ^ k * Real.exp (-a * x ^ 2) * (1 + x ^ 2) = (|x| ^ k * (1 + x ^ 2)) * Real.exp (-a * x ^ 2) := ?_
      _ ≤ (2 * (1 + (x ^ 2) ^ (k + 1))) * Real.exp (-a * x ^ 2) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 2 * ((1 + (x ^ 2) ^ (k + 1)) * Real.exp (-a * x ^ 2)) := ?_
      _ ≤ C := ?_)
  ring
  ring
  dsimp [C]
  linarith
lemma integrable_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) := by
  obtain ⟨C, _, hC⟩ := abs_pow_mul_exp_neg_sq_le ha k
  have hdom : Integrable (fun x : ℝ ↦ C / (1 + x ^ 2))
  have h := integrable_inv_one_add_sq.const_mul C
  simpa [div_eq_mul_inv] using h
  refine hdom.mono' ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
lemma tendsto_pow_mul_exp_neg_sq_zero {a : ℝ} (ha : 0 < a) (k : ℕ) : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) atTop (nhds 0) ∧ Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) atBot (nhds 0) := by
  obtain ⟨C, _, hC⟩ := abs_pow_mul_exp_neg_sq_le ha k
  have htop_dom : Tendsto (fun x : ℝ ↦ C / (1 + x ^ 2)) atTop (nhds 0) := tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hbot_dom : Tendsto (fun x : ℝ ↦ C / (1 + x ^ 2)) atBot (nhds 0)
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop
  have h1 : Tendsto (fun x : ℝ ↦ (-x) ^ 2) atBot atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
  simpa using h1
  exact tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 hsq)
  refine ⟨squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hC x) htop_dom, squeeze_zero_norm (fun x ↦ by simpa [Real.norm_eq_abs] using hC x) hbot_dom⟩

/-- **Pillar 6b (`centered_gaussian_ursell4_eq_zero`).** For ANY centered Gaussian density proportional to `exp(-a x²)` (`a > 0`), the normalized 2nd and 4th moments satisfy `M₂ = 1 / (2a)`, `M₄ = 3 / (4a²)`, and the 4th Ursell cumulant `M₄ - 3 M₂² = 0` identically. Therefore any field obeying a non-vanishing 4-point cumulant floor (`|M₄ - 3 M₂²| ≥ c > 0`) is strictly non-Gaussian (non-free). -/
theorem centered_gaussian_ursell4_eq_zero {a : ℝ} (ha : 0 < a) : let Z0 : ℝ := ∫ x : ℝ, Real.exp (-a * x ^ 2); let M2 : ℝ := (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) / Z0; let M4 : ℝ := (∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2)) / Z0; 0 < Z0 ∧ M2 = 1 / (2 * a) ∧ M4 = 3 / (4 * a ^ 2) ∧ M4 - 3 * M2 ^ 2 = 0 := by
  intro Z0 M2 M4
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
  simpa using integrable_pow_mul_exp_neg_sq ha 0
  have hZ0_pos : 0 < Z0
  dsimp [Z0]
  rw [integral_gaussian]
  exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hibp1 : ∫ x : ℝ, (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) = 0
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-a * t ^ 2)) (Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) x
  intro x
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * x) x
  have hsq := hasDerivAt_pow 2 x
  simpa [Nat.add_sub_cancel] using (hsq.const_mul (-a)).congr_deriv (by ring)
  have h2 := (hasDerivAt_id' x).mul (h1.exp)
  refine h2.congr_deriv ?_
  ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2) - 2 * a * (x ^ 2 * Real.exp (-a * x ^ 2))) := hint0.sub ((integrable_pow_mul_exp_neg_sq ha 2).const_mul (2 * a))
  have ht := tendsto_pow_mul_exp_neg_sq_zero ha 1
  have hI := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint (by simpa using ht.2) (by simpa using ht.1)
  rw [sub_zero] at hI
  exact hI
  have hibp3 : ∫ x : ℝ, (3 * (x ^ 2 * Real.exp (-a * x ^ 2)) - 2 * a * (x ^ 4 * Real.exp (-a * x ^ 2))) = 0
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 * Real.exp (-a * t ^ 2)) (3 * (x ^ 2 * Real.exp (-a * x ^ 2)) - 2 * a * (x ^ 4 * Real.exp (-a * x ^ 2))) x
  intro x
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * x) x
  have hsq := hasDerivAt_pow 2 x
  simpa [Nat.add_sub_cancel] using (hsq.const_mul (-a)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x
  simpa using hasDerivAt_pow 3 x
  have h2 := h3.mul (h1.exp)
  refine h2.congr_deriv ?_
  ring
  have hint : Integrable (fun x : ℝ ↦ 3 * (x ^ 2 * Real.exp (-a * x ^ 2)) - 2 * a * (x ^ 4 * Real.exp (-a * x ^ 2))) := ((integrable_pow_mul_exp_neg_sq ha 2).const_mul 3).sub ((integrable_pow_mul_exp_neg_sq ha 4).const_mul (2 * a))
  have ht := tendsto_pow_mul_exp_neg_sq_zero ha 3
  have hI := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint ht.2 ht.1
  rw [sub_zero] at hI
  exact hI
  rw [MeasureTheory.integral_sub hint0 ((integrable_pow_mul_exp_neg_sq ha 2).const_mul (2 * a)), MeasureTheory.integral_const_mul] at hibp1
  rw [MeasureTheory.integral_sub ((integrable_pow_mul_exp_neg_sq ha 2).const_mul 3) ((integrable_pow_mul_exp_neg_sq ha 4).const_mul (2 * a)), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hibp3
  have hM2 : M2 = 1 / (2 * a)
  dsimp [M2, Z0]
  rw [div_eq_div_iff hZ0_pos.ne' (by positivity)]
  linarith
  have hM4 : M4 = 3 / (4 * a ^ 2)
  have hI2 : ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Z0 / (2 * a)
  dsimp [Z0]
  rw [eq_div_iff (by positivity)]
  linarith
  dsimp [M4]
  rw [div_eq_div_iff hZ0_pos.ne' (by positivity)]
  have hI4 : 2 * a * ∫ x : ℝ, x ^ 4 * Real.exp (-a * x ^ 2) = 3 * (Z0 / (2 * a))
  linarith
  have hmul := congrArg (fun u ↦ 2 * a * u) hI4
  have hsimp : 2 * a * (3 * (Z0 / (2 * a))) = 3 * Z0
  have hinv : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [div_eq_mul_inv]
  linear_combination (3 * Z0) * hinv
  linarith
  refine ⟨hZ0_pos, hM2, hM4, ?_⟩
  rw [hM2, hM4]
  ring
end OSGapAndNonGaussianity
end
end Aperanton.RemainingPillarsProved4D
