/-
  Aperanton/OSRealTimeCovariance.lean -- ΧΡΟΝΟΣΤΡΟΦΗ (`chronostrophe` / `khst_`), lane A7,
    sixth module: the multi-time functions are invariant under the symmetries that fix the time.

  Serves: `DOCS/III-CHRONOSTROPHE-ADDENDUM-V-THE-INVARIANCE-UNDER-THE-SYMMETRIES-THAT-FIX-THE-TIME.md`.

  What is built on `Aperanton/OSRealTimeReconstruction.lean` and
  `Aperanton/OSRealTimeSymmetries.lean`:
    1. `chain_intertwine`: an operator that commutes with the evolution and intertwines the
       inserted operators (`W B_j = B'_j W`) intertwines the multi-time chains, every `m`;
    2. `Cx.inner_map_of_isometry`: the complexification of an operator that preserves the real
       inner product preserves the complex one;
    3. `osTube_intertwine`: for such an operator `U` of the OS Hilbert space,
       `osTube D m A' (U φ) (U ψ) z = osTube D m A φ ψ z` on the closed tube;
    4. `osTube_tz_symm`, `osTube_tz_symm_vacuum`, `osWightman_tz_symm_vacuum`: for a symmetry `σ`
       of a `EuclideanDatum` that fixes the time and has a right inverse, the multi-time
       functions of the fields of the bounded time-zero observables `σ y_j` are those of the
       `y_j`; in the vacuum they are EQUAL, at complex and at real times, every `m`;
    5. `osWightman_tz_tr4_vacuum`: the instance of the space translations `tr4 v`, `v 0 = 0`,
       GIVEN that `tr4 v` maps the observables of positive time to themselves;
    6. THE CONTROL on `LatticeGaugeModel4D.twoStateMassiveOSData`: the swap of the two
       coordinates preserves the inner product, does not commute with the evolution
       (`twoState_swap_not_commute`), and the conclusion of `osTube_intertwine` fails for it
       (`twoState_swap_not_invariant`): the commutation with the evolution cannot be dropped.

  Scope (Law 51). Classical, `W = 0`; the claim is the build and the control. The statements
  concern the operator functions of the bounded time-zero observables, not the distributions
  `wightman n` on `(ℝ^4)^n`; the rotations that mix the time with a space direction are not
  treated.
  No proof hole, no added postulate, no kernel-bypass evaluator.
-/
import Aperanton.OSRealTimeEigenvectors

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aperanton.OSRealTime

noncomputable section

section AbstractIntertwine

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **An intertwiner of the inserted operators that commutes with the evolution intertwines the
chains.** If `W evo A z = evo A z W` on the closed right half plane and `W B_j = B'_j W` for
every `j`, then `chain A m B' z (W x) = W (chain A m B z x)` on the closed tube. -/
theorem chain_intertwine {A W : K →L[ℂ] K}
    (hW : ∀ z : ℂ, 0 ≤ z.re → W * evo A z = evo A z * W) :
    ∀ (m : ℕ) (B B' : Fin m → (K →L[ℂ] K)) (z : Fin m → ℂ) (x : K),
      (∀ j, W * B j = B' j * W) → (∀ j, 0 ≤ (z j).re) →
      chain A m B' z (W x) = W (chain A m B z x)
  | 0, B, B', z, x, _, _ => rfl
  | m + 1, B, B', z, x, hB, hz => by
    have ih := chain_intertwine hW m (fun j ↦ B j.succ) (fun j ↦ B' j.succ)
      (fun j ↦ z j.succ) x (fun j ↦ hB j.succ) (fun j ↦ hz j.succ)
    rw [chain_succ, chain_succ, ih]
    have h1 : B' 0 (W (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) =
        W (B 0 (chain A m (fun j ↦ B j.succ) (fun j ↦ z j.succ) x)) :=
      (DFunLike.congr_fun (hB 0) _).symm
    rw [h1]
    exact (DFunLike.congr_fun (hW (z 0) (hz 0)) _).symm

end AbstractIntertwine

section Isometry

/-- The complexification of an operator that preserves the real inner product preserves the
complex inner product. -/
theorem Cx.inner_map_of_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : H →L[ℝ] H} (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : Cx H) :
    ⟪Cx.map U u, Cx.map U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  apply Complex.ext
  · simp only [Cx.inner_re, Cx.map_apply_re, Cx.map_apply_im, hU]
  · simp only [Cx.inner_im, Cx.map_apply_re, Cx.map_apply_im, hU]

end Isometry

section OSCovariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Invariance of the multi-time functions.** Let `U` preserve the inner product of the OS
Hilbert space, let its complexification commute with the evolution, and let `U A_j = A'_j U`.
Then the tube function of the operators `A'_j` between `U φ` and `U ψ` is the tube function of
the `A_j` between `φ` and `ψ`, on the closed tube, for every `m`. -/
theorem osTube_intertwine (D : OSData E) {U : OSHilbert D →L[ℝ] OSHilbert D}
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hUev : ∀ z : ℂ, 0 ≤ z.re → Cx.map U * osEvolve D z = osEvolve D z * Cx.map U)
    (m : ℕ) (A A' : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (hA : ∀ j, U * A j = A' j * U)
    (φ ψ : OSHilbert D) {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    osTube D m A' (U φ) (U ψ) z = osTube D m A φ ψ z := by
  have hB : ∀ j, Cx.map U * Cx.map (A j) = Cx.map (A' j) * Cx.map U := fun j ↦ by
    rw [← Cx.map_mul, ← Cx.map_mul, hA j]
  have hc := chain_intertwine (A := osGen D) (W := Cx.map U) hUev m
    (fun j ↦ Cx.map (A j)) (fun j ↦ Cx.map (A' j)) z (Cx.ofReal ψ) hB hz
  show ⟪Cx.ofReal (U φ), chain (osGen D) m (fun j ↦ Cx.map (A' j)) z (Cx.ofReal (U ψ))⟫_ℂ =
    ⟪Cx.ofReal φ, chain (osGen D) m (fun j ↦ Cx.map (A j)) z (Cx.ofReal ψ)⟫_ℂ
  rw [← Cx.map_ofReal U ψ, ← Cx.map_ofReal U φ, hc, Cx.inner_map_of_isometry hU]

/-- The same for the real-time functions. -/
theorem osWightman_intertwine (D : OSData E) {U : OSHilbert D →L[ℝ] OSHilbert D}
    (hU : ∀ x y, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hUev : ∀ z : ℂ, 0 ≤ z.re → Cx.map U * osEvolve D z = osEvolve D z * Cx.map U)
    (m : ℕ) (A A' : Fin m → (OSHilbert D →L[ℝ] OSHilbert D)) (hA : ∀ j, U * A j = A' j * U)
    (φ ψ : OSHilbert D) (t : Fin m → ℝ) :
    osWightman D m A' (U φ) (U ψ) t = osWightman D m A φ ψ t :=
  osTube_intertwine D hU hUev m A A' hA φ ψ (fun j ↦ le_rfl)

end OSCovariance

section DatumCovariance

variable (𝔇 : EuclideanDatum)

/-- **Covariance of the multi-time functions of the time-zero fields.** For a symmetry `σ` that
fixes the time, with a right inverse `τ`, and bounded time-zero observables `y_j`: the tube
function of the fields of the `σ y_j` between `V_σ φ` and `V_σ ψ` is the tube function of the
fields of the `y_j` between `φ` and `ψ`. -/
theorem osTube_tz_symm {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) (m : ℕ) {y : Fin m → 𝔇.Obs} {M : Fin m → ℝ}
    (hy : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) (φ ψ : OSHilbert 𝔇.toOSData)
    {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ (hy j)))
        (symmOp 𝔇 hσ φ) (symmOp 𝔇 hσ ψ) z =
      osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (hy j)) φ ψ z :=
  osTube_intertwine 𝔇.toOSData (inner_symmOp 𝔇 hσ)
    (fun z hz ↦ symmOp_commute_osEvolve 𝔇 hσ hz) m
    (fun j ↦ tzOp 𝔇 (hy j)) (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ (hy j)))
    (fun j ↦ symmOp_tzOp 𝔇 hσ hστ (hy j)) φ ψ hz

/-- **Invariance of the vacuum multi-time functions of the time-zero fields** under a symmetry
that fixes the time, on the closed tube, for every `m`. -/
theorem osTube_tz_symm_vacuum {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) (m : ℕ) {y : Fin m → 𝔇.Obs} {M : Fin m → ℝ}
    (hy : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ (hy j)))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) z =
      osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (hy j))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) z := by
  have h := osTube_tz_symm 𝔇 hσ hστ m hy (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) hz
  rwa [symmOp_vacuum 𝔇 hσ] at h

/-- **Invariance of the vacuum real-time functions of the time-zero fields** under a symmetry
that fixes the time, for every `m`. -/
theorem osWightman_tz_symm_vacuum {σ τ : 𝔇.Obs →ₐ[ℝ] 𝔇.Obs} (hσ : IsTimeFixingSymm 𝔇 σ)
    (hστ : ∀ a : 𝔇.Obs, σ (τ a) = a) (m : ℕ) {y : Fin m → 𝔇.Obs} {M : Fin m → ℝ}
    (hy : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) (t : Fin m → ℝ) :
    osWightman 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 hσ hστ (hy j)))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) t =
      osWightman 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (hy j))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) t :=
  osTube_tz_symm_vacuum 𝔇 hσ hστ m hy (fun j ↦ le_rfl)

/-- The translation by `-v` is a right inverse of the translation by `v`. -/
theorem tr4_tr4_neg (v : Fin 4 → ℝ) (a : 𝔇.Obs) : 𝔇.tr4 v (𝔇.tr4 (-v) a) = a := by
  rw [← 𝔇.tr4_add, add_neg_cancel, 𝔇.tr4_zero]

/-- **The vacuum real-time functions of the time-zero fields are invariant under the space
translations**, GIVEN that the translation maps the observables of positive time to themselves:
for `v 0 = 0`, the functions of the fields of the `tr4 v (y_j)` are those of the `y_j`. -/
theorem osWightman_tz_tr4_vacuum {v : Fin 4 → ℝ} (hv : v 0 = 0)
    (hpos : ∀ a ∈ 𝔇.Pos, 𝔇.tr4 v a ∈ 𝔇.Pos) (m : ℕ) {y : Fin m → 𝔇.Obs} {M : Fin m → ℝ}
    (hy : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) (t : Fin m → ℝ) :
    osWightman 𝔇.toOSData m
        (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 (isTimeFixingSymm_tr4 𝔇 hv hpos)
          (tr4_tr4_neg 𝔇 v) (hy j)))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) t =
      osWightman 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (hy j))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) t :=
  osWightman_tz_symm_vacuum 𝔇 (isTimeFixingSymm_tr4 𝔇 hv hpos) (tr4_tr4_neg 𝔇 v) m hy t

/-- The same at complex times, on the closed tube. -/
theorem osTube_tz_tr4_vacuum {v : Fin 4 → ℝ} (hv : v 0 = 0)
    (hpos : ∀ a ∈ 𝔇.Pos, 𝔇.tr4 v a ∈ 𝔇.Pos) (m : ℕ) {y : Fin m → 𝔇.Obs} {M : Fin m → ℝ}
    (hy : ∀ j, IsTimeZeroBounded 𝔇 (y j) (M j)) {z : Fin m → ℂ} (hz : ∀ j, 0 ≤ (z j).re) :
    osTube 𝔇.toOSData m
        (fun j ↦ tzOp 𝔇 (isTimeZeroBounded_map 𝔇 (isTimeFixingSymm_tr4 𝔇 hv hpos)
          (tr4_tr4_neg 𝔇 v) (hy j)))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) z =
      osTube 𝔇.toOSData m (fun j ↦ tzOp 𝔇 (hy j))
        (osVacuum 𝔇.toOSData) (osVacuum 𝔇.toOSData) z :=
  osTube_tz_symm_vacuum 𝔇 (isTimeFixingSymm_tr4 𝔇 hv hpos) (tr4_tr4_neg 𝔇 v) m hy hz

end DatumCovariance

section Control

open Aperanton.LatticeGaugeModel4D

/-- The swap of the two coordinates of the two-state datum. -/
def twoStateSwap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.2, x.1)
  map_add' x y := by ext <;> rfl
  map_smul' c x := by ext <;> rfl

/-- The swap preserves the form of the two-state datum. -/
theorem twoStateSwap_form (x y : ℝ × ℝ) :
    twoStateMassiveOSData.S (twoStateSwap x) (twoStateSwap y) = twoStateMassiveOSData.S x y := by
  show x.2 * y.2 + x.1 * y.1 = x.1 * y.1 + x.2 * y.2
  ring

/-- The operator of the swap on the OS Hilbert space of the two-state datum: it preserves the
inner product (`inner_osSymmOp`) and it does not commute with the semigroup. -/
def twoStateSwapOp : OSHilbert twoStateMassiveOSData →L[ℝ] OSHilbert twoStateMassiveOSData :=
  osSymmOp twoStateMassiveOSData twoStateSwap twoStateSwap_form

/-- The swap carries the excited vector to the vacuum. -/
theorem twoStateSwapOp_excited : twoStateSwapOp twoStateExcited = osVacuum twoStateMassiveOSData := by
  rw [twoStateSwapOp, twoStateExcited, osSymmOp_embed]
  rfl

/-- The two-point tube function of the excited vector at the time `1`. -/
theorem twoState_tube_excited :
    osTube twoStateMassiveOSData 1 (fun _ ↦ 1) twoStateExcited twoStateExcited
      (fun _ ↦ (1 : ℂ)) = Complex.exp (-1) := by
  show ⟪Cx.ofReal twoStateExcited, osEvolve twoStateMassiveOSData (1 : ℂ)
    (Cx.map 1 (Cx.ofReal twoStateExcited))⟫_ℂ = _
  rw [Cx.map_ofReal, one_apply_eq_self,
    twoState_osEvolve (z := 1) (by norm_num), inner_smul_right, Cx.inner_ofReal,
    real_inner_self_eq_norm_sq, twoStateExcited_norm]
  norm_num

/-- The two-point tube function of the vacuum at the time `1`. -/
theorem twoState_tube_vacuum :
    osTube twoStateMassiveOSData 1 (fun _ ↦ 1) (osVacuum twoStateMassiveOSData)
      (osVacuum twoStateMassiveOSData) (fun _ ↦ (1 : ℂ)) = 1 := by
  have hΩ : osEvolve twoStateMassiveOSData (1 : ℂ)
      (Cx.ofReal (osVacuum twoStateMassiveOSData)) =
      Cx.ofReal (osVacuum twoStateMassiveOSData) :=
    osEvolve_vacuum twoStateMassiveOSData (z := 1) (by norm_num)
  show ⟪Cx.ofReal (osVacuum twoStateMassiveOSData), osEvolve twoStateMassiveOSData (1 : ℂ)
    (Cx.map 1 (Cx.ofReal (osVacuum twoStateMassiveOSData)))⟫_ℂ = 1
  rw [Cx.map_ofReal, one_apply_eq_self, hΩ, Cx.inner_ofReal,
    real_inner_self_eq_norm_sq, osVacuum_norm]
  norm_num

/-- **THE CONTROL: the commutation with the evolution cannot be dropped.** The swap preserves
the inner product and intertwines the identity with itself, and the conclusion of
`osTube_intertwine` fails for it: the tube function reads `1` after the swap and `e^{-1}`
before. -/
theorem twoState_swap_not_invariant :
    osTube twoStateMassiveOSData 1 (fun _ ↦ 1) (twoStateSwapOp twoStateExcited)
        (twoStateSwapOp twoStateExcited) (fun _ ↦ (1 : ℂ)) ≠
      osTube twoStateMassiveOSData 1 (fun _ ↦ 1) twoStateExcited twoStateExcited
        (fun _ ↦ (1 : ℂ)) := by
  rw [twoStateSwapOp_excited, twoState_tube_vacuum, twoState_tube_excited]
  intro h
  have h1 := congrArg norm h
  rw [norm_one, Complex.norm_exp] at h1
  have h2 : Real.exp (-1 : ℂ).re < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  linarith

/-- The swap does not commute with the evolution of the two-state datum at the time `1`. -/
theorem twoState_swap_not_commute :
    ¬ (∀ z : ℂ, 0 ≤ z.re →
      Cx.map twoStateSwapOp * osEvolve twoStateMassiveOSData z =
        osEvolve twoStateMassiveOSData z * Cx.map twoStateSwapOp) := fun hc ↦
  twoState_swap_not_invariant
    (osTube_intertwine twoStateMassiveOSData
      (inner_osSymmOp twoStateMassiveOSData twoStateSwap twoStateSwap_form) hc 1
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ by rw [mul_one, one_mul]) twoStateExcited
      twoStateExcited (fun _ ↦ by norm_num))

end Control

end

end Aperanton.OSRealTime

#print axioms Aperanton.OSRealTime.chain_intertwine
#print axioms Aperanton.OSRealTime.Cx.inner_map_of_isometry
#print axioms Aperanton.OSRealTime.osTube_intertwine
#print axioms Aperanton.OSRealTime.osWightman_intertwine
#print axioms Aperanton.OSRealTime.osTube_tz_symm
#print axioms Aperanton.OSRealTime.osTube_tz_symm_vacuum
#print axioms Aperanton.OSRealTime.osWightman_tz_symm_vacuum
#print axioms Aperanton.OSRealTime.tr4_tr4_neg
#print axioms Aperanton.OSRealTime.osWightman_tz_tr4_vacuum
#print axioms Aperanton.OSRealTime.osTube_tz_tr4_vacuum
#print axioms Aperanton.OSRealTime.twoStateSwap_form
#print axioms Aperanton.OSRealTime.twoStateSwapOp_excited
#print axioms Aperanton.OSRealTime.twoState_tube_excited
#print axioms Aperanton.OSRealTime.twoState_tube_vacuum
#print axioms Aperanton.OSRealTime.twoState_swap_not_invariant
#print axioms Aperanton.OSRealTime.twoState_swap_not_commute
