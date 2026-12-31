# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-aa4d3a7a72d79321b`  
Public research responses: 1  
First retained response: 2026-11-22T02:53:12.532Z  
Last retained response: 2026-11-22T02:53:12.532Z

---

## Response 1 · 2026-11-22T02:53:12.532Z

Original response SHA-256: `7b95f4293fc28c57bd246e4336d92bcf978b6bd9ef632cb0182ebcfee70e466c`

The module now builds clean under Lake in one round, with no statement changed.

## 1. Lake line and counts

From `C:\Users\Edwin Boston\OneDrive\Desktop\III\STDLIB\build\aperanton\exothen2\unify\repair_UVPropagatorAndAnisotropySymanzik4D.log.txt`:

```
LOCK_TAKEN 21:49:17
MODULES try=1 k=2 rc=0 verdict=OK real=0 env=0 other=0 neutral=0 failed=0 ... 21:50:12
BUILD CB_RC=0
LAKE LINE FOR UVPropagatorAndAnisotropySymanzik4D: ✔ [9542/9542] Built Aperanton.UVPropagatorAndAnisotropySymanzik4D (27s)
  warning or error lines naming UVPropagatorAndAnisotropySymanzik4D: 0
END 21:50:13
```

- The 20:44 build had 10 errors and 2 warnings; this was the first and only repair round.
- The source was last written at 21:45:59 and the olean is stamped 21:50:10, so the file built is the file on disk.
- The module's Lake trace holds no warning, error or info entry.
- Raw output: `C:\Users\Edwin Boston\OneDrive\Desktop\III\STDLIB\build\aperanton\exothen2\unify\repair_UVPropagatorAndAnisotropySymanzik4D\build.out`.

## 2. Declarations whose proof changed

File: `https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/main/Aperanton/UVPropagatorAndAnisotropySymanzik4D.lean`

- **`actSignedPerm2Form_apply`**: `ring` cannot close a goal that still holds `if … then … else`; now `split_ifs <;> ring`.
- **`ite_true_of`, `ite_false_of`**: deprecated `ite_cond_eq_true` / `ite_cond_eq_false` replaced by `ite_eq_left_of_eq_true` / `ite_eq_right_of_eq_false`.
- **`signedPerm4_curv_quadForm_o4_unique`** (the `hB_exp` block): `rw [map_sum]` pulled the sum out of the second argument of `B M M`, so `LinearMap.sum_apply` found nothing. The block now expands each argument separately (`hL`, `hR`) with `LinearMap.map_sum₂`, `B.map_smul₂`, `map_sum`, `(B Y).map_smul`.
- **`midpoint_linear_integral_zero`**: the derivative from `hasDerivAt_id` carries `id x`, which `ring` treats as a different atom from `x`; added `simp only [id_eq]`.
- **`deepUV_iterStapled_cov_and_jacobian_floor`**, three sites:
  - `push_cast` ran on the goal only, so `hlog_nn` kept `↑(s₁ + j)` and `linarith` saw two different logarithms; now `push_cast at hlog_nn ⊢`.
  - `by positivity` was given `B ≤ B + ↑j * Δβ`, which is not a positivity goal; now `le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hΔ.le)`.
  - `Finset.prod_le_prod` is now the one-hypothesis ordered-monoid lemma; the two-hypothesis form is `Finset.prod_le_prod₀`.
- **`su2_lieTangent_finrank_eq_three`**: statement untouched. Most of its old body now lives in the helper below, and the lemma applies that helper. The old `fin_cases k <;> simp` left `((↑M + ↑N) 0 0).im = …` unsolved.
- **`abelian_b0_zero_variance_collapse_at_weak_coupling`**: `rw [inv_pow]` rewrote the `c_R⁻¹ ^ 2` instance, not the `β` one; now `rw [inv_pow (β_lat m) 2]`.
- **`dim4_anisotropic_curvSq_and_taxicab_o1_defect_foil`** (`h1`): `decide` was run on a real-number equation. Now `rw [Matrix.of_apply, ite_false_of (by decide), ite_false_of (by decide), sub_self, zero_pow two_ne_zero]`; the two `decide` calls are on `Fin 4` propositions.

## 3. Helper lemma added (one, `private`)

```lean
private lemma finrank_le_three_of_skewHermitian_traceless
    (S : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hS_skew : ∀ X ∈ S, Xᴴ = -X) (hS_tr : ∀ X ∈ S, Matrix.trace X = 0) :
    Module.finrank ℝ S ≤ 3
```

## 4. Declarations not proved as written

None. No statement was found false.

A reading, not a repair result: several theorems take the bound they are named for as a hypothesis.
- `rescaled_hrot_*` and `faithful_rescaled_hrot_*` take `hsym_ge2`.
- `symanzik_dim6_rotational_defect_bound` takes `hiso₁` and `hiso₂`.
- `rescaled_hv_floor_*` and `faithful_rescaled_hv_floor_*` take `huv_prop` / `huv_prop_sc`.
- `abelian_b0_zero_variance_collapse_at_weak_coupling` takes `hvar_ab` and has no abelian hypothesis on `G`.

## 5. Check that no statement changed

- **Method**: an awk extractor prints, for every `theorem`/`lemma`, the text from the keyword line to the line where the proof starts, and for every `def` the whole definition. I ran it on the snapshot `STDLIB/build/aperanton/exothen2/snapshot_2026-11-21_2046/Aperanton/UVPropagatorAndAnisotropySymanzik4D.lean` and on the current file and diffed the outputs.
- **Result**: 56 declarations before, 57 after. The only difference is the five added lines of the helper's statement. The full `diff` against the snapshot touches proof bodies only.
- **Other checks**:
  - no new `sorry`, `admit`, `axiom`, `native_decide` or `set_option` (the one `set_option autoImplicit false` is the original line 62);
  - no line over 100 characters, no trailing spaces, no tabs, no CR;
  - the file imports three `Aperanton.*` modules and no Mathlib file by name;
  - no other file was edited, no git state changed, no process was stopped.

## Two findings for the sibling repairs

- `Finset.prod_le_prod` in this Mathlib takes one hypothesis; use `Finset.prod_le_prod₀` for the nonnegative two-hypothesis form.
- `su2_lieDimOf_eq_three` in `UVPlanarSquareCumulantDischarge4D.lean` (around line 1931) builds the same `coords` map and will likely hit the same `simp` failure. My reading of the cause, not a tested fact: `simp` cannot apply `Matrix.add_apply` / `Matrix.smul_apply` when the matrix is typed over `Fin su2IsCompactConnectedSimpleLieGroup.repDim` and the indices over `Fin 2`. Stating the coordinate map for a submodule of `Matrix (Fin 2) (Fin 2) ℂ` and applying it to the tangent space avoided it here.

