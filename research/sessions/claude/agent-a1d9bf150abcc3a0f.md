# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a1d9bf150abcc3a0f`  
Public research responses: 1  
First retained response: 2026-11-22T07:30:35.504Z  
Last retained response: 2026-11-22T07:30:35.504Z

---

## Response 1 · 2026-11-22T07:30:35.504Z

Original response SHA-256: `cb11c393288fc03bbc7d4b3a5763f6d18b313951161cce2e9828bc9f46b23d85`

I could not make the module DONE. Two statement-level defects remain, and fixing either one means editing a statement, which the brief forbids. Every other error and warning is repaired.

## 1. Final Lake line and counts
From `build.out`: `✖ [9267/9267] Building Aperanton.AdjointCompactSimpleGroup4D (119s)`

From the log (runner END 02:24:23):
```
LOCK_TAKEN 02:22:05
MODULES try=1 k=2 rc=1 verdict=REAL real=1 env=0 other=0 neutral=1 failed=1 ...
BUILD CB_RC=2
LAKE LINE FOR AdjointCompactSimpleGroup4D:
  warning or error lines naming AdjointCompactSimpleGroup4D: 2
THE PROBES WERE NOT RUN: THE BUILD DID NOT END OK
```
The two lines that remain:
- the error at 6885 (`octPair_spinor_certs`);
- the warning at 5775 (`linIndep_of_e8Inner_orthonormal`, unused `[Fintype ι]`).

Both are covered under point 4. The error count went 101 → 63 → 40 → 30 → 29 (mostly linter warnings exposed once the timeouts were gone) → 2.

## 2. Declarations whose proof changed
The earlier repair's hunks were kept as instructed and are not my work. They cover `g2Inner_ad_skew`, `g2Inner_bilin_left`, `g2AdBasis`, `g2AdBasis_ad_skew`, `g2AdInt_eq_lit`, `g2Powers_certs`, `g2Lagrange_and_proj_certs`, `g2SpanMat_certs`, `exists_g2_adH_ne_zero` and `exists_g2_polyOp_ne_zero`. Mine:

**`g2RealLieAlg_ideal_dichotomy`**
- These two hunks are at the boundary, so they may be the earlier repair's: a closing `ring`, and `change zr = 0` before a `rw`.

**Unused or wrong simp arguments, small rewrites**
- `e8Compact_so16_half_sum`: `smul_zero` was missing from the simp set.
- `bracket_e8BosElem`: a flexible `simp` became an explicit `simp only`.
- `e8Inner_spinElem_left`, `f4RawVec_orthonormal`: unused simp arguments removed.
- `majorana9Real_eq_intCast`: the unused simp argument `Matrix.one_apply` removed.

**`decide +kernel` certificates**
- `octLeft_and_maj9_int_certs`, `qGram_certs`: one `decide +kernel` over nested `∀` could not synthesize `Decidable`. Each is split into matrix or function equalities, each checked by `decide +kernel` and read back with `congrFun`.

**`e8SpinorGen_*` rewrite chains**
- `e8SpinorGen_lt7_lt7`, `e8SpinorGen_ge7_ge7`: dropped the names `Matrix.sub_kronecker` and `Matrix.kronecker_sub`, which do not exist in this Mathlib, plus unused simp arguments.
- `e8SpinorGen_lt7_ge7`: the rewrite chain stalled after `transpose_one`. It is reordered and finished with a `simp only`.

**`qGen`, `lie_qGen_iff`, `sum_fin16_eq_sum_fin7`**
- `qGen_bos_eq`: a 4-way `by_cases` became `split_ifs <;> first | omega | norm_num`.
- `lie_qGen_iff`: a `dsimp` left `+ 0` / `- 0` behind.
- `sum_fin16_eq_sum_fin7`: the `congrArg Fin.val` term had the wrong type.

**`mem_e7Subalgebra_*`, `mem_e6Subalgebra_*`, `mem_f4Subalgebra_iff`**
- A destructuring of an anonymous pair failed.
- Several skew-symmetry rewrites had their index arguments swapped (`hsk ν μ` → `hsk μ ν`).
- A swap list for `norm_num` was incomplete.
- Some `linarith` calls failed in multi-goal position; they now use `all_goals` or `linear_combination`.
- `fin_cases` positivity proofs failed; they are replaced by a kernel-checked integer table.
- The original `simp [..., ← qGen]` membership unfolding failed and is replaced by an explicit iff.

**Bases, raw vectors and inner-product lemmas**
- `f4Basis`, `e6RawVec`, `e6Basis`, `e7RawVec`, `e7Basis`, `e6RawVec_orthonormal`, `e7RawVec_orthonormal` and the `*_ad_skew` lemmas:
  - `simp` unfolded `e8BosElem` before the parent lemma could fire; now `simp only [X]; rw [lemma]; simp`.
  - `Prod.ext c1 c2` had its equations reversed (`.symm` added).
  - `fun ⟨rfl, _⟩` patterns failed.
  - `fun _ _ _ ↦ rfl` was used on real sums, which are not definitional.
  - A universe-polymorphic `Type*` `have` was specialised.
  - A failing `rw` with `LinearMap.map_smul` was replaced.
  - Unused simp arguments removed.
- `ad4_add_ad2_J78`, `so16_proj_10_11`, `bos_kill_ge7`: unused simp arguments removed.
- `bos_kill_lt3_ge7`: a `change … at` on a ∀-hypothesis failed, and a sum rewrite failed.

**Spinor faithfulness**
- `e6_bos_spinor_faithful`: a helper hypothesis was missing a binder, and the sum rewrite failed.
- `e7_bos_spinor_faithful`: it timed out, and its snapshot proof used the false row of `octPair_spinor_certs`. It is now re-proved through three helpers from the kernel-true values. Its statement is unchanged.
- `bracket_spinElem_00_u0`: it exceeded its heartbeat budget, and its snapshot proof also used `octPair_spinor_certs`. It is now the triple of three helper lemmas.

**Subalgebra and ideal lemmas**
- `subalg_spinor_to_10_11`, `subalg_gen_ge7_and_spinors`, `subalg_split_ideal_mem`:
  - `⟨…⟩` arguments of `⁅·,·⁆` and `=` had no expected type, so type ascriptions were added.
  - `rw [map_zero]` left `0 u = 0` behind.
  - `convert` was replaced by an explicit equality.
- `f4Subalgebra_ideal_dichotomy`, `e6Subalgebra_ideal_dichotomy`, `e7Subalgebra_ideal_dichotomy`:
  - The same missing ascriptions.
  - `_` membership placeholders in `have` types were given explicit proofs.
  - `rfl` was used on `j6Elem` / `rElemFin3` spinor parts.
  - The last step tried to `rcases` an equivalence that is not in the goal. It now proves `∀ idx, XRawVec idx ∈ J`, then runs `simp only [XBasis, reindex_apply, mk_apply]` and `exact hall _`.

**`LieRing (AbelianLieAlg d)`**
- The `add_lie` field: `rfl` → `(add_zero 0).symm`.

**Definition bodies: this departs from the letter of rule 1.** Seven definitions have changed text inside their bodies: `g2AdBasis` (the earlier repair's), `f4Basis`, `e6RawVec`, `e6Basis`, `e7RawVec`, `e7Basis`, and the `LieRing` instance.
- I diffed each one against the snapshot. Every changed line sits inside a proof: a `by` block, a membership proof, the `(by decide +kernel : Fintype.card E7Idx = 133)` argument, or the Prop field `add_lie`.
- One case needs flagging. The earlier repair wrapped `g2AdBasis`'s first argument in `show LinearIndependent ℝ g2OrthoVec`. In the snapshot nothing fixed the implicit vector family `v` of `Module.Basis.mk`. The wrapper sets `v := g2OrthoVec`, the only family the proof bodies talk about.
- Restoring the snapshot text would stop everything from `f4Basis` onward from elaborating, so I kept these edits.

## 3. Helper lemmas added (all `private`)
- **`octPair_spinor_entries`:** the 21 conjuncts of `octPair_spinor_certs`, with the last three corrected to `octPairInt 1 2 3 2 = -2 ∧ octPairInt 3 4 3 2 = 2 ∧ octPairInt 5 6 3 2 = -2`. Proof: `decide +kernel`.
- **`spin00_act_zero`:** for `k : Fin 8 × Fin 16`, `e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (Pi.single k 1) = 0`.
- **`spin00_bilin_entry`:** for `u : Fin 8` and `a b : Fin 16`, `(e8SpinorBilin (Pi.single (0,0) 1) (Pi.single (u,0) 1)).1 a b = e8SpinorGen a b (0,0) (u,0)`.
- **`spin00_eval_gen`:** for `u = 1 ∨ u = 2 ∨ u = 3` and `a b : Fin 16`:
  - `-e8SpinorGen a b (0,0) (u,0)` equals a `dite` on `a.val < 7`, then `b.val < 7`:
  - both below 7: `-(1/4) * ↑(octPairInt ⟨a⟩ ⟨b⟩ 0 u)`;
  - only `a` below 7: `if u.val = a.val+1 ∧ b = 15 then 1/2 else 0`;
  - only `b` below 7: `if u.val = b.val+1 ∧ a = 15 then -(1/2) else 0`;
  - neither: `0`.
- **`spin00_lt7_cert`:** three conjuncts, for u = 1, 2, 3. Each says ∀ `a b : Fin 16`, `(dite a<7 (dite b<7 (octPairInt ⟨a⟩ ⟨b⟩ 0 u + 2 * Z_u a b) 0) 0 : ℤ) = 0`.
  - `Z_u` is the integer `(a,b)` entry of `e8BosElem 0 15 − j6Elem`, `e8BosElem 0 2 + e8BosElem 1 15 − r2Elem` or `−e8BosElem 0 1 + e8BosElem 2 15 − r3Elem`, written in `so16Elem_apply`'s indicator form.
  - Proof: `decide +kernel`.
- **`bracket_spinElem_00_10`, `bracket_spinElem_00_20`, `bracket_spinElem_00_30`:** the three conjuncts of `bracket_spinElem_00_u0`, one each.
- **`e7_bos_ge7_zero {A}`:** `(hA : ⟨(A,0)⟩ ∈ e7Subalgebra) (hu0 : ∀ s, e8SpinorAct A.1 (Pi.single (0,s) 1) = 0) (a b) (hab : 7 ≤ a.val ∨ 7 ≤ b.val) : A.1 a b = 0`.
- **`e7_bos_act_uv {A}`:**
  - takes `(h0 : ∀ u s, u.val < 3 → e8SpinorAct A.1 (Pi.single (u,s) 1) = 0)`, `(h_ge7_any : ∀ a b, (7 ≤ a.val ∨ 7 ≤ b.val) → A.1 a b = 0)`, `(u v : Fin 8) (hu : u.val < 3)`;
  - concludes `∑ a : Fin 7, ∑ b : Fin 7, A.1 ⟨a⟩ ⟨b⟩ * (octPairInt a b v u : ℝ) = 0`.
- **`e7_bos_lt7_zero {A}`:**
  - takes skew-symmetry, zero diagonal, `A01 = A02 = A12 = A34 = A35 = A36 = 0`, `A56 = −A34`, `A46 = A35`, `A45 = −A36`, and `hm3 : ∀ j, j.val < 3 → A3j = A4j = A5j = A6j = 0`;
  - concludes `∀ i j` with `i.val < 7` and `j.val < 7`, `A.1 i j = 0`.

## 4. Not provable as written
- **`octPair_spinor_certs` is false as stated.** Lean's check `decide +kernel` reports the proposition "is false".
  - Only the last three conjuncts are wrong. They state `octPairInt 1 2 3 2 = 2`, `octPairInt 3 4 3 2 = -2`, `octPairInt 5 6 3 2 = 2`. The values the kernel computes are `-2`, `2`, `-2`, as recorded in `octPair_spinor_entries`.
  - I left the original text and proof in place, and it is still the error line. It now has zero uses.
  - The snapshot proofs of `e7_bos_spinor_faithful` and `bracket_spinElem_00_u0` depended on it. Both are re-proved from the true values with their statements unchanged; with the corrected entry, the e7 argument still closes.
  - Minimal fix, not made and not verified: correct those three values, or delete the lemma.
- **`linIndep_of_e8Inner_orthonormal`** keeps the warning `unusedFintypeInType` for `[Fintype ι]` (binder #3). The binder is part of the statement.
  - Minimal fix, not made and not verified: replace it with `[Finite ι]`, using `Fintype.ofFinite` inside the proof.

## 5. No statement changed: the check I ran
- **Statements:** an awk pass took every `theorem/lemma/def/structure/instance/abbrev/class` statement up to its first `:=` or `where`, joined the continuation lines, normalised whitespace and `«φ»`→`φ`, then compared with `comm` against the snapshot.
  - All 285 snapshot statements appear verbatim in the current file.
  - The one exception is `e7RawVec`. It is a pattern-matching def with no top-level `:=`, so the extraction ran into its body; that body change is the proof-only change covered in point 2.
  - The current file has 11 extra statements, all new helpers.
- **Definition bodies:** compared separately, per declaration (point 2).
- **Context lines:** `octPair_spinor_certs` is byte-identical to the snapshot. The `variable/open/local/attribute/set_option/import/namespace/section/end` lines are identical, checked by `diff`.
- **Forbidden constructs:** `sorry`, `admit`, `axiom` and `native_decide` appear only in the header docstring. No `set_option` was added.
- **Style:** no line over 100 characters (counted by characters, not bytes) and no trailing spaces.

## 6. Renames and context lines
- No identifier was renamed in any statement.
- In `subalg_spinor_to_10_11` the binder `φ` is written `«φ»`. It is the same identifier. `open scoped … Nat` on line 54 makes `φ` the totient token, so the snapshot spelling cannot parse there.
- No context line changed.

## 7. Closing theorems (AG1–AG5)
None takes a cold box, a slope bound, a gap, an off-diagonal bound or a remainder bound as a hypothesis.

- **AG1** `adjointIsCompactConnectedSimpleLieGroup`, `adjointFaithfulGaugeCarrier`, `simpleLieDim_adjoint_eq`, `killingRatio_adjoint_eq_one` all take the same hypotheses, for a basis `b : Module.Basis (Fin d) ℝ 𝔤`:
  - `hd : 2 ≤ d`
  - `hd_max : d ≤ 500`
  - `had_skew : ∀ x, (genAdMatR b x)ᵀ = -genAdMatR b x`
  - `hsimple : ∀ I : LieIdeal ℝ 𝔤, I = ⊥ ∨ I = ⊤`
  - `hnonab : ∃ x y, ⁅x, y⁆ ≠ 0`
  - `Q : CentralQuotientDatum`
  - `hQ_center : Q.centerOrder = 1`
  
  `Q` is constrained only by `centerOrder = 1`; its other fields are free labels. The results conclude, respectively: `IsCompactConnectedSimpleLieGroup (AdjointCompactGroup b)`; `FaithfulGaugeCarrier … d`; `simpleLieDim = d`; `killingRatio = 1`.
- **`haar_log_jacobian_twenty_fourth_and_su2_calibration`** takes a compact second-countable Hausdorff topological group with Borel structure, and `L₀ : IsCompactConnectedSimpleLieGroup G₀`. It concludes identities involving `1/24`, the SU(2) calibration, and that `-(1/24)·adjointCasimirSq` is negative on nonzero tangent vectors.
- **AG2–AG5** `g2/f4/e6Ad/e7Ad…IsCompactConnectedSimpleLieGroup`, `…FaithfulGaugeCarrier` and `g2_dim14…`, `f4_dim52…`, `e6Ad_dim78…`, `e7Ad_dim133_killingRatio_and_rate` take no hypotheses. Each applies AG1 to `CompactSimpleGaugeFamily.*.toCentralQuotientDatum` with `rfl`. The rate theorems conclude:
  - dimension 14 / 52 / 78 / 133, and `killingRatio = 1`;
  - `0 < afOneLoopStep13`;
  - `∃ C_rate > 0` such that, for every even box `N = 2n`, every `β ≥ 1`, plaquette `p` and `δ`, `wilsonProb4D {U | δ ≤ d − wilsonPlaq(…)} ≤ C_rate · β^(8d) · exp(−βδ)`. This comes from the imported `simple_lie_plaquette_largeField_evenBox`.
- **`abelian_lieAlgebra_refused (d)`** takes no hypotheses and concludes `¬ ∃ x y : AbelianLieAlg d, ⁅x, y⁆ ≠ 0`.

The module did not build, so no `#print axioms` probe was run on these results.

