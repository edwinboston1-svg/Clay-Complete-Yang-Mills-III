# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-aafc78e9267d8eada`  
Public research responses: 1  
First retained response: 2026-11-21T00:14:33.176Z  
Last retained response: 2026-11-21T00:14:33.176Z

---

## Response 1 · 2026-11-21T00:14:33.176Z

Original response SHA-256: `5ec24f124aab5fd035c7c9550a35d57075298e19bbbe71eb562aa0b80abf0e95`

**Handback: research stopped before completion; the notes file was not written.**

My previous turn was stopped by a safety classifier partway through, and I am not reattempting the withheld part. I have not worked around the block. What follows is the state of the work at that point, so the caller can decide how to proceed.

**What was done (read-only, nothing created, edited or committed):**
- Read the researcher instructions and both named DOCS pages in full.
- Read the relevant kernel declarations at source:
  - `killingRatio` is defined at `SimpleLieKillingCasimir4D.lean:1051`; `killingBilinear_eq_neg_trace_adMat` does exist, at `:669`.
  - `killingRatio_su2_eq_four` is at `ClayCompleteJaffeWittenTarget4D.lean:861`; `killingRatio_e8_eq_one` is at `PolymerSoftBlockAndCovariantWalsh4D.lean:1025`.
  - `afOneLoopStep13` is at `VerticalCurvatureConstruct4D.lean:81` and is `(11 * log 13 / (24 * π²)) * killingRatio L`, with log 13 rather than log 2.
  - `su2OneLoopStep` exists at `TraceAmplitudeWeld4D.lean:102`, with `su2OneLoopStep_eq` giving `11 * log 2 / (6 * π²)`.
- No declaration named `haarExpJacobian`, `adSeriesOp` or `LieExpHaarJacobian` exists in the library. A scratch development is in `STDLIB\build\aperanton\lanes2026-11-15\main\blind\hj_parts\`, where the Jacobian is defined but its expansion and the Haar-integral row are not proved.
  - No file or folder under the lanes directory has `LieExpHaarJacobian` in its name. I located `hj_parts` from the file list of commit `c691c35f23`, which goes one step beyond the name-match instruction.
- `CovariantStapledBlockGauge4D.lean` is in HEAD and defines a normalised 192-path kernel `stapledBlockKer`, with positivity, continuity, integral one, gauge covariance and the tree-gauge reduction stated as theorems.
- `covariant8_walsh_curl_ge_two_normSq` (`PolymerSoftBlockAndCovariantWalsh4D.lean:783`) and `claimz_Z1_full_zone_d4_coercivity` (`ClaimZFullZoneSecular.lean:2840`) are kernel theorems about the Walsh quadratic form under stated constraints. The read portions of the module did not show a statement linking that form to the kernel's small-field expansion; the DOCS page reports that link only from C instruments.

**What was not done:**
- No literature source was opened, so there are no published citations for the measure term, blocking kernels, tree gauge or the one-loop coefficient.
- No grades (A/B/C) were finalised for any of the three items.
- The advisor was not consulted.
- The notes file at `research_notes\Yang Mills review claims validity\bugs_2_3_4_haar_block_kernel_one_loop.md` does not exist.

The local findings above are source readings only, not graded conclusions. The task remains open and needs to be reassigned or resumed by the caller.

