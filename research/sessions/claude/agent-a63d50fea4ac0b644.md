# Archived public research responses

Status: historical session record. Statements, proposed proofs, numerical prices and claims of successful checks are preserved as the session reported them. Inclusion does not certify them. Later corrections and the current PROGRESS.md take precedence. Only public assistant text was extracted; tool traffic, private reasoning, credentials and unrelated replies are excluded. Local source links are normalized where possible. Original message digests are recorded before link normalization.

Provider: claude  
Session: `agent-a63d50fea4ac0b644`  
Public research responses: 1  
First retained response: 2026-11-22T02:34:21.900Z  
Last retained response: 2026-11-22T02:34:21.900Z

---

## Response 1 · 2026-11-22T02:34:21.900Z

Original response SHA-256: `7f69460830ff83cd8eec4c002c1fd62df84d383cd9f1d07031c6fbd76a933e8f`

The module builds clean under Lake: zero errors, zero warnings, and no statement changed.

## 1. Final Lake line and counts

From `STDLIB/build/aperanton/exothen2/unify/repair_PeterWeylFiniteCenterCore.log.txt` (one round, ended 21:29:48 EST):

```
LOCK_TAKEN 21:28:39
MODULES try=1 k=2 rc=0 verdict=OK real=0 env=0 other=0 neutral=0 failed=0 ... 21:29:48
BUILD CB_RC=0
LAKE LINE FOR PeterWeylFiniteCenterCore: ✔ [9426/9426] Built Aperanton.PeterWeylFiniteCenterCore (40s)
  warning or error lines naming PeterWeylFiniteCenterCore: 0
END 21:29:48
```

The file as built has git blob hash `18ad48836b3489713bc8c8be40b74a9f53f7224b`. Source is 21:26:59, olean is 21:29:45, and a later Lake run at 21:32 rebuilt nothing.

## 2. Declarations whose proof changed

- **`lieTangent_directSum_blocks`, `lieTangent_directSum_bijective`, `exists_killing_directSum`**: each proof had the line `set d := L.repDim + d₂`. Its rewrite left the let-bound `R`, `H_f`, `Z`, `𝔤_f` as inaccessible copies beside new body-less ones (visible in the first log as `R✝ := …` next to a bare `R`). After removing that line, the `✝` type mismatches, the failed `change` and `rw`, the `⟨…⟩` and projection errors, and the heartbeat timeout were all gone in the next build. `Fin d` is now written out as `Fin (L.repDim + d₂)`.
- **`faithfulGaugeCarrier_plaquette_largeField_evenBox`**: five names live in namespaces the file does not open. They are now qualified inside the proof:
  - `CarrierSmallBallRate4D.two_deficit_eq`
  - `CarrierSmallBallRate4D.charPlaq_one_dim` (through a local `have hone_dim`)
  - `CarrierSmallBallRate4D.carrier_plaquette_floor`
  - `EvenBoxPlaquetteChessboard4D.ymExpect4D_exp_plaquette_deficit_le_evenBox`
  - `PlaquetteChessboard4D.wilsonProb4D_deficit_le_of_expMoment`
- The four kernel "unknown constant" errors on `faithfulGaugeCarrier_of_directSum` were a consequence of `exists_killing_directSum` failing; that def is untouched.

**Imports:** the three Mathlib lines were redundant and are removed. `Aperanton.CompactSimpleGaugeData4D` imports `Aperanton.YM2Q8`, which has `import Mathlib`, and `Mathlib.lean` publicly imports all three files. The file builds without them, which clears the three Lake advisories.

## 3. Helper lemmas added

None. `hone_dim` is a local `have` inside one proof, not a lemma.

## 4. Declarations not provable as written

None.

## 5. Check that no statement changed

- **Full diff against the snapshot:** only the three import lines and lines inside four proof bodies differ.
- **Header extraction:** the keyword line plus continuation lines of all 79 declarations were extracted from both files and are identical. A planted control (one statement line bent in a scratch copy) was caught by the same extraction.
- **Hunk map:** every changed line is either in the preamble (the imports) or in the body of a `lemma` or `theorem`; none is in a header, `def`, `abbrev`, `instance` or `structure`.
- **Tokens and format:** no `sorry`, `native_decide`, `axiom` or new `set_option` (the three `admit` hits are the word "admits" in docstrings, same as the snapshot). No line is over 100 characters, and there are no trailing spaces, tabs or carriage returns.

## Extra check, and what else moved

I ran one axioms probe through the same runner, writing only to my scratchpad so the log of record was not overwritten. All eight public declarations depend on `propext`, `Classical.choice`, `Quot.sound` only.

- Probe: `C:\Users\EDWINB~1\AppData\Local\Temp\claude\b1290948f4f507ed\83db4330-2da1-416d-8e3f-027fb3b4da8e\scratchpad\probe\AxiomsPeterWeylFiniteCenterCore.lean`
- Its output: `C:\Users\EDWINB~1\AppData\Local\Temp\claude\b1290948f4f507ed\83db4330-2da1-416d-8e3f-027fb3b4da8e\scratchpad\probe\AxiomsPeterWeylFiniteCenterCore.out`

I edited only `https://github.com/edwinboston1-svg/Clay-Complete-Yang-Mills-III/blob/main/Aperanton/PeterWeylFiniteCenterCore.lean`. `Aperanton.lean` and five sibling modules also changed on disk during the session; those were not my edits. I ran no state-changing git command and killed no process.

