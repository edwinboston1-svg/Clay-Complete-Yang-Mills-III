# ClayMasterAssembly4D: the verification folder

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `2973b75b8c227617e11adf5b90cc6635eb9005b1`, 2026-12-13.
The main file is the library's file as of commit `8fe940b75e1997b5697f10452d5dea5f543e1365`.

The main file is one module: 45 theorems, 13 definitions and 13 aliases, in 19 pieces. Its header
lists the pieces in order. The comment above each statement says what the statement is proved
from, and the statement itself, with every hypothesis it takes, is what `#check` prints (step 5
below).

## 1. What is in the folder

* `Aperanton/`: 1,016 library modules. 830 are the main module and every library module it
  imports, down to Mathlib. 186 more are the modules cited beside the main file that it does not
  import, with their imports. `MODULES.tab.txt` lists every module with its root line in the
  library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out` (932 files).
* `records/`: the records of the five entries of the main module (the root builds, the probe
  runs, the compiles of the text alone before the entries).
* `MANIFEST.sha256.txt`: every file with its SHA-256, its size and, for a library file, its git
  blob at the library commit above. `SHA256SUMS`: the same digests in the form `sha256sum -c`
  reads.

Every file under `Aperanton/` and `Probes/` and the three package files are byte for byte the
files of the library at the commit above.

## 2. How to verify

1. Install `elan` (the Lean toolchain manager). The file `lean-toolchain` selects Lean 4.35.0.
2. In this folder: `lake exe cache get` (the compiled files of Mathlib at the pinned revision).
3. `lake build Aperanton.ClayMasterAssembly4D` compiles the main module and the 829 library
   modules it imports. `lake build` compiles all 1,016.
4. The axioms: `lake env lean Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.lean`.
   Compare the output with `Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.out`:
   58 statements; 57 depend on `propext`, `Classical.choice`, `Quot.sound` and one
   (`le_walkSide`) on `propext` alone. No statement depends on `sorryAx` or on an added axiom.
5. A statement with all of its hypotheses: in a file that begins
   `import Aperanton.ClayMasterAssembly4D`, the line
   `#check @Aperanton.ClayMasterAssembly4D.completeTheory_of_either_route`
   prints it. The same for any other name of the main file.
6. The files: `sha256sum -c SHA256SUMS`.

## 3. The records of the library's own run

* `records/build_root1264_ClayMasterAssembly4D_bolstered.verdict.txt`: the root build of the
  library with the main module in its present text (2026-12-13 03:08 to 03:09 EST): the module
  built, the build completed, no warning that names the module, the probe of 58 statements.
* `records/bolster_1213y.log`: that entry (Piece 19), commit `8fe940b75e`.
* `records/bolster_1213x.log`: the entry before it (six comments written again; no line outside
  a comment changed), commit `458f03fc3c`.
* `records/bolster_1213w.log`: the entry of Pieces 14 to 18, commit `197cb6de46`.
* `records/bolster_1212u.out`: the entry of Piece 13, commit `b894484a13`.
* `records/enter_1212t.out`: the first entry of the main module (Pieces 1 to 12), commit
  `4eade36bbf`.
* `records/ClayMasterAssembly4D.*.out`: the text put to the kernel alone before each entry, with
  one `#print axioms` line for each statement in the later ones (`LEAN_RC=0`).

A build of this folder from an empty `.lake` directory was not run before the folder was
written. The files are the library's, every import of a file of the folder is a file of the
folder or of a pinned dependency (Mathlib, Batteries), and the library's root build at the commit
above is the build of record.
