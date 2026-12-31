# Local repairs and exterior marginals

Reviewed III at `a80cc304ac2e77608b411aab11e5dc38f9b56d63`. Root 2914 alone predates the isolated repair module. The patch targets the subsequent tree. It adds two modules and the proof note, and corrects the recursion page. It leaves the aggregate import list and root queue alone.

## Apply to a checkout

Run the following from the unpacked kit with the checkout path set to the repository root.

```bash
repo=/absolute/path/to/III
git -C "$repo" apply --check "$PWD/III-Healing-Locality.patch"
git -C "$repo" apply "$PWD/III-Healing-Locality.patch"
bash checks/verify.sh "$repo"
```

The last command is the full project check, provided for integration. The patch has passed a clean apply check against the files of the reviewed tree. The project build was not available here.

## Reproduce the focused verification

The new modules are also supplied as source under LEAN. The first imports only Mathlib. The second imports the first module, Mathlib's product integral, and the isolated-repairs module. The following check uses the pinned upstream sources, including the actual cube, list, centres, probabilities and kernel definitions, with the necessary proofs extracted into a temporary module under the original import name. Three elementary coordinate-distance facts are proved locally. The extractor verifies input hashes and contains no assumed Lean lemmas. Do not install its temporary module in III.

With Lean 4.35.0 and its matching built Mathlib on PATH and LEAN_PATH, run from the unpacked kit

```bash
bash checks/focused.sh "$repo"
python3 checks/audit.py
```

The recorded outputs are in checks/checked and checks/audit.out. The focused check was repeated from a fresh directory with matching output. The Python checks exercise finite controls and arithmetic only. Section 9 of the note lists the scope of the formal proof. The package contains no third-party build cache.
