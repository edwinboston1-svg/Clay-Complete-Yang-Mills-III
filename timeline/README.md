# Current and historical provenance

The current source snapshot is III commit `98c0d29dcdbbe7d19053af2b2f86fa0e013fbd7e`, through root 3337. See [CURRENT-ROOTS.tsv](CURRENT-ROOTS.tsv), [the 744 new roots](ROOTS-2594-3337.tsv), and [commit narratives](COMMITS-2026-12-25-through-3337.md). The tables described below remain the historical December 25 census. They are preserved as dated evidence, not regenerated claims about the current tree.

---

# The dated records of the library

Library commit: `23f87e388628df8688e743a762ccf5f2503b5f40`, 2026-12-25T11:43:32-05:00.

The tables of this folder are read from the history of the library's repository at that commit. They
cover its two folders `LEAN/aperanton` (the Lean library: the modules, the axiom probes, the package
files) and `STDLIB/build/aperanton` (the working records: the builds, the entries, the measurements,
the texts before entry). No row carries the time at which the tables were written.

## What a time is

* *created*: the author time of the commit that first added the file at its path.
* *created on disk*: the creation time that the file system of the working directory gives for the
  file, where the file stands there. Where it is earlier than *created*, the file stood on disk before
  its first commit; where it is later, the file was written again on disk after that commit.
* *last changed*: the author time of the last commit, up to the commit above, that changed the file.
* *entered*, of a root: the author time of the commit that added the import line of the module to
  the root file `Aperanton.lean` of the library. The number of a root is its line in that file.
* A commit is named by the first 12 digits of its id. `COMMITS.tsv` gives the 40 digits, the author
  time and the committer time of each. The two times differ in 5 of the 6,879 commits.
* The two times of a commit are written by the machine that makes the commit. The id of a commit is
  a digest of its content, of its two times and of the ids of its parents.
* A time carries the offset from UTC that its source holds.

## The tables

| file | rows | a row |
|---|---|---|
| `ROOTS.tsv` | 2,593 | a root: its line, its module, the commit and the time of its entry, the creation and the last change of its file, the bytes and the SHA-256 of the file at the commit above, its place in this repository |
| `LEAN_aperanton.tsv` | 10,955 | a file of `LEAN/aperanton` at the commit above |
| `STDLIB_build_aperanton.tsv` | 85,112 | a file of `STDLIB/build/aperanton` at the commit above |
| `COMMITS.tsv` | 6,879 | a commit that changed a file of the two folders: its id, its two times, the files of the two folders it created and changed, the roots it entered |
| `DAYS.tsv` | 60 | a day: the roots entered, the files of each folder created |

The two tables of files have the columns *created*, *created in commit*, *last changed*, *last changed
in commit*, *created on disk*, *bytes*, *sha256*, *path in this repository*, *path in the library*, and
are sorted by *created*, then by path. *bytes* and *sha256* are of the content at the commit above.

* The first root was entered at 2026-10-27T06:03:42-04:00 and root 2593 at
  2026-12-25T11:43:32-05:00. 2,377 of the 2,593 roots have their module in this repository.
* The 10,955 files of `LEAN/aperanton` hold 137,989,228 bytes; the first was created at
  2026-10-27T06:03:42-04:00. 5,823 of them are in this repository, byte for byte, at the path
  of the column *path in this repository*; for these, `sha256sum` of the file gives the row's digest.
* The 85,112 files of `STDLIB/build/aperanton` hold 9,416,855,832 bytes; the first was
  created at 2026-10-27T06:03:42-04:00. 24 of them are in this repository as copies:
  10 of the 15 files of `records/`, and
  `build_set1224fz.verdict.txt` and `build_set1224xu.verdict.txt` and `build_set1224kx.verdict.txt` and `build_set1224tf.verdict.txt` and `build_set1224kr.verdict.txt` and `build_set1224ma.verdict.txt` and `build_set1222mv.verdict.txt` and `build_set1223kg.verdict.txt` and `build_set1222ke.verdict.txt` and `build_set1222yp.verdict.txt` and `build_set1222yo.verdict.txt` and `build_set1222wb.verdict.txt` and `build_set1222vg.verdict.txt` and `build_set1221dw.verdict.txt` of this folder.
  For the others a row fixes the content of its file by the digest.
* 68 rows give, in place of the path, the first 32 digits of the SHA-256 of the path: the name
  of the file holds the name of a program or of a person.
* *created on disk* is earlier than *created* in 93,449 rows and not earlier in 2,618.
* In the archive `clay_master_assembly_4d.zip` of this repository, a file that has a row in the two
  tables of files carries its *created* time as its time of modification.

`build_set1224fz.verdict.txt` is the record of the entry of root 2593, the last entry at the commit
above, as the library holds it at
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/build_set1224fz.verdict.txt`.
`build_set1224xu.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1224kx.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1224tf.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1224kr.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1224ma.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222mv.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1223kg.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222ke.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222yp.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222yo.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222wb.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1222vg.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
`build_set1221dw.verdict.txt` is the record of an earlier entry, kept from an earlier state of this folder;
the library holds it in the same place.
