# Reproducing the III review

Python 3.10 or newer, standard library only. Run from this folder with assertions enabled. None of the programs runs the resident, builds Lean, writes to the repository or contacts the network.

## Standalone

```sh
python wilson.py
python graphs.py --v18
python discover.py
python resident.py
```

- `wilson.py` counts minimum fillings by transverse cube transfer, checks both explicit strips, and independently contracts the SU(2) fundamental indices. See the separate note for the all-length argument. The action uses ordinary traces and a factor of one half per plaquette in the exponent.
- `graphs.py` checks the two exported face lists, builds triangular strips and enumerates the marked-sphere pairs. Without `--v18` it stops at 17 vertices. The last level takes most of the computation. The 14 test choices and total-letter cost were exploratory. The file reports which of them miss which pairs. The printed histogram counts the first separator among the eight listed tests, with a ninth bin for none. The extra columns count failures for each extra test on its own.
- `discover.py` reuses `graphs.py` and searches all cyclic words in increasing length before an exact matrix-span fallback. It checks the sole pair missed by the eight tests at 18 vertices and a symmetric control. The coordinate labels of the 18-vertex core are data from the census. The exact span method can be slow on larger inputs. No performance claim is made.
- `resident.py` recreates the nonempty three-action grid with and without the fourth criterion. The binary archive check below is optional and requires the original books.

## Compare against III

Use an existing local copy of [III at beb73b709b](https://github.com/edwinboston1-svg/III/commit/beb73b709b5385f133e6d0223728818fc8977e0a). Give the checkout root as the argument to `--repo`. The graph comparison needs the two face lists under `EXPORT/dioskouroi` and `STDLIB/iii/aether/choane.iii`. The books are under `STDLIB/build/paramone`. The original books are not included.

```sh
python graphs.py --repo /path/to/III --v18
python resident.py --repo /path/to/III
```

The four log files give the review runs, including these two optional comparisons. The CSV lists the Git blob ID and counts for each of the 38 books. The resident program verifies each blob ID and decoded row count before matching the summary. This verifies what those files contain, without certifying completeness of any live deployment.

The historical scope, sources, paper proofs, limitations and proposed future experiment are in the two accompanying Markdown documents.
