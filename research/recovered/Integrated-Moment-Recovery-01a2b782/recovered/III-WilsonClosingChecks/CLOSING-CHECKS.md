# Closing-plaquette verification

The handoff is based on [III at f527b2be90](https://github.com/edwinboston1-svg/III/commit/f527b2be90d62fd254f1927b03c4af5c426dd7eb). Work took place in a local sparse copy. The exact import preimage is work/closing-base with Git blob ada4d6bf04ca40bec2970da93121464d8a5f8447. The cumulative patch retains all 2917 imports in that file and adds the three local imports. It includes the earlier papers and modules and makes the normalized Haar integrals in the signed-shell lemma explicit. Apply the cumulative patch to the indicated baseline alone. The previous saved patches are unchanged.

The new paper is III/DOCS/WILSON_CLOSING_PLAQUETTE_MOMENTS_2026-12-27.md. Equations (40), (41), (53), (54) and (59) are the main paper results. Equation (60) is an open target. Equation (62) describes the open joint test on smaller lists. The archive includes the three local companion papers. Other source documents are in the linked repository.

## Replay

Extract to a fresh directory and verify the original contents with `sha256sum -c SHA256SUMS`. Export `LEAN_CACHE_ROOT` pointing to a local installation with `lean-4.35.0-linux/bin/lean` and the corresponding built mathlib at `ml/.lake`. Run `bash check-closing.sh` from the extraction root. It writes isolated outputs under work, checks the three modules and probes with two threads, tests the joint import of those modules alone and runs the top-facet geometry check. No whole-root build or verification of the analytic paper by Lean is implied.

The failed absorption and joint tests are generated changes in work, outside the patch. They weaken the smallness condition to two and omit the signed cross term. Their Lean errors in work/closing-replay.out are expected. The first altered bound fails for n=1, A=1, δ=1, x=3, h=1, b=z=0 and s(0)=3 with s(i)=0 thereafter. The second altered identity fails for g=0, dg=1, f=0, fx=1, dx=1, slope=1.

The geometry script checks the top-facet ordering at six radii ending at 16. The full spanning-tree checks from the preceding handoff are included as work/ring-geometry.py and its output. The geometry checks test the incidence combinatorics. They do not sample the Wilson law.

Patch checks use a disposable index with the exact preimage and a forward/reverse patch replay. See work/closing-patch.out. Nothing was pushed.
