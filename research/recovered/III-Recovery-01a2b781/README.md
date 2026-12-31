# Reviewing III’s History

Start with [the handoff and dependency audit](Continuity.md) and [the ordered annulus comparison](Ordered-annulus.md).

## Contents

- [Shared conversation](Shared-conversation.txt), [historical report](III-Where-We-Came-Closest.md), [Wilson proof note](III-Disjoint-Wilson-Loops.md), [original reproduction kit](III-Reproduction-Kit.zip).
- [Proof sources, checks and registry at c46b3b85bd](roots-2915-2916.zip), [commit messages](commits.txt), [source and saved axiom audit](root-audit.txt).
- [Supporting papers and snapshots](III-sources.zip) contains the original report's cited repository files under beb73b709b, the December 26 and 27 ledgers and selected Lean sources under dddda8d65a, plus a clearly labelled working snapshot of the independent continuation. The separate continuation files may have changed since capture.
- The four .rerun files correspond to the four original logs, with discover.rerun compared to ordered.log. All matched after line-ending normalization. The folder beb73b includes the original Git inputs required for those checks. It is a data subset, not a checkout.
- rootcheck.head.lean and rootcheck.head.out are a prior aggregate import check from the shared repository. The newer Lean draft alongside them has **no build verdict**. Its queue result is recorded in lean-slot.log.

## Recheck

From this directory, Python 3.10 or newer with assertions enabled can run the independent finite checks.

```sh
python check_order.py
python III-Reproduction-Kit/resident.py --repo beb73b
python III-Reproduction-Kit/graphs.py --repo beb73b --v18
python III-Reproduction-Kit/discover.py
python III-Reproduction-Kit/wilson.py
```

From the original III/LEAN/aperanton checkout, the source audit accepts the commit as its argument. Use the full path to the saved script. The checker uses the registry order and the git objects at the specified revision.

```sh
python "/path/to/recovery/audit_roots.py" dddda8d65a
```

The optional check-lean.sh runs only the new draft in Git for Windows bash from III/LEAN/aperanton under the shared Lean slot. It uses the checkout's existing library and reads lean-toolchain. It neither registers nor commits anything.

SHA256SUMS covers the contents of this bundle except itself. None of the material is published by this recovery.

