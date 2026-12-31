# Wilson signed shell checks

The source baseline is [III through root 2916](https://github.com/edwinboston1-svg/III/commit/c46b3b85bd091c6070755359f3ba6c2245ba09e9). The import preimage is work/ring-base with Git blob 65d4ca08acaf8b5dbdd671bdc612523d2fcabb50. III-WilsonSignedShell.patch is cumulative against this baseline. It includes the two preceding papers, the preceding tuple module and probes, the new paper and signed-shell module and probes, and both local import lines. Do not apply the old patch on top of it. The sparse local files are included for inspection. This archive is not a clone of III.

The main new paper is III/DOCS/WILSON_SIGNED_SHELL_AND_NONLINEAR_RESPONSE_2026-12-27.md. Read (13) with its two distinct exteriors. Equations (38) and (39) are open tests. Section 9 lists the verification boundary. The signed-shell proof checks are general algebra, analysis and measure identities. The physical uniform estimates have not been verified or assumed as theorems.

## Replay

Use a fresh extraction. Run `sha256sum -c SHA256SUMS` before replay. Put the Lean 4.35.0 binary under `$LEAN_CACHE_ROOT/lean-4.35.0-linux/bin` and the corresponding built mathlib tree under `$LEAN_CACHE_ROOT/ml/.lake`. Then run `bash check-signed.sh` from the extraction root with that environment variable exported. The script uses a private output directory and two Lean threads. It checks both modules and axiom outputs, rejects a wrong sign and a missing initial term, tests the joint import and reruns the graph checks. The two unsolved-goal entries in work/ring-replay.out are the expected rejections. The broken Lean variants are generated in work and are not in the patch. No full root or whole-project build is claimed.

The graph script checks the actual positive-base shell graph at six small radii, including both leaves and inward vertices, using short test spacings to exercise the rungs. It checks that the stated trees span without cycles and all other edges follow by unit squares. These checks do not simulate the Wilson law or justify the asymptotics. The proof of the ordering for arbitrary radius is in §8.2.

The patch was checked on a disposable index with the exact import preimage and the relevant local paths. Repository guard output and patch checks are in work/ring-patch.out. No push or PR was made.
