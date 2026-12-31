# Prove Healing Locality

[Original conversation](https://chatgpt.com/c/6b3101ff-4abc-83e9-be42-22acfa012a37)  
Durable worker `6b3101ff-bda0-83e9-8f43-36eab6d230d3` in `/workspace/scratch/06b3eabcaccd`  
Turn `01a2b76f-d312-72e3-a18a-1b36699fb1b2`, completed, 2026-12-27T12:18:08.000Z to 2026-12-27T12:33:07.000Z. Worker status was idle at recovery.

The following is the visible conversation in order. The sandbox links in the final message are historical. Copies of the three files are in [original](original/). Tool activity is omitted.

## User

Use III's root 2914 at https://github.com/edwinboston1-svg/III/commit/eeb95e46ef8a5bf33fb525de8b7232e23891255e to establish the finite-range locality and conditional exterior marginal identities required by Lemma 2 of DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md. The current repairedKernel allows arbitrary global cube-selection rules despite independent marks. Construct a local rule, account for overlapping repairs, prove compatibility with healing statement H, derive explicit range constants and the m-step conditional comparison, and provide targeted Lean changes. Distinguish the remaining physical concentration and uniform exchange obligations. Check subsequent commits; no agents 

## Assistant update

I’ll read root 2914, Lemma 2, and the later commits first. Then I’ll check which locality and conditional-law claims follow from the kernel and build the Lean changes around those distinctions.

## Assistant update

Root 2915 already supplies the isolated-centre rule, and root 2920 proves healing for its supported draws. I also found a gap in Lemma 2 as written. An event at the ball’s rim can share a repair mark or an intermediate link with the exterior. I’ll prove the buffered version needed for the central plaquette and test the unrestricted claim separately.

## Assistant update

The centre choice can be checked within \(q+s\) of a candidate. With root 2920’s sample parameters, a coarse link reads marks within 126 fine sites and raw link bases within 127. I’m checking those bounds in Lean against the repository definitions, including the order in which `repairList` applies cubes.

## Assistant update

Lean has checked the centre-selection and repair-locality proofs, along with the finite Bernoulli sum that removes irrelevant marks. I’m now connecting those results to the exterior density and the repeated conditional comparison. The checks use a focused source extract because the full III build isn’t present here.

## Assistant update

The pinned product-Haar integral now checks in Lean. I also found a newer commit adding §11.12, which uses random frames and one large block. I’ll keep that route separate from the requested dyadic repair proof and identify what remains open on each route.

## Assistant update

Both Lean modules passed the focused build. The axiom probes reported only `propext`, `Classical.choice`, and `Quot.sound`. I also checked the current root index. The isolated-repair module is now root 2917, although its original commit called it 2915. I’ll use the module name in the patch so the numbering change won’t matter.

## Assistant update

I’ve written an SU(2) counterexample to the unrestricted statement. It uses two rim plaquettes that read the same intermediate loop. I’ve also worked out a larger radius for the healing argument so the energy region still fits when the hole is away from the central plaquette.

## Assistant update

The patch applied cleanly to the reviewed files. Exact arithmetic checks also confirmed the shared-mark counterexample and the radius inequalities. I’m finishing a clean replay and packaging the source, proofs, and checks together.

## Assistant answer

**The locality gap is closed for the central plaquette.** Lemma 2 requires a correction for arbitrary events touching the boundary of the ball. I constructed an SU(2) counterexample to that unrestricted formulation.

I checked subsequent commits through [a80cc304](https://github.com/edwinboston1-svg/III/commit/a80cc304ac2e77608b411aab11e5dc38f9b56d63), including the isolated-repair rule, root 2920’s healing theorem and the newer §11.12 construction.

### Established results

| Quantity | Explicit value |
|---|---:|
| Repair half-side | 25 |
| Isolation distance | 74 |
| Mark-reading radius | 126 |
| Fine-link reading radius | 127 |
| Safe kernel range \(R\) | **128** |
| Sufficient central comparison radius | **258** |
| Sufficient radius for recentered healing | **320** |

The proof handles overlapping candidate repairs, shared marks, exterior marginalization, supported healing histories and the iterated conditional comparison with

\[
d_m=2^m d-(2^m-1)R.
\]

### Deliverables

- [III-Healing-Locality.md](sandbox:/mnt/data/III-Healing-Locality.md) — complete mathematical argument and remaining obligations.
- [III-Healing-Locality.patch](sandbox:/mnt/data/III-Healing-Locality.patch) — two new Lean modules and the proposed correction to Lemma 2.
- [III-Healing-Locality-Checks.zip](sandbox:/mnt/data/III-Healing-Locality-Checks.zip) — sources, verification scripts, axiom probes and exact arithmetic controls.

**Verification:** Both Lean modules passed a focused Lean 4.35.0 build using extracted upstream definitions and proofs. The patch applied cleanly. Full III integration and the concrete physical specialization of the generic tower theorem remain unverified. No repository changes were pushed.

**Still open:** uniform physical concentration for the induced level weights, the clean-class estimates and uniform exchange across all levels. The newer large-block route also retains its \(K_L\) and \(G_L\) obligations.

The corrected locality argument removes one genuine obstruction to the recursion without assuming those remaining estimates.
