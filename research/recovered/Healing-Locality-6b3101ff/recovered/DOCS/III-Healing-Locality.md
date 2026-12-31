# Local repairs, exterior pins and the corrected Lemma 2

**Result.** The dyadic healing step has a finite range and gives the stated conditional comparison for the central plaquette. A buffer between the tested links and the observed links is essential. The printed statement for *every* event in the ball is false under its hypotheses. This note gives a replacement for §3 and connects it to the resampling recursion in §11.1.

## 1. Source and scope

I compared [root 2914](https://github.com/edwinboston1-svg/III/commit/eeb95e46ef8a5bf33fb525de8b7232e23891255e) with the [later tree](https://github.com/edwinboston1-svg/III/tree/a80cc304ac2e77608b411aab11e5dc38f9b56d63). See the [recursion page](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md), [master ledger](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md) and [exchange page](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md).

* Root 2914 gives positivity, continuity, covariance, mass, composition and levels. Its arbitrary list function and arbitrary input field kernel need not be local. In particular a distant mark could switch an isolated local repair on or off. Even the empty list cannot localize a nonlocal base kernel.
* [The isolated-place module](https://github.com/edwinboston1-svg/III/commit/bda54672b4fdce3caf4a48f359d9eaddc0f10107) was announced as 2915 and is at line 2917 of the reviewed import list. Use its actual `cubesOf`. [Root 2920](https://github.com/edwinboston1-svg/III/commit/e06049d4fbb2f4fed2e0be610c1cef983349d519) proves deterministic healing for supported draws, via `repairRule_of_draw` and `healed`. Roots 2919 and 2921–2925 address related deterministic or conditional questions. None supplies the exterior product identity below.
* [Roots 2926–2927](https://github.com/edwinboston1-svg/III/commit/d8f102ca98b0267b60e37377bf62e20b69547354) include the SU(2) Wilson base case. [Section 11.12](https://github.com/edwinboston1-svg/III/commit/37f90b2e26e976dff492c2f8f8f374a22a08c29d) introduces a separate large-block construction. The following argument keeps the requested repair-then-average construction.

All measures below are finite-volume probability Haar products before weighting. Use the periodic sup distance between bases. A plaquette at P uses links with bases within 1 of P. Doubling both the periods and the sites multiplies this distance by exactly 2, including across the seam. Write B(P,d) for the links whose bases are at distance at most d. Use the *same* convention in the definition of q and in the resampled balls. Bounds below include a spare endpoint unit. For balls defined by whole-link containment one can instead apply the base convention to the inscribed radius d−1 and condition back by averaging, with that reduced radius throughout.

## 2. The actual rule and its range

Set b=s+1, require every repaired side length Nᵢ>2b+1 and q≥2s+4. Here q is an isolation distance, distinct from the probability qⱼ(d). For 0<r′≤r use independent bits indexed by (kind, plaquette), with probabilities

$$
\chi_t(x)=\max(0,\min(1,(2x-t)/t)),\qquad t=r\text{ for a request},\quad t=r'\text{ for a warning}.
$$

The argument x is the conjugation-invariant length of the plaquette holonomy. Let A₁ be sites of requests and A sites of either mark. Keep as candidates the x in A₁ for which every y in A within q of x lies within s. For each candidate its friends are the candidates within q. Choose one member as a function of the **set of friends**. This is precisely the extensional choice in `centres`. Repair the cubes with corners c−b and side 2b using `repairList`. Average the repaired field X by the 384 equally weighted paths of `cornerAverage`, and draw coarse links independently given X from normalized link densities k. Use the same drawn repairs for all links of the step.

**Overlap and choice.** Two candidates within q are within s by A₁⊆A. They have equal friend sets by the triangle inequality and 2s≤q. A site c is selected exactly when it is a candidate and is chosen from its own friend set. Once c passes the candidate test, only candidates within s can be its friends. Testing each of those costs another q. Thus selection reads only marks within s+q, even though the implementation enumerates the whole torus. Distinct selected centres are farther than q. Their write sets are disjoint, and the sets of plaquettes they can touch are disjoint since 2(b+1)≤q. A repair reads only inside links of its own cube by `cubeRepair_congr`, including the links defining the boundary frame. Hence each link is either unchanged or is the result of one cube applied to the original field. List order and distant additions to the list cannot propagate a change. No bounded-radius argument works for an arbitrary cascade of overlapping sequential repairs.

**Ranges.** Suppose each normalized k reads repaired link bases within L of the doubled base. For the corner average L=3 works. The initial frame stays in the offset unit cube, the two forward steps stay within 3, and the terminal frame stays in the unit cube at the doubled endpoint. This also proves the congruence part of root 2869's `AverageLaws` on paper with the two endpoint blocks. The other two parts follow from continuity of each word and cancellation of internal gauge factors. A normalizer depending only on that mean has the same range. These are separate checks from `FramedAverage.Near`, which bounds an error.

| Read from a coarse link | Radius in fine base units | L=3, s=24, q=74 |
|---|---:|---:|
| Original links for a fixed mark pattern | L+2b | 53 |
| Mark sites | M=L+b+s+q | 126 |
| Original link bases including mark probabilities | R₀=max(L+2b,M+1) | 127 |
| Safe range used below | R=R₀+1 | 128 |

Indeed, a potentially relevant centre is within b of a repaired link base. Selection needs s+q more, a mark probability needs one more, and the original cube itself needs at most a further b from its centre. Overlaps of **read sets** can correlate outputs and must be retained.

For continuous invariant thresholds root 2914 applies. If every plaquette is at most r/2 then no request occurs on any supported draw, even if warning marks are live. The kernel is exactly the old one there. More locally, on a supported draw a changed link must be within b of a plaquette above r/2. The rule is gauge covariant. A fixed choice and the oriented cube filling do not by themselves establish translation or reflection covariance. A single global random symmetry used to fix that problem would introduce a new shared variable.

## 3. What the exterior actually sees

Write RₘU for repair at pattern m, wᵤ(m) for `markWeight`, and D(S) for the union of the radius-M mark sets of links in S, including both kinds. Let v be a specified value on S. The exact likelihood relative to product Haar is

$$
L_S(U,v)=\int K(U,v_S w_{S^c})\,dw_{S^c}
=\sum_m w_U(m)\prod_{e\in S} k_e(R_m U,v_e)
=\sum_{h\subseteq D(S)} w_{U,D(S)}(h)\prod_{e\in S} k_e(R_h U,v_e).
$$

Here h is extended by zeros away from D(S). Each free link integrates to one **inside each draw**. All remaining factors use the same draw. For each missing bit the sum is p+(1−p)=1, even at p=0 or 1. The extension by zeros need not have positive global weight. It is used only for equality of local readings, never to invoke healing. This proves locality of the entire marginal for S, with no dependence on the number of outsiders.

For disjoint S,T whose mark sets are disjoint,

$$
L_{S\cup T}(U,v,w)=L_S(U,v)L_T(U,w).
$$

The proof separates the two independent subfamilies of bits. Shared *fixed* fine links cause no difficulty. For touching sets the exact conditional density is instead

$$
\frac{L_{S\cup T}(U,v,w)}{L_T(U,w)}
=\sum_m \frac{w_U(m)\prod_{e\in T} k_e(R_mU,w_e)}{L_T(U,w)}
             \prod_{e\in S} k_e(R_mU,v_e).
$$

The weights on the right are posterior weights. In particular locality of L_T alone cannot justify replacing the last display by the unconditioned L_S.

Take T outside B(P,d), d≥R. Every fine input of T is strictly farther than 2d−R from 2P. For fixed fine exterior y the likelihood is constant as the free filling z varies. With positive fine weight W the conditional density of z given y **and the coarse pins** equals W(y,z)/∫W(y,z′)dz′. This is the fine conditional exterior identity. The distribution of y itself is tilted by L_T. All formulas use continuous positive densities at pins, and hold pointwise at every pin, including Haar-null singletons.

## 4. Corrected Lemma 2 and iteration

Let m≥1, let A be any Borel event on S⊆B(P,a), and observe T outside B(P,d). For 0≤i≤m put

$$
a_i=2^i a+(2^i-1)R,\qquad d_i=2^i d-(2^i-1)R.
$$

It suffices that d≥a+2R. More sharply one needs aᵢ+M≤dᵢ at each draw i<m, with dᵢ≥R. The simple sufficient condition gives dᵢ−aᵢ=2ⁱ(d−a−2R)+2R. Indeed the interior marks at the next level lie within 2aᵢ+M and exterior marks strictly beyond 2dᵢ−M. Interior likelihoods read within aᵢ₊₁ and exterior likelihoods strictly beyond dᵢ₊₁.

**Proof by integration.** Start with S and T pinned. Section 3 factors the joint density as F₁L₁ on level j+1, with the supports just stated. At step i integrate Fᵢ and Lᵢ against the next kernel. Their arguments are disjoint output regions with disjoint mark sets for that step, so the integral of the product is the product of the two integrals by the joint marginal identity and Fubini. The new supports obey the same recursion. This proves the product identity for the composed joint marginal. Integrating the S pins over A now gives

$$
J_m(u;A,v_T)=K^m_u(A) L_m(u;v_T),\qquad L_m(u;v_T)=\ell_m(y;v_T),
$$

where u=(y,z), y off B(2ᵐP,dₘ), and z in it. Compactness at finite volume justifies the integrations. Equivalently the composition of the pullbacks on bounded cylinder functions preserves the separated product. This argument integrates every intervening field. Simply iterating a one-step supremum would lose the composite forward law.

Let W=Wⱼ₊ₘ, Z(y)=∫W(y,z)dz and H(y)=∫W(y,z)Kᵐ(y,z)(A)dz/Z(y). Then exactly

$$
\Pr_j(A\mid v_T)=
\frac{\int \ell_m(y;v_T) Z(y)H(y)\,dy}
     {\int \ell_m(y;v_T) Z(y)\,dy}
\le \sup_y H(y).
$$

Every denominator is strictly positive. In particular the comparison costs **no exponential pin factor**. For the central plaquette a=1, d≥258 is sufficient with R=128, as on the recursion page. Its input radius is 129·2ᵐ−128. The inner free radius dₘ−d=(2ᵐ−1)(d−R) contains this cone for all m≥1 when d≥2R+2. A crude plaquette count is 6(2(dₘ−d)+1)⁴. Wrapped balls only reduce the count.

For pins also imposed on intermediate levels, the same proof works if every extra pin at depth i is outside the corresponding dᵢ. Multiply the exterior likelihood by the pin observation there, integrating the other exterior coordinates, before continuing. Equivalently, propagate the union of actual exterior supports with each new observation. An arbitrary extra pin meeting the central cone requires a new conditional law. A fine-level event alone, including a pair of rough plaquettes in the free region, needs only the exterior identity. The proof does not give the unconditioned law of the whole trajectory given a complete coarse field.

## 5. Why the printed quantifier fails

For any event touching the rim one always has the exact comparison with the supremum of the fine conditional mean of **Jₘ/Lₘ**, since Lₘ is exterior measurable. The ratio is the conditional forward probability given the observations. Erasing its denominator and using Kᵐ(A) generally changes the answer.

Here is a counterexample within positive continuous gauge-covariant local SU(2) link kernels, even with the same isolated repair rule. Use a large torus, m=2, and let the finer-to-middle kernel draw independent Haar links regardless of its input. The finest weight can be Wilson's at any coupling. Place two congruent disjoint coarse plaquettes in directions 2 and 3 in the planes x₁=d and x₁=d+1 near the first axis, with P based at zero. All bases of the first plaquette lie in B(P,d), and all bases of the second lie outside. Work in a fixed small patch about these plaquettes, translated with them.

On the repaired middle field X choose a common root o in the patch, fixed short transporters Tₓ from o to every doubled vertex x of the two plaquettes, and a small based fine plaquette loop Z at o. For the four directed links of each plaquette use target transporters Tₓ⁻¹Tᵧ, inserting Z between the two factors on one positively traversed edge of each loop. Reverse orientations by inversion. Both target loop products are conjugate to Z. On these eight links draw independently with density 1+λ Re(M̄V) in unit quaternion notation for target M, 0<λ<1. Elsewhere use Haar. All paths have bounded length independent of d. The densities integrate to one, are strictly positive and covariant, and the repair commutes with gauge change. This is an admissible base product for 2914. The example tests the general lemma, without claiming that this particular base average is the physical corner average.

Each link has conditional mean (λ/4)M by spherical symmetry. Given X the scalar parts of the two observed loop products are independent with identical conditional means (λ/4)⁴ Re Z. Their covariance is (λ/4)⁸ Var(Re Z)>0. Indeed two open sets of small fields near the identity have different loop traces and admit no requests, and middle Haar gives both positive mass. By integrating upper level sets of the first scalar variable, some event A on that plaquette has conditional probability above its unconditional value for some full exterior pin. Yet K²ᵤ(A) is constant in u by the Haar middle draw. The printed right side equals the unconditional value. This disproves unrestricted Lemma 2 even for arbitrarily large d. A buffer resolves the issue for the recursion.

## 6. Matching the actual healing theorem

Take the unit quaternion representation, the same length in the marks and the cells, and the corner average above. Denote by Wᵢ the drawn field at depth i in this section, by Xᵢ the repaired field, and take X₀=W₀. At depth i>0 generate marks from Wᵢ and set Xᵢ=repairList(cubesOf s q mᵢ) Wᵢ **before** drawing Wᵢ₋₁. Conditional on Wᵢ every zero-weight pattern has probability zero. The finite union over i is null. On every remaining history, root 2920's `repairRule_of_draw` applies verbatim to each pair. In particular it implies `RepairRule.far` and `RepairRule.split`, with

$$
r_c=(1+17(2(s+1))^2)r'=42501r'.
$$

This uses the exact same support rule at all depths. Near clusters cannot leave sequential overwrite errors. Root 2904 gives `cornerAverage_near`. Choose

$$
(w_0,s,q,\beta,n_1)=(3,24,74,37,6),\qquad A\ge74 .
$$

The checks in `healed` are 24≤24, 74≤74, 37≤37, 148≤2A and 37≤64. The repaired sides must exceed 51. Take r sufficiently small, using `exists_healingNumbers` with x=1 and multiplier 42501. It supplies positive r′, ε and nonzero k₁, independent of m and n₀. Do not fix k₁ independently of r. With m≥n₀+6+k₁, the theorem requires a consistent chain of centres cᵢ, each the parent of the next, and dist(P,c₀)+37≤A.

The energy premise is the sum of `cellEnergyAt` on sites within A·2ᶦ−37 of cᵢ at i=m, excluding the closed hole of radius 2ⁿ⁰. This counts ordered directions, hence twice the usual unoriented energy for the quaternion length. The second premise is a **sum of squares over levels and links**, bounded by ε. The theorem requires a noise estimate only on `NoiseNeeded` and only where Xᵢ₊₁ is r-clean within w₀. Bounding a larger deterministic set of links with this clean mask suffices. The conclusion is f(P)≤r/2, which excludes f(P)≥r. With the unoriented convention one may take c₃=ε/(2r²), c₄=ε/r² for these regions. No per-link noise cap was substituted for the square sum.

### A region that works even when the hole moves

The minimal buffer for the probability comparison need not contain the full region of a recentered application of `healed`. The following explicit enlargement avoids that issue. Take d≥320, 2ⁿ⁰≥d+2, m≥n₀+6+k₁. Write Oᵢ=2ⁱP. Use the fixed energy region D of radius 188·2ᵐ about Oₘ. Including a one-link collar it fits in the inner ball, since (2ᵐ−1)(d−128)≥188·2ᵐ+1 here. Let the candidate plaquettes be those based in the inner ball.

* With no rough candidate take cᵢ=Oᵢ and A=74. The energy of D suffices.
* For a rough candidate p with base within 75·2ᵐ of Oₘ, take cₘ at that base and project to parents. Rounding gives dist(cᵢ,Oᵢ)≤75·2ⁱ+1, by iterating the parent bound (distance+1)/2. Thus A=113 suffices at the top. The finest region fits in D. Its off-hole energy reads only links off B(p,d), since plaquette bases outside the hole are farther than d+1.
* If p is farther away, keep the centred A=74 region. Its finest sites and their plaquette links are outside B(p,d) by 2ᵐ≥d+2. This case needs no estimate near p.

In every case the noise tests are contained in the deterministic link-base balls of radii 190·2ⁱ about Oᵢ, i<m. This follows from the region bound A·2ⁱ+1−37 and the centre displacement. One can use the same noise event for all p.

Write Q=qⱼ₊ₘ(d), N for the candidate count, φ₀ for a uniform upper bound on the fine probability of a clean candidate set with **ordered** energy on D above ε, and ν for the uniform forward noise failure probability. For each p let Eₚ mean that the ordered energy on D from plaquettes **all four of whose links avoid B(p,d)** exceeds ε. Eₚ is unchanged under arbitrary refilling of that ball. Failure of the relevant off-hole energy test implies Eₚ. On the clean event Eₚ costs at most φ₀. Without the clean restriction it costs at most φ₀+NQ. Since B(p,d) is free, a rough p together with Eₚ costs at most Q(φ₀+NQ). This is exactly the resampling step of root 2912.

Consequently, for this enlarged fixed D, a direct union bound even gives

$$
q_j(d)\le \nu+\phi_0+NQ(\phi_0+NQ).
$$

Indeed on noise success a rough top forces either a clean candidate set with large energy or, for any chosen rough candidate p, the corresponding Eₚ. Other holes outside the chosen ball are already charged to Eₚ if they spoil the small-energy hypothesis. No separation of the other holes is needed in this version. Keeping the separate far-pair charge N²Q² from §11.1 gives its advertised weaker bound ν+(1+NQ)φ₀+2N²Q². This argument **changes the energy region in φ₀**. A physical bound proved only on the smaller central cone would not suffice. When invoking §7 with a larger comparison collar, enlarge d further to accommodate that collar before choosing n₀ and m.

## 7. Noise under the actual forward mixture

Here is a paper bound for the concrete quaternion density proportional to exp(aᵢ⟨M,V⟩), where M is the **unprojected** path average, t=|M| and H=M/t when t>0. This convention uses the real quaternion pairing. A trace convention with a factor 2 doubles aᵢ. On the clean mask the paths differ from M by at most the root-2904 spread σ. The 64 pairs and 16 endpoint pairs in `nearCost` and `endCost` give σ≤2(128+32)r=320r. For r≤1/640,

$$
1-t\le1-t^2=\sum_b w_b|P_b-M|^2\le\sigma^2,\quad t\ge1/2,
\quad |V-M|\le |V-H|+\sigma^2 .
$$

Set n=|V−H| on the deterministic region intersected with this clean mask and zero elsewhere. This verifies `NoiseWhereClean` even if the smaller `NoiseNeeded` set depends on the history. The mask is known before the current outputs are drawn.

For k=aᵢt, let Z(k)=∫exp(−k(1−Re g))dg. A clean link has E exp(k n²/4)=Z(k/2)/Z(k)≤2√2. To see the bound directly, the first coordinate of uniform S³ has density proportional to √(1−x²). With u=k(1−x), k³ᐟ² Z(k) is a constant times the integral of exp(−u)√u√(2−u/k) over [0,2k]. It increases with k. At k=0 the ratio is one. Given the finer field **and its marks**, the current links are independent. Taking successive conditional means, including the draw of the marks at each stage, gives

$$
\nu\le\min\{1,(2\sqrt2)^{N'}\exp(-a_{\min}\varepsilon/8)\},
\qquad N'\le4\sum_{i=0}^{m-1}(380\cdot2^i+1)^4 .
$$

For target δ it suffices that a_min ε≥8[N′ log(2√2)+log(1/δ)]. There is no unconditional independence assumption. Use this estimate within Kᵐᵤ before taking the exterior supremum. It is not a claim about a posterior sample with every coarse link fixed.

## 8. What remains

| Question | Status for this construction |
|---|---|
| Exterior likelihood, separated observations and the central comparison | Proved above for normalized local product kernels mixed by the specified rule. No false product identity is needed after marks are marginalized. |
| Deterministic H | The same supported histories satisfy the hypotheses of root 2920 with the displayed energy and noise budgets. |
| Physical concentration | The forward quaternion bound above is a paper proof. The concrete `AverageLaws` instance, noise integral and its connection to the physical ladder still need Lean formalization. Wilson's base case does not control φ₀ uniformly for interacting induced weights. The clean comparison, thresholds and scale budgets must hold uniformly. |
| Exchange across clean layers | Finite forward dependence does not imply mixing after conditioning. For the all-level route one still needs (A1) at joint outsides and (A2) or the clean convexity input with uniform constants. Keep auxiliary marks explicit for local factors. If strict positivity is required, use independent uniform seeds and threshold them deterministically from U, so link factors remain positive. This alone does not establish smoothness, convexity or the reflection hypothesis. |
| Subsequent alternatives | §11.11 leaves the classical tower (K) and the saving bound (Gₘ). The single large step of §11.12 replaces that route with random frames and leaves (K_L) and (G_L). Its frames are shared by neighboring links. Its claimed range 3L and its healing inequality belong to that different construction. |

## 9. Lean evidence and limits

The proposed modules preserve the general API of root 2914. The first proves localization and splitting of Bernoulli subset means, the two radius formulas, separation, transfer of a product through a tower, and the ratio comparison by integration. The second uses the actual `centres`, `repairList`, `cubesOf`, `markWeight` and `repairedKernel`. It proves the centre and link radii, pointwise exterior and joint pin integrals against any probability product measure, doubled torus distance, continuous thresholds and the clean-step identity with live warnings.

Both new sources were checked unchanged with Lean 4.35.0. The first used Mathlib directly. For the second I rebuilt the required subset of the upstream declarations and proofs, with short proofs of three torus-distance facts, under the original import name. There are no placeholder axioms. The checked probes use only propext, Classical.choice and Quot.sound or a subset. This focused check does not certify the full III import graph. The generic tower theorem takes single-step support and factorization on test functions as hypotheses. The passage from the concrete pointwise densities to those hypotheses by Fubini, the specialization to the full ladder and the invocation of H are given in the paper proof. No root registration or remote repository change was made.
