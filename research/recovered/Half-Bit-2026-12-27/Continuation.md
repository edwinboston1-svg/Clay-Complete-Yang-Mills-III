# Half-Bit Conjecture Hunch

**Continuation record for Edwin Boston • 27 December 2026**

The original universal claim fails even for one deterministic table used twice. The exact optimum is open. The latest physical problem I recovered asks for signed cancellation on one Wilson trial. No transfer from the finite-group entropy theorem establishes that cancellation.

## How the assignment changed

1. The opening discussion asked what made the conjecture worth pursuing. It connected the binary carry to residual uncertainty in parallel GHZ strategies and to the entropy cost of choosing representatives in a group extension. These motivated the search for a law covering all dimensions. The speculation about quantum correlations was not a proved universal lower bound.
2. [The explicit directive](https://chatgpt.com/c/6b2f6e21-2d64-83e9-b02b-8f048efac2af?src=history_search&messageId=bbb21b31-194e-41a3-aa28-f00748581e2a&historySearchQuery=prove+or+disprove) was “Then prove or disprove the half-bit conjecture for completely unrestricted nonlinear lifts in every dimension. No agents. Leave nothing remaining.” A single rigorous violation settles that universal statement. Classifying every smaller dimension or finding the first failing dimension would be further results.
3. After the disproof the task became finding the sharp replacement, its equality cases and the hypotheses under which a half bit survives. The investigations included Latin squares, a square-root multiplicity cap, scalar integer models, dependence, projections and nonsplit extensions. A second assignment developed around III's signed Wilson tests. The archived handoff closed one phase. [The explicit resumption](https://chatgpt.com/c/6b2f6e21-2d64-83e9-b02b-8f048efac2af?src=history_search&messageId=1e6a9c0f-8eaa-5b37-afac-7dd7c2dd3dbc&historySearchQuery=sharp+unrestricted) reported no further result from the Claude transfer. It called for an independent audit, a sharp bound or variational characterization, new methods and a precise account of what applies to III.
4. The later emphasis shifted to both electric–magnetic heads on the actual interacting measure. A sequence of papers narrowed the signed problem through observable records, physical pivots, spectral and heat methods, signed innovations and common-trial matrices. [The request concerning CG418](https://chatgpt.com/c/6b2f6e21-2d64-83e9-b02b-8f048efac2af?src=history_search&messageId=060ac23e-9a70-450a-9672-69af949ed1b4&historySearchQuery=same+localized) asks for a quantitative estimate or an admissible obstruction. [The proposed quadratic test](https://chatgpt.com/c/6b2f6e21-2d64-83e9-b02b-8f048efac2af?src=history_search&messageId=55be358b-913a-4478-9213-e4c627081079&historySearchQuery=same-coefficient) was explicitly a candidate for paper review. It carried no authorization to edit live proofs. The present instruction is to reconstruct context personally, without agents or delegated workers.

## Entropy results

Use bits. For independent uniform binary vectors $X,Y$ in dimension $n$, let $A=X+2f(X)$ and $B=Y+2g(Y)$ in $(\mathbb Z/4)^n$, $Z=X\oplus Y$ and $C=X\odot Y\oplus f(X)\oplus g(Y)$. The low and high digits of $A+B$ are $Z,C$, so
$$
H(A+B)=n+H(C\mid Z),\qquad c_*=\inf_{n,f,g} H(C\mid Z)/n.
$$
The same-table problem imposes $f=g$ while keeping the two draws independent. A table is fixed before either draw.

### The disproof and what caused it

The earlier report gave rank 67,108,864. The [smaller witness and Latin reductions](../../../Downloads/III-Claude-Handoff/papers/cont/III-Half-Bit-Exact.pdf) give **rank 400,000** with one deterministic table and $H(C\mid Z)<199999.6933$. Appending zero-high-bit coordinates costs exactly one half bit per new coordinate. Thus the violation persists at every larger dimension. No minimality follows.

The construction uses words of length 400,255 with counts $(1065,194326,204864)$ on three letters. A shared ternary linear label constrains the sums. A parity map and a covering argument select a representative in each parity class. The calculation bounds the entropy of the resulting sums without enumerating $2^{400000}$ rows. The certificate for the guaranteed deficit has endpoints 0.306747310449 and 0.306747336046. These enclose the certificate's numerical margin, not the exact entropy of a particular listed table. The paper also derives an infinite perturbative family with leading deficit $x^2\log_2^2(1/x)/\ln 2$ for its chosen parameters.

The Latin-square reduction preserves the deficit. For $R=800000$ a square $F(u,v)=\pi(u)+v$ violates the graph entropy bound by more than 0.6134 bits. For $R=1600000$ failure persists with $F,F^\top$ and XOR pairwise orthogonal. Here the square has order $2^R$.

### The sharp-constant program

For any joint law on two sections set $d=2n-H(X,Y)$, now using $X,Y$ for the section points. Under uniform marginals this is mutual information. Write $s$ for the infimum of limiting lower excesses $H(X+Y)/n-1$ as $n$ grows and $d=o(n)$. Repeating independent blocks gives $s\le c_*$. The strongest numerical bounds I recovered are
$$
H(X+Y)\ge1.3565893173n-222d,\qquad
0.3565893173\le s\le c_*<0.499950569676797127.
$$
The lower certificate has 1,693 rows. The upper witness uses eight integer masses and a transfer to sections. The same-table construction gives the same strict upper ceiling. Equality of the two optima remains open.

| Source in the [handoff](../../../Downloads/III-Claude-Handoff/Claude-Handoff.md) | What to retain |
|---|---|
| Optimal Half-Bit | Finite optimization against a fixed lift, two-sided computation for the scalar integer constants, and attainment for finite-entropy integer laws with infinite support. The scalar results cover specified block structures. A forest incidence graph and successive deletion of degree-at-most-two blocks occur in distinct statements. A scalar optimum cannot be substituted for a bound on arbitrary sections. |
| Uniform Lift Estimates | Uniform rounding and iteration estimates, a convex dual for a coupling bound with affine equality cases, and spatial estimates for structured projections. A dimension-independent iteration count leaves the rank free. |
| Rare Conditioning | A joint-law entropy deficit prices conditioning. An event of original probability $\rho$ costs $\log_2(1/\rho)$. Even sublinear deficit can change the sum entropy by a linear amount for particular pairs. With one input formed from successive quadratic blocks the bound is $3n/2-3n^{2/3}d^{1/3}$ against an unrestricted partner. |
| Regular Entropy | The improved intercept and penalty above supersede 0.356567085996 and 361608752. The report classifies 224 normalized extremizers among $2^{33}$ three-bit pairs and treats a recursive class. Small dependence relative to parity entropy preserves the scalar integer optimum. For a fair independent endpoint bit $U$, directed edge $V$, selected vertex $Z$ and shortest directed cycle $g$, the maximum of $H(U\mid Z)-H(V)/2$ is $\frac12\log_2(4/\min(4,g))$. |
| Growth Projection | For arbitrary independent mod-four laws put $D=H(X+Y)-\operatorname{av}H(X)$ and $B=\operatorname{av}[2H(PX)-H(X)]$, with $P$ parity and the average over inputs. Then $c_*=\inf_{B>0}D/B$. Bounded growth $D\le M$ allows an explicit finite rank reduction in the relevant range. The computable positive-penalty minima of $(D+\lambda(1+D)^2)/B$ decrease to $c_*$ without a proved convergence rate. |
| [Digit Drops](../../../Downloads/III-Claude-Handoff/papers/tower/Half-Bit-Digit-Drops.md) | For independent laws on $(\mathbb Z/2^t)^r$, $p_j$ is the mean entropy of digit $j$ given lower digits. The paper proves $D\ge c_*\sum_{j<t}(p_j-p_{j+1})_+$, including consecutive drops. The height truncation error is at most $1/(2L)$ through height $L$ at fixed rank. Thin adaptive linear disclosures can lose a positive fraction of credit on near-optimizers. A different optimizer or use of the discarded conditional mutual information remains possible. |

### Distinct meanings of half a bit

* **Nonsplit finite extensions.** For a surjection $G\to Q$, arbitrary sections $s_1,s_2$ and independent uniform quotient points $X,Y$, the [corrected theorem](../../../Downloads/III-Claude-Handoff/papers/exchange/III-Half-Bit-Extensions-Corrected.pdf) gives $H(s_1(X)s_2(Y)\mid XY)\ge 2(1-\gamma)\ge1/2$ bit **total**. The collision experiment samples two independent uniform factorizations of the same uniform product. At equality, half the products have a deterministic lift and the others have two equiprobable lifts. In the noncommutative case the section and orbit requirements matter. Splitting over an index-two subgroup alone is insufficient in general.
* **The square-root cap.** Let $N=2^n$ and $m_w$ count all ordered pairs, including diagonals. Put $B_n=N^{-2}\sum_w\min(m_w,\sqrt N)$. The [early crossing paper, p. 1](https://chatgpt.com/library/file/libfile_fde3_f-32311fde477c819187ba10dd94f9d9ed_78ed59bab5b08191b94c49438ccfef53) reports $B_n\ge1/(n+1)$ at **all ranks through 40**, including the fractional cap for odd ranks. It also proves this cap at every rank when one high rule is a quadratic plus a choice of two affine rules. If $(A',B')$ is a conditionally independent representation of the same sum, its key bound is $H(A,B')+10H(C\mid Z)\ge5.43905n$. Its unrestricted lower coefficient 0.356458657234 was later improved twice.
* **Why the cap mattered.** A strict Shannon violation forces exponential decay of the cap along tensor powers, so a subexponential lower bound over every even dimension would have settled the conjecture. The finite rank result alone does not do this. The corrected extension paper refutes $(n+1)B_n\ge1$ at 50,300,403,458. The [smaller witness](../../../Downloads/III-Claude-Handoff/papers/shrink/III-Single-Section-Cap.pdf) gives $(n+1)B_n<0.905$ at 4,920,000,000 and $<0.994$ at every larger even rank with one table per rank, sampled twice.

### The post-archive advance

[HB734](https://chatgpt.com/library/file/libfile_fde3_f-09d83bbffce881919b254d622ab986de_78ed59bab5b08191b94c49438ccfef53) gives an exact optimization for Rényi orders from support size through Shannon. Put $\alpha=t/(1+t)$, $g(t)=\inf H_\alpha(A+B)/n-1$, and $g(\infty)=c_*$. For fixed laws $p,q$ let $\Phi_t=\max_{\pi\in\Pi(p,q)}[H_\pi(X+Y)-tI_\pi(X;Y)]$, with independence at infinity. Write $\bar H$ for the mean input entropy and $\bar h$ for the mean parity entropy. Then
$$
1+g(t)=\inf_{\rm partial\ sections}\Phi_t/\bar H,\qquad
g(t)=\inf_{\rm mod\ four}(\Phi_t-\bar H)/(2\bar h-\bar H)
$$
with positive denominators. Coupling is an auxiliary maximization. The original section draws are independent. The first formula has the identical-law version. The second is stated for mixed tables. The integer comparison is one-sided.

* Finite support gives strict improvement over the independent output entropy at finite penalty when the latter is below $3\bar H/2$ on partial sections. A uniform gap in rank does not follow. Already $g(2200)<1/2$ even with identical tables, so the failure extends below Shannon order.
* For the three-letter family the Shannon excess tends to about 0.499950730775. The improved cap decay rate lies between 5.82615264 and 5.82626545 in units of $10^{-9}$, compared with about 5.811030738375 previously. The new exponent applies in probability and to a deterministic selection. The mean over all sampled tables is a separate question. [WQ916 §8](https://chatgpt.com/library/file/libfile_fde3_f-a323ca6e7ebc81919bf28bc0387a70be_78ed59bab5b08191b94c49438ccfef53) repairs the covering argument by using the squared occupancy deviation to get fewer than one quarter bad bins with high probability. Merely covering half gives a nonvanishing union bound.
* The exact disclosure identity keeps the information lost by a naive split. A smallest partial-support violation for coefficient $c$ must have $H(i,j\mid X+Y)>(1-c)[H(i)+H(j)]/2$ for every nontrivial deterministic first split into messages $i,j$. A way to exclude that ambiguity for large irreducible tables would be substantive progress. Local Wilson structure alone cannot justify rectangular independence.

**Open in entropy.** Find a matching rank-uniform lower bound and construction or a finite two-sided approximation with an effective rank error. Neither $s=c_*$ nor equality of the mixed and same-table infima has been proved. The Rényi limit from below does not settle the opposite limit involving rare conditioning.

## The Wilson assignment

The [6C4C54 audit](../../../Downloads/III-Claude-Handoff/source/SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md) specifies the growing-source experiment. Read §§2, 3, 6 and 7. Equation (5) is a charge input. Equation (19) there is a sufficient single-origin test. WQ916 (19) is a different first-passage condition.

### Which law and which price

Use natural logs and the ordinary periodic four-dimensional SU(2) Wilson probability $P\propto e^{-\beta\sum_p D_p}$ relative to product probability Haar, $D_p=2-2\Re U_p$ in quaternion notation. Write $A=U_{01}(x)$, $B=U_{kl}(x)$, $B'=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}$ and
$$
E_h(x)=8\Im A\cdot\Im(B'-B),\qquad \psi_h(x)=E_h(x)-P E_h(0).
$$
The labels F112 and F123 use $(k,l)=(1,2),(2,3)$. Preserve this **ordinary centering** after revealing, tilting or cutting.

Choose the head constants $c_h>0$, range, moment budget and exponential rate before the tuple. For each $n\ge1$, ordered list with repeats and fixed $0<\delta\le r_*$ take every sufficiently late level of the same $K(m)\ge m$ schedule with $R=\lfloor\delta/(16a_m)\rfloor$, $4\mid N$, $N>8R+8$, $\beta=\Theta_\delta(\ln R)$ in the stated range. Use all placements at physical separation at least $\delta/3$. One ordinary event per placement must work for all signs. Its complement costs at most $C_{n,h,\delta}e^{-\gamma R}$. The onset and prefactor can depend on the fixed tuple and separation. A union over arbitrary placements is not part of the requirement.

Let $u_j=\epsilon_j32R/c_{h_j}$, $H=\lfloor R/2\rfloor$, $d=(H+1)^4$, and $C_j$ be the sum of $\psi_{h_j}$ over $z_j+[0,H]^4$. Use $S=\sum u_j C_j$ and $X=d\sum u_j\psi_{h_j}(z_j)$. The simultaneous tilt is proportional to $e^{tS}P$ with its own denominator. With $A_j$ the radius average of ordinary conditional site means and $L_j$ the corresponding average of log conditional core partition functions, the signed variable is
$$
B_u=d\sum u_j A_j+\ln P e^S-\sum L_j .
$$
A common-event bound $P[1_G e^{B_u}]\le D_0^n$ is the rate-one target in this route. A fixed positive fractional exponent can pay the corresponding existential linear moment. The full source stays in every likelihood. Both positive integrated variance terms can be of order $nR^5$. Control at order $\beta$, separate positive prices, and ordinary entropy alone leave the central problem open.

### From the first handoff to one physical argument

The table records the mathematical claims of the papers with qualifications. The paper codes identify searchable titles in the user's ChatGPT library. Read later corrections before reusing an older proof.

| Stage | What was obtained and what it leaves |
|---|---|
| One Radius, Dyadic Radii, Master Wilson Handoff | A smallest-radius sufficient test, logarithmic sampling of the log partition part with the site average retained, cut transfer, and a capped dyadic criterion through order $R$ with one onset. Their input estimates remain open. |
| Interior, Typical Boundaries, Axial | The centered moment power improves from $5/4$ to $3/2$ with a logarithm for $p/\beta\le1$. Matched and crossed records distinguish typical adjacent full layers, blocking uniform total-variation contraction. This says less about a particular central direction. Selected long paths enjoy very small signed changes under the specified free internal rotations. The temporal $960/(\pi^4 t^{10})$ leading term in $\beta^2 C_h(t)$ comes with errors in a growing microscopic window. Extrapolation to $t=R$ is unsupported. |
| WQ916 | A finite binary disclosure equivalent at the same rate, using $O(n\beta^2R^{16})$ noisy readings or $O(nR^4\log(\beta R))$ exact cell decisions. The tail separates into directional entropy and signed crossing terms. First-passage and bounded-density tests leave a physical estimate. |
| PF417 | Prices measured before first crossing, refinement with bounded jumps, control of overshoot terms and a joint first-layer truncation. Fees must use the first predictable warning under the appropriate law. Summing every warning double counts. |
| [JC862](https://chatgpt.com/library/file/libfile_fde3_f-34549127b15c8191b7a4b9b74f56fb25_78ed59bab5b08191b94c49438ccfef53) | Complete path segments cover at least $nR^4/8$ links with superpolynomially small cumulative error. The corner distinguishes full tilt from the ordinary law. A detector reaches exponential accuracy using order $R/\ln R$ hidden links, and whole-layer replica swaps can still have large second moment. Equations (45)–(47) isolate the residual sufficient gradient budget. |
| LF274 | A compatible order turns each residual pivot into a fresh raw link or its isometric coordinate. Hard moving cuts and low angular frequencies can be costed. A large pinned force variance can coexist with zero response derivatives. An additional $nR^4/36$ links are handled with a modified inner-layer order. Do not freely add counts from different orders. |
| [SC581](https://chatgpt.com/library/file/libfile_fde3_f-831e86958b8881918d9f70c4cd49e495_78ed59bab5b08191b94c49438ccfef53) | A short observation test retains signed predictions and affinity losses. Premature squaring can cost at least order $R^4/\beta$ at one inward contact even after a column integration. The final conditional mean can be zero. |
| DS642 | Alternating conditional expectations preserve signed pairings. A polynomial filter pays the fast band. Large balanced or local divergence residuals rule out specified shortcuts. The auxiliary operator has no automatic physical spectral interpretation. |
| TM815 | The original update has a source-visible extremely slow mode and exponentially costly unsigned Poisson preimages. Regrouping the end layers controls the very slow interval of a different update. The signed intermediate band remains. |
| SB427, WV309, PR618 | Gaussian disintegration across seams and a graded transfer give the angular scale $\beta/R^2$. PR618 §2 repairs the unjustified maximum of two differential bounds for a shared output. The joint face count gives $12(e-e^{-1})\beta/m^2$. For the physical derivative $J_f$, $O(R^{-2})$ suffices under uniform allocation. $O(R^{-1})$ alone can cost $O(nR^2)$. Gauge averaging retains the signal. The conditional slow filter need not commute with the angular Laplacian. A signed wave comparison avoids that step. A first-shell lower bound obstructs fixed lattice-exponential screening, while polynomial suppression remains possible. PR618 recovers a supremum from conditional moments of order $O(\beta+\log\log R)$ and gives a late-time window result, without a floor at a prescribed endpoint. |
| HM762 | The bulk charges at saturation are $4$ and $8-2\sqrt2$ for 112 and 123. The leading volume cost survives subtraction before projection and disappears at the exterior terminal projection. Sampling separate labels can be costly. |
| SI904 | A backward signed innovation identity reaches through the next layer before the final shell, while deeper fields are integrated in the predictions. There is a short-source-interval obstruction and controlled deterministic quadrature. Prematurely squaring the interval does not bound the final paired mean from below. |
| [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53) | An evolving mixture removes a predictive reverse-entropy charge. Signed quadrature controls the remaining numerical fee. The actual likelihood difference has an ordinary trial mean-square upper cost $O_\delta(nR^3\log^5R)$. This is a gain over separate scores. The volume power and the trial supremum remain. |
| [CG418](../../../Downloads/III-Wilson-Same-Trial-Gram-and-Contact-Obstruction-20261227-CG418.md) | Common-argument reconstruction to fixed relative tolerance uses degree $O_\delta(\log R\log\log R)$ instead of $O_\delta(\log^4 R)$ and aggregate feature error at most $48\sqrt{2n}R^{-14}$. A five-face charge estimate with coefficient $30/29$ yields a divergent squared cost $\Theta(n\beta^2R^4)$ for independent trial arguments. The diagonal test remains open. |

### The exact calculation to resume

At an incoming history and **one** quaternion trial $z$, write $\nu$ for the normalized ordinary child and $Q$ for the normalized child with the full simultaneous source. If $F$ is the tangent force from the six detours, form
$$
L=QF-\nu F,\qquad C=\operatorname{Cov}_{\nu}(X,F)-L .
$$
Take the vector in one invariant frame. Keep every earlier box and disclosure in the history, including an incomplete record. Preserve the likelihood subtraction before taking a norm. Fully held faces cancel in the derivative but still affect the normalized child densities. Noise evidence and moving cut derivatives need their own terms.

For shell $j$ let $\omega=(R+1-j)/R$. JC862 (46) asks for the following **sufficient** bound for every sign off the stated common exceptional set,
$$
\frac{\pi^2}{8}\sum_i\left[\omega_i\sup_z |L_i(z)|^2+
\omega_i^2\sup_z|C_i(z)|^2\right]\le C_* n .
$$
There are at most $2304nR^4$ residual pivots in the quoted count. The likelihood entry stays even when the site and likelihood cancel exactly in the second entry.

CG418 (8)–(11) define ordinary and tilted cavity integrals $a,b$ and the ordinary site insertion $x$. For $H_*=a^2b$,
$$
J_L=a(a\nabla b-b\nabla a),\qquad J_C=b(a\nabla x-x\nabla a)-J_L .
$$
For the exact features $L=J_L/H_*$ and $C=J_C/H_*$. In the finite polynomial approximation write $\mathcal G_\ell(w)=\int_{S^3}vv^\top w\,dz$ on polynomial restrictions modulo the sphere relation. **CG418 (51)** asks for
$$
\mathcal G_\ell(|\widetilde J_L|^2)\preceq a_i^2\mathcal G_\ell(\widetilde H_*^2),\qquad
\mathcal G_\ell(|\widetilde J_C|^2)\preceq b_i^2\mathcal G_\ell(\widetilde H_*^2),
\qquad \sum_i(\omega_i a_i^2+\omega_i^2b_i^2)\le Cn .
$$
Here $a_i,b_i$ are costs. The same polynomial square must multiply all three pieces of the signed numerator, including $-2b(a\nabla x-x\nabla a)\cdot J_L$. For the outer shells this mixed term is essential. The reduced inner-shell route (53) also needs compatible schedules, orders and both deletion costs. Splitting the arguments generates an obstruction to a stronger test. It leaves (51) undecided.

**How to read the last proposed comparison.** On a fixed linear coefficient space the inequality $|c^\top A c|\le k\sqrt{(c^\top F c)(c^\top G c)}$ for all $c$ and positive semidefinite $F,G$ is equivalent to the two signs of the symmetric matrix order against $k(\tau F+\tau^{-1}G)/2$ for all $\tau>0$. Minimize in $\tau$ for each vector, taking a limit at a null. In (14) the squared numerator and denominator are already ordinary quadratic forms on polynomial coefficients. Introducing two copies of the denominator merely recovers the old order. To gain anything one needs a Wilson-specific comparison controlling the signed cross term with the required costs. A product of norms alone loses its favorable sign. Lifting a restricted set of trial vectors to a full space can demand more than the physical statement.

### Corrections and integration boundary

* [Scalar audit](../../../Downloads/III-Claude-Handoff/audit/Scalar-MSE-Audit.md). With independent fresh signs for every coordinate and occurrence, inverse links $q,\bar q$ read once each have fixed-field MSE $64-\sum_a q_a^4$. It is 63 on an axis, 63.75 at the balanced quaternion, and 63.5 averaged over Haar. The formula giving 63 for every $q$ uses a different channel. The free Haar internal-gauge formula requires intact invariance. Repetition or favorable stopping can change the posterior. The bound $4(B-1)/15$ with $B=\prod_j(1+15/m_j)$ survives under its stated noise assumptions.
* For iid matched and crossed samples retain the factor $1/2$ in $I\ge-\tfrac12\ln\mathrm{BC}$. A deletion under one law cannot be charged as a deletion under the other without a comparison. See the [clarified relay](../../../Downloads/III-Claude-Handoff/III-Axial-Relay-Clarified.md) and the [repository audit §9](../../../OneDrive/Desktop/III/DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md) for the older stopped-score qualifications.
* The [master ledger §§3–4](../../../OneDrive/Desktop/III/DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md) at d8f102ca98 separates root 2769's exponent-five heads from [root 2908](../../../OneDrive/Desktop/III/LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean) with further mixing and exponent four on the designated curvature channels. The latter has bounded curvature tilts and its own joint H6 requirement. It still needs hypotheses on a single tower, including the cold schedule, continuum control, reflection and rotations, Ward and charge relations and expansion clauses. A result about one of these experiments does not automatically prove the other. No continuum or all-groups mass gap follows here.

## Verification and limits of recovery

The original [chat](https://chatgpt.com/c/6b2f6e21-2d64-83e9-b02b-8f048efac2af) was rate-limited when opened in full. Indexed messages, including the user's directives above, remained available. The local handoff, fourteen archived PDF texts, the digit paper, the later library papers, the downloaded CG418 text and III's ledger supply the record. This is a reconstruction from those sources. A missing exchange or a detached revision remains possible.

I checked the SHA-256 manifest of the extracted archive, all 38 entries, and the separate 6C4C54 source in III. The downloaded CG418 SHA-256 is 6ec67b54673f7526e1c9f0eaad0bba1a0066687a1a7d5630873ababc742abdeb. Its [library copy](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53) has the same title and closing scope. [Fresh replay output](Replay.txt) covers the two original finite checks, the regular-entropy lower and upper certificates, both smaller cap checks and the scalar audit. No new Lean build was run. The CG418 report describes 32 auxiliary declarations in an isolated chain. The physical analytic arguments and the missing bound are outside that verification. This review made no change to III's proofs, build queue, roots, commits or persistent memory.
