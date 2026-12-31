# Stopped rough rows and a divergence test for the mixed Wilson score

27 December 2026. Paper proofs, local master. Use [E, §§1–5](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) at `34af929792045badd73e408e0a35fc22c7490bbe` and [S, §§5–7](SphericalTransportAndTheProjectedWilsonScore4D.md#L155) at `84e48a50134b597d92572511f0bce8e3d4904718`. The letters E and S preceding equation numbers refer to those papers. The results below are about explicit probability laws. A cost for a comparison method can diverge even when the quantity compared stays bounded.

## 1. Laws, rows and the stopped sum

Take the ordinary full-trace Wilson probability $\mathsf W$ on the periodic $N^4$ box with Haar links and log weight $2\beta\sum\operatorname{Re}U_p$. Use $4\mid N$, $1\le\beta\le N$, $N>8R+8$, $R\ge10^5$. At $z$ let $C$ consist of the $J=4[(2a+1)^4-(2a-1)^4]$ positive links **based** at sup radius $a=\lfloor3R/5\rfloor$. Hold the exterior $y$ beyond $b=\lfloor4R/5\rfloor$. The source for each $(k,l)=(1,2),(2,3)$ and $\epsilon=\pm1$ is
$$
 S=\epsilon\lambda\sum_{v\in z+[0,\lfloor R/2\rfloor]^4}
   (E_h(v)-\mathsf W E_h(0)),\qquad \lambda=32R/c_h,\qquad h=(1,k,l),
$$
with $E_h$ from (E1). Write $d=(\lfloor R/2\rfloor+1)^4$. Use the ordinary expectation $\nu_y$ inside $b$, the maximizer $y_*$ of $\nu_y e^S$ for this sign, $D_y=B_y-B_{y_*}$ for the change of crossing log weights, and
$$
 \nu_t=e^{(1-t)S+tD_y}\nu_{y_*}/\nu_{y_*}(e^{(1-t)S+tD_y}),\qquad 0\le t\le1 .
$$
These endpoints are the tilted ball at $y_*$ and the ordinary ball at $y$. At fixed $t$, the contact law is the marginal of this **one** probability. When comparing laws at a common prefix the KL chain rule in (E5) averages the entire row charge under the ordinary prefix law.

For edge $i$ let $A_i=\beta\sum_{j=1}^6 a_{ij}$ be its staple in the ordinary field, $a_{ij}$ unit quaternions oriented so the conditional exponent is $2A_i\cdot q$. Define the fixed event
$$
 B_i^0=\{|A_i|<6\beta(1-d_0)\},\qquad 0<d_0<1 .
$$
Use the filtration of exact contact links in prescribed order, with $y$ given or included initially. In the ordinary-first comparison the hidden ordinary completion has exactly the original conditional law at the prefix $\mathcal F_{i-1}$. For a pair of free bare rows the KL is bounded by $\tfrac12|A_i-A'_i|^2\le72\beta^2$ by (E3), even if the other row is rough. Thus the bad part of the **latent positive upper bound**, conditionally averaged at this prefix, is at most
$$
 72\beta^2\,\Pr(B_i^0\mid\mathcal F_{i-1}).                              \tag{1}
$$
In fact $48\beta$ suffices by the log-density oscillation bound $4|A_i-A'_i|$. Neither number is an assertion that the predictive KL has this much bad part. The posterior subtraction precedes any such identification. These statements use that no contact star touches the source or the changed boundary. The whole-pair Haar construction of E preserves $|A_i|$.

Let $a_i'\ge0$ be fixed, and let $\sigma_i$ be stopping times of a common discrete filtration in one law. For deterministic order use $\sigma_i=i-1$. For adaptive order the identity of the next edge must be decided at the prefix and each edge used once. If $H=\sum_i a_i'\Pr(B_i^0)<\infty$, the process
$$
 Z_j=\sum_i a_i' E[1_{B_i^0}\mid\mathcal F_{j\wedge\sigma_i}]
$$
is a nonnegative martingale of mean $H$. This follows by stopping each bounded conditional expectation. The same conclusion holds for a countable family by conditional monotone convergence. At each time the already frozen terms are bounded above by $Z_j$. Doob gives
$$
 \Pr\!\left(\sup_j\sum_{\sigma_i\le j} a_i'
              \Pr(B_i^0\mid\mathcal F_{\sigma_i})\ge h_0\right)
 \le H/h_0\quad(h_0>0).                                                   \tag{2}
$$
For a countably infinite horizon pass first with a strictly smaller threshold and then take its limit. One can also use Markov on the increasing frozen sum. At $H=0$ the sum vanishes almost surely. A common-time price uses the unstopped martingale. An all-time bound on that martingale alone does not bound the sum at different freeze times.

The same proof at a fixed $y$ uses $H_y$, at a retained law its own mean, and at a tilted law the true tilted mean. A cut such as $G^\pm$ of E §5 is already known at $y$ and leaves the filling unchanged. On averaging over retained ordinary $y$ one can divide the uncut bound on $H$ by $\pi(G)$, where $\pi$ is the ordinary exterior law. The tilted exterior has density $(\nu_y e^S)/(\mathsf W e^S)$ against $\pi$ before restriction. One cannot substitute the ordinary deletion cost or conditional probabilities into that law. A held fine link inside a star, a noisy datum reading it or a charge depending on it can change the row in (1). Incomparable histories require new disintegrations. For (S16) the laws at different $t$ are different. A bound in each does not supply an all-$t$ event with the same cost.

## 2. A lower bound at every contact prefix

Here is an obstruction to the **additive** price, including the proposed $H\to0$ test. For $0<d_0\le1/5$ one has, uniformly for every contact prefix,
$$
 \Pr(B_i^0\mid\text{prefix})\ge
 p_\beta=\frac{8}{3\pi^3}\,500^{-3}\exp[-15.624\,\beta].                    \tag{3}
$$
This holds under both endpoint fillings and every $\nu_t$, both signs and both heads, and even given the entire contact and the stated exterior. It holds for the explicit positive kernels for every choice of pins, or almost surely for abstract versions. A fortiori it holds under $\mathsf W$ and the exterior cuts of §1. It concerns the event in the field whose conditional probability is taken.

**Geometry.** For the row $e=(x,x+\hat i)$, if the terminal vertex is off the contact layer, select a transverse positive link $f$ based there in a forward face through $e$. Otherwise some transverse coordinate of $x$ has absolute value $a$ in the centered lift. Select the parallel link $f$ based one step farther out along that coordinate. In both cases $f$ is off the layer, it is in exactly one of the six staples, and all faces through it are strictly between the source and the crossing faces. This is the free neighbor of E §6. It is not read by the entire contact filtration. Condition on all links except $f$, including $e$. The other five staples have fixed sum $v$, $|v|\le5$. The sixth, $q$, is an isometric image of $U_f$, with density proportional to $e^{t' n\cdot q}$ against normalized Haar, $0\le t'\le12\beta$, $|n|=1$. This is also its law for the mixed interpolation with the stated pins. The normalizer is at most $e^{t'}$.

**Cap.** Choose $u=v/|v|$ when nonzero and any unit vector otherwise. There is a unit $q_0$ with $u\cdot q_0\le-0.30$ and $n\cdot q_0\ge-0.30$. Use $n$ if admissible, otherwise use axial coordinate $-0.30$ along $u$ and the perpendicular direction of $n$ if defined. For $|q-q_0|\le1/500$,
$$
 |v+q|^2\le |v|^2+1-0.596|v|\le23.02<4.8^2,\qquad n\cdot q\ge-0.302 .
$$
The quadratic is maximized at an endpoint of $[0,5]$. The Haar cap bound follows by integrating $(2/\pi)\sin^2\theta$ up to angle $1/500$. The row density there is at least $e^{-1.302t'}$. Integration over all other links proves (3). No common direction for the cap over completions is needed.

At the SU(2) slope $c_1=11/(6\pi^2)$, $15.624 c_1<2.903<3$. See [the explicit evaluation](Aperanton/AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean#L1093) and [the schedule](Aperanton/TwoLoopRescaledSchedule4D.lean#L246) at `31d9b6d6ab0d5a31a0199ed1740f25d7b911bb81`. For each fixed physical $\delta>0$ in (E1), $\beta=c_1\log R+O_\delta(1+\log\log R)$, so $Jp_\beta\ge R^{3-15.624c_1-o(1)}\to\infty$. Thus even a constant price per bad row, charged at its conditional probability, fails on **every** complete record for this threshold range. This applies in particular to $72\beta^2$ and $48\beta$. It leaves the vanishing **fraction** in (E8) consistent, and places no lower bound on an optimized paired cost, actual KL or signed covariance.

The conclusion also applies to actual counts. Select greedily row bases at mutual sup distance at least six, discarding at most $4\cdot11^4$ rows per selection. Their chosen $f$ have disjoint stars and no one of them enters another selected staple. Given all other links they are independent under the same kernels. For $m\ge J/(4\cdot11^4)$ selected rows the probability of no bad one is at most $e^{-mp_\beta}$. The probability of fewer than $mp_\beta/2$ bad ones is at most $\exp[-(1-e^{-1}-1/2)mp_\beta]$ by the negative exponential moment at one. Both bounds hold even given $C$. The event is not required to be readable from $C$ for (3) to obstruct its **posterior price**. We have not established the same obstruction at arbitrary larger $d_0$.

## 3. A constructive variational identity on the actual fibers

For each $t,y$ put $A=D_y-S$, $A_0=A-\nu_t A$ and let $w=w_t$ be the positive smooth density of the full ball relative to product probability Haar. Write $D_{e,a}$ for the derivative at $q\mapsto e^{ra}q$, with $a$ one of the three standard unit imaginary basis elements. Let $D^*v=\sum_{e,a}(-D_{e,a}v_{e,a}-v_{e,a}D_{e,a}\log w)$ sum only over noncontact **integrated** links. The exterior $y$ is fixed data. Then
$$
 \boxed{\ \min_v \nu_t (A_0-D^*v)^2
      =\operatorname{Var}_{\nu_t} E_t[A\mid C]\ }.                         \tag{4}
$$
There is a minimum over smooth fields, without any norm constraint. Integration against Haar at the varied coordinate shows $E_t[D^*v\mid C]=0$, and the two summands in the decomposition into contact mean and centered remainder are orthogonal.

Here is an explicit attainment argument that also works with only a subset $I$ of free coordinates. Let $P_I$ average in the **conditional Wilson law** of $I$ at its complement. Put $F=w(A_0-P_I A_0)$, which integrates to zero over the Haar product of $I$ for every complement. In an ordering of $I$ telescope $F$ by successively Haar averaging one further coordinate. Each difference $f_e$ has Haar mean zero in $q_e$. For Haar $g$ take its shortest imaginary logarithm $X(g)$, of length at most $\pi$ with any choice at $-1$. With the other coordinates fixed use
$$
 w\,v_{e,a}(q)=
 \int X_a(g)\int_0^1 f_e(\exp(sX(g))q)\,ds\,dg .
$$
Derivatives in the links pass through this integral by compactness and the uniform bound on $X$. Summing $D_{e,a}$ differentiates the path in $s$ and gives $\int f_e(gq)dg-f_e(q)=-f_e(q)$. Thus $D^*v=A_0-P_I A_0$. For all noncontact coordinates the exact residual is $E_t[A_0\mid C]$. The required conditional integrals are smooth because the denominator is positive. The construction uses full link variables. Gauge fixing with constraints, a cut that disconnects the fiber, or holding a coarse field inside it requires a separate argument. A cut depending only on $y$ leaves this proof intact. Averaging a trial field under a common symmetry preserving the data, density and score, using the differential action on its components, preserves the divergence formula and cannot raise the squared cost.

This attainment formula alone costs the unknown projection. A computable partial removal uses (S14)–(S15). Take $I$ to be one parity of the selected $l$-links in that proof. They are the positive links with source bases satisfying $x_0,x_k\ge1$ in translated coordinates. With $Y=\epsilon\sum E_h(v)$, the four signed magnetic terms using each such link are $b_e\cdot U_e$ and $|b_e|\le32$. No same-parity pair shares a term or face. The conditional exponent at the link is
$$
 h_e\cdot U_e,\qquad h_e=2\beta\sum_{j=1}^6 a_{ej}+(1-t)\lambda b_e .
$$
Both the log normalizer and its derivative here are those of this full $h_e$. The single-variable construction applied to
$-\lambda b_e\cdot(U_e-E_{h_e}U_e)$ in its own normalized density, summed over the parity, gives precisely $A_0-P_I A_0$. The coefficients and normalizers depend on other links, but the adjoint at $e$ differentiates only in $e$. In particular $D_y$ remains in the residual with its sign. For $0\le t\le1/2$ at all sufficiently late levels, averaging the two parities removes at least $c_0 d/100$ in squared norm by the proof of (S14), $c_0=1/[16(64e)^2]$. One may average the fields themselves by convexity. This is a guaranteed reduction of the true squared cost. It gives no small upper bound on the remainder.

## 4. What local trial fields can and cannot buy

The next estimates hold for either head, either sign, all exterior pins, $0\le t\le1/2$, at sufficiently late levels for each fixed physical $\delta$. They also hold for the explicit conditional law at every contact value. Write
$$
 U_R=144/R+\frac{24}{\lambda}
           (24\beta+3\log R+\log(3\pi^3/8)).
$$
The maximizing field and cap proof of (S15) give the stronger expectation estimate
$$
 E_t[16d-Y\mid C]\le d U_R .                                               \tag{5}
$$
Indeed relative to the normalized law with $tD_y$ and no $S$, remove the constant centering from the tilt. Nonnegative relative entropy gives $(1-t)\lambda E_t[Y\mid C]$ at least the conditional log partition. Use its lower bound from the simultaneous caps of radius $1/R$ about the alternating field of (S15), on at most $12d$ links. This proves (5) with no differentiation of a one-sided bound. In particular $U_R=O_{h,\delta}(\log R/R)$.

**Missed stars.** Let $I$ contain the directions of a trial field, with no restriction on which links its coefficients read. Let $L_0$ be any deterministic subset of the selected $l$-links above such that for each member the four magnetic terms through it are supported entirely outside $I$, and that no Wilson plaquette through a member reads $I$. In particular the member itself is outside $I$. For $R$ large enough that $\lambda\ge\beta\ge1$,
$$
 \nu_t(A_0-D^*v)^2
 \ \ge\ \tfrac12 c_0(16/45)^2\big(|L_0|-d U_R/8\big)_+ .                 \tag{6}
$$
In fact one can replace $D^*v$ by the best fit on $I$ using §3. Its residual $P_I A_0$ contains the exact four terms at each member. By the extra plaquette condition the conditional measure of $I$ is independent of the values at these members once all other complementary links are fixed. All action terms involving a member cancel out of this conditional normalizer. Upon holding everything except one parity of $L_0$, $P_I A_0$ therefore varies by the sum of $-\lambda b_e\cdot U_e$ for precisely that parity. Conditional independence and the axial variance bound used in (S14) give at least $c_0(16/45)^2$ per member with $|b_e|\ge16$. The expected number lost from $L_0$ is at most $d U_R/8$ by (5) and $\sum(32-b_e\cdot U_e)\le2(16d-Y)$. Average the two parity bounds. This proves (6), including after conditioning on $C$, by conditional Jensen and total variance. Thus variations confined to a collar away from the source, or to finitely many local patches of bounded radius, leave a volume-order cost. The conclusion concerns the **directions** varied. It does not follow from local dependence of coefficients alone.

**A size test even for nonlocal fields.** With the Euclidean norm on the list of left derivatives one has the pointwise bounds
$$
 |\nabla S|^2\le 10^6\lambda^2(16d-Y),\qquad
 |\nabla D_y|^2\le 10^8\beta^2 R^3 .                                      \tag{7}
$$
For the first inequality each of the $2d$ signed terms $f$ is at most eight and is a bilinear pairing of words with total length at most ten. Along any unit change of one link the second derivative is bounded by $8\cdot10^2$, counting repeated occurrences. Taylor at step $f'/800$ gives $|f'|^2\le1600(8-f)$. Each term uses at most ten links, each link belongs to at most twenty terms by translation of the at most twenty occurrence slots, and there are three colors. Thus $3\cdot20\cdot10\cdot1600\le10^6$ suffices. For the second inequality use at most $5000R^3$ crossing faces as in S §6, six occurrences at a link, four links per face, and derivative $\le4\beta$ per changed face per color.

Set $V=\nu_t A_0^2$ and $e_v=\|A_0-D^*v\|_{2,\nu_t}$. If $e_v\le\sqrt V/2$, integration by parts gives
$$
 \|v\|_{2,\nu_t}\ge\frac{V}{2\|\nabla A\|_{2,\nu_t}}
 \ge\frac{c_0 d/100}{2\sqrt{2\cdot10^6\lambda^2d U_R+2\cdot10^8\beta^2R^3}}
 \ \gtrsim_{h,\delta}\ \frac{R^{3/2}}{\sqrt{\log R}} .                    \tag{8}
$$
Indeed $\nu_t(v\cdot\nabla A)=\nu_t(A_0 D^*v)\ge V-e_v\sqrt V$ and $V\ge c_0d/100$ by (S14). A bounded integrated residual over the path would require the size test on all but $O(R^{-2})$ Lebesgue measure of the first half of the path, by Markov applied to $e_v$. Large fields are allowed by (4). This is a necessary condition on a trial construction, with no lower bound on the projected score itself.

The ordinary site calculation uses a local Haar derivative of size $\sqrt{p/\beta}$ with the full ordinary Wilson logarithmic derivative. On this path the adjoint adds $-v\cdot[(1-t)\nabla S+t\nabla D_y]$ relative to the base at $y_*$. In the magnetic stars the first coefficient is of order $\lambda$ before angular projection. The ordinary frame estimates cannot simply be used for these altered distributions. A new estimate would need to pay these terms in the same residual and suppress the contact dependence left by the conditional averages. A sufficient target is $\int_0^1 e_v\,dt\le\pi-\epsilon_0$ with $\epsilon_0>0$ fixed before the physical displacement, outside ordinary $y$-mass $C_{h,\delta}e^{-\gamma R}$ for each sign. Then (S13) gives $z_1(y)/z_1(y_*)\ge\sin^2(\epsilon_0/2)$ and the common radius-$R$ price $\log2-2\log\sin(\epsilon_0/2)$ off four times that mass. None of (3), (6), (8) obstructs this projected target. They delimit methods for reaching it.

## 5. Reconciliation with the harmonic contact comparison

Roughness uses $d_0=23/24$, so $B_i=\{|A_i|<\beta/4\}$. Equation (3) concerned $d_0\le1/5$, for which the bad set contains $\{|A_i|<4.8\beta\}$. A lower bound for the larger set does not apply to the smaller one. The shell, full-trace action, quaternion norm and the SU(2) slope agree.

I checked the distinct-faced estimate at `8fc7dd37cc657cf64c9da8dea95c263292e29952`, `DOCS/WILSON_CONTACT_ROUGHNESS_20261227.md` lines 99–110 and `DOCS/WILSON_THREE_FIFTHS_SHELL_20261227.md` lines 5–76. Its prefix scope is explicit at `5573ecf58497e1b92adf9b0d91e5ad8249c9e278`, `DOCS/WILSON_CONTACT_PREFIX_HANDOFF_20261227.md` lines 5–17. The two commits are cited by object ID in the shared repository. The proof below uses the master [graded mesh theorem](Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2782) at `a249012fa059fca94ca081cfb130ffe3358e029e`, definitions at 2461–2470 and theorem `Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D.exists_filling_of_box` at 2782–2787. Its exponent $4/5$ suffices. The application to probabilities and the harmonic transfer below are paper arguments.

### Fixed-patch probability

For the six detours $a_j$ of a link $q$ set $u=|\sum a_j|$. The six incident deficits $D_p=2-2\operatorname{Re}U_p$ sum to $12-2q\cdot\sum a_j\ge12-2u$. The sum of $|a_i-a_j|^2$ over unordered pairs equals $36-u^2$. Omit the three opposite pairs, losing at most 12. For each remaining pair the two detours differ by the four other faces of one cube. Move the middle axial edge across the first shifted axial face, move each endpoint corner, then use the other shifted axial face. The triangle inequality and Cauchy give a bound by four times the sum of those four deficits. The two endpoint faces identify the signed transverse pair and endpoint. A shifted axial face identifies the transverse shift and the other signed step along its span. These 48 faces are all distinct and disjoint from the six. They lie in the radius-one cube of the base. Its energy on $B_i$ is therefore at least
$$
 g=18-2(1/4)-(1/4)^2/4=1119/64 .
$$

For a field with that energy at radius one, write $s_j$ for the contained energy in the cube of half side $8^j$. With $\eta=1/4$, suppose every change of the inner links at the first $m$ larger radii saves less than $g-\eta/2$. Apply the graded mesh theorem at $k=3j$ with $D=s_{j+1}-s_j$. In this lift, a square touching an inner link is contained in the corresponding cube by the strict transverse inequalities in `InnerLink`. A field can be extended arbitrarily by unit links off the lift. The theorem therefore implies
$$
 v_j=s_j-g+\eta/2\le C\min(D,D^{4/5}),\qquad v_0\ge\eta/2 .
$$
Hence $v_{j+1}\ge(1+1/C)v_j$ and $v_{j+1}/C^5\ge(v_j/C^5)^{5/4}$. Once $v_j/C^5\ge2$ this last iteration outgrows the elementary face count $s_j\le1944\cdot4096^j$. A fixed finite $m$ suffices. Consequently, for every complement of this fixed patch, the energy of each configuration in $B_i$ exceeds the minimum by at least $g-\eta/2$. No simultaneous measurable choice of repairs is needed.

Let $l$ be the number of free patch links. The product of chord caps of radius $\eta/(96l)$ around a minimizer costs at most $\eta/2$ extra energy, by at most $6l$ affected faces, telescoping four factors and the Lipschitz constant two for $D_p$. Its Haar mass is positive and independent of the environment. The normalized comparison of numerator and denominator now gives
$$
 \Pr(B_i\mid\text{patch complement})\le q_\beta=C_*e^{-1103\beta/64}.        \tag{9}
$$
All fixed patches fit strictly between source and boundary eventually. The bound therefore holds at **every initial** $y$, including $y_*$, in both endpoint laws and each mixed law. It holds also for a full simultaneous tilt of separated cores. External $G^\pm$ are fixed on the patch complement. It does not require the internal posterior after contact pins to satisfy (9). The constants can be very large, and no numerical onset follows from the existential mesh constant. For fixed $n,\delta$ take the onset so all patches fit, then allow all later levels and all placements at physical separation $\ge\delta/3$. The source-free part of the proof is uniform in all signs and interpolation parameters.

### Actual prices under their own laws

With $\alpha=1103\cdot11/(64\cdot6\pi^2)=3.2013800029\ldots$, the exact schedule with bounded remainder gives
$$
 Jq_\beta=O_\delta(R^{3-\alpha}(\log R)^{-51\alpha/121}),\qquad
 51\alpha/121=1.34934198\ldots .
$$
Each endpoint separately has expected bad count at most $J q_\beta$ at every initial exterior, by disintegration before the first reveal. Thus (2) applies to the ordinary charge with $H\le72\beta^2 J q_\beta=o(1)$. At $\sqrt H$ this gives a vanishing record exception, generally only polynomial. For the actual integrated KL comparison no record deletion is needed. Equations (E3)–(E5) and the clean split imply
$$
 D(Q_y\Vert P)\le24\beta J\,\mathcal A_y F+72\beta^2 Jq_\beta,                \tag{10}
$$
where $Q_y$ is ordinary contact, $P$ is tilted maximizing contact and $F$ is the common-link six-staple squared discrepancy in E (4) with a legitimate joint completion at that prefix. $|A_i|\ge\beta/4$ implies $6\beta^2/|A_i|\le24\beta$. This **removes the extra moment** from E (10) for this choice of threshold. It still needs the first moment $O((\beta J)^{-1})$ outside the appropriate set of ordinary exteriors.

For a direct check on the predictive quantity, write $a_i,b_i$ for the two full predictive densities at the same prefix. Each is a mixture of normalized bare kernels with log density between $-24\beta$ and $24\beta$. Consequently for an actual ordinary field $U$,
$$
 E_{\nu_y}\sum_i 1_{B_i(U)}
       \left|\log(a_i(U_i)/b_i(U_i))\right|
 \le 48\beta J q_\beta .                                                    \tag{11}
$$
This bounds a bad-indicator contribution to the actual log ratio, even though the event need not be visible at the prefix. The reverse version uses the other field under its own law. Formula (11) alone would not justify removing bad latent mass inside the logarithm. A tilted event averaged under ordinary prefixes is a different probability.

### Harmonic removal and a finite path test

Take any two of the normalized laws above and use their own prefix densities $p,q$ relative to the same contact Haar product. Use $a,b'$ for predictive densities at that prefix, and $H(p,q)=2pq/(p+q)$ extended by zero at the origin. Direct subtraction using both unit masses yields
$$
 H(p,q)-\int H(pa,qb')
 =\frac{2p^2q^2}{(p+q)^2}\int\frac{(a-b')^2}{pa+qb'} .                       \tag{12}
$$
Replace $a,b'$ by the two subdensities $a_g,b_g$ keeping only their own environments with $|A_i|\ge\beta/4$, and the first term by $H(p\int a_g,q\int b_g)$. There is no independent renormalization. The resulting loss is nonnegative by homogeneity and concavity. Each of the two subtracted quantities falls by a number in $[0,2(p\pi_p+q\pi_q)]$, where $\pi_p=1-\int a_g$ and $\pi_q=1-\int b_g$, since both partial derivatives of $H$ are in $[0,2]$. Their **difference** changes in absolute value by at most the same bound. Integration and summation over the $J$ prefixes cost at most $4Jq_\beta$ by (9). This verifies the harmonic removal calculation communicated by Roughness. It includes the ordinary $y$ versus tilted $y_*$ pairing even when those boundaries differ. A total clean loss at most $1-\eta_0$ gives affinity at least $\eta_0-4Jq_\beta$, since the harmonic mean is bounded by the geometric mean. The partition ratio is at least the square of the positive part by (E2).

Here is a way to retain the signed score on the **actual** path without paying its raw range on the exceptional latent rows. Subdivide $[0,1]$ into $K$ steps. At a step from $t$ to $t+h$ write $A=D_y-S$, $W=e^{hA}$, $k_i(x)$ for the bare row density at hidden environment and $E$ for $\nu_t$ conditioned on the current prefix. Then
$$
 a(x)=E k_i(x),\quad b'(x)=E[W k_i(x)]/EW,\quad
 b'(x)-a(x)=\operatorname{Cov}(W,k_i(x))/EW .
$$
The common denominator follows by cancellation of the previous path normalizer at the prefix. The score and $B_i$ do not use the current link. The clean subdensity difference uses the **same formula with $k_i$ replaced by $1_{B_i^c}k_i$**, retaining $EW$ in the denominator. These statements include both altered posteriors exactly, even for large $h\lambda$.

Let $L_j$ be the total integrated clean loss in step $j$, obtained from the subdensity definition following (12), using the **full** prefix laws. Write $d_H(P,Q)=\|\sqrt{dP}-\sqrt{dQ}\|_2$. At each step $d_H^2\le2(1-\int H)\le2L_j+8Jq_\beta$. Thus the endpoint chord is bounded by
$$
 \sum_{j=1}^K\sqrt{2L_j}+K\sqrt{8Jq_\beta}.                                 \tag{13}
$$
In particular one may take $K=\lceil R^{1/10}\rceil$ with the second term $o(1)$, because $(\alpha-3)/2>1/10$. A uniform first term $\le\sqrt2-\sigma$ with $\sigma>0$ off the requisite ordinary $y$-exception would suffice for a fixed positive endpoint affinity, since affinity is one minus half the squared chord. This test uses signed finite increments. It does not replace a clean derivative estimate by passing to a limit with fixed $R$ and unbounded $K$. In particular, multiplying (9) by the square of $\operatorname{osc}A=O(R^5)$ would not justify analogous deletion in (S16).

Neither the clean margin nor the paired first moment in (10) follows from (9). At a fixed tuple, one may use the per-slot endpoint implications and the common deletion calculation of E §8, retaining the joint denominator there. A vanishing polynomial integrated charge does not allow a free polynomial **exterior** deletion in that calculation.
