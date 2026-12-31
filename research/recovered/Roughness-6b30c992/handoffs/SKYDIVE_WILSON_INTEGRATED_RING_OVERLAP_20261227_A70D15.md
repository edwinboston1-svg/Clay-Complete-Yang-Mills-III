# III/master · What the integrated Wilson ring removes from a signed replica swap

27 December 2026 EST. Paper handoff following [0B88CC §10](SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md), lines 366–394. Opening pin `a70d150717b64d7cfdb4d991653ffe0c0cd0356b`. S means inspected source, P a paper proof, C a conditional implication and O an open requirement. No project code executed, build, Lean validation, outside communication or proof edit. The constants below are deliberately conservative.

## 1. Results for the decision

Let $\alpha$ be the overlap of two independent retained replicas with their **exteriors** exchanged, after integrating the intervening links. Let $\alpha_{\rm sh}$ use the bare exchange across a fixed intermediate sphere before integration. All probabilities below include the appropriate conditional partition functions.

* **P, §§3–5.** At every supported exterior history, for all signs, a deterministic lower bound is $2/(1+\exp(Kn R^3\beta^{2/3}/2))$, $K=10^{13}$. This is a finite estimate with the wrong scale for an order-one target. A stronger comparison holds **on every individual retained fiber**, even one with arbitrarily unequal prior branch weights. With $m_0=n\lfloor\lfloor7R/10\rfloor/3\rfloor^3$ and $\delta_* =3\exp[-m_0\log\beta/16]$, eventually
$$
 \alpha_{\rm sh}\le\delta_*\alpha,\qquad
 (1-2\delta_*)\alpha\le E_\nu\operatorname{Var}_\nu(h_{\rm sh}\mid\mathcal G)
 \le 2\alpha .                                                               \tag{1}
$$
The sigma-field $\mathcal G$ retains both labeled endpoints. In particular the variance-loss proposal is quantitatively equivalent up to constants to the missing overlap here. The old sharp obstruction alone could not give this relative result. An importance sampler that averages the microscopic ratio on a fixed annular fiber requires exponentially many independent samples for bounded relative mean-square error.
* **P, §6.** The integrated overlap itself cannot approach 1 with a fixed positive exponential rate in $R$ in this experiment. A quantitative lower bound on $1-\alpha$ holds for the actual signs at empty history and at every prefix of $o(R)$ individual exterior bits, including with the prescribed common cut. It uses a spatial observable in the ordinary replica and a metric inequality valid for every tilted core law. It involves no perturbative approximation on a box of physical size. This obstruction still allows a constant overlap strictly between 0 and 1.
* **P, §7.** A swap of **cores with unchanged source labels**, even after exact annular integration, has exponentially small overlap by an actual filled-source estimate. The source-preserving comparison has a different likelihood. Also the small-rim hypothesis of root 2907 with bounded size parameter on a macroscopic untreated Wilson rim has overwhelmingly small probability in the intervening free region.
* **C/O, §§8–9.** A test on independent, unobserved core draws at empty history would suffice for all early histories with explicit exceptional probabilities. A weaker version already suffices for the one-sided density test without all-history overlap. There is still no order-one bound on the required conditional overlap. The signed site cancellation is a separate estimate.

## 2. S and P · Laws, labels and order

Use product probability Haar on positive links of the periodic $N^4$ lattice and ordinary law $P$ proportional to $\exp(\beta\sum_p2\operatorname{Re}U_p)$, one increasing pair per face base. Real part denotes the scalar quaternion component. Write $D_p=|1-U_p|^2=2-2\operatorname{Re}U_p$. For F112 and F123 use $h=(1,k,l)$ with $(k,l)=(1,2),(2,3)$, respectively,
$$
 E_h(x)=8\,\operatorname{Im}U_{01}(x)\cdot
 \operatorname{Im}\big[U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big],
 \qquad \psi_h(x)=E_h(x)-P E_h(0).
$$
The factor and sign follow from the negative real trace of the two antisymmetric face matrices, transported minus present. $|E_h|\le16$. The wired powers $a_m^5a_m^{-5}$ cancel at late levels. Keep the ordinary subtraction even under conditioning. Use
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad N=2^{1+K(m)+m} M_1,\quad K(m)\ge m,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\quad L_c=\lfloor R/2\rfloor+1,\quad d=L_c^4 .
$$
With the specified two-loop schedule and vanishing remainder, $\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. Eventually $4\mid N$, $N>8R+8$, $1\le\beta\le R$. Use these and $R\ge10^5$ for the geometric estimates, with additional thresholds below. Fix positive $c_h,r_*$, rates and budget constants first. Then take any fixed $n\ge1$, ordered list of these labels with repetitions, and $0<\delta\le r_*$. Allow an onset and exceptional coefficient depending on this data, then every later level, every placement with $a_m d_\infty(z_i,z_j)\ge\delta/3$, and all $2^n$ signs. Separation in lattice units is at least $16R/3$. No onset after a choice of history or placement, and no uniform onset for unbounded $n$.

Put
$$
 u_i=\epsilon_i 32R/c_{h_i},\quad C_i=\sum_{y\in\{0,\ldots,L_c-1\}^4}\psi_{h_i}(z_i+y),
 \qquad S=\sum_i u_i C_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i),\quad
 D_*=32d\sum_i|u_i| .
$$
Both oscillations are at most $D_*$. Take the ordinary or common $G^+$-restricted prior, with tilting by $e^{sS}$, $0\le s\le1$. The endpoint in the problem is $s=1$ at the given level. All proofs that do not use the strength also permit arbitrary real $s$. Signs belong to $u_i$.

For clarity the common cut uses every cube of link bases of side $k_c+1$ contained in one annulus $R+1,\ldots,2R-1$, $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$. Sum the six charges per base of the smaller aligned side $k_c$, $v_c=6k_c^4$. $G^-$ requires each sum $\le48[(8+6\log50)/6+4]v_c/\beta$, $G^+$ doubles the threshold. [0B88CC §5](SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md) gives global failure $\le n(4R+1)^4 e^{-2v_c}$ separately under each tilt. In brief the original `joint_moment` gives $e^{-4v_c}$ per cube, and conditioning its free links with arbitrary complement costs $e^{O(\beta k_c^3)}$ by the oscillation of crossing faces. No source reads the cube. This argument does not give tilted rarity of a general deletion.

Let $A$ be the link variables based inside radius $a=\lfloor3R/5\rfloor$ in the union of the translated boxes, $B$ those based strictly outside radius $b=\lfloor4R/5\rfloor$, and $W$ the remaining annular variables. $A$ contains all the sources, including the one-step shifts. The rings are disjoint. The history $\mathcal H$ is empty or comes from $B$ and independent channel randomness alone. This includes completed layers and arbitrary early prefixes of the outside-in experiment reading $2R,\ldots,R+1$, with fresh independent bits of success parameter $1/2+x/4$ for each real link coordinate $x$. At a completed layer use its exact coordinates recovered at the countable end. A common adapted stopping policy using only these data has the same factorization. A selection reading the hidden core need not.

At a fixed supported history absorb the common cut, held coordinates and past likelihood in a measure $\lambda_{\mathcal H}(dB)$. Put $p_A(dA)=e^{W_A(A)}dA$ for the inner-only weight, and absorb the outer-only Wilson terms into $\lambda_{\mathcal H}$. Write
$$
 \Xi(A,B)=\int \exp(\text{Wilson log weight of all faces meeting }W)\,dW,\qquad
 d\mu_s^{AB}=\frac{e^{sS(A)}\Xi(A,B)}{Z_s^{\mathcal H}}p_A(dA)\lambda_{\mathcal H}(dB).
                                                                            \tag{2}
$$
Here $Z_s^{\mathcal H}$ is the integral of the displayed numerator. The conditional multiplier is $e^{sS}/\mu_0 e^{sS}$. A pre-cut normalizer changes by the tilted survival probability divided by ordinary survival. Explicit finite kernels apply at every admissible held field of positive denominator, general disintegrations a.s. The joint global normalizer is never a product assumption about the slots.

## 3. P · Orientation, Gini identity, and the signed projection

Let $\mu=\mu_0\otimes\mu_s$ include the two conditionally independent ring fields. The two exteriors have the same past but independent remaining coordinates. A sharp map $T$ exchanges the links **outside** the spheres of radius $d_0=\lfloor7R/10\rfloor$ about the slots. Held outer values agree, and fresh future noise seeds can be swapped too. Under projection $\pi$ forgetting both rings, $\pi T=\bar T\pi$ with $\bar T(A,B,A',B')=(A,B',A',B)$. This identity is pointwise. The projected swap is also the core exchange of the *reversed* product $\mu_s^{AB}\otimes\mu_0^{AB}$. The same-label core exchange fails, as quantified in §7.

For $\Pi=\pi_\#\mu$, $\mathcal G=\sigma(A,B,A',B')$ on the fine pair, the log ratios in original-over-swapped orientation are
$$
 \ell=\beta(Q_{\rm after}-Q_{\rm before}),\qquad
 L=\log\frac{\Xi(A,B)\Xi(A',B')}{\Xi(A,B')\Xi(A',B)} .
                                                                            \tag{3}
$$
$Q$ sums both replicas' charges on faces straddling $d_0$. The two tilt factors are unchanged. All outer weights, histories, masks and normalizers occur once each on both sides. In particular $E_\mu[e^{-\ell}\mid\mathcal G]=e^{-L}$, even when $s\ne0$. Let $\alpha_{\rm sh}=E_\mu\min(1,e^{-\ell})$, $\alpha=E_\Pi\min(1,e^{-L})$. Projection to any further group of actual readings on the first exterior increases overlap, since the channel is common. This gives a sufficient lower test.

**Conditional product calculation.** Write $\rho_s$ for the posterior core marginal at this history. Given $A=x$, the exterior kernel is
$$
 K_x(dy)=\Xi(x,y)\lambda_{\mathcal H}(dy)/\int\Xi(x,z)\lambda_{\mathcal H}(dz)
$$
under both endpoints. This cancels the strength **at a fixed core**. The second core is still drawn from $\rho_s$, with $d\rho_s/d\rho_0=e^{sS}/\mu_0 e^{sS}$. For $x,x'$ fixed, put $l=dK_{x'}/dK_x$. Then
$$
 \alpha=E_{\rho_0\otimes\rho_s} g(x,x'),\quad
 g=\iint\min(l(y),l(y'))\,K_x(dy)K_x(dy')
 =1-\tfrac12 E|l-l'| .
$$
For $o=E_{K_x}\min(1,l)$, $o^2\le g\le o$ by multiplying the two capped values and by projection. For $\Delta=\operatorname{osc}_y\log l(y)$ one has the sharp diameter bound
$$
 g\ge d(\Delta):=1-\tanh(\Delta/4)=2/(1+e^{\Delta/2}).                      \tag{4}
$$
Indeed for $m\le l\le M$ replace each independent copy by a random endpoint preserving its conditional mean. Convexity of the absolute difference increases the half-Gini to $(1-m)(M-1)/(M-m)$. With $M/m\le e^\Delta$ its maximum is at $m=e^{-\Delta/2},M=e^{\Delta/2}$ by minimizing $m+e^{-\Delta}/m$ at the maximal ratio. Equality is realized by the corresponding two-point law. The constant case has $g=1$. Normalization drops out of the diameter but is needed for the mean-one argument.

For comparison with the preceding note's quantile criterion,
$$
 e^{-l_0}\Pr_\Pi(L\le l_0)\le\alpha\le\Pr_\Pi(L\le l_0)+e^{-l_0}
 \quad(l_0\ge0),\qquad \Pr_\Pi(L<-t)\le e^{-t}\quad(t\ge0).
$$
The last bound uses $E_\Pi e^{-L}=1$ and has the easy sign. Thus $\alpha\ge\varepsilon$ gives the desired one-sided mass $\varepsilon/2$ at $l_0=\log(2/\varepsilon)$. Conversely the success probability must be priced under the actual tilted and ordinary draws. There is no automatic conversion from unweighted ring fillings with arbitrary ends.

**Signed diagnostic.** Let $\nu=(\mu+T_\#\mu)/2$, $h_{\rm sh}=\tanh(\ell/2)$, $\bar h=\tanh(L/2)$. Then $\bar h=E_\nu[h_{\rm sh}\mid\mathcal G]$ by testing against pullbacks. The retained sigma-field is stable under $T$ as a sigma-field. Its members need not be pointwise fixed. Conditioning only on the unordered orbit would kill the signed score. For any integrable $T$-odd $F$,
$$
 E_\mu F=E_\nu[E_\nu(F\mid\mathcal G)\bar h]+
 E_\nu\operatorname{Cov}_\nu(F,h_{\rm sh}\mid\mathcal G).
$$
For $F$ measurable in $\mathcal G$ the remainder is exactly zero. For general square-integrable $F$ its absolute value is at most the product of the square roots of $E_\nu\operatorname{Var}(F\mid\mathcal G)$ and $v=E_\nu\operatorname{Var}(h_{\rm sh}\mid\mathcal G)$. In particular $v=E_\nu h_{\rm sh}^2-E_\nu\bar h^2$. At each retained pair,
$$
 q=1-|\bar h|,\quad q_{\rm sh}=E_\nu[1-|h_{\rm sh}|\mid\mathcal G],\qquad
 q-q_{\rm sh}=2\min(E_\nu[h_{\rm sh}^+\mid\mathcal G],E_\nu[h_{\rm sh}^-\mid\mathcal G]).
                                                                            \tag{5}
$$
Their means under $\nu$ are $\alpha,\alpha_{\rm sh}$. Jensen and Cauchy give $\alpha\ge1-\sqrt{1-v}\ge v/2$. Section 5 also bounds the reverse comparison. The conditional variance removed by the integral can be small in a fiber with extreme retained odds even if the microscopic branch is nearly perfectly distinguishable.

## 4. P · A finite price for the integrated ratio at arbitrary endpoints

Here is the subring estimate needed to handle even very unbalanced fibers. It adapts the random grid calculation of [05D1FF §4](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) to **two fixed ends**. For one slot take integer inner and outer radii $a_1,b_1$ between $R/2$ and $9R/10$, $b_1-a_1\ge R/16$. Integrate exactly the bases in $(a_1,b_1]$. For any four endpoint assignments let $\Delta_4$ be the absolute mixed log difference of that ring integral. Then
$$
 \Delta_4\le K R^3\beta^{2/3},\qquad K=10^{13},\qquad R\ge10^5,\quad 1\le\beta\le R.
                                                                            \tag{6}
$$
Use product probability Haar on the free links and the same side assumptions as §2. No condition on roughness of the four frozen assignments is needed.

Throughout the comparisons use the actual plaquette-base convention. A crossing face has some link on each side. There are at most $486 R^4$ internal faces and at most $5000 R^3$ faces straddling any one base sphere. Indeed its neighboring levels have at most $216R^3$ sites each and a crossing face has its base in these two levels. There are six choices per base. Changing the two frozen ends changes the free log weight up to constants by at most $4\beta\,10^4R^3$ in absolute value. Normalization doubles the bound. Comparing to the ordinary torus marginal by mixing these comparisons and using `joint_moment` for the internal face set gives
$$
 E Q_{\rm int}\le(48/\beta)(6\cdot486 R^4+80000\beta R^3)\le5\cdot10^6 R^4/\beta.
$$
Here $(8+6\log50)/6<6$. This is an expectation at each prescribed pair of ends.

Take two independent ring fillings. For a cut $d'$ uniform over the middle half of the radii (at least $R/40$ integers), use a uniform grid offset in each axis with vertex cubes of side $h=\lceil\beta^{1/3}\rceil$. Retain only cubes wholly inside the free annulus with all incident links of their vertices free. The margin to either boundary exceeds $h+4$ for cubes meeting crossing faces by the assumed inequalities. In each retained cube gauge to a tree from the low corner by increasing coordinates in order 0,1,2,3. Store the original tree values. At fixed tree values each other link is just left and right translated. Exchange transformed non-tree links on the outer side of $d'$ between replicas, exchange the prescribed outer endpoints, and undo each gauge with its own stored tree. This is a Haar-preserving bijection of the two free products. A transformed tree link is 1 in both replicas. The two transformed fields away from crossing faces therefore agree as an unordered pair of local words before and after. No fixed link changes by gauge.

The ratio of the crossed partition product to the original is the expectation of $\exp(-\beta\Delta Q)$ under the original independent normalized fillings, where $\Delta Q$ is new minus old total crossing charge. Jensen bounds the original-over-crossed log by the mean loss for every grid and cut. The opposite comparison starts with the crossed fillings.

For one crossing face the probability of a grid seam is at most $2/h$, at total new charge at most 8. Otherwise a transformed edge is a word in at most $3h$ conjugated elementary faces or inverses, by commuting its last step backwards past higher coordinate steps. Its squared distance from 1 is at most $3h$ times the sum of their charges. For each direction, averaging over the offset and summing over eligible link bases costs at most $(3h)^2 Q_{\rm int}$. For each residue vector the list of displacements has length $\le3h$, each displacement being a translation, hence injective on the bases. This uses linearity of expectation. A link has six incident faces, the face word costs at most four times the sum of its link squared distances, and each physical plaquette can cross at only one integer radius. Therefore the mean positive loss is bounded by
$$
 80000\beta R^3/h+
 (40/R)\,6\cdot4\cdot4(3h)^2\beta\cdot 10^7 R^4/\beta
 \le K R^3\beta^{2/3}.
$$
All averaging here is a proof of a deterministic bound on endpoint partition functions. It does not approximate the true law by the tree gauge or equate a gauge-adjusted microscopic swap with the bare swap.

In (2) the free-ring integrals factor over slots, though their exterior distributions need not. Hence $\Delta\le KnR^3\beta^{2/3}$ in (4), proving the lower bound of §1 for **every** supported history. It decays with the cutoff. The useful further fact is the following comparison for a thin intermediate band.

**Thin-band lemma.** Keep just the link bases at $d_0,d_0+1$ in a ring with any two prescribed ends. Their conditional law has density at most $\exp(2K R^3\beta^{2/3})$ relative to their ordinary torus marginal. Integrate the two remaining free subrings. Changing the inner end alters the log of the first factor, as a function of the band, by oscillation at most (6), with radii $a,d_0-1$. Changing the outer end does the same with radii $d_0+1,b$. Terms entirely in the band cancel. Normalization of a positive weight with log oscillation $w$ costs a density factor at most $e^w$, so the two factors suffice. Compare to every other boundary, then mix over the ordinary marginal of the boundaries. The same proof simultaneously on all slots compares to the **joint** torus marginal with $2nK$ in place of $2K$. For two replicas the cost is $4nK$. It works also with the endpoints exchanged. The sublinear power of $\beta$ is essential for the next step.

## 5. P · Quantitative mixing of opposite signs within every retained fiber

The following estimate concerns the specific bare sharp cut in §3. Let $g=(A,B,A',B')$ denote any admissible retained pair. Under the original branch let $P_g$ be the two independent normalized annular fillings. Under the exchanged branch let $Q_g$ be the pulled-back fillings at the crossed ends. Then
$$
 dQ_g/dP_g=\exp(L(g)-\ell),\qquad
 q_{\rm sh}(g)=
 \frac{\int\min(dP_g,e^{-L(g)}dQ_g)}{1+e^{-L(g)}}\,2,\quad
 q(g)=\frac{2\min(1,e^{-L(g)})}{1+e^{-L(g)}} .                              \tag{7}
$$
The factor $e^L$ in the **conditional** density is indispensable. Global sources and normalization have already canceled. In particular when $L\le0$,
$q_{\rm sh}/q=E_{P_g}\min(1,e^{-\ell})$, and when $L\ge0$ it equals $E_{Q_g}\min(1,e^\ell)$. It suffices to control the microscopic acceptance **under the less probable retained branch**. Bounding an equal-prior fiber affinity then multiplying by $e^{|L|/2}$ would lose this advantage.

Here and for the explicit comparison take $\beta^{1/6}\ge 10^6 K$. No practical cutoff is suggested by this threshold. Write $m_0$ as in §1, so $m_0\ge nR^3/100$. Under $P_g$ let $Q$ be total old crossing charge over the two replicas. All these faces are in the two-level band. The thin-band lemma and `joint_moment` imply, uniformly in $g$,
$$
 P_g\{Q>m_0\beta^{-1/6}\}
 \le\exp(4KnR^3\beta^{2/3}+60000nR^3-m_0\beta^{5/6}/48)
 \le e^{-m_0\beta^{5/6}/96}.                                                 \tag{8}
$$
The two ordinary marginal copies are independent. Within either copy no independence of the faces is needed.

On the negative face in coordinate 3 choose direction-0 edges at coordinate $-d_0$, with the other three coordinates chosen every third integer in $[-\lfloor d_0/2\rfloor,\lfloor d_0/2\rfloor]$. Keep $m_0$ such edges over the slots. Match each to the parallel exterior edge one step further out. Exactly one of the four links in the corresponding crossing square is based on the inner side, and all selected squares have disjoint vertices. Under the original fillings insert independent Haar gauge rotations at the initial vertices of the selected inner edges of the first replica. All incident links are free ring coordinates. Gauge invariance preserves the conditional law with the same fixed ends. After the **bare** exchange the other three factors of each selected square of the first output are from the other replica. Thus conditional on the initial configurations the selected recombined words after the random rotations are independent Haar. This is a statement about the new words only.

If total new charge $Q'$ is at most $2m_0\beta^{-1/6}$, at least half these words have chord distance at most $2\beta^{-1/12}$ from 1. Haar mass of a cap of radius $r\le1$ is at most $r^3$ by the radial formula. Hence
$$
 P_g\{Q'\le 2m_0\beta^{-1/6}\}
 \le 2^{m_0}(8\beta^{-1/4})^{m_0/2}
 \le e^{-m_0\log\beta/16}.                                                   \tag{9}
$$
Off these events $\ell=\beta(Q'-Q)\ge m_0\beta^{5/6}$. Under $Q_g$ reverse the comparison by applying $T$, giving the same result for $-\ell$ on the crossed original pair. Equations (7)–(9) prove $q_{\rm sh}\le\delta_* q$ pointwise. All sign and history dependence is in the law of $g$. The proof is valid at fixed endpoints, before averaging that law.

Let $v_g=\operatorname{Var}_\nu(h_{\rm sh}\mid\mathcal G)(g)$. The exact formula is
$$
 v_g=q(2-q)-E_\nu[1-h_{\rm sh}^2\mid\mathcal G],\qquad
 q(2-q)-2\delta_*q\le v_g\le q(2-q).
$$
Use $1-h^2\le2(1-|h|)$. This proves (1) and shows that the sign mixing in (5) recovers at least $(1-\delta_*)q$ of overlap on **each** retained fiber. It still leaves the retained odds in (7). The scalar condition $v\gtrsim1$ is therefore of the same difficulty as $\alpha\gtrsim1$ in this regime.

**Sampling obstruction.** The event $\ell>0$ distinguishes $P_g,Q_g$ with each error at most $\delta_*$ by (8)–(9). Their affinity is at most $2\sqrt{\delta_*}$ by Cauchy on the two decision sets. With $Z=e^{L-\ell}$, Hölder gives $1=E_{P_g} Z\le (E_{P_g}\sqrt Z)^{2/3}(E_{P_g}Z^2)^{1/3}$. Thus a mean of $M$ independent bare ratios $e^{-\ell}$ estimating the **integrated** $e^{-L}$ at this same $g$ has relative mean-square error at least
$$
 \big((4\delta_*)^{-1}-1\big)/M.
$$
For example relative root mean square error at most $1/2$ requires $M\ge 1/\delta_*-4$. This obstruction applies even if $L=0$. It makes no assertion about a different estimator using intermediate conditional normalizers. The earlier [0B88CC §8](SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md) absolute $e^{-m_0/524}$ upper bound also holds at much lower $\beta$. It did not price the relative loss on a fixed fiber.

## 6. P · A constraint on the integrated overlap itself

Here is a different obstruction, requiring no microscopic exchange. It tests the actual retained ratio after the annulus is gone. For definiteness take $\beta\ge10^{10000}$, $\beta\le R$, the side and separation hypotheses of §2. This extravagant sufficient threshold permits very crude elementary estimates. Let $j$ be the number of individual exterior bits starting from empty history, with no previous exact layer. For the prescribed cut take the further fixed-tuple onset specified below. Then for every admissible such prefix and both growing signs,
$$
 1-\alpha_{\mathcal H}\ \ge\
 10^{-30}\,3^{-2j}\,\beta^{-2-12/50}
           \exp[-300R/\beta^{1/50}].                                       \tag{10}
$$
Adaptive choices based only on already revealed values are permitted. This covers $j=0$. In particular no polynomial prefactor times $e^{-\gamma R}$ for fixed $\gamma>0$ can upper bound the deficit for all subsequent levels at $j=o(R)$. This is **not** a lower bound for $-\log f$ of the observed tilted law. Even identical endpoint laws have a nonzero exchange deficit. There is no conflict with constant overlap, or with a mass in physical units.

### Reducing all tilted draws to one ordinary covariance

At a history let $d(x,y)=\operatorname{TV}(K_x,K_y)$ in the convention of supremum over events. The conditional swap deficit $1-g$ lies between $d$ and $2d$ by projection and the triangle inequality for products. With $x,x'$ independent ordinary core draws and $y$ a signed tilted draw, $E d(x,y)\ge E d(x,x')/2$. Hence
$$
 1-\alpha_{0s}\ge (1-\alpha_{00})/4.
$$
The subscript denotes the two source parameters. A realized prefix reweights both ordinary replicas by the product of the same function of each exterior. It commutes with the swap. Each of the two normalized reweightings is at least $3^{-j}$ because each bit factor is between $1/4$ and $3/4$. Therefore $1-\alpha_{00}$ can lose at most the factor $3^{-2j}$ from empty history. This step uses the entire ordinary product pair, without comparing the rare-event probabilities of the two signed field measures. Moreover at empty history $1-\alpha_{00}$ dominates the absolute covariance of any $[0,1]$ test of $A$ with any $[0,1]$ test of $B$. Project to the first labeled pair, which has the product of its marginals after the exchange. The bound below gives explicit tests.

### A spatial short-loop comparison at increasing offsets

Use one slot, translated to 0. At time $t$ set $x=t\hat0$ and take
$$
 Z_t=\beta\,\big|\operatorname{Im}\big(U_3(x)U_{12}(x+\hat3)U_3(x)^{-1}-U_{12}(x)\big)\big|^2 .
$$
It uses only spatial links of this time slice. $0\le Z_t\le4\beta$. We prove for integer $1\le t\le2\lfloor\beta^{1/50}\rfloor$ that the **ordinary** covariance $C_t=\operatorname{Cov}_P(Z_0,Z_t)$ obeys
$$
 |C_t-6 b_t^2|\le10^{60}\beta^{-1/4},\qquad
 10^{-12} t^{-6}\le b_t\le10^8 t^{-6}.                                     \tag{11}
$$
This quantitative comparison uses the finite patch calculation behind [C76E8D §§5,7](SKYDIVE_WILSON_PROJECTED_VARIANCE_AND_READABLE_FLOORS_20261227_C76E8D.md). It uses a spatial **difference** in each of the two factors to avoid estimating a residual constant mode. Here are explicit details and slack bounds for the growing offsets.

Transport each face $U_p$ with base $y$ to 0 by $T_y$, the ordered shortest path in directions $0,1,2,3$ using signed steps. Write $F_p=\sqrt\beta\,\operatorname{Im}(T_y U_pT_y^{-1})$ in three real colors. Work within lifted sup distance $\lceil\sqrt\beta\rceil+2t+10$ with no wrapping. Put $\theta_t$ equal to the difference of the $12$ face cochains at $x+\hat3$ and $x$, and $Y_{t,c}=\langle F_c,\theta_t\rangle$. The path to $x+\hat3$ is exactly the path to $x$ followed by that link. Thus $Z_t=\sum_{c=1}^3Y_{t,c}^2$ without an approximation.

Here $\partial$ is the forward cubical exterior derivative with increasing faces counted once. In the following estimates $r(y)=1+|y|_1$. The singleton charge bound gives $\sqrt\beta\|1-U_p\|_{16}\le100$ by bounding the eighth power of $\beta D_p$ by $48^8\,8!$ times its exponential at $1/48$. In particular $\|Y_{t,c}\|_{16}\le200$. The frame discrepancy $\|1-T_y U_i(y)T_{y+\hat i}^{-1}\|_{16}$ is at most $100(r(y)+1)/\sqrt\beta$, by commuting the appended step back past later segments and using the unitary triangle inequality.

We give the error bookkeeping for a monomial $P_j$ of degree $0\le j\le3$ in the six variables $Y_{0,c},Y_{t,c}$. If $\mathcal D_e$ varies the positive link at $y$ by left multiplication in the transported color axis divided by $\sqrt\beta$, then
$$
 \begin{split}
 \|(\partial F_c)(y)\|_8&\le10^9 r(y)/\sqrt\beta,\\
 \|\mathcal D_e\log(dP/d{\rm Haar})+2\langle F_c,\partial 1_e\rangle\|_8
        &\le10^9 r(y)/\sqrt\beta,\\
 \|\mathcal D_e Y_{u,c'}-1_{c=c'}\langle\partial 1_e,\theta_u\rangle\|_8
        &\le10^9 r(y)/\sqrt\beta,\qquad u=0,t .
 \end{split}                                                                \tag{12}
$$
For the first line compare the two words reordering three steps by the adjacent interchanges $12,23,12$ and $23,12,23$. In the two equal products of conjugated plaquettes the linear difference is the signed boundary of the cube. Products of two errors have $L^8$ norm at most $10^4/\beta$, with a possible third factor at most 2. Comparing the local frames for each of the six faces uses at most three neighboring discrepancies per face, multiplied by twice the face error in conjugation. This gives the first allowance after multiplying by $\sqrt\beta$. For the action line there are six face occurrences, each contributing $-2$ times the signed scaled imaginary component, with the opposite incidence on an inverse occurrence. Changing the insertion axis into the rooted frame takes at most four neighboring discrepancies per face times the scaled imaginary norm and the conjugation factor 2. For the variable line a direct derivative of a face gives the linear incidence plus the axis discrepancy and the face error. A derivative of a path conjugation costs at most twice the norm of the scaled imaginary part divided by $\sqrt\beta$, since a path uses the edge at most once. This also covers differentiation of a path to a nonincident face. The Haar divergence of the moving axis is at most $6/\sqrt\beta$ by differentiating its three coefficients. These counts are below the constants in (12). Product rule, integration by parts and Hölder give
$$
 \left|E[P_j\langle F_c,\partial 1_e\rangle]-
 \tfrac12\sum_{k=1}^j 1_{c=c_k}\langle\partial 1_e,\theta_{u_k}\rangle E P_{j\setminus k}\right|
 \le10^{20}r(y)/\sqrt\beta ,
$$
where $k$ lists the occurrences of $Y_{u_k,c_k}$ and $P_{j\setminus k}$ omits one occurrence. The same allowance bounds $|E[P_j(\partial F_c)(y)]|$.

For a finite support inversion put $\mathcal L=\partial\partial^*+\partial^*\partial$, the componentwise nearest-neighbor positive Laplacian by cancellation of mixed differences, $P_*=1-\mathcal L/16$, $T=\lfloor\sqrt\beta\rfloor$ and
$$
 V=\tfrac1{16}\sum_{i=0}^{T-1}P_*^i\theta_u,\quad
 h=\partial^* V,\quad g=\partial V,\qquad
 \theta_u=\partial h+\partial^*g+P_*^T\theta_u .
$$
For these cochains
$$
 \|P_*^T\theta_u\|_1\le200/\sqrt{1+T},\quad
 \sum_y r(y)(|h(y)|_1+|g(y)|_1)
 \le10^{10}(\sqrt T+(1+t)(1+\log(T+1))) .
$$
Indeed the lazy walk chooses an axis uniformly then steps by $-1,0,1$ with probabilities $1/4,1/2,1/4$. Given the axis counts, the one-dimensional kernels are shifted binomials of twice the counts. A first difference has norm twice the central mass, at most $2/\sqrt{1+n_i}$ for axis count $n_i$ (by the consecutive central mass ratio). Its first moment along that axis is at most 4 by telescoping away from the mode. The other three coordinates have first moments at most $\sqrt i$ each before taking differences. Split the binomial count at $i/8$, with lower probability at most $12/i$ by Chebyshev. This bounds a first difference by $200/\sqrt{1+i}$ and its total first moment by $1000$. For two differences split the walk nearly in half and convolve the first differences. The norm is $\le10^6/(1+i)$, first moment $\le10^7/\sqrt{1+i}$ by the triangle inequality. There are at most eight component terms per derivative of this single orientation. Translation by the offset and one step, division by 16 and summation give the claimed bounds.

Let $P_{\rm ex}$ be the orthogonal projection onto the closure of finitely supported exact 2-cochains on $\mathbb Z^4$. The exact part $\partial h$ differs from $P_{\rm ex}\theta_u$ in $\ell^2$ by at most $\|P_*^T\theta_u\|_1$, since the coexact part is orthogonal. Apply (12) to the exact and coexact parts, transferring the difference in the latter to $F$ by finite summation by parts. Bound the remaining product moment by $200^4\|P_*^T\theta_u\|_1$. Since $(1+t)(1+\log(T+1))\le100\beta^{1/4}$ in this window, the result is
$$
 \left|E[Y_{u,c}P_j]-
 \tfrac12\sum_k1_{c=c_k}\langle P_{\rm ex}\theta_u,\theta_{u_k}\rangle E P_{j\setminus k}\right|
 \le10^{40}\beta^{-1/4}.
$$
Using this recursion for the second and fourth moments gives the first inequality of (11), with $b_t=\langle P_{\rm ex}\theta_0,\theta_t\rangle/2$. There are three colors and two cross pairings per color. The within-time products cancel in the covariance. The constants cover all nine fourth moments and the products of second moments, since the latter are bounded by $200^2$.

For verification of the coefficient write $z_i=e^{ip_i}-1$, $H^2=\sum_{i=1}^3|z_i|^2$, $2\cosh\omega=2+H^2$. The symbol of the exact projection is exterior multiplication by the forward frequency vector times its adjoint divided by its squared length. This follows from the Laplacian identity at nonzero frequencies and by truncation away from zero in $\ell^2$. Integrating the time frequency by two geometric series gives
$$
 b_t=\int_{[-\pi,\pi]^3}
 \frac{|z_3|^2(|z_1|^2+|z_2|^2)}{4\sinh\omega}
 e^{-t\omega}\,\frac{d^3p}{(2\pi)^3}.
$$
For the lower bound integrate over $p_i\in[1/(2t),1/t]$, using $|z_i|\ge2|p_i|/\pi$, $\omega\le|p|$, $\sinh\omega=H\sqrt{1+H^2/4}\le2|p|$. For the upper use $\omega=2\operatorname{arsinh}(H/2)\ge |p|/\pi$, $\sinh\omega\ge2|p|/\pi$ and the radial integral of $|p|^3 e^{-t|p|/\pi}$. These prove the slack bounds in (11).

### From the short window to the physical radii

For spatial gauge-invariant $Z$ the ordinary finite-time transfer $T_0$ is positive. After integrating the temporal gauge links, on invariants it is a product of kernels $e^{2\beta u\cdot v}$ between equal positive spatial multipliers. The series in tensor powers gives a positive quadratic form. On the other spatial functions the averaged operator vanishes. Thus
$$
 C_t=\frac{\sum_{i,j}|\langle i|(Z-PZ)|j\rangle|^2
                       \lambda_i^{N-t}\lambda_j^t}{\sum_i \lambda_i^N}
$$
in the transfer eigenbasis with positive eigenvalues, for $1\le t<N$. This is the finite periodic trace formula for a multiplication insertion. Cauchy gives log convexity. No positivity for the tilted or restricted transfer has been assumed.

At $T_0'=\lfloor\beta^{1/50}\rfloor$, (11) gives $C_{T_0'}\ge10^{-25}(T_0')^{-12}$ and $C_{2T_0'}/C_{T_0'}\ge10^{-50}$ by the stated threshold. Monotonicity of the successive ratios beyond $2T_0'$ gives for $t=b+1$,
$$
 C_t\ge10^{-25}\beta^{-12/50}\exp[-300R/\beta^{1/50}].
$$
Indeed the ratio over the window has logarithm at least $-50\log 10$, so the per-step log ratio from its far end onward is at least $-50\log(10)/T_0'$. Here $T_0'\ge\beta^{1/50}/2$, $b+1\le R$. This uses a secant over a window of length $T_0'$, rather than taking a limit at a frequency depending on the level. $Z_0/(4\beta)$ reads $A$ and $Z_t/(4\beta)$ reads $B$. The latter is a legitimate retained test even though that sphere is inside the innermost noisy layer. Apply the covariance argument above. A further ordinary deletion of mass $p$ changes this scaled covariance by at most $6p$. For the common cut take the onset with
$$
 6n(4R+1)^4e^{-2v_c}\le10^{-28}\beta^{-2-12/50}\exp[-300R/\beta^{1/50}].
$$
This is eventual at every fixed tuple. This proves (10). An additional exponentially small ordinary deletion also fits with slack **provided** the common exterior-kernel description is preserved. The argument does not apply as written to a joint core-exterior selection that changes the two conditional kernels differently.

## 7. P · Two specific failures on these laws

### Swapping the cores under unchanged endpoint labels

If instead one conditions on the exteriors in (2) and swaps the cores while keeping the source labels fixed, the product diagnostic in the question is algebraically valid. It compares $P(A\mid B=y)$ to $P_s(A\mid B=y')$. Its ratio includes the exponential **in the core variable**. This alternative fails on the actual signed filled heads even after exact ring integration.

Here are explicit costs. Use one slot (or the first slot conditional on all the exteriors), $Y=\epsilon\sum_{x\in{\rm core}} E_h(x)$, $\lambda=s|u|>0$. For any given outer endpoint,
$$
 \Pr_0(Y\ge8d\mid B)\le
 \exp(108d+10^6\beta L_c^3-\beta d/144) .                                  \tag{13}
$$
Indeed $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}(x+\hat0)$, so the distinct tested charge sum must exceed $d/3$ (even the slack total coefficient bound 24 suffices). Freeze the complement of the enlarged cube of bases $\{0,\ldots,L_c\}^4$. All tested faces are inside, at most $3d$ of them. Relative to the ordinary marginal its interior kernel costs at most $10^6\beta L_c^3$ in log by the crossing-face count, and the original `joint_moment` costs less than $18d$. The larger constant in (13) is harmless. Mix over whatever remains unfrozen.

For the opposite branch on any other endpoint use the maximizing abelian field with angles along one imaginary unit
$$
 \theta_0=0,\quad\theta_1=-(-1)^{x_0}\pi/4,\quad
 \theta_l=-\epsilon(-1)^{x_0}\pi x_k/2,
$$
all others zero on that enlarged core in translated coordinates. The electric, present and transported angles are $(-1)^{x_0}(\pi/2)(1,-\epsilon,\epsilon)$, including $k=1$. The signed value is 16. Vary every required link in a round cap of radius $1/R$. Telescoping the words gives loss at most $144/R$ per head. The at most $12d$ required links together have conditional mass at least $(b_0 R^{-3}e^{-24\beta})^{12d}$ with $b_0=8/(3\pi^3)$. The ordinary denominator is included in this probability. Centering cancels in the tilt. Thus
$$
 \Pr_s(Y\le8d\mid B')\le
 \exp[-(8-144/R)\lambda d+12d(24\beta+3\log R+\log(1/b_0))].                \tag{14}
$$
The estimates are uniform in the outer values and pasts, also with the specified cut. In a tuple the other cores can be held outside this enlarged cube. At either sign and fixed $s>0$, eventually the two errors are at most $e^{-\beta d/288}$ and $e^{-4\lambda d}$ respectively. By the separating event $Y>8d$, the alternative swap overlap is at most their sum. This cannot be used to upper bound $\alpha$. In the correct product the common conditional **exterior** law is the kernel in §3.

### A literal small-rim comparison fails

Root 2907's `exists_filling` applies when each boundary plaquette has quaternion defect at most $\eta/L_f^2$ for $\eta\le\eta_0$. Consider an actual four-cube of side $L_f=\lfloor R/100\rfloor$ in the free ring with the rim and its incident faces free. For instance take lower corner $(0,0,0,d_0)$ in the slot coordinates. On its lower 3-face choose 01 plaquettes with bases on a grid of step three in the other available coordinates and along 0,1, with all vertices on the face. There are at least $\lfloor L_f/3\rfloor^3$ choices (vary 0,1,2). Select the first direction-0 edge of each. No plaquette meets two pivots. Conditional on everything else they are independent with density proportional to $e^{z q\cdot n}$, $0\le z\le12\beta$. Against Haar the density is at most $e^{1/2}(1+12\beta)^{3/2}/b_0$, by integrating a cap of radius $(1+z)^{-1/2}$ at the maximum. Each selected face uses its pivot once. The bound on each face is a chord cap of radius $\eta_0/L_f^2$. Thus at every pair of retained ends and either branch, for $\eta_0/L_f^2\le1$ the probability that the rim qualifies is at most
$$
 \left[\min\{1,e^{1/2}(1+12\beta)^{3/2}\eta_0^3/(b_0 L_f^6)\}\right]^{\lfloor L_f/3\rfloor^3}.
$$
This excludes using the raw macroscopic Wilson rim with fixed $\eta_0$ as a likely good event. The estimate does not apply to a smoothed or coarse rim without verifying the new law. No result of root 2907 is contradicted.

## 8. C · A repair for early histories and a smaller test for the partition

### Empty-past comparisons that survive observations

Define the history-independent pseudometric
$$
 D(x,x')=\operatorname{osc}_{y\in\text{all outer fields}}
              \log\frac{\Xi(x,y)}{\Xi(x',y)}.
$$
It is continuous by compactness. History conditioning can shrink the domain of the oscillation. The signed core marginal can change drastically. Here are two ways of controlling that issue. These are sufficient tests, **not established estimates of $D$**.

**Independent-draw input.** At a given group let $\rho_0^*,\rho_s^*$ denote the two core marginals at an initial history, for example empty, with the same cut convention. Suppose
$$
 (\rho_0^*\otimes\rho_s^*)\{D>D_g\}\le p,\qquad 0\le p\le1/8.                \tag{15}
$$
There is a good rectangle of cross diameter at most $3D_g$ whose marginal losses are each at most $2p$. Pick $x_*$ with failure at most $2p$ against $\rho_s^*$, set $G_s=\{x':D(x_*,x')\le D_g\}$ and take $G_0$ to be cores having a neighbor in $G_s$ at distance at most $D_g$. Compactness makes this measurable. The missed ordinary mass is at most $p/(1-2p)$. The triangle inequality gives the diameter. This step is necessary because treating the two replicas as independent after averaging a **shared random history** need not give the original product.

Set $c=e^{-3D_g}$ and $p_i=\rho_i^*(G_i^c)$ for $i=0,s$. Under the initial ordinary history law, Ville's inequality bounds the probability of the ordinary posterior bad mass ever exceeding $1/2$ by $2p_0$. At every live past with ordinary good mass at least $1/2$ the likelihood of that past under the signed branch relative to ordinary is at least $c(1-p_s)/2$. Indeed every $K_{x'}$ for a good signed core dominates $c K_x$ for each good ordinary core by normalization and the diameter. This passes to the history channel. Under the tilted history law the signed posterior bad mass ever exceeding $1/2$ has probability at most $2p_s$. Transfer at its **first hit while the ordinary test has not failed** using the likelihood floor just proved. Off ordinary probability at most
$$
 2p_0+\frac{4p_s}{c(1-p_s)}
 \quad\text{one has at all subsequent tested histories}\quad
 \alpha_{\mathcal H}\ge\tfrac14 d(3D_g).                                   \tag{16}
$$
Use the original extended channel for this argument, even if a stop will later be imposed. Conditional densities are bounded at fixed volume by the finite source range after reset. Optional sampling at countable layer ends follows from bounded convergence. Conditional bad masses are bounded martingales. The derivation applies equally to the empty start and to a common held entry when (15) is proved there. It never tests a growing source with a uniform core prior. If (15) is available once at empty history then all prefixes are priced at once. A constant mediocre overlap only at empty history does not imply (15).

**Prices.** An example usable in [0B88CC §7](SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md) is $p\le C_{n,h,\delta}e^{-\gamma R}$ and $3D_g\le D_0+2\alpha_0 k\log2$ on a group of weights $(2^{-k-1},2^{-k}]$, with $\alpha_0<1$, fixed $D_0,\gamma>0$. Then (16) gives at least $e^{-D_0/2}2^{-\alpha_0 k}/4$ and loses only a polynomial in $R$ on the failure price. With $\varepsilon$ this lower bound, the restart proof at 0B88CC lines 238–251 gives conditional future reverse KL at most $(1+2/\varepsilon)\log(6/\varepsilon)$ before the predictable stop, using the common stopped record. Indeed segment the likelihood at drops by $\varepsilon/2$, use optional sampling to see that a drop fails to occur with probability at least $\varepsilon/2$, and use a worst one-bit overshoot factor 3. Multiplication by the band weight makes the series summable with at most a fixed multiple of $n$ groups per band. A bound with $D_g=O(n)$ in the first band is too weak for this use as $n$ is arbitrary. The exact fixed-tuple onset cannot change a required common exponent. One may instead bound the actual two posterior averages in (4) without a rectangle. They too must have the group price.

### A one-sided test at a single maximizing exterior

Here is an alternative avoiding this tuple cost for the partition part of 604324. Work **uncut** in one slot at $s=1$, with $y$ denoting the exterior beyond $b$. Let $z(y)=E_P[e^S\mid B=y]$, and $y_*$ any maximizer of this continuous, positive function. Use the ordinary inner distribution $\sigma_y$ given $y$ in (2) and the tilted inner distribution $\sigma^s_{y_*}$ given $y_*$. The exact identity
$$
 \frac{z(y)}{z(y_*)}
 =E_{x\sim\sigma_y,\ x'\sim\sigma^s_{y_*}}
 \exp\!\left[-\log\frac{\Xi(x,y)\Xi(x',y_*)}{\Xi(x',y)\Xi(x,y_*)}\right]      \tag{17}
$$
follows by cancelling both displayed denominators in the integrand and re-integrating against the two different normalized posteriors. The numerator integrals become the ordinary partition at $y_*$ and the tilted one at $y$. In particular neither a squared global partition nor an uncanceled source at the wrong core is present.

For a fixed $l\ge0$, $p_*>0$, one sufficient new input is that, off an ordinary **core** set of mass $C_{h,\delta}e^{-\gamma R}$, each $x$ has
$$
 \Pr_{x'\sim\sigma^s_{y_*}}\left\{
 \sup_y \log\frac{\Xi(x,y)\Xi(x',y_*)}{\Xi(x',y)\Xi(x,y_*)}\le l
 \right\}\ge p_* .                                                         \tag{18}
$$
A still weaker version requires the success probability at least $p_*$ for each $y$ separately, allowing a different success set of $x'$ for each $y$. Only one upper tail direction and one maximizing tilted kernel occur. One can also require just a positive lower bound on the infimum over $y$ of the expected capped exponential in (17), at fixed good $x$. Constants precede $h,\delta$ as in §2, and use each sign's own maximizer.

Under (18), $z(y)\ge p_*e^{-l}z(y_*)\sigma_y(G_0)$, where $G_0$ denotes those ordinary good cores. Condition this inequality back to the smaller exterior sigma-field at radius $R>b$. The tower gives a lower bound $p_*e^{-l} z(y_*)/2$ there except at ordinary cost $2C_{h,\delta}e^{-\gamma R}$ by Markov. The all-row supremum $M_u=\sup K_{2R+1}e^S$ is at most $z(y_*)$ by nesting, continuity and full support. Hence the exact partition part of 604324 follows with $J_t=l+\log(2/p_*)$, taking the union over both signs. Apply to translated slots and then use the disjoint outer-ball bound $P e^S\le\prod_i M_{u_i}$ for the tuple (here $S$ is the sum). This avoids using an $e^{-Cn}$ overlap as a uniform bitwise floor. This one-sided test alone does not control the site. It does not assert a pointwise upper bound for the reset signed likelihood after a rare history.

## 9. C/O · Retain the signed site test

For the ordinary pair at the fixed history let $F$ be a real, centered, variance-one statistic of the future record. Generate the future noises by a common channel with independent seeds, and exchange the seeds with the exteriors. With $\Pi_{00}=\mu_0^{AB}\otimes\mu_0^{AB}$ and its symmetrization $\Pi_*$, the antisymmetric variable $(X-X')(F-F')$ is measurable in the retained data with those seeds. Equivalently condition on $B,B'$ to average the future noises. No contribution from the hidden-ring covariance remainder of §3 is left. One has exactly
$$
 \operatorname{Cov}_0(X,F\mid\mathcal H)
 =\tfrac12 E_{\Pi_*}\big[\tanh(L/2)\,(X-X')(F-F')\big].
$$
The labels use the same $X=d\sum_i u_i\psi_{h_i}(z_i)$ on both copies, with signs **inside** that sum. If $\Gamma$ keeps just the two outer contact layers incident to the ring, one sufficient site budget is
$$
 \tfrac12 E_{\Pi_*}\Big[
    E_{\Pi_*}\big[\tanh(L/2)(X-X')\mid\Gamma\big]^2
 \Big]\le A_g.                                                              \tag{19}
$$
Indeed given those layers the rest of the $B$ data do not enter the inner weights, even in the mixture, since the entire outside factor is common. The second moment of $F-F'$ is 2. Conditional projection and Cauchy prove the bound for the future projected variance. For a test reading the contact layers themselves the inner mean is just the difference of two conditional site means. This identifies why the estimate is difficult. The sharp lower obstruction of [604324](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) at an adjacent stencil, lines 197–247, does not measure these deep differences. Moving the absolute value inside this projection would expose the $D_*=O(nR^5)$ range.

In the actual binary filtration let $p_i,q_i$ be the ordinary and tilted success probabilities at the common past, $x_i$ the coordinate read and $Y_i$ the bit. Write
$$
 a_i=\frac{\operatorname{Cov}_0(X,x_i\mid{\rm past})}{4p_i(1-p_i)},\qquad
 t_i=\operatorname{logit}p_i-\operatorname{logit}q_i,\qquad
 \omega_i=(j+1)/R
$$
for the layer of bases $R+j+1$. The signed price with the negative log of the marginal tilt is
$$
 E_0 X+\sum_i\omega_i\operatorname{kl}(p_i\Vert q_i)
        +\sum_i\omega_i(a_i+t_i)(Y_i-p_i).
$$
This is the radius average of the ordinary projected $X$ minus the average of the log projected densities. The conditional centering uses the current ordinary posterior. At an empty cut entry $E_0X$ need not vanish. At a later entry retain the initial terms or reset both normalizers. On completion the density is the projection of $e^{sS}/E_0 e^{sS}$ at that radius. The log contribution is a weighted likelihood sum, not the log of a newly normalized geometric average. For the physical signed test use $s=1$. Under (16) with the indicated band prices, $A_g\le A\,2^k$ in (19) would supply the complementary site budget by the predictable squared-increment argument in 0B88CC lines 253–271. An estimate on the conditional remaining sum of $\omega_i^2(a_i+t_i)^2$ directly may cost less. No estimate here replaces an early-history variance by a late one. No assumption on a continuum field is made.

## 10. S · Source ledger and next discriminating test

Paths below are relative to `LEAN/aperanton/Aperanton/` at `a70d150717b64d7cfdb4d991653ffe0c0cd0356b`, except for the explicitly later comparison. The thirteen module paths matched the corresponding source blobs on inspection. Source inspection only. Paper statements above have not been kernel-checked.

| Source | Use and limits |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 566–576, 604–611 | Fundamental trace and orientation, positive log weight, local gauge change. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708 | `icnrCurvQuadCovDerivRem`, closed-loop combination and `canonicalReflWiredPUV`. |
| `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `wiredExponent`, `idcRawField_loopChannel`, late wired mix and powers, as in the preceding handoff. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–442 and `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 925–944 | Schedule, side, `ballLinkPred`, normalized `ballCondExpect`, `annulusCondCentred`. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444 | `joint_moment`, twice doubled sides, nonnegative coupling no larger than the side. Used under ordinary periodic law before comparisons. |
| `ConditionalWilsonInformationByAReplicaLogContrast4D.lean` 241–263, 328–329, 363–365 | `contrast`, `contrast_mean` and `moment_bound` for that module's specified views and joint weight. Its score-increase inequality is not an overlap bound for these two reset posterior laws. |
| `TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean` 1332–1345, 1399–1404, 1529–1544 | `abs_log_kerStepWeight_fourPoint_le_of_ring` needs the held `RingDensity`, cutoff retention at four coarse fields, and the separated changes in those fields. `abs_log_mul_fourPoint_le` cancels a multiplicatively separable factor. The first theorem does not give (15) for the unblocked posterior. |
| `AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean` 1789–1796 | Root 2907, `exists_filling`. Deterministic extension from $O(L_f^{-2})$ rim defects. See §7. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 476–482, 704–716, 766–794 and `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 339–349 | `boxTilt`, `JointExcessVarianceHyp` and `torusTiltMean_jointExcessVar`. The all-label hypothesis requires one retained event covering every sign, radius and interpolation, a pointwise lower bound on excess variance and the core oscillation integral. A mean identity and the present overlap bound do not give it. |

**Subsequent source check.** HEAD moved to `c51d0165f83ad6570919cfe384a5a9f4270cdc13`. At this pin `EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean` lines 1326–1331 and 1375–1393, `su2_complete_of_cold_schedule_with_furtherMixing`, takes a cold schedule and other inputs. Its implication after the binary choices uses one further-mixed tower, `JointExcessVarianceHyp` on its specified `p_uv` and raw field, then reflection, rotation, Ward, charge and expansion hypotheses. The tensor version at 1547–1557 likewise has the joint input. Do not assign the old wired exponent or the unmodified two heads to a new mixed row without checking its actual data.

**What would decide the remaining issue.** For one signed slot start with (17) and the weaker one-sided success test in (18). Test the true maximizing endpoint, keep the ordinary core weight and the fully tilted core weight separate, and retain the exact ring integral. For group overlap try (15) on the contact variables of the two actual unobserved posterior cores, since $\Xi$ reads no other inner variables. The price is the diameter of a thick annulus on typical cores, or a direct lower bound on the Gini average. Raw sharp swaps, microscopic rim flatness and a same-label core comparison all fail the stated controls. Neither (6) nor (10) decides whether a constant integrated overlap survives at growing coupling. The signed estimate (19), its ordinary failure budget, other labels and the continuum requirements remain open.

Local predecessor `0B88CC` was reread at SHA-256 `D5453508C3E6EC372FF59E7F72E1D683E7B5DBD8204919EB5AAE0A124A58ADDE`. This is a new uncommitted snapshot only. Keep it separate from live inputs and coordinate any proof integration with Edwin and the Lean-slot owners.
