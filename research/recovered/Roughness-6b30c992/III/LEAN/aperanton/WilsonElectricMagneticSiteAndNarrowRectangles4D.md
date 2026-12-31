# Narrow Wilson rectangles and the conditional electric–magnetic site

Paper proof on the ordinary periodic SU(2) law. Source revision `615c4ab5cb2ede9106458465a810b7eafc3e7b18`. No Lean verification is claimed for the estimates in this note.

## 1. Result and scope

Let $\mathsf W$ have density proportional to $\exp(2\beta\sum_p \operatorname{Re} U_p)$ on independent probability Haar links of the periodic $N^4$ box. Use unit quaternions, scalar real part, Euclidean chord distance, and one increasing pair per plaquette base. In particular

$$
 U_{ij}(x)=U_i(x)U_j(x+\hat i)U_i(x+\hat j)^{-1}U_j(x)^{-1}.
$$

For $h=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$, put

$$
 E_h(x)=8\,\operatorname{Im} U_{01}(x)\cdot
 \operatorname{Im}\big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),
 \qquad \psi_h(x)=E_h(x)-\mathsf W E_h(x).
$$

The factor 8 follows from $q-q^{-1}=2\operatorname{Im}q$ and the negative fundamental trace of a product of two imaginary quaternions. Subtraction uses the original torus mean. The definitions are in [LatticeGaugeModel4D, lines 566–576 and 604–611](Aperanton/LatticeGaugeModel4D.lean#L566) and [IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D, lines 162–178](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162). The precise two heads and schedule appear in [the companion comparison, §1](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md#L9).

Let $K_r$ condition on all links **based** at sup distance greater than $r$ from $x$, as in [UVCompositeOperatorLocalization4D, lines 369–374, 501–508 and 2426–2427](Aperanton/UVCompositeOperatorLocalization4D.lean#L369). For $4\mid N$, $\beta\ge2$, $N\ge100(1+\beta)^2$, and $r\ge 10+\lceil\beta^{2/3}\rceil$, I obtain

$$
 \boxed{\quad\|K_r\psi_h(x)\|_{L^p(\mathsf W)}
           \le C(p/\beta)^{4/3},\qquad 2\le p<\infty .\quad}                  \tag{1}
$$

All constants denoted $C$ are absolute, allowed to change between occurrences. The same estimate holds for any record made from those exterior links and independent noise. It also holds for records with a smaller protected radius $10+\lceil(\beta/p)^{2/3}\rceil$ when $2\le p\le\beta$. These are ordinary norms over the record. No bound on a conditional moment at each individual exterior is used.

The earlier local paper C76E8D (§5, lines 153–221) gives exponent $5/4$. The gain comes from a square-root distance bound in every $L^p$ for the change of local frames. Sections 2–3 prove it by inserting a linear exponential at the two ends of a narrow Wilson rectangle. The Gaussian integral there is an identity for the exact kinetic factor. The spatial action and full periodic normalization are retained. Sections 7–8 also give the stronger asymptotic bound $C(p/\beta)^{3/2}\log^2(2\beta/p)$ for $2\le p\le\beta$ using rectangles of variable width and height.

For the [two-loop schedule, lines 144–153, 246–264 and 439–442](Aperanton/TwoLoopRescaledSchedule4D.lean#L246), fix $\delta>0$ and let $R=\lfloor\delta/(16a_m)\rfloor$, $a_m=\ell_{\rm conf}/(2^mM_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$. With the specified positive slope and vanishing remainder, $\beta=c_1\log R+O_\delta(1+\log\log R)$. Thus (1) holds eventually at $r=R$, at $r=\lfloor4R/5\rfloor$, and throughout the outward annulus, uniformly in the site and head. The requested bound at $J R^{-5}$ off mass $C_{h,\delta}e^{-\gamma R}$ remains open.

## 2. Two gauge projections and the closing links

Take any axis as time and a fixed spatial link $e=(v,w)$ in a slice. Let $C_d$ denote the holonomy around the $1\times d$ strip swept out by $e$ over $d$ time steps, $1\le d<N$. Its based orientation is immaterial for $|1-C_d|$. On the complex $L^2$ space of all spatial links with product probability Haar, write $U,V$ for two configurations. Let $M$ multiply by the square root of the spatial Wilson weight and let

$$
 K(U,V)=\prod_a \exp(2\beta U_a\cdot V_a),
$$

with the product over spatial links $a$ and real four-dimensional dot product. Denote by $P$ the orthogonal projection averaging all site gauges in one slice, and by $P_0$ the projection averaging only gauges equal to 1 at $v,w$. They commute with $M,K$ by simultaneous gauge invariance. Put

$$
 T=M K P M,\qquad S=M K P_0 M .
$$

The time plaquette at $a=(i,j)$ has scalar part $U_a\cdot(g_i V_a g_j^{-1})$ with temporal links $g$. Thus $T$ integrates all temporal links for a step and $S$ sets the two at $v,w$ to 1, integrating the others. The multipliers account for each spatial face once around the trace. Both operators are positive trace class by the factorization in §3. Their kernels are continuous at finite $N,\beta$, and the cyclic integrals of products of at least two such kernels are their operator traces, by Hilbert–Schmidt pairing and kernel composition.

Let $f$ be any real linear functional of norm one on $\mathbb R^4$ applied to the coordinate of $e$. For real $\lambda$ let $A=e^{-\lambda f}S e^{\lambda f}$, where the exponentials act by multiplication. Write $U'_0,U'_d$ for the spatial edge values at these times in the gauge with the intervening temporal links at $v,w$ set to 1 and the starting frames fixed. Then

$$
 \mathsf W\exp\big(\lambda(f(U'_d)-f(U'_0))\big)
    =\frac{\operatorname{Tr}(A^d T^{N-d})}{\operatorname{Tr}(T^N)},
 \qquad |U'_d-U'_0|=|1-C_d| .                                               \tag{2}
$$

Indeed the selected $2d$ temporal links are two disjoint open chains. Conditional on their values in product Haar, take the gauge at each next vertex to be the gauge at its predecessor times the old temporal link. All other links undergo fixed left and right multiplications, preserving their product Haar measure. The transformed action is unchanged, and the integrand now uses the bare edge coordinates in this gauge. The remaining integrations are independent of the original chain values. In particular $\operatorname{Tr}(S^d T^{N-d})=\operatorname{Tr}(T^N)$. The exponentials in $A^d$ telescope. Multiplying the two spatial ends around the strip in this same gauge proves the norm identity.

For the closed trace the bound needed is

$$
 \frac{\operatorname{Tr}(S^N)}{\operatorname{Tr}(T^N)}
     \le B_\beta,\qquad
 B_\beta=e\,b^{-2}(1+12\beta)^3,\qquad b=\frac{8}{3\pi^3}.                   \tag{3}
$$

Gauge-fix only the first $N-1$ links in both chains as above. The ratio is the joint density at $(1,1)$ of the two remaining closing links relative to product Haar. To check this, keep the closing links as arguments of the integral. Integrating them gives the ordinary partition function and evaluating at $(1,1)$ gives the fully restricted trace. Densities are continuous and positive. With all other variables fixed a single closing link has density proportional to $e^{z\cdot q}$, $|z|\le12\beta$, because it sees six faces. The cap of chord radius $s=(1+|z|)^{-1/2}$ around the maximizing direction has Haar mass at least $b s^3$ by integrating $(2/\pi)\sin^2\theta$ for $0\le\theta\le s$ and using $\sin\theta\ge 2\theta/\pi$. Its exponent is at least $|z|-1/2$. Hence the normalized density is bounded by $e^{1/2} b^{-1}(1+12\beta)^{3/2}$. This bound survives averaging the other closing link. Multiplying a marginal bound by a conditional one proves (3), including the shared temporal face.

## 3. The strip exponential

For an individual spatial link let

$$
 B(u,z)=e^\beta(4\beta/\pi)\exp(-2\beta|u-z|^2),
 \qquad u\in S^3,\quad z\in\mathbb R^4 .
$$

Lebesgue integration of $B(u,z)B(v,z)$ gives $e^{2\beta u\cdot v}$. Indeed the exponent in the product is $2\beta-\beta|u-v|^2-4\beta|z-(u+v)/2|^2$. Use the product of these kernels over all spatial links, again denoted $B$. Then $K=BB^*$, and $B$ is Hilbert–Schmidt. Form two kernels

$$
 B_\pm(U,Z)=B(U,Z)e^{\pm\lambda(f(Z_e)-f(U_e))},
$$

where $f$ is extended linearly to the Euclidean integration coordinate. Both are Hilbert–Schmidt. Multiplying the two factors with opposite signs removes $f(Z_e)$. For equal signs under the normalized product at $U,V$, the integration coordinate $Z_e$ has mean $(U_e+V_e)/2$ and covariance $I/(8\beta)$. Consequently

$$
 B_+ B_-^*= e^{-\lambda f} K e^{\lambda f},
 \qquad B_\pm B_\pm^*=e^{\lambda^2/(4\beta)}K .                            \tag{4}
$$

Let $D=M P_0$. It commutes with $f$ since both endpoints of $e$ are fixed by the averaged gauges. Thus $A=(D B_+)(D B_-)^*$ and both diagonal products $(D B_\pm)(D B_\pm)^*$ equal $e^{\lambda^2/(4\beta)}S$. The full projection would not commute with $f$. With $\|\cdot\|_{\mathcal S_q}$ the Schatten norm, Hölder gives

$$
 \|A\|_{\mathcal S_N}
 \le\|D B_+\|_{\mathcal S_{2N}}\|D B_-\|_{\mathcal S_{2N}}
 =e^{\lambda^2/(4\beta)}(\operatorname{Tr} S^N)^{1/N}.
$$

Apply trace Hölder to the $N$ factors in (2) and use positivity of $T$, then (3). This gives

$$
 \mathsf W e^{\lambda(f(U'_d)-f(U'_0))}
 \le B_\beta^{\,d/N} \exp(d\lambda^2/(4\beta)).
$$

At chord length at least $s$, one of four coordinates has absolute difference at least $s/2$. Taking both signs with $|\lambda|=\beta s/d$ proves

$$
 \mathsf W\{|1-C_d|\ge s\}
 \le 8 B_\beta^{\,d/N} e^{-\beta s^2/(4d)}.                                \tag{5}
$$

For $d\le\beta$ the prefactor is bounded by an absolute constant under the size assumption of §1. Integrating the tail, or bounding the exponential moment of $\beta |1-C_d|^2/(8d)$ and maximizing a power against this exponential, gives

$$
 \|1-C_d\|_p \le C\sqrt{pd/\beta},\qquad 2\le p<\infty .                   \tag{6}
$$

For $d>\beta$ this follows directly from $|1-C_d|\le2$. Cubic symmetry, translations, conjugation and inversion allow every position and orientation. In particular at $d=1$ this proves the singleton charge estimate needed below. An independent check of its normalization is [LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D, lines 109, 146–160 and 440–444](Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440), where the deficit is $2-2\operatorname{Re}U_p=|1-U_p|^2$ and the charge exponent is $\beta/48$.

## 4. Local frames and the conditional integration by parts

Translate $x$ to 0 and work in a lifted patch in $\mathbb Z^4$. Write $\mathcal E$ for the exterior record. Choose the signed coordinate path in increasing coordinate order from 0 to each $y$ and write $T_y$ for its product. All paths, faces and links in the following local identities fit strictly inside the protected region used in §5. Set

$$
 L_i(y)=T_y U_i(y) T_{y+\hat i}^{-1},\qquad
 F_{ij}(y)=\sqrt\beta\,\operatorname{Im}(T_y U_{ij}(y) T_y^{-1}),
 \qquad w(y)=\sqrt{1+|y|_1}.
$$

The estimates used are

$$
 \|1-L_i(y)\|_p\le C w(y)\sqrt{p/\beta},\qquad
 \|F_{ij}(y)\|_p\le C\sqrt p.                                               \tag{7}
$$

To check the first, commute the appended positive $i$-step past each later coordinate **segment** and merge it with the original $i$-segment, cancelling when necessary. Each interchange changes the path product by a unit multiple on the left and right of the difference between a strip holonomy and 1. The strip has width one and length $|y_j|$ for $j>i$. There are at most three. Apply (6) and triangle. The second follows from (6) at length one. No independence between strips is required.

For real cochains use the exterior derivative $\partial$ defined by alternating forward differences, and its adjoint $\partial^*$ for counting measure with each increasing orientation counted once. Work in one fixed imaginary color $a$, of unit norm, using the same letters for the scalar components of $F$. Two estimates for $p\ge2$ are

$$
 \|(\partial F)_{ijk}(y)\|_p\le C w(y)p/\sqrt\beta,                         \tag{8}
$$

$$
 \left\|\mathsf W[A_0\langle F,\partial h\rangle\mid\mathcal E]
             -\tfrac12(\partial h)_{01}(0)\right\|_p
 \le C p^{3/2}\beta^{-1/2}\sum_e |h_e|w(y_e),\qquad A_0=F_{01}(0).           \tag{9}
$$

Here $h$ is any deterministic real 1-cochain supported on the permitted links, $y_e$ the base of $e$. The letter $h$ in (9) is local to that formula.

For (8), write $Q_{ij}=U_{ij}(y)$ and $Q_{ij}^{(k)}=U_k(y)U_{ij}(y+\hat k)U_k(y)^{-1}$. Reordering the path $ijk$ into $kji$ in two ways gives

$$
 Q_{ij} Q_{ik}^{(j)} Q_{jk}= Q_{jk}^{(i)} Q_{ik} Q_{ij}^{(k)} .
$$

In a product of three unit quaternions the difference from 1 minus the three individual increments is bounded in norm by the sum of the three pairwise products of increment norms, by telescoping. Conjugate by $T_y$, take imaginary parts, and multiply by $\sqrt\beta$. The error is $O(p/\sqrt\beta)$ in $L^p$ by (6) and Hölder. The shifted faces now use frames $T_y U_i(y)$ in place of $T_{y+\hat i}$. Conjugation of an imaginary vector $v$ by a unit $q$ changes it by at most $2|1-q||v|$. Equation (7) at $2p$ therefore adds $O(w(y)p/\sqrt\beta)$. The resulting signed difference of the six terms is $\pm(\partial F)_{ijk}(y)$.

For (9), first take $h=1_e$, $e=(y,i)$. Vary $U_e$ by left multiplication with infinitesimal generator $\beta^{-1/2}T_y^{-1}aT_y$, defining a vector field $\mathcal D_e$. Its divergence against Haar is zero. In fact if the path to $y$ does not use $e$ the axis is fixed on this link. If it does, simplicity forces the last step to be $U_e^{-1}$. Then $T_y=Q U_e^{-1}$ with $Q$ independent of $U_e$, and the vector at $U_e$ is $U_e Q^{-1}aQ/\sqrt\beta$, again giving a Haar-preserving variation.

Let $\mathcal A=2\beta\sum_p\operatorname{Re}U_p$ be the log weight. For all links in use,

$$
 \mathcal D_e\mathcal A=-2\langle F,\partial 1_e\rangle+\mathcal R_e,
 \qquad \|\mathcal R_e\|_p\le C w(y)p/\sqrt\beta.                           \tag{10}
$$

Indeed a forward occurrence of $e$ in a face with base $z$ inserts the generator immediately before $U_e$, and an inverse occurrence inserts its negative immediately after $U_e^{-1}$. Transport the insertion to $z$ by the face prefix $Q'$ up to that position. In the frame at 0 its axis is the conjugate of $a$ by $T_z Q' T_y^{-1}$. This product telescopes into at most four neighboring $L_j$ or their inverses, all with weights bounded by $C w(y)$. By (7) the axis error is $O(w(y)\sqrt{p/\beta})$ in $L^p$. The identity $\operatorname{Re}(a q)=-a\cdot\operatorname{Im}q$ gives the factor $-2$ times the signed scaled face. Hölder at $2p$ and the six incident faces give (10). The same calculation at the base 0 gives

$$
 \|\mathcal D_e A_0-(\partial 1_e)_{01}(0)\|_p
 \le C w(y)\sqrt{p/\beta}.
$$

Here the derivative vanishes for nonincident links. For an incident link the additional error in replacing the electric face by 1 is at most its chord distance from 1, estimated by (6).

Integrating $\mathcal D_e(A_0 e^{\mathcal A})$ against Haar gives zero also after multiplication by any bounded exterior tester. For noisy records one first averages over the independent noise. Thus

$$
 2\mathsf W[A_0\langle F,\partial 1_e\rangle\mid\mathcal E]
   =\mathsf W[\mathcal D_e A_0+A_0\mathcal R_e\mid\mathcal E].
$$

Conditional contraction, Hölder, (7) and (10) prove (9) for $1_e$. Linearity and triangle give (9) as stated. In particular the leading term is deterministic for both choices of magnetic face.

## 5. Finite differences and the site

Let $\theta$ be the unit $kl$ face at $\hat0$ minus the unit $kl$ face at 0. Since $T_{\hat0}=U_0(0)$, the exact identity in three colors is

$$
 \beta E_h(0)=8\sum_a A_0^{(a)}\langle F^{(a)},\theta\rangle .
$$

On cochains in the lifted lattice let $\mathcal L=\partial\partial^*+\partial^*\partial$. It is the componentwise positive nearest-neighbor Laplacian. Mixed terms cancel since the coordinate differences commute and exterior multiplication and contraction anticommute for different coordinates. Put $P_*=I-\mathcal L/16$. Its scalar kernel stays put with probability $1/2$ and makes each signed unit move with probability $1/16$. For integer $t\ge1$ write

$$
 W_t=\tfrac1{16}\sum_{j=0}^{t-1}P_*^j\theta,\qquad
 h_t=\partial^*W_t,\quad g_t=\partial W_t,\qquad
 \theta=\partial h_t+\partial^*g_t+P_*^t\theta .                            \tag{11}
$$

All support, including adjacent plaquettes in (8)–(10), lies within distance $t+10$. The paths connecting these bases to the origin remain in the same cube. For the choice below this lifts without ambiguity.

The required deterministic estimates are

$$
 \|P_*^t\theta\|_1\le C t^{-1/2},\qquad
 \sum_y w(y)(|h_t(y)|+|g_t(y)|)\le C t^{1/4}.                              \tag{12}
$$

Here absolute values include the sum over orientations. To check both estimates, denote the $j$-step scalar kernel by $p_j$. A signed first difference of $p_j$ has $\ell^1$ norm at most $C(1+j)^{-1/2}$ and first absolute spatial moment at most $C$. Indeed at each step choose a coordinate uniformly, then a displacement $-1,0,1$ with probabilities $1/4,1/2,1/4$. Conditional on the coordinate counts $n_i$ the kernel is a product of centered binomials of sizes $2n_i$. In the differenced coordinate the norm is twice the central probability by unimodality, bounded by $C/\sqrt{1+n_i}$ by the central binomial estimate. Its first absolute moment is bounded by a constant by telescoping on each side of the mode. Other coordinates contribute at most $C\sqrt j$ times the norm. Averaging uses $\mathbb E(1+n_i)^{-1/2}\le C(1+j)^{-1/2}$ by splitting at $j/8$ and using the binomial variance on the lower tail.

For any second difference split the walk into two nearly equal times and put one difference on each factor of the convolution. The $\ell^1$ norm is $O((1+j)^{-1})$. The first absolute moment is $O((1+j)^{-1/2})$ by $|z+z'|_1\le |z|_1+|z'|_1$. Cauchy–Schwarz now gives weighted norm with $w(y)=\sqrt{1+|y|_1}$ at most $C(1+j)^{-3/4}$. This includes repeated directions, backward differences and bounded translations. Each term for $h_t,g_t$ already contains the difference in $\theta$. Summation over $j<t$ gives (12).

Apply (9) to the first term of (11). In the second term move $\partial$ onto $F$ by summation by parts, use (8) and multiply by $A_0$ with Hölder. The last term costs at most $C p t^{-1/2}$ by (7) and (12). Sum the colors and subtract the torus mean. The deterministic terms from (9) cancel, and centering increases the error by at most a factor of two. Thus

$$
 \|\mathsf W[\beta\psi_h(0)\mid\mathcal E]\|_p
 \le C\left(p t^{-1/2}+p^{3/2}\beta^{-1/2} t^{1/4}\right).                 \tag{13}
$$

For $2\le p\le\beta$ take $t=\lceil(\beta/p)^{2/3}\rceil$. Both terms are bounded by $C p^{4/3}\beta^{-1/3}$. Divide by $\beta$ to prove (1). For $p>\beta$ use $|\psi_h|\le32$.

## 6. Probability for the coordinate paths

For every $p\ge2$, Markov applied to (1) gives

$$
 \mathsf W\{|K_r\psi_h|>e C (p/\beta)^{4/3}\}\le e^{-p}.                    \tag{14}
$$

For example $p=\sqrt\beta$ gives a threshold $e C\beta^{-2/3}$ outside probability $e^{-\sqrt\beta}$. For a fixed finite tuple take the union of these ordinary exceptions. Both signs use the same site estimate. The zero-tilt projected variance of one site is $O(\beta^{-8/3})$ by $p=2$.

There is a second gain by using rectangular loops with both lengths variable. The price is a logarithm at each of two summations. The final bound is (23) below.

## 7. Parallel strips and wider rectangles

Write $C_{w,d}$ for the rectangular holonomy of width $w$ and height $d$ in coordinate directions. For $1\le w,d\le\beta$ under the size assumption of §1 I obtain

$$
 \|1-C_{w,d}\|_p
 \le C\left(\sqrt{\frac{pwd}{\beta}}
      +\frac{(p+d)w\log(2w)}{\beta}\right),\qquad p\ge2 .                    \tag{15}
$$

The two axes can be interchanged. No independence of plaquettes in a rectangle will be used.

### 7.1 A simultaneous charge estimate

For a set of distinct parallel spatial edges $a$ on a slice, fix both temporal endpoint chains of each for $j$ steps, fixing a shared chain only once. Denote the number of distinct endpoints by $q$ and the spatial edge differences at the ends of the resulting strips in this gauge by $X_a\in\mathbb R^4$. The variables here are defined by transforming the ordinary field as in (2). Then for vectors $\alpha_a\in\mathbb R^4$ and $1\le j<N$,

$$
 \mathsf W\exp\left(\sum_a\alpha_a\cdot X_a\right)
 \le H_\beta^{qj/N}
           \exp\left(\frac j{4\beta}\sum_a|\alpha_a|^2\right),
 \qquad H_\beta=\sqrt{B_\beta}.                                             \tag{16}
$$

Indeed replace $P_0$ by the average fixing the $q$ endpoints, and replace $\lambda f$ by the indicated linear functional of all marked edge coordinates. The open chains are disjoint. Each additional closing density costs at most $H_\beta$ by the conditional bound of §2, integrating over any still unassigned closing links before using that bound. In (4) the independent Gaussian integration variables add their variances. All remaining factors in the two Hölder inequalities are unchanged.

For a straight interval $J$ of length $j\le\beta$ in the width direction of the proposed rectangle, let $D_{t,J}$ be the squared chord of the strip along $J$ between heights $t$ and $t+1$. Use $0\le t\le N-2$. Interchange the roles of the axes in (16), taking as marked edges the $N-1$ successive height edges at the beginning of $J$. Thus $q=N$ and $|X_t|^2=D_{t,J}$. Integrate (16) in independent $\alpha_t$ with centered Gaussian law of covariance $(\beta/j)I_4$. The one-coordinate moment $\mathbb E e^{G^2/4}=\sqrt2$ for a standard real normal $G$ gives

$$
 \mathsf W\exp\left(\frac{\beta}{2j}
                  \sum_{t=0}^{N-2}D_{t,J}\right)
 \le H_\beta^j\, 2^{2(N-1)}\le e^{C N}.                                    \tag{17}
$$

Here $j\log H_\beta\le C N$ by §1. Only the joint upper bound uses the auxiliary normal variables. The left side integrates the actual strip holonomies.

### 7.2 A product in the exponential

Take the original height direction as time again. The horizontal path has successive links $a_1,\ldots,a_w$. For an interval $J$ in this path write $U_J$ for the ordered product. Write $I$ for the entire path, and take $f(U)=b'\cdot U_I$ with $|b'|=1$. Use the two endpoint projection $P_0$ for the **whole path**. It commutes with $f$ by cancellation of internal gauges. The same open-chain argument gives (2) for the two endpoint products and $C_{w,d}$. To factor $A$, keep the Gaussian kernel $B$ and use

$$
 g(z)=\frac{2z}{1+|z|^2},\qquad
 F(Z)=b'\cdot\prod_{i=1}^w g(Z_{a_i}),\qquad
 B_\pm(U,Z)=B(U,Z)\exp\big(\pm\lambda(F(Z)-f(U))\big).
$$

The mixed product still gives $e^{-\lambda f}K e^{\lambda f}$. For the diagonal products write $G_\pm=B_\pm B_\pm^*$. At $U,V$ let $\mathbb E_{U,V}$ average the independent normal variables of §3 with means $m_i=(U_{a_i}+V_{a_i})/2$ and covariance $I/(8\beta)$. Then

$$
 G_\pm(U,V)= K(U,V)\,
 \mathbb E_{U,V}\exp\big(\pm\lambda(2F(Z)-f(U)-f(V))\big).
$$

The map $g$ has norm at most one, derivative norm at most two, and bounded second derivatives by its formula. Thus $F$ is 2-Lipschitz separately in each variable. Reveal the $w$ marked normal variables successively and take the martingale of conditional expectations of $F$. Given the past, each next centered increment is a centered 2-Lipschitz function of one normal variable. Jensen with an independent copy $Z'$ bounds the conditional exponential moment at $\theta$ by

$$
 \mathbb E_{U,V}\cosh(2\theta |Z_{a_i}-Z'_{a_i}|)
 \le e^{2\theta^2/\beta}.
$$

In fact the difference is symmetric with covariance $I/(4\beta)$, with radial moments $(k+1)!/(2\beta)^k$ at order $2k$ by four-dimensional polar integration. The series estimate follows from $(k+1)!k!\le(2k)!$. Iterating gives the centered exponential estimate $\exp(8\lambda^2 w/\beta)$ for $\theta=\pm2\lambda$.

To estimate the bias, partition $I$ in a binary tree of consecutive intervals $\mathcal T$, splitting at the middle into lengths differing by at most one until reaching singletons. Set $m_J=(U_J+V_J)/2$, $\Delta_J=|U_J-V_J|^2$. For siblings $J_1,J_2$ in order,

$$
 m_{J_1}m_{J_2}-m_{J_1\cup J_2}
       =-\tfrac14(U_{J_1}-V_{J_1})(U_{J_2}-V_{J_2}).
$$

The order matters, and the identity holds for quaternions as written. Its norm is bounded by $(\Delta_{J_1}+\Delta_{J_2})/8$. At each leaf,

$$
 |\mathbb E_{U,V} g(Z_{a_i})-m_i|
 \le C/\beta+|g(m_i)-m_i|
 \le C/\beta+\Delta_{\{a_i\}}/4 .
$$

The first error uses Taylor's formula and the centered second moment. The second uses $1-|m_i|^2=\Delta_{\{a_i\}}/4$. Products of expectations equal expected products here by independence and bilinearity. All factors have norm at most one. Telescoping from leaves to root bounds $|2\mathbb E_{U,V}F-f(U)-f(V)|$ by $C(w/\beta+\sum_{J\in\mathcal T}\Delta_J)$. Consequently, with an absolute $C_0$,

$$
 G_\pm(U,V)\le K(U,V)
 \exp\left(C_0(\lambda^2+|\lambda|)\frac w\beta
               +C_0|\lambda|\sum_{J\in\mathcal T}\Delta_J\right).             \tag{18}
$$

### 7.3 Returning to the periodic trace

The right side of (18) is invariant under simultaneous slice gauges on $U,V$, including at the internal endpoints of all the subintervals. With $D=M P_0$ as before, take the trace of $(D G_\pm D^*)^N$. All kernels are pointwise nonnegative, so (18) can be substituted around the trace. For the resulting simultaneous-gauge-invariant majorant, the two averages $P_0$ on either side of each step reduce to one average over the relative gauges. Therefore $\Delta_J$ on step $t$ becomes precisely $D_{t,J}$, with the two outer endpoint temporal links fixed on every step.

Drop the last layer $t=N-1$ from the summed charges at log cost $\le4 C_0|\lambda|(2w-1)$ since $\#\mathcal T=2w-1$. The remaining charges, defined by closed loops, are gauge invariant and do not read the two closing links. Fixing the first $N-1$ steps on the two chains is free by the argument of §2. For the last step, given all other links, the density of the two closing links evaluated at the identities is at most $B_\beta$. Hence

$$
 \frac{\operatorname{Tr}((D G_\pm D^*)^N)}{\operatorname{Tr}(T^N)}
 \le B_\beta\, e^{8 C_0|\lambda| w+C_0 N(\lambda^2+|\lambda|)w/\beta}
 \,\mathsf W\exp\left(C_0|\lambda|
                \sum_{J\in\mathcal T}\sum_{t=0}^{N-2}D_{t,J}\right).           \tag{19}
$$

The last expectation is fully ordinary. In particular (17) is used only after the two closing constraints have been removed.

Let $L_w=\sum_{J\in\mathcal T}|J|\le w(1+\lceil\log_2 w\rceil)$. For $2C_0|\lambda|L_w\le\beta$ apply generalized Hölder with weights $2C_0|\lambda|\,|J|/\beta$, using the constant 1 for any unused weight. By (17) the expectation in (19) is at most $\exp(C N|\lambda| L_w/\beta)$. The two Schatten inequalities of §3 now give

$$
 \log\mathsf W e^{\lambda(f(U'_d)-f(U'_0))}
  \le \frac dN\log B_\beta+
            C d\left(\lambda^2 w/\beta+|\lambda| L_w/\beta\right),           \tag{20}
$$

where $U'_d,U'_0$ stand for the two spatial configurations in the open-chain gauge. The factor $8C_0|\lambda|w/N$ per step was absorbed using $N\ge\beta$. In detail, $\|D B_\pm\|_{\mathcal S_{2N}}^{2N}=\operatorname{Tr}((D G_\pm D^*)^N)$, so the two estimates (19) occur with powers $d/(2N)$ each in the normalized trace.

In (20) the first term is bounded by an absolute constant. Use both signs and a positive $\lambda$ equal to a sufficiently small absolute multiple of $\min\{s\beta/(dw),\beta/L_w\}$. At height $C d L_w/\beta+s$ in a single coordinate the two-sided probability is at most $C\exp(-c\min\{s^2\beta/(dw),s\beta/L_w\})$ for absolute $c>0$. Integrating the sum of the corresponding Gaussian and exponential tails bounds the $p$-norm by $C(d L_w/\beta+\sqrt{pwd/\beta}+p L_w/\beta)$. Summing over four coordinates proves (15).

### 7.4 Sharper second moment by reflection

For $1\le w,d<N$ there is a simpler second-moment estimate

$$
 \mathsf W |1-C_{w,d}|^2\le Cwd/\beta .
$$

For a rectangle of height $2j<N$ hold the entire spatial fields in the middle time slice and the opposite slice, $N/2$ time steps away. Given these, the two halves of the time circle are independent and their laws agree by reflection, since no plaquette crosses one of these slices without meeting it and a reversed temporal plaquette has unchanged real trace. Transport each of the two horizontal ends to the middle slice by its own pair of temporal paths. Call the products $X_+,X_-$, both read in the positive width direction. They are conditionally iid, and the rectangle chord is $|X_+-X_-|$. If $X_0$ is the width product in the middle slice, the conditional second moment of that difference is twice the conditional variance of $X_+$, bounded by twice the conditional expectation of $|X_+-X_0|^2$. Thus the height-$2j$ second moment is at most twice the height-$j$ one. Iterate for dyadic heights and use (6) on width $w$ and height 1. For general height split it into distinct dyadic lengths. Reading all the width products in common frames along the temporal sides, triangle in $L^2$ costs the sum of the square roots of these lengths times $C\sqrt{w/\beta}$. That sum is at most $C\sqrt d$. The higher moments in (15) require additional control.

## 8. Averaging the frame estimates

Let $2\le p\le\beta$, $B_*=\beta/p$, $s=\lceil\sqrt{B_*}\rceil$. We can assume $B_*$ exceeds a sufficiently large numerical constant, since otherwise boundedness gives (23) after enlarging $C$. Use a protected radius $r\ge1000s$. The constants here keep all paths inside the allowed lifted patch. The conclusion (23) also holds with the radius $10+\lceil(\beta/p)^{2/3}\rceil$ of §1 after enlarging an absolute constant, since $B_*^{2/3}\ge1000\lceil\sqrt{B_*}\rceil$ for all sufficiently large $B_*$.

### 8.1 Shifted dyadic paths

Take $L$ the least power of two $\ge8s$. Choose a shift $b_*$ uniformly in $\{0,\ldots,L-1\}^4$, independently of the field. At each dyadic length $a=1,2,4,\ldots,L$ use the grid of half-open cubes with lower corners $b_*+a\mathbb Z^4$. These grids are nested. For each vertex $y$ with $|y|_\infty\le3s$ take a path from $o=(-3L,-3L,-3L,-3L)$ to the lower corner of its length-$L$ cube, then to the lower corner of its length-$L/2$ cube, and so on to $y$. At every stage use increasing coordinate order. Each segment is positive or empty. The resulting monotone path has product $Q_y$. Put $T_y=Q_0^{-1}Q_y$, so that $T_0=1$. All paths and modified paths below are confined to the lifted protected cube, since $L<16s$ and the vertices on each monotone path lie coordinatewise between its endpoints. Use the definitions of $F,L_i$ in §4 with these frames, now depending on the shift.

For every neighboring pair $y,y+\hat i$ in the patch and every $p\le p'\le4p$,

$$
 \mathbb E_{b_*}\|1-L_i(y)\|_{p'}
      \le C\sqrt{p/\beta}\log(2B_*).                                       \tag{21}
$$

The expectation is **outside** the ordinary norm. To prove it, suppose the smallest shared cube has side $a\ge2$. The two paths coincide to its corner. From that corner compare the two monotone paths to $y+\hat i$, one via $y$ with a final unit edge. After cancelling the common prefix, each path has at most four segments per dyadic step of length at most the step size, plus the final edge if needed. Reorder the segments of each path by coordinate, using adjacent interchanges of whole segments. The final ordered paths agree after merging collinear segments. Every inverted pair is interchanged at most once, and each interchange costs a rectangular chord by unitarity. If the two lengths are $w',d'$, (15) bounds the cost by

$$
 C\left(\sqrt{p/\beta}\sqrt{w'd'}
       +\frac{\log(2a)}{\beta}(w'd'+p\min(w',d'))\right)
$$

by using the shorter side as width. The sum of square roots of segment lengths is $O(\sqrt a)$ by geometric summation. The sum of lengths is $O(a)$. Also $\min(w',d')\le\sqrt{w'd'}$. Thus the conditional cost at this scale is bounded by

$$
 C\left(a\sqrt{p/\beta}+
             \frac{(a^2+pa)\log(2a)}{\beta}\right).
$$

If there is no shared cube through side $L$, use the initial point $o$ as common anchor. The same bound with $a=L$ holds since the four initial segments have lengths at most $4L$. All lengths are $\le\beta$ when $B_*$ is sufficiently large. The conjugation by $Q_0$ has no effect on the chord. The probability of first sharing at $a$ is at most the probability of separation at $a/2$, which is $2/a$ by the uniform shift in coordinate $i$. Failure to share at $L$ costs probability $1/L$. Summing gives

$$
 C\left(\sqrt{p/\beta}\log(2L)
          +\frac{L\log(2L)+p\log^2(2L)}{\beta}\right).
$$

This gives (21) since $L\le C\sqrt{B_*}$ and $\log(2B_*)\le C\sqrt{B_*}$. All averaging here is over a finite set of deterministic choices. No path is chosen by inspecting the Wilson field.

### 8.2 Local errors and projection

With these paths the estimate for $\|F_{ij}(y)\|_{p'}$ in (7) is unchanged. For (8) take first the $L^{2p}$ norm for a fixed shift, then average the bounds using (21) at $4p$. This gives

$$
 \mathbb E_{b_*}\|(\partial F)_{ijk}(y)\|_{2p}
   \le C p\beta^{-1/2}\log(2B_*).
$$

There is a change to the integration by parts. Each $T_y=Q_0^{-1}Q_y$ uses a specified link at most twice, since both component paths are monotone. Thus the Haar divergence of the moving-axis field $\mathcal D_e$ has absolute value at most $C/\sqrt\beta$. Indeed expand in the three fixed left multiplication generators with coefficients from $T_y^{-1}aT_y/\sqrt\beta$, differentiate each coefficient in its own direction, and use the bound on occurrences and unit norm. The identity following (10) now includes $A_0\operatorname{div}\mathcal D_e$ on the right. The derivative of $A_0$ needs no frame derivative, because $T_0=1$ identically. For (10), take the $L^{2p}$ norm and apply Hölder at $4p$ before averaging the path errors. Consequently (9) has the following version for a deterministic cochain $h'$,

$$
 \mathbb E_{b_*}
 \left\|\mathsf W[A_0\langle F,\partial h'\rangle\mid\mathcal E]
              -\tfrac12(\partial h')_{01}(0)\right\|_p
 \le C p^{3/2}\beta^{-1/2}\log(2B_*)\,\|h'\|_1 .                            \tag{22}
$$

Finally $T_{\hat0}$ may differ from $U_0(0)$. The error in using $8\sum_a A_0^{(a)}\langle F^{(a)},\theta\rangle$ for $\beta E_h(0)$ is at most $16|F_{01}(0)||F_{kl}(\hat0)||1-L_0(0)|$ with the full three-color norms. Its averaged $L^p$ cost is at most $C p^{3/2}\beta^{-1/2}\log(2B_*)$ by Hölder at $4p,4p,2p$ and (21). This error is paid before subtracting the torus mean.

### 8.3 Truncating the linear identity

Use (11) with $t=s^2$ on the infinite lattice. The first-difference and second-difference estimates in §5 give

$$
 \|P_*^t\theta\|_1\le C/s,\qquad
 \|h_t\|_1+\|g_t\|_1\le C\log(2s).
$$

To avoid paths of length $t$, choose $\chi(y)=\max(0,\min(1,2-|y|_\infty/s))$. Multiply (11) by $\chi$ at the bases, so $\chi\theta=\theta$. Move the multiplier inside each derivative and collect the errors into $\xi$. Each commutator uses first differences of $\chi$ bounded by $1/s$, hence

$$
 \theta=\partial(\chi h_t)+\partial^*(\chi g_t)+\xi,\qquad
 \|\xi\|_1\le C\log(2s)/s .
$$

All terms are supported through radius $2s+1$, including $\chi P_*^t\theta$. The faces and prefixes used in the estimates lie within $3s$ for large $s$. Pair with $F$, multiply by $A_0$, condition and center as in §5. Use (22) on $\chi h_t$, the averaged curl bound on $\chi g_t$, and the singleton estimate for $\xi$. The left side after including the frame correction is independent of the shift. This proves

$$
 \|\mathsf W[\beta\psi_h(0)\mid\mathcal E]\|_p
 \le C\left(\frac{p\log(2s)}s+
        \frac{p^{3/2}}{\sqrt\beta}\log(2B_*)\log(2s)\right).
$$

In particular for both heads on the ordinary law,

$$
 \boxed{\quad\|K_r\psi_h(x)\|_p
       \le C(p/\beta)^{3/2}\log^2(2\beta/p),\qquad 2\le p\le\beta .\quad}     \tag{23}
$$

The same estimate holds for the exterior records of §1 at the radii specified at the start of §8. The logarithms come from summing the possible separation scales of two neighbors and from summing the unweighted second differences. At $p=2$ this gives projected variance at most $C\beta^{-3}\log^4\beta$. For every $\varepsilon>0$ one can also use $C_\varepsilon(p/\beta)^{3/2-\varepsilon}$ in the stated range.

## 9. Remaining physical estimate

In [the companion comparison, §8](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md), the site test asks for a fixed $J$ before $\delta$ and an ordinary exponential exception in $R$ at height $J R^{-5}$. Markov gives failure at most $e^{-p}$ at $e$ times the bound in (23), but here $p\le\beta=O_\delta(\log R)$. Taking $p$ proportional to $R$ in (14) also loses the gain. Even the improved second-moment upper bound decays only as a power of $\log R$ with logarithmic corrections. The estimates on (8) and (10) use absolute norms of nonlinear remainders after the local signed cancellation. They provide no decay of those remainders with the distance to the exterior. These estimates decide neither the requested site inequality nor its negation. They also give no control at the growing signed tilt.
