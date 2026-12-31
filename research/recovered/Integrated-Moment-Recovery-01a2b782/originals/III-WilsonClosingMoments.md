# Signed moments of the closing Wilson plaquettes

27 December 2026. Supplement to [S, signed shells](https://chatgpt.com/library?file_id=libfile_fde3_f-8c2b9284e51c8191804c2e69ecf55a5b_78ed59bab5b08191b94c49438ccfef53&account_id=personal), [O, ordinary cell](https://chatgpt.com/library?file_id=libfile_fde3_f-1fe6e5ad5620819182a8168656d0fd19_78ed59bab5b08191b94c49438ccfef53&account_id=personal) and [P, projected heads](https://chatgpt.com/library?file_id=libfile_fde3_f-c19b82a2e1408191a2ae5a6b4baf9e8c_78ed59bab5b08191b94c49438ccfef53&account_id=personal). Prefixes, positive-base geometry and equations with these letters are those of the named notes. This paper starts at S (35)–(39).

## 1. What is bounded

Use the positive-link SU(2) torus with probability Haar and density $\exp(2\beta\sum_f\operatorname{Re}_{\mathbb H} U_f)/Z$, each increasing face once. Write $P$ also for expectation when no equation number follows. Write $Q_r$ for conditioning on all links with positive **base** at periodic sup distance $>r$ from the site, $\Pi_r=Q_r-P$ and $\mathcal A_r=r^{-1}\sum_{j=0}^{r-1}\Pi_{r+j}$. Take
$$
 X_j=8F_{01}(0)\cdot(F_j(\hat0)-F_j(0)),\qquad j=12,23 ,
$$
in the time-first tree. Thus the difference is on the transported magnetic slot. Both signs use the same predictions with sign reversed. In absolute value $X_j\le16$ and the centered cap is 32.

Assume the schedule of S §1. In particular $a=\ell/(2^m M)$, $N=2^{1+K(m)+m}M$, $K(m)\ge m$, $R=\lfloor\delta/(16a)\rfloor$ and $\beta=(11/(6\pi^2))\log R+O_\delta(1+\log\log R)$ at every fixed positive physical separation. We use $4\mid N$, $2\le\beta\le N$, the size hypothesis for the paired current below, and a chart with its unit neighbors in the ball and away from its periodic copies. One may take $N>8r+8$ and work in the unique local lift. At the physical endpoint allow the whole interval $R\le r<2R$, choosing the onset for this larger interval. The estimates are uniform under translation.

**Projected moment bound.** For a numerical $C$ and all sufficiently late levels, every real $p\ge1$, $t=\sqrt{p/\beta}$, and $r\ge 4+2\max(1,t^{-1/2})$ within these margins,
$$
 \begin{split}
 \|\Pi_r X_j\|_p,\ \|\mathcal A_r X_j\|_p
       &\le C\min(1,t^{9/2}),\\
 \|\Pi_r C_0\|_p,\ \|\mathcal A_r C_0\|_p
       &\le C\min(1,t^4).
 \end{split}                                                        \tag{40}
$$
Here $C_0$ is the 24-half-trace cell of S. For the average, only the first ball needs to contain the chart. The same proof gives the corresponding bounds at the shorter scale $L$ in (50). These statements use the Wilson current estimates specified in §3. They have no deletion. The proof keeps projected higher monomials when changing frames. A separate absolute estimate on the intermediate nonlinear field would not give the result.

**Actual closing rows.** Use the spanning tree, early rungs and subsequent square closures of S §8.2, with $s=r+1$, $J=128s^3+O(s^2)$ chords, $J_0=s(2s+1)\lfloor2s/l\rfloor$, $l=\lceil10^{14}\beta\log r\rceil+2$, $n_c=J-J_0$. For the original incoming histories $\mathcal H_{i-1}$ put
$$
 m_*=\lceil(24(e-1)+48)\beta+60\log r\rceil,\quad
 v_i(u)=\sum_{k=1}^{D-1} a_{ik}Y_k(u),\qquad
 a_{ik}=\operatorname{Cov}(U,Y_k(u_i)\mid\mathcal H_{i-1})
$$
with S (35)'s real Haar orthonormal basis, constant first, of restrictions of polynomials through degree $m_*$. For $U=X_j$ or the **full** $V_j$ in S (5) we obtain at physical radius
$$
 \boxed{\displaystyle
 \sum_{i=1}^{n_c}P\int\frac{|v_i(u)|^2}{p_i(u)}\,du
       \le C\beta^{-9/2}.}                                           \tag{41}
$$
The budget is for all $D=O_\delta(\log^3 r)$ coordinates together. The same sum for the cell is at most $C\beta^{-4}$. For the short $W_X$ of S (9) one can add $O(r^{-40})$ with a constant factor on the first term. These are bounds for the ordinary interacting prefixes, including atypical ones with their actual probabilities.

At $p=2$ the root mean square of a remaining head row is consequently at most $C r^{-3/2}\beta^{-9/4}$. The requested fourth power would require $O(r^{-11/2})$ here and the fifth power $O(r^{-13/2})$. Neither follows. Section 5 gives an obstruction on the actual good shell to bounding the inverse density by a modest uniform constant. Sections 6–8 give a signed estimate for the posterior derivative and a finite test using only the degree-one vector in auxiliary Gaussian observations of a genuine closure. The physical power in that test remains open.

## 2. The original quadratic form and the score

At fixed history take $u$ to be the next unit-square word. The three other links are known. Relative to the fresh link this is a fixed multiplication on both sides and possibly inversion, an isometry for the round unit sphere and probability Haar. Keep all other **raw** links $z$ as latent coordinates. The conditional joint law on this fiber has the form
$$
 \frac{e^{B(z)+2A(z)\cdot u}\,dz\,du}{\int e^{B(z)} Z(A(z))\,dz},
 \qquad Z(A)=\int e^{2A\cdot u}\,du,\quad |A|\le6\beta.                \tag{42}
$$
The vector is the transformed sum of the six oriented staples times $\beta$. Write $\mu$ for the hidden marginal with weight $e^B Z$ and exactly the denominator in (42), $p_A=e^{2A\cdot u}/Z(A)$ and $p_i=\mu p_A$. The posterior is $\mu_u=p_A(u)\mu/p_i(u)$. A bracket with this subscript always includes that last division.

Let $d_i(u)=\mu_u U(u,z)-P[U\mid\mathcal H_{i-1}]$, $n_i=p_i d_i$. The coefficient $a_{ik}$ is exactly $\int n_i Y_k$ and $\int n_i=0$. Orthogonality of the successive conditional differences, with $M_0=P[U-PU\mid\mathcal H_0]$, gives
$$
 \mathcal B(U):=\sum_i P\int n_i^2/p_i
     =\|\Pi_r U\|_2^2-\|M_0\|_2^2 .                                 \tag{43}
$$
Indeed all the tested fields have interior support, and all faces meeting the free set have bases within $r+1$, so the one-layer conditional is the full exterior prediction. The early record obeys S (31). S (36) bounds each difference $n_i/p_i-v_i/p_i$ by $2\|U\|_\infty(1+\sqrt D)r^{-60}$ uniformly, using that $U$ misses the current link. Hence the square roots of the two summed prices differ by at most $\sqrt{n_c}$ times this bound. This argument never estimates a signed coefficient by a square in a hidden completion. For any prefix-dependent test $f_i=\sum b_{ik}Y_k$, conditional Cauchy–Schwarz also gives
$$
  \left|\sum b_{ik}a_{ik}\right|^2
       \le \operatorname{Var}_{p_i}f_i\,\int n_i^2/p_i.
$$
In particular for the first vector $\sum_i P|\operatorname{Cov}(U,u_i\mid\mathcal H_{i-1})|^2\le\mathcal B(U)$ since the sum of the four coordinate variances is at most one.

For a smooth insertion, differentiation on the sphere gives, with $P_u^\perp=I-uu^\top$,
$$
 \nabla d_i(u)=\mu_u\nabla_u U+
     2P_u^\perp\operatorname{Cov}_{\mu_u}(U,A_{\rm rest}).           \tag{44}
$$
In fact $A=A_{\rm seen}+A_{\rm rest}$ and the first summand is constant on the hidden space. Differentiate both integrals of the posterior ratio. At fixed raw $z$ the axial $X_j,T_j,V_j$ and the detour $W_X$ all miss the closing row, including the **two** half-traces in the F112 contact. Thus their first term in (44) vanishes. There is a contact contribution to the covariance. In a chart moving the inner frame with $u$, or for any insertion using the new link, one must differentiate the insertion as well as the transformed density, including its Jacobian. A gauge-fixed chart is unnecessary here.

The identities $\Pi_r X_j=\Pi_r(T_j+V_j)$ of S (2)–(7) hold also at both endpoints of each prefix by nesting. Here
$$
 V_j=8N_{01,b}\cdot\partial F_j+
         8B_{01,b}\cdot\partial N_{j,a_0}
             +(12/\beta)\partial(d_{01,j}h_j).
$$
The first $N$ includes $dF$ and $d^*F-J$ with their signed kernels. The same is true of the second. For F123 the contact is zero. For F112 $d_{01,12}(\hat0)=-d_{01,12}(0)>0$, giving the **sum** of half-traces in this formula. Conditional projection of the terminal $8B_{01,b}\cdot\partial B_{j,a_0}$ costs $C(1+\beta)e^{-c b/\beta}/a_0$ by S (8), with $b=\lfloor r/8\rfloor$, $a_0=\lfloor b/8\rfloor$. At physical radius this costs less than any fixed inverse power eventually. This accounts for the use of $V_j$ in (41). For the shorter interval use S (11) for $W_X$, without exchanging it for the original axial $V_X$ outside the comparison range.

A normalization detail for S §3 is worth making explicit. On factoring out $e^\tau$ the Haar scalar integral is $(2/\pi)\int_0^2 e^{-\tau x}\sqrt{x(2-x)}\,dx$. Its upper bound is $\sqrt{2/\pi}\,\tau^{-3/2}$. For $\tau\ge1$ the integral with the additional factor $1-u^2$ is at least $(2/\pi)e^{-1}(2\tau)^{-5/2}$ on the stated interval. Their ratio still gives the rotation constant $10^{-5}/\beta$ with room to spare.


## 3. A finite signed Ward recursion

### 3.1 Inputs and a polynomial estimate in the common frame

The inputs are the distinct-face estimate P (5), the straight-line case of P (6), and the paired insertion O (5), using [root 1862 as identified in O §3](https://chatgpt.com/library?file_id=libfile_fde3_f-1fe6e5ad5620819182a8168656d0fd19_78ed59bab5b08191b94c49438ccfef53&account_id=personal). They all refer to the **ordinary** torus law. For the last input take $j_0=\lfloor\log_2 N\rfloor$, $k_0,b_0$ least nonnegative with $2^{k_0}\ge768\beta$, $2^{b_0}\ge8(j_0+1)$ and assume $2^{k_0+b_0}\le N$. This holds eventually on the schedule. In particular for a plane with a chosen normal, deterministic weights bounded by $C s^{-4}$ in a chart of diameter $Cs$, the vector
$$
 Y(w)=\tfrac12\sum_{n,y}
  [w(n,y) F^-_{n,y}+w(n+1,y)F^+_{n,y}]
$$
has norm in $L^{ap}$ at most $C_a t s^{-2}$ for every fixed $a\ge1$. Here $F^-$ uses the normal-first tree from the local anchor, $F^+$ its aligned upper spatial path with the same normal prefix, as in O §3. A common rotation at the anchor is allowed after taking the vector norm. The paired readout equals $-4$ times the corresponding coordinate of $Y(w)$ because each pure generator insertion in the full trace gives $-2$ times the imaginary coordinate. The extra factor in the Laplace estimate is at most $e$ by the price bound of 1862 with $N^3\le2^{3(j_0+1)}$. The weight square sum is $O(s^{-4})$, so optimizing the two Laplace signs and integrating the Gaussian tail gives the quoted norm. The original paths for this input are triangular depth-ordered trees on each spatial slice, with inverse last steps implemented by right multiplication. This is where the Haar-preservation hypothesis of the simultaneous current estimate is used. No such moment estimate is invoked in a conditioned or pinned law.

Take $t$ small, $2\le L\le t^{-1/2}$ integral. The common frame follows any fixed coordinate order from 0. Within the sup box of radius $L$ let $V_e$ denote a framed positive link, and let $F_f,h_f$ denote the framed imaginary face and its scalar part. In every fixed multiple of the $p$-norm we have
$$
 \|F_f\|_{ap}+\|U_f-1\|_{ap}\le C_a t,\qquad
 \|V_e-1\|_{ap}\le C_a\sqrt L\,t .                                  \tag{45}
$$
For the first claim expand P (5) to integer order $\lceil ap/2\rceil$. For the second, stripping the later coordinates in reverse order writes each link as a product of at most three signed straight strips, $O(L)$ framed faces in all, by the unit-square recurrence of P (9). Coordinates never go beyond the box of the two endpoints. Each linear imaginary sum on a strip of length $h$ costs $C_a\sqrt h\,t$ by the lower-slice transported current, with the other face direction as normal and straight transport along the strip, up to a common rotation. Its normalized squared length budget is $O(h^3)$. The hypothesis $16\lceil ap/2\rceil C L^3\le\beta$ holds for all the finitely many orders used below since $t^2L^3\le\sqrt t$. The sum of real deviations and the quadratic product remainder cost $C_a h^2t^2$ by double telescoping with unit suffixes. This fits (45). Constants throughout this section may depend on fixed integer degrees and moment multipliers. They are independent of $p,\beta,L$ and the placement.

We detail the truncations because a low-order absolute frame error here would lose the gain. In a product of $m$ unit quaternions write each as $1+B_i$. Stop expansion upon the eighth marked position, leaving the suffix unitary in each such remainder. The degree-$j$ marked sum for $j<8$ has at most $m^j$ terms and the remainder has norm at most $C_a (m b)^8$ when the deviations have norms $C_a b$ in the needed higher moments. This follows by ordered telescoping and Hölder on at most eight factors. It also applies to inverses and conjugation matrices, or one may use two quaternion words.

For one framed link or inverse, expand its strips this way with $b=t$. A signed face deviation has imaginary part $\pm F$ and scalar part $h-1$. Through degree seven the latter has the Taylor polynomial of $\sqrt{1-|F|^2}-1$ with error $O_a(t^8)$ in $L^{ap}$. On $h\ge0$ the Taylor remainder divided by $|F|^8$ is bounded by continuity including the two endpoints. On $h<0$ the bounded error is at most a constant times $|U_f-1|^8$. Thus a link deviation has an expansion into monomials of positive degree $j<8$ in common-frame $F$ with absolute coefficient sum at most $C L^j$ per degree, error $C_a(Lt)^8$. To check this, in each term of $h'<8$ marked faces expand just these faces, bounding a term of total degree $\ge8$ by $C_at^8$ and summing at most $C L^{h'}$ terms. All errors here and below may be bounded at any fixed multiple of $p$ first.

For a word of length $O(s)$ in framed links, $1\le s\le L$, apply the same stopped expansion to the **links first**, using (45). Its discarded norm is at most $C_a(s\sqrt L\,t)^8\le C_a L^{-4}$. Expand the at most seven marked deviations by the preceding paragraph. For a product of $h'$ marks one substituted remainder costs at most
$C_a s^{h'}(Lt)^8(Lt)^{h'-1}\le C_a L^{-7}$,
using $sLt\le1$. Hence the difference of the word from the identity is a sum of positive-degree monomials, of degrees at most 49, with **normalized** coefficient sum (coefficient modulus times $t^{\rm degree}$) bounded by $C sLt$, plus error $C_a L^{-4}$. The normalized sum follows from $\sum_{h'=1}^7 C(sLt)^{h'}\le C' sLt$. For an adjoint insertion use the two sides in the same expansion, retaining the central fixed axis or the central sharp face. With a central $F$ the error and normalized sum gain a factor $t$. This argument does not use an eighth-order error of size $(sLt)^8$ for the long word.

### 3.2 Projection norms and the terminal product

Take $\mathcal D=\Pi_r$ or the projection onto any subrecord of the exterior followed by mean subtraction. For $k\ge1$ put
$$
 R_k=\sup \rho^4 t^{-k}
       \left\|\mathcal D\prod_{\nu=1}^k F_{f_\nu}^{a_\nu}\right\|_p ,
 \qquad
 \rho=1+L-\max_{\nu,\,x\text{ vertex of }f_\nu}|x|_\infty .          \tag{46}
$$
All face vertices are in the box, repetitions are allowed, and colors refer to the same axial frame. Set $R_0=0$. A gauge change at the root leaves the exterior unchanged and rotates every framed vector at the root. Haar invariance therefore gives $R_1=0$. Always $R_k\le C_k L^4$ by (45) and contraction. A constant relabeling of the color basis costs at most a fixed factor. For noninvariant products this argument uses a free root.

Let $P_s,H_s$ denote the compactly supported kernels of P (11), with $s$ dyadic. Their supports lie within $Cs$ and
$$
 \|\nabla^j P_s\|_\infty\le C_j s^{-4-j}\quad(0\le j\le 5),\qquad
 \|\nabla^j H_s\|_\infty\le C_j s^{-2-j}\quad(0\le j\le2).
$$
For the higher differences of $P_s$ use the same Fourier bound $(1+s|\xi|)^{-12}$, integrable after scaling with $j<8$. For $H_s$ the quotient at zero is removable by the Fejér polynomial identity. These imply the corresponding absolute sums by support. In this subsection a smoothed slot at $x$ has weights $P_s(y-x)$ or $s$ times a first difference thereof. We use $Cs+C'$ less than half the margin $\rho$. This accommodates all unit incidences, shifted paths and subsequent polynomial expansions. In particular every new monomial costs at most $16\rho^{-4}R_j t^j$ in projected norm. Small bounded margins are treated by (45).

Here is the terminal comparison for a slot with weights $w$ in the common frame. Choose a normal-first chart **anchored at $x$**, preceded by the original common stem to $x$. Let $\tau$ translate the weights by one in that normal coordinate, $T=(I-\tau)/2$, $w^\sharp=\sum_{\nu=0}^3 T^\nu w$. Then $(I+\tau)w^\sharp/2=w-T^4w$. The last error has absolute sum $\le C s^{-4}$, also on the differentiated slot by the fifth difference bound. Replace the common smoothed vector by the rotated $Y(w^\sharp)$. Besides that weight error, the difference consists of changes between the common vector and vectors transported along either of the two local paths. In common coordinates each such path is a product of $O(s)$ framed links from the anchor, because the common stem cancels. This includes the two time links used to align the upper path. The difference of rotations has exactly the positive-degree expansion of §3.1.

For $k$ slots compare the product to the product of paired vectors. The latter has norm at most $C_k t^k s^{-2k}$ by Hölder. To bound the difference expand each paired vector **back in common coordinates**. The all-unchanged term cancels. The terms involving a weight or truncation error cost $C_k t^k(s^{-4}+L^{-4})$ by (45) and the normalized coefficient sums. Every other term has at least one extra degree and normalized sum at most $C_k t^k sLt$. Thus in the norm of (46) the terminal costs at most
$$
 C_k \rho^4(s^{-2k}+s^{-4}+L^{-4})
       + C_k sLt\max_{k<j\le 50 k} R_j .                            \tag{47a}
$$
For $k\ge3$ we need a refinement of the $s^{-4}$ term. A slot carrying $T^4 w$ is a common-frame average with absolute weight sum $O(s^{-4})$. Its product with other ordinary sharp or averaged slots can therefore be projected directly at cost $C_k s^{-4} R_k$ in (46), by expanding the other common averages. If there are additional polynomial frame changes the term is already in the last maximum. Terms containing a truncation error still cost $C_k\rho^4 L^{-4}$. Equivalently use $w^\sharp=\sum_{\nu=0}^{5}T^\nu w$ for the undifferentiated slots when $k\ge3$, bounding the weight error by $C s^{-6}$ via the sixth difference, valid since $6<8$. We use this latter choice for those products. Then (47a) has $s^{-6}$ instead of $s^{-4}$, and the fixed support margin is chosen accordingly.


In (47a) one can replace $50k$ by $k+49$. Apply the eight-mark expansion to the concatenated list of path factors in the tensor product, with the $k$ fixed face slots left in place. There are $O_k(s)$ positions. Unexpanded products in each tensor factor have norm at most the product of the sharp face lengths. Hölder supplies the factor $C_k t^k$ even in the remainder, and at most seven deviations are expanded into at most seven faces each. This is the version used below.

### 3.3 Smoothing steps and all contacts

Telescope from $P_1=I$ to $P_s$ in each slot successively. Keep the **same** frame for all changed and unchanged faces. The other slots are sharp or deterministic averages with uniformly bounded absolute weight sum, so they can be expanded into individual faces here. By $P_h-P_{2h}=\Delta H_h$, $h<s$ dyadic, a change costs a sum of components of $dF$, $d^*F-J$ and $J$, with total absolute kernel weight $\le Ch$ and individual weight $\le Ch^{-3}$ at that scale. This is summation by parts inside the lifted chart. The radius of support of these coefficients is $Ch$ about the original base. Over all scales the total absolute sum is $Cs$ and the supremum of the sum of absolute coefficients at a given incidence is bounded by $C$.

For each of the first two defects we have an expansion into terms of degrees $j=2,\ldots,8$ with coefficient sums $\le C L^{j-1}$ and remainder in $L^{ap}$ of size $C_a t(Lt)^8$. Here are details of the cancellation and degree count.

* A face contribution to $d^*F-J$ is its vector minus the same vector conjugated by a bounded-length framed path along the face, with its incidence sign. For a negative occurrence the inserted generator is after the inverse link. Removing the zeroth path term gives at least one additional factor besides the original vector.
* In the Bianchi identity compare the path in directions $i,j,k$ with the reverse ordering by the two sequences of three adjacent swaps. Each swap contributes the rotated face for the swapped pair, conjugated by the prefix of length at most two. The two products are identical, since intermediate path words cancel. The linear imaginary part at identity prefixes is the oriented cube boundary up to an overall sign. Thus what remains for $dF$ consists of differences of transports of one face and products with additional face deviations. Taking the imaginary part, each contributing product has at least one imaginary face, since conjugation preserves scalars. Factoring it out leaves at least one additional deviation.
* All short prefix and incidence paths contain $O(L)$ strip faces altogether. Apply the stopped expansion directly to these face factors, retaining the explicit imaginary face. Each additional degree has coefficient sum bounded by $C L$ per power as in §3.1. Dropped terms carry at least eight additional factors in the moment estimate. This also proves the same bounds with $C h$ replacing $C L$ when the supports lie within $C h$ of the common root.

Including the other $k-1$ factors and the kernel sum, the nonconstant defects therefore cost
$C_k sLt\max_{k<j\le k+7}R_j+C_k$
in (46), since $\rho^4s(Lt)^8\le C$.

For $J$ use the moving Haar-preserving derivative of S (2) with axis the chosen color at the root. Its coefficient is $1/(2\beta)\le t^2/2$. The vector field is left invariant in the varied link with generator frozen there, or right invariant if the path ends by the inverse step. It has zero divergence. The exterior record does not vary. Differentiate **every** other slot.

1. A frame derivative is zero or a commutator with the same signed axis. Its degree in that slot stays one. Counting even the whole coefficient sum, these terms cost $C_k st R_{k-1}$.
2. A face incidence has leading term the signed color delta. After summing over the at most four edges for this companion and over the scales this costs $C_k R_{k-2}$. The total coefficient here is bounded independently of $s$. The other slots are not evaluated at identity.
3. For the error at the incidence, the exact insertion has a generator flanked by bounded-length framed paths. Their constant terms give the preceding delta. Expand the other terms into $1\le j\le7$ extra degrees with coefficient sums $C L^j$ and error $C_a(Lt)^8$. This costs $C_k Lt\max_{k-1\le j\le k+5}R_j+C_k$. The estimates use the same four incidences. If a slot depends on the link both through its word and its stem, both derivatives have been counted.

These computations apply before taking any norm of the averaged nonlinear terms. In particular a contraction down to degree zero gives zero, including for repeated faces.

### 3.4 Closing the recursion uniformly

For $k\ge3$ use the largest dyadic $s\le c'\rho^{3/4}$ with $c'$ a small fixed number for support. For bounded margins where this is impossible use (45). Then $\rho^4s^{-2k}$ and $\rho^4s^{-6}$ are bounded, while $sLt\le C L^{-1/4}$. For $k=2$ take the largest dyadic $s\le c\rho$, with $0<c\le c'$. Again pay margins below $C/c$ by (45). In this case $sLt\le 2c$ for $L\ge2$, and $Lt$ is at most $C c$ whenever the smoothing case occurs. The $R_0,R_1$ terms vanish. We have proved, with $\eta=L^{-1/4}$,
$$
 \begin{aligned}
 R_2 &\le B(c)+C_* c\,\max_{2\le j\le51}R_j,\\
 R_k &\le C_k\left(1+R_{k-2}
                  +\eta\max_{1\le j\le k+49}R_j\right)\quad(k\ge3).
 \end{aligned}                                                       \tag{47}
$$
$C_*$ and every $C_k$ are independent of the adjustable $c$. In particular the constants in the upper recursions have **not** used a common $c^{-1}$ at each degree.

Let $S_i=\max_{2\le k\le51+49i}R_k$ for $0\le i\le16$. At each $i<16$ descend the unweighted $k-2$ term until reaching $R_1$ or $R_2$. There is a fixed $A\ge1$ independent of $c$ for which
$$
 S_i\le A(1+R_2+\eta S_{i+1}),\qquad
 \eta^{16} S_{16}\le C_{\rm tail}.                                  \tag{48}
$$
Only degrees through 835 are needed. The last inequality is the trivial moment bound, since $\eta^{16}=L^{-4}$. Finite substitution, or induction using $\eta\le1$, gives
$S_0\le(2A)^{16}(1+R_2+C_{\rm tail})$.
Choose $c$ small enough that $C_* c(2A)^{16}\le1/2$. Then
$R_2\le2 B(c)+1+C_{\rm tail}$ and $S_0$ is bounded. For any other fixed upper degree the same argument for the second line alone, descending to the now bounded $R_2$, gives a constant depending on that degree. All moment multipliers and scale thresholds are fixed before $p$. When $t$ exceeds the resulting small threshold, the bounded raw fields give (40) by increasing its numerical constant. The finite descent and absorption in (48) are the subjects of the first two theorems in the Lean supplement.

### 3.5 The magnetic difference

For $X_j$ choose the common time-first frame with root at the site. Use a final scale $s$ comparable to $L$ with a sufficiently small fixed ratio so that all slots have margin $\ge L/2$. Smooth the **differenced magnetic slot first**. At dyadic scale $h<s$ the differenced change kernels have absolute sum $C$ and supremum $C h^{-4}$ by the second difference estimate. Their support and the common strips are now within $C h$ of the root. In the defect bound of §3.3 use $Ch$ for the strip length, not $CL$. After dividing by $t^2$ the cost at $h$ is
$$
 C L^{-4} t h + C(ht)^8 .
$$
The first term uses the bounded $R_3,\ldots,R_9$. Summing this expression gives $C L^{-5}$ since $tL^2\le1$. Using the largest strip length at every scale would introduce a spurious logarithm.

For the contact on $F_{01}(0)$, each root one-step path is in the tree. The diagonal sum of the three derivatives on a directly incident link is exactly $3 b_{fe}h_{01}(0)$, with $b_{fe}$ signed incidence, and a commutator has zero diagonal sum. The total over the dyadic coefficients is bounded. The projection of $h_{01}$ has norm at most $C t^2 L^{-4}$, by its scalar expansion through degree seven, (46)–(48) and the $C t^8$ error. Thus this contact costs at most $C L^{-6}$ after division by $t^2$. This order of smoothing has the electric half-trace contact. It is a new calculation on the exact $X_j$, not a change of the magnetic half-traces in S (5).

Now smooth $F_{01}$ with the differenced final magnetic kernel as companion. That companion has absolute coefficient sum $C/s$. The two-slot bounds in §3.3 apply with this additional factor, including all direct incidences and frame terms. The terminal product in (47a) uses $s$ times the difference and is then divided by $s$. The resulting cost after division by $t^2$ is $C L^{-5}$. With the factor eight restored this proves
$$
 \|\Pi_r X_{12}\|_p+\|\Pi_r X_{23}\|_p\le C t^2 L^{-5},\qquad
 \|\Pi_r C_0\|_p\le C t^2 L^{-4}.                                   \tag{49}
$$
For the cell use the scalar expansion at the 24 bounded offsets with margin comparable to $L$. All small bounded $L$ are covered by the one-face estimate and Hölder. The proof needs the chart and its incidence collar free. In particular take
$$
 L=\left\lfloor\min\big(t^{-1/2},(r-4)/2\big)\right\rfloor            \tag{50}
$$
when this is at least two. At larger radii the same $L$ is available, so averaging proves (40). The bound at power $r^{-4}$ for the heads follows through $r\le(\beta/p)^{9/16}$ up to numerical constants, and the power $r^{-5}$ through $r\le(\beta/p)^{9/20}$, for the unscaled price with $p\ge1$. These windows do not reach fixed positive physical distance. On the physical interval (43) and S (8), (36) give (41). For (38) at any fixed $p\ge2$ the $p$th root of the left side for the heads is at most $C(p/\beta)^{9/4}+O(r^{-20})$ by S (37). All estimates up to here concern the true ordinary law.


## 4. Which cancellation the inverse-density form requires

There is a lower bound on the **error** of moving the square inside the hidden posterior, even after keeping the degree-one vector, centering the incoming law and integrating the fresh link. We give it for the original sharp $X_j$ so it cannot be attributed to a noisy choice of the nonlinear representative.

Consider a tangential chord in the flat interior of the positive time facet. Take the parallel link one step farther out as $v$. It is hidden at every shell prefix. Only the outward normal staple uses it, so with all other hidden links fixed $A=A_0+\beta O v$ for an orthogonal matrix $O$. In the full law given **all** other links, including the fresh row, $v$ has a six-staple density with parameter of norm at most $6\beta$. One must keep that last conditioning or average it out afterwards. In particular no six-staple law for $v$ is assumed after the row has already been marginalized.

Let $\Phi(A)=\int u p_A(u)\,du$. For pole magnitude $b$ write its axial mean as $m(b)$. Uniformly $m(b)\ge c b/(1+b)$. Indeed the derivative at zero is $1/2$, the derivative is twice the positive scalar variance at finite $b$, and the function increases. Each transverse second moment is $m(b)/(2b)$ by integrating the derivative of $(1-x^2)^{3/2}e^{2bx}$, with the continuous value at zero. The axial second moment is at least $1/4$ by weighting the scalar absolute value by the increasing $\cosh(2bx)$. For any fixed vector $h$, project onto a two-plane perpendicular to $A_0$ and $h$. Since $\beta m(|A|)/|A|\ge c$ for $\beta\ge2$, these inequalities imply
$$
 E_v|\Phi(A)-h|^2\ge c/\beta.                                        \tag{51}
$$
The constants are independent of the remaining staples. The inequality also holds after integrating out the fresh row by the tower property, with $h$ fixed at its incoming value.

Let $K$ freeze all except $v$ and the pair $U_1(0),U_l(0)$ with $l=2$ or 3, and allow the fresh row to remain integrated out. The pair has its own normalized ordinary law independent of the outer group conditionally on the other links, because their action faces are disjoint. Write $L_K=\operatorname{Var}(X_j\mid K)$, which uses only the neighbors of that pair. We claim
$$
 P L_K\ge c/\beta^2,\qquad P L_K^2\le C/\beta^4 .
$$
For the first inequality fix also $U_1(0)$. The present magnetic face is an isometry of $U_l(0)$ in quaternion coordinates, independent of that link elsewhere in the site. The coefficient of the resulting linear form has length $8|F_{01}|$ and is purely imaginary in the face coordinates. This remains true for F112. Except on probability $C e^{-c\beta}$ all six incident plaquettes of $U_l(0)$ are within chord distance $1/4$ of identity by P (5). Their optimizing link values then lie within $1/4$ of the actual link, so any of the other five is within $1/2$ of the present optimum. In the present face coordinates all pole directions have scalar part at least $7/8$, and so does their normalized sum. Thus the squared transverse component is at least $(7/8)^2$ of the full coefficient square. The transverse variance is at least $c/\beta$. The pole property is a property of the other links, and its failure is bounded by the displayed actual-law probability. In turn $P|F_{01}|^2\ge c/\beta$ by varying one of its links and using the transverse second moments in face coordinates. This proves the first claim after discarding the exponentially small error. The second follows from conditional Jensen and $P|X_j|^4\le C/\beta^4$.

Write $H=\mathcal H_{i-1}$, $b_i=\int |u-\bar u_i|^2p_i(u)\,du$ and $\bar u_i=\int u p_i$. At this prefix define the signed hidden numerator
$$
 f_z(u)=(X_j(z)-P[X_j\mid H])(p_A(u)-p_i(u)).
$$
Its hidden mean is $n_i$. Let $K_m$ be Haar projection through degree $m\ge1$, or identity. The cost lost by moving the square inside is exactly
$$
 P\int\frac{\operatorname{Var}_{\mu}(K_m f_z(u))}{p_i(u)}\,du
 \ \ge\ \frac c\beta\,P[L_K/b_i]\ \ge\ c'/\beta^2 .                  \tag{52}
$$
Indeed condition inside on $K$ and $v$ to retain the variance of the central pair. The mass of $K_m(p_A-p_i)$ is zero and its first vector moment is $\Phi(A)-\bar u_i$. Cauchy–Schwarz against $u-\bar u_i$ lower bounds the inverse-density cost by $|\Phi(A)-\bar u_i|^2/b_i$. Use (51), then $P b_i\le P|u_i-1|^2\le C/\beta$ from P (5), and $P\sqrt{L_K}\ge c/\beta$ by the two moments above (or the second moment inequality on $L_K$). Finally $(P\sqrt{L_K})^2\le P[L_K/b_i]\,P b_i$. This proves (52). The lower bound already holds in conditional form $c/\beta^2$ on a set of histories of fixed positive mass per such row, by applying the second moment inequality to $E[L_K\mid H]$ and Markov to $b_i$.

There are $\gtrsim r^3$ such late tangential rows in the S ordering. Thus the actual hidden variance discarded by this Jensen step is at least $c r^3/\beta^2$, while (41) bounds the signed price from above. This is a failure of an estimate of the inverse-density integrals themselves. It does not lower bound their signed square after averaging.


There is also a version for **the precise nonlinear $V_j$**. At physical $r$, use the auxiliary radius $\rho_*=\lceil\beta\rceil$ in S (19)–(21), $v=2$, with no exterior restriction. The bounded $H_*$ in S (21) obeys $P[H_*V_j(\rho_*)]\ge c/\beta^2$ and $E[H_*\mid\mathcal E_{\lfloor r/2\rfloor}]=0$. The latter follows by centering the filtered scores on their selected stars. It uses the time-first axial tree of S §4. For the first nonlinear term in S (5) the pairing is **identical** at $r$ and $\rho_*$. Indeed $N=F-B-\langle L,J\rangle$ there. Both $B$ sums, the sharp words and the contact avoid the selected nontree links. Only currents on faces meeting a selected link contribute after conditional centering. Every coefficient $L$ at their edges is the same Green difference for the two radii since both cutoffs are one there with their unit neighbors. The second nonlinear term pairs to zero at $\rho_*$ by the same support check of S §5.1. At $r$ its pairing is $O((1+\beta)(1+r)e^{-cr/\beta})$ by the private outer path of S (8), since $H_*$ is supported within $O(\rho_*)$ of the center. Thus $P[H_* V_j(r)]\ge c'/\beta^2$ eventually.

Now freeze the complement of the ball through $\lfloor r/2\rfloor$ and the local outward neighbor $v$ of (51), again integrating out the fresh link. The source $V_j(r)$ is supported in this ball, and its variance $L_K$ under that filling is independent of the two remote links given the remaining data. From the pairing, $P\sqrt{L_K}\ge c'/\beta^2$ by conditional Cauchy–Schwarz and $|H_*|\le1$. The proof of (52) gives a discarded inverse-density price $\ge c/\beta^4$ per indicated row, hence $\ge c r^3/\beta^4$ in aggregate, for the combined nonlinear insertion itself. This uses the inner witness solely to measure the hidden variance in the Jensen step, with no lower bound inferred on the signed expectation.


## 5. A small predictive density inside the good shell

First use the S order with the last interior step on the top face chosen at transverse center. More generally we can postpone a positive fraction of the top lateral links without losing a single unit-square closure. In coordinates $0,1,2,3$, the top is $x_0=s$, $s=r+1$. Postpone links in direction 2 with $|x_j|\le s/2$ for $j=1,2,3$ and these three coordinates multiples of four. Propagate all direction-3 links in the top by the original squares from low coordinate 1. At each transverse slice in the increasing 1 direction, propagate all nonpostponed direction-2 links for which the previous one was present. For a missing predecessor use the parallel edge shifted by $+\hat3$ in this same slice and the two known direction-3 edges. That shifted edge has no skipped predecessor. This works until the penultimate slice. The remaining steps to the high side use only the completed grids near the high side. Finally complete the postponed links by their transverse squares, before the extra inward edges. Each of these links has all four tangential staples known and the two normal staples unread. The count is at least $c r^3$. The order leaves the tree and early rungs unchanged. Whenever a statement needs the original order alone, the last interior step adjacent to the high side has the same four known tangential staples, with an interior choice of transverse coordinates. The proof of (41) applies to either order.

Take one of these rows and use the closing face coordinate $u$, so the known staple for that face is the unit scalar. With probability at least $1-C e^{-c\beta}$ over actual prefixes, each known unit pole is within $1/8$ of identity. Indeed the event that the four actual faces are within $1/16$ of identity suffices by the triangle inequality after the common isometry. The pole condition depends only on the prefix. P (5) bounds its failure. Throughout these prefixes, for every completion, $A\cdot 1\ge [4(1-1/128)-2]\beta$. Since $|A|\le6\beta$, on the cap $|u+1|\le1/32$ the exponent $2A\cdot u$ is at most $-2(4(1-1/128)-2-6/32)\beta$ and on the opposite cap it is at least its positive counterpart. If $a_*>0$ is the common Haar cap mass, (42) gives, everywhere on the negative cap,
$$
 e^{-24\beta}\le p_i(u)\le a_*^{-1}e^{-(57/8)\beta}\le e^{-6\beta}      \tag{53}
$$
eventually. The exponent before rounding is $4(4(1-1/128)-2-6/32)=57/8$. This proof compares the two integrals with the true unknown staple vectors and is valid even if those vectors are maximally unfavorable.

Use exactly $G_r$ of S §8.1, with adjacency at base distance at most two, $D_f=2-2h_f$, and the connected-set condition $\sum D_f\le48 j\log\beta/\beta$ for $j\ge\lceil\log r\rceil$. Its ordinary complement is bounded by
$$
 C r^3\sum_{j\ge\lceil\log r\rceil}
      \big[(6\cdot5^4)^2 e^{(8+6\log50)/6}/\beta\big]^j .
$$
Thus for each fixed $M$ it costs at most $r^{-M}$ eventually, uniformly after the onset, by the doubled-tree walk and P (5). By Markov the histories with conditional failure greater than $a_* e^{-24\beta}/2$ have mass $\le2a_*^{-1} e^{24\beta}r^{-M}$. On the remaining typical prefixes, the actual chance of $G_r$ and the negative cap together is at least $a_* e^{-24\beta}/2$. In particular this event, with the pole condition included, has unconditional probability at least $a_*e^{-24\beta}/4$. All criteria can be made gauge invariant since they are distances after the closing square transformation or probabilities of invariant events. On the physical schedule
$$
 e^{-24\beta}=r^{-44/\pi^2+o(1)},\qquad e^{6\beta}=r^{11/\pi^2+o(1)}.
$$
The first exponent in magnitude is about $4.46$, less than 8 and 10. These are genuine larger-mass readings for both tests. Even $P[1_{G_r}/p_i(u_i)^2]$ is at least a constant times $e^{6\beta}$ eventually. For this last claim restrict to the cap on the pole event. Without the cut the integral is $\int_{\rm cap}1/p_i$ on that prefix. Removing $G_r^c$ costs at most $e^{48\beta}r^{-M}$ for arbitrary fixed $M$ eventually.

This refutes uniform boundedness, or any fixed polylogarithmic bound on the inverse weight over $G_r$. It also gives a lower bound for the worst weight after any deletion of mass $o(e^{-24\beta})$. In contrast $P[1/p_i(u_i)\mid H]=1$ exactly. The actual signed numerator is $p_i d_i$, so no lower bound on $d_i$ follows from (53). The explicit pole example does not prove a large Poincaré constant.


## 6. A direct bound on the signed unread-staple term

Write $B=1+m_*+\beta\log(2+\beta)$. On the physical interval let $U=X_j,V_j$ or $W_{X_j}$ with the support choice of S (10). Then
$$
 \boxed{\displaystyle
 \sum_i P\int p_i(u)
   |P_u^\perp\operatorname{Cov}_{\mu_u}(U,A_{\rm rest})|^2\,du
 \le C B^2\{\mathcal B(U)+r^{-70}\}
 \le C_\delta\,\beta^{-5/2}\log^2(2+\beta).}                         \tag{54}
$$
Here the $C$ in the first inequality is numerical. The last follows from (40), S (8), (11) and (43). The argument uses no sup bound on $1/p_i$ over a good event. In particular the square is **after** the signed posterior integration. This upper bound measures the actual posterior covariance of the short-support insertion and the unread staples asked about in S (33).

### 6.1 Weighted derivative estimate

Here is a proof of the needed weighted polynomial inequality. For a positive smooth weight $w$ on $S^3$ with $|\nabla\log w|\le b$, $b\ge2$, and a spherical polynomial $f$ of degree $m$,
$$
 \int w|\nabla f|^2\le C(m+b\log(2+b))^2\int w|f|^2.                 \tag{55}
$$
Use the three unit left quaternion generators, each a unit-speed circle action preserving Haar. Along a circle $f$ has trigonometric degree at most $m$. We provide the localization argument to avoid paying a global density ratio.

For $-\pi\le x\le\pi$ put $F_n(x)=|n^{-1}\sum_{k=0}^{n-1} e^{ikx}|^2$, and
$$
 H(x)=\prod_{n=2,4,\ldots,2^J}F_n(x)^{\lceil10 b/n\rceil},
 \qquad 8\pi b\le 2^J<16\pi b .
$$
The degree $d$ is at most $C b\log(2+b)$. All factors lie in $[0,1]$. If $|x|\ge1/b$ the first dyadic $n\ge2\pi/|x|$ satisfies $n\le4\pi/|x|$ and $F_n(x)\le1/4$ since $|\sin(x/2)|\ge |x|/\pi$. Thus $H(x)\le e^{-b|x|}$. For $|x|\le c/b$, $H(x)\ge1/2$ for a numerical $c>0$. Indeed $1-F_n\le n^2 x^2/2$ by expanding its square, and $\sum\lceil10 b/n\rceil n^2\le C b^2$. It follows that $\int H^2\le C/b$, $\sup e^{b|x|} H^2\le C$, and
$$
 \int e^{b|x|}|(H^2)'|^2\le C\int |H'|^2\le C d^2/b
$$
by the ordinary Fourier series derivative inequality on the circle.

Fix a starting point $z$. Apply that inequality to $H(x)^2 f(e^{ax}z)$ with degree $2d+m$ for a unit generator $a$. Use $|v|^2\le2|v+w'|^2+2|w'|^2$ to separate the derivative of the window. Integrate in $z$ with weight $w(z)$ and change variables to $y=e^{ax}z$. The ratio $w(z)/w(y)$ lies between $e^{-b|x|}$ and $e^{b|x|}$. Thus the derivative's left weight is at least $c'/b$ times $w(y)$ by the small interval above, and the two right weights are bounded by $C(2d+m)^2/b$ and $C d^2/b$ times $w(y)$. Summing the three directions proves (55).

### 6.2 Application to (44)

For every prefix, $|\nabla\log p_i|\le12\beta$. The polynomial comparison can be differentiated with its original normalizer held. Put $x=2|A|+2A\cdot u\le24\beta$ and replace $e^x$ in $n_i$ by the polynomial through $m_*$, retaining the coefficient $e^{-2|A|}/Z(A)$ and $U-\mu U$. Denote the result by $v$. With $B_U=\|U\|_\infty$,
$$
 |n_i-v|\le 2B_U p_i r^{-60},\qquad
 |\nabla(n_i-v)|\le 24\beta B_U p_i r^{-60}.
$$
For the derivative use the Poisson tail starting at $m_*$ instead of $m_*+1$, bounded by $e^{(e-1)x-m_*}$. This uses absence of explicit row dependence here. Apply (55) to $v$ with $w=1/p_i$, and use the quotient rule on $v/p_i$. With $\|f\|_{p_i,2}^2=\int p_i|f|^2$,
$$
 \|\nabla d_i\|_{p_i,2}\le C B(\|d_i\|_{p_i,2}+B_U r^{-60}).          \tag{56}
$$
The signed $v$ here is a comparison polynomial, whereas S (35) is the true moment projection. Their uses do not change the law of the row. Sum (56) squared using $n_c=O(r^3)$ and $B_U\le C(1+\beta)(1+r)$. By (44) this proves (54). For example, for $A/\beta$ instead of $A$ the rightmost price in (54) has a further $\beta^{-2}$.

The suggested predictive Poincaré argument goes in the **opposite direction** from (56). It is valid with its actual constant. Direct comparison to the uniform sphere gives $C_P(p_i)\le e^{24\beta}/3$ by $\sup p_i/\inf p_i\le e^{24\beta}$ (compare each $p_A$ at two points) and the first positive spherical eigenvalue 3. The latter follows by restricting homogeneous harmonic polynomials, whose spherical eigenvalues are $j(j+2)$ by the polar Laplacian, and density of polynomial restrictions. This bound on the constant alone loses a power $r^{44/\pi^2+o(1)}$. A sharper Poincaré inequality would still require more decay of the actual signed score to reach (38).

### 6.3 Pairing with the radius projections and the ladder

For any $v\le r-1$ containing the insertion, every factor in the conditional pairing in (44) other than $U$ is measured outside $v$. Indeed all six incident faces have link bases at distance at least $r$, and the prefix and current record lie at $r+1$. Conditional covariance in (44) is therefore **unchanged** by replacing $U$ by $Q_v U$, including $v=r-1$. Given the history and the current row, the difference $Q_{v_1}U-Q_{v_2}U$ contributes exactly zero for $v_1<v_2\le r-1$. No sum of gains over these inner radial steps follows. Replacement at $v=r$ need not hold for the inward staple. This identity is one reason an estimate on just the intermediate ring fluctuations does not pay the derivative.

There is also an exact way to insert the [root 2901 ladder bound](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksOfTheOutsideNearTheCentre4D.lean) used in the earlier direct annulus calculation. For $v_0=\lfloor r/2\rfloor$ use $\mathcal A_{v_0}X_j$ in this pairing, since $2v_0-1\le r-1$. Independently $\Pi_r X_j=Q_r\mathcal A_{v_0}X_j$. If its ladder has the required cube identification, ladder laws, continuous cutoffs $\chi\le\chi'$, majorants $\sigma\ge1-\chi$, continuous $P_i$ bounded by $CP_i$ with $P_0=0$, and the stated $\mathrm{CentreCov}$ for **every** nonnegative continuous invariant exterior test at every active step, define
$$
 b_j^{\rm lad}=(\mathrm{ladMean}_j(\mathrm{cleanWeight}_j^2))^{1/2}
$$
with exactly that theorem's field, radius, levels and normalizers. The index here is a ladder step. Its order-two estimate gives $\|\Pi_r X\|_2^2\le\sum_j(b_j^{\rm lad})^2/\theta_j$ for positive $\theta$ of sum one. The infimum is $(\sum b_j^{\rm lad})^2$ by Cauchy–Schwarz, approaching zero weights by positive ones. Thus the price in (43) is bounded by this number and (54) by $C B^2$ times this number plus its truncation allowance. The ring criterion uses $(e^{c+b}-1+q)/(1-q)$ for its four-point constant, block variation and failed retention probability, respectively. A bound only on this ratio does not bound the weighted sum. Estimates on the uncut one-field mean do not establish the required cut covariance. I have not obtained $\sum b_j^{\rm lad}=O(r^{-4})$ or $O(r^{-5})$ for the actual two fields.


## 7. A replacement for a uniform Poincaré hypothesis

There is a way to get a two-sided test without the factor $e^{24\beta}$. It uses an auxiliary observation of **the one next plaquette only**. Every incoming history still has the original law. No prediction in the next row is taken against a noisy prefix. This distinguishes the construction both from a change to a bare Wilson marginal and from a chain of persistent noisy readings.

Fix $i,H$ for now and take $Y=u_i$ in real quaternion coordinates. Given $Y$ observe
$$
 Z_\lambda=\lambda Y+\sqrt{\lambda}\,G,\qquad
 G\sim N(0,I_4),\quad \lambda>0 .
$$
For a measured $z$ the posterior of $Y$ is proportional to $e^{z\cdot u}p_i(u)\,du$ with denominator $L(z)=\int e^{z\cdot u}p_i(u)\,du$. The full latent posterior relative to (42) is $e^{z\cdot u}/L(z)$. In particular its integrated hidden marginal contains $Z(A+z/2)$ with the corresponding normalizer. The outer density of $z$ is
$$
 w_\lambda(z)=(2\pi\lambda)^{-2}
     e^{-|z|^2/(2\lambda)-\lambda/2} L(z).
$$
Define the **four** conditional signed moments
$$
 c_i(z)=\operatorname{Cov}(U,Y\mid H,Z_\lambda=z)
    =\nabla_z\left(\frac{\int e^{z\cdot u} n_i(u)\,du}{L(z)}\right).     \tag{57}
$$
This is a covariance under the full posterior, including the subtraction at that $z$. Even if $U$ reads the plaquette, it is fixed under variation of the artificial record at fixed configuration. Equation (57) does not remove its derivative from (44).

Put $F(z)=(\int e^{z\cdot u}n_i(u)\,du)/L(z)$ and $g_\lambda=(2\pi\lambda)^{-2}e^{-|z|^2/(2\lambda)}$. Then $\Delta L=L$, $\Delta(LF)=LF$ because $|u|=1$. Consequently
$(\Delta-1)(LF^2)=2 L|\nabla F|^2$ by the product rule. Differentiate $\int g_\lambda e^{-\lambda/2}LF^2$ and integrate by parts twice in $z$. The derivative is $\int w_\lambda |c_i|^2$. Indeed $\partial_\lambda g_\lambda=\Delta g_\lambda/2$, and the Gaussian beats the exponential growth of $L$ times the bounded posterior moments and their derivatives on any compact positive time interval. The initial expectation tends to zero by continuity at 0, $F(0)=0$ and boundedness. At time $T$ the exact deficit is the squared prediction error for $d_i(Y)$ given $Z_T$, by orthogonality. Thus
$$
 A_i:=\int p_i d_i^2
  =\int_0^T\int w_\lambda(z)|c_i(z)|^2\,dz\,d\lambda
       + E\operatorname{Var}(d_i(Y)\mid H,Z_T),                         \tag{58}
$$
where the last expectation is at this fixed history.

### A uniform finite cutoff

For a smooth function $f$ on the sphere use the estimator $f(\widehat Y)$ with $\widehat Y=Z_T/|Z_T|$. The conditional law given $Y$ is rotationally symmetric about $Y$. Its angular distance $\theta$ has distribution independent of $Y$. Its direction in the tangent sphere at $Y$, given $\theta$, is uniform. For $G$ as above,
$\theta\le\pi |G|/\sqrt T$,
since normalization changes the original vector $Y+G/\sqrt T$ by at most $|G|/\sqrt T$ and the angle is bounded by $\pi/2$ times the chord. The zero-norm event has probability zero. Along the shortest great-circle arc $\gamma$, parametrized on $[0,1]$, Cauchy–Schwarz gives
$$
 |f(\widehat Y)-f(Y)|^2\le\theta^2\int_0^1|\nabla f(\gamma(t))|^2\,dt.
$$
For fixed $\theta,t$, the intermediate point is Haar under Haar starting position and uniform direction, by rotational invariance. Under the actual initial law the density at the starting point is at most $e^{12\beta\theta}p_i(\gamma(t))$. Therefore for $T\ge(12\pi\beta)^2$ the integrated error is bounded by
$$
 (C_G/T)\int p_i|\nabla f|^2,\qquad
 C_G=\pi^2 E[|G|^2e^{|G|}]<\infty .
$$
The optimal conditional mean costs no more. Take $f=d_i$, and let $C_B$ be the absolute constant in (56). With
$$
 T=\max\{(12\pi\beta)^2,\,8 C_G C_B^2 B^2\},\quad
 \mathcal I_T=\sum_i P\int_0^T\!\int w_\lambda |c_i|^2\,dz\,d\lambda ,
$$
(58) gives
$$
 \boxed{\displaystyle
 \mathcal I_T\le\mathcal B(U)\le
             \tfrac43\mathcal I_T+\tfrac13 n_c B_U^2 r^{-120}.}      \tag{59}
$$
Indeed each omitted variance is at most $(A_i+B_U^2r^{-120})/4$. The time endpoint is $O_\delta((\log r)^2\log^2(2+\log r))$, common to all histories. The domain of $z$ can also be bounded. For $0<\lambda\le T$ and $|z|>T+\sqrt{320T\log r}$ one has $|G|>\sqrt{320\log r}$. Exponential Markov with $E e^{|G|^2/4}=4$ and $|c_i|\le2 B_U$ bounds the omitted total by $16 n_c T B_U^2 r^{-80}$. The full posterior denominators are still evaluated on the entire domain.

Thus the low moment problem has a second exact formulation up to numerical constants and negligible errors. At $p=2$ it is sufficient and necessary to show
$$
 \mathcal I_T\le C r^{-2d},\qquad
 d=4\text{ for the requested fourth power},\quad d=5\text{ for the wired test}.
                                                                         \tag{60}
$$
This follows from (31), (36)–(38) of S, (43) and (59). The observed quantity in (57) has four components, but the additional continuous tilt parameter is essential. Taking just $c_i(0)$ is not the test. From (41)–(43) the proved upper on $\mathcal I_T$ for either head is $C\beta^{-9/2}$ at the physical endpoint.

### Charge cuts and likelihoods

The proofs above estimate the **uncut** quadratic form. A charge in $G_r$ is a shell observation. With one prefix fixed, a likelihood $L_*(u,z)$ from further evidence multiplies (42), with a new integrated denominator in that fiber. For a positive smooth likelihood add $\operatorname{Cov}_{\mu_u^*}(U,\nabla_u\log L_*)$ to (44) and use the new posterior everywhere. For the hard connected-set cut, differentiate the integrals with their domain variation if it intersects the record, including the flux of their boundaries. No smooth derivative argument here assumes such a flux is zero. Equations (57)–(58) alone hold for an arbitrary fixed prior on $Y$ including a restricted one, since only the artificial likelihood varies. The cutoff estimate in (59) uses the uncut (56).

In particular for a fixed $p$ and existing uncut prediction one may delete $G_r^c$ using the cap 32 and the probability in §5. For an exponential spanning rate in the ordinary tuple use the connected threshold $R$ in place of $\lceil\log r\rceil$, giving $O(e^{-\gamma R})$ for any fixed $\gamma$ eventually, by the same series and a union over finitely many slots and $R$ radii per slot. A source tilt is different. With $S_{\rm tot}=\sum_i\epsilon_i(32R/c_i)\sum_{x\in z_i+[0,\lfloor R/2\rfloor]^4}(X_i(x)-PX_i)$ the law is $e^{tS_{\rm tot}}P/P e^{tS_{\rm tot}}$. A retained normalization gains $P^t(G)/P(G)$, with the corresponding conditional ratio at fixed prefix. The signed interpolation of S §7 uses $(1-s)S+sD_y$ at the anchor and its own denominator. Neither (40) nor (54) has been transferred through these changes of law. No equality with alternating two-plane or rectangular histories is used.


## 8. Joint histories and the order of the tuple test

### 8.1 What follows unconditionally

At the coupling scale, (40) gives $\|W_i\|_q\le C q^{9/10}$ for $W_i=\beta^{9/10}\sqrt{|\mathcal A_R X_i|}$ and every real $q\ge1$, using monotonicity for $q<2$. Hence $P e^{c W_i^{10/9}}\le K$ for numerical $c,K>0$ by expansion and $k!\ge(k/e)^k$. At rate $\tau\beta^{5/6}$ for the square root, Young and Hölder give
$$
 \log P e^{\tau\beta^{5/6}\sum_i\sqrt{|\mathcal A_R X_i|}}
   \le\log K+C_\tau n^{10}\beta^{-2/3}.
$$
A common base to power $n$ follows for $\beta\ge n^{27/2}$ as well as the chart onsets. This does not give S (39).

For a genuine joint carrier at a **single** radius define $M_i$ as in (43) for one targeted slot with $X$ centered by its ordinary mean. Let $\Gamma$ be any product of bounded positive spectator marks on other slots and $G_i=P[\Gamma\mid\mathcal H_i]/P\Gamma$. For a smooth convex $\phi$, with $d=M_i-M_{i-1}$ and $\Delta G=G_i-G_{i-1}$, the exact price under the original histories is
$$
\begin{aligned}
 \frac{P[\Gamma\phi(M_{n_c})]}{P\Gamma}
 &=P[G_0\phi(M_0)]\\
 &+\sum_i P[G_{i-1}(\phi(M_i)-\phi(M_{i-1})-\phi'(M_{i-1})d)]\\
 &+\sum_i P[\Delta G\,(\phi(M_i)-\phi(M_{i-1}))].                     \tag{61}
\end{aligned}
$$
Expand the product and condition on the previous record. The last term is signed and cannot be removed by separate centering. For $\phi(x)=x^2$ the middle term is the conditional inverse-density integral with the factor $G_{i-1}$. This calculation permits spectator marks on the same configuration without factorization. For an annulus one can instead reveal all relevant shells in a single filtration and use the terminal variable $\mathcal A_R X$ in the product identity. Its increments then need not equal those for any individual shell. Taking powers of one common random-radius prediction is not this operation.

### 8.2 A smaller equivalent list of joint physical tests

Here is a further reduction for S (39). It uses the freedom to enlarge the fixed degree and constants. It does not assume a uniform onset in the tuple length. Use the exact annuli in this proof, which changes the root score by at most $O(nR^{-15/D_0})$ by S (37) and (8). Choose $D_0>5$ and a positive $c$ before all tuples. For each fixed separation $\epsilon$ in the permitted range put $R'=\lfloor\epsilon/(16a)\rfloor$ and let $B'$ be the first dyadic integer at least $12R'$, so $B'<24R'$. Eventually $N/B'$ is even and tends to infinity. It suffices to prove S (39) just for the following arrays, with one common base:
$$
 z+2B'\{0,\dots,q-1\}^4,\qquad
 q\text{ any fixed dyadic positive integer},\qquad
 X_i=X_{12}\ \text{for all }i\ \text{or}\ X_i=X_{23}\ \text{for all }i .    \tag{62}
$$
Necessity follows by separation, including the periodic margin at fixed $q$. For sufficiency the proof below keeps the finite-array quantifier. A reflection argument requiring an onset uniform in a volume-filling number of marks would be insufficient.

Increase the degree to $D_1>D_0$ and write $W=(R'^5|\mathcal A_{R'}X|/c)^{1/D_1}$. Since $x^{D_0/D_1}\le1+x$, the limiting log moment of (62) at rate one is $\le b$ per slot with $b=1+\log M_*$, enlarging $M_*$ to at least one. The singleton at the original degree also gives bounded log moment for $W$ at **every fixed rate**, since $t x^{D_0/D_1}\le x+C_t$. For any fixed count this bounds all placements by Hölder with a constant allowed to depend on that count. Only a vanishing remainder below uses this nonuniform estimate.

Tile the torus by cubes of side $B'$ with vertices on the lattice. Marks are supported strictly inside their tiles. Encode their functions in canonical tile coordinates, reflecting each axis on odd tile indices. A mark includes the transported links and the entire conditional integral as a function of its boundary. Inverting reflected edges is part of the transformation. We allow a canonical label to be an ordinary slot at a fixed tile offset or its image by any subset of the coordinate reflections. Copy the **function** under reflection, including the region of its conditional. Reflection about opposite tile walls is positive for this Wilson law. Indeed fix the tangential links on the two site planes, split the actions on the planes equally and integrate the two halves. Their fillings are independent and reflection identifies their laws by inversion and Haar invariance. Cauchy–Schwarz bounds the log expectation of a product by half the sum of the two log expectations after mirror duplication. Canonical labels are unchanged by such copying.

For a homogeneous rectangular patch of one canonical label, a dyadic cube suffices. To see this, fix three transverse intervals, and let $L_k$ denote the log expectation of a run of $k$ identical transverse slices starting with fixed parity, at fixed rate. For fixed even $k\ge2$ cut the run into $k/2-1$ and $k/2+1$ slices. For sufficiently large torus the second seam misses the patch. The two duplicates have lengths $k-2,k+2$ with the same starting parity, so $2L_k\le L_{k-2}+L_{k+2}$, $L_0=0$. Hence $L_k/k$ increases on the even lengths. Odd $k$ splits into floor and ceiling halves, giving the same upper bound on log cost per slice by using the larger of the two starting-parity bounds at a common even length. Enlarge the four sides successively to any fixed common dyadic $q'\ge2$ at least their maximum. In the resulting cube split the marks into 16 parity classes by Hölder, costing a factor 16 in rate. Each class is one global reflection and translation of an array (62) of side $q'/2$, possibly with different offsets for different classes. Therefore homogeneous rectangles have limiting log cost at most $b$ per occupied tile at rate $1/16$, uniformly for every fixed size and admissible canonical label. Global reflections here preserve the ordinary law. Individual slots were not independently reflected in the same integral.

For completeness, remove homogeneity one axis at a time. View the whole circular array in one axis as a word of transverse slices, with a blank slice allowed. Suppose the asserted limiting log cost per occupied tile holds at rate $t$ for one homogeneous run with blank exterior in this axis, with the other already imposed homogeneous axes fixed. We prove it at rate $t/2$ for arbitrary arrangements along this axis retaining those other constraints. Work with sequences of bounded counts, take subsequences with fixed counts and equality patterns if needed, and induct on the number $m$ of changes of slice label around the circle. A nonempty constant entire circle cannot occur eventually for bounded counts. A single nonblank homogeneous interval is already covered.

Choose opposite tile walls so that both open halves contain at most $\lfloor m/2\rfloor$ changes and at least one change is on a wall. Indeed the count in a generic open semicircle is replaced by its complement after a half-turn, and generic jumps are at most one in size. For odd $m$ stop at a crossing of the two middle counts. For even $m$ start at count $m/2$ and slide to the next change. The open counts there have the asserted property even when opposite changes occur together. In the duplicate of each half the number of changes doubles its open count. Both counts drop or, for even $m$, at most one duplicate repeats $m$. The arithmetic mean of the two occupied counts is the parent count.

The repeating child is symmetric about the two seams. The homogeneous runs straddling them have even lengths $a,b'$ in tiles. Slide both seams in the same direction by $\min(a,b')/2$. If equal, both children drop in change count. Otherwise at most one repeats. For $a<b'$ the repeating seam lengths become $(2a,b'-a)$, and for $b'<a$ they become $(a-b',2b')$. This follows by taking the half with no loss of internal changes and doubling its two partial runs. The internal runs are copied from the symmetric half and have unchanged total occupied count. Thus on the chain of repetitions any increase in active count is confined to one homogeneous run if exactly one seam is blank. With two active seams the total length is unchanged, and the counts of marks per slice are bounded by the initial total $n$. Consequently at a stopping depth $T$ the repeating remainder is either of count bounded in terms of $n$ alone or one homogeneous run plus a residual of count bounded in terms of $n$ alone. For example $4n+4n^2$ suffices, since the first duplication has at most $2n$ marks. The growth in length of a blank run costs nothing.

Stop after $T$ repetitions, **first fixing $T$**. All copies then have counts bounded by $2^{T+1} n$ and hence the lower-change induction applies in the level limsup at rate $t/2$. On the remaining branch use Cauchy–Schwarz once between the long homogeneous run and the bounded residual. Its cost is at most $b$ times the number on the long run plus a constant depending on $n$ alone by the hypothesis at rate $t$ and the singleton estimate. The weight of this branch is at most $2^{-T}$. Occupied counts are conserved in weighted average at every duplication. Letting $T$ tend to infinity proves the claimed step. Reflection in one axis preserves the interval constraints in the other axes, so four applications give rate $1/(16\cdot16)$ on arbitrary tile patterns with a bounded number of marks. This proof does not take an infinite product of good events or assume a bound uniform in $q$ on the onset.

Finally fix the original separated tuple at $\delta$ and take $\epsilon=\delta/64$. Group centers by one of 16 choices of grid shift, zero or $B'/2$ in each coordinate, placing every center in a central half in its group. The smaller annulus and its one-link margin fit strictly inside the tile, even accounting for reflected bases. Distinct centers cannot share a tile in the same group since their separation is at least $\delta/(3a)$. Hölder over the groups costs one more factor 16. This proves a limsup bound $bn$ at rate $1/4096$ for the smaller annuli on the original placements. A failure of uniformity after the onset would supply a violating sequence of placements, which the same argument excludes.

For any vector of larger radii $R+l_i$ the common exterior separates their interiors. The small predictions live entirely in the respective interiors, hence are independent given this exterior, and their conditional means equal the desired large single-radius centered predictions by nesting. For a nonnegative $W$ and conditional expectation $Q$, $(QW^{D_1})^{1/D_1}\le\log Q e^W+(D_1!)^{1/D_1}$ by integrating the tail above $\log Q e^W$ and using Minkowski. Apply this with the rate incorporated, multiply the conditional exponential moments, then average. Apply the same tail inequality again over the independent radius choices to bound the annulus scores. Since $R/R'\le128$ eventually, $c_{\rm new}=128^5 4096^{D_1} c$ and any base strictly larger than $\exp[b+2(D_1!)^{1/D_1}]$ suffice. The negligible S (37) errors can be absorbed in this strict slack. This proves the equivalence for the two heads, their signs and repetitions, using the stated separated placements. It leaves a **joint** pressure bound on regular cubes open.


## 9. Size of the individual moments and remaining scope

For explicit low orders, fix a row and write $f_i(u)$ for a possibly prefix-dependent test with
$|f_i(u)-f_i(1)|\le L_f |u-1|^a$
uniformly. Here $a=1,2$ suffices. By the martingale difference identity, subtraction of $f_i(1)$ and Hölder **after** projection,
$$
 \begin{split}
 \|\operatorname{Cov}(U,f_i(u_i)\mid\mathcal H_{i-1})\|_2
 &\le \|d_i(u_i)\|_4 L_f\||u_i-1|^a\|_4\\
 &\le C_a L_f\beta^{-9/4-a/2}.                                      \tag{63}
 \end{split}
$$
Indeed $\|d_i\|_4\le 2\|\Pi_r U\|_4$ by nesting and the other norm uses P (5). This holds at physical radius for both heads and the representatives in (41). A coordinate of the imaginary part has $a=1$ and the real part has $a=2$. For the normalized character $\sin((k+1)\theta)/((k+1)\sin\theta)$, $u=\cos\theta+\mathbf n\sin\theta$, averaging $e^{i(k-2h)\theta}$, $0\le h\le k$, gives $a=2$ and $L_f\le\pi^2 k^2/8$ via $1-\cos x\le x^2/2$ and $\theta\le\pi |u-1|/2$. Thus the first vector costs $C\beta^{-11/4}$ per row and the scalar trace costs $C\beta^{-13/4}$ in incoming $L^2$. These individual bounds must not be summed at their worst values. The signed inverse Gram estimate (41) is stronger for the entire shell.

One also has $\sum_i P\sum_{k=1}^{D-1}|a_{ik}|^2\le C\beta^{-3}$ at physical radius. Indeed every $p_A$ has supremum at most $C\beta^{3/2}$ by integrating on the angular cap of radius $(1+2|A|)^{-1/2}$ at its pole in (42). There the density before normalization is within a constant factor of its maximum, and the Haar cap mass is $\ge8(1+2|A|)^{-3/2}/(3\pi^3)$. The mixture has the same upper bound. Parseval for $v_i$ and (41) prove the assertion. This implication goes only in this direction.

### Source comparison and checks

The comparison includes the [source at f527b2be](https://github.com/edwinboston1-svg/III/commit/f527b2be90d62fd254f1927b03c4af5c426dd7eb). The [simultaneous current estimate](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D.lean) uses the paired readout and the preservation premise. The [four interior integrations](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/III_WilsonCube_FourInteriorIntegrationsAndGradedExchange_20261227_23797073A7F5.md) report a scalar variance bound $O(\beta^{-4}\log^2(2\beta))$ and heat estimates for the rectangular and cubic schedules. The [two generators](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/III_WilsonCube_TwoGeneratorsAndTheSignedReturn_20261227_23797073A7F5.md) also work with the signed return of a cube. The [signed Ward and staple calculation](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md) removes a central self term and addresses a time-transfer diagonal. Its full bond conditional and angular mismatch use a different terminal observable. The [schedule and stress comparison](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md) distinguishes the schedule and transfer normalizations. None of these comparisons supplies the full-shell power in (60). The new repair import is retained at its actual position in the source list.

The [Lean supplement](III-WilsonClosingChecks.zip) proves the envelope iteration and absorption, the inverse-density variance remainder, the joint cross-term identity, and algebra in the posterior derivative, Gaussian product rule and cap exponent. The Wilson-specific geometric, analytical and reflection arguments are paper proofs. The source check targets these modules in isolation. It does not certify the whole import graph. The geometry script checks the additional top-facet order at finite sizes, with unblocked edges before the edges using the transverse bypass.

**Conclusion.** Neither a proof nor a refutation of the physical-radius bound for F112 or F123 is obtained here. The inverse weight can be large inside the allowed event, yet signed cancellation still reduces the total price to (41). The remaining spatial estimate is (60), equivalently S (38) at $p=2$, under the stated normalized observations. For the joint statement even the regular-cube exponential estimate (62) remains unproved. Thus no continuum or mass-gap conclusion follows.
