# Slow angular modes and the two signed Wilson currents

27 December 2026. Paper calculation for CG418 (10), (11), (14), (51). The main quantitative result is (9) below. It uses a local solution of an elliptic equation in **one** radial layer. A weighted average of those solutions gives a bound on a transfer through an entire annulus. It costs $216\beta/[m(m+1)]$ in the Dirichlet integral on $m+2$ layers. There is no surface area factor. This controls part of the signed current at the requested scale. The remaining low eigenvalues with significant boundary coupling are open.

Use the conventions and source links in [One separating belt, §§1, 5, 6](WilsonCurrentsThroughOneJointSeparatingLayer4D.md). All calculations below are on the physical schedule, for sufficiently large $R$, with $n\ge1$. The empty tuple costs zero. The word “mode” here refers to an eigenfunction of an explicitly specified finite-volume weighted Laplacian. Its eigenvalue is unrelated by definition to an energy of a continuum transfer matrix.

## 1. A common law with a bounded likelihood insertion

Keep the actual residual pivot $e$, its possibly incomplete prefix $h$ and one trial $z$. Integrate all undisclosed links. Overwrite only genuine pins and the trial in the raw Haar field. The factor from held faces occurs in **both** normalizers. Write $w$ for the full pinned Wilson weight and $a=\int w$, $b=\int we^S$, $x=\int wX$ at this trial. Use
$$
 p=w/a,\qquad q=we^S/b,\qquad
 d\mu=\tfrac12(p+q)\,d\mathrm{Haar},\qquad
 r=\frac{q-p}{p+q},\qquad d=\frac{2p}{p+q}.
$$
Thus $E_\mu r=0$, $d=1-r$. This auxiliary mixture is taken **after** normalization at the given trial. It is generally different from conditioning a mixture at the parent. There is no change to the ordinary history law.

The two head stencils are $8\,\mathrm{Im}(U_{01})\cdot\mathrm{Im}(B'-B)$ with $B=U_{12},U_{23}$ respectively and $B'$ the next time face transported back. Keep the ordinary periodic centering in $\psi_h$ for both. For $H_0=\lfloor R/2\rfloor$, $d_0=(H_0+1)^4$, $u_j=32R\epsilon_j/c_{h_j}$ use
$$
 X=d_0\sum_j u_j\psi_{h_j}(z_j),\qquad
 S=\sum_j u_j\sum_{y\in z_j+[0,H_0]^4}\psi_{h_j}(y),\qquad A_X=32d_0\sum_j|u_j|.
$$
There is just one $q$, even for mixed heads or repeated signs. Put $F=\nabla_z\log w$ in the common invariant Pauli frame, $F_0=F-E_\mu F$. Define
$$
 b_L=2r,\qquad b_G=d(X-x/a),\qquad b_C=b_G-b_L .
$$
All three have $\mu$-mean zero. Direct multiplication proves
$$
 L=E_\mu[F_0 b_L]=E_q F-E_p F,\quad
 C=E_\mu[F_0 b_C]=\mathrm{Cov}_p(F,X)-L .                     \tag{1}
$$
These are the currents of [root 2938](Aperanton/WilsonAngularCurrentsAtOnePinnedTrial4D.lean). In particular no derivative of the mixture is being substituted into either column. At the parent use $A=\int a$, $B=\int b$, $X_0=\int x$ against trial Haar, so that the increments differentiated are $\log[(b/a)/(B/A)]$ and $x/a-X_0/A-\log[(b/a)/(B/A)]$. The frame change of the residual solve acts on both columns by the same isometry.

The following bounds hold at every trial, without any overlap lower bound,
$$
 \|F_0\|_2\le 12\beta,\qquad
 \|b_L\|_2\le B_L=2,\qquad
 \|b_C\|_2\le 2+\sqrt{2\mathrm{Var}_p X}\le B_C=2+A_X/\sqrt{2}.
                                                               \tag{2}
$$
Indeed $d^2\le 2d$ and an interval of length $A_X$ gives variance at most $A_X^2/4$. The exact cross term in $\|b_C\|_2^2$ is $-4E_p[(X-x/a)r]$. All subsequent operations are linear on $b_C$ up to the last norm or square. This avoids the large product of two insertions along the interpolation in [root 2943](Aperanton/AnInteriorCorrectionAlongTheJointWilsonTilt4D.lean).

Use the minimum $j$ of the torus sup distances from a link base to the centers. Collapse $j\le H_0+2$ into layer zero, and $j\ge R-1$ into the last layer. Keep each intermediate integer separately. All $b_D$ are in the first layer since $q/p=ae^S/b$. All of $F_0$ is in the last since the incident bases have $j\ge R-1$. Plaquette bases are pairwise at sup distance at most one. Thus the **exact** mixture differs from the Wilson weight only by a layer-zero factor and a constant. It is a nearest-neighbor chain, even at corners and at ties between centers. Removing fixed variables is harmless. Inside the chain we use only the intermediate layers for differentiation. No geometric factorization into different centers or completion of a record is needed. The calculations also work for $e^{tS}p/E_p e^{tS}$, $0\le t\le1$, with the centered tests of the joint path and their own bounds.

## 2. A local elliptic correction with the neighboring variables retained

Work on the free coordinates. Give each $\mathrm{SU}(2)$ copy the round unit three-sphere metric, so unit Pauli directions have speed one. In an intermediate layer $i$ put
$$
 H_i=-\Delta_i-\nabla_i\log\mu\cdot\nabla_i,\qquad
 \kappa=36\beta,\qquad U_i=\kappa(\kappa+H_i)^{-1}.
$$
Here $\log\mu$ denotes the log of its smooth positive density against Haar. The operator is taken with all other layers fixed. The log of the conditional normalizer is constant in layer $i$. For fixed neighbors this is a nonnegative self-adjoint weighted Laplacian with quadratic form $\int|\nabla_i v|^2$. On an empty layer take $H_i=0$. The positive shift gives a unique solution without needing a lower bound on the first nonconstant eigenvalue. These uses of elliptic theory are on compact products without boundary. For smooth data the shifted equation gives smooth solutions in the layer and in the neighboring parameters. For example one may differentiate the inverse between Sobolev orders $s$ and $s+2$ using the resolvent identity, locally in those parameters, and then increase $s$. All coefficients at a fixed volume are smooth. The estimates below extend by $L^2$ density.

Let $f_i$ depend only on layer $i$ and set $v_i=U_i f_i$. This depends on $i-1,i,i+1$. The mixed Hessian of $\log\mu$ between $i$ and its complement has pointwise operator norm at most $\kappa$. In one incident face the mixed second derivative on two distinct links is a trace of a product with two unit Pauli insertions, bounded in absolute value by $2\beta$ on unit directions, also for inverse links. There are at most six faces and three other links per face in either row or column, with multiplicities. Cauchy with these row and column sums gives $36\beta$. No source term crosses this layer.

For an exterior unit coordinate derivative $\partial$ the differentiated equation is
$$
 (\kappa+H_i)\partial v_i
   =(\partial\nabla_i\log\mu)\cdot\nabla_i v_i .              \tag{3}
$$
This is the term that would be lost by commuting a prediction past a redraw. The conditional inverse has norm at most $1/\kappa$. Sum the squared coordinate estimates **after applying the mixed matrix to the same gradient**. Integrating over the exterior gives
$$
 \mathcal E_i:=E_\mu|\nabla v_i|^2
       \le 2 E_\mu|\nabla_i v_i|^2.                          \tag{4}
$$
The gradient on the left includes both neighbors. Neither independence between adjacent layers nor a bound on the derivative of a conditional mean by that of its input has been used.

## 3. An estimate through $m$ intermediate layers

Renumber a consecutive band from 0 through $m+1$ for this section. Its ends can be arbitrary. Layers $1,\ldots,m$ must be intermediate. Use the **marginal** $\mu_I$ of the whole band, obtained by integration with the actual outside factors. For a centered input $f$ on layer 0 set
$$
 f_0=f,\quad f_i=E_\mu[f\mid i],\quad
 d_i=\|f_{i-1}-f_i\|_2^2,\quad D_i=\sum_{l=1}^i d_l .
$$
The chain property gives $E_\mu[f_{i-1}\mid i]=f_i$, whence $D_i=\|f\|_2^2-\|f_i\|_2^2$. In particular the conditional laws here include the incoming and outgoing partition functions. Define $v_i$ as in §2. Two facts are crucial.

* $U_i$ fixes $f_{i-1}$, a constant in the variable being solved for. Hence
$$
 \mathcal E_i\le \frac{\kappa}{2}d_i,                       \tag{5}
$$
by (4) and $\sup_{s\ge0}s\kappa^2/(\kappa+s)^2=\kappa/4$ applied to $f_i-f_{i-1}$.
* $E_\mu[f\mid i-1,i,i+1]=f_{i-1}$. Consequently $\langle f,f_i-v_i\rangle=0$ by self-adjointness and $U_i f_{i-1}=f_{i-1}$. The shifted equation gives
$$
 D_i-\|f-v_i\|_2^2
 =\|f_i\|_2^2-\|v_i\|_2^2
 =\|f_i-v_i\|_2^2+\frac{2}{\kappa} E_\mu|\nabla_i v_i|^2
 \ \ge\ \mathcal E_i/\kappa .                               \tag{6}
$$
In particular $f_i-v_i$ need not be orthogonal to $f_i$.

Write $M=m(m+1)$, $\alpha_i=2i/M$, $v=\sum_{i=1}^m\alpha_i v_i$. Jensen, followed by (5) and (6), proves
$$
 \begin{aligned}
 D_m-\|f-v\|_2^2
 &\ge \sum_{i=1}^m\left(\frac{i(i-1)}M d_i+
                  \frac{2i}{M\kappa}\mathcal E_i\right)\\
 &\ge \sum_{i=1}^m\frac{2i^2}{M\kappa}\mathcal E_i
 \ \ge\ \frac{M}{6\kappa} E_{\mu_I}|\nabla v|^2 .            \tag{7}
 \end{aligned}
$$
The first coefficient is $\sum_{l<i}\alpha_l$. For the last inequality each link derivative meets at most three $v_i$, giving $E|\nabla v|^2\le 3\sum_i\alpha_i^2\mathcal E_i$. This argument pays for a derivative on either side of an updated layer even when there is only one intermediate layer.

Let $J$ lift a layer-0 input to the band and let $T f=E_\mu[f\mid m+1]$. Both act on the mean-zero spaces with their probability norms. Let $H_I$ be the weighted Laplacian on the full marginal $\mu_I$ and set
$$
 c_m=\frac{m(m+1)}{216\beta},\qquad K_I=(1+c_m H_I)^{-1}.
$$
Minimizing $\|Jf-v\|^2+c_m E_{\mu_I}|\nabla v|^2$ over band functions gives $\|f\|^2-\langle Jf,K_I Jf\rangle$ by completing the square. In view of (7) and $D_m\le D_{m+1}$,
$$
             \boxed{\ \|Tf\|_2^2\le\langle Jf,K_I Jf\rangle.\ }       \tag{8}
$$
Both sides extend to arbitrary centered $L^2$ inputs by contraction. In particular $T=C_I K_I^{1/2}J$ for a contraction $C_I$. Define it on $K_I^{1/2}J f$ by sending this vector to $Tf$, extend continuously to the closure, then by zero on its orthogonal complement. This specifies it without an assumed inverse bound. All these operators are constructed from the same pinned law. The name $C_I$ designates an operator, while $C$ alone is the signed current.

## 4. The price of traversing the bands in faster modes

Use $q_*=\lceil 80\log R\rceil$ bands starting at raw radius $H_0+3$. Set
$$
 m=\left\lfloor\frac{R-2-(H_0+3)}{q_*}\right\rfloor-1,\qquad
 \lambda_*=\frac{3}{c_m}=\frac{648\beta}{m(m+1)}.
$$
Eventually $m\ge1$. Each band ends $m+1$ steps after its start, at or before $R-2$. Start the next one at that end. For each $I$ take the spectral projections $S_I$ on $0<s\le\lambda_*$ of $H_I$ and $Q_I=1-S_I$ in the centered space. The marginal is smooth and strictly positive on a connected compact product, so constants are the full zero eigenspace and $S_I$ has finite rank. A band with no free links has zero centered space. The slow cutoff is $O(\beta\log^2 R/R^2)$. There is no claim of a uniform bound on the ranks.

Replace $T$ on each band by the following operator on the complexified spaces,
$$
               T_I(\zeta)=C_I (S_I+\zeta Q_I)K_I^{1/2}J .
$$
At $\zeta=1$ this is the exact transfer. For $|\zeta|\le2$ the norm is at most one since $(1+c_m s)^{-1/2}\le1/2$ on $Q_I$. Start with the conditional mean of $b_D$ on the first start, compose the transfers in order, and pair the result at the last end with the conditional mean of $F_0$ there. Denote the vector polynomial by $P_D(\zeta)=\sum_l p_{D,l}\zeta^l$, taking the pairing linear in the transferred input. The Markov property gives $P_D(1)=D$ in (1). The trace variance norm for the force bounds $\sup_{|\zeta|\le2}|P_D(\zeta)|$ by $12\beta B_D$. Thus Cauchy's coefficient estimate, with $l_*=\lceil q_*/2\rceil$, gives
$$
 \boxed{\quad D_*=\sum_{l< l_*}p_{D,l},\qquad
       |D-D_*|\le 12\beta B_D\,2^{1-l_*}.\quad}               \tag{9}
$$
This bounds the **sum** with at least $l_*$ faster band factors, with arbitrary placements and all intervening slower factors. It avoids a binomial count. It applies with no exceptional histories. Only products using the slow spectral subspaces on more than half the bands remain. In particular this is a restriction on the physical marginal of annuli of growing width. It is independent of the degree cutoff in the trial variable.

Here and below a decomposition depending on $z$ can be taken measurably. For example identify the marginal $L^2$ spaces with fixed Haar spaces by multiplying by square roots of their densities. At fixed volume the positive shifted inverses vary continuously under smooth changes of the trial, by elliptic inversion or the resolvent identity on those spaces. Spectral interval indicators are strong limits of bounded continuous functions of the shifted inverse. For $V=K_I^{1/2}J$ the prescribed $C_I$ is the strong limit of $T(V^*V+\varepsilon)^{-1}V^*$ as $\varepsilon$ decreases to zero, by its definition and the spectral theorem. This also covers threshold crossings. The conclusions can alternatively be used with pointwise majorants.

## 5. Which return terms are covered

Here is a separate calculation on the **same** $\mu$. It estimates parts of the return sum individually. It also makes precise the interference that (9) allows. It works for the original $\nu_t$ of the joint path as well, including the late times in [the diffusive estimate](Aperanton/DiffusiveReturnBoundForTheProjectedWilsonForce4D.lean), with that law's norms. We use the merged exterior from §1 throughout the following estimates. For the unmerged chain the multiplicity estimate below still holds.

Let $P_i$ redraw a whole layer conditional on all the others and $Q_i'=1-P_i$. In this section an index denotes a layer, not a band. Each $P_i$ is an orthogonal projection. For nonadjacent $i,j$ the density with all other variables held is $c w_i(x_i)w_j(x_j)$, with the fixed trials and pins in both factors where appropriate. Its normalizer is $c\int w_i\int w_j$. Thus $P_iP_j=P_jP_i$ by Fubini, for arbitrary input functions. No such assertion is needed for adjacent layers.

Let $J_k$ consist of the layers of parity $k\bmod 2$. For either centered input $g=F_0,b_D$ put $v_0(g)=g$, $v_{k+1}(g)=\prod_{i\in J_k}P_i v_k(g)$. Define
$$
 \Delta_{k,A}=\prod_{i\in A} Q_i'\prod_{i\in J_k\setminus A}P_i,\qquad
 e_k(g)=\|v_k(g)\|^2-\|v_{k+1}(g)\|^2
       =\sum_{\varnothing\ne A\subset J_k}\|\Delta_{k,A}v_k(g)\|^2 .
$$
The products are orthogonal components of the identity, including the empty one. Polarizing the telescoping sum gives
$$
 D=\sum_{k\ge0}\ \sum_{\varnothing\ne A\subset J_k}
   \langle\Delta_{k,A}v_k(F_0),\Delta_{k,A}v_k(b_D)\rangle .          \tag{10}
$$
The sum of the vector lengths is at most $12\beta B_D$ by Cauchy. The vanishing terminal product follows, for example, from the finite estimate below. The squared norm of any single-end return after $k$ is exactly its remaining sum of energies. Each redraw can extend support by at most one layer. A nonempty $A$ contributing must be contained in the current support of **each** input among the layers to be redrawn, since an absent coordinate has $Q_i' v=0$ and the same-parity factors commute. Thus all terms before the two supports can meet vanish separately, in particular at $k=0,1$ eventually.

### A finite bound through the last return, including every singleton

Let $p_*$ be the number of layers including both merged ends and put
$$
 M_\partial=6n[(2R+1)^4-(2R-3)^4],\qquad
 \Lambda=p_*^2 e^{24\beta M_\partial}.
$$
At each cut between raw levels $r,r+1$ a crossing face has its base on one of these levels. The two-level count is bounded by the sum of the differences of concentric cube volumes, $n[(2r+3)^4-(2r-1)^4]$, with six orientations. This gives $M_\partial$ at every cut used here, regardless of total lattice size.

For two independent full fields replace layers of the first by those of the second, in order. Before each replacement the hybrid and its complementary hybrid have joint density bounded by $e^{8\beta M_\partial}$ times the original product law. The swap preserves reference Haar, internal factors cancel in pairs, and only faces crossing that cut change. The core mixture factor cancels exactly. Under the product law for these two hybrids the replacement layer has its marginal law, bounded by $e^{16\beta M_\partial}$ times its conditional law at the first hybrid's complement. Indeed changing the conditioning variables changes the cross log weight by at most $4\beta(2M_\partial)$ and the log normalizer by at most as much. Average this comparison over the marginalizing exterior. By telescoping, squaring with $p_*$ terms and using half the independent difference square for the variance, one obtains
$$
 \mathrm{Var}_\mu(v)\le p_* e^{24\beta M_\partial}
                       \sum_i\|(1-P_i)v\|^2.
$$
For $v=v_k(g)$, $k\ge1$, the preceding parity contributes zero. Each summand for the present parity is bounded by $e_k(g)$ by orthogonality. Therefore
$$
 \|v_{k+1}(g)\|^2\le(1-1/\Lambda)\|v_k(g)\|^2 .
$$
With $K=1+\lceil 24\Lambda\log R\rceil$, all terms in (10) with $k\ge K$, even after taking absolute values, cost at most $12\beta B_D R^{-24}$. This bound is uniform over prefixes and trials. Its time scale is exponential in an area times $\beta$. It does **not** give small returns at the diffusive time of root 2942.

### Many simultaneous fluctuations

For $k\ge2$ put a weight $W=\prod_{i\in J_k}(P_i+a_i Q_i')$ on the parity that will be redrawn next. Initially $a_i=a\ge1$. The input $v_{k-1}$ to the preceding redraw is a function of the opposite parity only, so $Wv_{k-1}=v_{k-1}$. Split that preceding parity into two residue classes modulo four. Within one class the sets of affected neighbors in $J_k$ are disjoint.

At one preceding layer let $P$ be its redraw, $W_0$ the product of the at most two neighbor weights at $a$ and $W_1$ their product at $b=\sqrt{2-a^{-2}}$. Then
$$
              W_1\le2I-W_0^{-1},\qquad
       \langle Pu,W_1Pu\rangle\le\langle u,W_0u\rangle .
$$
For the first inequality check 0, 1 and 2 active factors, using $b\le2-1/a$. For the second expand $\|W_0^{1/2}u-W_0^{-1/2}Pu\|^2\ge0$ and use $\langle u,Pu\rangle=\|Pu\|^2$. All weights outside those neighbors commute with $P$ and can be included by their positive square root. We did **not** commute $P$ with a neighbor weight. At the end of a residue class lower unused weights to $b$. Repeat for the other class and then take $a$ to infinity. The final weight is $\rho=\sqrt{3/2}$. It follows that
$$
 \sum_A\rho^{|A|}\|\Delta_{k,A}v_k\|^2\le\|v_{k-1}\|^2,\qquad
 \sum_{k\ge2,A}(\rho^{|A|}-1)\|\Delta_{k,A}v_k\|^2\le\|g\|^2 .       \tag{11}
$$
For the second inequality subtract $\|v_k\|^2$ first. Cauchy thus pays for all $|A|\ge a_*=\lceil 100\log R\rceil$ at price $12\beta B_D/(\rho^{a_*}-1)$, including late times. This uses no temporal contraction estimate.

### Angular approximation on the singleton and few-layer terms

For $k\ge2$ put $x$ equal to the preceding parity, $y$ to the present parity. Then $v_{k-1}=g'(x)$, $v_k=E_\mu[g'(x)\mid y]$. The conditional density in $x$ is proportional to $w_x(x)K(x,y)$ where $w_x$ contains all internal factors and $K$ is the product of the cross plaquette weights. The core mixture is internal. There are at most $M_*=6n(2R+3)^4$ cross faces since the far exterior was merged. This count makes no assumption that $N=O(R)$.

For each cross face of trace $t$ use the strictly positive polynomial
$$
 e^{-2\beta}\sum_{s=0}^{d_*}\frac{[\beta(2+t)]^s}{s!},\quad
 d_*=\left\lceil 8e\beta+\log_2(M_* R^{18})\right\rceil .
$$
The omitted terms before the prefactor are at most $\sum_{s>d_*}2^{-s}=2^{-d_*}$ using $s!\ge(s/e)^s$. The relative loss is bounded by the same number. Thus $(1-\eta)K\le\widehat K\le K$ for $\eta=R^{-18}$. This approximation is internal to the following estimate. It never changes $\mu$.

Set $\widehat Z(y)=\int w_x\widehat K\,dx$ and $\widehat v_k=\int g'w_x\widehat K\,dx/\widehat Z(y)$. The numerator is a polynomial of degree at most $6d_*$ per free $y$ link in quaternion coordinates. With $\xi=\widehat K/K$ the crucial normalized identity is
$$
 \widehat v_k-v_k
 =\frac{E_\mu[(g'-v_k)(\xi-1)\mid y]}{E_\mu[\xi\mid y]},\qquad
 \|\widehat v_k-v_k\|^2\le
       \frac{\eta^2}{(1-\eta)^2}e_{k-1}(g).                        \tag{12}
$$
There is no factor of the number of times. For each nonempty $|A|<a_*$ project orthogonally onto the finite span of $\Delta_{k,A}(p(y)/\widehat Z(y))$ for polynomials of those degrees. Call the projection $L_{k,A}$. It uses the **true** $\Delta_{k,A}$, the same denominator and the same space for the force and the signed insertion. Bessel and (12) bound the sum of the squared remainders at this step by the right side of (12). The cross terms between projection and remainder vanish in (10). Summing both remainders paired together over all these $A,k$ costs at most $12\beta B_D\eta^2/(1-\eta)^2$.

Write $D_{\rm few}$ for (10) restricted to $2\le k<K$, $0<|A|<a_*$ with both factors projected by $L_{k,A}$. With (9) we have proved
$$
 |D_{\rm few}-D_*|\le 12\beta B_D
 \left[R^{-24}+\frac1{\rho^{a_*}-1}
       +\frac{\eta^2}{(1-\eta)^2}+2^{1-l_*}\right].                \tag{13}
$$
The estimate relates **sums**. It would be an error to attribute the slow-band condition to a specified singleton or infer an absolute bound for all retained summands from it. Nor is the polynomial span a fixed low-degree angular test.

## 6. Relative rotations and tangential data

The geometry in [LF274 §§1–2](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53) matters for this check. All held bases, including the designated paths and the trial, have radius at least $R+1$. A held end can reach $R$. Separation in sup distance is at least $16R/3$, so no different box brings a pin into the intermediate layers. This applies also before a first record is complete. At levels $H_0+3$ through $R-2$ all vertex gauges are free. We use only gauges equal to one at the ends of every pin and the trial. They preserve $\mu$, the two physical insertions, **every component** of $F$ (differentiate the gauge identity with the trial varied), and the invariant charge cuts. The restriction at the trial avoids rotating a Pauli index.

At level $s$ let $Y_s$ be the set of tangential links with both ends at $s$, and $N_s$ the links between $s$ and $s+1$, oriented outwards by inversion when needed. Work with all boxes together. Since the vertices of a face have radial span at most one, $Y_s$ by itself separates the two sides. In particular, effects of $N_s$ on the tangential transfer occur by **integration**. For example, between $Y_s,Y_{s+1}$ integrate the product of all crossing plaquette weights in $N_s$ against probability Haar. Use the internal tangential plaquette factors once and include the factors from the two ends by ordinary integration. The resulting chain is the actual tangential marginal, without a flat-face substitution.

For (3)–(9) one can take the state at $s$ to be $(Y_s,N_s)$ throughout the intermediate region, changing the collapsed ends to suit. Every face still meets at most two consecutive states. At the first state of any band, use $J$ on inputs on $Y_s$ alone. At the last, conditioning the past on $(Y_{s'},N_{s'})$ gives the same prediction as conditioning it on $Y_{s'}$. Thus (8) and (9) work on tangential inputs and outputs. The Laplacian **inside** (8) still acts on the entire band. Differentiating the already integrated crossing weight in its place would require a different Hessian estimate. At the last intermediate state $N_{R-2}$ ends at $R-1$, still free. One can use this assignment of states also in (10) with a crossing count enlarged to cover faces incident on the two levels of a cut. Alternatively (13) compares (10) in its original base convention to (9) with these tangential endpoints, since both exact contractions are (1).

### What vanishes by symmetry

For one center choose a tree of tangents in each of two successive shells, with base vertices $o_s,o_{s+1}$. Such trees exist by walking on cube faces and through their intersections. Express each normal in the two tree frames as
$$
 M_a=U(o_s\longrightarrow a_-)\,N_a\,U(a_+\longrightarrow o_{s+1}).
$$
Gauge action at the roots sends all $M_a$ to $P M_a Q^{-1}$ with **independent** $P,Q$. In the full law average over both. For any integrable function $h$ of these framed normals, writing $\mathcal A h$ for this left-right Haar average,
$$
 E_\mu[(h-\mathcal A h)Z]=0                                  \tag{14}
$$
for any invariant bounded test $Z$. This holds for the force, the signed source and their product. It holds with any additional invariant tangential multiplier. For example one framed normal, or a measurable equivariant common orientation of the list, has Haar law independently of all those invariant tests. When a coherent configuration has $M_a=W$ throughout, the group average removes every nonconstant dependence on that $W$. This assertion about the orbit does not give a positive probability to an exactly flat field.

In fact the **unframed** normal links through any consecutive collection of free intermediate cuts form a forest. An outward vertex reached from the previous level has just one inward neighbor, since exactly one of its coordinates is extreme. A cycle would have an outermost vertex with two inward neighbors. Integrating the independent vertex gauges on this forest from its leaves gives product Haar on its edges, independently of all invariant observables. This statement is under the full law with the true pins. Framing the links by other random links can preserve relative, invariant information between them.

Conditional expectations onto sets of links commute with this **group action** since those coordinate sigma fields are preserved by the action. Band restriction, lifting and conditional integration intertwine it. The marginal Laplacian commutes with it by invariance of the metric and the measure. So do its spectral projections and the extended factorization in §3. We can work entirely on the invariant subspaces for (9). In (10) the conditional projections also preserve invariance. This removes nontrivial representations of the free gauges even at late times. It does not assert commutation between different neighboring conditional projections.

### What remains with tangents fixed

In the framed coordinates every crossing face has form, up to cyclic order and reversal,
$$
 \operatorname{Re}\operatorname{tr}(A_p M_a B_p M_b^{-1}).
$$
Here $A_p,B_p$ are tangential transporters in the respective tree frames, possibly identity. A face cutting a cube has two crossing edges. The inside vertices in a unit plaquette are the product of two coordinate intervals, so there is no diagonal-only inside pair. This covers the one-inside corner as well. If all $A_p=1$ there is an exact common left symmetry at fixed tangents. If all $B_p=1$ there is a common right symmetry. In particular this holds on the corresponding side when the tangent connection is pure gauge. For arbitrary tangents the simultaneous central sign remains, killing odd harmonics of the common orientation. A general continuous rotation of just the normals is not a symmetry of the fixed-tangent law.

For a quantitative check let $Z(A,B)$ be the integral of the crossing exponentials over the normals. Write $A_p=\exp(a_p)$ in the shortest branch, use $\theta_p=|a_p|$, and replace $A_p$ by $\exp(t a_p)$. At zero the derivative of $\log Z$ vanishes by common left averaging of the traceless $a_p$. The second derivative is the mean second derivative of the log weight plus a variance. Their absolute bounds are $2\beta\sum\theta_p^2$ and $4\beta^2(\sum\theta_p)^2$. Consequently
$$
 |\log Z(A,B)-\log Z(1,B)|
       \le \beta\sum\theta_p^2+2\beta^2(\sum\theta_p)^2.         \tag{15}
$$
The same estimate holds on the other side. The response of the **normalizer** to departures from flatness can thus be nonzero. In particular (14) does not remove an invariant correlation of transported tangent holonomies across the shell.

## 7. A quantitative check on a nearly free rotation axis

There is a second issue beyond literal gauge invariance. A layer of tangents with a nearly parallel adjoint unit field could be almost unchanged by a coherent rotation. Here is a uniform estimate on the actual tangents, for every fixed prefix, trial and sign.

Put $r_0=1/(32\sqrt{1+12\beta})$. Conditional on all but one free tangential link of an intermediate shell, the quaternion of a unit square using that link has density proportional to $\exp(t q\cdot U)$ on the unit sphere in $\mathbb R^4$, with $0\le t\le12\beta$, $|q|=1$. This follows from the six faces, the orthogonal transformations by other links and the absence of the core factor at that link. The law is the same under the mixture and all the path tilts.

For any two-plane $V$,
$$
 \Pr\{|\operatorname{proj}_V U|\le r_0\}
      \le128(1+t)r_0^2\le1/8 .                              \tag{16}
$$
To see this, the normalizer is at least $e^t/[32(1+t)^{3/2}]$ by integrating over polar angles $0\le\theta\le(1+t)^{-1/2}$ with density $(2/\pi)\sin^2\theta$, using $\sin\theta\ge 2\theta/\pi$ and $\cos\theta\ge1-\theta^2/2$. Haar projection to $V$ is uniform on the disk and the remaining angle is uniform. At a projected value $u$ with $|u|\le1/4$, if $|\operatorname{proj}_{V^\perp}q|\ge1/2$ the remaining angular integral has argument $v=t\sqrt{1-|u|^2}\,|\operatorname{proj}_{V^\perp}q|\ge t/4$. Its normalized circular average of $e^{v\cos\theta}$ is at most $2e^v/\sqrt{1+v}$ by $1-\cos\theta\ge 2\theta^2/\pi^2$ on $[-\pi,\pi]$ and the trivial bound for $v\le1$. Including the projected exponent gives at most $4e^t/\sqrt{1+t}$. Otherwise the exponent is at most $3t/4$ and the same upper bound holds. Division and disk area give (16).

On the positive 1-face of level $s$, take vertices with the three other coordinates in $[-\lfloor s/2\rfloor,\lfloor s/2\rfloor]$ and divisible by four. There are
$P_s=(2\lfloor s/8\rfloor+1)^3$ patches. Use two tangent squares at each such vertex in directions $(0,2)$ and $(0,3)$, with holonomies $A,B$ based there. The patches have disjoint links. In each square choose a link outside the other square. Given everything outside the patch, the chance that $\mathrm{Im}(A)$ lies within distance $r_0$ of the line of $\mathrm{Im}(B)$ is at most $1/8$ by conditioning further on all but the chosen link of $A$ and applying (16). If the line is undefined, fix any axis. The reverse estimate also holds. Thus, except with conditional probability at most $1/4$, both perpendicular lengths exceed $r_0$. A zero imaginary vector always causes a failure.

For a good pair and every unit axis $n$ one of $|\mathrm{Im}(A)\times n|,|\mathrm{Im}(B)\times n|$ is at least $r_0/2$. Indeed for $a,b$ the two imaginary vectors, $|a\times b|>r_0\max(|a|,|b|)$ whereas $|a\times b|\le |a||b\times n|+|b||a\times n|$. Hence one loop changes $n$ by at least $r_0$ in adjoint norm. For **any** assignment of unit imaginary vectors $n_x$ on the shell, telescoping the discrepancy around that loop and squaring shows that the patch costs at least $r_0^2/4$ in the sum of squared tangent discrepancies.

Successively conditioning on the exterior of one patch bounds the moment of $3^{\#\mathrm{failures}}$ by $(3/2)^{P_s}$. This step does not require independence of the patches. Therefore, except for conditional probability at most $(\sqrt3/2)^{P_s}$,
$$
 \inf_{|n_x|=1}\sum_{e=(x,y)\in Y_s\text{ of this box}}
       |n_x-\operatorname{Ad}(U_e)n_y|^2
 \ \ge\ \frac{P_s}{8192(1+12\beta)} .                       \tag{17}
$$
For a rotation field $\cos\theta+n_x\sin\theta$ of common angle, the sum of squared link displacements after the gauge transform equals the sum in (17) times $\sin^2\theta$. This rules out keeping all the tangents almost fixed at a smaller total cost for such an axis. It gives no lower bound for the energy of arbitrary functions on the gauge quotient. A genuine gauge change of the whole configuration costs zero action even when its link displacements are large.

The union over the intermediate levels and boxes costs at most $\xi_R=nR(\sqrt3/2)^{P_{H_0+3}}$ under the **pinned law itself**. For example the part of (1) integrated on this union, with its original centers, has norm at most $24\beta B_D\sqrt{\xi_R}$ by Cauchy. This is an integral estimate for every history, with no removal of histories and no assertion that an arbitrary normalized eigenfunction has small mass on a rare set.

## 8. Removing these shells inside the transfers

This step controls normalized inputs, even when only an $L^2$ bound is available. It also gives a linear probability cost in the signed current. Keep the same trial, with the original uncut weights. Define failure at $s$ as fewer than half the patches good in some box. Write $G_s$ for its complement. Only tangents at $s$ enter. Put
$$
 \delta_s=n(\sqrt3/2)^{P_s},\qquad
 \Xi=\sum_{s=H_0+3}^{R-2}\delta_s
 \le nR e^{-c_0R^3},\qquad c_0=\frac{\log(2/\sqrt3)}{4096}.
                                                               \tag{18}
$$
Here $2\lfloor s/8\rfloor+1\ge s/8$ and $s\ge R/2$. In (16) the Haar denominator is the integral of the six-face exponential in the single free link. All other factors, including $1/a$, $e^S/b$ and the trial weight, are constant in that link. The conditional estimate and the moment induction therefore apply with the **whole complement of $Y_s$ held**, for $p,q,\mu$ and the simultaneous path laws. In particular
$$
 \Pr(G_s^c\mid \text{all coordinates outside }Y_s)\le\delta_s .
                                                               \tag{19}
$$
Every later use of (19) conditions on a subset of those coordinates or integrates against functions of them. At a fixed trial the test weight $\phi(z)^2\widetilde H(z)^2$ is a scalar. It does not tilt the links inside a patch. The estimates are uncut. A moving indicator imposed inside a link integral would invalidate the six-face normalizer calculation.

On the centered space of the boundary tangents $Y_s$ take the orthogonal projection
$$
 W_s f=1_{G_s}\left(f-\frac{E_\mu[1_{G_s} f]}{\mu(G_s)}\right).
$$
Work eventually with $\Xi\le 1/2$. For a centered input $g$ outside $Y_s$ let $f=E_\mu[g\mid Y_s]$. Then
$$
 \begin{aligned}
 \|(1-W_s)f\|^2
  &= E_\mu[1_{G_s^c}|f|^2]+\frac{|E_\mu[1_{G_s^c} f]|^2}{\mu(G_s)}\\
  &\le \frac{E_\mu[1_{G_s^c}|g|^2]}{1-\delta_s}
   \le \frac{\delta_s}{1-\delta_s}\|g\|^2 .
 \end{aligned}                                                  \tag{20}
$$
Centering is essential to the first identity. Insert one $W_s$ at each band junction and at the two outermost band endpoints of §4. To estimate the difference at one insertion, the two incoming vectors are conditional predictions from outside $Y_s$, regardless of the already installed projections at **other** junctions. This follows from the adjacent true transfer or its adjoint. At the two ends use the initial source or terminal force prediction. Their input norms are bounded by $B_D$ and $12\beta$ since the other factors are contractions. As $1-W_s$ is an orthogonal projection the difference pairs **two** remainders from (20). The total price is at most $12\beta B_D\sum_{s\ {\rm junction}}\delta_s/(1-\delta_s)$.

For a band $I$ with endpoints $u,v$ put $G_I^\circ=\bigcap_{u<s<v}G_s$. In the centered input-output pairing for this band insert $1_{G_I^\circ}$ with the same joint density, with both endpoints projected by $W$. Equivalently the modified band operator is
$$
 A_I f=W_v\,\mathsf{cen}_v E_\mu[1_{G_I^\circ} (W_u f)(Y_u)\mid Y_v].
$$
Here $\mathsf{cen}_v$ subtracts the marginal mean. The operator is a contraction. Conditioning on both endpoints and using (19) gives
$$
 \|A_I-W_v T_I W_u\|\le\sum_{u<s<v}\delta_s .                    \tag{21}
$$
Indeed the omitted pairing is bounded by this sum times $E_\mu[|f'(Y_u)||g'(Y_v)|]$ for the projected inputs, then use Cauchy. This is uniform over unit vectors. There is no division by an unrecorded posterior success probability. The indicators are inserted in an integral for error estimation, with the original normalizers retained. The projected product is an auxiliary signed expression. It is not a claim that differently conditioned histories have the original predictive law.

Let $D_{\rm reg}$ be the resulting contraction, with the original initial and terminal predictions. Duplicate junction projections agree with a single one because $W_s^2=W_s$. The two telescopings, first the junctions and then the interiors, give
$$
 |D-D_{\rm reg}|\le12\beta B_D\,\frac{\Xi}{1-\Xi}.             \tag{22}
$$
Thus all band interiors and all band endpoints can be restricted at once. An estimate only on the probability under the original field, before pinning, would not have proved (20) or (21).

### Which low modes still transmit

Use the centered gauge-invariant tangential spaces. The good-patch indicators are invariant by simultaneous conjugation of the two square holonomies at their vertex. Each $A_I$ is compact, since the endpoint density ratio to the product of endpoint marginals is bounded at each fixed finite volume and so is its indicator-restricted kernel. Let $P_I$ be the input spectral projection of $A_I^* A_I$ on $(1/4,1]$. Use $A_I(P_I+\zeta(1-P_I))$ in the product, keeping the initial and terminal predictions. Its norm is at most one for $|\zeta|\le2$ by orthogonality of the images. Define $D_{\rm slow}$ by keeping the coefficients of degrees $0$ through $l_*-1$ in the resulting scalar or three-vector polynomial. These coefficients are computed **with the signed input**. Equations (9) and (22), using the coefficient argument of (9) on this new product, yield
$$
 |D-D_{\rm slow}|\le 12\beta B_D
 \left[\frac{\Xi}{1-\Xi}+2^{1-l_*}\right].                    \tag{23}
$$
The masks are independent of $z$ as events on the raw field. Their finite-volume integral kernels are measurable, and the projection measurability argument of §4 applies. Equation (13) also holds with $D_{\rm slow}$ in place of $D_*$ after adding $\Xi/(1-\Xi)$ in the brackets.

This last restriction has a necessary **two-ended** spectral property. For a unit input $f$ in the range of $P_I$ we have $W_u f=f$, $\|A_I f\|\ge1/2$, hence $\|T_I f\|\ge1/2-\Xi$ by (21). For a unit output in the corresponding left singular space the same holds for $T_I^*$ by reversal. Apply (8) from the appropriate end of the same band. If $S'_I$ is the spectral projection of $H_I$ on $(0,7/c_m]$, then
$$
 \|S'_I J f\|^2\ \ge\
 \frac{8(1/2-\Xi)^2-1}{7}.                                   \tag{24}
$$
Indeed on its complement $K_I\le1/8$ in the centered space. The lower bound tends to $1/7$. In the reverse direction $J$ lifts the terminal tangent into the band. The reverse proof uses the same internal layers in the reverse order. In particular a mode invisible to the tangential data cannot by itself furnish such a pair. These necessary conditions on the surviving terms use the actual weighted marginal on both sides. Equations (17) and (24) do not imply that those terms are small.

## 9. Same trial, localized denominator and numerical budget

Keep the degree $l$ of CG418 (14), the two cavity normalizers and the common polynomial $\widetilde H=\tilde a^2\tilde b$ in the cavity convention. The ratios in (1) were computed with the full action. The common held factor cancels from them only after differentiating the three masses consistently. As in CG418 (12)–(13) take $\varepsilon=R^{-16}/[10^6(1+\beta)(1+A_X)]$ and $p_{\rm Tay}=\lceil48e\beta+\log_2(4/\varepsilon)+2\rceil$ in the cavity exponential alone. The source vector error for $\widetilde J_D/\widetilde H$ relative to (1) is $e_f=R^{-16}$. For any permitted nonzero test square put
$$
 Z_\phi=\int\phi^2\widetilde H^2\,dz,\qquad
 d\rho_\phi=\phi^2\widetilde H^2\,dz/Z_\phi,\qquad
 s_{D,i}=\sup_\phi\left(E_{\rho_\phi}|D_{{\rm slow},i}|^2\right)^{1/2}.
$$
Here $dz$ is probability Haar. The same $h,e,z$ is used in every term, including the denominator. For example, by (22),
$$
 \int\phi^2\widetilde H^2 |D-D_{\rm reg}|^2\,dz
 \le \left(12\beta B_D\,\Xi/(1-\Xi)\right)^2 Z_\phi .           \tag{25}
$$
This proves the weighted error with **no lower bound on $Z_\phi$**. A null form is automatic. No averaging over a fresh predictive trial, or over a new independent argument, enters the estimate. For $C$ the matrix numerator still integrates
$$
 \phi^2\left(|\widetilde J_G|^2+|\widetilde J_L|^2
                     -2\widetilde J_G\cdot\widetilde J_L\right)
$$
also for $r_i\ge6R/5$. All masks, projections and coefficient extractions in (23) are identical linear operations on the two terms of $b_C$. The signed difference precedes the norm.

Set $\omega_i=(r_i-R)/R$, $R+1\le r_i\le2R$, and $S_*^2=\sum_i(\omega_i s_{L,i}^2+\omega_i^2 s_{C,i}^2)$. Write $\mathcal T$ for the corresponding weighted norm of the two optimal Gram prices in (51). By the triangle inequality in the original localized square and then in the weighted list, $N_p\le2304nR^4$ gives
$$
 \boxed{\displaystyle
 \mathcal T\le S_*+
 576\sqrt n\,\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}
       \left[\frac{\Xi}{1-\Xi}+2^{1-l_*}\right]
 +48\sqrt{2n}\,R^{-14}.}                                      \tag{26}
$$
Explicit valid prices for the two matrix comparisons are $s_{D,i}+12\beta B_D[\Xi/(1-\Xi)+2^{1-l_*}]+R^{-16}$ at every pivot. This is the square-root version of the [root 2941](Aperanton/WeightedWilsonGramComparisonOnTheSameTrial4D.lean) budget. The shell term alone, divided by $\sqrt n$, is bounded for $\Xi\le1/2$ by
$$
 1152\,n\beta R^3\left(4+512\sqrt2\, R^5\sum_j |c_{h_j}|^{-1}\right)
                e^{-c_0R^3}.                                \tag{27}
$$
Indeed $A_X\le1024 R^5\sum_j |c_{h_j}|^{-1}$. This is at most $e^{-c_0R^3/2}$ eventually for every fixed tuple on the stated schedule. The other band error uses $2^{1-l_*}\le 2R^{-40\log 2}$, so even multiplied by the displayed $\beta R^2 O_{n,h}(R^5)$ it is $o(R^{-14})$. In particular one can use $\mathcal T\le S_*+(48\sqrt2+1)\sqrt n R^{-14}$ eventually. The constants and rate are chosen before the tuple, with the onset allowed to depend on it.

**Unpaid part.** The required estimate is still $S_*^2\le K n$ with uniform $K$, or another upper bound for the original signed contraction at that price. What remains in (23) consists only of terms that pass through the finite-dimensional singular spaces at more than half the bands, with (17) on the included tangents and (24) at both ends of each such band. This description is necessary for the retained terms. It supplies no bound on their total or even their ranks as $R$ grows. A sufficient per-pivot allocation is $s_{L,i}\le J_L/R^2$ and $s_{C,i}\le J_C/R^2$, giving $K=2304(J_L^2+J_C^2)$. For a prescribed Gram price $C n$ one needs $S_*/\sqrt n$ at most $\sqrt C$ minus the two explicit errors in (26) divided by $\sqrt n$. For exact features the transfer back to the physical compensator uses CG418 (22),(52),
$$
 V_\epsilon\le\frac{\pi^2}{8}
 \left(\frac{\mathcal T}{1-\tau_{\rm loc}}+48\sqrt{2n}R^{-14}\right)^2 .
$$

### Endpoint cuts and history event

Do the physical moving cuts only after the preceding uncut comparison. As in [the first note, §6](WilsonCurrentsThroughOneJointSeparatingLayer4D.md), use $k_c=\lfloor R/8\rfloor$, $v_c=6k_c^4$, $M_c\le n(4R+1)^4$, $T_c=48[(8+6\log50)/6+4]v_c/\beta$. Use the lower and upper charge thresholds $T_c,2T_c$. For the ordinary and tilted endpoint retentions $R_0,R_1$ at both trial and parent, the upper likelihood correction is
$$
 \log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h).
$$
The ordinary trial and parent site means become $(x-d_x)/(aR_0(h,z))$ and $(X_0-d_{X_0})/(A R_0(h))$ with the two deleted numerators. Their difference is taken before subtracting the corrected likelihood. The original periodic centers remain fixed. The inherited retention bounds $R_j\ge1-\eta_c$, $\eta_c=M_c e^{-3v_c}$, the band bound $4u e^{-3v_c}$ for $u\le1$ and speed 12 are the source inputs in (43)–(45). Add $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)\eta_c$ at the square-root compensator level. We have not imposed those indicators inside any uncut transfer.

The still needed history estimate must hold simultaneously for all signs at each placement with ordinary failure at most $C_{n,h,\delta}e^{-\gamma R}$. A per-sign estimate of that order would cost the factor $2^n$ in the prefactor. Add the ordinary lower-cube failure $M_c e^{-4v_c}$ once. Neither $\Xi$ nor any patch probability in (16)–(27) is charged to that event. There is no claim of (51), a Wilson persistence obstruction, a continuum limit or a mass gap here. The additional results on this page are paper proofs, with no additional Lean root.

## Check on a color sweep

For clarity, a separate estimate for a single sweep can be obtained without shifting any prediction through an adjacent redraw. It is weaker in $\beta$ than the elliptic method used for (8). Take the links of one intermediate layer, or any fixed subset of free links entirely missed by the core insertions, and a scalar smooth input $f$ depending on those links alone. Color by direction and parity of the sum of base coordinates. The side length is even. Every face has four distinct colors. For each of the eight colors in turn, redraw its selected links conditionally in the pinned law. Write $f'$ for the output. Then
$$
 E_\mu|\nabla f'|^2\le324\beta^2(\|f\|^2-\|f'\|^2).            \tag{28}
$$
Include all unpinned links in the gradient.

First, under a one-link tilt $e^{tU_1}$ on the unit three-sphere the covariance matrix of the four quaternion coordinates is bounded by $I/4$. For the normalizer $Z(t)$, integration of the polar density gives $Z(t)=\sum_{k\ge0}(t^2/4)^k/(k!(k+1)!)$ (expand the exponential and integrate the even powers against $(2/\pi)\sqrt{1-u^2}$). The transverse variance is $a(t)=Z'(t)/(t Z(t))$ by rotational symmetry of the log normalizer as a function of the tilt vector. It is the weighted mean of $1/[2(k+2)]$ with weights given by those series terms. It starts at $1/4$ and decreases, since the derivative in $\log(t^2)$ is the covariance of this decreasing sequence with $k$. The longitudinal variance is $a(t)+ta'(t)\le a(t)$, with continuity at zero. Rotation handles any staple direction.

At one color $B$, write $P_B$ for its conditional projection and $u$ for the current input. For $j$ outside $B$,
$$
 \nabla_j P_B u=P_B\nabla_j u+
               \mathrm{Cov}_B(u,\nabla_j\log\mu).
$$
The subscript denotes the normalized conditional product on $B$. Only faces containing both $j$ and a selected $i\in B$ contribute to the covariance. For each such face any unit directional derivative of its log factor at $j$ is a real linear functional of the quaternion at $i$ of norm at most $2\beta$. Thus the conditional vector covariance of this term has squared norm bounded by $\beta^2$ times the conditional second moment of the single-coordinate component $u_{B,i}=E_B[u\mid i]-P_B u$ by the preceding variance bound. Here the outside of $B$ is fixed throughout. The squared norms of these components sum to at most $\|u\|^2-\|P_Bu\|^2$ by orthogonality.

For a selected $j$ start counting just after its own update, when its derivative is zero. For an unselected $j$ start at the beginning with zero derivative. Subsequent projections contract the existing derivative in $L^2$. There are at most 18 added face-link incidences in total for $j$ across the remaining colors. Squaring their sum costs a factor 18. In the sum over $j$ each given $u_{B,i}$ is counted at most 18 times from the six faces at $i$ and the other three links per face. Summing the losses over colors proves (28). This check concerns a function supported on the swept links initially. For a general input, unselected initial derivatives cannot be omitted.
