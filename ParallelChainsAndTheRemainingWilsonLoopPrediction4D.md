# Parallel chains and the remaining loop prediction at one Wilson trial

27 December 2026. The signed response of CG418 admits a chain estimate at the original trial. The part transmitted conditionally along parallel links is smaller than any power of $R$ across $\lceil R^{3/5}\rceil$ steps on the specified two-loop schedule. This holds simultaneously on all nonconstant conditional components. There is a second estimate on the induced interaction between retained links. It localizes the log of each chain partition function, with all chain and child normalization costs included. The remaining loop prediction has only a weak bound.

## 1. Setup and the free gauges

Use [CG418](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53) (10), (11), (14), (51), [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53) and [LF274](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53). Keep the entire record at the stopped prefix, including paths, earlier boxes, tethers, ancillary gauges and already solved links. Keep the actual residual order and integrate every undisclosed variable, including in an incomplete first record. Use one fresh physical trial $z$ at this pivot in the same invariant Pauli frame. All estimates are before imposing the moving cuts.

Use [Parallel pairs §§1 and 8](PairwiseAngularCancellationInTheSignedWilsonShellTransfer4D.md) (P) and [Signed shell loss §§1 and 9](SignedShellLossAndCollectiveWilsonScalars4D.md) (H) for notation. In particular $u_j=32R\epsilon_j/c_{h_j}$, $H_0=\lfloor R/2\rfloor$,
$$
 X=(H_0+1)^4\sum_j u_j\psi_{h_j}(z_j),\quad
 S_0=\sum_j u_j\sum_{x\in z_j+[0,H_0]^4}\psi_{h_j}(x),\quad
 A_X=32(H_0+1)^4\sum_j|u_j|.
$$
Keep both F112 and F123 sites with electric face $01$, magnetic faces $12,23$ respectively, transported time difference and original ordinary periodic centers. With probability Haar references and all held factors in $w=w_h(z,U)$ use
$$
 (a,b,x)=\int w(1,e^{S_0},X)\,dU,\qquad
 (A_0,B_0,X_0)=\int(a,b,x)\,dz .
$$
Use incoming densities $w/A_0,we^{S_0}/B_0$, trial densities $a/A_0,b/B_0$, child densities $p=w/a,q=we^{S_0}/b$. The increments are $\ell=\log(b/a)-\log(B_0/A_0)$ and $x/a-X_0/A_0-\ell$. For each sign vector form $\mu=(p+q)dU/2$ only after the child normalizations. The joint weight for the calculation on any nonnull test is exactly
$$
 \rho_{i,\phi}(dz)\mu_{h,z}(dU),\qquad
 \rho_{i,\phi}(dz)=\frac{\phi^2\widetilde H_i^2\,dz}{Z_{i,\phi}},
 \quad Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz,\quad
 \widetilde H_i=\tilde a_i^2\tilde b_i .                         \tag{1}
$$
Fix $z$ for §§1–6. No subsequent normalization changes the weight in (1).

With $F_0=\nabla_z\log w-E_\mu\nabla_z\log w$, take $b_L=2(q-p)/(p+q)$, $b_G=2p(X-x/a)/(p+q)$ and $b_C=b_G-b_L$. Then $D=E_\mu[F_0 b_D]$, $D=L,G,C$, with $C=G-L$. The $L^2$ bounds are $12\beta$ for $F_0$ and $B_L=2,B_G=A_X/\sqrt2,B_C=2+B_G$ for the respective $b_D$. Use the full tangents $Y_s$ at minimum vertex sup radius $s$, $a_0=H_0+3\le s\le b_0=R-2$. A face has radial span at most one. Given $Y_s$ the two sides are conditionally independent, since the mixture multiplier $(1/a+e^{S_0}/b)/2$ lies in the core. Thus, for $a_0\le u<v\le b_0$,
$$
 D=E_\mu[f_v g_u],\qquad f_v=E_\mu[F_0\mid Y_v],\qquad
 g_u=E_\mu[b_D\mid Y_u].                                      \tag{2}
$$

Here is the gauge check used below. In a band $[u,v]$ we first use gauge changes on vertices at levels $u$ through $v$. These are free since the pinned bases are at radius at least $R+1$. The later local predictions can also read links one step beyond the band. Their endpoints are still at radii from $a_0-1$ to $b_0+1=R-1$, free of pin and trial endpoints. The raw coordinates use Haar, the Wilson factors are invariant, and the site and simultaneous tilt are invariant. Differentiation at the fixed trial commutes with these free vertex transformations. Thus the score, both insertions and their predictions on coordinate sets are invariant under these transformations. For predictions this follows by change of variables in numerator and denominator, since the coordinate sets are preserved by the action.

All the normal links from $u$ through $v$ inside the band form a forest. In a lifted box a vertex with an inward neighbor has a unique extreme coordinate and exactly one such neighbor. An outermost vertex of a cycle would need two. The separate lifted boxes exist by the spacing of H §1. Independently Haar rotating the free vertices gives product Haar on the edges of any such forest, by successively integrating a leaf. Consequently the conditional expectation of each centered invariant endpoint function on **just** that forest is zero. This holds at this prefix, including the separately normalized mixture at this trial.

More generally, on any retained graph of free vertices choose a spanning forest, gauge its links to one, and record the remaining chord links in the tree frames. For an invariant function of this graph the resulting expression depends only on the closed holonomies up to common conjugation in each component. To see this, use successive products on tree paths from the roots to construct the gauge. Changing a root frame conjugates every chord in its component. This gives the precise information still allowed under the pins. Products involving retained tangents and normals can contain such closed holonomies even when the normals alone are Haar. No conditioning on fixed tangents is made in the forest independence assertion.

## 2. The chains and their normalizers

In every box choose the direction-0 links on the negative 1-face with base coordinates in directions $0,2,3$ even and of absolute value at most $\lfloor(u-1)/2\rfloor$. Use the same offsets at every level $s=u,\ldots,v$, with coordinate 1 equal to $-s$. There are $M=n(2\lfloor(u-1)/4\rfloor+1)^3$ columns. In particular $nR^3/4096\le M\le 8nR^3$ eventually. Spacing two suffices since a face containing two 0-links has their bases differing by one perpendicular step. Only two consecutive links of the same column can share a face, and they share precisely one. Corners and all the remaining tangents stay in the held data. The argument also permits any other disjoint parallel columns with this incidence and the stated support exclusions.

Let $Z$ consist of all free coordinates except the column links, temporarily holding $Z$ fixed. Transport the endpoints of the links along the held normals to common frames down each column. This gives separate Haar isometries. In the transported coordinates $x_{js}$ the shared half traces are $x_{js}\cdot x_{j,s+1}$. The other faces containing a column link give $A_{js}\cdot x_{js}$ with $|A_{js}|\le4$ internally and $\le5$ at an end. Put
$$
 E_j=\sum_{s=u}^v A_{js}\cdot x_{js}
                 +\sum_{s=u}^{v-1}x_{js}\cdot x_{j,s+1},\qquad
 C_j(Z)=\int e^{2\beta E_j}\prod_{s=u}^v d\lambda(x_{js}) .
$$
Here $\lambda$ is Haar probability on the unit three-sphere. Write $w_{\rm off}(Z)$ for $w$ with all faces incident to columns omitted. Direct factorization gives
$$
 \begin{aligned}
 d\mu(\cdot\mid Z)&=\prod_j C_j(Z)^{-1} e^{2\beta E_j}
                                  \prod_s d\lambda(x_{js}),\\
 d\pi(Z)&=\tfrac12(1/a+e^{S_0}/b)\,w_{\rm off}(Z)
                         \prod_j C_j(Z)\,dZ .                    \tag{3}
 \end{aligned}
$$
In particular the fields in different chains can be correlated under $\pi$. They need only be fixed in the first line. Both separate children have that same first line. The densities in their second lines use $1/a$ or $e^{S_0}/b$ in place of the mixture. The factorization uses all the normals, also the two normals of each shared square. Neither the held law nor the chain law is a flat-wall replacement.

## 3. A two-copy estimate over three steps

Take a single column with $Z$ fixed. For two internal fields $A,B$ set
$$
 W_{A,B}(l,r)=\int
  \exp\{2\beta(l\cdot x+x\cdot y+y\cdot r+A\cdot x+B\cdot y)\}
                    \,d\lambda(x)d\lambda(y).
$$
The variables $l,r$ are unit endpoint links three steps apart. The law inside is the conditional Wilson law given those endpoints, after dividing by $W_{A,B}$. The rest of the chain integrates into endpoint factors only. We need the following ratio for $\beta\ge1$,
$$
 \frac{W_{A,B}(l,r) W_{A,B}(l',r')}
      {W_{A,B}(l,r')W_{A,B}(l',r)}
 \ \le\ \pi^4\beta^2 e^{6\beta+4}=\Gamma^2 .                   \tag{4}
$$
The two copies in the numerator are independent conditional draws in (3) with the **same** $Z$, at endpoints $(l,r)$ and $(l',r')$. In the denominator exchange the right endpoints. The inequality compares their partition functions. The integrations in the proof use the four reference Haar variables with the two Wilson exponentials as weights. There is no invariance claim for either normalized Gibbs density under the rotations.

### Geometry and energy

Write the two unit vectors at site $i=0,1,2,3$ as $a_i+d_i,a_i-d_i$, where $0,3$ are the endpoint pairs. Then
$$
 a_i\cdot d_i=0,\qquad |a_i|^2+|d_i|^2=1 .
$$
The sum of the two energies in parentheses in the definition of $W$ is
$$
 2\sum_{i=0}^2 (a_i\cdot a_{i+1}+d_i\cdot d_{i+1})
                    +2A\cdot a_1+2B\cdot a_2 .
$$
Keep $a_i$ fixed and replace $d_3$ by $-d_3$. We claim one can choose new $d_1^*,d_2^*$ of the prescribed lengths and in $a_i^\perp$ so that the loss in $\sum d_i\cdot d_{i+1}$ is at most $3/2$.

If $t=d_1\cdot d_2\le0$ reverse $d_2$ alone internally, for a loss $2t$. Otherwise write $w_i=d_i/|d_i|$. Choose a unit $b_1$ perpendicular to $a_1,a_2,w_1$ in dimension four. Project it orthogonally off $w_2$ and normalize to get $b_2$. Then $b_2\perp a_2,w_2$ and $b_1\cdot b_2=\sqrt{1-(b_1\cdot w_2)^2}\ge w_1\cdot w_2>0$. Use one common sign in
$$
 d_1^*=d_1/2\ \pm(\sqrt3/2)|d_1|b_1,\qquad
 d_2^*=-d_2/2\ \pm(\sqrt3/2)|d_2|b_2 .
$$
The two outer dot products average to half their original values. The middle product averages to at least $-t/4+3t/4=t/2$. Some choice has sum at least half the original sum, which is at most three before halving. All four updated unit constraints follow from the two orthogonality and length identities above. The loss in the **sum of energies** is at most three, hence in the exponent at most $6\beta$.

### Reference measure and cost of choosing the directions

The better sign and the preferred directions depend on the input. We do not change variables by that selection. The following averaged rotations preserve reference Haar exactly, and account for selecting a neighborhood of the good outputs.

Under $\lambda\otimes\lambda$ at an internal site, condition on $a_i$. The remaining $d_i$ is uniform at its prescribed radius in $a_i^\perp$ by simultaneous orthogonal invariance. One direct disintegration proof is to fix the dot product of the two unit vectors. The ordered orthonormal frame along their sum and difference then has the rotation-invariant frame law by transitivity, and that dot product determines their two lengths. Given its first axis the second is uniform on the perpendicular two-sphere. The degenerate cases $|a_i|=0,1$ have reference mass zero. At the two sites these conditional reference laws are independent given $a_1,a_2$.

Choose orthonormal frames in the perpendicular spaces as functions of the sums alone, for instance by ordered Gram–Schmidt with zero projections skipped. For each **fixed** pair of rotations in $\mathrm{SO}(3)^2$ in these frames, rotate $d_1,d_2$ separately and reconstruct $a_i\pm d_i$. This preserves the two product Haar-pair laws jointly by the preceding disintegration and preserves all lengths. Integrate these transformations against independent Haar rotations. For every incoming pair of directions the two images are now independent uniform directions in their spheres. This averaging, with $d_3$ reversed in the evaluated weight, integrates to exactly the denominator of (4).

For fixed incoming vectors restrict the two averaged rotations to caps of angular radius $\beta^{-1/2}$ about the preferred output directions above. Each has probability $(1-\cos(\beta^{-1/2}))/2\ge1/(\pi^2\beta)$. The conditional mean of each rotated vector on its cap is its preferred vector times $c=(1+\cos(\beta^{-1/2}))/2\ge1-1/(4\beta)$. Independence multiplies the middle product by $c^2$. Thus the mean sum of the three difference products loses at most
$$
 2(1-c)+(1-c^2)\le1/\beta
$$
in addition to the $3/2$ already paid. Jensen for the exponential shows that the averaged swapped weight is at least the incoming weight times $e^{-6\beta-4}/(\pi^4\beta^2)$. Integration gives (4). This proof pays for the adaptive comparison and does not require a Jacobian for the preferred choices themselves.

If the internal fields in the two copies were $(A,B)$ and $(A',B')$, the extra part of the energy depending on the differences would be $(A-A')\cdot d_1+(B-B')\cdot d_2$. Its loss is at most $2(|A-A'|+|B-B'|)$, including the cap averaging. For the analogous ratio with each copy keeping its own internal fields, multiply the bound in (4) by $\exp(4\beta(|A-A'|+|B-B'|))$. External endpoint factors would have to be retained too if they differed between copies. In the application the frames, all off-column links and the field coefficients are identical for the comparison at each $Z$. There are no different draws of $Z$ in (4). The conditional comparison is valid for $p$, for $q$ and for $\mu$ since their non-Wilson multipliers are constant on the chain.

## 4. Normalized contraction and arbitrary simultaneous support

A three-step conditional kernel in the direction from $l$ to $r$ has density
$$
 K(l,r)=\frac{W_{A,B}(l,r)h(r)}
                  {\int W_{A,B}(l,t)h(t)\,d\lambda(t)}
$$
where $h$ includes the field at $r$ and the exact integral of the remainder of the chain on that side. The field and message at $l$ cancel. The same construction holds in reverse. For any two input values, the ratio of the two output densities has maximum divided by minimum at most $\Gamma^2$, since both the row denominators and the fixed $h$ cancel in the cross ratio. If a density ratio lies in $[a,b]$ with mean one, total variation is bounded by $(1-a)(b-1)/(b-a)$ by the chord bound on the positive part above one, with the constant case automatic. Under $b/a\le\Gamma^2$ this is at most $(\Gamma-1)/(\Gamma+1)$, by first taking $b=\Gamma^2 a$ and then maximizing at $a=1/\Gamma$. Consequently in either direction the oscillation of a real input contracts by
$$
 \eta=\frac{\Gamma-1}{\Gamma+1},\qquad
 \Gamma=\pi^2\beta e^{3\beta+2}.
$$
The centered $L^2$ operator norm between the **true conditional endpoint marginals given $Z$** is at most $\eta$ too. The adjoint is the backward kernel by cancellation of the same joint density in the inner products. The compact positive operator $K^*K$ on the centered input has a continuous nonconstant real eigenfunction at its largest eigenvalue if positive. Apply the two oscillation estimates to that eigenfunction to bound its eigenvalue by $\eta^2$. Compactness and continuity here follow from the positive continuous joint density on the two spheres, also after integrating the ends. The complex norm has the same bound by applying it to real and imaginary parts.

For $m=v-u$ the chain property and groups of three steps give norm at most
$$
 \xi_m=\eta^{\lfloor m/3\rfloor}
          \le\exp[-\lfloor m/3\rfloor/\Gamma]                  \tag{5}
$$
on centered functions, allowing one or two leftover steps at norm one. In particular when $m=1$ or $2$ this formula charges the full signal. If desired, each individual leftover step has norm at most $\eta_1=(e^{4\beta}-1)/(e^{4\beta}+1)$ by the same proof with cross ratio $e^{8\beta}$ for a single dot product. There is no replacement of (5) by a long-chain estimate on short pieces.

Given $Z$, decompose functions of the outer column ends orthogonally by the coordinates of simultaneous dependence, projecting each coordinate either onto its true conditional marginal mean or onto its centered complement. Do likewise at the inner ends. The product formula (3) implies that the transfer matches only identical supports. On support $T$ the norm is at most $\xi_m^{|T|}$ by applying (5) with other coordinates fixed and integrating the squared norms successively. The coefficient functions of $Z$ can be arbitrary. In particular **all** nonempty supports together have norm at most $\xi_m$, with no power of the wall area. The empty support is not included in this bound.

For any $f(Y_v),g(Y_u)$, put
$$
 a_f=E_\mu[f\mid Z],\quad a_g=E_\mu[g\mid Z],\quad
 U_f=\|f\|^2-\|a_f\|_\pi^2,\quad U_g=\|g\|^2-\|a_g\|_\pi^2 .
$$
These predictions integrate the endpoint functions in one and the same conditional chain law (3). Tensorization, then Cauchy in $Z$, yields
$$
 \big|E_\mu[f g]-E_\pi[a_f a_g]\big|\le\xi_m\sqrt{U_f U_g}.
                                                                    \tag{6}
$$
The two other cross terms vanish by conditioning on $Z$. Write $T_I$ for the true wall transfer from $v$ to $u$, $H_I$ for the operator defined by the held pairing $E_\pi[a_f a_g]$. In particular $\|T_I-H_I\|\le\xi_m$. Since conditioning on $Z$ together with the inner column ends contains $Y_u$, (5)–(6) also give
$$
 (1-\xi_m^2) U_f\le\|f\|^2-\|T_I f\|^2 ,
 \qquad (1-\xi_m^2) U_g\le\|g\|^2-\|T_I^*g\|^2 .                \tag{7}
$$
Indeed the error of the finer prediction on the left is at least the stated fraction of its conditionally centered input variance. This uses the exact conditional product, without commuting a redraw and a prediction. For (2) the right sides sum in opposite directions over adjacent bands at the same trial to at most $(12\beta)^2,B_D^2$. These telescopes are internal to one pivot.

For the signed input the explicit inner prediction before taking the additional conditional mean is, with the wall marginal densities $p_u,q_u$,
$$
 g_{u,L}=2\frac{q_u-p_u}{p_u+q_u},\qquad
 g_{u,C}=2\frac{p_u(E_p[X\mid Y_u]-x/a)+p_u-q_u}{p_u+q_u}.       \tag{8}
$$
To obtain $a_g$ integrate (8) over the endpoint variables using (3). In general this does not equal $E[b_D\mid Z]$. In particular $Z$ itself contains the site variables. For $f_v$ first predict the force at $Y_v$ and then integrate the resulting function by (3).

## 5. The induced interaction on retained coordinates

We now give an estimate on the **held** part itself, separating long dependence in the induced weights from ordinary interactions of nearby retained links. For an integer $w_*\ge2$ put
$$
 \epsilon_* = e^{8\beta}\xi_{w_*-1}.
$$
A segment of one column of length at least $w_*$ with arbitrary positive endpoint weights has the following property. The density at one end for any two choices of the starting law at the other is within relative error $\epsilon_*$ when the forward transitions are identical. Indeed the final one-step density at a fixed value of the end has supremum over its starting point at most $e^{8\beta}$ times its infimum. This follows by comparing the one dot product and the one normalizer, even with an arbitrary common terminal weight. Apply the oscillation contraction (5) on the preceding steps to this density as a function of the penultimate link. The lower bound by its original infimum remains valid. This proves the stated relative estimate, also for point starting laws. An earlier exterior factor changes the starting marginal and leaves these forward transitions identical because the right message is unchanged. The reverse statement follows in the same manner.

### Endpoint predictions using only nearby fields

Take $v-u>2w_*$. In $a_f$ use just each column's end segment $[v-w_*,v]$ with the original fields and no weight from earlier links. In $a_g$ use $[u,u+w_*]$ in the reverse manner. Write $\bar a_f,\bar a_g$ for the resulting functions of $Z$. Each product endpoint density relative to the original one differs from one by at most
$$
 e_*=(1+\epsilon_*)^M-1.
$$
Here and below relative estimates can be taken in both directions, by interchanging the two choices of starting law. Cauchy in the original conditional end probabilities gives
$$
 \|\bar a_f-a_f\|_\pi\le e_*\|f\|,\qquad
 \|\bar a_g-a_g\|_\pi\le e_*\|g\| .                            \tag{9}
$$
Transport within either segment can start in its own frame. Any change of the original frame at its base is a common left and right isometry of the integrated coordinates. Thus no normals from the discarded part are read by this formula. The two functions now read only retained tangents of their walls and the fields and normals of their end segments, with the incident end staples included. They are invariant on those free graphs, hence functions of the chords in §1. Their other parameters are the fixed trial, history, signs and wall prediction functions. The latter use the original wall marginals of (2), before conditioning on the coordinates off the columns.

### Partition functions on overlapping segments

For column $j$ let $C_j[d,t]$ be its partition function using only links from $d$ through $t$, their original fields and the dot products wholly in that interval. Use one for an empty interval. Define for each $t$ the left endpoint $d_t=\max(u,t-1-w_*)$, and the weight
$$
 \bar C_j=\prod_{t=u}^{v}\frac{C_j[d_t,t]}{C_j[d_t,t-1]} .
$$
The exact telescoping product for $C_j$ uses $u$ instead of $d_t$ throughout. When $d_t>u$, the ratio at $t$ is the expectation at $t-1$ of the positive function
$$
            x\longmapsto \int e^{2\beta(A_{jt}\cdot y+x\cdot y)}d\lambda(y)
$$
under the shorter prefix. The two endpoint laws on $t-1$ differ only in the left message on a common interval of length $w_*$. The density comparison therefore applies to this expectation with no further field cost. For $d_t=u$ there is no error at all. This proves
$$
 \left|\log\prod_{j=1}^M\frac{\bar C_j}{C_j}\right|
             \le M(m+1)\log(1+\epsilon_*)=:\sigma_* .           \tag{10}
$$
This exhibits the remaining interaction explicitly as a sum of log ratios supported on at most $w_*+2$ consecutive column sites each, together with the links in their external staples. These functions use no longer transports by the frame argument in (9). They can overlap. No independence between these ratios is asserted.

In the held law (3) replace $\prod C_j$ by $\prod\bar C_j$ and divide by its new total mass. More precisely define
$$
 \nu(dZ)=\frac{(\prod_j\bar C_j/C_j)\,\pi(dZ)}
                  {E_\pi[\prod_j\bar C_j/C_j]} .
$$
Thus $e^{-2\sigma_*}\le d\nu/d\pi\le e^{2\sigma_*}$. This is a comparison of a held integral, with the original $a,b$ in $\pi$. It makes no changes to the likelihood, trial or signed insertions. Separately for $p$ and $q$ the corresponding partition integrals are between $e^{-\sigma_*}$ and $e^{\sigma_*}$ times $a$ and $b$, respectively, and the comparison after separate renormalization costs $e^{2\sigma_*}$ in either direction. One must not identify the newly normalized mixture with the mixture of separately changed probabilities.

Define $\bar H_I$ by pairing $\bar a_f,\bar a_g$ against $\nu$, **without** subtracting their new means. With the original two wall norms, (9)–(10) yield
$$
 \|\bar H_I-H_I\|\le
     2e_*+e_*^2+(e^{2\sigma_*}-1)(1+e_*)^2=:\tau_I.             \tag{11}
$$
Expand the two changes of endpoint functions, including their product, under $\pi$. Then apply the density bound to the full changed product. For use on the centered subspaces compress both ends of $\bar H_I$ by the original orthogonal centering projections, and denote the result by $\bar H_I^0$. This costs no more than (11), since $H_I$ preserves the true means. In particular this controls changes of all signed pairings and any nonzero shifted expectation. It does not replace the original centering in (8).

Equations (9)–(11) control the part of the held correlation generated by **long direct dependence along the integrated columns**. They leave the off-column Wilson factors, the nearby induced interactions and all correlations built by their successive use.

## 6. A bound on the remaining loop prediction

Here is a direct estimate on all directions of the original two-wall kernel, which also bounds the localized held pairing. Its loss still involves area. Consider the cut from radius $s-1$ to $s$ in the band and let $N_s=8n(2s-1)^3$ count its normal links. Each starts on one of the $8$ oriented faces of each inner box, with all three other coordinates from $-(s-1)$ to $s-1$. Orient these links from the inner to the outer wall. At fixed tangents, crossing plaquettes are edges of a graph on these normal links. Each crossing face contains exactly two normal links, since the inner vertices form a product of coordinate intervals in the unit square and there is at least one vertex on each side. Every normal belongs to six such faces. There are $3N_s$ factors. This count includes squares with just one inner vertex at a corner.

Within each oriented face of each box, choose a coordinate parallel to that face, and form all full lines of normals in that direction. The successive links of a line are joined by crossing squares. Those squares are the only edges with both ends in one line. A crossing between different oriented faces joins distinct lines even at a corner. The line forest has
$$
                 l_s=N_s-N_s/(2s-1)
$$
edges. Let $\mathcal K_s$ denote the product of all crossing weights integrated in the normals, at fixed tangents on the two sides. With $J(t)=\int\exp(t x_1)d\lambda(x)$,
$$
 J(2\beta)^{l_s}\le \mathcal K_s
       \le J(2\beta)^{l_s}\exp(2\beta(3N_s-l_s)).                \tag{12}
$$
For each selected square integration of one end against Haar at a fixed other end gives $J(2\beta)$, since the other transporters are fixed unit factors. Leaf integration therefore normalizes the line product exactly. Under the normalized line law different lines are independent and each individual normal has Haar marginal, again by integration towards it from both ends. Every remaining square has zero mean **trace** under this line law since its normals are in different lines. Jensen for the exponential of their sum proves the lower bound, and the maximum trace proves the upper. This use of the forest in the graph of crossing squares is distinct from the vertex-gauge forest of §1.

The conditional law on one tangential wall given the other has its opposite-side factors times $\mathcal K_s$, divided by their integral. By (12) it dominates the same opposite-side law with the crossing omitted and normalized, times
$$
 \alpha_s=\exp[-2\beta(2N_s+N_s/(2s-1))].
$$
Subtract this common component in the joint pairing with a centered function on the conditioning wall. The remainder has that wall's marginal scaled by $1-\alpha_s$ and has its other marginal dominated by the original one. Cauchy bounds the centered norm by $\sqrt{1-\alpha_s}$. Put $A_I=\prod_{u<s\le v}\sqrt{1-\alpha_s}$. The exact transfer satisfies $\|T_I\|_{\rm cen}\le A_I$.

For centered unit inputs in (6), $h=|E_\pi[a_f a_g]|$ obeys
$$
 h\le\sqrt{(1-U_f)(1-U_g)}\le1-\sqrt{U_fU_g},\quad
 h\le A_I+\xi_m\sqrt{U_fU_g}.
$$
Consequently the retained projections satisfy
$$
 \|H_I\|_{\rm cen}\le 1-\frac{1-A_I}{1+\xi_m},\qquad
 \|\bar H_I^0\|\le1-\frac{1-A_I}{1+\xi_m}+\tau_I .              \tag{13}
$$
The argument includes the invariant loop functions and arbitrary collective directions. For complex functions use a conjugate on the second factor and take absolute values. It makes no assumption that large coefficients on several retained links are uncorrelated.

## 7. Shell accounting and the two matrices

Use the finite bounds (5)–(13) at any $\beta\ge1$ with the indicated lengths. For the next powers use the two-loop Wilson specialization of H §5,
$$
 \beta=\frac{11}{6\pi^2}\log R+O_\delta(1+\log\log R).
$$
Put $w_*=\lceil R^{3/5}\rceil$. Since $3\cdot11/(6\pi^2)<3/5-1/32$, eventually $\lfloor(w_*-1)/3\rfloor/\Gamma\ge R^{1/32}$. This proves
$$
 \xi_{w_*-1}\le e^{-R^{1/32}},\qquad
 \epsilon_*\le e^{8\beta-R^{1/32}} .                           \tag{14}
$$
For a schedule giving only $\Theta_\delta(\log R)$ the numerical exponent check would have to be redone. No unknown constant in that notation is used to deduce (14).

Partition the $L_0=b_0-a_0$ steps into $q_*=\lfloor L_0/(4w_*)\rfloor$ consecutive bands, distributing the remainder evenly. Eventually $q_*\ge1$ and $4w_*\le m\le8w_*$ for every band. The bands can choose their own columns. There is no need for the various $Z$'s to be the same. In particular the predictions are composed through the true centered wall marginals at the junctions. Combining (6), (11) and contractivity of the true transfers, the cost of replacing all $T_I$ by $\bar H_I^0$ is at most
$$
 \begin{aligned}
 b_*&=\prod_I(1+\tau_I+\xi_{|I|})-1\\
    &\le\exp(200nR^5 e^{8\beta-R^{1/32}})-1\le R^{-50}
 \end{aligned}                                                  \tag{15}
$$
eventually. In detail $1+\tau_I=e^{2\sigma_*}(1+\epsilon_*)^{2M}$, $M\le8nR^3$, $|I|\le R$ and $q_*\le R$. Bound the log by $2M(|I|+2)\epsilon_*+\xi_{|I|}$ per band. Expanding the product covers every subset of errors, including neighboring bands. This is independent of the optional telescope (7). No loss is charged to two bands or to other pivots.

Take $D'$ to be the pairing of $f_{b_0}$ transferred inward by these localized held operators with $g_{a_0}$. Then
$$
 |D-D'|\le12\beta B_D b_*,
 \qquad |D'|\le12\beta B_D
       \prod_I\left[1-\frac{1-A_I}{1+\xi_{|I|}}+\tau_I\right].   \tag{16}
$$
This is a bound for the original score, with every band including both end neighborhoods. No long chain is substituted for a step at an incomplete record. The long bands exist between the common inner and outer radii for all the source pivots. All conditional expectations and localized weights are measurable in the trial by their finite integrals of continuous positive densities, with the column geometry chosen deterministically.

Retain the CG418 degree $l$, cavity tolerance $R^{-16}/[10^6(1+\beta)(1+A_X)]$ and associated cutoff in P §8. At the same trial and signs the very same linear operators act on the three insertions, giving $C'=G'-L'$. Set $u_D=\widetilde J_D/\widetilde H-D'$, $\widetilde J_G=\widetilde J_C+\widetilde J_L$. Under (1) with all three frame components, the normalized numerators divided by $Z_{i,\phi}$ are
$$
 \begin{aligned}
 L:\ &\|L'\|^2+2\langle L',u_L\rangle+\|u_L\|^2,\\
 C:\ &\|G'\|^2+\|L'\|^2-2\langle G',L'\rangle\\
   &+2\langle G',u_G\rangle-2\langle G',u_L\rangle
       -2\langle L',u_G\rangle+2\langle L',u_L\rangle\\
   &+\|u_G\|^2+\|u_L\|^2-2\langle u_G,u_L\rangle .
 \end{aligned}                                                  \tag{17}
$$
Here $u_C=u_G-u_L$. This includes the mixed current at every outer radius $r_i\ge6R/5$. The errors include the full change of the partition coupling, both conditional predictions, the omitted simultaneous sectors and the CG418 (13) Taylor errors. By (16) and (13) of CG418, for $D=L,C$ their norms are at most $E_D=12\beta B_D b_*+R^{-16}$. No additional Haar correction is needed for the chain bound. If one splits $u_D$ further, the squared error is the sum of squares and twice every pairwise inner product, bounded by the square of the sum of the error norms.

Thus each of the two matrices at a given pivot has a valid price $p_{D,i}+E_D$ where $p_{D,i}=\sup_\phi\|D'_i\|_{\rho_{i,\phi}}$. Null squares are automatic. Write $\mathcal T$ for the optimum weighted Gram norm, and use
$$
 \omega_i=(r_i-R)/R=(R+1-j(i))/R,\qquad
 \mathcal P^2=\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2),
 \qquad B_*=\sqrt{4+(2+A_X/\sqrt2)^2}.
$$
Apply the reverse triangle inequality to each square and take both suprema in its own fiber. Then $N_p\le2304nR^4$ and $\omega_i\le1$ give
$$
 \begin{aligned}
 |\mathcal T-\mathcal P|&\le E_*=
 576\sqrt n\,\beta R^2 B_* b_*+48\sqrt{2n}R^{-14}
          \le (48\sqrt2+1)\sqrt n\,R^{-14},\\
 \mathcal P&\le576\sqrt n\,\beta R^2 B_* \max_{\rm pivots}
     \prod_I\left[1-\frac{1-A_I}{1+\xi_{|I|}}+\tau_I\right],\\
 |\mathcal T^2-\mathcal P^2|&\le2\mathcal P E_*+E_*^2\le nR^{-6}
 \end{aligned}                                                  \tag{18}
$$
eventually, with the empty list understood to have zero price. Indeed $B_*=O_{n,h}(R^5)$ and the product is at most $1+b_*$. The leading numerical constants precede $n$, the ordered repeated tuple and $\delta$. The onset may depend on them. Each summand can have a different past, trial denominator and optimizing polynomial. This is a deterministic accounting of the original residual list.

**Shortfall.** The product on the second line of (18) can approach one in this bound, because $\sum_s\alpha_s\to0$. Thus (13) still permits a remaining price of order $\sqrt n\,\beta R^2 B_*$. Already for the likelihood the factor $\beta R^2$ is too large. For a desired leading price $C_*n$ the missing sufficient budget is
$$
 \mathcal P/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}.
$$
The physical issue here is prediction through the retained loops with the off-column Wilson action and the overlapping short factors in (10). Long single-column propagation and long direct terms in the column partition weights have been bounded. Iterated short interactions can still carry an invariant scalar. There is no lower bound on the signed currents from this argument.

Fix $C_*,\gamma>0$ before the list. The budget must hold at the actual stopped records for all signs off one ordinary event per placement of mass at most $C_{n,h,\delta}e^{-\gamma R}$. Separate sign bounds would cost $2^n$ in that prefactor. Equations (14)–(18) remove no histories. At the endpoints use the original CG418 (43)–(45) retention and moving-band inputs. In particular add $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ to $\ell$, replace the site difference by $(x-d_x)/(a R_0(h,z))-(X_0-d_{X_0})/(A_0 R_0(h))$, and subtract the corrected likelihood with the same ordinary periodic centers. For $k_c=\lfloor R/8\rfloor$, $v_c=6k_c^4$, $M_c\le n(4R+1)^4$, retain the single lower failure $M_c e^{-4v_c}$ and square-root motion error $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$, using the source band bound $4u e^{-3v_c}$ at $u\le1$ and speed 12. The moving indicator has not been inserted in the chain law.

This is a finite-volume paper argument. The leading inequalities in (51) remain open. There is no Lean registration of the paper estimates or assertion about persistence, a continuum limit or a mass gap.
