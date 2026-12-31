# Low energy on three walls of a signed Wilson trial

27 December 2026. Here is an estimate on the **whole** wall which does not use the area in its contraction factor. It applies also to scalar modes on well aligned configurations. The price involves projections onto a low spectral interval for a weighted Laplacian on three walls. The projections use the original force and the original jointly signed insertion. In particular they are single-end quantities. There is a further restriction on this interval from a complete sweep of the actual conditional redraws. Neither argument supplies a small price for every projected input.

## 1. Common law

Use the geometry, pins, heads, normalization and cuts of [Two free walls §§1, 6](TwoFreeWallsOfThePinnedWilsonTrial4D.md) for CG418 (10)–(14), (43)–(45), (51), with RC327 and LF274. Fix an actual stopped prefix $h$ and one physical trial $z$ of a fresh residual link in its given isometric frame. Use all earlier data, no future survival, and integrate undisclosed variables even at incomplete records. Use the F112 and F123 transported differences with their original periodic ordinary means subtracted. With $H=\lfloor R/2\rfloor$ and $u_j=32R\epsilon_j/c_{h_j}$, use
$$
 X=(H+1)^4\sum_j u_j\psi_{h_j}(z_j),\quad
 S_0=\sum_j u_j\sum_{y\in z_j+[0,H]^4}\psi_{h_j}(y),\quad
 A_X=32(H+1)^4\sum_j |u_j|.
$$
Use the full pinned weight $w$ with all held factors and $(a,b,x)=\int w(1,e^{S_0},X)\,dU$, $(A_0,B_0,X_0)=\int (a,b,x)dz$. Incoming weights $w/A_0,we^{S_0}/B_0$ predict $a/A_0,b/B_0$. At the trial set $p=w/a$, $q=we^{S_0}/b$, $\mu=(p+q)dU/2$. Write
$$
 F=\nabla_z\log w-E_\mu\nabla_z\log w,\qquad
 b_L=2(q-p)/(p+q),\quad b_G=2p(X-x/a)/(p+q),\quad b_C=b_G-b_L .
$$
For $D=L,G,C$ we have $D=E_\mu[F b_D]$ by the normalized child derivatives. The inputs are centered in $\mu$. Use $\|F\|_2\le12\beta$, $\|b_D\|_2\le B_D$ with $B_L=2$, $B_G=A_X/\sqrt2$, $B_C=2+B_G$. The vector norm uses all three frame directions. The original test density $\rho_{i,\phi}=\phi^2\widetilde H_i^2\,dz/\int\phi^2\widetilde H_i^2\,dz$ is applied **after** these fixed-trial calculations.

Let $Y_s$ denote all the tangents of the wall at minimum sup radius $s$ in the separated boxes, $a_0=H+3\le s\le b_0=R-2$. Use the ordinary sigma fields of the indicated raw coordinates with all original pins imposed. A face spans at most one step and the factor $(1/a+e^{S_0}/b)/2$ lies on the inner side. Therefore $Y_s$ separates the two sides in $\mu$. For $a_0<s<b_0$, let $\mathcal C_s$ consist of the links with both endpoints in $[s-1,s+1]$, including both sets of normals. They have no pins. Let $\nu_s$ be their **actual marginal** in $\mu$. It is smooth and strictly positive against product Haar. There is no independent choice of boundary conditions on these three walls.

## 2. A resolvent on the central wall

Write $y=Y_s$, $c=\mathcal C_s\setminus Y_s$ for the complementary coordinates in the collar. Given all links other than $y$, the conditional density on $y$ is exactly
$$
 k_c(y)=\exp W(y,c)/\int\exp W(\cdot,c)\,dy,\qquad
 W=\beta\sum_{p:\,p\ {\rm meets}\ y}\operatorname{Re}\operatorname{tr} U_p .
$$
Here meeting means containing one of the links. This is also the law given just $c$. The displayed normalizer depends on $c$. The mixture, signs, trial and held data affect its averaging measure. If the cut indicators were included, this conditional identity would require a separate proof.

Use the round metric on each unit quaternion. At any configuration the mixed Hessian satisfies
$$
           \|\nabla_c\nabla_y W\|_{\rm op}\le36\beta .            \tag{1}
$$
For distinct links in a face, differentiation in unit directions inserts two matrices of operator norm one into the unitary product, with the appropriate left insertion and minus sign for an inverse. The absolute trace is at most two. Each link meets six faces and there are at most three other links per face. Thus the nonnegative matrix of block bounds, counting multiplicities, has row and column sums at most $36\beta$. Applying Cauchy with these entries proves (1). There is no norm of a vector of one bound per plaquette in (1).

Take $f=f(y)$, first smooth. Set $K_c=-\Delta_y-\nabla_y W\cdot\nabla_y$ and
$$
 t=(36\beta)^{-1},\qquad u=(I+tK_c)^{-1} f,\qquad
 d=\mathbb E_\mu\operatorname{Var}_{k_c} f .
$$
We use $\beta\ge1$. At each $c$ this is the positive self-adjoint weighted Laplacian, with energy $\int|\nabla_y u|^2 k_c\,dy$. The constant eigenfunction is fixed. For spectral value $r=t\lambda'$ the multipliers of the squared change and the scaled energy add to $(r^2+r)/(1+r)^2\le1$, zero at $r=0$. Integrating with the true marginal of $c$ gives
$$
         \|f-u\|_{\nu_s}^2+t\|\nabla_y u\|_{\nu_s}^2\le d.        \tag{2}
$$
The derivative in the neighboring variables is important. For any frame derivative $D$ there,
$$
        (I+tK_c)D u=t(D\nabla_y W)\cdot\nabla_y u .
$$
This differentiates the differential equation. The normalizer has no $y$ derivative. There is no assertion that conditional expectation commutes with $D$. For justification, on the compact product of spheres the smooth uniformly elliptic operator $I+tK_c$ has trivial kernel by its energy identity and a bounded inverse from $H^j$ to $H^{j+2}$ by elliptic regularity and the coercive form. In a fixed chart in $c$ the coefficients vary smoothly in these operator norms. The inverse identity $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$ gives the displayed derivative, for each finite system. No bound on the regularity constants is used in the ensuing estimates.

Apply the inverse at that same $c$, a contraction in $L^2(k_c)$, componentwise. Square, sum over the orthonormal frame in $c$, apply (1) **before** integrating, then integrate. This gives
$$
 \|\nabla_c u\|_{\nu_s}^2\le(36\beta t)^2\|\nabla_y u\|_{\nu_s}^2,\qquad
 \|f-u\|_{\nu_s}^2+\frac{\|\nabla_{\mathcal C_s}u\|_{\nu_s}^2}{72\beta}\le d . \tag{3}
$$
Smooth approximation in the marginal of $y$ and (3) on differences extend this to all $L^2$ inputs. In particular no frequency restriction, constant Haar-average condition, or bound on the coefficients in a separately chosen basis enters here.

## 3. The two steps and the exact low projection

Let $P_s$ be the spectral projection onto $(0,\lambda]$ of the positive weighted Laplacian for $\nu_s$ on **all** collar coordinates. Its energy is the ordinary product metric energy integrated against $\nu_s$. This is a finite-rank projection at each finite volume by compact ellipticity. No estimate on the rank is needed. For a centered $f(y)$, $u$ is centered too. The spectral bound $\|(1-P_s)u\|^2\le\|\nabla u\|^2/\lambda$, (3) and weighted Cauchy give
$$
              \|(1-P_s) f\|^2\le (1+72\beta/\lambda)d.           \tag{4}
$$
This includes all invariant scalar modes above the indicated interval. Invariance causes no extra Haar term. Free vertex actions on the collar preserve the marginal by change of variables in the full pinned law, including in both child normalizers. They act by product isometries and hence preserve the form and the spectral projection. One can equally use the full spectral projection throughout.

Let $A$ be a centered scalar or vector supported beyond these three walls on one side and put $f_r=E_\mu[A\mid Y_r]$. In the outer-to-inner direction write $f_+=f_{s+1}, f=f_s, f_-=f_{s-1}$. Reverse the signs of the steps for the other direction. Separation gives
$$
 E_\mu[A\mid\mathcal C_s]=f_+,\quad
 E_\mu[f_+\mid y]=f,\quad E_\mu[f\mid Y_{\rm exit}]=f_- ,
$$
where the exit is the last of the three walls in this order. These are identities under the same $\mu$. In particular the conditional variance $d$ in (2) is at most $\|f\|^2-\|f_-\|^2$, by predicting from all links other than $y$. Hence
$$
 \begin{aligned}
 \|(1-P_s)f_+\|^2
 &\le\left(\sqrt{\|f_+\|^2-\|f\|^2}
       +\sqrt{(1+72\beta/\lambda)(\|f\|^2-\|f_-\|^2)}\right)^2\\
 &\le(2+72\beta/\lambda)(\|f_+\|^2-\|f_-\|^2).
 \end{aligned}
$$
In particular, with $a=\lambda/(2\lambda+72\beta)$ in this section only,
$$
 \|f_-\|^2\le(1-a)\|f_+\|^2+a\,\mathcal B_s(A),\qquad
 \mathcal B_s(A)=\sum_{0<\lambda_j\le\lambda}
                    |E_\mu[A\psi_{s,j}]|^2 .                    \tag{5}
$$
Here $\psi_{s,j}$ are real orthonormal eigenfunctions in **the exact $\nu_s$**. The sum is precisely $\|P_s f_+\|^2$ by the collar conditional expectation identity. It takes an arbitrary basis of each whole eigenspace and depends only on the projection. At varying trial points the smooth positive densities can be identified with Haar by multiplying by their square roots, a unitary identification. The conjugated operator is the ordinary Laplacian plus a smooth potential depending continuously on the trial (the test weight is not part of the operator). Resolvent continuity by the inverse identity and bounded pointwise approximation of spectral interval indicators by continuous functions give measurable projections. Thus the basis need never be selected across different trials.

The first loss in (5) concerns the difference of the two consecutive forecasts. It does not replace their common law by a stationary wall law. In particular for the inner channel the projection cost of $C$ is exactly
$$
 \mathcal B_s(b_G)+\mathcal B_s(b_L)
     -2\sum_j E_\mu[b_G\psi_{s,j}] E_\mu[b_L\psi_{s,j}]           \tag{6}
$$
on that same interval and trial.

## 4. An additional bound on the low interval

Each unit vector $\psi$ in this spectral subspace has total collar energy at most $\lambda$. View it also in the full space by ignoring the other links. For **every** link $l$ of the collar let $Q_l$ be conditional expectation given all the other links in the full pinned law $\mu$. Then
$$
 \sum_{l\in\mathcal C_s}\|(I-Q_l)\psi\|^2\le\lambda/2.           \tag{7}
$$
To prove this, even on the end walls where the marginal is complicated, condition in the full law. The one-link density is proportional to $e^{t_l x_1}$ in a rotated frame of the sphere, with $0\le t_l\le12\beta$, since all its incident faces are Wilson faces and the core and pins are absent. In polar angle $\theta$ from the field, the remaining direction is uniform on $S^2$ and the radial density is proportional to $e^{-V}$ with $V=-2\log\sin\theta-t_l\cos\theta$. The radial curvature $V''=2/\sin^2\theta+t_l\cos\theta$ need not be positive. The following direct bound handles the back of the sphere.

For the radial mean with its constant subtracted, say $g$, solve $h'-V'h=g$ by taking $h=e^V\int_0^\theta ge^{-V}$. Then $h$ vanishes linearly at both ends. With $v=he^{-V/2}$ integration by parts gives
$$
 \int g^2 e^{-V}
  =\int \left[(v')^2+\left(\frac{(V')^2}4+\frac{V''}2\right)v^2\right],\quad
 \frac{(V')^2}4+\frac{V''}2
  =1+\left(t_l\sin\theta/2-\cot\theta/2\right)^2
                   +\tfrac74\cot^2\theta .
$$
The interval Dirichlet inequality gives a second unit from $\int(v')^2$. Thus $\int h^2e^{-V}\le\int g^2e^{-V}/2$. Now $\int g^2e^{-V}=-\int g'h e^{-V}$ proves the radial Poincaré bound with constant $1/2$. The angular part has the same bound on the unit $S^2$, with the factor $1/\sin^2\theta\ge1$ in the full energy. Variance decomposition and Jensen for the radial derivative of the mean prove the one-link bound. Integrate it over the **actual** exterior and sum to prove (7).

In any deterministic ordering of the links, one sweep $U=Q_m\cdots Q_1$ satisfies $\|\psi-U\psi\|^2\le\lambda/2$. Indeed for any intermediate value $v$,
$$
       \|\psi-Q_l v\|^2=\|(I-Q_l)\psi\|^2+\|Q_l(\psi-v)\|^2.
$$
The same proof for $b$ complete sweeps with different orders bounds the squared change by $b\lambda/2$. No commutation or independence is used. The redraw operators may read variables outside the collar. Their outputs are compared in the full space. If $P$ denotes the orthogonal projection in that space onto the lifted low subspace, taking adjoints gives, for any centered input $A$,
$$
 \|P(A-U^* A)\|\le\sqrt{b\lambda/2}\,\|A\|.                     \tag{8}
$$
For example at the scale below $b=\lfloor\sqrt R\rfloor$ the squared factor tends to zero. This controls a difference. It leaves the retained prediction $P U^*A$ and the cross term $2\langle P U^* A,P(A-U^*A)\rangle$ in $\mathcal B_s(A)$. For an input wholly outside the collar each of these redraws fixes the input, demonstrating why (8) alone cannot remove the low scalar. We do not deduct a cost from the main estimate on the strength of (8).

## 5. Two ends, shell budget and signed squares

Put $m=\lfloor(b_0-a_0)/4\rfloor$, eventually at least $R/10$. From the outer end take centers $s_j=b_0-2j+1$, from the inner $s_j=a_0+2j-1$, for $1\le j\le m$. Take
$$
 \lambda=2^{17}\beta(\log R)/R,\qquad a_*=\frac{\lambda}{2\lambda+72\beta},\quad
 r=1-a_*,\quad
 H_A=\sum_{j=1}^m a_* r^{m-j}\mathcal B_{s_j}(A).
$$
Use the outer centers for $F$ and the inner centers for $b_D$. For vector $F$ sum the three components. The two-step loss at one center runs from the arrival wall to the exit wall. The next center starts exactly there. Hence the squared norm of the final prediction at either end is at most $r^m\|A\|^2+H_A$ by (5). In particular $H_A\le(1-r^m)\|A\|^2$. The centers, predictions and prices are chosen afresh at every actual pivot. There is no telescoping of losses across pivots.

For large $R$, $2\lambda\le72\beta$ and $ma_*\ge90\log R$, so $r^m\le R^{-90}$. This holds with any $\beta\ge1$, with the size of the spectral interval depending on $\beta$. The final two walls are either equal or separated by at most three steps. By separation the original covariance is the pairing of the two true endpoint predictions under their actual joint law. Cauchy gives
$$
 \begin{aligned}
 |D|^2 &\le (H_F+r^m(12\beta)^2)(H_{b_D}+r^m B_D^2)\\
       &\le H_F H_{b_D}+ 3 R^{-90} (12\beta B_D)^2.             \tag{9}
 \end{aligned}
$$
Thus a polynomially small term covers the unprojected part in this estimate without any area-dependent minorization. No sign has been lost **inside** $b_C$ or its projection (6). Cauchy can still lose cancellation between the two endpoints. Equation (9) can be used directly, without replacing any of the columns. For the localized retained predictions of [Two free walls (8)](TwoFreeWallsOfThePinnedWilsonTrial4D.md), add $e_D$ there to the square root of (9) by the triangle inequality. If one then returns from those predictions to the physical response one must add $e_D$ again. We use the direct bound below.

Use CG418 (13) with the original degree and Taylor tolerance $R^{-16}/[10^6(1+\beta)(1+A_X)]$. Set $U_D=\widetilde J_D/\widetilde H-D$ and $\widetilde J_G=\widetilde J_C+\widetilde J_L$, so $U_C=U_G-U_L$. The actual integrands after dividing the Gram numerators by the **same** $Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz$ and using $\rho_{i,\phi}$ are
$$
 \begin{aligned}
 L:\ &|L|^2+2\langle L,U_L\rangle+|U_L|^2,\\
 C:\ &|G|^2+|L|^2-2\langle G,L\rangle\\
     &+2\langle G,U_G\rangle-2\langle G,U_L\rangle
      -2\langle L,U_G\rangle+2\langle L,U_L\rangle
      +|U_G|^2+|U_L|^2-2\langle U_G,U_L\rangle .
 \end{aligned}                                                  \tag{10}
$$
Use $\widetilde H=\tilde a^2\tilde b$ unaltered. Equation (9) estimates the full first line of the $C$ expansion containing the CG418 (11) mixed current. For the cross and quadratic errors use $|U_C|\le R^{-16}$, likewise $|U_L|$. This includes every outer radius $r_i\ge6R/5$.

For $D=L,C$ take
$$
 p_{D,i}^2=\sup_\phi E_{\rho_{i,\phi}}[H_F H_{b_D}],\qquad
 E_D=12\sqrt3\,\beta B_D R^{-45}+R^{-16}.
$$
Then $\int\phi^2|\widetilde J_D|^2 dz\le(p_{D,i}+E_D)^2 Z_{i,\phi}$, trivially also for zero squares. This is a pair of matrix inequalities with explicit prices. With $\omega_i=(r_i-R)/R=(R+1-j(i))/R$ and $\mathcal P^2=\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2)$, the optimal weighted Gram norm satisfies
$$
 \begin{aligned}
 \mathcal T&\le\mathcal P+ E,\qquad
 E=48\sqrt n R^2\sqrt{E_L^2+E_C^2}
            \le(48\sqrt2+1)\sqrt n R^{-14},\\
 \mathcal T^2&\le\mathcal P^2+2\mathcal P E+E^2
                         \le\mathcal P^2+nR^{-6}.              \tag{11}
 \end{aligned}
$$
Indeed $N_p\le2304nR^4$, $\omega_i\in[0,1]$, $\beta=O_\delta(\log R)$ and $A_X=O_{n,h}(R^5)$ eventually. Use $\mathcal P\le576\sqrt n\,\beta R^2\sqrt{B_L^2+B_C^2}$ for the numerical cross cost. The history, normalization and optimizing square can differ at each pivot. This is an upper comparison only.

Fix the head constants, target $C_*$ and $\gamma>0$ before choosing the ordered repeated tuple and $\delta$. With tuple-dependent onset, the unproved sufficient input is $\mathcal P^2\le (C_*-R^{-6})n$ for all signs at the stopped prefixes off one ordinary event per placement of mass $\le C_{n,h,\delta}e^{-\gamma R}$. One may pay $2^n$ in the prefactor for separate signs. Unlike the original signed cross covariance, each $\mathcal B_s(A)$ is an autocorrelation on a fixed three-wall spectral interval. Its value can be large even if the signed endpoint pairing vanishes. A single low mode with a large projection would require a more accurate signed estimate. Neither a small projection nor such a large projection has been proved.

No exceptional histories are consumed by (1)–(11). Apply the endpoint cut correction of Two free walls §6 only after the estimate, keeping the four retention logs, the two corrected ordinary means and the likelihood subtraction. For $v_c=6\lfloor R/8\rfloor^4$ and $M_c\le n(4R+1)^4$, retain the single ordinary lower failure $M_c e^{-4v_c}$ and source square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48) M_c e^{-3v_c}$. The retention and moving-band bounds are source inputs. This finite calculation is at the endpoint, with no averaging over heat time and no assumption of a uniform spectral gap. It proves neither the required leading price in CG418 (51) nor a failure of persistence or a continuum assertion.
