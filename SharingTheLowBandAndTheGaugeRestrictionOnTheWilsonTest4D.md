# Sharing the low band and the gauge restriction on the Wilson test

27 December 2026. Paper result for [the conditional projection experiment](TwoActualConditionalProjectionsAndADelayedWilsonCurrent4D.md) at 074db58a9c. There is a cost that cannot be removed on the whole centered near-wall space. The cheaper test below restricts to the actual symmetries and can use a single direction of prediction.

## 1. Original pairing

Use the full [finite normalized strip](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19), for each prescribed placement, signs, fixed exterior if present, and $0\le u\le1$. Take $P=E_{\mu_u}[\cdot\mid Y_0]$, $K_i=d_i^*d_i$ at depth parity $i$, $b_0=8\beta>0$, $J=\frac12\sum_i b_0(b_0+K_i)^{-1}$ and $L=I-J$. The joint two-observation construction gives $J=\mathcal P\mathcal Q\mathcal P$ on $\operatorname{ran}\mathcal P$. Write $E_x=1_{[0,x]}(L)$. The far observation gives $h=E_u[T-P_uT\mid Y_w]$. Use all origins in $T$ with their own F112 or F123 signs and $32R/c_h$ multipliers, and on the mixed path also the **negative** crossing difference. The middle density uses both end integrals, then the global normalizer. The well-defined partial resolvents use their own conditional divisors as well.

For an arbitrary bounded $B$, $\|BE_x h\|\le\min(\|B\|\|E_xh\|,\|BE_x\|\|h\|)$. If $B=CL^\alpha$ and $h=L^\zeta W$ with nonnegative exponents, the price is at most $x^{\alpha+\zeta}\|C\|\|W\|$. Here $L^0=I$. These are bounded positive powers. Inverse powers below use only the positive spectrum, with domain given by square integrability of the inverse multiplier, and require orthogonality to the kernel. On the whole space $P$ does not factor with any positive power, since it preserves one. Even after global centering the norm of a candidate $C$ matters.

## 2. A quantitative cost on the centered space

At any allowed sufficiently late cutoff take a tangent link $e$ on the near wall. It can be chosen in one face of the cubical shell away from the corners, with distinct endpoints. The local vertex rotations at its initial point extend to the whole lattice, acting trivially at the prescribed exterior. No source or changed exterior term meets this vertex. The Wilson faces preserve their real parts under gauge conjugation and each link transformation preserves probability Haar. Thus the full law, the strip marginal and the near-wall marginal are invariant at this vertex. This is true even with all other signs and all origins present. It is a statement before conditioning on a disclosed value of $e$. In particular $q=U_e$ has the Haar distribution on the unit three-sphere.

The real test $v=2\operatorname{Re}q$ has mean zero and norm one by rotational symmetry. $Pv=v$. In the round metric the squared gradient is $4(1-(\operatorname{Re}q)^2)$ with mean three. By the form bound $\lambda/(b_0+\lambda)\le\lambda/b_0$ on each parity,
$$
             \langle v,Lv\rangle\le 3/(2b_0)=3/(16\beta).
$$
Consequently on the centered space,
$$
  \|PE_x\|^2=\|E_xP\|^2\ge (1-3/(16\beta x))_+,\qquad x>0 .             \tag{1}
$$
If $P=CL^\alpha$ there, then $v=L^\alpha C^*v$ and
$$
       \|C\|^2\ge\|L^{-\alpha}v\|^2
               \ge(16\beta/3)^{2\alpha}                              \tag{2}
$$
by Jensen for the scalar spectral probability. The kernel is just constants by positivity of both parity forms and connectedness. This proves failure of a uniform operator bound on **all** centered data at every $\alpha>0$ along growing $\beta$. It does not even give a positive lower bound from (1) at $x\asymp R^{-2}$.

## 3. Which tests survive

Average over the compact product of gauge rotations at all near-wall vertices, acting on all incident links, with the identity on the pinned exterior. The finite strip action is by round isometries in each link, preserving depth parities and the strip density. Thus the group averaging projection $A$ commutes with both partial forms and their resolvents, with $E_x$, and with $P$ by covariance of the near sigma field. All sources in the actual centered $h$ are invariant, and $Ah=h$. It follows that
$$
                    PE_x h=PAE_x Ah .
$$
The witness above satisfies $Av=0$. It therefore cannot disprove an estimate restricted to these projected forces. The same reduction holds for the centered second score and the distinct ordinary site-minus-sum observable. This projection is done **before** the clean and complementary flags. No commutation with an adaptive raw record or its stopping indicator is required or asserted.

## 4. A test costing only the direction actually seen

For each $u$ with $Ph\ne0$ put $v_u=Ph/\|Ph\|$. This is centered, gauge invariant, and a near test. For zero prediction charge zero. Let $s=\alpha+\zeta$, $p=\max(1,\lceil 2s\rceil)$, $k=\lfloor w/p\rfloor$, $M=2k+1$. Use the polynomial
$$
          f(x)=\left[\frac{U_{2k}(\sqrt x)}{M}\right]^p .
$$
Its degree is at most $w$, $f(1)=1$ and $|f(1-y)|\le\min(1,(M\sqrt y)^{-p})$. In particular $y^s|f(1-y)|\le M^{-2s}$ for $0\le y\le1$. Apply [the exact pairing](ChoosingTheBandForTheOriginalSignedWilsonWallPrediction4D.md#L5) to the uncut $h$, without asserting any finite range of its inverse powers. On the indicated domains,
$$
 \|Ph\|=|\langle v_u,f(J)h\rangle|
 \le M^{-2s}\|L^{-\alpha}v_u\|\ \|L^{-\zeta}h\| .                     \tag{3}
$$
This uses the actual arrival direction and the complete signed aggregate. One may also use a supremum over centered invariant near unit vectors in the first factor. A bandwise variant uses no inverse at all. For any partition of $(0,1]$ into intervals $I$ with left ends $d_I$, write $\Pi_I=1_I(L)$. Then
$$
 \|Ph\|\le\sum_I \min(1,(M\sqrt{d_I})^{-p})\,
                     \|\Pi_I v_u\|\,\|\Pi_I h\|
$$
with multiplier one at zero. This follows by orthogonality in the pairing, not after applying $P$. It can use the whole signed correlations in each interval instead of their Cauchy upper bounds. Measurability follows by bounded spectral cutoffs and monotone limits as in the band paper.

The quantitative sufficient price for the squared product integrated over $u$ is $O(n M^{4s})$, at fixed exponents before the tuple, uniformly in all prescribed data at fixed-tuple onset. For total exponent one this is $O(nR^4)$. Both inverse norms belong to the same $u$ inside the integral. Separate integrated second moments do not bound their integrated product. For fixed finite volume mere finiteness follows on this centered strip from comparison with product Haar, but its direct constant contains the global density ratio. Indeed a product variance inequality for the two parity blocks under Haar bounds the full variance by the sum of the expected conditional variances. Comparison of least squares multiplies this by at most $\max p/\min p$ in density $p$. Each conditional parity complement variance is bounded by the gradient energy times $\max p/(3\min p)$ by the unit three-sphere product Poincare inequality and the same least-squares comparison. Thus each resolvent loss controls its conditional complement by the scalar spectral theorem with lower factor $(1+b_0\max p/(3\min p))^{-1}$. This proof gives no physical-scale constant. In (3) an estimate of the unknown direction by the sought prediction size would also be circular.

For the original predictive row both linear terms still use $E_-[X1_G k(q)]/E_-k(q)-E_-[X1_G]$ with the original global $X=T-P_u T$. Screening replaces $X$ by $Ph$ before the algebra of the visits. The same bound for the six stopped lists is 24 times the integrated square in (3) after the separate buffered estimate, as [proved for the actual visits](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L144). Neither (2) nor the conditional estimate (3) prices the invariant scalar, the angle margin or the two exponential tails.
