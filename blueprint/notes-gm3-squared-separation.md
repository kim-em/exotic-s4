# Squared separation and mixed branch incidence

F l.587–601 needs relative local comparisons for a family of embedded movies. For S8 §§3–5 the signed double chart has sheet interchange $(s,u)\mapsto(s,-u)$. In the quotient, $\xi=u^2\ge0$ is the separation coordinate. [T4](spikes/T4.md) explains the endpoint obstruction for fixed protected germs.

## Smooth data on the half-space

For a jointly smooth even function $g(p,u)$, put $H(p,\xi)=g(p,\sqrt{\xi})$. Its differential on $\xi>0$ is
$$
D H(p,\xi)(v,r)
 = D_p g(p,\sqrt{\xi})v + r\, B(p,\sqrt{\xi}),
\qquad
B(p,u)=\frac12\int_0^1 g_{uu}(p,tu)\,dt .
$$
In particular $B(p,0)=g_{uu}(p,0)/2$. The same formula for the differential holds *within* the closed half-space. Indeed the right side is continuous there, and the derivative-limit theorem for a convex open set applies. Both terms come from smooth even functions of $(p,u)$. Apply the same construction to this operator-valued function to iterate the argument in all parameter and separation variables. The diagonal limit is therefore compatible with all mixed derivatives, including when the coefficient perturbations are included among the variables $p$. [Lean half-space descent](../ExoticS4/Lib/Movie/FlagSquaredSeparation.lean).

The existing interface uses smooth germs across the boundary. A local smooth extension of the descended data follows mathematically by first cutting off on a smaller half-space neighborhood and applying Seeley's half-space extension theorem componentwise in finite dimension. Restrict the extension back to $\xi\ge0$. All its boundary derivatives there are determined by the closed-half-space derivatives. The Lean result here establishes that one-sided smoothness input. The extension and the passage from signed charts to the full [FlagBranchChart](../ExoticS4/Lib/Movie/FlagGeneric.lean) are still open in Lean. [Seeley, *Extension of $C^\infty$ Functions Defined in a Half Space*](https://doi.org/10.1090/S0002-9939-1964-0165392-8).

## The partial diagonal with one separate sheet

Work at a time-regular branch, in an adapted source chart admitting a regular projected scalar as its first coordinate. The actual projection is $P_s(x,y)=(x,f(s,x,y))$. The divided equation has an even implicit solution $(X(s,u),M(s,u))$ with $L_s=D_{(x,m)}G$ invertible. On the unordered chart let $\gamma(s,\xi)$ be the common projected point. Its inward tangent at the branch is
$$
W=\partial_\xi\gamma(s,0)
 = \bigl(\partial_\xi X,\ f_x\,\partial_\xi X+\tfrac12 f_{yy}\bigr).
$$
Here $f_y=0$ at the branch and the two signed graph first derivatives vanish at $u=0$. Thus $W\ne0$. If its first coordinate were zero and its second coordinate also vanished, then $f_{yy}=0$, contrary to the nonzero midpoint column of $L_s$.

Write the distinct third sheet as $Q(s,q)$ and impose $\mathcal I(s,\xi,q)=\gamma(s,\xi)-Q(s,q)=0$. At the boundary, transversality is invertibility of $A=D_{(s,q)}\mathcal I$. This gives an implicit curve $(s(\xi),q(\xi))$ through the boundary. Its inward derivative is $v=-A^{-1}W$. The MM8 time unfolding requires $v_s\ne0$, equivalently $s''(u)|_{u=0}=2v_s\ne0$ on the signed chart. Transversality alone does not imply it. gm3m's negative control uses the double projection $(0,u^2,u^2)$ and a depth-2 sheet with equation $y=s+t$. The resolved triple has $x=0,\ t=u^2,\ s=0$. The boundary incidence derivative in $(s,t,x)$ is invertible and the time unfolding vanishes. This is an extra hypothesis at [S8 l.158](spikes/S8.md#L158).

The missing slope is adjustable at this germ if at least one of the two clusters is active and the boundary incidence is transverse.

- **Active branch.** In a neighborhood of the branch, an ambient projected-coordinate displacement $\varepsilon B(P-\gamma(s,0))$ transports the entire double locus by the same affine map at each $s$. Use a compact cutoff equal to one near the branch and disjoint from the third sheet. It fixes $\gamma(s,0)$ and preserves $A$, while replacing $W$ by $W+\varepsilon BW$. Choose the linear map $B$ with $BW=A(1,0)$. Then the time slope changes by $-\varepsilon$.
- **Active separate sheet.** If $v_s=0$, then $v_q\ne0$ because $W\ne0$. Pick a source covector $\ell$ with $\ell(v_q)=1$. Prescribe a perturbation of $-\!Q$ fixing its boundary value and time derivative and adding $\varepsilon A(1,0)\ell$ to its sheet derivative. An ambient covector extending $\ell$ along the embedded slice and evaluated relative to the moving sheet center realizes this first jet, under a compact cutoff supported away from the branch. The new boundary derivative is $A(I+\varepsilon N)$ with $N(\sigma,\eta)=(\ell(\eta),0)$. Since $N^2=0$, its inverse is $(I-\varepsilon N)A^{-1}$. Hence the new time slope is again $-\varepsilon$.

Both perturbations can be arbitrarily small in $C^5$ and have spatial Lipschitz bound below one. They fix the closed protected collars and parameter bands if their support lies in the active space-time region. The third sheet is a distinct source point with a distinct ambient position by embeddedness, so the two cutoffs can separate the clusters. At a fully protected incidence the missing slope has to be supplied by the protected data or by an admissible choice of flag. This slope calculation is a local analytic step toward the exceptional model and does not classify its decorated boundary clips.

## Other incidence and height requirements

For distinct strata meeting protected data, first write the equality equations among the protected source points. Their projection values and differential jets cannot be changed by coefficients supported in the active region. Having one active source supplies the transverse differences involving that source; it cannot repair a rank deficit among two or more protected sources. After that protected block is transverse, independent active translations can supply the remaining differences, taking one protected source as the anchor. For distinct sheets, the Lean relative multisheet theorem chooses one small supported polynomial on a countable atlas, assuming the protected block is regular at its zeros. Nonnegativity makes the cutoff derivative vanish wherever its value vanishes. For multiple separated partial-diagonal clusters, the corresponding block test uses the common projected point of each resolved cluster in the equality equations. That case requires separate control through the implicit charts. [Lean relative multisheet incidence](../ExoticS4/Lib/Movie/ProjectionRelativeMultisheet.lean).

For height differences between two ordinary event sites, when all sheets at one site are active and disjoint from the other, a common ambient height translation on that site's sheets keeps its intra-site projected incidence and moves its height. The same operation at the second site controls the two heights independently. A protected sheet participating in a mixed event constrains its common value. In that case independent height shifts must be proved on the actual incidence tangent space, or required for the appropriate protected data. Simultaneous exceptional events require tests on joint configurations, in addition to the single-site results.

The compact diagonal-excision theorem can use these charts after generic rank and jet tests have been proved on a covering of the actual family and event loci are closed off the resolved diagonals. The local mixed calculation and the half-space derivative do not by themselves provide those hypotheses for arbitrary families.
