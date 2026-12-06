VERDICT: PASS — one permitted exterior test makes the nine actual matching equations transverse. The first-jet Koszul complex has zero negative cohomology on that ordinary open.

### Quantifiers and equations

Use one color and fix the active data $c=c_{03},C=c_{12},h=h_{03},H=h_{12}$ over the field of definition $k$. The calculation works over any field of characteristic different from two where the specified pin or residue pin satisfies the test below. Proposition 3.2 supplies that nonvanishing for the generic conic and cover data, including the generic good reductions in Proposition 3.3. With the test inverted, the conclusion holds at every point of the matching locus over every field extension of $k$, for arbitrary further compatible ordinary tests, and in orders zero and one. The claim applies to the explicit affine presentation. Comparing it to the geometric projective handle actions is a separate input. [MatchedArcs.lean](../../ExoticS4/Paper/Handles/MatchedArcs.lean) · [U11](U11.md)

Use $(x,y)$ for the traces of the first framed pair, $(X,Y)$ for the second, and $(u,v,z)$ for the two traces and product trace of bar 45. Put
$$
\begin{aligned}
L &= 2+h(x^2+y^2+c^2-cxy-4),\\
M &= 2+H(X^2+Y^2+C^2-CXY-4),\\
W &= u^2+v^2+z^2-uvz-2,\qquad Z_* = 2z-uv .
\end{aligned}
$$
In the order of `MatchedArcs.equation`, with squared polygon variables $P_j$, the rows $F_0,\ldots,F_8$ are
$$
(x^2-P_0,\ y^2-P_1,\ L^2-P_0,\ X^2-P_2,\ Y^2-P_3,\ M^2-P_1,\ u^2-P_2,\ v^2-P_0,\ W^2-P_3).
$$
The two framing variables are independent units. The two omitted rows are the free cable coordinates minus $P_0,P_2$, respectively. Translation of each cable coefficient by its corresponding polygon coefficient makes those rows polynomial variables, so their Koszul factors resolve elimination. Ordinary denominators on the two legs restrict by the same substitution (X 6076–6089, 6138–6139, 6147–6152).

### A minor visible to the permitted denominators

Take the rows in order $0,1,3,4,6,7,8,5,2$ and columns in order $P_0,P_1,P_2,P_3,u,v,z,Y,y$. Subtract the corresponding polygon pivot row from each of the last five rows. Their new polynomial readings are $u^2-X^2,v^2-x^2,W^2-Y^2,M^2-y^2,L^2-x^2$. The top left block is $-I_4$. In the last five rows the first two columns of the $5\times5$ block give pivots $2u,2v$. The remaining square on $z,Y,y$ is upper triangular, with diagonal $2W Z_*,2M H(2Y-CX),2L h(2y-cx)$. The chosen minor is
$$
D=2^5 uvWML\,hH\,(2y-cx)(2Y-CX)Z_*.
$$
This polynomial identity holds on the ambient chart before imposing $F=0$.

For traces $a,b$ of a pair with product trace $s$ and inverse-product trace $s'$, write
$$
\tau(a,b,s)=abs=\frac{a^2 b^2+s^2-(s')^2}{2}.
$$
This is X (3.8), l.1275–1278 and l.6105–6109. The three potentially sign-sensitive factors have the exterior readings
$$
\begin{aligned}
(2y-cx)^2 &= 4y^2+c^2x^2-4\tau(x,y,c),\\
(2Y-CX)^2 &= 4Y^2+C^2X^2-4\tau(X,Y,C),\\
Z_*^2 &= 4z^2+u^2v^2-4\tau(u,v,z).
\end{aligned}
$$
Consequently $D^2$ is the product of these three readings and $2^{10}h^2H^2u^2v^2W^2M^2L^2$. Each factor uses squared exterior readings of the free pairs or exterior circles and fixed coefficients (X 1147–1152, 6048–6051, 6086–6089). This gives a single exterior test, whose pullback is $D^2$. It can be included in the exterior localization via `tests`. Its inverse gives $D^{-1}=D(D^2)^{-1}$. The test uses degree-zero coefficients throughout.

To check the pin, use the lift choices $u=X,v=x,L=x,M=y,W=Y$ of X 6111–6129. Those traces, $h,H$, and the meridian eigenvalue differences are nonzero at the generic pins (X 1103–1116, 1153–1159, 1166–1199). More explicitly, write $c=q+q^{-1},C=Q+Q^{-1}$, and let $T,U$ be the independent conic parameters of X 1166–1186, with complementary coordinates $b/T,B/U$. Then
$$
2y-cx=-q^{-1}T-q\,b/T,\qquad 2Y-CX=-Q^{-1}U-Q\,B/U.
$$
Both expressions are nonzero at the generic point, also over the generic odd residue conics. On the selected signs $Z_*^2=(X^2-4)(x^2-4)+4(Y-2)$. The $U^2$ coefficient on the right is $(x^2-4)$ times the square of the nonzero $U$ coefficient of $X$, so $Z_*^2\ne 0$ generically. This checks residue admissibility for the generic good reductions of X 1327–1335. A specialized pin must pass the same numerical test in its residue field. Rank nine uses this specified ordinary shrink. The parameter `tests` in the Lean presentation can be supplied without this test.

### The first-jet Koszul calculation

Let $R_0$ be the polynomial coordinate algebra of the 13-dimensional ambient space with $D^2$, the frames, and the other ordinary tests inverted, and let $A_0=R_0/(F_0,\ldots,F_8)$. Before imposing matching, the map with coordinates $(F_0,\ldots,F_8,x,X,\mathrm{frame}_{03},\mathrm{frame}_{12})$ has invertible Jacobian wherever $D^2$ is a unit. The Jacobian criterion makes it étale there. Thus the order-zero Koszul complex is the flat pullback of the Koszul complex on nine coordinate variables, followed by localization for the remaining tests. It resolves $A_0$.

Write $a^{[0]},a^{[1]}$ for the constant and linear coefficients of the 13 ambient coordinates. The nine linear coefficient equations are
$$
G_i=[t]F_i(a^{[0]}+t a^{[1]})=\sum_j(\partial_j F_i)(a^{[0]})a_j^{[1]} .
$$
Split the first-order variables into the nine chosen $p^{[1]}$ and the four remaining $r^{[1]}=(x^{[1]},X^{[1]},\mathrm{frame}_{03}^{[1]},\mathrm{frame}_{12}^{[1]})$. Then $G=J_{\rm piv}p^{[1]}+J_{\rm free}r^{[1]}$. The inverse change is $p^{[1]}=J_{\rm piv}^{-1}(G-J_{\rm free}r^{[1]})$ over $R_0$ itself. The adjugate uses only $D^{-1}$, already present. Equivalently, in the order-zero and order-one blocks the chosen $18\times18$ Jacobian minor is $D^2$.

Over $R_1=R_0[a^{[1]}]$, extend the exterior algebra on the nine degree $-1$ generators $e_i$, $de_i=F_i$, by nine generators $e_i^{[1]}$, $de_i^{[1]}=G_i$. In the new polynomial coordinates the added factors are the two-term complexes for multiplication by the independent variables $G_i$. They resolve their polynomial quotient over $R_0$. The order-zero complex is bounded free over $R_0$, so the tensor of the two complexes computes
$$
H^{j}K_{R_1}(F,G)=0\quad (j<0),\qquad
H^0K_{R_1}(F,G)=A_0[r^{[1]}].
$$
This is the pullback of the order-one match diagonal from the two polynomial copies of the match coefficients. Their coordinate differences resolve that diagonal, with the same assertion after flat localization. The elimination of the cable rows preserves this computation. This checks the input from X 6157–6163 needed at this order for X 6424–6445. The determinant, its exterior square factors, and the first-order coefficient formulas were also checked by exact symbolic polynomial expansion.

### Higher-order handoff and the domain claim

At order $m>1$, a new order-$m$ variable can occur only once in a term of the coefficient, with every other factor of order zero. The rest of that coefficient uses orders below $m$. The same pivot matrix therefore appears on each diagonal block. The order-one change of variables extends in increasing order using the single inverse $D(D^2)^{-1}$. The finite-order complexes map by including their coefficient variables and exterior generators. The arc complex uses their filtered union, where every element involves only finitely many orders and ordinary tests. Exactness of filtered colimits gives the passage for Koszul cohomology. The four first coefficients can be inverted afterward. The [uniform-order proof and graded comparison](S3-19-matched-arc-koszul-orders.md) use this same exterior test.

Smoothness and Koszul acyclicity on this open allow disconnected components. In the raw lifted presentation, $(u,z)\mapsto(-u,-z)$ leaves $W$, all nine squared equations, and the permitted squared exterior tests unchanged. At a chosen pin with $u=X\ne0$, this gives a second lifted point with $u=-X$. The classes $u-X$ and $u+X$ then have zero product, and each is nonzero by evaluation at one of the two points. Thus the unsplit lift presentation with exterior tests alone can have zero divisors even on the full-rank open. X 6113–6146 uses prescribed lifts to choose a chart, and X 6164–6170 uses geometric integrality of the resulting matched surface. Transferring that domain claim to Lean requires the lift choice or descent and an integrality proof for the resulting branch. The geometric handle comparison and the four differential claims on the specified geometric chart are also separate inputs. [PolygonTraceLocalization](../../ExoticS4/Paper/DetectionComparison.lean)

Rank and first-jet Koszul test **TRL 3 → 4** (explicit algebraic computation from the previously conditional U11 regularity input). The internally graded ordinary-ring construction of III.19 stays **TRL 5 → 5**. The enclosing C10 `traceLocalization` handoff stays **TRL 4 → 4**. [PLAN](../../PLAN.md) · [Admissions ledger](../admissions.md)
