# Periodic collar lifts and angular cutoff

Paper X, §2.2, lines 652–656, describes the annuli and attaching pairs of
pants. Section 2.4, lines 864–874, describes the satellite outer-cuff
gluing. The two modules prove results in lifted angle and signed-depth
coordinates for supplied collar maps.

[SatellitePeriodicRegularLiftExtension.lean](../ExoticS4/Paper/Manifold/SatellitePeriodicRegularLiftExtension.lean)

The theorem `exists_regularLift_extension` takes $0<a<c\le d<b<1$, an open
depth set $S\subseteq\mathbb R$ containing zero, and a map
$T\colon\mathbb R^2\to\mathbb R^2$ smooth on $(a,b)\times S$. For every
$x\in(a,b)$, it assumes $T(x,0)=(x,0)$ and $\partial_t T_2(x,0)>0$.
It gives a regular lift $F$ smooth on $\mathbb R\times S$, with
$F(x+1,t)=F(x,t)+(1,0)$ for $t\in S$, $F(x,0)=(x,0)$ and
$\partial_t F_2(x,0)>0$ for every $x$. It agrees with $T$ on $[c,d]\times S$.
At every real depth it is the identity when $\operatorname{fract}(x)\notin(a,b)$,
in particular when $|x-n|<\min(a,1-b)$ for an integer $n$. The construction
multiplies $T-\mathrm{id}$ by a smooth cutoff supported in $(a,b)$, equal
to one on $[c,d]$, and periodizes that displacement.

[SatelliteAngularCutoffJacobian.lean](../ExoticS4/Paper/Manifold/SatelliteAngularCutoffJacobian.lean)

The compression is $C(x,t)=T(x,k(x,t))+(0,c(t-k(x,t)))$. If $k$ is
differentiable at $p=(x,t)$ and $T$ at $(x,k(p))$, write $A=DT(x,k(p))$.
The angular derivative of the first component is $A_{11}+k_xA_{12}$ and
the Jacobian determinant is $c(A_{11}+k_xA_{12})+k_t(\det A-cA_{11})$.
For $k=t+\eta(x)(\kappa_a(t)-t)$, with $\kappa_a$ given by `compressedDepth`,
the lift agrees pointwise with $T$ when $\eta(x)=0$, and with the depth-only
compression when $\eta(x)=1$. It also agrees with $T$ when $a>0$ and
$2a\le |t|$. Differentiability of $\eta$ at $x$ gives
$k_x=\eta'(x)(\kappa_a(t)-t)$,
$k_t=(1-\eta(x))+\eta(x)\kappa_a'(t)$, and $|k_x|\le |\eta'(x)|\,|t|$.
The positivity theorem assumes $c>0$, differentiability of $\eta$ at $x$ and
$T$ at $(x,k(p))$, $0\le\eta(x)\le1$, $cA_{11}\le\det A$, and
$|\eta'(x)|\,|\kappa_a(t)-t|\,|A_{12}|<A_{11}$. It proves that both
the first component's angular partial and the Jacobian determinant of $C$
are positive at $p$.
