# Positive peripheral loops and upper-half-plane basing

Paper X, §3.1, lines 947–955, provides the four-plat and crossing-circle
setting of Figure 4. Section 3.2, lines 1034–1039, gives the strand
meridian and presentation conventions used in this application of the
punctured-plane comparison.

In `exists_upper_path_trans_rightPeripheral`, fix a puncture $c$ in
$\{0,1\}$ and a loop $m$ at $y$ in $\mathbb C\setminus\{0,1\}$. The theorem
has three hypotheses.

- The basepoint satisfies $\operatorname{Im}(y)\ge 0$.
- Every point of $m$ satisfies $|m(t)-c|<1$. Since $m$ avoids both
  punctures, it takes values in the open unit disk about $c$ with its
  center removed. The other puncture lies on the boundary of this disk.
- A loop $q$ in $\mathbb C\setminus\{c\}$ has the same complex
  coordinates as $m$ at every parameter. Its radial projection
  $t\mapsto(q(t)-c)/|q(t)-c|$ to the unit circle has degree $+1$.

The theorem gives a path $a$ from the standard basepoint $1/2$ to $y$
in the closed upper half-plane. The proof chooses it in the punctured disk. In
$\mathbb C\setminus\{0,1\}$ the standard counterclockwise circle of radius
$1/2$ about $c$ is homotopic relative to its basepoint to the concatenation
of $a$, then $m$, then the reverse of $a$. The circle and $m$ have the same
degree under radial projection. The projection induces an injection on
the fundamental group of the punctured disk, so the two loops agree after
the change of basepoint. [Lean statement and proof](../ExoticS4/Paper/Manifold/FourPlatCrossingPeripheralWinding.lean#L112)

For common basing, let $P\subseteq\mathbb C$ contain every point of
strictly positive imaginary part. Any two points of $P$ with
nonnegative imaginary part can be joined in
$P\cap\{z:\operatorname{Im}(z)\ge 0\}$ by `exists_path_im_nonneg`.
Given two paths in this same region with the same endpoints,
`homotopic_of_im_nonneg` gives a homotopy relative to the endpoints.
Consequently either path gives the same transport of a based loop between
those endpoints. Both assertions follow by contracting the closed upper
region of $P$ along straight segments to $\mathrm i$.
[Lean statements and proofs](../ExoticS4/Paper/Manifold/FourPlatCrossingPeripheralWinding.lean#L48)
