# Finite subcomplexes of rational comodules

For the finite-subcomplex assertion at X 4351–4352,
[`FiniteComoduleSubcomplex.lean`](../../ExoticS4/Lib/Annular/FiniteComoduleSubcomplex.lean)
chooses finite-dimensional subcomodules $W^i$ containing the specified vectors
in each specified degree (X 4346), with $W^i=0$ in every other degree. The
subcomodules $S^i=W^i+d^{i-1}(W^{i-1})$ are finite-dimensional and form a
subcomplex since $d^i d^{i-1}=0$. Its terms vanish outside the specified
degrees and their successors. The inclusion into the original cochain complex
is monomorphic, and its image in each degree contains the specified vectors.
This establishes the existence of the finite subcomplexes used in PI-072.
