# C3 collared saddle and movie quotient

Worker `p139-c3-saddle-zip-quotient`, continuing the cup/cap construction
in PR #2219. This branch claims the collared saddle, then zip/unzip and
the disk-web local-relation comparison in steps 1–3 of the route audit
#2122. It targets main and must wait for #2219 to merge.

The first construction is a smooth regular level in the thickened disk
with exact chronological and radial product collars. Its defining
equation is `x*y = a(t)*b(x*x+y*y)`, where `b` is a nonnegative decreasing
smooth cutoff and `a` is constant near the two ends and linear near its
unique zero. The radial cutoff fixes the four side endpoints throughout
the movie. The single interior height critical point must be proved
from the differential of this equation before any local relation is used.

The remaining generators and quotient comparison are work in progress;
this note claims no completed embedded-foam equivalence or quotient law.
