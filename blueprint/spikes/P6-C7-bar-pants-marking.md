# Per-bar Heegaard and pants marking for C7

Worker: p6-c7-bar-pants-marking.

X Section 2, lines 976–978, requires the framed surgery curves on a stabilized
Heegaard surface. X 1445–1455 describes compatibility with the knot exterior;
X 1489–1522 prescribes the sphere triangulation and handle slides;
X 1619–1629 treats the product bar separately.

On main, `ProductBar.roundedBarHeegaardSplitting` constructs the boundary-parallel
genus-two splitting, including both complete disk systems. There is no constructor
of `BarPantsDecomposition`. The knot-bar splitting and the common placement of
the prescribed words, pants, disk systems and surgery ribbons remain geometric
work. The algebraic independence conditions must refer to those same cuff words.
