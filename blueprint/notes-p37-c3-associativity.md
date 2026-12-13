# C3 induced marked sewings and associativity

Worker p37-c3-associativity starts from merged
[#2071](https://github.com/kim-em/exotic-s4/pull/2071).
The assigned order is induced marked sewings on intermediate outputs,
associativity up to prefoam isomorphism, the rounded-Hom adapter, and the
remaining C3 requirements of [#2033](https://github.com/kim-em/exotic-s4/pull/2033).
Evaluation and BHPW (2.10) are excluded.

The first construction must track all still-unsewn intervals and circles
through regular and binding contraction. The orientation convention needs
an explicit check: `MarkedWebSewing.outputWeb` reflects the second input,
whereas common vertex flags in `MarkedWebSewing` have equal directions
before that reflection. An iterated construction must account for this
reflection when transporting the remaining common web.

No associativity theorem or rounded-Hom adapter is claimed at this stage.
