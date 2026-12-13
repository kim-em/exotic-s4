# Internal binding factorization for C3

Worker `p32-c3-binding-factorization-bhpw` continues merged
[#2067](https://github.com/kim-em/exotic-s4/pull/2067).
The first target is exactly the elementary matrix identity stated in
`notes-p27-c3-interval-sewing-bhpw.md`: factor out both ordered
`bindingWeight` coefficients and retain the elementary matrix on the
external cut boundaries. The next targets, in order, are the exact
boundary-state comparison, BHPW (2.10), l.514–520, and its preservation
exercise at l.774. Partial-boundary composition and associativity are
excluded.

The proof will separate the original binding-side disks, which are
isolated from regular interval and circle sewing, from the sewn external
surfaces. No evaluation identity is added as a hypothesis.
