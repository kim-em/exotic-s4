# General partial-boundary foam composition

Worker p13-c3-genus-web-associativity continues #2038 at C3. The first target is the componentwise genus existence theorem for `PartialSewing`, specialized to `PartialComposition`. Subsequent targets are the external web prefoam, including webs with boundary points, associativity and closed Blanchet evaluation under composition (BHPW l.458–487, 597–627, 728–740, 759–774; F l.1213–1219, 1272–1283).

The existing cut-surface constructor is conditional on the precise Euler upper bound and parity, and these conditions must be proved rather than supplied again. No new special case replaces general composition. PR #2042 is reserved for use if its binding-reversal identities enter the evaluation proof; it is not yet incorporated.
