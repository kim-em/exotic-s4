# GM.2: compact portions and boundary continuations

F l.587–598 and 698–713 need perturbations relative to boundary and cut collars.
`AmbientLift.exists_supportedAmbientExtension` now works for locally compact,
possibly noncompact boundaryless embedded sources. A compact neighborhood of the
source support is extended, and an ambient cutoff inside the corresponding open
embedding neighborhood keeps the extension correct on the entire source. No
closed-range or compact-source assumption remains for supported extension.
`exists_smallRelativeAmbientMorseOn` then produces an arbitrarily small ambient
Lipschitz increment which is Morse on any compact source portion, provided the
original height is Morse where that portion meets the protected exterior.

`CutMorse.exists_relativeEmbeddedMorseOn` realizes this increment on an ambient
neighborhood of the compact portion. Agreement only on the portion would not
preserve derivatives at its boundary: the proof first enlarges its ambient image
to a compact neighborhood, then uses isotopy extension there. The final height
therefore agrees with the constructed Morse height in the full source germ at
every portion point. The ambient diffeotopy has compact support and fixes every
point outside the allowed open perturbation region throughout time.

`RegularContinuation.exists_relativeFramedMorseOn` applies this to the actual
punctured carrier, viewed inside its existing regular continuation through its
boundary. That portion is compact whenever the original carrier is compact;
the full continued sheet need not be compact or closed. It proves Morse
nondegeneracy and finiteness of the critical points on this portion, transports
the whole original normal defining function and holes, and retains that defining
function exactly on the protected exterior. An open neighborhood of every fixed
boundary/cut collar must be excluded from the perturbation region. To retain
specified holes or labelled charts, their required neighborhoods must also be
excluded. No cap, label, half-space atlas, or replacement framing is constructed.

No new admitted theorem, data definition, axiom, or `native_decide` occurs in these
modules. This is a boundary/cut-piece adapter conditional on the supplied regular
continuation, compact portion, height direction, and protected height already
being Morse. `exists_regularContinuation` supplies the continuation from the
existing framed-germ conditions. Transverse/product heights on all desired
collars still need to be chosen. Distinct critical values, regular cut bands on
the compact portion, projection double/triple/branch strata, elementary event
models, regular product slabs, label straightening and the finite adapted movie
remain open. GM.0 owns the punctured carrier's half-space atlas; GM.1 owns the
framed event vocabulary; GM.3 owns families and changes of movies.

No new counterexample to the paper is found. F l.587–598 compresses the relative
genericity and straightening constructions, and l.698–713 requires compatible
collars/cuts. These remain proof obligations, not consequences of scalar Morse
approximation or the finiteness result above.
