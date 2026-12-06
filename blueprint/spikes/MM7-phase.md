# MM7 finite recuts: completed assembly and a raw sign obstruction

PR [339](https://github.com/kim-em/exotic-s4/pull/339) completes the algebraic chain assembly of the candidate cut data from [312](https://github.com/kim-em/exotic-s4/pull/312). It does **not** complete the sign-normalized geometric MM7 comparison. Both entries of the actual raw composite are **−1**, and the whole map is exactly minus identity. MM9's common three-crossing overlap is not constructed in this PR.

## Exact proved candidate

Keep `H1 = hole`, `H2 = MM7Recut.secondExterior`, `H3 = Bent.exterior false` and offsets `(0, 1, 1)` from the earlier blocker report. `MM7Chain.e2` checks all sixteen existing signed differential blocks. `MM7Assembly.e1` checks both returning-arc subdivisions against the actual source and target differentials. Their finite `WebRecut` programs construct the cylinders; no arbitrary foam or chain isomorphism is an input. The endpoint `e3` remains the previously proved equality cylinder.

`MovieMove.MM7.moving` is the actual composite

```
positiveCurlInclusion
  >> e1.iso.hom
  >> shiftCx(1).map (H2.map negativeCurlInclusion)
  >> (e2.offset 1).iso.hom
  >> shiftCx(1).map (H3.map antiparallelProjection)
  >> e3.hom.
```

`MM7Clip.moving_val` resolves this chain composite to its unique nonzero cube path. The entry calculation does not replace the clip by a same-site inverse pair.

The actual positive cup contributes `r_t⁻¹`. The negative cup vanishes on equal pigments and contributes `r_(not t)` on its surviving opposite-pigment state. The placed R2 correction contributes `chi(s = not t) * r_t⁻¹ * r_s`. Thus the only surviving initial-circle pigment is `t = not s`, and its total contribution is

```
r_(not s)^(-1) * r_s * r_(not s)^(-1) * r_s = -1,
```

using the defining opposite-square relation of `Pigments`. These are generated-foam matrix calculations, with both entries retained.

The Lean results are:

- `MM7.coefficient_neg_one`: both constant-pigment entries are −1.
- `MM7.moving_eq_minus_identity`: the complete #269 strand test proves exact minus identity, including the common quantum offset.
- `MM7.coefficient_ne_one` and `not_homotopic_identity`: over nontrivial `R` with invertible two, this raw candidate cannot be a +identity comparison, even up to chain homotopy.
- `MM7.phased_coefficient` and `required_phase`: if an independently justified normalization multiplies this raw clip by `c : k` and gives a +1 entry, then `algebraMap k R c = -1`. No such normalization is asserted or selected.

No primitive event map has been changed to force a positive test. No theorem claiming algebraic MM7 DONE or a positive movie certificate is introduced. The phase may only be resolved by an independent orientation/mirror/ETW dictionary, or by replacing this finite candidate after checking its actual geometry.

## Exact geometric contract

Import `ExoticS4.Lib.Gl2.Tangle.Movie.RecutRealization`. `ExoticS4.Movie.RecutRealization T D E n m r evaluate` takes the actual finite `r : CubeRecut K L`. Its fields require:

1. `source : K = (shiftCx n).obj D.diagram.complex`;
2. `target : L = (shiftCx m).obj E.diagram.complex`;
3. `geometry : AdditionalTemplate T B .planarIsotopy D E`;
4. `cylinder : Cx.Homotopic (evaluate geometry) r.iso.hom`.

The `LocalTemplates` implementation must retain an actual boundary-fixed framed planar path, independent protected blue end collars, unchanged exterior and full normal germs. The evaluator is supplied independently of `r`. A permutation, component/writhe ledger, or defining the evaluator to be `r.iso.hom` does not construct the missing geometry. Separate offsets allow e1's `(0,1)` normalization; exact equations handle written zero shifts without arbitrary endpoint isomorphisms. No instance or existence theorem is supplied. The handoff is recorded in both persistent gm1 mailboxes.

Positive recut realizations plus phase-one primitive identifications must not be used to claim +MM7 for this candidate: the checked composite is −Id. The actual oriented geometric identification remains open.

## Paper boundary

No contradiction in either paper is established. Bar-Natan text lines 1279–1290 asks for actual clip maps; Figure 12 is at lines 1298–1319. His argument at lines 1418–1427 explicitly concludes only a **±identity** comparison for MM6–MM9. The computed minus sign is compatible with that result. F lines 1272–1283 instead invokes the signed equivariant functor on mirrored diagrams, the framed writhe normalization, and the Koszul sign. The missing comparison of our raw shaded maps/cut data with that independent oriented signed convention cannot be inferred from the old coefficient-one target. F lines 1295–1302 still require the geometric bending/snake identifications.

All new data and proofs are free of `sorry`, custom axioms and `native_decide`. Geometric models, endpoint normalizations and cylinder comparisons remain explicit structure fields, not assumed true statements.
