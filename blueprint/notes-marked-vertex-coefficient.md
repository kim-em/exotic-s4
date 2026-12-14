# Marked vertex coefficients in the planar cut

Task 72 of the 14 December plan. X 4018–4053 specifies the marked ribbon-spine closure and its grading. X 4059–4119 uses the endpoint actions and the internal faces of the normalized edge bars.

For every tuple of end matchings, `Spine.circ_iff_pairOrbit` identifies the components of the interval-and-matching graph with the orbits of its two involutions. This includes states with arbitrary circle lengths, dots, and choices at the other ports. `Spine.closureCoefficient` is the sum of copies of the ground field indexed by `1, X` labels on the circles. `Spine.closureState_mem_degree` gives the grading with the bending shift. For the entire cut the shift is $\sum_e k_e/2$, where $k_e$ is the size of the bent boundary. The individual circles contribute $-1+2d$, with $d$ the number of dots on that circle.

The first missing geometric input is a simultaneous marked rounding of the closure strips and the two levels of strand intervals. It must give the actual rounded links for **every** end tuple and the actual signed surgery exteriors for **every** arrow in the dotted basis at a port. The rounding must identify the components with `Spine.ClosureCircles`, the cup and dot classes with `Spine.closureState`, and the reflected action with the reflected bending convention. The same marking must retain the other ports during each surgery, since the components reached by the surgery can run through several other ports.

Here is the Lean conclusion for the reduced vertex model. `D` is the tensor product of the incident matching categories, with the right actions read contravariantly by bending. For a tuple `a`, `Label a` is the type of Boolean labelings of the closure circles. `geom` is the coefficient obtained by signed evaluation of the actual vertex. `matching` is the independently defined coefficient with Frobenius surgery as its action. Its values are the appropriately shifted `Spine.closureCoefficient`. The comparison takes the geometric marked cups to the corresponding dotted states.

```lean
def markedVertexComparison {k : Type} [Field k] {D : DGCat k}
    (geom matching : D.LeftModule) (Label : D.Obj → Type)
    (cup : ∀ a, Label a → (geom.obj a).V)
    (state : ∀ a, Label a → (matching.obj a).V) : Prop :=
  ∃ φ : geom.Hom matching,
    (∀ a, Function.Bijective (φ.app a).f) ∧
      ∀ a d, (φ.app a).f (cup a d) = state a d
```

The naturality in `LeftModule.Hom` asks for equality on all port arrows, including tensors of actions. To construct this map by generators, first compare each marked closure against its complementary signed caps, then compare one dotted basis arrow at any port in the same exterior. The Frobenius evaluation of its ordered arc surgeries must agree in every complementary cap pairing. Tensor products of the independent port arrows span the morphisms of `D`. Their ordered composites therefore give the simultaneous comparison. If starting with unreduced geometric chains, the first step is a marked reduction compatible with the actions into this homological-degree-zero model.

The corresponding normalized-word lemma on the assembled cut `C` is the following equation. `zero` sends a formal basis word to the chain with undotted digons and weight-one arrows. `endState` inserts the undotted closure of the shortened bar. `internalState w e i` inserts the normalized product of the two arrows next to the deleted matching, retaining all vertex labels and all other letters. Both insertions are defined using the same marked coefficient comparison. Signs include the order of the edge suspensions.

```lean
def markedWordDifferential {k E : Type} [Field k] [Fintype E] [DecidableEq E]
    (S : PlanarHom.Spine E) (C : GComplex k)
    (zero : (S.Word →₀ k) →ₗ[k] C.V)
    (endState : S.Bars → C.V)
    (internalState : S.Word → E → ℕ → C.V)
    (endSign : S.Word → E × Bool → kˣ)
    (internalSign : S.Word → E → ℕ → kˣ) : Prop :=
  ∀ w : S.Word,
    C.d (zero (Finsupp.single w 1)) =
      (∑ p ∈ Finset.univ.filter (fun p : E × Bool => 2 ≤ (w.bar p.1).length),
        (endSign w p : k) • endState (S.endFace w.bar p)) +
      ∑ e, ∑ i ∈ (Finset.range (w.bar e).length).filter
          (fun i => 0 < i ∧ i + 1 < (w.bar e).length),
        (internalSign w e i : k) • internalState w e i
```

For `CutComplexModel.face_d`, project to the undotted four-interval circle with all remaining circles digons and all remaining letters of weight one. All internal faces retain digons. The coefficient of the selected end state is one before the bar sign, by the undotted merge. For `CutComplexTensorModel.cross_d`, restrict to track-respecting words and project to the product of adjacent flips in distinct tracks. End faces are excluded by the circle pattern. The internal product is the same normalized undotted basis arrow for either order of the two flips, by `matchingDisk_crossProduct_swapMid`. Linearity then extends both equalities from single words to all required chains.

The required rounding and reduction do not follow from `Spine`. The theorem `exists_spine_without_vertex_incidence` gives interval data in which the two ports of one edge must be assigned to the same vertex by any assignment respecting the intervals, contrary to the no-loop condition in X 4018 and 4093. This rules out deriving the geometric input by induction over the bare `Spine` fields. The actual cut must supply a vertex assignment, product collars, and the ordered signed closure strips. `MarkedBanks.Reading` takes the placement and differential compatibility as data. `Skein.ballEquiv` evaluates fillings of a given framed link. `MarkedMeridionalCut.unbend` uses a specified rounding for two matchings in one disk. Neither construction produces the simultaneous vertex rounding or its action on the geometric bank modules. The straight two-port comparisons through #2442 apply to their given markings.

The geometric module comparison, both projected differentials, the identification of the track subcomplex and its Alexander–Whitney and shuffle maps with the placed annular cuts, and the applications in tasks 67, 73 and 89 remain open. The actual determinant and symmetric-power retracts and the vacuum matrix units of X 1868–1961 also need task 70, including the marked determinant cancellation and the quotient by morphisms through the vacuum on the exceptional cable. The incidence obstruction concerns the Lean input and leaves the paper's geometric claim implicit at X 4030–4039 and 4059–4119 (PI-068).
