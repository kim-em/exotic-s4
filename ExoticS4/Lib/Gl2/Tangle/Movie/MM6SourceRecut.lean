/- The common four-crossing MM6 source (F l.599–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import Mathlib.Logic.Equiv.Fintype

/-!
# Reassociation of the common MM6 source

The mixed and uniform R3 maps in ETW Lemma 4.12 (l.1900–1924) start
at the word `1+ 2- 1- 2-`, with two different parenthesizations. The
arc labels below retain the physical order of all four crossings.

The construction gives inverse matrices on the underlying graded finite
families, with the finite recuts and both degree calculations. Commutation
with the signed cube differentials is proved in `MM6SourceDifferential`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM6
open CategoryTheory ReidemeisterThree MovieTool

/-- Arc labels on the fully left-associated four-crossing source. -/
abbrev MixedSourceArcs := ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3

/-- Arc labels when the last three crossings lie in the uniform R3 disk. -/
abbrev UniformSourceArcs := Fin 3 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin 3)

/-- Reassociate the four sets of arc marks in their original crossing order. -/
def sourceLabels : MixedSourceArcs ≃ UniformSourceArcs where
  toFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr b)) => .inr (.inl (.inl b))
    | .inl (.inr c) => .inr (.inl (.inr c))
    | .inr d => .inr (.inr d)
  invFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl b)) => .inl (.inl (.inr b))
    | .inr (.inl (.inr c)) => .inl (.inr c)
    | .inr (.inr d) => .inr d
  left_inv
    | .inl (.inl (.inl _)) => rfl
    | .inl (.inl (.inr _)) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl (.inl _)) => rfl
    | .inr (.inl (.inr _)) => rfl
    | .inr (.inr _) => rfl

/-- The sixteen source resolutions in the mixed R3 parenthesization. -/
def mixedSourceWeb (a b c d : Bool) : Web (Fin 3) MixedSourceArcs :=
  stackWeb (stackWeb (stackWeb (smoothing true (!a)) (smoothing false b))
    (smoothing true c)) (smoothing false d)

/-- The same resolutions in the uniform R3 parenthesization. -/
def uniformSourceWeb (a b c d : Bool) : Web (Fin 3) UniformSourceArcs :=
  stackWeb (smoothing true (!a))
    (stackWeb (stackWeb (smoothing false b) (smoothing true c)) (smoothing false d))

private theorem viaEmbedding_eq_finite {C E : Type} [Fintype C] [DecidableEq E]
    (θ : Equiv.Perm C) (f : C ↪ E) :
    θ.viaEmbedding f = θ.viaFintypeEmbedding f :=
  Equiv.ext fun x => if h : x ∈ Set.range f then
    h.elim fun a ha => ha ▸ ((θ.viaEmbedding_apply f a).trans
      (θ.viaFintypeEmbedding_apply_image f a).symm)
    else (θ.viaEmbedding_apply_of_notMem f x h).trans
      (θ.viaFintypeEmbedding_apply_notMem_range f h).symm

/-- The successor permutations agree under the order-preserving arc relabelling. -/
theorem source_next (a b c d : Bool) (p : UniformSourceArcs) :
    ((mixedSourceWeb a b c d).relabel sourceLabels).next p =
      (uniformSourceWeb a b c d).next p := by
  simp only [mixedSourceWeb, uniformSourceWeb, stackWeb, Web.relabel, Web.tensor,
    Web.reglue, Web.reindex, viaEmbedding_eq_finite]
  decide +revert

/-- The reassociation preserves each of the three physical boundary cuts. -/
theorem source_out (a b c d : Bool) (p : Fin 3) :
    ((mixedSourceWeb a b c d).relabel sourceLabels).out p =
      (uniformSourceWeb a b c d).out p := by
  decide +revert

/-- Every source resolution has the same boundary-labelled web after reassociation. -/
theorem source_web (a b c d : Bool) :
    (mixedSourceWeb a b c d).relabel sourceLabels = uniformSourceWeb a b c d :=
  Web.ext (Equiv.ext (source_next a b c d)) (Function.Embedding.ext (source_out a b c d))

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The actual source diagram of the mixed or negative primitive R3 step. -/
def sourceDiagram (mixed : Bool) : Diagram P k (Fin 3) :=
  (tripleExterior mixed).plug
    (if mixed then R3Input.leftSigned true false false
     else R3Input.rightSigned false false false)

/-- Resolution reassociation retains the four physical crossing bits in order. -/
def sourceIndex : (sourceDiagram (P := P) (k := k) true).complex.X.ι ≃
    (sourceDiagram (P := P) (k := k) false).complex.X.ι where
  toFun | (((a, b), c), d) => (a, ((b, c), d))
  invFun | (a, ((b, c), d)) => (((a, b), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The mixed source has the fully left-associated physical crossing order. -/
theorem sourceDiagram_true : sourceDiagram (P := P) (k := k) true =
    stack (stack (stack (first true) (second false)) (first false)) (second false) := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The negative source groups the last three crossings in its R3 disk. -/
theorem sourceDiagram_false : sourceDiagram (P := P) (k := k) false =
    stack (first true) (stack (stack (second false) (first false)) (second false)) := rfl

/-- The web and quantum shift of a mixed-source resolution. -/
def mixedSourceObject (a b c d : Bool) : FoamCat P k (Fin 3) :=
  ⟨MixedSourceArcs, mixedSourceWeb a b c d,
    ((crossingDegree true a + crossingDegree false b) + crossingDegree false c) +
      crossingDegree false d⟩

/-- The same resolution with the last three crossings grouped together. -/
def uniformSourceObject (a b c d : Bool) : FoamCat P k (Fin 3) :=
  ⟨UniformSourceArcs, uniformSourceWeb a b c d,
    crossingDegree true a + ((crossingDegree false b + crossingDegree false c) +
      crossingDegree false d)⟩

/-- Identify the actual mixed-source cube term, including its stored shift. -/
theorem mixed_source_obj (a b c d : Bool) :
    (sourceDiagram (P := P) (k := k) true).complex.X.X (((a, b), c), d) =
      mixedSourceObject a b c d := by
  simp only [sourceDiagram_true, mixedSourceObject, mixedSourceWeb]
  erw [stack_obj, stack_obj, stack_obj]
  simp only [first_positive_obj, second_negative_obj, first_negative_obj]
  rfl

/-- Identify the actual uniform-source cube term, including its stored shift. -/
theorem uniform_source_obj (a b c d : Bool) :
    (sourceDiagram (P := P) (k := k) false).complex.X.X (a, ((b, c), d)) =
      uniformSourceObject a b c d := by
  simp only [sourceDiagram_false, uniformSourceObject, uniformSourceWeb]
  erw [stack_obj, stack_obj, stack_obj]
  simp only [first_positive_obj, second_negative_obj, first_negative_obj]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The finite relabelling retains the stored quantum shift at every resolution. -/
theorem source_object (a b c d : Bool) :
    (mixedSourceObject (P := P) (k := k) a b c d).relabel sourceLabels =
      uniformSourceObject a b c d := by
  simp only [mixedSourceObject, uniformSourceObject, FoamCat.relabel, source_web, add_assoc]

/-- Construct the recut at each actual cube vertex by checked object
identifications and the finite arc relabelling. No foam map is a parameter. -/
def sourceTerm : (i : (sourceDiagram (P := P) (k := k) true).complex.X.ι) →
    FoamCat.WebRecut ((sourceDiagram (P := P) (k := k) true).complex.X.X i)
      ((sourceDiagram (P := P) (k := k) false).complex.X.X (sourceIndex i))
  | (((a, b), c), d) =>
    (FoamCat.WebRecut.identify (mixed_source_obj (P := P) (k := k) a b c d)).then
      ((FoamCat.WebRecut.relabel (mixedSourceObject (P := P) (k := k) a b c d)
        sourceLabels).then
        ((FoamCat.WebRecut.identify (source_object a b c d)).then
          (FoamCat.WebRecut.identify (uniform_source_obj a b c d).symm)))

/-- Source reassociation preserves the actual homological degree. -/
theorem source_degree (i : (sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    (sourceDiagram (P := P) (k := k) false).complex.deg (sourceIndex i) =
      (sourceDiagram (P := P) (k := k) true).complex.deg i := by
  rcases i with ⟨⟨⟨a, b⟩, c⟩, d⟩
  change crossingDegree true a + ((crossingDegree false b + crossingDegree false c) +
    crossingDegree false d) =
      ((crossingDegree true a + crossingDegree false b) + crossingDegree false c) +
        crossingDegree false d
  simp only [add_assoc]

/-- Each actual vertex recut preserves the quantum label. -/
theorem source_shift (i : (sourceDiagram (P := P) (k := k) true).complex.X.ι) :
    ((sourceDiagram (P := P) (k := k) true).complex.X.X i).shift =
      ((sourceDiagram (P := P) (k := k) false).complex.X.X (sourceIndex i)).shift :=
  (sourceTerm i).shift_eq

/-- The explicit sparse foam matrices are inverse isomorphisms of the
underlying finite families. Differential commutation is a separate equation. -/
def sourceBlocksIso : (sourceDiagram (P := P) (k := k) true).complex.X ≅
    (sourceDiagram (P := P) (k := k) false).complex.X :=
  MatIndex.coordinateIso (sourceIndex (P := P) (k := k)) (fun i => (sourceTerm i).iso)

/-- The forward sparse matrix preserves the actual homological degree. -/
theorem sourceBlocks_hom_degree :
    IsHomog (sourceDiagram (P := P) (k := k) true).complex.deg
      (sourceDiagram (P := P) (k := k) false).complex.deg 0 sourceBlocksIso.hom :=
  Cx.coordinateHom_deg (sourceDiagram (P := P) (k := k) true).complex
    (sourceDiagram (P := P) (k := k) false).complex sourceIndex
      (fun i => (sourceTerm i).iso) source_degree

/-- The inverse sparse matrix preserves the same homological degree. -/
theorem sourceBlocks_inv_degree :
    IsHomog (sourceDiagram (P := P) (k := k) false).complex.deg
      (sourceDiagram (P := P) (k := k) true).complex.deg 0 sourceBlocksIso.inv :=
  Cx.coordinateInv_deg (sourceDiagram (P := P) (k := k) true).complex
    (sourceDiagram (P := P) (k := k) false).complex sourceIndex
      (fun i => (sourceTerm i).iso) source_degree

end ExoticS4.Gl2.Tangle.Movie.MM6
