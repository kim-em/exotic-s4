module

public import ExoticS4.Lib.Annular.MeridionalLevels
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Local cuts on the arrows and composites of a string

In a simplicial presentation of exterior arrows, require each arrow to
admit its own local cut. A singular simplex of strings is small if each
of its one-dimensional faces, including long edges, has one cut on the
entire parameter simplex. Different edges can use different levels.

Small chains are functorial for all string faces and degeneracies, even
when deleting a vertex makes a composite into an adjacent edge. The
alternating string complex with simplicial coefficients is unchanged up
to quasi-isomorphism. To use it on the categorical coend of F 354–368,
one must realize the intermediate-tangle arrows and the comparisons
between independent cuts at their shared ends (F 378–438, 498–530).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.IntermediateStringCuts

open CategoryTheory Limits Opposite Set TopologicalSpace AlgebraicTopology TauCeti
open scoped Simplicial

variable {L : Type} (X : SimplicialObject TopCat.{0}) (U : L → Opens (X _⦋1⦌))

/-- One level for each arrow of an n-string, including the identity arrows
and all composites. This indexes an open of the space of strings (F 458–464). -/
abbrev Cuts (n : SimplexCategoryᵒᵖ) := (⦋1⦌ ⟶ n.unop) → L

/-- Simultaneous validity of the individual evaluations in a family.
Only finitely many arrows occur (F 399–404, 498–505). -/
def chart (n : SimplexCategoryᵒᵖ) (t : Cuts (L := L) n) : Set (X.obj n) :=
  ⋂ e : ⦋1⦌ ⟶ n.unop, X.map e.op ⁻¹' (U (t e) : Set _)

theorem isOpen_chart (n : SimplexCategoryᵒᵖ) (t : Cuts (L := L) n) :
    IsOpen (chart X U n t) :=
  isOpen_iInter_of_finite fun e => (U (t e)).isOpen.preimage (X.map e.op).hom.continuous

/-- An open cover on arrows suffices in every string degree (F 399–404,
458–464). No level has to serve every arrow. -/
theorem covers (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) (n : SimplexCategoryᵒᵖ) :
    ⋃ t, chart X U n t = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr
    ⟨fun e => (cover (X.map e.op x)).choose, mem_iInter.mpr
      (fun e => (cover (X.map e.op x)).choose_spec)⟩

/-- Restricting a cut assignment recovers the original composite morphism for
each surviving edge. This also covers repeated vertices (F 498–522). -/
theorem restrict_chart {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : Cuts (L := L) n) :
    MapsTo (X.map f) (chart X U n t) (chart X U m (fun e => t (e ≫ f.unop))) :=
  fun x hx => mem_iInter.mpr fun e =>
    Eq.mp (congrArg (fun y => y ∈ U (t (e ≫ f.unop)))
      (ConcreteCategory.congr_hom (X.map_comp f e.op) x)) (mem_iInter.mp hx (e ≫ f.unop))

/-- Strings on which a single level is admissible for every arrow, including
each object's identity and each composite (F 399–426, 831–854). -/
def sharedOpen (n : SimplexCategoryᵒᵖ) (t : L) : Opens (X.obj n) where
  carrier := chart X U n (fun _ => t)
  is_open' := isOpen_chart X U n _

/-- Forgetting or repeating a vertex keeps a simultaneous choice of level.
In particular the middle face of a two-arrow string keeps its level for the
composite (F 831–854). -/
theorem mapsTo_sharedOpen {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : L) :
    MapsTo (X.map f) (sharedOpen X U n t) (sharedOpen X U m t) :=
  restrict_chart X U f (fun _ => t)

/-- Two strictly increasing lists of levels on a parameter simplex admit
the common refinement given by their sorted union. Each level in the union
is valid everywhere on the same simplex (F 378–385, 399–426). -/
theorem mapsTo_sharedOpen_union {n : SimplexCategoryᵒᵖ} {P : Type} (s : P → X.obj n)
    [DecidableEq L] {a b : Finset L}
    (ha : ∀ t ∈ a, MapsTo s univ (sharedOpen X U n t))
    (hb : ∀ t ∈ b, MapsTo s univ (sharedOpen X U n t)) :
    ∀ t ∈ a ∪ b, MapsTo s univ (sharedOpen X U n t) :=
  fun t ht => (Finset.mem_union.mp ht).elim (ha t) (hb t)

/-- Singular parameter simplices small for the individual arrow charts.
The subobjects form a simplicial object in the string direction (F 498–522). -/
def small : SimplicialObject SSet.{0} where
  obj n := (X.obj n).smallSingularSubcomplex (chart X U n)
  map {n m} f := (X.obj n).smallSingularSubcomplexMap _ _ (X.map f)
    (fun t e => t (e ≫ f.unop)) (restrict_chart X U f)
  map_id n := (cancel_mono ((X.obj n).smallSingularSubcomplex (chart X U n)).ι).mp (by simp)
  map_comp {n m p} f g := (cancel_mono ((X.obj p).smallSingularSubcomplex (chart X U p)).ι).mp
    (by simp [Category.assoc])

/-- Forget which open contains the parameter simplex, retaining the
string and its entire singular simplex (F 399–426, 498–522). -/
def inclusion : small X U ⟶ X ⋙ TopCat.toSSet where
  app n := ((X.obj n).smallSingularSubcomplex (chart X U n)).ι
  naturality _ _ _ := TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _

section Coefficients

variable {A : Type 1} [Category.{0} A] [Abelian A] [HasCoproducts.{0} A]
  (K : SimplicialObject A)

/-- Apply the string's coefficient face as well as its singular map.
In particular one can take foam cochain complexes at fixed quantum degree
(F 301–309, 354–368). -/
def chains (Z : SimplicialObject SSet.{0}) : SimplicialObject (ChainComplex A ℕ) :=
  (K.prod' Z) ⋙ Functor.uncurry.obj (SSet.chainComplexFunctor A)

/-- The comparison on strings, natural in every simplicial operator,
including the two end actions (F 378–438, 498–522). -/
def compare : chains K (small X U) ⟶ chains K (X ⋙ TopCat.toSSet) :=
  Functor.whiskerRight (NatTrans.prod' (𝟙 K) (inclusion X U))
    (Functor.uncurry.obj (SSet.chainComplexFunctor A))

/-- The two alternating directions give a quasi-isomorphism with the full
singular strings whenever the local cuts cover the arrow space.
Coefficients can change under faces (F 378–438, 498–522). -/
theorem quasiIso_total (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) :
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (compare X U K)) (ComplexShape.down ℕ)) :=
  (HomologicalComplex₂.quasiIso_total_map_flip_iff _ _).mp
    (HomologicalComplex₂.quasiIso_total_map_of_rows _ fun n => by
      change QuasiIso (((SSet.chainComplexFunctor A).map (𝟙 (K.obj (op ⦋n⦌)))).app _ ≫
        SSet.chainComplexMap ((X.obj (op ⦋n⦌)).smallSingularSubcomplex (chart X U _)).ι _)
      rw [(SSet.chainComplexFunctor A).map_id, NatTrans.id_app, Category.id_comp]
      exact
        (quasiIso_chainComplexMap_smallSingularSubcomplex_ι (K.obj (op ⦋n⦌))
          (chart X U (op ⦋n⦌)) (isOpen_chart X U _) (covers X U cover _)))

end Coefficients

end ExoticS4.Annular.IntermediateStringCuts
