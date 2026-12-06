module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Strict.BimoduleTwist

/-! # The relative diagonal comparison for (13.1)

A common model compares the two restricted target diagonals under the specified
source diagonal. This supplies both cofiber comparisons needed for strictness
in X l.7997–8001 and l.8145–8148.
-/

public section

namespace ExoticS4.DGCat.DGFunctor

open Strict TensorProduct

variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- The target diagonal pulled back along a dg functor in both variables. -/
abbrev restrictedDiagonal (F : DGFunctor C D) : Bimodule C C :=
  (Bimodule.ofFunctor F).restrictTarget F

/-- The map of diagonals, with the two actions supplied by functoriality. -/
@[expose] def diagonalMap (F : DGFunctor C D) :
    (Bimodule.diagonal C).Hom F.restrictedDiagonal where
  app := F.map
  natural_right a b c x f := F.map_comp a b c f x
  natural_left a b c f x := F.map_comp a b c x f

/-- Postcomposition gives a comparison of the two restricted diagonals. -/
@[expose] def postcomposeDiagonal (F : DGFunctor C D) (Q : DGFunctor D E) :
    F.restrictedDiagonal.Hom (F.comp Q).restrictedDiagonal where
  app a b := Q.map (F.obj a) (F.obj b)
  natural_right a b c x f := Q.map_comp (F.obj a) (F.obj b) (F.obj c) ((F.map a b).f f) x
  natural_left a b c f x := Q.map_comp (F.obj a) (F.obj b) (F.obj c) x ((F.map b c).f f)

/-- A cospan of quasi-isomorphisms of source bimodules under the source diagonal
(X l.7997–8001). The two maps out of the source diagonal record the marked
insertions, including their values on any prescribed collar actions. -/
structure CommonDiagonal (F : DGFunctor C D) (G : DGFunctor C E) where
  /-- The common model for the two restricted target diagonals. -/
  model : Bimodule C C
  /-- The marked map from the source diagonal to the common model. -/
  unit : (Bimodule.diagonal C).Hom model
  /-- The map from the first relative diagonal. -/
  first : F.restrictedDiagonal.Hom model
  /-- The map from the second relative diagonal. -/
  second : G.restrictedDiagonal.Hom model
  first_comm : ∀ a b x, (first.app a b).f ((F.map a b).f x) = (unit.app a b).f x
  second_comm : ∀ a b x, (second.app a b).f ((G.map a b).f x) = (unit.app a b).f x
  first_quasiIso : ∀ a b, (first.app a b).QuasiIso
  second_quasiIso : ∀ a b, (second.app a b).QuasiIso

private def postcomposeComparison {T : DGCat k} (F : DGFunctor C D) (Q : DGFunctor D T)
    (H : DGFunctor C T) (e : F.comp Q = H) :
    F.restrictedDiagonal.Hom H.restrictedDiagonal :=
  e ▸ F.postcomposeDiagonal Q

private theorem postcomposeComparison_comm {T : DGCat k} (F : DGFunctor C D)
    (Q : DGFunctor D T) (H : DGFunctor C T) (e : F.comp Q = H) (a b : C.Obj)
    (x : (C.Hom a b).V) :
    ((postcomposeComparison F Q H e).app a b).f ((F.map a b).f x) = (H.map a b).f x := by
  subst H
  rfl

private theorem postcomposeComparison_quasiIso {T : DGCat k} (F : DGFunctor C D)
    (Q : DGFunctor D T) (H : DGFunctor C T) (e : F.comp Q = H)
    (hQ : Q.IsQuasiFullyFaithful) (a b : C.Obj) :
    ((postcomposeComparison F Q H e).app a b).QuasiIso := by
  subst H
  exact hQ _ _

/-- Two paths that agree in a common Homwise quasi-isomorphic dg target
supply a common relative diagonal. The target changes may differ. -/
def CommonDiagonal.ofPostcompEq {T : DGCat k} {F : DGFunctor C D} {G : DGFunctor C E}
    (Q : DGFunctor D T) (R : DGFunctor E T)
    (hQ : Q.IsQuasiFullyFaithful) (hR : R.IsQuasiFullyFaithful) (e : F.comp Q = G.comp R) :
    CommonDiagonal F G where
  model := (F.comp Q).restrictedDiagonal
  unit := (F.comp Q).diagonalMap
  first := F.postcomposeDiagonal Q
  second := postcomposeComparison G R (F.comp Q) e.symm
  first_comm _ _ _ := rfl
  second_comm := postcomposeComparison_comm G R (F.comp Q) e.symm
  first_quasiIso a b := hQ (F.obj a) (F.obj b)
  second_quasiIso := postcomposeComparison_quasiIso G R (F.comp Q) e.symm hR

/-- The comparison retaining the target action on the graph coefficients
(X l.7997–8001). Its maps of restricted graphs agree with those used on the
relative diagonal. This also compares the coefficients at residual objects
outside the image of the fork. -/
structure CommonSewing (F G : DGFunctor C D) extends CommonDiagonal F G where
  /-- The common coefficient with the full sector target action. -/
  graph : Bimodule C D
  /-- The comparison of the first graph to the common coefficient. -/
  firstGraph : (Bimodule.ofFunctor F).Hom graph
  /-- The comparison of the second graph to the common coefficient. -/
  secondGraph : (Bimodule.ofFunctor G).Hom graph
  firstGraph_quasiIso : ∀ a d, (firstGraph.app a d).QuasiIso
  secondGraph_quasiIso : ∀ a d, (secondGraph.app a d).QuasiIso
  /-- The map to the common diagonal using the first target placement. -/
  firstRestriction : (graph.restrictTarget F).Hom model
  /-- The map to the common diagonal using the second target placement. -/
  secondRestriction : (graph.restrictTarget G).Hom model
  first_agrees : ∀ a b x,
    (firstRestriction.app a b).f ((firstGraph.app a (F.obj b)).f x) = (first.app a b).f x
  second_agrees : ∀ a b x,
    (secondRestriction.app a b).f ((secondGraph.app a (G.obj b)).f x) = (second.app a b).f x

private def compareGraph (F : DGFunctor C D) (Q : DGFunctor D E) :
    (Bimodule.ofFunctor F).Hom ((Bimodule.ofFunctor (F.comp Q)).restrictTarget Q) where
  app a d := Q.map (F.obj a) d
  natural_right a b d x f := Q.map_comp (F.obj a) (F.obj b) d ((F.map a b).f f) x
  natural_left a d e g x := Q.map_comp (F.obj a) d e x g

private def compareGraphTo (F : DGFunctor C D) (Q : DGFunctor D E)
    (H : DGFunctor C E) (e : F.comp Q = H) :
    (Bimodule.ofFunctor F).Hom ((Bimodule.ofFunctor H).restrictTarget Q) :=
  e ▸ compareGraph F Q

/-- A strict square compares the entire arrow graph with both endpoint
actions (X l.7997–8001). Applied to translation, the square records the
unprojected collar placements. -/
def graphMap {C' D' : DGCat k} {F : DGFunctor C D} {F' : DGFunctor C' D'}
    (T : DGFunctor C C') (U : DGFunctor D D') (h : F.comp U = T.comp F') :
    (Bimodule.ofFunctor F).Hom ((Bimodule.ofFunctor (T.comp F')).restrictTarget U) :=
  compareGraphTo F U (T.comp F') h

private theorem compareGraphTo_quasiIso (F : DGFunctor C D) (Q : DGFunctor D E)
    (H : DGFunctor C E) (e : F.comp Q = H) (hQ : Q.IsQuasiFullyFaithful) (a : C.Obj) (d : D.Obj) :
    ((compareGraphTo F Q H e).app a d).QuasiIso := by
  subst H
  exact hQ (F.obj a) d

private def restrictCommonGraph (F : DGFunctor C D) (Q : DGFunctor D E)
    (H : DGFunctor C E) (e : F.comp Q = H) :
    (((Bimodule.ofFunctor H).restrictTarget Q).restrictTarget F).Hom H.restrictedDiagonal := by
  subst H
  exact
    { app := fun _ _ => GComplex.Hom.id _
      natural_left := fun _ _ _ _ _ => rfl
      natural_right := fun _ _ _ _ _ => rfl }

private theorem restrictCommonGraph_agrees (F : DGFunctor C D) (Q : DGFunctor D E)
    (H : DGFunctor C E) (e : F.comp Q = H) (a b : C.Obj)
    (x : ((Bimodule.ofFunctor F).obj a (F.obj b)).V) :
    ((restrictCommonGraph F Q H e).app a b).f (((compareGraphTo F Q H e).app a (F.obj b)).f x) =
      ((postcomposeComparison F Q H e).app a b).f x := by
  subst H
  rfl

/-- Passing to a common target by a Homwise quasi-isomorphism gives compatible
graph and relative diagonal comparisons in a single sewn model. -/
def CommonSewing.ofPostcompEq {F G : DGFunctor C D}
    (Q : DGFunctor D E) (hQ : Q.IsQuasiFullyFaithful) (e : F.comp Q = G.comp Q) :
    CommonSewing F G where
  toCommonDiagonal := CommonDiagonal.ofPostcompEq Q Q hQ hQ e
  graph := (Bimodule.ofFunctor (F.comp Q)).restrictTarget Q
  firstGraph := compareGraph F Q
  secondGraph := compareGraphTo G Q (F.comp Q) e.symm
  firstGraph_quasiIso a d := hQ (F.obj a) d
  secondGraph_quasiIso := compareGraphTo_quasiIso G Q (F.comp Q) e.symm hQ
  firstRestriction := restrictCommonGraph F Q (F.comp Q) rfl
  secondRestriction := restrictCommonGraph G Q (F.comp Q) e.symm
  first_agrees _ _ _ := rfl
  second_agrees := restrictCommonGraph_agrees G Q (F.comp Q) e.symm

section Field

variable {K : Type} [Field K] {A B B' : DGCat K}
  {F : DGFunctor A B} {G : DGFunctor A B'}

/-- A cospan under the source diagonal transfers both strictness bounds.
This form of H.14 applies before fixing strict natural transformations
between path functors (X l.7997–8001, l.8145–8148). -/
theorem CommonDiagonal.strict_iff (P : CommonDiagonal F G) :
    F.IsStrict ↔ G.IsStrict := by
  have leftBound (a : A.Obj) : (F.leftCofiber a).HasRelativeBound 1 ↔
      (G.leftCofiber a).HasRelativeBound 1 := by
    let compareF := LeftModule.coneComparison (F.yonedaMap a) (P.unit.left a)
      ((Bimodule.Hom.id (Bimodule.diagonal A)).left a) (P.first.left a) (P.first_comm a)
    let compareG := LeftModule.coneComparison (G.yonedaMap a) (P.unit.left a)
      ((Bimodule.Hom.id (Bimodule.diagonal A)).left a) (P.second.left a) (P.second_comm a)
    exact (LeftModule.HasRelativeBound.of_quasiIso compareF
      (fun b => GComplex.coneComparison_quasiIso _ _ _ _ (P.first_comm a b)
        ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) (P.first_quasiIso a b))
      1).trans (LeftModule.HasRelativeBound.of_quasiIso compareG
      (fun b => GComplex.coneComparison_quasiIso _ _ _ _ (P.second_comm a b)
        ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) (P.second_quasiIso a b))
      1).symm
  have rightBound (a : A.Obj) : (F.rightCofiber a).HasRelativeBound 1 ↔
      (G.rightCofiber a).HasRelativeBound 1 := by
    let compareF := RightModule.coneComparison (F.coyonedaMap a) (P.unit.right a)
      ((Bimodule.Hom.id (Bimodule.diagonal A)).right a) (P.first.right a)
      (fun b => P.first_comm b a)
    let compareG := RightModule.coneComparison (G.coyonedaMap a) (P.unit.right a)
      ((Bimodule.Hom.id (Bimodule.diagonal A)).right a) (P.second.right a)
      (fun b => P.second_comm b a)
    have transfer {M N : A.RightModule} (v : M.Hom N) (hv : ∀ b, (v.app b).QuasiIso) :
        M.HasRelativeBound 1 ↔ N.HasRelativeBound 1 :=
      ⟨fun h L hL => GComplex.CohGE.of_surjective _ (barMapRight_quasiIso v L hv).2 (h L hL),
        fun h L hL => GComplex.CohGE.of_injective _ (barMapRight_quasiIso v L hv).1 (h L hL)⟩
    exact (transfer compareF (fun b => GComplex.coneComparison_quasiIso _ _ _ _ (P.first_comm b a)
      ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
      (P.first_quasiIso b a))).trans
      (transfer compareG (fun b => GComplex.coneComparison_quasiIso _ _ _ _ (P.second_comm b a)
        ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
        (P.second_quasiIso b a))).symm
  exact ⟨fun h a => ⟨(leftBound a).mp (h a).1, (rightBound a).mp (h a).2⟩,
    fun h a => ⟨(leftBound a).mpr (h a).1, (rightBound a).mpr (h a).2⟩⟩

end Field

end ExoticS4.DGCat.DGFunctor
