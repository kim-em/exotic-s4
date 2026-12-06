/-
Length-zero comparison at the actual lifted endpoints of a marked cylinder
(F l.254–266, 578–586, 692–698).
-/
module

public import ExoticS4.Lib.Gluing.MarkedExcision

/-!
# The relative Hom at lifted cut tangles

The cut readings identify the source and target objects of the length-zero map
and of the relative unit.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)

/-- The relative object of a cut presentation, with its common lifted profile
(F l.254–262, 943–953). -/
def readingObj (p : E.bands.Conf) (a : S.PieceTangle .neg (E.profile p))
    (b : S.PieceTangle .pos (E.profile p)) : (E.bands.relTensor E.negative E.positive).Obj :=
  ⟨p, E.negObj p a, E.posObj p b⟩

/-- Given the marked bank coefficients, insert them in the length-zero summand of
   their common lifted band and compare in the Hom at the two actual cut tangles
   (F l.254–266, 578–586, 692–698). -/
def insertAtEnds {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b')
    (band : C.BandTangle (E.profile p) (E.profile q)) :
    GComplex.Hom
      (((E.negative.homModule (E.negObj p a) (E.negObj q a')).obj (E.bandObj p q band)).tensor
        ((E.positive.homModule (E.posObj p b) (E.posObj q b')).obj (E.bandObj p q band)))
      (F.C.Hom (F.obj s) (F.obj t)) :=
  (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ ht)).comp
    (E.insert (x := E.readingObj p a b) (y := E.readingObj q a' b') band)

/-- The relative unit compares to the identity at any actual transverse lifted
end, including a nonempty end (F l.254–266, 569–572, 709–710). -/
theorem compare_reading_id {t : F.Link} {p : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    (ht : C.Reading t (E.profile p) a b) :
    let x := E.readingObj p a b
    (F.C.castHom (E.compare_obj _ _ _ _ ht) (E.compare_obj _ _ _ _ ht)).f
      ((E.compare.map x x).f (E.bands.relTensorUnit E.negative E.positive x)) =
        F.C.id (F.obj t) := by
  exact (congrArg (F.C.castHom (E.compare_obj _ _ _ _ ht) (E.compare_obj _ _ _ _ ht)).f
    (E.compare.map_id (E.readingObj p a b))).trans (castHom_id_obj _ _)

end ExoticS4.MarkedExcision
