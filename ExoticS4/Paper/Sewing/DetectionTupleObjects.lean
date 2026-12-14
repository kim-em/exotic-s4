module

public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Lib.Gl2.Disk

/-!
# Lifted link objects of the detection tuple

The exterior and three Heegaard pages of the initial sewing have geometric generators
given by lifted links (F l.229–245, X l.2023–2036). Use the full lifted links as indices
of the dg category on those generators. On each face the one-color coherence of an
adapted presentation lets its lifted link determine the presentation.
-/

@[expose] public section

namespace ExoticS4

section FaceObjects

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel}

/-- The dg category of geometric generators indexed by actual lifted links, with the
original Hom complexes and compositions between their images (F l.229–245). -/
def GeneratedFace.onLiftedLinks (F : GeneratedFace k o cut T) : GeneratedFace k o cut T where
  C := F.C.pullback F.obj
  obj := id
  generate := DGCat.generates_of_forall_mem _ fun t => ⟨t, rfl⟩

/-- Distinct adapted one-color presentations give distinct objects in the dg category
indexed by full lifted links (F l.229–245, X l.2025–2035). -/
theorem SweepFaceGeometry.onLiftedLinks_obj_comp_link_injective {F : FaceTheory k o cut T}
    (D : SweepFaceGeometry F) (one : D.geometry.numColors = 1) :
    Function.Injective (F.toGeneratedFace.onLiftedLinks.obj ∘ D.link) :=
  D.link_injective_of_numColors_eq_one one

end FaceObjects

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin}

/-- The four lifted link objects determine the tuple in the one-color sewing
(X l.2023–2036). This applies with the same face and page data supplied by the C8
support construction. -/
theorem VacuumSewing.liftedLinkTuple_injective (S : VacuumSewing G K pin) :
    Function.Injective (fun a : S.Tuple =>
      (S.eval.face.toGeneratedFace.onLiftedLinks.obj (S.sweepGeometry.link a.1),
        fun i => (S.pageMarking.face i).toGeneratedFace.onLiftedLinks.obj
          ((S.pageMarking.geometry i).link (a.2 i)))) :=
  fun _ _ h => Prod.ext
    (S.sweepGeometry.onLiftedLinks_obj_comp_link_injective S.colorY (congrArg Prod.fst h))
    (funext fun i => (S.pageMarking.geometry i).onLiftedLinks_obj_comp_link_injective
      (S.colorPage i) (congrFun (congrArg Prod.snd h) i))

namespace DetectionPageSewing

variable {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (C : DetectionPageSewing S loops lifts)

/-- Equal localized objects of ordinary tuples have equal geometric presentations
(X l.2023–2028). -/
theorem tuple_eq_of_loc_obj_eq {a b : S.Tuple}
    (h : C.loc.obj (C.tuple a) = C.loc.obj (C.tuple b)) : a = b :=
  (C.loc_obj a).symm.trans ((congrArg S.initialSewing.presentation h).trans (C.loc_obj b))

/-- With the three page presentations fixed, the localized object determines the
exterior presentation (X l.2023–2028). -/
theorem exterior_loc_obj_injective (a : S.Tuple) :
    Function.Injective (fun p => C.loc.obj (C.tuple (p, a.2))) :=
  fun _ _ h => congrArg Prod.fst (C.tuple_eq_of_loc_obj_eq h)

/-- An object placement varying the exterior and fixing the three page presentations
can satisfy its tuple equation only if the exterior face distinguishes the adapted
presentations (X l.2023–2028). -/
theorem exterior_obj_comp_link_injective_of_place (a : S.Tuple)
    (place : S.eval.face.C.Obj → C.ordinary.Obj)
    (place_obj : ∀ p, place (S.eval.face.obj (S.sweepGeometry.link p)) = C.tuple (p, a.2)) :
    Function.Injective (S.eval.face.obj ∘ S.sweepGeometry.link) :=
  fun p q h => C.exterior_loc_obj_injective a
    (congrArg C.loc.obj ((place_obj p).symm.trans ((congrArg place h).trans (place_obj q))))

include C in
/-- With the exterior and the other two page presentations fixed, the object assigned
by the page face determines the varied presentation (X l.2023–2028). -/
theorem page_obj_comp_link_injective (a : S.Tuple) (i : Fin 3) :
    Function.Injective ((S.pageMarking.face i).obj ∘ (S.pageMarking.geometry i).link) :=
  fun p q h => by
    have hTuple := C.tuple_eq_of_loc_obj_eq
      (congrArg C.loc.obj ((C.place_obj a i p).symm.trans
        ((congrArg (C.place a i).obj h).trans (C.place_obj a i q))))
    simpa only [Function.update_self] using congrArg (fun b : S.Tuple => b.2 i) hTuple

end DetectionPageSewing

end ExoticS4
