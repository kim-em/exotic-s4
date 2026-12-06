module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Strict.TraceSlideWords
public import ExoticS4.Lib.Strict.TraceConeIdentity

/-!
# Placement of disk trace primitives in a page Hom

F l.1337–1340, 2485–2496, 2590–2601. The same placement of the exterior
coefficient carries cut changes, fusion homotopies and the separate
perfect-hull cone primitive to the specified page Hom.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Strict Strict.Trace DGCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C D : DGCat k}
  {Q : Bimodule D D} {E : GComplex k}

/-- Use the marked exterior chain map already specified by the signed sweep
reading (F l.2485–2496, 2590–2595). -/
theorem SignedSweepReading.cut_boundary (R : SignedSweepReading E)
    (S : DiskSlide R.exterior) {a b : R.cutCategory.Obj} {q r : ℤ}
    {f : DiskArrow a b q} (H : S.Passage f) (v : DiskArrow b a r) :
    E.d (R.place.f (H.cut v)) =
      R.place.f (S.reading (f.comp v)) - R.place.f (S.reading (v.comp f)) := by
  exact (R.place.comm_apply (H.cut v)).symm.trans
    ((congrArg R.place.f (H.cut_boundary v)).trans (map_sub R.place.f _ _))

/-- A change of marked cut gives the same coefficient in the original page
Hom, including when it is a Hom between different page objects
(F l.1337–1340, 2485–2496). -/
theorem SignedSweepReading.evaluate_cut (R : SignedSweepReading E)
    (S : DiskSlide R.exterior) {a b : R.cutCategory.Obj} {q r : ℤ}
    {f : DiskArrow a b q} (H : S.Passage f) (v : DiskArrow b a r) :
    R.evaluate ⟨S.reading (f.comp v), S.reading_closed _⟩ =
      R.evaluate ⟨S.reading (v.comp f), S.reading_closed _⟩ :=
  congrArg R.place.mapH (H.cut_class v)

/-- The two pastings remain chain-homotopic in the marked page Hom
(F l.1355–1361, 2590–2595). -/
theorem SignedSweepReading.fusion_boundary (R : SignedSweepReading E)
    (S : DiskSlide R.exterior) {a b c : R.cutCategory.Obj} {q r u : ℤ}
    {f : DiskArrow a b q} {g : DiskArrow b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) (Hgf : S.Passage (g.comp f))
    (v : DiskArrow c a u) (w : (R.exterior.obj a c).V)
    (hw : (R.exterior.obj a c).d w = Hgf.val - (Hf.pasted Hg).val) :
    E.d (R.place.f (Hf.fusion g v w)) =
      R.place.f (Hgf.cut v) - R.place.f (Hf.cut (v.comp g)) - R.place.f (Hg.cut (f.comp v)) := by
  exact (R.place.comm_apply (Hf.fusion g v w)).symm.trans
    ((congrArg R.place.f (Hf.fusion_boundary Hg Hgf v w hw)).trans
      ((map_sub R.place.f _ _).trans
        (congrArg (· - R.place.f (Hg.cut (f.comp v))) (map_sub R.place.f _ _))))

namespace Strict.Trace.ConeBlocks

variable {F : DGFunctor C D}
    (J : Bimodule.Hom (Bimodule.diagonal C) ((Q.restrictSource F).restrictTarget F))
    (place : GComplex.Hom (complex Q) E) {X₁ Y K : C.Obj} (B : ConeBlocks X₁ Y K)

/-- The distinct cone primitive keeps the graded inclusion, projection and
twisting arrow after page placement (F l.2596–2601). -/
def pagePrimitive : E.V := place.f (B.exteriorPrimitive J)

/-- Its boundary is the relation among the three marked page insertions
(F l.2593–2601). -/
theorem pagePrimitive_spec :
    E.d (B.pagePrimitive J place) =
      place.f (insertZero Q (F.obj K) ((J.app K K).f (C.id K))) -
        (place.f (insertZero Q (F.obj X₁) ((J.app X₁ X₁).f (C.id X₁))) +
          place.f (insertZero Q (F.obj Y) ((J.app Y Y).f (C.id Y)))) := by
  exact (place.comm_apply (B.exteriorPrimitive J)).symm.trans
    ((congrArg place.f (B.exteriorPrimitive_spec J)).trans
      ((map_sub place.f _ _).trans (congrArg (_ - ·) (map_add place.f _ _))))

include B in
/-- After the homological shift comparison, the inserted cone is the
difference of the inserted target and source in the page Hom (F l.2596–2601). -/
theorem page_identity_triangle {X : C.Obj}
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    place.mapH ((pushHom J).mapH (identityClass K)) =
      place.mapH ((pushHom J).mapH (identityClass Y)) -
        place.mapH ((pushHom J).mapH (identityClass X)) := by
  rw [B.exterior_identity_triangle J hf hg hdf hdg hfg hgf, map_sub]

end Strict.Trace.ConeBlocks
end ExoticS4
