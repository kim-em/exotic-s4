/-
The reflected vacuum action on the link Homs used to test a page.
-/
module

public import ExoticS4.Lib.Homological.RelativeBound

@[expose] public section

namespace ExoticS4.PageCalculation

open TensorProduct

variable {k : Type} [Field k] {R C : DGCat k}

/-- The source action in (11.3), X l.6833–6839, in a reflected dg model.
The functor `vacuum` lands at the reflected vacuum and includes its source fractions.
Reflection turns `Hom(e, l)` into `Hom(reflect l, reflect e)`, so the action is
the restriction of a covariant representable. -/
abbrev vacuumHom (vacuum : DGCat.DGFunctor R C) (link : C.Obj) : R.LeftModule :=
  vacuum.restrictLeft (C.yoneda link)

/-- A reflected cohomological-degree-zero movie arrow (after shifting its objects)
induces a map of the modules in (11.3), X l.6871–6876. The shift needed to produce
the arrow, and the marked geometric realization of the arrow, are inputs. -/
def vacuumHomMap (vacuum : DGCat.DGFunctor R C) {source target : C.Obj}
    (u : (C.Hom target source).V) (hu : (C.Hom target source).d u = 0)
    (hdeg : u ∈ (C.Hom target source).deg 0 0) :
    (vacuumHom vacuum source).Hom (vacuumHom vacuum target) where
  app a := ((C.yoneda target).ofElement source u hu hdeg).app (vacuum.obj a)
  natural a b f x := ((C.yoneda target).ofElement source u hu hdeg).natural
    (vacuum.obj a) (vacuum.obj b) ((vacuum.map a b).f f) x

/-- The length-zero reading keeps the right test coefficient while composing with the
reflected arrow. The module map's naturality gives the balance with the left vacuum
action. This is the test used at X l.6871–6876 and l.7266–7276. -/
theorem vacuumHomMap_barPair (vacuum : DGCat.DGFunctor R C) {source target : C.Obj}
    (u : (C.Hom target source).V) (hu : (C.Hom target source).d u = 0)
    (hdeg : u ∈ (C.Hom target source).deg 0 0) (T : R.RightModule) (a : R.Obj)
    (m : (T.obj a).V) (x : ((vacuumHom vacuum source).obj a).V) :
    (DGCat.barMap T (vacuumHomMap vacuum u hu hdeg)).f
        ((DGCat.barPair T (vacuumHom vacuum source) a).f (m ⊗ₜ[k] x)) =
      (DGCat.barPair T (vacuumHom vacuum target) a).f
        (m ⊗ₜ[k] C.compL target source (vacuum.obj a) x u) :=
  DGCat.barMap_pair T (vacuumHomMap vacuum u hu hdeg) a m x

end ExoticS4.PageCalculation
