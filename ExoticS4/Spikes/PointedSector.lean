module

public import ExoticS4.Spikes.PointedSlot

/-!
# The two-slot pointed cone and its sector comparison

The two inverse jets in X l.7973–8001 have even homological degree. Their
suspensions each contribute a minus sign when applying the odd primitive
to the negative vacuum component (X l.8116–8127, 8143–8145).
-/

@[expose] public section

namespace ExoticS4.Spikes.PointedSector

open DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The length-two value of the primitive used on the negative sector in
X l.8143–8145. Each arrow contributes its suspended, rather than its
unsuspended, parity (X l.253–256). -/
theorem barPrimitive_two (L : C.LeftModule) (a b c : C.Obj) (y : (L.obj a).V)
    (T : C.RightModule) (m : (T.obj c).V) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    PointedSlot.barPrimitive L a y T (barLayerIncl T (C.yoneda a) 2
      (layerGen T (barT (C.yoneda a) 2) c m
        (barGen C (barStep C (C.yoneda a).obj) c b g
          (barGen C (C.yoneda a).obj b a f (C.id a))))) =
    barLayerIncl T L 2 (layerGen T (barT L 2) c ((T.obj c).sgn m)
      (barGen C (barStep C L.obj) c b ((C.Hom b c).sgn g)
        (barGen C L.obj b a ((C.Hom a b).sgn f) y))) := by
  refine (barMapV_incl true T (L := C.yoneda a) (L' := L)
    (PointedSlot.primitiveAction L a y) 2 _).trans ?_
  refine congrArg (barLayerIncl T L 2) ((mapLayerW_gen true T
    (mapStep true (W := barStep C (C.yoneda a).obj) (W' := barStep C L.obj)
      (mapStep true (W := (C.yoneda a).obj) (W' := L.obj)
        (PointedSlot.primitiveAction L a y))) c m _).trans ?_)
  erw [mapStep_gen, mapStep_gen]
  simp only [par_true, spar_true, PointedSlot.primitiveAction, LinearMap.comp_apply,
    LinearMap.flip_apply, C.sgn_id, L.id_actL, map_neg, LinearMap.neg_apply, neg_neg]
  rfl

/-- In the off-diagonal Hom of the two-object test for (13.1), the lower path
takes the arrow to `v` and the upper path to `v + d h`. In coordinates
`(v, d h)`, strict naturality forces the source component to vanish. -/
theorem noUnitIntertwiner [Nontrivial k] (atSource atTarget : k) (hu : IsUnit atSource)
    (hn : (atTarget, 0) = (atSource, atSource)) : False :=
  hu.ne_zero (congrArg Prod.snd hn).symm

end ExoticS4.Spikes.PointedSector
