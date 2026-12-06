module

public import ExoticS4.Lib.Homological.DGCat.CutColorReduction
public import ExoticS4.Lib.Homological.Filtration

/-! # Appending to independent banks in the common list

F l.1614–1622, 2055–2061 and 2136–2142 compare inclusion of a shade
with placement at a cut. For the mixed diagrams in X l.7997–8001 the
two banks may use different placements and independent residual ends.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C U B V : DGCat k}

/-- Appending before and after inclusion are specified independently.
The adapter goes from the appended object in the common list to the
image of the old appended object. It is used contravariantly at this cut
(F l.1614–1622, X l.7997–8001). -/
def commonListRightBank (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (d : B.Obj) :
    (P.dualNumbers.restrictRight (B.dualNumbers.coyoneda d)).Hom
      (I.incl.restrictRight (Q.restrictRight (V.coyoneda (J.incl.obj d)))) where
  app a := (V.preComp (h.η a) (h.η_closed a) (h.η_deg a) (J.incl.obj d)).comp
    (J.incl.map (P.obj a) d)
  natural a b s m := by
    change V.compL _ _ _ ((J.incl.map (P.obj a) d).f
        (B.dualNumbers.compL _ _ _ m ((P.dualNumbers.map a b).f s))) (h.η a) =
      V.compL _ _ _ (V.compL _ _ _ ((J.incl.map (P.obj b) d).f m) (h.η b))
        ((Q.map (I.incl.obj a) (I.incl.obj b)).f ((I.incl.map a b).f s))
    have include_comp := J.incl.map_comp (P.obj a) (P.obj b) d
      ((P.dualNumbers.map a b).f s) m
    erw [include_comp, V.compL_assoc]
    exact (congrArg (V.compL _ _ _ ((J.incl.map (P.obj b) d).f m))
      (h.natural a b s).symm).trans (V.compL_assoc _ _ _ _ _ _ _).symm

/-- In the covariant incidence, use the adapter from the image of the old
appended object to the independently appended object (F l.1614–1622,
X l.7997–8001). -/
def commonListLeftBank (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (P.dualNumbers.comp J.incl) (I.incl.comp Q))
    (d : B.Obj) :
    (P.dualNumbers.restrictLeft (B.dualNumbers.yoneda d)).Hom
      (I.incl.restrictLeft (Q.restrictLeft (V.yoneda (J.incl.obj d)))) where
  app a := (V.postComp (h.η a) (h.η_closed a) (h.η_deg a) (J.incl.obj d)).comp
    (J.incl.map d (P.obj a))
  natural a b s m := by
    change V.compL _ _ _ (h.η b) ((J.incl.map d (P.obj b)).f
        (B.dualNumbers.compL _ _ _ ((P.dualNumbers.map a b).f s) m)) =
      V.compL _ _ _ ((Q.map (I.incl.obj a) (I.incl.obj b)).f ((I.incl.map a b).f s))
        (V.compL _ _ _ (h.η a) ((J.incl.map d (P.obj a)).f m))
    have include_comp := J.incl.map_comp d (P.obj a) (P.obj b)
      m ((P.dualNumbers.map a b).f s)
    erw [include_comp, ← V.compL_assoc]
    exact (congrArg (fun t => V.compL _ _ _ t ((J.incl.map d (P.obj a)).f m))
      (h.natural a b s)).trans (V.compL_assoc _ _ _ _ _ _ _)

private theorem quasiIso_comp {A B E : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B E} (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  rw [GComplex.Hom.QuasiIso, show (g.comp f).mapH = g.mapH.comp f.mapH from
    LinearMap.ext (GComplex.Hom.mapH_comp g f)]
  exact hg.comp hf

/-- Every coefficient on the contravariant bank compares by a
quasi-isomorphism, with the residual end arbitrary (F l.2136–2142). -/
theorem commonListRightBank_quasiIso (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (d : B.Obj) (a : C.Obj) : ((commonListRightBank I J P Q h d).app a).QuasiIso :=
  quasiIso_comp (J.toColorHomMarking.hom_equiv (P.obj a) d)
    (V.preComp_quasiIso (h.η_closed a) (h.η_deg a) (h.θ_closed a) (h.θ_deg a)
      (h.θ_η a) (h.η_θ a) (J.incl.obj d))

/-- Every coefficient on the covariant bank compares by a
quasi-isomorphism, independently of the other bank (F l.2136–2142). -/
theorem commonListLeftBank_quasiIso (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (P.dualNumbers.comp J.incl) (I.incl.comp Q))
    (d : B.Obj) (a : C.Obj) : ((commonListLeftBank I J P Q h d).app a).QuasiIso :=
  quasiIso_comp (J.toColorHomMarking.hom_equiv d (P.obj a))
    (V.postComp_quasiIso (h.η_closed a) (h.η_deg a) (h.θ_closed a) (h.θ_deg a)
      (h.θ_η a) (h.η_θ a) (J.incl.obj d))

/-- On the full two-sided bar, use the independently specified appending
operations at both ends and apply the collar inclusion to every letter.
This bar is over the ground ring (X l.7997–8001). -/
noncomputable def commonListBankBar {D W : DGCat k}
    (I : CutColorInclusion C U) (J : CutColorInclusion B V) (K : CutColorInclusion D W)
    (P : DGFunctor C B) (Q : DGFunctor U V) (P' : DGFunctor C D) (Q' : DGFunctor U W)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (h' : DGFunctor.NatQuasiIso (P'.dualNumbers.comp K.incl) (I.incl.comp Q'))
    (d : B.Obj) (d' : D.Obj) :=
  I.incl.pushBarTensor (commonListRightBank I J P Q h d) (commonListLeftBank I K P' Q' h' d')

/-- Compare the Hom roof with an independently placed arrow in the
common list. Post- and pre-composition with the adapter land in the
same marked Hom (F l.1614–1622, X l.7997–8001). -/
theorem commonListArrow_compare (I : CutColorInclusion C U) (J : CutColorInclusion B V)
    (P : DGFunctor C B) (Q : DGFunctor U V)
    (h : DGFunctor.NatQuasiIso (I.incl.comp Q) (P.dualNumbers.comp J.incl))
    (a b : C.Obj) (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    ((h.yonedaPost a).app b).mapH ((Q.map (I.incl.obj a) (I.incl.obj b)).mapH x) =
      ((h.yonedaPre a).app b).mapH (I.toColorHomMarking.arrow J.toColorHomMarking P a b x) := by
  obtain ⟨y, rfl⟩ := (I.toColorHomMarking.hom_equiv a b).2 x
  rw [I.toColorHomMarking.arrow_image]
  calc
    _ = ((h.yonedaPost a).app b).mapH (((I.incl.comp Q).map a b).mapH y) :=
      congrArg ((h.yonedaPost a).app b).mapH
        (GComplex.Hom.mapH_comp (Q.map (I.incl.obj a) (I.incl.obj b)) (I.incl.map a b) y).symm
    _ = _ := ((GComplex.Hom.mapH_comp _ _ y).symm.trans
      ((GComplex.Hom.mapH_congr (h.natural a b) y).trans
        (GComplex.Hom.mapH_comp _ _ y)))

end ExoticS4.DGCat
