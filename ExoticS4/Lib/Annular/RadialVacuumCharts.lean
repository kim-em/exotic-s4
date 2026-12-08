module

public import ExoticS4.Lib.Annular.VacuumLifts
public import ExoticS4.Lib.Annular.BandMateComparison
public import ExoticS4.Lib.Annular.RadialFibre
public import ExoticS4.Lib.Annular.MeridionalCollarReduction
public import ExoticS4.Lib.Annular.DerivedYoneda
public import ExoticS4.Paper.PlanarHom.GradedTransfer

/-!
# Reading a compact vacuum test on the marked radial disk

The two atlas maps go in different directions. First place a realized annular
test on the disk. The reduced disk adjunction bends it. Then read the closed
bank at the empty core with its internal shift (X 4342–4353, 4685–4695, 4923–4926).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory Gl2 Gl2.Tangle

variable {k : Type} [Field k] {C : DGCat k} {one : C.Obj} (D : DefectRealization C one)
  {R B : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] {pig : Pigments R}

open RadialClosure.Fibre

/-- In each bidegree the represented time collar of the meridional sewing
recovers the independently routed coefficient (F 569–576). -/
def MeridionalCut.collarEquiv {J : DGCat k} {x z : J.Obj} {Y : GComplex k}
    (bend : GComplex.ChainIso (J.Hom x z) Y) (h q : ℤ) :
    (DGCat.barTensor (J.coyoneda z) (J.yoneda x)).Hdeg h q ≃ₗ[k] Y.Hdeg h q :=
  let f := MeridionalCut.readCollar (J := J) (x := x) (z := z) bend
  have hi : f.QuasiIso := by
    have hb := bend.hom.quasiIso_of_bijective ⟨bend.left_inv.injective, bend.right_inv.surjective⟩
    change Function.Bijective (fun v => (bend.hom.comp (DGCat.yonedaAug (J.coyoneda z) x)).mapH v)
    simpa only [Function.comp_def, GComplex.Hom.mapH_comp] using
      hb.comp (DGCat.yonedaAug_quasiIso (J.coyoneda z) x)
  hi.hdegEquiv h q

/-- Derived Yoneda identifies the compact realized test with the Hom from its
specified geometric representer before the bend (X 4214–4220, 4342–4343). -/
def DefectRealization.representedVacuumTest (X : D.coordinates.Compact) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ≃ ↥((C.Hom (D.realization X).1 one).Hdeg 0 0) :=
  ((D.realization X).2.homCongr (Iso.refl _)).trans
    (DGCat.derivedYonedaEquiv (D.realization X).1 (C.coyoneda one)).symm

/-- Detect a compact test through any marked disk mate, including the two
projector corners of `RadialClosure.gradedSummandMate`. The outer chart maps
are the placement and the reading after closure (X 4342–4353, 4685–4695). -/
def DefectRealization.vacuumTestOfMate (X : D.coordinates.Compact) (n q : ℤ)
    {A B : GComplex k} (bend : GComplex.ChainIso A B)
    (placeChart : ↥((C.Hom (D.realization X).1 one).Hdeg 0 0) ↪ ↥(A.Hdeg (n - 2 * q) (2 * q)))
    (closedChart : ↥(B.Hdeg (n - 2 * q) (2 * q)) ↪ ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q))) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ↪ ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
  let iso := bend.hom.quasiIso_of_bijective ⟨bend.left_inv.injective, bend.right_inv.surjective⟩
  (((D.representedVacuumTest X).toEmbedding.trans placeChart).trans
    (iso.hdegEquiv (n - 2 * q) (2 * q)).toEquiv.toEmbedding).trans closedChart

/-- The detection map required by the graded lifts, constructed from two
marked chart readings and the actual reduced foam adjunction. Both chart
readings retain the specified test and bidegree (X 4685–4695, 4923–4926). -/
def DefectRealization.radialVacuumTest (X : D.coordinates.Compact) (n q : ℤ)
    (K : Cx (FoamCat₀ pig k B)) (L : Cx (FoamCat₀ pig k (B ⊕ Unit)))
    (placeChart : ↥((C.Hom (D.realization X).1 one).Hdeg 0 0) ↪
      ↥((FoamCat₀.homComplex ((Cx.map place).obj K) L).Hdeg (n - 2 * q) (2 * q)))
    (closedChart : ↥((FoamCat₀.homComplex K ((Cx.map close).obj L)).Hdeg (n - 2 * q) (2 * q)) ↪
      ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q))) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ↪ ↥((C.Hom one one).Hdeg (n - 2 * q) (2 * q)) :=
  D.vacuumTestOfMate X n q (gradedMate K L) placeChart closedChart

/-- On projected finite foam complexes, use the two independently shifted
summand projectors of the marked disk mate (F 1191–1195, 1519–1528). -/
def DefectRealization.perfectRadialVacuumTest (X : D.coordinates.Compact) (n q : ℤ)
    (K : Idempotents.Karoubi (Cx (FoamCat pig k B)))
    (L : Idempotents.Karoubi (Cx (FoamCat pig k (B ⊕ Unit)))) :=
  D.vacuumTestOfMate X n q (RadialClosure.gradedSummandMate K L)

/-- A pair of homogeneous shift arrows on the represented annular character
gives its faithful reading directly in the actual vacuum. Only the composite
on the realized test is needed. The second arrow need not be homogeneous
(X 4342–4353, 4923–4926). -/
def DefectRealization.readSplitCharacter (X : D.coordinates.Compact) (h q : ℤ)
    (u : ↥((C.Hom one (D.realization X).1).Hdeg h q))
    (v : (C.Hom (D.realization X).1 one).H)
    (split : C.cohomologyCategory.compL _ _ _ u.val v = C.cohomologyCategory.id _) :
    (D.L.obj X ⟶ C.derivedRepresentable one) ↪ ↥((C.Hom one one).Hdeg h q) :=
  let A := C.cohomologyCategory
  (D.representedVacuumTest X).toEmbedding.trans
    { toFun := fun f => ⟨A.compL _ _ _ f.val u.val,
        A.compL_mem _ _ _ f.property u.property (zero_add h) (zero_add q)⟩
      inj' := by
        intro f g eq
        apply Subtype.ext
        have back (w : (C.Hom (D.realization X).1 one).H) :
            A.compL _ _ _ (A.compL _ _ _ w u.val) v = w :=
          (A.compL_assoc _ _ _ _ v u.val w).trans (split ▸ A.compL_id _ _ w)
        exact (back f.val).symm.trans ((congrArg (fun z => A.compL _ _ _ z v)
          (congrArg Subtype.val eq)).trans (back g.val)) }

end ExoticS4.Annular
