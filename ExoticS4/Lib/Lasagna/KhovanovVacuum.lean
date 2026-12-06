/- The geometric nullary reading and its vacuum class, MWW l.1045–1076. -/
module

public import ExoticS4.Lib.Lasagna.Khovanov
public import ExoticS4.Lib.Movie.NullaryShell

/-!
# Khovanov evaluation of the nullary shell

The empty incoming sphere carries the homological degree-zero tensor unit.
A stationary normalized movie for the radial cylinder acts by the identity.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory Gl2.Tangle Movie
open scoped TensorProduct

namespace Gl2.Tangle.FoamCat

variable {R k C : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The identity chain matrix read in the target's quantum shift by zero
(MWW l.1045–1048, F l.1272–1283). -/
def zeroShiftIdentity (K : Cx (FoamCat P k C)) : K ⟶ (shiftCx 0).obj K :=
  let h := (matrixForget_homog K K 0 0 _).mp ((matrixForget_id K).symm ▸ IsHomog.id)
  ⟨homIdQ K, h, (Cx.homDifferential_zero_iff (homIdQ K) h).mp (homIdQ_closed K)⟩

/-- A stationary chain map, in a zero-shifted target, acts by the identity. -/
theorem Reduced.mapFromShift_zeroShiftIdentity (V K : Cx (FoamCat P k C)) :
    mapFromShift V 0 (zeroShiftIdentity K) = LinearMap.id :=
  mapFrom_id V K

end Gl2.Tangle.FoamCat

namespace FunctorialGl2Theory

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- The empty foam identity has bidegree zero (F l.1196–1206). -/
theorem vacuumClass_mem_Hdeg : T.vacuumClass ∈ T.vacuumComplex.Hdeg 0 0 :=
  T.vacuumComplex.cls_mem_Hdeg _ (FoamCat.Reduced.homId_deg Diagram.vacuum)

/-- The generator transferred to the chosen empty-link diagram has
homological degree zero (MWW l.1021–1033). -/
theorem emptyLinkUnit_one_mem_grade
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.emptyLinkUnit normalization 1 ∈ T.linkGrade FramedLink.empty 0 := by
  rw [T.emptyLinkUnit_one]
  change (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass ∈
    (T.linkComplex FramedLink.empty).homologicalPiece 0
  apply (le_iSup ((T.linkComplex FramedLink.empty).Hdeg 0) 0)
  change (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass ∈
    (FoamCat.Reduced.homComplex Diagram.vacuum
      (T.spherical.diagram FramedLink.empty).diagram.complex).Hdeg 0 0
  let E (D : Cx (FoamCat T.pigments k Empty)) := FoamCat.Reduced.homComplex Diagram.vacuum D
  have transfer (D : Cx (FoamCat T.pigments k Empty)) (e : D = Diagram.vacuum) :
      (Eq.mpr (congrArg (fun A => (E A).H ≃ₗ[k] T.vacuumComplex.H) e)
        (LinearEquiv.refl k T.vacuumComplex.H)).symm T.vacuumClass ∈ (E D).Hdeg 0 0 := by
    subst D
    exact T.vacuumClass_mem_Hdeg
  exact transfer _ normalization

/-- A realized, normalized zero-degree reading of the radial shell gives the
identity spherical map. The hypothesis compares its full chain map to the
stationary chain matrix (MWW l.1045–1048). -/
theorem cobordismMap_radial_of_reading {ℓ : FramedLink}
    (m : T.spherical.Presentation ℓ ℓ 0)
    (hm : T.spherical.represents m (SphericalCobordism.radial ℓ))
    (h : Cx.Homotopic
      ((T.spherical.film m).rawMap T.signedMovies.eventMap ≫
        (T.spherical.targetNormalization ℓ 0).hom)
      (FoamCat.zeroShiftIdentity (T.spherical.diagram ℓ).diagram.complex)) :
    T.cobordismMap (SphericalCobordism.radial ℓ) = LinearMap.id :=
  (T.signedMovies.evaluate_eq_of_isotopic (.refl _) (T.spherical.presents ℓ ℓ _).choose_spec
    hm).trans ((FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum h).trans
      (FoamCat.Reduced.mapFromShift_zeroShiftIdentity _ _))

end FunctorialGl2Theory

namespace KhovanovBallReading

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)
  {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}

/-- A shell whose incoming sphere misses the sheet has the actual tensor unit
as its split input (MWW l.1070–1076). -/
def ofNullaryShell (hn : F.n = 0) (S : SphericalCobordism FramedLink.empty ℓ)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    KhovanovBallReading T F where
  incoming := FramedLink.empty
  shell := S
  split := T.nullarySplit F hn normalization
  split_mem_grade := by
    intro degree x _
    let : IsEmpty (Fin F.n) := ⟨fun i => (Fin.cast hn i).elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, T.nullarySplit_tprod F hn normalization,
      ← T.emptyLinkUnit_one normalization]
    exact T.emptyLinkUnit_one_mem_grade normalization

/-- The nullary operation is the shell map on the empty-foam class
(MWW l.1079–1087, F l.1294–1302). -/
theorem ofNullaryShell_evaluate_tprod (hn : F.n = 0) (S : SphericalCobordism FramedLink.empty ℓ)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (x : ∀ i : Fin F.n, T.linkHomology (F.link i)) :
    (ofNullaryShell T hn S normalization).evaluate (PiTensorProduct.tprod k x) =
      T.cobordismMap S ((T.emptyLinkEquivVacuum normalization).symm T.vacuumClass) :=
  congrArg (T.cobordismMap S) (T.nullarySplit_tprod F hn normalization x)

/-- The canonical geometric vacuum shell computes the algebraic vacuum
provided its normalized stationary reading is supplied (MWW l.1045–1048). -/
theorem vacuum_evaluate
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (m : T.spherical.Presentation FramedLink.empty FramedLink.empty 0)
    (hm : T.spherical.represents m (SphericalCobordism.radial FramedLink.empty))
    (h : Cx.Homotopic
      ((T.spherical.film m).rawMap T.signedMovies.eventMap ≫
        (T.spherical.targetNormalization FramedLink.empty 0).hom)
      (FoamCat.zeroShiftIdentity (T.spherical.diagram FramedLink.empty).diagram.complex)) :
    let F := Filling.emptyBall T.linkHomology
    (ofNullaryShell T (F := F.geometry) rfl (SphericalCobordism.radial _) normalization).evaluate
      (PiTensorProduct.tprod k F.label) =
        (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass :=
  let F := Filling.emptyBall T.linkHomology
  (ofNullaryShell_evaluate_tprod T (F := F.geometry) rfl _ normalization F.label).trans
    (LinearMap.congr_fun (T.cobordismMap_radial_of_reading m hm h) _)

end KhovanovBallReading
end ExoticS4
