/- The movie extension of the matching disk theory, F l.1272–1302. -/
module

public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Homological.HomologicalGrading
public import ExoticS4.Lib.Movie.SphericalEvaluation

/-!
# Functorial gl₂ theory on links in the sphere

The matching disks remain available independently as `Gl2DiskTheory`. The movie
extension identifies the empty disk with the actual reduced foam vacuum and
takes named geometric and signed movie comparisons. Its homology and map
definitions are obtained from that foam model.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Movie Gl2.Tangle

universe u v w

/-- The movie extension of the local gl₂ theory (C1.movie, F l.1272–1302). -/
structure FunctorialGl2Theory (k : Type) [Field k] extends Gl2DiskTheory k where
  /-- The coefficient ring of the generic shaded foams before taking the undeformed fibre. -/
  R : Type
  [commRing : CommRing R]
  [algebra : Algebra k R]
  [invertibleTwo : Invertible (2 : R)]
  /-- The shaded foam parameters before specialization. -/
  pigments : Gl2.Pigments R
  tee_transcendental : Transcendental k pigments.teeVal
  /-- Comparison of the zero-endpoint disk with the full reduced Hom on the empty foam. -/
  vacuumComparison : DGCat.DGFunctor (disk 0)
    (FoamCat.Reduced.dgCatOn fun _ : Unit => Diagram.vacuum (P := pigments) (k := k))
  vacuum_fullyFaithful : vacuumComparison.IsQuasiFullyFaithful
  /-- The label type carried by decorated coupons. -/
  Label : Type
  /-- Local framed geometric models for the generators of a movie. -/
  templates : LocalTemplates.{0, 0, 0, u, v, w} pigments k Label
  /-- The empty planar boundary word used by the closed diagrams. -/
  closedBoundary : DiagramBoundary Empty
  /-- The GM.1 realization relation on spherical endpoints. -/
  realizesLink : SphericalLinkRealization pigments k closedBoundary
  /-- Framed diagram realization, relative coverage and completeness (GM.1–GM.4). -/
  spherical : SphericalMovieGeometry templates closedBoundary realizesLink
  /-- The signed evaluator and its named local comparisons (K.4, K.7). -/
  signedMovies : SignedSphericalMovies spherical

attribute [instance] FunctorialGl2Theory.commRing FunctorialGl2Theory.algebra
  FunctorialGl2Theory.invertibleTwo

namespace FunctorialGl2Theory

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- The link complex computed as a reduced Hom in the closed foam disk (F l.1287–1298). -/
abbrev linkComplex (ℓ : FramedLink) : GComplex k :=
  (T.spherical.diagram ℓ).diagram.linkComplex

/-- The link homology of the chosen spherical endpoint with its stored bigrading. -/
abbrev linkHomology (ℓ : FramedLink) : Type := (T.linkComplex ℓ).H

/-- The homological summands of spherical link homology used for Koszul transport. -/
abbrev linkGrade (ℓ : FramedLink) : ℤ → Submodule k (T.linkHomology ℓ) :=
  (T.linkComplex ℓ).homologicalPiece

theorem linkGrade_internal (ℓ : FramedLink) : DirectSum.IsInternal (T.linkGrade ℓ) :=
  (T.linkComplex ℓ).homologicalPiece_internal

/-- The map induced by a smooth normally framed spherical link cobordism. -/
abbrev cobordismMap {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') :
    T.linkHomology ℓ →ₗ[k] T.linkHomology ℓ' :=
  T.signedMovies.mapCobordism S

/-- The normalized movie map has the exterior degree of the actual spherical
cobordism (F l.203–207, 1272–1283). -/
theorem cobordismMap_mem_Hdeg {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    {h q : ℤ} {x : T.linkHomology ℓ} (hx : x ∈ (T.linkComplex ℓ).Hdeg h q) :
    T.cobordismMap S x ∈ (T.linkComplex ℓ').Hdeg h (T.spherical.quantumDegree S + q) :=
  T.signedMovies.evaluate_mem (T.spherical.presents ℓ ℓ' S).choose hx

/-- The exterior cobordism map preserves the homological profile needed in the
Koszul signs of F l.203–207. -/
theorem cobordismMap_mem_linkGrade {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    {h : ℤ} {x : T.linkHomology ℓ} (hx : x ∈ T.linkGrade ℓ h) :
    T.cobordismMap S x ∈ T.linkGrade ℓ' h :=
  (iSup_le fun q _ hu => le_iSup ((T.linkComplex ℓ').Hdeg h)
    (T.spherical.quantumDegree S + q) (T.cobordismMap_mem_Hdeg S hu) :
    T.linkGrade ℓ h ≤ (T.linkGrade ℓ' h).comap (T.cobordismMap S)) hx

/-- Cobordism maps are invariant under ambient isotopy fixing the full end collars. -/
theorem cobordismMap_eq_of_isotopic {ℓ ℓ' : FramedLink} {S S' : SphericalCobordism ℓ ℓ'}
    (h : S.Isotopic S') : T.cobordismMap S = T.cobordismMap S' :=
  T.signedMovies.mapCobordism_eq_of_isotopic h

/-- The K.7 identity law implies that the corresponding closed sweep acts by
positive identity on the link homology calculated in the foam disk. -/
theorem sweepAround (S : SweepAround.TransferPair (TemplateEvent T.templates))
    (law : S.IdentityLaw T.signedMovies.eventMap) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (S.loop.map T.signedMovies.eventMap) = LinearMap.id :=
  S.mapLinkHomology_loop T.signedMovies.eventMap law

end FunctorialGl2Theory

end ExoticS4
