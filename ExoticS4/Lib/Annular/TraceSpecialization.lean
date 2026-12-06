module

public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Strict.TraceShuffleCoherence

/-!
# Specialization of the cyclic foam bar

The homogeneous `T = 0` quotient of F l.1196–1200 acts on all the
coefficient and bar factors of the meridional disk coend
(F l.262–266, X l.1752–1765). This file constructs the map for arbitrary
small families of finite actual foam complexes in every bidegree.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat.Reduced

open DGCat Strict TensorProduct

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C I : Type} (F : I → Cx (FoamCat P k C))

/-- Specialization on a family of finite foam complexes preserves full dg composition
and identities (F l.1196–1200). -/
def specialization : DGFunctor (FoamCat.dgCatOn F) (dgCatOn F) where
  obj := id
  map a b := reduceHom (F a) (F b)
  map_id _ := rfl
  map_comp a b c f g := homCompL_reduce (F a) (F b) (F c) g f

/-- Specialization on the cyclic slot intertwines both disk actions
(F l.262–266, X l.1752–1756). -/
def specializationCoefficient :
    Bimodule.Hom (Bimodule.diagonal (FoamCat.dgCatOn F))
      (((Bimodule.diagonal (dgCatOn F)).restrictSource (specialization F)).restrictTarget
        (specialization F)) where
  app a b := (specialization F).map a b
  natural_right a b d x f := (specialization F).map_comp a b d f x
  natural_left c d e g x := (specialization F).map_comp c d e x g

/-- Reduce all letters of the normalized cyclic disk cut, including its cyclic
coefficient (X l.1752–1765, 3982–3993). -/
def specializeTrace :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (FoamCat.dgCatOn F)))
      (Trace.complex (Bimodule.diagonal (dgCatOn F))) :=
  Trace.pushHom (specializationCoefficient F)

/-- A transverse bar-length-zero foam reduces to the same insertion on the
specialized cut (F l.266). -/
theorem specializeTrace_insert (a : I) (f : (FoamCat.homComplex (F a) (F a)).V) :
    (specializeTrace F).f (Trace.insertZero (Bimodule.diagonal (FoamCat.dgCatOn F)) a f) =
      Trace.insertZero (Bimodule.diagonal (dgCatOn F)) a ((reduceHom (F a) (F a)).f f) :=
  Trace.pushHom_insertZero (specializationCoefficient F) a f

/-- Specialization commutes with the normalized cyclic shuffle for the
external product of two disk cuts (F l.262–266, 562–576). -/
theorem specializeTrace_shuffle {D J : Type} (G : J → Cx (FoamCat P k D))
    (x : (Trace.complex (Bimodule.diagonal (FoamCat.dgCatOn F))).V)
    (y : (Trace.complex (Bimodule.diagonal (FoamCat.dgCatOn G))).V) :
    (Trace.pushHom ((specializationCoefficient F).boxtimesAlong
        (specialization F) (specialization G) (specializationCoefficient G))).f
        ((Trace.shuffle _ _).f (x ⊗ₜ[k] y)) =
      (Trace.shuffle _ _).f ((specializeTrace F).f x ⊗ₜ[k] (specializeTrace G).f y) :=
  Trace.shuffle_natural (specialization F) (specialization G)
    (specializationCoefficient F) (specializationCoefficient G) x y

end ExoticS4.Gl2.Tangle.FoamCat.Reduced
