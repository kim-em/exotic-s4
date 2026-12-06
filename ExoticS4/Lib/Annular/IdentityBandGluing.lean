module

public import ExoticS4.Lib.Annular.IdentityBandCut
public import ExoticS4.Lib.Strict.TraceCategory
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Meridional gluing on closed identity bands

For a strict band bicategory, the diagonal disk Hochschild complexes are
the Homs of a dg category on boundary configurations. Compose by inserting
the unit collars, stacking in the ordinary trace, and removing the collars.
The individual gluing maps then form one quasi-fully faithful dg functor
(X 1752–1765, 3982–3993; F 262–266).
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.DGBicat
set_option backward.isDefEq.respectTransparency false

open DGCat TensorProduct

variable {k : Type} [CommRing k] (A : DGBicat k)

local notation "T" => trace A.tautologicalBimodule
local notation "band" => A.identityClosure

theorem cut_glue_apply (p q : A.Conf) (x) :
    (A.identityTraceMap p q).f ((A.identityTraceInv p q).f x) = x :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (A.identityTraceMap_comp p q)) x

theorem glue_cut_apply (p q : A.Conf) (x) :
    (A.identityTraceInv p q).f ((A.identityTraceMap p q).f x) = x :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (A.identityTraceInv_comp p q)) x

/-- Composition on the diagonal complexes, using the cyclic shuffle of the
ordinary self-gluing category. Both input collars use the same middle configuration. -/
def meridionalComp (p q r : A.Conf) :=
  (A.identityTraceMap p r).comp (((T).comp (band p) (band q) (band r)).comp
    ((A.identityTraceInv q r).tensorMap (A.identityTraceInv p q)))

theorem meridionalComp_apply (p q r : A.Conf) (g f) :
    (A.meridionalComp p q r).f (g ⊗ₜ[k] f) =
      (A.identityTraceMap p r).f ((T).compL (band p) (band q) (band r)
        ((A.identityTraceInv q r).f g) ((A.identityTraceInv p q).f f)) :=
  congrArg (fun z => (A.identityTraceMap p r).f (((T).comp _ _ _).f z))
    (GComplex.Hom.tensorMap_tmul _ _ _ _)

/-- The full normalized diagonal disk bars as a category on configurations.
The identity is the cut of the marked trace unit (X 1752–1760). -/
def meridionalPowers : DGCat k where
  Obj := A.Conf
  Hom p q := Trace.complex (Bimodule.diagonal (A.Cat p q))
  comp := A.meridionalComp
  id p := (A.identityTraceMap p p).f ((T).id (band p))
  id_deg p := (A.identityTraceMap p p).deg_le _ _ ((T).id_deg _)
  id_closed p := (A.identityTraceMap p p).map_closed ((T).id_closed _)
  id_comp p q f := by
    simp only [meridionalComp_apply, glue_cut_apply, DGCat.id_compL, cut_glue_apply]
  comp_id p q f := by
    simp only [meridionalComp_apply, glue_cut_apply, DGCat.compL_id, cut_glue_apply]
  assoc p q r s f g h := by simp only [meridionalComp_apply, glue_cut_apply, DGCat.compL_assoc]

/-- The gluing functor has the specified disk-to-collar map on every Hom,
in every bar length (X 3982–3993). -/
def meridionalGluing : DGFunctor A.meridionalPowers T where
  obj := band
  map := A.identityTraceInv
  map_id p := glue_cut_apply A p p _
  map_comp p q r f g :=
    (congrArg (A.identityTraceInv p r).f (meridionalComp_apply A p q r g f)).trans
      (glue_cut_apply A p r _)

/-- Gluing a length-zero disk identity gives the marked identity filling
with both collars reinserted, for every individual web (X 1758–1762). -/
theorem meridionalGluing_insert_id (p q : A.Conf) (a : (A.Cat p q).Obj) :
    (A.meridionalGluing.map p q).f
        (Trace.insertZero (Bimodule.diagonal (A.Cat p q)) a ((A.Cat p q).id a)) =
      Trace.insertZero (A.identityCoefficient p q) a
        (((A.diagonalToIdentityCoefficient p q).app a a).f ((A.Cat p q).id a)) := by
  exact (congrArg (A.identityTraceInv p q).f (A.identityTraceMap_insert_id p q a).symm).trans
    (glue_cut_apply A p q _)

/-- Gluing to the strict trace is bijective on the Hom complexes themselves. -/
theorem meridionalGluing_bijective (p q : A.Conf) :
    Function.Bijective ((A.meridionalGluing.map p q).f) :=
  ⟨(show Function.LeftInverse _ _ from cut_glue_apply A p q).injective,
    (show Function.RightInverse _ _ from glue_cut_apply A p q).surjective⟩

/-- The coherent strict-collar comparison on the powers is quasi-fully faithful. -/
theorem meridionalGluing_quasiFullyFaithful : A.meridionalGluing.IsQuasiFullyFaithful :=
  fun p q => (A.meridionalGluing.map p q).quasiIso_of_bijective (A.meridionalGluing_bijective p q)

end ExoticS4.Strict.DGBicat
