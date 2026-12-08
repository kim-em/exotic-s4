module

public import ExoticS4.Lib.Annular.UnreducedChains
public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Homological.Hochschild.Functoriality

/-!
# The matching foam cut complex

Use the actual reduced foam Hom complexes on the noncrossing matching webs,
with both the homological and the quantum degree retained. The dg comparison
with `Arc₀` now transports the cyclic cut to the existing normalized matching
complex of X l.3982–3993. This comparison starts at the matching foam disk cut.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Annular

open Hochschild Hochschild.Unreduced Tangle.MatchingModel

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

/-- The actual reduced foam dg category on noncrossing matching objects. -/
abbrev foamMatchingDisk (P : Pigments R) (r : Matching m) : DGCat k :=
  matchingDGOn P (Matching.toArc P k r)

private theorem hom_eq_of_f {X Y : GComplex k} {φ ψ : GComplex.Hom X Y}
    (h : φ.f = ψ.f) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

private theorem foam_arc_foam :
    (noncrossingDGComparison P hT r).comp (fromArcDGOn P hT (Matching.toArc P k r)) =
      DGCat.DGFunctor.id (foamMatchingDisk (k := k) P r) := by
  unfold DGCat.DGFunctor.comp DGCat.DGFunctor.id
  change DGCat.DGFunctor.mk (fun a => a) _ _ _ = DGCat.DGFunctor.mk (fun a => a) _ _ _
  congr 1
  funext a b
  apply hom_eq_of_f
  exact LinearMap.ext (fromArcDGOn_toArcDGOn P hT (Matching.toArc P k r) a b)

private theorem arc_foam_arc :
    (fromArcDGOn P hT (Matching.toArc P k r)).comp (noncrossingDGComparison P hT r) =
      DGCat.DGFunctor.id (matchingDisk hT r) := by
  unfold DGCat.DGFunctor.comp DGCat.DGFunctor.id
  change DGCat.DGFunctor.mk (fun a => a) _ _ _ = DGCat.DGFunctor.mk (fun a => a) _ _ _
  congr 1
  funext a b
  apply hom_eq_of_f
  exact LinearMap.ext (toArcDGOn_fromArcDGOn P hT (Matching.toArc P k r) a b)

include hT in
/-- Weight-zero matching foams are diagonal scalar identities, by the actual inverse
foam and arc Hom maps (X l.3982–3993). -/
theorem foamScalarWeightZero : ScalarWeightZero (foamMatchingDisk (k := k) P r) where
  zero_of_ne {a b} hab f hf := by
    let F := noncrossingDGComparison P hT r
    have hinj : Function.Injective (F.map a b).f :=
      (show Function.LeftInverse _ (F.map a b).f from
        fromArcDGOn_toArcDGOn P hT (Matching.toArc P k r) a b).injective
    apply hinj
    rw [map_zero]
    exact ScalarWeightZero.zero_of_ne (C := matchingDisk hT r) hab (f.map F) hf
  exists_smul_id {a} f hf := by
    let F := noncrossingDGComparison P hT r
    have hinj : Function.Injective (F.map a a).f :=
      (show Function.LeftInverse _ (F.map a a).f from
        fromArcDGOn_toArcDGOn P hT (Matching.toArc P k r) a a).injective
    obtain ⟨t, ht⟩ := ScalarWeightZero.exists_smul_id (C := matchingDisk hT r) (f.map F) hf
    refine ⟨t, hinj ?_⟩
    rw [map_smul, F.map_id]
    exact ht

/-- The comparison from the normalized reduced foam cut to the normalized arc cut. -/
def normalizedFoamCutMap : GComplex.Hom (relativeComplex (foamMatchingDisk (k := k) P r))
    (normalizedComplex hT r) :=
  mapRelativeHom (noncrossingDGComparison P hT r)

/-- The normalized foam cut computes the normalized arc cohomology in every bidegree. -/
theorem normalizedFoamCutMap_quasiIso : (normalizedFoamCutMap hT r).QuasiIso :=
  mapRelativeHom_quasiIso _
    (mapHom_quasiIso_of_inverse _ _ (foam_arc_foam hT r) (arc_foam_arc hT r))

/-- A named foam identity closes to the same named matching identity (X l.1757–1762). -/
theorem normalizedFoamCutMap_identity (a : Matching m) :
    (normalizedFoamCutMap hT r).f ((relativeInsert (foamMatchingDisk (k := k) P r)).f
      (Hochschild.tensor _ (identityWord (foamMatchingDisk (k := k) P r) a))) =
      (normalizedInsert hT r).f (Hochschild.tensor _ (identityWord (matchingDisk hT r) a)) := by
  let F := noncrossingDGComparison P hT r
  exact (mapRelativeHom_insert F _).trans (congrArg (normalizedInsert hT r).f
    ((mapChains_tensor F _).trans (congrArg (Hochschild.tensor _) (Word.map_identityWord F a))))

/-- Normalize the unreduced cyclic foam cut and evaluate its coefficients and bar letters
in the arc basis. -/
def foamCutMap : GComplex.Hom (Unreduced.complex (foamMatchingDisk (k := k) P r))
    (normalizedComplex hT r) :=
  letI : ScalarWeightZero (foamMatchingDisk (k := k) P r) := foamScalarWeightZero hT r
  (normalizedFoamCutMap hT r).comp (mkQHom (foamMatchingDisk (k := k) P r))

/-- The comparison starts at the unreduced reduced-foam cyclic cut and includes
normalization, using the cyclic contraction on the foam Hom complexes. -/
theorem foamCutMap_quasiIso : (foamCutMap hT r).QuasiIso := by
  let : ScalarWeightZero (foamMatchingDisk (k := k) P r) := foamScalarWeightZero hT r
  change Function.Bijective ((normalizedFoamCutMap hT r).comp (mkQHom _)).mapH
  rw [Unreduced.mapH_comp]
  exact (normalizedFoamCutMap_quasiIso hT r).comp (mkQHom_quasiIso _)

end ExoticS4.Gl2.Annular
