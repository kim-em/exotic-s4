/-
A global regular continuation through the input boundaries (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.NormalFraming
public import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Continuing a filling through its input boundaries

The original defining function gives one smooth regular sheet on a neighbourhood
of the entire carrier, including the input boundaries. The carrier is exactly
that sheet with the original open holes removed. The sheet may extend into holes;
no cap, new label or new framing is chosen. Its atlas is boundaryless, whereas the
punctured carrier still needs a half-space atlas.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {S : SurfaceData W} {hole : Set W}

/-- A regular continuation with the same defining map. Outside the holes its zero
set is precisely the supplied carrier (F l.590-598). -/
structure RegularContinuation (S : SurfaceData W) (hole : Set W) where
  /-- One open neighbourhood of the entire original carrier. -/
  domain : TopologicalSpace.Opens W
  cover : S.carrier ⊆ domain
  smooth : ∀ x : domain, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f (x : W)
  regular : ∀ x : domain, IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)
  carrier_iff : ∀ x, x ∈ S.carrier ↔ x ∈ domain ∧ S.f x = 0 ∧ x ∉ hole

/-- F l.590-598: a single open regular continuation covers every carrier point,
including all input boundaries. No smoothness away from this neighbourhood is used. -/
theorem exists_regularContinuation (hS : IsFramedSurface S hole) :
    Nonempty (RegularContinuation S hole) := by
  obtain ⟨U, hU, hSU, hgood⟩ := hS.exists_open_germ
  have hreg (x : W) (hx : x ∈ S.carrier) :
      x ∈ interior {y | IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f y} := by
    exact mem_interior_iff_mem_nhds.mpr
      ((isRegularPoint_iff.mpr (hS.submersion x hx)).eventually_isRegularPoint
        (hS.contMDiffAt hx) (by simp))
  refine ⟨{ domain := ⟨U ∩ interior {y | IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f y},
              hU.inter isOpen_interior⟩
            cover := fun x hx => ⟨hSU hx, hreg x hx⟩
            smooth := fun x => (hgood x x.property.1).1
            regular := fun x => interior_subset x.property.2
            carrier_iff := ?_ }⟩
  exact fun x => ⟨fun hx => ⟨⟨hSU hx, hreg x hx⟩, hS.f_eq_zero x hx,
      fun hh => Set.disjoint_left.mp hS.disjoint hx hh⟩,
    fun hx => ((hgood x hx.1.1).2 hx.2.1).resolve_right hx.2.2⟩

namespace RegularContinuation

variable (C : RegularContinuation S hole)

include C in
omit [IsManifold (𝓡 4) ∞ W] in
/-- Conversely, a closed punctured regular sheet has all the original framed-germ
conditions. In particular no condition on defining-map values deep inside holes is imposed. -/
theorem isFramedSurface (hclosed : IsClosed S.carrier) : IsFramedSurface S hole where
  isClosed := hclosed
  disjoint := Set.disjoint_left.mpr fun x hx => ((C.carrier_iff x).mp hx).2.2
  f_eq_zero x hx := ((C.carrier_iff x).mp hx).2.1
  smooth := (show ∀ᶠ x in 𝓝ˢ S.carrier, x ∈ C.domain from
    C.domain.isOpen.mem_nhdsSet.mpr C.cover).mono fun x hx => C.smooth ⟨x, hx⟩
  zeros := (show ∀ᶠ x in 𝓝ˢ S.carrier, x ∈ C.domain from
    C.domain.isOpen.mem_nhdsSet.mpr C.cover).mono fun x hx hz => by
      by_cases hh : x ∈ hole
      · exact Or.inr hh
      · exact Or.inl ((C.carrier_iff x).mpr ⟨hx, hz, hh⟩)
  submersion x hx := isRegularPoint_iff.mp (C.regular ⟨x, C.cover hx⟩)


/-- The uncut regular sheet, with its original ambient defining map. -/
def sheet : SurfaceData W := ⟨{x | x ∈ C.domain ∧ S.f x = 0}, S.f⟩

/-- The continuation's zero set is regular on its whole open domain. -/
def regularPatch : RegularPatch C.sheet where
  domain := C.domain
  zero_iff x := ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  smooth := C.smooth
  regular x _ := C.regular x

omit [IsManifold (𝓡 4) ∞ W] in
/-- Every point of the continued sheet lies in its regular patch. -/
theorem sheet_cover : C.sheet.carrier ⊆ C.regularPatch.domain := fun _ h => h.1

omit [IsManifold (𝓡 4) ∞ W] in
/-- Cutting the continued sheet by the original holes recovers the carrier exactly. -/
theorem carrier_eq : S.carrier = C.sheet.carrier \ hole :=
  Set.ext fun x => by
    simpa only [sheet, Set.mem_sdiff, Set.mem_ofPred_eq, and_assoc] using C.carrier_iff x

omit [IsManifold (𝓡 4) ∞ W] in
/-- The original carrier is the punctured sheet with exactly its original topology.
This identification does not yet install a half-space atlas on that punctured sheet. -/
def carrierHomeomorph : S.carrier ≃ₜ {x : C.sheet.carrier // (x : W) ∉ hole} where
  toFun x := ⟨⟨x, ((C.carrier_iff x).mp x.property).1,
    ((C.carrier_iff x).mp x.property).2.1⟩, ((C.carrier_iff x).mp x.property).2.2⟩
  invFun x := ⟨x.val.val, (C.carrier_iff x.val.val).mpr
    ⟨x.val.property.1, x.val.property.2, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- One global smooth atlas covers the uncut sheet across every input boundary. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (Fin 2 → ℝ) C.sheet.carrier :=
  C.regularPatch.chartedSpaceOfCover C.sheet_cover

/-- F l.590-598: the continuation is a smooth embedded two-manifold. -/
theorem isManifold : letI := C.chartedSpace
    IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ C.sheet.carrier :=
  C.regularPatch.isManifoldOfCover C.sheet_cover

/-- The global continuation embeds in the original ambient four-manifold. -/
theorem isSmoothEmbedding : letI := C.chartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞
      (Subtype.val : C.sheet.carrier → W) :=
  C.regularPatch.isSmoothEmbeddingOfCover C.sheet_cover

/-- The tangent planes, also at the original boundary points, are the kernels of
exactly the original normal defining differential (F l.596-598). -/
theorem range_mfderiv : letI := C.chartedSpace
    ∀ x : C.sheet.carrier,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : C.sheet.carrier → W) x).range =
        (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f (x : W)).ker :=
  C.regularPatch.range_mfderivOfCover C.sheet_cover

end RegularContinuation

/-- The exact global dictionary for the original germ conditions, with arbitrary
holes: a closed carrier and a regular continuation cutting out that carrier. -/
theorem isFramedSurface_iff_regularContinuation : IsFramedSurface S hole ↔
    IsClosed S.carrier ∧ Nonempty (RegularContinuation S hole) :=
  ⟨fun h => ⟨h.isClosed, exists_regularContinuation h⟩,
    fun h => h.2.elim fun C => C.isFramedSurface h.1⟩

end ExoticS4.Movie
