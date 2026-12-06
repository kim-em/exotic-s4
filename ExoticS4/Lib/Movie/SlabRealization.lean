/-
Relative framed slab certificates consumed by adapted movies (F l.587-598).
-/
module

public import ExoticS4.Lib.Movie.SpatialSlabs
public import ExoticS4.Lib.Movie.MorseSlabs
public import ExoticS4.Lib.Movie.GermTransport
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation

/-!
# Relative slab realization

These certificates retain actual ambient paths and equality of complete defining
normal germs. Their existence is not asserted. In particular, intrinsic Morse
charts alone cannot construct a certificate for a frozen oriented/framed template.
All certificates below are consumed by `AdaptedMovie`, rather than being another
scalar-height endpoint.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The movie ambient space has an explicit height coordinate. -/
abbrev SlabSpace (V : Type*) := ℝ × V

/-- Its product smooth structure. -/
abbrev slabModel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)

/-- An actual relative framed ambient realization of a clip. Orientation is
preserved by the ambient path; the full normal defining germ is transported.
The protected set may include exterior points, collars and coupon neighbourhoods. -/
structure RelativeSlabRealization (source target : SurfaceData (SlabSpace V))
    (collars : Set (SlabSpace V)) where
  /-- The actual ambient path realizing this framed clip. -/
  motion : Diffeotopy (slabModel V) ∞ (SlabSpace V)
  /-- One compact support for the entire ambient path. -/
  support : Set (SlabSpace V)
  compact : IsCompact support
  outside : ∀ t, ∀ p ∉ support, motion (t, p) = p
  fixed : ∀ t, ∀ p ∈ collars, motion (t, p) = p
  height : ∀ t p, (motion (t, p)).1 = p.1
  germ : target.SameGerm (source.map motion.final.toEquiv)

namespace RelativeSlabRealization

variable {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  (r : RelativeSlabRealization S T C)

/-- No framing is recovered from a ledger: the complete defining map is pulled
back along the actual final ambient diffeomorphism (F l.596-598). -/
theorem pulls_back_germ :
    ∀ᶠ p in 𝓝ˢ S.carrier, T.f (r.motion.final p) = S.f p :=
  ((SurfaceData.sameGerm_map_iff S T r.motion.final.toHomeomorph).mp r.germ).2

/-- Every intermediate ambient map preserves the supplied orientation. -/
theorem orientation [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (o : TauCeti.Manifold.Orientation (slabModel V) (SlabSpace V) ι)
    (t : unitInterval) (p : SlabSpace V) :
    o.IsOrientationPreservingAt o (r.motion.timeSlice t) p :=
  r.motion.isOrientationPreservingAt_timeSlice (by simp) o t p

end RelativeSlabRealization

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {f : M → ℝ} {a b : ℝ}

/-- The entire embedded closed band, with the original ambient defining map.
Compactness is supplied for the saturated source band, never an arbitrary portion. -/
def embeddedSlab (e : M → SlabSpace V) (normal : SlabSpace V → E2)
    (f : M → ℝ) (a b : ℝ) : SurfaceData (SlabSpace V) :=
  ⟨e '' (f ⁻¹' Icc a b), normal⟩

/-- The literal product over the lower spatial level, including its full defining
map. The permitted upper endpoint identification is the supplied spatial motion. -/
def lowerProduct (e : M → SlabSpace V) (normal : SlabSpace V → E2)
    (f : M → ℝ) (a b : ℝ) : SurfaceData (SlabSpace V) :=
  ⟨Icc a b ×ˢ ((fun x => (e x).2) '' (f ⁻¹' {a})), fun p => normal (a, p.2)⟩

/-- F l.587-598: simultaneous ambient product data with the exact intrinsic
flow paths. The normal-germ condition is essential and is not a consequence of
height regularity. No claim is made that both unequal spatial ends are fixed. -/
structure RegularSlabProduct (e : M → SlabSpace V) (normal : SlabSpace V → E2)
    (D : RegularSlabFlow I f a b) (C : Set V) where
  /-- The spatial family following the stored intrinsic flow exactly. -/
  spatial : SpatialTransport V a C
  /-- The compact height clock used to suspend that family. -/
  clock : SlabClock a b
  paths : ∀ x, f x = a → ∀ s ∈ Icc a b,
    spatial.motion s (e x).2 = (e (D.flow (a - s) x)).2
  /-- Equality of carriers is proved from `paths`; framing extension is additional. -/
  normal_germ : (embeddedSlab e normal f a b).f =ᶠ[
    𝓝ˢ (embeddedSlab e normal f a b).carrier]
    ((lowerProduct e normal f a b).map (spatial.ambientMotion clock).final.toEquiv).f

namespace RegularSlabProduct

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {e : M → SlabSpace V} {normal : SlabSpace V → E2}
  {D : RegularSlabFlow I f a b} {C : Set V}
  (P : RegularSlabProduct e normal D C)
  (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
  (hheight : ∀ x, (e x).1 = f x)

include hf hab hheight

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The suspended map follows the stored path, at every point of the product. -/
theorem final_productPoint {x : M} (hx : f x = a) {s : ℝ} (hs : s ∈ Icc a b) :
    (P.spatial.ambientMotion P.clock).final (s, (e x).2) =
      e (D.flow (a - s) x) := by
  exact (P.spatial.final_on_band P.clock hs _).trans
    (Prod.ext ((hheight _).trans (D.height_ascending hf hab hx hs)).symm
      (P.paths x hx s hs))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Simultaneous equality of the whole embedded band and transported product. -/
theorem carrier_eq : (embeddedSlab e normal f a b).carrier =
    (P.spatial.ambientMotion P.clock).final '' (lowerProduct e normal f a b).carrier := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    let q := D.bandProduct hf hab ⟨x, hx⟩
    refine ⟨((q.2 : ℝ), (e q.1).2), ⟨q.2.property, ⟨q.1, q.1.property, rfl⟩⟩, ?_⟩
    exact (P.final_productPoint hf hab hheight q.1.property q.2.property).trans
      (by
        simpa only [q, RegularSlabFlow.bandProduct, Flow.coe_bandHomeomorph_symm_apply] using
          (congrArg (fun z : f ⁻¹' Icc a b => e z)
            ((D.bandProduct hf hab).symm_apply_apply ⟨x, hx⟩)))
  · rintro ⟨⟨s, y⟩, ⟨hs, x, hx, rfl⟩, rfl⟩
    exact ⟨D.flow (a - s) x,
      show f (D.flow (a - s) x) ∈ Icc a b from
        (D.height_ascending hf hab hx (show s ∈ Icc a b from hs)).symm ▸ hs,
      (P.final_productPoint hf hab hheight hx hs).symm⟩

/-- F l.587-598: the supplied spatial family and extending normal germ give an
actual simultaneous relative ambient realization of the whole product band. -/
def realization : RelativeSlabRealization (lowerProduct e normal f a b)
    (embeddedSlab e normal f a b) (Set.univ ×ˢ C) where
  motion := P.spatial.ambientMotion P.clock
  support := P.clock.window ×ˢ P.spatial.support
  compact := P.clock.compact.prod P.spatial.compact
  outside := P.spatial.ambientMotion_outside P.clock
  fixed := fun t p hp => P.spatial.ambientMotion_fixed P.clock t p.1 hp.2
  height := P.spatial.ambientMotion_height P.clock
  germ := ⟨P.carrier_eq hf hab hheight, P.normal_germ⟩

end RegularSlabProduct

end ExoticS4.Movie
