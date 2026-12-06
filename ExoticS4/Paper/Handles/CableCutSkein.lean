import ExoticS4.Lib.Lasagna.Compress
import ExoticS4.Lib.Lasagna.Map
import ExoticS4.Paper.Manifold.CableCutSlab
import TauCeti.Geometry.Manifold.Orientation.OpenSubset

/-! # The signed skein return at the cable cut

Push forward the input balls and the full surface framing by the smooth deck
transition of the angular unfolding. This acts on signed skein classes with
arbitrary transported end germs and reads the empty filling at the vacuum.
-/

noncomputable section

namespace ExoticS4.KnotBar.CableBar

open Filter TopologicalSpace TauCeti.Manifold.Orientation

variable {V V' : Opens ℂ} {J : Opens ℝ} (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V)

/-- The smooth return preserves the restricted orientations on both banks
(X l.5840–5849, 5860–5861). -/
theorem cutSlabReturn_oriented (p : cutSlab V J) :
    IsOrientationPreservingAt (stdOrientation.restrict (cutSlab V J))
      (stdOrientation.restrict (cutSlab V' J)) (cutSlabReturn J hV) p :=
  (isOrientationPreservingAt_restrict_iff_of_comp_eq (A := slabNeg) rfl
    stdOrientation stdOrientation p).2
    (isOrientationPreservingAt_of_det_pos stdOrientation slabNeg
      (slabNeg_det.symm ▸ zero_lt_one) p.val)

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k}

/-- The signed lasagna skein transport on the actual cut geometry, with the
target end germ obtained by transporting the source (X l.5844–5849, 5860–5861).
Specializing the two opens gives either direction on the exchanged cuffs or
transport on the fixed cuff. -/
def cutSkeinReturn (c : SurfaceData (cutSlab V J)) :
    Skein A (cutSlab V J) (stdOrientation.restrict (cutSlab V J)) c ≃ₗ[k]
      Skein A (cutSlab V' J) (stdOrientation.restrict (cutSlab V' J))
        (c.map (cutSlabReturn J hV).toEquiv) :=
  Skein.mapEquiv (cutSlabReturn J hV) (cutSlabReturn_oriented hV) (c.isMapOf_map _)

/-- The return transports the framing and each input ball in the signed
skein presentation, preserving the input order, link and label
(X l.5844–5849, 5860–5861). -/
theorem cutSkeinReturn_mk {c : SurfaceData (cutSlab V J)}
    (F : Filling A.H (cutSlab V J) (stdOrientation.restrict (cutSlab V J)) c) :
    cutSkeinReturn hV c (Skein.mk F) =
      Skein.mk (F.map (cutSlabReturn J hV) (cutSlabReturn_oriented hV) (c.isMapOf_map _)) :=
  Skein.mapEquiv_mk _ _ _ F

/-- Every labelled input ball occupies exactly the same physical position
in the two readings of the slab (X l.5847–5849, 5860–5861). -/
theorem cutSkeinReturn_place_chart {c : SurfaceData (cutSlab V J)}
    (F : Filling A.H (cutSlab V J) (stdOrientation.restrict (cutSlab V J)) c)
    (i : Fin F.n) (s : ℝ) :
    placeSlab (s + 2 * Real.pi) ∘
        (F.map (cutSlabReturn J hV) (cutSlabReturn_oriented hV) (c.isMapOf_map _)).chart i =
      placeSlab s ∘ F.chart i :=
  funext fun x => placeSlab_return hV s (F.chart i x)

/-- The full transported normal defining function agrees on corresponding
points in the two placed readings (X l.5846–5849). -/
theorem cutSkeinReturn_surface_f {c : SurfaceData (cutSlab V J)}
    (F : Filling A.H (cutSlab V J) (stdOrientation.restrict (cutSlab V J)) c)
    (p : cutSlab V J) :
    (F.map (cutSlabReturn J hV) (cutSlabReturn_oriented hV) (c.isMapOf_map _)).surface.f
      (cutSlabReturn J hV p) = F.surface.f p := by
  simp

private theorem empty_isMapOf :
    (SurfaceData.empty (cutSlab V' J)).IsMapOf (cutSlabReturn J hV).toEquiv
      (SurfaceData.empty (cutSlab V J)) :=
  Eventually.of_forall fun _ => ⟨rfl, Iff.rfl⟩

/-- At empty ends the geometrically transported skein is the skein with
empty ends on the other bank (X l.5860–5861). -/
def cutVacuumReturn :
    Skein A (cutSlab V J) (stdOrientation.restrict (cutSlab V J))
      (SurfaceData.empty (cutSlab V J)) ≃ₗ[k]
    Skein A (cutSlab V' J) (stdOrientation.restrict (cutSlab V' J))
      (SurfaceData.empty (cutSlab V' J)) :=
  Skein.mapEquiv (cutSlabReturn J hV) (cutSlabReturn_oriented hV) (empty_isMapOf hV)

private def emptySlabFilling (A : LasagnaAlgebra k) (V : Opens ℂ) (J : Opens ℝ) :
    Filling A.H (cutSlab V J) (stdOrientation.restrict (cutSlab V J))
      (SurfaceData.empty (cutSlab V J)) :=
  Filling.empty _ _ _ (Eventually.of_forall fun _ => ⟨rfl, Set.notMem_empty _⟩)

/-- The chosen geometric vacuum class on a cut slab (X l.5860–5861). -/
def cutSlabVacuum (A : LasagnaAlgebra k) (V : Opens ℂ) (J : Opens ℝ) :
    Skein A (cutSlab V J) (stdOrientation.restrict (cutSlab V J))
      (SurfaceData.empty (cutSlab V J)) :=
  Skein.mk (emptySlabFilling A V J)

/-- The marked return reads the same empty filling at the upper bank
(X l.5860–5861). -/
theorem cutVacuumReturn_vacuum :
    cutVacuumReturn (A := A) hV (cutSlabVacuum A V J) = cutSlabVacuum A V' J := by
  rw [cutSlabVacuum, cutVacuumReturn, Skein.mapEquiv_mk]
  apply congrArg Skein.mk
  simp only [emptySlabFilling, Filling.empty, Filling.map, SurfaceData.map, SurfaceData.empty,
    Set.image_empty]
  congr 1
  exact funext fun i => i.elim0

end ExoticS4.KnotBar.CableBar
