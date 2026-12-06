module

public import ExoticS4.Lib.Movie.TraceAssembly

/-!
# Padded joins from realized cuts

F l.596–601 and 698–713. Independent collared realizations in one chart
identify the complete normal germ at their common physical cut. When the
padded templates are locally the zero sheets of their defining equations,
this determines the open seam used to reassemble the decorated pieces.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Gl2.Tangle
open scoped Topology

variable {V : Type} [NormedAddCommGroup V]

namespace PaddedMovieSeam

/-- The untrimmed continuation of a clip is cut out by its own ordered
normal equation near the cut, on both sides of the level (F l.698–713). -/
def HasZeroSheetAtCut (S : SurfaceData (SlabSpace V)) (m : ℝ) : Prop :=
  ∀ᶠ p in 𝓝ˢ (traceOn S {m}).carrier, p ∈ S.carrier ↔ S.f p = 0

/-- A common full germ of the section yields a genuine open padding when
both extensions use the local zero sheet of their defining equations
(F l.596–598 and 698–713). -/
def ofCutGerm {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (h : (traceOn L {m}).SameGerm (traceOn R {m}))
    (hL : HasZeroSheetAtCut L m) (hR : HasZeroSheetAtCut R m) :
    PaddedMovieSeam L R m :=
  let E := {p | (p ∈ L.carrier ↔ p ∈ R.carrier) ∧ L.f p = R.f p}
  have hr : ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ R.carrier ↔ R.f p = 0 := h.1.symm ▸ hR
  have hnear : ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ E :=
    ((hL.and hr).and h.2).mono fun _ ⟨⟨hl, hr⟩, he⟩ =>
      ⟨hl.trans (he ▸ hr.symm), he⟩
  have hcover : (traceOn L {m}).carrier ⊆ interior E :=
    subset_interior_iff_mem_nhdsSet.mpr hnear
  { padding := ⟨interior E, isOpen_interior⟩
    covers := fun p hp => hcover (hp.1.elim (fun hl => ⟨hl, hp.2⟩)
      (fun hr => h.1.symm ▸ (show p ∈ (traceOn R {m}).carrier from ⟨hr, hp.2⟩)))
    agrees := fun _ hp => interior_subset hp }

/-- The zero-sheet condition survives pasting at a compatible cut. Thus the
padded join can serve as an extended clip at the same physical cut
(F l.698–713). -/
theorem join_hasZeroSheetAtCut {L R : SurfaceData (SlabSpace V)} {m : ℝ}
    (seam : PaddedMovieSeam L R m) (hL : HasZeroSheetAtCut L m) :
    HasZeroSheetAtCut (joinTrace L R m) m := by
  have hc : (traceOn (joinTrace L R m) {m}).carrier = (traceOn L {m}).carrier := by
    simpa only [Icc_self, ← seam.atCut.1, union_self] using
      (join_carrier (L := L) (R := R) (m := m) le_rfl le_rfl)
  have hpad : ∀ᶠ p in 𝓝ˢ (traceOn L {m}).carrier, p ∈ seam.padding :=
    seam.padding.isOpen.mem_nhdsSet.mpr fun _ hp => seam.covers ⟨Or.inl hp.1, hp.2⟩
  have h := joinTrace_agree (L := L) (R := R) (S := L) m
    (fun _ _ => ⟨Iff.rfl, rfl⟩) fun p hp => ⟨(seam.agrees p hp).1.symm, (seam.agrees p hp).2.symm⟩
  change ∀ᶠ p in 𝓝ˢ (traceOn (joinTrace L R m) {m}).carrier,
    p ∈ (joinTrace L R m).carrier ↔ (joinTrace L R m).f p = 0
  rw [hc]
  exact (hpad.and hL).mono fun p ⟨hp, hz⟩ => (h p hp).1.trans (hz.trans ((h p hp).2 ▸ Iff.rfl))

end PaddedMovieSeam

namespace MovieTrace.Templates

variable [NormedSpace ℝ V]
  {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C : Type} {B : DiagramBoundary C}
  {D E F : FramedDiagram P k B}
  {M : Type*} {e : M → SlabSpace V} {f : M → ℝ}
  {normal : SlabSpace V → E2} {protectedSet : Set (SlabSpace V)}
  {a m b : ℝ}

/-- Derive the physical seam for two independently collared readings of the
same embedded surface at the same cut. Both ambient paths may move their
interiors. Their supports and full normal germs give agreement at the cut,
and the padded zero equations then give agreement on an open neighbourhood
(F l.596–601, 698–713). -/
def realizedCutSeam (G : Templates T V) (l : FramedMovie T D E) (r : FramedMovie T E F)
    (ham : a ≤ m) (hmb : m ≤ b) (hheight : ∀ x, (e x).1 = f x)
    (left : CollaredSlabRealization ((ofTemplates G).trace a m l)
      (embeddedSlab e normal f a m) protectedSet a m)
    (right : CollaredSlabRealization ((ofTemplates G).trace m b r)
      (embeddedSlab e normal f m b) protectedSet m b)
    (hL : PaddedMovieSeam.HasZeroSheetAtCut (G.extend a m l) m)
    (hR : PaddedMovieSeam.HasZeroSheetAtCut (G.extend m b r) m) :
    PaddedMovieSeam (G.extend a m l) (G.extend m b r) m :=
  PaddedMovieSeam.ofCutGerm (by
    have hl : ({m} : Set ℝ) ⊆ Icc a m := singleton_subset_iff.mpr ⟨ham, le_rfl⟩
    have hr : ({m} : Set ℝ) ⊆ Icc m b := singleton_subset_iff.mpr ⟨le_rfl, hmb⟩
    have h := left.sameGerm_onCommonCuts right hheight {m} hl hr
      (Set.disjoint_left.mpr fun _ hx hy => lt_irrefl m ((mem_singleton_iff.mp hx) ▸ hy.2))
      (Set.disjoint_left.mpr fun _ hx hy => lt_irrefl m ((mem_singleton_iff.mp hx) ▸ hy.1))
    change (traceOn ((ofTemplates G).trace a m l) {m}).SameGerm
      (traceOn ((ofTemplates G).trace m b r) {m}) at h
    simpa only [ofTemplates, traceOn_traceOn, inter_eq_right.mpr hl, inter_eq_right.mpr hr]
      using h) hL hR

/-- A recut joins at the original physical height once the two chosen clips
realize their actual subbands with stationary collars. This supplies the
subdivision of the new composite used when moving a cut through a regular
tail (F l.596–601, 692–713). -/
theorem subdivision_of_realized_cut (G : Templates T V)
    (l : FramedMovie T D E) (r : FramedMovie T E F) (hc : G.cut a b l r = m)
    (ham : a ≤ m) (hmb : m ≤ b) (hheight : ∀ x, (e x).1 = f x)
    (left : CollaredSlabRealization ((ofTemplates G).trace a m l)
      (embeddedSlab e normal f a m) protectedSet a m)
    (right : CollaredSlabRealization ((ofTemplates G).trace m b r)
      (embeddedSlab e normal f m b) protectedSet m b)
    (hL : PaddedMovieSeam.HasZeroSheetAtCut (G.extend a m l) m)
    (hR : PaddedMovieSeam.HasZeroSheetAtCut (G.extend m b r) m) :
    (ofTemplates G).Subdivision a m b (.then l r) l r :=
  ofTemplates_subdivision G l r hc ham hmb
    (G.realizedCutSeam l r ham hmb hheight left right hL hR)

end MovieTrace.Templates

end ExoticS4.Movie
