module

public import ExoticS4.Lib.Movie.AdaptedMovie
public import ExoticS4.Lib.Movie.SurfacePasting

/-!
# Relative pasting of collared movie slabs

F l.596–601 and 698–713. Local motions are supported in the interiors of
their own height bands. Pasting uses the whole ordered defining map on
neighbourhoods of both pieces, as well as their shared carrier. The
adapted movie reader can assemble these relative realizations recursively
over the finite reading.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The carrier union and the defining map cut at the prescribed height. -/
def pasteAt (m : ℝ) (Sₗ Sᵣ : SurfaceData (SlabSpace V)) : SurfaceData (SlabSpace V) :=
  ⟨Sₗ.carrier ∪ Sᵣ.carrier, fun p => if p.1 ≤ m then Sₗ.f p else Sᵣ.f p⟩

omit [NormedSpace ℝ V] in
/-- Agreement throughout an open height collar gives genuine full-germ
pasting, including at the shared level itself (F l.698–713). -/
theorem pastes_pasteAt (m : ℝ) (Sₗ Sᵣ : SurfaceData (SlabSpace V))
    (hSl : Sₗ.carrier ⊆ Prod.fst ⁻¹' Iic m)
    (hSr : Sᵣ.carrier ⊆ Prod.fst ⁻¹' Ici m)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p : SlabSpace V, p.1 ∈ Ioo (m - δ) (m + δ) → Sₗ.f p = Sᵣ.f p) :
    SurfaceData.Pastes (pasteAt m Sₗ Sᵣ) Sₗ Sᵣ := by
  refine ⟨rfl, ?_, ?_⟩
  · have hnear : ∀ᶠ p : SlabSpace V in 𝓝ˢ Sₗ.carrier, p.1 < m + δ :=
      (isOpen_lt continuous_fst continuous_const).mem_nhdsSet.mpr
        (fun p hp => (hSl hp).trans_lt (lt_add_of_pos_right m hδ))
    filter_upwards [hnear] with p hp
    change (if p.1 ≤ m then Sₗ.f p else Sᵣ.f p) = Sₗ.f p
    split_ifs with hm
    · rfl
    · exact (h p ⟨by linarith [lt_of_not_ge hm], hp⟩).symm
  · have hnear : ∀ᶠ p : SlabSpace V in 𝓝ˢ Sᵣ.carrier, m - δ < p.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhdsSet.mpr
        (fun p hp => (sub_lt_self m hδ).trans_le (hSr hp))
    filter_upwards [hnear] with p hp
    change (if p.1 ≤ m then Sₗ.f p else Sᵣ.f p) = Sᵣ.f p
    split_ifs with hm
    · exact h p ⟨hp, hm.trans_lt (lt_add_of_pos_right m hδ)⟩
    · rfl

omit [NormedSpace ℝ V] in
/-- The actual embedded slabs on adjacent closed height intervals paste with
the original defining map on both sides (F l.587–598). -/
theorem pastes_embeddedSlab {M : Type*} (e : M → SlabSpace V) (normal : SlabSpace V → E2)
    (f : M → ℝ) {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    SurfaceData.Pastes (embeddedSlab e normal f a b)
      (embeddedSlab e normal f a m) (embeddedSlab e normal f m b) := by
  refine ⟨?_, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  simp only [embeddedSlab, ← image_union, ← preimage_union, Icc_union_Icc_eq_Icc ham hmb]

/-- A clip's support lies strictly between its two cuts. Its source carrier
is contained in the closed band. The target inherits this containment
because the local realization preserves height. -/
structure InteriorSupport {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (r : RelativeSlabRealization S T C) (a b : ℝ) : Prop where
  carrier : S.carrier ⊆ Prod.fst ⁻¹' Icc a b
  support : r.support ⊆ Prod.fst ⁻¹' Ioo a b

/-- A relative realization supplied with the support condition for pasting. -/
abbrev CollaredSlabRealization (S T : SurfaceData (SlabSpace V))
    (C : Set (SlabSpace V)) (a b : ℝ) :=
  {r : RelativeSlabRealization S T C // InteriorSupport r a b}

namespace CollaredSlabRealization

variable {S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  {a m b : ℝ}

/-- F l.596–598, 698–713. If placement already identifies the full germ,
the realization has empty support and is stationary on every cut collar. -/
def stationary {S T : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)} {a b : ℝ}
    (hS : S.carrier ⊆ Prod.fst ⁻¹' Icc a b) (h : T.SameGerm S) :
    CollaredSlabRealization S T C a b :=
  ⟨{ motion := Diffeotopy.refl (slabModel V) ∞ (SlabSpace V)
     support := ∅
     compact := isCompact_empty
     outside := fun t p _ => Diffeotopy.refl_apply (t, p)
     fixed := fun t p _ => Diffeotopy.refl_apply (t, p)
     height := fun t p => congrArg Prod.fst (Diffeotopy.refl_apply (t, p))
     germ := by
       rw [Diffeotopy.final_refl]
       exact h.trans ⟨(image_id _).symm, EventuallyEq.rfl⟩ },
    ⟨hS, empty_subset _⟩⟩


/-- Paste the actual ambient motions at the common cut. Compact supports,
height, relative collars and full defining germs all survive. The result
is again supported in the interior of the larger band, so it can be
pasted again (F l.596–601, 698–713). -/
def paste (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    CollaredSlabRealization S T C a b := by
  let Φ := l.val.motion.trans r.val.motion
  have hsupp : Disjoint l.val.support r.val.support := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    exact (not_lt_of_gt (r.property.support hq).1) (l.property.support hp).2
  have hleft : Disjoint Sₗ.carrier r.val.support := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    exact (not_lt_of_ge (l.property.carrier hp).2) (r.property.support hq).1
  have hright : Disjoint Sᵣ.carrier l.val.support := by
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    exact (not_lt_of_ge (r.property.carrier hp).1) (l.property.support hq).2
  have hgerm : T.SameGerm (S.map Φ.final.toEquiv) := by
    rw [show Φ.final = l.val.motion.final.trans r.val.motion.final from Diffeotopy.final_trans _ _]
    exact hs.transport ht l.val.motion.final.toHomeomorph r.val.motion.final.toHomeomorph
      l.val.compact.isClosed r.val.compact.isClosed hsupp
      (fun p hp => by
        simpa only [Diffeomorph.coe_toHomeomorph, Diffeotopy.final_apply] using
          l.val.outside 1 p hp)
      (fun p hp => by
        simpa only [Diffeomorph.coe_toHomeomorph, Diffeotopy.final_apply] using
          r.val.outside 1 p hp)
      hleft hright l.val.germ r.val.germ
  refine ⟨⟨Φ, l.val.support ∪ r.val.support, l.val.compact.union r.val.compact, ?_, ?_, ?_, hgerm⟩,
    ⟨?_, ?_⟩⟩
  · intro t p hp
    change (l.val.motion.trans r.val.motion) (t, p) = p
    rw [Diffeotopy.trans_apply, l.val.outside t p (fun hl => hp (Or.inl hl)),
      r.val.outside t p (fun hr => hp (Or.inr hr))]
  · intro t p hp
    change (l.val.motion.trans r.val.motion) (t, p) = p
    rw [Diffeotopy.trans_apply, l.val.fixed t p hp, r.val.fixed t p hp]
  · intro t p
    change ((l.val.motion.trans r.val.motion) (t, p)).1 = p.1
    rw [Diffeotopy.trans_apply, r.val.height, l.val.height]
  · rw [hs.carrier]
    intro p hp
    rcases hp with hl | hr
    · exact ⟨(l.property.carrier hl).1, (l.property.carrier hl).2.trans hmb⟩
    · exact ⟨ham.trans (r.property.carrier hr).1, (r.property.carrier hr).2⟩
  · intro p hp
    rcases hp with hl | hr
    · exact ⟨(l.property.support hl).1, (l.property.support hl).2.trans_le hmb⟩
    · exact ⟨ham.trans_lt (r.property.support hr).1, (r.property.support hr).2⟩

/-- On the left half of the height range the pasted path follows the
original left motion at every time. -/
theorem paste_apply_left (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ)
    (t : unitInterval) (p : SlabSpace V) (hp : p.1 ≤ m) :
    (l.paste r ham hmb hs ht).val.motion (t, p) = l.val.motion (t, p) := by
  change (l.val.motion.trans r.val.motion) (t, p) = _
  rw [Diffeotopy.trans_apply]
  refine r.val.outside _ _ fun h => ?_
  exact (not_lt_of_ge hp) (l.val.height t p ▸ (r.property.support h).1)

/-- On the right half of the height range the pasted path follows the
original right motion at every time. -/
theorem paste_apply_right (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ)
    (t : unitInterval) (p : SlabSpace V) (hp : m ≤ p.1) :
    (l.paste r ham hmb hs ht).val.motion (t, p) = r.val.motion (t, p) := by
  change (l.val.motion.trans r.val.motion) (t, p) = _
  rw [Diffeotopy.trans_apply, l.val.outside t p (fun h =>
    (not_lt_of_ge hp) (l.property.support h).2)]

/-- Both local motions and the pasted motion are stationary throughout
a common open height collar. Compactness gives one collar width for all
spatial points and all times. -/
theorem paste_fixed_collar (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t p, p.1 ∈ Metric.ball m δ →
      l.val.motion (t, p) = p ∧ r.val.motion (t, p) = p ∧
        (l.paste r ham hmb hs ht).val.motion (t, p) = p := by
  have hopen : IsOpen (Prod.fst '' (l.val.support ∪ r.val.support))ᶜ :=
    ((l.val.compact.union r.val.compact).image continuous_fst).isClosed.isOpen_compl
  have hm : m ∈ (Prod.fst '' (l.val.support ∪ r.val.support))ᶜ := by
    rintro ⟨p, hp, he⟩
    rcases hp with hl | hr
    · exact (lt_irrefl m) (he ▸ (l.property.support hl).2)
    · exact (lt_irrefl m) (he ▸ (r.property.support hr).1)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen m hm
  refine ⟨δ, hδ, fun t p hp => ?_⟩
  have h : p ∉ l.val.support ∪ r.val.support := fun hz => hball hp ⟨p, hz, rfl⟩
  exact ⟨l.val.outside t p (fun hl => h (Or.inl hl)), r.val.outside t p (fun hr => h (Or.inr hr)),
    (l.paste r ham hmb hs ht).val.outside t p h⟩

end CollaredSlabRealization

namespace AdaptedMovie

open Gl2.Tangle

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {T : LocalTemplates P k Label}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {G : MovieTrace T V} {f : M → ℝ} {e : M → SlabSpace V} {normal : SlabSpace V → E2} {C : Set V}
  {C₀ : Type} {B : DiagramBoundary C₀}

/-- Each leaf of an adapted reading has interior support. Each append
has ordered cut heights and the actual pasted defining map of its trace.
The target germ compatibility follows from the common embedded slab. -/
def HasCollaredPasting {a b : ℝ} {D E' : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E') : Prop :=
  match A with
  | .regular _ _ _ _ _ _ _ r => InteriorSupport r a b
  | .morse _ _ _ _ _ _ r => InteriorSupport r a b
  | .append (m := m) left right =>
      a ≤ m ∧ m ≤ b ∧
        SurfaceData.Pastes (G.trace a b (.then left.readMovie right.readMovie))
          (G.trace a m left.readMovie) (G.trace m b right.readMovie) ∧
        left.HasCollaredPasting ∧ right.HasCollaredPasting

/-- A finite adapted reading with the stated relative seam data realizes the
full band. Each join is constructed from the two supplied motions, so no
pasting operation is an input (F l.587–601, 698–713). -/
def realizeCollared {a b : ℝ} {D E' : FramedDiagram P k B}
    (A : AdaptedMovie I G f e normal C a b D E') (h : A.HasCollaredPasting) :
    CollaredSlabRealization (G.trace a b A.readMovie)
      (embeddedSlab e normal f a b) (univ ×ˢ C) a b :=
  match A with
  | .regular _ _ _ _ _ _ _ r => ⟨r, h⟩
  | .morse _ _ _ _ _ _ r => ⟨r, h⟩
  | .append left right =>
      (left.realizeCollared h.2.2.2.1).paste (right.realizeCollared h.2.2.2.2)
        h.1 h.2.1 h.2.2.1 (pastes_embeddedSlab e normal f h.1 h.2.1)

end AdaptedMovie

end ExoticS4.Movie
