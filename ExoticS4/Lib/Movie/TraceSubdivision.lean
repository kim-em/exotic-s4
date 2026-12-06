module

public import ExoticS4.Lib.Movie.PresentationRecut

/-!
# Subdivision of a framed trace

F l.582–586 and 692–700. Cutting a placed trace retains its ordered normal
equation up to and across the cut. The converse uses the two full defining
germs and coverage at the common cut; it applies to supplied nonstationary
traces as well as to height products.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Topology

variable {V : Type} [NormedAddCommGroup V]

/-- Restrict the carrier to a set of heights and retain the ambient defining map
(F l.692–700). -/
def traceOn (S : SurfaceData (SlabSpace V)) (levels : Set ℝ) :
    SurfaceData (SlabSpace V) :=
  S.restrictRegion (Prod.fst ⁻¹' levels)

omit [NormedAddCommGroup V] in
/-- Cutting at a finer set of heights is intersection of height regions
(F l.692–700). -/
theorem traceOn_traceOn (S : SurfaceData (SlabSpace V)) (levels more : Set ℝ) :
    traceOn (traceOn S levels) more = traceOn S (levels ∩ more) := by
  simp only [traceOn, SurfaceData.restrictRegion, preimage_inter, inter_assoc]

/-- Full germ agreement passes to every closed or open cut region
(F l.596–600 and 692–700). -/
theorem traceOn_sameGerm {S T : SurfaceData (SlabSpace V)}
    (h : S.SameGerm T) (levels : Set ℝ) :
    (traceOn S levels).SameGerm (traceOn T levels) :=
  ⟨congrArg (· ∩ Prod.fst ⁻¹' levels) h.1, h.2.filter_mono (nhdsSet_mono inter_subset_left)⟩

/-- The two restrictions of a single trace paste with its unchanged ambient
equation at every height, including the new seam (F l.692–700). -/
theorem pastes_traceOn (S : SurfaceData (SlabSpace V)) {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) :
    SurfaceData.Pastes (traceOn S (Icc a b))
      (traceOn S (Icc a m)) (traceOn S (Icc m b)) :=
  ⟨by simp only [traceOn, SurfaceData.restrictRegion, ← inter_union_distrib_left,
    ← preimage_union, Icc_union_Icc_eq_Icc ham hmb],
    EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- If a whole trace pastes two placed pieces, each placed piece agrees with
the corresponding restriction provided both pieces contain the same section
at the shared level. A cut requires this last condition as well as the two
normal-germ equations (F l.692–700). -/
theorem traceOn_of_pastes {S L R : SurfaceData (SlabSpace V)} {a m b : ℝ}
    (h : SurfaceData.Pastes S L R) (hL : L.carrier ⊆ Prod.fst ⁻¹' Icc a m)
    (hR : R.carrier ⊆ Prod.fst ⁻¹' Icc m b)
    (hm : (traceOn L {m}).carrier = (traceOn R {m}).carrier) :
    (traceOn S (Icc a m)).SameGerm L ∧ (traceOn S (Icc m b)).SameGerm R := by
  have left : (traceOn S (Icc a m)).carrier = L.carrier := by
    ext p
    change p ∈ S.carrier ∩ Prod.fst ⁻¹' Icc a m ↔ p ∈ L.carrier
    rw [h.carrier]
    refine ⟨fun ⟨hp, ht⟩ => hp.elim id (fun hpR => ?_), fun hp => ⟨Or.inl hp, hL hp⟩⟩
    have hs : p ∈ (traceOn R {m}).carrier := ⟨hpR, le_antisymm ht.2 (hR hpR).1⟩
    exact (hm.symm ▸ hs).1
  have right : (traceOn S (Icc m b)).carrier = R.carrier := by
    ext p
    change p ∈ S.carrier ∩ Prod.fst ⁻¹' Icc m b ↔ p ∈ R.carrier
    rw [h.carrier]
    refine ⟨fun ⟨hp, ht⟩ => hp.elim (fun hpL => ?_) id, fun hp => ⟨Or.inr hp, hR hp⟩⟩
    have hs : p ∈ (traceOn L {m}).carrier := ⟨hpL, le_antisymm (hL hpL).2 ht.1⟩
    exact (hm ▸ hs).1
  exact ⟨⟨left, left.symm ▸ h.left_defining⟩, ⟨right, right.symm ▸ h.right_defining⟩⟩

/-- If two clips are precisely the restrictions of a placed trace, they
paste to that trace and carry its full germ at their common cut
(F l.692–700). -/
theorem pastes_of_traceOn {S L R : SurfaceData (SlabSpace V)} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b) (hS : S.carrier ⊆ Prod.fst ⁻¹' Icc a b)
    (hL : (traceOn S (Icc a m)).SameGerm L)
    (hR : (traceOn S (Icc m b)).SameGerm R) :
    SurfaceData.Pastes S L R ∧ (traceOn L {m}).SameGerm (traceOn R {m}) := by
  have hcover : (traceOn S (Icc a b)).carrier = S.carrier := inter_eq_left.mpr hS
  have hleft : Icc a m ∩ ({m} : Set ℝ) = {m} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr ⟨ham, le_rfl⟩)
  have hright : Icc m b ∩ ({m} : Set ℝ) = {m} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr ⟨le_rfl, hmb⟩)
  refine ⟨⟨hcover.symm.trans ((pastes_traceOn S ham hmb).carrier.trans
      (congrArg₂ (· ∪ ·) hL.1 hR.1)), hL.1 ▸ hL.2, hR.1 ▸ hR.2⟩, ?_⟩
  have left := traceOn_sameGerm hL {m}
  have right := traceOn_sameGerm hR {m}
  rw [traceOn_traceOn, hleft] at left
  rw [traceOn_traceOn, hright] at right
  exact left.symm.trans right

/-- Moving parentheses across two existing cuts preserves the full germ
when both pastings use the very same three placed clips (F l.601–605). -/
theorem sameGerm_reassociate {S T L M R LM MR : SurfaceData (SlabSpace V)}
    (hS : SurfaceData.Pastes S LM R) (hLM : SurfaceData.Pastes LM L M)
    (hT : SurfaceData.Pastes T L MR) (hMR : SurfaceData.Pastes MR M R) :
    S.SameGerm T := by
  have hL : L.carrier ⊆ LM.carrier := hLM.carrier.symm ▸ subset_union_left
  have hML : M.carrier ⊆ LM.carrier := hLM.carrier.symm ▸ subset_union_right
  have hMR' : M.carrier ⊆ MR.carrier := hMR.carrier.symm ▸ subset_union_left
  have hR : R.carrier ⊆ MR.carrier := hMR.carrier.symm ▸ subset_union_right
  refine ⟨by rw [hS.carrier, hLM.carrier, hT.carrier, hMR.carrier, union_assoc], ?_⟩
  simp only [EventuallyEq, hS.carrier, hLM.carrier, nhdsSet_union, eventually_sup]
  exact ⟨⟨((hS.left_defining.filter_mono (nhdsSet_mono hL)).trans
      hLM.left_defining).trans hT.left_defining.symm,
    ((hS.left_defining.filter_mono (nhdsSet_mono hML)).trans hLM.right_defining).trans
      ((hT.right_defining.filter_mono (nhdsSet_mono hMR')).trans hMR.left_defining).symm⟩,
    hS.right_defining.trans
      ((hT.right_defining.filter_mono (nhdsSet_mono hR)).trans hMR.right_defining).symm⟩

/-- The stationary height product of a spatial section, using the section's
entire ordered normal equation, including off the carrier (F l.589–598). -/
def productTrace (S : SurfaceData V) (levels : Set ℝ) : SurfaceData (SlabSpace V) :=
  ⟨levels ×ˢ S.carrier, S.f ∘ Prod.snd⟩

omit [NormedAddCommGroup V] in
/-- Cutting a product restricts only its height interval (F l.589–598, 692–700). -/
theorem traceOn_productTrace (S : SurfaceData V) (levels more : Set ℝ) :
    traceOn (productTrace S levels) more = productTrace S (levels ∩ more) := by
  apply congrArg (fun K => SurfaceData.mk K (S.f ∘ Prod.snd))
  exact Set.ext fun _ =>
    ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

omit [NormedAddCommGroup V] in
/-- A section anywhere in a padded height product is the same spatial
section, with the same defining function for all nearby normal fibers
(F l.589–598, 692–700). -/
theorem traceOn_productTrace_of_subset (S : SurfaceData V) {levels more : Set ℝ}
    (h : more ⊆ levels) :
    traceOn (productTrace S levels) more = productTrace S more := by
  rw [traceOn_productTrace, inter_eq_right.mpr h]

section Movies

variable {R : Type*} [CommRing R] {P : Gl2.Pigments R} {k Label : Type*}
  {T : LocalTemplates P k Label} {C₀ : Type} {B : DiagramBoundary C₀}

namespace MovieTrace

/-- The geometric law for a subdivision of a particular movie and its
placed traces. The clips have the same decorated middle diagram by
construction. Their full germs must be the actual restrictions of the
whole movie (F l.582–586, 692–700). -/
structure Subdivision (G : MovieTrace T V) (a m b : ℝ)
    {D E F : FramedDiagram P k B} (whole : FramedMovie T D F)
    (left : FramedMovie T D E) (right : FramedMovie T E F) : Prop where
  left_order : a ≤ m
  right_order : m ≤ b
  whole_band : (G.trace a b whole).carrier ⊆ Prod.fst ⁻¹' Icc a b
  left_germ : (traceOn (G.trace a b whole) (Icc a m)).SameGerm (G.trace a m left)
  right_germ : (traceOn (G.trace a b whole) (Icc m b)).SameGerm (G.trace m b right)

namespace Subdivision

variable {G : MovieTrace T V} {a m b : ℝ} {D E F : FramedDiagram P k B}
  {whole : FramedMovie T D F} {left : FramedMovie T D E} {right : FramedMovie T E F}

/-- A physical seam implies the subdivision law once the trace is pasted
and both placed pieces cover the same carrier at the cut (F l.692–700). -/
theorem of_pastes (ham : a ≤ m) (hmb : m ≤ b)
    (h : SurfaceData.Pastes (G.trace a b whole) (G.trace a m left) (G.trace m b right))
    (hL : (G.trace a m left).carrier ⊆ Prod.fst ⁻¹' Icc a m)
    (hR : (G.trace m b right).carrier ⊆ Prod.fst ⁻¹' Icc m b)
    (hm : (traceOn (G.trace a m left) {m}).carrier =
      (traceOn (G.trace m b right) {m}).carrier) : G.Subdivision a m b whole left right :=
  let ⟨hl, hr⟩ := traceOn_of_pastes h hL hR hm
  ⟨ham, hmb, fun _ hp => (h.carrier ▸ hp).elim
    (fun hp => ⟨(hL hp).1, (hL hp).2.trans hmb⟩)
    (fun hp => ⟨ham.trans (hR hp).1, (hR hp).2⟩), hl, hr⟩

/-- The two placed submovies paste to the original trace and retain its
full normal germ at the shared decorated end (F l.692–700). -/
theorem pastes (h : G.Subdivision a m b whole left right) :
    SurfaceData.Pastes (G.trace a b whole) (G.trace a m left) (G.trace m b right) ∧
      (traceOn (G.trace a m left) {m}).SameGerm (traceOn (G.trace m b right) {m}) :=
  pastes_of_traceOn h.left_order h.right_order h.whole_band h.left_germ h.right_germ

/-- Restrict the supplied ambient motion to both submovies. Each restriction
keeps the exact original height-preserving motion and protected points,
with the correct ordered normal germ at the new end (F l.692–700). -/
def realize [NormedSpace ℝ V] (h : G.Subdivision a m b whole left right)
    {S : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
    (r : RelativeSlabRealization (G.trace a b whole) S C) :
    RelativeSlabRealization (G.trace a m left) (traceOn S (Icc a m)) C ×
      RelativeSlabRealization (G.trace m b right) (traceOn S (Icc m b)) C :=
  let changeSource {S T U : SurfaceData (SlabSpace V)}
      (r : RelativeSlabRealization S U C) (hST : S.SameGerm T) :
      RelativeSlabRealization T U C :=
    { r with
      germ := (SurfaceData.sameGerm_map_iff _ _ r.motion.final.toHomeomorph).mpr
        ⟨r.germ.1.trans (congrArg (r.motion.final '' ·) hST.1),
          hST.1 ▸ Filter.EventuallyEq.trans r.pulls_back_germ hST.2⟩ }
  ⟨changeSource (r.restrictLevels (Icc a m)) h.left_germ,
    changeSource (r.restrictLevels (Icc m b)) h.right_germ⟩

/-- Cutting a stationary identity strip gives two identity strips with the
same actual spatial section and its full normal germ. The three equations
specify that the chosen trace uses that literal product on each band
(F l.589–598, 692–700). -/
theorem identity {D : FramedDiagram P k B} (S : SurfaceData V)
    (ham : a ≤ m) (hmb : m ≤ b)
    (h : (G.trace a b (.identity D)).SameGerm (productTrace S (Icc a b)))
    (hL : (G.trace a m (.identity D)).SameGerm (productTrace S (Icc a m)))
    (hR : (G.trace m b (.identity D)).SameGerm (productTrace S (Icc m b))) :
    G.Subdivision a m b (.identity D) (.identity D) (.identity D) := by
  refine ⟨ham, hmb, ?_, ?_, ?_⟩
  · rw [h.1]
    exact fun _ hp => hp.1
  · have hcut := traceOn_sameGerm h (Icc a m)
    rw [traceOn_productTrace_of_subset S (Icc_subset_Icc le_rfl hmb)] at hcut
    exact hcut.trans hL.symm
  · have hcut := traceOn_sameGerm h (Icc m b)
    rw [traceOn_productTrace_of_subset S (Icc_subset_Icc ham le_rfl)] at hcut
    exact hcut.trans hR.symm

end Subdivision
end MovieTrace
end Movies

end ExoticS4.Movie
