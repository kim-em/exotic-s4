import ExoticS4.Paper.Manifold.SatelliteEndPantsAnnuli

/-!
# The two cut pants sides of the physical satellite boundary

In the marked polar coordinates of either strand, the boundary is parametrized
by the meridian and the perimeter of a square (radius, bar height). The external
slit removes the outer edge over its closed chord-facing arc. Cutting the actual
inner meridian removes the midpoint of the opposite edge for every angle
(X l.652–656, 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube

/-- The middle height of the actual strand annulus. -/
def mid : I := ⟨1/2, by norm_num, by norm_num⟩

private abbrev Coordinates := (Circle × I) × I

private def coord (b : Bool) (x : Coordinates) : Pants × I :=
  ((halfAnnulus b x.1).val, x.2)

private theorem coord_cont (b : Bool) : Continuous (coord b) :=
  (continuous_subtypeVal.comp ((halfAnnulus b).continuous.comp continuous_fst)).prodMk continuous_snd

private theorem coord_injective (b : Bool) : Function.Injective (coord b) := by
  intro x y he
  exact Prod.ext ((halfAnnulus b).injective (Subtype.ext (congrArg Prod.fst he))) (congrArg (fun q : Pants × I ↦ q.2) he)

private def strictSide (b : Bool) (z : ℂ) : Prop := if b then 1/2 < z.re else z.re < 1/2

private theorem strict_half (b : Bool) {z : ℂ} (h : inHalf b z) :
    strictSide b z ↔ z.re ≠ 1/2 := by
  cases b
  · exact lt_iff_le_and_ne.trans (and_iff_right h)
  · change 1/2 < z.re ↔ z.re ≠ 1/2
    exact (lt_iff_le_and_ne.trans (and_iff_right h)).trans ne_comm

private theorem coord_strict (b : Bool) (x : Coordinates) :
    strictSide b (coord b x).1.val ↔ (x.1.2 = 1 → facing b x.1.1 < 1/4) := by
  rcases x with ⟨⟨w, u⟩, t⟩
  change strictSide b (halfAnnulus b (w, u)).val.val ↔ (u = 1 → facing b w < 1/4)
  rw [strict_half b (halfAnnulus b (w, u)).property]
  by_cases hu : u = 1
  · subst u
    exact (halfAnnulus_on_chord b w).not.trans (by simp)
  · exact iff_of_true (halfAnnulus_before_outer b w hu).2 (fun he ↦ (hu he).elim)

private theorem coord_inner (b : Bool) (x : Coordinates) :
    (‖(coord b x).1.val‖ = 1/4 ∨ ‖(coord b x).1.val-1‖ = 1/4) ↔ x.1.2 = 0 := by
  rcases x with ⟨⟨w, u⟩, t⟩
  let z := (halfAnnulus b (w, u)).val.val
  have hh : inHalf b z := (halfAnnulus b (w, u)).property
  have hi : ‖z-center b‖ = 1/4 ↔ u = 0 := halfAnnulus_on_inner b w u
  change (‖z‖ = 1/4 ∨ ‖z-1‖ = 1/4) ↔ u = 0
  cases b
  · have hre : z.re ≤ 1/2 := hh
    have hc := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    rw [Complex.sub_re, Complex.one_re] at hc
    rw [or_iff_left (by linarith)]
    simpa [EndPantsAnnuli.center] using hi
  · have hre : 1/2 ≤ z.re := hh
    have hc := (abs_le.mp (Complex.abs_re_le_norm z)).2
    rw [or_iff_right (by linarith)]
    exact hi

private theorem coord_rim (b : Bool) (x : Coordinates) :
    ‖(coord b x).1.val‖ = 2 ↔ x.1.2 = 1 ∧ facing b x.1.1 ≤ 1/4 := by
  rcases x with ⟨⟨w, u⟩, t⟩
  by_cases hu : u = 1
  · subst u
    change ‖(halfAnnulus b (w, 1)).val.val‖ = 2 ↔ (1 : I) = 1 ∧ _
    simp [halfAnnulus_on_rim]
  · exact iff_of_false (ne_of_lt (halfAnnulus_before_outer b w hu).1) (fun h ↦ hu h.1)

private theorem coord_boundary (b : Bool) (x : Coordinates) :
    coord b x ∈ pantsProductBoundary ↔
      x.2 = 0 ∨ x.2 = 1 ∨ x.1.2 = 0 ∨ (x.1.2 = 1 ∧ facing b x.1.1 ≤ 1/4) := by
  change ((x.2=0 ∨ x.2=1 ∨ ‖(coord b x).1.val‖=1/4 ∨ ‖(coord b x).1.val-1‖=1/4) ∨
    coord b x ∈ range pantsAnnulus) ↔ _
  rw [mem_outerWall, coord_rim, coord_inner]
  tauto

private theorem placed_strict (p : ℕ) (hp : Odd p) (n : ℤ) (b : Bool) (q : pantsProductBoundary) :
    placementHomeomorph p hp n q ∈ strandRegion p hp n b ↔ strictSide b q.val.1.val := by
  cases b
  · change realCoordinate ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n q)) < 1/2 ↔ _
    rw [Homeomorph.symm_apply_apply]
    rfl
  · change 1/2 < realCoordinate ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n q)) ↔ _
    rw [Homeomorph.symm_apply_apply]
    rfl

private def selfPoint (b : Bool) (w : Circle) : pantsProductBoundary :=
  ⟨coord b ((w, 0), mid), (coord_boundary b _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩

private theorem self_cont (b : Bool) : Continuous (selfPoint b) :=
  ((coord_cont b).comp (f := fun w : Circle ↦ ((w, 0), mid))
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)).subtype_mk _

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The physical self-meridian at the middle height of the selected inner strand wall. -/
def strandMeridian (b : Bool) : C(Circle, boundaryFaces p hp) :=
  (placementHomeomorph p hp n).toContinuousMap.comp ⟨selfPoint b, self_cont b⟩

/-- The selected middle meridian is a closed embedded circle in the physical boundary. -/
theorem strandMeridian_closed (b : Bool) : IsClosedEmbedding (strandMeridian p hp n b) := by
  apply (strandMeridian p hp n b).continuous.isClosedEmbedding
  intro w v he
  have h := (placementHomeomorph p hp n).injective he
  have h' := coord_injective b (congrArg Subtype.val h)
  exact congrArg (fun x : Coordinates ↦ x.1.1) h'

/-- The selected middle circle is the original inner meridian in the physical pants product. -/
theorem strandMeridian_apply (b : Bool) (w : Circle) :
    (strandMeridian p hp n b w).val =
      physicalBar p hp (fromPants p hp ((halfAnnulus b (w, 0)).val, mid)) := by
  let x : Coordinates := ((w, 0), mid)
  have he := (coord_inner b x).2 rfl
  have hr : coord b x ∈ retainedFaces := Or.inr (Or.inr he)
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n ⟨coord b x, Or.inl hr⟩)) = _
  rw [
    boundaryTwist_retained n ⟨coord b x, hr⟩, boundarySurface_retained p hp ⟨coord b x, hr⟩]
  rfl

/-- The zero-strand copy retains the initial meridian phase of the original based strand loop. -/
theorem strandMeridian_zero (t : I) :
    (strandMeridian p hp n false (Circle.exp (-Real.arccos (1/6)+2*Real.pi*t))).val =
      physicalBar p hp (fromPants p hp (zeroCuffLoop t, mid)) := by
  rw [strandMeridian_apply]
  apply congrArg (physicalBar p hp)
  apply congrArg (fromPants p hp)
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [halfAnnulus_inner, zeroCuffLoop_angle]
  simp [EndPantsAnnuli.center]

/-- The one-strand copy retains the original based positive meridian, at the exact middle height. -/
theorem strandMeridian_one (t : I) :
    (strandMeridian p hp n true (Circle.expLoop t)).val =
      physicalBar p hp (fromPants p hp (oneCuffLoop t, mid)) := by
  rw [strandMeridian_apply]
  apply congrArg (physicalBar p hp)
  apply congrArg (fromPants p hp)
  exact Prod.ext (Subtype.ext ((halfAnnulus_inner true _).trans (oneCuffLoop_apply t).symm)) rfl

/-- The entire middle meridian lies in its own open strand component of the external cut. -/
theorem strandMeridian_mem_region (b : Bool) (w : Circle) : strandMeridian p hp n b w ∈ strandRegion p hp n b := by
  apply (placed_strict p hp n b (selfPoint b w)).mpr
  apply (coord_strict b ((w, 0), mid)).mpr
  intro h
  exact (zero_ne_one h).elim

private theorem self_iff (b : Bool) (x : Coordinates) (hb : coord b x ∈ pantsProductBoundary) :
    placementHomeomorph p hp n ⟨coord b x, hb⟩ ∈ range (strandMeridian p hp n b) ↔ x.1.2 = 0 ∧ x.2 = mid := by
  constructor
  · rintro ⟨w, hw⟩
    have h := (placementHomeomorph p hp n).injective hw
    have he := coord_injective b (congrArg Subtype.val h)
    exact ⟨(congrArg (fun a : Coordinates ↦ a.1.2) he).symm, (congrArg Prod.snd he).symm⟩
  · rintro ⟨hu, ht⟩
    refine ⟨x.1.1, ?_⟩
    apply congrArg (placementHomeomorph p hp n)
    exact Subtype.ext (congrArg (coord b) (Prod.ext (Prod.ext rfl hu.symm) ht.symm))

/-- The physical strand component after cutting its own middle meridian.
The open strand region already excludes the entire external separating curve. -/
def cutSide (b : Bool) := {q : boundaryFaces p hp | q ∈ strandRegion p hp n b ∧ q ∉ range (strandMeridian p hp n b)}

/-- The two open physical pants sides cover exactly the complement of the three marked curves. -/
theorem cutSide_union :
    cutSide p hp n false ∪ cutSide p hp n true =
      ((Subtype.val : boundaryFaces p hp → _) ⁻¹' range (cuff p hp n) ∪
        range (strandMeridian p hp n false) ∪ range (strandMeridian p hp n true))ᶜ := by
  ext q
  have hc : q.val ∉ range (cuff p hp n) ↔ q ∈ strandRegion p hp n false ∨ q ∈ strandRegion p hp n true :=
    Set.ext_iff.mp (strandRegion_complement p hp n) q
  have hd : ¬(q ∈ strandRegion p hp n false ∧ q ∈ strandRegion p hp n true) :=
    fun h ↦ (strandRegion_disjoint p hp n).le_bot h
  have hm (b : Bool) : q ∈ range (strandMeridian p hp n b) → q ∈ strandRegion p hp n b := by
    rintro ⟨w, rfl⟩
    exact strandMeridian_mem_region p hp n b w
  change ((q ∈ strandRegion p hp n false ∧ q ∉ range (strandMeridian p hp n false)) ∨
    (q ∈ strandRegion p hp n true ∧ q ∉ range (strandMeridian p hp n true))) ↔
      ¬((q.val ∈ range (cuff p hp n) ∨ q ∈ range (strandMeridian p hp n false)) ∨ q ∈ range (strandMeridian p hp n true))
  have h₀ := hm false
  have h₁ := hm true
  tauto

theorem cutSide_open (b : Bool) : IsOpen (cutSide p hp n b) :=
  (strandRegion p hp n b).isOpen.inter (strandMeridian_closed p hp n b).isClosed_range.isOpen_compl

/-- In polar coordinates the side is the perimeter of the radius-height square, cut at
one inner-edge midpoint, with the outer edge removed over the closed chord-facing angular arc. -/
def polarSide (b : Bool) := {x : Coordinates |
  (x.2 = 0 ∨ x.2 = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1) ∧
  (x.1.2 = 1 → facing b x.1.1 < 1/4) ∧ ¬(x.1.2 = 0 ∧ x.2 = mid)}

private theorem polar_boundary (b : Bool) (x : polarSide b) : coord b x.val ∈ pantsProductBoundary := by
  apply (coord_boundary b x.val).mpr
  rcases x.property.1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h, (x.property.2.1 h).le⟩))

private def toPhysical (b : Bool) (x : polarSide b) : cutSide p hp n b :=
  ⟨placementHomeomorph p hp n ⟨coord b x.val, polar_boundary b x⟩,
    (placed_strict p hp n b _).mpr ((coord_strict b x.val).mpr x.property.2.1),
    (self_iff p hp n b x.val _).not.mpr x.property.2.2⟩

private theorem toPhysical_cont (b : Bool) : Continuous (toPhysical p hp n b) := by
  apply Continuous.subtype_mk
  exact (placementHomeomorph p hp n).continuous.comp (((coord_cont b).comp continuous_subtypeVal).subtype_mk _)

private def unpack (b : Bool) (q : cutSide p hp n b) : halfPants b × I := by
  let z := (placementHomeomorph p hp n).symm q.val
  have hh : strictSide b z.val.1.val := by
    apply (placed_strict p hp n b z).mp
    simpa [z] using q.property.1
  have hm : inHalf b z.val.1.val := by cases b <;> exact le_of_lt hh
  exact (⟨z.val.1, hm⟩, z.val.2)

private theorem unpack_cont (b : Bool) : Continuous (unpack p hp n b) := by
  have h : Continuous (fun q : cutSide p hp n b ↦ ((placementHomeomorph p hp n).symm q.val).val) :=
    continuous_subtypeVal.comp ((placementHomeomorph p hp n).symm.continuous.comp continuous_subtypeVal)
  exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)

private def readCoord (b : Bool) (q : cutSide p hp n b) : Coordinates :=
  ((halfAnnulus b).symm (unpack p hp n b q).1, (unpack p hp n b q).2)

private theorem coord_read (b : Bool) (q : cutSide p hp n b) :
    coord b (readCoord p hp n b q) = ((placementHomeomorph p hp n).symm q.val).val := by
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val ((halfAnnulus b).apply_symm_apply _)

private def fromPhysical (b : Bool) (q : cutSide p hp n b) : polarSide b := by
  let x := readCoord p hp n b q
  let z := (placementHomeomorph p hp n).symm q.val
  have he : coord b x = z.val := coord_read p hp n b q
  have hb : coord b x ∈ pantsProductBoundary := he ▸ z.property
  have hz : (⟨coord b x, hb⟩ : pantsProductBoundary) = z := Subtype.ext he
  have hi : placementHomeomorph p hp n ⟨coord b x, hb⟩ = q.val := by rw [hz]; exact (placementHomeomorph p hp n).apply_symm_apply _
  have hs : strictSide b (coord b x).1.val := (placed_strict p hp n b _).mp (hi ▸ q.property.1)
  have hn := (self_iff p hp n b x hb).not.mp (hi ▸ q.property.2)
  have hc := (coord_boundary b x).mp hb
  exact ⟨x, ⟨by tauto, (coord_strict b x).mp hs, hn⟩⟩

private theorem fromPhysical_cont (b : Bool) : Continuous (fromPhysical p hp n b) := by
  apply Continuous.subtype_mk
  exact ((halfAnnulus b).symm.continuous.comp (continuous_fst.comp (unpack_cont p hp n b))).prodMk
    (continuous_snd.comp (unpack_cont p hp n b))

/-- Exact polar description of each complementary physical cut side, at every winding. -/
def polarHomeomorph (b : Bool) : polarSide b ≃ₜ cutSide p hp n b where
  toFun := toPhysical p hp n b
  invFun := fromPhysical p hp n b
  left_inv x := by
    apply Subtype.ext
    apply coord_injective b
    change coord b (readCoord p hp n b (toPhysical p hp n b x)) = _
    rw [coord_read]
    change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val = _
    rw [Homeomorph.symm_apply_apply]
  right_inv q := by
    apply Subtype.ext
    apply (placementHomeomorph p hp n).symm.injective
    change (placementHomeomorph p hp n).symm (placementHomeomorph p hp n _) = _
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext (coord_read p hp n b q)
  continuous_toFun := toPhysical_cont p hp n b
  continuous_invFun := fromPhysical_cont p hp n b

end CutPants
end ExoticS4.KnotBar.Satellite.MarkedSatellite
