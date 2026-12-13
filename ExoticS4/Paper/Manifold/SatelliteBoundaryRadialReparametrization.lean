import ExoticS4.Paper.Manifold.SatelliteSmoothPolarCutSide
import ExoticS4.Paper.Manifold.SatelliteIntrinsicStandardBoundary

/-!
# Radial reparametrization of the compact satellite boundary

The two closed half-pants changes agree on the separating chord and fix every
boundary circle (X, lines 652–656 and 864–883).
-/

open Set Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube CornerRounding StandardMarking

/-- A change of radial parameter preserving the two boundary circles of a half-annulus
(X l.652–656, 864–883). -/
structure RadialParameterChange where
  /-- Homeomorphism of the radial interval in the model for X l.648–655. -/
  homeomorph : I ≃ₜ I
  zero : homeomorph 0 = 0
  one : homeomorph 1 = 1

/-- The unrescaled radial parameter (X l.652–656, 864–883). -/
def RadialParameterChange.identity : RadialParameterChange :=
  ⟨Homeomorph.refl I, rfl, rfl⟩

variable (c : RadialParameterChange)

private def halfChange (b : Bool) : halfPants b ≃ₜ halfPants b :=
  (halfAnnulus b).symm.trans
    (((Homeomorph.refl Circle).prodCongr c.homeomorph).trans (smoothHalfAnnulus b))

private theorem halfChange_wall (b : Bool) (w : Circle) {u : I} (hu : u = 0 ∨ u = 1) :
    halfChange c b (halfAnnulus b (w,u)) = halfAnnulus b (w,u) := by
  rcases hu with rfl | rfl <;>
    simp [halfChange, c.zero, c.one, smoothHalfAnnulus_inner, smoothHalfAnnulus_outer]

private theorem halfChange_chord (b : Bool) (x : halfPants b) (hx : x.val.val.re = 1 / 2) :
    halfChange c b x = x := by
  obtain ⟨⟨w,u⟩,rfl⟩ := (halfAnnulus b).surjective x
  exact halfChange_wall c b w (Or.inr (by by_contra h; exact (halfAnnulus_before_outer b w h).2 hx))

private def piece (rev b : Bool) : halfPants b ≃ₜ halfPants b :=
  if rev then (halfChange c b).symm else halfChange c b

private theorem piece_chord (rev b : Bool) (x : halfPants b) (hx : x.val.val.re = 1 / 2) :
    piece c rev b x = x := by
  cases rev
  · exact halfChange_chord c b x hx
  · exact (halfChange c b).symm_apply_eq.mpr (halfChange_chord c b x hx).symm

private def move (rev : Bool) (z : Pants) : Pants :=
  if h : z.val.re ≤ 1/2 then (piece c rev false ⟨z,h⟩).val
  else (piece c rev true ⟨z,le_of_not_ge h⟩).val

private theorem move_half (rev b : Bool) (x : halfPants b) :
    move c rev x.val = (piece c rev b x).val := by
  cases b
  · rw [move, dite_eq_left (show x.val.val.re ≤ 1/2 from x.property)]
  · have hx : 1/2 ≤ x.val.val.re := x.property
    by_cases h : x.val.val.re ≤ 1/2
    · rw [move, dite_eq_left h, piece_chord c rev true x (le_antisymm h hx),
        piece_chord c rev false _ (le_antisymm h hx)]
    · rw [move,dite_eq_right h]

private def cover : (Circle × I) ⊕ (Circle × I) → Pants :=
  Sum.elim (fun q ↦ (halfAnnulus false q).val) (fun q ↦ (halfAnnulus true q).val)

private theorem cover_quotient : IsQuotientMap cover := by
  have hc : Continuous cover := (continuous_subtypeVal.comp (halfAnnulus false).continuous).sumElim
    (continuous_subtypeVal.comp (halfAnnulus true).continuous)
  apply hc.isClosedMap.isQuotientMap hc
  intro z
  rcases le_total z.val.re (1/2) with h | h
  · obtain ⟨q,hq⟩ := (halfAnnulus false).surjective ⟨z,h⟩
    exact ⟨Sum.inl q,congrArg Subtype.val hq⟩
  · obtain ⟨q,hq⟩ := (halfAnnulus true).surjective ⟨z,h⟩
    exact ⟨Sum.inr q,congrArg Subtype.val hq⟩

private theorem move_cont (rev : Bool) : Continuous (move c rev) := by
  apply cover_quotient.continuous_iff.mpr
  have h (b : Bool) : Continuous (fun q : Circle × I ↦ (piece c rev b (halfAnnulus b q)).val) :=
    continuous_subtypeVal.comp ((piece c rev b).continuous.comp (halfAnnulus b).continuous)
  exact ((h false).sumElim (h true)).congr (by
    intro x
    cases x with
    | inl x => exact (move_half c rev false _).symm
    | inr x => exact (move_half c rev true _).symm)

private theorem move_cancel (rev : Bool) (z : Pants) : move c (!rev) (move c rev z) = z := by
  have h (b : Bool) (x : halfPants b) : move c (!rev) (move c rev x.val) = x.val := by
    rw [move_half, move_half]
    cases rev <;> simp [piece]
  rcases le_total z.val.re (1/2) with hz | hz
  · exact h false ⟨z,hz⟩
  · exact h true ⟨z,hz⟩

/-- Given an endpoint-fixing radial homeomorphism, the radial reparametrizations glued along the
common chord in the end-pants model for X l.648–655. -/
def radialPantsWith : Pants ≃ₜ Pants where
  toFun := move c false
  invFun := move c true
  left_inv := move_cancel c false
  right_inv := move_cancel c true
  continuous_toFun := move_cont c false
  continuous_invFun := move_cont c true

/-- Given an endpoint-fixing radial homeomorphism, the radial change takes each original
half-annulus coordinate to the smoothed coordinate in the end-pants model for X l.648–655. -/
theorem radialPants_halfWith (b : Bool) (q : Circle × I) :
    (radialPantsWith c) (halfAnnulus b q).val =
      (smoothHalfAnnulus b (q.1, c.homeomorph q.2)).val := by
  change move c false _ = _
  rw [move_half]
  simp [piece, halfChange, Prod.map]

open private coord_inner from ExoticS4.Paper.Manifold.SatelliteCutPantsModels

/-- Given an endpoint-fixing radial homeomorphism, the radial change fixes the two hole
boundaries, the outer rim and the chord pointwise in the end-pants model for X l.648–655. -/
theorem radialPants_fixedWith (z : Pants)
    (hz : ‖z.val‖ = 1 / 4 ∨ ‖z.val - 1‖ = 1 / 4 ∨ ‖z.val‖ = 2 ∨ z.val.re = 1 / 2) :
    (radialPantsWith c) z = z := by
  obtain ⟨q,hq⟩ := cover_quotient.surjective z
  have h (b : Bool) (x : Circle × I) (he : (halfAnnulus b x).val = z) :
      (radialPantsWith c) z = z := by
    rw [← he] at hz ⊢
    have hu : x.2 = 0 ∨ x.2 = 1 := by
      rcases hz with h | h | h | h
      · exact Or.inl ((coord_inner b (x,0)).mp (Or.inl h))
      · exact Or.inl ((coord_inner b (x,0)).mp (Or.inr h))
      · exact Or.inr (by by_contra hn; exact ((halfAnnulus_before_outer b x.1 hn).1.ne h))
      · exact Or.inr (by by_contra hn; exact (halfAnnulus_before_outer b x.1 hn).2 h)
    change move c false _ = _
    rw [move_half]
    exact congrArg Subtype.val (halfChange_wall c b x.1 hu)
  cases q with
  | inl x => exact h false x hq
  | inr x => exact h true x hq

private theorem move_boundary (rev : Bool) (x : pantsProductBoundary) :
    (move c rev x.val.1,x.val.2) ∈ pantsProductBoundary := by
  have fix (h : ‖x.val.1.val‖ = 1/4 ∨ ‖x.val.1.val-1‖ = 1/4 ∨ ‖x.val.1.val‖ = 2 ∨
      x.val.1.val.re = 1/2) : move c rev x.val.1 = x.val.1 := by
    cases rev
    · exact radialPants_fixedWith c _ h
    · exact (radialPantsWith c).symm_apply_eq.mpr (radialPants_fixedWith c _ h).symm
  rcases x.property with (ht | ht | hi | hi) | ho
  · exact Or.inl (Or.inl ht)
  · exact Or.inl (Or.inr (Or.inl ht))
  · simpa only [fix (Or.inl hi)] using x.property
  · simpa only [fix (Or.inr (Or.inl hi))] using x.property
  · simpa only [fix (Or.inr (Or.inr (Or.inl ((mem_outerWall _).mp ho))))] using x.property

/-- Given an endpoint-fixing radial homeomorphism, the radial change on the two end pants
extends over the compact product boundary in the model for X l.648–655 and 856–878. -/
def radialProductBoundaryWith : pantsProductBoundary ≃ₜ pantsProductBoundary where
  toFun x := ⟨(move c false x.val.1,x.val.2),move_boundary c false x⟩
  invFun x := ⟨(move c true x.val.1,x.val.2),move_boundary c true x⟩
  left_inv _ := Subtype.ext (Prod.ext (move_cancel c false _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (move_cancel c true _) rfl)
  continuous_toFun := ((((move_cont c false).comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((((move_cont c true).comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtypeVal).subtype_mk _

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Given an endpoint-fixing radial homeomorphism, the compact boundary reparametrization in the
rounded model for the satellite bar of X l.856–878. -/
def radialPhysicalBoundaryWith (s : I) : boundaryFaces p hp ≃ₜ boundaryFaces p hp :=
  let P := (placementHomeomorph p hp n).trans (physicalAmbient p hp n s)
  P.symm.trans ((radialProductBoundaryWith c).trans P)

/-- Given an endpoint-fixing radial homeomorphism, radial reparametrization preserves the
original height in the rounded placement (X, lines 652–656 and 864–883). -/
theorem radialPhysicalBoundary_placedWith (s : I) (z : pantsProductBoundary) :
    radialPhysicalBoundaryWith c p hp n s
      (physicalAmbient p hp n s (placementHomeomorph p hp n z)) =
      physicalAmbient p hp n s (placementHomeomorph p hp n ((radialProductBoundaryWith c) z)) := by
  simp [radialPhysicalBoundaryWith]

private theorem radial_self (s : I) (b : Bool) (w : Circle) :
    radialPhysicalBoundaryWith c p hp n s (strandMeridian p hp n b w) =
      strandMeridian p hp n b w := by
  let z := (placementHomeomorph p hp n).symm (strandMeridian p hp n b w)
  have he : z.val.1 = (halfAnnulus b (w,0)).val := by
    change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val.1 = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hf : (radialProductBoundaryWith c) z = z := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change (radialPantsWith c) z.val.1 = z.val.1
    rw [he, radialPants_halfWith, c.zero, smoothHalfAnnulus_inner]
  simpa only [hf,z,Homeomorph.apply_symm_apply,ambient_strandMeridian] using
    radialPhysicalBoundary_placedWith c p hp n s z

open private perimeter_range from ExoticS4.Paper.Manifold.SatelliteSectorMarkedCollar

private theorem radial_external (s : I) (w : Circle) :
    radialPhysicalBoundaryWith c p hp n s
      (physicalAmbient p hp n s ((perimeter p hp n).toCircle w)) =
      physicalAmbient p hp n s ((perimeter p hp n).toCircle w) := by
  let z := (placementHomeomorph p hp n).symm ((perimeter p hp n).toCircle w)
  have hm := mem_range_self (f := (perimeter p hp n).toCircle) w
  rw [perimeter_range] at hm
  obtain ⟨v,hv⟩ := hm
  have hc : realCoordinate z = 1/2 := by
    unfold z
    rw [← hv]
    exact sectorSlit_on_chord p hp n false v
  have hf : (radialProductBoundaryWith c) z = z := Subtype.ext (Prod.ext
    (radialPants_fixedWith c _ (Or.inr (Or.inr (Or.inr hc)))) rfl)
  simpa only [hf,z,Homeomorph.apply_symm_apply] using radialPhysicalBoundary_placedWith c p hp n s z

/-- Given an endpoint-fixing radial homeomorphism, change only the radial parameter on the
cut-side perimeter. The radial endpoints are fixed, so all defining conditions of the original
cut are retained (X l.652–656, 864–883). -/
def polarSideWith (b : Bool) (x : polarSide b) : polarSide b := by
  have h₀ : c.homeomorph x.val.1.2 = 0 ↔ x.val.1.2 = 0 := by
    exact ⟨fun h ↦ c.homeomorph.injective (h.trans c.zero.symm), fun h ↦ h ▸ c.zero⟩
  have h₁ : c.homeomorph x.val.1.2 = 1 ↔ x.val.1.2 = 1 := by
    exact ⟨fun h ↦ c.homeomorph.injective (h.trans c.one.symm), fun h ↦ h ▸ c.one⟩
  refine ⟨((x.val.1.1, c.homeomorph x.val.1.2), x.val.2), ?_⟩
  change _ ∧ (c.homeomorph x.val.1.2 = 1 → _) ∧ ¬(c.homeomorph x.val.1.2 = 0 ∧ _)
  rw [h₀, h₁]
  exact x.property

/-- Given an endpoint-fixing radial homeomorphism, changing the radial coordinate preserves the
angle and height in the cut-side model for X l.648–655 and 856–878. -/
@[simp]
theorem polarSideWith_val (b : Bool) (x : polarSide b) :
    (polarSideWith c b x).val = ((x.val.1.1, c.homeomorph x.val.1.2), x.val.2) := rfl

/-- Given an endpoint-fixing radial homeomorphism, on either rounded cut side the boundary
change replaces the original polar homeomorphism by the smoothed one at the prescribed radial
parameter (X l.652–656, 864–883). -/
theorem radialPhysicalBoundary_polarWith (s : I) (b : Bool) (x : polarSide b) :
    radialPhysicalBoundaryWith c p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val) =
      physicalAmbient p hp n s (smoothPolarHomeomorph p hp n b (polarSideWith c b x)).val := by
  let P := placementHomeomorph p hp n
  let z := P.symm (polarHomeomorph p hp n b x).val
  have he : z.val = ((halfAnnulus b x.val.1).val,x.val.2) := by
    change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hm : (radialProductBoundaryWith c) z =
      P.symm (smoothPolarHomeomorph p hp n b (polarSideWith c b x)).val := by
    apply Subtype.ext
    rw [smoothPolarHomeomorph_placement]
    change ((radialPantsWith c) z.val.1,z.val.2) = _
    rw [he, radialPants_halfWith, polarSideWith_val]
  have h := radialPhysicalBoundary_placedWith c p hp n s z
  simpa only [hm,z,P,Homeomorph.apply_symm_apply] using h

attribute [local irreducible] radialPhysicalBoundaryWith

/-- Given an endpoint-fixing radial homeomorphism, the radial change fixes the two self
meridians and the parametrized external cuff in the rounded model for X l.856–878. -/
theorem radialPhysicalBoundary_threeCuffsWith (s : I) (r : Fin 3) (w : Circle) :
    radialPhysicalBoundaryWith c p hp n s (threeCuffs p hp n s r w) = threeCuffs p hp n s r w := by
  fin_cases r
  · exact radial_self c p hp n s false w
  · exact radial_self c p hp n s true w
  · exact radial_external c p hp n s w

/-- Given an endpoint-fixing radial homeomorphism, the standard marked homeomorphism on the
radially reparametrized boundary, with its pants and collar formulas, in the model for X
l.856–878. -/
theorem exists_radialStandardBoundaryWith :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (z : planarPants), H (pantsInclusion i z) =
          radialPhysicalBoundaryWith c p hp n s
            ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val)) ∧
        (∀ (r : Fin 3) (w : Circle),
          H (markedCuff r w) = threeCuffs p hp n s r (modelCuffPhase p hp n r w)) ∧
        ∀ x : Circle × ℝ, H (cuffInclusion 2 x) =
          radialPhysicalBoundaryWith c p hp n s (polarCollar p hp n s x) := by
  obtain ⟨E,hE,h⟩ := exists_standardBoundaryHomeomorph p hp n
  refine ⟨E,hE,fun s ↦ ?_⟩
  obtain ⟨H,hp',hc,he⟩ := h s
  exact ⟨H.trans (radialPhysicalBoundaryWith c p hp n s),
    fun i z ↦ congrArg (radialPhysicalBoundaryWith c p hp n s) (hp' i z),
    fun r w ↦ (congrArg (radialPhysicalBoundaryWith c p hp n s) (hc r w)).trans
      (radialPhysicalBoundary_threeCuffsWith c p hp n s r _),
    fun x ↦ congrArg (radialPhysicalBoundaryWith c p hp n s) (he x)⟩

/-- Given an endpoint-fixing radial homeomorphism, the standard marked homeomorphism after the
radial change on the intrinsic boundary of the compact bar model for X l.856–878. -/
theorem exists_intrinsicRadialStandardBoundaryWith :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialPhysicalBoundaryWith c p hp n s
            ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialPhysicalBoundaryWith c p hp n s (polarCollar p hp n s x)).val := by
  obtain ⟨E,hE,h⟩ := exists_radialStandardBoundaryWith c p hp n
  refine ⟨E,hE,fun s ↦ ?_⟩
  obtain ⟨H,hp',hc,he⟩ := h s
  let B := BarAtlas.physicalBoundary p hp
  have hb (x : boundaryFaces p hp) : physicalBar p hp (B.symm x).val = x.val :=
    congrArg Subtype.val (B.apply_symm_apply x)
  exact ⟨H.trans B.symm,fun i z ↦ (hb _).trans (congrArg Subtype.val (hp' i z)),
    fun r w ↦ (hb _).trans (congrArg Subtype.val (hc r w)),
    fun x ↦ (hb _).trans (congrArg Subtype.val (he x))⟩

section Unrescaled

/-- The radial reparametrizations glued along the common chord in the end-pants
model for X l.648–655. -/
def radialPants : Pants ≃ₜ Pants :=
  radialPantsWith RadialParameterChange.identity

/-- The radial change takes each original half-annulus coordinate to the smoothed
coordinate in the end-pants model for X l.648–655. -/
theorem radialPants_half (b : Bool) (q : Circle × I) :
    radialPants (halfAnnulus b q).val = (smoothHalfAnnulus b q).val :=
  radialPants_halfWith RadialParameterChange.identity b q

/-- The radial change fixes the two hole boundaries, the outer rim and the chord
pointwise in the end-pants model for X l.648–655. -/
theorem radialPants_fixed (z : Pants)
    (hz : ‖z.val‖ = 1 / 4 ∨ ‖z.val - 1‖ = 1 / 4 ∨ ‖z.val‖ = 2 ∨ z.val.re = 1 / 2) :
    radialPants z = z :=
  radialPants_fixedWith RadialParameterChange.identity z hz

/-- The radial change on the two end pants extends over the compact product
boundary in the model for X l.648–655 and 856–878. -/
def radialProductBoundary : pantsProductBoundary ≃ₜ pantsProductBoundary :=
  radialProductBoundaryWith RadialParameterChange.identity

/-- The compact boundary reparametrization in the rounded model for the satellite
bar of X l.856–878. -/
def radialPhysicalBoundary (s : I) : boundaryFaces p hp ≃ₜ boundaryFaces p hp :=
  radialPhysicalBoundaryWith RadialParameterChange.identity p hp n s

/-- In the rounded placement, radial reparametrization preserves the original height
(X, lines 652–656 and 864–883). -/
theorem radialPhysicalBoundary_placed (s : I) (z : pantsProductBoundary) :
    radialPhysicalBoundary p hp n s (physicalAmbient p hp n s (placementHomeomorph p hp n z)) =
      physicalAmbient p hp n s (placementHomeomorph p hp n (radialProductBoundary z)) :=
  radialPhysicalBoundary_placedWith RadialParameterChange.identity p hp n s z

/-- The radial change carries the original polar homeomorphism to the smoothed
one at the same parameter on each rounded cut side in the model for X l.856–878. -/
theorem radialPhysicalBoundary_polar (s : I) (b : Bool) (x : polarSide b) :
    radialPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b x).val) =
      physicalAmbient p hp n s (smoothPolarHomeomorph p hp n b x).val := by
  have he : polarSideWith RadialParameterChange.identity b x = x := Subtype.ext rfl
  simpa only [he, radialPhysicalBoundary] using
    radialPhysicalBoundary_polarWith RadialParameterChange.identity p hp n s b x

/-- The radial change fixes the two self meridians and the parametrized external
cuff in the rounded model for X l.856–878. -/
theorem radialPhysicalBoundary_threeCuffs (s : I) (r : Fin 3) (w : Circle) :
    radialPhysicalBoundary p hp n s (threeCuffs p hp n s r w) = threeCuffs p hp n s r w :=
  radialPhysicalBoundary_threeCuffsWith RadialParameterChange.identity p hp n s r w

/-- The standard marked homeomorphism on the radially reparametrized boundary,
with its pants and collar formulas, in the model for X l.856–878. -/
theorem exists_radialStandardBoundary :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ boundaryFaces p hp,
        (∀ (i : Fin 2) (z : planarPants), H (pantsInclusion i z) =
          radialPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val)) ∧
        (∀ (r : Fin 3) (w : Circle),
          H (markedCuff r w) = threeCuffs p hp n s r (modelCuffPhase p hp n r w)) ∧
        ∀ x : Circle × ℝ, H (cuffInclusion 2 x) =
          radialPhysicalBoundary p hp n s (polarCollar p hp n s x) :=
  exists_radialStandardBoundaryWith RadialParameterChange.identity p hp n

/-- The standard marked homeomorphism after the radial change on the intrinsic
boundary of the compact bar model for X l.856–878. -/
theorem exists_intrinsicRadialStandardBoundary :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)), (∀ b, E b 0=0 ∧ E b 1=1) ∧
      ∀ s : I, ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        ∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialPhysicalBoundary p hp n s (polarCollar p hp n s x)).val :=
  exists_intrinsicRadialStandardBoundaryWith RadialParameterChange.identity p hp n

end Unrescaled

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
