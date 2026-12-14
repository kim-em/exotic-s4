import ExoticS4.Paper.Manifold.OpenGlue
import ExoticS4.Paper.Manifold.SatelliteBarGroups
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup

/-!
# Based van Kampen for a marked satellite cover

Paper X, lines 947–961, glues a link exterior to a torus-knot exterior, interchanging
meridian and longitude on the crossing-circle torus. Given an open cover with this
collared intersection, based equivalences for the two constituents, and the four
peripheral slope images, based van Kampen identifies the exterior fundamental group
with the amalgamated product and preserves both constituent maps.
-/

open Set Topology TopologicalSpace Multiplicative

namespace ExoticS4.KnotBar.Satellite

/-- A satellite exterior covered by thickened link and companion regions, intersecting in a
parametrized torus collar. The first torus direction is the meridian on the link side and
the second is its longitude (X l.956–961). -/
structure TorusCover (X : Type) [TopologicalSpace X] where
  /-- The open part coming from the link exterior. -/
  linkRegion : Opens X
  /-- The open part coming from the companion exterior. -/
  companionRegion : Opens X
  covers : (linkRegion : Set X) ∪ companionRegion = univ
  link_pathConnected : IsPathConnected (linkRegion : Set X)
  companion_pathConnected : IsPathConnected (companionRegion : Set X)
  /-- The two oriented torus coordinates and the transverse collar coordinate. -/
  collar : ((Circle × Circle) × ℝ) ≃ₜ
    ↥((linkRegion : Set X) ∩ (companionRegion : Set X))

namespace TorusCover

/-- The open gluing of two path-connected pieces along a parametrized torus collar gives
an actual torus cover (X l.956–961). Both open regions are the images of the original pieces. -/
noncomputable def ofOpenGlue {L T : Type} [TopologicalSpace L] [TopologicalSpace T]
    [PathConnectedSpace L] [PathConnectedSpace T] (e : OpenPartialHomeomorph L T)
    (torus : ((Circle × Circle) × ℝ) ≃ₜ e.source) : TorusCover (OpenGlue e) where
  linkRegion := ⟨range (OpenGlue.inl e), OpenGlue.isOpenEmbedding_inl.isOpen_range⟩
  companionRegion := ⟨range (OpenGlue.inr e), OpenGlue.isOpenEmbedding_inr.isOpen_range⟩
  covers := OpenGlue.range_inl_union_range_inr (e := e)
  link_pathConnected := isPathConnected_range OpenGlue.continuous_inl
  companion_pathConnected := isPathConnected_range OpenGlue.continuous_inr
  collar :=
    let f := fun p : (Circle × Circle) × ℝ ↦ OpenGlue.inl e (torus p).val
    have hf : IsEmbedding f := OpenGlue.isOpenEmbedding_inl.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp torus.isEmbedding)
    hf.toHomeomorph.trans (Homeomorph.setCongr (by
      change range f = range (OpenGlue.inl e) ∩ range (OpenGlue.inr e)
      rw [OpenGlue.range_inl_inter_range_inr]
      apply Set.ext
      intro x
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨(torus u).val, (torus u).property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨u, hu⟩ := torus.surjective ⟨z, hz⟩
        exact ⟨u, congrArg (fun v : e.source ↦ OpenGlue.inl e v.val) hu⟩))

variable {X : Type} [TopologicalSpace X] (S : TorusCover X)

/-- The basepoint at the center of the common torus. -/
noncomputable def overlapBase : ↥((S.linkRegion : Set X) ∩ (S.companionRegion : Set X)) :=
  S.collar ((1, 1), 0)

/-- The common basepoint in the whole exterior. -/
noncomputable abbrev base : X := S.overlapBase.val

/-- The same marked point in the link region. -/
noncomputable abbrev linkBase : S.linkRegion := ⟨S.base, S.overlapBase.property.1⟩

/-- The same marked point in the companion region. -/
noncomputable abbrev companionBase : S.companionRegion := ⟨S.base, S.overlapBase.property.2⟩

/-- Inclusion of the torus collar into the link region on based fundamental groups. -/
noncomputable def intoLink :
    FundamentalGroup _ S.overlapBase →* FundamentalGroup _ S.linkBase := FundamentalGroup.map
  (ContinuousMap.inclusion (s := (S.linkRegion : Set X) ∩ (S.companionRegion : Set X))
    inter_subset_left) S.overlapBase

/-- Inclusion of the torus collar into the companion region on based fundamental groups. -/
noncomputable def intoCompanion :
    FundamentalGroup _ S.overlapBase →* FundamentalGroup _ S.companionBase := FundamentalGroup.map
  (ContinuousMap.inclusion (s := (S.linkRegion : Set X) ∩ (S.companionRegion : Set X))
    inter_subset_right) S.overlapBase

/-- Inclusion of the link region into the exterior on based fundamental groups. -/
noncomputable def fromLink :
    FundamentalGroup _ S.linkBase →* FundamentalGroup X S.base := FundamentalGroup.map
  (ContinuousMap.subtypeVal (S.linkRegion : Set X)) S.linkBase

/-- Inclusion of the companion region into the exterior on based fundamental groups. -/
noncomputable def fromCompanion :
    FundamentalGroup _ S.companionBase →* FundamentalGroup X S.base := FundamentalGroup.map
  (ContinuousMap.subtypeVal (S.companionRegion : Set X)) S.companionBase

/-- The two oriented coordinates on the collar, with the real direction contractible. -/
noncomputable def basis : FundamentalGroup _ S.overlapBase ≃*
    Multiplicative ℤ × Multiplicative ℤ :=
  letI : Unique (FundamentalGroup ℝ (0 : ℝ)) := uniqueOfSubsingleton 1
  let forgetNormal : FundamentalGroup (Circle × Circle) (1, 1) × FundamentalGroup ℝ (0 : ℝ) ≃*
      FundamentalGroup (Circle × Circle) (1, 1) := MulEquiv.prodUnique
  (FundamentalGroup.homeomorphMulEquiv S.collar ((1, 1), (0 : ℝ))).symm.trans
    ((FundamentalGroup.prodMulEquiv (1, 1) (0 : ℝ)).trans
      (forgetNormal.trans (TauCeti.torusFundamentalGroupMulEquiv (1, 1))))

private theorem interiors_cover : interior (S.linkRegion : Set X) ∪
    interior (S.companionRegion : Set X) = univ := by
  simpa only [S.linkRegion.isOpen.interior_eq, S.companionRegion.isOpen.interior_eq] using S.covers

private theorem overlap_pathConnected :
    IsPathConnected ((S.linkRegion : Set X) ∩ (S.companionRegion : Set X)) := by
  let : PathConnectedSpace ↥((S.linkRegion : Set X) ∩ (S.companionRegion : Set X)) :=
    S.collar.surjective.pathConnectedSpace S.collar.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private theorem into_comm (x : FundamentalGroup _ S.overlapBase) :
    S.fromLink (S.intoLink x) = S.fromCompanion (S.intoCompanion x) := by
  obtain ⟨q⟩ := x
  induction q using Path.Homotopic.Quotient.ind
  rfl

end TorusCover

/-- Based equivalences for the two constituent groups that send the first overlap
generator to `m` and the companion longitude, and the second to `l` and the
companion meridian (X, lines 955–961). -/
structure PeripheralMarkingOf {X : Type} [TopologicalSpace X] (S : TorusCover X)
    (p : ℕ) (m l : LinkGroup) where
  /-- The marked based presentation of the link exterior. -/
  linkEquiv : FundamentalGroup _ S.linkBase ≃* LinkGroup
  /-- The marked based presentation of the torus-knot companion exterior. -/
  companionEquiv : FundamentalGroup _ S.companionBase ≃* TorusKnotGroup p
  link_meridian : linkEquiv (S.intoLink (S.basis.symm (ofAdd 1, 1))) = m
  link_longitude : linkEquiv (S.intoLink (S.basis.symm (1, ofAdd 1))) = l
  companion_longitude :
    companionEquiv (S.intoCompanion (S.basis.symm (ofAdd 1, 1))) = companionLongitude p
  companion_meridian :
    companionEquiv (S.intoCompanion (S.basis.symm (1, ofAdd 1))) = companionMeridian p

namespace PeripheralMarkingOf

variable {X : Type} [TopologicalSpace X] {S : TorusCover X} {p : ℕ} {m l : LinkGroup}
  (M : PeripheralMarkingOf S p m l)

private abbrev linkHom (_ : PeripheralMarkingOf S p m l) :=
  link m l (companionMeridian p) (companionLongitude p)

private abbrev companionHom (_ : PeripheralMarkingOf S p m l) :=
  companion m l (companionMeridian p) (companionLongitude p)

private theorem torus_hom_ext {G : Type} [Group G]
    {f g : Multiplicative ℤ × Multiplicative ℤ →* G}
    (hm : f (ofAdd 1, 1) = g (ofAdd 1, 1)) (hl : f (1, ofAdd 1) = g (1, ofAdd 1)) : f = g := by
  ext ⟨a, b⟩
  have h : (a, b) = ((ofAdd 1, 1) : Multiplicative ℤ × Multiplicative ℤ) ^ a.toAdd *
      ((1, ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) ^ b.toAdd := by
    ext <;> simp
  calc
    _ = f _ := congrArg f h
    _ = g _ := by simp only [map_mul, map_zpow, hm, hl]
    _ = _ := (congrArg g h).symm

private theorem agree :
    (M.linkHom.comp M.linkEquiv.toMonoidHom).comp S.intoLink =
      (M.companionHom.comp M.companionEquiv.toMonoidHom).comp S.intoCompanion := by
  have h := torus_hom_ext
    (f := ((M.linkHom.comp M.linkEquiv.toMonoidHom).comp S.intoLink).comp
      S.basis.symm.toMonoidHom)
    (g := ((M.companionHom.comp M.companionEquiv.toMonoidHom).comp S.intoCompanion).comp
      S.basis.symm.toMonoidHom)
    (by
      change M.linkHom (M.linkEquiv (S.intoLink (S.basis.symm (ofAdd 1, 1)))) =
        M.companionHom (M.companionEquiv (S.intoCompanion (S.basis.symm (ofAdd 1, 1))))
      rw [M.link_meridian, M.companion_longitude]
      exact meridian_eq _ _ _ _)
    (by
      change M.linkHom (M.linkEquiv (S.intoLink (S.basis.symm (1, ofAdd 1)))) =
        M.companionHom (M.companionEquiv (S.intoCompanion (S.basis.symm (1, ofAdd 1))))
      rw [M.link_longitude, M.companion_meridian]
      exact longitude_eq _ _ _ _)
  apply MonoidHom.ext
  intro x
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    DFunLike.congr_fun h (S.basis x)

private noncomputable def toPresentation :
    FundamentalGroup X S.base →* GroupOf m l (companionMeridian p) (companionLongitude p) :=
  TauCeti.vanKampenDesc S.interiors_cover S.link_pathConnected S.companion_pathConnected
    S.overlap_pathConnected S.overlapBase.property.1 S.overlapBase.property.2
    (M.linkHom.comp M.linkEquiv.toMonoidHom)
    (M.companionHom.comp M.companionEquiv.toMonoidHom) M.agree

@[simp] private theorem toPresentation_link (g : FundamentalGroup _ S.linkBase) :
    M.toPresentation (S.fromLink g) = M.linkHom (M.linkEquiv g) :=
  TauCeti.vanKampenDesc_map_left S.interiors_cover S.link_pathConnected S.companion_pathConnected
    S.overlap_pathConnected S.overlapBase.property.1 S.overlapBase.property.2 _ _ M.agree g

@[simp] private theorem toPresentation_companion (g : FundamentalGroup _ S.companionBase) :
    M.toPresentation (S.fromCompanion g) = M.companionHom (M.companionEquiv g) :=
  TauCeti.vanKampenDesc_map_right S.interiors_cover S.link_pathConnected S.companion_pathConnected
    S.overlap_pathConnected S.overlapBase.property.1 S.overlapBase.property.2 _ _ M.agree g

private noncomputable def fromPresentation :
    GroupOf m l (companionMeridian p) (companionLongitude p) →* FundamentalGroup X S.base :=
  lift m l (companionMeridian p) (companionLongitude p)
    (S.fromLink.comp M.linkEquiv.symm.toMonoidHom)
    (S.fromCompanion.comp M.companionEquiv.symm.toMonoidHom)
    (by
      change S.fromLink (M.linkEquiv.symm m) =
        S.fromCompanion (M.companionEquiv.symm (companionLongitude p))
      have h := congrArg M.linkEquiv.symm M.link_meridian
      rw [MulEquiv.symm_apply_apply] at h
      rw [← h, ← M.companion_longitude, MulEquiv.symm_apply_apply]
      exact S.into_comm _)
    (by
      change S.fromLink (M.linkEquiv.symm l) =
        S.fromCompanion (M.companionEquiv.symm (companionMeridian p))
      have h := congrArg M.linkEquiv.symm M.link_longitude
      rw [MulEquiv.symm_apply_apply] at h
      rw [← h, ← M.companion_meridian, MulEquiv.symm_apply_apply]
      exact S.into_comm _)

@[simp] private theorem fromPresentation_link (g : LinkGroup) :
    M.fromPresentation (M.linkHom g) = S.fromLink (M.linkEquiv.symm g) :=
  lift_link _ _ _ _ _ _ _ _ g

@[simp] private theorem fromPresentation_companion (g : TorusKnotGroup p) :
    M.fromPresentation (M.companionHom g) = S.fromCompanion (M.companionEquiv.symm g) :=
  lift_companion _ _ _ _ _ _ _ _ g

/-- Given based equivalences for the two constituents and their slope images on the
overlap, based van Kampen gives the amalgamated product identifying `m` with the
companion longitude and `l` with the companion meridian (X, lines 955–961). -/
noncomputable def groupEquiv :
    FundamentalGroup X S.base ≃* GroupOf m l (companionMeridian p) (companionLongitude p) :=
  MonoidHom.toMulEquiv M.toPresentation M.fromPresentation
    (by
      apply TauCeti.vanKampen_hom_ext S.interiors_cover S.link_pathConnected
        S.companion_pathConnected S.overlap_pathConnected
        S.overlapBase.property.1 S.overlapBase.property.2
      · exact MonoidHom.ext fun g => by
          change M.fromPresentation (M.toPresentation (S.fromLink g)) = S.fromLink g
          rw [toPresentation_link, fromPresentation_link, MulEquiv.symm_apply_apply]
      · exact MonoidHom.ext fun g => by
          change M.fromPresentation (M.toPresentation (S.fromCompanion g)) = S.fromCompanion g
          rw [toPresentation_companion, fromPresentation_companion, MulEquiv.symm_apply_apply])
    (by
      apply hom_ext m l (companionMeridian p) (companionLongitude p)
      · exact MonoidHom.ext fun g => by
          change M.toPresentation (M.fromPresentation (M.linkHom g)) = M.linkHom g
          rw [fromPresentation_link, toPresentation_link, MulEquiv.apply_symm_apply]
      · exact MonoidHom.ext fun g => by
          change M.toPresentation (M.fromPresentation (M.companionHom g)) =
            M.companionHom g
          rw [fromPresentation_companion, toPresentation_companion, MulEquiv.apply_symm_apply])

/-- Given the constituent equivalences and slope images, the amalgamated product
comparison restricts to the given link equivalence followed by the link inclusion
(X, lines 952–961). -/
@[simp] theorem groupEquiv_link (g : FundamentalGroup _ S.linkBase) :
    M.groupEquiv (S.fromLink g) =
      link m l (companionMeridian p) (companionLongitude p) (M.linkEquiv g) :=
  M.toPresentation_link g

/-- Given the constituent equivalences and slope images, the amalgamated product
comparison restricts to the given companion equivalence followed by the companion
inclusion (X, lines 955–961). -/
@[simp] theorem groupEquiv_companion (g : FundamentalGroup _ S.companionBase) :
    M.groupEquiv (S.fromCompanion g) =
      companion m l (companionMeridian p) (companionLongitude p) (M.companionEquiv g) :=
  M.toPresentation_companion g

end PeripheralMarkingOf

/-- Based equivalences for the two constituent groups that identify the ordered
link slopes `(m_J, l_J)` with `(λ_T, μ_T)` on the companion side (X, lines 955–961). -/
structure PeripheralMarking {X : Type} [TopologicalSpace X] (S : TorusCover X) (p : ℕ) where
  /-- The marked based presentation of the link exterior. -/
  linkEquiv : FundamentalGroup _ S.linkBase ≃* LinkGroup
  /-- The marked based presentation of the torus-knot companion exterior. -/
  companionEquiv : FundamentalGroup _ S.companionBase ≃* TorusKnotGroup p
  link_meridian : linkEquiv (S.intoLink (S.basis.symm (ofAdd 1, 1))) = LinkGroup.mJ
  link_longitude : linkEquiv (S.intoLink (S.basis.symm (1, ofAdd 1))) = LinkGroup.lJ
  companion_longitude :
    companionEquiv (S.intoCompanion (S.basis.symm (ofAdd 1, 1))) = companionLongitude p
  companion_meridian :
    companionEquiv (S.intoCompanion (S.basis.symm (1, ofAdd 1))) = companionMeridian p

namespace PeripheralMarking

variable {X : Type} [TopologicalSpace X] {S : TorusCover X} {p : ℕ} (M : PeripheralMarking S p)

private def asMarkedSlopes : PeripheralMarkingOf S p LinkGroup.mJ LinkGroup.lJ where
  linkEquiv := M.linkEquiv
  companionEquiv := M.companionEquiv
  link_meridian := M.link_meridian
  link_longitude := M.link_longitude
  companion_longitude := M.companion_longitude
  companion_meridian := M.companion_meridian

/-- Given based equivalences for the two constituents and the positive peripheral slope
images, based van Kampen gives the satellite knot group (X, lines 955–961). -/
noncomputable def groupEquiv : FundamentalGroup X S.base ≃* SatelliteKnotGroup p :=
  M.asMarkedSlopes.groupEquiv

/-- Given the positive peripheral marking, the satellite group equivalence restricts
to the link equivalence followed by the link inclusion (X, lines 952–961). -/
@[simp] theorem groupEquiv_link (g : FundamentalGroup _ S.linkBase) :
    M.groupEquiv (S.fromLink g) = satelliteLinkHom p (M.linkEquiv g) :=
  M.asMarkedSlopes.groupEquiv_link g

/-- Given the positive peripheral marking, the satellite group equivalence restricts
to the companion equivalence followed by the companion inclusion (X, lines 955–961). -/
@[simp] theorem groupEquiv_companion (g : FundamentalGroup _ S.companionBase) :
    M.groupEquiv (S.fromCompanion g) = satelliteCompanionHom p (M.companionEquiv g) :=
  M.asMarkedSlopes.groupEquiv_companion g

/-- Given the positive peripheral marking, the crossing-circle longitude maps to the
shared gluing meridian `λ_J = μ_T` (X, lines 955–958 and 1014–1026). -/
theorem groupEquiv_gluingMeridian :
    M.groupEquiv (S.fromLink (S.intoLink (S.basis.symm (1, ofAdd 1)))) =
      satelliteGluingMeridian p := by
  rw [groupEquiv_link, M.link_longitude]
  rfl

end PeripheralMarking

end ExoticS4.KnotBar.Satellite
