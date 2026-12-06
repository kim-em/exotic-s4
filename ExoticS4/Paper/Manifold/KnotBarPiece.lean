/-
Collared genus-two boundary markings and the geometric knot-bar interface.
-/
module

public import ExoticS4.Paper.Manifold.PantsDegree
public import ExoticS4.Paper.Manifold.PathGroup
public import ExoticS4.Topology.Pi1.FreeBasis
public import ExoticS4.Lib.HomotopySphere.AugmentedSingular.EulerOpenCover
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.Circle.Degree
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Collared knot-bar pieces

X l.652–656 permits a connected oriented three-manifold with a genus-two marked boundary
in place of the product handlebody. In the open-gluing construction the boundary is represented
by an embedded two-sided open collar in the interior, together with a compact core.

`GenusTwoMarking` records a closed oriented smooth surface of Euler characteristic `−2`,
three disjoint marked circles and the two pants complementary to them. The external circle
separates the two punctured-torus regions; each self circle belongs to its own region and its
complement there is one pants. Thus these are geometric markings, not abstract group elements.

`KnotBarPiece` adds a marked comparison of the actual path-order fundamental group with
`F(a,b) *_{ab=μ} π₁ E(K)` of (2.6), X l.857–888. This comparison and the meridian normal-generation
property are explicit input certificates. No existence theorem for a knot exterior, an unknot
handlebody collar, or a satellite is asserted here.
-/

@[expose] public section

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

/-- Each pants has its first two legs on its self cuff and its outer leg on the external cuff. -/
def pantsLegCuff (i : Fin 2) (r : Fin 3) : Fin 3 := if r = 2 then 2 else i.castSucc

/-- The second self leg is reversed; the external legs are reversed relative to one another. -/
def pantsLegReversed (i : Fin 2) (r : Fin 3) : Bool := decide (r = 1 ∨ (r = 2 ∧ i = 1))

/-- The two self legs and the two external legs occupy opposite sides of their annular collars. -/
noncomputable def pantsLegHeight (i : Fin 2) (r : Fin 3) : ℝ :=
  if r = 0 then -1 else if r = 1 then 1 else if i = 0 then -1 else 1

/-- The genus-two marking of X l.652–656. Genus is specified by compactness, connectedness,
orientation and Euler characteristic `−2`; a surface-classification theorem is not invoked.
The external cuff is `2`, and the two self cuffs are `0,1`. -/
structure GenusTwoMarking where
  /-- The closed boundary surface. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- A genuine manifold orientation. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) carrier (Fin 2)
  /-- The genus-two Euler characteristic, for the actual singular chain complex. -/
  euler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ carrier (-2)
  /-- The two self circles and the separating external circle. -/
  cuff : Fin 3 → C(Circle, carrier)
  /-- Each marked circle is embedded. -/
  cuff_embedding : ∀ r, Topology.IsEmbedding (cuff r)
  /-- The marked circles are smooth. -/
  cuff_smooth : ∀ r, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (cuff r)
  /-- Actual annular collars of the three marked circles. -/
  cuffCollar : Fin 3 → OpenPartialHomeomorph (Circle × ℝ) carrier
  /-- Each annular collar has its entire product as domain. -/
  cuffCollar_source : ∀ r, (cuffCollar r).source = univ
  /-- The zero slice is the marked circle. -/
  cuffCollar_zero : ∀ r u, cuffCollar r (u, 0) = cuff r u
  /-- Smoothness of the annular collar maps. -/
  cuffCollar_smooth : ∀ r, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    (cuffCollar r) (cuffCollar r).source
  /-- Smoothness of the annular collar inverses. -/
  cuffCollar_symm_smooth : ∀ r, ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (cuffCollar r).symm (cuffCollar r).target
  /-- The annular collars can be chosen mutually disjoint. -/
  disjoint_cuffCollars : Pairwise fun r s ↦
    Disjoint (cuffCollar r).target (cuffCollar s).target
  /-- The three marked circles are mutually disjoint. -/
  disjoint_cuffs : Pairwise fun r s ↦ Disjoint (range (cuff r)) (range (cuff s))
  /-- The two complementary pants, parametrized by `ℂ ∖ {0,1}`. -/
  pantsChart : Fin 2 → OpenPartialHomeomorph carrier ℂ
  /-- Each chart has the complete open pants as target. -/
  pants_target : ∀ i, (pantsChart i).target = PantsShear.pants
  /-- The pants parameters are smooth. -/
  pants_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
    (pantsChart i) (pantsChart i).source
  /-- The inverse pants parameters are smooth. -/
  pants_symm_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
    (pantsChart i).symm (pantsChart i).target
  /-- The three normalized positive pants legs have their actual cuff collar markings.
  This ties the boundary-degree convention of `PantsDegree` to the geometric self/external cuffs. -/
  pants_leg_collar : ∀ i r t, (pantsChart i).symm (PantsShear.legLoop r t) =
    cuffCollar (pantsLegCuff i r)
      ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),
        pantsLegHeight i r)
  /-- The pants are exactly the complement of the three marked circles. -/
  pants_complement : (pantsChart 0).source ∪ (pantsChart 1).source =
    (⋃ r, range (cuff r))ᶜ
  /-- The open punctured tori on the two sides of the external circle. -/
  torusRegion : Fin 2 → Opens carrier
  /-- Cutting the self circle in either punctured torus leaves its attaching pants. -/
  torusRegion_eq : ∀ i, (torusRegion i : Set carrier) =
    (pantsChart i).source ∪ range (cuff i.castSucc)
  /-- The two sides of the external circle are disjoint. -/
  disjoint_torusRegions : Disjoint (torusRegion 0 : Set carrier) (torusRegion 1 : Set carrier)
  /-- Each side of the external circle is connected. -/
  connected_torusRegion : ∀ i, IsConnected (torusRegion i : Set carrier)
  /-- The external circle separates precisely these two punctured tori. -/
  external_complement : (range (cuff 2))ᶜ =
    (torusRegion 0 : Set carrier) ∪ (torusRegion 1 : Set carrier)

attribute [instance] GenusTwoMarking.top GenusTwoMarking.t2 GenusTwoMarking.compact
  GenusTwoMarking.connected GenusTwoMarking.charted GenusTwoMarking.smooth

/-- A smooth open three-manifold with one marked genus-two collared end (X l.652–656).
The compact-core conditions prevent the collar from being unrelated to the ends of the space. -/
structure CollaredGenusTwoEnd where
  /-- The actual open three-manifold. Its model `ℂ × ℝ` has real dimension three. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace (ℂ × ℝ) carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ carrier]
  /-- An orientation of the three-manifold. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ × ℝ) carrier (Fin 3)
  /-- Its boundary marking. -/
  boundary : GenusTwoMarking
  /-- An actual open collar, with the marked boundary as its zero slice. -/
  collar : OpenPartialHomeomorph (boundary.carrier × ℝ) carrier
  /-- The whole product is embedded as the collar. -/
  collar_source : collar.source = univ
  /-- Smoothness of the collar map. -/
  collar_smooth : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
    collar collar.source
  /-- Smoothness of its inverse on the collar image. -/
  collar_symm_smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
    collar.symm collar.target
  /-- A compact core. -/
  core : Set carrier
  /-- Compactness is a statement about the actual topology. -/
  compact_core : IsCompact core
  /-- The compact core and the nonnegative collar exhaust the three-manifold. -/
  core_cover : core ∪ collar '' {p | 0 ≤ p.2} = univ
  /-- Sufficiently far along the collar one has left the compact core. -/
  core_disjoint_tail : Disjoint core (collar '' {p | 1 < p.2})
  /-- A common basepoint for the three marked loops. -/
  basepoint : carrier
  /-- Basing paths from the common basepoint to the collar's marked cuffs. -/
  tail : ∀ r : Fin 3, Path basepoint (collar (boundary.cuff r 1, 0))

attribute [instance] CollaredGenusTwoEnd.top CollaredGenusTwoEnd.t2
  CollaredGenusTwoEnd.connected CollaredGenusTwoEnd.charted CollaredGenusTwoEnd.smooth

namespace CollaredGenusTwoEnd

/-- The collar is an open embedding of its entire product domain. -/
theorem isOpenEmbedding_collar (H : CollaredGenusTwoEnd) : IsOpenEmbedding H.collar :=
  H.collar.isOpenEmbedding H.collar_source

/-- The collar is continuous on its entire product domain. -/
theorem continuous_collar (H : CollaredGenusTwoEnd) : Continuous H.collar := by
  simpa only [H.collar_source, continuousOn_univ] using H.collar.continuousOn

/-- The actual attaching pants collar inside the three-manifold. -/
noncomputable def pantsCollar (H : CollaredGenusTwoEnd) (i : Fin 2) :
    OpenPartialHomeomorph (ℂ × ℝ) H.carrier :=
  ((H.boundary.pantsChart i).symm.prod (OpenPartialHomeomorph.refl ℝ)).trans H.collar

/-- Its source is the whole pants times the collar coordinate. -/
theorem pantsCollar_source (H : CollaredGenusTwoEnd) (i : Fin 2) :
    (H.pantsCollar i).source = PantsShear.pants ×ˢ (univ : Set ℝ) := by
  simp [pantsCollar, H.collar_source,
    H.boundary.pants_target]

/-- The attaching pants collar is smooth in its product coordinates. -/
theorem pantsCollar_smooth (H : CollaredGenusTwoEnd) (i : Fin 2) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ (H.pantsCollar i)
      (PantsShear.pants ×ˢ (univ : Set ℝ)) := by
  have hp := (H.boundary.pants_symm_smooth i).prodMap
    (contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) univ)
  rw [H.boundary.pants_target] at hp
  exact H.collar_smooth.comp hp (fun _ _ ↦ by simp [H.collar_source])

/-- The inverse attaching pants collar is smooth on its image. -/
theorem pantsCollar_symm_smooth (H : CollaredGenusTwoEnd) (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ (H.pantsCollar i).symm
      (H.pantsCollar i).target := by
  have hp := (H.boundary.pants_smooth i).prodMap
    (contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) univ)
  change ContMDiffOn _ _ ∞
    (fun p ↦ ((H.boundary.pantsChart i) (H.collar.symm p).1, (H.collar.symm p).2))
    (H.collar.target ∩ H.collar.symm ⁻¹' ((H.boundary.pantsChart i).source ×ˢ univ))
  exact hp.comp (H.collar_symm_smooth.mono inter_subset_left) (fun _ hp ↦ hp.2)

/-- Inclusion of the zero slice of the boundary collar into the actual three-manifold. -/
noncomputable def boundaryMap (H : CollaredGenusTwoEnd) : C(H.boundary.carrier, H.carrier) where
  toFun b := H.collar (b, 0)
  continuous_toFun := H.continuous_collar.comp (continuous_id.prodMk continuous_const)

/-- The unbased marked circle, as an actual loop in the three-manifold's collar. -/
noncomputable def cuffLoop (H : CollaredGenusTwoEnd) (r : Fin 3) :
    Path (H.collar (H.boundary.cuff r 1, 0)) (H.collar (H.boundary.cuff r 1, 0)) :=
  (Circle.expLoop.map (H.boundary.cuff r).continuous).map H.boundaryMap.continuous

/-- The marked circle with the specified basing path. -/
noncomputable def basedCuff (H : CollaredGenusTwoEnd) (r : Fin 3) :
    Path H.basepoint H.basepoint :=
  ((H.tail r).trans (H.cuffLoop r)).trans (H.tail r).symm

/-- The marked element of the actual fundamental group, in the paper's path order. -/
noncomputable def cuffClass (H : CollaredGenusTwoEnd) (r : Fin 3) :
    PathGroup H.carrier H.basepoint := pathClass (H.basedCuff r)

end CollaredGenusTwoEnd

/-- The knot bar `H(K)` of X l.857–888 with its geometric boundary marking.
The marked isomorphism with (2.6) is a certificate to be supplied by a geometric construction;
normal generation of the two actual self circles will be a theorem, not an extra field. -/
structure KnotBarPiece where
  /-- The geometric open three-manifold and its marked collar. -/
  space : CollaredGenusTwoEnd
  /-- The knot exterior's fundamental group in (2.6). -/
  knotGroup : Type
  [group : Group knotGroup]
  /-- The knot meridian. -/
  meridian : knotGroup
  /-- The knot meridian normally generates the knot group. -/
  meridian_normal : Subgroup.normalClosure {meridian} = ⊤
  /-- The marked van Kampen comparison with the actual fundamental group. -/
  groupEquiv : PathGroup space.carrier space.basepoint ≃*
    Pi1.KnotBarGroup knotGroup meridian
  /-- The first collar self circle is the first free meridian of (2.6). -/
  selfA_eq : groupEquiv (space.cuffClass 0) =
    QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2)))
  /-- The second collar self circle is the second free meridian of (2.6). -/
  selfB_eq : groupEquiv (space.cuffClass 1) =
    QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))

attribute [instance] KnotBarPiece.group

namespace KnotBarPiece

/-- The two actual collar self circles normally generate the fundamental group of the
three-manifold, by (2.6) and Proposition 2.3 (X l.897–898). -/
theorem normallyGenerated (H : KnotBarPiece) :
    Subgroup.normalClosure {H.space.cuffClass 0, H.space.cuffClass 1} = ⊤ := by
  have h := Pi1.KnotBarGroup.normalClosure_selfCircles H.knotGroup H.meridian
    H.meridian_normal
  have hA : H.groupEquiv.symm
      (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (0 : Fin 2)))) =
      H.space.cuffClass 0 := H.groupEquiv.symm_apply_eq.mpr H.selfA_eq.symm
  have hB : H.groupEquiv.symm
      (QuotientGroup.mk (Monoid.Coprod.inl (FreeGroup.of (1 : Fin 2)))) =
      H.space.cuffClass 1 := H.groupEquiv.symm_apply_eq.mpr H.selfB_eq.symm
  simpa only [Subgroup.map_normalClosure _ H.groupEquiv.symm.toMonoidHom
      H.groupEquiv.symm.surjective,
    Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom, hA, hB,
    Subgroup.map_top_of_surjective H.groupEquiv.symm.toMonoidHom H.groupEquiv.symm.surjective] using
    congrArg (Subgroup.map H.groupEquiv.symm.toMonoidHom) h

/-- The actual four-dimensional handle bar `S¹ × H` (X l.652–656). -/
abbrev Bar (H : KnotBarPiece) := Circle × H.space.carrier

/-- The product smooth structure makes every certified bar a smooth four-manifold. -/
instance (H : KnotBarPiece) :
    IsManifold ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ H.Bar := inferInstance

/-- The four-dimensional attaching collar of either marked pants. -/
noncomputable def barPantsCollar (H : KnotBarPiece) (i : Fin 2) :
    OpenPartialHomeomorph (Circle × (ℂ × ℝ)) H.Bar :=
  (OpenPartialHomeomorph.refl Circle).prod (H.space.pantsCollar i)

/-- The attaching region is the circle times the pants times the collar coordinate. -/
theorem barPantsCollar_source (H : KnotBarPiece) (i : Fin 2) :
    (H.barPantsCollar i).source = univ ×ˢ (PantsShear.pants ×ˢ (univ : Set ℝ)) := by
  simp [barPantsCollar, H.space.pantsCollar_source]

/-- Smoothness of the bar's attaching collar. -/
theorem barPantsCollar_smooth (H : KnotBarPiece) (i : Fin 2) :
    ContMDiffOn ((𝓡 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)))
      ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) ∞ (H.barPantsCollar i)
      (univ ×ˢ (PantsShear.pants ×ˢ (univ : Set ℝ))) := by
  exact (contMDiffOn_id : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) univ).prodMap
    (H.space.pantsCollar_smooth i)

/-- Smoothness of the inverse bar attaching collar. -/
theorem barPantsCollar_symm_smooth (H : KnotBarPiece) (i : Fin 2) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ))
      ((𝓡 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) ∞ (H.barPantsCollar i).symm
      (H.barPantsCollar i).target := by
  exact (contMDiffOn_id : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) univ).prodMap
    (H.space.pantsCollar_symm_smooth i)

end KnotBarPiece

end ExoticS4.KnotBar
