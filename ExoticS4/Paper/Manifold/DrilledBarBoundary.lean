import ExoticS4.Paper.Manifold.SatelliteDrilledTube
import ExoticS4.Paper.Manifold.ClosedBarPlacement
import ExoticS4.Paper.Manifold.SatelliteSelfCuffs
import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup

/-! # The two return paths on the drilled satellite bar

X 868–879. Both ends use the same based meridian in the pants. Transport back
along the complementary spanning arc differs from transport down the product
strip by the preferred longitude in the peripheral fundamental group.
-/

open TauCeti Set Topology
open scoped unitInterval commutatorElement

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- Basepoint on the outer cuff of an end pants in the actual drilled space (X 868–872). -/
abbrev endBase (t : I) := physicalSlice p hp t (outerCuff 1)

/-- Travel from the low to the high end along the meridional strip (X 870–877). -/
def stripPath : Path (endBase p hp 0) (endBase p hp 1) :=
  ((Path.refl (outerCuff 1)).prod Path.id).map
    ((physicalBar p hp).toContinuousMap.comp (fromPants p hp).hom).continuous

/-- Return along the complementary boundary annulus, with its actual endpoints (X 871–873). -/
def outsidePath (n : ℤ) : Path (endBase p hp 1) (endBase p hp 0) :=
  (spanningArc p hp n).cast
    ((spanningArc_ends p hp n).1.symm.trans (spanningArc p hp n).source)
    ((spanningArc_ends p hp n).2.symm.trans (spanningArc p hp n).target)

/-- The word at an end of the common pants prism (X 864–870). -/
def endWord (t : I) (g : PathGroup Pants (outerCuff 1)) :
    PathGroup (physicalExterior p hp) (endBase p hp t) :=
  PathGroup.map (physicalSlice p hp t) _ g

/-- The two based end words are represented by the actual round strand circles
and their specified access paths on either end of the drilled bar (X 864–869). -/
theorem endWord_self_circles (t : I) :
    let f := physicalSlice p hp t
    endWord p hp t innerMeridianOne = PathGroup.conjPath (oneCuffAccess.map f.continuous)
      (pathClass (oneCuffLoop.map f.continuous)) ∧
    endWord p hp t innerMeridianZero = PathGroup.conjPath (zeroCuffAccess.map f.continuous)
      (pathClass (zeroCuffLoop.map f.continuous)) :=
  ⟨by rw [endWord, ← oneCuff_based, PathGroup.map_conjPath, PathGroup.map_pathClass],
   by rw [endWord, ← zeroCuff_based, PathGroup.map_conjPath, PathGroup.map_pathClass]⟩

/-- Both self meridians have one basing convention through the prism (X 868–879). -/
theorem strip_endWord (g : PathGroup Pants (outerCuff 1)) :
    PathGroup.conjPath (stripPath p hp) (endWord p hp 1 g) = endWord p hp 0 g :=
  pants_word_transport p hp Path.id g

/-- The low endpoint in the angular coordinates used to close the spanning arc
(X 869–873). -/
abbrev torusStart : Circle × Circle := (Circle.exp 0, Circle.exp (-(1 / 2 : ℝ)))

private theorem endBase_torus :
    endBase p hp 0 = physicalTorus p hp torusStart :=
  (physicalAnnulus_eq_torus p hp 1 0).trans <| congrArg (physicalTorus p hp) <|
    Prod.ext Circle.exp_zero.symm (by simp [longitudeArc])

/-- Read a peripheral loop at the same low basepoint as the two pants meridians
(X 864–879). -/
def peripheralLoop (γ : Path torusStart torusStart) : Path (endBase p hp 0) (endBase p hp 0) :=
  (γ.map (physicalTorus p hp).continuous).cast (endBase_torus p hp) (endBase_torus p hp)

/-- Gluing the two physical paths gives the actual torus loop, with its marked
basepoint, before passing to any group or representation (X 871–879). -/
theorem strip_outside (n : ℤ) :
    (stripPath p hp).trans (outsidePath p hp n) = peripheralLoop p hp (closingLoop n) :=
  Path.ext <| funext fun t ↦ by
    change _ = physicalTorus p hp ((fun q : ℝ × ℝ ↦ (Circle.exp q.1, Circle.exp q.2))
      ((Path.trans _ _) t))
    simp only [Path.trans_apply]
    split_ifs with h
    · exact (physicalAnnulus_eq_torus p hp 1 _).trans (congrArg (physicalTorus p hp)
        (Prod.ext Circle.exp_zero.symm rfl))
    · rfl

/-- Any peripheral representative of the preferred raw slope gives the same
*based* loop class in the drilled space (X 871–879, 960–961). -/
theorem preferred_return (γ : Path torusStart torusStart)
    (hm : Circle.degree (γ.map continuous_fst) = longitudeWinding)
    (hl : Circle.degree (γ.map continuous_snd) = 1) :
    pathClass ((stripPath p hp).trans (outsidePath p hp longitudeWinding)) =
      pathClass (peripheralLoop p hp γ) :=
  let L := closingLoop longitudeWinding
  have ed := closingLoop_degrees longitudeWinding
  have e := (torusFundamentalGroupMulEquiv torusStart).injective <|
    (torusFundamentalGroupMulEquiv_fromPath L).trans <|
      (Prod.ext (congrArg Multiplicative.ofAdd (ed.1.trans hm.symm))
        (congrArg Multiplicative.ofAdd (ed.2.trans hl.symm))).trans
        (torusFundamentalGroupMulEquiv_fromPath γ).symm
  let f := PathGroup.mapOfEq (physicalTorus p hp) (endBase_torus p hp).symm
  have he : f (pathClass L) = f (pathClass γ) := congrArg f (congrArg MulOpposite.op e)
  calc
    _ = pathClass (peripheralLoop p hp L) := congrArg pathClass (strip_outside p hp _)
    _ = f (pathClass L) := (PathGroup.mapOfEq_pathClass _ _ L).symm
    _ = f (pathClass γ) := he
    _ = _ := PathGroup.mapOfEq_pathClass _ _ γ

/-- Read the low self curve, the backward high self curve and the outside whisker
in path order (X 876–879). The orientation follows the inverse of the spanning arc
from the low end to the high end. -/
def externalReturn (g : PathGroup Pants (outerCuff 1)) :=
  endWord p hp 0 g *
    PathGroup.conjPath (outsidePath p hp longitudeWinding).symm (endWord p hp 1 g)⁻¹

/-- The boundary word of the joined arc and opposite meridians reads the
commutator with the inverse preferred longitude, at one actual basepoint.
Taking the one-hole meridian for g gives the orientation in X 876–883. -/
theorem externalReturn_eq (g : PathGroup Pants (outerCuff 1)) (γ : Path torusStart torusStart)
    (hm : Circle.degree (γ.map continuous_fst) = longitudeWinding)
    (hl : Circle.degree (γ.map continuous_snd) = 1) :
    externalReturn p hp g = ⁅endWord p hp 0 g, (pathClass (peripheralLoop p hp γ))⁻¹⁆ :=
  let outside := outsidePath p hp longitudeWinding
  let L := (stripPath p hp).trans outside
  let a := endWord p hp 0 g
  let b := endWord p hp 1 g
  have transport : PathGroup.conjPath L (PathGroup.conjPath outside.symm b) = a := by
    simpa only [L, PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.apply_symm_apply]
      using strip_endWord p hp g
  have ret := (PathGroup.conjPath L).symm_apply_eq.mpr transport.symm
  have backward : PathGroup.conjPath outside.symm b = (pathClass L)⁻¹ * a * pathClass L :=
    ret.symm.trans (by simp only [← PathGroup.conjPath_symm, PathGroup.conjPath_loop_apply,
      pathClass_symm, inv_inv])
  calc
    _ = a * (PathGroup.conjPath outside.symm b)⁻¹ := congrArg (a * ·) (map_inv _ b)
    _ = ⁅a, (pathClass L)⁻¹⁆ := by simp only [backward, commutatorElement_def, mul_inv_rev,
      inv_inv, mul_assoc]
    _ = _ := congrArg (fun l ↦ ⁅a, l⁻¹⁆) (preferred_return p hp γ hm hl)

/-- In the actual strip coordinates the radial displacement from the outer cuff
is halved, while angular displacement from the low endpoint recovers the original
height (X 861–867). These are the scale factors used in rounding the outer corner. -/
theorem pantsCoordinates_normal_units (q : Pants × I) :
    ‖((pantsCoordinates q).1 : ℂ)‖ - 1 = (‖q.1.val‖ - 2) / 2 ∧
      Complex.arg ((pantsCoordinates q).2 : ℂ) + 1 / 2 = q.2.val :=
  ⟨by change ‖q.1.val / 2‖ - 1 = _; rw [norm_div]; norm_num; ring,
   congrArg (fun v : Circle × ℝ × ℝ ↦ v.2.1)
    (annulusTransition_left (q := (1, q.2.val, 0))
      (abs_lt.mpr ⟨by linarith [q.2.property.1, Real.pi_gt_three],
        by linarith [q.2.property.2, Real.pi_gt_three]⟩))⟩

section Placement

variable {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)
private abbrev barSpace := (S.placedBar 0).marked.space

/-- On bar 03 of the selected sphere, a continuous injective physical placement
needs to send only the boundary into the zero slice. The charted interior can use
any three-dimensional atlas. The two-piece cover and its exact image then follow
(X 649–656, 857–867). -/
def coverOfBoundary (U : Set (physicalExterior p hp)) [Nonempty U] [ChartedSpace (ℂ × ℝ) U]
    (f : C(physicalExterior p hp, (barSpace S).carrier)) (hf : Function.Injective f)
    (hr : IsClosed ((barSpace S).collar '' {q | 0 ≤ q.2}))
    (hb : MapsTo f Uᶜ (range (barSpace S).boundaryMap)) :
    AnnulusCover p hp (barSpace S) :=
  haveI : CompactSpace (physicalExterior p hp) := (physicalBar p hp).compactSpace
  placedCover p hp f (f.continuous.isClosedEmbedding hf).isEmbedding
    ((barSpace S).range_eq_closedPiece_of_boundary U f hf hr hb)

/-- Read the physical words with the chosen sphere's own based marking, placing
all three curves by the same map and tail (X 864–879, 1476). -/
def placedReading (f : C(physicalExterior p hp, (barSpace S).carrier))
    (tail : Path (barSpace S).basepoint (f (endBase p hp 0))) :
    PathGroup (physicalExterior p hp) (endBase p hp 0) →* S.bars.H 0 :=
  (S.placedBar 0).marked.groupEquiv.toMonoidHom.comp <|
    (PathGroup.conjPath tail).toMonoidHom.comp (PathGroup.map f _)

/-- Once the first self meridian and the preferred longitude are calibrated at
the common basepoint, the external return has its specified commutator reading
on the selected sphere (X 876–883). -/
theorem placed_externalReturn (f : C(physicalExterior p hp, (barSpace S).carrier)) (tail)
    (ha : placedReading S f tail (endWord p hp 0 innerMeridianOne) = S.bars.selfA 0)
    (hl : placedReading S f tail (pathClass (peripheralLoop p hp (closingLoop longitudeWinding))) =
      S.bars.long 0) :
    placedReading S f tail (externalReturn p hp innerMeridianOne) =
      ⁅S.bars.selfA 0, (S.bars.long 0)⁻¹⁆ := by
  rw [externalReturn_eq p hp _ _ (closingLoop_degrees _).1 (closingLoop_degrees _).2,
    map_commutatorElement, map_inv, ha, hl]

/-- Under a boundary-respecting placement the original co-core, with even one foot
on the marked boundary, cannot lie in the positive side. This is the routing step
of X 1448–1450, for the selected pair's own bar. -/
theorem coCore_requires_routing {g : ℕ} (split : BarHeegaardSplitting (barSpace S) g)
    (f : C(physicalExterior p hp, (barSpace S).carrier)) (t : I)
    (hfoot : f (physicalBar p hp (BandDisk.coCore p hp (0, t))) ∈ range (barSpace S).boundaryMap) :
    ¬ range (f.comp ((physicalBar p hp).toContinuousMap.comp (BandDisk.coCore p hp))) ⊆
      split.positive :=
  fun h ↦ Set.disjoint_left.mp split.positive_disjoint_boundary
    (h ⟨(0, t), rfl⟩) hfoot

end Placement

end ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube
