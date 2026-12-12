/-
Unified pure-library assembly for the rounded split-saddle Lee core, connected graft Euler-parity
and disjoint-spectator factorization, closed split-film generated-Lee evaluation, and signed
orientation / lifted disk birth phase calibration (Geometric Foundation #2 First Lemma;
Paper F §2 l.578–605, 692–713, 1272–1306, 1351–1354; Ren–Willis Prop. 2.8(5)).
-/
module

public import ExoticS4.Lib.Movie.SaddleSeam
public import ExoticS4.Lib.Movie.CommonSurfaceModel
public import ExoticS4.Lib.Movie.RoundingBirthChart
public import ExoticS4.Lib.Movie.LeeGraft
public import ExoticS4.Lib.Movie.LeeClosedSheet
public import ExoticS4.Lib.Movie.LeeSpectator
public import ExoticS4.Lib.Movie.LeeSplitFilm
public import ExoticS4.Lib.Movie.GeneratedLee
public import ExoticS4.Lib.Movie.LeeBallCalibration
public import ExoticS4.Lib.Gl2.Tangle.Movie.MarkedLee
public import ExoticS4.Lib.Gl2.Tangle.Movie.LeeSplitSaddle
public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedFillingLee
public import ExoticS4.Lib.Gluing.LiftedDiskBirth

/-!
# Split-Saddle Lee Core, Spectator Factorization, Closed Split-Film & Birth Phase Assembly

This pure-library module bridges the geometric core, Lee orientation-sum, generated-Lee film,
and signed phase-rigidity libraries toward Geometric Foundation #2 First Lemma
(`blueprint/spikes/GEOMETRIC-INPUTS.md` lines 22 & 38):

1. **Rounded split-saddle seam, straightening & birth-chart core (`SplitSaddleCorePackage`)**:
   Combines `SaddleSeam`, `CommonSurfaceModel`, `RoundingBirthChart`, `LeeRoundedCore`, and
   `LeeRelativeShell` into a framed compact saddle-core package, proves lateral boundary matching
   invariance under motions, isolated closed births, and curved-sheet straightening shears,
   constructs the explicit lower-hemisphere rounding birth-chart homeomorphism, and packages the
   model saddle-seam obstruction.

2. **Connected graft Euler-parity & disjoint-spectator factorization
   (`leeGraft_spectator_factorization`)**:
   Unifies `LeeGraft`, `LeeClosedSheet`, `LeeSurfaceParity`, and `LeeSpectator`, exporting
   outgoing boundary disjointness, closed-sheet even Euler parity, connected split-saddle graft
   Euler additivity (`χ = -1` on the pants shell), explicit split-coordinate factorization with
   an arbitrary disjoint spectator, general-genus capped-shell factorization, and relative-isotopy
   invariance.

3. **Closed split-film evaluation & generated-Lee isotopy comparison**:
   Bridges `LeeSplitFilm`, `LeeRoundedMovie`, `LeeRoundedSplit`, `GeneratedLee`, `LeeSplitSaddle`,
   `LeeBallCalibration`, and `TransportedFillingLee`, feeding the exact `closedSplitWord` chain
   identity directly into `generatedLeeCobordism` on grafted split saddles and their relative
   isotopies, recovering rational orientation coordinates by injectivity, and lifting transported
   Lee-fiber filling comparisons back to polynomial chain homotopies.

4. **Signed Lee orientation non-cancellation & lifted disk birth phase calibration**:
   Generalizes `MarkedLee.MM13.lee_down_not_homotopic_neg` to arbitrary scalar phases
   (`mm13_lee_down_phase_rigid`), packages `MM14` cut transport, and pairs it with
   `LiftedDiskBirth` (`LiftedDiskBirthPhasePackage`, product-band insertion, and char-0 sign
   non-cancellation on balanced cap pairings).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SplitSaddleLeeCoreAssembly

open CategoryTheory Set Function Metric Topology TauCeti
open ExoticS4.Movie ExoticS4.Movie.LeeFilling ExoticS4.Movie.OrderedCutCylinder
open ExoticS4.Movie.SignedSphericalMovies
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.MovieTool.BentMorse
open scoped BigOperators ContDiff ContinuousMap Manifold TensorProduct

/-! ### Section 1: Rounded Split-Saddle Seam, Straightening & Birth-Chart Core -/

section SplitSaddleCore

/-- Framed compact core package for a rounded split saddle `S : SphericalCobordism source target`,
bundling its three-region planar pants charts, the physical two-circle ordering on the outgoing
link, and the circular seam homeomorphism on the incoming link (F l.1294–1306). -/
structure SplitSaddleCorePackage {source target : FramedLink}
    (S : SphericalCobordism source target) where
  /-- Three closed regions on `Core S.filling 1` glued onto the compact planar pants model. -/
  charts : S.RoundedSplitCharts
  /-- Physical ordering of the two outgoing link components. -/
  out : Bool ≃ LinkComponent target
  /-- Circular seam homeomorphism of the incoming link support. -/
  seam : linkSupport source ≃ₜ Circle

namespace SplitSaddleCorePackage

variable {source target : FramedLink} {S T : SphericalCobordism source target}

/-- Construct a `SplitSaddleCorePackage` directly from a core homeomorphism to `planarSurface 2`
together with outgoing circle order and circular incoming seam (F l.1299–1306). -/
def ofCoreHomeomorph (e : Core S.filling 1 ≃ₜ planarSurface 2)
    (out : Bool ≃ LinkComponent target) (seam : linkSupport source ≃ₜ Circle) :
    SplitSaddleCorePackage S where
  charts := SphericalCobordism.RoundedSplitCharts.ofCoreHomeomorph e
  out := out
  seam := seam

/-- Construct a `SplitSaddleCorePackage` from an injective continuous planar reading of the compact
core whose range is `planarSurface 2` (F l.1299–1306). -/
def ofPlanarCoordinates (p : C(Core S.filling 1, ℂ)) (hinj : Injective p)
    (hrange : range p = planarSurface 2) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) : SplitSaddleCorePackage S where
  charts := SphericalCobordism.RoundedSplitCharts.ofPlanarCoordinates p hinj hrange
  out := out
  seam := seam

/-- Transport a `SplitSaddleCorePackage` across a collar-relative shell isotopy `S.Isotopic T`,
retaining the physical outgoing circle order and circular incoming seam (F l.1299–1306). -/
def transport (pkg : SplitSaddleCorePackage S) (motion : S.Isotopic T) :
    SplitSaddleCorePackage T where
  charts := pkg.charts.transport motion
  out := pkg.out
  seam := pkg.seam

/-- The glued compact-core homeomorphism to the standard planar pair of pants (F l.1294–1306). -/
@[no_expose] def coreHomeomorph (pkg : SplitSaddleCorePackage S) :
    Core S.filling 1 ≃ₜ planarSurface 2 :=
  pkg.charts.coreHomeomorph

/-- The carrier of the rounded split saddle is connected (F l.1294–1306). -/
theorem connectedSpace_carrier (pkg : SplitSaddleCorePackage S) :
    ConnectedSpace S.filling.surface.carrier :=
  pkg.charts.connectedSpace_carrier

/-- The incoming seam link support is connected (F l.1294–1306). -/
theorem source_connected (pkg : SplitSaddleCorePackage S) :
    ConnectedSpace (linkSupport source) :=
  pkg.seam.connectedSpace_iff.mpr inferInstance

/-- The outgoing link of the rounded split saddle has exactly two components (F l.1294–1306). -/
theorem target_card (pkg : SplitSaddleCorePackage S) :
    Nat.card (LinkComponent target) = 2 :=
  (Nat.card_congr pkg.out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- Every labelled version of the rounded split saddle has sheet Euler characteristic `-1`
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem sheetEuler_eq_neg_one (pkg : SplitSaddleCorePackage S)
    (v : Label source) (c : Sheet (S.labelled v)) :
    sheetEuler (S.labelled v) c = -1 := by
  let : ConnectedSpace (S.labelled v).surface.carrier := pkg.connectedSpace_carrier
  exact sheetEuler_of_planarPants (S.labelled v) (unitEndRadius S.inUnitBall) c pkg.coreHomeomorph

/-- The exponent numerator of the rounded split saddle is even, equal to `2` (F l.1294–1306). -/
theorem shellParity_even (pkg : SplitSaddleCorePackage S)
    (v : Label source) (c : Sheet (S.labelled v)) :
    Even (-sheetEuler (S.labelled v) c + (Nat.card (LinkComponent target) : ℤ) - 1) := by
  refine ⟨1, ?_⟩
  rw [pkg.sheetEuler_eq_neg_one v c, pkg.target_card]
  norm_num

/-- Evaluating the rounded split saddle in its physical outgoing circle order produces the signed
`splitCoordinates` (`2` on agree, `-2` on reverse, `0` on mixed) (F l.1294–1306). -/
theorem evaluate_eq_splitCoordinates (pkg : SplitSaddleCorePackage S) (v : Label source) :
    (fun σ => evaluate (S.labelled v) (σ ∘ pkg.out.symm)) =
      splitCoordinates (fun c => v (fun _ => c)) :=
  S.evaluate_roundedSplit pkg.charts pkg.out pkg.seam v

end SplitSaddleCorePackage

/-- Push a `PortedCut` forward along an ambient homeomorphism `e : A ≃ₜ A` (F l.582–586). -/
def transportPortedCut {A I : Type*} [TopologicalSpace A]
    (e : A ≃ₜ A) (S : PortedCut A I) : PortedCut A I where
  carrier := e '' S.carrier
  port i := e (S.port i)
  port_mem i := mem_image_of_mem e (S.port_mem i)

/-- Pushing a `PortedCut` forward by a homeomorphism and adding a disjoint closed component yields
an elementary equivalence preserving lateral boundary matching (F l.582–586, 692–708). -/
theorem portedCut_matching_invariant_of_motion_and_closed {A I : Type*} [TopologicalSpace A]
    {S U : PortedCut A I} (e : A ≃ₜ A) (K : Set A)
    (hS : IsClosed S.carrier) (hK : IsClosed K)
    (hDisj : Disjoint (e '' S.carrier) K)
    (hCarrier : (e '' S.carrier) ∪ K = U.carrier)
    (hPorts : (fun i => e (S.port i)) = U.port) :
    Relation.EqvGen PortedCut.Elementary S U ∧ S.matching = U.matching := by
  let T := transportPortedCut e S
  have h1 : PortedCut.Elementary S T := PortedCut.Elementary.motion e rfl (fun _ => rfl)
  have h2 : PortedCut.Elementary T U :=
    PortedCut.Elementary.addClosed K (e.isClosedMap _ hS) hK hDisj hCarrier hPorts
  have hrel : Relation.EqvGen PortedCut.Elementary S U :=
    Relation.EqvGen.trans S T U (Relation.EqvGen.rel S T h1) (Relation.EqvGen.rel T U h2)
  exact ⟨hrel, PortedCut.matching_eq_of_elementary hrel⟩

/-- Curved-sheet simultaneous straightening (`CommonSurfaceModel.graphFamilyStraightening`)
preserves lateral boundary matching on any `PortedCut`, retains every normal sector on every port,
and fixes every port lying on a zero-displacement fiber (F l.711–713). -/
theorem portedCut_matching_of_straightening {P I : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P × E2 → E2) (hg : ContDiff ℝ ∞ g)
    (S : PortedCut (P × (E2 × E2)) I) :
    let e := (graphFamilyStraightening g hg).toHomeomorph
    let T := transportPortedCut e S
    S.matching = T.matching ∧
      (∀ (sector : Set E2) (i : I), (T.port i).2.2 ∈ sector ↔ (S.port i).2.2 ∈ sector) ∧
      (∀ (i : I), g ((S.port i).1, (S.port i).2.2) = 0 → T.port i = S.port i) := by
  dsimp only
  let e := (graphFamilyStraightening g hg).toHomeomorph
  have hElem : PortedCut.Elementary S (transportPortedCut e S) :=
    PortedCut.Elementary.motion e rfl (fun _ => rfl)
  refine ⟨hElem.matching_eq, fun sector i => graphFamilyStraightening_sector g hg sector (S.port i),
    fun i hi => graphFamilyStraightening_fixed g hg hi⟩

/-- Complete model saddle-seam lateral matching package: both seams are level restrictions of the
same framed saddle trace with nonvanishing `x`-coordinate, their lateral port pairings are swapped
(`0 ↔ 1` below, `0 ↔ 0` above), and no finite chain of port-preserving motions and isolated closed
births/deaths connects them (F l.582–586, 692–708). -/
theorem saddleSeam_lateral_matching_obstruction :
    (∀ upper, (MorseModel.saddleSeam upper).carrier =
      (MorseModel.trace .saddle MorseModel.saddleSquare
        (MorseModel.cutHeight false) (MorseModel.cutHeight true)).carrier ∩
        {p | p.1 = MorseModel.cutHeight upper}) ∧
    (∀ upper p, p ∈ (MorseModel.saddleSeam upper).carrier → p.2.1.1 ≠ 0) ∧
    (MorseModel.saddleSeam false).matching (Sum.inl 0) (Sum.inr 1) ∧
    ¬ (MorseModel.saddleSeam false).matching (Sum.inl 0) (Sum.inr 0) ∧
    (MorseModel.saddleSeam true).matching (Sum.inl 0) (Sum.inr 0) ∧
    ¬ Relation.EqvGen PortedCut.Elementary
      (MorseModel.saddleSeam false) (MorseModel.saddleSeam true) := by
  refine ⟨MorseModel.saddleSeam_carrier, fun upper _ hp => MorseModel.saddleSeam_x_ne_zero upper hp,
    ?_, ?_, ?_, MorseModel.saddleSeam_not_elementary⟩
  · exact (MorseModel.saddleSeam_matching_iff false 0 1).mpr (by decide)
  · rw [MorseModel.saddleSeam_matching_iff false 0 0]
    decide
  · exact (MorseModel.saddleSeam_matching_iff true 0 0).mpr (by decide)

/-- Explicit homeomorphism between the open lower hemisphere `{p | p.2 < 0}` and the open Morse
birth chart `{q | q.1 < 1}`, constructed from `sphereBirthCoord` and `sphereBirthInverse`
(F l.582–586, 692–698). -/
def lowerHemisphereHomeomorph :
    {p : (ℝ × ℝ × ℝ) × ℝ // p.2 < 0} ≃ₜ {q : MorseModel.Ambient // q.1 < 1} where
  toFun p := ⟨sphereBirthCoord p.val, by
    change 1 - p.val.2 ^ 2 < 1
    nlinarith [p.property]⟩
  invFun q := ⟨sphereBirthInverse q.val, by
    change -Real.sqrt (1 - q.val.1) < 0
    have hpos : 0 < 1 - q.val.1 := sub_pos.mpr q.property
    linarith [Real.sqrt_pos.mpr hpos]⟩
  left_inv p := Subtype.ext (sphereBirthInverse_left p.property)
  right_inv q := Subtype.ext (sphereBirthInverse_right q.property)
  continuous_toFun :=
    (sphereBirthCoord_smooth.continuous.comp continuous_subtypeVal).subtype_mk fun p => by
      change 1 - p.val.2 ^ 2 < 1
      nlinarith [p.property]
  continuous_invFun := by
    have hcont : Continuous (fun q : {q : MorseModel.Ambient // q.1 < 1} =>
        sphereBirthInverse q.val) :=
      sphereBirthInverse_smooth.continuousOn.comp_continuous continuous_subtypeVal
        (fun q => q.property)
    exact hcont.subtype_mk _

/-- Rounding birth-chart summary: on the lower hemisphere `{p | p.2 < 0}`, `sphereBirthCoord` is
smooth with smooth inverse `sphereBirthInverse` on `{q | q.1 < 1}`, strictly monotone in height on
`Iic 0`, rotates the normal framing onto `MorseModel.normal .birth`, identifies
`roundingSphere.carrier` with the birth zero locus, and preserves lateral boundary matching of any
`PortedCut` supported in the lower hemisphere (F l.582–586, 692–698). -/
theorem roundingBirthChart_summary {I : Type*}
    (C : PortedCut {p : (ℝ × ℝ × ℝ) × ℝ // p.2 < 0} I) :
    ContDiff ℝ ∞ sphereBirthCoord ∧
    ContDiffOn ℝ ∞ sphereBirthInverse {q : MorseModel.Ambient | q.1 < 1} ∧
    StrictMonoOn (fun t : ℝ => 1 - t ^ 2) (Iic 0) ∧
    (∀ p : (ℝ × ℝ × ℝ) × ℝ,
      MorseModel.normal .birth (sphereBirthCoord p) =
        WithLp.toLp 2 ![-roundingSphere.f p 1, roundingSphere.f p 0]) ∧
    (∀ p : (ℝ × ℝ × ℝ) × ℝ,
      p ∈ roundingSphere.carrier ↔ MorseModel.normal .birth (sphereBirthCoord p) = 0) ∧
    C.matching =
      ({ carrier := lowerHemisphereHomeomorph '' C.carrier
         port := fun i => lowerHemisphereHomeomorph (C.port i)
         port_mem := fun i => mem_image_of_mem _ (C.port_mem i) } :
        PortedCut {q : MorseModel.Ambient // q.1 < 1} I).matching := by
  refine ⟨sphereBirthCoord_smooth, sphereBirthInverse_smooth, sphereBirthHeight_mono,
    sphereBirthCoord_normal, roundingSphere_mem_iff_birth, ?_⟩
  funext i j
  exact propext (lowerHemisphereHomeomorph.isInducing.joinedIn_image
    (C.port_mem i) (C.port_mem j)).symm

end SplitSaddleCore

/-! ### Section 2: Connected Graft Euler-Parity & Disjoint-Spectator Factorization -/

section GraftSpectatorFactorization

/-- Outgoing boundary disjointness for any embedded spectator union `IsSpectatorUnion`, proved
directly from the common radial conical cutoff and carrier disjointness (F l.1294–1306). -/
theorem spectator_boundary_disjoint {L K M : FramedLink}
    {D : BallFilling Label L} {S : BallFilling Label K} {T : BallFilling Label M}
    {a : Fin T.n ≃ Fin D.n ⊕ Fin S.n} (u : IsSpectatorUnion D S T a) :
    Disjoint (linkSupport L) (linkSupport K) := by
  let r : ℝ := max (endRadius D).radius (endRadius S).radius
  have hr : 0 < r := lt_of_lt_of_le (endRadius D).pos (le_max_left _ _)
  refine Set.disjoint_left.mpr fun x hL hK => ?_
  have hnorm : ‖r • x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hL.2, mul_one]
  have hxD : r • x ∈ D.surface.carrier :=
    ((endRadius D).cone (r • x) (hnorm.symm ▸ le_max_left _ _)).mpr
      ((L.smul_mem_cone r hr x).mpr hL.1)
  have hxS : r • x ∈ S.surface.carrier :=
    ((endRadius S).cone (r • x) (hnorm.symm ▸ le_max_right _ _)).mpr
      ((K.smul_mem_cone r hr x).mpr hK.1)
  exact Set.disjoint_left.mp u.disjoint hxD hxS

/-- Closed-sheet Euler parity and exact half-Euler exponent formula: any sheet with no incident
input or output circles has even Euler number and exponent `-sheetEuler / 2` (F l.1294–1306;
Ren–Willis equation (12)). -/
theorem closedSheet_euler_and_exponent {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (c : Sheet F) (e : EndRadius F)
    (hIn : ∀ i z, inputSheet F i z ≠ c) (hOut : ∀ z, e.outputSheet z ≠ c) :
    Even (sheetEuler F c) ∧ 2 * exponent F e.outputSheet c = -sheetEuler F c :=
  ⟨even_sheetEuler_of_noBoundary F c e hIn hOut,
    two_mul_exponent_of_noBoundary F c e hIn hOut⟩

/-- In an embedded spectator union, the outgoing link decomposes as a disjoint union and any
closed sheet of the spectator has even Euler characteristic and exact half-Euler Lee exponent
(F l.1294–1306). -/
theorem spectator_closedSheet_parity {L K M : FramedLink}
    {D : BallFilling Label L} {Sp : BallFilling Label K} {T : BallFilling Label M}
    {a : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n} (u : IsSpectatorUnion D Sp T a)
    (c : Sheet Sp) (e : EndRadius Sp)
    (hIn : ∀ i z, inputSheet Sp i z ≠ c) (hOut : ∀ z, e.outputSheet z ≠ c) :
    linkSupport M = linkSupport L ∪ linkSupport K ∧
    Disjoint (linkSupport L) (linkSupport K) ∧
    Even (sheetEuler Sp c) ∧ 2 * exponent Sp e.outputSheet c = -sheetEuler Sp c :=
  ⟨u.boundary_union, spectator_boundary_disjoint u,
    even_sheetEuler_of_noBoundary Sp c e hIn hOut,
    two_mul_exponent_of_noBoundary Sp c e hIn hOut⟩

/-- **Connected graft Euler-parity & disjoint-spectator factorization** (F l.1294–1306,
1351–1354; Ren–Willis Prop. 2.8(5)):

Given a one-input split-saddle shell `B` with planar-pants compact core, a connected positive-arity
inner filling `G` grafted along `i : Fin B.n` to produce `D`, and an embedded disjoint spectator
union `u : IsSpectatorUnion D Sp T e`, proves simultaneously:
1. Outgoing boundary union and disjointness (`linkSupport M = linkSupport L ∪ linkSupport K` and
   `Disjoint (linkSupport L) (linkSupport K)`);
2. Boundary circle counts (`(1, 2)` on the shell, preserved incoming circle count on the graft);
3. Exact sheet Euler characteristic on the shell (`-1`) and grafted sheet (`sheetEuler G - 1`);
4. Exact Lee orientation-sum factorization for every spectator label tuple `w` and every outgoing
   orientation `o : LinkComponent M → Bool`. -/
theorem leeGraft_spectator_factorization {L K M : FramedLink}
    {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M}
    {e : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n}
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (positive : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : B.IsSubstAlong i G D a) (hL : Nat.card (LinkComponent L) = 2)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (b : EndRadius B)
    (pants : Core B b.radius ≃ₜ planarSurface 2)
    (u : IsSpectatorUnion D Sp T e) :
    (linkSupport M = linkSupport L ∪ linkSupport K ∧ Disjoint (linkSupport L) (linkSupport K)) ∧
    ((Nat.card (InputCircle B), Nat.card (LinkComponent L)) = (1, 2) ∧
      Nat.card (InputCircle D) = Nat.card (InputCircle G)) ∧
    (∀ (cB : Sheet B) (cG : Sheet G) (cD : Sheet D),
      sheetEuler B cB = -1 ∧ sheetEuler D cD = sheetEuler G cG - 1) ∧
    (∀ w : ∀ j, Label (Sp.link j),
      operation T (u.assembleLabels D.label w) =
        operationWithSpectator Sp u.splitBoundary
          (operation B (Function.update B.label i (operation G G.label))) w) ∧
    (∀ (w : ∀ j, Label (Sp.link j)) (o : LinkComponent M → Bool),
      operation T (u.assembleLabels D.label w) o =
        operation B (Function.update B.label i (operation G G.label))
          (o ∘ u.splitBoundary.symm ∘ Sum.inl) *
        operation Sp w (o ∘ u.splitBoundary.symm ∘ Sum.inr)) := by
  let : ConnectedSpace (linkSupport (B.link i)) := seam.connectedSpace_iff.mpr inferInstance
  let : Unique (LinkComponent (B.link i)) :=
    uniqueOfSubsingleton (ConnectedComponents.mk (seam.symm 1))
  let : ConnectedSpace D.surface.carrier := graft_connected graft hG seam
  have hCounts := graft_boundaryCounts hB graft hL
  have hGraftLaw := operation_graft_connected hB positive hG graft hL seam b pants
  refine ⟨⟨u.boundary_union, spectator_boundary_disjoint u⟩, ⟨hCounts.1, hCounts.2.1⟩, ?_, ?_, ?_⟩
  · intro cB cG cD
    have hBchi : sheetEuler B cB = -1 := sheetEuler_of_planarPants B b cB pants
    have hAdd : sheetEuler D cD = sheetEuler B cB + sheetEuler G cG :=
      sheetEuler_graft hG graft cB cG cD seam
    exact ⟨hBchi, by omega⟩
  · intro w
    exact u.operation_union_graft hGraftLaw w
  · intro w o
    rw [u.operation_union_graft hGraftLaw w]
    change splitOrientationLabels u.splitBoundary
      (operation B (Function.update B.label i (operation G G.label)) ⊗ₜ[ℚ] operation Sp w) o = _
    exact splitOrientationLabels_tmul u.splitBoundary _ _ o

/-- Specialization of `leeGraft_spectator_factorization` to a `SplitSaddleCorePackage S`:
evaluates the embedded union of a grafted rounded split saddle and an arbitrary disjoint spectator
explicitly as `splitCoordinates` on the inner filling times the spectator operation
(F l.1294–1306, 1351–1354). -/
theorem leeGraft_spectator_factorization_of_package {source target K M : FramedLink}
    {S : SphericalCobordism source target} (pkg : SplitSaddleCorePackage S)
    {G : BallFilling Label source} {D : BallFilling Label target}
    {v : Label source}
    {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M}
    {e : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n}
    [ConnectedSpace G.surface.carrier]
    (positive : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : (S.labelled v).IsSubstAlong S.inputIndex G D a)
    (u : IsSpectatorUnion D Sp T e)
    (w : ∀ j, Label (Sp.link j)) (o : LinkComponent M → Bool) :
    operation T (u.assembleLabels D.label w) o =
      splitCoordinates (fun c => evaluate G (fun _ => c))
        (fun b => o (u.splitBoundary.symm (.inl (pkg.out b)))) *
      operation Sp w (o ∘ u.splitBoundary.symm ∘ Sum.inr) := by
  let : ConnectedSpace (S.labelled v).surface.carrier := pkg.connectedSpace_carrier
  have hFact := leeGraft_spectator_factorization (B := S.labelled v) (i := S.inputIndex)
    S.one positive hG graft pkg.target_card pkg.seam (unitEndRadius S.inUnitBall)
    pkg.coreHomeomorph u
  rw [hFact.2.2.2.2 w o]
  congr 1
  change evaluate ((S.labelled v).updateLabel S.inputIndex (evaluate G))
    (o ∘ u.splitBoundary.symm ∘ Sum.inl) = _
  have heq : evaluate ((S.labelled v).updateLabel S.inputIndex (evaluate G)) =
      evaluate (S.labelled (evaluate G)) :=
    congrArg evaluate (S.labelled_updateLabel v (evaluate G))
  rw [heq]
  let σ : Bool → Bool := fun b => o (u.splitBoundary.symm (.inl (pkg.out b)))
  have hσ : o ∘ u.splitBoundary.symm ∘ Sum.inl = σ ∘ pkg.out.symm := by
    funext z
    simp [σ]
  rw [hσ]
  exact congrFun (pkg.evaluate_eq_splitCoordinates (evaluate G)) σ

/-- General-genus capped-shell version of disjoint-spectator factorization: any connected shell
with a closed oriented capping `M₀` composes with a connected graft and factors across any
embedded disjoint spectator union (F l.1294–1306; Ren–Willis equation (12)). -/
theorem leeGraft_spectator_factorization_of_capping {M₀ : Type}
    [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀] [ConnectedSpace M₀]
    [ChartedSpace (Fin 2 → ℝ) M₀] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M₀]
    {L K M : FramedLink} {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M}
    {e : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n}
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (hG : G.IsInUnitBall) (graft : B.IsSubstAlong i G D a)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (c : Sheet B)
    (orient : HomologicalOrientation M₀ (Fin 2 → ℝ) 2) {P : Set M₀} (hP : P.Finite)
    (sheet : {x : B.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ ↥Pᶜ)
    (points : P ≃ LinkComponent L ⊕ InputCircle B)
    (u : IsSpectatorUnion D Sp T e) (w : ∀ j, Label (Sp.link j)) :
    operation T (u.assembleLabels D.label w) =
      operationWithSpectator Sp u.splitBoundary
        (operation B (Function.update B.label i (operation G G.label))) w :=
  u.operation_union_graft
    (operation_graft_connected_of_capping hB hG graft seam c orient hP sheet points) w

/-- Relative isotopy compatibility of grafted split saddles with a disjoint spectator: two ordered
grafts of the same inner filling into collar-relative isotopic split saddles are related by a
signed isotopy with coefficient `+1` and yield identical split-coordinate spectator factorizations
(F l.203–210, 1294–1306, 1351–1354). -/
theorem leeGraft_spectator_isotopy_ordered {source target K M : FramedLink}
    {S S' : SphericalCobordism source target} (pkg : SplitSaddleCorePackage S)
    (motion : S.Isotopic S')
    {G : BallFilling Label source} {D D' : BallFilling Label target} {v : Label source}
    {a' : Fin D'.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M}
    {e : Fin T.n ≃ Fin D'.n ⊕ Fin Sp.n}
    [ConnectedSpace G.surface.carrier]
    (positive : 0 < G.n) (hG : G.IsInUnitBall)
    (leftOrd : (S.labelled v).IsOrderedSubst S.inputIndex G D)
    (rightOrd : (S'.labelled v).IsOrderedSubst S'.inputIndex G D')
    (graft' : (S'.labelled v).IsSubstAlong S'.inputIndex G D' a')
    (grade : ∀ ℓ, ℤ → Submodule ℚ (Label ℓ))
    (u' : IsSpectatorUnion D' Sp T e)
    (w : ∀ j, Label (Sp.link j)) (o : LinkComponent M → Bool) :
    D.SignedIsotopy grade D' 1 ∧
      operation T (u'.assembleLabels D'.label w) o =
        splitCoordinates (fun c => evaluate G (fun _ => c))
          (fun b => o (u'.splitBoundary.symm (.inl (pkg.out b)))) *
        operation Sp w (o ∘ u'.splitBoundary.symm ∘ Sum.inr) :=
  ⟨motion.ordered_graft grade hG leftOrd rightOrd,
    leeGraft_spectator_factorization_of_package (pkg.transport motion) positive hG graft' u' w o⟩

end GraftSpectatorFactorization

/-! ### Section 3: Closed Split-Film Evaluation & Generated-Lee Isotopy Comparison -/

section ClosedSplitFilmEvaluation

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
  [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
  {Event : Type} {T : LocalTemplates P ℚ Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P ℚ B} {G : SphericalMovieGeometry T B realizes}

local notation "Q[" φ "]" => Pigments.map P (AlgHom.toRingHom φ)
local notation "Read[" φ ", " h "]" => Cx.map (generatedLeeFunctor φ h)
local notation "States[" φ ", " h "]" =>
  FoamCat.leeStates (k := ℚ) (Eq.trans (Pigments.map_teeVal P φ) h)
local notation "From[" φ ", " b "]" =>
  Functor.obj (FoamCat.reindex (noCuts Unit)) (saddleSource (P := Q[φ]) (k := ℚ) true b)
local notation "To[" φ ", " b "]" =>
  Functor.obj (FoamCat.reindex (noCuts Unit)) (saddleTarget (P := Q[φ]) (k := ℚ) true b)

/-- Canonical source single-term chart for a spherical presentation whose incoming diagram is the
closed bent swap diagram (F l.1272–1283, 1294–1306). -/
@[no_expose] def closedSplitFilmSourceChart (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source : FramedLink} (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs))) :
    (Read[φ, hLee]).obj (G.diagram source).diagram.complex ≅
      Cx.single ((States[φ, hLee]).obj From[φ, b]) 0 :=
  ((Read[φ, hLee]).mapIso (eqToIso (congrArg Diagram.complex src))).trans
    (closedSplitSourceChart φ hLee b)

/-- Canonical target single-term chart for a spherical presentation whose shifted target diagram is
the closed bent surgery diagram, incorporating `G.targetNormalization` (F l.1272–1283). -/
@[no_expose] def closedSplitFilmTargetChart (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {target : FramedLink} {q : ℤ} (b : Bool)
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true)))) :
    (Read[φ, hLee]).obj (G.diagram target).diagram.complex ≅
      Cx.single ((States[φ, hLee]).obj To[φ, b]) 0 :=
  ((Read[φ, hLee]).mapIso (G.targetNormalization target q)).symm.trans
    (((Read[φ, hLee]).mapIso (eqToIso (congrArg Diagram.complex dst))).trans
      (closedSplitTargetChart φ hLee b))

/-- **Exact closed split-film evaluation on a grafted rounded split saddle** (F l.1272–1283,
1294–1306, 1351–1354):

Feeds `LeeSplitFilm.generatedLeeChain_closedSplitWord` directly into
`LeeRoundedMovie.generatedLeeCobordism_roundedSplit_graft` via `SplitSaddleCorePackage`.
No separate homotopy of Lee maps is assumed: the exact `closedSplitWord` reading automatically
computes `M.generatedLeeCobordism φ hLee S` on every positive-arity connected graft `D` of `F`
into `S`, in the canonical source/target single-term charts. -/
theorem generatedLeeCobordism_closedSplitWord_graft (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) (hPigment : ((Q[φ]).r false : A) ^ 2 = 2)
    {source target : FramedLink} {S : SphericalCobordism source target}
    (pkg : SplitSaddleCorePackage S) {q : ℤ} (m : G.Presentation source target q)
    (hm : G.represents m S) (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b))
    {F : BallFilling Label source} {D : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source) {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    let x : (States[φ, hLee]).obj From[φ, b] :=
      ⟨splitInputState (Q[φ]) (fun c => evaluate F (fun _ => c)),
        splitInputState_mem (Q[φ]) hPigment _⟩
    let srcChart := closedSplitFilmSourceChart (G := G) φ hLee b src
    let dstChart := closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst
    ∃ y : (States[φ, hLee]).obj To[φ, b],
      Subtype.val y = splitOutputState (Q[φ]) (fun σ => evaluate D (σ ∘ pkg.out.symm)) ∧
      Subtype.val y =
        splitOutputState (Q[φ]) (splitCoordinates (fun c => evaluate F (fun _ => c))) ∧
      M.generatedLeeCobordism φ hLee S (Cx.chainClass₀ (singletonLabel x ≫ srcChart.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ dstChart.inv) := by
  dsimp only
  have hRead :
      Cx.Homotopic
        ((closedSplitFilmSourceChart (G := G) φ hLee b src).inv ≫
          M.generatedLeeChain φ hLee m ≫
          (closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst).hom)
        (Cx.singleMap ((States[φ, hLee]).map (closedSaddle (P := Q[φ]) true b)) 0) :=
    Cx.Homotopic.of_eq (M.generatedLeeChain_closedSplitWord φ hLee m b src dst word)
  obtain ⟨y, hyD, hyEval⟩ :=
    M.generatedLeeCobordism_roundedSplit_graft φ hLee S pkg.charts pkg.out pkg.seam b hPigment
      hm (closedSplitFilmSourceChart (G := G) φ hLee b src)
      (closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst)
      hRead positive hF v graft
  have hyCoords :
      Subtype.val y =
        splitOutputState (Q[φ]) (splitCoordinates (fun c => evaluate F (fun _ => c))) := by
    rw [hyD, ← S.stateAction_roundedSplit_graft (Q[φ]) hPigment pkg.charts pkg.out pkg.seam v b
      positive hF graft, stateAction_closedSplit (Q[φ]) hPigment b]
  exact ⟨y, hyD, hyCoords, hyEval⟩

/-- **Relative-isotopy invariance of the closed split-film generated-Lee evaluation**
(F l.1272–1283, 1294–1306, 1351–1354):

Any relative recut `S'` isotopic to `S`, presented by an arbitrary movie `n` (possibly at a
different quantum degree `q'`), computes the exact same generated-Lee grafted split output state in
the canonical `closedSplitWord` endpoint charts. -/
theorem generatedLeeCobordism_closedSplitWord_graft_of_isotopic (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) (hPigment : ((Q[φ]).r false : A) ^ 2 = 2)
    {source target : FramedLink} {S S' : SphericalCobordism source target}
    (motion : S.Isotopic S') (pkg : SplitSaddleCorePackage S)
    {q : ℤ} (m : G.Presentation source target q) (hm : G.represents m S)
    {q' : ℤ} (n : G.Presentation source target q') (hn : G.represents n S') (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b))
    {F : BallFilling Label source} {D' : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source) {a : Fin D'.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D' a) :
    let x : (States[φ, hLee]).obj From[φ, b] :=
      ⟨splitInputState (Q[φ]) (fun c => evaluate F (fun _ => c)),
        splitInputState_mem (Q[φ]) hPigment _⟩
    let srcChart := closedSplitFilmSourceChart (G := G) φ hLee b src
    let dstChart := closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst
    ∃ y : (States[φ, hLee]).obj To[φ, b],
      Subtype.val y = splitOutputState (Q[φ]) (fun σ => evaluate D' (σ ∘ pkg.out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ srcChart.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ dstChart.inv) := by
  dsimp only
  have hRead :
      Cx.Homotopic
        ((closedSplitFilmSourceChart (G := G) φ hLee b src).inv ≫
          M.generatedLeeChain φ hLee m ≫
          (closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst).hom)
        (Cx.singleMap ((States[φ, hLee]).map (closedSaddle (P := Q[φ]) true b)) 0) :=
    Cx.Homotopic.of_eq (M.generatedLeeChain_closedSplitWord φ hLee m b src dst word)
  exact M.generatedLeeCobordism_roundedSplit_graft_of_isotopic φ hLee motion pkg.charts pkg.out
    pkg.seam b hPigment hm hn (closedSplitFilmSourceChart (G := G) φ hLee b src)
    (closedSplitFilmTargetChart (G := G) φ hLee (q := q) b dst) hRead positive hF v graft

omit [Invertible (2 : R)] in
/-- When `algebraMap ℚ A` is injective, equality of the specialized outgoing `splitOutputState`
recovers exact equality of the geometric Lee evaluations of two grafted fillings on every
outgoing link orientation (F l.1196–1200, 1294–1306). -/
theorem splitOutputState_recovers_evaluate {target : FramedLink}
    (φ : R →ₐ[ℚ] A) (hinj : Injective (algebraMap ℚ A))
    (out : Bool ≃ LinkComponent target)
    {D₁ D₂ : BallFilling Label target}
    (hState : splitOutputState (Q[φ]) (fun σ => evaluate D₁ (σ ∘ out.symm)) =
      splitOutputState (Q[φ]) (fun σ => evaluate D₂ (σ ∘ out.symm))) :
    evaluate D₁ = evaluate D₂ := by
  have hCoords : (fun σ => evaluate D₁ (σ ∘ out.symm)) =
      (fun σ => evaluate D₂ (σ ∘ out.symm)) :=
    splitOutputState_injective (Q[φ]) hinj hState
  funext o
  have h := congrFun hCoords (o ∘ out)
  simpa [Function.comp_def] using h

/-- Generated-Lee isotopy invariance and homological-degree preservation for a rounded split-saddle
cobordism (F l.203–207, 1294–1306). -/
theorem generatedLeeCobordism_isotopy_and_degree (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} {S S' : SphericalCobordism source target}
    (motion : S.Isotopic S')
    {q q' : ℤ} {m : G.Presentation source target q} {n : G.Presentation source target q'}
    (hm : G.represents m S) (hn : G.represents n S') :
    M.generatedLeeCobordism φ hLee S = M.generatedLeeCobordism φ hLee S' ∧
      ∀ {a b : ℤ} {x : (generatedLeeComplex φ hLee (G.diagram source).diagram).H},
        x ∈ (generatedLeeComplex φ hLee (G.diagram source).diagram).Hdeg a b →
        M.generatedLeeCobordism φ hLee S x ∈
          (generatedLeeComplex φ hLee (G.diagram target).diagram).Hdeg a b := by
  refine ⟨?_, fun hx => M.generatedLeeCobordism_mem φ hLee S hx⟩
  rw [M.generatedLeeCobordism_eq_evaluate φ hLee hm,
    M.generatedLeeCobordism_eq_evaluate φ hLee hn]
  exact M.generatedLeeEvaluate_eq_of_isotopic φ hLee motion hm hn

/-- Orientation-basis calibration on a split-saddle core: if a marking agrees with
`M.generatedLeeCobordism φ hLee S` on products of canonical `orientationBasis` labels for
`S.labelled v`, then it agrees on `S.labelled v` and evaluates in physical split coordinates
(F l.1294–1306). -/
theorem generatedLeeBall_calibration_on_splitCore (M : SignedSphericalMovies G)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} {S : SphericalCobordism source target}
    (pkg : SplitSaddleCorePackage S) (v : Label source)
    (states : (⨂[ℚ] i, Label ((S.labelled v).link i)) →ₗ[ℚ]
      (generatedLeeComplex φ hLee (G.diagram source).diagram).H)
    (mark : Label target ≃ₗ[ℚ]
      (generatedLeeComplex φ hLee (G.diagram target).diagram).H)
    (reading : ∀ u : (i : Fin (S.labelled v).n) →
        LinkComponent ((S.labelled v).link i) → Bool,
      mark (operation (S.labelled v) (fun i => orientationBasis ((S.labelled v).link i) (u i))) =
        M.generatedLeeCobordism φ hLee S
          (states (⨂ₜ[ℚ] i, orientationBasis ((S.labelled v).link i) (u i)))) :
    mark (evaluate (S.labelled v)) =
      M.generatedLeeCobordism φ hLee S (states (⨂ₜ[ℚ] i, (S.labelled v).label i)) ∧
    (fun σ => evaluate (S.labelled v) (σ ∘ pkg.out.symm)) =
      splitCoordinates (fun c => v (fun _ => c)) :=
  ⟨M.generatedLeeBall_eq_of_orientations φ hLee (S.labelled v) S states mark reading,
    pkg.evaluate_eq_splitCoordinates v⟩

/-- **Transported-filling Lee-to-polynomial homotopy lift** (F l.1294–1306, 1351–1354):

When a labelled filling `F` is moved along an ambient diffeotopy `Φ`, any two polynomial chain maps
whose Lee specializations match the signed ball evaluator readings of presentations of `F` and
`move F Φ` are already chain homotopic before specialization. -/
theorem homotopic_of_transported_filling_move {R₁ RLee k : Type}
    [CommRing R₁] [CommRing RLee] [CommRing k]
    [Algebra k R₁] [Algebra k RLee] [Invertible (2 : R₁)] [Invertible (2 : RLee)]
    {P₁ : Pigments R₁} {C : Type} [Fintype C] [DecidableEq C]
    {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
    {c : SurfaceData X} {Syn : Syntax.{0, 0} (Filling H X o c)}
    {ι : Type} {Bctx : ι → BallReadingContext Syn}
    {D E : Diagram P₁ k C} {a b : Arc P₁ k C}
    (φ : R₁ →ₐ[k] RLee) (hT : Transcendental k P₁.teeVal) (hLee : φ P₁.teeVal = 1)
    (hScalar : Injective (algebraMap k RLee))
    {s t : ℤ} (left : BraidReduction D (.flat (MatchingModel.obj P₁ a s)))
    (right : BraidReduction E (.flat (MatchingModel.obj P₁ b t)))
    {f g : D.complex ⟶ E.complex}
    (signedEvaluator : SignedBallEvaluator Syn
      ((Cx.map (FoamCat.readSpecialization P₁ φ)).obj D.complex)
      ((Cx.map (FoamCat.readSpecialization P₁ φ)).obj E.complex))
    (atlas : BallMovieAtlas Bctx)
    (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X)
    {m n : Syn.Presentation}
    (hm : Syn.represents m F) (hn : Syn.represents n (ExoticS4.Movie.move F Φ))
    (roundedLeft : Cx.Homotopic
      ((Cx.map (FoamCat.readSpecialization P₁ φ)).map f) (signedEvaluator.read m))
    (roundedRight : Cx.Homotopic
      ((Cx.map (FoamCat.readSpecialization P₁ φ)).map g) (signedEvaluator.read n)) :
    Cx.Homotopic f g :=
  BraidReduction.homotopic_of_signed_fillings φ hT hLee hScalar left right signedEvaluator atlas
    hm hn (ExoticS4.Movie.isotopic_move F Φ) roundedLeft roundedRight

end ClosedSplitFilmEvaluation

/-! ### Section 4: Signed Lee Orientation Non-Cancellation & Lifted Disk Birth Phase -/

section SignedPhaseCalibration

section MM13MM14

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)] {P : Pigments R}

local notation "Spec[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

/-- **Arbitrary-phase rigidity on the downward MM13 Lee chart** (F l.1302–1306; ETW Lemma 4.18):
if scaling the right downward comparison chain by `c : k` produces a map Lee-homotopic to the left
downward comparison chain, then `algebraMap k S c = 1`. This strengthens sign non-cancellation to
all scalar phases in an arbitrary commutative ring `S`. -/
theorem mm13_lee_down_phase_rigid (φ : R →ₐ[k] S) (c : k)
    (hHom : Cx.Homotopic
      (Spec[φ].map (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true false))
      (Spec[φ].map (Cx.smulMap c
        (MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true)))) :
    algebraMap k S c = 1 := by
  rcases hHom with ⟨H⟩
  have hz : H.h = 0 := by
    refine Mat_.hom_ext _ _ fun i j => Classical.byContradiction fun hn => ?_
    exact (show (bif j then (1 : ℤ) else 0) ≠ 0 + (-1) from
      by cases (j : Bool) <;> decide) (H.deg i j hn)
  have heq := H.eq
  rw [hz, Limits.comp_zero, Limits.zero_comp, add_zero, zero_add] at heq
  have hcoeff := congrArg (fun f => φ (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * f.val id id)
    (congrFun (congrFun heq ()) false)
  have hsmul :
      ((Spec[φ].map (Cx.smulMap c
        (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
          Bool.false_ne_true true))).f () false).val id id =
      algebraMap k S c *
        ((Spec[φ].map (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
          Bool.false_ne_true true)).f () false).val id id := by
    let m : Matrix (Bool → Bool) (Bool → Bool) R :=
      ((MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true true).f () false).val
    change φ ((c • m) id id) = algebraMap k S c * φ (m id id)
    rw [Matrix.smul_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
  rw [hsmul, mul_left_comm, MovieMove.MM13.lee_down_entry φ false,
    MovieMove.MM13.lee_down_entry φ true, mul_one] at hcoeff
  exact hcoeff.symm

/-- Unified MM13 signed Lee comparison and non-cancellation summary: in any presented exterior `H`,
both left/right downward and upward readings are Lee-homotopic with normalized entry `1`, while in
characteristic zero reversing the sign on one side cannot be absorbed by a Lee homotopy
(F l.1272–1283, 1302–1306). -/
theorem mm13_lee_sign_noncancellation [CharZero S] (φ : R →ₐ[k] S)
    {C : Type} (H : DiagramContext P k Bool C) :
    (∀ right : Bool,
      φ (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
        ((Spec[φ].map (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
          Bool.false_ne_true right)).f () false).val id id = 1) ∧
    Cx.Homotopic
      (Spec[φ].map (H.map (X := .flat (FoamCat.twoArcs.shiftBy (-1)))
        (Y := .negative (FoamCat.twoArcs.shiftBy 1) false true Bool.false_ne_true)
        (MovieMove.R10.LeftEvents.insertion FoamCat.twoArcs false ≫
          MovieMove.R10.LeftEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true)))
      (Spec[φ].map (H.map (X := .flat (FoamCat.twoArcs.shiftBy (-1)))
        (Y := .negative (FoamCat.twoArcs.shiftBy 1) false true Bool.false_ne_true)
        (MovieMove.R10.RightEvents.insertion FoamCat.twoArcs true ≫
          MovieMove.R10.RightEvents.saddleDown FoamCat.twoArcs Bool.false_ne_true))) ∧
    Cx.Homotopic
      (Spec[φ].map (H.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
        (Y := .flat FoamCat.twoArcs)
        (MovieMove.R10.LeftEvents.saddleUp ≫
          MovieMove.R10.LeftEvents.removal FoamCat.twoArcs false)))
      (Spec[φ].map (H.map (X := .negative FoamCat.twoArcs false true Bool.false_ne_true)
        (Y := .flat FoamCat.twoArcs)
        (MovieMove.R10.RightEvents.saddleUp FoamCat.twoArcs Bool.false_ne_true ≫
          MovieMove.R10.RightEvents.removal FoamCat.twoArcs true))) ∧
    ¬ Cx.Homotopic
      (Spec[φ].map (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
        Bool.false_ne_true false))
      (Spec[φ].map (Cx.smulMap (-1 : k)
        (MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true))) :=
  ⟨MovieMove.MM13.lee_down_entry φ, MovieMove.MM13.lee_down φ H, MovieMove.MM13.lee_up φ H,
    MovieMove.MM13.lee_down_not_homotopic_neg φ⟩

/-- Unified MM14 cut transport in the unfiltered Lee category: at either Reidemeister II alignment,
transporting both birth and death across `endpointComparison` preserves the Lee homotopy class
(F l.1272–1283, 1302–1306). -/
theorem mm14_lee_cut_transport (φ : R →ₐ[k] S) (parallel : Bool) :
    Cx.Homotopic
      (Spec[φ].map ((MovieMove.MM14.down (P := P) (k := k) parallel false).map
          MovieMove.MM14.Event.map) ≫
        Spec[φ].map (MovieMove.MM14.endpointComparison parallel).hom)
      (Spec[φ].map ((MovieMove.MM14.down parallel true).map MovieMove.MM14.Event.map)) ∧
    Cx.Homotopic
      (Spec[φ].map (MovieMove.MM14.endpointComparison (P := P) (k := k) parallel).hom ≫
        Spec[φ].map ((MovieMove.MM14.up parallel true).map MovieMove.MM14.Event.map))
      (Spec[φ].map ((MovieMove.MM14.up parallel false).map MovieMove.MM14.Event.map)) :=
  ⟨MovieMove.MM14.lee_down φ parallel, MovieMove.MM14.lee_up φ parallel⟩

end MM13MM14

section LiftedDiskBirthCalibration

/-- Packaged lifted disk birth placement across a `MarkedExcision` cut `E`, bundling the negative-
bank birth functor `J`, the two lifted cut readings `(hs, ht)`, and the stationary positive bank
`b` (F l.254–266, 578–586, 692–698, 1272–1283). -/
structure LiftedDiskBirthPhasePackage {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [Invertible (2 : R)] {P : Pigments R} {B : Type}
    {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel}
    {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}
    (E : MarkedExcision F C) (W : FoamCat P k B) where
  /-- Source lifted link before the birth. -/
  src : F.Link
  /-- Target lifted link after the birth. -/
  dst : F.Link
  /-- Configuration on the cut seam. -/
  conf : E.bands.Conf
  /-- Negative-bank tangle before the birth. -/
  negBefore : S.PieceTangle .neg (E.profile conf)
  /-- Negative-bank tangle after the birth. -/
  negAfter : S.PieceTangle .neg (E.profile conf)
  /-- Stationary positive-bank tangle. -/
  posBank : S.PieceTangle .pos (E.profile conf)
  /-- Collar reading of the source link. -/
  readSrc : C.Reading src (E.profile conf) negBefore posBank
  /-- Collar reading of the target link. -/
  readDst : C.Reading dst (E.profile conf) negAfter posBank
  /-- Local disk-to-negative-bank dg functor. -/
  bankFunctor : DGCat.DGFunctor (MarkedExcision.birthDisk W) (E.negative.Cat conf)
  /-- Identification of the empty disk object with `negBefore`. -/
  emptyObj : bankFunctor.obj false = E.negObj conf negBefore
  /-- Identification of the circle disk object with `negAfter`. -/
  circleObj : bankFunctor.obj true = E.negObj conf negAfter

namespace LiftedDiskBirthPhasePackage

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {B : Type} {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}
  {E : MarkedExcision F C} {W : FoamCat P k B}
  (pkg : LiftedDiskBirthPhasePackage E W)

/-- The placed disk birth class with scalar phase `phase : k` (F l.578–586, 1272–1283). -/
def placed (phase : k) : (F.C.Hom (F.obj pkg.src) (F.obj pkg.dst)).H :=
  E.placedBirth pkg.readSrc pkg.readDst W pkg.bankFunctor pkg.emptyObj pkg.circleObj phase

/-- The underlying local `birthLetter W` is closed of bidegree `(0, -1)` and its placed class
retains bidegree `(0, -1)` for every phase (F l.1200, 1272–1283). -/
theorem cycle_and_deg (phase : k) :
    ((MarkedExcision.birthDisk W).Hom false true).d (MarkedExcision.birthLetter W) = 0 ∧
    MarkedExcision.birthLetter W ∈ ((MarkedExcision.birthDisk W).Hom false true).deg 0 (-1) ∧
    pkg.placed phase ∈ (F.C.Hom (F.obj pkg.src) (F.obj pkg.dst)).Hdeg 0 (-1) :=
  ⟨MarkedExcision.birthLetter_closed W, MarkedExcision.birthLetter_deg W,
    E.placedBirth_deg pkg.readSrc pkg.readDst W pkg.bankFunctor pkg.emptyObj pkg.circleObj phase⟩

/-- On a product joining band, the negative-bank placement inserts the local birth letter
coefficient tensored with the stationary positive-bank identity (F l.254–266, 578–586). -/
theorem product_band_insertion
    (band : C.BandTangle (E.profile pkg.conf) (E.profile pkg.conf))
    (product : band.IsProduct) :
    let z := E.posObj pkg.conf pkg.posBank
    let e := (E.band_unit pkg.conf band product).symm
    let f := (pkg.bankFunctor.map false true).f (MarkedExcision.birthLetter W)
    ((E.negativePlacement pkg.posBank).map
      (pkg.bankFunctor.obj false) (pkg.bankFunctor.obj true)).f f =
      (E.insert (x := ⟨pkg.conf, pkg.bankFunctor.obj false, z⟩)
        (y := ⟨pkg.conf, pkg.bankFunctor.obj true, z⟩) band).f
        ((E.negative.castCoefficient _ _ e).f ((E.negative.bankCoefficient _ _).f f) ⊗ₜ[k]
          (E.positive.castCoefficient z z e).f
            ((E.positive.bankCoefficient z z).f ((E.positive.Cat pkg.conf).id z))) :=
  E.negativePlacement_onProduct pkg.posBank band product _

/-- A nonzero balanced cap pairing detects phase equality on the lifted disk birth
(F l.692–698, 1272–1283). -/
theorem balance_iff_phase_eq (phaseNeg phasePos : k)
    (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj pkg.dst)).H) (x : (L.obj (F.obj pkg.src)).H)
    (nonzero : (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
      ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed 1) x) ≠ 0) :
    (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
        ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed phaseNeg) x) =
      (DGCat.barPair M L (F.obj pkg.src)).mapH₂
        ((M.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ m (pkg.placed phasePos)) x ↔
      phaseNeg = phasePos :=
  E.placedBirth_balance_iff_phase_eq pkg.readSrc pkg.readDst W pkg.bankFunctor
    pkg.emptyObj pkg.circleObj phaseNeg phasePos M L m x nonzero

/-- In characteristic zero, opposite signs (`+1` versus `-1`) on the lifted disk birth cannot
balance against any nonzero cap pairing (F l.692–698, 1272–1283). -/
theorem neg_not_balanced [CharZero k]
    (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj pkg.dst)).H) (x : (L.obj (F.obj pkg.src)).H)
    (nonzero : (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
      ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed 1) x) ≠ 0) :
    (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
        ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed 1) x) ≠
      (DGCat.barPair M L (F.obj pkg.src)).mapH₂
        ((M.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ m (pkg.placed (-1))) x := by
  intro h
  have heq : (1 : k) = -1 := (pkg.balance_iff_phase_eq 1 (-1) M L m x nonzero).mp h
  have htwo : (2 : k) = 0 := by linear_combination heq
  exact (by norm_num : (2 : k) ≠ 0) htwo

end LiftedDiskBirthPhasePackage

/-- **Joint signed phase-calibration & non-cancellation theorem**: combines arbitrary-phase
rigidity on the local MM13 Lee chart (`mm13_lee_down_phase_rigid`) with balanced-pairing phase
rigidity and sign non-cancellation on a lifted disk birth across a marked excision cut
(F l.692–698, 1272–1283, 1302–1306). -/
theorem splitSaddle_birthPhase_and_mm13_rigidity
    {k R S : Type} [Field k] [CharZero k] [CommRing R] [CommRing S] [CharZero S]
    [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
    {P : Pigments R} {B : Type} (φ : R →ₐ[k] S)
    {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation} {T : ThomModel}
    {Sm : cut.Seam} {F : FaceTheory k o cut T} {C : Sm.ProductCollar}
    {E : MarkedExcision F C} {W : FoamCat P k B}
    (pkg : LiftedDiskBirthPhasePackage E W)
    (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj pkg.dst)).H) (x : (L.obj (F.obj pkg.src)).H)
    (nonzero : (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
      ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed 1) x) ≠ 0) :
    (∀ c : k,
      Cx.Homotopic
        ((Cx.map (FoamCat.readSpecialization P φ)).map
          (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
            Bool.false_ne_true false))
        ((Cx.map (FoamCat.readSpecialization P φ)).map (Cx.smulMap c
          (MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true))) →
      algebraMap k S c = 1) ∧
    (¬ Cx.Homotopic
      ((Cx.map (FoamCat.readSpecialization P φ)).map
        (MovieMove.R10.downComparisonChain (FoamCat.twoArcs (P := P) (k := k))
          Bool.false_ne_true false))
      ((Cx.map (FoamCat.readSpecialization P φ)).map (Cx.smulMap (-1 : k)
        (MovieMove.R10.downComparisonChain FoamCat.twoArcs Bool.false_ne_true true)))) ∧
    (∀ phaseNeg phasePos : k,
      (DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
          ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed phaseNeg) x) =
        (DGCat.barPair M L (F.obj pkg.src)).mapH₂
          ((M.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ m (pkg.placed phasePos)) x ↔
        phaseNeg = phasePos) ∧
    ((DGCat.barPair M L (F.obj pkg.dst)).mapH₂ m
        ((L.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ (pkg.placed 1) x) ≠
      (DGCat.barPair M L (F.obj pkg.src)).mapH₂
        ((M.act (F.obj pkg.src) (F.obj pkg.dst)).mapH₂ m (pkg.placed (-1))) x) :=
  ⟨fun c hc => mm13_lee_down_phase_rigid φ c hc,
    MovieMove.MM13.lee_down_not_homotopic_neg φ,
    fun phaseNeg phasePos => pkg.balance_iff_phase_eq phaseNeg phasePos M L m x nonzero,
    pkg.neg_not_balanced M L m x nonzero⟩

end LiftedDiskBirthCalibration

end SignedPhaseCalibration

end ExoticS4.Movie.SplitSaddleLeeCoreAssembly
