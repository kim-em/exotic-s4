module

public import ExoticS4.Paper.MarkedMeridionalCut
public import ExoticS4.Lib.Annular.GeometricAugmentedHeart
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Assembling the marked annular comparison

The signed self-cut compares with the normalized power category before the
heart or its reconstruction is chosen. The unit and the ordered product
in this comparison refer to the independently placed collars
(X 1752–1765, 3982–3996; F 263–266).
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory DGCat Strict TensorProduct Annular

variable {k : Type} [Field k]

/-- The half number of feet at a compatible signed meridional cut. -/
structure SignedCutIndex (P Q : List Bool) where
  /-- The matching disk has twice this many feet. -/
  pairs : ℕ
  length_eq : P.length + Q.length = 2 * pairs
  winding_eq : coreWinding P = coreWinding Q

/-- The full trace of the marked disk, including the positive bar lengths. -/
abbrev SignedCutIndex.chains {P Q : List Bool} (i : SignedCutIndex P Q) (T : Gl2DiskTheory k) :=
  Trace.complex (Bimodule.diagonal (T.disk i.pairs))

/-- Input operations read from stacking the bent signed cut (X 1752–1760,
F 263–266). They are specified independently of normalization. -/
structure SignedCutOperations (T : Gl2DiskTheory k) where
  /-- The chain read from the identity collar at the given cut. -/
  unit : ∀ {P}, (i : SignedCutIndex P P) → (i.chains T).V
  closed_unit : ∀ {P} (i : SignedCutIndex P P), (i.chains T).d (unit i) = 0
  /-- Ordered stacking before normalizing or applying the gluing functor. -/
  stack : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R),
    GComplex.Hom ((j.chains T).tensor (i.chains T)) (l.chains T)

/-- Index of the one positive core. -/
def positiveCut : SignedCutIndex [true] [true] := ⟨1, rfl, rfl⟩

variable (G : DerivedGluingTheory k)

/-- A ball in the specified marked disk with its actual rounded boundary. -/
abbrev CutBall {n : ℕ} (a : Matching n) :=
  BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)

/-- Insert the signed reading of a physical ball at its own matching. -/
def readCutBall {P Q} (i : SignedCutIndex P Q) (a : Matching i.pairs) (x : CutBall G a) :
    (i.chains G.gl2).H :=
  MarkedMeridionalCut.insertBall G a (Skein.mk x)

/-- An exterior with ordered incoming holes fixed independently of excision.
The outer and inner matchings can belong to three different signed disks. -/
structure PlacedStack {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) where
  /-- Matching for the outer morphism in the ordered composition. -/
  first : Matching j.pairs
  /-- Matching for the inner morphism in the ordered composition. -/
  second : Matching i.pairs
  /-- Matching on the boundary of the sewn output. -/
  out : Matching l.pairs
  /-- The fixed ambient filling carrying the two marked holes. -/
  exterior : CutBall G out
  /-- Hole receiving the outer morphism. -/
  left : Fin exterior.n
  /-- Hole receiving the inner morphism. -/
  right : Fin exterior.n
  distinct : left ≠ right
  leftLink : G.marking.evaluator.round first first = exterior.link left
  rightLink : G.marking.evaluator.round second second = exterior.link right

/-- Evaluate both inner fillings at the named holes of the exterior. -/
def PlacedStack.sew {P Q R i j l} (s : PlacedStack (P := P) (Q := Q) (R := R) G i j l)
    (x : CutBall G s.first) (y : CutBall G s.second) : CutBall G s.out :=
  (s.exterior.updateLabel s.left (s.leftLink ▸ G.lasagna.algebra.ev x)).updateLabel
    s.right (s.rightLink ▸ G.lasagna.algebra.ev y)

/-- The geometric exterior tests and the one-core unit filling. The core
test prevents an empty family of sewing comparisons (F 1294–1302). -/
structure SignedCutPlacement where
  /-- The geometric sewing tests at each triple of signed boundaries. -/
  exteriors : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R), Set (PlacedStack G i j l)
  /-- A specified exterior at the positive core. -/
  coreStack : PlacedStack G positiveCut positiveCut positiveCut
  core_mem : coreStack ∈ exteriors positiveCut positiveCut positiveCut
  /-- The one-core filling used for identity calibration in both readings. -/
  identity : CutBall G coreStack.out

variable {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}

/-- The missing coherent excision on the same powers and the same marked
disk as the cut coefficient. The two compatibility tests involve all chains. -/
structure SignedPowerExcision (op : SignedCutOperations T)
    (cut : GeometricLabelCut B.core B.pure irrep) where
  /-- The signed chain comparison into the normalized power Homs. -/
  read : ∀ {P Q} (i : SignedCutIndex P Q),
    GComplex.Hom (i.chains T) (cut.powers.Hom (cut.power P) (cut.power Q))
  quasiIso : ∀ {P Q} (i : SignedCutIndex P Q), (read i).QuasiIso
  read_unit : ∀ {P} (i : SignedCutIndex P P), (read i).f (op.unit i) = cut.powers.id _
  read_stack : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R)
    (g : (j.chains T).V) (f : (i.chains T).V), (read l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      cut.powers.compL _ _ _ ((read j).f g) ((read i).f f)
  incompatible : ∀ P Q, coreWinding P ≠ coreWinding Q →
    Subsingleton (cut.powers.Hom (cut.power P) (cut.power Q)).H
  spanning : ∀ {P Q} (i : SignedCutIndex P Q) (q : ℤ), (i.chains T).Hdeg 0 q ≤
    ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
      (Trace.insertZeroHom (Bimodule.diagonal (T.disk i.pairs)) (T.web a)).mapH

namespace SignedPowerExcision

variable {op : SignedCutOperations T} {cut : GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

/-- The coherent gluing functor on an ordered pair of power objects. -/
def onPowers (cut : GeometricLabelCut B.core B.pure irrep) (P Q : List Bool) :=
  (B.Ann.castHom (cut.onPower P) (cut.onPower Q)).comp
    ((cut.extend.comp cut.glue).map (cut.power P) (cut.power Q))

private theorem cast_bijective {D : DGCat k} {a b a' b' : D.Obj} (ha : a = a') (hb : b = b') :
    (D.castHom ha hb).QuasiIso := by
  subst ha
  subst hb
  change Function.Bijective (fun x => (GComplex.Hom.id (D.Hom a b)).mapH x)
  simpa only [GComplex.Hom.mapH_id] using
    (show Function.Bijective (fun x : (D.Hom a b).H => x) from ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩)

private theorem onPowers_quasiIso (cut : GeometricLabelCut B.core B.pure irrep) (P Q : List Bool) :
    (onPowers cut P Q).QuasiIso := by
  change Function.Bijective (fun x => (onPowers cut P Q).mapH x)
  simp only [onPowers, DGFunctor.comp, GComplex.Hom.mapH_comp]
  exact (cast_bijective _ _).comp ((cut.gluePower _ Q).comp (cut.extendPower _ Q))

/-- The actual gluing on the completed annular category, after the marked read. -/
def glue {P Q} (i : SignedCutIndex P Q) := (onPowers cut P Q).comp (E.read i)

theorem glue_quasiIso {P Q} (i : SignedCutIndex P Q) : (E.glue i).QuasiIso :=
  show Function.Bijective _ from by
    change Function.Bijective (fun x => ((onPowers cut P Q).comp (E.read i)).mapH x)
    simp only [GComplex.Hom.mapH_comp]
    exact (onPowers_quasiIso cut P Q).comp (E.quasiIso i)

theorem glue_unit {P} (i : SignedCutIndex P P) : (E.glue i).f (op.unit i) = B.Ann.id _ :=
  (congrArg (onPowers cut P P).f (E.read_unit i)).trans
    ((congrArg (B.Ann.castHom (cut.onPower P) (cut.onPower P)).f
      ((cut.extend.comp cut.glue).map_id _)).trans (B.Ann.castHom_id_obj _))

theorem glue_stack {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (g : (j.chains T).V) (f : (i.chains T).V) :
    (E.glue l).f ((op.stack i j l).f (g ⊗ₜ[k] f)) =
      B.Ann.compL _ _ _ ((E.glue j).f g) ((E.glue i).f f) :=
  (congrArg (onPowers cut P R).f (E.read_stack i j l g f)).trans
    ((congrArg (B.Ann.castHom (cut.onPower P) (cut.onPower R)).f
      ((cut.extend.comp cut.glue).map_comp _ _ _ _ _)).trans
      (B.Ann.castHom_comp_f (cut.onPower P) (cut.onPower Q) (cut.onPower R) _ _))

theorem glue_span {P Q} (i : SignedCutIndex P Q) (q : ℤ) :
    (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 q ≤
      ⨆ a : Matching i.pairs, (((T.disk i.pairs).Hom (T.web a) (T.web a)).Hdeg 0 q).map
        (((E.glue i).comp
          (Trace.insertZeroHom (Bimodule.diagonal (T.disk i.pairs)) (T.web a))).mapH) := by
  intro y hy
  let D := B.Ann.Hom (B.core P) (B.core Q)
  obtain ⟨v, dv, hv, rfl⟩ := D.exists_cls_of_mem_Hdeg hy
  obtain ⟨x, hx⟩ := (E.glue_quasiIso i).2 (D.cls v dv)
  have pre := E.spanning i q ((i.chains T).HProj_mem (0, q) x)
  have post := Submodule.mem_map_of_mem (f := (E.glue i).mapH) pre
  rw [Submodule.map_iSup] at post
  have hi : (E.glue i).mapH ((i.chains T).HProj (0, q) x) = D.cls v dv := by
    rw [GComplex.Hom.mapH_HProj, hx, GComplex.HProj_cls]
    exact D.cls_congr _ _ (D.proj_of_mem (0, q) hv)
  rw [← hi]
  apply IsMemLE.le_iff_mem_imp_mem.mp ?_ post
  apply iSup_mono
  intro a
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, GComplex.Hom.mapH_comp _ _ _⟩

/-- Both the disk comparison and the calibration of the independently
specified exteriors use this very signed ball marking (X 1752–1760). -/
structure MarkedExcision (G : DerivedGluingTheory k) (place : SignedCutPlacement G)
    (op : SignedCutOperations G.gl2) (cut : GeometricLabelCut B.core B.pure irrep)
    extends SignedPowerExcision op cut where
  disk_identity : MarkedMeridionalCut.unbend G _ _ (Skein.mk place.identity) =
    (G.gl2.disk 1).cohomologyCategory.id (G.gl2.web place.coreStack.out)
  identity_read : readCutBall G positiveCut place.coreStack.out place.identity =
    (positiveCut.chains G.gl2).cls (op.unit positiveCut) (op.closed_unit positiveCut)
  sew_read : ∀ {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R) (l : SignedCutIndex P R)
    (s : PlacedStack G i j l), s ∈ place.exteriors i j l →
    ∀ x y, readCutBall G l s.out (s.sew G x y) =
      (op.stack i j l).mapH₂ (readCutBall G j s.first x) (readCutBall G i s.second y)

variable {G : DerivedGluingTheory k} {place : SignedCutPlacement G}
  {ops : SignedCutOperations G.gl2} (exc : MarkedExcision G place ops cut)

/-- The actual named identity filling closes to the geometric core identity. -/
theorem close_identity :
    (exc.glue positiveCut).mapH (readCutBall G positiveCut place.coreStack.out place.identity) =
      B.Ann.cohomologyCategory.id (B.core [true]) := by
  rw [exc.identity_read, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (exc.glue_unit positiveCut)

/-- Stacking the readings of the two actual fillings agrees with closing
the independently sewn exterior on cohomology, in the indicated order. -/
theorem close_sewn {P Q R} (i : SignedCutIndex P Q) (j : SignedCutIndex Q R)
    (l : SignedCutIndex P R) (s : PlacedStack G i j l) (hs : s ∈ place.exteriors i j l)
    (x : CutBall G s.first) (y : CutBall G s.second) :
    (exc.glue l).mapH (readCutBall G l s.out (s.sew G x y)) =
      (B.Ann.comp _ _ _).mapH₂ ((exc.glue j).mapH (readCutBall G j s.first x))
        ((exc.glue i).mapH (readCutBall G i s.second y)) := by
  rw [exc.sew_read i j l s hs x y]
  obtain ⟨g, dg, hg⟩ := GComplex.exists_cls (readCutBall G j s.first x)
  obtain ⟨f, df, hf⟩ := GComplex.exists_cls (readCutBall G i s.second y)
  rw [← hg, ← hf]
  simp only [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (exc.glue_stack i j l g f)

/-- The comparison on this particular annular theory. Its gluing is
definitionally the calibrated map in the unit and sewing theorems above. -/
def comparisonOn (A : AnnularTheory k)
    {cut : GeometricLabelCut A.core A.pure irrep}
    (exc : MarkedExcision (B := A.toAnnularCoreGeometry) G place ops cut) :
    AnnularComparison G.gl2 A where
  glue _ _ n h w := exc.glue ⟨n, h, w⟩
  glue_quasiIso _ _ n h w := exc.glue_quasiIso ⟨n, h, w⟩
  incompatible P Q h := by
    let := exc.incompatible P Q h
    exact (onPowers_quasiIso cut P Q).2.subsingleton
  closure_span _ _ n h w q := glue_span exc.toSignedPowerExcision ⟨n, h, w⟩ q

/-- Supply C9 after constructing the common geometry and its independent
reconstruction and radial data on the assembled heart (X 3883–3896).
Only the initial power comparison and the trace spanning assertion enter
the resulting disk-cut fields. -/
theorem exists_annularComparison_of_signedCut (G : DerivedGluingTheory k)
    {place : SignedCutPlacement G} {op : SignedCutOperations G.gl2}
    (exc : MarkedExcision G place op cut) (H : RealizedCutHeart cut)
    (W : HeartReconstruction H.heart)
    (wire : RadialWireComparison W) (D : DefectRealization B.Ann (B.core []))
    (projection : DefectProjection D) (boundary : RadialBoundary D)
    (invariants : D.InvariantsVanish) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  let A : AnnularTheory k :=
    { toAnnularCoreGeometry := B
      heart := H.heart
      heartLabels := H.labels
      reconstruction := W
      radialWire := wire
      realization := D
      projection := projection
      radialBoundary := boundary
      thm_7_1_invariants := invariants }
  exact ⟨G, A, ⟨comparisonOn A exc⟩⟩

end SignedPowerExcision

/-- Underlying vector space of the binary-form projector of highest weight
`n`. Forgetting the constant action also forgets the determinant twist
(X 3962–3976, 4294–4302). -/
abbrev ordinaryLabelSpace (k : Type) [Field k] (a : ℕ × ℤ) : ModuleCat k :=
  ModuleCat.of k (MvPolynomial.homogeneousSubmodule (Fin 2) k a.1)

theorem ordinaryLabel_nonzero (a : ℕ × ℤ) : ¬CategoryTheory.Limits.IsZero
    (ordinaryLabelSpace k a) := by
  have : Nontrivial (ordinaryLabelSpace k a) :=
    Module.nontrivial_of_finrank_eq_succ (TauCeti.finrank_homogeneousSubmodule_fin_two k a.1)
  exact fun h => not_subsingleton _ (ModuleCat.subsingleton_of_isZero h)

/-- The ordinary projector images have nonzero finite fibers in every determinant
translate by the binary-form dimension formula (X 3962–3976, 4295–4297). -/
def PlacedHeartData.ordinaryHeart {B : AnnularCoreGeometry k}
    {cut : GeometricLabelCut B.core B.pure (ordinaryLabelSpace k)}
    (p : Annular.PlacedHeartData cut) :
    RealizedCutHeart cut :=
  p.realize B.cores_generate ordinaryLabel_nonzero (fun a =>
    (inferInstance : Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin 2) k a.1)))

/-- The geometric inputs left by the marked constructor. In particular
the heart, its representation and the meridional comparison are built
from the tests in these data (X 1752–1765, 3883–3896, 4294–4302). -/
structure AnnularComparisonGeometry.{u, v} (k : Type) [Field k] where
  /-- The marked disk and lasagna theory supplying the ball evaluations. -/
  disk : DerivedGluingTheory k
  /-- The annular core geometry, including its surface and seam data. -/
  base : AnnularCoreGeometry k
  /-- The signed power and label model with its binary-form coefficient. -/
  cut : GeometricLabelCut base.core base.pure (ordinaryLabelSpace k)
  /-- The independently specified identity and two-hole exteriors. -/
  placement : SignedCutPlacement disk
  /-- Ordered collar operations on the full signed disk traces. -/
  operations : SignedCutOperations disk.gl2
  /-- Excision of this disk with its unit and physical sewing calibrations. -/
  excision : SignedPowerExcision.MarkedExcision disk placement operations cut
  /-- Placement and local tests used to construct the represented symmetric heart. -/
  heartPlacement : PlacedHeartData.{u, v} cut
  /-- Tensor automorphisms of the constructed heart acting on its moving core. -/
  reconstruction :
    HeartReconstruction (PlacedHeartData.ordinaryHeart (B := base) heartPlacement).heart
  /-- The radial readings of that reconstructed wire. -/
  wire : RadialWireComparison reconstruction
  /-- The realization defect at the annular vacuum. -/
  defect : DefectRealization base.Ann (base.core [])
  /-- Projection formula for this same defect. -/
  projection : DefectProjection defect
  /-- The radial connecting line in its cofiber. -/
  boundary : RadialBoundary defect
  invariants : defect.InvariantsVanish

theorem AnnularComparisonGeometry.exists_comparison (p : AnnularComparisonGeometry k) :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) :=
  SignedPowerExcision.exists_annularComparison_of_signedCut p.disk p.excision
    (PlacedHeartData.ordinaryHeart (B := p.base) p.heartPlacement) p.reconstruction p.wire p.defect
    p.projection p.boundary p.invariants

end ExoticS4
