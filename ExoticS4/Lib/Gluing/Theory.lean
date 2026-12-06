/-
The derived gluing theory of paper F ("Gluing, sweep operators and skein width in dimension
four"), Theorem F:1.1, as an interface in the language of dg categories and bar constructions.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Interfaces.Gl2Disk
public import ExoticS4.Lib.Lasagna.Module
public import ExoticS4.Lib.Lasagna.Reindex
public import ExoticS4.Lib.Lasagna.SignedInputs

/-!
# Derived gluing (paper F)

Theorem F:1.1 (F l.237-287) assigns to an oriented collared three-manifold `M` with endpoint
configuration `p` a stable category `C(M; p)`, to a four-dimensional piece a module (cap) over
its boundary category, and to a pasting a derived tensor product (formula (1.2)); it gives a
linear map from ordinary lasagna fillings to the cohomology of the result.

`DerivedGluingTheory k` records the local inputs used for the headline. The evaluation
`ClosedEvaluation` is required only for the chosen knot-bar manifold and cut, as a field of
`VacuumSewing`; that structure also lists the comparisons used in X. No evaluation of every
manifold or comparison between arbitrary decompositions is required (F l.284-286).
Its construction is node `C3` of `PLAN.md`.

**Interface warning.** The source statement is about homotopy-coherent actions of an operad of
three-balls on stable categories (F Sections 2.3-2.4, l.1307-1546; "we assume a coherent system
of operations on three-balls", F l.288-290, and Theorem F:1.1 is "conditional on the disk data
constructed next", F l.997). Nodes F.4-F.7 and F.10 have no faithful statement in the present
library; `CoherentDiskAlgebra` records only their dg shadow. Faces with boundary, band
bicategories `A(S)` and excision (F:1.1(2),(3)) are represented by `Excision` below, not in
general form.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff
open TensorProduct Metric

variable {k : Type}

/-- A cut of a closed four-manifold along a closed separating smooth hypersurface, presented
as the zero level of a function with regular value `0`. The pieces are `{f ≤ 0}` and
`{f ≥ 0}`. -/
structure Cut (X : ClosedSmooth4) where
  /-- The defining function. -/
  f : X → ℝ
  smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  regular : ∀ x, f x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x ≠ 0

/-- A lasagna filling of `X` lies on the positive side of a cut: its surface and its input
balls are contained in `{f > 0}`. Such a filling is transverse to the cutting face, with empty
cut tangle, and its part in `{f ≤ 0}` is the empty filling. -/
def Filling.IsPositive {H : FramedLink → Type} {X : ClosedSmooth4} {o : X.Orientation}
    {c : SurfaceData X} (cut : Cut X) (F : Filling H X o c) : Prop :=
  (∀ x ∈ F.surface.carrier, 0 < cut.f x) ∧
    ∀ i, ∀ y ∈ closedBall (0 : E4) 1, 0 < cut.f (F.chart i y)

/-- Parallel torus pairs in a cap on the positive side of a cut lie on the positive side. -/
theorem Filling.torusPairs_isPositive (H : FramedLink → Type) {X : ClosedSmooth4}
    (o : X.Orientation) (cut : Cut X) (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p))
    (j : ℕ) :
    (Filling.torusPairs H o (SurfaceData.empty X) cap.injective cap.isLocalDiffeomorph
      j).IsPositive cut := by
  refine ⟨?_, fun i => i.elim0⟩
  rintro x ⟨p, -, rfl⟩
  exact h p

/-- **Nodes F.7, F.8(1)**: the lifted one-colour tangle category `C(M)` of a closed cutting face
(F l.231-236, 313-376), with its objects coming from actual links.

* `generate`: Theorem F:1.1(1), "Actual tangles generate `C(M; p)`" (F l.243). -/
structure FaceTheory (k : Type) [Field k] where
  /-- The category `C(M)`. -/
  C : DGCat k
  /-- Framed oriented links in `M` with a lift (F l.218-230). -/
  Link : Type
  /-- The object of a link. -/
  obj : Link → C.Obj
  /-- The empty link with the trivial lift. -/
  vac : Link
  generate : C.Generates (Set.range obj)

/-- The vacuum object. -/
abbrev FaceTheory.vacObj [Field k] (F : FaceTheory k) : F.C.Obj := F.obj F.vac

/-- **Nodes F.9 (Theorem F:1.1(4), first paragraph; F l.267-280)**: the evaluation of a closed
oriented four-manifold cut in two pieces.

* `capNeg`, `capPos`: the caps of the two pieces, a left and a right module over the face
  category ("reflection identifies their actions there as a right and a left action",
  X l.246-248).
* `V = capPos ⊗^L_{C(M)} capNeg`: the pasting formula (1.2) for a closed face (X l.249-262).
* `evalFilling`: "There is a linear map from ordinary fillings ... to its cohomology"
  (F l.275-277), as a function on the lasagna fillings of `X` which respects the three relations
  of the skein module (`evalFilling_isotopic`, `evalFilling_subst`, `evalFilling_add`,
  `evalFilling_smul`). The linear map `ClosedEvaluation.fromLasagna` out of the skein quotient
  is constructed from it by `Skein.lift`.
* `pos`, `evalFilling_pos`: "A transverse filling maps to the length-zero pairing at its actual
  cut tangle" (F l.277), for the fillings lying in `{f > 0}`: the cut tangle is empty, the part
  in `{f ≤ 0}` is the empty filling, and `pos F` is the class of `F` in the cap of `{f ≥ 0}`.
  The torus classes `ClosedEvaluation.torusPos` are the values of `pos` on the fillings
  `Filling.torusPairs`. Transverse fillings with non-empty cut tangle are not recorded. -/
structure ClosedEvaluation (k : Type) [Field k] (L : LasagnaTheory k) (X : ClosedSmooth4)
    (o : X.Orientation) (cut : Cut X) where
  /-- The theory of the cutting face. -/
  face : FaceTheory k
  /-- The cap of `{f ≤ 0}`. -/
  capNeg : face.C.LeftModule
  /-- The cap of `{f ≥ 0}`. -/
  capPos : face.C.RightModule
  /-- The empty filling of `{f ≤ 0}`. -/
  emptyNeg : (capNeg.obj face.vacObj).V
  emptyNeg_closed : (capNeg.obj face.vacObj).d emptyNeg = 0
  emptyNeg_deg : emptyNeg ∈ (capNeg.obj face.vacObj).deg 0 0
  /-- The element of the cap of `{f ≥ 0}` defined by a filling lying in `{f > 0}`. -/
  pos : ∀ F : Filling L.algebra.H X o (SurfaceData.empty X), F.IsPositive cut →
    (capPos.obj face.vacObj).V
  pos_closed : ∀ F hF, (capPos.obj face.vacObj).d (pos F hF) = 0
  /-- The paired tori (including the empty filling) have Euler characteristic zero and
  no labels or dots (X l.269–272). General positive fillings retain their own grading
  (F l.199–210, 4154–4177). -/
  pos_torusPairs_deg : ∀ (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ),
    pos _ (Filling.torusPairs_isPositive L.algebra.H o cut cap h j) ∈
      (capPos.obj face.vacObj).deg 0 0
  /-- The evaluation of a lasagna filling of `X`. -/
  evalFilling : Filling L.algebra.H X o (SurfaceData.empty X) →
    (DGCat.barTensor capPos capNeg).H
  evalFilling_isotopic : ∀ F F', F.Isotopic F' → evalFilling F = evalFilling F'
  evalFilling_subst : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (G : BallFilling L.algebra.H (F.link i))
    (F' : Filling L.algebra.H X o (SurfaceData.empty X)), G.IsInUnitBall → F.IsSubst i G F' →
    L.algebra.ev G = F.label i → evalFilling F = evalFilling F'
  evalFilling_add : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (v w : L.algebra.H (F.link i)),
    evalFilling (F.updateLabel i (v + w)) =
      evalFilling (F.updateLabel i v) + evalFilling (F.updateLabel i w)
  evalFilling_smul : ∀ (F : Filling L.algebra.H X o (SurfaceData.empty X)) (i : Fin F.n)
    (a : k) (v : L.algebra.H (F.link i)),
    evalFilling (F.updateLabel i (a • v)) = a • evalFilling (F.updateLabel i v)
  evalFilling_pos : ∀ F hF,
    evalFilling F =
      (DGCat.barPair capPos capNeg face.vacObj).mapH₂
        ((capPos.obj face.vacObj).cls (pos F hF) (pos_closed F hF))
        ((capNeg.obj face.vacObj).cls emptyNeg emptyNeg_closed)

namespace ClosedEvaluation

variable [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  (E : ClosedEvaluation k L X o cut)

/-- **The map from the ordinary lasagna module** (F l.275-277), constructed from the evaluation
of fillings: it is the linear map out of the skein quotient induced by `evalFilling`. -/
noncomputable def fromLasagna : L.S X o →ₗ[k] (DGCat.barTensor E.capPos E.capNeg).H :=
  Skein.lift E.evalFilling E.evalFilling_isotopic E.evalFilling_subst E.evalFilling_add
    E.evalFilling_smul

/-- On the class of a filling the map is the evaluation of the filling. -/
@[simp] theorem fromLasagna_cls (F : Filling L.algebra.H X o (SurfaceData.empty X)) :
    E.fromLasagna (L.cls F) = E.evalFilling F :=
  Skein.lift_mk _ _ _ _ _ F

/-- The filling of `{f ≥ 0}` by `j` parallel torus pairs in a cap on that side: the value of
`pos` on the filling `Filling.torusPairs`. -/
noncomputable def torusPos (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (E.capPos.obj E.face.vacObj).V :=
  E.pos _ (Filling.torusPairs_isPositive L.algebra.H o cut cap h j)

theorem torusPos_closed (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (E.capPos.obj E.face.vacObj).d (E.torusPos cap h j) = 0 :=
  E.pos_closed _ _

theorem torusPos_deg (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    E.torusPos cap h j ∈ (E.capPos.obj E.face.vacObj).deg 0 0 :=
  E.pos_torusPairs_deg cap h j

/-- "A transverse filling maps to the length-zero pairing at its actual cut tangle" (F l.277),
for parallel torus pairs inside a cap on the positive side, where the cut tangle is empty. -/
theorem fromLasagna_torus (cap : TorusCap X) (h : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    E.fromLasagna (L.torusPairs X o cap j) =
      DGCat.barClass E.capPos E.capNeg E.face.vacObj (E.torusPos cap h j) E.emptyNeg
        (E.torusPos_closed cap h j) E.emptyNeg_closed E.emptyNeg_deg :=
  ((E.fromLasagna_cls _).trans (E.evalFilling_pos _ _)).trans
    (DGCat.barPair_mapH₂_eq_barClass _ _ _ _ _ E.emptyNeg_deg)

end ClosedEvaluation

/-- The complex `V(X)` of a two-piece decomposition (X l.260-262). -/
noncomputable abbrev ClosedEvaluation.V [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4}
    {o : X.Orientation} {cut : Cut X} (E : ClosedEvaluation k L X o cut) : GComplex k :=
  DGCat.barTensor E.capPos E.capNeg

/-- **Nodes F.4-F.6** (F Sections 2.3-2.4, l.1045-1180, 1307-1546): the coherent planar and
spatial disk algebra. Only a dg shadow is recorded: the disk turn (F l.1455-1546) as a dg
functor that is a quasi-equivalence on morphisms. The homotopy-coherent action of framed little
disks and of three-balls with exterior tangles has no statement in the present library. -/
structure CoherentDiskAlgebra (k : Type) [Field k] (T : FunctorialGl2Theory k) where
  /-- The disk turn by one pair of endpoints. -/
  turn : ∀ m : ℕ, DGCat.DGFunctor (T.disk m) (T.disk m)
  turn_ff : ∀ m, (turn m).IsQuasiFullyFaithful

/-- **Node F.8(3)** (Theorem F:1.1(3), F l.249-262), in the form used by paper X: excision for
a closed face `M = M₁ ∪_S M₂` along a closed surface whose band category is restricted to its
vacuum-generated part with endomorphism algebra `band` (X l.2719-2762, Proposition 5.1: "the
vacuum algebra on `Y` is the derived graph tensor of seam vacuum algebras over slot algebras").

`vacEnd` is the endomorphism algebra of the vacuum of `M`; the statement is that it is the
derived tensor product of the two vacuum modules over the band algebra. -/
structure Excision (k : Type) [Field k] (F : FaceTheory k) where
  /-- The band algebra of the cutting surface, as a dg category with one object. -/
  band : DGCat k
  /-- The base object. -/
  pt : band.Obj
  /-- The vacuum module of `M₁`. -/
  left : band.RightModule
  /-- The vacuum module of `M₂`. -/
  right : band.LeftModule
  glue : GComplex.QuasiIsomorphic (DGCat.barTensor left right) (F.C.Hom F.vacObj F.vacObj)

/-- The crossingless one-arc generator (F l.1201–1212). -/
def Matching.oneArc : Matching 1 where
  σ := Equiv.swap 0 1
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The empty matching, source of closed-link states (F l.1294–1300). -/
def Matching.emptyDisk : Matching 0 where
  σ := Equiv.refl _
  invol _ := rfl
  noFix i := i.elim0
  noncrossing i := i.elim0

/-- Forget the input labels but retain the charts and the framed surface (F l.1294–1300). -/
def BallFilling.geometry {H : FramedLink → Type} {ℓ : FramedLink} (B : BallFilling H ℓ) :
    BallFilling (fun _ => Unit) ℓ := { B with label := fun _ => () }

/-- Cohomology of the disk Hom from the empty diagram (F l.1296–1299). -/
abbrev FunctorialGl2Theory.closedStates [Field k] (T : FunctorialGl2Theory k)
    (x : (T.disk 0).Obj) := (T.disk 0).Hom (T.web Matching.emptyDisk) x

open scoped TensorProduct in
/-- Closed disk movies on a fixed theory (F l.1272–1302). The juxtaposition of input
states depends only on their ordered links. The exterior ball supplies an actual
cohomology class of disk morphisms from this juxtaposition to the output movie. -/
structure ClosedDiskMovies [Field k] (T : FunctorialGl2Theory k) where
  movie : FramedLink → (T.disk 0).Obj
  inputs : ∀ {n : ℕ}, (Fin n → FramedLink) → (T.disk 0).Obj
  states : ∀ {n : ℕ} (links : Fin n → FramedLink),
    (⨂[k] i, (T.closedStates (movie (links i))).H) →ₗ[k] (T.closedStates (inputs links)).H
  exterior : ∀ {ℓ} (B : BallFilling (fun _ => Unit) ℓ),
    ((T.disk 0).Hom (inputs B.link) (movie ℓ)).H

open scoped TensorProduct in
/-- Insert the labels, then apply the exterior disk arrow (F l.1294–1302). -/
noncomputable def ClosedDiskMovies.op [Field k] {T : FunctorialGl2Theory k}
    (D : ClosedDiskMovies T) {ℓ} (B : BallFilling (fun _ => Unit) ℓ) :
    (⨂[k] i, (T.closedStates (D.movie (B.link i))).H) →ₗ[k] (T.closedStates (D.movie ℓ)).H :=
  ((T.disk 0).comp _ _ _).mapH₂ (D.exterior B) ∘ₗ D.states B.link

open scoped TensorProduct in
/-- The signed ball operation on the fixed disk theory (F l.1205–1212, 1272–1302).
The operations take unlabelled geometric balls. A change of order on homogeneous inputs
acts by the Koszul sign of their actual disk degrees. -/
structure DiskBallEvaluator [Field k] {T : FunctorialGl2Theory k}
    (U : CoherentDiskAlgebra k T) extends ClosedDiskMovies T where
  /-- Rounded boundary of a pair of matching generators. -/
  round : ∀ {m}, Matching m → Matching m → FramedLink
  /-- The standard one-arc closure is the equatorial blue unknot in the chosen chart. -/
  unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
    {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0}
  /-- The ordered normal coordinates mark its product framing. -/
  unknot_frame : ∀ᶠ x in nhdsSet (round Matching.oneArc Matching.oneArc).cone,
    (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2)
  /-- The two bends identify the disk Hom with the state space of its rounded link. -/
  bend : ∀ {m} (a b : Matching m),
    ((T.disk m).Hom (T.web a) (T.web b)).H ≃ₗ[k] (T.closedStates (movie (round a b))).H
  /-- Quantum shift for rounding the framed Hom; homological degrees are unchanged. -/
  roundShift : ∀ {m}, Matching m → Matching m → ℤ
  bend_grade : ∀ {m} (a b : Matching m) h q,
    (((T.disk m).Hom (T.web a) (T.web b)).Hdeg h q).map (bend a b).toLinearMap =
      (T.closedStates (movie (round a b))).Hdeg h (q + roundShift a b)
  /-- Bending after the disk turn uses the same rounded boundary chart. -/
  turnedBend : ∀ {m} (a b : Matching m),
    ((T.disk m).Hom ((U.turn m).obj (T.web a)) ((U.turn m).obj (T.web b))).H ≃ₗ[k]
      (T.closedStates (movie (round a b))).H
  turn_eq : ∀ {m} (a b : Matching m) x,
    turnedBend a b (((U.turn m).map (T.web a) (T.web b)).mapH x) = bend a b x
  /-- Unit and dot degrees in the bent one-arc Hom, before the framing shift. -/
  oneArcParts : let C := (T.disk 1).Hom (T.web Matching.oneArc) (T.web Matching.oneArc)
    (C.Hdeg 0 0 × C.Hdeg 0 2) ≃ₗ[k] C.H
  oneArcParts_apply : ∀ x, oneArcParts x = x.1.val + x.2.val
  reindex_op : ∀ {ℓ} (B : BallFilling (fun _ => Unit) ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ) (v : ∀ i, (T.closedStates (movie (B.link i))).H),
    (∀ i, v i ∈ (T.closedStates (movie (B.link i))).Hdeg (h i) (q i)) →
    toClosedDiskMovies.op (B.reindex e) (⨂ₜ[k] j, v (e j)) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) • toClosedDiskMovies.op B (⨂ₜ[k] i, v i)

open scoped TensorProduct in
/-- The marking of ordinary lasagna by the signed disk evaluator (F l.1294–1302).
Every labelled ball, including a nullary ball, satisfies the same evaluation equation. -/
structure SignedBallMarking [Field k] {T : FunctorialGl2Theory k} (U : CoherentDiskAlgebra k T)
    (L : LasagnaTheory k) where
  /-- The chosen signed evaluator on these disks. -/
  evaluator : DiskBallEvaluator U
  /-- Identification with closed-link states in this very evaluator. -/
  label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] (T.closedStates (evaluator.movie ℓ)).H
  ball_eq : ∀ {ℓ} (B : BallFilling L.algebra.H ℓ),
    label ℓ (L.algebra.ev B) =
      evaluator.toClosedDiskMovies.op B.geometry (⨂ₜ[k] i, label (B.link i) (B.label i))

/-- **The local inputs to the derived gluing calculation** (paper F, Theorem F:1.1).

The primary disk theory remains undeformed (`T = 0`). The auxiliary weighted colour used
by sweeps remains in `SweepTheory` (F Sections 3-4); this restriction removes no sweep input.
The chosen `ClosedEvaluation` is supplied by `VacuumSewing` for `KnotBarSphere.cutY`, along
with precisely the comparisons used in X. F l.284-286 explicitly separates the
fixed-decomposition filling map from comparisons between decompositions. -/
structure DerivedGluingTheory (k : Type) [Field k] where
  /-- The local undeformed gl₂ theory. -/
  gl2 : FunctorialGl2Theory k
  /-- The coherent disk algebra (dg shadow). -/
  disks : CoherentDiskAlgebra k gl2
  /-- The ordinary lasagna module. -/
  lasagna : LasagnaTheory k
  /-- The signed ordinary ball marking for these disks (F l.1294–1302). -/
  marking : SignedBallMarking disks lasagna

/-- **Construct node C3** (paper F, Sections 1-2): the local inputs to the chosen gluing
calculation exist over a field of characteristic zero ("Over a field of characteristic zero
the following assignments exist", F l.238-239). -/
theorem exists_derivedGluingTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (DerivedGluingTheory k) := by
  sorry

/-- The class in `H V(X)` of `j` parallel torus pairs in a cap (X l.8158-8160: "Write `c_j`
for the class in `H^{0,0} V(X_i)` of the `j` parallel pairs on polygon 0, with `c_0` the empty
filling"). -/
noncomputable def ClosedEvaluation.torusClass [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (E : ClosedEvaluation k L X o cut) (cap : TorusCap X) (j : ℕ) : E.V.H :=
  E.fromLasagna (L.torusPairs X o cap j)

/-- **Node G.3a** (Theorem 1.1(1), X l.273-280): "a rational linear relation in the ordinary
module would give the same relation in the derived evaluation". If the classes of the torus
pairs are independent in `H V(X)`, they are independent in the lasagna module. -/
theorem ClosedEvaluation.torusPairs_linearIndependent [Field k] {L : LasagnaTheory k}
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (E : ClosedEvaluation k L X o cut) (cap : TorusCap X)
    (h : LinearIndependent k (E.torusClass cap)) :
    LinearIndependent k (L.torusPairs X o cap) :=
  LinearIndependent.of_comp E.fromLasagna h

end ExoticS4
