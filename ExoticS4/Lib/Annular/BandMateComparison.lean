module

public import ExoticS4.Lib.Annular.RadialGradedMate
public import ExoticS4.Lib.Gl2.Tangle.Movie.SingleHom
public import ExoticS4.Lib.Homological.Subcomplex
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Comparing two normalized bends of a common disk placement

After transporting the straight product ends to one presentation, the two closing
functors may still differ. F 817–825 needs the comparison on the entire Hom
kernel, with the sign of the marked cylinder. The counit of the first closure
determines that comparison. This calculation is in the strict dg model.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A formal summand presented by a closed degree-zero projector. On finite
foam complexes this supplies the strict retracts in F 1191–1195. -/
structure ClosedProjector (C : DGCat k) where
  /-- The ambient object containing the summand. -/
  obj : C.Obj
  /-- The endomorphism projecting onto the summand. -/
  p : (C.Hom obj obj).V
  degree : p ∈ (C.Hom obj obj).deg 0 0
  closed : (C.Hom obj obj).d p = 0
  idem : C.compL obj obj obj p p = p

namespace ClosedProjector

/-- Apply a disk placement to the actual projector (F 1193–1195). -/
def map (F : DGFunctor C D) (X : ClosedProjector C) : ClosedProjector D where
  obj := F.obj X.obj
  p := (F.map X.obj X.obj).f X.p
  degree := (F.map _ _).deg_le 0 0 X.degree
  closed := (F.map _ _).map_closed X.closed
  idem := (F.map_comp _ _ _ X.p X.p).symm.trans (congrArg (F.map _ _).f X.idem)

variable (X Y : ClosedProjector C)

/-- The operator on the full Hom complex that sandwiches a chain between
the source and target projectors (F 1191–1195). -/
def sandwich : GComplex.Hom (C.Hom X.obj Y.obj) (C.Hom X.obj Y.obj) where
  f := C.compL _ _ _ Y.p ∘ₗ (C.compL _ _ _).flip X.p
  comm := LinearMap.ext fun v => by
    change C.compL _ _ _ Y.p (C.compL _ _ _ ((C.Hom X.obj Y.obj).d v) X.p) =
      (C.Hom X.obj Y.obj).d (C.compL _ _ _ Y.p (C.compL _ _ _ v X.p))
    simp [C.d_compL, X.closed, Y.closed, (C.Hom Y.obj Y.obj).sgn_deg 0 0 Y.p Y.degree]
  deg_le h q v hv := C.compL_mem _ _ _ Y.degree
    (C.compL_mem _ _ _ hv X.degree (add_zero h) (add_zero q)) (zero_add h) (zero_add q)

/-- A second compression preserves the same foam chain (F 1193–1195). -/
theorem sandwich_twice (v : (C.Hom X.obj Y.obj).V) :
    (X.sandwich Y).f ((X.sandwich Y).f v) = (X.sandwich Y).f v := by
  change C.compL _ _ _ Y.p (C.compL _ _ _ (C.compL _ _ _ Y.p (C.compL _ _ _ v X.p)) X.p) = _
  rw [C.compL_assoc, C.compL_assoc _ _ _ _ X.p X.p v, X.idem, ← C.compL_assoc, Y.idem]
  rfl

/-- The morphism complex between the formal summands consists of all
projected chains, with the induced differential and both gradings (F 1193–1195). -/
def hom : (C.Hom X.obj Y.obj).Subcomplex where
  carrier := (X.sandwich Y).f.range
  d_mem := fun _ ⟨v, hv⟩ => hv ▸ ⟨_, (X.sandwich Y).comm_apply v⟩
  sgn_mem := fun _ ⟨v, hv⟩ => hv ▸ ⟨_, (X.sandwich Y).sgn_apply v⟩
  proj_mem := fun p _ ⟨v, hv⟩ => hv ▸ ⟨_, LinearMap.congr_fun ((X.sandwich Y).proj_natural p) v⟩

/-- Restrict a chain map that intertwines the two sandwich operators to the
actual images of the independently specified projectors (F 1191–1195). -/
def mapHom {U V : ClosedProjector D} (f : GComplex.Hom (C.Hom X.obj Y.obj) (D.Hom U.obj V.obj))
    (square : ∀ v, f.f ((X.sandwich Y).f v) = (U.sandwich V).f (f.f v)) :
    GComplex.Hom (X.hom Y).complex (U.hom V).complex where
  f := f.f.restrict fun _ ⟨v, hv⟩ => hv ▸ ⟨f.f v, (square v).symm⟩
  comm := LinearMap.ext fun v => Subtype.ext (f.comm_apply v.val)
  deg_le h q _ hv := f.deg_le h q hv

end ClosedProjector
end ExoticS4.DGCat

namespace ExoticS4.Strict.NormalizedAdjunction

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k} {F : DGFunctor C D}
  {G₀ G₁ G₂ : DGFunctor D C} (A : NormalizedAdjunction F G₀)
  (B : NormalizedAdjunction F G₁) (E : NormalizedAdjunction F G₂)

/-- Change direction by opening with the first marked saddle and closing with
the second marked unit (F 812–825, 1532–1545). -/
def changeBand : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
    ((Bimodule.diagonal C).restrictTarget G₁) :=
  B.mateKernel.comp A.unmateKernel

/-- On a single Hom chain this is the prescribed composite of the two bends
(F 817–825). -/
theorem changeBand_apply (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.changeBand B).app x y).f v = (B.mate x y).f ((A.unmate x y).f v) := by
  change ((B.mateKernel.app x y).comp (A.unmateKernel.app x y)).f v = _
  rw [mateKernel_app, unmateKernel_app]
  rfl

/-- In two successive cuts the two maps of the middle presentation cancel on every
chain before passing to the coend (F 827–839). -/
theorem changeBand_trans (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((B.changeBand E).app x y).f (((A.changeBand B).app x y).f v) =
      ((A.changeBand E).app x y).f v :=
  by rw [changeBand_apply, changeBand_apply, changeBand_apply, B.unmate_mate]

/-- On the disk coefficient, the comparison and its inverse preserve the
two gradings and commute with the Hom differential (F 354–355, 817–826). -/
def changeBandIso (x : C.Obj) (y : D.Obj) :
    GComplex.ChainIso (C.Hom x (G₀.obj y)) (C.Hom x (G₁.obj y)) where
  hom := (A.changeBand B).app x y
  inv := (B.changeBand A).app x y
  left_inv v := (A.changeBand_trans B A x y v).trans
    ((A.changeBand_apply A x y v).trans (A.mate_unmate x y v))
  right_inv v := (B.changeBand_trans A B x y v).trans
    ((B.changeBand_apply B x y v).trans (B.mate_unmate x y v))

/-- The mixed cylinder at a representer is the second mate of the **first**
counit. Its sign is retained (F 819–825, 1539–1544). -/
theorem changeBand_id (y : D.Obj) :
    ((A.changeBand B).app (G₀.obj y) y).f (C.id (G₀.obj y)) =
      (B.mate (G₀.obj y) y).f (A.counit y) :=
  by rw [changeBand_apply, unmate_apply, F.map_id, D.compL_id]

variable (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
    ((Bimodule.diagonal C).restrictTarget G₁))

/-- A separately supplied enriched cylinder agrees on all free inputs exactly
when it carries the identity of each representing object to the signed mate
of the old counit (F 819–826, 1539–1545). -/
theorem agrees_iff_counit :
    (∀ x y v, (P.app x y).f v = ((A.changeBand B).app x y).f v) ↔
      ∀ y, (P.app (G₀.obj y) y).f (C.id (G₀.obj y)) =
        (B.mate (G₀.obj y) y).f (A.counit y) :=
  ⟨fun h y => (h _ _ _).trans (A.changeBand_id B y), fun h x y v =>
    have fromId (Q : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget G₀)
        ((Bimodule.diagonal C).restrictTarget G₁)) : (Q.app x y).f v =
        C.compL x (G₀.obj y) (G₁.obj y) ((Q.app (G₀.obj y) y).f (C.id _)) v :=
      (congrArg (Q.app x y).f (C.id_compL x (G₀.obj y) v)).symm.trans
        (Q.natural_right x (G₀.obj y) y (C.id _) v)
    (fromId P).trans ((congrArg (fun z => C.compL x (G₀.obj y) (G₁.obj y) z v)
      ((h y).trans (A.changeBand_id B y).symm)).trans (fromId (A.changeBand B)).symm)⟩

/-- A bimodule cylinder acts on the Hom of any two formal summands. Both
endpoint projectors are placed by the specified functors (F 1191–1195, 843–852). -/
def onSummands (X : ClosedProjector C) (Y : ClosedProjector D) :
    GComplex.Hom (X.hom (Y.map G₀)).complex (X.hom (Y.map G₁)).complex :=
  X.mapHom (Y.map G₀) (P.app X.obj Y.obj) fun v =>
    (P.natural_left X.obj Y.obj Y.obj Y.p (C.compL _ _ _ v X.p)).trans
      (congrArg (C.compL _ _ _ ((G₁.map _ _).f Y.p))
        (P.natural_right X.obj X.obj Y.obj v X.p))

/-- The normalized mate itself on the Hom complexes of two formal summands.
This uses the old endpoint projectors on both sides, without defining one as
the transport of the other (F 1191–1195, 1519–1528). -/
def mateSummands (X : ClosedProjector C) (Y : ClosedProjector D) :
    GComplex.ChainIso ((X.map F).hom Y).complex (X.hom (Y.map G₀)).complex where
  hom := (X.map F).mapHom Y (A.mateKernel.app X.obj Y.obj) fun v =>
    (A.mateKernel.natural_left X.obj Y.obj Y.obj Y.p
      (D.compL _ _ _ v ((F.map _ _).f X.p))).trans
        (congrArg (C.compL _ _ _ ((G₀.map _ _).f Y.p))
          (A.mateKernel.natural_right X.obj X.obj Y.obj v X.p))
  inv := X.mapHom (Y.map G₀) (A.unmateKernel.app X.obj Y.obj) fun v =>
    (A.unmateKernel.natural_left X.obj Y.obj Y.obj Y.p (C.compL _ _ _ v X.p)).trans
      (congrArg (D.compL _ _ _ Y.p) (A.unmateKernel.natural_right X.obj X.obj Y.obj v X.p))
  left_inv v := Subtype.ext (show (A.unmateKernel.app X.obj Y.obj).f
      ((A.mateKernel.app X.obj Y.obj).f v.val) = v.val by
    rw [mateKernel_app, unmateKernel_app]
    exact A.unmate_mate X.obj Y.obj v.val)
  right_inv v := Subtype.ext (show (A.mateKernel.app X.obj Y.obj).f
      ((A.unmateKernel.app X.obj Y.obj).f v.val) = v.val by
    rw [mateKernel_app, unmateKernel_app]
    exact A.mate_unmate X.obj Y.obj v.val)

/-- The signed change of band and its inverse on complete Hom chains between
retracts of the disk inputs (F 1191–1195, 817–825). -/
def changeBandSummands (X : ClosedProjector C) (Y : ClosedProjector D) :
    GComplex.ChainIso (X.hom (Y.map G₀)).complex (X.hom (Y.map G₁)).complex where
  hom := onSummands (A.changeBand B) X Y
  inv := onSummands (B.changeBand A) X Y
  left_inv v := Subtype.ext ((A.changeBandIso B X.obj Y.obj).left_inv v.val)
  right_inv v := Subtype.ext ((A.changeBandIso B X.obj Y.obj).right_inv v.val)

/-- Deleting a middle cut also gives equality on the formal summands
(F 827–839). -/
theorem changeBandSummands_trans (X : ClosedProjector C) (Y : ClosedProjector D)
    (v : (X.hom (Y.map G₀)).complex.V) :
    (B.changeBandSummands E X Y).hom.f ((A.changeBandSummands B X Y).hom.f v) =
      (A.changeBandSummands E X Y).hom.f v :=
  Subtype.ext (A.changeBand_trans B E X.obj Y.obj v.val)

/-- Negating both bends in one presentation preserves both dg naturality equations
and both triangles (F 817–820, 1519–1528). It supplies a test of the
*relative* normalization when the other presentation is independently evaluated. -/
def oppositeSign : NormalizedAdjunction F G₀ where
  unit x := -A.unit x
  unit_deg x := neg_mem (A.unit_deg x)
  unit_closed x := (map_neg _ _).trans (by rw [A.unit_closed, neg_zero])
  unit_natural x x' v := by simp only [map_neg, LinearMap.neg_apply, A.unit_natural]
  counit y := -A.counit y
  counit_deg y := neg_mem (A.counit_deg y)
  counit_closed y := (map_neg _ _).trans (by rw [A.counit_closed, neg_zero])
  counit_natural y y' v := by simp only [map_neg, LinearMap.neg_apply, A.counit_natural]
  left_triangle x := by simp only [map_neg, LinearMap.neg_apply, neg_neg, A.left_triangle]
  right_triangle y := by simp only [map_neg, LinearMap.neg_apply, neg_neg, A.right_triangle]

/-- Crossing once into the oppositely normalized presentation changes the sign of
*every* coefficient, even though either presentation separately straightens to the
identity (F 817–825). -/
theorem changeBand_oppositeSign (x : C.Obj) (y : D.Obj) (v : (C.Hom x (G₀.obj y)).V) :
    ((A.changeBand A.oppositeSign).app x y).f v = -v := by
  rw [changeBand_apply, mate_apply, oppositeSign, map_neg, ← A.mate_apply, A.mate_unmate]

end ExoticS4.Strict.NormalizedAdjunction

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory CategoryTheory.Idempotents DGCat Gl2 Gl2.Tangle

/-- Include a chain projector on one labelled finite complex into the dg model
(F 1191–1195). Its matrix gives the projector in bidegree zero. -/
def projectorAt {k : Type} [CommRing k] {A : Type*} [Category.{0} A]
    [Preadditive A] [Linear k A] {J : Type} (K : J → Cx A) (j : J)
    (p : K j ⟶ K j) (idem : p ≫ p = p) : ClosedProjector (Cx.dgCatOn₀ (k := k) K) where
  obj := j
  p := p.f
  degree := by
    change p.f ∈ Cx.homBideg (k := k) (K j) (K j) 0 0
    simp only [Cx.homBideg, ite_true]
    exact p.deg
  closed := p.closed
  idem := congrArg Cx.Hom.f idem

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The marked birth and saddle on actual Karoubi objects of finite foam complexes
(F 1191–1195, 1248–1255). Project each endpoint before and after closing. -/
def matrixSummandMate (K : Karoubi (Cx (FoamCat P k B)))
    (L : Karoubi (Cx (FoamCat P k (B ⊕ Unit)))) :=
  let Ks := fun _ : Unit => K.X
  let Ls := fun _ : Unit => L.X
  let X := projectorAt (k := k) (Cx.AdjunctionOn.realizeLeft Ks Ls place close)
    (.input ()) K.p K.idem
  let Y := projectorAt (k := k) (Cx.AdjunctionOn.realizeRight Ks Ls place close)
    (.input ()) L.p L.idem
  (routedAdjunction K.X L.X).mateSummands X Y

/-- Leave both perfect inputs free and sum the quantum-shifted target
projectors. Closing acts on the shifted projector in each summand, as
in the routed bigraded bend of F 817–825 and 1519–1528. -/
def gradedSummandMate (K : Karoubi (Cx (FoamCat P k B)))
    (L : Karoubi (Cx (FoamCat P k (B ⊕ Unit)))) :=
  GComplex.ChainIso.sum fun q : ℤ =>
    let Lq : Karoubi (Cx (FoamCat P k (B ⊕ Unit))) :=
      ((functorExtension₂ _ _).obj (FoamCat.shiftCx q)).obj L
    (matrixSummandMate K Lq).qshift q

/-- The unshifted summand of the split circle detects a sign flip on the
marked birth, over every nonzero pigment ring with 2 invertible. This is
a test on an actual foam, using F 1211–1212 and 1519–1524. -/
theorem neg_cup_ne_cup [Nontrivial R] (X : FoamCat P k B) : -(cup X) ≠ cup X := fun h =>
  let cap₁ := (closedCircleIso X).hom ≫ (X.shiftBy (-1)).circleDotCap
  have first : (cup X ≫ cap₁).val = (𝟙 X : X ⟶ X).val :=
    (adjunction_unit X) ▸ unit_first X
  let σ : X.E → Bool := fun _ => false
  have scalar : (-1 : R) = 1 := by
    simpa only [Preadditive.neg_comp, FoamCat.neg_val, Matrix.neg_apply, first,
      FoamCat.id_val, Web.proj_apply_self, Web.chi_pos (show X.web.Adm σ from fun _ _ => rfl)]
      using congrArg (fun f => (f ≫ cap₁).val σ σ) h
  (isUnit_of_invertible (2 : R)).ne_zero ((one_add_one_eq_two (R := R)).symm.trans
    (neg_eq_iff_add_eq_zero.mp scalar))

/-- Chain homotopy on the single-term disk inputs also detects the sign of
this marked birth (F 817–825, 1539–1545). -/
theorem neg_cup_not_homotopic [Nontrivial R] (X : FoamCat P k B) :
    ¬ Cx.Homotopic (Cx.singleMap (-(cup X)) 0) (Cx.singleMap (cup X) 0) :=
  fun h => neg_cup_ne_cup X (congrArg (fun f => f.f () ()) (Cx.single_homotopic_eq h))

/-- In the disk presentation the independently sign-flipped adjunction passes both
triangles, while the mixed cut changes the marked birth. The witness lies on
the single-term foam complex, hence already occurs among perfect objects
(F 817–825, 1191–1195, 1539–1545). -/
theorem mixed_birth_ne [Nontrivial R] (X : FoamCat P k B) :
    let K := Cx.single X 0
    let L := (Cx.map place).obj K
    let A := routedAdjunction K L
    let x : Cx.AdjunctionOn.LeftInput Unit Unit := .input ()
    let y : Cx.AdjunctionOn.RightInput Unit Unit := .place x
    ((A.changeBand A.oppositeSign).app x y).f (A.unit x) ≠ A.unit x := by
  dsimp only
  rw [Strict.NormalizedAdjunction.changeBand_oppositeSign]
  let K := Cx.single X 0
  have entry := normalizedAdjunction₀_unit_entry (fun _ : Unit => K)
    (fun _ : Unit => (Cx.map place).obj K) (.input ()) ()
  exact fun h => neg_cup_ne_cup X ((congrArg Neg.neg entry).symm.trans
    ((congrArg (fun f => f () ()) h).trans entry))

end ExoticS4.Annular.RadialClosure
