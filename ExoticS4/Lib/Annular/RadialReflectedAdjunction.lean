module

public import ExoticS4.Lib.Annular.RadialGradedMate
public import ExoticS4.Lib.Gl2.Tangle.Dual

/-!
# The other normalized adjoint of the routed radial strand

At the same marked foot as the right adjoint, reverse the closing saddle and the
undotted birth. Matrix transposition preserves intrinsic foam degree and reverses
the stored shifts. Thus the left closure has stored shift +1 (paper shift −1).
This is the opposite bend of the U08 front cup in F l.1248–1255 and 1519–1538.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle
open scoped Web

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Close just the marked interval using the quantum shift of the left adjoint
(F l.1248–1255, 1525–1528). -/
def leftClose : FoamCat P k (B ⊕ Unit) ⥤ FoamCat P k B :=
  FoamCat.reindex Function.Embedding.inl ⋙ FoamCat.shiftFunctor P k B 1

instance leftCloseAdditive : (leftClose (P := P) (k := k) (B := B)).Additive :=
  inferInstanceAs
    (FoamCat.reindex Function.Embedding.inl ⋙ FoamCat.shiftFunctor P k B 1).Additive

instance leftCloseLinear : (leftClose (P := P) (k := k) (B := B)).Linear k where
  map_smul f r := FoamCat.hom_ext (Matrix.mul_smul _ r f.val)

/-- The reverse of the actual marked closing saddle, with the new normalized
shift (F l.1519–1528). -/
def leftUnit (Y : FoamCat P k (B ⊕ Unit)) : Y ⟶ place.obj (leftClose.obj Y) :=
  FoamCat.homMk _ ((cap Y).property.transpose.of_eq
    (show Y.shift - (Y.shift + -1 + 0) = Y.shift + 1 + 0 - Y.shift by omega))

/-- The reverse of the undotted birth in the same routed disk (F l.1519–1528). -/
def leftCounit (X : FoamCat P k B) : leftClose.obj (place.obj X) ⟶ X :=
  FoamCat.homMk _ ((cup X).property.transpose.of_eq
    (show X.shift + 0 + -1 - X.shift = X.shift - (X.shift + 0 + 1) by omega))

/-- The reflected closing Hom carries the transpose with both stored shifts
negated (F l.1515–1523). -/
def transposeClosed (Y : FoamCat P k (B ⊕ Unit)) (X : FoamCat P k B) :
    (leftClose.obj Y ⟶ X) ≃ (FoamCat.dualObj X ⟶ close.obj (FoamCat.dualObj Y)) where
  toFun f := FoamCat.homMk _ (f.property.transpose.of_eq
    (show X.shift - (Y.shift + 1) = -Y.shift + -1 - -X.shift by omega))
  invFun f := FoamCat.homMk _ (f.property.transpose.of_eq
    (show -Y.shift + -1 - -X.shift = X.shift - (Y.shift + 1) by omega))
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Placement of the bare product strand commutes with transposition on
either marked Hom (F l.1515–1523). -/
def transposePlaced (Y : FoamCat P k (B ⊕ Unit)) (X : FoamCat P k B) :
    (Y ⟶ place.obj X) ≃ (place.obj (FoamCat.dualObj X) ⟶ FoamCat.dualObj Y) where
  toFun f := FoamCat.homMk _ (f.property.transpose.of_eq
    (show X.shift + 0 - Y.shift = -Y.shift - (-X.shift + 0) by omega))
  invFun f := FoamCat.homMk _ (f.property.transpose.of_eq
    (show -Y.shift - (-X.shift + 0) = X.shift + 0 - Y.shift by omega))
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Both transpositions use the same foot. Between them use the inverse
right mate on the dual webs (F l.1520–1528, 1532–1538). -/
def leftHomEquiv (Y : FoamCat P k (B ⊕ Unit)) (X : FoamCat P k B) :
    (leftClose.obj Y ⟶ X) ≃ (Y ⟶ place.obj X) :=
  ((transposeClosed Y X).trans
    (homEquiv (FoamCat.dualObj X) (FoamCat.dualObj Y)).symm).trans (transposePlaced Y X).symm

private theorem cup_dual_val (X : FoamCat P k B) : (cup (FoamCat.dualObj X)).val = (cup X).val :=
  Matrix.ext fun σ τ => (cup_entry _ σ τ).trans (cup_entry X σ τ).symm

private theorem cap_dual_val (Y : FoamCat P k (B ⊕ Unit)) :
    (cap (FoamCat.dualObj Y)).val = (cap Y).val :=
  Matrix.ext fun σ τ => (cap_entry _ σ τ).trans (cap_entry Y σ τ).symm

private theorem place_transposeClosed {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f : leftClose.obj Y ⟶ X) :
    (place.map ((transposeClosed Y X) f)).val.transpose = (place.map f).val :=
  Matrix.ext fun σ τ => (place_entry _ τ σ).trans
    ((congrArg (fun p : Prop => f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi p)
      (propext (eq_comm (a := τ (.inr ())) (b := σ (.inr ()))))).trans (place_entry f σ τ).symm)

private theorem close_transposePlaced {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) :
    (close.map ((transposePlaced Y X) g)).val.transpose = (leftClose.map g).val :=
  congrArg Matrix.transpose (congrArg Subtype.val (FoamCat.dualMap_reindex
    Function.Embedding.inl g)).symm

/-- The forward left mate inserts the transposed closing saddle and places the
given foam on the spectator (F l.1520–1528). -/
theorem leftHomEquiv_apply {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f : leftClose.obj Y ⟶ X) :
    leftHomEquiv Y X f = leftUnit Y ≫ place.map f :=
  FoamCat.hom_ext ((Matrix.transpose_mul _ _).trans
    (congrArg₂ (· ⬝ ·) (congrArg Matrix.transpose (cap_dual_val Y))
      (place_transposeClosed f)))

/-- The inverse left mate closes the marked feet and evaluates the transposed
birth (F l.1525–1528). -/
theorem leftHomEquiv_symm_apply {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) :
    (leftHomEquiv Y X).symm g = leftClose.map g ≫ leftCounit X :=
  FoamCat.hom_ext ((Matrix.transpose_mul _ _).trans
    (congrArg₂ (· ⬝ ·) (close_transposePlaced g)
      (congrArg Matrix.transpose (cup_dual_val X))))

/-- The placement functor has the oppositely normalized closure as its left
adjoint on the original foam lattice (F l.1248–1255, 1525–1538). -/
def leftAdjunction : leftClose (P := P) (k := k) (B := B) ⊣ place :=
  Adjunction.mkOfHomEquiv
    { homEquiv := leftHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => by
        simp only [leftHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun _ _ => by
        simp only [leftHomEquiv_apply, Functor.map_comp, Category.assoc] }

/-- The left unit is the reflected saddle at the actual radial foot
(F l.1522–1528). -/
theorem leftAdjunction_unit (Y : FoamCat P k (B ⊕ Unit)) :
    leftAdjunction.unit.app Y = leftUnit Y :=
  (leftHomEquiv_apply (𝟙 (leftClose.obj Y))).trans (by simp)

/-- The left counit is the reflected birth of the product strand in that
same disk presentation (F l.1522–1528). -/
theorem leftAdjunction_counit (X : FoamCat P k B) :
    leftAdjunction.counit.app X = leftCounit X :=
  (leftHomEquiv_symm_apply (𝟙 (place.obj X))).trans (by simp)

section FiniteInputs

variable {I J : Type} (L : I → Cx (FoamCat P k (B ⊕ Unit))) (K : J → Cx (FoamCat P k B))

/-- Both left bend triangles and both naturality squares on finite complexes,
in every homological degree of the quantum-preserving Hom (F l.1519–1528). -/
def normalizedLeftAdjunction₀ : Strict.NormalizedAdjunction
    (Cx.AdjunctionOn.leftFunctor (k := k) L K leftClose place)
    (Cx.AdjunctionOn.rightFunctor L K leftClose place) :=
  Cx.AdjunctionOn.normalizedAdjunction₀ L K leftAdjunction

/-- On each summand of a free finite complex the diagonal unit equals the
reflected saddle at the marked foot (F l.1522–1528). -/
theorem normalizedLeftAdjunction₀_unit_entry (x : Cx.AdjunctionOn.LeftInput I J)
    (i : (Cx.AdjunctionOn.realizeLeft L K leftClose place x).X.ι) :
    (normalizedLeftAdjunction₀ L K).unit x i i =
      leftUnit ((Cx.AdjunctionOn.realizeLeft L K leftClose place x).X.X i) :=
  (Cx.AdjunctionOn.normalizedAdjunction₀_unit_entry L K leftAdjunction x i).trans
    (leftAdjunction_unit _)

/-- The diagonal counit equals the reflected undotted disk (F l.1522–1528). -/
theorem normalizedLeftAdjunction₀_counit_entry (y : Cx.AdjunctionOn.RightInput I J)
    (i : (Cx.AdjunctionOn.realizeRight L K leftClose place y).X.ι) :
    (normalizedLeftAdjunction₀ L K).counit y i i =
      leftCounit ((Cx.AdjunctionOn.realizeRight L K leftClose place y).X.X i) :=
  (Cx.AdjunctionOn.normalizedAdjunction₀_counit_entry L K leftAdjunction y i).trans
    (leftAdjunction_counit _)

end FiniteInputs

/-- The product strand has shift zero. Moving a quantum shift past its placement
preserves all its marked cut data and the spectator foam (F l.1519–1528). -/
theorem shift_place (q : ℤ) :
    FoamCat.shiftFunctor P k B q ⋙ place = place ⋙ FoamCat.shiftFunctor P k (B ⊕ Unit) q :=
  Functor.hext
    (fun X => congrArg (fun n : ℤ =>
      ({ place.obj X with shift := n } : FoamCat P k (B ⊕ Unit)))
      (add_right_comm X.shift q 0))
    (fun X Y _ => (Subtype.heq_iff_coe_eq (fun M => show
      IsFoam P k (place.obj X).web (place.obj Y).web ((Y.shift + q + 0) - (X.shift + q + 0)) M ↔
      IsFoam P k (place.obj X).web (place.obj Y).web ((Y.shift + 0 + q) - (X.shift + 0 + q)) M
      from by simp only [add_zero])).2 rfl)

/-- The stored target shift commutes with entrywise strand placement (F l.1522–1524). -/
theorem place_shift_complex (K : Cx (FoamCat P k B)) (q : ℤ) :
    (Cx.map place).obj ((FoamCat.shiftCx q).obj K) =
      (FoamCat.shiftCx q).obj ((Cx.map place).obj K) :=
  let lift {F G : FoamCat P k B ⥤ FoamCat P k (B ⊕ Unit)} [F.Additive] [G.Additive]
      (e : F = G) : (Cx.map F).obj K = (Cx.map G).obj K := e ▸ rfl
  lift (shift_place q)

variable (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))

/-- The left bend on the whole quantum-preserving matrix Hom, including
nonclosed chains (F l.1519–1528). -/
def leftMatrixMate :
    GComplex.ChainIso (Cx.homComplex₀ (k := k) ((Cx.map leftClose).obj L) K)
      (Cx.homComplex₀ L ((Cx.map place).obj K)) :=
  let adj := normalizedLeftAdjunction₀ (fun _ : Unit => L) (fun _ : Unit => K)
  ⟨adj.mate (.input ()) (.input ()), adj.unmate (.input ()) (.input ()),
    adj.unmate_mate (.input ()) (.input ()), adj.mate_unmate (.input ()) (.input ())⟩

/-- The normalized reflected left mate on the quantum-`q` summand of the
routed finite-complex Hom (F l.1525–1528). -/
def leftMateQ (q : ℤ) :
    GComplex.ChainIso (FoamCat.homComplexQ ((Cx.map leftClose).obj L) K q)
      (FoamCat.homComplexQ L ((Cx.map place).obj K) q) :=
  Eq.ndrec (motive := fun Z => GComplex.ChainIso _ ((Cx.homComplex₀ (k := k) L Z).qshift q))
    ((leftMatrixMate L ((FoamCat.shiftCx q).obj K)).qshift q) (place_shift_complex K q)

/-- The reflected saddle and disk on the full bigraded Hom of the routed
left adjunction (F l.1519–1528 and 1532–1545). -/
def gradedLeftMate :
    GComplex.ChainIso (FoamCat.homComplex ((Cx.map leftClose).obj L) K)
      (FoamCat.homComplex L ((Cx.map place).obj K)) :=
  GComplex.ChainIso.sum (leftMateQ L K)


/-- Bending a homogeneous left arrow retains its quantum label and uses the
reflected saddle on that summand (F l.1525–1528). -/
theorem gradedLeftMate_hom_incl (q : ℤ)
    (f : (FoamCat.homComplexQ ((Cx.map leftClose).obj L) K q).V) :
    (gradedLeftMate L K).hom.f (FoamCat.homIncl _ _ q f) =
      FoamCat.homIncl _ _ q ((leftMateQ L K q).hom.f f) :=
  GComplex.Hom.sumFamily_incl (fun t => (leftMateQ L K t).hom) q f

end ExoticS4.Annular.RadialClosure
