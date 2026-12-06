/- Chain assembly for MM7 (Bar-Natan Figure 12 l.1298–1319; F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Chain

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

namespace ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
open CategoryTheory Equiv
open scoped Web
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Resolution bijection for the second insertion, including its flat strand leaf. -/
def secondVertex : Bool ≃ Bool × Unit where
  toFun i := (i, ())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv := fun ⟨_, ()⟩ => rfl

/-- Each e1 block is the finite returning-arc program with checked endpoint tables. -/
def e1Term (i : Bool) : FoamCat.WebRecut
    ((ReidemeisterDiagram.positiveCurl (P := P) (k := k)).complex.X.X i)
    (((FoamCat.shiftCx 1).obj
      ((secondExterior (P := P) (k := k)).plug
        ReidemeisterDiagram.negativeStrand).complex).X.X (i, ())) :=
  (FoamCat.WebRecut.identify (first_vertex (P := P) (k := k) i)).then
    ((returningRecut i (bif i then 0 else -1)).then
      (FoamCat.WebRecut.identify (second_vertex (P := P) (k := k) i).symm))

/-- State extension computed by the two returning-arc subdivisions. -/
def extendReturning (σ : Bool → Bool) : Bool ⊕ Bool → Bool
  | .inl false => σ true
  | .inl true => σ false
  | .inr _ => σ true

private theorem comp_identify_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k Unit} {W W' : Web Unit E} (n : ℤ) (h : W = W')
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k Unit)) :
    (f ≫ eqToHom (congrArg (fun V : Web Unit E =>
      (⟨E, V, n⟩ : FoamCat P k Unit)) h)).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- Actual e1 cylinder entries, computed from the finite subdivision program. -/
theorem returningRecut_val (i : Bool) (n : ℤ) (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (returningRecut (P := P) (k := k) i n).iso.hom.val σ τ =
      Web.chi ((firstWeb i).Adm σ ∧ τ = extendReturning σ) := by
  dsimp [returningRecut, FoamCat.WebRecut.iso]
  simp only [← Category.assoc]
  erw [comp_identify_val n (returning_web i)]
  change (((firstWeb i).insertMat true ⬝
    ((firstWeb i).subdivide true).insertMat (some true)) ⬝
    (((firstWeb i).subdivide true).subdivide (some true)).relabelMat returningArcLabels)
      σ τ = _
  rw [Matrix.mul_assoc, Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  simp [firstObject, FoamCat.subdivide, Web.subdivide_adm, Web.relabelMat,
    Web.extend, funext_iff, returningArcLabels, extendReturning, Function.comp_def,
    Web.chi_mul_chi, and_assoc, and_left_comm, and_comm]
  simp [Option.forall, and_assoc, and_left_comm, and_comm]

private theorem identify_hom {X Y : FoamCat P k Unit} (h : X = Y) :
    (FoamCat.WebRecut.identify h).iso.hom = eqToHom h := rfl

/-- The retained endpoint of the returning-arc presentation. -/
@[simp] theorem secondWeb_out (i : Bool) (u : Unit) : (secondWeb i).out u = .inl true := rfl

/-- The computed state extension preserves precisely the old admissible states. -/
theorem extendReturning_adm (i : Bool) (σ : Bool → Bool) :
    (secondWeb i).Adm (extendReturning σ) ↔ (firstWeb i).Adm σ := by
  cases i <;> simp [Web.Adm, secondWeb_next, extendReturning, firstWeb,
    Web.reindex, Web.smoothing, FoamCat.curlEmb, swap_apply_def, Sum.forall, eq_comm]

/-- e1 at the lower vertex, including both checked endpoint identifications. -/
theorem e1Term_false_val (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (e1Term (P := P) (k := k) false).iso.hom.val σ τ =
      Web.chi ((firstWeb false).Adm σ ∧ τ = extendReturning σ) := by
  simp only [e1Term, FoamCat.WebRecut.iso_then, Iso.trans_hom, identify_hom,
    FoamCat.comp_val, FoamCat.webEqToHom_val, Web.proj, Matrix.diagonal_mul,
    Matrix.mul_diagonal, returningRecut_val]
  change Web.chi ((firstWeb false).Adm σ) *
    (Web.chi ((firstWeb false).Adm σ ∧ τ = extendReturning σ) *
      Web.chi ((secondWeb false).Adm τ)) = _
  by_cases hτ : τ = extendReturning σ <;> simp [hτ, extendReturning_adm, Web.chi]
  subst τ
  erw [extendReturning_adm]
  grind

private theorem identify_val_target {E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web Unit E} {n : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k Unit) = ⟨E, W', n⟩) :
    (eqToHom h).val = W'.proj := by
  cases h
  rfl

/-- e1 at the upper vertex uses the same finite indicator cylinder. -/
theorem e1Term_true_val (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (e1Term (P := P) (k := k) true).iso.hom.val σ τ =
      Web.chi ((firstWeb true).Adm σ ∧ τ = extendReturning σ) := by
  simp only [e1Term, FoamCat.WebRecut.iso_then, Iso.trans_hom, identify_hom,
    FoamCat.comp_val, identify_val_target (first_vertex (P := P) (k := k) true),
    FoamCat.webEqToHom_val, Web.proj, Matrix.diagonal_mul,
    Matrix.mul_diagonal, returningRecut_val]
  by_cases hτ : τ = extendReturning σ <;> simp [hτ, extendReturning_adm, Web.chi]
  subst τ
  erw [extendReturning_adm]
  split_ifs <;> simp_all

/-- The returning-arc cylinders commute with the two actual signed differentials. -/
theorem e1_edge (i j : Bool) :
    (ReidemeisterDiagram.positiveCurl (P := P) (k := k)).complex.d i j ≫
      (e1Term j).iso.hom = (e1Term i).iso.hom ≫
        ((FoamCat.shiftCx 1).obj
          ((secondExterior (P := P) (k := k)).plug
            ReidemeisterDiagram.negativeStrand).complex).d (i, ()) (j, ()) := by
  cases i <;> cases j
  all_goals apply FoamCat.hom_ext
  all_goals simp only [FoamCat.comp_val, FoamCat.posCurl_d_val]
  all_goals dsimp [ReidemeisterDiagram.positiveCurl, secondExterior,
    DiagramContext.plug, ReidemeisterDiagram.negativeStrand, Diagram.complex,
    FoamCat.shiftCx, FoamCat.shiftFunctor, FoamCat.shiftMap, Cx.map,
    CategoryTheory.Functor.mapMat_, Pairing.tensor, Pairing.matMap,
    FoamCat.posCrossing, Cx.twoTerm, Cx.twoTermD, Cx.sgn, Cx.single]
  all_goals simp [CategoryTheory.Functor.map_zero, Pairing.map_zero_left,
    Pairing.map_zero_right, FoamCat.zero_val, Mat_.id_apply_self, DMatrix.zero_apply]
  all_goals try erw [DMatrix.zero_apply]
  all_goals try simp only [Pairing.map_zero_right, CategoryTheory.Functor.map_zero,
    FoamCat.zero_val, Matrix.mul_zero, Matrix.zero_mul]
  have hleft :
      ((FoamCat.reindex FoamCat.curlEmb).map
        ((FoamCat.swapArcs.shiftBy (-1) : FoamCat P k Bool).saddle
          Bool.false_ne_true)).val =
        (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true :=
    FoamCat.posCurl_d_val
  rw [hleft]
  change ((FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true ⬝
      (e1Term (P := P) (k := k) true).iso.hom.val) = (e1Term (P := P) (k := k) false).iso.hom.val ⬝
    ((secondWeb false).proj ⬝ Web.tmul
      ((FoamCat.twoArcs (P := P) (k := k)).web.saddleMat P false true)
      (FoamCat.curlStrand (P := P) (k := k)).web.proj)
  simp only [Web.saddleMat, Web.proj, FoamCat.RII.tmul_diagonal,
    Matrix.diagonal_mul_diagonal]
  funext (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, e1Term_false_val,
    e1Term_true_val, FoamCat.curlCircle_adm, true_and, Function.comp_apply]
  by_cases hτ : τ = extendReturning σ <;> simp [hτ, Web.chi]
  subst τ
  simp [extendReturning_adm, FoamCat.curlStrand_adm, firstWeb, Web.reindex,
    Web.smoothing, Web.Adm, FoamCat.twoArcs, FoamCat.curlEmb,
    swap_apply_def, extendReturning, Function.comp_def]
  simp [secondWeb_next, eq_comm]
  split_ifs <;> simp_all

/-- Constructed e1 chain cylinder with both true signed-edge squares discharged. -/
def e1 : CubeRecut
    (ReidemeisterDiagram.positiveCurl (P := P) (k := k)).complex
    ((FoamCat.shiftCx 1).obj
      ((secondExterior (P := P) (k := k)).plug
        ReidemeisterDiagram.negativeStrand).complex) where
  vertex := secondVertex
  term := e1Term
  degree i := by cases i <;> rfl
  edge := e1_edge

end ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
