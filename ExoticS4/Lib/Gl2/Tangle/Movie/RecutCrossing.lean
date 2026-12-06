/- Constructed crossing recuts (F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.RecutSaddle

/-!
# Subdivision through an actual crossing

The two endpoint cylinders are finite subdivision programs. The upper endpoint
uses the proved successor-table identity, and the edge square uses the proved
saddle-matrix identity. No commutation square or chain isomorphism is supplied
by the caller.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

namespace FoamCat

/-- Distinct surgery tails remain distinct after a subdivision. -/
theorem recutTail_ne {E : Type} [DecidableEq E] (c : E) {a b : E} (h : a ≠ b) :
    Web.recutTail c a ≠ Web.recutTail c b :=
  ((swap (some c) none).injective.comp (Option.some_injective E)).ne h

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The upper vertex of a subdivided crossing has the computed successor table. -/
theorem subdivide_surgery (X : FoamCat P k C) (c a b : X.E) :
    (X.surgery a b).subdivide c =
      (X.subdivide c).surgery (Web.recutTail c a) (Web.recutTail c b) :=
  congrArg (fun W : Web C (Option X.E) =>
    (⟨Option X.E, W, X.shift + 1⟩ : FoamCat P k C)) (Web.subdivide_surgery X.web c a b)

/-- The upper recut is a subdivision followed only by a checked successor-table equality. -/
def surgeryRecut (X : FoamCat P k C) (c a b : X.E) :
    WebRecut (X.surgery a b)
      ((X.subdivide c).surgery (Web.recutTail c a) (Web.recutTail c b)) :=
  (WebRecut.subdivide (X.surgery a b) c).then (.identify (subdivide_surgery X c a b))

private theorem comp_webEqHom_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W W' : Web C E} (n : ℤ) (h : W = W')
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (congrArg (fun V : Web C E => (⟨E, V, n⟩ : FoamCat P k C)) h)).val =
      f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The actual crossing square, over the generated foam lattice. -/
theorem subdivision_saddle (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    X.saddle h ≫ (X.surgeryRecut c a b).iso.hom =
      (X.subdivisionIso c).hom ≫ (X.subdivide c).saddle (recutTail_ne c h) := by
  apply hom_ext
  simp only [surgeryRecut, WebRecut.iso, Iso.trans_hom, ← Category.assoc]
  erw [comp_webEqHom_val (X.shift + 1) (Web.subdivide_surgery X.web c a b)]
  exact (Web.insertMat_saddleMat P X.web c a b).symm

end FoamCat

namespace MovieTool.CubeRecut

/-- Subdivision of a crossing, with both actual endpoint recuts and its proved edge square. -/
def saddleSubdivision (X : FoamCat P k C) (c : X.E) {a b : X.E}
    (h : a ≠ b) (n : ℤ) :
    CubeRecut (Cx.twoTerm (X.saddle h) n)
      (Cx.twoTerm ((X.subdivide c).saddle (FoamCat.recutTail_ne c h)) n) where
  vertex := Equiv.refl _
  term i := match i with
    | false => .subdivide X c
    | true => X.surgeryRecut c a b
  degree _ := rfl
  edge i j := by
    cases i <;> cases j
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact X.subdivision_saddle c h
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm

end MovieTool.CubeRecut

namespace MovieTool.Recut

/-- A negative crossing can be recut on any arc, including a surgery tail.
The commutation square is constructed, not supplied. -/
def negativeSubdivide (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    Recut (.negative X a b h)
      (.negative (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
        (FoamCat.recutTail_ne c h)) :=
  .cube (CubeRecut.saddleSubdivision X c h 0)

/-- The same finite recut for the actual positive crossing, with its raw shift -1. -/
def positiveSubdivide (X : FoamCat P k C) (c : X.E) {a b : X.E} (h : a ≠ b) :
    Recut (.positive X a b h)
      (.positive (X.subdivide c) (Web.recutTail c a) (Web.recutTail c b)
        (FoamCat.recutTail_ne c h)) :=
  .cube (CubeRecut.saddleSubdivision (X.shiftBy (-1)) c h (-1))

end MovieTool.Recut

end ExoticS4.Gl2.Tangle
