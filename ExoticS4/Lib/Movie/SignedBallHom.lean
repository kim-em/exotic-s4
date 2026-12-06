/-
Pass from a signed ball movie reading to a homogeneous foam Hom class (F l.1272–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Shift
public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Movie.SignedBallAtlas

/-!
# The foam Hom class of a signed reading

The target shift of a chain map records its quantum degree in the full Hom.
The atlas comparison identifies these classes using a commutator boundary.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {B : Type} {K L : Cx (FoamCat P k B)}

/-- A chain homotopy gives a commutator boundary in the same quantum summand
(F l.1272–1302). -/
theorem movieHom_eq_of_homotopic (q : ℤ) {f g : K ⟶ (shiftCx q).obj L}
    (h : Cx.Homotopic f g) :
    (homComplex K L).cls (homIncl K L q f.f) (homIncl_closed q f) =
      (homComplex K L).cls (homIncl K L q g.f) (homIncl_closed q g) :=
  let ⟨u, _, hu⟩ := (Cx.homotopic_iff_boundary (k := k) f g).mp h
  (homComplex K L).cls_eq_of_sub_eq_d (homIncl_closed q f) (homIncl_closed q g)
    (homIncl K L q u) ((GComplex.sum_d_incl (homComplexQ K L) q u).trans
      ((congrArg (homIncl K L q) hu).trans (map_sub (homIncl K L q) f.f g.f)))

/-- Include the signed movie class at its specified quantum degree
(F l.1272–1302). -/
def movieHomClass (q : ℤ) (movie : Quot (Cx.Homotopic (K := K) (L := (shiftCx q).obj L))) :
    (homComplex K L).H :=
  Quot.lift (fun f : K ⟶ (shiftCx q).obj L =>
    (homComplex K L).cls (homIncl K L q f.f) (homIncl_closed (K := K) (L := L) q f))
    (fun _ _ h => movieHom_eq_of_homotopic (K := K) (L := L) q h) movie

/-- On a representative the class has the quantum degree of its target
shift, with homological degree zero (F l.1272–1283). -/
theorem movieHomClass_mem (q : ℤ)
    (movie : Quot (Cx.Homotopic (K := K) (L := (shiftCx q).obj L))) :
    movieHomClass (K := K) (L := L) q movie ∈ (homComplex K L).Hdeg 0 q :=
  Quot.inductionOn movie fun f =>
    (homComplex K L).cls_mem_Hdeg (homIncl_closed (K := K) (L := L) q f)
      (homIncl_deg (K := K) (L := L) q f)

/-- Specialization acts on the actual movie representative in the selected
quantum summand (F l.1272–1283). -/
theorem reduce_movieHomClass (q : ℤ) (f : K ⟶ (shiftCx q).obj L) :
    let reduction := FoamCat₀.reduceCx (P := P) (k := k) (C := B)
    let K₀ := reduction.obj K
    let L₀ := reduction.obj L
    let f₀ : K₀ ⟶ (FoamCat₀.shiftCx q).obj L₀ := reduction.map f
    (FoamCat₀.reduceHomComplex K L).mapH (movieHomClass (K := K) (L := L) q (Quot.mk _ f)) =
      (FoamCat₀.homComplex K₀ L₀).cls (FoamCat₀.homIncl K₀ L₀ q f₀.f)
        (FoamCat₀.homIncl_closed (K := K₀) (L := L₀) q f₀) := by
  apply GComplex.cls_congr
  exact letI : DecidableEq ℤ := Classical.decEq ℤ
    DirectSum.lmap_lof (fun r => (FoamCat₀.reduceHomComplexQ K L r).f) q f.f

end ExoticS4.Gl2.Tangle.FoamCat

namespace ExoticS4.Movie.SignedBallAtlas

open CategoryTheory Gl2 Gl2.Tangle

universe w

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {B : Type} {K L : Cx (FoamCat P k B)} {q : ℤ}
  {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {S : Syntax.{0, w} (Filling H X o c)} {ι : Type w} {choices : ι → BallReadingContext S}
  {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
  (atlas : SignedBallAtlas choices read)

/-- The certified ball atlas gives a class in the full foam Hom at the
specified disk endpoints (F l.578–605, 1294–1302). -/
def foamHomClass (F : Filling H X o c) : (FoamCat.homComplex K L).H :=
  FoamCat.movieHomClass (K := K) (L := L) q (atlas.arrow F)

/-- Every actual representative of the labelled filling gives the same foam
Hom class, with its original signed movie evaluation (F l.585–605, 1294–1302). -/
theorem foamHomClass_of_represents {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) :
    atlas.foamHomClass F = FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (read m)) :=
  congrArg (FoamCat.movieHomClass (K := K) (L := L) q) (atlas.arrow_of_represents hm)

end ExoticS4.Movie.SignedBallAtlas
