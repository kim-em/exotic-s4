/- Finite cut data for the MM7 returning arc (Bar-Natan Figure 12, l.1298–1319). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.Bent

/-!
# MM7 finite cut data

The second curl is inserted on the returning arc of the first. The context below
retains that arc explicitly. These finite tables alone do not give the actual
planar path or a completed MM7 comparison.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieTool.MM7Recut

open CategoryTheory Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The remaining cut permutation after closing the second curl's internal cut. -/
def secondPerm : Perm (Bool ⊕ Unit) where
  toFun | .inl false => .inr () | .inl true => .inl false | .inr _ => .inl true
  invFun | .inl false => .inl true | .inl true => .inr () | .inr _ => .inl false
  left_inv := by rintro ((_ | _) | ⟨⟩) <;> rfl
  right_inv := by rintro ((_ | _) | ⟨⟩) <;> rfl

/-- The external outgoing end is on the positive crossing's `true` arc. -/
def secondEnd : Unit ↪ Bool ⊕ Unit := ⟨fun _ => .inl true, fun _ _ _ => rfl⟩

/-- The exterior for inserting the negative curl after the positive curl. -/
def secondExterior : DiagramContext P k Unit Unit :=
  .close secondEnd (.reglue secondPerm
    (.right (.positive FoamCat.twoArcs false true Bool.false_ne_true) .hole))

/-- Labels after two subdivisions of the first curl's returning arc. -/
def returningArcLabels : Option (Option Bool) ≃ Bool ⊕ Bool where
  toFun | some (some false) => .inl true | some (some true) => .inr false
        | some none => .inl false | none => .inr true
  invFun | .inl false => some none | .inl true => some (some false)
         | .inr false => some (some true) | .inr true => none
  left_inv := by rintro (_ | (_ | (_ | _))) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- The first curl's two resolutions, before redundant cuts are inserted. -/
def firstWeb (i : Bool) : Web Unit Bool :=
  (Web.smoothing (!i)).reindex FoamCat.curlEmb

/-- The resolutions of the exterior with the negative R1 strand in its hole. -/
def secondWeb (i : Bool) : Web Unit (Bool ⊕ Bool) :=
  (((Web.smoothing i).tensor ((Web.smoothing true).reindex FoamCat.curlEmb)).reglue
    secondPerm).reindex secondEnd

/-- The resolved successor table at the second insertion site. -/
theorem secondWeb_next (i : Bool) (p : Bool ⊕ Bool) :
    (secondWeb i).next p = match p with
      | .inl false => .inr true
      | .inl true => .inl i
      | .inr false => .inl (!i)
      | .inr true => .inr false := by
  rcases p with ((_ | _) | (_ | _))
  · exact (Web.reglue_next_out _ secondPerm (.inl false)).trans rfl
  · cases i <;> exact (Web.reglue_next_out _ secondPerm (.inl true)).trans rfl
  · cases i <;> exact (Web.reglue_next_out _ secondPerm (.inr ())).trans rfl
  · exact Web.reglue_next_of_notMem _ secondPerm (by
      simp [Web.tensor, Web.reindex, Web.smoothing, FoamCat.curlEmb, Function.Embedding.sumMap])

/-- Two subdivisions on the same returning arc give exactly the e1 web table. -/
theorem returning_web (i : Bool) :
    (((firstWeb i).subdivide true).subdivide (some true)).relabel returningArcLabels =
      secondWeb i := by
  apply Web.ext
  · apply Equiv.ext
    rintro ((_ | _) | (_ | _)) <;> cases i <;>
      simp [secondWeb_next, Web.relabel, Web.subdivide, Web.surgery, Web.addCircle,
        firstWeb, Web.reindex, Web.smoothing, returningArcLabels, swap_apply_def]
  · exact Function.Embedding.ext (fun ⟨⟩ => rfl)

/-- Uniform finite objects for the first curl and its refined presentation. -/
def firstObject (i : Bool) (n : ℤ) : FoamCat P k Unit := ⟨Bool, firstWeb i, n⟩

/-- The same resolution with the returning arc explicitly split into three pieces. -/
def secondObject (i : Bool) (n : ℤ) : FoamCat P k Unit :=
  ⟨Bool ⊕ Bool, secondWeb i, n⟩

/-- The actual first-curl vertices have the advertised finite successor tables. -/
theorem first_vertex (i : Bool) :
    (ReidemeisterDiagram.positiveCurl (P := P) (k := k)).complex.X.X i =
      firstObject i (bif i then 0 else -1) := by
  cases i
  · rfl
  · exact FoamCat.posCurl_last

/-- Resolve the actual second insertion source, including the common offset +1. -/
theorem second_vertex (i : Bool) :
    ((FoamCat.shiftCx 1).obj
      ((secondExterior (P := P) (k := k)).plug
        ReidemeisterDiagram.negativeStrand).complex).X.X (i, ()) =
      secondObject i (bif i then 0 else -1) := by
  cases i <;> rfl

/-- A finite program for each proposed e1 block. Both subdivisions are on the
same marked returning arc; the shift is retained exactly. -/
def returningRecut (i : Bool) (n : ℤ) :
    FoamCat.WebRecut (firstObject (P := P) (k := k) i n) (secondObject i n) :=
  let X := firstObject (P := P) (k := k) i n
  (FoamCat.WebRecut.subdivide X true).then
    ((FoamCat.WebRecut.subdivide (X.subdivide true) (some true)).then
      ((FoamCat.WebRecut.relabel ((X.subdivide true).subdivide (some true))
        returningArcLabels).then
        (.identify (congrArg (fun W : Web Unit (Bool ⊕ Bool) =>
          (⟨Bool ⊕ Bool, W, n⟩ : FoamCat P k Unit)) (returning_web i)))))

/-- Two-crossing scene in the second-curl context, before resolving the crossings. -/
def nestedWeb (i j : Bool) : Web Unit (Bool ⊕ Bool) :=
  (((Web.smoothing i).tensor ((Web.smoothing j).reindex FoamCat.curlEmb)).reglue
    secondPerm).reindex secondEnd

/-- Moving the already closed cut out of the second crossing preserves successors. -/
theorem nestedWeb_next (i j : Bool) (p : Bool ⊕ Bool) :
    (nestedWeb i j).next p = match p with
      | .inl false => .inr j
      | .inl true => .inl i
      | .inr false => .inl (!i)
      | .inr true => .inr (!j) := by
  rcases p with ((_ | _) | (_ | _))
  · cases j <;> exact (Web.reglue_next_out _ secondPerm (.inl false)).trans rfl
  · cases i <;> exact (Web.reglue_next_out _ secondPerm (.inl true)).trans rfl
  · cases i <;> exact (Web.reglue_next_out _ secondPerm (.inr ())).trans rfl
  · cases j <;> exact Web.reglue_next_of_notMem _ secondPerm (by
      simp [Web.tensor, Web.reindex, Web.smoothing, FoamCat.curlEmb,
        Function.Embedding.sumMap])

/-- The e2 successor tables are exactly the retained-left-cut antiparallel bigon. -/
theorem nested_eq_bent (i j : Bool) : nestedWeb i j = Bent.resolution false i j :=
  Web.ext (Equiv.ext fun p => (nestedWeb_next i j p).trans
    (Web.bigonResolution_next i j p).symm) (Function.Embedding.ext fun ⟨⟩ => rfl)

/-- The actual scene after the second R1 has these four finite vertices. -/
theorem nested_vertex (i j : Bool) :
    (((secondExterior (P := P) (k := k)).plug
      ReidemeisterDiagram.negativeCurl).complex).X.X (i, j) =
      ⟨Bool ⊕ Bool, nestedWeb i j,
        (bif i then 0 else -1) + (bif j then 1 else 0)⟩ := by
  cases i <;> cases j <;> rfl

/-- The proposed e2 identifies every actual vertex without changing its quantum label.
This is a vertex theorem, not the missing differential-square theorem. -/
theorem e2_vertex (i j : Bool) :
    (((secondExterior (P := P) (k := k)).plug
      ReidemeisterDiagram.negativeCurl).complex).X.X (i, j) =
      (Bent.bigon (P := P) (k := k) false false).complex.X.X (i, j) :=
  (nested_vertex i j).trans
    ((congrArg (fun W : Web Unit (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, (bif i then 0 else -1) + (bif j then 1 else 0)⟩ :
        FoamCat P k Unit)) (nested_eq_bent i j)).trans
          (Bent.antiparallel_vertex false i j).symm)

/-- The final matching, with the same offset +1 as e1/e2, is exactly the initial strand. -/
theorem final_complex :
    (FoamCat.shiftCx 1).obj
      (((Bent.exterior false : DiagramContext P k Bool Unit).plug
        ReidemeisterDiagram.r2Strands).complex) =
      (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex := by
  simp [Bent.exterior, DiagramContext.plug, ReidemeisterDiagram.r2Strands,
    ReidemeisterDiagram.positiveStrand, Diagram.complex, FoamCat.shiftCx, Cx.map_single]
  rfl

/-- Constructed e3: the final, stationary endpoint identification. -/
def e3 :
    (FoamCat.shiftCx 1).obj
      (((Bent.exterior false : DiagramContext P k Bool Unit).plug
        ReidemeisterDiagram.r2Strands).complex) ≅
      (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex :=
  eqToIso final_complex

end ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
