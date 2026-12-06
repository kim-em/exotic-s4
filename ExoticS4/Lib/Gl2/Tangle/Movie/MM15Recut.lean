/- Subdivision coordinates of the placed MM15 cubes (F l.1346–1354; BN l.1940–1945). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.CxExpand
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Coordinates
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Placement
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormal

/-!
# Recut cylinders for the placed MM15 resolutions

Each strip resolution has three cut paths and, at one middle vertex on each
turnback side, one closed component. A subdivision before the original arc
at the end of each path records its internal arcs in order. At a circle
vertex the first extra arc is the base point on that circle.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15
open CategoryTheory Equiv ReidemeisterThree

/-- The strip vertices are ordered as `00,10,01,11`. -/
def stripIndex (i j : Bool) : Fin 4 :=
  if j then (if i then 3 else 2) else (if i then 1 else 0)

/-- The two circle positions in the turnback strips. -/
def hasCircle (after turned i j : Bool) : Bool := turned && (i == after) && (j != after)

/-- The normalized matching at each vertex, omitting the possible circle. -/
def stripPerm (after turned i j : Bool) : Perm (Fin 3) :=
  if turned then
    if after then ![e₁, e₁, survivorMatching, e₁] (stripIndex i j)
    else ![e₂, survivorMatching, e₂, e₂] (stripIndex i j)
  else (braidMatchings (stripIndex i j)).1

/-- The six inserted arcs before naming them. Site `3` is the circle. -/
def insertionSites (after turned i j : Bool) : Fin 6 → Fin 4 :=
  (match after, turned with
  | false, false => ![![0, 0, 1, 1, 2, 2], ![1, 1, 0, 0, 2, 2],
      ![1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 1]]
  | false, true => ![![2, 2, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 2],
      ![3, 1, 1, 3, 3, 3], ![1, 1, 1, 1, 1, 1]]
  | true, false => ![![0, 0, 1, 1, 2, 2], ![1, 1, 1, 1, 2, 2],
      ![2, 2, 1, 1, 0, 0], ![2, 2, 1, 1, 1, 1]]
  | true, true => ![![0, 0, 0, 0, 2, 2], ![3, 2, 2, 3, 3, 3],
      ![2, 2, 2, 2, 0, 0], ![2, 2, 2, 2, 2, 2]] : Fin 4 → Fin 6 → Fin 4) (stripIndex i j)

/-- The numbering of the new arcs, from the last insertion to the first,
followed by the three retained boundary arcs. -/
def stripArcCodes (after turned i j : Bool) : Fin 9 → Fin 9 :=
  (match after, turned with
  | false, false => ![![5, 2, 4, 1, 3, 6, 0, 7, 8], ![5, 2, 3, 1, 4, 6, 0, 7, 8],
      ![3, 6, 5, 2, 4, 1, 0, 7, 8], ![4, 6, 5, 2, 3, 1, 0, 7, 8]]
  | false, true => ![![4, 1, 5, 2, 3, 6, 0, 7, 8], ![5, 2, 3, 1, 4, 6, 0, 7, 8],
      ![3, 6, 5, 4, 1, 2, 0, 7, 8], ![4, 6, 5, 2, 3, 1, 0, 7, 8]]
  | true, false => ![![5, 2, 4, 1, 3, 6, 0, 7, 8], ![5, 2, 4, 1, 3, 6, 0, 7, 8],
      ![3, 2, 4, 1, 5, 6, 0, 7, 8], ![4, 1, 3, 2, 5, 6, 0, 7, 8]]
  | true, true => ![![5, 2, 3, 6, 4, 1, 0, 7, 8], ![3, 6, 4, 5, 2, 1, 0, 7, 8],
      ![3, 2, 5, 6, 4, 1, 0, 7, 8], ![5, 6, 4, 1, 3, 2, 0, 7, 8]] : Fin 4 → Fin 9 → Fin 9)
    (stripIndex i j)

/-- The first inserted arc retains its label after subsequent insertions. -/
def firstInserted : (m : ℕ) → NormalArcs (m + 1)
  | 0 => none
  | m + 1 => some (firstInserted m)

/-- Turn a site code into an arc name in the current subdivision. -/
def retainedSite (code : Fin 4) : (m : ℕ) → NormalArcs m
  | 0 => Fin.ofNat 3 code.val
  | m + 1 => if code = 3 then firstInserted m else normalOld (m + 1) (Fin.ofNat 3 code.val)

/-- Start at the matching, insert the bare circle if present, and subdivide. -/
def stripStage (after turned i j : Bool) : (m : ℕ) → Web (Fin 3) (NormalArcs m)
  | 0 => ⟨stripPerm after turned i j, Function.Embedding.refl _⟩
  | m + 1 => if m = 0 ∧ hasCircle after turned i j = true then
      (stripStage after turned i j m).addCircle
    else (stripStage after turned i j m).subdivide
      (retainedSite (insertionSites after turned i j (Fin.ofNat 6 m)) m)

/-- Recover the original three-layer labels after inserting the six arcs. -/
def stripArcMap (after turned i j : Bool) (a : NormalArcs 6) : StripArcs :=
  normalArcName (stripArcCodes after turned i j (normalCodeOf a))

private theorem stripArcMap_bijective (after turned i j : Bool) :
    Function.Bijective (stripArcMap after turned i j) := by decide +revert

private theorem stripArcMap_next (after turned i j : Bool) (a : NormalArcs 6) :
    placedNext after turned i j (stripArcMap after turned i j a) =
      stripArcMap after turned i j ((stripStage after turned i j 6).next a) := by decide +revert

private theorem stripArcMap_out (after turned i j : Bool) (c : Fin 3) :
    stripArcMap after turned i j ((stripStage after turned i j 6).out c) = stripOut c := by
  decide +revert

/-- The arc renaming preserves all successors and all cut labels. -/
def stripArcEquiv (after turned i j : Bool) : NormalArcs 6 ≃ StripArcs :=
  Equiv.ofBijective (stripArcMap after turned i j) (by exact stripArcMap_bijective after turned i j)

@[simp] theorem stripArcEquiv_apply (after turned i j : Bool) (a : NormalArcs 6) :
    stripArcEquiv after turned i j a = stripArcMap after turned i j a := rfl

/-- The normalized webs, with exactly the stated circles, are the actual
placed resolutions after explicit subdivisions and relabelling. -/
theorem strip_relabel (after turned i j : Bool) :
    placedWeb after turned i j = (stripStage after turned i j 6).relabel
      (stripArcEquiv after turned i j) := by
  refine Web.ext (Equiv.ext fun p => (placedWeb_next after turned i j p).trans ?_)
    (Function.Embedding.ext fun c => (placedWeb_out after turned i j c).trans
      (stripArcMap_out after turned i j c).symm)
  simpa only [Web.relabel_next, ← stripArcEquiv_apply, Equiv.apply_symm_apply] using
    stripArcMap_next after turned i j ((stripArcEquiv after turned i j).symm p)

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Intermediate resolution with its original quantum shift. -/
abbrev stripStageObj (after turned i j : Bool) (q : ℤ) (m : ℕ) : FoamCat P k (Fin 3) :=
  ⟨NormalArcs m, stripStage after turned i j m, q⟩

/-- Undo all subdivisions except the first insertion. At the circle vertices
that first arc is the whole circle. -/
def stripSuccessiveIso (after turned i j : Bool) (q : ℤ) : (m : ℕ) →
    stripStageObj (P := P) (k := k) after turned i j q 1 ≅
      stripStageObj after turned i j q (m + 1)
  | 0 => Iso.refl _
  | m + 1 => stripSuccessiveIso after turned i j q m ≪≫
      (stripStageObj after turned i j q (m + 1)).subdivisionIso
        (retainedSite (insertionSites after turned i j (Fin.ofNat 6 (m + 1))) (m + 1))

/-- Realize all the subdivisions after the first, and recover the cut labels
of the actual strip resolution. -/
def stripStageCylinder (after turned i j : Bool) (q : ℤ) :
    stripStageObj (P := P) (k := k) after turned i j q 1 ≅
      (⟨StripArcs, placedWeb after turned i j, q⟩ : FoamCat P k (Fin 3)) :=
  stripSuccessiveIso after turned i j q 5 ≪≫
    (stripStageObj after turned i j q 6).relabelIso (stripArcEquiv after turned i j) ≪≫
    eqToIso (congrArg (fun W => (⟨StripArcs, W, q⟩ : FoamCat P k (Fin 3)))
      (strip_relabel after turned i j).symm)

/-- In a circle-free resolution the first insertion is also a subdivision. -/
def stripMatchingCylinder (after turned i j : Bool) (q : ℤ)
    (h : hasCircle after turned i j = false) :
    matching (P := P) (k := k) (stripPerm after turned i j, q) ≅
      (⟨StripArcs, placedWeb after turned i j, q⟩ : FoamCat P k (Fin 3)) :=
  (matching (stripPerm after turned i j, q)).subdivisionIso
      (retainedSite (insertionSites after turned i j 0) 0) ≪≫
    eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, q⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after turned i j 1 by simp [stripStage, h]; rfl)) ≪≫
    stripStageCylinder after turned i j q

/-- At the two middle circle vertices the first insertion is the bare circle
used by the integral cup and dotted-cup delooping. -/
def stripCircleCylinder (after turned i j : Bool) (q : ℤ)
    (h : hasCircle after turned i j = true) :
    (matching (P := P) (k := k) (stripPerm after turned i j, q)).circleObject ≅
      (⟨StripArcs, placedWeb after turned i j, q⟩ : FoamCat P k (Fin 3)) :=
  eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, q⟩ : FoamCat P k (Fin 3)))
    (show _ = stripStage after turned i j 1 by simp [stripStage, h]; rfl)) ≪≫
    stripStageCylinder after turned i j q

/-- The original four vertices, expressed in the common crossing order. -/
def placedIndexEquiv (negativeFirst after turned : Bool) : Bool × Bool ≃
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex.X.ι := by
  cases negativeFirst <;> cases after
  all_goals first
    | exact ⟨fun p => ((p.1, p.2), ()), fun p => p.1, fun _ => rfl, fun ⟨_, ()⟩ => rfl⟩
    | exact ⟨fun p => (((), p.1), p.2), fun p => (p.1.2, p.2), fun _ => rfl,
        fun ⟨⟨(), _⟩, _⟩ => rfl⟩

/-- The same placed complex with the dummy index of the front disk removed. -/
def pairedCube (negativeFirst after turned : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.reindex _ (Bool × Bool) (placedIndexEquiv negativeFirst after turned)

/-- The normalized unshifted matching carries the shift of the original vertex. -/
abbrev stripBase (after turned : Bool) (p : Bool × Bool) : FoamCat P k (Fin 3) :=
  matching (stripPerm after turned p.1 p.2, stripDegree p.1 p.2 + (if turned then 1 else 0))

/-- The vertex coordinate family uses two circle summands exactly at the
circle-bearing vertices. Everywhere else it uses one matching summand. -/
def stripFamily (after turned : Bool) (p : Bool × Bool) : Mat_ (FoamCat P k (Fin 3)) :=
  if hasCircle after turned p.1 p.2 then (stripBase after turned p).circlePair
  else (Mat_.embedding _).obj (stripBase after turned p)

/-- The recut of a single vertex followed by the integral circle splitting. -/
def stripFamilyIso (negativeFirst after turned : Bool) (p : Bool × Bool) :
    (Mat_.embedding _).obj ((pairedCube (P := P) (k := k) negativeFirst after turned).X.X p) ≅
      stripFamily after turned p := by
  have hv : placedIndexEquiv (P := P) (k := k) negativeFirst after turned p =
      stripVertex negativeFirst after turned p.1 p.2 := by
    cases negativeFirst <;> cases after <;> rfl
  let X : FoamCat P k (Fin 3) := ⟨StripArcs, placedWeb after turned p.1 p.2,
    stripDegree p.1 p.2 + (if turned then 1 else 0)⟩
  have hx : (pairedCube (P := P) (k := k) negativeFirst after turned).X.X p = X := by
    change ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex.X.X
      (placedIndexEquiv negativeFirst after turned p) = X
    rw [hv]
    exact placed_vertex negativeFirst after turned p.1 p.2
  let e := (Mat_.embedding (FoamCat P k (Fin 3))).mapIso (eqToIso hx)
  by_cases h : hasCircle after turned p.1 p.2 = true
  · exact e ≪≫ (Mat_.embedding _).mapIso
      (stripCircleCylinder after turned p.1 p.2 _ h).symm ≪≫
        (stripBase after turned p).delooping ≪≫ eqToIso (by simp [stripFamily, h])
  · have hf := Bool.eq_false_of_not_eq_true h
    exact e ≪≫ (Mat_.embedding _).mapIso
      (stripMatchingCylinder after turned p.1 p.2 _ hf).symm ≪≫
        eqToIso (by simp [stripFamily, hf])

/-- All actual cube differentials transported through the recut and circle
splitting, retaining the signed crossing order of the original diagram. -/
def recutCube (negativeFirst after turned : Bool) : Cx (FoamCat P k (Fin 3)) :=
  Cx.expand (pairedCube negativeFirst after turned) (stripFamily after turned)
    (stripFamilyIso negativeFirst after turned)

/-- An explicit chain isomorphism from the original placed cube to its
recut and delooped presentation. -/
def recutCubeIso (negativeFirst after turned : Bool) :
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex ≅
      recutCube negativeFirst after turned :=
  let e := (Cx.reindexIso _ _ (placedIndexEquiv (P := P) (k := k)
    negativeFirst after turned)).symm
  let f := Cx.expandIso (pairedCube (P := P) (k := k) negativeFirst after turned)
    (stripFamily after turned) (stripFamilyIso negativeFirst after turned)
  e ≪≫ f

end ExoticS4.Gl2.Tangle.MovieMove.MM15
