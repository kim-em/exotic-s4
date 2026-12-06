module

public import ExoticS4.Lib.Gl2.Tangle.OutsideBraidHom
public import ExoticS4.Lib.Gl2.Tangle.MatchingTransfer
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Strict.SlideMarkedPrefix

/-!
# Marked Lee squares in the signed slide prefix

Read both composites of a slide square as the actual degree-preserving chain
maps after shifting the endpoint by the quantum degree of its input arrow.
The marked Lee homotopy detects their equality after the matching recut.
The resulting linear prefix retains the independently supplied signed
object maps, F l.1346–1354 and 1384–1394.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory DGCat Strict Strict.EndpointBar

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {E : Type} {P : Pigments R} {C : DGCat k} {I : Type}
  {F : I → Cx (FoamCat P k E)} {U V : DGFunctor C (FoamCat.dgCatOn F)}

namespace FoamCat

variable {K L : Cx (FoamCat P k E)}

/-- A homogeneous dg arrow has a matrix in its own quantum summand. -/
theorem exists_homogeneous_matrix (q : ℤ) {x : (homComplex (k := k) K L).V}
    (hx : x ∈ (homComplex K L).deg 0 q) :
    ∃ m ∈ Cx.homPart (k := k) K ((shiftCx q).obj L) 0, homIncl K L q m = x :=
  hom_deg_le K L 0 q (fun _ hm => Submodule.mem_map_of_mem hm) hx

/-- Read a closed homogeneous foam dg arrow in the ordinary chain Hom
into the shifted target (F l.1346–1354). -/
def chainMapOfClosed (q : ℤ) {x : (homComplex (k := k) K L).V}
    (hx : x ∈ (homComplex K L).deg 0 q) (hd : (homComplex K L).d x = 0) :
    K ⟶ (shiftCx q).obj L := by
  let m := (exists_homogeneous_matrix q hx).choose
  have hm := (exists_homogeneous_matrix q hx).choose_spec.1
  have hinc := (exists_homogeneous_matrix q hx).choose_spec.2
  have hzero : homIncl K L q ((homComplexQ K L q).d m) = 0 :=
    (hom_d_incl K L q m).symm.trans ((congrArg (homComplex K L).d hinc).trans hd)
  let project := DirectSum.component k ℤ (fun j => (homComplexQ K L j).V) q
  have hproject : ∀ y, project (homIncl K L q y) = y :=
    @DirectSum.component.lof_self k _ ℤ (fun j => (homComplexQ K L j).V) _ _
      (fun a b => Classical.propDecidable (a = b)) q
  have hdm : (homComplexQ K L q).d m = 0 :=
    (hproject _).symm.trans ((congrArg project hzero).trans (map_zero project))
  exact ⟨m, hm, (Cx.homDifferential_zero_iff m hm).mp hdm⟩

/-- The shifted chain reading re-includes to the original dg arrow. -/
theorem homIncl_chainMapOfClosed (q : ℤ) {x : (homComplex (k := k) K L).V}
    (hx : x ∈ (homComplex K L).deg 0 q) (hd : (homComplex K L).d x = 0) :
    homIncl K L q (chainMapOfClosed q hx hd).f = x :=
  (exists_homogeneous_matrix q hx).choose_spec.2

/-- Include the independently signed foam movie on each object in the actual
all-quantum Hom complexes (F l.1346–1350). -/
def signedObjectSlide
    (movie : ∀ a, F (U.obj a) ⟶ (shiftCx 0).obj (F (V.obj a))) : SignedObjectSlide U V where
  component a := homIncl _ _ 0 (movie a).f
  degree a := homIncl_deg 0 (movie a)
  closed a := homIncl_closed 0 (movie a)

end FoamCat

namespace MatchingModel

variable {S : Type} [CommRing S] [Algebra k S] [Invertible (2 : S)] [Fintype E] [DecidableEq E]

variable (φ : R →ₐ[k] S) (hT : Transcendental k P.teeVal)
  (hLee : φ P.teeVal = 1) (hScalar : Function.Injective (algebraMap k S))

/-- The Lee comparison of the two actual signed composites on every homogeneous input
(F l.1351–1354). The quantum grading is absorbed into the target before evaluation. -/
def HasMarkedLeeSquares (hC : C.IsLinear)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a))) : Prop :=
  ∀ a b q (f : (C.Hom a b).V) (hf : f ∈ (C.Hom a b).deg 0 q),
    let s := FoamCat.signedObjectSlide movie
    let l := FoamCat.chainMapOfClosed q (s.moveThenMap_deg hf) (s.moveThenMap_closed hC a b f)
    let r := FoamCat.chainMapOfClosed q (s.mapThenMove_deg hf) (s.mapThenMove_closed hC a b f)
    let lee := Cx.map (FoamCat.readSpecialization P φ)
    Cx.Homotopic (lee.map l) (lee.map r)

omit [Fintype E] [DecidableEq E] in
/-- Signed placements in a common evaluator chart provide the marked Lee square
once its two prescribed reference maps are compared (F l.1272–1306, 1351–1354). -/
theorem HasMarkedLeeSquares.ofSignedReferences (hC : C.IsLinear)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (compare : ∀ a b q (f : (C.Hom a b).V) (hf : f ∈ (C.Hom a b).deg 0 q),
      let s := FoamCat.signedObjectSlide movie
      let l := FoamCat.chainMapOfClosed q (s.moveThenMap_deg hf) (s.moveThenMap_closed hC a b f)
      let r := FoamCat.chainMapOfClosed q (s.mapThenMove_deg hf) (s.mapThenMove_closed hC a b f)
      let lee := Cx.map (FoamCat.readSpecialization P φ)
      ∃ (K' L' : Cx (SupportedCat (P.map φ.toRingHom) k E))
        (source : lee.obj (F (U.obj a)) ≅ K')
        (target : lee.obj ((FoamCat.shiftCx q).obj (F (V.obj b))) ≅ L')
        (refLeft refRight : K' ⟶ L'),
        Movie.SignedEvaluatorComparison source target (lee.map l) (lee.map r)
          refLeft refRight Cx.Homotopic ∧ Cx.Homotopic refLeft refRight) :
    HasMarkedLeeSquares φ hC movie :=
  fun a b q f hf =>
    let ⟨_, _, _, _, _, _, placed, refs⟩ := compare a b q f hf
    placed.homotopic refs

/-- Construct the normalized signed prefix from the actual signed object maps
and Lee homotopies for their two composites. The common-braid comparison and
matching recut furnish the displayed endpoint equivalences. No choice of a
homotopy on individual source arrows is needed (F l.1346–1354). -/
def signedPrefixOfLee (hC : C.IsLinear) (Q : QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (leftReduction : ∀ a, Cx.HEquiv (F (U.obj a)) (Cx.single (obj P (leftMatch a) (leftShift a)) 0))
    (rightReduction : ∀ b q, Cx.HEquiv ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (Cx.single (obj P (rightMatch b) (rightShift b + q)) 0))
    (marked : HasMarkedLeeSquares φ hC movie) : SignedMoviePrefix U V := by
  let s := FoamCat.signedObjectSlide movie
  refine s.toSignedMoviePrefix hC Q fun a b q f hf => ?_
  let l := FoamCat.chainMapOfClosed q (s.moveThenMap_deg hf) (s.moveThenMap_closed hC a b f)
  let r := FoamCat.chainMapOfClosed q (s.mapThenMove_deg hf) (s.mapThenMove_closed hC a b f)
  have h := homotopic_of_lee P φ hT hLee hScalar (leftMatch a) (rightMatch b)
    (leftShift a) (rightShift b + q) (leftReduction a) (rightReduction b q) l r (marked a b q f hf)
  obtain ⟨H, _, hH⟩ := (Cx.homotopic_iff_boundary (k := k) l r).mp h
  let fromObj := F (U.obj a)
  let toObj := F (V.obj b)
  have hBoundary : (FoamCat.homComplex fromObj toObj).d (FoamCat.homIncl fromObj toObj q H) =
      s.moveThenMap a b f - s.mapThenMove a b f := calc
    _ = FoamCat.homIncl fromObj toObj q ((FoamCat.homComplexQ fromObj toObj q).d H) :=
      FoamCat.hom_d_incl fromObj toObj q H
    _ = FoamCat.homIncl fromObj toObj q (l.f - r.f) :=
      congrArg (FoamCat.homIncl fromObj toObj q) hH
    _ = _ := (map_sub _ _ _).trans (congrArg₂ (· - ·)
      (FoamCat.homIncl_chainMapOfClosed q _ _) (FoamCat.homIncl_chainMapOfClosed q _ _))
  let proj := (Q.retract a b).project
  let z := FoamCat.homIncl fromObj toObj q H
  have hzero : proj.f ((FoamCat.homComplex fromObj toObj).d z) = 0 :=
    (proj.comm_apply z).trans (LinearMap.congr_fun (Q.model_d_eq_zero a b) _)
  exact sub_eq_zero.mp ((map_sub proj.f _ _).symm.trans
    ((congrArg proj.f hBoundary).symm.trans hzero))

/-- A presented outside-braid cancellation with its actual chain-complex endpoint
and final matching recut (F l.1346–1350). -/
structure PlacedMatchingReduction (K : Cx (FoamCat P k E)) (a : Arc P k E) (q : ℤ) where
  /-- The actual diagram before the cancellations. -/
  diagram : Diagram P k E
  realizes : diagram.complex = K
  /-- The placed Reidemeister clips and exact recuts to the shifted matching. -/
  reduction : BraidReduction diagram (.flat (obj P a q))

/-- Evaluate the actual clips at the chosen outside-braid diagram. -/
def PlacedMatchingReduction.equiv {K : Cx (FoamCat P k E)} {a : Arc P k E} {q : ℤ}
    (B : PlacedMatchingReduction K a q) : Cx.HEquiv K (Cx.single (obj P a q) 0) :=
  B.realizes ▸ B.reduction.equiv

/-- F l.1346–1354. Use the presented framed diagrams and matching recuts as the
endpoints of the marked Lee comparison, and retain the supplied signed object movie. -/
def signedPrefixOfPlacedLee (hC : C.IsLinear) (Q : QTransferData U V)
    (movie : ∀ a, F (U.obj a) ⟶ (FoamCat.shiftCx 0).obj (F (V.obj a)))
    (leftMatch rightMatch : C.Obj → Arc P k E) (leftShift rightShift : C.Obj → ℤ)
    (left : ∀ a, PlacedMatchingReduction (F (U.obj a)) (leftMatch a) (leftShift a))
    (right : ∀ b q, PlacedMatchingReduction ((FoamCat.shiftCx q).obj (F (V.obj b)))
      (rightMatch b) (rightShift b + q))
    (marked : HasMarkedLeeSquares φ hC movie) : SignedMoviePrefix U V :=
  signedPrefixOfLee φ hT hLee hScalar hC Q movie leftMatch rightMatch leftShift rightShift
    (fun a => (left a).equiv) (fun b q => (right b q).equiv) marked

end MatchingModel

end ExoticS4.Gl2.Tangle
