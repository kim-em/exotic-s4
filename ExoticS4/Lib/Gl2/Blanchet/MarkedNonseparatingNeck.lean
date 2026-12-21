module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSurfaceReplacement
public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingDotMovement
public import ExoticS4.Lib.Gl2.Blanchet.ClosedEvalCongr

/-!
# Nonseparating neck cutting in marked sewings

The original cut facets and every ordered boundary attachment are
retained. Increasing one input genus increases the genus of its actual
sewn facet by one, with all other original Euler contributions and
interval corrections retained (BHPW (2.7), l.496–498, l.597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open Classical in
/-- Updating one contribution changes only the sum in its actual
component (BHPW l.597–613). -/
theorem sum_fiber_update_add {A B M : Type*} [Fintype A] [AddCommMonoid M] (p : A → B)
    (f : A → M) (a : A) (c : M) (b : B) :
    (∑ x : {x // p x = b}, Function.update f a (f a + c) x.val) =
      (∑ x : {x // p x = b}, f x.val) + if p a = b then c else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x => p x = b)) (by simp),
    ← Finset.sum_subtype (Finset.univ.filter (fun x => p x = b)) (by simp)]
  by_cases ha : p a = b
  · have hm : a ∈ Finset.univ.filter (fun x => p x = b) := by simp [ha]
    rw [Finset.sum_update_of_mem hm, Finset.sdiff_singleton_eq_erase, ite_eq_left ha]
    calc
      _ = (∑ x ∈ (Finset.univ.filter (fun x => p x = b)).erase a, f x) + f a + c := by ac_rfl
      _ = _ := congrArg (· + c) (Finset.sum_erase_add _ _ hm)
  · simp only [ite_eq_right ha, add_zero]
    exact Finset.sum_congr rfl (fun x hx =>
      Function.update_of_ne
        (fun he : x = a => ha ((congrArg p he).symm.trans (Finset.mem_filter.mp hx).2)) _ _)

namespace WebPrefoam

variable {W : BicoloredWeb} (F : WebPrefoam W)

open Classical in
/-- Increase the genus of a specified cut facet. Its component and all
ordered boundary attachments are unchanged (BHPW (2.7), l.496–498). -/
abbrev handleSurfaces (red : Bool) (a : (F.surface red).Component) (r : Bool) :
    FacetSurface ((F.corners r).Boundary F.BindingCircle) :=
  { F.surface r with
    genus := fun b =>
      if he : r = red then Function.update (F.surface red).genus a
        ((F.surface red).genus a + 1) (he ▸ b) else (F.surface r).genus b }

open Classical in
/-- The handle decreases the Euler characteristic of its facet by two
(BHPW (2.7), l.496–498, l.597–613). -/
theorem handleSurfaces_eulerChar (red : Bool) (a : (F.surface red).Component)
    (b : (F.surface red).Component) :
    (F.handleSurfaces red a red).toNilPreFoam.eulerChar b =
      Function.update (F.surface red).toNilPreFoam.eulerChar a
        ((F.surface red).toNilPreFoam.eulerChar a + (-2 : ℤ)) b := by
  have hb : (F.handleSurfaces red a red).boundaryCount b = (F.surface red).boundaryCount b := rfl
  rw [FacetSurface.toNilPreFoam_eulerChar, hb]
  have hg : (F.handleSurfaces red a red).genus b =
      Function.update (F.surface red).genus a ((F.surface red).genus a + 1) b := by
    simp
  rw [hg]
  by_cases he : b = a
  · subst b
    rw [Function.update_self, Function.update_self, FacetSurface.toNilPreFoam_eulerChar]
    omega
  · rw [Function.update_of_ne he, Function.update_of_ne he, FacetSurface.toNilPreFoam_eulerChar]

/-- Change only the genus functions of the cut facets
(BHPW (2.7), l.496–498). -/
abbrev withFacetGenera (g : (r : Bool) → (F.surface r).Component → ℕ) : WebPrefoam W :=
  F.withCutSurfaces (fun r => { F.surface r with genus := g r }) F.dots

/-- Equal cut surfaces and dots define the same replacement
(BHPW l.489–502). -/
theorem withCutSurfaces_congr
    {S T : (r : Bool) → FacetSurface ((F.corners r).Boundary F.BindingCircle)}
    {d : (S false).Component → ℕ} {d' : (T false).Component → ℕ}
    (hS : S = T) (hd : HEq d d') :
    F.withCutSurfaces S d = F.withCutSurfaces T d' := by
  cases hS
  cases hd
  rfl

end WebPrefoam

namespace MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)

/-- There are finitely many ordered sides at each binding (BHPW l.478–487). -/
local instance (priority := high) neckSideFintype (r : Bool) : Fintype (FacetSide r) :=
  Fintype.ofFinite _
/-- The input's marked boundary pieces are finite (BHPW l.616–627). -/
local instance neckLeftFintype (r : Bool) : Fintype
    (Segment F r (D.sewing r).circleLeft (D.sewing r).marksLeft) := Fintype.ofFinite _
/-- The exterior's marked boundary pieces are finite (BHPW l.616–627). -/
local instance neckRightFintype (r : Bool) : Fintype
    (Segment G r (D.sewing r).circleRight (D.sewing r).marksRight) := Fintype.ofFinite _
/-- The actual sewn cut boundary has finitely many circles (BHPW l.616–627). -/
local instance neckOutputFintype (r : Bool) :
    Fintype ((D.outputCorners r).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners r).instFintypeBoundaryOfFinite _

/-- Attach a handle to the specified input facet, and sew at the original
marked boundary (BHPW (2.7), l.496–498, l.616–627). -/
def sewWithLeftHandle (red : Bool) (a : (F.surface red).Component) : WebPrefoam D.outputWeb :=
  D.webPrefoamWithLeft h (F.handleSurfaces red a) F.dots

/-- The original sewn cut boundary is finite (BHPW l.616–627). -/
local instance neckSewnFintype (r : Bool) :
    Fintype (((D.webPrefoam h).corners r).Boundary (D.webPrefoam h).BindingCircle) :=
  ((D.webPrefoam h).corners r).instFintypeBoundaryOfFinite _
/-- The sewn cut boundary after a handle insertion is finite (BHPW l.496–498). -/
local instance neckWithHandleFintype (red : Bool) (a : (F.surface red).Component) (r : Bool) :
    Fintype (((D.sewWithLeftHandle h red a).corners r).Boundary
      (D.sewWithLeftHandle h red a).BindingCircle) :=
  ((D.sewWithLeftHandle h red a).corners r).instFintypeBoundaryOfFinite _

open Classical in
/-- The handle changes the Euler characteristic of just the image facet
by minus two. In particular all original interval corrections remain
on their original facets (BHPW l.496–498, l.597–627). -/
theorem sewnHandle_eulerChar (red : Bool) (a : (F.surface red).Component)
    (K : (D.sewing red).Facet) :
    ((D.sewWithLeftHandle h red a).surface red).toNilPreFoam.eulerChar K =
      ((D.webPrefoam h).surface red).toNilPreFoam.eulerChar K +
        if (D.sewing red).facetClass (.inl a) = K then (-2 : ℤ) else 0 := by
  let : DecidableEq ((F.surface red).Component ⊕ (G.surface red).Component) :=
    fun a b => Classical.propDecidable (a = b)
  let s := D.sewing red
  let S := D.markedLeftSurface (F.handleSurfaces red a) red
  change ((PartialSewing.sew s.leftPiece s.rightPiece S s.rightSurface).reindexBoundary
    (D.outputSewnBoundaryEquiv h red)).toNilPreFoam.eulerChar K = _
  rw [FacetSurface.reindexBoundary_eulerChar, PartialSewing.sew_eulerChar]
  erw [D.webPrefoam_eulerChar h red K]
  have he (b : (F.surface red).Component) :
      S.toNilPreFoam.eulerChar b =
        Function.update (F.surface red).toNilPreFoam.eulerChar a
          ((F.surface red).toNilPreFoam.eulerChar a + (-2 : ℤ)) b :=
    ((F.handleSurfaces red a red).reindexBoundary_eulerChar _ b).trans
      (F.handleSurfaces_eulerChar red a b)
  have hf : Sum.elim S.toNilPreFoam.eulerChar s.rightSurface.toNilPreFoam.eulerChar =
      Function.update
        (Sum.elim (F.surface red).toNilPreFoam.eulerChar
          (G.surface red).toNilPreFoam.eulerChar) (.inl a)
        ((F.surface red).toNilPreFoam.eulerChar a + (-2 : ℤ)) := by
    funext x
    rcases x with b | b
    · simpa only [Sum.elim_inl, Function.update_apply, Sum.inl.injEq] using he b
    · simp only [Sum.elim_inr, Function.update_apply, reduceCtorEq, ite_false]
      exact surface_eulerChar G red s.circleRight s.marksRight b
  unfold PartialSewing.eulerChar PartialSewing.facetSum
  change (∑ x : {x // s.facetClass x = K},
    Sum.elim S.toNilPreFoam.eulerChar s.rightSurface.toNilPreFoam.eulerChar x.val) - _ = _
  rw [hf]
  have hs := sum_fiber_update_add s.facetClass
    (Sum.elim (F.surface red).toNilPreFoam.eulerChar (G.surface red).toNilPreFoam.eulerChar)
    (.inl a) (-2 : ℤ) K
  simp only [Sum.elim_inl] at hs
  have hCount : PartialSewing.intervalCount s.leftPiece s.rightPiece S s.rightSurface K =
      PartialSewing.intervalCount s.leftPiece s.rightPiece s.leftSurface s.rightSurface K := rfl
  calc
    _ = _ := congrArg (· - (PartialSewing.intervalCount s.leftPiece s.rightPiece S
      s.rightSurface K : ℤ)) hs
    _ = _ := by
      rw [hCount]
      exact add_sub_right_comm _ _ _

open Classical in
/-- The handle keeps the original sewn boundary and increases the genus
of exactly the image facet (BHPW (2.7), l.496–498, l.597–627). -/
theorem sewnHandle_genus (red : Bool) (a : (F.surface red).Component) (r : Bool)
    (K : (D.sewing r).Facet) :
    ((D.sewWithLeftHandle h red a).surface r).genus K =
      ((D.webPrefoam h).handleSurfaces red ((D.sewing red).facetClass (.inl a)) r).genus K := by
  by_cases hr : r = red
  · subst r
    let L := (D.sewing red).facetClass (.inl a)
    have he := D.sewnHandle_eulerChar h red a K
    have hb : ((D.sewWithLeftHandle h red a).surface red).boundaryCount K =
        ((D.webPrefoam h).surface red).boundaryCount K := rfl
    rw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar, hb] at he
    have hg : ((D.webPrefoam h).handleSurfaces red L red).genus K =
        Function.update ((D.webPrefoam h).surface red).genus L
          (((D.webPrefoam h).surface red).genus L + 1) K := by simp
    change _ = ((D.webPrefoam h).handleSurfaces red L red).genus K
    rw [hg]
    by_cases hK : L = K
    · rw [show (D.sewing red).facetClass (.inl a) = K from hK, ite_eq_left rfl] at he
      rw [hK, Function.update_self]
      omega
    · rw [ite_eq_right (show ¬ (D.sewing red).facetClass (.inl a) = K from hK)] at he
      rw [Function.update_of_ne (Ne.symm hK)]
      omega
  · have hg : (F.handleSurfaces red a r).genus = (F.surface r).genus := by
      funext b
      simp [hr]
    have hh : ((D.webPrefoam h).handleSurfaces red
        ((D.sewing red).facetClass (.inl a)) r).genus K =
          ((D.webPrefoam h).surface r).genus K := by simp [hr]
    rw [hh]
    let s := D.sewing r
    exact congrArg (fun g => (PartialSewing.sew s.leftPiece s.rightPiece
      { s.leftSurface with genus := g } s.rightSurface).genus K) hg

/-- Sewing after the handle insertion gives the original sewing with a
handle on the image facet (BHPW l.496–498, l.597–627). -/
theorem sewWithLeftHandle_eq (red : Bool) (a : (F.surface red).Component) :
    D.sewWithLeftHandle h red a = (D.webPrefoam h).withCutSurfaces
      ((D.webPrefoam h).handleSurfaces red ((D.sewing red).facetClass (.inl a)))
      (D.webPrefoam h).dots :=
  congrArg (D.webPrefoam h).withFacetGenera
    (funext (fun r => funext (D.sewnHandle_genus h red a r)))

variable (R : Type*) [CommRing R]

private abbrev sewnSelf : (D.webPrefoam h).CompatiblePrefoam :=
  ⟨D.webPrefoam h, fun _ _ => rfl⟩

/-- The red local neck-cutting combination inside the original marked
exterior (BHPW (2.7), l.496–498, l.616–627). -/
def contextualRedHandleRelation (a : (F.surface true).Component) :
    (D.webPrefoam h).WebCombinations R :=
  Finsupp.single ⟨D.sewWithLeftHandle h true a, fun _ _ => rfl⟩ 1 +
    Finsupp.single ⟨D.webPrefoam h, fun _ _ => rfl⟩ 1

/-- The blue local neck-cutting combination inside the original marked
exterior (BHPW (2.7), l.496–498, l.616–627). -/
def contextualBlueHandleRelation (a : (F.surface false).Component) :
    (D.webPrefoam h).WebCombinations R :=
  Finsupp.single ⟨D.sewWithLeftHandle h false a, fun _ _ => rfl⟩ 1 -
    (2 : Coeff R) • Finsupp.single
      ⟨D.sewWithLeftDots h ((F.surface false).addDot F.dots a), fun _ _ => rfl⟩ 1 +
    (MvPolynomial.X 0 : Coeff R) • Finsupp.single ⟨D.webPrefoam h, fun _ _ => rfl⟩ 1

open Classical in
/-- The sewn red combination is the established whole-boundary handle
relation on the actual image facet (BHPW l.496–498, l.616–627). -/
theorem contextualRedHandleRelation_eq (a : (F.surface true).Component) :
    D.contextualRedHandleRelation h R a =
      (D.webPrefoam h).redHandleRelation R ⟨D.webPrefoam h, fun _ _ => rfl⟩
        ((D.sewing true).facetClass (.inl a))
        (((D.webPrefoam h).surface true).genus ((D.sewing true).facetClass (.inl a))) := by
  let P := D.webPrefoam h
  let L := (D.sewing true).facetClass (.inl a)
  let U := (P.withRedFacetGenus (sewnSelf D h) L ((P.surface true).genus L + 1)).val
  let U₀ := (P.withRedFacetGenus (sewnSelf D h) L ((P.surface true).genus L)).val
  have hg : P.handleSurfaces true L = U.surface := by
    funext r
    cases r <;> rfl
  have hg₀ : P.surface = U₀.surface := by
    funext r
    cases r
    · rfl
    · have hgen := Function.update_eq_self L (P.surface true).genus
      exact congrArg (fun g => { P.surface true with genus := g }) hgen.symm
  have he : D.sewWithLeftHandle h true a = U :=
    (D.sewWithLeftHandle_eq h true a).trans
      (P.withCutSurfaces_congr hg (HEq.rfl))
  have h0 : P = U₀ :=
    P.withCutSurfaces_congr hg₀ (HEq.rfl)
  have hs : (⟨D.sewWithLeftHandle h true a, fun _ _ => rfl⟩ : P.CompatiblePrefoam) =
      P.withRedFacetGenus (sewnSelf D h) L ((P.surface true).genus L + 1) := Subtype.ext he
  have hh : sewnSelf D h = P.withRedFacetGenus (sewnSelf D h) L ((P.surface true).genus L) :=
    Subtype.ext h0
  exact congrArg₂ (· + ·) (congrArg (Finsupp.single · (1 : Coeff R)) hs)
    (congrArg (Finsupp.single · (1 : Coeff R)) hh)

/-- Contextual red nonseparating neck cutting descends in both
pairing arguments (BHPW (2.7), l.496–498, l.616–627, l.728–747). -/
theorem contextualRedHandleRelation_mem_radicals (a : (F.surface true).Component) :
    D.contextualRedHandleRelation h R a ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R := by
  rw [D.contextualRedHandleRelation_eq h R a]
  exact ⟨(D.webPrefoam h).redHandleRelation_mem_webRadical R _ _ _,
    (D.webPrefoam h).redHandleRelation_mem_webClosingRadical R _ _ _⟩

open Classical in
/-- The sewn blue combination is the established whole-boundary handle
relation on the actual image facet (BHPW l.496–498, l.616–627). -/
theorem contextualBlueHandleRelation_eq (a : (F.surface false).Component) :
    D.contextualBlueHandleRelation h R a =
      (D.webPrefoam h).blueHandleRelation R ⟨D.webPrefoam h, fun _ _ => rfl⟩
        ((D.sewing false).facetClass (.inl a))
        (((D.webPrefoam h).surface false).genus ((D.sewing false).facetClass (.inl a)))
        ((D.webPrefoam h).dots ((D.sewing false).facetClass (.inl a))) := by
  let P := D.webPrefoam h
  let L := (D.sewing false).facetClass (.inl a)
  let g := (P.surface false).genus L
  let d := P.dots L
  let U := P.withBlueFacetGenusDots (sewnSelf D h) L (g + 1) d
  let U₀ := P.withBlueFacetGenusDots (sewnSelf D h) L g d
  let U₁ := P.withBlueFacetGenusDots (sewnSelf D h) L g (d + 1)
  have hd : P.dots = U.val.dots := (Function.update_eq_self L P.dots).symm
  have hs : P.handleSurfaces false L = U.val.surface := by
    funext r
    cases r <;> rfl
  have hs₀ : P.surface = U₀.val.surface := by
    funext r
    cases r
    · have hgen := Function.update_eq_self L (P.surface false).genus
      exact congrArg (fun g => { P.surface false with genus := g }) hgen.symm
    · rfl
  have hu : (⟨D.sewWithLeftHandle h false a, fun _ _ => rfl⟩ : P.CompatiblePrefoam) = U :=
    Subtype.ext ((D.sewWithLeftHandle_eq h false a).trans
      (P.withCutSurfaces_congr hs (heq_of_eq hd)))
  have hu₀ : sewnSelf D h = U₀ :=
    Subtype.ext (P.withCutSurfaces_congr hs₀ (heq_of_eq hd))
  have hu₁ : (⟨D.sewWithLeftDots h ((F.surface false).addDot F.dots a), fun _ _ => rfl⟩ :
      P.CompatiblePrefoam) = U₁ :=
    Subtype.ext ((D.sewWithLeftDots_addDot h F.dots a).trans
      (P.withCutSurfaces_congr hs₀ (HEq.rfl)))
  let single := fun x : P.CompatiblePrefoam => Finsupp.single x (1 : Coeff R)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (congrArg single hu) (congrArg (fun x => (2 : Coeff R) • single x) hu₁))
    (congrArg (fun x => (MvPolynomial.X 0 : Coeff R) • single x) hu₀)

/-- Contextual blue nonseparating neck cutting descends in both
pairing arguments (BHPW (2.7), l.496–498, l.616–627, l.728–747). -/
theorem contextualBlueHandleRelation_mem_radicals (a : (F.surface false).Component) :
    D.contextualBlueHandleRelation h R a ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R := by
  rw [D.contextualBlueHandleRelation_eq h R a]
  exact ⟨(D.webPrefoam h).blueHandleRelation_mem_webRadical R _ _ _ _,
    (D.webPrefoam h).blueHandleRelation_mem_webClosingRadical R _ _ _ _⟩

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
