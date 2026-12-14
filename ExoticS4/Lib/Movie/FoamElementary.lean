module

public import ExoticS4.Lib.Gl2.Blanchet.ThetaPrefoam
public import ExoticS4.Lib.Gl2.Blanchet.WebPrefoamReverse

/-!
# Elementary cut surfaces for foam presentations

These are explicit abstract pieces, rather than topological invariants
assigned to arbitrary embedded surfaces. A rounded product of a blue arc
is a disk, and a product of a blue circle is an annulus. Closed blue births,
deaths and saddles have respectively one, one and three regular boundary
circles. The interval-binding piece is `ThetaPrefoam.foam`, with its two
ordered blue disks and red disk (BHPW Figure 1, l.458–487, l.597–627).

This file supplies cut surfaces for a sewing presentation. It does not
supply their planar source and target markings or an embedded movie.
Those markings are needed for the cylinder comparison in BHPW Lemma 3.8,
l.1007–1038, and cannot be inferred from a rounded abstract boundary.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamElementary

open ExoticS4.Gl2.Blanchet

/-- The blue rounded boundary with the indicated circle labels
(BHPW (2.19), l.616–620). -/
abbrev blueWeb (B : Type) [Finite B] := BicoloredWeb.circles B Empty

/-- A regular blue boundary label, after removing the empty binding and
corner summands (BHPW l.458–487, 616–620). -/
def blueBoundaryEquiv (B : Type) [Finite B] :
    (FacetCorners.circles B Empty false).Boundary Empty ≃ B where
  toFun := Sum.elim (fun b => b.1.elim)
    (Sum.elim (fun c => match c with
      | ⟨.inl b, _⟩ => b
      | ⟨.inr e, _⟩ => e.elim) isEmptyElim)
  invFun b := .inr (.inl ⟨.inl b, rfl⟩)
  left_inv := by
    rintro (⟨e, _⟩ | (⟨(b | e), _⟩ | c)) <;>
      first | exact e.elim | exact isEmptyElim c | rfl
  right_inv _ := rfl

/-- No red boundary occurs on a purely blue elementary surface
(BHPW l.458–487, 616–620). -/
def redBoundaryEquiv (B : Type) [Finite B] :
    (FacetCorners.circles B Empty true).Boundary Empty ≃ Empty where
  toFun := Sum.elim (fun b => b.1.elim)
    (Sum.elim (fun c => match c with
      | ⟨.inl _, h⟩ => Bool.noConfusion h
      | ⟨.inr e, _⟩ => e.elim) isEmptyElim)
  invFun := Empty.elim
  left_inv := by
    rintro (⟨e, _⟩ | (⟨(b | e), h⟩ | c)) <;>
      first | exact e.elim | exact isEmptyElim c | exact Bool.noConfusion h
  right_inv e := e.elim

/-- Include a specified blue cut surface as a prefoam, with no red
facets and no bindings (BHPW l.458–487, 730–747). -/
def bluePrefoam {B : Type} [Fintype B] (S : FacetSurface B)
    (dots : S.Component → ℕ) : WebPrefoam (blueWeb B) where
  intervals := FacetCorners.circlesIntervals B Empty
  BindingCircle := Empty
  corners := FacetCorners.circles B Empty
  surface red := match red with
    | false => S.reindexBoundary (blueBoundaryEquiv B)
    | true =>
      { Component := Empty
        genus := Empty.elim
        boundary := redBoundaryEquiv B }
  dots := dots

/-- The explicit blue cut-surface construction retains its boundary
attachments (BHPW l.458–487, 730–747). -/
@[simp] theorem bluePrefoam_boundary {B : Type} [Fintype B] (S : FacetSurface B)
    (dots : S.Component → ℕ) (b : B) :
    ((bluePrefoam S dots).surface false).boundary (.inr (.inl ⟨.inl b, rfl⟩)) =
      S.boundary b := rfl

/-- Boundary reindexing preserves the number of boundary circles on
each specified blue facet (BHPW l.458–487, 730–747). -/
theorem bluePrefoam_boundaryCount {B : Type} [Fintype B] (S : FacetSurface B)
    (dots : S.Component → ℕ) (K : S.Component) :
    ((bluePrefoam S dots).surface false).boundaryCount K = S.boundaryCount K :=
  S.reindexBoundary_boundaryCount (blueBoundaryEquiv B) K

/-- The Euler characteristic of each original blue facet is retained
(BHPW (2.11), l.525–530). -/
theorem bluePrefoam_eulerChar {B : Type} [Fintype B] (S : FacetSurface B)
    (dots : S.Component → ℕ) (K : S.Component) :
    ((bluePrefoam S dots).surface false).toNilPreFoam.eulerChar K =
      S.toNilPreFoam.eulerChar K :=
  S.reindexBoundary_eulerChar (blueBoundaryEquiv B) K

/-- The rounded boundary circles of a blue product: one for each arc
rectangle and two for each circle annulus (BHPW l.597–620). -/
abbrev ProductBoundary (m n : ℕ) := Fin m ⊕ (Fin n × Bool)

/-- Product facets are disks and annuli of genus zero. Their actual
boundary incidence distinguishes arc rectangles from circle products
(BHPW l.597–620). -/
def productSurface (m n : ℕ) : FacetSurface (ProductBoundary m n) where
  Component := Fin m ⊕ Fin n
  genus _ := 0
  boundary := Sum.map id Prod.fst

/-- Each arc rectangle has one rounded boundary circle
(BHPW (2.19), l.616–620). -/
def productArcBoundary (m n : ℕ) (i : Fin m) :
    {b // (productSurface m n).boundary b = .inl i} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.inl i, rfl⟩
  left_inv := by
    rintro ⟨b | b, h⟩ <;>
      simp only [productSurface, Sum.map_inl, Sum.map_inr, id_eq] at h <;> cases h; rfl
  right_inv _ := rfl

/-- Each circle product has its two distinct end circles
(BHPW l.597–620). -/
def productCircleBoundary (m n : ℕ) (i : Fin n) :
    {b // (productSurface m n).boundary b = .inr i} ≃ Bool where
  toFun := fun ⟨b, h⟩ => match b, h with
    | .inl _, h => False.elim (Sum.inl_ne_inr h)
    | .inr b, _ => b.2
  invFun b := ⟨.inr (i, b), rfl⟩
  left_inv := by
    rintro ⟨b | ⟨j, b⟩, h⟩ <;>
      simp only [productSurface, Sum.map_inl, Sum.map_inr, id_eq] at h <;> cases h; rfl
  right_inv _ := rfl

/-- Arc products have disk topological type, with one boundary circle
(BHPW l.597–620). -/
@[simp] theorem productSurface_arc_boundaryCount (m n : ℕ) (i : Fin m) :
    (productSurface m n).boundaryCount (.inl i) = 1 := by
  exact (Nat.card_congr (productArcBoundary m n i)).trans (by simp)

/-- Circle products have annulus topological type, with two boundary
circles (BHPW l.597–620). -/
@[simp] theorem productSurface_circle_boundaryCount (m n : ℕ) (i : Fin n) :
    (productSurface m n).boundaryCount (.inr i) = 2 := by
  exact (Nat.card_congr (productCircleBoundary m n i)).trans (by simp)

/-- A blue product prefoam, whose rectangles and annuli are prescribed
by construction (BHPW l.597–620). -/
def product (m n : ℕ) : WebPrefoam (blueWeb (ProductBoundary m n)) :=
  bluePrefoam (productSurface m n) (fun _ => 0)

/-- The rounded arc product has Euler characteristic one
(BHPW (2.18)–(2.19), l.608–620). -/
@[simp] theorem product_arc_eulerChar (m n : ℕ) (i : Fin m) :
    ((product m n).surface false).toNilPreFoam.eulerChar (.inl i) = 1 := by
  rw [show ((product m n).surface false).toNilPreFoam.eulerChar (.inl i) =
    (productSurface m n).toNilPreFoam.eulerChar (.inl i) from
      bluePrefoam_eulerChar (productSurface m n) (fun _ => 0) (.inl i),
    FacetSurface.toNilPreFoam_eulerChar, productSurface_arc_boundaryCount]
  rfl

/-- The circle product has Euler characteristic zero
(BHPW (2.18)–(2.19), l.608–620). -/
@[simp] theorem product_circle_eulerChar (m n : ℕ) (i : Fin n) :
    ((product m n).surface false).toNilPreFoam.eulerChar (.inr i) = 0 := by
  rw [show ((product m n).surface false).toNilPreFoam.eulerChar (.inr i) =
    (productSurface m n).toNilPreFoam.eulerChar (.inr i) from
      bluePrefoam_eulerChar (productSurface m n) (fun _ => 0) (.inr i),
    FacetSurface.toNilPreFoam_eulerChar, productSurface_circle_boundaryCount]
  rfl

/-- The Euler characteristic of the entire blue product is the number
of arc rectangles; circle annuli contribute zero
(BHPW (2.18)–(2.19), l.608–620). -/
theorem product_total_eulerChar (m n : ℕ) :
    (∑ K : Fin m ⊕ Fin n, ((product m n).surface false).toNilPreFoam.eulerChar K) =
      (m : ℤ) := by
  simp [Fintype.sum_sum_type]

/-- The product identity has degree zero with the boundary shift in
BHPW (2.18), l.608–615: there are `2*m` blue endpoints and no dots. -/
theorem product_degree (m n : ℕ) :
    -(∑ K : Fin m ⊕ Fin n, ((product m n).surface false).toNilPreFoam.eulerChar K) +
      2 * (∑ K : Fin m ⊕ Fin n, ((product m n).dots K : ℤ)) + m = 0 := by
  rw [product_total_eulerChar]
  simp [product, bluePrefoam]

/-- A connected genus-zero blue piece with its prescribed external
circle labels. For one, two and three circles this is respectively a
disk, annulus and pair of pants (BHPW l.458–487, 597–620). -/
def planar (b : ℕ) : WebPrefoam (blueWeb (Fin b)) :=
  bluePrefoam (FacetSurface.connected (Fin b) 0) (fun _ => 0)

/-- The connected planar piece has exactly the prescribed number of
boundary circles (BHPW l.458–487, 597–620). -/
@[simp] theorem planar_boundaryCount (b : ℕ) (K : ((planar b).surface false).Component) :
    ((planar b).surface false).boundaryCount K = b := by
  rw [show ((planar b).surface false).boundaryCount K =
    (FacetSurface.connected (Fin b) 0).boundaryCount K from
      bluePrefoam_boundaryCount (FacetSurface.connected (Fin b) 0) (fun _ => 0) K]
  cases K; simp [FacetSurface.boundaryCount, FacetSurface.connected]

/-- Its Euler characteristic is `2-b`, including the closed sphere
case (BHPW (2.11), l.525–530). -/
@[simp] theorem planar_eulerChar (b : ℕ) (K : ((planar b).surface false).Component) :
    ((planar b).surface false).toNilPreFoam.eulerChar K = 2 - (b : ℤ) := by
  rw [FacetSurface.toNilPreFoam_eulerChar, planar_boundaryCount,
    show ((planar b).surface false).genus K = 0 from rfl]; omega

end ExoticS4.Movie.FoamElementary
