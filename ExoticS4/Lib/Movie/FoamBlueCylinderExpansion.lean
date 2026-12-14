module

public import ExoticS4.Lib.Movie.FoamElementary
public import ExoticS4.Lib.Gl2.Blanchet.WebSurfaceReduction

/-!
# The one-circle cylinder expansion

Cutting the separating blue neck gives the two cup-cap terms with
complementary dot decorations. The dot on the cap is the negative
dual dot, so the correction is minus (h) times the undotted pair
(BHPW (2.7), (2.12), l.494–498, 532–548, and (3.4), l.1018–1038).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

open SeparatingNeck

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- A separating blue neck is the sum of the two complementary dot
terms, using the negative dual dot on the first cut facet
(BHPW (2.7), (2.12), l.494–498, 532–548). -/
theorem surfaceClass_blueSeparatingNeck (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.surfaceClass R (P.blueNeckJoined F v g d b) =
      P.surfaceClass R (P.blueNeckCut F g (addDot d (some v)) b) +
        (P.surfaceClass R (P.blueNeckCut F g (addDot d none) b) -
          (MvPolynomial.X 0 : Coeff R) • P.surfaceClass R (P.blueNeckCut F g d b)) := by
  have hmem : P.blueSeparatingRelation R F v g d b ∈ P.surfaceRelations R :=
    ((le_sup_right :
      P.separatingRelations R ≤ P.facetRelations R ⊔ P.separatingRelations R).trans le_sup_left)
      (Submodule.subset_span (SeparatingRelation.blue (R := R) F v g d b))
  have h := (Submodule.Quotient.mk_eq_zero (P.surfaceRelations R)).mpr hmem
  simp only [blueSeparatingRelation, ← Submodule.mkQ_apply, map_sub, map_add, map_smul] at h
  have hadd (a b c d : P.SurfaceQuotient R) : a - (c + (b - d)) = a - b - c + d := by
    abel
  apply sub_eq_zero.mp
  rw [hadd]
  exact h

end ExoticS4.Gl2.Blanchet.WebPrefoam

namespace ExoticS4.Movie.FoamBlueCylinder

open ExoticS4.Gl2.Blanchet
open ExoticS4.Gl2.Blanchet.SeparatingNeck

/-- The rounded boundary of the blue annulus has a bottom and a top
circle (BHPW l.995–1005). -/
abbrev prefoam := FoamElementary.product 0 1

/-- The bottom circle belongs to the cap disk and the top circle to the
cup disk after cutting the neck (BHPW (3.4), l.1018–1027). -/
def cutAttachment :
    (prefoam.corners false).Boundary prefoam.BindingCircle → Option Unit :=
  fun b =>
    match FoamElementary.blueBoundaryEquiv _ b with
    | .inl i => Fin.elim0 i
    | .inr (_, top) => if top then some () else none

/-- The undotted blue annulus with its original two labeled circles
(BHPW l.995–1005). -/
def cylinder : prefoam.CompatiblePrefoam :=
  prefoam.blueNeckJoined ⟨prefoam, fun _ _ => rfl⟩ () (fun _ => 0) (fun _ => 0) cutAttachment

/-- The capped-off components after cutting the annulus
(BHPW (3.4), l.1018–1027). -/
def disks (cap cup : ℕ) : prefoam.CompatiblePrefoam :=
  prefoam.blueNeckCut ⟨prefoam, fun _ _ => rfl⟩ (fun _ => 0)
    (fun a => a.elim cap (fun _ => cup)) cutAttachment

/-- The blue cylinder is a single genus-zero facet (BHPW l.995–1005). -/
@[simp] theorem cylinder_genus (a : Unit) : (cylinder.val.surface false).genus a = 0 := by
  change joinNat () (fun _ => 0) a = 0
  simp [joinNat]

/-- Cutting and rejoining uses the same unique annulus component as the
one-circle product presentation (BHPW l.995–1005). -/
def productComponent : Unit ≃ (prefoam.surface false).Component where
  toFun _ := .inr 0
  invFun _ := ()
  left_inv a := by cases a; rfl
  right_inv := by
    rintro (a | b)
    · exact Fin.elim0 a
    · exact congrArg Sum.inr (Subsingleton.elim _ b)

/-- Both circle labels still attach to the corresponding component of
the original product presentation (BHPW l.995–1005). -/
theorem productComponent_boundary
    (b : (prefoam.corners false).Boundary prefoam.BindingCircle) :
    productComponent ((cylinder.val.surface false).boundary b) =
      (prefoam.surface false).boundary b := by
  let a := (prefoam.surface false).boundary b
  exact (congrArg productComponent
    (show (cylinder.val.surface false).boundary b = productComponent.symm a from
      Subsingleton.elim (α := Unit) _ _)).trans (productComponent.apply_symm_apply a)

theorem cylinder_dots (a : Unit) : cylinder.val.dots a = 0 := by
  change joinNat () (fun _ => 0) a = 0
  simp [joinNat]

/-- Cutting the neck retains the bottom and top circles on separate
genus-zero disks (BHPW (2.7), (3.4), l.494–498, 1018–1027). -/
theorem disks_boundary (cap cup : ℕ) (top : Bool) :
    ((disks cap cup).val.surface false).boundary (.inr (.inl ⟨.inl (.inr (0, top)), rfl⟩)) =
      if top then some () else none := rfl

variable (R : Type*) [CommRing R]

/-- The one-loop instance of the cylinder resolution, in the quotient
by the explicit abstract surface relations (BHPW (3.4), l.1018–1038).
For a blue circle the comparison cylinder has sign one. -/
theorem cylinder_expansion :
    prefoam.surfaceClass R cylinder =
      prefoam.surfaceClass R (disks 0 1) +
        (prefoam.surfaceClass R (disks 1 0) -
          (MvPolynomial.X 0 : Coeff R) • prefoam.surfaceClass R (disks 0 0)) := by
  have h0 : (fun a : Option Unit => a.elim 0 (fun _ => 0)) = fun _ => 0 := by
    funext a
    cases a <;> rfl
  have h1 : (fun a : Option Unit => a.elim 0 (fun _ => 1)) = addDot (fun _ => 0) (some ()) := by
    funext a
    rcases a with _ | ⟨⟩ <;> simp [addDot]
  have h2 : (fun a : Option Unit => a.elim 1 (fun _ => 0)) = addDot (fun _ => 0) none := by
    funext a
    cases a <;> simp [addDot]
  simpa only [cylinder, disks, h0, h1, h2] using
    prefoam.surfaceClass_blueSeparatingNeck R ⟨prefoam, fun _ _ => rfl⟩ ()
      (fun _ => 0) (fun _ => 0) cutAttachment

end ExoticS4.Movie.FoamBlueCylinder
