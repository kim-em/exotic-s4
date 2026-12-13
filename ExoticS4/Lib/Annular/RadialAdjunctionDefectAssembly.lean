module

public import ExoticS4.Lib.Annular.RadialClosure
public import ExoticS4.Lib.Annular.RadialClosureDG
public import ExoticS4.Lib.Annular.RadialGradedMate
public import ExoticS4.Lib.Annular.RadialFibre
public import ExoticS4.Lib.Annular.RadialReflectedAdjunction
public import ExoticS4.Lib.Annular.RadialSpectator
public import ExoticS4.Lib.Annular.RadialBoundary
public import ExoticS4.Lib.Annular.RadialInvariants
public import ExoticS4.Lib.Annular.RadialPushforwardTests
public import ExoticS4.Lib.Annular.RadialBirthTest
public import ExoticS4.Lib.Annular.RadialWire

/-!
# Radial adjunction, spectator sewing, annular defect boundary & moving-wire assembly

Pure-library assembly unifying 11 `ExoticS4.Lib.Annular.Radial*` leaf modules corresponding to
Paper X (lines 4330–4470, 4641–4794, 4915–4926, 5026–5053) and Paper F (lines 812–826,
1198–1200, 1248–1255, 1355–1371, 1439–1453, 1515–1545) across five bridged components:

1. **Two-Sided Routed Radial Adjunction, Graded Mate & Special-Fibre Package**
   (`RadialClosure`, `RadialClosureDG`, `RadialGradedMate`, `RadialReflectedAdjunction`,
   `RadialFibre`):
   Establishes the Frobenius shift identity `leftClose = close ⋙ shiftFunctor 2`, explicit
   matrix entries and zig-zag triangle laws for both `place ⊣ close` and `leftClose ⊣ place`,
   the dual circle splitting for `leftCounit`, full `GComplex.ChainIso` calculus and bigraded
   cohomology `LinearEquiv`s for `gradedMate`, `gradedLeftMate`, and `Fibre.gradedMate`, the
   construction of the reflected left adjunction `fibreLeftAdjunction` in the `T = 0` special
   fibre, and exact reduction-compatibility squares linking generic and special-fibre mates.
2. **Spectator Sewing Compatibility Package** (`RadialSpectator` + Section 1):
   Proves linearity, functoriality, strict functor commutation
   `place ⋙ reindex (keepFoot e) = reindex e ⋙ place`, and refinement coherence of `sewPlaced`,
   lifts spectator sewing commutation from `matrixMate` to `matrixUnmate`, every quantum summand
   `mateQ`, and the full bigraded `gradedMate` (including induced cohomology maps), and
   establishes the reflected left-adjunction sewing laws (`sew_leftUnit`, `sew_leftCounit`,
   `sew_leftMate`, `sew_leftUnmate`, `sew_leftMatrixMate`).
3. **Annular Defect Connecting Line & Weight-One Invariant Vanishing Package**
   (`RadialBoundary`, `RadialInvariants`):
   Proves injectivity and rank-one pinning of `R.connecting` and its pullback
   `defectConnecting` along `R.degreeTwoIso`, derives the complete low-degree cohomology
   pinning (`Hⁿ(D.defect) = 0` for `n < 0` and `n = 1`, `H⁰(unit) ≅ H⁰(defect)`,
   `H²(defect) ≅ H²(Dplus)`), constructs an explicit constant projective arc moving the upper
   adjoint root over every field, and establishes disjointness of weight-one and arc-fixed
   submodules together with power-multiplicity detection.
4. **Pushforward Cone, Reduced Birth & Moving-Wire Flag Comparison Package**
   (`RadialPushforwardTests`, `RadialBirthTest`, `RadialWire`):
   Unifies untwisted marked-birth cone identification and line-twisted marked-quotient
   vanishing (including branch elimination and scalar uniqueness), proves left-injectivity,
   determinant, trace, even powers, and the converse lower-to-upper root law for `affineWeyl`,
   establishes the Iwahori subgroup structure on `W.Flag A`, proves that `R.reflection` is
   an involutive natural group automorphism of `W.Flag` given `R : RadialWireComparison W`, and
   derives explicit order-two and order-three fiber evaluations separating the upper jet from its
   reflection.
5. **Combined Assembly Theorems**:
   Combines all four packages given the corresponding input structures (`RadialBoundaryGeometry`,
   `RadialWireComparison`, and flag-cone test data).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialAdjunctionDefectAssembly

open CategoryTheory CategoryTheory.Limits Pretriangulated
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Annular.RadialClosure
open scoped Web

/-! ## Section 1: Two-Sided Routed Radial Adjunction, Graded Mate & Special-Fibre Package -/

section TwoSidedAdjunction

section ChainIsoCalculus

variable {k : Type} [CommRing k]

/-- Reflexivity of strict bigraded chain isomorphisms. -/
def chainIsoRefl (A : GComplex k) : GComplex.ChainIso A A where
  hom := GComplex.Hom.id A
  inv := GComplex.Hom.id A
  left_inv _ := rfl
  right_inv _ := rfl

/-- Symmetry of strict bigraded chain isomorphisms. -/
def chainIsoSymm {A B : GComplex k} (e : GComplex.ChainIso A B) : GComplex.ChainIso B A where
  hom := e.inv
  inv := e.hom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitivity (composition) of strict bigraded chain isomorphisms. -/
def chainIsoTrans {A B C : GComplex k} (e₁ : GComplex.ChainIso A B) (e₂ : GComplex.ChainIso B C) :
    GComplex.ChainIso A C where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  left_inv x := by
    change e₁.inv.f (e₂.inv.f (e₂.hom.f (e₁.hom.f x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv y := by
    change e₂.hom.f (e₁.hom.f (e₁.inv.f (e₂.inv.f y))) = y
    rw [e₁.right_inv, e₂.right_inv]

/-- The forward map of a `ChainIso` is bijective on chains. -/
theorem chainIso_hom_bijective {A B : GComplex k} (e : GComplex.ChainIso A B) :
    Function.Bijective e.hom.f :=
  ⟨e.left_inv.injective, e.right_inv.surjective⟩

/-- The inverse map of a `ChainIso` is bijective on chains. -/
theorem chainIso_inv_bijective {A B : GComplex k} (e : GComplex.ChainIso A B) :
    Function.Bijective e.inv.f :=
  ⟨e.right_inv.injective, e.left_inv.surjective⟩

/-- The forward map of any `ChainIso` is a quasi-isomorphism. -/
theorem chainIso_hom_quasiIso {A B : GComplex k} (e : GComplex.ChainIso A B) :
    e.hom.QuasiIso :=
  e.hom.quasiIso_of_bijective (chainIso_hom_bijective e)

/-- The inverse map of any `ChainIso` is a quasi-isomorphism. -/
theorem chainIso_inv_quasiIso {A B : GComplex k} (e : GComplex.ChainIso A B) :
    e.inv.QuasiIso :=
  e.inv.quasiIso_of_bijective (chainIso_inv_bijective e)

/-- On cohomology, `e.inv.mapH` is left inverse to `e.hom.mapH`. -/
theorem chainIso_mapH_left_inv {A B : GComplex k} (e : GComplex.ChainIso A B) (ξ : A.H) :
    e.inv.mapH (e.hom.mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id A) (fun x => e.left_inv x),
    GComplex.Hom.mapH_id]

/-- On cohomology, `e.inv.mapH` is right inverse to `e.hom.mapH`. -/
theorem chainIso_mapH_right_inv {A B : GComplex k} (e : GComplex.ChainIso A B) (ξ : B.H) :
    e.hom.mapH (e.inv.mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B) (fun x => e.right_inv x),
    GComplex.Hom.mapH_id]

/-- Every `ChainIso` induces an explicit `k`-linear equivalence on bigraded cohomology. -/
def chainIsoCohomologyEquiv {A B : GComplex k} (e : GComplex.ChainIso A B) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofLinearMap e.hom.mapH e.inv.mapH
    (LinearMap.ext (chainIso_mapH_right_inv e))
    (LinearMap.ext (chainIso_mapH_left_inv e))

/-- The cohomology equivalence acts by `e.hom.mapH` in the forward direction. -/
theorem chainIsoCohomologyEquiv_apply {A B : GComplex k} (e : GComplex.ChainIso A B) (ξ : A.H) :
    chainIsoCohomologyEquiv e ξ = e.hom.mapH ξ := rfl

/-- The cohomology equivalence acts by `e.inv.mapH` in the inverse direction. -/
theorem chainIsoCohomologyEquiv_symm_apply {A B : GComplex k} (e : GComplex.ChainIso A B)
    (ξ : B.H) : (chainIsoCohomologyEquiv e).symm ξ = e.inv.mapH ξ := rfl

private theorem ndrec_chainIso_hom_f {A : Type*} [Category.{0} A] [Preadditive A] [Linear k A]
    {X : GComplex k} {K Z₁ Z₂ : Cx A} (q : ℤ)
    (C : GComplex.ChainIso X ((Cx.homComplex₀ (k := k) K Z₁).qshift q))
    (e : Z₁ = Z₂) (x : X.V) :
    (Eq.ndrec (motive := fun W => GComplex.ChainIso X ((Cx.homComplex₀ (k := k) K W).qshift q))
      C e).hom.f x =
      Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) K W).V) (C.hom.f x) e := by
  cases e; rfl

end ChainIsoCalculus

section GenericTwoSided

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

private abbrev shiftWith (X : FoamCat P k B) (s : ℤ) : FoamCat P k B := { X with shift := s }

private theorem shiftHom_heq_aux {X Y : FoamCat P k B} {a b c d : ℤ} (ha : a = b) (hc : c = d)
    (f : shiftWith X a ⟶ shiftWith Y c) (g : shiftWith X b ⟶ shiftWith Y d)
    (h : f.val = g.val) : HEq f g :=
  match b, d, ha, hc, g, h with
  | _, _, rfl, rfl, _, h => heq_of_eq (Subtype.ext h)

/-- Frobenius shift relation: the reflected left closure is strictly equal to the right closure
composed with a stored shift of `+2` (paper shift `-2`). -/
theorem leftClose_eq_close_comp_shift :
    (leftClose (P := P) (k := k) (B := B)) =
      close ⋙ FoamCat.shiftFunctor P k B 2 :=
  Functor.hext
    (fun Y => congrArg (shiftWith (leftClose.obj Y))
      (by change Y.shift + 1 = Y.shift + -1 + 2; omega))
    (fun X Y _ => shiftHom_heq_aux (X := leftClose.obj X) (Y := leftClose.obj Y)
      (by change X.shift + 1 = X.shift + -1 + 2; omega)
      (by change Y.shift + 1 = Y.shift + -1 + 2; omega) _ _ rfl)

/-- Passing a quantum shift through the reflected left closure preserves all marked cuts and
every foam matrix. -/
theorem shift_leftClose (q : ℤ) :
    FoamCat.shiftFunctor P k (B ⊕ Unit) q ⋙ leftClose =
      leftClose ⋙ FoamCat.shiftFunctor P k B q :=
  Functor.hext
    (fun Y => congrArg (shiftWith (leftClose.obj Y)) (add_right_comm Y.shift q 1))
    (fun X Y _ => shiftHom_heq_aux (X := leftClose.obj X) (Y := leftClose.obj Y)
      (add_right_comm X.shift q 1) (add_right_comm Y.shift q 1) _ _ rfl)

/-- Shifting and applying the reflected left closure commute strictly on finite foam complexes. -/
theorem shift_leftClose_complex (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ) :
    (Cx.map leftClose).obj ((FoamCat.shiftCx q).obj L) =
      (FoamCat.shiftCx q).obj ((Cx.map leftClose).obj L) :=
  let lift {F G : FoamCat P k (B ⊕ Unit) ⥤ FoamCat P k B} [F.Additive] [G.Additive]
      (e : F = G) : (Cx.map F).obj L = (Cx.map G).obj L := e ▸ rfl
  lift (shift_leftClose q)

/-- The counit of the right radial adjunction is the marked closing saddle `cap`. -/
theorem adjunction_counit (Y : FoamCat P k (B ⊕ Unit)) :
    (RadialClosure.adjunction (P := P) (k := k) (B := B)).counit.app Y = cap Y := by
  change place.map (𝟙 (close.obj Y)) ≫ cap Y = cap Y
  simp

/-- Left triangle identity for the routed right adjunction in terms of `cup` and `cap`. -/
theorem cup_cap_left_triangle (X : FoamCat P k B) :
    place.map (cup X) ≫ cap (place.obj X) = 𝟙 (place.obj X) := by
  rw [← adjunction_unit, ← adjunction_counit]
  exact RadialClosure.adjunction.left_triangle_components X

/-- Right triangle identity for the routed right adjunction in terms of `cup` and `cap`. -/
theorem cup_cap_right_triangle (Y : FoamCat P k (B ⊕ Unit)) :
    cup (close.obj Y) ≫ close.map (cap Y) = 𝟙 (close.obj Y) := by
  rw [← adjunction_unit, ← adjunction_counit]
  exact RadialClosure.adjunction.right_triangle_components Y

/-- Left triangle identity for the reflected left adjunction in terms of `leftUnit` and
`leftCounit`. -/
theorem leftUnit_leftCounit_left_triangle (Y : FoamCat P k (B ⊕ Unit)) :
    leftClose.map (leftUnit Y) ≫ leftCounit (leftClose.obj Y) = 𝟙 (leftClose.obj Y) := by
  rw [← leftAdjunction_unit, ← leftAdjunction_counit]
  exact RadialClosure.leftAdjunction.left_triangle_components Y

/-- Right triangle identity for the reflected left adjunction in terms of `leftUnit` and
`leftCounit`. -/
theorem leftUnit_leftCounit_right_triangle (X : FoamCat P k B) :
    leftUnit (place.obj X) ≫ place.map (leftCounit X) = 𝟙 (place.obj X) := by
  rw [← leftAdjunction_unit, ← leftAdjunction_counit]
  exact RadialClosure.leftAdjunction.right_triangle_components X

/-- Explicit matrix entry of the reflected left unit (the transposed closing saddle). -/
theorem leftUnit_entry (Y : FoamCat P k (B ⊕ Unit)) (σ : Y.E → Bool) (τ : Y.E ⊕ Unit → Bool) :
    (leftUnit Y).val σ τ = Web.chi ((close.obj Y).web.Adm σ ∧
      τ = withFoot σ (σ (Y.web.out (.inr ())))) * (P.r (σ (Y.web.out (.inr ()))) : R) := by
  change (cap Y).val τ σ = _
  exact cap_entry Y τ σ

/-- Explicit matrix entry of the reflected left counit (the transposed undotted birth). -/
theorem leftCounit_entry (X : FoamCat P k B) (σ : X.E ⊕ Unit → Bool) (τ : X.E → Bool) :
    (leftCounit X).val σ τ = Web.chi (X.web.Adm τ ∧ σ ∘ Sum.inl = τ) *
      ((P.r (σ (.inr ())))⁻¹ : Rˣ) := by
  change (cup X).val τ σ = _
  exact cup_entry X τ σ

/-- Explicit matrix entry of the forward reflected left mate `leftHomEquiv`. -/
theorem leftMate_entry {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f : leftClose.obj Y ⟶ X) (σ : Y.E → Bool) (τ : X.E ⊕ Unit → Bool) :
    (leftHomEquiv Y X f).val σ τ =
      f.val σ (τ ∘ Sum.inl) *
        (Web.chi (τ (.inr ()) = σ (Y.web.out (.inr ()))) *
          (P.r (σ (Y.web.out (.inr ()))) : R)) := by
  change ((place.map ((transposeClosed Y X) f) ≫ cap (FoamCat.dualObj Y)).val).transpose σ τ = _
  rw [Matrix.transpose_apply, unmate_entry]
  rfl

/-- Explicit matrix entry of the inverse reflected left mate `(leftHomEquiv Y X).symm`. -/
theorem leftUnmate_entry {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) (σ : Y.E → Bool) (τ : X.E → Bool) :
    ((leftHomEquiv Y X).symm g).val σ τ =
      ↑(P.r (σ (Y.web.out (.inr ()))))⁻¹ *
        g.val σ (withFoot τ (σ (Y.web.out (.inr ())))) := by
  change ((cup (FoamCat.dualObj X) ≫ close.map ((transposePlaced Y X) g)).val).transpose σ τ = _
  rw [Matrix.transpose_apply, mate_entry]
  rfl

/-- Closing the routed strand with the reflected left shift produces the bare circle object
at stored shift `+1`. -/
theorem leftClosed_web (X : FoamCat P k B) :
    (X.web.addCircle.relabel (Equiv.optionEquivSumPUnit X.E)) =
      (leftClose.obj (place.obj X)).web :=
  closed_web X

/-- Identification of `leftClose (place X)` with `(X.shiftBy 1).circleObject`. -/
def leftClosedCircleIso (X : FoamCat P k B) :
    leftClose.obj (place.obj X) ≅ (X.shiftBy 1).circleObject :=
  let e := ((X.shiftBy 1).circleObject).relabelIso (Equiv.optionEquivSumPUnit X.E)
  let h := leftClosed_web X
  { hom := FoamCat.homMk e.inv.val (h ▸ e.inv.property.of_eq (by
      change _ = (X.shift + 1) - (X.shift + 0 + 1)
      simp [FoamCat.circleObject, FoamCat.relabel]))
    inv := FoamCat.homMk e.hom.val (h ▸ e.hom.property.of_eq (by
      change _ = (X.shift + 0 + 1) - (X.shift + 1)
      simp [FoamCat.circleObject, FoamCat.relabel]))
    hom_inv_id := FoamCat.hom_ext (show _ = (leftClose.obj (place.obj X)).web.proj from
      (congrArg Subtype.val e.inv_hom_id).trans (congrArg Web.proj h))
    inv_hom_id := FoamCat.hom_ext (congrArg Subtype.val e.hom_inv_id) }

private theorem leftClosedCircleIso_inv_mul_leftCounit (X : FoamCat P k B) :
    (leftClosedCircleIso X).inv.val ⬝ (leftCounit X).val = X.web.deathMat P := by
  have hrel : (leftClosedCircleIso X).inv.val =
      X.web.addCircle.relabelMat (Equiv.optionEquivSumPUnit X.E) := rfl
  have hc : (leftCounit X).val =
      (X.web.addCircle.relabelMat (Equiv.optionEquivSumPUnit X.E)).transpose ⬝
        (X.web.birthMat P).transpose := by
    change (cup X).val.transpose = _
    exact Matrix.transpose_mul _ _
  rw [hrel, hc, ← Matrix.mul_assoc]
  have hproj : X.web.addCircle.relabelMat (Equiv.optionEquivSumPUnit X.E) ⬝
      (X.web.addCircle.relabelMat (Equiv.optionEquivSumPUnit X.E)).transpose =
      X.web.addCircle.proj :=
    congrArg Subtype.val
      (((X.shiftBy 1).circleObject).relabelIso (Equiv.optionEquivSumPUnit X.E)).hom_inv_id
  rw [hproj, (IsFoam.birth (P := P) (k := k) X.web).transpose.supported.proj_mul]
  exact Matrix.ext fun σ τ => by simp [Web.deathMat, Web.birthMat, Web.chi]

/-- Dual circle splitting (first component): the dotted cup followed by the reflected left counit
has the identity matrix on the spectator web. -/
theorem leftCounit_first (X : FoamCat P k B) :
    ((X.shiftBy 1).circleDotCup ≫ (leftClosedCircleIso X).inv ≫
      leftAdjunction.counit.app X).val = (𝟙 X : X ⟶ X).val := by
  rw [leftAdjunction_counit]
  change ((X.web.birthMat P ⬝ X.web.addCircle.dotMat P none) ⬝
    ((leftClosedCircleIso X).inv.val ⬝ (leftCounit X).val)) = X.web.proj
  rw [leftClosedCircleIso_inv_mul_leftCounit]
  exact Web.birthMat_mul_dotMat_mul_deathMat P X.web

/-- Dual circle splitting (second component): the undotted cup followed by the reflected left
counit is identically zero. -/
theorem leftCounit_second (X : FoamCat P k B) :
    (X.shiftBy 1).circleCup ≫ (leftClosedCircleIso X).inv ≫
      leftAdjunction.counit.app X = 0 := by
  rw [leftAdjunction_counit]
  apply FoamCat.hom_ext
  change (X.web.birthMat P ⬝ ((leftClosedCircleIso X).inv.val ⬝ (leftCounit X).val)) = 0
  rw [leftClosedCircleIso_inv_mul_leftCounit]
  exact Web.birthMat_mul_deathMat P X.web

/-- Additivity of the forward right radial mate `homEquiv`. -/
theorem homEquiv_add {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (f g : place.obj X ⟶ Y) :
    homEquiv X Y (f + g) = homEquiv X Y f + homEquiv X Y g := by
  simp [homEquiv, Preadditive.comp_add]

/-- `k`-linearity of the forward right radial mate `homEquiv`. -/
theorem homEquiv_smul {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (r : k) (f : place.obj X ⟶ Y) :
    homEquiv X Y (r • f) = r • homEquiv X Y f := by
  simp [homEquiv, Linear.comp_smul]

/-- Additivity of the forward reflected left mate `leftHomEquiv`. -/
theorem leftHomEquiv_add {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f g : leftClose.obj Y ⟶ X) :
    leftHomEquiv Y X (f + g) = leftHomEquiv Y X f + leftHomEquiv Y X g := by
  simp [leftHomEquiv_apply, Preadditive.comp_add]

/-- `k`-linearity of the forward reflected left mate `leftHomEquiv`. -/
theorem leftHomEquiv_smul {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (r : k) (f : leftClose.obj Y ⟶ X) :
    leftHomEquiv Y X (r • f) = r • leftHomEquiv Y X f := by
  simp [leftHomEquiv_apply, Linear.comp_smul]

/-- Naturality of `homEquiv` in both arguments simultaneously. -/
theorem homEquiv_natural {X' X : FoamCat P k B} {Y Y' : FoamCat P k (B ⊕ Unit)}
    (u : X' ⟶ X) (f : place.obj X ⟶ Y) (v : Y ⟶ Y') :
    homEquiv X' Y' (place.map u ≫ f ≫ v) = u ≫ homEquiv X Y f ≫ close.map v := by
  have hnat := RadialClosure.adjunction.unit.naturality u
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
    adjunction_unit] at hnat
  simp only [homEquiv, Equiv.coe_fn_mk, Functor.map_comp, ← Category.assoc, hnat]

/-- Naturality of `leftHomEquiv` in both arguments simultaneously. -/
theorem leftHomEquiv_natural {Y' Y : FoamCat P k (B ⊕ Unit)} {X X' : FoamCat P k B}
    (u : Y' ⟶ Y) (f : leftClose.obj Y ⟶ X) (v : X ⟶ X') :
    leftHomEquiv Y' X' (leftClose.map u ≫ f ≫ v) = u ≫ leftHomEquiv Y X f ≫ place.map v := by
  have hnat := RadialClosure.leftAdjunction.unit.naturality u
  simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
    leftAdjunction_unit] at hnat
  simp only [leftHomEquiv_apply, Functor.map_comp, ← Category.assoc, hnat]

/-- Entrywise formula for `leftMatrixMate`. -/
theorem leftMatrixMate_entry (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
    (f : ((Cx.map leftClose).obj L).X ⟶ K.X) (i : L.X.ι) (j : K.X.ι) :
    ((leftMatrixMate L K).hom.f f) i j = leftHomEquiv _ _ (f i j) := by
  have h := Cx.AdjunctionOn.normalizedAdjunction₀_mate_entry (k := k)
    (fun _ : Unit => L) (fun _ : Unit => K) leftAdjunction (.input ()) (.input ()) f i j
  exact h.trans ((congrArg (· ≫ place.map (f i j)) (leftAdjunction_unit _)).trans
    (leftHomEquiv_apply (f i j)).symm)

/-- Entrywise formula for `(matrixMate K L).inv`. -/
theorem matrixUnmate_entry (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (g : K.X ⟶ ((Cx.map close).obj L).X) (i : K.X.ι) (j : L.X.ι) :
    ((matrixMate K L).inv.f g) i j = (homEquiv _ _).symm (g i j) := by
  have h := congrFun (congrFun ((matrixMate K L).right_inv g) i) j
  rw [matrixMate_entry] at h
  exact (homEquiv _ _).injective (h.trans ((homEquiv _ _).apply_symm_apply (g i j)).symm)

/-- Entrywise formula for `(leftMatrixMate L K).inv`. -/
theorem leftMatrixUnmate_entry (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
    (g : L.X ⟶ ((Cx.map place).obj K).X) (i : L.X.ι) (j : K.X.ι) :
    ((leftMatrixMate L K).inv.f g) i j = (leftHomEquiv _ _).symm (g i j) := by
  have h := congrFun (congrFun ((leftMatrixMate L K).right_inv g) i) j
  rw [leftMatrixMate_entry] at h
  exact (leftHomEquiv _ _).injective (h.trans ((leftHomEquiv _ _).apply_symm_apply (g i j)).symm)

/-- Straightening a homogeneous left arrow stays in the same quantum summand. -/
theorem gradedLeftMate_inv_incl (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
    (q : ℤ) (g : (FoamCat.homComplexQ L ((Cx.map place).obj K) q).V) :
    (gradedLeftMate L K).inv.f (FoamCat.homIncl _ _ q g) =
      FoamCat.homIncl _ _ q ((leftMateQ L K q).inv.f g) :=
  GComplex.Hom.sumFamily_incl (fun t => (leftMateQ L K t).inv) q g

/-- The reflected left graded mate is a quasi-isomorphism on the full bigraded foam Hom. -/
theorem gradedLeftMate_quasiIso (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)) :
    (gradedLeftMate L K).hom.QuasiIso :=
  chainIso_hom_quasiIso (gradedLeftMate L K)

/-- The inverse of the reflected left graded mate is also a quasi-isomorphism. -/
theorem gradedLeftMate_inv_quasiIso (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)) :
    (gradedLeftMate L K).inv.QuasiIso :=
  chainIso_inv_quasiIso (gradedLeftMate L K)

/-- The inverse of the right graded mate is also a quasi-isomorphism. -/
theorem gradedMate_inv_quasiIso (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))) :
    (gradedMate K L).inv.QuasiIso :=
  chainIso_inv_quasiIso (gradedMate K L)

/-- Bigraded cohomology `LinearEquiv` induced by the right graded mate. -/
def gradedMateCohomologyEquiv (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))) :
    (FoamCat.homComplex ((Cx.map place).obj K) L).H ≃ₗ[k]
      (FoamCat.homComplex K ((Cx.map close).obj L)).H :=
  chainIsoCohomologyEquiv (gradedMate K L)

/-- Bigraded cohomology `LinearEquiv` induced by the reflected left graded mate. -/
def gradedLeftMateCohomologyEquiv (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)) :
    (FoamCat.homComplex ((Cx.map leftClose).obj L) K).H ≃ₗ[k]
      (FoamCat.homComplex L ((Cx.map place).obj K)).H :=
  chainIsoCohomologyEquiv (gradedLeftMate L K)

end GenericTwoSided

section SpecialFibreTwoSided

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

local notation "Q₀" => FoamCat₀.reduce P k B
local notation "Q₁" => FoamCat₀.reduce P k (B ⊕ Unit)

/-- The reflected left closure preserves the homogeneous degree-four `T`-relation. -/
theorem leftClose_teeRel {X Y : FoamCat P k (B ⊕ Unit)} {f g : X ⟶ Y} (h : FoamCat.teeRel f g) :
    FoamCat.teeRel (leftClose.map f) (leftClose.map g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
  let Q := ((X.web.reindex Function.Embedding.inl).proj : Matrix _ _ R)
  refine mem_teeFoamSub.2 ⟨Q ⬝ N, (IsFoam.reindex Function.Embedding.inl hN).of_eq
    (by change _ = (Y.shift + 1) - (X.shift + 1) - 4; omega), ?_⟩
  change P.teeVal • (Q ⬝ N) = Q ⬝ f.val - Q ⬝ g.val
  rw [← Matrix.mul_smul, heq, Matrix.mul_sub]

/-- The reflected left closing functor in the homogeneous `T = 0` special fibre. -/
def fibreLeftClose : FoamCat₀ P k (B ⊕ Unit) ⥤ FoamCat₀ P k B :=
  CategoryTheory.Quotient.lift FoamCat.teeRel (leftClose ⋙ Q₀)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (leftClose_teeRel h)

instance fibreLeftCloseAdditive : (fibreLeftClose (P := P) (k := k) (B := B)).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) g
    exact congrArg (Q₀).map (leftClose.map_add (f := f) (g := g))

instance fibreLeftCloseLinear : (fibreLeftClose (P := P) (k := k) (B := B)).Linear k where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
    exact congrArg (Q₀).map (leftClose.map_smul r f)

/-- The reflected left adjunction `fibreLeftClose ⊣ Fibre.place` in the `T = 0` special fibre. -/
def fibreLeftAdjunction :
    (fibreLeftClose (P := P) (k := k) (B := B)) ⊣ Fibre.place where
  unit :=
    { app Y := (Q₁).map (leftAdjunction.unit.app Y.as)
      naturality {X Y} f := by
        obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
        exact ((Q₁).map_comp ..).symm.trans ((congrArg (Q₁).map
          (leftAdjunction.unit.naturality f)).trans ((Q₁).map_comp ..)) }
  counit :=
    { app X := (Q₀).map (leftAdjunction.counit.app X.as)
      naturality {X Y} f := by
        obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := Y.as) f
        exact ((Q₀).map_comp ..).symm.trans ((congrArg (Q₀).map
          (leftAdjunction.counit.naturality f)).trans ((Q₀).map_comp ..)) }
  left_triangle_components Y := ((Q₀).map_comp ..).symm.trans ((congrArg (Q₀).map
    (leftAdjunction.left_triangle_components Y.as)).trans ((Q₀).map_id _))
  right_triangle_components X := ((Q₁).map_comp ..).symm.trans ((congrArg (Q₁).map
    (leftAdjunction.right_triangle_components X.as)).trans ((Q₁).map_id _))

/-- The reduced left mate of a foam representative equals the reduction of its generic left mate. -/
theorem fibreLeftAdjunction_homEquiv_reduce {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f : leftClose.obj Y ⟶ X) :
    fibreLeftAdjunction.homEquiv ((Q₁).obj Y) ((Q₀).obj X) ((Q₀).map f) =
      (Q₁).map (leftAdjunction.homEquiv Y X f) := by
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, Functor.map_comp]
  rfl

/-- Reduced placement commutes strictly with quantum shifts. -/
theorem fibre_shift_place (q : ℤ) :
    FoamCat₀.shiftFunctor P k B q ⋙ Fibre.place =
      Fibre.place ⋙ FoamCat₀.shiftFunctor P k (B ⊕ Unit) q :=
  CategoryTheory.Quotient.lift_unique' _ _ _
    (congrArg (fun F => F ⋙ Q₁) (shift_place q))

/-- Reduced placement commutes strictly with `FoamCat₀.shiftCx` on finite complexes. -/
theorem fibre_place_shift_complex (K : Cx (FoamCat₀ P k B)) (q : ℤ) :
    (Cx.map Fibre.place).obj ((FoamCat₀.shiftCx q).obj K) =
      (FoamCat₀.shiftCx q).obj ((Cx.map Fibre.place).obj K) :=
  let lift {F G : FoamCat₀ P k B ⥤ FoamCat₀ P k (B ⊕ Unit)} [F.Additive] [G.Additive]
      (e : F = G) : (Cx.map F).obj K = (Cx.map G).obj K := e ▸ rfl
  lift (fibre_shift_place q)

/-- Frobenius shift identity in the homogeneous `T = 0` special fibre. -/
theorem fibreLeftClose_eq_close_comp_shift :
    (fibreLeftClose (P := P) (k := k) (B := B)) =
      Fibre.close ⋙ FoamCat₀.shiftFunctor P k B 2 :=
  CategoryTheory.Quotient.lift_unique' _ _ _
    (congrArg (fun F => F ⋙ Q₀) leftClose_eq_close_comp_shift)

/-- The reflected left matrix mate on quantum-degree-zero reduced Hom complexes. -/
def fibreLeftMatrixMate (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (K : Cx (FoamCat₀ P k B)) :
    GComplex.ChainIso (Cx.homComplex₀ (k := k) ((Cx.map fibreLeftClose).obj L) K)
      (Cx.homComplex₀ L ((Cx.map Fibre.place).obj K)) :=
  let adj := Cx.AdjunctionOn.normalizedAdjunction₀ (k := k)
    (fun _ : Unit => L) (fun _ : Unit => K) fibreLeftAdjunction
  { hom := adj.mate (.input ()) (.input ())
    inv := adj.unmate (.input ()) (.input ())
    left_inv := adj.unmate_mate (.input ()) (.input ())
    right_inv := adj.mate_unmate (.input ()) (.input ()) }

/-- The reflected left mate on the quantum-`q` summand in the `T = 0` special fibre. -/
def fibreLeftMateQ (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (K : Cx (FoamCat₀ P k B)) (q : ℤ) :
    GComplex.ChainIso (FoamCat₀.homComplexQ ((Cx.map fibreLeftClose).obj L) K q)
      (FoamCat₀.homComplexQ L ((Cx.map Fibre.place).obj K) q) :=
  Eq.ndrec (motive := fun Z => GComplex.ChainIso _ ((Cx.homComplex₀ (k := k) L Z).qshift q))
    ((fibreLeftMatrixMate L ((FoamCat₀.shiftCx q).obj K)).qshift q)
    (fibre_place_shift_complex K q)

/-- The full bigraded reflected left mate in the `T = 0` special fibre. -/
def fibreGradedLeftMate (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (K : Cx (FoamCat₀ P k B)) :
    GComplex.ChainIso (FoamCat₀.homComplex ((Cx.map fibreLeftClose).obj L) K)
      (FoamCat₀.homComplex L ((Cx.map Fibre.place).obj K)) :=
  GComplex.ChainIso.sum (fibreLeftMateQ L K)

/-- The special-fibre right graded mate preserves each quantum summand. -/
theorem fibreGradedMate_hom_incl (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit)))
    (q : ℤ) (f : (FoamCat₀.homComplexQ ((Cx.map Fibre.place).obj K) L q).V) :
    (Fibre.gradedMate K L).hom.f (FoamCat₀.homIncl _ _ q f) =
      FoamCat₀.homIncl _ _ q ((Fibre.mateQ K L q).hom.f f) :=
  GComplex.Hom.sumFamily_incl (fun t => (Fibre.mateQ K L t).hom) q f

/-- The inverse special-fibre right graded mate preserves each quantum summand. -/
theorem fibreGradedMate_inv_incl (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit)))
    (q : ℤ) (g : (FoamCat₀.homComplexQ K ((Cx.map Fibre.close).obj L) q).V) :
    (Fibre.gradedMate K L).inv.f (FoamCat₀.homIncl _ _ q g) =
      FoamCat₀.homIncl _ _ q ((Fibre.mateQ K L q).inv.f g) :=
  GComplex.Hom.sumFamily_incl (fun t => (Fibre.mateQ K L t).inv) q g

/-- The special-fibre right graded mate is a quasi-isomorphism on full bigraded Hom. -/
theorem fibreGradedMate_quasiIso (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit))) :
    (Fibre.gradedMate K L).hom.QuasiIso :=
  chainIso_hom_quasiIso (Fibre.gradedMate K L)

/-- The special-fibre reflected left graded mate is a quasi-isomorphism on full bigraded Hom. -/
theorem fibreGradedLeftMate_quasiIso (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (K : Cx (FoamCat₀ P k B)) :
    (fibreGradedLeftMate L K).hom.QuasiIso :=
  chainIso_hom_quasiIso (fibreGradedLeftMate L K)

/-- Bigraded cohomology `LinearEquiv` for the special-fibre right graded mate. -/
def fibreGradedMateCohomologyEquiv (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit))) :
    (FoamCat₀.homComplex ((Cx.map Fibre.place).obj K) L).H ≃ₗ[k]
      (FoamCat₀.homComplex K ((Cx.map Fibre.close).obj L)).H :=
  chainIsoCohomologyEquiv (Fibre.gradedMate K L)

/-- Bigraded cohomology `LinearEquiv` for the special-fibre reflected left graded mate. -/
def fibreGradedLeftMateCohomologyEquiv (L : Cx (FoamCat₀ P k (B ⊕ Unit)))
    (K : Cx (FoamCat₀ P k B)) :
    (FoamCat₀.homComplex ((Cx.map fibreLeftClose).obj L) K).H ≃ₗ[k]
      (FoamCat₀.homComplex L ((Cx.map Fibre.place).obj K)).H :=
  chainIsoCohomologyEquiv (fibreGradedLeftMate L K)

/-- Reduction modulo `T` commutes with the quantum-degree-zero right matrix mate. -/
theorem reduce_matrixMate (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (f : ((Cx.map place).obj K).X ⟶ L.X) :
    (Cx.homComplexMap₀ (Q₀) K ((Cx.map close).obj L)).f ((matrixMate K L).hom.f f) =
      (Fibre.matrixMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom.f
        ((Cx.homComplexMap₀ (Q₁) ((Cx.map place).obj K) L).f f) := by
  refine funext fun i => funext fun j => ?_
  have h1 := matrixMate_entry K L f i j
  have h2 := Cx.AdjunctionOn.normalizedAdjunction₀_mate_entry (k := k)
    (fun _ : Unit => FoamCat₀.reduceCx.obj K) (fun _ : Unit => FoamCat₀.reduceCx.obj L)
    Fibre.adjunction (.input ()) (.input ())
    ((Cx.homComplexMap₀ (k := k) (Q₁) ((Cx.map place).obj K) L).f f) i j
  change (Q₀).map (((matrixMate K L).hom.f f) i j) =
    ((Cx.AdjunctionOn.normalizedAdjunction₀ (k := k)
      (fun _ : Unit => FoamCat₀.reduceCx.obj K) (fun _ : Unit => FoamCat₀.reduceCx.obj L)
      Fibre.adjunction).mate (.input ()) (.input ())).f
      ((Cx.homComplexMap₀ (k := k) (Q₁) ((Cx.map place).obj K) L).f f) i j
  rw [h1, h2]
  have h3 := (Fibre.homEquiv_reduce (f i j)).symm
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, adjunction_unit] at h3
  exact h3

/-- Reduction modulo `T` commutes with the quantum-degree-zero reflected left matrix mate. -/
theorem reduce_leftMatrixMate (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
    (f : ((Cx.map leftClose).obj L).X ⟶ K.X) :
    (Cx.homComplexMap₀ (Q₁) L ((Cx.map place).obj K)).f ((leftMatrixMate L K).hom.f f) =
      (fibreLeftMatrixMate (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K)).hom.f
        ((Cx.homComplexMap₀ (Q₀) ((Cx.map leftClose).obj L) K).f f) := by
  refine funext fun i => funext fun j => ?_
  have h1 := leftMatrixMate_entry L K f i j
  have h2 := Cx.AdjunctionOn.normalizedAdjunction₀_mate_entry (k := k)
    (fun _ : Unit => FoamCat₀.reduceCx.obj L) (fun _ : Unit => FoamCat₀.reduceCx.obj K)
    fibreLeftAdjunction (.input ()) (.input ())
    ((Cx.homComplexMap₀ (k := k) (Q₀) ((Cx.map leftClose).obj L) K).f f) i j
  change (Q₁).map (((leftMatrixMate L K).hom.f f) i j) =
    ((Cx.AdjunctionOn.normalizedAdjunction₀ (k := k)
      (fun _ : Unit => FoamCat₀.reduceCx.obj L) (fun _ : Unit => FoamCat₀.reduceCx.obj K)
      fibreLeftAdjunction).mate (.input ()) (.input ())).f
      ((Cx.homComplexMap₀ (k := k) (Q₀) ((Cx.map leftClose).obj L) K).f f) i j
  rw [h1, h2]
  have h3 := (fibreLeftAdjunction_homEquiv_reduce (f i j)).symm
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, leftAdjunction_unit,
    ← leftHomEquiv_apply] at h3
  exact h3

/-- Reduction modulo `T` commutes with the quantum-`q` right mate `mateQ` / `Fibre.mateQ`. -/
theorem reduce_mateQ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ)
    (f : (FoamCat.homComplexQ ((Cx.map place).obj K) L q).V) :
    (FoamCat₀.reduceHomComplexQ K ((Cx.map close).obj L) q).f ((mateQ K L q).hom.f f) =
      (Fibre.mateQ (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L) q).hom.f
        ((FoamCat₀.reduceHomComplexQ ((Cx.map place).obj K) L q).f f) := by
  have hcomp : ∀ (Z : Cx (FoamCat P k B))
      (e : (Cx.map close).obj ((FoamCat.shiftCx q).obj L) = Z)
      (e₀ : (Cx.map Fibre.close).obj ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L)) =
        FoamCat₀.reduceCx.obj Z)
      (g : (FoamCat.homComplexQ ((Cx.map place).obj K) L q).V),
      (Cx.homComplexMap₀ (Q₀) K Z).f
          (Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) K W).V)
            ((matrixMate K ((FoamCat.shiftCx q).obj L)).hom.f g) e) =
        Eq.ndrec (motive := fun W =>
            (Cx.homComplex₀ (k := k) (FoamCat₀.reduceCx.obj K) W).V)
          ((Fibre.matrixMate (FoamCat₀.reduceCx.obj K)
            ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).hom.f
              ((Cx.homComplexMap₀ (Q₁) ((Cx.map place).obj K)
                ((FoamCat.shiftCx q).obj L)).f g)) e₀ := by
    intro Z e e₀ g
    cases e
    have he₀ : e₀ = rfl := rfl
    rw [he₀]
    exact reduce_matrixMate K ((FoamCat.shiftCx q).obj L) g
  have h1 := ndrec_chainIso_hom_f (k := k) q
    ((matrixMate K ((FoamCat.shiftCx q).obj L)).qshift q) (shift_close_complex L q) f
  have h2 := ndrec_chainIso_hom_f (k := k) q
    ((Fibre.matrixMate (FoamCat₀.reduceCx.obj K)
      ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj L))).qshift q)
    (Fibre.shift_close_complex (FoamCat₀.reduceCx.obj L) q)
    ((FoamCat₀.reduceHomComplexQ ((Cx.map place).obj K) L q).f f)
  change (Cx.homComplexMap₀ (Q₀) K ((FoamCat.shiftCx q).obj ((Cx.map close).obj L))).f
      ((mateQ K L q).hom.f f) = _
  rw [show (mateQ K L q).hom.f f = _ from h1,
    show (Fibre.mateQ (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L) q).hom.f _ = _ from h2]
  exact hcomp ((FoamCat.shiftCx q).obj ((Cx.map close).obj L))
    (shift_close_complex L q) (Fibre.shift_close_complex (FoamCat₀.reduceCx.obj L) q) f

/-- Full bigraded reduction-mate compatibility square: reducing modulo `T` commutes with the
full bigraded radial mate on every element of `FoamCat.homComplex`. -/
theorem reduce_gradedMate (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (f : (FoamCat.homComplex ((Cx.map place).obj K) L).V) :
    (FoamCat₀.reduceHomComplex K ((Cx.map close).obj L)).f ((gradedMate K L).hom.f f) =
      (Fibre.gradedMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom.f
        ((FoamCat₀.reduceHomComplex ((Cx.map place).obj K) L).f f) :=
  DFinsupp.ext fun q =>
    reduce_mateQ K L q
      ((show DirectSum ℤ (fun t => (FoamCat.homComplexQ ((Cx.map place).obj K) L t).V) from f) q)

/-- Reduction modulo `T` commutes with the full bigraded radial mate on cohomology. -/
theorem reduce_gradedMate_mapH (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (ξ : (FoamCat.homComplex ((Cx.map place).obj K) L).H) :
    (FoamCat₀.reduceHomComplex K ((Cx.map close).obj L)).mapH ((gradedMate K L).hom.mapH ξ) =
      (Fibre.gradedMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom.mapH
        ((FoamCat₀.reduceHomComplex ((Cx.map place).obj K) L).mapH ξ) := by
  have hL := (GComplex.Hom.mapH_comp (FoamCat₀.reduceHomComplex K ((Cx.map close).obj L))
    (gradedMate K L).hom ξ).symm
  have hR := (GComplex.Hom.mapH_comp
    (Fibre.gradedMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom
    (FoamCat₀.reduceHomComplex ((Cx.map place).obj K) L) ξ).symm
  exact hL.trans ((GComplex.Hom.mapH_congr (reduce_gradedMate K L) ξ).trans hR.symm)

/-- Reduction modulo `T` commutes with the quantum-`q` reflected left mate. -/
theorem reduce_leftMateQ (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)) (q : ℤ)
    (f : (FoamCat.homComplexQ ((Cx.map leftClose).obj L) K q).V) :
    (FoamCat₀.reduceHomComplexQ L ((Cx.map place).obj K) q).f ((leftMateQ L K q).hom.f f) =
      (fibreLeftMateQ (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K) q).hom.f
        ((FoamCat₀.reduceHomComplexQ ((Cx.map leftClose).obj L) K q).f f) := by
  have hcomp : ∀ (Z : Cx (FoamCat P k (B ⊕ Unit)))
      (e : (Cx.map place).obj ((FoamCat.shiftCx q).obj K) = Z)
      (e₀ : (Cx.map Fibre.place).obj ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) =
        FoamCat₀.reduceCx.obj Z)
      (g : (FoamCat.homComplexQ ((Cx.map leftClose).obj L) K q).V),
      (Cx.homComplexMap₀ (Q₁) L Z).f
          (Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) L W).V)
            ((leftMatrixMate L ((FoamCat.shiftCx q).obj K)).hom.f g) e) =
        Eq.ndrec (motive := fun W =>
            (Cx.homComplex₀ (k := k) (FoamCat₀.reduceCx.obj L) W).V)
          ((fibreLeftMatrixMate (FoamCat₀.reduceCx.obj L)
            ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K))).hom.f
              ((Cx.homComplexMap₀ (Q₀) ((Cx.map leftClose).obj L)
                ((FoamCat.shiftCx q).obj K)).f g)) e₀ := by
    intro Z e e₀ g
    cases e
    have he₀ : e₀ = rfl := rfl
    rw [he₀]
    exact reduce_leftMatrixMate L ((FoamCat.shiftCx q).obj K) g
  have h1 := ndrec_chainIso_hom_f (k := k) q
    ((leftMatrixMate L ((FoamCat.shiftCx q).obj K)).qshift q) (place_shift_complex K q) f
  have h2 := ndrec_chainIso_hom_f (k := k) q
    ((fibreLeftMatrixMate (FoamCat₀.reduceCx.obj L)
      ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K))).qshift q)
    (fibre_place_shift_complex (FoamCat₀.reduceCx.obj K) q)
    ((FoamCat₀.reduceHomComplexQ ((Cx.map leftClose).obj L) K q).f f)
  change (Cx.homComplexMap₀ (Q₁) L ((FoamCat.shiftCx q).obj ((Cx.map place).obj K))).f
      ((leftMateQ L K q).hom.f f) = _
  rw [show (leftMateQ L K q).hom.f f = _ from h1,
    show (fibreLeftMateQ (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K) q).hom.f _ = _ from h2]
  exact hcomp ((FoamCat.shiftCx q).obj ((Cx.map place).obj K))
    (place_shift_complex K q) (fibre_place_shift_complex (FoamCat₀.reduceCx.obj K) q) f

/-- Full bigraded reduction compatibility for the reflected left graded mate. -/
theorem reduce_gradedLeftMate (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
    (f : (FoamCat.homComplex ((Cx.map leftClose).obj L) K).V) :
    (FoamCat₀.reduceHomComplex L ((Cx.map place).obj K)).f ((gradedLeftMate L K).hom.f f) =
      (fibreGradedLeftMate (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K)).hom.f
        ((FoamCat₀.reduceHomComplex ((Cx.map leftClose).obj L) K).f f) :=
  DFinsupp.ext fun q =>
    reduce_leftMateQ L K q
      ((show DirectSum ℤ (fun t => (FoamCat.homComplexQ ((Cx.map leftClose).obj L) K t).V)
        from f) q)

/-- Bundled two-sided routed radial adjunction & graded mate package, unifying both the generic
and `T = 0` special-fibre right and reflected left adjunctions together with their bigraded
quasi-isomorphisms, cohomology equivalences, and reduction compatibility squares. -/
structure TwoSidedRadialAdjunctionPackage (P : Pigments R) (k B : Type)
    [CommRing k] [Algebra k R] where
  /-- Generic right adjunction `place ⊣ close`. -/
  rightAdj : (place (P := P) (k := k) (B := B)) ⊣ close
  /-- Generic reflected left adjunction `leftClose ⊣ place`. -/
  leftAdj : (leftClose (P := P) (k := k) (B := B)) ⊣ place
  /-- Special-fibre right adjunction `Fibre.place ⊣ Fibre.close`. -/
  fibreRightAdj : (Fibre.place (P := P) (k := k) (B := B)) ⊣ Fibre.close
  /-- Special-fibre reflected left adjunction `fibreLeftClose ⊣ Fibre.place`. -/
  fibreLeftAdj : (fibreLeftClose (P := P) (k := k) (B := B)) ⊣ Fibre.place
  /-- Frobenius shift identity relating left and right closures. -/
  frobeniusShift : (leftClose (P := P) (k := k) (B := B)) =
    close ⋙ FoamCat.shiftFunctor P k B 2
  /-- Frobenius shift identity in the `T = 0` special fibre. -/
  fibreFrobeniusShift : (fibreLeftClose (P := P) (k := k) (B := B)) =
    Fibre.close ⋙ FoamCat₀.shiftFunctor P k B 2
  /-- Right graded mate is a quasi-isomorphism on full bigraded Hom. -/
  rightGradedQuasiIso : ∀ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))),
    (gradedMate K L).hom.QuasiIso
  /-- Reflected left graded mate is a quasi-isomorphism on full bigraded Hom. -/
  leftGradedQuasiIso : ∀ (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)),
    (gradedLeftMate L K).hom.QuasiIso
  /-- Special-fibre right graded mate is a quasi-isomorphism. -/
  fibreRightGradedQuasiIso : ∀ (K : Cx (FoamCat₀ P k B)) (L : Cx (FoamCat₀ P k (B ⊕ Unit))),
    (Fibre.gradedMate K L).hom.QuasiIso
  /-- Special-fibre reflected left graded mate is a quasi-isomorphism. -/
  fibreLeftGradedQuasiIso : ∀ (L : Cx (FoamCat₀ P k (B ⊕ Unit))) (K : Cx (FoamCat₀ P k B)),
    (fibreGradedLeftMate L K).hom.QuasiIso
  /-- Reduction modulo `T` commutes with the full bigraded right mate. -/
  reduceRightComm : ∀ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
      (f : (FoamCat.homComplex ((Cx.map place).obj K) L).V),
    (FoamCat₀.reduceHomComplex K ((Cx.map close).obj L)).f ((gradedMate K L).hom.f f) =
      (Fibre.gradedMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom.f
        ((FoamCat₀.reduceHomComplex ((Cx.map place).obj K) L).f f)
  /-- Reduction modulo `T` commutes with the full bigraded reflected left mate. -/
  reduceLeftComm : ∀ (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
      (f : (FoamCat.homComplex ((Cx.map leftClose).obj L) K).V),
    (FoamCat₀.reduceHomComplex L ((Cx.map place).obj K)).f ((gradedLeftMate L K).hom.f f) =
      (fibreGradedLeftMate (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K)).hom.f
        ((FoamCat₀.reduceHomComplex ((Cx.map leftClose).obj L) K).f f)

/-- Canonical construction of the two-sided routed radial adjunction package. -/
def twoSidedRadialAdjunctionPackage (P : Pigments R) (k B : Type)
    [CommRing k] [Algebra k R] : TwoSidedRadialAdjunctionPackage P k B where
  rightAdj := RadialClosure.adjunction
  leftAdj := RadialClosure.leftAdjunction
  fibreRightAdj := Fibre.adjunction
  fibreLeftAdj := fibreLeftAdjunction
  frobeniusShift := leftClose_eq_close_comp_shift
  fibreFrobeniusShift := fibreLeftClose_eq_close_comp_shift
  rightGradedQuasiIso := gradedMate_quasiIso
  leftGradedQuasiIso := gradedLeftMate_quasiIso
  fibreRightGradedQuasiIso := fibreGradedMate_quasiIso
  fibreLeftGradedQuasiIso := fibreGradedLeftMate_quasiIso
  reduceRightComm := reduce_gradedMate
  reduceLeftComm := reduce_gradedLeftMate

end SpecialFibreTwoSided

end TwoSidedAdjunction

/-! ## Section 2: Spectator Sewing Compatibility Package -/

section SpectatorSewing

variable {A B C R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

local instance reindexLinear (e : A ↪ B) :
    (FoamCat.reindex (P := P) (k := k) e).Linear k where
  map_smul f r := FoamCat.hom_ext (Matrix.mul_smul _ r f.val)

private theorem reindex_map_entry (e : A ↪ B) {X Y : FoamCat P k B} (f : X ⟶ Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    ((FoamCat.reindex e).map f).val σ τ = Web.chi ((X.web.reindex e).Adm σ) * f.val σ τ :=
  Matrix.diagonal_mul _ _ _ _

/-- Sewing a placed arrow is additive. -/
theorem sewPlaced_add (e : A ↪ B) {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (f g : place.obj X ⟶ Y) :
    sewPlaced e (f + g) = sewPlaced e f + sewPlaced e g :=
  FoamCat.hom_ext (Matrix.ext fun σ τ => by
    rw [FoamCat.add_val, Matrix.add_apply, sewPlaced_entry, FoamCat.add_val, Matrix.add_apply,
      sewPlaced_entry, sewPlaced_entry, mul_add])

/-- Sewing a placed arrow is `k`-linear. -/
theorem sewPlaced_smul (e : A ↪ B) {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (r : k) (f : place.obj X ⟶ Y) :
    sewPlaced e (r • f) = r • sewPlaced e f :=
  FoamCat.hom_ext (Matrix.ext fun σ τ => by
    rw [FoamCat.smul_val, Matrix.smul_apply, sewPlaced_entry, FoamCat.smul_val, Matrix.smul_apply,
      sewPlaced_entry, Algebra.mul_smul_comm])

/-- Sewing a placed arrow preserves zero. -/
theorem sewPlaced_zero (e : A ↪ B) (X : FoamCat P k B) (Y : FoamCat P k (B ⊕ Unit)) :
    sewPlaced e (0 : place.obj X ⟶ Y) = 0 :=
  FoamCat.hom_ext (Matrix.ext fun σ τ => by
    rw [sewPlaced_entry]
    change _ * (0 : R) = 0
    exact mul_zero _)

/-- Sewing a placed arrow commutes with postcomposition by a target foam. -/
theorem sewPlaced_comp_right (e : A ↪ B) {X : FoamCat P k B} {Y Z : FoamCat P k (B ⊕ Unit)}
    (f : place.obj X ⟶ Y) (g : Y ⟶ Z) :
    sewPlaced e (f ≫ g) = sewPlaced e f ≫ (FoamCat.reindex (keepFoot e)).map g :=
  FoamCat.hom_ext (show ((FoamCat.reindex (keepFoot e)).map (f ≫ g)).val =
    ((FoamCat.reindex (keepFoot e)).map f ≫ (FoamCat.reindex (keepFoot e)).map g).val from
    congrArg Subtype.val ((FoamCat.reindex (keepFoot e)).map_comp f g))

/-- Sewing a placed arrow commutes with precomposition by a placed spectator foam. -/
theorem sewPlaced_comp_left (e : A ↪ B) {X' X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)}
    (u : X' ⟶ X) (f : place.obj X ⟶ Y) :
    sewPlaced e (place.map u ≫ f) =
      place.map ((FoamCat.reindex e).map u) ≫ sewPlaced e f := by
  apply (homEquiv _ _).injective
  have hL := homEquiv_natural u f (𝟙 Y)
  rw [Category.comp_id, close.map_id, Category.comp_id] at hL
  have hR := homEquiv_natural ((FoamCat.reindex e).map u) (sewPlaced e f) (𝟙 _)
  rw [Category.comp_id, close.map_id, Category.comp_id] at hR
  rw [sew_mate, hL, hR, Functor.map_comp, sew_mate]

/-- Strict functor commutation: placing the radial strand then sewing spectators equals sewing
spectators first then placing the radial strand. -/
theorem reindex_place_functor (e : A ↪ B) :
    (place (P := P) (k := k) (B := B)) ⋙ FoamCat.reindex (keepFoot e) =
      FoamCat.reindex e ⋙ place := by
  refine Functor.hext (fun X => ?_) (fun X Y f => ?_)
  · exact congrArg
      (fun w => ({ E := X.E ⊕ Unit, web := w, shift := X.shift + 0 } : FoamCat P k (A ⊕ Unit)))
      (reindex_place_web (P := P) (k := k) e X)
  · have hval : ((FoamCat.reindex (keepFoot e)).map (place.map f)).val =
        (place.map ((FoamCat.reindex e).map f)).val := by
      ext σ τ
      rw [reindex_map_entry, place_entry, place_entry, reindex_map_entry, ← mul_assoc]
      congr 2
      exact Web.chi_congr ((reindex_place_web e X) ▸ place_adm ((FoamCat.reindex e).obj X) σ)
    have hheq : ∀ {w₁ w₂ : Web (A ⊕ Unit) (X.E ⊕ Unit)} {v₁ v₂ : Web (A ⊕ Unit) (Y.E ⊕ Unit)}
        (hw : w₁ = w₂) (hv : v₁ = v₂)
        (a : ({ E := X.E ⊕ Unit, web := w₁, shift := X.shift + 0 } : FoamCat P k (A ⊕ Unit)) ⟶
          { E := Y.E ⊕ Unit, web := v₁, shift := Y.shift + 0 })
        (b : ({ E := X.E ⊕ Unit, web := w₂, shift := X.shift + 0 } : FoamCat P k (A ⊕ Unit)) ⟶
          { E := Y.E ⊕ Unit, web := v₂, shift := Y.shift + 0 }),
        a.val = b.val → HEq a b := by
      intro w₁ w₂ v₁ v₂ hw hv a b hab
      cases hw; cases hv; exact heq_of_eq (Subtype.ext hab)
    exact hheq (reindex_place_web e X) (reindex_place_web e Y) _ _ hval

/-- Strict complex commutation between `place` and spectator reindexing. -/
theorem reindex_place_complex (e : A ↪ B) (K : Cx (FoamCat P k B)) :
    (Cx.map (FoamCat.reindex (keepFoot e))).obj ((Cx.map place).obj K) =
      (Cx.map place).obj ((Cx.map (FoamCat.reindex e)).obj K) :=
  let lift {F G : FoamCat P k B ⥤ FoamCat P k (A ⊕ Unit)} [F.Additive] [G.Additive]
      (h : F = G) : (Cx.map F).obj K = (Cx.map G).obj K := h ▸ rfl
  lift (reindex_place_functor e)

/-- Refinement coherence on placed arrows: two successive spectator sewings along `e : A ↪ B`
and `d : C ↪ A` equal the single composite sewing along `d.trans e`. -/
theorem sewPlaced_refinement (d : C ↪ A) (e : A ↪ B)
    {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)} (f : place.obj X ⟶ Y) :
    (sewPlaced d (sewPlaced e f)).val = (sewPlaced (d.trans e) f).val := by
  ext σ τ
  rw [sewPlaced_entry, sewPlaced_entry, sewPlaced_entry, ← mul_assoc, Web.chi_mul_chi]
  congr 1
  apply Web.chi_congr
  constructor
  · rintro ⟨hd, _⟩
    exact (Web.reindex_adm (d.trans e)).2
      ⟨((Web.reindex_adm e).1 ((Web.reindex_adm d).1 hd).1).1, fun b hb => by
        by_cases hA : b ∈ Set.range e
        · obtain ⟨a, rfl⟩ := hA
          have hna : a ∉ Set.range d := fun ⟨c, hc⟩ => hb ⟨c, by simp [hc]⟩
          exact ((Web.reindex_adm d).1 hd).2 a hna
        · exact ((Web.reindex_adm e).1 ((Web.reindex_adm d).1 hd).1).2 b hA⟩
  · intro hde
    have hX := ((Web.reindex_adm (d.trans e)).1 hde).1
    have he : (X.web.reindex e).Adm (σ ∘ Sum.inl) :=
      (Web.reindex_adm e).2 ⟨hX, fun b hb =>
        ((Web.reindex_adm (d.trans e)).1 hde).2 b (fun ⟨c, hc⟩ => hb ⟨d c, hc⟩)⟩
    have hd : ((X.web.reindex e).reindex d).Adm (σ ∘ Sum.inl) :=
      (Web.reindex_adm d).2 ⟨he, fun a ha =>
        ((Web.reindex_adm (d.trans e)).1 hde).2 (e a) (fun ⟨c, hc⟩ => ha ⟨c, e.injective hc⟩)⟩
    exact ⟨hd, he⟩

/-- Sewing on the target side of the reflected left adjunction (`Y ⟶ place X`). -/
def sewToPlaced (e : A ↪ B) {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) :
    (FoamCat.reindex (keepFoot e)).obj Y ⟶ place.obj ((FoamCat.reindex e).obj X) :=
  FoamCat.homMk ((FoamCat.reindex (keepFoot e)).map g).val
    (reindex_place_web e X ▸ ((FoamCat.reindex (keepFoot e)).map g).property)

/-- Entrywise formula for `sewToPlaced`. -/
theorem sewToPlaced_entry (e : A ↪ B) {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) (σ : Y.E → Bool) (τ : X.E ⊕ Unit → Bool) :
    (sewToPlaced e g).val σ τ = Web.chi ((Y.web.reindex (keepFoot e)).Adm σ) * g.val σ τ :=
  Matrix.diagonal_mul _ _ _ _

/-- Closing spectator cuts commutes with the reflected left closure on objects. -/
theorem reindex_leftClose_obj (e : A ↪ B) (Y : FoamCat P k (B ⊕ Unit)) :
    (FoamCat.reindex e).obj (leftClose.obj Y) =
      leftClose.obj ((FoamCat.reindex (keepFoot e)).obj Y) :=
  rfl

/-- Spectator sewing preserves the reflected left unit (the transposed closing saddle). -/
theorem sew_leftUnit (e : A ↪ B) (Y : FoamCat P k (B ⊕ Unit)) :
    sewToPlaced e (leftUnit Y) = leftUnit ((FoamCat.reindex (keepFoot e)).obj Y) := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [sewToPlaced_entry, leftUnit_entry, leftUnit_entry, ← mul_assoc, Web.chi_mul_chi]
  congr 1
  apply Web.chi_congr
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(close_adm _ _).2 ⟨h1, ?_⟩, h3⟩
    exact ((close_adm _ _).1 h2).2
  · rintro ⟨h1, h2⟩
    obtain ⟨hY, hfoot⟩ := (close_adm _ _).1 h1
    exact ⟨hY, (close_adm _ _).2 ⟨((Web.reindex_adm (keepFoot e)).1 hY).1, hfoot⟩, h2⟩

/-- Spectator sewing preserves the reflected left counit (the transposed undotted birth). -/
theorem sew_leftCounit (e : A ↪ B) (X : FoamCat P k B) :
    ((FoamCat.reindex e).map (leftCounit X)).val =
      (leftCounit ((FoamCat.reindex e).obj X)).val := by
  ext σ τ
  rw [reindex_map_entry, leftCounit_entry, leftCounit_entry, ← mul_assoc, Web.chi_mul_chi]
  congr 1
  apply Web.chi_congr
  constructor
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨(Web.reindex_adm e).2 ⟨h2, fun b hb => ?_⟩, rfl⟩
    exact ((Web.reindex_adm e).1 h1).2 b hb
  · rintro ⟨h1, rfl⟩
    refine ⟨?_, ((Web.reindex_adm e).1 h1).1, rfl⟩
    refine (Web.reindex_adm e).2 ⟨?_, fun b hb => ((Web.reindex_adm e).1 h1).2 b hb⟩
    refine (close_adm (place.obj X) σ).2 ⟨(place_adm X σ).2 ((Web.reindex_adm e).1 h1).1, rfl⟩

/-- Spectator sewing commutes with the reflected left mate `leftHomEquiv`. -/
theorem sew_leftMate (e : A ↪ B) {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (f : leftClose.obj Y ⟶ X) :
    leftHomEquiv ((FoamCat.reindex (keepFoot e)).obj Y) ((FoamCat.reindex e).obj X)
        ((FoamCat.reindex e).map f) =
      sewToPlaced e (leftHomEquiv Y X f) := by
  apply FoamCat.hom_ext
  ext σ τ
  rw [leftMate_entry, sewToPlaced_entry, leftMate_entry, reindex_map_entry, mul_assoc]
  by_cases hf : f.val σ (τ ∘ Sum.inl) = 0
  · simp [hf]
  · have hfoot : σ (Y.web.next (Y.web.out (.inr ()))) = σ (Y.web.out (.inr ())) :=
      ((close_adm Y σ).1 (f.property.supported _ _ hf).1).2
    have hchi : (Web.chi (((leftClose.obj Y).web.reindex e).Adm σ) : R) =
        Web.chi ((Y.web.reindex (keepFoot e)).Adm σ) := by
      apply Web.chi_congr
      constructor
      · intro h
        have hY : Y.web.Adm σ := ((close_adm Y σ).1 ((Web.reindex_adm e).1 h).1).1
        refine (Web.reindex_adm (keepFoot e)).2 ⟨hY, fun c hc => ?_⟩
        cases c with
        | inl b => exact ((Web.reindex_adm e).1 h).2 b (fun ⟨a, ha⟩ => hc ⟨.inl a, by simp [ha]⟩)
        | inr u => exact (hc ⟨.inr u, rfl⟩).elim
      · intro h
        have hY : Y.web.Adm σ := ((Web.reindex_adm (keepFoot e)).1 h).1
        refine (Web.reindex_adm e).2 ⟨(close_adm Y σ).2 ⟨hY, hfoot⟩, fun b hb => ?_⟩
        exact ((Web.reindex_adm (keepFoot e)).1 h).2 (.inl b)
          (fun ⟨c, hc⟩ => by cases c with
            | inl a => exact hb ⟨a, Sum.inl.inj hc⟩
            | inr u => exact Sum.inr_ne_inl hc)
    rw [hchi]
    rfl

/-- Spectator sewing commutes with the inverse reflected left mate `(leftHomEquiv _ _).symm`. -/
theorem sew_leftUnmate (e : A ↪ B) {Y : FoamCat P k (B ⊕ Unit)} {X : FoamCat P k B}
    (g : Y ⟶ place.obj X) :
    (leftHomEquiv ((FoamCat.reindex (keepFoot e)).obj Y) ((FoamCat.reindex e).obj X)).symm
        (sewToPlaced e g) =
      (FoamCat.reindex e).map ((leftHomEquiv Y X).symm g) :=
  (leftHomEquiv _ _).injective
    (((leftHomEquiv _ _).apply_symm_apply _).trans
      ((congrArg (sewToPlaced e) ((leftHomEquiv Y X).apply_symm_apply g).symm).trans
        (sew_leftMate e ((leftHomEquiv Y X).symm g)).symm))

/-- Spectator sewing commutes with the inverse matrix mate `(matrixMate K L).inv`. -/
theorem sew_matrixUnmate (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (g : K.X ⟶ ((Cx.map close).obj L).X) :
    (fun i j => sewPlaced e (((matrixMate K L).inv.f g) i j)) =
      (matrixMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).inv.f
          ((FoamCat.reindex e).mapMat_.map g) := by
  refine funext fun i => funext fun j => ?_
  rw [matrixUnmate_entry, matrixUnmate_entry]
  exact sew_unmate e (g i j)

/-- Spectator sewing commutes with the reflected left matrix mate `leftMatrixMate`. -/
theorem sew_leftMatrixMate (e : A ↪ B) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (K : Cx (FoamCat P k B)) (f : ((Cx.map leftClose).obj L).X ⟶ K.X) :
    (leftMatrixMate ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)
        ((Cx.map (FoamCat.reindex e)).obj K)).hom.f
        ((FoamCat.reindex e).mapMat_.map f) =
      (fun i j => sewToPlaced e (((leftMatrixMate L K).hom.f f) i j)) := by
  refine funext fun i => funext fun j => ?_
  rw [leftMatrixMate_entry, leftMatrixMate_entry]
  exact sew_leftMate e (f i j)

/-- Refinement coherence on `matrixMate`: applying spectator sewing along `e` then `d`
matches the single composite sewing `d.trans e` after bending. -/
theorem sew_refinement_matrixMate (d : C ↪ A) (e : A ↪ B)
    (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (f : ((Cx.map place).obj K).X ⟶ L.X) :
    (FoamCat.reindex d).mapMat_.map ((FoamCat.reindex e).mapMat_.map ((matrixMate K L).hom.f f)) =
      (FoamCat.reindex (d.trans e)).mapMat_.map ((matrixMate K L).hom.f f) :=
  funext fun i => funext fun j => sew_refinement e d (((matrixMate K L).hom.f f) i j)

/-- Spectator reindexing commutes strictly with quantum shifts on `FoamCat`. -/
theorem reindex_shiftFunctor (e : A ↪ B) (q : ℤ) :
    FoamCat.shiftFunctor P k B q ⋙ FoamCat.reindex e =
      FoamCat.reindex e ⋙ FoamCat.shiftFunctor P k A q :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- Strict functor commutation between `close`, quantum shift `q`, and spectator reindexing. -/
theorem reindex_shift_close_functor (e : A ↪ B) (q : ℤ) :
    (close (P := P) (k := k) (B := B)) ⋙ FoamCat.shiftFunctor P k B q ⋙ FoamCat.reindex e =
      FoamCat.reindex (keepFoot e) ⋙ close ⋙ FoamCat.shiftFunctor P k A q := by
  refine Functor.hext (fun _ => rfl) (fun X Y f => heq_of_eq (FoamCat.hom_ext ?_))
  change ((X.web.reindex Function.Embedding.inl).reindex e).proj ⬝
      ((X.web.reindex Function.Embedding.inl).proj ⬝ f.val) =
    ((X.web.reindex (keepFoot e)).reindex Function.Embedding.inl).proj ⬝
      ((X.web.reindex (keepFoot e)).proj ⬝ f.val)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Web.reindex_proj_mul_proj, Web.reindex_proj_mul_proj]
  rfl

/-- Strict complex commutation between `close`, quantum shift `q`, and spectator reindexing. -/
theorem reindex_shift_close_complex (e : A ↪ B) (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ) :
    (Cx.map (FoamCat.reindex e)).obj ((FoamCat.shiftCx q).obj ((Cx.map close).obj L)) =
      (FoamCat.shiftCx q).obj
        ((Cx.map close).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)) :=
  let lift {F G : FoamCat P k (B ⊕ Unit) ⥤ FoamCat P k A} [F.Additive] [G.Additive]
      (h : F = G) : (Cx.map F).obj L = (Cx.map G).obj L := h ▸ rfl
  lift (reindex_shift_close_functor e q)

/-- Strict functor commutation between `close` and spectator reindexing on `FoamCat`. -/
theorem reindex_close_functor (e : A ↪ B) :
    (close (P := P) (k := k) (B := B)) ⋙ FoamCat.reindex e =
      FoamCat.reindex (keepFoot e) ⋙ close := by
  refine Functor.hext (fun _ => rfl) (fun X Y f => heq_of_eq (FoamCat.hom_ext ?_))
  change ((X.web.reindex Function.Embedding.inl).reindex e).proj ⬝
      ((X.web.reindex Function.Embedding.inl).proj ⬝ f.val) =
    ((X.web.reindex (keepFoot e)).reindex Function.Embedding.inl).proj ⬝
      ((X.web.reindex (keepFoot e)).proj ⬝ f.val)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Web.reindex_proj_mul_proj, Web.reindex_proj_mul_proj]
  rfl

/-- Strict complex commutation between `close` and spectator reindexing. -/
theorem reindex_close_complex (e : A ↪ B) (L : Cx (FoamCat P k (B ⊕ Unit))) :
    (Cx.map (FoamCat.reindex e)).obj ((Cx.map close).obj L) =
      (Cx.map close).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) :=
  let lift {F G : FoamCat P k (B ⊕ Unit) ⥤ FoamCat P k A} [F.Additive] [G.Additive]
      (h : F = G) : (Cx.map F).obj L = (Cx.map G).obj L := h ▸ rfl
  lift (reindex_close_functor e)

/-- Spectator sewing map on quantum-`q` placed Hom summands as a bigraded chain map. -/
def sewPlacedHomQ (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
      (FoamCat.homComplexQ ((Cx.map place).obj ((Cx.map (FoamCat.reindex e)).obj K))
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q) :=
  let φ := Cx.homComplexMap₀ (k := k) (FoamCat.reindex (keepFoot e))
    ((Cx.map place).obj K) ((FoamCat.shiftCx q).obj L)
  let ψ : GComplex.Hom (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
      ((Cx.homComplex₀ (k := k)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj ((Cx.map place).obj K))
        ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).qshift q) :=
    ⟨φ.f, φ.comm, fun h r => φ.deg_le h (r - q)⟩
  Eq.ndrec
    (motive := fun W => GComplex.Hom (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
      ((Cx.homComplex₀ (k := k) W
        ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).qshift q))
    ψ (reindex_place_complex e K)

private theorem ndrec_hom_left_f {C₀ : Type*} [Category.{0} C₀] [Preadditive C₀] [Linear k C₀]
    {X : GComplex k} {K₁ K₂ M : Cx C₀} (q : ℤ)
    (ψ : GComplex.Hom X ((Cx.homComplex₀ (k := k) K₁ M).qshift q))
    (hK : K₁ = K₂) (x : X.V) :
    (Eq.ndrec (motive := fun W => GComplex.Hom X ((Cx.homComplex₀ (k := k) W M).qshift q))
      ψ hK).f x =
      Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) W M).V) (ψ.f x) hK := by
  cases hK; rfl

private theorem ndrec_cx_left_eq {K₁ K₂ M : Cx (FoamCat P k (A ⊕ Unit))} {ι : Type}
    (hK : K₁ = K₂) (hι₁ : K₁.X.ι = ι) (hι₂ : K₂.X.ι = ι)
    (f : (Cx.homComplex₀ (k := k) K₁ M).V) (g : (Cx.homComplex₀ (k := k) K₂ M).V)
    (hval : ∀ (i : ι) (j : M.X.ι),
      HEq (f (hι₁.symm ▸ i) j).val (g (hι₂.symm ▸ i) j).val) :
    Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) W M).V) f hK = g := by
  cases hK
  cases hι₁
  refine funext fun i => funext fun j => FoamCat.hom_ext (eq_of_heq (hval i j))

/-- Entrywise evaluation of `sewPlacedHomQ`: every matrix entry is `sewPlaced e (f i j)`. -/
theorem sewPlacedHomQ_apply (e : A ↪ B) (K : Cx (FoamCat P k B))
    (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ)
    (f : (FoamCat.homComplexQ ((Cx.map place).obj K) L q).V) :
    (sewPlacedHomQ e K L q).f f = fun i j => sewPlaced e (f i j) := by
  let φ := Cx.homComplexMap₀ (k := k) (FoamCat.reindex (keepFoot e))
    ((Cx.map place).obj K) ((FoamCat.shiftCx q).obj L)
  let ψ : GComplex.Hom (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
      ((Cx.homComplex₀ (k := k)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj ((Cx.map place).obj K))
        ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).qshift q) :=
    ⟨φ.f, φ.comm, fun h r => φ.deg_le h (r - q)⟩
  change (Eq.ndrec (motive := fun W => GComplex.Hom (FoamCat.homComplexQ ((Cx.map place).obj K) L q)
    ((Cx.homComplex₀ (k := k) W
      ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).qshift q))
    ψ (reindex_place_complex e K)).f f = _
  rw [ndrec_hom_left_f]
  exact ndrec_cx_left_eq (reindex_place_complex e K) rfl rfl (ψ.f f)
    (fun i j => sewPlaced e (f i j)) (fun _ _ => HEq.rfl)

/-- Auxiliary un-transported closed Hom sewing map before shifting along
`reindex_shift_close_complex`. -/
def sewClosedHomQBase (e : A ↪ B) (K : Cx (FoamCat P k B))
    (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K ((Cx.map close).obj L) q)
      ((Cx.homComplex₀ (k := k) ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex e)).obj
          ((FoamCat.shiftCx q).obj ((Cx.map close).obj L)))).qshift q) :=
  let φ := Cx.homComplexMap₀ (k := k) (FoamCat.reindex e) K
    ((FoamCat.shiftCx q).obj ((Cx.map close).obj L))
  ⟨φ.f, φ.comm, fun h r => φ.deg_le h (r - q)⟩

/-- Entrywise linear map of spectator sewing on quantum-`q` closed Hom summands. -/
def sewClosedLinear (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (q : ℤ) :
    (FoamCat.homComplexQ K ((Cx.map close).obj L) q).V →ₗ[k]
      (FoamCat.homComplexQ ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map close).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)) q).V where
  toFun g i j :=
    FoamCat.homMk ((FoamCat.reindex e).map (g i j)).val ((FoamCat.reindex e).map (g i j)).property
  map_add' g₁ g₂ := funext fun i => funext fun j =>
    FoamCat.hom_ext (congrArg Subtype.val
      ((FoamCat.reindex e).map_add (f := g₁ i j) (g := g₂ i j)))
  map_smul' r g := funext fun i => funext fun j =>
    FoamCat.hom_ext (congrArg Subtype.val ((FoamCat.reindex e).map_smul r (g i j)))

/-- Heterogeneous equality of linear maps into equal target foam complexes from entrywise matrix
agreement. -/
theorem transportHomRight_heq {C₀ : Type} {X : GComplex k}
    {K M₁ M₂ : Cx (FoamCat P k C₀)} {ι : Type} (q : ℤ) (hM : M₁ = M₂)
    (hι₁ : M₁.X.ι = ι) (hι₂ : M₂.X.ι = ι)
    (ψ : GComplex.Hom X ((Cx.homComplex₀ (k := k) K M₁).qshift q))
    (f' : X.V →ₗ[k] ((Cx.homComplex₀ (k := k) K M₂).qshift q).V)
    (hf : ∀ (x : X.V) (i : K.X.ι) (j : ι),
      HEq (ψ.f x i (hι₁.symm ▸ j)).val (f' x i (hι₂.symm ▸ j)).val) :
    HEq ψ.f f' := by
  cases hM
  cases hι₁
  exact heq_of_eq (LinearMap.ext fun x => funext fun i => funext fun j =>
    FoamCat.hom_ext (eq_of_heq (hf x i j)))

/-- Transport a bigraded chain map along an equality of target finite foam complexes without
modifying its underlying linear map `f'`. -/
def transportHomRight {C₀ : Type} {X : GComplex k} {K M₁ M₂ : Cx (FoamCat P k C₀)}
    (q : ℤ) (hM : M₁ = M₂)
    (ψ : GComplex.Hom X ((Cx.homComplex₀ (k := k) K M₁).qshift q))
    (f' : X.V →ₗ[k] ((Cx.homComplex₀ (k := k) K M₂).qshift q).V)
    (hf : HEq ψ.f f') :
    GComplex.Hom X ((Cx.homComplex₀ (k := k) K M₂).qshift q) where
  f := f'
  comm := by cases hM; cases eq_of_heq hf; exact ψ.comm
  deg_le := by cases hM; cases eq_of_heq hf; exact ψ.deg_le

private theorem ndrec_cx_right_val {C₀ : Type} {K M₁ M₂ : Cx (FoamCat P k C₀)} {ι : Type}
    (hM : M₁ = M₂) (hι₁ : M₁.X.ι = ι) (hι₂ : M₂.X.ι = ι)
    (f : (Cx.homComplex₀ (k := k) K M₁).V) (i : K.X.ι) (j : ι) :
    HEq ((Eq.ndrec (motive := fun W => (Cx.homComplex₀ (k := k) K W).V) f hM)
        i (hι₂.symm ▸ j)).val
      (f i (hι₁.symm ▸ j)).val := by
  cases hM
  cases hι₁
  exact HEq.rfl

/-- Spectator sewing map on quantum-`q` closed Hom summands as a bigraded chain map. -/
def sewClosedHomQ (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K ((Cx.map close).obj L) q)
      (FoamCat.homComplexQ ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map close).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)) q) :=
  transportHomRight (k := k) q (reindex_shift_close_complex e L q)
    (sewClosedHomQBase e K L q) (sewClosedLinear e K L q)
    (transportHomRight_heq (k := k) q (reindex_shift_close_complex e L q) rfl rfl
      (sewClosedHomQBase e K L q) (sewClosedLinear e K L q) (fun _ _ _ => HEq.rfl))

/-- Entrywise matrix evaluation of `sewClosedHomQ`: each entry has the reindexed foam matrix. -/
theorem sewClosedHomQ_entry_val (e : A ↪ B) (K : Cx (FoamCat P k B))
    (L : Cx (FoamCat P k (B ⊕ Unit))) (q : ℤ)
    (g : (FoamCat.homComplexQ K ((Cx.map close).obj L) q).V) (i : K.X.ι) (j : L.X.ι) :
    ((sewClosedHomQ e K L q).f g i j).val = ((FoamCat.reindex e).map (g i j)).val :=
  rfl

/-- Spectator sewing commutes with `mateQ` in every quantum degree `q : ℤ`. -/
theorem sew_mateQ (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (q : ℤ) (f : (FoamCat.homComplexQ ((Cx.map place).obj K) L q).V) :
    (mateQ ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q).hom.f
        ((sewPlacedHomQ e K L q).f f) =
      (sewClosedHomQ e K L q).f ((mateQ K L q).hom.f f) := by
  refine funext fun i => funext fun j => FoamCat.hom_ext ?_
  have hp : (sewPlacedHomQ e K L q).f f = fun i j => sewPlaced e (f i j) :=
    sewPlacedHomQ_apply e K L q f
  have h1 := ndrec_chainIso_hom_f (k := k) q
    ((matrixMate K ((FoamCat.shiftCx q).obj L)).qshift q) (shift_close_complex L q) f
  have h2 := ndrec_chainIso_hom_f (k := k) q
    ((matrixMate ((Cx.map (FoamCat.reindex e)).obj K)
      ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).qshift q)
    (shift_close_complex ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q)
    (fun i j => sewPlaced e (f i j))
  have hLval : (((mateQ ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q).hom.f
        ((sewPlacedHomQ e K L q).f f)) i j).val =
      (((matrixMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((FoamCat.shiftCx q).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))).hom.f
          (fun i j => sewPlaced e (f i j))) i j).val := by
    rw [hp]
    have hstep := congrArg (fun M => (M i j).val) h2
    exact hstep.trans (eq_of_heq (ndrec_cx_right_val
      (shift_close_complex ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q) rfl rfl _ i j))
  have hRval : (((mateQ K L q).hom.f f) i j).val =
      (((matrixMate K ((FoamCat.shiftCx q).obj L)).hom.f f) i j).val := by
    have hstep := congrArg (fun M => (M i j).val) h1
    exact hstep.trans (eq_of_heq (ndrec_cx_right_val (shift_close_complex L q) rfl rfl _ i j))
  rw [hLval, sewClosedHomQ_entry_val, matrixMate_entry]
  have hsew : (homEquiv ((FoamCat.reindex e).obj (K.X.X i))
        ((FoamCat.reindex (keepFoot e)).obj (((FoamCat.shiftCx q).obj L).X.X j))
        (sewPlaced e (f i j))).val =
      ((FoamCat.reindex e).map (homEquiv (K.X.X i) (((FoamCat.shiftCx q).obj L).X.X j)
        (f i j))).val :=
    congrArg Subtype.val (sew_mate e (f i j))
  change (homEquiv ((FoamCat.reindex e).obj (K.X.X i))
      ((FoamCat.reindex (keepFoot e)).obj (((FoamCat.shiftCx q).obj L).X.X j))
      (sewPlaced e (f i j))).val = _
  rw [hsew]
  change ((K.X.X i).web.reindex e).proj ⬝
      (homEquiv (K.X.X i) (((FoamCat.shiftCx q).obj L).X.X j) (f i j)).val =
    ((K.X.X i).web.reindex e).proj ⬝ (((mateQ K L q).hom.f f) i j).val
  rw [hRval, matrixMate_entry]

/-- Full bigraded chain map of spectator sewing on placed Hom complexes. -/
def sewPlacedHom (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))) :
    GComplex.Hom (FoamCat.homComplex ((Cx.map place).obj K) L)
      (FoamCat.homComplex ((Cx.map place).obj ((Cx.map (FoamCat.reindex e)).obj K))
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)) :=
  GComplex.Hom.sumFamily (sewPlacedHomQ e K L)

/-- Full bigraded chain map of spectator sewing on closed Hom complexes. -/
def sewClosedHom (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))) :
    GComplex.Hom (FoamCat.homComplex K ((Cx.map close).obj L))
      (FoamCat.homComplex ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map close).obj ((Cx.map (FoamCat.reindex (keepFoot e))).obj L))) :=
  GComplex.Hom.sumFamily (sewClosedHomQ e K L)

private theorem sumFamily_comm_ext {ι : Type} {C₁ C₂ D₁ D₂ : ι → GComplex k}
    (F₁ : ∀ i, GComplex.Hom (C₁ i) (C₂ i)) (G₁ : ∀ i, GComplex.Hom (C₂ i) (D₂ i))
    (G₂ : ∀ i, GComplex.Hom (C₁ i) (D₁ i)) (F₂ : ∀ i, GComplex.Hom (D₁ i) (D₂ i))
    (h : ∀ i (x : (C₁ i).V), (G₁ i).f ((F₁ i).f x) = (F₂ i).f ((G₂ i).f x))
    (x : (GComplex.sum ι C₁).V) :
    (GComplex.Hom.sumFamily G₁).f ((GComplex.Hom.sumFamily F₁).f x) =
      (GComplex.Hom.sumFamily F₂).f ((GComplex.Hom.sumFamily G₂).f x) :=
  DFinsupp.ext fun i => h i ((show DirectSum ι (fun j => (C₁ j).V) from x) i)

/-- Full bigraded spectator sewing coherence: sewing along any spectator embedding commutes with
the graded radial mate on the entire bigraded Hom complex. -/
theorem sew_gradedMate (e : A ↪ B) (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
    (f : (FoamCat.homComplex ((Cx.map place).obj K) L).V) :
    (gradedMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.f
        ((sewPlacedHom e K L).f f) =
      (sewClosedHom e K L).f ((gradedMate K L).hom.f f) :=
  sumFamily_comm_ext (sewPlacedHomQ e K L)
    (fun q => (mateQ ((Cx.map (FoamCat.reindex e)).obj K)
      ((Cx.map (FoamCat.reindex (keepFoot e))).obj L) q).hom)
    (fun q => (mateQ K L q).hom) (sewClosedHomQ e K L) (sew_mateQ e K L) f

/-- Full bigraded spectator sewing coherence on cohomology: sewing commutes with the cohomology
isomorphism induced by `gradedMate`. -/
theorem sew_gradedMate_mapH (e : A ↪ B) (K : Cx (FoamCat P k B))
    (L : Cx (FoamCat P k (B ⊕ Unit)))
    (ξ : (FoamCat.homComplex ((Cx.map place).obj K) L).H) :
    (gradedMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.mapH
        ((sewPlacedHom e K L).mapH ξ) =
      (sewClosedHom e K L).mapH ((gradedMate K L).hom.mapH ξ) := by
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (sew_gradedMate e K L) ξ

/-- Unified Spectator Sewing Coherence Package bundling cup/cap preservation, right & reflected
left mate squares, refinement composition, and full bigraded Hom commutation. -/
structure SpectatorSewingCoherence (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (e : A ↪ B) : Prop where
  /-- Spectator sewing preserves the undotted birth `cup`. -/
  cupComm : ∀ X : FoamCat P k B,
    ((FoamCat.reindex e).map (cup X)).val = (cup ((FoamCat.reindex e).obj X)).val
  /-- Spectator sewing preserves the marked closing saddle `cap`. -/
  capComm : ∀ Y : FoamCat P k (B ⊕ Unit),
    sewPlaced e (cap Y) = cap ((FoamCat.reindex (keepFoot e)).obj Y)
  /-- Spectator sewing preserves the reflected left unit `leftUnit`. -/
  leftUnitComm : ∀ Y : FoamCat P k (B ⊕ Unit),
    sewToPlaced e (leftUnit Y) = leftUnit ((FoamCat.reindex (keepFoot e)).obj Y)
  /-- Spectator sewing preserves the reflected left counit `leftCounit`. -/
  leftCounitComm : ∀ X : FoamCat P k B,
    ((FoamCat.reindex e).map (leftCounit X)).val =
      (leftCounit ((FoamCat.reindex e).obj X)).val
  /-- Spectator sewing commutes with the right matrix mate. -/
  matrixMateComm : ∀ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
      (f : ((Cx.map place).obj K).X ⟶ L.X),
    (matrixMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.f
        (fun i j => sewPlaced e (f i j)) =
      (FoamCat.reindex e).mapMat_.map ((matrixMate K L).hom.f f)
  /-- Spectator sewing commutes with the reflected left matrix mate. -/
  leftMatrixMateComm : ∀ (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B))
      (f : ((Cx.map leftClose).obj L).X ⟶ K.X),
    (leftMatrixMate ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)
        ((Cx.map (FoamCat.reindex e)).obj K)).hom.f
        ((FoamCat.reindex e).mapMat_.map f) =
      (fun i j => sewToPlaced e (((leftMatrixMate L K).hom.f f) i j))
  /-- Spectator sewing commutes with the full bigraded graded mate on every chain. -/
  gradedMateComm : ∀ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))
      (f : (FoamCat.homComplex ((Cx.map place).obj K) L).V),
    (gradedMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.f
        ((sewPlacedHom e K L).f f) =
      (sewClosedHom e K L).f ((gradedMate K L).hom.f f)
  /-- Refinement coherence for any further spectator cut `d : C ↪ A`. -/
  refinement : ∀ {C : Type} (d : C ↪ A) {X Y : FoamCat P k B} (f : X ⟶ Y),
    (FoamCat.reindex d).map ((FoamCat.reindex e).map f) =
      (FoamCat.reindex (d.trans e)).map f

/-- Canonical Spectator Sewing Coherence Theorem for every spectator embedding `e : A ↪ B`. -/
theorem spectatorSewingCoherence (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (e : A ↪ B) : SpectatorSewingCoherence P k e where
  cupComm := sew_cup e
  capComm := sew_cap e
  leftUnitComm := sew_leftUnit e
  leftCounitComm := sew_leftCounit e
  matrixMateComm := sew_matrixMate e
  leftMatrixMateComm := sew_leftMatrixMate e
  gradedMateComm := sew_gradedMate e
  refinement {_} d {_ _} f := sew_refinement e d f

end SpectatorSewing

/-! ## Section 3: Annular Defect Connecting Line & Weight-One Invariant Vanishing Package -/

section AnnularDefectBoundary

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open TauCeti Matrix WithConv
open scoped ExoticS4.Annular

variable {k : Type} [Field k]

/-- Explicit lower-unipotent matrix `I + E_{10}` and its inverse `I - E_{10}`. -/
private def lowerTransvMat : Matrix (Fin 2) (Fin 2) k := !![1, 0; 1, 1]
private def lowerTransvInv : Matrix (Fin 2) (Fin 2) k := !![1, 0; -1, 1]

private theorem lowerTransvMat_mul_inv : lowerTransvMat (k := k) * lowerTransvInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerTransvMat, lowerTransvInv]

private theorem lowerTransvInv_mul_mat : lowerTransvInv (k := k) * lowerTransvMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerTransvMat, lowerTransvInv]

/-- Explicit algebra automorphism of `M₂(k)` given by conjugation by `I + E_{10}`. -/
private def lowerTransvectionAut :
    Matrix (Fin 2) (Fin 2) k ≃ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  let e : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun M => lowerTransvMat * M * lowerTransvInv
      invFun := fun M => lowerTransvInv * M * lowerTransvMat
      left_inv := fun M => by
        calc lowerTransvInv * (lowerTransvMat * M * lowerTransvInv) * lowerTransvMat
            = (lowerTransvInv * lowerTransvMat) * M * (lowerTransvInv * lowerTransvMat) := by
                simp only [Matrix.mul_assoc]
          _ = M := by rw [lowerTransvInv_mul_mat, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M => by
        calc lowerTransvMat * (lowerTransvInv * M * lowerTransvMat) * lowerTransvInv
            = (lowerTransvMat * lowerTransvInv) * M * (lowerTransvMat * lowerTransvInv) := by
                simp only [Matrix.mul_assoc]
          _ = M := by rw [lowerTransvMat_mul_inv, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun M N => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  AlgEquiv.ofLinearEquiv e (fun M N => by
    change lowerTransvMat * (M * N) * lowerTransvInv =
      (lowerTransvMat * M * lowerTransvInv) * (lowerTransvMat * N * lowerTransvInv)
    calc lowerTransvMat * (M * N) * lowerTransvInv
        = lowerTransvMat * M * 1 * N * lowerTransvInv := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = lowerTransvMat * M * (lowerTransvInv * lowerTransvMat) * N * lowerTransvInv := by
            rw [lowerTransvInv_mul_mat]
      _ = (lowerTransvMat * M * lowerTransvInv) * (lowerTransvMat * N * lowerTransvInv) := by
            simp only [Matrix.mul_assoc])

private theorem lowerTransvectionAut_upperRoot_ne :
    lowerTransvectionAut (k := k) (upperAdjointRoot k).val ≠ (upperAdjointRoot k).val := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hmul : (lowerTransvMat (k := k) * (upperAdjointRoot k).val * lowerTransvInv :
      Matrix (Fin 2) (Fin 2) k) 0 0 = -1 := by
    simp [lowerTransvMat, lowerTransvInv, upperAdjointRoot, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
  have hrhs : (upperAdjointRoot k).val 0 0 = 0 := by simp [upperAdjointRoot]
  have hlhs : (lowerTransvectionAut (k := k) (upperAdjointRoot k).val) 0 0 = -1 := hmul
  rw [hlhs, hrhs] at h00
  exact neg_ne_zero.mpr one_ne_zero h00

section ConnectingAndCohomology

variable {C : DGCat k} {one : C.Obj} {D : DefectRealization C one} (R : RadialBoundary D)

/-- The radial connecting map is nonzero because it hits the upper adjoint root. -/
theorem connecting_ne_zero : R.connecting ≠ 0 := by
  intro h
  obtain ⟨v, _, hne⟩ := R.connecting_hits_upper
  exact hne (by simp [h])

/-- Every vector in the range of `R.connecting` lies in the rotation-weight-one subspace of
`H²(R.Dplus)`. -/
theorem connecting_mem_weightOne
    (v : (DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) :
    R.connecting v ∈ D.coordinates.weightOne
      ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) := by
  have hm : R.connecting v ∈ LinearMap.range R.connecting := LinearMap.mem_range_self _ v
  rw [show LinearMap.range R.connecting = _ from R.boundary_range] at hm
  obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp hm
  rw [← hx]
  exact (R.adjoint.symm x).property

/-- Because the domain `H¹(R.comparisonCone)` is one-dimensional over the field `k` and
`R.connecting ≠ 0`, the connecting map is strictly injective. -/
theorem connecting_injective : Function.Injective R.connecting := by
  have hfin : Module.Finite k
      ((DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) :=
    Module.finite_of_finrank_pos (R.boundaryLine.symm ▸ Nat.zero_lt_one)
  have hrk := LinearMap.finrank_range_add_finrank_ker R.connecting
  rw [R.boundaryLine] at hrk
  have hrange_pos : 0 < Module.finrank k (LinearMap.range R.connecting) := by
    by_contra h0
    have hbot : LinearMap.range R.connecting = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v, _, hne⟩ := R.connecting_hits_upper
    have hmem : R.connecting v ∈ (⊥ : Submodule k _) := hbot ▸ LinearMap.mem_range_self _ v
    exact hne (by simpa using hmem)
  have hker0 : Module.finrank k (LinearMap.ker R.connecting) = 0 := by omega
  have hker_bot : LinearMap.ker R.connecting = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hker_bot

/-- The image of the radial connecting map has exact dimension `1`. -/
theorem connecting_range_finrank :
    Module.finrank k (LinearMap.range R.connecting) = 1 := by
  rw [LinearMap.finrank_range_of_inj (connecting_injective R), R.boundaryLine]

/-- There is a unique vector in `H¹(R.comparisonCone)` mapping to the upper adjoint root. -/
theorem connecting_upper_preimage_unique :
    ∃! v, R.connecting v = (R.adjoint.symm (upperAdjointRoot k)).val := by
  obtain ⟨v, hv, _⟩ := R.connecting_hits_upper
  exact ⟨v, hv, fun w hw => connecting_injective R (hw.trans hv.symm)⟩

/-- Pullback of the radial connecting map to `H²(D.defect)` via `R.degreeTwoIso.inv`. -/
def defectConnecting :
    ((DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) →ₗ[k]
      ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect) :=
  ((forget₂ D.coordinates.Rep (ModuleCat k)).map R.degreeTwoIso.inv).hom.comp R.connecting

/-- Applying `R.degreeTwoIso.hom` to `defectConnecting R v` recovers `R.connecting v`. -/
theorem degreeTwoIso_hom_defectConnecting
    (v : (DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) :
    R.degreeTwoIso.hom (defectConnecting R v) = R.connecting v := by
  change (R.degreeTwoIso.inv ≫ R.degreeTwoIso.hom) (R.connecting v) = R.connecting v
  rw [Iso.inv_hom_id]
  rfl

/-- The pulled-back connecting map into `H²(D.defect)` is injective. -/
theorem defectConnecting_injective : Function.Injective (defectConnecting R) := by
  intro u v huv
  apply connecting_injective R
  rw [← degreeTwoIso_hom_defectConnecting R u, ← degreeTwoIso_hom_defectConnecting R v, huv]

/-- The pulled-back connecting map hits a nonzero vector in `H²(D.defect)` whose image in
`H²(R.Dplus)` is the distinguished upper adjoint root. -/
theorem defectConnecting_hits_upper :
    ∃ v, R.degreeTwoIso.hom (defectConnecting R v) = (R.adjoint.symm (upperAdjointRoot k)).val ∧
      defectConnecting R v ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := R.connecting_hits_upper
  refine ⟨v, (degreeTwoIso_hom_defectConnecting R v).trans hv, fun hz => hne ?_⟩
  rw [← degreeTwoIso_hom_defectConnecting R v, hz, map_zero]

/-- Both `H²(R.Dplus)` and `H²(D.defect)` are nontrivial vector spaces. -/
theorem homology_two_nontrivial :
    Nontrivial ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) ∧
      Nontrivial ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect) := by
  obtain ⟨v, _, hne⟩ := R.connecting_hits_upper
  obtain ⟨w, _, hne'⟩ := defectConnecting_hits_upper R
  exact ⟨⟨⟨R.connecting v, 0, hne⟩⟩, ⟨⟨defectConnecting R w, 0, hne'⟩⟩⟩

/-- Constant-arc detection over any field `k`: there exists a constant projective arc `g` that
strictly moves the distinguished upper adjoint root vector in `H²(R.Dplus)`. -/
theorem exists_constantArc_moves_upperRoot :
    ∃ g : HopfAlgebra.points (R := k) (H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
        (CommAlgCat.of k k),
      Comodule.coactComponent (D.coordinates.constantArcCoordinate g).toLinearMap
        (R.adjoint.symm (upperAdjointRoot k)).val ≠
          (R.adjoint.symm (upperAdjointRoot k)).val := by
  let e := ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k k)
  let g := e.symm (lowerTransvectionAut (k := k))
  refine ⟨g, ?_⟩
  obtain ⟨m', hm', heq⟩ := R.adjoint_equivariant g (R.adjoint.symm (upperAdjointRoot k))
  intro hfix
  have hm'_eq : m' = R.adjoint.symm (upperAdjointRoot k) := Subtype.ext (hm'.trans hfix)
  rw [hm'_eq, LinearEquiv.apply_symm_apply] at heq
  have happ : e g (upperAdjointRoot k).val =
      lowerTransvectionAut (k := k) (upperAdjointRoot k).val :=
    congrArg (fun f => f (upperAdjointRoot k).val)
      (e.apply_symm_apply (lowerTransvectionAut (k := k)))
  exact lowerTransvectionAut_upperRoot_ne (k := k) (happ.symm.trans heq.symm)

/-- Over ANY field `k` (without needing `CharZero`), the upper adjoint root is NOT fixed by
the rational arc group `PGL2Arc k`. -/
theorem upperRoot_not_fixed :
    (show D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) from
        (R.adjoint.symm (upperAdjointRoot k)).val) ∉
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus)) := by
  intro hfix
  obtain ⟨g, hmove⟩ := exists_constantArc_moves_upperRoot R
  exact hmove (D.coordinates.constantArc_fixed _ _ hfix g)

/-- Low-degree cohomology vanishing of the cofiber `R.Dplus` in all degrees `n < 2`. -/
theorem Dplus_homology_isZero_lt_two (n : ℤ) (hn : n < 2) :
    IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep n).obj R.Dplus) := by
  have := R.cofiberBound
  exact R.Dplus.isZero_of_isGE 2 n hn

/-- Degree-zero cohomology pinning: the adjunction unit induces an isomorphism
`H⁰(unit) ≅ H⁰(D.defect)`. -/
def defectUnitDegreeZeroIso (R : RadialBoundary D) :
    (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.coordinates.unit ≅
      (DerivedCategory.homologyFunctor D.coordinates.Rep 0).obj D.defect := by
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  have hneg1 := Dplus_homology_isZero_lt_two R (-1) (by decide)
  have h0 := Dplus_homology_isZero_lt_two R 0 (by decide)
  haveI hm : Mono ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T R.unitTriangle (-1) 0).2
      (hneg1.eq_of_src _ _)
  haveI he : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T R.unitTriangle 0).2
      (h0.eq_of_tgt _ _)
  haveI := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁)
  exact asIso ((DerivedCategory.homologyFunctor D.coordinates.Rep 0).map T.mor₁)

/-- Degree-one cohomology vanishing of the defect: `H¹(D.defect) = 0`. -/
theorem defect_homology_one_isZero (R : RadialBoundary D) :
    IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect) := by
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  have unitLE : D.coordinates.unit.IsLE 0 := by
    dsimp [GradedArcCoordinates.unit]; infer_instance
  have hUnit := D.coordinates.unit.isZero_of_isLE 0 1 (by decide)
  have hDplus := Dplus_homology_isZero_lt_two R 1 (by decide)
  have he : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T R.unitTriangle 1).2
      (hDplus.eq_of_tgt _ _)
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).map T.mor₁)).mp
    (hUnit.eq_of_src _ _)

/-- Negative-degree cohomology vanishing of the defect: `Hⁿ(D.defect) = 0` for all `n < 0`. -/
theorem defect_homology_neg_isZero (R : RadialBoundary D) (n : ℤ) (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep n).obj D.defect) := by
  let T := Triangle.mk D.defectUnit R.toDplus R.unitBoundary
  have unitGE : D.coordinates.unit.IsGE 0 := by
    dsimp [GradedArcCoordinates.unit]; infer_instance
  have hUnit := D.coordinates.unit.isZero_of_isGE 0 n hn
  have hDplus := Dplus_homology_isZero_lt_two R n (by omega)
  have he : Epi ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T R.unitTriangle n).2
      (hDplus.eq_of_tgt _ _)
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_epi ((DerivedCategory.homologyFunctor D.coordinates.Rep n).map T.mor₁)).mp
    (hUnit.eq_of_src _ _)

/-- Perverse boundedness below: `D.defect.IsGE 0`. -/
theorem defect_isGE_zero (R : RadialBoundary D) : D.defect.IsGE 0 :=
  (DerivedCategory.isGE_iff D.defect 0).2 fun n hn => defect_homology_neg_isZero R n hn

section CharZeroInvariants

variable [CharZero k]

/-- Characterization of arc-fixed vectors in the connecting line: `R.connecting v` is fixed by
`PGL2Arc k` if and only if `v = 0`. -/
theorem connecting_mem_fixed_iff
    (v : (DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) :
    (show D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) from
        R.connecting v) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus)) ↔ v = 0 := by
  constructor
  · intro hv
    have hw := connecting_mem_weightOne R v
    have hz := R.weightOne_fixed_eq_zero ⟨R.connecting v, hw⟩ hv
    exact connecting_injective R ((congrArg Subtype.val hz).trans (map_zero R.connecting).symm)
  · rintro rfl
    rw [map_zero]
    exact zero_mem _

/-- Characterization of arc-fixed vectors in the pulled-back connecting line inside `H²(D.defect)`:
`defectConnecting R v` is fixed by `PGL2Arc k` if and only if `v = 0`. -/
theorem defectConnecting_mem_fixed_iff
    (v : (DerivedCategory.homologyFunctor (ModuleCat k) 1).obj R.comparisonCone) :
    (show D.coordinates.forgetGrading.obj
        ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect) from
        defectConnecting R v) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect)) ↔ v = 0 := by
  constructor
  · intro hv
    have hw : R.degreeTwoIso.hom (defectConnecting R v) ∈ D.coordinates.weightOne _ := by
      rw [degreeTwoIso_hom_defectConnecting]
      exact connecting_mem_weightOne R v
    have hz := R.fixed_eq_zero_of_weightOne (defectConnecting R v) hv hw
    exact defectConnecting_injective R (hz.trans (map_zero (defectConnecting R)).symm)
  · rintro rfl
    rw [map_zero]
    exact zero_mem _

/-- Submodule disjointness in `H²(R.Dplus)`: the rotation-weight-one subspace and the
`PGL2Arc k`-fixed subspace intersect trivially (`⊥`). -/
theorem weightOne_inf_fixed_eq_bot :
    D.coordinates.weightOne ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus) ⊓
      (Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus))).toSubmodule =
      ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxw, hxf⟩
  change x = 0
  exact congrArg Subtype.val (R.weightOne_fixed_eq_zero ⟨x, hxw⟩ hxf)

/-- Weight-one exhaustiveness criterion for `D.InvariantsVanish`: if every arc-fixed vector in
`H²(D.defect)` lands in rotation weight one of `H²(R.Dplus)`, then all degree-two arc invariants
of `D.defect` vanish. -/
theorem invariantsVanish_of_fixed_subset_weightOne
    (hexh : ∀ v : (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect,
      (show D.coordinates.forgetGrading.obj _ from v) ∈
        (Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
          (D.coordinates.forgetGrading.obj
            ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect))).toSubmodule →
      R.degreeTwoIso.hom v ∈ D.coordinates.weightOne _) :
    D.InvariantsVanish :=
  fun v hv => R.fixed_eq_zero_of_weightOne v hv (hexh v hv)

end CharZeroInvariants

end ConnectingAndCohomology

/-- Isomorphism constructor from the outer-mark power multiplicity bound. -/
def isoOfPowerMultiplicityBound
    {A M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (i : A ⟶ M) [Mono i] (T : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj T).IsSeparating)
    (finite : ∀ e, Module.Finite k (T e ⟶ M))
    (bound : ∀ e, Module.finrank k (T e ⟶ M) ≤ Module.finrank k (T e ⟶ A)) : A ≅ M :=
  haveI := isIso_of_power_multiplicity_bound i T separates finite bound
  asIso i

/-- Under the power multiplicity bound, the Hom `finrank`s for every test power are equal. -/
theorem finrank_eq_of_power_multiplicity_bound
    {A M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (i : A ⟶ M) [Mono i] (T : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (finite : ∀ e, Module.Finite k (T e ⟶ M))
    (bound : ∀ e, Module.finrank k (T e ⟶ M) ≤ Module.finrank k (T e ⟶ A)) (e : ℕ) :
    Module.finrank k (T e ⟶ A) = Module.finrank k (T e ⟶ M) := by
  have hle : Module.finrank k (T e ⟶ A) ≤ Module.finrank k (T e ⟶ M) := by
    have := finite e
    let post := Linear.rightComp k (T e) i
    have hinj : Function.Injective post := fun _ _ h => (cancel_mono i).mp h
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_le _
  exact le_antisymm hle (bound e)

/-- Cohomology comodule of an object in `DerivedCategory D.coordinates.Rep`. -/
def defectH {C : DGCat k} {one : C.Obj} (D : DefectRealization C one) (n : ℤ)
    (X : DerivedCategory D.coordinates.Rep) : D.coordinates.Rep :=
  (DerivedCategory.homologyFunctor D.coordinates.Rep n).obj X

/-- Constant-arc detection predicate: some constant projective arc strictly moves the upper
adjoint root vector in `H²(R.Dplus)`. -/
def ConstantArcMovesUpperRoot {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) : Prop :=
  ∃ g : HopfAlgebra.points (R := k) (H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)
      (CommAlgCat.of k k),
    Comodule.coactComponent (D.coordinates.constantArcCoordinate g).toLinearMap
      (R.adjoint.symm (upperAdjointRoot k)).val ≠
        (R.adjoint.symm (upperAdjointRoot k)).val

/-- Vanishing of rotation-weight-one `PGL2Arc k`-fixed vectors in `H²(R.Dplus)`. -/
def WeightOneFixedZero {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) : Prop :=
  ∀ x : D.coordinates.weightOne
    ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus),
    (show D.coordinates.forgetGrading.obj _ from x.val) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj R.Dplus)) →
    x = 0

/-- Vanishing of `PGL2Arc k`-fixed vectors in `H²(D.defect)` landing in rotation weight one of
`H²(R.Dplus)` under `R.degreeTwoIso`. -/
def DefectWeightOneFixedZero {C : DGCat k} {one : C.Obj} {D : DefectRealization C one}
    (R : RadialBoundary D) : Prop :=
  ∀ v : (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect,
    (show D.coordinates.forgetGrading.obj _ from v) ∈
      Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
        (D.coordinates.forgetGrading.obj
          ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect)) →
    R.degreeTwoIso.hom v ∈ D.coordinates.weightOne _ → v = 0

/-- Bundled Annular Defect Boundary & Weight-One Invariant Vanishing Package. -/
structure AnnularDefectBoundaryPackage [CharZero k] {C : DGCat k} {one : C.Obj}
    (D : DefectRealization C one) where
  /-- Underlying geometric & perverse-bounded radial boundary datum. -/
  boundary : RadialBoundary D
  /-- The annular unit cofiber bound holds for `D`. -/
  cofiberBound : D.CofiberBound
  /-- The defect is perverse-bounded below by `0`. -/
  defectIsGEZero : D.defect.IsGE 0
  /-- Degree-zero cohomology of the unit equals degree-zero cohomology of the defect. -/
  degreeZeroIso : defectH D 0 D.coordinates.unit ≅ defectH D 0 D.defect
  /-- Degree-one cohomology of the defect vanishes. -/
  degreeOneZero : IsZero (defectH D 1 D.defect)
  /-- Degree-two cohomology of the defect is isomorphic to that of `Dplus`. -/
  degreeTwoIso : defectH D 2 D.defect ≅ defectH D 2 boundary.Dplus
  /-- The connecting map is injective with 1-dimensional image hitting the upper root. -/
  connectingInj : Function.Injective boundary.connecting
  /-- Constant-arc detection: an explicit constant projective arc moves the upper root. -/
  constantArcMovesUpper : ConstantArcMovesUpperRoot boundary
  /-- Vanishing of rotation-weight-one `PGL2Arc k`-fixed vectors in `H²(Dplus)`. -/
  weightOneFixedZero : WeightOneFixedZero boundary
  /-- Weight-one vanishing of fixed vectors on the actual defect `H²(D.defect)`. -/
  defectFixedVanish : DefectWeightOneFixedZero boundary

/-- Construct the full annular defect boundary package from any `RadialBoundary D`. -/
def annularDefectBoundaryPackage [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (R : RadialBoundary D) :
    AnnularDefectBoundaryPackage D where
  boundary := R
  cofiberBound := R.cofiber
  defectIsGEZero := defect_isGE_zero R
  degreeZeroIso := defectUnitDegreeZeroIso R
  degreeOneZero := defect_homology_one_isZero R
  degreeTwoIso := R.degreeTwoIso
  connectingInj := connecting_injective R
  constantArcMovesUpper := exists_constantArc_moves_upperRoot R
  weightOneFixedZero := R.weightOne_fixed_eq_zero
  defectFixedVanish := R.fixed_eq_zero_of_weightOne

/-- Construct the full annular defect boundary package directly from `RadialBoundaryGeometry D`
and the low-degree finite rational comparison tests (`ofFiniteTests`). -/
def annularDefectBoundaryPackageOfFiniteTests [CharZero k] {C : DGCat k} {one : C.Obj}
    {D : DefectRealization C one} (G : RadialBoundaryGeometry D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle V hV n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (V : D.coordinates.Rep) (hV : Module.Finite k V),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle V hV n))) :
    AnnularDefectBoundaryPackage D :=
  annularDefectBoundaryPackage (G.ofFiniteTests surj inj)

end AnnularDefectBoundary

/-! ## Section 4: Pushforward Cone, Reduced Birth & Moving-Wire Flag Comparison Package -/

section PushforwardConeAndWire

section QuotientAndBirthTests

variable {k : Type*} [Field k]

/-- Strengthened closed-quotient isomorphism theorem: in addition to `IsIso (adj.homEquiv _ _ q)`,
the hypothesis eliminates the shifted branch and forces `Nonempty (j.obj L ≅ V)`. -/
theorem isIso_closed_quotient_pins_branch
    {P R : Type*} [Category* P] [Category* R] [Preadditive P] [Preadditive R] [Linear k P]
    {i : P ⥤ R} {j : R ⥤ P} [j.PreservesZeroMorphisms]
    (adj : i ⊣ j) {V shifted : P} {L : R}
    (quotient : i.obj V ⟶ L) (nonzero : quotient ≠ 0)
    (shifts : Nonempty (j.obj L ≅ V) ∨ Nonempty (j.obj L ≅ shifted))
    (negative : Subsingleton (V ⟶ shifted))
    (scalar : ∀ f : V ⟶ V, ∃ r : k, f = r • 𝟙 V) :
    IsIso (adj.homEquiv _ _ quotient) ∧ Nonempty (j.obj L ≅ V) := by
  have hiso := isIso_closed_quotient adj quotient nonzero shifts negative scalar
  exact ⟨hiso, ⟨(asIso (adj.homEquiv _ _ quotient)).symm⟩⟩

/-- Scalar pinning on the closed quotient: for any identification `e : j.obj L ≅ V`, the bent
quotient composed with `e.hom` is a nonzero scalar multiple of `𝟙 V`. -/
theorem closed_quotient_nonzero_scalar
    {P R : Type*} [Category* P] [Category* R] [Preadditive P] [Preadditive R] [Linear k P]
    {i : P ⥤ R} {j : R ⥤ P} [j.PreservesZeroMorphisms]
    (adj : i ⊣ j) {V : P} {L : R}
    (quotient : i.obj V ⟶ L) (nonzero : quotient ≠ 0)
    (e : j.obj L ≅ V) (scalar : ∀ f : V ⟶ V, ∃ r : k, f = r • 𝟙 V) :
    ∃ r : k, r ≠ 0 ∧ adj.homEquiv _ _ quotient ≫ e.hom = r • 𝟙 V := by
  obtain ⟨r, hr⟩ := scalar (adj.homEquiv _ _ quotient ≫ e.hom)
  refine ⟨r, ?_, hr⟩
  intro h0
  have hzero : adj.homEquiv _ _ quotient = 0 :=
    (cancel_mono e.hom).mp (by simpa [h0] using hr)
  exact nonzero ((adj.homEquiv _ _).injective
    (hzero.trans (by simp [Adjunction.homEquiv_unit])))

section ReducedBirthDualTest

variable {k R B : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Pigments R}
  {V A : Type*} [Category* V] [Preadditive V] [HasBinaryBiproducts V]
  [Category* A] [Preadditive A] [HasZeroObject A] [HasZeroObject V]
  [HasShift A ℤ] [HasShift V ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor V n).Additive]
  [Pretriangulated A] [Pretriangulated V]
  (F : FoamCat₀ P k B ⥤ V) [F.Additive]

local notation "Q" => FoamCat₀.reduce P k B

omit [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive]
  [Pretriangulated V] in
/-- First and second biproduct projections of the realized reduced birth equal the
shift-cancelling cylinder and zero respectively. -/
theorem realizedBirth_projections (X : FoamCat P k B) :
    let split := ((Q ⋙ F).mapIso (closedCircleIso X)) ≪≫
      Fibre.realizedCircle F (X.shiftBy (-1))
    (F.map (Fibre.adjunction.unit.app ((Q).obj X)) ≫ split.hom ≫ biprod.fst =
        (Q ⋙ F).map (Fibre.unitCylinder X)) ∧
      (F.map (Fibre.adjunction.unit.app ((Q).obj X)) ≫ split.hom ≫ biprod.snd = 0) := by
  obtain ⟨first, second⟩ := Fibre.unit_components X
  refine ⟨?_, ?_⟩
  · change F.map (Fibre.adjunction.unit.app ((Q).obj X)) ≫
      ((Q ⋙ F).map (closedCircleIso X).hom ≫
        biprod.lift ((Q ⋙ F).map (X.shiftBy (-1)).circleDotCap)
          ((Q ⋙ F).map (X.shiftBy (-1)).circleCap)) ≫ biprod.fst = _
    simp only [Category.assoc, biprod.lift_fst]
    simpa only [Functor.map_comp, Functor.comp_map] using congrArg F.map first
  · change F.map (Fibre.adjunction.unit.app ((Q).obj X)) ≫
      ((Q ⋙ F).map (closedCircleIso X).hom ≫
        biprod.lift ((Q ⋙ F).map (X.shiftBy (-1)).circleDotCap)
          ((Q ⋙ F).map (X.shiftBy (-1)).circleCap)) ≫ biprod.snd = 0
    simp only [Category.assoc, biprod.lift_snd]
    simpa only [Functor.map_comp, Functor.comp_map, F.map_zero] using congrArg F.map second

/-- Combined dual pushforward & line-twisted cone test on a single distinguished triangle `T`
in `A`, bundling `coneOfMarkedBirth`, `zero_of_marked_quotient`, and branch elimination. -/
structure FlagConeDualTestResult (T : Triangle A) (push twist : A ⥤ V)
    (X : FoamCat P k B) (U : FoamCat₀ P k B) (L : FoamCat₀ P k (B ⊕ Unit)) where
  /-- The untwisted pushforward identifies `T.obj₃` with the shifted summand of the birth. -/
  untwistedConeIso : push.obj T.obj₃ ≅ (Q ⋙ F).obj ((X.shiftBy (-1)).shiftBy (-1))
  /-- The line-twisted pushforward annihilates the cone `T.obj₃`. -/
  twistedConeZero : IsZero (twist.obj T.obj₃)
  /-- The line-twisted first arrow is an isomorphism. -/
  twistedMorOneIso : IsIso (twist.map T.mor₁)
  /-- The first shift branch `Fibre.close.obj L ≅ U` is pinned. -/
  branchPinned : Nonempty (Fibre.close.obj L ≅ U)

/-- Simultaneous untwisted and line-twisted flag-cone detection theorem on a distinguished
triangle `T`, unifying `RadialPushforwardTests` and `RadialBirthTest`. -/
def flagConeDualTest (T : Triangle A) (hT : T ∈ distTriang A)
    (push twist : A ⥤ V) [push.CommShift ℤ] [push.IsTriangulated]
    [twist.CommShift ℤ] [twist.IsTriangulated]
    (X : FoamCat P k B)
    (birthChart : Arrow.mk (push.map T.mor₁) ≅
      Arrow.mk (F.map (Fibre.adjunction.unit.app ((Q).obj X))))
    {U Ushift : FoamCat₀ P k B} {L : FoamCat₀ P k (B ⊕ Unit)}
    (quotient : Fibre.place.obj U ⟶ L) (nonzero : quotient ≠ 0)
    (shifts : Nonempty (Fibre.close.obj L ≅ U) ∨ Nonempty (Fibre.close.obj L ≅ Ushift))
    (negative : Subsingleton (U ⟶ Ushift)) (scalar : ∀ f : U ⟶ U, ∃ r : k, f = r • 𝟙 U)
    (quotChart : Arrow.mk (twist.map T.mor₁) ≅
      Arrow.mk (F.map (Fibre.adjunction.homEquiv _ _ quotient))) :
    FlagConeDualTestResult F T push twist X U L := by
  have ⟨hiso, hbranch⟩ := isIso_closed_quotient_pins_branch Fibre.adjunction quotient nonzero
    shifts negative scalar
  have htwIso : IsIso (twist.map T.mor₁) :=
    (Arrow.isIso_iff_isIso_of_isIso quotChart.hom).mpr
      (inferInstanceAs (IsIso (F.map (Fibre.adjunction.homEquiv _ _ quotient))))
  exact
    { untwistedConeIso := Fibre.coneOfMarkedBirth F X T hT push birthChart
      twistedConeZero :=
        Fibre.zero_of_marked_quotient F T hT twist quotient nonzero shifts negative scalar quotChart
      twistedMorOneIso := htwIso
      branchPinned := hbranch }

end ReducedBirthDualTest

end QuotientAndBirthTests

section AffineWeylAndMovingWire

open Matrix PowerSeries

section AffineWeylAlgebra

variable {A : Type} [CommRing A]

/-- Determinant of the pole-cleared affine Weyl matrix equals `-c * X`. -/
theorem affineWeyl_det (c : Aˣ) :
    Matrix.det (affineWeyl c) = -(PowerSeries.C (c : A) * PowerSeries.X) := by
  simp [affineWeyl, Matrix.det_fin_two]

/-- The pole-cleared affine Weyl matrix is traceless. -/
theorem affineWeyl_trace (c : Aˣ) : Matrix.trace (affineWeyl c) = 0 := by
  simp [affineWeyl, Matrix.trace, Fin.sum_univ_two]

/-- Left multiplication by the pole-cleared affine Weyl matrix is injective over any commutative
ring `A` (complementing right injectivity `mul_affineWeyl_injective`). -/
theorem affineWeyl_mul_injective (c : Aˣ) :
    Function.Injective (affineWeyl c * ·) := by
  intro M N h
  have scaled := congrArg (fun m => affineWeyl c * m) h
  simp only [← Matrix.mul_assoc, affineWeyl_sq, Matrix.smul_mul, Matrix.one_mul] at scaled
  exact Matrix.ext fun i j => PowerSeries.X_mul_cancel
    ((c.isUnit.map PowerSeries.C).mul_left_cancel
      (by simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
        using congrFun (congrFun scaled i) j))

/-- Even powers of the pole-cleared affine Weyl matrix are scalar multiples of the identity. -/
theorem affineWeyl_pow_two_mul (c : Aˣ) (m : ℕ) :
    (affineWeyl c) ^ (2 * m) =
      (PowerSeries.C ((c : A) ^ m) * PowerSeries.X ^ m) •
        (1 : Matrix (Fin 2) (Fin 2) (PowerSeries A)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, ih, sq, affineWeyl_sq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    rw [pow_succ, map_mul, pow_succ]
    ring

/-- Converse affine Weyl intertwining law: conjugating a lower root jet of order `n + 1`
(scaled by `c`) produces the upper root jet of order `n`. -/
theorem affineWeyl_wireRoot_lower (c : Aˣ) (a : A) (n : ℕ) :
    affineWeyl c * (wireRoot (i := 1) (j := 0) (by decide) (n + 1) ((c : A) * a)).val.val =
      (wireRoot (i := 0) (j := 1) (by decide) n a).val.val * affineWeyl c := by
  have h1 : (wireRoot (i := 0) (j := 1) (by decide) n a).val.val =
      !![1, PowerSeries.C a * X ^ n; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wireRoot, Matrix.transvection, Matrix.single]
  have h2 : (wireRoot (i := 1) (j := 0) (by decide) (n + 1) ((c : A) * a)).val.val =
      !![1, 0; PowerSeries.C ((c : A) * a) * X ^ (n + 1), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wireRoot, Matrix.transvection, Matrix.single]
  have hcoeff : PowerSeries.C (c : A) * PowerSeries.C a * X ^ (n + 1) =
      PowerSeries.C a * X ^ n * (PowerSeries.C (c : A) * X) := by ring
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineWeyl, hcoeff]

end AffineWeylAlgebra

section FlagSubgroupAndReflection

variable {k : Type} [Field k]
variable {C : DGCat k} {one positive : C.Obj}
variable {H : AugmentedHeart C one positive}

/-- The identity point lies in the Iwahori flag `W.Flag A`. -/
def flagOne (W : HeartReconstruction H) (A : CommAlgCat k) : W.Flag A :=
  ⟨1, by
    change constantCoeff ((W.nu.hom.app A 1).val.val 1 0) = 0
    rw [map_one]
    change constantCoeff ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries A)) 1 0) = 0
    simp⟩

/-- The Iwahori flag `W.Flag A` is closed under group multiplication. -/
def flagMul {W : HeartReconstruction H} {A : CommAlgCat k} (x y : W.Flag A) : W.Flag A :=
  ⟨x.val * y.val, by
    have hmul : (W.nu.hom.app A (x.val * y.val)).val.val =
        (W.nu.hom.app A x.val).val.val * (W.nu.hom.app A y.val).val.val := by
      rw [map_mul]; rfl
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul,
      x.property, y.property, zero_mul, mul_zero, add_zero]⟩

/-- Functorial base change of flag points along any morphism `f : A ⟶ B` in `CommAlgCat k`. -/
def flagMap {W : HeartReconstruction H} {A B : CommAlgCat k} (f : A ⟶ B) (x : W.Flag A) :
    W.Flag B :=
  ⟨W.Pi.map f x.val, by
    have hnat : W.nu.hom.app B (W.Pi.map f x.val) =
        (ArcGroup.Jg k).map f (W.nu.hom.app A x.val) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.hom.naturality f)) x.val
    rw [hnat]
    change constantCoeff (PowerSeries.map f.hom.toRingHom ((W.nu.hom.app A x.val).val.val 1 0)) = 0
    rw [PowerSeries.constantCoeff_map, x.property, map_zero]⟩

private theorem nu_app_injective (W : HeartReconstruction H) (A : CommAlgCat k) :
    Function.Injective (W.nu.hom.app A) := by
  intro x y h
  have hx := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.hom_inv_id_app A)) x
  have hy := DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.hom_inv_id_app A)) y
  change (W.nu.inv.app A) ((W.nu.hom.app A) x) = x at hx
  change (W.nu.inv.app A) ((W.nu.hom.app A) y) = y at hy
  rw [← hx, ← hy, h]

/-- Involutivity of `R.reflection A` given `R : RadialWireComparison W`: the pole-cleared
intertwining equation forces `R.reflection A (R.reflection A x) = x` for every coefficient algebra
`A` and flag point `x`. -/
theorem reflection_involutive {W : HeartReconstruction H} (R : RadialWireComparison W)
    (A : CommAlgCat k) (x : W.Flag A) :
    R.reflection A (R.reflection A x) = x := by
  let c := Units.map (algebraMap k A |>.toMonoidHom) R.weylConst
  have h1 := R.intertwines A x
  have h2 := R.intertwines A (R.reflection A x)
  have hsq : affineWeyl c * affineWeyl c * (W.nu.hom.app A x.val).val.val =
      (W.nu.hom.app A (R.reflection A (R.reflection A x)).val).val.val *
        (affineWeyl c * affineWeyl c) := by
    calc affineWeyl c * affineWeyl c * (W.nu.hom.app A x.val).val.val
        = affineWeyl c * (affineWeyl c * (W.nu.hom.app A x.val).val.val) := by
            rw [Matrix.mul_assoc]
      _ = affineWeyl c * ((W.nu.hom.app A (R.reflection A x).val).val.val * affineWeyl c) := by
            rw [h1]
      _ = (affineWeyl c * (W.nu.hom.app A (R.reflection A x).val).val.val) * affineWeyl c := by
            rw [Matrix.mul_assoc]
      _ = ((W.nu.hom.app A (R.reflection A (R.reflection A x)).val).val.val * affineWeyl c) *
            affineWeyl c := by rw [h2]
      _ = (W.nu.hom.app A (R.reflection A (R.reflection A x)).val).val.val *
            (affineWeyl c * affineWeyl c) := by rw [Matrix.mul_assoc]
  rw [affineWeyl_sq, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hsq
  have hmat : (W.nu.hom.app A (R.reflection A (R.reflection A x)).val).val.val =
      (W.nu.hom.app A x.val).val.val :=
    Matrix.ext fun i j => PowerSeries.X_mul_cancel
      ((c.isUnit.map PowerSeries.C).mul_left_cancel
        (by simpa only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
          using (congrFun (congrFun hsq i) j).symm))
  exact Subtype.ext (nu_app_injective W A (Subtype.ext (Units.ext hmat)))

/-- `R.reflection A` fixes the identity flag point `flagOne W A`. -/
theorem reflection_one {W : HeartReconstruction H} (R : RadialWireComparison W)
    (A : CommAlgCat k) :
    R.reflection A (flagOne W A) = flagOne W A := by
  let c := Units.map (algebraMap k A |>.toMonoidHom) R.weylConst
  have h := R.intertwines A (flagOne W A)
  have h1 : (W.nu.hom.app A (flagOne W A).val).val.val = 1 := by
    change (W.nu.hom.app A 1).val.val = 1
    rw [map_one]; rfl
  rw [h1, Matrix.mul_one] at h
  have hmat : (W.nu.hom.app A (R.reflection A (flagOne W A)).val).val.val =
      (W.nu.hom.app A (flagOne W A).val).val.val := by
    rw [h1]
    exact mul_affineWeyl_injective c (h.symm.trans (Matrix.one_mul _).symm)
  exact Subtype.ext (nu_app_injective W A (Subtype.ext (Units.ext hmat)))

/-- `R.reflection A` is a multiplicative homomorphism on the Iwahori flag `W.Flag A`. -/
theorem reflection_mul {W : HeartReconstruction H} (R : RadialWireComparison W)
    (A : CommAlgCat k) (x y : W.Flag A) :
    R.reflection A (flagMul x y) = flagMul (R.reflection A x) (R.reflection A y) := by
  let c := Units.map (algebraMap k A |>.toMonoidHom) R.weylConst
  have hxy := R.intertwines A (flagMul x y)
  have hx := R.intertwines A x
  have hy := R.intertwines A y
  have hmul1 : (W.nu.hom.app A (flagMul x y).val).val.val =
      (W.nu.hom.app A x.val).val.val * (W.nu.hom.app A y.val).val.val := by
    change (W.nu.hom.app A (x.val * y.val)).val.val = _
    rw [map_mul]; rfl
  have hmul2 : (W.nu.hom.app A (flagMul (R.reflection A x) (R.reflection A y)).val).val.val =
      (W.nu.hom.app A (R.reflection A x).val).val.val *
        (W.nu.hom.app A (R.reflection A y).val).val.val := by
    change (W.nu.hom.app A ((R.reflection A x).val * (R.reflection A y).val)).val.val = _
    rw [map_mul]; rfl
  have heq : (W.nu.hom.app A (R.reflection A (flagMul x y)).val).val.val * affineWeyl c =
      (W.nu.hom.app A (flagMul (R.reflection A x) (R.reflection A y)).val).val.val *
        affineWeyl c := by
    rw [← hxy, hmul1, hmul2, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, ← Matrix.mul_assoc]
  exact Subtype.ext (nu_app_injective W A (Subtype.ext (Units.ext
    (mul_affineWeyl_injective c heq))))

/-- `R.reflection` is natural with respect to base change `f : A ⟶ B` in `CommAlgCat k`. -/
theorem reflection_natural {W : HeartReconstruction H} (R : RadialWireComparison W)
    {A B : CommAlgCat k} (f : A ⟶ B) (x : W.Flag A) :
    flagMap f (R.reflection A x) = R.reflection B (flagMap f x) := by
  let cA := Units.map (algebraMap k A |>.toMonoidHom) R.weylConst
  let cB := Units.map (algebraMap k B |>.toMonoidHom) R.weylConst
  have hmapW : (affineWeyl cA).map (PowerSeries.map f.hom.toRingHom) = affineWeyl cB := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [affineWeyl, cA, cB, PowerSeries.map_C]
  have hmap_mul (M N : Matrix (Fin 2) (Fin 2) (PowerSeries A)) :
      (M * N).map (PowerSeries.map f.hom.toRingHom) =
        M.map (PowerSeries.map f.hom.toRingHom) * N.map (PowerSeries.map f.hom.toRingHom) :=
    Matrix.ext fun i j => by simp [Matrix.mul_apply, map_mul]
  have hnat (y : W.Flag A) :
      (W.nu.hom.app B (flagMap f y).val).val.val =
        ((W.nu.hom.app A y.val).val.val).map (PowerSeries.map f.hom.toRingHom) := by
    have hn : W.nu.hom.app B (W.Pi.map f y.val) =
        (ArcGroup.Jg k).map f (W.nu.hom.app A y.val) :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.hom.naturality f)) y.val
    change (W.nu.hom.app B (W.Pi.map f y.val)).val.val = _
    rw [hn]; rfl
  have hpush := congrArg (Matrix.map · (PowerSeries.map f.hom.toRingHom)) (R.intertwines A x)
  rw [hmap_mul, hmap_mul, hmapW, ← hnat x, ← hnat (R.reflection A x)] at hpush
  have hB := R.intertwines B (flagMap f x)
  have hmat := mul_affineWeyl_injective cB (hpush.symm.trans hB)
  exact Subtype.ext (nu_app_injective W B (Subtype.ext (Units.ext hmat)))

/-- The reflected upper flag jet specializes to the identity over the residue coefficient field. -/
theorem reflectedUpperJet_reduce {W : HeartReconstruction H} (R : RadialWireComparison W) :
    W.Pi.map (wireResidue k) (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val =
      1 := by
  have h := congrArg Subtype.val
    (reflection_natural R (wireResidue k) (RadialWireComparison.upperFlagJet W))
  have hred : flagMap (wireResidue k) (RadialWireComparison.upperFlagJet W) =
      flagOne W (CommAlgCat.of k k) :=
    Subtype.ext W.upperJet_reduce
  rw [hred, reflection_one] at h
  exact h

/-- Order-three fiber evaluation of the reflected upper jet: in `W.wire 2`, the reflected jet
maps basis vector `(0, 0)` to coefficient `c · ε` on `(1, 2)`. -/
theorem reflectedUpperJet_eval_wire2 {W : HeartReconstruction H} (R : RadialWireComparison W) :
    (W.wireBasis 2 |>.baseChange (wireDual k)).repr
      (H.actOn (wireDual k)
        (W.act (wireDual k) (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val)
        (W.wire 2) ((W.wireBasis 2 |>.baseChange (wireDual k)) (0, 0))) (1, 2) =
      TrivSqZeroExt.inr (R.weylConst : k) := by
  rw [W.nu_eval (wireDual k) _ 2 1 0 2 0, R.reflectedUpperJet_read]
  simp [lowerWireJet, wireRoot, Matrix.transvection]

/-- Order-two fiber evaluation separates the reflected jet from the original upper jet:
in `W.wire 1`, the reflected jet has zero `(0, 1)` entry on `(1, 0)` (whereas `W.upperJet`
has `ε`). -/
theorem reflectedUpperJet_eval_wire1_zero {W : HeartReconstruction H} (R : RadialWireComparison W) :
    (W.wireBasis 1 |>.baseChange (wireDual k)).repr
      (H.actOn (wireDual k)
        (W.act (wireDual k) (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val)
        (W.wire 1) ((W.wireBasis 1 |>.baseChange (wireDual k)) (1, 0))) (0, 1) = 0 := by
  rw [W.nu_eval (wireDual k) _ 1 0 1 1 0, R.reflectedUpperJet_read]
  simp [lowerWireJet, wireRoot, Matrix.transvection]

/-- The reflected upper jet is strictly nontrivial (distinct from `1`). -/
theorem reflectedUpperJet_ne_one {W : HeartReconstruction H} (R : RadialWireComparison W) :
    (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ 1 := by
  intro h
  have hev := reflectedUpperJet_eval_wire2 R
  rw [h, W.nu_eval (wireDual k) 1 2 1 0 2 0, map_one] at hev
  have hz : (0 : DualNumber k) = TrivSqZeroExt.inr (R.weylConst : k) := by
    simpa using hev
  have hc : (R.weylConst : k) = 0 := by
    have := congrArg TrivSqZeroExt.snd hz
    simpa using this.symm
  exact R.weylConst.ne_zero hc

/-- The reflection strictly moves the upper flag jet off itself (`r(upperJet) ≠ upperJet`). -/
theorem reflectedUpperJet_ne_upperJet {W : HeartReconstruction H} (R : RadialWireComparison W) :
    (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ W.upperJet := by
  intro h
  have h1 := reflectedUpperJet_eval_wire1_zero R
  rw [h, W.upperJet_eval] at h1
  have h10 : (1 : k) = 0 := by
    have := congrArg TrivSqZeroExt.snd h1
    simp at this
  exact one_ne_zero h10

/-- Bundled Moving-Wire Flag Comparison & Iwahori Reflection Package. -/
structure MovingWireFlagPackage (W : HeartReconstruction H) where
  /-- The underlying radial wire comparison datum. -/
  wire : RadialWireComparison W
  /-- The reconstructed heart detects the based first upper root jet. -/
  detectsUpper : DetectsWireJet W.nu.hom
  /-- The flag reflection is an involution on every coefficient algebra. -/
  reflInvolutive : ∀ (A : CommAlgCat k) (x : W.Flag A),
    wire.reflection A (wire.reflection A x) = x
  /-- The flag reflection fixes the identity on every coefficient algebra. -/
  reflOne : ∀ A : CommAlgCat k, wire.reflection A (flagOne W A) = flagOne W A
  /-- The flag reflection is multiplicative on the Iwahori flag subgroup. -/
  reflMul : ∀ (A : CommAlgCat k) (x y : W.Flag A),
    wire.reflection A (flagMul x y) = flagMul (wire.reflection A x) (wire.reflection A y)
  /-- The flag reflection is natural in the coefficient algebra. -/
  reflNatural : ∀ {A B : CommAlgCat k} (f : A ⟶ B) (x : W.Flag A),
    flagMap f (wire.reflection A x) = wire.reflection B (flagMap f x)
  /-- Reading the reflected upper flag jet yields `lowerWireJet k wire.weylConst`. -/
  reflectedRead :
    W.nu.hom.app (wireDual k)
      (wire.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val =
      lowerWireJet k wire.weylConst
  /-- The reflected upper jet is based at `1` over the residue field. -/
  reflectedReduce :
    W.Pi.map (wireResidue k)
      (wire.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val = 1
  /-- The reflected upper jet is nontrivial and strictly distinct from `W.upperJet`. -/
  reflectedNontrivialAndDistinct :
    (wire.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ 1 ∧
      (wire.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ W.upperJet

/-- Construct the full moving-wire flag package from any `RadialWireComparison W`. -/
def movingWireFlagPackage {W : HeartReconstruction H} (R : RadialWireComparison W) :
    MovingWireFlagPackage W where
  wire := R
  detectsUpper := W.detectsWireJet
  reflInvolutive := reflection_involutive R
  reflOne := reflection_one R
  reflMul := reflection_mul R
  reflNatural := reflection_natural R
  reflectedRead := R.reflectedUpperJet_read
  reflectedReduce := reflectedUpperJet_reduce R
  reflectedNontrivialAndDistinct := ⟨reflectedUpperJet_ne_one R, reflectedUpperJet_ne_upperJet R⟩

end FlagSubgroupAndReflection

end AffineWeylAndMovingWire

end PushforwardConeAndWire

/-! ## Section 5: Master Unifying Assembly Theorems -/

section MasterAssembly

open TauCeti

/-- Master Unifying Package combining all four radial adjunction, spectator sewing, annular
defect boundary, and moving-wire flag-cone assemblies. -/
structure RadialAdjunctionDefectMasterPackage
    {k R A B : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    (P : Pigments R) (e : A ↪ B)
    {C : DGCat k} {one positive : C.Obj}
    (D : DefectRealization C one)
    {H : AugmentedHeart C one positive} (W : HeartReconstruction H) where
  /-- Section 1: Two-sided generic & special-fibre routed radial adjunction package. -/
  twoSided : TwoSidedRadialAdjunctionPackage P k B
  /-- Section 2: Spectator sewing coherence package along `e : A ↪ B`. -/
  sewing : SpectatorSewingCoherence P k e
  /-- Section 3: Annular defect connecting line, cohomology pinning & invariant vanishing. -/
  defectBoundary : AnnularDefectBoundaryPackage D
  /-- Section 4: Moving-wire flag comparison & Iwahori reflection package. -/
  movingWire : MovingWireFlagPackage W

/-- Master Assembly Constructor: builds the complete `RadialAdjunctionDefectMasterPackage` from
a radial boundary datum `R : RadialBoundary D` and a moving-wire comparison
`RW : RadialWireComparison W`. -/
def radialAdjunctionDefectMasterPackage
    {k R A B : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    (P : Pigments R) (e : A ↪ B)
    {C : DGCat k} {one positive : C.Obj}
    {D : DefectRealization C one} (RB : RadialBoundary D)
    {H : AugmentedHeart C one positive} {W : HeartReconstruction H}
    (RW : RadialWireComparison W) :
    RadialAdjunctionDefectMasterPackage P e D W where
  twoSided := twoSidedRadialAdjunctionPackage P k B
  sewing := spectatorSewingCoherence P k e
  defectBoundary := annularDefectBoundaryPackage RB
  movingWire := movingWireFlagPackage RW

/-- Master Coherence Theorem: simultaneously certifies
1. Two-sided graded mate quasi-isomorphisms and reduction compatibility in generic & `T = 0`
   special-fibre foam categories,
2. Full bigraded spectator sewing commutation for `gradedMate` along `e : A ↪ B`,
3. Defect cohomology pinning (`H⁰(unit) ≅ H⁰(defect)`, `H¹(defect) = 0`,
   `H²(defect) ≅ H²(Dplus)`), rank-one connecting line, constant-arc movement of the upper root,
   and vanishing of rotation-weight-one arc invariants, and
4. Involutive multiplicative Iwahori reflection separating the order-one upper jet from the
   order-two lower reflected jet. -/
theorem radialAdjunctionDefect_master_coherence
    {k R A B : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    (P : Pigments R) (e : A ↪ B)
    {C : DGCat k} {one positive : C.Obj}
    {D : DefectRealization C one} (RB : RadialBoundary D)
    {H : AugmentedHeart C one positive} {W : HeartReconstruction H}
    (RW : RadialWireComparison W) :
    (∀ (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit))),
        (gradedMate K L).hom.QuasiIso ∧
        (Fibre.gradedMate (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).hom.QuasiIso ∧
        (∀ f, (gradedMate ((Cx.map (FoamCat.reindex e)).obj K)
            ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.f ((sewPlacedHom e K L).f f) =
          (sewClosedHom e K L).f ((gradedMate K L).hom.f f))) ∧
      (∀ (L : Cx (FoamCat P k (B ⊕ Unit))) (K : Cx (FoamCat P k B)),
        (gradedLeftMate L K).hom.QuasiIso ∧
        (fibreGradedLeftMate (FoamCat₀.reduceCx.obj L) (FoamCat₀.reduceCx.obj K)).hom.QuasiIso) ∧
      (D.defect.IsGE 0 ∧
        IsZero ((DerivedCategory.homologyFunctor D.coordinates.Rep 1).obj D.defect) ∧
        Function.Injective RB.connecting ∧
        (∀ v : (DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect,
          (show D.coordinates.forgetGrading.obj _ from v) ∈
            Comodule.fixedSubcomodule k (ArcGroup.PGL2Arc k)
              (D.coordinates.forgetGrading.obj
                ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect)) →
          RB.degreeTwoIso.hom v ∈ D.coordinates.weightOne _ → v = 0)) ∧
      (DetectsWireJet W.nu.hom ∧
        (∀ (A' : CommAlgCat k) (x : W.Flag A'), RW.reflection A' (RW.reflection A' x) = x) ∧
        (RW.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ 1 ∧
        (RW.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val ≠ W.upperJet) := by
  let M := radialAdjunctionDefectMasterPackage P e RB RW
  refine ⟨fun K L => ⟨M.twoSided.rightGradedQuasiIso K L,
      M.twoSided.fibreRightGradedQuasiIso _ _, M.sewing.gradedMateComm K L⟩,
    fun L K => ⟨M.twoSided.leftGradedQuasiIso L K, M.twoSided.fibreLeftGradedQuasiIso _ _⟩,
    ⟨M.defectBoundary.defectIsGEZero, M.defectBoundary.degreeOneZero,
      M.defectBoundary.connectingInj, M.defectBoundary.defectFixedVanish⟩,
    ⟨M.movingWire.detectsUpper, M.movingWire.reflInvolutive,
      M.movingWire.reflectedNontrivialAndDistinct.1,
      M.movingWire.reflectedNontrivialAndDistinct.2⟩⟩

/-- Combined flag-cone, defect-boundary, and moving-wire comparison theorem: given a distinguished
triangle `T`, triangulated functors `push` and `twist` with birth/quotient comparison isomorphisms
(`birthChart`, `quotChart`), `G : RadialBoundaryGeometry D` with finite-module unit-comparison
surjectivity/injectivity (`surj`, `inj`), and `RW : RadialWireComparison W`, deduces the cone
identifications, `D.CofiberBound`, nontriviality of `H²(D.defect)`, and the wire-jet reflection
evaluation. -/
theorem radialAdjunctionDefect_end_to_end_detection
    {k R B : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R}
    {V TCat : Type*} [Category* V] [Preadditive V] [HasBinaryBiproducts V]
    [Category* TCat] [Preadditive TCat] [HasZeroObject TCat] [HasZeroObject V]
    [HasShift TCat ℤ] [HasShift V ℤ]
    [∀ n : ℤ, (shiftFunctor TCat n).Additive] [∀ n : ℤ, (shiftFunctor V n).Additive]
    [Pretriangulated TCat] [Pretriangulated V]
    (F : FoamCat₀ P k B ⥤ V) [F.Additive]
    (T : Triangle TCat) (hT : T ∈ distTriang TCat)
    (push twist : TCat ⥤ V) [push.CommShift ℤ] [push.IsTriangulated]
    [twist.CommShift ℤ] [twist.IsTriangulated]
    (X : FoamCat P k B)
    (birthChart : Arrow.mk (push.map T.mor₁) ≅
      Arrow.mk (F.map (Fibre.adjunction.unit.app ((FoamCat₀.reduce P k B).obj X))))
    {U Ushift : FoamCat₀ P k B} {L : FoamCat₀ P k (B ⊕ Unit)}
    (quotient : Fibre.place.obj U ⟶ L) (nonzero : quotient ≠ 0)
    (shifts : Nonempty (Fibre.close.obj L ≅ U) ∨ Nonempty (Fibre.close.obj L ≅ Ushift))
    (negative : Subsingleton (U ⟶ Ushift)) (scalar : ∀ f : U ⟶ U, ∃ r : k, f = r • 𝟙 U)
    (quotChart : Arrow.mk (twist.map T.mor₁) ≅
      Arrow.mk (F.map (Fibre.adjunction.homEquiv _ _ quotient)))
    {C : DGCat k} {one positive : C.Obj}
    {D : DefectRealization C one} (G : RadialBoundaryGeometry D)
    (surj : ∀ (n : ℤ) (_ : n < 2) (M : D.coordinates.Rep) (hM : Module.Finite k M),
      Function.Surjective (D.unitComparison (D.coordinates.finiteSingle M hM n)))
    (inj : ∀ (n : ℤ) (_ : n ≤ 2) (M : D.coordinates.Rep) (hM : Module.Finite k M),
      Function.Injective (D.unitComparison (D.coordinates.finiteSingle M hM n)))
    {H : AugmentedHeart C one positive} {W : HeartReconstruction H}
    (RW : RadialWireComparison W) :
    Nonempty (push.obj T.obj₃ ≅
        ((FoamCat₀.reduce P k B ⋙ F).obj ((X.shiftBy (-1)).shiftBy (-1)))) ∧
      IsZero (twist.obj T.obj₃) ∧
      D.CofiberBound ∧
      Nontrivial ((DerivedCategory.homologyFunctor D.coordinates.Rep 2).obj D.defect) ∧
      (W.nu.hom.app (wireDual k)
        (RW.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val =
        lowerWireJet k RW.weylConst) := by
  let cone := flagConeDualTest F T hT push twist X birthChart quotient nonzero shifts negative
    scalar quotChart
  let defPkg := annularDefectBoundaryPackageOfFiniteTests G surj inj
  let wirePkg := movingWireFlagPackage RW
  exact ⟨⟨cone.untwistedConeIso⟩, cone.twistedConeZero, defPkg.cofiberBound,
    (homology_two_nontrivial defPkg.boundary).2, wirePkg.reflectedRead⟩

end MasterAssembly

end ExoticS4.Annular.RadialAdjunctionDefectAssembly
