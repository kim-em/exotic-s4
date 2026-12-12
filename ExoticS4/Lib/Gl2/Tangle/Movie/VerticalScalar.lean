/- Endomorphisms of diagrams invertible under vertical composition (F l.1201–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.StackScalar
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalUnit

/-!
# Scalar endomorphisms of invertible diagrams

A diagram with an inverse under vertical composition has the degree-zero endomorphisms of
parallel strands, up to homotopy. These are the multiples of the identity. This holds for any
finite number of strands.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv
open scoped Web

variable {C : Type} (s : C → Bool) {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The exterior which stacks a fixed diagram below. -/
def above (E : Diagram P k C) : DiagramContext P k C C :=
  .close (boundary s) (.reglue (sumComm C C) (.left .hole E))

/-- The exterior which stacks a fixed diagram above. -/
def below (D : Diagram P k C) : DiagramContext P k C C :=
  .close (boundary s) (.reglue (sumComm C C) (.right D .hole))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Stack two foams. -/
def stackHom {X X' Y Y' : FoamCat P k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    object s X Y ⟶ object s X' Y' :=
  (FoamCat.reindex (boundary s)).map
    ((FoamCat.reglue (sumComm C C)).map (FoamCat.tensor.map f g))

/-- Stacked foams multiply entries on admissible states. -/
theorem stackHom_apply {X X' Y Y' : FoamCat P k C} (f : X ⟶ X') (g : Y ⟶ Y')
    (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) (h : (web s X.web Y.web).Adm σ) :
    (stackHom s f g).val σ τ =
      f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  change ((web s X.web Y.web).proj ⬝ Web.tmul f.val g.val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos h, one_mul]
  rfl

/-- Stacking is linear in the upper foam. -/
theorem stackHom_smul (c : k) {X X' Y Y' : FoamCat P k C} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom s (c • f) g = c • stackHom s f g := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (web s X.web Y.web).Adm σ
  · rw [stackHom_apply s _ _ _ _ h, FoamCat.smul_val, FoamCat.smul_val, Matrix.smul_apply,
      Matrix.smul_apply, stackHom_apply s _ _ _ _ h, smul_mul_assoc]
  · have h₀ (u : object s X Y ⟶ object s X' Y') : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h₀, h₀]

/-- The matrix of a chain map with a diagram stacked below. -/
theorem above_map_f {A A' : Diagram P k C} (E : Diagram P k C)
    (φ : A.complex ⟶ A'.complex) (a : A.complex.X.ι) (a' : A'.complex.X.ι)
    (e e' : E.complex.X.ι) :
    ((above s E).map φ).f (a, e) (a', e') =
      stackHom s (φ.f a a') ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) e e') := rfl

/-- Stacking a diagram below preserves multiples of the identity. -/
theorem above_map_smul {A : Diagram P k C} (E : Diagram P k C) (c : k) :
    (above s E).map (Cx.smulMap c (𝟙 A.complex)) = Cx.smulMap c (𝟙 (stack s A E).complex) := by
  refine Eq.trans ?_ (congrArg (Cx.smulMap c) ((above s E).map_id A))
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨a, e⟩ ⟨a', e'⟩ => ?_)
  exact stackHom_smul s c ((𝟙 A.complex.X : A.complex.X ⟶ A.complex.X) a a')
    ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) e e')

/-- Maps of the upper and of the lower diagram commute. -/
theorem maps_commute {A A' B B' : Diagram P k C} (φ : A.complex ⟶ A'.complex)
    (ψ : B.complex ⟶ B'.complex) :
    (above s B).map φ ≫ (below s A').map ψ = (below s A).map ψ ≫ (above s B').map φ := by
  change (Cx.map (FoamCat.reindex (boundary s))).map
      ((Cx.map (FoamCat.reglue (sumComm C C))).map
        (FoamCat.tensor.tensorMap φ (𝟙 B.complex))) ≫
    (Cx.map (FoamCat.reindex (boundary s))).map
      ((Cx.map (FoamCat.reglue (sumComm C C))).map
        (FoamCat.tensor.tensorMap (𝟙 A'.complex) ψ)) =
    (Cx.map (FoamCat.reindex (boundary s))).map
      ((Cx.map (FoamCat.reglue (sumComm C C))).map
        (FoamCat.tensor.tensorMap (𝟙 A.complex) ψ)) ≫
    (Cx.map (FoamCat.reindex (boundary s))).map
      ((Cx.map (FoamCat.reglue (sumComm C C))).map
        (FoamCat.tensor.tensorMap φ (𝟙 B'.complex)))
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Pairing.tensorMap_comp, ← Pairing.tensorMap_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- Associativity of stacking is natural in the upper diagram. -/
theorem assoc_natural {A A' : Diagram P k C} (B F : Diagram P k C)
    (φ : A.complex ⟶ A'.complex) :
    (above s F).map (X := stack s A B) (Y := stack s A' B) ((above s B).map φ) ≫
        (assoc s A' B F).iso.hom =
      (assoc s A B F).iso.hom ≫ (above s (stack s B F)).map φ := by
  refine CubeRecut.natural (assoc s A B F) (assoc s A' B F) _ _ ?_
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  refine relabel_comm
    (X := object s (object s (A.complex.X.X a) (B.complex.X.X b)) (F.complex.X.X c))
    (X' := object s (object s (A'.complex.X.X a') (B.complex.X.X b')) (F.complex.X.X c'))
    (Y := object s (A.complex.X.X a) (object s (B.complex.X.X b) (F.complex.X.X c)))
    (Y' := object s (A'.complex.X.X a') (object s (B.complex.X.X b') (F.complex.X.X c')))
    (sumAssoc (A.complex.X.X a).E (B.complex.X.X b).E (F.complex.X.X c).E)
    (sumAssoc (A'.complex.X.X a').E (B.complex.X.X b').E (F.complex.X.X c').E) _ _ _ _
    (assocTerm_val s _ _ _) (assocTerm_val s _ _ _) fun σ τ h => ?_
  have h' : (web s (A.complex.X.X a).web (web s (B.complex.X.X b).web
      (F.complex.X.X c).web)).Adm (σ ∘ (sumAssoc _ _ _).symm) := by
    rw [← web_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact h
  refine (stackHom_apply s (stackHom s (φ.f a a')
    ((𝟙 B.complex.X : B.complex.X ⟶ B.complex.X) b b'))
    ((𝟙 F.complex.X : F.complex.X ⟶ F.complex.X) c c') σ τ h).trans ?_
  refine Eq.trans ?_ (stackHom_apply s (φ.f a a')
    ((𝟙 (stack s B F).complex.X : (stack s B F).complex.X ⟶ _) (b, c) (b', c')) _ _ h').symm
  rw [stackHom_apply s _ _ _ _ (adm_upper s h)]
  refine Eq.trans ?_ (congrArg (_ * ·) (stack_id_entry s B F (b, c) (b', c') _ _
    (adm_lower s h')).symm)
  exact mul_assoc _ _ _

variable [Fintype C] [DecidableEq C]

/-- The unit of stacking is natural in the upper diagram. -/
theorem unitBelow_natural {A A' : Diagram P k C} (φ : A.complex ⟶ A'.complex) :
    φ ≫ (unitBelow s A').iso.hom =
      (unitBelow s A).iso.hom ≫ (above s (.flat strands)).map φ := by
  refine CubeRecut.natural (unitBelow s A) (unitBelow s A') _ _ fun i j => ?_
  refine unit_comm (fun c => !s c) (Y := object s (A.complex.X.X i) strands)
    (Y' := object s (A'.complex.X.X j) strands) (sumComm _ _) (sumComm _ _) _ _ _ _
    (exists_below s _).choose_spec.1 (exists_below s _).choose_spec.1 fun σ τ h => ?_
  have ha := (exists_below s (A.complex.X.X i)).choose_spec.2 σ h
  refine (stackHom_apply s (φ.f i j)
    ((𝟙 (Diagram.flat (strands (P := P) (k := k) (C := C))).complex.X :
    (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()) _ _ ha).trans ?_
  rw [strands_id, strands_proj]
  exact mul_comm _ _

/-- Every degree-zero endomorphism of parallel strands is a multiple of the identity
(F l.1206–1211). -/
theorem strands_scalar (f : strands (P := P) (k := k) (C := C) ⟶ strands) :
    ∃ c : k, f = c • 𝟙 (strands (P := P) (k := k) (C := C)) := by
  have hf : IsFoam P k (MatchingModel.web (1 : Perm C))
      (MatchingModel.web 1) 0 f.val := f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span 1 hf
  exact ⟨c, FoamCat.hom_ext hc⟩

/-- Parallel strands have only scalar endomorphisms, with the identity as generator. -/
def strandsSimple (hinj : Function.Injective (algebraMap k R)) : Cx.SimpleLocalHom (k := k)
    (Diagram.flat (strands (P := P) (k := k) (C := C))).complex (Diagram.flat strands).complex :=
  FoamCat.identitySimple strands strands_scalar hinj 0

/-- Two diagrams on the same strands are inverse under stacking, up to homotopy equivalence. -/
structure StackInverse (D E : Diagram P k C) where
  /-- Cancel the second diagram below the first. -/
  right : Cx.HEquiv (stack s D E).complex
    (Diagram.flat (strands (P := P) (k := k) (C := C))).complex
  /-- Cancel the first diagram below the second. -/
  left : Cx.HEquiv (stack s E D).complex
    (Diagram.flat (strands (P := P) (k := k) (C := C))).complex

namespace StackInverse

variable {D E D' E' : Diagram P k C}

/-- Cancel an inner pair of diagrams, then the outer pair. -/
def cancel (u : Cx.HEquiv (stack s D E).complex
      (Diagram.flat (strands (P := P) (k := k) (C := C))).complex)
    (v : Cx.HEquiv (stack s D' E').complex
      (Diagram.flat (strands (P := P) (k := k) (C := C))).complex) :
    Cx.HEquiv (stack s (stack s D D') (stack s E' E)).complex
      (Diagram.flat (strands (P := P) (k := k) (C := C))).complex :=
  (Cx.HEquiv.ofIso (assoc s (stack s D D') E' E).iso.symm).trans
    (((above s E).mapHEquiv (X := stack s (stack s D D') E') (Y := D)
      (((Cx.HEquiv.ofIso (assoc s D D' E').iso).trans
        ((below s D).mapHEquiv (X := stack s D' E') (Y := .flat strands) v)).trans
          (Cx.HEquiv.ofIso (unitBelow s D).iso.symm))).trans u)

/-- Inverses of stacked diagrams stack in the opposite order. -/
def stack (S : StackInverse s D E) (S' : StackInverse s D' E') :
    StackInverse s (Vertical.stack s D D') (Vertical.stack s E' E) where
  right := cancel s S.right S'.right
  left := cancel s S'.left S.left

/-- An endomorphism is a multiple of the identity if it becomes one after stacking the inverse
diagram below. -/
theorem scalar_of_above (S : StackInverse s D E) (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic ((above s E).map φ)
      (Cx.smulMap c (𝟙 (Vertical.stack s D E).complex))) :
    Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex)) := by
  have h₁ := (above s D).map_homotopic (X := Vertical.stack s D E)
    (Y := Vertical.stack s D E) h
  rw [above_map_smul] at h₁
  have h₂ := (Cx.HEquiv.ofIso (assoc s D E D).iso.symm).conj_smul c h₁
  have e₂ : (assoc s D E D).iso.inv ≫ (above s D).map (X := Vertical.stack s D E)
      (Y := Vertical.stack s D E) ((above s E).map φ) ≫ (assoc s D E D).iso.hom =
      (above s (Vertical.stack s E D)).map φ :=
    (Iso.inv_comp_eq _).mpr (assoc_natural s E D φ)
  replace h₂ := (Cx.Homotopic.of_eq e₂.symm).trans h₂
  let t := (below s D).mapHEquiv (X := Vertical.stack s E D) (Y := .flat strands) S.left
  have h₃ := t.symm.conj_smul c h₂
  have e₃ : t.inv ≫ (above s (Vertical.stack s E D)).map φ ≫ t.hom =
      (t.inv ≫ t.hom) ≫ (above s (.flat strands)).map φ :=
    (congrArg (t.inv ≫ ·) (maps_commute s φ S.left.hom)).trans (Category.assoc _ _ _).symm
  have h₄ : Cx.Homotopic ((t.inv ≫ t.hom) ≫ (above s (.flat strands)).map φ)
      ((above s (.flat strands)).map φ) := by
    have := t.inv_hom.comp_left ((above s (.flat strands)).map φ)
    rwa [Category.id_comp] at this
  have h₅ := (Cx.HEquiv.ofIso (unitBelow s D).iso).conj_smul c
    (h₄.symm.trans ((Cx.Homotopic.of_eq e₃.symm).trans h₃))
  have e₅ : φ = (unitBelow s D).iso.hom ≫ (above s (.flat strands)).map φ ≫
      (unitBelow s D).iso.inv := by
    rw [← Category.assoc, ← unitBelow_natural s, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Cx.Homotopic.of_eq e₅).trans h₅

/-- The endomorphisms of an invertible diagram are the multiples of the identity, up to homotopy.
The coefficient is computed on parallel strands (F l.1201–1232). -/
def simple (S : StackInverse s D E) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) D.complex D.complex where
  generator := 𝟙 _
  coefficient φ := (strandsSimple (C := C) hinj).coefficient
    (S.right.inv ≫ (above s E).map φ ≫ S.right.hom)
  coefficient_homotopic h := (strandsSimple (C := C) hinj).coefficient_homotopic
    ((((above s E).map_homotopic h).comp_left S.right.hom).comp_right S.right.inv)
  coefficient_smul c := by
    have h := S.right.symm.conj_smul c (.of_eq (above_map_smul s (A := D) E c))
    refine ((strandsSimple (C := C) hinj).coefficient_homotopic h).trans ?_
    have hg := (strandsSimple (P := P) (C := C) hinj).coefficient_smul c
    rwa [show (strandsSimple (P := P) (C := C) hinj).generator = 𝟙 _ from
      FoamCat.identitySimple_generator (strands (C := C)) strands_scalar hinj 0] at hg
  spans φ := by
    obtain ⟨c, hc⟩ := (strandsSimple (C := C) hinj).spans
      (S.right.inv ≫ (above s E).map φ ≫ S.right.hom)
    rw [show (strandsSimple (P := P) (C := C) hinj).generator = 𝟙 _ from
      FoamCat.identitySimple_generator (strands (C := C)) strands_scalar hinj 0] at hc
    refine ⟨c, S.scalar_of_above s c ?_⟩
    exact ((Cx.LocalHomReduction.ofHEquivs S.right S.right).unbend_bend
      ((above s E).map φ)).symm.trans (S.right.conj_smul c hc)

end StackInverse

end ExoticS4.Gl2.Tangle.Vertical
