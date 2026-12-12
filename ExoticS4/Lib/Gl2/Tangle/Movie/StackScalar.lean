/- Endomorphisms of invertible three-strand diagrams (F l.1201–1232, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.StackInverse
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.StackAssoc
import all ExoticS4.Lib.Gl2.Tangle.Movie.StackUnit

/-!
# Endomorphisms of invertible three-strand diagrams

Stacking is natural in chain maps. If a diagram has an inverse under stacking, up to homotopy
equivalence, its degree-zero endomorphisms are therefore those of three parallel strands: every
one is homotopic to a multiple of the identity.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv

namespace Cx

variable {A : Type*} [Category A] [Preadditive A] {k : Type*} [CommRing k] [Linear k A]
  {K L N : Cx A}

/-- Scalars move out of the first factor of a composite. -/
theorem smulMap_comp (c : k) (φ : K ⟶ L) (ψ : L ⟶ N) :
    smulMap c φ ≫ ψ = smulMap c (φ ≫ ψ) := by
  refine hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change ∑ t, (c • φ.f i t) ≫ ψ.f t j = c • ∑ t, φ.f i t ≫ ψ.f t j
  simp only [Linear.smul_comp, Finset.smul_sum]

/-- Scalars move out of the second factor of a composite. -/
theorem comp_smulMap (c : k) (φ : K ⟶ L) (ψ : L ⟶ N) :
    φ ≫ smulMap c ψ = smulMap c (φ ≫ ψ) := by
  refine hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change ∑ t, φ.f i t ≫ (c • ψ.f t j) = c • ∑ t, φ.f i t ≫ ψ.f t j
  simp only [Linear.comp_smul, Finset.smul_sum]

/-- A multiple of the identity is unchanged by conjugation with a homotopy equivalence. -/
theorem HEquiv.conj_smul (e : HEquiv K L) (c : k) {φ : L ⟶ L}
    (h : Homotopic φ (smulMap c (𝟙 L))) :
    Homotopic (e.hom ≫ φ ≫ e.inv) (smulMap c (𝟙 K)) := by
  have h₁ := (h.comp_left e.inv).comp_right e.hom
  have h₂ := e.hom_inv.comp_left (smulMap c (𝟙 K))
  rw [smulMap_comp, Category.id_comp, comp_smulMap] at h₁
  rw [comp_smulMap, comp_smulMap, Category.comp_id, Category.id_comp] at h₂
  exact h₁.trans h₂

end Cx

namespace MovieTool.CubeRecut

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Recuts are natural for chain maps which commute with them at each resolution. -/
theorem natural {K L K' L' : Cx (FoamCat P k C)} (r : CubeRecut K L) (r' : CubeRecut K' L')
    (φ : K ⟶ K') (ψ : L ⟶ L') (h : ∀ i j, φ.f i j ≫ (r'.term j).iso.hom =
      (r.term i).iso.hom ≫ ψ.f (r.vertex i) (r'.vertex j)) :
    φ ≫ r'.iso.hom = r.iso.hom ≫ ψ := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  obtain ⟨j, rfl⟩ := r'.vertex.surjective j
  exact (r'.comp_matrix_vertex φ.f i j).trans ((h i j).trans (r.matrix_comp ψ.f i _).symm)

end MovieTool.CubeRecut

namespace ReidemeisterThree
open MovieTool Movie.MM6
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The exterior which stacks a fixed diagram below. -/
def above (E : Diagram P k (Fin 3)) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (sumComm (Fin 3) (Fin 3)) (.left .hole E))

/-- The exterior which stacks a fixed diagram above. -/
def below (D : Diagram P k (Fin 3)) : DiagramContext P k (Fin 3) (Fin 3) :=
  .close stackingBoundary (.reglue (sumComm (Fin 3) (Fin 3)) (.right D .hole))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Stack two foams. -/
def stackHom {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackObject X Y ⟶ stackObject X' Y' :=
  (FoamCat.reindex stackingBoundary).map
    ((FoamCat.reglue (sumComm (Fin 3) (Fin 3))).map (FoamCat.tensor.map f g))

/-- Stacked foams multiply entries on admissible states. -/
theorem stackHom_apply {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') (g : Y ⟶ Y')
    (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) (h : (stackWeb X.web Y.web).Adm σ) :
    (stackHom f g).val σ τ =
      f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  change ((stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos h, one_mul]
  rfl

/-- Stacking is linear in the upper foam. -/
theorem stackHom_smul (c : k) {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom (c • f) g = c • stackHom f g := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : (stackWeb X.web Y.web).Adm σ
  · rw [stackHom_apply _ _ _ _ h, FoamCat.smul_val, FoamCat.smul_val, Matrix.smul_apply,
      Matrix.smul_apply, stackHom_apply _ _ _ _ h, smul_mul_assoc]
  · have h₀ (u : stackObject X Y ⟶ stackObject X' Y') : u.val σ τ = 0 :=
      not_not.mp fun hn => h (u.property.supported _ _ hn).1
    rw [h₀, h₀]

/-- The matrix of a chain map with a diagram stacked below. -/
theorem above_map_f {A A' : Diagram P k (Fin 3)} (E : Diagram P k (Fin 3))
    (φ : A.complex ⟶ A'.complex) (a : A.complex.X.ι) (a' : A'.complex.X.ι)
    (e e' : E.complex.X.ι) :
    ((above E).map φ).f (a, e) (a', e') =
      stackHom (φ.f a a') ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) e e') := rfl

/-- Stacking a diagram below preserves multiples of the identity. -/
theorem above_map_smul {A : Diagram P k (Fin 3)} (E : Diagram P k (Fin 3)) (c : k) :
    (above E).map (Cx.smulMap c (𝟙 A.complex)) = Cx.smulMap c (𝟙 (stack A E).complex) := by
  refine Eq.trans ?_ (congrArg (Cx.smulMap c) ((above E).map_id A))
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨a, e⟩ ⟨a', e'⟩ => ?_)
  exact stackHom_smul c ((𝟙 A.complex.X : A.complex.X ⟶ A.complex.X) a a')
    ((𝟙 E.complex.X : E.complex.X ⟶ E.complex.X) e e')

/-- Maps of the upper and of the lower diagram commute. -/
theorem interchange {A A' B B' : Diagram P k (Fin 3)} (φ : A.complex ⟶ A'.complex)
    (ψ : B.complex ⟶ B'.complex) :
    (above B).map φ ≫ (below A').map ψ = (below A).map ψ ≫ (above B').map φ := by
  change (Cx.map (FoamCat.reindex stackingBoundary)).map
      ((Cx.map (FoamCat.reglue (sumComm (Fin 3) (Fin 3)))).map
        (FoamCat.tensor.tensorMap φ (𝟙 B.complex))) ≫
    (Cx.map (FoamCat.reindex stackingBoundary)).map
      ((Cx.map (FoamCat.reglue (sumComm (Fin 3) (Fin 3)))).map
        (FoamCat.tensor.tensorMap (𝟙 A'.complex) ψ)) =
    (Cx.map (FoamCat.reindex stackingBoundary)).map
      ((Cx.map (FoamCat.reglue (sumComm (Fin 3) (Fin 3)))).map
        (FoamCat.tensor.tensorMap (𝟙 A.complex) ψ)) ≫
    (Cx.map (FoamCat.reindex stackingBoundary)).map
      ((Cx.map (FoamCat.reglue (sumComm (Fin 3) (Fin 3)))).map
        (FoamCat.tensor.tensorMap φ (𝟙 B'.complex)))
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Pairing.tensorMap_comp, ← Pairing.tensorMap_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- Associativity of stacking is natural in the upper diagram. -/
theorem stackAssoc_natural {A A' : Diagram P k (Fin 3)} (B C : Diagram P k (Fin 3))
    (φ : A.complex ⟶ A'.complex) :
    (above C).map (X := stack A B) (Y := stack A' B) ((above B).map φ) ≫
        (stackAssoc A' B C).iso.hom =
      (stackAssoc A B C).iso.hom ≫ (above (stack B C)).map φ := by
  refine CubeRecut.natural (stackAssoc A B C) (stackAssoc A' B C) _ _ ?_
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  refine Movie.MM6.relabel_comm
    (X := stackObject (stackObject (A.complex.X.X a) (B.complex.X.X b)) (C.complex.X.X c))
    (X' := stackObject (stackObject (A'.complex.X.X a') (B.complex.X.X b')) (C.complex.X.X c'))
    (Y := stackObject (A.complex.X.X a) (stackObject (B.complex.X.X b) (C.complex.X.X c)))
    (Y' := stackObject (A'.complex.X.X a') (stackObject (B.complex.X.X b') (C.complex.X.X c')))
    (sumAssoc (A.complex.X.X a).E (B.complex.X.X b).E (C.complex.X.X c).E)
    (sumAssoc (A'.complex.X.X a').E (B.complex.X.X b').E (C.complex.X.X c').E) _ _ _ _
    (stackAssocTerm_val _ _ _) (stackAssocTerm_val _ _ _) fun σ τ h => ?_
  have h' : (stackWeb (A.complex.X.X a).web (stackWeb (B.complex.X.X b).web
      (C.complex.X.X c).web)).Adm (σ ∘ (sumAssoc _ _ _).symm) := by
    rw [← stackWeb_assoc, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact h
  refine (stackHom_apply (stackHom (φ.f a a')
    ((𝟙 B.complex.X : B.complex.X ⟶ B.complex.X) b b'))
    ((𝟙 C.complex.X : C.complex.X ⟶ C.complex.X) c c') σ τ h).trans ?_
  refine Eq.trans ?_ (stackHom_apply (φ.f a a')
    ((𝟙 (stack B C).complex.X : (stack B C).complex.X ⟶ _) (b, c) (b', c')) _ _ h').symm
  rw [stackHom_apply _ _ _ _ (stackWeb_adm_left h)]
  refine Eq.trans ?_ (congrArg (_ * ·) (Movie.MM6.stack_id_entry B C (b, c) (b', c') _ _
    (Movie.MM6.stackWeb_adm_right h')).symm)
  exact mul_assoc _ _ _

/-- The unit of stacking is natural in the upper diagram. -/
theorem stackBelow_natural {A A' : Diagram P k (Fin 3)} (φ : A.complex ⟶ A'.complex) :
    φ ≫ (stackBelow A').iso.hom =
      (stackBelow A).iso.hom ≫ (above (.flat strands)).map φ := by
  refine CubeRecut.natural (stackBelow A) (stackBelow A') _ _ fun i j => ?_
  refine unit_comm false (Y := stackObject (A.complex.X.X i) strands)
    (Y' := stackObject (A'.complex.X.X j) strands) (sumComm _ _) (sumComm _ _) _ _ _ _
    (belowTerm_val _) (belowTerm_val _) fun σ τ h => ?_
  have ha : (stackWeb (A.complex.X.X i).web strandsWeb).Adm
      (σ ∘ unitSource false (A.complex.X.X i).web ∘ (sumComm (Fin 3) _).symm) := by
    rw [← cutThree_below, Web.relabel_adm]
    have hc := cutThree_adm false _ h
    rw [← belowLabels_comp] at hc
    exact hc
  refine (stackHom_apply (φ.f i j) ((𝟙 (Diagram.flat (strands (P := P) (k := k))).complex.X :
    (Diagram.flat strands).complex.X ⟶ (Diagram.flat strands).complex.X) () ()) _ _ ha).trans ?_
  rw [strands_id, strands_proj]
  exact mul_comm _ _

/-- Every degree-zero endomorphism of three parallel strands is a multiple of the identity
(F l.1206–1211). -/
theorem strands_scalar (f : strands (P := P) (k := k) ⟶ strands) :
    ∃ c : k, f = c • 𝟙 (strands (P := P) (k := k)) := by
  have hf : IsFoam P k (MatchingModel.web (1 : Perm (Fin 3)))
      (MatchingModel.web 1) 0 f.val := f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span 1 hf
  exact ⟨c, FoamCat.hom_ext hc⟩

/-- Three parallel strands have only scalar endomorphisms, with the identity as generator. -/
def strandsSimple (hinj : Function.Injective (algebraMap k R)) : Cx.SimpleLocalHom (k := k)
    (Diagram.flat (strands (P := P) (k := k))).complex (Diagram.flat strands).complex :=
  FoamCat.identitySimple strands strands_scalar hinj 0

/-- Two diagrams on three strands are inverse under stacking, up to homotopy equivalence. -/
structure StackInverse (D E : Diagram P k (Fin 3)) where
  /-- Cancel the second diagram below the first. -/
  right : Cx.HEquiv (stack D E).complex (Diagram.flat (strands (P := P) (k := k))).complex
  /-- Cancel the first diagram below the second. -/
  left : Cx.HEquiv (stack E D).complex (Diagram.flat (strands (P := P) (k := k))).complex

namespace StackInverse

variable {D E D' E' : Diagram P k (Fin 3)}

/-- Cancel an inner pair of diagrams, then the outer pair. -/
def cancel (u : Cx.HEquiv (stack D E).complex (Diagram.flat (strands (P := P) (k := k))).complex)
    (v : Cx.HEquiv (stack D' E').complex (Diagram.flat (strands (P := P) (k := k))).complex) :
    Cx.HEquiv (stack (stack D D') (stack E' E)).complex
      (Diagram.flat (strands (P := P) (k := k))).complex :=
  (Cx.HEquiv.ofIso (stackAssoc (stack D D') E' E).iso.symm).trans
    (((above E).mapHEquiv (X := stack (stack D D') E') (Y := D)
      (((Cx.HEquiv.ofIso (stackAssoc D D' E').iso).trans
        ((below D).mapHEquiv (X := stack D' E') (Y := .flat strands) v)).trans
          (Cx.HEquiv.ofIso (stackBelow D).iso.symm))).trans u)

/-- Inverses of stacked diagrams stack in the opposite order. -/
def stack (S : StackInverse D E) (S' : StackInverse D' E') :
    StackInverse (ReidemeisterThree.stack D D') (ReidemeisterThree.stack E' E) where
  right := cancel S.right S'.right
  left := cancel S'.left S.left

/-- Opposite braid crossings at the same site are inverse (F l.1272–1283). -/
def crossing (front positive : Bool) :
    StackInverse (P := P) (k := k) (braidCrossing front positive)
      (braidCrossing front (!positive)) :=
  match positive with
  | true => ⟨positiveNegative front, negativePositive front⟩
  | false => ⟨negativePositive front, positiveNegative front⟩

/-- An endomorphism is a multiple of the identity if it becomes one after stacking the inverse
diagram below. -/
theorem scalar_of_above (S : StackInverse D E) (c : k) {φ : D.complex ⟶ D.complex}
    (h : Cx.Homotopic ((above E).map φ)
      (Cx.smulMap c (𝟙 (ReidemeisterThree.stack D E).complex))) :
    Cx.Homotopic φ (Cx.smulMap c (𝟙 D.complex)) := by
  have h₁ := (above D).map_homotopic (X := ReidemeisterThree.stack D E)
    (Y := ReidemeisterThree.stack D E) h
  rw [above_map_smul] at h₁
  have h₂ := (Cx.HEquiv.ofIso (stackAssoc D E D).iso.symm).conj_smul c h₁
  have e₂ : (stackAssoc D E D).iso.inv ≫ (above D).map (X := ReidemeisterThree.stack D E)
      (Y := ReidemeisterThree.stack D E) ((above E).map φ) ≫ (stackAssoc D E D).iso.hom =
      (above (ReidemeisterThree.stack E D)).map φ :=
    (Iso.inv_comp_eq _).mpr (stackAssoc_natural E D φ)
  replace h₂ := (Cx.Homotopic.of_eq e₂.symm).trans h₂
  let t := (below D).mapHEquiv (X := ReidemeisterThree.stack E D) (Y := .flat strands) S.left
  have h₃ := t.symm.conj_smul c h₂
  have e₃ : t.inv ≫ (above (ReidemeisterThree.stack E D)).map φ ≫ t.hom =
      (t.inv ≫ t.hom) ≫ (above (.flat strands)).map φ :=
    (congrArg (t.inv ≫ ·) (interchange φ S.left.hom)).trans (Category.assoc _ _ _).symm
  have h₄ : Cx.Homotopic ((t.inv ≫ t.hom) ≫ (above (.flat strands)).map φ)
      ((above (.flat strands)).map φ) := by
    have := t.inv_hom.comp_left ((above (.flat strands)).map φ)
    rwa [Category.id_comp] at this
  have h₅ := (Cx.HEquiv.ofIso (stackBelow D).iso).conj_smul c
    (h₄.symm.trans ((Cx.Homotopic.of_eq e₃.symm).trans h₃))
  have e₅ : φ = (stackBelow D).iso.hom ≫ (above (.flat strands)).map φ ≫
      (stackBelow D).iso.inv := by
    rw [← Category.assoc, ← stackBelow_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (Cx.Homotopic.of_eq e₅).trans h₅

/-- The endomorphisms of an invertible diagram are the multiples of the identity, up to homotopy.
The coefficient is computed on three parallel strands (F l.1201–1232). -/
def simple (S : StackInverse D E) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) D.complex D.complex where
  generator := 𝟙 _
  coefficient φ := (strandsSimple hinj).coefficient (S.right.inv ≫ (above E).map φ ≫ S.right.hom)
  coefficient_homotopic h := (strandsSimple hinj).coefficient_homotopic
    ((((above E).map_homotopic h).comp_left S.right.hom).comp_right S.right.inv)
  coefficient_smul c := by
    have h := S.right.symm.conj_smul c (.of_eq (above_map_smul (A := D) E c))
    refine ((strandsSimple hinj).coefficient_homotopic h).trans ?_
    have hg := (strandsSimple (P := P) hinj).coefficient_smul c
    rwa [show (strandsSimple (P := P) hinj).generator = 𝟙 _ from
      FoamCat.identitySimple_generator strands strands_scalar hinj 0] at hg
  spans φ := by
    obtain ⟨c, hc⟩ := (strandsSimple hinj).spans (S.right.inv ≫ (above E).map φ ≫ S.right.hom)
    rw [show (strandsSimple (P := P) hinj).generator = 𝟙 _ from
      FoamCat.identitySimple_generator strands strands_scalar hinj 0] at hc
    refine ⟨c, S.scalar_of_above c ?_⟩
    exact ((Cx.LocalHomReduction.ofHEquivs S.right S.right).unbend_bend
      ((above E).map φ)).symm.trans (S.right.conj_smul c hc)

end StackInverse

end ReidemeisterThree

end ExoticS4.Gl2.Tangle
