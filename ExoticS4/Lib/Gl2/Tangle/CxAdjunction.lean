module

public import ExoticS4.Lib.Gl2.Tangle.CxDG
public import ExoticS4.Lib.Strict.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Entrywise normalized adjunctions on finite complexes

The extension of a normalized disk adjunction to finite complexes in F l.1248–1255
and 1515–1528 uses the diagonal unit and counit. Naturality of each entry proves
naturality on all homological chains in the quantum-preserving enhancement.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory DGCat ExoticS4.Strict

universe u

variable {k : Type} {A B : Type u} [CommRing k]
  [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]

section Diagonal

variable {I : Type} [Fintype I] {U V W : I → A}

open Classical in
private def diagonal (a : ∀ i, U i ⟶ V i) :
    (⟨I, U⟩ : Mat_ A) ⟶ (⟨I, V⟩ : Mat_ A) :=
  fun i j => if h : i = j then a i ≫ eqToHom (congrArg V h) else 0

private theorem diagonal_comp_apply (a : ∀ i, U i ⟶ V i) {N : Mat_ A}
    (f : (⟨I, V⟩ : Mat_ A) ⟶ N) (i : I) (j : N.ι) :
    (diagonal a ≫ f) i j = a i ≫ f i j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single i] <;> simp +contextual [diagonal, Ne.symm]

private theorem comp_diagonal_apply (a : ∀ i, V i ⟶ W i) {N : Mat_ A}
    (f : N ⟶ (⟨I, V⟩ : Mat_ A)) (i : N.ι) (j : I) :
    (f ≫ diagonal a) i j = f i j ≫ a j := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j] <;> simp +contextual [diagonal]

private theorem diagonal_deg (a : ∀ i, U i ⟶ V i) (degree : I → ℤ) :
    IsHomog degree degree 0 (diagonal a) := by
  exact fun i j h => by by_cases h' : i = j <;> simp_all [diagonal]

end Diagonal

section Adjunction

variable {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  (adj : F ⊣ G)

private def unitMatrix (K : Cx A) : K.X ⟶ ((Cx.map G).obj ((Cx.map F).obj K)).X :=
  diagonal fun i => adj.unit.app (K.X.X i)

private def counitMatrix (L : Cx B) : ((Cx.map F).obj ((Cx.map G).obj L)).X ⟶ L.X :=
  diagonal fun i => adj.counit.app (L.X.X i)

private theorem unitMatrix_natural (K K' : Cx A) (f : K.X ⟶ K'.X) :
    f ≫ unitMatrix adj K' = unitMatrix adj K ≫ G.mapMat_.map (F.mapMat_.map f) := by
  exact funext fun i => funext fun j => (comp_diagonal_apply _ f i j).trans
    ((adj.unit.naturality (f i j)).trans
      (diagonal_comp_apply (fun t => adj.unit.app (K.X.X t))
        (G.mapMat_.map (F.mapMat_.map f)) i j).symm)

private theorem counitMatrix_natural (L L' : Cx B) (f : L.X ⟶ L'.X) :
    counitMatrix adj L ≫ f = F.mapMat_.map (G.mapMat_.map f) ≫ counitMatrix adj L' := by
  exact funext fun i => funext fun j => (diagonal_comp_apply _ f i j).trans
    ((adj.counit.naturality (f i j)).symm.trans
      (comp_diagonal_apply (fun t => adj.counit.app (L'.X.X t))
        (F.mapMat_.map (G.mapMat_.map f)) i j).symm)

private theorem unitMatrix_triangle (K : Cx A) :
    F.mapMat_.map (unitMatrix adj K) ≫ counitMatrix adj ((Cx.map F).obj K) =
      𝟙 ((Cx.map F).obj K).X := by
  ext i j
  rw [counitMatrix, comp_diagonal_apply, Mat_.id_apply]
  change F.map (unitMatrix adj K i j) ≫ adj.counit.app (F.obj (K.X.X j)) = _
  by_cases h : i = j
  · subst j
    simp only [unitMatrix, diagonal, dite_true, eqToHom_refl, Category.comp_id]
    exact adj.left_triangle_components (K.X.X i)
  · simp [unitMatrix, diagonal, h]

private theorem counitMatrix_triangle (L : Cx B) :
    unitMatrix adj ((Cx.map G).obj L) ≫ G.mapMat_.map (counitMatrix adj L) =
      𝟙 ((Cx.map G).obj L).X := by
  ext i j
  rw [unitMatrix, diagonal_comp_apply, Mat_.id_apply]
  change adj.unit.app (G.obj (L.X.X i)) ≫ G.map (counitMatrix adj L i j) = _
  by_cases h : i = j
  · subst j
    simp only [counitMatrix, diagonal, dite_true, eqToHom_refl, Category.comp_id]
    exact adj.right_triangle_components (L.X.X i)
  · simp [counitMatrix, diagonal, h]

end Adjunction

namespace AdjunctionOn

mutual

/-- A left-side input, or the right adjoint applied to a right-side input. -/
inductive LeftInput (I J : Type) where
  | input : I → LeftInput I J
  | close : RightInput I J → LeftInput I J

/-- A right-side input, or the left adjoint applied to a left-side input. -/
inductive RightInput (I J : Type) where
  | input : J → RightInput I J
  | place : LeftInput I J → RightInput I J

end

variable {I J : Type} (K : I → Cx A) (L : J → Cx B)
  (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

mutual

/-- Evaluate an input by applying the original linear functors entrywise. -/
@[expose]
def realizeLeft : LeftInput I J → Cx A
  | .input i => K i
  | .close y => (Cx.map G).obj (realizeRight y)

/-- Evaluate a target with the indices and degrees of the original complex. -/
@[expose]
def realizeRight : RightInput I J → Cx B
  | .input j => L j
  | .place x => (Cx.map F).obj (realizeLeft x)

end

/-- The quantum-preserving dg category on the left-side inputs. -/
abbrev leftCategory : DGCat k := dgCatOn₀ (realizeLeft K L F G)

/-- The quantum-preserving dg category on the right-side inputs. -/
abbrev rightCategory : DGCat k := dgCatOn₀ (realizeRight K L F G)

/-- The left functor on actual matrix Homs, including non-closed chains. -/
@[expose]
def leftFunctor : DGFunctor (leftCategory (k := k) K L F G) (rightCategory K L F G) where
  obj := RightInput.place
  map x y := homComplexMap₀ F (realizeLeft K L F G x) (realizeLeft K L F G y)
  map_id x := F.mapMat_.map_id (realizeLeft K L F G x).X
  map_comp _ _ _ f g := F.mapMat_.map_comp f g

/-- The right functor on the same enhancement. -/
@[expose]
def rightFunctor : DGFunctor (rightCategory (k := k) K L F G) (leftCategory K L F G) where
  obj := LeftInput.close
  map x y := homComplexMap₀ G (realizeRight K L F G x) (realizeRight K L F G y)
  map_id x := G.mapMat_.map_id (realizeRight K L F G x).X
  map_comp _ _ _ f g := G.mapMat_.map_comp f g

variable {F G}

/-- A linear adjunction extends to the full homological Hom complexes of a small
family closed under the two functors. The unit and counit are diagonal in the
complex coordinates. Both triangles and both naturality squares are strict
in the quantum-preserving enhancement (F l.1248–1255 and 1515–1528). -/
def normalizedAdjunction₀ (adj : F ⊣ G) :
    NormalizedAdjunction (leftFunctor (k := k) K L F G) (rightFunctor K L F G) where
  unit x := unitMatrix adj (realizeLeft K L F G x)
  unit_deg x := diagonal_deg _ (realizeLeft K L F G x).deg
  unit_closed x := (homDifferential_zero_iff (unitMatrix adj (realizeLeft K L F G x))
    (diagonal_deg _ (realizeLeft K L F G x).deg)).2
      (unitMatrix_natural adj _ _ (realizeLeft K L F G x).d)
  unit_natural x x' := unitMatrix_natural adj (realizeLeft K L F G x) (realizeLeft K L F G x')
  counit y := counitMatrix adj (realizeRight K L F G y)
  counit_deg y := diagonal_deg _ (realizeRight K L F G y).deg
  counit_closed y := (homDifferential_zero_iff (counitMatrix adj (realizeRight K L F G y))
    (diagonal_deg _ (realizeRight K L F G y).deg)).2
      (counitMatrix_natural adj _ _ (realizeRight K L F G y).d).symm
  counit_natural y y' := counitMatrix_natural adj (realizeRight K L F G y) (realizeRight K L F G y')
  left_triangle x := unitMatrix_triangle adj (realizeLeft K L F G x)
  right_triangle y := counitMatrix_triangle adj (realizeRight K L F G y)

/-- The normalized unit reads the original unit at each summand of the free input. -/
theorem normalizedAdjunction₀_unit_entry (adj : F ⊣ G) (x : LeftInput I J)
    (i : (realizeLeft K L F G x).X.ι) :
    (normalizedAdjunction₀ (k := k) K L adj).unit x i i =
      adj.unit.app ((realizeLeft K L F G x).X.X i) := by
  simp [normalizedAdjunction₀, unitMatrix, diagonal]

/-- The normalized counit reads the original counit at each target summand. -/
theorem normalizedAdjunction₀_counit_entry (adj : F ⊣ G) (y : RightInput I J)
    (i : (realizeRight K L F G y).X.ι) :
    (normalizedAdjunction₀ (k := k) K L adj).counit y i i =
      adj.counit.app ((realizeRight K L F G y).X.X i) := by
  simp [normalizedAdjunction₀, counitMatrix, diagonal]

/-- The free-input mate applies the original adjunction to each matrix entry,
including matrices of nonzero homological degree (F l.812–826, 1539–1545). -/
theorem normalizedAdjunction₀_mate_entry (adj : F ⊣ G) (x : LeftInput I J) (y : RightInput I J)
    (f : ((Cx.map F).obj (realizeLeft K L F G x)).X ⟶ (realizeRight K L F G y).X)
    (i : (realizeLeft K L F G x).X.ι) (j : (realizeRight K L F G y).X.ι) :
    ((normalizedAdjunction₀ (k := k) K L adj).mate x y).f f i j =
      adj.unit.app ((realizeLeft K L F G x).X.X i) ≫ G.map (f i j) := by
  rw [NormalizedAdjunction.mate_apply]
  exact diagonal_comp_apply (fun t => adj.unit.app ((realizeLeft K L F G x).X.X t))
    (G.mapMat_.map f) i j

end AdjunctionOn

end ExoticS4.Gl2.Tangle.Cx
