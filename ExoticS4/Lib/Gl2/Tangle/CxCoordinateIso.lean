/- Finite componentwise coordinate changes for chain complexes (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.Cx

/-! # Coordinate isomorphisms
Sparse finite matrices attach a chosen isomorphism to each summand along a bijection.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MatIndex
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category A] [Preadditive A] {M N Q : Mat_ A}

open Classical in
/-- The forward sparse matrix of a componentwise coordinate change. -/
def coordinateHom (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) : M ⟶ N :=
  fun i j => if h : e i = j then (c i).hom ≫ eqToHom (congrArg N.X h) else 0

open Classical in
/-- The explicit inverse sparse matrix. -/
def coordinateInv (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) : N ⟶ M :=
  fun j i => if h : e i = j then eqToHom (congrArg N.X h).symm ≫ (c i).inv else 0

/-- Multiplication by the forward coordinate matrix selects the corresponding row. -/
theorem coordinateHom_comp (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    (f : N ⟶ Q) (i : M.ι) (j : Q.ι) :
    (coordinateHom e c ≫ f) i j = (c i).hom ≫ f (e i) j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single (e i)]
  all_goals simp [coordinateHom, eq_comm]
  exact fun b hn => by simp only [dite_eq_right hn, Limits.zero_comp]

/-- Right multiplication selects the corresponding column. -/
theorem comp_coordinateHom (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    (f : Q ⟶ M) (i : Q.ι) (j : M.ι) :
    (f ≫ coordinateHom e c) i (e j) = f i j ≫ (c j).hom := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  all_goals simp [coordinateHom, e.injective.eq_iff]
  exact fun b hn => by simp only [dite_eq_right hn, Limits.comp_zero]

/-- The sparse matrices cancel exactly on the original family. -/
theorem coordinateHom_inv_id (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) :
    coordinateHom e c ≫ coordinateInv e c = 𝟙 M := by
  classical
  refine Mat_.hom_ext _ _ (fun i j => ?_)
  rw [coordinateHom_comp]
  rcases eq_or_ne i j with rfl | h <;>
    simp_all [coordinateInv, e.injective.eq_iff, eq_comm]

/-- The inverse matrices cancel exactly on the relabelled family. -/
theorem coordinateInv_hom_id (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) :
    coordinateInv e c ≫ coordinateHom e c = 𝟙 N := by
  classical
  refine Mat_.hom_ext _ _ (fun a b => ?_)
  rcases And.intro (e.surjective a) (e.surjective b) with ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  rw [comp_coordinateHom]
  rcases eq_or_ne i j with rfl | h <;>
    simp_all [coordinateInv, e.injective.eq_iff, eq_comm]

/-- An explicit isomorphism of finite families, including both sparse matrices. -/
def coordinateIso (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i)) : M ≅ N where
  hom := coordinateHom e c
  inv := coordinateInv e c
  hom_inv_id := coordinateHom_inv_id e c
  inv_hom_id := coordinateInv_hom_id e c

end ExoticS4.Gl2.Tangle.MatIndex

namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category A] [Preadditive A] (K L : Cx A)

/-- A degree-compatible summand correspondence gives a degree-zero forward matrix. -/
theorem coordinateHom_deg (e : K.X.ι ≃ L.X.ι)
    (c : ∀ i, K.X.X i ≅ L.X.X (e i)) (hd : ∀ i, L.deg (e i) = K.deg i) :
    IsHomog K.deg L.deg 0 (MatIndex.coordinateHom e c) := by
  classical
  intro i j hn
  exact if h : e i = j then by simpa only [← h, add_zero] using hd i
    else (hn (by simp only [MatIndex.coordinateHom, dite_eq_right h])).elim

/-- The explicit inverse preserves degree too. -/
theorem coordinateInv_deg (e : K.X.ι ≃ L.X.ι)
    (c : ∀ i, K.X.X i ≅ L.X.X (e i)) (hd : ∀ i, L.deg (e i) = K.deg i) :
    IsHomog L.deg K.deg 0 (MatIndex.coordinateInv e c) := by
  classical
  intro j i hn
  exact if h : e i = j then by simpa only [← h, add_zero] using (hd i).symm
    else (hn (by simp only [MatIndex.coordinateInv, dite_eq_right h])).elim

/-- Componentwise compatibility is precisely the forward matrix chain equation. -/
theorem coordinateHom_comm (e : K.X.ι ≃ L.X.ι)
    (c : ∀ i, K.X.X i ≅ L.X.X (e i))
    (hc : ∀ i j, K.d i j ≫ (c j).hom = (c i).hom ≫ L.d (e i) (e j)) :
    K.d ≫ MatIndex.coordinateHom e c = MatIndex.coordinateHom e c ≫ L.d := by
  classical
  refine Mat_.hom_ext _ _ (fun i b => ?_)
  obtain ⟨j, rfl⟩ := e.surjective b
  simpa only [MatIndex.comp_coordinateHom, MatIndex.coordinateHom_comp] using hc i j

/-- The inverse matrix is a chain map whenever the forward matrix is. -/
theorem coordinateInv_comm (e : K.X.ι ≃ L.X.ι)
    (c : ∀ i, K.X.X i ≅ L.X.X (e i))
    (hc : ∀ i j, K.d i j ≫ (c j).hom = (c i).hom ≫ L.d (e i) (e j)) :
    L.d ≫ MatIndex.coordinateInv e c = MatIndex.coordinateInv e c ≫ K.d := by
  classical
  apply (cancel_mono (MatIndex.coordinateIso e c).hom).mp
  change (L.d ≫ MatIndex.coordinateInv e c) ≫ MatIndex.coordinateHom e c =
    (MatIndex.coordinateInv e c ≫ K.d) ≫ MatIndex.coordinateHom e c
  rw [Category.assoc, MatIndex.coordinateInv_hom_id, Category.comp_id,
    Category.assoc, coordinateHom_comm K L e c hc, ← Category.assoc,
    MatIndex.coordinateInv_hom_id, Category.id_comp]

/-- An explicit chain isomorphism from a bijection and compatible termwise cylinders. -/
def coordinateIso (e : K.X.ι ≃ L.X.ι) (c : ∀ i, K.X.X i ≅ L.X.X (e i))
    (hd : ∀ i, L.deg (e i) = K.deg i)
    (hc : ∀ i j, K.d i j ≫ (c j).hom = (c i).hom ≫ L.d (e i) (e j)) : K ≅ L where
  hom := ⟨MatIndex.coordinateHom e c, coordinateHom_deg K L e c hd,
    coordinateHom_comm K L e c hc⟩
  inv := ⟨MatIndex.coordinateInv e c, coordinateInv_deg K L e c hd,
    coordinateInv_comm K L e c hc⟩
  hom_inv_id := Cx.hom_ext (MatIndex.coordinateHom_inv_id e c)
  inv_hom_id := Cx.hom_ext (MatIndex.coordinateInv_hom_id e c)

/-- Reindexing a finite differential preserves its square-zero equation. -/
theorem reindex_square_zero (I : Type) [Fintype I] (e : I ≃ K.X.ι) (i j : I) :
    (∑ t : I, K.d (e i) (e t) ≫ K.d (e t) (e j)) = 0 := by
  classical
  rw [e.sum_comp (fun t => K.d (e i) t ≫ K.d t (e j))]
  exact congrArg (fun f : K.X ⟶ K.X => f (e i) (e j)) K.d_comp_d

/-- Put a finite complex on an equivalent index type, preserving every entry. -/
def reindex (I : Type) [Fintype I] (e : I ≃ K.X.ι) : Cx A where
  X := ⟨I, fun i => K.X.X (e i)⟩
  deg i := K.deg (e i)
  d i j := K.d (e i) (e j)
  d_deg i j hn := K.d_deg (e i) (e j) hn
  d_comp_d := Mat_.hom_ext _ _ (fun i j => reindex_square_zero K I e i j)

/-- Reindexing is an explicit chain isomorphism. -/
def reindexIso (I : Type) [Fintype I] (e : I ≃ K.X.ι) : reindex K I e ≅ K :=
  coordinateIso (reindex K I e) K e (fun _ => Iso.refl _) (fun _ => rfl)
    (fun _ _ => by simp only [reindex, Iso.refl_hom, Category.comp_id, Category.id_comp])

end ExoticS4.Gl2.Tangle.Cx
