/-
The tensor product of finite complexes along a biadditive functor, with the Koszul sign of
paper F, l.1283.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Tensor products of finite complexes

Let `T : Pairing A B D` be a biadditive functor of two variables. It extends to matrices
(`Pairing.matObj`, `Pairing.matMap`) and to complexes: `T.tensor K L` has the members
`T.obj (K i) (L j)` in degree `deg i + deg j` and the differential

`d (x ⊗ y) = d x ⊗ y + (-1)^{deg x} x ⊗ d y`.

This is the sign rule of F l.1283 ("interchanging two homogeneous complex factors uses
`(-1)^{h₁ h₂}`"). The tensor product is functorial for chain maps (`Pairing.tensorMap`) and
preserves homotopies in each variable, hence homotopy equivalences (`Pairing.tensorHEquiv`).
This is what makes Reidemeister invariance local: a homotopy equivalence of the complexes of a
piece of a tangle diagram gives one for the whole diagram.
-/

@[expose] public noncomputable section

universe v u

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {A : Type*} {B : Type*} {D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D]

namespace Pairing

variable (T : Pairing A B D)

section Additive

variable {X X' : A} {Y Y' : B}

theorem map_zero_left (g : Y ⟶ Y') : T.map (0 : X ⟶ X') g = 0 := by
  have h := T.map_add_left (0 : X ⟶ X') 0 g
  rwa [add_zero, left_eq_add] at h

theorem map_zero_right (f : X ⟶ X') : T.map f (0 : Y ⟶ Y') = 0 := by
  have h := T.map_add_right f (0 : Y ⟶ Y') 0
  rwa [add_zero, left_eq_add] at h

/-- `T.map` as an additive map of its first argument. -/
def mapLeftHom (g : Y ⟶ Y') : (X ⟶ X') →+ (T.obj X Y ⟶ T.obj X' Y') where
  toFun f := T.map f g
  map_zero' := T.map_zero_left g
  map_add' f f' := T.map_add_left f f' g

/-- `T.map` as an additive map of its second argument. -/
def mapRightHom (f : X ⟶ X') : (Y ⟶ Y') →+ (T.obj X Y ⟶ T.obj X' Y') where
  toFun g := T.map f g
  map_zero' := T.map_zero_right f
  map_add' g g' := T.map_add_right f g g'

theorem map_sum_left {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X')) (g : Y ⟶ Y') :
    T.map (∑ i ∈ s, f i) g = ∑ i ∈ s, T.map (f i) g := map_sum (T.mapLeftHom g) f s

theorem map_sum_right {ι : Type*} (s : Finset ι) (f : X ⟶ X') (g : ι → (Y ⟶ Y')) :
    T.map f (∑ i ∈ s, g i) = ∑ i ∈ s, T.map f (g i) := map_sum (T.mapRightHom f) g s

theorem map_neg_left (f : X ⟶ X') (g : Y ⟶ Y') : T.map (-f) g = -T.map f g :=
  map_neg (T.mapLeftHom g) f

theorem map_neg_right (f : X ⟶ X') (g : Y ⟶ Y') : T.map f (-g) = -T.map f g :=
  map_neg (T.mapRightHom f) g

end Additive

/-! ### Matrices -/

/-- The action on matrices of objects. -/
def matObj (M : Mat_ A) (N : Mat_ B) : Mat_ D :=
  ⟨M.ι × N.ι, fun p => T.obj (M.X p.1) (N.X p.2)⟩

/-- The action on matrices of morphisms. -/
def matMap {M M' : Mat_ A} {N N' : Mat_ B} (f : M ⟶ M') (g : N ⟶ N') :
    T.matObj M N ⟶ T.matObj M' N' :=
  fun p q => T.map (f p.1 q.1) (g p.2 q.2)

variable {M M' M'' : Mat_ A} {N N' N'' : Mat_ B}

theorem matMap_apply (f : M ⟶ M') (g : N ⟶ N') (p : M.ι × N.ι) (q : M'.ι × N'.ι) :
    T.matMap f g p q = T.map (f p.1 q.1) (g p.2 q.2) := rfl

theorem matMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    T.matMap (f ≫ f') (g ≫ g') = T.matMap f g ≫ T.matMap f' g' := by
  ext p q
  change T.map ((f ≫ f') p.1 q.1) ((g ≫ g') p.2 q.2) = ∑ r : M'.ι × N'.ι,
    T.map (f p.1 r.1) (g p.2 r.2) ≫ T.map (f' r.1 q.1) (g' r.2 q.2)
  rw [Mat_.comp_apply, Mat_.comp_apply, map_sum_left]
  simp_rw [map_sum_right, T.map_comp]
  exact (Fintype.sum_prod_type (fun r : M'.ι × N'.ι =>
    T.map (f p.1 r.1) (g p.2 r.2) ≫ T.map (f' r.1 q.1) (g' r.2 q.2))).symm

theorem matMap_id (M : Mat_ A) (N : Mat_ B) : T.matMap (𝟙 M) (𝟙 N) = 𝟙 (T.matObj M N) := by
  ext p q
  change T.map ((𝟙 M : Mat_.Hom M M) p.1 q.1) ((𝟙 N : Mat_.Hom N N) p.2 q.2) =
    (𝟙 (T.matObj M N) : Mat_.Hom _ _) p q
  by_cases h₁ : p.1 = q.1
  · by_cases h₂ : p.2 = q.2
    · obtain rfl : p = q := Prod.ext h₁ h₂
      rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self]
      exact T.map_id _ _
    · rw [Mat_.id_apply_of_ne N _ _ h₂, map_zero_right,
        Mat_.id_apply_of_ne _ _ _ fun h => h₂ (congrArg Prod.snd h)]
      rfl
  · rw [Mat_.id_apply_of_ne M _ _ h₁, map_zero_left,
      Mat_.id_apply_of_ne _ _ _ fun h => h₁ (congrArg Prod.fst h)]
    rfl

theorem matMap_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    T.matMap (f + f') g = T.matMap f g + T.matMap f' g := by
  ext p q
  exact T.map_add_left _ _ _

theorem matMap_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    T.matMap f (g + g') = T.matMap f g + T.matMap f g' := by
  ext p q
  exact T.map_add_right _ _ _

theorem matMap_zero_left (g : N ⟶ N') : T.matMap (0 : M ⟶ M') g = 0 := by
  ext p q
  exact T.map_zero_left _

theorem matMap_zero_right (f : M ⟶ M') : T.matMap f (0 : N ⟶ N') = 0 := by
  ext p q
  exact T.map_zero_right _

theorem matMap_neg_left (f : M ⟶ M') (g : N ⟶ N') : T.matMap (-f) g = -T.matMap f g := by
  ext p q
  exact T.map_neg_left _ _

theorem isHomog_matMap {dM : M.ι → ℤ} {dM' : M'.ι → ℤ} {dN : N.ι → ℤ} {dN' : N'.ι → ℤ}
    {n m : ℤ} {f : M ⟶ M'} {g : N ⟶ N'} (hf : IsHomog dM dM' n f) (hg : IsHomog dN dN' m g) :
    IsHomog (M := T.matObj M N) (N := T.matObj M' N') (fun p => dM p.1 + dN p.2)
      (fun p => dM' p.1 + dN' p.2) (n + m) (T.matMap f g) := by
  intro p q h
  have h₁ : f p.1 q.1 ≠ 0 := fun h' => h (by
    change T.map (f p.1 q.1) (g p.2 q.2) = 0
    rw [h', map_zero_left])
  have h₂ : g p.2 q.2 ≠ 0 := fun h' => h (by
    change T.map (f p.1 q.1) (g p.2 q.2) = 0
    rw [h', map_zero_right])
  change dM' q.1 + dN' q.2 = dM p.1 + dN p.2 + (n + m)
  rw [hf _ _ h₁, hg _ _ h₂]
  ring

end Pairing

/-! ### The sign operator -/

namespace Cx

/-- The sign operator `x ↦ (-1)^{deg x} x`. -/
def sgn (K : Cx A) : K.X ⟶ K.X := fun i j => (K.deg i).negOnePow • (𝟙 K.X : K.X ⟶ K.X) i j

variable {K L : Cx A}

theorem sgn_comp_apply (f : K.X ⟶ L.X) (i : K.X.ι) (k : L.X.ι) :
    (K.sgn ≫ f) i k = (K.deg i).negOnePow • f i k := by
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  · rw [sgn, Mat_.id_apply_self, Units.smul_def, Preadditive.zsmul_comp, Category.id_comp,
      Units.smul_def]
  · intro j _ hj
    rw [sgn, Mat_.id_apply_of_ne _ _ _ hj.symm, smul_zero, Limits.zero_comp]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem comp_sgn_apply (f : K.X ⟶ L.X) (i : K.X.ι) (k : L.X.ι) :
    (f ≫ L.sgn) i k = (L.deg k).negOnePow • f i k := by
  rw [Mat_.comp_apply, Finset.sum_eq_single k]
  · rw [sgn, Mat_.id_apply_self, Units.smul_def, Preadditive.comp_zsmul, Category.comp_id,
      Units.smul_def]
  · intro j _ hj
    rw [sgn, Mat_.id_apply_of_ne _ _ _ hj, smul_zero, Limits.comp_zero]
  · intro h
    exact (h (Finset.mem_univ k)).elim

theorem sgn_comp_sgn (K : Cx A) : K.sgn ≫ K.sgn = 𝟙 K.X := by
  ext i j
  rw [sgn_comp_apply, sgn, smul_smul, ← Int.negOnePow_add,
    Int.negOnePow_even _ (Even.add_self _), one_smul]

theorem isHomog_sgn (K : Cx A) : IsHomog K.deg K.deg 0 K.sgn := by
  intro i j h
  by_cases hij : i = j
  · rw [hij, add_zero]
  · refine (h ?_).elim
    rw [sgn, Mat_.id_apply_of_ne _ _ _ hij, smul_zero]

theorem sgn_comm {f : K.X ⟶ L.X} (hf : IsHomog K.deg L.deg 0 f) : K.sgn ≫ f = f ≫ L.sgn := by
  ext i k
  rw [sgn_comp_apply, comp_sgn_apply]
  by_cases h : f i k = 0
  · rw [h, smul_zero, smul_zero]
  · rw [hf i k h, add_zero]

theorem sgn_anticomm {n : ℤ} {f : K.X ⟶ L.X} (hf : IsHomog K.deg L.deg n f) (hn : Odd n) :
    K.sgn ≫ f = -(f ≫ L.sgn) := by
  ext i k
  change _ = -((f ≫ L.sgn) i k)
  rw [sgn_comp_apply, comp_sgn_apply]
  by_cases h : f i k = 0
  · rw [h, smul_zero, smul_zero, neg_zero]
  · rw [hf i k h, Int.negOnePow_add, Int.negOnePow_odd n hn, mul_neg, mul_one, Units.smul_def,
      Units.smul_def, Units.val_neg, neg_smul, neg_neg]

end Cx

/-! ### Complexes -/

namespace Pairing

variable (T : Pairing A B D)

open Cx

/-- The tensor product of two complexes, with differential
`d (x ⊗ y) = d x ⊗ y + (-1)^{deg x} x ⊗ d y`. -/
def tensor (K : Cx A) (L : Cx B) : Cx D where
  X := T.matObj K.X L.X
  deg p := K.deg p.1 + L.deg p.2
  d := T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d
  d_deg := ((T.isHomog_matMap K.d_deg IsHomog.id).of_eq (add_zero 1)).add
    ((T.isHomog_matMap K.isHomog_sgn L.d_deg).of_eq (zero_add 1))
  d_comp_d := by
    rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, ← matMap_comp,
      ← matMap_comp, ← matMap_comp, ← matMap_comp, K.d_comp_d, L.d_comp_d, matMap_zero_left,
      matMap_zero_right, Category.id_comp, Category.comp_id, sgn_anticomm K.d_deg odd_one,
      matMap_neg_left]
    abel

/-- The tensor product of two chain maps. -/
def tensorMap {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') (ψ : L ⟶ L') :
    T.tensor K L ⟶ T.tensor K' L' where
  f := T.matMap φ.f ψ.f
  deg := (T.isHomog_matMap φ.deg ψ.deg).of_eq (add_zero 0)
  comm := by
    change (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫ T.matMap φ.f ψ.f =
      T.matMap φ.f ψ.f ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d)
    rw [Preadditive.add_comp, Preadditive.comp_add, ← matMap_comp, ← matMap_comp, ← matMap_comp,
      ← matMap_comp, φ.comm, ψ.comm, sgn_comm φ.deg, Category.id_comp, Category.comp_id]

theorem tensorMap_id (K : Cx A) (L : Cx B) : T.tensorMap (𝟙 K) (𝟙 L) = 𝟙 (T.tensor K L) :=
  Cx.hom_ext (T.matMap_id K.X L.X)

theorem tensorMap_comp {K K' K'' : Cx A} {L L' L'' : Cx B} (φ : K ⟶ K') (φ' : K' ⟶ K'')
    (ψ : L ⟶ L') (ψ' : L' ⟶ L'') :
    T.tensorMap (φ ≫ φ') (ψ ≫ ψ') = T.tensorMap φ ψ ≫ T.tensorMap φ' ψ' :=
  Cx.hom_ext (T.matMap_comp φ.f φ'.f ψ.f ψ'.f)

theorem tensorMap_homotopic_left {K K' : Cx A} {L L' : Cx B} {φ φ' : K ⟶ K'}
    (h : Homotopic φ φ') (ψ : L ⟶ L') : Homotopic (T.tensorMap φ ψ) (T.tensorMap φ' ψ) := by
  obtain ⟨h⟩ := h
  refine ⟨⟨T.matMap h.h ψ.f, (T.isHomog_matMap h.deg ψ.deg).of_eq (add_zero _), ?_⟩⟩
  change T.matMap φ.f ψ.f = (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫ T.matMap h.h ψ.f +
    T.matMap h.h ψ.f ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d) + T.matMap φ'.f ψ.f
  rw [Preadditive.add_comp, Preadditive.comp_add, ← matMap_comp, ← matMap_comp, ← matMap_comp,
    ← matMap_comp, ψ.comm, sgn_anticomm h.deg (by decide), Category.id_comp, Category.comp_id,
    matMap_neg_left, h.eq, matMap_add_left, matMap_add_left]
  abel

theorem tensorMap_homotopic_right {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') {ψ ψ' : L ⟶ L'}
    (h : Homotopic ψ ψ') : Homotopic (T.tensorMap φ ψ) (T.tensorMap φ ψ') := by
  obtain ⟨h⟩ := h
  refine ⟨⟨T.matMap (K.sgn ≫ φ.f) h.h,
    (T.isHomog_matMap (K.isHomog_sgn.comp φ.deg) h.deg).of_eq (by norm_num), ?_⟩⟩
  change T.matMap φ.f ψ.f = (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫
      T.matMap (K.sgn ≫ φ.f) h.h +
    T.matMap (K.sgn ≫ φ.f) h.h ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d) +
      T.matMap φ.f ψ'.f
  have h₁ : K.sgn ≫ K.sgn ≫ φ.f = φ.f := by
    rw [← Category.assoc, sgn_comp_sgn, Category.id_comp]
  have h₂ : (K.sgn ≫ φ.f) ≫ K'.sgn = φ.f := by
    rw [Category.assoc, ← sgn_comm φ.deg]
    exact h₁
  have h₃ : K.d ≫ K.sgn ≫ φ.f = -((K.sgn ≫ φ.f) ≫ K'.d) := by
    rw [Category.assoc, ← φ.comm, ← Category.assoc K.sgn, sgn_anticomm K.d_deg odd_one,
      Preadditive.neg_comp, neg_neg, Category.assoc]
  rw [Preadditive.add_comp, Preadditive.comp_add, ← matMap_comp, ← matMap_comp, ← matMap_comp,
    ← matMap_comp, h₁, h₂, h₃, Category.id_comp, Category.comp_id, matMap_neg_left, h.eq,
    matMap_add_right, matMap_add_right]
  abel

/-- The tensor product of two homotopy equivalences. -/
def tensorHEquiv {K K' : Cx A} {L L' : Cx B} (e : HEquiv K K') (e' : HEquiv L L') :
    HEquiv (T.tensor K L) (T.tensor K' L') where
  hom := T.tensorMap e.hom e'.hom
  inv := T.tensorMap e.inv e'.inv
  hom_inv := by
    rw [← tensorMap_comp, ← tensorMap_id]
    exact (T.tensorMap_homotopic_left e.hom_inv _).trans (T.tensorMap_homotopic_right _ e'.hom_inv)
  inv_hom := by
    rw [← tensorMap_comp, ← tensorMap_id]
    exact (T.tensorMap_homotopic_left e.inv_hom _).trans (T.tensorMap_homotopic_right _ e'.inv_hom)

end Pairing

end ExoticS4.Gl2.Tangle
