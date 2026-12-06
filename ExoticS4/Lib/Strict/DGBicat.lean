/-
Tensor products of dg categories, strict dg bicategories, and module families for Route S K.9.
Blueprint-F 5.3 (K.9); F l.205-266, 427-438, 549-576; X l.1752-1756, 3209-3232, 5857-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceMap

/-!
# Tensor products of `DGCat`s, strict `DGBicat`s, and module families

This file constructs:
- `GComplex.tensorAssoc`, `GComplex.tensorAssocInv`, and the Koszul middle-four
  interchange `GComplex.middleFour`;
- `DGCat.tensor C D : DGCat k`, its Koszul symmetry `DGCat.braid`, and external
  tensor products `LeftModule.boxtimes`;
- `Strict.DGBicat k` (strict dg bicategories of seam bands `A(S)(p, p')`) and
  `Strict.StrictMonoidalDGCat k` (one-configuration specialization);
- `DGBicat.RightFamily`, `DGBicat.LeftFamily`, and `DGBicat.BimoduleFamily`
  (with `BimoduleFamily.homBimodule` producing the strict `A(p, p')`-bimodule
  `Hom(m a, b n)` whose trace is `Hom` in the self-glued category).
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Associativity `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` as a bigraded chain map (no Koszul sign). -/
def tensorAssoc (A B C : GComplex k) :
    Hom ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  f := (TensorProduct.assoc k A.V B.V C.V).toLinearMap
  comm := by
    refine TensorProduct.ext' fun xy z => ?_
    let lhsZ : A.V ⊗[k] B.V →ₗ[k] A.V ⊗[k] (B.V ⊗[k] C.V) :=
      (TensorProduct.assoc k A.V B.V C.V).toLinearMap ∘ₗ
        ((A.tensor B).tensor C).d ∘ₗ (TensorProduct.mk k (A.V ⊗[k] B.V) C.V).flip z
    let rhsZ : A.V ⊗[k] B.V →ₗ[k] A.V ⊗[k] (B.V ⊗[k] C.V) :=
      (A.tensor (B.tensor C)).d ∘ₗ (TensorProduct.assoc k A.V B.V C.V).toLinearMap ∘ₗ
        (TensorProduct.mk k (A.V ⊗[k] B.V) C.V).flip z
    change lhsZ xy = rhsZ xy
    refine LinearMap.congr_fun (TensorProduct.ext' fun x y => ?_) xy
    change (TensorProduct.assoc k A.V B.V C.V)
        ((A.d x ⊗ₜ y + A.sgn x ⊗ₜ B.d y) ⊗ₜ z + (A.sgn x ⊗ₜ B.sgn y) ⊗ₜ C.d z) =
      A.d x ⊗ₜ (y ⊗ₜ z) + A.sgn x ⊗ₜ (B.d y ⊗ₜ z + B.sgn y ⊗ₜ C.d z)
    simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_tmul, add_assoc]
  deg_le h q := tensorDeg_le (A.tensor B) C fun h₁ q₁ xy z hxy hz => by
    refine (tensorDeg_le A B
      (S := ((A.tensor (B.tensor C)).deg h q).comap
        ((TensorProduct.assoc k A.V B.V C.V).toLinearMap ∘ₗ
          (TensorProduct.mk k (A.V ⊗[k] B.V) C.V).flip z))
      fun h₂ q₂ x y hx hy => ?_) hxy
    exact tmul_mem_tensorDeg A (B.tensor C) hx
      (tmul_mem_tensorDeg B C hy hz rfl rfl) (by omega) (by omega)

/-- Inverse associativity `A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C` as a bigraded chain map. -/
def tensorAssocInv (A B C : GComplex k) :
    Hom (A.tensor (B.tensor C)) ((A.tensor B).tensor C) where
  f := (TensorProduct.assoc k A.V B.V C.V).symm.toLinearMap
  comm := by
    refine TensorProduct.ext' fun x yz => ?_
    let lhsX : B.V ⊗[k] C.V →ₗ[k] (A.V ⊗[k] B.V) ⊗[k] C.V :=
      (TensorProduct.assoc k A.V B.V C.V).symm.toLinearMap ∘ₗ
        (A.tensor (B.tensor C)).d ∘ₗ TensorProduct.mk k A.V (B.V ⊗[k] C.V) x
    let rhsX : B.V ⊗[k] C.V →ₗ[k] (A.V ⊗[k] B.V) ⊗[k] C.V :=
      ((A.tensor B).tensor C).d ∘ₗ (TensorProduct.assoc k A.V B.V C.V).symm.toLinearMap ∘ₗ
        TensorProduct.mk k A.V (B.V ⊗[k] C.V) x
    change lhsX yz = rhsX yz
    refine LinearMap.congr_fun (TensorProduct.ext' fun y z => ?_) yz
    change (TensorProduct.assoc k A.V B.V C.V).symm
        (A.d x ⊗ₜ (y ⊗ₜ z) + A.sgn x ⊗ₜ (B.d y ⊗ₜ z + B.sgn y ⊗ₜ C.d z)) =
      (A.d x ⊗ₜ y + A.sgn x ⊗ₜ B.d y) ⊗ₜ z + (A.sgn x ⊗ₜ B.sgn y) ⊗ₜ C.d z
    simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_symm_tmul, add_assoc]
  deg_le h q := tensorDeg_le A (B.tensor C) fun h₁ q₁ x yz hx hyz => by
    refine (tensorDeg_le B C
      (S := (((A.tensor B).tensor C).deg h q).comap
        ((TensorProduct.assoc k A.V B.V C.V).symm.toLinearMap ∘ₗ
          TensorProduct.mk k A.V (B.V ⊗[k] C.V) x))
      fun h₂ q₂ y z hy hz => ?_) hyz
    exact tmul_mem_tensorDeg (A.tensor B) C
      (tmul_mem_tensorDeg A B hx hy rfl rfl) hz (by omega) (by omega)

/-- Koszul middle-four interchange `(A ⊗ B) ⊗ (C ⊗ D) → (A ⊗ C) ⊗ (B ⊗ D)`. -/
def middleFour (A B C D : GComplex k) :
    Hom ((A.tensor B).tensor (C.tensor D)) ((A.tensor C).tensor (B.tensor D)) :=
  (tensorAssocInv A C (B.tensor D)).comp
    (((Hom.id A).tensorMap
      ((tensorAssoc C B D).comp
        (((koszulHom B C).tensorMap (Hom.id D)).comp (tensorAssocInv B C D)))).comp
      (tensorAssoc A B (C.tensor D)))

/-- Action of `middleFour` when the swapped inner factors are homogeneous. -/
theorem middleFour_tmul (A B C D : GComplex k) (x : A.V) {y : B.V} {z : C.V} (w : D.V)
    {h₂ q₂ h₃ q₃ : ℤ} (hy : y ∈ B.deg h₂ q₂) (hz : z ∈ C.deg h₃ q₃) :
    (middleFour A B C D).f ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w)) =
      (Int.negOnePow (h₂ * h₃) : ℤ) • ((x ⊗ₜ z) ⊗ₜ (y ⊗ₜ w) :
        ((A.tensor C).tensor (B.tensor D)).V) := by
  let ψ : C.V ⊗[k] B.V →ₗ[k] ((A.tensor C).tensor (B.tensor D)).V :=
    (tensorAssocInv A C (B.tensor D)).f ∘ₗ
      TensorProduct.mk k A.V (C.tensor (B.tensor D)).V x ∘ₗ
      (tensorAssoc C B D).f ∘ₗ
      (TensorProduct.mk k (C.tensor B).V D.V).flip w
  have h₁ : (middleFour A B C D).f ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w)) = ψ (koszul B C (y ⊗ₜ z)) := rfl
  exact h₁.trans ((congrArg ψ (koszul_tmul B C hy hz)).trans (map_zsmul ψ _ _))

/-- Maps out of `(A ⊗ B) ⊗ (C ⊗ D)` are determined by four-fold homogeneous pure tensors. -/
theorem tensor_hom_ext₂ (A B C D : GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    {f g : ((A.tensor B).tensor (C.tensor D)).V →ₗ[k] W}
    (hfg : ∀ h₁ q₁ h₂ q₂ h₃ q₃ h₄ q₄ (x : A.V) (y : B.V) (z : C.V) (w : D.V),
      x ∈ A.deg h₁ q₁ → y ∈ B.deg h₂ q₂ → z ∈ C.deg h₃ q₃ → w ∈ D.deg h₄ q₄ →
        f ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w)) = g ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w))) : f = g := by
  refine tensor_hom_ext (A.tensor B) (C.tensor D) fun a₁ b₁ a₂ b₂ u₁ u₂ hu₁ hu₂ => ?_
  refine (tensorDeg_le A B
    (S := LinearMap.eqLocus
      (f ∘ₗ (TensorProduct.mk k (A.tensor B).V (C.tensor D).V).flip u₂)
      (g ∘ₗ (TensorProduct.mk k (A.tensor B).V (C.tensor D).V).flip u₂))
    fun h₁ q₁ x y hx hy => ?_) hu₁
  refine (tensorDeg_le C D
    (S := LinearMap.eqLocus
      (f ∘ₗ TensorProduct.mk k (A.tensor B).V (C.tensor D).V (x ⊗ₜ y))
      (g ∘ₗ TensorProduct.mk k (A.tensor B).V (C.tensor D).V (x ⊗ₜ y)))
    fun h₃ q₃ z w hz hw => ?_) hu₂
  exact hfg h₁ q₁ (a₁ - h₁) (b₁ - q₁) h₃ q₃ (a₂ - h₃) (b₂ - q₃) x y z w hx hy hz hw

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- Transport morphism complexes along object equalities. -/
def castHom (C : DGCat k) {a a' b b' : C.Obj} (ha : a = a') (hb : b = b') :
    GComplex.Hom (C.Hom a b) (C.Hom a' b') :=
  ha ▸ hb ▸ GComplex.Hom.id (C.Hom a b)

@[simp] theorem castHom_rfl (C : DGCat k) (a b : C.Obj) :
    C.castHom (rfl : a = a) (rfl : b = b) = GComplex.Hom.id (C.Hom a b) := rfl

@[simp] theorem castHom_comp (C : DGCat k) {a₀ a₁ a₂ b₀ b₁ b₂ : C.Obj}
    (ha₁ : a₀ = a₁) (ha₂ : a₁ = a₂) (hb₁ : b₀ = b₁) (hb₂ : b₁ = b₂) :
    (C.castHom ha₂ hb₂).comp (C.castHom ha₁ hb₁) =
      C.castHom (ha₁.trans ha₂) (hb₁.trans hb₂) := by
  subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl

@[simp] theorem castHom_id_obj (C : DGCat k) {a a' : C.Obj} (ha : a = a') :
    (C.castHom ha ha).f (C.id a) = C.id a' := by
  subst ha; rfl

theorem castHom_comp_f (C : DGCat k) {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.castHom ha hc).f ((C.comp a b c).f (g ⊗ₜ f)) =
      (C.comp a' b' c').f ((C.castHom hb hc).f g ⊗ₜ (C.castHom ha hb).f f) := by
  subst ha; subst hb; subst hc; rfl

private theorem negOnePow_congr_even (u v m : ℤ) (h : u = v + 2 * m) :
    (Int.negOnePow u : ℤ) = (Int.negOnePow v : ℤ) := by
  have hu : Int.negOnePow u = Int.negOnePow v := by
    rw [h, Int.negOnePow_add, Int.negOnePow_even (2 * m) (even_two_mul m), mul_one]
  exact congrArg Units.val hu

private theorem zsmul_tmul {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    (n • x) ⊗ₜ[k] y = n • (x ⊗ₜ[k] y) :=
  map_zsmul ((TensorProduct.mk k M N).flip y) n x

private theorem tmul_zsmul {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    x ⊗ₜ[k] (n • y) = n • (x ⊗ₜ[k] y) :=
  map_zsmul (TensorProduct.mk k M N x) n y

/-- Composition chain map for `C.tensor D`. -/
def tensorCompHom (C D : DGCat k) (p q r : C.Obj × D.Obj) :
    GComplex.Hom (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
      ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)))
      ((C.Hom p.1 r.1).tensor (D.Hom p.2 r.2)) :=
  ((C.comp p.1 q.1 r.1).tensorMap (D.comp p.2 q.2 r.2)).comp
    (GComplex.middleFour (C.Hom q.1 r.1) (D.Hom q.2 r.2) (C.Hom p.1 q.1) (D.Hom p.2 q.2))

/-- Formula for `tensorCompHom` on homogeneous inner factors. -/
theorem tensorCompHom_tmul (C D : DGCat k) (p q r : C.Obj × D.Obj)
    (f₂ : (C.Hom q.1 r.1).V) {g₂ : (D.Hom q.2 r.2).V}
    {f₁ : (C.Hom p.1 q.1).V} (g₁ : (D.Hom p.2 q.2).V)
    {h₂ q₂ h₁ q₁ : ℤ} (hg₂ : g₂ ∈ (D.Hom q.2 r.2).deg h₂ q₂)
    (hf₁ : f₁ ∈ (C.Hom p.1 q.1).deg h₁ q₁) :
    (tensorCompHom C D p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
      (Int.negOnePow (h₂ * h₁) : ℤ) •
        ((C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ⊗ₜ (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) :
          ((C.Hom p.1 r.1).tensor (D.Hom p.2 r.2)).V) :=
  (congrArg ((C.comp p.1 q.1 r.1).tensorMap (D.comp p.2 q.2 r.2)).f
    (GComplex.middleFour_tmul _ _ _ _ f₂ g₁ hg₂ hf₁)).trans
    (map_zsmul ((C.comp p.1 q.1 r.1).tensorMap (D.comp p.2 q.2 r.2)).f _ _)

/-- Tensor product of two bigraded dg categories with Koszul interchange (F l.205, 1283). -/
def tensor (C D : DGCat k) : DGCat k where
  Obj := C.Obj × D.Obj
  Hom p q := (C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)
  comp := tensorCompHom C D
  id p := C.id p.1 ⊗ₜ D.id p.2
  id_deg p := GComplex.tmul_mem_tensorDeg _ _ (C.id_deg p.1) (D.id_deg p.2)
    (add_zero 0) (add_zero 0)
  id_closed p := by
    rw [GComplex.tensor_d_tmul, C.id_closed p.1, D.id_closed p.2, zero_tmul, tmul_zero, add_zero]
  id_comp p q := by
    suffices hmap : (tensorCompHom C D p q q).f ∘ₗ
        TensorProduct.mk k ((C.Hom q.1 q.1).tensor (D.Hom q.2 q.2)).V
          ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V (C.id q.1 ⊗ₜ D.id q.2) = LinearMap.id from
      fun fg => LinearMap.congr_fun hmap fg
    refine GComplex.tensor_hom_ext (C.Hom p.1 q.1) (D.Hom p.2 q.2) fun h₁ q₁ h₂ q₂ f g hf _ => ?_
    refine (tensorCompHom_tmul C D p q q (C.id q.1) g (D.id_deg q.2) hf).trans ?_
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, C.id_comp, D.id_comp]
    rfl
  comp_id p q := by
    suffices hmap : (tensorCompHom C D p p q).f ∘ₗ
        (TensorProduct.mk k ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V
          ((C.Hom p.1 p.1).tensor (D.Hom p.2 p.2)).V).flip (C.id p.1 ⊗ₜ D.id p.2) =
        LinearMap.id from
      fun fg => LinearMap.congr_fun hmap fg
    refine GComplex.tensor_hom_ext (C.Hom p.1 q.1) (D.Hom p.2 q.2) fun h₁ q₁ h₂ q₂ f g _ hg => ?_
    refine (tensorCompHom_tmul C D p p q f (D.id p.2) hg (C.id_deg p.1)).trans ?_
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, C.comp_id, D.comp_id]
    rfl
  assoc p q r s := by
    intro fg₁ fg₂ fg₃
    let compL_map : (((C.Hom r.1 s.1).tensor (D.Hom r.2 s.2)).tensor
        ((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2))).V →ₗ[k]
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V →ₗ[k]
        ((C.Hom p.1 s.1).tensor (D.Hom p.2 s.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((tensorCompHom C D p q s).f ∘ₗ TensorProduct.map (tensorCompHom C D q r s).f LinearMap.id)
    let compR_map : (((C.Hom r.1 s.1).tensor (D.Hom r.2 s.2)).tensor
        ((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2))).V →ₗ[k]
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).V →ₗ[k]
        ((C.Hom p.1 s.1).tensor (D.Hom p.2 s.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((tensorCompHom C D p r s).f ∘ₗ
          TensorProduct.map LinearMap.id (tensorCompHom C D p q r).f ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
    suffices heq : compL_map = compR_map from
      LinearMap.congr_fun (LinearMap.congr_fun heq (fg₃ ⊗ₜ fg₂)) fg₁
    refine GComplex.tensor_hom_ext₂ (C.Hom r.1 s.1) (D.Hom r.2 s.2)
      (C.Hom q.1 r.1) (D.Hom q.2 r.2)
      fun h₃c q₃c h₃d q₃d h₂c q₂c h₂d q₂d f₃ g₃ f₂ g₂ hf₃ hg₃ hf₂ hg₂ => ?_
    refine GComplex.tensor_hom_ext (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun h₁c q₁c h₁d q₁d f₁ g₁ hf₁ hg₁ => ?_
    have hg₃₂ : (D.comp q.2 r.2 s.2).f (g₃ ⊗ₜ g₂) ∈
        (D.Hom q.2 s.2).deg (h₃d + h₂d) (q₃d + q₂d) :=
      D.compL_mem q.2 r.2 s.2 hg₃ hg₂ rfl rfl
    have hf₂₁ : (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ∈
        (C.Hom p.1 r.1).deg (h₂c + h₁c) (q₂c + q₁c) :=
      C.compL_mem p.1 q.1 r.1 hf₂ hf₁ rfl rfl
    have hL : compL_map ((f₃ ⊗ₜ g₃) ⊗ₜ (f₂ ⊗ₜ g₂)) (f₁ ⊗ₜ g₁) =
        ((Int.negOnePow (h₃d * h₂c + (h₃d + h₂d) * h₁c) : ℤ) •
          ((C.comp p.1 q.1 s.1).f ((C.comp q.1 r.1 s.1).f (f₃ ⊗ₜ f₂) ⊗ₜ f₁) ⊗ₜ
            (D.comp p.2 q.2 s.2).f ((D.comp q.2 r.2 s.2).f (g₃ ⊗ₜ g₂) ⊗ₜ g₁) :
            ((C.Hom p.1 s.1).tensor (D.Hom p.2 s.2)).V)) := by
      change (tensorCompHom C D p q s).f
        (TensorProduct.map (tensorCompHom C D q r s).f LinearMap.id
          (((f₃ ⊗ₜ g₃) ⊗ₜ (f₂ ⊗ₜ g₂)) ⊗ₜ (f₁ ⊗ₜ g₁))) = _
      refine (congrArg (tensorCompHom C D p q s).f
        (congrArg (· ⊗ₜ[k] (f₁ ⊗ₜ[k] g₁)) (tensorCompHom_tmul C D q r s f₃ g₂ hg₃ hf₂))).trans ?_
      refine (congrArg (tensorCompHom C D p q s).f (zsmul_tmul _ _ _)).trans ?_
      refine (map_zsmul (tensorCompHom C D p q s).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₃d * h₂c) : ℤ) • ·)
        (tensorCompHom_tmul C D p q s _ g₁ hg₃₂ hf₁)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hR : compR_map ((f₃ ⊗ₜ g₃) ⊗ₜ (f₂ ⊗ₜ g₂)) (f₁ ⊗ₜ g₁) =
        ((Int.negOnePow (h₂d * h₁c + h₃d * (h₂c + h₁c)) : ℤ) •
          ((C.comp p.1 r.1 s.1).f (f₃ ⊗ₜ (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁)) ⊗ₜ
            (D.comp p.2 r.2 s.2).f (g₃ ⊗ₜ (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁)) :
            ((C.Hom p.1 s.1).tensor (D.Hom p.2 s.2)).V)) := by
      change (tensorCompHom C D p r s).f
        ((f₃ ⊗ₜ g₃) ⊗ₜ (tensorCompHom C D p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁))) = _
      refine (congrArg (tensorCompHom C D p r s).f
        (congrArg ((f₃ ⊗ₜ[k] g₃) ⊗ₜ[k] ·) (tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁))).trans ?_
      refine (congrArg (tensorCompHom C D p r s).f (tmul_zsmul _ _ _)).trans ?_
      refine (map_zsmul (tensorCompHom C D p r s).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₂d * h₁c) : ℤ) • ·)
        (tensorCompHom_tmul C D p r s f₃ _ hg₃ hf₂₁)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : h₃d * h₂c + (h₃d + h₂d) * h₁c = h₂d * h₁c + h₃d * (h₂c + h₁c) := by ring
    exact hL.trans ((congrArg₂ (· • ·) (by rw [hexp])
      (congrArg₂ (· ⊗ₜ ·) (C.assoc _ _ _ _ f₁ f₂ f₃) (D.assoc _ _ _ _ g₁ g₂ g₃))).trans hR.symm)

/-- Formula for composition in `C.tensor D` on homogeneous inner factors. -/
theorem tensor_comp_tmul (C D : DGCat k) (p q r : C.Obj × D.Obj)
    (f₂ : (C.Hom q.1 r.1).V) {g₂ : (D.Hom q.2 r.2).V}
    {f₁ : (C.Hom p.1 q.1).V} (g₁ : (D.Hom p.2 q.2).V)
    {h₂ q₂ h₁ q₁ : ℤ} (hg₂ : g₂ ∈ (D.Hom q.2 r.2).deg h₂ q₂)
    (hf₁ : f₁ ∈ (C.Hom p.1 q.1).deg h₁ q₁) :
    ((C.tensor D).comp p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
      (Int.negOnePow (h₂ * h₁) : ℤ) •
        ((C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ⊗ₜ (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) :
          ((C.Hom p.1 r.1).tensor (D.Hom p.2 r.2)).V) :=
  tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁

/-- The Koszul symmetry functor `C ⊗ D → D ⊗ C`. -/
def braid (C D : DGCat k) : DGFunctor (C.tensor D) (D.tensor C) where
  obj p := (p.2, p.1)
  map p q := GComplex.koszulHom (C.Hom p.1 q.1) (D.Hom p.2 q.2)
  map_id p := by
    change GComplex.koszul _ _ (C.id p.1 ⊗ₜ D.id p.2) = D.id p.2 ⊗ₜ C.id p.1
    rw [GComplex.koszul_tmul _ _ (C.id_deg p.1) (D.id_deg p.2), zero_mul,
      Int.negOnePow_zero, Units.val_one, one_smul]
  map_comp p q r := by
    intro fg₁ fg₂
    let lhsMap : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((D.Hom p.2 r.2).tensor (C.Hom p.1 r.1)).V :=
      GComplex.koszul (C.Hom p.1 r.1) (D.Hom p.2 r.2) ∘ₗ (tensorCompHom C D p q r).f
    let rhsMap : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((D.Hom p.2 r.2).tensor (C.Hom p.1 r.1)).V :=
      (tensorCompHom D C (p.2, p.1) (q.2, q.1) (r.2, r.1)).f ∘ₗ
        TensorProduct.map (GComplex.koszul (C.Hom q.1 r.1) (D.Hom q.2 r.2))
          (GComplex.koszul (C.Hom p.1 q.1) (D.Hom p.2 q.2))
    suffices heq : lhsMap = rhsMap from LinearMap.congr_fun heq (fg₂ ⊗ₜ fg₁)
    refine GComplex.tensor_hom_ext₂ (C.Hom q.1 r.1) (D.Hom q.2 r.2)
      (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun h₂c q₂c h₂d q₂d h₁c q₁c h₁d q₁d f₂ g₂ f₁ g₁ hf₂ hg₂ hf₁ hg₁ => ?_
    have hf₂₁ : (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ∈
        (C.Hom p.1 r.1).deg (h₂c + h₁c) (q₂c + q₁c) :=
      C.compL_mem p.1 q.1 r.1 hf₂ hf₁ rfl rfl
    have hg₂₁ : (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) ∈
        (D.Hom p.2 r.2).deg (h₂d + h₁d) (q₂d + q₁d) :=
      D.compL_mem p.2 q.2 r.2 hg₂ hg₁ rfl rfl
    have hL : lhsMap ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
        (Int.negOnePow (h₂d * h₁c + (h₂c + h₁c) * (h₂d + h₁d)) : ℤ) •
          ((D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) ⊗ₜ (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) :
            ((D.Hom p.2 r.2).tensor (C.Hom p.1 r.1)).V) := by
      change GComplex.koszul _ _ ((tensorCompHom C D p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁))) = _
      refine (congrArg (GComplex.koszul _ _)
        (tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁)).trans ?_
      refine (map_zsmul (GComplex.koszul _ _) _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₂d * h₁c) : ℤ) • ·)
        (GComplex.koszul_tmul _ _ hf₂₁ hg₂₁)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hR : rhsMap ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
        (Int.negOnePow (h₂c * h₂d + h₁c * h₁d + h₂c * h₁d) : ℤ) •
          ((D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) ⊗ₜ (C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) :
            ((D.Hom p.2 r.2).tensor (C.Hom p.1 r.1)).V) := by
      change (tensorCompHom D C (p.2, p.1) (q.2, q.1) (r.2, r.1)).f
        (GComplex.koszul _ _ (f₂ ⊗ₜ g₂) ⊗ₜ GComplex.koszul _ _ (f₁ ⊗ₜ g₁)) = _
      refine (congrArg (tensorCompHom D C (p.2, p.1) (q.2, q.1) (r.2, r.1)).f
        (congrArg₂ (· ⊗ₜ[k] ·) (GComplex.koszul_tmul _ _ hf₂ hg₂)
          (GComplex.koszul_tmul _ _ hf₁ hg₁))).trans ?_
      refine (congrArg (tensorCompHom D C (p.2, p.1) (q.2, q.1) (r.2, r.1)).f
        ((zsmul_tmul _ _ _).trans (congrArg _ (tmul_zsmul _ _ _)))).trans ?_
      refine (map_zsmul _ _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₂c * h₂d) : ℤ) • ·)
        ((map_zsmul _ _ _).trans
          (congrArg ((Int.negOnePow (h₁c * h₁d) : ℤ) • ·)
            (tensorCompHom_tmul D C (p.2, p.1) (q.2, q.1) (r.2, r.1) g₂ f₁ hf₂ hg₁)))).trans ?_
      rw [smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        ← Units.val_mul, ← Int.negOnePow_add]
    exact hL.trans ((congrArg (· • _)
      (negOnePow_congr_even
        (h₂d * h₁c + (h₂c + h₁c) * (h₂d + h₁d))
        (h₂c * h₂d + h₁c * h₁d + h₂c * h₁d)
        (h₂d * h₁c) (by ring))).trans hR.symm)

/-- The identity dg functor on `C`. -/
def DGFunctor.id (C : DGCat k) : DGFunctor C C where
  obj a := a
  map a b := GComplex.Hom.id (C.Hom a b)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- Tensor product of two dg functors. -/
def DGFunctor.tensor {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D') :
    DGFunctor (C.tensor D) (C'.tensor D') where
  obj p := (F.obj p.1, G.obj p.2)
  map p q := (F.map p.1 q.1).tensorMap (G.map p.2 q.2)
  map_id p := by
    change (F.map p.1 p.1).f (C.id p.1) ⊗ₜ (G.map p.2 p.2).f (D.id p.2) =
      C'.id (F.obj p.1) ⊗ₜ D'.id (G.obj p.2)
    rw [F.map_id, G.map_id]
  map_comp p q r := by
    intro fg₁ fg₂
    let lhsMap : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((C'.Hom (F.obj p.1) (F.obj r.1)).tensor (D'.Hom (G.obj p.2) (G.obj r.2))).V :=
      ((F.map p.1 r.1).tensorMap (G.map p.2 r.2)).f ∘ₗ (tensorCompHom C D p q r).f
    let rhsMap : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((C'.Hom (F.obj p.1) (F.obj r.1)).tensor (D'.Hom (G.obj p.2) (G.obj r.2))).V :=
      (tensorCompHom C' D' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)
        (F.obj r.1, G.obj r.2)).f ∘ₗ
        TensorProduct.map ((F.map q.1 r.1).tensorMap (G.map q.2 r.2)).f
          ((F.map p.1 q.1).tensorMap (G.map p.2 q.2)).f
    suffices heq : lhsMap = rhsMap from LinearMap.congr_fun heq (fg₂ ⊗ₜ fg₁)
    refine GComplex.tensor_hom_ext₂ (C.Hom q.1 r.1) (D.Hom q.2 r.2)
      (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun h₂c q₂c h₂d q₂d h₁c q₁c h₁d q₁d f₂ g₂ f₁ g₁ _ hg₂ hf₁ _ => ?_
    have hL : lhsMap ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
        (Int.negOnePow (h₂d * h₁c) : ℤ) •
          ((F.map p.1 r.1).f ((C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁)) ⊗ₜ
            (G.map p.2 r.2).f ((D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁)) :
            ((C'.Hom (F.obj p.1) (F.obj r.1)).tensor (D'.Hom (G.obj p.2) (G.obj r.2))).V) :=
      (congrArg ((F.map p.1 r.1).tensorMap (G.map p.2 r.2)).f
        (tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁)).trans
        (map_zsmul ((F.map p.1 r.1).tensorMap (G.map p.2 r.2)).f _ _)
    have hR : rhsMap ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) =
        (Int.negOnePow (h₂d * h₁c) : ℤ) •
          ((C'.comp (F.obj p.1) (F.obj q.1) (F.obj r.1)).f
            ((F.map q.1 r.1).f f₂ ⊗ₜ (F.map p.1 q.1).f f₁) ⊗ₜ
          (D'.comp (G.obj p.2) (G.obj q.2) (G.obj r.2)).f
            ((G.map q.2 r.2).f g₂ ⊗ₜ (G.map p.2 q.2).f g₁) :
            ((C'.Hom (F.obj p.1) (F.obj r.1)).tensor (D'.Hom (G.obj p.2) (G.obj r.2))).V) :=
      tensorCompHom_tmul C' D' (F.obj p.1, G.obj p.2) (F.obj q.1, G.obj q.2)
        (F.obj r.1, G.obj r.2) ((F.map q.1 r.1).f f₂) ((G.map p.2 q.2).f g₁)
        ((G.map q.2 r.2).deg_le _ _ hg₂) ((F.map p.1 q.1).deg_le _ _ hf₁)
    exact hL.trans ((congrArg ((Int.negOnePow (h₂d * h₁c) : ℤ) • ·)
      (congrArg₂ (· ⊗ₜ ·) (F.map_comp _ _ _ f₁ f₂) (G.map_comp _ _ _ g₁ g₂))).trans hR.symm)

/-- Action chain map for `LeftModule.boxtimes`. -/
def boxtimesActHom {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (p q : C.Obj × D.Obj) :
    GComplex.Hom (((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2)).tensor
      ((L₁.obj p.1).tensor (L₂.obj p.2)))
      ((L₁.obj q.1).tensor (L₂.obj q.2)) :=
  ((L₁.act p.1 q.1).tensorMap (L₂.act p.2 q.2)).comp
    (GComplex.middleFour (C.Hom p.1 q.1) (D.Hom p.2 q.2) (L₁.obj p.1) (L₂.obj p.2))

theorem boxtimesActHom_tmul {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule)
    (p q : C.Obj × D.Obj) (f : (C.Hom p.1 q.1).V) {g : (D.Hom p.2 q.2).V}
    {x : (L₁.obj p.1).V} (y : (L₂.obj p.2).V)
    {hg_h hg_q hx_h hx_q : ℤ} (hg : g ∈ (D.Hom p.2 q.2).deg hg_h hg_q)
    (hx : x ∈ (L₁.obj p.1).deg hx_h hx_q) :
    (boxtimesActHom L₁ L₂ p q).f ((f ⊗ₜ g) ⊗ₜ (x ⊗ₜ y)) =
      (Int.negOnePow (hg_h * hx_h) : ℤ) •
        ((L₁.act p.1 q.1).f (f ⊗ₜ x) ⊗ₜ (L₂.act p.2 q.2).f (g ⊗ₜ y) :
          ((L₁.obj q.1).tensor (L₂.obj q.2)).V) :=
  (congrArg ((L₁.act p.1 q.1).tensorMap (L₂.act p.2 q.2)).f
    (GComplex.middleFour_tmul _ _ _ _ f y hg hx)).trans
    (map_zsmul ((L₁.act p.1 q.1).tensorMap (L₂.act p.2 q.2)).f _ _)

/-- External tensor product of left dg modules over `C.tensor D`. -/
def LeftModule.boxtimes {C D : DGCat k} (L₁ : C.LeftModule) (L₂ : D.LeftModule) :
    (C.tensor D).LeftModule where
  obj p := (L₁.obj p.1).tensor (L₂.obj p.2)
  act := boxtimesActHom L₁ L₂
  id_act p := by
    suffices hmap : (boxtimesActHom L₁ L₂ p p).f ∘ₗ
        TensorProduct.mk k ((C.Hom p.1 p.1).tensor (D.Hom p.2 p.2)).V
          ((L₁.obj p.1).tensor (L₂.obj p.2)).V (C.id p.1 ⊗ₜ D.id p.2) = LinearMap.id from
      fun xy => LinearMap.congr_fun hmap xy
    refine GComplex.tensor_hom_ext (L₁.obj p.1) (L₂.obj p.2) fun h₁ q₁ h₂ q₂ x y hx _ => ?_
    refine (boxtimesActHom_tmul L₁ L₂ p p (C.id p.1) y (D.id_deg p.2) hx).trans ?_
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, L₁.id_act, L₂.id_act]
    rfl
  act_act p q r := by
    intro fg₁ fg₂ xy
    let actL_map : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((L₁.obj p.1).tensor (L₂.obj p.2)).V →ₗ[k]
        ((L₁.obj r.1).tensor (L₂.obj r.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesActHom L₁ L₂ q r).f ∘ₗ
          TensorProduct.map LinearMap.id (boxtimesActHom L₁ L₂ p q).f ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
    let actR_map : (((C.Hom q.1 r.1).tensor (D.Hom q.2 r.2)).tensor
        ((C.Hom p.1 q.1).tensor (D.Hom p.2 q.2))).V →ₗ[k]
        ((L₁.obj p.1).tensor (L₂.obj p.2)).V →ₗ[k]
        ((L₁.obj r.1).tensor (L₂.obj r.2)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((boxtimesActHom L₁ L₂ p r).f ∘ₗ
          TensorProduct.map (tensorCompHom C D p q r).f LinearMap.id)
    suffices heq : actL_map = actR_map from
      LinearMap.congr_fun (LinearMap.congr_fun heq (fg₂ ⊗ₜ fg₁)) xy
    refine GComplex.tensor_hom_ext₂ (C.Hom q.1 r.1) (D.Hom q.2 r.2)
      (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      fun h₂c q₂c h₂d q₂d h₁c q₁c h₁d q₁d f₂ g₂ f₁ g₁ _ hg₂ hf₁ hg₁ => ?_
    refine GComplex.tensor_hom_ext (L₁.obj p.1) (L₂.obj p.2)
      fun hx qx hy qy x y hx_mem _ => ?_
    have hfx : (L₁.act p.1 q.1).f (f₁ ⊗ₜ x) ∈
        (L₁.obj q.1).deg (h₁c + hx) (q₁c + qx) :=
      L₁.actL_mem p.1 q.1 hf₁ hx_mem rfl rfl
    have hg₂₁ : (D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) ∈
        (D.Hom p.2 r.2).deg (h₂d + h₁d) (q₂d + q₁d) :=
      D.compL_mem p.2 q.2 r.2 hg₂ hg₁ rfl rfl
    have hL : actL_map ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) (x ⊗ₜ y) =
        (Int.negOnePow (h₁d * hx + h₂d * (h₁c + hx)) : ℤ) •
          ((L₁.act q.1 r.1).f (f₂ ⊗ₜ (L₁.act p.1 q.1).f (f₁ ⊗ₜ x)) ⊗ₜ
            (L₂.act q.2 r.2).f (g₂ ⊗ₜ (L₂.act p.2 q.2).f (g₁ ⊗ₜ y)) :
            ((L₁.obj r.1).tensor (L₂.obj r.2)).V) := by
      change (boxtimesActHom L₁ L₂ q r).f
        ((f₂ ⊗ₜ g₂) ⊗ₜ (boxtimesActHom L₁ L₂ p q).f ((f₁ ⊗ₜ g₁) ⊗ₜ (x ⊗ₜ y))) = _
      refine (congrArg (boxtimesActHom L₁ L₂ q r).f
        (congrArg ((f₂ ⊗ₜ[k] g₂) ⊗ₜ[k] ·) (boxtimesActHom_tmul L₁ L₂ p q f₁ y hg₁ hx_mem))).trans ?_
      refine (congrArg (boxtimesActHom L₁ L₂ q r).f (tmul_zsmul _ _ _)).trans ?_
      refine (map_zsmul (boxtimesActHom L₁ L₂ q r).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₁d * hx) : ℤ) • ·)
        (boxtimesActHom_tmul L₁ L₂ q r f₂ _ hg₂ hfx)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hR : actR_map ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) (x ⊗ₜ y) =
        (Int.negOnePow (h₂d * h₁c + (h₂d + h₁d) * hx) : ℤ) •
          ((L₁.act p.1 r.1).f ((C.comp p.1 q.1 r.1).f (f₂ ⊗ₜ f₁) ⊗ₜ x) ⊗ₜ
            (L₂.act p.2 r.2).f ((D.comp p.2 q.2 r.2).f (g₂ ⊗ₜ g₁) ⊗ₜ y) :
            ((L₁.obj r.1).tensor (L₂.obj r.2)).V) := by
      change (boxtimesActHom L₁ L₂ p r).f
        ((tensorCompHom C D p q r).f ((f₂ ⊗ₜ g₂) ⊗ₜ (f₁ ⊗ₜ g₁)) ⊗ₜ (x ⊗ₜ y)) = _
      refine (congrArg (boxtimesActHom L₁ L₂ p r).f
        (congrArg (· ⊗ₜ[k] (x ⊗ₜ[k] y)) (tensorCompHom_tmul C D p q r f₂ g₁ hg₂ hf₁))).trans ?_
      refine (congrArg (boxtimesActHom L₁ L₂ p r).f (zsmul_tmul _ _ _)).trans ?_
      refine (map_zsmul (boxtimesActHom L₁ L₂ p r).f _ _).trans ?_
      refine (congrArg ((Int.negOnePow (h₂d * h₁c) : ℤ) • ·)
        (boxtimesActHom_tmul L₁ L₂ p r _ y hg₂₁ hx_mem)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : h₁d * hx + h₂d * (h₁c + hx) = h₂d * h₁c + (h₂d + h₁d) * hx := by ring
    exact hL.trans ((congrArg₂ (· • ·) (by rw [hexp])
      (congrArg₂ (· ⊗ₜ ·) (L₁.act_act _ _ _ f₁ f₂ x) (L₂.act_act _ _ _ g₁ g₂ y))).trans hR.symm)

end ExoticS4.DGCat

namespace ExoticS4.Strict

open TensorProduct DGCat

variable {k : Type} [CommRing k]

/-- A strict dg bicategory `A` of seam bands (blueprint-F 5.3 K.9; F l.234-266).
Composition `hcomp p q r : Cat p q ⊗ Cat q r → Cat p r` is written in traversal order,
so `(a : p → q, b : q → r) ↦ a b : p → r`. -/
structure DGBicat (k : Type) [CommRing k] where
  /-- Seam configurations (0-cells). -/
  Conf : Type
  /-- Band dg categories `A(p, q)` between configurations. -/
  Cat : Conf → Conf → DGCat k
  /-- Identity band `1_p ∈ A(p, p)`. -/
  idObj : ∀ p, (Cat p p).Obj
  /-- Horizontal stacking `A(p, q) ⊗ A(q, r) → A(p, r)` as a strict dg bifunctor. -/
  hcomp : ∀ p q r, DGFunctor ((Cat p q).tensor (Cat q r)) (Cat p r)
  id_mul : ∀ {p q} (a : (Cat p q).Obj), (hcomp p p q).obj (idObj p, a) = a
  mul_id : ∀ {p q} (a : (Cat p q).Obj), (hcomp p q q).obj (a, idObj q) = a
  mul_assoc : ∀ {p q r s} (a : (Cat p q).Obj) (b : (Cat q r).Obj) (c : (Cat r s).Obj),
    (hcomp p r s).obj ((hcomp p q r).obj (a, b), c) =
      (hcomp p q s).obj (a, (hcomp q r s).obj (b, c))
  id_hcomp : ∀ {p q} (a a' : (Cat p q).Obj) (f : ((Cat p q).Hom a a').V),
    ((Cat p q).castHom (id_mul a) (id_mul a')).f
      (((hcomp p p q).map (idObj p, a) (idObj p, a')).f ((Cat p p).id (idObj p) ⊗ₜ[k] f)) = f
  hcomp_id : ∀ {p q} (a a' : (Cat p q).Obj) (f : ((Cat p q).Hom a a').V),
    ((Cat p q).castHom (mul_id a) (mul_id a')).f
      (((hcomp p q q).map (a, idObj q) (a', idObj q)).f (f ⊗ₜ[k] (Cat q q).id (idObj q))) = f
  hcomp_assoc : ∀ {p q r s} (a a' : (Cat p q).Obj) (b b' : (Cat q r).Obj)
      (c c' : (Cat r s).Obj) (f : ((Cat p q).Hom a a').V)
      (g : ((Cat q r).Hom b b').V) (u : ((Cat r s).Hom c c').V),
    ((Cat p s).castHom (mul_assoc a b c) (mul_assoc a' b' c')).f
      (((hcomp p r s).map ((hcomp p q r).obj (a, b), c) ((hcomp p q r).obj (a', b'), c')).f
        (((hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g) ⊗ₜ[k] u)) =
      ((hcomp p q s).map (a, (hcomp q r s).obj (b, c)) (a', (hcomp q r s).obj (b', c'))).f
        (f ⊗ₜ[k] ((hcomp q r s).map (b, c) (b', c')).f (g ⊗ₜ[k] u))

namespace DGBicat

/-- Shorthand for band stacking `a ⋆ b`. -/
abbrev mulObj (A : DGBicat k) {p q r : A.Conf} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) :
    (A.Cat p r).Obj :=
  (A.hcomp p q r).obj (a, b)

/-- A strict right module family over `A` (the piece `M₁` in `M = M₁ ∪_S M₂`, F l.255-261).
An object `x ∈ (Cat p).Obj` and a band `a ∈ (A.Cat p q).Obj` give `x · a ∈ (Cat q).Obj`. -/
structure RightFamily (A : DGBicat k) where
  /-- Piece categories indexed by seam configuration. -/
  Cat : A.Conf → DGCat k
  /-- Right band action `M₁(p) ⊗ A(p, q) → M₁(q)`. -/
  act : ∀ p q, DGFunctor ((Cat p).tensor (A.Cat p q)) (Cat q)
  act_id : ∀ {p} (x : (Cat p).Obj), (act p p).obj (x, A.idObj p) = x
  act_assoc : ∀ {p q r} (x : (Cat p).Obj) (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj),
    (act q r).obj ((act p q).obj (x, a), b) = (act p r).obj (x, A.mulObj a b)
  act_id_hom : ∀ {p} (x x' : (Cat p).Obj) (m : ((Cat p).Hom x x').V),
    ((Cat p).castHom (act_id x) (act_id x')).f
      (((act p p).map (x, A.idObj p) (x', A.idObj p)).f
        (m ⊗ₜ[k] (A.Cat p p).id (A.idObj p))) = m
  act_assoc_hom : ∀ {p q r} (x x' : (Cat p).Obj) (a a' : (A.Cat p q).Obj)
      (b b' : (A.Cat q r).Obj) (m : ((Cat p).Hom x x').V)
      (f : ((A.Cat p q).Hom a a').V) (g : ((A.Cat q r).Hom b b').V),
    ((Cat r).castHom (act_assoc x a b) (act_assoc x' a' b')).f
      (((act q r).map ((act p q).obj (x, a), b) ((act p q).obj (x', a'), b')).f
        (((act p q).map (x, a) (x', a')).f (m ⊗ₜ[k] f) ⊗ₜ[k] g)) =
      ((act p r).map (x, A.mulObj a b) (x', A.mulObj a' b')).f
        (m ⊗ₜ[k] ((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g))

/-- A strict left module family over `A` (the piece `M₂` in `M = M₁ ∪_S M₂`, F l.255-261).
A band `a ∈ (A.Cat p q).Obj` and an object `y' ∈ (Cat q).Obj` give `a · y' ∈ (Cat p).Obj`. -/
structure LeftFamily (A : DGBicat k) where
  /-- Piece categories indexed by seam configuration. -/
  Cat : A.Conf → DGCat k
  /-- Left band action `A(p, q) ⊗ M₂(q) → M₂(p)`. -/
  act : ∀ p q, DGFunctor ((A.Cat p q).tensor (Cat q)) (Cat p)
  id_act : ∀ {p} (y : (Cat p).Obj), (act p p).obj (A.idObj p, y) = y
  act_assoc : ∀ {p q r} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) (y : (Cat r).Obj),
    (act p q).obj (a, (act q r).obj (b, y)) = (act p r).obj (A.mulObj a b, y)
  id_act_hom : ∀ {p} (y y' : (Cat p).Obj) (l : ((Cat p).Hom y y').V),
    ((Cat p).castHom (id_act y) (id_act y')).f
      (((act p p).map (A.idObj p, y) (A.idObj p, y')).f
        ((A.Cat p p).id (A.idObj p) ⊗ₜ[k] l)) = l
  act_assoc_hom : ∀ {p q r} (a a' : (A.Cat p q).Obj) (b b' : (A.Cat q r).Obj)
      (y y' : (Cat r).Obj) (f : ((A.Cat p q).Hom a a').V)
      (g : ((A.Cat q r).Hom b b').V) (l : ((Cat r).Hom y y').V),
    ((Cat p).castHom (act_assoc a b y) (act_assoc a' b' y')).f
      (((act p q).map (a, (act q r).obj (b, y)) (a', (act q r).obj (b', y'))).f
        (f ⊗ₜ[k] ((act q r).map (b, y) (b', y')).f (g ⊗ₜ[k] l))) =
      ((act p r).map (A.mulObj a b, y) (A.mulObj a' b', y')).f
        (((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g) ⊗ₜ[k] l)

/-- Given `R : RightFamily A` and `x ∈ R.Cat p`, `x' ∈ R.Cat q`, `Hom(x · (-), x')` is a
right dg module over `A.Cat p q` (the contravariant integrand factor of F (1.1)). -/
def RightFamily.homModule {A : DGBicat k} (R : A.RightFamily) {p q : A.Conf}
    (x : (R.Cat p).Obj) (x' : (R.Cat q).Obj) : (A.Cat p q).RightModule where
  obj a := (R.Cat q).Hom ((R.act p q).obj (x, a)) x'
  act a b :=
    ((R.Cat q).comp ((R.act p q).obj (x, a)) ((R.act p q).obj (x, b)) x').comp
      ((GComplex.Hom.id _).tensorMap
        (((R.act p q).map (x, a) (x, b)).comp
          ({ f := TensorProduct.mk k _ _ ((R.Cat p).id x)
             comm := LinearMap.ext fun f => by
               change (R.Cat p).id x ⊗ₜ[k] ((A.Cat p q).Hom a b).d f =
                 (((R.Cat p).Hom x x).tensor ((A.Cat p q).Hom a b)).d ((R.Cat p).id x ⊗ₜ[k] f)
               rw [GComplex.tensor_d_tmul, (R.Cat p).id_closed x, zero_tmul, zero_add,
                 (R.Cat p).sgn_id x]
             deg_le := fun h r f hf => GComplex.tmul_mem_tensorDeg _ _
               ((R.Cat p).id_deg x) hf (zero_add h) (zero_add r) })))
  act_id a m :=
    (congrArg (fun u => ((R.Cat q).comp _ _ x').f (m ⊗ₜ[k] u))
      ((R.act p q).map_id (x, a))).trans ((R.Cat q).comp_id _ _ m)
  act_act a b c f g m := by
    have hid_comp : ((R.Cat p).id x ⊗ₜ[k] ((A.Cat p q).comp a b c).f (g ⊗ₜ[k] f) :
        (((R.Cat p).tensor (A.Cat p q)).Hom (x, a) (x, c)).V) =
        (((R.Cat p).tensor (A.Cat p q)).comp (x, a) (x, b) (x, c)).f
          (((R.Cat p).id x ⊗ₜ[k] g) ⊗ₜ[k] ((R.Cat p).id x ⊗ₜ[k] f)) := by
      have hmap : (((R.Cat p).tensor (A.Cat p q)).comp (x, a) (x, b) (x, c)).f ∘ₗ
          TensorProduct.map (TensorProduct.mk k _ _ ((R.Cat p).id x))
            (TensorProduct.mk k _ _ ((R.Cat p).id x)) =
          TensorProduct.mk k _ _ ((R.Cat p).id x) ∘ₗ ((A.Cat p q).comp a b c).f := by
        refine GComplex.tensor_hom_ext ((A.Cat p q).Hom b c) ((A.Cat p q).Hom a b)
          fun h₁ q₁ h₂ q₂ u₂ u₁ hu₂ _ => ?_
        change (tensorCompHom (R.Cat p) (A.Cat p q) (x, a) (x, b) (x, c)).f
          (((R.Cat p).id x ⊗ₜ[k] u₂) ⊗ₜ[k] ((R.Cat p).id x ⊗ₜ[k] u₁)) =
          (R.Cat p).id x ⊗ₜ[k] ((A.Cat p q).comp a b c).f (u₂ ⊗ₜ[k] u₁)
        refine (tensorCompHom_tmul (R.Cat p) (A.Cat p q) (x, a) (x, b) (x, c)
          ((R.Cat p).id x) u₁ hu₂ ((R.Cat p).id_deg x)).trans ?_
        simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul, (R.Cat p).id_comp]
      exact (LinearMap.congr_fun hmap (g ⊗ₜ[k] f)).symm
    refine ((R.Cat q).assoc _ _ _ x'
      (((R.act p q).map (x, a) (x, b)).f ((R.Cat p).id x ⊗ₜ[k] f))
      (((R.act p q).map (x, b) (x, c)).f ((R.Cat p).id x ⊗ₜ[k] g)) m).trans ?_
    refine congrArg (fun u => ((R.Cat q).comp _ _ x').f (m ⊗ₜ[k] u)) ?_
    exact ((R.act p q).map_comp (x, a) (x, b) (x, c)
      ((R.Cat p).id x ⊗ₜ[k] f) ((R.Cat p).id x ⊗ₜ[k] g)).symm.trans
      (congrArg ((R.act p q).map (x, a) (x, c)).f hid_comp.symm)

/-- Given `L : LeftFamily A` and `y ∈ L.Cat p`, `y' ∈ L.Cat q`, `Hom(y, (-) · y')` is a
left dg module over `A.Cat p q` (the covariant integrand factor of F (1.1)). -/
def LeftFamily.homModule {A : DGBicat k} (L : A.LeftFamily) {p q : A.Conf}
    (y : (L.Cat p).Obj) (y' : (L.Cat q).Obj) : (A.Cat p q).LeftModule where
  obj a := (L.Cat p).Hom y ((L.act p q).obj (a, y'))
  act a b :=
    ((L.Cat p).comp y ((L.act p q).obj (a, y')) ((L.act p q).obj (b, y'))).comp
      ((((L.act p q).map (a, y') (b, y')).comp
        ({ f := (TensorProduct.mk k _ _).flip ((L.Cat q).id y')
           comm := LinearMap.ext fun f => by
             change ((A.Cat p q).Hom a b).d f ⊗ₜ[k] (L.Cat q).id y' =
               (((A.Cat p q).Hom a b).tensor ((L.Cat q).Hom y' y')).d (f ⊗ₜ[k] (L.Cat q).id y')
             rw [GComplex.tensor_d_tmul, (L.Cat q).id_closed y', tmul_zero, add_zero]
           deg_le := fun h r f hf => GComplex.tmul_mem_tensorDeg _ _
             hf ((L.Cat q).id_deg y') (add_zero h) (add_zero r) })).tensorMap
        (GComplex.Hom.id _))
  id_act a l :=
    (congrArg (fun u => ((L.Cat p).comp y _ _).f (u ⊗ₜ[k] l))
      ((L.act p q).map_id (a, y'))).trans ((L.Cat p).id_comp y _ l)
  act_act a b c f g l := by
    have hcomp_id : (((A.Cat p q).comp a b c).f (g ⊗ₜ[k] f) ⊗ₜ[k] (L.Cat q).id y' :
        (((A.Cat p q).tensor (L.Cat q)).Hom (a, y') (c, y')).V) =
        (((A.Cat p q).tensor (L.Cat q)).comp (a, y') (b, y') (c, y')).f
          ((g ⊗ₜ[k] (L.Cat q).id y') ⊗ₜ[k] (f ⊗ₜ[k] (L.Cat q).id y')) := by
      have hmap : (((A.Cat p q).tensor (L.Cat q)).comp (a, y') (b, y') (c, y')).f ∘ₗ
          TensorProduct.map ((TensorProduct.mk k _ _).flip ((L.Cat q).id y'))
            ((TensorProduct.mk k _ _).flip ((L.Cat q).id y')) =
          (TensorProduct.mk k _ _).flip ((L.Cat q).id y') ∘ₗ ((A.Cat p q).comp a b c).f := by
        refine GComplex.tensor_hom_ext ((A.Cat p q).Hom b c) ((A.Cat p q).Hom a b)
          fun h₁ q₁ h₂ q₂ u₂ u₁ _ hu₁ => ?_
        change (tensorCompHom (A.Cat p q) (L.Cat q) (a, y') (b, y') (c, y')).f
          ((u₂ ⊗ₜ[k] (L.Cat q).id y') ⊗ₜ[k] (u₁ ⊗ₜ[k] (L.Cat q).id y')) =
          ((A.Cat p q).comp a b c).f (u₂ ⊗ₜ[k] u₁) ⊗ₜ[k] (L.Cat q).id y'
        refine (tensorCompHom_tmul (A.Cat p q) (L.Cat q) (a, y') (b, y') (c, y')
          u₂ ((L.Cat q).id y') ((L.Cat q).id_deg y') hu₁).trans ?_
        simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, (L.Cat q).id_comp]
      exact (LinearMap.congr_fun hmap (g ⊗ₜ[k] f)).symm
    refine ((L.Cat p).assoc y _ _ _ l
      (((L.act p q).map (a, y') (b, y')).f (f ⊗ₜ[k] (L.Cat q).id y'))
      (((L.act p q).map (b, y') (c, y')).f (g ⊗ₜ[k] (L.Cat q).id y'))).symm.trans ?_
    refine congrArg (fun u => ((L.Cat p).comp y _ _).f (u ⊗ₜ[k] l)) ?_
    exact ((L.act p q).map_comp (a, y') (b, y') (c, y')
      (f ⊗ₜ[k] (L.Cat q).id y') (g ⊗ₜ[k] (L.Cat q).id y')).symm.trans
      (congrArg ((L.act p q).map (a, y') (c, y')).f hcomp_id.symm)

/-- A strict bimodule family over `A` for self-gluing (F l.262-266).
Cut pieces have two seam copies `(p₁, p₂) : A.Conf × A.Conf` with strictly commuting
left and right `A`-actions; self-glued objects live on the diagonal `(p, p)`. -/
structure BimoduleFamily (A : DGBicat k) where
  /-- Cut-piece categories indexed by the two seam configurations `(p₁, p₂)`. -/
  Cat : A.Conf → A.Conf → DGCat k
  /-- Left band action `A(p', p) ⊗ M(p, q) → M(p', q)`. -/
  actL : ∀ p' p q, DGFunctor ((A.Cat p' p).tensor (Cat p q)) (Cat p' q)
  /-- Right band action `M(p, q) ⊗ A(q, q') → M(p, q')`. -/
  actR : ∀ p q q', DGFunctor ((Cat p q).tensor (A.Cat q q')) (Cat p q')
  id_actL : ∀ {p q} (x : (Cat p q).Obj), (actL p p q).obj (A.idObj p, x) = x
  actR_id : ∀ {p q} (x : (Cat p q).Obj), (actR p q q).obj (x, A.idObj q) = x
  actL_assoc : ∀ {p₀ p₁ p₂ q} (a : (A.Cat p₀ p₁).Obj) (b : (A.Cat p₁ p₂).Obj)
      (x : (Cat p₂ q).Obj),
    (actL p₀ p₁ q).obj (a, (actL p₁ p₂ q).obj (b, x)) = (actL p₀ p₂ q).obj (A.mulObj a b, x)
  actR_assoc : ∀ {p q₀ q₁ q₂} (x : (Cat p q₀).Obj) (a : (A.Cat q₀ q₁).Obj)
      (b : (A.Cat q₁ q₂).Obj),
    (actR p q₁ q₂).obj ((actR p q₀ q₁).obj (x, a), b) = (actR p q₀ q₂).obj (x, A.mulObj a b)
  actL_actR : ∀ {p' p q q'} (a : (A.Cat p' p).Obj) (x : (Cat p q).Obj)
      (b : (A.Cat q q').Obj),
    (actR p' q q').obj ((actL p' p q).obj (a, x), b) =
      (actL p' p q').obj (a, (actR p q q').obj (x, b))
  id_actL_hom : ∀ {p q} (x x' : (Cat p q).Obj) (u : ((Cat p q).Hom x x').V),
    ((Cat p q).castHom (id_actL x) (id_actL x')).f
      (((actL p p q).map (A.idObj p, x) (A.idObj p, x')).f
        ((A.Cat p p).id (A.idObj p) ⊗ₜ[k] u)) = u
  actR_id_hom : ∀ {p q} (x x' : (Cat p q).Obj) (u : ((Cat p q).Hom x x').V),
    ((Cat p q).castHom (actR_id x) (actR_id x')).f
      (((actR p q q).map (x, A.idObj q) (x', A.idObj q)).f
        (u ⊗ₜ[k] (A.Cat q q).id (A.idObj q))) = u
  actL_assoc_hom : ∀ {p₀ p₁ p₂ q} (a a' : (A.Cat p₀ p₁).Obj) (b b' : (A.Cat p₁ p₂).Obj)
      (x x' : (Cat p₂ q).Obj) (f : ((A.Cat p₀ p₁).Hom a a').V)
      (g : ((A.Cat p₁ p₂).Hom b b').V) (u : ((Cat p₂ q).Hom x x').V),
    ((Cat p₀ q).castHom (actL_assoc a b x) (actL_assoc a' b' x')).f
      (((actL p₀ p₁ q).map (a, (actL p₁ p₂ q).obj (b, x)) (a', (actL p₁ p₂ q).obj (b', x'))).f
        (f ⊗ₜ[k] ((actL p₁ p₂ q).map (b, x) (b', x')).f (g ⊗ₜ[k] u))) =
      ((actL p₀ p₂ q).map (A.mulObj a b, x) (A.mulObj a' b', x')).f
        (((A.hcomp p₀ p₁ p₂).map (a, b) (a', b')).f (f ⊗ₜ[k] g) ⊗ₜ[k] u)
  actR_assoc_hom : ∀ {p q₀ q₁ q₂} (x x' : (Cat p q₀).Obj) (a a' : (A.Cat q₀ q₁).Obj)
      (b b' : (A.Cat q₁ q₂).Obj) (u : ((Cat p q₀).Hom x x').V)
      (f : ((A.Cat q₀ q₁).Hom a a').V) (g : ((A.Cat q₁ q₂).Hom b b').V),
    ((Cat p q₂).castHom (actR_assoc x a b) (actR_assoc x' a' b')).f
      (((actR p q₁ q₂).map ((actR p q₀ q₁).obj (x, a), b) ((actR p q₀ q₁).obj (x', a'), b')).f
        (((actR p q₀ q₁).map (x, a) (x', a')).f (u ⊗ₜ[k] f) ⊗ₜ[k] g)) =
      ((actR p q₀ q₂).map (x, A.mulObj a b) (x', A.mulObj a' b')).f
        (u ⊗ₜ[k] ((A.hcomp q₀ q₁ q₂).map (a, b) (a', b')).f (f ⊗ₜ[k] g))
  actL_actR_hom : ∀ {p' p q q'} (a a' : (A.Cat p' p).Obj) (x x' : (Cat p q).Obj)
      (b b' : (A.Cat q q').Obj) (f : ((A.Cat p' p).Hom a a').V)
      (u : ((Cat p q).Hom x x').V) (g : ((A.Cat q q').Hom b b').V),
    ((Cat p' q').castHom (actL_actR a x b) (actL_actR a' x' b')).f
      (((actR p' q q').map ((actL p' p q).obj (a, x), b) ((actL p' p q).obj (a', x'), b')).f
        (((actL p' p q).map (a, x) (a', x')).f (f ⊗ₜ[k] u) ⊗ₜ[k] g)) =
      ((actL p' p q').map (a, (actR p q q').obj (x, b)) (a', (actR p q q').obj (x', b'))).f
        (f ⊗ₜ[k] ((actR p q q').map (x, b) (x', b')).f (u ⊗ₜ[k] g))

/-- The tautological collar `BimoduleFamily` of `A` itself (solid torus / `S¹ × Σ` trace). -/
def tautologicalBimodule (A : DGBicat k) : A.BimoduleFamily where
  Cat := A.Cat
  actL := A.hcomp
  actR := A.hcomp
  id_actL := A.id_mul
  actR_id := A.mul_id
  actL_assoc a b x := (A.mul_assoc a b x).symm
  actR_assoc x a b := A.mul_assoc x a b
  actL_actR a x b := A.mul_assoc a x b
  id_actL_hom := A.id_hcomp
  actR_id_hom := A.hcomp_id
  actL_assoc_hom {p₀ _ _ q} a a' b b' x x' f g u := by
    have h := A.hcomp_assoc a a' b b' x x' f g u
    have hcast := congrArg ((A.Cat p₀ q).castHom (A.mul_assoc a b x).symm
      (A.mul_assoc a' b' x').symm).f h
    have hcomp : ∀ v, ((A.Cat p₀ q).castHom (A.mul_assoc a b x).symm
        (A.mul_assoc a' b' x').symm).f
        (((A.Cat p₀ q).castHom (A.mul_assoc a b x) (A.mul_assoc a' b' x')).f v) = v := by
      intro v
      have hc := (A.Cat p₀ q).castHom_comp (A.mul_assoc a b x) (A.mul_assoc a b x).symm
        (A.mul_assoc a' b' x') (A.mul_assoc a' b' x').symm
      exact LinearMap.congr_fun (congrArg GComplex.Hom.f hc) v
    exact (hcast.symm).trans (hcomp _)
  actR_assoc_hom := A.hcomp_assoc
  actL_actR_hom := A.hcomp_assoc

/-- Slicing `M : BimoduleFamily A` at fixed right configuration gives a `LeftFamily`. -/
def BimoduleFamily.leftSlice {A : DGBicat k} (M : A.BimoduleFamily) (q : A.Conf) :
    A.LeftFamily where
  Cat p := M.Cat p q
  act p' p := M.actL p' p q
  id_act := M.id_actL
  act_assoc := M.actL_assoc
  id_act_hom := M.id_actL_hom
  act_assoc_hom := M.actL_assoc_hom

/-- Slicing `M : BimoduleFamily A` at fixed left configuration gives a `RightFamily`. -/
def BimoduleFamily.rightSlice {A : DGBicat k} (M : A.BimoduleFamily) (p : A.Conf) :
    A.RightFamily where
  Cat q := M.Cat p q
  act q q' := M.actR p q q'
  act_id := M.actR_id
  act_assoc := M.actR_assoc
  act_id_hom := M.actR_id_hom
  act_assoc_hom := M.actR_assoc_hom

/-- The strict coefficient `(a, b) ↦ Hom(m · a, b · n)` for two cut pieces.
The seam categories may differ when the two seam copies are identified by a twist
(F l.263–264; X l.5857–5864). -/
def BimoduleFamily.homBimoduleBetween {A : DGBicat k} (M : A.BimoduleFamily)
    {p₀ p₁ q₀ q₁ : A.Conf} (m : (M.Cat p₀ p₁).Obj) (n : (M.Cat q₀ q₁).Obj) :
    Bimodule (A.Cat p₁ q₁) (A.Cat p₀ q₀) where
  right b := (M.rightSlice p₀).homModule m ((M.actL p₀ q₀ q₁).obj (b, n))
  act a b₁ b₂ := ((M.leftSlice q₁).homModule ((M.actR p₀ p₁ q₁).obj (m, a)) n).act b₁ b₂
  id_act a b x := ((M.leftSlice q₁).homModule ((M.actR p₀ p₁ q₁).obj (m, a)) n).id_act b x
  act_act a b₁ b₂ b₃ g h x :=
    ((M.leftSlice q₁).homModule ((M.actR p₀ p₁ q₁).obj (m, a)) n).act_act b₁ b₂ b₃ g h x
  commute a₁ a₂ b₁ b₂ g x f :=
    ((M.Cat p₀ q₁).assoc _ _ _ _
      (((M.actR p₀ p₁ q₁).map (m, a₁) (m, a₂)).f ((M.Cat p₀ p₁).id m ⊗ₜ[k] f))
      x
      (((M.actL p₀ q₀ q₁).map (b₁, n) (b₂, n)).f (g ⊗ₜ[k] (M.Cat q₀ q₁).id n))).symm

/-- For diagonal cut objects the ordinary trace coefficient is an endobimodule (F l.263–264). -/
abbrev BimoduleFamily.homBimodule {A : DGBicat k} (M : A.BimoduleFamily) {p q : A.Conf}
    (m : (M.Cat p p).Obj) (n : (M.Cat q q).Obj) :
    Bimodule (A.Cat p q) (A.Cat p q) :=
  M.homBimoduleBetween m n

end DGBicat

/-- A strict monoidal dg category: the one-configuration case of `DGBicat k`. -/
structure StrictMonoidalDGCat (k : Type) [CommRing k] where
  /-- Underlying dg category. -/
  cat : DGCat k
  /-- Unit object. -/
  unitObj : cat.Obj
  /-- Tensor product bifunctor `cat ⊗ cat → cat`. -/
  mul : DGFunctor (cat.tensor cat) cat
  unit_mul : ∀ a, mul.obj (unitObj, a) = a
  mul_unit : ∀ a, mul.obj (a, unitObj) = a
  mul_assoc : ∀ a b c, mul.obj (mul.obj (a, b), c) = mul.obj (a, mul.obj (b, c))
  unit_mul_hom : ∀ a a' (f : (cat.Hom a a').V),
    (cat.castHom (unit_mul a) (unit_mul a')).f
      ((mul.map (unitObj, a) (unitObj, a')).f (cat.id unitObj ⊗ₜ[k] f)) = f
  mul_unit_hom : ∀ a a' (f : (cat.Hom a a').V),
    (cat.castHom (mul_unit a) (mul_unit a')).f
      ((mul.map (a, unitObj) (a', unitObj)).f (f ⊗ₜ[k] cat.id unitObj)) = f
  mul_assoc_hom : ∀ a a' b b' c c' (f : (cat.Hom a a').V)
      (g : (cat.Hom b b').V) (u : (cat.Hom c c').V),
    (cat.castHom (mul_assoc a b c) (mul_assoc a' b' c')).f
      ((mul.map (mul.obj (a, b), c) (mul.obj (a', b'), c')).f
        ((mul.map (a, b) (a', b')).f (f ⊗ₜ[k] g) ⊗ₜ[k] u)) =
      (mul.map (a, mul.obj (b, c)) (a', mul.obj (b', c'))).f
        (f ⊗ₜ[k] (mul.map (b, c) (b', c')).f (g ⊗ₜ[k] u))

/-- View a `StrictMonoidalDGCat` as a `DGBicat` with `Conf = PUnit`. -/
def StrictMonoidalDGCat.toDGBicat (M : StrictMonoidalDGCat k) : DGBicat k where
  Conf := PUnit
  Cat _ _ := M.cat
  idObj _ := M.unitObj
  hcomp _ _ _ := M.mul
  id_mul := M.unit_mul
  mul_id := M.mul_unit
  mul_assoc := M.mul_assoc
  id_hcomp := M.unit_mul_hom
  hcomp_id := M.mul_unit_hom
  hcomp_assoc := M.mul_assoc_hom

end ExoticS4.Strict
