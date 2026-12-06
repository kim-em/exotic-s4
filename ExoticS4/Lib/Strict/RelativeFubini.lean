/-
Hom-complex Fubini for two relative cuts.
Route S K.9; F l.263–266, 427–438.
-/
module

public import ExoticS4.Lib.Strict.BarReassociate
public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# Relative Fubini on Hom complexes

Use the dg bar associator for the middle bimodule and the two exterior
modules. The exterior scalar actions serve only to apply bimodule
reassociation; neither scalar category is a gluing seam.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Scalar multiplication on a bigraded complex, with the scalar in bidegree zero. -/
def scalarLeft (A : GComplex k) : Hom ((unit k).tensor A) A where
  f := (TensorProduct.lid k A.V).toLinearMap
  comm := TensorProduct.ext' fun (a : k) x => by
    change (TensorProduct.lid k A.V) (0 ⊗ₜ[k] x + a ⊗ₜ[k] A.d x) = A.d (a • x)
    rw [zero_tmul, zero_add, TensorProduct.lid_tmul, map_smul]
  deg_le h q := tensorDeg_le _ _ fun h₁ q₁ (a : k) x ha hx => by
    change a • x ∈ A.deg h q
    by_cases e : h₁ = 0 ∧ q₁ = 0
    · obtain ⟨rfl, rfl⟩ := e
      simpa using (A.deg (h - 0) (q - 0)).smul_mem a hx
    · have h0 : a = 0 := eq_zero_of_mem_ofModule_deg k e ha
      simp [h0]

/-- Scalar multiplication with the scalar in the second factor. -/
def scalarRight (A : GComplex k) : Hom (A.tensor (unit k)) A where
  f := (TensorProduct.rid k A.V).toLinearMap
  comm := TensorProduct.ext' fun x (a : k) => by
    change (TensorProduct.rid k A.V) (A.d x ⊗ₜ[k] a + A.sgn x ⊗ₜ[k] 0) = A.d (a • x)
    rw [tmul_zero, add_zero, TensorProduct.rid_tmul, map_smul]
  deg_le h q := tensorDeg_le _ _ fun h₁ q₁ x (a : k) hx ha => by
    change a • x ∈ A.deg h q
    by_cases e : h - h₁ = 0 ∧ q - q₁ = 0
    · obtain ⟨eh, eq⟩ := e
      rw [sub_eq_zero.mp eh, sub_eq_zero.mp eq]
      exact (A.deg h₁ q₁).smul_mem a hx
    · have h0 : a = 0 := eq_zero_of_mem_ofModule_deg k e ha
      simp [h0]

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- The one-object dg category of degree-zero scalars. -/
def scalar (k : Type) [CommRing k] : DGCat k where
  Obj := Unit
  Hom _ _ := GComplex.unit k
  comp _ _ _ := GComplex.scalarLeft (GComplex.unit k)
  id _ := (1 : k)
  id_deg _ := GComplex.mem_ofModule_deg_zero k 1
  id_closed _ := rfl
  id_comp _ _ (a : k) := one_mul a
  comp_id _ _ (a : k) := mul_one a
  assoc _ _ _ _ (f : k) (g : k) (u : k) := mul_assoc u g f

/-- The single object of the scalar dg category. -/
def scalarObj (k : Type) [CommRing k] : (scalar k).Obj := (())

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A right module with a scalar action on the unused left side. -/
def ofRightModule (R : C.RightModule) : Bimodule C (DGCat.scalar k) where
  right _ := R
  act a _ _ := GComplex.scalarLeft (R.obj a)
  id_act _ _ _ := one_smul _ _
  act_act _ _ _ _ (g : k) (h : k) x := (mul_smul h g x).symm
  commute a b _ _ (g : k) x f := by
    change g • (R.act a b).f (x ⊗ₜ[k] f) = (R.act a b).f ((g • x) ⊗ₜ[k] f)
    exact (map_smul (R.act a b).f g (x ⊗ₜ[k] f)).symm.trans
      (congrArg (R.act a b).f (TensorProduct.smul_tmul' g x f))

/-- A left module with a scalar action on the unused right side. -/
def ofLeftModule (L : C.LeftModule) : Bimodule (DGCat.scalar k) C where
  right a :=
    { obj _ := L.obj a
      act _ _ := GComplex.scalarRight (L.obj a)
      act_id _ _ := one_smul _ _
      act_act _ _ _ (f : k) (g : k) x := by
        change f • (g • x) = (g * f) • x
        rw [smul_smul, mul_comm f g] }
  act _ := L.act
  id_act _ := L.id_act
  act_act _ := L.act_act
  commute _ _ a b g x (f : k) := by
    change (L.act a b).f (g ⊗ₜ[k] (f • x)) = f • (L.act a b).f (g ⊗ₜ[k] x)
    rw [TensorProduct.tmul_smul, map_smul]

/-- Contract the right seam of a middle bimodule to obtain a right module at the other seam. -/
def contractRight (P : Bimodule C D) (R : D.RightModule) : C.RightModule :=
  (P.tensor (ofRightModule R)).right (scalarObj k)

/-- Contract the left seam of a middle bimodule to obtain a left module at the other seam. -/
def contractLeft (L : C.LeftModule) (P : Bimodule C D) : D.LeftModule :=
  ((ofLeftModule L).tensor P).left (scalarObj k)

/-- Fubini chain map between the two orders of relative bar contraction (F l.427–438). -/
def relativeFubini (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    GComplex.Hom (barTensor R (contractLeft L P)) (barTensor (contractRight P R) L) :=
  barAssoc (ofLeftModule L) P (ofRightModule R) (scalarObj k) (scalarObj k)

/-- Inverse Fubini chain map for the two relative cuts. -/
def relativeFubiniInv (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    GComplex.Hom (barTensor (contractRight P R) L) (barTensor R (contractLeft L P)) :=
  barAssocInv (ofLeftModule L) P (ofRightModule R) (scalarObj k) (scalarObj k)

theorem relativeFubini_invApply (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule)
    (x : (barTensor (contractRight P R) L).V) :
    (relativeFubini R P L).f ((relativeFubiniInv R P L).f x) = x :=
  barAssoc_inv_apply (ofLeftModule L) P (ofRightModule R) (scalarObj k) (scalarObj k) x

theorem relativeFubini_applyInv (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule)
    (x : (barTensor R (contractLeft L P)).V) :
    (relativeFubiniInv R P L).f ((relativeFubini R P L).f x) = x :=
  barAssoc_apply_inv (ofLeftModule L) P (ofRightModule R) (scalarObj k) (scalarObj k) x

/-- Reassociation carries the length-zero elementary pairing to the same ordered tensor. -/
theorem relativeFubiniInv_pair (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule)
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (relativeFubiniInv R P L).f ((barPair (contractRight P R) L a).f
        ((barPair R (P.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (barPair R (contractLeft L P) b).f (u ⊗ₜ[k] (barPair (P.right b) L a).f (v ⊗ₜ[k] w)) :=
  BarReassociate.assocV_gen (ofLeftModule L) P (ofRightModule R)
    (scalarObj k) (scalarObj k) 0 a 0 b u v w

/-- Both orders give equivalent dg Hom complexes over every commutative ring. -/
theorem relativeFubini_quasiIso (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    (relativeFubini R P L).QuasiIso :=
  barAssoc_quasiIso (ofLeftModule L) P (ofRightModule R) (scalarObj k) (scalarObj k)

end ExoticS4.Strict.Bimodule
