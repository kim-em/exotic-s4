/-
Reassociation of a two-sided bar with module endpoints (X l.3806–3810).
-/
module

public import ExoticS4.Lib.Strict.BarCoherence

/-!
# Module endpoints of bar reassociation

A left or right module can be viewed as a bimodule by putting the scalar
category at its unused endpoint. Evaluating the dg associator at these two
endpoints compares the two iterated bars.
-/

@[expose] public section
set_option maxSynthPendingDepth 16

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Scalar multiplication on the left of a bigraded complex. -/
def scalarLeft (A : GComplex k) : Hom ((ofModule k).tensor A) A where
  f := (TensorProduct.lid k A.V).toLinearMap
  comm := by
    refine TensorProduct.ext' fun (r : k) (x : A.V) => ?_
    change (TensorProduct.lid k A.V) (((ofModule (k := k) k).tensor A).d (r ⊗ₜ x)) =
      A.d ((TensorProduct.lid k A.V) (r ⊗ₜ x))
    erw [tensor_d_tmul]
    change (TensorProduct.lid k A.V) ((0 : k) ⊗ₜ[k] x + r ⊗ₜ[k] A.d x) = _
    simp only [zero_tmul, zero_add, TensorProduct.lid_tmul, map_smul]
  deg_le h q :=
    tensorDeg_le _ _ fun hu qu (r : k) x hr hx => by
      change r • x ∈ A.deg h q
      by_cases e : hu = 0 ∧ qu = 0
      · obtain ⟨rfl, rfl⟩ := e
        simpa only [sub_zero] using Submodule.smul_mem _ r hx
      · rw [eq_zero_of_mem_ofModule_deg k e hr, zero_smul]
        exact zero_mem _

/-- Scalar multiplication on the right of a bigraded complex. -/
def scalarRight (A : GComplex k) : Hom (A.tensor (ofModule k)) A where
  f := (TensorProduct.rid k A.V).toLinearMap
  comm := by
    refine TensorProduct.ext' fun (x : A.V) (r : k) => ?_
    change (TensorProduct.rid k A.V) ((A.tensor (ofModule (k := k) k)).d (x ⊗ₜ r)) =
      A.d ((TensorProduct.rid k A.V) (x ⊗ₜ r))
    erw [tensor_d_tmul]
    change (TensorProduct.rid k A.V) (A.d x ⊗ₜ[k] r + A.sgn x ⊗ₜ[k] (0 : k)) = _
    simp only [tmul_zero, add_zero, TensorProduct.rid_tmul, map_smul]
  deg_le h q :=
    tensorDeg_le _ _ fun hx qx x (r : k) hx' hr => by
      change r • x ∈ A.deg h q
      by_cases e : h - hx = 0 ∧ q - qx = 0
      · have hh : hx = h := by omega
        have hq : qx = q := by omega
        exact Submodule.smul_mem _ r (hh ▸ hq ▸ hx')
      · rw [eq_zero_of_mem_ofModule_deg k e hr, zero_smul]
        exact zero_mem _

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct Strict

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A left module with the scalar category as its source. -/
def LeftModule.asBimodule (X : C.LeftModule) : Bimodule (DGCat.ofAlgebra k) C where
  right c :=
    { obj := fun _ => X.obj c
      act := fun _ _ => (X.obj c).scalarRight
      act_id := fun _ x => one_smul k x
      act_act := fun _ _ _ (f g : k) x => (mul_smul f g x).symm.trans
        (congrArg (fun r : k => r • x) (mul_comm f g)) }
  act _ := X.act
  id_act _ := X.id_act
  act_act _ := X.act_act
  commute _ _ c d g x (r : k) := by
    change X.actL c d g (r • x) = r • X.actL c d g x
    exact map_smul (X.actL c d g) r x

/-- A right module with the scalar category as its target. -/
def RightModule.asBimodule (M : D.RightModule) : Bimodule D (DGCat.ofAlgebra k) where
  right _ := M
  act c _ _ := (M.obj c).scalarLeft
  id_act _ _ x := one_smul k x
  act_act _ _ _ _ (g h : k) x := (mul_smul h g x).symm
  commute a b _ _ (r : k) x f := by
    change r • M.actR a b x f = M.actR a b (r • x) f
    exact (map_smul ((M.actR a b).flip f) r x).symm

/-- The induced left module obtained by tensoring a bimodule with a left module
(X l.3806–3810). -/
noncomputable def _root_.ExoticS4.Strict.Bimodule.tensorLeft (P : Bimodule C D)
    (X : C.LeftModule) : D.LeftModule :=
  (X.asBimodule.tensor P).left ()

/-- The inverse dg associator with left and right module endpoints, taking
`M ⊗ᴸ_D (P ⊗ᴸ_C X)` to `(M ⊗ᴸ_D P) ⊗ᴸ_C X` (X l.3806–3810). -/
noncomputable def barModuleAssoc (M : D.RightModule) (P : Bimodule C D)
    (X : C.LeftModule) :
    GComplex.Hom (barTensor M (P.tensorLeft X)) (barTensor (P.tensorRight M) X) :=
  Bimodule.barAssoc X.asBimodule P M.asBimodule () ()

/-- Module-endpoint reassociation is a quasi-isomorphism over every commutative ring. -/
theorem barModuleAssoc_quasiIso (M : D.RightModule) (P : Bimodule C D)
    (X : C.LeftModule) : (barModuleAssoc M P X).QuasiIso :=
  Bimodule.barAssoc_quasiIso X.asBimodule P M.asBimodule () ()

end ExoticS4.DGCat
