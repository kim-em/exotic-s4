/-
Relative bar reassociation inside a cyclic closure.
Route S K.9; F l.263–266, 427–438, 549–576, 661–662; X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.BarCoherence
public import ExoticS4.Lib.Strict.TraceMap

/-!
# Relative Fubini under a cyclic closure

The inner relative seams are reassociated as strict bimodule maps. Keeping their
exterior actions makes it possible to apply normalized Hochschild chains,
including with transport in the covariant exterior variable.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open Bimodule DGCat

variable {k : Type} [CommRing k] {A B C D : DGCat k}
variable (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)

/-- Reassociate the two relative seams in a cyclic string of pieces. The exterior
seam may be identified by any strict dg functor `T` (F l.263–266, 661–662). -/
def reassociateRelative (T : DGFunctor A D) :
    GComplex.Hom (complex (((P.tensor Q).tensor R).restrictTarget T))
      (complex ((P.tensor (Q.tensor R)).restrictTarget T)) :=
  mapHom ((associatorHom P Q R).restrictTarget T)

/-- Inverse reassociation of the relative seams inside the same cyclic closure. -/
def reassociateRelativeInv (T : DGFunctor A D) :
    GComplex.Hom (complex ((P.tensor (Q.tensor R)).restrictTarget T))
      (complex (((P.tensor Q).tensor R).restrictTarget T)) :=
  mapHom ((associatorInvHom P Q R).restrictTarget T)

/-- The two mixed-cut reassociations cancel in the normalized cyclic complex. -/
@[simp] theorem reassociateRelative_cancel (T : DGFunctor A D) :
    (reassociateRelativeInv P Q R T).comp (reassociateRelative P Q R T) =
      GComplex.Hom.id _ := by
  rw [reassociateRelativeInv, reassociateRelative, ← mapHom_comp]
  change mapHom (((associatorInvHom P Q R).comp (associatorHom P Q R)).restrictTarget T) = _
  rw [associatorInvHom_inv]
  exact mapHom_id

/-- The inverse also cancels in the other order. -/
@[simp] theorem reassociateRelative_inv (T : DGFunctor A D) :
    (reassociateRelative P Q R T).comp (reassociateRelativeInv P Q R T) =
      GComplex.Hom.id _ := by
  rw [reassociateRelativeInv, reassociateRelative, ← mapHom_comp]
  change mapHom (((associatorHom P Q R).comp (associatorInvHom P Q R)).restrictTarget T) = _
  rw [associatorHom_inv]
  exact mapHom_id

/-- Reassociation under the cyclic closure is natural in all three piece coefficients
(F l.661–662). -/
theorem reassociateRelative_natural {P' : Bimodule A B} {Q' : Bimodule B C}
    {R' : Bimodule C D} (T : DGFunctor A D) (φ : Bimodule.Hom P P')
    (ψ : Bimodule.Hom Q Q') (χ : Bimodule.Hom R R') :
    (reassociateRelative P' Q' R' T).comp (mapHom (((φ.tensor ψ).tensor χ).restrictTarget T)) =
      (mapHom ((φ.tensor (ψ.tensor χ)).restrictTarget T)).comp (reassociateRelative P Q R T) := by
  rw [reassociateRelative, reassociateRelative, ← mapHom_comp, ← mapHom_comp]
  change mapHom (((associatorHom P' Q' R').comp ((φ.tensor ψ).tensor χ)).restrictTarget T) =
    mapHom (((φ.tensor (ψ.tensor χ)).comp (associatorHom P Q R)).restrictTarget T)
  rw [associatorHom_natural]

/-- Strict coefficient maps act on length-zero chains by their diagonal component. -/
theorem mapHom_insertZero {U V : Bimodule A A} (φ : Bimodule.Hom U V) (a : A.Obj)
    (x : (U.obj a a).V) :
    (mapHom φ).f (insertZero U a x) = insertZero V a ((φ.app a a).f x) := by
  rw [insertZero_eq_sumIncl, insertZero_eq_sumIncl]
  change map φ (GComplex.sumIncl (layerComplex U) 0
    (GComplex.sumIncl (fun b => normalizedTail U b 0 b) a x)) = _
  have hl (W : Bimodule A A) (z : Layer W 0) :
      GComplex.sumIncl (layerComplex W) 0 z = DirectSum.lof k ℕ (Layer W) 0 z :=
    lof_dec_irrel (N := Layer W) _ instDecidableEqNat 0 z
  rw [hl, hl, map, DirectSum.lmap_lof]
  classical
  exact congrArg (DirectSum.lof k ℕ (Layer V) 0)
    (DirectSum.lmap_lof (fun b => tailMap φ b 0 b) a x)

/-- Reassociate an inserted cyclic coefficient with arbitrary words at the two relative seams
(F l.265, 661–662). The closing base object and its transported image stay fixed. -/
theorem reassociateRelativeInv_insertZero_word (T : DGFunctor A D) (a : A.Obj)
    (m : ℕ) (b : B.Obj) (n : ℕ) (c : C.Obj) (r : (R.obj c (T.obj a)).V)
    (q : (barT (Q.left b) n c).V) (p : (barT (P.left a) m b).V) :
    (reassociateRelativeInv P Q R T).f
      (insertZero _ a (tensorWord P (Q.tensor R) a (T.obj a) m b
        (tensorWord Q R b (T.obj a) n c r q) p)) =
      insertZero _ a (tensorWord (P.tensor Q) R a (T.obj a) n c r
        (mapT false (L := Q.left b) (L' := (P.tensor Q).left a)
          (BarReassociate.assocInsert P Q a m b p) n c q)) :=
  (mapHom_insertZero ((associatorInvHom P Q R).restrictTarget T) a _).trans
    (congrArg (insertZero _ a) (associatorInv_word P Q R a (T.obj a) m b n c r q p))

end ExoticS4.Strict.Trace
