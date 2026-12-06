/- Chain assembly for MM7 (Bar-Natan Figure 12 l.1298–1319; F l.1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentCoefficient

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

namespace ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
open CategoryTheory Equiv
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Pointwise evaluation keeps the protected embedding opaque. -/
@[simp] theorem curlEmb_apply (u : Unit) : FoamCat.curlEmb u = false := rfl

/-- The closed inner cut extends the three-cycle to the actual bigon permutation. -/
theorem secondPerm_via :
    secondPerm.viaEmbedding ((Function.Embedding.refl Bool).sumMap FoamCat.curlEmb) =
      FoamCat.bigonPerm := by
  apply Equiv.ext
  rintro ((_ | _) | (_ | _))
  · exact (Perm.viaEmbedding_apply secondPerm
      ((Function.Embedding.refl Bool).sumMap FoamCat.curlEmb) (.inl false)).trans rfl
  · exact (Perm.viaEmbedding_apply secondPerm
      ((Function.Embedding.refl Bool).sumMap FoamCat.curlEmb) (.inl true)).trans rfl
  · exact (Perm.viaEmbedding_apply secondPerm
      ((Function.Embedding.refl Bool).sumMap FoamCat.curlEmb) (.inr ())).trans rfl
  · exact (Perm.viaEmbedding_apply_of_notMem secondPerm
      ((Function.Embedding.refl Bool).sumMap FoamCat.curlEmb) (.inr true)
        (by simp [Function.Embedding.sumMap, FoamCat.curlEmb])).trans rfl

/-- No incoming-end change is introduced by the full identity embedding. -/
theorem fullPerm_via (θ : Perm (Bool ⊕ Bool)) :
    θ.viaEmbedding ((Function.Embedding.refl Bool).sumMap
      (Function.Embedding.refl Bool)) = θ := by
  simpa only [show ((Function.Embedding.refl Bool).sumMap
      (Function.Embedding.refl Bool)) = Function.Embedding.refl (Bool ⊕ Bool) from
        Function.Embedding.ext (fun p => by cases p <;> rfl)] using
    (Equiv.ext (Perm.viaEmbedding_apply θ (Function.Embedding.refl (Bool ⊕ Bool))))

/-- e2 uses the actual signed differentials of the nested curls and bent R2 cube. -/
theorem e2_edge (i j u v : Bool) :
    (((secondExterior (P := P) (k := k)).plug
      ReidemeisterDiagram.negativeCurl).complex).d (i, j) (u, v) ≫
        eqToHom (e2_vertex (P := P) (k := k) u v) =
      eqToHom (e2_vertex (P := P) (k := k) i j) ≫
        (Bent.bigon (P := P) (k := k) false false).complex.d (i, j) (u, v) := by
  apply FoamCat.hom_ext
  simp only [FoamCat.comp_val, FoamCat.webEqToHom_val]
  cases i <;> cases j <;> cases u <;> cases v
  all_goals dsimp [secondExterior, Bent.bigon, Bent.exterior, DiagramContext.plug,
    ReidemeisterDiagram.negativeCurl, ReidemeisterDiagram.antiparallelBigon,
    Diagram.compose, Diagram.complex, Cx.map, CategoryTheory.Functor.mapMat_,
    Pairing.tensor, Pairing.matMap, FoamCat.posCrossing, FoamCat.negCrossing,
    Cx.twoTerm, Cx.twoTermD, Cx.sgn]
  all_goals simp [CategoryTheory.Functor.map_zero, Pairing.map_zero_left,
    Pairing.map_zero_right, zero_add, add_zero, FoamCat.zero_val, zero_mul, mul_zero,
    Mat_.id_apply, Cx.twoTermX, smul_zero, Bool.cond_false, Bool.cond_true,
    Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_zero, neg_one_smul, one_smul]
  all_goals dsimp [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, Pairing.matObj, FoamCat.tensorObj, Cx.twoTermX]
  all_goals change @Eq (Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R) _ _
  all_goals funext (σ : Bool ⊕ Bool → Bool) (τ : Bool ⊕ Bool → Bool)
  all_goals simp only [Bool.cond_false, Bool.cond_true, FoamCat.id_val,
    FoamCat.saddle, FoamCat.homMk, FoamCat.shiftBy, Web.proj,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Web.tmul, Matrix.neg_apply,
    Matrix.diagonal_apply, Web.saddleMat]
  all_goals simp only [Web.reglue, Web.tensor, Web.reindex, FoamCat.twoArcs, FoamCat.surgery, FoamCat.shiftBy,
    Function.Embedding.trans_refl, secondPerm_via]
  all_goals simp [Web.Adm, Web.reindex, Web.reglue, Web.tensor, Web.bdIn, Web.bdOut,
    FoamCat.twoArcs, FoamCat.surgery, FoamCat.shiftBy, curlEmb_apply,
    FoamCat.bigonEmb, secondPerm_via, FoamCat.bigonPerm, secondEnd, Bent.cut,
    Web.surgery, swap_apply_def, Function.comp_def, funext_iff, Sum.forall]
  all_goals simp [fullPerm_via, secondPerm_via, FoamCat.bigonPerm, swap_apply_def, Web.chi]
  all_goals grind

/-- The full finite e2 program, with no supplied chain isomorphism. -/
def e2 : CubeRecut
    (((secondExterior (P := P) (k := k)).plug
      ReidemeisterDiagram.negativeCurl).complex)
    (Bent.bigon false false).complex where
  vertex := Equiv.refl _
  term p := .identify (e2_vertex p.1 p.2)
  degree _ := rfl
  edge p q := e2_edge p.1 p.2 q.1 q.2

end ExoticS4.Gl2.Tangle.MovieTool.MM7Recut
