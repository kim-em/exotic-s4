/-
Change of order of independent factors in a strict tensor seam.
Route S K.9; F l.263–266, 427–438, 661–662.
-/
module

public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.BarShuffleCore
public import ExoticS4.Lib.Strict.BarComposeMap
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Symmetry of tensor seams

Interchanging two seam factors uses the Koszul symmetry both on the seam
arrows and on the coefficients. The same calculation applies to left
and right actions, so it works with normalized cyclic chains and two-sided bars.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct DGCat.BarShuffle

variable {k : Type} [CommRing k]

/-- Interchanging the same two tensor factors twice is the identity. -/
@[simp] theorem koszulHom_cancel (A B : GComplex k) :
    (koszulHom B A).comp (koszulHom A B) = Hom.id (A.tensor B) :=
  Hom.ext <| tensor_hom_ext A B fun h _ r _ x y hx hy => by
    change koszul B A (koszul A B (x ⊗ₜ[k] y)) = x ⊗ₜ[k] y
    rw [koszul_tmul A B hx hy, map_zsmul, koszul_tmul B A hy hx, mul_comm r h,
      negOnePow_smul_smul]

/-- The middle interchange used in tensor-product actions commutes with reordering the
coordinates. All tensor signs use homological degree (F l.263–266, 427–438). -/
theorem koszul_middleFour {A B C D E F : GComplex k}
    (μ : Hom (A.tensor C) E) (ν : Hom (B.tensor D) F)
    (u : (A.tensor B).V) (v : (C.tensor D).V) :
    koszul E F ((μ.tensorMap ν).f ((middleFour A B C D).f (u ⊗ₜ[k] v))) =
      (ν.tensorMap μ).f ((middleFour B A D C).f
        (koszul A B u ⊗ₜ[k] koszul C D v)) := by
  let lhs := koszul E F ∘ₗ (μ.tensorMap ν).f ∘ₗ (middleFour A B C D).f
  let rhs := (ν.tensorMap μ).f ∘ₗ (middleFour B A D C).f ∘ₗ
    TensorProduct.map (koszul A B) (koszul C D)
  suffices heq : lhs = rhs from LinearMap.congr_fun heq (u ⊗ₜ[k] v)
  refine tensor_hom_ext₂ A B C D fun ha qa hb qb hc qc hd qd a b c d ha' hb' hc' hd' => ?_
  change koszul E F ((TensorProduct.map μ.f ν.f)
      ((middleFour A B C D).f ((a ⊗ₜ[k] b) ⊗ₜ[k] (c ⊗ₜ[k] d)))) =
    (TensorProduct.map ν.f μ.f) ((middleFour B A D C).f
      (koszul A B (a ⊗ₜ[k] b) ⊗ₜ[k] koszul C D (c ⊗ₜ[k] d)))
  simp only [middleFour_tmul A B C D a d hb' hc', map_zsmul, TensorProduct.map_tmul,
    koszul_tmul E F (μ.deg_le _ _ (tmul_mem_tensorDeg A C ha' hc' rfl rfl))
      (ν.deg_le _ _ (tmul_mem_tensorDeg B D hb' hd' rfl rfl)),
    koszul_tmul A B ha' hb', koszul_tmul C D hc' hd', zsmul_tmul'', tmul_zsmul'',
    middleFour_tmul B A D C b c ha' hd', smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (· • _) (negOnePow_congr_even' _ _ (hb * hc) (by ring))

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Reordering the product seam twice gives the identity dg functor (F l.427–438). -/
@[simp] theorem braid_cancel (C D : DGCat k) :
    (braid D C).compFunctor (braid C D) = DGFunctor.id (C.tensor D) := by
  unfold DGFunctor.compFunctor DGFunctor.id braid
  congr 1
  exact funext fun a => funext fun b => koszulHom_cancel (C.Hom a.1 b.1) (D.Hom a.2 b.2)

/-- Exchange the factors of a right seam module along the tensor symmetry (F l.427–438). -/
def RightModule.boxtimesBraid (M : C.RightModule) (N : D.RightModule) :
    (M.boxtimes N).Hom ((braid C D).restrictRight (N.boxtimes M)) where
  app a := koszulHom (M.obj a.1) (N.obj a.2)
  natural a b f x := koszul_middleFour (M.act a.1 b.1) (N.act a.2 b.2) x f

/-- Exchange the factors of a left seam module along the tensor symmetry (F l.427–438). -/
def LeftModule.boxtimesBraid (L : C.LeftModule) (K : D.LeftModule) :
    (L.boxtimes K).Hom ((braid C D).restrictLeft (K.boxtimes L)) where
  app a := koszulHom (L.obj a.1) (K.obj a.2)
  natural a b f x := koszul_middleFour (L.act a.1 b.1) (K.act a.2 b.2) f x

end ExoticS4.DGCat

namespace ExoticS4.Strict

open DGCat GComplex

variable {k : Type} [CommRing k] {A B C D : DGCat k}

/-- Exchange both seam coordinates of an external coefficient (F l.263–266, 427–438). -/
def Bimodule.boxtimesBraid (P : Bimodule A B) (Q : Bimodule C D) :
    Bimodule.Hom (P.boxtimes Q)
      (((Q.boxtimes P).restrictSource (braid A C)).restrictTarget (braid B D)) where
  app a b := koszulHom (P.obj a.1 b.1) (Q.obj a.2 b.2)
  natural_right a b d x f :=
    ((P.right d.1).boxtimesBraid (Q.right d.2)).natural a b f x
  natural_left a b d f x :=
    ((P.left a.1).boxtimesBraid (Q.left a.2)).natural b d f x

end ExoticS4.Strict

namespace ExoticS4.Strict.Trace

open DGCat GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Reorder independent factors of the simultaneous normalized cyclic seam (F l.263–266,
427–438). The coefficients may already incorporate twists in their covariant variables. -/
def swapSeams (P : Bimodule C C) (Q : Bimodule D D) :
    Hom (complex (P.boxtimes Q)) (complex (Q.boxtimes P)) :=
  pushHom (P.boxtimesBraid Q)

private theorem pushHom_id_of_app {E : DGCat k} (P : Bimodule E E) {F : DGFunctor E E}
    (hF : F = DGFunctor.id E) (φ : Bimodule.Hom P ((P.restrictSource F).restrictTarget F))
    (hφ : ∀ a b, HEq (φ.app a b) (Hom.id (P.obj a b))) :
    pushHom φ = Hom.id (complex P) := by
  subst F
  have h : φ = idPushCoefficient P :=
    Bimodule.Hom.ext fun a b x => congrArg (fun f : Hom (P.obj a b) (P.obj a b) => f.f x)
      (eq_of_heq (hφ a b))
  exact (congrArg (fun ψ => pushHom ψ) h).trans (pushHom_id P)

/-- Reversing the change of order recovers the original normalized trace chain
in every bar length (F l.427–438). -/
@[simp] theorem swapSeams_cancel (P : Bimodule C C) (Q : Bimodule D D) :
    (swapSeams Q P).comp (swapSeams P Q) = Hom.id (complex (P.boxtimes Q)) :=
  (pushHom_comp (P.boxtimesBraid Q) (Q.boxtimesBraid P)).symm.trans <|
    pushHom_id_of_app (P.boxtimes Q) (braid_cancel C D) _ fun a b =>
      heq_of_eq (koszulHom_cancel (P.obj a.1 b.1) (Q.obj a.2 b.2))

/-- The two simultaneous product orders have isomorphic normalized Hom complexes
(F l.427–438). -/
theorem swapSeams_bijective (P : Bimodule C C) (Q : Bimodule D D) :
    Function.Bijective (swapSeams P Q).f :=
  ⟨(show Function.LeftInverse (swapSeams Q P).f (swapSeams P Q).f from
    fun x => LinearMap.congr_fun (congrArg Hom.f (swapSeams_cancel P Q)) x).injective,
    (show Function.RightInverse (swapSeams Q P).f (swapSeams P Q).f from
      fun x => LinearMap.congr_fun (congrArg Hom.f (swapSeams_cancel Q P)) x).surjective⟩

/-- In particular simultaneous cyclic seam reordering induces an isomorphism on cohomology. -/
theorem swapSeams_quasiIso (P : Bimodule C C) (Q : Bimodule D D) :
    (swapSeams P Q).QuasiIso :=
  (swapSeams P Q).quasiIso_of_bijective (swapSeams_bijective P Q)

/-- An actual cut arrow is reordered by the Koszul coefficient symmetry at length zero
(F l.265, 277–278). -/
theorem swapSeams_insertZero (P : Bimodule C C) (Q : Bimodule D D) (a : C.Obj) (b : D.Obj)
    (x : ((P.boxtimes Q).obj (a, b) (a, b)).V) :
    (swapSeams P Q).f (insertZero (P.boxtimes Q) (a, b) x) =
      insertZero (Q.boxtimes P) (b, a) (koszul (P.obj a a) (Q.obj b b) x) :=
  pushHom_insertZero (P.boxtimesBraid Q) (a, b) x

end ExoticS4.Strict.Trace
