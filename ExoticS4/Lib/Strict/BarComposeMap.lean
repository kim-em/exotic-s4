/-
Strict maps of bar-composite bimodules, Route S K.0.
Paper F l.214-216, 606-662; X l.253-256.
-/
module

public import ExoticS4.Lib.Strict.BarCompose

/-!
# Maps of composite bimodules

The objectwise bar map is natural for both external dg actions. Thus strict
maps of bimodules compose horizontally on the full direct-sum bar complex,
with identity, composition and interchange laws. This is a strict-map API;
it does not identify strict maps with all derived transformation classes.
-/

@[expose] public section

namespace ExoticS4.DGCat
variable {k : Type} [CommRing k] {C : DGCat k}

/-- A commuting square on the final factor induces a commuting square on bars. -/
theorem barMapV_square (M : C.RightModule) {L₀ L₁ L₂ L₃ : C.LeftModule}
    (f : ∀ c, (L₀.obj c).V →ₗ[k] (L₁.obj c).V)
    (g : ∀ c, (L₁.obj c).V →ₗ[k] (L₃.obj c).V)
    (f' : ∀ c, (L₀.obj c).V →ₗ[k] (L₂.obj c).V)
    (g' : ∀ c, (L₂.obj c).V →ₗ[k] (L₃.obj c).V)
    (h : ∀ c x, g c (f c x) = g' c (f' c x))
    (x : (barTensor M L₀).V) :
    barMapV false M g (barMapV false M f x) =
      barMapV false M g' (barMapV false M f' x) :=
  (barMapV_comp false false M g f x).trans
    ((barMapV_congr false M h x).trans (barMapV_comp false false M g' f' x).symm)

/-- A commuting square on the first factor induces a commuting square on bars. -/
theorem barMapFirst_square {M₀ M₁ M₂ M₃ : C.RightModule}
    (f : ∀ c, (M₀.obj c).V →ₗ[k] (M₁.obj c).V)
    (g : ∀ c, (M₁.obj c).V →ₗ[k] (M₃.obj c).V)
    (f' : ∀ c, (M₀.obj c).V →ₗ[k] (M₂.obj c).V)
    (g' : ∀ c, (M₂.obj c).V →ₗ[k] (M₃.obj c).V)
    (h : ∀ c x, g c (f c x) = g' c (f' c x)) (L : C.LeftModule)
    (x : (barTensor M₀ L).V) :
    barMapFirst g L (barMapFirst f L x) =
      barMapFirst g' L (barMapFirst f' L x) :=
  (LinearMap.congr_fun (barMapFirst_comp g f L) x).trans
    ((LinearMap.congr_fun (barMapFirst_congr h L) x).trans
      (LinearMap.congr_fun (barMapFirst_comp g' f' L) x).symm)

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule
open TensorProduct DGCat
variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- Bar-composite maps respect the residual right action in every degree. -/
theorem tensorMap_natural_right {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (a b : C.Obj) (e : E.Obj)
    (x : (tensorObj P Q b e).V) (h : (C.Hom a b).V) :
    (tensorMap φ ψ a e).f (P.barActR (Q.right e) a b x h) =
      P'.barActR (Q'.right e) a b ((tensorMap φ ψ b e).f x) h := by
  change barMapFirst (M := Q.right e) (M' := Q'.right e) (fun d => (ψ.app d e).f) (P'.left a)
      (barMapV false (Q.right e) (L := P.left a) (L' := P'.left a) (fun d => (φ.app a d).f)
        (barMapV false (Q.right e) (L := P.left b) (L' := P.left a) (fun d => ((P.right d).actR a b).flip h) x)) = _
  exact (congrArg (barMapFirst (M := Q.right e) (M' := Q'.right e)
    (fun d => (ψ.app d e).f) (P'.left a))
    (barMapV_square (Q.right e)
      (L₀ := P.left b) (L₁ := P.left a) (L₂ := P'.left b) (L₃ := P'.left a)
      (fun d => ((P.right d).actR a b).flip h) (fun d => (φ.app a d).f)
      (fun d => (φ.app b d).f) (fun d => ((P'.right d).actR a b).flip h)
      (fun d y => φ.natural_right a b d y h) x)).trans
    (LinearMap.congr_fun (barMapFirst_barMapV (M := Q.right e) (M' := Q'.right e)
      (fun d => (ψ.app d e).f) (L := P'.left b) (L' := P'.left a)
      (fun d => ((P'.right d).actR a b).flip h))
      ((barMap (Q.right e) (φ.left b)).f x))

/-- Bar-composite maps respect the residual left action in every degree. -/
theorem tensorMap_natural_left {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e f : E.Obj)
    (g : (E.Hom e f).V) (x : (tensorObj P Q c e).V) :
    (tensorMap φ ψ c f).f (P.barActL Q c e f g x) =
      P'.barActL Q' c e f g ((tensorMap φ ψ c e).f x) :=
  (congrArg (barMapFirst (M := Q.right f) (M' := Q'.right f)
    (fun d => (ψ.app d f).f) (P'.left c))
    (LinearMap.congr_fun (barMapFirst_barMapV (M := Q.right e) (M' := Q.right f)
      (fun d => (Q.left d).actL e f g) (L := P.left c) (L' := P'.left c)
      (fun d => (φ.app c d).f)) x).symm).trans
    (barMapFirst_square (M₀ := Q.right e) (M₁ := Q.right f)
      (M₂ := Q'.right e) (M₃ := Q'.right f)
      (fun d => (Q.left d).actL e f g) (fun d => (ψ.app d f).f)
      (fun d => (ψ.app d e).f) (fun d => (Q'.left d).actL e f g)
      (fun d y => ψ.natural_left d e f g y) (P'.left c)
      ((barMap (Q.right e) (φ.left c)).f x))

/-- Horizontal composition of strict bimodule maps, with both naturality laws.
The components are the existing maps on the entire two-sided bar complex. -/
noncomputable def Hom.tensor {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') : Hom (P.tensor Q) (P'.tensor Q') where
  app := tensorMap φ ψ
  natural_right a b e x h := by
    change (tensorMap φ ψ a e).f
      (TensorProduct.lift (P.barActR (Q.right e) a b) (x ⊗ₜ h)) =
        TensorProduct.lift (P'.barActR (Q'.right e) a b)
          ((tensorMap φ ψ b e).f x ⊗ₜ h)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact tensorMap_natural_right φ ψ a b e x h
  natural_left c e f g x := by
    change (tensorMap φ ψ c f).f (TensorProduct.lift (P.barActL Q c e f) (g ⊗ₜ x)) =
      TensorProduct.lift (P'.barActL Q' c e f) (g ⊗ₜ (tensorMap φ ψ c e).f x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact tensorMap_natural_left φ ψ c e f g x

/-- Strict bimodule maps are determined by their maps on elements. -/
@[ext] theorem Hom.ext {P Q : Bimodule C D} {φ ψ : Hom P Q}
    (h : ∀ c d x, (φ.app c d).f x = (ψ.app c d).f x) : φ = ψ := by
  cases φ with
  | mk app₁ nr₁ nl₁ =>
    cases ψ with
    | mk app₂ nr₂ nl₂ =>
      congr 1
      funext c d
      cases ha : app₁ c d
      cases hb : app₂ c d
      congr 1
      exact LinearMap.ext fun x => by simpa only [ha, hb] using h c d x

/-- The right identity law for strict bimodule maps. -/
@[simp] theorem Hom.comp_id {P Q : Bimodule C D} (φ : Hom P Q) : φ.comp (Hom.id P) = φ :=
  Hom.ext fun _ _ _ => rfl

/-- The left identity law for strict bimodule maps. -/
@[simp] theorem Hom.id_comp {P Q : Bimodule C D} (φ : Hom P Q) : (Hom.id Q).comp φ = φ :=
  Hom.ext fun _ _ _ => rfl

/-- Associativity of vertical composition of strict bimodule maps. -/
theorem Hom.comp_assoc {P Q R S : Bimodule C D}
    (χ : Hom R S) (ψ : Hom Q R) (φ : Hom P Q) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := Hom.ext fun _ _ _ => rfl

/-- Horizontal composition preserves identity maps as bimodule maps. -/
@[simp] theorem Hom.tensor_id (P : Bimodule C D) (Q : Bimodule D E) :
    (Hom.id P).tensor (Hom.id Q) = Hom.id (P.tensor Q) :=
  Hom.ext fun c e x => tensorMap_id P Q c e x

/-- Horizontal composition is bifunctorial, as equality of strict bimodule maps. -/
theorem Hom.tensor_comp {P₀ P₁ P₂ : Bimodule C D} {Q₀ Q₁ Q₂ : Bimodule D E}
    (φ₁ : Hom P₀ P₁) (φ₂ : Hom P₁ P₂) (ψ₁ : Hom Q₀ Q₁) (ψ₂ : Hom Q₁ Q₂) :
    (φ₂.tensor ψ₂).comp (φ₁.tensor ψ₁) = (φ₂.comp φ₁).tensor (ψ₂.comp ψ₁) :=
  Hom.ext fun c e x => tensorMap_comp φ₁ φ₂ ψ₁ ψ₂ c e x

/-- The two orders of whiskering are equal on the entire bar bimodule. -/
theorem Hom.tensor_interchange {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') :
    ((Hom.id P').tensor ψ).comp (φ.tensor (Hom.id Q)) =
      (φ.tensor (Hom.id Q')).comp ((Hom.id P).tensor ψ) := by
  simp only [Hom.tensor_comp, Hom.comp_id, Hom.id_comp]

/-- The packaged map takes a cut input to the tensor of its images (F l.277-279). -/
theorem Hom.tensor_pair {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Hom P P') (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj) (d : D.Obj)
    (q : (Q.obj d e).V) (p : (P.obj c d).V) :
    ((φ.tensor ψ).app c e).f ((barPair (Q.right e) (P.left c) d).f (q ⊗ₜ p)) =
      (barPair (Q'.right e) (P'.left c) d).f ((ψ.app d e).f q ⊗ₜ (φ.app c d).f p) :=
  tensorMap_pair φ ψ c e d q p

end ExoticS4.Strict.Bimodule
