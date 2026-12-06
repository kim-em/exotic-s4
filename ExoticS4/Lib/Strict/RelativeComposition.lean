/-
Coefficient maps for composition across a separating seam.
Route S K.9; F l.254–261, 559–576.
-/
module

public import ExoticS4.Lib.Strict.BarTensorShuffle
public import ExoticS4.Lib.Strict.GluedHom

/-! # Composition of separating-seam coefficients -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C D E : DGCat k}

/-- Evaluate a dg functor on a tensor of two arrows. -/
abbrev DGFunctor.onTensor (F : DGFunctor (C.tensor D) E) {a b : C.Obj} {c d : D.Obj}
    (f : (C.Hom a b).V) (g : (D.Hom c d).V) : (E.Hom (F.obj (a, c)) (F.obj (b, d))).V :=
  (F.map (a, c) (b, d)).f (f ⊗ₜ[k] g)

/-- Signed interchange after applying a dg functor out of a tensor category. -/
theorem DGFunctor.onTensor_comp (F : DGFunctor (C.tensor D) E) {a b c : C.Obj} {u v w : D.Obj}
    (f : (C.Hom b c).V) {g : (D.Hom v w).V} {f' : (C.Hom a b).V} (g' : (D.Hom u v).V)
    {hg qg hf qf : ℤ} (hg_mem : g ∈ (D.Hom v w).deg hg qg)
    (hf_mem : f' ∈ (C.Hom a b).deg hf qf) :
    E.compL (F.obj (a, u)) (F.obj (b, v)) (F.obj (c, w)) (F.onTensor f g) (F.onTensor f' g') =
      (Int.negOnePow (hg * hf) : ℤ) • (F.onTensor (C.compL a b c f f') (D.compL u v w g g')) := by
  refine (F.map_comp (a, u) (b, v) (c, w) (f' ⊗ₜ[k] g') (f ⊗ₜ[k] g)).symm.trans ?_
  refine (congrArg (F.map (a, u) (c, w)).f
    (tensorCompHom_tmul C D (a, u) (b, v) (c, w) f g' hg_mem hf_mem)).trans ?_
  exact map_zsmul (F.map (a, u) (c, w)).f _ _

/-- A right-coordinate arrow may cross a first-coordinate composite with its Koszul sign. -/
theorem DGFunctor.onTensor_right_across (F : DGFunctor (C.tensor D) E)
    {a b c : C.Obj} {u v : D.Obj} (g : (C.Hom b c).V) (f : (C.Hom a b).V)
    {h : (D.Hom u v).V} {hgf qgf hh qh hf qf : ℤ}
    (hf_mem : f ∈ (C.Hom a b).deg hf qf)
    (hg_mem : C.compL a b c g f ∈ (C.Hom a c).deg hgf qgf)
    (hh_mem : h ∈ (D.Hom u v).deg hh qh) :
    E.compL (F.obj (a, u)) (F.obj (b, v)) (F.obj (c, v))
      (F.onTensor g (D.id v)) (F.onTensor f h) =
        (Int.negOnePow (hh * hgf) : ℤ) •
          E.compL (F.obj (a, u)) (F.obj (c, u)) (F.obj (c, v))
            (F.onTensor (C.id c) h) (F.onTensor (C.compL a b c g f) (D.id u)) := by
  -- The left composite has no sign. In the other composite the two isolated coordinates cross.
  rw [F.onTensor_comp g h (D.id_deg v) hf_mem, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul,
    D.id_compL, F.onTensor_comp (C.id c) (D.id u) hh_mem hg_mem, C.id_compL, D.compL_id,
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have h : hh * hgf + hh * hgf = 0 + 2 * (hh * hgf) := by ring
  rw [BarShuffle.negOnePow_congr_even' _ _ _ h, Int.negOnePow_zero, Units.val_one, one_smul]

/-- A left-coordinate arrow may cross a second-coordinate composite with its Koszul sign. -/
theorem DGFunctor.onTensor_left_across (F : DGFunctor (C.tensor D) E)
    {a b : C.Obj} {u v w : D.Obj} (g : (D.Hom v w).V) (f : (D.Hom u v).V)
    {h : (C.Hom a b).V} {hgf qgf hh qh hg qg : ℤ}
    (hg_mem : g ∈ (D.Hom v w).deg hg qg)
    (hgf_mem : D.compL u v w g f ∈ (D.Hom u w).deg hgf qgf)
    (hh_mem : h ∈ (C.Hom a b).deg hh qh) :
    E.compL (F.obj (a, u)) (F.obj (a, v)) (F.obj (b, w))
      (F.onTensor h g) (F.onTensor (C.id a) f) =
        (Int.negOnePow (hgf * hh) : ℤ) •
          E.compL (F.obj (a, u)) (F.obj (b, u)) (F.obj (b, w))
            (F.onTensor (C.id b) (D.compL u v w g f)) (F.onTensor h (D.id u)) := by
  rw [F.onTensor_comp h f hg_mem (C.id_deg a), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul,
    C.compL_id, F.onTensor_comp (C.id b) (D.id u) hgf_mem hh_mem, C.id_compL, D.compL_id,
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have h : hgf * hh + hgf * hh = 0 + 2 * (hgf * hh) := by ring
  rw [BarShuffle.negOnePow_congr_even' _ _ _ h, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Pushforward preserves a length-zero pairing and applies the two coefficient maps
(F l.265, 277–278). -/
theorem DGFunctor.pushBarTensor_pair (F : DGFunctor C D)
    {M : C.RightModule} {M' : D.RightModule} (φ : M.Hom (F.restrictRight M'))
    {L : C.LeftModule} {L' : D.LeftModule} (ψ : L.Hom (F.restrictLeft L'))
    (a : C.Obj) (m : (M.obj a).V) (x : (L.obj a).V) :
    (F.pushBarTensor φ ψ).f ((barPair M L a).f (m ⊗ₜ[k] x)) =
      (barPair M' L' (F.obj a)).f ((φ.app a).f m ⊗ₜ[k] (ψ.app a).f x) := by
  change (F.pushBarTensor φ ψ).f (barLayerIncl M L 0 (layerGen M (barT L 0) a m x)) =
    barLayerIncl M' L' 0 (layerGen M' (barT L' 0) (F.obj a) ((φ.app a).f m) ((ψ.app a).f x))
  rw [F.pushBarTensor_incl, F.pushBarLayer_gen]
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Act on a right-family morphism by a fixed band (F l.255–261). -/
def RightFamily.whisker {p q : A.Conf} (R : A.RightFamily)
    (x y : (R.Cat p).Obj) (a : (A.Cat p q).Obj) :
    GComplex.Hom ((R.Cat p).Hom x y)
      ((R.Cat q).Hom ((R.act p q).obj (x, a)) ((R.act p q).obj (y, a))) :=
  ((R.act p q).map (x, a) (y, a)).comp {
    f := (TensorProduct.mk k _ _).flip ((A.Cat p q).id a)
    comm := LinearMap.ext fun f => by
      change ((R.Cat p).Hom x y).d f ⊗ₜ[k] (A.Cat p q).id a =
        (((R.Cat p).Hom x y).tensor ((A.Cat p q).Hom a a)).d (f ⊗ₜ[k] (A.Cat p q).id a)
      rw [GComplex.tensor_d_tmul, (A.Cat p q).id_closed a, tmul_zero, add_zero]
    deg_le := fun h j _ hf =>
      GComplex.tmul_mem_tensorDeg _ _ hf ((A.Cat p q).id_deg a) (add_zero h) (add_zero j)
  }

/-- Act on a left-family morphism by a fixed band (F l.255–261). -/
def LeftFamily.whisker {p q : A.Conf} (L : A.LeftFamily)
    (a : (A.Cat p q).Obj) (x y : (L.Cat q).Obj) :
    GComplex.Hom ((L.Cat q).Hom x y)
      ((L.Cat p).Hom ((L.act p q).obj (a, x)) ((L.act p q).obj (a, y))) :=
  ((L.act p q).map (a, x) (a, y)).comp {
    f := TensorProduct.mk k _ _ ((A.Cat p q).id a)
    comm := LinearMap.ext fun f => by
      change (A.Cat p q).id a ⊗ₜ[k] ((L.Cat q).Hom x y).d f =
        (((A.Cat p q).Hom a a).tensor ((L.Cat q).Hom x y)).d ((A.Cat p q).id a ⊗ₜ[k] f)
      rw [GComplex.tensor_d_tmul, (A.Cat p q).id_closed a, (A.Cat p q).sgn_id a,
        zero_tmul, zero_add]
    deg_le := fun h j _ hf =>
      GComplex.tmul_mem_tensorDeg _ _ ((A.Cat p q).id_deg a) hf (zero_add h) (zero_add j)
  }

/-- Compose the right-side coefficient arrows by stacking their bands in traversal order
(F l.254–261, 562–576). -/
def RightFamily.composeCoefficients {p q r : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) :
    GComplex.Hom (((R.homModule x y).obj a).tensor ((R.homModule y z).obj b))
      ((R.homModule x z).obj (A.mulObj a b)) :=
  let u := (R.act p q).obj (x, a)
  ((R.Cat r).castHom (R.act_assoc x a b) rfl).comp
    (((R.Cat r).comp ((R.act q r).obj (u, b)) ((R.act q r).obj (y, b)) z).comp
      (((GComplex.Hom.id _).tensorMap (R.whisker u y b)).comp
        (GComplex.koszulHom ((R.homModule x y).obj a) ((R.homModule y z).obj b))))

/-- Compose the left-side coefficient arrows by stacking their bands in traversal order
(F l.254–261, 562–576). -/
def LeftFamily.composeCoefficients {p q r : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj) :
    GComplex.Hom (((L.homModule x y).obj a).tensor ((L.homModule y z).obj b))
      ((L.homModule x z).obj (A.mulObj a b)) :=
  let u := (L.act q r).obj (b, z)
  ((L.Cat p).castHom rfl (L.act_assoc a b z)).comp
    (((L.Cat p).comp x ((L.act p q).obj (a, y)) ((L.act p q).obj (a, u))).comp
      (((L.whisker a y u).tensorMap (GComplex.Hom.id _)).comp
        (GComplex.koszulHom ((L.homModule x y).obj a) ((L.homModule y z).obj b))))

theorem RightFamily.composeCoefficients_tmul {p q r : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    {m : ((R.homModule x y).obj a).V} {n : ((R.homModule y z).obj b).V}
    {hm qm hn qn : ℤ} (hm_mem : m ∈ ((R.homModule x y).obj a).deg hm qm)
    (hn_mem : n ∈ ((R.homModule y z).obj b).deg hn qn) :
    (R.composeCoefficients x y z a b).f (m ⊗ₜ[k] n) =
      (Int.negOnePow (hm * hn) : ℤ) • ((R.Cat r).castHom (R.act_assoc x a b) rfl).f
        ((R.Cat r).compL _ _ z n ((R.act q r).onTensor m ((A.Cat q r).id b))) := by
  let u := (R.act p q).obj (x, a)
  let l := ((R.Cat r).castHom (R.act_assoc x a b) (rfl : z = z)).f ∘ₗ
    ((R.Cat r).comp ((R.act q r).obj (u, b)) ((R.act q r).obj (y, b)) z).f ∘ₗ
      TensorProduct.map LinearMap.id (R.whisker u y b).f
  exact (congrArg l (GComplex.koszul_tmul _ _ hm_mem hn_mem)).trans (map_zsmul l _ _)

private theorem RightFamily.composeCoefficients_natural_gen {p q r : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj)
    (a₀ a₁ : (A.Cat p q).Obj) (b₀ b₁ : (A.Cat q r).Obj)
    {m : ((R.homModule x y).obj a₁).V} {n : ((R.homModule y z).obj b₁).V}
    {f : ((A.Cat p q).Hom a₀ a₁).V} {g : ((A.Cat q r).Hom b₀ b₁).V}
    {hm qm hn qn hf qf hg qg : ℤ}
    (hm_mem : m ∈ ((R.homModule x y).obj a₁).deg hm qm)
    (hn_mem : n ∈ ((R.homModule y z).obj b₁).deg hn qn)
    (hf_mem : f ∈ ((A.Cat p q).Hom a₀ a₁).deg hf qf)
    (hg_mem : g ∈ ((A.Cat q r).Hom b₀ b₁).deg hg qg) :
    (R.composeCoefficients x y z a₀ b₀).f
        (((R.homModule x y).boxtimes (R.homModule y z)).actR (a₀, b₀) (a₁, b₁)
          (m ⊗ₜ[k] n) (f ⊗ₜ[k] g)) =
      (R.homModule x z).actR (A.mulObj a₀ b₀) (A.mulObj a₁ b₁)
        ((R.composeCoefficients x y z a₁ b₁).f (m ⊗ₜ[k] n))
        (((A.hcomp p q r).map (a₀, b₀) (a₁, b₁)).f (f ⊗ₜ[k] g)) := by
  let w₀ := (R.act p q).obj (x, a₀)
  let w₁ := (R.act p q).obj (x, a₁)
  let C := R.Cat q
  let E := R.Cat r
  let G := R.act q r
  let α : (C.Hom w₀ w₁).V := (R.act p q).onTensor ((R.Cat p).id x) f
  let m' : (C.Hom w₀ y).V := C.compL w₀ w₁ y m α
  let β := G.onTensor (C.id y) g
  let n' := E.compL (G.obj (y, b₀)) (G.obj (y, b₁)) z n β
  let γ := G.onTensor α g
  let M₁ := R.homModule x y
  let M₂ := R.homModule y z
  let e₀ := R.act_assoc x a₀ b₀
  let e₁ := R.act_assoc x a₁ b₁
  let d₀ := G.obj (w₀, b₀)
  let d₁ := G.obj (w₁, b₁)
  let c₀ := G.obj (y, b₀)
  let c₁ := G.obj (y, b₁)
  let m₀ := G.onTensor m' ((A.Cat q r).id b₀)
  let m₁ := G.onTensor m ((A.Cat q r).id b₁)
  let f' := (R.act p r).onTensor ((R.Cat p).id x) ((A.hcomp p q r).onTensor f g)
  have hα : α ∈ (C.Hom w₀ w₁).deg hf qf :=
    ((R.act p q).map (x, a₀) (x, a₁)).deg_le hf qf
      (GComplex.tmul_mem_tensorDeg _ _ ((R.Cat p).id_deg x) hf_mem (zero_add _) (zero_add _))
  have hm' : m' ∈ (C.Hom w₀ y).deg (hm + hf) (qm + qf) := C.compL_mem _ _ _ hm_mem hα rfl rfl
  have hn' : n' ∈ (E.Hom c₀ z).deg (hn + hg) (qn + qg) :=
    E.compL_mem _ _ _ hn_mem
      ((G.map (y, b₀) (y, b₁)).deg_le hg qg
        (GComplex.tmul_mem_tensorDeg _ _ (C.id_deg y) hg_mem (zero_add _) (zero_add _))) rfl rfl
  have hleft : (R.composeCoefficients x y z a₀ b₀).f
        ((M₁.boxtimes M₂).actR (a₀, b₀) (a₁, b₁) (m ⊗ₜ[k] n) (f ⊗ₜ[k] g)) =
      (Int.negOnePow (hn * hf + (hm + hf) * (hn + hg)) : ℤ) •
        (E.castHom e₀ rfl).f (E.compL d₀ c₀ z n' m₀) := by
    have h : (M₁.boxtimes M₂).actR (a₀, b₀) (a₁, b₁) (m ⊗ₜ[k] n) (f ⊗ₜ[k] g) =
        (Int.negOnePow (hn * hf) : ℤ) • (m' ⊗ₜ[k] n') :=
      boxtimesRightActHom_tmul M₁ M₂ (a₀, b₀) (a₁, b₁) m g hn_mem hf_mem
    rw [h, map_zsmul, R.composeCoefficients_tmul x y z a₀ b₀ hm' hn', smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
  have hact : (E.castHom e₀ e₁).f γ = f' :=
    R.act_assoc_hom x x a₀ a₁ b₀ b₁ ((R.Cat p).id x) f g
  have hcast (u : (E.Hom d₁ z).V) :
      E.compL _ _ z ((E.castHom e₁ rfl).f u) f' =
        (E.castHom e₀ rfl).f (E.compL d₀ d₁ z u γ) :=
    (congrArg (E.compL _ _ z ((E.castHom e₁ rfl).f u)) hact.symm).trans
      (E.castHom_comp_f e₀ e₁ rfl u γ).symm
  have hright : (R.homModule x z).actR (A.mulObj a₀ b₀) (A.mulObj a₁ b₁)
        ((R.composeCoefficients x y z a₁ b₁).f (m ⊗ₜ[k] n))
        (((A.hcomp p q r).map (a₀, b₀) (a₁, b₁)).f (f ⊗ₜ[k] g)) =
      (Int.negOnePow (hm * hn) : ℤ) •
        (E.castHom e₀ rfl).f (E.compL d₀ d₁ z (E.compL d₁ c₁ z n m₁) γ) := by
    rw [R.composeCoefficients_tmul x y z a₁ b₁ hm_mem hn_mem, map_zsmul, LinearMap.smul_apply]
    exact congrArg ((Int.negOnePow (hm * hn) : ℤ) • ·) (hcast (E.compL d₁ c₁ z n m₁))
  rw [hleft, hright, E.compL_assoc d₀ d₁ c₁ z γ m₁ n]
  have hswap : E.compL d₀ d₁ c₁ m₁ γ =
      (Int.negOnePow (hg * (hm + hf)) : ℤ) • E.compL d₀ c₀ c₁ β m₀ :=
    G.onTensor_right_across m α hα hm' hg_mem
  rw [hswap, map_zsmul, map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    ← E.compL_assoc d₀ c₀ c₁ z m₀ β n]
  have hsign : hn * hf + (hm + hf) * (hn + hg) =
      hm * hn + hg * (hm + hf) + 2 * (hn * hf) := by ring
  rw [BarShuffle.negOnePow_congr_even' _ _ _ hsign]

/-- The right coefficient composition is a right module map along horizontal stacking
(F l.254–261, 559–576). -/
def RightFamily.composeModule {p q r : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (z : (R.Cat r).Obj) :
    ((R.homModule x y).boxtimes (R.homModule y z)).Hom
      ((A.hcomp p q r).restrictRight (R.homModule x z)) where
  app b := R.composeCoefficients x y z b.1 b.2
  natural a b f m := by
    let M := R.homModule x y
    let N := R.homModule y z
    let F := A.hcomp p q r
    let l := (R.composeCoefficients x y z a.1 a.2).f ∘ₗ ((M.boxtimes N).act a b).f
    let h := ((R.homModule x z).act (F.obj a) (F.obj b)).f ∘ₗ
      TensorProduct.map (R.composeCoefficients x y z b.1 b.2).f (F.map a b).f
    suffices eq : l = h from LinearMap.congr_fun eq (m ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (M.obj b.1) (N.obj b.2) ((A.Cat p q).Hom a.1 b.1)
      ((A.Cat q r).Hom a.2 b.2) fun hm qm hn qn hf qf hg qg m₁ n₁ f₁ g₁ hm₁ hn₁ hf₁ hg₁ => ?_
    exact R.composeCoefficients_natural_gen x y z a.1 b.1 a.2 b.2 hm₁ hn₁ hf₁ hg₁

theorem LeftFamily.composeCoefficients_tmul {p q r : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj)
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    {m : ((L.homModule x y).obj a).V} {n : ((L.homModule y z).obj b).V}
    {hm qm hn qn : ℤ} (hm_mem : m ∈ ((L.homModule x y).obj a).deg hm qm)
    (hn_mem : n ∈ ((L.homModule y z).obj b).deg hn qn) :
    (L.composeCoefficients x y z a b).f (m ⊗ₜ[k] n) =
      (Int.negOnePow (hm * hn) : ℤ) • ((L.Cat p).castHom rfl (L.act_assoc a b z)).f
        ((L.Cat p).compL x _ _ ((L.act p q).onTensor ((A.Cat p q).id a) n) m) := by
  let u := (L.act q r).obj (b, z)
  let l := ((L.Cat p).castHom (rfl : x = x) (L.act_assoc a b z)).f ∘ₗ
    ((L.Cat p).comp x ((L.act p q).obj (a, y)) ((L.act p q).obj (a, u))).f ∘ₗ
      TensorProduct.map (L.whisker a y u).f LinearMap.id
  exact (congrArg l (GComplex.koszul_tmul _ _ hm_mem hn_mem)).trans (map_zsmul l _ _)

private theorem LeftFamily.composeCoefficients_natural_gen {p q r : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj)
    (a₀ a₁ : (A.Cat p q).Obj) (b₀ b₁ : (A.Cat q r).Obj)
    {m : ((L.homModule x y).obj a₀).V} {n : ((L.homModule y z).obj b₀).V}
    {f : ((A.Cat p q).Hom a₀ a₁).V} {g : ((A.Cat q r).Hom b₀ b₁).V}
    {hm qm hn qn hf qf hg qg : ℤ}
    (hm_mem : m ∈ ((L.homModule x y).obj a₀).deg hm qm)
    (hn_mem : n ∈ ((L.homModule y z).obj b₀).deg hn qn)
    (hf_mem : f ∈ ((A.Cat p q).Hom a₀ a₁).deg hf qf)
    (hg_mem : g ∈ ((A.Cat q r).Hom b₀ b₁).deg hg qg) :
    (L.composeCoefficients x y z a₁ b₁).f
        (((L.homModule x y).boxtimes (L.homModule y z)).actL (a₀, b₀) (a₁, b₁)
          (f ⊗ₜ[k] g) (m ⊗ₜ[k] n)) =
      (L.homModule x z).actL (A.mulObj a₀ b₀) (A.mulObj a₁ b₁)
        (((A.hcomp p q r).map (a₀, b₀) (a₁, b₁)).f (f ⊗ₜ[k] g))
        ((L.composeCoefficients x y z a₀ b₀).f (m ⊗ₜ[k] n)) := by
  let E := L.Cat p
  let C := L.Cat q
  let F := L.act p q
  let G := L.act q r
  let w₀ := G.obj (b₀, z)
  let w₁ := G.obj (b₁, z)
  let c₀ := F.obj (a₀, y)
  let c₁ := F.obj (a₁, y)
  let d₀ := F.obj (a₀, w₀)
  let d₁ := F.obj (a₁, w₁)
  let α := F.onTensor f (C.id y)
  let m' := E.compL x c₀ c₁ α m
  let β : (C.Hom w₀ w₁).V := G.onTensor g ((L.Cat r).id z)
  let n' : (C.Hom y w₁).V := C.compL y w₀ w₁ β n
  let γ := F.onTensor f β
  let M₁ := L.homModule x y
  let M₂ := L.homModule y z
  let e₀ := L.act_assoc a₀ b₀ z
  let e₁ := L.act_assoc a₁ b₁ z
  let n₀ := F.onTensor ((A.Cat p q).id a₀) n
  let n₁ := F.onTensor ((A.Cat p q).id a₁) n'
  let f' := (L.act p r).onTensor ((A.hcomp p q r).onTensor f g) ((L.Cat r).id z)
  have hα : α ∈ (E.Hom c₀ c₁).deg hf qf :=
    (F.map (a₀, y) (a₁, y)).deg_le hf qf
      (GComplex.tmul_mem_tensorDeg _ _ hf_mem (C.id_deg y) (add_zero _) (add_zero _))
  have hβ : β ∈ (C.Hom w₀ w₁).deg hg qg :=
    (G.map (b₀, z) (b₁, z)).deg_le hg qg
      (GComplex.tmul_mem_tensorDeg _ _ hg_mem ((L.Cat r).id_deg z) (add_zero _) (add_zero _))
  have hm' : m' ∈ (E.Hom x c₁).deg (hf + hm) (qf + qm) := E.compL_mem _ _ _ hα hm_mem rfl rfl
  have hn' : n' ∈ (C.Hom y w₁).deg (hg + hn) (qg + qn) := C.compL_mem _ _ _ hβ hn_mem rfl rfl
  have hleft : (L.composeCoefficients x y z a₁ b₁).f
        ((M₁.boxtimes M₂).actL (a₀, b₀) (a₁, b₁) (f ⊗ₜ[k] g) (m ⊗ₜ[k] n)) =
      (Int.negOnePow (hg * hm + (hf + hm) * (hg + hn)) : ℤ) •
        (E.castHom rfl e₁).f (E.compL x c₁ d₁ n₁ m') := by
    have h : (M₁.boxtimes M₂).actL (a₀, b₀) (a₁, b₁) (f ⊗ₜ[k] g) (m ⊗ₜ[k] n) =
        (Int.negOnePow (hg * hm) : ℤ) • (m' ⊗ₜ[k] n') :=
      boxtimesActHom_tmul M₁ M₂ (a₀, b₀) (a₁, b₁) f n hg_mem hm_mem
    rw [h, map_zsmul, L.composeCoefficients_tmul x y z a₁ b₁ hm' hn', smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
  have hact : (E.castHom e₀ e₁).f γ = f' :=
    L.act_assoc_hom a₀ a₁ b₀ b₁ z z f g ((L.Cat r).id z)
  have hcast (u : (E.Hom x d₀).V) :
      E.compL x _ _ f' ((E.castHom rfl e₀).f u) =
        (E.castHom rfl e₁).f (E.compL x d₀ d₁ γ u) :=
    (congrArg (fun v => E.compL x _ _ v ((E.castHom rfl e₀).f u)) hact.symm).trans
      (E.castHom_comp_f rfl e₀ e₁ γ u).symm
  have hright : (L.homModule x z).actL (A.mulObj a₀ b₀) (A.mulObj a₁ b₁)
        (((A.hcomp p q r).map (a₀, b₀) (a₁, b₁)).f (f ⊗ₜ[k] g))
        ((L.composeCoefficients x y z a₀ b₀).f (m ⊗ₜ[k] n)) =
      (Int.negOnePow (hm * hn) : ℤ) •
        (E.castHom rfl e₁).f (E.compL x d₀ d₁ γ (E.compL x c₀ d₀ n₀ m)) := by
    rw [L.composeCoefficients_tmul x y z a₀ b₀ hm_mem hn_mem, map_zsmul]
    exact congrArg ((Int.negOnePow (hm * hn) : ℤ) • ·) (hcast (E.compL x c₀ d₀ n₀ m))
  rw [hleft, hright, ← E.compL_assoc x c₀ d₀ d₁ m n₀ γ]
  have hswap : E.compL c₀ d₀ d₁ γ n₀ =
      (Int.negOnePow ((hg + hn) * hf) : ℤ) • E.compL c₀ c₁ d₁ n₁ α :=
    F.onTensor_left_across β n hβ hn' hf_mem
  rw [hswap, map_zsmul, LinearMap.smul_apply, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, E.compL_assoc x c₀ c₁ d₁ m α n₁]
  have hsign : hg * hm + (hf + hm) * (hg + hn) =
      hm * hn + (hg + hn) * hf + 2 * (hg * hm) := by ring
  rw [BarShuffle.negOnePow_congr_even' _ _ _ hsign]

/-- The left coefficient composition is a left module map along horizontal stacking
(F l.254–261, 559–576). -/
def LeftFamily.composeModule {p q r : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (z : (L.Cat r).Obj) :
    ((L.homModule x y).boxtimes (L.homModule y z)).Hom
      ((A.hcomp p q r).restrictLeft (L.homModule x z)) where
  app b := L.composeCoefficients x y z b.1 b.2
  natural a b f m := by
    let M := L.homModule x y
    let N := L.homModule y z
    let F := A.hcomp p q r
    let l := (L.composeCoefficients x y z b.1 b.2).f ∘ₗ ((M.boxtimes N).act a b).f
    let h := ((L.homModule x z).act (F.obj a) (F.obj b)).f ∘ₗ
      TensorProduct.map (F.map a b).f (L.composeCoefficients x y z a.1 a.2).f
    suffices eq : l = h from LinearMap.congr_fun eq (f ⊗ₜ[k] m)
    refine GComplex.tensor_hom_ext₂ ((A.Cat p q).Hom a.1 b.1) ((A.Cat q r).Hom a.2 b.2)
      (M.obj a.1) (N.obj a.2) fun hf qf hg qg hm qm hn qn f₁ g₁ m₁ n₁ hf₁ hg₁ hm₁ hn₁ => ?_
    exact L.composeCoefficients_natural_gen x y z a.1 b.1 a.2 b.2 hm₁ hn₁ hf₁ hg₁

/-- Relative composition with the earlier arrow in the first tensor factor (F l.562–576). -/
def relTensorStack (R : A.RightFamily) (L : A.LeftFamily) (x y z : RelTensorObj R L) :
    GComplex.Hom ((relTensorHom R L x y).tensor (relTensorHom R L y z)) (relTensorHom R L x z) :=
  ((A.hcomp x.1 y.1 z.1).pushBarTensor
      (R.composeModule x.2.1 y.2.1 z.2.1) (L.composeModule x.2.2 y.2.2 z.2.2)).comp
    (barTensorShuffle (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
      (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2))

/-- Composition of relative-gluing Homs, with the later arrow in the first tensor factor
(F l.254–261, 562–576). -/
def relTensorComp (R : A.RightFamily) (L : A.LeftFamily) (x y z : RelTensorObj R L) :
    GComplex.Hom ((relTensorHom R L y z).tensor (relTensorHom R L x y)) (relTensorHom R L x z) :=
  (relTensorStack R L x y z).comp
    (GComplex.koszulHom (relTensorHom R L y z) (relTensorHom R L x y))

/-- The relative identity candidate is closed (F l.569–572). -/
theorem relTensorUnit_closed (R : A.RightFamily) (L : A.LeftFamily) (x : RelTensorObj R L) :
    (relTensorHom R L x x).d (relTensorUnit R L x) = 0 := by
  let R₁ := R.Cat x.1
  let L₁ := L.Cat x.1
  let m := R₁.castHom (R.act_id x.2.1).symm (rfl : x.2.1 = x.2.1)
  let y := L₁.castHom (rfl : x.2.2 = x.2.2) (L.id_act x.2.2).symm
  let a := A.idObj x.1
  let U := (R.homModule x.2.1 x.2.1).obj a
  let V := (L.homModule x.2.2 x.2.2).obj a
  have hm : U.d (m.f (R₁.id x.2.1)) = 0 :=
    (m.comm_apply (R₁.id x.2.1)).symm.trans
      ((congrArg m.f (R₁.id_closed x.2.1)).trans (map_zero m.f))
  have hy : V.d (y.f (L₁.id x.2.2)) = 0 :=
    (y.comm_apply (L₁.id x.2.2)).symm.trans
      ((congrArg y.f (L₁.id_closed x.2.2)).trans (map_zero y.f))
  have h : (U.tensor V).d (m.f (R₁.id x.2.1) ⊗ₜ[k] y.f (L₁.id x.2.2)) = 0 := by
    rw [GComplex.tensor_d_tmul, hm, hy, zero_tmul, tmul_zero, add_zero]
  exact ((relTensorInsert R L x x a).comm_apply
    (m.f (R₁.id x.2.1) ⊗ₜ[k] y.f (L₁.id x.2.2))).symm.trans
      ((congrArg (relTensorInsert R L x x a).f h).trans (map_zero _))

/-- Composition of length-zero arrows stays at length zero and stacks the actual seam bands
(F l.255–266, 562–576). -/
theorem relTensorComp_insert (R : A.RightFamily) (L : A.LeftFamily) (x y z : RelTensorObj R L)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    {m : ((R.homModule x.2.1 y.2.1).obj a).V} {u : ((L.homModule x.2.2 y.2.2).obj a).V}
    {n : ((R.homModule y.2.1 z.2.1).obj b).V} {v : ((L.homModule y.2.2 z.2.2).obj b).V}
    {hm qm hu qu hn qn hv qv : ℤ}
    (hm_mem : m ∈ ((R.homModule x.2.1 y.2.1).obj a).deg hm qm)
    (hu_mem : u ∈ ((L.homModule x.2.2 y.2.2).obj a).deg hu qu)
    (hn_mem : n ∈ ((R.homModule y.2.1 z.2.1).obj b).deg hn qn)
    (hv_mem : v ∈ ((L.homModule y.2.2 z.2.2).obj b).deg hv qv) :
    (relTensorComp R L x y z).f ((relTensorInsert R L y z b).f (n ⊗ₜ[k] v) ⊗ₜ[k]
        (relTensorInsert R L x y a).f (m ⊗ₜ[k] u)) =
      (Int.negOnePow ((hn + hv) * (hm + hu) + hu * hn) : ℤ) •
        (relTensorInsert R L x z (A.mulObj a b)).f
          ((R.composeCoefficients x.2.1 y.2.1 z.2.1 a b).f (m ⊗ₜ[k] n) ⊗ₜ[k]
            (L.composeCoefficients x.2.2 y.2.2 z.2.2 a b).f (u ⊗ₜ[k] v)) := by
  let S := barTensorShuffle (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
      (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2)
  let φ := R.composeModule x.2.1 y.2.1 z.2.1
  let ψ := L.composeModule x.2.2 y.2.2 z.2.2
  let F := (A.hcomp x.1 y.1 z.1).pushBarTensor φ ψ
  let s := (relTensorInsert R L x y a).f (m ⊗ₜ[k] u)
  let t := (relTensorInsert R L y z b).f (n ⊗ₜ[k] v)
  have hs : s ∈ (relTensorHom R L x y).deg (hm + hu) (qm + qu) :=
    (relTensorInsert R L x y a).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hm_mem hu_mem rfl rfl)
  have ht : t ∈ (relTensorHom R L y z).deg (hn + hv) (qn + qv) :=
    (relTensorInsert R L y z b).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hn_mem hv_mem rfl rfl)
  change F.f (S.f (GComplex.koszul (relTensorHom R L y z) (relTensorHom R L x y) (t ⊗ₜ[k] s))) = _
  rw [GComplex.koszul_tmul _ _ ht hs, map_zsmul, map_zsmul]
  have hS := barTensorShuffle_pair (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
    (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2) a b m v hu_mem hn_mem
  refine (congrArg ((Int.negOnePow ((hn + hv) * (hm + hu)) : ℤ) • F.f ·) hS).trans ?_
  rw [map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg ((Int.negOnePow _ : ℤ) • ·)
    ((A.hcomp x.1 y.1 z.1).pushBarTensor_pair φ ψ (a, b) (m ⊗ₜ[k] n) (u ⊗ₜ[k] v))

end ExoticS4.Strict.DGBicat
