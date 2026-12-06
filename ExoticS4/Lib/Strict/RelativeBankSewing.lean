module

public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# Joint bank sewing at a fixed seam profile

For a product band both coefficient complexes are the ordinary bank Homs.
The comparison uses the length-zero summand at that band, with the negative
bank first (F l.254–266, 562–576, 2712–2717).
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Read a negative-bank arrow with the identity band (F l.254–266). -/
def RightFamily.bankCoefficient (R : A.RightFamily) {p : A.Conf}
    (x y : (R.Cat p).Obj) :
    GComplex.Hom ((R.Cat p).Hom x y) ((R.homModule x y).obj (A.idObj p)) :=
  (R.Cat p).castHom (R.act_id x).symm rfl

/-- Read a positive-bank arrow with the identity band (F l.254–266). -/
def LeftFamily.bankCoefficient (L : A.LeftFamily) {p : A.Conf}
    (x y : (L.Cat p).Obj) :
    GComplex.Hom ((L.Cat p).Hom x y) ((L.homModule x y).obj (A.idObj p)) :=
  (L.Cat p).castHom rfl (L.id_act y).symm

private theorem castHom_cancel {C : DGCat k} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (m : (C.Hom a b).V) :
    (C.castHom ha.symm hb.symm).f ((C.castHom ha hb).f m) = m :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f (C.castHom_comp ha ha.symm hb hb.symm)) m

private theorem RightFamily.composeBankCoefficients (R : A.RightFamily) {p : A.Conf}
    (x y z : (R.Cat p).Obj)
    {f : ((R.Cat p).Hom x y).V} {g : ((R.Cat p).Hom y z).V}
    {hf qf hg qg : ℤ} (hf_mem : f ∈ ((R.Cat p).Hom x y).deg hf qf)
    (hg_mem : g ∈ ((R.Cat p).Hom y z).deg hg qg) :
    (R.castCoefficient x z (A.id_mul (A.idObj p))).f
      ((R.composeCoefficients x y z (A.idObj p) (A.idObj p)).f
        ((R.bankCoefficient x y).f f ⊗ₜ[k] (R.bankCoefficient y z).f g)) =
      (Int.negOnePow (hf * hg) : ℤ) •
        (R.bankCoefficient x z).f ((R.Cat p).compL x y z g f) := by
  rw [R.composeCoefficients_tmul x y z _ _
    ((R.bankCoefficient x y).deg_le _ _ hf_mem)
    ((R.bankCoefficient y z).deg_le _ _ hg_mem)]
  refine (map_zsmul (R.castCoefficient x z (A.id_mul (A.idObj p))).f _ _).trans
    (congrArg ((Int.negOnePow (hf * hg) : ℤ) • ·) ?_)
  exact
    let C := R.Cat p
    let e := A.idObj p
    let u := (R.act p p).obj (x, e)
    let m := (R.bankCoefficient x y).f f
    let n := (R.bankCoefficient y z).f g
    let w := (R.act p p).onTensor m ((A.Cat p p).id e)
    have hcast :
        (R.castCoefficient x z (A.id_mul e)).comp
            (C.castHom (R.act_assoc x e e) (rfl : z = z)) =
          C.castHom (R.act_id u) (rfl : z = z) :=
      C.castHom_comp (R.act_assoc x e e)
        (congrArg (fun a => (R.act p p).obj (x, a)) (A.id_mul e)) rfl rfl
    (LinearMap.congr_fun (congrArg GComplex.Hom.f hcast) (C.compL _ _ z n w)).trans <|
      (C.castHom_comp_f (R.act_id u) (R.act_id y) (rfl : z = z) n w).trans <|
        (congrArg₂ (fun g' f' => C.compL u y z g' f')
          (castHom_cancel (C := C) (R.act_id y).symm (rfl : z = z) g)
          (R.act_id_hom u y m)).trans
          (C.castHom_comp_f (R.act_id x).symm (rfl : y = y) (rfl : z = z) g f).symm

private theorem LeftFamily.composeBankCoefficients (L : A.LeftFamily) {p : A.Conf}
    (x y z : (L.Cat p).Obj)
    {f : ((L.Cat p).Hom x y).V} {g : ((L.Cat p).Hom y z).V}
    {hf qf hg qg : ℤ} (hf_mem : f ∈ ((L.Cat p).Hom x y).deg hf qf)
    (hg_mem : g ∈ ((L.Cat p).Hom y z).deg hg qg) :
    (L.castCoefficient x z (A.id_mul (A.idObj p))).f
      ((L.composeCoefficients x y z (A.idObj p) (A.idObj p)).f
        ((L.bankCoefficient x y).f f ⊗ₜ[k] (L.bankCoefficient y z).f g)) =
      (Int.negOnePow (hf * hg) : ℤ) •
        (L.bankCoefficient x z).f ((L.Cat p).compL x y z g f) := by
  exact
    let C := L.Cat p
    let e := A.idObj p
    let u := (L.act p p).obj (e, y)
    let v := (L.act p p).obj (e, z)
    let m := (L.bankCoefficient x y).f f
    let n := (L.bankCoefficient y z).f g
    let w := (L.act p p).onTensor ((A.Cat p p).id e) n
    let c := L.castCoefficient x z (A.id_mul e)
    have hcast : c.comp (C.castHom (rfl : x = x) (L.act_assoc e e z)) =
          C.castHom (rfl : x = x) (L.id_act v) :=
      C.castHom_comp rfl rfl (L.act_assoc e e z)
        (congrArg (fun a => (L.act p p).obj (a, z)) (A.id_mul e))
    (congrArg c.f (L.composeCoefficients_tmul x y z e e
      ((L.bankCoefficient x y).deg_le _ _ hf_mem)
      ((L.bankCoefficient y z).deg_le _ _ hg_mem))).trans <|
      (map_zsmul c.f _ _).trans <|
        congrArg ((Int.negOnePow (hf * hg) : ℤ) • ·) <|
          (LinearMap.congr_fun (congrArg GComplex.Hom.f hcast) (C.compL x u _ w m)).trans <|
            (C.castHom_comp_f (rfl : x = x) (L.id_act y) (L.id_act v) w m).trans <|
              (congrArg₂ (fun g' f' => C.compL x y v g' f') (L.id_act_hom y v n)
                (castHom_cancel (C := C) (rfl : x = x) (L.id_act y).symm f)).trans
                (C.castHom_comp_f (rfl : x = x) (rfl : y = y) (L.id_act z).symm g f).symm

/-- A pair of bank objects with the same seam profile (F l.254–262). -/
abbrev bankSewingObj (R : A.RightFamily) (L : A.LeftFamily) (p : A.Conf)
    (x : (R.Cat p).Obj × (L.Cat p).Obj) : RelTensorObj R L :=
  ⟨p, x.1, x.2⟩

/-- Insert the ordinary bank Homs at the identity-band summand (F l.263–266). -/
def bankSewingHom (R : A.RightFamily) (L : A.LeftFamily) (p : A.Conf)
    (x y : (R.Cat p).Obj × (L.Cat p).Obj) :
    GComplex.Hom (((R.Cat p).tensor (L.Cat p)).Hom x y)
      (relTensorHom R L (bankSewingObj R L p x) (bankSewingObj R L p y)) :=
  (relTensorInsert R L (bankSewingObj R L p x) (bankSewingObj R L p y) (A.idObj p)).comp
    ((R.bankCoefficient x.1 y.1).tensorMap (L.bankCoefficient x.2 y.2))

private theorem bankPair_tmul (R : A.RightFamily) (L : A.LeftFamily) (p : A.Conf)
    (x y : (R.Cat p).Obj × (L.Cat p).Obj)
    (f : ((R.Cat p).Hom x.1 y.1).V) (g : ((L.Cat p).Hom x.2 y.2).V) :
    (bankSewingHom R L p x y).f (f ⊗ₜ[k] g) =
      (relTensorInsert R L (bankSewingObj R L p x) (bankSewingObj R L p y) (A.idObj p)).f
        ((R.bankCoefficient x.1 y.1).f f ⊗ₜ[k] (L.bankCoefficient x.2 y.2).f g) :=
  congrArg (relTensorInsert R L (bankSewingObj R L p x) (bankSewingObj R L p y) (A.idObj p)).f
    (GComplex.Hom.tensorMap_tmul _ _ f g)

private theorem relTensorInsert_cast (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj R L) {a b : (A.Cat x.1 y.1).Obj} (e : a = b)
    (m : ((R.homModule x.2.1 y.2.1).obj a).V)
    (n : ((L.homModule x.2.2 y.2.2).obj a).V) :
    (relTensorInsert R L x y a).f (m ⊗ₜ[k] n) =
      (relTensorInsert R L x y b).f
        ((R.castCoefficient x.2.1 y.2.1 e).f m ⊗ₜ[k]
          (L.castCoefficient x.2.2 y.2.2 e).f n) := by
  cases e
  rfl

private theorem bankPair_comp_tmul (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) (x y z : (R.Cat p).Obj × (L.Cat p).Obj)
    {f₁ : ((R.Cat p).Hom x.1 y.1).V} {g₁ : ((L.Cat p).Hom x.2 y.2).V}
    {f₂ : ((R.Cat p).Hom y.1 z.1).V} {g₂ : ((L.Cat p).Hom y.2 z.2).V}
    {hf₁ qf₁ hg₁ qg₁ hf₂ qf₂ hg₂ qg₂ : ℤ}
    (hf₁_mem : f₁ ∈ ((R.Cat p).Hom x.1 y.1).deg hf₁ qf₁)
    (hg₁_mem : g₁ ∈ ((L.Cat p).Hom x.2 y.2).deg hg₁ qg₁)
    (hf₂_mem : f₂ ∈ ((R.Cat p).Hom y.1 z.1).deg hf₂ qf₂)
    (hg₂_mem : g₂ ∈ ((L.Cat p).Hom y.2 z.2).deg hg₂ qg₂) :
    (relTensorComp R L (bankSewingObj R L p x) (bankSewingObj R L p y) (bankSewingObj R L p z)).f
        ((bankSewingHom R L p y z).f (f₂ ⊗ₜ[k] g₂) ⊗ₜ[k]
          (bankSewingHom R L p x y).f (f₁ ⊗ₜ[k] g₁)) =
      (Int.negOnePow (hg₂ * hf₁) : ℤ) •
        (bankSewingHom R L p x z).f
          ((R.Cat p).compL x.1 y.1 z.1 f₂ f₁ ⊗ₜ[k] (L.Cat p).compL x.2 y.2 z.2 g₂ g₁) := by
  simp only [bankPair_tmul]
  refine (relTensorComp_insert R L
    (bankSewingObj R L p x) (bankSewingObj R L p y) (bankSewingObj R L p z)
    (A.idObj p) (A.idObj p) ((R.bankCoefficient x.1 y.1).deg_le _ _ hf₁_mem)
    ((L.bankCoefficient x.2 y.2).deg_le _ _ hg₁_mem)
    ((R.bankCoefficient y.1 z.1).deg_le _ _ hf₂_mem)
    ((L.bankCoefficient y.2 z.2).deg_le _ _ hg₂_mem)).trans ?_
  simp only [relTensorInsert_cast R L
    (bankSewingObj R L p x) (bankSewingObj R L p z) (A.id_mul (A.idObj p)),
    R.composeBankCoefficients x.1 y.1 z.1 hf₁_mem hf₂_mem,
    L.composeBankCoefficients x.2 y.2 z.2 hg₁_mem hg₂_mem]
  simp only [BarShuffle.zsmul_tmul'', BarShuffle.tmul_zsmul'', smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  let insert := relTensorInsert R L (bankSewingObj R L p x) (bankSewingObj R L p z) (A.idObj p)
  refine (congrArg ((Int.negOnePow ((hf₂ + hg₂) * (hf₁ + hg₁) + hg₁ * hf₂) : ℤ) • ·)
    (map_zsmul insert.f _ _)).trans ?_
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    BarShuffle.negOnePow_congr_even' _ (hg₂ * hf₁)
      (hf₁ * hf₂ + hg₁ * hf₂ + hg₁ * hg₂) (by ring)]

private theorem bankPair_comp (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) (x y z : (R.Cat p).Obj × (L.Cat p).Obj)
    (f : (((R.Cat p).tensor (L.Cat p)).Hom x y).V)
    (g : (((R.Cat p).tensor (L.Cat p)).Hom y z).V) :
    (bankSewingHom R L p x z).f ((tensorCompHom (R.Cat p) (L.Cat p) x y z).f (g ⊗ₜ[k] f)) =
      (relTensorComp R L (bankSewingObj R L p x) (bankSewingObj R L p y) (bankSewingObj R L p z)).f
        ((bankSewingHom R L p y z).f g ⊗ₜ[k] (bankSewingHom R L p x y).f f) := by
  let C := R.Cat p
  let D := L.Cat p
  let lhs := (bankSewingHom R L p x z).f ∘ₗ (tensorCompHom C D x y z).f
  let compose := relTensorComp R L
    (bankSewingObj R L p x) (bankSewingObj R L p y) (bankSewingObj R L p z)
  let rhs := compose.f ∘ₗ TensorProduct.map (bankSewingHom R L p y z).f (bankSewingHom R L p x y).f
  suffices h : lhs = rhs from
    (LinearMap.congr_fun h (g ⊗ₜ[k] f)).trans <|
      congrArg compose.f (TensorProduct.map_tmul _ _ g f)
  exact GComplex.tensor_hom_ext₂ (C.Hom y.1 z.1) (D.Hom y.2 z.2)
    (C.Hom x.1 y.1) (D.Hom x.2 y.2)
    fun _ _ _ _ _ _ _ _ f₂ g₂ f₁ g₁ hf₂ hg₂ hf₁ hg₁ =>
      (congrArg (bankSewingHom R L p x z).f (tensorCompHom_tmul C D x y z f₂ g₁ hg₂ hf₁)).trans <|
        (map_zsmul (bankSewingHom R L p x z).f _ _).trans <|
          (bankPair_comp_tmul R L p x y z hf₁ hg₁ hf₂ hg₂).symm.trans <|
            congrArg compose.f (TensorProduct.map_tmul _ _ (f₂ ⊗ₜ[k] g₂) (f₁ ⊗ₜ[k] g₁)).symm

/-- Sew two banks at the product band of a fixed lifted seam profile
(F l.254–266, 562–576, 2712–2717). -/
def bankSewing (R : A.RightFamily) (L : A.LeftFamily) (p : A.Conf) :
    DGFunctor ((R.Cat p).tensor (L.Cat p)) (A.relTensor R L) where
  obj := bankSewingObj R L p
  map := bankSewingHom R L p
  map_id x := by exact bankPair_tmul R L p x x ((R.Cat p).id x.1) ((L.Cat p).id x.2)
  map_comp := by exact bankPair_comp R L p

/-- The joint map is the length-zero insertion at any band read as the unit
(F l.254–266, 2712–2717). -/
theorem bankSewing_onTensor (R : A.RightFamily) (L : A.LeftFamily) (p : A.Conf)
    {x y : (R.Cat p).Obj × (L.Cat p).Obj}
    {a : (A.Cat p p).Obj} (e : A.idObj p = a)
    (f : ((R.Cat p).Hom x.1 y.1).V) (g : ((L.Cat p).Hom x.2 y.2).V) :
    (bankSewing R L p).onTensor (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g =
      (relTensorInsert R L ⟨p, x.1, x.2⟩ ⟨p, y.1, y.2⟩ a).f
        ((R.castCoefficient x.1 y.1 e).f ((R.bankCoefficient x.1 y.1).f f) ⊗ₜ[k]
          (L.castCoefficient x.2 y.2 e).f ((L.bankCoefficient x.2 y.2).f g)) :=
  (bankPair_tmul R L p x y f g).trans (relTensorInsert_cast R L (bankSewingObj R L p x)
    (bankSewingObj R L p y) e ((R.bankCoefficient x.1 y.1).f f) ((L.bankCoefficient x.2 y.2).f g))

end ExoticS4.Strict.DGBicat
