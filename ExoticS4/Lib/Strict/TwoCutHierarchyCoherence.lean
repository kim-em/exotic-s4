/-
Route S collar-module families, relative Fubini stacking, and two-cut hierarchy coherence.
Route S K.9c, K.10a, K.11; blueprint F §5.3, §5.9 items 2 & 6(ii);
F l.254–266, 427–438, 549–576, 661–690; X l.1991–1997, 3211–3233, 5729–5741, 5857–5874, 6813–6831.
-/
module

public import ExoticS4.Lib.Strict.AnnularFaceGluing
public import ExoticS4.Lib.Strict.BarTensorShuffleSymmetry
public import ExoticS4.Lib.Strict.BarUnitTriangle
public import ExoticS4.Lib.Strict.MixedTraceCoherence
public import ExoticS4.Lib.Strict.RelativeFubiniExterior
public import ExoticS4.Lib.Strict.RelativeFubiniNaturality
public import ExoticS4.Lib.Strict.SeamSymmetry
public import ExoticS4.Lib.Strict.TraceCategory
public import ExoticS4.Lib.Strict.TraceOrbitContraction
public import ExoticS4.Lib.Strict.TraceShuffleSymmetry
public import ExoticS4.Lib.Homological.DGCat.BarAcyclic
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Collar-module families, relative Fubini stacking, and two-cut hierarchy coherence

This module establishes three Route S strict dg coherence packages:

1. **K.10a (`CollarModuleFamily` and multi-collar restriction)**: strict dg bicategory and
   monoidal functors (`StrictBicatMap`, `StrictMonoidalMap`), strict thickened-surface
   collar-module families `CollarModuleFamily A B` with canonical `homBimodule` extraction,
   external tensor products, restriction/pushforward along seam tensor permutations
   (`DGCat.braid`, `Bimodule.boxtimesBraid`), and specializations to
   `AnnularFaceGluing.pantsSeam` and `AnnularFaceGluing.fourHoledSeam`.
2. **K.9c (Relative Fubini compatibility with pushforward, stacking, and 3-cut pentagon)**:
   strict chain-level compatibility of `relativeFubini` with arbitrary bar-map pushforwards
   on all bar lengths, strict compatibility of `relativeFubini` and `exteriorFubini` with
   horizontal coefficient stacking on length-zero pairs (including Koszul signs), natural
   quasi-isomorphism preservation over a field, and the 3-seam relative-cut pentagon.
3. **K.11 (Mixed relative/cyclic cut hierarchy change)**: strict chain-level coherence and
   length-zero pair formulas comparing (a) relative reassociation and cyclic seam exchange
   (`reassociateRelative`, `Trace.shuffle`, `swapSeams`), (b) compatibility of
   `orbitContract` / `contractOrbit` with `reassociateRelative` on transported cuff orbits,
   and (c) strict dg category isomorphisms for seam-order interchange on
   `AnnularFaceGluing.pants` and `AnnularFaceGluing.fourHoled`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.TwoCut

open DGCat GComplex TensorProduct
open ExoticS4.Strict.DGBicat
open ExoticS4.Strict.AnnularFaceGluing

variable {k : Type} [CommRing k]

/-! ## Section 1: Strict dg bicategory and monoidal seam functors -/

private theorem negOnePow_congr_even_local (u v m : ℤ) (h : u = v + 2 * m) :
    (Int.negOnePow u : ℤ) = (Int.negOnePow v : ℤ) := by
  have hu : Int.negOnePow u = Int.negOnePow v := by
    rw [h, Int.negOnePow_add, Int.negOnePow_even (2 * m) (even_two_mul m), mul_one]
  exact congrArg Units.val hu

private theorem zsmul_tmul_local {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    (n • x) ⊗ₜ[k] y = n • (x ⊗ₜ[k] y) :=
  map_zsmul ((TensorProduct.mk k M N).flip y) n x

private theorem tmul_zsmul_local {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (n : ℤ) (x : M) (y : N) :
    x ⊗ₜ[k] (n • y) = n • (x ⊗ₜ[k] y) :=
  map_zsmul (TensorProduct.mk k M N x) n y

private theorem map_castHom_of_eq {C D : DGCat k} (F : DGFunctor C D)
    {a a' b b' : C.Obj} (ea : a = a') (eb : b = b') (v : (C.Hom a b).V) :
    (F.map a' b').f ((C.castHom ea eb).f v) =
      (D.castHom (congrArg F.obj ea) (congrArg F.obj eb)).f ((F.map a b).f v) := by
  subst a'; subst b'; rfl

private theorem castHom_cancel {C : DGCat k} {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (v : (C.Hom a b).V) :
    (C.castHom ha.symm hb.symm).f ((C.castHom ha hb).f v) = v := by
  subst a'; subst b'; rfl

private theorem pushBarTensor_eq_of_components {C D : DGCat k} (F G : DGFunctor C D) (e : F = G)
    (M : C.RightModule) (M' : D.RightModule) (L : C.LeftModule) (L' : D.LeftModule)
    (φ : M.Hom (F.restrictRight M')) (φ' : M.Hom (G.restrictRight M'))
    (ψ : L.Hom (F.restrictLeft L')) (ψ' : L.Hom (G.restrictLeft L'))
    (hM : ∀ a m, cast (congrArg (fun b => (M'.obj b).V) (congrArg (fun H => H.obj a) e))
      ((φ.app a).f m) = (φ'.app a).f m)
    (hL : ∀ a l, cast (congrArg (fun b => (L'.obj b).V) (congrArg (fun H => H.obj a) e))
      ((ψ.app a).f l) = (ψ'.app a).f l)
    (z : (barTensor M L).V) : (F.pushBarTensor φ ψ).f z = (G.pushBarTensor φ' ψ').f z := by
  subst F
  have hφ : φ = φ' := by
    rcases φ with ⟨app, nat⟩
    rcases φ' with ⟨app', nat'⟩
    have h : app = app' := funext fun a => GComplex.Hom.ext (LinearMap.ext (hM a))
    cases h
    rfl
  have hψ : ψ = ψ' := by
    rcases ψ with ⟨app, nat⟩
    rcases ψ' with ⟨app', nat'⟩
    have h : app = app' := funext fun a => GComplex.Hom.ext (LinearMap.ext (hL a))
    cases h
    rfl
  subst φ; subst ψ; rfl

/-- A strict functor of dg bicategories of seam bands (F l.234–266; X l.5729–5741). -/
structure StrictBicatMap (A B : DGBicat k) where
  /-- Map on seam configurations (0-cells). -/
  conf : A.Conf → B.Conf
  /-- Strict dg functors on band categories between configurations. -/
  map : ∀ p q, DGFunctor (A.Cat p q) (B.Cat (conf p) (conf q))
  /-- Strict preservation of the identity band at each configuration. -/
  mapIdObj : ∀ p, (map p p).obj (A.idObj p) = B.idObj (conf p)
  /-- Strict preservation of horizontal band stacking on objects. -/
  mapMulObj : ∀ {p q r} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj),
    (map p r).obj (A.mulObj a b) = B.mulObj ((map p q).obj a) ((map q r).obj b)
  /-- Strict preservation of horizontal band stacking on morphisms. -/
  mapMulHom : ∀ {p q r} (a a' : (A.Cat p q).Obj) (b b' : (A.Cat q r).Obj)
      (f : ((A.Cat p q).Hom a a').V) (g : ((A.Cat q r).Hom b b').V),
    ((B.Cat (conf p) (conf r)).castHom (mapMulObj a b) (mapMulObj a' b')).f
      (((map p r).map (A.mulObj a b) (A.mulObj a' b')).f
        (((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g))) =
      ((B.hcomp (conf p) (conf q) (conf r)).map
        ((map p q).obj a, (map q r).obj b) ((map p q).obj a', (map q r).obj b')).f
          (((map p q).map a a').f f ⊗ₜ[k] ((map q r).map b b').f g)

namespace StrictBicatMap

/-- The identity strict dg bicategory functor. -/
def id (A : DGBicat k) : StrictBicatMap A A where
  conf := _root_.id
  map p q := DGFunctor.id (A.Cat p q)
  mapIdObj _ := rfl
  mapMulObj _ _ := rfl
  mapMulHom _ _ _ _ _ _ := rfl

/-- Composition of strict dg bicategory functors (`G` after `F`). -/
def comp {A B C : DGBicat k} (G : StrictBicatMap B C) (F : StrictBicatMap A B) :
    StrictBicatMap A C where
  conf p := G.conf (F.conf p)
  map p q := (G.map (F.conf p) (F.conf q)).compFunctor (F.map p q)
  mapIdObj p := (congrArg (G.map (F.conf p) (F.conf p)).obj (F.mapIdObj p)).trans
    (G.mapIdObj (F.conf p))
  mapMulObj {p q r} a b :=
    (congrArg (G.map (F.conf p) (F.conf r)).obj (F.mapMulObj a b)).trans
      (G.mapMulObj ((F.map p q).obj a) ((F.map q r).obj b))
  mapMulHom {p q r} a a' b b' f g := by
    let E := C.Cat (G.conf (F.conf p)) (G.conf (F.conf r))
    let Fpr := F.map p r
    let Gpr := G.map (F.conf p) (F.conf r)
    let e₁ := F.mapMulObj a b
    let e₁' := F.mapMulObj a' b'
    let e₂ := G.mapMulObj ((F.map p q).obj a) ((F.map q r).obj b)
    let e₂' := G.mapMulObj ((F.map p q).obj a') ((F.map q r).obj b')
    let u := ((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g)
    have h₁ : (E.castHom (congrArg Gpr.obj e₁) (congrArg Gpr.obj e₁')).f
        ((Gpr.map (Fpr.obj (A.mulObj a b)) (Fpr.obj (A.mulObj a' b'))).f
          ((Fpr.map (A.mulObj a b) (A.mulObj a' b')).f u)) =
        (Gpr.map _ _).f (((B.Cat (F.conf p) (F.conf r)).castHom e₁ e₁').f
          ((Fpr.map (A.mulObj a b) (A.mulObj a' b')).f u)) :=
      (map_castHom_of_eq Gpr e₁ e₁' _).symm
    have h₂ : ((B.Cat (F.conf p) (F.conf r)).castHom e₁ e₁').f
        ((Fpr.map (A.mulObj a b) (A.mulObj a' b')).f u) =
        ((B.hcomp (F.conf p) (F.conf q) (F.conf r)).map
          ((F.map p q).obj a, (F.map q r).obj b)
          ((F.map p q).obj a', (F.map q r).obj b')).f
            (((F.map p q).map a a').f f ⊗ₜ[k] ((F.map q r).map b b').f g) :=
      F.mapMulHom a a' b b' f g
    have hcomp := E.castHom_comp (congrArg Gpr.obj e₁) e₂ (congrArg Gpr.obj e₁') e₂'
    calc
      (E.castHom ((congrArg Gpr.obj e₁).trans e₂) ((congrArg Gpr.obj e₁').trans e₂')).f
          ((Gpr.map _ _).f ((Fpr.map _ _).f u))
        = (E.castHom e₂ e₂').f ((E.castHom (congrArg Gpr.obj e₁) (congrArg Gpr.obj e₁')).f
            ((Gpr.map _ _).f ((Fpr.map _ _).f u))) := by
              exact (LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp) _).symm
      _ = (E.castHom e₂ e₂').f ((Gpr.map _ _).f
            (((B.Cat (F.conf p) (F.conf r)).castHom e₁ e₁').f ((Fpr.map _ _).f u))) := by
              rw [h₁]
      _ = (E.castHom e₂ e₂').f ((Gpr.map _ _).f
            (((B.hcomp (F.conf p) (F.conf q) (F.conf r)).map _ _).f
              (((F.map p q).map a a').f f ⊗ₜ[k] ((F.map q r).map b b').f g))) := by
              rw [h₂]
      _ = _ := G.mapMulHom _ _ _ _ _ _

/-- Horizontal band stacking commutes strictly with a `StrictBicatMap` as dg functors. -/
theorem hcompFunctor_comm {A B : DGBicat k} (F : StrictBicatMap A B) (p q r : A.Conf) :
    (F.map p r).compFunctor (A.hcomp p q r) =
      (B.hcomp (F.conf p) (F.conf q) (F.conf r)).compFunctor
        ((F.map p q).tensor (F.map q r)) := by
  refine DGFunctor.eq_of_cast _ _ (fun x => F.mapMulObj x.1 x.2) fun x y u => ?_
  suffices h : ((B.Cat (F.conf p) (F.conf r)).castHom
      (F.mapMulObj x.1 x.2) (F.mapMulObj y.1 y.2)).f ∘ₗ
      (((F.map p r).compFunctor (A.hcomp p q r)).map x y).f =
      (((B.hcomp (F.conf p) (F.conf q) (F.conf r)).compFunctor
        ((F.map p q).tensor (F.map q r))).map x y).f from
    LinearMap.congr_fun h u
  exact TensorProduct.ext' fun f g => F.mapMulHom x.1 y.1 x.2 y.2 f g

end StrictBicatMap

/-- A strict monoidal dg functor between `StrictMonoidalDGCat` seam categories
(blueprint F §5.9 item 6(ii); X l.3211–3233). -/
structure StrictMonoidalMap (A B : StrictMonoidalDGCat k) where
  /-- Underlying strict dg functor on seam categories. -/
  functor : DGFunctor A.cat B.cat
  /-- Strict preservation of the monoidal unit object. -/
  mapUnitObj : functor.obj A.unitObj = B.unitObj
  /-- Strict preservation of the monoidal product on objects. -/
  mapMulObj : ∀ (a b : A.cat.Obj),
    functor.obj (A.mul.obj (a, b)) = B.mul.obj (functor.obj a, functor.obj b)
  /-- Strict preservation of the monoidal product on morphisms. -/
  mapMulHom : ∀ (a a' b b' : A.cat.Obj) (f : (A.cat.Hom a a').V) (g : (A.cat.Hom b b').V),
    (B.cat.castHom (mapMulObj a b) (mapMulObj a' b')).f
      ((functor.map (A.mul.obj (a, b)) (A.mul.obj (a', b'))).f (A.mul.onTensor f g)) =
      B.mul.onTensor ((functor.map a a').f f) ((functor.map b b').f g)

namespace StrictMonoidalMap

/-- View a strict monoidal dg functor as a `StrictBicatMap` between one-object bicategories. -/
def toBicatMap {A B : StrictMonoidalDGCat k} (F : StrictMonoidalMap A B) :
    StrictBicatMap A.toDGBicat B.toDGBicat where
  conf := _root_.id
  map _ _ := F.functor
  mapIdObj _ := F.mapUnitObj
  mapMulObj a b := F.mapMulObj a b
  mapMulHom a a' b b' f g := F.mapMulHom a a' b b' f g

/-- Extensionality for strict monoidal dg functors. -/
theorem ext {A B : StrictMonoidalDGCat k} {F G : StrictMonoidalMap A B}
    (h : F.functor = G.functor) : F = G := by
  rcases F with ⟨f₁, u₁, m₁, mh₁⟩
  rcases G with ⟨f₂, u₂, m₂, mh₂⟩
  cases h
  rfl

/-- The identity strict monoidal dg functor. -/
def id (A : StrictMonoidalDGCat k) : StrictMonoidalMap A A where
  functor := DGFunctor.id A.cat
  mapUnitObj := rfl
  mapMulObj _ _ := rfl
  mapMulHom _ _ _ _ _ _ := rfl

/-- Composition of strict monoidal dg functors (`G` after `F`). -/
def comp {A B C : StrictMonoidalDGCat k} (G : StrictMonoidalMap B C) (F : StrictMonoidalMap A B) :
    StrictMonoidalMap A C where
  functor := G.functor.compFunctor F.functor
  mapUnitObj := (congrArg G.functor.obj F.mapUnitObj).trans G.mapUnitObj
  mapMulObj a b := (congrArg G.functor.obj (F.mapMulObj a b)).trans
    (G.mapMulObj (F.functor.obj a) (F.functor.obj b))
  mapMulHom a a' b b' f g :=
    (StrictBicatMap.comp G.toBicatMap F.toBicatMap).mapMulHom
      (p := PUnit.unit) (q := PUnit.unit) (r := PUnit.unit) a a' b b' f g

set_option maxHeartbeats 1200000 in
-- Koszul middle-four sign comparison for braiding two strict monoidal dg categories.
/-- The Koszul symmetry `A ⊗ B → B ⊗ A` as a strict monoidal dg isomorphism
(F l.427–438; X l.3211–3233). -/
def braid (A B : StrictMonoidalDGCat k) : StrictMonoidalMap (A.tensor B) (B.tensor A) where
  functor := DGCat.braid A.cat B.cat
  mapUnitObj := rfl
  mapMulObj _ _ := rfl
  mapMulHom a a' b b' f g := by
    rcases a with ⟨a₁, a₂⟩; rcases a' with ⟨a₁', a₂'⟩
    rcases b with ⟨b₁, b₂⟩; rcases b' with ⟨b₁', b₂'⟩
    let U := A.cat.Hom a₁ a₁'
    let V := B.cat.Hom a₂ a₂'
    let W := A.cat.Hom b₁ b₁'
    let J := B.cat.Hom b₂ b₂'
    let P := A.cat.Hom (A.mul.obj (a₁, b₁)) (A.mul.obj (a₁', b₁'))
    let Q := B.cat.Hom (B.mul.obj (a₂, b₂)) (B.mul.obj (a₂', b₂'))
    let F := StrictMonoidalDGCat.tensorMul A B
    let G := StrictMonoidalDGCat.tensorMul B A
    let br := DGCat.braid A.cat B.cat
    let lhs : ((U.tensor V).tensor (W.tensor J)).V →ₗ[k] (Q.tensor P).V :=
      GComplex.koszul P Q ∘ₗ (F.map ((a₁, a₂), (b₁, b₂)) ((a₁', a₂'), (b₁', b₂'))).f
    let rhs : ((U.tensor V).tensor (W.tensor J)).V →ₗ[k] (Q.tensor P).V :=
      (G.map ((a₂, a₁), (b₂, b₁)) ((a₂', a₁'), (b₂', b₁'))).f ∘ₗ
        TensorProduct.map (GComplex.koszul U V) (GComplex.koszul W J)
    suffices h : lhs = rhs from LinearMap.congr_fun h (f ⊗ₜ[k] g)
    refine GComplex.tensor_hom_ext₂ U V W J
      fun ha qa hb qb hc qc hd qd u v w j hu hv hw hj => ?_
    have huw : A.mul.onTensor u w ∈ P.deg (ha + hc) (qa + qc) :=
      (A.mul.map (a₁, b₁) (a₁', b₁')).deg_le _ _ (tmul_mem_tensorDeg _ _ hu hw rfl rfl)
    have hvj : B.mul.onTensor v j ∈ Q.deg (hb + hd) (qb + qd) :=
      (B.mul.map (a₂, b₂) (a₂', b₂')).deg_le _ _ (tmul_mem_tensorDeg _ _ hv hj rfl rfl)
    have hL : lhs ((u ⊗ₜ[k] v) ⊗ₜ[k] (w ⊗ₜ[k] j)) =
        (Int.negOnePow (hb * hc + (ha + hc) * (hb + hd)) : ℤ) •
          ((B.mul.onTensor v j ⊗ₜ[k] A.mul.onTensor u w) : (Q.tensor P).V) := by
      change GComplex.koszul P Q (F.onTensor (a := (a₁, a₂)) (b := (a₁', a₂'))
        (c := (b₁, b₂)) (d := (b₁', b₂')) (u ⊗ₜ[k] v) (w ⊗ₜ[k] j)) = _
      refine (congrArg (GComplex.koszul P Q)
        (StrictMonoidalDGCat.tensorMul_tmul A B u j hv hw)).trans ?_
      refine (map_zsmul (GComplex.koszul P Q) _ _).trans ?_
      refine (congrArg ((Int.negOnePow (hb * hc) : ℤ) • ·)
        (GComplex.koszul_tmul P Q huw hvj)).trans ?_
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have hR : rhs ((u ⊗ₜ[k] v) ⊗ₜ[k] (w ⊗ₜ[k] j)) =
        (Int.negOnePow (ha * hb + hc * hd + ha * hd) : ℤ) •
          ((B.mul.onTensor v j ⊗ₜ[k] A.mul.onTensor u w) : (Q.tensor P).V) := by
      change G.onTensor (a := (a₂, a₁)) (b := (a₂', a₁'))
        (c := (b₂, b₁)) (d := (b₂', b₁'))
        (GComplex.koszul U V (u ⊗ₜ[k] v)) (GComplex.koszul W J (w ⊗ₜ[k] j)) = _
      rw [GComplex.koszul_tmul U V hu hv, GComplex.koszul_tmul W J hw hj]
      refine (congrArg (G.map ((a₂, a₁), (b₂, b₁)) ((a₂', a₁'), (b₂', b₁'))).f
        ((zsmul_tmul_local _ _ _).trans (congrArg _ (tmul_zsmul_local _ _ _)))).trans ?_
      refine (map_zsmul _ _ _).trans ?_
      refine (congrArg ((Int.negOnePow (ha * hb) : ℤ) • ·)
        ((map_zsmul _ _ _).trans (congrArg ((Int.negOnePow (hc * hd) : ℤ) • ·)
          (StrictMonoidalDGCat.tensorMul_tmul B A v w hu hj)))).trans ?_
      rw [smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        ← Units.val_mul, ← Int.negOnePow_add]
    exact hL.trans ((congrArg (· • _)
      (negOnePow_congr_even_local _ _ (hb * hc) (by ring))).trans hR.symm)

/-- Braiding two strict monoidal seam categories twice is the identity. -/
theorem braid_cancel (A B : StrictMonoidalDGCat k) :
    (StrictMonoidalMap.braid B A).comp (StrictMonoidalMap.braid A B) = id (A.tensor B) :=
  ext (DGCat.braid_cancel A.cat B.cat)

set_option maxHeartbeats 1500000 in
-- Three-fold tensor sign comparison for associativity of strict monoidal seam products.
/-- The associator `(A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` as a strict monoidal dg isomorphism. -/
def assoc (A B C : StrictMonoidalDGCat k) :
    StrictMonoidalMap ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  functor := DGCat.tensorAssocFunctor A.cat B.cat C.cat
  mapUnitObj := rfl
  mapMulObj _ _ := rfl
  mapMulHom a a' b b' f g := by
    rcases a with ⟨⟨a₁, a₂⟩, a₃⟩; rcases a' with ⟨⟨a₁', a₂'⟩, a₃'⟩
    rcases b with ⟨⟨b₁, b₂⟩, b₃⟩; rcases b' with ⟨⟨b₁', b₂'⟩, b₃'⟩
    let U₁ := A.cat.Hom a₁ a₁'
    let V₁ := B.cat.Hom a₂ a₂'
    let W₁ := C.cat.Hom a₃ a₃'
    let U₂ := A.cat.Hom b₁ b₁'
    let V₂ := B.cat.Hom b₂ b₂'
    let W₂ := C.cat.Hom b₃ b₃'
    let P := A.cat.Hom (A.mul.obj (a₁, b₁)) (A.mul.obj (a₁', b₁'))
    let Q := B.cat.Hom (B.mul.obj (a₂, b₂)) (B.mul.obj (a₂', b₂'))
    let R := C.cat.Hom (C.mul.obj (a₃, b₃)) (C.mul.obj (a₃', b₃'))
    let F := StrictMonoidalDGCat.tensorMul (A.tensor B) C
    let G := StrictMonoidalDGCat.tensorMul A (B.tensor C)
    let ass := DGCat.tensorAssocFunctor A.cat B.cat C.cat
    let lhs : (((U₁.tensor V₁).tensor W₁).tensor ((U₂.tensor V₂).tensor W₂)).V →ₗ[k]
        (P.tensor (Q.tensor R)).V :=
      (TensorProduct.assoc k P.V Q.V R.V).toLinearMap ∘ₗ
        (F.map (((a₁, a₂), a₃), ((b₁, b₂), b₃)) (((a₁', a₂'), a₃'), ((b₁', b₂'), b₃'))).f
    let rhs : (((U₁.tensor V₁).tensor W₁).tensor ((U₂.tensor V₂).tensor W₂)).V →ₗ[k]
        (P.tensor (Q.tensor R)).V :=
      (G.map ((a₁, (a₂, a₃)), (b₁, (b₂, b₃))) ((a₁', (a₂', a₃')), (b₁', (b₂', b₃')))).f ∘ₗ
        TensorProduct.map (TensorProduct.assoc k U₁.V V₁.V W₁.V).toLinearMap
          (TensorProduct.assoc k U₂.V V₂.V W₂.V).toLinearMap
    suffices h : lhs = rhs from LinearMap.congr_fun h (f ⊗ₜ[k] g)
    refine GComplex.tensor_hom_ext ((U₁.tensor V₁).tensor W₁) ((U₂.tensor V₂).tensor W₂)
      fun _ _ _ _ x y _ _ => ?_
    let l₁ := lhs ∘ₗ (TensorProduct.mk k _ _).flip y
    let r₁ := rhs ∘ₗ (TensorProduct.mk k _ _).flip y
    suffices h₁ : l₁ = r₁ from LinearMap.congr_fun h₁ x
    refine GComplex.tensor_hom_ext₃ U₁ V₁ W₁ fun ha₁ qa₁ hb₁ qb₁ hc₁ qc₁ u₁ v₁ w₁ hu₁ hv₁ hw₁ => ?_
    let l₂ := lhs ∘ₗ TensorProduct.mk k _ _ ((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] w₁)
    let r₂ := rhs ∘ₗ TensorProduct.mk k _ _ ((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] w₁)
    suffices h₂ : l₂ = r₂ from LinearMap.congr_fun h₂ y
    refine GComplex.tensor_hom_ext₃ U₂ V₂ W₂ fun ha₂ qa₂ hb₂ qb₂ hc₂ qc₂ u₂ v₂ w₂ hu₂ hv₂ hw₂ => ?_
    have huv₂ : u₂ ⊗ₜ[k] v₂ ∈ (U₂.tensor V₂).deg (ha₂ + hb₂) (qa₂ + qb₂) :=
      tmul_mem_tensorDeg _ _ hu₂ hv₂ rfl rfl
    have hvw₁ : v₁ ⊗ₜ[k] w₁ ∈ (V₁.tensor W₁).deg (hb₁ + hc₁) (qb₁ + qc₁) :=
      tmul_mem_tensorDeg _ _ hv₁ hw₁ rfl rfl
    change (TensorProduct.assoc k P.V Q.V R.V)
        ((StrictMonoidalDGCat.tensorMul (A.tensor B) C).onTensor
          (a := ((a₁, a₂), a₃)) (b := ((a₁', a₂'), a₃'))
          (c := ((b₁, b₂), b₃)) (d := ((b₁', b₂'), b₃'))
          ((u₁ ⊗ₜ[k] v₁) ⊗ₜ[k] w₁) ((u₂ ⊗ₜ[k] v₂) ⊗ₜ[k] w₂)) =
      (StrictMonoidalDGCat.tensorMul A (B.tensor C)).onTensor
        (a := (a₁, (a₂, a₃))) (b := (a₁', (a₂', a₃')))
        (c := (b₁, (b₂, b₃))) (d := (b₁', (b₂', b₃')))
        (u₁ ⊗ₜ[k] (v₁ ⊗ₜ[k] w₁)) (u₂ ⊗ₜ[k] (v₂ ⊗ₜ[k] w₂))
    have hL1 := StrictMonoidalDGCat.tensorMul_tmul (A.tensor B) C
      (a := (a₁, a₂)) (a' := (a₁', a₂')) (b := (b₁, b₂)) (b' := (b₁', b₂'))
      (d := a₃) (d' := a₃') (e := b₃) (e' := b₃')
      (k₁ := (u₁ ⊗ₜ[k] v₁ : ((A.tensor B).cat.Hom (a₁, a₂) (a₁', a₂')).V))
      (j := w₁) (g := (u₂ ⊗ₜ[k] v₂ : ((A.tensor B).cat.Hom (b₁, b₂) (b₁', b₂')).V))
      (k₂ := w₂) hw₁ huv₂
    have hL2 := StrictMonoidalDGCat.tensorMul_tmul A B
      (a := a₁) (a' := a₁') (b := b₁) (b' := b₁')
      (d := a₂) (d' := a₂') (e := b₂) (e' := b₂') u₁ v₂ hv₁ hu₂
    have hR1 := StrictMonoidalDGCat.tensorMul_tmul A (B.tensor C)
      (a := a₁) (a' := a₁') (b := b₁) (b' := b₁')
      (d := (a₂, a₃)) (d' := (a₂', a₃')) (e := (b₂, b₃)) (e' := (b₂', b₃'))
      (k₁ := u₁) (j := (v₁ ⊗ₜ[k] w₁ : ((B.tensor C).cat.Hom (a₂, a₃) (a₂', a₃')).V))
      (g := u₂) (k₂ := (v₂ ⊗ₜ[k] w₂ : ((B.tensor C).cat.Hom (b₂, b₃) (b₂', b₃')).V))
      hvw₁ hu₂
    have hR2 := StrictMonoidalDGCat.tensorMul_tmul B C
      (a := a₂) (a' := a₂') (b := b₂) (b' := b₂')
      (d := a₃) (d' := a₃') (e := b₃) (e' := b₃') v₁ w₂ hw₁ hv₂
    rw [hL1, hR1]
    change (TensorProduct.assoc k P.V Q.V R.V)
        ((Int.negOnePow (hc₁ * (ha₂ + hb₂)) : ℤ) •
          ((StrictMonoidalDGCat.tensorMul A B).onTensor (a := (a₁, a₂)) (b := (a₁', a₂'))
            (c := (b₁, b₂)) (d := (b₁', b₂')) (u₁ ⊗ₜ[k] v₁) (u₂ ⊗ₜ[k] v₂) ⊗ₜ[k]
            C.mul.onTensor w₁ w₂)) =
      (Int.negOnePow ((hb₁ + hc₁) * ha₂) : ℤ) •
        (A.mul.onTensor u₁ u₂ ⊗ₜ[k]
          (StrictMonoidalDGCat.tensorMul B C).onTensor (a := (a₂, a₃)) (b := (a₂', a₃'))
            (c := (b₂, b₃)) (d := (b₂', b₃')) (v₁ ⊗ₜ[k] w₁) (v₂ ⊗ₜ[k] w₂))
    rw [hL2, hR2, zsmul_tmul_local, tmul_zsmul_local, map_zsmul, map_zsmul,
      TensorProduct.assoc_tmul, smul_smul, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : hc₁ * (ha₂ + hb₂) + hb₁ * ha₂ = (hb₁ + hc₁) * ha₂ + hc₁ * hb₂ := by ring
    rw [hexp]

set_option maxHeartbeats 1200000 in
-- Three-fold tensor equivalence manipulation for inverse monoidal associator.
/-- The inverse associator `A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C` as a strict monoidal dg isomorphism. -/
def assocInv (A B C : StrictMonoidalDGCat k) :
    StrictMonoidalMap (A.tensor (B.tensor C)) ((A.tensor B).tensor C) where
  functor := DGCat.tensorAssocInvFunctor A.cat B.cat C.cat
  mapUnitObj := rfl
  mapMulObj _ _ := rfl
  mapMulHom a a' b b' f g := by
    rcases a with ⟨a₁, a₂, a₃⟩; rcases a' with ⟨a₁', a₂', a₃'⟩
    rcases b with ⟨b₁, b₂, b₃⟩; rcases b' with ⟨b₁', b₂', b₃'⟩
    let ass := assoc A B C
    let e₁ := TensorProduct.assoc k (A.cat.Hom a₁ a₁').V (B.cat.Hom a₂ a₂').V (C.cat.Hom a₃ a₃').V
    let e₂ := TensorProduct.assoc k (A.cat.Hom b₁ b₁').V (B.cat.Hom b₂ b₂').V (C.cat.Hom b₃ b₃').V
    let e₃ := TensorProduct.assoc k
      (A.cat.Hom (A.mul.obj (a₁, b₁)) (A.mul.obj (a₁', b₁'))).V
      (B.cat.Hom (B.mul.obj (a₂, b₂)) (B.mul.obj (a₂', b₂'))).V
      (C.cat.Hom (C.mul.obj (a₃, b₃)) (C.mul.obj (a₃', b₃'))).V
    have h := ass.mapMulHom ((a₁, a₂), a₃) ((a₁', a₂'), a₃')
      ((b₁, b₂), b₃) ((b₁', b₂'), b₃') (e₁.symm f) (e₂.symm g)
    change e₃ ((StrictMonoidalDGCat.tensorMul (A.tensor B) C).onTensor
        (a := ((a₁, a₂), a₃)) (b := ((a₁', a₂'), a₃'))
        (c := ((b₁, b₂), b₃)) (d := ((b₁', b₂'), b₃')) (e₁.symm f) (e₂.symm g)) =
      (StrictMonoidalDGCat.tensorMul A (B.tensor C)).onTensor
        (a := (a₁, (a₂, a₃))) (b := (a₁', (a₂', a₃')))
        (c := (b₁, (b₂, b₃))) (d := (b₁', (b₂', b₃'))) (e₁ (e₁.symm f)) (e₂ (e₂.symm g)) at h
    rw [e₁.apply_symm_apply, e₂.apply_symm_apply] at h
    change e₃.symm ((StrictMonoidalDGCat.tensorMul A (B.tensor C)).onTensor
        (a := (a₁, (a₂, a₃))) (b := (a₁', (a₂', a₃')))
        (c := (b₁, (b₂, b₃))) (d := (b₁', (b₂', b₃'))) f g) =
      (StrictMonoidalDGCat.tensorMul (A.tensor B) C).onTensor
        (a := ((a₁, a₂), a₃)) (b := ((a₁', a₂'), a₃'))
        (c := ((b₁, b₂), b₃)) (d := ((b₁', b₂'), b₃')) (e₁.symm f) (e₂.symm g)
    exact e₃.injective ((e₃.apply_symm_apply _).trans h.symm)

/-- `assoc` and `assocInv` are strict mutual inverses. -/
theorem assoc_inv (A B C : StrictMonoidalDGCat k) :
    (assoc A B C).comp (assocInv A B C) = id (A.tensor (B.tensor C)) := by
  refine ext (DGFunctor.eq_of_cast _ _ (fun ⟨_, _, _⟩ => rfl) fun a b u => ?_)
  exact (TensorProduct.assoc k _ _ _).apply_symm_apply u

/-- `assocInv` and `assoc` are strict mutual inverses. -/
theorem assocInv_assoc (A B C : StrictMonoidalDGCat k) :
    (assocInv A B C).comp (assoc A B C) = id ((A.tensor B).tensor C) := by
  refine ext (DGFunctor.eq_of_cast _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) fun a b u => ?_)
  exact (TensorProduct.assoc k _ _ _).symm_apply_apply u

set_option maxHeartbeats 1200000 in
-- Four-factor tensor product sign comparison for external tensor of strict monoidal functors.
/-- External tensor product of two strict monoidal dg functors. -/
def tensor {A A' B B' : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A A') (G : StrictMonoidalMap B B') :
    StrictMonoidalMap (A.tensor B) (A'.tensor B') where
  functor := F.functor.tensor G.functor
  mapUnitObj := Prod.ext F.mapUnitObj G.mapUnitObj
  mapMulObj a b := Prod.ext (F.mapMulObj a.1 b.1) (G.mapMulObj a.2 b.2)
  mapMulHom a a' b b' f g := by
    rcases a with ⟨a₁, a₂⟩; rcases a' with ⟨a₁', a₂'⟩
    rcases b with ⟨b₁, b₂⟩; rcases b' with ⟨b₁', b₂'⟩
    let U := A.cat.Hom a₁ a₁'
    let V := B.cat.Hom a₂ a₂'
    let W := A.cat.Hom b₁ b₁'
    let J := B.cat.Hom b₂ b₂'
    let e := (A'.cat.tensor B'.cat).castHom
      (a := (F.functor.obj (A.mul.obj (a₁, b₁)), G.functor.obj (B.mul.obj (a₂, b₂))))
      (a' := (A'.mul.obj (F.functor.obj a₁, F.functor.obj b₁),
        B'.mul.obj (G.functor.obj a₂, G.functor.obj b₂)))
      (b := (F.functor.obj (A.mul.obj (a₁', b₁')), G.functor.obj (B.mul.obj (a₂', b₂'))))
      (b' := (A'.mul.obj (F.functor.obj a₁', F.functor.obj b₁'),
        B'.mul.obj (G.functor.obj a₂', G.functor.obj b₂')))
      (Prod.ext (F.mapMulObj a₁ b₁) (G.mapMulObj a₂ b₂))
      (Prod.ext (F.mapMulObj a₁' b₁') (G.mapMulObj a₂' b₂'))
    let lhs := e.f ∘ₗ ((F.functor.tensor G.functor).map
      ((StrictMonoidalDGCat.tensorMul A B).obj ((a₁, a₂), (b₁, b₂)))
      ((StrictMonoidalDGCat.tensorMul A B).obj ((a₁', a₂'), (b₁', b₂')))).f ∘ₗ
      ((StrictMonoidalDGCat.tensorMul A B).map ((a₁, a₂), (b₁, b₂)) ((a₁', a₂'), (b₁', b₂'))).f
    let rhs := ((StrictMonoidalDGCat.tensorMul A' B').map
      ((F.functor.obj a₁, G.functor.obj a₂), (F.functor.obj b₁, G.functor.obj b₂))
      ((F.functor.obj a₁', G.functor.obj a₂'), (F.functor.obj b₁', G.functor.obj b₂'))).f ∘ₗ
      TensorProduct.map ((F.functor.tensor G.functor).map (a₁, a₂) (a₁', a₂')).f
        ((F.functor.tensor G.functor).map (b₁, b₂) (b₁', b₂')).f
    suffices h : lhs = rhs from LinearMap.congr_fun h (f ⊗ₜ[k] g)
    refine GComplex.tensor_hom_ext₂ U V W J
      fun ha qa hb qb hc qc hd qd u v w j _ hv hw _ => ?_
    change e.f (((F.functor.tensor G.functor).map
          (A.mul.obj (a₁, b₁), B.mul.obj (a₂, b₂))
          (A.mul.obj (a₁', b₁'), B.mul.obj (a₂', b₂'))).f
        ((StrictMonoidalDGCat.tensorMul A B).onTensor
          (a := (a₁, a₂)) (b := (a₁', a₂')) (c := (b₁, b₂)) (d := (b₁', b₂'))
          (u ⊗ₜ[k] v) (w ⊗ₜ[k] j))) =
      (StrictMonoidalDGCat.tensorMul A' B').onTensor
        (a := (F.functor.obj a₁, G.functor.obj a₂))
        (b := (F.functor.obj a₁', G.functor.obj a₂'))
        (c := (F.functor.obj b₁, G.functor.obj b₂))
        (d := (F.functor.obj b₁', G.functor.obj b₂'))
        ((F.functor.map a₁ a₁').f u ⊗ₜ[k] (G.functor.map a₂ a₂').f v)
        ((F.functor.map b₁ b₁').f w ⊗ₜ[k] (G.functor.map b₂ b₂').f j)
    rw [StrictMonoidalDGCat.tensorMul_tmul A B u j hv hw, map_zsmul, map_zsmul]
    rw [StrictMonoidalDGCat.tensorMul_tmul A' B'
      ((F.functor.map a₁ a₁').f u) ((G.functor.map b₂ b₂').f j)
      ((G.functor.map a₂ a₂').deg_le _ _ hv) ((F.functor.map b₁ b₁').deg_le _ _ hw)]
    refine congrArg ((Int.negOnePow (hb * hc) : ℤ) • ·) ?_
    exact (DGCat.tensor_castHom_tmul A'.cat B'.cat (F.mapMulObj a₁ b₁) (F.mapMulObj a₁' b₁')
      (G.mapMulObj a₂ b₂) (G.mapMulObj a₂' b₂') _ _).trans
      (congrArg₂ (fun x y => x ⊗ₜ[k] y)
        (F.mapMulHom a₁ a₁' b₁ b₁' u w) (G.mapMulHom a₂ a₂' b₂ b₂' v j))

/-- Tensor product of identity monoidal maps is the identity. -/
theorem tensor_id (A B : StrictMonoidalDGCat k) :
    (id A).tensor (id B) = id (A.tensor B) := by
  refine ext (DGFunctor.eq_of_cast _ _ (fun ⟨_, _⟩ => rfl) fun a b u => ?_)
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  suffices h : (((id A).tensor (id B)).functor.map (a₁, a₂) (b₁, b₂)).f =
      ((id (A.tensor B)).functor.map (a₁, a₂) (b₁, b₂)).f from LinearMap.congr_fun h u
  exact TensorProduct.ext' fun _ _ => rfl

/-- Tensor product of strict monoidal maps respects composition. -/
theorem tensor_comp {A A' A'' B B' B'' : StrictMonoidalDGCat k}
    (F₂ : StrictMonoidalMap A' A'') (F₁ : StrictMonoidalMap A A')
    (G₂ : StrictMonoidalMap B' B'') (G₁ : StrictMonoidalMap B B') :
    (F₂.comp F₁).tensor (G₂.comp G₁) = (F₂.tensor G₂).comp (F₁.tensor G₁) := by
  refine ext (DGFunctor.eq_of_cast _ _ (fun ⟨_, _⟩ => rfl) fun a b u => ?_)
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  suffices h : (((F₂.comp F₁).tensor (G₂.comp G₁)).functor.map (a₁, a₂) (b₁, b₂)).f =
      (((F₂.tensor G₂).comp (F₁.tensor G₁)).functor.map (a₁, a₂) (b₁, b₂)).f from
    LinearMap.congr_fun h u
  exact TensorProduct.ext' fun _ _ => rfl

end StrictMonoidalMap

/-! ## Section 2: Restriction and pushforward of seam families and `relTensor` -/

private theorem rightFamily_act_castBand {B : DGBicat k} (R : B.RightFamily)
    {p q : B.Conf} (x x' : (R.Cat p).Obj) {a a' b b' : (B.Cat p q).Obj}
    (ea : a = a') (eb : b = b') (m : ((R.Cat p).Hom x x').V) (f : ((B.Cat p q).Hom a b).V) :
    ((R.Cat q).castHom (congrArg (fun u => (R.act p q).obj (x, u)) ea)
      (congrArg (fun u => (R.act p q).obj (x', u)) eb)).f
        ((R.act p q).onTensor m f) =
      (R.act p q).onTensor m (((B.Cat p q).castHom ea eb).f f) := by
  subst ea; subst eb; rfl

private theorem leftFamily_act_castBand {B : DGBicat k} (L : B.LeftFamily)
    {p q : B.Conf} {a a' b b' : (B.Cat p q).Obj} (y y' : (L.Cat q).Obj)
    (ea : a = a') (eb : b = b') (f : ((B.Cat p q).Hom a b).V) (l : ((L.Cat q).Hom y y').V) :
    ((L.Cat p).castHom (congrArg (fun u => (L.act p q).obj (u, y)) ea)
      (congrArg (fun u => (L.act p q).obj (u, y')) eb)).f
        ((L.act p q).onTensor f l) =
      (L.act p q).onTensor (((B.Cat p q).castHom ea eb).f f) l := by
  subst ea; subst eb; rfl

/-- Restrict a strict right module family along a `StrictBicatMap`. -/
def restrictRightFamily {A B : DGBicat k} (R : B.RightFamily) (F : StrictBicatMap A B) :
    A.RightFamily where
  Cat p := R.Cat (F.conf p)
  act p q := (R.act (F.conf p) (F.conf q)).compFunctor
    ((DGFunctor.id (R.Cat (F.conf p))).tensor (F.map p q))
  act_id {p} x :=
    (congrArg (fun u => (R.act (F.conf p) (F.conf p)).obj (x, u)) (F.mapIdObj p)).trans
      (R.act_id x)
  act_assoc {p q r} x a b :=
    (R.act_assoc x ((F.map p q).obj a) ((F.map q r).obj b)).trans
      (congrArg (fun u => (R.act (F.conf p) (F.conf r)).obj (x, u)) (F.mapMulObj a b).symm)
  act_id_hom {p} x x' m := by
    let C := R.Cat (F.conf p)
    let e₁ := congrArg (fun u => (R.act (F.conf p) (F.conf p)).obj (x, u)) (F.mapIdObj p)
    let e₁' := congrArg (fun u => (R.act (F.conf p) (F.conf p)).obj (x', u)) (F.mapIdObj p)
    have hcomp := C.castHom_comp e₁ (R.act_id x) e₁' (R.act_id x')
    change (C.castHom (e₁.trans (R.act_id x)) (e₁'.trans (R.act_id x'))).f
      ((R.act (F.conf p) (F.conf p)).onTensor m ((F.map p p).map _ _ |>.f ((A.Cat p p).id _))) = m
    rw [← LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)]
    change (C.castHom (R.act_id x) (R.act_id x')).f ((C.castHom e₁ e₁').f
      ((R.act (F.conf p) (F.conf p)).onTensor m
        (((F.map p p).map (A.idObj p) (A.idObj p)).f ((A.Cat p p).id (A.idObj p))))) = m
    rw [rightFamily_act_castBand R x x' (F.mapIdObj p) (F.mapIdObj p),
      (F.map p p).map_id, (B.Cat (F.conf p) (F.conf p)).castHom_id_obj (F.mapIdObj p)]
    exact R.act_id_hom x x' m
  act_assoc_hom {p q r} x x' a a' b b' m f g := by
    let C := R.Cat (F.conf r)
    let e₁ := R.act_assoc x ((F.map p q).obj a) ((F.map q r).obj b)
    let e₁' := R.act_assoc x' ((F.map p q).obj a') ((F.map q r).obj b')
    let e₂ := congrArg (fun u => (R.act (F.conf p) (F.conf r)).obj (x, u)) (F.mapMulObj a b).symm
    let e₂' := congrArg (fun u => (R.act (F.conf p) (F.conf r)).obj (x', u))
      (F.mapMulObj a' b').symm
    have hcomp := C.castHom_comp e₁ e₂ e₁' e₂'
    change (C.castHom (e₁.trans e₂) (e₁'.trans e₂')).f
      ((R.act (F.conf q) (F.conf r)).onTensor
        ((R.act (F.conf p) (F.conf q)).onTensor m ((F.map p q).map a a' |>.f f))
        ((F.map q r).map b b' |>.f g)) =
      (R.act (F.conf p) (F.conf r)).onTensor m
        (((F.map p r).map _ _).f (((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g)))
    rw [← LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)]
    change (C.castHom e₂ e₂').f ((C.castHom e₁ e₁').f
      (((R.act (F.conf q) (F.conf r)).map _ _).f
        (((R.act (F.conf p) (F.conf q)).map _ _).f (m ⊗ₜ[k] ((F.map p q).map a a').f f) ⊗ₜ[k]
          ((F.map q r).map b b').f g))) = _
    rw [R.act_assoc_hom x x' _ _ _ _ m _ _,
      rightFamily_act_castBand R x x' (F.mapMulObj a b).symm (F.mapMulObj a' b').symm,
      ← F.mapMulHom a a' b b' f g, castHom_cancel]

/-- Restrict a strict left module family along a `StrictBicatMap`. -/
def restrictLeftFamily {A B : DGBicat k} (L : B.LeftFamily) (F : StrictBicatMap A B) :
    A.LeftFamily where
  Cat p := L.Cat (F.conf p)
  act p q := (L.act (F.conf p) (F.conf q)).compFunctor
    ((F.map p q).tensor (DGFunctor.id (L.Cat (F.conf q))))
  id_act {p} y :=
    (congrArg (fun u => (L.act (F.conf p) (F.conf p)).obj (u, y)) (F.mapIdObj p)).trans
      (L.id_act y)
  act_assoc {p q r} a b y :=
    (L.act_assoc ((F.map p q).obj a) ((F.map q r).obj b) y).trans
      (congrArg (fun u => (L.act (F.conf p) (F.conf r)).obj (u, y)) (F.mapMulObj a b).symm)
  id_act_hom {p} y y' l := by
    let C := L.Cat (F.conf p)
    let e₁ := congrArg (fun u => (L.act (F.conf p) (F.conf p)).obj (u, y)) (F.mapIdObj p)
    let e₁' := congrArg (fun u => (L.act (F.conf p) (F.conf p)).obj (u, y')) (F.mapIdObj p)
    have hcomp := C.castHom_comp e₁ (L.id_act y) e₁' (L.id_act y')
    change (C.castHom (e₁.trans (L.id_act y)) (e₁'.trans (L.id_act y'))).f
      ((L.act (F.conf p) (F.conf p)).onTensor ((F.map p p).map _ _ |>.f ((A.Cat p p).id _)) l) = l
    rw [← LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)]
    change (C.castHom (L.id_act y) (L.id_act y')).f ((C.castHom e₁ e₁').f
      ((L.act (F.conf p) (F.conf p)).onTensor
        (((F.map p p).map (A.idObj p) (A.idObj p)).f ((A.Cat p p).id (A.idObj p))) l)) = l
    rw [leftFamily_act_castBand L y y' (F.mapIdObj p) (F.mapIdObj p),
      (F.map p p).map_id, (B.Cat (F.conf p) (F.conf p)).castHom_id_obj (F.mapIdObj p)]
    exact L.id_act_hom y y' l
  act_assoc_hom {p q r} a a' b b' y y' f g l := by
    let C := L.Cat (F.conf p)
    let e₁ := L.act_assoc ((F.map p q).obj a) ((F.map q r).obj b) y
    let e₁' := L.act_assoc ((F.map p q).obj a') ((F.map q r).obj b') y'
    let e₂ := congrArg (fun u => (L.act (F.conf p) (F.conf r)).obj (u, y)) (F.mapMulObj a b).symm
    let e₂' := congrArg (fun u => (L.act (F.conf p) (F.conf r)).obj (u, y'))
      (F.mapMulObj a' b').symm
    have hcomp := C.castHom_comp e₁ e₂ e₁' e₂'
    change (C.castHom (e₁.trans e₂) (e₁'.trans e₂')).f
      ((L.act (F.conf p) (F.conf q)).onTensor ((F.map p q).map a a' |>.f f)
        ((L.act (F.conf q) (F.conf r)).onTensor ((F.map q r).map b b' |>.f g) l)) =
      (L.act (F.conf p) (F.conf r)).onTensor
        (((F.map p r).map _ _).f (((A.hcomp p q r).map (a, b) (a', b')).f (f ⊗ₜ[k] g))) l
    rw [← LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)]
    change (C.castHom e₂ e₂').f ((C.castHom e₁ e₁').f
      (((L.act (F.conf p) (F.conf q)).map _ _).f
        (((F.map p q).map a a').f f ⊗ₜ[k]
          ((L.act (F.conf q) (F.conf r)).map _ _).f (((F.map q r).map b b').f g ⊗ₜ[k] l)))) = _
    rw [L.act_assoc_hom _ _ _ _ y y' _ _ l,
      leftFamily_act_castBand L y y' (F.mapMulObj a b).symm (F.mapMulObj a' b').symm,
      ← F.mapMulHom a a' b b' f g, castHom_cancel]

/-- The right-module identification `(restrictRightFamily R F).homModule = F.restrictRight`. -/
def restrictRightHomMap {A B : DGBicat k} (R : B.RightFamily) (F : StrictBicatMap A B)
    {p q : A.Conf} (x : (R.Cat (F.conf p)).Obj) (x' : (R.Cat (F.conf q)).Obj) :
    ((restrictRightFamily R F).homModule x x').Hom
      ((F.map p q).restrictRight (R.homModule x x')) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- The left-module identification `(restrictLeftFamily L F).homModule = F.restrictLeft`. -/
def restrictLeftHomMap {A B : DGBicat k} (L : B.LeftFamily) (F : StrictBicatMap A B)
    {p q : A.Conf} (y : (L.Cat (F.conf p)).Obj) (y' : (L.Cat (F.conf q)).Obj) :
    ((restrictLeftFamily L F).homModule y y').Hom
      ((F.map p q).restrictLeft (L.homModule y y')) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Pushforward of relative Hom complexes along a `StrictBicatMap`. -/
def pushRelTensorHom {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F)) :
    GComplex.Hom
      (relTensorHom (restrictRightFamily R F) (restrictLeftFamily L F) x y)
      (relTensorHom R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩) :=
  (F.map x.1 y.1).pushBarTensor
    (restrictRightHomMap R F x.2.1 y.2.1) (restrictLeftHomMap L F x.2.2 y.2.2)

/-- Length-zero formula for relative Hom pushforward along a `StrictBicatMap`. -/
theorem pushRelTensorHom_insert {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F))
    (a : (A.Cat x.1 y.1).Obj)
    (m : (((restrictRightFamily R F).homModule x.2.1 y.2.1).obj a).V)
    (l : (((restrictLeftFamily L F).homModule x.2.2 y.2.2).obj a).V) :
    (pushRelTensorHom F R L x y).f ((relTensorInsert _ _ x y a).f (m ⊗ₜ[k] l)) =
      (relTensorInsert R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩ ((F.map x.1 y.1).obj a)).f
        (m ⊗ₜ[k] l) :=
  (F.map x.1 y.1).pushBarTensor_pair
    (restrictRightHomMap R F x.2.1 y.2.1) (restrictLeftHomMap L F x.2.2 y.2.2) a m l

private theorem barPair_castObj {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    {a b : C.Obj} (e : a = b) (m : (M.obj a).V) (l : (L.obj a).V) :
    (barPair M L a).f (m ⊗ₜ[k] l) =
      (barPair M L b).f
        (cast (congrArg (fun c => (M.obj c).V) e) m ⊗ₜ[k]
          cast (congrArg (fun c => (L.obj c).V) e) l) := by
  subst e; rfl

private theorem castHom_eq_cast_src {C : DGCat k} {a b c : C.Obj} (e : a = b)
    (f : (C.Hom a c).V) :
    (C.castHom e (rfl : c = c)).f f = cast (congrArg (fun x => (C.Hom x c).V) e) f := by
  subst e; rfl

private theorem castHom_eq_cast_tgt {C : DGCat k} {a b c : C.Obj} (e : b = c)
    (f : (C.Hom a b).V) :
    (C.castHom (rfl : a = a) e).f f = cast (congrArg (fun x => (C.Hom a x).V) e) f := by
  subst e; rfl

/-- `pushRelTensorHom` preserves the length-zero relative identity unit. -/
theorem pushRelTensorHom_unit {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily)
    (x : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F)) :
    (pushRelTensorHom F R L x x).f (relTensorUnit _ _ x) =
      relTensorUnit R L ⟨F.conf x.1, x.2⟩ := by
  unfold relTensorUnit
  rw [pushRelTensorHom_insert]
  refine (barPair_castObj (R.homModule x.2.1 x.2.1) (L.homModule x.2.2 x.2.2)
    (F.mapIdObj x.1) _ _).trans ?_
  congr 1
  refine congrArg₂ (fun u v => u ⊗ₜ[k] v) ?_ ?_
  · let e₁ := congrArg (fun u => (R.act (F.conf x.1) (F.conf x.1)).obj (x.2.1, u))
      (F.mapIdObj x.1)
    rw [← castHom_eq_cast_src e₁]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((R.Cat (F.conf x.1)).castHom_comp (e₁.trans (R.act_id x.2.1)).symm e₁ rfl rfl)) _
  · let e₂ := congrArg (fun u => (L.act (F.conf x.1) (F.conf x.1)).obj (u, x.2.2))
      (F.mapIdObj x.1)
    rw [← castHom_eq_cast_tgt e₂]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((L.Cat (F.conf x.1)).castHom_comp rfl rfl (e₂.trans (L.id_act x.2.2)).symm e₂)) _

/-- `pushRelTensorHom` commutes strictly with horizontal relative stacking on all bar lengths. -/
theorem pushRelTensorHom_stack {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily)
    (x y z : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F))
    (u : (relTensorHom _ _ x y).V) (v : (relTensorHom _ _ y z).V) :
    (pushRelTensorHom F R L x z).f ((relTensorStack _ _ x y z).f (u ⊗ₜ[k] v)) =
      (relTensorStack R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩ ⟨F.conf z.1, z.2⟩).f
        ((pushRelTensorHom F R L x y).f u ⊗ₜ[k] (pushRelTensorHom F R L y z).f v) := by
  let R' := restrictRightFamily R F
  let L' := restrictLeftFamily L F
  let M₁ := R'.homModule x.2.1 y.2.1
  let M₂ := R'.homModule y.2.1 z.2.1
  let N₁ := L'.homModule x.2.2 y.2.2
  let N₂ := L'.homModule y.2.2 z.2.2
  let φ₁ := restrictRightHomMap R F x.2.1 y.2.1
  let φ₂ := restrictRightHomMap R F y.2.1 z.2.1
  let φ₃ := restrictRightHomMap R F x.2.1 z.2.1
  let ψ₁ := restrictLeftHomMap L F x.2.2 y.2.2
  let ψ₂ := restrictLeftHomMap L F y.2.2 z.2.2
  let ψ₃ := restrictLeftHomMap L F x.2.2 z.2.2
  let sh := (barTensorShuffle M₁ M₂ N₁ N₂).f (u ⊗ₜ[k] v)
  have hnat := barTensorShuffle_natural (F.map x.1 y.1) (F.map y.1 z.1) φ₁ φ₂ ψ₁ ψ₂ u v
  change (pushRelTensorHom F R L x z).f
      (((A.hcomp x.1 y.1 z.1).pushBarTensor
        (R'.composeModule x.2.1 y.2.1 z.2.1) (L'.composeModule x.2.2 y.2.2 z.2.2)).f sh) =
    ((B.hcomp (F.conf x.1) (F.conf y.1) (F.conf z.1)).pushBarTensor
      (R.composeModule x.2.1 y.2.1 z.2.1) (L.composeModule x.2.2 y.2.2 z.2.2)).f
        ((barTensorShuffle (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
          (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2)).f
            (((F.map x.1 y.1).pushBarTensor φ₁ ψ₁).f u ⊗ₜ[k]
              ((F.map y.1 z.1).pushBarTensor φ₂ ψ₂).f v))
  rw [← hnat]
  refine (DGFunctor.pushBarTensor_comp (A.hcomp x.1 y.1 z.1) (F.map x.1 z.1)
    (R'.composeModule x.2.1 y.2.1 z.2.1) φ₃ (L'.composeModule x.2.2 y.2.2 z.2.2) ψ₃ sh).trans ?_
  refine Eq.trans ?_ (DGFunctor.pushBarTensor_comp
    ((F.map x.1 y.1).tensor (F.map y.1 z.1)) (B.hcomp (F.conf x.1) (F.conf y.1) (F.conf z.1))
    (φ₁.boxtimes (F.map x.1 y.1) (F.map y.1 z.1) φ₂) (R.composeModule x.2.1 y.2.1 z.2.1)
    (ψ₁.boxtimes (F.map x.1 y.1) (F.map y.1 z.1) ψ₂) (L.composeModule x.2.2 y.2.2 z.2.2) sh).symm
  refine pushBarTensor_eq_of_components
    ((F.map x.1 z.1).compFunctor (A.hcomp x.1 y.1 z.1))
    ((B.hcomp (F.conf x.1) (F.conf y.1) (F.conf z.1)).compFunctor
      ((F.map x.1 y.1).tensor (F.map y.1 z.1)))
    (F.hcompFunctor_comm x.1 y.1 z.1)
    (M₁.boxtimes M₂) (R.homModule x.2.1 z.2.1)
    (N₁.boxtimes N₂) (L.homModule x.2.2 z.2.2) _ _ _ _ ?_ ?_ sh
  · rintro ⟨a, b⟩ m
    let e := congrArg (fun c => (R.act (F.conf x.1) (F.conf z.1)).obj (x.2.1, c)) (F.mapMulObj a b)
    rw [← castHom_eq_cast_src e]
    change ((R.Cat (F.conf z.1)).castHom e rfl).f
        ((R'.composeCoefficients x.2.1 y.2.1 z.2.1 a b).f m) =
      (R.composeCoefficients x.2.1 y.2.1 z.2.1 ((F.map x.1 y.1).obj a) ((F.map y.1 z.1).obj b)).f
        (TensorProduct.map LinearMap.id LinearMap.id m)
    rw [TensorProduct.map_id, LinearMap.id_apply]
    have hw : R'.whisker ((R'.act x.1 y.1).obj (x.2.1, a)) y.2.1 b =
        R.whisker ((R.act (F.conf x.1) (F.conf y.1)).obj (x.2.1, (F.map x.1 y.1).obj a))
          y.2.1 ((F.map y.1 z.1).obj b) := by
      refine GComplex.Hom.ext (LinearMap.ext fun v => ?_)
      change (R.act (F.conf y.1) (F.conf z.1)).onTensor v
        (((F.map y.1 z.1).map b b).f ((A.Cat y.1 z.1).id b)) =
        (R.act (F.conf y.1) (F.conf z.1)).onTensor v
          ((B.Cat (F.conf y.1) (F.conf z.1)).id ((F.map y.1 z.1).obj b))
      rw [(F.map y.1 z.1).map_id]
    unfold RightFamily.composeCoefficients
    dsimp only
    rw [hw]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((R.Cat (F.conf z.1)).castHom_comp
        ((R.act_assoc x.2.1 ((F.map x.1 y.1).obj a) ((F.map y.1 z.1).obj b)).trans e.symm)
        e rfl rfl)) _
  · rintro ⟨a, b⟩ l
    let e := congrArg (fun c => (L.act (F.conf x.1) (F.conf z.1)).obj (c, z.2.2)) (F.mapMulObj a b)
    rw [← castHom_eq_cast_tgt e]
    change ((L.Cat (F.conf x.1)).castHom rfl e).f
        ((L'.composeCoefficients x.2.2 y.2.2 z.2.2 a b).f l) =
      (L.composeCoefficients x.2.2 y.2.2 z.2.2 ((F.map x.1 y.1).obj a) ((F.map y.1 z.1).obj b)).f
        (TensorProduct.map LinearMap.id LinearMap.id l)
    rw [TensorProduct.map_id, LinearMap.id_apply]
    have hw : L'.whisker a y.2.2 ((L'.act y.1 z.1).obj (b, z.2.2)) =
        L.whisker ((F.map x.1 y.1).obj a) y.2.2
          ((L.act (F.conf y.1) (F.conf z.1)).obj ((F.map y.1 z.1).obj b, z.2.2)) := by
      refine GComplex.Hom.ext (LinearMap.ext fun v => ?_)
      change (L.act (F.conf x.1) (F.conf y.1)).onTensor
        (((F.map x.1 y.1).map a a).f ((A.Cat x.1 y.1).id a)) v =
        (L.act (F.conf x.1) (F.conf y.1)).onTensor
          ((B.Cat (F.conf x.1) (F.conf y.1)).id ((F.map x.1 y.1).obj a)) v
      rw [(F.map x.1 y.1).map_id]
    unfold LeftFamily.composeCoefficients
    dsimp only
    rw [hw]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((L.Cat (F.conf x.1)).castHom_comp rfl rfl
        ((L.act_assoc ((F.map x.1 y.1).obj a) ((F.map y.1 z.1).obj b) z.2.2).trans e.symm) e)) _

/-- Strict dg functor pushing forward the relative gluing dg category along a
`StrictBicatMap` (F l.254–266, 562–576). -/
def pushRelTensor {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily) :
    DGFunctor
      (DGBicat.relTensor (restrictRightFamily R F) (restrictLeftFamily L F))
      (DGBicat.relTensor R L) where
  obj x := ⟨F.conf x.1, x.2⟩
  map := pushRelTensorHom F R L
  map_id := pushRelTensorHom_unit F R L
  map_comp x y z u v := by
    let p₁ := pushRelTensorHom F R L x y
    let p₂ := pushRelTensorHom F R L y z
    let p₃ := pushRelTensorHom F R L x z
    change p₃.f ((relTensorStack _ _ x y z).f (GComplex.koszul _ _ (v ⊗ₜ[k] u))) =
      (relTensorStack R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩ ⟨F.conf z.1, z.2⟩).f
        (GComplex.koszul _ _ (p₂.f v ⊗ₜ[k] p₁.f u))
    have hkos : GComplex.koszul _ _ (p₂.f v ⊗ₜ[k] p₁.f u) =
        (TensorProduct.map p₁.f p₂.f) (GComplex.koszul _ _ (v ⊗ₜ[k] u)) :=
      LinearMap.congr_fun (GComplex.koszul_natural p₂ p₁) (v ⊗ₜ[k] u)
    rw [hkos]
    have hst : p₃.f ∘ₗ (relTensorStack _ _ x y z).f =
        (relTensorStack R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩ ⟨F.conf z.1, z.2⟩).f ∘ₗ
          TensorProduct.map p₁.f p₂.f :=
      TensorProduct.ext' (pushRelTensorHom_stack F R L x y z)
    exact LinearMap.congr_fun hst (GComplex.koszul _ _ (v ⊗ₜ[k] u))

/-- Pushing forward along a composite `StrictBicatMap` equals composing the pushforwards. -/
theorem pushRelTensorHom_comp {A B C : DGBicat k}
    (G : StrictBicatMap B C) (F : StrictBicatMap A B)
    (R : C.RightFamily) (L : C.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R (G.comp F)) (restrictLeftFamily L (G.comp F)))
    (z : (relTensorHom _ _ x y).V) :
    (pushRelTensorHom (G.comp F) R L x y).f z =
      (pushRelTensorHom G R L ⟨F.conf x.1, x.2⟩ ⟨F.conf y.1, y.2⟩).f
        ((pushRelTensorHom F (restrictRightFamily R G) (restrictLeftFamily L G) x y).f z) :=
  (DGFunctor.pushBarTensor_comp (F.map x.1 y.1) (G.map (F.conf x.1) (F.conf y.1))
    (restrictRightHomMap (restrictRightFamily R G) F x.2.1 y.2.1)
    (restrictRightHomMap R G x.2.1 y.2.1)
    (restrictLeftHomMap (restrictLeftFamily L G) F x.2.2 y.2.2)
    (restrictLeftHomMap L G x.2.2 y.2.2) z).symm

/-- Pushing forward along the identity `StrictBicatMap` is the identity on every Hom complex. -/
theorem pushRelTensorHom_id {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R (StrictBicatMap.id A))
      (restrictLeftFamily L (StrictBicatMap.id A)))
    (z : (relTensorHom _ _ x y).V) :
    (pushRelTensorHom (StrictBicatMap.id A) R L x y).f z = z :=
  DGFunctor.pushBarTensor_id (R.homModule x.2.1 y.2.1) (L.homModule x.2.2 y.2.2) z

private def castComplex {α : Type} (P : α → GComplex k) {a b : α} (e : a = b) :
    GComplex.Hom (P a) (P b) := by
  subst e
  exact GComplex.Hom.id (P a)

private theorem cast_castComplex {α : Type} (P : α → GComplex k) {a b : α} (e : a = b)
    (x : (P b).V) :
    cast (congrArg (fun c => (P c).V) e) ((castComplex P e.symm).f x) = x := by
  subst e; rfl

private theorem rightModule_eq_of_act {C : DGCat k} {M₁ M₂ : C.RightModule}
    (hobj : M₁.obj = M₂.obj)
    (hact : ∀ a b m f,
      cast (congrArg (fun F => (F a).V) hobj) ((M₁.act a b).f (m ⊗ₜ[k] f)) =
        (M₂.act a b).f (cast (congrArg (fun F => (F b).V) hobj) m ⊗ₜ[k] f)) :
    M₁ = M₂ := by
  rcases M₁ with ⟨o₁, a₁, u₁, c₁⟩
  rcases M₂ with ⟨o₂, a₂, u₂, c₂⟩
  dsimp only at hobj hact
  subst hobj
  have ha : a₁ = a₂ := by
    funext x y
    exact GComplex.Hom.ext (TensorProduct.ext' fun m f => hact x y m f)
  subst ha
  rfl

private theorem leftModule_eq_of_act {C : DGCat k} {L₁ L₂ : C.LeftModule}
    (hobj : L₁.obj = L₂.obj)
    (hact : ∀ a b f l,
      cast (congrArg (fun F => (F b).V) hobj) ((L₁.act a b).f (f ⊗ₜ[k] l)) =
        (L₂.act a b).f (f ⊗ₜ[k] cast (congrArg (fun F => (F a).V) hobj) l)) :
    L₁ = L₂ := by
  rcases L₁ with ⟨o₁, a₁, u₁, c₁⟩
  rcases L₂ with ⟨o₂, a₂, u₂, c₂⟩
  dsimp only at hobj hact
  subst hobj
  have ha : a₁ = a₂ := by
    funext x y
    exact GComplex.Hom.ext (TensorProduct.ext' fun f l => hact x y f l)
  subst ha
  rfl

private theorem rightModule_eq_restrict {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) (R : B.toDGBicat.RightFamily)
    (x y : (R.Cat PUnit.unit).Obj) :
    (restrictRightFamily R F.toBicatMap).homModule (p := PUnit.unit) (q := PUnit.unit) x y =
      F.functor.restrictRight (R.homModule (p := PUnit.unit) (q := PUnit.unit) x y) :=
  rightModule_eq_of_act rfl fun _ _ _ _ => rfl

private theorem leftModule_eq_restrict {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) (L : B.toDGBicat.LeftFamily)
    (x y : (L.Cat PUnit.unit).Obj) :
    (restrictLeftFamily L F.toBicatMap).homModule (p := PUnit.unit) (q := PUnit.unit) x y =
      F.functor.restrictLeft (L.homModule (p := PUnit.unit) (q := PUnit.unit) x y) :=
  leftModule_eq_of_act rfl fun _ _ _ _ => rfl

private def rightInvRestrictHom {C D : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D C)
    (hFG : F.compFunctor G = DGFunctor.id D) (M : D.RightModule) :
    M.Hom (G.restrictRight (F.restrictRight M)) where
  app d := castComplex M.obj (congrFun (congrArg DGFunctor.obj hFG) d).symm
  natural a b f m := by
    have hfun : ∀ (H : DGFunctor D D) (e : H = DGFunctor.id D) (m : (M.obj b).V)
        (f : (D.Hom a b).V),
        (castComplex M.obj (congrFun (congrArg DGFunctor.obj e) a).symm).f
          ((M.act a b).f (m ⊗ₜ[k] f)) =
        (M.act (H.obj a) (H.obj b)).f
          ((castComplex M.obj (congrFun (congrArg DGFunctor.obj e) b).symm).f m ⊗ₜ[k]
            (H.map a b).f f) := by
      rintro H rfl m f; rfl
    exact hfun (F.compFunctor G) hFG m f

private def leftInvRestrictHom {C D : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D C)
    (hFG : F.compFunctor G = DGFunctor.id D) (L : D.LeftModule) :
    L.Hom (G.restrictLeft (F.restrictLeft L)) where
  app d := castComplex L.obj (congrFun (congrArg DGFunctor.obj hFG) d).symm
  natural a b f l := by
    have hfun : ∀ (H : DGFunctor D D) (e : H = DGFunctor.id D) (f : (D.Hom a b).V)
        (l : (L.obj a).V),
        (castComplex L.obj (congrFun (congrArg DGFunctor.obj e) b).symm).f
          ((L.act a b).f (f ⊗ₜ[k] l)) =
        (L.act (H.obj a) (H.obj b)).f
          ((H.map a b).f f ⊗ₜ[k]
            (castComplex L.obj (congrFun (congrArg DGFunctor.obj e) a).symm).f l) := by
      rintro H rfl f l; rfl
    exact hfun (F.compFunctor G) hFG f l

private theorem pushBarTensor_bijective_of_inv {C D : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor D C)
    (hGF : G.compFunctor F = DGFunctor.id C) (hFG : F.compFunctor G = DGFunctor.id D)
    {M₀ : C.RightModule} {L₀ : C.LeftModule} (M : D.RightModule) (L : D.LeftModule)
    (hM₀ : M₀ = F.restrictRight M) (hL₀ : L₀ = F.restrictLeft L)
    (φF : M₀.Hom (F.restrictRight M)) (ψF : L₀.Hom (F.restrictLeft L))
    (hφF : ∀ a, HEq (φF.app a) (GComplex.Hom.id (M.obj (F.obj a))))
    (hψF : ∀ a, HEq (ψF.app a) (GComplex.Hom.id (L.obj (F.obj a)))) :
    Function.Bijective (F.pushBarTensor φF ψF).f := by
  subst hM₀; subst hL₀
  have hφ : φF = ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩ := by
    rcases φF with ⟨app, nat⟩
    have h : app = fun _ => GComplex.Hom.id _ := funext fun a => eq_of_heq (hφF a)
    cases h; rfl
  have hψ : ψF = ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩ := by
    rcases ψF with ⟨app, nat⟩
    have h : app = fun _ => GComplex.Hom.id _ := funext fun a => eq_of_heq (hψF a)
    cases h; rfl
  subst hφ; subst hψ
  let φF' : (F.restrictRight M).Hom (F.restrictRight M) :=
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  let ψF' : (F.restrictLeft L).Hom (F.restrictLeft L) :=
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  let φG := rightInvRestrictHom F G hFG M
  let ψG := leftInvRestrictHom F G hFG L
  have hLeft : ∀ z, (G.pushBarTensor φG ψG).f ((F.pushBarTensor φF' ψF').f z) = z := fun z => by
    refine (DGFunctor.pushBarTensor_comp F G φF' φG ψF' ψG z).trans ?_
    refine (pushBarTensor_eq_of_components (G.compFunctor F) (DGFunctor.id C) hGF
      (F.restrictRight M) (F.restrictRight M) (F.restrictLeft L) (F.restrictLeft L)
      (DGFunctor.compRightHom F G φF' φG) (DGFunctor.idRightHom _)
      (DGFunctor.compLeftHom F G ψF' ψG) (DGFunctor.idLeftHom _) ?_ ?_ z).trans
      (DGFunctor.pushBarTensor_id _ _ z)
    · intro a m
      exact cast_castComplex M.obj (congrFun (congrArg DGFunctor.obj hFG) (F.obj a)) m
    · intro a l
      exact cast_castComplex L.obj (congrFun (congrArg DGFunctor.obj hFG) (F.obj a)) l
  have hRight : ∀ w, (F.pushBarTensor φF' ψF').f ((G.pushBarTensor φG ψG).f w) = w := fun w => by
    refine (DGFunctor.pushBarTensor_comp G F φG φF' ψG ψF' w).trans ?_
    refine (pushBarTensor_eq_of_components (F.compFunctor G) (DGFunctor.id D) hFG
      M M L L
      (DGFunctor.compRightHom G F φG φF') (DGFunctor.idRightHom _)
      (DGFunctor.compLeftHom G F ψG ψF') (DGFunctor.idLeftHom _) ?_ ?_ w).trans
      (DGFunctor.pushBarTensor_id _ _ w)
    · intro a m
      exact cast_castComplex M.obj (congrFun (congrArg DGFunctor.obj hFG) a) m
    · intro a l
      exact cast_castComplex L.obj (congrFun (congrArg DGFunctor.obj hFG) a) l
  exact ⟨Function.LeftInverse.injective hLeft, Function.RightInverse.surjective hRight⟩

/-- If `F` and `G` are mutually inverse strict monoidal maps, then `pushRelTensorHom F.toBicatMap`
is bijective and hence a quasi-isomorphism on every relative Hom complex. -/
theorem pushRelTensorHom_bijective_of_monoidalInv {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) (G : StrictMonoidalMap B A)
    (hGF : G.comp F = StrictMonoidalMap.id A) (hFG : F.comp G = StrictMonoidalMap.id B)
    (R : B.toDGBicat.RightFamily) (L : B.toDGBicat.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R F.toBicatMap)
      (restrictLeftFamily L F.toBicatMap)) :
    Function.Bijective (pushRelTensorHom F.toBicatMap R L x y).f :=
  pushBarTensor_bijective_of_inv F.functor G.functor
    (congrArg StrictMonoidalMap.functor hGF) (congrArg StrictMonoidalMap.functor hFG)
    (R.homModule x.2.1 y.2.1) (L.homModule x.2.2 y.2.2)
    (rightModule_eq_restrict F R x.2.1 y.2.1)
    (leftModule_eq_restrict F L x.2.2 y.2.2)
    (restrictRightHomMap R F.toBicatMap x.2.1 y.2.1)
    (restrictLeftHomMap L F.toBicatMap x.2.2 y.2.2)
    (fun _ => HEq.rfl) (fun _ => HEq.rfl)

/-- A strict monoidal isomorphism induces a quasi-isomorphism on every relative Hom complex. -/
theorem pushRelTensorHom_quasiIso_of_monoidalInv {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) (G : StrictMonoidalMap B A)
    (hGF : G.comp F = StrictMonoidalMap.id A) (hFG : F.comp G = StrictMonoidalMap.id B)
    (R : B.toDGBicat.RightFamily) (L : B.toDGBicat.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R F.toBicatMap)
      (restrictLeftFamily L F.toBicatMap)) :
    (pushRelTensorHom F.toBicatMap R L x y).QuasiIso :=
  (pushRelTensorHom F.toBicatMap R L x y).quasiIso_of_bijective
    (pushRelTensorHom_bijective_of_monoidalInv F G hGF hFG R L x y)

/-! ## Section 3: K.10a — `CollarModuleFamily` and multi-collar restriction -/

/-- A strict thickened-surface collar-module family over incoming collar bicategory `A`
and outgoing collar bicategory `B` (Route S K.10a; X l.5729–5741; blueprint F §5.9 item 2).
Specializing `A = B` recovers `DGBicat.BimoduleFamily A`. -/
structure CollarModuleFamily (A B : DGBicat k) where
  /-- Thickened-surface link dg categories indexed by incoming and outgoing boundary
  configurations `(p, q)`. -/
  cat : A.Conf → B.Conf → DGCat k
  /-- Incoming (left) collar action `A(p', p) ⊗ D(Σ)(p, q) → D(Σ)(p', q)`. -/
  actL : ∀ p' p q, DGFunctor ((A.Cat p' p).tensor (cat p q)) (cat p' q)
  /-- Outgoing (right) collar action `D(Σ)(p, q) ⊗ B(q, q') → D(Σ)(p, q')`. -/
  actR : ∀ p q q', DGFunctor ((cat p q).tensor (B.Cat q q')) (cat p q')
  /-- Left unit law on objects. -/
  idActL : ∀ {p q} (x : (cat p q).Obj), (actL p p q).obj (A.idObj p, x) = x
  /-- Right unit law on objects. -/
  actRId : ∀ {p q} (x : (cat p q).Obj), (actR p q q).obj (x, B.idObj q) = x
  /-- Left associativity on objects. -/
  actLAssoc : ∀ {p₀ p₁ p₂ q} (a : (A.Cat p₀ p₁).Obj) (b : (A.Cat p₁ p₂).Obj)
      (x : (cat p₂ q).Obj),
    (actL p₀ p₁ q).obj (a, (actL p₁ p₂ q).obj (b, x)) = (actL p₀ p₂ q).obj (A.mulObj a b, x)
  /-- Right associativity on objects. -/
  actRAssoc : ∀ {p q₀ q₁ q₂} (x : (cat p q₀).Obj) (a : (B.Cat q₀ q₁).Obj)
      (b : (B.Cat q₁ q₂).Obj),
    (actR p q₁ q₂).obj ((actR p q₀ q₁).obj (x, a), b) = (actR p q₀ q₂).obj (x, B.mulObj a b)
  /-- Left-right collar commutation on objects. -/
  actLActR : ∀ {p' p q q'} (a : (A.Cat p' p).Obj) (x : (cat p q).Obj) (b : (B.Cat q q').Obj),
    (actR p' q q').obj ((actL p' p q).obj (a, x), b) =
      (actL p' p q').obj (a, (actR p q q').obj (x, b))
  /-- Left unit law on morphisms. -/
  idActLHom : ∀ {p q} (x x' : (cat p q).Obj) (u : ((cat p q).Hom x x').V),
    ((cat p q).castHom (idActL x) (idActL x')).f
      (((actL p p q).map (A.idObj p, x) (A.idObj p, x')).f
        ((A.Cat p p).id (A.idObj p) ⊗ₜ[k] u)) = u
  /-- Right unit law on morphisms. -/
  actRIdHom : ∀ {p q} (x x' : (cat p q).Obj) (u : ((cat p q).Hom x x').V),
    ((cat p q).castHom (actRId x) (actRId x')).f
      (((actR p q q).map (x, B.idObj q) (x', B.idObj q)).f
        (u ⊗ₜ[k] (B.Cat q q).id (B.idObj q))) = u
  /-- Left associativity on morphisms. -/
  actLAssocHom : ∀ {p₀ p₁ p₂ q} (a a' : (A.Cat p₀ p₁).Obj) (b b' : (A.Cat p₁ p₂).Obj)
      (x x' : (cat p₂ q).Obj) (f : ((A.Cat p₀ p₁).Hom a a').V)
      (g : ((A.Cat p₁ p₂).Hom b b').V) (u : ((cat p₂ q).Hom x x').V),
    ((cat p₀ q).castHom (actLAssoc a b x) (actLAssoc a' b' x')).f
      (((actL p₀ p₁ q).map (a, (actL p₁ p₂ q).obj (b, x))
        (a', (actL p₁ p₂ q).obj (b', x'))).f
        (f ⊗ₜ[k] ((actL p₁ p₂ q).map (b, x) (b', x')).f (g ⊗ₜ[k] u))) =
      ((actL p₀ p₂ q).map (A.mulObj a b, x) (A.mulObj a' b', x')).f
        (((A.hcomp p₀ p₁ p₂).map (a, b) (a', b')).f (f ⊗ₜ[k] g) ⊗ₜ[k] u)
  /-- Right associativity on morphisms. -/
  actRAssocHom : ∀ {p q₀ q₁ q₂} (x x' : (cat p q₀).Obj) (a a' : (B.Cat q₀ q₁).Obj)
      (b b' : (B.Cat q₁ q₂).Obj) (u : ((cat p q₀).Hom x x').V)
      (f : ((B.Cat q₀ q₁).Hom a a').V) (g : ((B.Cat q₁ q₂).Hom b b').V),
    ((cat p q₂).castHom (actRAssoc x a b) (actRAssoc x' a' b')).f
      (((actR p q₁ q₂).map ((actR p q₀ q₁).obj (x, a), b)
        ((actR p q₀ q₁).obj (x', a'), b')).f
        (((actR p q₀ q₁).map (x, a) (x', a')).f (u ⊗ₜ[k] f) ⊗ₜ[k] g)) =
      ((actR p q₀ q₂).map (x, B.mulObj a b) (x', B.mulObj a' b')).f
        (u ⊗ₜ[k] ((B.hcomp q₀ q₁ q₂).map (a, b) (a', b')).f (f ⊗ₜ[k] g))
  /-- Left-right collar commutation on morphisms. -/
  actLActRHom : ∀ {p' p q q'} (a a' : (A.Cat p' p).Obj) (x x' : (cat p q).Obj)
      (b b' : (B.Cat q q').Obj) (f : ((A.Cat p' p).Hom a a').V)
      (u : ((cat p q).Hom x x').V) (g : ((B.Cat q q').Hom b b').V),
    ((cat p' q').castHom (actLActR a x b) (actLActR a' x' b')).f
      (((actR p' q q').map ((actL p' p q).obj (a, x), b)
        ((actL p' p q).obj (a', x'), b')).f
        (((actL p' p q).map (a, x) (a', x')).f (f ⊗ₜ[k] u) ⊗ₜ[k] g)) =
      ((actL p' p q').map (a, (actR p q q').obj (x, b))
        (a', (actR p q q').obj (x', b'))).f
        (f ⊗ₜ[k] ((actR p q q').map (x, b) (x', b')).f (u ⊗ₜ[k] g))

namespace CollarModuleFamily

/-- View a `DGBicat.BimoduleFamily A` as a `CollarModuleFamily A A`. -/
def ofBimoduleFamily {A : DGBicat k} (M : A.BimoduleFamily) : CollarModuleFamily A A where
  cat := M.Cat
  actL := M.actL
  actR := M.actR
  idActL := M.id_actL
  actRId := M.actR_id
  actLAssoc := M.actL_assoc
  actRAssoc := M.actR_assoc
  actLActR := M.actL_actR
  idActLHom := M.id_actL_hom
  actRIdHom := M.actR_id_hom
  actLAssocHom := M.actL_assoc_hom
  actRAssocHom := M.actR_assoc_hom
  actLActRHom := M.actL_actR_hom

/-- View a `CollarModuleFamily A A` as a `DGBicat.BimoduleFamily A` for self-gluing. -/
def toBimoduleFamily {A : DGBicat k} (M : CollarModuleFamily A A) : A.BimoduleFamily where
  Cat := M.cat
  actL := M.actL
  actR := M.actR
  id_actL := M.idActL
  actR_id := M.actRId
  actL_assoc := M.actLAssoc
  actR_assoc := M.actRAssoc
  actL_actR := M.actLActR
  id_actL_hom := M.idActLHom
  actR_id_hom := M.actRIdHom
  actL_assoc_hom := M.actLAssocHom
  actR_assoc_hom := M.actRAssocHom
  actL_actR_hom := M.actLActRHom

/-- Fixing an outgoing configuration extracts a `LeftFamily` over the incoming collar `A`. -/
def leftSlice {A B : DGBicat k} (M : CollarModuleFamily A B) (q : B.Conf) : A.LeftFamily where
  Cat p := M.cat p q
  act p' p := M.actL p' p q
  id_act := M.idActL
  act_assoc := M.actLAssoc
  id_act_hom := M.idActLHom
  act_assoc_hom := M.actLAssocHom

/-- Fixing an incoming configuration extracts a `RightFamily` over the outgoing collar `B`. -/
def rightSlice {A B : DGBicat k} (M : CollarModuleFamily A B) (p : A.Conf) : B.RightFamily where
  Cat q := M.cat p q
  act q q' := M.actR p q q'
  act_id := M.actRId
  act_assoc := M.actRAssoc
  act_id_hom := M.actRIdHom
  act_assoc_hom := M.actRAssocHom

/-- Canonical extraction of the strict dg bimodule `(b, a) ↦ Hom(m · b, a · n)` from a
collar-module family (Route S K.10a; F l.263–264; X l.5729–5741). -/
def homBimodule {A B : DGBicat k} (M : CollarModuleFamily A B)
    {p₀ p₁ : A.Conf} {q₀ q₁ : B.Conf}
    (m : (M.cat p₀ q₀).Obj) (n : (M.cat p₁ q₁).Obj) :
    Bimodule (B.Cat q₀ q₁) (A.Cat p₀ p₁) where
  right a := (M.rightSlice p₀).homModule m ((M.actL p₀ p₁ q₁).obj (a, n))
  act b a₁ a₂ := ((M.leftSlice q₁).homModule ((M.actR p₀ q₀ q₁).obj (m, b)) n).act a₁ a₂
  id_act b a x := ((M.leftSlice q₁).homModule ((M.actR p₀ q₀ q₁).obj (m, b)) n).id_act a x
  act_act b a₁ a₂ a₃ g h x :=
    ((M.leftSlice q₁).homModule ((M.actR p₀ q₀ q₁).obj (m, b)) n).act_act a₁ a₂ a₃ g h x
  commute b₁ b₂ a₁ a₂ g x f :=
    ((M.cat p₀ q₁).assoc _ _ _ _
      (((M.actR p₀ q₀ q₁).map (m, b₁) (m, b₂)).f ((M.cat p₀ q₀).id m ⊗ₜ[k] f))
      x
      (((M.actL p₀ p₁ q₁).map (a₁, n) (a₂, n)).f (g ⊗ₜ[k] (M.cat p₁ q₁).id n))).symm

/-- For a `BimoduleFamily`, `CollarModuleFamily.homBimodule` agrees definitionally with
`BimoduleFamily.homBimoduleBetween`. -/
theorem ofBimoduleFamily_homBimodule {A : DGBicat k} (M : A.BimoduleFamily)
    {p₀ p₁ q₀ q₁ : A.Conf} (m : (M.Cat p₀ p₁).Obj) (n : (M.Cat q₀ q₁).Obj) :
    (ofBimoduleFamily M).homBimodule m n = M.homBimoduleBetween m n := rfl

/-- Multi-collar restriction of a `CollarModuleFamily A B` along strict bicategory maps
`F : A' → A` and `G : B' → B` (Route S K.10a). -/
def restrict {A A' B B' : DGBicat k} (M : CollarModuleFamily A B)
    (F : StrictBicatMap A' A) (G : StrictBicatMap B' B) : CollarModuleFamily A' B' where
  cat p q := M.cat (F.conf p) (G.conf q)
  actL p' p q := (M.actL (F.conf p') (F.conf p) (G.conf q)).compFunctor
    ((F.map p' p).tensor (DGFunctor.id (M.cat (F.conf p) (G.conf q))))
  actR p q q' := (M.actR (F.conf p) (G.conf q) (G.conf q')).compFunctor
    ((DGFunctor.id (M.cat (F.conf p) (G.conf q))).tensor (G.map q q'))
  idActL {_ q} x := (restrictLeftFamily (M.leftSlice (G.conf q)) F).id_act x
  actRId {p _} x := (restrictRightFamily (M.rightSlice (F.conf p)) G).act_id x
  actLAssoc {_ _ _ q} a b x :=
    (restrictLeftFamily (M.leftSlice (G.conf q)) F).act_assoc a b x
  actRAssoc {p _ _ _} x a b :=
    (restrictRightFamily (M.rightSlice (F.conf p)) G).act_assoc x a b
  actLActR {p' p q q'} a x b := M.actLActR ((F.map p' p).obj a) x ((G.map q q').obj b)
  idActLHom {_ q} x x' u := (restrictLeftFamily (M.leftSlice (G.conf q)) F).id_act_hom x x' u
  actRIdHom {p _} x x' u := (restrictRightFamily (M.rightSlice (F.conf p)) G).act_id_hom x x' u
  actLAssocHom {_ _ _ q} a a' b b' x x' f g u :=
    (restrictLeftFamily (M.leftSlice (G.conf q)) F).act_assoc_hom a a' b b' x x' f g u
  actRAssocHom {p _ _ _} x x' a a' b b' u f g :=
    (restrictRightFamily (M.rightSlice (F.conf p)) G).act_assoc_hom x x' a a' b b' u f g
  actLActRHom {p' p q q'} a a' x x' b b' f u g :=
    M.actLActRHom _ _ x x' _ _ ((F.map p' p).map a a' |>.f f) u ((G.map q q').map b b' |>.f g)

/-- Restriction commutes with `homBimodule` extraction as a strict bimodule isomorphism. -/
def restrictHomBimodule {A A' B B' : DGBicat k} (M : CollarModuleFamily A B)
    (F : StrictBicatMap A' A) (G : StrictBicatMap B' B)
    {p₀ p₁ : A'.Conf} {q₀ q₁ : B'.Conf}
    (m : (M.cat (F.conf p₀) (G.conf q₀)).Obj) (n : (M.cat (F.conf p₁) (G.conf q₁)).Obj) :
    Bimodule.Hom ((M.restrict F G).homBimodule m n)
      (((M.homBimodule m n).restrictSource (G.map q₀ q₁)).restrictTarget (F.map p₀ p₁)) where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `restrictHomBimodule`. -/
def restrictHomBimoduleInv {A A' B B' : DGBicat k} (M : CollarModuleFamily A B)
    (F : StrictBicatMap A' A) (G : StrictBicatMap B' B)
    {p₀ p₁ : A'.Conf} {q₀ q₁ : B'.Conf}
    (m : (M.cat (F.conf p₀) (G.conf q₀)).Obj) (n : (M.cat (F.conf p₁) (G.conf q₁)).Obj) :
    Bimodule.Hom
      (((M.homBimodule m n).restrictSource (G.map q₀ q₁)).restrictTarget (F.map p₀ p₁))
      ((M.restrict F G).homBimodule m n) where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Pushforward of normalized traces induced by restricting a diagonal collar-module family
along a `StrictBicatMap`. -/
def restrictPushTrace {A A' : DGBicat k} (M : CollarModuleFamily A A)
    (F : StrictBicatMap A' A) {p q : A'.Conf}
    (m : (M.cat (F.conf p) (F.conf p)).Obj) (n : (M.cat (F.conf q) (F.conf q)).Obj) :
    GComplex.Hom
      (Trace.complex ((M.restrict F F).homBimodule m n))
      (Trace.complex (M.homBimodule m n)) :=
  Trace.pushHom (M.restrictHomBimodule F F m n)

/-- Length-zero formula for trace pushforward under collar restriction. -/
theorem restrictPushTrace_insertZero {A A' : DGBicat k} (M : CollarModuleFamily A A)
    (F : StrictBicatMap A' A) {p q : A'.Conf}
    (m : (M.cat (F.conf p) (F.conf p)).Obj) (n : (M.cat (F.conf q) (F.conf q)).Obj)
    (a : (A'.Cat p q).Obj) (x : (((M.restrict F F).homBimodule m n).obj a a).V) :
    (M.restrictPushTrace F m n).f (Trace.insertZero _ a x) =
      Trace.insertZero (M.homBimodule m n) ((F.map p q).obj a) x :=
  Trace.pushHom_insertZero (M.restrictHomBimodule F F m n) a x

private theorem middleFour_functor_tmul {C₁ D₁ E₁ C₂ D₂ E₂ : DGCat k}
    (F₁ : DGFunctor (C₁.tensor D₁) E₁) (F₂ : DGFunctor (C₂.tensor D₂) E₂)
    {a a' : C₁.Obj} {b b' : C₂.Obj} {c c' : D₁.Obj} {d d' : D₂.Obj}
    (f : (C₁.Hom a a').V) {g : (C₂.Hom b b').V} {u : (D₁.Hom c c').V} (v : (D₂.Hom d d').V)
    {hg qg hu qu : ℤ} (hg_mem : g ∈ (C₂.Hom b b').deg hg qg)
    (hu_mem : u ∈ (D₁.Hom c c').deg hu qu) :
    ((F₁.tensor F₂).compFunctor (middleFourFunctor C₁ C₂ D₁ D₂)).onTensor
        (a := (a, b)) (b := (a', b')) (c := (c, d)) (d := (c', d'))
        (f ⊗ₜ[k] g) (u ⊗ₜ[k] v) =
      (Int.negOnePow (hg * hu) : ℤ) •
        ((F₁.onTensor f u ⊗ₜ[k] F₂.onTensor g v) :
          ((E₁.Hom (F₁.obj (a, c)) (F₁.obj (a', c'))).tensor
            (E₂.Hom (F₂.obj (b, d)) (F₂.obj (b', d')))).V) := by
  let h := GComplex.middleFour_tmul (C₁.Hom a a') (C₂.Hom b b') (D₁.Hom c c') (D₂.Hom d d')
    f v hg_mem hu_mem
  exact (congrArg ((F₁.tensor F₂).map ((a, c), (b, d)) ((a', c'), (b', d'))).f h).trans
    (map_zsmul ((F₁.tensor F₂).map ((a, c), (b, d)) ((a', c'), (b', d'))).f _ _)

set_option maxHeartbeats 1500000 in
-- Six-factor Koszul sign comparison for three-fold middle-four bifunctor associativity.
/-- Three-fold associativity/commutation for external products of dg bifunctors formed with
`middleFourFunctor`. -/
theorem middleFour_triple_assoc {X₁ Y₁ Z₁ W₁ P₁ Q₁ X₂ Y₂ Z₂ W₂ P₂ Q₂ : DGCat k}
    (F₁ : DGFunctor (X₁.tensor Y₁) P₁) (G₁ : DGFunctor (P₁.tensor Z₁) W₁)
    (H₁ : DGFunctor (Y₁.tensor Z₁) Q₁) (K₁ : DGFunctor (X₁.tensor Q₁) W₁)
    (F₂ : DGFunctor (X₂.tensor Y₂) P₂) (G₂ : DGFunctor (P₂.tensor Z₂) W₂)
    (H₂ : DGFunctor (Y₂.tensor Z₂) Q₂) (K₂ : DGFunctor (X₂.tensor Q₂) W₂)
    (hObj₁ : ∀ x y z, G₁.obj (F₁.obj (x, y), z) = K₁.obj (x, H₁.obj (y, z)))
    (hObj₂ : ∀ x y z, G₂.obj (F₂.obj (x, y), z) = K₂.obj (x, H₂.obj (y, z)))
    (hHom₁ : ∀ x x' y y' z z' f g u,
      (W₁.castHom (hObj₁ x y z) (hObj₁ x' y' z')).f (G₁.onTensor (F₁.onTensor f g) u) =
        K₁.onTensor f (H₁.onTensor g u))
    (hHom₂ : ∀ x x' y y' z z' f g u,
      (W₂.castHom (hObj₂ x y z) (hObj₂ x' y' z')).f (G₂.onTensor (F₂.onTensor f g) u) =
        K₂.onTensor f (H₂.onTensor g u))
    (x x' : (X₁.tensor X₂).Obj) (y y' : (Y₁.tensor Y₂).Obj) (z z' : (Z₁.tensor Z₂).Obj)
    (f : ((X₁.tensor X₂).Hom x x').V) (g : ((Y₁.tensor Y₂).Hom y y').V)
    (u : ((Z₁.tensor Z₂).Hom z z').V) :
    let F := (F₁.tensor F₂).compFunctor (middleFourFunctor X₁ X₂ Y₁ Y₂)
    let G := (G₁.tensor G₂).compFunctor (middleFourFunctor P₁ P₂ Z₁ Z₂)
    let H := (H₁.tensor H₂).compFunctor (middleFourFunctor Y₁ Y₂ Z₁ Z₂)
    let K := (K₁.tensor K₂).compFunctor (middleFourFunctor X₁ X₂ Q₁ Q₂)
    ((W₁.tensor W₂).castHom
      (a := G.obj (F.obj (x, y), z)) (a' := K.obj (x, H.obj (y, z)))
      (b := G.obj (F.obj (x', y'), z')) (b' := K.obj (x', H.obj (y', z')))
      (Prod.ext (hObj₁ x.1 y.1 z.1) (hObj₂ x.2 y.2 z.2))
      (Prod.ext (hObj₁ x'.1 y'.1 z'.1) (hObj₂ x'.2 y'.2 z'.2))).f
        (G.onTensor (F.onTensor f g) u) =
      K.onTensor f (H.onTensor g u) := by
  intro F G H K
  rcases x with ⟨x₁, x₂⟩; rcases x' with ⟨x₁', x₂'⟩
  rcases y with ⟨y₁, y₂⟩; rcases y' with ⟨y₁', y₂'⟩
  rcases z with ⟨z₁, z₂⟩; rcases z' with ⟨z₁', z₂'⟩
  let e := (W₁.tensor W₂).castHom
    (a := (G₁.obj (F₁.obj (x₁, y₁), z₁), G₂.obj (F₂.obj (x₂, y₂), z₂)))
    (a' := (K₁.obj (x₁, H₁.obj (y₁, z₁)), K₂.obj (x₂, H₂.obj (y₂, z₂))))
    (b := (G₁.obj (F₁.obj (x₁', y₁'), z₁'), G₂.obj (F₂.obj (x₂', y₂'), z₂')))
    (b' := (K₁.obj (x₁', H₁.obj (y₁', z₁')), K₂.obj (x₂', H₂.obj (y₂', z₂'))))
    (Prod.ext (hObj₁ x₁ y₁ z₁) (hObj₂ x₂ y₂ z₂))
    (Prod.ext (hObj₁ x₁' y₁' z₁') (hObj₂ x₂' y₂' z₂'))
  let U := (X₁.tensor X₂).Hom (x₁, x₂) (x₁', x₂')
  let V := (Y₁.tensor Y₂).Hom (y₁, y₂) (y₁', y₂')
  let S := (Z₁.tensor Z₂).Hom (z₁, z₂) (z₁', z₂')
  let lhs := e.f ∘ₗ (G.map (F.obj ((x₁, x₂), (y₁, y₂)), (z₁, z₂))
      (F.obj ((x₁', x₂'), (y₁', y₂')), (z₁', z₂'))).f ∘ₗ
    TensorProduct.map (F.map ((x₁, x₂), (y₁, y₂)) ((x₁', x₂'), (y₁', y₂'))).f
      (LinearMap.id : S.V →ₗ[k] S.V)
  let rhs := (K.map ((x₁, x₂), H.obj ((y₁, y₂), (z₁, z₂)))
      ((x₁', x₂'), H.obj ((y₁', y₂'), (z₁', z₂')))).f ∘ₗ
    TensorProduct.map (LinearMap.id : U.V →ₗ[k] U.V)
      (H.map ((y₁, y₂), (z₁, z₂)) ((y₁', y₂'), (z₁', z₂'))).f ∘ₗ
      (GComplex.tensorAssoc U V S).f
  suffices h : lhs = rhs from LinearMap.congr_fun h ((f ⊗ₜ[k] g) ⊗ₜ[k] u)
  refine GComplex.tensorPairs_ext (X₁.Hom x₁ x₁') (X₂.Hom x₂ x₂')
    (Y₁.Hom y₁ y₁') (Y₂.Hom y₂ y₂') (Z₁.Hom z₁ z₁') (Z₂.Hom z₂ z₂')
    fun h₁ q₁ j₁ p₁ h₂ q₂ j₂ p₂ h₃ q₃ j₃ p₃ u₁ v₁ u₂ v₂ u₃ v₃ hu₁ hv₁ hu₂ hv₂ hu₃ hv₃ => ?_
  have hv₁₂ : F₂.onTensor v₁ v₂ ∈
      (P₂.Hom (F₂.obj (x₂, y₂)) (F₂.obj (x₂', y₂'))).deg (j₁ + j₂) (p₁ + p₂) :=
    (F₂.map (x₂, y₂) (x₂', y₂')).deg_le _ _ (tmul_mem_tensorDeg _ _ hv₁ hv₂ rfl rfl)
  have hu₂₃ : H₁.onTensor u₂ u₃ ∈
      (Q₁.Hom (H₁.obj (y₁, z₁)) (H₁.obj (y₁', z₁'))).deg (h₂ + h₃) (q₂ + q₃) :=
    (H₁.map (y₁, z₁) (y₁', z₁')).deg_le _ _ (tmul_mem_tensorDeg _ _ hu₂ hu₃ rfl rfl)
  change e.f (G.onTensor (a := (F₁.obj (x₁, y₁), F₂.obj (x₂, y₂)))
      (b := (F₁.obj (x₁', y₁'), F₂.obj (x₂', y₂'))) (c := (z₁, z₂)) (d := (z₁', z₂'))
      (F.onTensor (a := (x₁, x₂)) (b := (x₁', x₂')) (c := (y₁, y₂)) (d := (y₁', y₂'))
        (u₁ ⊗ₜ[k] v₁) (u₂ ⊗ₜ[k] v₂)) (u₃ ⊗ₜ[k] v₃)) =
    K.onTensor (a := (x₁, x₂)) (b := (x₁', x₂'))
      (c := (H₁.obj (y₁, z₁), H₂.obj (y₂, z₂))) (d := (H₁.obj (y₁', z₁'), H₂.obj (y₂', z₂')))
      (u₁ ⊗ₜ[k] v₁)
      (H.onTensor (a := (y₁, y₂)) (b := (y₁', y₂')) (c := (z₁, z₂)) (d := (z₁', z₂'))
        (u₂ ⊗ₜ[k] v₂) (u₃ ⊗ₜ[k] v₃))
  let fL := e.f ∘ₗ (G.map (F.obj ((x₁, x₂), (y₁, y₂)), (z₁, z₂))
      (F.obj ((x₁', x₂'), (y₁', y₂')), (z₁', z₂'))).f ∘ₗ
    (TensorProduct.mk k _ S.V).flip (u₃ ⊗ₜ[k] v₃)
  let fR := (K.map ((x₁, x₂), H.obj ((y₁, y₂), (z₁, z₂)))
      ((x₁', x₂'), H.obj ((y₁', y₂'), (z₁', z₂')))).f ∘ₗ
    TensorProduct.mk k U.V _ (u₁ ⊗ₜ[k] v₁)
  have hL : fL (F.onTensor (a := (x₁, x₂)) (b := (x₁', x₂')) (c := (y₁, y₂)) (d := (y₁', y₂'))
        (u₁ ⊗ₜ[k] v₁) (u₂ ⊗ₜ[k] v₂)) =
      (Int.negOnePow (j₁ * h₂ + (j₁ + j₂) * h₃) : ℤ) •
        e.f (G₁.onTensor (F₁.onTensor u₁ u₂) u₃ ⊗ₜ[k] G₂.onTensor (F₂.onTensor v₁ v₂) v₃) := by
    refine (congrArg fL (middleFour_functor_tmul F₁ F₂ u₁ v₂ hv₁ hu₂)).trans ?_
    refine (map_zsmul fL _ _).trans ?_
    have hs := middleFour_functor_tmul G₁ G₂ (F₁.onTensor u₁ u₂) v₃ hv₁₂ hu₃
    refine (congrArg ((Int.negOnePow (j₁ * h₂) : ℤ) • ·) (congrArg e.f hs)).trans ?_
    rw [map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hR : fR (H.onTensor (a := (y₁, y₂)) (b := (y₁', y₂')) (c := (z₁, z₂)) (d := (z₁', z₂'))
        (u₂ ⊗ₜ[k] v₂) (u₃ ⊗ₜ[k] v₃)) =
      (Int.negOnePow (j₂ * h₃ + j₁ * (h₂ + h₃)) : ℤ) •
        (K₁.onTensor u₁ (H₁.onTensor u₂ u₃) ⊗ₜ[k] K₂.onTensor v₁ (H₂.onTensor v₂ v₃)) := by
    refine (congrArg fR (middleFour_functor_tmul H₁ H₂ u₂ v₃ hv₂ hu₃)).trans ?_
    refine (map_zsmul fR _ _).trans ?_
    have hs := middleFour_functor_tmul K₁ K₂ u₁ (H₂.onTensor v₂ v₃) hv₁ hu₂₃
    refine (congrArg ((Int.negOnePow (j₂ * h₃) : ℤ) • ·) hs).trans ?_
    rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have he : j₁ * h₂ + (j₁ + j₂) * h₃ = j₂ * h₃ + j₁ * (h₂ + h₃) := by ring
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [he]
  refine congrArg ((Int.negOnePow _ : ℤ) • ·) ?_
  exact (DGCat.tensor_castHom_tmul W₁ W₂ (hObj₁ x₁ y₁ z₁) (hObj₁ x₁' y₁' z₁')
    (hObj₂ x₂ y₂ z₂) (hObj₂ x₂' y₂' z₂') _ _).trans
      (congrArg₂ (fun p q => p ⊗ₜ[k] q)
        (hHom₁ x₁ x₁' y₁ y₁' z₁ z₁' u₁ u₂ u₃)
        (hHom₂ x₂ x₂' y₂ y₂' z₂ z₂' v₁ v₂ v₃))

set_option maxHeartbeats 1500000 in
-- Multi-factor cast-hom and middle-four coherence for external tensor of collar-module families.
/-- External tensor product of two collar-module families over products of
`StrictMonoidalDGCat` collar categories (Route S K.10a; X l.5729–5741). -/
def tensor {A₁ A₂ B₁ B₂ : StrictMonoidalDGCat k}
    (M₁ : CollarModuleFamily A₁.toDGBicat B₁.toDGBicat)
    (M₂ : CollarModuleFamily A₂.toDGBicat B₂.toDGBicat) :
    CollarModuleFamily (A₁.tensor A₂).toDGBicat (B₁.tensor B₂).toDGBicat where
  cat _ _ := (M₁.cat PUnit.unit PUnit.unit).tensor (M₂.cat PUnit.unit PUnit.unit)
  actL _ _ _ := ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).tensor
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit)).compFunctor
    (middleFourFunctor A₁.cat A₂.cat
      (M₁.cat PUnit.unit PUnit.unit) (M₂.cat PUnit.unit PUnit.unit))
  actR _ _ _ := ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).tensor
      (M₂.actR PUnit.unit PUnit.unit PUnit.unit)).compFunctor
    (middleFourFunctor (M₁.cat PUnit.unit PUnit.unit) (M₂.cat PUnit.unit PUnit.unit)
      B₁.cat B₂.cat)
  idActL x := Prod.ext (M₁.idActL x.1) (M₂.idActL x.2)
  actRId x := Prod.ext (M₁.actRId x.1) (M₂.actRId x.2)
  actLAssoc a b x := Prod.ext (M₁.actLAssoc a.1 b.1 x.1) (M₂.actLAssoc a.2 b.2 x.2)
  actRAssoc x a b := Prod.ext (M₁.actRAssoc x.1 a.1 b.1) (M₂.actRAssoc x.2 a.2 b.2)
  actLActR a x b := Prod.ext (M₁.actLActR a.1 x.1 b.1) (M₂.actLActR a.2 x.2 b.2)
  idActLHom x x' u := by
    rcases x with ⟨x₁, x₂⟩; rcases x' with ⟨x₁', x₂'⟩
    let C₁ := M₁.cat PUnit.unit PUnit.unit
    let C₂ := M₂.cat PUnit.unit PUnit.unit
    let F := ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).tensor
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit)).compFunctor
      (middleFourFunctor A₁.cat A₂.cat C₁ C₂)
    let e := (C₁.tensor C₂).castHom
      (a := ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₁.unitObj, x₁),
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₂.unitObj, x₂)))
      (a' := (x₁, x₂))
      (b := ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₁.unitObj, x₁'),
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₂.unitObj, x₂')))
      (b' := (x₁', x₂'))
      (Prod.ext (M₁.idActL x₁) (M₂.idActL x₂))
      (Prod.ext (M₁.idActL x₁') (M₂.idActL x₂'))
    let l := e.f ∘ₗ (F.map ((A₁.unitObj, A₂.unitObj), (x₁, x₂))
        ((A₁.unitObj, A₂.unitObj), (x₁', x₂'))).f ∘ₗ
      TensorProduct.mk k _ _ ((A₁.cat.tensor A₂.cat).id (A₁.unitObj, A₂.unitObj))
    suffices h : l = LinearMap.id from LinearMap.congr_fun h u
    refine GComplex.tensor_hom_ext (C₁.Hom x₁ x₁') (C₂.Hom x₂ x₂')
      fun h q _ _ u₁ u₂ hu₁ _ => ?_
    change e.f (F.onTensor (a := (A₁.unitObj, A₂.unitObj)) (b := (A₁.unitObj, A₂.unitObj))
        (c := (x₁, x₂)) (d := (x₁', x₂'))
        (A₁.cat.id A₁.unitObj ⊗ₜ[k] A₂.cat.id A₂.unitObj) (u₁ ⊗ₜ[k] u₂)) =
      u₁ ⊗ₜ[k] u₂
    have hm := middleFour_functor_tmul (M₁.actL PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit)
      (A₁.cat.id A₁.unitObj) u₂ (A₂.cat.id_deg A₂.unitObj) hu₁
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hm
    exact (congrArg e.f hm).trans
      ((DGCat.tensor_castHom_tmul C₁ C₂ (M₁.idActL x₁) (M₁.idActL x₁')
        (M₂.idActL x₂) (M₂.idActL x₂') _ _).trans
          (congrArg₂ (fun p q => p ⊗ₜ[k] q) (M₁.idActLHom x₁ x₁' u₁) (M₂.idActLHom x₂ x₂' u₂)))
  actRIdHom x x' u := by
    rcases x with ⟨x₁, x₂⟩; rcases x' with ⟨x₁', x₂'⟩
    let C₁ := M₁.cat PUnit.unit PUnit.unit
    let C₂ := M₂.cat PUnit.unit PUnit.unit
    let F := ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).tensor
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit)).compFunctor
      (middleFourFunctor C₁ C₂ B₁.cat B₂.cat)
    let e := (C₁.tensor C₂).castHom
      (a := ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).obj (x₁, B₁.unitObj),
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit).obj (x₂, B₂.unitObj)))
      (a' := (x₁, x₂))
      (b := ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).obj (x₁', B₁.unitObj),
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit).obj (x₂', B₂.unitObj)))
      (b' := (x₁', x₂'))
      (Prod.ext (M₁.actRId x₁) (M₂.actRId x₂))
      (Prod.ext (M₁.actRId x₁') (M₂.actRId x₂'))
    let l := e.f ∘ₗ (F.map ((x₁, x₂), (B₁.unitObj, B₂.unitObj))
        ((x₁', x₂'), (B₁.unitObj, B₂.unitObj))).f ∘ₗ
      (TensorProduct.mk k _ _).flip ((B₁.cat.tensor B₂.cat).id (B₁.unitObj, B₂.unitObj))
    suffices h : l = LinearMap.id from LinearMap.congr_fun h u
    refine GComplex.tensor_hom_ext (C₁.Hom x₁ x₁') (C₂.Hom x₂ x₂')
      fun _ _ h q u₁ u₂ _ hu₂ => ?_
    change e.f (F.onTensor (a := (x₁, x₂)) (b := (x₁', x₂'))
        (c := (B₁.unitObj, B₂.unitObj)) (d := (B₁.unitObj, B₂.unitObj))
        (u₁ ⊗ₜ[k] u₂) (B₁.cat.id B₁.unitObj ⊗ₜ[k] B₂.cat.id B₂.unitObj)) =
      u₁ ⊗ₜ[k] u₂
    have hm := middleFour_functor_tmul (M₁.actR PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actR PUnit.unit PUnit.unit PUnit.unit)
      u₁ (B₂.cat.id B₂.unitObj) hu₂ (B₁.cat.id_deg B₁.unitObj)
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hm
    exact (congrArg e.f hm).trans
      ((DGCat.tensor_castHom_tmul C₁ C₂ (M₁.actRId x₁) (M₁.actRId x₁')
        (M₂.actRId x₂) (M₂.actRId x₂') _ _).trans
          (congrArg₂ (fun p q => p ⊗ₜ[k] q) (M₁.actRIdHom x₁ x₁' u₁) (M₂.actRIdHom x₂ x₂' u₂)))
  actLAssocHom a a' b b' x x' f g u := by
    rcases a with ⟨a₁, a₂⟩; rcases a' with ⟨a₁', a₂'⟩
    rcases b with ⟨b₁, b₂⟩; rcases b' with ⟨b₁', b₂'⟩
    rcases x with ⟨x₁, x₂⟩; rcases x' with ⟨x₁', x₂'⟩
    have h := middleFour_triple_assoc
      A₁.mul (M₁.actL PUnit.unit PUnit.unit PUnit.unit)
      (M₁.actL PUnit.unit PUnit.unit PUnit.unit) (M₁.actL PUnit.unit PUnit.unit PUnit.unit)
      A₂.mul (M₂.actL PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit) (M₂.actL PUnit.unit PUnit.unit PUnit.unit)
      (fun a b x => (M₁.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a b x).symm)
      (fun a b x => (M₂.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a b x).symm)
      (fun a a' b b' x x' f g u => by
        have h₁ := M₁.actLAssocHom (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
          (q := PUnit.unit) a a' b b' x x' f g u
        have h₂ := congrArg ((M₁.cat PUnit.unit PUnit.unit).castHom
          (M₁.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
            (q := PUnit.unit) a b x).symm
          (M₁.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
            (q := PUnit.unit) a' b' x').symm).f h₁
        rw [castHom_cancel] at h₂
        exact h₂.symm)
      (fun a a' b b' x x' f g u => by
        have h₁ := M₂.actLAssocHom (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
          (q := PUnit.unit) a a' b b' x x' f g u
        have h₂ := congrArg ((M₂.cat PUnit.unit PUnit.unit).castHom
          (M₂.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
            (q := PUnit.unit) a b x).symm
          (M₂.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
            (q := PUnit.unit) a' b' x').symm).f h₁
        rw [castHom_cancel] at h₂
        exact h₂.symm)
      (a₁, a₂) (a₁', a₂') (b₁, b₂) (b₁', b₂') (x₁, x₂) (x₁', x₂') f g u
    let C₁₂ := (M₁.cat PUnit.unit PUnit.unit).tensor (M₂.cat PUnit.unit PUnit.unit)
    let lhs₁ : C₁₂.Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj
        (a₁, (M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (b₁, x₁)),
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj
        (a₂, (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (b₂, x₂)))
    let rhs₁ : C₁₂.Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₁.mul.obj (a₁, b₁), x₁),
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₂.mul.obj (a₂, b₂), x₂))
    let lhs₂ : C₁₂.Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj
        (a₁', (M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (b₁', x₁')),
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj
        (a₂', (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (b₂', x₂')))
    let rhs₂ : C₁₂.Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₁.mul.obj (a₁', b₁'), x₁'),
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (A₂.mul.obj (a₂', b₂'), x₂'))
    let ea : lhs₁ = rhs₁ := Prod.ext
      (M₁.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a₁ b₁ x₁)
      (M₂.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a₂ b₂ x₂)
    let eb : lhs₂ = rhs₂ := Prod.ext
      (M₁.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a₁' b₁' x₁')
      (M₂.actLAssoc (p₀ := PUnit.unit) (p₁ := PUnit.unit) (p₂ := PUnit.unit)
        (q := PUnit.unit) a₂' b₂' x₂')
    have h' := congrArg (C₁₂.castHom ea eb).f h
    have hcomp := C₁₂.castHom_comp ea.symm ea eb.symm eb
    have hcancel := LinearMap.congr_fun (congrArg GComplex.Hom.f hcomp)
      ((((M₁.actL PUnit.unit PUnit.unit PUnit.unit).tensor
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit)).compFunctor
        (middleFourFunctor A₁.cat A₂.cat
          (M₁.cat PUnit.unit PUnit.unit) (M₂.cat PUnit.unit PUnit.unit))).onTensor
        (((A₁.mul.tensor A₂.mul).compFunctor
          (middleFourFunctor A₁.cat A₂.cat A₁.cat A₂.cat)).onTensor f g) u)
    exact (h'.symm.trans hcancel)
  actRAssocHom x x' a a' b b' u f g :=
    middleFour_triple_assoc
      (M₁.actR PUnit.unit PUnit.unit PUnit.unit) (M₁.actR PUnit.unit PUnit.unit PUnit.unit)
      B₁.mul (M₁.actR PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actR PUnit.unit PUnit.unit PUnit.unit) (M₂.actR PUnit.unit PUnit.unit PUnit.unit)
      B₂.mul (M₂.actR PUnit.unit PUnit.unit PUnit.unit)
      M₁.actRAssoc M₂.actRAssoc M₁.actRAssocHom M₂.actRAssocHom
      x x' a a' b b' u f g
  actLActRHom a a' x x' b b' f u g :=
    middleFour_triple_assoc
      (M₁.actL PUnit.unit PUnit.unit PUnit.unit) (M₁.actR PUnit.unit PUnit.unit PUnit.unit)
      (M₁.actR PUnit.unit PUnit.unit PUnit.unit) (M₁.actL PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit) (M₂.actR PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actR PUnit.unit PUnit.unit PUnit.unit) (M₂.actL PUnit.unit PUnit.unit PUnit.unit)
      M₁.actLActR M₂.actLActR M₁.actLActRHom M₂.actLActRHom
      a a' x x' b b' f u g

/-- The `homBimodule` of a tensor product of collar-module families is canonically isomorphic
to the external `boxtimes` of the individual `homBimodule`s (Route S K.10a). -/
def tensorHomBimodule {A₁ A₂ B₁ B₂ : StrictMonoidalDGCat k}
    (M₁ : CollarModuleFamily A₁.toDGBicat B₁.toDGBicat)
    (M₂ : CollarModuleFamily A₂.toDGBicat B₂.toDGBicat)
    (m₁ n₁ : (M₁.cat PUnit.unit PUnit.unit).Obj)
    (m₂ n₂ : (M₂.cat PUnit.unit PUnit.unit).Obj) :
    Bimodule.Hom
      ((M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit) (q₁ := PUnit.unit)
          m₁ n₁).boxtimes
        (M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit) (q₁ := PUnit.unit)
          m₂ n₂))
      ((M₁.tensor M₂).homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
        (q₀ := PUnit.unit) (q₁ := PUnit.unit) (m₁, m₂) (n₁, n₂)) where
  app _ _ := GComplex.Hom.id _
  natural_right b₁ b₂ a x f := by
    rcases b₁ with ⟨b₁₁, b₁₂⟩; rcases b₂ with ⟨b₂₁, b₂₂⟩; rcases a with ⟨a₁, a₂⟩
    let C₁ := M₁.cat PUnit.unit PUnit.unit
    let C₂ := M₂.cat PUnit.unit PUnit.unit
    let H₁ := M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) m₁ n₁
    let H₂ := M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) m₂ n₂
    let H₁₂ := (M₁.tensor M₂).homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) (m₁, m₂) (n₁, n₂)
    let lhs := (boxtimesRightActHom (H₁.right a₁) (H₂.right a₂) (b₁₁, b₁₂) (b₂₁, b₂₂)).f
    let rhs := ((H₁₂.right (a₁, a₂)).act (b₁₁, b₁₂) (b₂₁, b₂₂)).f
    suffices h : lhs = rhs from LinearMap.congr_fun h (x ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂
      ((H₁.right a₁).obj b₂₁) ((H₂.right a₂).obj b₂₂)
      (B₁.cat.Hom b₁₁ b₂₁) (B₂.cat.Hom b₁₂ b₂₂)
      fun _ _ hx₂ _ hf₁ _ _ _ x₁ x₂ f₁ f₂ _ hx₂_mem hf₁_mem _ => ?_
    have hL := boxtimesRightActHom_tmul (H₁.right a₁) (H₂.right a₂) (b₁₁, b₁₂) (b₂₁, b₂₂)
      x₁ f₂ hx₂_mem hf₁_mem
    have hAct := middleFour_functor_tmul (M₁.actR PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actR PUnit.unit PUnit.unit PUnit.unit)
      (C₁.id m₁) f₂ (C₂.id_deg m₂) hf₁_mem
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hAct
    let p₁ : (C₁.tensor C₂).Obj :=
      ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₁, b₁₁),
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₂, b₁₂))
    let p₂ : (C₁.tensor C₂).Obj :=
      ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₁, b₂₁),
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₂, b₂₂))
    let p₃ : (C₁.tensor C₂).Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₁, n₁),
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₂, n₂))
    have hR : rhs ((x₁ ⊗ₜ[k] x₂) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂)) =
        (Int.negOnePow (hx₂ * hf₁) : ℤ) •
          ((C₁.compL p₁.1 p₂.1 p₃.1 x₁
              ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).onTensor (C₁.id m₁) f₁)
            ⊗ₜ[k]
            C₂.compL p₁.2 p₂.2 p₃.2 x₂
              ((M₂.actR PUnit.unit PUnit.unit PUnit.unit).onTensor (C₂.id m₂) f₂)) :
            (H₁₂.obj (b₁₁, b₁₂) (a₁, a₂)).V) := by
      change (tensorCompHom C₁ C₂ p₁ p₂ p₃).f
        ((x₁ ⊗ₜ[k] x₂) ⊗ₜ[k]
          (((M₁.actR PUnit.unit PUnit.unit PUnit.unit).tensor
              (M₂.actR PUnit.unit PUnit.unit PUnit.unit)).compFunctor
            (middleFourFunctor C₁ C₂ B₁.cat B₂.cat)).onTensor
              (a := (m₁, m₂)) (b := (m₁, m₂)) (c := (b₁₁, b₁₂)) (d := (b₂₁, b₂₂))
              (C₁.id m₁ ⊗ₜ[k] C₂.id m₂) (f₁ ⊗ₜ[k] f₂)) = _
      have hAct' : (((M₁.actR PUnit.unit PUnit.unit PUnit.unit).tensor
          (M₂.actR PUnit.unit PUnit.unit PUnit.unit)).compFunctor
          (middleFourFunctor C₁ C₂ B₁.cat B₂.cat)).onTensor
            (a := (m₁, m₂)) (b := (m₁, m₂)) (c := (b₁₁, b₁₂)) (d := (b₂₁, b₂₂))
            (C₁.id m₁ ⊗ₜ[k] C₂.id m₂) (f₁ ⊗ₜ[k] f₂) =
          (M₁.actR PUnit.unit PUnit.unit PUnit.unit).onTensor (C₁.id m₁) f₁ ⊗ₜ[k]
            (M₂.actR PUnit.unit PUnit.unit PUnit.unit).onTensor (C₂.id m₂) f₂ := hAct
      rw [hAct']
      exact tensorCompHom_tmul C₁ C₂ p₁ p₂ p₃
        (x₁ : (C₁.Hom p₂.1 p₃.1).V)
        ((M₂.actR PUnit.unit PUnit.unit PUnit.unit).onTensor (C₂.id m₂) f₂)
        hx₂_mem
        (((M₁.actR PUnit.unit PUnit.unit PUnit.unit).map (m₁, b₁₁) (m₁, b₂₁)).deg_le _ _
          (tmul_mem_tensorDeg _ _ (C₁.id_deg m₁) hf₁_mem (zero_add _) (zero_add _)))
    exact hL.trans hR.symm
  natural_left b a₁ a₂ g x := by
    rcases b with ⟨b₁, b₂⟩; rcases a₁ with ⟨a₁₁, a₁₂⟩; rcases a₂ with ⟨a₂₁, a₂₂⟩
    let C₁ := M₁.cat PUnit.unit PUnit.unit
    let C₂ := M₂.cat PUnit.unit PUnit.unit
    let H₁ := M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) m₁ n₁
    let H₂ := M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) m₂ n₂
    let H₁₂ := (M₁.tensor M₂).homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit)
      (q₀ := PUnit.unit) (q₁ := PUnit.unit) (m₁, m₂) (n₁, n₂)
    let lhs := (boxtimesActHom (H₁.left b₁) (H₂.left b₂) (a₁₁, a₁₂) (a₂₁, a₂₂)).f
    let rhs := (H₁₂.act (b₁, b₂) (a₁₁, a₁₂) (a₂₁, a₂₂)).f
    suffices h : lhs = rhs from LinearMap.congr_fun h (g ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂
      (A₁.cat.Hom a₁₁ a₂₁) (A₂.cat.Hom a₁₂ a₂₂)
      ((H₁.left b₁).obj a₁₁) ((H₂.left b₂).obj a₁₂)
      fun _ _ hg₂ _ hx₁ _ _ _ g₁ g₂ x₁ x₂ _ hg₂_mem hx₁_mem _ => ?_
    have hL := boxtimesActHom_tmul (H₁.left b₁) (H₂.left b₂) (a₁₁, a₁₂) (a₂₁, a₂₂)
      g₁ x₂ hg₂_mem hx₁_mem
    have hAct := middleFour_functor_tmul (M₁.actL PUnit.unit PUnit.unit PUnit.unit)
      (M₂.actL PUnit.unit PUnit.unit PUnit.unit)
      g₁ (C₂.id n₂) hg₂_mem (C₁.id_deg n₁)
    simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hAct
    let q₁ : (C₁.tensor C₂).Obj :=
      ((M₁.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₁, b₁),
        (M₂.actR PUnit.unit PUnit.unit PUnit.unit).obj (m₂, b₂))
    let q₂ : (C₁.tensor C₂).Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₁₁, n₁),
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₁₂, n₂))
    let q₃ : (C₁.tensor C₂).Obj :=
      ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₂₁, n₁),
        (M₂.actL PUnit.unit PUnit.unit PUnit.unit).obj (a₂₂, n₂))
    have hR : rhs ((g₁ ⊗ₜ[k] g₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂)) =
        (Int.negOnePow (hg₂ * hx₁) : ℤ) •
          ((C₁.compL q₁.1 q₂.1 q₃.1
              ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).onTensor g₁ (C₁.id n₁)) x₁
            ⊗ₜ[k]
            C₂.compL q₁.2 q₂.2 q₃.2
              ((M₂.actL PUnit.unit PUnit.unit PUnit.unit).onTensor g₂ (C₂.id n₂)) x₂) :
            (H₁₂.obj (b₁, b₂) (a₂₁, a₂₂)).V) := by
      change (tensorCompHom C₁ C₂ q₁ q₂ q₃).f
        ((((M₁.actL PUnit.unit PUnit.unit PUnit.unit).tensor
              (M₂.actL PUnit.unit PUnit.unit PUnit.unit)).compFunctor
            (middleFourFunctor A₁.cat A₂.cat C₁ C₂)).onTensor
              (a := (a₁₁, a₁₂)) (b := (a₂₁, a₂₂)) (c := (n₁, n₂)) (d := (n₁, n₂))
              (g₁ ⊗ₜ[k] g₂) (C₁.id n₁ ⊗ₜ[k] C₂.id n₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂)) = _
      have hAct' : (((M₁.actL PUnit.unit PUnit.unit PUnit.unit).tensor
          (M₂.actL PUnit.unit PUnit.unit PUnit.unit)).compFunctor
          (middleFourFunctor A₁.cat A₂.cat C₁ C₂)).onTensor
            (a := (a₁₁, a₁₂)) (b := (a₂₁, a₂₂)) (c := (n₁, n₂)) (d := (n₁, n₂))
            (g₁ ⊗ₜ[k] g₂) (C₁.id n₁ ⊗ₜ[k] C₂.id n₂) =
          (M₁.actL PUnit.unit PUnit.unit PUnit.unit).onTensor g₁ (C₁.id n₁) ⊗ₜ[k]
            (M₂.actL PUnit.unit PUnit.unit PUnit.unit).onTensor g₂ (C₂.id n₂) := hAct
      rw [hAct']
      exact tensorCompHom_tmul C₁ C₂ q₁ q₂ q₃
        ((M₁.actL PUnit.unit PUnit.unit PUnit.unit).onTensor g₁ (C₁.id n₁))
        (x₂ : (C₂.Hom q₁.2 q₂.2).V)
        (((M₂.actL PUnit.unit PUnit.unit PUnit.unit).map (a₁₂, n₂) (a₂₂, n₂)).deg_le _ _
          (tmul_mem_tensorDeg _ _ hg₂_mem (C₂.id_deg n₂) (add_zero _) (add_zero _)))
        hx₁_mem
    exact hL.trans hR.symm

/-- Braiding the collar factors of `M₁.tensor M₂` agrees on `homBimodule` with
`Bimodule.boxtimesBraid` (Route S K.10a; F l.427–438). -/
theorem tensorHomBimodule_braid {A₁ A₂ B₁ B₂ : StrictMonoidalDGCat k}
    (M₁ : CollarModuleFamily A₁.toDGBicat B₁.toDGBicat)
    (M₂ : CollarModuleFamily A₂.toDGBicat B₂.toDGBicat)
    (m₁ n₁ : (M₁.cat PUnit.unit PUnit.unit).Obj)
    (m₂ n₂ : (M₂.cat PUnit.unit PUnit.unit).Obj)
    (b : (B₁.cat.tensor B₂.cat).Obj) (a : (A₁.cat.tensor A₂.cat).Obj)
    (x : (((M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
        (q₁ := PUnit.unit) m₁ n₁).boxtimes
      (M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
        (q₁ := PUnit.unit) m₂ n₂)).obj b a).V) :
    (((M₂.tensor M₁).restrictHomBimoduleInv
        (StrictMonoidalMap.braid A₁ A₂).toBicatMap
        (StrictMonoidalMap.braid B₁ B₂).toBicatMap
        (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit) (q₁ := PUnit.unit)
        (m₂, m₁) (n₂, n₁)).app b a).f
      (((tensorHomBimodule M₂ M₁ m₂ n₂ m₁ n₁).app (b.2, b.1) (a.2, a.1)).f
        ((((M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
            (q₁ := PUnit.unit) m₁ n₁).boxtimesBraid
          (M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
            (q₁ := PUnit.unit) m₂ n₂)).app b a).f x)) =
      GComplex.koszul
        ((M₁.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
          (q₁ := PUnit.unit) m₁ n₁).obj b.1 a.1)
        ((M₂.homBimodule (p₀ := PUnit.unit) (p₁ := PUnit.unit) (q₀ := PUnit.unit)
          (q₁ := PUnit.unit) m₂ n₂).obj b.2 a.2)
        (((tensorHomBimodule M₁ M₂ m₁ n₁ m₂ n₂).app b a).f x) := rfl

end CollarModuleFamily

/-! ### Specializations to `AnnularFaceGluing` (pants and four-holed sphere) -/

/-- A thickened-surface collar-module family over the three-seam pair-of-pants collar
`AnnularFaceGluing.pantsSeam` (Route S K.10a; blueprint F §5.9 item 6(ii)). -/
abbrev PantsCollarModule (concentric overlay : StrictMonoidalDGCat k) :=
  CollarModuleFamily (pantsSeam concentric overlay) (pantsSeam concentric overlay)

/-- A thickened-surface collar-module family over the four-seam four-holed-sphere collar
`AnnularFaceGluing.fourHoledSeam` (Route S K.10a; blueprint F §5.9 item 6(ii)). -/
abbrev FourHoledCollarModule (concentric overlay : StrictMonoidalDGCat k) :=
  CollarModuleFamily (fourHoledSeam concentric overlay) (fourHoledSeam concentric overlay)

/-- Swap the inner and front seams in `((concentric ⊗ overlay) ⊗ concentric)`. -/
def pantsSwapInnerFront (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap ((concentric.tensor overlay).tensor concentric)
      ((overlay.tensor concentric).tensor concentric) :=
  (StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id concentric)

/-- Reverse the outer and inner seams of `pantsSeam`:
`(inner, front, outer) ↦ (outer, front, inner)` (blueprint F §5.9 item 6(ii)). -/
def pantsReverseSeams (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap ((concentric.tensor overlay).tensor concentric)
      ((concentric.tensor overlay).tensor concentric) :=
  (StrictMonoidalMap.assocInv concentric overlay concentric).comp
    ((StrictMonoidalMap.braid (overlay.tensor concentric) concentric).comp
      ((StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id concentric)))

/-- Reversing the three pants seams twice is strictly the identity monoidal functor. -/
theorem pantsReverseSeams_cancel (concentric overlay : StrictMonoidalDGCat k) :
    (pantsReverseSeams concentric overlay).comp (pantsReverseSeams concentric overlay) =
      StrictMonoidalMap.id ((concentric.tensor overlay).tensor concentric) := by
  refine StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _
    (fun ⟨⟨_, _⟩, _⟩ => rfl) fun ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩ u => ?_)
  let A := concentric.cat.Hom a₁ b₁
  let B := overlay.cat.Hom a₂ b₂
  let C := concentric.cat.Hom a₃ b₃
  let F := ((pantsReverseSeams concentric overlay).comp
    (pantsReverseSeams concentric overlay)).functor
  suffices h : (F.map ((a₁, a₂), a₃) ((b₁, b₂), b₃)).f = LinearMap.id from
    LinearMap.congr_fun h u
  have hStep : ∀ {X Y Z : GComplex k} {hx' qx' hy' qy' hz' qz' : ℤ}
      {x' : X.V} {y' : Y.V} {z' : Z.V}
      (hx_m : x' ∈ X.deg hx' qx') (hy_m : y' ∈ Y.deg hy' qy') (hz_m : z' ∈ Z.deg hz' qz'),
      (GComplex.tensorAssocInv Z Y X).f
        ((GComplex.koszulHom (Y.tensor X) Z).f
          (((GComplex.koszulHom X Y).tensorMap (GComplex.Hom.id Z)).f
            ((x' ⊗ₜ[k] y') ⊗ₜ[k] z'))) =
        (Int.negOnePow (hx' * hy' + (hy' + hx') * hz') : ℤ) •
          ((z' ⊗ₜ[k] y') ⊗ₜ[k] x' : ((Z.tensor Y).tensor X).V) := by
    intro X Y Z hx' qx' hy' qy' hz' qz' x' y' z' hx_m hy_m hz_m
    have hyx : y' ⊗ₜ[k] x' ∈ (Y.tensor X).deg (hy' + hx') (qy' + qx') :=
      tmul_mem_tensorDeg _ _ hy_m hx_m rfl rfl
    change (TensorProduct.assoc k Z.V Y.V X.V).symm
      (GComplex.koszul (Y.tensor X) Z (GComplex.koszul X Y (x' ⊗ₜ[k] y') ⊗ₜ[k] z')) = _
    rw [GComplex.koszul_tmul X Y hx_m hy_m, zsmul_tmul_local, map_zsmul, map_zsmul,
      GComplex.koszul_tmul (Y.tensor X) Z hyx hz_m, map_zsmul,
      TensorProduct.assoc_symm_tmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  refine GComplex.tensor_hom_ext₃ A B C fun h₁ q₁ h₂ q₂ h₃ q₃ x y z hx hy hz => ?_
  change (GComplex.tensorAssocInv A B C).f
    ((GComplex.koszulHom (B.tensor C) A).f
      (((GComplex.koszulHom C B).tensorMap (GComplex.Hom.id A)).f
        ((GComplex.tensorAssocInv C B A).f
          ((GComplex.koszulHom (B.tensor A) C).f
            (((GComplex.koszulHom A B).tensorMap (GComplex.Hom.id C)).f
              ((x ⊗ₜ[k] y) ⊗ₜ[k] z)))))) = (x ⊗ₜ[k] y) ⊗ₜ[k] z
  rw [hStep hx hy hz, map_zsmul, map_zsmul, map_zsmul, hStep hz hy hx,
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have heven : h₁ * h₂ + (h₂ + h₁) * h₃ + (h₃ * h₂ + (h₂ + h₃) * h₁) =
      0 + 2 * (h₁ * h₂ + h₂ * h₃ + h₁ * h₃) := by ring
  rw [negOnePow_congr_even_local _ 0 _ heven, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Swap the two seam pairs of `fourHoledSeam`:
`((inner, front), (outer, back)) ↦ ((outer, back), (inner, front))`
(blueprint F §5.9 item 6(ii)). -/
def fourHoledHalfTurn (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap (((concentric.tensor overlay).tensor concentric).tensor overlay)
      (((concentric.tensor overlay).tensor concentric).tensor overlay) :=
  (StrictMonoidalMap.assocInv (concentric.tensor overlay) concentric overlay).comp
    ((StrictMonoidalMap.braid (concentric.tensor overlay) (concentric.tensor overlay)).comp
      (StrictMonoidalMap.assoc (concentric.tensor overlay) concentric overlay))

/-- Applying `fourHoledHalfTurn` twice is strictly the identity monoidal functor. -/
theorem fourHoledHalfTurn_cancel (concentric overlay : StrictMonoidalDGCat k) :
    (fourHoledHalfTurn concentric overlay).comp (fourHoledHalfTurn concentric overlay) =
      StrictMonoidalMap.id (((concentric.tensor overlay).tensor concentric).tensor overlay) := by
  let P := concentric.tensor overlay
  let a := StrictMonoidalMap.assoc P concentric overlay
  let ai := StrictMonoidalMap.assocInv P concentric overlay
  let b := StrictMonoidalMap.braid P P
  have h1 : (fourHoledHalfTurn concentric overlay).comp (fourHoledHalfTurn concentric overlay) =
      ai.comp (b.comp ((a.comp ai).comp (b.comp a))) :=
    StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)
  have h2 : ai.comp (b.comp ((StrictMonoidalMap.id (P.tensor P)).comp (b.comp a))) =
      ai.comp ((b.comp b).comp a) :=
    StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)
  have h3 : ai.comp ((StrictMonoidalMap.id (P.tensor P)).comp a) = ai.comp a :=
    StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)
  calc
    (fourHoledHalfTurn concentric overlay).comp (fourHoledHalfTurn concentric overlay)
      = ai.comp (b.comp ((a.comp ai).comp (b.comp a))) := h1
    _ = ai.comp (b.comp ((StrictMonoidalMap.id (P.tensor P)).comp (b.comp a))) := by
          rw [StrictMonoidalMap.assoc_inv]
    _ = ai.comp ((b.comp b).comp a) := h2
    _ = ai.comp ((StrictMonoidalMap.id (P.tensor P)).comp a) := by
          rw [StrictMonoidalMap.braid_cancel]
    _ = ai.comp a := h3
    _ = StrictMonoidalMap.id ((P.tensor concentric).tensor overlay) :=
          StrictMonoidalMap.assocInv_assoc P concentric overlay

/-- Swap the inner and front seams inside `fourHoledSeam`. -/
def fourHoledSwapInnerFront (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap (((concentric.tensor overlay).tensor concentric).tensor overlay)
      (((overlay.tensor concentric).tensor concentric).tensor overlay) :=
  ((StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id concentric)).tensor
    (StrictMonoidalMap.id overlay)

/-- Swap the outer and back seams inside `fourHoledSeam`. -/
def fourHoledSwapOuterBack (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap (((concentric.tensor overlay).tensor concentric).tensor overlay)
      (((concentric.tensor overlay).tensor overlay).tensor concentric) :=
  (StrictMonoidalMap.assocInv (concentric.tensor overlay) overlay concentric).comp
    (((StrictMonoidalMap.id (concentric.tensor overlay)).tensor
      (StrictMonoidalMap.braid concentric overlay)).comp
        (StrictMonoidalMap.assoc (concentric.tensor overlay) concentric overlay))

/-! ## Section 4: K.9c — Relative Fubini pushforward, stacking, quasi-iso & 3-cut pentagon -/

section RelativeFubiniCoherence

open Bimodule

/-- Forward length-zero pair formula for `relativeFubini` (F l.427–438). -/
theorem relativeFubini_pair {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule)
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (relativeFubini R P L).f
        ((barPair R (contractLeft L P) b).f (u ⊗ₜ[k] (barPair (P.right b) L a).f (v ⊗ₜ[k] w))) =
      (barPair (contractRight P R) L a).f
        ((barPair R (P.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w) := by
  rw [← relativeFubiniInv_pair R P L a b u v w]
  exact relativeFubini_invApply R P L _

/-- Right-module slice of a bimodule pushforward map along `(F, G)`. -/
def pushRightSlice {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {P : Bimodule C D} {P' : Bimodule C' D'}
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G)) (b : D.Obj) :
    (P.right b).Hom (F.restrictRight (P'.right (G.obj b))) where
  app a := ψ.app a b
  natural a a' f x := ψ.natural_right a a' b x f

/-- Left-module slice of a bimodule pushforward map along `(F, G)`. -/
def pushLeftSlice {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {P : Bimodule C D} {P' : Bimodule C' D'}
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G)) (a : C.Obj) :
    (P.left a).Hom (G.restrictLeft (P'.left (F.obj a))) where
  app b := ψ.app a b
  natural b c g x := ψ.natural_left a b c g x

/-- Pushforward of `contractLeft L P` along seam functors `F : C → C'` and `G : D → D'`. -/
def pushContractLeft {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G)) :
    (contractLeft L P).Hom (G.restrictLeft (contractLeft L' P')) where
  app b := F.pushBarTensor (pushRightSlice F G ψ b) φ
  natural b c g x := by
    change (F.pushBarTensor (pushRightSlice F G ψ c) φ).f
        (TensorProduct.lift ((ofLeftModule L).barActL P (scalarObj k) b c) (g ⊗ₜ[k] x)) =
      TensorProduct.lift
        ((ofLeftModule L').barActL P' (scalarObj k) (G.obj b) (G.obj c))
        ((G.map b c).f g ⊗ₜ[k] (F.pushBarTensor (pushRightSlice F G ψ b) φ).f x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    rw [Bimodule.barActL_apply, Bimodule.barActL_apply]
    let f₁ : ∀ d, ((P.right b).obj d).V →ₗ[k] ((P.right c).obj d).V :=
      fun d => (P.left d).actL b c g
    let f₂ : ∀ d, ((P'.right (G.obj b)).obj d).V →ₗ[k] ((P'.right (G.obj c)).obj d).V :=
      fun d => (P'.left d).actL (G.obj b) (G.obj c) ((G.map b c).f g)
    let lhs : (barTensor (P.right b) L).V →ₗ[k] (barTensor (P'.right (G.obj c)) L').V :=
      (F.pushBarTensor (pushRightSlice F G ψ c) φ).f ∘ₗ
        barMapFirst (M := P.right b) (M' := P.right c) f₁ L
    let rhs : (barTensor (P.right b) L).V →ₗ[k] (barTensor (P'.right (G.obj c)) L').V :=
      barMapFirst (M := P'.right (G.obj b)) (M' := P'.right (G.obj c)) f₂ L' ∘ₗ
        (F.pushBarTensor (pushRightSlice F G ψ b) φ).f
    suffices h : lhs = rhs from LinearMap.congr_fun h x
    refine barTensor_ext fun n z => ?_
    refine LinearMap.congr_fun (layerW_ext
      (f := lhs ∘ₗ barLayerIncl (P.right b) L n)
      (g := rhs ∘ₗ barLayerIncl (P.right b) L n) fun a v p => ?_) z
    change (F.pushBarTensor (pushRightSlice F G ψ c) φ).f
        (barMapFirst (M := P.right b) (M' := P.right c) f₁ L
          (barLayerIncl (P.right b) L n (layerGen (P.right b) (barT L n) a v p))) =
      barMapFirst (M := P'.right (G.obj b)) (M' := P'.right (G.obj c)) f₂ L'
        ((F.pushBarTensor (pushRightSlice F G ψ b) φ).f
          (barLayerIncl (P.right b) L n (layerGen (P.right b) (barT L n) a v p)))
    rw [barMapFirst_incl (M := P.right b) (M' := P.right c),
      mapFirstLayerW_gen (M := P.right b) (M' := P.right c),
      F.pushBarTensor_incl, F.pushBarLayer_gen, F.pushBarTensor_incl, F.pushBarLayer_gen,
      barMapFirst_incl (M := P'.right (G.obj b)) (M' := P'.right (G.obj c)),
      mapFirstLayerW_gen (M := P'.right (G.obj b)) (M' := P'.right (G.obj c))]
    exact congrArg (fun m => barLayerIncl (P'.right (G.obj c)) L' n
      (layerGen (P'.right (G.obj c)) (barT L' n) (F.obj a) m ((F.pushBarT φ n a).f p)))
      (ψ.natural_left a b c g v)

/-- Pushforward of `contractRight P R` along seam functors `F : C → C'` and `G : D → D'`. -/
def pushContractRight {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R')) :
    (contractRight P R).Hom (F.restrictRight (contractRight P' R')) where
  app a := G.pushBarTensor χ (pushLeftSlice F G ψ a)
  natural a a' f x := by
    change (G.pushBarTensor χ (pushLeftSlice F G ψ a)).f
        (TensorProduct.lift (P.barActR R a a') (x ⊗ₜ[k] f)) =
      TensorProduct.lift (P'.barActR R' (F.obj a) (F.obj a'))
        ((G.pushBarTensor χ (pushLeftSlice F G ψ a')).f x ⊗ₜ[k] (F.map a a').f f)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    rw [Bimodule.barActR_apply, Bimodule.barActR_apply]
    let f₁ : ∀ d, ((P.left a').obj d).V →ₗ[k] ((P.left a).obj d).V :=
      fun d => ((P.right d).actR a a').flip f
    let f₂ : ∀ d, ((P'.left (F.obj a')).obj d).V →ₗ[k] ((P'.left (F.obj a)).obj d).V :=
      fun d => ((P'.right d).actR (F.obj a) (F.obj a')).flip ((F.map a a').f f)
    let lhs : (barTensor R (P.left a')).V →ₗ[k] (barTensor R' (P'.left (F.obj a))).V :=
      (G.pushBarTensor χ (pushLeftSlice F G ψ a)).f ∘ₗ
        barMapV false R (L := P.left a') (L' := P.left a) f₁
    let rhs : (barTensor R (P.left a')).V →ₗ[k] (barTensor R' (P'.left (F.obj a))).V :=
      barMapV false R' (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂ ∘ₗ
        (G.pushBarTensor χ (pushLeftSlice F G ψ a')).f
    suffices h : lhs = rhs from LinearMap.congr_fun h x
    refine barTensor_ext fun n z => ?_
    refine LinearMap.congr_fun (layerW_ext
      (f := lhs ∘ₗ barLayerIncl R (P.left a') n)
      (g := rhs ∘ₗ barLayerIncl R (P.left a') n) fun b u p => ?_) z
    have hT : ∀ (m : ℕ) (d : D.Obj) (q : (barT (P.left a') m d).V),
        (G.pushBarT (pushLeftSlice F G ψ a) m d).f
            (mapT false (L := P.left a') (L' := P.left a) f₁ m d q) =
          mapT false (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂
            m (G.obj d) ((G.pushBarT (pushLeftSlice F G ψ a') m d).f q) := by
      intro m
      induction m with
      | zero =>
        intro d q
        exact ψ.natural_right a a' d q f
      | succ m ih =>
        intro d q
        refine LinearMap.congr_fun (barStep_ext
          (f := (G.pushBarT (pushLeftSlice F G ψ a) (m + 1) d).f ∘ₗ
            mapT false (L := P.left a') (L' := P.left a) f₁ (m + 1) d)
          (g := mapT false (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂
              (m + 1) (G.obj d) ∘ₗ (G.pushBarT (pushLeftSlice F G ψ a') (m + 1) d).f)
          fun d' g' q' => ?_) q
        change (G.pushBarT (pushLeftSlice F G ψ a) (m + 1) d).f
            (mapStep false (mapT false (L := P.left a') (L' := P.left a) f₁ m) d
              (barGen D (barT (P.left a') m) d d' g' q')) =
          mapStep false (mapT false (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂ m)
            (G.obj d) ((G.pushBarT (pushLeftSlice F G ψ a') (m + 1) d).f
              (barGen D (barT (P.left a') m) d d' g' q'))
        rw [G.pushBarT_gen]
        erw [mapStep_gen, mapStep_gen, G.pushBarT_gen, ih d' q', par_false, par_false]
    change (G.pushBarTensor χ (pushLeftSlice F G ψ a)).f
        (barMapV false R (L := P.left a') (L' := P.left a) f₁
          (barLayerIncl R (P.left a') n (layerGen R (barT (P.left a') n) b u p))) =
      barMapV false R' (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂
        ((G.pushBarTensor χ (pushLeftSlice F G ψ a')).f
          (barLayerIncl R (P.left a') n (layerGen R (barT (P.left a') n) b u p)))
    rw [barMapV_incl, G.pushBarTensor_incl, G.pushBarTensor_incl]
    change (barLayerIncl R' (P'.left (F.obj a)) n)
        ((G.pushBarLayer χ (pushLeftSlice F G ψ a) n).f
          ((mapLayerW false R (mapT false (L := P.left a') (L' := P.left a) f₁ n))
            (layerGen R (barT (P.left a') n) b u p))) =
      barMapV false R' f₂
        ((barLayerIncl R' (P'.left (F.obj a')) n)
          ((G.pushBarLayer χ (pushLeftSlice F G ψ a') n).f
            (layerGen R (barT (P.left a') n) b u p)))
    rw [mapLayerW_gen, par_false, G.pushBarLayer_gen, G.pushBarLayer_gen, barMapV_incl]
    change _ = (barLayerIncl R' (P'.left (F.obj a)) n)
      ((mapLayerW false R' (mapT false (L := P'.left (F.obj a')) (L' := P'.left (F.obj a)) f₂ n))
        (layerGen R' (barT (P'.left (F.obj a')) n) (G.obj b) ((χ.app b).f u)
          ((G.pushBarT (pushLeftSlice F G ψ a') n b).f p)))
    rw [mapLayerW_gen, par_false]
    exact congrArg (fun t => barLayerIncl R' (P'.left (F.obj a)) n
      (layerGen R' (barT (P'.left (F.obj a)) n) (G.obj b) ((χ.app b).f u) t)) (hT n b p)

/-- Bar-map pushforward on the left-contracted side of `relativeFubini` (Route S K.9c). -/
def pushRelativeLeft {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R')) :
    GComplex.Hom (barTensor R (contractLeft L P)) (barTensor R' (contractLeft L' P')) :=
  G.pushBarTensor χ (pushContractLeft F G φ ψ)

/-- Bar-map pushforward on the right-contracted side of `relativeFubini` (Route S K.9c). -/
def pushRelativeRight {C C' D D' : DGCat k} (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R')) :
    GComplex.Hom (barTensor (contractRight P R) L) (barTensor (contractRight P' R') L') :=
  F.pushBarTensor (pushContractRight F G ψ χ) φ

set_option maxHeartbeats 900000 in
-- Inductive bar-step pushforward across `BarReassociate.assocInsert`.
private theorem pushBarT_mapT_assocInsert {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (t : ℕ) (a : C.Obj) (p : (barT L t a).V) :
    ∀ (s : ℕ) (b : D.Obj) (q : (barT (P.left a) s b).V),
      (G.pushBarT (pushContractLeft F G φ ψ) s b).f
          (mapT false (L := P.left a) (L' := contractLeft L P)
            (BarReassociate.assocInsert (ofLeftModule L) P (scalarObj k) t a p) s b q) =
        mapT false (L := P'.left (F.obj a)) (L' := contractLeft L' P')
          (BarReassociate.assocInsert (ofLeftModule L') P' (scalarObj k) t (F.obj a)
            ((F.pushBarT φ t a).f p))
          s (G.obj b) ((G.pushBarT (pushLeftSlice F G ψ a) s b).f q)
  | 0, b, q => by
    change (F.pushBarTensor (pushRightSlice F G ψ b) φ).f
        (barLayerIncl (P.right b) L t (layerGen (P.right b) (barT L t) a q p)) =
      barLayerIncl (P'.right (G.obj b)) L' t
        (layerGen (P'.right (G.obj b)) (barT L' t) (F.obj a) ((ψ.app a b).f q)
          ((F.pushBarT φ t a).f p))
    rw [F.pushBarTensor_incl, F.pushBarLayer_gen]
    rfl
  | s + 1, b, q => by
    refine LinearMap.congr_fun (barStep_ext
      (f := (G.pushBarT (pushContractLeft F G φ ψ) (s + 1) b).f ∘ₗ
        mapT false (L := P.left a) (L' := contractLeft L P)
          (BarReassociate.assocInsert (ofLeftModule L) P (scalarObj k) t a p) (s + 1) b)
      (g := mapT false (L := P'.left (F.obj a)) (L' := contractLeft L' P')
          (BarReassociate.assocInsert (ofLeftModule L') P' (scalarObj k) t (F.obj a)
            ((F.pushBarT φ t a).f p)) (s + 1) (G.obj b) ∘ₗ
          (G.pushBarT (pushLeftSlice F G ψ a) (s + 1) b).f)
      fun d g' q' => ?_) q
    change (G.pushBarT (pushContractLeft F G φ ψ) (s + 1) b).f
        (mapStep false (mapT false (L := P.left a) (L' := contractLeft L P)
          (BarReassociate.assocInsert (ofLeftModule L) P (scalarObj k) t a p) s) b
          (barGen D (barT (P.left a) s) b d g' q')) =
      mapStep false (mapT false (L := P'.left (F.obj a)) (L' := contractLeft L' P')
        (BarReassociate.assocInsert (ofLeftModule L') P' (scalarObj k) t (F.obj a)
          ((F.pushBarT φ t a).f p)) s) (G.obj b)
        ((G.pushBarT (pushLeftSlice F G ψ a) (s + 1) b).f
          (barGen D (barT (P.left a) s) b d g' q'))
    rw [G.pushBarT_gen]
    erw [mapStep_gen, mapStep_gen, G.pushBarT_gen,
      pushBarT_mapT_assocInsert F G φ ψ t a p s d q', par_false, par_false]

set_option maxHeartbeats 900000 in
-- Double `tensorWord_ext` unfolding for all-bar-length relative Fubini pushforward naturality.
/-- Inverse relative Fubini commutes strictly with bar-map pushforwards on all bar lengths
(Route S K.9c; F l.427–438, 661–662). -/
theorem relativeFubiniInv_push {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R')) :
    (pushRelativeLeft F G φ ψ χ).comp (relativeFubiniInv R P L) =
      (relativeFubiniInv R' P' L').comp (pushRelativeRight F G φ ψ χ) := by
  let L0 := ofLeftModule L
  let R0 := ofRightModule R
  let L0' := ofLeftModule L'
  let R0' := ofRightModule R'
  refine GComplex.Hom.ext (tensorWord_ext (P := L0) (Q := P.tensor R0)
    (c := scalarObj k) (e := scalarObj k) fun t a y p => ?_)
  refine LinearMap.congr_fun (tensorWord_ext (P := P) (Q := R0) (c := a) (e := scalarObj k)
    (a := ((pushRelativeLeft F G φ ψ χ).comp (relativeFubiniInv R P L)).f ∘ₗ
      BarReassociate.assocInsert L0 (P.tensor R0) (scalarObj k) t a p (scalarObj k))
    (b := ((relativeFubiniInv R' P' L').comp (pushRelativeRight F G φ ψ χ)).f ∘ₗ
      BarReassociate.assocInsert L0 (P.tensor R0) (scalarObj k) t a p (scalarObj k))
    fun s b u q => ?_) y
  let w := tensorWord L0 (P.tensor R0) (scalarObj k) (scalarObj k) t a
    (tensorWord P R0 a (scalarObj k) s b u q) p
  change (pushRelativeLeft F G φ ψ χ).f ((relativeFubiniInv R P L).f w) =
    (relativeFubiniInv R' P' L').f ((pushRelativeRight F G φ ψ χ).f w)
  have h1 : (relativeFubiniInv R P L).f w =
      tensorWord (L0.tensor P) R0 (scalarObj k) (scalarObj k) s b u
        (mapT false (L := P.left a) (L' := (L0.tensor P).left (scalarObj k))
          (BarReassociate.assocInsert L0 P (scalarObj k) t a p) s b q) :=
    associatorInv_word L0 P R0 (scalarObj k) (scalarObj k) t a s b u q p
  have h2 : (pushRelativeRight F G φ ψ χ).f w =
      tensorWord L0' (P'.tensor R0') (scalarObj k) (scalarObj k) t (F.obj a)
        (tensorWord P' R0' (F.obj a) (scalarObj k) s (G.obj b) ((χ.app b).f u)
          ((G.pushBarT (pushLeftSlice F G ψ a) s b).f q))
        ((F.pushBarT φ t a).f p) := by
    change (F.pushBarTensor (pushContractRight F G ψ χ) φ).f
      (barLayerIncl (contractRight P R) L t
        (layerGen (contractRight P R) (barT L t) a
          (barLayerIncl R (P.left a) s (layerGen R (barT (P.left a) s) b u q)) p)) = _
    rw [F.pushBarTensor_incl, F.pushBarLayer_gen]
    change barLayerIncl (contractRight P' R') L' t
      (layerGen (contractRight P' R') (barT L' t) (F.obj a)
        ((G.pushBarTensor χ (pushLeftSlice F G ψ a)).f
          (barLayerIncl R (P.left a) s (layerGen R (barT (P.left a) s) b u q)))
        ((F.pushBarT φ t a).f p)) = _
    rw [G.pushBarTensor_incl, G.pushBarLayer_gen]
    rfl
  rw [h1, h2]
  have h3 := associatorInv_word L0' P' R0' (scalarObj k) (scalarObj k)
    t (F.obj a) s (G.obj b) ((χ.app b).f u) ((G.pushBarT (pushLeftSlice F G ψ a) s b).f q)
    ((F.pushBarT φ t a).f p)
  change (G.pushBarTensor χ (pushContractLeft F G φ ψ)).f
      (barLayerIncl R (contractLeft L P) s (layerGen R (barT (contractLeft L P) s) b u _)) = _
  rw [G.pushBarTensor_incl, G.pushBarLayer_gen]
  refine Eq.trans ?_ h3.symm
  exact congrArg (tensorWord (L0'.tensor P') R0' (scalarObj k) (scalarObj k) s (G.obj b)
    ((χ.app b).f u)) (pushBarT_mapT_assocInsert F G φ ψ t a p s b q)

/-- Relative Fubini commutes strictly with bar-map pushforwards on all bar lengths
(Route S K.9c; F l.427–438, 661–662). -/
theorem relativeFubini_push {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R')) :
    (relativeFubini R' P' L').comp (pushRelativeLeft F G φ ψ χ) =
      (pushRelativeRight F G φ ψ χ).comp (relativeFubini R P L) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  have hinv := LinearMap.congr_fun
    (congrArg GComplex.Hom.f (relativeFubiniInv_push F G φ ψ χ)) ((relativeFubini R P L).f x)
  change (pushRelativeLeft F G φ ψ χ).f ((relativeFubiniInv R P L).f ((relativeFubini R P L).f x)) =
    (relativeFubiniInv R' P' L').f ((pushRelativeRight F G φ ψ χ).f ((relativeFubini R P L).f x))
    at hinv
  rw [relativeFubini_applyInv] at hinv
  have h := congrArg (relativeFubini R' P' L').f hinv
  rw [relativeFubini_invApply] at h
  exact h

/-- Length-zero formula for `pushRelativeLeft`. -/
theorem pushRelativeLeft_pair {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R'))
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (pushRelativeLeft F G φ ψ χ).f
        ((barPair R (contractLeft L P) b).f (u ⊗ₜ[k] (barPair (P.right b) L a).f (v ⊗ₜ[k] w))) =
      (barPair R' (contractLeft L' P') (G.obj b)).f
        ((χ.app b).f u ⊗ₜ[k]
          (barPair (P'.right (G.obj b)) L' (F.obj a)).f ((ψ.app a b).f v ⊗ₜ[k] (φ.app a).f w)) := by
  rw [pushRelativeLeft, G.pushBarTensor_pair]
  exact congrArg (fun z => (barPair R' (contractLeft L' P') (G.obj b)).f ((χ.app b).f u ⊗ₜ[k] z))
    (F.pushBarTensor_pair (pushRightSlice F G ψ b) φ a v w)

/-- Length-zero formula for `pushRelativeRight`. -/
theorem pushRelativeRight_pair {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R'))
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (pushRelativeRight F G φ ψ χ).f
        ((barPair (contractRight P R) L a).f ((barPair R (P.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (barPair (contractRight P' R') L' (F.obj a)).f
        ((barPair R' (P'.left (F.obj a)) (G.obj b)).f ((χ.app b).f u ⊗ₜ[k] (ψ.app a b).f v) ⊗ₜ[k]
          (φ.app a).f w) := by
  rw [pushRelativeRight, F.pushBarTensor_pair]
  exact congrArg (fun z => (barPair (contractRight P' R') L' (F.obj a)).f (z ⊗ₜ[k] (φ.app a).f w))
    (G.pushBarTensor_pair χ (pushLeftSlice F G ψ a) b u v)

/-- Horizontal coefficient stacking on the left-contracted side of a two-cut relative bar,
combining the external two-sided shuffle on both seams with pushforward along `(F, G)`
(Route S K.9c; F l.549–576). -/
theorem stackRelativeLeft {C₁ C₂ C₃ D₁ D₂ D₃ : DGCat k}
    (F : DGFunctor (C₁.tensor C₂) C₃) (G : DGFunctor (D₁.tensor D₂) D₃)
    {L₁ : C₁.LeftModule} {L₂ : C₂.LeftModule} {L₃ : C₃.LeftModule}
    {P₁ : Bimodule C₁ D₁} {P₂ : Bimodule C₂ D₂} {P₃ : Bimodule C₃ D₃}
    {R₁ : D₁.RightModule} {R₂ : D₂.RightModule} {R₃ : D₃.RightModule}
    (φ : (L₁.boxtimes L₂).Hom (F.restrictLeft L₃))
    (ψ : Bimodule.Hom (P₁.boxtimes P₂) ((P₃.restrictSource F).restrictTarget G))
    (χ : (R₁.boxtimes R₂).Hom (G.restrictRight R₃))
    (a₁ : C₁.Obj) (a₂ : C₂.Obj) (b₁ : D₁.Obj) (b₂ : D₂.Obj)
    (u₁ : (R₁.obj b₁).V) (v₁ : (P₁.obj a₁ b₁).V) (w₁ : (L₁.obj a₁).V)
    (u₂ : (R₂.obj b₂).V) (v₂ : (P₂.obj a₂ b₂).V) (w₂ : (L₂.obj a₂).V)
    {hv₁ qv₁ hw₁ qw₁ hu₂ qu₂ hv₂ qv₂ : ℤ}
    (hv₁_mem : v₁ ∈ (P₁.obj a₁ b₁).deg hv₁ qv₁) (hw₁_mem : w₁ ∈ (L₁.obj a₁).deg hw₁ qw₁)
    (hu₂_mem : u₂ ∈ (R₂.obj b₂).deg hu₂ qu₂) (hv₂_mem : v₂ ∈ (P₂.obj a₂ b₂).deg hv₂ qv₂) :
    (pushRelativeLeft F G φ ψ χ).f
        ((barPair (R₁.boxtimes R₂) (contractLeft (L₁.boxtimes L₂) (P₁.boxtimes P₂)) (b₁, b₂)).f
          ((u₁ ⊗ₜ[k] u₂) ⊗ₜ[k]
            (barTensorShuffle (P₁.right b₁) (P₂.right b₂) L₁ L₂).f
              ((barPair (P₁.right b₁) L₁ a₁).f (v₁ ⊗ₜ[k] w₁) ⊗ₜ[k]
                (barPair (P₂.right b₂) L₂ a₂).f (v₂ ⊗ₜ[k] w₂)))) =
      (Int.negOnePow (hw₁ * hv₂) : ℤ) •
        (barPair R₃ (contractLeft L₃ P₃) (G.obj (b₁, b₂))).f
          ((χ.app (b₁, b₂)).f (u₁ ⊗ₜ[k] u₂) ⊗ₜ[k]
            (barPair (P₃.right (G.obj (b₁, b₂))) L₃ (F.obj (a₁, a₂))).f
              ((ψ.app (a₁, a₂) (b₁, b₂)).f (v₁ ⊗ₜ[k] v₂) ⊗ₜ[k]
                (φ.app (a₁, a₂)).f (w₁ ⊗ₜ[k] w₂))) := by
  have _ := hv₁_mem; have _ := hu₂_mem
  rw [barTensorShuffle_pair (P₁.right b₁) (P₂.right b₂) L₁ L₂ a₁ a₂ v₁ w₂ hw₁_mem hv₂_mem,
    tmul_zsmul_local, map_zsmul, map_zsmul]
  exact congrArg ((Int.negOnePow (hw₁ * hv₂) : ℤ) • ·)
    (pushRelativeLeft_pair F G φ ψ χ (a₁, a₂) (b₁, b₂)
      (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) (w₁ ⊗ₜ[k] w₂))

/-- Strict compatibility of `relativeFubini` with horizontal coefficient stacking on
length-zero pairs, retaining all three Koszul interchange signs (Route S K.9c; F l.549–576). -/
theorem relativeFubini_stack_pair {C₁ C₂ C₃ D₁ D₂ D₃ : DGCat k}
    (F : DGFunctor (C₁.tensor C₂) C₃) (G : DGFunctor (D₁.tensor D₂) D₃)
    {L₁ : C₁.LeftModule} {L₂ : C₂.LeftModule} {L₃ : C₃.LeftModule}
    {P₁ : Bimodule C₁ D₁} {P₂ : Bimodule C₂ D₂} {P₃ : Bimodule C₃ D₃}
    {R₁ : D₁.RightModule} {R₂ : D₂.RightModule} {R₃ : D₃.RightModule}
    (φ : (L₁.boxtimes L₂).Hom (F.restrictLeft L₃))
    (ψ : Bimodule.Hom (P₁.boxtimes P₂) ((P₃.restrictSource F).restrictTarget G))
    (χ : (R₁.boxtimes R₂).Hom (G.restrictRight R₃))
    (a₁ : C₁.Obj) (a₂ : C₂.Obj) (b₁ : D₁.Obj) (b₂ : D₂.Obj)
    (u₁ : (R₁.obj b₁).V) {v₁ : (P₁.obj a₁ b₁).V} {w₁ : (L₁.obj a₁).V}
    {u₂ : (R₂.obj b₂).V} {v₂ : (P₂.obj a₂ b₂).V} (w₂ : (L₂.obj a₂).V)
    {hv₁ qv₁ hw₁ qw₁ hu₂ qu₂ hv₂ qv₂ : ℤ}
    (hv₁_mem : v₁ ∈ (P₁.obj a₁ b₁).deg hv₁ qv₁) (hw₁_mem : w₁ ∈ (L₁.obj a₁).deg hw₁ qw₁)
    (hu₂_mem : u₂ ∈ (R₂.obj b₂).deg hu₂ qu₂) (hv₂_mem : v₂ ∈ (P₂.obj a₂ b₂).deg hv₂ qv₂) :
    (relativeFubini R₃ P₃ L₃).f
      ((Int.negOnePow ((hv₁ + hw₁) * hu₂) : ℤ) •
        (pushRelativeLeft F G φ ψ χ).f
          ((barPair (R₁.boxtimes R₂) (contractLeft (L₁.boxtimes L₂) (P₁.boxtimes P₂)) (b₁, b₂)).f
            ((u₁ ⊗ₜ[k] u₂) ⊗ₜ[k]
              (barTensorShuffle (P₁.right b₁) (P₂.right b₂) L₁ L₂).f
                ((barPair (P₁.right b₁) L₁ a₁).f (v₁ ⊗ₜ[k] w₁) ⊗ₜ[k]
                  (barPair (P₂.right b₂) L₂ a₂).f (v₂ ⊗ₜ[k] w₂))))) =
    (Int.negOnePow (hw₁ * (hu₂ + hv₂)) : ℤ) •
      (pushRelativeRight F G φ ψ χ).f
        ((barPair (contractRight (P₁.boxtimes P₂) (R₁.boxtimes R₂)) (L₁.boxtimes L₂) (a₁, a₂)).f
          ((barTensorShuffle R₁ R₂ (P₁.left a₁) (P₂.left a₂)).f
            ((barPair R₁ (P₁.left a₁) b₁).f (u₁ ⊗ₜ[k] v₁) ⊗ₜ[k]
              (barPair R₂ (P₂.left a₂) b₂).f (u₂ ⊗ₜ[k] v₂)) ⊗ₜ[k]
            (w₁ ⊗ₜ[k] w₂))) := by
  rw [map_zsmul, stackRelativeLeft F G φ ψ χ a₁ a₂ b₁ b₂ u₁ v₁ w₁ u₂ v₂ w₂
      hv₁_mem hw₁_mem hu₂_mem hv₂_mem,
    map_zsmul, relativeFubini_pair,
    barTensorShuffle_pair R₁ R₂ (P₁.left a₁) (P₂.left a₂) b₁ b₂ u₁ v₂ hv₁_mem hu₂_mem,
    zsmul_tmul_local, map_zsmul, map_zsmul]
  have hR := pushRelativeRight_pair F G φ ψ χ (a₁, a₂) (b₁, b₂)
    (u₁ ⊗ₜ[k] u₂) (v₁ ⊗ₜ[k] v₂) (w₁ ⊗ₜ[k] w₂)
  erw [hR]
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Units.val_mul, ← Int.negOnePow_add]
  have hexp : (hv₁ + hw₁) * hu₂ + hw₁ * hv₂ = hw₁ * (hu₂ + hv₂) + hv₁ * hu₂ := by ring
  rw [hexp]

/-- Naturality of `exteriorFubini` in the middle bimodule coefficient (Route S K.9c). -/
theorem exteriorFubini_natural {A : DGBicat k}
    (L : A.LeftFamily) (R : A.RightFamily) {p₁ q₁ p₂ q₂ : A.Conf}
    (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    {P P' : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)} (ψ : Bimodule.Hom P P') :
    (exteriorFubini L R y x P').comp
        (((Hom.id (L.exteriorCoefficient y)).tensor ψ).tensor
          (Hom.id (R.exteriorCoefficient x))) =
      ((Hom.id (L.exteriorCoefficient y)).tensor
          (ψ.tensor (Hom.id (R.exteriorCoefficient x)))).comp
        (exteriorFubini L R y x P) :=
  associatorHom_natural (Hom.id (L.exteriorCoefficient y)) ψ (Hom.id (R.exteriorCoefficient x))

/-- Length-zero pair formula for `exteriorFubini` at exterior objects `(y', x')`. -/
theorem exteriorFubini_pair {A : DGBicat k}
    (L : A.LeftFamily) (R : A.RightFamily) {p₁ q₁ p₂ q₂ : A.Conf}
    (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj)
    (a : (A.Cat p₁ q₁).Obj) (b : (A.Cat p₂ q₂).Obj)
    (u : ((R.homModule x x').obj b).V) (v : (P.obj a b).V) (w : ((L.homModule y' y).obj a).V) :
    ((exteriorFubini L R y x P).app y' x').f
        ((barPair (R.homModule x x') (contractLeft (L.homModule y' y) P) b).f
          (u ⊗ₜ[k] (barPair (P.right b) (L.homModule y' y) a).f (v ⊗ₜ[k] w))) =
      (barPair (contractRight P (R.homModule x x')) (L.homModule y' y) a).f
        ((barPair (R.homModule x x') (P.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w) := by
  rw [exteriorFubini_app]
  exact relativeFubini_pair (R.homModule x x') P (L.homModule y' y) a b u v w

/-- Strict compatibility of `exteriorFubini` with horizontal coefficient stacking on
length-zero pairs at exterior objects (Route S K.9c; F l.549–576). -/
theorem exteriorFubini_stack_pair {A : DGBicat k}
    (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ p₂ p₃ q₁ q₂ q₃ : A.Conf}
    (y₁ : (L.Cat p₁).Obj) (y₂ : (L.Cat p₂).Obj) (y₃ : (L.Cat p₃).Obj)
    (x₁ : (R.Cat q₁).Obj) (x₂ : (R.Cat q₂).Obj) (x₃ : (R.Cat q₃).Obj)
    (P₁ : Bimodule (A.Cat p₁ p₂) (A.Cat q₁ q₂))
    (P₂ : Bimodule (A.Cat p₂ p₃) (A.Cat q₂ q₃))
    (P₃ : Bimodule (A.Cat p₁ p₃) (A.Cat q₁ q₃))
    (ψ : Bimodule.Hom (P₁.boxtimes P₂)
      ((P₃.restrictSource (A.hcomp p₁ p₂ p₃)).restrictTarget (A.hcomp q₁ q₂ q₃)))
    (a₁ : (A.Cat p₁ p₂).Obj) (a₂ : (A.Cat p₂ p₃).Obj)
    (b₁ : (A.Cat q₁ q₂).Obj) (b₂ : (A.Cat q₂ q₃).Obj)
    (u₁ : ((R.homModule x₁ x₂).obj b₁).V) {v₁ : (P₁.obj a₁ b₁).V}
    {w₁ : ((L.homModule y₁ y₂).obj a₁).V}
    {u₂ : ((R.homModule x₂ x₃).obj b₂).V} {v₂ : (P₂.obj a₂ b₂).V}
    (w₂ : ((L.homModule y₂ y₃).obj a₂).V)
    {hv₁ qv₁ hw₁ qw₁ hu₂ qu₂ hv₂ qv₂ : ℤ}
    (hv₁_mem : v₁ ∈ (P₁.obj a₁ b₁).deg hv₁ qv₁)
    (hw₁_mem : w₁ ∈ ((L.homModule y₁ y₂).obj a₁).deg hw₁ qw₁)
    (hu₂_mem : u₂ ∈ ((R.homModule x₂ x₃).obj b₂).deg hu₂ qu₂)
    (hv₂_mem : v₂ ∈ (P₂.obj a₂ b₂).deg hv₂ qv₂) :
    ((exteriorFubini L R y₃ x₁ P₃).app y₁ x₃).f
      ((Int.negOnePow ((hv₁ + hw₁) * hu₂) : ℤ) •
        (pushRelativeLeft (A.hcomp p₁ p₂ p₃) (A.hcomp q₁ q₂ q₃)
            (L.composeModule y₁ y₂ y₃) ψ (R.composeModule x₁ x₂ x₃)).f
          ((barPair ((R.homModule x₁ x₂).boxtimes (R.homModule x₂ x₃))
              (contractLeft ((L.homModule y₁ y₂).boxtimes (L.homModule y₂ y₃)) (P₁.boxtimes P₂))
              (b₁, b₂)).f
            ((u₁ ⊗ₜ[k] u₂) ⊗ₜ[k]
              (barTensorShuffle (P₁.right b₁) (P₂.right b₂)
                (L.homModule y₁ y₂) (L.homModule y₂ y₃)).f
                ((barPair (P₁.right b₁) (L.homModule y₁ y₂) a₁).f (v₁ ⊗ₜ[k] w₁) ⊗ₜ[k]
                  (barPair (P₂.right b₂) (L.homModule y₂ y₃) a₂).f (v₂ ⊗ₜ[k] w₂))))) =
    (Int.negOnePow (hw₁ * (hu₂ + hv₂)) : ℤ) •
      (pushRelativeRight (A.hcomp p₁ p₂ p₃) (A.hcomp q₁ q₂ q₃)
          (L.composeModule y₁ y₂ y₃) ψ (R.composeModule x₁ x₂ x₃)).f
        ((barPair (contractRight (P₁.boxtimes P₂)
            ((R.homModule x₁ x₂).boxtimes (R.homModule x₂ x₃)))
            ((L.homModule y₁ y₂).boxtimes (L.homModule y₂ y₃)) (a₁, a₂)).f
          ((barTensorShuffle (R.homModule x₁ x₂) (R.homModule x₂ x₃)
            (P₁.left a₁) (P₂.left a₂)).f
            ((barPair (R.homModule x₁ x₂) (P₁.left a₁) b₁).f (u₁ ⊗ₜ[k] v₁) ⊗ₜ[k]
              (barPair (R.homModule x₂ x₃) (P₂.left a₂) b₂).f (u₂ ⊗ₜ[k] v₂)) ⊗ₜ[k]
            (w₁ ⊗ₜ[k] w₂))) := by
  rw [exteriorFubini_app]
  exact relativeFubini_stack_pair (A.hcomp p₁ p₂ p₃) (A.hcomp q₁ q₂ q₃)
    (L.composeModule y₁ y₂ y₃) ψ (R.composeModule x₁ x₂ x₃)
    a₁ a₂ b₁ b₂ u₁ w₂ hv₁_mem hw₁_mem hu₂_mem hv₂_mem

/-- Canonical strict left-module identification between `contractLeft (P₁.left (scalarObj k)) Q`
and `(P₁.tensor Q).left (scalarObj k)` for any scalar-source bimodule `P₁`. -/
def leftSliceContractId {D E : DGCat k}
    (P₁ : Bimodule (DGCat.scalar k) D) (Q : Bimodule D E) :
    (contractLeft (P₁.left (scalarObj k)) Q).Hom ((P₁.tensor Q).left (scalarObj k)) where
  app _ := GComplex.Hom.id _
  natural a b f x :=
    ((TensorProduct.lift.tmul
      (f' := (ofLeftModule (P₁.left (scalarObj k))).barActL Q (scalarObj k) a b) f x).trans
      (Bimodule.barActL_apply (ofLeftModule (P₁.left (scalarObj k))) Q (scalarObj k) a b f x)).trans
      ((TensorProduct.lift.tmul (f' := P₁.barActL Q (scalarObj k) a b) f x).trans
        (Bimodule.barActL_apply P₁ Q (scalarObj k) a b f x)).symm

/-- Inverse of `leftSliceContractId`. -/
def leftSliceContractIdInv {D E : DGCat k}
    (P₁ : Bimodule (DGCat.scalar k) D) (Q : Bimodule D E) :
    ((P₁.tensor Q).left (scalarObj k)).Hom (contractLeft (P₁.left (scalarObj k)) Q) where
  app _ := GComplex.Hom.id _
  natural a b f x :=
    ((TensorProduct.lift.tmul (f' := P₁.barActL Q (scalarObj k) a b) f x).trans
      (Bimodule.barActL_apply P₁ Q (scalarObj k) a b f x)).trans
      ((TensorProduct.lift.tmul
        (f' := (ofLeftModule (P₁.left (scalarObj k))).barActL Q (scalarObj k) a b) f x).trans
        (Bimodule.barActL_apply (ofLeftModule (P₁.left (scalarObj k))) Q
          (scalarObj k) a b f x)).symm

/-- Canonical strict left-module identification between nested `contractLeft` and the
left slice of the iterated bimodule composite (Route S K.9c). -/
def contractLeftAssocId {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) :
    (contractLeft (contractLeft L P) Q).Hom
      ((((ofLeftModule L).tensor P).tensor Q).left (scalarObj k)) :=
  leftSliceContractId ((ofLeftModule L).tensor P) Q

/-- Inverse of `contractLeftAssocId` (Route S K.9c). -/
def contractLeftAssocIdInv {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) :
    ((((ofLeftModule L).tensor P).tensor Q).left (scalarObj k)).Hom
      (contractLeft (contractLeft L P) Q) :=
  leftSliceContractIdInv ((ofLeftModule L).tensor P) Q

/-- Left-module associator reassociating nested left seam contractions (Route S K.9c). -/
def contractLeftAssoc {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) :
    (contractLeft (contractLeft L P) Q).Hom (contractLeft L (P.tensor Q)) :=
  ((associatorHom (ofLeftModule L) P Q).left (scalarObj k)).comp (contractLeftAssocId L P Q)

/-- Inverse left-module associator for nested left seam contractions (Route S K.9c). -/
def contractLeftAssocInv {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) :
    (contractLeft L (P.tensor Q)).Hom (contractLeft (contractLeft L P) Q) :=
  (contractLeftAssocIdInv L P Q).comp ((associatorInvHom (ofLeftModule L) P Q).left (scalarObj k))

/-- Right-module associator reassociating nested right seam contractions (Route S K.9c). -/
def contractRightAssoc {C D E : DGCat k}
    (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    (contractRight (P.tensor Q) R).Hom (contractRight P (contractRight Q R)) :=
  (associatorHom P Q (ofRightModule R)).right (scalarObj k)

/-- Inverse right-module associator for nested right seam contractions (Route S K.9c). -/
def contractRightAssocInv {C D E : DGCat k}
    (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    (contractRight P (contractRight Q R)).Hom (contractRight (P.tensor Q) R) :=
  (associatorInvHom P Q (ofRightModule R)).right (scalarObj k)

private theorem barMap_gen_local {C : DGCat k} {L L' : C.LeftModule}
    (R : C.RightModule) (φ : L.Hom L') (s : ℕ) (c : C.Obj)
    (u : (R.obj c).V) (p : (barT L s c).V) :
    (barMap R φ).f (barLayerIncl R L s (layerGen R (barT L s) c u p)) =
      barLayerIncl R L' s (layerGen R (barT L' s) c u
        (mapT false (L := L) (L' := L') (fun d => (φ.app d).f) s c p)) := by
  change barMapV false R (fun d => (φ.app d).f)
    (barLayerIncl R L s (layerGen R (barT L s) c u p)) = _
  rw [barMapV_incl]
  change (barLayerIncl R L' s)
      (mapLayerW false R (mapT false (L := L) (L' := L') (fun d => (φ.app d).f) s)
        (layerGen R (barT L s) c u p)) = _
  rw [mapLayerW_gen, par_false]

private theorem barMap_comp_local {C : DGCat k} {L₀ L₁ L₂ : C.LeftModule}
    (R : C.RightModule) (φ : L₀.Hom L₁) (ψ : L₁.Hom L₂) :
    barMap R (ψ.comp φ) = (barMap R ψ).comp (barMap R φ) :=
  GComplex.Hom.ext (LinearMap.ext fun x => (barMapV_comp false false R _ _ x).symm)

private theorem tensor_id_right_app {C D E : DGCat k}
    {P P' : Bimodule C D} (φ : Hom P P') (Q : Bimodule D E) (c : C.Obj) (e : E.Obj) :
    (φ.tensor (Hom.id Q)).app c e = barMap (Q.right e) (φ.left c) :=
  GComplex.Hom.ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (barMapFirst_id (Q.right e) (P'.left c))
      ((barMap (Q.right e) (φ.left c)).f x))

private theorem tensor_id_left_app {C D E : DGCat k}
    (P : Bimodule C D) {Q Q' : Bimodule D E} (ψ : Hom Q Q') (c : C.Obj) (e : E.Obj) :
    ((Hom.id P).tensor ψ).app c e = barMapRight (ψ.right e) (P.left c) :=
  GComplex.Hom.ext (LinearMap.ext fun x =>
    congrArg (barMapFirst (M := Q.right e) (M' := Q'.right e)
      (fun d => (ψ.app d e).f) (P.left c)) (barMapV_id (Q.right e) x))

private theorem mapT_congr_local {C : DGCat k} {L L' : C.LeftModule}
    {φ ψ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V} (h : ∀ c x, φ c x = ψ c x) :
    ∀ s c x, mapT false (L := L) (L' := L') φ s c x = mapT false (L := L) (L' := L') ψ s c x
  | 0, c, x => h c x
  | s + 1, c, x => mapStep_congr false (mapT_congr_local h s) c x

private theorem barMap_leftSliceContractId_inv {D E : DGCat k}
    (P₁ : Bimodule (DGCat.scalar k) D) (Q : Bimodule D E) (R : E.RightModule) :
    (barMap R (leftSliceContractIdInv P₁ Q)).comp (barMap R (leftSliceContractId P₁ Q)) =
      GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  have h := barMapV_comp false false R (L := contractLeft (P₁.left (scalarObj k)) Q)
    (L' := (P₁.tensor Q).left (scalarObj k))
    (L'' := contractLeft (P₁.left (scalarObj k)) Q)
    (fun _ => LinearMap.id) (fun _ => LinearMap.id) x
  exact h.trans (barMapV_id R x)

private theorem relativeFubiniInv_eq_barAssocInv_left_aux {D E : DGCat k}
    (P₁ : Bimodule (DGCat.scalar k) D) (Q : Bimodule D E) (R : E.RightModule) :
    relativeFubiniInv R Q (P₁.left (scalarObj k)) =
      (barMap R (leftSliceContractIdInv P₁ Q)).comp
        (barAssocInv P₁ Q (ofRightModule R) (scalarObj k) (scalarObj k)) := by
  refine GComplex.Hom.ext (tensorWord_ext (P := ofLeftModule (P₁.left (scalarObj k)))
    (Q := Q.tensor (ofRightModule R)) (c := scalarObj k) (e := scalarObj k) fun t d y p => ?_)
  refine LinearMap.congr_fun (tensorWord_ext (P := Q) (Q := ofRightModule R)
    (c := d) (e := scalarObj k)
    (a := (relativeFubiniInv R Q (P₁.left (scalarObj k))).f ∘ₗ
      BarReassociate.assocInsert (ofLeftModule (P₁.left (scalarObj k)))
        (Q.tensor (ofRightModule R)) (scalarObj k) t d p (scalarObj k))
    (b := ((barMap R (leftSliceContractIdInv P₁ Q)).comp
        (barAssocInv P₁ Q (ofRightModule R) (scalarObj k) (scalarObj k))).f ∘ₗ
      BarReassociate.assocInsert P₁
        (Q.tensor (ofRightModule R)) (scalarObj k) t d p (scalarObj k))
    (fun s e r q => ?_)) y
  have hL := associatorInv_word (ofLeftModule (P₁.left (scalarObj k))) Q (ofRightModule R)
    (scalarObj k) (scalarObj k) t d s e r q p
  have hR := associatorInv_word P₁ Q (ofRightModule R)
    (scalarObj k) (scalarObj k) t d s e r q p
  have hb := barMap_gen_local R (leftSliceContractIdInv P₁ Q) s e r
    (mapT false (L := Q.left d) (L' := (P₁.tensor Q).left (scalarObj k))
      (fun e' => BarReassociate.assocInsert P₁ Q (scalarObj k) t d p e') s e q)
  have hcomp :
      mapT false (L := (P₁.tensor Q).left (scalarObj k))
        (L' := contractLeft (P₁.left (scalarObj k)) Q)
        (fun e' => ((leftSliceContractIdInv P₁ Q).app e').f) s e
        (mapT false (L := Q.left d) (L' := (P₁.tensor Q).left (scalarObj k))
          (fun e' => BarReassociate.assocInsert P₁ Q (scalarObj k) t d p e') s e q) =
      mapT false (L := Q.left d) (L' := contractLeft (P₁.left (scalarObj k)) Q)
        (fun e' => BarReassociate.assocInsert (ofLeftModule (P₁.left (scalarObj k))) Q
          (scalarObj k) t d p e') s e q :=
    (mapT_comp false false
      (L := Q.left d) (L' := (P₁.tensor Q).left (scalarObj k))
      (L'' := contractLeft (P₁.left (scalarObj k)) Q)
      (fun e' => ((leftSliceContractIdInv P₁ Q).app e').f)
      (fun e' => BarReassociate.assocInsert P₁ Q (scalarObj k) t d p e') s e q).trans
      (mapT_congr_local (L := Q.left d) (L' := contractLeft (P₁.left (scalarObj k)) Q)
        (fun _ _ => rfl) s e q)
  exact hL.trans ((congrArg (fun u => barLayerIncl R (contractLeft (P₁.left (scalarObj k)) Q) s
    (layerGen R (barT (contractLeft (P₁.left (scalarObj k)) Q) s) e r u)) hcomp.symm).trans
    (hb.symm.trans (congrArg (barMap R (leftSliceContractIdInv P₁ Q)).f hR).symm))

private theorem relativeFubiniInv_eq_barAssocInv_left {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    relativeFubiniInv R Q (contractLeft L P) =
      (barMap R (contractLeftAssocIdInv L P Q)).comp
        (barAssocInv ((ofLeftModule L).tensor P) Q (ofRightModule R)
          (scalarObj k) (scalarObj k)) :=
  relativeFubiniInv_eq_barAssocInv_left_aux ((ofLeftModule L).tensor P) Q R

private theorem barMap_contractLeftAssocId_inv {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    (barMap R (contractLeftAssocIdInv L P Q)).comp (barMap R (contractLeftAssocId L P Q)) =
      GComplex.Hom.id _ :=
  barMap_leftSliceContractId_inv ((ofLeftModule L).tensor P) Q R

private theorem relativeFubiniInv_eq_barAssocInv_right {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    relativeFubiniInv (contractRight Q R) P L =
      barAssocInv (ofLeftModule L) P (Q.tensor (ofRightModule R)) (scalarObj k) (scalarObj k) := by
  refine GComplex.Hom.ext (tensorWord_ext (P := ofLeftModule L)
    (Q := P.tensor (ofRightModule (contractRight Q R))) (c := scalarObj k) (e := scalarObj k)
    fun t d y p => ?_)
  refine LinearMap.congr_fun (tensorWord_ext (P := P) (Q := ofRightModule (contractRight Q R))
    (c := d) (e := scalarObj k)
    (a := (relativeFubiniInv (contractRight Q R) P L).f ∘ₗ
      BarReassociate.assocInsert (ofLeftModule L)
        (P.tensor (ofRightModule (contractRight Q R))) (scalarObj k) t d p (scalarObj k))
    (b := (barAssocInv (ofLeftModule L) P (Q.tensor (ofRightModule R))
        (scalarObj k) (scalarObj k)).f ∘ₗ
      BarReassociate.assocInsert (ofLeftModule L)
        (P.tensor (Q.tensor (ofRightModule R))) (scalarObj k) t d p (scalarObj k))
    (fun s e r q => ?_)) y
  exact (associatorInv_word (ofLeftModule L) P (ofRightModule (contractRight Q R))
    (scalarObj k) (scalarObj k) t d s e r q p).trans
    (associatorInv_word (ofLeftModule L) P (Q.tensor (ofRightModule R))
      (scalarObj k) (scalarObj k) t d s e r q p).symm

private theorem relativeFubini_eq_barAssoc_left {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    relativeFubini R Q (contractLeft L P) =
      (barAssoc ((ofLeftModule L).tensor P) Q (ofRightModule R) (scalarObj k) (scalarObj k)).comp
        (barMap R (contractLeftAssocId L P Q)) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  let y := (barMap R (contractLeftAssocId L P Q)).f x
  have h1 := barAssoc_apply_inv ((ofLeftModule L).tensor P) Q (ofRightModule R)
    (scalarObj k) (scalarObj k) y
  have h2 : (relativeFubiniInv R Q (contractLeft L P)).f
      ((barAssoc ((ofLeftModule L).tensor P) Q (ofRightModule R) (scalarObj k) (scalarObj k)).f y) =
      x := by
    rw [relativeFubiniInv_eq_barAssocInv_left]
    change (barMap R (contractLeftAssocIdInv L P Q)).f
      ((barAssocInv ((ofLeftModule L).tensor P) Q (ofRightModule R) (scalarObj k) (scalarObj k)).f
        ((barAssoc ((ofLeftModule L).tensor P) Q (ofRightModule R)
          (scalarObj k) (scalarObj k)).f y)) = x
    rw [h1]
    exact LinearMap.congr_fun
      (congrArg GComplex.Hom.f (barMap_contractLeftAssocId_inv L P Q R)) x
  exact (congrArg (relativeFubini R Q (contractLeft L P)).f h2.symm).trans
    (relativeFubini_invApply R Q (contractLeft L P) _)

private theorem relativeFubini_eq_barAssoc_right {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    relativeFubini (contractRight Q R) P L =
      barAssoc (ofLeftModule L) P (Q.tensor (ofRightModule R)) (scalarObj k) (scalarObj k) := by
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  have h1 := barAssoc_apply_inv (ofLeftModule L) P (Q.tensor (ofRightModule R))
    (scalarObj k) (scalarObj k) x
  have h2 : (relativeFubiniInv (contractRight Q R) P L).f
      ((barAssoc (ofLeftModule L) P (Q.tensor (ofRightModule R)) (scalarObj k) (scalarObj k)).f x) =
      x := by
    rw [relativeFubiniInv_eq_barAssocInv_right]
    exact h1
  exact (congrArg (relativeFubini (contractRight Q R) P L).f h2.symm).trans
    (relativeFubini_invApply (contractRight Q R) P L _)

/-- The 3-seam relative-cut pentagon relating the two routes of reassociating three
consecutive relative seams `(C, D, E)` (Route S K.9c; F l.299–311, 662–690). -/
theorem relativeFubini_pentagon {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    (relativeFubini (contractRight Q R) P L).comp (relativeFubini R Q (contractLeft L P)) =
      (barMapRight (contractRightAssoc P Q R) L).comp
        ((relativeFubini R (P.tensor Q) L).comp
          (barMap R (contractLeftAssoc L P Q))) := by
  have hp : (barAssoc (ofLeftModule L) P (Q.tensor (ofRightModule R))
        (scalarObj k) (scalarObj k)).comp
      (barAssoc ((ofLeftModule L).tensor P) Q (ofRightModule R) (scalarObj k) (scalarObj k)) =
    (((Hom.id (ofLeftModule L)).tensor (associatorHom P Q (ofRightModule R))).app
        (scalarObj k) (scalarObj k)).comp
      ((relativeFubini R (P.tensor Q) L).comp
        (((associatorHom (ofLeftModule L) P Q).tensor (Hom.id (ofRightModule R))).app
          (scalarObj k) (scalarObj k))) :=
    congrArg (fun f => f.app (scalarObj k) (scalarObj k))
      (associatorHom_pentagon (ofLeftModule L) P Q (ofRightModule R))
  rw [tensor_id_left_app, tensor_id_right_app] at hp
  rw [relativeFubini_eq_barAssoc_left, relativeFubini_eq_barAssoc_right]
  unfold contractLeftAssoc contractRightAssoc
  rw [barMap_comp_local]
  exact congrArg (fun f => f.comp (barMap R (contractLeftAssocId L P Q))) hp

/-- The inverse 3-seam relative-cut pentagon (Route S K.9c). -/
theorem relativeFubiniInv_pentagon {C D E : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (Q : Bimodule D E) (R : E.RightModule) :
    (relativeFubiniInv R Q (contractLeft L P)).comp (relativeFubiniInv (contractRight Q R) P L) =
      (barMap R (contractLeftAssocInv L P Q)).comp
        ((relativeFubiniInv R (P.tensor Q) L).comp
          (barMapRight (contractRightAssocInv P Q R) L)) := by
  have hp : (barAssocInv ((ofLeftModule L).tensor P) Q (ofRightModule R)
        (scalarObj k) (scalarObj k)).comp
      (barAssocInv (ofLeftModule L) P (Q.tensor (ofRightModule R)) (scalarObj k) (scalarObj k)) =
    (((associatorInvHom (ofLeftModule L) P Q).tensor (Hom.id (ofRightModule R))).app
        (scalarObj k) (scalarObj k)).comp
      ((relativeFubiniInv R (P.tensor Q) L).comp
        (((Hom.id (ofLeftModule L)).tensor (associatorInvHom P Q (ofRightModule R))).app
          (scalarObj k) (scalarObj k))) :=
    congrArg (fun f => f.app (scalarObj k) (scalarObj k))
      (associatorInvHom_pentagon (ofLeftModule L) P Q (ofRightModule R))
  rw [tensor_id_left_app, tensor_id_right_app] at hp
  rw [relativeFubiniInv_eq_barAssocInv_left, relativeFubiniInv_eq_barAssocInv_right]
  unfold contractLeftAssocInv contractRightAssocInv
  rw [barMap_comp_local]
  exact congrArg (fun f => (barMap R (contractLeftAssocIdInv L P Q)).comp f) hp

/-- The 3-seam relative-cut pentagon retaining both exterior dg categories and their
precomposition/postcomposition actions (Route S K.9c; F l.549–576, 662–690). -/
theorem exteriorFubini_pentagon {A : DGBicat k}
    (L : A.LeftFamily) (R : A.RightFamily) {p₁ q₁ p₂ q₂ p₃ q₃ : A.Conf}
    (y : (L.Cat q₁).Obj) (x : (R.Cat p₃).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (Q : Bimodule (A.Cat p₂ q₂) (A.Cat p₃ q₃)) :
    (associatorHom (L.exteriorCoefficient y) P (Q.tensor (R.exteriorCoefficient x))).comp
        (associatorHom ((L.exteriorCoefficient y).tensor P) Q (R.exteriorCoefficient x)) =
      ((Hom.id (L.exteriorCoefficient y)).tensor
          (associatorHom P Q (R.exteriorCoefficient x))).comp
        ((exteriorFubini L R y x (P.tensor Q)).comp
          ((associatorHom (L.exteriorCoefficient y) P Q).tensor
            (Hom.id (R.exteriorCoefficient x)))) :=
  associatorHom_pentagon (L.exteriorCoefficient y) P Q (R.exteriorCoefficient x)

end RelativeFubiniCoherence

section RelativeFubiniField

open Bimodule

variable {K : Type} [Field K]

private theorem comp_quasiIso {A B D : GComplex K} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  change Function.Bijective (g.comp f).mapH
  have e : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  rw [e]
  exact hg.comp hf

/-- Over a field, horizontal tensor of objectwise quasi-isomorphisms of strict dg bimodules
is an objectwise quasi-isomorphism (Route S K.9c; F l.214–216). -/
theorem tensor_app_quasiIso {C D E : DGCat K}
    {P P' : Bimodule C D} {Q Q' : Bimodule D E}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (hφ : ∀ c d, (φ.app c d).QuasiIso) (hψ : ∀ d e, (ψ.app d e).QuasiIso)
    (c : C.Obj) (e : E.Obj) :
    ((φ.tensor ψ).app c e).QuasiIso :=
  comp_quasiIso
    (barMap_quasiIso (Q.right e) (φ.left c) fun d => hφ c d)
    (barMapRight_quasiIso (ψ.right e) (P'.left c) fun d => hψ d e)

/-- Over a field, objectwise quasi-isomorphisms in all three coefficients induce a
quasi-isomorphism on the left-contracted side of `relativeFubini` (Route S K.9c). -/
theorem relativeFubiniMapLeft_quasiIso {C D : DGCat K}
    {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}
    (φ : L.Hom L') (ψ : Bimodule.Hom P P') (χ : R.Hom R')
    (hφ : ∀ a, (φ.app a).QuasiIso) (hψ : ∀ a b, (ψ.app a b).QuasiIso)
    (hχ : ∀ b, (χ.app b).QuasiIso) :
    (relativeFubiniMapLeft φ ψ χ).QuasiIso :=
  tensor_app_quasiIso ((ofLeftModuleHom φ).tensor ψ) (ofRightModuleHom χ)
    (fun _ b => tensor_app_quasiIso (ofLeftModuleHom φ) ψ
      (fun _ a => hφ a) hψ (scalarObj K) b)
    (fun b _ => hχ b) (scalarObj K) (scalarObj K)

/-- Over a field, objectwise quasi-isomorphisms in all three coefficients induce a
quasi-isomorphism on the right-contracted side of `relativeFubini` (Route S K.9c). -/
theorem relativeFubiniMapRight_quasiIso {C D : DGCat K}
    {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}
    (φ : L.Hom L') (ψ : Bimodule.Hom P P') (χ : R.Hom R')
    (hφ : ∀ a, (φ.app a).QuasiIso) (hψ : ∀ a b, (ψ.app a b).QuasiIso)
    (hχ : ∀ b, (χ.app b).QuasiIso) :
    (relativeFubiniMapRight φ ψ χ).QuasiIso :=
  tensor_app_quasiIso (ofLeftModuleHom φ) (ψ.tensor (ofRightModuleHom χ))
    (fun _ a => hφ a)
    (fun a _ => tensor_app_quasiIso ψ (ofRightModuleHom χ)
      hψ (fun b _ => hχ b) a (scalarObj K))
    (scalarObj K) (scalarObj K)

/-- Over a field, an objectwise quasi-isomorphism of the middle bimodule induces
objectwise quasi-isomorphisms on both sides of `exteriorFubini` (Route S K.9c). -/
theorem exteriorFubini_natural_quasiIso {A : DGBicat K}
    (L : A.LeftFamily) (R : A.RightFamily) {p₁ q₁ p₂ q₂ : A.Conf}
    (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    {P P' : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)} (ψ : Bimodule.Hom P P')
    (hψ : ∀ a b, (ψ.app a b).QuasiIso) (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj) :
    ((((Hom.id (L.exteriorCoefficient y)).tensor ψ).tensor
        (Hom.id (R.exteriorCoefficient x))).app y' x').QuasiIso ∧
    (((Hom.id (L.exteriorCoefficient y)).tensor
        (ψ.tensor (Hom.id (R.exteriorCoefficient x)))).app y' x').QuasiIso := by
  have hidL : ∀ (a : (L.Cat p₁).Obj) (b : (A.Cat p₁ q₁).Obj),
      ((Hom.id (L.exteriorCoefficient y)).app a b).QuasiIso :=
    fun a b => (GComplex.Hom.id ((L.exteriorCoefficient y).obj a b)).quasiIso_of_bijective
      Function.bijective_id
  have hidR : ∀ (a : (A.Cat p₂ q₂).Obj) (b : (R.Cat q₂).Obj),
      ((Hom.id (R.exteriorCoefficient x)).app a b).QuasiIso :=
    fun a b => (GComplex.Hom.id ((R.exteriorCoefficient x).obj a b)).quasiIso_of_bijective
      Function.bijective_id
  exact ⟨tensor_app_quasiIso ((Hom.id (L.exteriorCoefficient y)).tensor ψ)
      (Hom.id (R.exteriorCoefficient x))
      (fun a b => tensor_app_quasiIso (Hom.id _) ψ hidL hψ a b) hidR y' x',
    tensor_app_quasiIso (Hom.id (L.exteriorCoefficient y))
      (ψ.tensor (Hom.id (R.exteriorCoefficient x)))
      hidL (fun a b => tensor_app_quasiIso ψ (Hom.id _) hψ hidR a b) y' x'⟩

end RelativeFubiniField

/-! ## Section 5: K.11 — Mixed relative/cyclic cut hierarchy change -/

section MixedHierarchyChange

open Bimodule Trace

/-- View a strict bimodule map `φ : P → Q` as a trace pushforward coefficient along `id`. -/
def pushOfMap {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    Bimodule.Hom P ((Q.restrictSource (DGFunctor.id C)).restrictTarget (DGFunctor.id C)) where
  app := φ.app
  natural_right := φ.natural_right
  natural_left := φ.natural_left

private theorem pushBarT_id_eq_mapT {C : DGCat k} {L L' : C.LeftModule}
    (φ : L.Hom ((DGFunctor.id C).restrictLeft L')) :
    ∀ (n : ℕ) (c : C.Obj) (x : (barT L n c).V),
      ((DGFunctor.id C).pushBarT φ n c).f x =
        mapT false (L := L) (L' := L') (fun a => (φ.app a).f) n c x
  | 0, _, _ => rfl
  | n + 1, c, x => by
    refine LinearMap.congr_fun (barStep_ext
      (f := ((DGFunctor.id C).pushBarT φ (n + 1) c).f)
      (g := mapT false (L := L) (L' := L') (fun a => (φ.app a).f) (n + 1) c)
      fun b f y => ?_) x
    change ((DGFunctor.id C).pushBarT φ (n + 1) c).f (barGen C (barT L n) c b f y) =
      mapStep false (mapT false (L := L) (L' := L') (fun a => (φ.app a).f) n) c
        (barGen C (barT L n) c b f y)
    rw [(DGFunctor.id C).pushBarT_gen]
    erw [mapStep_gen, par_false]
    exact congrArg (barGen C (barT L' n) c b f) (pushBarT_id_eq_mapT φ n b y)

/-- `Trace.pushHom` along the identity seam functor equals `Trace.mapHom`. -/
theorem pushHom_pushOfMap {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    pushHom (pushOfMap φ) = mapHom φ := by
  refine GComplex.Hom.ext (LinearMap.ext ((normalize_surjective P).forall.2 fun x => ?_))
  change pushNormalized (pushOfMap φ) (normalize P x) = map φ (normalize P x)
  rw [pushNormalized_normalize]
  refine Eq.trans ?_ (LinearMap.congr_fun (normalize_rawMap φ) x)
  refine congrArg (normalize Q) ?_
  suffices h : (pushRaw (pushOfMap φ)).f = rawMap φ from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := rawLayerComplex P) fun n z => ?_
  change (pushRawInternal (pushOfMap φ)).f (GComplex.sumIncl (rawLayerComplex P) n z) =
    rawMap φ (GComplex.sumIncl (rawLayerComplex P) n z)
  rw [pushRawInternal_incl, rawMap_incl]
  refine congrArg (GComplex.sumIncl (rawLayerComplex Q) n) ?_
  refine LinearMap.congr_fun (GComplex.sum_ext (A := fun a => barT (P.left a) n a)
    (f := (pushRawLayer (pushOfMap φ) n).f) (g := rawLayerMap φ n) fun a y => ?_) z
  rw [pushRawLayer_incl, rawLayerMap_incl]
  exact congrArg (GComplex.sumIncl (fun a => barT (Q.left a) n a) a)
    (pushBarT_id_eq_mapT (pushLeft (pushOfMap φ) a) n a y)

/-- External tensor product of two strict bimodule maps on endobimodules. -/
def boxtimesHom {C D : DGCat k} {P P' : Bimodule C C} {Q Q' : Bimodule D D}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') :
    Bimodule.Hom (P.boxtimes Q) (P'.boxtimes Q') where
  app a b := (φ.app a.1 b.1).tensorMap (ψ.app a.2 b.2)
  natural_right a b d x f := by
    let lhs := ((φ.app a.1 d.1).tensorMap (ψ.app a.2 d.2)).f ∘ₗ
      (boxtimesRightActHom (P.right d.1) (Q.right d.2) a b).f
    let rhs := (boxtimesRightActHom (P'.right d.1) (Q'.right d.2) a b).f ∘ₗ
      TensorProduct.map ((φ.app b.1 d.1).tensorMap (ψ.app b.2 d.2)).f LinearMap.id
    suffices h : lhs = rhs from LinearMap.congr_fun h (x ⊗ₜ[k] f)
    refine GComplex.tensor_hom_ext₂ (P.obj b.1 d.1) (Q.obj b.2 d.2)
      (C.Hom a.1 b.1) (D.Hom a.2 b.2) fun _ _ hx₂ _ hf₁ _ _ _ x₁ x₂ f₁ f₂ _ hx₂_m hf₁_m _ => ?_
    change ((φ.app a.1 d.1).tensorMap (ψ.app a.2 d.2)).f
        ((boxtimesRightActHom (P.right d.1) (Q.right d.2) a b).f
          ((x₁ ⊗ₜ[k] x₂) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))) =
      (boxtimesRightActHom (P'.right d.1) (Q'.right d.2) a b).f
        ((((φ.app b.1 d.1).f x₁) ⊗ₜ[k] ((ψ.app b.2 d.2).f x₂)) ⊗ₜ[k] (f₁ ⊗ₜ[k] f₂))
    rw [boxtimesRightActHom_tmul (P.right d.1) (Q.right d.2) a b x₁ f₂ hx₂_m hf₁_m, map_zsmul,
      boxtimesRightActHom_tmul (P'.right d.1) (Q'.right d.2) a b _ f₂
        ((ψ.app b.2 d.2).deg_le _ _ hx₂_m) hf₁_m]
    exact congrArg ((Int.negOnePow (hx₂ * hf₁) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v)
        (φ.natural_right a.1 b.1 d.1 x₁ f₁) (ψ.natural_right a.2 b.2 d.2 x₂ f₂))
  natural_left a b d f x := by
    let lhs := ((φ.app a.1 d.1).tensorMap (ψ.app a.2 d.2)).f ∘ₗ
      (boxtimesActHom (P.left a.1) (Q.left a.2) b d).f
    let rhs := (boxtimesActHom (P'.left a.1) (Q'.left a.2) b d).f ∘ₗ
      TensorProduct.map LinearMap.id ((φ.app a.1 b.1).tensorMap (ψ.app a.2 b.2)).f
    suffices h : lhs = rhs from LinearMap.congr_fun h (f ⊗ₜ[k] x)
    refine GComplex.tensor_hom_ext₂ (C.Hom b.1 d.1) (D.Hom b.2 d.2)
      (P.obj a.1 b.1) (Q.obj a.2 b.2) fun _ _ hf₂ _ hx₁ _ _ _ f₁ f₂ x₁ x₂ _ hf₂_m hx₁_m _ => ?_
    change ((φ.app a.1 d.1).tensorMap (ψ.app a.2 d.2)).f
        ((boxtimesActHom (P.left a.1) (Q.left a.2) b d).f
          ((f₁ ⊗ₜ[k] f₂) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂))) =
      (boxtimesActHom (P'.left a.1) (Q'.left a.2) b d).f
        ((f₁ ⊗ₜ[k] f₂) ⊗ₜ[k] (((φ.app a.1 b.1).f x₁) ⊗ₜ[k] ((ψ.app a.2 b.2).f x₂)))
    rw [boxtimesActHom_tmul (P.left a.1) (Q.left a.2) b d f₁ x₂ hf₂_m hx₁_m, map_zsmul,
      boxtimesActHom_tmul (P'.left a.1) (Q'.left a.2) b d f₁ _ hf₂_m
        ((φ.app a.1 b.1).deg_le _ _ hx₁_m)]
    exact congrArg ((Int.negOnePow (hf₂ * hx₁) : ℤ) • ·)
      (congrArg₂ (fun u v => u ⊗ₜ[k] v)
        (φ.natural_left a.1 b.1 d.1 f₁ x₁) (ψ.natural_left a.2 b.2 d.2 f₂ x₂))

private theorem pushHom_congr_app {A B : DGCat k} {F G : DGFunctor A B}
    {P : Bimodule A A} {Q : Bimodule B B}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom P ((Q.restrictSource G).restrictTarget G))
    (h : F = G) (hφ : ∀ a b x, HEq ((φ.app a b).f x) ((ψ.app a b).f x)) :
    pushHom φ = pushHom ψ := by
  subst h
  exact congrArg (fun f => pushHom f)
    (Bimodule.Hom.ext fun a b x => eq_of_heq (hφ a b x))

/-- Simultaneous cyclic seam exchange `swapSeams` is strictly natural in both bimodule
coefficients on all bar lengths (Route S K.11(a); F l.427–438, 661–662). -/
theorem swapSeams_natural {C D : DGCat k}
    {P P' : Bimodule C C} {Q Q' : Bimodule D D}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q') :
    (swapSeams P' Q').comp (mapHom (boxtimesHom φ ψ)) =
      (mapHom (boxtimesHom ψ φ)).comp (swapSeams P Q) := by
  rw [← pushHom_pushOfMap (boxtimesHom φ ψ), ← pushHom_pushOfMap (boxtimesHom ψ φ),
    swapSeams, swapSeams, ← pushHom_comp, ← pushHom_comp]
  have hF : (DGCat.braid C D).compFunctor (DGFunctor.id (C.tensor D)) =
      (DGFunctor.id (D.tensor C)).compFunctor (DGCat.braid C D) :=
    DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl
  refine pushHom_congr_app _ _ hF fun a b x => heq_of_eq ?_
  exact LinearMap.congr_fun (GComplex.koszul_natural (φ.app a.1 b.1) (ψ.app a.2 b.2)) x

/-- Reassociating relative cuts inside one cyclic seam factor commutes strictly with
swapping two independent cyclic seams (Route S K.11(a); F l.263–266, 427–438). -/
theorem reassociateRelative_swapSeams {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (W : Bimodule E E) :
    (swapSeams ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
        (mapHom (boxtimesHom ((associatorHom P Q R).restrictTarget T) (Hom.id W))) =
      (mapHom (boxtimesHom (Hom.id W) ((associatorHom P Q R).restrictTarget T))).comp
        (swapSeams (((P.tensor Q).tensor R).restrictTarget T) W) :=
  swapSeams_natural ((associatorHom P Q R).restrictTarget T) (Hom.id W)

/-- Strict chain-level prism comparing cutting along a relative seam before closing and
shuffling with a parallel cyclic seam vs. swapping the cyclic complexes first and
reassociating inside the shuffled cyclic complex (Route S K.11(a)). -/
theorem reassociateRelative_shuffle_swapSeams {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (W : Bimodule E E) :
    (swapSeams ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
        ((shuffle ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
          ((reassociateRelative P Q R T).tensorMap (GComplex.Hom.id (complex W)))) =
      (mapHom (boxtimesHom (Hom.id W) ((associatorHom P Q R).restrictTarget T))).comp
        ((shuffle W (((P.tensor Q).tensor R).restrictTarget T)).comp
          (koszulHom (complex (((P.tensor Q).tensor R).restrictTarget T)) (complex W))) := by
  have hshuf :
      (shuffle ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
          ((reassociateRelative P Q R T).tensorMap (GComplex.Hom.id (complex W))) =
        (mapHom (boxtimesHom ((associatorHom P Q R).restrictTarget T) (Hom.id W))).comp
          (shuffle (((P.tensor Q).tensor R).restrictTarget T) W) := by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    have hnat := shuffle_natural (DGFunctor.id A) (DGFunctor.id E)
      (pushOfMap ((associatorHom P Q R).restrictTarget T)) (pushOfMap (Hom.id W)) x y
    rw [pushHom_pushOfMap, pushHom_pushOfMap] at hnat
    have hbox : pushHom ((pushOfMap ((associatorHom P Q R).restrictTarget T)).boxtimesAlong
        (DGFunctor.id A) (DGFunctor.id E) (pushOfMap (Hom.id W))) =
        mapHom (boxtimesHom ((associatorHom P Q R).restrictTarget T) (Hom.id W)) := by
      rw [← pushHom_pushOfMap]
      have hId : (DGFunctor.id A).tensor (DGFunctor.id E) = DGFunctor.id (A.tensor E) :=
        DGFunctor.eq_of_cast _ _ (fun ⟨_, _⟩ => rfl) fun ⟨a₁, e₁⟩ ⟨a₂, e₂⟩ u => by
          suffices h : (((DGFunctor.id A).tensor (DGFunctor.id E)).map (a₁, e₁) (a₂, e₂)).f =
              ((DGFunctor.id (A.tensor E)).map (a₁, e₁) (a₂, e₂)).f from LinearMap.congr_fun h u
          exact TensorProduct.ext' fun _ _ => rfl
      exact pushHom_congr_app _ _ hId fun ⟨_, _⟩ ⟨_, _⟩ _ => heq_of_eq rfl
    rw [hbox, mapHom_id] at hnat
    exact hnat.symm
  calc
    (swapSeams ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
        ((shuffle ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
          ((reassociateRelative P Q R T).tensorMap (GComplex.Hom.id (complex W))))
      = ((swapSeams ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
          (mapHom (boxtimesHom ((associatorHom P Q R).restrictTarget T) (Hom.id W)))).comp
          (shuffle (((P.tensor Q).tensor R).restrictTarget T) W) := by
            rw [hshuf]; rfl
    _ = ((mapHom (boxtimesHom (Hom.id W) ((associatorHom P Q R).restrictTarget T))).comp
          (swapSeams (((P.tensor Q).tensor R).restrictTarget T) W)).comp
          (shuffle (((P.tensor Q).tensor R).restrictTarget T) W) := by
            rw [reassociateRelative_swapSeams]
    _ = (mapHom (boxtimesHom (Hom.id W) ((associatorHom P Q R).restrictTarget T))).comp
          ((swapSeams (((P.tensor Q).tensor R).restrictTarget T) W).comp
            (shuffle (((P.tensor Q).tensor R).restrictTarget T) W)) := rfl
    _ = _ := by rw [shuffle_braid]

/-- Length-zero pair formula for `reassociateRelativeInv` inside a cyclic closure
(Route S K.11(a); F l.265, 661–662). -/
theorem reassociateRelativeInv_insertZero_pair {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (r : (R.obj c (T.obj a)).V) (q : (Q.obj b c).V) (p : (P.obj a b).V) :
    (reassociateRelativeInv P Q R T).f
        (insertZero ((P.tensor (Q.tensor R)).restrictTarget T) a
          ((barPair ((Q.tensor R).right (T.obj a)) (P.left a) b).f
            ((barPair (R.right (T.obj a)) (Q.left b) c).f (r ⊗ₜ[k] q) ⊗ₜ[k] p))) =
      insertZero (((P.tensor Q).tensor R).restrictTarget T) a
        ((barPair (R.right (T.obj a)) ((P.tensor Q).left a) c).f
          (r ⊗ₜ[k] (barPair (Q.right c) (P.left a) b).f (q ⊗ₜ[k] p))) :=
  reassociateRelativeInv_insertZero_word P Q R T a 0 b 0 c r q p

/-- Length-zero pair formula for `reassociateRelative` inside a cyclic closure
(Route S K.11(a); F l.265, 661–662). -/
theorem reassociateRelative_insertZero_pair {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (r : (R.obj c (T.obj a)).V) (q : (Q.obj b c).V) (p : (P.obj a b).V) :
    (reassociateRelative P Q R T).f
        (insertZero (((P.tensor Q).tensor R).restrictTarget T) a
          ((barPair (R.right (T.obj a)) ((P.tensor Q).left a) c).f
            (r ⊗ₜ[k] (barPair (Q.right c) (P.left a) b).f (q ⊗ₜ[k] p)))) =
      insertZero ((P.tensor (Q.tensor R)).restrictTarget T) a
        ((barPair ((Q.tensor R).right (T.obj a)) (P.left a) b).f
          ((barPair (R.right (T.obj a)) (Q.left b) c).f (r ⊗ₜ[k] q) ⊗ₜ[k] p)) := by
  rw [← reassociateRelativeInv_insertZero_pair P Q R T a b c r q p]
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f (reassociateRelative_inv P Q R T)) _

/-- Length-zero pair formula for the mixed relative-reassociation / cyclic-seam-exchange
prism, including the Koszul sign from reordering the two independent cyclic factors
(Route S K.11(a)). -/
theorem reassociateRelative_shuffle_swapSeams_insertZero {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (W : Bimodule E E)
    (a : A.Obj) (b : B.Obj) (c : C.Obj) (e : E.Obj)
    {r : (R.obj c (T.obj a)).V} {q : (Q.obj b c).V} {p : (P.obj a b).V} {w : (W.obj e e).V}
    {hr qr hq qq hp qp hw qw : ℤ}
    (hr_mem : r ∈ (R.obj c (T.obj a)).deg hr qr)
    (hq_mem : q ∈ (Q.obj b c).deg hq qq)
    (hp_mem : p ∈ (P.obj a b).deg hp qp)
    (hw_mem : w ∈ (W.obj e e).deg hw qw) :
    let u := (barPair (R.right (T.obj a)) ((P.tensor Q).left a) c).f
      (r ⊗ₜ[k] (barPair (Q.right c) (P.left a) b).f (q ⊗ₜ[k] p))
    let u' := (barPair ((Q.tensor R).right (T.obj a)) (P.left a) b).f
      ((barPair (R.right (T.obj a)) (Q.left b) c).f (r ⊗ₜ[k] q) ⊗ₜ[k] p)
    ((swapSeams ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
        ((shuffle ((P.tensor (Q.tensor R)).restrictTarget T) W).comp
          ((reassociateRelative P Q R T).tensorMap (GComplex.Hom.id (complex W))))).f
        (insertZero (((P.tensor Q).tensor R).restrictTarget T) a u ⊗ₜ[k]
          insertZero W e w) =
      (Int.negOnePow ((hr + hq + hp) * hw) : ℤ) •
        insertZero (W.boxtimes ((P.tensor (Q.tensor R)).restrictTarget T)) (e, a) (w ⊗ₜ[k] u') := by
  intro u u'
  have hu' : u' ∈ (((P.tensor (Q.tensor R)).restrictTarget T).obj a a).deg
      (hr + hq + hp) (qr + qq + qp) :=
    (barPair ((Q.tensor R).right (T.obj a)) (P.left a) b).deg_le _ _
      (tmul_mem_tensorDeg _ _
        ((barPair (R.right (T.obj a)) (Q.left b) c).deg_le _ _
          (tmul_mem_tensorDeg _ _ hr_mem hq_mem rfl rfl))
        hp_mem rfl rfl)
  change (swapSeams _ W).f ((shuffle _ W).f
      ((reassociateRelative P Q R T).f (insertZero _ a u) ⊗ₜ[k] insertZero W e w)) = _
  rw [reassociateRelative_insertZero_pair, shuffle_insertZero, swapSeams_insertZero,
    GComplex.koszul_tmul _ _ hu' hw_mem, map_zsmul]

/-- `reassociateRelative` is a quasi-isomorphism over any commutative ring, since it is a
strict chain isomorphism with inverse `reassociateRelativeInv` (Route S K.11(a)). -/
theorem reassociateRelative_quasiIso {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D) :
    (reassociateRelative P Q R T).QuasiIso :=
  (reassociateRelative P Q R T).quasiIso_of_bijective
    ⟨(show Function.LeftInverse (reassociateRelativeInv P Q R T).f
        (reassociateRelative P Q R T).f from
      fun x => LinearMap.congr_fun
        (congrArg GComplex.Hom.f (reassociateRelative_cancel P Q R T)) x).injective,
    (show Function.RightInverse (reassociateRelativeInv P Q R T).f
        (reassociateRelative P Q R T).f from
      fun x => LinearMap.congr_fun
        (congrArg GComplex.Hom.f (reassociateRelative_inv P Q R T)) x).surjective⟩

/-! ### K.11(b): Compatibility of `orbitContract` / `contractOrbit` with `reassociateRelative` -/

private theorem barActL_restrictTarget_local {A B C : DGCat k} (G : DGFunctor A B)
    (P : Bimodule C B) (Q : Bimodule B B) (a : C.Obj) (b c : A.Obj) (f : (A.Hom b c).V)
    (x : (tensorObj P Q a (G.obj b)).V) :
    P.barActL (Q.restrictTarget G) a b c f x =
      P.barActL Q a (G.obj b) (G.obj c) ((G.map b c).f f) x := by
  refine LinearMap.congr_fun (barMapFirst_congr
    (M := Q.right (G.obj b)) (M' := Q.right (G.obj c))
    (L := P.left a) fun d y => ?_) x
  change (Q.act d (G.obj b) (G.obj c)).f
      (((G.map b c).tensorMap (GComplex.Hom.id _)).f (f ⊗ₜ y)) =
    (Q.act d (G.obj b) (G.obj c)).f ((G.map b c).f f ⊗ₜ y)
  exact congrArg (Q.act d (G.obj b) (G.obj c)).f (GComplex.Hom.tensorMap_tmul _ _ f y)

/-- Right co-Yoneda contraction against a target-restricted diagonal bimodule, generalizing
`Trace.orbitContract` to an arbitrary left coefficient `P` and target transport `G`
(Route S K.11(b); X l.5865–5874). -/
def rightUnitRestrict {A B C : DGCat k} (P : Bimodule A B) (G : DGFunctor C B) :
    Bimodule.Hom (P.tensor ((Bimodule.diagonal B).restrictTarget G)) (P.restrictTarget G) where
  app a c := rightUnit P a (G.obj c)
  natural_right a b c x f := (rightUnitHom P).natural_right a b (G.obj c) x f
  natural_left a b c f x := by
    change (rightUnit P a (G.obj c)).f
        (TensorProduct.lift (P.barActL ((Bimodule.diagonal B).restrictTarget G) a b c)
          (f ⊗ₜ x)) =
      (P.act a (G.obj b) (G.obj c)).f
        (((G.map b c).tensorMap (GComplex.Hom.id _)).f (f ⊗ₜ (rightUnit P a (G.obj b)).f x))
    erw [TensorProduct.lift.tmul, GComplex.Hom.tensorMap_tmul,
      barActL_restrictTarget_local G P (Bimodule.diagonal B) a b c f x]
    exact rightUnit_natural_left P a (G.obj b) (G.obj c) ((G.map b c).f f) x

/-- `rightUnitRestrict` is a quasi-isomorphism at every pair of outer endpoints. -/
theorem rightUnitRestrict_app_quasiIso {A B C : DGCat k} (P : Bimodule A B)
    (G : DGFunctor C B) (a : A.Obj) (c : C.Obj) :
    ((rightUnitRestrict P G).app a c).QuasiIso :=
  rightUnitHom_quasiIso P a (G.obj c)

/-- Co-Yoneda contraction between two transported diagonal bimodules
`A(-, F-) ⊗_B B(-, G-) → A(-, F G -)` (generalizing `Trace.orbitContract`). -/
def orbitContractBetween {A B C : DGCat k} (F : DGFunctor B A) (G : DGFunctor C B) :
    Bimodule.Hom
      (((Bimodule.diagonal A).restrictTarget F).tensor ((Bimodule.diagonal B).restrictTarget G))
      ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) where
  app a c := rightUnit ((Bimodule.diagonal A).restrictTarget F) a (G.obj c)
  natural_right a b c x f :=
    (rightUnitRestrict ((Bimodule.diagonal A).restrictTarget F) G).natural_right a b c x f
  natural_left a b c f x :=
    (rightUnitRestrict ((Bimodule.diagonal A).restrictTarget F) G).natural_left a b c f x

/-- When `C = A`, `orbitContractBetween` is definitionally `Trace.orbitContract`. -/
theorem orbitContractBetween_eq_orbitContract {A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) :
    orbitContractBetween F G = orbitContract F G := rfl

/-- `orbitContractBetween` is an objectwise quasi-isomorphism. -/
theorem orbitContractBetween_app_quasiIso {A B C : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (a : A.Obj) (c : C.Obj) :
    ((orbitContractBetween F G).app a c).QuasiIso :=
  rightUnitHom_quasiIso ((Bimodule.diagonal A).restrictTarget F) a (G.obj c)

private theorem rightUnit_word_zero_local {A B : DGCat k} (P : Bimodule A B)
    (a : A.Obj) (b c : B.Obj) (g : (B.Hom c b).V) (p : (P.obj a c).V) :
    (rightUnit P a b).f (tensorWord P (Bimodule.diagonal B) a b 0 c g p) =
      (P.left a).actL c b g p :=
  rightUnitHom_pair P a b c g p

private theorem rightUnit_word_succ_local {A B : DGCat k} (P : Bimodule A B)
    (a : A.Obj) (b : B.Obj) (s : ℕ) (c : B.Obj)
    (g : (B.Hom c b).V) (p : (barT (P.left a) (s + 1) c).V) :
    (rightUnit P a b).f (tensorWord P (Bimodule.diagonal B) a b (s + 1) c g p) = 0 :=
  coyonedaAugV_incl (P.left a) b (s + 1) (layerGen (B.coyoneda b) (barT (P.left a) (s + 1)) c g p)

/-- Contracting two consecutive transported cuff seams in either order agrees strictly
across inverse relative reassociation `associatorInvHom` (Route S K.11(b); X l.5865–5874). -/
theorem orbitContract_reassociateInv {A B C D : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor D C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    ((orbitContractBetween (F.compFunctor G) H).comp
        ((orbitContractBetween F G).tensor (Hom.id P₃))).comp
      (associatorInvHom P₁ P₂ P₃) =
      (orbitContractBetween F (G.compFunctor H)).comp
        ((Hom.id P₁).tensor (orbitContractBetween G H)) := by
  intro P₁ P₂ P₃
  let lhs := ((orbitContractBetween (F.compFunctor G) H).comp
      ((orbitContractBetween F G).tensor (Hom.id P₃))).comp
    (associatorInvHom P₁ P₂ P₃)
  let rhs := (orbitContractBetween F (G.compFunctor H)).comp
    ((Hom.id P₁).tensor (orbitContractBetween G H))
  refine Bimodule.Hom.ext fun a d x => LinearMap.congr_fun
    (tensorWord_ext (P := P₁) (Q := P₂.tensor P₃) (c := a) (e := d) fun t b y p => ?_) x
  refine LinearMap.congr_fun (tensorWord_ext (P := P₂) (Q := P₃) (c := b) (e := d)
    (a := (lhs.app a d).f ∘ₗ BarReassociate.assocInsert P₁ (P₂.tensor P₃) a t b p d)
    (b := (rhs.app a d).f ∘ₗ BarReassociate.assocInsert P₁ (P₂.tensor P₃) a t b p d)
    fun s c r q => ?_) y
  let w := tensorWord P₁ (P₂.tensor P₃) a d t b (tensorWord P₂ P₃ b d s c r q) p
  change (lhs.app a d).f w = (rhs.app a d).f w
  have h1 : ((associatorInvHom P₁ P₂ P₃).app a d).f w =
      tensorWord (P₁.tensor P₂) P₃ a d s c r
        (mapT false (L := P₂.left b) (L' := (P₁.tensor P₂).left a)
          (BarReassociate.assocInsert P₁ P₂ a t b p) s c q) :=
    associatorInv_word P₁ P₂ P₃ a d t b s c r q p
  have h2 : (((Hom.id P₁).tensor (orbitContractBetween G H)).app a d).f w =
      tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H)) a d t b
        (((orbitContractBetween G H).app b d).f (tensorWord P₂ P₃ b d s c r q)) p := by
    rw [Hom.tensor_word]
    exact congrArg (tensorWord P₁ _ a d t b _) (mapT_id (L := P₁.left a) t b p)
  change ((orbitContractBetween (F.compFunctor G) H).app a d).f
      ((((orbitContractBetween F G).tensor (Hom.id P₃)).app a d).f
        (((associatorInvHom P₁ P₂ P₃).app a d).f w)) =
    ((orbitContractBetween F (G.compFunctor H)).app a d).f
      ((((Hom.id P₁).tensor (orbitContractBetween G H)).app a d).f w)
  rw [h1, h2, Hom.tensor_word]
  cases s with
  | zero =>
    cases t with
    | zero =>
      have hL1 : mapT false (L := (P₁.tensor P₂).left a)
          (L' := ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)).left a)
          (fun c' => ((orbitContractBetween F G).app a c').f) 0 c
          (mapT false (L := P₂.left b) (L' := (P₁.tensor P₂).left a)
            (BarReassociate.assocInsert P₁ P₂ a 0 b p) 0 c q) =
          A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f q) p :=
        rightUnit_word_zero_local P₁ a (G.obj c) b q p
      change ((orbitContractBetween (F.compFunctor G) H).app a d).f
          (tensorWord ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) P₃ a d 0 c r _) =
        ((orbitContractBetween F (G.compFunctor H)).app a d).f
          (tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H)) a d 0 b
            (((orbitContractBetween G H).app b d).f (tensorWord P₂ P₃ b d 0 c r q)) p)
      rw [hL1]
      have hL2 : ((orbitContractBetween (F.compFunctor G) H).app a d).f
          (tensorWord ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) P₃ a d 0 c r
            (A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f q) p)) =
          A.compL a (F.obj (G.obj c)) (F.obj (G.obj (H.obj d)))
            ((F.map (G.obj c) (G.obj (H.obj d))).f ((G.map c (H.obj d)).f r))
            (A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f q) p) :=
        rightUnit_word_zero_local ((Bimodule.diagonal A).restrictTarget (F.compFunctor G))
          a (H.obj d) c r _
      have hR1 : ((orbitContractBetween G H).app b d).f (tensorWord P₂ P₃ b d 0 c r q) =
          B.compL b (G.obj c) (G.obj (H.obj d)) ((G.map c (H.obj d)).f r) q :=
        rightUnit_word_zero_local P₂ b (H.obj d) c r q
      rw [hL2, hR1]
      have hR2 : ((orbitContractBetween F (G.compFunctor H)).app a d).f
          (tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H)) a d 0 b
            (B.compL b (G.obj c) (G.obj (H.obj d)) ((G.map c (H.obj d)).f r) q) p) =
          A.compL a (F.obj b) (F.obj (G.obj (H.obj d)))
            ((F.map b (G.obj (H.obj d))).f
              (B.compL b (G.obj c) (G.obj (H.obj d)) ((G.map c (H.obj d)).f r) q)) p :=
        rightUnit_word_zero_local P₁ a (G.obj (H.obj d)) b _ p
      rw [hR2]
      have hFcomp : (F.map b (G.obj (H.obj d))).f
          (B.compL b (G.obj c) (G.obj (H.obj d)) ((G.map c (H.obj d)).f r) q) =
        A.compL (F.obj b) (F.obj (G.obj c)) (F.obj (G.obj (H.obj d)))
          ((F.map (G.obj c) (G.obj (H.obj d))).f ((G.map c (H.obj d)).f r))
          ((F.map b (G.obj c)).f q) :=
        F.map_comp b (G.obj c) (G.obj (H.obj d)) q ((G.map c (H.obj d)).f r)
      rw [hFcomp]
      exact (A.assoc a (F.obj b) (F.obj (G.obj c)) (F.obj (G.obj (H.obj d)))
        p ((F.map b (G.obj c)).f q)
        ((F.map (G.obj c) (G.obj (H.obj d))).f ((G.map c (H.obj d)).f r))).symm
    | succ t =>
      have hL1 : mapT false (L := (P₁.tensor P₂).left a)
          (L' := ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)).left a)
          (fun c' => ((orbitContractBetween F G).app a c').f) 0 c
          (mapT false (L := P₂.left b) (L' := (P₁.tensor P₂).left a)
            (BarReassociate.assocInsert P₁ P₂ a (t + 1) b p) 0 c q) = 0 :=
        rightUnit_word_succ_local P₁ a (G.obj c) t b q p
      change ((orbitContractBetween (F.compFunctor G) H).app a d).f
          (tensorWord ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) P₃ a d 0 c r _) =
        ((orbitContractBetween F (G.compFunctor H)).app a d).f
          (tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H)) a d (t + 1) b
            _ p)
      rw [hL1]
      have hRsucc : ((orbitContractBetween F (G.compFunctor H)).app a d).f
          (tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H)) a d (t + 1) b
            (((orbitContractBetween G H).app b d).f (tensorWord P₂ P₃ b d 0 c r q)) p) = 0 :=
        rightUnit_word_succ_local P₁ a (G.obj (H.obj d)) t b _ p
      rw [hRsucc]
      exact (rightUnit_word_zero_local
        ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) a (H.obj d) c r 0).trans
        (map_zero _)
  | succ s =>
    have hL : ((orbitContractBetween (F.compFunctor G) H).app a d).f
        (tensorWord ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)) P₃ a d (s + 1) c
          (((Hom.id P₃).app c d).f r)
          (mapT false (L := (P₁.tensor P₂).left a)
            (L' := ((Bimodule.diagonal A).restrictTarget (F.compFunctor G)).left a)
            (fun c' => ((orbitContractBetween F G).app a c').f) (s + 1) c
            (mapT false (L := P₂.left b) (L' := (P₁.tensor P₂).left a)
              (BarReassociate.assocInsert P₁ P₂ a t b p) (s + 1) c q))) = 0 :=
      rightUnit_word_succ_local ((Bimodule.diagonal A).restrictTarget (F.compFunctor G))
        a (H.obj d) s c r _
    have hR1 : ((orbitContractBetween G H).app b d).f (tensorWord P₂ P₃ b d (s + 1) c r q) = 0 :=
      rightUnit_word_succ_local P₂ b (H.obj d) s c r q
    rw [hL, hR1]
    have hzero : tensorWord P₁ ((Bimodule.diagonal B).restrictTarget (G.compFunctor H))
        a d t b 0 p = 0 := by
      unfold tensorWord
      rw [map_zero, LinearMap.zero_apply, map_zero]
    rw [hzero, map_zero]

/-- Forward compatibility of `orbitContractBetween` with `associatorHom` on a three-cuff
orbit (Route S K.11(b); X l.5865–5874). -/
theorem orbitContract_reassociate {A B C D : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor D C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    (orbitContractBetween (F.compFunctor G) H).comp
        ((orbitContractBetween F G).tensor (Hom.id P₃)) =
      ((orbitContractBetween F (G.compFunctor H)).comp
          ((Hom.id P₁).tensor (orbitContractBetween G H))).comp
        (associatorHom P₁ P₂ P₃) := by
  intro P₁ P₂ P₃
  have h := congrArg (fun φ => φ.comp (associatorHom P₁ P₂ P₃))
    (orbitContract_reassociateInv F G H)
  dsimp only [P₁, P₂, P₃] at h ⊢
  rw [Hom.comp_assoc, Hom.comp_assoc, associatorInvHom_inv, Hom.comp_id] at h
  exact h

/-- Strict bimodule isomorphism identifying `P.restrictTarget (DGFunctor.id A)` with `P`. -/
def restrictTargetIdIso {A : DGCat k} (P : Bimodule A A) :
    Bimodule.Hom (P.restrictTarget (DGFunctor.id A)) P where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Inverse of `restrictTargetIdIso`. -/
def restrictTargetIdIsoInv {A : DGCat k} (P : Bimodule A A) :
    Bimodule.Hom P (P.restrictTarget (DGFunctor.id A)) where
  app _ _ := GComplex.Hom.id _
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Strict trace-level compatibility of `contractOrbit` with `reassociateRelative` on a
transported three-cuff orbit `F : B → A`, `G : C → B`, `H : A → C` (Route S K.11(b);
X l.5865–5874). Contracting the `B` seam then the `C` seam agrees strictly on all
normalized cyclic chains with reassociating via `reassociateRelative`, contracting `C`,
and then contracting `B`. -/
theorem contractOrbit_reassociate {A B C : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor A C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    ((contractOrbit (F.compFunctor G) H).comp
        (mapHom ((orbitContractBetween F G).tensor (Hom.id P₃)))).comp
      (mapHom (restrictTargetIdIso ((P₁.tensor P₂).tensor P₃))) =
    ((contractOrbit F (G.compFunctor H)).comp
        (mapHom ((Hom.id P₁).tensor (orbitContractBetween G H)))).comp
      ((mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).comp
        (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A))) := by
  intro P₁ P₂ P₃
  simp only [contractOrbit, reassociateRelative, ← mapHom_comp]
  refine congrArg mapHom (Bimodule.Hom.ext fun a a' x => ?_)
  exact LinearMap.congr_fun
    (congrArg GComplex.Hom.f
      (congrArg (fun φ => φ.app a a') (orbitContract_reassociate F G H))) x

/-- Explicit length-zero triple-pair formula for `contractOrbit_reassociate`:
both contraction orders evaluate a length-zero triple `(x, y, z)` to the iterated
transported composite `(F(G(z)) ∘ F(y)) ∘ x` (Route S K.11(b); X l.5868–5869). -/
theorem contractOrbit_reassociate_insertZero_pair {A B C : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor A C)
    (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (x : (A.Hom a (F.obj b)).V) (y : (B.Hom b (G.obj c)).V) (z : (C.Hom c (H.obj a)).V) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    ((contractOrbit F (G.compFunctor H)).comp
        (mapHom ((Hom.id P₁).tensor (orbitContractBetween G H)))).f
      ((mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).f
        ((reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).f
          (insertZero (((P₁.tensor P₂).tensor P₃).restrictTarget (DGFunctor.id A)) a
            ((barPair (P₃.right a) ((P₁.tensor P₂).left a) c).f
              (z ⊗ₜ[k] (barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[k] x)))))) =
      insertZero ((Bimodule.diagonal A).twist (F.compFunctor (G.compFunctor H))) a
        (A.compL a (F.obj (G.obj c)) (F.obj (G.obj (H.obj a)))
          ((F.map (G.obj c) (G.obj (H.obj a))).f ((G.map c (H.obj a)).f z))
          (A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f y) x)) := by
  intro P₁ P₂ P₃
  have h := LinearMap.congr_fun (congrArg GComplex.Hom.f (contractOrbit_reassociate F G H))
    (insertZero (((P₁.tensor P₂).tensor P₃).restrictTarget (DGFunctor.id A)) a
      ((barPair (P₃.right a) ((P₁.tensor P₂).left a) c).f
        (z ⊗ₜ[k] (barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[k] x))))
  refine h.symm.trans ?_
  change (contractOrbit (F.compFunctor G) H).f
      ((mapHom ((orbitContractBetween F G).tensor (Hom.id P₃))).f
        ((mapHom (restrictTargetIdIso ((P₁.tensor P₂).tensor P₃))).f _)) = _
  rw [mapHom_insertZero, mapHom_insertZero]
  change (contractOrbit (F.compFunctor G) H).f
    (insertZero (orbitCoefficient (F.compFunctor G) H) a
      ((((orbitContractBetween F G).tensor (Hom.id P₃)).app a a).f
        ((barPair (P₃.right a) ((P₁.tensor P₂).left a) c).f
          (z ⊗ₜ[k] (barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[k] x))))) = _
  rw [Hom.tensor_pair]
  have h1 : ((orbitContractBetween F G).app a c).f
      ((barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[k] x)) =
      A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f y) x :=
    rightUnit_word_zero_local P₁ a (G.obj c) b y x
  rw [h1]
  exact contractOrbit_insert_pair (F.compFunctor G) H a c
    (A.compL a (F.obj b) (F.obj (G.obj c)) ((F.map b (G.obj c)).f y) x) z

/-- Over a field, every chain map in the three-cuff orbit-contraction and relative
reassociation diagram is a quasi-isomorphism (Route S K.11(b); X l.5867–5870). -/
theorem contractOrbit_reassociate_quasiIso {K : Type} [Field K] {A B C : DGCat K}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor A C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    (contractOrbit (F.compFunctor G) H).QuasiIso ∧
    (contractOrbit F (G.compFunctor H)).QuasiIso ∧
    (mapHom ((orbitContractBetween F G).tensor (Hom.id P₃))).QuasiIso ∧
    (mapHom ((Hom.id P₁).tensor (orbitContractBetween G H))).QuasiIso ∧
    (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).QuasiIso := by
  intro P₁ P₂ P₃
  have hid₁ : ∀ a b, ((Hom.id P₁).app a b).QuasiIso :=
    fun _ _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  have hid₃ : ∀ a b, ((Hom.id P₃).app a b).QuasiIso :=
    fun _ _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  exact ⟨contractOrbit_quasiIso (F.compFunctor G) H,
    contractOrbit_quasiIso F (G.compFunctor H),
    mapHom_quasiIso _ (fun a a' => tensor_app_quasiIso (orbitContractBetween F G) (Hom.id P₃)
      (orbitContractBetween_app_quasiIso F G) hid₃ a a'),
    mapHom_quasiIso _ (fun a a' => tensor_app_quasiIso (Hom.id P₁) (orbitContractBetween G H)
      hid₁ (orbitContractBetween_app_quasiIso G H) a a'),
    reassociateRelative_quasiIso P₁ P₂ P₃ (DGFunctor.id A)⟩

end MixedHierarchyChange

/-! ### K.11(c): Strict seam-order interchange for `AnnularFaceGluing.pants` and `fourHoled` -/

section AnnularSeamInterchange

/-- Strict dg functor interchanging the inner and front seams of `AnnularFaceGluing.pants`
(Route S K.11(c); blueprint F §5.9 item 6(ii)). -/
def pantsSwapInnerFrontInterchange (concentric overlay : StrictMonoidalDGCat k)
    (right : ((overlay.tensor concentric).tensor concentric).toDGBicat.RightFamily)
    (left : ((overlay.tensor concentric).tensor concentric).toDGBicat.LeftFamily) :
    DGFunctor
      (pants concentric overlay
        (restrictRightFamily right (pantsSwapInnerFront concentric overlay).toBicatMap)
        (restrictLeftFamily left (pantsSwapInnerFront concentric overlay).toBicatMap))
      (DGBicat.relTensor right left) :=
  pushRelTensor (pantsSwapInnerFront concentric overlay).toBicatMap right left

/-- Strict dg functor reversing the seam order `(inner, front, outer) ↔ (outer, front, inner)`
of `AnnularFaceGluing.pants` (Route S K.11(c); blueprint F §5.9 item 6(ii)). -/
def pantsReverseInterchange (concentric overlay : StrictMonoidalDGCat k)
    (right : (pantsSeam concentric overlay).RightFamily)
    (left : (pantsSeam concentric overlay).LeftFamily) :
    DGFunctor
      (pants concentric overlay
        (restrictRightFamily right (pantsReverseSeams concentric overlay).toBicatMap)
        (restrictLeftFamily left (pantsReverseSeams concentric overlay).toBicatMap))
      (pants concentric overlay right left) :=
  pushRelTensor (pantsReverseSeams concentric overlay).toBicatMap right left

/-- Strict dg functor applying the half-turn seam interchange
`((inner, front), (outer, back)) ↔ ((outer, back), (inner, front))` on
`AnnularFaceGluing.fourHoled` (Route S K.11(c); blueprint F §5.9 item 6(ii)). -/
def fourHoledHalfTurnInterchange (concentric overlay : StrictMonoidalDGCat k)
    (right : (fourHoledSeam concentric overlay).RightFamily)
    (left : (fourHoledSeam concentric overlay).LeftFamily) :
    DGFunctor
      (fourHoled concentric overlay
        (restrictRightFamily right (fourHoledHalfTurn concentric overlay).toBicatMap)
        (restrictLeftFamily left (fourHoledHalfTurn concentric overlay).toBicatMap))
      (fourHoled concentric overlay right left) :=
  pushRelTensor (fourHoledHalfTurn concentric overlay).toBicatMap right left

/-- Strict dg functor interchanging the inner and front seams of
`AnnularFaceGluing.fourHoled` (Route S K.11(c)). -/
def fourHoledSwapInnerFrontInterchange (concentric overlay : StrictMonoidalDGCat k)
    (right : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.RightFamily)
    (left : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.LeftFamily) :
    DGFunctor
      (fourHoled concentric overlay
        (restrictRightFamily right (fourHoledSwapInnerFront concentric overlay).toBicatMap)
        (restrictLeftFamily left (fourHoledSwapInnerFront concentric overlay).toBicatMap))
      (DGBicat.relTensor right left) :=
  pushRelTensor (fourHoledSwapInnerFront concentric overlay).toBicatMap right left

/-- Strict dg functor interchanging the outer and back seams of
`AnnularFaceGluing.fourHoled` (Route S K.11(c)). -/
def fourHoledSwapOuterBackInterchange (concentric overlay : StrictMonoidalDGCat k)
    (right : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.RightFamily)
    (left : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.LeftFamily) :
    DGFunctor
      (fourHoled concentric overlay
        (restrictRightFamily right (fourHoledSwapOuterBack concentric overlay).toBicatMap)
        (restrictLeftFamily left (fourHoledSwapOuterBack concentric overlay).toBicatMap))
      (DGBicat.relTensor right left) :=
  pushRelTensor (fourHoledSwapOuterBack concentric overlay).toBicatMap right left

/-- The half-turn seam interchange on `AnnularFaceGluing.fourHoled` is a chain isomorphism
and hence a quasi-isomorphism on every Hom complex (Route S K.11(c)). -/
theorem fourHoledHalfTurnInterchange_quasiIso (concentric overlay : StrictMonoidalDGCat k)
    (right : (fourHoledSeam concentric overlay).RightFamily)
    (left : (fourHoledSeam concentric overlay).LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledHalfTurn concentric overlay).toBicatMap)) :
    ((fourHoledHalfTurnInterchange concentric overlay right left).map x y).QuasiIso :=
  pushRelTensorHom_quasiIso_of_monoidalInv
    (fourHoledHalfTurn concentric overlay) (fourHoledHalfTurn concentric overlay)
    (fourHoledHalfTurn_cancel concentric overlay) (fourHoledHalfTurn_cancel concentric overlay)
    right left x y

/-- The reverse-seam interchange on `AnnularFaceGluing.pants` is a chain isomorphism
and hence a quasi-isomorphism on every Hom complex (Route S K.11(c)). -/
theorem pantsReverseInterchange_quasiIso (concentric overlay : StrictMonoidalDGCat k)
    (right : (pantsSeam concentric overlay).RightFamily)
    (left : (pantsSeam concentric overlay).LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily left (pantsReverseSeams concentric overlay).toBicatMap)) :
    ((pantsReverseInterchange concentric overlay right left).map x y).QuasiIso :=
  pushRelTensorHom_quasiIso_of_monoidalInv
    (pantsReverseSeams concentric overlay) (pantsReverseSeams concentric overlay)
    (pantsReverseSeams_cancel concentric overlay) (pantsReverseSeams_cancel concentric overlay)
    right left x y

/-- Length-zero formula for the four-holed half-turn seam interchange:
an actual cut arrow at `(((a, b), c), d)` enters at `(((c, d), a), b)` (Route S K.11(c)). -/
theorem fourHoledHalfTurnInterchange_insert (concentric overlay : StrictMonoidalDGCat k)
    (right : (fourHoledSeam concentric overlay).RightFamily)
    (left : (fourHoledSeam concentric overlay).LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledHalfTurn concentric overlay).toBicatMap))
    (a c : concentric.cat.Obj) (b d : overlay.cat.Obj)
    (m : (((restrictRightFamily right (fourHoledHalfTurn concentric overlay).toBicatMap).homModule
      x.2.1 y.2.1).obj (((a, b), c), d)).V)
    (l : (((restrictLeftFamily left (fourHoledHalfTurn concentric overlay).toBicatMap).homModule
      x.2.2 y.2.2).obj (((a, b), c), d)).V) :
    ((fourHoledHalfTurnInterchange concentric overlay right left).map x y).f
        ((relTensorInsert _ _ x y (((a, b), c), d)).f (m ⊗ₜ[k] l)) =
      (relTensorInsert right left x y (((c, d), a), b)).f (m ⊗ₜ[k] l) :=
  pushRelTensorHom_insert (fourHoledHalfTurn concentric overlay).toBicatMap
    right left x y (((a, b), c), d) m l

/-- Length-zero formula for the pants reverse-seam interchange:
an actual cut arrow at `((a, b), c)` enters at `((c, b), a)` (Route S K.11(c)). -/
theorem pantsReverseInterchange_insert (concentric overlay : StrictMonoidalDGCat k)
    (right : (pantsSeam concentric overlay).RightFamily)
    (left : (pantsSeam concentric overlay).LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily left (pantsReverseSeams concentric overlay).toBicatMap))
    (a c : concentric.cat.Obj) (b : overlay.cat.Obj)
    (m : (((restrictRightFamily right (pantsReverseSeams concentric overlay).toBicatMap).homModule
      x.2.1 y.2.1).obj ((a, b), c)).V)
    (l : (((restrictLeftFamily left (pantsReverseSeams concentric overlay).toBicatMap).homModule
      x.2.2 y.2.2).obj ((a, b), c)).V) :
    ((pantsReverseInterchange concentric overlay right left).map x y).f
        ((relTensorInsert _ _ x y ((a, b), c)).f (m ⊗ₜ[k] l)) =
      (relTensorInsert right left x y ((c, b), a)).f (m ⊗ₜ[k] l) :=
  pushRelTensorHom_insert (pantsReverseSeams concentric overlay).toBicatMap
    right left x y ((a, b), c) m l

end AnnularSeamInterchange

end ExoticS4.Strict.TwoCut
