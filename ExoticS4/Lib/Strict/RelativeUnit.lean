/-
Unit laws for the relative gluing chain composition.
Route S K.9; F l.567–574.
-/
module

public import ExoticS4.Lib.Strict.RelativeComposition
public import ExoticS4.Lib.Strict.BandStackingCoherence
public import ExoticS4.Lib.Strict.BarTensorShuffleUnit

/-!
# Unit laws for relative gluing

The length-zero identity acts as the identity on the whole two-sided bar.
This follows from the unit laws for the coefficients and the coordinate
formulas for shuffling with a length-zero cycle.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Dg functors preserve the identity morphism transported along an object equality. -/
theorem DGFunctor.map_cast_id_source (F : DGFunctor C D) {x y : C.Obj} (e : x = y) :
    (F.map x y).f ((C.castHom e.symm rfl).f (C.id y)) =
      (D.castHom (congrArg F.obj e).symm rfl).f (D.id (F.obj y)) := by
  subst y
  exact F.map_id x

/-- Dg functors preserve the identity morphism transported in the target variable. -/
theorem DGFunctor.map_cast_id_target (F : DGFunctor C D) {x y : C.Obj} (e : x = y) :
    (F.map y x).f ((C.castHom rfl e.symm).f (C.id y)) =
      (D.castHom rfl (congrArg F.obj e).symm).f (D.id (F.obj y)) := by
  subst y
  exact F.map_id x

theorem castHom_source_cancel (C : DGCat k) {x y : C.Obj} (e : x = y) :
    (C.castHom e (rfl : y = y)).f ((C.castHom e.symm (rfl : y = y)).f (C.id y)) = C.id y := by
  cases e
  rfl

theorem castHom_target_cancel (C : DGCat k) {x y : C.Obj} (e : x = y) :
    (C.castHom (rfl : y = y) e).f ((C.castHom (rfl : y = y) e.symm).f (C.id y)) = C.id y := by
  cases e
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Transport of the relative right coefficient on an equality of bands. -/
def RightFamily.castCoefficient {p q : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) {a b : (A.Cat p q).Obj} (h : a = b) :
    GComplex.Hom ((R.homModule x y).obj a) ((R.homModule x y).obj b) :=
  (R.Cat q).castHom (congrArg (fun a' => (R.act p q).obj (x, a')) h) rfl

/-- Transport of the relative left coefficient on an equality of bands. -/
def LeftFamily.castCoefficient {p q : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) {a b : (A.Cat p q).Obj} (h : a = b) :
    GComplex.Hom ((L.homModule x y).obj a) ((L.homModule x y).obj b) :=
  (L.Cat p).castHom rfl (congrArg (fun a' => (L.act p q).obj (a', y)) h)

/-- Relative right coefficient at the identity band (F l.567–568). -/
def RightFamily.coefficientUnit {p : A.Conf} (R : A.RightFamily) (x : (R.Cat p).Obj) :
    ((R.homModule x x).obj (A.idObj p)).V :=
  ((R.Cat p).castHom (R.act_id x).symm rfl).f ((R.Cat p).id x)

/-- Relative left coefficient at the identity band (F l.567–568). -/
def LeftFamily.coefficientUnit {p : A.Conf} (L : A.LeftFamily) (x : (L.Cat p).Obj) :
    ((L.homModule x x).obj (A.idObj p)).V :=
  ((L.Cat p).castHom rfl (L.id_act x).symm).f ((L.Cat p).id x)

theorem RightFamily.composeCoeff_unitLeft {p q : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (b : (A.Cat p q).Obj)
    (n : ((R.homModule x y).obj b).V) :
    (R.castCoefficient x y (A.id_mul b)).f
      ((R.composeCoefficients x x y (A.idObj p) b).f (R.coefficientUnit x ⊗ₜ[k] n)) = n := by
  let z := R.coefficientUnit x
  have hz : z ∈ ((R.homModule x x).obj (A.idObj p)).deg 0 0 :=
    ((R.Cat p).castHom (R.act_id x).symm (rfl : x = x)).deg_le 0 0 ((R.Cat p).id_deg x)
  let l := (R.castCoefficient x y (A.id_mul b)).f ∘ₗ
    (R.composeCoefficients x x y (A.idObj p) b).f ∘ₗ
    TensorProduct.mk k ((R.homModule x x).obj (A.idObj p)).V ((R.homModule x y).obj b).V z
  suffices h : l = LinearMap.id from LinearMap.congr_fun h n
  refine ((R.homModule x y).obj b).hom_ext fun hn qn n' hn_mem => ?_
  change (R.castCoefficient x y (A.id_mul b)).f
    ((R.composeCoefficients x x y (A.idObj p) b).f (z ⊗ₜ[k] n')) = n'
  rw [R.composeCoefficients_tmul x x y (A.idObj p) b hz hn_mem, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul]
  let F := (R.act p q).compFunctor (inrFunctor (R.Cat p) (A.Cat p q) b)
  let e := congrArg F.obj (R.act_id x)
  let T := R.Cat q
  have hw : (R.act p q).onTensor z ((A.Cat p q).id b) =
      (T.castHom e.symm rfl).f (T.id (F.obj x)) := F.map_cast_id_source (R.act_id x)
  rw [hw]
  let c := (T.castHom (R.act_assoc x (A.idObj p) b) (rfl : y = y)).comp
    (GComplex.Hom.id (T.Hom (F.obj ((R.act p p).obj (x, A.idObj p))) y))
  have hc : (R.castCoefficient x y (A.id_mul b)).comp c = T.castHom e (rfl : y = y) :=
    T.castHom_comp (R.act_assoc x (A.idObj p) b)
      (congrArg (fun a => (R.act p q).obj (x, a)) (A.id_mul b)) rfl rfl
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f hc) _).trans ?_
  refine (T.castHom_comp_f e rfl rfl n' _).trans ?_
  refine (congrArg (fun f => (T.comp (F.obj x) _ y).f (n' ⊗ₜ[k] f))
    (T.castHom_source_cancel e)).trans ?_
  exact T.compL_id _ _ n'

theorem RightFamily.composeCoeff_unitRight {p q : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (a : (A.Cat p q).Obj)
    (m : ((R.homModule x y).obj a).V) :
    (R.castCoefficient x y (A.mul_id a)).f
      ((R.composeCoefficients x y y a (A.idObj q)).f (m ⊗ₜ[k] R.coefficientUnit y)) = m := by
  let z := R.coefficientUnit y
  have hz : z ∈ ((R.homModule y y).obj (A.idObj q)).deg 0 0 :=
    ((R.Cat q).castHom (R.act_id y).symm (rfl : y = y)).deg_le 0 0 ((R.Cat q).id_deg y)
  let l := (R.castCoefficient x y (A.mul_id a)).f ∘ₗ
    (R.composeCoefficients x y y a (A.idObj q)).f ∘ₗ
    (TensorProduct.mk k ((R.homModule x y).obj a).V ((R.homModule y y).obj (A.idObj q)).V).flip z
  suffices h : l = LinearMap.id from LinearMap.congr_fun h m
  refine ((R.homModule x y).obj a).hom_ext fun hm qm m' hm_mem => ?_
  change (R.castCoefficient x y (A.mul_id a)).f
    ((R.composeCoefficients x y y a (A.idObj q)).f (m' ⊗ₜ[k] z)) = m'
  rw [R.composeCoefficients_tmul x y y a (A.idObj q) hm_mem hz, mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  let u := (R.act p q).obj (x, a)
  let T := R.Cat q
  let eu := R.act_id u
  let ey := R.act_id y
  let c := T.castHom (R.act_assoc x a (A.idObj q)) (rfl : y = y)
  have hc : (R.castCoefficient x y (A.mul_id a)).comp c = T.castHom eu (rfl : y = y) :=
    T.castHom_comp (R.act_assoc x a (A.idObj q))
      (congrArg (fun a' => (R.act p q).obj (x, a')) (A.mul_id a)) rfl rfl
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f hc) _).trans ?_
  refine (T.castHom_comp_f eu ey rfl z
    ((R.act q q).onTensor m' ((A.Cat q q).id (A.idObj q)))).trans ?_
  have hw : (T.castHom eu ey).f ((R.act q q).onTensor m' ((A.Cat q q).id (A.idObj q))) = m' :=
    R.act_id_hom u y m'
  change (T.comp u y y).f
    ((T.castHom ey (rfl : y = y)).f ((T.castHom ey.symm (rfl : y = y)).f (T.id y)) ⊗ₜ[k]
      (T.castHom eu ey).f ((R.act q q).onTensor m' ((A.Cat q q).id (A.idObj q)))) = m'
  rw [hw, T.castHom_source_cancel]
  exact T.id_comp _ _ _

theorem LeftFamily.composeCoeff_unitLeft {p q : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (b : (A.Cat p q).Obj)
    (n : ((L.homModule x y).obj b).V) :
    (L.castCoefficient x y (A.id_mul b)).f
      ((L.composeCoefficients x x y (A.idObj p) b).f (L.coefficientUnit x ⊗ₜ[k] n)) = n := by
  let z := L.coefficientUnit x
  have hz : z ∈ ((L.homModule x x).obj (A.idObj p)).deg 0 0 :=
    ((L.Cat p).castHom (rfl : x = x) (L.id_act x).symm).deg_le 0 0 ((L.Cat p).id_deg x)
  let l := (L.castCoefficient x y (A.id_mul b)).f ∘ₗ
    (L.composeCoefficients x x y (A.idObj p) b).f ∘ₗ
    TensorProduct.mk k ((L.homModule x x).obj (A.idObj p)).V ((L.homModule x y).obj b).V z
  suffices h : l = LinearMap.id from LinearMap.congr_fun h n
  refine ((L.homModule x y).obj b).hom_ext fun hn qn n' hn_mem => ?_
  change (L.castCoefficient x y (A.id_mul b)).f
    ((L.composeCoefficients x x y (A.idObj p) b).f (z ⊗ₜ[k] n')) = n'
  rw [L.composeCoefficients_tmul x x y (A.idObj p) b hz hn_mem, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul]
  let u := (L.act p q).obj (b, y)
  let T := L.Cat p
  let ex := L.id_act x
  let eu := L.id_act u
  let c := T.castHom (rfl : x = x) (L.act_assoc (A.idObj p) b y)
  have hc : (L.castCoefficient x y (A.id_mul b)).comp c = T.castHom (rfl : x = x) eu :=
    T.castHom_comp rfl rfl (L.act_assoc (A.idObj p) b y)
      (congrArg (fun b' => (L.act p q).obj (b', y)) (A.id_mul b))
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f hc) _).trans ?_
  refine (T.castHom_comp_f rfl ex eu
    ((L.act p p).onTensor ((A.Cat p p).id (A.idObj p)) n') z).trans ?_
  have hw : (T.castHom ex eu).f ((L.act p p).onTensor ((A.Cat p p).id (A.idObj p)) n') = n' :=
    L.id_act_hom x u n'
  change (T.comp x x u).f
    ((T.castHom ex eu).f ((L.act p p).onTensor ((A.Cat p p).id (A.idObj p)) n') ⊗ₜ[k]
      (T.castHom (rfl : x = x) ex).f ((T.castHom (rfl : x = x) ex.symm).f (T.id x))) = n'
  rw [hw, T.castHom_target_cancel]
  exact T.comp_id _ _ _

theorem LeftFamily.composeCoeff_unitRight {p q : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (a : (A.Cat p q).Obj)
    (m : ((L.homModule x y).obj a).V) :
    (L.castCoefficient x y (A.mul_id a)).f
      ((L.composeCoefficients x y y a (A.idObj q)).f (m ⊗ₜ[k] L.coefficientUnit y)) = m := by
  let z := L.coefficientUnit y
  have hz : z ∈ ((L.homModule y y).obj (A.idObj q)).deg 0 0 :=
    ((L.Cat q).castHom (rfl : y = y) (L.id_act y).symm).deg_le 0 0 ((L.Cat q).id_deg y)
  let l := (L.castCoefficient x y (A.mul_id a)).f ∘ₗ
    (L.composeCoefficients x y y a (A.idObj q)).f ∘ₗ
    (TensorProduct.mk k ((L.homModule x y).obj a).V ((L.homModule y y).obj (A.idObj q)).V).flip z
  suffices h : l = LinearMap.id from LinearMap.congr_fun h m
  refine ((L.homModule x y).obj a).hom_ext fun hm qm m' hm_mem => ?_
  change (L.castCoefficient x y (A.mul_id a)).f
    ((L.composeCoefficients x y y a (A.idObj q)).f (m' ⊗ₜ[k] z)) = m'
  rw [L.composeCoefficients_tmul x y y a (A.idObj q) hm_mem hz, mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  let F := (L.act p q).compFunctor (inlFunctor (A.Cat p q) (L.Cat q) a)
  let e := congrArg F.obj (L.id_act y)
  let T := L.Cat p
  have hw : (L.act p q).onTensor ((A.Cat p q).id a) z =
      (T.castHom rfl e.symm).f (T.id (F.obj y)) := F.map_cast_id_target (L.id_act y)
  rw [hw]
  let c := T.castHom (rfl : x = x) (L.act_assoc a (A.idObj q) y)
  have hc : (L.castCoefficient x y (A.mul_id a)).comp c = T.castHom (rfl : x = x) e :=
    T.castHom_comp rfl rfl (L.act_assoc a (A.idObj q) y)
      (congrArg (fun a' => (L.act p q).obj (a', y)) (A.mul_id a))
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f hc) _).trans ?_
  refine (T.castHom_comp_f rfl rfl e _ m').trans ?_
  refine (congrArg (fun f => (T.comp x _ (F.obj y)).f (f ⊗ₜ[k] m'))
    (T.castHom_target_cancel e)).trans ?_
  exact T.id_comp _ _ _

end ExoticS4.Strict.DGBicat

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- An identity seam pushforward with identity coefficient components acts as the identity. -/
theorem DGFunctor.pushBarTensor_id_of_components (F : DGFunctor C C) (e : F = DGFunctor.id C)
    (M : C.RightModule) (L : C.LeftModule)
    (φ : M.Hom (F.restrictRight M)) (ψ : L.Hom (F.restrictLeft L))
    (hM : ∀ a m, cast (congrArg (fun b => (M.obj b).V) (congrArg (fun G => G.obj a) e))
      ((φ.app a).f m) = m)
    (hL : ∀ a l, cast (congrArg (fun b => (L.obj b).V) (congrArg (fun G => G.obj a) e))
      ((ψ.app a).f l) = l)
    (z : (barTensor M L).V) : (F.pushBarTensor φ ψ).f z = z := by
  subst F
  have hφ : φ = DGFunctor.idRightHom M := by
    have h : φ.app = (DGFunctor.idRightHom M).app := by
      funext a
      exact GComplex.Hom.ext (LinearMap.ext (hM a))
    rcases φ with ⟨app, natural⟩
    congr
  have hψ : ψ = DGFunctor.idLeftHom L := by
    have h : ψ.app = (DGFunctor.idLeftHom L).app := by
      funext a
      exact GComplex.Hom.ext (LinearMap.ext (hL a))
    rcases ψ with ⟨app, natural⟩
    congr
  subst φ
  subst ψ
  exact DGFunctor.pushBarTensor_id M L z

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Transport of a right coefficient agrees with the induced cast on its carrier. -/
theorem RightFamily.castCoefficient_f {p q : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) {a b : (A.Cat p q).Obj} (e : a = b)
    (m : ((R.homModule x y).obj a).V) :
    (R.castCoefficient x y e).f m = cast (congrArg (fun c => ((R.homModule x y).obj c).V) e) m := by
  cases e
  rfl

/-- Transport of a left coefficient agrees with the induced cast on its carrier. -/
theorem LeftFamily.castCoefficient_f {p q : A.Conf} (L : A.LeftFamily)
    (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) {a b : (A.Cat p q).Obj} (e : a = b)
    (m : ((L.homModule x y).obj a).V) :
    (L.castCoefficient x y e).f m = cast (congrArg (fun c => ((L.homModule x y).obj c).V) e) m := by
  cases e
  rfl

private theorem RightFamily.coefficientUnit_deg {p : A.Conf}
    (R : A.RightFamily) (x : (R.Cat p).Obj) :
    R.coefficientUnit x ∈ ((R.homModule x x).obj (A.idObj p)).deg 0 0 :=
  ((R.Cat p).castHom (R.act_id x).symm (rfl : x = x)).deg_le 0 0 ((R.Cat p).id_deg x)

private theorem LeftFamily.coefficientUnit_deg {p : A.Conf}
    (L : A.LeftFamily) (x : (L.Cat p).Obj) :
    L.coefficientUnit x ∈ ((L.homModule x x).obj (A.idObj p)).deg 0 0 :=
  ((L.Cat p).castHom (rfl : x = x) (L.id_act x).symm).deg_le 0 0 ((L.Cat p).id_deg x)

private theorem RightFamily.coefficientUnit_closed {p : A.Conf}
    (R : A.RightFamily) (x : (R.Cat p).Obj) :
    ((R.homModule x x).obj (A.idObj p)).d (R.coefficientUnit x) = 0 := by
  let e := (R.Cat p).castHom (R.act_id x).symm (rfl : x = x)
  exact (e.comm_apply ((R.Cat p).id x)).symm.trans
    ((congrArg e.f ((R.Cat p).id_closed x)).trans (map_zero e.f))

private theorem LeftFamily.coefficientUnit_closed {p : A.Conf}
    (L : A.LeftFamily) (x : (L.Cat p).Obj) :
    ((L.homModule x x).obj (A.idObj p)).d (L.coefficientUnit x) = 0 := by
  let e := (L.Cat p).castHom (rfl : x = x) (L.id_act x).symm
  exact (e.comm_apply ((L.Cat p).id x)).symm.trans
    ((congrArg e.f ((L.Cat p).id_closed x)).trans (map_zero e.f))

/-- A length-zero unit on the earlier side acts as the identity on every bar layer (F l.569–574). -/
theorem relTensorComp_unitEarlier (R : A.RightFamily) (L : A.LeftFamily) (x y : RelTensorObj R L)
    (u : (relTensorHom R L x y).V) :
    (relTensorComp R L x x y).f (u ⊗ₜ[k] relTensorUnit R L x) = u := by
  let V := relTensorHom R L x y
  let U := relTensorHom R L x x
  let e := relTensorUnit R L x
  let f := (relTensorComp R L x x y).f ∘ₗ (TensorProduct.mk k V.V U.V).flip e
  suffices hh : f = LinearMap.id from LinearMap.congr_fun hh u
  refine V.hom_ext fun h q v hv => ?_
  let M := R.homModule x.2.1 y.2.1
  let N := R.homModule x.2.1 x.2.1
  let J := L.homModule x.2.2 y.2.2
  let K := L.homModule x.2.2 x.2.2
  let a := A.idObj x.1
  let m := R.coefficientUnit x.2.1
  let l := L.coefficientUnit x.2.2
  let F := inlFunctor (A.Cat x.1 x.1) (A.Cat x.1 y.1) a
  let G := A.hcomp x.1 x.1 y.1
  let φ := inlBoxtimesRightHom N M a m (R.coefficientUnit_deg _) (R.coefficientUnit_closed _)
  let ψ := inlBoxtimesLeftHom K J a l (L.coefficientUnit_deg _) (L.coefficientUnit_closed _)
  let χ := R.composeModule x.2.1 x.2.1 y.2.1
  let ω := L.composeModule x.2.2 x.2.2 y.2.2
  change (G.pushBarTensor χ ω).f ((barTensorShuffle N M K J).f
    (GComplex.koszul V U (v ⊗ₜ[k] e))) = v
  rw [GComplex.koszul_tmul _ _ hv (relTensorUnit_mem R L x), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  change (G.pushBarTensor χ ω).f ((barTensorShuffle N M K J).f
    ((barPair N K a).f (m ⊗ₜ[k] l) ⊗ₜ[k] v)) = v
  have hs := barTensorShuffle_unitLeft N M K J a m l (R.coefficientUnit_deg x.2.1)
    (R.coefficientUnit_closed x.2.1)
    (L.coefficientUnit_deg x.2.2) (L.coefficientUnit_closed x.2.2) v
  refine (congrArg (G.pushBarTensor χ ω).f hs).trans ?_
  refine (DGFunctor.pushBarTensor_comp F G φ χ ψ ω v).trans ?_
  refine DGFunctor.pushBarTensor_id_of_components (G.compFunctor F) (A.identityBandLeft x.1 y.1)
    M J _ _ (fun b n => ?_) (fun b u => ?_) v
  · exact ((R.castCoefficient_f x.2.1 y.2.1 (A.id_mul b) _).symm).trans
      (R.composeCoeff_unitLeft x.2.1 y.2.1 b n)
  · exact ((L.castCoefficient_f x.2.2 y.2.2 (A.id_mul b) _).symm).trans
      (L.composeCoeff_unitLeft x.2.2 y.2.2 b u)

/-- A length-zero unit on the later side acts as the identity on every bar layer (F l.569–574). -/
theorem relTensorComp_unitLater (R : A.RightFamily) (L : A.LeftFamily) (x y : RelTensorObj R L)
    (u : (relTensorHom R L x y).V) :
    (relTensorComp R L x y y).f (relTensorUnit R L y ⊗ₜ[k] u) = u := by
  let V := relTensorHom R L x y
  let U := relTensorHom R L y y
  let e := relTensorUnit R L y
  let f := (relTensorComp R L x y y).f ∘ₗ TensorProduct.mk k U.V V.V e
  suffices hh : f = LinearMap.id from LinearMap.congr_fun hh u
  refine V.hom_ext fun h q v hv => ?_
  let M := R.homModule x.2.1 y.2.1
  let N := R.homModule y.2.1 y.2.1
  let J := L.homModule x.2.2 y.2.2
  let K := L.homModule y.2.2 y.2.2
  let a := A.idObj y.1
  let m := R.coefficientUnit y.2.1
  let l := L.coefficientUnit y.2.2
  let F := inrFunctor (A.Cat x.1 y.1) (A.Cat y.1 y.1) a
  let G := A.hcomp x.1 y.1 y.1
  let φ := inrBoxtimesRightHom M N a m (R.coefficientUnit_deg _) (R.coefficientUnit_closed _)
  let ψ := inrBoxtimesLeftHom J K a l (L.coefficientUnit_deg _) (L.coefficientUnit_closed _)
  let χ := R.composeModule x.2.1 y.2.1 y.2.1
  let ω := L.composeModule x.2.2 y.2.2 y.2.2
  change (G.pushBarTensor χ ω).f ((barTensorShuffle M N J K).f
    (GComplex.koszul U V (e ⊗ₜ[k] v))) = v
  rw [GComplex.koszul_tmul _ _ (relTensorUnit_mem R L y) hv, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul]
  change (G.pushBarTensor χ ω).f ((barTensorShuffle M N J K).f
    (v ⊗ₜ[k] (barPair N K a).f (m ⊗ₜ[k] l))) = v
  have hs := barTensorShuffle_unitRight M N J K a m l (R.coefficientUnit_deg y.2.1)
    (R.coefficientUnit_closed y.2.1)
    (L.coefficientUnit_deg y.2.2) (L.coefficientUnit_closed y.2.2) v
  refine (congrArg (G.pushBarTensor χ ω).f hs).trans ?_
  refine (DGFunctor.pushBarTensor_comp F G φ χ ψ ω v).trans ?_
  refine DGFunctor.pushBarTensor_id_of_components (G.compFunctor F) (A.identityBandRight x.1 y.1)
    M J _ _ (fun b n => ?_) (fun b u => ?_) v
  · exact ((R.castCoefficient_f x.2.1 y.2.1 (A.mul_id b) _).symm).trans
      (R.composeCoeff_unitRight x.2.1 y.2.1 b n)
  · exact ((L.castCoefficient_f x.2.2 y.2.2 (A.mul_id b) _).symm).trans
      (L.composeCoeff_unitRight x.2.2 y.2.2 b u)

end ExoticS4.Strict.DGBicat
