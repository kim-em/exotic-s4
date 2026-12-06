/-
Unit laws for twisted cyclic gluing.
Route S K.9; F l.569–574.
-/
module

public import ExoticS4.Lib.Strict.TraceStacking
public import ExoticS4.Lib.Strict.TraceShuffleCoherence
public import ExoticS4.Lib.Strict.BarComposeMap

/-!
# Units in cyclic gluing

The identity is the length-zero class of the cut-piece identity at the
identity band. The strict face identities control its coefficient actions.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

private theorem DGFunctor.map_castId (F : DGFunctor C D) {a b c : C.Obj} (ea : a = c) (eb : b = c) :
    (D.castHom (congrArg F.obj ea) (congrArg F.obj eb)).f
      ((F.map a b).f ((C.castHom ea.symm eb.symm).f (C.id c))) = D.id (F.obj c) := by
  subst a
  subst b
  exact F.map_id c

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open TensorProduct DGCat BarShuffle

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Transport a twisted cyclic coefficient in both seam bands. -/
def castTwistedTraceCoefficient (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) {a a' b b' : (A.Cat x.1 y.1).Obj}
    (ea : a = a') (eb : b = b') :
    GComplex.Hom ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b)
      ((twistedTraceCoefficient M T.toSeamTwist x y).obj a' b') :=
  (M.Cat (T.conf x.1) y.1).castHom
    (congrArg (fun a => (M.actR (T.conf x.1) x.1 y.1).obj (x.2, a)) ea)
    (congrArg (fun b => (M.actL (T.conf x.1) (T.conf y.1) y.1).obj ((T.map x.1 y.1).obj b, y.2)) eb)

theorem castTwistedTraceCoefficient_f (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) {a a' b b' : (A.Cat x.1 y.1).Obj}
    (ea : a = a') (eb : b = b') (v : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).V) :
    (castTwistedTraceCoefficient M T x y ea eb).f v =
      cast (congrArg (fun p => ((twistedTraceCoefficient M T.toSeamTwist x y).obj p.1 p.2).V)
        (Prod.ext ea eb : (a, b) = (a', b'))) v := by
  cases ea
  cases eb
  rfl

private theorem twistedTraceUnitCoefficient_deg (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    twistedTraceUnitCoefficient M T x ∈
      ((twistedTraceCoefficient M T.toSeamTwist x x).obj (A.idObj x.1) (A.idObj x.1)).deg 0 0 := by
  let p := x.1
  let q := T.conf p
  let E := M.Cat q p
  let e := (congrArg (fun b => (M.actL q q p).obj (b, x.2)) (T.map_idObj p)).trans (M.id_actL x.2)
  exact (E.castHom (M.actR_id x.2).symm e.symm).deg_le 0 0 (E.id_deg x.2)

private theorem twistedTraceUnitCoefficient_closed (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    ((twistedTraceCoefficient M T.toSeamTwist x x).obj (A.idObj x.1) (A.idObj x.1)).d
      (twistedTraceUnitCoefficient M T x) = 0 := by
  let p := x.1
  let q := T.conf p
  let E := M.Cat q p
  let e := (congrArg (fun b => (M.actL q q p).obj (b, x.2)) (T.map_idObj p)).trans (M.id_actL x.2)
  let F := E.castHom (M.actR_id x.2).symm e.symm
  exact (F.comm_apply (E.id x.2)).symm.trans ((congrArg F.f (E.id_closed x.2)).trans (map_zero _))

private theorem LeftFamily.whisker_unit {p : A.Conf} (L : A.LeftFamily)
    {a : (A.Cat p p).Obj} (e : a = A.idObj p) (x y : (L.Cat p).Obj) (u : ((L.Cat p).Hom x y).V) :
    ((L.Cat p).castHom ((congrArg (fun b => (L.act p p).obj (b, x)) e).trans (L.id_act x))
      ((congrArg (fun b => (L.act p p).obj (b, y)) e).trans (L.id_act y))).f
        ((L.whisker a x y).f u) = u := by
  subst a
  exact L.id_act_hom x y u

theorem twistedTraceComposeCoefficients_unitEarlier (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) (a b : (A.Cat x.1 y.1).Obj)
    (u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).V) :
    (castTwistedTraceCoefficient M T x y (A.id_mul a) (A.id_mul b)).f
      ((twistedTraceComposeCoefficients M T x x y (A.idObj x.1) (A.idObj x.1) a b).f
        (twistedTraceUnitCoefficient M T x ⊗ₜ[k] u)) = u := by
  let p := x.1
  let q := y.1
  let tp := T.conf p
  let tq := T.conf q
  let U := (M.actR tp p q).obj (x.2, a)
  let tb := (T.map p q).obj b
  let V := (M.actL tp tq q).obj (tb, y.2)
  let ti := (T.map p p).obj (A.idObj p)
  let E := M.Cat tp q
  let L := M.leftSlice q
  let E₀ := M.Cat tp p
  let u₀ := twistedTraceUnitCoefficient M T x
  let R := twistedTraceCoefficient M T.toSeamTwist x y
  let f := (castTwistedTraceCoefficient M T x y (A.id_mul a) (A.id_mul b)).f ∘ₗ
    (twistedTraceComposeCoefficients M T x x y (A.idObj p) (A.idObj p) a b).f ∘ₗ
      TensorProduct.mk k _ (R.obj a b).V u₀
  suffices heq : f = LinearMap.id from LinearMap.congr_fun heq u
  refine (R.obj a b).hom_ext fun h q' n hn => ?_
  let A₀ := (M.actR tp p p).obj (x.2, A.idObj p)
  let B₀ := (M.actL tp tp p).obj (ti, x.2)
  let eA₀ : A₀ = x.2 := M.actR_id x.2
  let eB₀ : B₀ = x.2 := (congrArg (fun b => (M.actL tp tp p).obj (b, x.2)) (T.map_idObj p)).trans
    (M.id_actL x.2)
  let F := (M.actR tp p q).compFunctor (inrFunctor E₀ (A.Cat p q) a)
  let S := F.obj A₀
  let J := (M.actL tp tp q).obj (ti, U)
  let W := (M.actL tp tp q).obj (ti, V)
  let ej := M.actL_actR ti x.2 a
  let eS := congrArg F.obj eA₀
  let eJ := (congrArg (fun b => (M.actL tp tp q).obj (b, U)) (T.map_idObj p)).trans (M.id_actL U)
  let eW := (congrArg (fun b => (M.actL tp tp q).obj (b, V)) (T.map_idObj p)).trans (M.id_actL V)
  let g := (E.castHom (rfl : S = S) ej).f ((F.map A₀ B₀).f u₀)
  let n' := (L.whisker ti U V).f n
  have hg : (E.castHom eS eJ).f g = E.id U := by
    refine (LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (rfl : S = S) eS ej eJ)) ((F.map A₀ B₀).f u₀)).trans ?_
    exact F.map_castId eA₀ eB₀
  have hN : (E.castHom eJ eW).f n' = n := L.whisker_unit (T.map_idObj p) U V n
  let es := M.actR_assoc x.2 (A.idObj p) a
  let et := (M.actL_assoc ti tb y.2).trans (congrArg
    (fun b => (M.actL tp tq q).obj (b, y.2)) (T.map_mulObj (A.idObj p) b).symm)
  let es' := congrArg (fun a => (M.actR tp p q).obj (x.2, a)) (A.id_mul a)
  let et' := congrArg (fun b => (M.actL tp tq q).obj ((T.map p q).obj b, y.2)) (A.id_mul b)
  let H := (E.castHom es et).f ∘ₗ (E.comp S J W).f ∘ₗ
    TensorProduct.map (L.whisker ti U V).f
      ((E.castHom (rfl : S = S) ej).comp ((M.rightSlice tp).whisker A₀ B₀ a)).f
  have hK := GComplex.koszul_tmul _ _ (twistedTraceUnitCoefficient_deg M T x) hn
  have hK' := (congrArg H hK).trans (map_zsmul H _ _)
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hK'
  refine (congrArg (E.castHom es' et').f hK').trans ?_
  change (E.castHom es' et').f ((E.castHom es et).f (E.compL S J W n' g)) = n
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp es es' et et')) _).trans ?_
  change (E.castHom eS eW).f (E.compL S J W n' g) = n
  exact (E.castHom_comp_f eS eJ eW n' g).trans
    ((congrArg₂ (fun v w => (E.comp U U V).f (v ⊗ₜ[k] w)) hN hg).trans (E.compL_id U V n))

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open TensorProduct DGCat BarShuffle

variable {k : Type} [CommRing k] {A : DGBicat k}

theorem twistedTraceComposeCoefficients_unitLater (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) (a b : (A.Cat x.1 y.1).Obj)
    (u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).V) :
    (castTwistedTraceCoefficient M T x y (A.mul_id a) (A.mul_id b)).f
      ((twistedTraceComposeCoefficients M T x y y a b (A.idObj y.1) (A.idObj y.1)).f
        (u ⊗ₜ[k] twistedTraceUnitCoefficient M T y)) = u := by
  let p := x.1
  let q := y.1
  let tp := T.conf p
  let tq := T.conf q
  let U := (M.actR tp p q).obj (x.2, a)
  let tb := (T.map p q).obj b
  let V := (M.actL tp tq q).obj (tb, y.2)
  let ti := (T.map q q).obj (A.idObj q)
  let E := M.Cat tp q
  let E₀ := M.Cat tq q
  let L := M.leftSlice q
  let u₀ := twistedTraceUnitCoefficient M T y
  let R := twistedTraceCoefficient M T.toSeamTwist x y
  let f := (castTwistedTraceCoefficient M T x y (A.mul_id a) (A.mul_id b)).f ∘ₗ
    (twistedTraceComposeCoefficients M T x y y a b (A.idObj q) (A.idObj q)).f ∘ₗ
      (TensorProduct.mk k (R.obj a b).V _).flip u₀
  suffices heq : f = LinearMap.id from LinearMap.congr_fun heq u
  refine (R.obj a b).hom_ext fun h q' n hn => ?_
  let A₀ := (M.actR tq q q).obj (y.2, A.idObj q)
  let B₀ := (M.actL tq tq q).obj (ti, y.2)
  let eA₀ : A₀ = y.2 := M.actR_id y.2
  let eB₀ : B₀ = y.2 := (congrArg (fun b => (M.actL tq tq q).obj (b, y.2)) (T.map_idObj q)).trans
    (M.id_actL y.2)
  let F := (M.actL tp tq q).compFunctor (inlFunctor (A.Cat tp tq) E₀ tb)
  let S := (M.actR tp q q).obj (U, A.idObj q)
  let J := F.obj A₀
  let W := F.obj B₀
  let ej := M.actL_actR tb y.2 (A.idObj q)
  let eS := M.actR_id U
  let eJ := congrArg F.obj eA₀
  let eW := congrArg F.obj eB₀
  let g := (E.castHom (rfl : S = S) ej).f ((M.actR tp q q).onTensor n ((A.Cat q q).id (A.idObj q)))
  let n' := (F.map A₀ B₀).f u₀
  have hN : (E.castHom eJ eW).f n' = E.id V := F.map_castId eA₀ eB₀
  have hg : (E.castHom eS eJ).f g = n := by
    refine (LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (rfl : S = S) eS ej eJ)) _).trans ?_
    exact M.actR_id_hom U V n
  let es := M.actR_assoc x.2 a (A.idObj q)
  let et := (M.actL_assoc tb ti y.2).trans (congrArg
    (fun b => (M.actL tp tq q).obj (b, y.2)) (T.map_mulObj b (A.idObj q)).symm)
  let es' := congrArg (fun a => (M.actR tp p q).obj (x.2, a)) (A.mul_id a)
  let et' := congrArg (fun b => (M.actL tp tq q).obj ((T.map p q).obj b, y.2)) (A.mul_id b)
  let H := (E.castHom es et).f ∘ₗ (E.comp S J W).f ∘ₗ
    TensorProduct.map (L.whisker tb A₀ B₀).f
      ((E.castHom (rfl : S = S) ej).comp ((M.rightSlice tp).whisker U V (A.idObj q))).f
  have hK := GComplex.koszul_tmul _ _ hn (twistedTraceUnitCoefficient_deg M T y)
  have hK' := (congrArg H hK).trans (map_zsmul H _ _)
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hK'
  refine (congrArg (E.castHom es' et').f hK').trans ?_
  change (E.castHom es' et').f ((E.castHom es et).f (E.compL S J W n' g)) = n
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp es es' et et')) _).trans ?_
  change (E.castHom eS eW).f (E.compL S J W n' g) = n
  exact (E.castHom_comp_f eS eJ eW n' g).trans
    ((congrArg₂ (fun v w => (E.comp U V V).f (v ⊗ₜ[k] w)) hN hg).trans (E.id_comp U V n))

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.Trace

open DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- An identity seam pushforward acts as the identity when its transported coefficients do. -/
theorem pushHom_id_of_components (F : DGFunctor C C) (h : F = DGFunctor.id C)
    (P : Bimodule C C) (φ : Bimodule.Hom P ((P.restrictSource F).restrictTarget F))
    (hφ : ∀ a b m, cast (congrArg (fun G => (P.obj (G.obj a) (G.obj b)).V) h)
      ((φ.app a b).f m) = m)
    (u : (complex P).V) : (pushHom φ).f u = u := by
  subst F
  have hφ' : φ = idPushCoefficient P := Bimodule.Hom.ext hφ
  subst φ
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f (pushHom_id P)) u

end ExoticS4.Strict.Trace

namespace ExoticS4.Strict.DGBicat

open TensorProduct DGCat

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- The earlier length-zero identity acts as a unit on every twisted trace chain (F l.569–574). -/
theorem twistedTraceComp_unitEarlier (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) (u : (twistedTraceHom M T.toSeamTwist x y).V) :
    (twistedTraceComp M T x x y).f (u ⊗ₜ[k] twistedTraceUnit M T x) = u := by
  let P := twistedTraceCoefficient M T.toSeamTwist x y
  let Q := twistedTraceCoefficient M T.toSeamTwist x x
  let U := twistedTraceHom M T.toSeamTwist x y
  let V := twistedTraceHom M T.toSeamTwist x x
  let e := twistedTraceUnit M T x
  let f := (twistedTraceComp M T x x y).f ∘ₗ (TensorProduct.mk k U.V V.V).flip e
  suffices heq : f = LinearMap.id from LinearMap.congr_fun heq u
  refine U.hom_ext fun h q v hv => ?_
  let a := A.idObj x.1
  let m := twistedTraceUnitCoefficient M T x
  let F := inlFunctor (A.Cat x.1 x.1) (A.Cat x.1 y.1) a
  let G := A.hcomp x.1 x.1 y.1
  let φ := Trace.inlCoefficient Q P a m
    (twistedTraceUnitCoefficient_deg M T x) (twistedTraceUnitCoefficient_closed M T x)
  let ψ := twistedTraceComposeModule M T x x y
  change (Trace.pushHom ψ).f ((Trace.shuffle Q P).f (GComplex.koszul U V (v ⊗ₜ[k] e))) = v
  rw [GComplex.koszul_tmul _ _ hv (twistedTraceUnit_deg M T x), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  change (Trace.pushHom ψ).f ((Trace.shuffle Q P).f (Trace.insertZero Q a m ⊗ₜ[k] v)) = v
  have hs := Trace.shuffle_unitLeft Q P a m (twistedTraceUnitCoefficient_deg M T x)
    (twistedTraceUnitCoefficient_closed M T x) v
  refine (congrArg (Trace.pushHom ψ).f hs).trans ?_
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.pushHom_comp φ ψ).symm) v).trans ?_
  refine Trace.pushHom_id_of_components (G.compFunctor F) (A.identityBandLeft x.1 y.1) P _ ?_ v
  intro b c n
  exact ((castTwistedTraceCoefficient_f M T x y (A.id_mul b) (A.id_mul c) _).symm).trans
    (twistedTraceComposeCoefficients_unitEarlier M T x y b c n)

/-- The later length-zero identity acts as a unit on every twisted trace chain (F l.569–574). -/
theorem twistedTraceComp_unitLater (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : TwistedTraceObj M T.toSeamTwist) (u : (twistedTraceHom M T.toSeamTwist x y).V) :
    (twistedTraceComp M T x y y).f (twistedTraceUnit M T y ⊗ₜ[k] u) = u := by
  let P := twistedTraceCoefficient M T.toSeamTwist x y
  let Q := twistedTraceCoefficient M T.toSeamTwist y y
  let U := twistedTraceHom M T.toSeamTwist x y
  let V := twistedTraceHom M T.toSeamTwist y y
  let e := twistedTraceUnit M T y
  let f := (twistedTraceComp M T x y y).f ∘ₗ TensorProduct.mk k V.V U.V e
  suffices heq : f = LinearMap.id from LinearMap.congr_fun heq u
  refine U.hom_ext fun h q v hv => ?_
  let a := A.idObj y.1
  let m := twistedTraceUnitCoefficient M T y
  let F := inrFunctor (A.Cat x.1 y.1) (A.Cat y.1 y.1) a
  let G := A.hcomp x.1 y.1 y.1
  let φ := Trace.inrCoefficient P Q a m
    (twistedTraceUnitCoefficient_deg M T y) (twistedTraceUnitCoefficient_closed M T y)
  let ψ := twistedTraceComposeModule M T x y y
  change (Trace.pushHom ψ).f ((Trace.shuffle P Q).f (GComplex.koszul V U (e ⊗ₜ[k] v))) = v
  rw [GComplex.koszul_tmul _ _ (twistedTraceUnit_deg M T y) hv, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul]
  change (Trace.pushHom ψ).f ((Trace.shuffle P Q).f (v ⊗ₜ[k] Trace.insertZero Q a m)) = v
  have hs := Trace.shuffle_unitRight P Q a m (twistedTraceUnitCoefficient_deg M T y)
    (twistedTraceUnitCoefficient_closed M T y) v
  refine (congrArg (Trace.pushHom ψ).f hs).trans ?_
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.pushHom_comp φ ψ).symm) v).trans ?_
  refine Trace.pushHom_id_of_components (G.compFunctor F) (A.identityBandRight x.1 y.1) P _ ?_ v
  intro b c n
  exact ((castTwistedTraceCoefficient_f M T x y (A.mul_id b) (A.mul_id c) _).symm).trans
    (twistedTraceComposeCoefficients_unitLater M T x y b c n)

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open TensorProduct DGCat

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- The ordinary trace unit is the image of the identity-twist unit. -/
def traceUnit (M : A.BimoduleFamily) (x : Σ p : A.Conf, (M.Cat p p).Obj) :
    (traceHom M x x).V :=
  (Trace.mapHom (identityToOrdinaryCoefficient M x x)).f
    (twistedTraceUnit M (StrictSeamTwist.identity A) x)

/-- The coefficient comparison from the identity twist and back is the identity on chains. -/
theorem toIdentity_fromIdentity (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj)
    (u : (twistedTraceHom M (SeamTwist.identity A) x y).V) :
    (Trace.mapHom (ordinaryToIdentityCoefficient M x y)).f
      ((Trace.mapHom (identityToOrdinaryCoefficient M x y)).f u) = u := by
  let φ := ordinaryToIdentityCoefficient M x y
  let ψ := identityToOrdinaryCoefficient M x y
  let P := twistedTraceCoefficient M (SeamTwist.identity A) x y
  have h : φ.comp ψ = Bimodule.Hom.id P := Bimodule.Hom.ext fun _ _ _ => rfl
  exact (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.mapHom_comp φ ψ).symm) u).trans
    (LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((congrArg Trace.mapHom h).trans (Trace.mapHom_id (P := P)))) u)

private theorem fromIdentity_toIdentity (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj)
    (u : (traceHom M x y).V) :
    (Trace.mapHom (identityToOrdinaryCoefficient M x y)).f
      ((Trace.mapHom (ordinaryToIdentityCoefficient M x y)).f u) = u := by
  let φ := ordinaryToIdentityCoefficient M x y
  let ψ := identityToOrdinaryCoefficient M x y
  let P := M.homBimodule x.2 y.2
  have h : ψ.comp φ = Bimodule.Hom.id P := Bimodule.Hom.ext fun _ _ _ => rfl
  exact (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.mapHom_comp ψ φ).symm) u).trans
    (LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((congrArg Trace.mapHom h).trans (Trace.mapHom_id (P := P)))) u)

/-- Earlier ordinary trace unit law (F l.569–574). -/
theorem traceComp_unitEarlier (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj)
    (u : (traceHom M x y).V) : (traceComp M x x y).f (u ⊗ₜ[k] traceUnit M x) = u := by
  let T := StrictSeamTwist.identity A
  let φ := Trace.mapHom (ordinaryToIdentityCoefficient M x y)
  let ψ := Trace.mapHom (identityToOrdinaryCoefficient M x y)
  change ψ.f ((twistedTraceComp M T x x y).f (φ.f u ⊗ₜ[k]
    (Trace.mapHom (ordinaryToIdentityCoefficient M x x)).f
      ((Trace.mapHom (identityToOrdinaryCoefficient M x x)).f (twistedTraceUnit M T x)))) = u
  rw [toIdentity_fromIdentity, twistedTraceComp_unitEarlier]
  exact fromIdentity_toIdentity M x y u

/-- Later ordinary trace unit law (F l.569–574). -/
theorem traceComp_unitLater (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj)
    (u : (traceHom M x y).V) : (traceComp M x y y).f (traceUnit M y ⊗ₜ[k] u) = u := by
  let T := StrictSeamTwist.identity A
  let φ := Trace.mapHom (ordinaryToIdentityCoefficient M x y)
  let ψ := Trace.mapHom (identityToOrdinaryCoefficient M x y)
  change ψ.f ((twistedTraceComp M T x y y).f
    ((Trace.mapHom (ordinaryToIdentityCoefficient M y y)).f
      ((Trace.mapHom (identityToOrdinaryCoefficient M y y)).f
        (twistedTraceUnit M T y)) ⊗ₜ[k] φ.f u)) = u
  rw [toIdentity_fromIdentity, twistedTraceComp_unitLater]
  exact fromIdentity_toIdentity M x y u

end ExoticS4.Strict.DGBicat
