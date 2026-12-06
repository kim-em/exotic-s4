/-
Stacking coefficients for cyclic gluing.
Route S K.9; F l.263–266, 562–576; X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.RelativeComposition
public import ExoticS4.Lib.Strict.BarShuffleNaturality
public import ExoticS4.Lib.Strict.BandStackingCoherence
public import ExoticS4.Lib.Strict.RelativeUnit
public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.TraceShuffleNormalized

/-!
# Strict seam twists and their stacking coefficients

The seam twist carries identity bands and preserves horizontal stacking.
Trace composition transports the left band through this functor and uses the
strict interchange of the two actions on the cut piece.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- A seam identification compatible with strict band units and horizontal stacking
(F l.562–574; X l.5857–5864). -/
structure StrictSeamTwist (A : DGBicat k) extends SeamTwist A where
  map_idObj : ∀ p, (map p p).obj (A.idObj p) = A.idObj (conf p)
  map_mulObj : ∀ {p q r} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj),
    (map p r).obj (A.mulObj a b) = A.mulObj ((map p q).obj a) ((map q r).obj b)
  map_mul_hom : ∀ {p q r} (a a' : (A.Cat p q).Obj) (b b' : (A.Cat q r).Obj)
      (f : ((A.Cat p q).Hom a a').V) (g : ((A.Cat q r).Hom b b').V),
    ((A.Cat (conf p) (conf r)).castHom (map_mulObj a b) (map_mulObj a' b')).f
      (((map p r).map (A.mulObj a b) (A.mulObj a' b')).f ((A.hcomp p q r).onTensor f g)) =
      (A.hcomp (conf p) (conf q) (conf r)).onTensor
        (((map p q).map a a').f f) (((map q r).map b b').f g)

/-- A strict seam twist with inverse band functors and bijective configurations
(X l.5857–5864). -/
structure SeamAutomorphism (A : DGBicat k) extends StrictSeamTwist A where
  conf_bijective : Function.Bijective conf
  /-- Inverse dg functor on each band category. -/
  inv : ∀ p q, DGFunctor (A.Cat (conf p) (conf q)) (A.Cat p q)
  inv_map : ∀ p q, (inv p q).compFunctor (map p q) = DGFunctor.id (A.Cat p q)
  map_inv : ∀ p q, (map p q).compFunctor (inv p q) = DGFunctor.id (A.Cat (conf p) (conf q))

/-- The identity seam twist gives ordinary self-gluing. -/
def StrictSeamTwist.identity (A : DGBicat k) : A.StrictSeamTwist where
  toSeamTwist := SeamTwist.identity A
  map_idObj _ := rfl
  map_mulObj _ _ := rfl
  map_mul_hom _ _ _ _ _ _ := rfl

/-- Compose two twisted cyclic coefficients along horizontal band stacking
(F l.263–266, 562–576; X l.5857–5864). -/
def twistedTraceComposeCoefficients (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a b : (A.Cat x.1 y.1).Obj) (c d : (A.Cat y.1 z.1).Obj) :
    GComplex.Hom
      (((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).tensor
        ((twistedTraceCoefficient M T.toSeamTwist y z).obj c d))
      ((twistedTraceCoefficient M T.toSeamTwist x z).obj (A.mulObj a c) (A.mulObj b d)) :=
  let tb := (T.map x.1 y.1).obj b
  let td := (T.map y.1 z.1).obj d
  let E := M.Cat (T.conf x.1) z.1
  let X := (M.actR (T.conf x.1) x.1 y.1).obj (x.2, a)
  let Y := (M.actL (T.conf x.1) (T.conf y.1) y.1).obj (tb, y.2)
  let U := (M.actR (T.conf y.1) y.1 z.1).obj (y.2, c)
  let V := (M.actL (T.conf y.1) (T.conf z.1) z.1).obj (td, z.2)
  let S := (M.actR (T.conf x.1) y.1 z.1).obj (X, c)
  let J := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, U)
  let W := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, V)
  let source := M.actR_assoc x.2 a c
  let target := (M.actL_assoc tb td z.2).trans (congrArg
    (fun e => (M.actL (T.conf x.1) (T.conf z.1) z.1).obj (e, z.2)) (T.map_mulObj b d).symm)
  let rightWhisker := (E.castHom (rfl : S = S) (M.actL_actR tb y.2 c)).comp
    ((M.rightSlice (T.conf x.1)).whisker X Y c)
  let leftWhisker := (M.leftSlice z.1).whisker tb U V
  (E.castHom source target).comp ((E.comp S J W).comp
    ((leftWhisker.tensorMap rightWhisker).comp (GComplex.koszulHom _ _)))

end ExoticS4.Strict.DGBicat

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

theorem DGFunctor.transported_precomp (F : DGFunctor C D) {a b c : C.Obj} {a' b' : D.Obj}
    (ea : a' = F.obj a) (eb : b' = F.obj b)
    (u : (C.Hom b c).V) (f : (C.Hom a b).V) (f' : (D.Hom a' b').V)
    (hf : (D.castHom ea eb).f f' = (F.map a b).f f) :
    (D.castHom ea.symm (rfl : F.obj c = F.obj c)).f ((F.map a c).f (C.compL a b c u f)) =
      D.compL a' b' (F.obj c)
        ((D.castHom eb.symm (rfl : F.obj c = F.obj c)).f ((F.map b c).f u)) f' := by
  subst a'
  subst b'
  change f' = (F.map a b).f f at hf
  subst f'
  exact F.map_comp a b c f u

theorem DGFunctor.transported_postcomp (F : DGFunctor C D) {a b c : C.Obj} {b' c' : D.Obj}
    (eb : F.obj b = b') (ec : F.obj c = c')
    (u : (C.Hom a b).V) (g : (C.Hom b c).V) (g' : (D.Hom b' c').V)
    (hg : (D.castHom eb ec).f ((F.map b c).f g) = g') :
    (D.castHom (rfl : F.obj a = F.obj a) ec).f ((F.map a c).f (C.compL a b c g u)) =
      D.compL (F.obj a) b' c' g'
        ((D.castHom (rfl : F.obj a = F.obj a) eb).f ((F.map a b).f u)) := by
  subst b'
  subst c'
  change (F.map b c).f g = g' at hg
  subst g'
  exact F.map_comp a b c u g

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Whiskering on the left commutes with the right coefficient action (F l.562–576). -/
def BimoduleFamily.leftWhiskerRightHom (M : A.BimoduleFamily) {l p q r : A.Conf}
    (b : (A.Cat l p).Obj) (y : (M.Cat p q).Obj) (z : (M.Cat p r).Obj) :
    ((M.rightSlice p).homModule y z).Hom
      ((M.rightSlice l).homModule ((M.actL l p q).obj (b, y)) ((M.actL l p r).obj (b, z))) where
  app c := ((M.Cat l r).castHom (M.actL_actR b y c).symm rfl).comp
    ((M.leftSlice r).whisker b ((M.actR p q r).obj (y, c)) z)
  natural c c' f u := by
    let F := (M.actL l p r).compFunctor (inlFunctor (A.Cat l p) (M.Cat p r) b)
    let Y := (M.actL l p q).obj (b, y)
    let g := (M.actR p q r).onTensor ((M.Cat p q).id y) f
    let g' := (M.actR l q r).onTensor ((M.Cat l q).id Y) f
    have hid : (M.actL l p q).onTensor ((A.Cat l p).id b) ((M.Cat p q).id y) =
        (M.Cat l q).id Y := (M.actL l p q).map_id (b, y)
    have h : ((M.Cat l r).castHom (M.actL_actR b y c) (M.actL_actR b y c')).f g' =
        (F.map _ _).f g := by
      refine (congrArg (fun w => ((M.Cat l r).castHom (M.actL_actR b y c)
        (M.actL_actR b y c')).f ((M.actR l q r).onTensor w f)) hid.symm).trans ?_
      exact M.actL_actR_hom b b y y c c' ((A.Cat l p).id b) ((M.Cat p q).id y) f
    exact F.transported_precomp (M.actL_actR b y c) (M.actL_actR b y c') u g g' h

/-- Whiskering on the right commutes with the left coefficient action (F l.562–576). -/
def BimoduleFamily.rightWhiskerLeftHom (M : A.BimoduleFamily) {p q r s : A.Conf}
    (c : (A.Cat r s).Obj) (x : (M.Cat p r).Obj) (y : (M.Cat q r).Obj) :
    ((M.leftSlice r).homModule x y).Hom
      ((M.leftSlice s).homModule ((M.actR p r s).obj (x, c)) ((M.actR q r s).obj (y, c))) where
  app b := ((M.Cat p s).castHom rfl (M.actL_actR b y c)).comp
    ((M.rightSlice p).whisker x ((M.actL p q r).obj (b, y)) c)
  natural b b' f u := by
    let F := (M.actR p r s).compFunctor (inrFunctor (M.Cat p r) (A.Cat r s) c)
    let Y := (M.actR q r s).obj (y, c)
    let g := (M.actL p q r).onTensor f ((M.Cat q r).id y)
    let g' := (M.actL p q s).onTensor f ((M.Cat q s).id Y)
    have hid : (M.actR q r s).onTensor ((M.Cat q r).id y) ((A.Cat r s).id c) =
        (M.Cat q s).id Y := (M.actR q r s).map_id (y, c)
    have h : ((M.Cat p s).castHom (M.actL_actR b y c) (M.actL_actR b' y c)).f
        ((F.map _ _).f g) = g' :=
      (M.actL_actR_hom b b' y y c c f ((M.Cat q r).id y) ((A.Cat r s).id c)).trans
        (congrArg (fun w => (M.actL p q s).onTensor f w) hid)
    exact F.transported_postcomp (M.actL_actR b y c) (M.actL_actR b' y c) u g g' h

end ExoticS4.Strict.DGBicat

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Compose two strict right module maps over one seam category. -/
def RightModule.Hom.comp {M N P : C.RightModule} (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app a := (ψ.app a).comp (φ.app a)
  natural a b f x := (congrArg (ψ.app a).f (φ.natural a b f x)).trans
    (ψ.natural a b f ((φ.app b).f x))

/-- Compose two strict left module maps over one seam category. -/
def LeftModule.Hom.comp {M N P : C.LeftModule} (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app a := (ψ.app a).comp (φ.app a)
  natural a b f x := (congrArg (ψ.app b).f (φ.natural a b f x)).trans
    (ψ.natural a b f ((φ.app a).f x))

/-- Restrict both sides of a right module map along a seam functor. -/
def DGFunctor.restrictRightHom (F : DGFunctor C D) {M N : D.RightModule} (φ : M.Hom N) :
    (F.restrictRight M).Hom (F.restrictRight N) where
  app a := φ.app (F.obj a)
  natural a b f x := φ.natural (F.obj a) (F.obj b) ((F.map a b).f f) x

/-- Restrict both sides of a left module map along a seam functor. -/
def DGFunctor.restrictLeftHom (F : DGFunctor C D) {M N : D.LeftModule} (φ : M.Hom N) :
    (F.restrictLeft M).Hom (F.restrictLeft N) where
  app a := φ.app (F.obj a)
  natural a b f x := φ.natural (F.obj a) (F.obj b) ((F.map a b).f f) x

private theorem tensor_id_map (a b : (C.tensor D).Obj) (f : ((C.tensor D).Hom a b).V) :
    (((DGFunctor.id C).tensor (DGFunctor.id D)).map a b).f f = f :=
  LinearMap.congr_fun (TensorProduct.map_id (R := k)) f

/-- The external product with the unchanged first right module. -/
def RightModule.Hom.boxtimesIdLeft (M : C.RightModule) {N N' : D.RightModule} (φ : N.Hom N') :
    (M.boxtimes N).Hom (M.boxtimes N') where
  app p := (GComplex.Hom.id (M.obj p.1)).tensorMap (φ.app p.2)
  natural a b f x := by
    let φ' : N.Hom ((DGFunctor.id D).restrictRight N') :=
      { app := φ.app, natural := φ.natural }
    let ψ := (DGFunctor.idRightHom M).boxtimes (DGFunctor.id C) (DGFunctor.id D) φ'
    exact (ψ.natural a b f x).trans
      (congrArg (fun u => (M.boxtimes N').actR a b ((ψ.app b).f x) u) (tensor_id_map a b f))

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Transport the target of a right Hom-module. -/
def RightFamily.castTargetModule {p q : A.Conf} (R : A.RightFamily)
    (x : (R.Cat p).Obj) {y z : (R.Cat q).Obj} (e : y = z) :
    (R.homModule x y).Hom (R.homModule x z) where
  app a := (R.Cat q).castHom rfl e
  natural _ _ _ _ := by subst z; rfl

/-- Transport the source of a left Hom-module. -/
def LeftFamily.castSourceModule {p q : A.Conf} (L : A.LeftFamily)
    {x y : (L.Cat p).Obj} (z : (L.Cat q).Obj) (e : x = y) :
    (L.homModule x z).Hom (L.homModule y z) where
  app a := (L.Cat p).castHom e rfl
  natural _ _ _ _ := by subst y; rfl

/-- Composition of the right module slices of the twisted trace coefficient (F l.562–576). -/
def twistedTraceComposeRight (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist) (b : (A.Cat x.1 y.1).Obj) (d : (A.Cat y.1 z.1).Obj) :
    (((twistedTraceCoefficient M T.toSeamTwist x y).right b).boxtimes
        ((twistedTraceCoefficient M T.toSeamTwist y z).right d)).Hom
      ((A.hcomp x.1 y.1 z.1).restrictRight ((twistedTraceCoefficient M T.toSeamTwist x z).right
        (A.mulObj b d))) :=
  let tb := (T.map x.1 y.1).obj b
  let td := (T.map y.1 z.1).obj d
  let R := M.rightSlice (T.conf x.1)
  let Y := (M.actL (T.conf x.1) (T.conf y.1) y.1).obj (tb, y.2)
  let V := (M.actL (T.conf y.1) (T.conf z.1) z.1).obj (td, z.2)
  let W := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, V)
  let e := (M.actL_assoc tb td z.2).trans (congrArg
    (fun f => (M.actL (T.conf x.1) (T.conf z.1) z.1).obj (f, z.2)) (T.map_mulObj b d).symm)
  let H := A.hcomp x.1 y.1 z.1
  (H.restrictRightHom (R.castTargetModule x.2 e)).comp
    ((R.composeModule x.2 Y W).comp ((M.leftWhiskerRightHom tb y.2 V).boxtimesIdLeft
      (R.homModule x.2 Y)))

/-- Whiskering and right coefficient composition give the canonical twisted coefficient map. -/
theorem twistedTraceComposeRight_app (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a b : (A.Cat x.1 y.1).Obj) (c d : (A.Cat y.1 z.1).Obj) :
    (twistedTraceComposeRight M T x y z b d).app (a, c) =
      twistedTraceComposeCoefficients M T x y z a b c d := by
  let tb := (T.map x.1 y.1).obj b
  let td := (T.map y.1 z.1).obj d
  let R := M.rightSlice (T.conf x.1)
  let E := M.Cat (T.conf x.1) z.1
  let X := (M.actR (T.conf x.1) x.1 y.1).obj (x.2, a)
  let Y := (M.actL (T.conf x.1) (T.conf y.1) y.1).obj (tb, y.2)
  let U := (M.actR (T.conf y.1) y.1 z.1).obj (y.2, c)
  let V := (M.actL (T.conf y.1) (T.conf z.1) z.1).obj (td, z.2)
  let S := (M.actR (T.conf x.1) y.1 z.1).obj (X, c)
  let J := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, U)
  let W := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, V)
  let V₀ := (M.actR (T.conf x.1) y.1 z.1).obj (Y, c)
  let es := M.actR_assoc x.2 a c
  let et := (M.actL_assoc tb td z.2).trans (congrArg
    (fun f => (M.actL (T.conf x.1) (T.conf z.1) z.1).obj (f, z.2)) (T.map_mulObj b d).symm)
  let ej := M.actL_actR tb y.2 c
  let α := (M.leftSlice z.1).whisker tb U V
  let β := (M.rightSlice (T.conf x.1)).whisker X Y c
  let φ := (M.leftWhiskerRightHom tb y.2 V).app c
  let c₁ := (M.Cat (T.conf x.1) y.1).Hom X Y
  let c₂ := (M.Cat (T.conf y.1) z.1).Hom U V
  refine GComplex.Hom.ext (GComplex.tensor_hom_ext c₁ c₂
    fun hm qm hn qn m n hm_mem hn_mem => ?_)
  have hφ : φ.f n ∈ ((R.homModule Y W).obj c).deg hn qn := φ.deg_le _ _ hn_mem
  change ((R.castTargetModule x.2 et).app (A.mulObj a c)).f
      ((R.composeCoefficients x.2 Y W a c).f (m ⊗ₜ[k] φ.f n)) =
      (twistedTraceComposeCoefficients M T x y z a b c d).f (m ⊗ₜ[k] n)
  rw [R.composeCoefficients_tmul x.2 Y W a c hm_mem hφ, map_zsmul]
  let H := (E.castHom es et).f ∘ₗ (E.comp S J W).f ∘ₗ
    TensorProduct.map α.f ((E.castHom (rfl : S = S) ej).comp β).f
  refine Eq.trans ?_ ((congrArg H (GComplex.koszul_tmul c₁ c₂ hm_mem hn_mem)).trans
    (map_zsmul H _ _)).symm
  change (Int.negOnePow (hm * hn) : ℤ) • (E.castHom (rfl : _ = _) et).f
      ((E.castHom es (rfl : W = W)).f (E.compL S V₀ W (φ.f n) (β.f m))) =
    (Int.negOnePow (hm * hn) : ℤ) • (E.castHom es et).f
      (E.compL S J W (α.f n) ((E.castHom (rfl : S = S) ej).f (β.f m)))
  refine congrArg ((Int.negOnePow (hm * hn) : ℤ) • ·) ?_
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f
    (E.castHom_comp es rfl (rfl : W = W) et)) _).trans ?_
  refine congrArg (E.castHom es et).f
    ((E.castHom_comp_f (rfl : S = S) ej (rfl : W = W) (φ.f n) (β.f m)).trans ?_)
  refine congrArg (fun u => E.compL S J W u ((E.castHom (rfl : S = S) ej).f (β.f m))) ?_
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f
    (E.castHom_comp ej.symm ej (rfl : W = W) (rfl : W = W))) (α.f n)

end ExoticS4.Strict.DGBicat

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Transport a left coefficient map along an equality of its seam functors. -/
def DGFunctor.transportLeftHom {F G : DGFunctor C D} (h : F = G)
    {M : C.LeftModule} {N : D.LeftModule} (φ : M.Hom (F.restrictLeft N)) :
    M.Hom (G.restrictLeft N) :=
  h ▸ φ

theorem DGFunctor.transportLeftHom_app {F G : DGFunctor C D} (h : F = G)
    {M : C.LeftModule} {N : D.LeftModule} (φ : M.Hom (F.restrictLeft N)) (a : C.Obj)
    (x : (M.obj a).V) :
    ((DGFunctor.transportLeftHom h φ).app a).f x =
      cast (congrArg (fun b => (N.obj b).V) (congrArg (fun F => F.obj a) h)) ((φ.app a).f x) := by
  cases h
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- A strict twist takes a horizontal stacking functor to the horizontal stacking of its images. -/
theorem StrictSeamTwist.mapStacking (T : A.StrictSeamTwist) (p q r : A.Conf) :
    (T.map p r).compFunctor (A.hcomp p q r) =
      (A.hcomp (T.conf p) (T.conf q) (T.conf r)).compFunctor ((T.map p q).tensor (T.map q r)) := by
  let F := (T.map p r).compFunctor (A.hcomp p q r)
  let G := (A.hcomp (T.conf p) (T.conf q) (T.conf r)).compFunctor ((T.map p q).tensor (T.map q r))
  let E := A.Cat (T.conf p) (T.conf r)
  let h : ∀ a, F.obj a = G.obj a := fun a => T.map_mulObj a.1 a.2
  refine DGFunctor.eq_of_cast F G h fun a b u => ?_
  suffices hh : (E.castHom (h a) (h b)).f ∘ₗ (F.map a b).f = (G.map a b).f from
    LinearMap.congr_fun hh u
  exact TensorProduct.ext' fun f g => T.map_mul_hom a.1 b.1 a.2 b.2 f g

/-- Composition of the left module slices of the twisted trace coefficient (F l.562–576). -/
def twistedTraceComposeLeft (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist) (a : (A.Cat x.1 y.1).Obj) (c : (A.Cat y.1 z.1).Obj) :
    (((twistedTraceCoefficient M T.toSeamTwist x y).left a).boxtimes
        ((twistedTraceCoefficient M T.toSeamTwist y z).left c)).Hom
      ((A.hcomp x.1 y.1 z.1).restrictLeft ((twistedTraceCoefficient M T.toSeamTwist x z).left
        (A.mulObj a c))) :=
  let p := x.1
  let q := y.1
  let r := z.1
  let X := (M.actR (T.conf p) p q).obj (x.2, a)
  let U := (M.actR (T.conf q) q r).obj (y.2, c)
  let S := (M.actR (T.conf p) q r).obj (X, c)
  let L := M.leftSlice r
  let K₁ := T.map p q
  let K₂ := T.map q r
  let K := T.map p r
  let F := A.hcomp p q r
  let G := A.hcomp (T.conf p) (T.conf q) (T.conf r)
  let id₂ : (K₂.restrictLeft (L.homModule U z.2)).Hom (K₂.restrictLeft (L.homModule U z.2)) :=
    { app := fun d => GComplex.Hom.id ((L.homModule U z.2).obj (K₂.obj d))
      natural := fun _ _ _ _ => rfl }
  let hom := ((K₁.restrictLeftHom (M.rightWhiskerLeftHom c X y.2)).boxtimes K₁ K₂ id₂)
  let hom' := DGFunctor.compLeftHom (K₁.tensor K₂) G hom (L.composeModule S U z.2)
  let transported := DGFunctor.transportLeftHom (T.mapStacking p q r).symm hom'
  let translated : (((twistedTraceCoefficient M T.toSeamTwist x y).left a).boxtimes
      ((twistedTraceCoefficient M T.toSeamTwist y z).left c)).Hom
      (F.restrictLeft (K.restrictLeft (L.homModule S z.2))) :=
    { app := transported.app, natural := transported.natural }
  let castSource := L.castSourceModule z.2 (M.actR_assoc x.2 a c)
  (F.restrictLeftHom (K.restrictLeftHom castSource)).comp translated

/-- Whiskering and left coefficient composition give the canonical twisted coefficient map. -/
theorem twistedTraceComposeLeft_app (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a b : (A.Cat x.1 y.1).Obj) (c d : (A.Cat y.1 z.1).Obj) :
    (twistedTraceComposeLeft M T x y z a c).app (b, d) =
      twistedTraceComposeCoefficients M T x y z a b c d := by
  let p := x.1
  let q := y.1
  let r := z.1
  let tb := (T.map p q).obj b
  let td := (T.map q r).obj d
  let E := M.Cat (T.conf p) r
  let X := (M.actR (T.conf p) p q).obj (x.2, a)
  let Y := (M.actL (T.conf p) (T.conf q) q).obj (tb, y.2)
  let U := (M.actR (T.conf q) q r).obj (y.2, c)
  let V := (M.actL (T.conf q) (T.conf r) r).obj (td, z.2)
  let S := (M.actR (T.conf p) q r).obj (X, c)
  let J := (M.actL (T.conf p) (T.conf q) r).obj (tb, U)
  let W := (M.actL (T.conf p) (T.conf q) r).obj (tb, V)
  let L := M.leftSlice r
  let K₁ := T.map p q
  let K₂ := T.map q r
  let K := T.map p r
  let F := A.hcomp p q r
  let G := A.hcomp (T.conf p) (T.conf q) (T.conf r)
  let id₂ : (K₂.restrictLeft (L.homModule U z.2)).Hom (K₂.restrictLeft (L.homModule U z.2)) :=
    { app := fun d => GComplex.Hom.id ((L.homModule U z.2).obj (K₂.obj d))
      natural := fun _ _ _ _ => rfl }
  let hom := ((K₁.restrictLeftHom (M.rightWhiskerLeftHom c X y.2)).boxtimes K₁ K₂ id₂)
  let hom' := DGFunctor.compLeftHom (K₁.tensor K₂) G hom (L.composeModule S U z.2)
  let e := T.mapStacking p q r
  let translated := DGFunctor.transportLeftHom e.symm hom'
  let es := M.actR_assoc x.2 a c
  let et₁ := M.actL_assoc tb td z.2
  let et₂ := congrArg (fun f => (M.actL (T.conf p) (T.conf r) r).obj (f, z.2))
    (T.map_mulObj b d).symm
  let φ := (M.rightWhiskerLeftHom c X y.2).app tb
  let α := L.whisker tb U V
  let c₁ := (M.Cat (T.conf p) q).Hom X Y
  let c₂ := (M.Cat (T.conf q) r).Hom U V
  refine GComplex.Hom.ext (GComplex.tensor_hom_ext c₁ c₂
    fun hm qm hn qn m n hm_mem hn_mem => ?_)
  have hφ : φ.f m ∈ ((L.homModule S U).obj tb).deg hm qm := φ.deg_le _ _ hm_mem
  change (E.castHom es rfl).f ((translated.app (b, d)).f (m ⊗ₜ[k] n)) =
    (twistedTraceComposeCoefficients M T x y z a b c d).f (m ⊗ₜ[k] n)
  refine (congrArg (E.castHom es (rfl : _ = _)).f
    (DGFunctor.transportLeftHom_app e.symm hom' (b, d) (m ⊗ₜ[k] n))).trans ?_
  refine (congrArg (E.castHom es (rfl : _ = _)).f
    (L.castCoefficient_f S z.2 (T.map_mulObj b d).symm _).symm).trans ?_
  change (E.castHom es rfl).f ((E.castHom (rfl : S = S) et₂).f
    ((L.composeCoefficients S U z.2 tb td).f (φ.f m ⊗ₜ[k] n))) = _
  rw [L.composeCoefficients_tmul S U z.2 tb td hφ hn_mem, map_zsmul, map_zsmul]
  let H := (E.castHom es (et₁.trans et₂)).f ∘ₗ (E.comp S J W).f ∘ₗ TensorProduct.map α.f φ.f
  refine Eq.trans ?_ ((congrArg H (GComplex.koszul_tmul c₁ c₂ hm_mem hn_mem)).trans
    (map_zsmul H _ _)).symm
  refine congrArg ((Int.negOnePow (hm * hn) : ℤ) • ·) ?_
  let u := E.compL S J W (α.f n) (φ.f m)
  refine (congrArg (E.castHom es (rfl : _ = _)).f
    (LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (rfl : S = S) (rfl : S = S) et₁ et₂)) u)).trans ?_
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f
    (E.castHom_comp (rfl : S = S) es (et₁.trans et₂) rfl)) u

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Coefficient composition commutes with the two cyclic band actions (F l.562–576). -/
def twistedTraceComposeModule (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist) :
    Bimodule.Hom
      ((twistedTraceCoefficient M T.toSeamTwist x y).boxtimes
        (twistedTraceCoefficient M T.toSeamTwist y z))
      (((twistedTraceCoefficient M T.toSeamTwist x z).restrictSource
        (A.hcomp x.1 y.1 z.1)).restrictTarget (A.hcomp x.1 y.1 z.1)) where
  app a b := twistedTraceComposeCoefficients M T x y z a.1 b.1 a.2 b.2
  natural_right a a' b u f := by
    let g := twistedTraceComposeRight M T x y z b.1 b.2
    have h₁ := twistedTraceComposeRight_app M T x y z a.1 b.1 a.2 b.2
    have h₂ := twistedTraceComposeRight_app M T x y z a'.1 b.1 a'.2 b.2
    change (twistedTraceComposeCoefficients M T x y z a.1 b.1 a.2 b.2).f _ = _
    rw [← h₁, ← h₂]
    exact g.natural a a' f u
  natural_left a b b' g u := by
    let f := twistedTraceComposeLeft M T x y z a.1 a.2
    have h₁ := twistedTraceComposeLeft_app M T x y z a.1 b.1 a.2 b.2
    have h₂ := twistedTraceComposeLeft_app M T x y z a.1 b'.1 a.2 b'.2
    change (twistedTraceComposeCoefficients M T x y z a.1 b'.1 a.2 b'.2).f _ = _
    rw [← h₁, ← h₂]
    exact f.natural b b' g u

/-- Trace composition with the earlier arrow in the first tensor factor. -/
def twistedTraceStack (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist) :
    GComplex.Hom
      ((twistedTraceHom M T.toSeamTwist x y).tensor (twistedTraceHom M T.toSeamTwist y z))
      (twistedTraceHom M T.toSeamTwist x z) :=
  (Trace.pushHom (twistedTraceComposeModule M T x y z)).comp
    (Trace.shuffle (twistedTraceCoefficient M T.toSeamTwist x y)
      (twistedTraceCoefficient M T.toSeamTwist y z))

/-- Composition on the twisted trace Hom complexes, using the normalized cyclic shuffle and
horizontal stacking (F l.263–266, 562–576; X l.5857–5864). -/
def twistedTraceComp (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist) :
    GComplex.Hom
      ((twistedTraceHom M T.toSeamTwist y z).tensor (twistedTraceHom M T.toSeamTwist x y))
      (twistedTraceHom M T.toSeamTwist x z) :=
  (twistedTraceStack M T x y z).comp
    (GComplex.koszulHom (twistedTraceHom M T.toSeamTwist y z) (twistedTraceHom M T.toSeamTwist x y))

/-- Identity target restriction on the cyclic coefficients (F l.263–266). -/
def ordinaryToIdentityCoefficient (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    Bimodule.Hom (M.homBimodule x.2 y.2)
      (twistedTraceCoefficient M (SeamTwist.identity A) x y) where
  app a b := GComplex.Hom.id ((M.homBimodule x.2 y.2).obj a b)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Remove identity target restriction on the cyclic coefficients (F l.263–266). -/
def identityToOrdinaryCoefficient (M : A.BimoduleFamily) (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    Bimodule.Hom (twistedTraceCoefficient M (SeamTwist.identity A) x y)
      (M.homBimodule x.2 y.2) where
  app a b := GComplex.Hom.id ((M.homBimodule x.2 y.2).obj a b)
  natural_right _ _ _ _ _ := rfl
  natural_left _ _ _ _ _ := rfl

/-- Ordinary trace composition is the identity-twist specialization (F l.263–266, 562–576). -/
def traceComp (M : A.BimoduleFamily) (x y z : Σ p : A.Conf, (M.Cat p p).Obj) :
    GComplex.Hom ((traceHom M y z).tensor (traceHom M x y)) (traceHom M x z) :=
  (Trace.mapHom (identityToOrdinaryCoefficient M x z)).comp
    ((twistedTraceComp M (StrictSeamTwist.identity A) x y z).comp
      ((Trace.mapHom (ordinaryToIdentityCoefficient M y z)).tensorMap
        (Trace.mapHom (ordinaryToIdentityCoefficient M x y))))

/-- The identity-band coefficient in the twisted trace (F l.569–574; X l.5857–5864). -/
def twistedTraceUnitCoefficient (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    ((twistedTraceCoefficient M T.toSeamTwist x x).obj (A.idObj x.1) (A.idObj x.1)).V :=
  let p := x.1
  let q := T.conf p
  let E := M.Cat q p
  let e := (congrArg (fun b => (M.actL q q p).obj (b, x.2)) (T.map_idObj p)).trans (M.id_actL x.2)
  (E.castHom (M.actR_id x.2).symm e.symm).f (E.id x.2)

/-- The length-zero identity candidate for the twisted trace (F l.569–574). -/
def twistedTraceUnit (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) : (twistedTraceHom M T.toSeamTwist x x).V :=
  (twistedTraceInsert M T.toSeamTwist x x (A.idObj x.1)).f (twistedTraceUnitCoefficient M T x)

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- The twisted trace composition of length-zero arrows is the signed coefficient composition. -/
theorem twistedTraceComp_insert (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    {u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a a).V}
    {v : ((twistedTraceCoefficient M T.toSeamTwist y z).obj b b).V}
    {hu qu hv qv : ℤ}
    (hu_mem : u ∈ ((twistedTraceCoefficient M T.toSeamTwist x y).obj a a).deg hu qu)
    (hv_mem : v ∈ ((twistedTraceCoefficient M T.toSeamTwist y z).obj b b).deg hv qv) :
    (twistedTraceComp M T x y z).f
        ((twistedTraceInsert M T.toSeamTwist y z b).f v ⊗ₜ[k]
          (twistedTraceInsert M T.toSeamTwist x y a).f u) =
      (Int.negOnePow (hv * hu) : ℤ) •
        (twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
          ((twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v)) := by
  let P := twistedTraceCoefficient M T.toSeamTwist x y
  let Q := twistedTraceCoefficient M T.toSeamTwist y z
  let φ := twistedTraceComposeModule M T x y z
  let l := twistedTraceInsert M T.toSeamTwist x y a
  let r := twistedTraceInsert M T.toSeamTwist y z b
  change (Trace.pushHom φ).f ((Trace.shuffle P Q).f
    (GComplex.koszul (Trace.complex Q) (Trace.complex P) (r.f v ⊗ₜ[k] l.f u))) = _
  rw [GComplex.koszul_tmul _ _ (r.deg_le _ _ hv_mem) (l.deg_le _ _ hu_mem), map_zsmul, map_zsmul]
  change (Int.negOnePow (hv * hu) : ℤ) •
    (Trace.pushHom φ).f ((Trace.shuffle P Q).f
      (Trace.insertZero P a u ⊗ₜ[k] Trace.insertZero Q b v)) = _
  rw [Trace.shuffle_insertZero, Trace.pushHom_insertZero]
  rfl

/-- The identity candidate of the twisted trace has bidegree `(0, 0)`. -/
theorem twistedTraceUnit_deg (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    twistedTraceUnit M T x ∈ (twistedTraceHom M T.toSeamTwist x x).deg 0 0 := by
  let p := x.1
  let q := T.conf p
  let E := M.Cat q p
  let e := (congrArg (fun b => (M.actL q q p).obj (b, x.2)) (T.map_idObj p)).trans (M.id_actL x.2)
  exact (twistedTraceInsert M T.toSeamTwist x x (A.idObj p)).deg_le 0 0
    ((E.castHom (M.actR_id x.2).symm e.symm).deg_le 0 0 (E.id_deg x.2))

/-- The identity candidate of the twisted trace is a cycle. -/
theorem twistedTraceUnit_closed (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x : TwistedTraceObj M T.toSeamTwist) :
    (twistedTraceHom M T.toSeamTwist x x).d (twistedTraceUnit M T x) = 0 := by
  let p := x.1
  let q := T.conf p
  let E := M.Cat q p
  let e := (congrArg (fun b => (M.actL q q p).obj (b, x.2)) (T.map_idObj p)).trans (M.id_actL x.2)
  let F := (twistedTraceInsert M T.toSeamTwist x x (A.idObj p)).comp
    (E.castHom (M.actR_id x.2).symm e.symm)
  exact (F.comm_apply (E.id x.2)).symm.trans ((congrArg F.f (E.id_closed x.2)).trans (map_zero _))

end ExoticS4.Strict.DGBicat
