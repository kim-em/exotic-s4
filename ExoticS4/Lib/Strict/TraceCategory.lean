/-
Whiskering comparisons for associativity of trace stacking.
Route S K.9; F l.562–576.
-/
module

public import ExoticS4.Lib.Strict.TraceCategoryUnit
public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# Ordinary and twisted trace dg categories

Whiskering and the associative cyclic shuffle give the trace composition
its strict associativity law. The ordinary construction is transported from
the identity seam twist by the coefficient comparisons.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

private theorem DGFunctor.map_castHom_of_eq (F : DGFunctor C D)
    {a a' b b' : C.Obj} (ea : a = a') (eb : b = b') (v : (C.Hom a b).V) :
    (F.map a' b').f ((C.castHom ea eb).f v) =
      (D.castHom (congrArg F.obj ea) (congrArg F.obj eb)).f ((F.map a b).f v) := by
  subst a'
  subst b'
  rfl

end ExoticS4.DGCat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Left whiskering preserves the right coefficient composition (F l.562–576). -/
theorem BimoduleFamily.leftWhiskerRightHom_compose (M : A.BimoduleFamily)
    {l p q r s : A.Conf} (j : (A.Cat l p).Obj)
    (x : (M.Cat p q).Obj) (y : (M.Cat p r).Obj) (z : (M.Cat p s).Obj)
    (a : (A.Cat q r).Obj) (b : (A.Cat r s).Obj)
    {u : (((M.rightSlice p).homModule x y).obj a).V}
    {v : (((M.rightSlice p).homModule y z).obj b).V}
    {hu qu hv qv : ℤ}
    (hu_mem : u ∈ (((M.rightSlice p).homModule x y).obj a).deg hu qu)
    (hv_mem : v ∈ (((M.rightSlice p).homModule y z).obj b).deg hv qv) :
    ((M.leftWhiskerRightHom j x z).app (A.mulObj a b)).f
        (((M.rightSlice p).composeCoefficients x y z a b).f (u ⊗ₜ[k] v)) =
      ((M.rightSlice l).composeCoefficients ((M.actL l p q).obj (j, x))
        ((M.actL l p r).obj (j, y)) ((M.actL l p s).obj (j, z)) a b).f
          (((M.leftWhiskerRightHom j x y).app a).f u ⊗ₜ[k]
            ((M.leftWhiskerRightHom j y z).app b).f v) := by
  let P := M.rightSlice p
  let L := M.rightSlice l
  let F := (M.actL l p s).compFunctor (inlFunctor (A.Cat l p) (M.Cat p s) j)
  let F₀ := (M.actL l p r).compFunctor (inlFunctor (A.Cat l p) (M.Cat p r) j)
  let B := (M.actR p r s).compFunctor (inrFunctor (M.Cat p r) (A.Cat r s) b)
  let B' := (M.actR l r s).compFunctor (inrFunctor (M.Cat l r) (A.Cat r s) b)
  let E := M.Cat l s
  let x' := (M.actL l p q).obj (j, x)
  let y' := F₀.obj y
  let z' := F.obj z
  let U := (M.actR p q r).obj (x, a)
  let U' := (M.actR l q r).obj (x', a)
  let V := (M.actR p q s).obj (x, A.mulObj a b)
  let V' := (M.actR l q s).obj (x', A.mulObj a b)
  let e₁ : U' = F₀.obj U := M.actL_actR j x a
  let e₂ : V' = F.obj V := M.actL_actR j x (A.mulObj a b)
  let e₃ : B.obj U = V := M.actR_assoc x a b
  let e₄ : B'.obj U' = V' := M.actR_assoc x' a b
  let e₅ : B'.obj (F₀.obj U) = F.obj (B.obj U) := M.actL_actR j U b
  let e₆ : B'.obj y' = F.obj (B.obj y) := M.actL_actR j y b
  let φ := (M.leftWhiskerRightHom j x z).app (A.mulObj a b)
  let g := (F₀.map U y).f u
  let u' := ((M.leftWhiskerRightHom j x y).app a).f u
  let v' := ((M.leftWhiskerRightHom j y z).app b).f v
  have hu' : u' ∈ ((L.homModule x' y').obj a).deg hu qu :=
    ((M.leftWhiskerRightHom j x y).app a).deg_le _ _ hu_mem
  have hv' : v' ∈ ((L.homModule y' z').obj b).deg hv qv :=
    ((M.leftWhiskerRightHom j y z).app b).deg_le _ _ hv_mem
  change φ.f ((P.composeCoefficients x y z a b).f (u ⊗ₜ[k] v)) =
    (L.composeCoefficients x' y' z' a b).f (u' ⊗ₜ[k] v')
  rw [P.composeCoefficients_tmul x y z a b hu_mem hv_mem,
    L.composeCoefficients_tmul x' y' z' a b hu' hv', map_zsmul]
  refine congrArg ((Int.negOnePow (hu * hv) : ℤ) • ·) ?_
  let v₀ := (F.map (B.obj y) z).f v
  let u₀ := (B.map U y).f u
  let w := E.compL (F.obj (B.obj U)) (F.obj (B.obj y)) z' v₀ ((F.map (B.obj U) (B.obj y)).f u₀)
  let eL := (congrArg F.obj e₃).trans e₂.symm
  let eR := (((congrArg B'.obj e₁).trans e₅).symm).trans e₄
  have hL : φ.f (((M.Cat p s).castHom e₃ (rfl : z = z)).f
      ((M.Cat p s).compL (B.obj U) (B.obj y) z v u₀)) =
        (E.castHom eL (rfl : z' = z')).f w := by
    change (E.castHom e₂.symm (rfl : z' = z')).f
      ((F.map V z).f (((M.Cat p s).castHom e₃ (rfl : z = z)).f
        ((M.Cat p s).compL (B.obj U) (B.obj y) z v u₀))) = _
    refine (congrArg (E.castHom e₂.symm (rfl : z' = z')).f
      (F.map_castHom_of_eq e₃ (rfl : z = z) _)).trans ?_
    refine (LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (congrArg F.obj e₃) e₂.symm (rfl : z' = z') (rfl : z' = z'))) _).trans ?_
    exact congrArg (E.castHom eL (rfl : z' = z')).f (F.map_comp _ _ _ u₀ v)
  have hW : (E.castHom e₅ e₆).f ((B'.map (F₀.obj U) y').f g) =
      (F.map (B.obj U) (B.obj y)).f u₀ :=
    M.actL_actR_hom j j U y b b ((A.Cat l p).id j) u ((A.Cat r s).id b)
  have hU : (E.castHom ((congrArg B'.obj e₁).trans e₅) e₆).f ((B'.map U' y').f u') =
      (F.map (B.obj U) (B.obj y)).f u₀ := by
    change (E.castHom ((congrArg B'.obj e₁).trans e₅) e₆).f
      ((B'.map U' y').f (((M.Cat l r).castHom e₁.symm (rfl : y' = y')).f g)) = _
    refine (congrArg (E.castHom ((congrArg B'.obj e₁).trans e₅) e₆).f
      (B'.map_castHom_of_eq e₁.symm (rfl : y' = y') g)).trans ?_
    exact (LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp (congrArg B'.obj e₁.symm) ((congrArg B'.obj e₁).trans e₅) rfl e₆)) _).trans hW
  have hV : (E.castHom e₆ (rfl : z' = z')).f v' = v₀ :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp e₆.symm e₆ (rfl : z' = z') (rfl : z' = z'))) v₀
  have hR : (E.castHom e₄ (rfl : z' = z')).f
      (E.compL (B'.obj U') (B'.obj y') z' v' ((B'.map U' y').f u')) =
        (E.castHom eR (rfl : z' = z')).f w := by
    let e := (congrArg B'.obj e₁).trans e₅
    let C₀ := E.compL (B'.obj U') (B'.obj y') z' v' ((B'.map U' y').f u')
    have hw : (E.castHom e (rfl : z' = z')).f C₀ = w :=
      (E.castHom_comp_f e e₆ (rfl : z' = z') v' ((B'.map U' y').f u')).trans
        (congrArg₂ (fun v u => (E.comp (F.obj (B.obj U)) (F.obj (B.obj y)) z').f (v ⊗ₜ[k] u)) hV hU)
    refine Eq.symm ((congrArg (E.castHom eR (rfl : z' = z')).f hw).symm.trans ?_)
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp e eR (rfl : z' = z') (rfl : z' = z'))) C₀
  exact hL.trans hR.symm

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Whiskering by stacked left bands agrees with the iterated whiskering on right coefficients. -/
theorem BimoduleFamily.leftWhiskerRightHom_stack (M : A.BimoduleFamily)
    {l p t q r : A.Conf} (j : (A.Cat l p).Obj) (i : (A.Cat p t).Obj)
    (x : (M.Cat t q).Obj) (y : (M.Cat t r).Obj) (a : (A.Cat q r).Obj)
    (u : (((M.rightSlice t).homModule x y).obj a).V) :
    ((M.leftWhiskerRightHom (A.mulObj j i) x y).app a).f u =
      ((M.Cat l r).castHom
        (congrArg (fun z => (M.actR l q r).obj (z, a)) (M.actL_assoc j i x))
        (M.actL_assoc j i y)).f
          (((M.leftWhiskerRightHom j ((M.actL p t q).obj (i, x))
            ((M.actL p t r).obj (i, y))).app a).f (((M.leftWhiskerRightHom i x y).app a).f u)) := by
  let E := M.Cat l r
  let F := (M.actL l p r).compFunctor (inlFunctor (A.Cat l p) (M.Cat p r) j)
  let G := (M.actL p t r).compFunctor (inlFunctor (A.Cat p t) (M.Cat t r) i)
  let H := (M.actL l t r).compFunctor (inlFunctor (A.Cat l t) (M.Cat t r) (A.mulObj j i))
  let U := (M.actR t q r).obj (x, a)
  let X := (M.actL p t q).obj (i, x)
  let Y := (M.actL l p q).obj (j, X)
  let Z := (M.actL l t q).obj (A.mulObj j i, x)
  let UX := (M.actR p q r).obj (X, a)
  let UY := (M.actR l q r).obj (Y, a)
  let UZ := (M.actR l q r).obj (Z, a)
  let e₀ : F.obj (G.obj U) = H.obj U := M.actL_assoc j i U
  let e₁ : F.obj (G.obj y) = H.obj y := M.actL_assoc j i y
  let e₂ : UX = G.obj U := M.actL_actR i x a
  let e₃ : UY = F.obj UX := M.actL_actR j X a
  let e₄ : UZ = H.obj U := M.actL_actR (A.mulObj j i) x a
  let eY : UY = UZ := congrArg (fun z => (M.actR l q r).obj (z, a)) (M.actL_assoc j i x)
  let g := (G.map U y).f u
  let v := (F.map (G.obj U) (G.obj y)).f g
  have hTw := M.actL_assoc_hom j j i i U y ((A.Cat l p).id j) ((A.Cat p t).id i) u
  have hI : (A.hcomp l p t).onTensor ((A.Cat l p).id j) ((A.Cat p t).id i) =
      (A.Cat l t).id (A.mulObj j i) := (A.hcomp l p t).map_id (j, i)
  have hH : (E.castHom e₀ e₁).f v = (H.map U y).f u :=
    hTw.trans (congrArg (fun b => (M.actL l t r).onTensor b u) hI)
  let eL := e₀.trans e₄.symm
  let eR := ((congrArg F.obj e₂.symm).trans e₃.symm).trans eY
  have hl : ((M.leftWhiskerRightHom (A.mulObj j i) x y).app a).f u =
      (E.castHom eL e₁).f v := by
    change (E.castHom e₄.symm (rfl : H.obj y = H.obj y)).f ((H.map U y).f u) = _
    refine (congrArg (E.castHom e₄.symm (rfl : H.obj y = H.obj y)).f hH.symm).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp e₀ e₄.symm e₁ (rfl : H.obj y = H.obj y))) v
  have hr : (E.castHom eY e₁).f
      (((M.leftWhiskerRightHom j X (G.obj y)).app a).f
        (((M.leftWhiskerRightHom i x y).app a).f u)) = (E.castHom eR e₁).f v := by
    change (E.castHom eY e₁).f ((E.castHom e₃.symm (rfl : F.obj (G.obj y) = F.obj (G.obj y))).f
      ((F.map UX (G.obj y)).f (((M.Cat p r).castHom e₂.symm (rfl : G.obj y = G.obj y)).f g))) = _
    refine (congrArg (fun w => (E.castHom eY e₁).f
      ((E.castHom e₃.symm (rfl : F.obj (G.obj y) = F.obj (G.obj y))).f w))
      (F.map_castHom_of_eq e₂.symm (rfl : G.obj y = G.obj y) g)).trans ?_
    refine (congrArg (E.castHom eY e₁).f
      (LinearMap.congr_fun (congrArg GComplex.Hom.f
        (E.castHom_comp (congrArg F.obj e₂.symm) e₃.symm rfl rfl)) v)).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp ((congrArg F.obj e₂.symm).trans e₃.symm) eY rfl e₁)) v
  exact hl.trans hr.symm

/-- Composition respects simultaneous transport of the three piece objects. -/
theorem RightFamily.composeCoefficients_castObjects (R : A.RightFamily) {p q r : A.Conf}
    {x x' : (R.Cat p).Obj} {y y' : (R.Cat q).Obj} {z z' : (R.Cat r).Obj}
    (ex : x = x') (ey : y = y') (ez : z = z')
    (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    (u : ((R.homModule x y).obj a).V) (v : ((R.homModule y z).obj b).V) :
    ((R.Cat r).castHom (congrArg (fun x => (R.act p r).obj (x, A.mulObj a b)) ex) ez).f
        ((R.composeCoefficients x y z a b).f (u ⊗ₜ[k] v)) =
      (R.composeCoefficients x' y' z' a b).f
        (((R.Cat q).castHom (congrArg (fun x => (R.act p q).obj (x, a)) ex) ey).f u ⊗ₜ[k]
          ((R.Cat r).castHom (congrArg (fun y => (R.act q r).obj (y, b)) ey) ez).f v) := by
  subst x'
  subst y'
  subst z'
  rfl

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Left whiskering commutes with transport of the right coefficient target. -/
theorem BimoduleFamily.leftWhiskerRightHom_castTarget (M : A.BimoduleFamily)
    {l p q r : A.Conf} (j : (A.Cat l p).Obj) (x : (M.Cat p q).Obj)
    {y z : (M.Cat p r).Obj} (e : y = z) (a : (A.Cat q r).Obj)
    (u : (((M.rightSlice p).homModule x y).obj a).V) :
    ((M.leftWhiskerRightHom j x z).app a).f (((M.Cat p r).castHom rfl e).f u) =
      ((M.Cat l r).castHom rfl (congrArg (fun y => (M.actL l p r).obj (j, y)) e)).f
        (((M.leftWhiskerRightHom j x y).app a).f u) := by
  subst z
  rfl

/-- Transports in the fixed left band transport both endpoints of the whiskered arrow. -/
theorem BimoduleFamily.leftWhiskerRightHom_castBand (M : A.BimoduleFamily)
    {l p q r : A.Conf} {i j : (A.Cat l p).Obj} (e : i = j)
    (x : (M.Cat p q).Obj) (y : (M.Cat p r).Obj) (a : (A.Cat q r).Obj)
    (u : (((M.rightSlice p).homModule x y).obj a).V) :
    ((M.leftWhiskerRightHom j x y).app a).f u =
      ((M.Cat l r).castHom
        (congrArg (fun j => (M.actR l q r).obj ((M.actL l p q).obj (j, x), a)) e)
        (congrArg (fun j => (M.actL l p r).obj (j, y)) e)).f
        (((M.leftWhiskerRightHom i x y).app a).f u) := by
  subst j
  rfl

/-- Right-slice formula for the twisted coefficient composition. -/
theorem twistedTraceComposeCoefficients_asRight (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    (a b : (A.Cat x.1 y.1).Obj) (c d : (A.Cat y.1 z.1).Obj)
    (u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).V)
    (v : ((twistedTraceCoefficient M T.toSeamTwist y z).obj c d).V) :
    let tb := (T.map x.1 y.1).obj b
    let td := (T.map y.1 z.1).obj d
    let R := M.rightSlice (T.conf x.1)
    let Y := (M.actL (T.conf x.1) (T.conf y.1) y.1).obj (tb, y.2)
    let V := (M.actL (T.conf y.1) (T.conf z.1) z.1).obj (td, z.2)
    let W := (M.actL (T.conf x.1) (T.conf y.1) z.1).obj (tb, V)
    let e := (M.actL_assoc tb td z.2).trans (congrArg
      (fun f => (M.actL (T.conf x.1) (T.conf z.1) z.1).obj (f, z.2)) (T.map_mulObj b d).symm)
    (twistedTraceComposeCoefficients M T x y z a b c d).f (u ⊗ₜ[k] v) =
      ((M.Cat (T.conf x.1) z.1).castHom rfl e).f ((R.composeCoefficients x.2 Y W a c).f
        (u ⊗ₜ[k] ((M.leftWhiskerRightHom tb y.2 V).app c).f v)) :=
  LinearMap.congr_fun (congrArg GComplex.Hom.f
    (twistedTraceComposeRight_app M T x y z a b c d).symm) (u ⊗ₜ[k] v)

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct

variable {k : Type} [CommRing k] {A : DGBicat k}

private abbrev leftImage (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    {p q r : A.Conf} (a : (A.Cat p q).Obj) (x : (M.Cat (T.conf q) r).Obj) :=
  (M.actL (T.conf p) (T.conf q) r).obj ((T.map p q).obj a, x)

private theorem leftImage_mul (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    {p q r s : A.Conf} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    (x : (M.Cat (T.conf r) s).Obj) :
    leftImage M T a (leftImage M T b x) = leftImage M T (A.mulObj a b) x :=
  (M.actL_assoc ((T.map p q).obj a) ((T.map q r).obj b) x).trans
    (congrArg (fun w => (M.actL (T.conf p) (T.conf r) s).obj (w, x)) (T.map_mulObj a b).symm)

private theorem leftImage_whisker_mul (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    {p q r s t : A.Conf} (a : (A.Cat p q).Obj) (b : (A.Cat q r).Obj)
    (x : (M.Cat (T.conf r) s).Obj) (y : (M.Cat (T.conf r) t).Obj) (c : (A.Cat s t).Obj)
    (u : (((M.rightSlice (T.conf r)).homModule x y).obj c).V) :
    ((M.leftWhiskerRightHom ((T.map p r).obj (A.mulObj a b)) x y).app c).f u =
      ((M.Cat (T.conf p) t).castHom
        (congrArg (fun w => (M.actR (T.conf p) s t).obj (w, c)) (leftImage_mul M T a b x))
        (leftImage_mul M T a b y)).f
          (((M.leftWhiskerRightHom ((T.map p q).obj a) (leftImage M T b x)
            (leftImage M T b y)).app c).f
              (((M.leftWhiskerRightHom ((T.map q r).obj b) x y).app c).f u)) := by
  let E := M.Cat (T.conf p) t
  let A₁ := (T.map p q).obj a
  let B₁ := (T.map q r).obj b
  let e := (T.map_mulObj a b).symm
  let e₁ := congrArg (fun w => (M.actR (T.conf p) s t).obj (w, c)) (M.actL_assoc A₁ B₁ x)
  let e₂ := congrArg
    (fun b => (M.actR (T.conf p) s t).obj ((M.actL (T.conf p) (T.conf r) s).obj (b, x), c)) e
  let e₃ := M.actL_assoc A₁ B₁ y
  let e₄ := congrArg (fun b => (M.actL (T.conf p) (T.conf r) t).obj (b, y)) e
  refine (M.leftWhiskerRightHom_castBand e x y c u).trans ?_
  refine (congrArg (E.castHom e₂ e₄).f (M.leftWhiskerRightHom_stack A₁ B₁ x y c u)).trans ?_
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp e₁ e₂ e₃ e₄)) _

/-- The twisted coefficient compositions are associative after horizontal band reassociation. -/
theorem twistedTraceComposeCoefficients_assoc (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z w : TwistedTraceObj M T.toSeamTwist)
    (a b : (A.Cat x.1 y.1).Obj) (c d : (A.Cat y.1 z.1).Obj) (e f : (A.Cat z.1 w.1).Obj)
    {u : ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).V}
    {v : ((twistedTraceCoefficient M T.toSeamTwist y z).obj c d).V}
    {s : ((twistedTraceCoefficient M T.toSeamTwist z w).obj e f).V}
    {hu qu hv qv hs qs : ℤ}
    (hu_mem : u ∈ ((twistedTraceCoefficient M T.toSeamTwist x y).obj a b).deg hu qu)
    (hv_mem : v ∈ ((twistedTraceCoefficient M T.toSeamTwist y z).obj c d).deg hv qv)
    (hs_mem : s ∈ ((twistedTraceCoefficient M T.toSeamTwist z w).obj e f).deg hs qs) :
    (castTwistedTraceCoefficient M T x w (A.mul_assoc a c e) (A.mul_assoc b d f)).f
      ((twistedTraceComposeCoefficients M T x z w (A.mulObj a c) (A.mulObj b d) e f).f
        ((twistedTraceComposeCoefficients M T x y z a b c d).f (u ⊗ₜ[k] v) ⊗ₜ[k] s)) =
    (twistedTraceComposeCoefficients M T x y w a b (A.mulObj c e) (A.mulObj d f)).f
      (u ⊗ₜ[k] (twistedTraceComposeCoefficients M T y z w c d e f).f (v ⊗ₜ[k] s)) := by
  let p := x.1
  let q := y.1
  let r := z.1
  let t := w.1
  let tp := T.conf p
  let tq := T.conf q
  let tr := T.conf r
  let R := M.rightSlice tp
  let E := M.Cat tp t
  let b₁ := (T.map p q).obj b
  let d₁ := (T.map q r).obj d
  let F := leftImage M T f w.2
  let Y := leftImage M T b y.2
  let Z := leftImage M T d z.2
  let Z' := leftImage M T b Z
  let W := leftImage M T d F
  let W' := leftImage M T b W
  let Zflat := leftImage M T (A.mulObj b d) z.2
  let Wflat := leftImage M T (A.mulObj b d) F
  let Wmid := leftImage M T (A.mulObj d f) w.2
  let Wlast := leftImage M T b Wmid
  let wEnd := leftImage M T (A.mulObj b (A.mulObj d f)) w.2
  let wOther := leftImage M T (A.mulObj (A.mulObj b d) f) w.2
  let eZ : Z' = Zflat := leftImage_mul M T b d z.2
  let eW : W' = Wflat := leftImage_mul M T b d F
  let eMid : W = Wmid := leftImage_mul M T d f w.2
  let eLast : W' = Wlast := congrArg (leftImage M T b) eMid
  let eOut : Wlast = wEnd := leftImage_mul M T b (A.mulObj d f) w.2
  let eOther : Wflat = wOther := leftImage_mul M T (A.mulObj b d) f w.2
  let eAssoc := congrArg (fun b => leftImage M T b w.2) (A.mul_assoc b d f)
  let eTotal := eLast.trans eOut
  let eSrc := congrArg (fun a => (M.actR tp p t).obj (x.2, a)) (A.mul_assoc a c e)
  let ν := ((M.leftWhiskerRightHom b₁ y.2 Z).app c).f v
  let σ := ((M.leftWhiskerRightHom d₁ z.2 F).app e).f s
  let τ := ((M.leftWhiskerRightHom b₁ Z W).app e).f σ
  let m := (R.composeCoefficients x.2 Y Z' a c).f (u ⊗ₜ[k] ν)
  let n := (R.composeCoefficients Y Z' W' c e).f (ν ⊗ₜ[k] τ)
  let vFlat := ((M.leftWhiskerRightHom ((T.map p r).obj (A.mulObj b d)) z.2 F).app e).f s
  have hv' : ν ∈ ((R.homModule Y Z').obj c).deg hv qv :=
    ((M.leftWhiskerRightHom b₁ y.2 Z).app c).deg_le _ _ hv_mem
  have hs' : σ ∈ (((M.rightSlice tq).homModule Z W).obj e).deg hs qs :=
    ((M.leftWhiskerRightHom d₁ z.2 F).app e).deg_le _ _ hs_mem
  have ht' : τ ∈ ((R.homModule Z' W').obj e).deg hs qs :=
    ((M.leftWhiskerRightHom b₁ Z W).app e).deg_le _ _ hs'
  have hM : (twistedTraceComposeCoefficients M T x y z a b c d).f (u ⊗ₜ[k] v) =
      ((M.Cat tp r).castHom rfl eZ).f m :=
    twistedTraceComposeCoefficients_asRight M T x y z a b c d u v
  have hvFlat : vFlat =
      (E.castHom (congrArg (fun z => (M.actR tp r t).obj (z, e)) eZ) eW).f τ :=
    leftImage_whisker_mul M T b d z.2 F e s
  have hl :
      (castTwistedTraceCoefficient M T x w (A.mul_assoc a c e) (A.mul_assoc b d f)).f
        ((twistedTraceComposeCoefficients M T x z w (A.mulObj a c) (A.mulObj b d) e f).f
          ((twistedTraceComposeCoefficients M T x y z a b c d).f (u ⊗ₜ[k] v) ⊗ₜ[k] s)) =
      (E.castHom eSrc eTotal).f
        ((R.composeCoefficients x.2 Z' W' (A.mulObj a c) e).f (m ⊗ₜ[k] τ)) := by
    refine (congrArg (fun m' => (castTwistedTraceCoefficient M T x w (A.mul_assoc a c e)
      (A.mul_assoc b d f)).f
        ((twistedTraceComposeCoefficients M T x z w (A.mulObj a c) (A.mulObj b d) e f).f
          (m' ⊗ₜ[k] s))) hM).trans ?_
    have hOuter := twistedTraceComposeCoefficients_asRight M T x z w
      (A.mulObj a c) (A.mulObj b d) e f (((M.Cat tp r).castHom rfl eZ).f m) s
    refine (congrArg (E.castHom eSrc eAssoc).f hOuter).trans ?_
    change (E.castHom eSrc eAssoc).f ((E.castHom rfl eOther).f
      ((R.composeCoefficients x.2 Zflat Wflat (A.mulObj a c) e).f
        (((M.Cat tp r).castHom rfl eZ).f m ⊗ₜ[k] vFlat))) = _
    refine (congrArg (fun t' => (E.castHom eSrc eAssoc).f ((E.castHom rfl eOther).f
      ((R.composeCoefficients x.2 Zflat Wflat (A.mulObj a c) e).f
        (((M.Cat tp r).castHom rfl eZ).f m ⊗ₜ[k] t')))) hvFlat).trans ?_
    have hTransport := R.composeCoefficients_castObjects (rfl : x.2 = x.2)
      eZ eW (A.mulObj a c) e m τ
    refine (congrArg (fun j => (E.castHom eSrc eAssoc).f
      ((E.castHom rfl eOther).f j)) hTransport.symm).trans ?_
    let j := (R.composeCoefficients x.2 Z' W' (A.mulObj a c) e).f (m ⊗ₜ[k] τ)
    refine (congrArg (E.castHom eSrc eAssoc).f
      (LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp rfl rfl eW eOther)) j)).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (E.castHom_comp rfl eSrc (eW.trans eOther) eAssoc)) j
  have hN : (twistedTraceComposeCoefficients M T y z w c d e f).f (v ⊗ₜ[k] s) =
      ((M.Cat tq t).castHom rfl eMid).f
        (((M.rightSlice tq).composeCoefficients y.2 Z W c e).f (v ⊗ₜ[k] σ)) :=
    twistedTraceComposeCoefficients_asRight M T y z w c d e f v s
  have hr :
      (twistedTraceComposeCoefficients M T x y w a b (A.mulObj c e) (A.mulObj d f)).f
        (u ⊗ₜ[k] (twistedTraceComposeCoefficients M T y z w c d e f).f (v ⊗ₜ[k] s)) =
      (E.castHom rfl eTotal).f
        ((R.composeCoefficients x.2 Y W' a (A.mulObj c e)).f (u ⊗ₜ[k] n)) := by
    refine (congrArg (fun n' => (twistedTraceComposeCoefficients M T x y w a b (A.mulObj c e)
      (A.mulObj d f)).f (u ⊗ₜ[k] n')) hN).trans ?_
    refine (twistedTraceComposeCoefficients_asRight M T x y w a b
      (A.mulObj c e) (A.mulObj d f) u _).trans ?_
    let n₀ := ((M.rightSlice tq).composeCoefficients y.2 Z W c e).f (v ⊗ₜ[k] σ)
    change (E.castHom rfl eOut).f ((R.composeCoefficients x.2 Y Wlast a (A.mulObj c e)).f
      (u ⊗ₜ[k] ((M.leftWhiskerRightHom b₁ y.2 Wmid).app (A.mulObj c e)).f
        (((M.Cat tq t).castHom rfl eMid).f n₀))) = _
    refine (congrArg (fun j => (E.castHom rfl eOut).f
      ((R.composeCoefficients x.2 Y Wlast a (A.mulObj c e)).f (u ⊗ₜ[k] j)))
        (M.leftWhiskerRightHom_castTarget b₁ y.2 eMid (A.mulObj c e) n₀)).trans ?_
    refine (congrArg (fun j => (E.castHom rfl eOut).f
      ((R.composeCoefficients x.2 Y Wlast a (A.mulObj c e)).f
        (u ⊗ₜ[k] (E.castHom rfl eLast).f j)))
          (M.leftWhiskerRightHom_compose b₁ y.2 Z W c e hv_mem hs')).trans ?_
    have hTransport := R.composeCoefficients_castObjects (rfl : x.2 = x.2)
      (rfl : Y = Y) eLast a (A.mulObj c e) u n
    refine (congrArg (E.castHom rfl eOut).f hTransport.symm).trans ?_
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f (E.castHom_comp rfl rfl eLast eOut)) _
  refine hl.trans (Eq.trans ?_ hr.symm)
  let J := (R.composeCoefficients x.2 Z' W' (A.mulObj a c) e).f (m ⊗ₜ[k] τ)
  refine (LinearMap.congr_fun (congrArg GComplex.Hom.f
    (E.castHom_comp eSrc rfl rfl eTotal)) J).symm.trans ?_
  exact congrArg (E.castHom rfl eTotal).f
    (R.composeCoefficients_assoc x.2 Y Z' W' a c e hu_mem hv' ht')

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.Trace

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Equal seam functors and equal transported coefficients give equal trace pushforwards. -/
theorem pushHom_eq_of_components (F G : DGFunctor C D) (h : F = G)
    (P : Bimodule C C) (Q : Bimodule D D)
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom P ((Q.restrictSource G).restrictTarget G))
    (hφ : ∀ a b m, cast (congrArg (fun H => (Q.obj (H.obj a) (H.obj b)).V) h)
      ((φ.app a b).f m) = (ψ.app a b).f m)
    (u : (complex P).V) : (pushHom φ).f u = (pushHom ψ).f u := by
  subst F
  have heq : φ = ψ := Bimodule.Hom.ext hφ
  subst φ
  rfl

end ExoticS4.Strict.Trace

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct BarShuffle

variable {k : Type} [CommRing k] {A : DGBicat k}

private theorem twistedTraceStack_assoc (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z w : TwistedTraceObj M T.toSeamTwist)
    (u : (twistedTraceHom M T.toSeamTwist x y).V) (v : (twistedTraceHom M T.toSeamTwist y z).V)
    (t : (twistedTraceHom M T.toSeamTwist z w).V) :
    (twistedTraceStack M T x z w).f ((twistedTraceStack M T x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
      (twistedTraceStack M T x y w).f (u ⊗ₜ[k] (twistedTraceStack M T y z w).f (v ⊗ₜ[k] t)) := by
  let C := A.Cat x.1 y.1
  let D := A.Cat y.1 z.1
  let E := A.Cat z.1 w.1
  let P := twistedTraceCoefficient M T.toSeamTwist x y
  let Q := twistedTraceCoefficient M T.toSeamTwist y z
  let R := twistedTraceCoefficient M T.toSeamTwist z w
  let W := twistedTraceCoefficient M T.toSeamTwist x w
  let F := A.hcomp x.1 y.1 z.1
  let G := A.hcomp y.1 z.1 w.1
  let H₁ := A.hcomp x.1 z.1 w.1
  let H₂ := A.hcomp x.1 y.1 w.1
  let φ₁ := twistedTraceComposeModule M T x y z
  let φ₂ := twistedTraceComposeModule M T y z w
  let φ₃ := twistedTraceComposeModule M T x z w
  let φ₄ := twistedTraceComposeModule M T x y w
  let iC := DGFunctor.id C
  let iE := DGFunctor.id E
  let α := φ₁.boxtimesAlong F iE (Trace.idPushCoefficient R)
  let β := (Trace.idPushCoefficient P).boxtimesAlong iC G φ₂
  let S₁ := H₁.compFunctor (F.tensor iE)
  let S₂ := H₂.compFunctor (iC.tensor G)
  let A₃ := tensorAssocFunctor C D E
  let φL := Trace.compPushCoefficient α φ₃
  let φR := Trace.compPushCoefficient β φ₄
  let φA := P.boxtimesAssocHom Q R
  let left := (Trace.shuffle (P.boxtimes Q) R).f ((Trace.shuffle P Q).f (u ⊗ₜ[k] v) ⊗ₜ[k] t)
  let right := (Trace.shuffle P (Q.boxtimes R)).f (u ⊗ₜ[k] (Trace.shuffle Q R).f (v ⊗ₜ[k] t))
  have hl :
      (twistedTraceStack M T x z w).f ((twistedTraceStack M T x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
        (Trace.pushHom φL).f left := by
    have h := Trace.shuffle_natural F iE φ₁ (Trace.idPushCoefficient R)
      ((Trace.shuffle P Q).f (u ⊗ₜ[k] v)) t
    rw [Trace.pushHom_id, show (GComplex.Hom.id (Trace.complex R)).f t = t from rfl] at h
    exact (congrArg (Trace.pushHom φ₃).f h.symm).trans
      (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.pushHom_comp α φ₃).symm) left)
  have hr :
      (twistedTraceStack M T x y w).f (u ⊗ₜ[k] (twistedTraceStack M T y z w).f (v ⊗ₜ[k] t)) =
        (Trace.pushHom φR).f right := by
    have h := Trace.shuffle_natural iC G (Trace.idPushCoefficient P) φ₂ u
      ((Trace.shuffle Q R).f (v ⊗ₜ[k] t))
    rw [Trace.pushHom_id, show (GComplex.Hom.id (Trace.complex P)).f u = u from rfl] at h
    exact (congrArg (Trace.pushHom φ₄).f h.symm).trans
      (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.pushHom_comp β φ₄).symm) right)
  have hA : (Trace.pushHom φA).f left = right := Trace.shuffle_assoc P Q R u v t
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine Eq.trans ?_ (congrArg (Trace.pushHom φR).f hA)
  refine Eq.trans ?_
    (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.pushHom_comp φA φR)) left)
  refine Trace.pushHom_eq_of_components S₁ (S₂.compFunctor A₃)
    (A.hcompFunctor_assoc x.1 y.1 z.1 w.1) ((P.boxtimes Q).boxtimes R) W φL
    (Trace.compPushCoefficient φA φR) ?_ left
  rintro ⟨⟨a, c⟩, e⟩ ⟨⟨b, d⟩, f⟩ n
  let h := castTwistedTraceCoefficient M T x w (A.mul_assoc a c e) (A.mul_assoc b d f)
  refine (castTwistedTraceCoefficient_f M T x w
    (A.mul_assoc a c e) (A.mul_assoc b d f) _).symm.trans ?_
  refine LinearMap.congr_fun (f := h.f ∘ₗ (φL.app ((a, c), e) ((b, d), f)).f)
    (g := ((Trace.compPushCoefficient φA φR).app ((a, c), e) ((b, d), f)).f) ?_ n
  refine GComplex.tensor_hom_ext₃ (P.obj a b) (Q.obj c d) (R.obj e f)
    fun hu qu hv qv hs qs u v s hu_mem hv_mem hs_mem => ?_
  exact twistedTraceComposeCoefficients_assoc M T x y z w a b c d e f hu_mem hv_mem hs_mem

end ExoticS4.Strict.DGBicat

namespace ExoticS4.Strict.DGBicat

open DGCat TensorProduct BarShuffle

variable {k : Type} [CommRing k] {A : DGBicat k}

private theorem twistedTraceComp_eq_stack (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : TwistedTraceObj M T.toSeamTwist)
    {u : (twistedTraceHom M T.toSeamTwist x y).V} {v : (twistedTraceHom M T.toSeamTwist y z).V}
    {hu qu hv qv : ℤ} (hu_mem : u ∈ (twistedTraceHom M T.toSeamTwist x y).deg hu qu)
    (hv_mem : v ∈ (twistedTraceHom M T.toSeamTwist y z).deg hv qv) :
    (twistedTraceComp M T x y z).f (v ⊗ₜ[k] u) =
      (Int.negOnePow (hv * hu) : ℤ) • (twistedTraceStack M T x y z).f (u ⊗ₜ[k] v) :=
  (congrArg (twistedTraceStack M T x y z).f (GComplex.koszul_tmul _ _ hv_mem hu_mem)).trans
    (map_zsmul (twistedTraceStack M T x y z).f _ _)

/-- Twisted trace composition is associative on all normalized Hochschild chains (F l.562–576). -/
theorem twistedTraceComp_assoc (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z w : TwistedTraceObj M T.toSeamTwist)
    (u : (twistedTraceHom M T.toSeamTwist x y).V) (v : (twistedTraceHom M T.toSeamTwist y z).V)
    (t : (twistedTraceHom M T.toSeamTwist z w).V) :
    (twistedTraceComp M T x y w).f ((twistedTraceComp M T y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
      (twistedTraceComp M T x z w).f (t ⊗ₜ[k] (twistedTraceComp M T x y z).f (v ⊗ₜ[k] u)) := by
  let U := twistedTraceHom M T.toSeamTwist x y
  let V := twistedTraceHom M T.toSeamTwist y z
  let W := twistedTraceHom M T.toSeamTwist z w
  let S := twistedTraceHom M T.toSeamTwist y w
  let N := twistedTraceHom M T.toSeamTwist x z
  let lhs := (twistedTraceComp M T x y w).f ∘ₗ TensorProduct.map (twistedTraceComp M T y z w).f
    (LinearMap.id : U.V →ₗ[k] U.V)
  let rhs := (twistedTraceComp M T x z w).f ∘ₗ TensorProduct.map (LinearMap.id : W.V →ₗ[k] W.V)
    (twistedTraceComp M T x y z).f ∘ₗ (GComplex.tensorAssoc W V U).f
  suffices h : lhs = rhs from LinearMap.congr_fun h ((t ⊗ₜ[k] v) ⊗ₜ[k] u)
  refine GComplex.tensor_hom_ext₃ W V U fun ht qt hv qv hu qu t' v' u' ht_mem hv_mem hu_mem => ?_
  let tv := (twistedTraceComp M T y z w).f (t' ⊗ₜ[k] v')
  let vu := (twistedTraceComp M T x y z).f (v' ⊗ₜ[k] u')
  have htv : tv ∈ S.deg (ht + hv) (qt + qv) :=
    (twistedTraceComp M T y z w).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ ht_mem hv_mem rfl rfl)
  have hvu : vu ∈ N.deg (hv + hu) (qv + qu) :=
    (twistedTraceComp M T x y z).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hv_mem hu_mem rfl rfl)
  change (twistedTraceComp M T x y w).f (tv ⊗ₜ[k] u') =
    (twistedTraceComp M T x z w).f (t' ⊗ₜ[k] vu)
  rw [twistedTraceComp_eq_stack M T x y w hu_mem htv,
    twistedTraceComp_eq_stack M T x z w hvu ht_mem]
  dsimp only [tv, vu]
  rw [twistedTraceComp_eq_stack M T y z w hv_mem ht_mem,
    twistedTraceComp_eq_stack M T x y z hu_mem hv_mem,
    tmul_zsmul'', zsmul_tmul'', map_zsmul, map_zsmul, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hSign : (ht + hv) * hu + ht * hv = ht * (hv + hu) + hv * hu := by ring
  rw [hSign]
  exact congrArg ((Int.negOnePow _ : ℤ) • ·) (twistedTraceStack_assoc M T x y z w u' v' t').symm

/-- The normalized twisted trace dg category for a strict seam twist (X l.5857–5864). -/
def twistedTrace (M : A.BimoduleFamily) (T : A.StrictSeamTwist) : DGCat k where
  Obj := TwistedTraceObj M T.toSeamTwist
  Hom := twistedTraceHom M T.toSeamTwist
  comp := twistedTraceComp M T
  id := twistedTraceUnit M T
  id_deg := twistedTraceUnit_deg M T
  id_closed := twistedTraceUnit_closed M T
  id_comp := twistedTraceComp_unitLater M T
  comp_id := twistedTraceComp_unitEarlier M T
  assoc := twistedTraceComp_assoc M T

/-- Ordinary trace composition is associative (F l.263–266, 562–576). -/
theorem traceComp_assoc (M : A.BimoduleFamily) (x y z w : Σ p : A.Conf, (M.Cat p p).Obj)
    (u : (traceHom M x y).V) (v : (traceHom M y z).V) (t : (traceHom M z w).V) :
    (traceComp M x y w).f ((traceComp M y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
      (traceComp M x z w).f (t ⊗ₜ[k] (traceComp M x y z).f (v ⊗ₜ[k] u)) := by
  let T := StrictSeamTwist.identity A
  let φ a b := Trace.mapHom (ordinaryToIdentityCoefficient M a b)
  let ψ a b := Trace.mapHom (identityToOrdinaryCoefficient M a b)
  let u' := (φ x y).f u
  let v' := (φ y z).f v
  let t' := (φ z w).f t
  let g := (twistedTraceComp M T y z w).f (t' ⊗ₜ[k] v')
  let h := (twistedTraceComp M T x y z).f (v' ⊗ₜ[k] u')
  change (ψ x w).f ((twistedTraceComp M T x y w).f
      ((φ y w).f ((ψ y w).f g) ⊗ₜ[k] u')) =
    (ψ x w).f ((twistedTraceComp M T x z w).f (t' ⊗ₜ[k] (φ x z).f ((ψ x z).f h)))
  rw [toIdentity_fromIdentity M y w g, toIdentity_fromIdentity M x z h]
  exact congrArg (ψ x w).f (twistedTraceComp_assoc M T x y z w u' v' t')

/-- The ordinary normalized self-gluing dg category (F l.263–266). -/
def trace (M : A.BimoduleFamily) : DGCat k where
  Obj := Σ p : A.Conf, (M.Cat p p).Obj
  Hom := traceHom M
  comp := traceComp M
  id := traceUnit M
  id_deg x := (Trace.mapHom (identityToOrdinaryCoefficient M x x)).deg_le 0 0
    (twistedTraceUnit_deg M (StrictSeamTwist.identity A) x)
  id_closed x := by
    let φ := Trace.mapHom (identityToOrdinaryCoefficient M x x)
    let u := twistedTraceUnit M (StrictSeamTwist.identity A) x
    exact (φ.comm_apply u).symm.trans
      ((congrArg φ.f (twistedTraceUnit_closed M (StrictSeamTwist.identity A) x)).trans (map_zero _))
  id_comp := traceComp_unitLater M
  comp_id := traceComp_unitEarlier M
  assoc := traceComp_assoc M

end ExoticS4.Strict.DGBicat
