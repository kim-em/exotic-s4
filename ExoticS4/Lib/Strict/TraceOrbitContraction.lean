/-
Co-Yoneda contraction at one seam of a transported cuff orbit.
X l.5865–5874.
-/
module

public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Strict.BarPushforward
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.TraceQuasiIso

/-!
# Contracting the exchanged cuff

For transports `F : B → A` and `G : A → B`, the two coefficients
are `A(a,F b)` and `B(b,G a')`. The second is representable on the
common seam `B`, so the bar right unit evaluates the two factors into
`A(a,F G a')`. Both endpoints on `A` remain available when taking the
outer trace.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat Bimodule TensorProduct

variable {k : Type} [CommRing k] {A B : DGCat k}

variable (F : DGFunctor B A) (G : DGFunctor A B)

/-- The coefficient of the double coend after cutting the two-cuff orbit
at the seam indexed by `A` (X l.5867–5869). -/
abbrev orbitCoefficient : Bimodule A A :=
  ((Bimodule.diagonal A).restrictTarget F).tensor ((Bimodule.diagonal B).restrictTarget G)

private theorem barActL_restrictTarget {C : DGCat k} (P : Bimodule C B)
    (Q : Bimodule B B) (a : C.Obj) (b c : A.Obj) (f : (A.Hom b c).V)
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

/-- Co-Yoneda evaluation on the inner `B` seam, natural in both outer
endpoints (X l.5868–5869). -/
def orbitContract :
    Bimodule.Hom (orbitCoefficient F G) ((Bimodule.diagonal A).twist (F.compFunctor G)) where
  app a a' := rightUnit ((Bimodule.diagonal A).restrictTarget F) a (G.obj a')
  natural_right a b c x f :=
    (rightUnitHom ((Bimodule.diagonal A).restrictTarget F)).natural_right a b (G.obj c) x f
  natural_left a b c f x := by
    let P := (Bimodule.diagonal A).restrictTarget F
    change (rightUnit P a (G.obj c)).f
        (TensorProduct.lift (P.barActL ((Bimodule.diagonal B).restrictTarget G) a b c)
          (f ⊗ₜ x)) =
      (A.comp a (F.obj (G.obj b)) (F.obj (G.obj c))).f
        ((GComplex.Hom.tensorMap ((F.compFunctor G).map b c) (GComplex.Hom.id _)).f
          (f ⊗ₜ (rightUnit P a (G.obj b)).f x))
    erw [TensorProduct.lift.tmul]
    erw [GComplex.Hom.tensorMap_tmul]
    erw [barActL_restrictTarget G P (Bimodule.diagonal B) a b c f x]
    exact (rightUnit_natural_left P a (G.obj b) (G.obj c) ((G.map b c).f f) x).trans
      (congrArg (A.comp a (F.obj (G.obj b)) (F.obj (G.obj c))).f
        (GComplex.Hom.tensorMap_tmul _ _ _ _))

/-- The inner contraction is a quasi-isomorphism at each pair of independent
outer endpoints (X l.5868–5869). -/
theorem orbitContract_app_quasiIso (a a' : A.Obj) :
    ((orbitContract F G).app a a').QuasiIso :=
  rightUnitHom_quasiIso ((Bimodule.diagonal A).restrictTarget F) a (G.obj a')

/-- Co-Yoneda evaluation on a length-zero inner pair is composition after
applying the outgoing transport to the second arrow (X l.5868–5869). -/
theorem orbitContract_pair (a a' : A.Obj) (b : B.Obj)
    (x : (A.Hom a (F.obj b)).V) (y : (B.Hom b (G.obj a')).V) :
    ((orbitContract F G).app a a').f
      ((barPair (B.coyoneda (G.obj a')) (((Bimodule.diagonal A).restrictTarget F).left a) b).f
        (y ⊗ₜ[k] x)) =
      A.compL a (F.obj b) (F.obj (G.obj a')) ((F.map b (G.obj a')).f y) x :=
  (rightUnitHom_pair ((Bimodule.diagonal A).restrictTarget F) a (G.obj a') b y x).trans
    (congrArg (A.comp a (F.obj b) (F.obj (G.obj a'))).f
      (GComplex.Hom.tensorMap_tmul _ _ y x))

/-- The contraction kills every positive-length inner summand
(X l.5868–5869). -/
theorem orbitContract_positive (a a' : A.Obj) (n : ℕ)
    (x : (barLayer (B.coyoneda (G.obj a')) (((Bimodule.diagonal A).restrictTarget F).left a)
      (n + 1)).V) :
    ((orbitContract F G).app a a').f
      (barLayerIncl (B.coyoneda (G.obj a')) (((Bimodule.diagonal A).restrictTarget F).left a)
        (n + 1) x) = 0 :=
  coyonedaAugV_incl (((Bimodule.diagonal A).restrictTarget F).left a) (G.obj a') (n + 1) x

/-- The strict contraction induces a chain map on the full normalized
outer trace (X l.5868–5870). -/
def contractOrbit :
    GComplex.Hom (complex (orbitCoefficient F G))
      (twistedComplex (Bimodule.diagonal A) (F.compFunctor G)) :=
  mapHom (orbitContract F G)

/-- A marked pair at lengths zero on both cuts maps to the marked
composite at length zero on the remaining cut (X l.5868–5869). -/
theorem contractOrbit_insert_pair (a : A.Obj) (b : B.Obj)
    (x : (A.Hom a (F.obj b)).V) (y : (B.Hom b (G.obj a)).V) :
    (contractOrbit F G).f
      (insertZero (orbitCoefficient F G) a
        ((barPair (B.coyoneda (G.obj a)) (((Bimodule.diagonal A).restrictTarget F).left a) b).f
          (y ⊗ₜ[k] x))) =
      insertZero ((Bimodule.diagonal A).twist (F.compFunctor G)) a
        (A.compL a (F.obj b) (F.obj (G.obj a)) ((F.map b (G.obj a)).f y) x) :=
  (mapHom_insertZero (orbitContract F G) a _).trans
    (congrArg (insertZero ((Bimodule.diagonal A).twist (F.compFunctor G)) a)
      (orbitContract_pair F G a a b x y))

section Field

variable {K : Type} [Field K] {C D : DGCat K}

/-- Over a field, the iterated two-cuff bar computes the normalized twisted
trace of the composite return (X l.5867–5869). -/
theorem contractOrbit_quasiIso (F : DGFunctor D C) (G : DGFunctor C D) :
    (contractOrbit F G).QuasiIso :=
  mapHom_quasiIso (orbitContract F G) (orbitContract_app_quasiIso F G)

end Field

end ExoticS4.Strict.Trace
