/-
Compatibility of collar placement with the pointed cable trace.
X l.5871–5898 and 5988–5994.
-/
module

public import ExoticS4.Paper.Handles.CleavedCable
public import ExoticS4.Lib.Strict.TwistedTracePlacement
public import ExoticS4.Lib.Strict.TraceOrbitContraction
public import ExoticS4.Lib.Strict.Adjunction
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# The pointed return under collar placement

The pointed cable sewing uses a length-zero arrow. Placing another marked
return beside it gives the pointed return at the joint collar placement.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Handles

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {L D E : DGCat k}

/-- On the two marked length-zero arrows, the normalized collar placement
agrees with the point used by the cleaved cable unit (X l.5872–5892, 5988–5994). -/
theorem cableTracePoint_placement
    (Φ : DGFunctor L L) (T : DGFunctor D D) (U : DGFunctor E E)
    (F : DGFunctor (L.tensor D) E)
    (η : (F.compFunctor (Φ.tensor T)).NatQuasiIso (U.compFunctor F))
    (b : L.Obj) (e : D.Obj) (v : (L.Hom b (Φ.obj b)).V) (β : (D.Hom e (T.obj e)).V) :
    (Trace.equivariantPlacement Φ T F U η).f
      (cableTracePoint Φ b v ⊗ₜ[k] cableTracePoint T e β) =
      cableTracePoint U (F.obj (b, e))
        (E.compL (F.obj (b, e)) (F.obj (Φ.obj b, T.obj e)) (U.obj (F.obj (b, e)))
          (η.η (b, e)) ((F.map (b, e) (Φ.obj b, T.obj e)).f (v ⊗ₜ[k] β))) :=
  Trace.equivariantPlacement_insertZero Φ T F U η b e v β

private def postcomposeTraceCoefficient (S T : DGFunctor L L)
    (u : ∀ b, (L.Hom (S.obj b) (T.obj b)).V)
    (closed : ∀ b, (L.Hom (S.obj b) (T.obj b)).d (u b) = 0)
    (degree : ∀ b, u b ∈ (L.Hom (S.obj b) (T.obj b)).deg 0 0)
    (natural : ∀ b c (f : (L.Hom b c).V),
      L.compL (S.obj b) (S.obj c) (T.obj c) (u c) ((S.map b c).f f) =
        L.compL (S.obj b) (T.obj b) (T.obj c) ((T.map b c).f f) (u b)) :
    Bimodule.Hom ((Bimodule.diagonal L).twist S) ((Bimodule.diagonal L).twist T) where
  app a b := L.postComp (u b) (closed b) (degree b) a
  natural_right a b c x f := (L.compL_assoc a b (S.obj c) (T.obj c) f x (u c)).symm
  natural_left a b c f x := by
    change L.compL a (S.obj c) (T.obj c) (u c)
      ((L.comp a (S.obj b) (S.obj c)).f
        ((GComplex.Hom.tensorMap (S.map b c) (GComplex.Hom.id _)).f (f ⊗ₜ[k] x))) = _
    erw [GComplex.Hom.tensorMap_tmul]
    change L.compL a (S.obj c) (T.obj c) (u c)
        (L.compL a (S.obj b) (S.obj c) ((S.map b c).f f) x) =
      (L.comp a (T.obj b) (T.obj c)).f
        ((GComplex.Hom.tensorMap (T.map b c) (GComplex.Hom.id _)).f
          (f ⊗ₜ[k] L.compL a (S.obj b) (T.obj b) (u b) x))
    rw [GComplex.Hom.tensorMap_tmul]
    exact (L.compL_assoc _ _ _ _ _ _ _).symm.trans
      ((congrArg (fun g => L.compL a (S.obj b) (T.obj c) g x) (natural b c f)).trans
        (L.compL_assoc _ _ _ _ _ _ _))

section ReturnComparison

variable (S T : DGFunctor L L) (η : S.NatQuasiIso T)

/-- A specified rotation comparison changes the return at both independent
coefficient endpoints before the annular trace is formed (X l.5845–5849,
5868–5871). -/
def collarReturnCoefficient :
    Bimodule.Hom ((Bimodule.diagonal L).twist S) ((Bimodule.diagonal L).twist T) :=
  postcomposeTraceCoefficient S T η.η η.η_closed η.η_deg η.natural

/-- The return comparison is a quasi-isomorphism through every normalized
trace length, for either the fixed cuff or the composite return of the
exchanged cuffs (X l.5845–5849, 5865–5871). -/
theorem collarReturnTrace_quasiIso :
    (Trace.mapHom (collarReturnCoefficient S T η)).QuasiIso :=
  Trace.mapHom_quasiIso _ fun a b =>
    L.postComp_quasiIso (η.η_closed b) (η.η_deg b) (η.θ_closed b) (η.θ_deg b)
      (η.θ_η b) (η.η_θ b) a

/-- The comparison reads the specified rotation at the marked coefficient
(X l.5845–5849, 5868–5871). -/
theorem collarReturnTrace_point (b : L.Obj) (v : (L.Hom b (S.obj b)).V) :
    (Trace.mapHom (collarReturnCoefficient S T η)).f (cableTracePoint S b v) =
      cableTracePoint T b (L.compL b (S.obj b) (T.obj b) (η.η b) v) :=
  Trace.mapHom_insertZero (collarReturnCoefficient S T η) b v

/-- Contract the exchanged seam and then compare the composite return with
the chosen annular return (X l.5867–5871). -/
def exchangedCollarTrace (F : DGFunctor D L) (G : DGFunctor L D)
    (η : (F.compFunctor G).NatQuasiIso T) :
    GComplex.Hom (Trace.complex (Trace.orbitCoefficient F G))
      (Trace.twistedComplex (Bimodule.diagonal L) T) :=
  (Trace.mapHom (collarReturnCoefficient (F.compFunctor G) T η)).comp (Trace.contractOrbit F G)

theorem exchangedCollarTrace_quasiIso (F : DGFunctor D L) (G : DGFunctor L D)
    (η : (F.compFunctor G).NatQuasiIso T) : (exchangedCollarTrace T F G η).QuasiIso := by
  change Function.Bijective ((Trace.mapHom (collarReturnCoefficient (F.compFunctor G) T η)).comp
    (Trace.contractOrbit F G)).mapH
  rw [show _ = (Trace.mapHom (collarReturnCoefficient (F.compFunctor G) T η)).mapH ∘ₗ
    (Trace.contractOrbit F G).mapH from LinearMap.ext (GComplex.Hom.mapH_comp _ _)]
  exact (collarReturnTrace_quasiIso (F.compFunctor G) T η).comp
    (Trace.contractOrbit_quasiIso F G)

end ReturnComparison

section Cyclicity

variable (Φ : DGFunctor L L) (b c : L.Obj)
  {u : (L.Hom b c).V} {v : (L.Hom c (Φ.obj b)).V}
  {i j q r : ℤ}

/-- The two scalar contractions in X l.5888–5898 differ by an explicit
length-one trace boundary. Even homological degree of the crossing
letter covers the ordinary traces and all the jet degrees. -/
theorem cableScalar_rotation_boundary
    (hu : u ∈ (L.Hom b c).deg (2 * i) q)
    (hv : v ∈ (L.Hom c (Φ.obj b)).deg j r)
    (hdu : (L.Hom b c).d u = 0) (hdv : (L.Hom c (Φ.obj b)).d v = 0) :
    (Trace.twistedComplex (Bimodule.diagonal L) Φ).d
        (Trace.insertOne ((Bimodule.diagonal L).twist Φ) c b u v) =
      cableTracePoint Φ c
        (L.compL c (Φ.obj b) (Φ.obj c) ((Φ.map b c).f u) v) -
      cableTracePoint Φ b (L.compL b c (Φ.obj b) v u) := by
  let P := (Bimodule.diagonal L).twist Φ
  have hleft : (P.left c).actL b c u v =
      L.compL c (Φ.obj b) (Φ.obj c) ((Φ.map b c).f u) v :=
    congrArg (L.comp c (Φ.obj b) (Φ.obj c)).f (GComplex.Hom.tensorMap_tmul _ _ u v)
  have hright : (P.right b).actR b c v u = L.compL b c (Φ.obj b) v u := rfl
  change (Trace.complex P).d (Trace.insertOne P c b u v) =
    Trace.insertZero P c (L.compL c (Φ.obj b) (Φ.obj c) ((Φ.map b c).f u) v) -
      Trace.insertZero P b (L.compL b c (Φ.obj b) v u)
  simpa only [show 2 * i * j = 2 * (i * j) by ring, Int.negOnePow_two_mul,
    Units.val_one, one_zsmul, hleft, hright] using
    Trace.complex_d_insertOne_of_closed P c b hu hv hdu hdv

/-- This rotation preserves the action of the prescribed scalar on every closed
page chain, including chains of positive bar length (X l.5894–5901).
The primitive is the placement of the rotation word next to the page cycle. -/
theorem cableScalar_placement_rotation_boundary
    (T : DGFunctor D D) (U : DGFunctor E E) (F : DGFunctor (L.tensor D) E)
    (η : (F.compFunctor (Φ.tensor T)).NatQuasiIso (U.compFunctor F))
    (hu : u ∈ (L.Hom b c).deg (2 * i) q)
    (hv : v ∈ (L.Hom c (Φ.obj b)).deg j r)
    (hdu : (L.Hom b c).d u = 0) (hdv : (L.Hom c (Φ.obj b)).d v = 0)
    (z : (Trace.twistedComplex (Bimodule.diagonal D) T).V)
    (hz : (Trace.twistedComplex (Bimodule.diagonal D) T).d z = 0) :
    let place := Trace.equivariantPlacement Φ T F U η
    (Trace.twistedComplex (Bimodule.diagonal E) U).d
        (place.f (Trace.insertOne ((Bimodule.diagonal L).twist Φ) c b u v ⊗ₜ[k] z)) =
      place.f (cableTracePoint Φ c
        (L.compL c (Φ.obj b) (Φ.obj c) ((Φ.map b c).f u) v) ⊗ₜ[k] z) -
      place.f (cableTracePoint Φ b (L.compL b c (Φ.obj b) v u) ⊗ₜ[k] z) := by
  dsimp only
  rw [← (Trace.equivariantPlacement Φ T F U η).comm_apply, GComplex.tensor_d_tmul,
    hz, tmul_zero, add_zero, cableScalar_rotation_boundary Φ b c hu hv hdu hdv,
    sub_tmul, map_sub]

/-- The two contracted representatives of an even scalar act identically on
the fractions once both placed actions are read on the unlocalized trace
(X l.5888–5901). The denominator submonoid can contain joint tests in both
ordinary squared traces. -/
theorem cableScalar_placement_rotation_fractions
    (T : DGFunctor D D) (U : DGFunctor E E) (F : DGFunctor (L.tensor D) E)
    (η : (F.compFunctor (Φ.tensor T)).NatQuasiIso (U.compFunctor F))
    (hu : u ∈ (L.Hom b c).deg (2 * i) q)
    (hv : v ∈ (L.Hom c (Φ.obj b)).deg j r)
    (hdu : (L.Hom b c).d u = 0) (hdv : (L.Hom c (Φ.obj b)).d v = 0)
    {A M N : Type*} [CommRing A] [AddCommMonoid M] [Module A M]
    [AddCommMonoid N] [Module A N]
    [Module A (Trace.twistedComplex (Bimodule.diagonal D) T).H]
    [Module A (Trace.twistedComplex (Bimodule.diagonal E) U).H]
    (S : Submonoid A)
    (locD : (Trace.twistedComplex (Bimodule.diagonal D) T).H →ₗ[A] M)
    (locE : (Trace.twistedComplex (Bimodule.diagonal E) U).H →ₗ[A] N)
    [IsLocalizedModule S locD] [IsLocalizedModule S locE] (left right : M →ₗ[A] N)
    (hLeft :
      let P := (Bimodule.diagonal L).twist Φ
      ∀ z, left (locD z) = locE ((Trace.equivariantPlacement Φ T F U η).mapH₂
        ((Trace.complex P).cls (Trace.insertZero P c ((P.left c).actL b c u v))
          (Trace.d_actL_closed P c b hdu hdv)) z))
    (hRight :
      let P := (Bimodule.diagonal L).twist Φ
      ∀ z, right (locD z) = locE ((Trace.equivariantPlacement Φ T F U η).mapH₂
        ((Trace.complex P).cls (Trace.insertZero P b ((P.right b).actR b c v u))
          (Trace.d_actR_closed P c b hdu hdv)) z)) : left = right := by
  apply IsLocalizedModule.linearMap_ext S locD locE
  refine LinearMap.ext fun z => (hLeft z).trans (Eq.trans ?_ (hRight z).symm)
  have hc := Trace.cls_actL_eq_cls_actR ((Bimodule.diagonal L).twist Φ) c b hu hv hdu hdv
  rw [show 2 * i * j = 2 * (i * j) by ring, Int.negOnePow_two_mul, Units.val_one, one_zsmul] at hc
  exact congrArg (fun x => locE ((Trace.equivariantPlacement Φ T F U η).mapH₂ x z)) hc

end Cyclicity

/-- In the all-even block, contraction of the page object gives the mate of
the empty return. Contraction at the collar followed by the counit recovers
the same return on the full Hom complex (X l.5975–5994). -/
theorem cableTracePoint_allEven_counit (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (T : DGFunctor D D) (b : L.Obj)
    (β : (D.Hom (F.obj b) (T.obj (F.obj b))).V) :
    cableTracePoint T (F.obj b) ((A.unmate b (T.obj (F.obj b))).f
      ((A.mate b (T.obj (F.obj b))).f β)) = cableTracePoint T (F.obj b) β :=
  congrArg (cableTracePoint T (F.obj b)) (A.unmate_mate b (T.obj (F.obj b)) β)

/-- The normalized trace of the all-even coefficient
`Hom(b, r₀ T f₀ b')` (X l.5977–5984). -/
abbrev allEvenTraceCoefficient (F : DGFunctor L D) (G : DGFunctor D L) (T : DGFunctor D D) :=
  (Bimodule.diagonal L).twist (G.compFunctor (T.compFunctor F))

private theorem allEvenUnit_natural (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (Φ : DGFunctor L L) (T : DGFunctor D D)
    (η : (F.compFunctor Φ).NatQuasiIso (T.compFunctor F))
    (b c : L.Obj) (f : (L.Hom b c).V) :
    L.compL (Φ.obj b) (Φ.obj c) (G.obj (T.obj (F.obj c)))
        ((A.mate (Φ.obj c) (T.obj (F.obj c))).f (η.η c)) ((Φ.map b c).f f) =
      L.compL (Φ.obj b) (G.obj (T.obj (F.obj b))) (G.obj (T.obj (F.obj c)))
        ((G.map _ _).f ((T.map _ _).f ((F.map b c).f f)))
        ((A.mate (Φ.obj b) (T.obj (F.obj b))).f (η.η b)) := by
  have hr := A.mateKernel.natural_right (Φ.obj b) (Φ.obj c) (T.obj (F.obj c))
    (η.η c) ((Φ.map b c).f f)
  have hl := A.mateKernel.natural_left (Φ.obj b) (T.obj (F.obj b)) (T.obj (F.obj c))
    ((T.map _ _).f ((F.map b c).f f)) (η.η b)
  rw [A.mateKernel_app, A.mateKernel_app] at hr hl
  exact hr.symm.trans ((congrArg (A.mate (Φ.obj b) (T.obj (F.obj c))).f
    (η.natural b c f)).trans hl)

/-- The middle arrow of the stage-zero factorization: place the transported
collar and take its mate. At both endpoints the formula is postcomposition by
the mated return, and it extends over every normalized cyclic string
(X l.5978–5984, 5988–5993). -/
def allEvenTraceUnit (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (Φ : DGFunctor L L) (T : DGFunctor D D)
    (η : (F.compFunctor Φ).NatQuasiIso (T.compFunctor F)) :
    GComplex.Hom (Trace.complex ((Bimodule.diagonal L).twist Φ))
      (Trace.complex (allEvenTraceCoefficient F G T)) :=
  Trace.mapHom (postcomposeTraceCoefficient Φ (G.compFunctor (T.compFunctor F))
    (fun b => (A.mate (Φ.obj b) (T.obj (F.obj b))).f (η.η b))
    (fun b => (A.mate (Φ.obj b) (T.obj (F.obj b))).map_closed (η.η_closed b))
    (fun b => (A.mate (Φ.obj b) (T.obj (F.obj b))).deg_le _ _ (η.η_deg b))
    (allEvenUnit_natural F G A Φ T η))

/-- Evaluate the all-even coefficient by the counit at both independent
trace endpoints (X l.5990–5994). -/
def allEvenAugCoefficient (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (T : DGFunctor D D) :
    Bimodule.Hom (allEvenTraceCoefficient F G T)
      ((((Bimodule.diagonal D).twist T).restrictSource F).restrictTarget F) where
  app a b := A.unmateKernel.app a (T.obj (F.obj b))
  natural_right a b c x f := A.unmateKernel.natural_right a b (T.obj (F.obj c)) x f
  natural_left a b c f x := by
    have h := A.unmateKernel.natural_left a (T.obj (F.obj b)) (T.obj (F.obj c))
      ((T.map _ _).f ((F.map b c).f f)) x
    dsimp only [allEvenTraceCoefficient, Bimodule.twist, Bimodule.restrictTarget,
      Bimodule.restrictSource, Bimodule.diagonal, Bimodule.ofFunctor, Bimodule.obj,
      DGFunctor.compFunctor, DGFunctor.restrictRight, DGCat.coyoneda,
      GComplex.Hom.comp, GComplex.Hom.id] at h ⊢
    simp only [LinearMap.comp_apply, GComplex.Hom.tensorMap_tmul, LinearMap.id_apply] at h ⊢
    change _ = (D.comp (F.obj a) (T.obj (F.obj b)) (T.obj (F.obj c))).f
      (((T.map (F.obj b) (F.obj c)).tensorMap
        (GComplex.Hom.id (D.Hom (F.obj a) (T.obj (F.obj b))))).f
        ((F.map b c).f f ⊗ₜ[k] (A.unmateKernel.app a (T.obj (F.obj b))).f x))
    rw [GComplex.Hom.tensorMap_tmul]
    exact h

/-- The augmentation from the all-even summand at counit length zero.
At each pair of endpoints it applies the adjunction counit, and on each
normalized cyclic bar string it pushes the seam arrows along the placement
functor (X l.5989–5994). -/
def allEvenTraceAug (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (T : DGFunctor D D) :
    GComplex.Hom (Trace.complex (allEvenTraceCoefficient F G T))
      (Trace.complex ((Bimodule.diagonal D).twist T)) :=
  Trace.pushHom (F := F) (allEvenAugCoefficient F G A T)

/-- The counit coefficient has the indicated evaluation on a chain
at the marked object (X l.5992–5994). -/
theorem allEvenAugCoefficient_apply (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (T : DGFunctor D D) (b : L.Obj)
    (v : (L.Hom b (G.obj (T.obj (F.obj b)))).V) :
    ((allEvenAugCoefficient F G A T).app b b).f v = (A.unmate b (T.obj (F.obj b))).f v := by
  change (A.unmateKernel.app b (T.obj (F.obj b))).f v = _
  rw [A.unmateKernel_app]
  rfl

/-- The all-even augmentation carries the mated empty return to the
marked vacuum on the whole normalized trace complex (X l.5990–5994). -/
theorem allEvenTraceAug_mate (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (T : DGFunctor D D) (b : L.Obj)
    (β : (D.Hom (F.obj b) (T.obj (F.obj b))).V) :
    (allEvenTraceAug F G A T).f
      (Trace.insertZero (allEvenTraceCoefficient F G T) b
        ((A.mate b (T.obj (F.obj b))).f β)) = cableTracePoint T (F.obj b) β :=
  (Trace.pushHom_insertZero (allEvenAugCoefficient F G A T) b
    ((A.mate b (T.obj (F.obj b))).f β)).trans
      (congrArg (cableTracePoint T (F.obj b)) (allEvenAugCoefficient_apply F G A T b _)
        |>.trans (cableTracePoint_allEven_counit F G A T b β))

/-- The two full bar maps carry a single returned collar arrow to its
transported placement. On the empty collar this is the marked vacuum
return in the pants trace (X l.5988–5994). -/
theorem allEvenTraceUnit_aug (F : DGFunctor L D) (G : DGFunctor D L)
    (A : NormalizedAdjunction F G) (Φ : DGFunctor L L) (T : DGFunctor D D)
    (η : (F.compFunctor Φ).NatQuasiIso (T.compFunctor F)) (b : L.Obj)
    (v : (L.Hom b (Φ.obj b)).V) :
    (allEvenTraceAug F G A T).f
      ((allEvenTraceUnit F G A Φ T η).f (cableTracePoint Φ b v)) =
      cableTracePoint T (F.obj b) (D.compL _ _ _ (η.η b) ((F.map b (Φ.obj b)).f v)) := by
  unfold allEvenTraceUnit
  rw [show cableTracePoint Φ b v = Trace.insertZero ((Bimodule.diagonal L).twist Φ) b v from rfl,
    Trace.mapHom_insertZero]
  let β := D.compL (F.obj b) (F.obj (Φ.obj b)) (T.obj (F.obj b)) (η.η b)
    ((F.map b (Φ.obj b)).f v)
  have h := A.mateKernel.natural_right b (Φ.obj b) (T.obj (F.obj b)) (η.η b) v
  rw [A.mateKernel_app, A.mateKernel_app] at h
  change (A.mate b (T.obj (F.obj b))).f β =
    L.compL b (Φ.obj b) (G.obj (T.obj (F.obj b)))
      ((A.mate (Φ.obj b) (T.obj (F.obj b))).f (η.η b)) v at h
  change (allEvenTraceAug F G A T).f (Trace.insertZero (allEvenTraceCoefficient F G T) b
    (L.compL b _ _ ((A.mate (Φ.obj b) (T.obj (F.obj b))).f (η.η b)) v)) = _
  rw [← h]
  exact allEvenTraceAug_mate F G A T b β

end ExoticS4.Handles
