module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Strict.TraceStacking

/-! # Removing the pointed vacuum block from a filtered bar -/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {U A B : GComplex k}

/-- The map between successive cofibers of the same vacuum into two bar stages
(X l.6866–6868). The vacuum coordinate is retained by the identity. -/
def pointedNext (unit : Hom U A) (next : Hom A B) :
    Hom (cone unit) (cone (next.comp unit)) :=
  coneComparison unit (next.comp unit) (Hom.id U) next (fun _ => rfl)

private theorem pointedNext_apply (unit : Hom U A) (next : Hom A B) (u : U.V) (a : A.V) :
    (pointedNext unit next).f (u, a) = (u, next.f a) := rfl

private theorem pointedLayer_d (unit : Hom U A) (next : Hom A B)
    (u v : U.V) (a : A.V) (b : B.V) :
    (cone (pointedNext unit next)).d ((u, a), (v, b)) =
      ((U.d u, -(unit.f u + A.d a)), (u - U.d v, next.f a + (next.f (unit.f v) + B.d b))) := by
  rw [cone_d_apply, cone_d_apply unit, cone_d_apply (next.comp unit), pointedNext_apply]
  simp only [Prod.neg_mk, neg_neg, Prod.mk_add_mk,
    Hom.comp, LinearMap.comp_apply, sub_eq_add_neg]

/-- The positive-length layer of a pointed bar projects to the original layer
by absorbing the attaching map of the regular block (X l.6866–6868). -/
def pointedLayerProjection (unit : Hom U A) (next : Hom A B) :
    Hom (cone (pointedNext unit next)) (cone next) where
  f :=
    { toFun := fun ((_, a), (v, b)) => (a + unit.f v, b)
      map_add' := fun ⟨⟨_, a⟩, ⟨v, b⟩⟩ ⟨⟨_, a'⟩, ⟨v', b'⟩⟩ =>
        Prod.ext
          ((congrArg (a + a' + ·) (map_add unit.f v v')).trans (add_add_add_comm _ _ _ _))
          rfl
      map_smul' := fun r ⟨⟨_, a⟩, ⟨v, b⟩⟩ =>
        Prod.ext (show r • a + unit.f (r • v) = r • (a + unit.f v) by
          rw [map_smul, smul_add]) rfl }
  comm := LinearMap.ext fun ⟨⟨u, a⟩, ⟨v, b⟩⟩ => by
    rw [LinearMap.comp_apply, pointedLayer_d, LinearMap.comp_apply]
    change (-(unit.f u + A.d a) + unit.f (u - U.d v),
        next.f a + (next.f (unit.f v) + B.d b)) =
      (cone next).d (a + unit.f v, b)
    rw [cone_d_apply]
    exact Prod.ext
      (by rw [map_add, map_sub, unit.comm_apply]; abel_nf)
      ((add_assoc (next.f a) (next.f (unit.f v)) (B.d b)).symm.trans
        (congrArg (· + B.d b) (map_add next.f a (unit.f v)).symm))
  deg_le _ _ _ h := ⟨add_mem h.1.2 (unit.deg_le _ _ h.2.1), h.2.2⟩

/-- A chain section of the positive-layer projection, using zero vacuum coordinates. -/
def pointedLayerSection (unit : Hom U A) (next : Hom A B) :
    Hom (cone next) (cone (pointedNext unit next)) where
  f := LinearMap.prodMap (LinearMap.inr k U.V A.V) (LinearMap.inr k U.V B.V)
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_d_apply]
    change ((0, -A.d a), (0, next.f a + B.d b)) =
      (cone (pointedNext unit next)).d ((0, a), (0, b))
    rw [pointedLayer_d]
    simp only [map_zero, zero_sub, neg_zero, zero_add]
  deg_le _ _ _ h := ⟨⟨zero_mem _, h.1⟩, ⟨zero_mem _, h.2⟩⟩

/-- The positive-length layer of the two filtrations agrees on cohomology.
The two vacuum coordinates contribute the cone of the identity (X l.6866–6868). -/
theorem pointedLayerProjection_quasiIso (unit : Hom U A) (next : Hom A B) :
    (pointedLayerProjection unit next).QuasiIso := by
  let P := pointedLayerProjection unit next
  let S := pointedLayerSection unit next
  have right : Function.RightInverse S.mapH P.mapH := by
    intro ξ
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (φ := P.comp S) (ψ := Hom.id (cone next))
      (fun ⟨a, b⟩ => Prod.ext (by change a + unit.f 0 = a; rw [map_zero, add_zero]) rfl) ξ).trans
      (Hom.mapH_id _ _)
  have left : Function.LeftInverse S.mapH P.mapH := by
    intro ξ
    obtain ⟨⟨⟨u, a⟩, ⟨v, b⟩⟩, hz, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, Hom.mapH_cls]
    symm
    refine cls_eq_of_sub_eq_d _ hz (S.map_closed (P.map_closed hz)) ((v, 0), (0, 0)) ?_
    have hu := congrArg (fun p => p.2.1) hz
    rw [pointedLayer_d] at hu
    have hv : u = U.d v := sub_eq_zero.mp hu
    rw [pointedLayer_d]
    change ((U.d v, -(unit.f v + A.d 0)), (v - U.d 0, next.f 0 + (next.f (unit.f 0) + B.d 0))) =
      ((u - 0, a - (a + unit.f v)), (v - 0, b - b))
    simp only [hv, map_zero, add_zero, sub_zero, sub_self, sub_add_cancel_left]
  exact ⟨left.injective, right.surjective⟩

/-- The projection from the pointed length-zero cone to the specified complementary block
(X l.6852–6856, l.6866–6868). -/
def vacuumBlockProjection (unit : Hom U A) (remainder : Hom A B)
    (zero : ∀ u, remainder.f (unit.f u) = 0) : Hom (cone unit) B where
  f := remainder.f ∘ₗ LinearMap.snd k U.V A.V
  comm := LinearMap.ext fun ⟨u, a⟩ => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_d_apply]
    change remainder.f (unit.f u + A.d a) = B.d (remainder.f a)
    rw [map_add, zero, zero_add, remainder.comm_apply]
  deg_le h q _ hx := remainder.deg_le h q hx.2

/-- When the regular and complementary blocks split the length-zero term, the pointed cone
has exactly the complementary block on cohomology (X l.6866–6868). -/
theorem vacuumBlockProjection_quasiIso (unit : Hom U A) (remainder : Hom A B)
    (zero : ∀ u, remainder.f (unit.f u) = 0) (reg : Hom A U) (keep : Hom B A)
    (reg_unit : ∀ u, reg.f (unit.f u) = u) (rem_keep : ∀ b, remainder.f (keep.f b) = b)
    (split : ∀ a, unit.f (reg.f a) + keep.f (remainder.f a) = a) :
    (vacuumBlockProjection unit remainder zero).QuasiIso := by
  let P := vacuumBlockProjection unit remainder zero
  let S : Hom B (cone unit) :=
    { f := (LinearMap.inr k U.V A.V) ∘ₗ keep.f
      comm := LinearMap.ext fun b => by
        change (0, keep.f (B.d b)) = (cone unit).d (0, keep.f b)
        rw [cone_d_apply, map_zero, map_zero, neg_zero, zero_add, keep.comm_apply]
      deg_le h q _ hx := ⟨zero_mem _, keep.deg_le h q hx⟩ }
  have right : Function.RightInverse S.mapH P.mapH := fun ξ =>
    (Hom.mapH_comp P S ξ).symm.trans
      ((Hom.mapH_congr (φ := P.comp S) (ψ := Hom.id B) rem_keep ξ).trans (Hom.mapH_id _ _))
  have left : Function.LeftInverse S.mapH P.mapH := by
    intro ξ
    obtain ⟨⟨u, a⟩, hz, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, Hom.mapH_cls]
    symm
    refine cls_eq_of_sub_eq_d _ hz (S.map_closed (P.map_closed hz)) (reg.f a, 0) ?_
    rw [cone_d_apply]
    have h := hz
    rw [cone_d_apply] at h
    have hclosed : unit.f u + A.d a = 0 := congrArg Prod.snd h
    have hu : -U.d (reg.f a) = u :=
      (congrArg Neg.neg ((reg.comm_apply a).symm.trans
        ((congrArg reg.f (eq_neg_of_add_eq_zero_right hclosed)).trans
          ((map_neg reg.f (unit.f u)).trans (congrArg Neg.neg (reg_unit u)))))).trans (neg_neg u)
    change (-U.d (reg.f a), unit.f (reg.f a) + A.d 0) =
      (u - 0, a - keep.f (remainder.f a))
    rw [hu, map_zero, sub_zero, add_zero]
    exact Prod.ext rfl (eq_sub_of_add_eq (split a))
  exact ⟨left.injective, right.surjective⟩

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} {U A B : C.LeftModule}

/-- The filtered transition of the pointed vacuum cofibers as a module map
(X l.6866–6868). -/
def LeftModule.pointedNext (unit : U.Hom A) (next : A.Hom B) :
    (LeftModule.cone unit).Hom (LeftModule.cone (next.comp unit)) :=
  LeftModule.coneComparison unit (next.comp unit)
    ⟨fun a => GComplex.Hom.id (U.obj a), fun _ _ _ _ => rfl⟩ next (fun _ _ => rfl)

/-- The positive-length layer comparison preserves the entire vacuum action
(X l.6845–6847, l.6866–6868). -/
def LeftModule.pointedLayerProjection (unit : U.Hom A) (next : A.Hom B) :
    (LeftModule.cone (LeftModule.pointedNext unit next)).Hom (LeftModule.cone next) where
  app c := GComplex.pointedLayerProjection (unit.app c) (next.app c)
  natural c d g z := by
    obtain ⟨⟨u, a⟩, ⟨v, b⟩⟩ := z
    change (A.actL c d ((C.Hom c d).sgn g) a +
        (unit.app d).f (U.actL c d ((C.Hom c d).sgn g) v), B.actL c d g b) =
      (A.actL c d ((C.Hom c d).sgn g) (a + (unit.app c).f v), B.actL c d g b)
    exact Prod.ext
      ((congrArg (A.actL c d ((C.Hom c d).sgn g) a + ·)
        (unit.app_actL c d ((C.Hom c d).sgn g) v)).trans
        (map_add (A.actL c d ((C.Hom c d).sgn g)) a ((unit.app c).f v)).symm) rfl

/-- Removing the regular summand at length zero preserves the module action on the
complementary blocks (X l.6852–6856, l.6866–6868). -/
def LeftModule.vacuumBlockProjection (unit : U.Hom A) (remainder : A.Hom B)
    (zero : ∀ c u, (remainder.app c).f ((unit.app c).f u) = 0) :
    (LeftModule.cone unit).Hom B where
  app c := GComplex.vacuumBlockProjection (unit.app c) (remainder.app c) (zero c)
  natural c d g := fun ⟨_, a⟩ => remainder.app_actL c d g a

/-- Naturality propagates the marked counit identity to every arrow from the vacuum. -/
theorem LeftModule.counitVacuum_natural (aug : A.Hom B) (a c : C.Obj)
    (regular : (A.obj a).V) (empty : (B.obj a).V)
    (marked : (aug.app a).f regular = empty) (x : (C.Hom a c).V) :
    (aug.app c).f (A.actL a c x regular) = B.actL a c x empty :=
  (aug.app_actL a c x regular).trans (congrArg (B.actL a c x) marked)

/-- The counit takes the regular generator to the marked empty filling. The equality on that
single element yields the comparison of the two vacuum arrows over all source objects
(X l.6860–6866). -/
def LeftModule.counitVacuumComparison (aug : A.Hom B) (a : C.Obj)
    (regular : (A.obj a).V) (empty : (B.obj a).V)
    (hr : (A.obj a).d regular = 0) (he : (B.obj a).d empty = 0)
    (dr : regular ∈ (A.obj a).deg 0 0) (de : empty ∈ (B.obj a).deg 0 0)
    (marked : (aug.app a).f regular = empty) :
    (LeftModule.cone (A.ofElement a regular hr dr)).Hom
      (LeftModule.cone (B.ofElement a empty he de)) :=
  LeftModule.coneComparison (A.ofElement a regular hr dr) (B.ofElement a empty he de)
    ⟨fun c => GComplex.Hom.id ((C.yoneda a).obj c), fun _ _ _ _ => rfl⟩ aug
    (fun c => LeftModule.counitVacuum_natural aug a c regular empty marked)

variable {K : Type} [Field K] {D : DGCat K} {V X Y : D.LeftModule}

/-- After tensoring with any connective or nonconnective right test, removing the
vacuum changes only the degree-zero stage of a pointed filtration (X l.6866–6869). -/
theorem LeftModule.pointedLayerProjection_test (unit : V.Hom X) (next : X.Hom Y)
    (T : D.RightModule) : (barMap T (LeftModule.pointedLayerProjection unit next)).QuasiIso :=
  barMap_quasiIso T _ (fun c => GComplex.pointedLayerProjection_quasiIso (unit.app c) (next.app c))

/-- Testing the pointed length-zero term retains exactly its marked complementary blocks
when the ordinary regular block has a module splitting (X l.6866–6869). -/
theorem LeftModule.vacuumBlockProjection_test (unit : V.Hom X) (remainder : X.Hom Y)
    (zero : ∀ c u, (remainder.app c).f ((unit.app c).f u) = 0)
    (reg : X.Hom V) (keep : Y.Hom X)
    (reg_unit : ∀ c u, (reg.app c).f ((unit.app c).f u) = u)
    (rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b)
    (split : ∀ c a, (unit.app c).f ((reg.app c).f a) +
      (keep.app c).f ((remainder.app c).f a) = a) (T : D.RightModule) :
    (barMap T (LeftModule.vacuumBlockProjection unit remainder zero)).QuasiIso :=
  barMap_quasiIso T _ fun c => GComplex.vacuumBlockProjection_quasiIso
    (unit.app c) (remainder.app c) (zero c) (reg.app c) (keep.app c)
    (reg_unit c) (rem_keep c) (split c)

/-- A marked counit equivalence identifies the actual vacuum cofiber after every right test
(X l.6862–6869). -/
theorem LeftModule.counitVacuumComparison_test (aug : X.Hom Y) (a : D.Obj)
    (regular : (X.obj a).V) (empty : (Y.obj a).V)
    (hr : (X.obj a).d regular = 0) (he : (Y.obj a).d empty = 0)
    (dr : regular ∈ (X.obj a).deg 0 0) (de : empty ∈ (Y.obj a).deg 0 0)
    (marked : (aug.app a).f regular = empty) (quasi : ∀ c, (aug.app c).QuasiIso)
    (T : D.RightModule) :
    (barMap T (LeftModule.counitVacuumComparison aug a regular empty hr he dr de marked)).QuasiIso :=
  barMap_quasiIso T _ (fun c => GComplex.coneComparison_quasiIso _ _ _ _
    (LeftModule.counitVacuum_natural aug a c regular empty marked)
    ((GComplex.Hom.id ((D.yoneda a).obj c)).quasiIso_of_bijective Function.bijective_id) (quasi c))

end ExoticS4.DGCat
