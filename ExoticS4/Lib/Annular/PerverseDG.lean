module

public import ExoticS4.Lib.Homological.RelativeBound
public import TauCeti.CategoryTheory.DG.Functor.Basic
public import TauCeti.CategoryTheory.DG.HomComplexData
public import TauCeti.CategoryTheory.DG.Twisted.QuasiEquivalence

/-!
# Perverse dg Homs with internal translates

The finite twisted-complex hull in X 4316–4329 uses perverse cochain degree and retains the
internal shifts as objects. The original differential has the sign of the
homological degree in its Leibniz rule (F 205–217). On the Hom from internal
translate i to translate j, take original quantum degree i−j and perverse
degree h+i−j. Multiplying the differential by the parity sign of j converts
the Leibniz rule to that perverse degree while leaving composition unchanged
in Keller order.
-/

public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory TauCeti

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- An object with a formal internal shift that preserves perverse degree
(X 4325–4329). -/
structure InternalTranslate (C : DGCat k) where
  /-- Object before translation. -/
  base : C.Obj
  /-- Internal shift. -/
  shift : ℤ

namespace InternalTranslate

/-- The original bidegree of a homogeneous map after choosing both translates
(X 4325–4329). -/
abbrev component (X Y : InternalTranslate C) (n : ℤ) :=
  (C.Hom X.base Y.base).deg (n - (X.shift - Y.shift)) (X.shift - Y.shift)

/-- The original differential with the sign of the target internal shift
(F 205–217, X 4325–4329). -/
@[expose] def differential (X Y : InternalTranslate C) (n : ℤ) :
    component X Y n →ₗ[k] component X Y (n + 1) :=
  Y.shift.negOnePow • (C.Hom X.base Y.base).d.restrict fun v hv => by
    change (C.Hom X.base Y.base).d v ∈
      (C.Hom X.base Y.base).deg (n + 1 - (X.shift - Y.shift)) (X.shift - Y.shift)
    rw [show n + 1 - (X.shift - Y.shift) = (n - (X.shift - Y.shift)) + 1 by omega]
    exact (C.Hom X.base Y.base).d_deg _ _ v hv

/-- The degree-preserving Hom after translating both ends. Its cochain degree is
h+q, with q fixed by the two internal shifts (X 4325–4329). -/
@[expose] def homCochain (X Y : InternalTranslate C) : CochainComplex (ModuleCat k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (component X Y n))
    (fun n => ModuleCat.ofHom (differential X Y n)) (fun n => by
      ext x
      change Y.shift.negOnePow • (C.Hom X.base Y.base).d
        (Y.shift.negOnePow • (C.Hom X.base Y.base).d (x : (C.Hom X.base Y.base).V)) = 0
      simp only [Units.smul_def, map_zsmul]
      rw [show (C.Hom X.base Y.base).d ((C.Hom X.base Y.base).d x) = 0 from
        LinearMap.congr_fun (C.Hom X.base Y.base).d_sq x, smul_zero, smul_zero])

private theorem homCochain_d (X Y : InternalTranslate C) (n : ℤ) :
    ((homCochain X Y).d n (n + 1)).hom = differential X Y n := by
  simp only [homCochain, CochainComplex.of_d, ModuleCat.hom_ofHom]

private theorem homCochain_d_value (X Y : InternalTranslate C) {n m : ℤ} (h : n + 1 = m)
    (x : component X Y n) :
    ((show component X Y m from ((homCochain X Y).d n m).hom x) : (C.Hom X.base Y.base).V) =
      Y.shift.negOnePow • (C.Hom X.base Y.base).d x := by
  subst m
  rw [homCochain_d]
  rfl

/-- The original diagonal cohomology test implies vanishing in the negative
perverse Hom degrees of the translated dg category (X 4325–4327). -/
theorem homCochain_exactAt_of_cohGE (X Y : InternalTranslate C)
    (h : (C.Hom X.base Y.base).CohGE 0) {n : ℤ} (hn : n < 0) :
    (homCochain X Y).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change component X Y n at x
  change ((homCochain X Y).d n (n + 1)).hom x = 0 at hx
  let A := C.Hom X.base Y.base
  have hclosed : A.d x = 0 := (smul_eq_zero_iff_eq Y.shift.negOnePow).mp
    ((homCochain_d_value X Y rfl x).symm.trans (congrArg Subtype.val hx))
  have hclass : A.cls x hclosed ∈ A.Hδ n :=
    A.Hdeg_le_Hδ (h := n - (X.shift - Y.shift)) (q := X.shift - Y.shift)
      (by omega) (A.cls_mem_Hdeg hclosed x.property)
  rw [h n hn, Submodule.mem_bot] at hclass
  obtain ⟨y, hy⟩ := (A.cls_eq_zero_iff_exists x hclosed).mp hclass
  obtain ⟨z, hz, hdz⟩ := A.exists_primitive_of_mem_deg x.property y hy
  have hz' : z ∈ component X Y (n - 1) := by
    change z ∈ A.deg (n - 1 - (X.shift - Y.shift)) (X.shift - Y.shift)
    rwa [show n - 1 - (X.shift - Y.shift) = n - (X.shift - Y.shift) - 1 by omega]
  let u := Y.shift.negOnePow
  let z' : component X Y (n - 1) := u⁻¹ • ⟨z, hz'⟩
  refine ⟨z', Subtype.ext ((homCochain_d_value X Y (by omega) z').trans ?_)⟩
  change u • A.d (u⁻¹ • z) = (x : A.V)
  have hm : A.d (u⁻¹ • z) = u⁻¹ • A.d z := by simp only [Units.smul_def, map_zsmul]
  rw [hm, smul_smul, mul_inv_cancel, one_smul, hdz]

/-- Under the heart's negative-Hom vanishing, the good connective truncation
is quasi-isomorphic to a complex supported strictly in degree zero
(X 4325–4327). -/
theorem connectiveHom_singleDegree (X Y : InternalTranslate C)
    (h : (C.Hom X.base Y.base).CohGE 0) :
    let T := (homCochain X Y).truncLE 0
    QuasiIso (T.πTruncGE 0) ∧
      (T.truncGE 0).IsStrictlyGE 0 ∧ (T.truncGE 0).IsStrictlyLE 0 := by
  let K := homCochain X Y
  let T := K.truncLE 0
  refine ⟨(T.quasiIso_πTruncGE_iff 0).mpr ?_, inferInstance, ?_⟩
  · apply (T.isGE_iff 0).mpr
    intro n hn
    have := K.quasiIsoAt_ιTruncLE 0 n hn.le
    exact (exactAt_iff_of_quasiIsoAt (K.ιTruncLE 0) n).mpr
      (homCochain_exactAt_of_cohGE X Y h hn)
  · apply ((T.truncGE 0).isStrictlyLE_iff 0).mpr
    intro n hn
    exact (T.isZero_of_isStrictlyLE 0 n hn).of_iso (T.truncGEXIso 0 n hn)

private def kellerComp {X Y Z : InternalTranslate C} (q p n : ℤ) (h : q + p = n) :
    component Y Z q →ₗ[k] component X Y p →ₗ[k] component X Z n :=
  let comp := C.compL X.base Y.base Z.base
  LinearMap.mk₂ k (fun g f => ⟨comp g f,
    C.compL_mem _ _ _ g.property f.property (by omega) (by omega)⟩)
    (fun g g' f => Subtype.ext (comp.map_add₂ g g' f))
    (fun a g f => Subtype.ext (comp.map_smul₂ a g f))
    (fun g f f' => Subtype.ext ((comp g).map_add f f'))
    (fun a g f => Subtype.ext ((comp g).map_smul a f))

private def kellerId (X : InternalTranslate C) : (homCochain X X).X 0 :=
  ⟨C.id X.base, by simpa only [component, sub_self] using C.id_deg X.base⟩

private theorem kellerComp_d {X Y Z : InternalTranslate C} {q p n : ℤ}
    (h : q + p = n) (g : component Y Z q) (f : component X Y p) :
    ((homCochain X Z).d n (n + 1)).hom (kellerComp q p n h g f) =
      kellerComp (q + 1) p (n + 1) (by omega) (((homCochain Y Z).d q (q + 1)).hom g) f +
        q.negOnePow • kellerComp q (p + 1) (n + 1) (by omega) g
          (((homCochain X Y).d p (p + 1)).hom f) := by
  rw [homCochain_d, homCochain_d, homCochain_d]
  apply Subtype.ext
  change Z.shift.negOnePow • (C.Hom X.base Z.base).d (C.compL X.base Y.base Z.base g f) =
    C.compL X.base Y.base Z.base (Z.shift.negOnePow • (C.Hom Y.base Z.base).d g) f +
      q.negOnePow • C.compL X.base Y.base Z.base g (Y.shift.negOnePow • (C.Hom X.base Y.base).d f)
  have hsg : (C.Hom Y.base Z.base).sgn g =
      (q - (Y.shift - Z.shift)).negOnePow • (g : (C.Hom Y.base Z.base).V) :=
    (C.Hom Y.base Z.base).sgn_deg _ _ _ g.property
  have hg (x : (C.Hom Y.base Z.base).V) (y : (C.Hom X.base Y.base).V) (u : ℤˣ) :
      C.compL X.base Y.base Z.base (u • x) y = u • C.compL X.base Y.base Z.base x y := by
    rw [Units.smul_def, Units.smul_def]
    exact map_zsmul ((C.compL X.base Y.base Z.base).flip y) (u : ℤ) x
  have hf (x : (C.Hom X.base Y.base).V) (u : ℤˣ) :
      C.compL X.base Y.base Z.base g (u • x) = u • C.compL X.base Y.base Z.base g x := by
    rw [Units.smul_def, Units.smul_def, map_zsmul]
  have hs : Z.shift.negOnePow * (q - (Y.shift - Z.shift)).negOnePow =
      q.negOnePow * Y.shift.negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨Z.shift - Y.shift, by ring⟩
  rw [C.d_compL, hsg, smul_add, hg, hg, hf, smul_smul, smul_smul, hs]

/-- The perverse Hom data, with the Koszul conversion to the enriched factor
order provided by Tau Ceti (X 4325–4329). -/
def dgData (C : DGCat k) : DGCategoryData k (InternalTranslate C) :=
  DGCategoryData.ofKeller homCochain kellerComp kellerId kellerComp_d
    (fun {W X Y Z r q p _rq _qp _n} _ _ _ (g₃ : component Y Z r) (g₂ : component X Y q)
        (g₁ : component W X p) =>
      Subtype.ext (C.compL_assoc W.base X.base Y.base Z.base g₁ g₂ g₃))
    (fun {X Y q} (g : component X Y q) => Subtype.ext (C.compL_id X.base Y.base g))
    (fun {X Y p} (f : component X Y p) => Subtype.ext (C.id_compL X.base Y.base f))

instance : DGCategory k (InternalTranslate C) := (dgData C).toDGCategory

/-- Generator Homs of the translated dg model are the full cochain complexes
in the chosen quantum degree (X 2224–2228, 4325–4329). -/
theorem dgHomComplex_eq (X Y : InternalTranslate C) : dgHomComplex k X Y = homCochain X Y :=
  (dgData C).dgHomComplex_toDGCategory X Y

/-- A closed arrow of bidegree zero between equally translated geometric objects
defines a morphism of the dg homotopy category (F 3151–3153). -/
def homOfZeroCycle {a b : C.Obj} (u : (C.Hom a b).V) (du : (C.Hom a b).d u = 0)
    (hu : u ∈ (C.Hom a b).deg 0 0) (q : ℤ := 0) :
    DGHomotopyCategory.of k (⟨a, q⟩ : InternalTranslate C) ⟶
      DGHomotopyCategory.of k (⟨b, q⟩ : InternalTranslate C) :=
  let A : InternalTranslate C := ⟨a, q⟩
  let B : InternalTranslate C := ⟨b, q⟩
  let f : component A B 0 := ⟨u, by simpa [A, B, component] using hu⟩
  DGHomotopyCategory.homOf k (X := A) (Y := B) f ((mem_dgCycles k).mpr (by
    rw [(dgData C).dgDifferential_toDGCategory]
    change (((homCochain A B).d 0 (0 + 1)).hom f) = 0
    rw [homCochain_d]
    exact Subtype.ext ((congrArg (fun x => B.shift.negOnePow • x) du).trans (smul_zero _))))

/-- Equality of ordinary neutral cohomology classes survives every internal
translate. A homogeneous primitive of the difference must be multiplied by
the inverse shift sign (F 302–310, 3151–3153). -/
theorem homOfZeroCycle_congr {a b : C.Obj} {x y : (C.Hom a b).V}
    (hx : (C.Hom a b).d x = 0) (hy : (C.Hom a b).d y = 0)
    (hxd : x ∈ (C.Hom a b).deg 0 0) (hyd : y ∈ (C.Hom a b).deg 0 0)
    (he : (C.Hom a b).cls x hx = (C.Hom a b).cls y hy) (q : ℤ) :
    homOfZeroCycle x hx hxd q = homOfZeroCycle y hy hyd q :=
  let E := C.Hom a b
  let A : InternalTranslate C := ⟨a, q⟩
  let B : InternalTranslate C := ⟨b, q⟩
  have hb : ∃ z, E.d z = x - y := (Submodule.Quotient.eq _).mp he
  let ⟨z, hz⟩ := hb
  let ⟨l, hl, hdl⟩ := E.exists_primitive_of_mem_deg (Submodule.sub_mem _ hxd hyd) z hz
  let f : component A B (-1) := q.negOnePow⁻¹ • ⟨l, by simpa [component, A, B] using hl⟩
  (DGHomotopyCategory.homOf_eq_iff k _ _).2 ((mem_dgBoundaries k).2 ⟨f, by
    rw [(dgData C).dgDifferential_toDGCategory]
    exact Subtype.ext ((homCochain_d_value A B (n := -1) (m := 0) (by decide) f).trans
      (show q.negOnePow • E.d (q.negOnePow⁻¹ • l) = x - y from
        (congrArg (q.negOnePow • ·) (show E.d (q.negOnePow⁻¹ • l) = q.negOnePow⁻¹ • E.d l
          by simp only [Units.smul_def, map_zsmul])).trans
          (by rw [smul_smul, mul_inv_cancel, one_smul, hdl])))⟩)

/-- The translated ordinary identity represents the identity morphism
(F 302–310, 3151–3153). -/
theorem homOfZeroCycle_id (a : C.Obj) (q : ℤ) :
    homOfZeroCycle (C.id a) (C.id_closed a) (C.id_deg a) q = 𝟙 _ :=
  (DGHomotopyCategory.homOf_congr k _ _ (by
    rw [(dgData C).dgId_toDGCategory]; rfl)).trans
    (DGHomotopyCategory.homOf_dgId k _)

/-- Composition of translated neutral cycles is ordinary dg composition
with its original sign (F 302–310, 3151–3153). -/
theorem homOfZeroCycle_comp {a b c : C.Obj} (x : (C.Hom a b).V) (y : (C.Hom b c).V)
    (hx : (C.Hom a b).d x = 0) (hy : (C.Hom b c).d y = 0)
    (hxd : x ∈ (C.Hom a b).deg 0 0) (hyd : y ∈ (C.Hom b c).deg 0 0) (q : ℤ) :
    homOfZeroCycle x hx hxd q ≫ homOfZeroCycle y hy hyd q =
      homOfZeroCycle (C.compL a b c y x) (by simp [C.d_compL, hx, hy])
        (C.compL_mem _ _ _ hyd hxd (zero_add _) (zero_add _)) q :=
  DGHomotopyCategory.homOf_comp_eq_homOf_of_dgComp_eq k _ _ _ (by
    rw [(dgData C).dgComp_toDGCategory]
    exact Subtype.ext (by simp [dgData, DGCategoryData.ofKeller, kellerComp]; rfl))

private def mapObject (F : DGFunctor C D) (X : InternalTranslate C) : InternalTranslate D :=
  ⟨F.obj X.base, X.shift⟩

private def mapComponent (F : DGFunctor C D) {X Y : InternalTranslate C} (n : ℤ) :
    component X Y n →ₗ[k] component (mapObject F X) (mapObject F Y) n :=
  (F.map X.base Y.base).f.restrict fun _ hx => (F.map X.base Y.base).deg_le _ _ hx

/-- A strict bigraded dg functor gives a Tau Ceti dg functor on translated
objects, with the same maps on the prescribed Hom components (X 4316–4329). -/
def _root_.ExoticS4.DGCat.DGFunctor.perverseFunctor (F : DGFunctor C D) :
    EnrichedFunctor (CochainComplex (ModuleCat k) ℤ) (InternalTranslate C) (InternalTranslate D) :=
  EnrichedFunctor.ofDGMap (mapObject F) (fun {X Y} n => by
      change component X Y n →ₗ[k] component (mapObject F X) (mapObject F Y) n
      exact mapComponent F n)
    (fun {X Y} n (f : component X Y n) => by
      rw [(dgData C).dgDifferential_toDGCategory, (dgData D).dgDifferential_toDGCategory]
      change mapComponent F (n + 1) (((homCochain X Y).d n (n + 1)).hom f) =
        ((homCochain (mapObject F X) (mapObject F Y)).d n (n + 1)).hom (mapComponent F n f)
      rw [homCochain_d, homCochain_d]
      apply Subtype.ext
      change (F.map X.base Y.base).f (Y.shift.negOnePow • (C.Hom X.base Y.base).d f) =
        Y.shift.negOnePow • (D.Hom (F.obj X.base) (F.obj Y.base)).d ((F.map X.base Y.base).f f)
      rw [Units.smul_def, Units.smul_def, map_zsmul, (F.map X.base Y.base).comm_apply])
    (fun X => by
      rw [(dgData C).dgId_toDGCategory, (dgData D).dgId_toDGCategory]
      change mapComponent F 0 (kellerId X) = kellerId (mapObject F X)
      exact Subtype.ext (F.map_id X.base))
    (fun {X Y Z p q n} (f : component X Y p) (g : component Y Z q) hn => by
      rw [(dgData C).dgComp_toDGCategory, (dgData D).dgComp_toDGCategory]
      apply Subtype.ext
      change (F.map X.base Z.base).f ((p * q).negOnePow • C.compL X.base Y.base Z.base g f) =
        (p * q).negOnePow • D.compL (F.obj X.base) (F.obj Y.base) (F.obj Z.base)
          ((F.map Y.base Z.base).f g) ((F.map X.base Y.base).f f)
      rw [Units.smul_def, Units.smul_def, map_zsmul, C.compL_apply, F.map_comp]
      rfl)

/-- Mapping a neutral cycle in the translated homotopy category agrees with
the ordinary chain map at each common translate (F 3151–3158). -/
theorem _root_.ExoticS4.DGCat.DGFunctor.perverseFunctor_map_homOfZeroCycle_isIso
    (F : DGFunctor C D) {a b : C.Obj} (x : (C.Hom a b).V) (hx : (C.Hom a b).d x = 0)
    (hdeg : x ∈ (C.Hom a b).deg 0 0) (q : ℤ)
    (h : IsIso (homOfZeroCycle ((F.map a b).f x)
      (((F.map a b).comm_apply x).symm.trans (by rw [hx, map_zero]))
      ((F.map a b).deg_le _ _ hdeg) q)) :
    IsIso (F.perverseFunctor.mapDGHomotopyCategory.map (homOfZeroCycle x hx hdeg q)) := by
  unfold homOfZeroCycle at h ⊢
  erw [EnrichedFunctor.mapDGHomotopyCategory_map_homOf]
  refine (congrArg IsIso (DGHomotopyCategory.homOf_congr k _ _ ?_)).mpr h
  exact (EnrichedFunctor.dgMap_apply _ _).trans rfl

/-- The dg functor changes the underlying object and preserves its internal
translate (X 4325–4329). -/
theorem _root_.ExoticS4.DGCat.DGFunctor.perverseFunctor_obj (F : DGFunctor C D)
    (X : InternalTranslate C) : F.perverseFunctor.obj X = ⟨F.obj X.base, X.shift⟩ := by
  rfl

/-- A strict dg input extends to one-sided finite twisted complexes on the
perverse Hom model (X 4316–4324). -/
abbrev _root_.ExoticS4.DGCat.DGFunctor.perverseFiniteFunctor (F : DGFunctor C D) :=
  F.perverseFunctor.mapOneSided

end InternalTranslate

end ExoticS4.DGCat
