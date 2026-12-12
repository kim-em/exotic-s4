/-
Library assembly of the strict relative gluing dg category, relative composition, coefficient
associativity and units, relative & exterior Fubini coherence, collar-side sewing, strict monoidal
seam tensors, seam symmetry, annular three- and four-face gluing, two-cut hierarchy coherence,
mixed-trace Fubini & coherence, and glued/twisted cyclic Hom complexes
(Route S K.9, K.9c, K.10a, K.10b, K.11; Paper F §2.2–§2.5, §5.3, §5.9; Paper X §11–§12).
-/
module

public import ExoticS4.Lib.Strict.RelativeCategory
public import ExoticS4.Lib.Strict.RelativeComposition
public import ExoticS4.Lib.Strict.RelativeCoefficientAssoc
public import ExoticS4.Lib.Strict.RelativeUnit
public import ExoticS4.Lib.Strict.RelativeFubini
public import ExoticS4.Lib.Strict.RelativeFubiniExterior
public import ExoticS4.Lib.Strict.RelativeFubiniNaturality
public import ExoticS4.Lib.Strict.RelativeBankSewing
public import ExoticS4.Lib.Strict.MonoidalTensor
public import ExoticS4.Lib.Strict.SeamSymmetry
public import ExoticS4.Lib.Strict.AnnularFaceGluing
public import ExoticS4.Lib.Strict.TwoCutHierarchyCoherence
public import ExoticS4.Lib.Strict.MixedTraceCoherence
public import ExoticS4.Lib.Strict.MixedTraceFubini
public import ExoticS4.Lib.Strict.GluedHom

/-!
# Relative-Fubini Gluing, Seam-Symmetry, and Mixed-Trace Coherence Assembly

This library assembly combines fifteen strict relative-gluing, Fubini, monoidal seam-tensor,
annular-gluing, two-cut hierarchy, and mixed-trace modules of `ExoticS4/Lib/Strict/` into a
strict relative gluing dg-category interface:

1. **Section 1 — Relative DG-Category, Composition, Coefficient Associativity & Units**
   (`RelativeCategory`, `RelativeComposition`, `RelativeCoefficientAssoc`, `RelativeUnit`,
   `GluedHom`): functorial calculus of `RightFamily.whisker`, `LeftFamily.whisker`,
   `castCoefficient`, and `coefficientUnit`; unit, stacking, associativity, and triple
   length-zero insertion laws for `relTensorStack` and `relTensorComp`; cohomology-level
   composition laws for `DGBicat.relTensor`; and the bundled `RelativeGluingCategoryPackage`
   (including direct instantiation from `CollarModuleFamily` slices).
2. **Section 2 — Relative Fubini, Exterior Fubini, Naturality & Bank Sewing**
   (`RelativeFubini`, `RelativeFubiniExterior`, `RelativeFubiniNaturality`, `RelativeBankSewing`,
   `TwoCutHierarchyCoherence`): functorial calculus of `ofRightModuleHom`, `ofLeftModuleHom`,
   `relativeFubiniMapLeft`, and `relativeFubiniMapRight`; strict equivalence with
   `pushRelativeLeft` and `pushRelativeRight` along identity functors; forward and inverse
   `relativeFubini` and `exteriorFubini` isomorphisms, cohomology equivalences, exterior pre- and
   post-composition naturality, and 3-cut pentagons; `bankSewing` unit, composition, and
   across-coordinate laws and strict commutation with `pushRelTensor` along any `StrictBicatMap`;
   and the bundled `RelativeFubiniPackage` and `ExteriorFubiniBankPackage`.
3. **Section 3 — Monoidal Tensor, Seam Symmetry, Annular Face Gluing & Two-Cut Hierarchy
   Coherence** (`MonoidalTensor`, `SeamSymmetry`, `AnnularFaceGluing`,
   `TwoCutHierarchyCoherence`): categorical laws, naturality, Mac Lane pentagon, and braiding
   hexagon for `StrictMonoidalMap`; involutivity of `middleFourFunctor`, `Bimodule.boxtimesBraid`,
   and `Trace.swapSeams` with cohomology equivalences; collar-module restriction/trace-pushforward
   coherence; complete five-interchange symmetry groupoid for `AnnularFaceGluing.pants` and
   `fourHoled` (including half-turn conjugation of inner-front and outer-back swaps and
   bank-sewing compatibility); and the bundled `AnnularFaceGluingPackage`.
4. **Section 4 — Mixed-Trace Coherence, Mixed-Trace Fubini & Glued Hom Package**
   (`MixedTraceCoherence`, `MixedTraceFubini`, `GluedHom`, `SeamSymmetry`,
   `TwoCutHierarchyCoherence`): `SeamTwist` algebra, `StrictBicatMap` promotion, strict
   isomorphism between `twistedTraceHom` at `SeamTwist.identity` and ordinary `traceHom`
   matching `twistedTraceInsert` and `traceInsert`; forward/inverse `reassociateRelative`
   isomorphisms, naturality, cohomology equivalences, 4-bimodule pentagons, `tailMap_prepend`
   and `shuffle_stack_natural` coherence, inverse `swapSeams` mixed prism, three-cuff
   `contractOrbit_reassociate` cohomology commutation; and the bundled `MixedTraceGluingPackage`
   and `TwistedOrbitTracePackage`.
5. **Section 5 — Combined Relative-Fubini Gluing Assembly**: bundled interfaces
   `StrictRelativeGluingMaster` and `AnnularTwoCutCoherenceMaster` together with seven combined
   theorems for strict relative gluing, Fubini coherence, annular seam-interchange symmetry,
   mixed-trace pentagon/prism coherence, three-cuff orbit contraction, and field-level
   quasi-isomorphism descent across fifteen modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.RelativeFubiniGluingAssembly

/-! ## 1. Relative DG-Category, Composition, Coefficient Associativity & Units -/

section RelativeCategoryPackage

open DGCat GComplex TensorProduct Strict.DGBicat Strict.TwoCut

variable {k : Type} [CommRing k]

/-! ### Functorial calculus of `whisker`, `castCoefficient`, and `coefficientUnit` -/

/-- Whiskering a right-family identity morphism by a fixed band `a` gives the identity
morphism on `x · a`. -/
theorem rightFamily_whisker_id {A : DGBicat k} (R : A.RightFamily) {p q : A.Conf}
    (x : (R.Cat p).Obj) (a : (A.Cat p q).Obj) :
    (R.whisker x x a).f ((R.Cat p).id x) = (R.Cat q).id ((R.act p q).obj (x, a)) :=
  (R.act p q).map_id (x, a)

/-- Whiskering a composite of right-family morphisms by a fixed band `a` equals the composite
of the whiskered morphisms (no Koszul sign since `id a` has degree `0`). -/
theorem rightFamily_whisker_comp {A : DGBicat k} (R : A.RightFamily) {p q : A.Conf}
    (x y z : (R.Cat p).Obj) (a : (A.Cat p q).Obj)
    (f : ((R.Cat p).Hom x y).V) (g : ((R.Cat p).Hom y z).V) :
    (R.whisker x z a).f ((R.Cat p).compL x y z g f) =
      (R.Cat q).compL ((R.act p q).obj (x, a)) ((R.act p q).obj (y, a))
        ((R.act p q).obj (z, a)) ((R.whisker y z a).f g) ((R.whisker x y a).f f) := by
  let F := (R.act p q).compFunctor (inrFunctor (R.Cat p) (A.Cat p q) a)
  exact F.map_comp x y z f g

/-- Whiskering a left-family identity morphism by a fixed band `a` gives the identity
morphism on `a · x`. -/
theorem leftFamily_whisker_id {A : DGBicat k} (L : A.LeftFamily) {p q : A.Conf}
    (a : (A.Cat p q).Obj) (x : (L.Cat q).Obj) :
    (L.whisker a x x).f ((L.Cat q).id x) = (L.Cat p).id ((L.act p q).obj (a, x)) :=
  (L.act p q).map_id (a, x)

/-- Whiskering a composite of left-family morphisms by a fixed band `a` equals the composite
of the whiskered morphisms. -/
theorem leftFamily_whisker_comp {A : DGBicat k} (L : A.LeftFamily) {p q : A.Conf}
    (a : (A.Cat p q).Obj) (x y z : (L.Cat q).Obj)
    (f : ((L.Cat q).Hom x y).V) (g : ((L.Cat q).Hom y z).V) :
    (L.whisker a x z).f ((L.Cat q).compL x y z g f) =
      (L.Cat p).compL ((L.act p q).obj (a, x)) ((L.act p q).obj (a, y))
        ((L.act p q).obj (a, z)) ((L.whisker a y z).f g) ((L.whisker a x y).f f) := by
  let F := (L.act p q).compFunctor (inlFunctor (A.Cat p q) (L.Cat q) a)
  exact F.map_comp x y z f g

/-- Transport of a right coefficient along `rfl` is the identity chain map. -/
@[simp] theorem rightFamily_castCoefficient_refl {A : DGBicat k} (R : A.RightFamily)
    {p q : A.Conf} (x : (R.Cat p).Obj) (y : (R.Cat q).Obj) (a : (A.Cat p q).Obj) :
    R.castCoefficient x y (rfl : a = a) = GComplex.Hom.id ((R.homModule x y).obj a) := rfl

/-- Transport of a right coefficient respects composition of band equalities. -/
theorem rightFamily_castCoefficient_comp {A : DGBicat k} (R : A.RightFamily)
    {p q : A.Conf} (x : (R.Cat p).Obj) (y : (R.Cat q).Obj)
    {a b c : (A.Cat p q).Obj} (hab : a = b) (hbc : b = c) :
    (R.castCoefficient x y hbc).comp (R.castCoefficient x y hab) =
      R.castCoefficient x y (hab.trans hbc) := by
  subst hab; subst hbc; rfl

/-- Transport of a right coefficient along `e` and then `e.symm` is the identity chain map. -/
@[simp] theorem rightFamily_castCoefficient_cancel {A : DGBicat k} (R : A.RightFamily)
    {p q : A.Conf} (x : (R.Cat p).Obj) (y : (R.Cat q).Obj)
    {a b : (A.Cat p q).Obj} (e : a = b) :
    (R.castCoefficient x y e.symm).comp (R.castCoefficient x y e) =
      GComplex.Hom.id ((R.homModule x y).obj a) := by
  subst e; rfl

/-- Transport of a left coefficient along `rfl` is the identity chain map. -/
@[simp] theorem leftFamily_castCoefficient_refl {A : DGBicat k} (L : A.LeftFamily)
    {p q : A.Conf} (x : (L.Cat p).Obj) (y : (L.Cat q).Obj) (a : (A.Cat p q).Obj) :
    L.castCoefficient x y (rfl : a = a) = GComplex.Hom.id ((L.homModule x y).obj a) := rfl

/-- Transport of a left coefficient respects composition of band equalities. -/
theorem leftFamily_castCoefficient_comp {A : DGBicat k} (L : A.LeftFamily)
    {p q : A.Conf} (x : (L.Cat p).Obj) (y : (L.Cat q).Obj)
    {a b c : (A.Cat p q).Obj} (hab : a = b) (hbc : b = c) :
    (L.castCoefficient x y hbc).comp (L.castCoefficient x y hab) =
      L.castCoefficient x y (hab.trans hbc) := by
  subst hab; subst hbc; rfl

/-- Transport of a left coefficient along `e` and then `e.symm` is the identity chain map. -/
@[simp] theorem leftFamily_castCoefficient_cancel {A : DGBicat k} (L : A.LeftFamily)
    {p q : A.Conf} (x : (L.Cat p).Obj) (y : (L.Cat q).Obj)
    {a b : (A.Cat p q).Obj} (e : a = b) :
    (L.castCoefficient x y e.symm).comp (L.castCoefficient x y e) =
      GComplex.Hom.id ((L.homModule x y).obj a) := by
  subst e; rfl

/-- The right-family coefficient unit has bidegree `(0, 0)`. -/
theorem rightFamily_coefficientUnit_mem {A : DGBicat k} (R : A.RightFamily) {p : A.Conf}
    (x : (R.Cat p).Obj) :
    R.coefficientUnit x ∈ ((R.homModule x x).obj (A.idObj p)).deg 0 0 :=
  ((R.Cat p).castHom (R.act_id x).symm rfl).deg_le 0 0 ((R.Cat p).id_deg x)

/-- The right-family coefficient unit is closed under the differential. -/
theorem rightFamily_coefficientUnit_closed {A : DGBicat k} (R : A.RightFamily) {p : A.Conf}
    (x : (R.Cat p).Obj) :
    ((R.homModule x x).obj (A.idObj p)).d (R.coefficientUnit x) = 0 := by
  let e := (R.Cat p).castHom (R.act_id x).symm (rfl : x = x)
  exact (e.comm_apply ((R.Cat p).id x)).symm.trans
    ((congrArg e.f ((R.Cat p).id_closed x)).trans (map_zero e.f))

/-- The left-family coefficient unit has bidegree `(0, 0)`. -/
theorem leftFamily_coefficientUnit_mem {A : DGBicat k} (L : A.LeftFamily) {p : A.Conf}
    (x : (L.Cat p).Obj) :
    L.coefficientUnit x ∈ ((L.homModule x x).obj (A.idObj p)).deg 0 0 :=
  ((L.Cat p).castHom rfl (L.id_act x).symm).deg_le 0 0 ((L.Cat p).id_deg x)

/-- The left-family coefficient unit is closed under the differential. -/
theorem leftFamily_coefficientUnit_closed {A : DGBicat k} (L : A.LeftFamily) {p : A.Conf}
    (x : (L.Cat p).Obj) :
    ((L.homModule x x).obj (A.idObj p)).d (L.coefficientUnit x) = 0 := by
  let e := (L.Cat p).castHom (rfl : x = x) (L.id_act x).symm
  exact (e.comm_apply ((L.Cat p).id x)).symm.trans
    ((congrArg e.f ((L.Cat p).id_closed x)).trans (map_zero e.f))

/-- Composing the right coefficient unit with itself recovers the coefficient unit after
transporting along `A.id_mul (A.idObj p)`. -/
theorem rightFamily_composeCoeff_unit_unit {A : DGBicat k} (R : A.RightFamily) {p : A.Conf}
    (x : (R.Cat p).Obj) :
    (R.castCoefficient x x (A.id_mul (A.idObj p))).f
      ((R.composeCoefficients x x x (A.idObj p) (A.idObj p)).f
        (R.coefficientUnit x ⊗ₜ[k] R.coefficientUnit x)) =
      R.coefficientUnit x :=
  R.composeCoeff_unitLeft x x (A.idObj p) (R.coefficientUnit x)

/-- Composing the left coefficient unit with itself recovers the coefficient unit after
transporting along `A.id_mul (A.idObj p)`. -/
theorem leftFamily_composeCoeff_unit_unit {A : DGBicat k} (L : A.LeftFamily) {p : A.Conf}
    (x : (L.Cat p).Obj) :
    (L.castCoefficient x x (A.id_mul (A.idObj p))).f
      ((L.composeCoefficients x x x (A.idObj p) (A.idObj p)).f
        (L.coefficientUnit x ⊗ₜ[k] L.coefficientUnit x)) =
      L.coefficientUnit x :=
  L.composeCoeff_unitLeft x x (A.idObj p) (L.coefficientUnit x)

/-- `relTensorUnit` is expressed directly in terms of `RightFamily.coefficientUnit` and
`LeftFamily.coefficientUnit` via `relTensorInsert`. -/
theorem relTensorUnit_eq_insert_coeffUnits {A : DGBicat k}
    (R : A.RightFamily) (L : A.LeftFamily) (x : RelTensorObj R L) :
    relTensorUnit R L x =
      (relTensorInsert R L x x (A.idObj x.1)).f
        (R.coefficientUnit x.2.1 ⊗ₜ[k] L.coefficientUnit x.2.2) := rfl

/-! ### Stacking, insertion, associativity, and cohomology calculus of `relTensor` -/

/-- Transporting the seam band of `relTensorInsert` along `e : a = b` acts by
`castCoefficient` on both right and left coefficients. -/
theorem relTensorInsert_castCoefficient {A : DGBicat k}
    (R : A.RightFamily) (L : A.LeftFamily) (x y : RelTensorObj R L)
    {a b : (A.Cat x.1 y.1).Obj} (e : a = b)
    (m : ((R.homModule x.2.1 y.2.1).obj a).V)
    (u : ((L.homModule x.2.2 y.2.2).obj a).V) :
    (relTensorInsert R L x y a).f (m ⊗ₜ[k] u) =
      (relTensorInsert R L x y b).f
        ((R.castCoefficient x.2.1 y.2.1 e).f m ⊗ₜ[k]
          (L.castCoefficient x.2.2 y.2.2 e).f u) := by
  subst e; rfl

/-- Left unit law for `relTensorStack` (earlier arrow is `relTensorUnit`). -/
theorem relTensorStack_unitLeft {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj R L) (u : (relTensorHom R L x y).V) :
    (relTensorStack R L x x y).f (relTensorUnit R L x ⊗ₜ[k] u) = u := by
  let U := relTensorHom R L x x
  let V := relTensorHom R L x y
  let l := (relTensorStack R L x x y).f ∘ₗ TensorProduct.mk k U.V V.V (relTensorUnit R L x)
  suffices h : l = LinearMap.id from LinearMap.congr_fun h u
  refine V.hom_ext fun hv qv v hv_mem => ?_
  have hc := relTensorComp_unitEarlier R L x y v
  change (relTensorStack R L x x y).f (GComplex.koszul V U (v ⊗ₜ[k] relTensorUnit R L x)) = v at hc
  rw [GComplex.koszul_tmul V U hv_mem (relTensorUnit_mem R L x), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul] at hc
  exact hc

/-- Right unit law for `relTensorStack` (later arrow is `relTensorUnit`). -/
theorem relTensorStack_unitRight {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj R L) (u : (relTensorHom R L x y).V) :
    (relTensorStack R L x y y).f (u ⊗ₜ[k] relTensorUnit R L y) = u := by
  let U := relTensorHom R L x y
  let V := relTensorHom R L y y
  let l := (relTensorStack R L x y y).f ∘ₗ (TensorProduct.mk k U.V V.V).flip (relTensorUnit R L y)
  suffices h : l = LinearMap.id from LinearMap.congr_fun h u
  refine U.hom_ext fun hu qu v hu_mem => ?_
  have hc := relTensorComp_unitLater R L x y v
  change (relTensorStack R L x y y).f (GComplex.koszul V U (relTensorUnit R L y ⊗ₜ[k] v)) = v at hc
  rw [GComplex.koszul_tmul V U (relTensorUnit_mem R L y) hu_mem, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_smul] at hc
  exact hc

/-- Length-zero formula for horizontal stacking `relTensorStack`: the Koszul sign comes solely
from crossing the first left-coefficient `u` past the second right-coefficient `n`. -/
theorem relTensorStack_insert {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z : RelTensorObj R L) (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    {m : ((R.homModule x.2.1 y.2.1).obj a).V} {u : ((L.homModule x.2.2 y.2.2).obj a).V}
    {n : ((R.homModule y.2.1 z.2.1).obj b).V} {v : ((L.homModule y.2.2 z.2.2).obj b).V}
    {hu qu hn qn : ℤ}
    (hu_mem : u ∈ ((L.homModule x.2.2 y.2.2).obj a).deg hu qu)
    (hn_mem : n ∈ ((R.homModule y.2.1 z.2.1).obj b).deg hn qn) :
    (relTensorStack R L x y z).f ((relTensorInsert R L x y a).f (m ⊗ₜ[k] u) ⊗ₜ[k]
        (relTensorInsert R L y z b).f (n ⊗ₜ[k] v)) =
      (Int.negOnePow (hu * hn) : ℤ) •
        (relTensorInsert R L x z (A.mulObj a b)).f
          ((R.composeCoefficients x.2.1 y.2.1 z.2.1 a b).f (m ⊗ₜ[k] n) ⊗ₜ[k]
            (L.composeCoefficients x.2.2 y.2.2 z.2.2 a b).f (u ⊗ₜ[k] v)) := by
  let S := barTensorShuffle (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
    (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2)
  let φ := R.composeModule x.2.1 y.2.1 z.2.1
  let ψ := L.composeModule x.2.2 y.2.2 z.2.2
  let F := (A.hcomp x.1 y.1 z.1).pushBarTensor φ ψ
  change F.f (S.f ((relTensorInsert R L x y a).f (m ⊗ₜ[k] u) ⊗ₜ[k]
    (relTensorInsert R L y z b).f (n ⊗ₜ[k] v))) = _
  have hS := barTensorShuffle_pair (R.homModule x.2.1 y.2.1) (R.homModule y.2.1 z.2.1)
    (L.homModule x.2.2 y.2.2) (L.homModule y.2.2 z.2.2) a b m v hu_mem hn_mem
  refine (congrArg F.f hS).trans ?_
  rw [map_zsmul]
  exact congrArg ((Int.negOnePow (hu * hn) : ℤ) • ·)
    ((A.hcomp x.1 y.1 z.1).pushBarTensor_pair φ ψ (a, b) (m ⊗ₜ[k] n) (u ⊗ₜ[k] v))

/-- Associativity of horizontal relative stacking `relTensorStack` on all bar chains, derived
from `relTensorComp_assoc` and Koszul symmetry. -/
theorem relTensorStack_assoc {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z w : RelTensorObj R L)
    (u : (relTensorHom R L x y).V) (v : (relTensorHom R L y z).V)
    (t : (relTensorHom R L z w).V) :
    (relTensorStack R L x z w).f ((relTensorStack R L x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
      (relTensorStack R L x y w).f (u ⊗ₜ[k] (relTensorStack R L y z w).f (v ⊗ₜ[k] t)) := by
  let U := relTensorHom R L x y
  let V := relTensorHom R L y z
  let W := relTensorHom R L z w
  let lhs := (relTensorStack R L x z w).f ∘ₗ
    TensorProduct.map (relTensorStack R L x y z).f (LinearMap.id : W.V →ₗ[k] W.V)
  let rhs := (relTensorStack R L x y w).f ∘ₗ
    TensorProduct.map (LinearMap.id : U.V →ₗ[k] U.V) (relTensorStack R L y z w).f ∘ₗ
    (GComplex.tensorAssoc U V W).f
  suffices h : lhs = rhs from LinearMap.congr_fun h ((u ⊗ₜ[k] v) ⊗ₜ[k] t)
  refine GComplex.tensor_hom_ext₃ U V W fun hu qu hv qv ht qt u' v' t' hu_m hv_m ht_m => ?_
  have hcomp := relTensorComp_assoc R L x y z w u' v' t'
  have htv_m : (relTensorComp R L y z w).f (t' ⊗ₜ[k] v') ∈
      (relTensorHom R L y w).deg (ht + hv) (qt + qv) :=
    (relTensorComp R L y z w).deg_le _ _ (tmul_mem_tensorDeg _ _ ht_m hv_m rfl rfl)
  have hvu_m : (relTensorComp R L x y z).f (v' ⊗ₜ[k] u') ∈
      (relTensorHom R L x z).deg (hv + hu) (qv + qu) :=
    (relTensorComp R L x y z).deg_le _ _ (tmul_mem_tensorDeg _ _ hv_m hu_m rfl rfl)
  have h1 : (relTensorComp R L y z w).f (t' ⊗ₜ[k] v') =
      (Int.negOnePow (ht * hv) : ℤ) • (relTensorStack R L y z w).f (v' ⊗ₜ[k] t') := by
    change (relTensorStack R L y z w).f (GComplex.koszul W V (t' ⊗ₜ[k] v')) = _
    rw [GComplex.koszul_tmul W V ht_m hv_m, map_zsmul]
  have h2 : (relTensorComp R L x y z).f (v' ⊗ₜ[k] u') =
      (Int.negOnePow (hv * hu) : ℤ) • (relTensorStack R L x y z).f (u' ⊗ₜ[k] v') := by
    change (relTensorStack R L x y z).f (GComplex.koszul V U (v' ⊗ₜ[k] u')) = _
    rw [GComplex.koszul_tmul V U hv_m hu_m, map_zsmul]
  have hL : (relTensorComp R L x y w).f ((relTensorComp R L y z w).f (t' ⊗ₜ[k] v') ⊗ₜ[k] u') =
      (Int.negOnePow ((ht + hv) * hu + ht * hv) : ℤ) •
        (relTensorStack R L x y w).f (u' ⊗ₜ[k] (relTensorStack R L y z w).f (v' ⊗ₜ[k] t')) := by
    change (relTensorStack R L x y w).f
      (GComplex.koszul (relTensorHom R L y w) U
        ((relTensorComp R L y z w).f (t' ⊗ₜ[k] v') ⊗ₜ[k] u')) = _
    rw [GComplex.koszul_tmul _ _ htv_m hu_m, h1, BarShuffle.tmul_zsmul'', map_zsmul, map_zsmul,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hR : (relTensorComp R L x z w).f (t' ⊗ₜ[k] (relTensorComp R L x y z).f (v' ⊗ₜ[k] u')) =
      (Int.negOnePow (ht * (hv + hu) + hv * hu) : ℤ) •
        (relTensorStack R L x z w).f ((relTensorStack R L x y z).f (u' ⊗ₜ[k] v') ⊗ₜ[k] t') := by
    change (relTensorStack R L x z w).f
      (GComplex.koszul W (relTensorHom R L x z)
        (t' ⊗ₜ[k] (relTensorComp R L x y z).f (v' ⊗ₜ[k] u'))) = _
    rw [GComplex.koszul_tmul _ _ ht_m hvu_m, h2, BarShuffle.zsmul_tmul'', map_zsmul, map_zsmul,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [hL, hR] at hcomp
  have hexp : (ht + hv) * hu + ht * hv = ht * (hv + hu) + hv * hu := by ring
  rw [hexp] at hcomp
  have hcancel := congrArg ((Int.negOnePow (ht * (hv + hu) + hv * hu) : ℤ) • ·) hcomp.symm
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    BarShuffle.negOnePow_congr_even' _ 0 (ht * (hv + hu) + hv * hu) (by ring),
    Int.negOnePow_zero, Units.val_one, one_smul, one_smul] at hcancel
  exact hcancel

/-- Explicit triple length-zero stacking formula reconciling `relTensorStack_assoc` with
`RightFamily.composeCoefficients_assoc` and `LeftFamily.composeCoefficients_assoc`. -/
theorem relTensorStack_triple_insert {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z w : RelTensorObj R L)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj) (c : (A.Cat z.1 w.1).Obj)
    {m₁ : ((R.homModule x.2.1 y.2.1).obj a).V} {u₁ : ((L.homModule x.2.2 y.2.2).obj a).V}
    {m₂ : ((R.homModule y.2.1 z.2.1).obj b).V} {u₂ : ((L.homModule y.2.2 z.2.2).obj b).V}
    {m₃ : ((R.homModule z.2.1 w.2.1).obj c).V} {u₃ : ((L.homModule z.2.2 w.2.2).obj c).V}
    {hm₁ qm₁ hu₁ qu₁ hm₂ qm₂ hu₂ qu₂ hm₃ qm₃ hu₃ qu₃ : ℤ}
    (hm₁_m : m₁ ∈ ((R.homModule x.2.1 y.2.1).obj a).deg hm₁ qm₁)
    (hu₁_m : u₁ ∈ ((L.homModule x.2.2 y.2.2).obj a).deg hu₁ qu₁)
    (hm₂_m : m₂ ∈ ((R.homModule y.2.1 z.2.1).obj b).deg hm₂ qm₂)
    (hu₂_m : u₂ ∈ ((L.homModule y.2.2 z.2.2).obj b).deg hu₂ qu₂)
    (hm₃_m : m₃ ∈ ((R.homModule z.2.1 w.2.1).obj c).deg hm₃ qm₃)
    (hu₃_m : u₃ ∈ ((L.homModule z.2.2 w.2.2).obj c).deg hu₃ qu₃) :
    (relTensorStack R L x z w).f
        ((relTensorStack R L x y z).f
          ((relTensorInsert R L x y a).f (m₁ ⊗ₜ[k] u₁) ⊗ₜ[k]
            (relTensorInsert R L y z b).f (m₂ ⊗ₜ[k] u₂)) ⊗ₜ[k]
          (relTensorInsert R L z w c).f (m₃ ⊗ₜ[k] u₃)) =
      (Int.negOnePow (hu₁ * hm₂ + (hu₁ + hu₂) * hm₃) : ℤ) •
        (relTensorInsert R L x w (A.mulObj a (A.mulObj b c))).f
          ((R.composeCoefficients x.2.1 y.2.1 w.2.1 a (A.mulObj b c)).f
              (m₁ ⊗ₜ[k] (R.composeCoefficients y.2.1 z.2.1 w.2.1 b c).f (m₂ ⊗ₜ[k] m₃)) ⊗ₜ[k]
            (L.composeCoefficients x.2.2 y.2.2 w.2.2 a (A.mulObj b c)).f
              (u₁ ⊗ₜ[k] (L.composeCoefficients y.2.2 z.2.2 w.2.2 b c).f (u₂ ⊗ₜ[k] u₃))) := by
  have hu₁₂ : (L.composeCoefficients x.2.2 y.2.2 z.2.2 a b).f (u₁ ⊗ₜ[k] u₂) ∈
      ((L.homModule x.2.2 z.2.2).obj (A.mulObj a b)).deg (hu₁ + hu₂) (qu₁ + qu₂) :=
    (L.composeCoefficients x.2.2 y.2.2 z.2.2 a b).deg_le _ _
      (tmul_mem_tensorDeg _ _ hu₁_m hu₂_m rfl rfl)
  rw [relTensorStack_insert R L x y z a b hu₁_m hm₂_m, BarShuffle.zsmul_tmul'', map_zsmul,
    relTensorStack_insert R L x z w (A.mulObj a b) c hu₁₂ hm₃_m, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add,
    relTensorInsert_castCoefficient R L x w (A.mul_assoc a b c),
    R.composeCoefficients_assoc x.2.1 y.2.1 z.2.1 w.2.1 a b c hm₁_m hm₂_m hm₃_m,
    L.composeCoefficients_assoc x.2.2 y.2.2 z.2.2 w.2.2 a b c hu₁_m hu₂_m hu₃_m]

/-- Composing two closed cycles in `relTensorHom` produces a closed cycle. -/
theorem relTensorComp_closed {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z : RelTensorObj R L)
    {u : (relTensorHom R L x y).V} {v : (relTensorHom R L y z).V}
    (hu : (relTensorHom R L x y).d u = 0) (hv : (relTensorHom R L y z).d v = 0) :
    (relTensorHom R L x z).d ((relTensorComp R L x y z).f (v ⊗ₜ[k] u)) = 0 := by
  rw [← (relTensorComp R L x y z).comm_apply (v ⊗ₜ[k] u), GComplex.tensor_d_tmul, hv, hu,
    zero_tmul, tmul_zero, add_zero, map_zero]

/-- Bidegree additivity for relative gluing composition `relTensorComp`. -/
theorem relTensorComp_mem {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z : RelTensorObj R L)
    {u : (relTensorHom R L x y).V} {v : (relTensorHom R L y z).V}
    {hu qu hv qv : ℤ}
    (hu_m : u ∈ (relTensorHom R L x y).deg hu qu)
    (hv_m : v ∈ (relTensorHom R L y z).deg hv qv) :
    (relTensorComp R L x y z).f (v ⊗ₜ[k] u) ∈ (relTensorHom R L x z).deg (hv + hu) (qv + qu) :=
  (relTensorComp R L x y z).deg_le _ _ (tmul_mem_tensorDeg _ _ hv_m hu_m rfl rfl)

/-- The cohomology class of the relative identity unit `relTensorUnit R L x`. -/
def relTensorUnitClass {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x : RelTensorObj R L) : (relTensorHom R L x x).H :=
  (relTensorHom R L x x).cls (relTensorUnit R L x) (relTensorUnit_closed R L x)

/-- Cohomology-level multiplication induced by `relTensorComp` via `GComplex.Hom.mapH`. -/
def relTensorCompH {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y z : RelTensorObj R L) :
    ((relTensorHom R L y z).tensor (relTensorHom R L x y)).H →ₗ[k]
      (relTensorHom R L x z).H :=
  (relTensorComp R L x y z).mapH

/-- On cohomology, composing a cycle `u` with `relTensorUnit R L x` on the earlier side
recovers the cohomology class of `u`. -/
theorem relTensorCompH_unitEarlier {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj R L) (u : (relTensorHom R L x y).V)
    (hu : (relTensorHom R L x y).d u = 0) :
    relTensorCompH R L x x y
      (((relTensorHom R L x y).tensor (relTensorHom R L x x)).cls
        (u ⊗ₜ[k] relTensorUnit R L x) (by
          rw [GComplex.tensor_d_tmul, hu, relTensorUnit_closed R L x, zero_tmul, tmul_zero,
            add_zero])) =
      (relTensorHom R L x y).cls u hu := by
  change (relTensorHom R L x y).cls ((relTensorComp R L x x y).f (u ⊗ₜ[k] relTensorUnit R L x))
      _ = (relTensorHom R L x y).cls u hu
  simp only [relTensorComp_unitEarlier R L x y u]

/-- On cohomology, composing a cycle `u` with `relTensorUnit R L y` on the later side
recovers the cohomology class of `u`. -/
theorem relTensorCompH_unitLater {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (x y : RelTensorObj R L) (u : (relTensorHom R L x y).V)
    (hu : (relTensorHom R L x y).d u = 0) :
    relTensorCompH R L x y y
      (((relTensorHom R L y y).tensor (relTensorHom R L x y)).cls
        (relTensorUnit R L y ⊗ₜ[k] u) (by
          rw [GComplex.tensor_d_tmul, relTensorUnit_closed R L y, hu, zero_tmul, tmul_zero,
            add_zero])) =
      (relTensorHom R L x y).cls u hu := by
  change (relTensorHom R L x y).cls ((relTensorComp R L x y y).f (relTensorUnit R L y ⊗ₜ[k] u))
      _ = (relTensorHom R L x y).cls u hu
  simp only [relTensorComp_unitLater R L x y u]

/-! ### Bundled Package #1: `RelativeGluingCategoryPackage` -/

/-- **Bundled Relative Gluing DG-Category Package**: unifies `RelativeCategory`,
`RelativeComposition`, `RelativeCoefficientAssoc`, `RelativeUnit`, and `GluedHom` into a single
interface for the strict relative tensor dg category `A.relTensor R L`. -/
structure RelativeGluingCategoryPackage (A : DGBicat k) where
  /-- Strict right module family on the negative side of the seam. -/
  right : A.RightFamily
  /-- Strict left module family on the positive side of the seam. -/
  left : A.LeftFamily

namespace RelativeGluingCategoryPackage

variable {A : DGBicat k}

/-- The assembled strict relative gluing dg category `R ⊗_A L`. -/
def cat (P : RelativeGluingCategoryPackage A) : DGCat k :=
  DGBicat.relTensor P.right P.left

/-- Length-zero insertion map at a seam band `a`. -/
def insert (P : RelativeGluingCategoryPackage A) (x y : P.cat.Obj)
    (a : (A.Cat x.1 y.1).Obj) :
    GComplex.Hom
      (((P.right.homModule x.2.1 y.2.1).obj a).tensor ((P.left.homModule x.2.2 y.2.2).obj a))
      (P.cat.Hom x y) :=
  relTensorInsert P.right P.left x y a

/-- Horizontal stacking chain map (earlier arrow first). -/
def stack (P : RelativeGluingCategoryPackage A) (x y z : P.cat.Obj) :
    GComplex.Hom ((P.cat.Hom x y).tensor (P.cat.Hom y z)) (P.cat.Hom x z) :=
  relTensorStack P.right P.left x y z

/-- Build a `RelativeGluingCategoryPackage` from the outgoing right slice of `M₁` and
incoming left slice of `M₂` along a shared collar bicategory `B`. -/
def ofCollarSlices {A₁ B C₁ : DGBicat k}
    (M₁ : CollarModuleFamily A₁ B) (M₂ : CollarModuleFamily B C₁)
    (p : A₁.Conf) (r : C₁.Conf) : RelativeGluingCategoryPackage B where
  right := M₁.rightSlice p
  left := M₂.leftSlice r

/-- Restrict a `RelativeGluingCategoryPackage` along any `StrictBicatMap F : A' → A`. -/
def restrict {A' : DGBicat k} (P : RelativeGluingCategoryPackage A)
    (F : StrictBicatMap A' A) : RelativeGluingCategoryPackage A' where
  right := restrictRightFamily P.right F
  left := restrictLeftFamily P.left F

/-- Strict dg functor pushing forward the restricted gluing category `(P.restrict F).cat` into
`P.cat`. -/
def pushFunctor {A' : DGBicat k} (P : RelativeGluingCategoryPackage A)
    (F : StrictBicatMap A' A) : DGFunctor (P.restrict F).cat P.cat :=
  pushRelTensor F P.right P.left

/-- Complete algebraic summary of the strict relative gluing dg-category laws (associativity,
left/right units, stacking associativity, and coefficient associativity/units) for `P`. -/
theorem laws (P : RelativeGluingCategoryPackage A) (x y z w : P.cat.Obj)
    (u : (P.cat.Hom x y).V) (v : (P.cat.Hom y z).V) (t : (P.cat.Hom z w).V) :
    ((P.cat.comp x y w).f ((P.cat.comp y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
        (P.cat.comp x z w).f (t ⊗ₜ[k] (P.cat.comp x y z).f (v ⊗ₜ[k] u))) ∧
      ((P.cat.comp x y y).f (P.cat.id y ⊗ₜ[k] u) = u) ∧
      ((P.cat.comp x x y).f (u ⊗ₜ[k] P.cat.id x) = u) ∧
      ((P.stack x z w).f ((P.stack x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
        (P.stack x y w).f (u ⊗ₜ[k] (P.stack y z w).f (v ⊗ₜ[k] t))) ∧
      ((P.stack x x y).f (P.cat.id x ⊗ₜ[k] u) = u) ∧
      ((P.stack x y y).f (u ⊗ₜ[k] P.cat.id y) = u) :=
  ⟨relTensorComp_assoc P.right P.left x y z w u v t,
    relTensorComp_unitLater P.right P.left x y u,
    relTensorComp_unitEarlier P.right P.left x y u,
    relTensorStack_assoc P.right P.left x y z w u v t,
    relTensorStack_unitLeft P.right P.left x y u,
    relTensorStack_unitRight P.right P.left x y u⟩

end RelativeGluingCategoryPackage

end RelativeCategoryPackage

/-! ## 2. Relative Fubini, Exterior Fubini, Naturality & Bank Sewing -/

section RelativeFubiniBankPackage

open DGCat GComplex TensorProduct Strict.Bimodule Strict.DGBicat Strict.TwoCut

variable {k : Type} [CommRing k]

/-! ### Functorial calculus of `ofRightModuleHom`, `ofLeftModuleHom`, and `relativeFubini` -/

/-- Identity morphism of a right dg module over `C`. -/
def rightModuleHomId {C : DGCat k} (R : C.RightModule) : R.Hom R where
  app a := GComplex.Hom.id (R.obj a)
  natural _ _ _ _ := rfl

/-- Composition of right dg-module morphisms over `C`. -/
def rightModuleHomComp {C : DGCat k} {R₁ R₂ R₃ : C.RightModule}
    (ψ : R₂.Hom R₃) (φ : R₁.Hom R₂) : R₁.Hom R₃ where
  app a := (ψ.app a).comp (φ.app a)
  natural a b f x := by
    change (ψ.app a).f ((φ.app a).f ((R₁.act a b).f (x ⊗ₜ[k] f))) = _
    rw [φ.natural a b f x, ψ.natural a b f ((φ.app b).f x)]
    rfl

/-- Identity morphism of a left dg module over `C`. -/
def leftModuleHomId {C : DGCat k} (L : C.LeftModule) : L.Hom L where
  app a := GComplex.Hom.id (L.obj a)
  natural _ _ _ _ := rfl

/-- Composition of left dg-module morphisms over `C`. -/
def leftModuleHomComp {C : DGCat k} {L₁ L₂ L₃ : C.LeftModule}
    (ψ : L₂.Hom L₃) (φ : L₁.Hom L₂) : L₁.Hom L₃ where
  app a := (ψ.app a).comp (φ.app a)
  natural a b f x := by
    change (ψ.app b).f ((φ.app b).f ((L₁.act a b).f (f ⊗ₜ[k] x))) = _
    rw [φ.natural a b f x, ψ.natural a b f ((φ.app a).f x)]
    rfl

/-- `ofRightModuleHom` preserves identity morphisms of right modules. -/
theorem ofRightModuleHom_id {C : DGCat k} (R : C.RightModule) :
    ofRightModuleHom (rightModuleHomId R) = Bimodule.Hom.id (ofRightModule R) := rfl

/-- `ofRightModuleHom` preserves composition of right-module morphisms. -/
theorem ofRightModuleHom_comp {C : DGCat k} {R₁ R₂ R₃ : C.RightModule}
    (ψ : R₂.Hom R₃) (φ : R₁.Hom R₂) :
    ofRightModuleHom (rightModuleHomComp ψ φ) =
      (ofRightModuleHom ψ).comp (ofRightModuleHom φ) := rfl

/-- `ofLeftModuleHom` preserves identity morphisms of left modules. -/
theorem ofLeftModuleHom_id {C : DGCat k} (L : C.LeftModule) :
    ofLeftModuleHom (leftModuleHomId L) = Bimodule.Hom.id (ofLeftModule L) := rfl

/-- `ofLeftModuleHom` preserves composition of left-module morphisms. -/
theorem ofLeftModuleHom_comp {C : DGCat k} {L₁ L₂ L₃ : C.LeftModule}
    (ψ : L₂.Hom L₃) (φ : L₁.Hom L₂) :
    ofLeftModuleHom (leftModuleHomComp ψ φ) =
      (ofLeftModuleHom ψ).comp (ofLeftModuleHom φ) := rfl

/-- `relativeFubini` and `relativeFubiniInv` are mutual chain-map inverses (`f ∘ f⁻¹ = id`). -/
@[simp] theorem relativeFubini_comp_inv {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    (relativeFubini R P L).comp (relativeFubiniInv R P L) =
      GComplex.Hom.id (barTensor (contractRight P R) L) :=
  GComplex.Hom.ext (LinearMap.ext (relativeFubini_invApply R P L))

/-- `relativeFubiniInv` and `relativeFubini` are mutual chain-map inverses (`f⁻¹ ∘ f = id`). -/
@[simp] theorem relativeFubiniInv_comp {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    (relativeFubiniInv R P L).comp (relativeFubini R P L) =
      GComplex.Hom.id (barTensor R (contractLeft L P)) :=
  GComplex.Hom.ext (LinearMap.ext (relativeFubini_applyInv R P L))

/-- `relativeFubini` is a strict chain bijection over any commutative ring `k`. -/
theorem relativeFubini_bijective {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    Function.Bijective (relativeFubini R P L).f :=
  ⟨Function.LeftInverse.injective (relativeFubini_applyInv R P L),
    Function.RightInverse.surjective (relativeFubini_invApply R P L)⟩

/-- `relativeFubiniInv` is a strict chain bijection over any commutative ring `k`. -/
theorem relativeFubiniInv_bijective {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    Function.Bijective (relativeFubiniInv R P L).f :=
  ⟨Function.LeftInverse.injective (relativeFubini_invApply R P L),
    Function.RightInverse.surjective (relativeFubini_applyInv R P L)⟩

/-- `relativeFubiniInv` is a quasi-isomorphism over any commutative ring `k`. -/
theorem relativeFubiniInv_quasiIso {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    (relativeFubiniInv R P L).QuasiIso :=
  (relativeFubiniInv R P L).quasiIso_of_bijective (relativeFubiniInv_bijective R P L)

/-- Explicit `k`-linear equivalence on total cohomology induced by `relativeFubini`. -/
def relativeFubiniEquivH {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule) :
    (barTensor R (contractLeft L P)).H ≃ₗ[k] (barTensor (contractRight P R) L).H :=
  LinearEquiv.ofBijective (relativeFubini R P L).mapH (relativeFubini_quasiIso R P L)

/-- The inverse of `relativeFubiniEquivH` is `(relativeFubiniInv R P L).mapH`. -/
theorem relativeFubiniEquivH_symm_apply {C D : DGCat k}
    (R : D.RightModule) (P : Bimodule C D) (L : C.LeftModule)
    (ξ : (barTensor (contractRight P R) L).H) :
    (relativeFubiniEquivH R P L).symm ξ = (relativeFubiniInv R P L).mapH ξ := by
  apply (relativeFubiniEquivH R P L).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.symm ?_
  change (relativeFubini R P L).mapH ((relativeFubiniInv R P L).mapH ξ) = ξ
  rw [← GComplex.Hom.mapH_comp, relativeFubini_comp_inv, GComplex.Hom.mapH_id]

/-- `relativeFubiniMapLeft` sends identity coefficient maps to the identity chain map. -/
theorem relativeFubiniMapLeft_id {C D : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (R : D.RightModule) :
    relativeFubiniMapLeft (leftModuleHomId L) (Bimodule.Hom.id P)
      (rightModuleHomId R) = GComplex.Hom.id (barTensor R (contractLeft L P)) := by
  unfold relativeFubiniMapLeft
  rw [ofLeftModuleHom_id, ofRightModuleHom_id, Bimodule.Hom.tensor_id, Bimodule.Hom.tensor_id]
  rfl

/-- `relativeFubiniMapRight` sends identity coefficient maps to the identity chain map. -/
theorem relativeFubiniMapRight_id {C D : DGCat k}
    (L : C.LeftModule) (P : Bimodule C D) (R : D.RightModule) :
    relativeFubiniMapRight (leftModuleHomId L) (Bimodule.Hom.id P)
      (rightModuleHomId R) = GComplex.Hom.id (barTensor (contractRight P R) L) := by
  unfold relativeFubiniMapRight
  rw [ofLeftModuleHom_id, ofRightModuleHom_id, Bimodule.Hom.tensor_id, Bimodule.Hom.tensor_id]
  rfl

/-- `relativeFubiniMapLeft` preserves composition of coefficient maps. -/
theorem relativeFubiniMapLeft_comp {C D : DGCat k}
    {L₁ L₂ L₃ : C.LeftModule} {P₁ P₂ P₃ : Bimodule C D} {R₁ R₂ R₃ : D.RightModule}
    (φ₂ : L₂.Hom L₃) (φ₁ : L₁.Hom L₂)
    (ψ₂ : Bimodule.Hom P₂ P₃) (ψ₁ : Bimodule.Hom P₁ P₂)
    (χ₂ : R₂.Hom R₃) (χ₁ : R₁.Hom R₂) :
    relativeFubiniMapLeft (leftModuleHomComp φ₂ φ₁) (ψ₂.comp ψ₁) (rightModuleHomComp χ₂ χ₁) =
      (relativeFubiniMapLeft φ₂ ψ₂ χ₂).comp (relativeFubiniMapLeft φ₁ ψ₁ χ₁) := by
  have h : ((ofLeftModuleHom (leftModuleHomComp φ₂ φ₁)).tensor (ψ₂.comp ψ₁)).tensor
        (ofRightModuleHom (rightModuleHomComp χ₂ χ₁)) =
      (((ofLeftModuleHom φ₂).tensor ψ₂).tensor (ofRightModuleHom χ₂)).comp
        (((ofLeftModuleHom φ₁).tensor ψ₁).tensor (ofRightModuleHom χ₁)) := by
    rw [ofLeftModuleHom_comp, ofRightModuleHom_comp,
      ← Bimodule.Hom.tensor_comp, ← Bimodule.Hom.tensor_comp]
  exact congrArg (fun f => f.app (scalarObj k) (scalarObj k)) h

/-- `relativeFubiniMapRight` preserves composition of coefficient maps. -/
theorem relativeFubiniMapRight_comp {C D : DGCat k}
    {L₁ L₂ L₃ : C.LeftModule} {P₁ P₂ P₃ : Bimodule C D} {R₁ R₂ R₃ : D.RightModule}
    (φ₂ : L₂.Hom L₃) (φ₁ : L₁.Hom L₂)
    (ψ₂ : Bimodule.Hom P₂ P₃) (ψ₁ : Bimodule.Hom P₁ P₂)
    (χ₂ : R₂.Hom R₃) (χ₁ : R₁.Hom R₂) :
    relativeFubiniMapRight (leftModuleHomComp φ₂ φ₁) (ψ₂.comp ψ₁) (rightModuleHomComp χ₂ χ₁) =
      (relativeFubiniMapRight φ₂ ψ₂ χ₂).comp (relativeFubiniMapRight φ₁ ψ₁ χ₁) := by
  have h : (ofLeftModuleHom (leftModuleHomComp φ₂ φ₁)).tensor
        ((ψ₂.comp ψ₁).tensor (ofRightModuleHom (rightModuleHomComp χ₂ χ₁))) =
      ((ofLeftModuleHom φ₂).tensor (ψ₂.tensor (ofRightModuleHom χ₂))).comp
        ((ofLeftModuleHom φ₁).tensor (ψ₁.tensor (ofRightModuleHom χ₁))) := by
    rw [ofLeftModuleHom_comp, ofRightModuleHom_comp,
      ← Bimodule.Hom.tensor_comp, ← Bimodule.Hom.tensor_comp]
  exact congrArg (fun f => f.app (scalarObj k) (scalarObj k)) h

/-- Naturality of `relativeFubiniEquivH` on cohomology in all three coefficients. -/
theorem relativeFubiniEquivH_natural {C D : DGCat k}
    {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}
    (φ : L.Hom L') (ψ : Bimodule.Hom P P') (χ : R.Hom R')
    (ξ : (barTensor R (contractLeft L P)).H) :
    relativeFubiniEquivH R' P' L' ((relativeFubiniMapLeft φ ψ χ).mapH ξ) =
      (relativeFubiniMapRight φ ψ χ).mapH (relativeFubiniEquivH R P L ξ) := by
  change (relativeFubini R' P' L').mapH ((relativeFubiniMapLeft φ ψ χ).mapH ξ) =
    (relativeFubiniMapRight φ ψ χ).mapH ((relativeFubini R P L).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, relativeFubini_natural φ ψ χ]

/-- Bridging `RelativeFubiniNaturality` to `TwoCutHierarchyCoherence`: on length-zero pairs,
`relativeFubiniMapLeft` agrees with `pushRelativeLeft` along identity seam functors. -/
theorem relativeFubiniMapLeft_pair {C D : DGCat k}
    {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}
    (φ : L.Hom L') (ψ : Bimodule.Hom P P') (χ : R.Hom R')
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (relativeFubiniMapLeft φ ψ χ).f
        ((barPair R (contractLeft L P) b).f (u ⊗ₜ[k] (barPair (P.right b) L a).f (v ⊗ₜ[k] w))) =
      (barPair R' (contractLeft L' P') b).f
        ((χ.app b).f u ⊗ₜ[k] (barPair (P'.right b) L' a).f ((ψ.app a b).f v ⊗ₜ[k] (φ.app a).f w)) :=
  by
  have h1 := Bimodule.Hom.tensor_word ((ofLeftModuleHom φ).tensor ψ) (ofRightModuleHom χ)
    (scalarObj k) (scalarObj k) 0 b u ((barPair (P.right b) L a).f (v ⊗ₜ[k] w))
  have h2 := Bimodule.Hom.tensor_word (ofLeftModuleHom φ) ψ (scalarObj k) b 0 a v w
  exact h1.trans (congrArg (fun z => (barPair R' (contractLeft L' P') b).f ((χ.app b).f u ⊗ₜ[k] z))
    h2)

/-- Length-zero pair formula for `relativeFubiniMapRight`, matching `pushRelativeRight_pair`. -/
theorem relativeFubiniMapRight_pair {C D : DGCat k}
    {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}
    (φ : L.Hom L') (ψ : Bimodule.Hom P P') (χ : R.Hom R')
    (a : C.Obj) (b : D.Obj) (u : (R.obj b).V) (v : (P.obj a b).V) (w : (L.obj a).V) :
    (relativeFubiniMapRight φ ψ χ).f
        ((barPair (contractRight P R) L a).f ((barPair R (P.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      (barPair (contractRight P' R') L' a).f
        ((barPair R' (P'.left a) b).f ((χ.app b).f u ⊗ₜ[k] (ψ.app a b).f v) ⊗ₜ[k] (φ.app a).f w) :=
  by
  have h1 := Bimodule.Hom.tensor_word (ofLeftModuleHom φ) (ψ.tensor (ofRightModuleHom χ))
    (scalarObj k) (scalarObj k) 0 a ((barPair R (P.left a) b).f (u ⊗ₜ[k] v)) w
  have h2 := Bimodule.Hom.tensor_word ψ (ofRightModuleHom χ) a (scalarObj k) 0 b u v
  exact h1.trans (congrArg (fun z => (barPair (contractRight P' R') L' a).f (z ⊗ₜ[k] (φ.app a).f w))
    h2)

/-- Direct bridge between `relativeFubini_push` and cohomology: pushforwards along arbitrary
seam functors `(F, G)` intertwine `relativeFubiniEquivH`. -/
theorem relativeFubiniEquivH_push {C C' D D' : DGCat k}
    (F : DGFunctor C C') (G : DGFunctor D D')
    {L : C.LeftModule} {L' : C'.LeftModule}
    {P : Bimodule C D} {P' : Bimodule C' D'}
    {R : D.RightModule} {R' : D'.RightModule}
    (φ : L.Hom (F.restrictLeft L'))
    (ψ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget G))
    (χ : R.Hom (G.restrictRight R'))
    (ξ : (barTensor R (contractLeft L P)).H) :
    relativeFubiniEquivH R' P' L' ((pushRelativeLeft F G φ ψ χ).mapH ξ) =
      (pushRelativeRight F G φ ψ χ).mapH (relativeFubiniEquivH R P L ξ) := by
  change (relativeFubini R' P' L').mapH ((pushRelativeLeft F G φ ψ χ).mapH ξ) =
    (pushRelativeRight F G φ ψ χ).mapH ((relativeFubini R P L).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, relativeFubini_push F G φ ψ χ]

/-! ### Exterior Fubini inverse, bijectivity, exterior actions, and pentagon -/

/-- Inverse of `exteriorFubini` retaining both exterior dg categories and their pre- and
post-composition actions (`RelativeFubiniExterior`). -/
def exteriorFubiniInv {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)) :
    Bimodule.Hom
      ((L.exteriorCoefficient y).tensor (P.tensor (R.exteriorCoefficient x)))
      (((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x)) :=
  Bimodule.associatorInvHom (L.exteriorCoefficient y) P (R.exteriorCoefficient x)

set_option maxHeartbeats 900000 in
-- Unfolding nested bar complexes compares their endpoint modules definitionally.
/-- The component of `exteriorFubiniInv` at exterior objects `(y', x')` is definitionally
`relativeFubiniInv`. -/
theorem exteriorFubiniInv_app {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj) :
    (exteriorFubiniInv L R y x P).app y' x' =
      relativeFubiniInv (R.homModule x x') P (L.homModule y' y) := rfl

/-- `exteriorFubini` and `exteriorFubiniInv` are mutually inverse strict bimodule maps. -/
@[simp] theorem exteriorFubini_comp_inv {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)) :
    (exteriorFubini L R y x P).comp (exteriorFubiniInv L R y x P) =
      Bimodule.Hom.id ((L.exteriorCoefficient y).tensor (P.tensor (R.exteriorCoefficient x))) :=
  Bimodule.associatorHom_inv (L.exteriorCoefficient y) P (R.exteriorCoefficient x)

/-- `exteriorFubiniInv` followed by `exteriorFubini` is the identity strict bimodule map. -/
@[simp] theorem exteriorFubiniInv_comp {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)) :
    (exteriorFubiniInv L R y x P).comp (exteriorFubini L R y x P) =
      Bimodule.Hom.id (((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x)) :=
  Bimodule.associatorInvHom_inv (L.exteriorCoefficient y) P (R.exteriorCoefficient x)

/-- Every exterior component of `exteriorFubini` is a strict chain bijection and hence a
quasi-isomorphism over any commutative ring `k`. -/
theorem exteriorFubini_app_bijective {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj) :
    Function.Bijective ((exteriorFubini L R y x P).app y' x').f := by
  rw [exteriorFubini_app]
  exact relativeFubini_bijective (R.homModule x x') P (L.homModule y' y)

/-- Every exterior component of `exteriorFubini` is a quasi-isomorphism over any ring `k`. -/
theorem exteriorFubini_app_quasiIso {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj) :
    ((exteriorFubini L R y x P).app y' x').QuasiIso := by
  rw [exteriorFubini_app]
  exact relativeFubini_quasiIso (R.homModule x x') P (L.homModule y' y)

/-- Naturality of `exteriorFubiniInv` in the middle bimodule coefficient `P`. -/
theorem exteriorFubiniInv_natural {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    {P P' : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)} (ψ : Bimodule.Hom P P') :
    (exteriorFubiniInv L R y x P').comp
        ((Bimodule.Hom.id (L.exteriorCoefficient y)).tensor
          (ψ.tensor (Bimodule.Hom.id (R.exteriorCoefficient x)))) =
      (((Bimodule.Hom.id (L.exteriorCoefficient y)).tensor ψ).tensor
          (Bimodule.Hom.id (R.exteriorCoefficient x))).comp
        (exteriorFubiniInv L R y x P) :=
  Bimodule.associatorInvHom_natural (Bimodule.Hom.id (L.exteriorCoefficient y)) ψ
    (Bimodule.Hom.id (R.exteriorCoefficient x))

/-- Compatibility of `exteriorFubini` with exterior precomposition in `L.Cat p₁` and
postcomposition in `R.Cat q₂` in every bidegree. -/
theorem exteriorFubini_exterior_actions {A : DGBicat k} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (y₁ y₂ : (L.Cat p₁).Obj) (x₁ x₂ : (R.Cat q₂).Obj)
    (f : ((L.Cat p₁).Hom y₁ y₂).V) (g : ((R.Cat q₂).Hom x₁ x₂).V)
    (u : ((((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x)).obj y₂ x₁).V) :
    (((exteriorFubini L R y x P).app y₁ x₁).f
        (((((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x)).right x₁).actR
          y₁ y₂ u f) =
      ((((L.exteriorCoefficient y).tensor (P.tensor (R.exteriorCoefficient x))).right x₁).actR
        y₁ y₂ (((exteriorFubini L R y x P).app y₂ x₁).f u) f)) ∧
    (((exteriorFubini L R y x P).app y₂ x₂).f
        (((((L.exteriorCoefficient y).tensor P).tensor (R.exteriorCoefficient x)).left y₂).actL
          x₁ x₂ g u) =
      ((((L.exteriorCoefficient y).tensor (P.tensor (R.exteriorCoefficient x))).left y₂).actL
        x₁ x₂ g (((exteriorFubini L R y x P).app y₂ x₁).f u))) :=
  ⟨(exteriorFubini L R y x P).natural_right y₁ y₂ x₁ u f,
    (exteriorFubini L R y x P).natural_left y₂ x₁ x₂ g u⟩

/-! ### Bank sewing algebra & strict commutation with `pushRelTensor` -/

/-- The right bank coefficient sends the identity morphism to `RightFamily.coefficientUnit`. -/
theorem rightFamily_bankCoefficient_id {A : DGBicat k} (R : A.RightFamily) {p : A.Conf}
    (x : (R.Cat p).Obj) :
    (R.bankCoefficient x x).f ((R.Cat p).id x) = R.coefficientUnit x := rfl

/-- The left bank coefficient sends the identity morphism to `LeftFamily.coefficientUnit`. -/
theorem leftFamily_bankCoefficient_id {A : DGBicat k} (L : A.LeftFamily) {p : A.Conf}
    (x : (L.Cat p).Obj) :
    (L.bankCoefficient x x).f ((L.Cat p).id x) = L.coefficientUnit x := rfl

/-- `bankSewingHom` maps the tensor of bank identities directly to `relTensorUnit`. -/
theorem bankSewingHom_id_tmul {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) (x : (R.Cat p).Obj × (L.Cat p).Obj) :
    (bankSewingHom R L p x x).f ((R.Cat p).id x.1 ⊗ₜ[k] (L.Cat p).id x.2) =
      relTensorUnit R L (bankSewingObj R L p x) :=
  (bankSewing R L p).map_id x

/-- `bankSewing.onTensor` at the identity band evaluates via `bankCoefficient` on both sides. -/
theorem bankSewing_onTensor_idBand {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) {x y : (R.Cat p).Obj × (L.Cat p).Obj}
    (f : ((R.Cat p).Hom x.1 y.1).V) (g : ((L.Cat p).Hom x.2 y.2).V) :
    (bankSewing R L p).onTensor (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g =
      (relTensorInsert R L (bankSewingObj R L p x) (bankSewingObj R L p y) (A.idObj p)).f
        ((R.bankCoefficient x.1 y.1).f f ⊗ₜ[k] (L.bankCoefficient x.2 y.2).f g) :=
  bankSewing_onTensor R L p rfl f g

/-- Signed interchange of a positive-bank arrow past a negative-bank composite under
`bankSewing` (combining `RelativeBankSewing` and `DGFunctor.onTensor_right_across`). -/
theorem bankSewing_right_across {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) {x₁ x₂ x₃ : (R.Cat p).Obj} {y₁ y₂ : (L.Cat p).Obj}
    (g : ((R.Cat p).Hom x₂ x₃).V) (f : ((R.Cat p).Hom x₁ x₂).V)
    {h : ((L.Cat p).Hom y₁ y₂).V} {hgf qgf hh qh hf qf : ℤ}
    (hf_mem : f ∈ ((R.Cat p).Hom x₁ x₂).deg hf qf)
    (hgf_mem : (R.Cat p).compL x₁ x₂ x₃ g f ∈ ((R.Cat p).Hom x₁ x₃).deg hgf qgf)
    (hh_mem : h ∈ ((L.Cat p).Hom y₁ y₂).deg hh qh) :
    (DGBicat.relTensor R L).compL
        ((bankSewing R L p).obj (x₁, y₁)) ((bankSewing R L p).obj (x₂, y₂))
        ((bankSewing R L p).obj (x₃, y₂))
        ((bankSewing R L p).onTensor (a := x₂) (b := x₃) (c := y₂) (d := y₂) g ((L.Cat p).id y₂))
        ((bankSewing R L p).onTensor (a := x₁) (b := x₂) (c := y₁) (d := y₂) f h) =
      (Int.negOnePow (hh * hgf) : ℤ) •
        (DGBicat.relTensor R L).compL
          ((bankSewing R L p).obj (x₁, y₁)) ((bankSewing R L p).obj (x₃, y₁))
          ((bankSewing R L p).obj (x₃, y₂))
          ((bankSewing R L p).onTensor (a := x₃) (b := x₃) (c := y₁) (d := y₂)
              ((R.Cat p).id x₃) h)
          ((bankSewing R L p).onTensor (a := x₁) (b := x₃) (c := y₁) (d := y₁)
              ((R.Cat p).compL x₁ x₂ x₃ g f) ((L.Cat p).id y₁)) :=
  DGFunctor.onTensor_right_across (bankSewing R L p) g f hf_mem hgf_mem hh_mem

/-- Signed interchange of a negative-bank arrow past a positive-bank composite under
`bankSewing` (combining `RelativeBankSewing` and `DGFunctor.onTensor_left_across`). -/
theorem bankSewing_left_across {A : DGBicat k} (R : A.RightFamily) (L : A.LeftFamily)
    (p : A.Conf) {x₁ x₂ : (R.Cat p).Obj} {y₁ y₂ y₃ : (L.Cat p).Obj}
    (g : ((L.Cat p).Hom y₂ y₃).V) (f : ((L.Cat p).Hom y₁ y₂).V)
    {h : ((R.Cat p).Hom x₁ x₂).V} {hgf qgf hh qh hg qg : ℤ}
    (hg_mem : g ∈ ((L.Cat p).Hom y₂ y₃).deg hg qg)
    (hgf_mem : (L.Cat p).compL y₁ y₂ y₃ g f ∈ ((L.Cat p).Hom y₁ y₃).deg hgf qgf)
    (hh_mem : h ∈ ((R.Cat p).Hom x₁ x₂).deg hh qh) :
    (DGBicat.relTensor R L).compL
        ((bankSewing R L p).obj (x₁, y₁)) ((bankSewing R L p).obj (x₁, y₂))
        ((bankSewing R L p).obj (x₂, y₃))
        ((bankSewing R L p).onTensor (a := x₁) (b := x₂) (c := y₂) (d := y₃) h g)
        ((bankSewing R L p).onTensor (a := x₁) (b := x₁) (c := y₁) (d := y₂)
            ((R.Cat p).id x₁) f) =
      (Int.negOnePow (hgf * hh) : ℤ) •
        (DGBicat.relTensor R L).compL
          ((bankSewing R L p).obj (x₁, y₁)) ((bankSewing R L p).obj (x₂, y₁))
          ((bankSewing R L p).obj (x₂, y₃))
          ((bankSewing R L p).onTensor (a := x₂) (b := x₂) (c := y₁) (d := y₃)
              ((R.Cat p).id x₂) ((L.Cat p).compL y₁ y₂ y₃ g f))
          ((bankSewing R L p).onTensor (a := x₁) (b := x₂) (c := y₁) (d := y₁)
              h ((L.Cat p).id y₁)) :=
  DGFunctor.onTensor_left_across (bankSewing R L p) g f hg_mem hgf_mem hh_mem

/-- **Cross-leaf Bank Sewing / Pushforward Commutation** (`RelativeBankSewing` ×
`TwoCutHierarchyCoherence`): for any `StrictBicatMap F : A → B`, pushing forward bank-sewn
morphisms along `pushRelTensor F` strictly equals sewing the banks directly in `B` at
profile `F.conf p`! -/
theorem pushRelTensor_comp_bankSewing {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily) (p : A.Conf) :
    (pushRelTensor F R L).compFunctor
        (bankSewing (restrictRightFamily R F) (restrictLeftFamily L F) p) =
      bankSewing R L (F.conf p) := by
  refine DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun x y u => ?_
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  let C := R.Cat (F.conf p)
  let D := L.Cat (F.conf p)
  let lhs := ((pushRelTensor F R L).compFunctor
    (bankSewing (restrictRightFamily R F) (restrictLeftFamily L F) p)).map (x₁, x₂) (y₁, y₂)
  let rhs := (bankSewing R L (F.conf p)).map (x₁, x₂) (y₁, y₂)
  suffices h : lhs.f = rhs.f from LinearMap.congr_fun h u
  refine TensorProduct.ext' fun f g => ?_
  let sx : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F) := ⟨p, x₁, x₂⟩
  let sy : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F) := ⟨p, y₁, y₂⟩
  change (pushRelTensorHom F R L sx sy).f
      ((bankSewing (restrictRightFamily R F) (restrictLeftFamily L F) p).onTensor
        (a := x₁) (b := y₁) (c := x₂) (d := y₂) f g) =
    (bankSewing R L (F.conf p)).onTensor (a := x₁) (b := y₁) (c := x₂) (d := y₂) f g
  rw [bankSewing_onTensor_idBand, pushRelTensorHom_insert F R L sx sy (A.idObj p),
    relTensorInsert_castCoefficient R L ⟨F.conf p, x₁, x₂⟩ ⟨F.conf p, y₁, y₂⟩ (F.mapIdObj p),
    bankSewing_onTensor_idBand]
  congr 1
  refine congrArg₂ (fun v w => v ⊗ₜ[k] w) ?_ ?_
  · let e₁ := congrArg (fun c => (R.act (F.conf p) (F.conf p)).obj (x₁, c)) (F.mapIdObj p)
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (C.castHom_comp (e₁.trans (R.act_id x₁)).symm e₁ rfl rfl)) f
  · let e₂ := congrArg (fun c => (L.act (F.conf p) (F.conf p)).obj (c, y₂)) (F.mapIdObj p)
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      (D.castHom_comp rfl rfl (e₂.trans (L.id_act y₂)).symm e₂)) g

/-- Pointwise form of `pushRelTensor_comp_bankSewing` on a pure tensor of bank arrows. -/
theorem pushRelTensorHom_bankSewing_onTensor {A B : DGBicat k} (F : StrictBicatMap A B)
    (R : B.RightFamily) (L : B.LeftFamily) (p : A.Conf)
    {x y : (R.Cat (F.conf p)).Obj × (L.Cat (F.conf p)).Obj}
    (f : ((R.Cat (F.conf p)).Hom x.1 y.1).V) (g : ((L.Cat (F.conf p)).Hom x.2 y.2).V) :
    (pushRelTensorHom F R L ⟨p, x⟩ ⟨p, y⟩).f
        ((bankSewing (restrictRightFamily R F) (restrictLeftFamily L F) p).onTensor
          (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g) =
      (bankSewing R L (F.conf p)).onTensor (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  let sx : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F) := ⟨p, x₁, x₂⟩
  let sy : RelTensorObj (restrictRightFamily R F) (restrictLeftFamily L F) := ⟨p, y₁, y₂⟩
  change (pushRelTensorHom F R L sx sy).f
      ((bankSewing (restrictRightFamily R F) (restrictLeftFamily L F) p).onTensor
        (a := x₁) (b := y₁) (c := x₂) (d := y₂) f g) =
    (bankSewing R L (F.conf p)).onTensor (a := x₁) (b := y₁) (c := x₂) (d := y₂) f g
  rw [bankSewing_onTensor_idBand, pushRelTensorHom_insert F R L sx sy (A.idObj p),
    relTensorInsert_castCoefficient R L ⟨F.conf p, x₁, x₂⟩ ⟨F.conf p, y₁, y₂⟩ (F.mapIdObj p),
    bankSewing_onTensor_idBand]
  congr 1
  refine congrArg₂ (fun v w => v ⊗ₜ[k] w) ?_ ?_
  · let e₁ := congrArg (fun c => (R.act (F.conf p) (F.conf p)).obj (x₁, c)) (F.mapIdObj p)
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((R.Cat (F.conf p)).castHom_comp (e₁.trans (R.act_id x₁)).symm e₁ rfl rfl)) f
  · let e₂ := congrArg (fun c => (L.act (F.conf p) (F.conf p)).obj (c, y₂)) (F.mapIdObj p)
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((L.Cat (F.conf p)).castHom_comp rfl rfl (e₂.trans (L.id_act y₂)).symm e₂)) g

/-! ### Bundled Packages #2 & #3: `RelativeFubiniPackage` & `ExteriorFubiniBankPackage` -/

/-- **Bundled Relative Fubini Package**: packages two relative cuts `(C, D)` with exterior
modules `L : C.LeftModule`, `R : D.RightModule` and middle bimodule `P : Bimodule C D`,
exposing forward/inverse Fubini maps, cohomology equivalences, naturality, pushforward
coherence, and length-zero formulas. -/
structure RelativeFubiniPackage (C D : DGCat k) where
  /-- Right module at the `D`-seam. -/
  right : D.RightModule
  /-- Middle bimodule connecting the `C`-seam and `D`-seam. -/
  middle : Bimodule C D
  /-- Left module at the `C`-seam. -/
  left : C.LeftModule

namespace RelativeFubiniPackage

variable {C D : DGCat k}

/-- Forward relative Fubini chain isomorphism. -/
def forward (F : RelativeFubiniPackage C D) :
    GComplex.Hom (barTensor F.right (contractLeft F.left F.middle))
      (barTensor (contractRight F.middle F.right) F.left) :=
  relativeFubini F.right F.middle F.left

/-- Inverse relative Fubini chain isomorphism. -/
def backward (F : RelativeFubiniPackage C D) :
    GComplex.Hom (barTensor (contractRight F.middle F.right) F.left)
      (barTensor F.right (contractLeft F.left F.middle)) :=
  relativeFubiniInv F.right F.middle F.left

/-- Induced `k`-linear equivalence on total cohomology. -/
def equivH (F : RelativeFubiniPackage C D) :
    (barTensor F.right (contractLeft F.left F.middle)).H ≃ₗ[k]
      (barTensor (contractRight F.middle F.right) F.left).H :=
  relativeFubiniEquivH F.right F.middle F.left

/-- Summary of isomorphism, quasi-isomorphism, and length-zero pair laws for `F`. -/
theorem laws (F : RelativeFubiniPackage C D) (a : C.Obj) (b : D.Obj)
    (u : (F.right.obj b).V) (v : (F.middle.obj a b).V) (w : (F.left.obj a).V) :
    (F.forward.comp F.backward = GComplex.Hom.id _) ∧
      (F.backward.comp F.forward = GComplex.Hom.id _) ∧
      F.forward.QuasiIso ∧
      F.backward.QuasiIso ∧
      (F.forward.f
          ((barPair F.right (contractLeft F.left F.middle) b).f
            (u ⊗ₜ[k] (barPair (F.middle.right b) F.left a).f (v ⊗ₜ[k] w))) =
        (barPair (contractRight F.middle F.right) F.left a).f
          ((barPair F.right (F.middle.left a) b).f (u ⊗ₜ[k] v) ⊗ₜ[k] w)) :=
  ⟨relativeFubini_comp_inv F.right F.middle F.left,
    relativeFubiniInv_comp F.right F.middle F.left,
    relativeFubini_quasiIso F.right F.middle F.left,
    relativeFubiniInv_quasiIso F.right F.middle F.left,
    relativeFubini_pair F.right F.middle F.left a b u v w⟩

/-- Over a field `K`, objectwise quasi-isomorphisms in all three coefficients induce
quasi-isomorphisms on both contracted sides and intertwine `equivH`. -/
theorem field_natural_quasiIso {K : Type} [Field K] {C D : DGCat K}
    (F₁ F₂ : RelativeFubiniPackage C D)
    (φ : F₁.left.Hom F₂.left) (ψ : Bimodule.Hom F₁.middle F₂.middle)
    (χ : F₁.right.Hom F₂.right)
    (hφ : ∀ a, (φ.app a).QuasiIso) (hψ : ∀ a b, (ψ.app a b).QuasiIso)
    (hχ : ∀ b, (χ.app b).QuasiIso) :
    (relativeFubiniMapLeft φ ψ χ).QuasiIso ∧
      (relativeFubiniMapRight φ ψ χ).QuasiIso ∧
      (F₂.forward.comp (relativeFubiniMapLeft φ ψ χ) =
        (relativeFubiniMapRight φ ψ χ).comp F₁.forward) :=
  ⟨relativeFubiniMapLeft_quasiIso φ ψ χ hφ hψ hχ,
    relativeFubiniMapRight_quasiIso φ ψ χ hφ hψ hχ,
    relativeFubini_natural φ ψ χ⟩

end RelativeFubiniPackage

/-- **Bundled Exterior Fubini & Bank-Sewing Package**: unifies `RelativeFubiniExterior`,
`RelativeBankSewing`, and `TwoCutHierarchyCoherence` for families `L, R` over `A : DGBicat k`
with a connecting middle bimodule `P`. -/
structure ExteriorFubiniBankPackage (A : DGBicat k) (p₁ q₁ p₂ q₂ : A.Conf) where
  /-- Left module family. -/
  left : A.LeftFamily
  /-- Right module family. -/
  right : A.RightFamily
  /-- Fixed target object of the left exterior coefficient. -/
  leftTarget : (left.Cat q₁).Obj
  /-- Fixed source object of the right exterior coefficient. -/
  rightSource : (right.Cat p₂).Obj
  /-- Middle bimodule between the two seam categories. -/
  middle : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)

namespace ExteriorFubiniBankPackage

variable {A : DGBicat k} {p₁ q₁ p₂ q₂ : A.Conf}

/-- Forward exterior Fubini bimodule isomorphism. -/
def forward (E : ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂) :
    Bimodule.Hom
      (((E.left.exteriorCoefficient E.leftTarget).tensor E.middle).tensor
        (E.right.exteriorCoefficient E.rightSource))
      ((E.left.exteriorCoefficient E.leftTarget).tensor
        (E.middle.tensor (E.right.exteriorCoefficient E.rightSource))) :=
  exteriorFubini E.left E.right E.leftTarget E.rightSource E.middle

/-- Inverse exterior Fubini bimodule isomorphism. -/
def backward (E : ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂) :
    Bimodule.Hom
      ((E.left.exteriorCoefficient E.leftTarget).tensor
        (E.middle.tensor (E.right.exteriorCoefficient E.rightSource)))
      (((E.left.exteriorCoefficient E.leftTarget).tensor E.middle).tensor
        (E.right.exteriorCoefficient E.rightSource)) :=
  exteriorFubiniInv E.left E.right E.leftTarget E.rightSource E.middle

/-- Extract the underlying `RelativeFubiniPackage` at exterior objects `(y', x')`. -/
def atExterior (E : ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂)
    (y' : (E.left.Cat p₁).Obj) (x' : (E.right.Cat q₂).Obj) :
    RelativeFubiniPackage (A.Cat p₁ q₁) (A.Cat p₂ q₂) where
  right := E.right.homModule E.rightSource x'
  middle := E.middle
  left := E.left.homModule y' E.leftTarget

/-- Bank sewing dg functor at any seam profile `p : A.Conf`. -/
def sewingAt (E : ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂) (p : A.Conf) :
    DGFunctor ((E.right.Cat p).tensor (E.left.Cat p)) (DGBicat.relTensor E.right E.left) :=
  bankSewing E.right E.left p

/-- Complete coherence summary uniting exterior Fubini isomorphism, component evaluation,
quasi-isomorphism, and bank sewing at profile `p`. -/
theorem coherence (E : ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂)
    (y' : (E.left.Cat p₁).Obj) (x' : (E.right.Cat q₂).Obj)
    (p : A.Conf) (z : (E.right.Cat p).Obj × (E.left.Cat p).Obj) :
    (E.forward.comp E.backward = Bimodule.Hom.id _) ∧
      (E.backward.comp E.forward = Bimodule.Hom.id _) ∧
      (E.forward.app y' x' = (E.atExterior y' x').forward) ∧
      (E.forward.app y' x').QuasiIso ∧
      ((E.sewingAt p).onTensor (a := z.1) (b := z.1) (c := z.2) (d := z.2)
          ((E.right.Cat p).id z.1) ((E.left.Cat p).id z.2) =
        relTensorUnit E.right E.left ⟨p, z⟩) :=
  ⟨exteriorFubini_comp_inv E.left E.right E.leftTarget E.rightSource E.middle,
    exteriorFubiniInv_comp E.left E.right E.leftTarget E.rightSource E.middle,
    exteriorFubini_app E.left E.right E.leftTarget E.rightSource E.middle y' x',
    exteriorFubini_app_quasiIso E.left E.right E.leftTarget E.rightSource E.middle y' x',
    bankSewingHom_id_tmul E.right E.left p z⟩

end ExteriorFubiniBankPackage

end RelativeFubiniBankPackage

/-! ## 3. Monoidal Tensor, Seam Symmetry, Annular Face Gluing & Two-Cut Hierarchy Coherence -/

section MonoidalAnnularCoherence

open DGCat GComplex TensorProduct Strict.DGBicat Strict.StrictMonoidalDGCat
open Strict.AnnularFaceGluing Strict.TwoCut Strict.Trace

variable {k : Type} [CommRing k]

/-! ### Categorical laws, naturality, pentagon, and hexagon for `StrictMonoidalMap` -/

/-- Extensionality for strict dg bicategory maps. -/
theorem strictBicatMap_ext {A B : DGBicat k} {F G : StrictBicatMap A B}
    (hconf : F.conf = G.conf)
    (hmap : ∀ p q, HEq (F.map p q) (G.map p q)) : F = G := by
  rcases F with ⟨c₁, m₁, i₁, mo₁, mh₁⟩
  rcases G with ⟨c₂, m₂, i₂, mo₂, mh₂⟩
  dsimp only at hconf hmap
  subst hconf
  have hm : m₁ = m₂ := funext fun p => funext fun q => eq_of_heq (hmap p q)
  subst hm
  rfl

/-- Left identity law for `StrictBicatMap.comp`. -/
@[simp] theorem strictBicatMap_id_comp {A B : DGBicat k} (F : StrictBicatMap A B) :
    (StrictBicatMap.id B).comp F = F :=
  strictBicatMap_ext rfl fun _ _ => heq_of_eq (DGFunctor.eq_of_cast _ _ (fun _ => rfl)
    fun _ _ _ => rfl)

/-- Right identity law for `StrictBicatMap.comp`. -/
@[simp] theorem strictBicatMap_comp_id {A B : DGBicat k} (F : StrictBicatMap A B) :
    F.comp (StrictBicatMap.id A) = F :=
  strictBicatMap_ext rfl fun _ _ => heq_of_eq (DGFunctor.eq_of_cast _ _ (fun _ => rfl)
    fun _ _ _ => rfl)

/-- Associativity of `StrictBicatMap.comp`. -/
theorem strictBicatMap_comp_assoc {A B C D : DGBicat k}
    (H : StrictBicatMap C D) (G : StrictBicatMap B C) (F : StrictBicatMap A B) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  strictBicatMap_ext rfl fun _ _ => heq_of_eq (DGFunctor.eq_of_cast _ _ (fun _ => rfl)
    fun _ _ _ => rfl)

/-- Left identity law for `StrictMonoidalMap.comp`. -/
@[simp] theorem strictMonoidalMap_id_comp {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) :
    (StrictMonoidalMap.id B).comp F = F :=
  StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)

/-- Right identity law for `StrictMonoidalMap.comp`. -/
@[simp] theorem strictMonoidalMap_comp_id {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) :
    F.comp (StrictMonoidalMap.id A) = F :=
  StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)

/-- Associativity of `StrictMonoidalMap.comp`. -/
theorem strictMonoidalMap_comp_assoc {A B C D : StrictMonoidalDGCat k}
    (H : StrictMonoidalMap C D) (G : StrictMonoidalMap B C) (F : StrictMonoidalMap A B) :
    (H.comp G).comp F = H.comp (G.comp F) :=
  StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun _ => rfl) fun _ _ _ => rfl)

/-- Converting `StrictMonoidalMap.id` to a `StrictBicatMap` gives `StrictBicatMap.id`. -/
theorem strictMonoidalMap_toBicatMap_id (A : StrictMonoidalDGCat k) :
    (StrictMonoidalMap.id A).toBicatMap = StrictBicatMap.id A.toDGBicat :=
  strictBicatMap_ext rfl fun _ _ => HEq.rfl

/-- Converting `StrictMonoidalMap.comp` to a `StrictBicatMap` commutes with composition. -/
theorem strictMonoidalMap_toBicatMap_comp {A B C : StrictMonoidalDGCat k}
    (G : StrictMonoidalMap B C) (F : StrictMonoidalMap A B) :
    (G.comp F).toBicatMap = G.toBicatMap.comp F.toBicatMap :=
  strictBicatMap_ext rfl fun _ _ => HEq.rfl

/-- Naturality of the Koszul braiding `StrictMonoidalMap.braid` under `StrictMonoidalMap.tensor`. -/
theorem strictMonoidalMap_braid_natural {A A' B B' : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A A') (G : StrictMonoidalMap B B') :
    (StrictMonoidalMap.braid A' B').comp (F.tensor G) =
      (G.tensor F).comp (StrictMonoidalMap.braid A B) := by
  refine StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun ⟨_, _⟩ => rfl) fun a b u => ?_)
  exact LinearMap.congr_fun
    (GComplex.koszul_natural (F.functor.map a.1 b.1) (G.functor.map a.2 b.2)) u

/-- Naturality of the tensor associator `StrictMonoidalMap.assoc` under
`StrictMonoidalMap.tensor`. -/
theorem strictMonoidalMap_assoc_natural {A A' B B' C C' : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A A') (G : StrictMonoidalMap B B') (H : StrictMonoidalMap C C') :
    (StrictMonoidalMap.assoc A' B' C').comp ((F.tensor G).tensor H) =
      (F.tensor (G.tensor H)).comp (StrictMonoidalMap.assoc A B C) := by
  refine StrictMonoidalMap.ext (DGFunctor.eq_of_cast _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) fun a b u => ?_)
  let U := A.cat.Hom a.1.1 b.1.1
  let V := B.cat.Hom a.1.2 b.1.2
  let W := C.cat.Hom a.2 b.2
  let lhs := (((StrictMonoidalMap.assoc A' B' C').comp ((F.tensor G).tensor H)).functor.map a b).f
  let rhs := (((F.tensor (G.tensor H)).comp (StrictMonoidalMap.assoc A B C)).functor.map a b).f
  suffices h : lhs = rhs from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext₃ U V W fun _ _ _ _ _ _ x y z _ _ _ => rfl

/-- Mac Lane pentagon for `StrictMonoidalMap.assoc` on four independent seam categories. -/
theorem strictMonoidalMap_pentagon (A B C D : StrictMonoidalDGCat k) :
    (StrictMonoidalMap.assoc A B (C.tensor D)).comp
        (StrictMonoidalMap.assoc (A.tensor B) C D) =
      ((StrictMonoidalMap.id A).tensor (StrictMonoidalMap.assoc B C D)).comp
        ((StrictMonoidalMap.assoc A (B.tensor C) D).comp
          ((StrictMonoidalMap.assoc A B C).tensor (StrictMonoidalMap.id D))) := by
  refine StrictMonoidalMap.ext
    (DGFunctor.eq_of_cast _ _ (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl) fun a b u => ?_)
  let U := A.cat.Hom a.1.1.1 b.1.1.1
  let V := B.cat.Hom a.1.1.2 b.1.1.2
  let W := C.cat.Hom a.1.2 b.1.2
  let X := D.cat.Hom a.2 b.2
  let lhs := (((StrictMonoidalMap.assoc A B (C.tensor D)).comp
    (StrictMonoidalMap.assoc (A.tensor B) C D)).functor.map a b).f
  let rhs := ((((StrictMonoidalMap.id A).tensor (StrictMonoidalMap.assoc B C D)).comp
    ((StrictMonoidalMap.assoc A (B.tensor C) D).comp
      ((StrictMonoidalMap.assoc A B C).tensor (StrictMonoidalMap.id D)))).functor.map a b).f
  suffices h : lhs = rhs from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext₃ (U.tensor V) W X fun h₁ q₁ _ _ _ _ xy z w hxy _ _ => ?_
  refine (tensorDeg_le U V
    (S := LinearMap.eqLocus
      (lhs ∘ₗ (TensorProduct.mk k ((U.tensor V).tensor W).V X.V).flip w ∘ₗ
        (TensorProduct.mk k (U.tensor V).V W.V).flip z)
      (rhs ∘ₗ (TensorProduct.mk k ((U.tensor V).tensor W).V X.V).flip w ∘ₗ
        (TensorProduct.mk k (U.tensor V).V W.V).flip z))
    fun _ _ _ _ _ _ => rfl) hxy

/-- Braiding hexagon for `DGCat.braid` and `tensorAssocFunctor` on three dg categories
(retaining all Koszul interchange signs). -/
theorem dgc_braid_hexagon (A B C : DGCat k) :
    (tensorAssocFunctor B C A).compFunctor
        ((DGCat.braid A (B.tensor C)).compFunctor (tensorAssocFunctor A B C)) =
      ((DGFunctor.id B).tensor (DGCat.braid A C)).compFunctor
        ((tensorAssocFunctor B A C).compFunctor
          ((DGCat.braid A B).tensor (DGFunctor.id C))) := by
  refine DGFunctor.eq_of_cast _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) fun a b u => ?_
  rcases a with ⟨⟨a₁, a₂⟩, a₃⟩
  rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
  let U := A.Hom a₁ b₁
  let V := B.Hom a₂ b₂
  let W := C.Hom a₃ b₃
  let lhs := (((tensorAssocFunctor B C A).compFunctor
    ((DGCat.braid A (B.tensor C)).compFunctor (tensorAssocFunctor A B C))).map
      ((a₁, a₂), a₃) ((b₁, b₂), b₃)).f
  let rhs := ((((DGFunctor.id B).tensor (DGCat.braid A C)).compFunctor
    ((tensorAssocFunctor B A C).compFunctor
      ((DGCat.braid A B).tensor (DGFunctor.id C)))).map
        ((a₁, a₂), a₃) ((b₁, b₂), b₃)).f
  suffices h : lhs = rhs from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext₃ U V W fun hx qx hy qy hz qz x y z hx_m hy_m hz_m => ?_
  have hyz : y ⊗ₜ[k] z ∈ (V.tensor W).deg (hy + hz) (qy + qz) :=
    tmul_mem_tensorDeg V W hy_m hz_m rfl rfl
  change (TensorProduct.assoc k V.V W.V U.V)
      (GComplex.koszul U (V.tensor W) (x ⊗ₜ[k] (y ⊗ₜ[k] z))) =
    (TensorProduct.map LinearMap.id (GComplex.koszul U W))
      ((TensorProduct.assoc k V.V U.V W.V) (GComplex.koszul U V (x ⊗ₜ[k] y) ⊗ₜ[k] z))
  rw [GComplex.koszul_tmul U (V.tensor W) hx_m hyz, map_zsmul, TensorProduct.assoc_tmul,
    GComplex.koszul_tmul U V hx_m hy_m, BarShuffle.zsmul_tmul'', map_zsmul, map_zsmul,
    TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    GComplex.koszul_tmul U W hx_m hz_m, BarShuffle.tmul_zsmul'', smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  have hexp : hx * (hy + hz) = hx * hy + hx * hz := by ring
  rw [hexp]

/-- Braiding hexagon for `StrictMonoidalMap.braid` and `StrictMonoidalMap.assoc` on three
independent seam categories (retaining all Koszul interchange signs). -/
theorem strictMonoidalMap_hexagon (A B C : StrictMonoidalDGCat k) :
    (StrictMonoidalMap.assoc B C A).comp
        ((StrictMonoidalMap.braid A (B.tensor C)).comp
          (StrictMonoidalMap.assoc A B C)) =
      ((StrictMonoidalMap.id B).tensor (StrictMonoidalMap.braid A C)).comp
        ((StrictMonoidalMap.assoc B A C).comp
          ((StrictMonoidalMap.braid A B).tensor (StrictMonoidalMap.id C))) :=
  StrictMonoidalMap.ext (dgc_braid_hexagon A.cat B.cat C.cat)

/-! ### Seam symmetry, `middleFourFunctor`, `swapSeams`, and collar restriction -/

/-- `tensorAssocFunctor` and `tensorAssocInvFunctor` are mutual strict dg-functor inverses. -/
@[simp] theorem tensorAssocFunctor_comp_inv (C D E : DGCat k) :
    (tensorAssocFunctor C D E).compFunctor (tensorAssocInvFunctor C D E) =
      DGFunctor.id (C.tensor (D.tensor E)) := by
  refine DGFunctor.eq_of_cast _ _ (fun ⟨_, _, _⟩ => rfl) fun a b u => ?_
  exact (TensorProduct.assoc k (C.Hom a.1 b.1).V (D.Hom a.2.1 b.2.1).V
    (E.Hom a.2.2 b.2.2).V).apply_symm_apply u

/-- `tensorAssocInvFunctor` followed by `tensorAssocFunctor` is the identity dg functor. -/
@[simp] theorem tensorAssocInvFunctor_comp (C D E : DGCat k) :
    (tensorAssocInvFunctor C D E).compFunctor (tensorAssocFunctor C D E) =
      DGFunctor.id ((C.tensor D).tensor E) := by
  refine DGFunctor.eq_of_cast _ _ (fun ⟨⟨_, _⟩, _⟩ => rfl) fun a b u => ?_
  exact (TensorProduct.assoc k (C.Hom a.1.1 b.1.1).V (D.Hom a.1.2 b.1.2).V
    (E.Hom a.2 b.2).V).symm_apply_apply u

set_option maxHeartbeats 900000 in
-- Expanding two nested middleFourFunctor compositions on pure four-fold tensors.
/-- Applying `middleFourFunctor` twice is strictly the identity dg functor. -/
@[simp] theorem middleFourFunctor_involutive (A B C D : DGCat k) :
    (middleFourFunctor A C B D).compFunctor (middleFourFunctor A B C D) =
      DGFunctor.id ((A.tensor B).tensor (C.tensor D)) := by
  refine DGFunctor.eq_of_cast _ _ (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl) fun a b u => ?_
  let lhs := (((middleFourFunctor A C B D).compFunctor
    (middleFourFunctor A B C D)).map a b).f
  suffices h : lhs = LinearMap.id from LinearMap.congr_fun h u
  refine GComplex.tensor_hom_ext₂ (A.Hom a.1.1 b.1.1) (B.Hom a.1.2 b.1.2)
    (C.Hom a.2.1 b.2.1) (D.Hom a.2.2 b.2.2)
    fun _ _ hy _ hz _ _ _ x y z w _ hy_m hz_m _ => ?_
  change (GComplex.middleFour (A.Hom a.1.1 b.1.1) (C.Hom a.2.1 b.2.1)
    (B.Hom a.1.2 b.1.2) (D.Hom a.2.2 b.2.2)).f
      ((GComplex.middleFour (A.Hom a.1.1 b.1.1) (B.Hom a.1.2 b.1.2)
        (C.Hom a.2.1 b.2.1) (D.Hom a.2.2 b.2.2)).f
          ((x ⊗ₜ[k] y) ⊗ₜ[k] (z ⊗ₜ[k] w))) = (x ⊗ₜ[k] y) ⊗ₜ[k] (z ⊗ₜ[k] w)
  rw [GComplex.middleFour_tmul _ _ _ _ x w hy_m hz_m, map_zsmul,
    GComplex.middleFour_tmul _ _ _ _ x w hz_m hy_m, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add, BarShuffle.negOnePow_congr_even' _ 0 (hy * hz) (by ring),
    Int.negOnePow_zero, Units.val_one, one_smul]

/-- Explicit `k`-linear equivalence on cyclic cohomology induced by `Trace.swapSeams`. -/
def swapSeamsEquivH {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) :
    (Trace.complex (P.boxtimes Q)).H ≃ₗ[k] (Trace.complex (Q.boxtimes P)).H :=
  LinearEquiv.ofBijective (Trace.swapSeams P Q).mapH (Trace.swapSeams_quasiIso P Q)

/-- The inverse of `swapSeamsEquivH P Q` is `swapSeamsEquivH Q P`. -/
theorem swapSeamsEquivH_symm_apply {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (ξ : (Trace.complex (Q.boxtimes P)).H) :
    (swapSeamsEquivH P Q).symm ξ = swapSeamsEquivH Q P ξ := by
  apply (swapSeamsEquivH P Q).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.symm ?_
  change (Trace.swapSeams P Q).mapH ((Trace.swapSeams Q P).mapH ξ) = ξ
  rw [← GComplex.Hom.mapH_comp, Trace.swapSeams_cancel Q P, GComplex.Hom.mapH_id]

/-- Naturality of `swapSeamsEquivH` on cyclic cohomology in both bimodule factors. -/
theorem swapSeamsEquivH_natural {C D : DGCat k}
    {P P' : Bimodule C C} {Q Q' : Bimodule D D}
    (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (ξ : (Trace.complex (P.boxtimes Q)).H) :
    swapSeamsEquivH P' Q' ((Trace.mapHom (boxtimesHom φ ψ)).mapH ξ) =
      (Trace.mapHom (boxtimesHom ψ φ)).mapH (swapSeamsEquivH P Q ξ) := by
  change (Trace.swapSeams P' Q').mapH ((Trace.mapHom (boxtimesHom φ ψ)).mapH ξ) =
    (Trace.mapHom (boxtimesHom ψ φ)).mapH ((Trace.swapSeams P Q).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, swapSeams_natural φ ψ]

/-- Cohomology equivalence on relative Hom complexes induced by a pair of mutually inverse
strict monoidal dg functors. -/
def pushRelTensorEquivH {A B : StrictMonoidalDGCat k}
    (F : StrictMonoidalMap A B) (G : StrictMonoidalMap B A)
    (hGF : G.comp F = StrictMonoidalMap.id A) (hFG : F.comp G = StrictMonoidalMap.id B)
    (R : B.toDGBicat.RightFamily) (L : B.toDGBicat.LeftFamily)
    (x y : RelTensorObj (restrictRightFamily R F.toBicatMap)
      (restrictLeftFamily L F.toBicatMap)) :
    (relTensorHom (restrictRightFamily R F.toBicatMap) (restrictLeftFamily L F.toBicatMap) x y).H
      ≃ₗ[k] (relTensorHom R L ⟨F.toBicatMap.conf x.1, x.2⟩ ⟨F.toBicatMap.conf y.1, y.2⟩).H :=
  LinearEquiv.ofBijective (pushRelTensorHom F.toBicatMap R L x y).mapH
    (pushRelTensorHom_quasiIso_of_monoidalInv F G hGF hFG R L x y)

/-- Round-tripping `BimoduleFamily → CollarModuleFamily → BimoduleFamily` is the identity. -/
@[simp] theorem collarModuleFamily_toOfBimoduleFamily {A : DGBicat k} (M : A.BimoduleFamily) :
    (CollarModuleFamily.ofBimoduleFamily M).toBimoduleFamily = M := rfl

/-- Round-tripping `CollarModuleFamily A A → BimoduleFamily → CollarModuleFamily A A` is the
identity. -/
@[simp] theorem collarModuleFamily_ofToBimoduleFamily {A : DGBicat k}
    (M : CollarModuleFamily A A) :
    CollarModuleFamily.ofBimoduleFamily M.toBimoduleFamily = M := rfl

/-- `CollarModuleFamily.restrictHomBimodule` and `restrictHomBimoduleInv` are mutual inverses. -/
@[simp] theorem collarModuleFamily_restrictHomBimodule_cancel {A A' B B' : DGBicat k}
    (M : CollarModuleFamily A B) (F : StrictBicatMap A' A) (G : StrictBicatMap B' B)
    {p₀ p₁ : A'.Conf} {q₀ q₁ : B'.Conf}
    (m : (M.cat (F.conf p₀) (G.conf q₀)).Obj) (n : (M.cat (F.conf p₁) (G.conf q₁)).Obj) :
    (M.restrictHomBimoduleInv F G m n).comp (M.restrictHomBimodule F G m n) =
      Bimodule.Hom.id ((M.restrict F G).homBimodule m n) := rfl

/-- `restrictHomBimodule` after `restrictHomBimoduleInv` is also the identity bimodule map. -/
@[simp] theorem collarModuleFamily_restrictHomBimodule_inv {A A' B B' : DGBicat k}
    (M : CollarModuleFamily A B) (F : StrictBicatMap A' A) (G : StrictBicatMap B' B)
    {p₀ p₁ : A'.Conf} {q₀ q₁ : B'.Conf}
    (m : (M.cat (F.conf p₀) (G.conf q₀)).Obj) (n : (M.cat (F.conf p₁) (G.conf q₁)).Obj) :
    (M.restrictHomBimodule F G m n).comp (M.restrictHomBimoduleInv F G m n) =
      Bimodule.Hom.id
        (((M.homBimodule m n).restrictSource (G.map q₀ q₁)).restrictTarget (F.map p₀ p₁)) := rfl

/-! ### Complete five-interchange symmetry groupoid for `AnnularFaceGluing` -/

/-- Inverse of `pantsSwapInnerFront`: swaps `(overlay, concentric, concentric)` back to
`(concentric, overlay, concentric)`. -/
def pantsSwapInnerFrontInv (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap ((overlay.tensor concentric).tensor concentric)
      ((concentric.tensor overlay).tensor concentric) :=
  (StrictMonoidalMap.braid overlay concentric).tensor (StrictMonoidalMap.id concentric)

/-- `pantsSwapInnerFrontInv` is a left inverse to `pantsSwapInnerFront`. -/
@[simp] theorem pantsSwapInnerFront_cancel_left (concentric overlay : StrictMonoidalDGCat k) :
    (pantsSwapInnerFrontInv concentric overlay).comp (pantsSwapInnerFront concentric overlay) =
      StrictMonoidalMap.id ((concentric.tensor overlay).tensor concentric) := by
  unfold pantsSwapInnerFrontInv pantsSwapInnerFront
  rw [← StrictMonoidalMap.tensor_comp, StrictMonoidalMap.braid_cancel,
    strictMonoidalMap_id_comp, StrictMonoidalMap.tensor_id]

/-- `pantsSwapInnerFrontInv` is a right inverse to `pantsSwapInnerFront`. -/
@[simp] theorem pantsSwapInnerFront_cancel_right (concentric overlay : StrictMonoidalDGCat k) :
    (pantsSwapInnerFront concentric overlay).comp (pantsSwapInnerFrontInv concentric overlay) =
      StrictMonoidalMap.id ((overlay.tensor concentric).tensor concentric) := by
  unfold pantsSwapInnerFrontInv pantsSwapInnerFront
  rw [← StrictMonoidalMap.tensor_comp, StrictMonoidalMap.braid_cancel,
    strictMonoidalMap_id_comp, StrictMonoidalMap.tensor_id]

/-- `pantsSwapInnerFrontInterchange` is a chain bijection and hence a quasi-isomorphism on
every Hom complex of `AnnularFaceGluing.pants`. -/
theorem pantsSwapInnerFrontInterchange_quasiIso (concentric overlay : StrictMonoidalDGCat k)
    (right : ((overlay.tensor concentric).tensor concentric).toDGBicat.RightFamily)
    (left : ((overlay.tensor concentric).tensor concentric).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (pantsSwapInnerFront concentric overlay).toBicatMap)
      (restrictLeftFamily left (pantsSwapInnerFront concentric overlay).toBicatMap)) :
    ((pantsSwapInnerFrontInterchange concentric overlay right left).map x y).QuasiIso :=
  pushRelTensorHom_quasiIso_of_monoidalInv
    (pantsSwapInnerFront concentric overlay) (pantsSwapInnerFrontInv concentric overlay)
    (pantsSwapInnerFront_cancel_left concentric overlay)
    (pantsSwapInnerFront_cancel_right concentric overlay) right left x y

/-- Length-zero insertion formula for `pantsSwapInnerFrontInterchange`: a cut arrow at
`((a, b), c)` enters at `((b, a), c)`. -/
theorem pantsSwapInnerFrontInterchange_insert (concentric overlay : StrictMonoidalDGCat k)
    (right : ((overlay.tensor concentric).tensor concentric).toDGBicat.RightFamily)
    (left : ((overlay.tensor concentric).tensor concentric).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (pantsSwapInnerFront concentric overlay).toBicatMap)
      (restrictLeftFamily left (pantsSwapInnerFront concentric overlay).toBicatMap))
    (a c : concentric.cat.Obj) (b : overlay.cat.Obj)
    (m : (((restrictRightFamily right (pantsSwapInnerFront concentric overlay).toBicatMap).homModule
      x.2.1 y.2.1).obj ((a, b), c)).V)
    (l : (((restrictLeftFamily left (pantsSwapInnerFront concentric overlay).toBicatMap).homModule
      x.2.2 y.2.2).obj ((a, b), c)).V) :
    ((pantsSwapInnerFrontInterchange concentric overlay right left).map x y).f
        ((relTensorInsert _ _ x y ((a, b), c)).f (m ⊗ₜ[k] l)) =
      (relTensorInsert right left x y ((b, a), c)).f (m ⊗ₜ[k] l) :=
  pushRelTensorHom_insert (pantsSwapInnerFront concentric overlay).toBicatMap
    right left x y ((a, b), c) m l

/-- Inverse of `fourHoledSwapInnerFront`. -/
def fourHoledSwapInnerFrontInv (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap (((overlay.tensor concentric).tensor concentric).tensor overlay)
      (((concentric.tensor overlay).tensor concentric).tensor overlay) :=
  ((StrictMonoidalMap.braid overlay concentric).tensor (StrictMonoidalMap.id concentric)).tensor
    (StrictMonoidalMap.id overlay)

/-- `fourHoledSwapInnerFrontInv` is a left inverse to `fourHoledSwapInnerFront`. -/
@[simp] theorem fourHoledSwapInnerFront_cancel_left (concentric overlay : StrictMonoidalDGCat k) :
    (fourHoledSwapInnerFrontInv concentric overlay).comp
        (fourHoledSwapInnerFront concentric overlay) =
      StrictMonoidalMap.id (((concentric.tensor overlay).tensor concentric).tensor overlay) := by
  unfold fourHoledSwapInnerFrontInv fourHoledSwapInnerFront
  rw [← StrictMonoidalMap.tensor_comp, ← StrictMonoidalMap.tensor_comp,
    StrictMonoidalMap.braid_cancel, strictMonoidalMap_id_comp, strictMonoidalMap_id_comp,
    StrictMonoidalMap.tensor_id, StrictMonoidalMap.tensor_id]

/-- `fourHoledSwapInnerFrontInv` is a right inverse to `fourHoledSwapInnerFront`. -/
@[simp] theorem fourHoledSwapInnerFront_cancel_right (concentric overlay : StrictMonoidalDGCat k) :
    (fourHoledSwapInnerFront concentric overlay).comp
        (fourHoledSwapInnerFrontInv concentric overlay) =
      StrictMonoidalMap.id (((overlay.tensor concentric).tensor concentric).tensor overlay) := by
  unfold fourHoledSwapInnerFrontInv fourHoledSwapInnerFront
  rw [← StrictMonoidalMap.tensor_comp, ← StrictMonoidalMap.tensor_comp,
    StrictMonoidalMap.braid_cancel, strictMonoidalMap_id_comp, strictMonoidalMap_id_comp,
    StrictMonoidalMap.tensor_id, StrictMonoidalMap.tensor_id]

/-- `fourHoledSwapInnerFrontInterchange` is a quasi-isomorphism on every Hom complex of
`AnnularFaceGluing.fourHoled`. -/
theorem fourHoledSwapInnerFrontInterchange_quasiIso (concentric overlay : StrictMonoidalDGCat k)
    (right : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.RightFamily)
    (left : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledSwapInnerFront concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledSwapInnerFront concentric overlay).toBicatMap)) :
    ((fourHoledSwapInnerFrontInterchange concentric overlay right left).map x y).QuasiIso :=
  pushRelTensorHom_quasiIso_of_monoidalInv
    (fourHoledSwapInnerFront concentric overlay) (fourHoledSwapInnerFrontInv concentric overlay)
    (fourHoledSwapInnerFront_cancel_left concentric overlay)
    (fourHoledSwapInnerFront_cancel_right concentric overlay) right left x y

/-- Length-zero insertion formula for `fourHoledSwapInnerFrontInterchange`: a cut arrow at
`(((a, b), c), d)` enters at `(((b, a), c), d)`. -/
theorem fourHoledSwapInnerFrontInterchange_insert (concentric overlay : StrictMonoidalDGCat k)
    (right : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.RightFamily)
    (left : (((overlay.tensor concentric).tensor concentric).tensor overlay).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledSwapInnerFront concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledSwapInnerFront concentric overlay).toBicatMap))
    (a c : concentric.cat.Obj) (b d : overlay.cat.Obj)
    (m : (((restrictRightFamily right
      (fourHoledSwapInnerFront concentric overlay).toBicatMap).homModule x.2.1 y.2.1).obj
      (((a, b), c), d)).V)
    (l : (((restrictLeftFamily left
      (fourHoledSwapInnerFront concentric overlay).toBicatMap).homModule x.2.2 y.2.2).obj
      (((a, b), c), d)).V) :
    ((fourHoledSwapInnerFrontInterchange concentric overlay right left).map x y).f
        ((relTensorInsert _ _ x y (((a, b), c), d)).f (m ⊗ₜ[k] l)) =
      (relTensorInsert right left x y (((b, a), c), d)).f (m ⊗ₜ[k] l) :=
  pushRelTensorHom_insert (fourHoledSwapInnerFront concentric overlay).toBicatMap
    right left x y (((a, b), c), d) m l

/-- Inverse of `fourHoledSwapOuterBack`. -/
def fourHoledSwapOuterBackInv (concentric overlay : StrictMonoidalDGCat k) :
    StrictMonoidalMap (((concentric.tensor overlay).tensor overlay).tensor concentric)
      (((concentric.tensor overlay).tensor concentric).tensor overlay) :=
  (StrictMonoidalMap.assocInv (concentric.tensor overlay) concentric overlay).comp
    (((StrictMonoidalMap.id (concentric.tensor overlay)).tensor
      (StrictMonoidalMap.braid overlay concentric)).comp
        (StrictMonoidalMap.assoc (concentric.tensor overlay) overlay concentric))

/-- `fourHoledSwapOuterBackInv` is a left inverse to `fourHoledSwapOuterBack`. -/
@[simp] theorem fourHoledSwapOuterBack_cancel_left (concentric overlay : StrictMonoidalDGCat k) :
    (fourHoledSwapOuterBackInv concentric overlay).comp
        (fourHoledSwapOuterBack concentric overlay) =
      StrictMonoidalMap.id (((concentric.tensor overlay).tensor concentric).tensor overlay) := by
  let P := concentric.tensor overlay
  let a₁ := StrictMonoidalMap.assoc P concentric overlay
  let ai₁ := StrictMonoidalMap.assocInv P concentric overlay
  let a₂ := StrictMonoidalMap.assoc P overlay concentric
  let ai₂ := StrictMonoidalMap.assocInv P overlay concentric
  let b₁ := (StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid concentric overlay)
  let b₂ := (StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid overlay concentric)
  calc
    (ai₁.comp (b₂.comp a₂)).comp (ai₂.comp (b₁.comp a₁))
      = ai₁.comp (b₂.comp ((a₂.comp ai₂).comp (b₁.comp a₁))) := by
          simp only [strictMonoidalMap_comp_assoc]
    _ = ai₁.comp ((b₂.comp b₁).comp a₁) := by
          rw [StrictMonoidalMap.assoc_inv, strictMonoidalMap_id_comp, strictMonoidalMap_comp_assoc]
    _ = ai₁.comp a₁ := by
          have hb : b₂.comp b₁ = StrictMonoidalMap.id (P.tensor (concentric.tensor overlay)) := by
            rw [← StrictMonoidalMap.tensor_comp, strictMonoidalMap_id_comp,
              StrictMonoidalMap.braid_cancel, StrictMonoidalMap.tensor_id]
          rw [hb, strictMonoidalMap_id_comp]
    _ = StrictMonoidalMap.id ((P.tensor concentric).tensor overlay) :=
          StrictMonoidalMap.assocInv_assoc P concentric overlay

/-- `fourHoledSwapOuterBackInv` is a right inverse to `fourHoledSwapOuterBack`. -/
@[simp] theorem fourHoledSwapOuterBack_cancel_right (concentric overlay : StrictMonoidalDGCat k) :
    (fourHoledSwapOuterBack concentric overlay).comp
        (fourHoledSwapOuterBackInv concentric overlay) =
      StrictMonoidalMap.id (((concentric.tensor overlay).tensor overlay).tensor concentric) := by
  let P := concentric.tensor overlay
  let a₁ := StrictMonoidalMap.assoc P concentric overlay
  let ai₁ := StrictMonoidalMap.assocInv P concentric overlay
  let a₂ := StrictMonoidalMap.assoc P overlay concentric
  let ai₂ := StrictMonoidalMap.assocInv P overlay concentric
  let b₁ := (StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid concentric overlay)
  let b₂ := (StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid overlay concentric)
  calc
    (ai₂.comp (b₁.comp a₁)).comp (ai₁.comp (b₂.comp a₂))
      = ai₂.comp (b₁.comp ((a₁.comp ai₁).comp (b₂.comp a₂))) := by
          simp only [strictMonoidalMap_comp_assoc]
    _ = ai₂.comp ((b₁.comp b₂).comp a₂) := by
          rw [StrictMonoidalMap.assoc_inv, strictMonoidalMap_id_comp, strictMonoidalMap_comp_assoc]
    _ = ai₂.comp a₂ := by
          have hb : b₁.comp b₂ = StrictMonoidalMap.id (P.tensor (overlay.tensor concentric)) := by
            rw [← StrictMonoidalMap.tensor_comp, strictMonoidalMap_id_comp,
              StrictMonoidalMap.braid_cancel, StrictMonoidalMap.tensor_id]
          rw [hb, strictMonoidalMap_id_comp]
    _ = StrictMonoidalMap.id ((P.tensor overlay).tensor concentric) :=
          StrictMonoidalMap.assocInv_assoc P overlay concentric

/-- `fourHoledSwapOuterBackInterchange` is a quasi-isomorphism on every Hom complex of
`AnnularFaceGluing.fourHoled`. -/
theorem fourHoledSwapOuterBackInterchange_quasiIso (concentric overlay : StrictMonoidalDGCat k)
    (right : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.RightFamily)
    (left : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledSwapOuterBack concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledSwapOuterBack concentric overlay).toBicatMap)) :
    ((fourHoledSwapOuterBackInterchange concentric overlay right left).map x y).QuasiIso :=
  pushRelTensorHom_quasiIso_of_monoidalInv
    (fourHoledSwapOuterBack concentric overlay) (fourHoledSwapOuterBackInv concentric overlay)
    (fourHoledSwapOuterBack_cancel_left concentric overlay)
    (fourHoledSwapOuterBack_cancel_right concentric overlay) right left x y

/-- Length-zero insertion formula for `fourHoledSwapOuterBackInterchange`: a cut arrow at
`(((a, b), c), d)` enters at `(((a, b), d), c)`. -/
theorem fourHoledSwapOuterBackInterchange_insert (concentric overlay : StrictMonoidalDGCat k)
    (right : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.RightFamily)
    (left : (((concentric.tensor overlay).tensor overlay).tensor concentric).toDGBicat.LeftFamily)
    (x y : RelTensorObj
      (restrictRightFamily right (fourHoledSwapOuterBack concentric overlay).toBicatMap)
      (restrictLeftFamily left (fourHoledSwapOuterBack concentric overlay).toBicatMap))
    (a c : concentric.cat.Obj) (b d : overlay.cat.Obj)
    (m : (((restrictRightFamily right
      (fourHoledSwapOuterBack concentric overlay).toBicatMap).homModule x.2.1 y.2.1).obj
      (((a, b), c), d)).V)
    (l : (((restrictLeftFamily left
      (fourHoledSwapOuterBack concentric overlay).toBicatMap).homModule x.2.2 y.2.2).obj
      (((a, b), c), d)).V) :
    ((fourHoledSwapOuterBackInterchange concentric overlay right left).map x y).f
        ((relTensorInsert _ _ x y (((a, b), c), d)).f (m ⊗ₜ[k] l)) =
      (relTensorInsert right left x y (((a, b), d), c)).f (m ⊗ₜ[k] l) :=
  pushRelTensorHom_insert (fourHoledSwapOuterBack concentric overlay).toBicatMap
    right left x y (((a, b), c), d) m l

/-- **Four-Holed Sphere Geometric Symmetry**: conjugating `fourHoledSwapInnerFront` by the
half-turn swaps the inner-front seam pair with the outer-back seam pair, matching
`fourHoledSwapOuterBack` after the corresponding half-turn target identification! -/
theorem fourHoledHalfTurn_conjugates_swaps (concentric overlay : StrictMonoidalDGCat k) :
    let P := concentric.tensor overlay
    let Q := overlay.tensor concentric
    let halfOut := (StrictMonoidalMap.assocInv P overlay concentric).comp
      ((StrictMonoidalMap.braid Q P).comp (StrictMonoidalMap.assoc Q concentric overlay))
    halfOut.comp (fourHoledSwapInnerFront concentric overlay) =
      (fourHoledSwapOuterBack concentric overlay).comp (fourHoledHalfTurn concentric overlay) := by
  intro P Q halfOut
  have h1 : (StrictMonoidalMap.assoc Q concentric overlay).comp
      (((StrictMonoidalMap.braid concentric overlay).tensor
        (StrictMonoidalMap.id concentric)).tensor (StrictMonoidalMap.id overlay)) =
      ((StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id P)).comp
        (StrictMonoidalMap.assoc P concentric overlay) := by
    rw [← StrictMonoidalMap.tensor_id concentric overlay]
    exact strictMonoidalMap_assoc_natural (StrictMonoidalMap.braid concentric overlay)
      (StrictMonoidalMap.id concentric) (StrictMonoidalMap.id overlay)
  have h2 : (StrictMonoidalMap.braid Q P).comp
      ((StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id P)) =
      ((StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid concentric overlay)).comp
        (StrictMonoidalMap.braid P P) :=
    strictMonoidalMap_braid_natural (StrictMonoidalMap.braid concentric overlay)
      (StrictMonoidalMap.id P)
  calc
    halfOut.comp (fourHoledSwapInnerFront concentric overlay)
      = (StrictMonoidalMap.assocInv P overlay concentric).comp
          ((StrictMonoidalMap.braid Q P).comp
            ((StrictMonoidalMap.assoc Q concentric overlay).comp
              (((StrictMonoidalMap.braid concentric overlay).tensor
                (StrictMonoidalMap.id concentric)).tensor (StrictMonoidalMap.id overlay)))) := by
          simp only [halfOut, fourHoledSwapInnerFront, strictMonoidalMap_comp_assoc]
    _ = (StrictMonoidalMap.assocInv P overlay concentric).comp
          (((StrictMonoidalMap.braid Q P).comp
              ((StrictMonoidalMap.braid concentric overlay).tensor (StrictMonoidalMap.id P))).comp
            (StrictMonoidalMap.assoc P concentric overlay)) := by
          rw [h1, ← strictMonoidalMap_comp_assoc (StrictMonoidalMap.braid Q P)]
    _ = (StrictMonoidalMap.assocInv P overlay concentric).comp
          (((StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid concentric overlay)).comp
            ((StrictMonoidalMap.braid P P).comp
              (StrictMonoidalMap.assoc P concentric overlay))) := by
          rw [h2, strictMonoidalMap_comp_assoc]
    _ = (StrictMonoidalMap.assocInv P overlay concentric).comp
          (((StrictMonoidalMap.id P).tensor (StrictMonoidalMap.braid concentric overlay)).comp
            (((StrictMonoidalMap.assoc P concentric overlay).comp
                (StrictMonoidalMap.assocInv P concentric overlay)).comp
              ((StrictMonoidalMap.braid P P).comp
                (StrictMonoidalMap.assoc P concentric overlay)))) := by
          rw [StrictMonoidalMap.assoc_inv, strictMonoidalMap_id_comp]
    _ = (fourHoledSwapOuterBack concentric overlay).comp
          (fourHoledHalfTurn concentric overlay) := by
          simp only [fourHoledSwapOuterBack, fourHoledHalfTurn, strictMonoidalMap_comp_assoc]
          rfl

/-- Bank sewing into `AnnularFaceGluing.pants` commutes strictly with
`pantsReverseInterchange`. -/
theorem pantsReverseInterchange_comp_bankSewing (concentric overlay : StrictMonoidalDGCat k)
    (right : (pantsSeam concentric overlay).RightFamily)
    (left : (pantsSeam concentric overlay).LeftFamily) :
    (pantsReverseInterchange concentric overlay right left).compFunctor
        (bankSewing
          (restrictRightFamily right (pantsReverseSeams concentric overlay).toBicatMap)
          (restrictLeftFamily left (pantsReverseSeams concentric overlay).toBicatMap)
          PUnit.unit) =
      bankSewing right left PUnit.unit :=
  pushRelTensor_comp_bankSewing (pantsReverseSeams concentric overlay).toBicatMap
    right left PUnit.unit

/-- Bank sewing into `AnnularFaceGluing.fourHoled` commutes strictly with
`fourHoledHalfTurnInterchange`. -/
theorem fourHoledHalfTurnInterchange_comp_bankSewing (concentric overlay : StrictMonoidalDGCat k)
    (right : (fourHoledSeam concentric overlay).RightFamily)
    (left : (fourHoledSeam concentric overlay).LeftFamily) :
    (fourHoledHalfTurnInterchange concentric overlay right left).compFunctor
        (bankSewing
          (restrictRightFamily right (fourHoledHalfTurn concentric overlay).toBicatMap)
          (restrictLeftFamily left (fourHoledHalfTurn concentric overlay).toBicatMap)
          PUnit.unit) =
      bankSewing right left PUnit.unit :=
  pushRelTensor_comp_bankSewing (fourHoledHalfTurn concentric overlay).toBicatMap
    right left PUnit.unit

/-! ### Bundled Package #4: `AnnularFaceGluingPackage` -/

/-- **Bundled Annular Face-Gluing & Seam-Interchange Package**: unifies `MonoidalTensor`,
`SeamSymmetry`, `AnnularFaceGluing`, `RelativeBankSewing`, and `TwoCutHierarchyCoherence`
for an independent pair of strict monoidal seam categories `(concentric, overlay)` with
three-face (pants) and four-face (four-holed sphere) boundary families. -/
structure AnnularFaceGluingPackage (concentric overlay : StrictMonoidalDGCat k) where
  /-- Right-action family on the three-seam pair of pants. -/
  pantsRight : (pantsSeam concentric overlay).RightFamily
  /-- Left-action family on the three-seam pair of pants. -/
  pantsLeft : (pantsSeam concentric overlay).LeftFamily
  /-- Right-action family on the four-seam four-holed sphere. -/
  fourHoledRight : (fourHoledSeam concentric overlay).RightFamily
  /-- Left-action family on the four-seam four-holed sphere. -/
  fourHoledLeft : (fourHoledSeam concentric overlay).LeftFamily

namespace AnnularFaceGluingPackage

variable {concentric overlay : StrictMonoidalDGCat k}

/-- Assembled three-face pair-of-pants relative gluing dg category. -/
def pantsCat (A : AnnularFaceGluingPackage concentric overlay) : DGCat k :=
  pants concentric overlay A.pantsRight A.pantsLeft

/-- Assembled four-face four-holed-sphere relative gluing dg category. -/
def fourHoledCat (A : AnnularFaceGluingPackage concentric overlay) : DGCat k :=
  fourHoled concentric overlay A.fourHoledRight A.fourHoledLeft

/-- Bank sewing functor into the pair-of-pants gluing category. -/
def pantsSewing (A : AnnularFaceGluingPackage concentric overlay) :
    DGFunctor ((A.pantsRight.Cat PUnit.unit).tensor (A.pantsLeft.Cat PUnit.unit)) A.pantsCat :=
  bankSewing A.pantsRight A.pantsLeft PUnit.unit

/-- Bank sewing functor into the four-holed-sphere gluing category. -/
def fourHoledSewing (A : AnnularFaceGluingPackage concentric overlay) :
    DGFunctor ((A.fourHoledRight.Cat PUnit.unit).tensor (A.fourHoledLeft.Cat PUnit.unit))
      A.fourHoledCat :=
  bankSewing A.fourHoledRight A.fourHoledLeft PUnit.unit

/-- Cohomology equivalence induced by reversing the inner and outer pants seams. -/
def pantsReverseEquivH (A : AnnularFaceGluingPackage concentric overlay)
    (x y : RelTensorObj
      (restrictRightFamily A.pantsRight (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily A.pantsLeft (pantsReverseSeams concentric overlay).toBicatMap)) :
    (relTensorHom
      (restrictRightFamily A.pantsRight (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily A.pantsLeft (pantsReverseSeams concentric overlay).toBicatMap) x y).H
      ≃ₗ[k] (relTensorHom A.pantsRight A.pantsLeft ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).H :=
  pushRelTensorEquivH (pantsReverseSeams concentric overlay) (pantsReverseSeams concentric overlay)
    (pantsReverseSeams_cancel concentric overlay) (pantsReverseSeams_cancel concentric overlay)
    A.pantsRight A.pantsLeft x y

/-- Cohomology equivalence induced by the half-turn interchange on the four-holed sphere. -/
def fourHoledHalfTurnEquivH (A : AnnularFaceGluingPackage concentric overlay)
    (x y : RelTensorObj
      (restrictRightFamily A.fourHoledRight (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily A.fourHoledLeft (fourHoledHalfTurn concentric overlay).toBicatMap)) :
    (relTensorHom
      (restrictRightFamily A.fourHoledRight (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily A.fourHoledLeft (fourHoledHalfTurn concentric overlay).toBicatMap) x y).H
      ≃ₗ[k]
      (relTensorHom A.fourHoledRight A.fourHoledLeft ⟨x.1, x.2⟩ ⟨y.1, y.2⟩).H :=
  pushRelTensorEquivH (fourHoledHalfTurn concentric overlay) (fourHoledHalfTurn concentric overlay)
    (fourHoledHalfTurn_cancel concentric overlay) (fourHoledHalfTurn_cancel concentric overlay)
    A.fourHoledRight A.fourHoledLeft x y

/-- Unified annular coherence summary: involutivity and quasi-isomorphism of both canonical
automorphism interchanges plus strict bank-sewing commutation. -/
theorem coherence (A : AnnularFaceGluingPackage concentric overlay)
    (px py : RelTensorObj
      (restrictRightFamily A.pantsRight (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily A.pantsLeft (pantsReverseSeams concentric overlay).toBicatMap))
    (fx fy : RelTensorObj
      (restrictRightFamily A.fourHoledRight (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily A.fourHoledLeft (fourHoledHalfTurn concentric overlay).toBicatMap)) :
    ((pantsReverseSeams concentric overlay).comp (pantsReverseSeams concentric overlay) =
        StrictMonoidalMap.id _) ∧
      ((fourHoledHalfTurn concentric overlay).comp (fourHoledHalfTurn concentric overlay) =
        StrictMonoidalMap.id _) ∧
      ((pantsReverseInterchange concentric overlay A.pantsRight A.pantsLeft).map px py).QuasiIso ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          A.fourHoledRight A.fourHoledLeft).map fx fy).QuasiIso ∧
      ((pantsReverseInterchange concentric overlay A.pantsRight A.pantsLeft).compFunctor
          (bankSewing
            (restrictRightFamily A.pantsRight (pantsReverseSeams concentric overlay).toBicatMap)
            (restrictLeftFamily A.pantsLeft (pantsReverseSeams concentric overlay).toBicatMap)
            PUnit.unit) = A.pantsSewing) ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          A.fourHoledRight A.fourHoledLeft).compFunctor
          (bankSewing
            (restrictRightFamily A.fourHoledRight (fourHoledHalfTurn concentric overlay).toBicatMap)
            (restrictLeftFamily A.fourHoledLeft (fourHoledHalfTurn concentric overlay).toBicatMap)
            PUnit.unit) = A.fourHoledSewing) :=
  ⟨pantsReverseSeams_cancel concentric overlay,
    fourHoledHalfTurn_cancel concentric overlay,
    pantsReverseInterchange_quasiIso concentric overlay A.pantsRight A.pantsLeft px py,
    fourHoledHalfTurnInterchange_quasiIso concentric overlay
      A.fourHoledRight A.fourHoledLeft fx fy,
    pantsReverseInterchange_comp_bankSewing concentric overlay A.pantsRight A.pantsLeft,
    fourHoledHalfTurnInterchange_comp_bankSewing concentric overlay
      A.fourHoledRight A.fourHoledLeft⟩

end AnnularFaceGluingPackage

end MonoidalAnnularCoherence

/-! ## 4. Mixed-Trace Coherence, Mixed-Trace Fubini & Glued Hom Package -/

section MixedTraceGluedHomPackage

open DGCat GComplex TensorProduct Strict.Bimodule Strict.DGBicat Strict.Trace Strict.TwoCut

variable {k : Type} [CommRing k]

/-! ### `SeamTwist` algebra & strict identity comparison for `twistedTraceHom` (`GluedHom`) -/

/-- Promote any strict bicategory endomorphism `F : StrictBicatMap A A` to a `SeamTwist A`. -/
def seamTwistOfBicatMap {A : DGBicat k} (F : StrictBicatMap A A) : SeamTwist A where
  conf := F.conf
  map := F.map

/-- Composition of two seam twists `T₂` after `T₁`. -/
def seamTwistComp {A : DGBicat k} (T₂ T₁ : SeamTwist A) : SeamTwist A where
  conf p := T₂.conf (T₁.conf p)
  map p q := (T₂.map (T₁.conf p) (T₁.conf q)).compFunctor (T₁.map p q)

/-- Promoting `StrictBicatMap.id A` recovers `SeamTwist.identity A`. -/
@[simp] theorem seamTwistOfBicatMap_id (A : DGBicat k) :
    seamTwistOfBicatMap (StrictBicatMap.id A) = SeamTwist.identity A := rfl

/-- Promoting a composite `StrictBicatMap` agrees with `seamTwistComp`. -/
theorem seamTwistOfBicatMap_comp {A : DGBicat k}
    (G F : StrictBicatMap A A) :
    seamTwistOfBicatMap (G.comp F) =
      seamTwistComp (seamTwistOfBicatMap G) (seamTwistOfBicatMap F) := rfl

/-- Strict bimodule isomorphism identifying `twistedTraceCoefficient M (SeamTwist.identity A) m n`
with the ordinary untwisted bimodule `M.homBimodule m.2 n.2`. -/
def twistedTraceCoeffIdentityIso {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    Bimodule.Hom (twistedTraceCoefficient M (SeamTwist.identity A) m n)
      (M.homBimodule m.2 n.2) :=
  restrictTargetIdIso (M.homBimodule m.2 n.2)

/-- Inverse of `twistedTraceCoeffIdentityIso`. -/
def twistedTraceCoeffIdentityIsoInv {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    Bimodule.Hom (M.homBimodule m.2 n.2)
      (twistedTraceCoefficient M (SeamTwist.identity A) m n) :=
  restrictTargetIdIsoInv (M.homBimodule m.2 n.2)

/-- Chain isomorphism identifying `twistedTraceHom M (SeamTwist.identity A) m n` with the
ordinary cyclic Hom `traceHom M m n`. -/
def twistedTraceHomIdentityIso {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    GComplex.Hom (twistedTraceHom M (SeamTwist.identity A) m n) (traceHom M m n) :=
  Trace.mapHom (twistedTraceCoeffIdentityIso M m n)

/-- Inverse chain isomorphism from `traceHom M m n` to `twistedTraceHom` at the identity twist. -/
def twistedTraceHomIdentityIsoInv {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    GComplex.Hom (traceHom M m n) (twistedTraceHom M (SeamTwist.identity A) m n) :=
  Trace.mapHom (twistedTraceCoeffIdentityIsoInv M m n)

/-- `twistedTraceHomIdentityIso` and its inverse cancel in the forward order. -/
@[simp] theorem twistedTraceHomIdentityIso_cancel {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    (twistedTraceHomIdentityIsoInv M m n).comp (twistedTraceHomIdentityIso M m n) =
      GComplex.Hom.id (twistedTraceHom M (SeamTwist.identity A) m n) := by
  unfold twistedTraceHomIdentityIso twistedTraceHomIdentityIsoInv
  rw [← Trace.mapHom_comp]
  exact Trace.mapHom_id

/-- `twistedTraceHomIdentityIso` and its inverse cancel in the reverse order. -/
@[simp] theorem twistedTraceHomIdentityIso_inv {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    (twistedTraceHomIdentityIso M m n).comp (twistedTraceHomIdentityIsoInv M m n) =
      GComplex.Hom.id (traceHom M m n) := by
  unfold twistedTraceHomIdentityIso twistedTraceHomIdentityIsoInv
  rw [← Trace.mapHom_comp]
  exact Trace.mapHom_id

/-- `twistedTraceHomIdentityIso` is a strict chain bijection and hence a quasi-isomorphism. -/
theorem twistedTraceHomIdentityIso_bijective {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    Function.Bijective (twistedTraceHomIdentityIso M m n).f :=
  ⟨(show Function.LeftInverse (twistedTraceHomIdentityIsoInv M m n).f
      (twistedTraceHomIdentityIso M m n).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (twistedTraceHomIdentityIso_cancel M m n)) x).injective,
   (show Function.RightInverse (twistedTraceHomIdentityIsoInv M m n).f
      (twistedTraceHomIdentityIso M m n).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (twistedTraceHomIdentityIso_inv M m n)) x).surjective⟩

/-- `twistedTraceHomIdentityIso` is a quasi-isomorphism over any commutative ring `k`. -/
theorem twistedTraceHomIdentityIso_quasiIso {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    (twistedTraceHomIdentityIso M m n).QuasiIso :=
  (twistedTraceHomIdentityIso M m n).quasiIso_of_bijective
    (twistedTraceHomIdentityIso_bijective M m n)

/-- Cohomology equivalence identifying `twistedTraceHom` at `SeamTwist.identity` with `traceHom`. -/
def twistedTraceHomIdentityEquivH {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A)) :
    (twistedTraceHom M (SeamTwist.identity A) m n).H ≃ₗ[k] (traceHom M m n).H :=
  LinearEquiv.ofBijective (twistedTraceHomIdentityIso M m n).mapH
    (twistedTraceHomIdentityIso_quasiIso M m n)

/-- On length-zero chains, `twistedTraceHomIdentityIso` maps `twistedTraceInsert` strictly
to `traceInsert`. -/
theorem twistedTraceHomIdentityIso_insertZero {A : DGBicat k} (M : A.BimoduleFamily)
    (m n : TwistedTraceObj M (SeamTwist.identity A))
    (a : (A.Cat m.1 n.1).Obj)
    (x : ((twistedTraceCoefficient M (SeamTwist.identity A) m n).obj a a).V) :
    (twistedTraceHomIdentityIso M m n).f
        ((twistedTraceInsert M (SeamTwist.identity A) m n a).f x) =
      (traceInsert M m n a).f x :=
  Trace.mapHom_insertZero (twistedTraceCoeffIdentityIso M m n) a x

/-- For a diagonal `CollarModuleFamily A A`, its trace complex agrees definitionally with
`traceHom M.toBimoduleFamily`. -/
theorem collarModuleFamily_traceComplex_eq_traceHom {A : DGBicat k}
    (M : CollarModuleFamily A A)
    (m n : Σ p : A.Conf, (M.cat p p).Obj) :
    Trace.complex (M.homBimodule m.2 n.2) = traceHom M.toBimoduleFamily m n := rfl

/-! ### Mixed-trace Fubini isomorphisms, cohomology equivalences, pentagons & prism -/

/-- `reassociateRelative` is a strict chain bijection over any commutative ring `k`. -/
theorem reassociateRelative_bijective {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D) :
    Function.Bijective (reassociateRelative P Q R T).f :=
  ⟨(show Function.LeftInverse (reassociateRelativeInv P Q R T).f
      (reassociateRelative P Q R T).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (reassociateRelative_cancel P Q R T)) x).injective,
   (show Function.RightInverse (reassociateRelativeInv P Q R T).f
      (reassociateRelative P Q R T).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (reassociateRelative_inv P Q R T)) x).surjective⟩

/-- `reassociateRelativeInv` is a strict chain bijection over any commutative ring `k`. -/
theorem reassociateRelativeInv_bijective {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D) :
    Function.Bijective (reassociateRelativeInv P Q R T).f :=
  ⟨(show Function.LeftInverse (reassociateRelative P Q R T).f
      (reassociateRelativeInv P Q R T).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (reassociateRelative_inv P Q R T)) x).injective,
   (show Function.RightInverse (reassociateRelative P Q R T).f
      (reassociateRelativeInv P Q R T).f from fun x =>
    LinearMap.congr_fun
      (congrArg GComplex.Hom.f (reassociateRelative_cancel P Q R T)) x).surjective⟩

/-- `reassociateRelativeInv` is a quasi-isomorphism over any commutative ring `k`. -/
theorem reassociateRelativeInv_quasiIso {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D) :
    (reassociateRelativeInv P Q R T).QuasiIso :=
  (reassociateRelativeInv P Q R T).quasiIso_of_bijective
    (reassociateRelativeInv_bijective P Q R T)

/-- Explicit `k`-linear equivalence on cyclic cohomology induced by `reassociateRelative`. -/
def reassociateRelativeEquivH {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D) :
    (Trace.complex (((P.tensor Q).tensor R).restrictTarget T)).H ≃ₗ[k]
      (Trace.complex ((P.tensor (Q.tensor R)).restrictTarget T)).H :=
  LinearEquiv.ofBijective (reassociateRelative P Q R T).mapH
    (reassociateRelative_quasiIso P Q R T)

/-- The inverse of `reassociateRelativeEquivH` is `(reassociateRelativeInv P Q R T).mapH`. -/
theorem reassociateRelativeEquivH_symm_apply {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D)
    (ξ : (Trace.complex ((P.tensor (Q.tensor R)).restrictTarget T)).H) :
    (reassociateRelativeEquivH P Q R T).symm ξ = (reassociateRelativeInv P Q R T).mapH ξ := by
  apply (reassociateRelativeEquivH P Q R T).injective
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.symm ?_
  change (reassociateRelative P Q R T).mapH ((reassociateRelativeInv P Q R T).mapH ξ) = ξ
  rw [← GComplex.Hom.mapH_comp, reassociateRelative_inv, GComplex.Hom.mapH_id]

/-- Naturality of `reassociateRelativeInv` in all three bimodule arguments under any closing
functor `T`. -/
theorem reassociateRelativeInv_natural {A B C D : DGCat k}
    {P P' : Bimodule A B} {Q Q' : Bimodule B C} {R R' : Bimodule C D}
    (T : DGFunctor A D) (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (χ : Bimodule.Hom R R') :
    (reassociateRelativeInv P' Q' R' T).comp
        (Trace.mapHom ((φ.tensor (ψ.tensor χ)).restrictTarget T)) =
      (Trace.mapHom (((φ.tensor ψ).tensor χ).restrictTarget T)).comp
        (reassociateRelativeInv P Q R T) := by
  rw [reassociateRelativeInv, reassociateRelativeInv, ← Trace.mapHom_comp, ← Trace.mapHom_comp]
  change Trace.mapHom (((Bimodule.associatorInvHom P' Q' R').comp
      (φ.tensor (ψ.tensor χ))).restrictTarget T) =
    Trace.mapHom ((((φ.tensor ψ).tensor χ).comp
      (Bimodule.associatorInvHom P Q R)).restrictTarget T)
  rw [Bimodule.associatorInvHom_natural]

/-- Naturality of `reassociateRelativeEquivH` on cyclic cohomology in all three coefficients. -/
theorem reassociateRelativeEquivH_natural {A B C D : DGCat k}
    {P P' : Bimodule A B} {Q Q' : Bimodule B C} {R R' : Bimodule C D}
    (T : DGFunctor A D) (φ : Bimodule.Hom P P') (ψ : Bimodule.Hom Q Q')
    (χ : Bimodule.Hom R R')
    (ξ : (Trace.complex (((P.tensor Q).tensor R).restrictTarget T)).H) :
    reassociateRelativeEquivH P' Q' R' T
        ((Trace.mapHom (((φ.tensor ψ).tensor χ).restrictTarget T)).mapH ξ) =
      (Trace.mapHom ((φ.tensor (ψ.tensor χ)).restrictTarget T)).mapH
        (reassociateRelativeEquivH P Q R T ξ) := by
  change (reassociateRelative P' Q' R' T).mapH
      ((Trace.mapHom (((φ.tensor ψ).tensor χ).restrictTarget T)).mapH ξ) =
    (Trace.mapHom ((φ.tensor (ψ.tensor χ)).restrictTarget T)).mapH
      ((reassociateRelative P Q R T).mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp, reassociateRelative_natural]

/-- Inverse 4-bimodule pentagon under any fixed cyclic closing functor `T`. -/
theorem reassociateRelativeInv_pentagon {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (S : Bimodule D E)
    (T : DGFunctor A E) :
    (reassociateRelativeInv (P.tensor Q) R S T).comp
        (reassociateRelativeInv P Q (R.tensor S) T) =
      (Trace.mapHom (((Bimodule.associatorInvHom P Q R).tensor
          (Bimodule.Hom.id S)).restrictTarget T)).comp
        ((reassociateRelativeInv P (Q.tensor R) S T).comp
          (Trace.mapHom (((Bimodule.Hom.id P).tensor
            (Bimodule.associatorInvHom Q R S)).restrictTarget T))) := by
  simp only [reassociateRelativeInv, ← Trace.mapHom_comp]
  change Trace.mapHom (((Bimodule.associatorInvHom (P.tensor Q) R S).comp
      (Bimodule.associatorInvHom P Q (R.tensor S))).restrictTarget T) =
    Trace.mapHom ((((Bimodule.associatorInvHom P Q R).tensor (Bimodule.Hom.id S)).comp
      ((Bimodule.associatorInvHom P (Q.tensor R) S).comp
        ((Bimodule.Hom.id P).tensor (Bimodule.associatorInvHom Q R S)))).restrictTarget T)
  exact congrArg (fun φ => Trace.mapHom (φ.restrictTarget T))
    (Bimodule.associatorInvHom_pentagon P Q R S)

/-- Cohomology-level 4-bimodule pentagon for `reassociateRelativeEquivH`. -/
theorem reassociateRelativeEquivH_pentagon {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (S : Bimodule D E)
    (T : DGFunctor A E)
    (ξ : (Trace.complex ((((P.tensor Q).tensor R).tensor S).restrictTarget T)).H) :
    reassociateRelativeEquivH P Q (R.tensor S) T
        (reassociateRelativeEquivH (P.tensor Q) R S T ξ) =
      (Trace.mapHom (((Bimodule.Hom.id P).tensor
          (Bimodule.associatorHom Q R S)).restrictTarget T)).mapH
        (reassociateRelativeEquivH P (Q.tensor R) S T
          ((Trace.mapHom (((Bimodule.associatorHom P Q R).tensor
            (Bimodule.Hom.id S)).restrictTarget T)).mapH ξ)) := by
  have h := congrArg (fun φ => φ.mapH ξ) (reassociateRelative_pentagon P Q R S T)
  simp only [GComplex.Hom.mapH_comp] at h
  exact h

/-- Applying `reassociateRelative` inside a twisted cyclic closure determined by a
`SeamTwist A` at configurations `(p, q)` (`GluedHom` × `MixedTraceFubini`). -/
def reassociateRelativeOfSeamTwist {A : DGBicat k} (T : SeamTwist A) {p q : A.Conf}
    {B C : DGCat k}
    (P : Bimodule (A.Cat p q) B) (Q : Bimodule B C)
    (R : Bimodule C (A.Cat (T.conf p) (T.conf q))) :
    GComplex.Hom
      (Trace.complex (((P.tensor Q).tensor R).restrictTarget (T.map p q)))
      (Trace.complex ((P.tensor (Q.tensor R)).restrictTarget (T.map p q))) :=
  reassociateRelative P Q R (T.map p q)

/-- `reassociateRelativeOfSeamTwist` is a quasi-isomorphism over any commutative ring `k`. -/
theorem reassociateRelativeOfSeamTwist_quasiIso {A : DGBicat k} (T : SeamTwist A) {p q : A.Conf}
    {B C : DGCat k}
    (P : Bimodule (A.Cat p q) B) (Q : Bimodule B C)
    (R : Bimodule C (A.Cat (T.conf p) (T.conf q))) :
    (reassociateRelativeOfSeamTwist T P Q R).QuasiIso :=
  reassociateRelative_quasiIso P Q R (T.map p q)

open Classical in
/-- `reassociateRelative` preserves every prepended reduced cyclic bar letter and applies
the bimodule associator purely to the inner relative bar tail (`MixedTraceCoherence`). -/
theorem reassociateRelative_sumIncl_prepend {A B C D : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D) (T : DGFunctor A D)
    (n : ℕ) (a b : A.Obj) (f : (A.Hom b a).V)
    (x : Tail (((P.tensor Q).tensor R).restrictTarget T) a n b) :
    (reassociateRelative P Q R T).f
        (GComplex.sumIncl (layerComplex (((P.tensor Q).tensor R).restrictTarget T)) (n + 1)
          (GComplex.sumIncl
            (fun d => normalizedTail (((P.tensor Q).tensor R).restrictTarget T) d (n + 1) d) a
            (prepend (((P.tensor Q).tensor R).restrictTarget T) a n b a f x))) =
      GComplex.sumIncl (layerComplex ((P.tensor (Q.tensor R)).restrictTarget T)) (n + 1)
        (GComplex.sumIncl
          (fun d => normalizedTail ((P.tensor (Q.tensor R)).restrictTarget T) d (n + 1) d) a
          (prepend ((P.tensor (Q.tensor R)).restrictTarget T) a n b a f
            (tailMap ((Bimodule.associatorHom P Q R).restrictTarget T) a n b x))) := by
  rw [reassociateRelative, Trace.mapHom_sumIncl_tail, Trace.tailMap_prepend]

/-- Cohomology-level mixed prism comparing `reassociateRelative`, `shuffle`, and `swapSeams`. -/
theorem reassociateRelative_shuffle_swapSeams_mapH {A B C D E : DGCat k}
    (P : Bimodule A B) (Q : Bimodule B C) (R : Bimodule C D)
    (T : DGFunctor A D) (W : Bimodule E E)
    (ξ : ((Trace.complex (((P.tensor Q).tensor R).restrictTarget T)).tensor
      (Trace.complex W)).H) :
    swapSeamsEquivH ((P.tensor (Q.tensor R)).restrictTarget T) W
        ((Trace.shuffle ((P.tensor (Q.tensor R)).restrictTarget T) W).mapH
          (((reassociateRelative P Q R T).tensorMap (GComplex.Hom.id (Trace.complex W))).mapH ξ)) =
      (Trace.mapHom (boxtimesHom (Bimodule.Hom.id W)
          ((Bimodule.associatorHom P Q R).restrictTarget T))).mapH
        ((Trace.shuffle W (((P.tensor Q).tensor R).restrictTarget T)).mapH
          ((GComplex.koszulHom (Trace.complex (((P.tensor Q).tensor R).restrictTarget T))
            (Trace.complex W)).mapH ξ)) := by
  have h := congrArg (fun φ => φ.mapH ξ) (reassociateRelative_shuffle_swapSeams P Q R T W)
  simp only [GComplex.Hom.mapH_comp] at h
  exact h

/-- `restrictTargetIdIso` and `restrictTargetIdIsoInv` are mutual strict bimodule inverses. -/
@[simp] theorem restrictTargetIdIso_cancel {A : DGCat k} (P : Bimodule A A) :
    (restrictTargetIdIsoInv P).comp (restrictTargetIdIso P) =
      Bimodule.Hom.id (P.restrictTarget (DGFunctor.id A)) := rfl

/-- `restrictTargetIdIso` after `restrictTargetIdIsoInv` is also the identity bimodule map. -/
@[simp] theorem restrictTargetIdIso_inv {A : DGCat k} (P : Bimodule A A) :
    (restrictTargetIdIso P).comp (restrictTargetIdIsoInv P) = Bimodule.Hom.id P := rfl

/-- `Trace.mapHom (restrictTargetIdIso P)` is a quasi-isomorphism over any commutative ring `k`. -/
theorem mapHom_restrictTargetIdIso_quasiIso {A : DGCat k} (P : Bimodule A A) :
    (Trace.mapHom (restrictTargetIdIso P)).QuasiIso := by
  refine (Trace.mapHom (restrictTargetIdIso P)).quasiIso_of_bijective ⟨?_, ?_⟩
  · refine (show Function.LeftInverse (Trace.mapHom (restrictTargetIdIsoInv P)).f
        (Trace.mapHom (restrictTargetIdIso P)).f from fun x => ?_).injective
    have hc : (Trace.mapHom (restrictTargetIdIsoInv P)).comp
        (Trace.mapHom (restrictTargetIdIso P)) = GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp, restrictTargetIdIso_cancel, Trace.mapHom_id]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f hc) x
  · refine (show Function.RightInverse (Trace.mapHom (restrictTargetIdIsoInv P)).f
        (Trace.mapHom (restrictTargetIdIso P)).f from fun x => ?_).surjective
    have hc : (Trace.mapHom (restrictTargetIdIso P)).comp
        (Trace.mapHom (restrictTargetIdIsoInv P)) = GComplex.Hom.id _ := by
      rw [← Trace.mapHom_comp, restrictTargetIdIso_inv, Trace.mapHom_id]
    exact LinearMap.congr_fun (congrArg GComplex.Hom.f hc) x

/-- Cohomology-level commutation of the three-cuff orbit contraction and relative reassociation
diagram (`TwoCutHierarchyCoherence` × `MixedTraceFubini`). -/
theorem contractOrbit_reassociate_mapH {A B C : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor C B) (H : DGFunctor A C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget F
    let P₂ := (Bimodule.diagonal B).restrictTarget G
    let P₃ := (Bimodule.diagonal C).restrictTarget H
    (((contractOrbit (F.compFunctor G) H).comp
          (Trace.mapHom ((orbitContractBetween F G).tensor (Bimodule.Hom.id P₃)))).comp
        (Trace.mapHom (restrictTargetIdIso ((P₁.tensor P₂).tensor P₃)))).mapH =
      (((contractOrbit F (G.compFunctor H)).comp
          (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween G H)))).comp
        ((Trace.mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).comp
          (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)))).mapH :=
  congrArg GComplex.Hom.mapH (contractOrbit_reassociate F G H)

/-! ### Bundled Packages #5 & #6: `MixedTraceGluingPackage` & `TwistedOrbitTracePackage` -/

/-- **Bundled Mixed-Trace Gluing & Reassociation Package**: unifies `MixedTraceFubini`,
`MixedTraceCoherence`, `SeamSymmetry`, and `TwoCutHierarchyCoherence` for three bimodules
`(P, Q, R)` closed along an arbitrary strict dg functor `T : A → D`. -/
structure MixedTraceGluingPackage (A B C D : DGCat k) where
  /-- First relative bimodule `A → B`. -/
  first : Bimodule A B
  /-- Second relative bimodule `B → C`. -/
  second : Bimodule B C
  /-- Third relative bimodule `C → D`. -/
  third : Bimodule C D
  /-- Cyclic closing functor `A → D`. -/
  close : DGFunctor A D

namespace MixedTraceGluingPackage

variable {A B C D : DGCat k}

/-- Forward mixed-trace relative reassociation chain isomorphism. -/
def forward (M : MixedTraceGluingPackage A B C D) :
    GComplex.Hom
      (Trace.complex (((M.first.tensor M.second).tensor M.third).restrictTarget M.close))
      (Trace.complex ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close)) :=
  reassociateRelative M.first M.second M.third M.close

/-- Inverse mixed-trace relative reassociation chain isomorphism. -/
def backward (M : MixedTraceGluingPackage A B C D) :
    GComplex.Hom
      (Trace.complex ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close))
      (Trace.complex (((M.first.tensor M.second).tensor M.third).restrictTarget M.close)) :=
  reassociateRelativeInv M.first M.second M.third M.close

/-- Induced `k`-linear equivalence on cyclic cohomology. -/
def equivH (M : MixedTraceGluingPackage A B C D) :
    (Trace.complex (((M.first.tensor M.second).tensor M.third).restrictTarget M.close)).H ≃ₗ[k]
      (Trace.complex ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close)).H :=
  reassociateRelativeEquivH M.first M.second M.third M.close

/-- Complete mixed-trace coherence summary: strict inverse laws, quasi-isomorphism, length-zero
pair formula, and parallel `swapSeams` prism with any independent cyclic bimodule `W`. -/
theorem coherence {E : DGCat k} (M : MixedTraceGluingPackage A B C D)
    (W : Bimodule E E) (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (r : (M.third.obj c (M.close.obj a)).V) (q : (M.second.obj b c).V) (p : (M.first.obj a b).V) :
    (M.backward.comp M.forward = GComplex.Hom.id _) ∧
      (M.forward.comp M.backward = GComplex.Hom.id _) ∧
      M.forward.QuasiIso ∧
      M.backward.QuasiIso ∧
      (M.forward.f
          (Trace.insertZero (((M.first.tensor M.second).tensor M.third).restrictTarget M.close) a
            ((barPair (M.third.right (M.close.obj a)) ((M.first.tensor M.second).left a) c).f
              (r ⊗ₜ[k] (barPair (M.second.right c) (M.first.left a) b).f (q ⊗ₜ[k] p)))) =
        Trace.insertZero ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close) a
          ((barPair ((M.second.tensor M.third).right (M.close.obj a)) (M.first.left a) b).f
            ((barPair (M.third.right (M.close.obj a)) (M.second.left b) c).f (r ⊗ₜ[k] q) ⊗ₜ[k]
              p))) ∧
      ((Trace.swapSeams ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close) W).comp
          ((Trace.shuffle ((M.first.tensor (M.second.tensor M.third)).restrictTarget M.close)
              W).comp
            (M.forward.tensorMap (GComplex.Hom.id (Trace.complex W)))) =
        (Trace.mapHom (boxtimesHom (Bimodule.Hom.id W)
            ((Bimodule.associatorHom M.first M.second M.third).restrictTarget M.close))).comp
          ((Trace.shuffle W (((M.first.tensor M.second).tensor M.third).restrictTarget
              M.close)).comp
            (GComplex.koszulHom
              (Trace.complex (((M.first.tensor M.second).tensor M.third).restrictTarget M.close))
              (Trace.complex W)))) :=
  ⟨reassociateRelative_cancel M.first M.second M.third M.close,
    reassociateRelative_inv M.first M.second M.third M.close,
    reassociateRelative_quasiIso M.first M.second M.third M.close,
    reassociateRelativeInv_quasiIso M.first M.second M.third M.close,
    reassociateRelative_insertZero_pair M.first M.second M.third M.close a b c r q p,
    reassociateRelative_shuffle_swapSeams M.first M.second M.third M.close W⟩

end MixedTraceGluingPackage

/-- **Bundled Three-Cuff Twisted Orbit-Contraction Package**: packages a cyclic triple of
strict dg functors `F : B → A`, `G : C → B`, `H : A → C` and unifies their diagonal-bimodule
reassociation, orbit contraction, length-zero triple evaluation, and field quasi-isomorphisms. -/
structure TwistedOrbitTracePackage (A B C : DGCat k) where
  /-- Transport functor `B → A`. -/
  funF : DGFunctor B A
  /-- Transport functor `C → B`. -/
  funG : DGFunctor C B
  /-- Transport functor `A → C`. -/
  funH : DGFunctor A C

namespace TwistedOrbitTracePackage

variable {A B C : DGCat k}

/-- Associated `MixedTraceGluingPackage` of the three transported diagonal bimodules closed
by `DGFunctor.id A`. -/
def toMixedTrace (O : TwistedOrbitTracePackage A B C) :
    MixedTraceGluingPackage A B C A where
  first := (Bimodule.diagonal A).restrictTarget O.funF
  second := (Bimodule.diagonal B).restrictTarget O.funG
  third := (Bimodule.diagonal C).restrictTarget O.funH
  close := DGFunctor.id A

/-- Ring-level coherence of the three-cuff orbit contraction: strict chain equality, cohomology
commutation, and explicit length-zero triple evaluation `(F(G(z)) ∘ F(y)) ∘ x`. -/
theorem ring_coherence (O : TwistedOrbitTracePackage A B C)
    (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (x : (A.Hom a (O.funF.obj b)).V)
    (y : (B.Hom b (O.funG.obj c)).V)
    (z : (C.Hom c (O.funH.obj a)).V) :
    let P₁ := (Bimodule.diagonal A).restrictTarget O.funF
    let P₂ := (Bimodule.diagonal B).restrictTarget O.funG
    let P₃ := (Bimodule.diagonal C).restrictTarget O.funH
    (((contractOrbit (O.funF.compFunctor O.funG) O.funH).comp
          (Trace.mapHom ((orbitContractBetween O.funF O.funG).tensor (Bimodule.Hom.id P₃)))).comp
        (Trace.mapHom (restrictTargetIdIso ((P₁.tensor P₂).tensor P₃))) =
      ((contractOrbit O.funF (O.funG.compFunctor O.funH)).comp
          (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH)))).comp
        ((Trace.mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).comp
          (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)))) ∧
    (((contractOrbit O.funF (O.funG.compFunctor O.funH)).comp
          (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH)))).f
        ((Trace.mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).f
          ((reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).f
            (Trace.insertZero (((P₁.tensor P₂).tensor P₃).restrictTarget (DGFunctor.id A)) a
              ((barPair (P₃.right a) ((P₁.tensor P₂).left a) c).f
                (z ⊗ₜ[k] (barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[k] x)))))) =
      Trace.insertZero ((Bimodule.diagonal A).twist (O.funF.compFunctor (O.funG.compFunctor
          O.funH))) a
        (A.compL a (O.funF.obj (O.funG.obj c)) (O.funF.obj (O.funG.obj (O.funH.obj a)))
          ((O.funF.map (O.funG.obj c) (O.funG.obj (O.funH.obj a))).f
            ((O.funG.map c (O.funH.obj a)).f z))
          (A.compL a (O.funF.obj b) (O.funF.obj (O.funG.obj c))
            ((O.funF.map b (O.funG.obj c)).f y) x))) :=
  ⟨contractOrbit_reassociate O.funF O.funG O.funH,
    contractOrbit_reassociate_insertZero_pair O.funF O.funG O.funH a b c x y z⟩

/-- Over a field `K`, all five chain maps in the three-cuff orbit contraction diagram are
simultaneously quasi-isomorphisms. -/
theorem field_quasiIso {K : Type} [Field K] {A B C : DGCat K}
    (O : TwistedOrbitTracePackage A B C) :
    let P₁ := (Bimodule.diagonal A).restrictTarget O.funF
    let P₂ := (Bimodule.diagonal B).restrictTarget O.funG
    let P₃ := (Bimodule.diagonal C).restrictTarget O.funH
    (contractOrbit (O.funF.compFunctor O.funG) O.funH).QuasiIso ∧
      (contractOrbit O.funF (O.funG.compFunctor O.funH)).QuasiIso ∧
      (Trace.mapHom ((orbitContractBetween O.funF O.funG).tensor (Bimodule.Hom.id P₃))).QuasiIso ∧
      (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH))).QuasiIso ∧
      (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).QuasiIso :=
  contractOrbit_reassociate_quasiIso O.funF O.funG O.funH

end TwistedOrbitTracePackage

end MixedTraceGluedHomPackage

/-! ## 5. Master Relative-Fubini Gluing Unifying Assembly -/

section MasterAssembly

open DGCat GComplex TensorProduct Strict.Bimodule Strict.DGBicat
open Strict.StrictMonoidalDGCat Strict.AnnularFaceGluing Strict.Trace Strict.TwoCut

variable {k : Type} [CommRing k]

/-! ### Combined Structure #1: `StrictRelativeGluingMaster` -/

/-- **Strict Relative-Gluing & Twisted-Trace Summary**: packages a strict dg bicategory of seam
bands `A`, right and left seam families `R, L`, a bimodule family `M`, and a strict bicategory
endomorphism `twistMap : StrictBicatMap A A` inducing a `SeamTwist A`, collecting the
relative-gluing, collar-side sewing, Fubini, collar-module, and cyclic/twisted-trace
interfaces. -/
structure StrictRelativeGluingMaster (A : DGBicat k) where
  /-- Negative-side strict right module family. -/
  right : A.RightFamily
  /-- Positive-side strict left module family. -/
  left : A.LeftFamily
  /-- Two-sided bimodule family for self-gluing and twisted traces. -/
  bimod : A.BimoduleFamily
  /-- Strict bicategory endomorphism generating a seam twist. -/
  twistMap : StrictBicatMap A A

namespace StrictRelativeGluingMaster

variable {A : DGBicat k}

/-- Bundled relative gluing dg-category package. -/
def relPkg (G : StrictRelativeGluingMaster A) : RelativeGluingCategoryPackage A where
  right := G.right
  left := G.left

/-- The relative gluing dg category `R ⊗_A L`. -/
def relCat (G : StrictRelativeGluingMaster A) : DGCat k :=
  DGBicat.relTensor G.right G.left

/-- The `SeamTwist A` promoted from `G.twistMap`. -/
def twist (G : StrictRelativeGluingMaster A) : SeamTwist A :=
  seamTwistOfBicatMap G.twistMap

/-- The `CollarModuleFamily A A` associated to `G.bimod`. -/
def collar (G : StrictRelativeGluingMaster A) : CollarModuleFamily A A :=
  CollarModuleFamily.ofBimoduleFamily G.bimod

/-- Bank sewing dg functor at profile `p : A.Conf`. -/
def sewing (G : StrictRelativeGluingMaster A) (p : A.Conf) :
    DGFunctor ((G.right.Cat p).tensor (G.left.Cat p)) G.relCat :=
  bankSewing G.right G.left p

/-- Exterior Fubini & bank-sewing package for any connecting bimodule `P`. -/
def exteriorPkg (G : StrictRelativeGluingMaster A) {p₁ q₁ p₂ q₂ : A.Conf}
    (y : (G.left.Cat q₁).Obj) (x : (G.right.Cat p₂).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)) :
    ExteriorFubiniBankPackage A p₁ q₁ p₂ q₂ where
  left := G.left
  right := G.right
  leftTarget := y
  rightSource := x
  middle := P

/-- Pushforward dg functor induced by `G.twistMap` on `relTensor`. -/
def twistPushFunctor (G : StrictRelativeGluingMaster A) :
    DGFunctor
      (DGBicat.relTensor (restrictRightFamily G.right G.twistMap)
        (restrictLeftFamily G.left G.twistMap))
      G.relCat :=
  pushRelTensor G.twistMap G.right G.left

/-- **Relative DG-Category, Units, Coefficient Associativity & Collar-Side Sewing**: given
`G : StrictRelativeGluingMaster A`, collects dg-category associativity, left/right unit laws,
stacking associativity, collar-side sewing unit identity, and strict commutation of collar-side
sewing with `twistPushFunctor` across `RelativeCategory`, `RelativeComposition`,
`RelativeCoefficientAssoc`, `RelativeUnit`, `RelativeBankSewing`, `GluedHom`, and
`TwoCutHierarchyCoherence`. -/
theorem master_relative_dgcat_and_bank_sewing (G : StrictRelativeGluingMaster A)
    (x y z w : G.relCat.Obj)
    (u : (G.relCat.Hom x y).V) (v : (G.relCat.Hom y z).V) (t : (G.relCat.Hom z w).V)
    (p : A.Conf) (b : (G.right.Cat p).Obj × (G.left.Cat p).Obj) :
    ((G.relCat.comp x y w).f ((G.relCat.comp y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
        (G.relCat.comp x z w).f (t ⊗ₜ[k] (G.relCat.comp x y z).f (v ⊗ₜ[k] u))) ∧
      ((G.relCat.comp x y y).f (G.relCat.id y ⊗ₜ[k] u) = u) ∧
      ((G.relCat.comp x x y).f (u ⊗ₜ[k] G.relCat.id x) = u) ∧
      ((relTensorStack G.right G.left x z w).f
          ((relTensorStack G.right G.left x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
        (relTensorStack G.right G.left x y w).f
          (u ⊗ₜ[k] (relTensorStack G.right G.left y z w).f (v ⊗ₜ[k] t))) ∧
      ((G.sewing p).onTensor (a := b.1) (b := b.1) (c := b.2) (d := b.2)
          ((G.right.Cat p).id b.1) ((G.left.Cat p).id b.2) =
        relTensorUnit G.right G.left ⟨p, b⟩) ∧
      (G.twistPushFunctor.compFunctor
          (bankSewing (restrictRightFamily G.right G.twistMap)
            (restrictLeftFamily G.left G.twistMap) p) =
        G.sewing (G.twistMap.conf p)) :=
  ⟨relTensorComp_assoc G.right G.left x y z w u v t,
    relTensorComp_unitLater G.right G.left x y u,
    relTensorComp_unitEarlier G.right G.left x y u,
    relTensorStack_assoc G.right G.left x y z w u v t,
    bankSewingHom_id_tmul G.right G.left p b,
    pushRelTensor_comp_bankSewing G.twistMap G.right G.left p⟩

/-- **Relative & Exterior Fubini Coherence, Naturality & 3-Cut Pentagon**: given
`G : StrictRelativeGluingMaster A` and two consecutive connecting bimodules `P` and `Q`, combines
`RelativeFubini`, `RelativeFubiniExterior`, `RelativeFubiniNaturality`, and
`TwoCutHierarchyCoherence`, giving strict forward/inverse exterior Fubini isomorphisms,
componentwise quasi-isomorphisms, 3-coefficient naturality, and the 3-seam pentagon at both
exterior-bimodule and relative-Hom levels. -/
theorem master_relative_and_exterior_fubini_coherence (G : StrictRelativeGluingMaster A)
    {p₁ q₁ p₂ q₂ p₃ q₃ : A.Conf}
    (y : (G.left.Cat q₁).Obj) (x : (G.right.Cat p₃).Obj)
    (y' : (G.left.Cat p₁).Obj) (x' : (G.right.Cat q₃).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (Q : Bimodule (A.Cat p₂ q₂) (A.Cat p₃ q₃))
    {P' : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)} (ψ : Bimodule.Hom P P') :
    let E := G.exteriorPkg y x (P.tensor Q)
    (E.forward.comp E.backward = Bimodule.Hom.id _) ∧
      (E.backward.comp E.forward = Bimodule.Hom.id _) ∧
      (E.forward.app y' x').QuasiIso ∧
      ((Bimodule.associatorHom (G.left.exteriorCoefficient y) P
          (Q.tensor (G.right.exteriorCoefficient x))).comp
          (Bimodule.associatorHom ((G.left.exteriorCoefficient y).tensor P) Q
            (G.right.exteriorCoefficient x)) =
        ((Bimodule.Hom.id (G.left.exteriorCoefficient y)).tensor
            (Bimodule.associatorHom P Q (G.right.exteriorCoefficient x))).comp
          (E.forward.comp
            ((Bimodule.associatorHom (G.left.exteriorCoefficient y) P Q).tensor
              (Bimodule.Hom.id (G.right.exteriorCoefficient x))))) ∧
      ((relativeFubini (contractRight Q (G.right.homModule x x')) P (G.left.homModule y' y)).comp
          (relativeFubini (G.right.homModule x x') Q
            (contractLeft (G.left.homModule y' y) P)) =
        (barMapRight (contractRightAssoc P Q (G.right.homModule x x'))
            (G.left.homModule y' y)).comp
          ((relativeFubini (G.right.homModule x x') (P.tensor Q) (G.left.homModule y' y)).comp
            (barMap (G.right.homModule x x')
              (contractLeftAssoc (G.left.homModule y' y) P Q)))) ∧
      ((relativeFubini (G.right.homModule x x') (P'.tensor Q) (G.left.homModule y' y)).comp
          (relativeFubiniMapLeft (leftModuleHomId (G.left.homModule y' y))
            (ψ.tensor (Bimodule.Hom.id Q)) (rightModuleHomId (G.right.homModule x x'))) =
        (relativeFubiniMapRight (leftModuleHomId (G.left.homModule y' y))
            (ψ.tensor (Bimodule.Hom.id Q)) (rightModuleHomId (G.right.homModule x x'))).comp
          (relativeFubini (G.right.homModule x x') (P.tensor Q) (G.left.homModule y' y))) :=
  ⟨exteriorFubini_comp_inv G.left G.right y x (P.tensor Q),
    exteriorFubiniInv_comp G.left G.right y x (P.tensor Q),
    exteriorFubini_app_quasiIso G.left G.right y x (P.tensor Q) y' x',
    exteriorFubini_pentagon G.left G.right y x P Q,
    relativeFubini_pentagon (G.left.homModule y' y) P Q (G.right.homModule x x'),
    relativeFubini_natural (leftModuleHomId (G.left.homModule y' y))
      (ψ.tensor (Bimodule.Hom.id Q)) (rightModuleHomId (G.right.homModule x x'))⟩

/-- **Mixed-Trace Fubini, Pentagon, Prism & Twisted-Trace Gluing**: given
`G : StrictRelativeGluingMaster A` and bimodules `P, Q, R, S, W`, combines
`MixedTraceCoherence`, `MixedTraceFubini`, `SeamSymmetry`, `GluedHom`, and
`TwoCutHierarchyCoherence` under `G.twist`, giving twisted-trace identity comparison,
mixed-trace reassociation quasi-isomorphism, 4-bimodule pentagon, and parallel `swapSeams`
prism. -/
theorem master_mixed_trace_fubini_and_twisted_gluing (G : StrictRelativeGluingMaster A)
    {p q : A.Conf} {B C D E : DGCat k}
    (P : Bimodule (A.Cat p q) B) (Q : Bimodule B C)
    (R : Bimodule C D) (S : Bimodule D (A.Cat (G.twist.conf p) (G.twist.conf q)))
    (W : Bimodule E E)
    (m n : TwistedTraceObj G.bimod (SeamTwist.identity A))
    (a : (A.Cat m.1 n.1).Obj)
    (x : ((twistedTraceCoefficient G.bimod (SeamTwist.identity A) m n).obj a a).V) :
    ((twistedTraceHomIdentityIso G.bimod m n).QuasiIso) ∧
      ((twistedTraceHomIdentityIso G.bimod m n).f
          ((twistedTraceInsert G.bimod (SeamTwist.identity A) m n a).f x) =
        (traceInsert G.bimod m n a).f x) ∧
      ((reassociateRelativeOfSeamTwist G.twist P Q (R.tensor S)).QuasiIso) ∧
      ((reassociateRelative P Q (R.tensor S) (G.twist.map p q)).comp
          (reassociateRelative (P.tensor Q) R S (G.twist.map p q)) =
        (Trace.mapHom (((Bimodule.Hom.id P).tensor
            (Bimodule.associatorHom Q R S)).restrictTarget (G.twist.map p q))).comp
          ((reassociateRelative P (Q.tensor R) S (G.twist.map p q)).comp
            (Trace.mapHom (((Bimodule.associatorHom P Q R).tensor
              (Bimodule.Hom.id S)).restrictTarget (G.twist.map p q))))) ∧
      ((Trace.swapSeams ((P.tensor (Q.tensor (R.tensor S))).restrictTarget
            (G.twist.map p q)) W).comp
          ((Trace.shuffle ((P.tensor (Q.tensor (R.tensor S))).restrictTarget
              (G.twist.map p q)) W).comp
            ((reassociateRelative P Q (R.tensor S) (G.twist.map p q)).tensorMap
              (GComplex.Hom.id (Trace.complex W)))) =
        (Trace.mapHom (boxtimesHom (Bimodule.Hom.id W)
            ((Bimodule.associatorHom P Q (R.tensor S)).restrictTarget (G.twist.map p q)))).comp
          ((Trace.shuffle W (((P.tensor Q).tensor (R.tensor S)).restrictTarget
              (G.twist.map p q))).comp
            (GComplex.koszulHom
              (Trace.complex (((P.tensor Q).tensor (R.tensor S)).restrictTarget
                (G.twist.map p q)))
              (Trace.complex W)))) :=
  ⟨twistedTraceHomIdentityIso_quasiIso G.bimod m n,
    twistedTraceHomIdentityIso_insertZero G.bimod m n a x,
    reassociateRelativeOfSeamTwist_quasiIso G.twist P Q (R.tensor S),
    reassociateRelative_pentagon P Q R S (G.twist.map p q),
    reassociateRelative_shuffle_swapSeams P Q (R.tensor S) (G.twist.map p q) W⟩

end StrictRelativeGluingMaster

/-! ### Combined Structure #2: `AnnularTwoCutCoherenceMaster` -/

/-- **Annular Two-Cut Coherence Summary**: packages a pair of strict monoidal seam categories
`(concentric, overlay)` with an `AnnularFaceGluingPackage` and two cyclic bimodules `(W₁, W₂)`
for seam-symmetry comparison. -/
structure AnnularTwoCutCoherenceMaster (concentric overlay : StrictMonoidalDGCat k) where
  /-- Bundled three-face (pants) and four-face (four-holed) annular gluing data. -/
  annular : AnnularFaceGluingPackage concentric overlay
  /-- Independent cyclic bimodule over `concentric.cat`. -/
  cyclicConcentric : Bimodule concentric.cat concentric.cat
  /-- Independent cyclic bimodule over `overlay.cat`. -/
  cyclicOverlay : Bimodule overlay.cat overlay.cat

namespace AnnularTwoCutCoherenceMaster

variable {concentric overlay : StrictMonoidalDGCat k}

/-- **Monoidal Tensor, Seam Symmetry & Annular Interchange Coherence**: given
`M : AnnularTwoCutCoherenceMaster concentric overlay`, combines `MonoidalTensor`, `SeamSymmetry`,
`AnnularFaceGluing`, `RelativeBankSewing`, and `TwoCutHierarchyCoherence`, giving Mac Lane
pentagon/hexagon, `middleFourFunctor` involutivity, `swapSeams` quasi-isomorphism & length-zero
Koszul sign, half-turn conjugation of inner-front and outer-back swaps, and quasi-isomorphism +
collar-side sewing compatibility for both `pantsReverseInterchange` and
`fourHoledHalfTurnInterchange`. -/
theorem master_monoidal_symmetry_and_annular_interchange
    (M : AnnularTwoCutCoherenceMaster concentric overlay)
    (px py : RelTensorObj
      (restrictRightFamily M.annular.pantsRight
        (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.pantsLeft
        (pantsReverseSeams concentric overlay).toBicatMap))
    (fx fy : RelTensorObj
      (restrictRightFamily M.annular.fourHoledRight
        (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.fourHoledLeft
        (fourHoledHalfTurn concentric overlay).toBicatMap))
    (a : concentric.cat.Obj) (b : overlay.cat.Obj)
    (z : ((M.cyclicConcentric.boxtimes M.cyclicOverlay).obj (a, b) (a, b)).V) :
    ((middleFourFunctor concentric.cat concentric.cat overlay.cat overlay.cat).compFunctor
        (middleFourFunctor concentric.cat overlay.cat concentric.cat overlay.cat) =
      DGFunctor.id _) ∧
      ((Trace.swapSeams M.cyclicConcentric M.cyclicOverlay).QuasiIso) ∧
      ((Trace.swapSeams M.cyclicConcentric M.cyclicOverlay).f
          (Trace.insertZero (M.cyclicConcentric.boxtimes M.cyclicOverlay) (a, b) z) =
        Trace.insertZero (M.cyclicOverlay.boxtimes M.cyclicConcentric) (b, a)
          (GComplex.koszul (M.cyclicConcentric.obj a a) (M.cyclicOverlay.obj b b) z)) ∧
      (((StrictMonoidalMap.assocInv (concentric.tensor overlay) overlay concentric).comp
          ((StrictMonoidalMap.braid (overlay.tensor concentric) (concentric.tensor overlay)).comp
            (StrictMonoidalMap.assoc (overlay.tensor concentric) concentric overlay))).comp
          (fourHoledSwapInnerFront concentric overlay) =
        (fourHoledSwapOuterBack concentric overlay).comp
          (fourHoledHalfTurn concentric overlay)) ∧
      ((pantsReverseInterchange concentric overlay
          M.annular.pantsRight M.annular.pantsLeft).map px py).QuasiIso ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          M.annular.fourHoledRight M.annular.fourHoledLeft).map fx fy).QuasiIso ∧
      ((pantsReverseInterchange concentric overlay
          M.annular.pantsRight M.annular.pantsLeft).compFunctor
          (bankSewing
            (restrictRightFamily M.annular.pantsRight
              (pantsReverseSeams concentric overlay).toBicatMap)
            (restrictLeftFamily M.annular.pantsLeft
              (pantsReverseSeams concentric overlay).toBicatMap)
            PUnit.unit) = M.annular.pantsSewing) ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          M.annular.fourHoledRight M.annular.fourHoledLeft).compFunctor
          (bankSewing
            (restrictRightFamily M.annular.fourHoledRight
              (fourHoledHalfTurn concentric overlay).toBicatMap)
            (restrictLeftFamily M.annular.fourHoledLeft
              (fourHoledHalfTurn concentric overlay).toBicatMap)
            PUnit.unit) = M.annular.fourHoledSewing) :=
  ⟨middleFourFunctor_involutive concentric.cat overlay.cat concentric.cat overlay.cat,
    Trace.swapSeams_quasiIso M.cyclicConcentric M.cyclicOverlay,
    Trace.swapSeams_insertZero M.cyclicConcentric M.cyclicOverlay a b z,
    fourHoledHalfTurn_conjugates_swaps concentric overlay,
    pantsReverseInterchange_quasiIso concentric overlay
      M.annular.pantsRight M.annular.pantsLeft px py,
    fourHoledHalfTurnInterchange_quasiIso concentric overlay
      M.annular.fourHoledRight M.annular.fourHoledLeft fx fy,
    pantsReverseInterchange_comp_bankSewing concentric overlay
      M.annular.pantsRight M.annular.pantsLeft,
    fourHoledHalfTurnInterchange_comp_bankSewing concentric overlay
      M.annular.fourHoledRight M.annular.fourHoledLeft⟩

end AnnularTwoCutCoherenceMaster

/-! ### Combined Cross-Module Theorems (#5, #6, #7) -/

/-- **Three-Cuff Orbit Contraction Coherence over Rings and Fields**: given a field `K` and
`O : TwistedOrbitTracePackage A B C`, combines `TwistedOrbitTracePackage.ring_coherence`,
`contractOrbit_reassociate_mapH`, and `TwistedOrbitTracePackage.field_quasiIso`. -/
theorem master_three_cuff_orbit_coherence {K : Type} [Field K] {A B C : DGCat K}
    (O : TwistedOrbitTracePackage A B C)
    (a : A.Obj) (b : B.Obj) (c : C.Obj)
    (x : (A.Hom a (O.funF.obj b)).V)
    (y : (B.Hom b (O.funG.obj c)).V)
    (z : (C.Hom c (O.funH.obj a)).V) :
    let P₁ := (Bimodule.diagonal A).restrictTarget O.funF
    let P₂ := (Bimodule.diagonal B).restrictTarget O.funG
    let P₃ := (Bimodule.diagonal C).restrictTarget O.funH
    (((contractOrbit (O.funF.compFunctor O.funG) O.funH).comp
          (Trace.mapHom ((orbitContractBetween O.funF O.funG).tensor (Bimodule.Hom.id P₃)))).comp
        (Trace.mapHom (restrictTargetIdIso ((P₁.tensor P₂).tensor P₃))) =
      ((contractOrbit O.funF (O.funG.compFunctor O.funH)).comp
          (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH)))).comp
        ((Trace.mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).comp
          (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)))) ∧
    (((contractOrbit O.funF (O.funG.compFunctor O.funH)).comp
          (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH)))).f
        ((Trace.mapHom (restrictTargetIdIso (P₁.tensor (P₂.tensor P₃)))).f
          ((reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).f
            (Trace.insertZero (((P₁.tensor P₂).tensor P₃).restrictTarget (DGFunctor.id A)) a
              ((barPair (P₃.right a) ((P₁.tensor P₂).left a) c).f
                (z ⊗ₜ[K] (barPair (P₂.right c) (P₁.left a) b).f (y ⊗ₜ[K] x)))))) =
      Trace.insertZero ((Bimodule.diagonal A).twist (O.funF.compFunctor (O.funG.compFunctor
          O.funH))) a
        (A.compL a (O.funF.obj (O.funG.obj c)) (O.funF.obj (O.funG.obj (O.funH.obj a)))
          ((O.funF.map (O.funG.obj c) (O.funG.obj (O.funH.obj a))).f
            ((O.funG.map c (O.funH.obj a)).f z))
          (A.compL a (O.funF.obj b) (O.funF.obj (O.funG.obj c))
            ((O.funF.map b (O.funG.obj c)).f y) x))) ∧
    (contractOrbit (O.funF.compFunctor O.funG) O.funH).QuasiIso ∧
    (contractOrbit O.funF (O.funG.compFunctor O.funH)).QuasiIso ∧
    (Trace.mapHom ((orbitContractBetween O.funF O.funG).tensor (Bimodule.Hom.id P₃))).QuasiIso ∧
    (Trace.mapHom ((Bimodule.Hom.id P₁).tensor (orbitContractBetween O.funG O.funH))).QuasiIso ∧
    (reassociateRelative P₁ P₂ P₃ (DGFunctor.id A)).QuasiIso := by
  rcases O.ring_coherence a b c x y z with ⟨h1, h2⟩
  rcases O.field_quasiIso with ⟨q1, q2, q3, q4, q5⟩
  exact ⟨h1, h2, q1, q2, q3, q4, q5⟩

/-- **Field-Level Quasi-Isomorphism Descent Across Gluing Operations**: given a field `K` and an
objectwise quasi-isomorphism `ψ : Bimodule.Hom P P'` (`hψ`), quasi-isomorphisms propagate through
`relativeFubiniMapLeft`, `relativeFubiniMapRight`, both sides of `exteriorFubini`,
`reassociateRelative`, `Trace.swapSeams`, and
`pantsReverseInterchange`/`fourHoledHalfTurnInterchange`. -/
theorem master_field_quasiIso_descent {K : Type} [Field K]
    {A : DGBicat K} (L : A.LeftFamily) (R : A.RightFamily)
    {p₁ q₁ p₂ q₂ : A.Conf} (y : (L.Cat q₁).Obj) (x : (R.Cat p₂).Obj)
    (y' : (L.Cat p₁).Obj) (x' : (R.Cat q₂).Obj)
    {P P' : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂)} (ψ : Bimodule.Hom P P')
    (hψ : ∀ a b, (ψ.app a b).QuasiIso)
    {concentric overlay : StrictMonoidalDGCat K}
    (M : AnnularTwoCutCoherenceMaster concentric overlay)
    (px py : RelTensorObj
      (restrictRightFamily M.annular.pantsRight
        (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.pantsLeft
        (pantsReverseSeams concentric overlay).toBicatMap))
    (fx fy : RelTensorObj
      (restrictRightFamily M.annular.fourHoledRight
        (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.fourHoledLeft
        (fourHoledHalfTurn concentric overlay).toBicatMap)) :
    (relativeFubiniMapLeft (leftModuleHomId (L.homModule y' y)) ψ
        (rightModuleHomId (R.homModule x x'))).QuasiIso ∧
      (relativeFubiniMapRight (leftModuleHomId (L.homModule y' y)) ψ
        (rightModuleHomId (R.homModule x x'))).QuasiIso ∧
      ((((Bimodule.Hom.id (L.exteriorCoefficient y)).tensor ψ).tensor
          (Bimodule.Hom.id (R.exteriorCoefficient x))).app y' x').QuasiIso ∧
      (((Bimodule.Hom.id (L.exteriorCoefficient y)).tensor
          (ψ.tensor (Bimodule.Hom.id (R.exteriorCoefficient x)))).app y' x').QuasiIso ∧
      (Trace.swapSeams M.cyclicConcentric M.cyclicOverlay).QuasiIso ∧
      ((pantsReverseInterchange concentric overlay
          M.annular.pantsRight M.annular.pantsLeft).map px py).QuasiIso ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          M.annular.fourHoledRight M.annular.fourHoledLeft).map fx fy).QuasiIso := by
  have hL : ∀ a, ((leftModuleHomId (L.homModule y' y)).app a).QuasiIso :=
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  have hR : ∀ b, ((rightModuleHomId (R.homModule x x')).app b).QuasiIso :=
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  rcases exteriorFubini_natural_quasiIso L R y x ψ hψ y' x' with ⟨heL, heR⟩
  exact ⟨relativeFubiniMapLeft_quasiIso _ ψ _ hL hψ hR,
    relativeFubiniMapRight_quasiIso _ ψ _ hL hψ hR,
    heL, heR,
    Trace.swapSeams_quasiIso M.cyclicConcentric M.cyclicOverlay,
    pantsReverseInterchange_quasiIso concentric overlay
      M.annular.pantsRight M.annular.pantsLeft px py,
    fourHoledHalfTurnInterchange_quasiIso concentric overlay
      M.annular.fourHoledRight M.annular.fourHoledLeft fx fy⟩

/-- **Combined Fifteen-Module Relative-Fubini Gluing Synthesis**: given
`G : StrictRelativeGluingMaster A` and `M : AnnularTwoCutCoherenceMaster concentric overlay` over
a commutative ring `k`, combines the strict relative gluing dg-category laws, collar-side sewing
pushforward commutation, exterior Fubini 3-cut pentagon, mixed-trace pentagon & prism,
twisted-trace identity comparison, and annular pants/four-holed interchange coherence. -/
theorem master_end_to_end_relative_fubini_gluing
    {A : DGBicat k} (G : StrictRelativeGluingMaster A)
    {concentric overlay : StrictMonoidalDGCat k}
    (M : AnnularTwoCutCoherenceMaster concentric overlay)
    (x y z w : G.relCat.Obj)
    (u : (G.relCat.Hom x y).V) (v : (G.relCat.Hom y z).V) (t : (G.relCat.Hom z w).V)
    {p₁ q₁ p₂ q₂ p₃ q₃ : A.Conf}
    (y₀ : (G.left.Cat q₁).Obj) (x₀ : (G.right.Cat p₃).Obj)
    (y' : (G.left.Cat p₁).Obj) (x' : (G.right.Cat q₃).Obj)
    (P : Bimodule (A.Cat p₁ q₁) (A.Cat p₂ q₂))
    (Q : Bimodule (A.Cat p₂ q₂) (A.Cat p₃ q₃))
    (m n : TwistedTraceObj G.bimod (SeamTwist.identity A))
    (px py : RelTensorObj
      (restrictRightFamily M.annular.pantsRight
        (pantsReverseSeams concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.pantsLeft
        (pantsReverseSeams concentric overlay).toBicatMap))
    (fx fy : RelTensorObj
      (restrictRightFamily M.annular.fourHoledRight
        (fourHoledHalfTurn concentric overlay).toBicatMap)
      (restrictLeftFamily M.annular.fourHoledLeft
        (fourHoledHalfTurn concentric overlay).toBicatMap)) :
    ((G.relCat.comp x y w).f ((G.relCat.comp y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
        (G.relCat.comp x z w).f (t ⊗ₜ[k] (G.relCat.comp x y z).f (v ⊗ₜ[k] u))) ∧
      ((G.relCat.comp x y y).f (G.relCat.id y ⊗ₜ[k] u) = u) ∧
      ((G.relCat.comp x x y).f (u ⊗ₜ[k] G.relCat.id x) = u) ∧
      (G.twistPushFunctor.compFunctor
          (bankSewing (restrictRightFamily G.right G.twistMap)
            (restrictLeftFamily G.left G.twistMap) x.1) =
        G.sewing (G.twistMap.conf x.1)) ∧
      (((exteriorFubini G.left G.right y₀ x₀ (P.tensor Q)).app y' x').QuasiIso) ∧
      ((relativeFubini (contractRight Q (G.right.homModule x₀ x')) P (G.left.homModule y' y₀)).comp
          (relativeFubini (G.right.homModule x₀ x') Q
            (contractLeft (G.left.homModule y' y₀) P)) =
        (barMapRight (contractRightAssoc P Q (G.right.homModule x₀ x'))
            (G.left.homModule y' y₀)).comp
          ((relativeFubini (G.right.homModule x₀ x') (P.tensor Q) (G.left.homModule y' y₀)).comp
            (barMap (G.right.homModule x₀ x')
              (contractLeftAssoc (G.left.homModule y' y₀) P Q)))) ∧
      ((twistedTraceHomIdentityIso G.bimod m n).QuasiIso) ∧
      ((Trace.swapSeams M.cyclicConcentric M.cyclicOverlay).QuasiIso) ∧
      ((pantsReverseInterchange concentric overlay
          M.annular.pantsRight M.annular.pantsLeft).map px py).QuasiIso ∧
      ((fourHoledHalfTurnInterchange concentric overlay
          M.annular.fourHoledRight M.annular.fourHoledLeft).map fx fy).QuasiIso :=
  ⟨relTensorComp_assoc G.right G.left x y z w u v t,
    relTensorComp_unitLater G.right G.left x y u,
    relTensorComp_unitEarlier G.right G.left x y u,
    pushRelTensor_comp_bankSewing G.twistMap G.right G.left x.1,
    exteriorFubini_app_quasiIso G.left G.right y₀ x₀ (P.tensor Q) y' x',
    relativeFubini_pentagon (G.left.homModule y' y₀) P Q (G.right.homModule x₀ x'),
    twistedTraceHomIdentityIso_quasiIso G.bimod m n,
    Trace.swapSeams_quasiIso M.cyclicConcentric M.cyclicOverlay,
    pantsReverseInterchange_quasiIso concentric overlay
      M.annular.pantsRight M.annular.pantsLeft px py,
    fourHoledHalfTurnInterchange_quasiIso concentric overlay
      M.annular.fourHoledRight M.annular.fourHoledLeft fx fy⟩

end MasterAssembly

end ExoticS4.Strict.RelativeFubiniGluingAssembly
