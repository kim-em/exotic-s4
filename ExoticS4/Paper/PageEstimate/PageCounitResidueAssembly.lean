module

public import ExoticS4.Paper.PageEstimate.CapCoend
public import ExoticS4.Paper.PageEstimate.CounitEntry
public import ExoticS4.Paper.PageEstimate.HoopDisk
public import ExoticS4.Paper.PageEstimate.HoopFractions
public import ExoticS4.Paper.PageEstimate.PlacedTranslation
public import ExoticS4.Paper.PageEstimate.PointedCounit
public import ExoticS4.Paper.PageEstimate.ResidueTest

/-!
# Page Counit, Reflected Hoop, Placed Translation, and Residue-Fiber Assembly (Paper X, Thm 11.1)

This module unifies the six remaining standalone leaves in `ExoticS4/Paper/PageEstimate/`
(`CounitEntry`, `PointedCounit`, `HoopDisk`, `HoopFractions`, `PlacedTranslation`, `ResidueTest`)
together with `CapCoend` into four coherent C11 / Theorem X:11.1 assemblies:

1. **Pointed Vacuum-Block Projection & Regular Cap Counit Compatibility (`PageCounitReduction`)**:
   proves that `regularVacuum` and `emptyPageEntry` are closed bidegree-`(0, 0)` chains, feeds
   `CounitEntry.regularCapEntry_vacuum` into `PointedCounit.LeftModule.counitVacuumComparison`
   and `counitVacuumComparison_test`, composes `regularCapEntry` with `CapCoend.capCoendComparison`
   to read the regular vacuum generator as the adjunction unit in `vacuumHom (r.comp i)`, and
   packages `pointedLayerProjection_quasiIso`, `vacuumBlockProjection_quasiIso`, and their
   `barMap` / `CohGE` transfer theorems into `PageCounitReduction`.
2. **Reflected Hoop Saddle & Paired-Torus Fraction Action (`ReflectedHoopCalculus`)**:
   bridges `HoopDisk` (`reflectedHoopDisk`, `reflectedHoopSaddle_closed`, `testedReflectedHoop`)
   with `HoopReading` (`testedVacuumMovie_sew`, `testedVacuumMovie_sewAlong`,
   `MarkedPageCollar.testSaddle_sew`, `vacuumHomMap_barPair`) and `HoopFractions`
   (`pairedTorus_reflection`, `pairedTorusInverse_mul`, `vacuumFraction_boundary`,
   `vacuumFraction_inverseAct`), proving two-sided paired-torus cancellation on `vacuumHom`,
   cohomological fraction transfer across `barTensor`, and commutation of `testedReflectedHoop`
   with the slot-algebra action.
3. **Geometric Placed-Page Translation & Upper Projector Identification**:
   extends `PlacedTranslation` (`CommonListPlacement`, `PlacedPagePaths.balancing`,
   `PlacedVolume.identifies_translated`, `upper_placed_projector`) with multiplicativity,
   residue-reduction compatibility, and central-lift transport for `CommonListPlacement.read`,
   and proves that independently read idempotent projectors on `A.first` and `A.second` satisfy
   the upper graph-action comparison across `CommonListPlacement`.
4. **Theorem X:11.1 Residue-Fiber & Character-Model Nonvanishing Bridge**:
   unifies `ResidueTest` (`residue_emptyFilling_ne_zero`, `fibre_emptyFilling_ne_zero`,
   `model_emptyFilling_ne_zero`, `character_emptyFilling_ne_zero`, `modelResidueTest_iff`,
   `exists_not_residueTest`) with `RegularModule.emptyFilling_ne_zero_of_test` into complete
   residue-fiber, nonpositive-model, and `HCharacter` nonvanishing packages.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.PageEstimate.PageCounitResidueAssembly

open DGCat Strict PageCalculation
open scoped TensorProduct

/-! ## Section 1: Pointed Vacuum-Block Projection & Regular Cap Counit Compatibility -/

section PageCounitReduction

variable {k : Type} [Field k] {L D P Q : DGCat k}

/-- Length-zero bar pairs of closed bidegree-`(0, 0)` elements are closed. -/
theorem barPair_tmul_closed {C : DGCat k} (M : C.RightModule) (N : C.LeftModule) (a : C.Obj)
    {m : (M.obj a).V} {x : (N.obj a).V} (hm : (M.obj a).d m = 0) (hx : (N.obj a).d x = 0) :
    (barTensor M N).d ((barPair M N a).f (m ⊗ₜ[k] x)) = 0 := by
  rw [← (barPair M N a).comm_apply, GComplex.tensor_d_tmul, hm, hx,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

/-- Length-zero bar pairs of bidegree-`(0, 0)` elements lie in bidegree `(0, 0)`. -/
theorem barPair_tmul_deg {C : DGCat k} (M : C.RightModule) (N : C.LeftModule) (a : C.Obj)
    {m : (M.obj a).V} {x : (N.obj a).V}
    (hm : m ∈ (M.obj a).deg 0 0) (hx : x ∈ (N.obj a).deg 0 0) :
    (barPair M N a).f (m ⊗ₜ[k] x) ∈ (barTensor M N).deg 0 0 :=
  (barPair M N a).deg_le 0 0 (GComplex.tmul_mem_tensorDeg _ _ hm hx (add_zero 0) (add_zero 0))

/-- The regular vacuum generator of `CounitEntry` is a cocycle. -/
theorem regularVacuum_closed (place : DGFunctor L D) (i : DGFunctor D P) (j : DGFunctor D Q)
    (unit : L.Obj) :
    (Bimodule.tensorObj (((Bimodule.diagonal P).restrictTarget i).restrictTarget place)
      ((Bimodule.ofFunctor j).restrictSource place)
      (i.obj (place.obj unit)) (j.obj (place.obj unit))).d
      (regularVacuum place i j unit) = 0 :=
  barPair_tmul_closed _ _ unit (Q.id_closed _) (P.id_closed _)

/-- The regular vacuum generator of `CounitEntry` has bidegree `(0, 0)`. -/
theorem regularVacuum_deg (place : DGFunctor L D) (i : DGFunctor D P) (j : DGFunctor D Q)
    (unit : L.Obj) :
    regularVacuum place i j unit ∈
      (Bimodule.tensorObj (((Bimodule.diagonal P).restrictTarget i).restrictTarget place)
        ((Bimodule.ofFunctor j).restrictSource place)
        (i.obj (place.obj unit)) (j.obj (place.obj unit))).deg 0 0 :=
  barPair_tmul_deg _ _ unit (Q.id_deg _) (P.id_deg _)

/-- The empty-page entry in the page coend is a cocycle. -/
theorem emptyPageEntry_closed (i : DGFunctor D P) (j : DGFunctor D Q) (page : D.Obj) :
    (Bimodule.tensorObj ((Bimodule.diagonal P).restrictTarget i)
      (Bimodule.ofFunctor j) (i.obj page) (j.obj page)).d
      (emptyPageEntry i j page) = 0 :=
  barPair_tmul_closed _ _ page (Q.id_closed _) (P.id_closed _)

/-- The empty-page entry in the page coend has bidegree `(0, 0)`. -/
theorem emptyPageEntry_deg (i : DGFunctor D P) (j : DGFunctor D Q) (page : D.Obj) :
    emptyPageEntry i j page ∈
      (Bimodule.tensorObj ((Bimodule.diagonal P).restrictTarget i)
        (Bimodule.ofFunctor j) (i.obj page) (j.obj page)).deg 0 0 :=
  barPair_tmul_deg _ _ page (Q.id_deg _) (P.id_deg _)

/-- Fixing the left endpoint at `i (place unit)`, the regular cap entry induces a canonical
`Q`-module comparison between the vacuum cofibers of the regular block and the page coend,
bridging `CounitEntry.regularCapEntry_vacuum` directly into
`PointedCounit.LeftModule.counitVacuumComparison` (X l.6852–6868). -/
def regularCapCounitComparison (place : DGFunctor L D) (i : DGFunctor D P) (j : DGFunctor D Q)
    (unit : L.Obj) :
    (LeftModule.cone
      ((((((Bimodule.diagonal P).restrictTarget i).restrictTarget place).tensor
          ((Bimodule.ofFunctor j).restrictSource place)).left (i.obj (place.obj unit))).ofElement
        (j.obj (place.obj unit)) (regularVacuum place i j unit)
        (regularVacuum_closed place i j unit) (regularVacuum_deg place i j unit))).Hom
      (LeftModule.cone
        (((((Bimodule.diagonal P).restrictTarget i).tensor (Bimodule.ofFunctor j)).left
            (i.obj (place.obj unit))).ofElement
          (j.obj (place.obj unit)) (emptyPageEntry i j (place.obj unit))
          (emptyPageEntry_closed i j (place.obj unit))
          (emptyPageEntry_deg i j (place.obj unit)))) :=
  LeftModule.counitVacuumComparison
    ((regularCapEntry place i j).left (i.obj (place.obj unit)))
    (j.obj (place.obj unit))
    (regularVacuum place i j unit)
    (emptyPageEntry i j (place.obj unit))
    (regularVacuum_closed place i j unit)
    (emptyPageEntry_closed i j (place.obj unit))
    (regularVacuum_deg place i j unit)
    (emptyPageEntry_deg i j (place.obj unit))
    (regularCapEntry_vacuum place i j unit)

/-- If the regular cap entry is an objectwise quasi-isomorphism at the vacuum endpoint
`i (place unit)`, then `regularCapCounitComparison` induces a quasi-isomorphism after tensoring
with any right `Q`-module `T` (X l.6860–6869). -/
theorem regularCapCounitComparison_test (place : DGFunctor L D) (i : DGFunctor D P)
    (j : DGFunctor D Q) (unit : L.Obj)
    (quasi : ∀ c, ((regularCapEntry place i j).app (i.obj (place.obj unit)) c).QuasiIso)
    (T : Q.RightModule) :
    (barMap T (regularCapCounitComparison place i j unit)).QuasiIso :=
  LeftModule.counitVacuumComparison_test
    ((regularCapEntry place i j).left (i.obj (place.obj unit)))
    (j.obj (place.obj unit))
    (regularVacuum place i j unit)
    (emptyPageEntry i j (place.obj unit))
    (regularVacuum_closed place i j unit)
    (emptyPageEntry_closed i j (place.obj unit))
    (regularVacuum_deg place i j unit)
    (emptyPageEntry_deg i j (place.obj unit))
    (regularCapEntry_vacuum place i j unit)
    quasi T

/-- Composing the regular cap entry with the normalized cap-coend comparison yields a bimodule
map from the restricted collar bar directly to the reflected cap bank `(capBank i).restrictTarget r`
(X l.6822–6831, l.6852–6866). -/
def regularCapToAdjoint (place : DGFunctor L D) (i : DGFunctor D P) {j : DGFunctor D Q}
    {r : DGFunctor Q D} (adj : NormalizedAdjunction j r) :
    ((((Bimodule.diagonal P).restrictTarget i).restrictTarget place).tensor
      ((Bimodule.ofFunctor j).restrictSource place)).Hom ((capBank i).restrictTarget r) :=
  (capCoendComparison i adj).comp (regularCapEntry place i j)

/-- On the regular vacuum generator, the composite `regularCapToAdjoint` produces the image
under `i` of the adjunction unit at `place unit` (X l.6822–6831, l.6860–6866). -/
theorem regularCapToAdjoint_vacuum (place : DGFunctor L D) (i : DGFunctor D P)
    {j : DGFunctor D Q} {r : DGFunctor Q D} (adj : NormalizedAdjunction j r) (unit : L.Obj) :
    ((regularCapToAdjoint place i adj).app (i.obj (place.obj unit)) (j.obj (place.obj unit))).f
        (regularVacuum place i j unit) =
      (i.map (place.obj unit) (r.obj (j.obj (place.obj unit)))).f
        ((adj.mateKernel.app (place.obj unit) (j.obj (place.obj unit))).f
          (Q.id (j.obj (place.obj unit)))) := by
  change ((capCoendComparison i adj).app _ _).f
      (((regularCapEntry place i j).app _ _).f (regularVacuum place i j unit)) = _
  rw [regularCapEntry_vacuum, emptyPageEntry, capCoendComparison_pair, P.compL_id]

/-- Any objectwise quasi-isomorphism of left modules transfers `CohGE d` after derived tensoring
with an arbitrary right test module `T`. -/
theorem barTensor_cohGE_iff_of_quasiIso {C : DGCat k} {X Y : C.LeftModule}
    (f : X.Hom Y) (hf : ∀ c, (f.app c).QuasiIso) (T : C.RightModule) (d : ℤ) :
    (barTensor T X).CohGE d ↔ (barTensor T Y).CohGE d := by
  have hq : (barMap T f).QuasiIso := barMap_quasiIso T f hf
  exact ⟨fun hX => GComplex.CohGE.of_surjective (barMap T f) hq.2 hX,
    fun hY => GComplex.CohGE.of_injective (barMap T f) hq.1 hY⟩

/-- **Pointed Vacuum-Block Reduction Package** (X l.6852–6869):
bundles a split vacuum inclusion `unit : V ⟶ X` with complementary remainder `remainder : X ⟶ Y`,
a filtered step `next : X ⟶ Z`, and an augmentation `aug : X ⟶ W` identifying a closed
degree-`(0, 0)` regular generator with a target empty filling. -/
structure PageCounitReduction {C : DGCat k} (V X Y Z W : C.LeftModule) where
  /-- The vacuum inclusion from the regular block. -/
  unit : V.Hom X
  /-- Projection onto the complementary length-zero blocks. -/
  remainder : X.Hom Y
  /-- The regular block is annihilated by the complementary projection. -/
  zero : ∀ c u, (remainder.app c).f ((unit.app c).f u) = 0
  /-- Retraction onto the regular block. -/
  reg : X.Hom V
  /-- Inclusion of the complementary blocks. -/
  keep : Y.Hom X
  /-- Left inverse for the regular block. -/
  reg_unit : ∀ c u, (reg.app c).f ((unit.app c).f u) = u
  /-- Right inverse for the complementary blocks. -/
  rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b
  /-- Direct-sum splitting of the length-zero stage into regular plus complementary blocks. -/
  split : ∀ c a, (unit.app c).f ((reg.app c).f a) +
    (keep.app c).f ((remainder.app c).f a) = a
  /-- Transition to the next filtration stage. -/
  next : X.Hom Z
  /-- Counit comparison map to the actual target module. -/
  aug : X.Hom W
  /-- Objectwise quasi-isomorphism witness for the counit comparison. -/
  aug_quasiIso : ∀ c, (aug.app c).QuasiIso
  /-- Base vacuum object in `C`. -/
  baseObj : C.Obj
  /-- The regular generator in the source module at `baseObj`. -/
  regular : (X.obj baseObj).V
  /-- The marked empty filling in the target module at `baseObj`. -/
  empty : (W.obj baseObj).V
  /-- The regular generator is closed. -/
  regular_closed : (X.obj baseObj).d regular = 0
  /-- The empty filling is closed. -/
  empty_closed : (W.obj baseObj).d empty = 0
  /-- The regular generator lies in bidegree `(0, 0)`. -/
  regular_deg : regular ∈ (X.obj baseObj).deg 0 0
  /-- The empty filling lies in bidegree `(0, 0)`. -/
  empty_deg : empty ∈ (W.obj baseObj).deg 0 0
  /-- The counit carries the regular generator to the empty filling. -/
  marked : (aug.app baseObj).f regular = empty

namespace PageCounitReduction

variable {C : DGCat k} {V X Y Z W : C.LeftModule} (R : PageCounitReduction V X Y Z W)

/-- At every object `c`, the positive-length pointed layer projection is a quasi-isomorphism. -/
theorem pointedLayer_quasiIso (c : C.Obj) :
    ((LeftModule.pointedLayerProjection R.unit R.next).app c).QuasiIso :=
  GComplex.pointedLayerProjection_quasiIso (R.unit.app c) (R.next.app c)

/-- At every object `c`, the length-zero vacuum-block projection is a quasi-isomorphism. -/
theorem vacuumBlock_quasiIso (c : C.Obj) :
    ((LeftModule.vacuumBlockProjection R.unit R.remainder R.zero).app c).QuasiIso :=
  GComplex.vacuumBlockProjection_quasiIso (R.unit.app c) (R.remainder.app c) (R.zero c)
    (R.reg.app c) (R.keep.app c) (R.reg_unit c) (R.rem_keep c) (R.split c)

/-- For every right test module `T`, the positive-length pointed layer agrees with the unpointed
layer on cohomology (`PointedCounit.LeftModule.pointedLayerProjection_test`). -/
theorem pointedLayer_test_quasiIso (T : C.RightModule) :
    (barMap T (LeftModule.pointedLayerProjection R.unit R.next)).QuasiIso :=
  LeftModule.pointedLayerProjection_test R.unit R.next T

/-- For every right test module `T`, the length-zero pointed cone computes the complementary
blocks on cohomology (`PointedCounit.LeftModule.vacuumBlockProjection_test`). -/
theorem vacuumBlock_test_quasiIso (T : C.RightModule) :
    (barMap T (LeftModule.vacuumBlockProjection R.unit R.remainder R.zero)).QuasiIso :=
  LeftModule.vacuumBlockProjection_test R.unit R.remainder R.zero R.reg R.keep
    R.reg_unit R.rem_keep R.split T

/-- For every right test module `T`, the marked counit identifies the regular vacuum cofiber
with the target empty-filling cofiber (`PointedCounit.LeftModule.counitVacuumComparison_test`). -/
theorem counitVacuum_test_quasiIso (T : C.RightModule) :
    (barMap T (LeftModule.counitVacuumComparison R.aug R.baseObj R.regular R.empty
      R.regular_closed R.empty_closed R.regular_deg R.empty_deg R.marked)).QuasiIso :=
  LeftModule.counitVacuumComparison_test R.aug R.baseObj R.regular R.empty
    R.regular_closed R.empty_closed R.regular_deg R.empty_deg R.marked R.aug_quasiIso T

/-- **Unified `CohGE` transfer for a `PageCounitReduction`**: for any right test module `T` and
threshold `d`, removing the regular vacuum preserves `CohGE d` on the length-zero complementary
blocks, on every positive-length layer, and across the marked counit vacuum cofiber. -/
theorem cohGE_transfer (T : C.RightModule) (d : ℤ) :
    ((barTensor T (LeftModule.cone R.unit)).CohGE d ↔ (barTensor T Y).CohGE d) ∧
    ((barTensor T (LeftModule.cone (LeftModule.pointedNext R.unit R.next))).CohGE d ↔
      (barTensor T (LeftModule.cone R.next)).CohGE d) ∧
    ((barTensor T (LeftModule.cone
        (X.ofElement R.baseObj R.regular R.regular_closed R.regular_deg))).CohGE d ↔
      (barTensor T (LeftModule.cone
        (W.ofElement R.baseObj R.empty R.empty_closed R.empty_deg))).CohGE d) := by
  have h1 := R.vacuumBlock_test_quasiIso T
  have h2 := R.pointedLayer_test_quasiIso T
  have h3 := R.counitVacuum_test_quasiIso T
  exact ⟨⟨GComplex.CohGE.of_surjective _ h1.2, GComplex.CohGE.of_injective _ h1.1⟩,
    ⟨GComplex.CohGE.of_surjective _ h2.2, GComplex.CohGE.of_injective _ h2.1⟩,
    ⟨GComplex.CohGE.of_surjective _ h3.2, GComplex.CohGE.of_injective _ h3.1⟩⟩

end PageCounitReduction

end PageCounitReduction

/-! ## Section 2: Reflected Hoop Saddle & Paired-Torus Fraction Action -/

section ReflectedHoopCalculus

open CategoryTheory Gl2 Gl2.Tangle

section HoopDiskTransport

variable {k R W : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Length-zero bar-pair evaluation of `testedReflectedHoop`: the right test coefficient is
retained while the reflected vacuum Hom is composed with the placed foam saddle
(X l.6871–6876, l.7377–7387). -/
theorem testedReflectedHoop_barPair (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ)
    {A E : DGCat k} (vacuum : A.DGFunctor E) {source target : E.Obj}
    (place : GComplex.Hom (reflectedHoopDisk D a b) (E.Hom target source))
    (N : A.RightModule) (c : A.Obj) (m : (N.obj c).V)
    (x : ((vacuumHom vacuum source).obj c).V) :
    (testedReflectedHoop D h ε vacuum place N).f
        ((barPair N (vacuumHom vacuum source) c).f (m ⊗ₜ[k] x)) =
      (barPair N (vacuumHom vacuum target) c).f
        (m ⊗ₜ[k] E.compL target source (vacuum.obj c) x
          (place.f (reflectedHoopSaddle D h ε))) :=
  vacuumHomMap_barPair vacuum (place.f (reflectedHoopSaddle D h ε))
    ((place.comm_apply _).symm.trans (reflectedHoopSaddle_closed D h ε ▸ map_zero place.f))
    (place.deg_le _ _ (reflectedHoopSaddle_deg D h ε)) N c m x

/-- Sewing commutes on the entire tested bar with `testedReflectedHoop`, preserving interior
fraction letters and the right test module `N` (X l.6817–6821, l.6833–6839, l.7377–7387). -/
theorem testedReflectedHoop_sew (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ)
    {A B E : DGCat k} (v : A.DGFunctor B) (sew : B.DGFunctor E) {source target : B.Obj}
    (place : GComplex.Hom (reflectedHoopDisk D a b) (B.Hom target source))
    (N : A.RightModule) :
    (barMap N (vacuumHomComparison v sew target)).comp
        (testedReflectedHoop D h ε v place N) =
      (testedReflectedHoop D h ε (v.comp sew) ((sew.map target source).comp place) N).comp
        (barMap N (vacuumHomComparison v sew source)) :=
  testedVacuumMovie_sew v sew place (reflectedHoopSaddle D h ε)
    (reflectedHoopSaddle_closed D h ε) (reflectedHoopSaddle_deg D h ε) N

/-- Sewing `testedReflectedHoop` along prescribed target object identifications preserves the
reflected vacuum action across the comparison square (X l.6817–6821, l.6833–6839). -/
theorem testedReflectedHoop_sewAlong (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ)
    {A B E : DGCat k} (v : A.DGFunctor B) (sew : B.DGFunctor E)
    (w : A.DGFunctor E) (hv : v.comp sew = w)
    {source target : B.Obj} {source' target' : E.Obj}
    (hs : sew.obj source = source') (ht : sew.obj target = target')
    (place : GComplex.Hom (reflectedHoopDisk D a b) (B.Hom target source))
    (N : A.RightModule) :
    let marked := (E.castHom ht hs).comp ((sew.map target source).comp place)
    (barMap N (vacuumHomComparisonAlong v sew target w target' hv ht)).comp
        (testedReflectedHoop D h ε v place N) =
      (testedReflectedHoop D h ε w marked N).comp
        (barMap N (vacuumHomComparisonAlong v sew source w source' hv hs)) :=
  testedVacuumMovie_sewAlong v sew w hv hs ht place (reflectedHoopSaddle D h ε)
    (reflectedHoopSaddle_closed D h ε) (reflectedHoopSaddle_deg D h ε) N

/-- On a `MarkedPageCollar`, the reflected foam disk saddle commutes with parallel collar sewing
for any two lifted links with empty strips (X l.6813–6821, l.6833–6839, l.7377–7387). -/
theorem testedReflectedHoop_collar_sew (D : FoamCat P k W) {a b : D.E} (h : a ≠ b) (ε : ℤˣ)
    {T : ThomModel} {A E : DGCat k} {Exterior : Type} [TopologicalSpace Exterior]
    {pt : A.Obj} {vacuum : A.DGFunctor E}
    {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}
    (H : MarkedPageCollar pt vacuum read)
    (s t : SurfaceData Exterior) (ls : FramedLift T s) (lt : FramedLift T t)
    (hs : H.annuli.HasEmptyStrips s ls) (ht : H.annuli.HasEmptyStrips t lt)
    (place : GComplex.Hom (reflectedHoopDisk D a b)
      (H.Local.Hom (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))))
    (N : A.RightModule) :
    let marked := (E.castHom (H.sew_link t lt ht) (H.sew_link s ls hs)).comp
      ((H.sew.map (H.localize.obj (H.bankPair t lt)) (H.localize.obj (H.bankPair s ls))).comp place)
    (barMap N (H.compareParallel t lt ht)).comp
        (testedReflectedHoop D h ε H.vacuum place N) =
      (testedReflectedHoop D h ε vacuum marked N).comp
        (barMap N (H.compareParallel s ls hs)) :=
  H.testSaddle_sew s t ls lt hs ht place (reflectedHoopSaddle D h ε)
    (reflectedHoopSaddle_closed D h ε) (reflectedHoopSaddle_deg D h ε) N

end HoopDiskTransport

section PairedTorusFractions

variable {W K : Type} [Field K] [CharZero K]

/-- The localized slot-algebra ring inverting all one-color paired-torus denominators at the
pin holonomy (X l.1844–1854, l.6784–6792). -/
abbrev PairedTorusSlotAlg (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K) : Type :=
  Localization (SweepAlgebra.oneColorDenominators
    (fun v => Characters.SL2.tr (holonomy v) ^ 2))

/-- The marked paired-torus generator `X (w, 0)` inside the localized slot algebra. -/
def pairedTorusElem (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K) (w : W) :
    PairedTorusSlotAlg holonomy :=
  algebraMap (MvPolynomial (W × ℤ) ℚ) (PairedTorusSlotAlg holonomy) (MvPolynomial.X (w, 0))

/-- Commutative right-cancellation of the marked paired torus by `pairedTorusInverse`. -/
theorem pairedTorus_mul_inverse (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2)) :
    pairedTorusElem holonomy w * pairedTorusInverse holonomy w generic = 1 :=
  (mul_comm _ _).trans (pairedTorusInverse_mul holonomy w generic)

/-- Reflection invariance of the paired torus together with its two-sided inverse identity
in the localized slot algebra (X l.1836–1854, l.6784–6792). -/
theorem pairedTorus_reflection_and_inverses
    (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2)) :
    Characters.SL2.tr (holonomy w)⁻¹ * Characters.SL2.tr ((holonomy w)⁻¹)⁻¹ =
        Characters.SL2.tr (holonomy w) * Characters.SL2.tr (holonomy w)⁻¹ ∧
      pairedTorusInverse holonomy w generic * pairedTorusElem holonomy w = 1 ∧
      pairedTorusElem holonomy w * pairedTorusInverse holonomy w generic = 1 :=
  ⟨pairedTorus_reflection (holonomy w),
    pairedTorusInverse_mul holonomy w generic,
    pairedTorus_mul_inverse holonomy w generic⟩

variable {k : Type} [Field k]

/-- On the reflected vacuum Hom, acting by the paired torus followed by `pairedTorusInverse`
(and vice versa) is strictly the identity (X l.6784–6792, l.6833–6839). -/
theorem vacuumHom_pairedTorus_cancel
    (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K) (w : W)
    (generic : Transcendental ℚ (Characters.SL2.tr (holonomy w) ^ 2))
    [Algebra k (PairedTorusSlotAlg holonomy)]
    {R E : DGCat k} (slot : (DGCat.ofAlgebra (k := k) (PairedTorusSlotAlg holonomy)).DGFunctor R)
    (v : R.DGFunctor E) (link : E.Obj)
    (x : (E.Hom link (v.obj (slot.obj ()))).V) :
    let a := slot.obj ()
    let L := vacuumHom v link
    L.actL a a ((slot.map () ()).f (pairedTorusInverse holonomy w generic))
        (L.actL a a ((slot.map () ()).f (pairedTorusElem holonomy w)) x) = x ∧
      L.actL a a ((slot.map () ()).f (pairedTorusElem holonomy w))
        (L.actL a a ((slot.map () ()).f (pairedTorusInverse holonomy w generic)) x) = x :=
  ⟨vacuumFraction_inverseAct slot v link
      (pairedTorusInverse holonomy w generic) (pairedTorusElem holonomy w)
      (pairedTorusInverse_mul holonomy w generic) x,
    vacuumFraction_inverseAct slot v link
      (pairedTorusElem holonomy w) (pairedTorusInverse holonomy w generic)
      (pairedTorus_mul_inverse holonomy w generic) x⟩

/-- Cohomological fraction transfer across `barTensor`: for any closed right-test element `m`
and closed vacuum-Hom element `x`, transferring an ordinary slot-algebra fraction `f` from the
left vacuum action to the right test module yields the same cohomology class in
`H (barTensor N (vacuumHom v link))` (X l.6833–6839, F l.692–701). -/
theorem vacuumFraction_cls_eq {A : Type} [Ring A] [Algebra k A] {R E : DGCat k}
    (slot : (DGCat.ofAlgebra (k := k) A).DGFunctor R) (v : R.DGFunctor E)
    (N : R.RightModule) (link : E.Obj) (f : A)
    (m : (N.obj (slot.obj ())).V) (x : (E.Hom link (v.obj (slot.obj ()))).V)
    (hm : (N.obj (slot.obj ())).d m = 0) (hx : (E.Hom link (v.obj (slot.obj ()))).d x = 0) :
    let a := slot.obj ()
    let f' := (slot.map () ()).f f
    have hf' : (R.Hom a a).d f' = 0 :=
      ((slot.map () ()).comm_apply f).symm.trans (map_zero (slot.map () ()).f)
    have hL : (E.Hom link (v.obj a)).d
        (E.compL link (v.obj a) (v.obj a) ((v.map a a).f f') x) = 0 := by
      rw [E.d_compL, ← (v.map a a).comm_apply, hf', map_zero, hx, map_zero, map_zero,
        LinearMap.zero_apply, add_zero]
    have hR : (N.obj a).d (N.actR a a m f') = 0 := by
      rw [N.d_actR, hm, hf', map_zero, map_zero, LinearMap.zero_apply, add_zero]
    (barTensor N (vacuumHom v link)).cls
        ((barPair N (vacuumHom v link) a).f
          (m ⊗ₜ[k] E.compL link (v.obj a) (v.obj a) ((v.map a a).f f') x))
        (barPair_tmul_closed N (vacuumHom v link) a hm hL) =
      (barTensor N (vacuumHom v link)).cls
        ((barPair N (vacuumHom v link) a).f (N.actR a a m f' ⊗ₜ[k] x))
        (barPair_tmul_closed N (vacuumHom v link) a hR hx) := by
  intro a f' hf' hL hR
  exact GComplex.cls_eq_of_sub_eq_d (barTensor N (vacuumHom v link))
    (barPair_tmul_closed N (vacuumHom v link) a hm hL)
    (barPair_tmul_closed N (vacuumHom v link) a hR hx)
    (crossingWord N (vacuumHom v link) m f' x)
    (vacuumFraction_boundary slot v N link f m x hm hx)

end PairedTorusFractions

/-- **Reflected Hoop & Paired-Torus Fraction Calculus** (X l.1836–1854, l.6784–6792,
l.6833–6839, l.7377–7387): packages a foam-disk saddle `D`, its marked placement `place`,
a pin holonomy `holonomy` with transcendental squared trace at `w`, and an ordinary slot
functor `slot` into `R`, unifying reflected saddle action, bar-pair evaluation, and
two-sided paired-torus fraction cancellation. -/
structure ReflectedHoopCalculus
    {k Rring W K : Type} [Field k] [CommRing Rring] [Algebra k Rring] [Invertible (2 : Rring)]
    [Field K] [CharZero K] {P : Pigments Rring} {R E : DGCat k}
    (holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K)
    [Algebra k (PairedTorusSlotAlg holonomy)] where
  /-- The foam category supporting the local reflected disk saddle. -/
  disk : FoamCat P k W
  /-- First active edge of the foam saddle. -/
  edgeA : disk.E
  /-- Second active edge of the foam saddle. -/
  edgeB : disk.E
  /-- Distinctness of the two saddle edges. -/
  edges_ne : edgeA ≠ edgeB
  /-- Integral orientation sign of the foam saddle. -/
  sign : ℤˣ
  /-- Chosen marked pin whose squared holonomy trace is transcendental over `ℚ`. -/
  pin : W
  /-- Transcendence of the squared holonomy trace at `pin`. -/
  generic : Transcendental ℚ (Characters.SL2.tr (holonomy pin) ^ 2)
  /-- Ordinary slot-algebra placement at the vacuum of `R`. -/
  slot : (DGCat.ofAlgebra (k := k) (PairedTorusSlotAlg holonomy)).DGFunctor R
  /-- Reflected vacuum functor from `R` into the ambient dg category `E`. -/
  vacuum : R.DGFunctor E
  /-- Reflected source link object in `E`. -/
  source : E.Obj
  /-- Reflected target link object in `E`. -/
  target : E.Obj
  /-- Marked placement of the reflected foam disk Hom into `E.Hom target source`. -/
  place : GComplex.Hom (reflectedHoopDisk disk edgeA edgeB) (E.Hom target source)

namespace ReflectedHoopCalculus

variable {k Rring W K : Type} [Field k] [CommRing Rring] [Algebra k Rring]
  [Invertible (2 : Rring)] [Field K] [CharZero K] {P : Pigments Rring} {R E : DGCat k}
  {holonomy : W → Matrix.SpecialLinearGroup (Fin 2) K}
  [Algebra k (PairedTorusSlotAlg holonomy)]
  (H : ReflectedHoopCalculus (k := k) (Rring := Rring) (P := P) (R := R) (E := E) holonomy)

/-- The placed reflected saddle arrow in `E.Hom target source`. -/
def placedSaddle : (E.Hom H.target H.source).V :=
  H.place.f (reflectedHoopSaddle H.disk H.edges_ne H.sign)

/-- The placed reflected saddle is closed. -/
theorem placedSaddle_closed : (E.Hom H.target H.source).d H.placedSaddle = 0 :=
  (H.place.comm_apply _).symm.trans
    (reflectedHoopSaddle_closed H.disk H.edges_ne H.sign ▸ map_zero _)

/-- The placed reflected saddle has bidegree `(0, 0)`. -/
theorem placedSaddle_deg : H.placedSaddle ∈ (E.Hom H.target H.source).deg 0 0 :=
  H.place.deg_le _ _ (reflectedHoopSaddle_deg H.disk H.edges_ne H.sign)

/-- The tested reflected hoop chain map on any right `R`-module `N`. -/
def testedMap (N : R.RightModule) :
    GComplex.Hom (barTensor N (vacuumHom H.vacuum H.source))
      (barTensor N (vacuumHom H.vacuum H.target)) :=
  testedReflectedHoop H.disk H.edges_ne H.sign H.vacuum H.place N

/-- Pre-composition with the placed reflected hoop saddle commutes strictly with the left
action of any slot-algebra element `f`, including `pairedTorusInverse` and `pairedTorusElem`
(X l.6833–6839, l.6871–6876). -/
theorem saddle_comm_slotAct (f : PairedTorusSlotAlg holonomy)
    (x : (E.Hom H.source (H.vacuum.obj (H.slot.obj ()))).V) :
    let a := H.slot.obj ()
    let f' := (H.slot.map () ()).f f
    E.compL H.target H.source (H.vacuum.obj a)
        ((vacuumHom H.vacuum H.source).actL a a f' x) H.placedSaddle =
      (vacuumHom H.vacuum H.target).actL a a f'
        (E.compL H.target H.source (H.vacuum.obj a) x H.placedSaddle) :=
  E.compL_assoc H.target H.source (H.vacuum.obj (H.slot.obj ()))
    (H.vacuum.obj (H.slot.obj ())) H.placedSaddle x
    ((H.vacuum.map (H.slot.obj ()) (H.slot.obj ())).f ((H.slot.map () ()).f f))

/-- Applying the paired torus and its inverse on `vacuumHom` commutes with `testedMap` on
length-zero bar pairs and recovers the original tested saddle image. -/
theorem testedMap_pairedTorus_cancel (N : R.RightModule)
    (m : (N.obj (H.slot.obj ())).V)
    (x : (E.Hom H.source (H.vacuum.obj (H.slot.obj ()))).V) :
    let a := H.slot.obj ()
    let L := vacuumHom H.vacuum H.source
    let inv := (H.slot.map () ()).f (pairedTorusInverse holonomy H.pin H.generic)
    let tor := (H.slot.map () ()).f (pairedTorusElem holonomy H.pin)
    (H.testedMap N).f
        ((barPair N L a).f (m ⊗ₜ[k] L.actL a a inv (L.actL a a tor x))) =
      (barPair N (vacuumHom H.vacuum H.target) a).f
        (m ⊗ₜ[k] E.compL H.target H.source (H.vacuum.obj a) x H.placedSaddle) := by
  dsimp only
  rw [(vacuumHom_pairedTorus_cancel holonomy H.pin H.generic H.slot H.vacuum H.source x).1]
  exact testedReflectedHoop_barPair H.disk H.edges_ne H.sign H.vacuum H.place N
    (H.slot.obj ()) m x

end ReflectedHoopCalculus

end ReflectedHoopCalculus

/-! ## Section 3: Geometric Placed-Page Translation & Upper Projector Identification -/

section PlacedTranslationAssembly

variable {k : Type} [Field k]

/-- On cohomology, `CommonListPlacement.read` preserves composition of translated arrows
(F l.2136–2142, X l.7997–8001). -/
theorem commonListPlacement_read_comp {C U D V : DGCat k}
    {I : CutColorInclusion C U} {J : CutColorInclusion D V} {F : DGFunctor C D}
    (H : CommonListPlacement I J F) (a b c : C.Obj)
    (g : (U.Hom (I.incl.obj b) (I.incl.obj c)).H)
    (f : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    H.read a c ((H.placed.map _ _).mapH ((U.comp _ _ _).mapH₂ g f)) =
      (V.comp _ _ _).mapH₂ (H.read b c ((H.placed.map _ _).mapH g))
        (H.read a b ((H.placed.map _ _).mapH f)) := by
  rw [H.read_map, H.read_map, H.read_map]
  exact I.toColorHomMarking.arrow_comp J.toColorHomMarking F a b c g f

/-- Reading an independently placed arrow commutes with the marked reduction on every Hom corner
(X l.7739–7745, l.7997–8001). -/
theorem commonListPlacement_read_reduction {C U D V : DGCat k}
    {I : CutColorInclusion C U} {J : CutColorInclusion D V} {F : DGFunctor C D}
    (H : CommonListPlacement I J F) (a b : C.Obj)
    (x : (U.Hom (I.incl.obj a) (I.incl.obj b)).H) :
    J.toColorHomMarking.reduction (F.obj a) (F.obj b)
        (H.read a b ((H.placed.map _ _).mapH x)) =
      (F.map a b).mapH (I.toColorHomMarking.reduction a b x) := by
  rw [H.read_map]
  exact I.toColorHomMarking.reduction_arrow J.toColorHomMarking F a b x

/-- Reading an independently placed arrow carries a central lift at `a` to the central lift of
its image at `F a` (X l.8050–8053, l.8086–8087). -/
theorem commonListPlacement_read_liftClass {C U D V : DGCat k}
    {I : CutColorInclusion C U} {J : CutColorInclusion D V} {F : DGFunctor C D}
    (H : CommonListPlacement I J F) (a : C.Obj) (p : (C.Hom a a).H) :
    H.read a a ((H.placed.map _ _).mapH (I.toColorHomMarking.liftClass a p)) =
      J.toColorHomMarking.liftClass (F.obj a) ((F.map a a).mapH p) := by
  rw [H.read_map]
  exact I.toColorHomMarking.arrow_liftClass J.toColorHomMarking F a p

variable [CharZero k]

/-- Any independently read translated idempotent whose reduced residue matches a `PlacedVolume`
projector is mapped by `CommonListPlacement.read` to the lifted target projector under a
`PlacedVolume.Transport` (X l.8050–8059, l.8081–8087). -/
theorem commonListPlacement_read_translated_projector {C U D V : DGCat k}
    {I : CutColorInclusion C U} {J : CutColorInclusion D V} {F : DGFunctor C D}
    (H : CommonListPlacement I J F)
    (volC : PlacedVolume C) (volD : PlacedVolume D) (tr : volC.Transport volD F)
    (χ : Bool) (a : C.Obj) (q : (U.Hom (I.incl.obj a) (I.incl.obj a)).H)
    (hq : (U.comp _ _ _).mapH₂ q q = q)
    (hres : (I.layers a a).reduce.mapH q = (I.residue a a).mapH (volC.projector χ a)) :
    H.read a a ((H.placed.map _ _).mapH q) =
      J.toColorHomMarking.liftClass (F.obj a) (volD.projector χ (F.obj a)) := by
  rw [volC.identifies_translated I χ a q hq hres,
    commonListPlacement_read_liftClass H, tr.map_projector]

/-- **Upper Placed-Projector Identification from Independent Idempotents**
(X l.8050–8087): if `q₁` at `a` and `q₂` at `d` are independently read idempotent classes
whose placed residues match `first.projector χ a` and `second.projector χ d`, then on every
target Hom corner `x`, left composition with `q₂` agrees with right composition with the
common-list reading of `q₁` along `A.upper`. -/
theorem upper_placed_projector_of_idempotents
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
    {P : PageEstimate M} {A : UnprojectedDiagram P} {U V : DGCat k}
    (I : CutColorInclusion A.first U) (J : CutColorInclusion A.second V)
    (H : CommonListPlacement I J A.upper)
    (first : PlacedVolume A.first) (second : PlacedVolume A.second)
    (comparison : first.Transport second A.upper) (χ : Bool)
    (a : A.first.Obj) (d : A.second.Obj)
    (q₁ : (U.Hom (I.incl.obj a) (I.incl.obj a)).H)
    (hq₁ : (U.comp _ _ _).mapH₂ q₁ q₁ = q₁)
    (hres₁ : (I.layers a a).reduce.mapH q₁ = (I.residue a a).mapH (first.projector χ a))
    (q₂ : (V.Hom (J.incl.obj d) (J.incl.obj d)).H)
    (hq₂ : (V.comp _ _ _).mapH₂ q₂ q₂ = q₂)
    (hres₂ : (J.layers d d).reduce.mapH q₂ = (J.residue d d).mapH (second.projector χ d))
    (x : (V.Hom (J.incl.obj (A.upper.obj a)) (J.incl.obj d)).H) :
    (V.comp _ _ _).mapH₂ q₂ x =
      (V.comp _ _ _).mapH₂ x (H.read a a ((H.placed.map _ _).mapH q₁)) := by
  rw [first.identifies_translated I χ a q₁ hq₁ hres₁,
    second.identifies_translated J χ d q₂ hq₂ hres₂, H.read_map]
  exact upper_placed_projector I J first second comparison χ a d x

/-- **Geometric Placed-Page Translation Package** (X l.7972–8014, l.8050–8087):
packages the common-list readings of the two unprojected paths of (13.1) together with the
common-list reading of `A.upper` and the placed seam-volume transport between `A.first` and
`A.second`. -/
structure PlacedPageTranslationPackage
    {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
    {P : PageEstimate M} (A : UnprojectedDiagram P)
    {U₀ V₀ U₁ V₁ : DGCat k}
    (I₀ : CutColorInclusion P.Fp U₀) (J₀ : CutColorInclusion M.Rf V₀)
    (I₁ : CutColorInclusion A.first U₁) (J₁ : CutColorInclusion A.second V₁) where
  /-- Common-list placements for the upper and lower paths of diagram (13.1). -/
  paths : PlacedPagePaths A I₀ J₀
  /-- Common-list placement for the first upper arrow `A.upper : A.first ⟶ A.second`. -/
  upperArrow : CommonListPlacement I₁ J₁ A.upper
  /-- Placed seam-sheet volume at the first upper vertex. -/
  firstVolume : PlacedVolume A.first
  /-- Placed seam-sheet volume at the second upper vertex. -/
  secondVolume : PlacedVolume A.second
  /-- Local seam-sheet and trace transport along `A.upper`. -/
  transport : firstVolume.Transport secondVolume A.upper

namespace PlacedPageTranslationPackage

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}
  {P : PageEstimate M} {A : UnprojectedDiagram P} {U₀ V₀ U₁ V₁ : DGCat k}
  {I₀ : CutColorInclusion P.Fp U₀} {J₀ : CutColorInclusion M.Rf V₀}
  {I₁ : CutColorInclusion A.first U₁} {J₁ : CutColorInclusion A.second V₁}
  (T : PlacedPageTranslationPackage A I₀ J₀ I₁ J₁)

/-- The upper and lower independently translated paths agree on the common balancing diagonal of
(13.1) on every Hom class (`PlacedPagePaths.balancing`). -/
theorem paths_balancing (a b : P.Fp.Obj) (x : (U₀.Hom (I₀.incl.obj a) (I₀.incl.obj b)).H) :
    let Q := A.balancing
    (Q.first.app a b).dualNumbers.mapH
        ((J₀.toColorHomMarking.coord _ _).symm
          (T.paths.upper.read a b ((T.paths.upper.placed.map _ _).mapH x))) =
      (Q.second.app a b).dualNumbers.mapH
        ((J₀.toColorHomMarking.coord _ _).symm
          (T.paths.lower.read a b ((T.paths.lower.placed.map _ _).mapH x))) :=
  T.paths.balancing a b x

/-- The upper arrow reading matches the lifted signed projectors on every target Hom corner
(`upper_placed_projector`). -/
theorem upper_projector_graph (χ : Bool) (a : A.first.Obj) (d : A.second.Obj)
    (x : (V₁.Hom (J₁.incl.obj (A.upper.obj a)) (J₁.incl.obj d)).H) :
    (V₁.comp _ _ _).mapH₂
        (J₁.toColorHomMarking.liftClass d (T.secondVolume.projector χ d)) x =
      (V₁.comp _ _ _).mapH₂ x
        (T.upperArrow.read a a
          ((T.upperArrow.placed.map _ _).mapH
            (I₁.toColorHomMarking.liftClass a (T.firstVolume.projector χ a)))) := by
  rw [T.upperArrow.read_map]
  exact upper_placed_projector I₁ J₁ T.firstVolume T.secondVolume T.transport χ a d x

/-- Any pair of independently read idempotents matching the source and target volume residues
intertwines every target Hom corner along `T.upperArrow`. -/
theorem upper_idempotent_graph (χ : Bool) (a : A.first.Obj) (d : A.second.Obj)
    (q₁ : (U₁.Hom (I₁.incl.obj a) (I₁.incl.obj a)).H)
    (hq₁ : (U₁.comp _ _ _).mapH₂ q₁ q₁ = q₁)
    (hres₁ : (I₁.layers a a).reduce.mapH q₁ =
      (I₁.residue a a).mapH (T.firstVolume.projector χ a))
    (q₂ : (V₁.Hom (J₁.incl.obj d) (J₁.incl.obj d)).H)
    (hq₂ : (V₁.comp _ _ _).mapH₂ q₂ q₂ = q₂)
    (hres₂ : (J₁.layers d d).reduce.mapH q₂ =
      (J₁.residue d d).mapH (T.secondVolume.projector χ d))
    (x : (V₁.Hom (J₁.incl.obj (A.upper.obj a)) (J₁.incl.obj d)).H) :
    (V₁.comp _ _ _).mapH₂ q₂ x =
      (V₁.comp _ _ _).mapH₂ x (T.upperArrow.read a a ((T.upperArrow.placed.map _ _).mapH q₁)) :=
  upper_placed_projector_of_idempotents I₁ J₁ T.upperArrow T.firstVolume T.secondVolume
    T.transport χ a d q₁ hq₁ hres₁ q₂ hq₂ hres₂ x

end PlacedPageTranslationPackage

end PlacedTranslationAssembly

/-! ## Section 4: Theorem X:11.1 Residue-Fiber & Character-Model Nonvanishing Bridge -/

section ResidueNonvanishingBridge

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

/-- Existence of any augmentation `ε : R'_o ⟶ κ` to a nontrivial algebra already forces the
empty filling `k_O` not to be a coboundary in `K_O(e)_o`, without any hypothesis on the regular
module of `R'_o` (bridging `ResidueModule` and `RegularModule.emptyFilling_ne_zero_of_test`). -/
theorem emptyFilling_not_coboundary_of_augmentation (P : PageEstimate M)
    {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3 :=
  P.emptyFilling_ne_zero_of_test ε.residueModule ε.residueModule_cohGE
    ((ε.residueModule.obj P.pt3o).cls (ε.residueOne P.pt3o) (ε.residueOne_closed P.pt3o))
    (ε.residueOne_mem P.pt3o) (ε.residueOne_ne_zero P.pt3o h1)

/-- **Complete Residue-Fiber Nonvanishing Package for Theorem X:11.1**
(X l.6741–6757, l.6842–6868): bundles the labelwise `(T-res)` bound, the `δ ≥ 0` bounds on the
derived fibres of both the cap and the vacuum cofibre, nonvanishing of `1 ⊗ k_O` in the derived
fibre, and non-coboundary survival of `k_O` in `K_O(e)_o`. -/
structure ResidueNonvanishingPackage (P : PageEstimate M)
    {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) : Prop where
  /-- `(T-res)` holds at every pair of page labels. -/
  labelTest : ∀ l, P.ResidueTest ε l
  /-- The derived fibre of the vacuum cofibre has no cohomology in negative `δ`. -/
  coneCohGE : (barTensor ε.residueModule (LeftModule.cone
    ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed P.kO3_deg))).CohGE 0
  /-- The derived fibre of the cap `K_O(e)_o` has no cohomology in negative `δ`. -/
  capCohGE : (barTensor ε.residueModule (P.omit3o.restrictLeft S.Kmod)).CohGE 0
  /-- The empty filling `1 ⊗ k_O` is nonzero in the derived fibre `κ ⊗^L_{R'_o} K_O(e)_o`. -/
  fibreNonzero : barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o
    (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0
  /-- The empty filling `k_O` is not a coboundary in `K_O(e)_o`. -/
  notCoboundary : ¬ ∃ w, ((P.omit3o.restrictLeft S.Kmod).obj P.pt3o).d w = P.kO3

/-- **Theorem X:11.1 produces a complete `ResidueNonvanishingPackage`** at every augmentation
`ε : R'_o ⟶ κ` to a nontrivial algebra `κ`. -/
theorem residueNonvanishingPackage_of_pageEstimate (P : PageEstimate M)
    {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ResidueNonvanishingPackage P ε where
  labelTest := P.residueTest ε
  coneCohGE := P.residue_cone_cohGE ε (P.residueTest ε)
  capCohGE := P.residue_cap_cohGE ε (P.residueTest ε)
  fibreNonzero := P.fibre_emptyFilling_ne_zero ε h1
  notCoboundary := emptyFilling_not_coboundary_of_augmentation P ε h1

/-- **Conditional Lemma X:11.2 + refutation equivalence at a residue augmentation**:
if `(T-res)` holds at every label, then the cap fibre, cofibre fibre, and `1 ⊗ k_O ≠ 0` all
follow; conversely, vanishing of `1 ⊗ k_O` in the fibre exhibits a failing label
(`ResidueTest.exists_not_residueTest`). -/
theorem residueTest_iff_witnesses (P : PageEstimate M)
    {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ((∀ l, P.ResidueTest ε l) →
      (barTensor ε.residueModule (LeftModule.cone
        ((P.omit3o.restrictLeft S.Kmod).ofElement P.pt3o P.kO3 P.kO3_closed P.kO3_deg))).CohGE 0 ∧
      (barTensor ε.residueModule (P.omit3o.restrictLeft S.Kmod)).CohGE 0 ∧
      barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o
        (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0) ∧
    (barClass ε.residueModule (P.omit3o.restrictLeft S.Kmod) P.pt3o
        (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg = 0 →
      ∃ l, ¬ P.ResidueTest ε l) :=
  ⟨fun h => ⟨P.residue_cone_cohGE ε h, P.residue_cap_cohGE ε h,
      P.residue_emptyFilling_ne_zero ε h1 h⟩,
    P.exists_not_residueTest ε h1⟩

/-- **Nonpositive-Model Residue Nonvanishing Package** (X l.6877–6881):
packages strictness of `nonpositiveModelIncl`, labelwise `ModelResidueTest`, its derived
change-of-rings equivalence (`modelResidueTest_iff`), cap and cofibre `CohGE 0` over the
nonpositive model, and nonvanishing of `1 ⊗ k_O` in the model fibre. -/
structure ModelNonvanishingPackage (P : PageEstimate M)
    {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ)) : Prop where
  /-- The inclusion `τ_{≤0} R'_o ⟶ R'_o` is strict. -/
  inclStrict : P.R3o.nonpositiveModelIncl.IsStrict
  /-- `(T-res)` holds over the nonpositive model at every page label. -/
  modelLabelTest : ∀ l, P.ModelResidueTest ε l
  /-- Equivalently, `(T-res)` holds for the derived induction of `ε.residueModule` to `R'_o`. -/
  inducedLabelTest : ∀ l,
    (barTensor (P.R3o.nonpositiveModelIncl.induceRight ε.residueModule) (P.test l)).CohGE 0
  /-- The derived model fibre of the restricted cap has no cohomology in negative `δ`. -/
  modelCapCohGE : (barTensor ε.residueModule
    ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod)).CohGE 0
  /-- The derived model fibre of the restricted vacuum cofibre has no cohomology in
  negative `δ`. -/
  modelConeCohGE : (barTensor ε.residueModule
    (LeftModule.cone (((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod).ofElement
      P.pt3o P.kO3 P.kO3_closed P.kO3_deg))).CohGE 0
  /-- The empty filling `1 ⊗ k_O` is nonzero in the derived model fibre. -/
  modelFibreNonzero : barClass ε.residueModule
    ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) P.pt3o
    (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0

/-- **Theorem X:11.1 over the nonpositive model**: assuming Hom cohomology of `R'_o` lies in
`h ≤ 0`, every augmentation `ε : τ_{≤0} R'_o ⟶ κ` to a nontrivial algebra produces a full
`ModelNonvanishingPackage`. -/
theorem modelNonvanishingPackage_of_pageEstimate (P : PageEstimate M)
    (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0) {κ : Type} [Ring κ] [Algebra k κ]
    (ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0) :
    ModelNonvanishingPackage P ε where
  inclStrict := P.nonpositiveModelIncl_strict hR
  modelLabelTest := P.modelResidueTest hR ε
  inducedLabelTest l := (P.modelResidueTest_iff ε l).mp (P.modelResidueTest hR ε l)
  modelCapCohGE := by
    let eqv : (P.R3o.nonpositiveModelIncl.restrictLeft (P.omit3o.restrictLeft S.Kmod)).Hom
        ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) :=
      { app := fun _ => GComplex.Hom.id _
        natural := fun _ _ _ _ => rfl }
    exact (barTensor_cohGE_iff_of_quasiIso eqv
      (fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
      ε.residueModule 0).mp
      ((P.thm_11_1.1.restrictAlongStrict P.R3o.nonpositiveModelIncl Function.surjective_id
        (P.nonpositiveModelIncl_strict hR)) ε.residueModule ε.residueModule_cohGE)
  modelConeCohGE :=
    (LeftModule.cone_ofElement_restrict_of_strict P.R3o.nonpositiveModelIncl
      Function.surjective_id (P.nonpositiveModelIncl_strict hR) P.omit3o S.Kmod P.pt3o
      P.kO3 P.kO3_closed P.kO3_deg P.thm_11_1.2) ε.residueModule ε.residueModule_cohGE
  modelFibreNonzero := P.model_emptyFilling_ne_zero hR ε h1

/-- **Theorem X:11.1 at a point of `Spec H^{0,0}(R'_o)`** (X l.6877–6881):
assuming the two bounds `CohHLE 0` and `CohGE 0` on `R'_o`, every character `X` of
`H^{0,0}(τ_{≤0} R'_o)` into a nontrivial algebra `κ` induces an augmentation carrying a full
`ModelNonvanishingPackage`, including `character_emptyFilling_ne_zero`. -/
theorem characterNonvanishingPackage_of_pageEstimate (P : PageEstimate M)
    (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0) (hpos : ∀ a b, (P.R3o.Hom a b).CohGE 0)
    {κ : Type} [Ring κ] [Algebra k κ]
    (X : HCharacter P.R3o.nonpositiveModel κ) (h1 : (1 : κ) ≠ 0) :
    ModelNonvanishingPackage P
      (X.toFunctor P.R3o.nonpositiveModel_nonpositive
        (P.R3o.nonpositiveModel_Hdeg_eq_bot hpos)) :=
  modelNonvanishingPackage_of_pageEstimate P hR _ h1

/-- **Master Theorem X:11.1 Residue-Fibre, Model-Fibre, and Character Nonvanishing Summary**:
unifies `ResidueTest` (`residue_emptyFilling_ne_zero`, `fibre_emptyFilling_ne_zero`,
`model_emptyFilling_ne_zero`, `character_emptyFilling_ne_zero`) across every augmentation of
`R'_o`, every augmentation of `τ_{≤0} R'_o`, and every character of `H^{0,0}(τ_{≤0} R'_o)`. -/
theorem thm_11_1_residue_character_bridge (P : PageEstimate M)
    (hR : ∀ a b, (P.R3o.Hom a b).CohHLE 0) (hpos : ∀ a b, (P.R3o.Hom a b).CohGE 0)
    {κ : Type} [Ring κ] [Algebra k κ] (h1 : (1 : κ) ≠ 0) :
    (∀ ε : DGFunctor P.R3o (ofAlgebra κ), ResidueNonvanishingPackage P ε) ∧
    (∀ ε : DGFunctor P.R3o.nonpositiveModel (ofAlgebra κ), ModelNonvanishingPackage P ε) ∧
    (∀ X : HCharacter P.R3o.nonpositiveModel κ,
      let ε := X.toFunctor P.R3o.nonpositiveModel_nonpositive
        (P.R3o.nonpositiveModel_Hdeg_eq_bot hpos)
      ModelNonvanishingPackage P ε ∧
        barClass ε.residueModule
          ((P.R3o.nonpositiveModelIncl.comp P.omit3o).restrictLeft S.Kmod) P.pt3o
          (ε.residueOne P.pt3o) P.kO3 (ε.residueOne_closed P.pt3o) P.kO3_closed P.kO3_deg ≠ 0) :=
  ⟨fun ε => residueNonvanishingPackage_of_pageEstimate P ε h1,
    fun ε => modelNonvanishingPackage_of_pageEstimate P hR ε h1,
    fun X => ⟨characterNonvanishingPackage_of_pageEstimate P hR hpos X h1,
      P.character_emptyFilling_ne_zero hR hpos X h1⟩⟩

end ResidueNonvanishingBridge

end ExoticS4.PageEstimate.PageCounitResidueAssembly
