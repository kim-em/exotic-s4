/-
Signed collared-cut reading, reflected-mate cylinder stacking, lifted-collar vacuum
extension & annular bend straightening, and bent-core planar cut intertwiner &
slot-bar obstruction assembly (Geometric Foundation #1; F l.254–266, 532–576,
692–713, 943–987, 1515–1545, 2669–2717; X l.1796–1806, 2675–2687, 2874–2905,
3982–4033).
-/
import ExoticS4.Lib.Gluing.AnnularBendGraph
import ExoticS4.Lib.Gluing.BankOrder
import ExoticS4.Lib.Gluing.MarkedBankSewing
import ExoticS4.Lib.Gluing.MarkedCylinderHom
import ExoticS4.Lib.Gluing.MarkedExcision
import ExoticS4.Lib.Gluing.MarkedExcisionReading
import ExoticS4.Lib.Gluing.OmittedDiskLift
import ExoticS4.Lib.Gluing.ReflectedBankStack
import ExoticS4.Lib.Gluing.RelativeLift
import ExoticS4.Paper.NeutralSewing.AppendedHom
import ExoticS4.Paper.NeutralSewing.SlotBarRegression
import ExoticS4.Paper.PlanarHom.BentCoreBoundary
import ExoticS4.Paper.PlanarHom.BlueEndpointGrid
import ExoticS4.Paper.PlanarHom.MatchingForms

/-!
# Signed Collared-Cut Assembly (Geometric Foundation #1)

This module assembles the signed Hom comparison on an actual collared cut together
with its four geometric and homological pillars (blueprint `GEOMETRIC-INPUTS.md`
Foundation #1; F l.254–266, 532–576, 692–713, 943–987, 1515–1545, 2669–2717;
X l.1796–1806, 2675–2687, 2874–2905, 3982–4033):

1. **Signed Collared-Cut Reading & Recut Package (`SignedCollaredCutPackage`,
   `RecutComparison`)**: Packages `MarkedBanks.Reading` and its finite cone
   `Reduction` into `MarkedExcision`, connects `MarkedExcision.HomReading`
   (`AppendedHom`) with `MarkedCylinderHom.insertAtEnds` and `Reading.excision_insert`,
   proves that `compareHom_pair` and `compareRecut_pair` evaluate directly to the
   geometric length-zero placement `reading.place`, and transports `Hdeg h q`
   equivalences, `finrank`, `CohHLE`, and `CohGE` across recut comparisons via
   `cohHLE_of_recut` and `cohHLE_of_nonpositive_recut`.
2. **Reflected-Mate & Cylinder Stacking Coherence (`collaredCut_reflected_cylinder_stack`,
   `positiveBank_capOrder_coherence`)**: Lifts `MarkedExcision.insert_stack` to actual
   cut-tangle Homs (`insertAtEnds_stack`), combines `MarkedCylinderHom`,
   `MarkedBankSewing`, `ReflectedBankStack`, `CollarTransport`, and `BankOrder` to
   establish Foundation #1's First Lemma: straight product cylinders map to the
   identity and constant Thom transport, crossing profiles cannot equal `vacuumProfile`,
   reflected mates reverse both horizontal band stacking and Thom lift transport with
   signed Koszul composition, and wholly positive fillings preserve cap-pairing order.
3. **Relative Lift, Omitted-Disk Vacuum Extension & Annular Bend Straightening
   (`liftedCollar_unified_comparison`)**: Upgrades `RelativeLift.deckSumToTransportSum`
   to a bigraded quasi-isomorphism with pullback displacement coherence, couples
   order-independent omitted-disk vacuum extension (`OmittedDiskLift`) with intermediate
   bank restriction, and pulls both restoration orders through the straightened annular
   bend family (`AnnularBendGraph`) while fixing product collars and commuting with
   angular reflection.
4. **Bent-Core Planar Cut Intertwiner & Slot-Bar Obstruction
   (`bentCore_planarCut_and_slotObstruction_assembly`)**: Wires `BentCoreBoundary`
   directly into `BlueEndpointGrid` (so the same braid word moving incoming blue
   endpoints to even slots preserves finite-cut grid winding and sign readings),
   evaluates `MatchingForms.cutIntertwiner` on the bent-core boundary word with
   `GL₂` determinant equivariance and linear independence, and lifts
   `SlotBarRegression.seamZeroSix_no_raw_match_projection` to rule out any raw-match
   chain factorization through an arbitrary target complex.
-/

noncomputable section

namespace ExoticS4.PlanarHom.SignedCollaredCutAssembly

open ExoticS4 DGCat Strict
open scoped TensorProduct Topology unitInterval Manifold ContDiff

/-! ## Section 1: Signed collared-cut reading and recut package -/

section SignedCutReading

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}

/-- Complete local chain-reading and finite cone-cancellation data on a marked
collared cut, producing a `MarkedExcision` functor into the face theory
(F l.254–266, 561–576). -/
structure SignedCollaredCutPackage (B : MarkedBanks k T C) (F : FaceTheory k o cut T) where
  /-- The local multilinear bank reading into the face Hom complexes. -/
  reading : B.Reading F
  /-- Finite cone cancellation on every pair of relative bank objects. -/
  reduce : ∀ x y, reading.Reduction x y

namespace SignedCollaredCutPackage

variable {B : MarkedBanks k T C} {F : FaceTheory k o cut T}
  (pkg : SignedCollaredCutPackage B F)

/-- The marked relative excision constructed from the signed reading and cone
reductions (F l.254–266, 561–576). -/
def excision : MarkedExcision F C :=
  pkg.reading.excision pkg.reduce

/-- Build an `AppendedHom.HomReading` for any actual cut tangle from its
product-collared reading (F l.245–266). -/
def homReading {t : F.Link} (p : B.bands.Conf)
    (neg : S.PieceTangle .neg (B.profile p)) (pos : S.PieceTangle .pos (B.profile p))
    (h : C.Reading t (B.profile p) neg pos) : MarkedExcision.HomReading pkg.excision t where
  profile := p
  negative := neg
  positive := pos
  reading := h

/-- The relative object of `homReading` coincides definitionally with
`MarkedExcision.readingObj` (F l.254–262). -/
theorem homReading_obj_eq {t : F.Link} (p : B.bands.Conf)
    (neg : S.PieceTangle .neg (B.profile p)) (pos : S.PieceTangle .pos (B.profile p))
    (h : C.Reading t (B.profile p) neg pos) :
    (pkg.homReading p neg pos h).obj = pkg.excision.readingObj p neg pos := rfl

/-- The marked Hom comparison is a quasi-isomorphism on any pair of collared
readings of actual cut tangles (F l.254–266, 561–576). -/
theorem compareHom_quasiIso {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b) :
    (x.compareHom y).QuasiIso :=
  x.compareHom_quasiIso y

/-- Evaluating `compareHom` at a length-zero geometric band pair agrees with both
`MarkedCylinderHom.insertAtEnds` and the geometric placement `reading.place`
(F l.263–266, 561–576). -/
theorem compareHom_pair_eq_place {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b)
    (band : C.BandTangle (B.profile x.profile) (B.profile y.profile))
    (m : ((x.right y).obj (B.bandObj _ _ band)).V)
    (n : ((x.left y).obj (B.bandObj _ _ band)).V) :
    (x.compareHom y).f
        ((barPair (x.right y) (x.left y) (B.bandObj _ _ band)).f (m ⊗ₜ[k] n)) =
      (pkg.excision.insertAtEnds x.reading y.reading band).f (m ⊗ₜ[k] n) ∧
    (x.compareHom y).f
        ((barPair (x.right y) (x.left y) (B.bandObj _ _ band)).f (m ⊗ₜ[k] n)) =
      (F.C.castHom x.compare_obj y.compare_obj).f
        (pkg.reading.place x.obj y.obj 0 (B.bandObj _ _ band) m n) := by
  refine ⟨x.compareHom_pair y band m n, ?_⟩
  exact (x.compareHom_pair y band m n).trans
    (congrArg (F.C.castHom x.compare_obj y.compare_obj).f
      (pkg.reading.excision_insert pkg.reduce (x := x.obj) (y := y.obj) band m n))

/-- Evaluating `compareRecut` on a length-zero pair evaluates the geometric
length-zero placement `reading.place` on the mapped coefficient pair at `J.obj c`
(F l.263–266, 561–576, X l.2675–2687). -/
theorem compareRecut_pair_eq_place {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b)
    {D : DGCat k} (J : DGFunctor D (B.bands.Cat x.profile y.profile))
    {R : D.RightModule} {L : D.LeftModule}
    (rMod : R.Hom (J.restrictRight (x.right y)))
    (lMod : L.Hom (J.restrictLeft (x.left y)))
    (c : D.Obj) (m : (R.obj c).V) (n : (L.obj c).V) :
    (x.compareRecut y J rMod lMod).f ((barPair R L c).f (m ⊗ₜ[k] n)) =
      (F.C.castHom x.compare_obj y.compare_obj).f
        (pkg.reading.place x.obj y.obj 0 (J.obj c)
          ((rMod.app c).f m) ((lMod.app c).f n)) := by
  rw [x.compareRecut_pair y J rMod lMod c m n]
  exact congrArg (F.C.castHom x.compare_obj y.compare_obj).f
    ((pkg.reading.place x.obj y.obj).total_pair (J.obj c)
      ((rMod.app c).f m) ((lMod.app c).f n))

private theorem place_eq_of_band_eq {B : MarkedBanks k T C} {F : FaceTheory k o cut T}
    (pkg : SignedCollaredCutPackage B F) {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b)
    {d₁ d₂ : (B.bands.Cat x.profile y.profile).Obj} (hd : d₁ = d₂)
    (m : ((x.right y).obj d₁).V) (n : ((x.left y).obj d₁).V) :
    pkg.reading.place x.obj y.obj 0 d₁ m n =
      pkg.reading.place x.obj y.obj 0 d₂ (hd ▸ m) (hd ▸ n) := by
  subst hd
  rfl

/-- When a recut index `c` maps to an actual geometric band `band`, `compareRecut`
at `c` agrees with `insertAtEnds` on the transported bank coefficients and with
`reading.place` (F l.263–266, 561–576). -/
theorem compareRecut_pair_atBand {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b)
    {D : DGCat k} (J : DGFunctor D (B.bands.Cat x.profile y.profile))
    {R : D.RightModule} {L : D.LeftModule}
    (rMod : R.Hom (J.restrictRight (x.right y)))
    (lMod : L.Hom (J.restrictLeft (x.left y)))
    (c : D.Obj) (band : C.BandTangle (B.profile x.profile) (B.profile y.profile))
    (hJ : J.obj c = B.bandObj x.profile y.profile band)
    (m : (R.obj c).V) (n : (L.obj c).V) :
    ∃ (m' : ((x.right y).obj (B.bandObj _ _ band)).V)
      (n' : ((x.left y).obj (B.bandObj _ _ band)).V),
      (x.compareRecut y J rMod lMod).f ((barPair R L c).f (m ⊗ₜ[k] n)) =
        (pkg.excision.insertAtEnds x.reading y.reading band).f (m' ⊗ₜ[k] n') ∧
      (x.compareRecut y J rMod lMod).f ((barPair R L c).f (m ⊗ₜ[k] n)) =
        (F.C.castHom x.compare_obj y.compare_obj).f
          (pkg.reading.place x.obj y.obj 0 (B.bandObj _ _ band) m' n') := by
  refine ⟨hJ ▸ (rMod.app c).f m, hJ ▸ (lMod.app c).f n, ?_⟩
  have hrec := pkg.compareRecut_pair_eq_place x y J rMod lMod c m n
  have hpair := pkg.compareHom_pair_eq_place x y band
    (hJ ▸ (rMod.app c).f m) (hJ ▸ (lMod.app c).f n)
  have hplace := place_eq_of_band_eq pkg x y hJ ((rMod.app c).f m) ((lMod.app c).f n)
  rw [hrec, hplace]
  exact ⟨hpair.2.symm.trans hpair.1, rfl⟩

end SignedCollaredCutPackage

/-- Bundled recut comparison data for two collared tangle readings `x` and `y`,
packaging the generator-index functor, coefficient module comparisons, and
quasi-isomorphism hypotheses (F l.254–266, X l.2675–2687). -/
structure RecutComparison {B : MarkedBanks k T C} {F : FaceTheory k o cut T}
    (pkg : SignedCollaredCutPackage B F) {a b : F.Link}
    (x : MarkedExcision.HomReading pkg.excision a)
    (y : MarkedExcision.HomReading pkg.excision b) where
  /-- The recut index dg category (e.g. planar band generators). -/
  indexCat : DGCat k
  /-- The functor from the recut index category to the collar band category. -/
  indexFunctor : DGFunctor indexCat (B.bands.Cat x.profile y.profile)
  /-- The right bank coefficient module over the recut index category. -/
  rightMod : indexCat.RightModule
  /-- The left bank coefficient module over the recut index category. -/
  leftMod : indexCat.LeftModule
  /-- Comparison of the right bank module with the restricted collar bank module. -/
  rightHom : rightMod.Hom (indexFunctor.restrictRight (x.right y))
  /-- Comparison of the left bank module with the restricted collar bank module. -/
  leftHom : leftMod.Hom (indexFunctor.restrictLeft (x.left y))
  /-- The bar index-change comparison is a quasi-isomorphism. -/
  indexQuasiIso :
    (indexFunctor.restrictedBarComparison (x.right y) (x.left y)).QuasiIso
  /-- The right bank comparison is an objectwise quasi-isomorphism. -/
  rightQuasiIso : ∀ c, (rightHom.app c).QuasiIso
  /-- The left bank comparison is an objectwise quasi-isomorphism. -/
  leftQuasiIso : ∀ c, (leftHom.app c).QuasiIso

namespace RecutComparison

variable {B : MarkedBanks k T C} {F : FaceTheory k o cut T}
  {pkg : SignedCollaredCutPackage B F} {a b : F.Link}
  {x : MarkedExcision.HomReading pkg.excision a}
  {y : MarkedExcision.HomReading pkg.excision b}
  (rc : RecutComparison pkg x y)

/-- The assembled recut bar comparison map into the face Hom complex
(F l.254–266, X l.2675–2687). -/
def map : GComplex.Hom (barTensor rc.rightMod rc.leftMod) (F.C.Hom (F.obj a) (F.obj b)) :=
  x.compareRecut y rc.indexFunctor rc.rightHom rc.leftHom

/-- The assembled recut comparison is a quasi-isomorphism (F l.254–266, X l.2675–2687). -/
theorem quasiIso : rc.map.QuasiIso :=
  x.compareRecut_quasiIso y rc.indexFunctor rc.rightHom rc.leftHom
    rc.indexQuasiIso rc.rightQuasiIso rc.leftQuasiIso

/-- Explicit bidegree cohomology isomorphism induced by the signed recut comparison
(X l.2675–2687). -/
def hdegEquiv (h q : ℤ) :
    (barTensor rc.rightMod rc.leftMod).Hdeg h q ≃ₗ[k]
      (F.C.Hom (F.obj a) (F.obj b)).Hdeg h q :=
  rc.quasiIso.hdegEquiv h q

/-- Equality of cohomology dimensions in every bidegree across the recut comparison. -/
theorem finrank_Hdeg (h q : ℤ) :
    Module.finrank k ↥((barTensor rc.rightMod rc.leftMod).Hdeg h q) =
      Module.finrank k ↥((F.C.Hom (F.obj a) (F.obj b)).Hdeg h q) :=
  (rc.hdegEquiv h q).finrank_eq

/-- Uniform transport of upper homological degree bounds `CohHLE h` into the face Hom
(X l.2675–2687). -/
theorem cohHLE {h : ℤ} (bound : (barTensor rc.rightMod rc.leftMod).CohHLE h) :
    (F.C.Hom (F.obj a) (F.obj b)).CohHLE h :=
  x.cohHLE_of_recut y rc.indexFunctor rc.rightHom rc.leftHom
    rc.indexQuasiIso rc.rightQuasiIso rc.leftQuasiIso bound

/-- Equivalence of `CohHLE h` bounds across the signed recut comparison. -/
theorem cohHLE_iff (h : ℤ) :
    (barTensor rc.rightMod rc.leftMod).CohHLE h ↔
      (F.C.Hom (F.obj a) (F.obj b)).CohHLE h := by
  simp only [GComplex.cohHLE_iff, rc.quasiIso.Hdeg_eq_bot_iff]

/-- Equivalence of `CohGE n` (`δ`-grading) bounds across the signed recut comparison. -/
theorem cohGE_iff (n : ℤ) :
    (barTensor rc.rightMod rc.leftMod).CohGE n ↔
      (F.C.Hom (F.obj a) (F.obj b)).CohGE n := by
  simp only [GComplex.cohGE_iff, rc.quasiIso.Hdeg_eq_bot_iff]

/-- Nonpositive chain-level support on both recut bank modules and page arrows implies
`CohHLE 0` on the face Hom complex (X l.2675–2687). -/
theorem cohHLE_zero_of_nonpositive
    (hR : ∀ c h q, 0 < h → (rc.rightMod.obj c).deg h q = ⊥)
    (hL : ∀ c h q, 0 < h → (rc.leftMod.obj c).deg h q = ⊥)
    (hD : ∀ c d h q, 0 < h → (rc.indexCat.Hom c d).deg h q = ⊥) :
    (F.C.Hom (F.obj a) (F.obj b)).CohHLE 0 :=
  x.cohHLE_of_nonpositive_recut y rc.indexFunctor rc.rightHom rc.leftHom
    rc.indexQuasiIso rc.rightQuasiIso rc.leftQuasiIso hR hL hD

end RecutComparison

end SignedCutReading

/-! ## Section 2: Reflected-mate and cylinder stacking coherence -/

section ReflectedCylinderStack

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}

/-- Length-zero stacking composition in the actual face Hom spaces `F.C.Hom (F.obj s) (F.obj u)`,
lifting `MarkedExcision.insert_stack` through `MarkedCylinderHom.insertAtEnds`
(F l.254–266, 562–576, 827–855). -/
theorem insertAtEnds_stack {F : FaceTheory k o cut T} (E : MarkedExcision F C)
    {s t u : F.Link} {p q r : E.bands.Conf}
    {a₁ : S.PieceTangle .neg (E.profile p)} {b₁ : S.PieceTangle .pos (E.profile p)}
    {a₂ : S.PieceTangle .neg (E.profile q)} {b₂ : S.PieceTangle .pos (E.profile q)}
    {a₃ : S.PieceTangle .neg (E.profile r)} {b₃ : S.PieceTangle .pos (E.profile r)}
    (hs : C.Reading s (E.profile p) a₁ b₁)
    (ht : C.Reading t (E.profile q) a₂ b₂)
    (hu : C.Reading u (E.profile r) a₃ b₃)
    {α : C.BandTangle (E.profile p) (E.profile q)}
    {β : C.BandTangle (E.profile q) (E.profile r)}
    {αβ : C.BandTangle (E.profile p) (E.profile r)}
    (h : C.Stacks α β αβ) :
    let x := E.readingObj p a₁ b₁
    let y := E.readingObj q a₂ b₂
    let z := E.readingObj r a₃ b₃
    let A := E.bandObj p q α
    let B := E.bandObj q r β
    E.bands.mulObj A B = E.bandObj p r αβ ∧
    ∀ {m : ((E.negative.homModule x.2.1 y.2.1).obj A).V}
      {v₁ : ((E.positive.homModule x.2.2 y.2.2).obj A).V}
      {n : ((E.negative.homModule y.2.1 z.2.1).obj B).V}
      {v₂ : ((E.positive.homModule y.2.2 z.2.2).obj B).V}
      {hm qm hv₁ qv₁ hn qn hv₂ qv₂ : ℤ},
      m ∈ ((E.negative.homModule x.2.1 y.2.1).obj A).deg hm qm →
      v₁ ∈ ((E.positive.homModule x.2.2 y.2.2).obj A).deg hv₁ qv₁ →
      n ∈ ((E.negative.homModule y.2.1 z.2.1).obj B).deg hn qn →
      v₂ ∈ ((E.positive.homModule y.2.2 z.2.2).obj B).deg hv₂ qv₂ →
      (F.C.comp (F.obj s) (F.obj t) (F.obj u)).f
          ((E.insertAtEnds ht hu β).f (n ⊗ₜ[k] v₂) ⊗ₜ[k]
            (E.insertAtEnds hs ht α).f (m ⊗ₜ[k] v₁)) =
        (Int.negOnePow ((hn + hv₂) * (hm + hv₁) + hv₁ * hn) : ℤ) •
          (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ hu)).f
            ((E.compare.map x z).f
              ((E.bands.relTensorInsert E.negative E.positive x z (E.bands.mulObj A B)).f
                ((E.negative.composeCoefficients x.2.1 y.2.1 z.2.1 A B).f (m ⊗ₜ[k] n) ⊗ₜ[k]
                  (E.positive.composeCoefficients x.2.2 y.2.2 z.2.2 A B).f
                    (v₁ ⊗ₜ[k] v₂)))) := by
  have hstack := E.insert_stack (x := E.readingObj p a₁ b₁)
    (y := E.readingObj q a₂ b₂) (z := E.readingObj r a₃ b₃) h
  refine ⟨hstack.1, fun {m v₁ n v₂ hm qm hv₁ qv₁ hn qn hv₂ qv₂} hm' hv₁' hn' hv₂' => ?_⟩
  have hcast := (F.C.castHom_comp_f (E.compare_obj _ _ _ _ hs)
    (E.compare_obj _ _ _ _ ht) (E.compare_obj _ _ _ _ hu)
    ((E.insert (x := E.readingObj q a₂ b₂) (y := E.readingObj r a₃ b₃) β).f (n ⊗ₜ[k] v₂))
    ((E.insert (x := E.readingObj p a₁ b₁) (y := E.readingObj q a₂ b₂) α).f (m ⊗ₜ[k] v₁))).symm
  refine hcast.trans ?_
  exact (congrArg (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ hu)).f
    (hstack.2 hm' hv₁' hn' hv₂')).trans (map_zsmul _ _ _)

/-- Reflecting a stacked band reverses both the geometric stacking order and the
horizontal dg multiplication order, as well as the full Thom lift transport
(F l.692–713, 827–855, 951–965, 1515–1545). -/
theorem reflected_band_stack_coherence {F : FaceTheory k o cut T} (E : MarkedExcision F C)
    {p q r : E.bands.Conf}
    {α : C.BandTangle (E.profile p) (E.profile q)}
    {β : C.BandTangle (E.profile q) (E.profile r)}
    {αβ : C.BandTangle (E.profile p) (E.profile r)}
    {αr : C.BandTangle (E.profile q) (E.profile p)}
    {βr : C.BandTangle (E.profile r) (E.profile q)}
    {αβr : C.BandTangle (E.profile r) (E.profile p)}
    (h : C.Stacks α β αβ)
    (hα : Cut.Seam.ProductCollar.Reads C.reverseBand α.lift αr.lift)
    (hβ : Cut.Seam.ProductCollar.Reads C.reverseBand β.lift βr.lift)
    (hαβ : Cut.Seam.ProductCollar.Reads C.reverseBand αβ.lift αβr.lift) :
    C.Stacks βr αr αβr ∧
    E.bands.mulObj (E.bandObj p q α) (E.bandObj q r β) = E.bandObj p r αβ ∧
    E.bands.mulObj (E.bandObj r q βr) (E.bandObj q p αr) = E.bandObj r p αβr ∧
    αβr.transport = βr.transport.trans αr.transport ∧
    αβr.transport = (α.transport.trans β.transport).symm := by
  have href : C.Stacks βr αr αβr := h.reflected hα hβ hαβ
  refine ⟨href, E.band_stack h, E.band_stack href, href.transport_eq, ?_⟩
  rw [αβ.transport_of_reversal αβr hαβ, h.transport_eq]

/-- Canonical reflected-mate coherence obtained directly via `BandTangle.reflect`
when the reflected germs extend regularly in the collar (F l.943–965, 1515–1545). -/
theorem canonical_reflected_stack {F : FaceTheory k o cut T} (E : MarkedExcision F C)
    {p q r : E.bands.Conf}
    {α : C.BandTangle (E.profile p) (E.profile q)}
    {β : C.BandTangle (E.profile q) (E.profile r)}
    {αβ : C.BandTangle (E.profile p) (E.profile r)}
    (h : C.Stacks α β αβ)
    (hregα : C.BandRegular (α.surface.pullback C.reverseBand))
    (hregβ : C.BandRegular (β.surface.pullback C.reverseBand))
    (hregαβ : C.BandRegular (αβ.surface.pullback C.reverseBand)) :
    C.Stacks (β.reflect hregβ) (α.reflect hregα) (αβ.reflect hregαβ) ∧
    E.bands.mulObj (E.bandObj r q (β.reflect hregβ)) (E.bandObj q p (α.reflect hregα)) =
      E.bandObj r p (αβ.reflect hregαβ) := by
  have hcoh := reflected_band_stack_coherence E h
    (α.read_reflect hregα) (β.read_reflect hregβ) (αβ.read_reflect hregαβ)
  exact ⟨hcoh.1, hcoh.2.2.1⟩

/-- Foundation #1 First Lemma coherence on an actual collared cut:
(1) a straight product cylinder maps to `bands.idObj`, has constant Thom transport,
    sends the relative unit to `F.C.id (F.obj s)`, and mediates `bankSewing`;
(2) the collared vacuum maps to `F.vacObj` with its unit preserved and product empty band;
(3) any tangle crossing the joining strip cannot use `vacuumProfile`;
(4) reflected mates reverse both horizontal band stacking and Thom lift transport,
    satisfying signed Koszul composition at both forward and reflected ends
    (F l.254–266, 562–576, 607–609, 692–713, 1515–1545). -/
theorem collaredCut_reflected_cylinder_stack {F : FaceTheory k o cut T}
    (E : MarkedExcision F C)
    {s : F.Link} {p q r : E.bands.Conf}
    {a₁ : S.PieceTangle .neg (E.profile p)} {b₁ : S.PieceTangle .pos (E.profile p)}
    (hs : C.Reading s (E.profile p) a₁ b₁)
    {cyl : C.BandTangle (E.profile p) (E.profile p)} (hcyl : cyl.IsProduct)
    {α : C.BandTangle (E.profile p) (E.profile q)}
    {β : C.BandTangle (E.profile q) (E.profile r)}
    {αβ : C.BandTangle (E.profile p) (E.profile r)}
    {αr : C.BandTangle (E.profile q) (E.profile p)}
    {βr : C.BandTangle (E.profile r) (E.profile q)}
    {αβr : C.BandTangle (E.profile r) (E.profile p)}
    (h : C.Stacks α β αβ)
    (hα : Cut.Seam.ProductCollar.Reads C.reverseBand α.lift αr.lift)
    (hβ : Cut.Seam.ProductCollar.Reads C.reverseBand β.lift βr.lift)
    (hαβ : Cut.Seam.ProductCollar.Reads C.reverseBand αβ.lift αβr.lift) :
    (E.bandObj p p cyl = E.bands.idObj p ∧
      cyl.transport = Path.refl (E.profile p).lift.path.toContinuousMap ∧
      (F.C.castHom (E.compare_obj _ _ _ _ hs) (E.compare_obj _ _ _ _ hs)).f
        ((E.compare.map (E.readingObj p a₁ b₁) (E.readingObj p a₁ b₁)).f
          (E.bands.relTensorUnit E.negative E.positive (E.readingObj p a₁ b₁))) =
        F.C.id (F.obj s) ∧
      ∀ {x y : (E.negative.Cat p).Obj × (E.positive.Cat p).Obj}
        (f : ((E.negative.Cat p).Hom x.1 y.1).V) (g : ((E.positive.Cat p).Hom x.2 y.2).V),
        let e := (E.band_unit p cyl hcyl).symm
        (E.bankSewing p).onTensor (a := x.1) (b := y.1) (c := x.2) (d := y.2) f g =
          (E.insert (x := ⟨p, x.1, x.2⟩) (y := ⟨p, y.1, y.2⟩) cyl).f
            ((E.negative.castCoefficient x.1 y.1 e).f
                ((E.negative.bankCoefficient x.1 y.1).f f) ⊗ₜ[k]
              (E.positive.castCoefficient x.2 y.2 e).f
                ((E.positive.bankCoefficient x.2 y.2).f g))) ∧
    (E.compare.obj E.vacuum = F.vacObj ∧
      (F.C.castHom E.compare_vacuum E.compare_vacuum).f
        ((E.compare.map E.vacuum E.vacuum).f
          (E.bands.relTensorUnit E.negative E.positive E.vacuum)) = F.C.id F.vacObj ∧
      E.vacuumBand.IsProduct) ∧
    (∀ z : S.carrier × Set.Icc (-C.width) C.width,
      C.placeBand z ∈ s.surface.carrier → p ≠ E.vacuumProfile) ∧
    (C.Stacks βr αr αβr ∧
      E.bands.mulObj (E.bandObj p q α) (E.bandObj q r β) = E.bandObj p r αβ ∧
      E.bands.mulObj (E.bandObj r q βr) (E.bandObj q p αr) = E.bandObj r p αβr ∧
      αβr.transport = βr.transport.trans αr.transport ∧
      αβr.transport = (α.transport.trans β.transport).symm) := by
  have href := reflected_band_stack_coherence E h hα hβ hαβ
  refine ⟨⟨E.band_unit p cyl hcyl, cyl.transport_of_product hcyl, E.compare_reading_id hs,
      fun f g => E.bankSewing_onProduct p cyl hcyl f g⟩,
    ⟨E.compare_vacuum, E.compare_vacuum_id, E.vacuumBand_isProduct⟩,
    fun z hz => E.profile_ne_vacuum_of_crossing hs hz, href⟩

/-- Positive-bank cap-pairing order invariance paired with Koszul reordering on the
vacuum collar: a wholly positive filling has identity bank order and equal original
and cut-ordered cap pairings, while two homogeneous single-bank morphisms on the
vacuum collar commute up to the Koszul sign `(-1)^(hg * hf)`
(F l.205–206, 272–279, 2712–2717, X l.269–272). -/
theorem positiveBank_capOrder_coherence {L : LasagnaTheory k}
    {face : FaceTheory k o cut T} (E : MarkedExcision face C)
    (caps : MarkedCutCaps k L face)
    (Φ : Filling L.algebra.H X o (SurfaceData.empty X))
    (htrans : Φ.TransverseAt cut)
    (lift : FramedLift T (Φ.surface.pullback (Subtype.val : Φ.Exterior → X)))
    (degree : Fin Φ.n → ℤ) (hpos : Φ.IsPositive cut)
    {x x' : (E.negative.Cat E.vacuumProfile).Obj}
    {y y' : (E.positive.Cat E.vacuumProfile).Obj}
    {f : ((E.negative.Cat E.vacuumProfile).Hom x x').V}
    {g : ((E.positive.Cat E.vacuumProfile).Hom y y').V}
    {hf qf hg qg : ℤ}
    (hf_mem : f ∈ ((E.negative.Cat E.vacuumProfile).Hom x x').deg hf qf)
    (hg_mem : g ∈ ((E.positive.Cat E.vacuumProfile).Hom y y').deg hg qg) :
    (Φ.bankOrder cut).val = Equiv.refl _ ∧
    caps.pairInOriginalOrder Φ htrans lift degree = caps.pairInCutOrder Φ htrans lift ∧
    let obj := (E.bankSewing E.vacuumProfile).obj
    (Int.negOnePow (hg * hf) : ℤ) •
        (face.C.comp (obj (x, y)) (obj (x', y)) (obj (x', y'))).f
          (((E.sewPositive x').map y y').f g ⊗ₜ[k] ((E.sewNegative y).map x x').f f) =
      (face.C.comp (obj (x, y)) (obj (x, y')) (obj (x', y'))).f
        (((E.sewNegative y').map x x').f f ⊗ₜ[k] ((E.sewPositive x).map y y').f g) :=
  ⟨Φ.bankOrder_of_isPositive cut hpos,
    caps.pairInOriginalOrder_of_isPositive Φ htrans lift degree hpos,
    E.sewBankOrders_agree hf_mem hg_mem⟩

end ReflectedCylinderStack

/-! ## Section 3: Relative lift, omitted-disk vacuum extension & annular bend straightening -/

section LiftedCollarComparison

/-- Over a field, summing relative transport chain complexes by deck label is a
quasi-isomorphism onto the sum indexed by relative transport components
(F l.970–983). -/
theorem deckSumToTransportSum_quasiIso {k : Type} [Field k]
    {M K : Type} [TopologicalSpace M] [TopologicalSpace K] {B : Set M} {b : C(B, K)}
    {o x y : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
    (fam : RelativeLift.Transport x y → GComplex k) :
    (RelativeLift.deckSumToTransportSum liftX liftY fam).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective (RelativeLift.deckSumToTransportSum liftX liftY fam)
    (RelativeLift.deckSumToTransportSum_bijective liftX liftY fam)

/-- Explicit bidegree cohomology isomorphism identifying the deck-indexed direct sum
with the relative-transport-indexed direct sum (F l.970–983). -/
def deckSumHdegEquiv {k : Type} [Field k]
    {M K : Type} [TopologicalSpace M] [TopologicalSpace K] {B : Set M} {b : C(B, K)}
    {o x y : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
    (fam : RelativeLift.Transport x y → GComplex k) (h q : ℤ) :
    (GComplex.sum (RelativeLift.Deck o)
      (fam ∘ (RelativeLift.displacementEquiv liftX liftY).symm)).Hdeg h q ≃ₗ[k]
      (GComplex.sum (RelativeLift.Transport x y) fam).Hdeg h q :=
  (deckSumToTransportSum_quasiIso liftX liftY fam).hdegEquiv h q

/-- Pullback of relative transports along a map of pairs respects trivial cylinders,
concatenation, reversal, reference-lift translation, and equivariance of
`transportLift` (F l.943–987). -/
theorem pullback_displacement_coherence {M N K : Type}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K]
    {B : Set M} {B' : Set N} {b : C(B, K)}
    (e : C(N, M)) (he : Set.MapsTo e B' B)
    {o x y z : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
    (liftZ : RelativeLift.Transport o z)
    (p : RelativeLift.Transport x y) (q : RelativeLift.Transport y z)
    (ξ η : RelativeLift.Deck o) :
    RelativeLift.displacement
        (RelativeLift.pullbackTransport e he liftX)
        (RelativeLift.pullbackTransport e he liftZ)
        (RelativeLift.pullbackTransport e he (p.trans q)) =
      (RelativeLift.pullbackTransport e he (RelativeLift.displacement liftX liftY p)).trans
        (RelativeLift.pullbackTransport e he (RelativeLift.displacement liftY liftZ q)) ∧
    RelativeLift.displacement
        (RelativeLift.pullbackTransport e he liftY)
        (RelativeLift.pullbackTransport e he liftX)
        (RelativeLift.pullbackTransport e he p.symm) =
      (RelativeLift.pullbackTransport e he (RelativeLift.displacement liftX liftY p)).symm ∧
    RelativeLift.displacement (ξ.trans liftX) (η.trans liftY) p =
      (ξ.trans (RelativeLift.displacement liftX liftY p)).trans η.symm ∧
    RelativeLift.transportLift p (ξ.trans liftX) =
      ξ.trans (RelativeLift.transportLift p liftX) := by
  refine ⟨?_, ?_, RelativeLift.displacement_change_refs liftX liftY p ξ η,
    RelativeLift.transportLift_translate p ξ liftX⟩
  · rw [RelativeLift.displacement_pullback, RelativeLift.displacement_trans liftX liftY liftZ p q]
    obtain ⟨u, hu⟩ := Path.Homotopic.Quotient.mk_surjective
      (RelativeLift.displacement liftX liftY p)
    obtain ⟨v, hv⟩ := Path.Homotopic.Quotient.mk_surjective
      (RelativeLift.displacement liftY liftZ q)
    rw [← hu, ← hv]
    simp only [RelativeLift.pullbackTransport, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  · rw [RelativeLift.displacement_pullback, RelativeLift.displacement_symm]
    obtain ⟨u, hu⟩ := Path.Homotopic.Quotient.mk_surjective
      (RelativeLift.displacement liftX liftY p)
    rw [← hu]
    simp only [RelativeLift.pullbackTransport, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, Path.map_symm]

/-- Restoring two omitted page disks in either order produces the exact same full
`FramedLift`, both equal to direct single-step vacuum extension, and restricting the
restored lift to any intermediate closed bank `A` containing the common exterior
recovers `extendVacuumWithin` (F l.2707–2717). -/
theorem omittedDisk_vacuumExtension_coherence {Q W : Type}
    [TopologicalSpace Q] [ChartedSpace E2 Q] [TopologicalSpace W]
    {T : ThomModel} {S : SurfaceData W}
    (D E : PageDisk (Q := Q)) (π : C(W, Q))
    (hD : D.Misses (π '' S.carrier)) (hE : E.Misses (π '' S.carrier))
    (L : FramedLift T (S.pullback (pageRegion π (D.opening ∪ E.opening)ᶜ)))
    (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior (D.omittedExterior E π))
    (hPath : ∀ s (x : D.omittedExterior E π),
      (x : W) ∉ interior (D.omittedExterior E π) → L.path (s, x) = T.zero) :
    let full := FramedLift.extendVacuum (D.isClosed_omittedExterior E π)
      (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
    (D.restoreLiftOrders E π hD hE L hTube hPath).1 = full ∧
    (D.restoreLiftOrders E π hD hE L hTube hPath).2 = full ∧
    (D.restoreLiftOrders E π hD hE L hTube hPath).1 =
      (D.restoreLiftOrders E π hD hE L hTube hPath).2 ∧
    ∀ A : Set W,
      FramedLift.extendVacuumWithin (D.isClosed_omittedExterior E π)
          (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath A =
        full.pullback ⟨Subtype.val, continuous_subtypeVal⟩ := by
  have h1 := FramedLift.extendVacuumVia_eq (D.isClosed_omittedExterior E π)
    (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
    (E.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx he => hx (Or.inr he))
  have h2 := FramedLift.extendVacuumVia_eq (D.isClosed_omittedExterior E π)
    (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
    (D.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx hd => hx (Or.inl hd))
  exact ⟨h1, h2, D.restoreLiftOrders_agree E π hD hE L hTube hPath,
    fun A => FramedLift.extendVacuumWithin_eq (D.isClosed_omittedExterior E π)
      (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath A⟩

/-- Coupling `OmittedDiskLift` with `AnnularBendGraph`: pulling back the two
omitted-disk vacuum restoration orders on the annular bend ambient space along the
straightening family `AnnularBendGraph.familyLift` produces identical straightened
lifts on `ℝ × Ambient`, pointwise fixed on every product collar `h z = z.2`,
and straightening both forward and angularly reflected triangle graphs to ordinary
product transport (F l.2669–2687, 2707–2717). -/
theorem annularBend_omittedDisk_straightening {Q : Type}
    [TopologicalSpace Q] [ChartedSpace E2 Q]
    {T : ThomModel} {S : SurfaceData SweepGeometry.AnnularBendGraph.Ambient}
    {h h' : SweepGeometry.AnnularBendGraph.Annulus → ℝ}
    (hh : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ h)
    (hh' : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ h')
    (D E : PageDisk (Q := Q)) (π : C(SweepGeometry.AnnularBendGraph.Ambient, Q))
    (hD : D.Misses (π '' S.carrier)) (hE : E.Misses (π '' S.carrier))
    (L : FramedLift T (S.pullback (pageRegion π (D.opening ∪ E.opening)ᶜ)))
    (hTube : ∀ x ∈ L.tube,
      (x : SweepGeometry.AnnularBendGraph.Ambient) ∈ interior (D.omittedExterior E π))
    (hPath : ∀ s (x : D.omittedExterior E π),
      (x : SweepGeometry.AnnularBendGraph.Ambient) ∉ interior (D.omittedExterior E π) →
        L.path (s, x) = T.zero) :
    let orders := D.restoreLiftOrders E π hD hE L hTube hPath
    SweepGeometry.AnnularBendGraph.familyLift hh orders.1 =
      SweepGeometry.AnnularBendGraph.familyLift hh orders.2 ∧
    (∀ {z : SweepGeometry.AnnularBendGraph.Annulus} (_ : h z = z.2) (v : ℝ × ℝ) (t : ℝ),
      (SweepGeometry.AnnularBendGraph.familyLift hh orders.1).collapse (t, (z, v.1), v.2) =
        orders.1.collapse ((z, v.1), v.2) ∧
      ∀ u, (SweepGeometry.AnnularBendGraph.familyLift hh orders.1).path (u, t, (z, v.1), v.2) =
        orders.1.path (u, (z, v.1), v.2)) ∧
    (∀ (z : SweepGeometry.AnnularBendGraph.Annulus) (v : ℝ × ℝ),
      SweepGeometry.AnnularBendGraph.straighten h hh 1
          (SweepGeometry.AnnularBendGraph.tube h z v) =
        SweepGeometry.AnnularBendGraph.tube Prod.snd z v ∧
      SweepGeometry.AnnularBendGraph.straighten (fun a => h' (a.1⁻¹, a.2))
          (hh'.comp SweepGeometry.AnnularBendGraph.smooth_reverse) 1
          (SweepGeometry.AnnularBendGraph.reflect
            (SweepGeometry.AnnularBendGraph.tube h' z v)) =
        SweepGeometry.AnnularBendGraph.reflect
          (SweepGeometry.AnnularBendGraph.tube Prod.snd z v)) := by
  refine ⟨congrArg (SweepGeometry.AnnularBendGraph.familyLift hh)
      (D.restoreLiftOrders_agree E π hD hE L hTube hPath),
    fun hz v t => SweepGeometry.AnnularBendGraph.familyLift_relative hh _ hz v t,
    fun z v => SweepGeometry.AnnularBendGraph.both_triangles hh hh' z v⟩

/-- Unified lifted-collar comparison theorem combining relative deck-sum cohomology
equivalence (`RelativeLift`), order-independent omitted-disk vacuum extension
(`OmittedDiskLift`), and compactly supported annular bend straightening
(`AnnularBendGraph`) for independent bank placements
(F l.943–987, 2665–2687, 2707–2717). -/
theorem liftedCollar_unified_comparison {k : Type} [Field k]
    {M N K Q : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K]
    [TopologicalSpace Q] [ChartedSpace E2 Q]
    {B : Set M} {B' : Set N} {b : C(B, K)}
    (e : C(N, M)) (he : Set.MapsTo e B' B)
    {o x y : RelativeLift.Cocycle b}
    (liftX : RelativeLift.Transport o x) (liftY : RelativeLift.Transport o y)
    (fam : RelativeLift.Transport x y → GComplex k)
    {T : ThomModel} {S : SurfaceData SweepGeometry.AnnularBendGraph.Ambient}
    {h h' : SweepGeometry.AnnularBendGraph.Annulus → ℝ}
    (hh : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ h)
    (hh' : ContMDiff SweepGeometry.AnnularBendGraph.annulusModel 𝓘(ℝ) ∞ h')
    {A U : Set SweepGeometry.AnnularBendGraph.Ambient}
    (hA : IsCompact A) (hU : IsOpen U)
    (htrack : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ A,
      SweepGeometry.AnnularBendGraph.straighten h hh t p ∈ U)
    (D E : PageDisk (Q := Q)) (π : C(SweepGeometry.AnnularBendGraph.Ambient, Q))
    (hD : D.Misses (π '' S.carrier)) (hE : E.Misses (π '' S.carrier))
    (L : FramedLift T (S.pullback (pageRegion π (D.opening ∪ E.opening)ᶜ)))
    (hTube : ∀ z ∈ L.tube,
      (z : SweepGeometry.AnnularBendGraph.Ambient) ∈ interior (D.omittedExterior E π))
    (hPath : ∀ s (z : D.omittedExterior E π),
      (z : SweepGeometry.AnnularBendGraph.Ambient) ∉ interior (D.omittedExterior E π) →
        L.path (s, z) = T.zero) :
    (RelativeLift.deckSumToTransportSum liftX liftY fam).QuasiIso ∧
    (∀ p : RelativeLift.Transport x y,
      RelativeLift.displacement
        (RelativeLift.pullbackTransport e he liftX)
        (RelativeLift.pullbackTransport e he liftY)
        (RelativeLift.pullbackTransport e he p) =
      RelativeLift.pullbackTransport e he (RelativeLift.displacement liftX liftY p)) ∧
    (SweepGeometry.AnnularBendGraph.familyLift hh
        (D.restoreLiftOrders E π hD hE L hTube hPath).1 =
      SweepGeometry.AnnularBendGraph.familyLift hh
        (D.restoreLiftOrders E π hD hE L hTube hPath).2) ∧
    (∀ z v,
      SweepGeometry.AnnularBendGraph.straighten h hh 1
          (SweepGeometry.AnnularBendGraph.tube h z v) =
        SweepGeometry.AnnularBendGraph.tube Prod.snd z v ∧
      SweepGeometry.AnnularBendGraph.straighten (fun a => h' (a.1⁻¹, a.2))
          (hh'.comp SweepGeometry.AnnularBendGraph.smooth_reverse) 1
          (SweepGeometry.AnnularBendGraph.reflect
            (SweepGeometry.AnnularBendGraph.tube h' z v)) =
        SweepGeometry.AnnularBendGraph.reflect
          (SweepGeometry.AnnularBendGraph.tube Prod.snd z v)) ∧
    (∃ Φ : TauCeti.Diffeotopy SweepGeometry.AnnularBendGraph.ambientModel ∞
        SweepGeometry.AnnularBendGraph.Ambient,
      ∃ Ksupp : Set SweepGeometry.AnnularBendGraph.Ambient,
        IsCompact Ksupp ∧ Ksupp ⊆ U ∧
        (∀ t p, p ∉ Ksupp → Φ (t, p) = p) ∧
        (∀ t p, (Φ (t, p)).1 = p.1) ∧
        (∀ t p, h p.1.1 = p.1.1.2 → Φ (t, p) = p) ∧
        ∀ t : unitInterval, ∀ p ∈ A,
          Φ (t, p) = SweepGeometry.AnnularBendGraph.straighten h hh t p) := by
  have hbend := annularBend_omittedDisk_straightening hh hh' D E π hD hE L hTube hPath
  exact ⟨deckSumToTransportSum_quasiIso liftX liftY fam,
    fun p => RelativeLift.displacement_pullback e he liftX liftY p,
    hbend.1, hbend.2.2,
    SweepGeometry.AnnularBendGraph.exists_supported_straighten hh hA hU htrack⟩

end LiftedCollarComparison

/-! ## Section 4: Bent-core planar cut intertwiner and slot-bar obstruction -/

section BentCoreAndSlotBar

open Gl2.Tangle TauCeti TauCeti.Contour Representation Matrix

/-- The binary word on `Fin (2 * m)` read directly from the bent annular core
boundary `bentCoreVector P Q hlen` (X l.4030–4033). -/
def bentCoreWordFn (P Q : List Bool) {m : ℕ} (hlen : P.length + Q.length = 2 * m)
    (i : Fin (2 * m)) : Bool :=
  (bentCoreVector P Q hlen).get i

/-- Incoming blue slots of `bentCoreBoundary` are precisely the `true` entries of
`bentCoreWordFn` (X l.4030–4033). -/
theorem bentCoreBoundary_incoming_iff_wordFn (P Q : List Bool) {m : ℕ}
    (hlen : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (i : Fin (2 * m)) :
    (bentCoreBoundary P Q hlen hw).incoming i ↔ bentCoreWordFn P Q hlen i = true :=
  bentCoreBoundary_incoming P Q hlen hw i

/-- Combining `BentCoreBoundary` with `BlueEndpointGrid`: equal source and target
core windings give a zero-winding bent core word and a single smooth braid word `w`
that simultaneously puts all incoming blue endpoints into even slots AND preserves
all finite-cut grid winding bits, plain-event phases, and marked red-edge pocket
readings for sufficiently fine meshes (F l.1272–1302; X l.3982–4033). -/
theorem bentCore_braid_cut_signs (P Q : List Bool) {m n : ℕ}
    (hlen : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (hn : 2 * m = n + 1)
    {ι μ κ : Type*} [Finite ι] [Finite μ] [Finite κ]
    (cycles : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (cycles i).trace) (cutTimes : κ → ℝ) :
    coreWinding (bentCoreWord P Q) = 0 ∧
    ∃ w : List (BraidLetter (Fin n)),
      (∀ i : Fin (2 * m),
        let j := finCongr hn i
        ((bentCoreBoundary P Q hlen hw).incoming i ↔
          (BraidLetter.endpointPermutation w j).val % 2 = 0) ∧
        BraidLetter.wordMotion w (w.length : ℝ) (BraidLetter.slot j) =
          BraidLetter.slot (BraidLetter.endpointPermutation w j)) ∧
      (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (hδ : 0 < δ) (p : κ)
        (q : μ → MovieMove.Grid.Point),
        (∀ j, BraidLetter.wordMotion w (cutTimes p) (z j) ∈ gridSquare δ (q j)) →
        let grid := BraidLetter.sampleMoved w (cutTimes p) cycles hδ q
        let physical i j := decide (Cycle.windingNumber (z j) (cycles i) ≠ 0)
        grid = physical ∧
        ∀ blue red active x,
          MovieMove.Grid.markedRead grid blue red x =
            MovieMove.Grid.markedRead physical blue red x ∧
          MovieMove.Grid.markedEdge grid blue active red x =
            MovieMove.Grid.markedEdge physical blue active red x) := by
  have hzero : coreWinding (bentCoreWord P Q) = 0 := by
    rw [coreWinding_bentCoreWord, hw, sub_self]
  obtain ⟨w, hwBraid⟩ := exists_bentCoreBraid P Q hlen hw hn
  refine ⟨hzero, w, hwBraid, ?_⟩
  filter_upwards [BraidLetter.word_cut_readings w cycles z regular cutTimes,
    BraidLetter.word_cut_signs w cycles z regular cutTimes] with δ hread hsign hδ p q hq
  exact ⟨hread hδ p q hq, hsign hδ p q hq⟩

/-- Evaluating `Gl2.Annular.cutIntertwiner` on the bent-core boundary word
`bentCoreWordFn P Q hlen`: the map from `(normalizedComplex hT r).Hdeg 0 0` into
`GL₂`-intertwiners is injective, sends each basis matching class to the linearly
independent `bracketIntertwiner`, evaluates on the bent-core tensor basis word to
the signed cut coefficient `a.tensorEntry k (bentCoreWordFn P Q hlen)`, and scales
by `(g.val.det) ^ m` under the diagonal `GL₂` action (X l.1796–1806, 4030–4033). -/
theorem bentCore_cutIntertwiner_evaluation
    {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]
    {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal) {m : ℕ}
    (r a : ExoticS4.Matching m) (P Q : List Bool) (hlen : P.length + Q.length = 2 * m)
    (g : GL (Fin 2) k) :
    Function.Injective (Gl2.Annular.cutIntertwiner hT r) ∧
    LinearIndependent k (fun b : ExoticS4.Matching m => b.bracketIntertwiner k) ∧
    Gl2.Annular.cutIntertwiner hT r (Gl2.Annular.matchingClasses hT r (Finsupp.single a 1))
        (PiTensorProduct.tprod k
          (fun i => ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i))) =
      a.tensorEntry k (bentCoreWordFn P Q hlen) ∧
    a.bracketForm k (fun i =>
        stdRep k 2 g (ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i))) =
      (g.val.det) ^ m * a.tensorEntry k (bentCoreWordFn P Q hlen) := by
  have heval :
      a.bracketIntertwiner k
          (PiTensorProduct.tprod k
            (fun i => ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i))) =
        a.tensorEntry k (bentCoreWordFn P Q hlen) :=
    a.bracketIntertwiner_word k (bentCoreWordFn P Q hlen)
  have hform :
      a.bracketForm k (fun i => ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i)) =
        a.tensorEntry k (bentCoreWordFn P Q hlen) := by
    simpa [ExoticS4.Matching.bracketIntertwiner] using heval
  refine ⟨Gl2.Annular.cutIntertwiner_injective hT r,
    ExoticS4.Matching.bracketIntertwiner_independent (m := m) k,
    ?_, ?_⟩
  · rw [Gl2.Annular.cutIntertwiner_single]
    exact heval
  · rw [a.bracketForm_equivariant k g, hform]

/-- No chain factorization through ANY target graded complex `D` can realize raw
match filtering on the slot `0|6` Laurent bar `z⁻¹[z]1` and its two boundary faces
(X l.2881–2905). -/
theorem slotZeroSix_no_raw_match_factorization (D : GComplex ℚ) :
    ¬ ∃ (Φ : GComplex.Hom NeutralSewing.SlotZeroSix.bar D)
        (Ψ : GComplex.Hom D NeutralSewing.SlotZeroSix.bar),
        Φ.f NeutralSewing.SlotZeroSix.word = 0 ∧
        Ψ.f (Φ.f NeutralSewing.SlotZeroSix.leftEnd) = NeutralSewing.SlotZeroSix.leftEnd ∧
        Φ.f NeutralSewing.SlotZeroSix.rightEnd = 0 := by
  rintro ⟨Φ, Ψ, hword, hleft, hright⟩
  refine NeutralSewing.SlotZeroSix.seamZeroSix_no_raw_match_projection ⟨Ψ.comp Φ, ?_, hleft, ?_⟩
  · change Ψ.f (Φ.f NeutralSewing.SlotZeroSix.word) = 0
    rw [hword, map_zero]
  · change Ψ.f (Φ.f NeutralSewing.SlotZeroSix.rightEnd) = 0
    rw [hright, map_zero]

/-- Master planar-cut & slot-bar assembly combining:
(1) the bent-core braid motion and simultaneous finite-cut grid sign invariance
    (`BentCoreBoundary` + `BlueEndpointGrid`);
(2) faithful, `GL₂`-equivariant `cutIntertwiner` evaluation on the bent-core word
    (`MatchingForms`);
(3) the slot `0|6` quotient-charge label check and no-raw-match factorization
    obstruction (`SlotBarRegression`)
(F l.1272–1302; X l.1796–1806, 2874–2905, 3982–4033). -/
theorem bentCore_planarCut_and_slotObstruction_assembly
    {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]
    {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
    {m n : ℕ} (r a : ExoticS4.Matching m) (P Q : List Bool)
    (hlen : P.length + Q.length = 2 * m) (hw : coreWinding P = coreWinding Q)
    (hn : 2 * m = n + 1) (g : GL (Fin 2) k)
    {ι μ κ : Type*} [Finite ι] [Finite μ] [Finite κ]
    (cycles : ι → Cycle) (z : μ → ℂ)
    (regular : ∀ i j, z j ∉ (cycles i).trace) (cutTimes : κ → ℝ)
    (D : GComplex ℚ) :
    (coreWinding (bentCoreWord P Q) = 0 ∧
      ∃ w : List (BraidLetter (Fin n)),
        (∀ i : Fin (2 * m),
          let j := finCongr hn i
          ((bentCoreBoundary P Q hlen hw).incoming i ↔
            (BraidLetter.endpointPermutation w j).val % 2 = 0) ∧
          BraidLetter.wordMotion w (w.length : ℝ) (BraidLetter.slot j) =
            BraidLetter.slot (BraidLetter.endpointPermutation w j)) ∧
        (∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (hδ : 0 < δ) (p : κ)
          (q : μ → MovieMove.Grid.Point),
          (∀ j, BraidLetter.wordMotion w (cutTimes p) (z j) ∈ gridSquare δ (q j)) →
          let grid := BraidLetter.sampleMoved w (cutTimes p) cycles hδ q
          let physical i j := decide (Cycle.windingNumber (z j) (cycles i) ≠ 0)
          grid = physical ∧
          ∀ blue red active x,
            MovieMove.Grid.markedRead grid blue red x =
              MovieMove.Grid.markedRead physical blue red x ∧
            MovieMove.Grid.markedEdge grid blue active red x =
              MovieMove.Grid.markedEdge physical blue active red x)) ∧
    (Function.Injective (Gl2.Annular.cutIntertwiner hT r) ∧
      Gl2.Annular.cutIntertwiner hT r (Gl2.Annular.matchingClasses hT r (Finsupp.single a 1))
          (PiTensorProduct.tprod k
            (fun i => ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i))) =
        a.tensorEntry k (bentCoreWordFn P Q hlen) ∧
      a.bracketForm k (fun i =>
          stdRep k 2 g (ExoticS4.Matching.wordVector k (bentCoreWordFn P Q hlen i))) =
        (g.val.det) ^ m * a.tensorEntry k (bentCoreWordFn P Q hlen)) ∧
    ((¬ ∃ P : GComplex.Hom NeutralSewing.SlotZeroSix.bar NeutralSewing.SlotZeroSix.bar,
        P.f NeutralSewing.SlotZeroSix.word = 0 ∧
        P.f NeutralSewing.SlotZeroSix.leftEnd = NeutralSewing.SlotZeroSix.leftEnd ∧
        P.f NeutralSewing.SlotZeroSix.rightEnd = 0) ∧
      (¬ ∃ (Φ : GComplex.Hom NeutralSewing.SlotZeroSix.bar D)
          (Ψ : GComplex.Hom D NeutralSewing.SlotZeroSix.bar),
          Φ.f NeutralSewing.SlotZeroSix.word = 0 ∧
          Ψ.f (Φ.f NeutralSewing.SlotZeroSix.leftEnd) = NeutralSewing.SlotZeroSix.leftEnd ∧
          Φ.f NeutralSewing.SlotZeroSix.rightEnd = 0)) := by
  have hinter := bentCore_cutIntertwiner_evaluation hT r a P Q hlen g
  exact ⟨bentCore_braid_cut_signs P Q hlen hw hn cycles z regular cutTimes,
    ⟨hinter.1, hinter.2.2.1, hinter.2.2.2⟩,
    ⟨NeutralSewing.SlotZeroSix.seamZeroSix_no_raw_match_projection,
      slotZeroSix_no_raw_match_factorization D⟩⟩

end BentCoreAndSlotBar

end ExoticS4.PlanarHom.SignedCollaredCutAssembly
