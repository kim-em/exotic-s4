/-
Assembly of perfect-hull rigidity, bigraded matching-Hom transfer, endpoint-bar slide transfer,
coherent two-cell planar acceptance, triangulated unipotence propagation, and simultaneous
normalized-bar Fubini compatibility (Paper F §2.4 & §3 l.1334–1354, 1466–1482; F.6a, Route S K.9,
C3/C8/C10).
-/
module

public import ExoticS4.Lib.Strict.DGHullRigidity
public import ExoticS4.Lib.Strict.QTransferField
public import ExoticS4.Lib.Strict.QTransfer
public import ExoticS4.Lib.Strict.SlideTransfer
public import ExoticS4.Lib.Strict.TorusBandBarAcceptance
public import ExoticS4.Lib.Strict.TorusBandAcceptance
public import ExoticS4.Lib.Strict.TorusBandObstruction
public import ExoticS4.Lib.Strict.TraceFubini
public import ExoticS4.Lib.Strict.Unipotent
public import ExoticS4.Lib.Strict.DGGeneratorsMorita

/-!
# DG perfect-hull rigidity, slide transfer, planar acceptance, unipotence, and Fubini assembly

This pure-library assembly closes and unifies the six strict dg-categorical leaves of
`ExoticS4/Lib/Strict/` (Paper F §2.4 & §3 l.1334–1354, 1466–1482; F.6a, Route S K.9, C3/C8/C10):

1. **`PerfectHullRigidityPackage` & bigraded `QTransferData` unification**: wires
   `QTransferField` and `QTransfer` into `DGHullRigidity` for both unary and bilinear dg functors
   out of perfect hulls, including field-formality constructors (`ofQuasiIso`,
   `ofQuasiIsoFromModel`), chain-level prefix lifting to `(qDGCoeff U V).tower.H0`, projection
   uniqueness, and strict natural transformation detection on generators.
2. **Endpoint-bar slide transfer & coherent two-cell planar acceptance**: packages the three
   obstruction certificates of `TorusBandObstruction`, canonically upgrades braided
   `CoherentPlanarRealization` into `TwoCellPlanarRealization`, builds the cohomology equivalence
   of realized slides, and unifies `SlideTransfer` (`EndpointSlideTransferPackage`) with coherent
   two-cell acceptance (`SlideTransferPlanarAcceptance`).
3. **Triangulated unipotence propagation across perfect hulls (`natTrans_pow_eq_zero_of_hull`)**:
   combines `Unipotent` with `DGGeneratorsMorita` and `DGLinCat.InHull`, proving shift-stable
   nilpotence and unipotence propagation over thick triangulated hulls (`TriangulatedHull`),
   ratio unipotence (`natTrans_ratio_unipotent_of_hull`), Morita nilpotence descent on
   `DGCoeff.tower.Cohomology`, and realization of `DGLinCat.InHull` into `TriangulatedHull`.
4. **Simultaneous normalized-bar Fubini compatibility (`SimultaneousBarFubiniPackage`)**:
   packages `TraceFubini` with involution, generator, naturality, and triple-index Yang-Baxter
   coherence laws for both direct-sum reindexing (`sumFubini`) and double-quotient normalization
   (`normalizationOrder`), and proves that reindexing and swapping normalization order commute.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.DGHullTransferAcceptanceAssembly

/-! ## 1. `PerfectHullRigidityPackage` and bigraded `QTransferData` unification -/

section HullRigidity

open DGCat GComplex

variable {k : Type} [CommRing k]

/-- Restrict a bigraded matching-Hom transfer datum to a full dg subcategory spanned by a family
of generators `ι` (F l.1334–1354). -/
def restrictQTransferData {C D : DGCat k} {U V : DGFunctor C D} {I : Type} (ι : I → C.Obj)
    (R : QTransferData U V) : QTransferData (U.restrict ι) (V.restrict ι) where
  model i j := R.model (ι i) (ι j)
  retract i j := R.retract (ι i) (ι j)
  concentrated i j := R.concentrated (ι i) (ι j)

/-- Two degree-zero cocycles in the quantum-graded transformation tower whose length-zero
components have equal projections onto the degree-zero model are cohomologous
(F l.1334–1340). -/
theorem exists_primitive_of_project_eq {C D : DGCat k} {U V : DGFunctor C D} (hC : C.IsLinear)
    (R : QTransferData U V) {φ ψ : (qCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg 0) (hDφ : (qCoeff hC U V).tower.D φ = 0)
    (hψ : ψ ∈ (qCoeff hC U V).tower.totDeg 0) (hDψ : (qCoeff hC U V).tower.D ψ = 0)
    (hproj : ∀ a : C.grLin.Obj,
      (R.retract a.1 a.1).project.f (φ 0 a) = (R.retract a.1 a.1).project.f (ψ 0 a)) :
    ∃ χ ∈ (qCoeff hC U V).tower.totDeg (-1), (qCoeff hC U V).tower.D χ = φ - ψ := by
  refine R.exists_primitive_of_project_zero hC (sub_mem hφ hψ)
    (by rw [map_sub, hDφ, hDψ, sub_self]) fun a => ?_
  change (R.retract a.1 a.1).project.f (φ 0 a - ψ 0 a) = 0
  rw [map_sub, hproj a, sub_self]

/-- Equal model projections of length-zero components force equality of `H^0` cohomology classes
in the quantum-graded transformation tower (F l.1334–1340). -/
theorem qCoeff_classOf_eq_of_project_eq {C D : DGCat k} {U V : DGFunctor C D} (hC : C.IsLinear)
    (R : QTransferData U V) (φ ψ : (qCoeff hC U V).tower.cycles 0)
    (hproj : ∀ a : C.grLin.Obj,
      (R.retract a.1 a.1).project.f (φ.val 0 a) = (R.retract a.1 a.1).project.f (ψ.val 0 a)) :
    (qCoeff hC U V).tower.classOf φ = (qCoeff hC U V).tower.classOf ψ := by
  have hsub : (qCoeff hC U V).tower.classOf (φ - ψ) = 0 :=
    ((qCoeff hC U V).tower.classOf_eq_zero_iff (φ - ψ)).mpr
      (exists_primitive_of_project_eq hC R φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2)
        ψ.prop.1 (LinearMap.mem_ker.mp ψ.prop.2) hproj)
  have hdiff :
      (qCoeff hC U V).tower.classOf φ - (qCoeff hC U V).tower.classOf ψ =
        (qCoeff hC U V).tower.classOf (φ - ψ) := rfl
  exact sub_eq_zero.mp (hdiff.trans hsub)

/-- Bundled quantum-graded rigidity and matching-Hom transfer package for dg functors
`U V : C → C'` out of the perfect hull of linear generators `ι` (F l.1328–1354). -/
structure PerfectHullRigidityPackage {C C' : DGCat k} {I : Type} (ι : I → C.Obj)
    (U V : DGFunctor C C') where
  /-- Every formally quantum-shifted object of `C` lies in the perfect hull of the shifted
  generators `ι × ℤ`. -/
  inHull : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x
  /-- The full dg subcategory on the generators is linear (degree `0`). -/
  generatorsLinear : (C.full ι).IsLinear
  /-- Each homogeneous arrow space between generators is projective over `k`. -/
  generatorsProjective :
    ∀ (i j : I) (q : ℤ), Module.Projective k ↥((C.Hom (ι i) (ι j)).deg 0 q)
  /-- Bigraded deformation-retract transfer data on the generator subcategory. -/
  transfer : QTransferData (U.restrict ι) (V.restrict ι)

namespace PerfectHullRigidityPackage

variable {C C' : DGCat k} {I : Type} {ι : I → C.Obj} {U V : DGFunctor C C'}

/-- Build a `PerfectHullRigidityPackage` by restricting ambient transfer data on `C` to `ι`. -/
def ofAmbientTransfer
    (inHull : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (hι : (C.full ι).IsLinear)
    [hP : ∀ (i j : I) (q : ℤ), Module.Projective k ↥((C.Hom (ι i) (ι j)).deg 0 q)]
    (R : QTransferData U V) : PerfectHullRigidityPackage ι U V where
  inHull := inHull
  generatorsLinear := hι
  generatorsProjective := hP
  transfer := restrictQTransferData ι R

/-- Over a field, coefficientwise quasi-isomorphisms from generator Homs to degree-zero models
supply a complete `PerfectHullRigidityPackage` without manual projectivity hypotheses
(F l.1334–1354). -/
def ofQuasiIso {F : Type} [Field F] {C C' : DGCat F} {I : Type} {ι : I → C.Obj}
    {U V : DGFunctor C C'}
    (inHull : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (hι : (C.full ι).IsLinear)
    (M : I → I → GComplex F)
    (hM : ∀ i j h q, h ≠ 0 → (M i j).deg h q = ⊥)
    (p : ∀ i j, GComplex.Hom (C'.Hom (U.obj (ι i)) (V.obj (ι j))) (M i j))
    (hp : ∀ i j, (p i j).QuasiIso) :
    PerfectHullRigidityPackage ι U V where
  inHull := inHull
  generatorsLinear := hι
  generatorsProjective _ _ _ := inferInstance
  transfer := QTransferData.ofQuasiIso (U := U.restrict ι) (V := V.restrict ι) M hM p hp

/-- Over a field, coefficientwise quasi-isomorphisms from degree-zero models into generator Homs
likewise supply a complete `PerfectHullRigidityPackage` (F l.1334–1354). -/
def ofQuasiIsoFromModel {F : Type} [Field F] {C C' : DGCat F} {I : Type} {ι : I → C.Obj}
    {U V : DGFunctor C C'}
    (inHull : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (hι : (C.full ι).IsLinear)
    (M : I → I → GComplex F)
    (hM : ∀ i j h q, h ≠ 0 → (M i j).deg h q = ⊥)
    (i : ∀ a b, GComplex.Hom (M a b) (C'.Hom (U.obj (ι a)) (V.obj (ι b))))
    (hi : ∀ a b, (i a b).QuasiIso) :
    PerfectHullRigidityPackage ι U V where
  inHull := inHull
  generatorsLinear := hι
  generatorsProjective _ _ _ := inferInstance
  transfer := QTransferData.ofQuasiIsoFromModel (U := U.restrict ι) (V := V.restrict ι) M hM i hi

/-- Bigraded negative-Hom vanishing on the generators from the transfer retraction. -/
theorem noNegHomQ (P : PerfectHullRigidityPackage ι U V) :
    NoNegHomQ (U.restrict ι) (V.restrict ι) :=
  P.transfer.noNegHom

/-- Negative-degree derived natural transformations vanish on the full perfect hull
(F l.1328–1340). -/
theorem cohomology_eq_zero_of_neg (P : PerfectHullRigidityPackage ι U V) {n : ℤ} (hn : n < 0)
    (c : (qDGCoeff U V).tower.Cohomology n) : c = 0 := by
  have := P.generatorsProjective
  exact qDGCoeff_cohomology_eq_zero_of_neg_inHull U V P.inHull P.generatorsLinear P.noNegHomQ hn c

/-- Morita restriction equivalence from the full perfect-hull quantum-graded dg tower to the
linear generator tower, in every degree `n`. -/
def restrictEquiv (P : PerfectHullRigidityPackage ι U V) (n : ℤ) :
    (qDGCoeff U V).tower.Cohomology n ≃ₗ[k]
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.Cohomology n :=
  (LinearEquiv.ofBijective _ (qDGCoeff_restrictMap_cohomology_bijective U V P.inHull n)).trans
    (qDGCoeffCohomologyEquiv P.generatorsLinear (U.restrict ι) (V.restrict ι) n)

/-- Full quantum-graded `H^0` rigidity equivalence on the perfect hull (F l.1328–1340). -/
def h0Equiv (P : PerfectHullRigidityPackage ι U V) :
    (qDGCoeff U V).tower.H0 ≃ₗ[k]
      QNatH0 P.generatorsLinear (U.restrict ι) (V.restrict ι) := by
  have := P.generatorsProjective
  exact qDGCoeffH0EquivInHull U V P.inHull P.generatorsLinear P.noNegHomQ

variable (P : PerfectHullRigidityPackage ι U V)

/-- Compatibility between `h0Equiv` and `restrictEquiv 0` via `qCoeffH0ToQNatH0`. -/
theorem h0Equiv_apply (c : (qDGCoeff U V).tower.H0) :
    P.h0Equiv c =
      qCoeffH0ToQNatH0 P.generatorsLinear (U.restrict ι) (V.restrict ι) (P.restrictEquiv 0 c) := rfl

/-- Extend a compatible finite prefix of length `m ≥ 2` on the linear generators to a degree-zero
cocycle of the generator tower. -/
def extendPrefixCycle {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.Tot)
    (hdeg : ∀ s < m,
      φ₀ s ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.D φ₀ s = 0) :
    (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.cycles 0 :=
  ⟨P.transfer.extend P.generatorsLinear m φ₀,
    Submodule.mem_inf.mpr
      ⟨fun s => (P.transfer.extend_spec P.generatorsLinear hm φ₀ hdeg hclosed s).1,
        LinearMap.mem_ker.mpr
          (funext fun s => (P.transfer.extend_spec P.generatorsLinear hm φ₀ hdeg hclosed s).2.1)⟩⟩

/-- Lift any compatible finite prefix of length `m ≥ 2` on the linear generators uniquely to a
derived natural transformation class in `(qDGCoeff U V).tower.H0` on the full perfect hull
(F l.1334–1354). -/
def liftPrefixToHullH0 {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.Tot)
    (hdeg : ∀ s < m,
      φ₀ s ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.D φ₀ s = 0) :
    (qDGCoeff U V).tower.H0 :=
  (P.restrictEquiv 0).symm
    ((qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.classOf
      (P.extendPrefixCycle hm φ₀ hdeg hclosed))

/-- Evaluating the rigid `H^0` equivalence on a lifted prefix recovers the cohomology class of
the prescribed length-zero generator component at every `(i, q)`. -/
theorem h0Equiv_liftPrefixToHullH0 {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.Tot)
    (hdeg : ∀ s < m,
      φ₀ s ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.D φ₀ s = 0)
    (x : I × ℤ) :
    ((P.h0Equiv (P.liftPrefixToHullH0 hm φ₀ hdeg hclosed)).val x).val =
      (C'.Hom (U.obj (ι x.1)) (V.obj (ι x.1))).cls (φ₀ 0 x)
        (by
          have h0 := (Tower.D_zero _ φ₀).symm.trans (hclosed 0 (by omega))
          exact congrFun h0 x) := by
  rw [P.h0Equiv_apply, liftPrefixToHullH0, LinearEquiv.apply_symm_apply]
  exact qCoeffH0ToQNatH0_classOf P.generatorsLinear (U.restrict ι) (V.restrict ι)
    (P.extendPrefixCycle hm φ₀ hdeg hclosed) x

/-- Two compatible finite prefixes on the generators whose length-zero components have equal
projections onto the degree-zero model lift to the exact same class in `(qDGCoeff U V).tower.H0`
on the full perfect hull (F l.1334–1354). -/
theorem liftPrefixToHullH0_eq_of_project_eq {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (φ₀ ψ₀ : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.Tot)
    (hdeg₁ : ∀ s < m₁,
      φ₀ s ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.deg s (0 - (s : ℤ)))
    (hclosed₁ : ∀ s < m₁,
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.D φ₀ s = 0)
    (hdeg₂ : ∀ s < m₂,
      ψ₀ s ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.deg s (0 - (s : ℤ)))
    (hclosed₂ : ∀ s < m₂,
      (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.D ψ₀ s = 0)
    (hproj : ∀ a : (C.full ι).grLin.Obj,
      (P.transfer.retract a.1 a.1).project.f (φ₀ 0 a) =
        (P.transfer.retract a.1 a.1).project.f (ψ₀ 0 a)) :
    P.liftPrefixToHullH0 hm₁ φ₀ hdeg₁ hclosed₁ =
      P.liftPrefixToHullH0 hm₂ ψ₀ hdeg₂ hclosed₂ := by
  unfold liftPrefixToHullH0
  congr 1
  exact qCoeff_classOf_eq_of_project_eq P.generatorsLinear P.transfer
    (P.extendPrefixCycle hm₁ φ₀ hdeg₁ hclosed₁)
    (P.extendPrefixCycle hm₂ ψ₀ hdeg₂ hclosed₂) hproj

/-- Closed degree-zero generator components whose naturality defect projects to zero in the model
lift to a derived natural transformation class in `(qDGCoeff U V).tower.H0` realizing their
cohomology classes on every generator (F l.1334–1354). -/
theorem exists_hullH0_of_project_natural
    (x : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).Col 0)
    (hx : x ∈ (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).colDeg 0 0)
    (hdx : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).dv 0 x = 0)
    (hnat : ∀ (a b : (C.full ι).grLin.Obj) (f : (C.full ι).grLin.Hom a b),
      (P.transfer.retract a.1 b.1).project.f
        ((qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).δ 0 x a b f) = 0) :
    ∃ c : (qDGCoeff U V).tower.H0, ∀ a : I × ℤ,
      ((P.h0Equiv c).val a).val =
        (C'.Hom (U.obj (ι a.1)) (V.obj (ι a.1))).cls (x a) (congrFun hdx a) := by
  obtain ⟨φ, hφ, hD, hφ0⟩ := P.transfer.exists_cocycle P.generatorsLinear x hx hdx hnat
  let z : (qCoeff P.generatorsLinear (U.restrict ι) (V.restrict ι)).tower.cycles 0 :=
    ⟨φ, Submodule.mem_inf.mpr ⟨hφ, LinearMap.mem_ker.mpr hD⟩⟩
  refine ⟨(P.restrictEquiv 0).symm ((qCoeff P.generatorsLinear _ _).tower.classOf z), fun a => ?_⟩
  rw [P.h0Equiv_apply, LinearEquiv.apply_symm_apply, qCoeffH0ToQNatH0_classOf]
  exact (C'.Hom (U.obj (ι a.1)) (V.obj (ι a.1))).cls_congr _ (congrFun hdx a) (congrFun hφ0 a)

end PerfectHullRigidityPackage

/-- Bundled bilinear quantum-graded rigidity and matching-Hom transfer package for dg functors
`U V : C₁ ⊗ C₂ → C'` out of the product of two perfect hulls (F l.307, 1328–1354). -/
structure BilinearPerfectHullRigidityPackage {C₁ C₂ C' : DGCat k} {I J : Type}
    (ι₁ : I → C₁.Obj) (ι₂ : J → C₂.Obj) (U V : DGFunctor (C₁.tensor C₂) C') where
  /-- Every formally quantum-shifted object of `C₁` lies in the perfect hull of `ι₁ × ℤ`. -/
  inHull₁ : ∀ x : C₁.Obj × ℤ, DGLinCat.InHull C₁.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x
  /-- Every formally quantum-shifted object of `C₂` lies in the perfect hull of `ι₂ × ℤ`. -/
  inHull₂ : ∀ y : C₂.Obj × ℤ, DGLinCat.InHull C₂.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y
  /-- The generator subcategory of `C₁` is linear. -/
  generatorsLinear₁ : (C₁.full ι₁).IsLinear
  /-- The generator subcategory of `C₂` is linear. -/
  generatorsLinear₂ : (C₂.full ι₂).IsLinear
  /-- Homogeneous arrow spaces between `C₁`-generators are projective. -/
  generatorsProjective₁ :
    ∀ (i i' : I) (q : ℤ), Module.Projective k ↥((C₁.Hom (ι₁ i) (ι₁ i')).deg 0 q)
  /-- Homogeneous arrow spaces between `C₂`-generators are projective. -/
  generatorsProjective₂ :
    ∀ (j j' : J) (q : ℤ), Module.Projective k ↥((C₂.Hom (ι₂ j) (ι₂ j')).deg 0 q)
  /-- Bigraded deformation-retract transfer data on pairs of generators `I × J`. -/
  transfer :
    QTransferData
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))

namespace BilinearPerfectHullRigidityPackage

variable {C₁ C₂ C' : DGCat k} {I J : Type} {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj}
  {U V : DGFunctor (C₁.tensor C₂) C'}

/-- Convert a bilinear perfect-hull package into a unary `PerfectHullRigidityPackage` on
`C₁ ⊗ C₂` over the pair generators `ι₁ × ι₂` (F l.307, 1328–1354). -/
def toUnary (B : BilinearPerfectHullRigidityPackage ι₁ ι₂ U V) :
    PerfectHullRigidityPackage
      (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)) U V where
  inHull := DGCat.tensor_inHull_gr B.inHull₁ B.inHull₂
  generatorsLinear := B.generatorsLinear₁.full_tensor B.generatorsLinear₂
  generatorsProjective := by
    have := B.generatorsProjective₁
    have := B.generatorsProjective₂
    exact tensor_deg_projective B.generatorsLinear₁ B.generatorsLinear₂
  transfer := B.transfer

/-- Field-formality constructor for bilinear perfect-hull rigidity from quasi-isomorphisms into
degree-zero models on `I × J` (F l.307, 1334–1354). -/
def ofQuasiIso {F : Type} [Field F] {C₁ C₂ C' : DGCat F} {I J : Type}
    {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj} {U V : DGFunctor (C₁.tensor C₂) C'}
    (inHull₁ : ∀ x : C₁.Obj × ℤ, DGLinCat.InHull C₁.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x)
    (inHull₂ : ∀ y : C₂.Obj × ℤ, DGLinCat.InHull C₂.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    (M : I × J → I × J → GComplex F)
    (hM : ∀ p q h r, h ≠ 0 → (M p q).deg h r = ⊥)
    (proj : ∀ p q : I × J,
      GComplex.Hom (C'.Hom (U.obj (ι₁ p.1, ι₂ p.2)) (V.obj (ι₁ q.1, ι₂ q.2))) (M p q))
    (hproj : ∀ p q, (proj p q).QuasiIso) :
    BilinearPerfectHullRigidityPackage ι₁ ι₂ U V where
  inHull₁ := inHull₁
  inHull₂ := inHull₂
  generatorsLinear₁ := hι₁
  generatorsLinear₂ := hι₂
  generatorsProjective₁ _ _ _ := inferInstance
  generatorsProjective₂ _ _ _ := inferInstance
  transfer :=
    QTransferData.ofQuasiIso
      (U := U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V := V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      M hM proj hproj

/-- Field-formality constructor for bilinear perfect-hull rigidity from quasi-isomorphisms out of
degree-zero models on `I × J` (F l.307, 1334–1354). -/
def ofQuasiIsoFromModel {F : Type} [Field F] {C₁ C₂ C' : DGCat F} {I J : Type}
    {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj} {U V : DGFunctor (C₁.tensor C₂) C'}
    (inHull₁ : ∀ x : C₁.Obj × ℤ, DGLinCat.InHull C₁.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x)
    (inHull₂ : ∀ y : C₂.Obj × ℤ, DGLinCat.InHull C₂.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    (M : I × J → I × J → GComplex F)
    (hM : ∀ p q h r, h ≠ 0 → (M p q).deg h r = ⊥)
    (incl : ∀ p q : I × J,
      GComplex.Hom (M p q) (C'.Hom (U.obj (ι₁ p.1, ι₂ p.2)) (V.obj (ι₁ q.1, ι₂ q.2))))
    (hincl : ∀ p q, (incl p q).QuasiIso) :
    BilinearPerfectHullRigidityPackage ι₁ ι₂ U V where
  inHull₁ := inHull₁
  inHull₂ := inHull₂
  generatorsLinear₁ := hι₁
  generatorsLinear₂ := hι₂
  generatorsProjective₁ _ _ _ := inferInstance
  generatorsProjective₂ _ _ _ := inferInstance
  transfer :=
    QTransferData.ofQuasiIsoFromModel
      (U := U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V := V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      M hM incl hincl

/-- Negative-degree derived natural transformations vanish on the product of perfect hulls. -/
theorem cohomology_eq_zero_of_neg (B : BilinearPerfectHullRigidityPackage ι₁ ι₂ U V)
    {n : ℤ} (hn : n < 0) (c : (qDGCoeff U V).tower.Cohomology n) : c = 0 :=
  B.toUnary.cohomology_eq_zero_of_neg hn c

variable (B : BilinearPerfectHullRigidityPackage ι₁ ι₂ U V)

/-- Bilinear quantum-graded `H^0` rigidity equivalence on the product of perfect hulls. -/
def h0Equiv :
    (qDGCoeff U V).tower.H0 ≃ₗ[k]
      QNatH0 (B.generatorsLinear₁.full_tensor B.generatorsLinear₂)
        (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
        (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))) :=
  B.toUnary.h0Equiv

/-- Lift a compatible finite prefix on the pair generators `I × J` to `(qDGCoeff U V).tower.H0`
on the full tensor product `C₁ ⊗ C₂`. -/
def liftPrefixToHullH0 {m : ℕ} (hm : 2 ≤ m)
    (φ₀ : (qCoeff (B.generatorsLinear₁.full_tensor B.generatorsLinear₂)
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))).tower.Tot)
    (hdeg : ∀ s < m,
      φ₀ s ∈ (qCoeff (B.generatorsLinear₁.full_tensor B.generatorsLinear₂)
        (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
        (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))).tower.deg
        s (0 - (s : ℤ)))
    (hclosed : ∀ s < m,
      (qCoeff (B.generatorsLinear₁.full_tensor B.generatorsLinear₂)
        (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
        (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))).tower.D
        φ₀ s = 0) :
    (qDGCoeff U V).tower.H0 :=
  B.toUnary.liftPrefixToHullH0 hm φ₀ hdeg hclosed

end BilinearPerfectHullRigidityPackage

/-- On an ungraded perfect hull of projective linear generators with `NoNegHom`, two strict
natural transformations whose cohomology classes agree on every generator `ι i` define the same
derived class in `(natDGCoeff U V).tower.H0` (F l.1328–1340). -/
theorem ungraded_strictNatTrans_toTowerH0_eq_of_generators {C C' : DGCat k} {I : Type}
    {ι : I → C.Obj} {U V : DGFunctor C C'}
    (h : ∀ a, DGLinCat.InHull C.units ι a) (hι : (C.full ι).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (ι i) (ι j)).V]
    (hneg : NoNegHom (U.restrict ι) (V.restrict ι))
    (η₁ η₂ : StrictNatTrans U V)
    (hgen : ∀ i : I,
      (C'.Hom (U.obj (ι i)) (V.obj (ι i))).cls (η₁.app (ι i)) (η₁.closed (ι i)) =
        (C'.Hom (U.obj (ι i)) (V.obj (ι i))).cls (η₂.app (ι i)) (η₂.closed (ι i))) :
    StrictNatTrans.toTowerH0 η₁ = StrictNatTrans.toTowerH0 η₂ := by
  apply (natDGCoeffH0EquivInHull U V h hι hneg).injective
  refine Subtype.ext (funext fun i => Subtype.ext ?_)
  rw [natDGCoeffH0EquivInHull_strictNatTrans, natDGCoeffH0EquivInHull_strictNatTrans]
  exact hgen i

end HullRigidity

/-! ## 2. Endpoint-bar slide transfer and coherent two-cell planar acceptance -/

section SlideAndAcceptance

open CategoryTheory MonoidalCategory
open DGCat TorusBand

universe v u

/-- Summary theorem assembling all three obstruction certificates of `TorusBandObstruction`
together with the balanced cap/two-wire boundary signs (K.5b; F l.1346–1383, 2591–2595). -/
theorem torusBand_obstruction_summary :
    (∀ D : PlanarRouting 4, ¬ CapAndWire D) ∧
    (∀ D : PlanarRouting 6, ¬ CapAndTwoWires D) ∧
    (¬ Nonempty (frontAction ⋙ backAction ⟶ backAction ⋙ frontAction)) ∧
    (¬ FrontPasting badComparison ∧ ¬ BackPasting badComparison) ∧
    (¬ ∀ m m' n, (badSlide (m + m') n).hom = (badSlide m n).hom ≫ (badSlide m' n).hom) ∧
    (balancedSigns 1 + balancedSigns 3 = 0 ∧
      balancedSigns 0 + balancedSigns 2 = 0 ∧
      balancedSigns 1 + balancedSigns 4 = 0 ∧
      balancedSigns 3 + balancedSigns 5 = 0) :=
  ⟨not_capAndWire, not_capAndTwoWires, no_ordered_slide,
    ⟨badComparison_not_frontPasting, badComparison_not_backPasting⟩,
    badSlide_not_front_pasting,
    ⟨balancedSigns_input, balancedSigns_pairs.1, balancedSigns_pairs.2.1,
      balancedSigns_pairs.2.2⟩⟩

/-- Canonical `TwoCellSlideData` induced by a braided monoidal category, with 1-morphism
equalities lifted to explicit 2-cells `ULift (PLift (f = g))` (K.5c.3; F l.1346–1383). -/
def braidedTwoCellSlideData (D : Type u) [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] : TwoCellSlideData D where
  slideHom front back := (β_ back front).hom
  slideInv front back := (β_ back front).inv
  TwoCell f g := ULift.{v} (PLift (f = g))
  homInv a b exterior :=
    ULift.up (PLift.up (by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight]))
  invHom a b exterior :=
    ULift.up (PLift.up (by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Iso.inv_hom_id, tensorHom_id,
        id_whiskerRight]))
  frontStack a₂ a₁ b exterior :=
    ULift.up (PLift.up (markedSlide_front_stack a₂ a₁ b exterior))
  backStack a b₂ b₁ exterior :=
    ULift.up (PLift.up (markedSlide_back_stack a b₂ b₁ exterior))

/-- Canonical `TwoCellCapSlide` for a `MarkedCap` in a braided monoidal category. -/
def braidedTwoCellCapSlide {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] (P : MarkedCap D) :
    TwoCellCapSlide (braidedTwoCellSlideData D) P where
  capSlide exterior :=
    ULift.up (PLift.up (by
      simpa only [markedSlide, MarkedCap.twoWireSlide, tensorIso_hom, Iso.refl_hom,
        braidedTwoCellSlideData] using P.cap_slide exterior))

/-- Upgrade any braided `CoherentPlanarRealization` to a `TwoCellPlanarRealization` over
`braidedTwoCellSlideData D` with trivial (zero) chain homotopies. -/
def braidedToTwoCellRealization {k : Type} [CommRing k] {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] (E : CoherentPlanarRealization k D) :
    TwoCellPlanarRealization k (braidedTwoCellSlideData D) where
  toCoherentPlanarRealization := E
  homotopy _ := 0
  homotopy_spec η x := by
    cases η with
    | up h =>
      cases h with
      | up heq =>
        subst heq
        simp

/-- The upgraded braided `TwoCellPlanarRealization` recovers the exact same realized slide
chain map as `CoherentPlanarRealization.slide`. -/
theorem braidedToTwoCellRealization_slide {k : Type} [CommRing k] {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] (E : CoherentPlanarRealization k D)
    (a b exterior : D) :
    (braidedToTwoCellRealization E).slide a b exterior = E.slide a b exterior := rfl

/-- The realized forward and inverse slides of a `TwoCellPlanarRealization` define an explicit
linear equivalence on coherent-bar cohomology (K.5c.3; F l.1346–1383). -/
def twoCellSlideMapHEquiv {k : Type} [CommRing k] {D : Type u} [Category.{v} D]
    [MonoidalCategory D] {S : TwoCellSlideData D} (E : TwoCellPlanarRealization k S)
    (a b exterior : D) :
    (E.kernel ((b ⊗ a) ⊗ exterior)).complex.H ≃ₗ[k]
      (E.kernel ((a ⊗ b) ⊗ exterior)).complex.H :=
  LinearEquiv.ofLinearMap (E.slide a b exterior).mapH (E.slideInv a b exterior).mapH
    (E.slide_H_inv a b exterior) (E.slide_inv_H a b exterior)

/-- Action of `twoCellSlideMapHEquiv` on cohomology classes. -/
theorem twoCellSlideMapHEquiv_apply {k : Type} [CommRing k] {D : Type u} [Category.{v} D]
    [MonoidalCategory D] {S : TwoCellSlideData D} (E : TwoCellPlanarRealization k S)
    (a b exterior : D) (x : (E.kernel ((b ⊗ a) ⊗ exterior)).complex.H) :
    twoCellSlideMapHEquiv E a b exterior x = (E.slide a b exterior).mapH x := rfl

/-- Conjugated cap/two-wire naturality on cohomology expressed via `twoCellSlideMapHEquiv`:
capping on the front equals sliding, capping on the back, and applying the inverse unit slide. -/
theorem twoCellSlideMapHEquiv_cap_naturality {k : Type} [CommRing k] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] {S : TwoCellSlideData D}
    (E : TwoCellPlanarRealization k S) (P : MarkedCap D) (C : TwoCellCapSlide S P)
    (exterior : D) :
    (E.operation ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)).chainMap.mapH =
      (twoCellSlideMapHEquiv E (𝟙_ D) P.twoWires exterior).symm.toLinearMap ∘ₗ
        (E.operation ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)).chainMap.mapH ∘ₗ
          (twoCellSlideMapHEquiv E P.capBlock P.twoWires exterior).toLinearMap := by
  have hcap := E.cap_twoWire_H P C exterior
  have hcomp := congrArg (fun f => (E.slideInv (𝟙_ D) P.twoWires exterior).mapH ∘ₗ f) hcap
  change (E.operation ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)).chainMap.mapH =
    (E.slideInv (𝟙_ D) P.twoWires exterior).mapH ∘ₗ
      (E.operation ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)).chainMap.mapH ∘ₗ
        (E.slide P.capBlock P.twoWires exterior).mapH
  simpa only [← LinearMap.comp_assoc, E.slide_inv_H, LinearMap.id_comp] using hcomp

/-- Packaged endpoint-bar slide transfer data over a linear source category `C`
(F l.1334–1383). Bundles the matching-Hom contraction `QTransferData` and a compatible finite
prefix `seed` of length `m ≥ 2`. -/
structure EndpointSlideTransferPackage {k : Type} [CommRing k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D) where
  /-- Bigraded matching-Hom contraction onto degree-zero models. -/
  transfer : QTransferData U V
  /-- Length of the prescribed geometric prefix (at least `2`). -/
  prefixLen : ℕ
  /-- The prefix includes at least arities `0` and `1`. -/
  two_le_prefixLen : 2 ≤ prefixLen
  /-- Prescribed partial cochain in the quantum-graded transformation tower. -/
  seed : (qCoeff hC U V).tower.Tot
  /-- Homogeneous degree condition on the prescribed prefix. -/
  seed_deg : ∀ s < prefixLen, seed s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ))
  /-- Total-differential cocycle condition on the prescribed prefix. -/
  seed_closed : ∀ s < prefixLen, (qCoeff hC U V).tower.D seed s = 0

namespace EndpointSlideTransferPackage

variable {k : Type} [CommRing k] {C D : DGCat k} {hC : C.IsLinear} {U V : DGFunctor C D}

/-- Construct an `EndpointSlideTransferPackage` over a field from coefficientwise
quasi-isomorphisms into degree-zero models via `QTransferField` (F l.1334–1354). -/
def ofQuasiIso {F : Type} [Field F] {C D : DGCat F} (hC : C.IsLinear) (U V : DGFunctor C D)
    (M : C.Obj → C.Obj → GComplex F) (hM : ∀ a b h q, h ≠ 0 → (M a b).deg h q = ⊥)
    (p : ∀ a b, GComplex.Hom (D.Hom (U.obj a) (V.obj b)) (M a b))
    (hp : ∀ a b, (p a b).QuasiIso)
    (m : ℕ) (hm : 2 ≤ m) (seed : (qCoeff hC U V).tower.Tot)
    (hdeg : ∀ s < m, seed s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (qCoeff hC U V).tower.D seed s = 0) :
    EndpointSlideTransferPackage hC U V where
  transfer := QTransferData.ofQuasiIso M hM p hp
  prefixLen := m
  two_le_prefixLen := hm
  seed := seed
  seed_deg := hdeg
  seed_closed := hclosed

/-- Construct an `EndpointSlideTransferPackage` over a field from coefficientwise
quasi-isomorphisms out of degree-zero models via `QTransferField` (F l.1334–1354). -/
def ofQuasiIsoFromModel {F : Type} [Field F] {C D : DGCat F} (hC : C.IsLinear)
    (U V : DGFunctor C D) (M : C.Obj → C.Obj → GComplex F)
    (hM : ∀ a b h q, h ≠ 0 → (M a b).deg h q = ⊥)
    (i : ∀ a b, GComplex.Hom (M a b) (D.Hom (U.obj a) (V.obj b)))
    (hi : ∀ a b, (i a b).QuasiIso)
    (m : ℕ) (hm : 2 ≤ m) (seed : (qCoeff hC U V).tower.Tot)
    (hdeg : ∀ s < m, seed s ∈ (qCoeff hC U V).tower.deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (qCoeff hC U V).tower.D seed s = 0) :
    EndpointSlideTransferPackage hC U V where
  transfer := QTransferData.ofQuasiIsoFromModel M hM i hi
  prefixLen := m
  two_le_prefixLen := hm
  seed := seed
  seed_deg := hdeg
  seed_closed := hclosed

variable (P : EndpointSlideTransferPackage hC U V)

/-- The recursively extended all-arity cochain in the quantum-graded transformation tower. -/
def extendedCochain : (qCoeff hC U V).tower.Tot :=
  P.transfer.extend hC P.prefixLen P.seed

/-- The extended cochain has total degree `0` in every column. -/
theorem extendedCochain_mem_totDeg :
    P.extendedCochain ∈ (qCoeff hC U V).tower.totDeg 0 :=
  fun s => (P.transfer.extend_spec hC P.two_le_prefixLen P.seed P.seed_deg P.seed_closed s).1

/-- The extended cochain is a total cocycle in every column. -/
theorem extendedCochain_D_eq_zero :
    (qCoeff hC U V).tower.D P.extendedCochain = 0 :=
  funext fun s =>
    (P.transfer.extend_spec hC P.two_le_prefixLen P.seed P.seed_deg P.seed_closed s).2.1

/-- Every column inside the prescribed prefix is retained verbatim. -/
theorem extendedCochain_prefix {s : ℕ} (hs : s < P.prefixLen) :
    P.extendedCochain s = P.seed s :=
  (P.transfer.extend_spec hC P.two_le_prefixLen P.seed P.seed_deg P.seed_closed s).2.2 hs

/-- The extended cochain packaged as a degree-zero cycle of `(qCoeff hC U V).tower`. -/
def cycle : (qCoeff hC U V).tower.cycles 0 :=
  ⟨P.extendedCochain,
    Submodule.mem_inf.mpr ⟨P.extendedCochain_mem_totDeg,
      LinearMap.mem_ker.mpr P.extendedCochain_D_eq_zero⟩⟩

/-- The resulting `H^0` class in `(qCoeff hC U V).tower.H0`. -/
def h0Class : (qCoeff hC U V).tower.H0 :=
  (qCoeff hC U V).tower.classOf P.cycle

/-- Transferred endpoint-bar operations via `SlideTransfer.transferredSlideOperations`. -/
def transferredOperations (e : D.Obj) (terminal : ℤ) :
    BarHigher.Operations (exteriorHom U e) (exteriorHom V e) :=
  transferredSlideOperations hC U V P.transfer e terminal P.prefixLen P.seed

/-- Every prescribed arity `< P.prefixLen` is preserved verbatim by `P.transferredOperations`. -/
theorem transferredOperations_prefix (e : D.Obj) (terminal : ℤ) {n : ℕ} (hn : n < P.prefixLen)
    (a : C.Obj) :
    P.transferredOperations e terminal n a =
      slideOperationsOfCochain hC U V e P.seed terminal n a :=
  transferredSlideOperations_prefix hC U V P.transfer e terminal P.two_le_prefixLen P.seed
    P.seed_deg P.seed_closed hn a

/-- All extended endpoint-bar operations realized from `P.extendedCochain` at exterior object `e`
and terminal quantum label `terminal` (F l.1334–1383). -/
def operations (e : D.Obj) (terminal : ℤ) :
    BarHigher.Operations (exteriorHom U e) (exteriorHom V e) :=
  slideOperationsOfCochain hC U V e P.extendedCochain terminal

/-- Every prescribed arity `< P.prefixLen` is preserved verbatim by `P.operations`. -/
theorem operations_prefix (e : D.Obj) (terminal : ℤ) {n : ℕ} (hn : n < P.prefixLen) (a : C.Obj) :
    P.operations e terminal n a = slideOperationsOfCochain hC U V e P.seed terminal n a :=
  slideOperationsOfCochain_congr hC U V e P.extendedCochain P.seed terminal n a
    (P.extendedCochain_prefix hn)

/-- On every arity inside the prescribed prefix, `P.transferredOperations` and `P.operations`
agree strictly. -/
theorem transferredOperations_eq_operations_of_lt (e : D.Obj) (terminal : ℤ) {n : ℕ}
    (hn : n < P.prefixLen) (a : C.Obj) :
    P.transferredOperations e terminal n a = P.operations e terminal n a :=
  (P.transferredOperations_prefix e terminal hn a).trans
    (P.operations_prefix e terminal hn a).symm

/-- Precomposition by any exterior arrow commutes with every arity of `P.operations`. -/
theorem operations_exterior (terminal : ℤ) (n : ℕ) (a : C.Obj) (e e' : D.Obj)
    (g : (D.Hom e' e).V) (x : (barT (exteriorHom U e) n a).V) :
    D.compL e' e (V.obj a) (P.operations e terminal n a x) g =
      P.operations e' terminal n a
        (mapT false (L := exteriorHom U e) (L' := exteriorHom U e')
          (fun b => (D.compL e' e (U.obj b)).flip g) n a x) :=
  slideOperationsOfCochain_exterior hC U V P.extendedCochain terminal n a e e' g x

/-- Length-zero evaluation of `P.operations` acts by postcomposition with `P.seed 0`. -/
theorem operations_zero (e : D.Obj) (terminal : ℤ) (a : C.Obj) (x : (D.Hom e (U.obj a)).V) :
    P.operations e terminal 0 a x =
      D.compL e (U.obj a) (V.obj a) (P.seed 0 (a, terminal)) x := by
  rw [P.operations_prefix e terminal (by have := P.two_le_prefixLen; omega) a]
  exact slideOperationsOfCochain_zero hC U V e P.seed terminal a x

/-- Length-one evaluation of `P.operations` acts by postcomposition with `P.seed 1`. -/
theorem operations_one (e : D.Obj) (terminal : ℤ) (a b : C.Obj) {f : (C.Hom a b).V} {q : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (x : (D.Hom e (U.obj a)).V) :
    P.operations e terminal 1 b (barGen C (exteriorHom U e).obj b a f x) =
      D.compL e (U.obj a) (V.obj b)
        (P.seed 1 (a, terminal - q) (b, terminal)
          (shiftLetter (b, terminal) a (0, q) rfl ⟨f, hf⟩)) x := by
  rw [P.operations_prefix e terminal (by have := P.two_le_prefixLen; omega) b]
  exact slideOperationsOfCochain_one hC U V e P.seed terminal a b hf x

/-- Length-one boundary equation (S5 homotopy naturality) for the transferred endpoint-bar
operations (F l.1334–1383). -/
theorem operations_one_boundary (e : D.Obj)
    (hshift : ∀ (a : C.Obj) (i j : ℤ), P.seed 0 (a, i) = P.seed 0 (a, j))
    (terminal : ℤ) (a b : C.Obj) {f : (C.Hom a b).V} {q : ℤ} (hf : f ∈ (C.Hom a b).deg 0 q)
    (x : (D.Hom e (U.obj a)).V) :
    let T := P.operations e terminal
    ((exteriorHom V e).obj b).d (T 1 b (barGen C (exteriorHom U e).obj b a f x)) +
      T 1 b (barGen C (exteriorHom U e).obj b a f ((D.Hom e (U.obj a)).d x)) =
    T 0 b (D.compL e (U.obj a) (U.obj b) ((U.map a b).f f) x) -
      (exteriorHom V e).actL a b f (T 0 a x) :=
  slideOperationsOfCochain_one_boundary hC U V e P.extendedCochain P.extendedCochain_mem_totDeg
    P.extendedCochain_D_eq_zero hshift terminal a b hf x

/-- Length-two boundary equation (T2 shifted-bar composite minus paste) for the transferred
endpoint-bar operations (F l.1334–1383). -/
theorem operations_two_boundary (e : D.Obj) (terminal : ℤ) (a b c : C.Obj)
    {f : (C.Hom a b).V} {g : (C.Hom b c).V} {q r : ℤ}
    (hf : f ∈ (C.Hom a b).deg 0 q) (hg : g ∈ (C.Hom b c).deg 0 r)
    (x : (D.Hom e (U.obj a)).V) :
    let a' : C.grLin.Obj := (a, terminal - r - q)
    let b' : C.grLin.Obj := (b, terminal - r)
    let c' : C.grLin.Obj := (c, terminal)
    let f' : C.grLin.Hom a' b' := shiftLetter b' a (0, q) rfl ⟨f, hf⟩
    let g' : C.grLin.Hom b' c' := shiftLetter c' b (0, r) rfl ⟨g, hg⟩
    let T := P.operations e terminal
    let composite : (D.Hom (U.obj a) (V.obj c)).V :=
      P.extendedCochain 1 a' c' (comp₂ C.grLin a' b' c' g' f')
    let word := fun y => barGen C (barT (exteriorHom U e) 1) c b g
      (barGen C (exteriorHom U e).obj b a f y)
    ((exteriorHom V e).obj c).d (T 2 c (word x)) -
      T 2 c (word ((D.Hom e (U.obj a)).d x)) =
    D.compL e (U.obj a) (V.obj c)
      (composite -
        D.compL (U.obj a) (U.obj b) (V.obj c) (P.extendedCochain 1 b' c' g') ((U.map a b).f f) -
        D.compL (U.obj a) (V.obj b) (V.obj c) ((V.map b c).f g) (P.extendedCochain 1 a' b' f'))
      x :=
  slideOperationsOfCochain_two_boundary hC U V e P.extendedCochain P.extendedCochain_mem_totDeg
    P.extendedCochain_D_eq_zero terminal a b c hf hg x

end EndpointSlideTransferPackage

/-- Unified acceptance package combining endpoint-bar matching-Hom transfer
(`EndpointSlideTransferPackage`) with coherent two-cell planar realization
(`TwoCellPlanarRealization`) and a marked cap/two-wire witness (`TwoCellCapSlide`)
(K.5c.3; F l.1334–1383, 2591–2595). -/
structure SlideTransferPlanarAcceptance {k : Type} [CommRing k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D)
    (M : Type u) [Category.{v} M] [MonoidalCategory M] where
  /-- Endpoint-bar higher transfer package on `U, V : C → D`. -/
  endpointTransfer : EndpointSlideTransferPackage hC U V
  /-- Explicit 1-morphism slides and 2-cell witnesses on the planar diagram category `M`. -/
  slideData : TwoCellSlideData M
  /-- Named marked cap and balanced two-wire configuration in `M`. -/
  markedCap : MarkedCap M
  /-- Explicit 2-cell witness for cap/two-wire naturality. -/
  capSlide : TwoCellCapSlide slideData markedCap
  /-- Coherent-bar realization consuming the explicit 2-cells as chain homotopies. -/
  realization : TwoCellPlanarRealization k slideData

namespace SlideTransferPlanarAcceptance

variable {k : Type} [CommRing k] {C D : DGCat k} {hC : C.IsLinear} {U V : DGFunctor C D}
  {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- Build a `SlideTransferPlanarAcceptance` from a braided `CoherentPlanarRealization` via
`braidedToTwoCellRealization`. -/
def ofBraided [BraidedCategory M]
    (endpointTransfer : EndpointSlideTransferPackage hC U V)
    (P : MarkedCap M) (E : CoherentPlanarRealization k M) :
    SlideTransferPlanarAcceptance hC U V M where
  endpointTransfer := endpointTransfer
  slideData := braidedTwoCellSlideData M
  markedCap := P
  capSlide := braidedTwoCellCapSlide P
  realization := braidedToTwoCellRealization E

/-- Joint acceptance certificate: every slide is a length-preserving quasi-isomorphism respecting
front stacking, back stacking, and marked cap/two-wire naturality on cohomology, while the
endpoint transfer preserves the prescribed prefix and satisfies exterior naturality. -/
theorem joint_acceptance_summary (A : SlideTransferPlanarAcceptance hC U V M)
    (a₂ a₁ b₂ b₁ exterior : M) (e : D.Obj) (terminal : ℤ) :
    ((A.realization.slide a₁ b₁ exterior).QuasiIso) ∧
    ((A.realization.slide (a₂ ⊗ a₁) b₁ exterior).mapH =
      (A.realization.operation (((α_ b₁ a₂ a₁).inv ≫ A.slideData.slideHom a₂ b₁ ▷ a₁ ≫
        (α_ a₂ b₁ a₁).hom ≫ a₂ ◁ A.slideData.slideHom a₁ b₁ ≫
        (α_ a₂ a₁ b₁).inv) ⊗ₘ 𝟙 exterior)).chainMap.mapH) ∧
    ((A.realization.slide a₁ (b₂ ⊗ b₁) exterior).mapH =
      (A.realization.operation (((α_ b₂ b₁ a₁).hom ≫ b₂ ◁ A.slideData.slideHom a₁ b₁ ≫
        (α_ b₂ a₁ b₁).inv ≫ A.slideData.slideHom a₁ b₂ ▷ b₁ ≫
        (α_ a₁ b₂ b₁).hom) ⊗ₘ 𝟙 exterior)).chainMap.mapH) ∧
    ((A.realization.slide (𝟙_ M) A.markedCap.twoWires exterior).mapH ∘ₗ
        (A.realization.operation
          ((𝟙 A.markedCap.twoWires ⊗ₘ A.markedCap.cap) ⊗ₘ 𝟙 exterior)).chainMap.mapH =
      (A.realization.operation
        ((A.markedCap.cap ⊗ₘ 𝟙 A.markedCap.twoWires) ⊗ₘ 𝟙 exterior)).chainMap.mapH ∘ₗ
        (A.realization.slide A.markedCap.capBlock A.markedCap.twoWires exterior).mapH) ∧
    (∀ n < A.endpointTransfer.prefixLen, ∀ c : C.Obj,
      A.endpointTransfer.operations e terminal n c =
        slideOperationsOfCochain hC U V e A.endpointTransfer.seed terminal n c) :=
  ⟨A.realization.slide_quasiIso a₁ b₁ exterior,
    A.realization.front_stack_H a₂ a₁ b₁ exterior,
    A.realization.back_stack_H a₁ b₂ b₁ exterior,
    A.realization.cap_twoWire_H A.markedCap A.capSlide exterior,
    fun _ hn c => A.endpointTransfer.operations_prefix e terminal hn c⟩

end SlideTransferPlanarAcceptance

end SlideAndAcceptance

/-! ## 3. Triangulated unipotence propagation across perfect hulls (`F.6a`) -/

section TriangulatedUnipotence

open CategoryTheory Category Limits Pretriangulated

universe v₁ v₂ u₁ u₂

section BasicNilpotence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Monotonicity of nilpotence exponents for `natPow`. -/
theorem natPow_eq_zero_of_le [Preadditive D] {F : C ⥤ D} (n : F ⟶ F) {X : C} {r R : ℕ}
    (h : natPow n X r = 0) (hle : r ≤ R) : natPow n X R = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [natPow_add, h, zero_comp]

/-- Nilpotence of a natural endomorphism transfers across any isomorphism. -/
theorem natTrans_pow_eq_zero_of_iso [Preadditive D] {F : C ⥤ D} (n : F ⟶ F) {X Y : C}
    (e : X ≅ Y) {r : ℕ} (hY : natPow n Y r = 0) : natPow n X r = 0 :=
  natTrans_pow_eq_zero_of_retract n e.hom e.inv e.hom_inv_id hY

/-- **Finite split-sum step** (mirroring `DGLinCat.Split` from `DGGeneratorsMorita`): if `X`
splits as a retract of a finite sum `∑ j, i j ≫ p j = 𝟙 X` and `n` is nilpotent on each summand
`g j`, then `n` is nilpotent on `X` with exponent `Finset.univ.sup r`. -/
theorem natTrans_pow_eq_zero_of_finiteSplit [Preadditive C] [Preadditive D] {F : C ⥤ D}
    [F.Additive] (n : F ⟶ F) {J : Type} [Fintype J] {g : J → C} {X : C}
    (i : ∀ j, X ⟶ g j) (p : ∀ j, g j ⟶ X) (hsum : ∑ j, i j ≫ p j = 𝟙 X)
    (r : J → ℕ) (hg : ∀ j, natPow n (g j) (r j) = 0) :
    natPow n X (Finset.univ.sup r) = 0 := by
  let R := Finset.univ.sup r
  have h1 : natPow n X R = F.map (∑ j, i j ≫ p j) ≫ natPow n X R := by
    rw [hsum, F.map_id, id_comp]
  rw [h1, CategoryTheory.Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [F.map_comp, assoc, natPow_naturality,
    natPow_eq_zero_of_le n (hg j) (Finset.le_sup (Finset.mem_univ j)), zero_comp, comp_zero]

end BasicNilpotence

section TriangulatedHullSection

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]

/-- **The thick triangulated (perfect) hull** of a family of generators `ι : I → C`: the smallest
predicate containing `ι` and closed under shifts, distinguished triangles, retracts, and finite
split decompositions (Paper F l.1466–1470, 1479–1482; node F.6a). -/
inductive TriangulatedHull {I : Type*} (ι : I → C) : C → Prop
  /-- Every generator belongs to the hull. -/
  | gen (i : I) : TriangulatedHull ι (ι i)
  /-- Closure under integer shifts `X⟦m⟧`. -/
  | shift {X : C} (m : ℤ) (hX : TriangulatedHull ι X) : TriangulatedHull ι (X⟦m⟧)
  /-- Closure under distinguished triangles (cones). -/
  | triangle (T : Triangle C) (hT : T ∈ distTriang C)
      (h₁ : TriangulatedHull ι T.obj₁) (h₂ : TriangulatedHull ι T.obj₂) :
      TriangulatedHull ι T.obj₃
  /-- Closure under retracts. -/
  | retract {X Y : C} (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X)
      (hY : TriangulatedHull ι Y) : TriangulatedHull ι X
  /-- Closure under finite split sums `∑ j, i j ≫ p j = 𝟙 X`. -/
  | finiteSplit {J : Type} [Fintype J] {g : J → C} {X : C}
      (i : ∀ j, X ⟶ g j) (p : ∀ j, g j ⟶ X) (hsum : ∑ j, i j ≫ p j = 𝟙 X)
      (hg : ∀ j, TriangulatedHull ι (g j)) : TriangulatedHull ι X

/-- Closure of `TriangulatedHull` under isomorphisms. -/
theorem TriangulatedHull.ofIso {I : Type*} {ι : I → C} {X Y : C} (e : X ≅ Y)
    (hY : TriangulatedHull ι Y) : TriangulatedHull ι X :=
  .retract e.hom e.inv e.hom_inv_id hY

/-- Transitivity of `TriangulatedHull`: if every `ι i` lies in the hull of `κ`, then every object
in the hull of `ι` lies in the hull of `κ`. -/
theorem TriangulatedHull.trans {I J : Type*} {ι : I → C} {κ : J → C} {X : C}
    (hX : TriangulatedHull ι X) (hι : ∀ i, TriangulatedHull κ (ι i)) :
    TriangulatedHull κ X := by
  induction hX with
  | gen i => exact hι i
  | shift m _ ih => exact .shift m ih
  | triangle T hT _ _ ih₁ ih₂ => exact .triangle T hT ih₁ ih₂
  | retract i p h _ ih => exact .retract i p h ih
  | finiteSplit i p hsum _ ih => exact .finiteSplit i p hsum ih

variable {D : Type u₂} [Category.{v₂} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ m : ℤ, (shiftFunctor D m).Additive] [Pretriangulated D]

/-- **Shift-stable unipotence propagation across a thick triangulated hull** (Paper F l.1466–1470,
1479–1482; node F.6a). If a natural endomorphism `n` of a triangulated additive functor `F` is
nilpotent on every shift `(ι i)⟦m⟧` of every generator, then `n` is nilpotent on every shift
`X⟦m⟧` of every object `X` in `TriangulatedHull ι`. -/
theorem natTrans_shift_pow_eq_zero_of_hull (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] (n : F ⟶ F) {I : Type*} {ι : I → C}
    (hgen : ∀ (i : I) (m : ℤ), ∃ r : ℕ, natPow n ((ι i)⟦m⟧) r = 0)
    {X : C} (hX : TriangulatedHull ι X) :
    ∀ m : ℤ, ∃ r : ℕ, natPow n (X⟦m⟧) r = 0 := by
  induction hX with
  | gen i =>
    exact hgen i
  | shift k _ ih =>
    intro m
    obtain ⟨r, hr⟩ := ih (k + m)
    exact ⟨r, natTrans_pow_eq_zero_of_iso n ((shiftFunctorAdd C k m).symm.app _) hr⟩
  | triangle T hT _ _ ih₁ ih₂ =>
    intro m
    have hTm : (Triangle.shiftFunctor C m).obj T ∈ distTriang C :=
      Triangle.shift_distinguished T hT m
    obtain ⟨r₁, hr₁⟩ := ih₁ (m + 1)
    obtain ⟨r₂, hr₂⟩ := ih₂ m
    have h₁ : natPow n (((Triangle.shiftFunctor C m).obj T).obj₁⟦(1 : ℤ)⟧) r₁ = 0 :=
      natTrans_pow_eq_zero_of_iso n ((shiftFunctorAdd C m 1).symm.app T.obj₁) hr₁
    exact ⟨r₁ + r₂, natTrans_pow_eq_zero_of_distinguished F n _ hTm h₁ hr₂⟩
  | retract i p h _ ih =>
    intro m
    obtain ⟨r, hr⟩ := ih m
    refine ⟨r, natTrans_pow_eq_zero_of_retract n ((shiftFunctor C m).map i)
      ((shiftFunctor C m).map p) ?_ hr⟩
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
  | finiteSplit i p hsum _ ih =>
    intro m
    choose r hr using fun j => ih j m
    refine ⟨Finset.univ.sup r, natTrans_pow_eq_zero_of_finiteSplit n
      (fun j => (shiftFunctor C m).map (i j)) (fun j => (shiftFunctor C m).map (p j)) ?_ r hr⟩
    calc ∑ j, (shiftFunctor C m).map (i j) ≫ (shiftFunctor C m).map (p j)
        = ∑ j, (shiftFunctor C m).map (i j ≫ p j) := by
          refine Finset.sum_congr rfl fun j _ => (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = (shiftFunctor C m).map (∑ j, i j ≫ p j) :=
          (CategoryTheory.Functor.map_sum _ _ _).symm
      _ = 𝟙 _ := by rw [hsum, CategoryTheory.Functor.map_id]

/-- **Perfect-hull nilpotence theorem** (`F.6a`; Paper F l.1466–1470, 1479–1482): if a natural
endomorphism `n : F ⟶ F` of a triangulated additive functor is nilpotent on every shifted
generator `(ι i)⟦m⟧`, then `n` is nilpotent on every object `X` of `TriangulatedHull ι`. -/
theorem natTrans_pow_eq_zero_of_hull (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (n : F ⟶ F) {I : Type*} {ι : I → C}
    (hgen : ∀ (i : I) (m : ℤ), ∃ r : ℕ, natPow n ((ι i)⟦m⟧) r = 0)
    {X : C} (hX : TriangulatedHull ι X) :
    ∃ r : ℕ, natPow n X r = 0 := by
  obtain ⟨r, hr⟩ := natTrans_shift_pow_eq_zero_of_hull F n hgen hX 0
  exact ⟨r, natTrans_pow_eq_zero_of_iso n ((shiftFunctorZero C ℤ).symm.app X) hr⟩

/-- **Unipotence on the perfect hull** (Paper F l.1466–1470): if `u : F ⟶ F` equals the identity
on every shifted generator `(ι i)⟦m⟧`, then `u - 𝟙 F` is nilpotent on every object of
`TriangulatedHull ι`. -/
theorem natTrans_unipotent_of_hull (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (u : F ⟶ F) {I : Type*} {ι : I → C}
    (hgen : ∀ (i : I) (m : ℤ), u.app ((ι i)⟦m⟧) = 𝟙 (F.obj ((ι i)⟦m⟧)))
    {X : C} (hX : TriangulatedHull ι X) :
    ∃ r : ℕ, natPow (u - 𝟙 F) X r = 0 := by
  refine natTrans_pow_eq_zero_of_hull F (u - 𝟙 F) (fun i m => ⟨1, ?_⟩) hX
  simp [natPow, hgen i m]

/-- **Unipotence of the ratio of two natural equivalences** (Paper F l.1466–1470; blueprint-F
§5.7 decision S5): if `α β : F ≅ G` agree on all shifted generators, then `α.hom ≫ β.inv` is
unipotent on every object of `TriangulatedHull ι`. -/
theorem natTrans_ratio_unipotent_of_hull {F G : C ⥤ D} [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] (α β : F ≅ G) {I : Type*} {ι : I → C}
    (hgen : ∀ (i : I) (m : ℤ), α.hom.app ((ι i)⟦m⟧) = β.hom.app ((ι i)⟦m⟧))
    {X : C} (hX : TriangulatedHull ι X) :
    ∃ r : ℕ, natPow (α.hom ≫ β.inv - 𝟙 F) X r = 0 := by
  refine natTrans_unipotent_of_hull F (α.hom ≫ β.inv) (fun i m => ?_) hX
  change α.hom.app ((ι i)⟦m⟧) ≫ β.inv.app ((ι i)⟦m⟧) = 𝟙 (F.obj ((ι i)⟦m⟧))
  rw [hgen i m]
  exact congrArg (fun η : F ⟶ F => η.app ((ι i)⟦m⟧)) β.hom_inv_id

end TriangulatedHullSection

/-! ### Bridging `DGGeneratorsMorita` and `DGLinCat.InHull` with triangulated unipotence -/

section DGMoritaUnipotence

variable {k : Type} [CommRing k]

/-- **Morita nilpotence descent on `DGCoeff` cohomology** (`DGGeneratorsMorita`): if a linear
endomorphism `T` of `M.tower.Cohomology n` intertwines with an endomorphism `Tgen` on the
restricted generator cohomology `(M.restrict ι).tower.Cohomology n` along
`DGCoeff.restrictCohomologyEquiv`, and `Tgen ^ r = 0`, then `T ^ r = 0`. -/
theorem dgCoeff_endomorphism_pow_eq_zero_of_restrict {C : DGLinCat k} {u : C.toLinCat.Units}
    {I : Type} {ι : I → C.Obj} (M : DGCoeff C) (S : ∀ a, Split u ι a)
    (hu : M.Unital u) (hS : DGLinCat.SplitClosed S) (n : ℤ)
    (T : M.tower.Cohomology n →ₗ[k] M.tower.Cohomology n)
    (Tgen : (M.restrict ι).tower.Cohomology n →ₗ[k] (M.restrict ι).tower.Cohomology n)
    (hcomm : ∀ c, M.restrictCohomologyEquiv S hu hS n (T c) =
      Tgen (M.restrictCohomologyEquiv S hu hS n c))
    {r : ℕ} (hnil : Tgen ^ r = 0) :
    T ^ r = 0 := by
  let e := M.restrictCohomologyEquiv S hu hS n
  have hpow : ∀ (m : ℕ) (c : M.tower.Cohomology n), e ((T ^ m) c) = (Tgen ^ m) (e c) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [pow_succ', pow_succ']
      change e (T ((T ^ m) c)) = Tgen ((Tgen ^ m) (e c))
      rw [hcomm, ih]
  refine LinearMap.ext fun c => e.injective ?_
  rw [hpow r c, hnil, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **Morita unipotence descent on `DGCoeff` cohomology**: if `U` restricts via
`DGCoeff.restrictCohomologyEquiv` to a unipotent endomorphism `Ugen` (`(Ugen - 1) ^ r = 0`), then
`(U - 1) ^ r = 0` on the full tower cohomology. -/
theorem dgCoeff_unipotent_of_restrict {C : DGLinCat k} {u : C.toLinCat.Units}
    {I : Type} {ι : I → C.Obj} (M : DGCoeff C) (S : ∀ a, Split u ι a)
    (hu : M.Unital u) (hS : DGLinCat.SplitClosed S) (n : ℤ)
    (U : M.tower.Cohomology n →ₗ[k] M.tower.Cohomology n)
    (Ugen : (M.restrict ι).tower.Cohomology n →ₗ[k] (M.restrict ι).tower.Cohomology n)
    (hcomm : ∀ c, M.restrictCohomologyEquiv S hu hS n (U c) =
      Ugen (M.restrictCohomologyEquiv S hu hS n c))
    {r : ℕ} (huni : (Ugen - LinearMap.id) ^ r = 0) :
    (U - LinearMap.id) ^ r = 0 :=
  dgCoeff_endomorphism_pow_eq_zero_of_restrict M S hu hS n (U - LinearMap.id)
    (Ugen - LinearMap.id)
    (fun c => by
      change M.restrictCohomologyEquiv S hu hS n (U c - c) =
        Ugen (M.restrictCohomologyEquiv S hu hS n c) - M.restrictCohomologyEquiv S hu hS n c
      rw [map_sub, hcomm]) huni

/-- Realization of a dg linear category `C_dg` with units `u` into a pretriangulated category `T`,
sending closed degree-zero arrows to morphisms, `DGLinCat.Cone` data to distinguished triangles,
and odd retracts to retracts of integer shifts. -/
structure PerfectHullRealization (C : DGLinCat k) (u : C.toLinCat.Units)
    (T : Type u₁) [Category.{v₁} T] [HasShift T ℤ] [HasZeroObject T] [Preadditive T]
    [∀ m : ℤ, (shiftFunctor T m).Additive] [Pretriangulated T] where
  /-- Assignment on objects. -/
  obj : C.Obj → T
  /-- Assignment on closed degree-zero arrows. -/
  mapZ0 : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.dH a b f = 0 → C.odd a b f = 0 → f ∈ C.degH a b 0 → (obj a ⟶ obj b)
  /-- Preservation of identities. -/
  mapZ0_one : ∀ (a : C.Obj) (hd : C.dH a a (u.one a) = 0) (ho : C.odd a a (u.one a) = 0)
    (hdeg : u.one a ∈ C.degH a a 0), mapZ0 (u.one a) hd ho hdeg = 𝟙 (obj a)
  /-- Preservation of composition of closed degree-zero arrows. -/
  mapZ0_comp : ∀ {a b c : C.Obj} {g : C.Hom b c} {f : C.Hom a b}
    (hdg : C.dH b c g = 0) (hog : C.odd b c g = 0) (hdegg : g ∈ C.degH b c 0)
    (hdf : C.dH a b f = 0) (hof : C.odd a b f = 0) (hdegf : f ∈ C.degH a b 0)
    (hdc : C.dH a c (C.comp a b c g f) = 0) (hoc : C.odd a c (C.comp a b c g f) = 0)
    (hdegc : C.comp a b c g f ∈ C.degH a c 0),
    mapZ0 (C.comp a b c g f) hdc hoc hdegc =
      mapZ0 f hdf hof hdegf ≫ mapZ0 g hdg hog hdegg
  /-- Preservation of finite sums of closed degree-zero arrows. -/
  mapZ0_sum : ∀ {a b : C.Obj} {J : Type} [Fintype J] (f : J → C.Hom a b)
    (hdf : ∀ j, C.dH a b (f j) = 0) (hof : ∀ j, C.odd a b (f j) = 0)
    (hdegf : ∀ j, f j ∈ C.degH a b 0)
    (hds : C.dH a b (∑ j, f j) = 0) (hos : C.odd a b (∑ j, f j) = 0)
    (hdegs : (∑ j, f j) ∈ C.degH a b 0),
    mapZ0 (∑ j, f j) hds hos hdegs = ∑ j, mapZ0 (f j) (hdf j) (hof j) (hdegf j)
  /-- `DGLinCat.Cone` data realizes to a distinguished triangle in `T`. -/
  cone_distinguished : ∀ {x y c : C.Obj}, C.Cone u x y c →
    ∃ Δ : Triangle T, Δ ∈ distTriang T ∧ Δ.obj₁ = obj x ∧ Δ.obj₂ = obj y ∧ Δ.obj₃ = obj c
  /-- Closed odd retracts of degree `d` realize to retracts of the `d`-shifted object in `T`. -/
  oddRetract_shift : ∀ {x z : C.Obj} {d : ℤ}, Odd d →
    ∀ (α : C.Hom x z) (β : C.Hom z x),
      C.comp _ _ _ β α = u.one x → C.dH _ _ α = 0 → C.dH _ _ β = 0 →
      C.odd _ _ α = α → C.odd _ _ β = β → α ∈ C.degH _ _ d → β ∈ C.degH _ _ (-d) →
      ∃ (i : obj x ⟶ (obj z)⟦d⟧) (p : (obj z)⟦d⟧ ⟶ obj x), i ≫ p = 𝟙 (obj x)

/-- Every object in the dg perfect hull `DGLinCat.InHull u ι` maps under a
`PerfectHullRealization` into `TriangulatedHull (R.obj ∘ ι)`. -/
theorem inHull_to_triangulatedHull {C : DGLinCat k} {u : C.toLinCat.Units}
    {T : Type u₁} [Category.{v₁} T] [HasShift T ℤ] [HasZeroObject T] [Preadditive T]
    [∀ m : ℤ, (shiftFunctor T m).Additive] [Pretriangulated T]
    (R : PerfectHullRealization C u T) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    {I : Type} {ι : I → C.Obj} {a : C.Obj} (ha : DGLinCat.InHull u ι a) :
    TriangulatedHull (R.obj ∘ ι) (R.obj a) := by
  induction ha with
  | gen i =>
    exact .gen i
  | @split J g x S hS _ ih =>
    have hdf : ∀ j, C.dH x x (C.comp x (g (S.g j)) x (S.p j) (S.i j)) = 0 := fun j => by
      rw [DGLinCat.dH_comp_left (hS.p_dH j) (hS.p_odd j), hS.i_dH j, map_zero]
    have hof : ∀ j, C.odd x x (C.comp x (g (S.g j)) x (S.p j) (S.i j)) = 0 := fun j => by
      rw [DGLinCat.odd_comp_left (hS.p_odd j), hS.i_odd j, map_zero]
    have hdegf : ∀ j, C.comp x (g (S.g j)) x (S.p j) (S.i j) ∈ C.degH x x 0 := fun j => by
      have hc := C.comp_deg x (g (S.g j)) x 0 0 (S.p j) (hS.p_deg j) (S.i j) (hS.i_deg j)
      rwa [add_zero] at hc
    have hds : C.dH x x (∑ j, C.comp x (g (S.g j)) x (S.p j) (S.i j)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hdf j
    have hos : C.odd x x (∑ j, C.comp x (g (S.g j)) x (S.p j) (S.i j)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hof j
    have hdegs : (∑ j, C.comp x (g (S.g j)) x (S.p j) (S.i j)) ∈ C.degH x x 0 :=
      Submodule.sum_mem _ fun j _ => hdegf j
    have hsumT :
        ∑ j, R.mapZ0 (S.i j) (hS.i_dH j) (hS.i_odd j) (hS.i_deg j) ≫
          R.mapZ0 (S.p j) (hS.p_dH j) (hS.p_odd j) (hS.p_deg j) = 𝟙 (R.obj x) := by
      calc ∑ j, R.mapZ0 (S.i j) (hS.i_dH j) (hS.i_odd j) (hS.i_deg j) ≫
              R.mapZ0 (S.p j) (hS.p_dH j) (hS.p_odd j) (hS.p_deg j)
          = ∑ j, R.mapZ0 (C.comp x (g (S.g j)) x (S.p j) (S.i j))
              (hdf j) (hof j) (hdegf j) := by
            refine Finset.sum_congr rfl fun j _ =>
              (R.mapZ0_comp (hS.p_dH j) (hS.p_odd j) (hS.p_deg j)
                (hS.i_dH j) (hS.i_odd j) (hS.i_deg j) (hdf j) (hof j) (hdegf j)).symm
        _ = R.mapZ0 (∑ j, C.comp x (g (S.g j)) x (S.p j) (S.i j)) hds hos hdegs :=
            (R.mapZ0_sum _ hdf hof hdegf hds hos hdegs).symm
        _ = 𝟙 (R.obj x) := by
            have hcongr : ∀ {f₁ f₂ : C.Hom x x} (_ : f₁ = f₂) hd₁ ho₁ hdeg₁ hd₂ ho₂ hdeg₂,
                R.mapZ0 f₁ hd₁ ho₁ hdeg₁ = R.mapZ0 f₂ hd₂ ho₂ hdeg₂ := by
              rintro f _ rfl _ _ _ _ _ _
              rfl
            exact (hcongr S.sum hds hos hdegs (S.sum ▸ hds) (S.sum ▸ hos) (hone x)).trans
              (R.mapZ0_one x (S.sum ▸ hds) (S.sum ▸ hos) (hone x))
    exact .finiteSplit
      (g := fun j => R.obj (g (S.g j)))
      (fun j => R.mapZ0 (S.i j) (hS.i_dH j) (hS.i_odd j) (hS.i_deg j))
      (fun j => R.mapZ0 (S.p j) (hS.p_dH j) (hS.p_odd j) (hS.p_deg j))
      hsumT (fun j => ih (S.g j))
  | cone H _ _ ihx ihy =>
    obtain ⟨Δ, hΔ, h1, h2, h3⟩ := R.cone_distinguished H
    rw [← h3]
    exact .triangle Δ hΔ (h1.symm ▸ ihx) (h2.symm ▸ ihy)
  | @oddRetract x z d hd α β hβα hα hβ hαo hβo hαd hβd _ ih =>
    obtain ⟨i, p, hip⟩ := R.oddRetract_shift hd α β hβα hα hβ hαo hβo hαd hβd
    exact .retract i p hip (.shift d ih)

/-- **Triangulated nilpotence propagation from dg generators across `DGLinCat.InHull`**
(Paper F l.1466–1470, 1479–1482; combining `Unipotent`, `DGGeneratorsMorita`, and `DGHull`). -/
theorem natTrans_pow_eq_zero_of_dgInHull {C : DGLinCat k} {u : C.toLinCat.Units}
    {T : Type u₁} [Category.{v₁} T] [HasShift T ℤ] [HasZeroObject T] [Preadditive T]
    [∀ m : ℤ, (shiftFunctor T m).Additive] [Pretriangulated T]
    {T' : Type u₂} [Category.{v₂} T'] [HasShift T' ℤ] [HasZeroObject T'] [Preadditive T']
    [∀ m : ℤ, (shiftFunctor T' m).Additive] [Pretriangulated T']
    (R : PerfectHullRealization C u T) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (F : T ⥤ T') [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] (n : F ⟶ F)
    {I : Type} {ι : I → C.Obj}
    (hgen : ∀ (i : I) (m : ℤ), ∃ r : ℕ, natPow n ((R.obj (ι i))⟦m⟧) r = 0)
    {a : C.Obj} (ha : DGLinCat.InHull u ι a) :
    ∃ r : ℕ, natPow n (R.obj a) r = 0 :=
  natTrans_pow_eq_zero_of_hull F n hgen (inHull_to_triangulatedHull R hone ha)

end DGMoritaUnipotence

end TriangulatedUnipotence

/-! ## 4. Simultaneous normalized-bar Fubini compatibility (Route S K.9) -/

section SimultaneousFubini

open DirectSum Trace

variable {k : Type} [CommRing k]

/-! ### Involution, generator, naturality, and triple-index coherence for `sumFubini` -/

/-- `swapLabels` is its own inverse. -/
theorem swapLabels_symm (I J : Type) : (swapLabels I J).symm = swapLabels J I := rfl

/-- Applying `swapLabels` twice is the identity. -/
theorem swapLabels_involutive {I J : Type} (x : Σ _ : I, J) :
    swapLabels J I (swapLabels I J x) = x := rfl

/-- `sumFubini` is involutive on every doubly-indexed direct sum (Route S K.9). -/
theorem sumFubini_involutive {I J : Type} (M : I → J → ModuleCat k)
    (x : ⨁ i : I, ⨁ j : J, M i j) :
    sumFubini (fun j i => M i j) (sumFubini M x) = x := by
  ext i j
  rfl

/-- The inverse of `sumFubini M` is `sumFubini (fun j i => M i j)`. -/
theorem sumFubini_symm {I J : Type} (M : I → J → ModuleCat k) :
    (sumFubini M).symm = sumFubini (fun j i => M i j) := by
  ext x i j
  rfl

/-- Effect of `sumFubini` on a single generator inserted at `(i, j)`. -/
theorem sumFubini_lof_lof {I J : Type} [DecidableEq I] [DecidableEq J]
    (M : I → J → ModuleCat k) (i : I) (j : J) (m : M i j) :
    sumFubini M
        (DirectSum.lof k I (fun i => ⨁ j : J, M i j) i
          (DirectSum.lof k J (fun j => M i j) j m)) =
      DirectSum.lof k J (fun j => ⨁ i : I, M i j) j
        (DirectSum.lof k I (fun i => M i j) i m) := by
  ext j' i'
  rw [sumFubini_apply]
  simp only [DirectSum.lof_eq_of]
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj
      simp only [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne j j' _ hj,
        DirectSum.of_eq_of_ne j j' _ hj]
      rfl
  · by_cases hj : j' = j
    · subst hj
      rw [DirectSum.of_eq_of_ne i i' _ hi, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne i i' _ hi]
      rfl
    · rw [DirectSum.of_eq_of_ne i i' _ hi, DirectSum.of_eq_of_ne j j' _ hj]
      rfl

/-- Naturality of `sumFubini` with respect to any family of componentwise linear maps
`f : ∀ i j, M i j →ₗ[k] N i j` (Route S K.9). -/
theorem sumFubini_natural {I J : Type} {M N : I → J → ModuleCat k}
    (f : ∀ i j, M i j →ₗ[k] N i j) :
    (sumFubini N).toLinearMap ∘ₗ DirectSum.lmap (fun i => DirectSum.lmap (f i)) =
      DirectSum.lmap (fun j => DirectSum.lmap (fun i => f i j)) ∘ₗ (sumFubini M).toLinearMap := by
  ext x j i
  rfl

/-- Swap the outer two indices of a triply-indexed direct sum. -/
def tripleSwapOuter {I J L : Type} (M : I → J → L → ModuleCat k) :
    (⨁ i : I, ⨁ j : J, ⨁ l : L, M i j l) ≃ₗ[k]
      (⨁ j : J, ⨁ i : I, ⨁ l : L, M i j l) :=
  sumFubini (fun i j => ModuleCat.of k (⨁ l : L, M i j l))

/-- Swap the inner two indices of a triply-indexed direct sum. -/
def tripleSwapInner {I J L : Type} (M : I → J → L → ModuleCat k) :
    (⨁ i : I, ⨁ j : J, ⨁ l : L, M i j l) ≃ₗ[k]
      (⨁ i : I, ⨁ l : L, ⨁ j : J, M i j l) :=
  LinearEquiv.ofLinearMap
    (DirectSum.lmap (fun i => (sumFubini (M i)).toLinearMap))
    (DirectSum.lmap (fun i => (sumFubini (M i)).symm.toLinearMap))
    (by ext x i l j; rfl)
    (by ext x i j l; rfl)

/-- **Triple-index Yang-Baxter coherence for `sumFubini`** (Route S K.9): the two three-step
reversals `(I, J, L) ↦ (L, J, I)` agree identically on every component. -/
theorem triple_sumFubini_yangBaxter {I J L : Type} (M : I → J → L → ModuleCat k) :
    ((tripleSwapOuter M).trans (tripleSwapInner (fun j i l => M i j l))).trans
        (tripleSwapOuter (fun j l i => M i j l)) =
      ((tripleSwapInner M).trans (tripleSwapOuter (fun i l j => M i j l))).trans
        (tripleSwapInner (fun l i j => M i j l)) := by
  ext x l j i
  rfl

/-! ### Involution, functoriality, and naturality for `normalizationOrder` -/

/-- Action of `normalizationOrder` on iterated quotient classes `[[v]]`. -/
theorem normalizationOrder_mkQ {V : Type} [AddCommGroup V] [Module k V]
    (S T : Submodule k V) (v : V) :
    normalizationOrder S T ((T.map S.mkQ).mkQ (S.mkQ v)) = (S.map T.mkQ).mkQ (T.mkQ v) := rfl

/-- `normalizationOrder` is involutive: swapping twice returns the identity. -/
theorem normalizationOrder_involutive {V : Type} [AddCommGroup V] [Module k V]
    (S T : Submodule k V) (x : (V ⧸ S) ⧸ T.map S.mkQ) :
    normalizationOrder T S (normalizationOrder S T x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  rfl

/-- The inverse of `normalizationOrder S T` is `normalizationOrder T S`. -/
theorem normalizationOrder_symm {V : Type} [AddCommGroup V] [Module k V]
    (S T : Submodule k V) :
    (normalizationOrder S T).symm = normalizationOrder T S := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  rfl

/-- Induced linear map on double quotients from a linear map `f : V →ₗ[k] W` preserving both
normalization submodules. -/
def mapDoubleQuotient {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {S T : Submodule k V} {S' T' : Submodule k W} (f : V →ₗ[k] W)
    (hS : S.map f ≤ S') (hT : T.map f ≤ T') :
    ((V ⧸ S) ⧸ T.map S.mkQ) →ₗ[k] ((W ⧸ S') ⧸ T'.map S'.mkQ) :=
  Submodule.mapQ (T.map S.mkQ) (T'.map S'.mkQ)
    (Submodule.mapQ S S' f (Submodule.map_le_iff_le_comap.mp hS))
    (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hx
      refine Submodule.mem_comap.mpr ?_
      change S'.mkQ (f t) ∈ T'.map S'.mkQ
      exact Submodule.mem_map_of_mem (hT (Submodule.mem_map_of_mem ht)))

/-- Action of `mapDoubleQuotient` on iterated quotient classes `[[v]]`. -/
theorem mapDoubleQuotient_mkQ {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {S T : Submodule k V} {S' T' : Submodule k W}
    (f : V →ₗ[k] W) (hS : S.map f ≤ S') (hT : T.map f ≤ T') (v : V) :
    mapDoubleQuotient f hS hT ((T.map S.mkQ).mkQ (S.mkQ v)) =
      (T'.map S'.mkQ).mkQ (S'.mkQ (f v)) := rfl

/-- Naturality of `normalizationOrder` with respect to any linear map preserving both
normalization submodules (Route S K.9). -/
theorem normalizationOrder_natural {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {S T : Submodule k V} {S' T' : Submodule k W}
    (f : V →ₗ[k] W) (hS : S.map f ≤ S') (hT : T.map f ≤ T') :
    (normalizationOrder S' T').toLinearMap ∘ₗ mapDoubleQuotient f hS hT =
      mapDoubleQuotient f hT hS ∘ₗ (normalizationOrder S T).toLinearMap := by
  ext v
  rfl

/-- Functoriality of `mapDoubleQuotient` on the identity map. -/
theorem mapDoubleQuotient_id {V : Type} [AddCommGroup V] [Module k V]
    (S T : Submodule k V) :
    mapDoubleQuotient (LinearMap.id : V →ₗ[k] V) (by simp) (by simp) =
      (LinearMap.id : ((V ⧸ S) ⧸ T.map S.mkQ) →ₗ[k] ((V ⧸ S) ⧸ T.map S.mkQ)) := by
  ext v
  rfl

/-- Functoriality of `mapDoubleQuotient` on composites. -/
theorem mapDoubleQuotient_comp {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {S₁ T₁ : Submodule k U} {S₂ T₂ : Submodule k V} {S₃ T₃ : Submodule k W}
    (g : V →ₗ[k] W) (f : U →ₗ[k] V)
    (hS₁ : S₁.map f ≤ S₂) (hT₁ : T₁.map f ≤ T₂)
    (hS₂ : S₂.map g ≤ S₃) (hT₂ : T₂.map g ≤ T₃) :
    mapDoubleQuotient g hS₂ hT₂ ∘ₗ mapDoubleQuotient f hS₁ hT₁ =
      mapDoubleQuotient (g ∘ₗ f)
        (by rw [Submodule.map_comp]; exact (Submodule.map_mono hS₁).trans hS₂)
        (by rw [Submodule.map_comp]; exact (Submodule.map_mono hT₁).trans hT₂) := by
  ext u
  rfl

/-- Induced linear equivalence on double quotients from a linear equivalence `e : V ≃ₗ[k] W`
transporting `S` and `T` to `S.map e` and `T.map e`. -/
def equivDoubleQuotient {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (e : V ≃ₗ[k] W) (S T : Submodule k V) :
    ((V ⧸ S) ⧸ T.map S.mkQ) ≃ₗ[k]
      ((W ⧸ S.map e.toLinearMap) ⧸ (T.map e.toLinearMap).map (S.map e.toLinearMap).mkQ) :=
  LinearEquiv.ofLinearMap
    (mapDoubleQuotient e.toLinearMap le_rfl le_rfl)
    (mapDoubleQuotient e.symm.toLinearMap
      (by rw [← Submodule.map_comp]; simp)
      (by rw [← Submodule.map_comp]; simp))
    (by
      ext w
      change ((T.map e.toLinearMap).map (S.map e.toLinearMap).mkQ).mkQ
          ((S.map e.toLinearMap).mkQ (e (e.symm w))) =
        ((T.map e.toLinearMap).map (S.map e.toLinearMap).mkQ).mkQ ((S.map e.toLinearMap).mkQ w)
      simp)
    (by
      ext v
      change (T.map S.mkQ).mkQ (S.mkQ (e.symm (e v))) = (T.map S.mkQ).mkQ (S.mkQ v)
      simp)

/-! ### Simultaneous sum-and-normalization Fubini compatibility package -/

/-- A doubly-indexed family of modules equipped with two independent normalization submodules
(such as left-bar and right-bar degenerate-slot submodules) for simultaneous normalized bars
(Route S K.9; F l.427–438, 549–576). -/
structure SimultaneousBarFubiniPackage (k : Type) [CommRing k] (I J : Type) where
  /-- The doubly-indexed family of chain summands. -/
  summand : I → J → ModuleCat k
  /-- First normalization submodule (e.g. degeneracies in the `I`-bar). -/
  leftNorm : Submodule k (⨁ i : I, ⨁ j : J, summand i j)
  /-- Second normalization submodule (e.g. degeneracies in the `J`-bar). -/
  rightNorm : Submodule k (⨁ i : I, ⨁ j : J, summand i j)

namespace SimultaneousBarFubiniPackage

variable {I J : Type} (P : SimultaneousBarFubiniPackage k I J)

/-- The raw doubly-indexed direct sum. -/
abbrev RawSum : Type := ⨁ i : I, ⨁ j : J, P.summand i j

/-- The doubly-normalized bar module obtained by quotienting first by `leftNorm` and then by
`rightNorm`. -/
abbrev DoubleQuotient : Type :=
  (P.RawSum ⧸ P.leftNorm) ⧸ P.rightNorm.map P.leftNorm.mkQ

/-- The swapped package on `J × I`, obtained by transporting both normalization submodules along
`sumFubini` and exchanging their roles. -/
def swapped : SimultaneousBarFubiniPackage k J I where
  summand j i := P.summand i j
  leftNorm := P.rightNorm.map (sumFubini P.summand).toLinearMap
  rightNorm := P.leftNorm.map (sumFubini P.summand).toLinearMap

/-- Path 1 of simultaneous Fubini: first reindex the direct sum via `sumFubini`, then swap the
normalization order via `normalizationOrder`. -/
def reindexThenSwap : P.DoubleQuotient ≃ₗ[k] P.swapped.DoubleQuotient :=
  (equivDoubleQuotient (sumFubini P.summand) P.leftNorm P.rightNorm).trans
    (normalizationOrder (P.leftNorm.map (sumFubini P.summand).toLinearMap)
      (P.rightNorm.map (sumFubini P.summand).toLinearMap))

/-- Path 2 of simultaneous Fubini: first swap the normalization order via `normalizationOrder`,
then reindex the direct sum via `sumFubini`. -/
def swapThenReindex : P.DoubleQuotient ≃ₗ[k] P.swapped.DoubleQuotient :=
  (normalizationOrder P.leftNorm P.rightNorm).trans
    (equivDoubleQuotient (sumFubini P.summand) P.rightNorm P.leftNorm)

/-- **Simultaneous Fubini compatibility** (Route S K.9): reindexing the doubly-indexed direct sum
and swapping the order of the two normalizations commute strictly. -/
theorem simultaneousFubini_comm : P.reindexThenSwap = P.swapThenReindex := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  rfl

/-- Applying `swapped` twice recovers the original `SimultaneousBarFubiniPackage` strictly. -/
theorem swapped_swapped : P.swapped.swapped = P := by
  cases P with
  | mk summand leftNorm rightNorm =>
    have hcomp :
        (sumFubini (fun j i => summand i j)).toLinearMap ∘ₗ (sumFubini summand).toLinearMap =
          LinearMap.id := by
      ext x i j
      rfl
    have hL :
        (leftNorm.map (sumFubini summand).toLinearMap).map
            (sumFubini (fun j i => summand i j)).toLinearMap = leftNorm := by
      rw [← Submodule.map_comp, hcomp, Submodule.map_id]
    have hR :
        (rightNorm.map (sumFubini summand).toLinearMap).map
            (sumFubini (fun j i => summand i j)).toLinearMap = rightNorm := by
      rw [← Submodule.map_comp, hcomp, Submodule.map_id]
    simp only [swapped, hL, hR]

/-- **Simultaneous Fubini involution** (Route S K.9): applying `reindexThenSwap` to `P` followed
by `P.swapped` recovers the canonical equality `P.swapped.swapped = P` on every element. -/
theorem simultaneousFubini_involutive (x : P.DoubleQuotient) :
    P.swapped.reindexThenSwap (P.reindexThenSwap x) =
      cast (congrArg DoubleQuotient P.swapped_swapped.symm) x := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
  have hcast :
      ∀ {Q : SimultaneousBarFubiniPackage k I J} (hQ : Q = P)
        (w : ⨁ i : I, ⨁ j : J, P.summand i j),
        (Q.rightNorm.map Q.leftNorm.mkQ).mkQ (Q.leftNorm.mkQ (cast (congrArg RawSum hQ.symm) w)) =
          cast (congrArg DoubleQuotient hQ.symm)
            ((P.rightNorm.map P.leftNorm.mkQ).mkQ (P.leftNorm.mkQ w)) := by
    intro Q hQ w
    subst hQ
    rfl
  change (P.swapped.swapped.rightNorm.map P.swapped.swapped.leftNorm.mkQ).mkQ
      (P.swapped.swapped.leftNorm.mkQ
        (sumFubini (fun j i => P.summand i j) (sumFubini P.summand v))) = _
  rw [sumFubini_involutive]
  exact hcast P.swapped_swapped v

/-- A morphism of `SimultaneousBarFubiniPackage`s: componentwise linear maps whose induced
direct-sum map preserves both normalization submodules. -/
structure Hom (P Q : SimultaneousBarFubiniPackage k I J) where
  /-- Componentwise linear map at each pair of indices `(i, j)`. -/
  comp : ∀ i j, P.summand i j →ₗ[k] Q.summand i j
  /-- Preservation of the first normalization submodule. -/
  map_leftNorm :
    P.leftNorm.map (DirectSum.lmap (fun i => DirectSum.lmap (comp i))) ≤ Q.leftNorm
  /-- Preservation of the second normalization submodule. -/
  map_rightNorm :
    P.rightNorm.map (DirectSum.lmap (fun i => DirectSum.lmap (comp i))) ≤ Q.rightNorm

/-- The induced linear map on double quotients from a morphism of packages. -/
def Hom.mapQuot {P Q : SimultaneousBarFubiniPackage k I J} (φ : Hom P Q) :
    P.DoubleQuotient →ₗ[k] Q.DoubleQuotient :=
  mapDoubleQuotient (DirectSum.lmap (fun i => DirectSum.lmap (φ.comp i)))
    φ.map_leftNorm φ.map_rightNorm

/-- The swapped morphism `P.swapped → Q.swapped` on `J × I`. -/
def Hom.swap {P Q : SimultaneousBarFubiniPackage k I J} (φ : Hom P Q) :
    Hom P.swapped Q.swapped where
  comp j i := φ.comp i j
  map_leftNorm := by
    change (P.rightNorm.map (sumFubini P.summand).toLinearMap).map
        (DirectSum.lmap (fun j => DirectSum.lmap (fun i => φ.comp i j))) ≤
      Q.rightNorm.map (sumFubini Q.summand).toLinearMap
    rw [← Submodule.map_comp, ← sumFubini_natural φ.comp, Submodule.map_comp]
    exact Submodule.map_mono φ.map_rightNorm
  map_rightNorm := by
    change (P.leftNorm.map (sumFubini P.summand).toLinearMap).map
        (DirectSum.lmap (fun j => DirectSum.lmap (fun i => φ.comp i j))) ≤
      Q.leftNorm.map (sumFubini Q.summand).toLinearMap
    rw [← Submodule.map_comp, ← sumFubini_natural φ.comp, Submodule.map_comp]
    exact Submodule.map_mono φ.map_leftNorm

/-- **Naturality of simultaneous Fubini** (Route S K.9): `reindexThenSwap` commutes with the
double-quotient map induced by any morphism of `SimultaneousBarFubiniPackage`s. -/
theorem simultaneousFubini_natural {P Q : SimultaneousBarFubiniPackage k I J} (φ : Hom P Q) :
    Q.reindexThenSwap.toLinearMap ∘ₗ φ.mapQuot =
      φ.swap.mapQuot ∘ₗ P.reindexThenSwap.toLinearMap := by
  ext v
  change (Q.swapped.rightNorm.map Q.swapped.leftNorm.mkQ).mkQ
      (Q.swapped.leftNorm.mkQ
        (sumFubini Q.summand (DirectSum.lmap (fun i => DirectSum.lmap (φ.comp i)) v))) =
    (Q.swapped.rightNorm.map Q.swapped.leftNorm.mkQ).mkQ
      (Q.swapped.leftNorm.mkQ
        (DirectSum.lmap (fun j => DirectSum.lmap (fun i => φ.comp i j))
          (sumFubini P.summand v)))
  exact congrArg
    (fun z => (Q.swapped.rightNorm.map Q.swapped.leftNorm.mkQ).mkQ (Q.swapped.leftNorm.mkQ z))
    (LinearMap.congr_fun (sumFubini_natural φ.comp) v)

end SimultaneousBarFubiniPackage

end SimultaneousFubini

end ExoticS4.Strict.DGHullTransferAcceptanceAssembly
