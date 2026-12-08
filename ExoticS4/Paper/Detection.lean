/-
Paper X, Theorem 1.2 (torus detection) and Theorem 1.1: assembly.
-/
module

public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Paper.DetectionCapLift
public import ExoticS4.Paper.GeometricDetectionModules

/-!
# Torus detection (paper X, Theorems 1.1 and 1.2)

`DetectionSetup G` bundles the constructions of the paper for one pair of primes: the knot-bar
sphere, the pin, the vacuum sewing, the polygon module and the page estimate.
`DetectionInputs G` names the dependent C6–C11 construction inputs on the local C3 theory.
`DetectionInputs.toSetup` and `exists_detectionSetup_of_inputs` assemble them without
admissions. The unconditional `exists_detectionSetup` obtains C3 and then admits only
existence of these named inputs; constructing that joint witness remains open.

From a `DetectionSetup` the theorems below are proved, not assumed: equality of images
(node G.1), Theorem 1.2 (node G.2), Theorem 1.1(1) (node G.3a) and the headline (node G.3b).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- C6: the chosen knot-bar sphere and its based exterior marking
(X 815–963, 1103–1116). This record asserts no existence of the construction. -/
structure DetectionManifold where
  /-- The knot primes chosen in X 1103–1116. -/
  (p₁ p₂ : ℕ)
  prime₁ : p₁.Prime
  prime₂ : p₂.Prime
  distinct : p₁ ≠ p₂
  five_le₁ : 5 ≤ p₁
  five_le₂ : 5 ≤ p₂
  /-- The marked knot-bar sphere (C6, X 815–963). -/
  sphere : KnotBarSphere p₁ p₂
  /-- Based exterior and bar-group comparisons (C6, X 816–963). -/
  groups : SphereGroupMarking sphere

/-- C7: the pin and its based page loops on the very bars of C6
(X 1330–1468, 1998–2004). -/
structure DetectionPin (m : DetectionManifold) where
  /-- The pin on the placed knot bars (C7, X 1330–1468). -/
  pin : MatchedPin k m.sphere.bars
  pin_bar : ∀ i, (pin.marking i).bar = (m.sphere.placedBar i).marked
  /-- Based representatives of the page loops (X 1998–2004). -/
  loops : BasedPageLoops pin

/-- The knot-bar sphere, pin and marked vacuum sewing for one member of the
family (construct nodes C6–C8). The ordinary coefficient comparison and chosen
closed evaluation are C8 inputs, beyond the local C3 theory. -/
structure DetectionGeometry (G : DerivedGluingTheory k) extends DetectionManifold where
  /-- Ordinary scalar extension to the pin field (X 273–280). -/
  ordinary : RationalFillingComparison G.lasagna sphere
  /-- The pin on the placed knot bars (C7, X 1330–1468). -/
  pin : MatchedPin k sphere.bars
  pin_bar : ∀ i, (pin.marking i).bar = (sphere.placedBar i).marked
  /-- Based representatives of the page loops (X 1998–2004). -/
  loops : BasedPageLoops pin
  /-- The chosen vacuum sewing on this sphere and pin (C8, X 1984–2028). -/
  sewing : VacuumSewing G sphere pin
  /-- The actual three-page refinement with supported cap lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing loops (CapLift.ofPolygonPairs sewing.eval)

/-- C8: the ordinary coefficient comparison, vacuum sewing and actual three-page
refinement on the specified C6 sphere and C7 pin (X 1991–2028, 8164–8169). -/
structure DetectionVacuum (G : DerivedGluingTheory k) (m : DetectionManifold)
    (p : DetectionPin (k := k) m) where
  /-- Ordinary scalar extension to the pin field (X 273–280). -/
  ordinary : RationalFillingComparison G.lasagna m.sphere
  /-- The chosen vacuum sewing on this sphere and pin (C8, X 1984–2028). -/
  sewing : VacuumSewing G m.sphere p.pin
  /-- The actual three-page refinement with supported cap lifts (X 8164–8169). -/
  pageSewing : DetectionPageSewing sewing p.loops (CapLift.ofPolygonPairs sewing.eval)

/-- Assemble only the C6–C8 records, keeping all their geometric inputs explicit. -/
def DetectionVacuum.geometry {G : DerivedGluingTheory k} {m : DetectionManifold}
    {p : DetectionPin (k := k) m} (v : DetectionVacuum G m p) : DetectionGeometry G where
  toDetectionManifold := m
  ordinary := v.ordinary
  pin := p.pin
  pin_bar := p.pin_bar
  loops := p.loops
  sewing := v.sewing
  pageSewing := v.pageSewing

/-- All geometric and module data used by the detection theorem
(X 8156–8180). -/
structure DetectionSetup (G : DerivedGluingTheory k) extends DetectionGeometry G where
  /-- The fixed ordinary evaluation of this cut (F l.275–280). -/
  cutEvaluation : ClosedEvaluation k G.lasagna sphere.X sphere.o sphere.cutY
  eval_eq : sewing.eval = cutEvaluation
  /-- The meridional cut comparison from C9 on the same disk theory (X l.1752–1760). -/
  annular : AnnularTheory k
  /-- The comparison with the full meridional trace of the chosen disk theory. -/
  annularComparison : AnnularComparison G.gl2 annular
  /-- The polygon module (C10). -/
  polygon : PolygonModule sewing
  annular_eq : polygon.annular = annular
  annularComparison_eq : (annular_eq ▸ polygon.annularTie) = annularComparison
  /-- Scalar comparison on the ordinary and first-jet charts (X l.6090–6177). -/
  traceLocalization : PolygonTraceLocalization polygon
  /-- The page estimate (C11). -/
  page : PageEstimate polygon
  /-- Pointed cap and omitted-seam comparisons (X l.7962–8038, 8160–8173). -/
  finalComparison : FinalSewingComparison page

/-- Geometric construction inputs before calculating either detection sign
(X 6498–6523, 8096–8127, 8162–8173). The original cut evaluation is already
specified by C8, and the annular theory and comparison by the polygon data. -/
structure DetectionConstruction (G : DerivedGluingTheory k) extends DetectionGeometry G where
  /-- The polygon model and the splitting at the algebra level. -/
  sector : PolygonSectorData sewing
  /-- Horizontal cuts, page and polygon markings, and pointed cap comparisons. -/
  modules : SeamVolume.GeometricModules sector
  /-- The independent ordinary and first-jet trace comparison. -/
  traceLocalization : PolygonTraceLocalization modules.polygon
  /-- Page estimates prior to the vacuum-sign boundary. -/
  estimates : PageEstimateData modules.polygon
  /-- Base-change and omitted-seam tests of the same cap maps. -/
  finalTests : FinalSewingTests (modules.page estimates) modules.caps

/-- Construct C10 and C11 from unsigned module data and their local
geometric markings. Neither positive-sector statement, the boundary for the
volume action, nor the cap intertwining square is a construction input
(X 6498–6523, 8096–8127, 8162–8173). -/
noncomputable def DetectionConstruction.toSetup {G : DerivedGluingTheory k}
    (d : DetectionConstruction G) : DetectionSetup G where
  toDetectionGeometry := d.toDetectionGeometry
  cutEvaluation := d.sewing.eval
  eval_eq := rfl
  annular := d.sector.annular
  annularComparison := d.sector.annularTie
  polygon := d.modules.polygon
  annular_eq := rfl
  annularComparison_eq := rfl
  traceLocalization := d.traceLocalization
  page := d.modules.page d.estimates
  finalComparison := d.modules.finalComparison d.estimates d.finalTests

/-- Named, dependent C6–C11 construction inputs on the local C3 theory
(X 6498–6523, 7962–8038, 8096–8127, 8156–8180).

C9 is compared with the same disk theory and tied to the C10 sector. The
markings construct both positive signs and the supported cap comparison;
neither sign is assumed separately. This record asserts no existence and
does not certify a numerical good prime for an integral marking (X 8121–8125). -/
structure DetectionInputs (G : DerivedGluingTheory ℂ) where
  /-- C6: the sphere and its based exterior marking (X 815–963). -/
  c6 : DetectionManifold
  /-- C7: the pin and based page loops on these bars (X 1330–1468, 1998–2004). -/
  c7 : DetectionPin (k := ℂ) c6
  /-- C8: ordinary comparison, vacuum sewing and page refinement (X 1991–2028, 8164–8169). -/
  c8 : DetectionVacuum G c6 c7
  /-- C9: the meridional annular theory (X 1752–1760). -/
  c9 : AnnularTheory ℂ
  /-- C9's comparison with this disk theory (X 1752–1760). -/
  c9Comparison : AnnularComparison G.gl2 c9
  /-- C10: the polygon sector data (X 6498–6523). -/
  c10Sector : PolygonSectorData c8.sewing
  /-- C10 uses the chosen C9 theory (X 6498–6523). -/
  c10Annular : c10Sector.annular = c9
  /-- C10 uses the same C9 comparison (X 6498–6523). -/
  c10Comparison : (c10Annular ▸ c10Sector.annularTie) = c9Comparison
  /-- C10: horizontal cuts and geometric module markings (X 8096–8127). -/
  c10Markings : SeamVolume.GeometricModules c10Sector
  /-- C10: ordinary and first-jet trace localization (X 6090–6177). -/
  c10Trace : PolygonTraceLocalization c10Markings.polygon
  /-- C11: page estimates before the vacuum-sign boundary (X 6741–7632). -/
  c11Estimates : PageEstimateData c10Markings.polygon
  /-- C11: base-change and omitted-seam tests of these cap maps (X 8162–8173). -/
  c11Tests : FinalSewingTests (c10Markings.page c11Estimates) c10Markings.caps

/-- Assemble C6–C11 from the named inputs, including the proved positive signs
and supported cap comparison (X 6498–6523, 8096–8127, 8162–8173). -/
noncomputable def DetectionInputs.toSetup {G : DerivedGluingTheory ℂ}
    (inputs : DetectionInputs G) : DetectionSetup G where
  toDetectionGeometry := inputs.c8.geometry
  cutEvaluation := inputs.c8.sewing.eval
  eval_eq := rfl
  annular := inputs.c9
  annularComparison := inputs.c9Comparison
  polygon := inputs.c10Markings.polygon
  annular_eq := inputs.c10Annular
  annularComparison_eq := inputs.c10Comparison
  traceLocalization := inputs.c10Trace
  page := inputs.c10Markings.page inputs.c11Estimates
  finalComparison := inputs.c10Markings.finalComparison inputs.c11Estimates inputs.c11Tests


/-- **Conditional assembly of C6–C11 on the local C3 theory**
(X 6498–6523, 7962–8038, 8096–8127, 8156–8180).
No existence of the named geometric inputs is asserted. -/
theorem exists_detectionSetup_of_inputs (G : DerivedGluingTheory ℂ)
    (inputs : DetectionInputs G) : Nonempty (DetectionSetup G) :=
  ⟨inputs.toSetup⟩

/-- **Construct nodes C3, C6–C11** (F Sections 1–2; X Sections 2–13):
one local theory over `ℂ` has the named, compatible detection inputs.

The conditional assembly is proved above; the remaining admission is joint
existence of `DetectionInputs` on the theory obtained from C3. Local C3 data
alone do not construct the chosen evaluation or the nonvanishing comparisons
(review `blueprint/astra-skeleton-review.md`, item 4). This scaffolding does
not establish their geometric existence or certify a numerical good prime.
The field is `ℂ` because C7 needs eigenvalue ratios multiplicatively independent
modulo algebraic constants (Proposition 3.4(2), X 1464–1468). -/
theorem exists_detectionSetup :
    ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G) := by
  obtain ⟨G⟩ := exists_derivedGluingTheory ℂ
  obtain ⟨inputs⟩ : Nonempty (DetectionInputs G) := by sorry
  exact ⟨G, exists_detectionSetup_of_inputs G inputs⟩

namespace DetectionSetup

variable {G : DerivedGluingTheory k} (D : DetectionSetup G)

/-- The integral lift of each marked insertion is supported in its closed polygon
cap (X l.8164–8169). -/
noncomputable abbrev lifts := CapLift.ofPolygonPairs D.sewing.eval

/-- The class `c_j ∈ H V(X)` of `j` parallel torus pairs on polygon `0` (X l.8158-8160). -/
noncomputable abbrev torusClass (j : ℕ) : D.sewing.eval.V.H :=
  D.sewing.eval.torusClass (D.sphere.cap 0) j

/-- The left map `H V(X) → H W^fin` of X l.8161-8165. -/
noncomputable def toFin :
    D.sewing.eval.V.H →ₗ[k] D.polygon.Wfin.H :=
  D.polygon.fin.mapH ∘ₗ D.sewing.toClv

/-- **Node G.1, equality of images** (X l.8160-8173): "under the two maps
`H^{0,0} V(X_i) → H^{0,0} W^fin ← (A_f)_{00}`, `c_j` and `t^j` have the same image." -/
theorem toFin_torusClass (j : ℕ) :
    D.toFin (D.torusClass j) = D.polygon.scalFin (D.polygon.t 0 ^ j) := by
  simp only [toFin, LinearMap.comp_apply, torusClass, D.sewing.toClv_torusClass j]
  exact D.polygon.fin_torus j

/-- Follow the supported integral lift through the two actual cap module maps.
The image is the power of the ordinary polygon trace paired with the marked page
vacuum (X l.8160–8173). -/
theorem localized_pair (j : ℕ) :
    (D.polygon.vacuumToFinal.pushBarTensor D.finalComparison.right D.finalComparison.left).mapH
      (D.sewing.toClv (D.sewing.eval.caps.pair _ (D.lifts j).transverse (D.lifts j).lift)) =
      D.polygon.scalFin (D.polygon.t 0 ^ j) := by
  simpa only [toFin, torusClass, LinearMap.comp_apply, ← D.finalComparison.fin_eq,
    (D.lifts j).pair_eq] using D.toFin_torusClass j

/-- **Theorem 1.2 (Torus detection)** (node G.2; X l.269-272, proof l.8156-8180): "The images
in `H^{0,0} V(X_i)` of the surfaces in Theorem 1.1(1), including the empty filling, are
linearly independent." -/
theorem torus_detection [IsAlgClosed k] : LinearIndependent k D.torusClass :=
  linearIndependent_of_detection D.toFin D.polygon.scalFin D.page.scalFin_injective
    D.torusClass (fun j : ℕ => D.polygon.t 0 ^ j) D.polygon.t_pow_linearIndependent
    D.toFin_torusClass

/-- **Theorem 1.1(1)** (node G.3a; X l.75-80, proof l.273-280): the parallel torus pairs are
linearly independent in the skein lasagna module. -/
theorem torusPairs_linearIndependent [IsAlgClosed k] :
    LinearIndependent k
      (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) :=
  D.sewing.eval.torusPairs_linearIndependent (D.sphere.cap 0)
    D.torus_detection

open scoped TensorProduct in
/-- The ordinary rational parallel pairs detect the same family before extension to the
pin field. Their ball-label tuples are empty (X l.269–280, 8156–8173). -/
theorem rational_torusPairs_of_linearIndependent
    (h : LinearIndependent k (G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0))) :
    LinearIndependent ℚ
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) := by
  let : Module ℚ (G.lasagna.S D.sphere.X D.sphere.o) := Module.compHom _ (algebraMap ℚ k)
  let : IsScalarTower ℚ k (G.lasagna.S D.sphere.X D.sphere.o) :=
    ⟨fun r a x => by rw [Algebra.smul_def r a]; exact mul_smul _ _ _⟩
  let f := (D.ordinary.fillings.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ k (D.ordinary.rational.S D.sphere.X D.sphere.o) 1)
  apply LinearIndependent.of_comp f
  have hj (j : ℕ) :
      f (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) j) =
        G.lasagna.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) j := by
    refine (D.ordinary.filling_eq (D.sphere.polygonPairs D.ordinary.rational j)).trans ?_
    apply congrArg G.lasagna.cls
    congr 1
    funext i
    exact Fin.elim0 i
  simpa only [Function.comp_def, hj] using h.restrict_scalars' ℚ

/-- Apply ordinary rational descent to the independence obtained from the two detection
maps (X l.269–280). -/
theorem rational_torusPairs_linearIndependent [IsAlgClosed k] :
    LinearIndependent ℚ
      (D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0)) :=
  D.rational_torusPairs_of_linearIndependent D.torusPairs_linearIndependent

/-- **Theorem 1.1(2), "not diffeomorphic"** (node G.3b, ordinary route; blueprint 1.5): the
knot-bar sphere is not diffeomorphic to `S⁴`. -/
theorem isEmpty_diffeo [IsAlgClosed k] : IsEmpty (D.sphere.X.Diffeo standardS4) :=
  D.ordinary.rational.isEmpty_diffeo_of_linearIndependent D.sphere.X D.sphere.o
    (fun i : Fin 2 => D.ordinary.rational.torusPairs D.sphere.X D.sphere.o (D.sphere.cap 0) i)
    (D.rational_torusPairs_linearIndependent.comp (fun i : Fin 2 => (i : ℕ)) Fin.val_injective)

end DetectionSetup

end ExoticS4
