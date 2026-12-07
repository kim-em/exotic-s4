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
sphere, the pin, the vacuum sewing, the polygon module and the page estimate. The existence
of a gluing theory with a detection setup (`exists_detectionSetup`) is the construct node for
the structure parameters `C3`, `C6`-`C8`, `C10`, `C11` of `PLAN.md`. The components are
dependent (each is built from the previous one), so their construction is one existence
statement; it is to be proved by constructing the gluing theory, defining the five components
in turn and proving their fields.

From a `DetectionSetup` the theorems below are proved, not assumed: equality of images
(node G.1), Theorem 1.2 (node G.2), Theorem 1.1(1) (node G.3a) and the headline (node G.3b).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k]

/-- The knot-bar sphere, pin and marked vacuum sewing for one member of the family
(construct nodes C6–C8).

* `p₁, p₂`: the primes of `X_i = X(K(p₁), K(p₂))`, chosen by the density argument "Varying the
  prime" (node I.19; X l.1103-1116). -/
structure DetectionGeometry (G : DerivedGluingTheory k) where
  /-- The two primes. -/
  (p₁ p₂ : ℕ)
  prime₁ : p₁.Prime
  prime₂ : p₂.Prime
  distinct : p₁ ≠ p₂
  /-- "For an odd prime `p ≥ 5`" (X l.951). -/
  five_le₁ : 5 ≤ p₁
  five_le₂ : 5 ≤ p₂
  /-- The knot-bar sphere (C6). -/
  sphere : KnotBarSphere p₁ p₂
  /-- The based C6 comparisons for the marked exterior and the pin (X l.815–963). -/
  groups : SphereGroupMarking sphere
  /-- The ordinary coefficient extension to the chosen pin field (X l.273–280). -/
  ordinary : RationalFillingComparison G.lasagna sphere
  /-- The pin (C7). -/
  pin : MatchedPin k sphere.bars
  /-- The pin's Heegaard surfaces belong to the marked bars placed in the cut sphere. -/
  pin_bar : ∀ i, (pin.marking i).bar = (sphere.placedBar i).marked
  /-- Basing paths for all external page representatives at this pin (X l.1998–2004). -/
  loops : BasedPageLoops pin
  /-- The vacuum sewing (C8). -/
  sewing : VacuumSewing G sphere pin
  /-- The three actual page cuts refine the fixed cut with the constructed polygon lifts
  (X l.8164–8169). -/
  pageSewing : DetectionPageSewing sewing loops (CapLift.ofPolygonPairs sewing.eval)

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

/-- **Construct nodes C3, C6-C8, C10, C11** (paper F, Sections 1-2; paper X, Sections 2-13):
there is a derived gluing theory over `ℂ` together with the constructions of paper X on it.

The statement is an existence statement for one theory together with its detection setup. It is
not quantified over all `G : DerivedGluingTheory ℂ`: the fields of `DerivedGluingTheory` are
insufficient to construct detection: the local package does not specify the chosen closed
evaluation, and zero face categories and caps give vanishing torus classes. Detection also
requires the fixed evaluation and the comparisons in `VacuumSewing`, with nonvanishing supplied
by `DetectionSetup.torus_detection` (review `blueprint/astra-skeleton-review.md`, item 4).
The proof is to be given by constructing the local theory of paper F (node C3) and then
the five components on that theory, including the chosen closed evaluation in C8.

The field is `ℂ` rather than an arbitrary algebraically closed field of characteristic zero:
the pin needs eigenvalue ratios that are multiplicatively independent modulo algebraic constants
(Proposition 3.4(2), X l.1464-1468), which is impossible over `ℚ̄`; the paper extends scalars
"as needed to use the chosen pin" (X l.8157-8158). -/
theorem exists_detectionSetup :
    ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionSetup G) := by
  suffices h : ∃ G : DerivedGluingTheory ℂ, Nonempty (DetectionConstruction G) by
    obtain ⟨G, ⟨d⟩⟩ := h
    exact ⟨G, ⟨d.toSetup⟩⟩
  sorry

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
