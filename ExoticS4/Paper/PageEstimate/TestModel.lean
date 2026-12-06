module

public import ExoticS4.Paper.PageEstimate.Geometry
public import ExoticS4.Paper.PageEstimate.Support
public import ExoticS4.Paper.PageEstimate.TestSupport
public import ExoticS4.Paper.PageEstimate.UpperTruncation
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration
public import ExoticS4.Lib.Homological.DGCat.WidthCounit

/-! # Tested support of the placed four-holed pages -/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The good upper truncations exhaust the original right dg module
(X l.6880–6884). Taking the tested filtration supplies the chain cover and
cohomology convergence of the bars with the left module held fixed. -/
def RightModule.upperTruncationFiltration (M : C.RightModule)
    (hC : C.NonpositiveHomological) : M.Filtration where
  stage n := M.upperTruncation hC n
  next n := M.upperTruncationMap hC (by omega)
  incl n := M.upperTruncationIncl hC n
  incl_next _ _ _ := rfl
  incl_injective _ _ := Subtype.val_injective
  cover a x := by
    obtain ⟨n, hn⟩ := (M.obj a).upperTruncation_exhaustive x
    exact ⟨n, ⟨x, hn⟩, rfl⟩

/-- Restricting the two coefficients along the same-object nonpositive model
preserves the tested diagonal bound (X l.6877–6885). -/
theorem nonpositiveModel_test_cohGE_iff (hC : ∀ a b, (C.Hom a b).CohHLE 0)
    (T : C.RightModule) (L : C.LeftModule) (d : ℤ) :
    (barTensor (C.nonpositiveModelIncl.restrictRight T)
      (C.nonpositiveModelIncl.restrictLeft L)).CohGE d ↔ (barTensor T L).CohGE d := by
  let J := C.nonpositiveModelIncl
  let f := barMap T (J.relativeAug L)
  have hf : f.QuasiIso := barMap_quasiIso T _ fun a =>
    J.relativeAugApp_quasiIso_of_isQuasiFullyFaithful
      (C.nonpositiveModelIncl_quasiFullyFaithful hC) L a
  exact (J.derivedChangeOfRings_cohGE_iff T (J.restrictLeft L) d).symm.trans
    ⟨GComplex.CohGE.of_surjective f hf.2, GComplex.CohGE.of_injective f hf.1⟩

end ExoticS4.DGCat

namespace ExoticS4.PageCalculation

variable {k : Type} [Field k]

/-- From bidegree vanishing to the combined-degree bound. -/
theorem cohGE_of_bidegrees (A : GComplex k)
    (vanishes : ∀ h q, h + q < 0 → A.Hdeg h q = ⊥) : A.CohGE 0 :=
  fun n hn => iSup_eq_bot.mpr fun h => vanishes h (n - h) (by omega)

/-- Labels over the same framed link and planar curves after changing the full integral lift
(X l.6886–6903, l.6910–6911, l.7573–7575). The simple reading at each lift is itself
realized on the placed parallel power. -/
def PageTestGeometry.Label.Relift {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}
    (l : G.Label) :=
  {l' : G.Label // l'.link = l.link ∧ l'.presentation.curve = l.presentation.curve}

/-- Changing the lift of a fixed pair of parallel presentations cannot alter either node
intersection count (X l.6886–6903, l.7153–7155). -/
theorem PageTestGeometry.Label.Relift.nodeInt_eq {R : DGCat k} {pt : R.Obj}
    {G : PageTestGeometry R pt} {l : G.Label} (a : l.Relift) :
    G.nodeInt a.val = G.nodeInt l := by
  have carriers := a.val.presentation.carrier_eq.trans
    ((congrArg (fun curve => ⋃ i, G.pages.place i '' curve i) a.property.2).trans
      l.presentation.carrier_eq.symm)
  simp only [PageTestGeometry.nodeInt, PlacedPages.PairPresentation.nodeInt,
    PlacedPages.PairPresentation.width, PlacedPages.PairPresentation.feet, carriers]

/-- The tests of (11.3) for X l.6877–6885 and l.7469–7586. Each value is the derived
bar on a right test truncation and the reflected Hom of an actual lifted label. The
constructor below supplies the truncation comparison over a nonpositive dg model. -/
structure PageTestModel {R : DGCat k} {pt : R.Obj} (G : PageTestGeometry R pt) where
  /-- The good upper homological truncations of the chosen right test. -/
  truncate : R.RightModule → ℕ → R.RightModule
  truncate_connective : ∀ T, T.CohGE 0 → ∀ n, (truncate T n).CohGE 0
  truncate_upper : ∀ T n c, ((truncate T n).obj c).CohHLE n
  /-- A nonzero class in the full tested degree occurs already at a finite truncation
  of the same right test, with the marked link and its lift held fixed. -/
  detect : ∀ T, T.CohGE 0 → ∀ l h q,
    (DGCat.barTensor T (G.test l)).Hdeg h q ≠ ⊥ →
    ∃ n, (DGCat.barTensor (truncate T n) (G.test l)).Hdeg h q ≠ ⊥
  /-- The upper bound, base case and crossing-stack comparison at the actual node cuts. -/
  geometry : ∀ T, T.CohGE 0 → ∀ n,
    IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
      (DGCat.barTensor (truncate T n) (G.test a.val)).Hdeg h q ≠ ⊥)

variable {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}

/-- Over the nonpositive ordinary source model, the page movie bounds need only
be supplied for the canonical bounded-above tests (X l.6877–6885, l.7584–7586). -/
def PageTestModel.ofNonpositive (hR : R.NonpositiveHomological)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor (T.upperTruncation hR n) (G.test a.val)).Hdeg h q ≠ ⊥)) :
    PageTestModel G where
  truncate T n := T.upperTruncation hR n
  truncate_connective T hT n := T.upperTruncation_cohGE hR n 0 hT
  truncate_upper T n c := (T.obj c).upperTruncation_cohHLE n
  detect T _ l h q := ((T.upperTruncationFiltration hR).test (G.test l)).detect_bidegree h q
  geometry := geometry

/-- Theorem 11.1's page-test bound from the fixed geometric counts, the marked
movies and the truncation comparison (X l.7573–7586). -/
theorem PageTestModel.relative_bound {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}
    (C : PageTestModel G) : ∀ l, (G.test l).HasRelativeBound 0 := by
  intro l T hT
  refine cohGE_of_bidegrees (DGCat.barTensor T (G.test l)) ?_
  intro h q hn
  by_contra hne
  obtain ⟨n, ha⟩ := C.detect T hT l h q hne
  exact (not_le.mpr hn) ((C.geometry T hT n).nonnegative l h q ⟨⟨l, rfl, rfl⟩, ha⟩)

/-- Run the bounded-test estimates after replacing the original source by its
nonpositive model. The link, lift, and node counts stay fixed, and the left
coefficient is the restriction of the same marked Hom (X l.6877–6885, l.7584–7586). -/
theorem PageTestModel.relative_bound_of_hom_upper (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)
          (R.nonpositiveModelIncl.restrictLeft (G.test a.val))).Hdeg h q ≠ ⊥)) :
    ∀ l, (G.test l).HasRelativeBound 0 := by
  intro l T hT
  let J := R.nonpositiveModelIncl
  let F := (J.restrictRight T).upperTruncationFiltration R.nonpositiveModel_nonpositive
  apply (DGCat.nonpositiveModel_test_cohGE_iff hR T (G.test l) 0).mp
  refine cohGE_of_bidegrees _ fun h q hn => ?_
  by_contra hne
  obtain ⟨n, ha⟩ := (F.test (J.restrictLeft (G.test l))).detect_bidegree h q hne
  exact (not_le.mpr hn) ((geometry T hT n).nonnegative l h q ⟨⟨l, rfl, rfl⟩, ha⟩)

end ExoticS4.PageCalculation
