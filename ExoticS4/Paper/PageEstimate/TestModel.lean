module

public import ExoticS4.Paper.PageEstimate.Geometry
public import ExoticS4.Paper.PageEstimate.Support

/-! # Tested support of the placed four-holed pages -/

@[expose] public section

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
truncation comparison and the uniform support of the geometric movies are inputs. -/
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

end ExoticS4.PageCalculation
