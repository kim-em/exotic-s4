/-
Explicit construction obligations behind X 10.6 and 11.1. No existence assertion.
-/
module

public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Paper.PageEstimate.Geometry
public import ExoticS4.Paper.PageEstimate.Support

/-! # Explicit cleaved tensors, first-jet transfer, and support criteria -/

@[expose] public section

namespace ExoticS4.PageCalculation

variable {k : Type} [Field k]

/-- The cleaved formula at X l.6401, with both tensors specified. The library has
no dg bimodule tensor with residual actions yet, so `QHRc` and `inner` state that
missing construction explicitly. `outer` is the geometric excision comparison,
object by object. Naturality for the residual boundary action remains unencoded.
This structure does not assert that such a model exists. -/
structure CleavedPolygonModel {R : DGCat k} (N : R.RightModule) where
  matchAlg : DGCat k
  boundaryCable : DGCat k
  polygon : R.Obj → matchAlg.RightModule
  handle : matchAlg.Obj → boundaryCable.RightModule
  cable : boundaryCable.LeftModule
  QHRc : matchAlg.LeftModule
  inner : ∀ m, GComplex.QuasiIsomorphic
    (DGCat.barTensor (handle m) cable) (QHRc.obj m)
  outer : ∀ r, GComplex.QuasiIsomorphic
    (DGCat.barTensor (polygon r) QHRc) (N.obj r)

/-- Nonnegativity of the normalized bar for the EXPLICIT cleaved tensor,
X l.6421–6447. The layer estimates and the filtration are still construction inputs.
Unlike `PolygonData.word`, these stages filter the specified tensor product. -/
structure CleavedBarBound {R : DGCat k} {N : R.RightModule}
    (C : CleavedPolygonModel N) where
  skeleta : ∀ r, GComplex.Filtration (DGCat.barTensor (C.polygon r) C.QHRc)
  zero : ∀ r, ((skeleta r).stage 0).CohGE 0
  layers : ∀ r n, (GComplex.cone ((skeleta r).next n)).CohGE 0

/-- The degree bound for the ordinary polygon module follows from the cleaved
comparison and the normalized bar bounds; it need not be a separate field. -/
theorem CleavedBarBound.cohGE {R : DGCat k} {N : R.RightModule}
    {C : CleavedPolygonModel N} (B : CleavedBarBound C) : N.CohGE 0 :=
  fun r => GComplex.CohGE.of_quasiIsomorphic (C.outer r)
    ((B.skeleta r).cohGE (B.zero r) (B.layers r))

/-- Minimal first-jet transfer lemma, X l.7962–7964. The hypothesis is a
base-change comparison for EVERY right test module, not just the free module.
Restriction preserves the δ-bound objectwise, without any flatness assumption.
Constructing the comparison requires derived localization of the cap module. -/
theorem transfer_relative_bound {C D : DGCat k} (F : DGCat.DGFunctor C D)
    (V : C.LeftModule) (W : D.LeftModule) (d : ℤ)
    (comparison : ∀ T : D.RightModule, GComplex.QuasiIsomorphic
      (DGCat.barTensor (F.restrictRight T) V) (DGCat.barTensor T W))
    (bound : V.HasRelativeBound d) : W.HasRelativeBound d :=
  fun T hT => GComplex.CohGE.of_quasiIsomorphic (comparison T)
    (bound (F.restrictRight T) (fun c => hT (F.obj c)))

/-- From bidegree vanishing to the combined-degree bound. -/
theorem cohGE_of_bidegrees (A : GComplex k)
    (vanishes : ∀ h q, h + q < 0 → A.Hdeg h q = ⊥) : A.CohGE 0 :=
  fun n hn => iSup_eq_bot.mpr fun h => vanishes h (n - h) (by omega)

/-- A movie that raises h at fixed δ cannot support a negative-δ class. All lifts
are quantified before the upper bound, precisely as required at X l.7256–7274.
`raise` is the cohomological consequence of the shifted-cone calculation; it is
not obtained from the numerical shift table alone. -/
theorem cohGE_of_lifted_raise {Lift : Type} (D : Lift → GComplex k) (upper : ℤ)
    (bounded : ∀ a, (D a).CohHLE upper)
    (raise : ∀ a h q, (D a).Hdeg h q ≠ ⊥ → h + q < 0 →
      ∃ b, (D b).Hdeg (h + 2) (q - 2) ≠ ⊥) : ∀ a, (D a).CohGE 0 := by
  intro a
  refine cohGE_of_bidegrees (D a) ?_
  intro h q hn
  by_contra hne
  exact (not_le.mpr hn) (nonnegative_of_raise
    (fun h q => ∃ a, (D a).Hdeg h q ≠ ⊥) upper
    (fun h q ⟨a, ha⟩ => le_of_not_gt (fun hu => ha (bounded a h q hu)))
    (fun h q ⟨a, ha⟩ hn => raise a h q ha hn) h q ⟨a, hne⟩)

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
