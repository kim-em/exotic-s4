/-
Explicit construction obligations behind X 10.6 and 11.1. No existence assertion.
-/
module

public import ExoticS4.Paper.Page
public import ExoticS4.Paper.PageEstimate.Framing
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

/-- The construction obligations for testing page labels. `value` is the tested
link complex for a bounded-above truncation and a lift. `detect` is the precise
colimit/truncation consequence needed for arbitrary right tests. Each geometric
support calculation must use the actual node intersection counts. No existence
of these data is asserted. -/
structure PageTestModel {R : DGCat k} {Label : Type} (test : Label → R.LeftModule) where
  nodeInt : Label → ℕ × ℕ
  Lift : Label → Type
  value : R.RightModule → ℕ → (l : Label) → Lift l → GComplex k
  detect : ∀ T, T.CohGE 0 → ∀ l h q,
    (DGCat.barTensor T (test l)).Hdeg h q ≠ ⊥ →
    ∃ n a, (value T n l a).Hdeg h q ≠ ⊥
  geometry : ∀ T, T.CohGE 0 → ∀ n,
    IntersectionSupport (fun l h q => ∃ a, (value T n l a).Hdeg h q ≠ ⊥)
  nodeInt_eq : ∀ T hT n l, (geometry T hT n).nodeInt l = nodeInt l

/-- Theorem 11.1's page-test bound from the smaller grading, movie and
truncation interfaces, rather than a `crossing_stacks` bound assumption. -/
theorem PageTestModel.relative_bound {R : DGCat k} {Label : Type}
    {test : Label → R.LeftModule} (C : PageTestModel test) :
    ∀ l, (test l).HasRelativeBound 0 := by
  intro l T hT
  refine cohGE_of_bidegrees (DGCat.barTensor T (test l)) ?_
  intro h q hn
  by_contra hne
  obtain ⟨n, a, ha⟩ := C.detect T hT l h q hne
  exact (not_le.mpr hn) ((C.geometry T hT n).nonnegative l h q ⟨a, ha⟩)

end ExoticS4.PageCalculation
