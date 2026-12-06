/-
Explicit construction obligations behind X 10.6 and 11.1. No existence assertion.
-/
module

public import ExoticS4.Paper.Page
public import ExoticS4.Paper.Handles.CleavedCable
public import ExoticS4.Paper.PageEstimate.Framing
public import ExoticS4.Paper.PageEstimate.Support

/-! # Explicit cleaved tensors, first-jet transfer, and support criteria -/

@[expose] public section

namespace ExoticS4.PageCalculation

variable {k : Type} [Field k]

/-- The one-color cleaved formula at X l.6401. The explicit iterated bar retains the
match action through the inner tensor and both exterior actions on the composite.
The comparison with the geometric module is a span of right module maps. -/
structure CleavedPolygonModel {R J : DGCat k} (N : R.RightModule)
    (cable : J.LeftModule) (legVac : J.Obj) where
  matchAlg : DGCat k
  polygon : Strict.Bimodule R matchAlg
  handle : Strict.Bimodule matchAlg (DGCat.scalar k)
  /-- Common exterior module for the two maps implementing excision. -/
  comparison : R.RightModule
  /-- Comparison with the cleaved bar at the cable vacuum, preserving the exterior action. -/
  toBar : comparison.Hom ((Handles.cleavedCable polygon handle cable).right legVac)
  /-- Comparison with the polygon module of the geometric gluing. -/
  toN : comparison.Hom N
  toBar_quasiIso : ∀ r, (toBar.app r).QuasiIso
  toN_quasiIso : ∀ r, (toN.app r).QuasiIso

/-- An exhaustive filtration with nonnegative layers on the specified double bar
(X l.6421–6447). Identifying its filtered model with the normalized relative
bar over the match jets is a further construction. -/
structure CleavedBarBound {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} (C : CleavedPolygonModel N cable legVac) where
  skeleta : ∀ r, GComplex.Filtration ((Handles.cleavedCable C.polygon C.handle cable).obj r legVac)
  zero : ∀ r, ((skeleta r).stage 0).CohGE 0
  layers : ∀ r n, (GComplex.cone ((skeleta r).next n)).CohGE 0

/-- The ordinary polygon bound descends along the exterior-module comparison
from the specified bar skeleta (X l.6439–6449). -/
theorem CleavedBarBound.cohGE {R J : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj} {C : CleavedPolygonModel N cable legVac}
    (B : CleavedBarBound C) : N.CohGE 0 :=
  fun r => GComplex.CohGE.of_quasiIsomorphic
    ⟨C.comparison.obj r, C.toBar.app r, C.toN.app r, C.toBar_quasiIso r, C.toN_quasiIso r⟩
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
