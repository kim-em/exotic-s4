module

public import ExoticS4.Lib.Lasagna.Skein

/-!
# Changing the enumeration of lasagna inputs

F l.199–210 and 1272–1302 use signed tensor symmetry. These lemmas expose the
effect of re-enumerating inputs in the current pointwise-labelled filling relations.
-/

@[expose] public section

namespace ExoticS4.Filling

open scoped Manifold ContDiff Topology
open Metric Set Filter

variable {H : FramedLink → Type} {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Enumerate the same charts, links, and individual labels in the order specified by
`e` (new index to old index). The framed surface and its germ are retained. -/
def reindex (F : Filling H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n) : Filling H W o c where
  n := n
  chart j := F.chart (e j)
  link j := F.link (e j)
  label j := F.label (e j)
  surface := F.surface
  isBallChart j := F.isBallChart (e j)
  disjoint _ _ hij := F.disjoint (e.injective.ne hij)
  isFramedSurface := (e.surjective.iUnion_comp (fun j => F.chart j '' ball (0 : E4) 1)).symm ▸
    F.isFramedSurface
  collar j := F.collar (e j)
  end_eq := F.end_eq

/-- Plain reindexing is already an isotopy with stationary ambient manifold (F l.207). -/
theorem reindex_isotopic (F : Filling H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    (F.reindex e).Isotopic F :=
  ⟨TauCeti.Diffeotopy.refl (𝓡 4) ∞ W, e,
    ⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, fun _ => rfl,
    fun _ => .of_forall fun _ => (DFunLike.congr_fun TauCeti.Diffeotopy.final_refl _).symm,
    by simp [reindex],
    .of_forall fun _ => by simp [reindex]⟩

/-- The target of a substitution may use any enumeration of the surviving and
inserted balls. The same geometric substitution witnesses all their presentations. -/
theorem IsSubst.reindex_target {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} (h : F.IsSubst i G F') {n : ℕ} (e : Fin n ≃ Fin F'.n) :
    F.IsSubst i G (F'.reindex e) :=
  let ⟨p, h₁, h₂, hS, hf₁, hf₂⟩ := h
  have hindex : ∀ j, e ((e.trans p).symm j) = p.symm j := fun j => e.apply_symm_apply (p.symm j)
  ⟨e.trans p,
    fun j => Eq.mpr (congrArg (fun t => F'.tag t = F.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart t y = F.chart j y) (hindex (.inl j))) (h₁ j),
    fun j => Eq.mpr (congrArg (fun t => F'.tag t = G.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart t y = F.chart i (G.chart j y))
      (hindex (.inr j))) (h₂ j), hS, hf₁, hf₂⟩

end ExoticS4.Filling

namespace ExoticS4.LasagnaAlgebra

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

/-- Every evaluator for the current signature preserves raw reindexing (F l.203–209). -/
theorem ev_reindex {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    A.ev (F.reindex e) = A.ev F :=
  A.ev_isotopic _ _ (F.reindex_isotopic e)

/-- Even the substitution law alone requires the unsigned equality for each output order. -/
theorem ev_subst_reindex {ℓ : FramedLink} (F : BallFilling A.H ℓ) (i : Fin F.n)
    (G : BallFilling A.H (F.link i)) (F' : BallFilling A.H ℓ) (hG : G.IsInUnitBall)
    (hs : F.IsSubst i G F') (hv : A.ev G = F.label i) {n : ℕ} (e : Fin n ≃ Fin F'.n) :
    A.ev (F'.reindex e) = A.ev F :=
  A.ev_subst _ _ _ _ hG (hs.reindex_target e) hv

end ExoticS4.LasagnaAlgebra
