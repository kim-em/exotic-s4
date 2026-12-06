module

public import ExoticS4.Lib.Lasagna.Skein

/-!
# Changing the enumeration of lasagna inputs

F l.199–210 and 1272–1302 use signed tensor symmetry. The geometric comparisons carry
the individual labels. Their evaluation carries the Koszul coefficient on the whole tuple.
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

/-- Plain reindexing is a geometric isotopy with stationary ambient manifold (F l.207). -/
theorem reindex_isotopicAlong (F : Filling H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    (F.reindex e).IsotopicAlong F (TauCeti.Diffeotopy.refl (𝓡 4) ∞ W) e :=
  ⟨⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, fun _ => rfl,
    fun _ => .of_forall fun _ => (DFunLike.congr_fun TauCeti.Diffeotopy.final_refl _).symm,
    by simp [reindex],
    .of_forall fun _ => by simp [reindex]⟩

/-- The stationary ambient isotopy for reindexing, with the identification hidden. -/
theorem reindex_isotopic (F : Filling H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n) :
    (F.reindex e).Isotopic F :=
  ⟨_, e, F.reindex_isotopicAlong e⟩

/-- The target of a substitution may use any enumeration of the surviving and
inserted balls. The same geometric substitution witnesses all their presentations. -/
theorem IsSubstAlong.reindex_target {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} {p} (h : F.IsSubstAlong i G F' p)
    {n : ℕ} (e : Fin n ≃ Fin F'.n) : F.IsSubstAlong i G (F'.reindex e) (e.trans p) :=
  let ⟨h₁, h₂, hS, hf₁, hf₂⟩ := h
  have hindex : ∀ j, e ((e.trans p).symm j) = p.symm j := fun j => e.apply_symm_apply (p.symm j)
  ⟨fun j => Eq.mpr (congrArg (fun t => F'.tag t = F.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart t y = F.chart j y) (hindex (.inl j))) (h₁ j),
    fun j => Eq.mpr (congrArg (fun t => F'.tag t = G.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart t y = F.chart i (G.chart j y))
      (hindex (.inr j))) (h₂ j), hS, hf₁, hf₂⟩

/-- Geometric ball substitution allows any target enumeration (F l.207–210). -/
theorem IsSubst.reindex_target {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} (h : F.IsSubst i G F') {n : ℕ} (e : Fin n ≃ Fin F'.n) :
    F.IsSubst i G (F'.reindex e) :=
  let ⟨p, hp⟩ := h
  ⟨e.trans p, hp.reindex_target e⟩

end ExoticS4.Filling

namespace ExoticS4.LasagnaAlgebra

variable {k : Type} [CommRing k] (A : LasagnaAlgebra k)

open Lasagna.SignedInputs

/-- Raw evaluation across enumerations of homogeneous labels (F l.203–209). -/
theorem ev_reindex {ℓ : FramedLink} (F : BallFilling A.H ℓ) {n : ℕ} (e : Fin n ≃ Fin F.n)
    (degree : Fin n → ℤ) (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    A.ev (F.reindex e) = ((signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) • A.ev F :=
  A.ev_isotopic _ _ (.homogeneous (F.reindex_isotopicAlong e) degree hd)

/-- Changing the output enumeration of a geometric graft uses the new block-order
coefficient (F l.207–210, 1294–1302). -/
theorem ev_subst_reindex {ℓ : FramedLink} (F : BallFilling A.H ℓ) (i : Fin F.n)
    (G : BallFilling A.H (F.link i)) (F' : BallFilling A.H ℓ) (hG : G.IsInUnitBall)
    {p} (hs : F.IsSubstAlong i G F' p) (hv : A.ev G = F.label i)
    (outer : Fin F.n → ℤ) (inner : Fin G.n → ℤ)
    (ho : ∀ j, F.label j ∈ A.grade (F.link j) (outer j))
    (hi : ∀ j, G.label j ∈ A.grade (G.link j) (inner j)) {n : ℕ} (e : Fin n ≃ Fin F'.n) :
    A.ev F = ((signOfPositions (Sum.elim (fun j => outer j.val) inner)
      (Filling.graftPosition i) (Fin.val ∘ (e.trans p).symm) : ℤ) : k) • A.ev (F'.reindex e) :=
  A.ev_subst _ _ _ _ hG (.homogeneous (hs.reindex_target e) outer inner ho hi) hv

end ExoticS4.LasagnaAlgebra

namespace ExoticS4.Skein

open scoped Manifold ContDiff
open Lasagna.SignedInputs

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Reindexing homogeneous generator labels multiplies the class by the Koszul sign
(F l.203–209). -/
theorem mk_reindex (F : Filling A.H W o c) {n : ℕ} (e : Fin n ≃ Fin F.n)
    (degree : Fin n → ℤ) (hd : ∀ j, F.label (e j) ∈ A.grade (F.link (e j)) (degree j)) :
    mk (F.reindex e) = ((signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) • mk F :=
  mk_eq_of_signedIsotopy (.homogeneous (F.reindex_isotopicAlong e) degree hd)

end ExoticS4.Skein
