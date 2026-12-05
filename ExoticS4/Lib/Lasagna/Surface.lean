/-
Framed oriented links in the three-sphere, framed oriented surfaces in four-manifolds, and
oriented ball charts: the geometric vocabulary of skein lasagna modules.
-/
module

public import ExoticS4.Lib.Topology.Manifold4
public import TauCeti.Geometry.Manifold.Orientation.Preserving

/-!
# Framed surfaces and ball charts

Morrison-Walker-Wedrich, *Invariants of 4-manifolds from Khovanov-Rozansky link homology*
(Geom. Topol. 26 (2022), arXiv:1907.12194; "MWW" below) define a lasagna filling of a smooth
oriented four-manifold `W` as a finite collection of disjoint four-balls in the interior of
`W`, a framed oriented surface properly embedded in the complement, and labels in the link
homology of the links cut out on the boundary spheres (MWW Definition 5.2). This file sets up
the geometric notions; `ExoticS4.Lib.Lasagna.Filling` assembles them.

## Encoding

* A **framed oriented surface** in an oriented four-manifold is recorded by its *defining
  germ*: a closed set `Σ` and a map `f : W → ℝ²` which is smooth near `Σ`, is a submersion along
  `Σ`, and has `Σ` as its zero set near `Σ` (`IsFramedSurface`). The differential of `f`
  trivializes the normal bundle of `Σ`: this is the framing, and together with the orientation
  of `W` it orients `Σ` (the convention: an oriented basis of `T Σ = ker df` followed by a lift
  of the standard basis of `ℝ²` is an oriented basis of `T W`). Conversely a framed oriented
  surface (a surface with a nonvanishing normal field) has a defining germ, unique up to the
  homotopies of framings that an isotopy realizes. The values of `f` away from `Σ` carry no
  information; the relations of the skein module only see the germ of `f` along `Σ`.
* A **framed oriented link** in `S³` is recorded by the cone over it in `ℝ⁴ ∖ {0}` and a
  defining germ which is invariant under positive rescaling (`FramedLink`). The cone is the
  radial ("collar") continuation of the link; all surfaces are required to be radial near the
  boundary spheres, which is the "isotopy relative to the collar" of X l.202-210.
* A **ball** is recorded by a chart `β : ℝ⁴ → W` which, on a neighbourhood of the closed unit
  ball, is injective, a local diffeomorphism (Mathlib's `IsLocalDiffeomorphAt`: smooth with
  invertible derivative and smooth local inverse) and orientation preserving
  (`IsBallChart`). The ball is `β '' closedBall 0 1`. This repairs the defect recorded in
  `blueprint/astra-skeleton-review.md` item 5: a smooth open embedding with singular derivative
  is not a ball chart.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter

/-- The model `ℝ²` of the normal disk. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The standard orientation of `ℝ⁴`. -/
noncomputable def stdOrientation : TauCeti.Manifold.Orientation (𝓡 4) E4 (Fin 4) :=
  TauCeti.Manifold.Orientation.model (I := 𝓡 4)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)

/-- **A framed oriented link in `S³`**, recorded by the cone over it in `ℝ⁴ ∖ {0}` and a
defining germ `f : ℝ⁴ → ℝ²` invariant under positive rescaling. The link itself is
`cone ∩ sphere 0 1`, a compact subset of `S³` cut out transversally by `f`: since `f` is constant
on rays, surjectivity of its derivative on `ℝ⁴` is surjectivity on the tangent space of `S³`. -/
structure FramedLink where
  /-- The cone over the link, without its vertex. -/
  cone : Set E4
  /-- The defining germ. -/
  f : E4 → E2
  smul_mem_cone : ∀ (t : ℝ), 0 < t → ∀ y, t • y ∈ cone ↔ y ∈ cone
  f_smul : ∀ (t : ℝ), 0 < t → ∀ y, f (t • y) = f y
  zero_notMem : (0 : E4) ∉ cone
  isClosed : IsClosed (cone ∩ sphere (0 : E4) 1)
  f_eq_zero : ∀ y ∈ cone, f y = 0
  smooth : ∀ᶠ y in 𝓝ˢ cone, ContDiffAt ℝ ∞ f y
  zeros : ∀ᶠ y in 𝓝ˢ cone, f y = 0 → y ∈ cone
  submersion : ∀ y ∈ cone, Function.Surjective (fderiv ℝ f y)

/-- The data of a surface germ in `W`: a set and a map to `ℝ²`. -/
structure SurfaceData (W : Type) where
  /-- The surface. -/
  carrier : Set W
  /-- The defining germ; only its germ along `carrier` matters. -/
  f : W → E2

/-- The cone over a framed link, as surface data in `ℝ⁴`. -/
def FramedLink.toSurfaceData (ℓ : FramedLink) : SurfaceData E4 := ⟨ℓ.cone, ℓ.f⟩

/-- The empty link. -/
def FramedLink.empty : FramedLink where
  cone := ∅
  f := 0
  smul_mem_cone := by simp
  f_smul := by simp
  zero_notMem := by simp
  isClosed := by simp
  f_eq_zero := by simp
  smooth := by simp
  zeros := by simp
  submersion := by simp

section Manifold

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {W' : Type} [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']

/-- The empty surface. -/
def SurfaceData.empty (W : Type) : SurfaceData W := ⟨∅, 0⟩

/-- Push surface data forward along a bijection. -/
def SurfaceData.map (S : SurfaceData W) (φ : W ≃ W') : SurfaceData W' :=
  ⟨φ '' S.carrier, S.f ∘ φ.symm⟩

/-- **A framed oriented surface in `W` away from `hole`** (MWW Definition 5.2, second item): the
set `S.carrier` is closed, misses `hole`, and near itself is the zero set, outside `hole`, of the
map `S.f`, which is smooth near `S.carrier` and a submersion along it. In a lasagna filling
`hole` is the union of the open input balls. -/
structure IsFramedSurface (S : SurfaceData W) (hole : Set W) : Prop where
  isClosed : IsClosed S.carrier
  disjoint : Disjoint S.carrier hole
  f_eq_zero : ∀ x ∈ S.carrier, S.f x = 0
  smooth : ∀ᶠ x in 𝓝ˢ S.carrier, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x
  zeros : ∀ᶠ x in 𝓝ˢ S.carrier, S.f x = 0 → x ∈ S.carrier ∨ x ∈ hole
  submersion : ∀ x ∈ S.carrier, Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x)

/-- **An oriented ball chart**: on an open neighbourhood of the closed unit ball, `β` is
injective, a local diffeomorphism and orientation preserving. The ball it parametrizes is
`β '' closedBall 0 1`, a smoothly embedded closed four-ball with a collar. -/
def IsBallChart (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (β : E4 → W) : Prop :=
  ∃ U : Set E4, IsOpen U ∧ closedBall (0 : E4) 1 ⊆ U ∧ InjOn β U ∧
    ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β y ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o β y

/-- A ball chart is an immersion at every point of the closed unit ball: its derivative there is
invertible. -/
theorem IsBallChart.isInvertible_mfderiv {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {β : E4 → W} (h : IsBallChart o β) {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    (mfderiv (𝓡 4) (𝓡 4) β y).IsInvertible := by
  obtain ⟨U, -, hU, -, h⟩ := h
  exact (h y (hU hy)).1.isInvertible_mfderiv (by simp)

end Manifold

end ExoticS4
