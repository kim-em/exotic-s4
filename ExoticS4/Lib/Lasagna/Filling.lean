/-
Lasagna fillings of an oriented smooth four-manifold, and the isotopy and ball-substitution
relations between them.
-/
module

public import ExoticS4.Lib.Lasagna.Surface
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Lasagna fillings

`Filling H W o c` is the type of lasagna fillings (MWW Definition 5.2, sweeparound.tex l.1736)
of the oriented smooth four-manifold `(W, o)`:

* finitely many input balls, each given by an oriented ball chart `chart i : ℝ⁴ → W`
  (`IsBallChart`), with pairwise disjoint closed balls;
* a framed oriented surface in the complement of the open balls (`IsFramedSurface`) which near
  each boundary sphere is, in the chart, the cone over a framed link `link i` in `S³`;
* a label `label i : H (link i)` for each ball, where `H` is the family of label spaces (the
  link homology of a `LasagnaAlgebra`).

## Boundary conditions

MWW take `W` with boundary and a link `L ⊂ ∂W`. Here `W` is a manifold without boundary and the
boundary condition is a reference surface germ `c : SurfaceData W`: a filling must agree with
`c` outside a compact set (`Filling.end_eq`). For a compact manifold with boundary `W̄` and a
link `L ⊂ ∂W̄` one takes `W = W̄ ∪ ∂W̄ × [0, ∞)` and `c = L × [0, ∞)`; in particular the four-ball
with a link `ℓ` in its boundary is `ℝ⁴` with the cone over `ℓ` (`BallFilling`). For a closed
manifold the condition is vacuous. This is the "isotopy relative to the collar" of X l.202-210.

## Relations

* `Filling.Isotopic`: MWW's "isotopy rel boundary" (Definition 5.3, l.1757), realized by a
  compactly supported ambient diffeotopy, together with reindexing of the balls and the change
  of the defining map away from the surface.
* `Filling.IsSubst`: `F'` is obtained from `F` by replacing the input ball `i` by a filling `G`
  of the ball (MWW Definition 5.3). It is stated as a relation between `F`, `G` and `F'`, so
  that no gluing of smooth maps has to be constructed in order to define the skein module.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- **A lasagna filling** of the oriented four-manifold `(W, o)` with boundary condition `c` and
labels in the family `H` (MWW Definition 5.2). -/
structure Filling (H : FramedLink → Type) (W : Type) [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4))
    (c : SurfaceData W) where
  /-- The number of input balls. -/
  n : ℕ
  /-- The charts of the input balls. -/
  chart : Fin n → E4 → W
  /-- The links cut out on the boundary spheres, read in the charts. -/
  link : Fin n → FramedLink
  /-- The labels. -/
  label : ∀ i, H (link i)
  /-- The surface with its defining germ. -/
  surface : SurfaceData W
  isBallChart : ∀ i, IsBallChart o (chart i)
  disjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' closedBall (0 : E4) 1)
  isFramedSurface : IsFramedSurface surface (⋃ i, chart i '' ball (0 : E4) 1)
  /-- Near the boundary sphere of each input ball the surface is the cone over `link i`. -/
  collar : ∀ i, ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
    surface.f (chart i y) = (link i).f y ∧
      (1 ≤ ‖y‖ → (chart i y ∈ surface.carrier ↔ y ∈ (link i).cone))
  /-- Outside a compact set the filling is the reference germ `c`. -/
  end_eq : ∀ᶠ x in cocompact W, surface.f x = c.f x ∧ (x ∈ surface.carrier ↔ x ∈ c.carrier)

/-- A lasagna filling of the four-ball with boundary link `ℓ` (a "lasagna diagram with labels",
MWW Definition 5.1 and l.1750): a filling of `ℝ⁴` which is the cone over `ℓ` outside a compact
set. -/
abbrev BallFilling (H : FramedLink → Type) (ℓ : FramedLink) : Type :=
  Filling H E4 stdOrientation ℓ.toSurfaceData

/-- Forget the input labels but retain the charts and the framed surface (F l.1294–1300). -/
def BallFilling.geometry {H : FramedLink → Type} {ℓ : FramedLink} (B : BallFilling H ℓ) :
    BallFilling (fun _ => Unit) ℓ := { B with label := fun _ => () }

namespace Filling

variable {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- The link and label of an input ball, as a dependent pair. -/
def tag (F : Filling H W o c) (i : Fin F.n) : Σ ℓ : FramedLink, H ℓ := ⟨F.link i, F.label i⟩

/-- Replace the label of the input ball `i`. -/
def updateLabel (F : Filling H W o c) (i : Fin F.n) (v : H (F.link i)) : Filling H W o c :=
  { F with label := Function.update F.label i v }

@[simp] theorem updateLabel_label_self (F : Filling H W o c) (i : Fin F.n) (v : H (F.link i)) :
    (F.updateLabel i v).label i = v := by
  simp [updateLabel]

@[simp] theorem updateLabel_self (F : Filling H W o c) (i : Fin F.n) :
    F.updateLabel i (F.label i) = F := by
  simp [updateLabel]

/-- **Isotopy rel boundary** (MWW Definition 5.3): `F'` is the image of `F` under the time-one
map of a compactly supported ambient diffeotopy, up to reindexing the input balls, changing the
ball charts away from the closed unit ball and changing the defining map away from the surface.
The trivial diffeotopy gives the last three identifications on their own. -/
def IsotopicAlong (F F' : Filling H W o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ W)
    (e : Fin F.n ≃ Fin F'.n) : Prop :=
    (∃ K : Set W, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
    (∀ i, F'.tag (e i) = F.tag i) ∧
    (∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart (e i) y = Φ.final (F.chart i y)) ∧
    F'.surface.carrier = Φ.final '' F.surface.carrier ∧
    ∀ᶠ x in 𝓝ˢ F.surface.carrier, F'.surface.f (Φ.final x) = F.surface.f x

/-- A geometric isotopy together with some identification of its input balls. -/
def Isotopic (F F' : Filling H W o c) : Prop :=
  ∃ Φ e, F.IsotopicAlong F' Φ e

/-- A filling of the four-ball lies in the unit ball: its input balls are inside the open unit
ball and its surface is the cone over the boundary link from some radius `r < 1` on. -/
def IsInUnitBall {ℓ : FramedLink} (G : BallFilling H ℓ) : Prop :=
  (∀ j, G.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) 1) ∧
    ∃ r < (1 : ℝ), ∀ y : E4, r ≤ ‖y‖ →
      G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone)

/-- **Ball substitution** (MWW Definition 5.3, l.1762-1765): `F'` is obtained from `F` by
replacing the input ball `i` with the filling `G` of the unit ball, transported by the chart of
that ball. The input balls of `F'` are those of `F` other than `i` together with the images of
those of `G`, with the same labels; the surface of `F'` is that of `F` together with the image of
that of `G`. -/
def IsSubstAlong (F : Filling H W o c) (i : Fin F.n) (G : BallFilling H (F.link i))
    (F' : Filling H W o c) (e : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n) : Prop :=
    (∀ j : {j : Fin F.n // j ≠ i}, F'.tag (e.symm (.inl j)) = F.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F'.chart (e.symm (.inl j)) y = F.chart j y) ∧
    (∀ j : Fin G.n, F'.tag (e.symm (.inr j)) = G.tag j ∧
      ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1),
        F'.chart (e.symm (.inr j)) y = F.chart i (G.chart j y)) ∧
    F'.surface.carrier =
      F.surface.carrier ∪ F.chart i '' (G.surface.carrier ∩ closedBall (0 : E4) 1) ∧
    (∀ᶠ x in 𝓝ˢ F.surface.carrier, F'.surface.f x = F.surface.f x) ∧
    ∀ᶠ y in 𝓝ˢ (G.surface.carrier ∩ closedBall (0 : E4) 1),
      F'.surface.f (F.chart i y) = G.surface.f y

/-- A substitution together with some identification of its input balls. -/
def IsSubst (F : Filling H W o c) (i : Fin F.n) (G : BallFilling H (F.link i))
    (F' : Filling H W o c) : Prop :=
  ∃ e, F.IsSubstAlong i G F' e

/-- Position key for the block order on the uncontracted inputs (F l.207–210).
The inner block replaces slot `i`, retaining its original order. -/
def graftPosition {n m : ℕ} (i : Fin n) : {j : Fin n // j ≠ i} ⊕ Fin m → ℕ
  | .inl j => j.val.val * (m + 1)
  | .inr j => i.val * (m + 1) + j.val

/-- A substitution whose target is enumerated in the graft order (F l.207–210). -/
def IsOrderedSubst (F : Filling H W o c) (i : Fin F.n) (G : BallFilling H (F.link i))
    (F' : Filling H W o c) : Prop :=
  ∃ e : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n,
    StrictMono (graftPosition i ∘ e) ∧ F.IsSubstAlong i G F' e

/-- **A radial filling** of the four-ball with label `v` (MWW Definition 5.1, fifth item, and
the filling `F_v` of Example 5.4): one input ball, the round ball of radius `r` about the origin
with its linear chart, and the cone over `ℓ` outside it. -/
def IsRadial {ℓ : FramedLink} (G : BallFilling H ℓ) (v : H ℓ) : Prop :=
  ∃ (h : G.n = 1) (r : ℝ), 0 < r ∧ G.tag ⟨0, by omega⟩ = ⟨ℓ, v⟩ ∧
    (∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), G.chart ⟨0, by omega⟩ y = r • y) ∧
    G.surface.carrier = ℓ.cone ∩ {y | r ≤ ‖y‖} ∧
    ∀ᶠ y in 𝓝ˢ G.surface.carrier, G.surface.f y = ℓ.f y

end Filling

end ExoticS4
