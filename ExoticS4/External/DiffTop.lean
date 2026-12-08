/-
Standard differential topology inputs. See blueprint/admissions.md.
-/
module

public import ExoticS4.Lib.Annular.FramedExterior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Standard differential topology admissions

The inputs are the supported ambient motions and centre-jet comparison for
interior balls, collars and tubes for compact neat surfaces, and scalar
critical-value crossings for paths of Morse heights.
-/

@[expose] public section

namespace ExoticS4.External.DiffTop

open Set Filter TauCeti TauCeti.EuclideanHalfSpace ExoticS4.Annular
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

section Inputs

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) K}
  [IsManifold I ∞ N] [T2Space N] [SecondCountableTopology N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}

/-- Supported local isotopy sections for labelled closed 3-balls lying in an open
interior region. Cerf, *Topologie de certains espaces de plongements* (1961),
II §2.2.1, Théorème 5, applied on relatively compact interior neighbourhoods of
the reference balls. For the smooth topology see Cerf, *Théorèmes de fibration
des espaces de plongements. Applications* (1962), Théorème 1 and its section
construction. Compact support allows the motions to extend by the identity.
The inverse varies continuously in the same weak Whitney topology on fixed support.

Consumers are `Annular.HasSupportedBallSections` and the positive exterior projection
in S3-04e/f (F 315–324, 385–398). -/
theorem hasSupportedBallSections_interior (hU : (U : Set N) ⊆ I.interior N) :
    HasSupportedBallSections (n + 1) U disc ambient := by
  sorry

/-- Supported local isotopy sections for the full oriented first jets at distinct
interior points. Cerf, *Topologie de certains espaces de plongements* (1961),
II §3.4.3, Théorème 6′, on the finite set of centres. Equivalently, move the
centres by Théorème 5 and adjust the jets at the fixed centres by Théorème 6.
For the smooth topology see Cerf (1962), Théorèmes 1–2. Use relatively compact
interior neighbourhoods for the common support.

Consumers are `Annular.HasSupportedLinearSections` and the moving direction-sphere
model in S3-04e/f (F 387–398). -/
theorem hasSupportedLinearSections_interior (hU : (U : Set N) ⊆ I.interior N) :
    HasSupportedLinearSections (n + 1) U coordinates ambient := by
  sorry

/-- The centre and first derivative of disjoint oriented closed 3-balls give a
weak homotopy equivalence with the ordered oriented frame configurations in
the same open interior region. Cerf, *Topologie de certains espaces de
plongements* (1961), II §5.1.5, Proposition 8 and its corollary, and Lucas, *Isotopy
versus equivariant isotopy in dimensions three and higher*, Lemma 2.4 for
several closed discs. Compact test families of discs and frame centres fit
inside a compact full-dimensional smooth submanifold of the open region.
Orientation restricts both spaces to the matching components. Continuity for
the given Lean models is a separate input.

Consumer is the base comparison for the two exterior projections in S3-04d/f
(F 385–398). -/
theorem isWeakHomotopyEquivalence_positiveInputJet
    (hU : (U : Set N) ⊆ I.interior N)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (hcont : Continuous
      (positiveInputJet (n := n + 1) (U := (U : Set N)) (ambient := ambient) frame hframe)) :
    (⟨positiveInputJet frame hframe, hcont⟩ :
      C(PositiveInputConfiguration (n + 1) U disc ambient,
        LinearInputConfiguration (n + 1) U coordinates ambient)).IsWeakHomotopyEquivalence := by
  sorry

end Inputs

section NeatSurface

variable {S W : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [SecondCountableTopology W]

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Boundary incidence and transversality for a compact surface neatly embedded
in a four-manifold with boundary. Hirsch, *Differential Topology* (1976), Ch. 4,
§6 and Kosinski, *Differential Manifolds* (1993), II (2.8.1). -/
def IsNeatSurfaceEmbedding (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W) : Prop :=
  (∀ x, (𝓡∂ 4).IsBoundaryPoint (e x) ↔ (𝓡∂ 2).IsBoundaryPoint x) ∧
  ∀ x (hx : (𝓡∂ 4).IsBoundaryPoint (e x)),
    (mfderiv (𝓡∂ 2) (𝓡∂ 4) e x).toLinearMap.range ⊔
      (mfderiv (𝓡 3) (𝓡∂ 4) (Subtype.val : ↥((𝓡∂ 4).boundary W) → W)
        ⟨e x, hx⟩).toLinearMap.range = ⊤

/-- The geometric core of `exists_neatSurfaceCollars`: the ambient collar of a
neighbourhood of `e (∂S)` in `∂W`, compatible with a prescribed intrinsic collar of
`S` along `∂S`.

This is the neat tubular-neighbourhood/collar theorem, Hirsch, *Differential
Topology* (1976), Ch. 4, Theorem 6.2, and Kosinski, *Differential Manifolds*
(1993), II (2.8.2): a neat smooth embedding `e : S ↪ W` of a compact surface with
boundary admits an open neighbourhood `B` of `e (∂S)` in `∂W` and a smooth
local diffeomorphism `c : B × [0, 1) → W`, injective, with `c (y, 0) = y`, whose
restriction to the boundary-parallel slice over `e (∂S)` reproduces the prescribed
collar `cs`.

Proof (not yet formalizable from the dependencies of this file). Give `W` an
auxiliary Riemannian metric product near `∂W` with respect to a smooth collar
`cW : ∂W × [0, 1) → W` (`TauCeti.nonempty_smoothCollar`). On the subbundle
`ν := T W / d e (T S)` over `S`, neatness (`he.2`) identifies `ν` along `∂S` with
the sum of the normal bundle of `e|∂S` in `∂W` and the inward normal line of `∂W`.
Collapse `ν` onto those two factors using the collar coordinates of `S` and `W`,
and let `F : U → W` be the metric exponential of `ν` on a neighbourhood `U` of the
zero section, shrinking `U` by compactness of `S` until `F` is a local
diffeomorphism and injective on `U`. Set
`c (y, t) := F (z, t • (inward normal of `W` at `y` along the component
`e (cs (·, t))`-matching `B`-coordinate))`, with `B := {y ∈ ∂W : the orthogonal
projection of the `S`-collar onto `∂W` stays inside the tubular neighbourhood of
`e (∂S)` in `∂W`}.` Then `c (y, 0) = y` by construction of the exponential, and
`c (⟨e x, _⟩, t) = e (cs (x, t))` because both sides solve the same boundary-value
problem for the collar flow with the same initial data `(e x, 0)` and agree on the
normal component by the exponential formula. Injectivity of `c` follows from that of
`F` on `U` and of `cs`. Local diffeomorphism follows from `dF` being invertible on
`U` and from `B × [0,1)` being open.

The missing library inputs are: (i) a tubular-neighbourhood theorem for a
`C^k` neat submanifold of a manifold with boundary (`TauCeti` only has
`exists_diffeomorph_normalBundle_subset`, whose hypotheses `[I.Boundaryless]
[J.Boundaryless]` exclude `S` and `W`), and (ii) a relative isotopy-extension or
boundary tubular-neighbourhood theorem producing `c` directly. Neither is available
in `TauCeti` at the pinned revision, and doubling `W` across `∂W` does not make `e`
extend smoothly (the reflection construction fails `C^1` across the seam unless `e`
already preserves a collar), so the statement is not reducible to the boundaryless
case without new infrastructure. -/
private theorem exists_ambientCollar_of_neat (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (he : IsNeatSurfaceEmbedding e) (cs : SmoothCollar 1 ∞ S) :
    ∃ (B : TopologicalSpace.Opens ↥((𝓡∂ 4).boundary W))
      (hB : ∀ x : ↥((𝓡∂ 2).boundary S),
        (⟨e x, (he.1 x).2 x.property⟩ : ↥((𝓡∂ 4).boundary W)) ∈ B)
      (c : B × normalIioOpens 1 → W),
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c ∧ Function.Injective c ∧
      (∀ y : B, c (y, normalIioOpensZero one_pos) = y.val.val) ∧
      ∀ x : ↥((𝓡∂ 2).boundary S), ∀ t,
        e (cs (x, t)) = c (⟨⟨e x, (he.1 x).2 x.property⟩, hB x⟩, t) := by
  sorry

/-- Compatible collars near the boundary of a compact neat surface. Hirsch,
*Differential Topology* (1976), Ch. 4, Theorem 6.2, and Kosinski, *Differential
Manifolds* (1993), II (2.8.2). Restrict the ambient collar to a neighbourhood
of the image of the sheet boundary. Intrinsic collar existence is provided by
Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.25.

Consumers are the local product-collar constructions for movie slabs and the
comparison of a compact embedded Lee sheet core with its boundary presentation
(F 589–598, 1294–1306; S3-09). -/
theorem exists_neatSurfaceCollars (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (he : IsNeatSurfaceEmbedding e) :
    ∃ (cs : SmoothCollar 1 ∞ S) (B : TopologicalSpace.Opens ↥((𝓡∂ 4).boundary W))
      (hB : ∀ x : ↥((𝓡∂ 2).boundary S), (⟨e x, (he.1 x).2 x.property⟩ : ↥((𝓡∂ 4).boundary W)) ∈ B)
      (c : B × normalIioOpens 1 → W),
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c ∧
      Function.Injective c ∧
      (∀ y : B, c (y, normalIioOpensZero one_pos) = y.val.val) ∧
      ∀ x : ↥((𝓡∂ 2).boundary S), ∀ t,
        e (cs (x, t)) = c (⟨⟨e x, (he.1 x).2 x.property⟩, hB x⟩, t) := by
  classical
  let cs : SmoothCollar 1 ∞ S :=
    Classical.choice (TauCeti.nonempty_smoothCollar (n := 1) (M := S))
  obtain ⟨B, hB, c, hc₁, hc₂, hc₃, hc₄⟩ := exists_ambientCollar_of_neat e he cs
  exact ⟨cs, B, hB, c, hc₁, hc₂, hc₃, hc₄⟩

/-- The tubular neighbourhood of a compact neat surface with a supplied smooth
normal trivialization. Hirsch, *Differential Topology* (1976), Ch. 4, Theorem
6.3. The zero section is the given surface. Consumers are the boundary cases of
`Movie.exists_framedTube_of_normalCoordinates` and the continued surface charts
in S3-01 (F 589–598). -/
theorem exists_neatSurfaceTube (e : SmoothEmbedding (𝓡∂ 2) (𝓡∂ 4) ∞ S W)
    (he : IsNeatSurfaceEmbedding e) :
    let := e.instTopologicalSpaceNormalBundle (K := E₂) (by simp)
    let := e.normalSpaceFiberBundle (P := E₂) (by simp) (by simp)
    ∀ (τ : Bundle.TotalSpace E₂ (fun x => e.isImmersion.NormalSpace x (by simp)) ≃ₘ⟮
        (𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 2).prod 𝓘(ℝ, E₂)⟯ (S × E₂)),
      (∀ x, τ (Bundle.zeroSection E₂ (fun x => e.isImmersion.NormalSpace x (by simp)) x) =
        (x, 0)) →
      ∃ (O : TopologicalSpace.Opens W)
        (Φ : (S × E₂) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, E₂), (𝓡∂ 4)⟯ O),
        ∀ x, (Φ (x, 0) : W) = e x := by
  sorry

end NeatSurface

section CriticalValues

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- A pair of distinct critical points at the same value of a scalar height. -/
def IsCriticalValueTie (h : S → ℝ) (x y : S) : Prop :=
  x ≠ y ∧ mfderiv (𝓡 2) 𝓘(ℝ) h x = 0 ∧ mfderiv (𝓡 2) 𝓘(ℝ) h y = 0 ∧ h x = h y

/-- Critical values in a path of Morse heights on a closed surface can be made
to cross only in isolated transverse pairs while keeping the end heights.
Cerf, *La stratification naturelle des espaces de fonctions différentiables
réelles et le théorème de la pseudo-isotopie* (1970), I §3.1, properties 1°–2°
of the codimension-one stratum, and I §3.2, Lemma 1 (critical value coordinates).
On the Morse locus the local condition is transversality to the pairwise
diagonals in critical-value coordinates, avoiding their codimension-two
intersections. See also Wall, *Differential Topology* (2016), Theorem 4.6.1
for the distinct-source multijet theorem.

Consumers are the crossing supplement to `Movie.exists_relativeScalarCerf`
and the scalar-height part of S3-01d (F 587–601). The family concerns only
heights on one source surface. -/
theorem exists_morseCriticalValueCrossings
    (f : C^∞⟮(𝓡∂ 1).prod (𝓡 2), unitInterval × S; 𝓘(ℝ), ℝ⟯)
    (hf : ∀ t, IsMorse (𝓡 2) (fun x => f (t, x)))
    (hends : ∀ t : unitInterval, t = 0 ∨ t = 1 →
      ∀ x y, ¬ IsCriticalValueTie (fun z => f (t, z)) x y)
    {A : Set C^∞⟮(𝓡∂ 1).prod (𝓡 2), unitInterval × S; 𝓘(ℝ), ℝ⟯}
    (hA : A ∈ 𝓝 f) :
    ∃ g ∈ A,
      (∀ t : unitInterval, t = 0 ∨ t = 1 → ∀ x, g (t, x) = f (t, x)) ∧
      (∀ t, IsMorse (𝓡 2) (fun x => g (t, x))) ∧
      {t : unitInterval | ∃ x y, IsCriticalValueTie (fun z => g (t, z)) x y}.Finite ∧
      ∀ t x y, IsCriticalValueTie (fun z => g (t, z)) x y →
        (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s => g (s, x) - g (s, y)) t ≠ 0) ∧
        (∀ x' y', IsCriticalValueTie (fun z => g (t, z)) x' y' →
          (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
  sorry

end CriticalValues

end ExoticS4.External.DiffTop
